module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LogKernelBirkhoff
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvalancheScaleJump
public import PaperLib.Analysis.Spectral.TransferCocycle.Convexity
import PaperLib.Analysis.Spectral.TransferCocycle.Lyapunov
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Large Deviation Estimates for Analytic $\mathrm{SL}(2, \mathbb{C})$ Cocycles

Combines the subharmonic Abel representation (`subharmonic_abel_representation`) with the
Birkhoff-sum and exponential-moment estimates in `LogKernelBirkhoff` to prove the
Bourgain–Goldstein finite-scale large deviation theorem (`analytic_cocycle_ldt`) for analytic
$1$-periodic $\mathrm{SL}(2, \mathbb{C})$ cocycles.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ENNReal
open MeasureTheory Set Filter Topology

namespace Dynamics

public section

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ

/-! ### 1. Elementary Weighted Jensen and Subharmonic Birkhoff LDT -/

private lemma exp_weighted_double_integral_le {a : ℝ} (ha : 0 < a)
    {w y : ℝ → ℝ → ℝ} (hwC : Continuous (Function.uncurry w))
    (hyC : Continuous (Function.uncurry y))
    (hw_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-a) a, 0 ≤ w s t)
    (hw_one : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t = 1) :
    Real.exp (∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * y s t) ≤
      ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * Real.exp (y s t) := by
  set y₀ : ℝ := ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * y s t
  have h1 : ∀ t ∈ Icc (-a) a,
      ∫ s in (0 : ℝ)..1, w s t * (Real.exp y₀ * (1 + (y s t - y₀))) ≤
      ∫ s in (0 : ℝ)..1, w s t * Real.exp (y s t) := by
    intro t ht
    have hc1 : Continuous (fun s ↦ w s t * (Real.exp y₀ * (1 + (y s t - y₀)))) :=
      (hwC.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul (continuous_const.add
          ((hyC.comp (continuous_id.prodMk continuous_const)).sub continuous_const)))
    have hc2 : Continuous (fun s ↦ w s t * Real.exp (y s t)) :=
      (hwC.comp (continuous_id.prodMk continuous_const)).mul
        (Real.continuous_exp.comp (hyC.comp (continuous_id.prodMk continuous_const)))
    refine intervalIntegral.integral_mono_on zero_le_one
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1) fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn s hs t ht)
    have hexp : 1 + (y s t - y₀) ≤ Real.exp (y s t - y₀) := by
      linarith [Real.add_one_le_exp (y s t - y₀)]
    calc Real.exp y₀ * (1 + (y s t - y₀))
        ≤ Real.exp y₀ * Real.exp (y s t - y₀) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos y₀).le
      _ = Real.exp (y s t) := by rw [← Real.exp_add]; congr 1; ring
  have houter_c1 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1,
      w s t * (Real.exp y₀ * (1 + (y s t - y₀)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ w s t * (Real.exp y₀ * (1 + (y s t - y₀))))
      ((hwC.comp (continuous_snd.prodMk continuous_fst)).mul
        (continuous_const.mul (continuous_const.add
          ((hyC.comp (continuous_snd.prodMk continuous_fst)).sub continuous_const)))) 0 1
  have houter_c2 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, w s t * Real.exp (y s t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ w s t * Real.exp (y s t))
      ((hwC.comp (continuous_snd.prodMk continuous_fst)).mul
        (Real.continuous_exp.comp (hyC.comp (continuous_snd.prodMk continuous_fst)))) 0 1
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -a ≤ a)
    (houter_c1.intervalIntegrable (μ := volume) (-a) a)
    (houter_c2.intervalIntegrable (μ := volume) (-a) a) h1
  have hlin : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * (Real.exp y₀ * (1 + (y s t - y₀))) =
      Real.exp y₀ := by
    have hinner : ∀ t : ℝ,
        ∫ s in (0 : ℝ)..1, w s t * (Real.exp y₀ * (1 + (y s t - y₀))) =
        Real.exp y₀ * ((1 - y₀) * (∫ s in (0 : ℝ)..1, w s t) +
          (∫ s in (0 : ℝ)..1, w s t * y s t)) := by
      intro t
      have hrew : (fun s ↦ w s t * (Real.exp y₀ * (1 + (y s t - y₀)))) =
          fun s ↦ Real.exp y₀ * ((1 - y₀) * w s t + w s t * y s t) := by
        ext s; ring
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 - y₀) * w s t) volume 0 1 := by
        have hc : Continuous (fun s : ℝ ↦ (1 - y₀) * w s t) :=
          continuous_const.mul (hwC.comp (continuous_id.prodMk continuous_const))
        exact hc.intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ w s t * y s t) volume 0 1 := by
        have hc : Continuous (fun s : ℝ ↦ w s t * y s t) :=
          (hwC.comp (continuous_id.prodMk continuous_const)).mul
            (hyC.comp (continuous_id.prodMk continuous_const))
        exact hc.intervalIntegrable 0 1
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have hc_w : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, w s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ w s t) (hwC.comp (continuous_snd.prodMk continuous_fst)) 0 1
    have hc_wy : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, w s t * y s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ w s t * y s t)
        ((hwC.comp (continuous_snd.prodMk continuous_fst)).mul
          (hyC.comp (continuous_snd.prodMk continuous_fst))) 0 1
    have hi_w : IntervalIntegrable (fun t : ℝ ↦ (1 - y₀) * ∫ s in (0 : ℝ)..1, w s t)
        volume (-a) a := by
      have hc : Continuous (fun t : ℝ ↦ (1 - y₀) * ∫ s in (0 : ℝ)..1, w s t) :=
        continuous_const.mul hc_w
      exact hc.intervalIntegrable (-a) a
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi_w (hc_wy.intervalIntegrable (-a) a),
      intervalIntegral.integral_const_mul, hw_one]
    change Real.exp y₀ * ((1 - y₀) * 1 + y₀) = Real.exp y₀
    ring
  linarith

private lemma continuous_nonneg_double_integral_zero_imp {a : ℝ} (ha : 0 < a) {μ : ℝ → ℝ → ℝ}
    (hμC : Continuous (Function.uncurry μ))
    (hμ_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ a → 0 ≤ μ s t)
    (hzero : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t = 0) :
    ∀ t ∈ Icc (-a) a, ∀ s ∈ Icc (0 : ℝ) 1, μ s t = 0 := by
  have hI_nn : ∀ t ∈ Icc (-a) a, 0 ≤ ∫ s in (0 : ℝ)..1, μ s t := fun t ht ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hμ_nn s hs t (abs_le.mpr ht)
  have hI_cont : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, μ s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ μ s t)
      (hμC.comp (continuous_snd.prodMk continuous_fst)) 0 1
  have hI_zero : ∀ t ∈ Icc (-a) a, ∫ s in (0 : ℝ)..1, μ s t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ∫ s in (0 : ℝ)..1, μ s t := lt_of_le_of_ne (hI_nn t ht) (Ne.symm hne)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (hI_cont.continuousAt (x := t)) ((∫ s in (0 : ℝ)..1, μ s t) / 2) (by positivity)
    set c := max (-a) (t - δ / 2)
    set d := min a (t + δ / 2)
    have hcd : c < d := lt_min (max_lt (by linarith) (by linarith [ht.2]))
      (max_lt (by linarith [ht.1]) (by linarith))
    have hge_int : (d - c) * ((∫ s in (0 : ℝ)..1, μ s t) / 2) ≤
        ∫ τ in (-a)..a, ∫ s in (0 : ℝ)..1, μ s τ := by
      have h1 : (d - c) * ((∫ s in (0 : ℝ)..1, μ s t) / 2) ≤
          ∫ τ in c..d, ∫ s in (0 : ℝ)..1, μ s τ := by
        have hconst : ∫ _τ in c..d, ((∫ s in (0 : ℝ)..1, μ s t) / 2) =
            (d - c) * ((∫ s in (0 : ℝ)..1, μ s t) / 2) := by simp; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
          (hI_cont.intervalIntegrable c d) fun τ hτ ↦ ?_
        have hdist : dist τ t < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_trans (le_max_right (-a) (t - δ / 2)) hτ.1],
            by linarith [le_trans hτ.2 (min_le_right a (t + δ / 2))]⟩
        have hd := hδ_ball hdist
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      have h2 : 0 ≤ ∫ τ in (-a)..c, ∫ s in (0 : ℝ)..1, μ s τ :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun τ hτ ↦
          hI_nn τ ⟨hτ.1, hτ.2.trans (hcd.le.trans (min_le_left _ _))⟩
      have h3 : 0 ≤ ∫ τ in d..a, ∫ s in (0 : ℝ)..1, μ s τ :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun τ hτ ↦
          hI_nn τ ⟨(le_max_left _ _).trans (hcd.le.trans hτ.1), hτ.2⟩
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hI_cont.intervalIntegrable (μ := volume) (-a) c)
        (hI_cont.intervalIntegrable (μ := volume) c d)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hI_cont.intervalIntegrable (μ := volume) (-a) d)
        (hI_cont.intervalIntegrable (μ := volume) d a)
      linarith
    have hpos_prod : 0 < (d - c) * ((∫ s in (0 : ℝ)..1, μ s t) / 2) :=
      mul_pos (by linarith) (by positivity)
    linarith
  intro t ht s hs
  have hs_cont : Continuous (fun σ ↦ μ σ t) :=
    hμC.comp (continuous_id.prodMk continuous_const)
  by_contra hne
  have hpos : 0 < μ s t := lt_of_le_of_ne (hμ_nn s hs t (abs_le.mpr ht)) (Ne.symm hne)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (hs_cont.continuousAt (x := s)) (μ s t / 2) (by positivity)
  set c := max (0 : ℝ) (s - δ / 2)
  set d := min (1 : ℝ) (s + δ / 2)
  have hcd : c < d := lt_min (max_lt zero_lt_one (by linarith [hs.2]))
    (max_lt (by linarith [hs.1]) (by linarith))
  have hge : (d - c) * (μ s t / 2) ≤ ∫ σ in (0 : ℝ)..1, μ σ t := by
    have h1 : (d - c) * (μ s t / 2) ≤ ∫ σ in c..d, μ σ t := by
      have hconst : ∫ _σ in c..d, (μ s t / 2) = (d - c) * (μ s t / 2) := by simp; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
        (hs_cont.intervalIntegrable c d) fun σ hσ ↦ ?_
      have hdist : dist σ s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_trans (le_max_right (0 : ℝ) (s - δ / 2)) hσ.1],
          by linarith [le_trans hσ.2 (min_le_right (1 : ℝ) (s + δ / 2))]⟩
      have hd := hδ_ball hdist
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have h2 : 0 ≤ ∫ σ in (0 : ℝ)..c, μ σ t :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun σ hσ ↦
        hμ_nn σ ⟨hσ.1, hσ.2.trans (hcd.le.trans (min_le_left _ _))⟩ t (abs_le.mpr ht)
    have h3 : 0 ≤ ∫ σ in d..1, μ σ t :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun σ hσ ↦
        hμ_nn σ ⟨(le_max_left _ _).trans (hcd.le.trans hσ.1), hσ.2⟩ t (abs_le.mpr ht)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hs_cont.intervalIntegrable (μ := volume) 0 c)
      (hs_cont.intervalIntegrable (μ := volume) c d)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hs_cont.intervalIntegrable (μ := volume) 0 d)
      (hs_cont.intervalIntegrable (μ := volume) d 1)
    linarith
  have hpos_prod : 0 < (d - c) * (μ s t / 2) := mul_pos (by linarith) (by positivity)
  linarith [hI_zero t ht]

private noncomputable def rOfFn (ρ t : ℝ) : ℝ := ρ * Real.exp (-2 * Real.pi * |t|)

private lemma rOfFn_pos {ρ : ℝ} (hρ0 : 0 < ρ) (t : ℝ) : 0 < rOfFn ρ t := by
  dsimp [rOfFn]; positivity

private lemma rOfFn_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) : rOfFn ρ t < 1 := by
  dsimp [rOfFn]
  have he : Real.exp (-2 * Real.pi * |t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
  nlinarith

private noncomputable def birkhoffLogKernel (ρ β : ℝ) (b : ℕ) (x s t : ℝ) : ℝ :=
  (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s)

private lemma continuous_birkhoffLogKernel_comp {α : Type*} [TopologicalSpace α]
    {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b : ℕ)
    {fx fs ft : α → ℝ} (hfx : Continuous fx) (hfs : Continuous fs) (hft : Continuous ft) :
    Continuous (fun p ↦ birkhoffLogKernel ρ β b (fx p) (fs p) (ft p)) := by
  refine continuous_const.mul (continuous_sum_range fun j _ ↦ ?_)
  exact continuous_logKernel_comp
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp hft))))
    ((hfx.add continuous_const).sub hfs)
    (fun p ↦ (rOfFn_pos hρ0 (ft p)).le) (fun p ↦ rOfFn_lt_one hρ0 hρ1 (ft p))

private lemma birkhoff_potential_exp_moment_le {a ρ β M lam₀ : ℝ} {μ : ℝ → ℝ → ℝ}
    {a₀ : ℤ} {b : ℕ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hM : 0 < M)
    (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2))
    (hμC : Continuous (Function.uncurry μ))
    (hμ_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ a → 0 ≤ μ s t)
    (hΛ_pos : 0 < ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t)
    (hμ_mass : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t ≤ 128 * M / a)
    (hlam₀_eq : lam₀ = a * (b : ℝ) / (1024 * M)) :
    let SP : ℝ → ℝ := fun x ↦ (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
      μ s t * birkhoffLogKernel ρ β b x s t
    Continuous SP ∧ ∫ x in (0 : ℝ)..1, Real.exp (lam₀ * (-SP x)) ≤ 10 * (b : ℝ) := by
  intro SP
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set Λ : ℝ := ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t
  have hlam₀_pos : 0 < lam₀ := by rw [hlam₀_eq]; positivity
  have hcoeff_le : lam₀ * Λ / (2 * Real.pi) ≤ (b : ℝ) / 48 := by
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc lam₀ * Λ / (2 * Real.pi)
        ≤ lam₀ * (128 * M / a) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμ_mass hlam₀_pos.le) (by positivity)
      _ ≤ lam₀ * (128 * M / a) / 6 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pi
      _ = (b : ℝ) / 48 := by rw [hlam₀_eq]; field_simp [ha.ne', hM.ne']; ring
  set p : ℝ := (lam₀ * Λ / (2 * Real.pi)) / ((b : ℝ) / 48)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one (by positivity)]; exact hcoeff_le
  let w : ℝ → ℝ → ℝ := fun s t ↦ μ s t / Λ
  have hwC : Continuous (Function.uncurry w) := hμC.div_const Λ
  have hw_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-a) a, 0 ≤ w s t := fun s hs t ht ↦
    div_nonneg (hμ_nn s hs t (abs_le.mpr ht)) hΛ_pos.le
  have hw_one : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t = 1 := by
    simp_rw [w, intervalIntegral.integral_div]
    change Λ / Λ = 1
    exact div_self hΛ_pos.ne'
  let F : ℝ → ℝ → ℝ → ℝ := fun x s t ↦
    w s t * (1 + Real.exp (((b : ℝ) / 48) * (-birkhoffLogKernel ρ β b x s t)))
  have hFC_comp : ∀ {α : Type} [TopologicalSpace α] {fx fs ft : α → ℝ},
      Continuous fx → Continuous fs → Continuous ft →
      Continuous (fun q ↦ F (fx q) (fs q) (ft q)) := fun hfx hfs hft ↦
    (hwC.comp (hfs.prodMk hft)).mul (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul (continuous_birkhoffLogKernel_comp hρ0 hρ1 b hfx hfs hft).neg)))
  have hSP_cont : Continuous SP := by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x t ↦ ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t)
        ?_ (-a) a)
    have harg : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        μ q.2 q.1.2 * birkhoffLogKernel ρ β b q.1.1 q.2 q.1.2) :=
      (hμC.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
        (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
          (continuous_fst.comp continuous_fst) continuous_snd (continuous_snd.comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (xt : ℝ × ℝ) s ↦ μ s xt.2 * birkhoffLogKernel ρ β b xt.1 s xt.2)
      harg 0 1
  refine ⟨hSP_cont, ?_⟩
  have hjensen : ∀ x : ℝ, Real.exp (lam₀ * (-SP x)) ≤
      ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, F x s t := by
    intro x
    let y : ℝ → ℝ → ℝ := fun s t ↦ (lam₀ * Λ / (2 * Real.pi)) * (-birkhoffLogKernel ρ β b x s t)
    have hyC : Continuous (Function.uncurry y) :=
      continuous_const.mul (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
        continuous_const continuous_fst continuous_snd).neg
    have harg_eq : lam₀ * (-SP x) = ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * y s t := by
      have hrew : ∀ t : ℝ,
          ∫ s in (0 : ℝ)..1, w s t * y s t =
          -(lam₀ * (1 / (2 * Real.pi))) *
            ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t := by
        intro t
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [w, y]; field_simp [hΛ_pos.ne']
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul]
      dsimp only [SP]; ring
    rw [harg_eq]
    refine (exp_weighted_double_integral_le ha hwC hyC hw_nn hw_one).trans ?_
    have hc1_arg : Continuous (fun q : ℝ × ℝ ↦ w q.2 q.1 * Real.exp (y q.2 q.1)) :=
      (hwC.comp (continuous_snd.prodMk continuous_fst)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
            continuous_const continuous_snd continuous_fst).neg))
    have hc1 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, w s t * Real.exp (y s t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ w s t * Real.exp (y s t)) hc1_arg 0 1
    have hc2_arg : Continuous (fun q : ℝ × ℝ ↦ F x q.2 q.1) :=
      hFC_comp continuous_const continuous_snd continuous_fst
    have hc2 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, F x s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ F x s t) hc2_arg 0 1
    refine intervalIntegral.integral_mono_on (by linarith)
      (hc1.intervalIntegrable (-a) a) (hc2.intervalIntegrable (-a) a) fun t ht ↦ ?_
    have hs1 : Continuous (fun s : ℝ ↦ w s t * Real.exp (y s t)) :=
      (hwC.comp (continuous_id.prodMk continuous_const)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
            continuous_const continuous_id continuous_const).neg))
    have hs2 : Continuous (fun s : ℝ ↦ F x s t) :=
      hFC_comp continuous_const continuous_id continuous_const
    refine intervalIntegral.integral_mono_on zero_le_one (hs1.intervalIntegrable 0 1)
      (hs2.intervalIntegrable 0 1) fun s hs ↦ ?_
    dsimp only [F]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn s hs t ht)
    set z : ℝ := ((b : ℝ) / 48) * (-birkhoffLogKernel ρ β b x s t)
    have hy_eq : y s t = p * z := by dsimp only [y, p, z]; field_simp [hb_pos.ne']
    rw [hy_eq]
    by_cases hz : 0 ≤ z
    · have : p * z ≤ z := mul_le_of_le_one_left hz hp1
      linarith [Real.exp_le_exp.mpr this]
    · have : p * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_not_ge hz)
      linarith [Real.exp_le_exp.mpr this, Real.exp_zero, Real.exp_pos z]
  have hG_cont : Continuous (fun xt : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F xt.1 s xt.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (xt : ℝ × ℝ) s ↦ F xt.1 s xt.2)
      (hFC_comp (continuous_fst.comp continuous_fst) continuous_snd
        (continuous_snd.comp continuous_fst)) 0 1
  have h1 : ∫ x in (0 : ℝ)..1, Real.exp (lam₀ * (-SP x)) ≤
      ∫ x in (0 : ℝ)..1, ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, F x s t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((Real.continuous_exp.comp (continuous_const.mul hSP_cont.neg)).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x t ↦ ∫ s in (0 : ℝ)..1, F x s t) hG_cont (-a) a)
        |>.intervalIntegrable 0 1)
      fun x _ ↦ hjensen x
  have hswap1 : (∫ x in (0 : ℝ)..1, ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, F x s t) =
      ∫ t in (-a)..a, ∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F x s t := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    have hint : Integrable (fun xt : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, F xt.1 s xt.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (-a) a))) := by
      rw [Measure.prod_restrict]
      exact (hG_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le zero_le_one] at hint
    exact MeasureTheory.integral_integral_swap hint
  have hswap2 : ∀ t : ℝ,
      (∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F x s t) =
      ∫ s in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x s t := fun t ↦ by
    have hFtC : Continuous (fun xs : ℝ × ℝ ↦ F xs.1 xs.2 t) :=
      hFC_comp continuous_fst continuous_snd continuous_const
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hint : Integrable (fun xs : ℝ × ℝ ↦ F xs.1 xs.2 t)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hFtC.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  have hx_inner : ∀ t ∈ Icc (-a) a, ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, F x s t ≤ w s t * (10 * (b : ℝ)) := by
    intro t ht s hs
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn s hs t ht)
    have hexp_c : Continuous (fun x : ℝ ↦
        Real.exp (((b : ℝ) / 48) * (-birkhoffLogKernel ρ β b x s t))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
          continuous_id continuous_const continuous_const).neg)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hexp_c.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    let g : ℝ → ℝ := fun u ↦ Real.exp (((b : ℝ) / 48) *
      (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel (rOfFn ρ t) (u + (j : ℝ) * β))))
    have hg_per : Function.Periodic g 1 := by
      intro u; dsimp only [g]; congr 4; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show u + 1 + (j : ℝ) * β = (u + (j : ℝ) * β) + 1 by ring, logKernel_periodic]
    have hshift_eq : (∫ x in (0 : ℝ)..1,
          Real.exp (((b : ℝ) / 48) * (-birkhoffLogKernel ρ β b x s t))) =
        ∫ u in (0 : ℝ)..1, g u := by
      have heq : (fun x ↦ Real.exp (((b : ℝ) / 48) * (-birkhoffLogKernel ρ β b x s t))) =
          fun x ↦ g (x - s) := by
        ext x; dsimp only [g, birkhoffLogKernel]; congr 4
        refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
      rw [heq, intervalIntegral.integral_comp_sub_right g s (a := (0 : ℝ)) (b := 1), zero_sub]
      have := hg_per.intervalIntegral_add_eq (-s) 0
      rw [zero_add] at this
      have h1s : 1 - s = -s + 1 := by ring
      rw [h1s]; exact this
    rw [hshift_eq]
    have h9b := integral_exp_birkhoffAvg_logKernel_le (rOfFn_pos hρ0 t) (rOfFn_lt_one hρ0 hρ1 t)
      hb hcop happrox
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    linarith
  have houter_c : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x s t) := by
    have hFst : Continuous (fun ts : ℝ × ℝ ↦ ∫ x in (0 : ℝ)..1, F x ts.2 ts.1) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun (ts : ℝ × ℝ) x ↦ F x ts.2 ts.1)
        (hFC_comp continuous_snd (continuous_snd.comp continuous_fst)
          (continuous_fst.comp continuous_fst)) 0 1
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ ∫ x in (0 : ℝ)..1, F x s t) hFst 0 1
  have hw_outer_c : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, w s t * (10 * (b : ℝ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ w s t * (10 * (b : ℝ)))
      ((hwC.comp (continuous_snd.prodMk continuous_fst)).mul continuous_const) 0 1
  calc ∫ x in (0 : ℝ)..1, Real.exp (lam₀ * (-SP x))
      ≤ ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x s t := by
        rw [hswap1] at h1; simpa only [hswap2] using h1
    _ ≤ ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, w s t * (10 * (b : ℝ)) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (houter_c.intervalIntegrable (-a) a) (hw_outer_c.intervalIntegrable (-a) a)
          fun t ht ↦ ?_
        have hs1 : Continuous (fun s ↦ ∫ x in (0 : ℝ)..1, F x s t) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := volume) (f := fun s x ↦ F x s t)
            (hFC_comp continuous_snd continuous_fst continuous_const) 0 1
        have hs2 : Continuous (fun s ↦ w s t * (10 * (b : ℝ))) :=
          (hwC.comp (continuous_id.prodMk continuous_const)).mul continuous_const
        exact intervalIntegral.integral_mono_on zero_le_one (hs1.intervalIntegrable 0 1)
          (hs2.intervalIntegrable 0 1) fun s hs ↦ hx_inner t ht s hs
    _ = 10 * (b : ℝ) := by
        simp_rw [intervalIntegral.integral_mul_const]
        rw [hw_one, one_mul]

private lemma subharmonic_birkhoff_ldt {u : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M a r₀ : ℝ} (hM : 0 < M) (ha : 0 < a) (hr₀ : 0 < r₀)
    (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ))
    {β : ℝ} {a₀ : ℤ} {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2))
    {ε : ℝ} (hε : 0 < ε)
    (hscale : 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) +
      (2 + 16 / a) * M / (a ^ 2 * (b : ℝ)) ≤ ε / 2) :
    volume {x ∈ Ioc (0 : ℝ) 1 |
      |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
        ∫ s in (0 : ℝ)..1, u s 0| > ε} ≤
      ENNReal.ofReal (10 * (b : ℝ) * Real.exp (-(a * (b : ℝ) * ε / (4096 * M)))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨ρ, μ, H, hρ0, hρ1, hμC, hμ_nn, hμ_mass, _hHC, _hHper, hrepr, hHbirk⟩ :=
    subharmonic_abel_representation hu hper hM ha hr₀ hnn hle hsub (by positivity : 0 < ε / 4)
  set Λ : ℝ := ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t
  have hΛ_nn : 0 ≤ Λ :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hμ_nn s hs t (abs_le.mpr ht)
  let P : ℝ → ℝ := fun x ↦ (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
    μ s t * logKernel (rOfFn ρ t) (x - s)
  let SP : ℝ → ℝ := fun x ↦ (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
    μ s t * birkhoffLogKernel ρ β b x s t
  have hSP_eq : ∀ x : ℝ, (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, P (x + (j : ℝ) * β) = SP x := by
    intro x
    have hinner : ∀ t : ℝ,
        (1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
          (∫ s in (0 : ℝ)..1, μ s t * logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s)) =
        ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t := by
      intro t
      have hi : ∀ j < b, IntervalIntegrable
          (fun s : ℝ ↦ μ s t * logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s)) volume 0 1 :=
        fun j _ ↦ by
          have hc : Continuous (fun s : ℝ ↦
              μ s t * logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s)) :=
            (hμC.comp (continuous_id.prodMk continuous_const)).mul
              ((continuous_logKernel (rOfFn_pos hρ0 t).le (rOfFn_lt_one hρ0 hρ1 t)).comp
                (continuous_const.sub continuous_id))
          exact hc.intervalIntegrable 0 1
      rw [← intervalIntegral_sum_range hi, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [birkhoffLogKernel]; rw [← Finset.mul_sum]; ring
    dsimp only [P, SP]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    have houter : ∀ j < b, IntervalIntegrable
        (fun t ↦ ∫ s in (0 : ℝ)..1, μ s t * logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s))
        volume (-a) a := fun j _ ↦ by
      have hc : Continuous (fun p : ℝ × ℝ ↦ μ p.2 p.1 * logKernel (rOfFn ρ p.1)
          (x + (j : ℝ) * β - p.2)) :=
        (hμC.comp (continuous_snd.prodMk continuous_fst)).mul
          (continuous_logKernel_comp
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_abs.comp continuous_fst))))
            (continuous_const.sub continuous_snd)
            (fun p ↦ (rOfFn_pos hρ0 p.1).le) (fun p ↦ rOfFn_lt_one hρ0 hρ1 p.1))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ μ s t * logKernel (rOfFn ρ t) (x + (j : ℝ) * β - s))
        hc (0 : ℝ) 1).intervalIntegrable (-a) a
    rw [← intervalIntegral_sum_range houter, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hinner t
  have hSP_le : ∀ x : ℝ, SP x ≤ 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) := by
    intro x
    have hSϕ_le : ∀ s t, birkhoffLogKernel ρ β b x s t ≤ 60 * Real.log ((b : ℝ) + 1) / (b : ℝ) :=
      fun s t ↦ by
        have hrew : birkhoffLogKernel ρ β b x s t =
            (1 / (b : ℝ)) *
              ∑ j ∈ Finset.range b, logKernel (rOfFn ρ t) ((x - s) + (j : ℝ) * β) := by
          dsimp only [birkhoffLogKernel]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
        rw [hrew]
        exact birkhoffAvg_logKernel_le (rOfFn_pos hρ0 t) (rOfFn_lt_one hρ0 hρ1 t)
          hb hcop happrox (x - s)
    have h2 : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t ≤
        (60 * Real.log ((b : ℝ) + 1) / (b : ℝ)) * Λ := by
      have hc_arg1 : Continuous (fun p : ℝ × ℝ ↦ μ p.2 p.1 * birkhoffLogKernel ρ β b x p.2 p.1) :=
        (hμC.comp (continuous_snd.prodMk continuous_fst)).mul
          (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
            continuous_const continuous_snd continuous_fst)
      have hc1 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := fun t s ↦ μ s t * birkhoffLogKernel ρ β b x s t) hc_arg1 0 1
      have hc_arg2 : Continuous (fun p : ℝ × ℝ ↦
          μ p.2 p.1 * (60 * Real.log ((b : ℝ) + 1) / (b : ℝ))) :=
        (hμC.comp (continuous_snd.prodMk continuous_fst)).mul continuous_const
      have hc2 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1,
          μ s t * (60 * Real.log ((b : ℝ) + 1) / (b : ℝ))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := fun t s ↦ μ s t * (60 * Real.log ((b : ℝ) + 1) / (b : ℝ)))
          hc_arg2 0 1
      calc ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t * birkhoffLogKernel ρ β b x s t
          ≤ ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
              μ s t * (60 * Real.log ((b : ℝ) + 1) / (b : ℝ)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hc1.intervalIntegrable (-a) a) (hc2.intervalIntegrable (-a) a) fun t ht ↦ ?_
            have hs1 : Continuous (fun s : ℝ ↦ μ s t * birkhoffLogKernel ρ β b x s t) :=
              (hμC.comp (continuous_id.prodMk continuous_const)).mul
                (continuous_birkhoffLogKernel_comp hρ0 hρ1 b
                  continuous_const continuous_id continuous_const)
            have hs2 : Continuous (fun s : ℝ ↦
                μ s t * (60 * Real.log ((b : ℝ) + 1) / (b : ℝ))) :=
              hc_arg2.comp (continuous_const.prodMk continuous_id)
            exact intervalIntegral.integral_mono_on zero_le_one (hs1.intervalIntegrable 0 1)
              (hs2.intervalIntegrable 0 1) fun s hs ↦
                mul_le_mul_of_nonneg_left (hSϕ_le s t) (hμ_nn s hs t (abs_le.mpr ht))
        _ = (60 * Real.log ((b : ℝ) + 1) / (b : ℝ)) * Λ := by
            simp_rw [intervalIntegral.integral_mul_const]
            rw [mul_comm]
    have hlog_pos : 0 ≤ Real.log ((b : ℝ) + 1) := (one_lt_log_add_one hb).le.trans' zero_le_one
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    dsimp only [SP]
    calc (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
            μ s t * birkhoffLogKernel ρ β b x s t
        ≤ (1 / (2 * Real.pi)) * ((60 * Real.log ((b : ℝ) + 1) / (b : ℝ)) * (128 * M / a)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hμ_mass (by positivity)))
            (by positivity)
      _ ≤ (1 / 6 : ℝ) * ((60 * Real.log ((b : ℝ) + 1) / (b : ℝ)) * (128 * M / a)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h2pi) (by positivity)
      _ = 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) := by
          field_simp [ha.ne', hb_pos.ne']; ring
  let bad : Set ℝ := {x ∈ Ioc (0 : ℝ) 1 |
    |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
      ∫ s in (0 : ℝ)..1, u s 0| > ε}
  have hbad_imp : ∀ x ∈ bad, ε / 4 < -SP x := by
    intro x hx
    have havg_err : |((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
        ∫ s in (0 : ℝ)..1, u s 0) -
        ((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, H (x + (j : ℝ) * β)) + SP x)| ≤ ε / 4 := by
      have hrew : ((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
          ∫ s in (0 : ℝ)..1, u s 0) -
          ((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, H (x + (j : ℝ) * β)) + SP x) =
          (1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
            ((u (x + (j : ℝ) * β) 0 - ∫ s in (0 : ℝ)..1, u s 0) -
              (H (x + (j : ℝ) * β) + P (x + (j : ℝ) * β))) := by
        rw [← hSP_eq x]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        rw [mul_sub, mul_sub, mul_add, ← mul_assoc, one_div_mul_cancel hb_pos.ne', one_mul]
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (b : ℝ))]
      calc (1 / (b : ℝ)) * |∑ j ∈ Finset.range b,
              ((u (x + (j : ℝ) * β) 0 - ∫ s in (0 : ℝ)..1, u s 0) -
                (H (x + (j : ℝ) * β) + P (x + (j : ℝ) * β)))|
          ≤ (1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
              |(u (x + (j : ℝ) * β) 0 - ∫ s in (0 : ℝ)..1, u s 0) -
                (H (x + (j : ℝ) * β) + P (x + (j : ℝ) * β))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (b : ℝ)) * ∑ _j ∈ Finset.range b, (ε / 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hrepr (x + (j : ℝ) * β))
              (by positivity)
        _ = ε / 4 := by simp [hb_pos.ne']
    have hH := hHbirk β a₀ b hb hcop happrox x
    have hP := hSP_le x
    have hlog_nn : 0 ≤ Real.log ((b : ℝ) + 1) := (one_lt_log_add_one hb).le.trans' zero_le_one
    have hPbound_nn : 0 ≤ 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) := by positivity
    have hx_gt : ε < |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
        ∫ s in (0 : ℝ)..1, u s 0| := hx.2
    have h1 := (abs_le.mp havg_err).1
    have h2 := (abs_le.mp havg_err).2
    have hH1 := (abs_le.mp hH).1
    have hH2 := (abs_le.mp hH).2
    rcases lt_abs.mp hx_gt with hpos | hneg <;> linarith
  rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛ_pos
  · have hbad_empty : bad = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hμ_zero := continuous_nonneg_double_integral_zero_imp ha hμC hμ_nn hΛ0.symm
      have hSP0 : SP x = 0 := by
        dsimp only [SP]
        have hzero : ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
            μ s t * birkhoffLogKernel ρ β b x s t = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
          · simp
          · rw [uIcc_of_le (by linarith)] at ht
            rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
            · simp
            · rw [uIcc_of_le zero_le_one] at hs
              rw [hμ_zero t ht s hs, zero_mul]
        rw [hzero, mul_zero]
      linarith [hbad_imp x hx]
    change volume bad ≤ _
    rw [hbad_empty, measure_empty]; exact bot_le
  · set lam₀ : ℝ := a * (b : ℝ) / (1024 * M)
    have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; positivity
    obtain ⟨hSP_cont, hexp_int_le⟩ := birkhoff_potential_exp_moment_le ha hρ0 hρ1 hM hb hcop
      happrox hμC hμ_nn hΛ_pos hμ_mass rfl
    have hbad_sub : bad ⊆ Ioc (0 : ℝ) 1 := fun _ hx ↦ hx.1
    have hbad_fin : volume bad ≠ ∞ :=
      ne_top_of_le_ne_top (by simp) (measure_mono hbad_sub)
    have hmeas_bad : MeasurableSet bad := by
      have hu0_cont : Continuous (fun x ↦
          |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
            ∫ s in (0 : ℝ)..1, u s 0|) :=
        ((continuous_const.mul (continuous_sum_range fun j _ ↦
          hu.comp ((continuous_id.add continuous_const).prodMk continuous_const))).sub
          continuous_const).abs
      exact measurableSet_Ioc.inter (isOpen_lt continuous_const hu0_cont).measurableSet
    have hint_Ioc : IntegrableOn (fun x ↦ Real.exp (lam₀ * (-SP x))) (Ioc (0 : ℝ) 1) volume :=
      (Real.continuous_exp.comp (continuous_const.mul hSP_cont.neg)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hmarkov : Real.exp (lam₀ * (ε / 4)) * (volume bad).toReal ≤ 10 * (b : ℝ) := by
      have h1 : Real.exp (lam₀ * (ε / 4)) * (volume bad).toReal =
          ∫ _x in bad, Real.exp (lam₀ * (ε / 4)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      have h2 : ∫ _x in bad, Real.exp (lam₀ * (ε / 4)) ≤
          ∫ x in bad, Real.exp (lam₀ * (-SP x)) := by
        refine setIntegral_mono_on (integrableOn_const hbad_fin) (hint_Ioc.mono_set hbad_sub)
          hmeas_bad fun x hx ↦ ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbad_imp x hx).le hlam₀_pos.le)
      have h3 : ∫ x in bad, Real.exp (lam₀ * (-SP x)) ≤
          ∫ x in Ioc (0 : ℝ) 1, Real.exp (lam₀ * (-SP x)) :=
        setIntegral_mono_set hint_Ioc (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
          (Eventually.of_forall hbad_sub)
      have h4 : ∫ x in Ioc (0 : ℝ) 1, Real.exp (lam₀ * (-SP x)) =
          ∫ x in (0 : ℝ)..1, Real.exp (lam₀ * (-SP x)) :=
        (intervalIntegral.integral_of_le zero_le_one).symm
      linarith
    have hvol_le : (volume bad).toReal ≤
        10 * (b : ℝ) * Real.exp (-(a * (b : ℝ) * ε / (4096 * M))) := by
      have hexp_eq : lam₀ * (ε / 4) = a * (b : ℝ) * ε / (4096 * M) := by dsimp [lam₀]; ring
      rw [hexp_eq] at hmarkov
      have hle := (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
      rwa [div_eq_mul_inv, ← Real.exp_neg] at hle
    calc volume bad = ENNReal.ofReal (volume bad).toReal :=
          (ENNReal.ofReal_toReal hbad_fin).symm
      _ ≤ ENNReal.ofReal (10 * (b : ℝ) * Real.exp (-(a * (b : ℝ) * ε / (4096 * M)))) :=
          ENNReal.ofReal_le_ofReal hvol_le

/-! ### 2. Uniform Subharmonicity and Large Deviations for Analytic Cocycles -/

private lemma complexIterate_ofReal_eq_qpIterate (β : ℝ) (A : ℂ → SL2ℂ) (N : ℕ) (x : ℝ) :
    TransferCocycle.complexIterate β A N (x : ℂ) =
      TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ) x := by
  induction N with
  | zero => simp [TransferCocycle.complexIterate_zero, TransferCocycle.qpIterate_zero]
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, ih]
    have hcoc := TransferCocycle.qpIterate_add β (fun t : ℝ ↦ A (t : ℂ)) 1 (k : ℤ) x
    rw [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hcoc
    rw [hcoc, TransferCocycle.qpIterate_one]
    congr 2; push_cast; ring

private lemma complexIterate_periodic {δ₀ β : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A) (N : ℕ) {z : ℂ}
    (hz : z ∈ TransferCocycle.horizontalStrip δ₀) :
    TransferCocycle.complexIterate β A N (z + 1) = TransferCocycle.complexIterate β A N z := by
  induction N with
  | zero => simp [TransferCocycle.complexIterate_zero]
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, TransferCocycle.complexIterate_succ, ih]
    congr 1
    rw [show z + 1 + (k : ℂ) * (β : ℂ) = (z + (k : ℂ) * (β : ℂ)) + 1 by ring]
    have hmem : z + (k : ℂ) * (β : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
      rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
      simpa [Complex.add_im, Complex.mul_im] using hz
    exact hA.2.2 _ hmem

private lemma log_norm_complexIterate_le_mul {δ₀ M β : ℝ} {A : ℂ → SL2ℂ}
    (hbound : ∀ z : ℂ, |z.im| ≤ (7 / 8 : ℝ) * δ₀ → Real.log ‖(A z : Mat2ℂ)‖ ≤ M)
    (N : ℕ) {z : ℂ} (hz : |z.im| ≤ (7 / 8 : ℝ) * δ₀) :
    Real.log ‖(TransferCocycle.complexIterate β A N z : Mat2ℂ)‖ ≤ (N : ℝ) * M := by
  induction N with
  | zero =>
    have h1 : ‖((1 : SL2ℂ) : Mat2ℂ)‖ = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_one,
        ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1]
      have hid : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Mat2ℂ) =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by ext v i; simp
      rw [hid, ContinuousLinearMap.norm_id]
    rw [Nat.cast_zero, TransferCocycle.complexIterate_zero, h1, Real.log_one]; simp
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have hpos1 : 0 < ‖(A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos2 : 0 < ‖(TransferCocycle.complexIterate β A k z : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hpos12 : 0 < ‖((A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ) *
        (TransferCocycle.complexIterate β A k z : Mat2ℂ))‖ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hsub : Real.log ‖((A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ) *
        (TransferCocycle.complexIterate β A k z : Mat2ℂ))‖ ≤
        Real.log ‖(A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ)‖ +
          Real.log ‖(TransferCocycle.complexIterate β A k z : Mat2ℂ)‖ := by
      rw [← Real.log_mul hpos1.ne' hpos2.ne']
      exact Real.log_le_log hpos12 (Matrix.l2_opNorm_mul _ _)
    have him : |(z + (k : ℂ) * (β : ℂ)).im| ≤ (7 / 8 : ℝ) * δ₀ := by
      simpa [Complex.add_im, Complex.mul_im] using hz
    have hstep := hbound (z + (k : ℂ) * (β : ℂ)) him
    rw [Nat.cast_succ, add_mul, one_mul]; linarith

private lemma exists_clm_norm_eq (M : Mat2ℂ) (hM : 1 ≤ ‖M‖) :
    ∃ L : Mat2ℂ →L[ℂ] ℂ, L M = (‖M‖ : ℂ) ∧ ∀ N : Mat2ℂ, ‖L N‖ ≤ ‖N‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hT_norm : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).exists_isMaxOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ (continuous_norm.comp T.continuous).continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
  have hTv_eq : ‖T v‖ = ‖M‖ := by
    refine le_antisymm (by simpa [hT_norm, hv_norm] using T.le_opNorm v) ?_
    rw [← hT_norm]; refine T.opNorm_le_bound (norm_nonneg (T v)) fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy'S : (((‖y‖ : ℂ)⁻¹) • y) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
      have hle : ‖T (((‖y‖ : ℂ)⁻¹) • y)‖ ≤ ‖T v‖ := isMaxOn_iff.mp hvmax _ hy'S
      rw [T.map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le] at hle
      rw [mul_comm]; exact (inv_mul_le_iff₀ hy_pos).mp hle
  have hTv_pos : 0 < ‖T v‖ := by linarith
  let u : EuclideanSpace ℂ (Fin 2) := ((‖T v‖ : ℂ)⁻¹) • (T v)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      inv_mul_cancel₀ hTv_pos.ne']
  let E : Mat2ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap
  refine ⟨(innerSL ℂ u).comp
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) v).comp E), ?_, fun N ↦ ?_⟩
  · change ⟪((‖T v‖ : ℂ)⁻¹) • T v, T v⟫_ℂ = (‖M‖ : ℂ)
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    have hne : (‖T v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTv_pos.ne'
    exact (by field_simp : (‖T v‖ : ℂ)⁻¹ * (‖T v‖ : ℂ) ^ 2 = (‖T v‖ : ℂ)).trans (by rw [hTv_eq])
  · change ‖⟪u, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N v⟫_ℂ‖ ≤ ‖N‖
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hu_norm, one_mul, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N]
    simpa [hv_norm] using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) N).le_opNorm v

private lemma local_circleAverage_log_norm {F : ℂ → SL2ℂ} {z₀ : ℂ} {r₀ r : ℝ}
    (hr : r ∈ Ioo 0 r₀)
    (hF_diff : DifferentiableOn ℂ (fun z ↦ (F (z₀ + z) : Mat2ℂ)) (Metric.ball 0 r₀))
    (hF_close : ∀ w ∈ Metric.ball (0 : ℂ) r₀, ‖(F (z₀ + w) : Mat2ℂ) - (F z₀ : Mat2ℂ)‖ < 1 / 2) :
    Real.log ‖(F z₀ : Mat2ℂ)‖ ≤
      Real.circleAverage (fun w ↦ Real.log ‖(F (z₀ + w) : Mat2ℂ)‖) 0 r := by
  have hM1 : 1 ≤ ‖(F z₀ : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _
  obtain ⟨L, hLM, hLle⟩ := exists_clm_norm_eq (F z₀ : Mat2ℂ) hM1
  let g : ℂ → ℂ := fun w ↦ L (F (z₀ + w))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r₀) := by
    refine (?_ : Differentiable ℂ fun M : Mat2ℂ ↦ L M).comp_differentiableOn hF_diff
    rw [show (fun M : Mat2ℂ ↦ L M) = fun M : Mat2ℂ ↦
        ∑ i : Fin 2, ∑ j : Fin 2, M i j * L (Matrix.single i j 1) by
      ext M; conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp_rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
        ext a b; simp [Matrix.single], L.map_smul, smul_eq_mul]]
    fun_prop
  have hg_re : ∀ w ∈ Metric.ball (0 : ℂ) r₀, 1 / 2 < (g w).re := fun w hw ↦ by
    have hgw : ‖g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ)‖ < 1 / 2 := by
      rw [show g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ) = L ((F (z₀ + w) : Mat2ℂ) - (F z₀ : Mat2ℂ)) by
        rw [map_sub, hLM]]
      exact (hLle _).trans_lt (hF_close w hw)
    have hre : |(g w).re - ‖(F z₀ : Mat2ℂ)‖| < 1 / 2 :=
      (by simp : |(g w).re - ‖(F z₀ : Mat2ℂ)‖| = |(g w - (‖(F z₀ : Mat2ℂ)‖ : ℂ)).re|) ▸
        (Complex.abs_re_le_norm _).trans_lt hgw
    linarith [(abs_lt.mp hre).1, hM1]
  have hlogg_diff : DifferentiableOn ℂ (Complex.log ∘ g) (Metric.ball 0 r₀) := fun w hw ↦
    (((hg_diff w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hg_re w hw])))).differentiableWithinAt
  have habs_r : |r| = r := abs_of_pos hr.1
  have hcl_sub : closure (Metric.ball (0 : ℂ) |r|) ⊆ Metric.ball 0 r₀ := by
    rw [habs_r]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
  have hmval : Real.circleAverage (Complex.log ∘ g) 0 r = Complex.log (g 0) :=
    DiffContOnCl.circleAverage
      ⟨hlogg_diff.mono (Metric.ball_subset_ball (by linarith [habs_r, hr.2])),
        hlogg_diff.continuousOn.mono hcl_sub⟩
  have hsph_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
  have hcomm := Complex.reCLM.circleAverage_comp_comm
    ((hlogg_diff.continuousOn.mono hsph_sub).circleIntegrable hr.1.le)
  change Real.circleAverage (fun w ↦ (Complex.log (g w)).re) 0 r =
    (Real.circleAverage (Complex.log ∘ g) 0 r).re at hcomm
  rw [← (by
    rw [hcomm, hmval, show g 0 = (‖(F z₀ : Mat2ℂ)‖ : ℂ) by dsimp [g]; rw [add_zero, hLM],
      Complex.log_re, Complex.norm_real, Real.norm_of_nonneg (by linarith)] :
      Real.circleAverage (fun w ↦ (Complex.log (g w)).re) 0 r = Real.log ‖(F z₀ : Mat2ℂ)‖)]
  refine Real.circleAverage_mono
    ((Complex.reCLM.continuous.comp_continuousOn (hlogg_diff.continuousOn.mono hsph_sub))
      |>.circleIntegrable hr.1.le)
    ((ContinuousOn.log (continuous_norm.comp_continuousOn (hF_diff.continuousOn.mono hsph_sub))
      fun _ _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))).circleIntegrable hr.1.le)
    fun w hw ↦ ?_
  rw [habs_r] at hw; rw [Complex.log_re]
  exact Real.log_le_log (by linarith [hg_re w (hsph_sub hw), Complex.re_le_norm (g w)]) (hLle _)

private lemma log_norm_qpIterate_shift_diff_le {M β : ℝ} {A : ℝ → SL2ℂ}
    (hbound : ∀ x : ℝ, Real.log ‖(A x : Mat2ℂ)‖ ≤ M) (N j : ℕ) (x : ℝ) :
    |Real.log ‖(TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β) : Mat2ℂ)‖ -
      Real.log ‖(TransferCocycle.qpIterate β A (N : ℤ) x : Mat2ℂ)‖| ≤ 2 * (j : ℝ) * M := by
  have hadd1 := TransferCocycle.qpIterate_add β A (N : ℤ) (j : ℤ) x
  have hadd2 := TransferCocycle.qpIterate_add β A (j : ℤ) (N : ℤ) x
  have hcomm : (N : ℤ) + (j : ℤ) = (j : ℤ) + (N : ℤ) := add_comm _ _
  have hrel : TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β) *
      TransferCocycle.qpIterate β A (j : ℤ) x =
      TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β) *
      TransferCocycle.qpIterate β A (N : ℤ) x := by
    have h1 : TransferCocycle.qpIterate β A ((N : ℤ) + (j : ℤ)) x =
        TransferCocycle.qpIterate β A ((j : ℤ) + (N : ℤ)) x := by rw [hcomm]
    simpa [Int.cast_natCast] using hadd1.symm.trans (h1.trans hadd2)
  have hlog_mul : ∀ g₁ g₂ : SL2ℂ,
      Real.log ‖((g₁ * g₂ : SL2ℂ) : Mat2ℂ)‖ ≤
        Real.log ‖(g₁ : Mat2ℂ)‖ + Real.log ‖(g₂ : Mat2ℂ)‖ := by
    intro g₁ g₂
    have hp1 : 0 < ‖(g₁ : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe g₁)
    have hp2 : 0 < ‖(g₂ : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe g₂)
    have hp12 : 0 < ‖((g₁ * g₂ : SL2ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (g₁ * g₂))
    rw [← Real.log_mul hp1.ne' hp2.ne']
    exact Real.log_le_log hp12
      (by rw [Matrix.SpecialLinearGroup.coe_mul]; exact Matrix.l2_opNorm_mul _ _)
  have hinv_le : ∀ g : SL2ℂ,
      Real.log ‖((g⁻¹ : SL2ℂ) : Mat2ℂ)‖ = Real.log ‖(g : Mat2ℂ)‖ := fun g ↦ by
    rw [Matrix.SpecialLinearGroup.l2_opNorm_coe_inv]
  have hj1 := log_norm_qpIterate_le_mul β hbound j x
  have hj2 := log_norm_qpIterate_le_mul β hbound j (x + (N : ℝ) * β)
  rw [abs_le]; constructor
  · have hEq : TransferCocycle.qpIterate β A (N : ℤ) x =
        (TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β))⁻¹ *
        (TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β) *
          TransferCocycle.qpIterate β A (j : ℤ) x) := by
      rw [hrel, inv_mul_cancel_left]
    have h1 := hlog_mul (TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β))⁻¹
      (TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β) *
        TransferCocycle.qpIterate β A (j : ℤ) x)
    have h2 := hlog_mul (TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β))
      (TransferCocycle.qpIterate β A (j : ℤ) x)
    rw [← hEq, hinv_le] at h1
    linarith
  · have hEq : TransferCocycle.qpIterate β A (N : ℤ) (x + (j : ℝ) * β) =
        (TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β) *
          TransferCocycle.qpIterate β A (N : ℤ) x) *
        (TransferCocycle.qpIterate β A (j : ℤ) x)⁻¹ := by
      rw [← hrel, mul_inv_cancel_right]
    have h1 := hlog_mul (TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β) *
        TransferCocycle.qpIterate β A (N : ℤ) x)
      (TransferCocycle.qpIterate β A (j : ℤ) x)⁻¹
    have h2 := hlog_mul (TransferCocycle.qpIterate β A (j : ℤ) (x + (N : ℝ) * β))
      (TransferCocycle.qpIterate β A (N : ℤ) x)
    rw [← hEq, hinv_le] at h1
    linarith

/-- Bourgain–Goldstein finite-scale large deviation estimate for analytic `1`-periodic
$\mathrm{SL}(2, \mathbb{C})$ cocycles along any frequency $\beta$ with a coprime rational
approximant $|\beta - a_0 / b| \le 2 / b^2$. -/
theorem analytic_cocycle_ldt {δ₀ M β ε : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    (hM : 0 < M)
    (hbound : ∀ z : ℂ, |z.im| ≤ (7 / 8 : ℝ) * δ₀ → Real.log ‖(A z : Mat2ℂ)‖ ≤ M)
    {a₀ : ℤ} {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N)
    (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2))
    (hε : 0 < ε)
    (hshift : 2 * (b : ℝ) * M / (N : ℝ) ≤ ε / 2)
    (hscale : 2560 * M * Real.log ((b : ℝ) + 1) / (δ₀ * (b : ℝ)) +
      (8 + 128 / δ₀) * M / (δ₀ ^ 2 * (b : ℝ)) ≤ ε / 4) :
    volume {x ∈ Ioc (0 : ℝ) 1 |
      |(1 / (N : ℝ)) *
          Real.log ‖(TransferCocycle.qpIterate β (fun x : ℝ ↦ A (x : ℂ)) (N : ℤ) x : Mat2ℂ)‖ -
        qpLogNormAvg β (fun x : ℝ ↦ A (x : ℂ)) N| > ε} ≤
      ENNReal.ofReal (10 * (b : ℝ) * Real.exp (-(δ₀ * (b : ℝ) * ε / (16384 * M)))) := by
  have hδ₀ : 0 < δ₀ := hA.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set R : ℝ := (7 / 8 : ℝ) * δ₀
  let clamp : ℝ → ℝ := fun y ↦ max (-R) (min R y)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ y : ℝ, |clamp y| ≤ R := fun y ↦ by
    dsimp [clamp]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by dsimp [R]; linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ y : ℝ, |y| ≤ R → clamp y = y := fun y hy ↦ by
    have h := abs_le.mp hy
    dsimp [clamp]; rw [min_eq_right h.2, max_eq_right h.1]
  let u : ℝ → ℝ → ℝ := fun x y ↦
    (1 / (N : ℝ)) * Real.log ‖(TransferCocycle.complexIterate β A N
      ((x : ℂ) + (clamp y : ℂ) * Complex.I) : Mat2ℂ)‖
  have hstrip : ∀ x y : ℝ,
      ((x : ℂ) + (clamp y : ℂ) * Complex.I) ∈ TransferCocycle.horizontalStrip δ₀ :=
    fun x y ↦ by
      rw [TransferCocycle.mem_horizontalStrip]
      have him : ((x : ℂ) + (clamp y : ℂ) * Complex.I).im = clamp y := by simp
      rw [him]; exact (hclamp_abs y).trans_lt (by dsimp [R]; linarith)
  have hu_cont : Continuous (Function.uncurry u) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (clamp p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)).mul continuous_const)
    have hmat : Continuous (fun p : ℝ × ℝ ↦
        (TransferCocycle.complexIterate β A N
          ((p.1 : ℂ) + (clamp p.2 : ℂ) * Complex.I) : Mat2ℂ)) :=
      (TransferCocycle.differentiableOn_complexIterate hA N).continuousOn.comp_continuous hmap
        fun p ↦ hstrip p.1 p.2
    exact continuous_const.mul (Continuous.log (continuous_norm.comp hmat) fun _ ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)))
  have hu_per : ∀ x y : ℝ, u (x + 1) y = u x y := fun x y ↦ by
    dsimp [u]
    have hadd : ((x + 1 : ℝ) : ℂ) + (clamp y : ℂ) * Complex.I =
        ((x : ℂ) + (clamp y : ℂ) * Complex.I) + 1 := by push_cast; ring
    rw [hadd, complexIterate_periodic hA N (hstrip x y)]
  have hu_nn : ∀ x y : ℝ, 0 ≤ u x y := fun x y ↦
    mul_nonneg (by positivity)
      (Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  have hu_le : ∀ x y : ℝ, u x y ≤ M := fun x y ↦ by
    dsimp [u]
    have him : |((x : ℂ) + (clamp y : ℂ) * Complex.I).im| ≤ (7 / 8 : ℝ) * δ₀ := by
      simpa using hclamp_abs y
    have h1 := log_norm_complexIterate_le_mul (β := β) hbound N him
    rw [one_div, inv_mul_le_iff₀ hN_pos]; linarith
  set a : ℝ := δ₀ / 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set d : ℝ := δ₀ / 16
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let K : Set ((ℝ × ℝ) × ℂ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-((3 / 4 : ℝ) * δ₀)) ((3 / 4 : ℝ) * δ₀)) ×ˢ Metric.closedBall (0 : ℂ) d
  let Φ : (ℝ × ℝ) × ℂ → Mat2ℂ := fun p ↦
    (TransferCocycle.complexIterate β A N ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I + p.2) : Mat2ℂ)
  have hΦ_mem : ∀ p ∈ K,
      ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I + p.2) ∈ TransferCocycle.horizontalStrip δ₀ := by
    intro p hp
    have hy : |p.1.2| ≤ (3 / 4 : ℝ) * δ₀ := abs_le.mpr hp.1.2
    have hw : ‖p.2‖ ≤ d := mem_closedBall_zero_iff.mp hp.2
    have him : |((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I + p.2).im| ≤ |p.1.2| + ‖p.2‖ :=
      (by simp : ((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I + p.2).im = p.1.2 + p.2.im) ▸
        (abs_add_le p.1.2 p.2.im).trans (by gcongr; exact Complex.abs_im_le_norm p.2)
    rw [TransferCocycle.mem_horizontalStrip]; dsimp [d] at hw; linarith
  have hΦ_cont : ContinuousOn Φ K :=
    (TransferCocycle.differentiableOn_complexIterate hA N).continuousOn.comp
      (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_fst)).mul continuous_const)).add
        continuous_snd).continuousOn hΦ_mem
  obtain ⟨δ_u, hδ_u_pos, hΦ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_closedBall 0 d)).uniformContinuousOn_of_continuous hΦ_cont) (1 / 2) (by norm_num)
  set r₀ : ℝ := min (d / 2) (δ_u / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hd_pos) (half_pos hδ_u_pos)
  have hr₀_le_d : r₀ ≤ d := (min_le_left _ _).trans (half_le_self hd_pos.le)
  have hr₀_lt_δu : r₀ < δ_u := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_u_pos)
  have hu_sub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ) := by
    intro x y hy r hr
    have hy34 : |y| ≤ (3 / 4 : ℝ) * δ₀ := by dsimp [a] at hy; linarith
    have hclamp_y : clamp y = y := hclamp_eq y (hy34.trans (by dsimp [R]; linarith))
    set x' : ℝ := Int.fract x
    have hx'_mem : x' ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hper_int : ∀ (n : ℤ) (z : ℂ), z ∈ TransferCocycle.horizontalStrip δ₀ →
        TransferCocycle.complexIterate β A N (z + (n : ℂ)) =
          TransferCocycle.complexIterate β A N z := by
      intro n z hz
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have hzk : z + ((k : ℕ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
          rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
          simpa [Complex.add_im] using hz
        rw [show z + ((((k : ℤ) + 1 : ℤ) : ℂ)) = (z + ((k : ℕ) : ℂ)) + 1 by push_cast; ring,
          complexIterate_periodic hA N hzk, ← Int.cast_natCast k, ih]
      | pred k ih =>
        have hzk : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) ∈ TransferCocycle.horizontalStrip δ₀ := by
          rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
          simpa [Complex.add_im] using hz
        have h1 := complexIterate_periodic (β := β) hA N hzk
        rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by push_cast; ring]
          at h1
        rw [← h1, ih]
    set z₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    set z₀' : ℂ := (x' : ℂ) + (y : ℂ) * Complex.I
    have hz_shift : ∀ w : ℂ, ‖w‖ ≤ d →
        TransferCocycle.complexIterate β A N (z₀ + w) =
          TransferCocycle.complexIterate β A N (z₀' + w) := fun w hw ↦ by
      have hx_eq : x = x' + (⌊x⌋ : ℝ) := by dsimp [x']; linarith [Int.floor_add_fract x]
      have hcx : (x : ℂ) = (x' : ℂ) + (⌊x⌋ : ℂ) := by exact_mod_cast hx_eq
      have hrew : z₀ + w = (z₀' + w) + (⌊x⌋ : ℂ) := by
        dsimp only [z₀, z₀']; rw [hcx]; ring
      have hz'_mem : z₀' + w ∈ TransferCocycle.horizontalStrip δ₀ := by
        have him : |(z₀' + w).im| ≤ |y| + ‖w‖ :=
          (by simp [z₀'] : (z₀' + w).im = y + w.im) ▸
            (abs_add_le y w.im).trans (by gcongr; exact Complex.abs_im_le_norm w)
        rw [TransferCocycle.mem_horizontalStrip]; dsimp [d] at hw; linarith
      rw [hrew, hper_int ⌊x⌋ (z₀' + w) hz'_mem]
    have hF_diff : DifferentiableOn ℂ
        (fun w ↦ (TransferCocycle.complexIterate β A N (z₀ + w) : Mat2ℂ)) (Metric.ball 0 r₀) := by
      refine (TransferCocycle.differentiableOn_complexIterate hA N).comp
        ((differentiableOn_const z₀).add differentiableOn_id) fun w hw ↦ ?_
      have hw_le : ‖w‖ ≤ d := (mem_ball_zero_iff.mp hw).le.trans hr₀_le_d
      have him : |(z₀ + w).im| ≤ |y| + ‖w‖ :=
        (by simp [z₀] : (z₀ + w).im = y + w.im) ▸
          (abs_add_le y w.im).trans (by gcongr; exact Complex.abs_im_le_norm w)
      rw [TransferCocycle.mem_horizontalStrip]; dsimp [d] at hw_le; linarith
    have hF_close : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        ‖(TransferCocycle.complexIterate β A N (z₀ + w) : Mat2ℂ) -
          (TransferCocycle.complexIterate β A N z₀ : Mat2ℂ)‖ < 1 / 2 := fun w hw ↦ by
      have hw_norm := mem_ball_zero_iff.mp hw
      rw [hz_shift w (hw_norm.le.trans hr₀_le_d), show z₀ = z₀ + 0 by ring,
        hz_shift 0 (by rw [norm_zero]; exact hd_pos.le), add_zero]
      have hd_xw : dist ((x', y), w) ((x', y), (0 : ℂ)) < δ_u := by
        rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg w)]
        exact hw_norm.trans hr₀_lt_δu
      simpa [Φ, z₀', dist_eq_norm] using hΦ_unif ((x', y), w)
        ⟨⟨hx'_mem, abs_le.mp hy34⟩, mem_closedBall_zero_iff.mpr (hw_norm.le.trans hr₀_le_d)⟩
        ((x', y), 0) ⟨⟨hx'_mem, abs_le.mp hy34⟩, by simp [hd_pos.le]⟩ hd_xw
    have havg := local_circleAverage_log_norm hr hF_diff hF_close
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    have hu_z0 : u x y =
        (1 / (N : ℝ)) * Real.log ‖(TransferCocycle.complexIterate β A N z₀ : Mat2ℂ)‖ := by
      dsimp only [u, z₀]; rw [hclamp_y]
    rw [hu_z0]
    have hr_le_d : r ≤ d := hr.2.le.trans hr₀_le_d
    have hcongr : ∫ θ in (0 : ℝ)..2 * Real.pi,
          u (x + r * Real.cos θ) (y + r * Real.sin θ) =
        (1 / (N : ℝ)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.log ‖(TransferCocycle.complexIterate β A N (z₀ + circleMap 0 r θ) : Mat2ℂ)‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hyθ : |y + r * Real.sin θ| ≤ R := by
        have hsin : |r * Real.sin θ| ≤ d := by
          rw [abs_mul, abs_of_pos hr.1]
          exact (mul_le_of_le_one_right hr.1.le (Real.abs_sin_le_one θ)).trans hr_le_d
        exact (abs_add_le y (r * Real.sin θ)).trans (by dsimp [R, d] at hsin ⊢; linarith)
      dsimp only [u]; rw [hclamp_eq _ hyθ]
      have harg : ((x + r * Real.cos θ : ℝ) : ℂ) + ((y + r * Real.sin θ : ℝ) : ℂ) * Complex.I =
          z₀ + circleMap 0 r θ := by
        rw [circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        dsimp only [z₀]; push_cast; ring
      rw [harg]
    rw [hcongr]
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    linarith
  have hscale' : 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) +
      (2 + 16 / a) * M / (a ^ 2 * (b : ℝ)) ≤ (ε / 2) / 2 := by
    have h1 : 1280 * M * Real.log ((b : ℝ) + 1) / (a * (b : ℝ)) =
        2560 * M * Real.log ((b : ℝ) + 1) / (δ₀ * (b : ℝ)) := by
      dsimp [a]; field_simp [hδ₀.ne', hb_pos.ne']; ring
    have h2 : (2 + 16 / a) * M / (a ^ 2 * (b : ℝ)) =
        (8 + 128 / δ₀) * M / (δ₀ ^ 2 * (b : ℝ)) := by
      dsimp [a]; field_simp [hδ₀.ne', hb_pos.ne']; ring
    linarith
  have hbirk := subharmonic_birkhoff_ldt hu_cont hu_per hM ha_pos hr₀_pos hu_nn hu_le hu_sub
    hb hcop happrox (by positivity : 0 < ε / 2) hscale'
  have hexp_eq : a * (b : ℝ) * (ε / 2) / (4096 * M) = δ₀ * (b : ℝ) * ε / (16384 * M) := by
    dsimp [a]; ring
  rw [hexp_eq] at hbirk
  have hu0_eq : ∀ x : ℝ, u x 0 = (1 / (N : ℝ)) *
      Real.log ‖(TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ) x : Mat2ℂ)‖ := by
    intro x; dsimp only [u]
    rw [hclamp_eq 0 (by rw [abs_zero]; dsimp [R]; positivity), Complex.ofReal_zero, zero_mul,
      add_zero, complexIterate_ofReal_eq_qpIterate]
  have havg_eq : ∫ s in (0 : ℝ)..1, u s 0 =
      qpLogNormAvg β (fun t : ℝ ↦ A (t : ℂ)) N := by
    simp_rw [hu0_eq]
    rw [intervalIntegral.integral_const_mul, qpLogNormAvg_def]; ring
  have hA0_bound : ∀ x : ℝ, Real.log ‖(A (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦
    hbound (x : ℂ) (by rw [Complex.ofReal_im, abs_zero]; positivity)
  have hsub_set : {x ∈ Ioc (0 : ℝ) 1 |
      |(1 / (N : ℝ)) *
          Real.log ‖(TransferCocycle.qpIterate β (fun x : ℝ ↦ A (x : ℂ)) (N : ℤ) x : Mat2ℂ)‖ -
        qpLogNormAvg β (fun x : ℝ ↦ A (x : ℂ)) N| > ε} ⊆
      {x ∈ Ioc (0 : ℝ) 1 |
      |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
        ∫ s in (0 : ℝ)..1, u s 0| > ε / 2} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hclose : |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) - u x 0| ≤
        2 * (b : ℝ) * M / (N : ℝ) := by
      have hrew : (1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) - u x 0 =
          (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, (u (x + (j : ℝ) * β) 0 - u x 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, one_div, inv_mul_cancel₀ hb_pos.ne', one_mul]
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (b : ℝ))]
      calc (1 / (b : ℝ)) * |∑ j ∈ Finset.range b, (u (x + (j : ℝ) * β) 0 - u x 0)|
          ≤ (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, |u (x + (j : ℝ) * β) 0 - u x 0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (b : ℝ)) * ∑ _j ∈ Finset.range b, (2 * (b : ℝ) * M / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
            rw [Finset.mem_range] at hj
            rw [hu0_eq, hu0_eq, ← mul_sub, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
            have hd := log_norm_qpIterate_shift_diff_le (β := β) hA0_bound N j x
            have hjb : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj.le
            have h2jm : 2 * (j : ℝ) * M ≤ 2 * (b : ℝ) * M := by nlinarith
            have hstep : (1 / (N : ℝ)) *
                |Real.log ‖(TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ)
                  (x + (j : ℝ) * β) : Mat2ℂ)‖ -
                Real.log ‖(TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ)
                  x : Mat2ℂ)‖| ≤ (1 / (N : ℝ)) * (2 * (b : ℝ) * M) :=
              mul_le_mul_of_nonneg_left (hd.trans h2jm) (by positivity)
            have hmul_eq : (1 / (N : ℝ)) * (2 * (b : ℝ) * M) = 2 * (b : ℝ) * M / (N : ℝ) := by ring
            exact hstep.trans_eq hmul_eq
        _ = 2 * (b : ℝ) * M / (N : ℝ) := by simp [hb_pos.ne']
    have hx_gt : ε < |u x 0 - ∫ s in (0 : ℝ)..1, u s 0| := by
      rw [hu0_eq x, havg_eq]; exact hx.2
    have htri : |u x 0 - ∫ s in (0 : ℝ)..1, u s 0| ≤
        |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) - u x 0| +
        |(1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
          ∫ s in (0 : ℝ)..1, u s 0| := by
      have h1 := abs_add_le
        (u x 0 - (1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0))
        ((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0) -
          ∫ s in (0 : ℝ)..1, u s 0)
      rw [sub_add_sub_cancel] at h1
      rwa [abs_sub_comm (u x 0)
        ((1 / (b : ℝ)) * (∑ j ∈ Finset.range b, u (x + (j : ℝ) * β) 0))] at h1
    linarith
  exact (measure_mono hsub_set).trans hbirk

end

end Dynamics
