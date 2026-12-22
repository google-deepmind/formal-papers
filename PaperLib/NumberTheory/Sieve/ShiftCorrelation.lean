module

public import PaperLib.NumberTheory.Sieve.ShiftZetaApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Shifted Goldston–Yıldırım Interval Correlation Asymptotic

This module combines the Fourier–Laplace identity and uniform zeta-ratio approximation from
`PaperLib.NumberTheory.Sieve.ShiftZetaApprox` with lattice-box congruence discrepancy to
establish `Dynamics.abs_shiftBoxAvg_gyMajorantInt_sub_one_le`, the uniform interval correlation
asymptotic for products of `gyMajorantInt` along pairwise distinct one-variable integer shifts
$h_i$, with singular-series error controlled by `Dynamics.shiftSingularSum w h`.

## Main declarations

* `Dynamics.abs_shiftBoxAvg_gyMajorantInt_sub_one_le`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Real Complex
open scoped BigOperators Topology

/-! ### Section 1: Multivariate Integral Evaluation for One-Variable Shifts -/

private lemma setIntegral_tail_prod_le {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (t : ℕ) (M : ℝ) :
    ∫ ξ in ({ξ : Fin t → ℝ × ℝ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M})ᶜ,
        (∏ i : Fin t, f (ξ i).1 * f (ξ i).2) ≤
      2 * (t : ℝ) * (∫ x : ℝ, f x) ^ (2 * t - 1) * ∫ x in {x : ℝ | M < |x|}, f x := by
  cases t with
  | zero => simp
  | succ t0 =>
    let S : Set (Fin (t0 + 1) → ℝ × ℝ) := {ξ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M}
    have hS_meas : MeasurableSet S := by
      have heq : S = ⋂ i : Fin (t0 + 1),
          ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Iic M) ∩
          ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Iic M) := by ext ξ; simp [S]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.inter
        (measurableSet_Iic.preimage (continuous_abs.comp
          (continuous_fst.comp (continuous_apply i))).measurable)
        (measurableSet_Iic.preimage (continuous_abs.comp
          (continuous_snd.comp (continuous_apply i))).measurable)
    let g : (Fin (t0 + 1) → ℝ × ℝ) → ℝ := fun ξ ↦ ∏ i, f (ξ i).1 * f (ξ i).2
    have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Finset.prod_nonneg fun _ _ ↦ mul_nonneg (hf_nn _) (hf_nn _)
    have hg_int : Integrable g :=
      Integrable.fintype_prod (E := ℝ × ℝ) (fun _ ↦ hf_int.mul_prod hf_int)
    let A1 : Fin (t0 + 1) → Set (Fin (t0 + 1) → ℝ × ℝ) := fun i ↦ {ξ | M < |(ξ i).1|}
    let A2 : Fin (t0 + 1) → Set (Fin (t0 + 1) → ℝ × ℝ) := fun i ↦ {ξ | M < |(ξ i).2|}
    have hA1_m : ∀ i, MeasurableSet (A1 i) := fun i ↦ by
      change MeasurableSet ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Ioi M)
      exact measurableSet_Ioi.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_apply i :
          Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
    have hA2_m : ∀ i, MeasurableSet (A2 i) := fun i ↦ by
      change MeasurableSet ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Ioi M)
      exact measurableSet_Ioi.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_apply i :
          Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
    have hpw : ∀ ξ, Sᶜ.indicator g ξ ≤
        ∑ i : Fin (t0 + 1), ((A1 i).indicator g ξ + (A2 i).indicator g ξ) := fun ξ ↦ by
      by_cases hξ : ξ ∈ Sᶜ
      · rw [Set.indicator_of_mem hξ]
        have hex : ∃ i : Fin (t0 + 1), M < |(ξ i).1| ∨ M < |(ξ i).2| := by
          have hξ' : ¬ ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M := hξ
          simpa only [not_forall, not_and_or, not_le] using hξ'
        obtain ⟨i₀, hi₀⟩ := hex
        have hle0 : g ξ ≤ (A1 i₀).indicator g ξ + (A2 i₀).indicator g ξ := by
          rcases hi₀ with h1 | h2
          · rw [Set.indicator_of_mem (s := A1 i₀) h1]
            linarith [Set.indicator_nonneg (fun x _ ↦ hg_nn x) (s := A2 i₀) ξ]
          · rw [Set.indicator_of_mem (s := A2 i₀) h2]
            linarith [Set.indicator_nonneg (fun x _ ↦ hg_nn x) (s := A1 i₀) ξ]
        exact hle0.trans (Finset.single_le_sum (fun i _ ↦ add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)
          (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)) (Finset.mem_univ i₀))
      · rw [Set.indicator_of_notMem hξ]
        exact Finset.sum_nonneg fun _ _ ↦ add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _) (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)
    have hT_meas : MeasurableSet ({x : ℝ | M < |x|}) :=
      measurableSet_Ioi.preimage continuous_abs.measurable
    have hpair_ff : ∫ p : ℝ × ℝ, f p.1 * f p.2 = (∫ x : ℝ, f x) ^ 2 := by
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (μ := volume) (ν := volume), sq]
    have heval : ∀ (i₀ : Fin (t0 + 1)) (A : Set (Fin (t0 + 1) → ℝ × ℝ)) (g1 g2 : ℝ → ℝ),
        (∀ ξ, A.indicator g ξ = ∏ i : Fin (t0 + 1),
          (if i = i₀ then g1 (ξ i).1 * g2 (ξ i).2 else f (ξ i).1 * f (ξ i).2)) →
        (∫ x : ℝ, g1 x) * (∫ x : ℝ, g2 x) = (∫ x : ℝ, f x) * ∫ x in {x : ℝ | M < |x|}, f x →
        ∫ ξ, A.indicator g ξ =
          (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := by
      intro i₀ A g1 g2 hfactor hprod_g
      let fac : Fin (t0 + 1) → ℝ × ℝ → ℝ := fun i p ↦
        if i = i₀ then g1 p.1 * g2 p.2 else f p.1 * f p.2
      simp_rw [hfactor]
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (E := fun _ : Fin (t0 + 1) ↦ ℝ × ℝ) fac, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest :
          ∏ i ∈ Finset.univ.erase i₀, (∫ p : ℝ × ℝ, fac i p) = (∫ x : ℝ, f x) ^ (2 * t0) := by
        rw [Finset.prod_congr rfl fun i hi ↦ by
          simp only [fac, (Finset.mem_erase.mp hi).1, ↓reduceIte]; exact hpair_ff]
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, mul_comm 2 t0]
      have hhead : ∫ p : ℝ × ℝ, fac i₀ p = (∫ x : ℝ, f x) * ∫ x in {x : ℝ | M < |x|}, f x := by
        simp only [fac, ↓reduceIte]
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (μ := volume) (ν := volume),
          hprod_g]
      rw [hrest, hhead, show 2 * (t0 + 1) - 1 = 2 * t0 + 1 by omega, pow_succ]; ring
    have he1 : ∀ i₀, ∫ ξ, (A1 i₀).indicator g ξ =
        (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := fun i₀ ↦
      heval i₀ (A1 i₀) ({x : ℝ | M < |x|}.indicator f) f (fun ξ ↦ by
        by_cases h1 : M < |(ξ i₀).1|
        · rw [Set.indicator_of_mem (s := A1 i₀) h1]
          exact Finset.prod_congr rfl fun i _ ↦ by
            split_ifs with hi
            · subst hi; rw [Set.indicator_of_mem (s := {x : ℝ | M < |x|}) h1]
            · rfl
        · rw [Set.indicator_of_notMem (s := A1 i₀) h1]
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp [Set.indicator_of_notMem (show (ξ i₀).1 ∉ {x : ℝ | M < |x|} from h1)])).symm)
        (by rw [MeasureTheory.integral_indicator hT_meas, mul_comm])
    have he2 : ∀ i₀, ∫ ξ, (A2 i₀).indicator g ξ =
        (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := fun i₀ ↦
      heval i₀ (A2 i₀) f ({x : ℝ | M < |x|}.indicator f) (fun ξ ↦ by
        by_cases h2 : M < |(ξ i₀).2|
        · rw [Set.indicator_of_mem (s := A2 i₀) h2]
          exact Finset.prod_congr rfl fun i _ ↦ by
            split_ifs with hi
            · subst hi; rw [Set.indicator_of_mem (s := {x : ℝ | M < |x|}) h2]
            · rfl
        · rw [Set.indicator_of_notMem (s := A2 i₀) h2]
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp [Set.indicator_of_notMem (show (ξ i₀).2 ∉ {x : ℝ | M < |x|} from h2)])).symm)
        (by rw [MeasureTheory.integral_indicator hT_meas])
    rw [← MeasureTheory.integral_indicator hS_meas.compl]
    calc ∫ ξ, Sᶜ.indicator g ξ
        ≤ ∫ ξ, ∑ i : Fin (t0 + 1), ((A1 i).indicator g ξ + (A2 i).indicator g ξ) :=
          MeasureTheory.integral_mono (hg_int.indicator hS_meas.compl)
            (MeasureTheory.integrable_finsetSum _ fun i _ ↦
              (hg_int.indicator (hA1_m i)).add (hg_int.indicator (hA2_m i))) hpw
      _ = ∑ i : Fin (t0 + 1), ((∫ ξ, (A1 i).indicator g ξ) + (∫ ξ, (A2 i).indicator g ξ)) :=
          (MeasureTheory.integral_finsetSum _ fun i _ ↦
            (hg_int.indicator (hA1_m i)).add (hg_int.indicator (hA2_m i))).trans
            (Finset.sum_congr rfl fun i _ ↦
              MeasureTheory.integral_add (hg_int.indicator (hA1_m i))
                (hg_int.indicator (hA2_m i)))
      _ = 2 * ((t0 + 1 : ℕ) : ℝ) * (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) *
            ∫ x in {x : ℝ | M < |x|}, f x := by
          simp_rw [he1, he2]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring

private lemma aestronglyMeasurable_sieveDirichletSum_shift {t w W b₀ R : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hR : 2 ≤ R)
    (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W) (hbW : Nat.Coprime b₀ W) :
    AEStronglyMeasurable (fun ξ : Fin t → ℝ × ℝ ↦
      sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun K (ξ : Fin t → ℝ × ℝ) ↦
      ∏ p ∈ Nat.primesBelow K, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2))
    (fun K ↦ Continuous.aestronglyMeasurable (continuous_finsetProd _ fun p hp ↦ ?_)) ?_
  · have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesBelow hp).pos
    simp only [localEulerFactor_def]
    refine continuous_finsetSum _ fun e _ ↦ continuous_finsetSum _ fun e' _ ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
    have h1 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
        if e i = 1 then -((p : ℂ) ^ (-gyScaledFreq R (ξ i).1)) else 1 := by
      split_ifs
      · exact ((continuous_natCast_cpow_neg_gyScaledFreq (R := R) hp1).comp
          (continuous_fst.comp (continuous_apply i))).neg
      · exact continuous_const
    have h2 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
        if e' i = 1 then -((p : ℂ) ^ (-gyScaledFreq R (ξ i).2)) else 1 := by
      split_ifs
      · exact ((continuous_natCast_cpow_neg_gyScaledFreq (R := R) hp1).comp
          (continuous_snd.comp (continuous_apply i))).neg
      · exact continuous_const
    exact h1.mul h2
  · exact Filter.Eventually.of_forall fun ξ ↦
      tendsto_prod_localEulerFactor_shift hh hW_dvd hbW (inv_pos.mpr hlogR)
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)

private lemma gyMainTarget_eq_pow {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    ∫ ξ : Fin t → ℝ × ℝ,
      ∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
      (gyNormConst m : ℂ) ^ t := by
  let g : ℝ × ℝ → ℂ := fun p ↦
    gyWeight m p.1 * gyWeight m p.2 *
      ((gyFreq p.1 * gyFreq p.2) / (gyFreq p.1 + gyFreq p.2))
  change ∫ ξ : Fin t → ℝ × ℝ, (∏ i : Fin t, g (ξ i)) = (gyNormConst m : ℂ) ^ t
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (E := ℝ × ℝ) g, Fintype.card_fin]
  congr 1
  have hgw1 : Integrable (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) := by
    have heq : (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) =
        fun ξ ↦ (m : ℂ) * gyWeight (m - 1) ξ := funext (gyWeight_mul_gyFreq (by omega))
    rw [heq]
    exact (integrable_gyWeight (by omega)).const_mul (m : ℂ)
  have hint : Integrable g := by
    refine (hgw1.norm.mul_prod hgw1.norm).mono' ?_ ?_
    · refine (((continuous_gyWeight m).comp continuous_fst).mul
        ((continuous_gyWeight m).comp continuous_snd)).mul (Continuous.div
          ((continuous_gyFreq.comp continuous_fst).mul (continuous_gyFreq.comp continuous_snd))
          ((continuous_gyFreq.comp continuous_fst).add (continuous_gyFreq.comp continuous_snd))
          fun p h ↦ by have hre := congrArg Complex.re h; simp [gyFreq_re] at hre)
        |>.aestronglyMeasurable
    · filter_upwards with p
      have hre : (2 : ℝ) ≤ ‖gyFreq p.1 + gyFreq p.2‖ := by
        have := Complex.re_le_norm (gyFreq p.1 + gyFreq p.2)
        simp only [Complex.add_re, gyFreq_re] at this; linarith
      have hrew : g p = (gyFreq p.1 * gyWeight m p.1) * (gyFreq p.2 * gyWeight m p.2) /
          (gyFreq p.1 + gyFreq p.2) := by dsimp only [g]; ring
      rw [hrew, norm_div, norm_mul]
      exact div_le_self (by positivity) (by linarith)
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod (μ := volume) (ν := volume) g hint]
  exact gyDoubleIntegral_eq hm

private lemma norm_prod_sub_one_le_exp' {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (r : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ r i ∧ ‖a i - 1‖ ≤ r i) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ Real.exp (∑ i ∈ s, r i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Real.exp_add]
    have hx := h x (Finset.mem_insert_self x s)
    have hs := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    set P := ∏ i ∈ s, a i
    have hsplit : a x * P - 1 = (a x - 1) * (P - 1) + (a x - 1) + (P - 1) := by ring
    rw [hsplit]
    have h1 : 1 + r x ≤ Real.exp (r x) := by linarith [Real.add_one_le_exp (r x)]
    have hmul := mul_le_mul (by linarith [hx.2] : 1 + ‖a x - 1‖ ≤ Real.exp (r x))
      (by linarith : 1 + ‖P - 1‖ ≤ Real.exp (∑ i ∈ s, r i)) (by positivity) (by positivity)
    calc ‖(a x - 1) * (P - 1) + (a x - 1) + (P - 1)‖
        ≤ ‖(a x - 1) * (P - 1) + (a x - 1)‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ ‖(a x - 1) * (P - 1)‖ + ‖a x - 1‖ + ‖P - 1‖ := by
          linarith [norm_add_le ((a x - 1) * (P - 1)) (a x - 1)]
      _ = (1 + ‖a x - 1‖) * (1 + ‖P - 1‖) - 1 := by rw [norm_mul]; ring
      _ ≤ Real.exp (r x) * Real.exp (∑ i ∈ s, r i) - 1 := by linarith

private lemma core_pt_shift_bound {t m w W b₀ R : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hm2 : 2 ≤ m) (hw1 : 1 ≤ w) (hW1 : 1 ≤ W)
    (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W) (hbW : Nat.Coprime b₀ W)
    (hR : 2 ≤ R) (hlogR_ge : (1 : ℝ) ≤ Real.log (R : ℝ))
    (hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)))
    {ξ : Fin t → ℝ × ℝ}
    (hξ : ∀ i, |(ξ i).1| ≤ Real.sqrt (Real.sqrt (Real.log (R : ℝ))) ∧
      |(ξ i).2| ≤ Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) :
    let Lr : ℝ := Real.log (R : ℝ)
    let Kt : ℝ := 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t
    let E_err : ℝ := (384 * (t : ℝ)) / Real.sqrt Lr +
      4096 * (W : ℝ) * (t : ℝ) / Lr + Kt / (w : ℝ) + Kt * shiftSingularSum w h
    ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
        ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
          sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
            (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
      ∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ ≤
      (∏ i : Fin t, ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).1‖) *
        ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).2‖)) * (Real.exp E_err - 1) := by
  intro Lr Kt E_err
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hlogR_ge
  have hsqrt_pos : 0 < Real.sqrt Lr := Real.sqrt_pos.mpr hLr_pos
  set M : ℝ := Real.sqrt (Real.sqrt Lr)
  have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (by linarith)
  have hM_sq : M ^ 2 = Real.sqrt Lr := Real.sq_sqrt hsqrt_pos.le
  have hM_4 : M ^ 4 = Lr := by
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = Lr := by rw [hM_sq, Real.sq_sqrt hLr_pos.le]
  let z : Fin t → ℂ := fun i ↦ gyScaledFreq R (ξ i).1
  let z' : Fin t → ℂ := fun i ↦ gyScaledFreq R (ξ i).2
  have hz_re : ∀ i, 0 < (z i).re := fun i ↦ by rw [gyScaledFreq_re hR]; exact inv_pos.mpr hLr_pos
  have hz'_re : ∀ i, 0 < (z' i).re := fun i ↦ by rw [gyScaledFreq_re hR]; exact inv_pos.mpr hLr_pos
  have hfreq_le : ∀ x : ℝ, |x| ≤ M → ‖gyFreq x‖ ≤ 8 * M := fun x hx ↦ by
    have hsq : ‖gyFreq x‖ ^ 2 ≤ (1 + 2 * Real.pi * |x|) ^ 2 := by
      rw [norm_gyFreq_sq]
      have : (2 * Real.pi * x) ^ 2 = (2 * Real.pi * |x|) ^ 2 := by simp only [mul_pow, sq_abs]
      nlinarith [abs_nonneg x, Real.pi_pos]
    have h1 : ‖gyFreq x‖ ≤ 1 + 2 * Real.pi * |x| := by
      nlinarith [norm_nonneg (gyFreq x), show (0 : ℝ) ≤ 1 + 2 * Real.pi * |x| by positivity]
    have hpi_le : Real.pi < 3.5 := lt_trans Real.pi_lt_d2 (by norm_num)
    nlinarith [abs_nonneg x]
  have hz_norm : ∀ i, ‖z i‖ ≤ 8 / Real.sqrt Lr ∧ ‖z' i‖ ≤ 8 / Real.sqrt Lr := fun i ↦ by
    have hdiv : M / Lr ≤ 1 / Real.sqrt Lr := by
      rw [div_le_div_iff₀ hLr_pos hsqrt_pos, one_mul, ← hM_sq, ← hM_4]
      nlinarith [show M ^ 2 ≤ M ^ 3 by nlinarith]
    refine ⟨?_, ?_⟩
    · rw [norm_gyScaledFreq hR]
      calc ‖gyFreq (ξ i).1‖ / Lr ≤ (8 * M) / Lr :=
            div_le_div_of_nonneg_right (hfreq_le _ (hξ i).1) hLr_pos.le
        _ = 8 * (M / Lr) := by ring
        _ ≤ 8 / Real.sqrt Lr := (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq (by ring)
    · rw [norm_gyScaledFreq hR]
      calc ‖gyFreq (ξ i).2‖ / Lr ≤ (8 * M) / Lr :=
            div_le_div_of_nonneg_right (hfreq_le _ (hξ i).2) hLr_pos.le
        _ = 8 * (M / Lr) := by ring
        _ ≤ 8 / Real.sqrt Lr := (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_eq (by ring)
  have hz_le18 : ∀ i, ‖z i‖ ≤ 1 / 8 ∧ ‖z' i‖ ≤ 1 / 8 := fun i ↦ by
    have h8 : 8 / Real.sqrt Lr ≤ 1 / 8 := by rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith
    exact ⟨(hz_norm i).1.trans h8, (hz_norm i).2.trans h8⟩
  let Z : Fin t → ℂ := fun i ↦
    riemannZeta (1 + z i + z' i) / (riemannZeta (1 + z i) * riemannZeta (1 + z' i))
  let P : Fin t → ℂ := fun i ↦ z i * z' i / (z i + z' i)
  have hP_ne : ∀ i, P i ≠ 0 := fun i ↦
    div_ne_zero (mul_ne_zero (fun hm ↦ (hz_re i).ne' (by simp [hm]))
      (fun hm ↦ (hz'_re i).ne' (by simp [hm])))
      (fun hm ↦ by have := congrArg Complex.re hm; simp at this; linarith [hz_re i, hz'_re i])
  have hZP_ratio : ∀ i, ‖Z i / P i - 1‖ ≤ 384 / Real.sqrt Lr := fun i ↦ by
    have h1 := norm_riemannZeta_ratio_sub_le (hz_re i) (hz'_re i) (hz_le18 i).1 (hz_le18 i).2
    have hrew : Z i / P i - 1 = (Z i - P i) / P i := by field_simp [hP_ne i]
    rw [hrew, norm_div]
    calc ‖Z i - P i‖ / ‖P i‖
        ≤ (24 * (‖z i‖ + ‖z' i‖) * ‖P i‖) / ‖P i‖ := div_le_div_of_nonneg_right h1 (norm_nonneg _)
      _ = 24 * (‖z i‖ + ‖z' i‖) := mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hP_ne i))
      _ ≤ 24 * (8 / Real.sqrt Lr + 8 / Real.sqrt Lr) := by linarith [(hz_norm i).1, (hz_norm i).2]
      _ = 384 / Real.sqrt Lr := by ring
  have hZP_prod : ‖(∏ i : Fin t, Z i) - (∏ i : Fin t, P i)‖ ≤
      ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) := by
    have hrew : (∏ i : Fin t, Z i) - (∏ i : Fin t, P i) =
        (∏ i : Fin t, P i) * ((∏ i : Fin t, Z i / P i) - 1) := by
      rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ (Z i) (hP_ne i)).symm
    rw [hrew, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := norm_prod_sub_one_le_exp' Finset.univ (fun i ↦ Z i / P i)
      (fun _ ↦ 384 / Real.sqrt Lr) fun i _ ↦ ⟨by positivity, hZP_ratio i⟩
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (t : ℝ) * (384 / Real.sqrt Lr) = 384 * (t : ℝ) / Real.sqrt Lr by ring] at h1
  have hZ_norm_le : ‖∏ i : Fin t, Z i‖ ≤
      ‖∏ i : Fin t, P i‖ * Real.exp (384 * (t : ℝ) / Real.sqrt Lr) := by
    linarith [norm_sub_norm_le (∏ i : Fin t, Z i) (∏ i : Fin t, P i)]
  have hsum_zz' : ∑ i : Fin t, ‖z i‖ * ‖z' i‖ ≤ 64 * (t : ℝ) / Lr := by
    calc ∑ i : Fin t, ‖z i‖ * ‖z' i‖
        ≤ ∑ _i : Fin t, (8 / Real.sqrt Lr) * (8 / Real.sqrt Lr) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hz_norm i).1 (hz_norm i).2 (norm_nonneg _) (by positivity)
      _ = (t : ℝ) * (64 / (Real.sqrt Lr) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 64 * (t : ℝ) / Lr := by rw [Real.sq_sqrt hLr_pos.le]; ring
  have hGZ := norm_sieveDirichletSum_shift_sub_zetaProd_le hh hw1 hW1 hW_dvd hbW hz_re hz'_re
  set E2 : ℝ := 4096 * (W : ℝ) * (t : ℝ) / Lr + Kt / (w : ℝ) + Kt * shiftSingularSum w h
  have hGZ' : ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, Z i)‖ ≤
      ‖∏ i : Fin t, Z i‖ * (Real.exp E2 - 1) := by
    refine hGZ.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1) (norm_nonneg _))
    have h1 : 64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖ ≤ 4096 * (W : ℝ) * (t : ℝ) / Lr :=
      (mul_le_mul_of_nonneg_left hsum_zz' (by positivity)).trans_eq (by ring)
    dsimp only [E2, Kt]; linarith
  have hE2_nn : 0 ≤ Real.exp E2 - 1 := by
    have : 0 ≤ E2 := by
      have := shiftSingularSum_nonneg w h; dsimp only [E2, Kt]; positivity
    linarith [Real.add_one_le_exp E2]
  have hGP : ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, P i)‖ ≤
      ‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1) := by
    have htri : ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
          sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, P i)‖ ≤
        ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
          sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, Z i)‖ +
        ‖(∏ i : Fin t, Z i) - (∏ i : Fin t, P i)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
          sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, Z i))
        ((∏ i : Fin t, Z i) - (∏ i : Fin t, P i))
    have h1 := mul_le_mul_of_nonneg_right hZ_norm_le hE2_nn
    have hexp_eq : Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * Real.exp E2 = Real.exp E_err := by
      rw [← Real.exp_add]; congr 1; simp only [E_err, E2]; ring
    calc _ ≤ ‖∏ i : Fin t, Z i‖ * (Real.exp E2 - 1) +
            ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) := by linarith
      _ ≤ ‖∏ i : Fin t, P i‖ * Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * (Real.exp E2 - 1) +
            ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) :=
          add_le_add h1 le_rfl
      _ = ‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1) := by rw [← hexp_eq]; ring
  have hLrP : ((Lr ^ t : ℝ) : ℂ) * (∏ i : Fin t, P i) =
      ∏ i : Fin t, ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) := by
    have hLr_ne : ((Real.log (R : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLr_pos.ne'
    have hconst : ((Lr ^ t : ℝ) : ℂ) = ∏ _i : Fin t, ((Real.log (R : ℝ) : ℝ) : ℂ) := by simp [Lr]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [P, z, z']; simp only [gyScaledFreq_def]
    have hne_sum : gyFreq (ξ i).1 + gyFreq (ξ i).2 ≠ 0 := fun hm ↦ by
      have := congrArg Complex.re hm; simp [gyFreq_re] at this
    field_simp [hLr_ne, hne_sum]
  have hdiff_eq :
      ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z') -
        ∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
      (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) * ((Lr ^ t : ℝ) : ℂ) *
        (((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
          sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' - (∏ i : Fin t, P i)) := by
    have hft : ∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
        (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
          ((Lr ^ t : ℝ) : ℂ) * (∏ i : Fin t, P i) := by
      rw [mul_assoc, hLrP, ← Finset.prod_mul_distrib]
    rw [hft, mul_pow, Complex.ofReal_mul]; ring
  have htarget_le :
      ‖∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ ≤
      ∏ i : Fin t, ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).1‖) *
        ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).2‖) := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hre : (2 : ℝ) ≤ ‖gyFreq (ξ i).1 + gyFreq (ξ i).2‖ := by
      have := Complex.re_le_norm (gyFreq (ξ i).1 + gyFreq (ξ i).2)
      simp only [Complex.add_re, gyFreq_re] at this; linarith
    have hrew : gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) =
        (gyFreq (ξ i).1 * gyWeight m (ξ i).1) * (gyFreq (ξ i).2 * gyWeight m (ξ i).2) /
          (gyFreq (ξ i).1 + gyFreq (ξ i).2) := by ring
    rw [hrew, norm_div, norm_mul, gyWeight_mul_gyFreq (by omega), gyWeight_mul_gyFreq (by omega),
      norm_mul, norm_mul, Complex.norm_natCast]
    exact div_le_self (by positivity) (by linarith)
  have hE_nn : 0 ≤ Real.exp E_err - 1 := by
    have : 0 ≤ E_err := by
      have := shiftSingularSum_nonneg w h; dsimp only [E_err, Kt]; positivity
    linarith [Real.add_one_le_exp E_err]
  change ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
      ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z') - _‖ ≤ _
  rw [hdiff_eq, norm_mul]
  calc _ ≤ ‖(∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) * ((Lr ^ t : ℝ) : ℂ)‖ *
          (‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1)) :=
        mul_le_mul_of_nonneg_left hGP (by positivity)
    _ = ‖∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ *
          (Real.exp E_err - 1) := by
        rw [← mul_assoc, ← norm_mul, mul_assoc, hLrP, ← Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right htarget_le hE_nn

private lemma core_integral_bound' {t : ℕ} {f_diff : (Fin t → ℝ × ℝ) → ℂ} {g1 : ℝ → ℝ}
    {J1 C_exp : ℝ} {S : Set (Fin t → ℝ × ℝ)} (hf_int : Integrable f_diff)
    (hg1_nn : ∀ x, 0 ≤ g1 x) (hg1_int : Integrable g1) (hg1_eq : ∫ x : ℝ, g1 x = J1)
    (hS_meas : MeasurableSet S) (hC_nn : 0 ≤ C_exp)
    (hpt : ∀ ξ ∈ S, ‖f_diff ξ‖ ≤ (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * C_exp) :
    ‖∫ ξ in S, f_diff ξ‖ ≤ J1 ^ (2 * t) * C_exp := by
  have hdom_int : Integrable (fun ξ : Fin t → ℝ × ℝ ↦
      (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * C_exp) :=
    (Integrable.fintype_prod (E := ℝ × ℝ)
      (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).mul_const _
  have hdom_eval : ∫ ξ : Fin t → ℝ × ℝ,
      (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * C_exp = J1 ^ (2 * t) * C_exp := by
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_fintype_prod_volume_eq_pow (E := ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ g1 p.1 * g1 p.2),
      Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (μ := volume) (ν := volume),
      hg1_eq, Fintype.card_fin, ← sq, ← pow_mul]
  calc ‖∫ ξ in S, f_diff ξ‖
      ≤ ∫ ξ in S, ‖f_diff ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * C_exp :=
        setIntegral_mono_on hf_int.norm.integrableOn hdom_int.integrableOn hS_meas hpt
    _ ≤ ∫ ξ : Fin t → ℝ × ℝ, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * C_exp :=
        setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (hg1_nn _) (hg1_nn _)) hC_nn)
    _ = J1 ^ (2 * t) * C_exp := hdom_eval

private lemma norm_integral_shift_sub_pow_le {T t m w W b₀ R : ℕ} {J0 J1 : ℝ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (ht : t ≤ T) (hm_eq : m = 16 * T + 4)
    (hJ0 : J0 = ∫ x : ℝ, ‖gyWeight m x‖)
    (hJ1 : J1 = (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖)
    (hw1 : 1 ≤ w) (hW1 : 1 ≤ W)
    (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W) (hbW : Nat.Coprime b₀ W)
    (hR : 2 ≤ R) (hlogR_ge : (1 : ℝ) ≤ Real.log (R : ℝ))
    (hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ))) :
    ‖((((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) *
        (∫ ξ : Fin t → ℝ × ℝ,
          (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t‖ ≤
      J1 ^ (2 * t) *
        (Real.exp ((384 * (t : ℝ)) / Real.sqrt (Real.log (R : ℝ)) +
          4096 * (W : ℝ) * (t : ℝ) / Real.log (R : ℝ) +
          (10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t) / (w : ℝ) +
          (10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t) * shiftSingularSum w h) - 1) +
      (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) *
        (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
        ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Real.log (R : ℝ))⁻¹ +
      (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
        ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) *
            (Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) ^ (m - 1))) := by
  set Lr : ℝ := Real.log (R : ℝ)
  set M : ℝ := Real.sqrt (Real.sqrt Lr)
  set Kt : ℝ := 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1_2 : 2 ≤ m - 1 := by omega
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hlogR_ge
  have hsqrt_pos : 0 < Real.sqrt Lr := Real.sqrt_pos.mpr hLr_pos
  have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hlogR_ge)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_4 : M ^ 4 = Lr := by
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = Lr := by rw [Real.sq_sqrt hsqrt_pos.le, Real.sq_sqrt hLr_pos.le]
  set σ : ℝ := Lr⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hLr_pos
  have htot_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hW1)).mpr (by exact_mod_cast Nat.totient_le W)
  let f_main : (Fin t → ℝ × ℝ) → ℂ := fun ξ ↦
    ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
      ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2))
  let f_target : (Fin t → ℝ × ℝ) → ℂ := fun ξ ↦
    ∏ i : Fin t,
      (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
        ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))
  set C_g : ℝ := (3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) *
    Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h)
  have hf_main_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_main ξ‖ ≤ C_g * (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by
    intro ξ
    have hG : ‖sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ ≤
        (3 : ℝ) ^ (3 * t) * Lr ^ (3 * t) *
          Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) := by
      have h1 := norm_sieveDirichletSum_shift_le hh hW_dvd hbW hσ_pos
        (z := fun i ↦ gyScaledFreq R (ξ i).1) (z' := fun i ↦ gyScaledFreq R (ξ i).2)
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
      have hσ_le : 1 + σ + σ⁻¹ ≤ 3 * Lr := by
        have : σ ≤ Lr := (inv_le_one_of_one_le₀ hlogR_ge).trans hlogR_ge
        linarith [inv_inv Lr]
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hσ_le _).trans_eq (mul_pow _ _ _))
        (Real.exp_pos _).le)
    dsimp only [f_main]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_prod]
    simp_rw [norm_mul]
    have hpref : ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t ≤ Lr ^ t :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) t
    have hmul : ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t *
        ‖sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ ≤ C_g := by
      calc _ ≤ Lr ^ t * ((3 : ℝ) ^ (3 * t) * Lr ^ (3 * t) *
              Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h)) :=
            mul_le_mul hpref hG (norm_nonneg _) (by positivity)
        _ = C_g := by
            dsimp only [C_g]
            rw [show Lr ^ (4 * t) = Lr ^ t * Lr ^ (3 * t) by
              rw [← pow_add, show t + 3 * t = 4 * t by omega]]
            ring
    calc _ = ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t *
          ‖sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
            (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ *
          (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmul (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hf_main_int : Integrable f_main := by
    refine ((integrable_gyWeight_prod hm1 t).const_mul C_g).mono' ?_
      (Filter.Eventually.of_forall hf_main_bound)
    refine AEStronglyMeasurable.const_mul ?_ _
    exact (continuous_finsetProd _ fun i _ ↦
      ((continuous_gyWeight m).comp (continuous_fst.comp (continuous_apply i))).mul
        ((continuous_gyWeight m).comp
          (continuous_snd.comp (continuous_apply i)))).aestronglyMeasurable.mul
      (aestronglyMeasurable_sieveDirichletSum_shift hh hR hW_dvd hbW)
  let g1 : ℝ → ℝ := fun x ↦ (m : ℝ) * ‖gyWeight (m - 1) x‖
  have hg1_nn : ∀ x, 0 ≤ g1 x := fun x ↦ by dsimp [g1]; positivity
  have hg1_int : Integrable g1 := (integrable_gyWeight (by omega)).norm.const_mul (m : ℝ)
  have hg1_integral : ∫ x : ℝ, g1 x = J1 := by
    rw [hJ1]; exact MeasureTheory.integral_const_mul _ _
  have hf_target_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_target ξ‖ ≤ ∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2 := fun ξ ↦ by
    dsimp only [f_target]; rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hre : (2 : ℝ) ≤ ‖gyFreq (ξ i).1 + gyFreq (ξ i).2‖ := by
      have := Complex.re_le_norm (gyFreq (ξ i).1 + gyFreq (ξ i).2)
      simp only [Complex.add_re, gyFreq_re] at this; linarith
    have hrew : gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) =
        (gyFreq (ξ i).1 * gyWeight m (ξ i).1) * (gyFreq (ξ i).2 * gyWeight m (ξ i).2) /
          (gyFreq (ξ i).1 + gyFreq (ξ i).2) := by ring
    rw [hrew, norm_div, norm_mul, gyWeight_mul_gyFreq hm1, gyWeight_mul_gyFreq hm1,
      norm_mul, norm_mul, Complex.norm_natCast]
    exact div_le_self (by positivity) (by linarith)
  have hf_target_int : Integrable f_target := by
    refine (Integrable.fintype_prod (E := ℝ × ℝ)
      (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).mono' ?_
      (Filter.Eventually.of_forall hf_target_bound)
    refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ ↦ ?_)
    have h1i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ (ξ i).1 :=
      continuous_fst.comp (continuous_apply i)
    have h2i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ (ξ i).2 :=
      continuous_snd.comp (continuous_apply i)
    exact (((continuous_gyWeight m).comp h1i).mul ((continuous_gyWeight m).comp h2i)).mul
      (Continuous.div ((continuous_gyFreq.comp h1i).mul (continuous_gyFreq.comp h2i))
        ((continuous_gyFreq.comp h1i).add (continuous_gyFreq.comp h2i))
        fun ξ hm ↦ by have hre := congrArg Complex.re hm; simp [gyFreq_re] at hre)
  let S : Set (Fin t → ℝ × ℝ) := {ξ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin t,
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Iic M) ∩
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Iic M) := by ext ξ; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.inter
      (measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_apply i))).measurable)
      (measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_apply i))).measurable)
  have hlhs_eq :
      ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          (∫ ξ : Fin t → ℝ × ℝ,
            (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
              sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
                (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t =
      (∫ ξ in S, (f_main ξ - f_target ξ)) + (∫ ξ in Sᶜ, (f_main ξ - f_target ξ)) := by
    have h1 : ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          (∫ ξ : Fin t → ℝ × ℝ,
            (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
              sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
                (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t = ∫ ξ, (f_main ξ - f_target ξ) := by
      rw [MeasureTheory.integral_sub hf_main_int hf_target_int, gyMainTarget_eq_pow hm2 t,
        ← MeasureTheory.integral_const_mul]
    have hun := MeasureTheory.setIntegral_union (f := fun ξ ↦ f_main ξ - f_target ξ)
      disjoint_compl_right hS_meas.compl
      (hf_main_int.sub hf_target_int).integrableOn (hf_main_int.sub hf_target_int).integrableOn
    rw [h1]
    simpa only [Set.union_compl_self, setIntegral_univ] using hun
  rw [hlhs_eq]
  set E_err : ℝ := (384 * (t : ℝ)) / Real.sqrt Lr +
    4096 * (W : ℝ) * (t : ℝ) / Lr + Kt / (w : ℝ) + Kt * shiftSingularSum w h
  have hE_nn : 0 ≤ Real.exp E_err - 1 := by
    have : 0 ≤ E_err := by have := shiftSingularSum_nonneg w h; dsimp only [E_err, Kt]; positivity
    linarith [Real.add_one_le_exp E_err]
  have hcore : ‖∫ ξ in S, (f_main ξ - f_target ξ)‖ ≤ J1 ^ (2 * t) * (Real.exp E_err - 1) :=
    core_integral_bound' (hf_main_int.sub hf_target_int) hg1_nn hg1_int hg1_integral hS_meas hE_nn
      fun _ hξ ↦ core_pt_shift_bound hh hm2 hw1 hW1 hW_dvd hbW hR hlogR_ge hsqrt_ge hξ
  have htail_main : ∫ ξ in Sᶜ, ‖f_main ξ‖ ≤
      (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) *
        (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
        ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ := by
    have h1 : ∫ ξ in Sᶜ, ‖f_main ξ‖ ≤
        C_g * ∫ ξ in Sᶜ, (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on hf_main_int.norm.integrableOn
        ((integrable_gyWeight_prod hm1 t).const_mul _).integrableOn hS_meas.compl
        fun ξ _ ↦ hf_main_bound ξ
    have h2 := setIntegral_tail_prod_le (fun x ↦ norm_nonneg (gyWeight m x))
      (integrable_gyWeight hm1).norm t M
    rw [← hJ0] at h2
    have h3 := setIntegral_norm_gyWeight_tail_le hm2 hM_pos
    have hMm : M ^ m = Lr ^ (4 * T + 1) := by
      rw [show m = 4 * (4 * T + 1) by omega, pow_mul, hM_4]
    have hpow_div : Lr ^ (4 * t) / M ^ m ≤ Lr⁻¹ := by
      rw [hMm, div_le_iff₀ (pow_pos hLr_pos _)]
      have hne : Lr ≠ 0 := hLr_pos.ne'
      calc Lr ^ (4 * t) = Lr⁻¹ * Lr ^ (4 * t + 1) := by rw [pow_succ]; field_simp [hne]
        _ ≤ Lr⁻¹ * Lr ^ (4 * T + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogR_ge (by omega)) (by positivity)
    have hJ0_nn : 0 ≤ J0 := by rw [hJ0]; exact integral_nonneg fun _ ↦ norm_nonneg _
    have hCg_nn : 0 ≤ C_g := by dsimp [C_g]; positivity
    have hcomb := h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hCg_nn)
    refine hcomb.trans ?_
    dsimp only [C_g]
    have hrew : ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) *
          Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h)) *
        (2 * (t : ℝ) * J0 ^ (2 * t - 1) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m))) =
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) *
          (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Lr ^ (4 * t) / M ^ m) := by ring
    rw [hrew]
    have hfac1_nn : 0 ≤ (2 * (Nat.factorial m : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ (m + 1) * (m : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left hpow_div
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (pow_nonneg hJ0_nn _)))
        hfac1_nn)
  have htail_target : ∫ ξ in Sᶜ, ‖f_target ξ‖ ≤
      (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
        ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
    have h1 : ∫ ξ in Sᶜ, ‖f_target ξ‖ ≤ ∫ ξ in Sᶜ, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) :=
      setIntegral_mono_on hf_target_int.norm.integrableOn
        (Integrable.fintype_prod (E := ℝ × ℝ)
          (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).integrableOn hS_meas.compl
        fun ξ _ ↦ hf_target_bound ξ
    have h2 := setIntegral_tail_prod_le hg1_nn hg1_int t M
    rw [hg1_integral] at h2
    have h3 : ∫ x in {x : ℝ | M < |x|}, g1 x ≤
        (m : ℝ) * ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
      dsimp only [g1]; rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      simpa [Nat.sub_add_cancel hm1] using setIntegral_norm_gyWeight_tail_le hm1_2 hM_pos
    have hJ1_nn : 0 ≤ J1 := by
      rw [hJ1]; exact mul_nonneg (Nat.cast_nonneg m) (integral_nonneg fun _ ↦ norm_nonneg _)
    exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left h3
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (pow_nonneg hJ1_nn _))).trans_eq
      (by ring))
  have htail : ‖∫ ξ in Sᶜ, (f_main ξ - f_target ξ)‖ ≤
      (∫ ξ in Sᶜ, ‖f_main ξ‖) + (∫ ξ in Sᶜ, ‖f_target ξ‖) :=
    (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hf_main_int.sub hf_target_int).norm.integrableOn
        (hf_main_int.norm.add hf_target_int.norm).integrableOn hS_meas.compl
        fun _ _ ↦ norm_sub_le _ _).trans_eq
        (MeasureTheory.integral_add hf_main_int.norm.integrableOn hf_target_int.norm.integrableOn))
  exact (norm_add_le _ _).trans
    ((add_le_add hcore (htail.trans (add_le_add htail_main htail_target))).trans_eq
      (add_assoc _ _ _).symm)


/-! ### Section 2: Interval Shift Correlation and Moment Bounds -/

private lemma prod_sum_eq_sum_piFinset {t : ℕ} {α : Type*}
    (S : Finset α) (f : Fin t → α → ℝ) :
    (∏ i : Fin t, ∑ a ∈ S, f i a) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin t ↦ S), ∏ i : Fin t, f i (g i) := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun (g : ∀ i ∈ (Finset.univ : Finset (Fin t)), α) _ i ↦
      g i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro g hg
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_pi.mp hg i (Finset.mem_univ i)
  · intro g₁ _ g₂ _ h
    funext i _
    exact congrFun h i
  · intro g hg
    exact ⟨fun i _ ↦ g i, Finset.mem_pi.mpr fun i _ ↦ Fintype.mem_piFinset.mp hg i, rfl⟩
  · intro g _
    exact Finset.prod_attach Finset.univ (fun i ↦ f i (g i (Finset.mem_univ i)))

private lemma sum_Ico_eq_sum_latticeBox_one (lo H : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.Ico lo (lo + H), f y =
      ∑ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H, f (v 0) := by
  refine Finset.sum_bij (fun y _ _ ↦ y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    rw [mem_latticeBox]
    exact fun _ ↦ Finset.mem_Ico.mp hy
  · intro y₁ _ y₂ _ h
    exact congrFun h 0
  · intro v hv
    rw [mem_latticeBox] at hv
    exact ⟨v 0, Finset.mem_Ico.mpr (hv 0), funext fun a ↦ by rw [Subsingleton.elim a 0]⟩

private lemma shiftBoxAvg_eq_sum {t m W R b₀ lo H : ℕ} (h : Fin t → ℤ) :
    (H : ℝ)⁻¹ *
      (∑ y ∈ Finset.Ico lo (lo + H), ∏ i : Fin t,
        gyMajorantInt m W R ((W : ℤ) * ((y : ℤ) + h i) + (b₀ : ℤ))) =
    ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
        ((((latticeBox (fun _ : Fin 1 ↦ lo) H).filter (fun v : Fin 1 → ℕ ↦
          ∀ i : Fin t,
            (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
              (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)) ∧
            (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
              (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)))).card : ℝ) / ((H : ℝ) ^ 1)) *
        ∏ i : Fin t,
          ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
            gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
            gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))) := by
  let Lval : (Fin 1 → ℕ) → Fin t → ℤ := fun v i ↦
    (W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) + (b₀ : ℤ) -
      (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)
  have hLval_eq : ∀ (v : Fin 1 → ℕ) (i : Fin t),
      (W : ℤ) * ((v 0 : ℤ) + h i) + (b₀ : ℤ) = Lval v i := fun v i ↦ by
    simp only [Lval, oneCoordForm_def, Fin.sum_univ_one, Pi.neg_apply]
    ring
  rw [sum_Ico_eq_sum_latticeBox_one]
  simp_rw [hLval_eq]
  let wt : ℕ → ℝ := fun d ↦
    (ArithmeticFunction.moebius d : ℝ) * gyCutoff m (Real.log (d : ℝ) / Real.log (R : ℝ))
  have hexpand_v : ∀ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H,
      (∏ i : Fin t, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2) =
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
        (if ∀ i : Fin t, (dd.1 i : ℤ) ∣ Lval v i ∧ (dd.2 i : ℤ) ∣ Lval v i
          then (1 : ℝ) else 0) * ∏ i : Fin t, wt (dd.1 i) * wt (dd.2 i) := by
    intro v _
    have hprod_one : (∏ i : Fin t, intSieveDivisorSum R (gyCutoff m) (Lval v i)) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 R),
          ∏ i : Fin t, (if (d i : ℤ) ∣ Lval v i then wt (d i) else 0) := by
      simp_rw [intSieveDivisorSum_def]
      exact prod_sum_eq_sum_piFinset (Finset.Icc 1 R)
        (fun i d ↦ if (d : ℤ) ∣ Lval v i then wt d else 0)
    rw [Finset.prod_pow, sq, hprod_one, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun dd _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    split_ifs with hall
    · rw [one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [(hall i).1, (hall i).2]
    · rw [zero_mul]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      by_cases h1 : (dd.1 i₀ : ℤ) ∣ Lval v i₀
      · simp [h1, hi₀ h1]
      · simp [h1]
  have hprod_factor : ∀ v ∈ latticeBox (fun _ : Fin 1 ↦ lo) H,
      (∏ i : Fin t, gyMajorantInt m W R (Lval v i)) =
        ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
          ∏ i : Fin t, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2 := by
    intro v _
    simp only [gyMajorantInt_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  rw [Finset.sum_congr rfl hprod_factor, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_congr rfl hexpand_v, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd _ ↦ ?_
  rw [pow_one, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← mul_assoc, div_eq_inv_mul]

private lemma gyNormConst_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ gyNormConst m := by
  rw [gyNormConst_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
  rw [one_le_div hden]
  nlinarith

private lemma shift_discrepancy_err {T t m W R b₀ lo H : ℕ} (h : Fin t → ℤ)
    (ht : t ≤ T) (hW1 : 1 ≤ W) (hR2 : 2 ≤ R) (hHR : R ^ (4 * T + 1) ≤ H)
    (hc_ge1 : 1 ≤ gyNormConst m) (hLr_ge1 : 1 ≤ Real.log (R : ℝ)) :
    |((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          ((((latticeBox (fun _ : Fin 1 ↦ lo) H).filter (fun v : Fin 1 → ℕ ↦
            ∀ i : Fin t,
              (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
                (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)) ∧
              (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
                (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)))).card : ℝ) / ((H : ℝ) ^ 1)) *
          ∏ i : Fin t,
            ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
              gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
              gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)))) -
      ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 *
          ∏ i : Fin t,
            ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
              gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
              gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))))| ≤
      (Real.log (R : ℝ)) ^ T / (R : ℝ) := by
  set Lr : ℝ := Real.log (R : ℝ)
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hc_pos : 0 < gyNormConst m := lt_of_lt_of_le zero_lt_one hc_ge1
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hHR
  set Sfin : Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
    (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R)
  let w_dd : ((Fin t → ℕ) × (Fin t → ℕ)) → ℝ := fun dd ↦
    ∏ i : Fin t,
      ((ArithmeticFunction.moebius (dd.1 i) : ℝ) * gyCutoff m (Real.log (dd.1 i : ℝ) / Lr)) *
      ((ArithmeticFunction.moebius (dd.2 i) : ℝ) * gyCutoff m (Real.log (dd.2 i : ℝ) / Lr))
  let freq_dd : ((Fin t → ℕ) × (Fin t → ℕ)) → ℝ := fun dd ↦
    (((latticeBox (fun _ : Fin 1 ↦ lo) H).filter (fun v : Fin 1 → ℕ ↦
      ∀ i : Fin t,
        (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
          (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)) ∧
        (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin 1, oneCoordForm t i a * (v a : ℤ)) +
          (b₀ : ℤ) - (W : ℤ) * ((1 : ℕ) : ℤ) * ((-h) i)))).card : ℝ) / ((H : ℝ) ^ 1)
  set pref : ℝ := ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Lr) ^ t
  have hpref_nn : 0 ≤ pref := by positivity
  have hpref_le : pref ≤ Lr ^ t := by
    have htot1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hW1)).mpr (by exact_mod_cast Nat.totient_le W)
    have h1 : (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) ≤ 1 :=
      (mul_le_mul (inv_le_one_of_one_le₀ hc_ge1) htot1 (by positivity) zero_le_one).trans_eq
        (one_mul 1)
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h1 hLr_pos.le).trans_eq
      (one_mul Lr)) t
  have hw_dd_le1 : ∀ dd ∈ Sfin, |w_dd dd| ≤ 1 := by
    intro dd hdd
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
    rw [Fintype.mem_piFinset] at h1 h2
    dsimp only [w_dd]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hfac : ∀ n : ℕ, 1 ≤ n →
        |(ArithmeticFunction.moebius n : ℝ) * gyCutoff m (Real.log (n : ℝ) / Lr)| ≤ 1 := by
      intro n hn
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      have hχ0 : 0 ≤ gyCutoff m (Real.log (n : ℝ) / Lr) := gyCutoff_nonneg m _
      have hχ1 : gyCutoff m (Real.log (n : ℝ) / Lr) ≤ 1 :=
        gyCutoff_le_one m (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hLr_pos.le)
      rw [abs_of_nonneg hχ0]
      exact (mul_le_mul hμ hχ1 hχ0 zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul]
    exact (mul_le_mul (hfac (dd.1 i) (Finset.mem_Icc.mp (h1 i)).1)
      (hfac (dd.2 i) (Finset.mem_Icc.mp (h2 i)).1) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  change |pref * (∑ dd ∈ Sfin, freq_dd dd * w_dd dd) -
      pref * (∑ dd ∈ Sfin, localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 * w_dd dd)| ≤
    Lr ^ T / (R : ℝ)
  rw [← mul_sub, abs_mul, abs_of_nonneg hpref_nn, ← Finset.sum_sub_distrib]
  have hsum_le :
      |∑ dd ∈ Sfin, (freq_dd dd * w_dd dd -
        localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 * w_dd dd)| ≤
      (R : ℝ) ^ (2 * t) * ((R : ℝ) ^ (2 * t) / (H : ℝ)) := by
    calc _ ≤ ∑ dd ∈ Sfin, |freq_dd dd * w_dd dd -
            localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 * w_dd dd| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _dd ∈ Sfin, ((R : ℝ) ^ (2 * t) / (H : ℝ)) := by
          refine Finset.sum_le_sum fun dd hdd ↦ ?_
          rw [← sub_mul, abs_mul]
          by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
          · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
            rw [Fintype.mem_piFinset] at h1 h2
            have hdisc := abs_boxCongr_sub_localBeta_le (oneCoordForm t) W b₀ 1 (-h) hH1
              (fun _ : Fin 1 ↦ lo) hsq
              (fun i ↦ ⟨(Finset.mem_Icc.mp (h1 i)).2, (Finset.mem_Icc.mp (h2 i)).2⟩)
            calc |freq_dd dd - localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2| * |w_dd dd|
                ≤ |freq_dd dd - localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2| * 1 :=
                  mul_le_mul_of_nonneg_left (hw_dd_le1 dd hdd) (abs_nonneg _)
              _ ≤ (R : ℝ) ^ (2 * t) / (H : ℝ) := by
                  rw [mul_one]
                  have hd0 : |freq_dd dd - localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2| ≤
                      ((1 : ℕ) : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ) := hdisc
                  rw [Nat.cast_one, one_mul] at hd0
                  exact hd0
          · have hw0 : w_dd dd = 0 := by
              push Not at hsq
              obtain ⟨i₀, hi₀⟩ := hsq
              dsimp only [w_dd]
              refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              by_cases hs1 : Squarefree (dd.1 i₀)
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hi₀ hs1)]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs1]; simp
            rw [hw0, abs_zero, mul_zero]; positivity
      _ = (R : ℝ) ^ (2 * t) * ((R : ℝ) ^ (2 * t) / (H : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : Sfin.card = R ^ (2 * t) := by
            simp [Sfin, Finset.card_product, Fintype.card_piFinset, ← pow_add,
              show t + t = 2 * t by omega]
          rw [hcard, Nat.cast_pow]
  have hH_ge : (R : ℝ) ^ (4 * T + 1) ≤ (H : ℝ) := by exact_mod_cast hHR
  have hR_cast_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hpow_ratio : (R : ℝ) ^ (4 * t) / (H : ℝ) ≤ (R : ℝ)⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hH1)]
    have h1 : (R : ℝ) ^ (4 * t + 1) ≤ (R : ℝ) ^ (4 * T + 1) :=
      pow_le_pow_right₀ hR_cast_ge1 (by omega)
    have hR_ne : (R : ℝ) ≠ 0 := by positivity
    calc (R : ℝ) ^ (4 * t) = (R : ℝ)⁻¹ * (R : ℝ) ^ (4 * t + 1) := by
          rw [pow_succ]; field_simp [hR_ne]
      _ ≤ (R : ℝ)⁻¹ * (H : ℝ) := mul_le_mul_of_nonneg_left (h1.trans hH_ge) (by positivity)
  calc pref * |∑ dd ∈ Sfin, (freq_dd dd * w_dd dd -
          localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 * w_dd dd)|
      ≤ Lr ^ t * ((R : ℝ) ^ (2 * t) * ((R : ℝ) ^ (2 * t) / (H : ℝ))) :=
        mul_le_mul hpref_le hsum_le (abs_nonneg _) (by positivity)
    _ = Lr ^ t * ((R : ℝ) ^ (4 * t) / (H : ℝ)) := by
        have : (R : ℝ) ^ (2 * t) * (R : ℝ) ^ (2 * t) = (R : ℝ) ^ (4 * t) := by
          rw [← pow_add, show 2 * t + 2 * t = 4 * t by omega]
        rw [← this]; ring
    _ ≤ Lr ^ T * (R : ℝ)⁻¹ :=
        mul_le_mul (pow_le_pow_right₀ hLr_ge1 ht) hpow_ratio (by positivity) (by positivity)
    _ = Lr ^ T / (R : ℝ) := by rw [div_eq_mul_inv]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hx_le1 : x ≤ 1 := hx1.trans (by norm_num)
  have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx_le1)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, abs_of_nonneg hx0] at h1
  have h2 := (abs_sub_le_iff.mp h1).1
  have hle_half : x ^ 2 * 3 / 4 ≤ x := by nlinarith
  nlinarith

/-- Interval Goldston–Yıldırım correlation theorem for pairwise distinct one-variable integer
shifts: for every complexity bound $T$, there exist structural constants $B_T, C_T > 0$ depending
only on $T$ such that for every $\varepsilon > 0$, choosing $w \ge w_0$, $W$ divisible by all
primes $\le w$, $R \ge R_0$, and $H \ge R^{4 T + 1}$, the empirical interval correlation of
`gyMajorantInt (16 * T + 4) W R` along any injective shift tuple
$h : \mathrm{Fin}\, t \to \mathbb{Z}$ ($t \le T$) differs from $1$ by at most
$\varepsilon \exp(B_T S_w(h)) + C_T (\exp(B_T S_w(h)) - 1)$. -/
theorem abs_shiftBoxAvg_gyMajorantInt_sub_one_le (T : ℕ) :
    ∃ B_T C_T : ℝ, 0 < B_T ∧ 0 < C_T ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
          ∃ R₀ : ℕ, ∀ {R b₀ H : ℕ}, R₀ ≤ R → R ^ (4 * T + 1) ≤ H → Nat.Coprime b₀ W →
            ∀ (lo : ℕ) {t : ℕ}, t ≤ T → ∀ {h : Fin t → ℤ}, Function.Injective h →
              |(H : ℝ)⁻¹ *
                (∑ y ∈ Finset.Ico lo (lo + H), ∏ i : Fin t,
                  gyMajorantInt (16 * T + 4) W R
                    ((W : ℤ) * ((y : ℤ) + h i) + (b₀ : ℤ))) - 1| ≤
                ε * Real.exp (B_T * shiftSingularSum w h) +
                  C_T * (Real.exp (B_T * shiftSingularSum w h) - 1) := by
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 16 * T + 4 := ⟨16 * T + 4, rfl⟩
  have hc_ge1 : 1 ≤ gyNormConst m := gyNormConst_ge_one (by omega)
  obtain ⟨J0, hJ0_eq⟩ : ∃ J0 : ℝ, J0 = ∫ x : ℝ, ‖gyWeight m x‖ := ⟨_, rfl⟩
  obtain ⟨J1, hJ1_eq⟩ : ∃ J1 : ℝ, J1 = (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖ := ⟨_, rfl⟩
  obtain ⟨B_T, hBT_eq⟩ : ∃ B_T : ℝ, B_T = 10 * ((T : ℝ) + 1) * (30 : ℝ) ^ T := ⟨_, rfl⟩
  obtain ⟨C_T, hCT_eq⟩ : ∃ C_T : ℝ, C_T = max 1 (J1 ^ (2 * T) + 1) := ⟨_, rfl⟩
  have hBT_pos : 0 < B_T := by rw [hBT_eq]; positivity
  have hCT_pos : 0 < C_T := by rw [hCT_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B_T, C_T, hBT_pos, hCT_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨δ_exp, hδ_eq⟩ : ∃ δ_exp : ℝ, δ_exp = min (1 / 2) (ε / (8 * C_T)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ_exp := by rw [hδ_eq]; exact lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ_exp ≤ 1 / 2 := by rw [hδ_eq]; exact min_le_left _ _
  have hδ_le2 : δ_exp ≤ ε / (8 * C_T) := by rw [hδ_eq]; exact min_le_right _ _
  obtain ⟨w₁, hw₁⟩ := exists_nat_gt (3 * B_T / δ_exp)
  refine ⟨max 1 w₁, fun w hw {W} hW1 hW_dvd ↦ ?_⟩
  have hw_ge1 : 1 ≤ w := le_trans (le_max_left _ _) hw
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_ge1
  have hw_gt : 3 * B_T / δ_exp < (w : ℝ) :=
    lt_of_lt_of_le hw₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hw))
  have hterm_w : B_T / (w : ℝ) ≤ δ_exp / 3 := by
    rw [div_le_iff₀ hw_pos]
    have hmul := (div_lt_iff₀ hδ_pos).mp hw_gt
    linarith
  obtain ⟨C_tail1, hC1_eq⟩ : ∃ C_tail1 : ℝ, C_tail1 =
    (3 : ℝ) ^ (3 * T) * Real.exp ((4 : ℝ) ^ T) * (2 * (T : ℝ) * (J0 + 1) ^ (2 * T)) *
      ((2 * (Nat.factorial m : ℝ) * Real.exp 1) / ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨C_tail2, hC2_eq⟩ : ∃ C_tail2 : ℝ, C_tail2 =
    (2 * (T : ℝ) * (J1 + 1) ^ (2 * T)) * (m : ℝ) *
      ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
  obtain ⟨L_thr, hLthr_eq⟩ : ∃ L_thr : ℝ, L_thr = max (max 1 (768 ^ 2))
    (max (max ((3 * 384 * (T : ℝ) / δ_exp) ^ 2) (3 * 4096 * (W : ℝ) * (T : ℝ) / δ_exp))
      (max (8 * C_tail1 / ε) ((8 * C_tail2 / ε) ^ 4))) := ⟨_, rfl⟩
  have hbox_tend : Tendsto (fun R : ℕ ↦ (Real.log (R : ℝ)) ^ T / (R : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ (Real.log x) ^ T / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (T : ℝ) zero_lt_one).tendsto_div_nhds_zero
    exact hlog_div.comp tendsto_natCast_atTop_atTop
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hbox_tend) (ε / 4) (by positivity)
  have hlog_tend : Tendsto (fun R : ℕ ↦ Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (hlog_tend.eventually_ge_atTop L_thr)
  refine ⟨max (max 2 R₁) R₂, fun {R b₀ H} hR hHR hbW lo {t} ht {h} hh ↦ ?_⟩
  rw [← hm_eq]
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_ge1 : R₁ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_ge2 : R₂ ≤ R := le_trans (le_max_right _ _) hR
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hHR
  have hSw_nn : 0 ≤ shiftSingularSum w h := shiftSingularSum_nonneg w h
  have hexp_Sw_ge1 : 1 ≤ Real.exp (B_T * shiftSingularSum w h) :=
    Real.one_le_exp (mul_nonneg hBT_pos.le hSw_nn)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), sub_self, abs_zero]
    have h1 : 0 ≤ Real.exp (B_T * shiftSingularSum w h) - 1 := sub_nonneg.mpr hexp_Sw_ge1
    positivity
  have hLr_ge : max (max 1 (768 ^ 2))
      (max (max ((3 * 384 * (T : ℝ) / δ_exp) ^ 2) (3 * 4096 * (W : ℝ) * (T : ℝ) / δ_exp))
        (max (8 * C_tail1 / ε) ((8 * C_tail2 / ε) ^ 4))) ≤ Real.log (R : ℝ) := by
    rw [← hLthr_eq]; exact hR₂ R hR_ge2
  have hLr_ge1 : 1 ≤ Real.log (R : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLr_ge
  have hLr_pos : 0 < Real.log (R : ℝ) := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)) := by
    have hsq : (768 : ℝ) ^ 2 ≤ Real.log (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLr_ge
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 768)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < Real.sqrt (Real.log (R : ℝ)) := lt_of_lt_of_le (by norm_num) hsqrt_ge
  have hR1_bound : (Real.log (R : ℝ)) ^ T / (R : ℝ) ≤ ε / 4 := by
    have h1 := hR₁ R hR_ge1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  obtain ⟨Kt, hKt_eq⟩ : ∃ Kt : ℝ, Kt = 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t := ⟨_, rfl⟩
  have hKt_nn : 0 ≤ Kt := by rw [hKt_eq]; positivity
  have hKt_le : Kt ≤ B_T := by
    rw [hBT_eq, hKt_eq]
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    have h30 : (30 : ℝ) ^ t ≤ (30 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) ht
    exact mul_le_mul (by linarith only [htT]) h30 (by positivity) (by positivity)
  have h4t_le : (4 : ℝ) ^ t ≤ B_T := by
    rw [hBT_eq]
    calc (4 : ℝ) ^ t ≤ (30 : ℝ) ^ T :=
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 30) t).trans
            (pow_le_pow_right₀ (by norm_num) ht)
      _ = 1 * (30 : ℝ) ^ T := (one_mul _).symm
      _ ≤ (10 * ((T : ℝ) + 1)) * (30 : ℝ) ^ T :=
          mul_le_mul_of_nonneg_right
            (by have hTn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T; linarith only [hTn])
            (by positivity)
  have hE1 : (384 * (t : ℝ)) / Real.sqrt (Real.log (R : ℝ)) ≤ δ_exp / 3 := by
    have hle : (3 * 384 * (T : ℝ) / δ_exp) ^ 2 ≤ Real.log (R : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hLr_ge)
    have hrt : 3 * 384 * (T : ℝ) / δ_exp ≤ Real.sqrt (Real.log (R : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * 384 * (T : ℝ) / δ_exp)]
      exact Real.sqrt_le_sqrt hle
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := (div_le_iff₀ hδ_pos).mp hrt
    nlinarith only [htT, hδ_pos, hmul]
  have hE2 : 4096 * (W : ℝ) * (t : ℝ) / Real.log (R : ℝ) ≤ δ_exp / 3 := by
    have hle : 3 * 4096 * (W : ℝ) * (T : ℝ) / δ_exp ≤ Real.log (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hLr_ge)
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
    rw [div_le_iff₀ hLr_pos]
    have hmul := (div_le_iff₀ hδ_pos).mp hle
    nlinarith only [htT, hW_nn, hδ_pos, hmul]
  have hE3 : Kt / (w : ℝ) ≤ δ_exp / 3 :=
    (div_le_div_of_nonneg_right hKt_le hw_pos.le).trans hterm_w
  have hLr_C1 : 8 * C_tail1 / ε ≤ Real.log (R : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hLr_ge)
  have hLr_C2 : (8 * C_tail2 / ε) ^ 4 ≤ Real.log (R : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hLr_ge)
  have hmain : |((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 *
            ∏ i : Fin t,
              ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
                gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
              ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
                gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)))) - 1| ≤
      (3 * ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
        C_T * (Real.exp (B_T * shiftSingularSum w h) - 1) := by
    have hc_pos : 0 < gyNormConst m := lt_of_lt_of_le zero_lt_one hc_ge1
    have hcast_eq :
        ((((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
          (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
              (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
            localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 *
              ∏ i : Fin t,
                ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
                  gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
                ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
                  gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)))) - 1 : ℝ) : ℂ) =
        (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) *
          (((((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) *
            (∫ ξ : Fin t → ℝ × ℝ,
              (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
                sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
                  (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
            (gyNormConst m : ℂ) ^ t) := by
      have hint_eq := sum_localBeta_gyCutoff_shift_eq_integral hh (by omega : 1 ≤ m) hR2 hW_dvd hbW
      have hsum_cast :
          ((∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
              (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
            localBeta (oneCoordForm t) W b₀ 1 (-h) dd.1 dd.2 *
              ∏ i : Fin t,
                ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
                  gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
                ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
                  gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))) : ℝ) : ℂ) =
          ∫ ξ : Fin t → ℝ × ℝ,
            (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
              sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
                (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) := by
        rw [← hint_eq]; push_cast; rfl
      have hcancel : (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) * (gyNormConst m : ℂ) ^ t = 1 := by
        rw [Complex.ofReal_pow, Complex.ofReal_inv, ← mul_pow,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_pow]
      have hpref_split :
          ((((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) =
          (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) *
            ((((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) := by
        rw [mul_assoc, mul_pow, Complex.ofReal_mul]
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, hsum_cast, hpref_split,
        mul_sub, hcancel, mul_assoc]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hc_inv_pow : (gyNormConst m)⁻¹ ^ t ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc_ge1)
    have hnorm_le := norm_integral_shift_sub_pow_le hh ht hm_eq hJ0_eq hJ1_eq hw_ge1 hW1 hW_dvd
      hbW hR2 hLr_ge1 hsqrt_ge
    rw [← hKt_eq] at hnorm_le
    have hJ0_nn : 0 ≤ J0 := by rw [hJ0_eq]; exact integral_nonneg fun _ ↦ norm_nonneg _
    have hJ1_nn : 0 ≤ J1 := by
      rw [hJ1_eq]
      exact mul_nonneg (Nat.cast_nonneg m) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hJ1_pow : J1 ^ (2 * t) ≤ C_T := by
      rw [hCT_eq]
      by_cases hJ1_1 : J1 ≤ 1
      · exact (pow_le_one₀ hJ1_nn hJ1_1).trans (le_max_left _ _)
      · exact ((pow_le_pow_right₀ (le_of_not_ge hJ1_1) (by omega)).trans
          (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)
    obtain ⟨a_base, ha_eq⟩ : ∃ a_base : ℝ, a_base =
      (384 * (t : ℝ)) / Real.sqrt (Real.log (R : ℝ)) +
        4096 * (W : ℝ) * (t : ℝ) / Real.log (R : ℝ) + Kt / (w : ℝ) := ⟨_, rfl⟩
    obtain ⟨b_sing, hb_eq⟩ : ∃ b_sing : ℝ, b_sing = Kt * shiftSingularSum w h := ⟨_, rfl⟩
    have ha_nn : 0 ≤ a_base := by rw [ha_eq]; positivity
    have ha_le : a_base ≤ δ_exp := by
      rw [ha_eq]
      calc _ ≤ δ_exp / 3 + δ_exp / 3 + δ_exp / 3 := add_le_add (add_le_add hE1 hE2) hE3
        _ = δ_exp := by ring
    have hexp_a : Real.exp a_base - 1 ≤ 2 * a_base :=
      exp_sub_one_le_two_mul ha_nn (ha_le.trans hδ_le1)
    have hterm1 : J1 ^ (2 * t) * (Real.exp (a_base + b_sing) - 1) ≤
        (ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
          C_T * (Real.exp (B_T * shiftSingularSum w h) - 1) := by
      have hsplit : Real.exp (a_base + b_sing) - 1 =
          (Real.exp a_base - 1) * Real.exp b_sing + (Real.exp b_sing - 1) := by
        rw [Real.exp_add]; ring
      have hb_nn : 0 ≤ b_sing := by rw [hb_eq]; exact mul_nonneg hKt_nn hSw_nn
      have hb_le : b_sing ≤ B_T * shiftSingularSum w h := by
        rw [hb_eq]; exact mul_le_mul_of_nonneg_right hKt_le hSw_nn
      have hexp_b : Real.exp b_sing ≤ Real.exp (B_T * shiftSingularSum w h) :=
        Real.exp_le_exp.mpr hb_le
      have h2δ : C_T * (2 * a_base) ≤ ε / 4 := by
        calc C_T * (2 * a_base) ≤ C_T * (2 * (ε / (8 * C_T))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (ha_le.trans hδ_le2) zero_le_two) hCT_pos.le
          _ = ε / 4 := by field_simp [hCT_pos.ne']; ring
      rw [hsplit, mul_add]
      refine add_le_add ?_ ?_
      · calc J1 ^ (2 * t) * ((Real.exp a_base - 1) * Real.exp b_sing)
            ≤ C_T * ((2 * a_base) * Real.exp (B_T * shiftSingularSum w h)) :=
              mul_le_mul hJ1_pow
                (mul_le_mul hexp_a hexp_b (Real.exp_pos _).le (mul_nonneg zero_le_two ha_nn))
                (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ha_nn)) (Real.exp_pos _).le)
                hCT_pos.le
          _ = (C_T * (2 * a_base)) * Real.exp (B_T * shiftSingularSum w h) := by ring
          _ ≤ (ε / 4) * Real.exp (B_T * shiftSingularSum w h) :=
              mul_le_mul_of_nonneg_right h2δ (Real.exp_pos _).le
      · exact mul_le_mul hJ1_pow (sub_le_sub_right hexp_b 1)
          (sub_nonneg.mpr (Real.one_le_exp hb_nn)) hCT_pos.le
    have hfac1_nn : 0 ≤ (2 * (Nat.factorial m : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ (m + 1) * (m : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _) (Nat.cast_nonneg _))
    have hfac2_nn : 0 ≤ (2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _) (Nat.cast_nonneg _))
    have hterm2 :
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) *
          (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Real.log (R : ℝ))⁻¹ ≤
        (ε / 4) * Real.exp (B_T * shiftSingularSum w h) := by
      have hle_C1 :
          (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
            ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) ≤ C_tail1 := by
        rw [hC1_eq]
        have h3 : (3 : ℝ) ^ (3 * t) ≤ (3 : ℝ) ^ (3 * T) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have he4 : Real.exp ((4 : ℝ) ^ t) ≤ Real.exp ((4 : ℝ) ^ T) :=
          Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) ht)
        have hJ : J0 ^ (2 * t - 1) ≤ (J0 + 1) ^ (2 * T) :=
          (pow_le_pow_left₀ hJ0_nn (le_add_of_nonneg_right zero_le_one) _).trans
            (pow_le_pow_right₀ (by linarith only [hJ0_nn]) (by omega))
        have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul h3 he4 (Real.exp_pos _).le (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left htT zero_le_two) hJ
              (pow_nonneg hJ0_nn _)
              (mul_nonneg zero_le_two (Nat.cast_nonneg T)))
            (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg t)) (pow_nonneg hJ0_nn _))
            (mul_nonneg (by positivity) (Real.exp_pos _).le))
          hfac1_nn
      have hC1_nn : 0 ≤ C_tail1 := by
        rw [hC1_eq]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg T))
            (pow_nonneg (add_nonneg hJ0_nn zero_le_one) _))) hfac1_nn
      have hexp_split : Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) =
          Real.exp ((4 : ℝ) ^ t) * Real.exp ((4 : ℝ) ^ t * shiftSingularSum w h) :=
        Real.exp_add _ _
      have hexp_s : Real.exp ((4 : ℝ) ^ t * shiftSingularSum w h) ≤
          Real.exp (B_T * shiftSingularSum w h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h4t_le hSw_nn)
      have hC1_div : C_tail1 * (Real.log (R : ℝ))⁻¹ ≤ ε / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hLr_pos]
        have h1 := (div_le_iff₀ hε).mp hLr_C1
        linarith only [h1, hC1_nn]
      rw [hexp_split]
      calc (3 : ℝ) ^ (3 * t) * (Real.exp ((4 : ℝ) ^ t) *
              Real.exp ((4 : ℝ) ^ t * shiftSingularSum w h)) *
            (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
            ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Real.log (R : ℝ))⁻¹
          = ((3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
              ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
                ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Real.log (R : ℝ))⁻¹) *
              Real.exp ((4 : ℝ) ^ t * shiftSingularSum w h) := by ring
        _ ≤ (C_tail1 * (Real.log (R : ℝ))⁻¹) * Real.exp (B_T * shiftSingularSum w h) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle_C1 (inv_nonneg.mpr hLr_pos.le)) hexp_s
              (Real.exp_pos _).le (mul_nonneg hC1_nn (inv_nonneg.mpr hLr_pos.le))
        _ ≤ (ε / 4) * Real.exp (B_T * shiftSingularSum w h) :=
            mul_le_mul_of_nonneg_right hC1_div (Real.exp_pos _).le
    have hterm3 :
        (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) *
              (Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) ^ (m - 1))) ≤
        (ε / 4) * Real.exp (B_T * shiftSingularSum w h) := by
      obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = Real.sqrt (Real.sqrt (Real.log (R : ℝ))) := ⟨_, rfl⟩
      rw [← hM_eq]
      have hM_ge1 : 1 ≤ M := by
        rw [hM_eq]; exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hLr_ge1)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      have hM_4 : M ^ 4 = Real.log (R : ℝ) := by
        rw [hM_eq]
        calc (Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) ^ 4
            = ((Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) ^ 2) ^ 2 := by ring
          _ = Real.log (R : ℝ) := by rw [Real.sq_sqrt hsqrt_pos.le, Real.sq_sqrt hLr_pos.le]
      have hM_le_pow : M ≤ M ^ (m - 1) := by
        simpa [pow_one] using pow_le_pow_right₀ hM_ge1 (by omega : 1 ≤ m - 1)
      have hM_ge_C2 : 8 * C_tail2 / ε ≤ M := by
        have hle : (8 * C_tail2 / ε) ^ 4 ≤ M ^ 4 := by rw [hM_4]; exact hLr_C2
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge hle (pow_lt_pow_left₀ hlt hM_pos.le (by norm_num))
      have hle_C2 :
          (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
            ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ))) ≤ C_tail2 := by
        rw [hC2_eq]
        have hJ : J1 ^ (2 * t - 1) ≤ (J1 + 1) ^ (2 * T) :=
          (pow_le_pow_left₀ hJ1_nn (le_add_of_nonneg_right zero_le_one) _).trans
            (pow_le_pow_right₀ (by linarith only [hJ1_nn]) (by omega))
        have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left htT zero_le_two) hJ
              (pow_nonneg hJ1_nn _) (mul_nonneg zero_le_two (Nat.cast_nonneg T)))
            (Nat.cast_nonneg m))
          hfac2_nn
      have hC2_nn : 0 ≤ C_tail2 := by
        rw [hC2_eq]
        exact mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg T))
            (pow_nonneg (add_nonneg hJ1_nn zero_le_one) _))
          (Nat.cast_nonneg m)) hfac2_nn
      have hbase :
          (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
            ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) ≤ ε / 4 := by
        have hrew :
            (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
              ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
                ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) =
            ((2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
              ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
                ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ)))) / M ^ (m - 1) := by ring
        rw [hrew]
        calc _ ≤ C_tail2 / M ^ (m - 1) :=
              div_le_div_of_nonneg_right hle_C2 (pow_nonneg hM_pos.le _)
          _ ≤ C_tail2 / M := div_le_div_of_nonneg_left hC2_nn hM_pos hM_le_pow
          _ ≤ ε / 4 := by
              rw [div_le_iff₀ hM_pos]
              have h1 := (div_le_iff₀ hε).mp hM_ge_C2
              linarith only [h1, hC2_nn]
      calc _ ≤ (ε / 4) * 1 := by rwa [mul_one]
        _ ≤ (ε / 4) * Real.exp (B_T * shiftSingularSum w h) :=
            mul_le_mul_of_nonneg_left hexp_Sw_ge1 (by positivity)
    have hsum_err : J1 ^ (2 * t) * (Real.exp (a_base + b_sing) - 1) +
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t + (4 : ℝ) ^ t * shiftSingularSum w h) *
          (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Real.log (R : ℝ))⁻¹ +
        (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) *
              (Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) ^ (m - 1))) ≤
        (3 * ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
          C_T * (Real.exp (B_T * shiftSingularSum w h) - 1) := by
      calc _ ≤ ((ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
                C_T * (Real.exp (B_T * shiftSingularSum w h) - 1)) +
              (ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
              (ε / 4) * Real.exp (B_T * shiftSingularSum w h) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = _ := by ring
    have hnorm_le' : ‖((((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) *
        (∫ ξ : Fin t → ℝ × ℝ,
          (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t‖ ≤
        (3 * ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
          C_T * (Real.exp (B_T * shiftSingularSum w h) - 1) := by
      refine hnorm_le.trans ?_
      have heq_ab : (384 * (t : ℝ)) / Real.sqrt (Real.log (R : ℝ)) +
          4096 * (W : ℝ) * (t : ℝ) / Real.log (R : ℝ) +
          Kt / (w : ℝ) + Kt * shiftSingularSum w h = a_base + b_sing := by
        rw [ha_eq, hb_eq]
      rw [heq_ab]
      exact hsum_err
    calc (gyNormConst m)⁻¹ ^ t *
          ‖((((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) ^ t : ℝ) : ℂ) *
            (∫ ξ : Fin t → ℝ × ℝ,
              (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
                sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h)
                  (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
            (gyNormConst m : ℂ) ^ t‖
        ≤ 1 * ((3 * ε / 4) * Real.exp (B_T * shiftSingularSum w h) +
            C_T * (Real.exp (B_T * shiftSingularSum w h) - 1)) :=
          mul_le_mul hc_inv_pow hnorm_le' (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [shiftBoxAvg_eq_sum h]
  have hdisc := ((shift_discrepancy_err (m := m) (b₀ := b₀) (lo := lo) (H := H) h ht hW1 hR2
    hHR hc_ge1 hLr_ge1).trans hR1_bound).trans
    ((mul_one (ε / 4)).symm.le.trans (mul_le_mul_of_nonneg_left hexp_Sw_ge1 (by positivity)))
  exact (abs_sub_le _ _ _).trans ((add_le_add hdisc hmain).trans_eq (by ring))


end Dynamics
