/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletHeat.DuhamelRegularity
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Global $H^2$ Well-Posedness and Duhamel Sine Series for the 1D Dirichlet Heat Equation

Global strong $H^2((0, 1))$ well-posedness on $[t_0, \infty)$ for
$$\partial_t u(x, t) = \partial_x^2 u(x, t) + \lambda(x)\,u(x, t) + F(x, t),
  \qquad u(0, t) = 0, \quad u(1, t) = U(t),$$
with $\lambda \in C([0, 1])$, $U \in C^2([t_0, \infty))$, and
$F \in C^1([t_0, \infty); L^2((0, 1)))$, together with the explicit Duhamel Fourier sine series
for $\lambda = 0$ on $[t_0, t]$ converging in $L^2((0, 1))$ and pointwise on $[0, 1)$ while
vanishing identically at $x = 1$.

## Main declarations

* `DirichletHeat.exists_isStrongDirichletHeatSol`.
* `DirichletHeat.duhamelCoeff`, `DirichletHeat.duhamelCoeff_def`,
  `DirichletHeat.repr_spatialSliceLp_eq_duhamel`,
  `DirichletHeat.hasSum_duhamel_spatialSliceLp`,
  `DirichletHeat.tendsto_duhamel_partialSum_of_mem_Ico`,
  `DirichletHeat.not_tendsto_duhamel_partialSum_at_one`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletHeat

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral TauCeti
open TauCeti.PDE (dirichletSineMode dirichletSineMode_apply unitIntervalSineHilbertBasis)
open scoped ContDiff ENNReal Interval Real

private lemma memLp_two_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

/-! ### 1. Global Strong $H^2$ Existence via Duhamel Contraction and Boundary Lift -/

section GlobalExistence

private lemma exists_duhamel_fixedPoint_Icc {T : ℝ} (hT : 0 < T) (Λ : L2₀ →L[ℝ] L2₀)
    (ψ h : ℝ → L2₀) (hψ : ContinuousOn ψ (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T)) :
    ∃ w : ℝ → L2₀, ContinuousOn w (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, w t = ψ t +
        ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Λ (w (t - s)) + h (t - s)) := by
  let ψ' : ℝ → L2₀ := fun t ↦ ψ (projIcc 0 T hT.le t)
  let h' : ℝ → L2₀ := fun t ↦ h (projIcc 0 T hT.le t)
  have hψ' : Continuous ψ' :=
    hψ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ (projIcc 0 T hT.le _).property
  have hh' : Continuous h' :=
    hh.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ (projIcc 0 T hT.le _).property
  let step : (ℝ → L2₀) → (ℝ → L2₀) := fun f t ↦
    ψ' t + ∫ s in (0 : ℝ)..t,
      unitIntervalHeatSemigroup s (Λ (f (projIcc 0 T hT.le (t - s))) + h' (t - s))
  let wSeq : ℕ → ℝ → L2₀ := fun n ↦ Nat.rec ψ' (fun _ f ↦ step f) n
  have hwSeq_cont : ∀ n : ℕ, Continuous (wSeq n) := fun n ↦ by
    induction n with
    | zero => exact hψ'
    | succ n ih =>
      have harg : Continuous fun r ↦ Λ (wSeq n (projIcc 0 T hT.le r)) + h' r :=
        (Λ.continuous.comp (ih.comp (continuous_subtypeVal.comp continuous_projIcc))).add hh'
      exact hψ'.add (continuous_duhamelHeatIntegral harg)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hwSeq_cont 1).sub (hwSeq_cont 0)).continuousOn (s := Icc 0 T)
  let K' : ℝ := max K 0
  let M : ℝ := ‖Λ‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hDiff_bnd : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ‖wSeq (n + 1) t - wSeq n t‖ ≤ K' * (M * t) ^ n / (n.factorial : ℝ) := fun n ↦ by
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hK t ht).trans (le_max_left K 0)
    | succ n ih =>
      intro t ht
      have heq_sub : wSeq (n + 2) t - wSeq (n + 1) t =
          ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s
            (Λ (wSeq (n + 1) (projIcc 0 T hT.le (t - s)) -
              wSeq n (projIcc 0 T hT.le (t - s)))) := by
        have hI : ∀ m, IntervalIntegrable (fun s ↦ unitIntervalHeatSemigroup s
            (Λ (wSeq m (projIcc 0 T hT.le (t - s))) + h' (t - s))) volume 0 t := fun m ↦
          (continuous_unitIntervalHeatSemigroup_uncurry.comp
            (continuous_id.prodMk (((Λ.continuous.comp ((hwSeq_cont m).comp
              (continuous_subtypeVal.comp continuous_projIcc))).add hh').comp
              (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
        change (ψ' t + ∫ s in (0 : ℝ)..t, _) - (ψ' t + ∫ s in (0 : ℝ)..t, _) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hI (n + 1)) (hI n)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← map_sub, add_sub_add_right_eq_sub, ← map_sub]
      rw [heq_sub]
      have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ‖unitIntervalHeatSemigroup s
          (Λ (wSeq (n + 1) (projIcc 0 T hT.le (t - s)) -
            wSeq n (projIcc 0 T hT.le (t - s))))‖ ≤
          K' * M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ) := fun s hs ↦ by
        have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1.le, ht.2]⟩
        rw [projIcc_of_mem hT.le hts]
        have h1 := norm_unitIntervalHeatSemigroup_apply_le_norm s
          (Λ (wSeq (n + 1) (t - s) - wSeq n (t - s)))
        have h2 := Λ.le_opNorm (wSeq (n + 1) (t - s) - wSeq n (t - s))
        have h3 := ih (t - s) hts
        refine h1.trans (h2.trans ?_)
        refine (mul_le_mul_of_nonneg_left h3 hM0).trans_eq ?_
        dsimp only [M]; rw [mul_pow]; ring
      have hint_bnd : (∫ s in (0 : ℝ)..t, K' * M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ)) =
          K' * (M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have h1 : (∫ s in (0 : ℝ)..t, K' * M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ)) =
            (K' * M ^ (n + 1) / (n.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, (t - s) ^ n := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [h1, intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ n) t, sub_zero, sub_self,
          integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have hIntG : IntervalIntegrable
          (fun s ↦ K' * M ^ (n + 1) * (t - s) ^ n / (n.factorial : ℝ)) volume 0 t :=
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).div_const
          _).intervalIntegrable 0 t
      exact (intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall hpt) hIntG).trans_eq hint_bnd
  have hTerm : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ‖wSeq (n + 1) t - wSeq n t‖ ≤ K' * (M * T) ^ n / (n.factorial : ℝ) := fun n t ht ↦
    (hDiff_bnd n t ht).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hM0 ht.1) (mul_le_mul_of_nonneg_left ht.2 hM0) n)
        (le_max_right K 0))
      (Nat.cast_nonneg _)
  have hSumBnd : Summable fun n : ℕ ↦ K' * (M * T) ^ n / (n.factorial : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (M * T)).mul_left K'
  let d : ℕ → ℝ → L2₀ := fun n t ↦ wSeq (n + 1) t - wSeq n t
  let w : ℝ → L2₀ := fun t ↦ ψ' t + ∑' n : ℕ, d n (projIcc 0 T hT.le t)
  have hd_bnd : ∀ n : ℕ, ∀ t : ℝ, ‖d n (projIcc 0 T hT.le t)‖ ≤
      K' * (M * T) ^ n / (n.factorial : ℝ) := fun n t ↦ hTerm n _ (projIcc 0 T hT.le t).property
  have hUnif : TendstoUniformly
      (fun N t ↦ ψ' t + ∑ n ∈ Finset.range N, d n (projIcc 0 T hT.le t)) w atTop := by
    have h0 := Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum_nat hSumBnd hd_bnd)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h0 ε hε] with N hN t
    have hN' := hN t
    rw [dist_eq_norm] at hN' ⊢
    simpa only [w, add_sub_add_left_eq_sub] using hN'
  have hw_cont : Continuous w := by
    refine hUnif.continuous (Eventually.of_forall fun N ↦ ?_).frequently
    exact hψ'.add (continuous_finsetSum _ fun n _ ↦
      ((hwSeq_cont (n + 1)).sub (hwSeq_cont n)).comp
        (continuous_subtypeVal.comp continuous_projIcc))
  have hPartial_eq : ∀ N t, t ∈ Icc 0 T →
      ψ' t + ∑ n ∈ Finset.range N, d n (projIcc 0 T hT.le t) = wSeq N t := fun N t ht ↦ by
    rw [projIcc_of_mem hT.le ht]
    induction N with
    | zero => simp [wSeq]
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp only [d]; abel
  have hw_lim : TendstoUniformlyOn wSeq w atTop (Icc 0 T) :=
    (hUnif.tendstoUniformlyOn (s := Icc 0 T)).congr
      (Eventually.of_forall fun N t ht ↦ hPartial_eq N t ht)
  refine ⟨w, hw_cont.continuousOn, fun t ht ↦ ?_⟩
  have hLHS : Tendsto (fun n ↦ wSeq (n + 1) t) atTop (𝓝 (w t)) :=
    (hw_lim.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
  have hRHS : Tendsto (fun n ↦ wSeq (n + 1) t) atTop
      (𝓝 (ψ t + ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Λ (w (t - s)) + h (t - s)))) := by
    have hψ_eq : ψ' t = ψ t := by simp [ψ', projIcc_of_mem hT.le ht]
    have hInt_eq : (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Λ (w (t - s)) + h (t - s))) =
        ∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Λ (w (t - s)) + h' (t - s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        simp [h', projIcc_of_mem hT.le hts]
    rw [← hψ_eq, hInt_eq]
    have hInt_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
          unitIntervalHeatSemigroup s (Λ (wSeq n (projIcc 0 T hT.le (t - s))) + h' (t - s))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, unitIntervalHeatSemigroup s (Λ (w (t - s)) + h' (t - s)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 hw_lim) (ε / ((M + 1) * (T + 1))) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hI : ∀ f : ℝ → L2₀, Continuous f → IntervalIntegrable (fun s ↦
            unitIntervalHeatSemigroup s (Λ (f (t - s)) + h' (t - s))) volume 0 t := fun f hf ↦
        (continuous_unitIntervalHeatSemigroup_uncurry.comp
          (continuous_id.prodMk (((Λ.continuous.comp hf).add hh').comp
            (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (hI (fun r ↦ wSeq n (projIcc 0 T hT.le r))
          ((hwSeq_cont n).comp (continuous_subtypeVal.comp continuous_projIcc)))
        (hI w hw_cont)]
      have hpt : ∀ s ∈ Ι (0 : ℝ) t, ‖unitIntervalHeatSemigroup s
            (Λ (wSeq n (projIcc 0 T hT.le (t - s))) + h' (t - s)) -
          unitIntervalHeatSemigroup s (Λ (w (t - s)) + h' (t - s))‖ ≤
          M * (ε / ((M + 1) * (T + 1))) := fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1.le, ht.2]⟩
        rw [projIcc_of_mem hT.le hts, ← map_sub, add_sub_add_right_eq_sub, ← map_sub]
        refine (norm_unitIntervalHeatSemigroup_apply_le_norm s _).trans
          ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hM0))
        have hd := hN n hn (t - s) hts
        rw [dist_comm, dist_eq_norm] at hd
        exact hd.le
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_lt ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      calc M * (ε / ((M + 1) * (T + 1))) * t
          ≤ M * (ε / ((M + 1) * (T + 1))) * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < (M + 1) * (ε / ((M + 1) * (T + 1))) * (T + 1) := by
          have : M * T < (M + 1) * (T + 1) := by nlinarith
          have hpos : 0 < ε / ((M + 1) * (T + 1)) := by positivity
          nlinarith
        _ = ε := by field_simp
    exact tendsto_const_nhds.add hInt_lim
  exact tendsto_nhds_unique hLHS hRHS

private lemma exists_homog_sol_Icc {T : ℝ} (hT : 0 < T) (Λ : L2₀ →L[ℝ] L2₀)
    {v₀ : H2₀} (hv₀ : HasDirichletZeroBC v₀) {G G' : ℝ → L2₀}
    (hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (G' t) (Icc 0 T) t)
    (hG' : ContinuousOn G' (Icc 0 T)) :
    ∃ v : ℝ → H2₀, ContinuousOn v (Icc 0 T) ∧ v 0 = v₀ ∧
      (∀ t ∈ Icc 0 T, HasDirichletZeroBC (v t) ∧
        HasDerivWithinAt (fun r ↦ Wkp.value 2 (v r))
          (h2SecondDerivLp (v t) + Λ (Wkp.value 2 (v t)) + G t) (Icc 0 T) t) := by
  let ψ : ℝ → L2₀ := fun t ↦
    unitIntervalHeatSemigroup t (h2SecondDerivLp v₀ + Λ (Wkp.value 2 v₀) + G 0)
  have hψ : ContinuousOn ψ (Icc 0 T) :=
    (continuous_unitIntervalHeatSemigroup_apply _).continuousOn
  obtain ⟨w, hw_cont, hw_eq⟩ := exists_duhamel_fixedPoint_Icc hT Λ ψ G' hψ hG'
  let V : ℝ → L2₀ := fun t ↦ Wkp.value 2 v₀ + ∫ τ in (0 : ℝ)..t, w τ
  have hV_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (w t) (Icc 0 T) t := fun t ht ↦ by
    let w' : ℝ → L2₀ := fun r ↦ w (projIcc 0 T hT.le r)
    have hw'c : Continuous w' :=
      hw_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun _ ↦ (projIcc 0 T hT.le _).property
    have hftc' := (intervalIntegral.integral_hasDerivAt_right (hw'c.intervalIntegrable 0 t)
      (hw'c.stronglyMeasurableAtFilter volume (𝓝 t)) hw'c.continuousAt).const_add
      (Wkp.value 2 v₀)
    have heqV : EqOn (fun r ↦ Wkp.value 2 v₀ + ∫ τ in (0 : ℝ)..r, w' τ) V (Icc 0 T) := fun r hr ↦ by
      dsimp only [V]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hr.1] at hτ
      dsimp only [w']; rw [projIcc_of_mem hT.le ⟨hτ.1, hτ.2.trans hr.2⟩]
    have hwt : w' t = w t := by dsimp only [w']; rw [projIcc_of_mem hT.le ht]
    rw [hwt] at hftc'
    exact hftc'.hasDerivWithinAt.congr (fun r hr ↦ (heqV hr).symm) (heqV ht).symm
  let H : ℝ → L2₀ := fun t ↦ Λ (V t) + G t
  let H' : ℝ → L2₀ := fun t ↦ Λ (w t) + G' t
  have hH_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t := fun t ht ↦
    ((Λ.hasFDerivAt.comp_hasDerivWithinAt t (hV_deriv t ht))).add (hG t ht)
  have hH'_cont : ContinuousOn H' (Icc 0 T) := (Λ.continuous.comp_continuousOn hw_cont).add hG'
  obtain ⟨v, hv_cont, hv0, hv_props⟩ := exists_duhamel_heat_sol_Icc hT hv₀ hH_deriv hH'_cont
  obtain ⟨hom, _, _, hhom_props, _⟩ := exists_h2_unitIntervalHeatSemigroup_sol hv₀
  have hhom_dd : ∀ r ≥ (0 : ℝ), h2SecondDerivLp (hom r) =
      unitIntervalHeatSemigroup r (h2SecondDerivLp v₀) := fun r hr ↦ by
    refine unitIntervalSineHilbertBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [repr_h2SecondDerivLp_of_hasDirichletZeroBC (hhom_props r hr).2.1 k, (hhom_props r hr).1,
      unitIntervalHeatSemigroup_repr, unitIntervalHeatSemigroup_repr,
      repr_h2SecondDerivLp_of_hasDirichletZeroBC hv₀ k]
    ring
  have hV_eq_val : ∀ t ∈ Icc 0 T, Wkp.value 2 (v t) = V t := fun t ht ↦ by
    let D : ℝ → L2₀ := fun r ↦
      unitIntervalHeatSemigroup r (Wkp.value 2 v₀) +
        (∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H (r - s))) - V r
    have hD_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt D 0 (Icc 0 T) r := fun r hr ↦ by
      have h1 : HasDerivWithinAt (fun s ↦ unitIntervalHeatSemigroup s (Wkp.value 2 v₀))
          (unitIntervalHeatSemigroup r (h2SecondDerivLp v₀)) (Icc 0 T) r := by
        have hsub_ic : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1
        have hbase := (hhom_props r hr.1).2.2.mono hsub_ic
        rw [hhom_dd r hr.1] at hbase
        exact hbase.congr (fun s hs ↦ (hhom_props s hs.1).1.symm) (hhom_props r hr.1).1.symm
      have h2 := hasDerivWithinAt_duhamelHeatIntegral_Icc hT hH_deriv hH'_cont hr
      have h3 := hV_deriv r hr
      have hsum := (h1.add h2).sub h3
      have hr_zero : unitIntervalHeatSemigroup r (h2SecondDerivLp v₀) +
          (unitIntervalHeatSemigroup r (H 0) +
            ∫ s in (0 : ℝ)..r, unitIntervalHeatSemigroup s (H' (r - s))) - w r = 0 := by
        have hH0 : H 0 = Λ (Wkp.value 2 v₀) + G 0 := by simp [H, V]
        rw [hH0, ← add_assoc (unitIntervalHeatSemigroup r (h2SecondDerivLp v₀)), ← map_add,
          ← add_assoc (h2SecondDerivLp v₀)]
        have hw_r := hw_eq r hr
        dsimp only [ψ, H'] at hw_r ⊢
        rw [hw_r]
        abel
      rwa [hr_zero] at hsum
    have hD0 : D 0 = 0 := by simp [D, V]
    have hDz := eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := 0) hD_deriv
      (fun _ _ ↦ by simp) (left_mem_Icc.2 hT.le) hD0 t ht
    rw [(hv_props t ht).2.1]
    exact sub_eq_zero.1 hDz
  refine ⟨v, hv_cont, hv0, fun t ht ↦ ⟨(hv_props t ht).1, ?_⟩⟩
  have hde := (hv_props t ht).2.2
  dsimp only [H] at hde
  rw [← hV_eq_val t ht] at hde
  exact hde.congr_deriv (by abel)

private lemma exists_unitCoordH2 :
    ∃ xH2 : H2₀, (∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), h2Rep xH2 ⟨x, hx⟩ = x) ∧
      h2SecondDerivLp xH2 = 0 := by
  have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hdd : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const']
  obtain ⟨xH2, hx0, _, hx2⟩ := Wkp.exists_two_of_contDiffOn
    (contDiff_id.contDiffOn.of_le le_top) (memLp_two_Ioo_of_continuousOn continuous_id.continuousOn)
    (hd ▸ memLp_two_Ioo_of_continuousOn continuous_const.continuousOn)
    (hdd ▸ memLp_two_Ioo_of_continuousOn continuous_const.continuousOn)
  refine ⟨xH2, fun x hx ↦ h2Rep_eq_of_continuousOn xH2 continuous_id.continuousOn hx0 ⟨x, hx⟩, ?_⟩
  ext1
  filter_upwards [coeFn_h2SecondDerivLp xH2, hx2,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht1 ht2 ht3
  rw [ht1, ht2, hdd, ht3]; rfl

private lemma exists_sol_shifted_Icc {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ T : ℝ} (hT : 0 < T) {u₀ : H2₀}
    (hU : ContDiffOn ℝ 2 U (Ici t₀)) (hF : ContDiffOn ℝ 1 F (Ici t₀))
    (hu₀_left : h2Rep u₀ ⟨0, by norm_num⟩ = 0)
    (hu₀_right : h2Rep u₀ ⟨1, by norm_num⟩ = U t₀) :
    ∃ u : ℝ → H2₀, ContinuousOn u (Icc t₀ (t₀ + T)) ∧ u t₀ = u₀ ∧
      (∀ t ∈ Icc t₀ (t₀ + T),
        h2Rep (u t) ⟨0, by norm_num⟩ = 0 ∧ h2Rep (u t) ⟨1, by norm_num⟩ = U t) ∧
      (∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt (fun r ↦ Wkp.value 2 (u r))
        (h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t)
        (Icc t₀ (t₀ + T)) t) := by
  obtain ⟨xH2, hxRep, hxdd⟩ := exists_unitCoordH2
  let v₀ : H2₀ := u₀ - U t₀ • xH2
  have hv₀_BC : HasDirichletZeroBC v₀ := by
    rw [hasDirichletZeroBC_iff]
    dsimp only [v₀]
    rw [h2Rep_sub, sub_apply, sub_apply,
      h2Rep_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hu₀_left, hu₀_right, hxRep 0 (by norm_num), hxRep 1 (by norm_num)]
    exact ⟨by ring, by ring⟩
  let U' : ℝ → ℝ := derivWithin U (Ici t₀)
  let U'' : ℝ → ℝ := derivWithin U' (Ici t₀)
  let F' : ℝ → L2₀ := derivWithin F (Ici t₀)
  have hU1 : ContDiffOn ℝ 1 U (Ici t₀) := hU.of_le one_le_two
  have hU'_cd : ContDiffOn ℝ 1 U' (Ici t₀) :=
    hU.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hU'_cont : ContinuousOn U' (Ici t₀) := hU'_cd.continuousOn
  have hU''_cont : ContinuousOn U'' (Ici t₀) :=
    hU'_cd.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  have hF'_cont : ContinuousOn F' (Ici t₀) :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  let xL2 : L2₀ := Wkp.value 2 xH2
  let G : ℝ → L2₀ := fun s ↦
    F (t₀ + s) + lamMulLp lam hlam (U (t₀ + s) • xL2) - U' (t₀ + s) • xL2
  let G' : ℝ → L2₀ := fun s ↦
    F' (t₀ + s) + lamMulLp lam hlam (U' (t₀ + s) • xL2) - U'' (t₀ + s) • xL2
  have hmaps : MapsTo (fun s ↦ t₀ + s) (Icc 0 T) (Ici t₀) := fun s hs ↦ by
    change t₀ ≤ t₀ + s; linarith [hs.1]
  have hG_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt G (G' s) (Icc 0 T) s := fun s hs ↦ by
    have hshift : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    have hts : t₀ + s ∈ Ici t₀ := hmaps hs
    have hFd : HasDerivWithinAt F (F' (t₀ + s)) (Ici t₀) (t₀ + s) :=
      ((hF.contDiffWithinAt hts).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hUd : HasDerivWithinAt U (U' (t₀ + s)) (Ici t₀) (t₀ + s) :=
      ((hU1.contDiffWithinAt hts).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hU'd : HasDerivWithinAt U' (U'' (t₀ + s)) (Ici t₀) (t₀ + s) :=
      ((hU'_cd.contDiffWithinAt hts).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hFc := hFd.scomp s hshift hmaps
    have hUc := hUd.comp s hshift hmaps
    have hU'c := hU'd.comp s hshift hmaps
    have hL1 : HasDerivWithinAt (fun r ↦ lamMulLp lam hlam (U (t₀ + r) • xL2))
        (lamMulLp lam hlam (U' (t₀ + s) • xL2)) (Icc 0 T) s := by
      have hs1 := hUc.smul_const xL2
      have hs2 := (lamMulLpL lam hlam).hasFDerivAt.comp_hasDerivWithinAt s hs1
      refine (hs2.congr (fun r _ ↦ by dsimp only [Function.comp_def]; rw [lamMulLpL_apply])
        (by dsimp only [Function.comp_def]; rw [lamMulLpL_apply])).congr_deriv ?_
      rw [lamMulLpL_apply, mul_one]
    have hL2 := hU'c.smul_const xL2
    exact (((hFc.add hL1).sub hL2).congr (fun r _ ↦ rfl) rfl).congr_deriv
      (by simp only [one_smul, mul_one]; rfl)
  have hG'_cont : ContinuousOn G' (Icc 0 T) := by
    have hcshift : Continuous fun s : ℝ ↦ t₀ + s := continuous_const.add continuous_id
    have hc1 : ContinuousOn (fun s ↦ F' (t₀ + s)) (Icc 0 T) :=
      hF'_cont.comp hcshift.continuousOn hmaps
    have hc2 : ContinuousOn (fun s ↦ lamMulLp lam hlam (U' (t₀ + s) • xL2)) (Icc 0 T) :=
      ((lamMulLpL lam hlam).continuous.comp_continuousOn
        ((hU'_cont.comp hcshift.continuousOn hmaps).smul continuousOn_const)).congr
        fun s _ ↦ (lamMulLpL_apply lam hlam _).symm
    have hc3 : ContinuousOn (fun s ↦ U'' (t₀ + s) • xL2) (Icc 0 T) :=
      (hU''_cont.comp hcshift.continuousOn hmaps).smul continuousOn_const
    exact (hc1.add hc2).sub hc3
  obtain ⟨v, hv_cont, hv0, hv_props⟩ :=
    exists_homog_sol_Icc hT (lamMulLpL lam hlam) hv₀_BC hG_deriv hG'_cont
  let u : ℝ → H2₀ := fun t ↦ v (t - t₀) + U t • xH2
  have hmaps_sub : MapsTo (fun t ↦ t - t₀) (Icc t₀ (t₀ + T)) (Icc 0 T) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_Ici : Icc t₀ (t₀ + T) ⊆ Ici t₀ := fun _ ht ↦ ht.1
  have hu_cont : ContinuousOn u (Icc t₀ (t₀ + T)) :=
    (hv_cont.comp (continuous_id.sub continuous_const).continuousOn hmaps_sub).add
      ((hU1.continuousOn.mono hIcc_Ici).smul continuousOn_const)
  refine ⟨u, hu_cont, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [u]; rw [sub_self, hv0]; dsimp only [v₀]; abel
  · have hbc := (hasDirichletZeroBC_iff _).1 (hv_props (t - t₀) (hmaps_sub ht)).1
    dsimp only [u]
    rw [h2Rep_add, add_apply, add_apply,
      h2Rep_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hbc.1, hbc.2, hxRep 0 (by norm_num), hxRep 1 (by norm_num)]
    exact ⟨by ring, by ring⟩
  · have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Icc t₀ (t₀ + T)) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hv_d := ((hv_props (t - t₀) (hmaps_sub ht)).2).scomp t hsub hmaps_sub
    have hUd : HasDerivWithinAt U (U' t) (Icc t₀ (t₀ + T)) t :=
      (((hU1.contDiffWithinAt ht.1).differentiableWithinAt one_ne_zero).hasDerivWithinAt).mono
        hIcc_Ici
    have hsum := hv_d.add (hUd.smul_const xL2)
    have hEq_fun : ∀ r : ℝ, Wkp.value 2 (v (r - t₀)) + U r • xL2 = Wkp.value 2 (u r) := fun r ↦ by
      dsimp only [u, xL2]
      rw [← Wkp.valueL_apply 2 (v (r - t₀) + U r • xH2), map_add, map_smul,
        Wkp.valueL_apply, Wkp.valueL_apply]
    refine (hsum.congr (fun r _ ↦ (hEq_fun r).symm) (hEq_fun t).symm).congr_deriv ?_
    have ht0 : t₀ + (t - t₀) = t := by ring
    dsimp only [G, u, xL2]
    rw [one_smul, lamMulLpL_apply, ht0, h2SecondDerivLp_add, h2SecondDerivLp_smul, hxdd,
      smul_zero, add_zero, ← Wkp.valueL_apply 2 (v (t - t₀) + U t • xH2), map_add, map_smul,
      Wkp.valueL_apply, Wkp.valueL_apply, lamMulLp_add]
    abel

/-- Global strong $H^2$ well-posedness on $[t_0, \infty)$ for the inhomogeneous 1D Dirichlet heat
equation $\partial_t u = u'' + \lambda(x) u + F(t)$ with $u(0, t) = 0$, $u(1, t) = U(t)$, and
$u(t_0) = u_0$, assuming $\lambda \in C([0, 1])$, $U \in C^2([t_0, \infty))$,
$F \in C^1([t_0, \infty); L^2(0, 1))$, and compatibility $(u_0)_{\mathrm{rep}}(0) = 0$,
$(u_0)_{\mathrm{rep}}(1) = U(t_0)$. -/
theorem exists_isStrongDirichletHeatSol {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Icc (0 : ℝ) 1))
    {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ : ℝ} {u₀ : H2₀}
    (hU : ContDiffOn ℝ 2 U (Ici t₀)) (hF : ContDiffOn ℝ 1 F (Ici t₀))
    (hu₀_left : h2Rep u₀ ⟨0, by norm_num⟩ = 0)
    (hu₀_right : h2Rep u₀ ⟨1, by norm_num⟩ = U t₀) :
    ∃ u : ℝ → H2₀, IsStrongDirichletHeatSol lam hlam U F t₀ u ∧ u t₀ = u₀ ∧
      ContDiffOn ℝ 1 (fun t ↦ Wkp.value 2 (u t)) (Ici t₀) := by
  choose uN huN_cont huN0 huN_bc huN_pde using
    fun n : ℕ ↦ exists_sol_shifted_Icc hlam (T := (n : ℝ) + 1) (by positivity)
      hU hF hu₀_left hu₀_right
  have hu_agree : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Icc t₀ (t₀ + ((m : ℝ) + 1)), uN m t = uN n t :=
    fun m n hmn ↦ eqOn_Icc_of_dirichletHeat_deriv (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (huN_cont m)
      ((huN_cont n).mono (Icc_subset_Icc_right (by
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith)))
      (huN_bc m) (fun t ht ↦ huN_bc n t ⟨ht.1, ht.2.trans (by
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith)⟩)
      (fun t ht ↦ (huN_pde m t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self)
      (fun t ht ↦
        ((huN_pde n t ⟨ht.1.le, ht.2.le.trans (by
          have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith)⟩).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by
            have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith)))))
      (by rw [huN0 m, huN0 n])
  let u : ℝ → H2₀ := fun t ↦ uN (Nat.ceil (max (t - t₀) 0)) t
  have hu_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Ico t₀ (t₀ + ((N : ℝ) + 1)) → u t = uN N t := by
    intro N t ht
    let k : ℕ := Nat.ceil (max (t - t₀) 0)
    have hkt : t - t₀ ≤ k := (le_max_left (t - t₀) 0).trans (Nat.le_ceil _)
    have hNt : t - t₀ < (N : ℝ) + 1 := by linarith [ht.2]
    rcases le_total k N with hkN | hNk
    · exact hu_agree k N hkN t ⟨ht.1, by linarith⟩
    · exact (hu_agree N k hNk t ⟨ht.1, ht.2.le⟩).symm
  have hu_nhds : ∀ t ≥ t₀, ∃ N : ℕ, (Ico t₀ (t₀ + ((N : ℝ) + 1)) ∈ 𝓝[Ici t₀] t) ∧
      (∀ s ∈ Ico t₀ (t₀ + ((N : ℝ) + 1)), u s = uN N s) := fun t ht ↦ by
    let N : ℕ := Nat.floor (t - t₀) + 1
    have hlt : t - t₀ < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (t - t₀)
    have ht_mem : t ∈ Ico t₀ (t₀ + ((N : ℝ) + 1)) := ⟨ht, by linarith⟩
    have hmem : Ico t₀ (t₀ + ((N : ℝ) + 1)) ∈ 𝓝[Ici t₀] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (t₀ + ((N : ℝ) + 1)), Iio_mem_nhds ht_mem.2, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    exact ⟨N, hmem, fun s hs ↦ hu_eq N hs⟩
  have hu_sol : IsStrongDirichletHeatSol lam hlam U F t₀ u :=
    { continuousOn_h2 := fun t ht ↦ by
        obtain ⟨N, hmem, heq⟩ := hu_nhds t ht
        have htm := mem_of_mem_nhdsWithin ht hmem
        have hIco : Ico t₀ (t₀ + ((N : ℝ) + 1)) ⊆ Icc t₀ (t₀ + ((N : ℝ) + 1)) := Ico_subset_Icc_self
        have hc1 : ContinuousWithinAt (uN N) (Ico t₀ (t₀ + ((N : ℝ) + 1))) t :=
          ((huN_cont N).continuousWithinAt (hIco htm)).mono hIco
        have hcN : ContinuousWithinAt (uN N) (Ici t₀) t := hc1.mono_left (nhdsWithin_le_of_mem hmem)
        exact hcN.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦ heq s hs)
          (heq t htm)
      bc_left := fun t ht ↦ by
        obtain ⟨N, hmem, heq⟩ := hu_nhds t ht
        have htm := mem_of_mem_nhdsWithin ht hmem
        rw [heq t htm]
        exact (huN_bc N t (Ico_subset_Icc_self htm)).1
      bc_right := fun t ht ↦ by
        obtain ⟨N, hmem, heq⟩ := hu_nhds t ht
        have htm := mem_of_mem_nhdsWithin ht hmem
        rw [heq t htm]
        exact (huN_bc N t (Ico_subset_Icc_self htm)).2
      pde := fun t ht ↦ by
        obtain ⟨N, hmem, heq⟩ := hu_nhds t ht
        have htm := mem_of_mem_nhdsWithin ht hmem
        have hdN := (huN_pde N t (Ico_subset_Icc_self htm)).mono Ico_subset_Icc_self
        have h2 : HasDerivWithinAt (fun r ↦ Wkp.value 2 (uN N r))
            (h2SecondDerivLp (uN N t) + lamMulLp lam hlam (Wkp.value 2 (uN N t)) + F t)
            (Ici t₀) t :=
          hdN.mono_of_mem_nhdsWithin hmem
        refine (h2.congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun s hs ↦ by rw [heq s hs])
          (by rw [heq t htm])).congr_deriv ?_
        rw [heq t htm] }
  have hu0 : u t₀ = u₀ := by
    rw [hu_eq 0 ⟨le_rfl, by linarith⟩, huN0 0]
  have hu_c1 : ContDiffOn ℝ 1 (fun t ↦ Wkp.value 2 (u t)) (Ici t₀) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici t₀)]
    refine ⟨fun t ht ↦ (hu_sol.pde t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hu_val : ContinuousOn (fun t ↦ Wkp.value 2 (u t)) (Ici t₀) :=
      ((Wkp.valueL 2).continuous.comp_continuousOn hu_sol.continuousOn_h2).congr
        fun t _ ↦ (Wkp.valueL_apply 2 (u t)).symm
    have h1 : ContinuousOn (fun t ↦ h2SecondDerivLp (u t)) (Ici t₀) :=
      (h2SecondDerivLpL.continuous.comp_continuousOn hu_sol.continuousOn_h2).congr
        fun t _ ↦ (h2SecondDerivLpL_apply (u t)).symm
    have h2 : ContinuousOn (fun t ↦ lamMulLp lam hlam (Wkp.value 2 (u t))) (Ici t₀) :=
      ((lamMulLpL lam hlam).continuous.comp_continuousOn hu_val).congr
        fun t _ ↦ (lamMulLpL_apply lam hlam _).symm
    have hcont_rhs : ContinuousOn
        (fun t ↦ h2SecondDerivLp (u t) + lamMulLp lam hlam (Wkp.value 2 (u t)) + F t) (Ici t₀) :=
      (h1.add h2).add hF.continuousOn
    exact hcont_rhs.congr fun t ht ↦ (hu_sol.pde t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  exact ⟨u, hu_sol, hu0, hu_c1⟩

end GlobalExistence

/-! ### 2. Duhamel Sine Coefficient Formula and Pointwise Convergence on $[0, 1)$ -/

section DuhamelSeries

/-- Explicit Duhamel formula for the $k$-th Dirichlet Fourier sine coefficient of the
inhomogeneous heat equation $\partial_t u = u'' + F(t)$ with $u(0, t) = 0$, $u(1, t) = U(t)$
on $[t_0, t]$. -/
def duhamelCoeff (U : ℝ → ℝ) (F : ℝ → L2₀) (u₀ : L2₀) (t₀ t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-dirichletHeatEigenval k * (t - t₀)) * unitIntervalSineHilbertBasis.repr u₀ k +
    (∫ τ in t₀..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
      unitIntervalSineHilbertBasis.repr (F τ) k) -
    Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) *
      ∫ τ in t₀..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ

/-- Definitional formula for `DirichletHeat.duhamelCoeff`. -/
theorem duhamelCoeff_def (U : ℝ → ℝ) (F : ℝ → L2₀) (u₀ : L2₀) (t₀ t : ℝ) (k : ℕ) :
    duhamelCoeff U F u₀ t₀ t k =
      Real.exp (-dirichletHeatEigenval k * (t - t₀)) * unitIntervalSineHilbertBasis.repr u₀ k +
        (∫ τ in t₀..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
          unitIntervalSineHilbertBasis.repr (F τ) k) -
        Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) *
          ∫ τ in t₀..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ := by rfl

/-- Exact Duhamel modal representation for any strong solution to $\partial_t u = u'' + F(t)$
with $u(0, t) = 0$ and $u(1, t) = U(t)$, requiring only continuity of $U$ and $F$ on
$[t_0, \infty)$. -/
theorem repr_spatialSliceLp_eq_duhamel {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ t : ℝ} {u : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U F t₀ u)
    (hU : ContinuousOn U (Ici t₀)) (hF : ContinuousOn F (Ici t₀)) (ht : t₀ ≤ t) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr (Wkp.value 2 (u t)) k =
      duhamelCoeff U F (Wkp.value 2 (u t₀)) t₀ t k := by
  let B := unitIntervalSineHilbertBasis
  let μ : ℝ := dirichletHeatEigenval k
  let c : ℝ → ℝ := fun τ ↦ B.repr (Wkp.value 2 (u τ)) k
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-μ * (t - τ))
  let g : ℝ → ℝ := fun τ ↦ φ τ * c τ
  let L : L2₀ →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).comp B.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hc_deriv : ∀ τ ∈ Icc t₀ t, HasDerivWithinAt c
      (-μ * c τ - Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) * U τ +
        B.repr (F τ) k)
      (Icc t₀ t) τ := fun τ hτ ↦ by
    have hsub_ic : Icc t₀ t ⊆ Ici t₀ := fun _ h ↦ h.1
    have hp := (hu.pde τ hτ.1).mono hsub_ic
    have hL := L.hasFDerivAt.comp_hasDerivWithinAt τ hp
    refine hL.congr_deriv ?_
    change B.repr (h2SecondDerivLp (u τ) + lamMulLp _ _ (Wkp.value 2 (u τ)) + F τ) k = _
    rw [lamMulLp_zero_eq_zero, add_zero, map_add, FunLike.coe_add, Pi.add_apply,
      repr_h2SecondDerivLp, hu.bc_left τ hτ.1, hu.bc_right τ hτ.1]
    dsimp only [μ, c]; ring
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (μ * φ τ) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -μ * (t - r)) μ τ := by
      simpa using (((hasDerivAt_id τ).const_sub t).const_mul (-μ))
    have hexp : HasDerivAt φ (Real.exp (-μ * (t - τ)) * μ) τ :=
      (Real.hasDerivAt_exp _).comp τ hlin
    rwa [mul_comm] at hexp
  have hg_deriv : ∀ τ ∈ Icc t₀ t, HasDerivWithinAt g
      (φ τ * B.repr (F τ) k -
        Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) * (φ τ * U τ))
      (Icc t₀ t) τ := fun τ hτ ↦ by
    have hm := (hφ_deriv τ).hasDerivWithinAt.mul (hc_deriv τ hτ)
    refine hm.congr_deriv ?_
    ring
  have hc_cont : ContinuousOn c (Icc t₀ t) := by
    have hval : ContinuousOn (fun τ ↦ Wkp.value 2 (u τ)) (Icc t₀ t) :=
      ((Wkp.valueL 2).continuous.comp_continuousOn
        (hu.continuousOn_h2.mono Icc_subset_Ici_self)).congr
        fun τ _ ↦ (Wkp.valueL_apply 2 (u τ)).symm
    exact L.continuous.comp_continuousOn hval
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    (Continuous.continuousOn (by fun_prop)).mul hc_cont
  have hInt1 : IntervalIntegrable (fun τ ↦ φ τ * B.repr (F τ) k) volume t₀ t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((L.continuous.comp_continuousOn (hF.mono Icc_subset_Ici_self)))).intervalIntegrable_of_Icc ht
  have hInt2 : IntervalIntegrable (fun τ ↦ φ τ * U τ) volume t₀ t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hU.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont
    (fun τ hτ ↦ (hg_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (hInt1.sub (hInt2.const_mul _))
  rw [intervalIntegral.integral_sub hInt1 (hInt2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hg_t : g t = c t := by simp [g, φ]
  have hg_t0 : g t₀ = Real.exp (-μ * (t - t₀)) * c t₀ := by simp [g, φ]
  rw [hg_t, hg_t0] at hftc
  dsimp only [duhamelCoeff, μ, φ, c] at *
  linarith

/-- $L^2((0, 1))$ orthogonal series convergence of the Duhamel sine expansion to
`Wkp.value 2 (u t)`. -/
theorem hasSum_duhamel_spatialSliceLp {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ t : ℝ} {u : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U F t₀ u)
    (hU : ContinuousOn U (Ici t₀)) (hF : ContinuousOn F (Ici t₀)) (ht : t₀ ≤ t) :
    HasSum (fun k : ℕ ↦ duhamelCoeff U F (Wkp.value 2 (u t₀)) t₀ t k •
      unitIntervalSineHilbertBasis k) (Wkp.value 2 (u t)) :=
  (unitIntervalSineHilbertBasis.hasSum_repr (Wkp.value 2 (u t))).congr_fun fun k ↦ by
    rw [repr_spatialSliceLp_eq_duhamel hu hU hF ht k]

/-- Pointwise convergence on $[0, 1)$ of the Duhamel Dirichlet sine series to
`DirichletHeat.h2Rep (u t) x` whenever $U$ and $F$ are continuous on $[t_0, \infty)$. -/
theorem tendsto_duhamel_partialSum_of_mem_Ico {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ t : ℝ} {u : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U F t₀ u)
    (hU : ContinuousOn U (Ici t₀)) (hF : ContinuousOn F (Ici t₀)) (ht : t₀ ≤ t)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        duhamelCoeff U F (Wkp.value 2 (u t₀)) t₀ t k * (Real.sqrt 2 * dirichletSineMode k x))
      atTop (𝓝 (h2Rep (u t) ⟨x, Ico_subset_Icc_self hx⟩)) := by
  have h1 := tendsto_sinePartialSum_h2Rep_of_left_zero (hu.bc_left t ht) hx
  refine h1.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_spatialSliceLp_eq_duhamel hu hU hF ht k]

/-- Pointwise nonconvergence at $x = 1$: when `U t ≠ 0`, every partial sum of the Duhamel sine
series vanishes at $x = 1$ and hence does not converge to `h2Rep (u t) 1 = U t`. -/
theorem not_tendsto_duhamel_partialSum_at_one {U : ℝ → ℝ} {F : ℝ → L2₀} {t₀ t : ℝ} {u : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const U F t₀ u)
    (ht : t₀ ≤ t) (hUt : U t ≠ 0) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        duhamelCoeff U F (Wkp.value 2 (u t₀)) t₀ t k * (Real.sqrt 2 * dirichletSineMode k 1))
      atTop (𝓝 (h2Rep (u t) ⟨1, by norm_num⟩)) := by
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N,
      duhamelCoeff U F (Wkp.value 2 (u t₀)) t₀ t k * (Real.sqrt 2 * dirichletSineMode k 1)) = 0 :=
    fun N ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [dirichletSineMode_apply, mul_one]
      have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
        exact_mod_cast Real.sin_nat_mul_pi (k + 1)
      rw [hsin, mul_zero, mul_zero]
  intro htend
  simp_rw [hsum] at htend
  have hEq : (0 : ℝ) = h2Rep (u t) ⟨1, by norm_num⟩ := tendsto_nhds_unique tendsto_const_nhds htend
  rw [hu.bc_right t ht] at hEq
  exact hUt hEq.symm

end DuhamelSeries

end DirichletHeat

end
