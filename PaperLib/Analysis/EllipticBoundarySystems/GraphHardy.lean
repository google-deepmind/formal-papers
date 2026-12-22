/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume

/-!
# One-Dimensional `L²` Hardy Inequality and Lipschitz Graph Gluing

Under standard Lean axioms, analytic primitives supporting the Nitsche (1981)
symmetric-strain-preserving reflection
extension across a Lipschitz graph:

1. **One-dimensional `L²` Hardy inequality** (`integrableOn_hardy_Ioi_sq`,
   `integral_hardy_Ioi_sq_le`): bounds `∫_{r > 0} ((∫_0^r g) / r)² ≤ 4 ∫_{t > 0} g(t)²` for
   continuous nonnegative compactly supported `g`.
2. **Lipschitz gluing across a Lipschitz graph**
   (`lipschitzWith_of_continuous_of_norm_fderiv_le_graph`): any continuous function with bounded
   Fréchet derivative on both strict sides of a Lipschitz graph is globally Lipschitz.
3. **Null measure of a continuous graph** (`volume_graph_eq_zero`): a continuous graph hyperplane
   `{z | z.fst = φ z.snd}` has zero Lebesgue measure.

## Main declarations

* `TauCeti.PDE.integrableOn_hardy_Ioi_sq`
* `TauCeti.PDE.integral_hardy_Ioi_sq_le`
* `TauCeti.PDE.lipschitzWith_of_continuous_of_norm_fderiv_le_graph`
* `TauCeti.PDE.volume_graph_eq_zero`

## References

* J. A. Nitsche, *On Korn's second inequality*, RAIRO Anal. Numér. 15 (1981), 237–248.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### Section 1: One-Dimensional `L²` Hardy Inequality -/

section HardyInequality

/-- Integrability of the Hardy average square `r ↦ ((∫_0^r g) / r)²` on `(0, ∞)` for a continuous
nonnegative function `g` vanishing for `t ≥ M`. -/
theorem integrableOn_hardy_Ioi_sq {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_supp : ∃ M : ℝ, 0 < M ∧ ∀ t, M ≤ t → g t = 0) :
    IntegrableOn (fun r : ℝ ↦ ((∫ t in (0 : ℝ)..r, g t) / r) ^ 2) (Ioi (0 : ℝ)) volume := by
  obtain ⟨M, hM_pos, hM_zero⟩ := hg_supp
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hM_pos.le) hg_cont.continuousOn
  set K : ℝ := g t₀
  have hK_nonneg : 0 ≤ K := hg_nonneg t₀
  have hg_le_K : ∀ t, 0 ≤ t → g t ≤ K := fun t ht ↦ by
    by_cases htm : t ≤ M
    · exact ht₀_max ⟨ht, htm⟩
    · rw [hM_zero t (le_of_not_ge htm)]; exact hK_nonneg
  let G : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  have hG_nonneg : ∀ r, 0 ≤ r → 0 ≤ G r := fun r hr ↦
    intervalIntegral.integral_nonneg hr fun t _ ↦ hg_nonneg t
  have hG_le : ∀ r, 0 ≤ r → G r ≤ K * r := fun r hr ↦ by
    calc G r ≤ ∫ _ in (0 : ℝ)..r, K :=
          intervalIntegral.integral_mono_on hr (hg_cont.intervalIntegrable 0 r)
            intervalIntegrable_const fun t ht ↦ hg_le_K t ht.1
      _ = K * r := by simp [mul_comm]
  have hG_const : ∀ r, M ≤ r → G r = G M := fun r hr ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 M)
      (hg_cont.intervalIntegrable (μ := volume) M r)
    have hzero : ∫ t in M..r, g t = 0 := by
      have hcongr : ∫ t in M..r, g t = ∫ _ in M..r, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ hM_zero t (Set.uIcc_of_le hr ▸ ht).1
      simpa using hcongr
    dsimp only [G]; linarith
  have hsplit_set : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
  rw [hsplit_set]
  refine IntegrableOn.union ?_ ?_
  · have hcont_Ioc : ContinuousOn (fun r : ℝ ↦ (G r / r) ^ 2) (Ioc (0 : ℝ) M) :=
      (hG_cont.continuousOn.div (continuousOn_id (s := Ioc (0 : ℝ) M))
        fun r hr ↦ hr.1.ne').pow 2
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ (G r / r) ^ 2)
        (volume.restrict (Ioc (0 : ℝ) M)) :=
      hcont_Ioc.aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := K ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h1 : 0 ≤ G r / r := div_nonneg (hG_nonneg r hr.1.le) hr.1.le
    have h2 : G r / r ≤ K := (div_le_iff₀ hr.1).2 (hG_le r hr.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith) h2
  · have htail : IntegrableOn (fun r : ℝ ↦ (G M) ^ 2 * r ^ (-2 : ℝ)) (Ioi M) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM_pos).const_mul _
    refine htail.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := lt_trans hM_pos hr
    change G M ^ 2 * r ^ (-2 : ℝ) = (G r / r) ^ 2
    rw [hG_const r (le_of_lt hr), div_pow, div_eq_mul_inv,
      show (r ^ 2)⁻¹ = r ^ (-2 : ℝ) by rw [Real.rpow_neg hr_pos.le, Real.rpow_two]]

/-- **One-dimensional `L²` Hardy inequality**: for every continuous nonnegative `g : ℝ → ℝ`
vanishing on `[M, ∞)`, `∫_{r > 0} ((∫_0^r g) / r)² dr ≤ 4 ∫_{t > 0} g(t)² dt`. -/
theorem integral_hardy_Ioi_sq_le {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_supp : ∃ M : ℝ, 0 < M ∧ ∀ t, M ≤ t → g t = 0) :
    ∫ r in Ioi (0 : ℝ), ((∫ t in (0 : ℝ)..r, g t) / r) ^ 2 ≤
      4 * ∫ t in Ioi (0 : ℝ), (g t) ^ 2 := by
  obtain ⟨M, hM_pos, hM_zero⟩ := hg_supp
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hM_pos.le) hg_cont.continuousOn
  set K : ℝ := g t₀
  have hK_nonneg : 0 ≤ K := hg_nonneg t₀
  have hg_le_K : ∀ t, 0 ≤ t → g t ≤ K := fun t ht ↦ by
    by_cases htm : t ≤ M
    · exact ht₀_max ⟨ht, htm⟩
    · rw [hM_zero t (le_of_not_ge htm)]; exact hK_nonneg
  let G : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hG_deriv : ∀ r, HasDerivAt G (g r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
  have hG_nonneg : ∀ r, 0 ≤ r → 0 ≤ G r := fun r hr ↦
    intervalIntegral.integral_nonneg hr fun t _ ↦ hg_nonneg t
  have hG_le : ∀ r, 0 ≤ r → G r ≤ K * r := fun r hr ↦ by
    calc G r ≤ ∫ _ in (0 : ℝ)..r, K :=
          intervalIntegral.integral_mono_on hr (hg_cont.intervalIntegrable 0 r)
            intervalIntegrable_const fun t ht ↦ hg_le_K t ht.1
      _ = K * r := by simp [mul_comm]
  have hg2_cont : Continuous (fun t : ℝ ↦ (g t) ^ 2) := (continuous_pow 2).comp hg_cont
  have hg_sq_int : IntegrableOn (fun t : ℝ ↦ (g t) ^ 2) (Ioi (0 : ℝ)) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact hg2_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (integrableOn_zero (μ := volume) (s := Ioi M)).congr_fun
        (fun t ht ↦ by simp [hM_zero t (le_of_lt ht)]) measurableSet_Ioi
  have hhardy_int : IntegrableOn (fun r : ℝ ↦ (G r / r) ^ 2) (Ioi (0 : ℝ)) volume :=
    integrableOn_hardy_Ioi_sq hg_cont hg_nonneg ⟨M, hM_pos, hM_zero⟩
  have hbox_bound : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ r in Ioc a b, (G r / r) ^ 2 ≤ 4 * ∫ t in Ioi (0 : ℝ), (g t) ^ 2 := by
    intro a b ha hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (a / 2) (ε / (2 * K ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le_a : δ ≤ a := (min_le_left _ _).trans (by linarith)
    have hδ_le_b : δ ≤ b := hδ_le_a.trans hab
    have hδ_err : 2 * K ^ 2 * δ ≤ ε := by
      have h1 : δ ≤ ε / (2 * K ^ 2 + 1) := min_le_right _ _
      calc 2 * K ^ 2 * δ ≤ (2 * K ^ 2 + 1) * δ := by nlinarith
        _ ≤ (2 * K ^ 2 + 1) * (ε / (2 * K ^ 2 + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    let F : ℝ → ℝ := fun r ↦ -(G r) ^ 2 / r
    have hF_deriv : ∀ r ∈ uIcc δ b,
        HasDerivAt F ((G r / r) ^ 2 - 2 * (G r / r) * g r) r := by
      intro r hr
      rw [uIcc_of_le hδ_le_b] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hδ_pos hr.1
      have hGsq : HasDerivAt (fun x ↦ (G x) ^ 2) (2 * G r * g r) r := by
        have h1 : HasDerivAt (fun x ↦ G x * G x) (2 * G r * g r) r :=
          ((hG_deriv r).fun_mul (hG_deriv r)).congr_deriv (by ring)
        simpa only [sq] using h1
      have hnum : HasDerivAt (fun x ↦ -(G x) ^ 2) (-(2 * G r * g r)) r := hGsq.fun_neg
      have hq : HasDerivAt F ((-(2 * G r * g r) * r - -(G r) ^ 2 * 1) / r ^ 2) r :=
        hnum.fun_div (hasDerivAt_id r) hr_pos.ne'
      exact hq.congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hG_c : Continuous G :=
      intervalIntegral.continuous_primitive (fun x y ↦ hg_cont.intervalIntegrable x y) 0
    have hdiv_Icc : ContinuousOn (fun r ↦ G r / r) (Icc δ b) :=
      hG_c.continuousOn.div (continuousOn_id (s := Icc δ b)) fun r hr ↦
        (lt_of_lt_of_le hδ_pos hr.1).ne'
    have hcont_Icc : ContinuousOn (fun r ↦ (G r / r) ^ 2 - 2 * (G r / r) * g r) (uIcc δ b) := by
      rw [uIcc_of_le hδ_le_b]
      exact (hdiv_Icc.pow 2).sub ((continuousOn_const.mul hdiv_Icc).mul hg_cont.continuousOn)
    have hftc : ∫ r in δ..b, ((G r / r) ^ 2 - 2 * (G r / r) * g r) = F b - F δ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_Icc.intervalIntegrable
    have hdiv_cont : ContinuousOn (fun r ↦ (G r / r) ^ 2) (uIcc δ b) := by
      rw [uIcc_of_le hδ_le_b]
      exact hdiv_Icc.pow 2
    have hpt : ∀ r ∈ Icc δ b,
        (G r / r) ^ 2 ≤ 2 * ((G r / r) ^ 2 - 2 * (G r / r) * g r) + 4 * (g r) ^ 2 := fun r _ ↦ by
      nlinarith [sq_nonneg (G r / r - 2 * g r)]
    have hint1 : ∫ r in Ioc a b, (G r / r) ^ 2 ≤ ∫ r in Ioc δ b, (G r / r) ^ 2 :=
      setIntegral_mono_set
        (hhardy_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hδ_pos.le)))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_left hδ_le_a))
    have hint2 : ∫ r in Ioc δ b, (G r / r) ^ 2 ≤
        2 * (F b - F δ) + 4 * ∫ r in Ioc δ b, (g r) ^ 2 := by
      rw [← intervalIntegral.integral_of_le hδ_le_b, ← intervalIntegral.integral_of_le hδ_le_b]
      have hg2_int : IntervalIntegrable (fun r : ℝ ↦ (g r) ^ 2) volume δ b :=
        hg2_cont.intervalIntegrable δ b
      calc ∫ r in δ..b, (G r / r) ^ 2
          ≤ ∫ r in δ..b, (2 * ((G r / r) ^ 2 - 2 * (G r / r) * g r) + 4 * (g r) ^ 2) :=
            intervalIntegral.integral_mono_on hδ_le_b hdiv_cont.intervalIntegrable
              ((hcont_Icc.intervalIntegrable.const_mul 2).add (hg2_int.const_mul 4)) hpt
        _ = 2 * (∫ r in δ..b, ((G r / r) ^ 2 - 2 * (G r / r) * g r)) +
              4 * (∫ r in δ..b, (g r) ^ 2) := by
            rw [intervalIntegral.integral_add (hcont_Icc.intervalIntegrable.const_mul 2)
              (hg2_int.const_mul 4),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ = 2 * (F b - F δ) + 4 * ∫ r in δ..b, (g r) ^ 2 := by rw [hftc]
    have hFb_nonpos : F b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
        (lt_of_lt_of_le hδ_pos hδ_le_b).le
    have hFδ_bound : -F δ ≤ K ^ 2 * δ := by
      dsimp only [F]
      rw [neg_div, neg_neg]
      have hGδ : 0 ≤ G δ ∧ G δ ≤ K * δ := ⟨hG_nonneg δ hδ_pos.le, hG_le δ hδ_pos.le⟩
      have hsq : (G δ) ^ 2 ≤ (K * δ) ^ 2 := sq_le_sq' (by linarith) hGδ.2
      calc (G δ) ^ 2 / δ ≤ (K * δ) ^ 2 / δ := div_le_div_of_nonneg_right hsq hδ_pos.le
        _ = K ^ 2 * δ := by field_simp [hδ_pos.ne']
    have hg_mono : ∫ r in Ioc δ b, (g r) ^ 2 ≤ ∫ t in Ioi (0 : ℝ), (g t) ^ 2 :=
      setIntegral_mono_set hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hδ_pos.le)))
    linarith
  let Fseq : ℕ → ℝ → ℝ := fun n ↦
    (Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)).indicator (fun r ↦ (G r / r) ^ 2)
  have htend : Tendsto (fun n : ℕ ↦ ∫ r in Ioi (0 : ℝ), Fseq n r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), (G r / r) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun r ↦ (G r / r) ^ 2) ?_ hhardy_int ?_ ?_
    · intro n
      exact hhardy_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · intro n
      refine Eventually.of_forall fun r ↦ ?_
      dsimp only [Fseq]
      by_cases hr : r ∈ Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)
      · rw [Set.indicator_of_mem hr, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hr, norm_zero]
        exact sq_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hev : ∀ᶠ n : ℕ in atTop, Fseq n r = (G r / r) ^ 2 := by
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / r)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt r
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
        have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.2 ((le_max_left _ _).trans hn)
        have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.2 ((le_max_right _ _).trans hn)
        have hlo : 1 / (n + 1 : ℝ) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 / r < (n + 1 : ℝ) := lt_of_lt_of_le hN₁ (by linarith)
          rwa [div_lt_iff₀ hr, mul_comm] at h1
        have hhi : r ≤ (n + 1 : ℝ) := by linarith
        dsimp only [Fseq]
        exact Set.indicator_of_mem (s := Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)) ⟨hlo, hhi⟩ _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hle_seq : ∀ n : ℕ, ∫ r in Ioi (0 : ℝ), Fseq n r ≤ 4 * ∫ t in Ioi (0 : ℝ), (g t) ^ 2 := by
    intro n
    have ha : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hab : 1 / (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hsub : Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ) ⊆ Ioi (0 : ℝ) :=
      Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)
    have heq : ∫ r in Ioi (0 : ℝ), Fseq n r =
        ∫ r in Ioc (1 / (n + 1 : ℝ)) (n + 1 : ℝ), (G r / r) ^ 2 := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.2 hsub]
    rw [heq]
    exact hbox_bound ha hab
  exact le_of_tendsto htend (Eventually.of_forall hle_seq)

end HardyInequality

/-! ### Section 2: Global Lipschitz Gluing Across a Lipschitz Graph & Null Graph Measure -/

section GraphGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def graphFstL : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap

private def graphSndL : WithLp 2 (ℝ × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap

private lemma norm_sub_le_of_segment_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : WithLp 2 (ℝ × E) → F} {M : ℝ} {u v : WithLp 2 (ℝ × E)}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ f ((1 - s) • u + s • v) ∧
        ‖fderiv ℝ f ((1 - s) • u + s • v)‖ ≤ M) :
    ‖f v - f u‖ ≤ M * ‖v - u‖ := by
  let γ : ℝ → WithLp 2 (ℝ × E) := fun s ↦ (1 - s) • u + s • v
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (v - u) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • u) ((-1 : ℝ) • u) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const u |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ s) (v - u)) (Icc 0 1) s := fun s hs ↦
    ((hseg s hs).1.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ f (γ s) (v - u)‖ ≤ M * ‖v - u‖ := fun s hs ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hseg s (Ico_subset_Icc_self hs)).2 (norm_nonneg _))
  simpa [γ] using norm_image_sub_le_of_norm_deriv_le_segment_01' hcomp hbd

private lemma norm_sub_le_same_side_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {f : WithLp 2 (ℝ × E) → F} (hf_cont : Continuous f) {M : ℝ≥0}
    (hpos : ∀ z : WithLp 2 (ℝ × E), φ z.snd < z.fst →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ M)
    {z₁ z₂ : WithLp 2 (ℝ × E)} (h1 : φ z₁.snd ≤ z₁.fst) (h2 : φ z₂.snd ≤ z₂.fst) :
    ‖f z₁ - f z₂‖ ≤ (M : ℝ) * (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ := by
  have hstrict : ∀ {a b : WithLp 2 (ℝ × E)}, φ a.snd < a.fst → φ b.snd < b.fst →
      ‖f a - f b‖ ≤ (M : ℝ) * (2 * (L : ℝ) + 2) * ‖a - b‖ := by
    intro a b ha hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * (M : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let T : ℝ := max a.fst b.fst + (L : ℝ) * ‖a.snd - b.snd‖ + δ
    let p₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (T, a.snd)
    let p₂ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (T, b.snd)
    have hT_a : a.fst < T := by
      linarith [le_max_left a.fst b.fst, mul_nonneg L.coe_nonneg (norm_nonneg (a.snd - b.snd))]
    have hT_b : b.fst < T := by
      linarith [le_max_right a.fst b.fst, mul_nonneg L.coe_nonneg (norm_nonneg (a.snd - b.snd))]
    have hseg1 : ‖f p₁ - f a‖ ≤ (M : ℝ) * (T - a.fst) := by
      have hlen : ‖p₁ - a‖ = T - a.fst := by
        have heq : p₁ - a = WithLp.toLp 2 (T - a.fst, (0 : E)) := by
          apply (WithLp.ext_iff 2).2; ext1 <;> simp [p₁]
        rw [heq, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hT_a)]
      rw [← hlen]
      refine norm_sub_le_of_segment_fderiv_le fun s hs ↦ hpos _ ?_
      have hfst : ((1 - s) • a + s • p₁).fst = (1 - s) * a.fst + s * T := by simp [p₁]
      have hsnd : ((1 - s) • a + s • p₁).snd = a.snd := by simp [p₁, ← add_smul]
      rw [hfst, hsnd]; nlinarith [hs.1, hs.2]
    have hseg2 : ‖f p₂ - f p₁‖ ≤ (M : ℝ) * ‖b.snd - a.snd‖ := by
      have hlen : ‖p₂ - p₁‖ = ‖b.snd - a.snd‖ := by
        have heq : p₂ - p₁ = WithLp.toLp 2 ((0 : ℝ), b.snd - a.snd) := by
          apply (WithLp.ext_iff 2).2; ext1 <;> simp [p₁, p₂]
        rw [heq, WithLp.norm_toLp_snd]
      rw [← hlen]
      refine norm_sub_le_of_segment_fderiv_le fun s hs ↦ hpos _ ?_
      have hfst : ((1 - s) • p₁ + s • p₂).fst = T := by simp [p₁, p₂]; ring
      have hsnd : ((1 - s) • p₁ + s • p₂).snd = (1 - s) • a.snd + s • b.snd := by simp [p₁, p₂]
      rw [hfst, hsnd]
      have hlip : φ ((1 - s) • a.snd + s • b.snd) - φ a.snd ≤ (L : ℝ) * ‖a.snd - b.snd‖ := by
        have h1 := (le_abs_self _).trans (by
          simpa [Real.dist_eq, dist_eq_norm] using
            hφ.dist_le_mul ((1 - s) • a.snd + s • b.snd) a.snd)
        have hdiff : (1 - s) • a.snd + s • b.snd - a.snd = s • (b.snd - a.snd) := by module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev] at h1
        have hle : s * ‖a.snd - b.snd‖ ≤ ‖a.snd - b.snd‖ := by
          nlinarith [hs.2, norm_nonneg (a.snd - b.snd)]
        exact h1.trans (mul_le_mul_of_nonneg_left hle L.coe_nonneg)
      linarith [le_max_left a.fst b.fst]
    have hseg3 : ‖f b - f p₂‖ ≤ (M : ℝ) * (T - b.fst) := by
      have hlen : ‖b - p₂‖ = T - b.fst := by
        have heq : b - p₂ = WithLp.toLp 2 (b.fst - T, (0 : E)) := by
          apply (WithLp.ext_iff 2).2; ext1 <;> simp [p₂]
        rw [heq, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hT_b), neg_sub]
      rw [← hlen]
      refine norm_sub_le_of_segment_fderiv_le fun s hs ↦ hpos _ ?_
      have hfst : ((1 - s) • p₂ + s • b).fst = (1 - s) * T + s * b.fst := by simp [p₂]
      have hsnd : ((1 - s) • p₂ + s • b).snd = b.snd := by simp [p₂, ← add_smul]
      rw [hfst, hsnd]; nlinarith [hs.1, hs.2]
    have htri : ‖f a - f b‖ ≤ ‖f p₁ - f a‖ + ‖f p₂ - f p₁‖ + ‖f b - f p₂‖ := by
      calc ‖f a - f b‖ = ‖f b - f a‖ := norm_sub_rev _ _
        _ = ‖(f b - f p₂) + (f p₂ - f p₁) + (f p₁ - f a)‖ := by congr 1; abel
        _ ≤ ‖(f b - f p₂) + (f p₂ - f p₁)‖ + ‖f p₁ - f a‖ := norm_add_le _ _
        _ ≤ ‖f b - f p₂‖ + ‖f p₂ - f p₁‖ + ‖f p₁ - f a‖ := by gcongr; exact norm_add_le _ _
        _ = ‖f p₁ - f a‖ + ‖f p₂ - f p₁‖ + ‖f b - f p₂‖ := by ring
    have hmax_id : (max a.fst b.fst - a.fst) + (max a.fst b.fst - b.fst) = |a.fst - b.fst| := by
      rcases le_total a.fst b.fst with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    have hfst_le : |a.fst - b.fst| ≤ ‖a - b‖ := by
      simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := a - b)
    have hsnd_le : ‖a.snd - b.snd‖ ≤ ‖a - b‖ := WithLp.norm_snd_le (x := a - b)
    have hδ_term : 2 * (M : ℝ) * δ ≤ ε := by
      calc 2 * (M : ℝ) * δ ≤ (2 * (M : ℝ) + 1) * δ := by nlinarith [M.coe_nonneg]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    calc ‖f a - f b‖
        ≤ (M : ℝ) * (T - a.fst) + (M : ℝ) * ‖b.snd - a.snd‖ + (M : ℝ) * (T - b.fst) := by linarith
      _ = (M : ℝ) * (((max a.fst b.fst - a.fst) + (max a.fst b.fst - b.fst)) +
            (2 * (L : ℝ) + 1) * ‖a.snd - b.snd‖) + 2 * (M : ℝ) * δ := by
          rw [norm_sub_rev b.snd a.snd]; dsimp only [T]; ring
      _ ≤ (M : ℝ) * (‖a - b‖ + (2 * (L : ℝ) + 1) * ‖a - b‖) + ε := by
          rw [hmax_id]
          have hsum_le : |a.fst - b.fst| + (2 * (L : ℝ) + 1) * ‖a.snd - b.snd‖ ≤
              ‖a - b‖ + (2 * (L : ℝ) + 1) * ‖a - b‖ := by
            have hcoeff : 0 ≤ 2 * (L : ℝ) + 1 := by positivity
            nlinarith
          nlinarith [M.coe_nonneg]
      _ = (M : ℝ) * (2 * (L : ℝ) + 2) * ‖a - b‖ + ε := by ring
  let lift : ℝ → WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun r z ↦ z + r • WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have htend : Tendsto (fun n : ℕ ↦ ‖f (lift (1 / (n + 1 : ℝ)) z₁) -
      f (lift (1 / (n + 1 : ℝ)) z₂)‖) atTop (𝓝 ‖f z₁ - f z₂‖) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hL1 : Tendsto (fun n : ℕ ↦ lift (1 / (n + 1 : ℝ)) z₁) atTop (𝓝 z₁) := by
      simpa [lift] using tendsto_const_nhds.add (h0.smul_const (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
    have hL2 : Tendsto (fun n : ℕ ↦ lift (1 / (n + 1 : ℝ)) z₂) atTop (𝓝 z₂) := by
      simpa [lift] using tendsto_const_nhds.add (h0.smul_const (WithLp.toLp 2 ((1 : ℝ), (0 : E))))
    exact ((hf_cont.continuousAt.tendsto.comp hL1).sub
      (hf_cont.continuousAt.tendsto.comp hL2)).norm
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have h1' : φ (lift (1 / (n + 1 : ℝ)) z₁).snd < (lift (1 / (n + 1 : ℝ)) z₁).fst := by
    simp [lift]; linarith
  have h2' : φ (lift (1 / (n + 1 : ℝ)) z₂).snd < (lift (1 / (n + 1 : ℝ)) z₂).fst := by
    simp [lift]; linarith
  have hdiff : lift (1 / (n + 1 : ℝ)) z₁ - lift (1 / (n + 1 : ℝ)) z₂ = z₁ - z₂ := by
    dsimp only [lift]; abel
  have hbd := hstrict h1' h2'
  rwa [hdiff] at hbd

private lemma norm_sub_le_cross_graph {F : Type*} [NormedAddCommGroup F]
    {φ : E → ℝ} (hφ : Continuous φ) {f : WithLp 2 (ℝ × E) → F} {K : ℝ}
    (hsame_pos : ∀ {a b : WithLp 2 (ℝ × E)}, φ a.snd ≤ a.fst → φ b.snd ≤ b.fst →
      ‖f a - f b‖ ≤ K * ‖a - b‖)
    (hsame_neg : ∀ {a b : WithLp 2 (ℝ × E)}, a.fst ≤ φ a.snd → b.fst ≤ φ b.snd →
      ‖f a - f b‖ ≤ K * ‖a - b‖)
    {z₁ z₂ : WithLp 2 (ℝ × E)} (h1 : φ z₁.snd ≤ z₁.fst) (h2 : z₂.fst ≤ φ z₂.snd) :
    ‖f z₁ - f z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  let g : ℝ → ℝ := fun s ↦ ((1 - s) • z₁ + s • z₂).fst - φ ((1 - s) • z₁ + s • z₂).snd
  have hseg_cont : Continuous (fun s : ℝ ↦ (1 - s) • z₁ + s • z₂) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_cont : Continuous g :=
    (graphFstL.continuous.comp hseg_cont).sub (hφ.comp (graphSndL.continuous.comp hseg_cont))
  have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) :=
    ⟨by simpa [g] using sub_nonpos.2 h2, by simpa [g] using sub_nonneg.2 h1⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn h0_mem
  let zm : WithLp 2 (ℝ × E) := (1 - s) • z₁ + s • z₂
  have hzm_eq : zm.fst = φ zm.snd := sub_eq_zero.1 hgs
  have h1m : ‖f z₁ - f zm‖ ≤ K * ‖z₁ - zm‖ := hsame_pos h1 hzm_eq.ge
  have hm2 : ‖f zm - f z₂‖ ≤ K * ‖zm - z₂‖ := hsame_neg hzm_eq.le h2
  have hd1 : z₁ - zm = s • (z₁ - z₂) := by dsimp only [zm]; module
  have hd2 : zm - z₂ = (1 - s) • (z₁ - z₂) := by dsimp only [zm]; module
  have hdist_sum : ‖z₁ - zm‖ + ‖zm - z₂‖ = ‖z₁ - z₂‖ := by
    rw [hd1, hd2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
    ring
  calc ‖f z₁ - f z₂‖ ≤ ‖f z₁ - f zm‖ + ‖f zm - f z₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * (‖z₁ - zm‖ + ‖zm - z₂‖) := by linarith
    _ = K * ‖z₁ - z₂‖ := by rw [hdist_sum]

/-- **Global Lipschitz gluing across a Lipschitz graph**: a continuous function on
`WithLp 2 (ℝ × E)` whose Fréchet derivative has norm at most `M` on both strict sides of an
`L`-Lipschitz graph `φ` is globally `M * (2 * L + 2)`-Lipschitz. -/
theorem lipschitzWith_of_continuous_of_norm_fderiv_le_graph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {f : WithLp 2 (ℝ × E) → F} (hf_cont : Continuous f) {M : ℝ≥0}
    (hpos : ∀ z : WithLp 2 (ℝ × E), φ z.snd < z.fst →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ M)
    (hneg : ∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ M) :
    LipschitzWith (M * (2 * L + 2)) f := by
  have hsame_pos : ∀ {z₁ z₂ : WithLp 2 (ℝ × E)},
      φ z₁.snd ≤ z₁.fst → φ z₂.snd ≤ z₂.fst →
      ‖f z₁ - f z₂‖ ≤ (M : ℝ) * (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ :=
    fun h1 h2 ↦ norm_sub_le_same_side_pos hφ hf_cont hpos h1 h2
  have hsame_neg : ∀ {z₁ z₂ : WithLp 2 (ℝ × E)},
      z₁.fst ≤ φ z₁.snd → z₂.fst ≤ φ z₂.snd →
      ‖f z₁ - f z₂‖ ≤ (M : ℝ) * (2 * (L : ℝ) + 2) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ h1 h2
    let R : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
      { toFun := fun z ↦ WithLp.toLp 2 (-z.fst, z.snd)
        invFun := fun z ↦ WithLp.toLp 2 (-z.fst, z.snd)
        left_inv := fun z ↦ by apply (WithLp.ext_iff 2).2; ext1 <;> simp
        right_inv := fun z ↦ by apply (WithLp.ext_iff 2).2; ext1 <;> simp
        map_add' := fun x y ↦ by apply (WithLp.ext_iff 2).2; ext1 <;> simp [add_comm]
        map_smul' := fun c x ↦ by apply (WithLp.ext_iff 2).2; ext1 <;> simp
        norm_map' := fun z ↦ by
          refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
            simp [WithLp.prod_norm_sq_eq_of_L2] }
    have hR_pos : ∀ z : WithLp 2 (ℝ × E), (-φ) z.snd < z.fst →
        DifferentiableAt ℝ (f ∘ R) z ∧ ‖fderiv ℝ (f ∘ R) z‖ ≤ M := fun z hz ↦ by
      have hz' : (R z).fst < φ (R z).snd := by
        change -z.fst < φ z.snd; linarith [show -φ z.snd < z.fst from hz]
      have hfd := (hneg (R z) hz').1.hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      calc ‖(fderiv ℝ f (R z)).comp R.toContinuousLinearEquiv.toContinuousLinearMap‖
          ≤ ‖fderiv ℝ f (R z)‖ * ‖R.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M : ℝ) * 1 := by
            have hR1 : ‖R.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                rw [one_mul]; exact (R.norm_map v).le
            exact mul_le_mul (hneg (R z) hz').2 hR1 (norm_nonneg _) M.coe_nonneg
        _ = M := mul_one _
    have hres := norm_sub_le_same_side_pos hφ.neg (hf_cont.comp R.continuous) hR_pos
      (z₁ := R z₁) (z₂ := R z₂) (by change -φ z₁.snd ≤ -z₁.fst; linarith)
      (by change -φ z₂.snd ≤ -z₂.fst; linarith)
    have hRR : ∀ z, R (R z) = z := R.left_inv
    have hnorm : ‖R z₁ - R z₂‖ = ‖z₁ - z₂‖ := by rw [← map_sub, R.norm_map]
    simpa [Function.comp_apply, hRR, hnorm] using hres
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_total (φ z₁.snd) z₁.fst with h1 | h1 <;> rcases le_total (φ z₂.snd) z₂.fst with h2 | h2
  · exact hsame_pos h1 h2
  · exact norm_sub_le_cross_graph hφ.continuous hsame_pos hsame_neg h1 h2
  · rw [norm_sub_rev, norm_sub_rev z₁ z₂]
    exact norm_sub_le_cross_graph hφ.continuous hsame_pos hsame_neg h2 h1
  · exact hsame_neg h1 h2

end GraphGluing

section GraphNullMeasure

/-- A continuous graph `{z : WithLp 2 (ℝ × E) | z.fst = φ z.snd}` has zero Lebesgue measure. -/
theorem volume_graph_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) :
    volume ({z : WithLp 2 (ℝ × E) | z.fst = φ z.snd}) = 0 := by
  have hmp := measurePreserving_graphFlattening φ hφ
  have hmeas_zero : MeasurableSet ({z : WithLp 2 (ℝ × E) | z.fst = 0}) :=
    (isClosed_eq (graphFstL (E := E)).continuous continuous_const).measurableSet
  have hpre : (graphFlattening φ hφ) ⁻¹' {z : WithLp 2 (ℝ × E) | z.fst = 0} =
      {z : WithLp 2 (ℝ × E) | z.fst = φ z.snd} := by
    ext z; simp [sub_eq_zero]
  rw [← hpre, hmp.measure_preimage hmeas_zero.nullMeasurableSet]
  have hpre2 : (WithLp.ofLp (p := 2) (V := ℝ × E)) ⁻¹' (({0} : Set ℝ) ×ˢ (univ : Set E)) =
      {z : WithLp 2 (ℝ × E) | z.fst = 0} := by
    ext z; simp
  rw [← hpre2, (WithLp.volume_preserving_ofLp ℝ E).measure_preimage
    ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

end GraphNullMeasure

end TauCeti.PDE
