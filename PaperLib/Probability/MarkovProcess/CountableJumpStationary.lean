module

public import PaperLib.Probability.MarkovProcess.CountableJumpInvariant

import PaperLib.Probability.MarkovProcess.CountableJumpResolvent
import PaperLib.Statistics.Sufficiency.GaussianCompleteness
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Stationary Measures and Continuous-Time Doeblin Uniqueness for Jump Processes

This module proves that the rate-rescaled candidate measure `M.stationaryMeasureOfEmbedded μ`
from an embedded invariant probability law `μ` is invariant for the continuous-time semigroup
`M.transitionKernel t` (`t ≥ 0`), derives continuous-time Doeblin minorization from `K`-step
embedded singleton minorization, and establishes existence and uniqueness of the continuous-time
invariant probability measure.

## Main declarations

* `ProbabilityTheory.MarkJumpProcess.stationaryMeasureOfEmbedded_invariant`: invariance of
  `M.stationaryMeasureOfEmbedded μ` for `M.transitionKernel t` (`t ≥ 0`) via resolvent inversion.
* `ProbabilityTheory.MarkJumpProcess.embeddedKernel_pow_hold_le_prob`: `K`-step embedded lower
  bound with uniform holding-time cap.
* `ProbabilityTheory.MarkJumpProcess.isDoeblinMinorized_transitionKernel_of_embedded_pow`:
  continuous-time Doeblin minorization from `K`-step embedded minorization.
* `ProbabilityTheory.MarkJumpProcess.eq_stationaryMeasureOfEmbedded_of_invariant`,
  `ProbabilityTheory.MarkJumpProcess.existsUnique_invariant_of_embedded_pow_singleton_ge`:
  uniqueness and existence of the continuous-time invariant probability measure.

## References

* Felipe Penafiel, Kádmo Laxa, *Metastability and phase transition in a social network model
  with multiple opinions*, arXiv:2607.19651 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkJumpProcess

universe u v

variable {S : Type u} {ι : Type v} [Fintype ι] [Nonempty ι] (M : MarkJumpProcess S ι)

private lemma integral_Ioi_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) = lam⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (-lam)).exp.neg.div_const lam
    exact h1.congr_deriv (by simp only [mul_one]; field_simp [hlam.ne'])
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-lam * x) / lam) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -lam * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const lam
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (exp_neg_integrableOn_Ioi 0 hlam) htend
  simpa [div_eq_inv_mul] using heq

/-- **Rate-rescaled stationary measure invariance.** For a non-explosive `MarkJumpProcess` on a
countable state space with `Λ_min ≤ M.totalRate` (`0 < Λ_min`), any `M.embeddedKernel`-invariant
probability measure `μ` induces a `M.transitionKernel t`-invariant probability measure
`M.stationaryMeasureOfEmbedded μ` for every `t ≥ 0`. -/
theorem stationaryMeasureOfEmbedded_invariant [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] {μ : Measure S} [IsProbabilityMeasure μ] (hinv : M.embeddedKernel.Invariant μ)
    {Λ_min : ℝ} (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s)
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (M.transitionKernel t).Invariant (M.stationaryMeasureOfEmbedded μ) := by
  classical
  set π := M.stationaryMeasureOfEmbedded μ
  have hprob_π : IsProbabilityMeasure π :=
    M.isProbabilityMeasure_stationaryMeasureOfEmbedded hΛ hrate_ge
  have hzp_π : IsZeroOrProbabilityMeasure π := ⟨Or.inr hprob_π.measure_univ⟩
  have hfin_π : IsFiniteMeasure π := ⟨by rw [hprob_π.measure_univ]; exact ENNReal.one_lt_top⟩
  have hsf_π : SigmaFinite π := @MeasureTheory.IsFiniteMeasure.toSigmaFinite S _ π hfin_π
  have hprob_comp : ∀ s : ℝ, IsProbabilityMeasure ((M.transitionKernel s) ∘ₘ π) := fun s ↦
    ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (M.transitionKernel s).aemeasurable]
      simp [hprob_π.measure_univ]⟩
  have hzp_comp : ∀ s : ℝ, IsZeroOrProbabilityMeasure ((M.transitionKernel s) ∘ₘ π) := fun s ↦
    ⟨Or.inr (hprob_comp s).measure_univ⟩
  have hfin_comp : ∀ s : ℝ, IsFiniteMeasure ((M.transitionKernel s) ∘ₘ π) := fun s ↦
    ⟨by rw [(hprob_comp s).measure_univ]; exact ENNReal.one_lt_top⟩
  have hsf_comp : ∀ s : ℝ, SigmaFinite ((M.transitionKernel s) ∘ₘ π) := fun s ↦
    @MeasureTheory.IsFiniteMeasure.toSigmaFinite S _ _ (hfin_comp s)
  let c : ℝ := (M.rateWeightedMeasure μ Set.univ).toReal⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hc_eq : ∀ s : S, π.real {s} = c * ((M.totalRate s)⁻¹ * μ.real {s}) := fun s ↦
    M.stationaryMeasureOfEmbedded_real_singleton μ s
  have hc_mul : ∀ s : S, π.real {s} * M.totalRate s = c * μ.real {s} := fun s ↦ by
    have hq : M.totalRate s ≠ 0 := (M.totalRate_pos s).ne'
    rw [hc_eq s]; field_simp [hq]
  have hsumm_μ : Summable fun s : S ↦ μ.real {s} :=
    summable_of_sum_le (fun _ ↦ measureReal_nonneg) fun F ↦ by
      rw [sum_measureReal_singleton]
      exact measureReal_mono (Set.subset_univ (F : Set S)) (measure_ne_top _ _)
  have hsumm_π : Summable fun s : S ↦ π.real {s} :=
    summable_of_sum_le (fun _ ↦ measureReal_nonneg) fun F ↦ by
      rw [@sum_measureReal_singleton S _ π _ hsf_π F]
      exact measureReal_mono (Set.subset_univ (F : Set S))
        (@measure_ne_top _ _ π hfin_π Set.univ)
  have hcomp_real : ∀ (s : ℝ) (y : S),
      ((M.transitionKernel s) ∘ₘ π).real {y} =
        ∑' u : S, π.real {u} * (M.transitionKernel s u).real {y} := fun s y ↦ by
    rw [Measure.real, Measure.bind_apply (measurableSet_singleton y)
        (M.transitionKernel s).aemeasurable, lintegral_countable',
      ENNReal.tsum_toReal_eq fun u ↦ ENNReal.mul_ne_top
        (measure_ne_top _ _) (@measure_ne_top _ _ π hfin_π {u})]
    refine tsum_congr fun u ↦ ?_; rw [ENNReal.toReal_mul, mul_comm]; rfl
  have hπ_res : ∀ {lam : ℝ}, 0 < lam → ∀ y : S,
      ∑' u : S, π.real {u} * M.resolvent lam u y = lam⁻¹ * π.real {y} := fun {lam} hlam y ↦ by
    have hr_bd : ∀ u : S, 0 ≤ M.resolvent lam u y ∧ M.resolvent lam u y ≤ lam⁻¹ := fun u ↦
      ⟨M.resolvent_nonneg lam u y, M.resolvent_le_inv hlam u y (hexp u)⟩
    have hs1 : Summable fun u : S ↦ π.real {u} * (lam * M.resolvent lam u y) :=
      Summable.of_nonneg_of_le (fun u ↦ mul_nonneg measureReal_nonneg
          (mul_nonneg hlam.le (hr_bd u).1))
        (fun u ↦ by
          have h1 : lam * M.resolvent lam u y ≤ 1 := by
            simpa [mul_inv_cancel₀ hlam.ne'] using mul_le_mul_of_nonneg_left (hr_bd u).2 hlam.le
          exact mul_le_of_le_one_right measureReal_nonneg h1)
        hsumm_π
    have hs2 : Summable fun u : S ↦ π.real {u} * (M.totalRate u * M.resolvent lam u y) :=
      Summable.of_nonneg_of_le (fun u ↦ mul_nonneg measureReal_nonneg
          (mul_nonneg (M.totalRate_pos u).le (hr_bd u).1))
        (fun u ↦ by
          rw [← mul_assoc, hc_mul u, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr_bd u).2 measureReal_nonneg)
            hc_nn)
        ((hsumm_μ.mul_right lam⁻¹).mul_left c)
    have hs_r1 : Summable fun u : S ↦ π.real {u} * if u = y then (1 : ℝ) else 0 :=
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg measureReal_nonneg (by split_ifs <;> norm_num))
        (fun u ↦ mul_le_of_le_one_right measureReal_nonneg (by split_ifs <;> norm_num))
        hsumm_π
    have hs_r2 : Summable fun u : S ↦
        π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y :=
      Summable.of_nonneg_of_le (fun u ↦ mul_nonneg measureReal_nonneg
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.rate_pos u i).le (hr_bd _).1))
        (fun u ↦ by
          have hsum_le : ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y ≤
              M.totalRate u * lam⁻¹ := by
            calc
              ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y
                  ≤ ∑ i : ι, M.rate u i * lam⁻¹ :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hr_bd _).2
                  (M.rate_pos u i).le
              _ = M.totalRate u * lam⁻¹ := by rw [← Finset.sum_mul, M.totalRate_apply]
          calc
            π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y
                ≤ π.real {u} * (M.totalRate u * lam⁻¹) :=
              mul_le_mul_of_nonneg_left hsum_le measureReal_nonneg
            _ = c * (μ.real {u} * lam⁻¹) := by rw [← mul_assoc, hc_mul u, mul_assoc])
        ((hsumm_μ.mul_right lam⁻¹).mul_left c)
    have h_emb : ∑' u : S, μ.real {u} *
          ∑ i : ι, (M.rate u i / M.totalRate u) * M.resolvent lam (M.step i u) y =
        ∑' v : S, μ.real {v} * M.resolvent lam v y := by
      let g : S → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (M.resolvent lam v y)
      have hker : ∀ u : S, ∫⁻ v, g v ∂M.embeddedKernel u =
          ∑ i : ι, ENNReal.ofReal (M.rate u i / M.totalRate u) * g (M.step i u) := fun u ↦ by
        rw [M.embeddedKernel_apply u, lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      have hbind : ∑' u : S, μ {u} *
            (∑ i : ι, ENNReal.ofReal (M.rate u i / M.totalRate u) * g (M.step i u)) =
          ∑' v : S, μ {v} * g v := by
        calc
          ∑' u : S, μ {u} *
              (∑ i : ι, ENNReal.ofReal (M.rate u i / M.totalRate u) * g (M.step i u))
              = ∑' u : S, μ {u} * ∫⁻ v, g v ∂M.embeddedKernel u :=
            tsum_congr fun u ↦ by rw [hker u]
          _ = ∑' u : S, (∫⁻ v, g v ∂M.embeddedKernel u) * μ {u} :=
            tsum_congr fun u ↦ mul_comm _ _
          _ = ∫⁻ u, ∫⁻ v, g v ∂M.embeddedKernel u ∂μ := (lintegral_countable' _).symm
          _ = ∫⁻ v, g v ∂(M.embeddedKernel ∘ₘ μ) :=
            (Measure.lintegral_bind M.embeddedKernel.aemeasurable
              Measurable.of_discrete.aemeasurable).symm
          _ = ∫⁻ v, g v ∂μ := by rw [show M.embeddedKernel ∘ₘ μ = μ from hinv]
          _ = ∑' v : S, g v * μ {v} := lintegral_countable' _
          _ = ∑' v : S, μ {v} * g v := tsum_congr fun v ↦ mul_comm _ _
      have htoReal := congrArg ENNReal.toReal hbind
      rw [ENNReal.tsum_toReal_eq fun u ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ENNReal.ofReal_lt_top).ne,
        ENNReal.tsum_toReal_eq fun v ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          ENNReal.ofReal_ne_top] at htoReal
      convert htoReal using 1 <;> refine tsum_congr fun u ↦ ?_
      · rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ ↦
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (div_nonneg (M.rate_pos u i).le (M.totalRate_pos u).le),
          ENNReal.toReal_ofReal (hr_bd _).1]
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr_bd u).1]; rfl
    have h_step : ∑' u : S, π.real {u} * (M.totalRate u * M.resolvent lam u y) =
        ∑' u : S, π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y := by
      calc
        ∑' u : S, π.real {u} * (M.totalRate u * M.resolvent lam u y)
            = ∑' u : S, c * (μ.real {u} * M.resolvent lam u y) := tsum_congr fun u ↦ by
          rw [← mul_assoc, hc_mul u, mul_assoc]
        _ = c * ∑' u : S, μ.real {u} * M.resolvent lam u y := tsum_mul_left
        _ = c * ∑' u : S, μ.real {u} *
              ∑ i : ι, (M.rate u i / M.totalRate u) * M.resolvent lam (M.step i u) y := by
          rw [h_emb]
        _ = ∑' u : S, c * (μ.real {u} *
              ∑ i : ι, (M.rate u i / M.totalRate u) * M.resolvent lam (M.step i u) y) :=
          tsum_mul_left.symm
        _ = ∑' u : S, π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y := by
          refine tsum_congr fun u ↦ ?_
          rw [hc_eq u]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hq : M.totalRate u ≠ 0 := (M.totalRate_pos u).ne'
          field_simp [hq]
    have hsum_id : ∑' u : S, π.real {u} * ((lam + M.totalRate u) * M.resolvent lam u y) =
        ∑' u : S, (π.real {u} * (if u = y then (1 : ℝ) else 0) +
          π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y) :=
      tsum_congr fun u ↦ by rw [M.resolvent_identity hexp hlam u y, mul_add]
    have hlhs_split : ∑' u : S, π.real {u} * ((lam + M.totalRate u) * M.resolvent lam u y) =
        lam * (∑' u : S, π.real {u} * M.resolvent lam u y) +
          ∑' u : S, π.real {u} * (M.totalRate u * M.resolvent lam u y) := by
      have hre : (fun u : S ↦ π.real {u} * ((lam + M.totalRate u) * M.resolvent lam u y)) =
          fun u : S ↦ π.real {u} * (lam * M.resolvent lam u y) +
            π.real {u} * (M.totalRate u * M.resolvent lam u y) := funext fun u ↦ by ring
      rw [hre, hs1.tsum_add hs2,
        show (∑' u : S, π.real {u} * (lam * M.resolvent lam u y)) =
          lam * ∑' u : S, π.real {u} * M.resolvent lam u y by
        rw [← tsum_mul_left]; refine tsum_congr fun u ↦ by ring]
    have hrhs_split : ∑' u : S, (π.real {u} * (if u = y then (1 : ℝ) else 0) +
          π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y) =
        π.real {y} +
          ∑' u : S, π.real {u} * ∑ i : ι, M.rate u i * M.resolvent lam (M.step i u) y := by
      rw [hs_r1.tsum_add hs_r2, tsum_eq_single y (fun u hu ↦ by simp [hu])]; simp
    rw [hlhs_split, hrhs_split, h_step] at hsum_id
    have hmul_eq : lam * ∑' u : S, π.real {u} * M.resolvent lam u y = π.real {y} := by linarith
    exact (eq_inv_mul_iff_mul_eq₀ hlam.ne').mpr hmul_eq
  have hpoint : ∀ (y : S) {t₀ : ℝ}, 0 ≤ t₀ →
      ((M.transitionKernel t₀) ∘ₘ π).real {y} = π.real {y} := fun y {t₀} ht₀ ↦ by
    let f : ℝ → ℝ := fun s ↦ ((M.transitionKernel s) ∘ₘ π).real {y} - π.real {y}
    have hcomp_sm : AEStronglyMeasurable (fun s : ℝ ↦ ((M.transitionKernel s) ∘ₘ π).real {y})
        (volume.restrict (Set.Ioi 0)) := by
      obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat S
      let pre : ℕ → Finset S := fun n ↦ (Finset.range n).preimage e he_inj.injOn
      let P : ℕ → ℝ → ℝ := fun n s ↦
        ∑ u ∈ pre n, π.real {u} * (M.transitionKernel s u).real {y}
      have hP_sm : ∀ n : ℕ, AEStronglyMeasurable (P n) (volume.restrict (Set.Ioi 0)) := fun n ↦
        Finset.aestronglyMeasurable_fun_sum _ fun u _ ↦
          (M.aestronglyMeasurable_transitionKernel_real_Ioi u y (hexp u)).const_mul (π.real {u})
      have htend : ∀ s : ℝ, Tendsto (fun n ↦ P n s) atTop
          (𝓝 ((M.transitionKernel s ∘ₘ π).real {y})) := fun s ↦ by
        rw [hcomp_real s y]
        have hs_sum : Summable fun u : S ↦ π.real {u} * (M.transitionKernel s u).real {y} :=
          Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
            (fun u ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hsumm_π
        have hpre_top : Tendsto pre atTop atTop := Filter.tendsto_atTop_atTop.mpr fun F ↦
          ⟨F.sup e + 1, fun n hn u hu ↦ Finset.mem_preimage.mpr (Finset.mem_range.mpr
            (Nat.lt_of_le_of_lt (Finset.le_sup (f := e) hu) (Nat.lt_of_succ_le hn)))⟩
        exact hs_sum.hasSum.comp hpre_top
      exact aestronglyMeasurable_of_tendsto_ae atTop hP_sm (ae_of_all _ htend)
    have hf_sm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
      hcomp_sm.sub aestronglyMeasurable_const
    have hf_int : ∀ {lam : ℝ}, 0 < lam →
        Integrable (fun s : ℝ ↦ f s * Real.exp (-lam * s)) (volume.restrict (Set.Ioi 0)) :=
      fun {lam} hlam ↦ (exp_neg_integrableOn_Ioi 0 hlam).mono'
        (hf_sm.mul (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun s ↦ by
          have hf_le : |f s| ≤ 1 := by
            dsimp only [f]
            rw [abs_sub_le_iff]
            have h01 : 0 ≤ ((M.transitionKernel s) ∘ₘ π).real {y} := measureReal_nonneg
            have h02 : 0 ≤ π.real {y} := measureReal_nonneg
            have h11 : ((M.transitionKernel s) ∘ₘ π).real {y} ≤ 1 :=
              @measureReal_le_one S _ _ (hzp_comp s) _
            have h12 : π.real {y} ≤ 1 := @measureReal_le_one S _ _ hzp_π _
            constructor <;> linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le hf_le)
    have hf_lap : ∀ {lam : ℝ}, 0 < lam →
        ∫ s in Set.Ioi (0 : ℝ), f s * Real.exp (-lam * s) = 0 := fun {lam} hlam ↦ by
      let G : S → ℝ → ℝ := fun u s ↦
        π.real {u} * (Real.exp (-lam * s) * (M.transitionKernel s u).real {y})
      have hG_int : ∀ u : S, Integrable (G u) (volume.restrict (Set.Ioi 0)) := fun u ↦ by
        refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul (π.real {u})).mono'
          (((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (M.aestronglyMeasurable_transitionKernel_real_Ioi u y (hexp u))).const_mul
              (π.real {u})) (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
          measureReal_le_one) measureReal_nonneg
      have hG_sum : Summable fun u : S ↦ ∫ s in Set.Ioi (0 : ℝ), ‖G u s‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun u ↦ ?_) (hsumm_π.mul_right lam⁻¹)
        rw [← integral_Ioi_exp_neg_mul hlam, ← integral_const_mul]
        refine setIntegral_mono_on (hG_int u).norm ((exp_neg_integrableOn_Ioi 0 hlam).const_mul _)
          measurableSet_Ioi fun s _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one) measureReal_nonneg
      have hswap := integral_tsum_of_summable_integral_norm hG_int hG_sum
      have h_tsum_eq : ∀ s : ℝ, ∑' u : S, G u s =
          ((M.transitionKernel s) ∘ₘ π).real {y} * Real.exp (-lam * s) := fun s ↦ by
        rw [hcomp_real s y, ← tsum_mul_right]
        refine tsum_congr fun u ↦ by dsimp only [G]; ring
      have hlhs_eq : ∑' u : S, ∫ s in Set.Ioi (0 : ℝ), G u s = lam⁻¹ * π.real {y} := by
        rw [← hπ_res hlam y]
        refine tsum_congr fun u ↦ ?_; dsimp only [G]; rw [integral_const_mul, M.resolvent_def]
      have hcomp_lap : ∫ s in Set.Ioi (0 : ℝ),
          ((M.transitionKernel s) ∘ₘ π).real {y} * Real.exp (-lam * s) = lam⁻¹ * π.real {y} := by
        rw [← hlhs_eq, hswap]; exact integral_congr_ae (ae_of_all _ fun s ↦ (h_tsum_eq s).symm)
      have hconst_lap : ∫ s in Set.Ioi (0 : ℝ), π.real {y} * Real.exp (-lam * s) =
          lam⁻¹ * π.real {y} := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul hlam, mul_comm]
      have h1 : Integrable (fun s : ℝ ↦
          ((M.transitionKernel s) ∘ₘ π).real {y} * Real.exp (-lam * s))
          (volume.restrict (Set.Ioi 0)) :=
        (exp_neg_integrableOn_Ioi 0 hlam).mono'
          (hcomp_sm.mul (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
              abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (Real.exp_pos _).le
              (@measureReal_le_one S _ _ (hzp_comp s) _))
      have h2 : Integrable (fun s : ℝ ↦ π.real {y} * Real.exp (-lam * s))
          (volume.restrict (Set.Ioi 0)) :=
        (exp_neg_integrableOn_Ioi 0 hlam).const_mul _
      rw [show (fun s : ℝ ↦ f s * Real.exp (-lam * s)) = fun s ↦
          ((M.transitionKernel s) ∘ₘ π).real {y} * Real.exp (-lam * s) -
            π.real {y} * Real.exp (-lam * s) from funext fun s ↦ by dsimp only [f]; ring,
        integral_sub h1 h2, hcomp_lap, hconst_lap, sub_self]
    have hae0 : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      ae_eq_zero_of_integral_exp_mul_eq_zero hf_sm (a := -2) (b := -1) (by norm_num)
        (fun r ⟨_, hr⟩ ↦ by
          simpa only [neg_neg] using hf_int (neg_pos.mpr (hr.trans (by norm_num))))
        (fun r ⟨_, hr⟩ ↦ by
          simpa only [neg_neg] using hf_lap (neg_pos.mpr (hr.trans (by norm_num))))
    by_contra hne
    have hrc := @continuousWithinAt_comp_transitionKernel_singleton S ι _ _ M _ _
      π hfin_π y hexp t₀ ht₀
    have hf_rc : ContinuousWithinAt f (Set.Ici t₀) t₀ := hrc.sub continuousWithinAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hf_rc (|f t₀| / 2)
      (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
    have hsub : Set.Ioo t₀ (t₀ + δ) ⊆ Set.Ioi 0 ∩ {s : ℝ | f s ≠ 0} := fun s ⟨hs1, hs2⟩ ↦
      ⟨lt_of_le_of_lt ht₀ hs1, fun hs0 ↦ by
        have hlt := hδ (Set.mem_Ici.mpr hs1.le) (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]; linarith)
        rw [Real.dist_eq, hs0, zero_sub, abs_neg] at hlt
        linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]⟩
    have hzero : volume (Set.Ioi (0 : ℝ) ∩ {s : ℝ | f s ≠ 0}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
      exact ae_iff.mp hae0
    have hvol := (measure_mono hsub).trans_eq hzero
    rw [Real.volume_Ioo, add_sub_cancel_left] at hvol
    exact not_le_of_gt (ENNReal.ofReal_pos.mpr hδ_pos) hvol
  rw [Kernel.Invariant]
  exact (@MeasureTheory.ext_iff_measureReal_singleton S _ _ ((M.transitionKernel t) ∘ₘ π) π
    (hsf_comp t) hsf_π).mpr fun y ↦ hpoint y ht

/-- For `K : ℕ`, starting state `u : S`, target `B : Set S`, and holding-time threshold `δ ≥ 0`,
if `Λ_min ≤ M.totalRate` (`0 < Λ_min`), then the probability that `M.stateAtStep u ω K ∈ B`
while all first `K` holding times stay at most `δ` is at least
`(ENNReal.ofReal (1 - Real.exp (-Λ_min * δ))) ^ K * (M.embeddedKernel ^ K) u B`. -/
theorem embeddedKernel_pow_hold_le_prob [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] {Λ_min : ℝ} (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s)
    (u : S) (K : ℕ) (B : Set S) {δ : ℝ} (hδ : 0 ≤ δ) :
    (ENNReal.ofReal (1 - Real.exp (-Λ_min * δ))) ^ K * (M.embeddedKernel ^ K) u B ≤
      markJumpClockMeasure ι
        {ω | M.stateAtStep u ω K ∈ B ∧ ∀ m < K, M.holdAtStep u ω m ≤ δ} := by
  induction K generalizing u with
  | zero =>
    simp only [pow_zero, one_mul, Nat.not_lt_zero, false_implies, implies_true, and_true,
      stateAtStep_zero]
    change (Kernel.id : Kernel S S) u B ≤ _
    rw [Kernel.id_apply, Measure.dirac_apply' u (DiscreteMeasurableSpace.forall_measurableSet B)]
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem hu, Pi.one_apply, show {ω : JumpClockSpace ι | u ∈ B} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ hu, measure_univ]
    · rw [Set.indicator_of_notMem hu]; exact zero_le
  | succ K ih =>
    let E : S → Set (JumpClockSpace ι) := fun v ↦
      {ω | M.stateAtStep v ω K ∈ B ∧ ∀ m < K, M.holdAtStep v ω m ≤ δ}
    have hE_meas : ∀ v : S, MeasurableSet (E v) := fun v ↦ by
      rw [show E v = ((fun ω ↦ M.stateAtStep v ω K) ⁻¹' B) ∩
          ⋂ m ∈ Finset.range K, (fun ω ↦ M.holdAtStep v ω m) ⁻¹' Set.Iic δ by
        ext ω; simp [E, Finset.mem_range]]
      exact ((DiscreteMeasurableSpace.forall_measurableSet B).preimage
          (M.measurable_stateAtStep v K)).inter
        (Finset.measurableSet_biInter _ fun m _ ↦
          measurableSet_Iic.preimage (M.measurable_holdAtStep v m))
    have hsplit : {ω : JumpClockSpace ι | M.stateAtStep u ω (K + 1) ∈ B ∧
          ∀ m < K + 1, M.holdAtStep u ω m ≤ δ} =
        ⋃ i ∈ (Finset.univ : Finset ι),
          ({ω | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} ∩
            shiftJumpClock 1 ⁻¹' E (M.step i u)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
        Set.mem_inter_iff, Set.mem_preimage, E]
      have hst1 : M.stateAtStep u ω 1 = M.step (M.stepMark u (ω 0)) u := by
        simp [stateAtStep_succ]
      constructor
      · rintro ⟨hB, hhold⟩
        refine ⟨M.stepMark u (ω 0), ⟨rfl, ?_⟩, ?_, fun m hm ↦ ?_⟩
        · simpa [holdAtStep_apply] using hhold 0 (Nat.zero_lt_succ K)
        · rw [← M.stateAtStep_shiftJumpClock u 1 ω K, hst1] at hB
          exact hB
        · rw [← hst1, M.holdAtStep_shiftJumpClock]
          exact hhold (m + 1) (Nat.add_lt_add_right hm 1)
      · rintro ⟨i, ⟨hi, h0⟩, hB, hm⟩
        refine ⟨?_, fun m hm_lt ↦ ?_⟩
        · rw [← M.stateAtStep_shiftJumpClock u 1 ω K, hst1, hi]
          exact hB
        · cases m with
          | zero => simpa [holdAtStep_apply] using h0
          | succ m =>
            rw [← M.holdAtStep_shiftJumpClock u 1 ω m, hst1, hi]
            exact hm m (Nat.lt_of_add_lt_add_right hm_lt)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun i : ι ↦
        {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} ∩
          shiftJumpClock 1 ⁻¹' E (M.step i u) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨hi, _⟩, _⟩ ⟨⟨hj, _⟩, _⟩
      exact hij (hi.symm.trans hj)
    have hstep_prob : ∀ i : ι, markJumpClockMeasure ι
          {ω | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} =
        ENNReal.ofReal ((M.rate u i / M.totalRate u) * (1 - Real.exp (-M.totalRate u * δ))) :=
      fun i ↦ by
        have hlaw0 := hasLaw_eval_markJumpClockMeasure (ι := ι) 0
        have hm_set : MeasurableSet {w : ι → ℝ | M.stepMark u w = i ∧ M.stepHold u w ≤ δ} :=
          (M.measurableSet_stepMark_eq u i).inter
            (measurableSet_Iic.preimage (M.measurable_stepHold u))
        rw [show {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} =
            (fun ω : JumpClockSpace ι ↦ ω 0) ⁻¹'
              {w : ι → ℝ | M.stepMark u w = i ∧ M.stepHold u w ≤ δ} from rfl,
          ← Measure.map_apply (measurable_pi_apply 0) hm_set, hlaw0.map_eq]
        have hpart : {w : ι → ℝ | M.stepMark u w = i} =
            {w | M.stepMark u w = i ∧ M.stepHold u w ≤ δ} ∪
              {w | δ < M.stepHold u w ∧ M.stepMark u w = i} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]
          exact ⟨fun h ↦ (le_or_gt (M.stepHold u w) δ).imp (fun hle ↦ ⟨h, hle⟩)
            (fun hlt ↦ ⟨hlt, h⟩), fun h ↦ h.elim And.left And.right⟩
        have hdisj_w : Disjoint {w : ι → ℝ | M.stepMark u w = i ∧ M.stepHold u w ≤ δ}
            {w | δ < M.stepHold u w ∧ M.stepMark u w = i} := by
          rw [Set.disjoint_left]; rintro w ⟨_, h1⟩ ⟨h2, _⟩; exact not_lt_of_ge h1 h2
        have hm2 : MeasurableSet {w : ι → ℝ | δ < M.stepHold u w ∧ M.stepMark u w = i} :=
          (measurableSet_Ioi.preimage (M.measurable_stepHold u)).inter
            (M.measurableSet_stepMark_eq u i)
        have hsum_m := congrArg (jumpClockStepMeasure ι) hpart
        rw [measure_union hdisj_w hm2, M.jumpClockStepMeasure_stepMark_eq u i,
          M.jumpClockStepMeasure_gt_and_stepMark_eq u i hδ] at hsum_m
        have hsub_m := congrArg (· - ENNReal.ofReal
          ((M.rate u i / M.totalRate u) * Real.exp (-M.totalRate u * δ))) hsum_m.symm
        rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_sub _
          (mul_nonneg (div_nonneg (M.rate_pos u i).le (M.totalRate_pos u).le)
            (Real.exp_pos _).le)] at hsub_m
        simpa [mul_sub] using hsub_m
    have hpre_i : ∀ i : ι, IsPrefixMeasurableSet 1
        {ω : JumpClockSpace ι | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} := fun i ↦
      isPrefixMeasurableSet_iff.mpr
        ⟨{p : Fin 1 → ι → ℝ | M.stepMark u (p 0) = i ∧ M.stepHold u (p 0) ≤ δ},
          ((M.measurableSet_stepMark_eq u i).inter
            (measurableSet_Iic.preimage (M.measurable_stepHold u))).preimage
            (measurable_pi_apply 0), rfl⟩
    have hc_le : ∀ i : ι, ENNReal.ofReal (1 - Real.exp (-Λ_min * δ)) *
          ENNReal.ofReal (M.rate u i / M.totalRate u) ≤
        markJumpClockMeasure ι
          {ω | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} := fun i ↦ by
      rw [hstep_prob i, ← ENNReal.ofReal_mul (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΛ.le) hδ)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1)
        (div_nonneg (M.rate_pos u i).le (M.totalRate_pos u).le)
      nlinarith [hrate_ge u]
    have hpow_eq : (M.embeddedKernel ^ (K + 1)) u B =
        ∑ i : ι, ENNReal.ofReal (M.rate u i / M.totalRate u) *
          (M.embeddedKernel ^ K) (M.step i u) B := by
      rw [Nat.add_comm K 1, Kernel.pow_add_apply_eq_lintegral _ 1 K u
          (DiscreteMeasurableSpace.forall_measurableSet B), pow_one,
        M.embeddedKernel_apply u, lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [hsplit, measure_biUnion_finset hdisj fun i _ ↦
      (hpre_i i).measurableSet.inter
        ((hE_meas (M.step i u)).preimage (measurable_shiftJumpClock 1))]
    calc
      (ENNReal.ofReal (1 - Real.exp (-Λ_min * δ))) ^ (K + 1) * (M.embeddedKernel ^ (K + 1)) u B
          = ∑ i : ι, (ENNReal.ofReal (1 - Real.exp (-Λ_min * δ)) *
              ENNReal.ofReal (M.rate u i / M.totalRate u)) *
              ((ENNReal.ofReal (1 - Real.exp (-Λ_min * δ))) ^ K *
                (M.embeddedKernel ^ K) (M.step i u) B) := by
        rw [hpow_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
      _ ≤ ∑ i : ι, markJumpClockMeasure ι
            {ω | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} *
            markJumpClockMeasure ι (E (M.step i u)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul' (hc_le i) (ih (M.step i u))
      _ = ∑ i : ι, markJumpClockMeasure ι
            ({ω | M.stepMark u (ω 0) = i ∧ M.stepHold u (ω 0) ≤ δ} ∩
              shiftJumpClock 1 ⁻¹' E (M.step i u)) :=
        Finset.sum_congr rfl fun i _ ↦
          (markJumpClockMeasure_inter_preimage_shiftJumpClock (hpre_i i)
            (hE_meas (M.step i u))).symm

/-- **Continuous-time Doeblin minorization from `K`-step embedded minorization.** Under a
uniform positive lower bound `Λ_min ≤ M.totalRate`, `K`-step embedded singleton minorization at
`l₀` implies global Doeblin minorization of `M.transitionKernel t` for every `t > 0`. -/
theorem isDoeblinMinorized_transitionKernel_of_embedded_pow [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] {K : ℕ} (hK : 1 ≤ K) {l₀ : S} {ε : ℝ}
    (hε : 0 ≤ ε) (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (M.embeddedKernel ^ K) x {l₀})
    {Λ_min : ℝ} (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s)
    {t : ℝ} (ht : 0 < t) :
    IsDoeblinMinorized (M.transitionKernel t)
      ((1 - Real.exp (-Λ_min * (t / K))) ^ K * Real.exp (-M.totalRate l₀ * t) * ε)
      (Measure.dirac l₀) := by
  let c₁ : ℝ := 1 - Real.exp (-Λ_min * (t / K))
  let c₂ : ℝ := Real.exp (-M.totalRate l₀ * t)
  have hc₁_nn : 0 ≤ c₁ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΛ.le) (div_nonneg ht.le (Nat.cast_nonneg K))))
  have hc₂_nn : 0 ≤ c₂ := (Real.exp_pos _).le
  refine Kernel.isDoeblinMinorized_of_singleton_ge (M.transitionKernel t) l₀
    (mul_nonneg (mul_nonneg (pow_nonneg hc₁_nn K) hc₂_nn) hε) fun x ↦ ?_
  let F : Set (JumpClockSpace ι) :=
    {ω | M.stateAtStep x ω K = l₀ ∧ ∀ m < K, M.holdAtStep x ω m ≤ t / K}
  let B : Set (JumpClockSpace ι) := {ω' | t < M.stepHold l₀ (ω' 0)}
  let extP : (Fin K → ι → ℝ) → JumpClockSpace ι := fun p n ↦
    if hn : n < K then p ⟨n, hn⟩ else fun _ ↦ 0
  have hext_meas : Measurable extP := Measurable.of_eval fun n ↦ by
    dsimp only [extP]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hF_pre : IsPrefixMeasurableSet K F := by
    refine isPrefixMeasurableSet_iff.mpr
      ⟨{p : Fin K → ι → ℝ | M.stateAtStep x (extP p) K = l₀ ∧
          ∀ m : Fin K, M.holdAtStep x (extP p) m.val ≤ t / K}, ?_, ?_⟩
    · rw [show {p : Fin K → ι → ℝ | M.stateAtStep x (extP p) K = l₀ ∧
            ∀ m : Fin K, M.holdAtStep x (extP p) m.val ≤ t / K} =
          ((fun p : Fin K → ι → ℝ ↦ M.stateAtStep x (extP p) K) ⁻¹' {l₀}) ∩
            ⋂ m : Fin K, (fun p : Fin K → ι → ℝ ↦ M.holdAtStep x (extP p) m.val) ⁻¹'
              Set.Iic (t / K) by ext p; simp]
      refine ((measurableSet_singleton l₀).preimage
          ((M.measurable_stateAtStep x K).comp hext_meas)).inter ?_
      exact MeasurableSet.iInter fun m : Fin K ↦
        measurableSet_Iic.preimage ((M.measurable_holdAtStep x m.val).comp hext_meas)
    · ext ω
      have hst_eq : M.stateAtStep x (extP fun j : Fin K ↦ ω j) K = M.stateAtStep x ω K := by
        obtain ⟨g, hg⟩ := dependsOnPrefix_iff.mp (M.dependsOnPrefix_stateAtStep x K)
        rw [hg, hg]; congr 1; ext j k; simp [extP, j.isLt]
      have hhold_eq : ∀ m : Fin K,
          M.holdAtStep x (extP fun j : Fin K ↦ ω j) m.val = M.holdAtStep x ω m.val := fun m ↦ by
        obtain ⟨g1, hg1⟩ := dependsOnPrefix_iff.mp (M.dependsOnPrefix_jumpTime x (m.val + 1))
        obtain ⟨g0, hg0⟩ := dependsOnPrefix_iff.mp (M.dependsOnPrefix_jumpTime x m.val)
        have hsub1 : ∀ ω',
            M.holdAtStep x ω' m.val = M.jumpTime x ω' (m.val + 1) - M.jumpTime x ω' m.val :=
          fun ω' ↦ by simp [jumpTime_succ]
        rw [hsub1, hsub1, hg1, hg1, hg0, hg0]
        congr 2
        · ext j k; simp [extP, j.isLt.trans_le m.isLt]
        · ext j k; simp [extP, j.isLt.trans m.isLt]
      simp only [F, Set.mem_ofPred_eq, Set.mem_preimage, hst_eq]
      exact and_congr_right fun _ ↦ ⟨fun h ⟨m, hm⟩ ↦ hhold_eq ⟨m, hm⟩ ▸ h m hm,
        fun h m hm ↦ (hhold_eq ⟨m, hm⟩).symm ▸ h ⟨m, hm⟩⟩
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioi.preimage (M.measurable_stepHold l₀)).preimage (measurable_pi_apply 0)
  have hsub : F ∩ shiftJumpClock K ⁻¹' B ⊆ {ω | M.processAt x t ω = l₀} := by
    rintro ω ⟨⟨hst, hhold⟩, hgt⟩
    have hjt_le : M.jumpTime x ω K ≤ t := by
      rw [M.jumpTime_def]
      calc
        ∑ m ∈ Finset.range K, M.holdAtStep x ω m ≤ ∑ _ ∈ Finset.range K, (t / K) :=
          Finset.sum_le_sum fun m hm ↦ hhold m (Finset.mem_range.mp hm)
        _ = t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hjt_gt : t < M.jumpTime x ω (K + 1) := by
      rw [M.jumpTime_succ]
      have hhK : t < M.holdAtStep x ω K := by
        simpa [B, holdAtStep_apply, hst, shiftJumpClock_apply] using hgt
      linarith [M.jumpTime_nonneg x ω K]
    rw [Set.mem_ofPred_eq, M.processAt_eq_of_jumpTime_le_lt x ω hjt_le hjt_gt, hst]
  have hB_prob : markJumpClockMeasure ι B = ENNReal.ofReal c₂ := by
    have hlaw0 := hasLaw_eval_markJumpClockMeasure (ι := ι) 0
    dsimp only [B]
    have hm_set : MeasurableSet {w : ι → ℝ | t < M.stepHold l₀ w} :=
      (measurableSet_Ioi (a := t)).preimage (M.measurable_stepHold l₀)
    rw [show ({ω' : JumpClockSpace ι | t < M.stepHold l₀ (ω' 0)}) =
        (fun ω : JumpClockSpace ι ↦ ω 0) ⁻¹' {w : ι → ℝ | t < M.stepHold l₀ w} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hm_set,
      hlaw0.map_eq, M.jumpClockStepMeasure_stepHold_gt l₀ ht.le]
  calc
    ENNReal.ofReal (c₁ ^ K * c₂ * ε)
        = (ENNReal.ofReal c₁ ^ K * ENNReal.ofReal ε) * ENNReal.ofReal c₂ := by
      rw [← ENNReal.ofReal_pow hc₁_nn K, ← ENNReal.ofReal_mul (pow_nonneg hc₁_nn K),
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc₁_nn K) hε)]; congr 1; ring
    _ ≤ ((ENNReal.ofReal c₁) ^ K * (M.embeddedKernel ^ K) x {l₀}) * ENNReal.ofReal c₂ := by
      gcongr; exact hmin x
    _ ≤ markJumpClockMeasure ι F * markJumpClockMeasure ι B := by
      rw [hB_prob]
      gcongr
      exact M.embeddedKernel_pow_hold_le_prob hΛ hrate_ge x K {l₀}
        (div_nonneg ht.le (Nat.cast_nonneg K))
    _ = markJumpClockMeasure ι (F ∩ shiftJumpClock K ⁻¹' B) :=
      (markJumpClockMeasure_inter_preimage_shiftJumpClock hF_pre hB_meas).symm
    _ ≤ M.transitionKernel t x {l₀} := by
      rw [M.transitionKernel_singleton]; exact measure_mono hsub

/-- Under `K`-step embedded singleton minorization and `Λ_min ≤ M.totalRate`, any
`M.transitionKernel t`-invariant probability measure (`t > 0`) equals
`M.stationaryMeasureOfEmbedded μ` for any embedded invariant probability measure `μ`. -/
theorem eq_stationaryMeasureOfEmbedded_of_invariant [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] {K : ℕ} (hK : 1 ≤ K) {l₀ : S} {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (M.embeddedKernel ^ K) x {l₀})
    {Λ_min : ℝ} (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s)
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤)
    {μ π : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hμ : M.embeddedKernel.Invariant μ) {t : ℝ} (ht : 0 < t)
    (hπ : (M.transitionKernel t).Invariant π) :
    π = M.stationaryMeasureOfEmbedded μ := by
  have hdoeb := M.isDoeblinMinorized_transitionKernel_of_embedded_pow hK hε.le hmin hΛ hrate_ge ht
  have hc₁_pos : 0 < 1 - Real.exp (-Λ_min * (t / K)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΛ) (div_pos ht (Nat.cast_pos.mpr (by omega)))))
  have hε_ct : 0 < (1 - Real.exp (-Λ_min * (t / K))) ^ K * Real.exp (-M.totalRate l₀ * t) * ε :=
    mul_pos (mul_pos (pow_pos hc₁_pos K) (Real.exp_pos _)) hε
  have : IsProbabilityMeasure (M.stationaryMeasureOfEmbedded μ) :=
    M.isProbabilityMeasure_stationaryMeasureOfEmbedded hΛ hrate_ge
  have hinv := M.stationaryMeasureOfEmbedded_invariant hμ hΛ hrate_ge hexp ht.le
  exact hdoeb.eq_of_invariant hε_ct hπ hinv

/-- **Existence and uniqueness of the continuous-time invariant probability measure.** Under
`K`-step embedded singleton minorization, a uniform positive lower bound `Λ_min ≤ M.totalRate`, and
non-explosivity, `M.transitionKernel` admits a unique probability measure invariant for all
`t ≥ 0`. -/
theorem existsUnique_invariant_of_embedded_pow_singleton_ge [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable S] {K : ℕ} (hK : 1 ≤ K) {l₀ : S} {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ x : S, ENNReal.ofReal ε ≤ (M.embeddedKernel ^ K) x {l₀})
    {Λ_min : ℝ} (hΛ : 0 < Λ_min) (hrate_ge : ∀ s : S, Λ_min ≤ M.totalRate s)
    (hexp : ∀ u, ∀ᵐ ω ∂markJumpClockMeasure ι, M.explosionTime u ω = ⊤) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧
      ∀ t : ℝ, 0 ≤ t → (M.transitionKernel t).Invariant π := by
  obtain ⟨μ, ⟨hprob_μ, hinv_μ⟩, _⟩ :=
    Kernel.existsUnique_invariant_of_pow_singleton_ge hK hε hmin
  refine ⟨M.stationaryMeasureOfEmbedded μ,
    ⟨M.isProbabilityMeasure_stationaryMeasureOfEmbedded hΛ hrate_ge,
      fun t ht ↦ M.stationaryMeasureOfEmbedded_invariant hinv_μ hΛ hrate_ge hexp ht⟩,
    fun π ⟨hprob_π, hinv_π⟩ ↦ ?_⟩
  exact @eq_stationaryMeasureOfEmbedded_of_invariant S ι _ _ M _ _ _ _ hK l₀ ε hε hmin Λ_min hΛ
    hrate_ge hexp μ π hprob_μ hprob_π hinv_μ 1 one_pos (hinv_π 1 zero_le_one)

end ProbabilityTheory.MarkJumpProcess


