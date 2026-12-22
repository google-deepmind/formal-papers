/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.MusielakDuality
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Separability, Nemytskii Flux Continuity, `C^1` Modular Calculus, and `(S_+)` Monotonicity

Separability of Bochner Musielak--Orlicz spaces, continuity of the scalar Nemytskii flux operator,
global `C^1` Fréchet differentiability of the Musielak modular integral, and unconditional `(S_+)`
monotonicity of its Fréchet derivative:

1. **Separability**: for `σ`-finite separable `μ`, separable `E`,
   and uniform scaling `(ℓ, m)` (`0 < ℓ ≤ m`), `MusielakOrliczSpace E Φ μ` is separable
   (`MusielakOrliczSpace.separableSpace_of_uniformScalingBounds`,
   `MusielakOrliczSpace.separableSpace_rpow_var`).
2. **Nemytskii flux and `C^1` modular calculus (
 )**: for a generalized $N$-function density `a` with uniform Simonenko
   bounds `(ℓ, m)` (`1 < ℓ ≤ m`) and `Φ = genNFunctionOfDensity a`, `musielakFluxMap` is continuous
   (`continuous_musielakFluxMap`) and `musielakIntegral Φ · μ` is globally `C^1`
   (`hasFDerivAt_musielakIntegral`, `contDiff_one_musielakIntegral`,
   `contDiff_one_musielakIntegral_rpow_var`) with derivative `musielakModularFDeriv`.
3. **Strict monotonicity and `(S_+)`**: `musielakModularFDeriv` is
   strictly monotone (`musielakModularFDeriv_sub_apply_sub_eq_zero_iff`) and satisfies `(S_+)` on
   arbitrary measure spaces (`tendsto_of_limsup_musielakModularFDeriv_sub_le_zero`,
   `tendsto_of_weak_tendsto_of_limsup_musielakModularFDeriv_le_zero`).

##(Harjulehto--Hästö, Springer LNM
2236, 2019; Musielak, Springer LNM 1034, 1983).

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory Set Topology symmDiff
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Separability of Bochner Musielak--Orlicz spaces -/

section Separability

private lemma norm_indicatorConstOfBdd_le_of_mul_toReal_le_one {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B) (hμB : μ B ≠ ∞) (c : E)
    (hbd : ∃ C : ℝ, ∀ x ∈ B, Φ x ‖c‖ ≤ C) {r C_r : ℝ} (hr : 0 < r) (hCr_nn : 0 ≤ C_r)
    (hB_le : ∀ x ∈ B, Φ x (‖c‖ / r) ≤ C_r) (hmul : C_r * (μ B).toReal ≤ 1) :
    ‖MusielakOrliczSpace.indicatorConstOfBdd (Φ := Φ) hB hμB c hbd‖ ≤ r := by
  let g := MusielakOrliczSpace.indicatorConstOfBdd (Φ := Φ) hB hμB c hbd
  rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hr.le ?_
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le,
    eMusielakLuxemburgNorm_le_coe_iff hΦ.out (MusielakOrliczSpace.aestronglyMeasurable g) hr]
  refine (lintegral_mono_ae (g := B.indicator fun _ ↦ ENNReal.ofReal C_r)
    ((MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := Φ) hB hμB c hbd).mono fun x hx ↦
      ?_)).trans ?_
  · rw [hx, NNReal.coe_mk]
    by_cases hxB : x ∈ B
    · simpa [hxB] using ENNReal.ofReal_le_ofReal (hB_le x hxB)
    · simp [hxB, (hΦ.out.isNFunction x).map_zero]
  · rw [lintegral_indicator hB, setLIntegral_const]
    nth_rw 1 [← ENNReal.ofReal_toReal hμB]; rw [← ENNReal.ofReal_mul hCr_nn]
    simpa using ENNReal.ofReal_le_ofReal hmul

/-- **Separability of Bochner Musielak--Orlicz spaces**: if `μ` is `σ`-finite and separable, `E`
is separable, and `Φ` satisfies uniform scaling bounds `(ℓ, m)` (`0 < ℓ ≤ m`), then
`MusielakOrliczSpace E Φ μ` is separable. -/
theorem MusielakOrliczSpace.separableSpace_of_uniformScalingBounds {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)]
    {μ : Measure X} [SigmaFinite μ] [IsSeparable μ] {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) :
    TopologicalSpace.SeparableSpace (MusielakOrliczSpace E Φ μ) := by
  obtain ⟨𝒜, count_𝒜, h𝒜⟩ := exists_countable_measureDense μ
  obtain ⟨u, count_u, dense_u⟩ := TopologicalSpace.exists_countable_dense E
  let S : ℕ → Set X := fun k ↦ spanningSets μ k ∩ {x | Φ x 1 ≤ (k : ℝ) + 1}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (measurableSet_spanningSets μ k).inter
    (measurableSet_le (hΦ.out.measurable_eval 1) measurable_const)
  have hS_fin : ∀ k, μ (S k) ≠ ∞ := fun k ↦
    ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)).ne
  have hS_mono : Monotone S := fun j k hjk x ⟨hxj, hxbd⟩ ↦
    ⟨monotone_spanningSets μ hjk hxj, Set.mem_ofPred.2 <| by
      linarith [Set.mem_ofPred.1 hxbd, show (j : ℝ) ≤ k from Nat.cast_le.2 hjk]⟩
  have hS_union : (⋃ k, S k) = Set.univ := eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 <| by
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    refine ⟨max k₀ ⌈Φ x 1⌉₊, monotone_spanningSets μ (le_max_left _ _) hk₀, Set.mem_ofPred.2 ?_⟩
    linarith [Nat.le_ceil (Φ x 1),
      show (⌈Φ x 1⌉₊ : ℝ) ≤ (max k₀ ⌈Φ x 1⌉₊ : ℕ) from Nat.cast_le.2 (le_max_right _ _)]
  let Ck (k : ℕ) (M : ℝ) : ℝ := ((k : ℝ) + 1) * simonenkoUpper ℓ m M
  have hCk_nn : ∀ k {M : ℝ}, 0 ≤ M → 0 ≤ Ck k M := fun k _ hM ↦
    mul_nonneg (by positivity) (simonenkoUpper_nonneg _ _ hM)
  have hS_le : ∀ k {M : ℝ}, 0 ≤ M → ∀ x ∈ S k, Φ x M ≤ Ck k M := fun k M hM x ⟨_, hx1⟩ ↦ by
    have hsc_x := (hasScalingBounds_iff.1 (hsc x (mem_univ x)) 1 zero_le_one M hM).2
    rw [one_mul, mul_comm] at hsc_x
    exact hsc_x.trans (mul_le_mul_of_nonneg_right (Set.mem_ofPred.1 hx1)
      (simonenkoUpper_nonneg _ _ hM))
  let indS (k : ℕ) {B : Set X} (hB : MeasurableSet B) (hBS : B ⊆ S k) (c : E) :
      MusielakOrliczSpace E Φ μ :=
    MusielakOrliczSpace.indicatorConstOfBdd hB
      (ne_top_of_le_ne_top (hS_fin k) (measure_mono hBS)) c
      ⟨Ck k ‖c‖, fun x hx ↦ hS_le k (norm_nonneg c) x (hBS hx)⟩
  have coe_indS : ∀ (k : ℕ) {B : Set X} (hB : MeasurableSet B) (hBS : B ⊆ S k) (c : E),
      ⇑(indS k hB hBS c) =ᵐ[μ] B.indicator (fun _ ↦ c) := fun k _ hB _ c ↦
    MusielakOrliczSpace.coeFn_indicatorConstOfBdd hB _ c _
  let key (p : Σ _ : ℕ, Σ n : ℕ, (Fin n → u) × (Fin n → 𝒜)) : MusielakOrliczSpace E Φ μ :=
    ∑ i : Fin p.2.1, indS p.1 ((h𝒜.measurable (p.2.2.2 i).val (p.2.2.2 i).property).inter
        (hS_meas p.1))
      inter_subset_right (p.2.2.1 i).val
  have : Countable u := count_u.to_subtype
  have : Countable 𝒜 := count_𝒜.to_subtype
  refine ⟨Set.range key, countable_range key, fun f ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  let A : ℕ → Set X := fun k ↦ S k ∩ {x | ‖f x‖ ≤ (k : ℝ)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hS_meas k).inter
    (measurableSet_le (MusielakOrliczSpace.stronglyMeasurable f).norm.measurable measurable_const)
  have hA_fin : ∀ k, μ (A k) ≠ ∞ := fun k ↦
    ne_top_of_le_ne_top (hS_fin k) (measure_mono inter_subset_left)
  have hfk_mem : ∀ k, MemGenMusielakOrlicz Φ ((A k).indicator ⇑f) μ := fun k ↦
    ⟨(MusielakOrliczSpace.aestronglyMeasurable f).indicator (hA_meas k),
      (eMusielakLuxemburgNorm_mono_ae hΦ.out (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ A k <;> simp [hx])).trans_lt
        (MusielakOrliczSpace.eMusielakLuxemburgNorm_lt_top f)⟩
  let fk : ℕ → MusielakOrliczSpace E Φ μ :=
    fun k ↦ (hfk_mem k).toMusielakOrliczSpace ((A k).indicator ⇑f)
  have hfk_tend : Tendsto fk atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero,
      MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero hℓ hℓm hsc]
    have hdom : Tendsto (fun k ↦ ∫ x, Φ x ‖(A k).indicator (⇑f) x - f x‖ ∂μ) atTop
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ Φ x ‖f x‖)
        (fun k ↦ hΦ.out.aestronglyMeasurable_comp
          (((MusielakOrliczSpace.aestronglyMeasurable f).indicator (hA_meas k)).sub
            (MusielakOrliczSpace.aestronglyMeasurable f)).norm)
        (integrable_of_memGenMusielakOrlicz hΦ.out hsc (MusielakOrliczSpace.memGenMusielakOrlicz f))
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg ((hΦ.out.isNFunction x).nonneg _)]
          by_cases hx : x ∈ A k <;>
            simp [hx, (hΦ.out.isNFunction x).map_zero, (hΦ.out.isNFunction x).nonneg])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 (hS_union.symm ▸ mem_univ x)
          obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖f x‖
          refine tendsto_atTop_of_eventually_const (i₀ := max k₁ k₂) fun k hk ↦ ?_
          have hxA : x ∈ A k := ⟨hS_mono (le_of_max_le_left hk) hk₁,
            hk₂.trans (Nat.cast_le.2 (le_of_max_le_right hk))⟩
          simp [hxA, (hΦ.out.isNFunction x).map_zero])
    rw [integral_zero] at hdom
    refine hdom.congr' (Eventually.of_forall fun k ↦ integral_congr_ae ?_)
    filter_upwards [MusielakOrliczSpace.coeFn_sub (fk k) f,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hfk_mem k)] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  obtain ⟨k, hk_dist⟩ :=
    (hfk_tend.eventually (Metric.ball_mem_nhds f (show 0 < ε / 3 by positivity))).exists
  let w : X → E := (A k).indicator ⇑f
  have hw_sm : StronglyMeasurable w :=
    (MusielakOrliczSpace.stronglyMeasurable f).indicator (hA_meas k)
  let s : ℕ → SimpleFunc X E := fun n ↦ (hw_sm.approxBounded (k : ℝ) n).restrict (A k)
  have hs_mem : ∀ n, MemGenMusielakOrlicz Φ (s n) μ := fun n ↦
    MemGenMusielakOrlicz.of_bdd_support hΦ.out (s n).aestronglyMeasurable (hA_meas k) (hA_fin k)
      (M := (k : ℝ)) (C := Ck k (k : ℝ))
      (fun x hxA ↦ by
        dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_mem hxA]
        exact hw_sm.norm_approxBounded_le (Nat.cast_nonneg k) n x)
      (fun x hxA ↦ by
        dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA])
      (fun x hxA ↦ hS_le k (Nat.cast_nonneg k) x hxA.1)
  let Sn : ℕ → MusielakOrliczSpace E Φ μ := fun n ↦ (hs_mem n).toMusielakOrliczSpace (s n)
  have hSn_tend : Tendsto Sn atTop (𝓝 (fk k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero,
      MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero hℓ hℓm hsc]
    have hdom : Tendsto (fun n ↦ ∫ x, Φ x ‖s n x - w x‖ ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence
        (fun x ↦ (A k).indicator (fun _ ↦ Ck k (2 * (k : ℝ))) x)
        (fun n ↦ hΦ.out.aestronglyMeasurable_comp
          ((s n).aestronglyMeasurable.sub hw_sm.aestronglyMeasurable).norm)
        ((integrable_indicator_iff (hA_meas k)).2 (integrableOn_const (hs := hA_fin k)))
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg ((hΦ.out.isNFunction x).nonneg _)]
          dsimp only [s, w]; rw [SimpleFunc.restrict_apply _ (hA_meas k)]
          by_cases hxA : x ∈ A k
          · rw [indicator_of_mem hxA, indicator_of_mem hxA, indicator_of_mem hxA]
            have h2k_nn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
            have h2k : ‖hw_sm.approxBounded (k : ℝ) n x - f x‖ ≤ 2 * (k : ℝ) :=
              (norm_sub_le _ _).trans (by
                linarith [hw_sm.norm_approxBounded_le (Nat.cast_nonneg k) n x,
                  Set.mem_ofPred.1 hxA.2])
            exact ((hΦ.out.isNFunction x).strictMonoOn_Ici.monotoneOn
              (norm_nonneg _) h2k_nn h2k).trans (hS_le k h2k_nn x hxA.1)
          · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, indicator_of_notMem hxA,
              sub_self, norm_zero, (hΦ.out.isNFunction x).map_zero])
        (Eventually.of_forall fun x ↦ by
          dsimp only [s]; simp_rw [SimpleFunc.restrict_apply _ (hA_meas k)]
          by_cases hxA : x ∈ A k
          · simp_rw [indicator_of_mem hxA]
            have hw_le : ‖w x‖ ≤ (k : ℝ) := by
              dsimp only [w]; rw [indicator_of_mem hxA]; exact Set.mem_ofPred.1 hxA.2
            have ht := tendsto_zero_iff_norm_tendsto_zero.1 <| by
              simpa only [sub_self] using
                (hw_sm.tendsto_approxBounded_of_norm_le hw_le).sub_const (w x)
            simpa [Function.comp_def, (hΦ.out.isNFunction x).map_zero] using
              ((hΦ.out.isNFunction x).continuous.tendsto 0).comp ht
          · have hw0 : w x = 0 := indicator_of_notMem hxA _
            simp [hxA, hw0, (hΦ.out.isNFunction x).map_zero])
    rw [integral_zero] at hdom
    refine hdom.congr' (Eventually.of_forall fun n ↦ integral_congr_ae ?_)
    filter_upwards [MusielakOrliczSpace.coeFn_sub (Sn n) (fk k),
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hs_mem n),
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hfk_mem k)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  obtain ⟨n, hn_dist⟩ :=
    (hSn_tend.eventually (Metric.ball_mem_nhds (fk k) (show 0 < ε / 3 by positivity))).exists
  let F : Finset E := (s n).range
  let B : E → Set X := fun y ↦ (s n) ⁻¹' {y} ∩ A k
  have hB_meas : ∀ y, MeasurableSet (B y) := fun y ↦
    ((s n).measurableSet_fiber y).inter (hA_meas k)
  have hB_sub : ∀ y, B y ⊆ S k := fun _ ↦ inter_subset_right.trans inter_subset_left
  have hB_fin : ∀ y, μ (B y) ≠ ∞ := fun y ↦
    ne_top_of_le_ne_top (hS_fin k) (measure_mono (hB_sub y))
  have hSn_sum : Sn n = ∑ y ∈ F, indS k (hB_meas y) (hB_sub y) y := by
    apply MusielakOrliczSpace.ext
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hs_mem n),
      MusielakOrliczSpace.coeFn_finsetSum F (fun y ↦ indS k (hB_meas y) (hB_sub y) y),
      ae_all_iff.2 fun y : F ↦ coe_indS k (hB_meas y.val) (hB_sub y.val) y.val]
      with x hxS hxsum hxy
    have hxy' : ∀ y ∈ F, (indS k (hB_meas y) (hB_sub y) y) x =
        (B y).indicator (fun _ ↦ y) x := fun y hy ↦ hxy ⟨y, hy⟩
    rw [hxS, hxsum, Finset.sum_apply, Finset.sum_congr rfl hxy']
    by_cases hxA : x ∈ A k
    · rw [Finset.sum_eq_single (s n x)]
      · simp [B, hxA]
      · intro y _ hy; simp [B, Set.indicator, hxA, hy.symm]
      · intro hnot; exact (hnot ((s n).mem_range_self x)).elim
    · have hs0 : s n x = 0 := by
        dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA]
      rw [hs0, Finset.sum_eq_zero]; intro y _; simp [B, Set.indicator, hxA]
  let r : ℝ := ε / (6 * ((F.card : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hex_dt : ∀ y : E, ∃ (d : u) (t : 𝒜),
      ‖indS k (hB_meas y) (hB_sub y) y -
        indS k ((h𝒜.measurable t.val t.property).inter (hS_meas k)) inter_subset_right d.val‖ ≤
            2 * r := by
    intro y
    let M_y : ℝ := ((k : ℝ) + 1) * (μ (B y)).toReal + 1
    have hMy_pos : 0 < M_y := by positivity
    let η : ℝ := min r (r * (M_y⁻¹) ^ (1 / ℓ))
    have hη_pos : 0 < η :=
      lt_min hr_pos (mul_pos hr_pos (Real.rpow_pos_of_pos (inv_pos.2 hMy_pos) _))
    obtain ⟨d_val, hd_mem, hyd⟩ := Metric.mem_closure_iff.1 (dense_u y) η hη_pos
    rw [dist_eq_norm] at hyd
    have h1 : ‖indS k (hB_meas y) (hB_sub y) y - indS k (hB_meas y) (hB_sub y) d_val‖ ≤ r := by
      have hle1 : ‖indS k (hB_meas y) (hB_sub y) y - indS k (hB_meas y) (hB_sub y) d_val‖ ≤
          ‖indS k (hB_meas y) (hB_sub y) (y - d_val)‖ :=
        MusielakOrliczSpace.norm_le_norm_of_ae_le <| by
          filter_upwards [MusielakOrliczSpace.coeFn_sub
              (indS k (hB_meas y) (hB_sub y) y) (indS k (hB_meas y) (hB_sub y) d_val),
            coe_indS k (hB_meas y) (hB_sub y) y, coe_indS k (hB_meas y) (hB_sub y) d_val,
            coe_indS k (hB_meas y) (hB_sub y) (y - d_val)] with x hsub hy_ae hd_ae hyd_ae
          rw [hsub, Pi.sub_apply, hy_ae, hd_ae, hyd_ae]
          by_cases hxB : x ∈ B y <;> simp [hxB]
      have hdiv_le1 : ‖y - d_val‖ / r ≤ 1 :=
        (div_le_one hr_pos).2 (hyd.le.trans (min_le_left _ _))
      have hdiv_nn : 0 ≤ ‖y - d_val‖ / r := div_nonneg (norm_nonneg _) hr_pos.le
      refine hle1.trans (norm_indicatorConstOfBdd_le_of_mul_toReal_le_one (hB_meas y)
        (hB_fin y) (y - d_val) _ hr_pos (hCk_nn k hdiv_nn)
        (fun x hx ↦ hS_le k hdiv_nn x (hB_sub y hx)) ?_)
      dsimp only [Ck]; rw [simonenkoUpper_of_le_one hℓ hℓm hdiv_nn hdiv_le1]
      have hdiv_lt : ‖y - d_val‖ / r ≤ (M_y⁻¹) ^ (1 / ℓ) :=
        (div_le_iff₀ hr_pos).2 ((hyd.le.trans (min_le_right _ _)).trans_eq (mul_comm _ _))
      have hrpow_le : (‖y - d_val‖ / r) ^ ℓ ≤ M_y⁻¹ := by
        have h := Real.rpow_le_rpow hdiv_nn hdiv_lt hℓ.le
        rwa [← Real.rpow_mul (inv_nonneg.2 hMy_pos.le), one_div_mul_cancel hℓ.ne',
          Real.rpow_one] at h
      rw [mul_right_comm]
      exact ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M_y]; linarith)
          (inv_nonneg.2 hMy_pos.le))).trans_eq (mul_inv_cancel₀ hMy_pos.ne')
    let δ : ℝ := (Ck k (‖d_val‖ / r) + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.2 (lt_add_of_le_of_pos (hCk_nn k (by positivity)) zero_lt_one)
    obtain ⟨t_val, ht_mem, hμ_symm⟩ := h𝒜.approx (B y) (hB_meas y) (hB_fin y) δ hδ_pos
    let tS : Set X := t_val ∩ S k
    have htS_meas : MeasurableSet tS := (h𝒜.measurable t_val ht_mem).inter (hS_meas k)
    let Δ : Set X := B y ∆ tS
    have hΔ_meas : MeasurableSet Δ := (hB_meas y).symmDiff htS_meas
    have hΔ_subS : Δ ⊆ S k :=
      symmDiff_subset_union.trans (union_subset (hB_sub y) inter_subset_right)
    have hΔ_fin : μ Δ ≠ ∞ := ne_top_of_le_ne_top (hS_fin k) (measure_mono hΔ_subS)
    have hΔ_sub_bt : Δ ⊆ B y ∆ t_val := fun x hx ↦ by
      have hxS : x ∈ S k := hΔ_subS hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, fun ht ↦ h2 ⟨ht, hxS⟩⟩
      · exact Or.inr ⟨h1.1, h2⟩
    have h2 : ‖indS k (hB_meas y) (hB_sub y) d_val - indS k htS_meas inter_subset_right d_val‖ ≤
        r := by
      have hle_ind : ‖indS k (hB_meas y) (hB_sub y) d_val -
          indS k htS_meas inter_subset_right d_val‖ ≤ ‖indS k hΔ_meas hΔ_subS d_val‖ :=
        MusielakOrliczSpace.norm_le_norm_of_ae_le <| by
          filter_upwards [MusielakOrliczSpace.coeFn_sub (indS k (hB_meas y) (hB_sub y) d_val)
              (indS k htS_meas inter_subset_right d_val),
            coe_indS k (hB_meas y) (hB_sub y) d_val, coe_indS k htS_meas inter_subset_right d_val,
            coe_indS k hΔ_meas hΔ_subS d_val] with x hsub hB_ae htS_ae hΔ_ae
          rw [hsub, Pi.sub_apply, hB_ae, htS_ae, hΔ_ae]
          by_cases hxB : x ∈ B y <;> by_cases hxtS : x ∈ tS <;>
            simp [Δ, Set.mem_symmDiff, hxB, hxtS]
      have hdiv_nn : 0 ≤ ‖d_val‖ / r := div_nonneg (norm_nonneg _) hr_pos.le
      refine hle_ind.trans (norm_indicatorConstOfBdd_le_of_mul_toReal_le_one hΔ_meas hΔ_fin d_val _
        hr_pos (hCk_nn k hdiv_nn) (fun x hx ↦ hS_le k hdiv_nn x (hΔ_subS hx)) ?_)
      have hμ_le : (μ Δ).toReal ≤ δ :=
        ENNReal.toReal_le_of_le_ofReal hδ_pos.le ((measure_mono hΔ_sub_bt).trans hμ_symm.le)
      have hden_pos : 0 < Ck k (‖d_val‖ / r) + 1 :=
        lt_add_of_le_of_pos (hCk_nn k hdiv_nn) zero_lt_one
      exact (mul_le_mul_of_nonneg_left hμ_le (hCk_nn k hdiv_nn)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le).trans_eq
          (mul_inv_cancel₀ hden_pos.ne'))
    refine ⟨⟨d_val, hd_mem⟩, ⟨t_val, ht_mem⟩, ?_⟩
    rw [← sub_add_sub_cancel _ (indS k (hB_meas y) (hB_sub y) d_val)]
    exact (norm_add_le _ _).trans (by linarith)
  let e : Fin F.card ≃ F := F.equivFin.symm
  choose d_fn t_fn hdt_le using fun i : Fin F.card ↦ hex_dt (e i).val
  let approx_elem := key ⟨k, F.card, d_fn, t_fn⟩
  have hSn_reindex :
      Sn n = ∑ i : Fin F.card, indS k (hB_meas (e i).val) (hB_sub (e i).val) (e i).val := by
    rw [hSn_sum, ← Finset.sum_coe_sort F (fun y ↦ indS k (hB_meas y) (hB_sub y) y)]
    exact (Fintype.sum_equiv e (fun i ↦ indS k (hB_meas (e i).val) (hB_sub (e i).val) (e i).val)
      (fun y ↦ indS k (hB_meas y.val) (hB_sub y.val) y.val) (fun _ ↦ rfl)).symm
  have hSn_approx : ‖Sn n - approx_elem‖ < ε / 3 := by
    dsimp only [approx_elem, key]
    rw [hSn_reindex, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ i : Fin F.card, (indS k (hB_meas (e i).val) (hB_sub (e i).val) (e i).val -
        indS k ((h𝒜.measurable (t_fn i).val (t_fn i).property).inter (hS_meas k))
          inter_subset_right (d_fn i).val)‖ ≤ (F.card : ℝ) * (2 * r) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdt_le i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard_lt : ∀ N : ℝ, 0 ≤ N → N * (2 * (ε / (6 * (N + 1)))) < ε / 3 := fun N hN ↦ by
      have hden : 0 < 6 * (N + 1) := by positivity
      calc N * (2 * (ε / (6 * (N + 1)))) = (2 * N) / (6 * (N + 1)) * ε := by ring
        _ < (1 / 3 : ℝ) * ε := mul_lt_mul_of_pos_right
            ((div_lt_div_iff₀ hden (by norm_num)).2 (by linarith)) hε
        _ = ε / 3 := by ring
    exact hsum_le.trans_lt (hcard_lt (F.card : ℝ) (Nat.cast_nonneg _))
  refine ⟨approx_elem, ⟨⟨k, F.card, d_fn, t_fn⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hk_dist hn_dist
  rw [dist_eq_norm,
    show f - approx_elem = (f - fk k) + (fk k - Sn n) + (Sn n - approx_elem) by abel]
  have htri := (norm_add_le (f - fk k + (fk k - Sn n)) (Sn n - approx_elem)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith

end Separability

/-! ### 2. Scalar Nemytskii flux operator and `C^1` modular calculus -/

section FluxHelpers

private lemma mul_sub_le_sub_of_convexOn_hasDerivAt {f : ℝ → ℝ} (hfc : ConvexOn ℝ Set.univ f)
    {s t f' : ℝ} (hf' : HasDerivAt f f' s) : f' * (t - s) ≤ f t - f s := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h := hfc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hst hf'
    rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hst)] at h
  · simp
  · have h := hfc.slope_le_of_hasDerivAt (mem_univ t) (mem_univ s) hts hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hts)] at h; linarith

private lemma exists_subseq_ae_tendsto_zero_of_tendsto_integral_zero {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ}
    (hF_int : ∀ n, Integrable (F n) μ) (hF_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x)
    (hlim : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ F (φ k) x) atTop (𝓝 0) := by
  have heLp : Tendsto (fun n ↦ eLpNorm (F n - 0) 1 μ) atTop (𝓝 0) := by
    have hcongr : ∀ n, eLpNorm (F n - 0) 1 μ = ENNReal.ofReal (∫ x, F n x ∂μ) := fun n ↦ by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hF_int n).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (hF_int n) (hF_nn n)]
      exact lintegral_congr_ae ((hF_nn n).mono fun _ hx ↦ Real.eNorm_eq_ofReal hx)
    simp_rw [hcongr]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp).exists_seq_tendsto_ae

private lemma nFunction_sub_le_simonenkoUpper_two_mul_add {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {ℓ m : ℝ} (hsc : HasScalingBounds Φ ℓ m) (s t : ℝ) :
    Φ (s - t) ≤ simonenkoUpper ℓ m 2 * (Φ s + Φ t) := by
  have havg_nn : 0 ≤ (1 / 2 : ℝ) * |s| + (1 / 2 : ℝ) * |t| := by positivity
  have hsc2 := (hasScalingBounds_iff.1 hsc ((1 / 2 : ℝ) * |s| + (1 / 2 : ℝ) * |t|) havg_nn
    2 zero_le_two).2
  have hmono : Φ (s - t) ≤ Φ (((1 / 2 : ℝ) * |s| + (1 / 2 : ℝ) * |t|) * 2) := by
    rw [← hΦ.abs (s - t)]
    exact hΦ.strictMonoOn_Ici.monotoneOn (abs_nonneg _) (mul_nonneg havg_nn zero_le_two)
      ((abs_sub s t).trans_eq (by ring))
  have hc := hΦ.convexOn.2 (mem_univ |s|) (mem_univ |t|) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hΦ.abs] at hc
  exact (hmono.trans hsc2).trans (mul_le_mul_of_nonneg_left
    (by linarith [hΦ.nonneg s, hΦ.nonneg t]) (simonenkoUpper_nonneg ℓ m zero_le_two))

private lemma flux_sub_mul_sub_nonneg {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) (s t : ℝ) :
    0 ≤ (genFlux a x s - genFlux a x t) * (s - t) := by
  rcases lt_trichotomy s t with h | rfl | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (ha.strictMono_flux x h).le) (sub_nonpos.2 h.le)
  · simp
  · exact mul_nonneg (sub_nonneg.2 (ha.strictMono_flux x h).le) (sub_nonneg.2 h.le)

private lemma tendsto_of_strictMono_mul_sub_tendsto_zero {g : ℝ → ℝ} (hg : StrictMono g)
    {s : ℕ → ℝ} {s₀ : ℝ} (hlim : Tendsto (fun j ↦ (g (s j) - g s₀) * (s j - s₀)) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 s₀) := by
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  let c₁ : ℝ := (g (s₀ + δ) - g s₀) * δ
  let c₂ : ℝ := (g s₀ - g (s₀ - δ)) * δ
  have hc₁ : 0 < c₁ := mul_pos (sub_pos.2 (hg (lt_add_of_pos_right s₀ hδ))) hδ
  have hc₂ : 0 < c₂ := mul_pos (sub_pos.2 (hg (sub_lt_self s₀ hδ))) hδ
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_min hc₁ hc₂))] with j hj
  rw [Real.dist_eq]; by_contra hge; push Not at hge
  rcases le_abs.1 hge with hhi | hlo
  · have hg_le : g (s₀ + δ) - g s₀ ≤ g (s j) - g s₀ :=
      sub_le_sub_right (hg.monotone (by linarith)) _
    have hprod : c₁ ≤ (g (s j) - g s₀) * (s j - s₀) :=
      mul_le_mul hg_le hhi hδ.le (sub_nonneg.2 (hg.monotone (by linarith)))
    linarith [min_le_left c₁ c₂]
  · have hg_le : g s₀ - g (s₀ - δ) ≤ g s₀ - g (s j) :=
      sub_le_sub_left (hg.monotone (by linarith)) _
    have hprod : c₂ ≤ (g (s j) - g s₀) * (s j - s₀) :=
      (mul_le_mul hg_le (by linarith : δ ≤ s₀ - s j) hδ.le
        (sub_nonneg.2 (hg.monotone (by linarith)))).trans_eq (by ring)
    linarith [min_le_right c₁ c₂]

end FluxHelpers

section FluxAndSPlus
variable {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ} (ha : IsGenNFunctionDensity a)
  {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
  (hsim : HasUniformSimonenkoBoundsOn Set.univ a (genNFunctionOfDensity a) ℓ m)
  {μ : Measure X} [Fact (IsGenNFunction (genNFunctionOfDensity a))]

/-- The scalar **Nemytskii flux operator** mapping `u ∈ L^Φ(μ)` (`Φ = genNFunctionOfDensity a`)
to `x ↦ genFlux a x (u x)` in the conjugate space `L^{\tilde{Φ}}(μ)`. -/
def musielakFluxMap (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    MusielakOrliczSpace ℝ (genComplement (genNFunctionOfDensity a)) μ :=
  (show MemGenMusielakOrlicz (genComplement (genNFunctionOfDensity a))
      (fun x ↦ genFlux a x (u x)) μ by
    have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
    have hf_meas := ha.aestronglyMeasurable_flux_comp (MusielakOrliczSpace.aestronglyMeasurable u)
    have hu_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz u)
    refine MemGenMusielakOrlicz.of_integrable ha.isGenNFunction.genComplement hf_meas
      ((hu_int.const_mul (m - 1)).mono'
        (ha.isGenNFunction.genComplement.aestronglyMeasurable_comp hf_meas.norm)
        (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg ((ha.isGenNFunction.genComplement.isNFunction x).nonneg _),
      Real.norm_eq_abs, (ha.isGenNFunction.genComplement.isNFunction x).abs,
      Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs]
    exact hsim.genComplement_flux_le ha (mem_univ x) (u x)).toMusielakOrliczSpace
      (fun x ↦ genFlux a x (u x))

/-- Almost-everywhere representative formula for `musielakFluxMap`. -/
theorem coeFn_musielakFluxMap (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    ⇑(musielakFluxMap ha hℓ hℓm hsim u) =ᵐ[μ] fun x ↦ genFlux a x (u x) :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (f := fun x ↦ genFlux a x (u x)) _

@[simp, grind =] theorem musielakFluxMap_zero :
    musielakFluxMap ha hℓ hℓm hsim (0 : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) = 0 := by
  refine MusielakOrliczSpace.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [coeFn_musielakFluxMap ha hℓ hℓm hsim 0,
    MusielakOrliczSpace.coeFn_zero (E := ℝ) (Φ := genNFunctionOfDensity a) (μ := μ)] with x hx hx0
  rw [hx, hx0, Pi.zero_apply, genFlux_zero]

@[simp, grind =] theorem musielakFluxMap_neg
    (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    musielakFluxMap ha hℓ hℓm hsim (-u) = -musielakFluxMap ha hℓ hℓm hsim u := by
  apply MusielakOrliczSpace.ext
  filter_upwards [coeFn_musielakFluxMap ha hℓ hℓm hsim (-u), MusielakOrliczSpace.coeFn_neg u,
    MusielakOrliczSpace.coeFn_neg (musielakFluxMap ha hℓ hℓm hsim u),
    coeFn_musielakFluxMap ha hℓ hℓm hsim u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, genFlux_neg, h3, Pi.neg_apply, h4]

/-- Conjugate modular bound `J_{\tilde{Φ}}(musielakFluxMap u) ≤ (m - 1) * J_Φ(u)`. -/
theorem musielakIntegral_musielakFluxMap_le
    (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    musielakIntegral (genComplement (genNFunctionOfDensity a))
      (musielakFluxMap ha hℓ hℓm hsim u) μ ≤
      (m - 1) * musielakIntegral (genNFunctionOfDensity a) u μ := by
  have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
  have hu_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz u)
  have hf_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction.genComplement
    (hsc.genComplement ha.isGenNFunction hℓ hℓm)
    (MusielakOrliczSpace.memGenMusielakOrlicz (musielakFluxMap ha hℓ hℓm hsim u))
  rw [musielakIntegral_def, musielakIntegral_def, ← integral_const_mul]
  refine integral_mono_ae hf_int (hu_int.const_mul (m - 1)) ?_
  filter_upwards [coeFn_musielakFluxMap ha hℓ hℓm hsim u] with x hx
  rw [hx, Real.norm_eq_abs, (ha.isGenNFunction.genComplement.isNFunction x).abs,
    Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs]
  exact hsim.genComplement_flux_le ha (mem_univ x) (u x)

/-- **Norm-to-norm continuity of the scalar Nemytskii flux operator**
`musielakFluxMap : L^Φ(μ) → L^{\tilde{Φ}}(μ)` on any measure space `(X, μ)`. -/
theorem continuous_musielakFluxMap : Continuous (musielakFluxMap ha hℓ hℓm hsim (μ := μ)) := by
  have hm1 : 1 < m := lt_of_lt_of_le hℓ hℓm
  have hℓ_c : 0 < m / (m - 1) := div_pos (by linarith) (by linarith)
  have hm_c : m / (m - 1) ≤ ℓ / (ℓ - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
  have hsc_c := hsc.genComplement ha.isGenNFunction hℓ hℓm
  refine SeqContinuous.continuous fun u u₀ hu ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hu_ns : Tendsto (fun k ↦ u (ns k)) atTop (𝓝 u₀) := hu.comp hns
  have hmod_zero :
      Tendsto (fun k ↦ ∫ x, genNFunctionOfDensity a x ‖u (ns k) x - u₀ x‖ ∂μ) atTop (𝓝 0) :=
    ((MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      (zero_lt_one.trans hℓ) hℓm hsc (fun k ↦ u (ns k) - u₀)).1
      (tendsto_iff_norm_sub_tendsto_zero.1 hu_ns)).congr'
      (Eventually.of_forall fun k ↦ integral_congr_ae <|
        (MusielakOrliczSpace.coeFn_sub (u (ns k)) u₀).mono fun _ hx ↦ by rw [hx, Pi.sub_apply])
  have hsub_int :
      ∀ k, Integrable (fun x ↦ genNFunctionOfDensity a x ‖u (ns k) x - u₀ x‖) μ := fun k ↦
    (integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz (u (ns k) - u₀))).congr
      ((MusielakOrliczSpace.coeFn_sub (u (ns k)) u₀).mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply])
  obtain ⟨ms, hms_mono, hms_ae⟩ := exists_subseq_ae_tendsto_zero_of_tendsto_integral_zero hsub_int
    (fun _ ↦ Eventually.of_forall fun x ↦ (ha.isGenNFunction.isNFunction x).nonneg _) hmod_zero
  refine ⟨ms, ?_⟩
  let v (j : ℕ) := u (ns (ms j))
  have hv_tend : Tendsto v atTop (𝓝 u₀) := hu_ns.comp hms_mono.tendsto_atTop
  have hv_ae : ∀ᵐ x ∂μ, Tendsto (fun j ↦ v j x) atTop (𝓝 (u₀ x)) :=
    hms_ae.mono fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.2 <| by
      simpa only [Function.comp_def, (ha.isGenNFunction.isNFunction x).nFunctionInv_apply,
        abs_norm, nFunctionInv_zero] using
        ((ha.isGenNFunction.isNFunction x).continuous_nFunctionInv.tendsto 0).comp hx
  let K : ℝ := simonenkoUpper (m / (m - 1)) (ℓ / (ℓ - 1)) 2 * (m - 1)
  let f j x :=
    genComplement (genNFunctionOfDensity a) x ‖genFlux a x (v j x) - genFlux a x (u₀ x)‖
  let g j x := K * (genNFunctionOfDensity a x ‖v j x‖ + genNFunctionOfDensity a x ‖u₀ x‖)
  let g₀ x := K * (genNFunctionOfDensity a x ‖u₀ x‖ + genNFunctionOfDensity a x ‖u₀ x‖)
  have hu0_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz u₀)
  have hv_int (j : ℕ) := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz (v j))
  have hpratt := (pratt_tendsto_integral (f := f) (g := g) (f₀ := fun _ ↦ 0) (g₀ := g₀)
    (fun j ↦ ha.isGenNFunction.genComplement.aestronglyMeasurable_comp
      ((ha.aestronglyMeasurable_flux_comp (MusielakOrliczSpace.aestronglyMeasurable (v j))).sub
        (ha.aestronglyMeasurable_flux_comp (MusielakOrliczSpace.aestronglyMeasurable u₀))).norm)
    (fun _ ↦ Eventually.of_forall fun x ↦
      (ha.isGenNFunction.genComplement.isNFunction x).nonneg _)
    (fun j ↦ Eventually.of_forall fun x ↦ by
      dsimp only [f, g, K]
      rw [Real.norm_eq_abs, (ha.isGenNFunction.genComplement.isNFunction x).abs,
        Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs,
        Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs]
      exact (nFunction_sub_le_simonenkoUpper_two_mul_add
        (ha.isGenNFunction.genComplement.isNFunction x) (hsc_c x (mem_univ x))
        (genFlux a x (v j x)) (genFlux a x (u₀ x))).trans
        ((mul_le_mul_of_nonneg_left (add_le_add
          (hsim.genComplement_flux_le ha (mem_univ x) (v j x))
          (hsim.genComplement_flux_le ha (mem_univ x) (u₀ x)))
          (simonenkoUpper_nonneg _ _ zero_le_two)).trans_eq (by ring)))
    (fun j ↦ ((hv_int j).add hu0_int).const_mul K) ((hu0_int.add hu0_int).const_mul K)
    (hv_ae.mono fun x hx ↦ by
      have hf_lim : Tendsto (fun j ↦ ‖genFlux a x (v j x) - genFlux a x (u₀ x)‖) atTop (𝓝 0) := by
        simpa [sub_self] using (((ha.continuous_flux x).tendsto (u₀ x)).comp hx).sub_const
          (genFlux a x (u₀ x)) |>.norm
      have hc0 := ((ha.isGenNFunction.genComplement.isNFunction x).continuous.tendsto 0).comp hf_lim
      rwa [(ha.isGenNFunction.genComplement.isNFunction x).map_zero] at hc0)
    (hv_ae.mono fun x hx ↦ tendsto_const_nhds.mul
      ((((ha.isGenNFunction.isNFunction x).continuous.tendsto ‖u₀ x‖).comp hx.norm).add
        tendsto_const_nhds))
    (by
      have hmod_v := tendsto_musielakIntegral_of_tendsto (zero_lt_one.trans hℓ) hℓm hsc hv_tend
      have heq_j : ∀ j, ∫ x, g j x ∂μ = K * (musielakIntegral (genNFunctionOfDensity a) (v j) μ +
          musielakIntegral (genNFunctionOfDensity a) u₀ μ) := fun j ↦ by
        dsimp only [g]; rw [integral_const_mul, integral_add (hv_int j) hu0_int]; rfl
      rw [show ∫ x, g₀ x ∂μ = K * (musielakIntegral (genNFunctionOfDensity a) u₀ μ +
        musielakIntegral (genNFunctionOfDensity a) u₀ μ) by
        dsimp only [g₀]; rw [integral_const_mul, integral_add hu0_int hu0_int]; rfl]
      simp_rw [heq_j]; exact tendsto_const_nhds.mul (hmod_v.add tendsto_const_nhds))).2
  rw [integral_zero] at hpratt
  rw [tendsto_iff_norm_sub_tendsto_zero,
    MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero hℓ_c hm_c hsc_c]
  refine hpratt.congr' (Eventually.of_forall fun j ↦ integral_congr_ae ?_)
  filter_upwards [MusielakOrliczSpace.coeFn_sub (musielakFluxMap ha hℓ hℓm hsim (v j))
      (musielakFluxMap ha hℓ hℓm hsim u₀), coeFn_musielakFluxMap ha hℓ hℓm hsim (v j),
    coeFn_musielakFluxMap ha hℓ hℓm hsim u₀] with x hsub h1 h2
  dsimp only [f, Function.comp_def, v] at hsub h1 ⊢; rw [hsub, Pi.sub_apply, h1, h2]

/-- The continuous linear functional `v ↦ ∫ x, genFlux a x (u x) * v x ∂μ` representing the
Fréchet derivative of `musielakIntegral Φ · μ` at `u`. -/
def musielakModularFDeriv (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ →L[ℝ] ℝ :=
  (MusielakOrliczSpace.dualityPairing (X := X) (E := ℝ)
    (Φ := genNFunctionOfDensity a) (μ := μ)).flip (musielakFluxMap ha hℓ hℓm hsim u)

@[simp, grind =] theorem musielakModularFDeriv_apply
    (u v : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    musielakModularFDeriv ha hℓ hℓm hsim u v = ∫ x, genFlux a x (u x) * v x ∂μ := by
  change ∫ x, ⟪v x, musielakFluxMap ha hℓ hℓm hsim u x⟫ ∂μ = _
  exact integral_congr_ae ((coeFn_musielakFluxMap ha hℓ hℓm hsim u).mono fun _ hx ↦ by simp [hx])

@[simp, grind =] theorem musielakModularFDeriv_zero :
    musielakModularFDeriv ha hℓ hℓm hsim
      (0 : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) = 0 := by simp [musielakModularFDeriv]

/-- Continuity of `musielakModularFDeriv : L^Φ(μ) → StrongDual ℝ (L^Φ(μ))`. -/
theorem continuous_musielakModularFDeriv :
    Continuous (musielakModularFDeriv ha hℓ hℓm hsim (μ := μ)) :=
  (MusielakOrliczSpace.dualityPairing (X := X) (E := ℝ)
    (Φ := genNFunctionOfDensity a) (μ := μ)).flip.continuous.comp
    (continuous_musielakFluxMap ha hℓ hℓm hsim)

include ha hℓ hℓm hsim in
private lemma integrable_flux_mul (u w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    Integrable (fun x ↦ genFlux a x (u x) * w x) μ :=
  (MusielakOrliczSpace.integrable_mul w (musielakFluxMap ha hℓ hℓm hsim u)).congr
    ((coeFn_musielakFluxMap ha hℓ hℓm hsim u).mono fun _ hx ↦ by simp only [hx, mul_comm])

private lemma integrable_flux_diff_mul
    (u v w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    Integrable (fun x ↦ (genFlux a x (u x) - genFlux a x (v x)) * w x) μ ∧
      (musielakModularFDeriv ha hℓ hℓm hsim u - musielakModularFDeriv ha hℓ hℓm hsim v) w =
        ∫ x, (genFlux a x (u x) - genFlux a x (v x)) * w x ∂μ := by
  refine ⟨(MusielakOrliczSpace.integrable_mul w
    (musielakFluxMap ha hℓ hℓm hsim u - musielakFluxMap ha hℓ hℓm hsim v)).congr ?_, ?_⟩
  · filter_upwards [MusielakOrliczSpace.coeFn_sub (musielakFluxMap ha hℓ hℓm hsim u)
        (musielakFluxMap ha hℓ hℓm hsim v), coeFn_musielakFluxMap ha hℓ hℓm hsim u,
      coeFn_musielakFluxMap ha hℓ hℓm hsim v] with x hfg hu hv
    simp only [hfg, Pi.sub_apply, hu, hv, mul_comm]
  · rw [sub_apply, musielakModularFDeriv_apply, musielakModularFDeriv_apply,
      ← integral_sub (integrable_flux_mul ha hℓ hℓm hsim u w)
        (integrable_flux_mul ha hℓ hℓm hsim v w)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- **Fréchet differentiability of the Musielak modular integral**: on any measure space `(X, μ)`
under uniform Simonenko bounds `(ℓ, m)` (`1 < ℓ ≤ m`), `w ↦ musielakIntegral Φ w μ` has Fréchet
derivative `musielakModularFDeriv ha hℓ hℓm hsim u` at every `u ∈ L^Φ(μ)`. -/
theorem hasFDerivAt_musielakIntegral (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    HasFDerivAt (fun w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      musielakIntegral (genNFunctionOfDensity a) w μ)
      (musielakModularFDeriv ha hℓ hℓm hsim u) u := by
  have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
  have hu_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz u)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem_bound : ∀ h : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ,
      ‖musielakIntegral (genNFunctionOfDensity a) (u + h) μ -
          musielakIntegral (genNFunctionOfDensity a) u μ -
          musielakModularFDeriv ha hℓ hℓm hsim u h‖ ≤
        2 * ‖musielakFluxMap ha hℓ hℓm hsim (u + h) - musielakFluxMap ha hℓ hℓm hsim u‖ * ‖h‖ := by
    intro h
    let rem : ℝ := musielakIntegral (genNFunctionOfDensity a) (u + h) μ -
      musielakIntegral (genNFunctionOfDensity a) u μ - musielakModularFDeriv ha hℓ hℓm hsim u h
    have huh_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
      (MusielakOrliczSpace.memGenMusielakOrlicz (u + h))
    have hgu_int := integrable_flux_mul ha hℓ hℓm hsim u h
    have hguh := integrable_flux_diff_mul ha hℓ hℓm hsim (u + h) u h
    have hrem_eq : rem = ∫ x, (genNFunctionOfDensity a x ‖(u + h) x‖ -
        genNFunctionOfDensity a x ‖u x‖ - genFlux a x (u x) * h x) ∂μ := by
      dsimp only [rem, musielakIntegral_def]; rw [musielakModularFDeriv_apply]
      exact (congrArg (· - ∫ x, genFlux a x (u x) * h x ∂μ)
        (integral_sub huh_int hu_int)).symm.trans (integral_sub (huh_int.sub hu_int) hgu_int).symm
    let rfn (x : X) : ℝ := genNFunctionOfDensity a x ‖(u + h) x‖ -
      genNFunctionOfDensity a x ‖u x‖ - genFlux a x (u x) * h x
    have hae_sq : ∀ᵐ x ∂μ, 0 ≤ rfn x ∧
        rfn x ≤ (genFlux a x ((u + h) x) - genFlux a x (u x)) * h x := by
      filter_upwards [MusielakOrliczSpace.coeFn_add u h] with x hadd
      have hsub_eq : (u + h) x - u x = h x := by rw [hadd, Pi.add_apply, add_sub_cancel_left]
      have hconv1 := mul_sub_le_sub_of_convexOn_hasDerivAt
        (ha.isGenNFunction.isNFunction x).convexOn (t := (u + h) x) (ha.hasDerivAt x (u x))
      have hconv2 := mul_sub_le_sub_of_convexOn_hasDerivAt
        (ha.isGenNFunction.isNFunction x).convexOn (t := u x) (ha.hasDerivAt x ((u + h) x))
      dsimp only [rfn]; rw [Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs,
        Real.norm_eq_abs, (ha.isGenNFunction.isNFunction x).abs]
      rw [hsub_eq] at hconv1; rw [show u x - (u + h) x = -h x by linarith] at hconv2
      exact ⟨by linarith, by linarith⟩
    have hrem_nn : 0 ≤ rem := hrem_eq ▸ integral_nonneg_of_ae (hae_sq.mono fun _ hx ↦ hx.1)
    have hrem_le : rem ≤ (musielakModularFDeriv ha hℓ hℓm hsim (u + h) -
        musielakModularFDeriv ha hℓ hℓm hsim u) h := by
      rw [hrem_eq, hguh.2]
      exact integral_mono_ae ((huh_int.sub hu_int).sub hgu_int) hguh.1 (hae_sq.mono fun _ hx ↦ hx.2)
    rw [Real.norm_of_nonneg hrem_nn]
    refine (hrem_le.trans (le_abs_self _)).trans ?_
    rw [show (musielakModularFDeriv ha hℓ hℓm hsim (u + h) -
        musielakModularFDeriv ha hℓ hℓm hsim u) h = MusielakOrliczSpace.dualityCLM h
        (musielakFluxMap ha hℓ hℓm hsim (u + h) - musielakFluxMap ha hℓ hℓm hsim u) by
      rw [sub_apply, map_sub]; rfl]
    exact ((MusielakOrliczSpace.dualityCLM h).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (MusielakOrliczSpace.norm_dualityCLM_le h)
        (norm_nonneg _)).trans_eq (by ring))
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hflux_tend : Tendsto (fun h : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      ‖musielakFluxMap ha hℓ hℓm hsim (u + h) - musielakFluxMap ha hℓ hℓm hsim u‖) (𝓝 0) (𝓝 0) := by
    have hcont := (continuous_musielakFluxMap ha hℓ hℓm hsim).continuousAt (x := u)
    have hadd0 : Tendsto (fun h : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦ u + h)
        (𝓝 0) (𝓝 u) := by simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 0))
    simpa [sub_self] using ((hcont.tendsto.comp hadd0).sub
      (tendsto_const_nhds (x := musielakFluxMap ha hℓ hℓm hsim u))).norm
  filter_upwards [hflux_tend.eventually (Iio_mem_nhds (half_pos hc))] with h hh
  exact (hrem_bound h).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh.le zero_le_two) (norm_nonneg h)).trans_eq (by ring))

include ha hℓ hℓm hsim in
/-- Global Fréchet differentiability of `musielakIntegral (genNFunctionOfDensity a) · μ`. -/
theorem differentiable_musielakIntegral :
    Differentiable ℝ (fun w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      musielakIntegral (genNFunctionOfDensity a) w μ) :=
  fun u ↦ (hasFDerivAt_musielakIntegral ha hℓ hℓm hsim u).differentiableAt

/-- Explicit Fréchet derivative formula `fderiv ℝ (musielakIntegral Φ · μ) u`. -/
theorem fderiv_musielakIntegral (u : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    fderiv ℝ (fun w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      musielakIntegral (genNFunctionOfDensity a) w μ) u =
      musielakModularFDeriv ha hℓ hℓm hsim u :=
  (hasFDerivAt_musielakIntegral ha hℓ hℓm hsim u).fderiv

include ha hℓ hℓm hsim in
/-- **Global `C^1` smoothness of the Musielak modular integral** on `L^Φ(μ)`. -/
theorem contDiff_one_musielakIntegral :
    ContDiff ℝ 1 (fun w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      musielakIntegral (genNFunctionOfDensity a) w μ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_musielakIntegral ha hℓ hℓm hsim, ?_⟩
  rw [show fderiv ℝ (fun w : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ ↦
      musielakIntegral (genNFunctionOfDensity a) w μ) = musielakModularFDeriv ha hℓ hℓm hsim from
    funext (fderiv_musielakIntegral ha hℓ hℓm hsim)]
  exact continuous_musielakModularFDeriv ha hℓ hℓm hsim

/-! ### 3. Strict monotonicity and unconditional `(S_+)` property -/

/-- Monotonicity of `musielakModularFDeriv`: `(J_Φ'(u) - J_Φ'(v))(u - v) ≥ 0`. -/
theorem musielakModularFDeriv_sub_apply_sub_nonneg
    (u v : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    0 ≤ (musielakModularFDeriv ha hℓ hℓm hsim u -
      musielakModularFDeriv ha hℓ hℓm hsim v) (u - v) := by
  rw [(integrable_flux_diff_mul ha hℓ hℓm hsim u v (u - v)).2]
  refine integral_nonneg_of_ae ((MusielakOrliczSpace.coeFn_sub u v).mono fun x hx ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [hx, Pi.sub_apply]; exact flux_sub_mul_sub_nonneg ha x (u x) (v x)

/-- Strict monotonicity of `musielakModularFDeriv`: `(J_Φ'(u) - J_Φ'(v))(u - v) = 0 ↔ u = v`. -/
theorem musielakModularFDeriv_sub_apply_sub_eq_zero_iff
    (u v : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) :
    (musielakModularFDeriv ha hℓ hℓm hsim u -
      musielakModularFDeriv ha hℓ hℓm hsim v) (u - v) = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
  have hcongr : (fun x ↦ (genFlux a x (u x) - genFlux a x (v x)) * (u - v) x) =ᵐ[μ]
      fun x ↦ (genFlux a x (u x) - genFlux a x (v x)) * (u x - v x) :=
    (MusielakOrliczSpace.coeFn_sub u v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]
  obtain ⟨hint0, heq0⟩ := integrable_flux_diff_mul ha hℓ hℓm hsim u v (u - v)
  rw [heq0, integral_congr_ae hcongr, integral_eq_zero_iff_of_nonneg
    (fun x ↦ flux_sub_mul_sub_nonneg ha x (u x) (v x)) (hint0.congr hcongr)] at h0
  refine MusielakOrliczSpace.ext (h0.mono fun x hx ↦ ?_)
  rcases mul_eq_zero.1 hx with hg | hsub
  · exact (ha.strictMono_flux x).injective (sub_eq_zero.1 hg)
  · exact sub_eq_zero.1 hsub

/-- **Symmetric `(S_+)` convergence for `musielakModularFDeriv`**: on any measure space `(X, μ)`
under uniform Simonenko bounds `(ℓ, m)` (`1 < ℓ ≤ m`), if
`∀ ε > 0, ∀ᶠ n in atTop, (J_Φ'(u_n) - J_Φ'(u₀))(u_n - u₀) < ε`, then `u_n → u₀` in `L^Φ(μ)`. -/
theorem tendsto_of_limsup_musielakModularFDeriv_sub_le_zero
    {u : ℕ → MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ}
    {u₀ : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ}
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, (musielakModularFDeriv ha hℓ hℓm hsim (u n) -
      musielakModularFDeriv ha hℓ hℓm hsim u₀) (u n - u₀) < ε) :
    Tendsto u atTop (𝓝 u₀) := by
  have hsc := hsim.hasUniformScalingBoundsOn ha (zero_lt_one.trans hℓ) hℓm
  have hsc_c := hsc.genComplement ha.isGenNFunction hℓ hℓm
  let D : ℕ → X → ℝ := fun n x ↦ (genFlux a x (u n x) - genFlux a x (u₀ x)) * (u n x - u₀ x)
  have hD_eq : ∀ n, Integrable (D n) μ ∧ (musielakModularFDeriv ha hℓ hℓm hsim (u n) -
      musielakModularFDeriv ha hℓ hℓm hsim u₀) (u n - u₀) = ∫ x, D n x ∂μ := fun n ↦ by
    have hcongr : (fun x ↦ (genFlux a x (u n x) - genFlux a x (u₀ x)) * (u n - u₀) x) =ᵐ[μ] D n :=
      (MusielakOrliczSpace.coeFn_sub (u n) u₀).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]
    obtain ⟨hi, he⟩ := integrable_flux_diff_mul ha hℓ hℓm hsim (u n) u₀ (u n - u₀)
    exact ⟨hi.congr hcongr, he.trans (integral_congr_ae hcongr)⟩
  have hD_lim : Tendsto (fun n ↦ ∫ x, D n x ∂μ) atTop (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ (hlim ε hε).mono fun n hn ↦ by
      rwa [← (hD_eq n).2, Real.dist_eq, sub_zero,
        abs_of_nonneg (musielakModularFDeriv_sub_apply_sub_nonneg ha hℓ hℓm hsim (u n) u₀)]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms_mono, hms_ae⟩ := exists_subseq_ae_tendsto_zero_of_tendsto_integral_zero
    (fun k ↦ (hD_eq (ns k)).1)
    (fun k ↦ Eventually.of_forall fun x ↦ flux_sub_mul_sub_nonneg ha x (u (ns k) x) (u₀ x))
    (hD_lim.comp hns)
  refine ⟨ms, ?_⟩
  let idx : ℕ → ℕ := fun j ↦ ns (ms j)
  have hidx_lim : Tendsto (fun j ↦ ∫ x, D (idx j) x ∂μ) atTop (𝓝 0) :=
    (hD_lim.comp hns).comp hms_mono.tendsto_atTop
  have hv_ae : ∀ᵐ x ∂μ, Tendsto (fun j ↦ u (idx j) x) atTop (𝓝 (u₀ x)) :=
    hms_ae.mono fun x hx ↦ tendsto_of_strictMono_mul_sub_tendsto_zero (ha.strictMono_flux x) hx
  let K : ℝ := simonenkoUpper ℓ m 2
  let Kc : ℝ := simonenkoUpper (m / (m - 1)) (ℓ / (ℓ - 1)) 2
  let M_c : ℝ := 3 + 2 * Kc * (m - 1) + 2 * m
  have hpoint : ∀ x : X, ∀ s s₀ : ℝ, genNFunctionOfDensity a x ‖s - s₀‖ ≤
      K * (2 * ((genFlux a x s - genFlux a x s₀) * (s - s₀)) +
        M_c * genNFunctionOfDensity a x ‖s₀‖) := by
    intro x s s₀
    have hΦx := ha.isGenNFunction.isNFunction x
    rw [Real.norm_eq_abs, hΦx.abs, Real.norm_eq_abs, hΦx.abs]
    have hsub2 := nFunction_sub_le_simonenkoUpper_two_mul_add hΦx (hsc x (mem_univ x)) s s₀
    have hconv := mul_sub_le_sub_of_convexOn_hasDerivAt hΦx.convexOn (t := s₀) (ha.hasDerivAt x s)
    have hy1 := abs_mul_le_add_nComplement hΦx ((1 / 2 : ℝ) * s) (2 * genFlux a x s₀)
    have hhalf : genNFunctionOfDensity a x ((1 / 2 : ℝ) * s) ≤
        (1 / 2 : ℝ) * genNFunctionOfDensity a x s := by
      simpa [smul_eq_mul, hΦx.map_zero] using hΦx.convexOn.2 (mem_univ s) (mem_univ (0 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) * s * (2 * genFlux a x s₀) = genFlux a x s₀ * s by ring,
      ← genComplement_apply] at hy1
    have hy2 := abs_mul_le_add_nComplement hΦx s₀ (genFlux a x s₀)
    rw [← genComplement_apply] at hy2
    have hmul_neg : -genFlux a x s₀ * s₀ ≤ |s₀ * genFlux a x s₀| := by
      rw [neg_mul, mul_comm]; exact neg_le_abs _
    have hc_scale : genComplement (genNFunctionOfDensity a) x (2 * genFlux a x s₀) ≤
        Kc * (m - 1) * genNFunctionOfDensity a x s₀ := by
      have hsc2 := (hasScalingBounds_iff.1 (hsc_c x (mem_univ x)) |genFlux a x s₀| (abs_nonneg _)
        2 zero_le_two).2
      rw [← (ha.isGenNFunction.genComplement.isNFunction x).abs (2 * genFlux a x s₀), abs_mul,
        abs_of_nonneg zero_le_two, mul_comm 2 |genFlux a x s₀|]
      exact hsc2.trans <| by
        rw [mul_assoc, (ha.isGenNFunction.genComplement.isNFunction x).abs]
        exact mul_le_mul_of_nonneg_left (hsim.genComplement_flux_le ha (mem_univ x) s₀)
          (simonenkoUpper_nonneg _ _ zero_le_two)
    have hs_le : genNFunctionOfDensity a x s ≤ 2 * ((genFlux a x s - genFlux a x s₀) * (s - s₀)) +
        (2 + 2 * Kc * (m - 1) + 2 * m) * genNFunctionOfDensity a x s₀ := by
      linarith [le_abs_self (genFlux a x s₀ * s), hsim.genComplement_flux_le ha (mem_univ x) s₀]
    exact hsub2.trans (mul_le_mul_of_nonneg_left (by dsimp only [M_c]; linarith)
      (simonenkoUpper_nonneg _ _ zero_le_two))
  let f : ℕ → X → ℝ := fun j x ↦ genNFunctionOfDensity a x ‖u (idx j) x - u₀ x‖
  let g : ℕ → X → ℝ := fun j x ↦ K * (2 * D (idx j) x + M_c * genNFunctionOfDensity a x ‖u₀ x‖)
  let g₀ : X → ℝ := fun x ↦ K * (M_c * genNFunctionOfDensity a x ‖u₀ x‖)
  have hu0_int := integrable_of_memGenMusielakOrlicz ha.isGenNFunction hsc
    (MusielakOrliczSpace.memGenMusielakOrlicz u₀)
  have hpratt := (pratt_tendsto_integral (f := f) (g := g) (f₀ := fun _ ↦ 0) (g₀ := g₀)
    (fun j ↦ ha.isGenNFunction.aestronglyMeasurable_comp
      ((MusielakOrliczSpace.aestronglyMeasurable (u (idx j))).sub
        (MusielakOrliczSpace.aestronglyMeasurable u₀)).norm)
    (fun _ ↦ Eventually.of_forall fun x ↦ (ha.isGenNFunction.isNFunction x).nonneg _)
    (fun j ↦ Eventually.of_forall fun x ↦ hpoint x (u (idx j) x) (u₀ x))
    (fun j ↦ ((((hD_eq (idx j)).1).const_mul 2).add (hu0_int.const_mul M_c)).const_mul K)
    ((hu0_int.const_mul M_c).const_mul K)
    (hv_ae.mono fun x hx ↦ by
      have h0 : Tendsto (fun j ↦ ‖u (idx j) x - u₀ x‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hx.sub_const (u₀ x)).norm
      have hc0 := ((ha.isGenNFunction.isNFunction x).continuous.tendsto 0).comp h0
      rwa [(ha.isGenNFunction.isNFunction x).map_zero] at hc0)
    (hms_ae.mono fun _ hx ↦ by
      dsimp only [g, g₀, idx]
      simpa using tendsto_const_nhds.mul ((hx.const_mul 2).add tendsto_const_nhds))
    (by
      have heq_j : ∀ j, ∫ x, g j x ∂μ = K * (2 * ∫ x, D (idx j) x ∂μ +
          ∫ x, M_c * genNFunctionOfDensity a x ‖u₀ x‖ ∂μ) := fun j ↦ by
        dsimp only [g]
        rw [integral_const_mul, integral_add (((hD_eq (idx j)).1).const_mul 2)
          (hu0_int.const_mul M_c), integral_const_mul]
      rw [show ∫ x, g₀ x ∂μ = K * ∫ x, M_c * genNFunctionOfDensity a x ‖u₀ x‖ ∂μ from
        integral_const_mul _ _]
      simp_rw [heq_j]; simpa using tendsto_const_nhds.mul ((hidx_lim.const_mul 2).add
        tendsto_const_nhds))).2
  rw [integral_zero] at hpratt
  rw [tendsto_iff_norm_sub_tendsto_zero,
    MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      (zero_lt_one.trans hℓ) hℓm hsc]
  refine hpratt.congr' (Eventually.of_forall fun j ↦ integral_congr_ae ?_)
  filter_upwards [MusielakOrliczSpace.coeFn_sub (u (idx j)) u₀] with x hx
  dsimp only [f, Function.comp_def, idx] at hx ⊢; rw [hx, Pi.sub_apply]

/-- **Unconditional `(S_+)` property of `musielakModularFDeriv` under weak convergence**: if
`u_n ⇀ u₀` weakly in `L^Φ(μ)` and `limsup_{n → ∞} J_Φ'(u_n)(u_n - u₀) ≤ 0`, then `u_n → u₀`
strongly in `L^Φ(μ)`. -/
theorem tendsto_of_weak_tendsto_of_limsup_musielakModularFDeriv_le_zero
    {u : ℕ → MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ}
    {u₀ : MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) (u n))
      atTop (𝓝 (toWeakSpace ℝ (MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) u₀)))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, musielakModularFDeriv ha hℓ hℓm hsim (u n) (u n - u₀) < ε) :
    Tendsto u atTop (𝓝 u₀) := by
  let Λ := musielakModularFDeriv ha hℓ hℓm hsim u₀
  have hΛ_cont : Continuous (fun w :
      WeakSpace ℝ (MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) ↦
      WeakSpace.pairing ℝ (MusielakOrliczSpace ℝ (genNFunctionOfDensity a) μ) w Λ) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) Λ
  have h1 : Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (Λ u₀)) :=
    (hΛ_cont.tendsto (toWeakSpace ℝ _ u₀)).comp hw
  have hΛ_tend : Tendsto (fun n ↦ Λ (u n - u₀)) atTop (𝓝 0) := by
    simpa [map_sub, sub_self] using h1.sub_const (Λ u₀)
  refine tendsto_of_limsup_musielakModularFDeriv_sub_le_zero ha hℓ hℓm hsim fun ε hε ↦ ?_
  filter_upwards [hlim (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hΛ_tend (ε / 2) (half_pos hε)] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_lt] at hn2; rw [sub_apply]; linarith [hn2.1]

end FluxAndSPlus

/-! ### 4. Variable-exponent benchmark witnesses -/

/-- Domain-authentic separability witness: for any measurable variable exponent `p : ℝ → ℝ` with
`1 < r_lo ≤ p x ≤ r_hi`, `MusielakOrliczSpace ℝ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) volume` is
separable. -/
theorem MusielakOrliczSpace.separableSpace_rpow_var {p : ℝ → ℝ} {r_lo r_hi : ℝ}
    (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable p)
    (hp_bd : ∀ x : ℝ, r_lo ≤ p x ∧ p x ≤ r_hi)
    [Fact (IsGenNFunction fun x t ↦ (p x)⁻¹ * |t| ^ p x)] :
    TopologicalSpace.SeparableSpace
      (MusielakOrliczSpace ℝ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) volume) :=
  MusielakOrliczSpace.separableSpace_of_uniformScalingBounds
    (zero_lt_one.trans hr_lo) hlo_hi (isGenNFunction_rpow_var hr_lo hlo_hi hp_meas hp_bd).2.1

/-- Variable-exponent density `a x t = t ^ (p x - 2)` satisfies `IsGenNFunctionDensity` and
uniform Simonenko bounds `(r_lo, r_hi)` with primitive `|t| ^ p x / p x`. -/
theorem isGenNFunctionDensity_rpow_var {X : Type*} [MeasurableSpace X] {p : X → ℝ}
    {r_lo r_hi : ℝ} (hr_lo : 1 < r_lo) (hp_meas : Measurable p)
    (hp_bd : ∀ x : X, r_lo ≤ p x ∧ p x ≤ r_hi) :
    IsGenNFunctionDensity (fun x t ↦ t ^ (p x - 2)) ∧
      HasUniformSimonenkoBoundsOn Set.univ (fun x t ↦ t ^ (p x - 2))
        (genNFunctionOfDensity fun x t ↦ t ^ (p x - 2)) r_lo r_hi ∧
      genNFunctionOfDensity (fun x t ↦ t ^ (p x - 2)) = fun x t ↦ |t| ^ p x / p x := by
  refine ⟨⟨fun t _ ↦ measurable_const.pow (hp_meas.sub_const 2), fun x ↦ ?_⟩,
    fun x _ ↦ hasSimonenkoBounds_iff.2 fun t ht ↦ ?_,
    funext fun x ↦ funext fun t ↦ nFunctionOfDensity_rpow_sub_two
      (lt_of_lt_of_le hr_lo (hp_bd x).1) t⟩
  · have hpx : 1 < p x := lt_of_lt_of_le hr_lo (hp_bd x).1
    refine ⟨isNFunctionDensity_rpow_sub_two hpx, fun s hs t ht hst ↦ ?_⟩
    have heq : ∀ u > (0 : ℝ), u * u ^ (p x - 2) = u ^ (p x - 1) := fun u hu ↦ by
      rw [mul_comm, ← Real.rpow_add_one hu.ne']; ring_nf
    dsimp only; rw [heq s hs, heq t ht]; exact Real.rpow_lt_rpow hs.le hst (sub_pos.2 hpx)
  · obtain ⟨hlo, hhi⟩ := hp_bd x
    have hpx : 1 < p x := lt_of_lt_of_le hr_lo hlo
    have hpx_pos : 0 < p x := zero_lt_one.trans hpx
    rw [genNFunctionOfDensity_apply, nFunctionOfDensity_rpow_sub_two hpx t, abs_of_pos ht,
      ← Real.rpow_two, ← Real.rpow_add ht, show p x - 2 + 2 = p x by ring]
    have hnn : 0 ≤ t ^ p x / p x := div_nonneg (Real.rpow_nonneg ht.le _) hpx_pos.le
    exact ⟨(mul_le_mul_of_nonneg_right hlo hnn).trans_eq (mul_div_cancel₀ _ hpx_pos.ne'),
      (mul_div_cancel₀ (t ^ p x) hpx_pos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_right hhi hnn)⟩

/-- Domain-authentic `C^1` calculus witness: for any measurable variable exponent `p : ℝ → ℝ` with
`1 < r_lo ≤ p x ≤ r_hi`, the variable-exponent modular integral on `ℝ` is globally `C^1`. -/
theorem contDiff_one_musielakIntegral_rpow_var {p : ℝ → ℝ} {r_lo r_hi : ℝ}
    (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable p)
    (hp_bd : ∀ x : ℝ, r_lo ≤ p x ∧ p x ≤ r_hi)
    [Fact (IsGenNFunction (genNFunctionOfDensity fun x t ↦ t ^ (p x - 2)))] :
    ContDiff ℝ 1 (fun w : MusielakOrliczSpace ℝ
      (genNFunctionOfDensity fun x t ↦ t ^ (p x - 2)) volume ↦
      musielakIntegral (genNFunctionOfDensity fun x t ↦ t ^ (p x - 2)) w volume) := by
  obtain ⟨ha, hsim, _⟩ := isGenNFunctionDensity_rpow_var hr_lo hp_meas hp_bd
  exact contDiff_one_musielakIntegral ha hr_lo hlo_hi hsim

end MeasureTheory
