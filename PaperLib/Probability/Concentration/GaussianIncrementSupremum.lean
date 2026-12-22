module

public import PaperLib.Probability.Concentration.GaussianSupremum

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Increment Continuity, Subset Borell–TIS Concentration, and Mean–Median Bounds

This module extends `PaperLib.Probability.Concentration.GaussianSupremum` with $L^2$-continuity
of Gaussian increments on `[0, 1]`, Borell–TIS mean concentration for increments over arbitrary
nonempty subsets `Δ ⊆ [0, 1]`, symmetry and mean–median comparison inequalities for Gaussian
suprema, and entropy convergence of `supGaussianIncrementVar`, all proved under standard Lean
axioms.

## Main declarations

- **$L^2$-continuity and increment bounds on `[0, 1]`**:
  `ProbabilityTheory.IsGaussianProcess.continuous_gaussianIncrementVar_of_continuousOn`,
  `ProbabilityTheory.IsGaussianProcess.supGaussianIncrementVar_bddAbove_of_continuousOn`,
  `ProbabilityTheory.tendsto_supGaussianIncrementVar_zero_of_mul_log`.
- **Subset Borell–TIS concentration and mean–median bounds**:
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_abs_subset_Icc`,
  `ProbabilityTheory.IsGaussianProcess.borell_tis_mean_sup_subset_Icc`,
  `ProbabilityTheory.IsGaussianProcess.integral_sSup_abs_le_two_mul_integral_sSup`,
  `ProbabilityTheory.IsGaussianProcess.integral_sSup_le_median_add`.
- **Continuous Gaussian increment witness**:
  `ProbabilityTheory.gaussianIncrementVar_continuous_witness`.

## References

* Michael B. Marcus, Jay Rosen, *Local and uniform moduli of continuity of chi--square
  processes*, arXiv:2106.00542 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. L²-Continuity of Gaussian Increments on `[0, 1]` -/

section IncrementContinuity

private lemma tendsto_gaussianIncrementVar_of_seq {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace T]
    {X : T → Ω → ℝ} (hX_gauss : IsGaussianProcess X P) {S : Set T}
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    {w : ℕ → T} {w₀ : T} (hw : ∀ n, w n ∈ S) (hw₀ : w₀ ∈ S)
    (hw_tend : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n ↦ gaussianIncrementVar X P (w n) w₀) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ gaussianIncrementVar X P (w n) w₀
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n ↦ gaussianIncrementVar_nonneg X P (w n) w₀
  have hlaw : ∀ n, HasLaw (fun ω ↦ X (w n) ω - X w₀ ω) (gaussianReal 0 (s n).toNNReal) P := by
    intro n
    have hsub := hX_gauss.hasGaussianLaw_fun_sub (s := w n) (t := w₀)
    have hvar : Var[fun ω ↦ X (w n) ω - X w₀ ω; P] = s n :=
      hX_gauss.variance_sub_eq_gaussianIncrementVar (hX_mean (w n) (hw n)) (hX_mean w₀ hw₀)
    have hmean : ∫ ω, (X (w n) ω - X w₀ ω) ∂P = 0 := by
      rw [integral_sub (hX_gauss.hasGaussianLaw_eval (w n)).integrable
        (hX_gauss.hasGaussianLaw_eval w₀).integrable,
        hX_mean (w n) (hw n), hX_mean w₀ hw₀, sub_zero]
    refine ⟨hsub.aemeasurable, ?_⟩
    simpa [hmean, hvar] using hsub.map_eq_gaussianReal
  have htail_tend : Tendsto (fun n ↦ P.real {ω | 1 < |X (w n) ω - X w₀ ω|}) atTop (𝓝 0) := by
    have hnull_meas : ∀ n, NullMeasurableSet {ω | 1 < |X (w n) ω - X w₀ ω|} P := fun n ↦
      (hlaw n).aemeasurable.norm.nullMeasurable measurableSet_Ioi
    choose A _ hA_meas hA_ae using fun n ↦ (hnull_meas n).exists_measurable_subset_ae_eq
    have hall_ae : ∀ᵐ ω ∂P,
        ∀ n, ({ω | 1 < |X (w n) ω - X w₀ ω|} : Set Ω).indicator (1 : Ω → ℝ) ω =
          (A n).indicator 1 ω := by
      rw [ae_all_iff]; intro n; filter_upwards [hA_ae n] with ω hω
      by_cases hmem : ω ∈ A n
      · have hmem' : 1 < |X (w n) ω - X w₀ ω| := hω.mp hmem; simp [hmem, hmem']
      · have hmem' : ¬ (1 < |X (w n) ω - X w₀ ω|) := fun h ↦ hmem (hω.mpr h); simp [hmem, hmem']
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (A n).indicator (1 : Ω → ℝ) ω) atTop (𝓝 0) := by
      filter_upwards [hall_ae] with ω hω
      simp_rw [← hω]
      have hcont_ω : Tendsto (fun n ↦ X (w n) ω) atTop (𝓝 (X w₀ ω)) :=
        ((hX_cont ω).continuousWithinAt hw₀).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw_tend
            (Filter.Eventually.of_forall hw))
      have hsub0 : Tendsto (fun n ↦ X (w n) ω - X w₀ ω) atTop (𝓝 0) := by
        simpa using hcont_ω.sub_const (X w₀ ω)
      have hdiff0 : Tendsto (fun n ↦ |X (w n) ω - X w₀ ω|) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hsub0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hdiff0.eventually (Iio_mem_nhds zero_lt_one)] with n hn
      have hnot : ¬ (1 < |X (w n) ω - X w₀ ω|) := not_lt_of_ge hn.le
      simp [hnot]
    have hint_ind : Tendsto (fun n ↦ ∫ ω, (A n).indicator (1 : Ω → ℝ) ω ∂P) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
        (fun n ↦ ((integrable_const (1 : ℝ)).indicator (hA_meas n)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          by_cases hmem : ω ∈ A n <;> simp [hmem])
        hpt
      rw [integral_zero] at hdom
      exact hdom
    refine hint_ind.congr fun n ↦ ?_
    rw [integral_indicator_one (hA_meas n)]
    exact measureReal_congr (hA_ae n)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨c, hc_pos, hfreq⟩ := hnot
  have hex_sub : ∀ k : ℕ, ∃ m ≥ k, c ≤ s m := by
    intro k; obtain ⟨m, hmk, hm⟩ := hfreq k
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg m)] at hm; exact ⟨m, hmk, hm⟩
  choose φ hφ_ge hφ_c using hex_sub
  let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun _ prev ↦ φ (prev + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hφ_ge (ψ k + 1))
  have hψ_c : ∀ k, c ≤ s (ψ k) := fun k ↦ by
    cases k with | zero => exact hφ_c 0 | succ k => exact hφ_c (ψ k + 1)
  let v_c : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hv_c_pos : (0 : ℝ≥0) < v_c := by exact_mod_cast hc_pos
  have hv_c_ne : v_c ≠ 0 := hv_c_pos.ne'
  have hpos_const : 0 < (gaussianReal 0 v_c).real (Set.Ioi 1) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv_c_ne,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 v_c x),
      integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 v_c x)
        (integrable_gaussianPDFReal 0 v_c).integrableOn]
    have hsupp : Function.support (gaussianPDFReal 0 v_c) = Set.univ := by
      ext x; simp [(gaussianPDFReal_pos 0 v_c x hv_c_ne).ne']
    rw [hsupp, Measure.restrict_apply_univ]
    simp
  have hlow_tail : ∀ k : ℕ, (gaussianReal 0 v_c).real (Set.Ioi 1) ≤
      P.real {ω | 1 < |X (w (ψ k)) ω - X w₀ ω|} := by
    intro k
    let vk : ℝ≥0 := (s (ψ k)).toNNReal
    have hvk_ge : v_c ≤ vk := by
      rw [← NNReal.coe_le_coe]; change c ≤ (s (ψ k)).toNNReal
      rw [Real.coe_toNNReal _ (hs_nonneg (ψ k))]; exact hψ_c k
    have hvk_pos : (0 : ℝ≥0) < vk := lt_of_lt_of_le hv_c_pos hvk_ge
    have hmeas_gt : MeasurableSet {x : ℝ | 1 < |x|} :=
      measurableSet_lt measurable_const measurable_norm
    have h_eq_k : P.real {ω | 1 < |X (w (ψ k)) ω - X w₀ ω|} =
        (gaussianReal 0 vk).real {x : ℝ | 1 < |x|} := by
      have hpre : {ω | 1 < |X (w (ψ k)) ω - X w₀ ω|} =
          (fun ω ↦ X (w (ψ k)) ω - X w₀ ω) ⁻¹' {x : ℝ | 1 < |x|} := rfl
      rw [hpre]; dsimp only [Measure.real]
      rw [← Measure.map_apply_of_aemeasurable (hlaw (ψ k)).aemeasurable hmeas_gt,
        (hlaw (ψ k)).map_eq]
    have hscale : ∀ v : ℝ≥0, (0 : ℝ≥0) < v →
        (gaussianReal 0 v).real {x : ℝ | 1 < |x|} =
          (gaussianReal 0 1).real {z : ℝ | 1 / √(v : ℝ) < |z|} := by
      intro v hv
      have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
        have := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
        simpa [Real.sq_sqrt (v.coe_nonneg)] using this.symm
      rw [hmap]; dsimp only [Measure.real]
      rw [Measure.map_apply (measurable_const_mul _) hmeas_gt]
      congr 2; ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)), mul_comm]
    have hmono_z : (gaussianReal 0 1).real {z : ℝ | 1 / √(v_c : ℝ) < |z|} ≤
        (gaussianReal 0 1).real {z : ℝ | 1 / √(vk : ℝ) < |z|} := by
      refine measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have hdiv_le : 1 / √(vk : ℝ) ≤ 1 / √(v_c : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv_c_pos))
          (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hvk_ge))
      exact lt_of_le_of_lt hdiv_le hz
    calc (gaussianReal 0 v_c).real (Set.Ioi 1)
        ≤ (gaussianReal 0 v_c).real {x : ℝ | 1 < |x|} :=
          measureReal_mono (fun _ hx ↦ lt_of_lt_of_le hx (le_abs_self _)) (measure_ne_top _ _)
      _ = (gaussianReal 0 1).real {z : ℝ | 1 / √(v_c : ℝ) < |z|} := hscale v_c hv_c_pos
      _ ≤ (gaussianReal 0 1).real {z : ℝ | 1 / √(vk : ℝ) < |z|} := hmono_z
      _ = (gaussianReal 0 vk).real {x : ℝ | 1 < |x|} := (hscale vk hvk_pos).symm
      _ = P.real {ω | 1 < |X (w (ψ k)) ω - X w₀ ω|} := h_eq_k.symm
  have hle_lim : (gaussianReal 0 v_c).real (Set.Ioi 1) ≤ 0 :=
    ge_of_tendsto' (htail_tend.comp hψ_strict.tendsto_atTop) hlow_tail
  linarith

private lemma integral_sq_sub_le_l2_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D Y₀ : Ω → ℝ} (hD : MemLp D 2 P) (hY₀ : MemLp Y₀ 2 P) :
    |∫ ω, D ω * Y₀ ω ∂P| ≤ √(∫ ω, D ω ^ 2 ∂P) * √(∫ ω, Y₀ ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, D ω ^ 2 ∂P
  let B : ℝ := ∫ ω, D ω * Y₀ ω ∂P
  let C : ℝ := ∫ ω, Y₀ ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hpos : 0 ≤ ∫ ω, (t * D ω + Y₀ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * D ω + Y₀ ω) ^ 2 =
        t ^ 2 * D ω ^ 2 + 2 * t * (D ω * Y₀ ω) + Y₀ ω ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hpos
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul] at hpos
    · exact hpos
    · exact hD.integrable_sq.const_mul (t ^ 2)
    · exact (hD.integrable_mul hY₀).const_mul (2 * t)
    · exact (hD.integrable_sq.const_mul (t ^ 2)).add ((hD.integrable_mul hY₀).const_mul (2 * t))
    · exact hY₀.integrable_sq
  have hB2 : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · rw [← hA0, zero_mul]; by_contra hne; push Not at hne
      have hB_ne : B ≠ 0 := by intro hz; rw [hz] at hne; norm_num at hne
      have hq := hquad ((-C - 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at hq
      have hcancel : 2 * ((-C - 1) / (2 * B)) * B = -C - 1 := by field_simp
      linarith
    · have hq := hquad (-B / A); have hA_ne : A ≠ 0 := hA_pos.ne'
      have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos, mul_comm] at hq; exact hq
  have hsq_rhs : (√A * √C) ^ 2 = A * C := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hB2.trans hsq_rhs.symm.le)
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C)))

private lemma abs_integral_sq_sub_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D Y₀ : Ω → ℝ} (hD : MemLp D 2 P) (hY₀ : MemLp Y₀ 2 P) :
    |(∫ ω, (D ω + Y₀ ω) ^ 2 ∂P) - ∫ ω, Y₀ ω ^ 2 ∂P| ≤
      (∫ ω, D ω ^ 2 ∂P) + 2 * √(∫ ω, Y₀ ω ^ 2 ∂P) * √(∫ ω, D ω ^ 2 ∂P) := by
  have hid : ∀ ω, (D ω + Y₀ ω) ^ 2 = D ω ^ 2 + 2 * (D ω * Y₀ ω) + Y₀ ω ^ 2 :=
    fun _ ↦ by ring
  simp_rw [hid]
  rw [integral_add, integral_add, integral_const_mul, add_sub_cancel_right]
  · have hcs := integral_sq_sub_le_l2_quad hD hY₀
    calc |(∫ ω, D ω ^ 2 ∂P) + 2 * (∫ ω, D ω * Y₀ ω ∂P)|
        ≤ |∫ ω, D ω ^ 2 ∂P| + |2 * (∫ ω, D ω * Y₀ ω ∂P)| := abs_add_le _ _
      _ = (∫ ω, D ω ^ 2 ∂P) + 2 * |∫ ω, D ω * Y₀ ω ∂P| := by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (∫ ω, D ω ^ 2 ∂P) + 2 * √(∫ ω, Y₀ ω ^ 2 ∂P) * √(∫ ω, D ω ^ 2 ∂P) := by linarith
  · exact hD.integrable_sq
  · exact (hD.integrable_mul hY₀).const_mul 2
  · exact hD.integrable_sq.add ((hD.integrable_mul hY₀).const_mul 2)
  · exact hY₀.integrable_sq

/-- **L²-continuity of Gaussian increments on `[0, 1]`**: if `η : ℝ → Ω → ℝ` is a centered
sample-continuous Gaussian process on `[0, 1]`, then `(u, v) ↦ gaussianIncrementVar η P u v` is
continuous on `[0, 1] × [0, 1]`. -/
theorem IsGaussianProcess.continuous_gaussianIncrementVar_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianIncrementVar η P p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hdiag : ∀ {w : ℕ → ℝ} {w₀ : ℝ},
      (∀ n, w n ∈ I) → w₀ ∈ I → Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun n ↦ gaussianIncrementVar η P (w n) w₀) atTop (𝓝 0) := by
    intro w w₀ hw hw₀ hw_tend
    have hw_sub : Tendsto (fun n ↦ (⟨w n, hw n⟩ : I)) atTop (𝓝 (⟨w₀, hw₀⟩ : I)) :=
      tendsto_subtype_rng.mpr hw_tend
    exact tendsto_gaussianIncrementVar_of_seq hη_gauss (S := Set.univ)
      (fun t _ ↦ hη_mean t.val t.property) (fun ω ↦ (hη_cont ω).domRestrict.continuousOn)
      (fun _ ↦ Set.mem_univ _) (Set.mem_univ _) hw_sub
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun p {p₀} hp_tend ↦ ?_
  let u : ℕ → ℝ := fun n ↦ (p n).val.1
  let v : ℕ → ℝ := fun n ↦ (p n).val.2
  let u₀ : ℝ := p₀.val.1
  let v₀ : ℝ := p₀.val.2
  have hu_mem : ∀ n, u n ∈ I := fun n ↦ (p n).property.1
  have hv_mem : ∀ n, v n ∈ I := fun n ↦ (p n).property.2
  have hu₀_mem : u₀ ∈ I := p₀.property.1
  have hv₀_mem : v₀ ∈ I := p₀.property.2
  have hdu := hdiag hu_mem hu₀_mem
    ((continuous_fst.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hp_tend))
  have hdv := hdiag hv_mem hv₀_mem
    ((continuous_snd.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hp_tend))
  have hdiff_tend :
      Tendsto (fun n ↦ ∫ ω, ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 ∂P)
        atTop (𝓝 0) := by
    have hbound_int : ∀ n,
        ∫ ω, ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 ∂P ≤
          2 * gaussianIncrementVar η P (u n) u₀ + 2 * gaussianIncrementVar η P (v n) v₀ := by
      intro n
      have h1 : Integrable (fun ω ↦ (η (u n) ω - η u₀ ω) ^ 2) P :=
        (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨u n, hu_mem n⟩)
          (t := ⟨u₀, hu₀_mem⟩)).memLp_two.integrable_sq
      have h2 : Integrable (fun ω ↦ (η (v n) ω - η v₀ ω) ^ 2) P :=
        (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨v n, hv_mem n⟩)
          (t := ⟨v₀, hv₀_mem⟩)).memLp_two.integrable_sq
      calc ∫ ω, ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 ∂P
          ≤ ∫ ω, (2 * (η (u n) ω - η u₀ ω) ^ 2 + 2 * (η (v n) ω - η v₀ ω) ^ 2) ∂P := by
            refine integral_mono ?_ ((h1.const_mul 2).add (h2.const_mul 2)) fun ω ↦ ?_
            · have hcomb : (fun ω ↦ ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2) =
                  fun ω ↦ ((η (u n) ω - η u₀ ω) - (η (v n) ω - η v₀ ω)) ^ 2 := by
                ext ω; ring
              rw [hcomb]
              exact ((hη_gauss.hasGaussianLaw_fun_sub (s := ⟨u n, hu_mem n⟩)
                (t := ⟨u₀, hu₀_mem⟩)).memLp_two.sub
                (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨v n, hv_mem n⟩)
                  (t := ⟨v₀, hv₀_mem⟩)).memLp_two).integrable_sq
            · have hsq : ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 =
                  ((η (u n) ω - η u₀ ω) - (η (v n) ω - η v₀ ω)) ^ 2 := by ring
              rw [hsq]; nlinarith [sq_nonneg ((η (u n) ω - η u₀ ω) + (η (v n) ω - η v₀ ω))]
        _ = 2 * gaussianIncrementVar η P (u n) u₀ + 2 * gaussianIncrementVar η P (v n) v₀ := by
            rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
              integral_const_mul, gaussianIncrementVar_apply, gaussianIncrementVar_apply]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hdu.const_mul 2).add (hdv.const_mul 2))
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hbound_int)
  let C₀ : ℝ := gaussianIncrementVar η P u₀ v₀
  have hgap : ∀ n, |gaussianIncrementVar η P (u n) (v n) - C₀| ≤
      (∫ ω, ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 ∂P) +
        2 * √C₀ * √(∫ ω, ((η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)) ^ 2 ∂P) := by
    intro n
    let D : Ω → ℝ := fun ω ↦ (η (u n) ω - η (v n) ω) - (η u₀ ω - η v₀ ω)
    let Y₀ : Ω → ℝ := fun ω ↦ η u₀ ω - η v₀ ω
    have hD_lp : MemLp D 2 P := by
      have hlp0 : MemLp (fun ω ↦ (η (u n) ω - η u₀ ω) - (η (v n) ω - η v₀ ω)) 2 P :=
        (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨u n, hu_mem n⟩)
          (t := ⟨u₀, hu₀_mem⟩)).memLp_two.sub
          (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨v n, hv_mem n⟩)
            (t := ⟨v₀, hv₀_mem⟩)).memLp_two
      have heq : (fun ω ↦ (η (u n) ω - η u₀ ω) - (η (v n) ω - η v₀ ω)) = D := by
        ext ω; dsimp [D]; ring
      rwa [heq] at hlp0
    have hY₀_lp : MemLp Y₀ 2 P :=
      (hη_gauss.hasGaussianLaw_fun_sub (s := ⟨u₀, hu₀_mem⟩) (t := ⟨v₀, hv₀_mem⟩)).memLp_two
    have hcomb : ∀ ω, D ω + Y₀ ω = η (u n) ω - η (v n) ω := fun ω ↦ by
      dsimp [D, Y₀]; ring
    have hres : |(∫ ω, (η (u n) ω - η (v n) ω) ^ 2 ∂P) - ∫ ω, Y₀ ω ^ 2 ∂P| ≤
        (∫ ω, D ω ^ 2 ∂P) + 2 * √(∫ ω, Y₀ ω ^ 2 ∂P) * √(∫ ω, D ω ^ 2 ∂P) := by
      simpa only [hcomb] using abs_integral_sq_sub_integral_sq_le hD_lp hY₀_lp
    simpa only [gaussianIncrementVar_apply, C₀, Y₀, D] using hres
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hdiff_tend.add (((Real.continuous_sqrt.tendsto 0).comp hdiff_tend).const_mul
      (2 * √C₀)))
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  change dist ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).domRestrict
      (fun q : ℝ × ℝ ↦ gaussianIncrementVar η P q.1 q.2) (p n))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).domRestrict
      (fun q : ℝ × ℝ ↦ gaussianIncrementVar η P q.1 q.2) p₀) ≤ _
  have hdist_eq : dist ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).domRestrict
      (fun q : ℝ × ℝ ↦ gaussianIncrementVar η P q.1 q.2) (p n))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).domRestrict
      (fun q : ℝ × ℝ ↦ gaussianIncrementVar η P q.1 q.2) p₀) =
      |gaussianIncrementVar η P (u n) (v n) - C₀| := by
    simp [Real.dist_eq, u, v, u₀, v₀, C₀]
  rw [hdist_eq]
  exact hgap n

/-- **Uniform boundedness of Gaussian increment variances on `[0, 1]²`**: if `η : ℝ → Ω → ℝ` is
centered and sample-continuous on `[0, 1]`, then `gaussianIncrementVar η P u v` is uniformly
bounded above for `u, v ∈ [0, 1]`. -/
theorem IsGaussianProcess.supGaussianIncrementVar_bddAbove_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gaussianIncrementVar η P s t ≤ M := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image
    (hη_gauss.continuous_gaussianIncrementVar_of_continuousOn hη_mean hη_cont)
  exact ⟨M, fun s hs t ht ↦ hM ⟨(s, t), ⟨hs, ht⟩, rfl⟩⟩

/-- **Convergence of `supGaussianIncrementVar` from entropy condition**: if
`supGaussianIncrementVar η P x * Real.log (1 / x) → 0` as `x → 0⁺`, then
`supGaussianIncrementVar η P x → 0` as `x → 0⁺`. -/
theorem tendsto_supGaussianIncrementVar_zero_of_mul_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η : ℝ → Ω → ℝ}
    (h_ent : Filter.Tendsto
      (fun x ↦ supGaussianIncrementVar η P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Filter.Tendsto (supGaussianIncrementVar η P) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ent ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact supGaussianIncrementVar_nonneg η P (le_of_lt hx)
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x hx
    have hlog_ge : 1 ≤ Real.log (1 / x) := by
      rw [Real.le_log_iff_exp_le (one_div_pos.mpr hx.1), le_div_iff₀ hx.1]
      have hmul := mul_le_mul_of_nonneg_left hx.2.le (Real.exp_pos 1).le
      rw [← Real.exp_add, show (1 : ℝ) + -1 = 0 by ring, Real.exp_zero] at hmul; linarith
    calc supGaussianIncrementVar η P x
        = supGaussianIncrementVar η P x * 1 := (mul_one _).symm
      _ ≤ supGaussianIncrementVar η P x * Real.log (1 / x) :=
          mul_le_mul_of_nonneg_left hlog_ge (supGaussianIncrementVar_nonneg η P hx.1.le)

end IncrementContinuity

/-! ### 2. Borell–TIS Concentration for Increments on Subsets of `[0, 1]` -/

section SubsetConcentration

private lemma increment_subset_Icc_setup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ) :
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let ΔI : Set I := {t : I | t.val ∈ Δ}
    let Y : I → Ω → ℝ := fun t ω ↦ η t.val ω - η d ω
    let σ : ℝ := Real.sqrt (supGaussianIncrementVar η P (Metric.diam Δ))
    IsGaussianProcess Y P ∧
      (∀ t ∈ ΔI, ∫ ω, Y t ω ∂P = 0) ∧
      (∀ ω, ContinuousOn (fun t : I ↦ Y t ω) ΔI) ∧
      ΔI.Nonempty ∧
      (∀ ω, BddAbove ((fun t : I ↦ |Y t ω|) '' ΔI)) ∧
      (∀ t ∈ ΔI, Var[Y t; P] ≤ σ ^ 2) := by
  intro I ΔI Y σ
  have hΔI_ne : ΔI.Nonempty := ⟨⟨d, hΔ_sub hd⟩, hd⟩
  have hY_gauss : IsGaussianProcess Y P := by
    let dI : I := ⟨d, hΔ_sub hd⟩
    refine hη_gauss.of_isGaussianProcess fun t ↦ ⟨{t, dI},
      { toFun := fun x ↦ x ⟨t, by simp⟩ - x ⟨dI, by simp⟩
        map_add' := fun x y ↦ by simp; abel
        map_smul' := fun c x ↦ by simp; ring },
      fun _ ↦ rfl⟩
  have hY_mean : ∀ t ∈ ΔI, ∫ ω, Y t ω ∂P = 0 := fun t _ ↦ by
    dsimp [Y]
    rw [integral_sub (hη_gauss.hasGaussianLaw_eval t).integrable
      (hη_gauss.hasGaussianLaw_eval ⟨d, hΔ_sub hd⟩).integrable,
      hη_mean t.val t.property, hη_mean d (hΔ_sub hd), sub_zero]
  have hY_cont : ∀ ω, ContinuousOn (fun t : I ↦ Y t ω) ΔI := fun ω ↦
    ((hη_cont ω).domRestrict.sub continuous_const).continuousOn
  have hY_abs_bdd : ∀ ω, BddAbove ((fun t : I ↦ |Y t ω|) '' ΔI) := fun ω ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image ((hη_cont ω).sub continuousOn_const).abs
    exact ⟨B, by rintro _ ⟨t, _, rfl⟩; exact hB ⟨t.val, t.property, rfl⟩⟩
  have hbdd := hη_gauss.supGaussianIncrementVar_bddAbove_of_continuousOn hη_mean hη_cont
  have hσ_bound : ∀ t ∈ ΔI, Var[Y t; P] ≤ σ ^ 2 := by
    intro t ht
    have hvar : Var[Y t; P] = gaussianIncrementVar η P t.val d :=
      hη_gauss.variance_sub_eq_gaussianIncrementVar (u := t) (v := ⟨d, hΔ_sub hd⟩)
        (hη_mean t.val t.property) (hη_mean d (hΔ_sub hd))
    have hdist : |t.val - d| ≤ Metric.diam Δ := by
      rw [← Real.dist_eq]
      exact Metric.dist_le_diam_of_mem ((Metric.isBounded_Icc 0 1).subset hΔ_sub) ht hd
    have hle_sup :=
        gaussianIncrementVar_le_supGaussianIncrementVar η P t.property (hΔ_sub hd) hdist hbdd
    rw [hvar, Real.sq_sqrt (supGaussianIncrementVar_nonneg η P Metric.diam_nonneg)]; exact hle_sup
  exact ⟨hY_gauss, hY_mean, hY_cont, hΔI_ne, hY_abs_bdd, hσ_bound⟩

/-- **Borell–TIS mean concentration for increments on subsets of `[0, 1]`**: for a centered
sample-continuous Gaussian process `η` on `[0, 1]`, any nonempty subset `Δ ⊆ [0, 1]`, and any base
point `d ∈ Δ`, the absolute increment supremum `M_Δ ω := sSup ((fun u ↦ |η u ω - η d ω|) '' Δ)`
is `P`-integrable and satisfies Borell–TIS concentration with variance parameter
`σ := Real.sqrt (supGaussianIncrementVar η P (Metric.diam Δ))`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_abs_subset_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |η u ω - η d ω|) '' Δ)
    let σ : ℝ := Real.sqrt (supGaussianIncrementVar η P (Metric.diam Δ))
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  intro M σ
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let ΔI : Set I := {t : I | t.val ∈ Δ}
  let Y : I → Ω → ℝ := fun t ω ↦ η t.val ω - η d ω
  obtain ⟨hY_gauss, hY_mean, hY_cont, hΔI_ne, hY_abs_bdd, hσ_bound⟩ :=
    increment_subset_Icc_setup hη_gauss hη_mean hη_cont hΔ_sub hd
  have hM_eq : M = fun ω ↦ sSup ((fun t : I ↦ |Y t ω|) '' ΔI) := by
    ext ω; dsimp [M, Y, ΔI]; congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨u, huΔ, hr⟩ ↦ ⟨u, hΔ_sub huΔ, huΔ, hr⟩, fun ⟨u, _, huΔ, hr⟩ ↦ ⟨u, huΔ, hr⟩⟩
  rw [hM_eq]
  exact hY_gauss.borell_tis_mean_sup_abs_of_separable hY_mean hY_cont hΔI_ne inferInstance
    hY_abs_bdd (Real.sqrt_nonneg _) hσ_bound

/-- **Borell–TIS mean concentration for signed increments on subsets of `[0, 1]`**: under the
hypotheses of `borell_tis_mean_sup_abs_subset_Icc`, `M⁺ ω := sSup ((fun u ↦ η u ω - η d ω) '' Δ)`
is `P`-integrable and satisfies Borell–TIS concentration with variance parameter
`σ := Real.sqrt (supGaussianIncrementVar η P (Metric.diam Δ))`. -/
theorem IsGaussianProcess.borell_tis_mean_sup_subset_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → Ω → ℝ}
    (hη_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P)
    (hη_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0)
    (hη_cont : ∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1))
    {Δ : Set ℝ} (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Δ) :
    let M : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ η u ω - η d ω) '' Δ)
    let σ : ℝ := Real.sqrt (supGaussianIncrementVar η P (Metric.diam Δ))
    Integrable M P ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | (∫ ω', M ω' ∂P) + σ * u < M ω} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (∀ {u : ℝ}, 0 ≤ u → P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} ≤ Real.exp (-u ^ 2 / 2)) := by
  intro M σ
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let ΔI : Set I := {t : I | t.val ∈ Δ}
  let Y : I → Ω → ℝ := fun t ω ↦ η t.val ω - η d ω
  obtain ⟨hY_gauss, hY_mean, hY_cont, hΔI_ne, hY_abs_bdd, hσ_bound⟩ :=
    increment_subset_Icc_setup hη_gauss hη_mean hη_cont hΔ_sub hd
  have hM_eq : M = fun ω ↦ sSup ((fun t : I ↦ Y t ω) '' ΔI) := by
    ext ω; dsimp [M, Y, ΔI]; congr 1; ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨u, huΔ, hr⟩ ↦ ⟨u, hΔ_sub huΔ, huΔ, hr⟩, fun ⟨u, _, huΔ, hr⟩ ↦ ⟨u, huΔ, hr⟩⟩
  rw [hM_eq]
  exact hY_gauss.borell_tis_mean_sup_of_separable hY_mean hY_cont hΔI_ne inferInstance
    hY_abs_bdd (Real.sqrt_nonneg _) hσ_bound

end SubsetConcentration

/-! ### 3. Symmetry and Mean–Median Bounds for Gaussian Suprema -/

section MeanMedianBounds

private lemma exists_dense_seq_of_separable {T : Type*} [TopologicalSpace T]
    {S : Set T} (hS_ne : S.Nonempty) (hS_sep : TopologicalSpace.SeparableSpace S) :
    ∃ (d : ℕ → T) (hd_mem : ∀ n, d n ∈ S),
      DenseRange (fun n : ℕ ↦ (⟨d n, hd_mem n⟩ : S)) := by
  obtain ⟨D, hD_count, hD_sub, hS_clos⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hxS⟩ := hS_ne
    have hx_cl := hS_clos hxS
    rw [_root_.mem_closure_iff] at hx_cl
    obtain ⟨y, _, hyD⟩ := hx_cl Set.univ isOpen_univ trivial
    exact ⟨y, hyD⟩
  obtain ⟨f, hf_range⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨f, fun n ↦ hD_sub (hf_range ▸ Set.mem_range_self n), ?_⟩
  rw [denseRange_iff_closure_range]
  ext ⟨x, hxS⟩
  simp only [Set.mem_univ, iff_true]
  rw [_root_.mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have hx_cl := hS_clos hxS
  rw [_root_.mem_closure_iff] at hx_cl
  obtain ⟨y, hyV, hyD⟩ := hx_cl V hV hxU
  rw [hf_range] at hyD
  obtain ⟨n, rfl⟩ := hyD
  exact ⟨⟨f n, hD_sub (hf_range ▸ Set.mem_range_self n)⟩, hyV, ⟨n, rfl⟩⟩

private lemma tendsto_finset_sup'_sSup {T : Type*} [TopologicalSpace T] [DecidableEq T]
    {S : Set T} (hS_ne : S.Nonempty) {d : ℕ → T} (hd_mem : ∀ n, d n ∈ S)
    (hd_dense : DenseRange (fun n ↦ (⟨d n, hd_mem n⟩ : S)))
    {f : T → ℝ} (hf_cont : ContinuousOn f S) (hf_bdd : BddAbove (f '' S)) :
    let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨d 0, Finset.mem_image_of_mem d (by simp)⟩
    Tendsto (fun n ↦ (F n).sup' (hF_ne n) f) atTop (𝓝 (sSup (f '' S))) := by
  intro F hF_ne
  have hF_sub : ∀ n, ↑(F n) ⊆ S := by
    intro n t ht; rw [Finset.mem_coe, Finset.mem_image] at ht
    obtain ⟨k, -, rfl⟩ := ht; exact hd_mem k
  have hMn_le : ∀ n, (F n).sup' (hF_ne n) f ≤ sSup (f '' S) := fun n ↦
    Finset.sup'_le (hF_ne n) _ fun t ht ↦ le_csSup hf_bdd ⟨t, hF_sub n ht, rfl⟩
  have hMn_mono : Monotone (fun n ↦ (F n).sup' (hF_ne n) f) := fun m _ hmn ↦
    Finset.sup'_mono f
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))) (hF_ne m)
  have hbdd_r : BddAbove (Set.range fun n ↦ (F n).sup' (hF_ne n) f) :=
    ⟨_, Set.forall_mem_range.mpr hMn_le⟩
  have hsup : (⨆ n, (F n).sup' (hF_ne n) f) = sSup (f '' S) := by
    refine le_antisymm (ciSup_le hMn_le) (csSup_le (hS_ne.image _) ?_)
    rintro _ ⟨t, htS, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hd_dense.exists_mem_open
      (isOpen_lt (continuous_const : Continuous fun _ : S ↦ f t - ε) hf_cont.domRestrict)
      ⟨⟨t, htS⟩, by simp [hε]⟩
    have hdn : f (d n) ≤ (F n).sup' (hF_ne n) f :=
      Finset.le_sup' f (Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    change f t - ε < f (d n) at hn
    linarith [le_ciSup hbdd_r n]
  rw [← hsup]
  exact tendsto_atTop_ciSup hMn_mono hbdd_r

private lemma continuous_finset_sup'_apply {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq :
        (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x; exact Finset.sup'_cons (H := hs) (f := fun i ↦ f i x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma finset_univ_sup'_subtype {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    have : Nonempty s := hs.to_subtype
    (Finset.univ.sup' Finset.univ_nonempty fun i : s ↦ f i.val) = s.sup' hs f := by
  have : Nonempty s := hs.to_subtype
  exact le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' f i.property)
    (Finset.sup'_le hs _ fun i hi ↦ Finset.le_sup' (fun j : s ↦ f j.val) (Finset.mem_univ ⟨i, hi⟩))

private def finsetUnivToEuclidean (ι : Type*) [Fintype ι] :
    (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] EuclideanSpace ℝ ι where
  toFun v := (WithLp.toLp 2 (fun i : ι ↦ v ⟨i, Finset.mem_univ i⟩) : EuclideanSpace ℝ ι)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  cont := by
    refine Continuous.comp ?_
      (continuous_pi fun i : ι ↦
        continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset ι)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous

private lemma ae_eq_zero_of_var_eq_zero
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX_gauss : IsGaussianProcess X P) {i : ι}
    (hmean : ∫ ω, X i ω ∂P = 0) (hvar : Var[X i; P] = 0) :
    X i =ᵐ[P] 0 := by
  have hlaw := (hX_gauss.hasGaussianLaw_eval i).map_eq_gaussianReal
  rw [hmean, hvar, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  rw [Filter.EventuallyEq, ae_iff]
  change P {ω | X i ω ≠ 0} = 0
  have hmap0 : P {ω | X i ω ≠ 0} = (P.map (X i)) {x | x ≠ 0} :=
    (Measure.map_apply_of_aemeasurable (hX_gauss.aemeasurable i)
      (measurableSet_singleton (0 : ℝ)).compl).symm
  rw [hmap0, hlaw]
  simp

/-- **Symmetry bound between absolute and signed Gaussian suprema**: if `X : T → Ω → ℝ` is a
centered sample-continuous Gaussian process on a nonempty compact subset `S ⊆ T` such that `0`
lies in the image `(fun t ↦ X t ω) '' S` for every `ω`, then
`𝔼[sup_{t ∈ S} |X t|] ≤ 2 * 𝔼[sup_{t ∈ S} X t]`. -/
theorem IsGaussianProcess.integral_sSup_abs_le_two_mul_integral_sSup
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (h0 : ∀ ω, (0 : ℝ) ∈ (fun t ↦ X t ω) '' S) :
    ∫ ω, sSup ((fun t ↦ |X t ω|) '' S) ∂P ≤ 2 * ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  have hvar_cont : ContinuousOn (fun t ↦ Var[X t; P]) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun t {t₀} ht_tend ↦ ?_
    have hdiag := tendsto_gaussianIncrementVar_of_seq hX_gauss hX_mean hX_cont
      (fun n ↦ (t n).property) t₀.property (continuous_subtypeVal.tendsto _ |>.comp ht_tend)
    let C₀ : ℝ := Var[X t₀.val; P]
    have hC₀_eq : C₀ = ∫ ω, X t₀.val ω ^ 2 ∂P := by
      dsimp [C₀]; rw [variance_eq_integral
          (hX_gauss.aemeasurable t₀.val), hX_mean t₀.val t₀.property]; simp
    have hgap : ∀ n, |Var[X (t n).val; P] - C₀| ≤
        gaussianIncrementVar X P (t n).val t₀.val +
          2 * √C₀ * √(gaussianIncrementVar X P (t n).val t₀.val) := by
      intro n
      have hD_lp : MemLp (fun ω ↦ X (t n).val ω - X t₀.val ω) 2 P :=
        (hX_gauss.hasGaussianLaw_fun_sub (s := (t n).val) (t := t₀.val)).memLp_two
      have hY₀_lp : MemLp (X t₀.val) 2 P := (hX_gauss.hasGaussianLaw_eval t₀.val).memLp_two
      have hvar_n : Var[X (t n).val; P] = ∫ ω, X (t n).val ω ^ 2 ∂P := by
        rw [variance_eq_integral (hX_gauss.aemeasurable (t n).val), hX_mean (t n).val
            (t n).property]; simp
      have hcomb : ∀ ω, (X (t n).val ω - X t₀.val ω) + X t₀.val ω = X (t n).val ω := fun ω ↦ by ring
      have hres : |(∫ ω, X (t n).val ω ^ 2 ∂P) - ∫ ω, X t₀.val ω ^ 2 ∂P| ≤
          (∫ ω, (X (t n).val ω - X t₀.val ω) ^ 2 ∂P) +
            2 * √(∫ ω, X t₀.val ω ^ 2 ∂P) * √(∫ ω, (X (t n).val ω - X t₀.val ω) ^ 2 ∂P) := by
        simpa only [hcomb] using abs_integral_sq_sub_integral_sq_le hD_lp hY₀_lp
      rw [gaussianIncrementVar_apply, hvar_n, hC₀_eq]
      exact hres
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdiag.add (((Real.continuous_sqrt.tendsto 0).comp hdiag).const_mul
        (2 * √C₀)))
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      (Filter.Eventually.of_forall fun n ↦ by simpa [Real.dist_eq] using hgap n)
  obtain ⟨V, hV⟩ := hS_comp.bddAbove_image hvar_cont
  let σ : ℝ := Real.sqrt (max V 0)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2 := fun t ht ↦ by
    rw [Real.sq_sqrt (le_max_right V 0)]; exact (hV ⟨t, ht, rfl⟩).trans (le_max_left V 0)
  let negX : T → Ω → ℝ := fun t ω ↦ -X t ω
  have hneg_gauss : IsGaussianProcess negX P :=
    hX_gauss.of_isGaussianProcess fun t ↦ ⟨{t},
      { toFun := fun x ↦ -x ⟨t, by simp⟩
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp }, fun _ ↦ rfl⟩
  have hneg_mean : ∀ t ∈ S, ∫ ω, negX t ω ∂P = 0 := fun t ht ↦ by
    dsimp [negX]; rw [integral_neg, hX_mean t ht, neg_zero]
  have hneg_cont : ∀ ω, ContinuousOn (fun t ↦ negX t ω) S := fun ω ↦ (hX_cont ω).neg
  have hneg_var : ∀ t ∈ S, Var[negX t; P] ≤ σ ^ 2 := fun t ht ↦ by
    change Var[-X t; P] ≤ σ ^ 2; rw [variance_neg]; exact hσ_bound t ht
  have hX_bdd : ∀ ω, BddAbove ((fun t ↦ |X t ω|) '' S) :=
    fun ω ↦ hS_comp.bddAbove_image (hX_cont ω).abs
  have hX_bdd_plus : ∀ ω, BddAbove ((fun t ↦ X t ω) '' S) := fun ω ↦ by
    obtain ⟨B, hB⟩ := hX_bdd ω
    exact ⟨B, by rintro _ ⟨t, htS, rfl⟩; exact (le_abs_self _).trans (hB ⟨t, htS, rfl⟩)⟩
  have hX_bdd_neg : ∀ ω, BddAbove ((fun t ↦ negX t ω) '' S) := fun ω ↦ by
    obtain ⟨B, hB⟩ := hX_bdd ω
    exact ⟨B, by rintro _ ⟨t, htS, rfl⟩; exact (neg_le_abs _).trans (hB ⟨t, htS, rfl⟩)⟩
  have hint_plus : Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) P :=
    (hX_gauss.borell_tis_mean_sup hX_mean hX_cont hS_ne hS_comp hσ_nonneg hσ_bound).1
  have hint_neg : Integrable (fun ω ↦ sSup ((fun t ↦ negX t ω) '' S)) P :=
    (hneg_gauss.borell_tis_mean_sup hneg_mean hneg_cont hS_ne hS_comp hσ_nonneg hneg_var).1
  have hpt : ∀ ω, sSup ((fun t ↦ |X t ω|) '' S) ≤
      sSup ((fun t ↦ X t ω) '' S) + sSup ((fun t ↦ negX t ω) '' S) := by
    intro ω
    have h0_plus : 0 ≤ sSup ((fun t ↦ X t ω) '' S) := le_csSup (hX_bdd_plus ω) (h0 ω)
    have h0_neg : 0 ≤ sSup ((fun t ↦ negX t ω) '' S) := by
      obtain ⟨d, hdS, hd0⟩ := h0 ω
      exact le_csSup (hX_bdd_neg ω) ⟨d, hdS, by simp [negX, hd0]⟩
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨t, htS, rfl⟩
    dsimp only
    have hle1 : X t ω ≤ sSup ((fun s ↦ X s ω) '' S) := le_csSup (hX_bdd_plus ω) ⟨t, htS, rfl⟩
    have hle2 : -X t ω ≤ sSup ((fun s ↦ negX s ω) '' S) :=
      le_csSup (hX_bdd_neg ω) ⟨t, htS, rfl⟩
    rcases le_total 0 (X t ω) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith
    · rw [abs_of_nonpos hneg]; linarith
  have hmean_eq : ∫ ω, sSup ((fun t ↦ negX t ω) '' S) ∂P =
      ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P := by
    obtain ⟨d, hd_mem, hd_dense⟩ := exists_dense_seq_of_separable hS_ne inferInstance
    let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image d
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ ⟨d 0, Finset.mem_image_of_mem d (by simp)⟩
    have hF_sub : ∀ n, ↑(F n) ⊆ S := by
      intro n t ht; rw [Finset.mem_coe, Finset.mem_image] at ht
      obtain ⟨k, -, rfl⟩ := ht; exact hd_mem k
    have hfin_int1 : ∀ n, Integrable (fun ω ↦ (F n).sup' (hF_ne n) (fun t ↦ X t ω)) P := by
      intro n
      have : Nonempty (F n) := (hF_ne n).to_subtype
      let X_fn : (F n) → Ω → ℝ := fun s ω ↦ X s.val ω
      have hX_fn_gauss : IsGaussianProcess X_fn P := hX_gauss.comp_right Subtype.val
      have hint_fn := (hX_fn_gauss.borell_tis_mean_finset_sup
        (fun s ↦ hX_mean s.val (hF_sub n s.property)) Finset.univ_nonempty hσ_nonneg
        (fun s _ ↦ hσ_bound s.val (hF_sub n s.property))).1
      have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun s : F n ↦ X_fn s ω)) =
          fun ω ↦ (F n).sup' (hF_ne n) (fun t ↦ X t ω) := by
        ext ω; exact finset_univ_sup'_subtype (F n) (hF_ne n) (fun t ↦ X t ω)
      rwa [heq] at hint_fn
    have hfin_int2 : ∀ n, Integrable (fun ω ↦ (F n).sup' (hF_ne n) (fun t ↦ negX t ω)) P := by
      intro n
      have : Nonempty (F n) := (hF_ne n).to_subtype
      let negX_fn : (F n) → Ω → ℝ := fun s ω ↦ negX s.val ω
      have hnegX_fn_gauss : IsGaussianProcess negX_fn P := hneg_gauss.comp_right Subtype.val
      have hint_fn := (hnegX_fn_gauss.borell_tis_mean_finset_sup
        (fun s ↦ hneg_mean s.val (hF_sub n s.property)) Finset.univ_nonempty hσ_nonneg
        (fun s _ ↦ hneg_var s.val (hF_sub n s.property))).1
      have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun s : F n ↦ negX_fn s ω)) =
          fun ω ↦ (F n).sup' (hF_ne n) (fun t ↦ negX t ω) := by
        ext ω; exact finset_univ_sup'_subtype (F n) (hF_ne n) (fun t ↦ negX t ω)
      rwa [heq] at hint_fn
    have hfin_eq : ∀ n,
        ∫ ω, (F n).sup' (hF_ne n) (fun t ↦ negX t ω) ∂P =
          ∫ ω, (F n).sup' (hF_ne n) (fun t ↦ X t ω) ∂P := by
      intro n
      have : Nonempty (F n) := (hF_ne n).to_subtype
      let X_fn : (F n) → Ω → ℝ := fun s ω ↦ X s.val ω
      let negX_fn : (F n) → Ω → ℝ := fun s ω ↦ negX s.val ω
      have hX_fn_gauss : IsGaussianProcess X_fn P := hX_gauss.comp_right Subtype.val
      have hnegX_fn_gauss : IsGaussianProcess negX_fn P := hneg_gauss.comp_right Subtype.val
      have hlaw1 := hX_fn_gauss.map_toLp_eq_multivariateGaussian (fun i : F n ↦ i)
      have hlaw2 := hnegX_fn_gauss.map_toLp_eq_multivariateGaussian (fun i : F n ↦ i)
      have hmean_fn_eq : (fun i : F n ↦ ∫ ω, negX_fn i ω ∂P) =
          fun i : F n ↦ ∫ ω, X_fn i ω ∂P := by
        ext i; dsimp [negX_fn, X_fn]
        rw [hneg_mean i.val (hF_sub n i.property), hX_mean i.val (hF_sub n i.property)]
      have hcov_eq : (Matrix.of fun i j : F n ↦ cov[negX_fn i, negX_fn j; P]) =
          Matrix.of fun i j : F n ↦ cov[X_fn i, X_fn j; P] := by
        ext i j; simp only [Matrix.of_apply, negX_fn, negX, X_fn]
        have hi : (fun ω ↦ -X i.val ω) = -X i.val := rfl
        have hj : (fun ω ↦ -X j.val ω) = -X j.val := rfl
        rw [hi, hj, covariance_neg_left, covariance_neg_right, neg_neg]
      rw [hmean_fn_eq, hcov_eq, ← hlaw1] at hlaw2
      let ψ : EuclideanSpace ℝ (F n) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty x
      have hψ_cont : Continuous ψ := continuous_finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (F n) →L[ℝ] ℝ).continuous
      let L := finsetUnivToEuclidean (F n)
      have hY1_aem : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : F n ↦ X_fn i ω)) P := by
        have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i : F n ↦ X_fn i ω)) =
            L ∘ (fun ω ↦ Finset.univ.restrict (X_fn · ω)) := by ext ω i; rfl
        rw [hcomp]
        exact L.measurable.comp_aemeasurable (hX_fn_gauss.hasGaussianLaw Finset.univ).aemeasurable
      have hY2_aem : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : F n ↦ negX_fn i ω)) P := by
        have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i : F n ↦ negX_fn i ω)) =
            L ∘ (fun ω ↦ Finset.univ.restrict (negX_fn · ω)) := by ext ω i; rfl
        rw [hcomp]
        exact L.measurable.comp_aemeasurable
          (hnegX_fn_gauss.hasGaussianLaw Finset.univ).aemeasurable
      have hsup1 : ∀ ω, (F n).sup' (hF_ne n) (fun t ↦ X t ω) =
          ψ (WithLp.toLp 2 (fun i : F n ↦ X_fn i ω)) := fun ω ↦
        (finset_univ_sup'_subtype (F n) (hF_ne n) (fun t ↦ X t ω)).symm
      have hsup2 : ∀ ω, (F n).sup' (hF_ne n) (fun t ↦ negX t ω) =
          ψ (WithLp.toLp 2 (fun i : F n ↦ negX_fn i ω)) := fun ω ↦
        (finset_univ_sup'_subtype (F n) (hF_ne n) (fun t ↦ negX t ω)).symm
      simp_rw [hsup1, hsup2]
      rw [← integral_map hY2_aem hψ_cont.aestronglyMeasurable,
        ← integral_map hY1_aem hψ_cont.aestronglyMeasurable, hlaw2]
    let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω|) '' S)
    have hM_int : Integrable M P :=
      (hX_gauss.borell_tis_mean_sup_abs hX_mean hX_cont hS_ne hS_comp hσ_nonneg hσ_bound).1
    have hbound1 : ∀ n ω, |(F n).sup' (hF_ne n) (fun t ↦ X t ω)| ≤ M ω := by
      intro n ω; rw [abs_le]; refine ⟨?_, ?_⟩
      · obtain ⟨t₀, ht₀⟩ := hF_ne n
        have habs : |X t₀ ω| ≤ M ω := le_csSup (hX_bdd ω) ⟨t₀, hF_sub n ht₀, rfl⟩
        exact (by linarith [(abs_le.mp habs).1] : -M ω ≤ X t₀ ω).trans
          (Finset.le_sup' (fun t ↦ X t ω) ht₀)
      · exact Finset.sup'_le (hF_ne n) _ fun t ht ↦
          (le_abs_self _).trans (le_csSup (hX_bdd ω) ⟨t, hF_sub n ht, rfl⟩)
    have hbound2 : ∀ n ω, |(F n).sup' (hF_ne n) (fun t ↦ negX t ω)| ≤ M ω := by
      intro n ω; rw [abs_le]; refine ⟨?_, ?_⟩
      · obtain ⟨t₀, ht₀⟩ := hF_ne n
        have habs : |X t₀ ω| ≤ M ω := le_csSup (hX_bdd ω) ⟨t₀, hF_sub n ht₀, rfl⟩
        have hle1 : -M ω ≤ negX t₀ ω := by dsimp [negX]; linarith [(abs_le.mp habs).2]
        exact hle1.trans (Finset.le_sup' (fun t ↦ negX t ω) ht₀)
      · exact Finset.sup'_le (hF_ne n) _ fun t ht ↦
          (neg_le_abs _).trans (le_csSup (hX_bdd ω) ⟨t, hF_sub n ht, rfl⟩)
    have htend1 : Tendsto (fun n ↦ ∫ ω, (F n).sup' (hF_ne n) (fun t ↦ X t ω) ∂P)
        atTop (𝓝 (∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P)) :=
      tendsto_integral_of_dominated_convergence M
        (fun n ↦ (hfin_int1 n).aestronglyMeasurable) hM_int
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using hbound1 n ω)
        (Filter.Eventually.of_forall fun ω ↦
          tendsto_finset_sup'_sSup hS_ne hd_mem hd_dense (hX_cont ω) (hX_bdd_plus ω))
    have htend2 : Tendsto (fun n ↦ ∫ ω, (F n).sup' (hF_ne n) (fun t ↦ negX t ω) ∂P)
        atTop (𝓝 (∫ ω, sSup ((fun t ↦ negX t ω) '' S) ∂P)) :=
      tendsto_integral_of_dominated_convergence M
        (fun n ↦ (hfin_int2 n).aestronglyMeasurable) hM_int
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using hbound2 n ω)
        (Filter.Eventually.of_forall fun ω ↦
          tendsto_finset_sup'_sSup hS_ne hd_mem hd_dense (hneg_cont ω) (hX_bdd_neg ω))
    simp_rw [hfin_eq] at htend2
    exact tendsto_nhds_unique htend2 htend1
  calc ∫ ω, sSup ((fun t ↦ |X t ω|) '' S) ∂P
      ≤ ∫ ω, (sSup ((fun t ↦ X t ω) '' S) + sSup ((fun t ↦ negX t ω) '' S)) ∂P :=
        integral_mono (hX_gauss.borell_tis_mean_sup_abs hX_mean hX_cont hS_ne hS_comp
          hσ_nonneg hσ_bound).1 (hint_plus.add hint_neg) hpt
    _ = (∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P) + ∫ ω, sSup ((fun t ↦ negX t ω) '' S) ∂P :=
        integral_add hint_plus hint_neg
    _ = 2 * ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P := by rw [hmean_eq]; ring

/-- **Mean–median upper bound for Gaussian suprema**: if `X : T → Ω → ℝ` is a centered
sample-continuous Gaussian process on a nonempty compact subset `S ⊆ T` with
`Var[X t; P] ≤ σ ^ 2` (`σ ≥ 0`), and `m` is a median of `M⁺ ω := sSup ((fun t ↦ X t ω) '' S)`, then
`𝔼[M⁺] ≤ m + σ * Real.sqrt (2 * Real.log 2)`. -/
theorem IsGaussianProcess.integral_sSup_le_median_add
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] {X : T → Ω → ℝ} {S : Set T}
    (hX_gauss : IsGaussianProcess X P)
    (hX_mean : ∀ t ∈ S, ∫ ω, X t ω ∂P = 0)
    (hX_cont : ∀ ω, ContinuousOn (fun t ↦ X t ω) S)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ_nonneg : 0 ≤ σ) (hσ_bound : ∀ t ∈ S, Var[X t; P] ≤ σ ^ 2)
    {m : ℝ} (hm : IsMedian P (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) m) :
    (∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂P) ≤ m + σ * Real.sqrt (2 * Real.log 2) := by
  let M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω) '' S)
  have hbt := hX_gauss.borell_tis_mean_sup hX_mean hX_cont hS_ne hS_comp hσ_nonneg hσ_bound
  rcases eq_or_lt_of_le hσ_nonneg with rfl | hσ_pos
  · have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
    obtain ⟨d, hd_mem, hd_dense⟩ := exists_dense_seq_of_separable hS_ne inferInstance
    have hae_n : ∀ n : ℕ, X (d n) =ᵐ[P] 0 := fun n ↦
      ae_eq_zero_of_var_eq_zero hX_gauss (hX_mean (d n) (hd_mem n))
        (le_antisymm (by simpa using hσ_bound (d n) (hd_mem n)) (variance_nonneg _ _))
    have hae_M : M =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr hae_n] with ω hω
      dsimp [M]
      refine le_antisymm ?_ ?_
      · refine csSup_le (hS_ne.image _) ?_
        rintro _ ⟨t, htS, rfl⟩
        by_contra hpos; push Not at hpos
        obtain ⟨n, hn⟩ := hd_dense.exists_mem_open
          (isOpen_lt continuous_const (hX_cont ω).domRestrict) ⟨⟨t, htS⟩, hpos⟩
        have h0n : X (d n) ω = 0 := hω n
        change 0 < X (d n) ω at hn; linarith
      · calc (0 : ℝ) = X (d 0) ω := (hω 0).symm
          _ ≤ sSup ((fun t ↦ X t ω) '' S) :=
              le_csSup (hS_comp.bddAbove_image (hX_cont ω)) ⟨d 0, hd_mem 0, rfl⟩
    have hm0 : m = 0 := hm.eq_zero_of_ae_eq_zero hae_M
    have hint0 : ∫ ω, M ω ∂P = 0 := by rw [integral_congr_ae hae_M]; simp
    rw [hm0, hint0]; simp
  · let c : ℝ := Real.sqrt (2 * Real.log 2)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let u : ℝ := c + ε / σ
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have hpos_eps : 0 < ε / σ := div_pos hε hσ_pos
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hexp_lt : Real.exp (-u ^ 2 / 2) < 1 / 2 := by
      have h2log : 2 * Real.log 2 < u ^ 2 := by
        have hsq : c ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
        have hu_def : u = c + ε / σ := rfl
        nlinarith
      calc Real.exp (-u ^ 2 / 2)
          < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have htail : P.real {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} < 1 / 2 :=
      (hbt.2.2 hu_pos.le).trans_lt hexp_lt
    have hinter : ({ω | M ω ≤ m} ∩ {ω | (∫ ω', M ω' ∂P) - σ * u ≤ M ω}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : {ω | M ω ≤ m} ⊆ {ω | M ω < (∫ ω', M ω' ∂P) - σ * u} := by
        intro ω hω; by_contra hnot_ge
        have hge : (∫ ω', M ω' ∂P) - σ * u ≤ M ω := le_of_not_gt hnot_ge
        have hmem : ω ∈ {ω | M ω ≤ m} ∩ {ω | (∫ ω', M ω' ∂P) - σ * u ≤ M ω} := ⟨hω, hge⟩
        rw [hemp] at hmem; exact hmem
      have hle := measureReal_mono hsub (measure_ne_top P _)
      linarith [((isMedian_iff P M m).mp hm).1]
    obtain ⟨ω, hω1, hω2⟩ := hinter
    simp only [Set.mem_ofPred_eq] at hω1 hω2
    have hσu : σ * u = σ * c + ε := by
      dsimp [u]; have hσ_ne : σ ≠ 0 := hσ_pos.ne'; field_simp
    linarith

end MeanMedianBounds

/-! ### 4. Continuous Gaussian Increment Witness -/

section Witness

/-- **Concrete continuous Gaussian increment witness**: on `(ℝ, gaussianReal 0 1)` with
`η t ω := t * ω`, `η` is a centered sample-continuous Gaussian process on `[0, 1]` whose
increment variance satisfies `gaussianIncrementVar η (gaussianReal 0 1) u v = (u - v) ^ 2` and
whose modulus of continuity satisfies `supGaussianIncrementVar η (gaussianReal 0 1) x * log (1 / x)
→ 0` as `x → 0⁺`. -/
theorem gaussianIncrementVar_continuous_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let η : ℝ → ℝ → ℝ := fun t ω ↦ t * ω
    IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η t) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η t ω ∂P = 0) ∧
      (∀ ω, ContinuousOn (fun t ↦ η t ω) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ u v, gaussianIncrementVar η P u v = (u - v) ^ 2) ∧
      Filter.Tendsto (fun x ↦ supGaussianIncrementVar η P x * Real.log (1 / x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  have hvar1 : ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [integral_id_gaussianReal] using hv
  have hvar_eq : ∀ u v, gaussianIncrementVar (fun t ω ↦ t * ω) (gaussianReal 0 1) u v =
      (u - v) ^ 2 := by
    intro u v
    rw [gaussianIncrementVar_apply]
    have heq : (fun ω : ℝ ↦ (u * ω - v * ω) ^ 2) = fun ω : ℝ ↦ (u - v) ^ 2 * ω ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul, hvar1, mul_one]
  refine ⟨?_, ?_, ?_, hvar_eq, ?_⟩
  · refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ (i.val : ℝ) • ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_fun L
  · intro t _
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro ω; exact (continuous_id.mul continuous_const).continuousOn
  · have hbound : ∀ {x : ℝ}, 0 ≤ x →
        supGaussianIncrementVar (fun t ω ↦ t * ω) (gaussianReal 0 1) x ≤ x ^ 2 := by
      intro x hx
      refine csSup_le ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, 0,
        Set.left_mem_Icc.mpr zero_le_one, by simpa using hx, by simp⟩ ?_
      rintro r ⟨u, -, v, -, huv, rfl⟩
      rw [hvar_eq, ← sq_abs (u - v)]
      exact sq_le_sq' (by linarith [abs_nonneg (u - v)]) huv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuous_id.continuousWithinAt.tendsto) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hlog : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)
      exact mul_nonneg (supGaussianIncrementVar_nonneg _ _ hx.1.le) hlog
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hlog : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le)
      have hlog_le : Real.log (1 / x) ≤ 1 / x :=
        (Real.log_le_sub_one_of_pos (one_div_pos.mpr hx.1)).trans (sub_le_self _ zero_le_one)
      have h1 := mul_le_mul_of_nonneg_right (hbound hx.1.le) hlog
      have h2 := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg x)
      have h3 : x ^ 2 * (1 / x) = x := by have hx0 : x ≠ 0 := hx.1.ne'; field_simp
      exact (h1.trans h2).trans_eq h3

end Witness

end ProbabilityTheory
