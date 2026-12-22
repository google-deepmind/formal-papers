module

public import PaperLib.Probability.VariationalSPDE.CylindricalGrid

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Probability.Process.TimeAverage

/-!
# Density of Elementary Cylindrical Integrands and Hilbert-Space Doob Maximal Bound

This module establishes two core ingredients for cylindrical stochastic calculus:
1. $L^2([0, T] \times \Omega; L_2(U, H))$ density of uniformly bounded, strictly-increasing-grid
   elementary cylindrical integrands (`ProbabilityTheory.exists_hsStepApprox_tendsto`).
2. Continuous-time Doob $L^2$ maximal inequality on `[0, T]` for Banach/Hilbert-valued continuous
   martingales (`ProbabilityTheory.memLp_and_integral_sq_sSup_norm_Iic_le`).

## Main declarations

* `ProbabilityTheory.hsStepApprox_isStronglyProgressiveOn`,
  `ProbabilityTheory.exists_hsStepApprox_tendsto`
* `ProbabilityTheory.martingale_comp_min_const`,
  `ProbabilityTheory.integral_norm_sq_eq_toReal_eLpNorm_sq`,
  `ProbabilityTheory.abs_sq_sub_sq_le_young`,
  `ProbabilityTheory.memLp_and_integral_sq_sSup_norm_Iic_le`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Density of bounded strictly-increasing-grid elementary cylindrical integrands -/

section StepApproxDensity

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

omit [CompleteSpace U] [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] in
/-- An elementary step approximant `hsStepApprox` with adapted coefficients is strongly
progressive on `[0, T]`. -/
theorem hsStepApprox_isStronglyProgressiveOn (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k))) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ hsStepApprox e F τ Ψ n (t : ℝ) ω) := by
  intro t _
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  change StronglyMeasurable[m] (fun p : Set.Iic t × Ω ↦ ∑ l ∈ Finset.range n,
    (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
      (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l p.2 (e k))) (p.1 : ℝ))
  refine Finset.stronglyMeasurable_fun_sum (Finset.range n) fun l hl ↦ ?_
  have hl' := Finset.mem_range.mp hl
  by_cases hle : τ l ≤ t
  · have hset : MeasurableSet[m]
        {p : Set.Iic t × Ω | (p.1 : ℝ) ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)} :=
      measurableSet_Ioc.preimage (NNReal.continuous_coe.measurable.comp
        (measurable_subtypeVal.comp measurable_fst))
    have hval : StronglyMeasurable[m]
        (fun p : Set.Iic t × Ω ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l p.2 (e k))) :=
      Finset.stronglyMeasurable_fun_sum F fun k hk ↦
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ U H
            (innerSL ℝ (e k))).continuous.comp_stronglyMeasurable
          ((hΨm l hl' k hk).mono (ℱ.mono hle))).comp_measurable measurable_snd
    have heq : (fun p : Set.Iic t × Ω ↦ (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
          (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l p.2 (e k))) (p.1 : ℝ)) =
        Set.indicator {p : Set.Iic t × Ω | (p.1 : ℝ) ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)}
          (fun p : Set.Iic t × Ω ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l p.2 (e k))) := by
      ext p
      by_cases hp : (p.1 : ℝ) ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte]
    rw [heq]
    exact hval.indicator hset
  · have hzero : (fun p : Set.Iic t × Ω ↦ (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
        (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l p.2 (e k))) (p.1 : ℝ)) = 0 := by
      ext p
      rw [Pi.zero_apply, Set.indicator_of_notMem
        (fun (hp : (p.1 : ℝ) ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)) ↦
          hle ((NNReal.coe_le_coe.mp hp.1.le).trans p.1.property))]
    rw [hzero]
    exact stronglyMeasurable_zero

omit [CompleteSpace U] [TopologicalSpace.SeparableSpace U] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] in
private lemma isStronglyProgressive_cutoff_inner {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ : IsStronglyProgressiveOn ℱ T Φ) (u : U) (v : H) :
    IsStronglyProgressive ℱ
      (fun s ω ↦ if s ≤ T then ⟪Φ s ω u, v⟫_ℝ else 0) := by
  intro t
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hmap : @Measurable (Set.Iic t × Ω) (Set.Iic (min t T) × Ω) m
      (Subtype.instMeasurableSpace.prod (ℱ (min t T)))
      (fun p ↦ (⟨min p.1.val T, min_le_min_right T p.1.property⟩, p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact ((measurable_subtypeVal.comp measurable_fst).min measurable_const).subtype_mk
    · exact measurable_snd.mono (MeasurableSpace.prod_mono le_rfl (ℱ.mono (min_le_left t T))) le_rfl
  have hbase : StronglyMeasurable[m]
      (fun p : Set.Iic t × Ω ↦ ⟪Φ (min p.1.val T) p.2 u, v⟫_ℝ) := by
    have hcomm : (fun p : Set.Iic t × Ω ↦ ⟪Φ (min p.1.val T) p.2 u, v⟫_ℝ) =
        fun p : Set.Iic t × Ω ↦ innerSL ℝ v (Φ (min p.1.val T) p.2 u) := by
      ext p; simp only [innerSL_apply_apply]; exact real_inner_comm _ _
    rw [hcomm]
    exact ((innerSL ℝ v).continuous.comp
      (ContinuousLinearMap.apply ℝ H u).continuous).comp_stronglyMeasurable
      ((hΦ (min t T) (min_le_right t T)).comp_measurable hmap)
  have hset : MeasurableSet[m] {p : Set.Iic t × Ω | p.1.val ≤ T} :=
    measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const
  have heq : (fun p : Set.Iic t × Ω ↦ if p.1.val ≤ T then ⟪Φ p.1.val p.2 u, v⟫_ℝ else 0) =
      Set.indicator {p : Set.Iic t × Ω | p.1.val ≤ T}
        (fun p : Set.Iic t × Ω ↦ ⟪Φ (min p.1.val T) p.2 u, v⟫_ℝ) := by
    ext p
    by_cases hp : p.1.val ≤ T
    · simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte, min_eq_left hp]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte]
  rw [heq]
  exact hbase.indicator hset

omit [TopologicalSpace.SeparableSpace U] [TopologicalSpace.SeparableSpace H] in
private lemma hilbertSchmidtNorm_sq_sub_truncOp {ιH : Type*}
    (e : HilbertBasis κ ℝ U) (b : HilbertBasis ιH ℝ H)
    (F : Finset κ) (G : Finset ιH) {L : U →L[ℝ] H} (hL : L.IsHilbertSchmidt) :
    (L - ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (∑ j ∈ G, ⟪L (e k), b j⟫_ℝ • b j)).hilbertSchmidtNorm
        ^ 2 =
      L.hilbertSchmidtNorm ^ 2 - ∑ k ∈ F, ∑ j ∈ G, ⟪L (e k), b j⟫_ℝ ^ 2 := by
  classical
  let P_FG : U →L[ℝ] H := ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (∑ j ∈ G, ⟪L (e k), b j⟫_ℝ • b j)
  have hP_hs : P_FG.IsHilbertSchmidt := isHilbertSchmidt_finiteRank e F _
  have hsub_hs : (L - P_FG).IsHilbertSchmidt := hL.sub hP_hs
  rw [← hsub_hs.tsum_norm_sq_apply e, ← hL.tsum_norm_sq_apply e]
  have hpt (k : κ) :
      ‖(L - P_FG) (e k)‖ ^ 2 =
        ‖L (e k)‖ ^ 2 - if k ∈ F then ∑ j ∈ G, ⟪L (e k), b j⟫_ℝ ^ 2 else 0 := by
    rw [sub_apply, finiteRank_apply_hilbertBasis]
    by_cases hk : k ∈ F
    · simp only [hk, ↓reduceIte]
      set x : H := L (e k)
      set y : H := ∑ j ∈ G, ⟪x, b j⟫_ℝ • b j
      have hxy : ⟪x, y⟫_ℝ = ∑ j ∈ G, ⟪x, b j⟫_ℝ ^ 2 := by
        simp only [y, inner_sum, inner_smul_right, sq]
      have hyy : ‖y‖ ^ 2 = ∑ j ∈ G, ⟪x, b j⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [y, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        have horth (i j : ιH) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
          orthonormal_iff_ite.mp b.orthonormal i j
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp_rw [horth]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (fun h ↦ absurd hj h)]
        simp [sq]
      rw [norm_sub_sq_real, hxy, hyy]; ring
    · simp [hk]
  simp_rw [hpt]
  have hsum_fin : Summable (fun k : κ ↦ if k ∈ F then ∑ j ∈ G, ⟪L (e k), b j⟫_ℝ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]
  have htsum_F : (∑' k : κ, if k ∈ F then ∑ j ∈ G, ⟪L (e k), b j⟫_ℝ ^ 2 else 0) =
      ∑ k ∈ F, ∑ j ∈ G, ⟪L (e k), b j⟫_ℝ ^ 2 := by
    rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  rw [Summable.tsum_sub (hL.summable_norm_sq_apply e) hsum_fin, htsum_F]

private lemma exists_hsStepApprox_lt [IsFiniteMeasure P]
    (e : HilbertBasis κ ℝ U) (T : ℝ≥0) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (F : Finset κ) (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (C : ℝ),
      τ 0 = 0 ∧ StrictMonoOn τ (Set.Iic n) ∧
      (∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k))) ∧
      (∀ i < n, ∀ k ∈ F, ∀ ω, ‖Ψ i ω (e k)‖ ≤ C) ∧
      (∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) ∧
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P < ε := by
  classical
  have : Countable κ := countable_of_hilbertBasis e
  obtain ⟨ιH, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable ιH := countable_of_hilbertBasis b
  obtain ⟨F_exh, hF_mono, hF_cov⟩ := exists_finset_exhaustion κ
  obtain ⟨G_exh, hG_mono, hG_cov⟩ := exists_finset_exhaustion ιH
  let truncOp (F : Finset κ) (G : Finset ιH) (L : U →L[ℝ] H) : U →L[ℝ] H :=
    ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (∑ j ∈ G, ⟪L (e k), b j⟫_ℝ • b j)
  have htrunc_tendsto (L : U →L[ℝ] H) (hL : L.IsHilbertSchmidt) :
      Tendsto (fun m ↦ (L - truncOp (F_exh m) (G_exh m) L).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hsumU : HasSum (fun k ↦ ‖L (e k)‖ ^ 2) (L.hilbertSchmidtNorm ^ 2) := by
      rw [← hL.tsum_norm_sq_apply e]; exact (hL.summable_norm_sq_apply e).hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsumU
    obtain ⟨F₀, hF₀⟩ := hsumU (δ / 2) (half_pos hδ)
    have hF₀_ge : L.hilbertSchmidtNorm ^ 2 - δ / 2 < ∑ k ∈ F₀, ‖L (e k)‖ ^ 2 := by
      have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hF₀ F₀ subset_rfl)
      linarith [h1.1]
    have hG_ex (k : κ) : ∃ Gk : Finset ιH,
        ‖L (e k)‖ ^ 2 - δ / (2 * ((F₀.card : ℝ) + 1)) < ∑ j ∈ Gk, ⟪L (e k), b j⟫_ℝ ^ 2 := by
      have hsumH : HasSum (fun j : ιH ↦ ⟪L (e k), b j⟫_ℝ ^ 2) (‖L (e k)‖ ^ 2) :=
        (b.hasSum_norm_inner_sq (L (e k))).congr_fun fun j ↦ by
          rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
      rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsumH
      have hpos : 0 < δ / (2 * ((F₀.card : ℝ) + 1)) := by positivity
      obtain ⟨Gk, hGk⟩ := hsumH _ hpos
      refine ⟨Gk, ?_⟩
      have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hGk Gk subset_rfl)
      linarith [h1.1]
    choose Gk hGk using hG_ex
    choose mF hmF using hF_cov
    choose mG hmG using hG_cov
    let M : ℕ := max (F₀.sup mF) (F₀.sup fun k ↦ (Gk k).sup mG)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _),
      hilbertSchmidtNorm_sq_sub_truncOp e b (F_exh m) (G_exh m) hL]
    have hFsub : F₀ ⊆ F_exh m := fun k hk ↦
      hF_mono ((Finset.le_sup (f := mF) hk).trans ((le_max_left _ _).trans hm)) (hmF k)
    have hGsub (k : κ) (hk : k ∈ F₀) : Gk k ⊆ G_exh m := fun j hj ↦
      hG_mono ((Finset.le_sup (f := mG) hj).trans
        ((Finset.le_sup (f := fun k ↦ (Gk k).sup mG) hk).trans ((le_max_right _ _).trans hm)))
        (hmG j)
    have hsum_ge : ∑ k ∈ F₀, ∑ j ∈ Gk k, ⟪L (e k), b j⟫_ℝ ^ 2 ≤
        ∑ k ∈ F_exh m, ∑ j ∈ G_exh m, ⟪L (e k), b j⟫_ℝ ^ 2 := by
      refine (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (hGsub k hk) fun _ _ _ ↦ sq_nonneg _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_low : ∑ k ∈ F₀, (‖L (e k)‖ ^ 2 - δ / (2 * ((F₀.card : ℝ) + 1))) ≤
        ∑ k ∈ F₀, ∑ j ∈ Gk k, ⟪L (e k), b j⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ (hGk k).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_low
    have hcard_le : (F₀.card : ℝ) * (δ / (2 * ((F₀.card : ℝ) + 1))) ≤ δ / 2 := by
      have hpos : (0 : ℝ) < (F₀.card : ℝ) + 1 := by positivity
      rw [show (F₀.card : ℝ) * (δ / (2 * ((F₀.card : ℝ) + 1))) =
        (δ / 2) * ((F₀.card : ℝ) / ((F₀.card : ℝ) + 1)) by field_simp]
      exact mul_le_of_le_one_right (half_pos hδ).le ((div_le_one hpos).mpr (by linarith))
    linarith
  have htrunc_prog (F : Finset κ) (G : Finset ιH) :
      IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ (Φ t ω - truncOp F G (Φ t ω)).hilbertSchmidtNorm ^ 2) := by
    have h1 := hs_norm_sq_isStronglyProgressiveOn e hΦ_prog hΦ_hs
    have h2 : IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ ∑ k ∈ F, ∑ j ∈ G, ⟪Φ t ω (e k), b j⟫_ℝ ^ 2) := fun t ht ↦
      Finset.stronglyMeasurable_fun_sum F fun k _ ↦
        Finset.stronglyMeasurable_fun_sum G fun j _ ↦ by
          have hcomm : (fun p : Set.Iic t × Ω ↦ ⟪Φ p.1 p.2 (e k), b j⟫_ℝ ^ 2) =
              fun p : Set.Iic t × Ω ↦ (innerSL ℝ (b j) (Φ p.1 p.2 (e k))) ^ 2 := by
            ext p; simp only [innerSL_apply_apply]; rw [real_inner_comm]
          rw [hcomm]
          exact ((continuous_pow 2).comp ((innerSL ℝ (b j)).continuous.comp
            (ContinuousLinearMap.apply ℝ H (e k)).continuous)).comp_stronglyMeasurable
            (hΦ_prog t ht)
    intro t ht
    have heq : (fun p : Set.Iic t × Ω ↦
          (Φ p.1 p.2 - truncOp F G (Φ p.1 p.2)).hilbertSchmidtNorm ^ 2) =
        fun p : Set.Iic t × Ω ↦ (Φ p.1 p.2).hilbertSchmidtNorm ^ 2 -
          ∑ k ∈ F, ∑ j ∈ G, ⟪Φ p.1 p.2 (e k), b j⟫_ℝ ^ 2 := by
      ext p; exact hilbertSchmidtNorm_sq_sub_truncOp e b F G (hΦ_hs p.1 (p.1.property.trans ht) p.2)
    rw [heq]
    exact (h1 t ht).sub (h2 t ht)
  have htrunc_le (F : Finset κ) (G : Finset ιH) (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (Φ t ω - truncOp F G (Φ t ω)).hilbertSchmidtNorm ^ 2 ≤ (Φ t ω).hilbertSchmidtNorm ^ 2 := by
    rw [hilbertSchmidtNorm_sq_sub_truncOp e b F G (hΦ_hs t ht ω)]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ F) ↦
      Finset.sum_nonneg fun j (_ : j ∈ G) ↦ sq_nonneg ⟪Φ t ω (e k), b j⟫_ℝ]
  have htrunc_L2 :
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - truncOp (F_exh m) (G_exh m) (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) := by
    have hinner_aesm (m : ℕ) (ω : Ω) :
        AEStronglyMeasurable (fun s : ℝ ↦
          (Φ s.toNNReal ω - truncOp (F_exh m) (G_exh m) (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
          (volume.restrict (Set.Icc (0 : ℝ) T)) := by
      have hsm := (htrunc_prog (F_exh m) (G_exh m)).stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))
      refine hsm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      dsimp only [Function.comp_apply, id_eq]
      exact Set.indicator_of_mem hs _
    have houter_aesm (m : ℕ) :
        AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
          (Φ s.toNNReal ω - truncOp (F_exh m) (G_exh m) (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
          P := by
      have hsm := (htrunc_prog (F_exh m) (G_exh m)).stronglyMeasurable_indicator_Icc
      have hprod_sm : StronglyMeasurable (Function.uncurry fun ω s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦
            (Φ s.toNNReal ω - truncOp (F_exh m) (G_exh m) (Φ s.toNNReal ω)).hilbertSchmidtNorm
              ^ 2) s) := hsm.comp_measurable measurable_swap
      refine (hprod_sm.integral_prod_right
        (ν := volume.restrict (Set.Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem hs _
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      houter_aesm hΦ_int (fun m ↦ hΦ_int_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        refine setIntegral_mono_on ?_ hω measurableSet_Icc fun s hs ↦
          htrunc_le (F_exh m) (G_exh m) s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
        exact hω.mono' (hinner_aesm m ω) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact htrunc_le (F_exh m) (G_exh m) s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω))
      (by
        filter_upwards [hΦ_int_ae] with ω hω
        simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
          (f := fun _ ↦ (0 : ℝ))
          (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (fun m ↦ hinner_aesm m ω) hω
          (fun m ↦ (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact htrunc_le (F_exh m) (G_exh m) s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact htrunc_tendsto (Φ s.toNNReal ω)
              (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)))
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htrunc_L2 (ε / 4) (by positivity))
  let F : Finset κ := F_exh m₀
  let G : Finset ιH := G_exh m₀
  have htrunc_small :
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P < ε / 4 := by
    have h1 := hm₀ m₀ le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        sq_nonneg _)] at h1
    exact h1
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have hμT_fin : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  have hμ_Ioc_eq : volume.restrict (Set.Ioc (0 : ℝ) T) = μT :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hΦ_prod_int : Integrable (fun q : ℝ × Ω ↦ (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2)
      (μT.prod P) := by
    have hsm : AEStronglyMeasurable
        (fun q : ℝ × Ω ↦ (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2) (μT.prod P) :=
      ((hs_norm_sq_isStronglyProgressiveOn e hΦ_prog hΦ_hs).stronglyMeasurable_indicator_Icc
        |>.aestronglyMeasurable).congr
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono fun q hq ↦
          Set.indicator_of_mem hq _)
    rw [integrable_prod_iff' hsm]
    refine ⟨hΦ_int_ae, hΦ_int.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
        (Real.norm_of_nonneg (sq_nonneg _)).symm)⟩
  let δ : ℝ := Real.sqrt (ε / (4 * ((F.card * G.card : ℕ) + 1 : ℝ)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have happrox_coord (p : κ × ιH) :
      ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (C : ℝ),
        τ 0 = 0 ∧ StrictMonoOn τ (Set.Iic n) ∧
        (∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) ∧
        (∀ i < n, ∀ ω, ‖a i ω‖ ≤ C) ∧
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
          (simpleHolding τ n a s.toNNReal ω - ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) ∂P <
          δ ^ 2 := by
    let f : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then ⟪Φ s ω (e p.1), b p.2⟫_ℝ else 0
    have hf_prog : IsStronglyProgressive ℱ f := isStronglyProgressive_cutoff_inner hΦ_prog _ _
    obtain ⟨g, hg_pred, hg_ae⟩ := hf_prog.exists_isStronglyPredictable_ae_prod P
    have hg_meas : Measurable (Function.uncurry g) :=
      (hg_pred.mono ℱ.predictable_le_prod).measurable
    have hmap_prod : Measure.map (Prod.map ((↑) : ℝ≥0 → ℝ) id) ((timeMeasure T).prod P) =
        μT.prod P := by
      rw [← Measure.map_prod_map _ _ NNReal.continuous_coe.measurable measurable_id,
        map_coe_timeMeasure, Measure.map_id, hμ_Ioc_eq]
    have hme_prod : MeasurableEmbedding (Prod.map ((↑) : ℝ≥0 → ℝ) (id : Ω → Ω)) :=
      NNReal.isClosedEmbedding_coe.measurableEmbedding.prodMap MeasurableEmbedding.id
    have hf_ae_g : (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) =ᵐ[μT.prod P]
        (fun q : ℝ × Ω ↦ ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ) := by
      have h1 := hμ_Ioc_eq ▸ hg_ae T
      filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
        with q hq1 hq2
      rw [hq1]; simp [f, Real.toNNReal_le_iff_le_coe.mpr hq2.2]
    have hg_sq_le (q : ℝ × Ω) (hq : q.1 ∈ Set.Icc (0 : ℝ) T) :
        ‖⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ‖ ^ 2 ≤
          (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2 := by
      have h1 : |⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ| ≤ ‖Φ q.1.toNNReal q.2 (e p.1)‖ := by
        simpa [b.orthonormal.1 p.2] using
          abs_real_inner_le_norm (Φ q.1.toNNReal q.2 (e p.1)) (b p.2)
      have h2 : ‖Φ q.1.toNNReal q.2 (e p.1)‖ ^ 2 ≤ (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2 := by
        have hhs := hΦ_hs q.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2) q.2
        rw [← hhs.tsum_norm_sq_apply e]
        exact (hhs.summable_norm_sq_apply e).le_tsum p.1 fun _ _ ↦ sq_nonneg _
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2
    have hg_memLp_real : MemLp (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) 2 (μT.prod P) := by
      have hg_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) (μT.prod P) := by
        have hsm_nn : Measurable (fun q : ℝ × Ω ↦ (q.1.toNNReal, q.2)) :=
          (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
        exact (hg_meas.comp hsm_nn).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hg_sm]
      refine hΦ_prod_int.mono' (hg_sm.norm.pow 2) ?_
      filter_upwards [hf_ae_g,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with q hq1 hq2
      rw [Real.norm_of_nonneg (sq_nonneg _), hq1]
      exact hg_sq_le q hq2
    have hg_memLp_time : MemLp (Function.uncurry g) 2 ((timeMeasure T).prod P) := by
      have hcomp : Function.uncurry g =
          (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) ∘ Prod.map ((↑) : ℝ≥0 → ℝ) id := by
        ext ⟨s, ω⟩; simp [Function.uncurry]
      rw [hcomp]
      have hlp := hg_memLp_real
      rw [← hmap_prod] at hlp
      exact hlp.comp_of_map hme_prod.measurable.aemeasurable
    obtain ⟨n, τ, a, C, hτ0, hτ, ha_sm, ha_bd, herr⟩ :=
      ℱ.exists_simpleHolding_eLpNorm_sub_lt_timeMeasure P T hg_pred hg_memLp_time
        (ENNReal.ofReal_pos.mpr hδ_pos)
    refine ⟨n, τ, a, C, hτ0, hτ, ha_sm, ha_bd, ?_⟩
    let h_real : ℝ × Ω → ℝ := fun q ↦ simpleHolding τ n a q.1.toNNReal q.2 - g q.1.toNNReal q.2
    have h_real_comp : (fun q : ℝ≥0 × Ω ↦ simpleHolding τ n a q.1 q.2 - g q.1 q.2) =
        h_real ∘ Prod.map ((↑) : ℝ≥0 → ℝ) id := by
      ext ⟨s, ω⟩; simp [h_real]
    have h_sm_real : AEStronglyMeasurable h_real (μT.prod P) := by
      have hpred := ((isStronglyPredictable_simpleHolding (ℱ := ℱ) ha_sm).mono
        ℱ.predictable_le_prod).measurable
      have hsm_nn : Measurable (fun q : ℝ × Ω ↦ (q.1.toNNReal, q.2)) :=
        (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
      exact ((hpred.sub hg_meas).comp hsm_nn).aestronglyMeasurable
    have heq_eLp : eLpNorm h_real 2 (μT.prod P) < ENNReal.ofReal δ := by
      rw [← hmap_prod, eLpNorm_map_measure (by rwa [hmap_prod]) hme_prod.measurable.aemeasurable,
        ← h_real_comp]
      exact herr
    have h_int_sq : Integrable (fun q : ℝ × Ω ↦ h_real q ^ 2) (μT.prod P) := by
      have hmem : MemLp h_real 2 (μT.prod P) :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (heq_eLp.trans ENNReal.ofReal_lt_top)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm h_sm_real).mp hmem
    have h_int_lt : ∫ q, h_real q ^ 2 ∂(μT.prod P) < δ ^ 2 := by
      have hof : ENNReal.ofReal (∫ q, h_real q ^ 2 ∂(μT.prod P)) < ENNReal.ofReal (δ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_int_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        have hl2 : eLpNorm h_real 2 (μT.prod P) ^ (2 : ℝ) =
            ∫⁻ q, ENNReal.ofReal (h_real q ^ 2) ∂(μT.prod P) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) h_sm_real]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
          refine lintegral_congr fun q ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
            sq_abs]
        rw [← hl2, ENNReal.ofReal_pow hδ_pos.le, ← ENNReal.rpow_two]
        exact ENNReal.rpow_lt_rpow heq_eLp (by norm_num)
      exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ_pos)).mp hof
    have hcongr : (fun q : ℝ × Ω ↦ (simpleHolding τ n a q.1.toNNReal q.2 -
        ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ) ^ 2) =ᵐ[μT.prod P] (fun q ↦ h_real q ^ 2) :=
      hf_ae_g.mono fun q hq ↦ by
        change g q.1.toNNReal q.2 = ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ at hq
        dsimp only [h_real]
        rw [hq]
    rw [← integral_prod_symm _ (h_int_sq.congr hcongr.symm), integral_congr_ae hcongr]
    exact h_int_lt
  choose nC τC aC CC hτC0 hτC haC_sm haC_bd haC_err using happrox_coord
  let d : Finset ℝ≥0 :=
    insert 0 (insert T ((F ×ˢ G).biUnion fun p ↦ (Finset.range (nC p + 1)).image (τC p)))
  have hd_ne : d.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨τ, -, hτ, -, himg, hτ0_min, -⟩ := d.exists_strictMonoOn_Iic_surj hd_ne
  have hτ0 : τ 0 = 0 := by
    rw [hτ0_min]
    exact le_antisymm (Finset.min'_le d 0 (Finset.mem_insert_self _ _)) zero_le
  let N : ℕ := d.card - 1
  have hsub (p : κ × ιH) (hp : p ∈ F ×ˢ G) (i : ℕ) (hi : i ≤ nC p) :
      ∃ l ≤ N, τ l = τC p i := by
    have hmem : τC p i ∈ τ '' Set.Iic N := by
      rw [himg]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem (τC p)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩)))
    obtain ⟨l, hl, heq⟩ := hmem
    exact ⟨l, hl, heq⟩
  let a' (p : κ × ιH) (l : ℕ) (ω : Ω) : ℝ :=
    ∑ i ∈ Finset.range (nC p),
      if τC p i ≤ τ l ∧ τ (l + 1) ≤ τC p (i + 1) then aC p i ω else 0
  let Ψ (l : ℕ) (ω : Ω) : U →L[ℝ] H :=
    ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (∑ j ∈ G, a' (k, j) l ω • b j)
  let C_tot : ℝ := ∑ p ∈ F ×ˢ G, max 0 (CC p)
  have ha'_eq (p : κ × ιH) (hp : p ∈ F ×ˢ G) (l : ℕ) (hl : l < N) (ω : Ω) :
      ‖a' p l ω‖ ≤ max 0 (CC p) := by
    have huniq : ∀ i₁ ∈ Finset.range (nC p), ∀ i₂ ∈ Finset.range (nC p),
        (τC p i₁ ≤ τ l ∧ τ (l + 1) ≤ τC p (i₁ + 1)) →
        (τC p i₂ ≤ τ l ∧ τ (l + 1) ≤ τC p (i₂ + 1)) → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ h1 h2
      by_contra hne
      have hlt_tau : τ l < τ (l + 1) := hτ hl.le (Nat.succ_le_of_lt hl) (Nat.lt_succ_self l)
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : τC p (i₁ + 1) ≤ τC p i₂ := (hτC p).monotoneOn
          (Nat.succ_le_of_lt (Finset.mem_range.mp hi₁)) (Finset.mem_range.mp hi₂).le
          (Nat.succ_le_of_lt h)
        exact hlt_tau.not_ge ((h1.2.trans hle).trans h2.1)
      · have hle : τC p (i₂ + 1) ≤ τC p i₁ := (hτC p).monotoneOn
          (Nat.succ_le_of_lt (Finset.mem_range.mp hi₂)) (Finset.mem_range.mp hi₁).le
          (Nat.succ_le_of_lt h)
        exact hlt_tau.not_ge ((h2.2.trans hle).trans h1.1)
    by_cases hex : ∃ i ∈ Finset.range (nC p), τC p i ≤ τ l ∧ τ (l + 1) ≤ τC p (i + 1)
    · obtain ⟨i₀, hi₀, hcond⟩ := hex
      have hsum : a' p l ω = aC p i₀ ω := by
        dsimp only [a']
        rw [Finset.sum_eq_single i₀
          (fun i hi hne ↦ by
            have hnot : ¬ (τC p i ≤ τ l ∧ τ (l + 1) ≤ τC p (i + 1)) :=
              fun hc ↦ hne (huniq i hi i₀ hi₀ hc hcond)
            simp [hnot])
          (fun h ↦ absurd hi₀ h)]
        simp [hcond]
      rw [hsum]
      exact (haC_bd p i₀ (Finset.mem_range.mp hi₀) ω).trans (le_max_right _ _)
    · push Not at hex
      have hsum : a' p l ω = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [show ¬ (τC p i ≤ τ l ∧ τ (l + 1) ≤ τC p (i + 1)) from fun h ↦
          (hex i hi h.1).not_ge h.2]
      rw [hsum, norm_zero]
      exact le_max_left _ _
  have hΨ_eval (l : ℕ) (ω : Ω) (k : κ) (hk : k ∈ F) :
      Ψ l ω (e k) = ∑ j ∈ G, a' (k, j) l ω • b j := by
    dsimp only [Ψ]
    rw [finiteRank_apply_hilbertBasis]
    simp [hk]
  have hΨ_sm (l : ℕ) (hl : l < N) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ l)] (fun ω ↦ Ψ l ω (e k)) := by
    simp_rw [hΨ_eval l _ k hk]
    refine Finset.stronglyMeasurable_fun_sum G fun j _ ↦ ?_
    refine (Finset.stronglyMeasurable_fun_sum (Finset.range (nC (k, j))) fun i hi ↦ ?_).smul
      stronglyMeasurable_const
    by_cases hcond : τC (k, j) i ≤ τ l ∧ τ (l + 1) ≤ τC (k, j) (i + 1)
    · simp only [hcond, and_self, ↓reduceIte]
      exact (haC_sm (k, j) i (Finset.mem_range.mp hi)).mono (ℱ.mono hcond.1)
    · simp only [hcond, ↓reduceIte]
      exact stronglyMeasurable_zero
  have hΨ_bd (l : ℕ) (hl : l < N) (k : κ) (hk : k ∈ F) (ω : Ω) : ‖Ψ l ω (e k)‖ ≤ C_tot := by
    rw [hΨ_eval l ω k hk]
    refine (norm_sum_le G _).trans ?_
    calc ∑ j ∈ G, ‖a' (k, j) l ω • b j‖
        = ∑ j ∈ G, ‖a' (k, j) l ω‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, b.orthonormal.1 j, mul_one]
      _ ≤ ∑ j ∈ G, max 0 (CC (k, j)) := Finset.sum_le_sum fun j hj ↦
          ha'_eq (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩) l hl ω
      _ ≤ ∑ p ∈ F ×ˢ G, max 0 (CC p) := by
          rw [Finset.sum_product]
          exact Finset.single_le_sum (f := fun k ↦ ∑ j ∈ G, max 0 (CC (k, j)))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) hk
  have hΨ_lp (l : ℕ) (hl : l < N) (k : κ) (hk : k ∈ F) : MemLp (fun ω ↦ Ψ l ω (e k)) 2 P :=
    MemLp.of_bound ((hΨ_sm l hl k hk).mono (ℱ.le _)).aestronglyMeasurable C_tot
      (Eventually.of_forall (hΨ_bd l hl k hk))
  have hstep_match (s : ℝ) (hs : 0 < s) (ω : Ω) (p : κ × ιH) (hp : p ∈ F ×ˢ G) :
      (∑ l ∈ Finset.range N, (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator (fun _ ↦ a' p l ω) s) =
        simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω := by
    have hdisj (l : ℕ) (hl : l < N) (hsl : s ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ))
        (i : ℕ) (hi : i < nC p) :
        (τC p i ≤ τ l ∧ τ (l + 1) ≤ τC p (i + 1)) ↔
          s.toNNReal ∈ Set.Ioc (τC p i) (τC p (i + 1)) := by
      have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
      obtain ⟨u, hu, hτu⟩ := hsub p hp i hi.le
      obtain ⟨v, hv, hτv⟩ := hsub p hp (i + 1) (Nat.succ_le_of_lt hi)
      rw [← hτu, ← hτv]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨NNReal.coe_lt_coe.mp
          (by rw [hs_eq]; exact (NNReal.coe_le_coe.mpr h1).trans_lt hsl.1),
          NNReal.coe_le_coe.mp (by rw [hs_eq]; exact hsl.2.trans (NNReal.coe_le_coe.mpr h2))⟩
      · rintro ⟨h1, h2⟩
        have h1' : (τ u : ℝ) < s := hs_eq ▸ NNReal.coe_lt_coe.mpr h1
        have h2' : s ≤ (τ v : ℝ) := hs_eq ▸ NNReal.coe_le_coe.mpr h2
        have hul : u ≤ l := by
          by_contra hlt
          have hlu : l + 1 ≤ u := by omega
          exact h1'.not_ge (hsl.2.trans (NNReal.coe_le_coe.mpr
            (hτ.monotoneOn (Nat.succ_le_of_lt hl) hu hlu)))
        have hlv : l + 1 ≤ v := by
          by_contra hlt
          have hvl : v ≤ l := by omega
          exact hsl.1.not_ge ((NNReal.coe_le_coe.mpr (hτ.monotoneOn hv hl.le hvl)).trans' h2')
        exact ⟨hτ.monotoneOn hu hl.le hul, hτ.monotoneOn (Nat.succ_le_of_lt hl) hv hlv⟩
    rw [simpleHolding_def]
    by_cases hmem : ∃ l ∈ Finset.range N, s ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)
    · obtain ⟨l₀, hl₀, hsl₀⟩ := hmem
      have hl₀' := Finset.mem_range.mp hl₀
      have huniq : ∀ l ∈ Finset.range N, l ≠ l₀ → s ∉ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ) :=
        fun l hl hne hsl ↦ by
          have hl' := Finset.mem_range.mp hl
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hsl₀.1.not_ge (hsl.2.trans (NNReal.coe_le_coe.mpr
              (hτ.monotoneOn (Nat.succ_le_of_lt hl') hl₀'.le (Nat.succ_le_of_lt hlt))))
          · exact hsl.1.not_ge (hsl₀.2.trans (NNReal.coe_le_coe.mpr
              (hτ.monotoneOn (Nat.succ_le_of_lt hl₀') hl'.le (Nat.succ_le_of_lt hlt))))
      rw [Finset.sum_eq_single l₀
        (fun l hl hne ↦ Set.indicator_of_notMem (huniq l hl hne) _)
        (fun h ↦ absurd hl₀ h), Set.indicator_of_mem hsl₀]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      by_cases hsi : s.toNNReal ∈ Set.Ioc (τC p i) (τC p (i + 1))
      · have hcond := (hdisj l₀ hl₀' hsl₀ i hi').mpr hsi
        simp only [Set.indicator_of_mem hsi, hcond, and_self, ↓reduceIte]
      · have hcond : ¬ (τC p i ≤ τ l₀ ∧ τ (l₀ + 1) ≤ τC p (i + 1)) :=
          mt (hdisj l₀ hl₀' hsl₀ i hi').mp hsi
        simp only [Set.indicator_of_notMem hsi, hcond, ↓reduceIte]
    · push Not at hmem
      rw [Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem (hmem l hl) _]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hsi ↦ ?_) _
      have hi' := Finset.mem_range.mp hi
      obtain ⟨u, hu, hτu⟩ := hsub p hp i hi'.le
      obtain ⟨v, hv, hτv⟩ := hsub p hp (i + 1) (Nat.succ_le_of_lt hi')
      rw [← hτu, ← hτv] at hsi
      have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
      have h0 : τ 0 ≤ τ u := hτ.monotoneOn (Nat.zero_le N) hu (Nat.zero_le u)
      have hN : τ v ≤ τ N := hτ.monotoneOn hv Set.self_mem_Iic hv
      have htot : s ∈ Set.Ioc (τ 0 : ℝ) (τ N : ℝ) :=
        ⟨(NNReal.coe_le_coe.mpr h0).trans_lt (hs_eq ▸ NNReal.coe_lt_coe.mpr hsi.1),
          (hs_eq ▸ NNReal.coe_le_coe.mpr hsi.2).trans (NNReal.coe_le_coe.mpr hN)⟩
      have hstep : ∀ m ≤ N, s ∈ Set.Ioc (τ 0 : ℝ) (τ m : ℝ) →
          ∃ l < m, s ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ) := by
        intro m
        induction m with
        | zero => intro _ h; exact absurd (h.1.trans_le h.2) (lt_irrefl _)
        | succ m ih =>
          intro hm hsm
          by_cases hle : s ≤ (τ m : ℝ)
          · obtain ⟨l, hlm, hl⟩ := ih (Nat.le_of_succ_le hm) ⟨hsm.1, hle⟩
            exact ⟨l, hlm.trans (Nat.lt_succ_self m), hl⟩
          · exact ⟨m, Nat.lt_succ_self m, lt_of_not_ge hle, hsm.2⟩
      obtain ⟨l, hl, hsl⟩ := hstep N le_rfl htot
      exact hmem l (Finset.mem_range.mpr hl) hsl
  have hdiff_trunc (s : ℝ) (hs : 0 < s) (ω : Ω) :
      (truncOp F G (Φ s.toNNReal ω) - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2 =
        ∑ p ∈ F ×ˢ G,
          (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
            ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2 := by
    let S := truncOp F G (Φ s.toNNReal ω) - hsStepApprox e F τ Ψ N s ω
    have hS_hs : S.IsHilbertSchmidt :=
      (isHilbertSchmidt_finiteRank e F _).sub (isHilbertSchmidt_hsStepApprox e F τ Ψ N s ω)
    have hS_eval (k : κ) : S (e k) = if k ∈ F then
        ∑ j ∈ G, (⟪Φ s.toNNReal ω (e k), b j⟫_ℝ -
          simpleHolding (τC (k, j)) (nC (k, j)) (aC (k, j)) s.toNNReal ω) • b j else 0 := by
      dsimp only [S, truncOp]
      rw [sub_apply, finiteRank_apply_hilbertBasis, hsStepApprox_def,
        FunLike.coe_sum, Finset.sum_apply]
      have hstep_k :
          (∑ l ∈ Finset.range N, ((Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
            (fun _ ↦ ∑ k' ∈ F, (innerSL ℝ (e k')).smulRight (Ψ l ω (e k'))) s) (e k)) =
            if k ∈ F then ∑ j ∈ G,
              simpleHolding (τC (k, j)) (nC (k, j)) (aC (k, j)) s.toNNReal ω • b j else 0 := by
        have hterm (l : ℕ) :
            ((Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
              (fun _ ↦ ∑ k' ∈ F, (innerSL ℝ (e k')).smulRight (Ψ l ω (e k'))) s) (e k) =
            if k ∈ F then ∑ j ∈ G,
              (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator (fun _ ↦ a' (k, j) l ω) s • b j
            else 0 := by
          by_cases hsl : s ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)
          · rw [Set.indicator_of_mem hsl, finiteRank_apply_hilbertBasis]
            by_cases hk : k ∈ F
            · simp only [hk, ↓reduceIte, hΨ_eval l ω k hk, Set.indicator_of_mem hsl]
            · simp [hk]
          · simp [Set.indicator_of_notMem hsl]
        simp_rw [hterm]
        by_cases hk : k ∈ F
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_smul, hstep_match s hs ω (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩)]
        · simp [hk]
      rw [hstep_k]
      by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte, ← Finset.sum_sub_distrib, ← sub_smul]
      · simp [hk]
    rw [← hS_hs.tsum_norm_sq_apply e,
      tsum_eq_sum (s := F) fun k hk ↦ by simp [hS_eval k, hk], Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hS_eval k]; simp only [hk, ↓reduceIte]
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have horth (i j : ιH) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [horth]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (fun h ↦ absurd hj h)]
    simp only [↓reduceIte, mul_one, RCLike.conj_to_real]
    ring
  refine ⟨N, F, τ, Ψ, C_tot, hτ0, hτ, hΨ_sm, hΨ_bd, hΨ_lp, ?_⟩
  have hstep_prog : IsStronglyProgressiveOn ℱ T
      (fun t ω ↦ hsStepApprox e F τ Ψ N (t : ℝ) ω) :=
    hsStepApprox_isStronglyProgressiveOn e T hΨ_sm
  have hdiff_prog := hs_norm_sq_isStronglyProgressiveOn e (hΦ_prog.sub hstep_prog)
    (fun t ht ω ↦ (hΦ_hs t ht ω).sub (isHilbertSchmidt_hsStepApprox e F τ Ψ N t ω))
  have hstep_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2) P := by
    simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e F (n := N) hτ.monotoneOn Ψ T]
    exact integrable_finsetSum (Finset.range N) fun l hl ↦
      (integrable_finsetSum F fun k hk ↦
        (hΨ_lp l (Finset.mem_range.mp hl) k hk).norm.integrable_sq).const_mul _
  have hstep_int_ae (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ (hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2)
        (Set.Icc 0 T) := by
    have hpt (s : ℝ) : (hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2 =
        ∑ l ∈ Finset.range N, (Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)).indicator
          (fun _ ↦ ∑ k ∈ F, ‖Ψ l ω (e k)‖ ^ 2) s := by
      by_cases hmem : ∃ l ∈ Finset.range N, s ∈ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ)
      · obtain ⟨l₀, hl₀, hsl₀⟩ := hmem
        have hl₀' := Finset.mem_range.mp hl₀
        have huniq : ∀ l ∈ Finset.range N, l ≠ l₀ → s ∉ Set.Ioc (τ l : ℝ) (τ (l + 1) : ℝ) :=
          fun l hl hne hsl ↦ by
            have hl' := Finset.mem_range.mp hl
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · exact hsl₀.1.not_ge (hsl.2.trans (NNReal.coe_le_coe.mpr
                (hτ.monotoneOn (Nat.succ_le_of_lt hl') hl₀'.le (Nat.succ_le_of_lt hlt))))
            · exact hsl.1.not_ge (hsl₀.2.trans (NNReal.coe_le_coe.mpr
                (hτ.monotoneOn (Nat.succ_le_of_lt hl₀') hl'.le (Nat.succ_le_of_lt hlt))))
        have hlhs : hsStepApprox e F τ Ψ N s ω =
            ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ l₀ ω (e k)) := by
          rw [hsStepApprox_def, Finset.sum_eq_single l₀
            (fun l hl hne ↦ Set.indicator_of_notMem (huniq l hl hne) _)
            (fun h ↦ absurd hl₀ h), Set.indicator_of_mem hsl₀]
        rw [hlhs, Finset.sum_eq_single l₀
          (fun l hl hne ↦ Set.indicator_of_notMem (huniq l hl hne) _)
          (fun h ↦ absurd hl₀ h), Set.indicator_of_mem hsl₀]
        have hhs := isHilbertSchmidt_finiteRank e F (fun k ↦ Ψ l₀ ω (e k))
        have hTe (k : κ) := finiteRank_apply_hilbertBasis e F (fun l ↦ Ψ l₀ ω (e l)) k
        rw [← hhs.tsum_norm_sq_apply e,
          tsum_eq_sum (s := F) fun k hk ↦ by simp [hTe k, hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hTe k, hk]
      · push Not at hmem
        have hlhs : hsStepApprox e F τ Ψ N s ω = 0 := by
          rw [hsStepApprox_def]
          exact Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem (hmem l hl) _
        rw [hlhs, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem (hmem l hl) _).symm
    simp_rw [hpt]
    exact integrable_finsetSum (Finset.range N) fun l _ ↦
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc
  have htri_pt (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (ω : Ω) :
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2 ≤
        2 * (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 +
        2 * ∑ p ∈ F ×ˢ G,
          (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
            ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2 := by
    have hsplit : Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω =
        (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)) -
        (-(truncOp F G (Φ s.toNNReal ω) - hsStepApprox e F τ Ψ N s ω)) := by abel
    rw [hsplit]
    have htrunc_hs : (truncOp F G (Φ s.toNNReal ω)).IsHilbertSchmidt :=
      isHilbertSchmidt_finiteRank e F _
    have h1 := hilbertSchmidtNorm_sq_sub_le_two_mul
      ((hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub htrunc_hs)
      ((htrunc_hs.sub (isHilbertSchmidt_hsStepApprox e F τ Ψ N s ω)).neg)
    have hneg : (-(truncOp F G (Φ s.toNNReal ω) - hsStepApprox e F τ Ψ N s ω)).hilbertSchmidtNorm =
        (truncOp F G (Φ s.toNNReal ω) - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm := by
      rw [← neg_one_smul ℝ, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
    rw [hneg, hdiff_trunc s hs.1 ω] at h1
    exact h1
  have hlhs_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
    filter_upwards [hΦ_int_ae] with ω hω
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2) μT := by
      have hsm_ind := hdiff_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))
      refine hsm_ind.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
      dsimp only [Function.comp_apply, id_eq]
      rw [Set.indicator_of_mem hs, hs_eq]
    refine ((hω.const_mul 2).add ((hstep_int_ae ω).const_mul 2)).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hilbertSchmidtNorm_sq_sub_le_two_mul
      (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      (isHilbertSchmidt_hsStepApprox e F τ Ψ N s ω)
  have hlhs_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2) P := by
    refine ((hΦ_int.const_mul 2).add (hstep_int.const_mul 2)).mono' ?_ ?_
    · have hprod_sm : StronglyMeasurable (Function.uncurry fun ω s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦
            (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2)
            s) :=
        hdiff_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
      refine (hprod_sm.integral_prod_right
        (ν := volume.restrict (Set.Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Set.indicator_of_mem hs, Real.coe_toNNReal s hs.1]
    · filter_upwards [hlhs_int_ae, hΦ_int_ae] with ω hω1 hω2
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hω2.const_mul 2) ((hstep_int_ae ω).const_mul 2)]
      exact setIntegral_mono_on hω1 ((hω2.const_mul 2).add ((hstep_int_ae ω).const_mul 2))
        measurableSet_Icc fun s hs ↦
          hilbertSchmidtNorm_sq_sub_le_two_mul
            (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
            (isHilbertSchmidt_hsStepApprox e F τ Ψ N s ω)
  have htr_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
    refine hΦ_int.mono' ?_ ?_
    · have hprod_sm : StronglyMeasurable (Function.uncurry fun ω s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦
            (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) s) :=
        (htrunc_prog F G).stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
      refine (hprod_sm.integral_prod_right
        (ν := volume.restrict (Set.Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem hs _
    · filter_upwards [hΦ_int_ae] with ω hω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦
          (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) μT :=
        ((htrunc_prog F G).stronglyMeasurable_indicator_Icc.comp_measurable
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            dsimp only [Function.comp_apply, id_eq]; exact Set.indicator_of_mem hs _)
      refine setIntegral_mono_on (hω.mono' hsm_s ((ae_restrict_mem measurableSet_Icc).mono
        fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact htrunc_le F G s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)) hω
        measurableSet_Icc fun s hs ↦
          htrunc_le F G s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hcoord_int (p : κ × ιH) :
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
          ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) P ∧
      ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
          ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) (Set.Icc 0 T) := by
    have hsm_p : AEStronglyMeasurable (fun q : ℝ × Ω ↦
        (simpleHolding (τC p) (nC p) (aC p) q.1.toNNReal q.2 -
          ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ) ^ 2) (μT.prod P) := by
      have ha_sm : AEStronglyMeasurable
          (fun q : ℝ × Ω ↦ simpleHolding (τC p) (nC p) (aC p) q.1.toNNReal q.2) (μT.prod P) :=
        (((isStronglyPredictable_simpleHolding (ℱ := ℱ) (haC_sm p)).mono
          ℱ.predictable_le_prod).measurable.comp
          ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
          |>.aestronglyMeasurable
      have hΦ_sm : AEStronglyMeasurable
          (fun q : ℝ × Ω ↦ ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ) (μT.prod P) := by
        have hsm_ind := ((innerSL ℝ (b p.2)).continuous.comp
          (ContinuousLinearMap.apply ℝ H (e p.1)).continuous).comp_stronglyMeasurable
          (hΦ_prog.stronglyMeasurable_indicator_Icc)
        refine hsm_ind.aestronglyMeasurable.congr
          ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
            fun q hq ↦ ?_)
        simp only [Function.comp_apply, Set.indicator_of_mem hq, innerSL_apply_apply]
        exact real_inner_comm _ _
      exact (ha_sm.sub hΦ_sm).pow 2
    have hbd_p : Integrable (fun q : ℝ × Ω ↦
        (simpleHolding (τC p) (nC p) (aC p) q.1.toNNReal q.2 -
          ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ) ^ 2) (μT.prod P) := by
      refine ((integrable_const (2 * (max 0 (CC p) * (nC p : ℝ)) ^ 2)).add
        (hΦ_prod_int.const_mul 2)).mono' hsm_p ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
        with q hq
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |simpleHolding (τC p) (nC p) (aC p) q.1.toNNReal q.2| ≤
          max 0 (CC p) * (nC p : ℝ) := by
        rw [simpleHolding_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ Finset.range (nC p),
              |(Set.Ioc (τC p i) (τC p (i + 1))).indicator (fun _ ↦ aC p i q.2) q.1.toNNReal|
            ≤ ∑ _ ∈ Finset.range (nC p), max 0 (CC p) := Finset.sum_le_sum fun i hi ↦ by
              by_cases hmem : q.1.toNNReal ∈ Set.Ioc (τC p i) (τC p (i + 1))
              · rw [Set.indicator_of_mem hmem]
                exact (haC_bd p i (Finset.mem_range.mp hi) q.2).trans (le_max_right _ _)
              · rw [Set.indicator_of_notMem hmem, abs_zero]; exact le_max_left _ _
          _ = max 0 (CC p) * (nC p : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      have h2 : |⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ| ^ 2 ≤
          (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2 := by
        have h2a : |⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ| ≤ ‖Φ q.1.toNNReal q.2 (e p.1)‖ := by
          simpa [b.orthonormal.1 p.2] using
            abs_real_inner_le_norm (Φ q.1.toNNReal q.2 (e p.1)) (b p.2)
        have hhs := hΦ_hs q.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2) q.2
        exact (pow_le_pow_left₀ (abs_nonneg _) h2a 2).trans
          (by rw [← hhs.tsum_norm_sq_apply e]
              exact (hhs.summable_norm_sq_apply e).le_tsum p.1 fun _ _ ↦ sq_nonneg _)
      have h1sq : simpleHolding (τC p) (nC p) (aC p) q.1.toNNReal q.2 ^ 2 ≤
          (max 0 (CC p) * (nC p : ℝ)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2sq : ⟪Φ q.1.toNNReal q.2 (e p.1), b p.2⟫_ℝ ^ 2 ≤
          (Φ q.1.toNNReal q.2).hilbertSchmidtNorm ^ 2 := by simpa [sq_abs] using h2
      have hsq : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x + y)]
      exact (hsq _ _).trans (by dsimp only [Pi.add_apply]; linarith)
    exact ⟨hbd_p.integral_prod_right, (integrable_prod_iff' hsm_p).mp hbd_p |>.1⟩
  have hmono_ae : ∀ᵐ ω ∂P,
      (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N s ω).hilbertSchmidtNorm ^ 2) ≤
      2 * (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) +
      2 * ∑ p ∈ F ×ˢ G, ∫ s in Set.Icc (0 : ℝ) T,
        (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
          ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2 := by
    have hall_coord : ∀ᵐ ω ∂P, ∀ p ∈ F ×ˢ G, IntegrableOn (fun s : ℝ ↦
        (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
          ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) (Set.Icc 0 T) :=
      (ae_ball_iff (F ×ˢ G).countable_toSet).mpr fun p _ ↦ (hcoord_int p).2
    filter_upwards [hlhs_int_ae, hΦ_int_ae, hall_coord] with ω hω1 hω2 hω3
    have htr_ω : IntegrableOn (fun s : ℝ ↦
        (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
      have hsm_s : AEStronglyMeasurable (fun s : ℝ ↦
          (Φ s.toNNReal ω - truncOp F G (Φ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) μT :=
        ((htrunc_prog F G).stronglyMeasurable_indicator_Icc.comp_measurable
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            dsimp only [Function.comp_apply, id_eq]; exact Set.indicator_of_mem hs _)
      exact hω2.mono' hsm_s ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact htrunc_le F G s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
    rw [← integral_finsetSum (F ×ˢ G) hω3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (htr_ω.const_mul 2) ((integrable_finsetSum (F ×ˢ G) hω3).const_mul 2)]
    refine integral_mono_ae hω1
      ((htr_ω.const_mul 2).add ((integrable_finsetSum (F ×ˢ G) hω3).const_mul 2)) ?_
    have hae_Ioc : ∀ᵐ s ∂μT, s ∈ Set.Ioc (0 : ℝ) T := by
      rw [← hμ_Ioc_eq]; exact ae_restrict_mem measurableSet_Ioc
    exact hae_Ioc.mono fun s hs ↦ htri_pt s hs ω
  have hsum_int : Integrable (fun ω ↦ 2 * ∑ p ∈ F ×ˢ G, ∫ s in Set.Icc (0 : ℝ) T,
      (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
        ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) P :=
    (integrable_finsetSum (F ×ˢ G) fun p _ ↦ (hcoord_int p).1).const_mul 2
  have hbound := integral_mono_ae hlhs_int ((htr_int.const_mul 2).add hsum_int) hmono_ae
  dsimp only [Pi.add_apply] at hbound
  rw [integral_add (htr_int.const_mul 2) hsum_int, integral_const_mul, integral_const_mul,
    integral_finsetSum (F ×ˢ G) fun p _ ↦ (hcoord_int p).1] at hbound
  have hsum_lt : ∑ p ∈ F ×ˢ G, ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (simpleHolding (τC p) (nC p) (aC p) s.toNNReal ω -
        ⟪Φ s.toNNReal ω (e p.1), b p.2⟫_ℝ) ^ 2) ∂P ≤ (F.card * G.card : ℕ) * δ ^ 2 := by
    calc ∑ p ∈ F ×ˢ G, _ ≤ ∑ _ ∈ F ×ˢ G, δ ^ 2 := Finset.sum_le_sum fun p _ ↦ (haC_err p).le
      _ = (F.card * G.card : ℕ) * δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  set M : ℝ := ((F.card * G.card : ℕ) : ℝ)
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hpos : 0 < M + 1 := by linarith
  have hδ_sq : δ ^ 2 = ε / (4 * (M + 1)) :=
    Real.sq_sqrt (div_nonneg hε.le (by linarith))
  have hcard_lt : M * δ ^ 2 < ε / 4 := by
    rw [hδ_sq]
    rw [show M * (ε / (4 * (M + 1))) = (ε / 4) * (M / (M + 1)) by field_simp]
    exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one hpos).mpr (by linarith))
  linarith

/-- **$L^2([0, T] \times \Omega; L_2(U, H))$ density of uniformly bounded strictly-increasing-grid
elementary cylindrical integrands** for any separable complete Hilbert spaces `U, H`. -/
theorem exists_hsStepApprox_tendsto [IsFiniteMeasure P]
    (e : HilbertBasis κ ℝ U) (T : ℝ≥0) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ (n : ℕ → ℕ) (F : ℕ → Finset κ) (τ : ℕ → ℕ → ℝ≥0) (Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)),
      (∀ m, τ m 0 = 0) ∧
      (∀ m, StrictMonoOn (τ m) (Set.Iic (n m))) ∧
      (∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k))) ∧
      (∀ m, ∃ C : ℝ, ∀ i < n m, ∀ k ∈ F m, ∀ ω, ‖Ψ m i ω (e k)‖ ≤ C) ∧
      (∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P) ∧
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) := by
  have hex (m : ℕ) := exists_hsStepApprox_lt e T hΦ_prog hΦ_hs hΦ_int_ae hΦ_int
    (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  choose n F τ Ψ C hτ0 hτ hΨm hΨbd hΨ₂ hlt using hex
  refine ⟨n, F, τ, Ψ, hτ0, hτ, hΨm, fun m ↦ ⟨C m, hΨbd m⟩, hΨ₂, ?_⟩
  refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    (fun m ↦ (hlt m).le) tendsto_one_div_add_atTop_nhds_zero_nat

end StepApproxDensity

/-! ### Hilbert-space Doob `L²` maximal inequality and helper utilities -/

section HilbertDoobMaximal

/-- Stopping a martingale at a deterministic horizon `T` via `t ↦ min t T` preserves the
martingale property. -/
theorem martingale_comp_min_const {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} (hM : Martingale M ℱ P) (T : ℝ≥0) :
    Martingale (fun t ω ↦ M (min t T) ω) ℱ P := by
  have heq : (fun t ω ↦ M (min t T) ω) = fun t ↦ M (min T t) := by
    ext t ω; rw [min_comm]
  rw [heq]
  exact hM.const_min T

/-- Exact identity between `∫ ‖f‖ ^ 2 ∂P` and `(eLpNorm f 2 P).toReal ^ 2` for `f ∈ L²(P)`. -/
theorem integral_norm_sq_eq_toReal_eLpNorm_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ^ 2 ∂P = (eLpNorm f 2 P).toReal ^ 2 :=
  MeasureTheory.integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable

/-- Elementary Young-style bound for the difference of squares of two nonnegative reals. -/
theorem abs_sq_sub_sq_le_young {a b d δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a - b| ≤ d)
    (hδ : 0 < δ) :
    |a ^ 2 - b ^ 2| ≤ δ * a ^ 2 + (1 + 1 / δ) * d ^ 2 := by
  have hd_nn : 0 ≤ d := (abs_nonneg _).trans hd
  have hba : b ≤ a + d := by linarith [(abs_le.mp hd).1]
  have hprod : |a ^ 2 - b ^ 2| ≤ d * (2 * a + d) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul hd (by linarith) (by linarith) hd_nn
  have hquad : 2 * a * d ≤ δ * a ^ 2 + (1 / δ) * d ^ 2 := by
    have h0 : 0 ≤ (δ * a - d) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    have hident : (δ * a - d) ^ 2 / δ = δ * a ^ 2 + (1 / δ) * d ^ 2 - 2 * a * d := by
      field_simp; ring
    linarith
  linarith

/-- **Banach/Hilbert-space continuous-time Doob `L²` maximal inequality** on `Set.Iic T`. -/
theorem memLp_and_integral_sq_sSup_norm_Iic_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E}
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T)) 2 P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T)) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P := by
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t :=
    hc.mono fun ω hω t _ ↦ hω.continuousAt.continuousWithinAt
  have hae_eq : (fun ω ↦ (⨆ t ≤ T, ‖M t ω‖ₑ).toReal) =ᵐ[P]
      fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T) := by
    filter_upwards [hc] with ω hω
    have hIic : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T) := (hIic.image hω.norm).bddAbove
    set S : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T)
    have hS_nn : 0 ≤ S :=
      (norm_nonneg (M T ω)).trans (le_csSup hbdd ⟨T, le_rfl, rfl⟩)
    have hle_ofReal : (⨆ t ≤ T, ‖M t ω‖ₑ) ≤ ENNReal.ofReal S :=
      iSup₂_le fun t ht ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)
    have hne_top : (⨆ t ≤ T, ‖M t ω‖ₑ) ≠ ⊤ := (hle_ofReal.trans_lt ENNReal.ofReal_lt_top).ne
    apply le_antisymm
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal).trans_eq
        (ENNReal.toReal_ofReal hS_nn)
    · refine csSup_le ⟨‖M T ω‖, T, le_rfl, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [← ENNReal.toReal_ofReal (norm_nonneg (M t ω)), ofReal_norm]
      exact ENNReal.toReal_mono hne_top (le_iSup₂_of_le t ht le_rfl)
  refine ⟨(hM.memLp_toReal_iSup_eNorm hrc (by norm_num) ENNReal.ofNat_ne_top hMT).ae_eq hae_eq, ?_⟩
  have hdoob := hM.integral_toReal_iSup_eNorm_rpow_le hrc (p := (2 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hMT)
  have hcongr : (fun ω ↦ (⨆ t ≤ T, ‖M t ω‖ₑ).toReal ^ (2 : ℝ)) =ᵐ[P]
      fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T)) ^ 2 :=
    hae_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [Real.rpow_two, hω]
  rw [integral_congr_ae hcongr] at hdoob
  simpa only [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_two] using hdoob

end HilbertDoobMaximal
end ProbabilityTheory
