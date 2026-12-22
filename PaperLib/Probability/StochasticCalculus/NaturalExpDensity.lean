module

public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Natural-Filtration $L^1$-Density of Brownian Exponential Martingales

This module proves that a uniformly bounded sequence of complex-valued random variables whose
integrals against finite-dimensional Brownian exponential test functions `exp(i ∑ η_j W_{t_j})`
converge up to horizon `T` automatically converge when tested against any event or bounded
measurable function in the natural filtration `Filtration.natural W hW_sm T`.

## Main declarations

* `ProbabilityTheory.tendsto_integral_mul_of_tendsto_integral_cexp_linearComb_natural`: convergence
  on arbitrary events `F ∈ Filtration.natural W hW_sm T`.
* `ProbabilityTheory.tendsto_integral_mul_bounded_of_tendsto_integral_cexp_linearComb_natural`:
  convergence against arbitrary bounded `Filtration.natural W hW_sm T`-strongly measurable
  multipliers.

## References

* David Nualart, Bhargobjyoti Saikia, *Error Distribution Of The Euler Approximation Scheme For
  Stochastic Volterra Integral Equations*, arXiv:2203.02460 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma measurable_box_prod_pi {k : ℕ} (b : Fin k → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin k) | ∀ j, x.ofLp j ≤ b j} := by
  have heq : {x : EuclideanSpace ℝ (Fin k) | ∀ j, x.ofLp j ≤ b j} =
      ⋂ j : Fin k, (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp j) ⁻¹' Set.Iic (b j) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Iic.preimage ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable

private lemma charFun_map_withDensity_inv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : Ω → ℝ} {c M : ℝ} (hc_pos : 0 < c) (hY_sm : AEStronglyMeasurable Y P)
    (hY_bdd : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ M) {k : ℕ} (U : Ω → EuclideanSpace ℝ (Fin k))
    (hU_m : Measurable U) (W_j : Ω → Fin k → ℝ) (hU_eq : ∀ ω j, (U ω).ofLp j = W_j ω j)
    (ξ : EuclideanSpace ℝ (Fin k)) :
    charFun ((ENNReal.ofReal c⁻¹ • P.withDensity (fun ω ↦ ENNReal.ofReal (Y ω))).map U) ξ =
      ((c⁻¹ : ℝ) : ℂ) * ∫ ω, (Y ω : ℂ) * Complex.exp
        (((∑ j : Fin k, ξ.ofLp j * W_j ω j : ℝ) : ℂ) * Complex.I) ∂P := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
      Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map hU_m.aemeasurable hcont.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), Complex.real_smul]
  congr 1
  rw [withDensity_congr_ae hY_sm.aemeasurable.ennreal_ofReal.ae_eq_mk]
  have hmk_lt : ∀ᵐ ω ∂P, hY_sm.aemeasurable.ennreal_ofReal.mk _ ω < ∞ := by
    filter_upwards [hY_sm.aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
    rw [← hω]; exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul
    hY_sm.aemeasurable.ennreal_ofReal.measurable_mk hmk_lt]
  refine integral_congr_ae ?_
  filter_upwards [hY_sm.aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
  rw [← hω, ENNReal.toReal_ofReal (hY_bdd ω).1, Complex.real_smul]
  congr 1
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hU_eq ω j, mul_comm]

private lemma abs_sub_box_integral_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {M : ℝ} (hY_int : Integrable Y P)
    (hY_bdd : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ M) {U : Ω → E} (hU_m : Measurable U)
    {box : Set E} (hbox : MeasurableSet box) {φ : E → ℝ} (hφ_m : Measurable φ)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    |∫ ω in U ⁻¹' box, Y ω ∂P - ∫ ω, Y ω * φ (U ω) ∂P| ≤
      M * ∫ ω, |φ (U ω) - box.indicator (fun _ ↦ (1 : ℝ)) (U ω)| ∂P := by
  have hint1 : Integrable ((U ⁻¹' box).indicator Y) P := hY_int.indicator (hU_m hbox)
  have hint2 : Integrable (fun ω ↦ Y ω * φ (U ω)) P :=
    hY_int.mul_bdd (hφ_m.comp hU_m).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hφ_bdd (U ω)).1]; exact (hφ_bdd (U ω)).2)
  have hdiff_int : Integrable (fun ω ↦ |φ (U ω) - box.indicator (fun _ ↦ (1 : ℝ)) (U ω)|) P :=
    (integrable_const (1 : ℝ)).mono' (continuous_abs.measurable.comp ((hφ_m.comp hU_m).sub
      ((measurable_const.indicator hbox).comp hU_m))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        have h1 := hφ_bdd (U ω)
        have h2 : 0 ≤ box.indicator (fun _ ↦ (1 : ℝ)) (U ω) ∧
            box.indicator (fun _ ↦ (1 : ℝ)) (U ω) ≤ 1 := by
          by_cases h : U ω ∈ box <;> simp [h]
        constructor <;> linarith)
  rw [← integral_indicator (hU_m hbox), ← integral_sub hint1 hint2, ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hint1.sub hint2).norm
    (hdiff_int.const_mul M) fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbind : (U ⁻¹' box).indicator Y ω - Y ω * φ (U ω) =
      Y ω * (box.indicator (fun _ ↦ (1 : ℝ)) (U ω) - φ (U ω)) := by
    by_cases h : U ω ∈ box <;> simp [Set.mem_preimage, h, mul_sub]
  rw [hbind, abs_mul, abs_of_nonneg (hY_bdd ω).1, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hY_bdd ω).2 (abs_nonneg _)

private lemma abs_tsum_tail_setIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {M : ℝ} (hY_int : Integrable Y P)
    (hY_bdd : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ M) {f : ℕ → Set Ω} (hf_m : ∀ m, MeasurableSet (f m))
    (hf_disj : Pairwise (Function.onFun Disjoint f))
    (hP_sum : Summable (fun m ↦ P.real (f m))) (K : ℕ) :
    |(∫ ω in ⋃ m, f m, Y ω ∂P) - ∑ m ∈ Finset.range K, ∫ ω in f m, Y ω ∂P| ≤
      M * ((∑' m, P.real (f m)) - ∑ m ∈ Finset.range K, P.real (f m)) := by
  have hsum := hasSum_integral_iUnion hf_m hf_disj hY_int.integrableOn
  have hterm_bdd (m : ℕ) : ∫ ω in f m, Y ω ∂P ≤ M * P.real (f m) := by
    calc ∫ ω in f m, Y ω ∂P ≤ ∫ ω in f m, M ∂P :=
          setIntegral_mono_on hY_int.integrableOn (integrable_const M).integrableOn
            (hf_m m) fun ω _ ↦ (hY_bdd ω).2
      _ = M * P.real (f m) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hterm_nn (m : ℕ) : 0 ≤ ∫ ω in f m, Y ω ∂P :=
    setIntegral_nonneg (hf_m m) fun ω _ ↦ (hY_bdd ω).1
  have htsum_eq : (∫ ω in ⋃ m, f m, Y ω ∂P) - ∑ m ∈ Finset.range K, ∫ ω in f m, Y ω ∂P =
      ∑' m, ∫ ω in f (m + K), Y ω ∂P := by
    have hs := hsum.summable.sum_add_tsum_nat_add K
    rw [← hsum.tsum_eq, ← hs, add_comm, add_sub_cancel_right]
  rw [htsum_eq, abs_of_nonneg (tsum_nonneg fun m ↦ hterm_nn (m + K))]
  calc ∑' m, ∫ ω in f (m + K), Y ω ∂P
      ≤ ∑' m, M * P.real (f (m + K)) :=
        Summable.tsum_le_tsum (fun m ↦ hterm_bdd (m + K))
          (hsum.summable.comp_injective (add_left_injective K))
          ((hP_sum.comp_injective (add_left_injective K)).const_smul M)
    _ = M * ∑' m, P.real (f (m + K)) := tsum_mul_left
    _ = M * ((∑' m, P.real (f m)) - ∑ m ∈ Finset.range K, P.real (f m)) := by
        congr 1; have hs := hP_sum.sum_add_tsum_nat_add K; rw [← hs, add_comm, add_sub_cancel_right]

private lemma tendsto_integral_mul_cexp_re_of_linearComb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW_sm : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0)
    {Y : ℕ → Ω → ℝ} {Y_lim : Ω → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hY_sm : ∀ n, AEStronglyMeasurable (Y n) P) (hY_lim_sm : AEStronglyMeasurable Y_lim P)
    (hY_bdd : ∀ n ω, 1 ≤ Y n ω ∧ Y n ω ≤ M) (hY_lim_bdd : ∀ ω, 1 ≤ Y_lim ω ∧ Y_lim ω ≤ M)
    (hexp : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, (Y n ω : ℂ) *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, (Y_lim ω : ℂ) *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P))) :
    ∀ F : Set Ω, MeasurableSet[Filtration.natural W hW_sm T] F →
      Tendsto (fun n ↦ ∫ ω in F, Y n ω ∂P) atTop (𝓝 (∫ ω in F, Y_lim ω ∂P)) := by
  have hmN_le : (Filtration.natural W hW_sm T) ≤ mΩ := (Filtration.natural W hW_sm).le T
  let c : ℕ → ℝ := fun n ↦ ∫ ω, Y n ω ∂P
  let c_lim : ℝ := ∫ ω, Y_lim ω ∂P
  have hY_int (n : ℕ) : Integrable (Y n) P :=
    Integrable.of_bound (hY_sm n) M (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hY_bdd n ω).1])]; exact (hY_bdd n ω).2)
  have hY_lim_int : Integrable Y_lim P :=
    Integrable.of_bound hY_lim_sm M (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hY_lim_bdd ω).1])]; exact (hY_lim_bdd ω).2)
  have hc_pos (n : ℕ) : 1 ≤ c n := by
    simpa using integral_mono (integrable_const (1 : ℝ)) (hY_int n) fun ω ↦ (hY_bdd n ω).1
  have hc_lim_pos : 1 ≤ c_lim := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hY_lim_int fun ω ↦ (hY_lim_bdd ω).1
  have hc_tend : Tendsto c atTop (𝓝 c_lim) := by
    have h0 := hexp 0 Fin.elim0 (fun j ↦ Fin.elim0 j) Fin.elim0
    simp only [Fin.sum_univ_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      integral_complex_ofReal] at h0
    exact (Complex.continuous_re.continuousAt.tendsto.comp h0).congr' (.of_forall fun _ ↦ rfl)
  let cylSet : Set (Set Ω) :=
    {S : Set Ω | ∃ (k : ℕ) (t : Fin k → ℝ≥0) (b : Fin k → ℝ),
      (∀ j, t j ≤ T) ∧ S = ⋂ j : Fin k, (fun ω ↦ W (t j) ω) ⁻¹' Set.Iic (b j)}
  have hcyl_pi : IsPiSystem cylSet := by
    rintro S₁ ⟨k₁, t₁, b₁, ht₁, rfl⟩ S₂ ⟨k₂, t₂, b₂, ht₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.append t₁ t₂, Fin.append b₁ b₂, fun j ↦ ?_, ?_⟩
    · exact Fin.addCases (fun j₁ ↦ by simpa only [Fin.append_left] using ht₁ j₁)
        (fun j₂ ↦ by simpa only [Fin.append_right] using ht₂ j₂) j
    · ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      refine ⟨fun ⟨h1, h2⟩ j ↦ Fin.addCases
          (fun j₁ ↦ by simpa only [Fin.append_left] using h1 j₁)
          (fun j₂ ↦ by simpa only [Fin.append_right] using h2 j₂) j,
        fun h ↦ ⟨fun j₁ ↦ by simpa only [Fin.append_left] using h (Fin.castAdd k₂ j₁),
          fun j₂ ↦ by simpa only [Fin.append_right] using h (Fin.natAdd k₁ j₂)⟩⟩
  have hcyl_gen : Filtration.natural W hW_sm T = MeasurableSpace.generateFrom cylSet := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [Filtration.natural_eq_comap]
      change MeasurableSpace.comap (fun ω (j : Set.Iic T) ↦ W j.val ω)
        (⨆ j : Set.Iic T, MeasurableSpace.comap (fun x ↦ x j) Real.measurableSpace) ≤
        MeasurableSpace.generateFrom cylSet
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun s ↦ ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_le_iff_le_map]
      intro A hA
      rw [(BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)] at hA
      change MeasurableSet[MeasurableSpace.generateFrom cylSet] ((W s.val) ⁻¹' A)
      induction A, hA using MeasurableSpace.generateFrom_induction with
      | hC u hu _ =>
        rcases hu with ⟨b, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨1, fun _ ↦ s.val, fun _ ↦ b, fun _ ↦ s.property, by ext ω; simp only [Set.mem_preimage,
            Set.mem_iInter, forall_const]⟩
      | empty => simp
      | compl u _ hu => simpa only [Set.preimage_compl] using hu.compl
      | iUnion f _ hf => simpa only [Set.preimage_iUnion] using MeasurableSet.iUnion hf
    · rintro S ⟨k, t, b, ht, rfl⟩
      exact MeasurableSet.iInter fun j ↦
        (le_iSup₂ (f := fun u (_ : u ≤ T) ↦ MeasurableSpace.comap (W u) Real.measurableSpace)
          (t j) (ht j)) _ ⟨Set.Iic (b j), measurableSet_Iic, rfl⟩
  have h_basic : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (b : Fin k → ℝ), (∀ j, t j ≤ T) →
      Tendsto (fun n ↦ ∫ ω in ⋂ j : Fin k, (fun ω ↦ W (t j) ω) ⁻¹' Set.Iic (b j), Y n ω ∂P)
        atTop (𝓝 (∫ ω in ⋂ j : Fin k, (fun ω ↦ W (t j) ω) ⁻¹' Set.Iic (b j), Y_lim ω ∂P)) := by
    intro k t b ht
    let U : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 fun j ↦ W (t j) ω
    have hU_m : Measurable U :=
      (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun j ↦ (hW_sm (t j)).measurable)
    let ν : ℕ → Measure Ω :=
      fun n ↦ ENNReal.ofReal (c n)⁻¹ • P.withDensity (fun ω ↦ ENNReal.ofReal (Y n ω))
    let ν_lim : Measure Ω :=
      ENNReal.ofReal (c_lim)⁻¹ • P.withDensity (fun ω ↦ ENNReal.ofReal (Y_lim ω))
    have hν_prob (n : ℕ) : IsProbabilityMeasure (ν n) := by
      refine ⟨?_⟩
      have hlt : 0 < c n := by linarith [hc_pos n]
      dsimp only [ν]
      rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hY_int n)
          (.of_forall fun ω ↦ by dsimp; linarith [(hY_bdd n ω).1]),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlt.le), inv_mul_cancel₀ hlt.ne', ENNReal.ofReal_one]
    have hν_lim_prob : IsProbabilityMeasure ν_lim := by
      refine ⟨?_⟩
      have hlt : 0 < c_lim := by linarith [hc_lim_pos]
      dsimp only [ν_lim]
      rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hY_lim_int
          (.of_forall fun ω ↦ by dsimp; linarith [(hY_lim_bdd ω).1]),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hlt.le), inv_mul_cancel₀ hlt.ne', ENNReal.ofReal_one]
    let μ : ℕ → Measure (EuclideanSpace ℝ (Fin k)) := fun n ↦ (ν n).map U
    let μ_lim : Measure (EuclideanSpace ℝ (Fin k)) := ν_lim.map U
    have hμ_prob (n : ℕ) : IsProbabilityMeasure (μ n) :=
      ⟨by dsimp only [μ]; rw [Measure.map_apply hU_m MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
    have hμ_lim_prob : IsProbabilityMeasure μ_lim :=
      ⟨by dsimp only [μ_lim]; rw [Measure.map_apply hU_m MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
    have hcf : ∀ ξ : EuclideanSpace ℝ (Fin k),
        Tendsto (fun n ↦ charFun (μ n) ξ) atTop (𝓝 (charFun μ_lim ξ)) := by
      intro ξ
      have hinter (n : ℕ) : charFun (μ n) ξ = (((c n)⁻¹ : ℝ) : ℂ) *
          ∫ ω, (Y n ω : ℂ) * Complex.exp
            (((∑ j : Fin k, ξ.ofLp j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P :=
        charFun_map_withDensity_inv (by linarith [hc_pos n]) (hY_sm n)
          (fun ω ↦ ⟨by linarith [(hY_bdd n ω).1], (hY_bdd n ω).2⟩) U hU_m
          (fun ω j ↦ W (t j) ω) (fun _ _ ↦ rfl) ξ
      have hinter_lim : charFun μ_lim ξ = (((c_lim)⁻¹ : ℝ) : ℂ) *
          ∫ ω, (Y_lim ω : ℂ) * Complex.exp
            (((∑ j : Fin k, ξ.ofLp j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P :=
        charFun_map_withDensity_inv (by linarith [hc_lim_pos]) hY_lim_sm
          (fun ω ↦ ⟨by linarith [(hY_lim_bdd ω).1], (hY_lim_bdd ω).2⟩) U hU_m
          (fun ω j ↦ W (t j) ω) (fun _ _ ↦ rfl) ξ
      simp_rw [hinter, hinter_lim]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hc_tend.inv₀ (by linarith [hc_lim_pos]))).mul (hexp k t ht fun j ↦ ξ.ofLp j)
    have hweak : Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop
        (𝓝 μ_lim.toProbabilityMeasure) := ProbabilityMeasure.tendsto_of_tendsto_charFun hcf
    let box : Set (EuclideanSpace ℝ (Fin k)) := {x | ∀ j, x.ofLp j ≤ b j}
    have hbox_meas : MeasurableSet box := measurable_box_prod_pi b
    have hUbox : U ⁻¹' box = ⋂ j : Fin k, (fun ω ↦ W (t j) ω) ⁻¹' Set.Iic (b j) := by
      ext ω; simp [box, U]
    rw [← hUbox]
    let φ (m : ℕ) : BoundedContinuousFunction (EuclideanSpace ℝ (Fin k)) ℝ :=
      { toFun := fun x ↦ ∏ j : Fin k, max (0 : ℝ) (min 1 (1 - ((m : ℝ) + 1) * (x.ofLp j - b j)))
        continuous_toFun := by
          have hterm (j : Fin k) : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
              max (0 : ℝ) (min 1 (1 - ((m : ℝ) + 1) * (x.ofLp j - b j)))) :=
            continuous_const.max (continuous_const.min (continuous_const.sub
              (continuous_const.mul (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).sub
                continuous_const))))
          classical
          change Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
            ∏ j ∈ (Finset.univ : Finset (Fin k)),
              max (0 : ℝ) (min 1 (1 - ((m : ℝ) + 1) * (x.ofLp j - b j))))
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert j s hj ih => simp_rw [Finset.prod_insert hj]; exact (hterm j).mul ih
        map_bounded' := ⟨1, fun x y ↦ by
          have h01 (z : EuclideanSpace ℝ (Fin k)) :
              0 ≤ ∏ j : Fin k, max (0 : ℝ) (min 1 (1 - ((m : ℝ) + 1) * (z.ofLp j - b j))) ∧
              ∏ j : Fin k, max (0 : ℝ) (min 1 (1 - ((m : ℝ) + 1) * (z.ofLp j - b j))) ≤ 1 :=
            ⟨Finset.prod_nonneg fun _ _ ↦ le_max_left _ _,
              Finset.prod_le_one₀ (fun _ _ ↦ le_max_left _ _)
                fun _ _ ↦ max_le zero_le_one (min_le_left _ _)⟩
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [h01 x, h01 y]⟩ }
    have hφ_bdd (m : ℕ) (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ φ m x ∧ φ m x ≤ 1 := by
      simp only [φ, BoundedContinuousFunction.coe_mk]
      exact ⟨Finset.prod_nonneg fun _ _ ↦ le_max_left _ _,
        Finset.prod_le_one₀ (fun _ _ ↦ le_max_left _ _)
          fun _ _ ↦ max_le zero_le_one (min_le_left _ _)⟩
    have hφ_tend (x : EuclideanSpace ℝ (Fin k)) :
        Tendsto (fun m ↦ φ m x) atTop (𝓝 (box.indicator (fun _ ↦ (1 : ℝ)) x)) := by
      by_cases hx : x ∈ box
      · rw [Set.indicator_of_mem hx]
        refine tendsto_const_nhds.congr fun m ↦ ?_
        simp only [φ, BoundedContinuousFunction.coe_mk]; symm
        exact Finset.prod_eq_one fun j _ ↦ by
          have hm1 : 1 ≤ 1 - ((m : ℝ) + 1) * (x.ofLp j - b j) := by
            have : ((m : ℝ) + 1) * (x.ofLp j - b j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hx j))
            linarith
          rw [min_eq_left hm1, max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem hx]
        simp only [box, Set.mem_ofPred_eq, not_forall, not_le] at hx
        obtain ⟨j₀, hj₀⟩ := hx
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (x.ofLp j₀ - b j₀))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        simp only [φ, BoundedContinuousFunction.coe_mk]
        refine (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_).symm
        have hm1 : 1 - ((m : ℝ) + 1) * (x.ofLp j₀ - b j₀) ≤ 0 := by
          have hpos : 0 < x.ofLp j₀ - b j₀ := sub_pos.mpr hj₀
          have : 1 ≤ (m : ℝ) * (x.ofLp j₀ - b j₀) := by
            nlinarith [(div_le_iff₀ hpos).mp (hN.trans (Nat.cast_le.mpr hm))]
          nlinarith
        rw [min_eq_right (hm1.trans zero_le_one), max_eq_left hm1]
    have hφ_int_m (m : ℕ) :
        Tendsto (fun n ↦ ∫ ω, Y n ω * φ m (U ω) ∂P) atTop
          (𝓝 (∫ ω, Y_lim ω * φ m (U ω) ∂P)) := by
      have hweak_m := ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
        hweak) (φ m)
      have hrew (n : ℕ) : ∫ x, φ m x ∂((μ n).toProbabilityMeasure : Measure _) =
          (c n)⁻¹ * ∫ ω, Y n ω * φ m (U ω) ∂P := by
        rw [Measure.coe_toProbabilityMeasure]
        dsimp only [μ, ν]
        rw [integral_map hU_m.aemeasurable (φ m).continuous.aestronglyMeasurable,
          integral_smul_measure, ENNReal.toReal_ofReal
            (inv_nonneg.mpr (by linarith [hc_pos n] : 0 ≤ c n)), smul_eq_mul]
        congr 1
        rw [withDensity_congr_ae (hY_sm n).aemeasurable.ennreal_ofReal.ae_eq_mk]
        have hmk_lt : ∀ᵐ ω ∂P, (hY_sm n).aemeasurable.ennreal_ofReal.mk _ ω < ∞ := by
          filter_upwards [(hY_sm n).aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
          rw [← hω]; exact ENNReal.ofReal_lt_top
        rw [integral_withDensity_eq_integral_toReal_smul
          (hY_sm n).aemeasurable.ennreal_ofReal.measurable_mk hmk_lt]
        refine integral_congr_ae ?_
        filter_upwards [(hY_sm n).aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
        rw [← hω, ENNReal.toReal_ofReal (by linarith [(hY_bdd n ω).1]), smul_eq_mul]
      have hrew_lim : ∫ x, φ m x ∂(μ_lim.toProbabilityMeasure : Measure _) =
          (c_lim)⁻¹ * ∫ ω, Y_lim ω * φ m (U ω) ∂P := by
        rw [Measure.coe_toProbabilityMeasure]
        dsimp only [μ_lim, ν_lim]
        rw [integral_map hU_m.aemeasurable (φ m).continuous.aestronglyMeasurable,
          integral_smul_measure, ENNReal.toReal_ofReal
            (inv_nonneg.mpr (by linarith [hc_lim_pos] : 0 ≤ c_lim)), smul_eq_mul]
        congr 1
        rw [withDensity_congr_ae hY_lim_sm.aemeasurable.ennreal_ofReal.ae_eq_mk]
        have hmk_lt : ∀ᵐ ω ∂P, hY_lim_sm.aemeasurable.ennreal_ofReal.mk _ ω < ∞ := by
          filter_upwards [hY_lim_sm.aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
          rw [← hω]; exact ENNReal.ofReal_lt_top
        rw [integral_withDensity_eq_integral_toReal_smul
          hY_lim_sm.aemeasurable.ennreal_ofReal.measurable_mk hmk_lt]
        refine integral_congr_ae ?_
        filter_upwards [hY_lim_sm.aemeasurable.ennreal_ofReal.ae_eq_mk] with ω hω
        rw [← hω, ENNReal.toReal_ofReal (by linarith [(hY_lim_bdd ω).1]), smul_eq_mul]
      simp_rw [hrew, hrew_lim] at hweak_m
      have hprod := hc_tend.mul hweak_m
      have hne_lim : c_lim ≠ 0 := by linarith [hc_lim_pos]
      rw [mul_inv_cancel_left₀ hne_lim] at hprod
      exact hprod.congr fun n ↦ by
        have hne : c n ≠ 0 := by linarith [hc_pos n]
        exact mul_inv_cancel_left₀ hne _
    have herr_lim : Tendsto (fun m ↦ ∫ ω, |φ m (U ω) - box.indicator (fun _ ↦ (1 : ℝ)) (U ω)| ∂P)
        atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (continuous_abs.measurable.comp (((φ m).continuous.measurable.comp hU_m).sub
          ((measurable_const.indicator hbox_meas).comp hU_m))).aestronglyMeasurable)
        (integrable_const 1) (fun m ↦ .of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
          have h1 := hφ_bdd m (U ω)
          have h2 : 0 ≤ box.indicator (fun _ ↦ (1 : ℝ)) (U ω) ∧
              box.indicator (fun _ ↦ (1 : ℝ)) (U ω) ≤ 1 := by
            by_cases h : U ω ∈ box <;> simp [h]
          constructor <;> linarith)
        (.of_forall fun ω ↦ by
          simpa only [sub_self, abs_zero] using
            ((hφ_tend (U ω)).sub (tendsto_const_nhds (x := box.indicator (fun _ ↦ (1 : ℝ))
              (U ω)))).abs)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp herr_lim (ε / (3 * M)) (by positivity)).exists
    have hm_bound : M * ∫ ω, |φ m (U ω) - box.indicator (fun _ ↦ (1 : ℝ)) (U ω)| ∂P < ε / 3 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hm
      calc M * ∫ ω, |φ m (U ω) - box.indicator (fun _ ↦ (1 : ℝ)) (U ω)| ∂P
          < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hm (by linarith)
        _ = ε / 3 := by have hM0 : M ≠ 0 := by linarith
                        field_simp [hM0]
    filter_upwards [Metric.tendsto_nhds.mp (hφ_int_m m) (ε / 3) (by positivity)] with n hn
    have hdiff_n := abs_sub_box_integral_le (hY_int n)
      (fun ω ↦ ⟨by linarith [(hY_bdd n ω).1], (hY_bdd n ω).2⟩)
      hU_m hbox_meas (φ m).continuous.measurable (hφ_bdd m)
    have hdiff_lim := abs_sub_box_integral_le hY_lim_int
      (fun ω ↦ ⟨by linarith [(hY_lim_bdd ω).1], (hY_lim_bdd ω).2⟩)
      hU_m hbox_meas (φ m).continuous.measurable (hφ_bdd m)
    rw [abs_sub_comm] at hdiff_lim
    rw [Real.dist_eq] at hn ⊢
    linarith [abs_sub_le (∫ ω in U ⁻¹' box, Y n ω ∂P) (∫ ω, Y n ω * φ m (U ω) ∂P)
        (∫ ω in U ⁻¹' box, Y_lim ω ∂P),
      abs_sub_le (∫ ω, Y n ω * φ m (U ω) ∂P) (∫ ω, Y_lim ω * φ m (U ω) ∂P)
        (∫ ω in U ⁻¹' box, Y_lim ω ∂P)]
  intro F hF
  induction F, hF using MeasurableSpace.induction_on_inter hcyl_gen hcyl_pi with
  | empty => simp
  | basic s hs => rcases hs with ⟨k, t, b, ht, rfl⟩; exact h_basic k t b ht
  | compl s hs_m ih =>
    have hs_amb : MeasurableSet s := hmN_le s hs_m
    simp_rw [setIntegral_compl hs_amb (hY_int _), setIntegral_compl hs_amb hY_lim_int]
    exact hc_tend.sub ih
  | iUnion f hf_disj hf_m ih =>
    have hf_amb (m : ℕ) : MeasurableSet (f m) := hmN_le (f m) (hf_m m)
    have hP_sum : Summable (fun m ↦ P.real (f m)) := by
      have hm_le : (∑' m, P (f m)) ≤ 1 := by
        rw [← measure_iUnion hf_disj hf_amb]; exact prob_le_one
      simpa only [Measure.real_def] using
        ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hm_le)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hP_sum.hasSum.tendsto_sum_nat
      (ε / (3 * M)) (by positivity)).exists
    have htail_bound : M * ((∑' m, P.real (f m)) - ∑ m ∈ Finset.range K, P.real (f m)) < ε / 3 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hP_sum.sum_le_tsum (Finset.range K) fun _ _ ↦ measureReal_nonneg))] at hK
      calc M * ((∑' m, P.real (f m)) - ∑ m ∈ Finset.range K, P.real (f m))
          < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hK (by linarith)
        _ = ε / 3 := by have hM0 : M ≠ 0 := by linarith
                        field_simp [hM0]
    have hfin_tend : Tendsto (fun n ↦ ∑ m ∈ Finset.range K, ∫ ω in f m, Y n ω ∂P) atTop
        (𝓝 (∑ m ∈ Finset.range K, ∫ ω in f m, Y_lim ω ∂P)) :=
      tendsto_finsetSum _ fun m _ ↦ ih m
    filter_upwards [Metric.tendsto_nhds.mp hfin_tend (ε / 3) (by positivity)] with n hn
    have hdiff_n := abs_tsum_tail_setIntegral_le (hY_int n)
      (fun ω ↦ ⟨by linarith [(hY_bdd n ω).1], (hY_bdd n ω).2⟩) hf_amb hf_disj hP_sum K
    have hdiff_lim := abs_tsum_tail_setIntegral_le hY_lim_int
      (fun ω ↦ ⟨by linarith [(hY_lim_bdd ω).1], (hY_lim_bdd ω).2⟩) hf_amb hf_disj hP_sum K
    rw [abs_sub_comm] at hdiff_lim
    rw [Real.dist_eq] at hn ⊢
    linarith [abs_sub_le (∫ ω in ⋃ m, f m, Y n ω ∂P)
        (∑ m ∈ Finset.range K, ∫ ω in f m, Y n ω ∂P) (∫ ω in ⋃ m, f m, Y_lim ω ∂P),
      abs_sub_le (∑ m ∈ Finset.range K, ∫ ω in f m, Y n ω ∂P)
        (∑ m ∈ Finset.range K, ∫ ω in f m, Y_lim ω ∂P) (∫ ω in ⋃ m, f m, Y_lim ω ∂P)]

private lemma tendsto_integral_real_shift_cexp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW_sm : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0) {Z : ℕ → Ω → ℂ} {Z_lim : Ω → ℂ}
    {C : ℝ} (hZ_sm : ∀ n, AEStronglyMeasurable (Z n) P) (hZ_lim_sm : AEStronglyMeasurable Z_lim P)
    (hZ_bdd : ∀ n ω, ‖Z n ω‖ ≤ C) (hZ_lim_bdd : ∀ ω, ‖Z_lim ω‖ ≤ C)
    (hexp : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, Z n ω *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, Z_lim ω *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P)))
    (a b : ℂ) (part : ℂ → ℝ) (hpart : ∀ z : ℂ, (part z : ℂ) = a * z + b * starRingEnd ℂ z) :
    ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, ((part (Z n ω) + (C + 1) : ℝ) : ℂ) *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, ((part (Z_lim ω) + (C + 1) : ℝ) : ℂ) *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  intro k t ht η
  let E (ω : Ω) : ℂ := Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I)
  have hEm : Measurable (fun ω ↦ ∑ j : Fin k, η j * W (t j) ω) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hW_sm (t j)).measurable
  have hE_int : Integrable E P :=
    Integrable.of_bound (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hEm).mul measurable_const)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hZ_int (f : Ω → ℂ) (hf : AEStronglyMeasurable f P) (hbdd : ∀ ω, ‖f ω‖ ≤ C) :
      Integrable (fun ω ↦ f ω * E ω) P :=
    Integrable.of_bound (hf.mul hE_int.aestronglyMeasurable) C
      (.of_forall fun ω ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hbdd ω)
  have hconj : Tendsto (fun n ↦ ∫ ω, starRingEnd ℂ (Z n ω) * E ω ∂P) atTop
      (𝓝 (∫ ω, starRingEnd ℂ (Z_lim ω) * E ω ∂P)) := by
    have hc := Complex.continuous_conj.continuousAt.tendsto.comp (hexp k t ht fun j ↦ -η j)
    have hrew (f : Ω → ℂ) :
        starRingEnd ℂ (∫ ω, f ω * Complex.exp
          (((∑ j : Fin k, (-η j) * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) =
          ∫ ω, starRingEnd ℂ (f ω) * E ω ∂P := by
      rw [← integral_conj]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [E]
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2; simp only [neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg]; ring
    have hc' : Tendsto (fun n ↦ starRingEnd ℂ (∫ ω, Z n ω * Complex.exp
        (((∑ j : Fin k, (-η j) * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P)) atTop
        (𝓝 (starRingEnd ℂ (∫ ω, Z_lim ω * Complex.exp
          (((∑ j : Fin k, (-η j) * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P))) := hc
    rw [hrew Z_lim] at hc'
    exact hc'.congr fun n ↦ hrew (Z n)
  have hcomb := (((hexp k t ht η).const_mul a).add (hconj.const_mul b)).add
    (tendsto_const_nhds (x := ((C + 1 : ℝ) : ℂ) * ∫ ω, E ω ∂P))
  have hlim : a * ∫ ω, Z_lim ω * E ω ∂P + b * ∫ ω, starRingEnd ℂ (Z_lim ω) * E ω ∂P +
      ((C + 1 : ℝ) : ℂ) * ∫ ω, E ω ∂P =
      ∫ ω, ((part (Z_lim ω) + (C + 1) : ℝ) : ℂ) * E ω ∂P := by
    have h1 := (hZ_int Z_lim hZ_lim_sm hZ_lim_bdd).const_mul a
    have h2 := (hZ_int (fun ω ↦ starRingEnd ℂ (Z_lim ω))
      (Complex.continuous_conj.comp_aestronglyMeasurable hZ_lim_sm)
      fun ω ↦ by rw [Complex.norm_conj]; exact hZ_lim_bdd ω).const_mul b
    have h12 : Integrable (fun ω ↦ a * (Z_lim ω * E ω) + b * (starRingEnd ℂ (Z_lim ω) * E ω)) P :=
      h1.add h2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 h2, ← integral_add h12 (hE_int.const_mul _)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    push_cast; rw [hpart (Z_lim ω)]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have h1 := (hZ_int (Z n) (hZ_sm n) (hZ_bdd n)).const_mul a
  have h2 := (hZ_int (fun ω ↦ starRingEnd ℂ (Z n ω))
    (Complex.continuous_conj.comp_aestronglyMeasurable (hZ_sm n))
    fun ω ↦ by rw [Complex.norm_conj]; exact hZ_bdd n ω).const_mul b
  have h12 : Integrable (fun ω ↦ a * (Z n ω * E ω) + b * (starRingEnd ℂ (Z n ω) * E ω)) P :=
    h1.add h2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2, ← integral_add h12 (hE_int.const_mul _)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [E]; push_cast; rw [hpart (Z n ω)]; ring

/-- **Natural-filtration $L^1$-density of Brownian exponential martingales**:
if a uniformly bounded sequence `Z n : Ω → ℂ` satisfies `∫ Z n * exp(i ∑_j η_j W_{t_j}) ∂P →
∫ Z_lim * exp(i ∑_j η_j W_{t_j}) ∂P` for every finite linear combination of evaluations of `W`
up to time `T`, then `∫_F Z n ∂P → ∫_F Z_lim ∂P` for every event
`F ∈ Filtration.natural W hW_sm T`. -/
theorem tendsto_integral_mul_of_tendsto_integral_cexp_linearComb_natural
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW_sm : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0)
    {Z : ℕ → Ω → ℂ} {Z_lim : Ω → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hZ_sm : ∀ n, AEStronglyMeasurable (Z n) P) (hZ_lim_sm : AEStronglyMeasurable Z_lim P)
    (hZ_bdd : ∀ n ω, ‖Z n ω‖ ≤ C) (hZ_lim_bdd : ∀ ω, ‖Z_lim ω‖ ≤ C)
    (hexp : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, Z n ω *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, Z_lim ω *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P))) :
    ∀ F : Set Ω, MeasurableSet[Filtration.natural W hW_sm T] F →
      Tendsto (fun n ↦ ∫ ω in F, Z n ω ∂P) atTop (𝓝 (∫ ω in F, Z_lim ω ∂P)) := by
  let Y_re (n : ℕ) (ω : Ω) : ℝ := (Z n ω).re + (C + 1)
  let Y_re_lim (ω : Ω) : ℝ := (Z_lim ω).re + (C + 1)
  let Y_im (n : ℕ) (ω : Ω) : ℝ := (Z n ω).im + (C + 1)
  let Y_im_lim (ω : Ω) : ℝ := (Z_lim ω).im + (C + 1)
  have hre_bdd (n : ℕ) (ω : Ω) : 1 ≤ Y_re n ω ∧ Y_re n ω ≤ 2 * C + 1 := by
    have ha := (Complex.abs_re_le_norm (Z n ω)).trans (hZ_bdd n ω)
    rw [abs_le] at ha; constructor <;> linarith
  have hre_lim_bdd (ω : Ω) : 1 ≤ Y_re_lim ω ∧ Y_re_lim ω ≤ 2 * C + 1 := by
    have ha := (Complex.abs_re_le_norm (Z_lim ω)).trans (hZ_lim_bdd ω)
    rw [abs_le] at ha; constructor <;> linarith
  have him_bdd (n : ℕ) (ω : Ω) : 1 ≤ Y_im n ω ∧ Y_im n ω ≤ 2 * C + 1 := by
    have ha := (Complex.abs_im_le_norm (Z n ω)).trans (hZ_bdd n ω)
    rw [abs_le] at ha; constructor <;> linarith
  have him_lim_bdd (ω : Ω) : 1 ≤ Y_im_lim ω ∧ Y_im_lim ω ≤ 2 * C + 1 := by
    have ha := (Complex.abs_im_le_norm (Z_lim ω)).trans (hZ_lim_bdd ω)
    rw [abs_le] at ha; constructor <;> linarith
  have hre_exp := tendsto_integral_real_shift_cexp hW_sm T hZ_sm hZ_lim_sm hZ_bdd hZ_lim_bdd hexp
    (1 / 2) (1 / 2) Complex.re fun z ↦ by
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  have him_exp := tendsto_integral_real_shift_cexp hW_sm T hZ_sm hZ_lim_sm hZ_bdd hZ_lim_bdd hexp
    (-(Complex.I / 2)) (Complex.I / 2) Complex.im fun z ↦ by
      apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  have hre_sm (n : ℕ) : AEStronglyMeasurable (Y_re n) P :=
    (Complex.continuous_re.comp_aestronglyMeasurable (hZ_sm n)).add aestronglyMeasurable_const
  have hre_lim_sm : AEStronglyMeasurable Y_re_lim P :=
    (Complex.continuous_re.comp_aestronglyMeasurable hZ_lim_sm).add aestronglyMeasurable_const
  have him_sm (n : ℕ) : AEStronglyMeasurable (Y_im n) P :=
    (Complex.continuous_im.comp_aestronglyMeasurable (hZ_sm n)).add aestronglyMeasurable_const
  have him_lim_sm : AEStronglyMeasurable Y_im_lim P :=
    (Complex.continuous_im.comp_aestronglyMeasurable hZ_lim_sm).add aestronglyMeasurable_const
  have hre_set := tendsto_integral_mul_cexp_re_of_linearComb hW_sm T (M := 2 * C + 1) (by linarith)
    hre_sm hre_lim_sm hre_bdd hre_lim_bdd hre_exp
  have him_set := tendsto_integral_mul_cexp_re_of_linearComb hW_sm T (M := 2 * C + 1) (by linarith)
    him_sm him_lim_sm him_bdd him_lim_bdd him_exp
  intro F hF
  have hreF := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hre_set F hF)).sub
    (tendsto_const_nhds (x := ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ)))
  have himF := (Complex.continuous_ofReal.continuousAt.tendsto.comp (him_set F hF)).sub
    (tendsto_const_nhds (x := ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ)))
  have hcomb := hreF.add (himF.const_mul Complex.I)
  have hZ_re_int (n : ℕ) : Integrable (fun ω ↦ (Z n ω).re) P :=
    Integrable.of_bound (Complex.continuous_re.comp_aestronglyMeasurable (hZ_sm n)) C
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hZ_bdd n ω))
  have hZ_im_int (n : ℕ) : Integrable (fun ω ↦ (Z n ω).im) P :=
    Integrable.of_bound (Complex.continuous_im.comp_aestronglyMeasurable (hZ_sm n)) C
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hZ_bdd n ω))
  have hZl_re_int : Integrable (fun ω ↦ (Z_lim ω).re) P :=
    Integrable.of_bound (Complex.continuous_re.comp_aestronglyMeasurable hZ_lim_sm) C
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hZ_lim_bdd ω))
  have hZl_im_int : Integrable (fun ω ↦ (Z_lim ω).im) P :=
    Integrable.of_bound (Complex.continuous_im.comp_aestronglyMeasurable hZ_lim_sm) C
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hZ_lim_bdd ω))
  have hre_sub_lim : ((∫ ω in F, Y_re_lim ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ) =
      ∫ ω in F, ((Z_lim ω).re : ℂ) ∂P := by
    dsimp only [Y_re_lim]
    rw [integral_add hZl_re_int.integrableOn (integrable_const (C + 1)).integrableOn,
      setIntegral_const, smul_eq_mul]
    push_cast; rw [← integral_complex_ofReal]; ring
  have him_sub_lim : ((∫ ω in F, Y_im_lim ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ) =
      ∫ ω in F, ((Z_lim ω).im : ℂ) ∂P := by
    dsimp only [Y_im_lim]
    rw [integral_add hZl_im_int.integrableOn (integrable_const (C + 1)).integrableOn,
      setIntegral_const, smul_eq_mul]
    push_cast; rw [← integral_complex_ofReal]; ring
  have hlim : (((∫ ω in F, Y_re_lim ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ)) +
      Complex.I * (((∫ ω in F, Y_im_lim ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ)) =
      ∫ ω in F, Z_lim ω ∂P := by
    have hre_c : IntegrableOn (fun ω ↦ ((Z_lim ω).re : ℂ)) F P :=
      Complex.ofRealCLM.integrable_comp hZl_re_int.integrableOn
    have him_c : IntegrableOn (fun ω ↦ Complex.I * ((Z_lim ω).im : ℂ)) F P :=
      (Complex.ofRealCLM.integrable_comp hZl_im_int.integrableOn).const_mul Complex.I
    rw [hre_sub_lim, him_sub_lim, ← integral_const_mul, ← integral_add hre_c him_c]
    simp_rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hlim] at hcomb
  refine hcomb.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hre_sub_n : ((∫ ω in F, Y_re n ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ) =
      ∫ ω in F, ((Z n ω).re : ℂ) ∂P := by
    dsimp only [Y_re]
    rw [integral_add (hZ_re_int n).integrableOn (integrable_const (C + 1)).integrableOn,
      setIntegral_const, smul_eq_mul]
    push_cast; rw [← integral_complex_ofReal]; ring
  have him_sub_n : ((∫ ω in F, Y_im n ω ∂P : ℝ) : ℂ) - ((C + 1 : ℝ) : ℂ) * (P.real F : ℂ) =
      ∫ ω in F, ((Z n ω).im : ℂ) ∂P := by
    dsimp only [Y_im]
    rw [integral_add (hZ_im_int n).integrableOn (integrable_const (C + 1)).integrableOn,
      setIntegral_const, smul_eq_mul]
    push_cast; rw [← integral_complex_ofReal]; ring
  have hre_cn : IntegrableOn (fun ω ↦ ((Z n ω).re : ℂ)) F P :=
    Complex.ofRealCLM.integrable_comp (hZ_re_int n).integrableOn
  have him_cn : IntegrableOn (fun ω ↦ Complex.I * ((Z n ω).im : ℂ)) F P :=
    (Complex.ofRealCLM.integrable_comp (hZ_im_int n).integrableOn).const_mul Complex.I
  rw [hre_sub_n, him_sub_n, ← integral_const_mul, ← integral_add hre_cn him_cn]
  simp_rw [mul_comm Complex.I, Complex.re_add_im]

private lemma tendsto_integral_real_mul_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW_sm : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0)
    {Z : ℕ → Ω → ℂ} {Z_lim : Ω → ℂ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hZ_sm : ∀ n, AEStronglyMeasurable (Z n) P) (hZ_lim_sm : AEStronglyMeasurable Z_lim P)
    (hZ_bdd : ∀ n ω, ‖Z n ω‖ ≤ C) (hZ_lim_bdd : ∀ ω, ‖Z_lim ω‖ ≤ C)
    (hset : ∀ F : Set Ω, MeasurableSet[Filtration.natural W hW_sm T] F →
      Tendsto (fun n ↦ ∫ ω in F, Z n ω ∂P) atTop (𝓝 (∫ ω in F, Z_lim ω ∂P)))
    {f : Ω → ℝ} (hf_m : Measurable[Filtration.natural W hW_sm T] f) (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Tendsto (fun n ↦ ∫ ω, (f ω : ℂ) * Z n ω ∂P) atTop (𝓝 (∫ ω, (f ω : ℂ) * Z_lim ω ∂P)) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hf0 : ∀ ω, f ω = 0 := fun ω ↦ abs_nonpos_iff.mp (hf_bdd ω)
    simp_rw [hf0, Complex.ofReal_zero, zero_mul, integral_zero]
    exact tendsto_const_nhds
  have hmN_le : (Filtration.natural W hW_sm T) ≤ mΩ := (Filtration.natural W hW_sm).le T
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hZ_int (n : ℕ) : Integrable (Z n) P :=
    Integrable.of_bound (hZ_sm n) C (.of_forall (hZ_bdd n))
  have hZl_int : Integrable Z_lim P :=
    Integrable.of_bound hZ_lim_sm C (.of_forall hZ_lim_bdd)
  have hf_amb : Measurable f := hf_m.mono hmN_le le_rfl
  have hfZ_int (n : ℕ) : Integrable (fun ω ↦ (f ω : ℂ) * Z n ω) P :=
    (hZ_int n).bdd_mul (Complex.continuous_ofReal.measurable.comp hf_amb).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_bdd ω)
  have hfZl_int : Integrable (fun ω ↦ (f ω : ℂ) * Z_lim ω) P :=
    hZl_int.bdd_mul (Complex.continuous_ofReal.measurable.comp hf_amb).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_bdd ω)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B * (C + 1) / ε)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let step : ℝ := B / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hBpos hNpos
  let a (k : ℕ) : ℝ := -B + (k : ℝ) * step
  let A (k : ℕ) : Set Ω := {ω | a k ≤ f ω ∧ f ω < a (k + 1)}
  let K : ℕ := 2 * N + 3
  have hA_m (k : ℕ) : MeasurableSet[Filtration.natural W hW_sm T] (A k) :=
    (hf_m measurableSet_Ici).inter (hf_m measurableSet_Iio)
  let s (ω : Ω) : ℝ := ∑ k ∈ Finset.range K, a k * (A k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hs_m : Measurable s :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hmN_le _ (hA_m k)))
  have hs_err (ω : Ω) : |f ω - s ω| ≤ step := by
    have hmem : ∃! k ∈ Finset.range K, ω ∈ A k := by
      let m : ℕ := Nat.floor ((f ω + B) / step)
      have hlo : -B ≤ f ω := (abs_le.mp (hf_bdd ω)).1
      have hhi : f ω ≤ B := (abs_le.mp (hf_bdd ω)).2
      have hdiv_nn : 0 ≤ (f ω + B) / step := div_nonneg (by linarith) hstep_pos.le
      have hm_lt : m < K := by
        have h1 : (m : ℝ) ≤ (f ω + B) / step := Nat.floor_le hdiv_nn
        have h2 : (f ω + B) / step ≤ 2 * ((N : ℝ) + 1) := by
          rw [div_le_iff₀ hstep_pos]
          calc f ω + B ≤ 2 * B := by linarith
            _ = 2 * ((N : ℝ) + 1) * step := by dsimp only [step]; field_simp [hNpos.ne']
        have hlt_r : (m : ℝ) < (K : ℝ) := by
          have : (K : ℝ) = 2 * ((N : ℝ) + 1) + 1 := by dsimp only [K]; push_cast; ring
          linarith
        exact Nat.cast_lt.mp hlt_r
      have hm_in : ω ∈ A m := by
        refine ⟨?_, ?_⟩
        · have hfl := Nat.floor_le hdiv_nn
          dsimp only [a]
          have := (le_div_iff₀ hstep_pos).mp hfl
          linarith
        · have hfl := Nat.lt_floor_add_one ((f ω + B) / step)
          dsimp only [a]; push_cast
          have := (div_lt_iff₀ hstep_pos).mp hfl
          linarith
      refine ⟨m, ⟨Finset.mem_range.mpr hm_lt, hm_in⟩, fun k ⟨_, hk⟩ ↦ ?_⟩
      by_contra hne
      have ha_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : a j₁ ≤ a j₂ := by
        dsimp only [a]
        have : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr h
        linarith [mul_le_mul_of_nonneg_right this hstep_pos.le]
      rcases lt_or_gt_of_ne hne with hkm | hmk
      · have h1 := ha_mono (Nat.succ_le_of_lt hkm)
        linarith [hk.2, hm_in.1]
      · have h1 := ha_mono (Nat.succ_le_of_lt hmk)
        linarith [hk.1, hm_in.2]
    rcases hmem with ⟨m, ⟨hm_mem, hm_in⟩, hm_uniq⟩
    have hs_eq : s ω = a m := by
      dsimp only [s]
      rw [Finset.sum_eq_single_of_mem m hm_mem]
      · simp [hm_in]
      · intro k hk hkm
        have hnot : ω ∉ A k := fun hAk ↦ hkm (hm_uniq k ⟨hk, hAk⟩)
        simp [hnot]
    rw [hs_eq]
    have hstep_eq : a (m + 1) = a m + step := by
      dsimp only [a]; push_cast; ring
    have h1 : 0 ≤ f ω - a m := sub_nonneg.mpr hm_in.1
    have h2 : f ω - a m ≤ step := by linarith [hm_in.2, hstep_eq]
    rw [abs_of_nonneg h1]; exact h2
  have hsum_int (Wfun : Ω → ℂ) (hW_int : Integrable Wfun P) :
      ∫ ω, (s ω : ℂ) * Wfun ω ∂P =
        ∑ k ∈ Finset.range K, ((a k : ℝ) : ℂ) * ∫ ω in A k, Wfun ω ∂P := by
    have hpoint (ω : Ω) : (s ω : ℂ) * Wfun ω =
        ∑ k ∈ Finset.range K, ((a k : ℝ) : ℂ) * (A k).indicator Wfun ω := by
      dsimp only [s]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : ω ∈ A k <;> simp [hω]
    have hint_k (k : ℕ) : Integrable (fun ω ↦ ((a k : ℝ) : ℂ) * (A k).indicator Wfun ω) P :=
      (hW_int.indicator (hmN_le _ (hA_m k))).const_mul _
    simp_rw [hpoint, integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_indicator (hmN_le _ (hA_m k))]
  have hs_tend : Tendsto (fun n ↦ ∫ ω, (s ω : ℂ) * Z n ω ∂P) atTop
      (𝓝 (∫ ω, (s ω : ℂ) * Z_lim ω ∂P)) := by
    simp_rw [hsum_int (Z _) (hZ_int _), hsum_int Z_lim hZl_int]
    exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul (hset (A k) (hA_m k))
  have hstep_bound : C * step < ε / 3 := by
    have hN_gt : 4 * B * (C + 1) / ε < (N : ℝ) + 1 := by linarith
    have hlt : B / ((N : ℝ) + 1) < ε / (4 * (C + 1)) := by
      rw [div_lt_div_iff₀ hNpos (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp hN_gt
      nlinarith
    have hC1 : C * step ≤ (C + 1) * step := by nlinarith [hstep_pos.le]
    have hC2 : (C + 1) * step < ε / 4 := by
      dsimp only [step]
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < C + 1)
      have hne : C + 1 ≠ 0 := by linarith
      have heq : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by field_simp [hne]
      linarith
    linarith
  have hsZ_int (n : ℕ) : Integrable (fun ω ↦ (s ω : ℂ) * Z n ω) P :=
    (hZ_int n).bdd_mul (Complex.continuous_ofReal.measurable.comp hs_m).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        have hsb : |s ω| ≤ B + step := by
          have htri := abs_add_le (f ω) (s ω - f ω)
          rw [add_sub_cancel, abs_sub_comm] at htri
          linarith [hf_bdd ω, hs_err ω]
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hsb)
  have hsZl_int : Integrable (fun ω ↦ (s ω : ℂ) * Z_lim ω) P :=
    hZl_int.bdd_mul (Complex.continuous_ofReal.measurable.comp hs_m).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        have hsb : |s ω| ≤ B + step := by
          have htri := abs_add_le (f ω) (s ω - f ω)
          rw [add_sub_cancel, abs_sub_comm] at htri
          linarith [hf_bdd ω, hs_err ω]
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hsb)
  have herr_Z (n : ℕ) :
      dist (∫ ω, (f ω : ℂ) * Z n ω ∂P) (∫ ω, (s ω : ℂ) * Z n ω ∂P) ≤ C * step := by
    rw [dist_eq_norm, ← integral_sub (hfZ_int n) (hsZ_int n)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ ω, ‖(f ω : ℂ) * Z n ω - (s ω : ℂ) * Z n ω‖ ∂P
        ≤ ∫ _, C * step ∂P := by
          refine integral_mono ((hfZ_int n).sub (hsZ_int n)).norm (integrable_const _) fun ω ↦ ?_
          rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_comm]
          exact mul_le_mul (hZ_bdd n ω) (hs_err ω) (abs_nonneg _) hC
      _ = C * step := by simp
  have herr_Zl :
      dist (∫ ω, (s ω : ℂ) * Z_lim ω ∂P) (∫ ω, (f ω : ℂ) * Z_lim ω ∂P) ≤ C * step := by
    rw [dist_comm, dist_eq_norm, ← integral_sub hfZl_int hsZl_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ ω, ‖(f ω : ℂ) * Z_lim ω - (s ω : ℂ) * Z_lim ω‖ ∂P
        ≤ ∫ _, C * step ∂P := by
          refine integral_mono (hfZl_int.sub hsZl_int).norm (integrable_const _) fun ω ↦ ?_
          rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_comm]
          exact mul_le_mul (hZ_lim_bdd ω) (hs_err ω) (abs_nonneg _) hC
      _ = C * step := by simp
  filter_upwards [Metric.tendsto_nhds.mp hs_tend (ε / 3) (by positivity)] with n hn
  have h1 := dist_triangle4 (∫ ω, (f ω : ℂ) * Z n ω ∂P) (∫ ω, (s ω : ℂ) * Z n ω ∂P)
    (∫ ω, (s ω : ℂ) * Z_lim ω ∂P) (∫ ω, (f ω : ℂ) * Z_lim ω ∂P)
  linarith [herr_Z n, hn, herr_Zl, hstep_bound]

/-- **Natural-filtration $L^1$-density for bounded measurable multipliers**:
upgrading `tendsto_integral_mul_of_tendsto_integral_cexp_linearComb_natural` from indicator events
to arbitrary bounded `Filtration.natural W hW_sm T`-measurable complex functions `g`. -/
theorem tendsto_integral_mul_bounded_of_tendsto_integral_cexp_linearComb_natural
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW_sm : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0)
    {Z : ℕ → Ω → ℂ} {Z_lim : Ω → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hZ_sm : ∀ n, AEStronglyMeasurable (Z n) P) (hZ_lim_sm : AEStronglyMeasurable Z_lim P)
    (hZ_bdd : ∀ n ω, ‖Z n ω‖ ≤ C) (hZ_lim_bdd : ∀ ω, ‖Z_lim ω‖ ≤ C)
    (hexp : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ j, t j ≤ T) → ∀ η : Fin k → ℝ,
      Tendsto (fun n ↦ ∫ ω, Z n ω *
        Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
        (𝓝 (∫ ω, Z_lim ω *
          Complex.exp (((∑ j : Fin k, η j * W (t j) ω : ℝ) : ℂ) * Complex.I) ∂P)))
    {g : Ω → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_m : Measurable[Filtration.natural W hW_sm T] g) (hg_bdd : ∀ ω, ‖g ω‖ ≤ B) :
    Tendsto (fun n ↦ ∫ ω, g ω * Z n ω ∂P) atTop (𝓝 (∫ ω, g ω * Z_lim ω ∂P)) := by
  have hmN_le : (Filtration.natural W hW_sm T) ≤ mΩ := (Filtration.natural W hW_sm).le T
  have hset := tendsto_integral_mul_of_tendsto_integral_cexp_linearComb_natural hW_sm T hC
    hZ_sm hZ_lim_sm hZ_bdd hZ_lim_bdd hexp
  have hre_tend := tendsto_integral_real_mul_bounded hW_sm T hC hB hZ_sm hZ_lim_sm hZ_bdd hZ_lim_bdd
    hset (f := fun ω ↦ (g ω).re) (Complex.continuous_re.measurable.comp hg_m)
    fun ω ↦ (Complex.abs_re_le_norm (g ω)).trans (hg_bdd ω)
  have him_tend := tendsto_integral_real_mul_bounded hW_sm T hC hB hZ_sm hZ_lim_sm hZ_bdd hZ_lim_bdd
    hset (f := fun ω ↦ (g ω).im) (Complex.continuous_im.measurable.comp hg_m)
    fun ω ↦ (Complex.abs_im_le_norm (g ω)).trans (hg_bdd ω)
  have hg_amb : Measurable g := hg_m.mono hmN_le le_rfl
  have hint_g (Wfun : Ω → ℂ) (hW_int : Integrable Wfun P) :
      ∫ ω, ((g ω).re : ℂ) * Wfun ω ∂P + Complex.I * ∫ ω, ((g ω).im : ℂ) * Wfun ω ∂P =
        ∫ ω, g ω * Wfun ω ∂P := by
    have h1 : Integrable (fun ω ↦ ((g ω).re : ℂ) * Wfun ω) P :=
      hW_int.bdd_mul (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp hg_amb)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (Complex.abs_re_le_norm (g ω)).trans (hg_bdd ω))
    have h2 : Integrable (fun ω ↦ Complex.I * (((g ω).im : ℂ) * Wfun ω)) P :=
      (hW_int.bdd_mul (Complex.continuous_ofReal.measurable.comp
        (Complex.continuous_im.measurable.comp hg_amb)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (Complex.abs_im_le_norm (g ω)).trans (hg_bdd ω))).const_mul Complex.I
    rw [← integral_const_mul, ← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← add_mul, add_comm ((g ω).re : ℂ), mul_comm Complex.I,
      add_comm (↑(g ω).im * Complex.I), Complex.re_add_im]
  have hZ_int (n : ℕ) : Integrable (Z n) P :=
    Integrable.of_bound (hZ_sm n) C (.of_forall (hZ_bdd n))
  have hZl_int : Integrable Z_lim P :=
    Integrable.of_bound hZ_lim_sm C (.of_forall hZ_lim_bdd)
  have hcomb := hre_tend.add (him_tend.const_mul Complex.I)
  rw [hint_g Z_lim hZl_int] at hcomb
  exact hcomb.congr fun n ↦ hint_g (Z n) (hZ_int n)

end ProbabilityTheory

end
end
