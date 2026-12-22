module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Renyi.EntropyPower
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.PartitionRefinement
import PaperLib.InformationTheory.Renyi.Scaling
import PaperLib.InformationTheory.Renyi.ShannonStamLieb
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuous Additive Gaussian Channels, Disk Inputs, and Complex AWGN Achievability

Channel quantization and measurable block-code pullback from discrete constellations to general
measurable Markov kernels, circularly symmetric complex Gaussian and disk-uniform probability
measures on `ℂ`, the complex additive white Gaussian noise (AWGN) Markov kernel
`circularAWGNKernel α v`, a 2D Shannon–Stam–Lieb entropy power lower bound on mutual information for
disk-uniform inputs, finite-alphabet input/output quantization approximation, and operational
achievability of all rates below $\log_2\bigl(1 + \frac{P |\alpha|^2}{2 v e}\bigr)$ under
peak-power constraint $|x_i|^2 \le P$.

## Main declarations

- `InformationTheory.quantizedDiscreteChannel`, `InformationTheory.quantizedDiscreteChannel_apply`,
  `InformationTheory.measureReal_pi_ne_eq_codeWordError_quantized`,
  `InformationTheory.exists_measurableBlockCode_of_quantized`: finite-constellation /
  measurable-quantizer discretization of a Markov kernel and measurable block-code pullback.
- `InformationTheory.circularGaussianMeasure`,
  `InformationTheory.circularGaussianMeasure_map_add_const`,
  `InformationTheory.circularGaussianMeasure_eq_withDensity`,
  `InformationTheory.diffRenyiEntropyMeasure_circularGaussianMeasure`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_circularGaussianMeasure`: circularly symmetric
  complex Gaussian probability measure on `ℂ`, translation covariance, Lebesgue density, and
  differential entropy / entropy power evaluations.
- `InformationTheory.volume_closedBall_complex`, `InformationTheory.diskUniformMeasure`,
  `InformationTheory.ae_normSq_le_of_diskUniformMeasure`,
  `InformationTheory.diskUniformMeasure_closedBall_compl`,
  `InformationTheory.diffRenyiEntropyMeasure_diskUniformMeasure`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_diskUniformMeasure`: complex disk area, uniform
  probability measure on the closed disk of squared radius $P$, and its differential entropy and
  entropy power.
- `InformationTheory.circularAWGNKernel`, `InformationTheory.circularAWGNKernel_apply`,
  `InformationTheory.circularAWGN_mutualInfo_diskUniform_ge`,
  `InformationTheory.exists_quantized_lt_infoCapacity_of_lt_mutualInfo`,
  `InformationTheory.exists_quantized_lt_infoCapacity_circularAWGN`,
  `InformationTheory.isAchievableMaxRate_circularAWGN_of_lt_mutualInfo`: complex AWGN transition
  kernel, 2D entropy power mutual-information lower bound, quantized capacity approximation, and
  peak-power-constrained operational coding theorem.

## References

* Viswanathan Ramachandran, Gabriele Liga, Astrid Barreiro, Alex Alvarado, *Capacity Region
  Bounds for the K user Dispersive Nonlinear Optical WDM Channel with Peak Power Constraints*,
  arXiv:2110.09405 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Function MeasureTheory ProbabilityTheory Real Set

namespace InformationTheory

/-! ### Channel quantization and block-code pullback -/

section ChannelQuantization

private lemma nonempty_of_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
  exact zero_ne_one hu

/-- Discretization of a Markov kernel `κ : Kernel X Y` induced by a constellation `c : ι → X` and
a measurable quantizer `q : Y → β`, assigning mass `(κ (c i)) (q ⁻¹' {b})` to each `b : β`. -/
def quantizedDiscreteChannel {X Y ι β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (κ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ] (c : ι → X) (q : Y → β) :
    DiscreteChannel ι β := by
  classical
  exact fun i ↦
    if hq : Measurable q then
      PMF.ofFintype (fun b ↦ (κ (c i)) (q ⁻¹' {b})) (by
        have hm : ∀ b : β, MeasurableSet (q ⁻¹' {b}) := fun b ↦ hq (measurableSet_singleton b)
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset β) fun b : β ↦ q ⁻¹' {b} :=
          fun b₁ _ b₂ _ hne ↦ Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ hne (Eq.symm h1 |>.trans h2)
        have hunion : (⋃ b ∈ (Finset.univ : Finset β), q ⁻¹' {b}) = Set.univ := by
          ext y; simp
        rw [← measure_biUnion_finset hdisj fun b _ ↦ hm b, hunion, measure_univ])
    else
      PMF.pure (q (nonempty_of_isProbabilityMeasure (κ (c i))).some)

/-- Pointwise evaluation of `quantizedDiscreteChannel κ c q i b` for a measurable quantizer `q`. -/
@[simp, grind =]
theorem quantizedDiscreteChannel_apply {X Y ι β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (κ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ] (c : ι → X) {q : Y → β}
    (hq : Measurable q) (i : ι) (b : β) :
    quantizedDiscreteChannel κ c q i b = (κ (c i)) (q ⁻¹' {b}) := by
  classical
  simp [quantizedDiscreteChannel, hq]

/-- Measurability of a decoder pulled back along a coordinate embedding `idx : Fin n' ↪ Fin n` and
a measurable quantizer `q : Y → β`. -/
theorem measurable_pulledBackDecoder {Y β : Type*} [MeasurableSpace Y] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] {n n' M_msg : ℕ} (idx : Fin n' ↪ Fin n)
    {q : Y → β} (hq : Measurable q) (dec_q : (Fin n' → β) → Fin M_msg) :
    Measurable fun y : Fin n → Y ↦ dec_q (fun j ↦ q (y (idx j))) := by
  have hcoord : Measurable fun (y : Fin n → Y) (j : Fin n') ↦ q (y (idx j)) :=
    Measurable.of_eval fun j ↦ hq.comp (measurable_pi_apply (idx j))
  have hdec : Measurable dec_q := by
    intro s _
    have hs_eq : dec_q ⁻¹' s = ⋃ w ∈ dec_q ⁻¹' s, ({w} : Set (Fin n' → β)) := by
      ext w; simp
    rw [hs_eq]
    refine MeasurableSet.biUnion (Set.toFinite _).countable fun w _ ↦ ?_
    have hw_eq : ({w} : Set (Fin n' → β)) = Set.univ.pi fun j ↦ {w j} := by
      ext u; simp [funext_iff]
    rw [hw_eq]
    exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (w j)
  exact hdec.comp hcoord

/-- General block-code pullback identity along an injective coordinate embedding
`idx : Fin n' ↪ Fin n` and a time-varying Markov kernel family `κ_seq : Fin n → Kernel X Y`
agreeing with `κ₀` on `Set.range idx`. -/
theorem measureReal_pi_ne_eq_codeWordError_quantized {X Y ι β : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    {n n' M_msg : ℕ} (κ₀ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ₀]
    (κ_seq : Fin n → ProbabilityTheory.Kernel X Y) [∀ i, IsMarkovKernel (κ_seq i)]
    (idx : Fin n' ↪ Fin n) (hκ : ∀ j : Fin n', κ_seq (idx j) = κ₀)
    (c : ι → X) {q : Y → β} (hq : Measurable q) (code : ChannelBlockCode ι β n' M_msg)
    (enc : Fin M_msg → (Fin n → X)) (henc : ∀ m j, enc m (idx j) = c (code.encoder m j)) :
    let dec : (Fin n → Y) → Fin M_msg := fun y ↦ code.decoder (fun j ↦ q (y (idx j)))
    Measurable dec ∧ ∀ m : Fin M_msg,
      ((Measure.pi fun i ↦ κ_seq i (enc m i)).real {y | dec y ≠ m}) =
        codeWordError (quantizedDiscreteChannel κ₀ c q) code m := by
  classical
  refine ⟨measurable_pulledBackDecoder idx hq code.decoder, fun m ↦ ?_⟩
  let Φ : (Fin n → Y) → (Fin n' → β) := fun y j ↦ q (y (idx j))
  have hword : ∀ w : Fin n' → β,
      (Measure.pi fun i ↦ κ_seq i (enc m i)) (Φ ⁻¹' {w}) =
        dmcExtend n' (quantizedDiscreteChannel κ₀ c q) (code.encoder m) w := by
    intro w
    let S : Fin n → Set Y := fun i ↦
      if h : ∃ j : Fin n', idx j = i then q ⁻¹' {w h.choose} else Set.univ
    have hpre_eq : Φ ⁻¹' {w} = Set.univ.pi S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Φ, Set.mem_pi,
        Set.mem_univ, forall_true_left, S]
      constructor
      · intro hy i
        split_ifs with h
        · obtain ⟨j, rfl⟩ := h
          have hj : (⟨j, rfl⟩ : ∃ j', idx j' = idx j).choose = j :=
            idx.injective (⟨j, rfl⟩ : ∃ j', idx j' = idx j).choose_spec
          rw [hj]
          exact hy j
        · trivial
      · intro hy j
        have hex : ∃ j' : Fin n', idx j' = idx j := ⟨j, rfl⟩
        have hyi := hy (idx j)
        rw [dite_eq_left hex] at hyi
        have hj : hex.choose = j := idx.injective hex.choose_spec
        simpa [hj] using hyi
    rw [hpre_eq, Measure.pi_pi (fun i ↦ κ_seq i (enc m i)) S]
    have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ i ∈ Finset.univ.image idx) (fun i ↦ (κ_seq i (enc m i)) (S i))).symm
    have hoff : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ Finset.univ.image idx),
        (κ_seq i (enc m i)) (S i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : ¬ ∃ j : Fin n', idx j = i := by
        intro ⟨j, hj⟩
        exact (Finset.mem_filter.mp hi).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      have hSi : S i = Set.univ := by simp [S, hnot]
      rw [hSi, measure_univ]
    have hon : (∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ Finset.univ.image idx),
        (κ_seq i (enc m i)) (S i)) =
        dmcExtend n' (quantizedDiscreteChannel κ₀ c q) (code.encoder m) w := by
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ Finset.univ.image idx) =
          Finset.univ.image idx := by
        ext i; simp
      rw [hfilt, Finset.prod_image (fun j₁ _ j₂ _ h ↦ idx.injective h), dmcExtend_apply,
        PMF.pi_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hex : ∃ j' : Fin n', idx j' = idx j := ⟨j, rfl⟩
      have hSi : S (idx j) = q ⁻¹' {w j} := by
        dsimp only [S]
        rw [dite_eq_left hex]
        have hj : hex.choose = j := idx.injective hex.choose_spec
        rw [hj]
      rw [hSi, hκ j, henc m j, quantizedDiscreteChannel_apply κ₀ c hq]
    rw [hsplit, hon, hoff, mul_one]
  let E : Finset (Fin n' → β) := Finset.univ.filter fun w ↦ code.decoder w ≠ m
  have hset_eq : {y : Fin n → Y | code.decoder (fun j ↦ q (y (idx j))) ≠ m} =
      ⋃ w ∈ E, Φ ⁻¹' {w} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    refine ⟨fun h ↦ ⟨Φ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwy⟩
    change code.decoder (Φ y) ≠ m
    rw [hwy]
    exact (Finset.mem_filter.mp hw).2
  have hmeas_w : ∀ w ∈ E, MeasurableSet (Φ ⁻¹' {w}) := fun w _ ↦ by
    have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ hq.comp (measurable_pi_apply (idx j))
    have hw_eq : ({w} : Set (Fin n' → β)) = Set.univ.pi fun j ↦ {w j} := by
      ext u; simp [funext_iff]
    exact hΦ (hw_eq ▸ MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (w j))
  have hdisj_w : (E : Set (Fin n' → β)).PairwiseDisjoint fun w ↦ Φ ⁻¹' {w} :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ hne (Eq.symm h1 |>.trans h2)
  rw [Measure.real, hset_eq, measure_biUnion_finset hdisj_w hmeas_w,
    ENNReal.toReal_sum fun w _ ↦ measure_ne_top _ _, codeWordError_def]
  simp_rw [hword]
  rw [← Finset.sum_filter]

/-- Pullback of a discrete `(n, M_msg)` block code for `quantizedDiscreteChannel κ₀ c q` along
`idx = ⟨Fin.val, Fin.val_injective⟩` to a measurable block code `(f, g)` on `(X, Y)` with identical
codeword error probabilities and codewords taking values in `Set.range c`. -/
theorem exists_measurableBlockCode_of_quantized {X Y ι β : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (κ₀ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ₀] (c : ι → X) {q : Y → β}
    (hq : Measurable q) {n M_msg : ℕ} (code : ChannelBlockCode ι β n M_msg) :
    ∃ (f : Fin M_msg → (Fin n → X)) (g : (Fin n → Y) → Fin M_msg),
      Measurable g ∧ (∀ m i, f m i ∈ Set.range c) ∧
      ∀ m : Fin M_msg,
        ((Measure.pi fun i ↦ κ₀ (f m i)).real {y | g y ≠ m}) =
          codeWordError (quantizedDiscreteChannel κ₀ c q) code m := by
  let idx : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  let f : Fin M_msg → (Fin n → X) := fun m i ↦ c (code.encoder m i)
  have hmain := measureReal_pi_ne_eq_codeWordError_quantized κ₀ (fun _ ↦ κ₀) idx
    (fun _ ↦ rfl) c hq code f (fun m j ↦ by simp [f, idx])
  refine ⟨f, fun y ↦ code.decoder (fun j ↦ q (y (idx j))), hmain.1,
    fun m i ↦ ⟨code.encoder m i, rfl⟩, hmain.2⟩

end ChannelQuantization

/-! ### Circularly symmetric complex Gaussian and disk-uniform measures on `ℂ` -/

section ComplexMeasures

/-- Circularly symmetric complex Gaussian probability measure on `ℂ` with mean `m : ℂ` and
per-coordinate variance `v : ℝ≥0`, defined as the pushforward of
`gaussianReal m.re v × gaussianReal m.im v` along `Complex.measurableEquivRealProd.symm`. -/
def circularGaussianMeasure (m : ℂ) (v : ℝ≥0) : Measure ℂ :=
  ((ProbabilityTheory.gaussianReal m.re v).prod (ProbabilityTheory.gaussianReal m.im v)).map
    Complex.measurableEquivRealProd.symm

/-- Definitional unfolding of `circularGaussianMeasure`. -/
lemma circularGaussianMeasure_def (m : ℂ) (v : ℝ≥0) :
    circularGaussianMeasure m v =
      ((ProbabilityTheory.gaussianReal m.re v).prod (ProbabilityTheory.gaussianReal m.im v)).map
        Complex.measurableEquivRealProd.symm := rfl

instance (m : ℂ) (v : ℝ≥0) : IsProbabilityMeasure (circularGaussianMeasure m v) := ⟨by
  rw [circularGaussianMeasure_def,
    Measure.map_apply Complex.measurableEquivRealProd.symm.measurable .univ, Set.preimage_univ,
    measure_univ]⟩

/-- Translation covariance of `circularGaussianMeasure`:
`(circularGaussianMeasure m v).map (· + a) = circularGaussianMeasure (m + a) v`. -/
theorem circularGaussianMeasure_map_add_const (m a : ℂ) (v : ℝ≥0) :
    (circularGaussianMeasure m v).map (· + a) = circularGaussianMeasure (m + a) v := by
  rw [circularGaussianMeasure_def, circularGaussianMeasure_def,
    Measure.map_map (measurable_add_const a) Complex.measurableEquivRealProd.symm.measurable]
  have hcomp : (fun z : ℂ ↦ z + a) ∘ Complex.measurableEquivRealProd.symm =
      Complex.measurableEquivRealProd.symm ∘ Prod.map (· + a.re) (· + a.im) := by
    ext p; rfl
  rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      ((measurable_add_const a.re).prodMap (measurable_add_const a.im)),
    ← Measure.map_prod_map _ _ (measurable_add_const a.re) (measurable_add_const a.im),
    gaussianReal_map_add_const, gaussianReal_map_add_const, Complex.add_re, Complex.add_im]

/-- Lebesgue density representation of `circularGaussianMeasure m v` for `0 < v`. -/
theorem circularGaussianMeasure_eq_withDensity (m : ℂ) {v : ℝ≥0} (hv : 0 < v) :
    circularGaussianMeasure m v =
      volume.withDensity (fun z : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * (v : ℝ))⁻¹ *
          Real.exp (-Complex.normSq (z - m) / (2 * (v : ℝ))))) := by
  have hv0 : v ≠ 0 := hv.ne'
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  rw [circularGaussianMeasure_def, gaussianReal_of_var_ne_zero m.re hv0,
    gaussianReal_of_var_ne_zero m.im hv0,
    prod_withDensity (measurable_gaussianPDF m.re v) (measurable_gaussianPDF m.im v),
    ← Measure.volume_eq_prod]
  let e : (ℝ × ℝ) ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage e.measurable),
    ← lintegral_indicator hs]
  have hind : (e ⁻¹' s).indicator
      (fun p : ℝ × ℝ ↦ gaussianPDF m.re v p.1 * gaussianPDF m.im v p.2) =
      fun p : ℝ × ℝ ↦ s.indicator (fun z : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * (v : ℝ))⁻¹ *
          Real.exp (-Complex.normSq (z - m) / (2 * (v : ℝ))))) (e p) := by
    ext ⟨x, y⟩
    by_cases hp : e (x, y) ∈ s
    · have hps : (x, y) ∈ e ⁻¹' s := hp
      rw [Set.indicator_of_mem hps, Set.indicator_of_mem hp,
        gaussianPDF_def, gaussianPDF_def,
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m.re v x)]
      congr 1
      rw [gaussianPDFReal, gaussianPDFReal]
      have h2piv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
      have hsqrt : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ = (2 * Real.pi * (v : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt h2piv.le]
      have hre : (e (x, y)).re = x := rfl
      have him : (e (x, y)).im = y := rfl
      have hexp : Real.exp (-(x - m.re) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(y - m.im) ^ 2 / (2 * (v : ℝ))) =
          Real.exp (-Complex.normSq (e (x, y) - m) / (2 * (v : ℝ))) := by
        rw [← Real.exp_add, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
        congr 1; ring
      rw [mul_mul_mul_comm, hsqrt, hexp]
    · have hps : (x, y) ∉ e ⁻¹' s := hp
      rw [Set.indicator_of_notMem hps, Set.indicator_of_notMem hp]
  rw [hind]
  exact hmp.lintegral_comp_emb e.measurableEmbedding _

private lemma circularGaussianMeasure_zero_eq_isotropicGaussianPDF {v : ℝ≥0} (hv : 0 < v) :
    circularGaussianMeasure 0 v =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (isotropicGaussianPDF (v : ℝ) z)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  rw [circularGaussianMeasure_eq_withDensity 0 hv]
  congr 1
  ext z
  rw [isotropicGaussianPDF_apply hv_pos z, Complex.finrank_real_complex, sub_zero,
    Complex.normSq_eq_norm_sq]
  have hrpow : (2 * Real.pi * (v : ℝ)) ^ (-((2 : ℕ) : ℝ) / 2) =
      (v : ℝ)⁻¹ * (Real.pi⁻¹ * (1 / 2)) := by
    norm_num
    rw [Real.rpow_neg_one]
    ring
  rw [hrpow]
  congr 1
  ring

private lemma integrable_mul_log_isotropicGaussianPDF_complex {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      isotropicGaussianPDF (v : ℝ) z * Real.log (isotropicGaussianPDF (v : ℝ) z)) volume := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have h2piv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hfun : (fun z : ℂ ↦
      isotropicGaussianPDF (v : ℝ) z * Real.log (isotropicGaussianPDF (v : ℝ) z)) =
      fun z : ℂ ↦ (-Real.log (2 * Real.pi * (v : ℝ))) * isotropicGaussianPDF (v : ℝ) z -
        (2 * (v : ℝ))⁻¹ * (‖z‖ ^ 2 * isotropicGaussianPDF (v : ℝ) z) := by
    ext z
    rw [isotropicGaussianPDF_apply hv_pos z, Complex.finrank_real_complex]
    have hrpow : (2 * Real.pi * (v : ℝ)) ^ (-((2 : ℕ) : ℝ) / 2) =
        (v : ℝ)⁻¹ * (Real.pi⁻¹ * (1 / 2)) := by
      norm_num; rw [Real.rpow_neg_one]; ring
    have hinv : (v : ℝ)⁻¹ * (Real.pi⁻¹ * (1 / 2)) = (2 * Real.pi * (v : ℝ))⁻¹ := by ring
    rw [hrpow, hinv, Real.log_mul (inv_ne_zero h2piv.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp]
    ring
  rw [hfun]
  exact ((integrable_isotropicGaussianPDF (v : ℝ)).const_mul _).sub
    ((integrable_norm_sq_mul_isotropicGaussianPDF (v : ℝ)).const_mul _)

/-- Differential Shannon entropy of `circularGaussianMeasure m v` for `0 < v`:
$h_1(\mathcal{N}_{\mathbb{C}}(m, v I_2)) = \log(2 \pi e v)$. -/
theorem diffRenyiEntropyMeasure_circularGaussianMeasure (m : ℂ) {v : ℝ≥0} (hv : 0 < v) :
    diffRenyiEntropyMeasure 1 (circularGaussianMeasure m v) =
      ((Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) : ℝ) : EReal) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hshift : circularGaussianMeasure m v = (circularGaussianMeasure 0 v).map (· + m) := by
    rw [circularGaussianMeasure_map_add_const, zero_add]
  have hae : AEMeasurable (isotropicGaussianPDF (v : ℝ) : ℂ → ℝ) volume :=
    (isProbabilityDensity_isotropicGaussianPDF hv_pos).integrable.aemeasurable
  rw [hshift, diffRenyiEntropyMeasure_map_add_right 1 m (circularGaussianMeasure 0 v),
    circularGaussianMeasure_zero_eq_isotropicGaussianPDF hv,
    diffRenyiEntropyMeasure_withDensity_ofReal 1 hae,
    extendedDiffRenyiEntropy_one_of_integrable
      (ae_of_all _ (isotropicGaussianPDF_nonneg (v : ℝ))) hae
      (integrable_mul_log_isotropicGaussianPDF_complex hv),
    shannonDiffEntropy_isotropicGaussianPDF hv_pos, Complex.finrank_real_complex]
  norm_num

/-- Variance-homogeneous Shannon entropy power of `circularGaussianMeasure m v` for `0 < v`:
$N_1(\mathcal{N}_{\mathbb{C}}(m, v I_2)) = 2 \pi e v$. -/
theorem diffRenyiEntropyPowerMeasure_circularGaussianMeasure (m : ℂ) {v : ℝ≥0} (hv : 0 < v) :
    diffRenyiEntropyPowerMeasure 1 (circularGaussianMeasure m v) =
      ENNReal.ofReal (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  rw [diffRenyiEntropyPowerMeasure_def, Complex.finrank_real_complex]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, ne_eq, not_false_eq_true,
    div_self, EReal.coe_one, one_mul, diffRenyiEntropyMeasure_circularGaussianMeasure m hv,
    EReal.exp_coe]
  rw [Real.exp_log (by positivity)]

/-- Lebesgue measure of the closed disk `Metric.closedBall (0 : ℂ) r` in `ℂ` is `π r²` for
`0 ≤ r`. -/
theorem volume_closedBall_complex {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  let B : Set ℂ := Metric.closedBall (0 : ℂ) r
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  rw [← lintegral_indicator_one hB_meas, ← Complex.lintegral_comp_polarCoord_symm]
  have hrew : (fun p : ℝ × ℝ ↦ (polarCoord.target).indicator
      (fun p ↦ ENNReal.ofReal p.1 • B.indicator 1 (Complex.polarCoord.symm p)) p) =
      fun p : ℝ × ℝ ↦ (Set.Ioc (0 : ℝ) r).indicator (fun t ↦ ENNReal.ofReal t) p.1 *
        (Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
    ext ⟨t, θ⟩
    by_cases ht_pos : 0 < t
    · by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · have hp_mem : (t, θ) ∈ polarCoord.target := ⟨ht_pos, hθ⟩
        rw [Set.indicator_of_mem hp_mem, smul_eq_mul]
        by_cases htr : t ≤ r
        · have hz : Complex.polarCoord.symm (t, θ) ∈ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, abs_of_pos ht_pos, htr]
          rw [Set.indicator_of_mem hz,
            Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) r) ⟨ht_pos, htr⟩,
            Set.indicator_of_mem hθ]
          simp
        · have hz : Complex.polarCoord.symm (t, θ) ∉ B := by
            simp [B, Metric.mem_closedBall, dist_zero_right, abs_of_pos ht_pos, htr]
          have hIoc : t ∉ Set.Ioc (0 : ℝ) r := fun h ↦ htr h.2
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hIoc, mul_zero, zero_mul]
      · have hp_not : (t, θ) ∉ polarCoord.target := fun h ↦ hθ h.2
        rw [Set.indicator_of_notMem hp_not, Set.indicator_of_notMem hθ, mul_zero]
    · have hp_not : (t, θ) ∉ polarCoord.target := fun h ↦ ht_pos h.1
      have hIoc : t ∉ Set.Ioc (0 : ℝ) r := fun h ↦ ht_pos h.1
      rw [Set.indicator_of_notMem hp_not, Set.indicator_of_notMem hIoc, zero_mul]
  have hint_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) r)), (0 : ℝ) ≤ t :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ ht.1.le
  have hm₁ : AEMeasurable ((Set.Ioc (0 : ℝ) r).indicator fun t : ℝ ↦ ENNReal.ofReal t) volume :=
    ((measurable_id : Measurable fun t : ℝ ↦ t).ennreal_ofReal.indicator
      measurableSet_Ioc).aemeasurable
  have hm₂ : AEMeasurable ((Set.Ioo (-Real.pi) Real.pi).indicator fun _ : ℝ ↦ (1 : ℝ≥0∞)) volume :=
    ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞)).indicator
      measurableSet_Ioo).aemeasurable
  rw [← lintegral_indicator polarCoord.open_target.measurableSet, hrew, Measure.volume_eq_prod,
    lintegral_prod_mul hm₁ hm₂, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ ↦ t)
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hint_pos,
    ← intervalIntegral.integral_of_le hr, integral_id, zero_pow two_ne_zero, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Uniform probability measure on the closed complex disk `Metric.closedBall (0 : ℂ) (Real.sqrt P)`
of squared radius `P > 0`. -/
def diskUniformMeasure (P : ℝ) (_hP : 0 < P) : Measure ℂ :=
  ((ENNReal.ofReal (Real.pi * P))⁻¹) •
    (volume.restrict (Metric.closedBall (0 : ℂ) (Real.sqrt P)))

/-- Definitional unfolding of `diskUniformMeasure`. -/
lemma diskUniformMeasure_def (P : ℝ) (hP : 0 < P) :
    diskUniformMeasure P hP =
      ((ENNReal.ofReal (Real.pi * P))⁻¹) •
        (volume.restrict (Metric.closedBall (0 : ℂ) (Real.sqrt P))) := rfl

instance (P : ℝ) (hP : 0 < P) : IsProbabilityMeasure (diskUniformMeasure P hP) := ⟨by
  rw [diskUniformMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_closedBall_complex (Real.sqrt_nonneg P), Real.sq_sqrt hP.le]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top⟩

/-- The complement of `Metric.closedBall (0 : ℂ) (Real.sqrt P)` has zero measure under
`diskUniformMeasure P hP`. -/
theorem diskUniformMeasure_closedBall_compl (P : ℝ) (hP : 0 < P) :
    (diskUniformMeasure P hP) (Metric.closedBall (0 : ℂ) (Real.sqrt P))ᶜ = 0 := by
  rw [diskUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty,
    mul_zero]

/-- Almost every point under `diskUniformMeasure P hP` satisfies the peak-power constraint
`Complex.normSq z ≤ P`. -/
theorem ae_normSq_le_of_diskUniformMeasure (P : ℝ) (hP : 0 < P) :
    ∀ᵐ z ∂(diskUniformMeasure P hP), Complex.normSq z ≤ P := by
  filter_upwards [mem_ae_iff.mpr (diskUniformMeasure_closedBall_compl P hP)] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans_eq (Real.sq_sqrt hP.le)

/-- Differential Shannon entropy of `diskUniformMeasure P hP` for `0 < P`:
$h_1(\mathrm{Unif}(D_{\sqrt{P}})) = \log(\pi P)$. -/
theorem diffRenyiEntropyMeasure_diskUniformMeasure (P : ℝ) (hP : 0 < P) :
    diffRenyiEntropyMeasure 1 (diskUniformMeasure P hP) =
      ((Real.log (Real.pi * P) : ℝ) : EReal) := by
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (Real.sqrt P)
  let c : ℝ := (Real.pi * P)⁻¹
  let f : ℂ → ℝ := B.indicator fun _ ↦ c
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_closedBall
  have hwd : diskUniformMeasure P hP = volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
    have hof : (fun z : ℂ ↦ ENNReal.ofReal (f z)) = B.indicator fun _ ↦ ENNReal.ofReal c := by
      ext z; by_cases hz : z ∈ B <;> simp [f, hz]
    rw [hof, withDensity_indicator measurableSet_closedBall, withDensity_const,
      diskUniformMeasure_def, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hint : Integrable (fun z : ℂ ↦ f z * Real.log (f z)) volume := by
    have hrew : (fun z : ℂ ↦ f z * Real.log (f z)) = B.indicator fun _ ↦ c * Real.log c := by
      ext z; by_cases hz : z ∈ B <;> simp [f, hz]
    have hB_lt : volume B < ⊤ := by
      rw [volume_closedBall_complex (Real.sqrt_nonneg P)]; exact ENNReal.ofReal_lt_top
    have hon : IntegrableOn (fun _ : ℂ ↦ c * Real.log c) B volume := by
      rw [integrableOn_const_iff]; exact Or.inr hB_lt
    rw [hrew]; exact (integrable_indicator_iff measurableSet_closedBall).mpr hon
  have hsh : shannonDiffEntropy f = Real.log (Real.pi * P) := by
    have hrew : (fun z : ℂ ↦ f z * Real.log (f z)) = B.indicator fun _ ↦ c * Real.log c := by
      ext z; by_cases hz : z ∈ B <;> simp [f, hz]
    have hpiP : Real.pi * P ≠ 0 := by positivity
    rw [shannonDiffEntropy_def, hrew, integral_indicator_const _ measurableSet_closedBall,
      smul_eq_mul, Measure.real, volume_closedBall_complex (Real.sqrt_nonneg P),
      Real.sq_sqrt hP.le, ENNReal.toReal_ofReal (by positivity)]
    simp only [c, Real.log_inv]; field_simp [hpiP]
  rw [hwd, diffRenyiEntropyMeasure_withDensity_ofReal 1 hf_meas.aemeasurable,
    extendedDiffRenyiEntropy_one_of_integrable
      (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) z)
      hf_meas.aemeasurable hint, hsh]

/-- Variance-homogeneous Shannon entropy power of `diskUniformMeasure P hP` for `0 < P`:
$N_1(\mathrm{Unif}(D_{\sqrt{P}})) = \pi P$. -/
theorem diffRenyiEntropyPowerMeasure_diskUniformMeasure (P : ℝ) (hP : 0 < P) :
    diffRenyiEntropyPowerMeasure 1 (diskUniformMeasure P hP) = ENNReal.ofReal (Real.pi * P) := by
  rw [diffRenyiEntropyPowerMeasure_def, Complex.finrank_real_complex]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, ne_eq, not_false_eq_true,
    div_self, EReal.coe_one, one_mul, diffRenyiEntropyMeasure_diskUniformMeasure P hP,
    EReal.exp_coe, Real.exp_log (show 0 < Real.pi * P by positivity)]

end ComplexMeasures

/-! ### Complex AWGN channel, 2D EPI lower bound, quantization, and coding theorem -/

section ComplexAWGN

/-- Complex additive white Gaussian noise (AWGN) Markov kernel `ℂ ⇝ ℂ` with complex channel gain
`α : ℂ` and per-real-coordinate noise variance `v : ℝ≥0`, mapping
`x ↦ circularGaussianMeasure (α * x) v`. -/
def circularAWGNKernel (α : ℂ) (v : ℝ≥0) : ProbabilityTheory.Kernel ℂ ℂ where
  toFun x := circularGaussianMeasure (α * x) v
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hrew : (fun x : ℂ ↦ circularGaussianMeasure (α * x) v s) =
        fun x : ℂ ↦ ∫⁻ n : ℂ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (n + α * x)
          ∂(circularGaussianMeasure 0 v) := by
      ext x
      rw [← zero_add (α * x), ← circularGaussianMeasure_map_add_const 0 (α * x) v,
        Measure.map_apply (measurable_add_const (α * x)) hs,
        ← lintegral_indicator_one (hs.preimage (measurable_add_const (α * x))), zero_add]
      rfl
    rw [hrew]
    have hmeas_uncurry : Measurable (Function.uncurry fun x n : ℂ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (n + α * x)) := by
      change Measurable fun p : ℂ × ℂ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 + α * p.1)
      exact (measurable_const : Measurable fun _ : ℂ × ℂ ↦ (1 : ℝ≥0∞)).indicator
        (hs.preimage (measurable_snd.add (measurable_const.mul measurable_fst)))
    exact hmeas_uncurry.lintegral_prod_right'

/-- Pointwise evaluation of `circularAWGNKernel α v`. -/
@[simp, grind =]
theorem circularAWGNKernel_apply (α : ℂ) (v : ℝ≥0) (x : ℂ) :
    circularAWGNKernel α v x = circularGaussianMeasure (α * x) v := rfl

instance (α : ℂ) (v : ℝ≥0) : IsMarkovKernel (circularAWGNKernel α v) :=
  ⟨fun x ↦ by rw [circularAWGNKernel_apply]; infer_instance⟩

private lemma compProd_circularAWGNKernel_eq_map (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (α : ℂ) (v : ℝ≥0) :
    μ ⊗ₘ circularAWGNKernel α v =
      (μ.prod (circularGaussianMeasure 0 v)).map (fun p : ℂ × ℂ ↦ (p.1, α * p.1 + p.2)) := by
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply (by fun_prop) hE,
    Measure.prod_apply (hE.preimage (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  rw [circularAWGNKernel_apply, ← zero_add (α * x),
    ← circularGaussianMeasure_map_add_const 0 (α * x) v,
    Measure.map_apply (measurable_add_const _) (measurable_prodMk_left hE)]
  congr 1
  ext n
  simp [add_comm]

private lemma integrable_normSq_circularGaussianMeasure_zero (v : ℝ≥0) :
    Integrable Complex.normSq (circularGaussianMeasure 0 v) ∧
      ∫ n : ℂ, Complex.normSq n ∂(circularGaussianMeasure 0 v) = 2 * (v : ℝ) := by
  have hmeas : Measurable (Complex.normSq : ℂ → ℝ) := by fun_prop
  have hcomp : (Complex.normSq ∘ Complex.measurableEquivRealProd.symm) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext ⟨x, y⟩
    simp [Complex.normSq_apply, sq]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ((measurePreserving_fst (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).integrable_comp
      (by fun_prop)).mpr (memLp_id_gaussianReal 2).integrable_sq
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ((measurePreserving_snd (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).integrable_comp
      (by fun_prop)).mpr (memLp_id_gaussianReal 2).integrable_sq
  have hint_prod : Integrable (Complex.normSq ∘ Complex.measurableEquivRealProd.symm)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    rw [hcomp]
    exact hint1.add hint2
  refine ⟨(integrable_map_measure hmeas.aestronglyMeasurable
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr hint_prod, ?_⟩
  rw [circularGaussianMeasure_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
      hmeas.aestronglyMeasurable]
  change ∫ p : ℝ × ℝ, (Complex.normSq ∘ Complex.measurableEquivRealProd.symm) p
    ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) = 2 * (v : ℝ)
  have h1 : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v))) =
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) :=
    (integral_map measurable_fst.aemeasurable (by fun_prop)).symm.trans
      (congrArg (∫ x : ℝ, x ^ 2 ∂·)
        (measurePreserving_fst (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).map_eq)
  have h2 : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v))) =
      ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 v) :=
    (integral_map measurable_snd.aemeasurable (by fun_prop)).symm.trans
      (congrArg (∫ y : ℝ, y ^ 2 ∂·)
        (measurePreserving_snd (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).map_eq)
  rw [hcomp, integral_add hint1 hint2, h1, h2,
    TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, two_mul]

private noncomputable def unitComplexLinearIsometryEquiv (u : ℂ) (hu : ‖u‖ = 1) :
    ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z ↦ u * z
      invFun := fun z ↦ u⁻¹ * z
      left_inv := fun z ↦ by
        have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
        change u⁻¹ * (u * z) = z; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      right_inv := fun z ↦ by
        have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
        change u * (u⁻¹ * z) = z; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      map_add' := fun z w ↦ mul_add u z w
      map_smul' := fun r z ↦ by simp only [Algebra.smul_def, RingHom.id_apply]; ring }
  norm_map' := fun z ↦ by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

private lemma normSq_sub_mul_le {P : ℝ} (y α x : ℂ) (hx : Complex.normSq x ≤ P) :
    Complex.normSq (y - α * x) ≤ 2 * Complex.normSq y + 2 * Complex.normSq α * P := by
  rw [Complex.normSq_eq_norm_sq] at hx
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 : ‖y - α * x‖ ≤ ‖y‖ + ‖α * x‖ := norm_sub_le y (α * x)
  have h2 : (‖y‖ + ‖α * x‖) ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖α * x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y‖ - ‖α * x‖)]
  have h3 : ‖y - α * x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖α * x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h4 : ‖α * x‖ ^ 2 ≤ ‖α‖ ^ 2 * P := by
    rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  linarith

/-- **2D Shannon–Stam–Lieb mutual-information lower bound for complex AWGN**: for peak squared
radius `P > 0`, per-coordinate noise variance `v > 0`, and complex channel gain `α : ℂ`,
$$\log\Bigl(1 + \frac{P |\alpha|^2}{2 v e}\Bigr) \le I(X; Y), \qquad I(X; Y) < \infty,$$
where $X \sim \mathrm{Unif}(D_{\sqrt{P}})$ and
$Y \mid X = x \sim \mathcal{N}_{\mathbb{C}}(\alpha x, v I_2)$. -/
theorem circularAWGN_mutualInfo_diskUniform_ge (P : ℝ) (hP : 0 < P) (α : ℂ) {v : ℝ≥0}
    (hv : 0 < v) :
    Real.log (1 + P * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1)) ≤
      (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal ∧
    mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v) ≠ ⊤ := by
  by_cases hα : α = 0
  · subst hα
    have hker : circularAWGNKernel 0 v =
        ProbabilityTheory.Kernel.const ℂ (circularGaussianMeasure 0 v) := by ext x s hs; simp
    rw [hker, Measure.compProd_const, mutualInfo_prod]; simp
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  let μX : Measure ℂ := diskUniformMeasure P hP
  let κ : ProbabilityTheory.Kernel ℂ ℂ := circularAWGNKernel α v
  let ρ : Measure (ℂ × ℂ) := μX ⊗ₘ κ
  let μY : Measure ℂ := κ ∘ₘ μX
  let μ₀ : Measure ℂ := circularGaussianMeasure 0 v
  let g : ℂ → ℝ := fun z ↦
    (2 * Real.pi * (v : ℝ))⁻¹ * Real.exp (-Complex.normSq z / (2 * (v : ℝ)))
  let pY : ℂ → ℝ := fun y ↦ ∫ x : ℂ, g (y - α * x) ∂μX
  have hg_cont : Continuous g := by fun_prop
  have hg_pos : ∀ z : ℂ, 0 < g z := fun z ↦ by positivity
  have hg_le : ∀ z : ℂ, g z ≤ (2 * Real.pi * (v : ℝ))⁻¹ := fun z ↦ by
    have hexp : Real.exp (-Complex.normSq z / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Complex.normSq_nonneg z)) (by positivity))
    exact mul_le_of_le_one_right (by positivity) hexp
  have hint_g_sub : ∀ y : ℂ, Integrable (fun x : ℂ ↦ g (y - α * x)) μX := fun y ↦
    Integrable.of_bound (by fun_prop : Continuous fun x : ℂ ↦ g (y - α * x)).aestronglyMeasurable
      (2 * Real.pi * (v : ℝ))⁻¹ (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hg_pos _).le]; exact hg_le _)
  have hpY_cont : Continuous pY := by
    refine continuous_of_dominated (fun y ↦ (hint_g_sub y).aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_pos _).le]; exact hg_le _)
      (integrable_const _) (ae_of_all _ fun x ↦ by fun_prop)
  have hpY_meas : Measurable pY := hpY_cont.measurable
  have hpY_low : ∀ y : ℂ, (2 * Real.pi * (v : ℝ))⁻¹ *
      Real.exp (-(Complex.normSq y + Complex.normSq α * P) / (v : ℝ)) ≤ pY y := fun y ↦ by
    let low : ℝ := (2 * Real.pi * (v : ℝ))⁻¹ *
      Real.exp (-(Complex.normSq y + Complex.normSq α * P) / (v : ℝ))
    have hae_low : ∀ᵐ x ∂μX, low ≤ g (y - α * x) := by
      filter_upwards [ae_normSq_le_of_diskUniformMeasure P hP] with x hxP
      have htri := normSq_sub_mul_le y α x hxP
      have hexp_le : -(Complex.normSq y + Complex.normSq α * P) / (v : ℝ) ≤
          -Complex.normSq (y - α * x) / (2 * (v : ℝ)) := by
        rw [div_le_div_iff₀ hv_pos (by positivity)]
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    calc low = ∫ _ : ℂ, low ∂μX := by simp
      _ ≤ ∫ x : ℂ, g (y - α * x) ∂μX :=
        integral_mono_ae (integrable_const low) (hint_g_sub y) hae_low
  have hpY_pos : ∀ y : ℂ, 0 < pY y := fun y ↦
    lt_of_lt_of_le (by positivity) (hpY_low y)
  have hpY_le : ∀ y : ℂ, pY y ≤ (2 * Real.pi * (v : ℝ))⁻¹ := fun y ↦ by
    calc pY y = ∫ x : ℂ, g (y - α * x) ∂μX := rfl
      _ ≤ ∫ _ : ℂ, (2 * Real.pi * (v : ℝ))⁻¹ ∂μX :=
        integral_mono (hint_g_sub y) (integrable_const _) (fun x ↦ hg_le _)
      _ = (2 * Real.pi * (v : ℝ))⁻¹ := by simp
  have hpY_log_bound : ∀ y : ℂ, |Real.log (pY y)| ≤
      |Real.log (2 * Real.pi * (v : ℝ))| + Complex.normSq α * P / (v : ℝ) +
        Complex.normSq y / (v : ℝ) := fun y ↦ by
    have hlog_low : -Real.log (2 * Real.pi * (v : ℝ)) -
        (Complex.normSq y + Complex.normSq α * P) / (v : ℝ) ≤ Real.log (pY y) := by
      have hlog_eq : Real.log ((2 * Real.pi * (v : ℝ))⁻¹ *
          Real.exp (-(Complex.normSq y + Complex.normSq α * P) / (v : ℝ))) =
          -Real.log (2 * Real.pi * (v : ℝ)) -
            (Complex.normSq y + Complex.normSq α * P) / (v : ℝ) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
      exact hlog_eq ▸ Real.log_le_log (by positivity) (hpY_low y)
    have hlog_up : Real.log (pY y) ≤ -Real.log (2 * Real.pi * (v : ℝ)) :=
      Real.log_inv _ ▸ Real.log_le_log (hpY_pos y) (hpY_le y)
    have hsplit : (Complex.normSq y + Complex.normSq α * P) / (v : ℝ) =
        Complex.normSq y / (v : ℝ) + Complex.normSq α * P / (v : ℝ) := add_div _ _ _
    have hneg_abs : -|Real.log (2 * Real.pi * (v : ℝ))| ≤ -Real.log (2 * Real.pi * (v : ℝ)) :=
      neg_le_neg (le_abs_self _)
    exact abs_le.mpr ⟨by linarith, by
      linarith [le_abs_self (-Real.log (2 * Real.pi * (v : ℝ))),
        abs_neg (Real.log (2 * Real.pi * (v : ℝ)))]⟩
  have hμY_wd : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (pY y)) := by
    ext B hB
    rw [Measure.bind_apply hB κ.aemeasurable, withDensity_apply _ hB, ← lintegral_indicator hB]
    simp_rw [κ, circularAWGNKernel_apply, circularGaussianMeasure_eq_withDensity _ hv,
      withDensity_apply _ hB, ← lintegral_indicator hB]
    have hswap :
        (∫⁻ x : ℂ, ∫⁻ y : ℂ, B.indicator (fun y ↦ ENNReal.ofReal (g (y - α * x))) y ∂volume ∂μX) =
        ∫⁻ y : ℂ, ∫⁻ x : ℂ, B.indicator (fun y ↦ ENNReal.ofReal (g (y - α * x))) y ∂μX ∂volume := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      change Measurable fun p : ℂ × ℂ ↦ B.indicator (fun y ↦ ENNReal.ofReal (g (y - α * p.1))) p.2
      have h_ind : (fun p : ℂ × ℂ ↦ B.indicator (fun y ↦ ENNReal.ofReal (g (y - α * p.1))) p.2) =
          (Set.univ ×ˢ B).indicator (fun p : ℂ × ℂ ↦ ENNReal.ofReal (g (p.2 - α * p.1))) := by
        ext ⟨x, y⟩
        by_cases hy : y ∈ B <;> simp [hy]
      rw [h_ind]
      exact (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ENNReal.ofReal (g (p.2 - α * p.1))).indicator
        (MeasurableSet.univ.prod hB)
    rw [hswap]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      exact (ofReal_integral_eq_lintegral_ofReal (hint_g_sub y)
        (ae_of_all _ fun x ↦ (hg_pos _).le)).symm
    · simp [hy]
  let refMeas : Measure (ℂ × ℂ) := μX.prod volume
  let f₁ : ℂ × ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (g (z.2 - α * z.1))
  let f₂ : ℂ × ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pY z.2)
  have hf₁_meas : Measurable f₁ := by fun_prop
  have hf₂_meas : Measurable f₂ := (hpY_meas.comp measurable_snd).ennreal_ofReal
  have hρ_wd : ρ = refMeas.withDensity f₁ := by
    ext E hE
    rw [Measure.compProd_apply hE, withDensity_apply _ hE, ← lintegral_indicator hE,
      lintegral_prod _ (hf₁_meas.indicator hE).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [circularAWGNKernel_apply, circularGaussianMeasure_eq_withDensity _ hv,
      withDensity_apply _ (measurable_prodMk_left hE),
      ← lintegral_indicator (measurable_prodMk_left hE)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ E
    · have hxy' : y ∈ Prod.mk x ⁻¹' E := hxy
      simp only [Set.indicator_of_mem hxy', Set.indicator_of_mem hxy, f₁, g]
    · simp [hxy]
  have hπ_wd : ρ.fst.prod ρ.snd = refMeas.withDensity f₂ := by
    rw [Measure.fst_compProd μX κ, Measure.snd_compProd μX κ]
    change μX.prod μY = refMeas.withDensity f₂
    rw [hμY_wd]
    ext E hE
    rw [Measure.prod_apply hE, withDensity_apply _ hE, ← lintegral_indicator hE,
      lintegral_prod _ (hf₂_meas.indicator hE).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [withDensity_apply _ (measurable_prodMk_left hE),
      ← lintegral_indicator (measurable_prodMk_left hE)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ E <;> simp [f₂, hxy]
  have hac_ref : refMeas ≪ ρ.fst.prod ρ.snd := by
    rw [hπ_wd]
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    rw [withDensity_apply _ hE, setLIntegral_eq_zero_iff hE hf₂_meas] at hE0
    refine measure_mono_null ?_ (ae_iff.mp hE0)
    intro z hz h
    exact (ENNReal.ofReal_pos.mpr (hpY_pos z.2)).ne' (h hz)
  have hρ_ac_ref : ρ ≪ refMeas := hρ_wd ▸ withDensity_absolutelyContinuous refMeas f₁
  have hπ_ac_ref : ρ.fst.prod ρ.snd ≪ refMeas := hπ_wd ▸ withDensity_absolutelyContinuous refMeas f₂
  have hρπ : ρ ≪ ρ.fst.prod ρ.snd := hρ_ac_ref.trans hac_ref
  have hllr_ae : llr ρ (ρ.fst.prod ρ.snd) =ᵐ[ρ]
      fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1)) - Real.log (pY z.2) := by
    have hdiv : ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[ρ.fst.prod ρ.snd]
        fun z ↦ ρ.rnDeriv refMeas z / (ρ.fst.prod ρ.snd).rnDeriv refMeas z :=
      Measure.rnDeriv_eq_div hρ_ac_ref hπ_ac_ref
    have hrn1 : ρ.rnDeriv refMeas =ᵐ[refMeas] f₁ := by
      rw [hρ_wd]; exact Measure.rnDeriv_withDensity refMeas hf₁_meas
    have hrn2 : (ρ.fst.prod ρ.snd).rnDeriv refMeas =ᵐ[refMeas] f₂ := by
      rw [hπ_wd]; exact Measure.rnDeriv_withDensity refMeas hf₂_meas
    have hrn_eq : ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[ρ] fun z ↦ f₁ z / f₂ z := by
      filter_upwards [hρπ.ae_le hdiv, hρπ.ae_le (hπ_ac_ref.ae_le hrn1),
        hρπ.ae_le (hπ_ac_ref.ae_le hrn2)] with z hz h1 h2
      rw [hz, h1, h2]
    filter_upwards [hrn_eq] with z hz
    rw [llr_def]
    dsimp only
    rw [hz, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hg_pos _).le, ENNReal.toReal_ofReal (hpY_pos _).le,
      Real.log_div (hg_pos _).ne' (hpY_pos _).ne']
  let PΩ : Measure (ℂ × ℂ) := μX.prod μ₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, α * p.1 + p.2)
  let S_sum : ℂ × ℂ → ℂ := fun p ↦ α * p.1 + p.2
  have hρ_map : ρ = PΩ.map Φ := compProd_circularAWGNKernel_eq_map μX α v
  have hμY_map : μY = PΩ.map S_sum := by
    have hsnd : μY = ρ.map Prod.snd := (Measure.snd_compProd μX κ).symm
    rw [hsnd, hρ_map, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  obtain ⟨hint_normSq_μ₀, hint_normSq_μ₀_val⟩ := integrable_normSq_circularGaussianMeasure_zero v
  have hint_normSq_p1 : Integrable (fun p : ℂ × ℂ ↦ Complex.normSq p.1) PΩ :=
    ((measurePreserving_fst (μ := μX) (ν := μ₀)).integrable_comp (by fun_prop)).mpr
      (Integrable.of_bound (by fun_prop : Measurable Complex.normSq).aestronglyMeasurable P
        (ae_normSq_le_of_diskUniformMeasure P hP |>.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (Complex.normSq_nonneg x)]; exact hx))
  have hint_normSq_p2 : Integrable (fun p : ℂ × ℂ ↦ Complex.normSq p.2) PΩ :=
    ((measurePreserving_snd (μ := μX) (ν := μ₀)).integrable_comp (by fun_prop)).mpr hint_normSq_μ₀
  have hint_log_g : Integrable (fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1))) ρ ∧
      ∫ z : ℂ × ℂ, Real.log (g (z.2 - α * z.1)) ∂ρ =
        -Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
    have hmeas_lg : Measurable fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1)) := by fun_prop
    have hcomp_lg : (fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1))) ∘ Φ =
        fun p : ℂ × ℂ ↦ -Real.log (2 * Real.pi * (v : ℝ)) -
          (2 * (v : ℝ))⁻¹ * Complex.normSq p.2 := by
      ext p
      dsimp only [Φ, g, Function.comp_apply]
      have hsub : (α * p.1 + p.2) - α * p.1 = p.2 := by ring
      rw [hsub, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
    have hint_PΩ : Integrable ((fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1))) ∘ Φ) PΩ := by
      rw [hcomp_lg]
      exact (integrable_const _).sub (hint_normSq_p2.const_mul _)
    have hint_ρ : Integrable (fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1))) ρ := by
      rw [hρ_map]
      exact (integrable_map_measure hmeas_lg.aestronglyMeasurable
        (by fun_prop : Measurable Φ).aemeasurable).mpr hint_PΩ
    refine ⟨hint_ρ, ?_⟩
    rw [hρ_map, integral_map (by fun_prop : Measurable Φ).aemeasurable
      hmeas_lg.aestronglyMeasurable]
    change ∫ p : ℂ × ℂ, ((fun z : ℂ × ℂ ↦ Real.log (g (z.2 - α * z.1))) ∘ Φ) p ∂PΩ = _
    have hsnd_int : (∫ p : ℂ × ℂ, Complex.normSq p.2 ∂PΩ) = ∫ n : ℂ, Complex.normSq n ∂μ₀ := by
      rw [← (measurePreserving_snd (μ := μX) (ν := μ₀)).map_eq,
        integral_map measurable_snd.aemeasurable (by fun_prop)]
    rw [hcomp_lg, integral_sub (integrable_const _) (hint_normSq_p2.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      hsnd_int, hint_normSq_μ₀_val]
    have h2piv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
    rw [show 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi * (v : ℝ)) * Real.exp 1 by ring,
      Real.log_mul h2piv.ne' (Real.exp_pos 1).ne', Real.log_exp]
    field_simp [hv_pos.ne']
    ring
  have hint_normSq_μY : Integrable Complex.normSq μY := by
    have hmeas : Measurable (Complex.normSq : ℂ → ℝ) := by fun_prop
    rw [hμY_map, integrable_map_measure hmeas.aestronglyMeasurable
      (by fun_prop : Measurable S_sum).aemeasurable]
    refine ((hint_normSq_p1.const_mul (2 * Complex.normSq α)).add
      (hint_normSq_p2.const_mul 2)).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    have htri := normSq_sub_mul_le p.2 (-α) p.1 le_rfl
    have heq1 : p.2 - (-α) * p.1 = S_sum p := by simp [S_sum, sub_neg_eq_add, add_comm]
    have heq2 : Complex.normSq (-α) = Complex.normSq α := by simp
    rw [heq1, heq2] at htri
    linarith
  have hint_log_μY : Integrable (fun y : ℂ ↦ Real.log (pY y)) μY := by
    have hdom : Integrable (fun y : ℂ ↦
        (|Real.log (2 * Real.pi * (v : ℝ))| + Complex.normSq α * P / (v : ℝ)) +
          (v : ℝ)⁻¹ * Complex.normSq y) μY :=
      (integrable_const _).add (hint_normSq_μY.const_mul _)
    refine hdom.mono' (hpY_cont.log fun y ↦ (hpY_pos y).ne').aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hdiv : Complex.normSq y / (v : ℝ) = (v : ℝ)⁻¹ * Complex.normSq y := div_eq_inv_mul _ _
    linarith [hpY_log_bound y, hdiv]
  have hint_mul_log_pY : Integrable (fun y : ℂ ↦ pY y * Real.log (pY y)) volume ∧
      ∫ y : ℂ, pY y * Real.log (pY y) ∂volume = ∫ y : ℂ, Real.log (pY y) ∂μY := by
    have hacY : μY ≪ volume := by rw [hμY_wd]; exact withDensity_absolutelyContinuous _ _
    have hrnY : (fun y : ℂ ↦ (μY.rnDeriv volume y).toReal) =ᵐ[volume] pY := by
      have hrn : μY.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (pY y) := by
        rw [hμY_wd]; exact Measure.rnDeriv_withDensity volume hpY_meas.ennreal_ofReal
      filter_upwards [hrn] with y hy
      rw [hy, ENNReal.toReal_ofReal (hpY_pos y).le]
    have hint1 : Integrable (fun y : ℂ ↦ (μY.rnDeriv volume y).toReal * Real.log (pY y)) volume :=
      (integrable_toReal_rnDeriv_mul_iff hacY).mpr hint_log_μY
    refine ⟨hint1.congr (hrnY.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]), ?_⟩
    rw [← integral_toReal_rnDeriv_mul hacY]
    exact integral_congr_ae (hrnY.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hint_log_snd : Integrable (fun z : ℂ × ℂ ↦ Real.log (pY z.2)) ρ ∧
      ∫ z : ℂ × ℂ, Real.log (pY z.2) ∂ρ = -shannonDiffEntropy pY := by
    have hsnd : μY = ρ.map Prod.snd := (Measure.snd_compProd μX κ).symm
    have hmeas_lp : Measurable fun y : ℂ ↦ Real.log (pY y) :=
      (hpY_cont.log fun y ↦ (hpY_pos y).ne').measurable
    have hint_ρ : Integrable (fun z : ℂ × ℂ ↦ Real.log (pY z.2)) ρ :=
      (integrable_map_measure hmeas_lp.aestronglyMeasurable measurable_snd.aemeasurable).mp
        (hsnd ▸ hint_log_μY)
    refine ⟨hint_ρ, ?_⟩
    have hint_eq : ∫ z : ℂ × ℂ, Real.log (pY z.2) ∂ρ = ∫ y : ℂ, Real.log (pY y) ∂μY := by
      rw [hsnd, integral_map measurable_snd.aemeasurable hmeas_lp.aestronglyMeasurable]
    rw [hint_eq, ← hint_mul_log_pY.2, shannonDiffEntropy_def, neg_neg]
  have hint_llr : Integrable (llr ρ (ρ.fst.prod ρ.snd)) ρ :=
    (hint_log_g.1.sub hint_log_snd.1).congr hllr_ae.symm
  have hmi_ne_top : mutualInfo ρ ≠ ⊤ := by
    rw [mutualInfo_def]; exact klDiv_ne_top hρπ hint_llr
  have hmi_toReal : (mutualInfo ρ).toReal =
      shannonDiffEntropy pY - Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
    rw [mutualInfo_def, toReal_klDiv_of_measure_eq hρπ (by simp),
      integral_congr_ae hllr_ae, integral_sub hint_log_g.1 hint_log_snd.1,
      hint_log_g.2, hint_log_snd.2]
    ring
  have hN_Y : diffRenyiEntropyPowerMeasure 1 μY =
      ENNReal.ofReal (Real.exp (shannonDiffEntropy pY)) := by
    rw [diffRenyiEntropyPowerMeasure_def, Complex.finrank_real_complex]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, ne_eq, not_false_eq_true,
      div_self, EReal.coe_one, one_mul, hμY_wd,
      diffRenyiEntropyMeasure_withDensity_ofReal 1 hpY_meas.aemeasurable,
      extendedDiffRenyiEntropy_one_of_integrable
        (ae_of_all _ fun y ↦ (hpY_pos y).le) hpY_meas.aemeasurable hint_mul_log_pY.1,
      EReal.exp_coe]
  have hprob_map : IsProbabilityMeasure (μX.map (α * ·)) := ⟨by
    rw [Measure.map_apply (measurable_const_mul α) .univ, Set.preimage_univ, measure_univ]⟩
  let P2_fam : Fin 2 → Measure ℂ := ![μX.map (α * ·), μ₀]
  have hP2_prob : ∀ i : Fin 2, IsProbabilityMeasure (P2_fam i) := fun i ↦ by
    fin_cases i
    · dsimp only [P2_fam, Matrix.cons_val_zero]; exact hprob_map
    · change IsProbabilityMeasure μ₀; exact inferInstance
  let P2 : Measure (Fin 2 → ℂ) := Measure.pi P2_fam
  have hP2_isProb : IsProbabilityMeasure P2 := Measure.pi.instIsProbabilityMeasure P2_fam
  let Z : Fin 2 → (Fin 2 → ℂ) → ℂ := fun i ω ↦ ω i
  have hZ_meas : ∀ i : Fin 2, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hmarg : ∀ i : Fin 2, P2.map (Z i) = P2_fam i := fun i ↦ by
    change (Measure.pi P2_fam).map (Function.eval i) = P2_fam i
    rw [Measure.pi_map_eval, Finset.prod_eq_one (fun j _ ↦ measure_univ), one_smul]
  have hIndep : ProbabilityTheory.iIndepFun Z P2 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ_meas i).aemeasurable)]
    have hmap_id : P2.map (fun ω (i : Fin 2) ↦ ω i) = P2 := Measure.map_id
    have hpi_eq : Measure.pi (fun i : Fin 2 ↦ P2.map (Z i)) = P2 := by
      change Measure.pi (fun i : Fin 2 ↦ P2.map (Z i)) = Measure.pi P2_fam
      congr 1; ext1 i; exact hmarg i
    rw [hmap_id, hpi_eq]
  have hmap0 : P2.map (Z 0) = μX.map (α * ·) := hmarg 0
  have hmap1 : P2.map (Z 1) = μ₀ := hmarg 1
  have hmap_sum : P2.map (fun ω ↦ ∑ i : Fin 2, Z i ω) = μY := by
    let e2 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℂ)
    have hmp2 : P2 = ((μX.map (α * ·)).prod μ₀).map e2.symm :=
      (measurePreserving_piFinTwo P2_fam).symm.map_eq.symm
    have hprod_map : (μX.map (α * ·)).prod μ₀ = PΩ.map (Prod.map (α * ·) id) := by
      rw [← Measure.map_prod_map μX μ₀ (measurable_const_mul α) measurable_id, Measure.map_id]
    rw [hmp2, Measure.map_map (by fun_prop) e2.symm.measurable,
      hprod_map, Measure.map_map (by fun_prop) (by fun_prop), hμY_map]
    congr 1
    ext ⟨x, n⟩
    simp [Z, S_sum, Fin.sum_univ_two, e2]
  have hN_Z0 : diffRenyiEntropyPowerMeasure 1 (P2.map (Z 0)) =
      ENNReal.ofReal (Complex.normSq α * (Real.pi * P)) := by
    let r : ℝ := ‖α‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hα
    let u : ℂ := (r⁻¹ : ℝ) • α
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    let eu : ℂ ≃ₗᵢ[ℝ] ℂ := unitComplexLinearIsometryEquiv u hu_norm
    have hcomp_mul : (fun z : ℂ ↦ α * z) = (fun z : ℂ ↦ r • z) ∘ eu := by
      ext z
      dsimp only [Function.comp_apply, eu, unitComplexLinearIsometryEquiv,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_toLinearMap, u]
      change α * z = r • ((r⁻¹ : ℝ) • α * z)
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hr_pos.ne', map_one, one_mul]
    rw [hmap0, hcomp_mul, ← Measure.map_map (measurable_const_smul r) eu.continuous.measurable,
      diffRenyiEntropyPowerMeasure_map_smul hr_pos.ne' 1 (μX.map eu),
      diffRenyiEntropyPowerMeasure_map_linearIsometryEquiv 1 eu μX,
      diffRenyiEntropyPowerMeasure_diskUniformMeasure P hP, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1; rw [Complex.normSq_eq_norm_sq]
  have hN_Z1 : diffRenyiEntropyPowerMeasure 1 (P2.map (Z 1)) =
      ENNReal.ofReal (2 * Real.pi * Real.exp 1 * (v : ℝ)) :=
    hmap1 ▸ diffRenyiEntropyPowerMeasure_circularGaussianMeasure 0 hv
  have hepi := sum_diffRenyiEntropyPowerMeasure_one_le_of_iIndepFun hIndep
    (fun i ↦ (hZ_meas i).aemeasurable)
  have hterm1_nn : 0 ≤ Complex.normSq α * (Real.pi * P) :=
    mul_nonneg (Complex.normSq_nonneg α) (mul_nonneg Real.pi_pos.le hP.le)
  have hterm2_nn : 0 ≤ 2 * Real.pi * Real.exp 1 * (v : ℝ) := by positivity
  rw [Fin.sum_univ_two, hN_Z0, hN_Z1, hmap_sum, hN_Y,
    ← ENNReal.ofReal_add hterm1_nn hterm2_nn,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hepi
  have hsum_pos : 0 < Complex.normSq α * (Real.pi * P) + 2 * Real.pi * Real.exp 1 * (v : ℝ) :=
    add_pos_of_nonneg_of_pos hterm1_nn (by positivity)
  have hlog_le : Real.log (Complex.normSq α * (Real.pi * P) +
      2 * Real.pi * Real.exp 1 * (v : ℝ)) ≤ shannonDiffEntropy pY := by
    calc Real.log (Complex.normSq α * (Real.pi * P) + 2 * Real.pi * Real.exp 1 * (v : ℝ))
        ≤ Real.log (Real.exp (shannonDiffEntropy pY)) := Real.log_le_log hsum_pos hepi
      _ = shannonDiffEntropy pY := Real.log_exp _
  refine ⟨?_, hmi_ne_top⟩
  rw [hmi_toReal]
  have hdiv_eq : 1 + P * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1) =
      (Complex.normSq α * (Real.pi * P) + 2 * Real.pi * Real.exp 1 * (v : ℝ)) /
        (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hpi, hexp1, hv_pos.ne']
    ring
  rw [hdiv_eq, Real.log_div hsum_pos.ne' (by positivity)]
  linarith

@[instance_reducible]
private def finDiscreteMetricSpace (m : ℕ) : MetricSpace (Fin m) :=
  MetricSpace.ofDistTopology (fun i j ↦ if i = j then 0 else 1)
    (fun _ ↦ by simp)
    (fun i j ↦ by split_ifs <;> simp_all [eq_comm])
    (fun i j k ↦ by split_ifs <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      split_ifs at hy with h
      · exact h ▸ hx
      · norm_num at hy⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun i j h ↦ by split_ifs at h <;> simp_all)

private lemma exists_discrete_diskInput_lt_mutualInfo {P : ℝ} (hP : 0 < P) (α : ℂ) {v : ℝ≥0}
    (hv : 0 < v) {r₂ : ℝ} (hr₂_nn : 0 ≤ r₂)
    (hr₂ : r₂ < (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal) :
    ∃ (N_in : ℕ) (c : Fin (N_in + 1) → ℂ)
      (_ : ∀ i, Complex.normSq (c i) ≤ P) (p : PMF (Fin (N_in + 1))),
      ENNReal.ofReal r₂ <
        mutualInfo ((p.toMeasure.map c) ⊗ₘ circularAWGNKernel α v) := by
  classical
  let μX : Measure ℂ := diskUniformMeasure P hP
  let κ : ProbabilityTheory.Kernel ℂ ℂ := circularAWGNKernel α v
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (Real.sqrt P)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (Real.sqrt P)
  have h0K : (0 : ℂ) ∈ K := Metric.mem_closedBall_self (Real.sqrt_nonneg P)
  choose N E hEm hEd hEu hKcov hdiam hbdd _ using fun k : ℕ ↦
    exists_null_frontier_partition_of_isCompact μX μX hK_comp
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  let x_rep : (k : ℕ) → Fin (N k + 1) → ℂ := fun k i ↦
    if h : (E k i ∩ K).Nonempty then h.some else 0
  have hx_mem : ∀ k i, x_rep k i ∈ K := fun k i ↦ by
    dsimp only [x_rep]; split_ifs with h
    · exact h.some_mem.2
    · exact h0K
  have hdisj : ∀ k, Set.PairwiseDisjoint (Finset.univ : Finset (Fin (N k + 1))) (E k) :=
    fun k _ _ _ _ hne ↦ hEd k hne
  have hunion : ∀ k, (⋃ i ∈ (Finset.univ : Finset (Fin (N k + 1))), E k i) = Set.univ :=
    fun k ↦ by simpa using hEu k
  have hsum_part : ∀ k, (∑ i : Fin (N k + 1), μX (E k i)) = 1 := fun k ↦ by
    rw [← measure_biUnion_finset (hdisj k) (fun i _ ↦ hEm k i), hunion k, measure_univ]
  let p_in : (k : ℕ) → PMF (Fin (N k + 1)) := fun k ↦
    PMF.ofFintype (fun i ↦ μX (E k i)) (hsum_part k)
  let ν : ℕ → Measure ℂ := fun k ↦ (p_in k).toMeasure.map (x_rep k)
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ ⟨by
    rw [Measure.map_apply (measurable_of_countable _) .univ, Set.preimage_univ, measure_univ]⟩
  let ν_pm : ℕ → ProbabilityMeasure ℂ := fun k ↦ ⟨ν k, hν_prob k⟩
  let μX_pm : ProbabilityMeasure ℂ := ⟨μX, inferInstance⟩
  have hν_tendsto : Tendsto ν_pm atTop (𝓝 μX_pm) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous φ.continuous.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hk_bound : 2 * (1 / ((k : ℝ) + 1)) < δ := by
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith
    have hint_ν : ∫ z : ℂ, φ z ∂(ν k) =
        ∑ i : Fin (N k + 1), (μX (E k i)).toReal * φ (x_rep k i) := by
      rw [integral_map (measurable_of_countable _).aemeasurable φ.continuous.aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.ofFintype_apply]
    have hint_μX : ∫ z : ℂ, φ z ∂μX = ∑ i : Fin (N k + 1), ∫ z in E k i, φ z ∂μX := by
      rw [← setIntegral_univ, ← hunion k,
        integral_biUnion_finset Finset.univ (fun i _ ↦ hEm k i) (hdisj k)
          (fun i _ ↦ (φ.integrable μX).integrableOn)]
    have hdiff_eq : (∫ z : ℂ, φ z ∂(ν k)) - (∫ z : ℂ, φ z ∂μX) =
        ∑ i : Fin (N k + 1), ∫ z in E k i, (φ (x_rep k i) - φ z) ∂μX := by
      rw [hint_ν, hint_μX, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (μX (E k i)).toReal * φ (x_rep k i) = ∫ _ in E k i, φ (x_rep k i) ∂μX from by
        rw [setIntegral_const, smul_eq_mul]; rfl,
        ← integral_sub ((integrable_const _).integrableOn) (φ.integrable μX |>.integrableOn)]
    have hterm_le : ∀ i : Fin (N k + 1),
        ‖∫ z in E k i, (φ (x_rep k i) - φ z) ∂μX‖ ≤ (ε / 2) * μX.real (E k i) := fun i ↦ by
      have hint_sub : IntegrableOn (fun z : ℂ ↦ φ (x_rep k i) - φ z) (E k i) μX :=
        ((integrable_const _).sub (φ.integrable μX)).integrableOn
      have hsplit := (integral_inter_add_sdiff (t := K) measurableSet_closedBall hint_sub).symm
      have hint_diff_zero : ∫ z in E k i \ K, (φ (x_rep k i) - φ z) ∂μX = 0 := by
        have hzero : μX (E k i \ K) = 0 :=
          measure_mono_null (fun (_ : ℂ) hz ↦ hz.2) (diskUniformMeasure_closedBall_compl P hP)
        rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
      rw [hsplit, hint_diff_zero, add_zero]
      calc ‖∫ z in E k i ∩ K, (φ (x_rep k i) - φ z) ∂μX‖
          ≤ ∫ z in E k i ∩ K, ‖φ (x_rep k i) - φ z‖ ∂μX := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in E k i ∩ K, (ε / 2) ∂μX := by
          refine setIntegral_mono_on (hint_sub.mono_set Set.inter_subset_left).norm
            (integrable_const _).integrableOn ((hEm k i).inter measurableSet_closedBall)
            fun z hz ↦ ?_
          have hne : (E k i ∩ K).Nonempty := ⟨z, hz⟩
          have hx_mem_cell : x_rep k i ∈ E k i ∩ K := by
            dsimp only [x_rep]; rw [dite_eq_left hne]; exact hne.some_mem
          obtain ⟨j, hj_mem⟩ := mem_iUnion.mp (hKcov k hz.2)
          have hij : i = j.castSucc := by
            by_contra hne_ij; exact (hEd k hne_ij).le_bot ⟨hz.1, hj_mem⟩
          have hdist_le : dist (x_rep k i) z ≤ 2 * (1 / ((k : ℝ) + 1)) :=
            (Metric.dist_le_diam_of_mem (hbdd k j) (hij ▸ hx_mem_cell.1) hj_mem).trans
              (hdiam k j)
          exact (hδ (x_rep k i) hx_mem_cell.2 z hz.2 (hdist_le.trans_lt hk_bound)).le
        _ = (ε / 2) * μX.real (E k i ∩ K) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / 2) * μX.real (E k i) :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (half_pos hε).le
    change ‖(∫ z : ℂ, φ z ∂(ν k)) - (∫ z : ℂ, φ z ∂μX)‖ < ε
    rw [hdiff_eq]
    calc ‖∑ i : Fin (N k + 1), ∫ z in E k i, (φ (x_rep k i) - φ z) ∂μX‖
        ≤ ∑ i : Fin (N k + 1), ‖∫ z in E k i, (φ (x_rep k i) - φ z) ∂μX‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (N k + 1), (ε / 2) * μX.real (E k i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (ε / 2) * ∑ i : Fin (N k + 1), μX.real (E k i) := (Finset.mul_sum _ _ _).symm
      _ = (ε / 2) * 1 := by
        simp only [Measure.real]
        rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μX (E k i)), hsum_part k]
        simp
      _ < ε := by linarith
  let μ₀_pm : ProbabilityMeasure ℂ := ⟨circularGaussianMeasure 0 v, inferInstance⟩
  let T : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, α * p.1 + p.2)
  have hT_cont : Continuous T := by fun_prop
  let ρ_pm : ℕ → ProbabilityMeasure (ℂ × ℂ) := fun k ↦ ((ν_pm k).prod μ₀_pm).map T
  let ρ_lim : ProbabilityMeasure (ℂ × ℂ) := (μX_pm.prod μ₀_pm).map T
  have hρ_tendsto : Tendsto ρ_pm atTop (𝓝 ρ_lim) :=
    ((ProbabilityMeasure.continuous_map hT_cont).comp
      (ProbabilityMeasure.continuous_prod.comp
        (continuous_id.prodMk continuous_const))).continuousAt.tendsto.comp hν_tendsto
  let σ_pm : ℕ → ProbabilityMeasure (ℂ × ℂ) := fun k ↦
    ((ρ_pm k).map Prod.fst).prod ((ρ_pm k).map Prod.snd)
  let σ_lim : ProbabilityMeasure (ℂ × ℂ) := (ρ_lim.map Prod.fst).prod (ρ_lim.map Prod.snd)
  have hσ_tendsto : Tendsto σ_pm atTop (𝓝 σ_lim) :=
    (ProbabilityMeasure.continuous_prod.comp
      ((ProbabilityMeasure.continuous_map continuous_fst).prodMk
        (ProbabilityMeasure.continuous_map continuous_snd))).continuousAt.tendsto.comp hρ_tendsto
  have hkl_pm_eq : ∀ μ_pm : ProbabilityMeasure ℂ,
      klDiv ((μ_pm.prod μ₀_pm).map T : Measure (ℂ × ℂ))
        ((((μ_pm.prod μ₀_pm).map T).map Prod.fst).prod
          (((μ_pm.prod μ₀_pm).map T).map Prod.snd) : Measure (ℂ × ℂ)) =
        mutualInfo ((μ_pm : Measure ℂ) ⊗ₘ κ) := fun μ_pm ↦ by
    have hρ_eq : ((μ_pm.prod μ₀_pm).map T : Measure (ℂ × ℂ)) = (μ_pm : Measure ℂ) ⊗ₘ κ := by
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
      exact (compProd_circularAWGNKernel_eq_map (μ_pm : Measure ℂ) α v).symm
    have hσ_eq : ((((μ_pm.prod μ₀_pm).map T).map Prod.fst).prod
        (((μ_pm.prod μ₀_pm).map T).map Prod.snd) : Measure (ℂ × ℂ)) =
        ((μ_pm : Measure ℂ) ⊗ₘ κ).fst.prod ((μ_pm : Measure ℂ) ⊗ₘ κ).snd := by
      change (((μ_pm.prod μ₀_pm).map T : Measure (ℂ × ℂ)).map Prod.fst).prod
        (((μ_pm.prod μ₀_pm).map T : Measure (ℂ × ℂ)).map Prod.snd) = _
      rw [hρ_eq]; rfl
    rw [hρ_eq, hσ_eq, mutualInfo_def]
  have hlim_lt : ENNReal.ofReal r₂ <
      klDiv (ρ_lim : Measure (ℂ × ℂ)) (σ_lim : Measure (ℂ × ℂ)) := by
    rw [hkl_pm_eq μX_pm]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hr₂_nn
      (circularAWGN_mutualInfo_diskUniform_ge P hP α hv).2).mpr hr₂
  have hopen : IsOpen {p : ProbabilityMeasure (ℂ × ℂ) × ProbabilityMeasure (ℂ × ℂ) |
      ENNReal.ofReal r₂ < klDiv (p.1 : Measure (ℂ × ℂ)) (p.2 : Measure (ℂ × ℂ))} :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.isOpen_preimage (ENNReal.ofReal r₂)
  obtain ⟨k, hk⟩ := ((hρ_tendsto.prodMk_nhds hσ_tendsto).eventually
    (hopen.mem_nhds hlim_lt)).exists
  rw [show klDiv (ρ_pm k : Measure (ℂ × ℂ)) (σ_pm k : Measure (ℂ × ℂ)) =
      mutualInfo (ν k ⊗ₘ κ) from hkl_pm_eq (ν_pm k)] at hk
  refine ⟨N k, x_rep k, fun i ↦ ?_, p_in k, hk⟩
  have hmem := hx_mem k i
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hmem 2).trans_eq (Real.sq_sqrt hP.le)

/-- Finite-alphabet input/output quantization approximation for `circularAWGNKernel α v` below the
disk-uniform mutual information threshold. -/
theorem exists_quantized_lt_infoCapacity_of_lt_mutualInfo {P : ℝ} (hP : 0 < P) {v : ℝ≥0}
    (hv : 0 < v) (α : ℂ) {R : ℝ}
    (hR : R <
      (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal / Real.log 2) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (c : ι → ℂ)
      (_ : ∀ i, Complex.normSq (c i) ≤ P) (N_out : ℕ) (q : ℂ → Fin N_out)
      (_ : Measurable q),
      R < infoCapacity (quantizedDiscreteChannel (circularAWGNKernel α v) c q) := by
  classical
  by_cases hR0 : R < 0
  · refine ⟨Fin 1, inferInstance, ⟨0⟩, fun _ ↦ 0, fun _ ↦ by simp [hP.le], 1, fun _ ↦ 0,
      measurable_const, lt_of_lt_of_le hR0 (infoCapacity_nonneg _)⟩
  push Not at hR0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr₀ : R * Real.log 2 <
      (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal :=
    (lt_div_iff₀ hlog2).mp hR
  set I_full : ℝ := (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal
  set r₁ : ℝ := (2 * (R * Real.log 2) + I_full) / 3
  set r₂ : ℝ := (R * Real.log 2 + 2 * I_full) / 3
  have hr₀_nn : 0 ≤ R * Real.log 2 := mul_nonneg hR0 hlog2.le
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₀_lt_r₁ : R * Real.log 2 < r₁ := by dsimp [r₁]; linarith
  have hr₂_lt_I : r₂ < I_full := by dsimp [r₂]; linarith
  have hr₁_nn : 0 ≤ r₁ := le_trans hr₀_nn hr₀_lt_r₁.le
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁_nn hr₁_lt_r₂
  obtain ⟨N_in, c, hc_pow, p, hmi_disc⟩ :=
    exists_discrete_diskInput_lt_mutualInfo hP α hv hr₂_pos.le hr₂_lt_I
  let ι := Fin (N_in + 1)
  let κ : ProbabilityTheory.Kernel ℂ ℂ := circularAWGNKernel α v
  let κ_disc : ProbabilityTheory.Kernel ι ℂ := κ.comap c (measurable_of_countable c)
  let ρ_tilde : Measure (ι × ℂ) := p.toMeasure ⊗ₘ κ_disc
  let π_tilde : Measure (ι × ℂ) := ρ_tilde.fst.prod ρ_tilde.snd
  have hmi_tilde : ENNReal.ofReal r₂ < klDiv ρ_tilde π_tilde := by
    let Φ₁ : ι × ℂ → ℂ × ℂ := fun z ↦ (c z.1, z.2)
    have hΦ₁_meas : Measurable Φ₁ := (measurable_of_countable c).prodMap measurable_id
    have hmap_ρ : ρ_tilde.map Φ₁ = (p.toMeasure.map c) ⊗ₘ κ := by
      ext E hE
      rw [Measure.map_apply hΦ₁_meas hE, Measure.compProd_apply hE,
        Measure.compProd_apply (hE.preimage hΦ₁_meas)]
      have hpre : ∀ a : ι, Prod.mk a ⁻¹' (Φ₁ ⁻¹' E) = Prod.mk (c a) ⁻¹' E := fun _ ↦ rfl
      simp_rw [κ_disc, Kernel.comap_apply, hpre]
      exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hE)
        (measurable_of_countable c)).symm
    have hmap_π : π_tilde.map Φ₁ =
        ((p.toMeasure.map c) ⊗ₘ κ).fst.prod ((p.toMeasure.map c) ⊗ₘ κ).snd := by
      have hfst : ρ_tilde.fst = p.toMeasure := Measure.fst_compProd p.toMeasure κ_disc
      have hsnd : ρ_tilde.snd = ((p.toMeasure.map c) ⊗ₘ κ).snd := by
        ext B hB
        rw [Measure.snd_compProd, Measure.snd_compProd, Measure.bind_apply hB κ_disc.aemeasurable,
          Measure.bind_apply hB κ.aemeasurable]
        simp_rw [κ_disc, Kernel.comap_apply]
        exact (lintegral_map (Kernel.measurable_coe κ hB) (measurable_of_countable c)).symm
      have hΦ₁_prod : Φ₁ = Prod.map c id := rfl
      change (ρ_tilde.fst.prod ρ_tilde.snd).map Φ₁ = _
      rw [hfst, hsnd, hΦ₁_prod,
        ← Measure.map_prod_map _ _ (measurable_of_countable c) measurable_id, Measure.map_id,
        Measure.fst_compProd]
    have hdp := klDiv_map_le ρ_tilde π_tilde hΦ₁_meas
    rw [hmap_ρ, hmap_π, ← mutualInfo_def] at hdp
    exact lt_of_lt_of_le hmi_disc hdp
  obtain ⟨M, P_out, cov, hPm, hPd, hPu, _, _, hKcov, hdiam, hbdd⟩ :=
    MeasureTheory.exists_monotone_null_frontier_partition_seq ρ_tilde.snd π_tilde.snd
      (fun m : ℕ ↦ Metric.closedBall (0 : ℂ) (m : ℝ))
      (fun m : ℕ ↦ isCompact_closedBall 0 (m : ℝ))
      (fun m : ℕ ↦ 1 / ((m : ℝ) + 1))
      (fun m : ℕ ↦ by positivity)
  let _ : MetricSpace ι := finDiscreteMetricSpace (N_in + 1)
  let _ : MetricSpace (ι × ℂ) := Prod.metricSpaceMax
  have _ : BorelSpace (ι × ℂ) := inferInstance
  let N_prod : ℕ → ℕ := fun m ↦ N_in * (M m + 1) + M m
  have hN_prod : ∀ m, N_prod m + 1 = (N_in + 1) * (M m + 1) := fun m ↦ by dsimp [N_prod]; ring
  let e_prod : (m : ℕ) → Fin (N_prod m + 1) ≃ ι × Fin (M m + 1) := fun m ↦
    (finCongr (hN_prod m)).trans finProdFinEquiv.symm
  let Q : (m : ℕ) → Fin (N_prod m + 1) → Set (ι × ℂ) := fun m idx ↦
    {(e_prod m idx).1} ×ˢ P_out m (e_prod m idx).2
  let cov_prod : (m : ℕ) → Finset (Fin (N_prod m + 1)) := fun m ↦
    Finset.univ.filter fun idx ↦ (e_prod m idx).2 ∈ cov m
  let K_prod : ℕ → Set (ι × ℂ) := fun m ↦ (Set.univ : Set ι) ×ˢ Metric.closedBall (0 : ℂ) (m : ℝ)
  let d : ℕ → ℝ := fun m ↦ 2 * (1 / ((m : ℝ) + 1))
  have hQm : ∀ m idx, MeasurableSet (Q m idx) := fun m idx ↦
    (measurableSet_singleton _).prod (hPm m _)
  have hQd : ∀ m, Pairwise (Disjoint on Q m) := fun m idx₁ idx₂ hne ↦ by
    dsimp only [onFun]
    rw [Set.disjoint_iff]
    rintro ⟨i, y⟩ ⟨h1, h2⟩
    have heq1 : (e_prod m idx₁).1 = (e_prod m idx₂).1 := h1.1.symm.trans h2.1
    have heq2 : (e_prod m idx₁).2 = (e_prod m idx₂).2 := by
      by_contra hne2; exact (hPd m hne2).le_bot ⟨h1.2, h2.2⟩
    exact hne ((e_prod m).injective (Prod.ext heq1 heq2))
  have hQu : ∀ m, (⋃ idx, Q m idx) = Set.univ := fun m ↦ by
    ext ⟨i, y⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hPu m ▸ Set.mem_univ y)
    exact ⟨(e_prod m).symm (i, j), by simp [Q, hj]⟩
  have hmQ : ∀ m, MeasurableSpace.generateFrom (Set.range (Q m)) ≤
      (inferInstance : MeasurableSpace (ι × ℂ)) := fun m ↦
    MeasurableSpace.generateFrom_le (by rintro _ ⟨idx, rfl⟩; exact hQm m idx)
  have htend_compl : ∀ (μ : Measure (ι × ℂ)) [IsFiniteMeasure μ],
      Tendsto (fun m : ℕ ↦ μ (K_prod m)ᶜ) atTop (𝓝 0) := fun μ _ ↦ by
    have hrew : (fun m : ℕ ↦ μ (K_prod m)ᶜ) =
        fun m : ℕ ↦ μ.snd (Metric.closedBall (0 : ℂ) (m : ℝ))ᶜ := funext fun m ↦ by
      rw [show (K_prod m)ᶜ = Prod.snd ⁻¹' (Metric.closedBall (0 : ℂ) (m : ℝ))ᶜ by
        ext ⟨_, _⟩; simp [K_prod], Measure.snd_apply measurableSet_closedBall.compl]
    have hempty : (⋂ m : ℕ, (Metric.closedBall (0 : ℂ) (m : ℝ))ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, Set.compl_empty_iff, Set.eq_univ_iff_forall]
      intro y; obtain ⟨m, hm⟩ := exists_nat_ge ‖y‖
      exact Set.mem_iUnion.mpr ⟨m, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hm)⟩
    rw [hrew]
    simpa [Function.comp_def, hempty] using tendsto_measure_iInter_atTop
      (μ := μ.snd) (s := fun m : ℕ ↦ (Metric.closedBall (0 : ℂ) (m : ℝ))ᶜ)
      (fun m ↦ measurableSet_closedBall.compl.nullMeasurableSet)
      (fun _ _ hm₁₂ ↦ compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm₁₂)))
      ⟨0, measure_ne_top _ _⟩
  have hK_prod_cov : ∀ m, K_prod m ⊆ ⋃ idx ∈ cov_prod m, Q m idx := by
    rintro m ⟨i, y⟩ ⟨_, hyK⟩
    obtain ⟨j, hj_cov, hjP⟩ := Set.mem_iUnion₂.mp (hKcov m hyK)
    exact Set.mem_iUnion₂.mpr ⟨(e_prod m).symm (i, j), by simp [cov_prod, hj_cov], by simp [Q, hjP]⟩
  have hdiam_prod : ∀ m, ∀ idx ∈ cov_prod m, Metric.diam (Q m idx) ≤ d m := by
    intro m idx hidx
    have hj_cov : (e_prod m idx).2 ∈ cov m := (Finset.mem_filter.mp hidx).2
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hdist1 : dist z₁.1 z₂.1 = 0 := by rw [hz₁.1.trans hz₂.1.symm, dist_self]
    have hdist2 : dist z₁.2 z₂.2 ≤ d m :=
      (Metric.dist_le_diam_of_mem (hbdd m _ hj_cov) hz₁.2 hz₂.2).trans (hdiam m _ hj_cov)
    change max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) ≤ d m
    rw [hdist1, max_eq_right dist_nonneg]; exact hdist2
  have hbdd_prod : ∀ m, ∀ idx ∈ cov_prod m, Bornology.IsBounded (Q m idx) :=
    fun m idx hidx ↦ Bornology.isBounded_singleton.prod (hbdd m _ (Finset.mem_filter.mp hidx).2)
  have htend_d : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0)).const_mul 2
  have hkl_tendsto := tendsto_klDiv_trim_of_isCompact_cover ρ_tilde π_tilde
    hQm hQd hQu hmQ (fun m ↦ isCompact_univ.prod (isCompact_closedBall 0 (m : ℝ)))
    (fun _ _ hm₁₂ ↦
      Set.prod_mono_right (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm₁₂)))
    (htend_compl ρ_tilde) (htend_compl π_tilde) hK_prod_cov hdiam_prod hbdd_prod htend_d
  obtain ⟨m, hm_lt⟩ := (hkl_tendsto.eventually
    (Ioi_mem_nhds (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr hr₁_lt_r₂)
      hmi_tilde.le))).exists
  let q : ℂ → Fin (M m + 1) := fun y ↦
    Classical.choose (Set.mem_iUnion.mp (hPu m ▸ Set.mem_univ y))
  have hq_mem : ∀ y : ℂ, y ∈ P_out m (q y) := fun y ↦
    Classical.choose_spec (Set.mem_iUnion.mp (hPu m ▸ Set.mem_univ y))
  have hq_iff : ∀ (y : ℂ) (j : Fin (M m + 1)), q y = j ↔ y ∈ P_out m j := fun y j ↦
    ⟨fun h ↦ h ▸ hq_mem y, fun hy ↦ by
      by_contra hne; exact (hPd m hne).le_bot ⟨hq_mem y, hy⟩⟩
  have hq_meas : Measurable q := fun s _ ↦ by
    have hpre : q ⁻¹' s = ⋃ j ∈ s, P_out m j := by
      ext y; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, ← hq_iff y]
      exact ⟨fun hy ↦ ⟨q y, hy, rfl⟩, fun ⟨j, hj, hqj⟩ ↦ hqj ▸ hj⟩
    rw [hpre]; exact MeasurableSet.biUnion (Set.toFinite s).countable fun j _ ↦ hPm m j
  let W := quantizedDiscreteChannel κ c q
  let Ψ : ι × ℂ → ι × Fin (M m + 1) := fun z ↦ (z.1, q z.2)
  have hΨ_meas : Measurable Ψ := measurable_fst.prodMk (hq_meas.comp measurable_snd)
  have hcomap_eq : MeasurableSpace.generateFrom (Set.range (Q m)) =
      MeasurableSpace.comap Ψ inferInstance := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro _ ⟨idx, rfl⟩
      refine ⟨{((e_prod m idx).1, (e_prod m idx).2)},
        measurableSet_singleton _, ?_⟩
      ext ⟨i, y⟩; simp [Ψ, Q, Prod.ext_iff, hq_iff]
    · rintro _ ⟨S, -, rfl⟩
      have hpre : Ψ ⁻¹' S = ⋃ p_pair ∈ S, Q m ((e_prod m).symm p_pair) := by
        ext ⟨i, y⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Q,
          Equiv.apply_symm_apply, Set.mem_prod, Set.mem_singleton_iff, ← hq_iff]
        exact ⟨fun h ↦ ⟨(i, q y), h, rfl, rfl⟩, fun ⟨⟨i', j'⟩, hS, hi, hj⟩ ↦
          (show Ψ (i, y) = (i', j') from Prod.ext hi hj) ▸ hS⟩
      rw [hpre]
      exact MeasurableSet.biUnion (Set.toFinite S).countable fun p_pair _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨(e_prod m).symm p_pair, rfl⟩
  have htrim_eq : klDiv (ρ_tilde.trim (hmQ m)) (π_tilde.trim (hmQ m)) =
      klDiv (ρ_tilde.map Ψ) (π_tilde.map Ψ) := by
    let m₀ : MeasurableSpace (ι × ℂ) := inferInstance
    have htrim : ∀ (mA mB : MeasurableSpace (ι × ℂ))
        (hmA : mA ≤ m₀) (hmB : mB ≤ m₀),
        mA = mB → klDiv (ρ_tilde.trim hmA) (π_tilde.trim hmA) =
          klDiv (ρ_tilde.trim hmB) (π_tilde.trim hmB) := by
      rintro mA mB hmA hmB rfl; rfl
    exact (htrim _ _ (hmQ m) hΨ_meas.comap_le hcomap_eq).trans
      (klDiv_map_eq_klDiv_trim_comap ρ_tilde π_tilde hΨ_meas).symm
  have hmap_ρ_eq : ρ_tilde.map Ψ = (channelJointPMF p W).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨i, j⟩ ↦ ?_
    have hpre : Ψ ⁻¹' {(i, j)} = ({i} : Set ι) ×ˢ (q ⁻¹' {j}) := by
      ext ⟨i', y⟩; simp [Ψ, Prod.ext_iff]
    rw [Measure.map_apply hΨ_meas (measurableSet_singleton _), hpre,
      Measure.compProd_apply
        ((measurableSet_singleton i).prod (hq_meas (measurableSet_singleton j)))]
    have hind : (fun a : ι ↦ κ_disc a (Prod.mk a ⁻¹' (({i} : Set ι) ×ˢ (q ⁻¹' {j})))) =
        ({i} : Set ι).indicator (fun _ ↦ κ (c i) (q ⁻¹' {j})) := funext fun a ↦ by
      by_cases ha : a = i
      · subst ha; simp [κ_disc, Kernel.comap_apply]
      · have h0 : Prod.mk a ⁻¹' (({i} : Set ι) ×ˢ (q ⁻¹' {j})) = ∅ := by ext y; simp [ha]
        simp [ha, h0]
    rw [hind, lintegral_indicator (measurableSet_singleton i), setLIntegral_const,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      channelJointPMF_apply, quantizedDiscreteChannel_apply κ c hq_meas, mul_comm]
  have hmap_π_eq : π_tilde.map Ψ =
      (channelJointPMF p W).toMeasure.fst.prod (channelJointPMF p W).toMeasure.snd := by
    have hfst : (ρ_tilde.map Ψ).fst = ρ_tilde.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hΨ_meas]; rfl
    have hsnd : (ρ_tilde.map Ψ).snd = ρ_tilde.snd.map q := by
      rw [Measure.snd, Measure.map_map measurable_snd hΨ_meas]
      change ρ_tilde.map (q ∘ Prod.snd) = (ρ_tilde.map Prod.snd).map q
      exact (Measure.map_map hq_meas measurable_snd).symm
    rw [← hmap_ρ_eq, hfst, hsnd]
    change (ρ_tilde.fst.prod ρ_tilde.snd).map (Prod.map id q) = _
    rw [← Measure.map_prod_map ρ_tilde.fst ρ_tilde.snd measurable_id hq_meas, Measure.map_id]
  have hmi_quant : ENNReal.ofReal r₁ < mutualInfo (channelJointPMF p W).toMeasure := by
    rw [mutualInfo_def, ← hmap_π_eq, ← hmap_ρ_eq, ← htrim_eq]; exact hm_lt
  have hr₁_lt_toReal : r₁ < (mutualInfo (channelJointPMF p W).toMeasure).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr₁_nn (mutualInfo_ne_top_of_fintype _)).mp hmi_quant
  have hbr := toReal_mutualInfo_channelJointPMF (X := Fin (N_in + 1)) p W
  have hR_lt_mi : R < channelMutualInfo p W := by
    rw [← hbr, lt_div_iff₀ hlog2]; exact lt_trans hr₀_lt_r₁ hr₁_lt_toReal
  exact ⟨ι, inferInstance, ⟨0⟩, c, hc_pow, M m + 1, q, hq_meas,
    lt_of_lt_of_le hR_lt_mi (channelMutualInfo_le_infoCapacity p W)⟩

/-- Finite-alphabet input/output quantization approximation for `circularAWGNKernel α v` below the
2D entropy power rate threshold $\log_2\bigl(1 + \frac{P |\alpha|^2}{2 v e}\bigr)$. -/
theorem exists_quantized_lt_infoCapacity_circularAWGN {P : ℝ} (hP : 0 < P) {v : ℝ≥0}
    (hv : 0 < v) (α : ℂ) {R : ℝ}
    (hR : R < Real.log (1 + P * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1)) / Real.log 2) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (c : ι → ℂ)
      (_ : ∀ i, Complex.normSq (c i) ≤ P) (N_out : ℕ) (q : ℂ → Fin N_out)
      (_ : Measurable q),
      R < infoCapacity (quantizedDiscreteChannel (circularAWGNKernel α v) c q) := by
  have hge := (circularAWGN_mutualInfo_diskUniform_ge P hP α hv).1
  have hlt : R < (mutualInfo (diskUniformMeasure P hP ⊗ₘ circularAWGNKernel α v)).toReal /
      Real.log 2 :=
    lt_of_lt_of_le hR (div_le_div_of_nonneg_right hge (Real.log_pos one_lt_two).le)
  exact exists_quantized_lt_infoCapacity_of_lt_mutualInfo hP hv α hlt

/-- **Operational coding theorem for the complex AWGN channel**: for any peak squared input power
`P > 0`, per-coordinate noise variance `v > 0`, complex gain `α : ℂ`, and rate
`0 ≤ R < Real.log (1 + P * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1)) / Real.log 2`,
there exists a sequence of measurable block codes `(M_n, enc_n, dec_n)` satisfying the peak-power
constraint `∀ n m i, Complex.normSq (enc_n m i) ≤ P`, rate `∀ n ≥ 1, 1 ≤ M_n ∧ R ≤ log₂(M_n)/n`,
and both maximum and average block error probabilities under `circularAWGNKernel α v` converging
to `0`. -/
theorem isAchievableMaxRate_circularAWGN_of_lt_mutualInfo {P : ℝ} (hP : 0 < P) {v : ℝ≥0}
    (hv : 0 < v) (α : ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < Real.log (1 + P * Complex.normSq α / (2 * (v : ℝ) * Real.exp 1)) / Real.log 2) :
    ∃ (M : ℕ → ℕ) (enc : ∀ n, Fin (M n) → (Fin n → ℂ))
      (dec : ∀ n, (Fin n → ℂ) → Fin (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      (∀ n m i, Complex.normSq (enc n m i) ≤ P) ∧
      (∀ n, Measurable (dec n)) ∧
      Filter.Tendsto (fun n ↦ sSup (Set.range fun m : Fin (M n) ↦
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m}))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (∑ m : Fin (M n),
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m}) /
        (M n : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨ι, hι_fin, hι_ne, c, hc_pow, N_out, q, hq, hR_cap⟩ :=
    exists_quantized_lt_infoCapacity_circularAWGN hP hv α hR
  let W_q := quantizedDiscreteChannel (circularAWGNKernel α v) c q
  obtain ⟨_, M, C, hM, hmax⟩ := isAchievableMaxRate_of_lt_infoCapacity hR0 hR_cap
  choose enc dec hdec_meas henc_range herr_eq using fun n : ℕ ↦
    exists_measurableBlockCode_of_quantized (circularAWGNKernel α v) c hq (C n)
  refine ⟨M, enc, dec, hM, fun n m i ↦ ?_, hdec_meas, ?_, ?_⟩
  · obtain ⟨idx, hidx⟩ := henc_range n m i; rw [← hidx]; exact hc_pow idx
  · have hmax_eq : (fun n ↦ sSup (Set.range fun m : Fin (M n) ↦
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m})) =
        fun n ↦ maxBlockError W_q (C n) := by
      ext n
      change sSup (Set.range fun m : Fin (M n) ↦
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m}) =
        sSup (Set.range fun m : Fin (M n) ↦ codeWordError W_q (C n) m)
      dsimp only [W_q]
      simp_rw [herr_eq]
    rw [hmax_eq]
    exact hmax
  · have havg_eq : (fun n ↦ (∑ m : Fin (M n),
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m}) /
        (M n : ℝ)) = fun n ↦ avgBlockError W_q (C n) := by
      ext n
      change (∑ m : Fin (M n),
        (Measure.pi fun i ↦ circularAWGNKernel α v (enc n m i)).real {y | dec n y ≠ m}) /
        (M n : ℝ) = (∑ m : Fin (M n), codeWordError W_q (C n) m) / (M n : ℝ)
      dsimp only [W_q]
      simp_rw [herr_eq]
    rw [havg_eq]
    exact squeeze_zero'
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ avgBlockError_nonneg W_q (C n) (hM n hn).1⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
        avgBlockError_le_maxBlockError W_q (C n) (hM n hn).1⟩)
      hmax

end ComplexAWGN

end InformationTheory

end
