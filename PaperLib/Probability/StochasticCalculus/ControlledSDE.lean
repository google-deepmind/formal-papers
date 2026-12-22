module

public import PaperLib.Probability.StochasticCalculus.ItoProcess

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LipschitzSDE
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.UniformLimit

/-!
# Carathéodory Predictable Composition and Strong `L²` Solutions of Scalar Brownian SDEs

Predictable measurability of Carathéodory compositions on raw filtrations and global `L²`
well-posedness for scalar Brownian stochastic differential equations without right-continuity or
null-completion assumptions on the filtration:

1. **Carathéodory predictable composition** (`IsStronglyPredictable.comp_caratheodory`,
   `comp₂_caratheodory`, `comp_caratheodory_subtype`): composing a Carathéodory random field with
   strongly predictable processes preserves `IsStronglyPredictable ℱ`, including two-variable and
   control-set-restricted (`U ⊆ E₁`) compositions.
2. **Lipschitz Brownian SDE coefficients** (`ProbabilityTheory.IsLipschitzBrownianSDECoeff`):
   predictability at fixed states, `BrownianIntegrable ℱ P` at `0`, finite-horizon uniform
   Lipschitz bounds, state continuity, and `BrownianIntegrable ℱ P` composition closure.
3. **Strong `L²` solutions, pathwise uniqueness, and global Picard existence**
   (`ProbabilityTheory.IsStrongBrownianSDESolution`, `IsStrongBrownianSDESolution.indist`,
   `ProbabilityTheory.exists_isStrongBrownianSDESolution`,
   `ProbabilityTheory.strongBrownianSDESolution`), with `[Nontrivial]` Ornstein–Uhlenbeck and jump
   witnesses on Wiener space.

## Main declarations

* `MeasureTheory.IsStronglyPredictable`: `comp_caratheodory`, `comp₂_caratheodory`,
  `comp_caratheodory_subtype`
* `ProbabilityTheory`: `IsLipschitzBrownianSDECoeff` (`_def`, `_iff`, `brownianIntegrable_comp`),
  `IsStrongBrownianSDESolution` (`_def`, `_iff`, `indist`, `indist_of_coeff`),
  `exists_isStrongBrownianSDESolution`, `strongBrownianSDESolution` (`_def` and predictability/SDE
  API), `exists_nontrivial_isStrongBrownianSDESolution`,
  `exists_nontrivial_not_isStrongBrownianSDESolution`

## References

* Anton O. Belyakov, Yuri M. Kabanov, Ivan A. Terekhov, Maxim M. Savinov, *Seierstad Sufficient
  Conditions for Stochastic Optimal Control Problems with Infinite Horizon*, arXiv:2504.12728
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Carathéodory predictable composition -/

namespace MeasureTheory.IsStronglyPredictable

/-- **Carathéodory predictable composition**: if `G t ω x` is strongly `ℱ`-predictable in `(t, ω)`
for every fixed `x : E` and continuous in `x` for every `(t, ω)`, then composing `G` with any
strongly `ℱ`-predictable `E`-valued process `X` preserves `IsStronglyPredictable ℱ`. -/
theorem comp_caratheodory {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [NormedAddCommGroup F]
    {ℱ : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → E → F} {X : ℝ≥0 → Ω → E}
    (hG_pred : ∀ x : E, IsStronglyPredictable ℱ (fun t ω ↦ G t ω x))
    (hG_cont : ∀ t ω, Continuous (G t ω)) (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun t ω ↦ G t ω (X t ω)) := by
  classical
  let m : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hXsm : StronglyMeasurable[m] (Function.uncurry X) := hX
  have happrox (k : ℕ) : StronglyMeasurable[m] (fun p : ℝ≥0 × Ω ↦ G p.1 p.2 (hXsm.approx k p)) := by
    let s : SimpleFunc (ℝ≥0 × Ω) E := hXsm.approx k
    have heq : (fun p : ℝ≥0 × Ω ↦ G p.1 p.2 (s p)) =
        fun p : ℝ≥0 × Ω ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun q ↦ G q.1 q.2 y) p := by
      ext p; rw [Finset.sum_eq_single (s p)
        (fun y _ hne ↦ Set.indicator_of_notMem (fun h : p ∈ s ⁻¹' {y} ↦ hne h.symm) _)
        (fun hnot ↦ absurd (s.mem_range_self p) hnot)]; simp
    rw [heq]; exact Finset.stronglyMeasurable_fun_sum s.range fun y _ ↦
      (hG_pred y).indicator (s.measurableSet_fiber y)
  refine @stronglyMeasurable_of_tendsto (ℝ≥0 × Ω) F ℕ m _ _ atTop _ _
    (fun k p ↦ G p.1 p.2 (hXsm.approx k p)) _ happrox ?_
  rw [tendsto_pi_nhds]
  exact fun p ↦ (hG_cont p.1 p.2).continuousAt.tendsto.comp (hXsm.tendsto_approx p)

/-- **Two-variable Carathéodory predictable composition**: if `G t ω x₁ x₂` is strongly
`ℱ`-predictable for each fixed `(x₁, x₂)` and jointly continuous in `(x₁, x₂)` for every `(t, ω)`,
then composing `G` with strongly `ℱ`-predictable `X₁, X₂` preserves `IsStronglyPredictable ℱ`. -/
theorem comp₂_caratheodory {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [NormedAddCommGroup F]
    {ℱ : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → E₁ → E₂ → F}
    {X₁ : ℝ≥0 → Ω → E₁} {X₂ : ℝ≥0 → Ω → E₂}
    (hG_pred : ∀ x₁ x₂, IsStronglyPredictable ℱ (fun t ω ↦ G t ω x₁ x₂))
    (hG_cont : ∀ t ω, Continuous (fun p : E₁ × E₂ ↦ G t ω p.1 p.2))
    (hX₁ : IsStronglyPredictable ℱ X₁) (hX₂ : IsStronglyPredictable ℱ X₂) :
    IsStronglyPredictable ℱ (fun t ω ↦ G t ω (X₁ t ω) (X₂ t ω)) := by
  have hpair : IsStronglyPredictable ℱ (fun t ω ↦ (X₁ t ω, X₂ t ω)) :=
    StronglyMeasurable.prodMk (m := ℱ.predictable) hX₁ hX₂
  exact IsStronglyPredictable.comp_caratheodory (G := fun t ω (p : E₁ × E₂) ↦ G t ω p.1 p.2)
    (fun p ↦ hG_pred p.1 p.2) hG_cont hpair

/-- **Control-set-restricted Carathéodory predictable composition**: if `u` takes values in
`U : Set E₁`, `G t ω c x` is strongly `ℱ`-predictable for every `c ∈ U` and `x : E₂`, and
`(c, x) ↦ G t ω c x` is continuous on `U ×ˢ Set.univ` for every `(t, ω)`, then composing `G` with
strongly `ℱ`-predictable processes `u` and `X` yields a strongly `ℱ`-predictable process. -/
theorem comp_caratheodory_subtype {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E₁] [TopologicalSpace.PseudoMetrizableSpace E₁]
    [TopologicalSpace E₂] [NormedAddCommGroup F]
    {ℱ : Filtration ℝ≥0 mΩ} {U : Set E₁} {G : ℝ≥0 → Ω → E₁ → E₂ → F}
    {u : ℝ≥0 → Ω → E₁} {X : ℝ≥0 → Ω → E₂} (hu_mem : ∀ t ω, u t ω ∈ U)
    (hG_pred : ∀ c ∈ U, ∀ x : E₂, IsStronglyPredictable ℱ (fun t ω ↦ G t ω c x))
    (hG_cont : ∀ t ω, ContinuousOn (fun p : E₁ × E₂ ↦ G t ω p.1 p.2) (U ×ˢ Set.univ))
    (hu : IsStronglyPredictable ℱ u) (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun t ω ↦ G t ω (u t ω) (X t ω)) := by
  have hu_sub : IsStronglyPredictable ℱ (fun t ω ↦ (⟨u t ω, hu_mem t ω⟩ : ↥U)) :=
    (Embedding.comp_stronglyMeasurable_iff (m := ℱ.predictable)
      Topology.IsEmbedding.subtypeVal).mp hu
  exact IsStronglyPredictable.comp₂_caratheodory (G := fun t ω (c : ↥U) x ↦ G t ω c.val x)
    (fun c x ↦ hG_pred c.val c.property x)
    (fun t ω ↦ (hG_cont t ω).comp_continuous
      (continuous_subtypeVal.prodMap continuous_id) fun p ↦ ⟨p.1.property, trivial⟩) hu_sub hX

end MeasureTheory.IsStronglyPredictable

/-! ### Private measure, `L²`, and Grönwall–factorial helpers -/

section PrivateHelpers

private lemma ae_timeMeasure_le (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2

private lemma abs_le_sSup_Icc {f : ℝ≥0 → ℝ} (hf : Continuous f) {t T : ℝ≥0} (ht : t ≤ T) :
    |f t| ≤ sSup ((fun r ↦ |f r|) '' Set.Icc 0 T) :=
  le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩

private lemma sq_le_sq_sSup_Icc {f : ℝ≥0 → ℝ} (hf : Continuous f) {t T : ℝ≥0} (ht : t ≤ T) :
    (f t) ^ 2 ≤ (sSup ((fun r ↦ |f r|) '' Set.Icc 0 T)) ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_sSup_Icc hf ht) 2

private lemma integrableOn_toNNReal_of_integrable_timeMeasure {T : ℝ≥0} {φ : ℝ≥0 → ℝ}
    (hφ : Integrable φ (timeMeasure T)) :
    IntegrableOn (fun s : ℝ ↦ φ s.toNNReal) (Set.Ioc (0 : ℝ) T) volume := by
  rwa [show φ = (fun s : ℝ ↦ φ s.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) by ext u; simp [Real.toNNReal_coe],
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
    map_coe_timeMeasure] at hφ

section FilteredHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
private lemma ae_prod_of_indist {X Y : ℝ≥0 → Ω → ℝ} (hind : X ≡ᵐ[P] Y) (t : ℝ≥0) :
    Function.uncurry X =ᵐ[(timeMeasure t).prod P] Function.uncurry Y :=
  (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u

private lemma isBrownianItoProcess_memLp_uncurry_timeMeasure {hW : IsFilteredPreBrownianReal ℱ W P}
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Xpred, hXpred, hind⟩ :=
    h.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (h.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  refine ((h.memLp_sSup_abs_Icc hc T).comp_snd (timeMeasure T)).mono
    ((hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr (ae_prod_of_indist hind T)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le T),
    Measure.quasiMeasurePreserving_snd.ae h.ae_continuous] with ⟨u, ω⟩ huT hcω
  have hle := abs_le_sSup_Icc hcω huT
  change ‖X u ω‖ ≤ ‖sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 T)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma monotone_integral_sq_sSup_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) :
    Monotone (fun t : ℝ≥0 ↦ ∫ ω, (sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)) ^ 2 ∂P) :=
  fun s₁ s₂ hs12 ↦ integral_mono_ae (h.memLp_sSup_abs_Icc hc s₁).integrable_sq
    (h.memLp_sSup_abs_Icc hc s₂).integrable_sq <| h.ae_continuous.mono fun ω hcω ↦ by
      refine pow_le_pow_left₀ ((abs_nonneg _).trans (abs_le_sSup_Icc hcω (zero_le : 0 ≤ s₁)))
        (csSup_le ⟨|X 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_) 2
      rintro _ ⟨r, hr, rfl⟩; exact abs_le_sSup_Icc hcω (hr.2.trans hs12)

private lemma integrableOn_integral_sq_sSup_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsBrownianItoProcess hW X₀ b σ X) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ ∫ ω, (sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 s.toNNReal)) ^ 2 ∂P)
      (Set.Ioc (0 : ℝ) T) volume :=
  ((Monotone.comp (monotone_integral_sq_sSup_Icc hc h)
    fun _ _ hle ↦ Real.toNNReal_le_toNNReal hle).monotoneOn _
      |>.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma integral_sq_lip_sub_le {g : ℝ≥0 → Ω → ℝ → ℝ} {Y Z : ℝ≥0 → Ω → ℝ}
    {t T : ℝ≥0} (ht : t ≤ T) {L : ℝ}
    (hY : MemLp (Function.uncurry Y) 2 ((timeMeasure t).prod P))
    (hZ : MemLp (Function.uncurry Z) 2 ((timeMeasure t).prod P))
    (hg : MemLp (fun p : ℝ≥0 × Ω ↦ g p.1 p.2 (Y p.1 p.2) - g p.1 p.2 (Z p.1 p.2))
      2 ((timeMeasure t).prod P))
    (hlip : ∀ u ≤ T, ∀ ω x y, |g u ω x - g u ω y| ≤ L * |x - y|) :
    ∫ p, (g p.1 p.2 (Y p.1 p.2) - g p.1 p.2 (Z p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P) ≤
      L ^ 2 * ∫ p, (Y p.1 p.2 - Z p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  rw [← integral_const_mul]
  refine integral_mono_ae hg.integrable_sq ((hY.sub hZ).integrable_sq.const_mul (L ^ 2)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le t)] with ⟨u, ω⟩ hut
  simpa only [mul_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hlip u (hut.trans ht) ω (Y u ω) (Z u ω)) 2

private lemma itoProcess_zero_sup_sq_le_prod {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} {Y₁ Y₂ U : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T) {L : ℝ}
    (hlip : ∀ u ≤ T, ∀ ω x y,
      |b u ω x - b u ω y| ≤ L * |x - y| ∧ |σ u ω x - σ u ω y| ≤ L * |x - y|)
    (h_out : IsBrownianItoProcess hW 0
      ((fun s ω ↦ b s ω (Y₁ s ω)) - fun s ω ↦ b s ω (Y₂ s ω))
      ((fun s ω ↦ σ s ω (Y₁ s ω)) - fun s ω ↦ σ s ω (Y₂ s ω)) U)
    (hY₁ : MemLp (Function.uncurry Y₁) 2 ((timeMeasure t).prod P))
    (hY₂ : MemLp (Function.uncurry Y₂) 2 ((timeMeasure t).prod P)) :
    ∫ ω, (sSup ((fun r ↦ |U r ω|) '' Set.Icc 0 t)) ^ 2 ∂P ≤
      ((3 * (T : ℝ) + 12) * L ^ 2) *
        ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hdoob := h_out.integral_sq_sSup_abs_Icc_le hc t
  simp only [Pi.zero_apply, zero_pow two_ne_zero, integral_zero, mul_zero, zero_add] at hdoob
  have hb_le : ∫ p, (((fun s ω ↦ b s ω (Y₁ s ω)) - fun s ω ↦ b s ω (Y₂ s ω)) p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P) ≤ L ^ 2 * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2
        ∂((timeMeasure t).prod P) := integral_sq_lip_sub_le (g := b) ht hY₁ hY₂
    (h_out.brownianIntegrable_drift.memLp_timeMeasure t) (fun u hu ω x y ↦ (hlip u hu ω x y).1)
  have hσ_le : ∫ p, (((fun s ω ↦ σ s ω (Y₁ s ω)) - fun s ω ↦ σ s ω (Y₂ s ω)) p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P) ≤ L ^ 2 * ∫ p, (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2
        ∂((timeMeasure t).prod P) := integral_sq_lip_sub_le (g := σ) ht hY₁ hY₂
    (h_out.brownianIntegrable_diffusion.memLp_timeMeasure t) (fun u hu ω x y ↦ (hlip u hu ω x y).2)
  have hb_nn : 0 ≤ ∫ p, (((fun s ω ↦ b s ω (Y₁ s ω)) - fun s ω ↦ b s ω (Y₂ s ω)) p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P) := integral_nonneg fun _ ↦ sq_nonneg _
  have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht; nlinarith [T.coe_nonneg]

private lemma itoProcess_zero_sup_sq_step {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} {Y₁ Y₂ U β η : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T) {L : ℝ}
    (hlip : ∀ u ≤ T, ∀ ω x y,
      |b u ω x - b u ω y| ≤ L * |x - y| ∧ |σ u ω x - σ u ω y| ≤ L * |x - y|)
    (h_out : IsBrownianItoProcess hW 0
      ((fun s ω ↦ b s ω (Y₁ s ω)) - fun s ω ↦ b s ω (Y₂ s ω))
      ((fun s ω ↦ σ s ω (Y₁ s ω)) - fun s ω ↦ σ s ω (Y₂ s ω)) U)
    (h_in : IsBrownianItoProcess hW 0 β η (Y₁ - Y₂))
    (hY₁ : MemLp (Function.uncurry Y₁) 2 ((timeMeasure t).prod P))
    (hY₂ : MemLp (Function.uncurry Y₂) 2 ((timeMeasure t).prod P)) :
    ∫ ω, (sSup ((fun r ↦ |U r ω|) '' Set.Icc 0 t)) ^ 2 ∂P ≤
      ((3 * (T : ℝ) + 12) * L ^ 2) * ∫ s in Set.Ioc (0 : ℝ) t,
        ∫ ω, (sSup ((fun r ↦ |(Y₁ - Y₂) r ω|) '' Set.Icc 0 s.toNNReal)) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΔ_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) := (hY₁.sub hY₂).integrable_sq
  refine (itoProcess_zero_sup_sq_le_prod hc ht hlip h_out hY₁ hY₂).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [integral_prod _ hΔ_sq_int, integral_timeMeasure_eq_setIntegral]
  exact setIntegral_mono_on
    (integrableOn_toNNReal_of_integrable_timeMeasure hΔ_sq_int.integral_prod_left)
    (integrableOn_integral_sq_sSup_Icc hc h_in t) measurableSet_Ioc fun s _ ↦
      integral_mono_ae (h_in.memLp hc s.toNNReal).integrable_sq
        (h_in.memLp_sSup_abs_Icc hc s.toNNReal).integrable_sq
        (h_in.ae_continuous.mono fun _ hcω ↦ sq_le_sq_sSup_Icc hcω le_rfl)
end FilteredHelpers

private lemma iterated_setIntegral_Ioc_le_pow_div_factorial {T : ℝ≥0} {D : ℕ → ℝ≥0 → ℝ}
    {M K : ℝ} (hK : 0 ≤ K) (hD0 : ∀ t ≤ T, D 0 t ≤ M)
    (hD_int : ∀ k, IntegrableOn (fun s : ℝ ↦ D k s.toNNReal) (Set.Ioc (0 : ℝ) T) volume)
    (hstep : ∀ k, ∀ t ≤ T, D (k + 1) t ≤ K * ∫ s in Set.Ioc (0 : ℝ) t, D k s.toNNReal) :
    ∀ k : ℕ, ∀ t ≤ T, D k t ≤ M * (K * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
  intro k; induction k with
  | zero => intro t ht; simpa using hD0 t ht
  | succ k ih =>
    intro t ht
    have hrhs_int : IntegrableOn (fun s : ℝ ↦ (M * K ^ k / (k.factorial : ℝ)) * s ^ k)
        (Set.Ioc (0 : ℝ) t) volume :=
      ((continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hint_le : ∫ s in Set.Ioc (0 : ℝ) t, D k s.toNNReal ≤
        ∫ s in Set.Ioc (0 : ℝ) t, (M * K ^ k / (k.factorial : ℝ)) * s ^ k :=
      setIntegral_mono_on
        ((hD_int k).mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))) hrhs_int
        measurableSet_Ioc fun s hs ↦ by
          have hih := ih s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
          rw [Real.coe_toNNReal s hs.1.le, mul_pow] at hih
          linarith [show (M * K ^ k / (k.factorial : ℝ)) * s ^ k =
            M * (K ^ k * s ^ k) / (k.factorial : ℝ) by ring]
    refine (hstep k t ht).trans ((mul_le_mul_of_nonneg_left hint_le hK).trans_eq ?_)
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_const_mul, ← intervalIntegral.integral_of_le t.coe_nonneg,
      integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, mul_pow K (t : ℝ) (k + 1), pow_succ K k, pow_succ (t : ℝ) k]; field_simp

private lemma toReal_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) : (eLpNorm h 2 μ).toReal ^ 2 = ∫ x, h x ^ 2 ∂μ := by
  have hsq : eLpNorm h 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, h x ^ 2 ∂μ) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq, Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      using hh.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_two, hsq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma memLp_and_tendsto_integral_sq_of_factorial_diff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    {M c : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ k, ∫ x, (f (k + 1) x - f k x) ^ 2 ∂μ ≤ M * c ^ k / (k.factorial : ℝ)) :
    MemLp g 2 μ ∧ Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x, (f k x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let u : ℕ → Lp ℝ 2 μ := fun k ↦ (hf k).toLp (f k)
  have hsum_dist : Summable (fun k ↦ dist (u k) (u (k + 1))) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (Real.sqrt M)) ?_
    filter_upwards [((Real.summable_pow_div_factorial (4 * c)).tendsto_atTop_zero).eventually
      (Iio_mem_nhds zero_lt_one)] with k hk
    have h4 : (4 : ℝ) ^ k * (c ^ k / (k.factorial : ℝ)) = (4 * c) ^ k / (k.factorial : ℝ) := by
      rw [mul_pow, mul_div_assoc]
    have hc_le : c ^ k / (k.factorial : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
      have h14 : c ^ k / (k.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ k := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < (4 : ℝ) ^ k)).mpr (h4.trans_le hk.le)
        rwa [one_div_pow]
      refine h14.trans_eq ?_; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hdu_sq : dist (u k) (u (k + 1)) ^ 2 ≤ (Real.sqrt M * (1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub (hf (k + 1)) (hf k), Lp.norm_toLp,
        toReal_eLpNorm_two_sq ((hf (k + 1)).sub (hf k)), mul_pow, Real.sq_sqrt hM]
      exact (hdiff k).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hc_le hM)
    rw [Real.norm_of_nonneg dist_nonneg]
    nlinarith [dist_nonneg (x := u k) (y := u (k + 1)),
      show (0 : ℝ) ≤ Real.sqrt M * (1 / 2 : ℝ) ^ k by positivity,
      sq_nonneg (dist (u k) (u (k + 1)) - Real.sqrt M * (1 / 2 : ℝ) ^ k)]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hv_lp : MemLp (v : α → ℝ) 2 μ := Lp.memLp v
  have heLp_v : Tendsto (fun k ↦ eLpNorm (f k - (v : α → ℝ)) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (v : α → ℝ) hv_lp).mp
      (by simpa [u, Lp.toLp_coeFn] using hv)
  obtain ⟨φ, hφ, hae_v⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) heLp_v).exists_seq_tendsto_ae
  have hgv : g =ᵐ[μ] (v : α → ℝ) := by
    filter_upwards [hae, hae_v] with x hx hxv
    exact tendsto_nhds_unique (hx.comp hφ.tendsto_atTop) hxv
  have hg : MemLp g 2 μ := hv_lp.ae_eq hgv.symm
  have heLp_g : Tendsto (fun k ↦ eLpNorm (f k - g) 2 μ) atTop (𝓝 0) :=
    heLp_v.congr fun k ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hgv.symm)
  have hsq_eq : (fun k ↦ ∫ x, (f k x - g x) ^ 2 ∂μ) =
      fun k ↦ (eLpNorm (f k - g) 2 μ).toReal ^ 2 :=
    funext fun k ↦ (toReal_eLpNorm_two_sq ((hf k).sub hg)).symm
  refine ⟨hg, heLp_g, ?_⟩
  rw [hsq_eq]; simpa using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_g).pow 2)

end PrivateHelpers

/-! ### Strong predictability of canonical Brownian Itô processes -/

/-! ### Lipschitz scalar Brownian SDE coefficients -/

namespace ProbabilityTheory

section Coefficients

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsLipschitzBrownianSDECoeff ℱ P b σ` asserts that `b, σ : ℝ≥0 → Ω → ℝ → ℝ` are strongly
`ℱ`-predictable at each fixed state `x : ℝ`, belong to `BrownianIntegrable ℱ P` along `x = 0`, and
are Lipschitz in `x` uniformly on `[0, T] × Ω` for every finite horizon `T : ℝ≥0`. -/
def IsLipschitzBrownianSDECoeff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x)) ∧
    (∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x)) ∧
    BrownianIntegrable ℱ P (fun t ω ↦ b t ω 0) ∧ BrownianIntegrable ℱ P (fun t ω ↦ σ t ω 0) ∧
    ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω x y,
      |b t ω x - b t ω y| ≤ L * |x - y| ∧ |σ t ω x - σ t ω y| ≤ L * |x - y|

/-- Definitional unfolding lemma for `IsLipschitzBrownianSDECoeff`. -/
theorem isLipschitzBrownianSDECoeff_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) : IsLipschitzBrownianSDECoeff ℱ P b σ =
      ((∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x)) ∧
        (∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x)) ∧
        BrownianIntegrable ℱ P (fun t ω ↦ b t ω 0) ∧ BrownianIntegrable ℱ P (fun t ω ↦ σ t ω 0) ∧
        ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω x y,
          |b t ω x - b t ω y| ≤ L * |x - y| ∧ |σ t ω x - σ t ω y| ≤ L * |x - y|) := by rfl

@[simp, grind =]
theorem isLipschitzBrownianSDECoeff_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} : IsLipschitzBrownianSDECoeff ℱ P b σ ↔
      (∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ b t ω x)) ∧
        (∀ x : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x)) ∧
        BrownianIntegrable ℱ P (fun t ω ↦ b t ω 0) ∧ BrownianIntegrable ℱ P (fun t ω ↦ σ t ω 0) ∧
        ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω x y,
          |b t ω x - b t ω y| ≤ L * |x - y| ∧ |σ t ω x - σ t ω y| ≤ L * |x - y| := by rfl

namespace IsLipschitzBrownianSDECoeff

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {b σ : ℝ≥0 → Ω → ℝ → ℝ}

/-- Extract fixed-state strong predictability of `b`. -/
theorem isStronglyPredictable_drift (h : IsLipschitzBrownianSDECoeff ℱ P b σ) (x : ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ b t ω x) := h.1 x

/-- Extract fixed-state strong predictability of `σ`. -/
theorem isStronglyPredictable_diffusion (h : IsLipschitzBrownianSDECoeff ℱ P b σ) (x : ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ σ t ω x) := h.2.1 x

/-- Extract `BrownianIntegrable ℱ P` of `b` along `x = 0`. -/
theorem brownianIntegrable_drift_zero (h : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    BrownianIntegrable ℱ P (fun t ω ↦ b t ω 0) := h.2.2.1

/-- Extract `BrownianIntegrable ℱ P` of `σ` along `x = 0`. -/
theorem brownianIntegrable_diffusion_zero (h : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    BrownianIntegrable ℱ P (fun t ω ↦ σ t ω 0) := h.2.2.2.1

/-- Extract the finite-horizon uniform Lipschitz constant on `[0, T]`. -/
theorem exists_lipschitz (h : IsLipschitzBrownianSDECoeff ℱ P b σ) (T : ℝ≥0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω x y,
      |b t ω x - b t ω y| ≤ L * |x - y| ∧ |σ t ω x - σ t ω y| ≤ L * |x - y| := h.2.2.2.2 T

private lemma symm_coeff (h : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    IsLipschitzBrownianSDECoeff ℱ P σ b :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun T ↦ by
    obtain ⟨L, hL, hlip⟩ := h.exists_lipschitz T
    exact ⟨L, hL, fun t ht ω x y ↦ (hlip t ht ω x y).symm⟩⟩

/-- Pointwise state continuity of `x ↦ b t ω x`. -/
theorem continuous_drift (h : IsLipschitzBrownianSDECoeff ℱ P b σ) (t : ℝ≥0) (ω : Ω) :
    Continuous (b t ω) := by
  obtain ⟨L, hL, hlip⟩ := h.exists_lipschitz t
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ ?_).continuous
  simpa [Real.dist_eq, Real.coe_toNNReal L hL] using (hlip t le_rfl ω x y).1

/-- Pointwise state continuity of `x ↦ σ t ω x`. -/
theorem continuous_diffusion (h : IsLipschitzBrownianSDECoeff ℱ P b σ) (t : ℝ≥0) (ω : Ω) :
    Continuous (σ t ω) := h.symm_coeff.continuous_drift t ω

/-- Composing `b` with a strongly `ℱ`-predictable process preserves `IsStronglyPredictable ℱ`. -/
theorem isStronglyPredictable_drift_comp (h : IsLipschitzBrownianSDECoeff ℱ P b σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun t ω ↦ b t ω (X t ω)) :=
  hX.comp_caratheodory h.isStronglyPredictable_drift h.continuous_drift

/-- Composing `σ` with a strongly `ℱ`-predictable process preserves `IsStronglyPredictable ℱ`. -/
theorem isStronglyPredictable_diffusion_comp (h : IsLipschitzBrownianSDECoeff ℱ P b σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun t ω ↦ σ t ω (X t ω)) :=
  hX.comp_caratheodory h.isStronglyPredictable_diffusion h.continuous_diffusion

/-- Composing `b` with a strongly `ℱ`-predictable locally `L²((timeMeasure T).prod P)` process
yields a `BrownianIntegrable ℱ P` drift integrand. -/
theorem brownianIntegrable_drift_comp (h : IsLipschitzBrownianSDECoeff ℱ P b σ)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ b t ω (X t ω)) := by
  have hbX_pred := h.isStronglyPredictable_drift_comp hX_pred
  refine ⟨hbX_pred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨L, hL, hlip⟩ := h.exists_lipschitz T
  have hb0 : MemLp (fun p : ℝ≥0 × Ω ↦ |b p.1 p.2 0|) 2 ((timeMeasure T).prod P) := by
    simpa [Function.uncurry, Real.norm_eq_abs] using
      (h.brownianIntegrable_drift_zero.memLp_timeMeasure T).norm
  have hXL : MemLp (fun p : ℝ≥0 × Ω ↦ L * |X p.1 p.2|) 2 ((timeMeasure T).prod P) := by
    simpa [Function.uncurry, Real.norm_eq_abs] using (hX_lp T).norm.const_mul L
  refine (hb0.add hXL).mono (hbX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le T)] with ⟨t, ω⟩ htT
  have h1 := (hlip t htT ω (X t ω) 0).1; rw [sub_zero] at h1
  have h2 : |b t ω (X t ω)| ≤ |b t ω 0| + L * |X t ω| := by
    linarith [abs_sub_abs_le_abs_sub (b t ω (X t ω)) (b t ω 0)]
  have hnn : 0 ≤ |b t ω 0| + L * |X t ω| := add_nonneg (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
  change ‖b t ω (X t ω)‖ ≤ ‖|b t ω 0| + L * |X t ω|‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- Composing `σ` with a strongly `ℱ`-predictable locally `L²((timeMeasure T).prod P)` process
yields a `BrownianIntegrable ℱ P` diffusion integrand. -/
theorem brownianIntegrable_diffusion_comp (h : IsLipschitzBrownianSDECoeff ℱ P b σ)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ σ t ω (X t ω)) :=
  h.symm_coeff.brownianIntegrable_drift_comp hX_pred hX_lp

/-- Simultaneous `BrownianIntegrable ℱ P` closure for both `b(X)` and `σ(X)`. -/
theorem brownianIntegrable_comp (h : IsLipschitzBrownianSDECoeff ℱ P b σ)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ b t ω (X t ω)) ∧
      BrownianIntegrable ℱ P (fun t ω ↦ σ t ω (X t ω)) :=
  ⟨h.brownianIntegrable_drift_comp hX_pred hX_lp, h.brownianIntegrable_diffusion_comp hX_pred hX_lp⟩
end IsLipschitzBrownianSDECoeff

end Coefficients

/-! ### Strong `L²` solutions of scalar Brownian SDEs and uniqueness -/

section SolutionAndUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- `IsStrongBrownianSDESolution hW X₀ b σ X` characterizes `X : ℝ≥0 → Ω → ℝ` as a strong `L²`
solution of `dX_t = b(t, X_t) dt + σ(t, X_t) dW_t` with initial value `X₀`. -/
def IsStrongBrownianSDESolution (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW X₀ (fun t ω ↦ b t ω (X t ω)) (fun t ω ↦ σ t ω (X t ω)) X

/-- Definitional unfolding lemma for `IsStrongBrownianSDESolution`. -/
theorem isStrongBrownianSDESolution_def (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : IsStrongBrownianSDESolution hW X₀ b σ X =
      IsBrownianItoProcess hW X₀ (fun t ω ↦ b t ω (X t ω)) (fun t ω ↦ σ t ω (X t ω)) X := by rfl

@[simp, grind =]
theorem isStrongBrownianSDESolution_iff {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → ℝ}
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} : IsStrongBrownianSDESolution hW X₀ b σ X ↔
      IsBrownianItoProcess hW X₀ (fun t ω ↦ b t ω (X t ω)) (fun t ω ↦ σ t ω (X t ω)) X := by rfl

namespace IsStrongBrownianSDESolution

variable {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → ℝ}
  {b σ : ℝ≥0 → Ω → ℝ → ℝ} {X X₁ X₂ : ℝ≥0 → Ω → ℝ}

/-- View a strong `L²` Brownian SDE solution as an `IsBrownianItoProcess`. -/
theorem isBrownianItoProcess (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    IsBrownianItoProcess hW X₀ (fun t ω ↦ b t ω (X t ω)) (fun t ω ↦ σ t ω (X t ω)) X := h

/-- Extract `StronglyMeasurable[ℱ 0] X₀`. -/
theorem stronglyMeasurable_init (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    StronglyMeasurable[ℱ 0] X₀ := h.isBrownianItoProcess.stronglyMeasurable_init

/-- Extract `MemLp X₀ 2 P`. -/
theorem memLp_init (h : IsStrongBrownianSDESolution hW X₀ b σ X) : MemLp X₀ 2 P :=
  h.isBrownianItoProcess.memLp_init

/-- Extract `BrownianIntegrable ℱ P` of `b · · (X · ·)`. -/
theorem brownianIntegrable_drift (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    BrownianIntegrable ℱ P (fun t ω ↦ b t ω (X t ω)) :=
  h.isBrownianItoProcess.brownianIntegrable_drift

/-- Extract `BrownianIntegrable ℱ P` of `σ · · (X · ·)`. -/
theorem brownianIntegrable_diffusion (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    BrownianIntegrable ℱ P (fun t ω ↦ σ t ω (X t ω)) :=
  h.isBrownianItoProcess.brownianIntegrable_diffusion

/-- Extract strong `ℱ`-adaptedness of `X`. -/
theorem stronglyAdapted (h : IsStrongBrownianSDESolution hW X₀ b σ X) : StronglyAdapted ℱ X :=
  h.isBrownianItoProcess.stronglyAdapted

/-- Extract almost-sure path continuity of `X`. -/
theorem ae_continuous (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := h.isBrownianItoProcess.ae_continuous

/-- Extract the fixed-time almost-sure integral SDE identity at `t : ℝ≥0`. -/
theorem ae_eq (h : IsStrongBrownianSDESolution hW X₀ b σ X) (t : ℝ≥0) :
    X t =ᵐ[P] fun ω ↦ X₀ ω + (∫ s, b s ω (X s ω) ∂(timeMeasure t)) +
      hW.itoIntegral (fun s ω' ↦ σ s ω' (X s ω')) t ω := h.isBrownianItoProcess.ae_eq_decomp t

/-- At time `0`, `X 0` agrees `P`-almost everywhere with `X₀`. -/
theorem zero_ae_eq (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) : X 0 =ᵐ[P] X₀ :=
  h.isBrownianItoProcess.zero_ae_eq hc

/-- Each marginal `X t` belongs to `L²(P)`. -/
theorem memLp (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) (t : ℝ≥0) : MemLp (X t) 2 P :=
  h.isBrownianItoProcess.memLp hc t

/-- The running maximum `sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)` belongs to `L²(P)`. -/
theorem memLp_sSup_abs_Icc (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) 2 P :=
  h.isBrownianItoProcess.memLp_sSup_abs_Icc hc T

/-- Doob `L²` running-maximum bound on `[0, T]` for a strong `L²` Brownian SDE solution. -/
theorem integral_sq_sSup_abs_Icc_le (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ |X t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤ 3 * ∫ ω, X₀ ω ^ 2 ∂P +
      3 * (T : ℝ) * ∫ p, b p.1 p.2 (X p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) +
      12 * ∫ p, σ p.1 p.2 (X p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) :=
  h.isBrownianItoProcess.integral_sq_sSup_abs_Icc_le hc T

/-- Uncurried product `L²((timeMeasure T).prod P)` membership of a strong `L²` SDE solution. -/
theorem memLp_uncurry_timeMeasure (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
  isBrownianItoProcess_memLp_uncurry_timeMeasure hc h.isBrownianItoProcess T

/-- **Pathwise uniqueness up to indistinguishability**: any two strong `L²` solutions of the same
scalar Brownian SDE with finite-horizon Lipschitz coefficients are `P`-indistinguishable. -/
theorem indist (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hlip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω x y,
      |b t ω x - b t ω y| ≤ L * |x - y| ∧ |σ t ω x - σ t ω y| ≤ L * |x - y|)
    (h₁ : IsStrongBrownianSDESolution hW X₀ b σ X₁)
    (h₂ : IsStrongBrownianSDESolution hW X₀ b σ X₂) : X₁ ≡ᵐ[P] X₂ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [indist_iff_forall_ae_eq h₁.ae_continuous h₂.ae_continuous]; intro T
  have hΔ : IsBrownianItoProcess hW 0
      ((fun t ω ↦ b t ω (X₁ t ω)) - fun t ω ↦ b t ω (X₂ t ω))
      ((fun t ω ↦ σ t ω (X₁ t ω)) - fun t ω ↦ σ t ω (X₂ t ω)) (X₁ - X₂) := by
    simpa only [sub_self] using h₁.isBrownianItoProcess.sub hc h₂.isBrownianItoProcess
  obtain ⟨L, -, hL_bd⟩ := hlip T
  let φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (sSup ((fun r ↦ |(X₁ - X₂) r ω|) '' Set.Icc 0 t)) ^ 2 ∂P
  let K : ℝ := (3 * (T : ℝ) + 12) * L ^ 2
  have hiter := iterated_setIntegral_Ioc_le_pow_div_factorial (D := fun _ ↦ φ) (M := φ T)
    (by positivity : 0 ≤ K) (fun _ ht ↦ monotone_integral_sq_sSup_Icc hc hΔ ht)
    (fun _ ↦ integrableOn_integral_sq_sSup_Icc hc hΔ T) fun _ t ht ↦
      itoProcess_zero_sup_sq_step hc ht hL_bd hΔ hΔ
        (h₁.memLp_uncurry_timeMeasure hc t) (h₂.memLp_uncurry_timeMeasure hc t)
  have hlim : Tendsto (fun k : ℕ ↦ φ T * ((K * (T : ℝ)) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using ((Real.summable_pow_div_factorial (K * (T : ℝ))).tendsto_atTop_zero).const_mul (φ T)
  have hφT_zero : φ T = 0 := le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ by simpa only [mul_div_assoc] using hiter k T le_rfl))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hΔ.memLp_sSup_abs_Icc hc T).integrable_sq).mp hφT_zero, hΔ.ae_continuous] with ω hω hcω
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_le_sSup_Icc hcω le_rfl).trans_eq (sq_eq_zero_iff.mp hω)))

/-- Specialization of `IsStrongBrownianSDESolution.indist` under `IsLipschitzBrownianSDECoeff`. -/
theorem indist_of_coeff (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ)
    (h₁ : IsStrongBrownianSDESolution hW X₀ b σ X₁)
    (h₂ : IsStrongBrownianSDESolution hW X₀ b σ X₂) : X₁ ≡ᵐ[P] X₂ :=
  h₁.indist hc hcoeff.exists_lipschitz h₂

end IsStrongBrownianSDESolution

end SolutionAndUniqueness

/-! ### Global existence via strongly predictable `L²` Picard iteration -/

section GlobalExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private noncomputable def picardSeq (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) : ℕ → ℝ≥0 → Ω → ℝ
  | 0 => fun _ ω ↦ X₀ ω
  | k + 1 => hW.itoProcess X₀ (fun t ω ↦ b t ω (picardSeq hW X₀ b σ k t ω))
      (fun t ω ↦ σ t ω (picardSeq hW X₀ b σ k t ω))

private lemma picardSeq_props (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    ∀ k : ℕ, IsStronglyPredictable ℱ (picardSeq hW X₀ b σ k) ∧
      (∀ T : ℝ≥0, MemLp (Function.uncurry (picardSeq hW X₀ b σ k)) 2 ((timeMeasure T).prod P)) ∧
      ∃ β η : ℝ≥0 → Ω → ℝ, IsBrownianItoProcess hW X₀ β η (picardSeq hW X₀ b σ k) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro k; induction k with
  | zero =>
    have h0_bi : BrownianIntegrable ℱ P 0 :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    refine ⟨((locallyBrownianIntegrable_const_iff (P := P)).mpr hX₀_meas).isStronglyPredictable,
      fun T ↦ hX₀_lp.comp_snd (timeMeasure T), 0, 0, isBrownianItoProcess_iff.mpr
        ⟨hX₀_meas, hX₀_lp, h0_bi, h0_bi, fun _ ↦ hX₀_meas.mono (ℱ.mono bot_le),
          .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩⟩
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hI0
    have hI0' : hW.itoIntegral 0 t ω = 0 := hI0; simp [picardSeq, hI0']
  | succ k ih =>
    obtain ⟨hb_k, hσ_k⟩ := hcoeff.brownianIntegrable_comp ih.1 ih.2.1
    have hito := hW.isBrownianItoProcess_itoProcess hc hX₀_meas hX₀_lp hb_k hσ_k
    exact ⟨hW.isStronglyPredictable_itoProcess hc hX₀_meas hb_k.isStronglyPredictable hσ_k,
      isBrownianItoProcess_memLp_uncurry_timeMeasure hc hito, _, _, hito⟩

private lemma picardSeq_diff_itoProcess (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) (k : ℕ) :
    ∃ β η : ℝ≥0 → Ω → ℝ,
      IsBrownianItoProcess hW 0 β η (picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) := by
  obtain ⟨_, _, β₁, η₁, h₁⟩ := picardSeq_props hW hc hX₀_meas hX₀_lp hcoeff (k + 1)
  obtain ⟨_, _, β₀, η₀, h₀⟩ := picardSeq_props hW hc hX₀_meas hX₀_lp hcoeff k
  exact ⟨β₁ - β₀, η₁ - η₀, by simpa only [sub_self] using h₁.sub hc h₀⟩

private lemma picardSeq_sup_sq_bound (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) (T : ℝ≥0) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ k : ℕ, ∀ t ≤ T,
      ∫ ω, (sSup ((fun r ↦ |(picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) r ω|) ''
        Set.Icc 0 t)) ^ 2 ∂P ≤ M * (K * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let D : ℕ → ℝ≥0 → ℝ := fun k t ↦ ∫ ω,
    (sSup ((fun r ↦ |(picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) r ω|) ''
      Set.Icc 0 t)) ^ 2 ∂P
  obtain ⟨_, _, hΔ₀⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff 0
  obtain ⟨L, -, hlip⟩ := hcoeff.exists_lipschitz T
  let K : ℝ := (3 * (T : ℝ) + 12) * L ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨D 0 T, K, integral_nonneg fun _ ↦ sq_nonneg _, hK,
    iterated_setIntegral_Ioc_le_pow_div_factorial hK
      (fun _ ht ↦ monotone_integral_sq_sSup_Icc hc hΔ₀ ht)
      (fun k ↦ by
        obtain ⟨_, _, hΔ⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff k
        exact integrableOn_integral_sq_sSup_Icc hc hΔ T) fun k t ht ↦ ?_⟩
  obtain ⟨hpred_k, hlp_k, -⟩ := picardSeq_props hW hc hX₀_meas hX₀_lp hcoeff k
  obtain ⟨hpred_k1, hlp_k1, -⟩ := picardSeq_props hW hc hX₀_meas hX₀_lp hcoeff (k + 1)
  obtain ⟨hb_k, hσ_k⟩ := hcoeff.brownianIntegrable_comp hpred_k hlp_k
  obtain ⟨hb_k1, hσ_k1⟩ := hcoeff.brownianIntegrable_comp hpred_k1 hlp_k1
  have hΔ_k1 : IsBrownianItoProcess hW 0
      ((fun s ω ↦ b s ω (picardSeq hW X₀ b σ (k + 1) s ω)) -
        fun s ω ↦ b s ω (picardSeq hW X₀ b σ k s ω))
      ((fun s ω ↦ σ s ω (picardSeq hW X₀ b σ (k + 1) s ω)) -
        fun s ω ↦ σ s ω (picardSeq hW X₀ b σ k s ω))
      (picardSeq hW X₀ b σ (k + 2) - picardSeq hW X₀ b σ (k + 1)) := by
    simpa only [sub_self, picardSeq] using
      (hW.isBrownianItoProcess_itoProcess hc hX₀_meas hX₀_lp hb_k1 hσ_k1).sub hc
        (hW.isBrownianItoProcess_itoProcess hc hX₀_meas hX₀_lp hb_k hσ_k)
  obtain ⟨_, _, hΔ_k⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff k
  exact itoProcess_zero_sup_sq_step hc ht hlip hΔ_k1 hΔ_k (hlp_k1 t) (hlp_k t)

private lemma picardSeq_tsum_ne_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) (N : ℕ) :
    (∑' k, P {ω | ∃ t ≤ (N : ℝ≥0),
      (1 / 2 : ℝ) ^ k < ‖picardSeq hW X₀ b σ (k + 1) t ω - picardSeq hW X₀ b σ k t ω‖}) ≠ ∞ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M, K, hM, hK, hbd⟩ := picardSeq_sup_sq_bound hW hc hX₀_meas hX₀_lp hcoeff (N : ℝ≥0)
  have hle (k : ℕ) : P {ω | ∃ t ≤ (N : ℝ≥0),
      (1 / 2 : ℝ) ^ k < ‖picardSeq hW X₀ b σ (k + 1) t ω - picardSeq hW X₀ b σ k t ω‖} ≤
        ENNReal.ofReal (M * (4 * K * (N : ℝ)) ^ k / (k.factorial : ℝ)) := by
    obtain ⟨_, _, hΔ⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff k
    let S : Ω → ℝ := fun ω ↦ sSup ((fun r ↦
      |(picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) r ω|) '' Set.Icc 0 (N : ℝ≥0))
    have hsub : {ω | ∃ t ≤ (N : ℝ≥0),
        (1 / 2 : ℝ) ^ k < ‖picardSeq hW X₀ b σ (k + 1) t ω - picardSeq hW X₀ b σ k t ω‖} ⊆
        {ω | ¬ Continuous (fun r ↦ (picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) r ω)} ∪
          {ω | (1 / 4 : ℝ) ^ k ≤ S ω ^ 2} := fun ω ⟨t, ht, hlt⟩ ↦ by
      by_cases hcω : Continuous
          (fun r ↦ (picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) r ω)
      · refine Or.inr ?_
        have hle1 : (1 / 2 : ℝ) ^ k ≤
            |(picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) t ω| := by
          simpa [Real.norm_eq_abs] using hlt.le
        have hsq := pow_le_pow_left₀ (by positivity) (hle1.trans (abs_le_sSup_Icc hcω ht)) 2
        rwa [show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num] at hsq
      · exact Or.inl hcω
    have hp1 := (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp hΔ.ae_continuous, zero_add]))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (hΔ.memLp_sSup_abs_Icc hc (N : ℝ≥0)).integrable_sq ((1 / 4 : ℝ) ^ k)
    have hreal : P.real {ω | (1 / 4 : ℝ) ^ k ≤ S ω ^ 2} ≤
        M * (4 * K * (N : ℝ)) ^ k / (k.factorial : ℝ) := by
      refine ((le_div_iff₀' (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ k)).mpr
        (hmarkov.trans (hbd k (N : ℝ≥0) le_rfl))).trans_eq ?_
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h4k : (1 / 4 : ℝ) ^ k ≠ 0 := by positivity
      have hpow : (4 * K * (N : ℝ)) ^ k * (1 / 4 : ℝ) ^ k = (K * ((N : ℝ≥0) : ℝ)) ^ k := by
        rw [NNReal.coe_natCast, ← mul_pow]; congr 1; ring
      rw [div_div, div_eq_div_iff (mul_ne_zero hfk h4k) hfk, ← hpow]; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | (1 / 4 : ℝ) ^ k ≤ S ω ^ 2})] at hp1
    exact hp1.trans (ENNReal.ofReal_le_ofReal hreal)
  have hsumR : Summable (fun k : ℕ ↦ M * (4 * K * (N : ℝ)) ^ k / (k.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (4 * K * (N : ℝ))).mul_left M
  have htsum_ne :
      ∑' k : ℕ, ENNReal.ofReal (M * (4 * K * (N : ℝ)) ^ k / (k.factorial : ℝ)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumR]; exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hle)

/-- **Global strong existence for scalar Lipschitz Brownian SDEs**: on any raw filtration `ℱ`
carrying a continuous filtered Brownian motion `(ℱ, W, P)`, every `L²(ℱ 0)` initial condition `X₀`
and `IsLipschitzBrownianSDECoeff ℱ P b σ` pair have a strongly `ℱ`-predictable strong `L²`
solution `X`. -/
theorem exists_isStrongBrownianSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ X ∧ IsStrongBrownianSDESolution hW X₀ b σ X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hprops := picardSeq_props hW hc hX₀_meas hX₀_lp hcoeff
  obtain ⟨Y, -, hYpath⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (fun k ↦ (hprops k).1.stronglyAdapted)
    (fun k ↦ by obtain ⟨_, _, hito⟩ := (hprops k).2.2; exact hito.ae_continuous)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (picardSeq_tsum_ne_top hW hc hX₀_meas hX₀_lp hcoeff)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ picardSeq hW X₀ b σ k t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun k ↦ (hprops k).1
  have hpath : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, Tendsto (fun k ↦ picardSeq hW X₀ b σ k t ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [hYpath] with ω ⟨hcY, hunif⟩
    have heq (t : ℝ≥0) : X t ω = Y t ω := ((hunif t).tendsto_at le_rfl).limUnder_eq
    exact ⟨hcY.congr fun t ↦ (heq t).symm, fun t ↦ heq t ▸ (hunif t).tendsto_at le_rfl⟩
  have hprod_conv (T : ℝ≥0) : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) ∧
      Tendsto (fun k ↦ ∫ p, (picardSeq hW X₀ b σ k p.1 p.2 - X p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
    obtain ⟨M, K, hM, -, hbd⟩ := picardSeq_sup_sq_bound hW hc hX₀_meas hX₀_lp hcoeff T
    have hstep_prod (k : ℕ) :
        ∫ p, (Function.uncurry (picardSeq hW X₀ b σ (k + 1)) p -
          Function.uncurry (picardSeq hW X₀ b σ k) p) ^ 2 ∂((timeMeasure T).prod P) ≤
          ((T : ℝ) * M) * (K * (T : ℝ)) ^ k / (k.factorial : ℝ) := by
      obtain ⟨_, _, hΔ⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff k
      have hΔ_int := (isBrownianItoProcess_memLp_uncurry_timeMeasure hc hΔ T).integrable_sq
      change ∫ p, ((picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P) ≤ _
      rw [integral_prod (fun p : ℝ≥0 × Ω ↦
        ((picardSeq hW X₀ b σ (k + 1) - picardSeq hW X₀ b σ k) p.1 p.2) ^ 2) hΔ_int]
      have hsec := (ae_timeMeasure_le T).mono fun s hsT ↦
        (integral_mono_ae (hΔ.memLp hc s).integrable_sq (hΔ.memLp_sSup_abs_Icc hc T).integrable_sq
          (hΔ.ae_continuous.mono fun _ hcω ↦ sq_le_sq_sSup_Icc hcω hsT)).trans (hbd k T le_rfl)
      refine (integral_mono_ae hΔ_int.integral_prod_left (integrable_const _) hsec).trans_eq ?_
      rw [integral_const, Measure.real, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul]; ring
    have hconv := memLp_and_tendsto_integral_sq_of_factorial_diff
      (f := fun k ↦ Function.uncurry (picardSeq hW X₀ b σ k)) (g := Function.uncurry X)
      (fun k ↦ (hprops k).2.1 T)
      ((Measure.quasiMeasurePreserving_snd.ae hpath).mono fun ⟨u, _⟩ hω ↦ hω.2 u)
      (mul_nonneg T.coe_nonneg hM) hstep_prod
    exact ⟨hconv.1, hconv.2.2⟩
  obtain ⟨hbX, hσX⟩ := hcoeff.brownianIntegrable_comp hX_pred (fun T ↦ (hprod_conv T).1)
  refine ⟨X, hX_pred, isStrongBrownianSDESolution_iff.mpr (isBrownianItoProcess_iff.mpr
    ⟨hX₀_meas, hX₀_lp, hbX, hσX, hX_pred.stronglyAdapted, hpath.mono fun _ hω ↦ hω.1, fun t ↦ ?_⟩)⟩
  obtain ⟨M, _, hM, -, hbd⟩ := picardSeq_sup_sq_bound hW hc hX₀_meas hX₀_lp hcoeff t
  have hX_eval := memLp_and_tendsto_integral_sq_of_factorial_diff
    (f := fun k ω ↦ picardSeq hW X₀ b σ k t ω) (g := X t)
    (fun k ↦ by obtain ⟨_, _, hito⟩ := (hprops k).2.2; exact hito.memLp hc t)
    (hpath.mono fun _ hω ↦ hω.2 t) hM fun k ↦ by
      obtain ⟨_, _, hΔ⟩ := picardSeq_diff_itoProcess hW hc hX₀_meas hX₀_lp hcoeff k
      exact (integral_mono_ae (hΔ.memLp hc t).integrable_sq
        (hΔ.memLp_sSup_abs_Icc hc t).integrable_sq
        (hΔ.ae_continuous.mono fun _ hcω ↦ sq_le_sq_sSup_Icc hcω le_rfl)).trans (hbd k t le_rfl)
  obtain ⟨L, -, hlip⟩ := hcoeff.exists_lipschitz t
  let Z : ℝ≥0 → Ω → ℝ := hW.itoProcess X₀ (fun s ω ↦ b s ω (X s ω)) (fun s ω ↦ σ s ω (X s ω))
  have hZ_ito := hW.isBrownianItoProcess_itoProcess hc hX₀_meas hX₀_lp hbX hσX
  have hsub_ito (k : ℕ) : IsBrownianItoProcess hW 0
      ((fun s ω ↦ b s ω (picardSeq hW X₀ b σ k s ω)) - fun s ω ↦ b s ω (X s ω))
      ((fun s ω ↦ σ s ω (picardSeq hW X₀ b σ k s ω)) - fun s ω ↦ σ s ω (X s ω))
      (picardSeq hW X₀ b σ (k + 1) - Z) := by
    obtain ⟨hb_k, hσ_k⟩ := hcoeff.brownianIntegrable_comp (hprops k).1 (hprops k).2.1
    simpa only [sub_self, picardSeq] using
      (hW.isBrownianItoProcess_itoProcess hc hX₀_meas hX₀_lp hb_k hσ_k).sub hc hZ_ito
  have heLp_Z :
      Tendsto (fun k ↦ eLpNorm (picardSeq hW X₀ b σ (k + 1) t - Z t) 2 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun k ↦ (hsub_ito k).memLp hc t) ?_
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hprod_conv t).2.const_mul ((3 * (t : ℝ) + 12) * L ^ 2))
    exact (integral_mono_ae ((hsub_ito k).memLp hc t).integrable_sq
      ((hsub_ito k).memLp_sSup_abs_Icc hc t).integrable_sq
      ((hsub_ito k).ae_continuous.mono fun _ hcω ↦ sq_le_sq_sSup_Icc hcω le_rfl)).trans
      (itoProcess_zero_sup_sq_le_prod hc le_rfl hlip (hsub_ito k)
        ((hprops k).2.1 t) (hprod_conv t).1)
  exact (ae_eq_of_tendsto_eLpNorm_two
    (fun k ↦ by obtain ⟨_, _, hito⟩ := (hprops (k + 1)).2.2; exact hito.memLp hc t)
    hX_eval.1 (hZ_ito.memLp hc t) (hX_eval.2.1.comp (tendsto_add_atTop_nat 1)) heLp_Z).trans
    (.of_forall fun ω ↦ hW.itoProcess_apply X₀ _ _ t ω)

/-- **Canonical strong `L²` solution** of `dX_t = b(t, X_t) dt + σ(t, X_t) dW_t` with initial value
`X₀`, defaulting to `0` outside the Lipschitz well-posedness hypotheses. -/
noncomputable def strongBrownianSDESolution (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
      MemLp X₀ 2 P ∧ IsLipschitzBrownianSDECoeff ℱ P b σ then
    (exists_isStrongBrownianSDESolution hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0

/-- Definitional unfolding lemma for `strongBrownianSDESolution`. -/
theorem strongBrownianSDESolution_def (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ)
    (b σ : ℝ≥0 → Ω → ℝ → ℝ) : strongBrownianSDESolution hW X₀ b σ = by
      classical
      exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
          MemLp X₀ 2 P ∧ IsLipschitzBrownianSDECoeff ℱ P b σ then
        (exists_isStrongBrownianSDESolution hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0 := by rfl

/-- `strongBrownianSDESolution hW X₀ b σ` is unconditionally strongly `ℱ`-predictable. -/
theorem isStronglyPredictable_strongBrownianSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (X₀ : Ω → ℝ) (b σ : ℝ≥0 → Ω → ℝ → ℝ) :
    IsStronglyPredictable ℱ (strongBrownianSDESolution hW X₀ b σ) := by
  classical
  rw [strongBrownianSDESolution_def]
  by_cases h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ StronglyMeasurable[ℱ 0] X₀ ∧
      MemLp X₀ 2 P ∧ IsLipschitzBrownianSDECoeff ℱ P b σ
  · rw [dite_eq_left h]
    exact (exists_isStrongBrownianSDESolution hW h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1
  · rw [dite_eq_right h]; exact stronglyMeasurable_zero

/-- Under the Lipschitz well-posedness hypotheses, `strongBrownianSDESolution hW X₀ b σ` satisfies
`IsStrongBrownianSDESolution hW X₀ b σ`. -/
theorem isStrongBrownianSDESolution_strongBrownianSDESolution
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ) :
    IsStrongBrownianSDESolution hW X₀ b σ (strongBrownianSDESolution hW X₀ b σ) := by
  classical
  rw [strongBrownianSDESolution_def, dite_eq_left ⟨hc, hX₀_meas, hX₀_lp, hcoeff⟩]
  exact (exists_isStrongBrownianSDESolution hW hc hX₀_meas hX₀_lp hcoeff).choose_spec.2

/-- Every strong `L²` solution under `IsLipschitzBrownianSDECoeff` is `P`-indistinguishable from
`strongBrownianSDESolution hW X₀ b σ`. -/
theorem IsStrongBrownianSDESolution.indist_strongBrownianSDESolution
    {hW : IsFilteredPreBrownianReal ℱ W P} {X₀ : Ω → ℝ}
    {b σ : ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hcoeff : IsLipschitzBrownianSDECoeff ℱ P b σ)
    (h : IsStrongBrownianSDESolution hW X₀ b σ X) :
    X ≡ᵐ[P] strongBrownianSDESolution hW X₀ b σ :=
  h.indist_of_coeff hc hcoeff (isStrongBrownianSDESolution_strongBrownianSDESolution hW hc
    h.stronglyMeasurable_init h.memLp_init hcoeff)
end GlobalExistence

/-! ### `[Nontrivial]` Ornstein–Uhlenbeck and jump witnesses on Wiener space -/

section Witnesses
private lemma exists_wiener_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    continuous_gluedWienerProcess⟩

private lemma isLipschitzBrownianSDECoeff_ornsteinUhlenbeck {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsLipschitzBrownianSDECoeff ℱ P (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩,
    fun _ ↦ ⟨1, zero_le_one, fun _ _ _ x y ↦ ⟨?_, ?_⟩⟩⟩
  · rw [one_mul, show -x - -y = -(x - y) by ring, abs_neg]
  · rw [sub_self, abs_zero, one_mul]; exact abs_nonneg _

private noncomputable abbrev ouSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    ℝ≥0 → Ω → ℝ := strongBrownianSDESolution hW 0 (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1)

/-- **Positive `[Nontrivial]` witness (Ornstein–Uhlenbeck SDE)**: on `stdWienerInfinitePi` driven
by `gluedWienerProcess`, `b _ _ x = -x` and `σ _ _ _ = 1` satisfy `IsLipschitzBrownianSDECoeff`,
and the canonical strongly predictable solution `X` with `X₀ = 0` satisfies
`IsStrongBrownianSDESolution` with unit-time variance `E[(X 1)²] = (1 - exp (-2)) / 2`. -/
theorem exists_nontrivial_isStrongBrownianSDESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsLipschitzBrownianSDECoeff ℱ P (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) ∧
      IsStronglyPredictable ℱ X ∧
      IsStrongBrownianSDESolution hW 0 (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) X ∧
      ∫ ω, (X 1 ω) ^ 2 ∂P = (1 - Real.exp (-2)) / 2 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  have hcoeff := isLipschitzBrownianSDECoeff_ornsteinUhlenbeck ℱ P
  have hX : IsStrongBrownianSDESolution hW 0 (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) (ouSolution hW) :=
    isStrongBrownianSDESolution_strongBrownianSDESolution hW hc
      stronglyMeasurable_zero MemLp.zero hcoeff
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, ouSolution hW, hnt, hcW, hcoeff,
    isStronglyPredictable_strongBrownianSDESolution hW 0 _ _, hX, ?_⟩
  let f : ℝ → ℝ := fun s ↦ Real.exp (2 * s); let f' : ℝ → ℝ := fun s ↦ 2 * Real.exp (2 * s)
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) (1 : ℝ≥0), HasDerivWithinAt f (f' s) (Set.Icc 0 (1 : ℝ≥0)) s :=
    fun s _ ↦ ((((hasDerivAt_id' s).const_mul 2).exp).congr_deriv
      (by dsimp only [f']; ring)).hasDerivWithinAt
  have hf' : ContinuousOn f' (Set.Icc (0 : ℝ) (1 : ℝ≥0)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.continuousOn
  have hibp := hX.isBrownianItoProcess.integral_mul_det_eq hc hX.isBrownianItoProcess 1 hf hf'
  simp only [f, NNReal.coe_one, mul_one, Pi.zero_apply, mul_zero, integral_zero, sub_zero] at hibp
  simp_rw [← sq] at hibp
  have hsec (u : ℝ≥0) : ∫ ω, (ouSolution hW u ω * -ouSolution hW u ω +
      -ouSolution hW u ω * ouSolution hW u ω + (1 : ℝ)) ∂P =
        -2 * (∫ ω, (ouSolution hW u ω) ^ 2 ∂P) + 1 := by
    rw [show (fun ω ↦ ouSolution hW u ω * -ouSolution hW u ω +
          -ouSolution hW u ω * ouSolution hW u ω + (1 : ℝ)) =
        fun ω ↦ -2 * (ouSolution hW u ω) ^ 2 + 1 by ext ω; ring,
      integral_add ((hX.memLp hc u).integrable_sq.const_mul (-2)) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s : ℝ ↦ Real.exp (2 * s))
      (fun s _ ↦ by rw [hsec s.toNNReal]; dsimp only [f']; ring),
    ← intervalIntegral.integral_of_le zero_le_one] at hibp
  have hint_exp : ∫ s in (0 : ℝ)..1, Real.exp (2 * s) = (Real.exp 2 - 1) / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r) / 2) (Real.exp (2 * s)) s := fun s _ ↦
      ((((hasDerivAt_id' s).const_mul 2).exp).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    norm_num; ring
  rw [hint_exp] at hibp; rw [Real.exp_neg 2]
  have : Real.exp 2 * ((1 - (Real.exp 2)⁻¹) / 2) = (Real.exp 2 - 1) / 2 := by
    field_simp [(Real.exp_pos 2).ne']
  nlinarith [Real.exp_pos 2]

/-- **Negative `[Nontrivial]` witness**: on `stdWienerInfinitePi` driven by `gluedWienerProcess`,
the adapted jump process `X t _ = if t = 0 then 0 else 1` fails `IsStrongBrownianSDESolution` for
the Lipschitz Ornstein–Uhlenbeck coefficients. -/
theorem exists_nontrivial_not_isStrongBrownianSDESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsLipschitzBrownianSDECoeff ℱ P (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) ∧
      StronglyAdapted ℱ X ∧
      ¬ IsStrongBrownianSDESolution hW 0 (fun _ _ x ↦ -x) (fun _ _ _ ↦ 1) X := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW⟩ := exists_wiener_model
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t = 0 then 0 else 1
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ by
    by_cases ht : t = 0
    · rw [show X t = 0 by ext _; simp [X, ht]]; exact stronglyMeasurable_zero
    · rw [show X t = fun _ ↦ (1 : ℝ) by ext _; simp [X, ht]]; exact stronglyMeasurable_const
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW, X, hnt, hcW,
    isLipschitzBrownianSDECoeff_ornsteinUhlenbeck ℱ P, hX_sa, fun hsol ↦ ?_⟩
  obtain ⟨ω, hcont⟩ := hsol.ae_continuous.exists
  have hlim : Tendsto (fun n : ℕ ↦ X (1 / ((n : ℝ≥0) + 1)) ω) atTop (𝓝 (X 0 ω)) :=
    (hcont.tendsto 0).comp
      (NNReal.tendsto_coe.mp (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [show (fun n : ℕ ↦ X (1 / ((n : ℝ≥0) + 1)) ω) = fun _ ↦ (1 : ℝ) from
      funext fun n ↦ ite_eq_right_iff.mpr fun h0 ↦
        absurd h0 (by positivity : (1 / ((n : ℝ≥0) + 1) : ℝ≥0) ≠ 0),
    show X 0 ω = 0 by simp [X]] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Witnesses
end ProbabilityTheory
end
end
