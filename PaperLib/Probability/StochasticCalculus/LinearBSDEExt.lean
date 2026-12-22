module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MultiMartingaleRepresentationExt
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Backward SDEs and Base Affine-Monotone Coupled FBSDEs

This module proves global $L^2$ strong solvability of multidimensional linear backward stochastic
differential equations driven by a finite family of independent continuous filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` on `[0, T]` under standard Lean axioms,
together with the `r = 0` conditional expectation representation and the decoupling $\alpha = 0$
base step for the Peng--Wu continuation method:

1. **`ProbabilityTheory.exists_linearBSDE_solution`**:
   global strong $L^2$ existence for $-dY_t = (-r Y_t + h_t)\,dt - Z_t\,dB_t$ on `[0, T]` with
   terminal condition $Y_T = \xi \in L^2(\mathcal{F}_T)$ and $Z_t = 0$ for $t > T$, via exponential
   integrating factors, deterministic-kernel stochastic Fubini, and multidimensional Brownian
   martingale representation.
2. **`ProbabilityTheory.linearBSDE_zero_condExp_ae_eq`**:
   conditional expectation formula
   $Y_t = \mathbb{E}[\xi + \int_t^T h_s\,ds \mid \mathcal{F}_t]$ $\mathbb{P}$-a.s. for `r = 0`.
3. **`ProbabilityTheory.exists_affineMonotoneFBSDESolution`**:
   global strong $L^2$ solvability of the decoupled-plus-affine monotone system ($\alpha = 0$,
   $s \in \{1, -1\}$) via the Peng--Wu reduction $P_t = Y_t + s X_t$.

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Linear Backward SDEs -/

section LinearBSDE

variable {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma nnvolume_singleton (u : ℝ≥0) : (nnvolume : Measure ℝ≥0) {u} = 0 := by
  rw [nnvolume_def, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) NNReal.coe_injective
    (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
    _ (MeasurableSet.singleton u)]
  simp

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ s in Set.Ioc a b, φ (s : ℝ) ∂nnvolume = ∫ r in (a : ℝ)..(b : ℝ), φ r := by
  have h1 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), φ r =
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), φ r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
        a.coe_nonneg.trans hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab), h1,
    setIntegral_map measurableSet_Ioc hφ.aestronglyMeasurable NNReal.continuous_coe.aemeasurable,
    hpre]

private lemma setIntegral_Ioc_exp_mul_nnvolume (r : ℝ) {u t : ℝ≥0} (hut : u ≤ t) :
    ∫ s in Set.Ioc u t, r * Real.exp (r * (s : ℝ)) ∂nnvolume =
      Real.exp (r * (t : ℝ)) - Real.exp (r * (u : ℝ)) := by
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hut (fun s ↦ r * Real.exp (r * s))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ Real.exp (r * s)) (fun s _ ↦ ?_)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  simpa only [mul_comm r (Real.exp (r * s)), mul_one, id_eq] using
    ((hasDerivAt_id' s).const_mul r).exp

private lemma deterministic_exp_fubini {r : ℝ} {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    Real.exp (r * (t : ℝ)) * ∫ u in Set.Ioc 0 t, Real.exp (-r * (u : ℝ)) * f u ∂nnvolume =
      (∫ s in Set.Ioc 0 t, r * Real.exp (r * (s : ℝ)) *
        (∫ u in Set.Ioc 0 s, Real.exp (-r * (u : ℝ)) * f u ∂nnvolume) ∂nnvolume) +
      ∫ u in Set.Ioc 0 t, f u ∂nnvolume := by
  let ν : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let K : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦
    if p.2 ≤ p.1 then r * Real.exp (r * (p.1 : ℝ)) * (Real.exp (-r * (p.2 : ℝ)) * f p.2) else 0
  have hK_int : Integrable K (ν.prod ν) := by
    have hmeas : AEStronglyMeasurable K (ν.prod ν) := by
      have hm_base : AEStronglyMeasurable
          (fun p : ℝ≥0 × ℝ≥0 ↦
            r * Real.exp (r * (p.1 : ℝ)) * (Real.exp (-r * (p.2 : ℝ)) * f p.2)) (ν.prod ν) :=
        ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul NNReal.continuous_coe.measurable))).comp
          measurable_fst).aestronglyMeasurable.mul
          (((Real.continuous_exp.measurable.comp
            (measurable_const.mul NNReal.continuous_coe.measurable)).comp
            measurable_snd).aestronglyMeasurable.mul
            (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))
      have hK_eq : K = ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator
          (fun p ↦ r * Real.exp (r * (p.1 : ℝ)) * (Real.exp (-r * (p.2 : ℝ)) * f p.2)) := by
        ext p; simp [K, Set.indicator]
      rw [hK_eq]
      exact hm_base.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
    let C : ℝ := |r| * Real.exp (|r| * (t : ℝ)) * Real.exp (|r| * (t : ℝ))
    have hf_snd : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ C * |f p.2|) (ν.prod ν) :=
      (hf.norm.comp_snd ν).const_mul C |>.congr (.of_forall fun p ↦ by simp)
    refine hf_snd.mono hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioc), Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioc)] with ⟨s, u⟩ hs hu
    dsimp only [K]
    split_ifs with hus
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (r * (s : ℝ)) ≤ Real.exp (|r| * (t : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg s.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (abs_nonneg r)))
      have h2 : Real.exp (-r * (u : ℝ)) ≤ Real.exp (|r| * (t : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg, abs_of_nonneg u.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) (abs_nonneg r)))
      calc |r| * Real.exp (r * (s : ℝ)) * (Real.exp (-r * (u : ℝ)) * |f u|)
          ≤ |r| * Real.exp (|r| * (t : ℝ)) * (Real.exp (|r| * (t : ℝ)) * |f u|) := by gcongr
        _ = C * |f u| := by dsimp only [C]; ring
    · rw [norm_zero]; positivity
  have hexp_int :
      IntegrableOn (fun u : ℝ≥0 ↦ Real.exp (-r * (u : ℝ)) * f u) (Set.Ioc 0 t) nnvolume := by
    refine (hf.norm.const_mul (Real.exp (|r| * (t : ℝ)))).mono' ?_ ?_
    · exact ((Real.continuous_exp.measurable.comp
        (measurable_const.mul NNReal.continuous_coe.measurable)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 : Real.exp (-r * (u : ℝ)) ≤ Real.exp (|r| * (t : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg, abs_of_nonneg u.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) (abs_nonneg r)))
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hleft : ∫ p, K p ∂(ν.prod ν) = ∫ s in Set.Ioc 0 t, r * Real.exp (r * (s : ℝ)) *
      (∫ u in Set.Ioc 0 s, Real.exp (-r * (u : ℝ)) * f u ∂nnvolume) ∂nnvolume := by
    rw [integral_prod _ hK_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← integral_const_mul]
    have hK_eq : Set.EqOn (fun u ↦ K (s, u))
        ((Set.Ioc 0 s).indicator fun u : ℝ≥0 ↦ r * Real.exp (r * (s : ℝ)) *
          (Real.exp (-r * (u : ℝ)) * f u)) (Set.Ioc 0 t) := by
      intro u hu
      dsimp only [K]
      by_cases hus : u ≤ s
      · have hmem : u ∈ Set.Ioc 0 s := ⟨hu.1, hus⟩
        rw [ite_eq_left hus, indicator_of_mem hmem]
      · have hnot : u ∉ Set.Ioc 0 s := fun h ↦ hus h.2
        rw [ite_eq_right hus, indicator_of_notMem hnot]
    change ∫ u, K (s, u) ∂(nnvolume.restrict (Set.Ioc 0 t)) = _
    rw [setIntegral_congr_fun measurableSet_Ioc hK_eq,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hs.2)]
  have hright : ∫ p, K p ∂(ν.prod ν) =
      Real.exp (r * (t : ℝ)) * ∫ u in Set.Ioc 0 t, Real.exp (-r * (u : ℝ)) * f u ∂nnvolume -
      ∫ u in Set.Ioc 0 t, f u ∂nnvolume := by
    rw [integral_prod_symm _ hK_int]
    have hinner : Set.EqOn
        (fun u ↦ ∫ s, K (s, u) ∂ν)
        (fun u ↦ (Real.exp (r * (t : ℝ)) - Real.exp (r * (u : ℝ))) *
          (Real.exp (-r * (u : ℝ)) * f u)) (Set.Ioc 0 t) := by
      intro u hu
      have hae : (fun s ↦ K (s, u)) =ᵐ[ν]
          (Set.Ioc u t).indicator fun s : ℝ≥0 ↦ r * Real.exp (r * (s : ℝ)) *
            (Real.exp (-r * (u : ℝ)) * f u) := by
        have hsing : ν {u} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans (nnvolume_singleton u).le) bot_le
        have hne : ∀ᵐ s ∂ν, s ≠ u := by
          have hset : {s : ℝ≥0 | ¬ s ≠ u} = {u} := by ext s; simp
          rw [ae_iff, hset]
          exact hsing
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hsu
        dsimp only [K]
        by_cases hus : u ≤ s
        · have hmem : s ∈ Set.Ioc u t := ⟨lt_of_le_of_ne hus hsu.symm, hs.2⟩
          rw [ite_eq_left hus, indicator_of_mem hmem]
        · have hnot : s ∉ Set.Ioc u t := fun h ↦ hus h.1.le
          rw [ite_eq_right hus, indicator_of_notMem hnot]
      dsimp only
      rw [integral_congr_ae hae]
      change ∫ s in Set.Ioc 0 t, (Set.Ioc u t).indicator
          (fun s ↦ r * Real.exp (r * (s : ℝ)) * (Real.exp (-r * (u : ℝ)) * f u)) s ∂nnvolume = _
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hu.1.le),
        integral_mul_const, setIntegral_Ioc_exp_mul_nnvolume r hu.2]
    change ∫ u in Set.Ioc 0 t, (∫ s, K (s, u) ∂ν) ∂nnvolume = _
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hrew : (fun u : ℝ≥0 ↦ (Real.exp (r * (t : ℝ)) - Real.exp (r * (u : ℝ))) *
          (Real.exp (-r * (u : ℝ)) * f u)) =
        fun u : ℝ≥0 ↦ Real.exp (r * (t : ℝ)) * (Real.exp (-r * (u : ℝ)) * f u) - f u := by
      ext u
      calc (Real.exp (r * (t : ℝ)) - Real.exp (r * (u : ℝ))) * (Real.exp (-r * (u : ℝ)) * f u)
          = Real.exp (r * (t : ℝ)) * (Real.exp (-r * (u : ℝ)) * f u) -
              (Real.exp (r * (u : ℝ)) * Real.exp (-r * (u : ℝ))) * f u := by ring
        _ = _ := by
          rw [← Real.exp_add, show r * (u : ℝ) + -r * (u : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u _ ↦ congrFun hrew u),
      integral_sub (hexp_int.const_mul _) hf, integral_const_mul]
  linarith

private lemma brownianIntegrable_ite_exp_mul {T : ℝ≥0} (r : ℝ)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then Real.exp (r * (s : ℝ)) * H s ω else 0) := by
  have hw_pred : IsStronglyPredictable ℱ
      (fun s (_ : Ω) ↦ if s ≤ T then Real.exp (r * (s : ℝ)) else 0) :=
    Measurable.isStronglyPredictable_ite_zero
      (((Real.continuous_exp.measurable.comp
        (measurable_const.mul NNReal.continuous_coe.measurable))).comp
        ℱ.measurable_fst_predictable) measurableSet_Iic
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ if s ≤ T then Real.exp (r * (s : ℝ)) * H s ω else 0) := by
    rw [show (fun s ω ↦ if s ≤ T then Real.exp (r * (s : ℝ)) * H s ω else 0) =
        (fun s (_ : Ω) ↦ if s ≤ T then Real.exp (r * (s : ℝ)) else 0) * H by
      ext s ω; simp only [Pi.mul_apply]; split_ifs <;> ring]
    exact hw_pred.mul hH.isStronglyPredictable
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  refine ((hH.memLp_timeMeasure S).const_mul (Real.exp (|r| * (T : ℝ)))).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  change ‖if p.1 ≤ T then Real.exp (r * (p.1 : ℝ)) * H p.1 p.2 else 0‖ ≤
    ‖Real.exp (|r| * (T : ℝ)) * H p.1 p.2‖
  split_ifs with hp
  · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (r * (p.1 : ℝ)) ≤ Real.exp (|r| * (T : ℝ)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg p.1.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (abs_nonneg r)))
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · rw [norm_zero]; positivity

private lemma brownianIntegrable_ite_Ioc_exp_mul
    {t : ℝ≥0} (c : ℝ) {Q : ℝ≥0 → Ω → ℝ} (hQ : BrownianIntegrable ℱ P Q) :
    BrownianIntegrable ℱ P (fun u ω' ↦
      (if u ∈ Set.Ioc 0 t then Real.exp (c * (u : ℝ)) else 0) * Q u ω') := by
  have hpos : BrownianIntegrable ℱ P (fun u ω' ↦ if 0 < u then Q u ω' else 0) := by
    refine ⟨Measurable.isStronglyPredictable_ite_zero
        hQ.isStronglyPredictable.measurable measurableSet_Ioi, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact (hQ.memLp_timeMeasure S).mono
      ((Measurable.isStronglyPredictable_ite_zero
        hQ.isStronglyPredictable.measurable measurableSet_Ioi).mono
        ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change ‖if 0 < p.1 then Q p.1 p.2 else 0‖ ≤ ‖Q p.1 p.2‖
        split_ifs <;> simp)
  have heq : (fun u ω' ↦ (if u ∈ Set.Ioc 0 t then Real.exp (c * (u : ℝ)) else 0) * Q u ω') =
      fun u ω' ↦ if u ≤ t then Real.exp (c * (u : ℝ)) *
        (if 0 < u then Q u ω' else 0) else 0 := by
    ext u ω'; by_cases hu0 : 0 < u <;> by_cases hut : u ≤ t <;> simp [Set.mem_Ioc, hu0, hut]
  rw [heq]
  exact brownianIntegrable_ite_exp_mul c hpos

private lemma linearBSDE_coord_brownianIntegrable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} (r p₀ : ℝ) {hCut : ℝ≥0 → Ω → ℝ} (hhCut : BrownianIntegrable ℱ P hCut)
    {Q : ι → ℝ≥0 → Ω → ℝ} (hQ : ∀ j, BrownianIntegrable ℱ P (Q j)) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
      p₀ - (∫ s in Set.Ioc 0 t, hCut s ω ∂nnvolume) + indepMultiIto hB Q t ω
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (r * (min t T : ℝ)) * M t ω
    IsStronglyPredictable ℱ Y ∧ BrownianIntegrable ℱ P Y := by
  have := hB.isProbabilityMeasure
  intro M Y
  let intH (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 t, hCut s ω ∂nnvolume
  have hM_pred : IsStronglyPredictable ℱ M := by
    have h1 : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ p₀) := stronglyMeasurable_const
    have h2 : IsStronglyPredictable ℱ intH :=
      isStronglyPredictable_integral_Ioc hhCut.isStronglyPredictable
    have h3 : IsStronglyPredictable ℱ (indepMultiIto hB Q) :=
      hB.isStronglyPredictable_indepMultiIto hc hQ
    rw [show M = ((fun (_ : ℝ≥0) (_ : Ω) ↦ p₀) - intH) + indepMultiIto hB Q from rfl]
    exact (h1.sub h2).add h3
  have hY_pred : IsStronglyPredictable ℱ Y := by
    have hw : IsStronglyPredictable ℱ
        (fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (r * (min t T : ℝ))) :=
      (((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).measurable))).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    exact hw.mul hM_pred
  refine ⟨hY_pred, hY_pred, fun S ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have haesm : AEStronglyMeasurable (Function.uncurry Y) ((timeMeasure S).prod P) :=
    (hY_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hint_prod : MemLp (Function.uncurry intH) 2 ((timeMeasure S).prod P) := by
    have hm_int : AEStronglyMeasurable (Function.uncurry intH) ((timeMeasure S).prod P) :=
      ((isStronglyPredictable_integral_Ioc hhCut.isStronglyPredictable).mono
        ℱ.predictable_le_prod).aestronglyMeasurable
    have hint_S : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 S, (hCut s ω) ^ 2 ∂nnvolume) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
        (hhCut.memLp_timeMeasure S).integrable_sq.integral_prod_right
    have habs_S : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 S, |hCut s ω| ∂nnvolume) 2 P := by
      have habs_m : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 S, |hCut s ω| ∂nnvolume) P := by
        simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
          (((hhCut.memLp_timeMeasure S).integrable one_le_two).abs).integral_prod_right
            |>.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq habs_m).mpr
        ((hint_S.const_mul (S : ℝ)).mono' (habs_m.pow 2) ?_)
      filter_upwards [(hhCut.memLp_timeMeasure S).integrable_sq.prod_left_ae,
        ((hhCut.memLp_timeMeasure S).integrable one_le_two).prod_left_ae] with ω hsq hm
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_setIntegral_Ioc_abs_le
        ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq)
    refine (habs_S.comp_snd (timeMeasure S)).mono hm_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      hhCut.locallyBrownianIntegrable.ae_integrableOn] with ⟨s, ω⟩ hs hω
    dsimp only [Function.uncurry_apply_pair, intH]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
      (hω S).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Set.Ioc_subset_Ioc_right hs.2).eventuallySubset)
  have hito_prod : MemLp (fun p : ℝ≥0 × Ω ↦ indepMultiIto hB Q p.1 p.2) 2
      ((timeMeasure S).prod P) := by
    have hvec : IsMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        (indepMultiIto hB Q) 0 0 Q := by
      rw [isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const 0, hB.isStronglyPredictable_indepMultiIto hc hQ,
        hB.ae_continuous_indepMultiIto hc hQ, fun t ↦ hB.memLp_indepMultiIto hc hQ t,
        (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
        hQ, fun t ↦ .of_forall fun ω ↦ by simp [indepMultiIto_apply]⟩
    exact hvec.memLp_timeMeasure hc S
  have hM_prod : MemLp (Function.uncurry M) 2 ((timeMeasure S).prod P) :=
    ((memLp_const p₀).sub hint_prod).add hito_prod
  refine (hM_prod.const_mul (Real.exp (|r| * (T : ℝ)))).mono haesm (.of_forall fun p ↦ ?_)
  change |Real.exp (r * (min p.1 T : ℝ)) * M p.1 p.2| ≤
    |Real.exp (|r| * (T : ℝ)) * M p.1 p.2|
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hle : Real.exp (r * (min p.1 T : ℝ)) ≤ Real.exp (|r| * (T : ℝ)) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (le_min p.1.coe_nonneg T.coe_nonneg)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg r)))
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma linearBSDE_coord_ito_fubini
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} (r : ℝ) {Q : ι → ℝ≥0 → Ω → ℝ} (hQ_bi : ∀ j, BrownianIntegrable ℱ P (Q j))
    {Z : ι → ℝ≥0 → Ω → ℝ} (hZ_bi : ∀ j, BrownianIntegrable ℱ P (Z j))
    (hZ_eq : ∀ j t ω, Z j t ω = if t ≤ T then Real.exp (r * (t : ℝ)) * Q j t ω else 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ Real.exp (r * (t : ℝ)) * indepMultiIto hB Q t ω) =ᵐ[P] fun ω ↦
      (∫ s in Set.Ioc 0 t, r * Real.exp (r * (s : ℝ)) * indepMultiIto hB Q s ω ∂nnvolume) +
        ∑ j : ι, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) t ω := by
  have := hB.isProbabilityMeasure
  let w : ℝ≥0 → ℝ := fun s ↦ r * Real.exp (r * (s : ℝ))
  have hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Set.Ioc 0 t)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).aestronglyMeasurable
  have hw_bdd : ∃ C, ∀ s ∈ Set.Ioc 0 t, |w s| ≤ C := by
    refine ⟨|r| * Real.exp (|r| * (t : ℝ)), fun s hs ↦ ?_⟩
    dsimp only [w]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg s.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (abs_nonneg r)))) (abs_nonneg r)
  have hsf := hB.weighted_multi_stochastic_fubini_Ioc_ae_eq hc hQ_bi
    zero_le hw_meas hw_bdd
  let I_exp := indepMultiIto hB (fun j u ω' ↦
    (if u ∈ Set.Ioc 0 t then Real.exp (r * (u : ℝ)) else 0) * Q j u ω') t
  let I_cst := indepMultiIto hB (fun j u ω' ↦
    (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω') t
  have hZ_cut (j : ι) : (fun u ω' ↦ if u ≤ T then Z j u ω' else 0) = Z j := by
    ext u ω'; rw [hZ_eq j u ω']; split_ifs <;> simp
  have hI_exp_ae : I_exp =ᵐ[P] indepMultiIto hB (fun j u ω' ↦ if u ≤ T then Z j u ω' else 0) t := by
    have hbi_exp (j : ι) := brownianIntegrable_ite_Ioc_exp_mul r (hQ_bi j) (t := t)
    have hstep1 (j : ι) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦
          (if u ∈ Set.Ioc 0 t then Real.exp (r * (u : ℝ)) else 0) * Q j u ω') t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u ω' ↦ if u ≤ t then Z j u ω' else 0) t := by
      refine ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j)
        (hbi_exp j) ((hZ_bi j).ite_le_const t).isStronglyPredictable fun U ↦ ?_).ae_eq_eval t
      have hpos_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure U).prod P), 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.1)
      filter_upwards [hpos_ae] with ⟨u, ω'⟩ hu0
      change (if u ∈ Set.Ioc 0 t then Real.exp (r * (u : ℝ)) else 0) * Q j u ω' =
        if u ≤ t then Z j u ω' else 0
      by_cases hut : u ≤ t
      · have hmem : u ∈ Set.Ioc 0 t := ⟨hu0, hut⟩
        rw [ite_eq_left hmem, ite_eq_left hut, hZ_eq j u ω', ite_eq_left (hut.trans ht)]
      · have hnmem : u ∉ Set.Ioc 0 t := fun h ↦ hut h.2
        rw [ite_eq_right hnmem, ite_eq_right hut, zero_mul]
    have hstep2 (j : ι) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u ω' ↦ if u ≤ t then Z j u ω' else 0) t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (Z j) t := by
      filter_upwards [((hB.coord_isFilteredPreBrownianReal j).itoIntegral_indicator_Iic_indist
        (hc j) (hZ_bi j) t).ae_eq_eval t] with ω hω
      simpa only [min_self] using hω
    filter_upwards [ae_all_iff.mpr hstep1, ae_all_iff.mpr hstep2] with ω h1 h2
    simp only [I_exp, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (h1 j).trans (by rw [h2 j, hZ_cut j])
  have hbi_cst (j : ι) : BrownianIntegrable ℱ P (fun u ω' ↦
      (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω') := by
    rw [show (fun u ω' ↦ (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω') =
        fun u ω' ↦ Real.exp (r * (t : ℝ)) *
          ((if u ∈ Set.Ioc 0 t then Real.exp (0 * (u : ℝ)) else 0) * Q j u ω') by
      ext u ω'; simp only [zero_mul, Real.exp_zero]; split_ifs <;> ring]
    exact (brownianIntegrable_ite_Ioc_exp_mul 0 (hQ_bi j) (t := t)).const_mul _
  have hI_cst_ae : I_cst =ᵐ[P] fun ω ↦ Real.exp (r * (t : ℝ)) * indepMultiIto hB Q t ω := by
    have hbi_rhs (j : ι) := ((hQ_bi j).const_mul (Real.exp (r * (t : ℝ)))).ite_le_const t
    have hstep1 (j : ι) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦
          (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω') t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u ω' ↦ if u ≤ t then Real.exp (r * (t : ℝ)) * Q j u ω' else 0) t := by
      refine ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j)
        (hbi_cst j) (hbi_rhs j).isStronglyPredictable fun U ↦ ?_).ae_eq_eval t
      have hpos_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure U).prod P), 0 < p.1 :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.1)
      filter_upwards [hpos_ae] with ⟨u, ω'⟩ hu0
      change (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω' =
        if u ≤ t then Real.exp (r * (t : ℝ)) * Q j u ω' else 0
      by_cases hut : u ≤ t <;> simp [Set.mem_Ioc, hu0, hut]
    have hstep2 (j : ι) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u ω' ↦ if u ≤ t then Real.exp (r * (t : ℝ)) * Q j u ω' else 0) t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u ω' ↦ Real.exp (r * (t : ℝ)) * Q j u ω') t := by
      filter_upwards [((hB.coord_isFilteredPreBrownianReal j).itoIntegral_indicator_Iic_indist
        (hc j) ((hQ_bi j).const_mul (Real.exp (r * (t : ℝ)))) t).ae_eq_eval t] with ω hω
      simpa only [min_self] using hω
    have hstep3 (j : ι) :=
      ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_const_mul_indist (hc j)
        (hQ_bi j) (Real.exp (r * (t : ℝ)))).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hstep1, ae_all_iff.mpr hstep2,
      ae_all_iff.mpr hstep3] with ω h1 h2 h3
    simp only [I_cst, indepMultiIto_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ((h1 j).trans (h2 j)).trans (h3 j)
  have hsf_split :
      indepMultiIto hB (fun j u ω' ↦
        (if u ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u t, w s ∂nnvolume else 0) * Q j u ω') t =ᵐ[P]
      fun ω ↦ I_cst ω - I_exp ω := by
    have heq_fn (j : ι) :
        (fun u ω' ↦ (if u ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u t, w s ∂nnvolume else 0) * Q j u ω') =
        (fun u ω' ↦ (if u ∈ Set.Ioc 0 t then Real.exp (r * (t : ℝ)) else 0) * Q j u ω') -
        (fun u ω' ↦ (if u ∈ Set.Ioc 0 t then Real.exp (r * (u : ℝ)) else 0) * Q j u ω') := by
      ext u ω'; simp only [Pi.sub_apply]
      by_cases hu : u ∈ Set.Ioc 0 t
      · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left hu,
          setIntegral_Ioc_exp_mul_nnvolume r hu.2]
        ring
      · simp only [ite_eq_right hu, zero_mul, sub_zero]
    filter_upwards [ae_all_iff.mpr fun j ↦
        ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hc j)
          (hbi_cst j) (brownianIntegrable_ite_Ioc_exp_mul r (hQ_bi j) (t := t))).ae_eq_eval t]
      with ω hsub
    simp only [indepMultiIto_apply, I_cst, I_exp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [heq_fn j]; exact hsub j
  filter_upwards [hsf, hsf_split, hI_cst_ae, hI_exp_ae,
    hB.indepMultiIto_zero_time_ae_eq hc hQ_bi] with ω h1 h2 h3 h4 hI0
  have hsf_lhs : ∫ s in Set.Ioc 0 t,
        w s * (indepMultiIto hB Q s ω - indepMultiIto hB Q 0 ω) ∂nnvolume =
      ∫ s in Set.Ioc 0 t, w s * indepMultiIto hB Q s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hI0, Pi.zero_apply, sub_zero]
  have heq12 := h1.trans h2
  rw [hsf_lhs, h3, h4] at heq12
  rw [indepMultiIto_apply (H := fun j u ω' ↦ if u ≤ T then Z j u ω' else 0)] at heq12
  linarith

private lemma linearBSDE_coord_eq_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} (r p₀ : ℝ) {h : ℝ≥0 → Ω → ℝ} (hh : BrownianIntegrable ℱ P h)
    {Q : ι → ℝ≥0 → Ω → ℝ} (hQ_bi : ∀ j, BrownianIntegrable ℱ P (Q j))
    {Z : ι → ℝ≥0 → Ω → ℝ} (hZ_bi : ∀ j, BrownianIntegrable ℱ P (Z j))
    (hZ_eq : ∀ j t ω, Z j t ω = if t ≤ T then Real.exp (r * (t : ℝ)) * Q j t ω else 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    let hCut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then Real.exp (-r * (s : ℝ)) * h s ω else 0
    let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (r * (min s T : ℝ)) *
      (p₀ - (∫ u in Set.Ioc 0 s, hCut u ω ∂nnvolume) + indepMultiIto hB Q s ω)
    Y t =ᵐ[P] fun ω ↦ p₀ +
      (∫ s in Set.Ioc 0 t, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume) +
      ∑ j : ι, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) t ω := by
  have := hB.isProbabilityMeasure
  intro hCut Y
  let intHCut (s : ℝ≥0) (ω : Ω) : ℝ := ∫ u in Set.Ioc 0 s, hCut u ω ∂nnvolume
  have hhCut : BrownianIntegrable ℱ P hCut := brownianIntegrable_ite_exp_mul (-r) hh
  let w : ℝ≥0 → ℝ := fun s ↦ r * Real.exp (r * (s : ℝ))
  have hh_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ h s ω) (Set.Ioc 0 t) nnvolume := by
    filter_upwards [hh.locallyBrownianIntegrable.ae_integrableOn] with ω hω using hω t
  filter_upwards [linearBSDE_coord_ito_fubini hB hc r hQ_bi hZ_bi hZ_eq ht,
    hB.ae_continuous_indepMultiIto hc hQ_bi,
    ae_continuous_integral_Ioc_of_brownianIntegrable hhCut, hh_ae_int]
    with ω hito_rel hcm hci hhint
  have hP0_rel : Real.exp (r * (t : ℝ)) * p₀ = p₀ + ∫ s in Set.Ioc 0 t, w s * p₀ ∂nnvolume := by
    dsimp only [w]
    rw [integral_mul_const, setIntegral_Ioc_exp_mul_nnvolume r zero_le,
      NNReal.coe_zero, mul_zero, Real.exp_zero]
    ring
  have hint_eq (s : ℝ≥0) (hs : s ≤ t) :
      intHCut s ω = ∫ u in Set.Ioc 0 s, Real.exp (-r * (u : ℝ)) * h u ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      dsimp only [hCut]; rw [ite_eq_left (hu.2.trans (hs.trans ht))]
  have hdet_rel : Real.exp (r * (t : ℝ)) * intHCut t ω =
      (∫ s in Set.Ioc 0 t, w s * intHCut s ω ∂nnvolume) + ∫ s in Set.Ioc 0 t, h s ω ∂nnvolume := by
    have hfub := deterministic_exp_fubini (r := r) (t := t) hhint
    have hint_w_eq :
        ∫ s in Set.Ioc 0 t, w s * intHCut s ω ∂nnvolume =
          ∫ s in Set.Ioc 0 t,
            w s * ∫ u in Set.Ioc 0 s, Real.exp (-r * (u : ℝ)) * h u ω ∂nnvolume ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hint_eq s hs.2]
    rw [hint_eq t le_rfl, hint_w_eq]
    exact hfub
  have hcont_w : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hi1 : IntegrableOn (fun s ↦ w s * p₀) (Set.Ioc 0 t) nnvolume :=
    ((hcont_w.mul continuous_const).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun s ↦ w s * intHCut s ω) (Set.Ioc 0 t) nnvolume :=
    ((hcont_w.mul hci).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi3 : IntegrableOn (fun s ↦ w s * indepMultiIto hB Q s ω) (Set.Ioc 0 t) nnvolume :=
    ((hcont_w.mul hcm).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdrift_comb :
      (∫ s in Set.Ioc 0 t, w s * p₀ ∂nnvolume) - (∫ s in Set.Ioc 0 t, w s * intHCut s ω ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, h s ω ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, w s * indepMultiIto hB Q s ω ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume := by
    have h12 : (∫ s in Set.Ioc 0 t, w s * p₀ ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, w s * intHCut s ω ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, (w s * p₀ - w s * intHCut s ω) ∂nnvolume :=
      (integral_sub hi1 hi2).symm
    have h123 : (∫ s in Set.Ioc 0 t, (w s * p₀ - w s * intHCut s ω) ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, h s ω ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, (w s * p₀ - w s * intHCut s ω - h s ω) ∂nnvolume :=
      (integral_sub (hi1.sub hi2) hhint).symm
    have h1234 : (∫ s in Set.Ioc 0 t, (w s * p₀ - w s * intHCut s ω - h s ω) ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, w s * indepMultiIto hB Q s ω ∂nnvolume) =
        ∫ s in Set.Ioc 0 t,
          (w s * p₀ - w s * intHCut s ω - h s ω + w s * indepMultiIto hB Q s ω) ∂nnvolume :=
      (integral_add ((hi1.sub hi2).sub hhint) hi3).symm
    rw [h12, h123, h1234]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ≤ T := hs.2.trans ht
    dsimp only [Y, intHCut, w]
    rw [ite_eq_left hsT, min_eq_left (NNReal.coe_le_coe.mpr hsT)]
    ring
  dsimp only [Y, intHCut]
  rw [min_eq_left (NNReal.coe_le_coe.mpr ht), mul_add, mul_sub, hP0_rel, hdet_rel, hito_rel]
  linarith

private lemma linearBSDE_coord_eq_gt
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} (r p₀ : ℝ) {h : ℝ≥0 → Ω → ℝ} (hh : BrownianIntegrable ℱ P h)
    {Q : ι → ℝ≥0 → Ω → ℝ} (hQ_bi : ∀ j, BrownianIntegrable ℱ P (Q j))
    (hQ_gt : ∀ j {t : ℝ≥0}, T < t → ∀ ω, Q j t ω = 0)
    {Z : ι → ℝ≥0 → Ω → ℝ} (hZ_bi : ∀ j, BrownianIntegrable ℱ P (Z j))
    (hZ_gt : ∀ j {t : ℝ≥0}, T < t → ∀ ω, Z j t ω = 0)
    (hZ_eq : ∀ j t ω, Z j t ω = if t ≤ T then Real.exp (r * (t : ℝ)) * Q j t ω else 0)
    {t : ℝ≥0} (ht : T < t) :
    let hCut : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then Real.exp (-r * (s : ℝ)) * h s ω else 0
    let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (r * (min s T : ℝ)) *
      (p₀ - (∫ u in Set.Ioc 0 s, hCut u ω ∂nnvolume) + indepMultiIto hB Q s ω)
    Y t =ᵐ[P] fun ω ↦ Y 0 ω +
      (∫ s in Set.Ioc 0 t, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume) +
      ∑ j : ι, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) t ω := by
  have := hB.isProbabilityMeasure
  intro hCut Y
  have hY0_ae : Y 0 =ᵐ[P] fun _ ↦ p₀ := by
    filter_upwards [hB.indepMultiIto_zero_time_ae_eq hc hQ_bi] with ω h0
    have hI0 : (∫ u in Set.Ioc 0 (0 : ℝ≥0), hCut u ω ∂nnvolume) = 0 := by simp
    dsimp only [Y]
    rw [NNReal.coe_zero, min_eq_left T.coe_nonneg, mul_zero, Real.exp_zero, one_mul,
      hI0, h0, Pi.zero_apply, sub_zero, add_zero]
  have hinter : Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 T := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, h1.2.trans ht.le⟩, h1.2⟩⟩
  have hcut_eq (ω : Ω) :
      (∫ u in Set.Ioc 0 t, hCut u ω ∂nnvolume) = ∫ u in Set.Ioc 0 T, hCut u ω ∂nnvolume := by
    have heq_f : (fun s ↦ hCut s ω) = (Set.Iic T).indicator (fun s ↦ hCut s ω) := by
      ext s; dsimp only [hCut]; by_cases hs : s ≤ T
      · rw [indicator_of_mem hs, ite_eq_left hs]
      · rw [indicator_of_notMem hs, ite_eq_right hs]
    conv_lhs => rw [heq_f]
    rw [setIntegral_indicator measurableSet_Iic, hinter]
  have hdrift_int_eq (ω : Ω) :
      (∫ s in Set.Ioc 0 t, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume) =
      ∫ s in Set.Ioc 0 T, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume := by
    have heq_f : (fun s ↦ if s ≤ T then r * Y s ω - h s ω else 0) =
        (Set.Iic T).indicator (fun s ↦ r * Y s ω - h s ω) := by
      ext s; by_cases hs : s ≤ T <;> simp [hs]
    have hinterT : Set.Ioc 0 T ∩ Set.Iic T = Set.Ioc 0 T :=
      Set.inter_eq_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 T) ↦ h1.2
    have hL : (∫ s in Set.Ioc 0 t, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume) =
        ∫ s in Set.Ioc 0 T, (r * Y s ω - h s ω) ∂nnvolume := by
      rw [heq_f, setIntegral_indicator measurableSet_Iic, hinter]
    have hR : (∫ s in Set.Ioc 0 T, (if s ≤ T then r * Y s ω - h s ω else 0) ∂nnvolume) =
        ∫ s in Set.Ioc 0 T, (r * Y s ω - h s ω) ∂nnvolume := by
      rw [heq_f, setIntegral_indicator measurableSet_Iic, hinterT]
    exact hL.trans hR.symm
  have hq_stop : indepMultiIto hB Q t =ᵐ[P] indepMultiIto hB Q T := by
    have hcut_q (j : ι) : (fun u ω' ↦ if u ≤ T then Q j u ω' else 0) = Q j := by
      ext u ω'; by_cases hu : u ≤ T
      · rw [ite_eq_left hu]
      · rw [ite_eq_right hu, hQ_gt j (lt_of_not_ge hu) ω']
    filter_upwards [ae_all_iff.mpr fun j ↦
        ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_indicator_Iic_indist
          (hc j) (hQ_bi j) T).ae_eq_eval t] with ω hω
    simp only [indepMultiIto_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hω j; rw [hcut_q j, min_eq_right ht.le] at hj; exact hj
  have hz_stop :
      (fun ω ↦ ∑ j : ι, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) t ω) =ᵐ[P]
      fun ω ↦ ∑ j : ι, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) T ω := by
    have hcut_z (j : ι) : (fun s ω' ↦ if s ≤ T then Z j s ω' else 0) = Z j := by
      ext s ω'; by_cases hs : s ≤ T
      · rw [ite_eq_left hs]
      · rw [ite_eq_right hs, hZ_gt j (lt_of_not_ge hs) ω']
    filter_upwards [ae_all_iff.mpr fun j ↦
        ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_indicator_Iic_indist
          (hc j) (hZ_bi j) T).ae_eq_eval t] with ω hω
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hω j; rw [min_eq_right ht.le] at hj; simpa only [hcut_z j] using hj
  filter_upwards [hY0_ae, linearBSDE_coord_eq_le hB hc r p₀ hh hQ_bi hZ_bi hZ_eq le_rfl,
    hq_stop, hz_stop] with ω h0 heqT hqs hzs
  have hYT_eq : Y t ω = Y T ω := by
    dsimp only [Y]; rw [min_eq_right (NNReal.coe_le_coe.mpr ht.le), min_self, hcut_eq ω, hqs]
  have heqT' : Y T ω = _ := heqT
  rw [hYT_eq, heqT', h0, ← hdrift_int_eq ω, ← hzs]

/-- **Linear Backward SDE global strong $L^2$ existence**:
for any $r \in \mathbb{R}$, terminal condition $\xi \in L^2(\mathcal{F}_T)$, and driver
$h \in M^2(0, T)$, there exists a pair $(Y, Z)$ such that $Y$ is an `IsVectorMultiItoProcess`
with $-dY_t = (-r Y_t + h_t)\,dt - Z_t\,dB_t$ on $[0, T]$, $Y_T = \xi$ $\mathbb{P}$-a.s.,
and $Z$ is coordinatewise `BrownianIntegrable` vanishing for $t > T$. -/
theorem exists_linearBSDE_solution
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    (r : ℝ) {ξ : Ω → EuclideanSpace ℝ n}
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {h : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hh_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (h t ω).ofLp i)) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        Y (Y 0)
        (fun t ω ↦ if t ≤ T then r • Y t ω - h t ω else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      (Y T =ᵐ[P] ξ) := by
  have := hB.isProbabilityMeasure
  let hCut (i : n) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then Real.exp (-r * (s : ℝ)) * (h s ω).ofLp i else 0
  have hhCut_bi (i : n) : BrownianIntegrable ℱ P (hCut i) :=
    brownianIntegrable_ite_exp_mul (-r) (hh_bi i)
  let intHCut (i : n) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 t, hCut i s ω ∂nnvolume
  let ξTilde (ω : Ω) : EuclideanSpace ℝ n :=
    Real.exp (-r * (T : ℝ)) • ξ ω + WithLp.toLp 2 fun i : n ↦ intHCut i T ω
  have hξTilde_sm : StronglyMeasurable[ℱ T] ξTilde :=
    (hξ_sm.const_smul (Real.exp (-r * (T : ℝ)))).add
      ((stronglyMeasurable_euclidean_iff (f := fun ω ↦
        WithLp.toLp 2 fun i : n ↦ intHCut i T ω)).mpr fun i ↦
        (isStronglyPredictable_integral_Ioc (hhCut_bi i).isStronglyPredictable).stronglyAdapted T)
  have hξTilde_lp : MemLp ξTilde 2 P :=
    (hξ_lp.const_smul (Real.exp (-r * (T : ℝ)))).add ((memLp_two_euclidean_iff (f := fun ω ↦
      WithLp.toLp 2 fun i : n ↦ intHCut i T ω)).mpr fun i ↦
        memLp_integral_Ioc_of_brownianIntegrable (hhCut_bi i) T)
  let P₀ : EuclideanSpace ℝ n := ∫ ω, ξTilde ω ∂P
  let QTi : n → ι → ℝ≥0 → Ω → ℝ := fun i ↦
    hB.multiMartingaleReprIntegrand T (fun ω ↦ (ξTilde ω).ofLp i)
  have hQTi_bi (i : n) (j : ι) :=
    hB.brownianIntegrable_multiMartingaleReprIntegrand T (fun ω ↦ (ξTilde ω).ofLp i) j
  have hQTi_gt (i : n) (j : ι) {t : ℝ≥0} (ht : T < t) (ω : Ω) : QTi i j t ω = 0 :=
    hB.multiMartingaleReprIntegrand_eq_zero_of_gt T (fun ω ↦ (ξTilde ω).ofLp i) j ht ω
  have hQTi_repr (i : n) : (fun ω ↦ (ξTilde ω).ofLp i) =ᵐ[P]
      fun ω ↦ P₀.ofLp i + indepMultiIto hB (QTi i) T ω := by
    have hproj : ∫ ω', (ξTilde ω').ofLp i ∂P = P₀.ofLp i :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm
        (hξTilde_lp.integrable one_le_two)
    simpa only [hproj] using hB.multiMartingaleReprIntegrand_ae_eq hc hmeas hnat
      ((stronglyMeasurable_euclidean_iff.mp hξTilde_sm) i)
      ((memLp_two_euclidean_iff.mp hξTilde_lp) i)
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι) := fun t ω ↦
    WithLp.toLp 2 fun p : n × ι ↦
      if t ≤ T then Real.exp (r * (t : ℝ)) * QTi p.1 p.2 t ω else 0
  have hZ_bi (i : n) (j : ι) : BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)) := by
    simpa only [WithLp.ofLp_toLp] using brownianIntegrable_ite_exp_mul r (hQTi_bi i j)
  have hZ_gt (t : ℝ≥0) (ω : Ω) (ht : T < t) : Z t ω = 0 := by
    ext ⟨i, j⟩; simp only [Z, PiLp.zero_apply]
    exact ite_eq_right (not_le_of_gt ht)
  let Y (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
    Real.exp (r * (min t T : ℝ)) •
      (P₀ + WithLp.toLp 2 fun i : n ↦ -(intHCut i t ω) + indepMultiIto hB (QTi i) t ω)
  have hY_coord (i : n) (t : ℝ≥0) (ω : Ω) : (Y t ω).ofLp i =
      Real.exp (r * (min t T : ℝ)) *
        (P₀.ofLp i - intHCut i t ω + indepMultiIto hB (QTi i) t ω) := by
    change Real.exp (r * (min t T : ℝ)) * (P₀.ofLp i + (-intHCut i t ω + _)) = _
    ring
  have hY_cont (i : n) : ∀ᵐ ω ∂P, Continuous (fun t ↦ (Y t ω).ofLp i) := by
    filter_upwards [ae_continuous_integral_Ioc_of_brownianIntegrable (hhCut_bi i),
      hB.ae_continuous_indepMultiIto hc (hQTi_bi i)] with ω hci hcm
    simp_rw [hY_coord i]
    exact (Real.continuous_exp.comp (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mul
      ((continuous_const.sub hci).add hcm)
  have hY_lp (i : n) (t : ℝ≥0) : MemLp (fun ω ↦ (Y t ω).ofLp i) 2 P := by
    have heq : (fun ω ↦ (Y t ω).ofLp i) = fun ω ↦ Real.exp (r * (min t T : ℝ)) *
        (P₀.ofLp i - intHCut i t ω + indepMultiIto hB (QTi i) t ω) := funext fun ω ↦ hY_coord i t ω
    rw [heq]
    exact (((memLp_const _).sub (memLp_integral_Ioc_of_brownianIntegrable (hhCut_bi i) t)).add
      (hB.memLp_indepMultiIto hc (hQTi_bi i) t)).const_mul _
  have hY_T : Y T =ᵐ[P] ξ := by
    filter_upwards [ae_all_iff.mpr hQTi_repr] with ω hrepr
    ext i; rw [hY_coord, min_self]
    have hi := hrepr i
    dsimp only [ξTilde] at hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    calc Real.exp (r * (T : ℝ)) * (P₀.ofLp i - intHCut i T ω + indepMultiIto hB (QTi i) T ω)
        = Real.exp (r * (T : ℝ)) * ((P₀.ofLp i + indepMultiIto hB (QTi i) T ω) -
            intHCut i T ω) := by ring
      _ = Real.exp (r * (T : ℝ)) * (Real.exp (-r * (T : ℝ)) * (ξ ω).ofLp i) := by
            rw [← hi]; ring
      _ = (Real.exp (r * (T : ℝ)) * Real.exp (-r * (T : ℝ))) * (ξ ω).ofLp i := by ring
      _ = (ξ ω).ofLp i := by
            rw [← Real.exp_add, show r * (T : ℝ) + -r * (T : ℝ) = 0 by ring, Real.exp_zero,
              one_mul]
  refine ⟨Y, Z, fun i ↦ ?_, hZ_bi, hZ_gt, hY_T⟩
  have hcoord :=
    linearBSDE_coord_brownianIntegrable hB hc (T := T) r (P₀.ofLp i) (hhCut_bi i) (hQTi_bi i)
  have hY_eq_fun : (fun t ω ↦ (Y t ω).ofLp i) = fun (t : ℝ≥0) ω ↦ Real.exp (r * (min t T : ℝ)) *
      (P₀.ofLp i - intHCut i t ω + indepMultiIto hB (QTi i) t ω) := by
    ext t ω; exact hY_coord i t ω
  have hY_pred : IsStronglyPredictable ℱ (fun t ω ↦ (Y t ω).ofLp i) := by
    rw [hY_eq_fun]; exact hcoord.1
  have hY_bi : BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i) := by
    rw [hY_eq_fun]; exact hcoord.2
  have hdrift_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ (if t ≤ T then r • Y t ω - h t ω else 0).ofLp i) := by
    have heq : (fun t ω ↦ (if t ≤ T then r • Y t ω - h t ω else 0).ofLp i) =
        (fun t ω ↦ if t ≤ T then r * (Y t ω).ofLp i else 0) -
          (fun t ω ↦ if t ≤ T then (h t ω).ofLp i else 0) := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact ((hY_bi.const_mul r).ite_le_const T).sub ((hh_bi i).ite_le_const T)
  have hdiff_bi (j : ι) : BrownianIntegrable ℱ P
      (fun t ω ↦ (if t ≤ T then WithLp.toLp 2 (fun i' ↦ (Z t ω).ofLp (i', j)) else 0).ofLp i) := by
    simpa only [apply_ite (fun v : EuclideanSpace ℝ n ↦ v.ofLp i), WithLp.ofLp_toLp,
      PiLp.zero_apply] using (hZ_bi i j).ite_le_const T
  rw [isMultiItoProcess_iff]
  refine ⟨hY_pred.stronglyAdapted 0, hY_lp i 0, hY_pred, hY_cont i, hY_lp i,
    hdrift_bi, hdiff_bi, fun t ↦ ?_⟩
  have hY0_ae : (fun ω ↦ (Y 0 ω).ofLp i) =ᵐ[P] fun _ ↦ P₀.ofLp i := by
    filter_upwards [hB.indepMultiIto_zero_time_ae_eq hc (hQTi_bi i)] with ω h0
    have hI0 : intHCut i 0 ω = 0 := by simp [intHCut]
    rw [hY_coord, NNReal.coe_zero, min_eq_left T.coe_nonneg, mul_zero, Real.exp_zero,
      one_mul, hI0, h0, Pi.zero_apply, sub_zero, add_zero]
  have hZ_eq_i (j : ι) (s : ℝ≥0) (ω : Ω) :
      (Z s ω).ofLp (i, j) = if s ≤ T then Real.exp (r * (s : ℝ)) * QTi i j s ω else 0 := rfl
  have hZ_gt_i (j : ι) {s : ℝ≥0} (hs : T < s) (ω : Ω) : (Z s ω).ofLp (i, j) = 0 := by
    rw [hZ_gt s ω hs]; rfl
  have hY_coord_raw (s : ℝ≥0) (ω : Ω) :
      Real.exp (r * (min s T : ℝ)) *
        (P₀.ofLp i - (∫ u in Set.Ioc 0 s,
            (if u ≤ T then Real.exp (-r * (u : ℝ)) * (h u ω).ofLp i else 0) ∂nnvolume) +
          indepMultiIto hB (hB.multiMartingaleReprIntegrand T fun ω' ↦ (ξTilde ω').ofLp i) s ω) =
        (Y s ω).ofLp i :=
    (hY_coord i s ω).symm
  have hdrift_pt (s : ℝ≥0) (ω : Ω) :
      (if s ≤ T then r • Y s ω - h s ω else 0).ofLp i =
        if s ≤ T then r * (Y s ω).ofLp i - (h s ω).ofLp i else 0 := by
    by_cases hs : s ≤ T <;> simp [hs]
  have hdiff_pt (j : ι) :
      (fun s ω' ↦ (if s ≤ T then WithLp.toLp 2 (fun i' ↦ (Z s ω').ofLp (i', j)) else 0).ofLp i) =
        fun s ω' ↦ if s ≤ T then (Z s ω').ofLp (i, j) else 0 := by
    ext s ω'; by_cases hs : s ≤ T <;> simp [hs]
  simp_rw [hdrift_pt, hdiff_pt]
  rcases le_or_gt t T with ht | ht
  · have hle := linearBSDE_coord_eq_le hB hc r (P₀.ofLp i) (hh_bi i) (hQTi_bi i)
      (hZ_bi i) hZ_eq_i ht
    filter_upwards [hY0_ae, hle] with ω h0 heq
    simp_rw [hY_coord_raw] at heq
    rw [heq, ← h0]
  · have hgt := linearBSDE_coord_eq_gt hB hc r (P₀.ofLp i) (hh_bi i) (hQTi_bi i) (hQTi_gt i)
      (hZ_bi i) hZ_gt_i hZ_eq_i ht
    filter_upwards [hgt] with ω heq
    simp_rw [hY_coord_raw] at heq
    exact heq

/-- **Conditional expectation representation for linear BSDEs with `r = 0`**:
if $(Y, Z)$ solves $-dY_t = h_t\,dt - Z_t\,dB_t$ on $[0, T]$ with $Y_T = \xi$ $\mathbb{P}$-a.s.,
then for every $t \le T$, $Y_t = \mathbb{E}\bigl[\xi + \int_t^T h_s\,ds \mid \mathcal{F}_t\bigr]$
$\mathbb{P}$-almost surely. -/
theorem linearBSDE_zero_condExp_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {ξ : Ω → EuclideanSpace ℝ n} {h : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Y₀ : Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hY : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y Y₀ (fun t ω ↦ if t ≤ T then -h t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0))
    (hYT : Y T =ᵐ[P] ξ) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] P[fun ω ↦ ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume | ℱ t] := by
  have := hB.isProbabilityMeasure
  let h0 : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun s ω ↦ if s ≤ T then h s ω else 0
  have hh0_bi (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ (h0 s ω).ofLp i) := by
    have hdrift := (hY.coord i).brownianIntegrable_drift
    have heq : (fun s ω ↦ (h0 s ω).ofLp i) =
        fun s ω ↦ -(if s ≤ T then -h s ω else 0).ofLp i := by
      ext s ω; dsimp only [h0]; by_cases hs : s ≤ T <;> simp [hs]
    rw [heq]
    simpa only [neg_one_mul] using hdrift.const_mul (-1)
  have hh0_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ h0 s ω) (Set.Ioc 0 T) nnvolume := by
    have hcoord_ae (i : n) :
        ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (h0 s ω).ofLp i) (Set.Ioc 0 T) nnvolume := by
      filter_upwards [(hh0_bi i).locallyBrownianIntegrable.ae_integrableOn] with ω hω
      exact hω T
    filter_upwards [ae_all_iff.mpr hcoord_ae] with ω hω
    have hsm : AEStronglyMeasurable (fun s ↦ h0 s ω) (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hm_eval : AEMeasurable (fun s (i : n) ↦ (h0 s ω).ofLp i)
          (nnvolume.restrict (Set.Ioc 0 T)) :=
        AEMeasurable.of_eval fun i ↦ (hω i).aestronglyMeasurable.aemeasurable
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using
        (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ).comp_aestronglyMeasurable
          hm_eval.aestronglyMeasurable
    have hdom : IntegrableOn (fun s ↦ ∑ i : n, |(h0 s ω).ofLp i|) (Set.Ioc 0 T) nnvolume :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hω i).norm
    refine Integrable.mono hdom hsm (.of_forall fun s ↦ ?_)
    have hle : ‖h0 s ω‖ ≤ ∑ i : n, |(h0 s ω).ofLp i| := by
      have hsq : ‖h0 s ω‖ ^ 2 ≤ (∑ i : n, |(h0 s ω).ofLp i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : n, ‖(h0 s ω).ofLp i‖ ^ 2
            = ∑ i : n, |(h0 s ω).ofLp i| ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
          _ ≤ (∑ i : n, |(h0 s ω).ofLp i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      simpa only [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hint_tT_eq (ω : Ω) :
      ∫ s in Set.Ioc t T, h s ω ∂nnvolume = ∫ s in Set.Ioc t T, h0 s ω ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [h0]; rw [ite_eq_left hs.2]
  have hint_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc t T, h s ω ∂nnvolume) 2 P := by
    have heq_vec : (fun ω ↦ ∫ s in Set.Ioc t T, h s ω ∂nnvolume) =ᵐ[P]
        fun ω ↦ WithLp.toLp 2 fun i : n ↦ ∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume := by
      filter_upwards [hh0_int_ae] with ω hω
      rw [hint_tT_eq ω]
      ext i
      change (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
          (∫ s in Set.Ioc t T, h0 s ω ∂nnvolume) =
        ∫ s in Set.Ioc t T, (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ) (h0 s ω) ∂nnvolume
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm
        (hω.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))).symm
    have hcoord_lp (i : n) :
        MemLp (fun ω ↦ ∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume) 2 P := by
      have heq : (fun ω ↦ ∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume) =ᵐ[P]
          fun ω ↦ (∫ s in Set.Ioc 0 T, (h0 s ω).ofLp i ∂nnvolume) -
            ∫ s in Set.Ioc 0 t, (h0 s ω).ofLp i ∂nnvolume := by
        filter_upwards [(hh0_bi i).locallyBrownianIntegrable.ae_integrableOn] with ω hω
        have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t T) :=
          Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
        have hsplit := setIntegral_union hdisj measurableSet_Ioc
          (hω t) ((hω T).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le ht] at hsplit
        linarith
      exact ((memLp_integral_Ioc_of_brownianIntegrable (hh0_bi i) T).sub
        (memLp_integral_Ioc_of_brownianIntegrable (hh0_bi i) t)).ae_eq heq.symm
    exact (memLp_two_euclidean_iff.mpr hcoord_lp).ae_eq heq_vec.symm
  have hξ_int : Integrable ξ P := ((hY.memLp T).ae_eq hYT).integrable one_le_two
  have hf_int : Integrable (fun ω ↦ ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume) P :=
    hξ_int.add (hint_lp.integrable one_le_two)
  have hcoord_ce (i : n) :
      (fun ω ↦ (Y t ω).ofLp i) =ᵐ[P]
        fun ω ↦ (P[fun ω' ↦ ξ ω' + ∫ s in Set.Ioc t T, h s ω' ∂nnvolume | ℱ t] ω).ofLp i := by
    have hproj_ce := (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).comp_condExp_comm hf_int
      (m := ℱ t)
    have hdiff_coord : (fun ω ↦ (Y t ω).ofLp i) =ᵐ[P]
        P[fun ω ↦ (ξ ω).ofLp i + (∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume) | ℱ t] := by
      let b_ij (j : ι) := fun s ω' ↦ (if s ≤ T then WithLp.toLp 2
        (fun i' ↦ (Z s ω').ofLp (i', j)) else 0).ofLp i
      have hb_bi (j : ι) : BrownianIntegrable ℱ P (b_ij j) := (hY.coord i).brownianIntegrable_diff j
      have hmart_ce (j : ι) :
          P[fun ω ↦ (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω | ℱ t] =ᵐ[P] 0 := by
        have hM := (hB.coord_isFilteredPreBrownianReal j).martingale_itoIntegral (hc j) (hb_bi j)
        have h1 := condExp_sub (hM.integrable T) (hM.integrable t) (ℱ t)
        have h2 := hM.condExp_ae_eq ht
        have h3 := condExp_of_stronglyMeasurable (ℱ.le t) (hM.stronglyAdapted t) (hM.integrable t)
        refine h1.trans ?_
        filter_upwards [h2] with ω hb
        rw [Pi.sub_apply, hb, h3, Pi.zero_apply, sub_self]
      have hYt_ce : P[fun ω ↦ (Y t ω).ofLp i | ℱ t] =ᵐ[P] fun ω ↦ (Y t ω).ofLp i :=
        EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (ℱ.le t)
          ((hY.coord i).isStronglyPredictable_X.stronglyAdapted t)
          (((hY.coord i).memLp_X t).integrable one_le_two)
      have hsum_int : Integrable (fun ω ↦ ∑ j : ι,
          ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
            (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω)) P :=
        integrable_finsetSum Finset.univ fun j _ ↦
          (((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hb_bi j) T).sub
            ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral
              (hc j) (hb_bi j) t)).integrable one_le_two
      have hsum_ce : P[fun ω ↦ ∑ j : ι,
            ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω) | ℱ t] =ᵐ[P] 0 := by
        have heq_f : (fun ω ↦ ∑ j : ι,
              ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
                (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω)) =
            ∑ j : ι, ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t) := by
          ext ω; simp [Finset.sum_apply, Pi.sub_apply]
        have hcongr_sum : P[fun ω ↦ ∑ j : ι,
              ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
                (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω) | ℱ t] =ᵐ[P]
            ∑ j : ι, P[fun ω ↦
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω | ℱ t] := by
          rw [heq_f]
          exact condExp_finsetSum (fun j _ ↦
            (((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hb_bi j) T).sub
              ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j) (hb_bi j)
                t)).integrable one_le_two) (ℱ t)
        filter_upwards [hcongr_sum, ae_all_iff.mpr hmart_ce] with ω hcs hmj
        rw [hcs, Finset.sum_apply, Finset.sum_eq_zero fun j _ ↦ hmj j]; rfl
      have hlin : (fun ω ↦ (ξ ω).ofLp i + ∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume) =ᵐ[P]
          fun ω ↦ (Y t ω).ofLp i + ∑ j : ι,
            ((hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) T ω -
              (hB.coord_isFilteredPreBrownianReal j).itoIntegral (b_ij j) t ω) := by
        filter_upwards [hYT, (hY.coord i).ae_eq T, (hY.coord i).ae_eq t,
          (hh0_bi i).locallyBrownianIntegrable.ae_integrableOn] with ω hT_eq hYT_eq hYt_eq hh_int
        have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t T) :=
          Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
        have hsplit := setIntegral_union hdisj measurableSet_Ioc
          (hh_int t) ((hh_int T).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le ht] at hsplit
        have hneg_eq (S : ℝ≥0) :
            (∫ s in Set.Ioc 0 S, (if s ≤ T then -h s ω else 0).ofLp i ∂nnvolume) =
              -∫ s in Set.Ioc 0 S, (h0 s ω).ofLp i ∂nnvolume := by
          rw [← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          dsimp only [h0]; by_cases hs : s ≤ T <;> simp [hs]
        rw [hneg_eq T] at hYT_eq
        rw [hneg_eq t] at hYt_eq
        have hξ_i : (ξ ω).ofLp i = (Y T ω).ofLp i :=
          congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hT_eq.symm
        rw [hξ_i, hYT_eq, hYt_eq]
        simp only [Finset.sum_sub_distrib, b_ij]
        linarith
      have hce_eq := condExp_congr_ae (m := ℱ t) hlin
      have hce_add := condExp_add (((hY.coord i).memLp_X t).integrable one_le_two) hsum_int (ℱ t)
      filter_upwards [hce_eq, hce_add, hYt_ce, hsum_ce] with ω h1 h2 h3 h4
      rw [Pi.add_apply] at h2
      exact (h1.trans (h2.trans (by rw [h3, h4, Pi.zero_apply, add_zero]))).symm
    have hf_coord : (fun ω ↦ (ξ ω).ofLp i + ∫ s in Set.Ioc t T, (h0 s ω).ofLp i ∂nnvolume) =ᵐ[P]
        fun ω ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
          (ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume) := by
      filter_upwards [hh0_int_ae] with ω hω
      rw [hint_tT_eq ω]
      change (ξ ω).ofLp i + _ = (ξ ω).ofLp i +
        (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ) (∫ s in Set.Ioc t T, h0 s ω ∂nnvolume)
      rw [← ((EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm
        (hω.mono_set (Set.Ioc_subset_Ioc_left zero_le)))]
      rfl
    filter_upwards [hdiff_coord, condExp_congr_ae hf_coord, hproj_ce] with ω h1 h2 h3
    change _ = (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
      (P[fun ω' ↦ ξ ω' + ∫ s in Set.Ioc t T, h s ω' ∂nnvolume | ℱ t] ω)
    rw [h1, h2]
    exact h3.symm
  filter_upwards [ae_all_iff.mpr hcoord_ce] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

end LinearBSDE

/-! ### 2. Base Affine-Monotone Coupled FBSDE (`α = 0`) -/

section AffineMonotoneFBSDE

variable {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Base affine-monotone coupled FBSDE (`α = 0`)**: strong $L^2$ global existence for
$$\mathrm{d}X_t = (s Y_t + \varphi_t)\,\mathrm{d}t + (s Z_t + \psi_t)\,\mathrm{d}B_t, \qquad
  -\mathrm{d}Y_t = (-s X_t + \gamma_t)\,\mathrm{d}t - Z_t\,\mathrm{d}B_t,$$
with $X_0 = a$, $Y_T = -s X_T + \xi$, and $s \in \{1, -1\}$, solved by the Peng--Wu transformation
$P_t = Y_t + s X_t$ via `exists_linearBSDE_solution` and `Picard.exists_isLinearItoSDESolution`. -/
theorem exists_affineMonotoneFBSDESolution
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    {a : Ω → EuclideanSpace ℝ n} (ha_sm : StronglyMeasurable[ℱ 0] a) (ha_lp : MemLp a 2 P)
    {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hφ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hγ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hψ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    {ξ : Ω → EuclideanSpace ℝ n}
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P) :
    ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
        (fun t ω ↦ if t ≤ T then s • Y t ω + φ t ω else 0)
        (fun j t ω ↦ if t ≤ T then
          s • WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) +
            WithLp.toLp 2 (fun i ↦ (ψ t ω).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then s • X t ω - γ t ω else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ -(s • X T ω) + ξ ω) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z t ω = 0) := by
  have := hB.isProbabilityMeasure
  classical
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let hP_drv : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun t ω ↦ γ t ω - s • φ t ω
  have hhP_bi (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (hP_drv t ω).ofLp i) :=
    (hγ_bi i).sub ((hφ_bi i).const_mul s)
  obtain ⟨PProc, QProc, hP_ito, hQ_bi, hQ_gt, hPT⟩ :=
    exists_linearBSDE_solution hB hc hmeas T hnat 1 hξ_sm hξ_lp hhP_bi
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι) := fun t ω ↦
    (1 / 2 : ℝ) • (QProc t ω - s • if t ≤ T then ψ t ω else 0)
  have hZ_bi (i : n) (j : ι) : BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)) := by
    have heq : (fun t ω ↦ (Z t ω).ofLp (i, j)) =
        fun t ω ↦ (1 / 2 : ℝ) * ((QProc t ω).ofLp (i, j) -
          s * (if t ≤ T then (ψ t ω).ofLp (i, j) else 0)) := by
      ext t ω
      simp only [Z, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact ((hQ_bi i j).sub (((hψ_bi i j).ite_le_const T).const_mul s)).const_mul (1 / 2 : ℝ)
  have hZ_gt (t : ℝ≥0) (ω : Ω) (ht : T < t) : Z t ω = 0 := by
    simp only [Z, hQ_gt t ω ht, ite_eq_right (not_le_of_gt ht), smul_zero, sub_self]
  let A_mat : ℝ≥0 → Matrix n n ℝ := fun t ↦ if t ≤ T then -1 else 0
  have hA_meas : Measurable A_mat :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hA_bdd (S : ℝ≥0) (i j : n) : BddAbove ((fun t ↦ |A_mat t i j|) '' Set.Icc 0 S) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only [A_mat]
    split_ifs <;> simp [Matrix.one_apply]
    split_ifs <;> norm_num
  let b_X : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun t ω ↦
    if t ≤ T then s • PProc t ω + φ t ω else 0
  have hb_X (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (b_X t ω).ofLp i) := by
    have heq : (fun t ω ↦ (b_X t ω).ofLp i) =
        fun t ω ↦ (if t ≤ T then s * (PProc t ω).ofLp i else 0) +
          (if t ≤ T then (φ t ω).ofLp i else 0) := by
      ext t ω; dsimp only [b_X]; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((hP_ito.brownianIntegrable_coord hc i).const_mul s).ite_le_const T).add
      ((hφ_bi i).ite_le_const T)
  let C_mat : ι → ℝ≥0 → Matrix n n ℝ := fun _ _ ↦ 0
  have hC_meas (j : ι) : Measurable (C_mat j) := measurable_const
  have hC_bdd (S : ℝ≥0) (j : ι) (i k : n) :
      BddAbove ((fun t ↦ |C_mat j t i k|) '' Set.Icc 0 S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [C_mat]⟩
  let σ_X : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n := fun j t ω ↦
    if t ≤ T then s • WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) +
      WithLp.toLp 2 (fun i ↦ (ψ t ω).ofLp (i, j)) else 0
  have hσ_X (j : ι) (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (σ_X j t ω).ofLp i) := by
    have heq : (fun t ω ↦ (σ_X j t ω).ofLp i) =
        fun t ω ↦ (if t ≤ T then s * (Z t ω).ofLp (i, j) else 0) +
          (if t ≤ T then (ψ t ω).ofLp (i, j) else 0) := by
      ext t ω; dsimp only [σ_X]; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((hZ_bi i j).const_mul s).ite_le_const T).add ((hψ_bi i j).ite_le_const T)
  obtain ⟨X, hX_lin, _⟩ := exists_isLinearItoSDESolution
    (fun j ↦ hB.coord_isFilteredPreBrownianReal j) hc hA_meas hA_bdd hb_X hC_meas hC_bdd hσ_X
    ha_sm ha_lp
  have hC_eq :
      (fun j s ω ↦ WithLp.toLp 2 (C_mat j s *ᵥ (X s ω).ofLp) + σ_X j s ω) = σ_X := by
    ext j t ω i
    dsimp only [C_mat]
    rw [Matrix.zero_mulVec]
    change (WithLp.toLp 2 (0 : n → ℝ) + σ_X j t ω).ofLp i = (σ_X j t ω).ofLp i
    rw [PiLp.add_apply, WithLp.ofLp_toLp, Pi.zero_apply, zero_add]
  have hX_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      X a (fun t ω ↦ WithLp.toLp 2 (A_mat t *ᵥ (X t ω).ofLp) + b_X t ω) σ_X := by
    have htmp := hX_lin.isVectorMultiItoProcess
    rwa [hC_eq] at htmp
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun t ω ↦ PProc t ω - s • X t ω
  have hX_drift_eq :
      (fun t ω ↦ WithLp.toLp 2 (A_mat t *ᵥ (X t ω).ofLp) + b_X t ω) =
        fun t ω ↦ if t ≤ T then s • Y t ω + φ t ω else 0 := by
    ext t ω i
    dsimp only [A_mat, b_X, Y]
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte, PiLp.add_apply, Matrix.neg_mulVec,
        Matrix.one_mulVec, Pi.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      calc -(X t ω).ofLp i + (s * (PProc t ω).ofLp i + (φ t ω).ofLp i)
          = s * ((PProc t ω).ofLp i - s * (X t ω).ofLp i) + (φ t ω).ofLp i +
              (s * s - 1) * (X t ω).ofLp i := by ring
        _ = _ := by rw [hs2]; ring
    · simp [ht, Matrix.zero_mulVec]
  have hX_fin : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      X a (fun t ω ↦ if t ≤ T then s • Y t ω + φ t ω else 0) σ_X := by
    rwa [hX_drift_eq] at hX_ito
  have hY_raw := hP_ito.sub hc (hX_fin.smul hc s)
  have hY_drift_eq :
      ((fun t ω ↦ if t ≤ T then (1 : ℝ) • PProc t ω - hP_drv t ω else 0) -
        s • fun t ω ↦ if t ≤ T then s • Y t ω + φ t ω else 0) =
      fun t ω ↦ if t ≤ T then s • X t ω - γ t ω else 0 := by
    ext t ω i
    simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      one_smul, hP_drv, Y]
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc (PProc t ω).ofLp i - ((γ t ω).ofLp i - s * (φ t ω).ofLp i) -
            s * (s * ((PProc t ω).ofLp i - s * (X t ω).ofLp i) + (φ t ω).ofLp i)
          = s * (s * s) * (X t ω).ofLp i - (γ t ω).ofLp i +
              (1 - s * s) * (PProc t ω).ofLp i := by ring
        _ = s * (X t ω).ofLp i - (γ t ω).ofLp i := by rw [hs2]; ring
    · simp [ht]
  have hY_diff_eq :
      ((fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (QProc t ω).ofLp (i, j)) else 0) -
        fun j ↦ s • σ_X j) =
      fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0 := by
    ext j t ω i
    simp only [Pi.sub_apply, Pi.smul_apply, σ_X]
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        WithLp.ofLp_toLp, smul_eq_mul, Z]
      calc (QProc t ω).ofLp (i, j) -
            s * (s * ((1 / 2 : ℝ) * ((QProc t ω).ofLp (i, j) - s * (ψ t ω).ofLp (i, j))) +
              (ψ t ω).ofLp (i, j))
          = (1 - s * s / 2) * (QProc t ω).ofLp (i, j) +
              (s * s * s / 2 - s) * (ψ t ω).ofLp (i, j) := by ring
        _ = (1 / 2 : ℝ) * ((QProc t ω).ofLp (i, j) - s * (ψ t ω).ofLp (i, j)) := by
            rw [show s * s * s = (s * s) * s by ring, hs2]; ring
    · simp [ht]
  have hY_congr := hY_raw.congr_init
    (hY_raw.isStronglyPredictable.stronglyAdapted 0) (hY_raw.memLp 0) (by
      filter_upwards [hX_fin.zero_ae_eq hc] with ω hX0
      change PProc 0 ω - s • X 0 ω = PProc 0 ω - s • a ω
      rw [hX0])
  have hY_fin : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then s • X t ω - γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) := by
    rw [hY_drift_eq, hY_diff_eq] at hY_congr
    exact hY_congr
  have hY_T : Y T =ᵐ[P] fun ω ↦ -(s • X T ω) + ξ ω := by
    filter_upwards [hPT] with ω hPω
    dsimp only [Y]; rw [hPω, sub_eq_add_neg, add_comm]
  exact ⟨X, Y, Z, hX_fin, hY_fin, hY_T, hZ_bi, hZ_gt⟩

end AffineMonotoneFBSDE

end ProbabilityTheory

end
