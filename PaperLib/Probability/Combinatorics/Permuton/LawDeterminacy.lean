module

public import PaperLib.Probability.Permuton.BrownianSeparable
public import PaperLib.Probability.Permuton.OrderFunction
public import PaperLib.Probability.Permuton.PatternDensity
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import all PaperLib.Probability.Permuton.BrownianSeparable
import PaperLib.Probability.Permuton.Determinacy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Permuton Law Determinacy, Graph-Bijection Measurability, and Catalan Signed-Tree Laws

This module establishes three foundational results for `ProbabilityTheory.Permuton` under standard
Lean axioms:

1. **Borel measurability of graph-measure and graph-bijection permutons**:
   via dyadic conditional expectations and `L²(unitUniformMeasure)` completeness, the graph-measure
   locus is Borel measurable (`measurableSet_exists_graphMeasure`); via the Lusin--Suslin theorem
   (`Measurable.measurableEmbedding`), a permuton is induced by an a.e. measure-preserving
   bijection iff both `μ` and `μ.swap` are graph measures
   (`exists_isAEMeasurePreservingBijection_iff_graph_and_swap`), yielding Borel measurability of
   the graph-bijection locus (`measurableSet_exists_isAEMeasurePreservingBijection`).
2. **Stone--Weierstrass random-permuton law determinacy**:
   pattern-density multiplicative closure (`Permuton.patternDensity_mul_eq_sum`) and
   Stone--Weierstrass on `C(Permuton, ℝ)` imply that a random-permuton law is determined by its
   annealed sampled permutation laws (`Permuton.ext_law_of_forall_annealedSampledPermLaw_eq`).
3. **Canonical Catalan signed-tree permutation law**:
   recursive signed binary-tree laws `signedCatalanPermLaw` and their uniform Catalan averages
   `catalanSignedTreePermLaw`, with probability, size-support, base-case, and complement lemmas.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Borel Measurability of the Graph-Measure and Graph-Bijection Loci -/

private def dyadicCell (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)

private lemma measurableSet_dyadicCell (n : ℕ) (k : Fin (2 ^ n)) :
    MeasurableSet (dyadicCell n k) := measurableSet_Ico

private lemma dyadicCell_subset_Ico (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicCell n k ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) h2.le) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  rw [div_le_one h2]; exact_mod_cast Nat.succ_le_of_lt k.isLt

private lemma pairwise_disjoint_dyadicCell (n : ℕ) :
    Pairwise fun k₁ k₂ : Fin (2 ^ n) ↦ Disjoint (dyadicCell n k₁) (dyadicCell n k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro _ hx₁ hx₂
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := div_le_div_of_nonneg_right
      (show ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) by exact_mod_cast Nat.succ_le_of_lt hlt) h2.le
    linarith [hx₁.2, hx₂.1]
  · have := div_le_div_of_nonneg_right
      (show ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) by exact_mod_cast Nat.succ_le_of_lt hgt) h2.le
    linarith [hx₂.2, hx₁.1]

private lemma iUnion_dyadicCell (n : ℕ) : (⋃ k : Fin (2 ^ n), dyadicCell n k) =
    Set.Ico (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_iUnion, dyadicCell, Set.mem_Ico]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨fun ⟨k, h1, h2'⟩ ↦ dyadicCell_subset_Ico n k ⟨h1, h2'⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  have hmul0 : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx0 h2.le
  have hfl : Nat.floor (x * (2 : ℝ) ^ n) < 2 ^ n := by
    rw [Nat.floor_lt hmul0]; exact_mod_cast (by nlinarith : x * (2 : ℝ) ^ n < (2 : ℝ) ^ n)
  exact ⟨⟨Nat.floor (x * (2 : ℝ) ^ n), hfl⟩, (div_le_iff₀ h2).mpr (Nat.floor_le hmul0),
    (lt_div_iff₀ h2).mpr (Nat.lt_floor_add_one _)⟩

private lemma unitUniformMeasure_real_dyadicCell (n : ℕ) (k : Fin (2 ^ n)) :
    unitUniformMeasure.real (dyadicCell n k) = ((2 : ℝ) ^ n)⁻¹ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [measureReal_def, unitUniformMeasure_def,
    Measure.restrict_apply (measurableSet_dyadicCell n k),
    Set.inter_eq_left.mpr ((dyadicCell_subset_Ico n k).trans Set.Ico_subset_Icc_self), dyadicCell,
    Real.volume_Ico, show (((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹
      by field_simp [h2.ne']; ring, ENNReal.toReal_ofReal (by positivity)]

private lemma ae_mem_Ico_unitUniformMeasure : ∀ᵐ x ∂unitUniformMeasure, x ∈ Set.Ico (0 : ℝ) 1 :=
  ae_mem_Ioo_unitUniformMeasure.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩

private def dyadicStepFun (n : ℕ) (a : Fin (2 ^ n) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (2 ^ n), (dyadicCell n k).indicator (fun _ ↦ a k) x

private lemma measurable_dyadicStepFun (n : ℕ) (a : Fin (2 ^ n) → ℝ) :
    Measurable (dyadicStepFun n a) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (measurableSet_dyadicCell n k)

private lemma dyadicStepFun_eq_of_mem {n : ℕ} {a : Fin (2 ^ n) → ℝ} {k : Fin (2 ^ n)} {x : ℝ}
    (hx : x ∈ dyadicCell n k) : dyadicStepFun n a x = a k := by
  rw [dyadicStepFun, Finset.sum_eq_single k (fun j _ hjk ↦ by
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp (pairwise_disjoint_dyadicCell n hjk.symm)
        hx)]) (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hx]

private lemma memLp_dyadicStepFun (n : ℕ) (a : Fin (2 ^ n) → ℝ) :
    MemLp (dyadicStepFun n a) 2 unitUniformMeasure := by
  refine MemLp.of_bound (measurable_dyadicStepFun n a).aestronglyMeasurable
    (∑ k : Fin (2 ^ n), |a k|) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hk : x ∈ dyadicCell n k <;> simp [hk]

private def dyadicCoeff (n : ℕ) (k : Fin (2 ^ n)) (μ : Permuton) : ℝ :=
  (2 : ℝ) ^ n * ∫ p in dyadicCell n k ×ˢ Set.univ, p.2 ∂μ.toMeasure

private def dyadicStep (n : ℕ) (μ : Permuton) : ℝ → ℝ := dyadicStepFun n (fun k ↦ dyadicCoeff n k μ)

private def dyadicEnergy (n : ℕ) (μ : Permuton) : ℝ :=
  ∫ p, (p.2 - dyadicStep n μ p.1) ^ 2 ∂μ.toMeasure

private lemma memLp_snd_permuton (μ : Permuton) : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 μ.toMeasure :=
  MemLp.of_bound measurable_snd.aestronglyMeasurable 1 (μ.ae_mem_Icc.mono fun _ hp ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hp.2.1]; exact hp.2.2)

private lemma memLp_fst_comp_permuton (μ : Permuton) {g : ℝ → ℝ}
    (hg : MemLp g 2 unitUniformMeasure) : MemLp (fun p : ℝ × ℝ ↦ g p.1) 2 μ.toMeasure :=
  hg.comp_measurePreserving μ.isPermuton.isCoupling.measurePreserving_fst

private lemma memLp_dyadicStep_fst (n : ℕ) (μ : Permuton) :
    MemLp (fun p : ℝ × ℝ ↦ dyadicStep n μ p.1) 2 μ.toMeasure :=
  memLp_fst_comp_permuton μ (memLp_dyadicStepFun n _)

private lemma measurable_dyadicCoeff (n : ℕ) (k : Fin (2 ^ n)) : Measurable (dyadicCoeff n k) := by
  let g : ℝ × ℝ → ℝ := (dyadicCell n k ×ˢ Set.univ).indicator (fun p ↦ max 0 (min p.2 1))
  have hg_meas : Measurable g :=
    (measurable_const.max (measurable_snd.min measurable_const)).indicator
      ((measurableSet_dyadicCell n k).prod MeasurableSet.univ)
  have hg_Icc : ∀ p : ℝ × ℝ, 0 ≤ g p ∧ g p ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ dyadicCell n k ×ˢ Set.univ <;> simp [g, hp]
  have heq : dyadicCoeff n k = fun μ : Permuton ↦
      (2 : ℝ) ^ n * (∫⁻ p, ENNReal.ofReal (g p) ∂μ.toMeasure).toReal := by
    ext μ
    have hint : Integrable g μ.toMeasure := Integrable.of_bound hg_meas.aestronglyMeasurable 1 <|
      .of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_Icc p).1]; exact (hg_Icc p).2
    have hae : (fun p : ℝ × ℝ ↦ (dyadicCell n k ×ˢ Set.univ).indicator (fun q ↦ q.2) p)
        =ᵐ[μ.toMeasure] g := μ.ae_mem_Icc.mono fun p hp ↦ by
      by_cases hmem : p ∈ dyadicCell n k ×ˢ Set.univ
      · simp [g, Set.indicator_of_mem hmem, min_eq_left hp.2.2, max_eq_right hp.2.1]
      · simp [g, Set.indicator_of_notMem hmem]
    rw [dyadicCoeff, ← integral_indicator ((measurableSet_dyadicCell n k).prod MeasurableSet.univ),
      integral_congr_ae hae, ← ENNReal.toReal_ofReal (integral_nonneg fun p ↦ (hg_Icc p).1),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun p ↦ (hg_Icc p).1)]
  rw [heq]
  exact measurable_const.mul (ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral hg_meas.ennreal_ofReal).comp Permuton.measurable_toMeasure))

private lemma dyadicEnergy_eq_sub_sum (n : ℕ) (μ : Permuton) :
    dyadicEnergy n μ = (∫ y : ℝ, y ^ 2 ∂unitUniformMeasure) -
      ∑ k : Fin (2 ^ n), ((2 : ℝ) ^ n)⁻¹ * (dyadicCoeff n k μ) ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hint_y2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) μ.toMeasure :=
    (memLp_snd_permuton μ).integrable_sq
  have hint_s2 : Integrable (fun p : ℝ × ℝ ↦ (dyadicStep n μ p.1) ^ 2) μ.toMeasure :=
    (memLp_dyadicStep_fst n μ).integrable_sq
  have hint_ys : Integrable (fun p : ℝ × ℝ ↦ p.2 * dyadicStep n μ p.1) μ.toMeasure :=
    (memLp_snd_permuton μ).integrable_mul (memLp_dyadicStep_fst n μ)
  have hint_sub : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 - 2 * (p.2 * dyadicStep n μ p.1))
      μ.toMeasure := hint_y2.sub (hint_ys.const_mul 2)
  have hexp : dyadicEnergy n μ = (∫ p, p.2 ^ 2 ∂μ.toMeasure) -
      2 * (∫ p, p.2 * dyadicStep n μ p.1 ∂μ.toMeasure) +
      (∫ p, (dyadicStep n μ p.1) ^ 2 ∂μ.toMeasure) := by
    rw [dyadicEnergy, show (fun p : ℝ × ℝ ↦ (p.2 - dyadicStep n μ p.1) ^ 2) = fun p ↦
        (p.2 ^ 2 - 2 * (p.2 * dyadicStep n μ p.1)) + (dyadicStep n μ p.1) ^ 2 by ext p; ring,
      integral_add hint_sub hint_s2, integral_sub hint_y2 (hint_ys.const_mul 2), integral_const_mul]
  have hy2 : ∫ p, p.2 ^ 2 ∂μ.toMeasure = ∫ y : ℝ, y ^ 2 ∂unitUniformMeasure := by
    rw [← μ.snd_toMeasure, Measure.snd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable]
  have hcross : ∫ p, p.2 * dyadicStep n μ p.1 ∂μ.toMeasure =
      ∑ k : Fin (2 ^ n), ((2 : ℝ) ^ n)⁻¹ * (dyadicCoeff n k μ) ^ 2 := by
    rw [show (fun p : ℝ × ℝ ↦ p.2 * dyadicStep n μ p.1) = fun p ↦ ∑ k : Fin (2 ^ n),
        (dyadicCell n k ×ˢ Set.univ).indicator (fun q ↦ q.2 * dyadicCoeff n k μ) p by
      ext p; rw [dyadicStep, dyadicStepFun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : p.1 ∈ dyadicCell n k <;> simp [hk],
      integral_finsetSum _ fun k _ ↦ (((memLp_snd_permuton μ).integrable one_le_two).mul_const
        _).indicator ((measurableSet_dyadicCell n k).prod MeasurableSet.univ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator ((measurableSet_dyadicCell n k).prod MeasurableSet.univ),
      integral_mul_const, show ∫ p in dyadicCell n k ×ˢ Set.univ, p.2 ∂μ.toMeasure =
        ((2 : ℝ) ^ n)⁻¹ * dyadicCoeff n k μ by rw [dyadicCoeff]; field_simp [h2.ne']]; ring
  have hsq : ∫ p, (dyadicStep n μ p.1) ^ 2 ∂μ.toMeasure =
      ∑ k : Fin (2 ^ n), ((2 : ℝ) ^ n)⁻¹ * (dyadicCoeff n k μ) ^ 2 := by
    have hf1 : ∫ p, (dyadicStep n μ p.1) ^ 2 ∂μ.toMeasure =
        ∫ x, (dyadicStep n μ x) ^ 2 ∂unitUniformMeasure := by
      rw [← μ.fst_toMeasure, Measure.fst, integral_map (f := fun x : ℝ ↦ (dyadicStep n μ x) ^ 2)
        measurable_fst.aemeasurable
        ((measurable_dyadicStepFun n _).pow_const 2).aestronglyMeasurable]
    rw [hf1, show (fun x : ℝ ↦ (dyadicStep n μ x) ^ 2) = fun x ↦ ∑ k : Fin (2 ^ n),
        (dyadicCell n k).indicator (fun _ ↦ (dyadicCoeff n k μ) ^ 2) x by
      ext x
      by_cases hx : ∃ k : Fin (2 ^ n), x ∈ dyadicCell n k
      · obtain ⟨k, hk⟩ := hx
        rw [dyadicStep, dyadicStepFun_eq_of_mem hk, Finset.sum_eq_single k (fun j _ hjk ↦ by
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp
              (pairwise_disjoint_dyadicCell n hjk.symm) hk)])
          (fun h ↦ absurd (Finset.mem_univ k) h), Set.indicator_of_mem hk]
      · push Not at hx
        have h0 : dyadicStep n μ x = 0 := by
          rw [dyadicStep, dyadicStepFun]; exact Finset.sum_eq_zero fun k _ ↦
            Set.indicator_of_notMem (hx k) _
        rw [h0, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hx k) _).symm,
      integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator (measurableSet_dyadicCell n k)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const _ (measurableSet_dyadicCell n k), smul_eq_mul,
        unitUniformMeasure_real_dyadicCell]
  rw [hexp, hy2, hcross, hsq]; ring

private lemma measurable_dyadicEnergy (n : ℕ) : Measurable (dyadicEnergy n) := by
  rw [show dyadicEnergy n = fun μ ↦ (∫ y : ℝ, y ^ 2 ∂unitUniformMeasure) -
      ∑ k : Fin (2 ^ n), ((2 : ℝ) ^ n)⁻¹ * (dyadicCoeff n k μ) ^ 2 from
    funext (dyadicEnergy_eq_sub_sum n)]
  exact measurable_const.sub (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_dyadicCoeff n k).pow_const 2))

private lemma dyadicEnergy_nonneg (n : ℕ) (μ : Permuton) : 0 ≤ dyadicEnergy n μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma l2_norm_sq_eq_integral_sq {f : ℝ → ℝ} (hf : MemLp f 2 unitUniformMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂unitUniformMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])

private lemma exists_graphMeasure_of_tendsto_dyadicEnergy {μ : Permuton}
    (htend : Tendsto (fun n ↦ dyadicEnergy n μ) atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, Measurable f ∧ μ.toMeasure = graphMeasure f := by
  have hmem : ∀ n : ℕ, MemLp (dyadicStep n μ) 2 unitUniformMeasure := fun n ↦
    memLp_dyadicStepFun n _
  let u : ℕ → Lp ℝ 2 unitUniformMeasure := fun n ↦ (hmem n).toLp (dyadicStep n μ)
  have hint_e : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ ↦ (p.2 - dyadicStep k μ p.1) ^ 2)
      μ.toMeasure := fun k ↦ ((memLp_snd_permuton μ).sub (memLp_dyadicStep_fst k μ)).integrable_sq
  have hdist_sq : ∀ n m : ℕ,
      (dist (u n) (u m)) ^ 2 ≤ 2 * dyadicEnergy n μ + 2 * dyadicEnergy m μ := fun n m ↦ by
    have hsub := (hmem n).sub (hmem m)
    rw [dist_eq_norm, (MemLp.toLp_sub (hmem n) (hmem m)).symm, l2_norm_sq_eq_integral_sq hsub]
    change ∫ x, (dyadicStep n μ x - dyadicStep m μ x) ^ 2 ∂unitUniformMeasure ≤ _
    rw [show ∫ x, (dyadicStep n μ x - dyadicStep m μ x) ^ 2 ∂unitUniformMeasure =
        ∫ p, (dyadicStep n μ p.1 - dyadicStep m μ p.1) ^ 2 ∂μ.toMeasure by
      rw [← μ.fst_toMeasure, Measure.fst,
        integral_map (f := fun x : ℝ ↦ (dyadicStep n μ x - dyadicStep m μ x) ^ 2)
          measurable_fst.aemeasurable (((measurable_dyadicStepFun n _).sub
            (measurable_dyadicStepFun m _)).pow_const 2).aestronglyMeasurable]]
    have hint_diff : Integrable (fun p : ℝ × ℝ ↦
        (dyadicStep n μ p.1 - dyadicStep m μ p.1) ^ 2) μ.toMeasure :=
      ((memLp_dyadicStep_fst n μ).sub (memLp_dyadicStep_fst m μ)).integrable_sq
    have hint_rhs : Integrable (fun p : ℝ × ℝ ↦
        2 * (p.2 - dyadicStep n μ p.1) ^ 2 + 2 * (p.2 - dyadicStep m μ p.1) ^ 2) μ.toMeasure :=
      ((hint_e n).const_mul 2).add ((hint_e m).const_mul 2)
    have hle := integral_mono hint_diff hint_rhs fun p ↦ by
      nlinarith [sq_nonneg (2 * p.2 - dyadicStep n μ p.1 - dyadicStep m μ p.1)]
    rwa [integral_add ((hint_e n).const_mul 2) ((hint_e m).const_mul 2),
      integral_const_mul, integral_const_mul] at hle
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn' := hN n hn; have hm' := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicEnergy_nonneg n μ)] at hn'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicEnergy_nonneg m μ)] at hm'
    have hsq : (dist (u n) (u m)) ^ 2 < ε ^ 2 := by linarith [hdist_sq n m]
    nlinarith [dist_nonneg (x := u n) (y := u m)]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_asm := Lp.aestronglyMeasurable u_lim
  let f : ℝ → ℝ := hu_asm.mk u_lim
  have hf_meas : Measurable f := hu_asm.stronglyMeasurable_mk.measurable
  have hf_ae : (u_lim : ℝ → ℝ) =ᵐ[unitUniformMeasure] f := hu_asm.ae_eq_mk
  have hf_memLp : MemLp f 2 unitUniformMeasure := (Lp.memLp u_lim).ae_eq hf_ae
  have hres_int : Integrable (fun p : ℝ × ℝ ↦ (p.2 - f p.1) ^ 2) μ.toMeasure :=
    ((memLp_snd_permuton μ).sub (memLp_fst_comp_permuton μ hf_memLp)).integrable_sq
  have hzero : ∫ p, (p.2 - f p.1) ^ 2 ∂μ.toMeasure = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    have hbound : ∀ n : ℕ, ∫ p, (p.2 - f p.1) ^ 2 ∂μ.toMeasure ≤
        2 * dyadicEnergy n μ + 2 * ‖u n - u_lim‖ ^ 2 := fun n ↦ by
      have hsub := (hmem n).sub hf_memLp
      have hnorm : ‖u n - u_lim‖ ^ 2 = ∫ x, (dyadicStep n μ x - f x) ^ 2 ∂unitUniformMeasure := by
        have hEq : u n - u_lim = hsub.toLp (dyadicStep n μ - f) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (u n) u_lim, (hmem n).coeFn_toLp, hf_ae,
            hsub.coeFn_toLp] with x hx1 hx2 hx3 hx4
          have hx2' : (u n : ℝ → ℝ) x = dyadicStep n μ x := hx2
          rw [hx1, Pi.sub_apply, hx4, Pi.sub_apply, hx2', hx3]
        rw [hEq, l2_norm_sq_eq_integral_sq hsub]; rfl
      have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ (dyadicStep n μ p.1 - f p.1) ^ 2)
          μ.toMeasure :=
        ((memLp_dyadicStep_fst n μ).sub (memLp_fst_comp_permuton μ hf_memLp)).integrable_sq
      have hdiff_eq : ∫ p, (dyadicStep n μ p.1 - f p.1) ^ 2 ∂μ.toMeasure = ‖u n - u_lim‖ ^ 2 := by
        rw [hnorm, ← μ.fst_toMeasure, Measure.fst,
          integral_map (f := fun x : ℝ ↦ (dyadicStep n μ x - f x) ^ 2) measurable_fst.aemeasurable
            (((measurable_dyadicStepFun n _).sub hf_meas).pow_const 2).aestronglyMeasurable]
      have hint_rhs : Integrable (fun p : ℝ × ℝ ↦
          2 * (p.2 - dyadicStep n μ p.1) ^ 2 + 2 * (dyadicStep n μ p.1 - f p.1) ^ 2)
          μ.toMeasure := ((hint_e n).const_mul 2).add (hdiff_int.const_mul 2)
      have hle := integral_mono hres_int hint_rhs fun p ↦ by
        nlinarith [sq_nonneg (p.2 - 2 * dyadicStep n μ p.1 + f p.1)]
      rwa [integral_add ((hint_e n).const_mul 2) (hdiff_int.const_mul 2),
        integral_const_mul, integral_const_mul, ← dyadicEnergy, hdiff_eq] at hle
    have htend0 : Tendsto (fun n ↦ 2 * dyadicEnergy n μ + 2 * ‖u n - u_lim‖ ^ 2) atTop (𝓝 0) := by
      simpa using (htend.const_mul 2).add
        (((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).pow 2).const_mul 2)
    exact ge_of_tendsto htend0 (.of_forall hbound)
  have hae_eq : ∀ᵐ p ∂μ.toMeasure, p.2 = f p.1 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hres_int).mp hzero).mono fun _ hp ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  refine ⟨f, hf_meas, ?_⟩
  have hm_gr : Measurable (fun x : ℝ ↦ (x, f x)) := measurable_id.prodMk hf_meas
  have hcomp : ((fun x ↦ (x, f x)) ∘ Prod.fst) =ᵐ[μ.toMeasure] _root_.id :=
    hae_eq.mono fun _ hp ↦ Prod.ext rfl hp.symm
  rw [graphMeasure_def, ← μ.fst_toMeasure, Measure.fst, Measure.map_map hm_gr measurable_fst,
    Measure.map_congr hcomp, Measure.map_id]

private lemma tendsto_dyadicEnergy_of_graphMeasure {μ : Permuton} {f : ℝ → ℝ}
    (hf : Measurable f) (hμ : μ.toMeasure = graphMeasure f) :
    Tendsto (fun n ↦ dyadicEnergy n μ) atTop (𝓝 0) := by
  have hm_gr : Measurable (fun x : ℝ ↦ (x, f x)) := measurable_id.prodMk hf
  have hf_memLp : MemLp f 2 unitUniformMeasure := by
    have h1 : ∀ᵐ p ∂(graphMeasure f), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      hμ ▸ μ.ae_mem_Icc.mono fun _ hp ↦ hp.2
    rw [graphMeasure_def] at h1
    have hIcc := (ae_map_iff hm_gr.aemeasurable (measurableSet_Icc.preimage measurable_snd)).mp h1
    exact MemLp.of_bound hf.aestronglyMeasurable 1 (hIcc.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hf_int : Integrable f unitUniformMeasure := hf_memLp.integrable one_le_two
  have hcoeff_eq : ∀ (n : ℕ) (k : Fin (2 ^ n)),
      dyadicCoeff n k μ = (2 : ℝ) ^ n * ∫ x in dyadicCell n k, f x ∂unitUniformMeasure :=
        fun n k ↦ by
    rw [dyadicCoeff, hμ, graphMeasure_def,
      ← integral_indicator ((measurableSet_dyadicCell n k).prod MeasurableSet.univ),
      integral_map hm_gr.aemeasurable (measurable_snd.indicator
        ((measurableSet_dyadicCell n k).prod MeasurableSet.univ)).aestronglyMeasurable,
      ← integral_indicator (measurableSet_dyadicCell n k)]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ dyadicCell n k <;> simp [hx]
  have hbest : ∀ (n : ℕ) (a : Fin (2 ^ n) → ℝ),
      dyadicEnergy n μ ≤ ∫ x, (f x - dyadicStepFun n a x) ^ 2 ∂unitUniformMeasure := fun n a ↦ by
    have henergy : dyadicEnergy n μ = ∫ x, (f x - dyadicStep n μ x) ^ 2 ∂unitUniformMeasure := by
      rw [dyadicEnergy, hμ, graphMeasure_def,
        integral_map (f := fun p : ℝ × ℝ ↦ (p.2 - dyadicStep n μ p.1) ^ 2) hm_gr.aemeasurable
          ((measurable_snd.sub ((measurable_dyadicStepFun n _).comp measurable_fst)).pow_const
            2).aestronglyMeasurable]
    have hsplit_int : ∀ (g : ℝ → ℝ), Integrable g unitUniformMeasure →
        ∫ x, g x ∂unitUniformMeasure =
          ∑ k : Fin (2 ^ n), ∫ x in dyadicCell n k, g x ∂unitUniformMeasure := fun g hg ↦ by
      have h1 : ∫ x, g x ∂unitUniformMeasure =
          ∫ x in Set.Ico (0 : ℝ) 1, g x ∂unitUniformMeasure := by
        rw [← integral_indicator measurableSet_Ico]
        exact integral_congr_ae (ae_mem_Ico_unitUniformMeasure.mono fun _ hx ↦
          (Set.indicator_of_mem hx _).symm)
      rw [h1, show Set.Ico (0 : ℝ) 1 = ⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ n))),
        dyadicCell n k by rw [← iUnion_dyadicCell n]; simp]
      exact integral_biUnion_finset Finset.univ (fun k _ ↦ measurableSet_dyadicCell n k)
        (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicCell n hne) (fun _ _ ↦ hg.integrableOn)
    have hint_fs : Integrable (fun x ↦ (f x - dyadicStep n μ x) ^ 2) unitUniformMeasure :=
      (hf_memLp.sub (memLp_dyadicStepFun n _)).integrable_sq
    have hint_fa : Integrable (fun x ↦ (f x - dyadicStepFun n a x) ^ 2) unitUniformMeasure :=
      (hf_memLp.sub (memLp_dyadicStepFun n a)).integrable_sq
    rw [henergy, hsplit_int _ hint_fs, hsplit_int _ hint_fa]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hL : ∫ x in dyadicCell n k, (f x - dyadicStep n μ x) ^ 2 ∂unitUniformMeasure =
        ∫ x in dyadicCell n k, (f x - dyadicCoeff n k μ) ^ 2 ∂unitUniformMeasure :=
      setIntegral_congr_fun (measurableSet_dyadicCell n k) fun _ hx ↦ by
        rw [dyadicStep, dyadicStepFun_eq_of_mem hx]
    have hR : ∫ x in dyadicCell n k, (f x - dyadicStepFun n a x) ^ 2 ∂unitUniformMeasure =
        ∫ x in dyadicCell n k, (f x - a k) ^ 2 ∂unitUniformMeasure :=
      setIntegral_congr_fun (measurableSet_dyadicCell n k) fun _ hx ↦ by
        rw [dyadicStepFun_eq_of_mem hx]
    rw [hL, hR]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hint1 : Integrable (fun x ↦ (f x - dyadicCoeff n k μ) ^ 2)
        (unitUniformMeasure.restrict (dyadicCell n k)) :=
      ((hf_memLp.sub (memLp_const _)).integrable_sq).restrict
    have hint2 : Integrable (fun x ↦ 2 * (dyadicCoeff n k μ - a k) * (f x - dyadicCoeff n k μ))
        (unitUniformMeasure.restrict (dyadicCell n k)) :=
      ((hf_int.sub (integrable_const _)).const_mul _).restrict
    have hint12 : Integrable (fun x ↦ (f x - dyadicCoeff n k μ) ^ 2 +
        2 * (dyadicCoeff n k μ - a k) * (f x - dyadicCoeff n k μ))
        (unitUniformMeasure.restrict (dyadicCell n k)) := hint1.add hint2
    have hcross0 : ∫ x in dyadicCell n k, (f x - dyadicCoeff n k μ) ∂unitUniformMeasure = 0 := by
      rw [integral_sub hf_int.restrict (integrable_const _), setIntegral_const, smul_eq_mul,
        unitUniformMeasure_real_dyadicCell, hcoeff_eq n k]; field_simp [h2.ne']; ring
    have hsplit : ∫ x in dyadicCell n k, (f x - a k) ^ 2 ∂unitUniformMeasure =
        (∫ x in dyadicCell n k, (f x - dyadicCoeff n k μ) ^ 2 ∂unitUniformMeasure) +
          (∫ x in dyadicCell n k, (dyadicCoeff n k μ - a k) ^ 2 ∂unitUniformMeasure) := by
      rw [show (fun x ↦ (f x - a k) ^ 2) = fun x ↦ ((f x - dyadicCoeff n k μ) ^ 2 +
          2 * (dyadicCoeff n k μ - a k) * (f x - dyadicCoeff n k μ)) +
          (dyadicCoeff n k μ - a k) ^ 2 by ext x; ring,
        integral_add hint12 (integrable_const _), integral_add hint1 hint2,
        integral_const_mul, hcross0, mul_zero, add_zero]
    linarith [integral_nonneg (μ := unitUniformMeasure.restrict (dyadicCell n k))
      (f := fun _ ↦ (dyadicCoeff n k μ - a k) ^ 2) fun _ ↦ sq_nonneg _]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε_sqrt : 0 < Real.sqrt (ε / 4) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp
    ((BoundedContinuousFunction.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (μ := unitUniformMeasure)
      (p := 2) (by norm_num)) (hf_memLp.toLp f)) (Real.sqrt (ε / 4)) hε_sqrt
  have hg_memLp : MemLp (g : ℝ → ℝ) 2 unitUniformMeasure :=
    MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (.of_forall fun x ↦ g.norm_coe_le_norm x)
  have hfg_sq : ∫ x, (f x - g x) ^ 2 ∂unitUniformMeasure < ε / 4 := by
    have hsub := hf_memLp.sub hg_memLp
    have hEq : hf_memLp.toLp f - BoundedContinuousFunction.toLp 2 unitUniformMeasure ℝ g =
        hsub.toLp (f - (g : ℝ → ℝ)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (hf_memLp.toLp f)
          (BoundedContinuousFunction.toLp 2 unitUniformMeasure ℝ g),
        hf_memLp.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 unitUniformMeasure ℝ g,
        hsub.coeFn_toLp] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.sub_apply, hx4, Pi.sub_apply, hx2, hx3]
    have hlt : ‖hsub.toLp (f - (g : ℝ → ℝ))‖ < Real.sqrt (ε / 4) := by
      rw [← hEq, ← dist_eq_norm]; exact hg_dist
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (hsub.toLp (f - (g : ℝ → ℝ)))]) hlt
    rwa [l2_norm_sq_eq_integral_sq hsub, Real.sq_sqrt (by linarith)] at hsq
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn)
    (Real.sqrt (ε / 4)) hε_sqrt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicEnergy_nonneg n μ)]
  let a : Fin (2 ^ n) → ℝ := fun k ↦ g ((k : ℝ) / (2 : ℝ) ^ n)
  have hgsa : ∀ᵐ x ∂unitUniformMeasure, (g x - dyadicStepFun n a x) ^ 2 ≤ ε / 4 := by
    filter_upwards [ae_mem_Ico_unitUniformMeasure] with x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (iUnion_dyadicCell n ▸ hx)
    rw [dyadicStepFun_eq_of_mem hk]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdist : dist x ((k : ℝ) / (2 : ℝ) ^ n) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk.1)]
      have hdiv : ((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
        field_simp [h2.ne']; ring
      have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ N := by
        rw [← inv_pow]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      linarith [hk.2]
    have hglt : |g x - g ((k : ℝ) / (2 : ℝ) ^ n)| < Real.sqrt (ε / 4) := by
      simpa [Real.dist_eq] using hδ x (Set.Ico_subset_Icc_self (dyadicCell_subset_Ico n k hk))
        ((k : ℝ) / (2 : ℝ) ^ n)
        ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_one h2).mpr (by exact_mod_cast k.isLt.le)⟩
        hdist
    have hsq := sq_lt_sq' (by linarith [abs_nonneg (g x - g ((k : ℝ) / (2 : ℝ) ^ n))]) hglt
    rw [sq_abs, Real.sq_sqrt (by linarith)] at hsq; exact hsq.le
  have hint_fsa : Integrable (fun x ↦ (f x - dyadicStepFun n a x) ^ 2) unitUniformMeasure :=
    (hf_memLp.sub (memLp_dyadicStepFun n a)).integrable_sq
  have hint_fg : Integrable (fun x ↦ (f x - g x) ^ 2) unitUniformMeasure :=
    (hf_memLp.sub hg_memLp).integrable_sq
  have hint_gsa : Integrable (fun x ↦ (g x - dyadicStepFun n a x) ^ 2) unitUniformMeasure :=
    (hg_memLp.sub (memLp_dyadicStepFun n a)).integrable_sq
  have hint_rhs : Integrable (fun x ↦ 2 * (f x - g x) ^ 2 +
      2 * (g x - dyadicStepFun n a x) ^ 2) unitUniformMeasure :=
    (hint_fg.const_mul 2).add (hint_gsa.const_mul 2)
  have htri := integral_mono hint_fsa hint_rhs fun x ↦ by
    nlinarith [sq_nonneg (f x - 2 * g x + dyadicStepFun n a x)]
  rw [integral_add (hint_fg.const_mul 2) (hint_gsa.const_mul 2),
    integral_const_mul, integral_const_mul] at htri
  have hgsa_int : ∫ x, (g x - dyadicStepFun n a x) ^ 2 ∂unitUniformMeasure ≤ ε / 4 :=
    (integral_mono_ae hint_gsa (integrable_const _) hgsa).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  linarith [hbest n a]

/-- **Borel measurability of the graph-measure locus in `Permuton`**: the set of permutons
whose underlying measure is the graph measure of a Borel measurable map `f : ℝ → ℝ` is Borel
measurable in `Permuton`. -/
theorem measurableSet_exists_graphMeasure :
    MeasurableSet {μ : Permuton | ∃ f : ℝ → ℝ, Measurable f ∧ μ.toMeasure = graphMeasure f} := by
  rw [show {μ : Permuton | ∃ f : ℝ → ℝ, Measurable f ∧ μ.toMeasure = graphMeasure f} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, {μ : Permuton | dyadicEnergy n μ < ((m : ℝ) + 1)⁻¹} by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun ⟨f, hf, hμ⟩ m ↦ ?_, fun h ↦ exists_graphMeasure_of_tendsto_dyadicEnergy ?_⟩
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_dyadicEnergy_of_graphMeasure hf hμ)
        ((m : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨N, fun n hn ↦ by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicEnergy_nonneg n μ)] at this⟩
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyadicEnergy_nonneg n μ)]
        exact lt_trans (hN n hn) (by simpa [one_div] using hm)⟩]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (measurable_dyadicEnergy n) measurableSet_Iio

/-- **Graph-bijection characterization in `Permuton`**: a permuton `μ` is induced by an
almost-everywhere measure-preserving bijection `f : ℝ → ℝ` if and only if both `μ` and its
transpose `μ.swap` are graph measures of Borel measurable functions. -/
theorem exists_isAEMeasurePreservingBijection_iff_graph_and_swap (μ : Permuton) :
    (∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
        μ = Permuton.ofMeasurePreserving f hf.measurePreserving) ↔
      (∃ f : ℝ → ℝ, Measurable f ∧ μ.toMeasure = graphMeasure f) ∧
        (∃ g : ℝ → ℝ, Measurable g ∧ μ.swap.toMeasure = graphMeasure g) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨f, hf.measurable, Permuton.toMeasure_ofMeasurePreserving f hf.measurePreserving⟩, ?_⟩
    obtain ⟨N, hN_meas, hN_null, hinj⟩ := hf.exists_null_injOn
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 \ N
    have : StandardBorelSpace S := (measurableSet_Icc.diff hN_meas).standardBorel
    let fS : S → ℝ := fun x ↦ f x.val
    have hfS_inj : Function.Injective fS :=
        fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)
    have hemb : MeasurableEmbedding fS :=
      (hf.measurable.comp measurable_subtypeVal).measurableEmbedding hfS_inj
    classical
    let g : ℝ → ℝ := fun y ↦ if h : ∃ x : S, fS x = y then h.choose.val else 0
    have hg_left : ∀ x : S, g (f x.val) = x.val := fun x ↦ by
      have hex : ∃ x' : S, fS x' = f x.val := ⟨x, rfl⟩
      simp only [g, hex, ↓reduceDIte]; exact congrArg Subtype.val (hfS_inj hex.choose_spec)
    have hg_meas : Measurable g := fun A hA ↦ by
      rw [show g ⁻¹' A = (fS '' (Subtype.val ⁻¹' A)) ∪
          (if (0 : ℝ) ∈ A then (Set.range fS)ᶜ else ∅) by
        ext y; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
        by_cases hex : ∃ x : S, fS x = y <;> simp only [g, hex, ↓reduceDIte]
        · refine ⟨fun hmem ↦ Or.inl ⟨hex.choose, hmem, hex.choose_spec⟩, ?_⟩
          rintro (⟨x, hxA, hxy⟩ | hR)
          · rwa [hfS_inj (hex.choose_spec.trans hxy.symm)]
          · split_ifs at hR <;> [exact absurd hex hR; exact False.elim hR]
        · refine ⟨fun h0 ↦ Or.inr (by simp [h0, hex]), ?_⟩
          rintro (⟨x, _, hxy⟩ | hR)
          · exact absurd ⟨x, hxy⟩ hex
          · split_ifs at hR with h0 <;> [exact h0; exact False.elim hR]]
      refine (hemb.measurableSet_image.mpr (hA.preimage measurable_subtypeVal)).union ?_
      split_ifs <;> [exact hemb.measurableSet_range.compl; exact MeasurableSet.empty]
    refine ⟨g, hg_meas, ?_⟩
    have hm_f : Measurable (fun x : ℝ ↦ (x, f x)) := measurable_id.prodMk hf.measurable
    have hm_g : Measurable (fun y : ℝ ↦ (y, g y)) := measurable_id.prodMk hg_meas
    rw [Permuton.toMeasure_swap, Permuton.toMeasure_ofMeasurePreserving, graphMeasure_def,
      Measure.map_map measurable_swap hm_f, graphMeasure_def]
    conv_rhs => rw [← hf.measurePreserving.map_eq, Measure.map_map hm_g hf.measurable]
    have hN_ae : ∀ᵐ x ∂unitUniformMeasure, x ∉ N := by rw [ae_iff]; simpa using hN_null
    exact Measure.map_congr (ae_mem_Icc_unitUniformMeasure.and hN_ae |>.mono fun _ hx ↦
      Prod.ext rfl (hg_left ⟨_, hx.1, hx.2⟩).symm)
  · rintro ⟨⟨f, hf, hμ⟩, ⟨g, hg, hswap⟩⟩
    have hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure :=
      ⟨hf, (isPermuton_graphMeasure_iff hf).mp (hμ ▸ μ.isPermuton)⟩
    let N : Set ℝ := {x : ℝ | g (f x) ≠ x}
    have hm_f : Measurable (fun x : ℝ ↦ (x, f x)) := measurable_id.prodMk hf
    have hm_g : Measurable (fun y : ℝ ↦ (y, g y)) := measurable_id.prodMk hg
    have hswap_eq : unitUniformMeasure.map (fun x : ℝ ↦ (f x, x)) = graphMeasure g := by
      rw [← hswap, Permuton.toMeasure_swap, hμ, graphMeasure_def,
        Measure.map_map measurable_swap hm_f]; rfl
    have hae_g : ∀ᵐ q ∂(graphMeasure g), q.2 = g q.1 := by
      rw [graphMeasure_def]
      exact (ae_map_iff hm_g.aemeasurable
        (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))).mpr (.of_forall fun _ ↦ rfl)
    have hae_gf : ∀ᵐ x ∂unitUniformMeasure, x = g (f x) :=
      (ae_map_iff (hf.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))).mp (hswap_eq ▸ hae_g)
    have hN_null : unitUniformMeasure N = 0 := by
      rw [show N = {x : ℝ | ¬ x = g (f x)} from by ext x; simp [N, eq_comm]]; exact ae_iff.mp hae_gf
    exact ⟨f, (isAEMeasurePreservingBijection_def f).mpr ⟨hf, hmp,
        ⟨N, (measurableSet_eq_fun (hg.comp hf) measurable_id).compl, hN_null,
          fun _ hx _ hy hxy ↦ by rw [← not_not.mp hx.2, hxy, not_not.mp hy.2]⟩⟩,
      Permuton.ext (by rw [Permuton.toMeasure_ofMeasurePreserving, hμ])⟩

/-- **Borel measurability of the graph-bijection locus in `Permuton`**: the set of permutons
induced by almost-everywhere measure-preserving bijections is Borel measurable in `Permuton`. -/
theorem measurableSet_exists_isAEMeasurePreservingBijection :
    MeasurableSet {μ : Permuton | ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
      μ = Permuton.ofMeasurePreserving f hf.measurePreserving} := by
  rw [show {μ : Permuton | ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f),
        μ = Permuton.ofMeasurePreserving f hf.measurePreserving} =
      {μ : Permuton | ∃ f : ℝ → ℝ, Measurable f ∧ μ.toMeasure = graphMeasure f} ∩
        Permuton.swap ⁻¹'
          {μ : Permuton | ∃ g : ℝ → ℝ, Measurable g ∧ μ.toMeasure = graphMeasure g} from
    Set.ext exists_isAEMeasurePreservingBijection_iff_graph_and_swap]
  exact measurableSet_exists_graphMeasure.inter
    (measurableSet_exists_graphMeasure.preimage Permuton.measurable_swap)

/-! ### 2. Stone--Weierstrass Random-Permuton Law Determinacy -/

private lemma inducedPatternPerm_comp_emb {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {x : Fin k → ℝ × ℝ} (hx : IsDistinctCoords x) {τ : Equiv.Perm (Fin k)}
    (hτ_mono : StrictMono (fun r ↦ (x (τ r)).1)) (ι : Fin m ↪ Fin k) :
    let σ := inducedPatternPerm hk x
    let S : Finset (Fin σ.size) :=
      Finset.univ.image fun i : Fin m ↦ (τ.symm (ι i)).cast (size_inducedPatternPerm hk x).symm
    inducedPatternPerm hm (x ∘ ι) = σ.subperm S
      (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩) := by
  intro σ S
  have hsz : σ.size = k := size_inducedPatternPerm hk x
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ fun _ _ hab ↦
      ι.injective (τ.symm.injective (Fin.cast_injective hsz.symm hab))]; simp
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hm)
  have hxι : IsDistinctCoords (x ∘ ι) := (isDistinctCoords_def (x ∘ ι)).mpr
    ⟨fun _ _ h ↦ ι.injective (hx.fst h), fun _ _ h ↦ ι.injective (hx.snd h)⟩
  have hσ_iso : IsOrderIsomorphic (fun r : Fin k ↦ σ.perm (r.cast hsz.symm))
      (fun r ↦ (x (τ r)).2) := by
    obtain ⟨τ', hτ'_mono, hiso'⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mp rfl
    have hsm : StrictMono (fun r ↦ τ'.symm (τ r)) := fun _ _ hab ↦ by
      rw [← hτ'_mono.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hτ_mono hab
    have hτ_eq : τ' = τ := Equiv.ext fun r ↦
      (congrArg τ' (congrFun hsm.eq_id r)).symm.trans (τ'.apply_symm_apply (τ r))
    subst hτ_eq; exact hiso'
  let e : Fin m ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨(τ.symm (ι i)).cast hsz.symm, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ hab ↦ ι.injective (τ.symm.injective (Fin.cast_injective hsz.symm
      (congrArg Subtype.val hab))),
     fun ⟨_, hy⟩ ↦ by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
  let ord : Fin m ≃o S := S.orderIsoOfFin hS_card
  let τm : Equiv.Perm (Fin m) := ord.toEquiv.trans e.symm
  have hι_eq : ∀ u : Fin m,
      ι (τm u) = τ ((PatternPerm.enumFinset S (u.cast hS_card.symm)).cast hsz) := fun u ↦ by
    have h1 : (τ.symm (ι (τm u))).cast hsz.symm =
        PatternPerm.enumFinset S (u.cast hS_card.symm) :=
      (congrArg Subtype.val (e.apply_symm_apply (ord u))).trans
        (by rw [PatternPerm.enumFinset_eq_orderEmbOfFin]; rfl)
    simpa using congrArg (fun z : Fin σ.size ↦ τ (z.cast hsz)) h1
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hm hxι (by simp [hS_card])).mpr
    ⟨τm, fun u v huv ↦ ?_, fun u v ↦ ?_⟩
  · change (x (ι (τm u))).1 < (x (ι (τm v))).1; rw [hι_eq u, hι_eq v]
    exact hτ_mono ((PatternPerm.enumFinset S).strictMono (show u.cast hS_card.symm <
      v.cast hS_card.symm from huv))
  · change (σ.subperm S hS_ne).perm (u.cast hS_card.symm) <
        (σ.subperm S hS_ne).perm (v.cast hS_card.symm) ↔
      (x (ι (τm u))).2 < (x (ι (τm v))).2
    rw [hι_eq u, hι_eq v, PatternPerm.isOrderIsomorphic_subperm σ S hS_ne]
    simpa using hσ_iso ((PatternPerm.enumFinset S (u.cast hS_card.symm)).cast hsz)
      ((PatternPerm.enumFinset S (v.cast hS_card.symm)).cast hsz)

namespace Permuton

/-- **Multiplicative closure of permuton pattern densities**: the product of any two pattern
densities `μ.patternDensity π₁ * μ.patternDensity π₂` is a universal `ℝ`-linear combination of
pattern densities of size `π₁.size + π₂.size`. -/
theorem patternDensity_mul_eq_sum (π₁ π₂ : PatternPerm) :
    ∃ c : PatternPerm → ℝ, ∀ μ : Permuton,
      μ.patternDensity π₁ * μ.patternDensity π₂ =
        ∑ σ ∈ PatternPerm.permsOfSize (π₁.size + π₂.size), c σ * μ.patternDensity σ := by
  classical
  let k₁ := π₁.size; let k₂ := π₂.size; let k := k₁ + k₂
  have hk : 0 < k := Nat.add_pos_left π₁.size_pos k₂
  let S₁ : Equiv.Perm (Fin k) → Finset (Fin k) :=
    fun α ↦ Finset.univ.image (fun i : Fin k₁ ↦ α (Fin.castAdd k₂ i))
  let S₂ : Equiv.Perm (Fin k) → Finset (Fin k) :=
    fun α ↦ Finset.univ.image (fun j : Fin k₂ ↦ α (Fin.natAdd k₁ j))
  have hS₁_ne : ∀ α, (S₁ α).Nonempty := fun α ↦
    ⟨α (Fin.castAdd k₂ ⟨0, π₁.size_pos⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS₂_ne : ∀ α, (S₂ α).Nonempty := fun α ↦
    ⟨α (Fin.natAdd k₁ ⟨0, π₂.size_pos⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let good : (σ : PatternPerm) → σ.size = k → Equiv.Perm (Fin k) → Prop := fun σ hσ α ↦
    σ.subperm ((S₁ α).map (Fin.castOrderIso hσ.symm).toEmbedding) ((hS₁_ne α).map) = π₁ ∧
      σ.subperm ((S₂ α).map (Fin.castOrderIso hσ.symm).toEmbedding) ((hS₂_ne α).map) = π₂
  let c : PatternPerm → ℝ := fun σ ↦ if hσ : σ.size = k then
    ((Nat.factorial k : ℝ))⁻¹ * ((Finset.univ.filter (good σ hσ)).card : ℝ) else 0
  refine ⟨c, fun μ ↦ ?_⟩
  let μk := Measure.pi (fun _ : Fin k ↦ μ.toMeasure)
  let splitMap : (Fin k → ℝ × ℝ) → (Fin k₁ → ℝ × ℝ) × (Fin k₂ → ℝ × ℝ) :=
    fun x ↦ (fun i ↦ x (Fin.castAdd k₂ i), fun j ↦ x (Fin.natAdd k₁ j))
  have hsplit_mp : MeasurePreserving splitMap μk
      ((Measure.pi fun _ : Fin k₁ ↦ μ.toMeasure).prod
        (Measure.pi fun _ : Fin k₂ ↦ μ.toMeasure)) := by
    have hcomp := (measurePreserving_sumPiEquivProdPi (fun _ : Fin k₁ ⊕ Fin k₂ ↦ μ.toMeasure)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ.toMeasure) finSumFinEquiv).symm
    convert hcomp using 1; ext x <;> rfl
  let A : Set (Fin k → ℝ × ℝ) :=
    {x | inducedPatternPerm π₁.size_pos (fun i ↦ x (Fin.castAdd k₂ i)) = π₁ ∧
      inducedPatternPerm π₂.size_pos (fun j ↦ x (Fin.natAdd k₁ j)) = π₂}
  have hA₁ : MeasurableSet (inducedPatternPerm π₁.size_pos ⁻¹' {π₁}) :=
    (measurable_inducedPatternPerm π₁.size_pos) .of_discrete
  have hA₂ : MeasurableSet (inducedPatternPerm π₂.size_pos ⁻¹' {π₂}) :=
    (measurable_inducedPatternPerm π₂.size_pos) .of_discrete
  have hA_meas : MeasurableSet A := (hA₁.prod hA₂).preimage hsplit_mp.measurable
  have hprod_eq : μ.patternDensity π₁ * μ.patternDensity π₂ = μk.real A := by
    rw [show A = splitMap ⁻¹' ((inducedPatternPerm π₁.size_pos ⁻¹' {π₁}) ×ˢ
        (inducedPatternPerm π₂.size_pos ⁻¹' {π₂})) from rfl,
      measureReal_def, hsplit_mp.measure_preimage (hA₁.prod hA₂).nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      Permuton.patternDensity_def, Permuton.patternDensity_def,
      Permuton.sampledPermLaw_def, Permuton.sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm π₁.size_pos) .of_discrete,
      map_measureReal_apply (measurable_inducedPatternPerm π₂.size_pos) .of_discrete]
  have hsum_lhs : (Nat.factorial k : ℝ) * (μ.patternDensity π₁ * μ.patternDensity π₂) =
      ∫ x, (∑ ρ : Equiv.Perm (Fin k),
        ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x) ∂μk := by
    rw [integral_finsetSum _ fun ρ _ ↦ (integrable_const (1 : ℝ)).indicator (hA_meas.preimage
      (Measurable.of_eval fun i ↦ measurable_pi_apply (ρ i)))]
    simp_rw [show ∀ ρ : Equiv.Perm (Fin k),
        ∫ x, ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x ∂μk =
          μ.patternDensity π₁ * μ.patternDensity π₂ from fun ρ ↦ by
      have hmp : MeasurePreserving (fun x : Fin k → ℝ × ℝ ↦ x ∘ ρ) μk μk :=
        (measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ.toMeasure) ρ).symm
      rw [integral_indicator_const _ (hA_meas.preimage
        (Measurable.of_eval fun i ↦ measurable_pi_apply (ρ i))), smul_eq_mul, mul_one,
        hprod_eq, measureReal_def, measureReal_def, hmp.measure_preimage hA_meas.nullMeasurableSet]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hae_sum :
      (fun x : Fin k → ℝ × ℝ ↦ ∑ ρ : Equiv.Perm (Fin k),
        ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x)
      =ᵐ[μk] fun x ↦ (Nat.factorial k : ℝ) * c (inducedPatternPerm hk x) := by
    filter_upwards [ae_isDistinctCoords μ k] with x hx
    let σ := inducedPatternPerm hk x
    have hσ : σ.size = k := size_inducedPatternPerm hk x
    obtain ⟨τ, hτ_mono, _⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hσ).mp rfl
    have hcard_eq : (∑ ρ : Equiv.Perm (Fin k),
          ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x) =
        ((Finset.univ.filter (good σ hσ)).card : ℝ) := by
      have hshift := Fintype.sum_equiv (Equiv.mulLeft τ.symm)
        (fun ρ : Equiv.Perm (Fin k) ↦
          ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x)
        (fun α : Equiv.Perm (Fin k) ↦ if good σ hσ α then (1 : ℝ) else 0) fun ρ ↦ ?_
      · rw [hshift, Finset.sum_boole]
      · have h1 := inducedPatternPerm_comp_emb π₁.size_pos hk hx hτ_mono
          ((Fin.castAddEmb k₂).trans ρ.toEmbedding)
        have h2 := inducedPatternPerm_comp_emb π₂.size_pos hk hx hτ_mono
          ((Fin.natAddEmb k₁).trans ρ.toEmbedding)
        have hmap1 : (Finset.univ.image fun i : Fin k₁ ↦
            (τ.symm (ρ (Fin.castAdd k₂ i))).cast hσ.symm) =
            (S₁ (τ.symm * ρ)).map (Fin.castOrderIso hσ.symm).toEmbedding := by
          ext z; simp [S₁, Equiv.Perm.mul_apply, Fin.ext_iff]
        have hmap2 : (Finset.univ.image fun j : Fin k₂ ↦
            (τ.symm (ρ (Fin.natAdd k₁ j))).cast hσ.symm) =
            (S₂ (τ.symm * ρ)).map (Fin.castOrderIso hσ.symm).toEmbedding := by
          ext z; simp [S₂, Equiv.Perm.mul_apply, Fin.ext_iff]
        have hsub_eq : ∀ {B₁ B₂ : Finset (Fin σ.size)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty),
            B₁ = B₂ → σ.subperm B₁ hB₁ = σ.subperm B₂ hB₂ := by rintro _ _ _ _ rfl; rfl
        have hiff : x ∈ (fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A ↔ good σ hσ (τ.symm * ρ) := by
          simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, good]
          have h1' : inducedPatternPerm π₁.size_pos (fun i ↦ (x ∘ ρ) (Fin.castAdd k₂ i)) =
              σ.subperm ((S₁ (τ.symm * ρ)).map (Fin.castOrderIso hσ.symm).toEmbedding)
                ((hS₁_ne (τ.symm * ρ)).map) := h1.trans (hsub_eq _ _ hmap1)
          have h2' : inducedPatternPerm π₂.size_pos (fun j ↦ (x ∘ ρ) (Fin.natAdd k₁ j)) =
              σ.subperm ((S₂ (τ.symm * ρ)).map (Fin.castOrderIso hσ.symm).toEmbedding)
                ((hS₂_ne (τ.symm * ρ)).map) := h2.trans (hsub_eq _ _ hmap2)
          rw [h1', h2']
        change ((fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x =
          if good σ hσ (τ.symm * ρ) then 1 else 0
        by_cases hmem : x ∈ (fun y : Fin k → ℝ × ℝ ↦ y ∘ ρ) ⁻¹' A
        · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hmem) h]
        · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hmem]
    rw [hcard_eq]
    change ((Finset.univ.filter (good σ hσ)).card : ℝ) = (Nat.factorial k : ℝ) * c σ
    dsimp only [c]; split_ifs; field_simp [hfac_ne]
  have hsum_rhs : ∫ x, (Nat.factorial k : ℝ) * c (inducedPatternPerm hk x) ∂μk =
      (Nat.factorial k : ℝ) * ∑ σ ∈ PatternPerm.permsOfSize k, c σ * μ.patternDensity σ := by
    rw [show ∫ x, (Nat.factorial k : ℝ) * c (inducedPatternPerm hk x) ∂μk =
        ∫ σ, (Nat.factorial k : ℝ) * c σ ∂(μ.sampledPermLaw k hk) by
      rw [Permuton.sampledPermLaw_def, integral_map (measurable_inducedPatternPerm hk).aemeasurable
        (Measurable.of_discrete (f := fun σ : PatternPerm ↦
          (Nat.factorial k : ℝ) * c σ)).aestronglyMeasurable],
      μ.integral_sampledPermLaw hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [smul_eq_mul]; ring
  exact mul_left_cancel₀ hfac_ne (by rw [hsum_lhs, integral_congr_ae hae_sum, hsum_rhs])

/-- **Stone--Weierstrass determinacy of random-permuton laws**: two Borel probability laws on
`Permuton` with identical annealed sampled `k`-permutation laws for all `k ≥ 1` are equal. -/
theorem ext_law_of_forall_annealedSampledPermLaw_eq {P₁ P₂ : Measure Permuton}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h : ∀ (k : ℕ) (hk : 0 < k),
      Permuton.annealedSampledPermLaw P₁ _root_.id k hk =
        Permuton.annealedSampledPermLaw P₂ _root_.id k hk) : P₁ = P₂ := by
  have hintC : ∀ (P : Measure Permuton) [IsProbabilityMeasure P] (F : C(Permuton, ℝ)),
      Integrable (fun μ ↦ F μ) P := fun P _ F ↦
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pd : ∀ π : PatternPerm,
      ∫ μ, μ.patternDensity π ∂P₁ = ∫ μ, μ.patternDensity π ∂P₂ := fun π ↦ by
    have h1 := Permuton.annealedSampledPermLaw_real_singleton (P := P₁) measurable_id π.size_pos π
    have h2 := Permuton.annealedSampledPermLaw_real_singleton (P := P₂) measurable_id π.size_pos π
    simp only [↓reduceIte, _root_.id] at h1 h2; rw [← h1, ← h2, h π.size π.size_pos]
  let pdFun : PatternPerm → C(Permuton, ℝ) := fun π ↦
    ⟨fun μ ↦ μ.patternDensity π, Permuton.continuous_patternDensity π⟩
  let S : Submodule ℝ C(Permuton, ℝ) := Submodule.span ℝ (Set.range pdFun)
  have hone : (1 : C(Permuton, ℝ)) ∈ S := by
    rw [show (1 : C(Permuton, ℝ)) = pdFun PatternPerm.perm1 by
      ext μ; have hsum := μ.sum_patternDensity_permsOfSize Nat.one_pos
      have hp1 : PatternPerm.permsOfSize 1 = {PatternPerm.perm1} := by
        ext π; simp only [PatternPerm.mem_permsOfSize, Finset.mem_singleton]
        exact ⟨PatternPerm.eq_perm1_of_size_eq_one, fun h ↦ by simp [h]⟩
      rw [hp1, Finset.sum_singleton] at hsum; exact hsum.symm]
    exact Submodule.subset_span ⟨PatternPerm.perm1, rfl⟩
  have hmul : ∀ {f g : C(Permuton, ℝ)}, f ∈ S → g ∈ S → f * g ∈ S := fun {f g} hf hg ↦ by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨π₁, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨π₂, rfl⟩ := hg; obtain ⟨c, hc⟩ := Permuton.patternDensity_mul_eq_sum π₁ π₂
        rw [show pdFun π₁ * pdFun π₂ = ∑ σ ∈ PatternPerm.permsOfSize (π₁.size + π₂.size),
          c σ • pdFun σ by ext μ; simp [pdFun, hc μ]]
        exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
      | zero => simp
      | add _ _ _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
      | smul a _ _ hx => rw [mul_smul_comm]; exact S.smul_mem a hx
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul a _ _ hx => rw [smul_mul_assoc]; exact S.smul_mem a hx
  let A : Subalgebra ℝ C(Permuton, ℝ) := { S with
    one_mem' := hone, mul_mem' := fun hf hg ↦ hmul hf hg
    algebraMap_mem' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r hone }
  have hsep : A.SeparatesPoints := fun μ₁ μ₂ hne ↦ by
    have hnot : ¬ ∀ (k : ℕ) (hk : 0 < k), μ₁.sampledPermLaw k hk = μ₂.sampledPermLaw k hk :=
      fun hall ↦ hne (Permuton.ext_of_forall_sampledPermLaw_eq hall)
    push Not at hnot; obtain ⟨k, hk, hlaw⟩ := hnot
    have hex : ∃ π ∈ PatternPerm.permsOfSize k, μ₁.patternDensity π ≠ μ₂.patternDensity π := by
      by_contra hall; push Not at hall; apply hlaw
      rw [μ₁.sampledPermLaw_eq_sum_dirac k hk, μ₂.sampledPermLaw_eq_sum_dirac k hk]
      exact Finset.sum_congr rfl fun π hπ ↦ by rw [hall π hπ]
    obtain ⟨π, _, hπ⟩ := hex; exact ⟨pdFun π, ⟨pdFun π, Submodule.subset_span ⟨π, rfl⟩, rfl⟩, hπ⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint_A : ∀ g ∈ A, ∫ μ, g μ ∂P₁ = ∫ μ, g μ ∂P₂ := fun g hg ↦ by
    change g ∈ S at hg
    induction hg using Submodule.span_induction with
    | mem _ hg => obtain ⟨π, rfl⟩ := hg; exact hint_pd π
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (hintC P₁ x) (hintC P₁ y), integral_add (hintC P₂ x) (hintC P₂ y), hx, hy]
    | smul _ _ _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun F₀ ↦ ?_
  let F : C(Permuton, ℝ) := F₀.toContinuousMap
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hmemA : F ∈ A.topologicalClosure := hdense.symm ▸ trivial
  obtain ⟨G, hGA, hFG⟩ := Metric.mem_closure_iff.mp hmemA (ε / 2) (by linarith)
  have hdiff : ∀ (P : Measure Permuton) [IsProbabilityMeasure P],
      |∫ μ, F μ ∂P - ∫ μ, G μ ∂P| ≤ ε / 2 := fun P _ ↦ by
    rw [← integral_sub (hintC P F) (hintC P G)]
    calc |∫ μ, (F μ - G μ) ∂P|
        ≤ ∫ μ, |F μ - G μ| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂P := integral_mono ((hintC P F).sub (hintC P G)).abs (integrable_const _)
          fun μ ↦ by
            have h1 := ContinuousMap.norm_coe_le_norm (F - G) μ
            rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] at h1
            rw [dist_eq_norm] at hFG; exact h1.trans hFG.le
      _ = ε / 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change dist (∫ μ, F μ ∂P₁) (∫ μ, F μ ∂P₂) ≤ ε
  rw [Real.dist_eq, show ∫ μ, F μ ∂P₁ - ∫ μ, F μ ∂P₂ =
    (∫ μ, F μ ∂P₁ - ∫ μ, G μ ∂P₁) - (∫ μ, F μ ∂P₂ - ∫ μ, G μ ∂P₂) by rw [hint_A G hGA]; ring]
  exact (abs_sub _ _).trans (by linarith [hdiff P₁, hdiff P₂])

end Permuton

/-! ### 3. Canonical Catalan Signed-Tree Permutation Law -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- The **signed binary-tree permutation law** `signedCatalanPermLaw p t` associated with a
binary tree `t : BinaryTree Unit` and bias `p : unitInterval`: leaves evaluate to `perm1`, and
each internal node draws a sign from `bernoulliSignMeasure p` (`false` ↦ `directSum`, `true` ↦
`skewSum`). -/
def signedCatalanPermLaw (p : unitInterval) : BinaryTree Unit → Measure PatternPerm
  | .nil => Measure.dirac PatternPerm.perm1
  | .node () l r =>
    (bernoulliSignMeasure p).bind fun b ↦ (signedCatalanPermLaw p l).bind fun σ ↦
      (signedCatalanPermLaw p r).map fun τ ↦ if b then σ.skewSum τ else σ.directSum τ

/-- Base case: `signedCatalanPermLaw p .nil` is the Dirac mass at `PatternPerm.perm1`. -/
@[simp, grind =] theorem signedCatalanPermLaw_nil (p : unitInterval) :
    signedCatalanPermLaw p .nil = Measure.dirac PatternPerm.perm1 := by rfl

/-- Recursive unfolding of `signedCatalanPermLaw` at an internal node. -/
@[simp, grind =] theorem signedCatalanPermLaw_node (p : unitInterval) (l r : BinaryTree Unit) :
    signedCatalanPermLaw p (.node () l r) =
      (bernoulliSignMeasure p).bind fun b ↦ (signedCatalanPermLaw p l).bind fun σ ↦
        (signedCatalanPermLaw p r).map fun τ ↦ if b then σ.skewSum τ else σ.directSum τ := by rfl

/-- For every binary tree `t` and bias `p`, `signedCatalanPermLaw p t` is a probability measure. -/
instance isProbabilityMeasure_signedCatalanPermLaw (p : unitInterval) (t : BinaryTree Unit) :
    IsProbabilityMeasure (signedCatalanPermLaw p t) := by
  induction t with
  | nil => rw [signedCatalanPermLaw_nil]; infer_instance
  | node u l r ihl ihr =>
    cases u; rw [signedCatalanPermLaw_node]
    exact isProbabilityMeasure_bind (Measurable.of_discrete).aemeasurable (.of_forall fun _ ↦
      isProbabilityMeasure_bind (Measurable.of_discrete).aemeasurable (.of_forall fun _ ↦
        (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr ihr))

/-- `signedCatalanPermLaw p t` is supported on permutations of size `t.numNodes + 1`. -/
theorem signedCatalanPermLaw_mem_permsOfSize (p : unitInterval) (t : BinaryTree Unit) :
    signedCatalanPermLaw p t (PatternPerm.permsOfSize (t.numNodes + 1) : Set PatternPerm)ᶜ = 0 := by
  induction t with
  | nil =>
    rw [signedCatalanPermLaw_nil, Measure.dirac_apply' _ .of_discrete]; simp [BinaryTree.numNodes]
  | node u l r ihl ihr =>
    cases u
    rw [signedCatalanPermLaw_node, Measure.bind_apply .of_discrete .of_discrete]
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (.of_forall fun b ↦ ?_)
    dsimp only; rw [Measure.bind_apply .of_discrete .of_discrete]
    have hnum : (BinaryTree.node () l r).numNodes + 1 = (l.numNodes + 1) + (r.numNodes + 1) := by
      simp [BinaryTree.numNodes]; omega
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr ?_
    have hae_l : ∀ᵐ σ ∂(signedCatalanPermLaw p l), σ.size = l.numNodes + 1 := by
      rw [ae_iff, show {σ : PatternPerm | ¬ σ.size = l.numNodes + 1} =
        (PatternPerm.permsOfSize (l.numNodes + 1) : Set PatternPerm)ᶜ by
          ext σ; simp [PatternPerm.mem_permsOfSize]]; exact ihl
    filter_upwards [hae_l] with σ hσ
    rw [Measure.map_apply .of_discrete .of_discrete]
    refine measure_mono_null (fun τ hτ ↦ ?_) ihr
    simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe,
      PatternPerm.mem_permsOfSize] at hτ ⊢
    intro hτsz; apply hτ; rw [hnum, ← hσ, ← hτsz]
    cases b <;> simp [PatternPerm.size_directSum, PatternPerm.size_skewSum]

/-- Pushing `signedCatalanPermLaw p t` forward by `PatternPerm.complement` reverses the bias
`p ↦ unitInterval.symm p`. -/
theorem signedCatalanPermLaw_map_complement (p : unitInterval) (t : BinaryTree Unit) :
    (signedCatalanPermLaw p t).map PatternPerm.complement =
      signedCatalanPermLaw (unitInterval.symm p) t := by
  induction t with
  | nil =>
    rw [signedCatalanPermLaw_nil, signedCatalanPermLaw_nil,
      Measure.map_dirac' .of_discrete PatternPerm.perm1]
    exact congrArg Measure.dirac (PatternPerm.eq_perm1_of_size_eq_one (by simp))
  | node u l r ihl ihr =>
    cases u
    rw [signedCatalanPermLaw_node, signedCatalanPermLaw_node,
      Measure.map_bind .of_discrete .of_discrete, ← map_not_bernoulliSignMeasure p,
      Measure.bind_map .of_discrete .of_discrete]
    congr 1; funext b
    rw [Measure.map_bind .of_discrete .of_discrete, ← ihl,
      Measure.bind_map .of_discrete .of_discrete]
    congr 1; funext σ
    rw [Measure.map_map .of_discrete .of_discrete, ← ihr, Measure.map_map .of_discrete .of_discrete]
    congr 1; funext τ
    cases b <;> simp [PatternPerm.complement_directSum, PatternPerm.complement_skewSum]

/-- The **Catalan signed-tree permutation law** `catalanSignedTreePermLaw p k hk` of size `k > 0`
and bias `p : unitInterval`, defined as the uniform mixture of `signedCatalanPermLaw p t` over all
binary trees `t` with `k - 1` internal nodes. -/
def catalanSignedTreePermLaw (p : unitInterval) : (k : ℕ) → 0 < k → Measure PatternPerm
  | k + 1, _ =>
    (catalan k : ℝ≥0∞)⁻¹ • ∑ t ∈ BinaryTree.treesOfNumNodesEq k, signedCatalanPermLaw p t

/-- Definitional unfolding of `catalanSignedTreePermLaw`. -/
theorem catalanSignedTreePermLaw_def (p : unitInterval) (k : ℕ) (hk : 0 < k) :
    catalanSignedTreePermLaw p k hk = (catalan (k - 1) : ℝ≥0∞)⁻¹ •
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), signedCatalanPermLaw p t := by
  cases k with | zero => exact absurd hk (Nat.lt_irrefl 0) | succ _ => rfl

/-- Evaluation of `catalanSignedTreePermLaw p k hk` on a set of permutations. -/
@[simp, grind =]
theorem catalanSignedTreePermLaw_apply (p : unitInterval) (k : ℕ) (hk : 0 < k)
    (s : Set PatternPerm) :
    catalanSignedTreePermLaw p k hk s = (catalan (k - 1) : ℝ≥0∞)⁻¹ *
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), signedCatalanPermLaw p t s := by
  rw [catalanSignedTreePermLaw_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]

/-- For every `k > 0` and `p : unitInterval`, `catalanSignedTreePermLaw p k hk` is a probability
measure. -/
instance isProbabilityMeasure_catalanSignedTreePermLaw (p : unitInterval) (k : ℕ) (hk : 0 < k) :
    IsProbabilityMeasure (catalanSignedTreePermLaw p k hk) := ⟨by
  rw [catalanSignedTreePermLaw_apply,
    Finset.sum_congr rfl fun t _ ↦ (measure_univ : signedCatalanPermLaw p t Set.univ = 1),
    Finset.sum_const, nsmul_eq_mul, mul_one, BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  have hcat_pos : 0 < catalan (k - 1) := by
    rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]; refine Finset.card_pos.mpr ?_
    induction (k - 1) with
    | zero => exact ⟨.nil, by simp⟩
    | succ _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨.node () t .nil, BinaryTree.mem_treesOfNumNodesEq.mpr
        (by simp [BinaryTree.numNodes, BinaryTree.mem_treesOfNumNodesEq.mp ht])⟩
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcat_pos.ne') (ENNReal.natCast_ne_top _)⟩

/-- For `k = 1`, `catalanSignedTreePermLaw p 1 Nat.one_pos` is the Dirac mass at `perm1`. -/
@[simp] theorem catalanSignedTreePermLaw_one (p : unitInterval) :
    catalanSignedTreePermLaw p 1 Nat.one_pos = Measure.dirac PatternPerm.perm1 := by
  rw [catalanSignedTreePermLaw_def]; simp [BinaryTree.treesOfNumNodesEq_zero, catalan_zero]

/-- `catalanSignedTreePermLaw p k hk` is supported on `PatternPerm.permsOfSize k`. -/
theorem catalanSignedTreePermLaw_mem_permsOfSize (p : unitInterval) (k : ℕ) (hk : 0 < k) :
    catalanSignedTreePermLaw p k hk (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0 := by
  rw [catalanSignedTreePermLaw_apply, Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
  have hnum : t.numNodes + 1 = k := by have := BinaryTree.mem_treesOfNumNodesEq.mp ht; omega
  simpa [hnum] using signedCatalanPermLaw_mem_permsOfSize p t

/-- Pushing `catalanSignedTreePermLaw p k hk` forward by `PatternPerm.complement` reverses the
bias `p ↦ unitInterval.symm p`. -/
theorem catalanSignedTreePermLaw_map_complement (p : unitInterval) (k : ℕ) (hk : 0 < k) :
    (catalanSignedTreePermLaw p k hk).map PatternPerm.complement =
      catalanSignedTreePermLaw (unitInterval.symm p) k hk := by
  ext s _
  rw [Measure.map_apply .of_discrete .of_discrete, catalanSignedTreePermLaw_apply,
    catalanSignedTreePermLaw_apply]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
    rw [← Measure.map_apply .of_discrete .of_discrete, signedCatalanPermLaw_map_complement]

/-- For any family `t : ι → ℝ` of pairwise distinct rational-subinterval minimizers of `e`,
there exists an injective coordinate map `c : ι → ℕ` (depending only on `e` and `t`) such that
`excursionSign e ω (t i) = ω (c i)` for every `ω : ℕ → Bool` and `i : ι`. -/
theorem exists_injective_excursionSign_eq {ι : Type*} (e : C(unitInterval, ℝ))
    (t : ι → ℝ) (ht_inj : Function.Injective t)
    (ht_rat : ∀ i, ∃ pq : RatUnitSubinterval,
      excursionLeftArgmin e (pq.val.1 : ℝ) (pq.val.2 : ℝ) = t i) :
    ∃ c : ι → ℕ, Function.Injective c ∧ ∀ (ω : ℕ → Bool) (i : ι),
      excursionSign e ω (t i) = ω (c i) := by
  classical
  have hex : ∀ i, ∃ k : ℕ, IsRatArgminCode e (t i) k :=
    fun i ↦ (exists_isRatArgminCode_iff e (t i)).mpr (ht_rat i)
  refine ⟨fun i ↦ Nat.find (hex i) + 1, fun i j hij ↦ ?_, fun ω i ↦ ?_⟩
  · have hk : Nat.find (hex i) = Nat.find (hex j) := Nat.succ.inj hij
    obtain ⟨pq₁, hcode₁, hmin₁⟩ := Nat.find_spec (hex i)
    obtain ⟨pq₂, hcode₂, hmin₂⟩ := Nat.find_spec (hex j)
    have hpq : pq₁ = pq₂ := ratUnitCode_injective (hcode₁.trans (hk.trans hcode₂.symm))
    exact ht_inj (hmin₁.symm.trans (hpq ▸ hmin₂))
  · change (if h : ∃ k : ℕ, IsRatArgminCode e (t i) k then ω (Nat.find h + 1) else ω 0) = _
    rw [dite_eq_left (hex i)]

end PaperLib.ProbabilityTheory
