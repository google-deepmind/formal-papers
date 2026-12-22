/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.HarrisContraction
public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Geometric Strong Mixing for Stationary Causal Random-Iteration Markov Chains

Past-vs-future and two-sided interval-vs-complement geometric strong ($\alpha$-) mixing
(Rosenblatt 1971; Bradley 2005; Meyn–Tweedie 2009; Hairer–Mattingly 2011) for two-sided stationary
causal random-iteration Markov chains $X_{v+1} = \Phi(X_v, \xi_v)$ driven by i.i.d. innovations
$(\xi_v)_{v \in \mathbb{Z}}$.

## Main declarations

* `ProbabilityTheory.iterStepFin`, `ProbabilityTheory.iterStepFin_zero`,
  `ProbabilityTheory.iterStepFin_succ`, `ProbabilityTheory.measurable_iterStepFin`.
* `ProbabilityTheory.invariant_randomIterKernel_of_causal`,
  `ProbabilityTheory.processAlphaMixing_le_of_causal_l1_contraction`,
  `ProbabilityTheory.alphaMixing_interval_compl_le_of_causal_pointwise_contraction`,
  `ProbabilityTheory.exists_geometric_alphaMixing_of_causal_pow_drift_minorization`.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 3. Two-Sided Causal Random-Iteration Markov Chains and Geometric Strong Mixing -/

section CausalIterationMixing

/-- Finite-horizon deterministic forward iteration of a step map `Φ : E → F → E` along `h`
innovations `η : Fin h → F`. -/
def iterStepFin {E F : Type*} (Φ : E → F → E) : ∀ h : ℕ, E → (Fin h → F) → E
  | 0, x, _ => x
  | h + 1, x, η => Φ (iterStepFin Φ h x (η ∘ Fin.castSucc)) (η (Fin.last h))

/-- Zero-step evaluation of `ProbabilityTheory.iterStepFin`. -/
@[simp, grind =]
theorem iterStepFin_zero {E F : Type*} (Φ : E → F → E) (x : E) (η : Fin 0 → F) :
    iterStepFin Φ 0 x η = x := rfl

/-- Successor-step evaluation of `ProbabilityTheory.iterStepFin`. -/
@[simp, grind =]
theorem iterStepFin_succ {E F : Type*} (Φ : E → F → E) (h : ℕ) (x : E) (η : Fin (h + 1) → F) :
    iterStepFin Φ (h + 1) x η = Φ (iterStepFin Φ h x (η ∘ Fin.castSucc)) (η (Fin.last h)) := rfl

/-- Joint measurability of `ProbabilityTheory.iterStepFin`. -/
theorem measurable_iterStepFin {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ)) (h : ℕ) :
    Measurable (fun p : E × (Fin h → F) ↦ iterStepFin Φ h p.1 p.2) := by
  induction h with
  | zero => exact measurable_fst
  | succ h ih =>
    have hcast : Measurable (fun p : E × (Fin (h + 1) → F) ↦ (p.1, p.2 ∘ Fin.castSucc)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd)
    have hlast : Measurable (fun p : E × (Fin (h + 1) → F) ↦ p.2 (Fin.last h)) :=
      (measurable_pi_apply (Fin.last h)).comp measurable_snd
    exact hΦ.comp ((ih.comp hcast).prodMk hlast)

section CausalProcessLemmas

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_bdd_one {μ : Measure E} [IsFiniteMeasure μ]
    {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hbdd z)

private lemma integral_kernel_comp_of_bdd (η ξ : Kernel E E) [IsMarkovKernel η] [IsMarkovKernel ξ]
    {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) (x : E) :
    ∫ z, φ z ∂((η ∘ₖ ξ) x) = ∫ y, (∫ z, φ z ∂η y) ∂(ξ x) := by
  rw [Kernel.comp_apply]
  have hcomp : η ∘ₘ (ξ x) = (η ∘ₖ Kernel.const Unit (ξ x)) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit (ξ x)) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integral_comp_measure_of_bdd (η : Kernel E E) [IsMarkovKernel η]
    (μ : Measure E) [IsFiniteMeasure μ] {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) :
    ∫ z, φ z ∂(η ∘ₘ μ) = ∫ y, (∫ z, φ z ∂η y) ∂μ := by
  have hcomp : η ∘ₘ μ = (η ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma measurable_integral_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : Kernel α β) {φ : β → ℝ} (hφ : Measurable φ) :
    Measurable (fun x : α ↦ ∫ z, φ z ∂η x) :=
  (hφ.stronglyMeasurable.integral_kernel).measurable

private lemma abs_integral_prob_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {φ : α → ℝ} (hbdd : ∀ z, |φ z| ≤ 1) :
    |∫ z, φ z ∂μ| ≤ 1 := by
  by_cases hint : Integrable φ μ
  · calc |∫ z, φ z ∂μ| ≤ ∫ z, |φ z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hint.abs (integrable_const 1) hbdd
      _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  · rw [integral_undef hint, abs_zero]; exact zero_le_one

private lemma integral_abs_sub_le_of_pointwise (η : Kernel E E)
    (π : Measure E) {W : E → ℝ} (hWπ : Integrable W π)
    {c : ℝ} {φ : E → ℝ} (hφ : Measurable φ)
    (hpt : ∀ x : E, |∫ z, φ z ∂η x - ∫ z, φ z ∂π| ≤ W x * c) :
    ∫ x, |∫ z, φ z ∂η x - ∫ z, φ z ∂π| ∂π ≤ (∫ x, W x ∂π) * c := by
  let g : E → ℝ := fun x ↦ |∫ z, φ z ∂η x - ∫ z, φ z ∂π|
  have hgm : Measurable g := ((measurable_integral_kernel η hφ).sub measurable_const).norm
  have hg_int : Integrable g π := (hWπ.mul_const c).mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hpt x)
  exact (integral_mono hg_int (hWπ.mul_const c) hpt).trans_eq (integral_mul_const _ _)


private lemma indicator_inter_one {α : Type*} (S T : Set α) (x : α) :
    (S ∩ T).indicator (1 : α → ℝ) x = S.indicator 1 x * T.indicator 1 x := by
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [hS, hT]

private lemma indicator_preimage_apply_of_eq {α γ β : Type*} {f : α → β} {g : γ → β}
    (S : Set β) (ω : α) (y : γ) (h : f ω = g y) :
    (f ⁻¹' S).indicator (1 : α → ℝ) ω = (g ⁻¹' S).indicator 1 y := by
  by_cases hmem : g y ∈ S
  · have hmem' : f ω ∈ S := h.symm ▸ hmem; simp [hmem, hmem']
  · have hmem' : f ω ∉ S := fun hm ↦ hmem (h ▸ hm); simp [hmem, hmem']

private lemma disjoint_Iio_Ici {a b : ℤ} (hab : a ≤ b) :
    Disjoint {w : ℤ | w < a} {w : ℤ | b ≤ w} :=
  Set.disjoint_left.mpr fun _ hw1 hw2 ↦ not_lt_of_ge (hab.trans hw2) hw1

private lemma disjoint_Iio_Ico (a b : ℤ) :
    Disjoint {w : ℤ | w < a} {w : ℤ | a ≤ w ∧ w < b} :=
  Set.disjoint_left.mpr fun _ hw1 hw2 ↦ not_lt_of_ge hw2.1 hw1

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]

private lemma isProb_map {α : Type*} [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

omit [MeasurableSpace Ω] in
private lemma blockSigma_mono_lt {ξ : ℤ → Ω → F} {a b : ℤ} (hab : a ≤ b) :
    blockSigma ξ {w : ℤ | w < a} ≤ blockSigma ξ {w : ℤ | w < b} :=
  blockSigma_mono fun _ hw ↦ lt_of_lt_of_le hw hab

private lemma indepFun_of_blockSigma_disjoint {P : Measure Ω} {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    {S T : Set ℤ} (hST : Disjoint S T) {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {U : Ω → γ} {V : Ω → δ} (hU : Measurable[blockSigma ξ S] U)
    (hV : Measurable[blockSigma ξ T] V) : IndepFun U V P :=
  indepFun_of_measurable_blockSigma (hξ_ind.precomp Subtype.val_injective)
    (fun u _ ↦ hξ_meas u) hST hU hV

private lemma measurable_of_blockSigma {ξ : ℤ → Ω → F} (hξ_meas : ∀ u, Measurable (ξ u))
    {S : Set ℤ} {γ : Type*} [MeasurableSpace γ] {U : Ω → γ}
    (hU : Measurable[blockSigma ξ S] U) : Measurable U :=
  hU.mono (blockSigma_le _ fun u _ ↦ hξ_meas u) le_rfl

omit [MeasurableSpace Ω] in
private lemma causal_blockSigma {ξ : ℤ → Ω → F} {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (v : ℤ) : Measurable[blockSigma ξ {u : ℤ | u < v}] (X v) := by
  rw [blockSigma_def]; exact hX_caus v

private lemma measurable_of_causal {ξ : ℤ → Ω → F} (hξ_meas : ∀ u, Measurable (ξ u))
    {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (v : ℤ) : Measurable (X v) :=
  measurable_of_blockSigma hξ_meas (causal_blockSigma hX_caus v)

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private lemma bind_randomIterKernel_eq_prod_map {Φ : E → F → E}
    (hΦ : Measurable (Function.uncurry Φ)) (μ : Measure E)
    (μ_ξ : Measure F) [IsProbabilityMeasure μ_ξ] :
    μ.bind (randomIterKernel Φ μ_ξ) = (μ.prod μ_ξ).map (Function.uncurry Φ) := by
  have := isMarkovKernel_randomIterKernel hΦ μ_ξ
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hΦ hs,
    Measure.prod_apply (hΦ hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [randomIterKernel_apply hΦ μ_ξ x]
  exact Measure.map_apply (hΦ.comp measurable_prodMk_left) hs

omit [MeasurableSpace E] [MeasurableSpace F] in
private lemma ae_eq_iterStepFin {P : Measure Ω} {Φ : E → F → E} {ξ : ℤ → Ω → F} {X : ℤ → Ω → E}
    (hX_rec : ∀ v : ℤ, X (v + 1) =ᵐ[P] fun ω ↦ Φ (X v ω) (ξ v ω)) (u : ℤ) (k : ℕ) :
    X (u + (k : ℤ)) =ᵐ[P]
      fun ω ↦ iterStepFin Φ k (X u ω) (fun l : Fin k ↦ ξ (u + (l.val : ℤ)) ω) := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero, iterStepFin_zero]; exact EventuallyEq.rfl
  | succ k ih =>
    have hadd : u + ((k + 1 : ℕ) : ℤ) = u + (k : ℤ) + 1 := by omega
    rw [hadd]
    filter_upwards [hX_rec (u + (k : ℤ)), ih] with ω h1 h2
    rw [h1, h2, iterStepFin_succ]; rfl

private lemma map_iterStepFin_eq_pow {P : Measure Ω} {Φ : E → F → E}
    (hΦ : Measurable (Function.uncurry Φ)) {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (v : ℤ) (h : ℕ) (x : E) :
    P.map (fun ω ↦ iterStepFin Φ h x (fun l : Fin h ↦ ξ (v + (l.val : ℤ)) ω)) =
      ((randomIterKernel Φ (P.map (ξ 0))) ^ h) x := by
  have := hξ_ind.isProbabilityMeasure
  have := isProb_map (P := P) (hξ_meas 0)
  have := isMarkovKernel_randomIterKernel hΦ (P.map (ξ 0))
  induction h with
  | zero =>
    simp only [iterStepFin_zero, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.map_const,
      measure_univ, one_smul]
  | succ h ih =>
    set Y : Ω → E := fun ω ↦ iterStepFin Φ h x (fun l : Fin h ↦ ξ (v + (l.val : ℤ)) ω)
    have hY_blk : Measurable[blockSigma ξ {w : ℤ | w < v + (h : ℤ)}] Y := by
      let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | w < v + (h : ℤ)}
      refine (measurable_iterStepFin hΦ h).comp
        (measurable_const.prodMk (measurable_pi_iff.mpr fun l ↦ ?_))
      have hl : v + (l.val : ℤ) ∈ {w : ℤ | w < v + (h : ℤ)} := by
        simp only [mem_ofPred_eq]; have := l.isLt; omega
      exact measurable_blockSigma_of_mem (Z := ξ) hl
    have hind := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ici le_rfl)
      hY_blk (measurable_blockSigma_of_mem (Z := ξ) (le_rfl : v + (h : ℤ) ≤ v + (h : ℤ)))
    have hY_meas : Measurable Y := measurable_of_blockSigma hξ_meas hY_blk
    have hpair_map : P.map (fun ω ↦ (Y ω, ξ (v + (h : ℤ)) ω)) =
        (((randomIterKernel Φ (P.map (ξ 0))) ^ h) x).prod (P.map (ξ 0)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable
        (hξ_meas _).aemeasurable).mp hind, ih, (hξ_id (v + (h : ℤ)) 0).map_eq]
    have hfun : (fun ω ↦ iterStepFin Φ (h + 1) x (fun l : Fin (h + 1) ↦ ξ (v + (l.val : ℤ)) ω)) =
        (Function.uncurry Φ) ∘ (fun ω ↦ (Y ω, ξ (v + (h : ℤ)) ω)) := by
      ext ω; simp only [Function.comp_apply, iterStepFin_succ, Y, Fin.last]; rfl
    rw [hfun, ← Measure.map_map hΦ (hY_meas.prodMk (hξ_meas _)), hpair_map, pow_succ']
    change _ = (((randomIterKernel Φ (P.map (ξ 0))) ^ h) x).bind
      (randomIterKernel Φ (P.map (ξ 0)))
    rw [bind_randomIterKernel_eq_prod_map hΦ]

/-- Stationarity of the marginal law `P.map (X 0)` under `randomIterKernel Φ (P.map (ξ 0))` for
any two-sided stationary causal random-iteration process `(X_v)_{v ∈ ℤ}`. -/
theorem invariant_randomIterKernel_of_causal {P : Measure Ω} {Φ : E → F → E}
    (hΦ : Measurable (Function.uncurry Φ)) {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (hX_rec : ∀ v : ℤ, X (v + 1) =ᵐ[P] fun ω ↦ Φ (X v ω) (ξ v ω))
    (hX_stat : ∀ v : ℤ, IdentDistrib (X v) (X 0) P P) :
    (randomIterKernel Φ (P.map (ξ 0))).Invariant (P.map (X 0)) := by
  have := hξ_ind.isProbabilityMeasure
  have hX0_meas : Measurable (X 0) := measurable_of_causal hξ_meas hX_caus 0
  have := isProb_map (P := P) hX0_meas; have := isProb_map (P := P) (hξ_meas 0)
  have hind : IndepFun (X 0) (ξ 0) P := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind
    (disjoint_Iio_Ici le_rfl) (causal_blockSigma hX_caus 0)
    (measurable_blockSigma_of_mem (Z := ξ) (le_rfl : (0 : ℤ) ≤ 0))
  have hmap1 : P.map (fun ω ↦ Φ (X 0 ω) (ξ 0 ω)) = P.map (X 1) :=
    Measure.map_congr (by simpa only [zero_add] using (hX_rec 0).symm)
  rw [Kernel.Invariant, bind_randomIterKernel_eq_prod_map hΦ,
    ← (indepFun_iff_map_prod_eq_prod_map_map
      hX0_meas.aemeasurable (hξ_meas 0).aemeasurable).mp hind,
    Measure.map_map hΦ (hX0_meas.prodMk (hξ_meas 0))]
  change P.map (fun ω ↦ Φ (X 0 ω) (ξ 0 ω)) = P.map (X 0)
  rw [hmap1, (hX_stat 1).map_eq]

private lemma integral_prod_of_indepFun_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    {G : α × β → ℝ} (hG : Measurable G) (hbdd : ∀ p, |G p| ≤ 1) :
    ∫ ω, G (U ω, V ω) ∂P = ∫ u, (∫ v, G (u, v) ∂(P.map V)) ∂(P.map U) := by
  have := isProb_map (P := P) hU; have := isProb_map (P := P) hV
  have hpair : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hind
  rw [← integral_map (hU.prodMk hV).aemeasurable hG.aestronglyMeasurable, hpair,
    integral_prod G (integrable_of_bdd_one hG hbdd)]

private lemma measurable_integral_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] {G : α × β → ℝ} (hG : Measurable G) :
    Measurable (fun a : α ↦ ∫ b, G (a, b) ∂μ) := by
  have heq : (fun a : α ↦ ∫ b, G (a, b) ∂μ) =
      fun a ↦ ∫ p, G p ∂((Kernel.id ×ₖ Kernel.const α μ) a) := by
    ext a; rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
      integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable]
  rw [heq]; exact measurable_integral_kernel (Kernel.id ×ₖ Kernel.const α μ) hG

private lemma integral_mul_snd_of_indepFun_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → α} {Ξ : Ω → β}
    (hY : Measurable Y) (hΞ : Measurable Ξ) (hind : IndepFun Y Ξ P)
    {f : α → ℝ} (hf : Measurable f) (hf_bdd : ∀ a, |f a| ≤ 1)
    {g : α × β → ℝ} (hg : Measurable g) (hg_bdd : ∀ p, |g p| ≤ 1) :
    ∫ ω, f (Y ω) * g (Y ω, Ξ ω) ∂P = ∫ ω, f (Y ω) * (∫ η, g (Y ω, η) ∂(P.map Ξ)) ∂P := by
  have := isProb_map (P := P) hΞ
  let G : α × β → ℝ := fun p ↦ f p.1 * g p
  have hGm : Measurable G := (hf.comp measurable_fst).mul hg
  let H : α → ℝ := fun a ↦ f a * ∫ η, g (a, η) ∂(P.map Ξ)
  have hHm : Measurable H := hf.mul (measurable_integral_prod_snd (P.map Ξ) hg)
  rw [show (fun ω ↦ f (Y ω) * g (Y ω, Ξ ω)) = fun ω ↦ G (Y ω, Ξ ω) from rfl,
    integral_prod_of_indepFun_bdd hY hΞ hind hGm fun p ↦ abs_mul_le_one (hf_bdd _) (hg_bdd _)]
  have hinner : ∀ a, (∫ η, G (a, η) ∂(P.map Ξ)) = H a := fun a ↦ by
    dsimp only [G, H]; rw [integral_const_mul]
  simp_rw [hinner]; exact integral_map hY.aemeasurable hHm.aestronglyMeasurable

omit [MeasurableSpace Ω] in
private lemma pastSigma_le_blockSigma_lt {ξ : ℤ → Ω → F} {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (t : ℤ) : pastSigma X t ≤ blockSigma ξ {w : ℤ | w < t} := by
  refine sSup_le ?_; rintro m ⟨s, hst, rfl⟩
  exact ((causal_blockSigma hX_caus s).mono (blockSigma_mono_lt hst) le_rfl).comap_le

private lemma integral_iterStepFin_eq {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ))
    {ξ : ℤ → Ω → F} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {Y : Ω → α} {Z : Ω → E} (hY : Measurable Y) (hZ : Measurable Z)
    (v₀ : ℤ) (h : ℕ)
    (hind : IndepFun (fun ω ↦ (Y ω, Z ω)) (fun ω (l : Fin h) ↦ ξ (v₀ + (l.val : ℤ)) ω) P)
    {H : α × E → ℝ} (hH : Measurable H) (hbdd : ∀ p, |H p| ≤ 1) :
    ∫ ω, H (Y ω, iterStepFin Φ h (Z ω) (fun l : Fin h ↦ ξ (v₀ + (l.val : ℤ)) ω)) ∂P =
      ∫ ω, (∫ z, H (Y ω, z) ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ h) (Z ω))) ∂P := by
  have := hξ_ind.isProbabilityMeasure
  have := isProb_map (P := P) (hξ_meas 0)
  have := isMarkovKernel_randomIterKernel hΦ (P.map (ξ 0))
  set Ξ_step : Ω → (Fin h → F) := fun ω l ↦ ξ (v₀ + (l.val : ℤ)) ω
  have hΞm : Measurable Ξ_step := measurable_pi_iff.mpr fun l ↦ hξ_meas _
  let G : (α × E) × (Fin h → F) → ℝ := fun p ↦ H (p.1.1, iterStepFin Φ h p.1.2 p.2)
  have hGm : Measurable G := hH.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_iterStepFin hΦ h).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [show (fun ω ↦ H (Y ω, iterStepFin Φ h (Z ω) (Ξ_step ω))) =
      fun ω ↦ G ((Y ω, Z ω), Ξ_step ω) from rfl,
    integral_prod_of_indepFun_bdd (hY.prodMk hZ) hΞm hind hGm
      fun p ↦ hbdd (p.1.1, iterStepFin Φ h p.1.2 p.2)]
  let J : α × E → ℝ := fun q ↦ ∫ z, H (q.1, z) ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ h) q.2)
  have hJm : Measurable J := by
    have heq : J = fun q : α × E ↦
        ∫ p, H p ∂(((Kernel.id : Kernel α α) ∥ₖ ((randomIterKernel Φ (P.map (ξ 0))) ^ h)) q) := by
      ext ⟨a, x⟩; rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
        integral_map measurable_prodMk_left.aemeasurable hH.aestronglyMeasurable]
    rw [heq]; exact measurable_integral_kernel _ hH
  have hinner : ∀ q : α × E, (∫ η, G (q, η) ∂(P.map Ξ_step)) = J q := fun ⟨a, x⟩ ↦ by
    have hm_slice : Measurable (fun z : E ↦ H (a, z)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hm_it : Measurable (fun η : Fin h → F ↦ iterStepFin Φ h x η) :=
      (measurable_iterStepFin hΦ h).comp (measurable_const.prodMk measurable_id)
    change (∫ η, (fun z : E ↦ H (a, z)) (iterStepFin Φ h x η) ∂(P.map Ξ_step)) = J (a, x)
    rw [← integral_map hm_it.aemeasurable hm_slice.aestronglyMeasurable, Measure.map_map hm_it hΞm]
    change ∫ z, H (a, z) ∂(P.map (fun ω ↦ iterStepFin Φ h x (fun l ↦ ξ (v₀ + (l.val : ℤ)) ω))) =
      J (a, x)
    rw [map_iterStepFin_eq_pow hΦ hξ_meas hξ_ind hξ_id v₀ h x]
  simp_rw [hinner]; exact integral_map (hY.prodMk hZ).aemeasurable hJm.aestronglyMeasurable

private lemma abs_integral_iterStepFin_sub_le {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ))
    {ξ : ℤ → Ω → F} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {Y : Ω → α} {Z : Ω → E} (hY : Measurable Y) (hZ : Measurable Z)
    {π : Measure E} [IsProbabilityMeasure π] (hZ_law : P.map Z = π)
    (v₀ : ℤ) (h : ℕ)
    (hind : IndepFun (fun ω ↦ (Y ω, Z ω)) (fun ω (l : Fin h) ↦ ξ (v₀ + (l.val : ℤ)) ω) P)
    {W : E → ℝ} (hW : Measurable W) (hWπ : Integrable W π)
    {C ρ : ℝ} (hWC : ∫ x, W x ∂π ≤ C) (hρ0 : 0 ≤ ρ)
    (hpt : ∀ φ : E → ℝ, Measurable φ → (∀ z, |φ z| ≤ 1) →
      ∀ x : E, |∫ z, φ z ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ h) x) - ∫ z, φ z ∂π| ≤
        W x * ρ ^ h)
    {H : α × E → ℝ} (hH : Measurable H) (hbdd : ∀ p, |H p| ≤ 1) :
    |(∫ ω, H (Y ω, iterStepFin Φ h (Z ω) (fun l : Fin h ↦ ξ (v₀ + (l.val : ℤ)) ω)) ∂P) -
        ∫ ω, (∫ z, H (Y ω, z) ∂π) ∂P| ≤ C * ρ ^ h := by
  have := hξ_ind.isProbabilityMeasure
  have := isProb_map (P := P) (hξ_meas 0)
  have := isMarkovKernel_randomIterKernel hΦ (P.map (ξ 0))
  rw [integral_iterStepFin_eq hΦ hξ_meas hξ_ind hξ_id hY hZ v₀ h hind hH hbdd]
  let f₁ : Ω → ℝ := fun ω ↦ ∫ z, H (Y ω, z) ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ h) (Z ω))
  let f₂ : Ω → ℝ := fun ω ↦ ∫ z, H (Y ω, z) ∂π
  have hf₁m : Measurable f₁ := by
    have heq : f₁ = (fun q : α × E ↦ ∫ p, H p ∂(((Kernel.id : Kernel α α) ∥ₖ
        ((randomIterKernel Φ (P.map (ξ 0))) ^ h)) q)) ∘ (fun ω ↦ (Y ω, Z ω)) := by
      ext ω; simp only [Function.comp_apply, f₁, Kernel.parallelComp_apply, Kernel.id_apply,
        Measure.dirac_prod]
      rw [integral_map measurable_prodMk_left.aemeasurable hH.aestronglyMeasurable]
    rw [heq]; exact (measurable_integral_kernel _ hH).comp (hY.prodMk hZ)
  have hf₁_int := integrable_of_bdd_one (μ := P) hf₁m fun ω ↦
    abs_integral_prob_le_one (((randomIterKernel Φ (P.map (ξ 0))) ^ h) (Z ω))
      fun z ↦ hbdd (Y ω, z)
  have hf₂_int : Integrable f₂ P := integrable_of_bdd_one (μ := P)
    ((measurable_integral_prod_snd π hH).comp hY)
    fun ω ↦ abs_integral_prob_le_one π fun z ↦ hbdd (Y ω, z)
  have hWZ : Integrable (fun ω ↦ W (Z ω)) P :=
    (integrable_map_measure hW.aestronglyMeasurable hZ.aemeasurable).mp (hZ_law.symm ▸ hWπ)
  change |∫ ω, f₁ ω ∂P - ∫ ω, f₂ ω ∂P| ≤ C * ρ ^ h
  rw [← integral_sub hf₁_int hf₂_int]
  calc |∫ ω, (f₁ ω - f₂ ω) ∂P| ≤ ∫ ω, |f₁ ω - f₂ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, W (Z ω) * ρ ^ h ∂P := integral_mono (hf₁_int.sub hf₂_int).norm (hWZ.mul_const _)
        fun ω ↦ hpt (fun z ↦ H (Y ω, z)) (hH.comp (measurable_const.prodMk measurable_id))
          (fun z ↦ hbdd (Y ω, z)) (Z ω)
    _ = (∫ x, W x ∂π) * ρ ^ h := by
        rw [integral_mul_const, ← hZ_law, integral_map hZ.aemeasurable hW.aestronglyMeasurable]
    _ ≤ C * ρ ^ h := mul_le_mul_of_nonneg_right hWC (pow_nonneg hρ0 h)

/-- Past-vs-future geometric strong mixing `processAlphaMixing X P h ≤ C * ρ ^ h` for a two-sided
stationary causal random-iteration Markov chain whose transition kernel satisfies geometric
`L^1(π)` bounded-observable contraction. -/
theorem processAlphaMixing_le_of_causal_l1_contraction {P : Measure Ω} {Φ : E → F → E}
    (hΦ : Measurable (Function.uncurry Φ)) {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (hX_rec : ∀ v : ℤ, X (v + 1) =ᵐ[P] fun ω ↦ Φ (X v ω) (ξ v ω))
    (hX_stat : ∀ v : ℤ, IdentDistrib (X v) (X 0) P P) {C ρ : ℝ}
    (hcontr : ∀ (n : ℕ) (φ : E → ℝ), Measurable φ → (∀ z, |φ z| ≤ 1) →
      ∫ x, |∫ z, φ z ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ n) x) -
        ∫ z, φ z ∂(P.map (X 0))| ∂(P.map (X 0)) ≤ C * ρ ^ n)
    (h : ℕ) : processAlphaMixing X P h ≤ C * ρ ^ h := by
  have := hξ_ind.isProbabilityMeasure
  have hX_meas : ∀ v : ℤ, Measurable (X v) := measurable_of_causal hξ_meas hX_caus
  have hXc : ∀ v : ℤ, Measurable[blockSigma ξ {u : ℤ | u < v}] (X v) := causal_blockSigma hX_caus
  set π : Measure E := P.map (X 0); set κ : Kernel E E := randomIterKernel Φ (P.map (ξ 0))
  have := isProb_map (P := P) (hX_meas 0); have := isProb_map (P := P) (hξ_meas 0)
  have := isMarkovKernel_randomIterKernel hΦ (P.map (ξ 0))
  rw [processAlphaMixing_le_iff]; intro t; rw [alphaMixing_le_iff]; intro EA EB hEA hEB
  set s₀ : ℤ := t + (h : ℤ)
  have hEAm : MeasurableSet EA := (pastSigma_le hX_meas t) EA hEA
  have hEBm : MeasurableSet EB := (futureSigma_le hX_meas s₀) EB hEB
  have hfut_eq : futureSigma X s₀ = blockSigma X {s : ℤ | s₀ ≤ s} := by
    rw [futureSigma_def, blockSigma_def]
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
    rintro m ⟨s, hs, rfl⟩
    exact le_iSup₂ (f := fun u (_ : u ∈ {s : ℤ | s₀ ≤ s}) ↦
      MeasurableSpace.comap (X u) inferInstance) s hs
  rw [hfut_eq, blockSigma_eq_comap_restrict] at hEB
  obtain ⟨SB, hSB, rfl⟩ := hEB
  let ΨB : E × (ℕ → F) → ({s : ℤ | s₀ ≤ s} → E) := fun p i ↦
    iterStepFin Φ (i.val - s₀).toNat p.1 (fun l ↦ p.2 l.val)
  have hΨBm : Measurable ΨB := measurable_pi_iff.mpr fun i ↦
    (measurable_iterStepFin hΦ _).comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply l.val).comp measurable_snd))
  let FB : E × (ℕ → F) → ℝ := (ΨB ⁻¹' SB).indicator 1
  have hFBm : Measurable FB := measurable_const.indicator (hSB.preimage hΨBm)
  have hFB_bdd : ∀ p, |FB p| ≤ 1 := fun p ↦ by by_cases hp : p ∈ ΨB ⁻¹' SB <;> simp [FB, hp]
  let Ξ_fut : Ω → (ℕ → F) := fun ω j ↦ ξ (s₀ + (j : ℤ)) ω
  have hΞ_fut_blk : Measurable[blockSigma ξ {w : ℤ | s₀ ≤ w}] Ξ_fut := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | s₀ ≤ w}
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_blockSigma_of_mem (Z := ξ) (by simp only [mem_ofPred_eq]; omega)
  have hΞ_fut_m : Measurable Ξ_fut := measurable_of_blockSigma hξ_meas hΞ_fut_blk
  let μ_fut : Measure (ℕ → F) := P.map Ξ_fut
  have := isProb_map (P := P) hΞ_fut_m
  let φ : E → ℝ := fun z ↦ ∫ η, FB (z, η) ∂μ_fut
  have hφm : Measurable φ := measurable_integral_prod_snd μ_fut hFBm
  have hφ_bdd : ∀ z, |φ z| ≤ 1 := fun z ↦ abs_integral_prob_le_one μ_fut fun η ↦ hFB_bdd (z, η)
  have hae_fut : ∀ᵐ ω ∂P, ((fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB).indicator
      (1 : Ω → ℝ) ω = FB (X s₀ ω, Ξ_fut ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_eq_iterStepFin hX_rec s₀ k] with ω hω
    dsimp only [FB]; refine indicator_preimage_apply_of_eq SB ω (X s₀ ω, Ξ_fut ω) ?_
    ext i; have hi2 : s₀ ≤ i.val := i.property
    have hi : s₀ + ((i.val - s₀).toNat : ℤ) = i.val := by omega
    simpa only [ΨB, Ξ_fut, hi] using hω (i.val - s₀).toNat
  have hind_s₀ := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ici le_rfl)
    (hXc s₀) hΞ_fut_blk
  have hPEB : P.real ((fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB) = ∫ z, φ z ∂π := by
    rw [← integral_indicator_one hEBm, integral_congr_ae hae_fut,
      integral_prod_of_indepFun_bdd (hX_meas s₀) hΞ_fut_m hind_s₀ hFBm hFB_bdd, (hX_stat s₀).map_eq]
  let indA : Ω → ℝ := EA.indicator 1
  let clamp1 : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
  have hclamp1_m : Measurable clamp1 := measurable_const.max (measurable_const.min measurable_id)
  have hclamp1_bdd : ∀ r, |clamp1 r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_ind : ∀ ω, clamp1 (indA ω) = indA ω := fun ω ↦ by
    by_cases hω : ω ∈ EA <;> simp [indA, clamp1, hω]
  have hindA_blk : Measurable[blockSigma ξ {w : ℤ | w < t}] indA :=
    (@measurable_const ℝ Ω _ (blockSigma ξ {w : ℤ | w < t}) 1).indicator
      (pastSigma_le_blockSigma_lt hX_caus t EA hEA)
  have hindA_m : Measurable indA := measurable_const.indicator hEAm
  have hindA_bdd : ∀ ω, |indA ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ EA <;> simp [indA, hω]
  have hind_AX_fut := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ici le_rfl)
    ((hindA_blk.mono (blockSigma_mono_lt (by dsimp [s₀]; omega)) le_rfl).prodMk (hXc s₀))
    hΞ_fut_blk
  let Ξ_mid : Ω → (Fin h → F) := fun ω l ↦ ξ (t + (l.val : ℤ)) ω
  have hΞ_mid_blk : Measurable[blockSigma ξ {w : ℤ | t ≤ w ∧ w < s₀}] Ξ_mid := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | t ≤ w ∧ w < s₀}
    refine measurable_pi_iff.mpr fun l ↦ measurable_blockSigma_of_mem (Z := ξ) ?_
    simp only [mem_ofPred_eq]; have := l.isLt; dsimp [s₀]; omega
  have hind_AX_mid := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico t s₀)
    (hindA_blk.prodMk (hXc t)) hΞ_mid_blk
  have hPEAB : P.real (EA ∩ (fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB) =
      ∫ ω, indA ω * (∫ z, φ z ∂((κ ^ h) (X t ω))) ∂P := by
    have hind_inter : (EA ∩ (fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB).indicator
        (1 : Ω → ℝ) =ᵐ[P] fun ω ↦ indA ω * FB (X s₀ ω, Ξ_fut ω) := by
      filter_upwards [hae_fut] with ω hω; rw [indicator_inter_one, ← hω]
    rw [← integral_indicator_one (hEAm.inter hEBm), integral_congr_ae hind_inter,
      show (fun ω ↦ indA ω * FB (X s₀ ω, Ξ_fut ω)) =
        fun ω ↦ clamp1 (indA ω) * FB (X s₀ ω, Ξ_fut ω) from
        funext fun ω ↦ by rw [hclamp_ind]]
    have h1 := integral_mul_snd_of_indepFun_bdd (hindA_m.prodMk (hX_meas s₀)) hΞ_fut_m hind_AX_fut
      (hclamp1_m.comp measurable_fst) (fun q ↦ hclamp1_bdd q.1)
      (hFBm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (fun _ ↦ hFB_bdd _)
    dsimp only [Function.comp_apply] at h1; rw [h1]
    let H₂ : ℝ × E → ℝ := fun q ↦ clamp1 q.1 * φ q.2
    have hH₂m : Measurable H₂ := (hclamp1_m.comp measurable_fst).mul (hφm.comp measurable_snd)
    have hae_s₀ : (fun ω ↦ clamp1 (indA ω) * φ (X s₀ ω)) =ᵐ[P]
        fun ω ↦ H₂ (indA ω, iterStepFin Φ h (X t ω) (Ξ_mid ω)) := by
      filter_upwards [ae_eq_iterStepFin hX_rec t h] with ω hω; dsimp only [H₂, s₀]; rw [hω]
    rw [integral_congr_ae hae_s₀,
      integral_iterStepFin_eq hΦ hξ_meas hξ_ind hξ_id hindA_m (hX_meas t) t h hind_AX_mid hH₂m
        fun q ↦ abs_mul_le_one (hclamp1_bdd _) (hφ_bdd _)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [H₂]; rw [hclamp_ind, integral_const_mul])
  let g : E → ℝ := fun x ↦ (∫ z, φ z ∂((κ ^ h) x)) - ∫ z, φ z ∂π
  have hgm : Measurable g := (measurable_integral_kernel (κ ^ h) hφm).sub measurable_const
  have hg_bdd : ∀ x, |g x| ≤ 2 := fun x ↦
    (abs_sub _ _).trans (by linarith [abs_integral_prob_le_one ((κ ^ h) x) hφ_bdd,
      abs_integral_prob_le_one π hφ_bdd])
  have hlhs : P.real (EA ∩ (fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB) -
      P.real EA * P.real ((fun ω (i : {s : ℤ | s₀ ≤ s}) ↦ X i.val ω) ⁻¹' SB) =
      ∫ ω, indA ω * g (X t ω) ∂P := by
    rw [hPEAB, hPEB, ← integral_indicator_one hEAm, ← integral_mul_const]
    have hindA_int : Integrable indA P := (integrable_const (1 : ℝ)).indicator hEAm
    have hf1 : Integrable (fun ω ↦ indA ω * ∫ z, φ z ∂((κ ^ h) (X t ω))) P :=
      Integrable.of_bound
        (hindA_m.mul ((measurable_integral_kernel (κ ^ h) hφm).comp
          (hX_meas t))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact abs_mul_le_one (hindA_bdd ω) (abs_integral_prob_le_one _ hφ_bdd))
    change ∫ ω, indA ω * ∫ z, φ z ∂((κ ^ h) (X t ω)) ∂P -
      ∫ ω, indA ω * ∫ z, φ z ∂π ∂P = ∫ ω, indA ω * g (X t ω) ∂P
    rw [← integral_sub hf1 (hindA_int.mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [g]; ring)
  rw [hlhs]
  calc |∫ ω, indA ω * g (X t ω) ∂P|
      ≤ ∫ ω, |indA ω * g (X t ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |g (X t ω)| ∂P := by
        refine integral_mono ?_ (Integrable.of_bound (hgm.comp (hX_meas t)).aestronglyMeasurable 2
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd (X t ω))).norm fun ω ↦ ?_
        · exact Integrable.of_bound (hindA_m.mul (hgm.comp (hX_meas t))).norm.aestronglyMeasurable 2
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              have := hindA_bdd ω; have := hg_bdd (X t ω); nlinarith [abs_nonneg (g (X t ω))])
        · rw [abs_mul]; have := hindA_bdd ω; nlinarith [abs_nonneg (g (X t ω))]
    _ = ∫ x, |g x| ∂π := by
        dsimp only [π]; simp_rw [← Real.norm_eq_abs]
        rw [← (hX_stat t).map_eq,
          ← integral_map (hX_meas t).aemeasurable hgm.norm.aestronglyMeasurable]
    _ ≤ C * ρ ^ h := hcontr h φ hφm hφ_bdd

/-- Interval-vs-complement geometric strong mixing
`alphaMixing (σ(X_k : k ∈ A)) (σ(X_k : k ∈ B)) P ≤ 3 * C * ρ ^ h` for any finite interval
`A ⊆ [u, v]` and `h`-separated two-sided exterior `B ⊆ (-∞, u - h] ∨ [v + h, ∞)` (`1 ≤ h`) of a
stationary causal random-iteration chain under uniform-in-observable pointwise contraction. -/
theorem alphaMixing_interval_compl_le_of_causal_pointwise_contraction {P : Measure Ω}
    {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ)) {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (hX_rec : ∀ v : ℤ, X (v + 1) =ᵐ[P] fun ω ↦ Φ (X v ω) (ξ v ω))
    (hX_stat : ∀ v : ℤ, IdentDistrib (X v) (X 0) P P)
    {W : E → ℝ} (hW : Measurable W) (hWπ : Integrable W (P.map (X 0)))
    {C ρ : ℝ} (hWC : ∫ x, W x ∂(P.map (X 0)) ≤ C) (hρ0 : 0 ≤ ρ)
    (hpt : ∀ (n : ℕ) (φ : E → ℝ), Measurable φ → (∀ z, |φ z| ≤ 1) →
      ∀ x : E, |∫ z, φ z ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ n) x) -
        ∫ z, φ z ∂(P.map (X 0))| ≤ W x * ρ ^ n)
    {u v : ℤ} (huv : u ≤ v) {h : ℕ} (hh : 1 ≤ h)
    {A B : Set ℤ} (hA_sub : A ⊆ (Finset.Icc u v : Set ℤ))
    (hB_sub : B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k}) :
    alphaMixing (⨆ k ∈ A, MeasurableSpace.comap (X k) inferInstance)
      (⨆ k ∈ B, MeasurableSpace.comap (X k) inferInstance) P ≤ 3 * C * ρ ^ h := by
  have := hξ_ind.isProbabilityMeasure
  have hX_meas : ∀ w : ℤ, Measurable (X w) := measurable_of_causal hξ_meas hX_caus
  have hXc : ∀ w : ℤ, Measurable[blockSigma ξ {j : ℤ | j < w}] (X w) := causal_blockSigma hX_caus
  set π : Measure E := P.map (X 0)
  have := isProb_map (P := P) (hX_meas 0)
  rw [alphaMixing_le_iff]; intro EA EB hEA hEB
  rw [← blockSigma_def] at hEA hEB
  have hEAm : MeasurableSet EA := (blockSigma_le A fun k _ ↦ hX_meas k) EA hEA
  have hEBm : MeasurableSet EB := (blockSigma_le B fun k _ ↦ hX_meas k) EB hEB
  rw [blockSigma_eq_comap_restrict] at hEA hEB
  obtain ⟨SA, hSA, rfl⟩ := hEA; obtain ⟨SB, hSB, rfl⟩ := hEB
  set u₀ : ℤ := u - (h : ℤ); set v₀ : ℤ := v + (h : ℤ); set d : ℕ := (v - u).toNat
  set B_neg : Set ℤ := {k : ℤ | k ∈ B ∧ k ≤ u₀}
  let ΨA : E × (Fin d → F) → (A → E) := fun p i ↦
    iterStepFin Φ (i.val - u).toNat p.1 (fun l ↦ p.2 ⟨l.val, by
      have hi := Finset.mem_Icc.mp (hA_sub i.property); have hl := l.isLt; dsimp [d]; omega⟩)
  have hΨAm : Measurable ΨA := measurable_pi_iff.mpr fun i ↦
    (measurable_iterStepFin hΦ _).comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd))
  let gA : E × (Fin d → F) → ℝ := (ΨA ⁻¹' SA).indicator 1
  have hgAm : Measurable gA := measurable_const.indicator (hSA.preimage hΨAm)
  have hgA_bdd : ∀ p, |gA p| ≤ 1 := fun p ↦ by by_cases hp : p ∈ ΨA ⁻¹' SA <;> simp [gA, hp]
  let ΨB : (B_neg → E) × E × (ℕ → F) → (B → E) := fun p i ↦
    if hi : i.val ≤ u₀ then p.1 ⟨i.val, i.property, hi⟩
    else iterStepFin Φ (i.val - v₀).toNat p.2.1 (fun l ↦ p.2.2 l.val)
  have hΨBm : Measurable ΨB := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.val ≤ u₀
    · simp only [ΨB, dite_eq_left hi]
      exact (measurable_pi_apply (⟨i.val, i.property, hi⟩ : B_neg)).comp measurable_fst
    · simp only [ΨB, dite_eq_right hi]
      have htail : Measurable (fun p : (B_neg → E) × E × (ℕ → F) ↦
          fun l : Fin (i.val - v₀).toNat ↦ p.2.2 l.val) := measurable_pi_iff.mpr fun l ↦
        (measurable_pi_apply l.val).comp (measurable_snd.comp measurable_snd)
      exact (measurable_iterStepFin hΦ _).comp ((measurable_fst.comp measurable_snd).prodMk htail)
  let gB : (B_neg → E) × E × (ℕ → F) → ℝ := (ΨB ⁻¹' SB).indicator 1
  have hgBm : Measurable gB := measurable_const.indicator (hSB.preimage hΨBm)
  have hgB_bdd : ∀ p, |gB p| ≤ 1 := fun p ↦ by by_cases hp : p ∈ ΨB ⁻¹' SB <;> simp [gB, hp]
  let U : Ω → (B_neg → E) := fun ω i ↦ X i.val ω
  let Ξ_gap1 : Ω → (Fin h → F) := fun ω l ↦ ξ (u₀ + (l.val : ℤ)) ω
  let Ξ_mid : Ω → (Fin d → F) := fun ω l ↦ ξ (u + (l.val : ℤ)) ω
  let Ξ_gap2 : Ω → (Fin h → F) := fun ω l ↦ ξ (v + (l.val : ℤ)) ω
  let Ξ_fut : Ω → (ℕ → F) := fun ω j ↦ ξ (v₀ + (j : ℤ)) ω
  have hU_blk : Measurable[blockSigma ξ {w : ℤ | w < u₀}] U := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | w < u₀}
    exact measurable_pi_iff.mpr fun i ↦ (hXc i.val).mono (blockSigma_mono_lt i.property.2) le_rfl
  have hUm : Measurable U := measurable_of_blockSigma hξ_meas hU_blk
  have hΞ_mid_blk : Measurable[blockSigma ξ {w : ℤ | u ≤ w ∧ w < v}] Ξ_mid := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | u ≤ w ∧ w < v}
    refine measurable_pi_iff.mpr fun l ↦ measurable_blockSigma_of_mem (Z := ξ) ?_
    simp only [mem_ofPred_eq]; have := l.isLt; dsimp [d] at this; omega
  have hΞ_mid_m : Measurable Ξ_mid := measurable_of_blockSigma hξ_meas hΞ_mid_blk
  have hΞ_gap1_blk : Measurable[blockSigma ξ {w : ℤ | u₀ ≤ w ∧ w < u}] Ξ_gap1 := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | u₀ ≤ w ∧ w < u}
    refine measurable_pi_iff.mpr fun l ↦ measurable_blockSigma_of_mem (Z := ξ) ?_
    simp only [mem_ofPred_eq]; have := l.isLt; dsimp [u₀]; omega
  have hΞ_gap2_blk : Measurable[blockSigma ξ {w : ℤ | v ≤ w ∧ w < v₀}] Ξ_gap2 := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | v ≤ w ∧ w < v₀}
    refine measurable_pi_iff.mpr fun l ↦ measurable_blockSigma_of_mem (Z := ξ) ?_
    simp only [mem_ofPred_eq]; have := l.isLt; dsimp [v₀]; omega
  have hΞ_fut_blk : Measurable[blockSigma ξ {w : ℤ | v₀ ≤ w}] Ξ_fut := by
    let _ : MeasurableSpace Ω := blockSigma ξ {w : ℤ | v₀ ≤ w}
    refine measurable_pi_iff.mpr fun j ↦ measurable_blockSigma_of_mem (Z := ξ) ?_
    simp only [mem_ofPred_eq]; omega
  have hΞ_fut_m : Measurable Ξ_fut := measurable_of_blockSigma hξ_meas hΞ_fut_blk
  let μ_fut : Measure (ℕ → F) := P.map Ξ_fut; let μ_mid : Measure (Fin d → F) := P.map Ξ_mid
  have := isProb_map (P := P) hΞ_fut_m; have := isProb_map (P := P) hΞ_mid_m
  have hae_A : ∀ᵐ ω ∂P, ((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA).indicator (1 : Ω → ℝ) ω =
      gA (X u ω, Ξ_mid ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_eq_iterStepFin hX_rec u k] with ω hω
    dsimp only [gA]; refine indicator_preimage_apply_of_eq SA ω (X u ω, Ξ_mid ω) ?_
    ext i; have hi := Finset.mem_Icc.mp (hA_sub i.property)
    have hik : u + ((i.val - u).toNat : ℤ) = i.val := by omega
    simpa only [ΨA, Ξ_mid, hik] using hω (i.val - u).toNat
  have hae_B : ∀ᵐ ω ∂P, ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB).indicator (1 : Ω → ℝ) ω =
      gB (U ω, X v₀ ω, Ξ_fut ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_eq_iterStepFin hX_rec v₀ k] with ω hω
    dsimp only [gB]; refine indicator_preimage_apply_of_eq SB ω (U ω, X v₀ ω, Ξ_fut ω) ?_
    ext i; by_cases hi : i.val ≤ u₀
    · simp only [ΨB, dite_eq_left hi, U]
    · have hge : v₀ ≤ i.val := (hB_sub i.property).resolve_left hi
      have hik : v₀ + ((i.val - v₀).toNat : ℤ) = i.val := by omega
      rw [← hik, hω (i.val - v₀).toNat]; simp only [ΨB, dite_eq_right hi, Ξ_fut]
  let gB_bar : (B_neg → E) × E → ℝ := fun p ↦ ∫ η, gB (p.1, p.2, η) ∂μ_fut
  have hgB_bar_m : Measurable gB_bar := measurable_integral_prod_snd μ_fut
    (hgBm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hgB_bar_bdd : ∀ p, |gB_bar p| ≤ 1 := fun p ↦
    abs_integral_prob_le_one μ_fut fun η ↦ hgB_bdd (p.1, p.2, η)
  let hB_past : (B_neg → E) → ℝ := fun u_p ↦ ∫ z, gB_bar (u_p, z) ∂π
  have hhB_past_m : Measurable hB_past := measurable_integral_prod_snd π hgB_bar_m
  have hhB_past_bdd : ∀ u_p, |hB_past u_p| ≤ 1 := fun u_p ↦
    abs_integral_prob_le_one π fun z ↦ hgB_bar_bdd (u_p, z)
  let gA_bar : E → ℝ := fun z ↦ ∫ η, gA (z, η) ∂μ_mid
  have hgA_bar_m : Measurable gA_bar := measurable_integral_prod_snd μ_mid hgAm
  have hgA_bar_bdd : ∀ z, |gA_bar z| ≤ 1 := fun z ↦
    abs_integral_prob_le_one μ_mid fun η ↦ hgA_bdd (z, η)
  have hU_lt_v : Measurable[blockSigma ξ {w : ℤ | w < v}] U :=
    hU_blk.mono (blockSigma_mono_lt (by dsimp [u₀]; omega)) le_rfl
  have hind_fut_all := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ici le_rfl)
    ((((hXc u).mono (blockSigma_mono_lt (by dsimp [v₀]; omega)) le_rfl).prodMk
      (hΞ_mid_blk.mono (blockSigma_mono fun _ hw ↦ by
        simp only [mem_ofPred_eq] at hw ⊢; dsimp [v₀]; omega) le_rfl)).prodMk
      ((hU_lt_v.mono (blockSigma_mono_lt (by dsimp [v₀]; omega)) le_rfl).prodMk (hXc v₀)))
    hΞ_fut_blk
  have hPEAB_eq : P.real (((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) ∩
      ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB)) =
      ∫ ω, gA (X u ω, Ξ_mid ω) * gB_bar (U ω, iterStepFin Φ h (X v ω) (Ξ_gap2 ω)) ∂P := by
    have hae_inter : (((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) ∩
        ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB)).indicator (1 : Ω → ℝ) =ᵐ[P]
        fun ω ↦ gA (X u ω, Ξ_mid ω) * gB (U ω, X v₀ ω, Ξ_fut ω) := by
      filter_upwards [hae_A, hae_B] with ω hAω hBω; rw [indicator_inter_one, hAω, hBω]
    rw [← integral_indicator_one (hEAm.inter hEBm), integral_congr_ae hae_inter]
    have h1 := integral_mul_snd_of_indepFun_bdd
      (((hX_meas u).prodMk hΞ_mid_m).prodMk (hUm.prodMk (hX_meas v₀)))
      hΞ_fut_m hind_fut_all (hgAm.comp measurable_fst) (fun q ↦ hgA_bdd q.1)
      (hgBm.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
      (fun _ ↦ hgB_bdd _)
    dsimp only [Function.comp_apply] at h1; rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_iterStepFin hX_rec v h] with ω hω; dsimp only [gB_bar, v₀]; rw [hω]
  have hind_fut_B := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ici le_rfl)
    ((hU_lt_v.mono (blockSigma_mono_lt (by dsimp [v₀]; omega)) le_rfl).prodMk (hXc v₀))
    hΞ_fut_blk
  have hPEB_eq : P.real ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB) =
      ∫ ω, gB_bar (U ω, iterStepFin Φ h (X v ω) (Ξ_gap2 ω)) ∂P := by
    rw [← integral_indicator_one hEBm, integral_congr_ae hae_B]
    have h1 := integral_mul_snd_of_indepFun_bdd (hUm.prodMk (hX_meas v₀)) hΞ_fut_m hind_fut_B
      (measurable_const (a := (1 : ℝ))) (fun _ ↦ by norm_num)
      (hgBm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) (fun _ ↦ hgB_bdd _)
    dsimp only [Function.comp_apply] at h1; simp only [one_mul] at h1; rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_iterStepFin hX_rec v h] with ω hω; dsimp only [gB_bar, v₀]; rw [hω]
  have hind_gap2_1 := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico v v₀)
    (((((hXc u).mono (blockSigma_mono_lt huv) le_rfl).prodMk
      (hΞ_mid_blk.mono (blockSigma_mono fun _ hw ↦ by
        simp only [mem_ofPred_eq] at hw ⊢; omega) le_rfl)).prodMk hU_lt_v).prodMk
      (hXc v)) hΞ_gap2_blk
  let H₁ : ((E × (Fin d → F)) × (B_neg → E)) × E → ℝ := fun p ↦ gA p.1.1 * gB_bar (p.1.2, p.2)
  have hH₁m : Measurable H₁ := (hgAm.comp (measurable_fst.comp measurable_fst)).mul
    (hgB_bar_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hstep1 := abs_integral_iterStepFin_sub_le hΦ hξ_meas hξ_ind hξ_id
    (((hX_meas u).prodMk hΞ_mid_m).prodMk hUm)
    (hX_meas v) (hX_stat v).map_eq v h hind_gap2_1 hW hWπ hWC hρ0 (hpt h) hH₁m
    fun p ↦ abs_mul_le_one (hgA_bdd _) (hgB_bar_bdd _)
  rw [show (∫ ω, H₁ (((X u ω, Ξ_mid ω), U ω), iterStepFin Φ h (X v ω) (Ξ_gap2 ω)) ∂P) =
      P.real (((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) ∩ ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB)) from
        hPEAB_eq.symm,
    show (∫ ω, (∫ z, H₁ (((X u ω, Ξ_mid ω), U ω), z) ∂π) ∂P) =
      ∫ ω, gA (X u ω, Ξ_mid ω) * hB_past (U ω) ∂P from
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only [H₁, hB_past]; rw [integral_const_mul])] at hstep1
  have hind_gap2_2 := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico v v₀)
    (hU_lt_v.prodMk (hXc v)) hΞ_gap2_blk
  have hstep2 := abs_integral_iterStepFin_sub_le hΦ hξ_meas hξ_ind hξ_id hUm (hX_meas v)
    (hX_stat v).map_eq v h hind_gap2_2 hW hWπ hWC hρ0 (hpt h) hgB_bar_m hgB_bar_bdd
  rw [← hPEB_eq] at hstep2
  have hind_mid := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico u v)
    ((hU_blk.mono (blockSigma_mono_lt (by dsimp [u₀]; omega)) le_rfl).prodMk (hXc u)) hΞ_mid_blk
  have hind_mid_A := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico u v)
    (hXc u) hΞ_mid_blk
  have hPEA_eq : P.real ((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) = ∫ z, gA_bar z ∂π := by
    rw [← integral_indicator_one hEAm, integral_congr_ae hae_A,
      integral_prod_of_indepFun_bdd (hX_meas u) hΞ_mid_m hind_mid_A hgAm hgA_bdd,
      (hX_stat u).map_eq]
  have hmid_eq : (∫ ω, gA (X u ω, Ξ_mid ω) * hB_past (U ω) ∂P) =
      ∫ ω, gA_bar (iterStepFin Φ h (X u₀ ω) (Ξ_gap1 ω)) * hB_past (U ω) ∂P := by
    simp_rw [mul_comm (gA _) (hB_past _)]
    have h1 := integral_mul_snd_of_indepFun_bdd (hUm.prodMk (hX_meas u)) hΞ_mid_m hind_mid
      (hhB_past_m.comp measurable_fst) (fun q ↦ hhB_past_bdd q.1)
      (hgAm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (fun _ ↦ hgA_bdd _)
    dsimp only [Function.comp_apply] at h1; rw [h1]
    have hu_eq : u₀ + (h : ℤ) = u := by dsimp [u₀]; omega
    refine integral_congr_ae ?_
    filter_upwards [hu_eq ▸ ae_eq_iterStepFin hX_rec u₀ h] with ω hω
    dsimp only [gA_bar]; rw [hω, mul_comm]
  have hind_gap1 := indepFun_of_blockSigma_disjoint hξ_meas hξ_ind (disjoint_Iio_Ico u₀ u)
    (hU_blk.prodMk (hXc u₀)) hΞ_gap1_blk
  let H₃ : (B_neg → E) × E → ℝ := fun p ↦ gA_bar p.2 * hB_past p.1
  have hH₃m : Measurable H₃ := (hgA_bar_m.comp measurable_snd).mul (hhB_past_m.comp measurable_fst)
  have hstep3 := abs_integral_iterStepFin_sub_le hΦ hξ_meas hξ_ind hξ_id hUm (hX_meas u₀)
    (hX_stat u₀).map_eq u₀ h hind_gap1 hW hWπ hWC hρ0 (hpt h) hH₃m
    fun p ↦ abs_mul_le_one (hgA_bar_bdd _) (hhB_past_bdd _)
  have hstep3_rhs : (∫ ω, (∫ z, H₃ (U ω, z) ∂π) ∂P) =
      P.real ((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) * ∫ ω, hB_past (U ω) ∂P := by
    have h1 : ∀ u_p, (∫ z, H₃ (u_p, z) ∂π) = (∫ z, gA_bar z ∂π) * hB_past u_p := fun u_p ↦ by
      dsimp only [H₃]; exact integral_mul_const _ _
    simp_rw [h1, integral_const_mul, ← hPEA_eq]
  rw [show (∫ ω, H₃ (U ω, iterStepFin Φ h (X u₀ ω) (Ξ_gap1 ω)) ∂P) =
      ∫ ω, gA (X u ω, Ξ_mid ω) * hB_past (U ω) ∂P from hmid_eq.symm,
    hstep3_rhs] at hstep3
  set pAB := P.real (((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA) ∩ ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB))
  set pA := P.real ((fun ω (i : A) ↦ X i.val ω) ⁻¹' SA)
  set pB := P.real ((fun ω (i : B) ↦ X i.val ω) ⁻¹' SB)
  set mAB := ∫ ω, gA (X u ω, Ξ_mid ω) * hB_past (U ω) ∂P
  set mB := ∫ ω, hB_past (U ω) ∂P
  have hpA1 : pA ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hmul2 : |pA * mB - pA * pB| ≤ C * ρ ^ h := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm]
    have hCr : 0 ≤ C * ρ ^ h := le_trans (abs_nonneg _) hstep2
    exact (mul_le_mul hpA1 hstep2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have htri1 : |pAB - pA * pB| ≤ |pAB - mAB| + |mAB - pA * mB| + |pA * mB - pA * pB| := by
    have hsplit : pAB - pA * pB = (pAB - mAB) + (mAB - pA * mB) + (pA * mB - pA * pB) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith

/-- Master geometric strong mixing theorem for two-sided stationary causal random-iteration Markov
chains: if an `L`-step iterate `(randomIterKernel Φ (P.map (ξ 0))) ^ L` (`1 ≤ L`) satisfies
Foster–Lyapunov geometric drift and small-set minorization with `V ∈ L^1(P.map (X 0))`, then
`(X_v)_{v ∈ ℤ}` satisfies both past-vs-future and interval-vs-complement geometric $\alpha$-mixing
with explicit rate `ρ ∈ (0, 1)`. -/
theorem exists_geometric_alphaMixing_of_causal_pow_drift_minorization {P : Measure Ω}
    {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ)) {ξ : ℤ → Ω → F}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) {X : ℤ → Ω → E}
    (hX_caus : ∀ v : ℤ, Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance] (X v))
    (hX_rec : ∀ v : ℤ, X (v + 1) =ᵐ[P] fun ω ↦ Φ (X v ω) (ξ v ω))
    (hX_stat : ∀ v : ℤ, IdentDistrib (X v) (X 0) P P)
    {L : ℕ} (hL : 1 ≤ L) {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hVπ : Integrable V (P.map (X 0)))
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (((randomIterKernel Φ (P.map (ξ 0))) ^ L) x) ∧
      ∫ y, V y ∂(((randomIterKernel Φ (P.map (ξ 0))) ^ L) x) ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R →
      ENNReal.ofReal α • ν ≤ ((randomIterKernel Φ (P.map (ξ 0))) ^ L) x) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ h : ℕ, processAlphaMixing X P h ≤ C * ρ ^ h) ∧
      (∀ u v : ℤ, u ≤ v → ∀ h : ℕ, 1 ≤ h → ∀ A B : Set ℤ,
        A ⊆ (Finset.Icc u v : Set ℤ) → B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k} →
        alphaMixing (⨆ k ∈ A, MeasurableSpace.comap (X k) inferInstance)
          (⨆ k ∈ B, MeasurableSpace.comap (X k) inferInstance) P ≤ C * ρ ^ h) := by
  have := hξ_ind.isProbabilityMeasure
  have := isProb_map (P := P) (measurable_of_causal hξ_meas hX_caus 0)
  have := isProb_map (P := P) (hξ_meas 0)
  have := isMarkovKernel_randomIterKernel hΦ (P.map (ξ 0))
  obtain ⟨W, hWm, _hW0, hWπ, hWpos, ρ, hρ, hpt⟩ :=
    exists_pointwise_pow_contraction_of_pow_drift_minorization hL hV hV0 hγ0 hγ1 hK0 hR hα0
      hdrift hmin (invariant_randomIterKernel_of_causal hΦ hξ_meas hξ_ind hX_caus hX_rec hX_stat)
      hVπ
  set C₀ : ℝ := ∫ x, W x ∂(P.map (X 0))
  refine ⟨3 * C₀, by linarith, ρ, hρ, fun h ↦ ?_, fun u v huv h hh A B hA hB ↦ ?_⟩
  · have h1 := processAlphaMixing_le_of_causal_l1_contraction hΦ hξ_meas hξ_ind hξ_id
      hX_caus hX_rec hX_stat
      (fun n φ hφ hbdd ↦ integral_abs_sub_le_of_pointwise _ _ hWπ hφ (hpt n φ hφ hbdd)) h
    have hr0 : 0 ≤ ρ ^ h := pow_nonneg hρ.1.le h
    nlinarith
  · exact alphaMixing_interval_compl_le_of_causal_pointwise_contraction hΦ hξ_meas hξ_ind hξ_id
      hX_caus hX_rec hX_stat hWm hWπ le_rfl hρ.1.le hpt huv hh hA hB

end CausalProcessLemmas
end CausalIterationMixing
end ProbabilityTheory
