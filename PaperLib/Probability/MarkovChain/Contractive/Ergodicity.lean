/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Space
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Kernel.Randomization

/-!
# Geometric Ergodicity of Contractive Additive-Noise Markov Chains

This module develops existence, uniqueness, weak convergence from arbitrary initial distributions,
and geometric convergence in `p`-Wasserstein distance (`1 ≤ p < ∞`) for contractive Markov
kernels and additive-noise iterated random functions `X_{t+1} = \Delta(X_t) + Z_t` on Polish and
separable Banach spaces.

## Main declarations

- `ProbabilityTheory.Kernel.additiveNoiseKernel`: the Markov transition kernel
  `x ↦ \nu.\mathrm{map} (fun z ↦ \Delta x + z)` for a measurable update map `\Delta` and
  noise distribution `\nu`.
- `ProbabilityTheory.Kernel.wassersteinEDist_additiveNoiseKernel_le`: pointwise
  Wasserstein-Lipschitz bound for `additiveNoiseKernel` when `\Delta` is `LipschitzWith \alpha`.
- `ProbabilityTheory.Kernel.additiveNoiseChain`,
  `ProbabilityTheory.Kernel.hasLaw_additiveNoiseChain_markovChainLaw`, and
  `ProbabilityTheory.Kernel.hasLaw_additiveNoiseChain_eval`: time-homogeneous Markov path law
  and `t`-step marginal laws for additive-noise recursions `X_{t+1} = \Delta(X_t) + Z_t`.
- `ProbabilityTheory.Kernel.stationaryMeasure`: the unique invariant probability measure in
  `TauCeti.WassersteinSpace p X` of a Wasserstein-contractive Markov kernel `\kappa` (`\alpha < 1`)
  admitting a finite `p`-moment anchor.
- `ProbabilityTheory.Kernel.stationaryMeasure_invariant` and
  `ProbabilityTheory.Kernel.stationaryMeasure_unique`: invariance and global uniqueness among all
  invariant probability measures (without prior moment restrictions).
- `ProbabilityTheory.Kernel.tendsto_kernelPow_comp_wassersteinSpace` and
  `ProbabilityTheory.Kernel.tendsto_kernelPow_comp_probabilityMeasure`: geometric `W_p` convergence
  from finite-moment laws and weak convergence from every initial probability measure.
- `ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure`,
  `ProbabilityTheory.Kernel.stationaryAdditiveNoiseMeasure_unique`, and
  `ProbabilityTheory.Kernel.tendsto_additiveNoise_wassersteinSpace`: specializations to
  contractive additive-noise dynamics on a separable Banach space.

## References

* Mostafa Haghir Chehreghani, *Persistent Gaussian Perturbations Prevent Oversmoothing in
  Recurrent Graph Neural Networks*, arXiv:2607.28185 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

section AdditiveKernel

variable {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The Markov kernel associated with an additive-noise step `x ↦ \Delta(x) + Z`, sending
`x : E` to the pushforward `\nu.\mathrm{map} (fun z ↦ \Delta x + z)`. -/
noncomputable def additiveNoiseKernel (Δ : E → E) (hΔ : Measurable Δ) (ν : Measure E)
    [SFinite ν] :
    Kernel E E where
  toFun x := ν.map (fun z ↦ Δ x + z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hadd : Measurable fun p : E × E ↦ Δ p.1 + p.2 :=
      measurable_add.comp (hΔ.comp measurable_fst |>.prodMk measurable_snd)
    have hind : Measurable fun p : E × E ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Δ p.1 + p.2) :=
      (measurable_const.indicator hs).comp hadd
    have heq : (fun x ↦ (ν.map fun z ↦ Δ x + z) s) =
        fun x ↦ ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Δ x + z) ∂ν := by
      ext x
      have hmz : Measurable (fun z : E ↦ Δ x + z) := measurable_const.add measurable_id
      rw [Measure.map_apply hmz hs, ← lintegral_indicator_one (hmz hs)]
      rfl
    rw [heq]
    exact hind.lintegral_prod_right'

/-- Definitional unfolding of `ProbabilityTheory.Kernel.additiveNoiseKernel`. -/
lemma additiveNoiseKernel_def (Δ : E → E) (hΔ : Measurable Δ) (ν : Measure E) [SFinite ν] :
    additiveNoiseKernel Δ hΔ ν =
      { toFun := fun x ↦ ν.map (fun z ↦ Δ x + z),
        measurable' := (additiveNoiseKernel Δ hΔ ν).measurable } := rfl

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.additiveNoiseKernel`. -/
@[simp, grind =]
theorem additiveNoiseKernel_apply (Δ : E → E) (hΔ : Measurable Δ) (ν : Measure E) [SFinite ν]
    (x : E) :
    additiveNoiseKernel Δ hΔ ν x = ν.map (fun z ↦ Δ x + z) := rfl

instance instIsMarkovKernelAdditiveNoiseKernel (Δ : E → E) (hΔ : Measurable Δ) (ν : Measure E)
    [IsProbabilityMeasure ν] : IsMarkovKernel (additiveNoiseKernel Δ hΔ ν) where
  isProbabilityMeasure _ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.add measurable_id).aemeasurable).2 inferInstance

end AdditiveKernel

section AdditiveChain

/-- Trajectory generated by the additive-noise recursion `X 0 = X₀` and
`X (t + 1) = \Delta (X t) + Z t`. -/
def additiveNoiseChain {E Ω : Type*} [Add E] (Δ : E → E) (X₀ : Ω → E) (Z : ℕ → Ω → E) :
    ℕ → Ω → E
  | 0, ω => X₀ ω
  | t + 1, ω => Δ (additiveNoiseChain Δ X₀ Z t ω) + Z t ω

@[simp]
theorem additiveNoiseChain_zero {E Ω : Type*} [Add E] (Δ : E → E) (X₀ : Ω → E)
    (Z : ℕ → Ω → E) (ω : Ω) :
    additiveNoiseChain Δ X₀ Z 0 ω = X₀ ω := rfl

@[simp]
theorem additiveNoiseChain_succ {E Ω : Type*} [Add E] (Δ : E → E) (X₀ : Ω → E)
    (Z : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    additiveNoiseChain Δ X₀ Z (t + 1) ω = Δ (additiveNoiseChain Δ X₀ Z t ω) + Z t ω := rfl

private def evalAdditivePrefix {E : Type*} [Add E] (Δ : E → E) :
    (n : ℕ) → E × (Fin n → E) → (Fin (n + 1) → E)
  | 0, (x₀, _) => fun _ ↦ x₀
  | n + 1, (x₀, z) =>
      let prev := evalAdditivePrefix Δ n (x₀, fun i ↦ z i.castSucc)
      Fin.snoc prev (Δ (prev (Fin.last n)) + z (Fin.last n))

private lemma measurable_evalAdditivePrefix {E : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (Δ : E → E) (hΔ : Measurable Δ) (n : ℕ) :
    Measurable (evalAdditivePrefix Δ n) := by
  induction n with
  | zero =>
    exact measurable_pi_iff.mpr fun _ ↦ measurable_fst
  | succ n ih =>
    have hprev : Measurable (fun p : E × (Fin (n + 1) → E) ↦
        evalAdditivePrefix Δ n (p.1, fun i ↦ p.2 i.castSucc)) := by
      refine ih.comp (measurable_fst.prodMk ?_)
      exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
    have hlast : Measurable (fun p : E × (Fin (n + 1) → E) ↦
        Δ (evalAdditivePrefix Δ n (p.1, fun i ↦ p.2 i.castSucc) (Fin.last n)) +
          p.2 (Fin.last n)) :=
      (hΔ.comp ((measurable_pi_apply (Fin.last n)).comp hprev)).add
        ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ fun j ↦ ?_)
    · simpa only [evalAdditivePrefix, Fin.snoc_last] using hlast
    · simp only [evalAdditivePrefix, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp hprev

private lemma additiveNoiseChain_prefix_eq {E Ω : Type*} [Add E] (Δ : E → E)
    (X₀ : Ω → E) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    (fun i : Fin (n + 1) ↦ additiveNoiseChain Δ X₀ Z i ω) =
      evalAdditivePrefix Δ n (X₀ ω, fun i : Fin n ↦ Z i ω) := by
  induction n with
  | zero =>
    ext i
    simp [Fin.fin_one_eq_zero i, evalAdditivePrefix]
  | succ n ih =>
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hlast : additiveNoiseChain Δ X₀ Z n ω =
          evalAdditivePrefix Δ n (X₀ ω, fun k : Fin n ↦ Z k ω) (Fin.last n) :=
        congr_fun ih (Fin.last n)
      simp only [Fin.val_last, additiveNoiseChain_succ, evalAdditivePrefix, Fin.snoc_last,
        Fin.val_castSucc]
      rw [hlast]
    · have hj : additiveNoiseChain Δ X₀ Z j ω =
          evalAdditivePrefix Δ n (X₀ ω, fun k : Fin n ↦ Z k ω) j :=
        congr_fun ih j
      simp only [Fin.val_castSucc, evalAdditivePrefix, Fin.snoc_castSucc]
      exact hj

/-- Every coordinate of `additiveNoiseChain` is measurable when `X₀`, `\Delta`, and `Z` are
measurable. -/
theorem measurable_additiveNoiseChain {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (Δ : E → E) (hΔ : Measurable Δ) {Ω : Type*} [MeasurableSpace Ω]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {Z : ℕ → Ω → E} (hZ : ∀ t, Measurable (Z t)) (t : ℕ) :
    Measurable (additiveNoiseChain Δ X₀ Z t) := by
  induction t with
  | zero => exact hX₀
  | succ t ih => exact (hΔ.comp ih).add (hZ t)

private lemma indepFun_init_and_prefix_noise {E : Type*} [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {PΩ : Measure Ω} [IsProbabilityMeasure PΩ]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {Z : ℕ → Ω → E} (hZ : ∀ t, Measurable (Z t))
    (hIndepZ : ProbabilityTheory.iIndepFun Z PΩ)
    (hIndep₀ : ProbabilityTheory.IndepFun X₀ (fun ω t ↦ Z t ω) PΩ) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω ↦ (X₀ ω, fun i : Fin n ↦ Z i ω)) (Z n) PΩ := by
  classical
  let W : Option (Fin (n + 1)) → Ω → E := Option.rec X₀ (fun k ω ↦ Z k ω)
  have hW : ∀ i, Measurable (W i) := Option.rec hX₀ (fun k ↦ hZ k)
  have hprob : ∀ i, IsProbabilityMeasure (PΩ.map (W i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hW i).aemeasurable).2 inferInstance
  have : ∀ i, SigmaFinite (PΩ.map (W i)) := fun i ↦ by
    have := hprob i
    infer_instance
  have hpi : PΩ.map (fun ω i ↦ W i ω) = Measure.pi (fun i ↦ PΩ.map (W i)) := by
    refine (Measure.pi_eq (μ := fun i ↦ PΩ.map (W i)) fun s hs ↦ ?_).symm
    let A : Set (Fin (n + 1) → E) := Set.univ.pi (fun k ↦ s (some k))
    have hA : MeasurableSet A := MeasurableSet.univ_pi fun k ↦ hs (some k)
    have hpre : (fun ω i ↦ W i ω) ⁻¹' (Set.univ.pi s) =
        X₀ ⁻¹' (s none) ∩ (fun ω (k : Fin (n + 1)) ↦ Z k ω) ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_inter_iff,
        A, W]
      constructor
      · intro h
        exact ⟨h none, fun k ↦ h (some k)⟩
      · rintro ⟨h0, hk⟩ (rfl | k)
        · exact h0
        · exact hk k
    have hIndepPair :
        ProbabilityTheory.IndepFun X₀ (fun ω (k : Fin (n + 1)) ↦ Z k ω) PΩ :=
      hIndep₀.comp measurable_id
        (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ measurable_pi_apply (k : ℕ))
    rw [Measure.map_apply (measurable_pi_iff.mpr hW) (.univ_pi hs), hpre,
      hIndepPair.measure_inter_preimage_eq_mul (s none) A (hs none) hA]
    have hpreZ : (fun ω (k : Fin (n + 1)) ↦ Z k ω) ⁻¹' A =
        ⋂ k : Fin (n + 1), Z k ⁻¹' s (some k) := by
      ext ω
      simp [A]
    have hZfin : ProbabilityTheory.iIndepFun (fun (k : Fin (n + 1)) ω ↦ Z k ω) PΩ :=
      hIndepZ.precomp (g := Fin.val) Fin.val_injective
    rw [hpreZ, hZfin.meas_iInter (fun k ↦ ⟨s (some k), hs (some k), rfl⟩),
      ← Measure.map_apply hX₀ (hs none), Fintype.prod_option]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply (hZ k) (hs (some k))).symm
  have hIndepW : ProbabilityTheory.iIndepFun W PΩ :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hW i).aemeasurable)).2 hpi
  let S : Finset (Option (Fin (n + 1))) :=
    insert none (Finset.univ.image fun i : Fin n ↦ some i.castSucc)
  let T : Finset (Option (Fin (n + 1))) := {some (Fin.last n)}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      Option.some.injEq]
    refine ⟨by simp, ?_⟩
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  let φ : (S → E) → E × (Fin n → E) :=
    fun u ↦ (u ⟨none, Finset.mem_insert_self _ _⟩,
      fun i ↦ u ⟨some i.castSucc, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
  let ψ : (T → E) → E := fun v ↦ v ⟨some (Fin.last n), Finset.mem_singleton_self _⟩
  have hφ : Measurable φ :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := measurable_pi_apply _
  convert (hIndepW.indepFun_finset S T hST hW).comp hφ hψ <;> rfl

/-- The additive-noise recursion `X_{t+1} = \Delta(X_t) + Z_t`, driven by an i.i.d. noise sequence
`(Z_t)_{t \ge 0}` with common law `\nu` independent of the initial state `X₀`, has path law
`TauCeti.Probability.markovChainLaw (P\Omega.\mathrm{map} X₀)`
`(additiveNoiseKernel \Delta h\Delta \nu)`. -/
theorem hasLaw_additiveNoiseChain_markovChainLaw {E : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (Δ : E → E) (hΔ : Measurable Δ) {Ω : Type*} [MeasurableSpace Ω]
    (PΩ : Measure Ω) [IsProbabilityMeasure PΩ] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {Z : ℕ → Ω → E} (hZ : ∀ t, Measurable (Z t)) (hIndepZ : ProbabilityTheory.iIndepFun Z PΩ)
    (hIndep₀ : ProbabilityTheory.IndepFun X₀ (fun ω t ↦ Z t ω) PΩ)
    {ν : Measure E} [IsProbabilityMeasure ν] (hLawZ : ∀ t, HasLaw (Z t) ν PΩ) :
    HasLaw (fun ω t ↦ additiveNoiseChain Δ X₀ Z t ω)
      (TauCeti.Probability.markovChainLaw (PΩ.map X₀) (additiveNoiseKernel Δ hΔ ν)) PΩ := by
  have hX : ∀ t, AEMeasurable (additiveNoiseChain Δ X₀ Z t) PΩ :=
    fun t ↦ (measurable_additiveNoiseChain Δ hΔ hX₀ hZ t).aemeasurable
  refine (TauCeti.Probability.hasLaw_markovChainLaw_iff (PΩ.map X₀)
    (additiveNoiseKernel Δ hΔ ν) hX).2 ⟨rfl, fun n ↦ ?_⟩
  let prefixX : Ω → Fin (n + 1) → E := fun ω i ↦ additiveNoiseChain Δ X₀ Z i ω
  have hPrefixEq : prefixX = evalAdditivePrefix Δ n ∘ fun ω ↦ (X₀ ω, fun i : Fin n ↦ Z i ω) :=
    funext fun ω ↦ additiveNoiseChain_prefix_eq Δ X₀ Z n ω
  have hPrefixMeas : Measurable prefixX :=
    measurable_pi_iff.mpr fun i ↦ measurable_additiveNoiseChain Δ hΔ hX₀ hZ i
  have hIndepStep : ProbabilityTheory.IndepFun prefixX (Z n) PΩ := by
    rw [hPrefixEq]
    exact (indepFun_init_and_prefix_noise hX₀ hZ hIndepZ hIndep₀ n).comp
      (measurable_evalAdditivePrefix Δ hΔ n) measurable_id
  let η : Kernel (Fin (n + 1) → E) E :=
    (additiveNoiseKernel Δ hΔ ν).comap (fun w : Fin (n + 1) → E ↦ w (Fin.last n))
      (measurable_pi_apply (Fin.last n))
  let step : (Fin (n + 1) → E) → E → E := fun w z ↦ Δ (w (Fin.last n)) + z
  have hStepMeas : Measurable (Function.uncurry step) :=
    (hΔ.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).add measurable_snd
  have hStepMap : ∀ w : Fin (n + 1) → E, ν.map (step w) = η w := fun w ↦ by
    rw [Kernel.comap_apply, additiveNoiseKernel_apply]
  have hProd := ProbabilityTheory.IndepFun.map_prodMk_eq_compProd_of_map hIndepStep
    hPrefixMeas.aemeasurable (hLawZ n) η step hStepMeas hStepMap
  simpa [prefixX, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def, η, step]
    using hProd

/-- Time-`t` marginal distribution of `additiveNoiseChain`: `X_t` has law
`((additiveNoiseKernel \Delta h\Delta \nu ^ t) ∘ₘ (P\Omega.\mathrm{map} X₀))`. -/
theorem hasLaw_additiveNoiseChain_eval {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (Δ : E → E) (hΔ : Measurable Δ) {Ω : Type*} [MeasurableSpace Ω]
    (PΩ : Measure Ω) [IsProbabilityMeasure PΩ] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {Z : ℕ → Ω → E} (hZ : ∀ t, Measurable (Z t)) (hIndepZ : ProbabilityTheory.iIndepFun Z PΩ)
    (hIndep₀ : ProbabilityTheory.IndepFun X₀ (fun ω t ↦ Z t ω) PΩ)
    {ν : Measure E} [IsProbabilityMeasure ν] (hLawZ : ∀ t, HasLaw (Z t) ν PΩ) (t : ℕ) :
    HasLaw (additiveNoiseChain Δ X₀ Z t)
      (((additiveNoiseKernel Δ hΔ ν ^ t : Kernel E E)) ∘ₘ (PΩ.map X₀)) PΩ :=
  (hasLaw_additiveNoiseChain_markovChainLaw Δ hΔ PΩ hX₀ hZ hIndepZ
    hIndep₀ hLawZ).eval_markovChainLaw (PΩ.map X₀) (additiveNoiseKernel Δ hΔ ν) t

end AdditiveChain

section AdditiveWasserstein

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- If `\Delta : E → E` is `L`-Lipschitz, then `additiveNoiseKernel \Delta h\Delta \nu` is
pointwise `L`-Lipschitz in `p`-Wasserstein extended distance for every `1 ≤ p`. -/
theorem wassersteinEDist_additiveNoiseKernel_le {p : ℝ≥0∞} {Δ : E → E} (hΔ : Measurable Δ)
    {L : ℝ≥0} (hLip : LipschitzWith L Δ) (ν : Measure E) [IsProbabilityMeasure ν] (x y : E) :
    TauCeti.wassersteinEDist p
        (additiveNoiseKernel Δ hΔ ν x) (additiveNoiseKernel Δ hΔ ν y) ≤
      (L : ℝ≥0∞) * edist x y := by
  let f : E → E × E := fun z ↦ (Δ x + z, Δ y + z)
  have hf : Measurable f :=
    (measurable_const.add measurable_id).prodMk (measurable_const.add measurable_id)
  have hfst : (ν.map f).map Prod.fst = additiveNoiseKernel Δ hΔ ν x := by
    rw [Measure.map_map measurable_fst hf, additiveNoiseKernel_apply]
    rfl
  have hsnd : (ν.map f).map Prod.snd = additiveNoiseKernel Δ hΔ ν y := by
    rw [Measure.map_map measurable_snd hf, additiveNoiseKernel_apply]
    rfl
  have hcoup : TauCeti.IsCoupling (ν.map f)
      (additiveNoiseKernel Δ hΔ ν x) (additiveNoiseKernel Δ hΔ ν y) :=
    ⟨hfst, hsnd⟩
  refine (TauCeti.wassersteinEDist_le hcoup p).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hf.aemeasurable]
  have hbound : ∀ z : E, ‖((fun q : E × E ↦ edist q.1 q.2) ∘ f) z‖ₑ ≤
      ‖(fun _ : E ↦ (L : ℝ≥0∞) * edist x y) z‖ₑ := fun z ↦ by
    change edist (Δ x + z) (Δ y + z) ≤ (L : ℝ≥0∞) * edist x y
    rw [edist_add_right]
    exact hLip x y
  refine (eLpNorm_mono_eNorm_ae
    (measurable_edist.comp hf).aestronglyMeasurable
    (ae_of_all ν hbound)).trans ?_
  by_cases hp0 : p = 0
  · subst hp0
    rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact zero_le
  · rw [eLpNorm_const ((L : ℝ≥0∞) * edist x y) hp0 (NeZero.ne ν)]
    simp

/-- If `\Delta : E → E` is measurable and `\nu` has finite `p`-moment, then
`additiveNoiseKernel \Delta h\Delta \nu x` has finite `p`-moment for every `x : E`. -/
theorem hasFiniteMoment_additiveNoiseKernel {p : ℝ≥0∞} {Δ : E → E} (hΔ : Measurable Δ)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment p ν) (x : E) :
    TauCeti.HasFiniteMoment p (additiveNoiseKernel Δ hΔ ν x) := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := Δ x)
    measurable_edist_right.aestronglyMeasurable, additiveNoiseKernel_apply]
  have hmem : MemLp (fun z : E ↦ edist (0 : E) z) p ν :=
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
      measurable_edist_right.aestronglyMeasurable).mp hν
  refine (memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    (measurable_const.add measurable_id).aemeasurable).mpr ?_
  refine hmem.congr_eNorm (measurable_edist_right.comp
    (measurable_const.add measurable_id)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simp [edist_dist, dist_eq_norm]

end AdditiveWasserstein

section ContractiveErgodicity

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma hasFiniteMoment_kernelPow_comp (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {L : ℝ≥0}
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ L * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀))
    {ν₀ : Measure X} [IsProbabilityMeasure ν₀] (hν₀ : TauCeti.HasFiniteMoment p ν₀) (t : ℕ) :
    TauCeti.HasFiniteMoment p (((κ ^ t : Kernel X X)) ∘ₘ ν₀) := by
  obtain ⟨x₀, hx₀⟩ := hκ₀
  induction t with
  | zero =>
    rw [pow_zero]
    change TauCeti.HasFiniteMoment p (Kernel.id ∘ₘ ν₀)
    simpa [Measure.id_comp] using hν₀
  | succ t ih =>
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    have : IsProbabilityMeasure (((κ ^ t : Kernel X X)) ∘ₘ ν₀) := inferInstance
    exact ih.comp_kernel hp1 (.of_forall (hκ x₀)) hx₀

private lemma wassersteinEDist_kernelPow_le (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {L : ℝ≥0}
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ L * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) (t : ℕ) (x y : X) :
    TauCeti.wassersteinEDist p ((κ ^ t : Kernel X X) x) ((κ ^ t : Kernel X X) y) ≤
      (L : ℝ≥0∞) ^ t * edist x y := by
  induction t with
  | zero =>
    rw [pow_zero]
    change TauCeti.wassersteinEDist p
      ((Kernel.id : Kernel X X) x) ((Kernel.id : Kernel X X) y) ≤ _
    rw [Kernel.id_apply, Kernel.id_apply,
      TauCeti.wassersteinEDist_dirac_dirac (zero_lt_one.trans_le hp1).ne']
    simp
  | succ t ih =>
    have hpow : ∀ z : X,
        ((κ ^ (t + 1) : Kernel X X)) z = κ ∘ₘ ((κ ^ t : Kernel X X) z) := fun z ↦ by
      rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]
    have hmx : TauCeti.HasFiniteMoment p (κ ∘ₘ ((κ ^ t : Kernel X X) x)) := by
      rw [← hpow x, ← Measure.dirac_bind (Kernel.measurable (κ ^ (t + 1))) x]
      exact hasFiniteMoment_kernelPow_comp κ hp1 hκ hκ₀
        (TauCeti.hasFiniteMoment_dirac p x) (t + 1)
    have hmy : TauCeti.HasFiniteMoment p (κ ∘ₘ ((κ ^ t : Kernel X X) y)) := by
      rw [← hpow y, ← Measure.dirac_bind (Kernel.measurable (κ ^ (t + 1))) y]
      exact hasFiniteMoment_kernelPow_comp κ hp1 hκ hκ₀
        (TauCeti.hasFiniteMoment_dirac p y) (t + 1)
    rw [hpow x, hpow y]
    have hprobx : IsProbabilityMeasure ((κ ^ t : Kernel X X) x) :=
      IsMarkovKernel.isProbabilityMeasure x
    have hproby : IsProbabilityMeasure ((κ ^ t : Kernel X X) y) :=
      IsMarkovKernel.isProbabilityMeasure y
    refine (TauCeti.wassersteinEDist_comp_le_mul hp1 hp hmx hmy hκ).trans ?_
    calc (L : ℝ≥0∞) * TauCeti.wassersteinEDist p ((κ ^ t : Kernel X X) x)
            ((κ ^ t : Kernel X X) y)
        ≤ (L : ℝ≥0∞) * ((L : ℝ≥0∞) ^ t * edist x y) := mul_le_mul_right ih _
      _ = (L : ℝ≥0∞) ^ (t + 1) * edist x y := by
        rw [_root_.pow_succ', mul_assoc]

/-- One-step Wasserstein-space Markov transition operator `ν₀ ↦ ν₀.comp κ`. -/
noncomputable def stepOperator (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℝ≥0}
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ L * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) :
    TauCeti.WassersteinSpace p X → TauCeti.WassersteinSpace p X :=
  fun ν₀ ↦ ν₀.comp κ hκ hκ₀

@[simp]
theorem toMeasure_iterate_stepOperator (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℝ≥0}
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ L * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀))
    (ν₀ : TauCeti.WassersteinSpace p X) (t : ℕ) :
    (((stepOperator κ hκ hκ₀)^[t] ν₀ : ProbabilityMeasure X) : Measure X) =
      ((κ ^ t : Kernel X X)) ∘ₘ ((ν₀ : ProbabilityMeasure X) : Measure X) := by
  induction t with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    change _ = Kernel.id ∘ₘ _
    rw [Measure.id_comp]
  | succ t ih =>
    rw [Function.iterate_succ_apply', stepOperator, TauCeti.WassersteinSpace.toMeasure_comp, ih,
      add_comm, Kernel.pow_add, pow_one, Measure.comp_assoc]

/-- `stepOperator κ hκ hκ₀` is a strict contraction (`ContractingWith α`) on
`TauCeti.WassersteinSpace p X`. -/
theorem contractingWith_stepOperator (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) :
    ContractingWith α (stepOperator κ hκ hκ₀) :=
  ⟨hα, TauCeti.WassersteinSpace.lipschitzWith_comp hp hκ hκ₀⟩

/-- The unique stationary distribution in `TauCeti.WassersteinSpace p X` of a
Wasserstein-contractive Markov kernel `\kappa` (`\alpha < 1`, `1 ≤ p < ∞`) with a finite
`p`-moment anchor. -/
noncomputable def stationaryMeasure [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) :
    TauCeti.WassersteinSpace p X :=
  have : Nonempty (TauCeti.WassersteinSpace p X) :=
    ⟨TauCeti.WassersteinSpace.mk ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac p (Classical.arbitrary X))⟩
  (contractingWith_stepOperator κ hp hα hκ hκ₀).fixedPoint (stepOperator κ hκ hκ₀)

/-- The stationary measure `ProbabilityTheory.Kernel.stationaryMeasure` is invariant under
`\kappa`. -/
theorem stationaryMeasure_invariant [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) :
    Kernel.Invariant κ
      ((stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X) : Measure X) := by
  have : Nonempty (TauCeti.WassersteinSpace p X) :=
    ⟨TauCeti.WassersteinSpace.mk ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac p (Classical.arbitrary X))⟩
  have hfix : stepOperator κ hκ hκ₀ (stationaryMeasure κ hp hα hκ hκ₀) =
      stationaryMeasure κ hp hα hκ hκ₀ :=
    (contractingWith_stepOperator κ hp hα hκ hκ₀).fixedPoint_isFixedPt
  have hmeas := congrArg (fun ν : TauCeti.WassersteinSpace p X ↦
    ((ν : ProbabilityMeasure X) : Measure X)) hfix
  simpa [Kernel.Invariant, stepOperator, TauCeti.WassersteinSpace.toMeasure_comp] using hmeas

/-- Geometric convergence in `TauCeti.WassersteinSpace p X` of the `t`-step kernel evolution
toward `ProbabilityTheory.Kernel.stationaryMeasure`. -/
theorem tendsto_kernelPow_comp_wassersteinSpace [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) (ν₀ : TauCeti.WassersteinSpace p X) :
    (∀ t : ℕ,
      dist ((stepOperator κ hκ hκ₀)^[t] ν₀) (stationaryMeasure κ hp hα hκ hκ₀) ≤
        (α : ℝ) ^ t * dist ν₀ (stationaryMeasure κ hp hα hκ hκ₀)) ∧
    Tendsto (fun t : ℕ ↦ (stepOperator κ hκ hκ₀)^[t] ν₀)
      atTop (nhds (stationaryMeasure κ hp hα hκ hκ₀)) := by
  have : Nonempty (TauCeti.WassersteinSpace p X) := ⟨ν₀⟩
  have hc := contractingWith_stepOperator κ hp hα hκ hκ₀
  have hfix : stepOperator κ hκ hκ₀ (stationaryMeasure κ hp hα hκ hκ₀) =
      stationaryMeasure κ hp hα hκ hκ₀ :=
    hc.fixedPoint_isFixedPt
  refine ⟨fun t ↦ ?_, hc.tendsto_iterate_fixedPoint ν₀⟩
  induction t with
  | zero => simp
  | succ t ih =>
    calc dist ((stepOperator κ hκ hκ₀)^[t + 1] ν₀) (stationaryMeasure κ hp hα hκ hκ₀)
        = dist (stepOperator κ hκ hκ₀ ((stepOperator κ hκ hκ₀)^[t] ν₀))
            (stepOperator κ hκ hκ₀ (stationaryMeasure κ hp hα hκ hκ₀)) := by
          rw [Function.iterate_succ_apply', hfix]
      _ ≤ (α : ℝ) * dist ((stepOperator κ hκ hκ₀)^[t] ν₀) (stationaryMeasure κ hp hα hκ hκ₀) :=
          hc.dist_le_mul _ _
      _ ≤ (α : ℝ) * ((α : ℝ) ^ t * dist ν₀ (stationaryMeasure κ hp hα hκ hκ₀)) :=
          mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg α)
      _ = (α : ℝ) ^ (t + 1) * dist ν₀ (stationaryMeasure κ hp hα hκ hκ₀) := by
          rw [pow_succ', mul_assoc]

/-- Weak convergence in `MeasureTheory.ProbabilityMeasure X` of `((\kappa ^ t) ∘ₘ \nu₀)` to
`ProbabilityTheory.Kernel.stationaryMeasure` from **every** initial probability measure `\nu₀`
(with no moment assumption on `\nu₀`). -/
theorem tendsto_kernelPow_comp_probabilityMeasure [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀))
    (ν₀ : Measure X) [IsProbabilityMeasure ν₀] :
    Tendsto (fun t : ℕ ↦ (((κ ^ t : Kernel X X)) ∘ₘ ν₀).toProbabilityMeasure)
      atTop (nhds (stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hprobμ : IsProbabilityMeasure
      ((stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X) : Measure X) :=
    inferInstance
  set μ : Measure X :=
    ((stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X) : Measure X)
  have hinv : Kernel.Invariant κ μ := stationaryMeasure_invariant κ hp hα hκ hκ₀
  refine MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨C, hC⟩ ⟨L, hLip⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    simpa using hC x₀ x₀
  have hf_meas : Measurable f := hLip.continuous.measurable
  have hf_int : ∀ (σ : Measure X) [IsProbabilityMeasure σ], Integrable f σ := fun σ _ ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine .of_bound hf_meas.aestronglyMeasurable (|f x₀| + C) (.of_forall fun x ↦ ?_)
    have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
      simpa [sub_add_cancel] using abs_add_le (f x - f x₀) (f x₀)
    have hdx : |f x - f x₀| ≤ C := by simpa [Real.dist_eq] using hC x x₀
    rw [Real.norm_eq_abs]
    linarith
  have hbound : ∀ (t : ℕ) (x y : X),
      |∫ z, f z ∂((κ ^ t : Kernel X X) x) - ∫ z, f z ∂((κ ^ t : Kernel X X) y)| ≤
        min C ((L : ℝ) * (α : ℝ) ^ t * dist x y) := fun t x y ↦ by
    have hprobx : IsProbabilityMeasure ((κ ^ t : Kernel X X) x) :=
      IsMarkovKernel.isProbabilityMeasure x
    have hproby : IsProbabilityMeasure ((κ ^ t : Kernel X X) y) :=
      IsMarkovKernel.isProbabilityMeasure y
    have hW1 : TauCeti.wassersteinEDist 1 ((κ ^ t : Kernel X X) x) ((κ ^ t : Kernel X X) y) ≤
        (α : ℝ≥0∞) ^ t * edist x y :=
      (TauCeti.wassersteinEDist_mono_exponent hp1 _ _).trans
        (wassersteinEDist_kernelPow_le κ hp1 hp hκ hκ₀ t x y)
    obtain ⟨π, hπ, heLp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      one_ne_zero ENNReal.one_ne_top ((κ ^ t : Kernel X X) x) ((κ ^ t : Kernel X X) y)
      ⟨_, TauCeti.isCoupling_prod _ _⟩
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hf1 : Integrable (fun q : X × X ↦ f q.1) π := hπ.integrable_comp_fst (hf_int _)
    have hf2 : Integrable (fun q : X × X ↦ f q.2) π := hπ.integrable_comp_snd (hf_int _)
    have hdiff :
        ∫ z, f z ∂((κ ^ t : Kernel X X) x) - ∫ z, f z ∂((κ ^ t : Kernel X X) y) =
          ∫ q : X × X, (f q.1 - f q.2) ∂π := by
      rw [integral_sub hf1 hf2,
        hπ.integral_comp_fst hf_meas.aestronglyMeasurable,
        hπ.integral_comp_snd hf_meas.aestronglyMeasurable]
    rw [hdiff]
    refine le_min ?_ ?_
    · refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono (hf1.sub hf2).abs (integrable_const C) fun q ↦ ?_).trans ?_
      · simpa [Real.dist_eq] using hC q.1 q.2
      · simp
    · have hint_ed : ∫⁻ q : X × X, edist q.1 q.2 ∂π ≤ (α : ℝ≥0∞) ^ t * edist x y := by
        have he := eLpNorm_one_eq_lintegral_eNorm (μ := π)
          measurable_edist.aestronglyMeasurable
        simp only [eNorm_eq_self] at he
        rw [← he, heLp]
        exact hW1
      have hint_lt : ∫⁻ q : X × X, edist q.1 q.2 ∂π < ∞ :=
        lt_of_le_of_lt hint_ed (ENNReal.mul_lt_top (by simp) (edist_lt_top x y))
      have hdist_int : Integrable (fun q : X × X ↦ dist q.1 q.2) π := by
        refine ⟨measurable_dist.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ dist_nonneg)]
        simpa [edist_dist] using hint_lt
      have hint_dist : ∫ q : X × X, dist q.1 q.2 ∂π ≤ (α : ℝ) ^ t * dist x y := by
        have h1 : ∫⁻ q : X × X, ENNReal.ofReal (dist q.1 q.2) ∂π ≤
            ENNReal.ofReal ((α : ℝ) ^ t * dist x y) := by
          simpa [edist_dist, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (α : ℝ) ^ t),
            ENNReal.ofReal_pow (NNReal.coe_nonneg α)] using hint_ed
        rw [← ofReal_integral_eq_lintegral_ofReal hdist_int (.of_forall fun _ ↦ dist_nonneg)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono (hf1.sub hf2).abs (hdist_int.const_mul (L : ℝ)) fun q ↦ ?_).trans ?_
      · simpa [Real.dist_eq] using hLip.dist_le_mul q.1 q.2
      · rw [integral_const_mul]
        calc (L : ℝ) * ∫ q : X × X, dist q.1 q.2 ∂π
            ≤ (L : ℝ) * ((α : ℝ) ^ t * dist x y) :=
              mul_le_mul_of_nonneg_left hint_dist (NNReal.coe_nonneg L)
          _ = (L : ℝ) * (α : ℝ) ^ t * dist x y := by ring
  have hdom_tendsto :
      Tendsto
        (fun t : ℕ ↦ ∫ q : X × X, min C ((L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2) ∂(ν₀.prod μ))
        atTop (nhds 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (μ := ν₀.prod μ)
      (F := fun (t : ℕ) (q : X × X) ↦ min C ((L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2))
      (fun _ ↦ C)
      (fun t ↦ (measurable_const.min
        (measurable_const.mul measurable_dist)).aestronglyMeasurable)
      (integrable_const C)
      (fun t ↦ .of_forall fun q ↦ by
        have hnn : 0 ≤ min C ((L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2) :=
          le_min hC0 (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L)
            (pow_nonneg (NNReal.coe_nonneg α) t)) dist_nonneg)
        rw [Real.norm_of_nonneg hnn]
        exact min_le_left _ _)
      (.of_forall fun q ↦ by
        have hpow0 : Tendsto (fun t : ℕ ↦ (L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2) atTop (nhds 0) := by
          have h0 : Tendsto (fun t : ℕ ↦ (α : ℝ) ^ t) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg α) hα
          simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
        have hmin0 : Tendsto (fun t : ℕ ↦ min C ((L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2))
            atTop (nhds (min C 0)) := tendsto_const_nhds.min hpow0
        simpa [min_eq_right hC0] using hmin0)
    simpa using hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hdom_tendsto
  have hcomp_eq : ∀ (σ : Measure X) [IsProbabilityMeasure σ],
      ∫ z, f z ∂(((κ ^ t : Kernel X X)) ∘ₘ σ) =
        ∫ x, (∫ z, f z ∂((κ ^ t : Kernel X X) x)) ∂σ := fun σ _ ↦ by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hf_int _), Kernel.const_apply]
  have h1 : ∫ z, f z ∂((((κ ^ t : Kernel X X)) ∘ₘ ν₀).toProbabilityMeasure : Measure X) =
      ∫ x, (∫ z, f z ∂((κ ^ t : Kernel X X) x)) ∂ν₀ := by
    simpa using hcomp_eq ν₀
  have h2 : ∫ z, f z ∂((stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X) : Measure X) =
      ∫ y, (∫ z, f z ∂((κ ^ t : Kernel X X) y)) ∂μ := by
    change ∫ z, f z ∂μ = _
    conv_lhs => rw [← hinv.pow_comp t]
    exact hcomp_eq μ
  have hint_x : Integrable (fun x ↦ ∫ z, f z ∂((κ ^ t : Kernel X X) x)) ν₀ := by
    have hker : Integrable f ((((κ ^ t : Kernel X X)) ∘ₖ Kernel.const Unit ν₀) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact hf_int _
    simpa [Kernel.const_apply] using hker.integral_comp
  have hint_y : Integrable (fun y ↦ ∫ z, f z ∂((κ ^ t : Kernel X X) y)) μ := by
    have hker : Integrable f ((((κ ^ t : Kernel X X)) ∘ₖ Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact hf_int _
    simpa [Kernel.const_apply] using hker.integral_comp
  have hprod : TauCeti.IsCoupling (ν₀.prod μ) ν₀ μ := TauCeti.isCoupling_prod ν₀ μ
  have hfst : Integrable (fun q : X × X ↦ ∫ z, f z ∂((κ ^ t : Kernel X X) q.1)) (ν₀.prod μ) :=
    hprod.integrable_comp_fst hint_x
  have hsnd : Integrable (fun q : X × X ↦ ∫ z, f z ∂((κ ^ t : Kernel X X) q.2)) (ν₀.prod μ) :=
    hprod.integrable_comp_snd hint_y
  have hprod_eq :
      ∫ x, (∫ z, f z ∂((κ ^ t : Kernel X X) x)) ∂ν₀ -
        ∫ y, (∫ z, f z ∂((κ ^ t : Kernel X X) y)) ∂μ =
      ∫ q : X × X,
        ((∫ z, f z ∂((κ ^ t : Kernel X X) q.1)) - (∫ z, f z ∂((κ ^ t : Kernel X X) q.2)))
        ∂(ν₀.prod μ) := by
    rw [integral_sub hfst hsnd,
      hprod.integral_comp_fst hint_x.aestronglyMeasurable,
      hprod.integral_comp_snd hint_y.aestronglyMeasurable]
  rw [Real.norm_eq_abs, h1, h2, hprod_eq]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (hfst.sub hsnd).abs ?_ fun q ↦ hbound t q.1 q.2)
  exact .of_bound
    ((measurable_const.min (measurable_const.mul measurable_dist)).aestronglyMeasurable)
    C (.of_forall fun q ↦ by
      have hnn : 0 ≤ min C ((L : ℝ) * (α : ℝ) ^ t * dist q.1 q.2) :=
        le_min hC0 (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L)
          (pow_nonneg (NNReal.coe_nonneg α) t)) dist_nonneg)
      rw [Real.norm_of_nonneg hnn]
      exact min_le_left _ _)

/-- Global uniqueness of the stationary distribution: every invariant probability measure `\rho`
of `\kappa` equals `ProbabilityTheory.Kernel.stationaryMeasure` (with no prior moment hypothesis
on `\rho`). -/
theorem stationaryMeasure_unique [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀))
    (ρ : Measure X) [IsProbabilityMeasure ρ] (hρ : Kernel.Invariant κ ρ) :
    ρ = ((stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X) : Measure X) := by
  have htend := tendsto_kernelPow_comp_probabilityMeasure κ hp hα hκ hκ₀ ρ
  have hconst : (fun t : ℕ ↦ (((κ ^ t : Kernel X X)) ∘ₘ ρ).toProbabilityMeasure) =
      fun _ ↦ ρ.toProbabilityMeasure := by
    ext t : 1
    simp only [hρ.pow_comp t]
  rw [hconst] at htend
  exact congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X))
    (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Existence and global uniqueness of the invariant probability measure of a
Wasserstein-contractive Markov kernel `\kappa`. -/
theorem exists_unique_invariant_probabilityMeasure [Nonempty X] (κ : Kernel X X) [IsMarkovKernel κ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : ℝ≥0} (hα : α < 1)
    (hκ : ∀ x y, TauCeti.wassersteinEDist p (κ x) (κ y) ≤ α * edist x y)
    (hκ₀ : ∃ x₀, TauCeti.HasFiniteMoment p (κ x₀)) :
    ∃! μ : ProbabilityMeasure X, Kernel.Invariant κ (μ : Measure X) := by
  refine ⟨(stationaryMeasure κ hp hα hκ hκ₀ : ProbabilityMeasure X),
    stationaryMeasure_invariant κ hp hα hκ hκ₀, fun ρ hρ ↦ ?_⟩
  exact ProbabilityMeasure.toMeasure_injective
    (stationaryMeasure_unique κ hp hα hκ hκ₀ (ρ : Measure X) hρ)

end ContractiveErgodicity

section AdditiveErgodicity

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The unique stationary distribution in `TauCeti.WassersteinSpace p E` of the contractive
additive-noise kernel `additiveNoiseKernel \Delta h\Delta \nu` (`LipschitzWith \alpha \Delta`,
`\alpha < 1`, finite `p`-moment `\nu`). -/
noncomputable def stationaryAdditiveNoiseMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Δ : E → E) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment p ν) :
    TauCeti.WassersteinSpace p E :=
  stationaryMeasure (additiveNoiseKernel Δ hΔ ν) hp hα
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩

/-- Invariance of `stationaryAdditiveNoiseMeasure` under `additiveNoiseKernel`. -/
theorem stationaryAdditiveNoiseMeasure_invariant {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Δ : E → E) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment p ν) :
    Kernel.Invariant (additiveNoiseKernel Δ hΔ ν)
      ((stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν : ProbabilityMeasure E) :
        Measure E) :=
  stationaryMeasure_invariant (additiveNoiseKernel Δ hΔ ν) hp hα
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩

/-- Global uniqueness of `stationaryAdditiveNoiseMeasure` among all invariant probability
measures on `E`. -/
theorem stationaryAdditiveNoiseMeasure_unique {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Δ : E → E) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment p ν)
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hρ : Kernel.Invariant (additiveNoiseKernel Δ hΔ ν) ρ) :
    ρ = ((stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν : ProbabilityMeasure E) :
      Measure E) :=
  stationaryMeasure_unique (additiveNoiseKernel Δ hΔ ν) hp hα
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩ ρ hρ

/-- Weak convergence from any initial probability measure `\nu₀` to
`stationaryAdditiveNoiseMeasure`. -/
theorem tendsto_additiveNoise_probabilityMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Δ : E → E) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment p ν)
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] :
    Tendsto
      (fun t : ℕ ↦ (((additiveNoiseKernel Δ hΔ ν ^ t : Kernel E E)) ∘ₘ ν₀).toProbabilityMeasure)
      atTop
      (nhds (stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν : ProbabilityMeasure E)) :=
  tendsto_kernelPow_comp_probabilityMeasure (additiveNoiseKernel Δ hΔ ν) hp hα
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩ ν₀

/-- Geometric convergence in `TauCeti.WassersteinSpace p E` of `((\kappa ^ t) ∘ₘ \nu₀)` to
`stationaryAdditiveNoiseMeasure` for any initial law `\nu₀` with finite `p`-moment. -/
theorem tendsto_additiveNoise_wassersteinSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Δ : E → E) (hΔ : Measurable Δ) {α : ℝ≥0} (hα : α < 1) (hLip : LipschitzWith α Δ)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment p ν)
    (ν₀ : TauCeti.WassersteinSpace p E) :
    (∀ t : ℕ,
      TauCeti.wassersteinEDist p
          (((additiveNoiseKernel Δ hΔ ν ^ t : Kernel E E)) ∘ₘ
            ((ν₀ : ProbabilityMeasure E) : Measure E))
          ((stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν : ProbabilityMeasure E) :
            Measure E) ≤
        (α : ℝ≥0∞) ^ t * edist ν₀ (stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν)) ∧
    Tendsto
      (fun t : ℕ ↦
        (stepOperator (additiveNoiseKernel Δ hΔ ν)
          (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
          ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩)^[t] ν₀)
      atTop (nhds (stationaryAdditiveNoiseMeasure hp Δ hΔ hα hLip ν hν)) := by
  have h := tendsto_kernelPow_comp_wassersteinSpace (additiveNoiseKernel Δ hΔ ν) hp hα
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩ ν₀
  refine ⟨fun t ↦ ?_, h.2⟩
  have hstep := h.1 t
  rw [← toMeasure_iterate_stepOperator (additiveNoiseKernel Δ hΔ ν)
    (wassersteinEDist_additiveNoiseKernel_le hΔ hLip ν)
    ⟨0, hasFiniteMoment_additiveNoiseKernel hΔ hν 0⟩ ν₀ t]
  rw [← TauCeti.WassersteinSpace.edist_def, edist_dist, edist_dist,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hstep

end AdditiveErgodicity

section Witnesses

/-- Non-vacuity witness: on `ℝ`, the `1/2`-contractive additive Dirac kernel `x ↦ \delta_{x/2 + 1}`
admits a unique invariant probability measure (explicitly `\delta_2`), illustrating the
contractive ergodic regime. -/
theorem witness_halfContraction_unique_invariant :
    ∃! μ : ProbabilityMeasure ℝ,
      Kernel.Invariant
        (additiveNoiseKernel (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (by fun_prop) (Measure.dirac 1))
        (μ : Measure ℝ) := by
  have hLip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hfact : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exact exists_unique_invariant_probabilityMeasure
    (p := 1)
    (additiveNoiseKernel (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (by fun_prop) (Measure.dirac 1))
    ENNReal.one_ne_top (by norm_num)
    (wassersteinEDist_additiveNoiseKernel_le (by fun_prop) hLip (Measure.dirac 1))
    ⟨0, hasFiniteMoment_additiveNoiseKernel (by fun_prop)
      (TauCeti.hasFiniteMoment_dirac (p := 1) 1) 0⟩

/-- Sharpness counterexample: when `\alpha = 1` (`\Delta = \mathrm{id}`, `\nu = \delta_1`), the
deterministic translation `x ↦ x + 1` is non-expansive (`1`-Lipschitz) but has **no** invariant
probability measure on `ℝ`. -/
theorem counterexample_nonContractive_no_invariant :
    ¬ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      Kernel.Invariant (additiveNoiseKernel id measurable_id (Measure.dirac 1)) ρ := by
  rintro ⟨ρ, hprob, hinv⟩
  have hf : Measurable (fun x : ℝ ↦ x + 1) := by fun_prop
  have hmap : ρ.map (fun x : ℝ ↦ x + 1) = ρ := by
    have hker : ∀ x : ℝ, additiveNoiseKernel id measurable_id (Measure.dirac 1) x =
        Kernel.deterministic (fun x : ℝ ↦ x + 1) hf x := fun x ↦ by
      rw [additiveNoiseKernel_apply, Kernel.deterministic_apply]
      exact Measure.map_dirac' (measurable_const.add measurable_id) 1
    have hcomp : additiveNoiseKernel id measurable_id (Measure.dirac 1) ∘ₘ ρ =
        ρ.map (fun x : ℝ ↦ x + 1) := by
      rw [Measure.comp_congr (ae_of_all ρ hker), Measure.deterministic_comp_eq_map]
    exact hcomp.symm.trans hinv.def
  have hinj : ∀ k : ℤ, ρ (Set.Ici (k : ℝ)) = ρ (Set.Ici ((k : ℝ) - 1)) := fun k ↦ by
    have h1 : (ρ.map (fun x : ℝ ↦ x + 1)) (Set.Ici (k : ℝ)) = ρ (Set.Ici (k : ℝ)) :=
      congrArg (fun m : Measure ℝ ↦ m (Set.Ici (k : ℝ))) hmap
    rw [Measure.map_apply hf measurableSet_Ici] at h1
    rw [← h1]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  have hstep : ∀ n : ℕ, ρ (Set.Ici (n : ℝ)) = 1 := by
    intro n
    induction n with
    | zero =>
      have hmono : Monotone (fun m : ℕ ↦ Set.Ici (-(m : ℝ))) := fun m k hmk ↦
        Set.Ici_subset_Ici.mpr (neg_le_neg (Nat.cast_le.mpr hmk))
      have hunion : (⋃ m : ℕ, Set.Ici (-(m : ℝ))) = Set.univ := by
        ext x
        simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
        obtain ⟨m, hm⟩ := exists_nat_ge (-x)
        exact ⟨m, by linarith⟩
      have hlim := tendsto_measure_iUnion_atTop (μ := ρ) hmono
      rw [hunion, measure_univ] at hlim
      have hconst : ∀ m : ℕ, ρ (Set.Ici (-(m : ℝ))) = ρ (Set.Ici (0 : ℝ)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 := hinj (-(m : ℤ))
          push_cast at h1 ⊢
          rw [← ihm]
          convert h1.symm using 2
          ring_nf
      have hlim' : Tendsto (fun _ : ℕ ↦ ρ (Set.Ici (0 : ℝ))) atTop (nhds 1) :=
        hlim.congr hconst
      simpa using tendsto_nhds_unique tendsto_const_nhds hlim'
    | succ n ih =>
      have h1 := hinj ((n : ℤ) + 1)
      push_cast at h1
      rw [add_sub_cancel_right, ih] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
  have hanti : Antitone (fun n : ℕ ↦ Set.Ici (n : ℝ)) := fun m n hmn ↦
    Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)
  have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt x
  have hlim := tendsto_measure_iInter_atTop (μ := ρ)
    (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
  rw [hinter, measure_empty] at hlim
  have hlim' : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (nhds 0) :=
    hlim.congr hstep
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim')

end Witnesses

end ProbabilityTheory.Kernel
