module

public import PaperLib.Probability.MarkovProcess.Coalescent.Cannings
public import PaperLib.Probability.MarkovProcess.Coalescent.Exchangeable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Weak Convergence of Discrete-Time Markov Chains and Time-Scaled CTMCs

This module establishes weak convergence criteria for discrete-time and time-scaled Markov chains
on finite discrete state spaces:

* **Discrete-time finite-state Markov chain weak convergence**:
  `ProbabilityTheory.tendsto_markovChainLaw_of_tendsto_matrix` proves weak convergence in
  `ProbabilityMeasure (ℕ → S)` from entrywise convergence of stochastic transition matrices.
* **Discrete-to-CTMC Skorokhod $J_1$ weak convergence**:
  `ProbabilityTheory.timeScaleCadlag`, `ProbabilityTheory.continuous_timeScaleCadlag`,
  `ProbabilityTheory.measurable_timeScaleCadlag`, and
  `ProbabilityTheory.tendsto_timeScaledMarkovChain_ctmcPathLaw` prove Skorokhod $J_1$ weak
  convergence of time-scaled discrete-time Markov chains `(P_N - I) / c_N → Q` to the uniformized
  continuous-time Markov chain path law `ctmcPathLaw Q hQ x₀` via an explicit Poisson–geometric
  subordination coupling.

## Main declarations

* `ProbabilityTheory.tendsto_markovChainLaw_of_tendsto_matrix`: weak convergence on `ℕ → S` from
  entrywise convergence of finite-state stochastic matrices.
* `ProbabilityTheory.timeScaleCadlag`, `ProbabilityTheory.continuous_timeScaleCadlag`,
  `ProbabilityTheory.measurable_timeScaleCadlag`: continuous and Borel-measurable embedding
  `ω ↦ (t ↦ ω ⌊c t⌋₊)` into `SkorokhodSpace S`.
* `ProbabilityTheory.tendsto_timeScaledMarkovChain_ctmcPathLaw`: Skorokhod $J_1$ weak convergence
  of time-scaled finite-state Markov chains to `ctmcPathLaw`.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Finite-state discrete-time Markov chain weak convergence -/

section DiscreteMarkovChainConvergence

private def prefixCylinder {S : Type*} (m : ℕ) (w : Fin (m + 1) → S) : Set (ℕ → S) :=
  {ω | ∀ i : Fin (m + 1), ω i.val = w i}

private lemma isOpen_prefixCylinder {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    (m : ℕ) (w : Fin (m + 1) → S) : IsOpen (prefixCylinder m w) := by
  have heq : prefixCylinder m w =
      ⋂ i : Fin (m + 1), (fun ω : ℕ → S ↦ ω i.val) ⁻¹' {w i} := by
    ext ω; simp [prefixCylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.val)

private lemma isPiSystem_prefixCylinders (S : Type*) :
    IsPiSystem
      ({∅} ∪ {s : Set (ℕ → S) | ∃ (m : ℕ) (w : Fin (m + 1) → S), s = prefixCylinder m w}) := by
  rintro s₁ (rfl | ⟨m₁, w₁, rfl⟩) s₂ (rfl | ⟨m₂, w₂, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · obtain ⟨ω₀, hω₁, hω₂⟩ := hne
    refine Or.inr ⟨max m₁ m₂, fun i ↦ ω₀ i.val, ?_⟩
    ext ω
    simp only [mem_inter_iff, prefixCylinder, mem_ofPred_eq]
    refine ⟨fun ⟨h₁, h₂⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hi : i.val < m₁ + 1 ∨ i.val < m₂ + 1 := by have := i.isLt; omega
      exact hi.elim (fun h' ↦ (h₁ ⟨i.val, h'⟩).trans (hω₁ ⟨i.val, h'⟩).symm)
        (fun h' ↦ (h₂ ⟨i.val, h'⟩).trans (hω₂ ⟨i.val, h'⟩).symm)
    · exact (h ⟨i.val, by have := i.isLt; omega⟩).trans (hω₁ i)
    · exact (h ⟨i.val, by have := i.isLt; omega⟩).trans (hω₂ i)

private lemma markovChainLaw_toNNReal_prefixCylinder {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (x₀ : S) (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q)
    (m : ℕ) (w : Fin (m + 1) → S) :
    ((TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hQ))
      (prefixCylinder m w)).toNNReal =
      ((Measure.dirac x₀ : Measure S) {w 0}).toNNReal *
        ∏ i : Fin m, Real.toNNReal (Q (w i.castSucc) (w i.succ)) := by
  have hpre : prefixCylinder m w = (fun ω : ℕ → S ↦ fun i : Fin (m + 1) ↦ ω i.val) ⁻¹' {w} := by
    ext ω; simp [prefixCylinder, funext_iff]
  have hmeas : Measurable (fun ω : ℕ → S ↦ fun i : Fin (m + 1) ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton w),
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton,
    ENNReal.ofReal, ENNReal.toNNReal_coe]

/-- **Weak convergence of finite-state discrete-time Markov chains**: if `S` is a finite discrete
Borel space and the stochastic transition matrices `P N` converge entrywise to `P₀`, then the
Markov chain path laws started at `x₀` converge weakly in `ProbabilityMeasure (ℕ → S)`. -/
theorem tendsto_markovChainLaw_of_tendsto_matrix {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (x₀ : S)
    {P : ℕ → Matrix S S ℝ} (hP : ∀ N, IsStochasticMatrix (P N))
    {P₀ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀)
    (hlim : ∀ a b : S, Tendsto (fun N ↦ P N a b) atTop (𝓝 (P₀ a b))) :
    Tendsto
      (fun N ↦
        (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel
            (hP N))).toProbabilityMeasure)
      atTop
      (𝓝 (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel
          hP₀)).toProbabilityMeasure) := by
  have : SecondCountableTopology S := DiscreteTopology.secondCountableTopology_of_countable
  refine (isPiSystem_prefixCylinders S).tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun s hs ↦ ?_) (fun u hu x hx ↦ ?_) (fun s hs ↦ ?_)
  · rcases hs with rfl | ⟨m, w, rfl⟩
    · exact MeasurableSet.empty
    · exact (isOpen_prefixCylinder m w).measurableSet
  · obtain ⟨I, t, hxt, hsub⟩ := isOpen_pi_iff.mp hu x hx
    let m : ℕ := I.sup id
    refine ⟨prefixCylinder m (fun i ↦ x i.val), Or.inr ⟨m, _, rfl⟩,
      (isOpen_prefixCylinder m _).mem_nhds (fun _ ↦ rfl), Subset.trans (fun ω hω ↦ ?_) hsub⟩
    intro k hk
    have hk_lt : k < m + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have hωk : ω k = x k := hω ⟨k, hk_lt⟩
    exact hωk ▸ (hxt k hk).2
  · rcases hs with rfl | ⟨m, w, rfl⟩
    · simp
    · simp only [ProbabilityMeasure.coeFn_def, Measure.coe_toProbabilityMeasure,
        markovChainLaw_toNNReal_prefixCylinder]
      exact Tendsto.const_mul _ (tendsto_finsetProd Finset.univ fun i _ ↦
        continuous_real_toNNReal.continuousAt.tendsto.comp (hlim _ _))

end DiscreteMarkovChainConvergence

/-! ### 2. Discrete-to-CTMC Skorokhod $J_1$ weak convergence via Poisson–geometric coupling -/

section DiscreteToCTMCConvergence

/-- Time-scaled càdlàg step path $t \mapsto \omega_{\lfloor c t \rfloor}$ in `SkorokhodSpace S`
associated to a discrete trajectory `ω : ℕ → S` and scaling factor `c ≥ 0`. -/
noncomputable def timeScaleCadlag {S : Type*} [TopologicalSpace S] (c : ℝ) (hc : 0 ≤ c)
    (ω : ℕ → S) : SkorokhodSpace S :=
  ⟨fun t ↦ ω ⌊c * (t : ℝ)⌋₊, isCadlag_floor_mul ω hc⟩

/-- Unfolding formula for `ProbabilityTheory.timeScaleCadlag`. -/
lemma timeScaleCadlag_def {S : Type*} [TopologicalSpace S] (c : ℝ) (hc : 0 ≤ c) (ω : ℕ → S) :
    timeScaleCadlag c hc ω = ⟨fun t ↦ ω ⌊c * (t : ℝ)⌋₊, isCadlag_floor_mul ω hc⟩ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.timeScaleCadlag`. -/
@[simp, grind =]
lemma timeScaleCadlag_apply {S : Type*} [TopologicalSpace S] (c : ℝ) (hc : 0 ≤ c)
    (ω : ℕ → S) (t : ℝ≥0) :
    timeScaleCadlag c hc ω t = ω ⌊c * (t : ℝ)⌋₊ := by rfl

/-- Continuity of `ProbabilityTheory.timeScaleCadlag` from `ℕ → S` to `SkorokhodSpace S` when `S`
carries a discrete pseudometric. -/
theorem continuous_timeScaleCadlag {S : Type*} [PseudoMetricSpace S] [DiscreteTopology S]
    (c : ℝ) (hc : 0 ≤ c) :
    Continuous (timeScaleCadlag (S := S) c hc) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  let K : ℕ := ⌊c * (T : ℝ)⌋₊ + 1
  have hopen : IsOpen {ω' : ℕ → S | ∀ k ∈ Finset.range K, ω' k = ω k} := by
    have hEq : {ω' : ℕ → S | ∀ k ∈ Finset.range K, ω' k = ω k} =
        ⋂ k ∈ Finset.range K, (fun ω' : ℕ → S ↦ ω' k) ⁻¹' {ω k} := by ext ω'; simp
    rw [hEq]
    exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
  filter_upwards [hopen.mem_nhds fun _ _ ↦ rfl] with ω' hω'
  refine ⟨OrderIso.refl ℝ≥0, ?_⟩
  rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
  refine ⟨by simpa using hε, (SkorokhodSpace.distSupAt_le fun t ht ↦ ?_).trans_lt hε⟩
  have hk : ⌊c * (t : ℝ)⌋₊ ∈ Finset.range K := Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hc)
  simp [hω' _ hk]

/-- Borel measurability of `ProbabilityTheory.timeScaleCadlag`. -/
@[fun_prop]
theorem measurable_timeScaleCadlag {S : Type*} [Countable S] [PseudoMetricSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] (c : ℝ) (hc : 0 ≤ c) :
    Measurable (timeScaleCadlag (S := S) c hc) := by
  have : SecondCountableTopology S := DiscreteTopology.secondCountableTopology_of_countable
  exact (continuous_timeScaleCadlag c hc).measurable

/-! #### Inverse-CDF Markov chain realization on `(ℕ → ℝ)` -/

private def cumRowSum {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (a : S) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ j.val < m), R a (e j)

private lemma cumRowSum_zero {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (a : S) : cumRowSum e R a 0 = 0 := by simp [cumRowSum]

private lemma cumRowSum_succ_of_lt {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (a : S) (j : Fin (Fintype.card S)) :
    cumRowSum e R a (j.val + 1) = cumRowSum e R a j.val + R a (e j) := by
  dsimp only [cumRowSum]
  have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card S) ↦ k.val < j.val + 1) =
      insert j (Finset.univ.filter (fun k : Fin (Fintype.card S) ↦ k.val < j.val)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma cumRowSum_card {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a : S) :
    cumRowSum e R a (Fintype.card S) = 1 := by
  have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ j.val < Fintype.card S) =
      Finset.univ := by ext j; simp
  rw [cumRowSum, hfilt, Equiv.sum_comp e (R a), hR.row_sum a]

private lemma monotone_cumRowSum {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a : S) :
    Monotone (cumRowSum e R a) := fun _ _ hm ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    (fun j _ _ ↦ hR.nonneg a (e j))

private lemma iUnion_Ioc_cumRowSum {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a : S) :
    (⋃ j : Fin (Fintype.card S),
      Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1))) = Set.Ioc 0 1 := by
  have hmono := monotone_cumRowSum e hR a
  have hind : ∀ k : ℕ, k ≤ Fintype.card S →
      (⋃ (m : ℕ) (_ : m < k), Set.Ioc (cumRowSum e R a m) (cumRowSum e R a (m + 1))) =
        Set.Ioc 0 (cumRowSum e R a k) := by
    intro k hk; induction k with
    | zero => simp [cumRowSum_zero]
    | succ k ih =>
      have hsplit : (⋃ (m : ℕ) (_ : m < k + 1),
          Set.Ioc (cumRowSum e R a m) (cumRowSum e R a (m + 1))) =
          (⋃ (m : ℕ) (_ : m < k), Set.Ioc (cumRowSum e R a m) (cumRowSum e R a (m + 1))) ∪
            Set.Ioc (cumRowSum e R a k) (cumRowSum e R a (k + 1)) := by
        ext u; simp only [mem_iUnion, mem_union]
        exact ⟨fun ⟨m, hm, hu⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim
            (fun h ↦ Or.inl ⟨m, h, hu⟩) (fun h ↦ h ▸ Or.inr hu),
          fun h ↦ h.elim (fun ⟨m, hm, hu⟩ ↦ ⟨m, Nat.lt_succ_of_lt hm, hu⟩)
            (fun hu ↦ ⟨k, Nat.lt_succ_self k, hu⟩)⟩
      rw [hsplit, ih (Nat.le_of_succ_le hk), Set.Ioc_union_Ioc_eq_Ioc
        (by simpa [cumRowSum_zero] using hmono (Nat.zero_le k)) (hmono (Nat.le_succ k))]
  rw [← cumRowSum_card e hR a, ← hind (Fintype.card S) le_rfl]
  ext u; simp only [mem_iUnion]
  exact ⟨fun ⟨j, hu⟩ ↦ ⟨j.val, j.isLt, hu⟩, fun ⟨m, hm, hu⟩ ↦ ⟨⟨m, hm⟩, hu⟩⟩

private lemma disjoint_Ioc_cumRowSum {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a : S)
    {j₁ j₂ : Fin (Fintype.card S)} (h : j₁ ≠ j₂) :
    Disjoint (Set.Ioc (cumRowSum e R a j₁.val) (cumRowSum e R a j₁.val.succ))
      (Set.Ioc (cumRowSum e R a j₂.val) (cumRowSum e R a j₂.val.succ)) := by
  have hmono := monotone_cumRowSum e hR a
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
  · linarith [hmono hlt, hu₁.2, hu₂.1]
  · linarith [hmono hgt, hu₂.2, hu₁.1]

private noncomputable def stepCDF {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (a : S) (u : ℝ) : S := by
  classical
  exact if u ∈ Set.Ioc (0 : ℝ) 1 then
    if h : ∃ j : Fin (Fintype.card S),
        u ∈ Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1)) then
      e h.choose
    else a
  else a

private lemma stepCDF_eq_iff_of_mem_Ioc {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a b : S) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    stepCDF e R a u = b ↔
      u ∈ Set.Ioc (cumRowSum e R a (e.symm b).val) (cumRowSum e R a ((e.symm b).val + 1)) := by
  classical
  have hunion : u ∈ ⋃ j : Fin (Fintype.card S),
      Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1)) := by
    rwa [iUnion_Ioc_cumRowSum e hR a]
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hunion
  have hex : ∃ j : Fin (Fintype.card S),
      u ∈ Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1)) := ⟨j₀, hj₀⟩
  have hval : stepCDF e R a u = e hex.choose := by
    dsimp only [stepCDF]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hu), dite_eq_left_of_eq_true (eq_true hex)]
  rw [hval]
  refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
  · have hchoose : hex.choose = e.symm b := by rw [← heq, e.symm_apply_apply]
    exact hchoose ▸ hex.choose_spec
  · have hchoose : hex.choose = e.symm b := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_Ioc_cumRowSum e hR a hne) hex.choose_spec hmem
    rw [hchoose, e.apply_symm_apply]

private lemma preimage_stepCDF_singleton {S : Type*} [Fintype S] [DecidableEq S]
    (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a b : S) :
    (stepCDF e R a) ⁻¹' {b} =
      (if a = b then (Set.Ioc (0 : ℝ) 1)ᶜ else ∅) ∪
        Set.Ioc (cumRowSum e R a (e.symm b).val) (cumRowSum e R a ((e.symm b).val + 1)) := by
  ext u
  by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
  · have hmem := stepCDF_eq_iff_of_mem_Ioc e hR a b hu
    simp only [mem_preimage, mem_singleton_iff, hmem, mem_union]
    by_cases hab : a = b <;> simp [hab, hu]
  · have hout : stepCDF e R a u = a := by
      dsimp only [stepCDF]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
    have hnot_sub : u ∉
        Set.Ioc (cumRowSum e R a (e.symm b).val)
          (cumRowSum e R a ((e.symm b).val + 1)) := fun hmem ↦
      hu ⟨(by simpa [cumRowSum_zero] using monotone_cumRowSum e hR a (Nat.zero_le _) :
            0 ≤ cumRowSum e R a (e.symm b).val).trans_lt hmem.1,
          hmem.2.trans (by simpa [cumRowSum_card e hR a] using
            monotone_cumRowSum e hR a (e.symm b).isLt)⟩
    rw [mem_preimage, mem_singleton_iff, hout, mem_union]
    by_cases hab : a = b
    · simp [hab, hu]
    · simp [hab, hnot_sub]

private lemma measurable_stepCDF {S : Type*} [Fintype S] [MeasurableSpace S]
    (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a : S) :
    Measurable (stepCDF e R a) := by
  classical
  refine measurable_to_countable' fun b ↦ ?_
  rw [preimage_stepCDF_singleton e hR a b]
  refine MeasurableSet.union ?_ measurableSet_Ioc
  split_ifs
  · exact measurableSet_Ioc.compl
  · exact MeasurableSet.empty

private lemma uniformMeasure_preimage_stepCDF {S : Type*} [Fintype S]
    (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (a b : S) :
    TauCeti.Probability.uniformMeasure 0 1 ((stepCDF e R a) ⁻¹' {b}) =
      ENNReal.ofReal (R a b) := by
  classical
  rw [preimage_stepCDF_singleton e hR a b]
  let S₀ : Set ℝ := if a = b then (Set.Ioc (0 : ℝ) 1)ᶜ else ∅
  let I₀ : Set ℝ :=
    Set.Ioc (cumRowSum e R a (e.symm b).val) (cumRowSum e R a ((e.symm b).val + 1))
  have hnull : TauCeti.Probability.uniformMeasure 0 1 S₀ = 0 := by
    dsimp only [S₀]
    split_ifs
    · exact ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    · simp
  have hle₁ : TauCeti.Probability.uniformMeasure 0 1 (S₀ ∪ I₀) ≤
      TauCeti.Probability.uniformMeasure 0 1 I₀ := by
    calc TauCeti.Probability.uniformMeasure 0 1 (S₀ ∪ I₀)
        ≤ TauCeti.Probability.uniformMeasure 0 1 S₀ +
            TauCeti.Probability.uniformMeasure 0 1 I₀ := measure_union_le S₀ I₀
      _ = TauCeti.Probability.uniformMeasure 0 1 I₀ := by rw [hnull, zero_add]
  have heq : TauCeti.Probability.uniformMeasure 0 1 (S₀ ∪ I₀) =
      TauCeti.Probability.uniformMeasure 0 1 I₀ :=
    le_antisymm hle₁ (measure_mono subset_union_right)
  change TauCeti.Probability.uniformMeasure 0 1 (S₀ ∪ I₀) = _
  rw [heq]
  dsimp only [I₀]
  rw [TauCeti.Probability.uniformMeasure_apply]
  let j := e.symm b
  have h0 : 0 ≤ cumRowSum e R a j.val := by
    simpa [cumRowSum_zero] using monotone_cumRowSum e hR a (Nat.zero_le _)
  have h1 : cumRowSum e R a (j.val + 1) ≤ 1 := by
    simpa [cumRowSum_card e hR a] using monotone_cumRowSum e hR a j.isLt
  have hinter : Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1)) ∩ Set.Ioc 0 1 =
      Set.Ioc (cumRowSum e R a j.val) (cumRowSum e R a (j.val + 1)) :=
    Set.inter_eq_left.mpr fun _ hx ↦ ⟨h0.trans_lt hx.1, hx.2.trans h1⟩
  rw [hinter, Real.volume_Ioc, cumRowSum_succ_of_lt, e.apply_symm_apply]
  simp

private noncomputable def cdfTraj {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (x₀ : S) (u : ℕ → ℝ) : ℕ → S
  | 0 => x₀
  | k + 1 => stepCDF e R (cdfTraj e R x₀ u k) (u k)

private lemma measurable_cdfTraj_coord {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ}
    (hR : IsStochasticMatrix R) (x₀ : S) :
    ∀ k : ℕ, Measurable (fun u : ℕ → ℝ ↦ cdfTraj e R x₀ u k)
  | 0 => measurable_const
  | k + 1 => by
    have hstep : Measurable (fun p : S × ℝ ↦ stepCDF e R p.1 p.2) := by
      refine measurable_to_countable' fun b ↦ ?_
      have heq : (fun p : S × ℝ ↦ stepCDF e R p.1 p.2) ⁻¹' {b} =
          ⋃ a : S, ({a} ×ˢ ((stepCDF e R a) ⁻¹' {b})) := by ext ⟨a, x⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun a ↦
        MeasurableSet.of_discrete.prod (measurable_stepCDF e hR a (measurableSet_singleton b))
    exact hstep.comp ((measurable_cdfTraj_coord e hR x₀ k).prodMk (measurable_pi_apply k))

private lemma hasLaw_cdfTraj {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ}
    (hR : IsStochasticMatrix R) (x₀ : S) :
    HasLaw (cdfTraj e R x₀)
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hR))
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  classical
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac x₀)
    (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hR)
    (fun k ↦ (measurable_cdfTraj_coord e hR x₀ k).aemeasurable)]
  intro n w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
    (fun k ↦ (measurable_cdfTraj_coord e hR x₀ k).aemeasurable) w]
  by_cases hw0 : w 0 = x₀
  · have hdir : (Measure.dirac x₀ : Measure S) {w 0} = 1 := by simp [hw0]
    rw [hdir, one_mul]
    let t : ℕ → Set ℝ := fun k ↦
      if hk : k < n then
        (stepCDF e R (w (Fin.castSucc ⟨k, hk⟩))) ⁻¹' {w (Fin.succ ⟨k, hk⟩)}
      else Set.univ
    have hset : {u : ℕ → ℝ | ∀ i : Fin (n + 1), cdfTraj e R x₀ u i.val = w i} =
        Set.pi (Finset.range n) t := by
      ext u; simp only [mem_ofPred_eq, Set.mem_pi, t]
      refine ⟨fun h k hk ↦ ?_, fun h ⟨m, hm⟩ ↦ ?_⟩
      · have hk' : k < n := Finset.mem_range.mp hk
        simp only [hk', ↓reduceDIte, mem_preimage, mem_singleton_iff]
        have h1 := h ⟨k, Nat.lt_succ_of_lt hk'⟩
        simpa [cdfTraj, h1] using h ⟨k + 1, Nat.succ_lt_succ hk'⟩
      · induction m with
        | zero => exact hw0.symm
        | succ m ih =>
          have hmn : m < n := Nat.lt_of_succ_lt_succ hm
          have hu_mem := h m (Finset.mem_range.mpr hmn)
          simp only [hmn, ↓reduceDIte, mem_preimage, mem_singleton_iff] at hu_mem
          simpa [cdfTraj, ih (Nat.lt_succ_of_lt hmn)] using hu_mem
    have ht_meas : ∀ k ∈ Finset.range n, MeasurableSet (t k) := fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      simp only [t, hkn, ↓reduceDIte]
      exact measurable_stepCDF e hR _ (measurableSet_singleton _)
    rw [hset, Measure.infinitePi_pi _ ht_meas, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [t, i.isLt, ↓reduceDIte, uniformMeasure_preimage_stepCDF e hR,
      PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton]
  · have hdir : (Measure.dirac x₀ : Measure S) {w 0} = 0 := by simp [hw0]
    have hemp : {u : ℕ → ℝ | ∀ i : Fin (n + 1), cdfTraj e R x₀ u i.val = w i} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hw0 (h 0).symm
    simp [hdir, hemp]

private lemma ae_tendsto_cdfTraj {S : Type*} [Fintype S] [TopologicalSpace S]
    (e : Fin (Fintype.card S) ≃ S)
    {R : ℕ → Matrix S S ℝ} (hR : ∀ N, IsStochasticMatrix (R N))
    {R₀ : Matrix S S ℝ} (hR₀ : IsStochasticMatrix R₀)
    (hlim : ∀ a b : S, Tendsto (fun N ↦ R N a b) atTop (𝓝 (R₀ a b))) (x₀ : S) :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1),
      Tendsto (fun N ↦ cdfTraj e (R N) x₀ u) atTop (𝓝 (cdfTraj e R₀ x₀ u)) := by
  let μU := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let B : Set ℝ := (Set.Ioc (0 : ℝ) 1)ᶜ ∪
    ⋃ (a : S) (m : Fin (Fintype.card S + 1)), {cumRowSum e R₀ a m.val}
  have hB_meas : MeasurableSet B :=
    measurableSet_Ioc.compl.union <|
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _
  have hB_null : TauCeti.Probability.uniformMeasure 0 1 B = 0 := by
    refine measure_union_null (ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure) ?_
    refine measure_iUnion_null fun a ↦ measure_iUnion_null fun m ↦ ?_
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol : volume ({cumRowSum e R₀ a m.val} ∩ Set.Ioc 0 1) = 0 :=
      measure_mono_null inter_subset_left Real.volume_singleton
    simp [hvol]
  have hae_coord : ∀ᵐ u ∂μU, ∀ k : ℕ, u k ∉ B := by
    rw [ae_all_iff]; intro k; rw [ae_iff]
    have hpre : {u : ℕ → ℝ | ¬ u k ∉ B} = (fun u : ℕ → ℝ ↦ u k) ⁻¹' B := by ext u; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hB_meas,
      Measure.infinitePi_map_eval _ k]
    exact hB_null
  filter_upwards [hae_coord] with u hu
  rw [tendsto_pi_nhds]
  intro k
  have hk_ev : ∀ m : ℕ, ∀ᶠ N in atTop, cdfTraj e (R N) x₀ u m = cdfTraj e R₀ x₀ u m := by
    intro m; induction m with
    | zero => exact Eventually.of_forall fun _ ↦ rfl
    | succ m ih =>
      have hu_mem : u m ∈ Set.Ioc (0 : ℝ) 1 := by
        by_contra hnot; exact hu m (Or.inl hnot)
      have hu_ne : ∀ (a : S) (r : Fin (Fintype.card S + 1)), u m ≠ cumRowSum e R₀ a r.val :=
        fun a r heq ↦ hu m (Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨r, heq⟩⟩))
      let a₀ := cdfTraj e R₀ x₀ u m
      let b₀ := stepCDF e R₀ a₀ (u m)
      let j₀ := e.symm b₀
      have hj₀_mem := (stepCDF_eq_iff_of_mem_Ioc e hR₀ a₀ b₀ hu_mem).mp rfl
      have hlt_right : u m < cumRowSum e R₀ a₀ (j₀.val + 1) :=
        lt_of_le_of_ne hj₀_mem.2 (hu_ne a₀ ⟨j₀.val + 1, Nat.succ_lt_succ j₀.isLt⟩)
      have hcum : ∀ r : ℕ,
          Tendsto (fun N ↦ cumRowSum e (R N) a₀ r) atTop (𝓝 (cumRowSum e R₀ a₀ r)) :=
        fun r ↦ tendsto_finsetSum _ fun j _ ↦ hlim a₀ (e j)
      filter_upwards [ih, (hcum j₀.val).eventually (gt_mem_nhds hj₀_mem.1),
          (hcum (j₀.val + 1)).eventually (lt_mem_nhds hlt_right)] with N hN_m hN_l hN_r
      change stepCDF e (R N) (cdfTraj e (R N) x₀ u m) (u m) = b₀
      rw [hN_m, stepCDF_eq_iff_of_mem_Ioc e (hR N) a₀ b₀ hu_mem]
      exact ⟨hN_l, hN_r.le⟩
  exact tendsto_const_nhds.congr' ((hk_ev k).mono fun _ hN ↦ hN.symm)

/-! #### Geometric-exponential subordination and Bernoulli renewal thinning -/

private noncomputable def geomStep (q : ℝ) (x : ℝ≥0) : ℕ := ⌊(x : ℝ) / q⌋₊ + 1

private lemma one_le_geomStep (q : ℝ) (x : ℝ≥0) : 1 ≤ geomStep q x := Nat.le_add_left 1 _

private lemma lt_geomStep_iff {q : ℝ} (hq : 0 < q) (m : ℕ) (x : ℝ≥0) :
    m < geomStep q x ↔ (m : ℝ) * q ≤ (x : ℝ) := by
  rw [geomStep, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg (NNReal.coe_nonneg x) hq.le),
    le_div_iff₀ hq]

private lemma measurable_geomStep (q : ℝ) : Measurable (geomStep q) :=
  (Nat.measurable_floor.comp (NNReal.continuous_coe.measurable.div_const q)).add measurable_const

private lemma nnrealExpMeasure_lt_geomStep {Λ p : ℝ} (hΛ : 0 < Λ) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    TauCeti.Probability.nnrealExpMeasure Λ {x : ℝ≥0 | m < geomStep (-Real.log (1 - p) / Λ) x} =
      ENNReal.ofReal ((1 - p) ^ m) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
  let q := -Real.log (1 - p) / Λ
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq : 0 < q := div_pos (neg_pos.mpr (Real.log_neg h1p (by linarith))) hΛ
  rcases m with _ | k
  · have huniv : {x : ℝ≥0 | 0 < geomStep q x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ one_le_geomStep q x
    change TauCeti.Probability.nnrealExpMeasure Λ {x : ℝ≥0 | 0 < geomStep q x} = _
    rw [huniv, measure_univ]
    simp
  · let y : ℝ := ((k + 1 : ℕ) : ℝ) * q
    have hy_pos : 0 < y := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hq
    have hset : {x : ℝ≥0 | k + 1 < geomStep q x} = Set.Ici (Real.toNNReal y) := by
      ext x; simp only [mem_ofPred_eq, lt_geomStep_iff hq, mem_Ici, Real.toNNReal_le_iff_le_coe, y]
    have hpre : Real.toNNReal ⁻¹' Set.Ici (Real.toNNReal y) = {y} ∪ Set.Ioi y := by
      ext z
      have hy_nn : (0 : ℝ≥0) < Real.toNNReal y := Real.toNNReal_pos.mpr hy_pos
      have hiff : Real.toNNReal y ≤ Real.toNNReal z ↔ y ≤ z := by
        refine ⟨fun h ↦ ?_, fun h ↦ Real.toNNReal_le_toNNReal h⟩
        have hz_pos : 0 < z := Real.toNNReal_pos.mp (lt_of_lt_of_le hy_nn h)
        rwa [← Real.coe_toNNReal y hy_pos.le, ← Real.coe_toNNReal z hz_pos.le, NNReal.coe_le_coe]
      simp only [mem_preimage, mem_Ici, hiff, mem_union, mem_singleton_iff, mem_Ioi,
        le_iff_eq_or_lt, eq_comm]
    have hle_exp : expMeasure Λ ({y} ∪ Set.Ioi y) ≤ expMeasure Λ (Set.Ioi y) := by
      calc expMeasure Λ ({y} ∪ Set.Ioi y)
          ≤ expMeasure Λ {y} + expMeasure Λ (Set.Ioi y) := measure_union_le _ _
        _ = expMeasure Λ (Set.Ioi y) := by rw [measure_singleton y, zero_add]
    have hunion_exp : expMeasure Λ ({y} ∪ Set.Ioi y) = expMeasure Λ (Set.Ioi y) :=
      le_antisymm hle_exp (measure_mono subset_union_right)
    change TauCeti.Probability.nnrealExpMeasure Λ {x : ℝ≥0 | k + 1 < geomStep q x} = _
    rw [hset, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Ici, hpre,
      hunion_exp, TauCeti.Probability.measure_Ioi_expMeasure hΛ y,
      ite_eq_left_of_eq_true _ _ (eq_true hy_pos.le)]
    have hexp : -(Λ * y) = ((k + 1 : ℕ) : ℝ) * Real.log (1 - p) := by
      dsimp only [y, q]
      field_simp [hΛ.ne']
    rw [hexp, Real.exp_natCast_mul, Real.exp_log h1p]

private lemma nnrealExpMeasure_eq_geomStep {Λ p : ℝ} (hΛ : 0 < Λ) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    TauCeti.Probability.nnrealExpMeasure Λ
      {x : ℝ≥0 | geomStep (-Real.log (1 - p) / Λ) x = m + 1} =
      ENNReal.ofReal ((1 - p) ^ m * p) := by
  let q := -Real.log (1 - p) / Λ
  have hsplit : {x : ℝ≥0 | m < geomStep q x} =
      {x : ℝ≥0 | geomStep q x = m + 1} ∪ {x : ℝ≥0 | m + 1 < geomStep q x} := by
    ext x; simp only [mem_ofPred_eq, mem_union]; omega
  have hdisj : Disjoint {x : ℝ≥0 | geomStep q x = m + 1} {x : ℝ≥0 | m + 1 < geomStep q x} := by
    rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
  have hm2 : MeasurableSet {x : ℝ≥0 | m + 1 < geomStep q x} :=
    measurable_geomStep q (measurableSet_Ioi)
  have hunion := measure_union (μ := TauCeti.Probability.nnrealExpMeasure Λ) hdisj hm2
  rw [← hsplit, nnrealExpMeasure_lt_geomStep hΛ hp0 hp1 m,
    nnrealExpMeasure_lt_geomStep hΛ hp0 hp1 (m + 1)] at hunion
  have h1p : 0 ≤ 1 - p := (sub_pos.mpr hp1).le
  have hreal : (1 - p) ^ m = (1 - p) ^ m * p + (1 - p) ^ (m + 1) := by ring
  rw [hreal, ENNReal.ofReal_add (mul_nonneg (pow_nonneg h1p m) hp0.le) (pow_nonneg h1p _)] at hunion
  exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hunion).symm

private noncomputable def discArrival (q : ℝ) (n : ℕ) (τ : ℕ → ℝ≥0) : ℕ :=
  ∑ i ∈ Finset.range n, geomStep q (τ i)

private lemma coe_discArrival (q : ℝ) (n : ℕ) (τ : ℕ → ℝ≥0) :
    (discArrival q n τ : ℝ≥0) =
      TauCeti.Probability.arrival (fun k τ' ↦ (geomStep q (τ' k) : ℝ≥0)) n τ := by
  simp [discArrival, TauCeti.Probability.arrival_def]

private noncomputable def discRenewal (q : ℝ) (r : ℕ) (τ : ℕ → ℝ≥0) : ℕ :=
  TauCeti.Probability.renewalCountNat (fun k τ' ↦ (geomStep q (τ' k) : ℝ≥0)) (r : ℝ≥0) τ

private lemma tendsto_arrival_geomStep (q : ℝ) (τ : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k τ' ↦ (geomStep q (τ' k) : ℝ≥0)) n τ)
      atTop atTop :=
  TauCeti.Probability.tendsto_arrival_atTop_of_frequently_le zero_lt_one
    (Eventually.of_forall fun k ↦ by exact_mod_cast one_le_geomStep q (τ k)).frequently

private lemma discRenewal_eq_iff (q : ℝ) (r m : ℕ) (τ : ℕ → ℝ≥0) :
    discRenewal q r τ = m ↔ discArrival q m τ ≤ r ∧ r < discArrival q (m + 1) τ := by
  rw [discRenewal, TauCeti.Probability.renewalCountNat_eq_iff (tendsto_arrival_geomStep q τ),
    ← coe_discArrival, ← coe_discArrival]
  exact_mod_cast Iff.rfl

private lemma discRenewal_zero (q : ℝ) (τ : ℕ → ℝ≥0) : discRenewal q 0 τ = 0 :=
  (discRenewal_eq_iff q 0 0 τ).mpr ⟨by simp [discArrival], by
    simpa [discArrival] using Nat.zero_lt_one.trans_le (one_le_geomStep q (τ 0))⟩

private lemma discRenewal_succ_eq_or_succ (q : ℝ) (r : ℕ) (τ : ℕ → ℝ≥0) :
    discRenewal q (r + 1) τ = discRenewal q r τ ∨
      discRenewal q (r + 1) τ = discRenewal q r τ + 1 := by
  let m := discRenewal q r τ
  obtain ⟨h1, h2⟩ := (discRenewal_eq_iff q r m τ).mp rfl
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h2) with hlt | heq
  · exact Or.inl ((discRenewal_eq_iff q (r + 1) m τ).mpr ⟨Nat.le_succ_of_le h1, hlt⟩)
  · refine Or.inr ((discRenewal_eq_iff q (r + 1) (m + 1) τ).mpr ⟨heq.symm.le, ?_⟩)
    rw [discArrival, Finset.sum_range_succ, ← discArrival, ← heq]
    have := one_le_geomStep q (τ (m + 1))
    omega

private lemma measurable_discRenewal (q : ℝ) (r : ℕ) : Measurable (discRenewal q r) :=
  TauCeti.Probability.measurable_renewalCountNat
    (fun k ↦ measurable_from_nat.comp ((measurable_geomStep q).comp (measurable_pi_apply k))) _

private def cumJumps (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cumJumps b r + if b r then 1 else 0

private def lastJumpTime (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if b r then r + 1 else lastJumpTime b r

private lemma lastJumpTime_le (b : ℕ → Bool) : ∀ r : ℕ, lastJumpTime b r ≤ r
  | 0 => le_rfl
  | r + 1 => by
    dsimp only [lastJumpTime]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (lastJumpTime_le b r)

private def expCoordSet (q : ℝ) (b : ℕ → Bool) : ℕ → ℕ → Set ℝ≥0
  | 0, 0 => {x | 0 < geomStep q x}
  | 0, _ + 1 => Set.univ
  | r + 1, k =>
    let K := cumJumps b r
    let L := lastJumpTime b r
    if b r then
      if k < K then expCoordSet q b r k
      else if k = K then {x | geomStep q x = r - L + 1}
      else if k = K + 1 then {x | 0 < geomStep q x}
      else Set.univ
    else
      if k < K then expCoordSet q b r k
      else if k = K then {x | r + 1 - L < geomStep q x}
      else Set.univ

private lemma expCoordSet_at_cumJumps (q : ℝ) (b : ℕ → Bool) :
    ∀ r : ℕ, expCoordSet q b r (cumJumps b r) = {x | r - lastJumpTime b r < geomStep q x}
  | 0 => rfl
  | r + 1 => by
    dsimp only [expCoordSet, cumJumps, lastJumpTime]
    by_cases hbr : b r <;> simp [hbr]

private lemma measurableSet_expCoordSet (q : ℝ) (b : ℕ → Bool) :
    ∀ r k : ℕ, MeasurableSet (expCoordSet q b r k)
  | 0, 0 => measurable_geomStep q measurableSet_Ioi
  | 0, _ + 1 => MeasurableSet.univ
  | r + 1, k => by
    dsimp only [expCoordSet]
    by_cases hbr : b r
    · simp only [hbr, ↓reduceIte]
      split_ifs
      · exact measurableSet_expCoordSet q b r k
      · exact measurable_geomStep q (measurableSet_singleton _)
      · exact measurable_geomStep q measurableSet_Ioi
      · exact MeasurableSet.univ
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact measurableSet_expCoordSet q b r k
      · exact measurable_geomStep q measurableSet_Ioi
      · exact MeasurableSet.univ

private lemma discArrival_eq_lastJumpTime (q : ℝ) (b : ℕ → Bool) :
    ∀ (r : ℕ) {τ : ℕ → ℝ≥0},
      (∀ k ∈ Finset.range (cumJumps b r), τ k ∈ expCoordSet q b r k) →
      discArrival q (cumJumps b r) τ = lastJumpTime b r
  | 0, _, _ => rfl
  | r + 1, τ, hτ => by
    let K := cumJumps b r
    have hL : lastJumpTime b r ≤ r := lastJumpTime_le b r
    by_cases hbr : b r
    · have hK1 : cumJumps b (r + 1) = K + 1 := by simp [cumJumps, hbr, K]
      have hprev : ∀ k ∈ Finset.range K, τ k ∈ expCoordSet q b r k := fun k hk ↦ by
        have hk' := hτ k (by rw [hK1]; exact Finset.mem_range.mpr (Nat.lt_succ_of_lt
          (Finset.mem_range.mp hk)))
        simpa [expCoordSet, hbr, Finset.mem_range.mp hk, K] using hk'
      have htop := hτ K (by rw [hK1]; exact Finset.self_mem_range_succ K)
      simp only [expCoordSet, hbr, lt_irrefl, ↓reduceIte, mem_ofPred_eq, K] at htop
      rw [hK1, discArrival, Finset.sum_range_succ, ← discArrival,
        discArrival_eq_lastJumpTime q b r hprev, htop]
      simp only [lastJumpTime, hbr, ↓reduceIte]
      omega
    · have hK0 : cumJumps b (r + 1) = K := by simp [cumJumps, hbr, K]
      have hprev : ∀ k ∈ Finset.range K, τ k ∈ expCoordSet q b r k := fun k hk ↦ by
        have hk' := hτ k (by rwa [hK0])
        simpa [expCoordSet, hbr, Finset.mem_range.mp hk, K] using hk'
      rw [hK0, discArrival_eq_lastJumpTime q b r hprev]
      simp [lastJumpTime, hbr]

private lemma discRenewal_prefix_eq_pi (q : ℝ) (b : ℕ → Bool) :
    ∀ r : ℕ, {τ : ℕ → ℝ≥0 | ∀ j ≤ r, discRenewal q j τ = cumJumps b j} =
      Set.pi (Finset.range (cumJumps b r + 1)) (expCoordSet q b r)
  | 0 => by
    ext τ
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio, Nat.le_zero,
      forall_eq, discRenewal_zero, cumJumps, zero_add]
    refine ⟨fun _ k hk ↦ ?_, fun _ ↦ trivial⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact Nat.zero_lt_one.trans_le (one_le_geomStep q (τ 0))
  | r + 1 => by
    have hstep : {τ : ℕ → ℝ≥0 | ∀ j ≤ r + 1, discRenewal q j τ = cumJumps b j} =
        {τ : ℕ → ℝ≥0 | ∀ j ≤ r, discRenewal q j τ = cumJumps b j} ∩
          {τ : ℕ → ℝ≥0 | discRenewal q (r + 1) τ = cumJumps b (r + 1)} := by
      ext τ; simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (r + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ j hj ↦ (Nat.le_succ_iff.mp hj).elim (h1 j) (fun heq ↦ heq ▸ h2)⟩
    rw [hstep, discRenewal_prefix_eq_pi q b r]
    let K := cumJumps b r
    let L := lastJumpTime b r
    have hL : L ≤ r := lastJumpTime_le b r
    ext τ
    simp only [mem_inter_iff, Set.mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq]
    by_cases hbr : b r
    · have hK1 : cumJumps b (r + 1) = K + 1 := by simp [cumJumps, hbr, K]
      rw [hK1]
      refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
      · have hprev : ∀ m ∈ Finset.range K, τ m ∈ expCoordSet q b r m :=
          fun m hm ↦ h1 m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))
        have harr : discArrival q K τ = L := discArrival_eq_lastJumpTime q b r hprev
        have htop_old : r - L < geomStep q (τ K) := by
          have := h1 K (Nat.lt_succ_self K)
          rwa [expCoordSet_at_cumJumps] at this
        have h2' := (discRenewal_eq_iff q (r + 1) (K + 1) τ).mp h2
        rw [discArrival, Finset.sum_range_succ, ← discArrival, harr] at h2'
        dsimp only [expCoordSet]
        simp only [hbr, ↓reduceIte]
        split_ifs with hk1 hk2 hk3
        · exact h1 k (Nat.lt_succ_of_lt hk1)
        · subst hk2; simp only [mem_ofPred_eq]
          have h2_left : L + geomStep q (τ K) ≤ r + 1 := h2'.1
          change r - L < geomStep q (τ K) at htop_old
          change geomStep q (τ K) = r - L + 1
          omega
        · subst hk3
          exact Nat.zero_lt_one.trans_le (one_le_geomStep q (τ (K + 1)))
        · trivial
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have hk' := h k (by omega)
          simpa [expCoordSet, hbr, hlt, K] using hk'
        · have hk' := h K (by omega)
          simp only [expCoordSet, hbr, lt_irrefl, ↓reduceIte, mem_ofPred_eq, K] at hk'
          rw [expCoordSet_at_cumJumps, mem_ofPred_eq]
          omega
      · have hprev : ∀ m ∈ Finset.range (K + 1), τ m ∈ expCoordSet q b (r + 1) m :=
          fun m hm ↦ h m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))
        have harr : discArrival q (K + 1) τ = r + 1 := by
          have := discArrival_eq_lastJumpTime q b (r + 1) (by rwa [hK1])
          simpa [hK1, lastJumpTime, hbr] using this
        rw [discRenewal_eq_iff, harr]
        refine ⟨le_rfl, ?_⟩
        rw [discArrival, Finset.sum_range_succ, ← discArrival, harr]
        have := one_le_geomStep q (τ (K + 1))
        omega
    · have hK0 : cumJumps b (r + 1) = K := by simp [cumJumps, hbr, K]
      rw [hK0]
      refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
      · have hprev : ∀ m ∈ Finset.range K, τ m ∈ expCoordSet q b r m :=
          fun m hm ↦ h1 m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))
        have harr : discArrival q K τ = L := discArrival_eq_lastJumpTime q b r hprev
        have h2' := (discRenewal_eq_iff q (r + 1) K τ).mp h2
        rw [harr, discArrival, Finset.sum_range_succ, ← discArrival, harr] at h2'
        dsimp only [expCoordSet]
        simp only [hbr, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hk1 hk2
        · exact h1 k (Nat.lt_succ_of_lt hk1)
        · subst hk2; simp only [mem_ofPred_eq]
          have h2_right : r + 1 < L + geomStep q (τ K) := h2'.2
          change r + 1 - L < geomStep q (τ K)
          omega
        · trivial
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have hk' := h k (Nat.lt_succ_of_lt hlt)
          simpa [expCoordSet, hbr, hlt, K] using hk'
        · have hk' := h K (Nat.lt_succ_self K)
          simp only [expCoordSet, hbr, Bool.false_eq_true, lt_irrefl, ↓reduceIte,
            mem_ofPred_eq, K] at hk'
          rw [expCoordSet_at_cumJumps, mem_ofPred_eq]
          omega
      · have hprev : ∀ m ∈ Finset.range K, τ m ∈ expCoordSet q b r m := fun m hm ↦ by
          have hm_lt := Finset.mem_range.mp hm
          simpa [expCoordSet, hbr, hm_lt, K] using h m (Nat.lt_succ_of_lt hm_lt)
        have harr : discArrival q K τ = L := discArrival_eq_lastJumpTime q b r hprev
        have htop := h K (Nat.lt_succ_self K)
        simp only [expCoordSet, hbr, Bool.false_eq_true, lt_irrefl, ↓reduceIte,
          mem_ofPred_eq, K] at htop
        rw [discRenewal_eq_iff, harr, discArrival, Finset.sum_range_succ, ← discArrival, harr]
        have htop' : r + 1 - L < geomStep q (τ K) := htop
        omega

private lemma measure_discRenewal_prefix {Λ p : ℝ} (hΛ : 0 < Λ) (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ → Bool) :
    ∀ r : ℕ,
      let q := -Real.log (1 - p) / Λ
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ)
        {τ : ℕ → ℝ≥0 | ∀ j ≤ r, discRenewal q j τ = cumJumps b j} =
        ∏ i ∈ Finset.range r, ENNReal.ofReal (if b i then p else 1 - p)
  | 0 => by
    have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ) :=
      TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
    intro q
    have huniv : {τ : ℕ → ℝ≥0 | ∀ j ≤ 0, discRenewal q j τ = cumJumps b j} = Set.univ := by
      ext τ; simp [discRenewal_zero, cumJumps]
    change (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ)
      {τ : ℕ → ℝ≥0 | ∀ j ≤ 0, discRenewal q j τ = cumJumps b j} = _
    rw [huniv, measure_univ]
    simp
  | r + 1 => by
    have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ) :=
      TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
    intro q
    have ih := measure_discRenewal_prefix hΛ hp0 hp1 b r
    dsimp only at ih
    let μ := TauCeti.Probability.nnrealExpMeasure Λ
    let K := cumJumps b r
    let L := lastJumpTime b r
    have hL : L ≤ r := lastJumpTime_le b r
    rw [discRenewal_prefix_eq_pi q b r, Measure.infinitePi_pi _ (fun k _ ↦
      measurableSet_expCoordSet q b r k), Finset.prod_range_succ, expCoordSet_at_cumJumps,
      nnrealExpMeasure_lt_geomStep hΛ hp0 hp1] at ih
    rw [discRenewal_prefix_eq_pi q b (r + 1), Measure.infinitePi_pi _ (fun k _ ↦
      measurableSet_expCoordSet q b (r + 1) k), Finset.prod_range_succ]
    by_cases hbr : b r
    · have hK1 : cumJumps b (r + 1) = K + 1 := by simp [cumJumps, hbr, K]
      rw [hK1, Finset.prod_range_succ, Finset.prod_range_succ]
      have hpref : (∏ x ∈ Finset.range K, μ (expCoordSet q b (r + 1) x)) =
          ∏ x ∈ Finset.range K, μ (expCoordSet q b r x) :=
        Finset.prod_congr rfl fun x hx ↦ by
          simp [expCoordSet, hbr, Finset.mem_range.mp hx, K]
      have hmid : μ (expCoordSet q b (r + 1) K) = ENNReal.ofReal ((1 - p) ^ (r - L) * p) := by
        have hset : expCoordSet q b (r + 1) K = {x | geomStep q x = (r - L) + 1} := by
          simp [expCoordSet, hbr, K, L]
        rw [hset]
        exact nnrealExpMeasure_eq_geomStep hΛ hp0 hp1 (r - L)
      have hlast : μ (expCoordSet q b (r + 1) (K + 1)) = 1 := by
        have hset : expCoordSet q b (r + 1) (K + 1) = {x | 0 < geomStep q x} := by
          simp [expCoordSet, hbr, K]
        rw [hset, nnrealExpMeasure_lt_geomStep hΛ hp0 hp1 0]
        simp
      rw [hpref, hmid, hlast, mul_one,
        ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr hp1).le _), ← mul_assoc, ih]
      simp [hbr]
    · have hK0 : cumJumps b (r + 1) = K := by simp [cumJumps, hbr, K]
      rw [hK0, Finset.prod_range_succ]
      have hpref : (∏ x ∈ Finset.range K, μ (expCoordSet q b (r + 1) x)) =
          ∏ x ∈ Finset.range K, μ (expCoordSet q b r x) :=
        Finset.prod_congr rfl fun x hx ↦ by
          simp [expCoordSet, hbr, Finset.mem_range.mp hx, K]
      have hlast : μ (expCoordSet q b (r + 1) K) = ENNReal.ofReal ((1 - p) ^ (r - L + 1)) := by
        have hset : expCoordSet q b (r + 1) K = {x | r - L + 1 < geomStep q x} := by
          have hsub : r + 1 - L = r - L + 1 := by omega
          simp [expCoordSet, hbr, K, L, hsub]
        rw [hset]
        exact nnrealExpMeasure_lt_geomStep hΛ hp0 hp1 (r - L + 1)
      rw [hpref, hlast, pow_succ,
        ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr hp1).le _), ← mul_assoc, ih]
      simp [hbr]

private noncomputable def unifCoordSet {S : Type*} [Fintype S] (e : Fin (Fintype.card S) ≃ S)
    (R : Matrix S S ℝ) (b : ℕ → Bool) (w : ℕ → S) : ℕ → ℕ → Set ℝ
  | 0, _ => Set.univ
  | r + 1, k =>
    if b r then
      if k = cumJumps b r then (stepCDF e R (w r)) ⁻¹' {w (r + 1)}
      else unifCoordSet e R b w r k
    else unifCoordSet e R b w r k

private lemma measurableSet_unifCoordSet {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ}
    (hR : IsStochasticMatrix R) (b : ℕ → Bool) (w : ℕ → S) :
    ∀ r k : ℕ, MeasurableSet (unifCoordSet e R b w r k)
  | 0, _ => MeasurableSet.univ
  | r + 1, k => by
    dsimp only [unifCoordSet]
    split_ifs
    · exact measurable_stepCDF e hR _ MeasurableSet.of_discrete
    · exact measurableSet_unifCoordSet e hR b w r k
    · exact measurableSet_unifCoordSet e hR b w r k

private lemma cdfTraj_subord_prefix_measure {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) (x₀ : S) (b : ℕ → Bool) (w : ℕ → S)
    (hw0 : w 0 = x₀) :
    ∀ r : ℕ,
      ((∀ i < r, b i = false → w i = w (i + 1)) →
        {u : ℕ → ℝ | ∀ j ≤ r, cdfTraj e R x₀ u (cumJumps b j) = w j} =
          Set.pi (Finset.range (cumJumps b r)) (unifCoordSet e R b w r)) ∧
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
        {u : ℕ → ℝ | ∀ j ≤ r, cdfTraj e R x₀ u (cumJumps b j) = w j} =
        ∏ i ∈ Finset.range r,
          ENNReal.ofReal (if b i then R (w i) (w (i + 1)) else if w i = w (i + 1) then 1 else 0)
  | 0 => by
    have huniv : {u : ℕ → ℝ | ∀ j ≤ 0, cdfTraj e R x₀ u (cumJumps b j) = w j} = Set.univ := by
      ext u; simp [cdfTraj, cumJumps, hw0]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rw [huniv]; simp [cumJumps]
    · rw [huniv, measure_univ]; simp
  | r + 1 => by
    obtain ⟨hpi_r, hmeas_r⟩ := cdfTraj_subord_prefix_measure e hR x₀ b w hw0 r
    let μU := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
    let K := cumJumps b r
    have hstep : {u : ℕ → ℝ | ∀ j ≤ r + 1, cdfTraj e R x₀ u (cumJumps b j) = w j} =
        {u : ℕ → ℝ | ∀ j ≤ r, cdfTraj e R x₀ u (cumJumps b j) = w j} ∩
          {u : ℕ → ℝ | cdfTraj e R x₀ u (cumJumps b (r + 1)) = w (r + 1)} := by
      ext u; simp only [mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (r + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ j hj ↦ (Nat.le_succ_iff.mp hj).elim (h1 j) (fun heq ↦ heq ▸ h2)⟩
    have hpi_step : (∀ i < r + 1, b i = false → w i = w (i + 1)) →
        {u : ℕ → ℝ | ∀ j ≤ r + 1, cdfTraj e R x₀ u (cumJumps b j) = w j} =
          Set.pi (Finset.range (cumJumps b (r + 1))) (unifCoordSet e R b w (r + 1)) := by
      intro hcompat
      have hcompat_r : ∀ i < r, b i = false → w i = w (i + 1) :=
        fun i hi ↦ hcompat i (Nat.lt_succ_of_lt hi)
      rw [hstep, hpi_r hcompat_r]
      by_cases hbr : b r
      · have hK1 : cumJumps b (r + 1) = K + 1 := by simp [cumJumps, hbr, K]
        rw [hK1]
        ext u
        simp only [mem_inter_iff, Set.mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · simpa [unifCoordSet, hbr, hlt.ne, K] using h1 k hlt
          · have hwr : cdfTraj e R x₀ u K = w r := by
              have hu_mem : u ∈ {u' | ∀ j ≤ r, cdfTraj e R x₀ u' (cumJumps b j) = w j} := by
                rw [hpi_r hcompat_r, Set.mem_pi]
                exact fun i hi ↦ h1 i (Finset.mem_range.mp hi)
              exact hu_mem r le_rfl
            simpa [unifCoordSet, hbr, K, cdfTraj, hwr] using h2
        · simpa [unifCoordSet, hbr, hk.ne, K] using h k (Nat.lt_succ_of_lt hk)
        · have hu_mem : u ∈ {u' | ∀ j ≤ r, cdfTraj e R x₀ u' (cumJumps b j) = w j} := by
            rw [hpi_r hcompat_r, Set.mem_pi]
            intro k hk
            have hk' : k < K := Finset.mem_range.mp hk
            simpa [unifCoordSet, hbr, hk'.ne, K] using h k (Nat.lt_succ_of_lt hk')
          have hwr : cdfTraj e R x₀ u K = w r := hu_mem r le_rfl
          have htop := h K (Nat.lt_succ_self K)
          simpa [unifCoordSet, hbr, K, cdfTraj, hwr] using htop
      · have hbr_f : b r = false := Bool.eq_false_iff.mpr hbr
        have hK0 : cumJumps b (r + 1) = K := by simp [cumJumps, hbr_f, K]
        have hwr_eq : w r = w (r + 1) := hcompat r (Nat.lt_succ_self r) hbr_f
        rw [hK0]
        ext u
        simp only [mem_inter_iff, Set.mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq,
          unifCoordSet, hbr_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ?_⟩⟩
        have hu_mem : u ∈ {u' | ∀ j ≤ r, cdfTraj e R x₀ u' (cumJumps b j) = w j} := by
          rw [hpi_r hcompat_r, Set.mem_pi]
          exact fun i hi ↦ h1 i (Finset.mem_range.mp hi)
        rw [← hwr_eq]
        exact hu_mem r le_rfl
    refine ⟨hpi_step, ?_⟩
    by_cases hcompat : ∀ i < r + 1, b i = false → w i = w (i + 1)
    · have hcompat_r : ∀ i < r, b i = false → w i = w (i + 1) :=
        fun i hi ↦ hcompat i (Nat.lt_succ_of_lt hi)
      rw [hpi_r hcompat_r, Measure.infinitePi_pi _ (fun k _ ↦
        measurableSet_unifCoordSet e hR b w r k)] at hmeas_r
      rw [hpi_step hcompat, Measure.infinitePi_pi _ (fun k _ ↦
        measurableSet_unifCoordSet e hR b w (r + 1) k), Finset.prod_range_succ]
      by_cases hbr : b r
      · have hK1 : cumJumps b (r + 1) = K + 1 := by simp [cumJumps, hbr, K]
        rw [hK1, Finset.prod_range_succ]
        have hpref : (∏ x ∈ Finset.range K,
            TauCeti.Probability.uniformMeasure 0 1 (unifCoordSet e R b w (r + 1) x)) =
            ∏ x ∈ Finset.range K,
              TauCeti.Probability.uniformMeasure 0 1 (unifCoordSet e R b w r x) :=
          Finset.prod_congr rfl fun x hx ↦ by
            simp [unifCoordSet, hbr, (Finset.mem_range.mp hx).ne, K]
        rw [hpref, hmeas_r]
        simp [unifCoordSet, hbr, K, uniformMeasure_preimage_stepCDF e hR]
      · have hbr_f : b r = false := Bool.eq_false_iff.mpr hbr
        have hK0 : cumJumps b (r + 1) = K := by simp [cumJumps, hbr_f, K]
        have hwr_eq : w r = w (r + 1) := hcompat r (Nat.lt_succ_self r) hbr_f
        rw [hK0]
        have hpref : (∏ x ∈ Finset.range K,
            TauCeti.Probability.uniformMeasure 0 1 (unifCoordSet e R b w (r + 1) x)) =
            ∏ x ∈ Finset.range K,
              TauCeti.Probability.uniformMeasure 0 1 (unifCoordSet e R b w r x) :=
          Finset.prod_congr rfl fun x _ ↦ by simp [unifCoordSet, hbr_f]
        rw [hpref, hmeas_r]
        simp [hbr_f, hwr_eq]
    · push Not at hcompat
      obtain ⟨i₀, hi₀, hbi₀, hwi₀⟩ := hcompat
      have hemp : {u : ℕ → ℝ | ∀ j ≤ r + 1, cdfTraj e R x₀ u (cumJumps b j) = w j} = ∅ := by
        ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hu
        have h1 := hu i₀ (by omega)
        have h2 := hu (i₀ + 1) (by omega)
        have hK_eq : cumJumps b (i₀ + 1) = cumJumps b i₀ := by simp [cumJumps, hbi₀]
        exact hwi₀ (h1.symm.trans (hK_eq ▸ h2))
      have hprod0 : (∏ i ∈ Finset.range (r + 1), ENNReal.ofReal
          (if b i then R (w i) (w (i + 1)) else if w i = w (i + 1) then 1 else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hi₀) (by simp [hbi₀, hwi₀])
      simp [hemp, hprod0]

private def extBool {r : ℕ} (β : Fin r → Bool) (i : ℕ) : Bool :=
  if h : i < r then β ⟨i, h⟩ else false

private lemma sum_prod_fin_bool :
    ∀ (r : ℕ) (f : Fin r → Bool → ℝ≥0∞),
      (∑ β : Fin r → Bool, ∏ i : Fin r, f i (β i)) = ∏ i : Fin r, (f i true + f i false)
  | 0, _ => by simp
  | r + 1, f => by
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    have h1 : ∀ z : Bool, (∑ x : Fin r → Bool, f 0 z * ∏ i : Fin r, f i.succ (x i)) =
        f 0 z * ∑ x : Fin r → Bool, ∏ i : Fin r, f i.succ (x i) :=
      fun _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Fintype.sum_bool, h1 true, h1 false, ← add_mul, sum_prod_fin_bool r (fun i ↦ f i.succ)]

private lemma measurable_cdfTraj_discRenewal {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (e : Fin (Fintype.card S) ≃ S) {R : Matrix S S ℝ}
    (hR : IsStochasticMatrix R) (x₀ : S) (q : ℝ) :
    Measurable (fun (ω : (ℕ → ℝ) × (ℕ → ℝ≥0)) (r : ℕ) ↦
      cdfTraj e R x₀ ω.1 (discRenewal q r ω.2)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  have heval : Measurable (fun p : (ℕ → S) × ℕ ↦ p.1 p.2) := by
    refine measurable_to_countable' fun s ↦ ?_
    have heq : (fun p : (ℕ → S) × ℕ ↦ p.1 p.2) ⁻¹' {s} =
        ⋃ m : ℕ, ((fun y : ℕ → S ↦ y m) ⁻¹' {s}) ×ˢ {m} := by ext ⟨y, m⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦
      (measurable_pi_apply m (measurableSet_singleton s)).prod (measurableSet_singleton m)
  exact heval.comp (((measurable_pi_iff.mpr (measurable_cdfTraj_coord e hR x₀)).comp
    measurable_fst).prodMk ((measurable_discRenewal q r).comp measurable_snd))

private lemma hasLaw_lazyThinning {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] (e : Fin (Fintype.card S) ≃ S)
    {R : Matrix S S ℝ} (hR : IsStochasticMatrix R) {Λ p : ℝ} (hΛ : 0 < Λ) (hp0 : 0 < p)
    (hp1 : p < 1) {P_lazy : Matrix S S ℝ} (hP_lazy : IsStochasticMatrix P_lazy)
    (hP_eq : P_lazy = (1 - p) • (1 : Matrix S S ℝ) + p • R) (x₀ : S) :
    let q := -Real.log (1 - p) / Λ
    HasLaw (fun (ω : (ℕ → ℝ) × (ℕ → ℝ≥0)) (r : ℕ) ↦ cdfTraj e R x₀ ω.1 (discRenewal q r ω.2))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP_lazy))
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
  intro q
  let μU := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let μE := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ
  have hmeas_all := measurable_cdfTraj_discRenewal e hR x₀ q
  have hmeas_X : ∀ r : ℕ,
      Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ≥0) ↦ cdfTraj e R x₀ ω.1 (discRenewal q r ω.2)) :=
    fun r ↦ (measurable_pi_apply r).comp hmeas_all
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac x₀)
    (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP_lazy)
    (fun r ↦ (hmeas_X r).aemeasurable)]
  intro r w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure (fun k ↦ (hmeas_X k).aemeasurable) w]
  by_cases hw0 : w 0 = x₀
  · have hdir : (Measure.dirac x₀ : Measure S) {w 0} = 1 := by simp [hw0]
    rw [hdir, one_mul]
    let wExt : ℕ → S := fun j ↦ if hj : j < r + 1 then w ⟨j, hj⟩ else x₀
    have hwExt0 : wExt 0 = x₀ := by simp [wExt, hw0]
    let rect : (Fin r → Bool) → Set ((ℕ → ℝ) × (ℕ → ℝ≥0)) := fun β ↦
      {u : ℕ → ℝ | ∀ j ≤ r, cdfTraj e R x₀ u (cumJumps (extBool β) j) = wExt j} ×ˢ
        {τ : ℕ → ℝ≥0 | ∀ j ≤ r, discRenewal q j τ = cumJumps (extBool β) j}
    have hunion : {ω : (ℕ → ℝ) × (ℕ → ℝ≥0) |
        ∀ i : Fin (r + 1), cdfTraj e R x₀ ω.1 (discRenewal q i.val ω.2) = w i} =
        ⋃ β : Fin r → Bool, rect β := by
      ext ⟨u, τ⟩
      simp only [mem_ofPred_eq, mem_iUnion, rect, mem_prod]
      refine ⟨fun h ↦ ?_, fun ⟨β, hu, hτ⟩ ⟨j, hj⟩ ↦ ?_⟩
      · let β₀ : Fin r → Bool := fun i ↦
          decide (discRenewal q (i.val + 1) τ = discRenewal q i.val τ + 1)
        have hτ_eq : ∀ j ≤ r, discRenewal q j τ = cumJumps (extBool β₀) j := by
          intro j hj; induction j with
          | zero => simp [discRenewal_zero, cumJumps]
          | succ j ih =>
            have hjr : j < r := Nat.lt_of_succ_le hj
            rw [cumJumps, ← ih hjr.le]
            simp only [extBool, hjr, ↓reduceDIte, β₀]
            rcases discRenewal_succ_eq_or_succ q j τ with heq | hsucc
            · have hne : discRenewal q (j + 1) τ ≠ discRenewal q j τ + 1 := by omega
              simp [heq]
            · simp [hsucc]
        refine ⟨β₀, fun j hj ↦ ?_, hτ_eq⟩
        have hj' : j < r + 1 := Nat.lt_succ_of_le hj
        have h1 := h ⟨j, hj'⟩
        simp only [wExt, dite_eq_left_of_eq_true (eq_true hj')]
        rwa [← hτ_eq j hj]
      · have hjle : j ≤ r := Nat.lt_succ_iff.mp hj
        have h1 := hu j hjle
        simp only [wExt, dite_eq_left_of_eq_true (eq_true hj)] at h1
        rwa [hτ j hjle]
    have hdisj : Pairwise (fun β₁ β₂ : Fin r → Bool ↦ Disjoint (rect β₁) (rect β₂)) := by
      intro β₁ β₂ hne
      rw [Set.disjoint_left]
      rintro ⟨u, τ⟩ ⟨_, hτ₁⟩ ⟨_, hτ₂⟩
      apply hne; ext ⟨i, hi⟩
      have hi1 := (hτ₁ i hi.le).symm.trans (hτ₂ i hi.le)
      have hi2 := (hτ₁ (i + 1) hi).symm.trans (hτ₂ (i + 1) hi)
      simp only [cumJumps, extBool, hi, ↓reduceDIte] at hi2
      rw [hi1] at hi2
      cases h1 : β₁ ⟨i, hi⟩ <;> cases h2 : β₂ ⟨i, hi⟩ <;> simp_all
    have hrect_meas : ∀ β : Fin r → Bool, MeasurableSet (rect β) := fun β ↦ by
      refine MeasurableSet.prod ?_ ?_
      · have heq : {u : ℕ → ℝ | ∀ j ≤ r, cdfTraj e R x₀ u (cumJumps (extBool β) j) = wExt j} =
            ⋂ j ∈ Finset.range (r + 1),
              (fun u ↦ cdfTraj e R x₀ u (cumJumps (extBool β) j)) ⁻¹' {wExt j} := by
          ext u; simp
        rw [heq]
        exact MeasurableSet.biInter (Finset.range (r + 1)).countable_toSet fun j _ ↦
          measurable_cdfTraj_coord e hR x₀ _ (measurableSet_singleton _)
      · rw [discRenewal_prefix_eq_pi]
        exact MeasurableSet.pi (Finset.range (cumJumps (extBool β) r + 1)).countable_toSet
          fun k _ ↦ measurableSet_expCoordSet q _ r k
    rw [hunion, measure_iUnion hdisj hrect_meas]
    have hterm : ∀ β : Fin r → Bool, (μU.prod μE) (rect β) =
        ∏ i : Fin r, ENNReal.ofReal
          (if β i then p * R (w i.castSucc) (w i.succ)
           else (1 - p) * (if w i.castSucc = w i.succ then 1 else 0)) := fun β ↦ by
      rw [Measure.prod_prod, (cdfTraj_subord_prefix_measure e hR x₀ (extBool β) wExt hwExt0 r).2,
        measure_discRenewal_prefix hΛ hp0 hp1 (extBool β) r, ← Finset.prod_mul_distrib,
        ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : i.val < r + 1 := Nat.lt_succ_of_lt i.isLt
      have hi2 : i.val + 1 < r + 1 := Nat.succ_lt_succ i.isLt
      have hw1 : wExt i.val = w i.castSucc := by
        simp only [wExt, dite_eq_left_of_eq_true (eq_true hi1)]; rfl
      have hw2 : wExt (i.val + 1) = w i.succ := by
        simp only [wExt, dite_eq_left_of_eq_true (eq_true hi2)]; rfl
      simp only [extBool, i.isLt, ↓reduceDIte, hw1, hw2]
      cases β i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by split_ifs <;> norm_num), mul_comm]
      · simp only [↓reduceIte]
        rw [← ENNReal.ofReal_mul (hR.nonneg _ _), mul_comm]
    rw [tsum_congr hterm, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]
    let F : Fin r → Bool → ℝ≥0∞ := fun i z ↦ ENNReal.ofReal
      (if z then p * R (w i.castSucc) (w i.succ)
       else (1 - p) * (if w i.castSucc = w i.succ then 1 else 0))
    change (∑ β : Fin r → Bool, ∏ i : Fin r, F i (β i)) = _
    rw [sum_prod_fin_bool r F]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [F, ↓reduceIte, Bool.false_eq_true,
      PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton,
      hP_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hnonneg1 : 0 ≤ p * R (w i.castSucc) (w i.succ) :=
      mul_nonneg hp0.le (hR.nonneg _ _)
    have hnonneg2 : 0 ≤ (1 - p) * (if w i.castSucc = w i.succ then (1 : ℝ) else 0) :=
      mul_nonneg (sub_pos.mpr hp1).le (by split_ifs <;> norm_num)
    rw [← ENNReal.ofReal_add hnonneg1 hnonneg2, add_comm]
  · have hdir : (Measure.dirac x₀ : Measure S) {w 0} = 0 := by simp [hw0]
    have hemp : {ω : (ℕ → ℝ) × (ℕ → ℝ≥0) |
        ∀ i : Fin (r + 1), cdfTraj e R x₀ ω.1 (discRenewal q i.val ω.2) = w i} = ∅ := by
      ext ⟨u, τ⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have h0 := h 0
      simp [discRenewal_zero, cdfTraj] at h0
      exact hw0 h0.symm
    simp [hdir, hemp]

/-! #### Exact Skorokhod path identity and convergence of scaled jump times -/

private noncomputable def scaledGeomTimes (c q : ℝ) (τ : ℕ → ℝ≥0) : ℕ → ℝ≥0 :=
  fun k ↦ Real.toNNReal c * (geomStep q (τ k) : ℝ≥0)

private lemma scaledGeomTimes_mem_goodJumpTimes {c : ℝ} (hc : 0 < c) (q : ℝ) (τ : ℕ → ℝ≥0) :
    scaledGeomTimes c q τ ∈ GoodJumpTimes := by
  have hc_nn : 0 < Real.toNNReal c := Real.toNNReal_pos.mpr hc
  refine ⟨fun k ↦ mul_pos hc_nn (by exact_mod_cast one_le_geomStep q (τ k)), ?_⟩
  rw [mem_nonexplosiveJumpTimes_iff]
  refine TauCeti.Probability.tendsto_arrival_atTop_of_frequently_le hc_nn
    (Eventually.of_forall fun k ↦ ?_).frequently
  simpa [scaledGeomTimes] using
    mul_le_mul_of_nonneg_left (by exact_mod_cast one_le_geomStep q (τ k) : (1 : ℝ≥0) ≤ _) hc_nn.le

private lemma timeScaleCadlag_discRenewal_eq_pureJumpPath {S : Type*} [TopologicalSpace S]
    {c : ℝ} (hc : 0 < c) (q : ℝ) (y : ℕ → S) (τ : ℕ → ℝ≥0) :
    timeScaleCadlag (1 / c) (one_div_nonneg.mpr hc.le) (fun r ↦ y (discRenewal q r τ)) =
      pureJumpPath y (scaledGeomTimes c q τ) := by
  have hgood := scaledGeomTimes_mem_goodJumpTimes hc q τ
  ext t
  rw [timeScaleCadlag_apply, pureJumpPath_apply_of_good y hgood t]
  congr 1
  have hnonexp_cts : Tendsto (fun n ↦
      TauCeti.Probability.arrival (fun k τ' ↦ τ' k) n (scaledGeomTimes c q τ)) atTop atTop :=
    mem_nonexplosiveJumpTimes_iff.mp hgood.2
  have hiff : ∀ m : ℕ, m ≤ discRenewal q ⌊(1 / c) * (t : ℝ)⌋₊ τ ↔
      m ≤ TauCeti.Probability.renewalCountNat (fun k τ' ↦ τ' k) t (scaledGeomTimes c q τ) := by
    intro m
    rw [discRenewal, TauCeti.Probability.le_renewalCountNat_iff (tendsto_arrival_geomStep q τ),
      TauCeti.Probability.le_renewalCountNat_iff hnonexp_cts, ← coe_discArrival]
    have harr_scale : TauCeti.Probability.arrival (fun k τ' ↦ τ' k) m (scaledGeomTimes c q τ) =
        Real.toNNReal c * (discArrival q m τ : ℝ≥0) := by
      simp [TauCeti.Probability.arrival_def, scaledGeomTimes, discArrival, Finset.mul_sum]
    rw [harr_scale, Nat.cast_le, Nat.le_floor_iff (mul_nonneg (one_div_nonneg.mpr hc.le)
      (NNReal.coe_nonneg t)), ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal c hc.le, one_div_mul_eq_div, le_div_iff₀' hc]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma tendsto_neg_log_one_sub_div :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - 0 : ℝ)⁻¹ * -1) 0 :=
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 h1
    have h3 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (-((1 - 0 : ℝ)⁻¹ * -1)) 0 := h2.neg
    simpa using h3
  simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero

/-- **Skorokhod $J_1$ weak convergence of time-scaled finite-state Markov chains to a CTMC**:
if `S` is a nonempty finite discrete metric Borel space, `Q` is a conservative Markov generator on
`S`, `c N > 0` tends to `0`, and `P N` are stochastic matrices satisfying
`(P N a b) / c N → Q a b` for all `a ≠ b`, then the time-scaled càdlàg path laws of `P N` started
at `x₀` converge weakly in `ProbabilityMeasure (SkorokhodSpace S)` to `ctmcPathLaw Q hQ x₀`. -/
theorem tendsto_timeScaledMarkovChain_ctmcPathLaw {S : Type*} [Fintype S] [Nonempty S]
    [MetricSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (x₀ : S)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {c : ℕ → ℝ} (hc_pos : ∀ N, 0 < c N) (hc_zero : Tendsto c atTop (𝓝 0))
    {P : ℕ → Matrix S S ℝ} (hP : ∀ N, IsStochasticMatrix (P N))
    (hlim : ∀ a b : S, a ≠ b → Tendsto (fun N ↦ P N a b / c N) atTop (𝓝 (Q a b))) :
    Tendsto
      (fun N ↦
        ((TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
            (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel (hP N))).map
            (timeScaleCadlag (1 / c N) (one_div_nonneg.mpr (hc_pos N).le))).toProbabilityMeasure)
      atTop
      (𝓝 (ctmcPathLaw Q hQ x₀).toProbabilityMeasure) := by
  classical
  have : SecondCountableTopology S := DiscreteTopology.secondCountableTopology_of_countable
  have : DiscreteMeasurableSpace S := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let Λ : ℝ := ctmcClockRate Q
  have hΛ : 0 < Λ := ctmcClockRate_pos hQ
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure Λ) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hΛ
  let P_Λ : Matrix S S ℝ := Matrix.uniformizedChain Q Λ
  have hP_Λ : IsStochasticMatrix P_Λ :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ (departureRate_le_ctmcClockRate Q)
  have hgen_all : ∀ a b : S,
      Tendsto (fun N ↦ (P N a b - (1 : Matrix S S ℝ) a b) / c N) atTop (𝓝 (Q a b)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hrowP : ∀ N, P N a a - 1 = -∑ y ∈ Finset.univ.erase a, P N a y := fun N ↦ by
        have := (hP N).row_sum a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at this
        linarith
      have hrowQ : Q a a = -∑ y ∈ Finset.univ.erase a, Q a y := by
        have := hQ.row_sum a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at this
        linarith
      simp only [Matrix.one_apply_eq, hrowP, neg_div, Finset.sum_div, hrowQ]
      exact (tendsto_finsetSum _ fun y hy ↦ hlim a y (Finset.ne_of_mem_erase hy).symm).neg
    · simpa [Matrix.one_apply_ne hab] using hlim a b hab
  let p_seq : ℕ → ℝ := fun N ↦ Λ * c N
  have hp_pos : ∀ N, 0 < p_seq N := fun N ↦ mul_pos hΛ (hc_pos N)
  have hp_zero : Tendsto p_seq atTop (𝓝 0) := by
    simpa [p_seq] using hc_zero.const_mul Λ
  let R_raw : ℕ → Matrix S S ℝ := fun N ↦ (1 : Matrix S S ℝ) + (p_seq N)⁻¹ • (P N - 1)
  have hR_raw_lim : ∀ a b : S, Tendsto (fun N ↦ R_raw N a b) atTop (𝓝 (P_Λ a b)) := by
    intro a b
    have heq : (fun N ↦ R_raw N a b) =
        fun N ↦ (1 : Matrix S S ℝ) a b + Λ⁻¹ * ((P N a b - (1 : Matrix S S ℝ) a b) / c N) := by
      ext N; dsimp only [R_raw, p_seq, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]
      field_simp [hΛ.ne', (hc_pos N).ne']
    rw [heq]
    change Tendsto _ atTop (𝓝 (Matrix.uniformizedChain Q Λ a b))
    rw [Matrix.uniformizedChain_apply]
    exact ((hgen_all a b).const_mul Λ⁻¹).const_add _
  have hP_Λ_diag_pos : ∀ a : S, 0 < P_Λ a a := fun a ↦ by
    change 0 < Matrix.uniformizedChain Q Λ a a
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate]
    have hdep := Matrix.departureRate_le_maxDepartureRate Q a
    have hΛ_eq : Λ = Matrix.maxDepartureRate Q + 1 := ctmcClockRate_eq Q
    have hΛ' : 0 < Matrix.maxDepartureRate Q + 1 := hΛ_eq ▸ hΛ
    rw [hΛ_eq, inv_mul_eq_div, neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hΛ']
    linarith
  have hR_ev_stoch : ∀ᶠ N in atTop, IsStochasticMatrix (R_raw N) ∧ p_seq N < 1 := by
    have hdiag_ev : ∀ᶠ N in atTop, ∀ a : S, 0 ≤ R_raw N a a :=
      eventually_all.mpr fun a ↦
        ((hR_raw_lim a a).eventually (lt_mem_nhds (hP_Λ_diag_pos a))).mono fun _ h ↦
          le_of_lt h
    filter_upwards [hdiag_ev, hp_zero.eventually (gt_mem_nhds zero_lt_one)] with N hdiag hp1
    refine ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, hp1⟩
    · by_cases hab : a = b
      · exact hab ▸ hdiag a
      · simp only [R_raw, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne hab, sub_zero, zero_add, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (hp_pos N).le) ((hP N).nonneg a b)
    · simp only [R_raw, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, (hP N).row_sum a]
      have h1 : (∑ x : S, (1 : Matrix S S ℝ) a x) = 1 := by simp [Matrix.one_apply]
      rw [h1, sub_self, mul_zero, add_zero]
  let R_seq : ℕ → Matrix S S ℝ := fun N ↦ if IsStochasticMatrix (R_raw N) then R_raw N else P_Λ
  have hR_seq : ∀ N, IsStochasticMatrix (R_seq N) := fun N ↦ by
    dsimp only [R_seq]; split_ifs with h <;> assumption
  have hR_seq_lim : ∀ a b : S, Tendsto (fun N ↦ R_seq N a b) atTop (𝓝 (P_Λ a b)) := fun a b ↦
    (hR_raw_lim a b).congr' (hR_ev_stoch.mono fun N hN ↦ by
      dsimp only [R_seq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hN.1)])
  let q_seq : ℕ → ℝ := fun N ↦
    if p_seq N < 1 then -Real.log (1 - p_seq N) / Λ else c N
  have hq_ratio : Tendsto (fun N ↦ q_seq N / c N) atTop (𝓝 1) := by
    have hp_nhds : Tendsto p_seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp_zero, Eventually.of_forall fun N ↦ (hp_pos N).ne'⟩
    have hcomp := tendsto_neg_log_one_sub_div.comp hp_nhds
    refine hcomp.congr' (hR_ev_stoch.mono fun N hN ↦ ?_)
    dsimp only [Function.comp_apply, q_seq, p_seq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hN.2), div_div]
  have hq_ev_pos : ∀ᶠ N in atTop, 0 < q_seq N := by
    filter_upwards [hR_ev_stoch] with N hN
    simp only [q_seq, hN.2, ↓reduceIte]
    exact div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hN.2) (by linarith [hp_pos N]))) hΛ
  have hτ_lim : ∀ τ : ℕ → ℝ≥0, Tendsto (fun N ↦ scaledGeomTimes (c N) (q_seq N) τ) atTop (𝓝 τ) := by
    intro τ
    rw [tendsto_pi_nhds]
    intro k
    have hreal : Tendsto (fun N ↦ c N * (geomStep (q_seq N) (τ k) : ℝ)) atTop (𝓝 (τ k : ℝ)) := by
      have hinv : Tendsto (fun N ↦ c N / q_seq N) atTop (𝓝 1) := by
        simpa [inv_div] using hq_ratio.inv₀ one_ne_zero
      have hlow : Tendsto (fun N ↦ (τ k : ℝ) * (c N / q_seq N)) atTop (𝓝 (τ k : ℝ)) := by
        simpa using hinv.const_mul (τ k : ℝ)
      have hhigh : Tendsto (fun N ↦ (τ k : ℝ) * (c N / q_seq N) + c N) atTop (𝓝 (τ k : ℝ)) := by
        simpa using hlow.add hc_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
        (hq_ev_pos.mono fun N hqN ↦ ?_) (hq_ev_pos.mono fun N hqN ↦ ?_)
      · have hlt := Nat.lt_floor_add_one ((τ k : ℝ) / q_seq N)
        have hmul := mul_lt_mul_of_pos_left hlt (hc_pos N)
        have hrew : c N * ((τ k : ℝ) / q_seq N) = (τ k : ℝ) * (c N / q_seq N) := by ring
        rw [← hrew]
        exact hmul.le.trans_eq (by simp [geomStep])
      · have hle := Nat.floor_le (div_nonneg (NNReal.coe_nonneg (τ k)) hqN.le)
        have hmul := mul_le_mul_of_nonneg_left hle (hc_pos N).le
        have hrew : c N * ((τ k : ℝ) / q_seq N) = (τ k : ℝ) * (c N / q_seq N) := by ring
        calc c N * (geomStep (q_seq N) (τ k) : ℝ)
            = c N * (⌊(τ k : ℝ) / q_seq N⌋₊ : ℝ) + c N := by simp [geomStep]; ring
          _ ≤ (τ k : ℝ) * (c N / q_seq N) + c N := by linarith
    have hnn := continuous_real_toNNReal.continuousAt.tendsto.comp hreal
    rw [Real.toNNReal_coe] at hnn
    refine hnn.congr (fun N ↦ ?_)
    dsimp only [Function.comp_apply, scaledGeomTimes]
    rw [Real.toNNReal_mul (hc_pos N).le, Real.toNNReal_natCast]
  let μU := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let μE := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure Λ
  let μ₀ := μU.prod μE
  let Φ_N : ℕ → (ℕ → ℝ) × (ℕ → ℝ≥0) → SkorokhodSpace S := fun N ω ↦
    pureJumpPath (cdfTraj e (R_seq N) x₀ ω.1) (scaledGeomTimes (c N) (q_seq N) ω.2)
  let Φ_0 : (ℕ → ℝ) × (ℕ → ℝ≥0) → SkorokhodSpace S := fun ω ↦
    pureJumpPath (cdfTraj e P_Λ x₀ ω.1) ω.2
  have hmeas_ΦN : ∀ N, Measurable (Φ_N N) := fun N ↦ by
    refine measurable_pureJumpPath.comp (Measurable.prodMk ?_ ?_)
    · exact (measurable_pi_iff.mpr (measurable_cdfTraj_coord e (hR_seq N) x₀)).comp measurable_fst
    · refine measurable_pi_iff.mpr fun k ↦ ?_
      exact measurable_const.mul (measurable_from_nat.comp
        ((measurable_geomStep (q_seq N)).comp ((measurable_pi_apply k).comp measurable_snd)))
  have hmeas_Φ0 : Measurable Φ_0 :=
    measurable_pureJumpPath.comp
      (((measurable_pi_iff.mpr (measurable_cdfTraj_coord e hP_Λ x₀)).comp measurable_fst).prodMk
        measurable_snd)
  have hmap_Φ0 : μ₀.map Φ_0 = ctmcPathLaw Q hQ x₀ := by
    have hcomp : Φ_0 = Function.uncurry pureJumpPath ∘ Prod.map (cdfTraj e P_Λ x₀) id := rfl
    have hmeas_cdf : Measurable (cdfTraj e P_Λ x₀) :=
      measurable_pi_iff.mpr (measurable_cdfTraj_coord e hP_Λ x₀)
    rw [hcomp, ← Measure.map_map measurable_pureJumpPath (hmeas_cdf.prodMap measurable_id),
      ← Measure.map_prod_map μU μE hmeas_cdf measurable_id,
      (hasLaw_cdfTraj e hP_Λ x₀).map_eq, Measure.map_id, ctmcPathLaw_eq_map_prod Q hQ x₀ hP_Λ]
  have hae_Φ : ∀ᵐ ω ∂μ₀, Tendsto (fun N ↦ Φ_N N ω) atTop (𝓝 (Φ_0 ω)) := by
    have hae1 : ∀ᵐ ω : (ℕ → ℝ) × (ℕ → ℝ≥0) ∂μ₀,
        Tendsto (fun N ↦ cdfTraj e (R_seq N) x₀ ω.1) atTop (𝓝 (cdfTraj e P_Λ x₀ ω.1)) :=
      (Measure.quasiMeasurePreserving_fst (μ := μU) (ν := μE)).ae
        (ae_tendsto_cdfTraj e hR_seq hP_Λ hR_seq_lim x₀)
    have hae2 : ∀ᵐ ω : (ℕ → ℝ) × (ℕ → ℝ≥0) ∂μ₀, ω.2 ∈ GoodJumpTimes :=
      (Measure.quasiMeasurePreserving_snd (μ := μU) (ν := μE)).ae
        (ae_goodJumpTimes_infinitePi_nnrealExpMeasure hΛ)
    filter_upwards [hae1, hae2] with ω hω1 hω2
    exact tendsto_pureJumpPath_of_eventually_good hω2 hω1 (hτ_lim ω.2)
      (Eventually.of_forall fun N ↦ scaledGeomTimes_mem_goodJumpTimes (hc_pos N) (q_seq N) ω.2)
  let ν_N : ℕ → ProbabilityMeasure (SkorokhodSpace S) := fun N ↦
    ⟨μ₀.map (Φ_N N),
      (Measure.isProbabilityMeasure_map_iff (hmeas_ΦN N).aemeasurable).mpr inferInstance⟩
  have htendsto_ν : Tendsto ν_N atTop (𝓝 (ctmcPathLaw Q hQ x₀).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hint_N : ∀ N, (∫ x, f x ∂(ν_N N : Measure (SkorokhodSpace S))) =
        ∫ ω, f (Φ_N N ω) ∂μ₀ := fun N ↦
      integral_map (hmeas_ΦN N).aemeasurable f.continuous.aestronglyMeasurable
    have hint_0 : (∫ x, f x ∂((ctmcPathLaw Q hQ x₀).toProbabilityMeasure : Measure _)) =
        ∫ ω, f (Φ_0 ω) ∂μ₀ := by
      rw [Measure.coe_toProbabilityMeasure, ← hmap_Φ0,
        integral_map hmeas_Φ0.aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [hint_N, hint_0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun N ↦ (f.continuous.measurable.comp (hmeas_ΦN N)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun N ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Φ_N N ω))
      (hae_Φ.mono fun ω hω ↦ (f.continuous.tendsto _).comp hω)
  refine htendsto_ν.congr' (hR_ev_stoch.mono fun N hN ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.coe_toProbabilityMeasure]
  change μ₀.map (Φ_N N) =
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel (hP N))).map
      (timeScaleCadlag (1 / c N) (one_div_nonneg.mpr (hc_pos N).le))
  have hP_decomp : P N = (1 - p_seq N) • (1 : Matrix S S ℝ) + p_seq N • R_seq N := by
    have hR_eq : R_seq N = R_raw N := by
      dsimp only [R_seq]; exact ite_eq_left_of_eq_true _ _ (eq_true hN.1)
    rw [hR_eq]
    ext a b
    simp only [R_raw, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hpne : p_seq N ≠ 0 := (hp_pos N).ne'
    field_simp [hpne]
    ring
  have hq_eq : q_seq N = -Real.log (1 - p_seq N) / Λ := by
    dsimp only [q_seq]; exact ite_eq_left_of_eq_true _ _ (eq_true hN.2)
  have hlaw_N := hasLaw_lazyThinning e (hR_seq N) hΛ (hp_pos N) hN.2 (hP N) hP_decomp x₀
  have hpath_eq : Φ_N N =
      timeScaleCadlag (1 / c N) (one_div_nonneg.mpr (hc_pos N).le) ∘
        fun ω r ↦ cdfTraj e (R_seq N) x₀ ω.1 (discRenewal (q_seq N) r ω.2) := by
    ext ω t
    exact (congrArg (fun x : SkorokhodSpace S ↦ x t)
      (timeScaleCadlag_discRenewal_eq_pureJumpPath (hc_pos N) (q_seq N)
        (cdfTraj e (R_seq N) x₀ ω.1) ω.2)).symm
  have hmeas_traj := measurable_cdfTraj_discRenewal e (hR_seq N) x₀ (q_seq N)
  rw [hpath_eq, ← Measure.map_map (measurable_timeScaleCadlag _ _) hmeas_traj, hq_eq, hlaw_N.map_eq]

end DiscreteToCTMCConvergence

end ProbabilityTheory
