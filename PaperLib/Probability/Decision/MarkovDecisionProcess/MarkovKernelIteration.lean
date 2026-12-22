module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Iterated Markov Kernels and Multi-Step Conditional Expectations

This module develops multi-step iterated Markov transition kernels `ProbabilityTheory.markovPow`
and discrete-time multi-step conditional expectation identities for finite-state adapted Markov
processes:

1. **Iterated Markov kernels**:
   - `ProbabilityTheory.markovPow`: $m$-step iterated transition kernel $K^m : X \to
     \mathrm{PMF}\,X$, with `@[simp]` unfolding and finite-sum `ℝ`-mass recursion
     (`ProbabilityTheory.toReal_markovPow_succ`).
2. **Multi-step and two-step conditional expectation laws**:
   - `ProbabilityTheory.condExp_markovPow`: multi-step Markov conditional expectation identity
     $\mathbb{E}[f(Z_{k+m}) \mid \mathcal{F}_k] = \sum_{x'} K^m(Z_k, x') f(x')$ a.s., together
     with the canonical path-law specialization
     `ProbabilityTheory.condExp_eval_succ_markovChainLaw_ofPMF`.
   - `ProbabilityTheory.condExp_two_step_markovPow` and
     `ProbabilityTheory.condExp_mul_two_step_markovPow`: consecutive two-step conditional
     expectation identities across a $k_0$-step lag with bounded $\mathcal{F}_s$-measurable test
     factors.
3. **Domain-authentic two-state witness**:
   - `ProbabilityTheory.exists_nontrivial_markovPow_witness`: concrete `Fin 2` transition kernel
     witness verifying two-step transition probabilities and the canonical path-law conditional
     expectation formula.

## Main declarations

* `ProbabilityTheory.markovPow`, `ProbabilityTheory.markovPow_zero`,
  `ProbabilityTheory.markovPow_succ`, `ProbabilityTheory.toReal_markovPow_succ`
* `ProbabilityTheory.condExp_markovPow`,
  `ProbabilityTheory.condExp_eval_succ_markovChainLaw_ofPMF`,
  `ProbabilityTheory.condExp_two_step_markovPow`,
  `ProbabilityTheory.condExp_mul_two_step_markovPow`
* `ProbabilityTheory.exists_nontrivial_markovPow_witness`

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-- The $m$-step iterated transition kernel of a discrete-time Markov kernel $K : X \to
\mathrm{PMF}\,X$, defined recursively by $K^0(x) = \delta_x$ and $K^{m+1}(x) = K(x) \gg\!= K^m$. -/
def markovPow {X : Type*} (K : X → PMF X) : ℕ → X → PMF X
  | 0, x => PMF.pure x
  | m + 1, x => (K x).bind (markovPow K m)

/-- Zero-step iterated Markov kernel reduces to `PMF.pure`. -/
@[simp, grind =]
lemma markovPow_zero {X : Type*} (K : X → PMF X) (x : X) :
    markovPow K 0 x = PMF.pure x := by rfl

/-- Successor-step iterated Markov kernel unfolds via `PMF.bind`. -/
@[simp, grind =]
lemma markovPow_succ {X : Type*} (K : X → PMF X) (m : ℕ) (x : X) :
    markovPow K (m + 1) x = (K x).bind (markovPow K m) := by rfl

/-- Real transition probabilities of `markovPow K (m + 1)` expand as a finite Chapman–Kolmogorov
matrix product over a `Fintype` state space. -/
lemma toReal_markovPow_succ {X : Type*} [Fintype X] (K : X → PMF X) (m : ℕ) (x x' : X) :
    (markovPow K (m + 1) x x').toReal =
      ∑ y : X, (K x y).toReal * (markovPow K m y x').toReal := by
  simp only [markovPow_succ, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _))]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

private lemma measurable_of_discrete {X α : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [MeasurableSpace α] (f : X → α) : Measurable f :=
  fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _

private lemma integrable_comp_finite {Ω X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    {Z : Ω → X} (hZ : Measurable Z) (f : X → ℝ) :
    Integrable (fun ω ↦ f (Z ω)) P := by
  cases nonempty_fintype X
  have hmeas : StronglyMeasurable (fun ω ↦ f (Z ω)) :=
    ((measurable_of_discrete f).comp hZ).stronglyMeasurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ x : X, |f x|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ (Z ω))

private lemma condExp_finset_sum_ae {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change P[(0 : Ω → ℝ) | m] =ᵐ[P] (0 : Ω → ℝ)
    exact Filter.EventuallyEq.of_eq condExp_zero
  | @insert a s has ih =>
    have ha : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
      have hfn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
      rw [hfn]
      exact integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert has]
    rw [hfn]
    have hadd := condExp_add ha hs m
    filter_upwards [hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))] with ω h1 h2
    simp only [Pi.add_apply, Finset.sum_insert has] at h1 ⊢
    rw [h1, h2]

/-- **Multi-step Markov conditional expectation**: if an adapted finite-state process `Z`
satisfies the one-step conditional expectation formula with kernel `K`, then for every horizon
`m : ℕ` and observable `f : X → ℝ`, the conditional expectation of `f (Z (k + m))` given `ℱ k`
agrees almost everywhere with expectation under `markovPow K m (Z k)`. -/
theorem condExp_markovPow {Ω X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (K : X → PMF X)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (k m : ℕ) (f : X → ℝ) :
    P[fun ω ↦ f (Z (k + m) ω) | ℱ k] =ᵐ[P]
      fun ω ↦ ∑ x' : X, (markovPow K m (Z k ω) x').toReal * f x' := by
  classical
  induction m generalizing k f with
  | zero =>
    have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ f (Z k ω)) :=
      ((measurable_of_discrete f).comp (hZ k)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ f (Z k ω)) P :=
      integrable_comp_finite ((hZ k).mono (ℱ.le k) le_rfl) f
    have hce := condExp_of_stronglyMeasurable (ℱ.le k) hsm hint
    simp only [Nat.add_zero, markovPow_zero, PMF.pure_apply]
    refine Filter.EventuallyEq.of_eq (hce.trans ?_)
    ext ω
    symm
    calc
      ∑ x' : X, (if x' = Z k ω then (1 : ℝ≥0∞) else 0).toReal * f x' =
          ∑ x' : X, if x' = Z k ω then f x' else 0 := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        split_ifs <;> simp
      _ = f (Z k ω) := by simp
  | succ m ih =>
    let g : X → ℝ := fun y ↦ ∑ x' : X, (markovPow K m y x').toReal * f x'
    have hidx : (fun ω ↦ f (Z (k + (m + 1)) ω)) = fun ω ↦ f (Z ((k + 1) + m) ω) := by
      ext ω; congr 2; omega
    rw [hidx]
    have htower : P[fun ω ↦ f (Z ((k + 1) + m) ω) | ℱ k] =ᵐ[P]
        P[P[fun ω ↦ f (Z ((k + 1) + m) ω) | ℱ (k + 1)] | ℱ k] :=
      (condExp_condExp_of_le (ℱ.mono (Nat.le_succ k)) (ℱ.le (k + 1))).symm
    have hstep1 : P[P[fun ω ↦ f (Z ((k + 1) + m) ω) | ℱ (k + 1)] | ℱ k] =ᵐ[P]
        P[fun ω ↦ g (Z (k + 1) ω) | ℱ k] :=
      condExp_congr_ae (ih (k + 1) f)
    refine (htower.trans hstep1).trans ((hMarkov k g).mono fun ω hω ↦ ?_)
    rw [hω]
    simp only [g, toReal_markovPow_succ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- One-step conditional expectation formula for the canonical coordinate trajectory on
`ℕ → X` under `TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF K)` and `Filtration.piLE`. -/
theorem condExp_eval_succ_markovChainLaw_ofPMF {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype X] (ν : Measure X) [IsFiniteMeasure ν]
    (K : X → PMF X) (k : ℕ) (f : X → ℝ) :
    (TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF K))[
        fun ω ↦ f (ω (k + 1)) | Filtration.piLE k] =ᵐ[
          TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF K)]
      fun ω ↦ ∑ x' : X, (K (ω k) x').toReal * f x' := by
  classical
  set P := TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF K)
  set κ := Kernel.ofPMF K
  let B : X → Set (ℕ → X) := fun x' ↦ {y : ℕ → X | y 1 = x'}
  have hB : ∀ x' : X, MeasurableSet (B x') := fun x' ↦
    (DiscreteMeasurableSpace.forall_measurableSet {x'}).preimage (measurable_pi_apply 1)
  let ind : X → (ℕ → X) → ℝ := fun x' ↦
    ((TauCeti.Probability.shift X)^[k] ⁻¹' B x').indicator 1
  have hdecomp : (fun ω : ℕ → X ↦ f (ω (k + 1))) = fun ω ↦ ∑ x' : X, f x' * ind x' ω := by
    ext ω
    have hshift : ∀ x' : X, ind x' ω = if ω (k + 1) = x' then 1 else 0 := fun x' ↦ by
      simp only [ind, Set.indicator_apply, Set.mem_preimage,
        TauCeti.Probability.shift_iterate_apply, Pi.one_apply, B, Set.mem_ofPred_eq,
        Nat.add_comm 1 k]
    simp_rw [hshift, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hdecomp]
  have hint : ∀ x' ∈ (Finset.univ : Finset X), Integrable (fun ω ↦ f x' * ind x' ω) P :=
    fun x' _ ↦ ((integrable_const (1 : ℝ)).indicator
      ((hB x').preimage (TauCeti.Probability.measurable_shift_iterate k))).const_mul (f x')
  have hsum_ce := condExp_finset_sum_ae (m := Filtration.piLE k) Finset.univ hint
  have hterm : ∀ x' : X, P[fun ω ↦ f x' * ind x' ω | Filtration.piLE k] =ᵐ[P]
      fun ω ↦ (K (ω k) x').toReal * f x' := fun x' ↦ by
    have hsmul : P[fun ω ↦ f x' * ind x' ω | Filtration.piLE k] =ᵐ[P]
        fun ω ↦ f x' * P[ind x' | Filtration.piLE k] ω :=
      condExp_smul (f x') (ind x') (Filtration.piLE k)
    have hmarkov : P[ind x' | Filtration.piLE k] =ᵐ[P]
        fun x ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac (x k)) κ).real (B x') :=
      Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ k (hB x')
    filter_upwards [hsmul, hmarkov] with ω h1 h2
    have h1' : P[fun ω' ↦ f x' * ind x' ω' | Filtration.piLE k] ω =
        f x' * P[ind x' | Filtration.piLE k] ω := h1
    have h2' : P[ind x' | Filtration.piLE k] ω =
        (TauCeti.Probability.markovChainLaw (Measure.dirac (ω k)) κ).real (B x') := h2
    rw [h1', h2']
    have hdirac : (TauCeti.Probability.markovChainLaw (Measure.dirac (ω k)) κ).real (B x') =
        (K (ω k) x').toReal := by
      simp only [Measure.real, B, Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, κ]
      rw [Measure.dirac_bind (Kernel.measurable _), Kernel.ofPMF_apply_singleton]
    rw [hdirac, mul_comm]
  have hae_all : ∀ᵐ ω ∂P, ∀ x' : X,
      P[fun ω' ↦ f x' * ind x' ω' | Filtration.piLE k] ω = (K (ω k) x').toReal * f x' :=
    ae_all_iff.mpr hterm
  filter_upwards [hsum_ce, hae_all] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun x' _ ↦ h2 x'

/-- Consecutive two-step conditional expectation formula across a $k_0$-step lag: for observables
`g₁, g₂ : X → ℝ`, $\mathbb{E}[g_1(Z_{s + k_0}) g_2(Z_{s + k_0 + 1}) \mid \mathcal{F}_s]$
evaluates by applying `markovPow K k₀` followed by one step of `K`. -/
theorem condExp_two_step_markovPow {Ω X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (K : X → PMF X)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (s k₀ : ℕ) (g₁ g₂ : X → ℝ) :
    P[fun ω ↦ g₁ (Z (s + k₀) ω) * g₂ (Z (s + k₀ + 1) ω) | ℱ s] =ᵐ[P]
      fun ω ↦ ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal *
        (g₁ x' * ∑ x'' : X, (K x' x'').toReal * g₂ x'') := by
  set t : ℕ := s + k₀
  have hg1_sm : StronglyMeasurable[ℱ t] (fun ω ↦ g₁ (Z t ω)) :=
    ((measurable_of_discrete g₁).comp (hZ t)).stronglyMeasurable
  have hg2_int : Integrable (fun ω ↦ g₂ (Z (t + 1) ω)) P :=
    integrable_comp_finite ((hZ (t + 1)).mono (ℱ.le (t + 1)) le_rfl) g₂
  have hg1_bdd : ∀ᵐ ω ∂P, ‖g₁ (Z t ω)‖ ≤ ∑ x : X, |g₁ x| := ae_of_all P fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g₁ x)) (Finset.mem_univ _)
  have hpull : P[fun ω ↦ g₁ (Z t ω) * g₂ (Z (t + 1) ω) | ℱ t] =ᵐ[P]
      fun ω ↦ g₁ (Z t ω) * P[fun ω' ↦ g₂ (Z (t + 1) ω') | ℱ t] ω :=
    condExp_stronglyMeasurable_mul_of_bound (ℱ.le t) hg1_sm hg2_int (∑ x : X, |g₁ x|) hg1_bdd
  let h : X → ℝ := fun x' ↦ g₁ x' * ∑ x'' : X, (K x' x'').toReal * g₂ x''
  have hinner : P[fun ω ↦ g₁ (Z t ω) * g₂ (Z (t + 1) ω) | ℱ t] =ᵐ[P] fun ω ↦ h (Z t ω) := by
    filter_upwards [hpull, hMarkov t g₂] with ω h1 h2
    have h1' : P[fun ω' ↦ g₁ (Z t ω') * g₂ (Z (t + 1) ω') | ℱ t] ω =
        g₁ (Z t ω) * P[fun ω' ↦ g₂ (Z (t + 1) ω') | ℱ t] ω := h1
    rw [h1', h2]
  have htower : P[fun ω ↦ g₁ (Z t ω) * g₂ (Z (t + 1) ω) | ℱ s] =ᵐ[P]
      P[P[fun ω ↦ g₁ (Z t ω) * g₂ (Z (t + 1) ω) | ℱ t] | ℱ s] :=
    (condExp_condExp_of_le (ℱ.mono (Nat.le_add_right s k₀)) (ℱ.le t)).symm
  exact (htower.trans (condExp_congr_ae hinner)).trans (condExp_markovPow K hZ hMarkov s k₀ h)

/-- Pulling a bounded $\mathcal{F}_s$-measurable multiplier out of the consecutive two-step
conditional expectation `ProbabilityTheory.condExp_two_step_markovPow`. -/
theorem condExp_mul_two_step_markovPow {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype X] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X} (K : X → PMF X)
    (hZ : ∀ k, Measurable[ℱ k] (Z k))
    (hMarkov : ∀ (k : ℕ) (f : X → ℝ),
      P[fun ω ↦ f (Z (k + 1) ω) | ℱ k] =ᵐ[P]
        fun ω ↦ ∑ x' : X, (K (Z k ω) x').toReal * f x')
    (s k₀ : ℕ) {F : Ω → ℝ} (hF_sm : StronglyMeasurable[ℱ s] F) {c : ℝ}
    (hF_bdd : ∀ ω, |F ω| ≤ c) (g₁ g₂ : X → ℝ) :
    P[fun ω ↦ F ω * (g₁ (Z (s + k₀) ω) * g₂ (Z (s + k₀ + 1) ω)) | ℱ s] =ᵐ[P]
      fun ω ↦ F ω * ∑ x' : X, (markovPow K k₀ (Z s ω) x').toReal *
        (g₁ x' * ∑ x'' : X, (K x' x'').toReal * g₂ x'') := by
  let G : Ω → ℝ := fun ω ↦ g₁ (Z (s + k₀) ω) * g₂ (Z (s + k₀ + 1) ω)
  have hG1 : Measurable fun ω ↦ g₁ (Z (s + k₀) ω) :=
    (measurable_of_discrete g₁).comp ((hZ (s + k₀)).mono (ℱ.le _) le_rfl)
  have hG2 : Measurable fun ω ↦ g₂ (Z (s + k₀ + 1) ω) :=
    (measurable_of_discrete g₂).comp ((hZ (s + k₀ + 1)).mono (ℱ.le _) le_rfl)
  have hG_meas : StronglyMeasurable G := (hG1.mul hG2).stronglyMeasurable
  have hG_int : Integrable G P := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable
      ((∑ x : X, |g₁ x|) * (∑ x : X, |g₂ x|)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |g₁ (Z (s + k₀) ω)| ≤ ∑ x : X, |g₁ x| :=
      Finset.single_le_sum (f := fun x ↦ |g₁ x|) (fun x _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have hb2 : |g₂ (Z (s + k₀ + 1) ω)| ≤ ∑ x : X, |g₂ x| :=
      Finset.single_le_sum (f := fun x ↦ |g₂ x|) (fun x _ ↦ abs_nonneg _) (Finset.mem_univ _)
    exact mul_le_mul hb1 hb2 (abs_nonneg _) (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)
  have hpull : P[fun ω ↦ F ω * G ω | ℱ s] =ᵐ[P] fun ω ↦ F ω * P[G | ℱ s] ω :=
    condExp_stronglyMeasurable_mul_of_bound (ℱ.le s) hF_sm hG_int c
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd ω)
  filter_upwards [hpull, condExp_two_step_markovPow K hZ hMarkov s k₀ g₁ g₂] with ω h1 h2
  have h1' : P[fun ω' ↦ F ω' * G ω' | ℱ s] ω = F ω * P[G | ℱ s] ω := h1
  rw [h1', h2]

/-- Domain-authentic two-state Markov kernel witness on `Fin 2`: verifies non-triviality `K 0 ≠
K 1`, exact two-step Chapman–Kolmogorov transition probability `(markovPow K 2 0 0).toReal = 5 / 8`,
and the multi-step conditional expectation formula along `markovChainLaw`. -/
theorem exists_nontrivial_markovPow_witness :
    ∃ (K : Fin 2 → PMF (Fin 2)),
      K 0 ≠ K 1 ∧
      (markovPow K 2 0 0).toReal = 5 / 8 ∧
      (TauCeti.Probability.markovChainLaw
          (Measure.dirac (0 : Fin 2)) (Kernel.ofPMF K))[
          fun ω : ℕ → Fin 2 ↦ ((ω 2).val : ℝ) |
            Filtration.piLE (X := fun _ : ℕ ↦ Fin 2) 0] =ᵐ[
            TauCeti.Probability.markovChainLaw
              (Measure.dirac (0 : Fin 2)) (Kernel.ofPMF K)]
        fun ω ↦ ∑ x' : Fin 2, (markovPow K 2 (ω 0) x').toReal * (x'.val : ℝ) := by
  let K : Fin 2 → PMF (Fin 2) := fun x ↦
    PMF.ofFintype (fun x' ↦ ENNReal.ofReal (if x' = x then (3 / 4 : ℝ) else 1 / 4)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x' _ ↦ by split_ifs <;> norm_num]
      rw [Fin.sum_univ_two]
      fin_cases x <;> norm_num)
  have hK_real : ∀ x x' : Fin 2, (K x x').toReal = if x' = x then 3 / 4 else 1 / 4 := fun x x' ↦ by
    change (PMF.ofFintype (fun x'' ↦ ENNReal.ofReal (if x'' = x then (3 / 4 : ℝ) else 1 / 4)) _
      x').toReal = _
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hK_ne : K 0 ≠ K 1 := by
    intro hEq
    have h00 := congr_arg (fun p : PMF (Fin 2) ↦ (p 0).toReal) hEq
    simp only [hK_real] at h00
    norm_num at h00
  refine ⟨K, hK_ne, ?_, ?_⟩
  · simp only [toReal_markovPow_succ, markovPow_zero, PMF.pure_apply, Fin.sum_univ_two, hK_real]
    norm_num
  · exact condExp_markovPow K
      (fun k ↦ Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin 2) k)
      (condExp_eval_succ_markovChainLaw_ofPMF (Measure.dirac (0 : Fin 2)) K) 0 2
      (fun x : Fin 2 ↦ (x.val : ℝ))

end ProbabilityTheory

end
end
