module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Multi-Brownian Itô Processes and Strong Solutions of Lipschitz SDEs

This module develops multi-dimensional Itô processes driven by finite families of continuous
filtered Brownian motions together with pathwise uniqueness and Picard-iteration strong existence
for Lipschitz stochastic differential equations:

1. **Multi-Brownian Itô processes**: `ProbabilityTheory.IsMultiBrownianItoProcess`, its
   `@[simp, grind =]` characterization `ProbabilityTheory.isMultiBrownianItoProcess_iff`, and
   coordinate-wise bridges to one-dimensional `ProbabilityTheory.IsItoProcess`
   (`ProbabilityTheory.IsMultiBrownianItoProcess.isItoProcess_of_unique_driver` and
   `ProbabilityTheory.IsMultiBrownianItoProcess.of_unique_driver`).
2. **Pathwise uniqueness on bounded invariant sets**:
   `ProbabilityTheory.pathwise_uniqueness_of_lipschitzOn`, proved by applying the one-dimensional
   `C²` Itô formula (`IsItoProcess.comp_contDiff`) to squared coordinate differences and closing
   via Grönwall's inequality.
3. **Strong existence for globally Lipschitz bounded SDEs**:
   `ProbabilityTheory.exists_strong_solution_of_lipschitz`, proved via Picard iteration, Doob's
   `L²` maximal inequality, Borel–Cantelli almost-sure uniform convergence on every compact time
   horizon `[0, N]`, and identification of the global predictable continuous limit.

## Main declarations

* `ProbabilityTheory.IsMultiBrownianItoProcess`,
  `ProbabilityTheory.isMultiBrownianItoProcess_iff`,
  `ProbabilityTheory.IsMultiBrownianItoProcess.isItoProcess_of_unique_driver`,
  `ProbabilityTheory.IsMultiBrownianItoProcess.of_unique_driver`
* `ProbabilityTheory.pathwise_uniqueness_of_lipschitzOn`
* `ProbabilityTheory.exists_strong_solution_of_lipschitz`

* Mao (2007), *Stochastic Differential Equations and Applications* (2nd ed., Woodhead Publishing),
  Chapter 2, Sections 2.2–2.3, Theorems 2.3.1–2.3.2; Kloeden & Platen (1992), *Numerical Solution
  of Stochastic Differential Equations* (Springer), Chapter 4, Section 4.5, Theorem 4.5.3
  (

 ).

## References

* Andras Balogh, Tamer Oraby, *Stochastic games of parental vaccination decision making and
  bounded rationality*, arXiv:2411.05369 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multi-Brownian Itô processes and single-driver bridges -/

section MultiBrownianDef

variable {Ω ι κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {X : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ} {σ : ι → κ → ℝ≥0 → Ω → ℝ}

/-- **Multi-Brownian continuous Itô process**: each coordinate `X i` is a strongly predictable,
`P`-a.s. continuous process relative to a finite family `(W j)_{j : κ}` of `P`-a.s. continuous
filtered Brownian motions on `(Ω, mΩ, P, ℱ)`, with strongly predictable locally Lebesgue-integrable
drift `b i` and locally Brownian-integrable diffusion `σ i j`, satisfying
`X i t = X i 0 + ∫_0^t b i s ds + ∑ j : κ, ∫_0^t σ i j s dW_j(s)` up to
`P`-indistinguishability. -/
structure IsMultiBrownianItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X : ι → ℝ≥0 → Ω → ℝ) (b : ι → ℝ≥0 → Ω → ℝ) (σ : ι → κ → ℝ≥0 → Ω → ℝ) : Prop where
  isFilteredPreBrownian : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P
  ae_continuous_W : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)
  isStronglyPredictable_X : ∀ i : ι, IsStronglyPredictable ℱ (X i)
  ae_continuous_X : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω)
  stronglyPredictable_drift : ∀ i : ι, IsStronglyPredictable ℱ (b i)
  ae_integrableOn_drift : ∀ i : ι, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    IntegrableOn (fun s ↦ b i s ω) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff : ∀ (i : ι) (j : κ), LocallyBrownianIntegrable ℱ P (σ i j)
  eq_indist : ∀ i : ι, X i ≡ᵐ[P] fun t ω ↦
    X i 0 ω + (∫ s in Ioc 0 t, b i s ω ∂nnvolume) +
      ∑ j : κ, (isFilteredPreBrownian j).localItoIntegral (σ i j) t ω

/-- Definitional `↔` characterization of `ProbabilityTheory.IsMultiBrownianItoProcess`. -/
@[simp, grind =]
theorem isMultiBrownianItoProcess_iff :
    IsMultiBrownianItoProcess ℱ W P X b σ ↔
      ∃ hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P,
        (∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
        (∀ i : ι, IsStronglyPredictable ℱ (X i)) ∧
        (∀ i : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω)) ∧
        (∀ i : ι, IsStronglyPredictable ℱ (b i)) ∧
        (∀ i : ι, ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ b i s ω) (Ioc 0 T) nnvolume) ∧
        (∀ (i : ι) (j : κ), LocallyBrownianIntegrable ℱ P (σ i j)) ∧
        (∀ i : ι, X i ≡ᵐ[P] fun t ω ↦
          X i 0 ω + (∫ s in Ioc 0 t, b i s ω ∂nnvolume) +
            ∑ j : κ, (hW j).localItoIntegral (σ i j) t ω) :=
  ⟨fun h ↦ ⟨h.isFilteredPreBrownian, h.ae_continuous_W, h.isStronglyPredictable_X,
      h.ae_continuous_X, h.stronglyPredictable_drift, h.ae_integrableOn_drift,
          h.locallyBrownianIntegrable_diff, h.eq_indist⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

private lemma ae_sum_localItoIntegral_eq_single (hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P)
    (hcW : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {H : κ → ℝ≥0 → Ω → ℝ} (j₀ : κ)
    (hzero : ∀ j : κ, j ≠ j₀ → H j = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑ j : κ, (hW j).localItoIntegral (H j) t ω =
      (hW j₀).localItoIntegral (H j₀) t ω := by
  classical
  have hz : ∀ᵐ ω ∂P, ∀ j : κ, j ≠ j₀ → ∀ t : ℝ≥0, (hW j).localItoIntegral (H j) t ω = 0 := by
    rw [ae_all_iff]; intro j
    by_cases hj : j = j₀
    · exact .of_forall fun _ hne ↦ absurd hj hne
    · refine ((hW j).localItoIntegral_zero_indist (hcW j)).mono fun ω hω _ t ↦ ?_
      rw [hzero j hj]; exact hω t
  exact hz.mono fun ω hω t ↦ Finset.sum_eq_single j₀ (fun j _ hne ↦ hω j hne t)
    fun hm ↦ absurd (Finset.mem_univ j₀) hm

/-- When coordinate `i` has a unique active Brownian driver `W j₀` (so `σ i j = 0` for all
`j ≠ j₀`), `X i` is a one-dimensional continuous Brownian Itô process `IsItoProcess` driven by
`W j₀`. -/
theorem IsMultiBrownianItoProcess.isItoProcess_of_unique_driver
    (hX : IsMultiBrownianItoProcess ℱ W P X b σ) (i : ι) (j₀ : κ)
    (hzero : ∀ j : κ, j ≠ j₀ → σ i j = 0) :
    IsItoProcess ℱ (W j₀) P (X i) (b i) (σ i j₀) := by
  refine ⟨hX.isFilteredPreBrownian j₀, hX.ae_continuous_W j₀, hX.isStronglyPredictable_X i,
    hX.ae_continuous_X i, hX.stronglyPredictable_drift i, hX.ae_integrableOn_drift i,
    hX.locallyBrownianIntegrable_diff i j₀, ?_⟩
  filter_upwards [hX.eq_indist i,
    ae_sum_localItoIntegral_eq_single hX.isFilteredPreBrownian hX.ae_continuous_W j₀ hzero]
    with ω hω hsum t
  rw [hω t, hsum t]

/-- Construct a `IsMultiBrownianItoProcess` from coordinate-wise one-dimensional `IsItoProcess`
representations driven by `W (driver i)` when `σ i j = 0` for `j ≠ driver i`. -/
theorem IsMultiBrownianItoProcess.of_unique_driver
    (hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P)
    (hcW : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (driver : ι → κ)
    (hcoord : ∀ i : ι, IsItoProcess ℱ (W (driver i)) P (X i) (b i) (σ i (driver i)))
    (hzero : ∀ (i : ι) (j : κ), j ≠ driver i → σ i j = 0) :
    IsMultiBrownianItoProcess ℱ W P X b σ := by
  refine ⟨hW, hcW, fun i ↦ (hcoord i).isStronglyPredictable_X,
    fun i ↦ (hcoord i).ae_continuous_X, fun i ↦ (hcoord i).stronglyPredictable_drift,
    fun i ↦ (hcoord i).ae_integrableOn_drift, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j = driver i
    · subst hj; exact (hcoord i).locallyBrownianIntegrable_diff
    · rw [hzero i j hj]
      exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  · filter_upwards [(hcoord i).eq_indist,
      ae_sum_localItoIntegral_eq_single hW hcW (driver i) (hzero i)] with ω hω hsum t
    rw [hω t, hsum t]

end MultiBrownianDef

/-! ### 2. Analytic, Grönwall, and `L²` uniqueness helpers -/

section PrivateHelpers

private lemma iter_seq_integral_bound {T C₀ K : ℝ} (hK : 0 ≤ K) {D : ℕ → ℝ → ℝ}
    (hD_int : ∀ (n : ℕ), ∀ r ∈ Icc 0 T, IntegrableOn (D n) (Ioc 0 r) volume)
    (hD0 : ∀ r ∈ Icc 0 T, D 0 r ≤ C₀)
    (hstep : ∀ (n : ℕ), ∀ r ∈ Icc 0 T, D (n + 1) r ≤ K * ∫ s in Ioc 0 r, D n s) (n : ℕ) :
    ∀ r ∈ Icc 0 T, D n r ≤ C₀ * (K * r) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro r hr; rw [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]; exact hD0 r hr
  | succ n ih =>
    intro r hr
    have hrhs : IntegrableOn (fun s ↦ C₀ * (K * s) ^ n / (n.factorial : ℝ)) (Ioc 0 r) volume :=
      (by fun_prop : Continuous (fun s : ℝ ↦ C₀ * (K * s) ^ n / (n.factorial : ℝ))).integrableOn_Ioc
    calc D (n + 1) r ≤ K * ∫ s in Ioc 0 r, D n s := hstep n r hr
      _ ≤ K * ∫ s in Ioc 0 r, C₀ * (K * s) ^ n / (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on (hD_int n r hr) hrhs measurableSet_Ioc
            fun s hs ↦ ih s ⟨hs.1.le, hs.2.trans hr.2⟩) hK
      _ = C₀ * (K * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          generalize K = κK; generalize C₀ = c₀
          have heq : (fun s : ℝ ↦ c₀ * (κK * s) ^ n / (n.factorial : ℝ)) =
              fun s ↦ (c₀ * κK ^ n / (n.factorial : ℝ)) * s ^ n := by ext s; rw [mul_pow]; ring
          rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le hr.1, integral_pow]
          simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          field_simp; ring

private lemma integral_gronwall_zero {T C B : ℝ} (hC : 0 ≤ C) {u : ℝ → ℝ}
    (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hu_bdd : ∀ s ∈ Icc 0 T, u s ≤ B)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)))
    (hu_ineq : ∀ t ∈ Icc 0 T, u t ≤ C * ∫ s in Ioc 0 t, u s) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let B' : ℝ := max B 0
  have hu_int : IntegrableOn u (Ioc 0 T) volume :=
    IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hu_meas B'
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (hu_nn s ⟨hs.1.le, hs.2⟩)]
        exact (hu_bdd s ⟨hs.1.le, hs.2⟩).trans (le_max_left B 0))
  have hiter := iter_seq_integral_bound (D := fun _ ↦ u) hC
    (fun _ _ hr ↦ hu_int.mono_set (Ioc_subset_Ioc_right hr.2))
    (fun r hr ↦ (hu_bdd r hr).trans (le_max_left B 0)) (fun _ ↦ hu_ineq)
  intro t ht
  have htend : Tendsto (fun n : ℕ ↦ B' * (C * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero.const_mul B'
  exact le_antisymm (ge_of_tendsto' htend fun n ↦ hiter n t ht) (hu_nn t ht)

private lemma continuous_of_sq_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x y : ι → ℝ, |f x - f y| ^ 2 ≤ L * ∑ k : ι, (x k - y k) ^ 2) :
    Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  let M : ℝ := L * (Fintype.card ι : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / Real.sqrt M, div_pos hε (Real.sqrt_pos.mpr hM), fun y hy ↦ ?_⟩
  have hsum : ∑ k : ι, (y k - x k) ^ 2 ≤ (Fintype.card ι : ℝ) * dist y x ^ 2 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (dist y x ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (dist_le_pi_dist y x k) 2
  have hd : dist y x ^ 2 < (ε / Real.sqrt M) ^ 2 := pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
  have hsq : |f y - f x| ^ 2 < ε ^ 2 :=
    calc |f y - f x| ^ 2 ≤ L * ((Fintype.card ι : ℝ) * dist y x ^ 2) :=
          (hLip y x).trans (mul_le_mul_of_nonneg_left hsum hL)
      _ < M * (ε / Real.sqrt M) ^ 2 := by dsimp [M]; nlinarith [sq_nonneg (dist y x)]
      _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hM.le]; field_simp
  rw [Real.dist_eq]; nlinarith [abs_nonneg (f y - f x)]

private lemma isStronglyPredictable_comp_of_continuous {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    {Y : ι → ℝ≥0 → Ω → ℝ} (hY : ∀ k : ι, IsStronglyPredictable ℱ (Y k)) :
    IsStronglyPredictable ℱ (fun t ω ↦ f (fun k ↦ Y k t ω)) := by
  have : Countable ι := Finite.to_countable
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (hf.measurable.comp (Measurable.of_eval fun k ↦ (hY k).measurable)).stronglyMeasurable

private lemma brownianIntegrable_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H) {C : ℝ}
    (hbdd : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |H s ω| ≤ C) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ (memLp_const (max C 0)).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbdd] with ⟨s, ω⟩ hω
  change ‖H s ω‖ ≤ ‖max C 0‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right C 0)]
  exact (hω s).trans (le_max_left C 0)

private lemma IsItoProcess.sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  have hW := h₁.isFilteredPreBrownian
  refine ⟨hW, h₁.ae_continuous_W, h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X,
    h₁.ae_continuous_X.and h₂.ae_continuous_X |>.mono fun _ h ↦ h.1.sub h.2,
    h₁.stronglyPredictable_drift.sub h₂.stronglyPredictable_drift,
    h₁.ae_integrableOn_drift.and h₂.ae_integrableOn_drift |>.mono fun _ h T ↦ (h.1 T).sub (h.2 T),
    h₁.locallyBrownianIntegrable_diff.sub h₂.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [h₁.eq_indist, h₂.eq_indist, h₁.ae_integrableOn_drift, h₂.ae_integrableOn_drift,
    hW.localItoIntegral_sub_indist h₁.ae_continuous_W h₁.locallyBrownianIntegrable_diff
      h₂.locallyBrownianIntegrable_diff] with ω e1 e2 i1 i2 hsub t
  simp only [Pi.sub_apply] at e1 e2 hsub ⊢
  rw [e1 t, e2 t, integral_sub (i1 t) (i2 t), hsub t]; ring

private lemma IsItoProcess.isBrownianItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {U a c : ℝ≥0 → Ω → ℝ}
    (hU : IsItoProcess ℱ W P U a c) (hU0_sm : StronglyMeasurable[ℱ 0] (U 0))
    (hU0_lp : MemLp (U 0) 2 P) (ha : BrownianIntegrable ℱ P a) (hc : BrownianIntegrable ℱ P c) :
    IsBrownianItoProcess hU.isFilteredPreBrownian (U 0) a c U := by
  rw [isBrownianItoProcess_iff]
  refine ⟨hU0_sm, hU0_lp, ha, hc, hU.stronglyAdapted_X, hU.ae_continuous_X, fun t ↦ ?_⟩
  filter_upwards [hU.eq_indist,
    hU.isFilteredPreBrownian.localItoIntegral_eq_itoIntegral_indist hU.ae_continuous_W hc]
    with ω h1 h2
  rw [h1 t, h2 t, timeMeasure_def, nnvolume_def]

private lemma denseRange_rat_toNNReal : DenseRange (fun q : ℚ ↦ Real.toNNReal (q : ℝ)) := by
  rw [Metric.denseRange_iff]; intro t ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal _ (t.coe_nonneg.trans hq1.le),
    abs_sub_comm, abs_of_pos (sub_pos.mpr hq1)]; linarith

end PrivateHelpers

/-! ### 3. Pathwise uniqueness for locally Lipschitz SDEs on bounded invariant sets -/

section PathwiseUniqueness

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Pathwise uniqueness on bounded invariant sets**: let `X, Y : ι → ℝ≥0 → Ω → ℝ` be two
`IsMultiBrownianItoProcess` solutions of `dX = b(X) dt + σ(X) dW` whose coordinates `i : ι` are
driven by `W (driver i)` (`σ i j = 0` for `j ≠ driver i`). If `X` and `Y` agree `P`-almost surely
at time `0`, remain `P`-almost surely in a bounded set `S : Set (ι → ℝ)` on which `b` and `σ`
are Lipschitz, then `X` and `Y` are `P`-indistinguishable (`∀ᵐ ω ∂P, ∀ t i, X i t ω = Y i t ω`). -/
theorem pathwise_uniqueness_of_lipschitzOn
    {b : ι → (ι → ℝ) → ℝ} {σ : ι → κ → (ι → ℝ) → ℝ}
    (driver : ι → κ) (hzero : ∀ (i : ι) (j : κ), j ≠ driver i → σ i j = 0)
    {S : Set (ι → ℝ)} (hbddS : ∃ R : ℝ≥0, ∀ x ∈ S, ∀ i : ι, |x i| ≤ R)
    (hLipS : ∃ L : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S,
      (∀ i : ι, |b i x - b i y| ^ 2 ≤ (L : ℝ) * ∑ k : ι, (x k - y k) ^ 2) ∧
      (∀ (i : ι) (j : κ), |σ i j x - σ i j y| ^ 2 ≤ (L : ℝ) * ∑ k : ι, (x k - y k) ^ 2))
    {X Y : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiBrownianItoProcess ℱ W P X
      (fun i t ω ↦ b i (fun k ↦ X k t ω)) (fun i j t ω ↦ σ i j (fun k ↦ X k t ω)))
    (hY : IsMultiBrownianItoProcess ℱ W P Y
      (fun i t ω ↦ b i (fun k ↦ Y k t ω)) (fun i j t ω ↦ σ i j (fun k ↦ Y k t ω)))
    (hinit : ∀ᵐ ω ∂P, ∀ i : ι, X i 0 ω = Y i 0 ω)
    (hmemS : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (fun i ↦ X i t ω) ∈ S ∧ (fun i ↦ Y i t ω) ∈ S) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : ι), X i t ω = Y i t ω := by
  obtain ⟨R, hR⟩ := hbddS; obtain ⟨L, hL⟩ := hLipS
  let Z (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := X i t ω - Y i t ω
  let μ (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := b i (fun k ↦ X k t ω) - b i (fun k ↦ Y k t ω)
  let τ (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    σ i (driver i) (fun k ↦ X k t ω) - σ i (driver i) (fun k ↦ Y k t ω)
  have hZ_ito (i : ι) : IsItoProcess ℱ (W (driver i)) P (Z i) (μ i) (τ i) :=
    (hX.isItoProcess_of_unique_driver i (driver i) fun j hj ↦ by ext t ω; simp [hzero i j hj]).sub
      (hY.isItoProcess_of_unique_driver i (driver i) fun j hj ↦ by ext t ω; simp [hzero i j hj])
  let F : ℝ → ℝ := fun z ↦ z ^ 2
  have hd1 : deriv F = fun z ↦ 2 * z := by ext z; dsimp [F]; simp
  have hd2 : deriv (deriv F) = fun _ ↦ (2 : ℝ) := by rw [hd1]; ext z; simp
  let μ₂ (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    deriv F (Z i t ω) * μ i t ω + (1 / 2) * deriv (deriv F) (Z i t ω) * (τ i t ω) ^ 2
  let τ₂ (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := deriv F (Z i t ω) * τ i t ω
  have hZ2_ito (i : ι) :
      IsItoProcess ℱ (W (driver i)) P (fun t ω ↦ (Z i t ω) ^ 2) (μ₂ i) (τ₂ i) :=
    (hZ_ito i).comp_contDiff (contDiff_id.pow 2)
  let M_Z : ℝ := 2 * (R : ℝ)
  have hMZ_nn : 0 ≤ M_Z := by positivity
  let M_diff : ℝ := Real.sqrt ((L : ℝ) * (Fintype.card ι : ℝ) * M_Z ^ 2)
  have hZ_bdd (i : ι) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |Z i s ω| ≤ M_Z :=
    hmemS.mono fun ω hS s ↦ by
      have htri : |X i s ω - Y i s ω| ≤ |X i s ω| + |Y i s ω| := by
        simpa using abs_sub_le (X i s ω) 0 (Y i s ω)
      dsimp [Z, M_Z]; linarith [hR _ (hS s).1 i, hR _ (hS s).2 i]
  have hdiff_bdd : ∀ x ∈ S, ∀ y ∈ S,
      (∀ i : ι, |b i x - b i y| ≤ M_diff) ∧ (∀ (i : ι) (j : κ), |σ i j x - σ i j y| ≤ M_diff) := by
    intro x hx y hy
    have hRHS : (L : ℝ) * ∑ k : ι, (x k - y k) ^ 2 ≤ M_diff ^ 2 := by
      have hsum : ∑ k : ι, (x k - y k) ^ 2 ≤ (Fintype.card ι : ℝ) * M_Z ^ 2 := by
        refine (Finset.sum_le_card_nsmul Finset.univ _ (M_Z ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
        have htri : |x k - y k| ≤ |x k| + |y k| := by simpa using abs_sub_le (x k) 0 (y k)
        have hle : |x k - y k| ≤ M_Z := by dsimp [M_Z]; linarith [hR x hx k, hR y hy k]
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      exact (mul_le_mul_of_nonneg_left hsum L.coe_nonneg).trans_eq
        (by dsimp only [M_diff]; rw [Real.sq_sqrt (by positivity), mul_assoc])
    exact ⟨fun i ↦ le_of_sq_le_sq (((hL x hx y hy).1 i).trans hRHS) (by positivity),
      fun i j ↦ le_of_sq_le_sq (((hL x hx y hy).2 i j).trans hRHS) (by positivity)⟩
  have hμ_bdd (i : ι) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |μ i s ω| ≤ M_diff :=
    hmemS.mono fun ω hS s ↦ (hdiff_bdd _ (hS s).1 _ (hS s).2).1 i
  have hτ_bdd (i : ι) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |τ i s ω| ≤ M_diff :=
    hmemS.mono fun ω hS s ↦ (hdiff_bdd _ (hS s).1 _ (hS s).2).2 i (driver i)
  have hμ₂_bdd (i : ι) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, |μ₂ i s ω| ≤ 2 * M_Z * M_diff + M_diff ^ 2 := by
    filter_upwards [hZ_bdd i, hμ_bdd i, hτ_bdd i] with ω hz hm ht s
    dsimp only [μ₂]; rw [hd2, hd1]; dsimp only
    rw [show 1 / 2 * (2 : ℝ) * τ i s ω ^ 2 = τ i s ω ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
    have := hz s; have := hm s; have := ht s; gcongr
  have hZ2_bi (i : ι) :
      IsBrownianItoProcess (hZ2_ito i).isFilteredPreBrownian
        (fun ω ↦ (Z i 0 ω) ^ 2) (μ₂ i) (τ₂ i) (fun t ω ↦ (Z i t ω) ^ 2) := by
    refine (hZ2_ito i).isBrownianItoProcess
      ((hZ2_ito i).isStronglyPredictable_X.stronglyAdapted 0)
      ((memLp_const (M_Z ^ 2)).mono
        (((hZ2_ito i).isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
        ((hZ_bdd i).mono fun ω hω ↦ by
          change |(Z i 0 ω) ^ 2| ≤ |M_Z ^ 2|
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hω 0) 2))
      (brownianIntegrable_of_ae_bdd (hZ2_ito i).stronglyPredictable_drift (hμ₂_bdd i))
      (brownianIntegrable_of_ae_bdd
        (hZ2_ito i).locallyBrownianIntegrable_diff.isStronglyPredictable
        (C := 2 * M_Z * M_diff) ?_)
    filter_upwards [hZ_bdd i, hτ_bdd i] with ω hz ht s
    dsimp only [τ₂]; rw [hd1]; dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := hz s; have := ht s; gcongr
  have hpoint_bound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ∑ i : ι, μ₂ i s ω ≤
        (1 + 2 * (L : ℝ) * (Fintype.card ι : ℝ)) * ∑ k : ι, (Z k s ω) ^ 2 := by
    filter_upwards [hmemS] with ω hS s
    have hterm (i : ι) : μ₂ i s ω ≤ (Z i s ω) ^ 2 + 2 * (L : ℝ) * ∑ k : ι, (Z k s ω) ^ 2 := by
      dsimp only [μ₂]; rw [hd2, hd1]; dsimp only
      have hμL : (μ i s ω) ^ 2 ≤ (L : ℝ) * ∑ k : ι, (Z k s ω) ^ 2 := by
        dsimp [μ, Z]; rw [← sq_abs]; exact (hL _ (hS s).1 _ (hS s).2).1 i
      have hτL : (τ i s ω) ^ 2 ≤ (L : ℝ) * ∑ k : ι, (Z k s ω) ^ 2 := by
        dsimp [τ, Z]; rw [← sq_abs]; exact (hL _ (hS s).1 _ (hS s).2).2 i (driver i)
      nlinarith [sq_nonneg (Z i s ω - μ i s ω)]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have ht_zero (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ i : ι, X i T ω = Y i T ω := by
    let u (r : ℝ) : ℝ := ∑ i : ι, ∫ ω, (Z i r.toNNReal ω) ^ 2 ∂P
    let C : ℝ := 1 + 2 * (L : ℝ) * (Fintype.card ι : ℝ)
    let B : ℝ := (Fintype.card ι : ℝ) * M_Z ^ 2
    have hint_z (i : ι) (s : ℝ≥0) : Integrable (fun ω ↦ (Z i s ω) ^ 2) P :=
      ((hZ2_bi i).memLp (hZ2_ito i).ae_continuous_W s).integrable one_le_two
    have hu_nn (r : ℝ) : 0 ≤ u r :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hu_bdd (r : ℝ) : u r ≤ B := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (M_Z ^ 2) fun i _ ↦ ?_).trans_eq (by simp [B])
      refine (integral_mono_ae (hint_z i r.toNNReal) (integrable_const (M_Z ^ 2))
        ((hZ_bdd i).mono fun ω hω ↦ ?_)).trans_eq (by simp)
      dsimp only; rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω r.toNNReal) 2
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioc 0 (T : ℝ))) := by
      refine Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦
        (continuous_of_dominated (bound := fun _ ↦ M_Z ^ 2)
          (fun r : ℝ ↦ (hint_z i r.toNNReal).aestronglyMeasurable)
          (fun r : ℝ ↦ (hZ_bdd i).mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω _) 2)
          (integrable_const _)
          ((hZ_ito i).ae_continuous_X.mono fun ω hc ↦
            (hc.comp continuous_real_toNNReal).pow 2)).aestronglyMeasurable
    have hu_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), u r ≤ C * ∫ s in Ioc 0 r, u s := by
      intro r hr
      let t : ℝ≥0 := r.toNNReal
      have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1
      have hμ_int_p (i : ι) : Integrable (fun p : ℝ≥0 × Ω ↦ μ₂ i p.1 p.2)
          ((timeMeasure t).prod P) :=
        ((hZ2_bi i).brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
      have h_eq_i (i : ι) : ∫ ω, (Z i t ω) ^ 2 ∂P = ∫ s, (∫ ω, μ₂ i s ω ∂P) ∂(timeMeasure t) := by
        have h1 := (hZ2_bi i).integral_eq (hZ2_ito i).ae_continuous_W t
        have hz0 : (fun ω ↦ (Z i 0 ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
          hinit.mono fun ω hω ↦ by dsimp [Z]; rw [hω i, sub_self, zero_pow two_ne_zero]
        rw [integral_congr_ae hz0, integral_zero, zero_add, integral_prod _ (hμ_int_p i)] at h1
        exact h1
      have hu_int_t : Integrable (fun s : ℝ≥0 ↦ u (s : ℝ)) (timeMeasure t) := by
        simp_rw [u, Real.toNNReal_coe]
        refine integrable_finsetSum Finset.univ fun i _ ↦
          ((memLp_const M_Z).mono
            (((hZ_ito i).isStronglyPredictable_X.mono ℱ.predictable_le_prod).aestronglyMeasurable)
            ((Measure.quasiMeasurePreserving_snd.ae (hZ_bdd i)).mono fun ⟨s, ω⟩ hω ↦ by
              change |Z i s ω| ≤ |M_Z|; rw [abs_of_nonneg hMZ_nn]; exact hω s)
            |>.integrable_sq.integral_prod_left)
      have hC2_nn : 0 ≤ 2 * M_Z * M_diff + M_diff ^ 2 := by positivity
      calc u r = ∫ s, (∑ i : ι, ∫ ω, μ₂ i s ω ∂P) ∂(timeMeasure t) := by
            dsimp only [u]
            rw [Finset.sum_congr rfl fun i _ ↦ h_eq_i i,
              integral_finsetSum Finset.univ fun i _ ↦ (hμ_int_p i).integral_prod_left]
        _ ≤ ∫ s, (C * u (s : ℝ)) ∂(timeMeasure t) := by
            refine integral_mono_ae
              (integrable_finsetSum Finset.univ fun i _ ↦ (hμ_int_p i).integral_prod_left)
              (hu_int_t.const_mul C) (.of_forall fun s ↦ ?_)
            have hint_i (i : ι) : Integrable (fun ω ↦ μ₂ i s ω) P :=
              ((memLp_const (2 * M_Z * M_diff + M_diff ^ 2)).mono
                (((hZ2_ito i).stronglyPredictable_drift.stronglyAdapted s).mono
                  (ℱ.le s)).aestronglyMeasurable
                ((hμ₂_bdd i).mono fun ω hω ↦ by
                  change |μ₂ i s ω| ≤ |2 * M_Z * M_diff + M_diff ^ 2|
                  rw [abs_of_nonneg hC2_nn]; exact hω s)).integrable one_le_two
            dsimp only
            rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i,
              show C * u (s : ℝ) = ∫ ω, C * ∑ k : ι, (Z k s ω) ^ 2 ∂P by
                dsimp [u]; rw [Real.toNNReal_coe, integral_const_mul,
                  integral_finsetSum Finset.univ fun k _ ↦ hint_z k s]]
            exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
              ((integrable_finsetSum Finset.univ fun k _ ↦ hint_z k s).const_mul C)
              (hpoint_bound.mono fun ω hω ↦ hω s)
        _ = C * ∫ s in Ioc 0 r, u s := by
            rw [integral_const_mul, ← ht_coe, ← map_coe_timeMeasure t,
              NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    have huT0 : ∑ i : ι, ∫ ω, (Z i T ω) ^ 2 ∂P = 0 := by
      simpa [u] using integral_gronwall_zero (by positivity) (fun s _ ↦ hu_nn s)
        (fun s _ ↦ hu_bdd s) hu_meas hu_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    refine ae_all_iff.mpr fun i ↦ ?_
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _).mp huT0 i (Finset.mem_univ i)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hint_z i T)).mp hi0).mono
      fun _ hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ ht_zero (Real.toNNReal (q : ℝ)),
    ae_all_iff.mpr fun i ↦ (hX.ae_continuous_X i).and (hY.ae_continuous_X i)] with ω hq hc t i
  exact congrFun (denseRange_rat_toNNReal.equalizer (hc i).1 (hc i).2 (funext fun q ↦ hq q i)) t

end PathwiseUniqueness

/-! ### 4. Strong existence via Picard iteration for globally Lipschitz bounded SDEs -/

section StrongExistence

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private def picardSeq (hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P)
    (driver : ι → κ) (b : ι → (ι → ℝ) → ℝ) (σ : ι → κ → (ι → ℝ) → ℝ) (X₀ : ι → Ω → ℝ) :
    ℕ → ι → ℝ≥0 → Ω → ℝ
  | 0, i, _, ω => X₀ i ω
  | n + 1, i, t, ω =>
      X₀ i ω + (∫ s in Ioc 0 t, b i (fun k ↦ picardSeq hW driver b σ X₀ n k s ω) ∂nnvolume) +
        (hW (driver i)).itoIntegral
          (fun s ω' ↦ σ i (driver i) (fun k ↦ picardSeq hW driver b σ X₀ n k s ω')) t ω

/-- **Strong existence via Picard iteration**: let `b : ι → (ι → ℝ) → ℝ` and
`σ : ι → κ → (ι → ℝ) → ℝ` be globally bounded and globally Lipschitz coefficients where each
coordinate `i : ι` is driven by `W (driver i)` (`σ i j = 0` for `j ≠ driver i`). Given `P`-almost
surely continuous filtered Brownian motions `(W j)_{j : κ}` and an `ℱ 0`-strongly measurable
initial vector `X₀ : ι → Ω → ℝ` with `X₀ i ∈ L²(P)`, there exists a continuous
`IsMultiBrownianItoProcess` `X : ι → ℝ≥0 → Ω → ℝ` solving `dX = b(X) dt + σ(X) dW` with
`∀ᵐ ω ∂P, ∀ i : ι, X i 0 ω = X₀ i ω`. -/
theorem exists_strong_solution_of_lipschitz [IsProbabilityMeasure P]
    {b : ι → (ι → ℝ) → ℝ} {σ : ι → κ → (ι → ℝ) → ℝ}
    (driver : ι → κ) (hzero : ∀ (i : ι) (j : κ), j ≠ driver i → σ i j = 0)
    (hbdd : ∃ M : ℝ≥0, ∀ x : ι → ℝ,
      (∀ i : ι, |b i x| ≤ M) ∧ (∀ (i : ι) (j : κ), |σ i j x| ≤ M))
    (hLip : ∃ L : ℝ≥0, ∀ x y : ι → ℝ,
      (∀ i : ι, |b i x - b i y| ^ 2 ≤ (L : ℝ) * ∑ k : ι, (x k - y k) ^ 2) ∧
      (∀ (i : ι) (j : κ), |σ i j x - σ i j y| ^ 2 ≤ (L : ℝ) * ∑ k : ι, (x k - y k) ^ 2))
    (hW : ∀ j : κ, IsFilteredPreBrownianReal ℱ (W j) P)
    (hcW : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (X₀ : ι → Ω → ℝ) (hX₀_meas : ∀ i : ι, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_lp : ∀ i : ι, MemLp (X₀ i) 2 P) :
    ∃ X : ι → ℝ≥0 → Ω → ℝ,
      IsMultiBrownianItoProcess ℱ W P X
        (fun i t ω ↦ b i (fun k ↦ X k t ω)) (fun i j t ω ↦ σ i j (fun k ↦ X k t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i : ι, X i 0 ω = X₀ i ω) := by
  obtain ⟨M, hM⟩ := hbdd; obtain ⟨L, hL⟩ := hLip
  let Xn := picardSeq hW driver b σ X₀
  have hcont_b (i : ι) : Continuous (b i) :=
    continuous_of_sq_lipschitz L.coe_nonneg fun x y ↦ (hL x y).1 i
  have hcont_σ (i : ι) : Continuous (σ i (driver i)) :=
    continuous_of_sq_lipschitz L.coe_nonneg fun x y ↦ (hL x y).2 i (driver i)
  have h0_pred (i : ι) : IsStronglyPredictable ℱ (fun _ ω ↦ X₀ i ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr (hX₀_meas i)).isStronglyPredictable
  have hXn_pred (n : ℕ) : ∀ i : ι, IsStronglyPredictable ℱ (Xn n i) := by
    induction n with
    | zero => exact h0_pred
    | succ n ih =>
      intro i
      exact ((h0_pred i).add (isStronglyPredictable_integral_Ioc
        (isStronglyPredictable_comp_of_continuous (hcont_b i) ih))).add
        ((hW (driver i)).isStronglyPredictable_itoIntegral (hcW (driver i))
          (brownianIntegrable_of_ae_bdd
            (isStronglyPredictable_comp_of_continuous (hcont_σ i) ih)
            (.of_forall fun _ _ ↦ (hM _).2 i (driver i))))
  let bn (n : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := b i (fun k ↦ Xn n k s ω)
  let σn (n : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σ i (driver i) (fun k ↦ Xn n k s ω)
  have hbn_bi (n : ℕ) (i : ι) : BrownianIntegrable ℱ P (bn n i) :=
    brownianIntegrable_of_ae_bdd (isStronglyPredictable_comp_of_continuous (hcont_b i) (hXn_pred n))
      (.of_forall fun _ _ ↦ (hM _).1 i)
  have hσn_bi (n : ℕ) (i : ι) : BrownianIntegrable ℱ P (σn n i) :=
    brownianIntegrable_of_ae_bdd (isStronglyPredictable_comp_of_continuous (hcont_σ i) (hXn_pred n))
      (.of_forall fun _ _ ↦ (hM _).2 i (driver i))
  have hzero_bi : BrownianIntegrable ℱ P 0 :=
    brownianIntegrable_of_ae_bdd stronglyMeasurable_const (C := 0) (.of_forall fun _ _ ↦ by simp)
  have hXn_bi_zero (i : ι) : IsBrownianItoProcess (hW (driver i)) (X₀ i) 0 0 (Xn 0 i) := by
    rw [isBrownianItoProcess_iff]
    refine ⟨hX₀_meas i, hX₀_lp i, hzero_bi, hzero_bi, (hXn_pred 0 i).stronglyAdapted,
      .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [((hW (driver i)).itoIntegral_zero_indist (hcW (driver i))).ae_eq_eval t]
      with ω h0
    change X₀ i ω = X₀ i ω + (∫ s, (0 : ℝ) ∂(timeMeasure t)) + (hW (driver i)).itoIntegral 0 t ω
    rw [integral_zero, h0]; simp
  have hXn_bi_succ (n : ℕ) (i : ι) :
      IsBrownianItoProcess (hW (driver i)) (X₀ i) (bn n i) (σn n i) (Xn (n + 1) i) := by
    have hito := (hW (driver i)).isBrownianItoProcess_itoProcess (hcW (driver i))
      (hX₀_meas i) (hX₀_lp i) (hbn_bi n i) (hσn_bi n i)
    have heq : Xn (n + 1) i = (hW (driver i)).itoProcess (X₀ i) (bn n i) (σn n i) := by
      ext t ω; dsimp [Xn, picardSeq, bn, σn]
      rw [(hW (driver i)).itoProcess_apply, timeMeasure_def, nnvolume_def]
    rwa [← heq] at hito
  let Δ (n : ℕ) (i : ι) : ℝ≥0 → Ω → ℝ := Xn (n + 1) i - Xn n i
  let SΔ (n : ℕ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := sSup ((fun s ↦ |Δ n i s ω|) '' Icc 0 t)
  have hSΔ_nn (n : ℕ) (i : ι) (t : ℝ≥0) (ω : Ω) : 0 ≤ SΔ n i t ω := by
    by_cases hbdd_s : BddAbove ((fun s ↦ |Δ n i s ω|) '' Icc 0 t)
    · exact (abs_nonneg _).trans (le_csSup hbdd_s ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    · dsimp [SΔ]; rw [Real.sSup_of_not_bddAbove hbdd_s]
  have hΔ0_bi (i : ι) : IsBrownianItoProcess (hW (driver i)) 0 (bn 0 i) (σn 0 i) (Δ 0 i) := by
    simpa [Δ, sub_zero] using (hXn_bi_succ 0 i).sub (hcW (driver i)) (hXn_bi_zero i)
  have hΔ_succ_bi (n : ℕ) (i : ι) :
      IsBrownianItoProcess (hW (driver i)) 0
        (bn (n + 1) i - bn n i) (σn (n + 1) i - σn n i) (Δ (n + 1) i) := by
    simpa [Δ, sub_self] using (hXn_bi_succ (n + 1) i).sub (hcW (driver i)) (hXn_bi_succ n i)
  have hΔ_all_bi (n : ℕ) (i : ι) :
      ∃ b_d σ_d, IsBrownianItoProcess (hW (driver i)) 0 b_d σ_d (Δ n i) := by
    cases n with
    | zero => exact ⟨_, _, hΔ0_bi i⟩
    | succ n => exact ⟨_, _, hΔ_succ_bi n i⟩
  have hSΔ_lp (n : ℕ) (i : ι) (t : ℝ≥0) : MemLp (SΔ n i t) 2 P :=
    let ⟨_, _, hbi⟩ := hΔ_all_bi n i; hbi.memLp_sSup_abs_Icc (hcW (driver i)) t
  have hΔ_lp (n : ℕ) (i : ι) (t : ℝ≥0) : MemLp (Δ n i t) 2 P :=
    let ⟨_, _, hbi⟩ := hΔ_all_bi n i; hbi.memLp (hcW (driver i)) t
  have hΔ_cont (n : ℕ) (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Δ n i t ω) :=
    let ⟨_, _, hbi⟩ := hΔ_all_bi n i; hbi.ae_continuous
  let D (n : ℕ) (r : ℝ) : ℝ := ∑ i : ι, ∫ ω, (SΔ n i r.toNNReal ω) ^ 2 ∂P
  have hD_nn (n : ℕ) (r : ℝ) : 0 ≤ D n r :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_mono (n : ℕ) : Monotone (D n) := fun x y hxy ↦
    Finset.sum_le_sum fun i _ ↦ integral_mono_ae
      (hSΔ_lp n i x.toNNReal).integrable_sq (hSΔ_lp n i y.toNNReal).integrable_sq
      ((hΔ_cont n i).mono fun ω hc ↦ pow_le_pow_left₀ (hSΔ_nn n i x.toNNReal ω)
        (csSup_le_csSup (isCompact_Icc.image hc.abs).bddAbove
          ⟨|Δ n i 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
          (image_mono (Icc_subset_Icc_right (Real.toNNReal_le_toNNReal hxy)))) 2)
  have hD_bound (T : ℝ≥0) (n : ℕ) : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), D n r ≤
      ((Fintype.card ι : ℝ) * (M : ℝ) ^ 2 * (3 * (T : ℝ) + 12) * (T : ℝ)) *
        (((Fintype.card ι : ℝ) * (L : ℝ) * (3 * (T : ℝ) + 12)) * r) ^ n / (n.factorial : ℝ) := by
    refine iter_seq_integral_bound (by positivity) (fun k r hr ↦ ?_) (fun r hr ↦ ?_)
      (fun k r hr ↦ ?_) n
    · exact IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        (hD_mono k).measurable.aestronglyMeasurable (D k (T : ℝ))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (hD_nn k s)]; exact hD_mono k (hs.2.trans hr.2))
    · refine (hD_mono 0 hr.2).trans ?_
      have hmeas_T : ((timeMeasure T).prod P).real univ = (T : ℝ) := by
        rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ,
          measure_univ, mul_one, ENNReal.coe_toReal]
      have hM_sq (g : ℝ≥0 → Ω → ℝ) (hg : BrownianIntegrable ℱ P g)
          (h_le : ∀ s ω, |g s ω| ≤ M) :
          ∫ p, (g p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ (M : ℝ) ^ 2 * (T : ℝ) :=
        (integral_mono_ae (hg.memLp_timeMeasure T).integrable_sq (integrable_const ((M : ℝ) ^ 2))
          (.of_forall fun p ↦ by
            change (g p.1 p.2) ^ 2 ≤ (M : ℝ) ^ 2
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_le p.1 p.2) 2)).trans_eq
          (by rw [integral_const, smul_eq_mul, hmeas_T, mul_comm])
      have hterm (i : ι) : ∫ ω, (SΔ 0 i T ω) ^ 2 ∂P ≤
          (M : ℝ) ^ 2 * (3 * (T : ℝ) + 12) * (T : ℝ) := by
        have hmax := (hΔ0_bi i).integral_sq_sSup_abs_Icc_le (hcW (driver i)) T
        have hb_le := hM_sq (bn 0 i) (hbn_bi 0 i) fun _ _ ↦ (hM _).1 i
        have hσ_le := hM_sq (σn 0 i) (hσn_bi 0 i) fun _ _ ↦ (hM _).2 i (driver i)
        have h0 : ∫ ω, ((0 : Ω → ℝ) ω) ^ 2 ∂P = 0 := by simp
        rw [h0, mul_zero, zero_add] at hmax; nlinarith [T.coe_nonneg]
      simpa [D, mul_assoc] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    · let t : ℝ≥0 := r.toNNReal
      have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1
      have htT : t ≤ T := by rw [← NNReal.coe_le_coe, ht_coe]; exact hr.2
      have hDk_tm : Integrable (fun s : ℝ≥0 ↦ D k (s : ℝ)) (timeMeasure t) := by
        refine Integrable.of_bound
          ((hD_mono k).measurable.comp NNReal.continuous_coe.measurable).aestronglyMeasurable
          (D k (T : ℝ)) ?_
        rw [timeMeasure_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (hD_nn k (s : ℝ))]
          exact hD_mono k (NNReal.coe_le_coe.mpr (hs.2.trans htT))
      have hcoeff_le (g : ℝ≥0 → Ω → ℝ) (hg : BrownianIntegrable ℱ P g)
          (hLip_g : ∀ (s : ℝ≥0) (ω : Ω), (g s ω) ^ 2 ≤ (L : ℝ) * ∑ j : ι, (Δ k j s ω) ^ 2) :
          ∫ p, (g p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤ (L : ℝ) * ∫ s in Ioc 0 r, D k s := by
        have hint_lhs : Integrable (fun p : ℝ≥0 × Ω ↦ (g p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
          (hg.memLp_timeMeasure t).integrable_sq
        rw [integral_prod _ hint_lhs, show ∫ s in Ioc 0 r, D k s =
          ∫ s : ℝ≥0, D k (s : ℝ) ∂(timeMeasure t) by
            rw [← ht_coe, ← map_coe_timeMeasure t,
              NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map], ← integral_const_mul]
        refine integral_mono_ae hint_lhs.integral_prod_left (hDk_tm.const_mul _)
          (.of_forall fun s ↦ ?_)
        have hdom_s : Integrable (fun ω ↦ (L : ℝ) * ∑ j : ι, (Δ k j s ω) ^ 2) P :=
          (integrable_finsetSum Finset.univ fun j _ ↦ (hΔ_lp k j s).integrable_sq).const_mul _
        have hg_int_s : Integrable (fun ω ↦ (g s ω) ^ 2) P :=
          Integrable.mono' hdom_s
            ((((hg.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).pow 2)
              |>.aestronglyMeasurable)
            (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLip_g s ω)
        dsimp only
        calc ∫ ω, (g s ω) ^ 2 ∂P
            ≤ (L : ℝ) * ∑ j : ι, ∫ ω, (Δ k j s ω) ^ 2 ∂P :=
              (integral_mono_ae hg_int_s hdom_s (.of_forall fun ω ↦ hLip_g s ω)).trans_eq
                (by rw [integral_const_mul,
                  integral_finsetSum Finset.univ fun j _ ↦ (hΔ_lp k j s).integrable_sq])
          _ ≤ (L : ℝ) * D k (s : ℝ) := by
              dsimp [D]; rw [Real.toNNReal_coe]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) L.coe_nonneg
              refine integral_mono_ae (hΔ_lp k j s).integrable_sq (hSΔ_lp k j s).integrable_sq
                ((hΔ_cont k j).mono fun ω hc ↦ ?_)
              dsimp only; rw [← sq_abs (Δ k j s ω)]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩) 2
      have hstep_i (i : ι) : ∫ ω, (SΔ (k + 1) i t ω) ^ 2 ∂P ≤
          (L : ℝ) * (3 * (T : ℝ) + 12) * ∫ s in Ioc 0 r, D k s := by
        have hmax := (hΔ_succ_bi k i).integral_sq_sSup_abs_Icc_le (hcW (driver i)) t
        have h0 : ∫ ω, ((0 : Ω → ℝ) ω) ^ 2 ∂P = 0 := by simp
        have hb_le := hcoeff_le _ (hΔ_succ_bi k i).brownianIntegrable_drift fun s ω ↦ by
          dsimp [bn, Δ]; rw [← sq_abs]; exact (hL _ _).1 i
        have hσ_le := hcoeff_le _ (hΔ_succ_bi k i).brownianIntegrable_diffusion fun s ω ↦ by
          dsimp [σn, Δ]; rw [← sq_abs]; exact (hL _ _).2 i (driver i)
        have hT_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
        have hb_nn : 0 ≤ ∫ p, ((bn (k + 1) i - bn k i) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        rw [h0, mul_zero, zero_add] at hmax
        have hb_term : 3 * (t : ℝ) *
            ∫ p, ((bn (k + 1) i - bn k i) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
            3 * (T : ℝ) * ((L : ℝ) * ∫ s in Ioc 0 r, D k s) :=
          (mul_le_mul_of_nonneg_right (by linarith : 3 * (t : ℝ) ≤ 3 * (T : ℝ)) hb_nn).trans
            (mul_le_mul_of_nonneg_left hb_le (by positivity))
        exact hmax.trans ((add_le_add hb_term
          (mul_le_mul_of_nonneg_left hσ_le (by positivity))).trans_eq (by ring))
      exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep_i i).trans_eq
        (by simp; ring)
  have hae_uc : ∀ᵐ ω ∂P, ∀ (N : ℕ) (i : ι),
      UniformCauchySeqOn (fun n t ↦ Xn n i t ω) atTop (Icc 0 (N : ℝ≥0)) := by
    rw [ae_all_iff]; intro N; rw [ae_all_iff]; intro i
    let T : ℝ≥0 := (N : ℝ≥0)
    let C₀ : ℝ := (Fintype.card ι : ℝ) * (M : ℝ) ^ 2 * (3 * (T : ℝ) + 12) * (T : ℝ)
    let K : ℝ := (Fintype.card ι : ℝ) * (L : ℝ) * (3 * (T : ℝ) + 12)
    let Ev (n : ℕ) : Set Ω := {ω | (2 : ℝ)⁻¹ ^ n ≤ SΔ n i T ω}
    have hsum_Ev : (∑' n : ℕ, P (Ev n)) ≠ (⊤ : ℝ≥0∞) := by
      have hreal (n : ℕ) : P.real (Ev n) ≤ C₀ * (4 * K * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
        have hsub : Ev n ⊆ {ω | ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ (SΔ n i T ω) ^ 2} := fun _ hω ↦
          pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) hω 2
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (.of_forall fun ω ↦ sq_nonneg (SΔ n i T ω)) (hSΔ_lp n i T).integrable_sq
          (((2 : ℝ)⁻¹ ^ n) ^ 2)
        have hint_le : ∫ ω, (SΔ n i T ω) ^ 2 ∂P ≤ C₀ * (K * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
          refine (?_ : ∫ ω, (SΔ n i T ω) ^ 2 ∂P ≤ D n (T : ℝ)).trans
            (hD_bound T n (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
          dsimp [D]; rw [Real.toNNReal_coe]
          exact Finset.single_le_sum (f := fun j : ι ↦ ∫ ω, (SΔ n j T ω) ^ 2 ∂P)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hpow4 : (4 : ℝ) ^ n * (((2 : ℝ)⁻¹ ^ n) ^ 2) = 1 := by
          rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
        calc P.real (Ev n)
            ≤ (4 : ℝ) ^ n * ((((2 : ℝ)⁻¹ ^ n) ^ 2) *
                P.real {ω | ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ (SΔ n i T ω) ^ 2}) := by
              rw [← mul_assoc, hpow4, one_mul]; exact measureReal_mono hsub
          _ ≤ (4 : ℝ) ^ n * (C₀ * (K * (T : ℝ)) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hmarkov.trans hint_le) (by positivity)
          _ = C₀ * (4 * K * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
              rw [mul_assoc (4 : ℝ) K (T : ℝ), mul_pow (4 : ℝ) (K * (T : ℝ))]; ring
      have hsumm : Summable (fun n : ℕ ↦ P.real (Ev n)) :=
        Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hreal
          (by simpa [mul_div_assoc] using
            (Real.summable_pow_div_factorial (4 * K * (T : ℝ))).mul_left C₀)
      have heq_enn (n : ℕ) : P (Ev n) = ENNReal.ofReal (P.real (Ev n)) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp_rw [heq_enn]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_Ev, ae_all_iff.mpr fun n ↦ hΔ_cont n i]
      with ω hbc hcont
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbc
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    have htend0 : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num)).const_mul (2 : ℝ)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
    refine ⟨max N₀ N₁, fun m hm n hn t ht ↦ ?_⟩
    have hstep_ge (k : ℕ) (hk : N₀ ≤ k) : dist (Xn k i t ω) (Xn (k + 1) i t ω) ≤ (2 : ℝ)⁻¹ ^ k := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (le_csSup (isCompact_Icc.image (hcont k).abs).bddAbove ⟨t, ht, rfl⟩).trans
        (le_of_not_ge (hN₀ k hk))
    have hle_two (p q : ℕ) (hp : max N₀ N₁ ≤ p) (hpq : p ≤ q) :
        dist (Xn p i t ω) (Xn q i t ω) ≤ 2 * (2 : ℝ)⁻¹ ^ p :=
      calc dist (Xn p i t ω) (Xn q i t ω)
          ≤ ∑ k ∈ Finset.Ico p q, (2 : ℝ)⁻¹ ^ k :=
            (dist_le_Ico_sum_of_dist_le (f := fun k ↦ Xn k i t ω) hpq fun _ _ ↦ le_rfl).trans
              (Finset.sum_le_sum fun k hk ↦
                hstep_ge k ((le_max_left N₀ N₁).trans (hp.trans (Finset.mem_Ico.mp hk).1)))
        _ = ∑ j ∈ Finset.range (q - p), (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ j := by
            rw [Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]
        _ ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ j :=
            Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
        _ = 2 * (2 : ℝ)⁻¹ ^ p := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
    rcases le_total m n with hmn | hnm
    · exact (hle_two m n hm hmn).trans_lt (hN₁ m ((le_max_right N₀ N₁).trans hm))
    · rw [dist_comm]; exact (hle_two n m hn hnm).trans_lt (hN₁ n ((le_max_right N₀ N₁).trans hn))
  let X (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
    (Filter.limsup (fun n ↦ (Xn n i t ω : EReal)) atTop).toReal
  have hX_pred (i : ι) : IsStronglyPredictable ℱ (X i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (measurable_ereal_toReal.comp
      (Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp (hXn_pred n i).measurable))
      |>.stronglyMeasurable
  have hae_unif : ∀ᵐ ω ∂P, ∀ (N : ℕ) (i : ι),
      TendstoUniformlyOn (fun n t ↦ Xn n i t ω) (fun t ↦ X i t ω) atTop (Icc 0 (N : ℝ≥0)) := by
    refine hae_uc.mono fun ω huc N i ↦ (huc N i).tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
    have hcauchy : CauchySeq (fun n ↦ Xn n i t ω) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦
        let ⟨N₀, hN₀⟩ := Metric.uniformCauchySeqOn_iff.mp (huc N i) ε hε
        ⟨N₀, fun m hm n hn ↦ hN₀ m hm n hn t ht⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hy_er : Tendsto (fun n ↦ (Xn n i t ω : EReal)) atTop (𝓝 (y : EReal)) :=
      (continuous_coe_real_ereal.tendsto y).comp hy
    have hlim : X i t ω = y := by dsimp [X]; rw [hy_er.limsup_eq, EReal.toReal_coe]
    rwa [hlim]
  have hXn_cont (n : ℕ) (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Xn n i t ω) := by
    cases n with
    | zero => exact (hXn_bi_zero i).ae_continuous
    | succ m => exact (hXn_bi_succ m i).ae_continuous
  have hX_cont (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ X i t ω) := by
    filter_upwards [hae_unif, ae_all_iff.mpr fun n ↦ hXn_cont n i] with ω hunif hcont
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((hunif N i).continuousOn
      ((Filter.Eventually.of_forall fun n ↦ (hcont n).continuousOn).frequently)).continuousAt
      (Filter.mem_of_superset (Iio_mem_nhds (by exact_mod_cast hN)) fun _ hs ↦ ⟨zero_le, hs.le⟩)
  have hX_init : ∀ᵐ ω ∂P, ∀ i : ι, X i 0 ω = X₀ i ω := by
    filter_upwards [hae_unif,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun n ↦
        (hXn_bi_succ n i).zero_ae_eq (hcW (driver i))] with ω hunif hz0 i
    have hev : (fun n ↦ Xn n i 0 ω) =ᶠ[atTop] fun _ ↦ X₀ i ω :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hz0 i m⟩
    exact tendsto_nhds_unique ((hunif 0 i).tendsto_at (left_mem_Icc.mpr zero_le))
      (tendsto_const_nhds.congr' hev.symm)
  let bX (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := b i (fun k ↦ X k s ω)
  let σX (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σ i (driver i) (fun k ↦ X k s ω)
  have hbX_bi (i : ι) : BrownianIntegrable ℱ P (bX i) :=
    brownianIntegrable_of_ae_bdd (isStronglyPredictable_comp_of_continuous (hcont_b i) hX_pred)
      (.of_forall fun _ _ ↦ (hM _).1 i)
  have hσX_bi (i : ι) : BrownianIntegrable ℱ P (σX i) :=
    brownianIntegrable_of_ae_bdd (isStronglyPredictable_comp_of_continuous (hcont_σ i) hX_pred)
      (.of_forall fun _ _ ↦ (hM _).2 i (driver i))
  have hσ_diff_bdd (n : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : |(σn n i - σX i) s ω| ≤ 2 * (M : ℝ) := by
    have htri : |σn n i s ω - σX i s ω| ≤ |σn n i s ω| + |σX i s ω| := by
      simpa using abs_sub_le (σn n i s ω) 0 (σX i s ω)
    change |σn n i s ω - σX i s ω| ≤ 2 * (M : ℝ)
    linarith [htri, (hM (fun k ↦ Xn n k s ω)).2 i (driver i), (hM (fun k ↦ X k s ω)).2 i (driver i)]
  have hσ_diff_bi (n : ℕ) (i : ι) : BrownianIntegrable ℱ P (σn n i - σX i) :=
    brownianIntegrable_of_ae_bdd ((hσn_bi n i).isStronglyPredictable.sub
      (hσX_bi i).isStronglyPredictable) (.of_forall fun ω s ↦ hσ_diff_bdd n i s ω)
  have hcoord_ito (i : ι) : IsItoProcess ℱ (W (driver i)) P (X i) (bX i) (σX i) := by
    refine ⟨hW (driver i), hcW (driver i), hX_pred i, hX_cont i, (hbX_bi i).isStronglyPredictable,
      (hbX_bi i).locallyBrownianIntegrable.ae_integrableOn,
      (hσX_bi i).locallyBrownianIntegrable, ?_⟩
    have hfixed (t : ℝ≥0) : X i t =ᵐ[P] fun ω ↦
        X i 0 ω + (∫ s in Ioc 0 t, bX i s ω ∂nnvolume) +
          (hW (driver i)).localItoIntegral (σX i) t ω := by
      obtain ⟨N, hN⟩ := exists_nat_ge t
      have ht_mem : t ∈ Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨zero_le, by exact_mod_cast hN⟩
      have hpoint_pt : ∀ᵐ ω ∂P,
          Tendsto (fun n ↦ Xn (n + 1) i t ω) atTop (𝓝 (X i t ω)) ∧
          Tendsto (fun n ↦ ∫ s in Ioc 0 t, bn n i s ω ∂nnvolume) atTop
            (𝓝 (∫ s in Ioc 0 t, bX i s ω ∂nnvolume)) := by
        filter_upwards [hae_unif] with ω hunif
        refine ⟨((hunif N i).tendsto_at ht_mem).comp (tendsto_add_atTop_nat 1),
          tendsto_integral_of_dominated_convergence (fun _ ↦ (M : ℝ))
            (fun n ↦ (((hbn_bi n i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
              |>.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact (hM _).1 i) ?_⟩
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (hcont_b i).continuousAt.tendsto.comp
            (tendsto_pi_nhds.mpr fun k ↦ (hunif N k).tendsto_at ⟨zero_le, hs.2.trans ht_mem.2⟩)
      have hito_sq : Tendsto (fun n ↦
          ∫ ω, (((hW (driver i)).itoIntegral (σn n i) t -
            (hW (driver i)).itoIntegral (σX i) t) ω) ^ 2 ∂P) atTop (𝓝 0) := by
        have heq_fn (n : ℕ) :
            ∫ ω, (((hW (driver i)).itoIntegral (σn n i) t -
              (hW (driver i)).itoIntegral (σX i) t) ω) ^ 2 ∂P =
            ∫ p, ((σn n i - σX i) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
          have hsub_ind := ((hW (driver i)).itoIntegral_sub_indist (hcW (driver i))
            (hσn_bi n i) (hσX_bi i)).ae_eq_eval t
          rw [integral_congr_ae (hsub_ind.symm.mono fun ω hω ↦ by
            simp only [Pi.sub_apply] at hω ⊢; rw [hω]),
            (hW (driver i)).integral_sq_itoIntegral (hcW (driver i)) (hσ_diff_bi n i) t]
        simp_rw [heq_fn]
        simpa using tendsto_integral_of_dominated_convergence
          (F := fun n (p : ℝ≥0 × Ω) ↦ ((σn n i - σX i) p.1 p.2) ^ 2)
          (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (2 * (M : ℝ)) ^ 2)
          (fun n ↦ ((hσ_diff_bi n i).memLp_timeMeasure t).integrable_sq.aestronglyMeasurable)
          (integrable_const _)
          (fun n ↦ .of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hσ_diff_bdd n i p.1 p.2) 2)
          (by
            rw [timeMeasure_def]
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (ae_restrict_mem measurableSet_Ioc),
              Measure.quasiMeasurePreserving_snd.ae hae_unif] with ⟨s, ω⟩ hs hunif
            have h1 := (((hcont_σ i).continuousAt.tendsto.comp
              (tendsto_pi_nhds.mpr fun k ↦
                (hunif N k).tendsto_at ⟨zero_le, hs.2.trans ht_mem.2⟩)).sub_const
              (σX i s ω)).pow 2
            have h0 : ((σ i (driver i) fun k ↦ X k s ω) - σX i s ω) ^ 2 = 0 := by
              dsimp [σX]; ring
            rwa [h0] at h1)
      have hito_l2 : Tendsto (fun n ↦ eLpNorm
          ((hW (driver i)).itoIntegral (σn n i) t - (hW (driver i)).itoIntegral (σX i) t) 2 P)
          atTop (𝓝 0) :=
        tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
          (fun n ↦ ((hW (driver i)).memLp_itoIntegral (hcW (driver i)) (hσn_bi n i) t).sub
            ((hW (driver i)).memLp_itoIntegral (hcW (driver i)) (hσX_bi i) t))
          hito_sq
      obtain ⟨ns, hns_mono, hns_ae⟩ :=
        (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hito_l2).exists_seq_tendsto_ae
      filter_upwards [hpoint_pt, hns_ae, hX_init,
        ((hW (driver i)).localItoIntegral_eq_itoIntegral_indist (hcW (driver i))
          (hσX_bi i)).ae_eq_eval t] with ω ⟨hX_lim, hb_lim⟩ hito_lim h0_eq hloc_eq
      have hrhs_lim : Tendsto (fun k ↦ Xn (ns k + 1) i t ω) atTop
          (𝓝 (X i 0 ω + (∫ s in Ioc 0 t, bX i s ω ∂nnvolume) +
            (hW (driver i)).localItoIntegral (σX i) t ω)) := by
        change Tendsto (fun k ↦ X₀ i ω + (∫ s in Ioc 0 t, bn (ns k) i s ω ∂nnvolume) +
          (hW (driver i)).itoIntegral (σn (ns k) i) t ω) atTop _
        rw [h0_eq i, hloc_eq]
        exact (tendsto_const_nhds.add (hb_lim.comp hns_mono.tendsto_atTop)).add hito_lim
      exact tendsto_nhds_unique (hX_lim.comp hns_mono.tendsto_atTop) hrhs_lim
    have hrhs_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦
        X i 0 ω + (∫ s in Ioc 0 t, bX i s ω ∂nnvolume) +
          (hW (driver i)).localItoIntegral (σX i) t ω) := by
      filter_upwards [(hbX_bi i).locallyBrownianIntegrable.ae_integrableOn,
        (hW (driver i)).ae_continuous_localItoIntegral (hcW (driver i))
          (hσX_bi i).locallyBrownianIntegrable] with ω hint hc_loc
      exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hint)).add hc_loc
    exact (indist_iff_forall_ae_eq (hX_cont i) hrhs_cont).mpr hfixed
  exact ⟨X, IsMultiBrownianItoProcess.of_unique_driver hW hcW driver hcoord_ito
    (fun i j hj ↦ by ext t ω; simp [hzero i j hj]), hX_init⟩

end StrongExistence

end ProbabilityTheory
