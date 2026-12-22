module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Stationary Existence, Multi-Step Doeblin Minorization, and Drift-and-Minorization Ergodicity

This module establishes existence and uniqueness of invariant probability measures and geometric
total-variation convergence for discrete-time Markov transition kernels on arbitrary measurable
spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Existence and uniqueness under global Doeblin minorization**: if a Markov kernel `κ` on a
   nonempty measurable space `X` satisfies global Doeblin minorization with `ε > 0`, the iterates
   `(κ ^ n) ∘ₘ δ_{x₀}` form a total-variation Cauchy sequence whose setwise limit defines a unique
   `κ`-invariant probability measure.
2. **Two-step Doeblin minorization**: if `κ ^ 2` satisfies global Doeblin minorization with `α > 0`,
   then `κ` admits a unique invariant probability measure `π` and every initial probability law `μ₀`
   converges geometrically to `π` at rate `tvDist ((κ ^ n) ∘ₘ μ₀) π ≤ 2 * (1 - α) ^ (n / 2)`.
3. **Bounded Foster–Lyapunov drift plus small-set minorization**: if `V : X → ℝ` is measurable and
   nonnegative with uniform one-step drift `∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K` and
   `κ` is minorized on `{y | V y ≤ R}` (`0 ≤ K < R`) with weight `η > 0`, then `κ ^ 2` satisfies
   global Doeblin minorization with weight `(1 - K / R) * η > 0`, yielding unique ergodicity and
   geometric mixing.
4. **Positive and sharpness witnesses on `ℝ`**: a nonconstant damped-reset Markov kernel on `ℝ`
   with Lyapunov function `V(x) = |x|` witnessing all drift-and-minorization hypotheses, alongside
   `Kernel.id` on `ℝ` showing failure of invariant uniqueness when `η = 0`.

## Main declarations

* `ProbabilityTheory.IsDoeblinMinorized.exists_invariant_probabilityMeasure`,
  `ProbabilityTheory.IsDoeblinMinorized.exists_unique_invariant_probabilityMeasure`: existence and
  uniqueness of an invariant probability measure under global Doeblin minorization with `0 < ε`.
* `ProbabilityTheory.exists_unique_invariant_of_pow_two_isDoeblinMinorized`,
  `ProbabilityTheory.tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized`,
  `ProbabilityTheory.etvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_invariant_of_pow_two_isDoeblinMinorized`: unique
  invariant probability measure and geometric mixing when `κ ^ 2` satisfies Doeblin minorization.
* `ProbabilityTheory.isDoeblinMinorized_pow_two_of_drift_smallSet`,
  `ProbabilityTheory.exists_unique_invariant_of_drift_smallSet`,
  `ProbabilityTheory.tvDist_pow_comp_invariant_le_of_drift_smallSet`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_invariant_of_drift_smallSet`: two-step Doeblin
  minorization, unique stationary law, and geometric total-variation convergence from bounded
  Lyapunov drift and small-set minorization.
* `ProbabilityTheory.exists_unique_invariant_drift_smallSet_real`,
  `ProbabilityTheory.not_exists_unique_invariant_of_drift_zero_minorization_real`: non-vacuity and
  `η = 0` sharpness witnesses on `ℝ`.

## References

* Georg A. Gottwald, Sebastian Reich, *Localized Schr\"odinger Bridge Sampler*, arXiv:2409.07968
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Total-Variation Cauchy Limits and Invariant Probability Measures -/

section InternalCauchyLimit

private lemma ofReal_lim_iUnion_of_unif {X : Type*} [MeasurableSpace X] {μ : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (μ n)] {L : Set X → ℝ} {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ)
    (htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0))
    (hL_tendsto : ∀ {A : Set X}, MeasurableSet A → Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)))
    (hL_nonneg : ∀ {A : Set X}, MeasurableSet A → 0 ≤ L A)
    (hL_unif : ∀ {A : Set X}, MeasurableSet A → ∀ n : ℕ, |(μ n).real A - L A| ≤ C₀ * ρ ^ n)
    {f : ℕ → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    ENNReal.ofReal (L (⋃ i, f i)) = ∑' i, ENNReal.ofReal (L (f i)) := by
  have hfin_sum : ∀ N : ℕ,
      L (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, L (f i) := fun N ↦ by
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hterm : ∀ n, (μ n).real (⋃ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range N, (μ n).real (f i) := fun n ↦
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)
        (fun b _ ↦ measure_ne_top _ _)
    have hsum_t : ∀ k : ℕ, Tendsto (fun n ↦ ∑ i ∈ Finset.range k, (μ n).real (f i)) atTop
        (𝓝 (∑ i ∈ Finset.range k, L (f i))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ihm => simp_rw [Finset.sum_range_succ]; exact ihm.add (hL_tendsto (hf m))
    exact tendsto_nhds_unique (hL_tendsto hmeasN) (by simpa only [← hterm] using hsum_t N)
  let T : ℕ → Set X := fun N ↦ ⋃ i ≥ N, f i
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i
  have hsplit : ∀ N : ℕ, L (⋃ i, f i) = (∑ i ∈ Finset.range N, L (f i)) + L (T N) := fun N ↦ by
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hunion_eq : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ T N := by
      ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, T]
      exact ⟨fun ⟨i, hi⟩ ↦ if h : i < N then Or.inl ⟨i, h, hi⟩
        else Or.inr ⟨i, le_of_not_gt h, hi⟩, fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)
          fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    have hdisjN : Disjoint (⋃ i ∈ Finset.range N, f i) (T N) := by
      rw [Set.disjoint_left]; rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range, T] at hx1 hx2
      obtain ⟨i, hiN, hxi⟩ := hx1; obtain ⟨j, hjN, hxj⟩ := hx2
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hterm : ∀ n, (μ n).real (⋃ i, f i) =
        (μ n).real (⋃ i ∈ Finset.range N, f i) + (μ n).real (T N) := fun n ↦ by
      rw [hunion_eq, measureReal_union hdisjN (hTm N) (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [← hfin_sum N]
    exact tendsto_nhds_unique (hL_tendsto (MeasurableSet.iUnion hf))
      (by simpa only [← hterm] using (hL_tendsto hmeasN).add (hL_tendsto (hTm N)))
  have hT_zero : Tendsto (fun N ↦ L (T N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp htend_bound) (ε / 2) (half_pos hε)
    have hCbound : C₀ * ρ ^ n₀ < ε / 2 := by
      have := hn₀ n₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n₀))] at this
    have hT_anti : Antitone T := fun a b hab ↦
      iUnion₂_mono' fun i hi ↦ ⟨i, le_trans hab hi, subset_rfl⟩
    have hT_inter : (⋂ N, T N) = ∅ := by
      ext x; simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, T]
      by_contra hall; push Not at hall
      obtain ⟨i, -, hxi⟩ := hall 0; obtain ⟨j, hj1, hxj⟩ := hall (i + 1)
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hμT : Tendsto (fun N ↦ (μ n₀).real (T N)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
        ⟨0, measure_ne_top (μ n₀) _⟩
      rw [hT_inter, measure_empty] at h1
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμT) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nonneg (hTm N))]
    have hμN : (μ n₀).real (T N) < ε / 2 := by
      have := hN₀ N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    have hsub : L (T N) - (μ n₀).real (T N) ≤ C₀ * ρ ^ n₀ :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hL_unif (hTm N) n₀))
    linarith
  have hhasSum : HasSum (fun i ↦ L (f i)) (L (⋃ i, f i)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL_nonneg (hf i)),
      show (fun N ↦ ∑ i ∈ Finset.range N, L (f i)) = fun N ↦ L (⋃ i, f i) - L (T N) from
        funext fun N ↦ by linarith [hsplit N]]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_zero
  rw [← hhasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL_nonneg (hf i)) hhasSum.summable]

private lemma exists_tvDist_limit_probabilityMeasure {X : Type*} [MeasurableSpace X]
    {μ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (μ n)] {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hcauchy : ∀ n m : ℕ, tvDist (μ n) (μ (n + m)) ≤ C₀ * ρ ^ n) :
    ∃ π : Measure X, IsProbabilityMeasure π ∧
      Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) := by
  have hevent : ∀ {A : Set X}, MeasurableSet A → ∀ n m : ℕ,
      |(μ n).real A - (μ (n + m)).real A| ≤ C₀ * ρ ^ n := fun hA n m ↦
    (abs_measureReal_sub_le_tvDist hA).trans (hcauchy n m)
  have htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C₀
  have hlim : ∀ {A : Set X}, MeasurableSet A →
      ∃ L : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 L) := fun hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_bound) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Real.dist_eq]
    have hbound := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 m))] at hbound
    exact (hevent hA m k).trans_lt hbound
  let L : Set X → ℝ := fun A ↦ limUnder atTop (fun n ↦ (μ n).real A)
  have hL_tendsto : ∀ {A : Set X}, MeasurableSet A →
      Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)) := fun hA ↦ by
    obtain ⟨l, hl⟩ := hlim hA; rwa [show L _ = l from hl.limUnder_eq]
  have hL_nonneg : ∀ {A : Set X}, MeasurableSet A → 0 ≤ L A := fun hA ↦
    ge_of_tendsto (hL_tendsto hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hL_unif : ∀ {A : Set X}, MeasurableSet A → ∀ n : ℕ,
      |(μ n).real A - L A| ≤ C₀ * ρ ^ n := fun {A} hA n ↦ by
    have ht0 : Tendsto (fun m ↦ (μ (n + m)).real A) atTop (𝓝 (L A)) := by
      simpa only [Function.comp_def, add_comm] using (hL_tendsto hA).comp (tendsto_add_atTop_nat n)
    exact le_of_tendsto (tendsto_const_nhds.sub ht0).abs
      (Eventually.of_forall fun m ↦ hevent hA n m)
  have hL_empty : L ∅ = 0 := tendsto_nhds_unique (hL_tendsto .empty)
    (by simp only [measureReal_empty]; exact tendsto_const_nhds)
  have hL_univ : L univ = 1 := tendsto_nhds_unique (hL_tendsto .univ)
    (by simp only [Measure.real, measure_univ, ENNReal.toReal_one]; exact tendsto_const_nhds)
  let π : Measure X := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (L A)) (by simp [hL_empty])
    fun f hf hdisj ↦ ofReal_lim_iUnion_of_unif hC0 hρ0 htend_bound hL_tendsto hL_nonneg hL_unif
      hf hdisj
  have hπ_apply : ∀ {A : Set X}, MeasurableSet A → π A = ENNReal.ofReal (L A) := fun {A} hA ↦
    Measure.ofMeasurable_apply A hA
  have hπ_prob : IsProbabilityMeasure π := ⟨by rw [hπ_apply .univ, hL_univ, ENNReal.ofReal_one]⟩
  have hπ_real : ∀ {A : Set X}, MeasurableSet A → π.real A = L A := fun hA ↦ by
    rw [Measure.real, hπ_apply hA, ENNReal.toReal_ofReal (hL_nonneg hA)]
  have htv_le : ∀ n : ℕ, tvDist (μ n) π ≤ 2 * (C₀ * ρ ^ n) := fun n ↦ by
    have hetv : etvDist (μ n) π ≤ 2 * ENNReal.ofReal (C₀ * ρ ^ n) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      have hsub : (μ n).real A ≤ π.real A + C₀ * ρ ^ n := by
        rw [hπ_real hA]; linarith [(le_abs_self _).trans (hL_unif hA n)]
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rwa [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n)),
        ofReal_measureReal, ofReal_measureReal] at h1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg hρ0 n)), ← tvDist] at htr
  refine ⟨π, hπ_prob, squeeze_zero (fun _ ↦ tvDist_nonneg) htv_le ?_⟩
  simpa only [mul_zero] using htend_bound.const_mul 2

private def diracIterate {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (x₀ : X) (n : ℕ) :
    Measure X :=
  (κ ^ n : Kernel X X) ∘ₘ Measure.dirac x₀

private instance isProbabilityMeasure_diracIterate {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (x₀ : X) (n : ℕ) :
    IsProbabilityMeasure (diracIterate κ x₀ n) := by
  dsimp [diracIterate]
  infer_instance

private lemma comp_diracIterate {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    (x₀ : X) (n : ℕ) :
    κ ∘ₘ diracIterate κ x₀ n = diracIterate κ x₀ (n + 1) := by
  dsimp [diracIterate]
  rw [Measure.comp_assoc, Nat.add_comm n 1, Kernel.pow_add κ 1 n, pow_one]

end InternalCauchyLimit

section GlobalDoeblinInvariantExistence

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {κ : Kernel X X} [IsMarkovKernel κ]
  {ε : ℝ} {ν : Measure X}

/-- **Existence of an invariant probability measure under global Doeblin minorization**: if `κ`
is a Markov kernel on a nonempty measurable space `X` satisfying global Doeblin minorization with
parameters `(ε, ν)` and `0 < ε`, then `κ` admits at least one invariant probability measure `μ`.
-/
theorem IsDoeblinMinorized.exists_invariant_probabilityMeasure (h : IsDoeblinMinorized κ ε ν)
    (hε : 0 < ε) : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1ε0 : 0 ≤ 1 - ε := sub_nonneg.mpr h.eps_le_one
  have h1ε1 : 1 - ε < 1 := sub_lt_self 1 hε
  obtain ⟨μ, hμ_prob, htend⟩ := exists_tvDist_limit_probabilityMeasure
    (μ := diracIterate κ x₀) (by norm_num : (0 : ℝ) ≤ 2) h1ε0 h1ε1
    (fun n m ↦ h.tvDist_pow_comp_pow_add_le (μ := Measure.dirac x₀) n m)
  refine ⟨μ, hμ_prob, tvDist_eq_zero_iff.mp (le_antisymm ?_ tvDist_nonneg)⟩
  have hbound : ∀ n : ℕ,
      tvDist (κ ∘ₘ μ) μ ≤ tvDist (diracIterate κ x₀ n) μ + tvDist (diracIterate κ x₀ (n + 1)) μ :=
    fun n ↦ by
      calc
        tvDist (κ ∘ₘ μ) μ
          ≤ tvDist (κ ∘ₘ μ) (κ ∘ₘ diracIterate κ x₀ n) + tvDist (κ ∘ₘ diracIterate κ x₀ n) μ :=
            tvDist_triangle _ _ _
        _ ≤ tvDist (diracIterate κ x₀ n) μ + tvDist (diracIterate κ x₀ (n + 1)) μ :=
            add_le_add ((ProbabilityTheory.tvDist_comp_le κ (by simp)).trans_eq (tvDist_comm _ _))
              (by rw [comp_diracIterate])
  have htend_rhs : Tendsto
      (fun n : ℕ ↦ tvDist (diracIterate κ x₀ n) μ + tvDist (diracIterate κ x₀ (n + 1)) μ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using htend.add (htend.comp (tendsto_add_atTop_nat 1))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hbound)

/-- **Existence and uniqueness of the invariant probability measure under global Doeblin
minorization**: on a nonempty measurable space `X`, a Markov kernel `κ` satisfying global Doeblin
minorization with `0 < ε` admits a unique invariant probability measure. -/
theorem IsDoeblinMinorized.exists_unique_invariant_probabilityMeasure
    (h : IsDoeblinMinorized κ ε ν) (hε : 0 < ε) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  obtain ⟨μ, hμ_prob, hμ_inv⟩ := h.exists_invariant_probabilityMeasure hε
  exact ⟨μ, ⟨hμ_prob, hμ_inv⟩, fun μ' ⟨hμ'_prob, hμ'_inv⟩ ↦ h.eq_of_invariant hε hμ'_inv hμ_inv⟩

end GlobalDoeblinInvariantExistence

/-! ### Two-Step Doeblin Minorization and Geometric Mixing -/

section TwoStepDoeblin

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ] {α : ℝ}
  {ν : Measure X}

/-- **Existence and uniqueness of the invariant probability measure from two-step Doeblin
minorization**: if `κ` is a Markov kernel on a nonempty measurable space `X` whose two-step iterate
`κ ^ 2` satisfies global Doeblin minorization with `0 < α`, then `κ` admits a unique invariant
probability measure. -/
theorem exists_unique_invariant_of_pow_two_isDoeblinMinorized [Nonempty X]
    (h : IsDoeblinMinorized (κ ^ 2) α ν) (hα : 0 < α) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  obtain ⟨μ, hμ_prob, hμ_inv2⟩ := h.exists_invariant_probabilityMeasure hα
  have hcomm : (κ ^ 2 : Kernel X X) ∘ₖ κ = κ ∘ₖ (κ ^ 2 : Kernel X X) := by
    calc
      (κ ^ 2 : Kernel X X) ∘ₖ κ = (κ ^ 2 : Kernel X X) ∘ₖ (κ ^ 1) := by rw [pow_one]
      _ = κ ^ (2 + 1) := (Kernel.pow_add κ 2 1).symm
      _ = κ ^ (1 + 2) := by ring_nf
      _ = (κ ^ 1) ∘ₖ (κ ^ 2 : Kernel X X) := Kernel.pow_add κ 1 2
      _ = κ ∘ₖ (κ ^ 2 : Kernel X X) := by rw [pow_one]
  have hstep_inv2 : (κ ^ 2).Invariant (κ ∘ₘ μ) := by
    rw [Kernel.Invariant, Measure.comp_assoc, hcomm, ← Measure.comp_assoc, hμ_inv2.def]
  have hμ_inv : κ.Invariant μ := h.eq_of_invariant hα hstep_inv2 hμ_inv2
  exact ⟨μ, ⟨hμ_prob, hμ_inv⟩,
    fun μ' ⟨hμ'_prob, hμ'_inv⟩ ↦ h.eq_of_invariant hα (hμ'_inv.pow 2) hμ_inv2⟩

/-- **Geometric total-variation convergence from two-step Doeblin minorization (`ℝ`)**: if
`κ ^ 2` satisfies global Doeblin minorization with `(α, ν)` and `π` is a `κ`-invariant
probability measure, then for every initial probability measure `μ₀` and `n : ℕ`,
`tvDist ((κ ^ n) ∘ₘ μ₀) π ≤ 2 * (1 - α) ^ (n / 2)`. -/
theorem tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized
    (h : IsDoeblinMinorized (κ ^ 2) α ν) {μ₀ π : Measure X} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₀) π ≤ 2 * (1 - α) ^ (n / 2) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr h.eps_le_one
  have hpow0 : 0 ≤ (1 - α) ^ (n / 2) := pow_nonneg h1α0 (n / 2)
  have hπ2 : (κ ^ 2).Invariant π := hπ.pow 2
  have htv_le_two : ∀ (μ : Measure X) [IsProbabilityMeasure μ], tvDist μ π ≤ 2 := fun μ _ ↦
    tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  rcases Nat.mod_two_eq_zero_or_one n with hmod0 | hmod1
  · have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn, pow_mul]
    calc
      tvDist (((κ ^ 2 : Kernel X X) ^ (n / 2)) ∘ₘ μ₀) π
        ≤ (1 - α) ^ (n / 2) * tvDist μ₀ π := h.tvDist_pow_comp_invariant_le hπ2 (n / 2)
      _ ≤ (1 - α) ^ (n / 2) * 2 := mul_le_mul_of_nonneg_left (htv_le_two μ₀) hpow0
      _ = 2 * (1 - α) ^ (n / 2) := mul_comm _ _
  · have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn, Kernel.pow_add κ (2 * (n / 2)) 1, pow_one, ← Measure.comp_assoc, pow_mul]
    calc
      tvDist (((κ ^ 2 : Kernel X X) ^ (n / 2)) ∘ₘ (κ ∘ₘ μ₀)) π
        ≤ (1 - α) ^ (n / 2) * tvDist (κ ∘ₘ μ₀) π :=
          h.tvDist_pow_comp_invariant_le (μ := κ ∘ₘ μ₀) hπ2 (n / 2)
      _ ≤ (1 - α) ^ (n / 2) * 2 := mul_le_mul_of_nonneg_left (htv_le_two (κ ∘ₘ μ₀)) hpow0
      _ = 2 * (1 - α) ^ (n / 2) := mul_comm _ _

/-- **Geometric total-variation convergence from two-step Doeblin minorization (`ℝ≥0∞`)**: if
`κ ^ 2` satisfies global Doeblin minorization with `(α, ν)` and `π` is a `κ`-invariant
probability measure, then `etvDist ((κ ^ n) ∘ₘ μ₀) π ≤ 2 * ENNReal.ofReal (1 - α) ^ (n / 2)`. -/
theorem etvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized
    (h : IsDoeblinMinorized (κ ^ 2) α ν) {μ₀ π : Measure X} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ₀) π ≤ 2 * ENNReal.ofReal (1 - α) ^ (n / 2) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr h.eps_le_one
  have hreal := ENNReal.ofReal_le_ofReal
    (tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized h hπ n (μ₀ := μ₀))
  rwa [ofReal_tvDist, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow h1α0] at hreal

/-- **Asymptotic total-variation mixing from two-step Doeblin minorization**: if `κ ^ 2` satisfies
global Doeblin minorization with `0 < α` and `π` is a `κ`-invariant probability measure, then
`tvDist ((κ ^ n) ∘ₘ μ₀) π → 0` as `n → ∞` for every initial probability measure `μ₀`. -/
theorem tendsto_tvDist_pow_comp_invariant_of_pow_two_isDoeblinMinorized
    (h : IsDoeblinMinorized (κ ^ 2) α ν) (hα : 0 < α) {μ₀ π : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₀) π) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr h.eps_le_one
  have h1α1 : 1 - α < 1 := sub_lt_self 1 hα
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (1 - α) ^ (n / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp hhalf).const_mul 2
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized h hπ) hpow

end TwoStepDoeblin

/-! ### Bounded Lyapunov Drift and Small-Set Doeblin Minorization -/

section DriftSmallSetErgodicity

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ]

/-- **Two-step global Doeblin minorization from bounded Lyapunov drift and small-set
minorization**: if `V : X → ℝ` is measurable with uniform one-step positive-part Lebesgue drift
`∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K` for all `x : X`, and `κ` satisfies small-set
Doeblin minorization on `{y | V y ≤ R}` (`0 ≤ K < R`) with parameters `(η, ν₀)` and `0 < η`, then
`κ ^ 2` satisfies global Doeblin minorization with parameters `((1 - K / R) * η, ν₀)`. -/
theorem isDoeblinMinorized_pow_two_of_drift_smallSet {V : X → ℝ} (hV_meas : Measurable V)
    {K R η : ℝ} (hK : 0 ≤ K) (hKR : K < R) (hη : 0 < η) {ν₀ : Measure X}
    (h_drift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K)
    (h_small : IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀) :
    IsDoeblinMinorized (κ ^ 2) ((1 - K / R) * η) ν₀ := by
  have hR_pos : 0 < R := lt_of_le_of_lt hK hKR
  have hKR_div : K / R ≤ 1 := (div_le_one hR_pos).mpr hKR.le
  have h1KR : 0 ≤ 1 - K / R := sub_nonneg.mpr hKR_div
  have : IsProbabilityMeasure ν₀ := h_small.isProbabilityMeasure
  refine isDoeblinMinorized_iff.mpr ⟨mul_nonneg h1KR hη.le, this, fun x B hB ↦ ?_⟩
  let C : Set X := {y | V y ≤ R}
  have hC : MeasurableSet C := measurableSet_le hV_meas measurable_const
  have hcompl_eq : Cᶜ = {y | R < V y} := by ext y; simp [C]
  have hmarkov : κ x Cᶜ ≤ ENNReal.ofReal (K / R) := by
    have hsub : Cᶜ ⊆ {y | ENNReal.ofReal R ≤ ENNReal.ofReal (V y)} := by
      intro y hy
      rw [hcompl_eq, Set.mem_ofPred_eq] at hy
      exact ENNReal.ofReal_le_ofReal hy.le
    have hmul : ENNReal.ofReal R * κ x Cᶜ ≤ ENNReal.ofReal R * ENNReal.ofReal (K / R) := by
      calc
        ENNReal.ofReal R * κ x Cᶜ
          ≤ ENNReal.ofReal R * κ x {y | ENNReal.ofReal R ≤ ENNReal.ofReal (V y)} := by gcongr
        _ ≤ ∫⁻ y, ENNReal.ofReal (V y) ∂κ x :=
          mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp hV_meas) (ENNReal.ofReal R)
        _ ≤ ENNReal.ofReal K := h_drift x
        _ = ENNReal.ofReal (R * (K / R)) := by rw [mul_div_cancel₀ K hR_pos.ne']
        _ = ENNReal.ofReal R * ENNReal.ofReal (K / R) := ENNReal.ofReal_mul hR_pos.le
    have hR_ne_zero : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR_pos).ne'
    exact (ENNReal.mul_le_mul_iff_right hR_ne_zero ENNReal.ofReal_ne_top).mp hmul
  have hC_lower : ENNReal.ofReal (1 - K / R) ≤ κ x C := by
    have hsum : κ x C + κ x Cᶜ = 1 := by
      rw [measure_add_measure_compl hC, measure_univ]
    have hsub : 1 - ENNReal.ofReal (K / R) ≤ 1 - κ x Cᶜ := tsub_le_tsub_left hmarkov 1
    have h1_sub : 1 - κ x Cᶜ = κ x C := by
      rw [← hsum, add_comm]
      exact ENNReal.add_sub_cancel_left (measure_ne_top (κ x) Cᶜ)
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (div_nonneg hK hR_pos.le),
      ENNReal.ofReal_one, h1_sub] at hsub
  calc
    ENNReal.ofReal ((1 - K / R) * η) * ν₀ B
      = ENNReal.ofReal (1 - K / R) * (ENNReal.ofReal η * ν₀ B) := by
        rw [ENNReal.ofReal_mul h1KR, mul_assoc]
    _ ≤ κ x C * (ENNReal.ofReal η * ν₀ B) := by gcongr
    _ = ∫⁻ _ in C, ENNReal.ofReal η * ν₀ B ∂κ x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in C, κ y B ∂κ x :=
      setLIntegral_mono' hC fun y hy ↦ h_small.le_apply hy hB
    _ ≤ ∫⁻ y, κ y B ∂κ x := setLIntegral_le_lintegral C _
    _ = (κ ^ 2) x B := by
      rw [pow_two]
      exact (Kernel.comp_apply' κ κ x hB).symm

/-- **Existence and uniqueness of the invariant probability measure under bounded Lyapunov drift
and small-set Doeblin minorization**: if `V : X → ℝ` is measurable on a nonempty measurable space
`X` with uniform drift `∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K` and `κ` is minorized on
`{y | V y ≤ R}` (`0 ≤ K < R`) with `0 < η`, then `κ` admits a unique invariant probability
measure. -/
theorem exists_unique_invariant_of_drift_smallSet [Nonempty X] {V : X → ℝ} (hV_meas : Measurable V)
    {K R η : ℝ} (hK : 0 ≤ K) (hKR : K < R) (hη : 0 < η) {ν₀ : Measure X}
    (h_drift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K)
    (h_small : IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  have hR_pos : 0 < R := lt_of_le_of_lt hK hKR
  have hα : 0 < (1 - K / R) * η :=
    mul_pos (sub_pos.mpr ((div_lt_one hR_pos).mpr hKR)) hη
  exact exists_unique_invariant_of_pow_two_isDoeblinMinorized
    (isDoeblinMinorized_pow_two_of_drift_smallSet hV_meas hK hKR hη h_drift h_small) hα

/-- **Geometric total-variation convergence rate under bounded Lyapunov drift and small-set
Doeblin minorization**: under bounded drift `K < R` and small-set minorization with weight `0 < η`
on `{y | V y ≤ R}`, for any `κ`-invariant probability measure `π` and initial probability measure
`μ₀`, `tvDist ((κ ^ n) ∘ₘ μ₀) π ≤ 2 * (1 - (1 - K / R) * η) ^ (n / 2)`. -/
theorem tvDist_pow_comp_invariant_le_of_drift_smallSet {V : X → ℝ} (hV_meas : Measurable V)
    {K R η : ℝ} (hK : 0 ≤ K) (hKR : K < R) (hη : 0 < η) {ν₀ : Measure X}
    (h_drift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K)
    (h_small : IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀) {μ₀ π : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] (hπ : κ.Invariant π) (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₀) π ≤ 2 * (1 - (1 - K / R) * η) ^ (n / 2) :=
  tvDist_pow_comp_invariant_le_of_pow_two_isDoeblinMinorized
    (isDoeblinMinorized_pow_two_of_drift_smallSet hV_meas hK hKR hη h_drift h_small) hπ n

/-- **Asymptotic total-variation mixing under bounded Lyapunov drift and small-set Doeblin
minorization**: under the hypotheses of `exists_unique_invariant_of_drift_smallSet`,
`tvDist ((κ ^ n) ∘ₘ μ₀) π → 0` as `n → ∞` for every initial probability measure `μ₀`. -/
theorem tendsto_tvDist_pow_comp_invariant_of_drift_smallSet {V : X → ℝ} (hV_meas : Measurable V)
    {K R η : ℝ} (hK : 0 ≤ K) (hKR : K < R) (hη : 0 < η) {ν₀ : Measure X}
    (h_drift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K)
    (h_small : IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀) {μ₀ π : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₀) π) atTop (𝓝 0) := by
  have hR_pos : 0 < R := lt_of_le_of_lt hK hKR
  have hα : 0 < (1 - K / R) * η :=
    mul_pos (sub_pos.mpr ((div_lt_one hR_pos).mpr hKR)) hη
  exact tendsto_tvDist_pow_comp_invariant_of_pow_two_isDoeblinMinorized
    (isDoeblinMinorized_pow_two_of_drift_smallSet hV_meas hK hKR hη h_drift h_small) hα hπ

end DriftSmallSetErgodicity

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section RealWitnesses

private def dampedResetKernelReal : Kernel ℝ ℝ where
  toFun x := if |x| ≤ 1
    then (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac 0
    else Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hid : Measurable fun x : ℝ ↦ Measure.dirac x B := by
      simpa only [Kernel.id_apply] using (Kernel.id : Kernel ℝ ℝ).measurable_coe hB
    have hset : MeasurableSet {x : ℝ | |x| ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    have hfn : (fun x : ℝ ↦
        (if |x| ≤ 1
          then (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac 0
          else Measure.dirac 0) B) =
        fun x ↦ if |x| ≤ 1
          then (1 / 2 : ℝ≥0∞) * Measure.dirac x B + (1 / 2 : ℝ≥0∞) * Measure.dirac 0 B
          else Measure.dirac 0 B := by
      ext x; split_ifs <;> simp
    rw [hfn]
    exact Measurable.ite hset ((measurable_const.mul hid).add measurable_const) measurable_const

private lemma isMarkovKernel_dampedResetKernelReal : IsMarkovKernel dampedResetKernelReal := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  dsimp [dampedResetKernelReal]
  split_ifs with hx
  · simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  · exact measure_univ

/-- **Non-vacuity witness on `ℝ`**: there exist a nonconstant Markov kernel `κ` on `ℝ`, a
nonconstant Lyapunov function `V(x) = |x|`, constants `0 ≤ K < R`, `0 < η`, and a probability
measure `ν₀` jointly satisfying all drift and small-set minorization hypotheses and admitting a
unique invariant probability measure. -/
theorem exists_unique_invariant_drift_smallSet_real :
    ∃ (κ : Kernel ℝ ℝ) (V : ℝ → ℝ) (K R η : ℝ) (ν₀ : Measure ℝ),
      IsMarkovKernel κ ∧ κ ≠ Kernel.const ℝ ν₀ ∧ Measurable V ∧ (∀ x, 0 ≤ V x) ∧
        0 ≤ K ∧ K < R ∧ 0 < η ∧ (∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K) ∧
        IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀ ∧
        ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  have hmk : IsMarkovKernel dampedResetKernelReal := isMarkovKernel_dampedResetKernelReal
  have hV_meas : Measurable (fun x : ℝ ↦ |x|) := measurable_norm
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  have hne : dampedResetKernelReal ≠ Kernel.const ℝ (Measure.dirac (0 : ℝ)) := by
    intro heq
    have h1 : dampedResetKernelReal 1 {1} = Kernel.const ℝ (Measure.dirac (0 : ℝ)) 1 {1} :=
      congrArg (fun k : Kernel ℝ ℝ ↦ k 1 {1}) heq
    dsimp [dampedResetKernelReal] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : |(1 : ℝ)| ≤ 1) h] at h1
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_singleton (1 : ℝ)), mul_one,
      Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton (1 : ℝ)),
      indicator_of_notMem (by simp : (0 : ℝ) ∉ ({1} : Set ℝ)), mul_zero, add_zero] at h1
    norm_num at h1
  have hdrift : ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal |y| ∂(dampedResetKernelReal x) ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    have hmeas_ofReal : Measurable (fun y : ℝ ↦ ENNReal.ofReal |y|) :=
      ENNReal.measurable_ofReal.comp hV_meas
    dsimp [dampedResetKernelReal]
    split_ifs with hx
    · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hmeas_ofReal, lintegral_dirac' _ hmeas_ofReal]
      simp only [abs_zero, ENNReal.ofReal_zero, smul_eq_mul, mul_zero, add_zero]
      have hle : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal |x| ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 1 :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) _
      rw [ENNReal.ofReal_one, mul_one] at hle
      exact hle.trans_eq hhalf.symm
    · rw [lintegral_dirac' _ hmeas_ofReal]
      simp
  have hsmall : IsSmallSetDoeblinMinorized dampedResetKernelReal {y : ℝ | |y| ≤ 1} (1 / 2)
      (Measure.dirac (0 : ℝ)) := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun x hx B _ ↦ ?_⟩
    have hx' : |x| ≤ 1 := hx
    dsimp [dampedResetKernelReal]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hhalf]
    exact le_add_self
  exact ⟨dampedResetKernelReal, fun x ↦ |x|, 1 / 2, 1, 1 / 2, Measure.dirac 0,
    hmk, hne, hV_meas, fun _ ↦ abs_nonneg _, by norm_num, by norm_num, by norm_num,
    hdrift, hsmall, exists_unique_invariant_of_drift_smallSet hV_meas
      (by norm_num) (by norm_num) (by norm_num) hdrift hsmall⟩

/-- **Sharpness witness at `η = 0` on `ℝ`**: when the small-set minorization weight degenerates to
`η = 0`, all remaining drift and small-set hypotheses hold for `Kernel.id` on `ℝ` with `V = 0`,
`K = 0`, `R = 1`, and `ν₀ = Measure.dirac 0`, yet `Kernel.id` fails uniqueness of invariant
probability measures because `Measure.dirac 0 ≠ Measure.dirac 1` are both `Kernel.id`-invariant. -/
theorem not_exists_unique_invariant_of_drift_zero_minorization_real :
    ∃ (κ : Kernel ℝ ℝ) (V : ℝ → ℝ) (K R η : ℝ) (ν₀ : Measure ℝ),
      IsMarkovKernel κ ∧ Measurable V ∧ (∀ x, 0 ≤ V x) ∧ 0 ≤ K ∧ K < R ∧ η = 0 ∧
        (∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂κ x ≤ ENNReal.ofReal K) ∧
        IsSmallSetDoeblinMinorized κ {y | V y ≤ R} η ν₀ ∧
        ¬ (∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ κ.Invariant μ) := by
  refine ⟨Kernel.id, fun _ ↦ 0, 0, 1, 0, Measure.dirac 0, inferInstance, measurable_const,
    fun _ ↦ le_rfl, le_rfl, zero_lt_one, rfl, fun _ ↦ by simp,
    isSmallSetDoeblinMinorized_zero Kernel.id _ (Measure.dirac 0), fun huniq ↦ ?_⟩
  obtain ⟨μ, _, hμ_uniq⟩ := huniq
  have h0 : Measure.dirac (0 : ℝ) = μ := hμ_uniq (Measure.dirac 0) ⟨inferInstance, by
    rw [Kernel.Invariant, Measure.id_comp]⟩
  have h1 : Measure.dirac (1 : ℝ) = μ := hμ_uniq (Measure.dirac 1) ⟨inferInstance, by
    rw [Kernel.Invariant, Measure.id_comp]⟩
  have heq : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = (Measure.dirac (1 : ℝ)) {(0 : ℝ)} := by
    rw [h0, h1]
  simp at heq

end RealWitnesses

end ProbabilityTheory
