module

public import PaperLib.Combinatorics.Discrepancy.FisherPartialColoring

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.UniformSampling

/-!
# Independent Bernoulli Subset Measures and Iterated Thinning

This module formalizes independent Bernoulli subset measures and randomized Beck transference via
iterated thinning (Smirnov and Vershynin, 2026, *Discrepancy and Fisher information*):

1. **Independent Bernoulli subset measure (`Discrepancy.bernoulliSubsetMeasure`)**: product
   Bernoulli law on $\mathrm{Finset}\,(\mathrm{Fin}\,N)$ including each coordinate
   $i \in \mathrm{Fin}\,N$ independently with probability $p \in [0, 1]$, realized at $p = 2^{-k}$
   as the all-$+1$ survival set of $k$ independent Rademacher fate vectors.
2. **Iterated thinning (`Discrepancy.iteratedThinningConst`,
   `Discrepancy.exists_iteratedThinning_kernel_zero`,
   `Discrepancy.exists_iteratedThinning_kernel`)**: assuming
   `Discrepancy.OnlineFisherPartialColoring`, for $N = n 2^k$ ($n \ge 1$, $0 < \delta < 1$) and
   vectors $v_i \in \mathbb{R}^D$ with $\lVert v_i \rVert_2 \le 1$, constructs a Markov kernel
   $\kappa$ taking a Bernoulli($2^{-k}$) subset $S \subseteq \mathrm{Fin}\,N$ to
   $Q \subseteq \mathrm{Fin}\,N$ with $\mathbb{E}|Q \cap S| \ge n(1 - \delta)$ and
   $\lVert n^{-1}\sum_{i \in Q} v_i - N^{-1}\sum_{i \in \mathrm{Fin}\,N} v_i \rVert_\infty \le
   (C_{\mathrm{thin}} / n)(k / \delta + \log(2n))$ where $C_{\mathrm{thin}} = 2\pi +
   C_{\mathrm{fc}}$, plus the unconditional $k = 0$ case.

## Main declarations

* `Discrepancy.bernoulliSubsetMeasure`, `Discrepancy.bernoulliSubsetMeasure_def`,
  `Discrepancy.instIsProbabilityMeasureBernoulliSubsetMeasure`,
  `Discrepancy.bernoulliSubsetMeasure_singleton`,
  `Discrepancy.bernoulliSubsetMeasure_real_singleton`,
  `Discrepancy.bernoulliSubsetMeasure_real_mem`: independent Bernoulli subset probability measure on
  $\mathrm{Finset}\,(\mathrm{Fin}\,N)$.
* `Discrepancy.iteratedThinningConst`, `Discrepancy.iteratedThinningConst_def`,
  `Discrepancy.iteratedThinningConst_pos`, `Discrepancy.exists_iteratedThinning_kernel_zero`,
  `Discrepancy.exists_iteratedThinning_kernel`: iterated-thinning constant $2\pi + 2\pi / \log 2$
  and randomized transference Markov kernel.

## References

* Gleb Smirnov, Roman Vershynin, *Random sets are close to low-discrepancy sets*,
  arXiv:2607.12263 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Discrepancy

local instance instDiscreteMeasurableSpaceUnitsIntIt : DiscreteMeasurableSpace ℤˣ where
  forall_measurableSet s := ⟨Units.val '' s, trivial, Set.preimage_image_eq s Units.val_injective⟩

/-! ### Section 1: Finite-Space Measure Helpers -/

section FiniteMeasureHelpers

private lemma compProd_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  classical
  rw [Measure.compProd_apply (measurableSet_singleton (a, b))]
  have hpre : ∀ x : α, Prod.mk x ⁻¹' {(a, b)} = if x = a then ({b} : Set β) else ∅ := by
    intro x; ext y; by_cases hxa : x = a <;> simp [hxa]
  simp_rw [hpre]
  have hfn : (fun x : α ↦ κ x (if x = a then ({b} : Set β) else ∅)) =
      Set.indicator {a} (fun x ↦ κ x {b}) := by
    ext x; by_cases hxa : x = a <;> simp [hxa]
  rw [hfn, lintegral_indicator (measurableSet_singleton a), lintegral_singleton, mul_comm]

private lemma compProd_real_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ).real {(a, b)} = μ.real {a} * (κ a).real {b} := by
  simp [measureReal_def, compProd_singleton_apply, ENNReal.toReal_mul]

private lemma measureReal_eq_sum_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α)
    [DecidablePred (· ∈ S)] :
    μ.real S = ∑ x ∈ Finset.univ.filter (· ∈ S), μ.real {x} := by
  let F : Finset α := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ x ∈ F, ({x} : Set α) := by ext y; simp [F]
  change μ.real S = ∑ x ∈ F, μ.real {x}
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)]

private lemma measure_eq_of_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  have := Fintype.ofFinite α
  ext E _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),
    ← ENNReal.ofReal_toReal (measure_ne_top ν E), ← measureReal_def, ← measureReal_def]
  congr 1
  rw [measureReal_eq_sum_filter μ E, measureReal_eq_sum_filter ν E]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma compProd_real_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (E : Set (α × β)) [DecidablePred (· ∈ E)] :
    (μ ⊗ₘ κ).real E =
      ∑ p ∈ Finset.univ.filter (· ∈ E), μ.real {p.1} * (κ p.1).real {p.2} := by
  rw [measureReal_eq_sum_filter (μ ⊗ₘ κ) E]
  exact Finset.sum_congr rfl fun p _ ↦ compProd_real_singleton_apply μ κ p.1 p.2

private lemma comp_real_singleton_apply {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (η : Kernel α β) [IsMarkovKernel η] (μ : Measure α) [IsFiniteMeasure μ] (b : β) :
    (η ∘ₘ μ).real {b} = ∑ a : α, μ.real {a} * (η a).real {b} := by
  rw [Measure.comp_eq_sum_of_countable]
  simp only [measureReal_def, Measure.sum_apply _ (measurableSet_singleton b), smul_apply,
    smul_eq_mul]
  rw [tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (measure_ne_top μ {a}) (measure_ne_top (η a) {b})

end FiniteMeasureHelpers

/-! ### Section 2: Independent Bernoulli Subset Measure -/

section BernoulliSubset

/-- Clamps a real number to the unit interval $[0, 1]$. -/
def clampUnit (p : ℝ) : unitInterval :=
  ⟨max 0 (min 1 p), le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩

private lemma clampUnit_coe_of_mem_Icc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (clampUnit p : ℝ) = p := by
  simp [clampUnit, min_eq_right hp₁, max_eq_right hp₀]

/-- Product Bernoulli measure on $\mathrm{Fin}\,N \to \mathrm{Bool}$ with parameter
`clampUnit p`. -/
noncomputable def bernoulliBoolPi (N : ℕ) (p : ℝ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N ↦ ProbabilityTheory.bernoulliMeasure true false (clampUnit p))

private instance instIsProbabilityMeasureBernoulliBoolPi (N : ℕ) (p : ℝ) :
    IsProbabilityMeasure (bernoulliBoolPi N p) := by
  rw [bernoulliBoolPi]; infer_instance

/-- Converts a Boolean indicator vector $b : \mathrm{Fin}\,N \to \mathrm{Bool}$ into the finite
subset $\{i \in \mathrm{Fin}\,N \mid b_i = \mathrm{true}\}$. -/
def finsetOfBool (N : ℕ) (b : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ b i = true)

private def boolOfFinset (N : ℕ) (S : Finset (Fin N)) : Fin N → Bool :=
  fun i ↦ decide (i ∈ S)

private lemma finsetOfBool_boolOfFinset (N : ℕ) (S : Finset (Fin N)) :
    finsetOfBool N (boolOfFinset N S) = S := by
  ext i; simp [finsetOfBool, boolOfFinset]

private lemma boolOfFinset_finsetOfBool (N : ℕ) (b : Fin N → Bool) :
    boolOfFinset N (finsetOfBool N b) = b := by
  ext i; simp [finsetOfBool, boolOfFinset]

/-- The independent Bernoulli subset probability measure on $\mathrm{Finset}\,(\mathrm{Fin}\,N)$
including each element $i \in \mathrm{Fin}\,N$ independently with probability $p$ (clamped to
$[0, 1]$ outside the unit interval). -/
noncomputable def bernoulliSubsetMeasure (N : ℕ) (p : ℝ) : Measure (Finset (Fin N)) :=
  (bernoulliBoolPi N p).map (finsetOfBool N)

/-- Explicit definitional formula for `Discrepancy.bernoulliSubsetMeasure`. -/
theorem bernoulliSubsetMeasure_def (N : ℕ) (p : ℝ) :
    bernoulliSubsetMeasure N p = (bernoulliBoolPi N p).map (finsetOfBool N) :=
  rfl

/-- `Discrepancy.bernoulliSubsetMeasure` is a probability measure for all $N \in \mathbb{N}$ and
$p \in \mathbb{R}$. -/
instance instIsProbabilityMeasureBernoulliSubsetMeasure (N : ℕ) (p : ℝ) :
    IsProbabilityMeasure (bernoulliSubsetMeasure N p) := by
  rw [bernoulliSubsetMeasure_def]
  have : AEMeasurable (finsetOfBool N) (bernoulliBoolPi N p) := Measurable.of_discrete.aemeasurable
  infer_instance

/-- Exact singleton mass of `Discrepancy.bernoulliSubsetMeasure` when $0 \le p \le 1$:
$\mu_{N, p}(\{S\}) = p^{|S|}(1 - p)^{N - |S|}$. -/
@[simp]
theorem bernoulliSubsetMeasure_singleton {N : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset (Fin N)) :
    bernoulliSubsetMeasure N p {S} =
      ENNReal.ofReal (p ^ S.card * (1 - p) ^ (N - S.card)) := by
  have hpre : finsetOfBool N ⁻¹' {S} = ({boolOfFinset N S} : Set (Fin N → Bool)) := by
    ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, finsetOfBool_boolOfFinset]⟩
    rw [← h, boolOfFinset_finsetOfBool]
  rw [bernoulliSubsetMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton S),
    hpre, bernoulliBoolPi, Measure.pi_singleton]
  have hcoord :
      ∀ i : Fin N,
        ProbabilityTheory.bernoulliMeasure true false (clampUnit p) {boolOfFinset N S i} =
          ENNReal.ofReal (if i ∈ S then p else 1 - p) := by
    intro i
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
    by_cases hi : i ∈ S
    · simp only [boolOfFinset, hi, decide_true, Set.mem_singleton_iff, Bool.false_eq_true,
        ↓reduceIte, ENNReal.ofReal_eq_coe_nnreal hp₀]
      congr 1; ext; exact clampUnit_coe_of_mem_Icc hp₀ hp₁
    · simp only [boolOfFinset, hi, decide_false, Set.mem_singleton_iff, Bool.true_eq_false,
        ↓reduceIte, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp₁)]
      congr 1; ext; simp [clampUnit_coe_of_mem_Icc hp₀ hp₁]
  simp_rw [hcoord]
  have hprod :
      (∏ i : Fin N, ENNReal.ofReal (if i ∈ S then p else 1 - p)) =
        ENNReal.ofReal (∏ i : Fin N, if i ∈ S then p else 1 - p) := by
    rw [← ENNReal.ofReal_prod_of_nonneg]; intro i _; split_ifs <;> linarith
  rw [hprod]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter (fun i : Fin N ↦ i ∈ S)).card = S.card := by congr 1; ext i; simp
  have h2 : (Finset.univ.filter (fun i : Fin N ↦ i ∉ S)).card = N - S.card := by
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∉ S) = Finset.univ \ S := by ext i; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  rw [h1, h2]

/-- Exact real singleton probability of `Discrepancy.bernoulliSubsetMeasure` when $0 \le p \le 1$.
-/
@[simp]
theorem bernoulliSubsetMeasure_real_singleton {N : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset (Fin N)) :
    (bernoulliSubsetMeasure N p).real {S} = p ^ S.card * (1 - p) ^ (N - S.card) := by
  rw [measureReal_def, bernoulliSubsetMeasure_singleton hp₀ hp₁ S,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _))]

/-- Under `Discrepancy.bernoulliSubsetMeasure`, each element $i \in \mathrm{Fin}\,N$ belongs to the
sampled subset with probability $p$ whenever $0 \le p \le 1$. -/
theorem bernoulliSubsetMeasure_real_mem {N : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (i : Fin N) :
    (bernoulliSubsetMeasure N p).real {S : Finset (Fin N) | i ∈ S} = p := by
  have hpre :
      finsetOfBool N ⁻¹' {S : Finset (Fin N) | i ∈ S} =
        (Function.eval i) ⁻¹' ({true} : Set Bool) := by
    ext b; simp [finsetOfBool]
  have hmp :
      MeasurePreserving (Function.eval i) (bernoulliBoolPi N p)
        (ProbabilityTheory.bernoulliMeasure true false (clampUnit p)) :=
    measurePreserving_eval (fun _ : Fin N ↦
      ProbabilityTheory.bernoulliMeasure true false (clampUnit p)) i
  rw [bernoulliSubsetMeasure_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
    hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, unitInterval.coe_toNNReal,
    ENNReal.coe_toReal]
  exact clampUnit_coe_of_mem_Icc hp₀ hp₁

end BernoulliSubset

/-! ### Section 3: Iterated Thinning and Randomized Beck Transference -/

section IteratedThinning

/-- The iterated-thinning constant $C_{\mathrm{thin}} = 2\pi + C_{\mathrm{fc}} =
2\pi + 2\pi / \log 2$. -/
noncomputable def iteratedThinningConst : ℝ :=
  2 * Real.pi + fullColoringLogConst

/-- Explicit definitional formula for `Discrepancy.iteratedThinningConst`. -/
theorem iteratedThinningConst_def :
    iteratedThinningConst = 2 * Real.pi + fullColoringLogConst :=
  rfl

/-- `Discrepancy.iteratedThinningConst` is strictly positive. -/
theorem iteratedThinningConst_pos : 0 < iteratedThinningConst :=
  add_pos (mul_pos two_pos Real.pi_pos) fullColoringLogConst_pos

private lemma one_sub_mul_le_one_sub_pow_of_le_one {x : ℝ} (hx₁ : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx₁)
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [sq_nonneg x, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    exact hquad.trans (hmul.trans_eq (pow_succ (1 - x) k).symm)

/-- Unconditional $k = 0$ base case of iterated thinning: when $N = n \cdot 2^0 = n$, the constant
full-set kernel $\kappa(S) = \delta_{\mathrm{univ}}$ satisfies both the expected overlap and
zero-discrepancy bounds without assuming `Discrepancy.OnlineFisherPartialColoring`. -/
theorem exists_iteratedThinning_kernel_zero {n D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ)
    (_hδ₁ : δ < 1) (v : Fin (n * 2 ^ 0) → EuclideanSpace ℝ (Fin D)) :
    ∃ (κ : ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ 0))) (Finset (Fin (n * 2 ^ 0)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      ((n : ℝ) * (1 - δ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (bernoulliSubsetMeasure (n * 2 ^ 0) ((1 / 2 : ℝ) ^ 0) ⊗ₘ κ)) ∧
      (∀ S : Finset (Fin (n * 2 ^ 0)), ∀ᵐ Q ∂(κ S),
        ∀ j : Fin D,
          |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
            (1 / ((n * 2 ^ 0 : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ 0), v i j| ≤
            (iteratedThinningConst / (n : ℝ)) * ((0 : ℕ) / δ + Real.log (2 * (n : ℝ)))) := by
  let κ : Kernel (Finset (Fin (n * 2 ^ 0))) (Finset (Fin (n * 2 ^ 0))) :=
    Kernel.const (Finset (Fin (n * 2 ^ 0))) (Measure.dirac Finset.univ)
  refine ⟨κ, ⟨fun _ ↦ inferInstance⟩, ?_, ?_⟩
  · have hμ_univ :
        bernoulliSubsetMeasure (n * 2 ^ 0) ((1 / 2 : ℝ) ^ 0) = Measure.dirac Finset.univ := by
      refine measure_eq_of_real_singleton fun S ↦ ?_
      rw [bernoulliSubsetMeasure_real_singleton (pow_nonneg (by norm_num) 0)
        (pow_le_one₀ (by norm_num) (by norm_num)) S]
      by_cases hS : S = Finset.univ
      · subst hS; simp [measureReal_def]
      · have hle : S.card ≤ n * 2 ^ 0 :=
          (Finset.card_le_univ S).trans_eq (Fintype.card_fin (n * 2 ^ 0))
        have hlt : S.card < n * 2 ^ 0 := Nat.lt_of_le_of_ne hle fun hc ↦
          hS (Finset.eq_univ_of_card S (hc.trans (Fintype.card_fin _).symm))
        have hsub_ne : n * 2 ^ 0 - S.card ≠ 0 := by omega
        rw [pow_zero, sub_self, zero_pow hsub_ne, mul_zero, measureReal_def,
          Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hS)), ENNReal.toReal_zero]
    have hcomp :
        bernoulliSubsetMeasure (n * 2 ^ 0) ((1 / 2 : ℝ) ^ 0) ⊗ₘ κ =
          Measure.dirac (Finset.univ, Finset.univ) := by
      rw [hμ_univ, Measure.compProd_const, Measure.dirac_prod_dirac]
    rw [hcomp, integral_dirac]
    simp only [Finset.inter_self, Finset.card_univ, Fintype.card_fin, pow_zero, mul_one]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · intro _
    change ∀ᵐ Q ∂(Measure.dirac Finset.univ), _
    rw [ae_dirac_iff MeasurableSet.of_discrete]
    intro _
    simp only [pow_zero, mul_one, sub_self, abs_zero, Nat.cast_zero, zero_div, zero_add]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_nonneg (div_nonneg iteratedThinningConst_pos.le hn_pos.le) (Real.log_nonneg h2n)

private noncomputable def fateMeasure (N k : ℕ) : Measure (Fin k → Fin N → ℤˣ) :=
  Measure.pi (fun _ : Fin k ↦ rademacherUnitsPi N)

private instance instIsProbabilityMeasureFateMeasure (N k : ℕ) :
    IsProbabilityMeasure (fateMeasure N k) := by
  rw [fateMeasure]; infer_instance

private lemma fateMeasure_singleton (N k : ℕ) (fates : Fin k → Fin N → ℤˣ) :
    fateMeasure N k {fates} = (1 / 2 : ℝ≥0∞) ^ (k * N) := by
  rw [fateMeasure, Measure.pi_singleton]; simp [← pow_mul, mul_comm]

private lemma fateMeasure_real_singleton (N k : ℕ) (fates : Fin k → Fin N → ℤˣ) :
    (fateMeasure N k).real {fates} = (1 / 2 : ℝ) ^ (k * N) := by
  simp [measureReal_def, fateMeasure_singleton]

private def fateMap (N k : ℕ) (fates : Fin k → Fin N → ℤˣ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ ∀ r : Fin k, fates r i = 1)

private def fateFiber (N k : ℕ) (S : Finset (Fin N)) : Finset (Fin k → Fin N → ℤˣ) :=
  Finset.univ.filter (fun fates : Fin k → Fin N → ℤˣ ↦ fateMap N k fates = S)

private lemma card_fateFiber (N k : ℕ) (S : Finset (Fin N)) :
    (fateFiber N k S).card = (2 ^ k - 1) ^ (N - S.card) := by
  classical
  let goodCol : Finset (Fin k → ℤˣ) := {fun _ ↦ (1 : ℤˣ)}
  let badCol : Finset (Fin k → ℤˣ) := Finset.univ.erase (fun _ ↦ (1 : ℤˣ))
  let colSet : Fin N → Finset (Fin k → ℤˣ) := fun i ↦ if i ∈ S then goodCol else badCol
  let transpose : (∀ i : Fin N, colSet i) ≃ fateFiber N k S :=
    { toFun := fun g ↦
        ⟨fun r i ↦ (g i).val r, by
          simp only [fateFiber, Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [fateMap, Finset.mem_filter, Finset.mem_univ, true_and]
          have hgi := (g i).property
          by_cases hi : i ∈ S
          · simp only [colSet, ite_eq_left hi, goodCol, Finset.mem_singleton, funext_iff] at hgi
            simp [hi, hgi]
          · simp only [colSet, ite_eq_right hi, badCol, Finset.mem_erase, Finset.mem_univ,
              and_true] at hgi
            have hex : ∃ r : Fin k, (g i).val r ≠ 1 := Function.ne_iff.mp hgi
            simp [hi, hex]⟩
      invFun := fun f ↦ fun i ↦
        ⟨fun r ↦ f.val r i, by
          have hf := (Finset.mem_filter.mp f.property).2
          by_cases hi : i ∈ S
          · have hall : ∀ r : Fin k, f.val r i = 1 :=
              (Finset.mem_filter.mp (hf.symm ▸ hi : i ∈ fateMap N k f.val)).2
            simp [colSet, hi, goodCol, hall]
          · have hnot : ¬ ∀ r : Fin k, f.val r i = 1 := fun hall ↦
              hi (hf ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
            simp [colSet, hi, badCol, funext_iff, hnot]⟩
      left_inv := fun _ ↦ by ext i r; rfl
      right_inv := fun _ ↦ by ext r i; rfl }
  rw [← Fintype.card_coe (fateFiber N k S), ← Fintype.card_congr transpose, Fintype.card_pi]
  have hcol_card : ∀ i : Fin N, Fintype.card (colSet i) = if i ∈ S then 1 else 2 ^ k - 1 := by
    intro i; rw [Fintype.card_coe]
    by_cases hi : i ∈ S
    · simp [colSet, hi, goodCol]
    · simp [colSet, hi, badCol, Finset.card_erase_of_mem]
  simp_rw [hcol_card, Finset.prod_ite, Finset.prod_const, one_pow, one_mul]
  congr 1
  have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∉ S) = Finset.univ \ S := by ext i; simp
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

private noncomputable def conditionalFatesKernel (N k : ℕ) (_hk : 1 ≤ k) :
    Kernel (Finset (Fin N)) (Fin k → Fin N → ℤˣ) where
  toFun S := ProbabilityTheory.uniformOn (fateFiber N k S : Set (Fin k → Fin N → ℤˣ))
  measurable' := Measurable.of_discrete

private lemma conditionalFatesKernel_isMarkov (N k : ℕ) (hk : 1 ≤ k) :
    IsMarkovKernel (conditionalFatesKernel N k hk) := by
  refine ⟨fun S ↦ ?_⟩
  have hne : ((fateFiber N k S : Set (Fin k → Fin N → ℤˣ))).Nonempty := by
    refine ⟨fun _ i ↦ if i ∈ S then (1 : ℤˣ) else (-1 : ℤˣ), ?_⟩
    simp only [Finset.mem_coe, fateFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    ext i
    simp only [fateMap, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, iff_false, not_forall]
      exact ⟨⟨0, hk⟩, by decide⟩
  exact isProbabilityMeasure_uniformOn (fateFiber N k S).finite_toSet hne

private lemma conditionalFatesKernel_real_singleton (N k : ℕ) (hk : 1 ≤ k)
    (S : Finset (Fin N)) (fates : Fin k → Fin N → ℤˣ) :
    (conditionalFatesKernel N k hk S).real {fates} =
      if fates ∈ fateFiber N k S then 1 / (((2 ^ k - 1) ^ (N - S.card) : ℕ) : ℝ) else 0 := by
  rw [conditionalFatesKernel, Kernel.coe_mk, measureReal_def, TauCeti.Probability.uniformOn_toReal]
  have hdenom :
      (Nat.card {x : Fin k → Fin N → ℤˣ // x ∈ (fateFiber N k S : Set (Fin k → Fin N → ℤˣ))} : ℝ) =
        (((2 ^ k - 1) ^ (N - S.card) : ℕ) : ℝ) := by
    have hcard_set :
        Fintype.card {x : Fin k → Fin N → ℤˣ // x ∈ (fateFiber N k S : Set (Fin k → Fin N → ℤˣ))} =
          (fateFiber N k S).card :=
      Fintype.card_coe (fateFiber N k S)
    rw [Nat.card_eq_fintype_card, hcard_set, card_fateFiber]
  rw [hdenom]
  by_cases hf : fates ∈ fateFiber N k S
  · have hnum :
        (Nat.card {x : Fin k → Fin N → ℤˣ //
          x ∈ (fateFiber N k S : Set (Fin k → Fin N → ℤˣ)) ∩ {fates}} : ℝ) = 1 := by
      have hinter :
          (fateFiber N k S : Set (Fin k → Fin N → ℤˣ)) ∩ {fates} = ({fates} : Set _) :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hf)
      rw [hinter, Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one]
    rw [hnum, ite_eq_left hf]
  · have hnum :
        (Nat.card {x : Fin k → Fin N → ℤˣ //
          x ∈ (fateFiber N k S : Set (Fin k → Fin N → ℤˣ)) ∩ {fates}} : ℝ) = 0 := by
      have hinter :
          (fateFiber N k S : Set (Fin k → Fin N → ℤˣ)) ∩ {fates} = ∅ :=
        Set.inter_singleton_eq_empty.mpr hf
      rw [hinter, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Nat.cast_zero]
    rw [hnum, zero_div, ite_eq_right hf]

private lemma bernoulli_mul_conditionalFates_singleton (N k : ℕ) (hk : 1 ≤ k)
    (S : Finset (Fin N)) (fates : Fin k → Fin N → ℤˣ) :
    (bernoulliSubsetMeasure N ((1 / 2 : ℝ) ^ k)).real {S} *
        (conditionalFatesKernel N k hk S).real {fates} =
      if fateMap N k fates = S then (fateMeasure N k).real {fates} else 0 := by
  have hp₀ : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hp₁ : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [bernoulliSubsetMeasure_real_singleton hp₀ hp₁ S,
    conditionalFatesKernel_real_singleton N k hk S fates]
  by_cases hf : fates ∈ fateFiber N k S
  · have hmapS : fateMap N k fates = S := (Finset.mem_filter.mp hf).2
    rw [ite_eq_left hf, ite_eq_left hmapS, fateMeasure_real_singleton]
    have hsub_cast : (((2 ^ k - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hcard_le : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    have hpow2 : (2 : ℝ) ^ (k * N) = (2 : ℝ) ^ (k * S.card) * (2 : ℝ) ^ (k * (N - S.card)) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_of_le hcard_le]
    rw [Nat.cast_pow, hsub_cast, one_div_pow, one_div_pow, ← pow_mul,
      one_sub_div (pow_ne_zero k two_ne_zero), div_pow, one_div_pow, ← pow_mul, hpow2]
    field_simp [pow_ne_zero (k * S.card) two_ne_zero, pow_ne_zero (k * (N - S.card)) two_ne_zero,
      pow_ne_zero k two_ne_zero]
    exact div_self
      (pow_ne_zero (N - S.card) (sub_ne_zero.mpr (one_lt_pow₀ one_lt_two (by omega)).ne'))
  · have hmapS : fateMap N k fates ≠ S := fun h ↦
      hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [ite_eq_right hf, ite_eq_right hmapS, mul_zero]

private noncomputable def thinningStepKernel (hfisher : OnlineFisherPartialColoring)
    {N D : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    Kernel (Finset (Fin N) × (Fin N → ℤˣ)) (Finset (Fin N)) where
  toFun p :=
    let I := p.1
    let ε := p.2
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let hw : ∀ idx : Fin I.card, ‖v (e idx).val‖ ≤ 1 := fun idx ↦ hv (e idx).val
    let κI := (exists_fullColoring_kernel hfisher hw hT).choose
    (κI (fun idx : Fin I.card ↦ ε (e idx).val)).map fun η' : Fin I.card → ℤˣ ↦
      I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1)
  measurable' := Measurable.of_discrete

private lemma thinningStepKernel_isMarkov (hfisher : OnlineFisherPartialColoring)
    {N D : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    IsMarkovKernel (thinningStepKernel hfisher hv hT) := by
  refine ⟨fun p ↦ ?_⟩
  let e : Fin p.1.card ≃o p.1 := p.1.orderIsoOfFin rfl
  let hw : ∀ idx : Fin p.1.card, ‖v (e idx).val‖ ≤ 1 := fun idx ↦ hv (e idx).val
  have : IsMarkovKernel (exists_fullColoring_kernel hfisher hw hT).choose :=
    (exists_fullColoring_kernel hfisher hw hT).choose_spec.1
  have : AEMeasurable
      (fun η' : Fin p.1.card → ℤˣ ↦
        p.1.filter (fun i : Fin N ↦ ∃ hi : i ∈ p.1, η' (e.symm ⟨i, hi⟩) = 1))
      ((exists_fullColoring_kernel hfisher hw hT).choose
        (fun idx : Fin p.1.card ↦ p.2 (e idx).val)) :=
    Measurable.of_discrete.aemeasurable
  change IsProbabilityMeasure
    (((exists_fullColoring_kernel hfisher hw hT).choose
      (fun idx : Fin p.1.card ↦ p.2 (e idx).val)).map _)
  infer_instance

private lemma thinningStepKernel_ae_bound (hfisher : OnlineFisherPartialColoring)
    {N D : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) (I : Finset (Fin N)) (ε : Fin N → ℤˣ) :
    ∀ᵐ I' ∂(thinningStepKernel hfisher hv hT (I, ε)),
      I' ⊆ I ∧
      ∀ j : Fin D,
        |(∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j)| ≤
          T + fullColoringLogConst * Real.log (2 * (N : ℝ)) := by
  classical
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let hw : ∀ idx : Fin I.card, ‖v (e idx).val‖ ≤ 1 := fun idx ↦ hv (e idx).val
  have hspec := (exists_fullColoring_kernel hfisher hw hT).choose_spec
  have : IsMarkovKernel (exists_fullColoring_kernel hfisher hw hT).choose := hspec.1
  change ∀ᵐ I' ∂(((exists_fullColoring_kernel hfisher hw hT).choose
      (fun idx : Fin I.card ↦ ε (e idx).val)).map _), _
  rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
  filter_upwards [hspec.2.1 (fun idx : Fin I.card ↦ ε (e idx).val)] with η' hη'
  let I' : Finset (Fin N) :=
    I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1)
  refine ⟨Finset.filter_subset _ I, fun j ↦ ?_⟩
  have hsum_diff :
      (∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j) =
        -(∑ idx : Fin I.card, ((η' idx : ℤ) : ℝ) * v (e idx).val j) := by
    have hI'_sum :
        ∑ i ∈ I', v i j =
          ∑ i ∈ I, if ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1 then v i j else 0 := by
      simp [I', Finset.sum_filter]
    have hI_idx :
        ∑ i ∈ I, ((if ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1 then -(1 : ℝ) else 1) * v i j) =
          -(∑ idx : Fin I.card, ((η' idx : ℤ) : ℝ) * v (e idx).val j) := by
      have hreidx :
          (∑ idx : Fin I.card, ((η' idx : ℤ) : ℝ) * v (e idx).val j) =
            ∑ i ∈ I,
              (if hi : i ∈ I then ((η' (e.symm ⟨i, hi⟩) : ℤ) : ℝ) else 0) * v i j := by
        rw [← Finset.sum_coe_sort I (fun i ↦
          (if hi : i ∈ I then ((η' (e.symm ⟨i, hi⟩) : ℤ) : ℝ) else 0) * v i j)]
        exact Fintype.sum_equiv e _ _ fun idx ↦ by simp
      rw [hreidx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [dite_eq_left hi]
      rcases Int.units_eq_one_or (η' (e.symm ⟨i, hi⟩)) with h1 | hm1
      · simp [hi, h1]
      · simp [hi, hm1]
    rw [hI'_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm :
        ∀ i ∈ I,
          v i j - 2 * (if ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1 then v i j else 0) =
            (if ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1 then -(1 : ℝ) else 1) * v i j := by
      intro i _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, hI_idx]
  rw [hsum_diff, abs_neg]
  refine (hη' j).trans ?_
  have hcard_le : I.card ≤ N := (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
  rcases Nat.eq_zero_or_pos I.card with hI0 | hI_pos
  · simp only [hI0, Nat.cast_zero, mul_zero, Real.log_zero, add_zero, le_add_iff_nonneg_right]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact mul_nonneg fullColoringLogConst_pos.le (Real.log_nonneg h2N)
  · have h2I_pos : (0 : ℝ) < 2 * (I.card : ℝ) := by
      have : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_pos
      linarith
    have h2I_le : 2 * (I.card : ℝ) ≤ 2 * (N : ℝ) := by
      have : (I.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hlog : Real.log (2 * (I.card : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log h2I_pos h2I_le
    nlinarith [fullColoringLogConst_pos]

private lemma thinningStepKernel_survival_prob (hfisher : OnlineFisherPartialColoring)
    {N D : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) (I : Finset (Fin N)) {i₀ : Fin N} (hi₀ : i₀ ∈ I) :
    1 / 2 - Real.pi / T ≤
      (rademacherUnitsPi N ⊗ₘ
        { toFun := fun ε ↦ thinningStepKernel hfisher hv hT (I, ε)
          measurable' := Measurable.of_discrete }).real
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∈ p.2} := by
  classical
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let hw : ∀ idx : Fin I.card, ‖v (e idx).val‖ ≤ 1 := fun idx ↦ hv (e idx).val
  let κI := (exists_fullColoring_kernel hfisher hw hT).choose
  have hspec := (exists_fullColoring_kernel hfisher hw hT).choose_spec
  have : IsMarkovKernel κI := hspec.1
  let stepK : Kernel (Fin N → ℤˣ) (Finset (Fin N)) :=
    { toFun := fun ε ↦ thinningStepKernel hfisher hv hT (I, ε)
      measurable' := Measurable.of_discrete }
  have : IsMarkovKernel stepK :=
    ⟨fun ε ↦ (thinningStepKernel_isMarkov hfisher hv hT).isProbabilityMeasure (I, ε)⟩
  let idx₀ : Fin I.card := e.symm ⟨i₀, hi₀⟩
  let restrictUnits : (Fin N → ℤˣ) → (Fin I.card → ℤˣ) := fun ε idx ↦ ε (e idx).val
  have hbad_le :
      (rademacherUnitsPi N ⊗ₘ stepK).real
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2} ≤ Real.pi / T := by
    let phi : (Fin N → ℤˣ) × (Fin I.card → ℤˣ) → (Fin N → ℤˣ) × Finset (Fin N) := fun q ↦
      (q.1, I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, q.2 (e.symm ⟨i, hi⟩) = 1))
    let κN : Kernel (Fin N → ℤˣ) (Fin I.card → ℤˣ) := κI.comap restrictUnits Measurable.of_discrete
    have : IsMarkovKernel κN := ⟨fun ε ↦ hspec.1.isProbabilityMeasure (restrictUnits ε)⟩
    have hmap_step : (rademacherUnitsPi N ⊗ₘ κN).map phi = rademacherUnitsPi N ⊗ₘ stepK := by
      refine measure_eq_of_real_singleton fun ⟨ε, I'⟩ ↦ ?_
      rw [compProd_real_singleton_apply, measureReal_def,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton (ε, I')),
        ← measureReal_def, measureReal_eq_sum_filter]
      have hfilt_eq :
          Finset.univ.filter (fun q : (Fin N → ℤˣ) × (Fin I.card → ℤˣ) ↦
            q ∈ phi ⁻¹' {(ε, I')}) =
            (Finset.univ.filter (fun η' : Fin I.card → ℤˣ ↦
              I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1) = I')).image
              (fun η' ↦ (ε, η')) := by
        ext ⟨ε₁, η'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
          Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_image, phi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨η', h2, h1.symm, rfl⟩,
          fun ⟨η'', h2, h1, h3⟩ ↦ ⟨h1.symm, h3 ▸ h2⟩⟩
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.injEq _ _ _ _ |>.mp hab).2)]
      simp_rw [compProd_real_singleton_apply, ← Finset.mul_sum]
      congr 1
      have hstep_apply :
          (stepK ε).real {I'} =
            (κI (restrictUnits ε)).real
              {η' : Fin I.card → ℤˣ |
                I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1) = I'} := by
        change ((κI (restrictUnits ε)).map
          (fun η' : Fin I.card → ℤˣ ↦
            I.filter (fun i : Fin N ↦ ∃ hi : i ∈ I, η' (e.symm ⟨i, hi⟩) = 1))).real {I'} = _
        rw [measureReal_def,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton I'), ← measureReal_def]
        rfl
      rw [hstep_apply, measureReal_eq_sum_filter]
      refine Finset.sum_congr rfl fun η' _ ↦ ?_
      dsimp only [κN]; rw [Kernel.comap_apply]
    let psi : (Fin N → ℤˣ) × (Fin I.card → ℤˣ) → (Fin I.card → ℤˣ) × (Fin I.card → ℤˣ) :=
      fun q ↦ (restrictUnits q.1, q.2)
    have hmap_res :
        (rademacherUnitsPi N ⊗ₘ κN).map psi = rademacherUnitsPi I.card ⊗ₘ κI := by
      refine measure_eq_of_real_singleton fun ⟨η, η'⟩ ↦ ?_
      rw [compProd_real_singleton_apply, measureReal_def,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton (η, η')),
        ← measureReal_def, measureReal_eq_sum_filter]
      have hfilt_eq :
          Finset.univ.filter (fun q : (Fin N → ℤˣ) × (Fin I.card → ℤˣ) ↦
            q ∈ psi ⁻¹' {(η, η')}) =
            (Finset.univ.filter (fun ε : Fin N → ℤˣ ↦ restrictUnits ε = η)).image
              (fun ε ↦ (ε, η')) := by
        ext ⟨ε, η₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
          Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_image, psi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ε, h1, rfl, h2.symm⟩,
          fun ⟨ε', h1, h2, h3⟩ ↦ ⟨h2 ▸ h1, h3.symm⟩⟩
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.injEq _ _ _ _ |>.mp hab).1)]
      have hterm :
          ∀ ε ∈ Finset.univ.filter (fun ε : Fin N → ℤˣ ↦ restrictUnits ε = η),
            (rademacherUnitsPi N ⊗ₘ κN).real {(ε, η')} =
              (rademacherUnitsPi N).real {ε} * (κI η).real {η'} := by
        intro ε hε
        have hres : restrictUnits ε = η := (Finset.mem_filter.mp hε).2
        rw [compProd_real_singleton_apply]
        simp [κN, Kernel.comap_apply, hres]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      let ComplType := {i : Fin N // i ∉ I}
      let equivCompl : (ComplType → ℤˣ) ≃
          Finset.univ.filter (fun ε : Fin N → ℤˣ ↦ restrictUnits ε = η) :=
        { toFun := fun g ↦
            ⟨fun i ↦ if hi : i ∈ I then η (e.symm ⟨i, hi⟩) else g ⟨i, hi⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              ext idx; simp [restrictUnits, (e idx).property]⟩
          invFun := fun f x ↦ f.val x.val
          left_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
          right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
            have hf := (Finset.mem_filter.mp f.property).2
            dsimp
            split_ifs with hi
            · simpa [restrictUnits] using (congr_fun hf (e.symm ⟨i, hi⟩)).symm
            · rfl }
      have hcard_compl : Fintype.card ComplType = N - I.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      have hcard_fib :
          (Finset.univ.filter (fun ε : Fin N → ℤˣ ↦ restrictUnits ε = η)).card =
            2 ^ (N - I.card) := by
        rw [← Fintype.card_coe _, ← Fintype.card_congr equivCompl, Fintype.card_pi]
        simp [hcard_compl]
      simp_rw [rademacherUnitsPi_real_singleton]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_fib, Nat.cast_pow, Nat.cast_ofNat]
      have hN_split : I.card + (N - I.card) = N :=
        Nat.add_sub_of_le ((Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
      have hpowN : (2 : ℝ) ^ N = (2 : ℝ) ^ I.card * (2 : ℝ) ^ (N - I.card) := by
        rw [← pow_add, hN_split]
      rw [one_div_pow, one_div_pow, hpowN]
      field_simp [pow_ne_zero I.card two_ne_zero, pow_ne_zero (N - I.card) two_ne_zero]
    have hsub :
        phi ⁻¹' {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2} ⊆
          psi ⁻¹' {r : (Fin I.card → ℤˣ) × (Fin I.card → ℤˣ) | r.2 idx₀ ≠ r.1 idx₀} := by
      rintro ⟨ε, η'⟩ ⟨hε₀, hi₀_not⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, psi, restrictUnits, idx₀]
      have hres_eq : ε (e (e.symm ⟨i₀, hi₀⟩)).val = 1 := by simpa using hε₀
      rw [hres_eq]
      intro hη'_eq
      apply hi₀_not
      simp only [phi, Finset.mem_filter]
      exact ⟨hi₀, ⟨hi₀, hη'_eq⟩⟩
    calc
      (rademacherUnitsPi N ⊗ₘ stepK).real
          {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2}
        = ((rademacherUnitsPi N ⊗ₘ κN).map phi).real
            {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2} := by rw [hmap_step]
      _ = (rademacherUnitsPi N ⊗ₘ κN).real
            (phi ⁻¹' {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2}) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      _ ≤ (rademacherUnitsPi N ⊗ₘ κN).real
            (psi ⁻¹' {r : (Fin I.card → ℤˣ) × (Fin I.card → ℤˣ) | r.2 idx₀ ≠ r.1 idx₀}) :=
          measureReal_mono hsub
      _ = ((rademacherUnitsPi N ⊗ₘ κN).map psi).real
            {r : (Fin I.card → ℤˣ) × (Fin I.card → ℤˣ) | r.2 idx₀ ≠ r.1 idx₀} := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      _ = (rademacherUnitsPi I.card ⊗ₘ κI).real
            {r : (Fin I.card → ℤˣ) × (Fin I.card → ℤˣ) | r.2 idx₀ ≠ r.1 idx₀} := by rw [hmap_res]
      _ ≤ Real.pi / T := hspec.2.2 idx₀
  have hfst :
      (rademacherUnitsPi N ⊗ₘ stepK).real
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1} = 1 / 2 := by
    have hpre :
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1} =
          Prod.fst ⁻¹' {ε : Fin N → ℤˣ | ε i₀ = 1} := rfl
    rw [hpre, measureReal_def, ← Measure.fst_apply MeasurableSet.of_discrete,
      Measure.fst_compProd, ← measureReal_def, rademacherUnitsPi_real_eval_eq]
  have hunion :
      {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1} =
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∈ p.2} ∪
          {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  have hdisj :
      Disjoint {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∈ p.2}
        {p : (Fin N → ℤˣ) × Finset (Fin N) | p.1 i₀ = 1 ∧ i₀ ∉ p.2} := by
    rw [Set.disjoint_left]; intro p hp1 hp2; exact hp2.2 hp1.2
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete] at hfst
  linarith

private noncomputable def iteratedRoundingKernel (hfisher : OnlineFisherPartialColoring)
    {N D k : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (r : ℕ) → r ≤ k → Kernel (Fin k → Fin N → ℤˣ) (Finset (Fin N))
  | 0, _ => Kernel.const (Fin k → Fin N → ℤˣ) (Measure.dirac Finset.univ)
  | r + 1, hr =>
    let κprev := iteratedRoundingKernel hfisher hv hT r (Nat.le_of_succ_le hr)
    { toFun := fun fates ↦
        (κprev fates).bind fun I ↦ thinningStepKernel hfisher hv hT (I, fates ⟨r, hr⟩)
      measurable' := Measurable.of_discrete }

private lemma iteratedRoundingKernel_isMarkov (hfisher : OnlineFisherPartialColoring)
    {N D k : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∀ (r : ℕ) (hr : r ≤ k), IsMarkovKernel (iteratedRoundingKernel hfisher hv hT r hr)
  | 0, _ => by rw [iteratedRoundingKernel]; infer_instance
  | r + 1, hr => by
    have : IsMarkovKernel (iteratedRoundingKernel hfisher hv hT r (Nat.le_of_succ_le hr)) :=
      iteratedRoundingKernel_isMarkov hfisher hv hT r (Nat.le_of_succ_le hr)
    have : IsMarkovKernel (thinningStepKernel hfisher hv hT) :=
      thinningStepKernel_isMarkov hfisher hv hT
    refine ⟨fun fates ↦ ?_⟩
    change IsProbabilityMeasure
      ((thinningStepKernel hfisher hv hT).comap
        (fun I ↦ (I, fates ⟨r, hr⟩)) Measurable.of_discrete ∘ₘ
          iteratedRoundingKernel hfisher hv hT r (Nat.le_of_succ_le hr) fates)
    infer_instance

private lemma iteratedRoundingKernel_ae_bound (hfisher : OnlineFisherPartialColoring)
    {N D k : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∀ (r : ℕ) (hr : r ≤ k) (fates : Fin k → Fin N → ℤˣ),
      ∀ᵐ I ∂(iteratedRoundingKernel hfisher hv hT r hr fates),
        ∀ j : Fin D,
          |(∑ i : Fin N, v i j) - (2 : ℝ) ^ r * (∑ i ∈ I, v i j)| ≤
            ((2 : ℝ) ^ r - 1) * (T + fullColoringLogConst * Real.log (2 * (N : ℝ)))
  | 0, _, _ => by
    rw [iteratedRoundingKernel, Kernel.const_apply, ae_dirac_iff MeasurableSet.of_discrete]
    intro _; simp
  | r + 1, hr, fates => by
    have hr' : r ≤ k := Nat.le_of_succ_le hr
    have ih := iteratedRoundingKernel_ae_bound hfisher hv hT r hr' fates
    have : IsMarkovKernel (iteratedRoundingKernel hfisher hv hT r hr') :=
      iteratedRoundingKernel_isMarkov hfisher hv hT r hr'
    have : IsMarkovKernel (thinningStepKernel hfisher hv hT) :=
      thinningStepKernel_isMarkov hfisher hv hT
    change ∀ᵐ I' ∂(((thinningStepKernel hfisher hv hT).comap
      (fun I ↦ (I, fates ⟨r, hr⟩)) Measurable.of_discrete) ∘ₘ
        iteratedRoundingKernel hfisher hv hT r hr' fates), _
    rw [Measure.ae_comp_iff MeasurableSet.of_discrete]
    filter_upwards [ih] with I hI
    filter_upwards [thinningStepKernel_ae_bound hfisher hv hT I (fates ⟨r, hr⟩)] with
      I' ⟨_, hstep⟩ j
    let B : ℝ := T + fullColoringLogConst * Real.log (2 * (N : ℝ))
    have hsplit :
        (∑ i : Fin N, v i j) - (2 : ℝ) ^ (r + 1) * (∑ i ∈ I', v i j) =
          ((∑ i : Fin N, v i j) - (2 : ℝ) ^ r * (∑ i ∈ I, v i j)) +
            (2 : ℝ) ^ r * ((∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j)) := by
      rw [pow_succ]; ring
    rw [hsplit]
    calc
      |((∑ i : Fin N, v i j) - (2 : ℝ) ^ r * (∑ i ∈ I, v i j)) +
          (2 : ℝ) ^ r * ((∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j))|
        ≤ |(∑ i : Fin N, v i j) - (2 : ℝ) ^ r * (∑ i ∈ I, v i j)| +
            |(2 : ℝ) ^ r * ((∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j))| := abs_add_le _ _
      _ = |(∑ i : Fin N, v i j) - (2 : ℝ) ^ r * (∑ i ∈ I, v i j)| +
            (2 : ℝ) ^ r * |(∑ i ∈ I, v i j) - 2 * (∑ i ∈ I', v i j)| := by
          rw [abs_mul, abs_of_pos (pow_pos (two_pos : (0 : ℝ) < 2) r)]
      _ ≤ ((2 : ℝ) ^ r - 1) * B + (2 : ℝ) ^ r * B :=
          add_le_add (hI j) (mul_le_mul_of_nonneg_left (hstep j) (pow_nonneg two_pos.le r))
      _ = ((2 : ℝ) ^ (r + 1) - 1) * B := by rw [pow_succ]; ring

private lemma iteratedRoundingKernel_depends_on_past (hfisher : OnlineFisherPartialColoring)
    {N D k : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∀ (r : ℕ) (hr : r ≤ k) (fates₁ fates₂ : Fin k → Fin N → ℤˣ),
      (∀ (s : ℕ) (hs : s < r), fates₁ ⟨s, hs.trans_le hr⟩ = fates₂ ⟨s, hs.trans_le hr⟩) →
      iteratedRoundingKernel hfisher hv hT r hr fates₁ =
        iteratedRoundingKernel hfisher hv hT r hr fates₂
  | 0, _, _, _, _ => rfl
  | r + 1, hr, fates₁, fates₂, hpast => by
    have hr' : r ≤ k := Nat.le_of_succ_le hr
    have ih := iteratedRoundingKernel_depends_on_past hfisher hv hT r hr' fates₁ fates₂
      fun s hs ↦ hpast s (Nat.lt_succ_of_lt hs)
    have hcur : fates₁ ⟨r, hr⟩ = fates₂ ⟨r, hr⟩ := hpast r (Nat.lt_succ_self r)
    change ((thinningStepKernel hfisher hv hT).comap
      (fun I ↦ (I, fates₁ ⟨r, hr⟩)) Measurable.of_discrete ∘ₘ
        iteratedRoundingKernel hfisher hv hT r hr' fates₁) =
      ((thinningStepKernel hfisher hv hT).comap
        (fun I ↦ (I, fates₂ ⟨r, hr⟩)) Measurable.of_discrete ∘ₘ
          iteratedRoundingKernel hfisher hv hT r hr' fates₂)
    rw [ih, hcur]

private def fateSplitEquiv (N k r : ℕ) (hr : r + 1 ≤ k) :
    (Fin k → Fin N → ℤˣ) ≃
      ({s : Fin k // s.val < r} → Fin N → ℤˣ) × (Fin N → ℤˣ) ×
        ({s : Fin k // r < s.val} → Fin N → ℤˣ) where
  toFun fates := (fun s ↦ fates s.val, fates ⟨r, hr⟩, fun s ↦ fates s.val)
  invFun p s :=
    if hs1 : s.val < r then p.1 ⟨s, hs1⟩
    else if hs2 : s.val = r then p.2.1
    else p.2.2 ⟨s, by omega⟩
  left_inv fates := funext fun s ↦ funext fun i ↦ by
    dsimp
    split_ifs with hs1 hs2
    · rfl
    · have hs_eq : s = ⟨r, hr⟩ := Fin.ext hs2; subst hs_eq; rfl
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun ⟨s, hs⟩ ↦ by simp [hs])
      (Prod.ext (by simp) (funext fun ⟨s, hs⟩ ↦ ?_))
    dsimp; rw [dite_eq_right (by omega), dite_eq_right (show ¬ s.val = r by omega)]

private lemma fateMeasure_split_singleton (N k r : ℕ) (hr : r + 1 ≤ k)
    (fates : Fin k → Fin N → ℤˣ) :
    (fateMeasure N k).real {fates} =
      ((1 / 2 : ℝ) ^ (r * N)) * (rademacherUnitsPi N).real {fates ⟨r, hr⟩} *
        ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) := by
  rw [fateMeasure_real_singleton, rademacherUnitsPi_real_singleton]
  have hpow2 :
      (2 : ℝ) ^ (k * N) = (2 : ℝ) ^ (r * N) * (2 : ℝ) ^ N * (2 : ℝ) ^ ((k - (r + 1)) * N) := by
    rw [← pow_add, ← pow_add]; congr 1
    have hsum_idx : r + 1 + (k - (r + 1)) = k := Nat.add_sub_of_le hr
    calc k * N = (r + 1 + (k - (r + 1))) * N := by rw [hsum_idx]
      _ = r * N + N + (k - (r + 1)) * N := by ring
  rw [one_div_pow, one_div_pow, one_div_pow, one_div_pow, hpow2]
  field_simp [pow_ne_zero (r * N) two_ne_zero, pow_ne_zero N two_ne_zero,
    pow_ne_zero ((k - (r + 1)) * N) two_ne_zero]

private lemma card_restIdx (k r : ℕ) (hr : r + 1 ≤ k) :
    Fintype.card {s : Fin k // r < s.val} = k - (r + 1) := by
  have hbij : {s : Fin k // r < s.val} ≃ Fin (k - (r + 1)) :=
    { toFun := fun s ↦ ⟨s.val.val - (r + 1), by have := s.val.isLt; have := s.property; omega⟩
      invFun := fun t ↦ ⟨⟨t.val + (r + 1), by have := t.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun ⟨⟨s, hsk⟩, hsr⟩ ↦ by
        have hle : r + 1 ≤ s := hsr
        exact Subtype.ext (Fin.ext (Nat.sub_add_cancel hle))
      right_inv := fun ⟨t, ht⟩ ↦ Fin.ext (Nat.add_sub_cancel t (r + 1)) }
  rw [Fintype.card_congr hbij, Fintype.card_fin]

private lemma iteratedRoundingKernel_survival_prob (hfisher : OnlineFisherPartialColoring)
    {N D k : ℕ} {v : Fin N → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin N, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) (hT_pi : Real.pi / T ≤ 1 / 2) (i₀ : Fin N) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (1 / 2 - Real.pi / T) ^ r ≤
        (fateMeasure N k ⊗ₘ iteratedRoundingKernel hfisher hv hT r hr).real
          {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
            i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1}
  | 0, _ => by
    classical
    have : IsMarkovKernel (iteratedRoundingKernel hfisher hv hT 0 (Nat.zero_le k)) :=
      iteratedRoundingKernel_isMarkov hfisher hv hT 0 (Nat.zero_le k)
    have huniv :
        {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
          i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < 0), p.1 ⟨s, hs.trans_le (Nat.zero_le k)⟩ i₀ = 1} =
          {p | i₀ ∈ p.2} := by ext p; simp
    rw [pow_zero, huniv, compProd_real_eq_sum]
    have hsum1 :
        ∑ p ∈ Finset.univ.filter
            (fun p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) ↦ p ∈ {p | i₀ ∈ p.2}),
          (fateMeasure N k).real {p.1} *
            (iteratedRoundingKernel hfisher hv hT 0 (Nat.zero_le k) p.1).real {p.2} =
          ∑ fates : Fin k → Fin N → ℤˣ, (fateMeasure N k).real {fates} := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun fates _ ↦ ?_
      rw [Finset.sum_eq_single Finset.univ]
      · simp [iteratedRoundingKernel, measureReal_def]
      · intro I _ hI
        simp [iteratedRoundingKernel, measureReal_def, Measure.dirac_apply', hI]
      · intro hmem; exact absurd (Finset.mem_univ Finset.univ) hmem
    have htot : ∑ fates : Fin k → Fin N → ℤˣ, (fateMeasure N k).real {fates} = 1 := by
      have h := measureReal_eq_sum_filter (fateMeasure N k) Set.univ
      simp only [Set.mem_univ, Finset.filter_true, measureReal_def, measure_univ,
        ENNReal.toReal_one] at h
      exact h.symm
    rw [hsum1, htot]
  | r + 1, hr => by
    classical
    have hr' : r ≤ k := Nat.le_of_succ_le hr
    have ih := iteratedRoundingKernel_survival_prob hfisher hv hT hT_pi i₀ r hr'
    let κprev := iteratedRoundingKernel hfisher hv hT r hr'
    let κnext := iteratedRoundingKernel hfisher hv hT (r + 1) hr
    have : IsMarkovKernel κprev := iteratedRoundingKernel_isMarkov hfisher hv hT r hr'
    have : IsMarkovKernel κnext := iteratedRoundingKernel_isMarkov hfisher hv hT (r + 1) hr
    let PastType := {s : Fin k // s.val < r} → Fin N → ℤˣ
    let RestType := {s : Fin k // r < s.val} → Fin N → ℤˣ
    let stepK : Finset (Fin N) → Kernel (Fin N → ℤˣ) (Finset (Fin N)) := fun I ↦
      { toFun := fun ε ↦ thinningStepKernel hfisher hv hT (I, ε)
        measurable' := Measurable.of_discrete }
    have : ∀ I, IsMarkovKernel (stepK I) := fun I ↦
      ⟨fun ε ↦ (thinningStepKernel_isMarkov hfisher hv hT).isProbabilityMeasure (I, ε)⟩
    have hκprev_factor :
        ∀ (past : PastType),
          ∃ μI : Measure (Finset (Fin N)),
            IsProbabilityMeasure μI ∧
            ∀ fates : Fin k → Fin N → ℤˣ, (fun s ↦ fates s.val) = past → κprev fates = μI := by
      intro past
      let defFates : Fin k → Fin N → ℤˣ :=
        fun s ↦ if hs : s.val < r then past ⟨s, hs⟩ else fun _ ↦ 1
      refine ⟨κprev defFates, inferInstance, fun fates hfates ↦ ?_⟩
      refine iteratedRoundingKernel_depends_on_past hfisher hv hT r hr' fates defFates
        fun s hs ↦ ?_
      simpa [defFates, hs] using congr_fun hfates ⟨⟨s, hs.trans_le hr'⟩, hs⟩
    choose μI hμI_prob hμI_eq using hκprev_factor
    have hκnext_apply :
        ∀ (fates : Fin k → Fin N → ℤˣ) (I' : Finset (Fin N)),
          (κnext fates).real {I'} =
            ∑ I : Finset (Fin N), (κprev fates).real {I} * (stepK I (fates ⟨r, hr⟩)).real {I'} := by
      intro fates I'
      let stepMap : Kernel (Finset (Fin N)) (Finset (Fin N)) :=
        (thinningStepKernel hfisher hv hT).comap
          (fun I ↦ (I, fates ⟨r, hr⟩)) Measurable.of_discrete
      have : IsMarkovKernel stepMap :=
        ⟨fun I ↦
          (thinningStepKernel_isMarkov hfisher hv hT).isProbabilityMeasure (I, fates ⟨r, hr⟩)⟩
      change (stepMap ∘ₘ κprev fates).real {I'} = _
      rw [comp_real_singleton_apply]; rfl
    have hrest_cancel :
        (Fintype.card RestType : ℝ) * ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) = 1 := by
      have hcard : Fintype.card RestType = 2 ^ ((k - (r + 1)) * N) := by
        rw [Fintype.card_pi]; simp [card_restIdx k r hr, ← pow_mul, mul_comm]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, one_div_pow,
        mul_one_div_cancel (pow_ne_zero _ two_ne_zero)]
    let goodPast : PastType → Prop := fun past ↦
      ∀ (s : ℕ) (hs : s < r), past ⟨⟨s, hs.trans_le hr'⟩, hs⟩ i₀ = 1
    have hlhs_decomp :
        (fateMeasure N k ⊗ₘ κnext).real
          {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
            i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r + 1), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1} =
        ∑ past : PastType, if goodPast past then
          ((1 / 2 : ℝ) ^ (r * N)) *
            ∑ I : Finset (Fin N), (μI past).real {I} *
              (rademacherUnitsPi N ⊗ₘ stepK I).real
                {q : (Fin N → ℤˣ) × Finset (Fin N) | q.1 i₀ = 1 ∧ i₀ ∈ q.2}
        else 0 := by
      rw [compProd_real_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (fateSplitEquiv N k r hr).symm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun past _ ↦ ?_
      have hinner_rest :
          ∀ (ε : Fin N → ℤˣ) (rest : RestType),
            (∑ I' : Finset (Fin N),
              if (((fateSplitEquiv N k r hr).symm (past, ε, rest), I') ∈
                {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                  i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r + 1), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1}) then
                (fateMeasure N k).real {(fateSplitEquiv N k r hr).symm (past, ε, rest)} *
                  (κnext ((fateSplitEquiv N k r hr).symm (past, ε, rest))).real {I'}
              else 0) =
            ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) *
              (if goodPast past ∧ ε i₀ = 1 then
                ((1 / 2 : ℝ) ^ (r * N)) *
                  ∑ I : Finset (Fin N), (μI past).real {I} *
                    ((rademacherUnitsPi N).real {ε} *
                      ∑ I' ∈ Finset.univ.filter (fun I' : Finset (Fin N) ↦ i₀ ∈ I'),
                        (stepK I ε).real {I'})
              else 0) := by
        intro ε rest
        let f := (fateSplitEquiv N k r hr).symm (past, ε, rest)
        have hf_past : (fun s : {s : Fin k // s.val < r} ↦ f s.val) = past :=
          funext fun ⟨s, hs⟩ ↦ by simp [f, fateSplitEquiv, hs]
        have hf_cur : f ⟨r, hr⟩ = ε := by simp [f, fateSplitEquiv]
        have hcond_iff :
            (∀ (s : ℕ) (hs : s < r + 1), f ⟨s, hs.trans_le hr⟩ i₀ = 1) ↔
              goodPast past ∧ ε i₀ = 1 := by
          constructor
          · intro hall
            refine ⟨fun s hs ↦ ?_, ?_⟩
            · have h1 := hall s (Nat.lt_succ_of_lt hs)
              simpa [f, fateSplitEquiv, hs] using h1
            · simpa [hf_cur] using hall r (Nat.lt_succ_self r)
          · rintro ⟨hp, hε⟩ s hs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
            · simpa [f, fateSplitEquiv, hlt] using hp s hlt
            · simpa [hf_cur] using hε
        by_cases hc : goodPast past ∧ ε i₀ = 1
        · rw [ite_eq_left hc]
          have hall : ∀ (s : ℕ) (hs : s < r + 1), f ⟨s, hs.trans_le hr⟩ i₀ = 1 := hcond_iff.mpr hc
          have hI' :
              ∀ I' : Finset (Fin N),
                (if (f, I') ∈ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                    i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r + 1), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1} then
                  (fateMeasure N k).real {f} * (κnext f).real {I'}
                else 0) =
                if i₀ ∈ I' then
                  ((1 / 2 : ℝ) ^ (r * N)) * (rademacherUnitsPi N).real {ε} *
                    ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) * (κnext f).real {I'}
                else 0 := by
            intro I'
            rw [fateMeasure_split_singleton N k r hr f, hf_cur]
            by_cases hi₀' : i₀ ∈ I'
            · simp only [Set.mem_ofPred_eq, hi₀', true_and, ite_eq_left hall, ite_true]
            · simp only [Set.mem_ofPred_eq, hi₀', false_and, ↓reduceIte]
          rw [Finset.sum_congr rfl fun I' _ ↦ hI' I', ← Finset.sum_filter, ← Finset.mul_sum]
          simp_rw [hκnext_apply f]
          rw [hμI_eq past f hf_past, hf_cur]
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.sum_congr rfl fun I' _ ↦ mul_assoc _ _ _]
          refine Finset.sum_congr rfl fun I' _ ↦ ?_; ring
        · rw [ite_eq_right hc, mul_zero]
          refine Finset.sum_eq_zero fun I' _ ↦ ?_
          have hnot : (f, I') ∉ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r + 1), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1} := fun hm ↦
            hc (hcond_iff.mp (Set.mem_ofPred_eq.mp hm).2)
          rw [ite_eq_right hnot]
      have hrest_fact :
          (Fintype.card ({s : Fin k // r < s.val} → Fin N → ℤˣ) : ℝ) *
            ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) = 1 := hrest_cancel
      simp_rw [hinner_rest]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hrest_fact,
        one_mul]
      by_cases hp : goodPast past
      · rw [ite_eq_left hp]
        have hε_ite' :
            ∀ ε : Fin N → ℤˣ,
              (if goodPast past ∧ ε i₀ = 1 then
                ((1 / 2 : ℝ) ^ (r * N)) *
                  ∑ I : Finset (Fin N), (μI past).real {I} * (rademacherUnitsPi N).real {ε} *
                    ∑ I' ∈ Finset.univ.filter (fun I' : Finset (Fin N) ↦ i₀ ∈ I'),
                      (stepK I ε).real {I'}
              else 0) =
              ((1 / 2 : ℝ) ^ (r * N)) *
                ∑ I : Finset (Fin N), (μI past).real {I} *
                  (if ε i₀ = 1 then
                    (rademacherUnitsPi N).real {ε} *
                      ∑ I' ∈ Finset.univ.filter (fun I' : Finset (Fin N) ↦ i₀ ∈ I'),
                        (stepK I ε).real {I'}
                  else 0) := by
          intro ε
          by_cases hε : ε i₀ = 1
          · rw [ite_eq_left ⟨hp, hε⟩]
            congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [ite_eq_left hε, mul_assoc]
          · rw [ite_eq_right (fun h ↦ hε h.2)]
            symm; simp only [ite_eq_right hε, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl fun ε _ ↦ hε_ite' ε, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        rw [compProd_real_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        by_cases hε : ε i₀ = 1
        · simp only [Set.mem_ofPred_eq, hε, true_and, ite_true]
          rw [measureReal_eq_sum_filter, Finset.mul_sum, Finset.sum_filter]
        · simp [Set.mem_ofPred_eq, hε]
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun ε _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hp h.1)]
    have hrhs_decomp :
        (fateMeasure N k ⊗ₘ κprev).real
          {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
            i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr'⟩ i₀ = 1} =
        ∑ past : PastType, if goodPast past then
          ((1 / 2 : ℝ) ^ (r * N)) *
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ i₀ ∈ I), (μI past).real {I}
        else 0 := by
      rw [compProd_real_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (fateSplitEquiv N k r hr).symm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun past _ ↦ ?_
      have hinner_rest :
          ∀ (ε : Fin N → ℤˣ) (rest : RestType),
            (∑ I : Finset (Fin N),
              if (((fateSplitEquiv N k r hr).symm (past, ε, rest), I) ∈
                {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                  i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr'⟩ i₀ = 1}) then
                (fateMeasure N k).real {(fateSplitEquiv N k r hr).symm (past, ε, rest)} *
                  (κprev ((fateSplitEquiv N k r hr).symm (past, ε, rest))).real {I}
              else 0) =
            ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) * (rademacherUnitsPi N).real {ε} *
              (if goodPast past then
                ((1 / 2 : ℝ) ^ (r * N)) *
                  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ i₀ ∈ I), (μI past).real {I}
              else 0) := by
        intro ε rest
        let f := (fateSplitEquiv N k r hr).symm (past, ε, rest)
        have hf_past : (fun s : {s : Fin k // s.val < r} ↦ f s.val) = past :=
          funext fun ⟨s, hs⟩ ↦ by simp [f, fateSplitEquiv, hs]
        have hf_cur : f ⟨r, hr⟩ = ε := by simp [f, fateSplitEquiv]
        have hcond_iff :
            (∀ (s : ℕ) (hs : s < r), f ⟨s, hs.trans_le hr'⟩ i₀ = 1) ↔ goodPast past :=
          ⟨fun hall s hs ↦ by simpa [f, fateSplitEquiv, hs] using hall s hs,
           fun hp s hs ↦ by simpa [f, fateSplitEquiv, hs] using hp s hs⟩
        by_cases hp : goodPast past
        · rw [ite_eq_left hp]
          have hall := hcond_iff.mpr hp
          have hI :
              ∀ I : Finset (Fin N),
                (if (f, I) ∈ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                    i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr'⟩ i₀ = 1} then
                  (fateMeasure N k).real {f} * (κprev f).real {I}
                else 0) =
                if i₀ ∈ I then
                  ((1 / 2 : ℝ) ^ (r * N)) * (rademacherUnitsPi N).real {ε} *
                    ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) * (κprev f).real {I}
                else 0 := by
            intro I
            rw [fateMeasure_split_singleton N k r hr f, hf_cur]
            by_cases hi₀I : i₀ ∈ I
            · simp only [Set.mem_ofPred_eq, hi₀I, true_and, ite_eq_left hall, ite_true]
            · simp only [Set.mem_ofPred_eq, hi₀I, false_and, ↓reduceIte]
          rw [Finset.sum_congr rfl fun I _ ↦ hI I, ← Finset.sum_filter, ← Finset.mul_sum,
            hμI_eq past f hf_past]; ring
        · rw [ite_eq_right hp, mul_zero]
          refine Finset.sum_eq_zero fun I _ ↦ ?_
          have hnot : (f, I) ∉ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr'⟩ i₀ = 1} := fun hm ↦
            hp (hcond_iff.mp (Set.mem_ofPred_eq.mp hm).2)
          rw [ite_eq_right hnot]
      have hrest_fact :
          (Fintype.card ({s : Fin k // r < s.val} → Fin N → ℤˣ) : ℝ) *
            ((1 / 2 : ℝ) ^ ((k - (r + 1)) * N)) = 1 := hrest_cancel
      simp_rw [hinner_rest]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hrest_fact,
        one_mul, ← Finset.sum_mul]
      have hsum1 : ∑ ε : Fin N → ℤˣ, (rademacherUnitsPi N).real {ε} = 1 := by
        have h := measureReal_eq_sum_filter (rademacherUnitsPi N) Set.univ
        simp only [Set.mem_univ, Finset.filter_true, measureReal_def, measure_univ,
          ENNReal.toReal_one] at h
        exact h.symm
      rw [hsum1, one_mul]
    have hstep_lower :
        ∀ (past : PastType),
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ i₀ ∈ I),
            (μI past).real {I}) * (1 / 2 - Real.pi / T) ≤
          ∑ I : Finset (Fin N), (μI past).real {I} *
            (rademacherUnitsPi N ⊗ₘ stepK I).real
              {q : (Fin N → ℤˣ) × Finset (Fin N) | q.1 i₀ = 1 ∧ i₀ ∈ q.2} := by
      intro past
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      by_cases hi₀I : i₀ ∈ I
      · simp only [ite_eq_left hi₀I]
        exact mul_le_mul_of_nonneg_left
          (thinningStepKernel_survival_prob hfisher hv hT I hi₀I) measureReal_nonneg
      · simp only [ite_eq_right hi₀I]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
    calc
      (1 / 2 - Real.pi / T) ^ (r + 1)
        = (1 / 2 - Real.pi / T) ^ r * (1 / 2 - Real.pi / T) := pow_succ _ r
      _ ≤ (fateMeasure N k ⊗ₘ κprev).real
            {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r), p.1 ⟨s, hs.trans_le hr'⟩ i₀ = 1} *
            (1 / 2 - Real.pi / T) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hT_pi)
      _ = ∑ past : PastType, (if goodPast past then
            ((1 / 2 : ℝ) ^ (r * N)) *
              ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ i₀ ∈ I), (μI past).real {I}
          else 0) * (1 / 2 - Real.pi / T) := by rw [hrhs_decomp, Finset.sum_mul]
      _ ≤ ∑ past : PastType, if goodPast past then
            ((1 / 2 : ℝ) ^ (r * N)) *
              ∑ I : Finset (Fin N), (μI past).real {I} *
                (rademacherUnitsPi N ⊗ₘ stepK I).real
                  {q : (Fin N → ℤˣ) × Finset (Fin N) | q.1 i₀ = 1 ∧ i₀ ∈ q.2}
          else 0 := by
          refine Finset.sum_le_sum fun past _ ↦ ?_
          by_cases hp : goodPast past
          · simp only [ite_eq_left hp, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hstep_lower past) (pow_nonneg (by norm_num) _)
          · simp [ite_eq_right hp]
      _ = (fateMeasure N k ⊗ₘ κnext).real
            {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i₀ ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < r + 1), p.1 ⟨s, hs.trans_le hr⟩ i₀ = 1} :=
          hlhs_decomp.symm

/-- Iterated thinning (randomized Beck transference): assuming
`Discrepancy.OnlineFisherPartialColoring`, for integers $n \ge 1$ and $k \in \mathbb{N}$,
$0 < \delta < 1$, and vectors $v_0, \dots, v_{N-1} \in \mathbb{R}^D$ ($N = n 2^k$) with
$\lVert v_i \rVert_2 \le 1$, there exists a Markov kernel $\kappa$ taking a Bernoulli($2^{-k}$)
subset $S \subseteq \mathrm{Fin}\,N$ to a subset $Q \subseteq \mathrm{Fin}\,N$ such that
$\mathbb{E}|Q \cap S| \ge n(1 - \delta)$ and
$\lVert n^{-1} \sum_{i \in Q} v_i - N^{-1} \sum_{i=0}^{N-1} v_i \rVert_\infty \le
(C_{\mathrm{thin}} / n)(k / \delta + \log(2n))$ almost surely under $\kappa(S)$ for every $S$. -/
theorem exists_iteratedThinning_kernel (hfisher : OnlineFisherPartialColoring)
    {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)}
    (hv : ∀ i : Fin (n * 2 ^ k), ‖v i‖ ≤ 1) :
    ∃ (κ : ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ k))) (Finset (Fin (n * 2 ^ k)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      ((n : ℝ) * (1 - δ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k) ⊗ₘ κ)) ∧
      (∀ S : Finset (Fin (n * 2 ^ k)), ∀ᵐ Q ∂(κ S),
        ∀ j : Fin D,
          |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
            (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
            (iteratedThinningConst / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_iteratedThinning_kernel_zero hn hδ₀ hδ₁ v
  let N : ℕ := n * 2 ^ k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn (pow_pos two_pos k))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := Nat.mul_pos hn (pow_pos two_pos k)
    exact_mod_cast this
  let T : ℝ := 2 * Real.pi * (k : ℝ) / δ
  have hT : 0 < T := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hk_pos) hδ₀
  have hT_pi : Real.pi / T ≤ 1 / 2 := by
    have hdiv : Real.pi / T = δ / (2 * (k : ℝ)) := by
      dsimp only [T]; field_simp [Real.pi_ne_zero, hδ₀.ne', hk_pos.ne']
    rw [hdiv, div_le_div_iff₀ (mul_pos two_pos hk_pos) two_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  let κfate := conditionalFatesKernel N k hk
  let κround := iteratedRoundingKernel hfisher hv hT k le_rfl
  have : IsMarkovKernel κfate := conditionalFatesKernel_isMarkov N k hk
  have : IsMarkovKernel κround := iteratedRoundingKernel_isMarkov hfisher hv hT k le_rfl
  let κ : Kernel (Finset (Fin N)) (Finset (Fin N)) := κround ∘ₖ κfate
  have : IsMarkovKernel κ := inferInstance
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · have hjoint :
        ∀ (S Q : Finset (Fin N)),
          (bernoulliSubsetMeasure N ((1 / 2 : ℝ) ^ k) ⊗ₘ κ).real {(S, Q)} =
            ∑ fates ∈ Finset.univ.filter (fun fates : Fin k → Fin N → ℤˣ ↦
              fateMap N k fates = S),
              (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} := by
      intro S Q
      have hκ_apply :
          (κ S).real {Q} =
            ∑ fates : Fin k → Fin N → ℤˣ, (κfate S).real {fates} * (κround fates).real {Q} :=
        comp_real_singleton_apply κround (κfate S) Q
      rw [compProd_real_singleton_apply, hκ_apply, Finset.mul_sum]
      have hterm :
          ∀ fates : Fin k → Fin N → ℤˣ,
            (bernoulliSubsetMeasure N ((1 / 2 : ℝ) ^ k)).real {S} *
              ((κfate S).real {fates} * (κround fates).real {Q}) =
            if fateMap N k fates = S then (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} else 0 := by
        intro fates
        rw [← mul_assoc, bernoulli_mul_conditionalFates_singleton N k hk S fates]
        split_ifs
        · rw [compProd_real_singleton_apply]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_filter]
    have hint_eq :
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (bernoulliSubsetMeasure N ((1 / 2 : ℝ) ^ k) ⊗ₘ κ) =
        ∑ i : Fin N,
          (fateMeasure N k ⊗ₘ κround).real
            {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < k), p.1 ⟨s, hs⟩ i = 1} := by
      rw [integral_fintype (Integrable.of_finite), Fintype.sum_prod_type]
      simp only [smul_eq_mul, hjoint, Finset.sum_filter]
      have hdist :
          (∑ x : Finset (Fin N), ∑ y : Finset (Fin N),
            (∑ i : Fin k → Fin N → ℤˣ,
              if fateMap N k i = x then (fateMeasure N k ⊗ₘ κround).real {(i, y)} else 0) *
              ((y ∩ x).card : ℝ)) =
          ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N), ∑ fates : Fin k → Fin N → ℤˣ,
            (if fateMap N k fates = S then
              (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} * ((Q ∩ S).card : ℝ)
            else 0) := by
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun fates _ ↦ ?_
        split_ifs <;> ring
      rw [hdist]
      have hreidx :
          ∑ S : Finset (Fin N), ∑ Q : Finset (Fin N), ∑ fates : Fin k → Fin N → ℤˣ,
            (if fateMap N k fates = S then
              (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} * ((Q ∩ S).card : ℝ)
            else 0) =
          ∑ fates : Fin k → Fin N → ℤˣ, ∑ Q : Finset (Fin N),
            (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} * ((Q ∩ fateMap N k fates).card : ℝ) :=
        Finset.sum_comm.trans <|
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
          Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun fates _ ↦ Finset.sum_congr rfl fun Q _ ↦ by
            rw [Finset.sum_eq_single (fateMap N k fates)]
            · simp
            · intro S _ hS; rw [ite_eq_right (Ne.symm hS)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hreidx]
      have hcard_sum :
          ∀ (fates : Fin k → Fin N → ℤˣ) (Q : Finset (Fin N)),
            ((Q ∩ fateMap N k fates).card : ℝ) =
              ∑ i : Fin N,
                if i ∈ Q ∧ ∀ (s : ℕ) (hs : s < k), fates ⟨s, hs⟩ i = 1 then 1 else 0 := by
        intro fates Q
        have hfilt :
            Q ∩ fateMap N k fates =
              Finset.univ.filter (fun i : Fin N ↦
                i ∈ Q ∧ ∀ (s : ℕ) (hs : s < k), fates ⟨s, hs⟩ i = 1) := by
          ext i; simp only [Finset.mem_inter, fateMap, Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun _ ↦ ⟨fun h s hs ↦ h ⟨s, hs⟩, fun h ⟨s, hs⟩ ↦ h s hs⟩
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
      simp_rw [hcard_sum]
      have hmul_dist :
          (∑ fates : Fin k → Fin N → ℤˣ, ∑ Q : Finset (Fin N),
            (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} *
              ∑ i : Fin N, if i ∈ Q ∧ ∀ (s : ℕ) (hs : s < k), fates ⟨s, hs⟩ i = 1 then 1 else 0) =
          ∑ i : Fin N, ∑ fates : Fin k → Fin N → ℤˣ, ∑ Q : Finset (Fin N),
            (fateMeasure N k ⊗ₘ κround).real {(fates, Q)} *
              (if i ∈ Q ∧ ∀ (s : ℕ) (hs : s < k), fates ⟨s, hs⟩ i = 1 then 1 else 0) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.mul_sum _ _ _).trans
          ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
      rw [hmul_dist]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [measureReal_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun fates _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
      by_cases hc : i ∈ Q ∧ ∀ (s : ℕ) (hs : s < k), fates ⟨s, hs⟩ i = 1
      · have hmem :
            (fates, Q) ∈ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < k), p.1 ⟨s, hs⟩ i = 1} := hc
        rw [ite_eq_left hc, ite_eq_left hmem, mul_one]
      · have hnmem :
            (fates, Q) ∉ {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
              i ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < k), p.1 ⟨s, hs⟩ i = 1} := hc
        rw [ite_eq_right hc, ite_eq_right hnmem, mul_zero]
    rw [hint_eq]
    have hsurv_each :
        ∀ i : Fin N,
          ((1 / 2 : ℝ) ^ k) * (1 - δ) ≤
            (fateMeasure N k ⊗ₘ κround).real
              {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                i ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < k), p.1 ⟨s, hs⟩ i = 1} := by
      intro i
      have h1 := iteratedRoundingKernel_survival_prob hfisher hv hT hT_pi i k le_rfl
      have hfactor : 1 / 2 - Real.pi / T = (1 / 2 : ℝ) * (1 - δ / (k : ℝ)) := by
        dsimp only [T]; field_simp [Real.pi_ne_zero, hδ₀.ne', hk_pos.ne']
      have hbern : 1 - δ ≤ (1 - δ / (k : ℝ)) ^ k := by
        have h1' : δ / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
        have hb := one_sub_mul_le_one_sub_pow_of_le_one h1' k
        rwa [mul_div_cancel₀ δ hk_pos.ne'] at hb
      rw [hfactor, mul_pow] at h1
      exact (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by norm_num) k)).trans h1
    calc
      (n : ℝ) * (1 - δ)
        = (N : ℝ) * (((1 / 2 : ℝ) ^ k) * (1 - δ)) := by
            dsimp only [N]; push_cast
            rw [← mul_assoc, mul_assoc (n : ℝ), one_div_pow,
              mul_one_div_cancel (pow_ne_zero k two_ne_zero), mul_one]
      _ = ∑ _i : Fin N, ((1 / 2 : ℝ) ^ k) * (1 - δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N,
            (fateMeasure N k ⊗ₘ κround).real
              {p : (Fin k → Fin N → ℤˣ) × Finset (Fin N) |
                i ∈ p.2 ∧ ∀ (s : ℕ) (hs : s < k), p.1 ⟨s, hs⟩ i = 1} :=
            Finset.sum_le_sum fun i _ ↦ hsurv_each i
  · intro S
    change ∀ᵐ Q ∂(κround ∘ₘ κfate S), _
    rw [Measure.ae_comp_iff MeasurableSet.of_discrete]
    refine Filter.Eventually.of_forall fun fates ↦ ?_
    filter_upwards [iteratedRoundingKernel_ae_bound hfisher hv hT k le_rfl fates] with Q hQ j
    have hdiff :
        (1 / (n : ℝ)) * ∑ i ∈ Q, v i j - (1 / ((N : ℕ) : ℝ)) * ∑ i : Fin N, v i j =
          -((1 / ((N : ℕ) : ℝ)) * ((∑ i : Fin N, v i j) - (2 : ℝ) ^ k * (∑ i ∈ Q, v i j))) := by
      have hN_cast : ((N : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by dsimp only [N]; push_cast; rfl
      rw [hN_cast]; field_simp [hn_pos.ne', pow_ne_zero k two_ne_zero]; ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    have hbound1 :
        (1 / ((N : ℕ) : ℝ)) * |(∑ i : Fin N, v i j) - (2 : ℝ) ^ k * (∑ i ∈ Q, v i j)| ≤
          (1 / (n : ℝ)) * (T + fullColoringLogConst * Real.log (2 * (N : ℝ))) := by
      have hN_cast : ((N : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ k := by dsimp only [N]; push_cast; rfl
      have hpow_le : (2 : ℝ) ^ k - 1 ≤ (2 : ℝ) ^ k := by linarith
      have hB_nonneg : 0 ≤ T + fullColoringLogConst * Real.log (2 * (N : ℝ)) :=
        add_nonneg hT.le (mul_nonneg fullColoringLogConst_pos.le (Real.log_nonneg (by linarith)))
      calc
        (1 / ((N : ℕ) : ℝ)) * |(∑ i : Fin N, v i j) - (2 : ℝ) ^ k * (∑ i ∈ Q, v i j)|
          ≤ (1 / ((N : ℕ) : ℝ)) *
              (((2 : ℝ) ^ k - 1) * (T + fullColoringLogConst * Real.log (2 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hQ j) (one_div_nonneg.mpr hN_pos.le)
        _ ≤ (1 / ((N : ℕ) : ℝ)) *
              ((2 : ℝ) ^ k * (T + fullColoringLogConst * Real.log (2 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le hB_nonneg) (one_div_nonneg.mpr hN_pos.le)
        _ = (1 / (n : ℝ)) * (T + fullColoringLogConst * Real.log (2 * (N : ℝ))) := by
            rw [hN_cast]; field_simp [hn_pos.ne', pow_ne_zero k two_ne_zero]
    have hlogN : Real.log (2 * (N : ℝ)) = Real.log (2 * (n : ℝ)) + (k : ℝ) * Real.log 2 := by
      have h2N_eq : 2 * (N : ℝ) = (2 * (n : ℝ)) * (2 : ℝ) ^ k := by dsimp only [N]; push_cast; ring
      rw [h2N_eq, Real.log_mul (by linarith) (pow_ne_zero k two_ne_zero), Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hcoeff_k :
        2 * Real.pi + fullColoringLogConst * Real.log 2 * δ ≤ iteratedThinningConst := by
      rw [iteratedThinningConst_def]
      have hprod_le : Real.log 2 * δ ≤ 1 := by
        nlinarith [Real.log_pos one_lt_two, hδ₀, hδ₁, hlog2_le]
      nlinarith [fullColoringLogConst_pos]
    have hcoeff_log : fullColoringLogConst ≤ iteratedThinningConst := by
      rw [iteratedThinningConst_def]; linarith [mul_pos two_pos Real.pi_pos]
    have h2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hbound2 :
        (1 / (n : ℝ)) * (T + fullColoringLogConst * Real.log (2 * (N : ℝ))) ≤
          (iteratedThinningConst / (n : ℝ)) * ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
      rw [hlogN]
      have hrewrite :
          (1 / (n : ℝ)) *
              (T + fullColoringLogConst * (Real.log (2 * (n : ℝ)) + (k : ℝ) * Real.log 2)) =
            (1 / (n : ℝ)) *
              ((2 * Real.pi + fullColoringLogConst * Real.log 2 * δ) * ((k : ℝ) / δ) +
                fullColoringLogConst * Real.log (2 * (n : ℝ))) := by
        dsimp only [T]; field_simp [hn_pos.ne', hδ₀.ne']; ring
      rw [hrewrite, one_div_mul_eq_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have h1 :
          (2 * Real.pi + fullColoringLogConst * Real.log 2 * δ) * ((k : ℝ) / δ) ≤
            iteratedThinningConst * ((k : ℝ) / δ) :=
        mul_le_mul_of_nonneg_right hcoeff_k (div_nonneg hk_pos.le hδ₀.le)
      have h2 :
          fullColoringLogConst * Real.log (2 * (n : ℝ)) ≤
            iteratedThinningConst * Real.log (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff_log h2n_nonneg
      linarith [mul_add iteratedThinningConst ((k : ℝ) / δ) (Real.log (2 * (n : ℝ)))]
    exact hbound1.trans hbound2

end IteratedThinning

end Discrepancy
