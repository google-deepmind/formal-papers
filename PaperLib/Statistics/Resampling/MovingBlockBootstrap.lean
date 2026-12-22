module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Moving Block Bootstrap Laws, Edge Weights, and Conditional Moments

This module formalizes Künsch's moving block bootstrap (MBB) for time-series data:
uniform conditional probability laws on block-starting-index draws and $A$-fold independent
replications, pushforward conditional statistic laws, block sums and trapezoidal edge weights with
exact double-sum identities, the MBB conditional expectation and empirical cumulative distribution
function (with monotonicity, $[0, 1]$-bounds, right-continuity, and $\pm\infty$ limits), coordinate
independence of resampled blocks, exact conditional first, second, and fourth moments and fourth
cumulant of centered block sums, and nontrivial witnesses.

## Main declarations

- `ProbabilityTheory.MBBDraw`: type `Fin p → Fin (n - l + 1)` of $p$ block starting indices chosen
  from the $n - l + 1$ overlapping blocks of length $l$.
- `ProbabilityTheory.mbbBlockUnifProb`, `ProbabilityTheory.mbbUnifProb`,
  `ProbabilityTheory.mbbIterUnifProb`: uniform conditional probability measures on a single block
  index, on `ProbabilityTheory.MBBDraw n l p`, and on $A$-fold independent MBB draws.
- `ProbabilityTheory.mbbCondLaw`: conditional bootstrap statistic law obtained as the pushforward
  of `ProbabilityTheory.mbbUnifProb` along a statistic $T$.
- `ProbabilityTheory.mbbBlockIndex`, `ProbabilityTheory.mbbBlockSum`,
  `ProbabilityTheory.mbbEdgeWeight`: block-relative observation indices, length-$l$ block sums, and
  trapezoidal edge weights counting how many blocks contain index $j$.
- `ProbabilityTheory.mbbMean`, `ProbabilityTheory.mbbEmpiricalCDF`: the MBB conditional sample mean
  and conditional empirical cumulative distribution function.
- `ProbabilityTheory.mbbCenteredBlockSum`, `ProbabilityTheory.mbbCenteredSum`: centered block sums
  and their $p$-block resampled sum.
- `ProbabilityTheory.iIndepFun_mbbDraw_eval`: mutual independence of coordinate block functionals
  under `ProbabilityTheory.mbbUnifProb`.
- `ProbabilityTheory.integral_mbbCenteredSum`, `ProbabilityTheory.integral_mbbCenteredSum_sq`,
  `ProbabilityTheory.variance_mbbCenteredSum`,
  `ProbabilityTheory.integral_mbbCenteredSum_pow_four`,
  `ProbabilityTheory.mbbCenteredSum_fourth_cumulant`: exact conditional mean, second moment,
  variance, fourth moment, and fourth cumulant of centered MBB sums.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section DrawsAndLaws

/-- A moving block bootstrap (MBB) draw of $p$ block starting indices from the $n - l + 1$
overlapping contiguous blocks of length $l$ in a sample of length $n$. Since $0 < n - l + 1$
unconditionally in $\mathbb{N}$, this finite type is always nonempty. -/
abbrev MBBDraw (n l p : ℕ) := Fin p → Fin (n - l + 1)

/-- The discrete uniform probability measure on a single MBB block starting index in
`Fin (n - l + 1)`. -/
noncomputable def mbbBlockUnifProb (n l : ℕ) : ProbabilityMeasure (Fin (n - l + 1)) :=
  ⟨uniformOn (Set.univ : Set (Fin (n - l + 1))),
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩

/-- Defining formula for `ProbabilityTheory.mbbBlockUnifProb`. -/
lemma mbbBlockUnifProb_def (n l : ℕ) :
    mbbBlockUnifProb n l =
      ⟨uniformOn (Set.univ : Set (Fin (n - l + 1))),
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩ := rfl

/-- Coercion of `ProbabilityTheory.mbbBlockUnifProb` to a measure is `uniformOn Set.univ`. -/
@[simp, grind =]
lemma coe_mbbBlockUnifProb (n l : ℕ) :
    (mbbBlockUnifProb n l : Measure (Fin (n - l + 1))) =
      uniformOn (Set.univ : Set (Fin (n - l + 1))) := rfl

/-- The conditional uniform probability measure on all $(n - l + 1)^p$ moving block bootstrap
draws in `ProbabilityTheory.MBBDraw n l p`. -/
noncomputable def mbbUnifProb (n l p : ℕ) : ProbabilityMeasure (MBBDraw n l p) :=
  ⟨uniformOn (Set.univ : Set (MBBDraw n l p)),
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩

/-- Defining formula for `ProbabilityTheory.mbbUnifProb`. -/
lemma mbbUnifProb_def (n l p : ℕ) :
    mbbUnifProb n l p =
      ⟨uniformOn (Set.univ : Set (MBBDraw n l p)),
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩ := rfl

/-- Coercion of `ProbabilityTheory.mbbUnifProb` to a measure is `uniformOn Set.univ`. -/
@[simp, grind =]
lemma coe_mbbUnifProb (n l p : ℕ) :
    (mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      uniformOn (Set.univ : Set (MBBDraw n l p)) := rfl

/-- Integration against `ProbabilityTheory.mbbUnifProb` equals the normalized finite average
over all $(n - l + 1)^p$ block-index tuples. -/
theorem integral_mbbUnifProb (n l p : ℕ) (f : MBBDraw n l p → ℝ) :
    ∫ b, f b ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      (((n - l + 1 : ℕ) : ℝ) ^ p)⁻¹ * ∑ b : MBBDraw n l p, f b := by
  rw [coe_mbbUnifProb, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-- The real probability mass of any event $s \subseteq \mathrm{MBBDraw}(n, l, p)$ under
`ProbabilityTheory.mbbUnifProb` equals $|s| / (n - l + 1)^p$. -/
theorem mbbUnifProb_real_apply (n l p : ℕ) (s : Set (MBBDraw n l p)) :
    (mbbUnifProb n l p : Measure (MBBDraw n l p)).real s =
      (s.ncard : ℝ) / ((n - l + 1 : ℕ) : ℝ) ^ p := by
  have hs : s = (s.toFinite.toFinset : Set (MBBDraw n l p)) := by simp
  rw [coe_mbbUnifProb, hs, Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Set.ncard_coe_finset]

/-- The underlying measure of `ProbabilityTheory.mbbUnifProb` is the `Fin p`-fold product of
discrete uniform measures on `Fin (n - l + 1)`. -/
theorem coe_mbbUnifProb_eq_pi (n l p : ℕ) :
    (mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      Measure.pi (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1)))) := by
  rw [coe_mbbUnifProb, ← Set.pi_univ, uniformOn_pi]

/-- `ProbabilityTheory.mbbUnifProb` equals the `Fin p`-fold product probability measure of
`ProbabilityTheory.mbbBlockUnifProb`. -/
theorem mbbUnifProb_eq_pi (n l p : ℕ) :
    mbbUnifProb n l p = ProbabilityMeasure.pi (fun _ : Fin p ↦ mbbBlockUnifProb n l) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_pi]
  exact coe_mbbUnifProb_eq_pi n l p

/-- The uniform product probability measure of $A$ independent moving block bootstrap draws in
`Fin A → MBBDraw n l p`. -/
noncomputable def mbbIterUnifProb (n l p A : ℕ) : ProbabilityMeasure (Fin A → MBBDraw n l p) :=
  ⟨uniformOn (Set.univ : Set (Fin A → MBBDraw n l p)),
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩

/-- Defining formula for `ProbabilityTheory.mbbIterUnifProb`. -/
lemma mbbIterUnifProb_def (n l p A : ℕ) :
    mbbIterUnifProb n l p A =
      ⟨uniformOn (Set.univ : Set (Fin A → MBBDraw n l p)),
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty⟩ := rfl

/-- Coercion of `ProbabilityTheory.mbbIterUnifProb` to a measure is `uniformOn Set.univ`. -/
@[simp, grind =]
lemma coe_mbbIterUnifProb (n l p A : ℕ) :
    (mbbIterUnifProb n l p A : Measure (Fin A → MBBDraw n l p)) =
      uniformOn (Set.univ : Set (Fin A → MBBDraw n l p)) := rfl

/-- `ProbabilityTheory.mbbIterUnifProb` equals the `Fin A`-fold product probability measure of
`ProbabilityTheory.mbbUnifProb`. -/
theorem mbbIterUnifProb_eq_pi (n l p A : ℕ) :
    mbbIterUnifProb n l p A = ProbabilityMeasure.pi (fun _ : Fin A ↦ mbbUnifProb n l p) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_mbbIterUnifProb, ProbabilityMeasure.toMeasure_pi, ← Set.pi_univ, uniformOn_pi]
  rfl

/-- Integration against `ProbabilityTheory.mbbIterUnifProb` equals the normalized finite average
over all $(n - l + 1)^{p A}$ tuples of $A$ MBB draws. -/
theorem integral_mbbIterUnifProb (n l p A : ℕ) (f : (Fin A → MBBDraw n l p) → ℝ) :
    ∫ B, f B ∂(mbbIterUnifProb n l p A : Measure (Fin A → MBBDraw n l p)) =
      (((n - l + 1 : ℕ) : ℝ) ^ (p * A))⁻¹ * ∑ B : Fin A → MBBDraw n l p, f B := by
  rw [coe_mbbIterUnifProb, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, Nat.cast_pow]

/-- The conditional MBB law of a statistic $T : \mathrm{MBBDraw}(n, l, p) \to M$, defined as the
pushforward of `ProbabilityTheory.mbbUnifProb` along $T$. -/
noncomputable def mbbCondLaw {M : Type*} [MeasurableSpace M] (n l p : ℕ)
    (T : MBBDraw n l p → M) : ProbabilityMeasure M :=
  (mbbUnifProb n l p).map T

/-- Defining formula for `ProbabilityTheory.mbbCondLaw`. -/
lemma mbbCondLaw_def {M : Type*} [MeasurableSpace M] (n l p : ℕ) (T : MBBDraw n l p → M) :
    mbbCondLaw n l p T = (mbbUnifProb n l p).map T := rfl

/-- The underlying measure of `ProbabilityTheory.mbbCondLaw` is the pushforward measure of
`ProbabilityTheory.mbbUnifProb` along $T$. -/
@[simp, grind =]
lemma coe_mbbCondLaw {M : Type*} [MeasurableSpace M] (n l p : ℕ) (T : MBBDraw n l p → M) :
    (mbbCondLaw n l p T : Measure M) =
      (mbbUnifProb n l p : Measure (MBBDraw n l p)).map T := rfl

/-- Evaluation of `ProbabilityTheory.mbbCondLaw` on a measurable set equals the uniform
probability of its preimage under $T$. -/
theorem mbbCondLaw_apply {M : Type*} [MeasurableSpace M] (n l p : ℕ) (T : MBBDraw n l p → M)
    {s : Set M} (hs : MeasurableSet s) :
    mbbCondLaw n l p T s = mbbUnifProb n l p (T ⁻¹' s) :=
  (mbbUnifProb n l p).map_apply (Measurable.of_discrete.aemeasurable) hs

/-- Bochner integration of an almost-everywhere strongly measurable real functional against
`ProbabilityTheory.mbbCondLaw` pulls back to integration against `ProbabilityTheory.mbbUnifProb`. -/
theorem integral_mbbCondLaw {M : Type*} [MeasurableSpace M] (n l p : ℕ) (T : MBBDraw n l p → M)
    {f : M → ℝ} (hf : AEStronglyMeasurable f (mbbCondLaw n l p T : Measure M)) :
    ∫ x, f x ∂(mbbCondLaw n l p T : Measure M) =
      ∫ b, f (T b) ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) := by
  rw [coe_mbbCondLaw]
  exact integral_map Measurable.of_discrete.aemeasurable hf

/-- Bochner integration of an almost-everywhere strongly measurable real functional against
`ProbabilityTheory.mbbCondLaw` equals the uniform finite average over all MBB draws. -/
theorem integral_mbbCondLaw_eq_sum {M : Type*} [MeasurableSpace M] (n l p : ℕ)
    (T : MBBDraw n l p → M) {f : M → ℝ}
    (hf : AEStronglyMeasurable f (mbbCondLaw n l p T : Measure M)) :
    ∫ x, f x ∂(mbbCondLaw n l p T : Measure M) =
      (((n - l + 1 : ℕ) : ℝ) ^ p)⁻¹ * ∑ b : MBBDraw n l p, f (T b) := by
  rw [integral_mbbCondLaw n l p T hf, integral_mbbUnifProb]

/-- Pushing `ProbabilityTheory.mbbCondLaw` forward along a measurable map $g : M \to N$ equals
`ProbabilityTheory.mbbCondLaw` of the composite statistic $g \circ T$. -/
theorem mbbCondLaw_comp {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] (n l p : ℕ)
    (T : MBBDraw n l p → M) {g : M → N} (hg : Measurable g) :
    (mbbCondLaw n l p T).map g = mbbCondLaw n l p (g ∘ T) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, coe_mbbCondLaw]
  exact Measure.map_map hg Measurable.of_discrete

/-- The conditional MBB law of the identity map is `ProbabilityTheory.mbbUnifProb`. -/
@[simp, grind =]
theorem mbbCondLaw_id (n l p : ℕ) :
    mbbCondLaw n l p (id : MBBDraw n l p → MBBDraw n l p) = mbbUnifProb n l p := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_mbbCondLaw, Measure.map_id]

/-- Under `ProbabilityTheory.mbbUnifProb`, any family of coordinatewise functionals
$b \mapsto f_r(b_r)$ ($r \in \mathrm{Fin}\,p$) is mutually independent. -/
theorem iIndepFun_mbbDraw_eval_family {β : Type*} [MeasurableSpace β] (n l p : ℕ)
    (f : Fin p → Fin (n - l + 1) → β) :
    iIndepFun (fun r (b : MBBDraw n l p) ↦ f r (b r))
      (mbbUnifProb n l p : Measure (MBBDraw n l p)) := by
  rw [coe_mbbUnifProb_eq_pi]
  exact iIndepFun_pi (μ := fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1))))
    (X := f) (fun _ ↦ Measurable.of_discrete.aemeasurable)

/-- Under `ProbabilityTheory.mbbUnifProb`, applying a common measurable-codomain map $f$ to each
block-index coordinate $b_r$ produces mutually independent random variables. -/
theorem iIndepFun_mbbDraw_eval {β : Type*} [MeasurableSpace β] (n l p : ℕ)
    (f : Fin (n - l + 1) → β) :
    iIndepFun (fun r (b : MBBDraw n l p) ↦ f (b r))
      (mbbUnifProb n l p : Measure (MBBDraw n l p)) :=
  iIndepFun_mbbDraw_eval_family n l p (fun _ ↦ f)

end DrawsAndLaws

section BlocksWeightsAndMean

/-- The original sample index $(b_r) + s$ corresponding to position $s \in \mathrm{Fin}\,l$ inside
the $r$-th resampled block of an MBB draw $b$. -/
def mbbBlockIndex {n l p : ℕ} (b : MBBDraw n l p) (r : Fin p) (s : Fin l) : ℕ :=
  (b r).val + s.val

/-- Defining formula for `ProbabilityTheory.mbbBlockIndex`. -/
lemma mbbBlockIndex_def {n l p : ℕ} (b : MBBDraw n l p) (r : Fin p) (s : Fin l) :
    mbbBlockIndex b r s = (b r).val + s.val := rfl

/-- Whenever $l \le n$, every resampled block index lies strictly below the sample length $n$. -/
theorem mbbBlockIndex_lt {n l p : ℕ} (hl : l ≤ n) (b : MBBDraw n l p) (r : Fin p) (s : Fin l) :
    mbbBlockIndex b r s < n := by
  have h1 := (b r).isLt; have h2 := s.isLt; rw [mbbBlockIndex_def]; omega

/-- The sum $\sum_{s=0}^{l-1} Y(i + s)$ of the contiguous length-$l$ block starting at index $i$. -/
def mbbBlockSum (Y : ℕ → ℝ) (l i : ℕ) : ℝ := ∑ s ∈ Finset.range l, Y (i + s)

/-- Defining formula for `ProbabilityTheory.mbbBlockSum`. -/
lemma mbbBlockSum_def (Y : ℕ → ℝ) (l i : ℕ) :
    mbbBlockSum Y l i = ∑ s ∈ Finset.range l, Y (i + s) := rfl

/-- The empty block sum ($l = 0$) vanishes identically. -/
@[simp, grind =]
lemma mbbBlockSum_zero (Y : ℕ → ℝ) (i : ℕ) : mbbBlockSum Y 0 i = 0 := by simp [mbbBlockSum_def]

/-- A length-$1$ block sum equals the single observation $Y(i)$. -/
@[simp, grind =]
lemma mbbBlockSum_one (Y : ℕ → ℝ) (i : ℕ) : mbbBlockSum Y 1 i = Y i := by simp [mbbBlockSum_def]

/-- The block sum of a constant sequence equals $l c$. -/
lemma mbbBlockSum_const (c : ℝ) (l i : ℕ) : mbbBlockSum (fun _ ↦ c) l i = (l : ℝ) * c := by
  simp [mbbBlockSum_def]

/-- Block summation is additive in the observation sequence. -/
lemma mbbBlockSum_add (Y Z : ℕ → ℝ) (l i : ℕ) :
    mbbBlockSum (fun j ↦ Y j + Z j) l i = mbbBlockSum Y l i + mbbBlockSum Z l i := by
  simp [mbbBlockSum_def, Finset.sum_add_distrib]

/-- Block summation preserves subtraction of observation sequences. -/
lemma mbbBlockSum_sub (Y Z : ℕ → ℝ) (l i : ℕ) :
    mbbBlockSum (fun j ↦ Y j - Z j) l i = mbbBlockSum Y l i - mbbBlockSum Z l i := by
  simp [mbbBlockSum_def, Finset.sum_sub_distrib]

/-- Block summation is homogeneous under scalar multiplication. -/
lemma mbbBlockSum_smul (c : ℝ) (Y : ℕ → ℝ) (l i : ℕ) :
    mbbBlockSum (fun j ↦ c * Y j) l i = c * mbbBlockSum Y l i := by
  simp [mbbBlockSum_def, Finset.mul_sum]

/-- The trapezoidal MBB edge weight counting how many of the $n - l + 1$ overlapping blocks of
length $l$ contain observation index $j$. -/
def mbbEdgeWeight (n l j : ℕ) : ℕ :=
  ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l).card

/-- Defining formula for `ProbabilityTheory.mbbEdgeWeight`. -/
lemma mbbEdgeWeight_def (n l j : ℕ) :
    mbbEdgeWeight n l j = ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l).card := rfl

/-- Explicit closed-form piecewise formula for the MBB trapezoidal edge weight when
$1 \le l \le n$ and $j < n$:
$w_{n, l}(j) = \min(\min(j + 1, l), \min(n - j, n - l + 1))$. -/
theorem mbbEdgeWeight_eq_min {n l j : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) (hj : j < n) :
    mbbEdgeWeight n l j = min (min (j + 1) l) (min (n - j) (n - l + 1)) := by
  rw [mbbEdgeWeight_def]
  have hset : ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l) =
      Finset.Icc (j + 1 - l) (min j (n - l)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
    omega
  rw [hset, Nat.card_Icc]; omega

/-- Every MBB edge weight is at most the block length $l$. -/
theorem mbbEdgeWeight_le (n l j : ℕ) : mbbEdgeWeight n l j ≤ l := by
  rw [mbbEdgeWeight_def]
  have hsub : ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l) ⊆
      Finset.Ico (j + 1 - l) (j + 1) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
  calc ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l).card
      ≤ (Finset.Ico (j + 1 - l) (j + 1)).card := Finset.card_le_card hsub
    _ = j + 1 - (j + 1 - l) := Nat.card_Ico _ _
    _ ≤ l := by omega

/-- Every MBB edge weight is at most the number of blocks $n - l + 1$. -/
theorem mbbEdgeWeight_le_numBlocks (n l j : ℕ) : mbbEdgeWeight n l j ≤ n - l + 1 := by
  rw [mbbEdgeWeight_def]
  calc ((Finset.range (n - l + 1)).filter fun i ↦ i ≤ j ∧ j < i + l).card
      ≤ (Finset.range (n - l + 1)).card := Finset.card_filter_le _ _
    _ = n - l + 1 := Finset.card_range _

/-- For $1 \le l \le n$ and $j < n$, every observation index lies in at least one block. -/
theorem mbbEdgeWeight_pos {n l j : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) (hj : j < n) :
    0 < mbbEdgeWeight n l j := by
  rw [mbbEdgeWeight_eq_min hl1 hln hj]; omega

/-- The trapezoidal MBB edge weights are symmetric around the midpoint of $\{0, \dots, n - 1\}$. -/
theorem mbbEdgeWeight_symm {n l j : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) (hj : j < n) :
    mbbEdgeWeight n l (n - 1 - j) = mbbEdgeWeight n l j := by
  have hj' : n - 1 - j < n := by omega
  rw [mbbEdgeWeight_eq_min hl1 hln hj', mbbEdgeWeight_eq_min hl1 hln hj]
  omega

/-- Exact double-sum reindexing identity relating the sum over all $n - l + 1$ blocks of length $l$
to the edge-weight-weighted sum over $j \in \{0, \dots, n - 1\}$. -/
theorem sum_mbbBlockSum_eq_sum_mbbEdgeWeight {n l : ℕ} (hl : l ≤ n) (Y : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l, Y (i + s) =
      ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * Y j := by
  have hinner : ∀ i ∈ Finset.range (n - l + 1),
      ∑ s ∈ Finset.range l, Y (i + s) =
        ∑ j ∈ Finset.range n, if i ≤ j ∧ j < i + l then Y j else 0 := by
    intro i hi
    have hi' : i < n - l + 1 := Finset.mem_range.mp hi
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range n).filter (fun j ↦ i ≤ j ∧ j < i + l) =
        (Finset.range l).map ⟨(i + ·), add_right_injective i⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, hle, hlt⟩
        exact ⟨j - i, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩
        omega
    rw [hfilt, Finset.sum_map]
    rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mbbEdgeWeight_def]

/-- Equivalent form of `ProbabilityTheory.sum_mbbBlockSum_eq_sum_mbbEdgeWeight` written directly in
terms of `ProbabilityTheory.mbbBlockSum`. -/
theorem sum_mbbBlockSum_eq_edgeWeight_sum {n l : ℕ} (hl : l ≤ n) (Y : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n - l + 1), mbbBlockSum Y l i =
      ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * Y j :=
  sum_mbbBlockSum_eq_sum_mbbEdgeWeight hl Y

/-- The natural-number sum of all MBB edge weights over $\{0, \dots, n - 1\}$ equals
$l (n - l + 1)$. -/
theorem sum_mbbEdgeWeight_nat {n l : ℕ} (hl : l ≤ n) :
    ∑ j ∈ Finset.range n, mbbEdgeWeight n l j = l * (n - l + 1) := by
  have hreal := sum_mbbBlockSum_eq_sum_mbbEdgeWeight hl (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hreal
  have hcast : ((∑ j ∈ Finset.range n, mbbEdgeWeight n l j : ℕ) : ℝ) =
      ((l * (n - l + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← hreal, Nat.cast_mul]
    ring
  exact Nat.cast_injective hcast

/-- The real sum of all MBB edge weights over $\{0, \dots, n - 1\}$ equals $l (n - l + 1)$. -/
theorem sum_mbbEdgeWeight {n l : ℕ} (hl : l ≤ n) :
    ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) = (l : ℝ) * ((n - l + 1 : ℕ) : ℝ) := by
  rw [← Nat.cast_sum, sum_mbbEdgeWeight_nat hl, Nat.cast_mul]

/-- The moving block bootstrap conditional mean
$\mathbb{E}^*[Y_1^*] = (l(n - l + 1))^{-1} \sum_{i=0}^{n - l} \sum_{s=0}^{l - 1} Y(i + s)$,
which equals the edge-weighted average of the observed sequence $Y$. -/
noncomputable def mbbMean (Y : ℕ → ℝ) (n l : ℕ) : ℝ :=
  ((l : ℝ) * ((n - l + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n - l + 1), mbbBlockSum Y l i

/-- Defining formula for `ProbabilityTheory.mbbMean`. -/
lemma mbbMean_def (Y : ℕ → ℝ) (n l : ℕ) :
    mbbMean Y n l =
      ((l : ℝ) * ((n - l + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n - l + 1), mbbBlockSum Y l i :=
  rfl

/-- For $l \le n$, `ProbabilityTheory.mbbMean` equals the trapezoidal edge-weight average over
$j \in \{0, \dots, n - 1\}$. -/
theorem mbbMean_eq_edgeWeight_sum {n l : ℕ} (hl : l ≤ n) (Y : ℕ → ℝ) :
    mbbMean Y n l =
      ((l : ℝ) * ((n - l + 1 : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (mbbEdgeWeight n l j : ℝ) * Y j := by
  rw [mbbMean_def, sum_mbbBlockSum_eq_edgeWeight_sum hl]

private lemma integral_mbbDraw_eval (n l p : ℕ) (r : Fin p) (g : ℕ → ℝ) :
    ∫ b : MBBDraw n l p, g (b r).val ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n - l + 1), g i := by
  have hmp := measurePreserving_eval
    (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1)))) r
  have hint := integral_map
    (μ := Measure.pi (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1)))))
    (f := fun i : Fin (n - l + 1) ↦ g i.val)
    hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range] at hint
  simpa only [coe_mbbUnifProb_eq_pi] using hint.symm

/-- For any resampled block slot $r \in \mathrm{Fin}\,p$, `ProbabilityTheory.mbbMean` equals
$l^{-1}$ times the MBB conditional expectation of the $r$-th resampled block sum. -/
theorem mbbMean_eq_block_integral (Y : ℕ → ℝ) (n l p : ℕ) (r : Fin p) :
    mbbMean Y n l =
      (l : ℝ)⁻¹ *
        ∫ b, mbbBlockSum Y l (b r).val ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) := by
  rw [integral_mbbDraw_eval n l p r (mbbBlockSum Y l), mbbMean_def, mul_inv_rev,
    mul_comm ((n - l + 1 : ℕ) : ℝ)⁻¹ (l : ℝ)⁻¹, mul_assoc]

/-- Whenever $1 \le p$, `ProbabilityTheory.mbbMean` equals $l^{-1}$ times the MBB conditional
expectation of the first resampled block sum. -/
theorem mbbMean_eq_firstBlock_integral (Y : ℕ → ℝ) (n l : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    mbbMean Y n l =
      (l : ℝ)⁻¹ *
        ∫ b, mbbBlockSum Y l (b ⟨0, hp⟩).val ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) :=
  mbbMean_eq_block_integral Y n l p ⟨0, hp⟩

/-- For $1 \le l$, the MBB conditional mean of a constant sequence equals that constant. -/
theorem mbbMean_const (c : ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    mbbMean (fun _ ↦ c) n l = c := by
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne : ((n - l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [mbbMean_def]
  simp only [mbbBlockSum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hlne, hNne]

/-- `ProbabilityTheory.mbbMean` is additive in the observation sequence. -/
theorem mbbMean_add (Y Z : ℕ → ℝ) (n l : ℕ) :
    mbbMean (fun j ↦ Y j + Z j) n l = mbbMean Y n l + mbbMean Z n l := by
  simp only [mbbMean_def, mbbBlockSum_add, Finset.sum_add_distrib, mul_add]

/-- `ProbabilityTheory.mbbMean` preserves subtraction of observation sequences. -/
theorem mbbMean_sub (Y Z : ℕ → ℝ) (n l : ℕ) :
    mbbMean (fun j ↦ Y j - Z j) n l = mbbMean Y n l - mbbMean Z n l := by
  simp only [mbbMean_def, mbbBlockSum_sub, Finset.sum_sub_distrib, mul_sub]

/-- `ProbabilityTheory.mbbMean` is homogeneous under scalar multiplication. -/
theorem mbbMean_smul (c : ℝ) (Y : ℕ → ℝ) (n l : ℕ) :
    mbbMean (fun j ↦ c * Y j) n l = c * mbbMean Y n l := by
  simp only [mbbMean_def, mbbBlockSum_smul, ← Finset.mul_sum]
  ring

/-- `ProbabilityTheory.mbbMean` is nonnegative for nonnegative observation sequences. -/
theorem mbbMean_nonneg {Y : ℕ → ℝ} (hY : ∀ j, 0 ≤ Y j) (n l : ℕ) :
    0 ≤ mbbMean Y n l := by
  rw [mbbMean_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ hY (i + s)

/-- `ProbabilityTheory.mbbMean` is monotone in the observation sequence. -/
theorem mbbMean_mono {Y Z : ℕ → ℝ} (hYZ : ∀ j, Y j ≤ Z j) (n l : ℕ) :
    mbbMean Y n l ≤ mbbMean Z n l := by
  have h := mbbMean_nonneg (Y := fun j ↦ Z j - Y j) (fun j ↦ sub_nonneg.mpr (hYZ j)) n l
  rw [mbbMean_sub] at h
  linarith

end BlocksWeightsAndMean

section EmpiricalCDF

/-- The moving block bootstrap conditional empirical cumulative distribution function
$\widehat{F}_{n, l}(x) = \mathbb{P}^*(Y_1^* \le x)$, defined as the MBB conditional mean of the
indicator sequence $j \mapsto \mathbf{1}_{\{Y(j) \le x\}}$. -/
noncomputable def mbbEmpiricalCDF (Y : ℕ → ℝ) (n l : ℕ) (x : ℝ) : ℝ :=
  mbbMean (fun j ↦ if Y j ≤ x then 1 else 0) n l

/-- Defining formula for `ProbabilityTheory.mbbEmpiricalCDF`. -/
lemma mbbEmpiricalCDF_def (Y : ℕ → ℝ) (n l : ℕ) (x : ℝ) :
    mbbEmpiricalCDF Y n l x = mbbMean (fun j ↦ if Y j ≤ x then 1 else 0) n l :=
  rfl

/-- `ProbabilityTheory.mbbEmpiricalCDF` is monotone nondecreasing in $x$. -/
theorem mbbEmpiricalCDF_mono (Y : ℕ → ℝ) (n l : ℕ) : Monotone (mbbEmpiricalCDF Y n l) := by
  intro x y hxy
  refine mbbMean_mono (fun j ↦ ?_) n l
  by_cases hx : Y j ≤ x
  · simp [hx, hx.trans hxy]
  · by_cases hy : Y j ≤ y <;> simp [hx, hy]

/-- `ProbabilityTheory.mbbEmpiricalCDF` is everywhere nonnegative. -/
theorem mbbEmpiricalCDF_nonneg (Y : ℕ → ℝ) (n l : ℕ) (x : ℝ) :
    0 ≤ mbbEmpiricalCDF Y n l x := by
  refine mbbMean_nonneg (fun j ↦ ?_) n l
  split_ifs <;> norm_num

/-- `ProbabilityTheory.mbbEmpiricalCDF` is everywhere at most $1$. -/
theorem mbbEmpiricalCDF_le_one (Y : ℕ → ℝ) (n l : ℕ) (x : ℝ) :
    mbbEmpiricalCDF Y n l x ≤ 1 := by
  by_cases hl : l = 0
  · subst hl
    simp [mbbEmpiricalCDF_def, mbbMean_def]
  · calc mbbEmpiricalCDF Y n l x
        ≤ mbbMean (fun _ ↦ (1 : ℝ)) n l := by
          refine mbbMean_mono (fun j ↦ ?_) n l
          split_ifs <;> norm_num
      _ = 1 := mbbMean_const 1 n (Nat.pos_of_ne_zero hl)

private lemma continuousWithinAt_indicator_le_Ici (c x : ℝ) :
    ContinuousWithinAt (fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0) (Set.Ici x) x := by
  by_cases hcx : c ≤ x
  · have hev : (fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0) =ᶠ[𝓝[Set.Ici x] x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [hcx.trans ht]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hcx])
  · have hlt : x < c := lt_of_not_ge hcx
    have hmem : Set.Iio c ∈ 𝓝[Set.Ici x] x :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)
    have hev : (fun t : ℝ ↦ if c ≤ t then (1 : ℝ) else 0) =ᶠ[𝓝[Set.Ici x] x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with t ht
      simp [not_le.mpr ht]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hcx])

/-- `ProbabilityTheory.mbbEmpiricalCDF` is right-continuous at every real point $x$. -/
theorem mbbEmpiricalCDF_continuousWithinAt_Ici (Y : ℕ → ℝ) (n l : ℕ) (x : ℝ) :
    ContinuousWithinAt (mbbEmpiricalCDF Y n l) (Set.Ici x) x := by
  have hfun : mbbEmpiricalCDF Y n l = fun t ↦
      ((l : ℝ) * ((n - l + 1 : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ Finset.range (n - l + 1), ∑ s ∈ Finset.range l, if Y (i + s) ≤ t then 1 else 0 := by
    funext t
    rw [mbbEmpiricalCDF_def, mbbMean_def]
    rfl
  rw [hfun]
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  exact tendsto_finsetSum _ fun s _ ↦ continuousWithinAt_indicator_le_Ici (Y (i + s)) x

/-- `ProbabilityTheory.mbbEmpiricalCDF` tends to $0$ as $x \to -\infty$. -/
theorem tendsto_mbbEmpiricalCDF_atBot (Y : ℕ → ℝ) (n l : ℕ) :
    Tendsto (mbbEmpiricalCDF Y n l) atBot (𝓝 0) := by
  let S : Finset ℝ :=
    (Finset.range (n - l + 1) ×ˢ Finset.range l).image fun q ↦ Y (q.1 + q.2)
  have hbound : ∃ M : ℝ, ∀ i ∈ Finset.range (n - l + 1), ∀ s ∈ Finset.range l, M < Y (i + s) := by
    by_cases hS : S.Nonempty
    · refine ⟨S.min' hS - 1, fun i hi s hs ↦ ?_⟩
      have hmem : Y (i + s) ∈ S :=
        Finset.mem_image.mpr ⟨(i, s), Finset.mem_product.mpr ⟨hi, hs⟩, rfl⟩
      linarith [Finset.min'_le S (Y (i + s)) hmem]
    · refine ⟨0, fun i hi s hs ↦ ?_⟩
      exact absurd ⟨Y (i + s), Finset.mem_image.mpr ⟨(i, s), Finset.mem_product.mpr ⟨hi, hs⟩, rfl⟩⟩
        hS
  rcases hbound with ⟨M, hM⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot M] with x hx
  symm
  rw [mbbEmpiricalCDF_def, mbbMean_def]
  have hsum : ∑ i ∈ Finset.range (n - l + 1),
      mbbBlockSum (fun j ↦ if Y j ≤ x then 1 else 0) l i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mbbBlockSum_def]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hlt : x < Y (i + s) := lt_of_le_of_lt hx (hM i hi s hs)
    simp [not_le.mpr hlt]
  rw [hsum, mul_zero]

/-- For $1 \le l$, `ProbabilityTheory.mbbEmpiricalCDF` tends to $1$ as $x \to +\infty$. -/
theorem tendsto_mbbEmpiricalCDF_atTop (Y : ℕ → ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (mbbEmpiricalCDF Y n l) atTop (𝓝 1) := by
  let S : Finset ℝ :=
    (Finset.range (n - l + 1) ×ˢ Finset.range l).image fun q ↦ Y (q.1 + q.2)
  have hS : S.Nonempty := by
    refine ⟨Y 0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact Finset.mem_range.mpr (Nat.succ_pos _)
    · exact Finset.mem_range.mpr hl
  let M : ℝ := S.max' hS
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M] with x hx
  symm
  have hsum : ∑ i ∈ Finset.range (n - l + 1),
      mbbBlockSum (fun j ↦ if Y j ≤ x then 1 else 0) l i =
      ∑ i ∈ Finset.range (n - l + 1), mbbBlockSum (fun _ ↦ (1 : ℝ)) l i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mbbBlockSum_def, mbbBlockSum_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hmem : Y (i + s) ∈ S := Finset.mem_image.mpr ⟨(i, s), Finset.mem_product.mpr ⟨hi, hs⟩, rfl⟩
    have hle : Y (i + s) ≤ x := (Finset.le_max' S (Y (i + s)) hmem).trans hx
    simp [hle]
  rw [mbbEmpiricalCDF_def, mbbMean_def, hsum, ← mbbMean_def, mbbMean_const 1 n hl]

/-- Whenever $1 \le p$, `ProbabilityTheory.mbbEmpiricalCDF` equals $l^{-1}$ times the MBB
conditional expectation of the first-block indicator count. -/
theorem mbbEmpiricalCDF_eq_firstBlock_integral (Y : ℕ → ℝ) (n l : ℕ) {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    mbbEmpiricalCDF Y n l x =
      (l : ℝ)⁻¹ *
        ∫ b, (∑ s ∈ Finset.range l, if Y ((b ⟨0, hp⟩).val + s) ≤ x then (1 : ℝ) else 0)
          ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) := by
  rw [mbbEmpiricalCDF_def, mbbMean_eq_firstBlock_integral _ n l hp]
  rfl

end EmpiricalCDF

section CenteredMomentsAndCumulant

/-- The centered block sum $\sum_{s=0}^{l-1} Y(i + s) - l\,\widehat{\mu}_{n, l}$ of the block
starting at index $i$. -/
noncomputable def mbbCenteredBlockSum (Y : ℕ → ℝ) (n l : ℕ) (i : ℕ) : ℝ :=
  mbbBlockSum Y l i - (l : ℝ) * mbbMean Y n l

/-- Defining formula for `ProbabilityTheory.mbbCenteredBlockSum`. -/
lemma mbbCenteredBlockSum_def (Y : ℕ → ℝ) (n l : ℕ) (i : ℕ) :
    mbbCenteredBlockSum Y n l i = mbbBlockSum Y l i - (l : ℝ) * mbbMean Y n l :=
  rfl

/-- The centered $p$-block MBB sum $\sum_{r=0}^{p-1} \widetilde{B}_{n, l}(b_r)$ associated to an MBB
draw $b$. -/
noncomputable def mbbCenteredSum (Y : ℕ → ℝ) (n l p : ℕ) (b : MBBDraw n l p) : ℝ :=
  ∑ r : Fin p, mbbCenteredBlockSum Y n l (b r).val

/-- Defining formula for `ProbabilityTheory.mbbCenteredSum`. -/
lemma mbbCenteredSum_def (Y : ℕ → ℝ) (n l p : ℕ) (b : MBBDraw n l p) :
    mbbCenteredSum Y n l p b = ∑ r : Fin p, mbbCenteredBlockSum Y n l (b r).val :=
  rfl

/-- Each centered block sum equals the sum of the $l$ observations in the block centered by
`ProbabilityTheory.mbbMean`. -/
theorem mbbCenteredBlockSum_eq_sum_sub (Y : ℕ → ℝ) (n l : ℕ) (i : ℕ) :
    mbbCenteredBlockSum Y n l i = ∑ s ∈ Finset.range l, (Y (i + s) - mbbMean Y n l) := by
  rw [mbbCenteredBlockSum_def, mbbBlockSum_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-- The centered block sums sum to $0$ over all $n - l + 1$ overlapping blocks. -/
theorem sum_mbbCenteredBlockSum_eq_zero (Y : ℕ → ℝ) (n l : ℕ) :
    ∑ i ∈ Finset.range (n - l + 1), mbbCenteredBlockSum Y n l i = 0 := by
  by_cases hl : l = 0
  · subst hl
    simp [mbbCenteredBlockSum_def]
  · have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    have hNne : ((n - l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simp only [mbbCenteredBlockSum_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mbbMean_def]
    field_simp [hlne, hNne]
    ring

private lemma avg_fin_const {α : Type*} [Fintype α] [Nonempty α] (p : ℕ) (c : ℝ) :
    ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ _ : Fin p → α, c = c := by
  have hpow : (Fintype.card α : ℝ) ^ p ≠ 0 :=
    pow_ne_zero p (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    nsmul_eq_mul]
  field_simp [hpow]

private lemma avg_fin_pi_succ {α : Type*} [Fintype α] (p : ℕ)
    (F : (Fin (p + 1) → α) → ℝ) :
    ((Fintype.card α : ℝ) ^ (p + 1))⁻¹ * ∑ b : Fin (p + 1) → α, F b =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α,
        ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, F (Fin.cons (α := fun _ ↦ α) a b) := by
  have heq : ∑ b : Fin (p + 1) → α, F b =
      ∑ a : α, ∑ b : Fin p → α, F (Fin.cons (α := fun _ ↦ α) a b) := by
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [heq, pow_succ, mul_inv_rev, mul_assoc]
  congr 1
  rw [Finset.mul_sum]

private lemma avg_sum_centered_pow_one {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ}
    (hg : ∑ a : α, g a = 0) :
    ∀ p : ℕ, ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, (∑ r : Fin p, g (b r)) = 0
  | 0 => by simp
  | p + 1 => by
      rw [avg_fin_pi_succ p (fun b ↦ ∑ r : Fin (p + 1), g (b r))]
      have hstep : ∀ a : α,
          ((Fintype.card α : ℝ) ^ p)⁻¹ *
              ∑ b : Fin p → α, (∑ r : Fin (p + 1), g (Fin.cons (α := fun _ ↦ α) a b r)) =
            g a := by
        intro a
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
          mul_add, avg_fin_const, avg_sum_centered_pow_one hg p, add_zero]
      simp_rw [hstep, hg, mul_zero]

private lemma avg_fin_mul {α : Type*} [Fintype α] (p : ℕ) (c : ℝ) (F : (Fin p → α) → ℝ) :
    ((Fintype.card α : ℝ) ^ p)⁻¹ * (c * ∑ b : Fin p → α, F b) =
      c * (((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, F b) := by
  ring

private lemma avg_sum_centered_pow_two {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ}
    (hg : ∑ a : α, g a = 0) :
    ∀ p : ℕ, ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, (∑ r : Fin p, g (b r)) ^ 2 =
      (p : ℝ) * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 2)
  | 0 => by simp
  | p + 1 => by
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      set m₂ : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 2
      have h1 := avg_sum_centered_pow_one hg p
      have h2 := avg_sum_centered_pow_two hg p
      rw [avg_fin_pi_succ p (fun b ↦ (∑ r : Fin (p + 1), g (b r)) ^ 2)]
      have hstep : ∀ a : α,
          ((Fintype.card α : ℝ) ^ p)⁻¹ *
              ∑ b : Fin p → α, (∑ r : Fin (p + 1), g (Fin.cons (α := fun _ ↦ α) a b r)) ^ 2 =
            (g a) ^ 2 + (p : ℝ) * m₂ := by
        intro a
        have hexp : ∀ b : Fin p → α,
            (∑ r : Fin (p + 1), g (Fin.cons (α := fun _ ↦ α) a b r)) ^ 2 =
              (g a) ^ 2 + 2 * g a * (∑ r : Fin p, g (b r)) + (∑ r : Fin p, g (b r)) ^ 2 :=
          fun b ↦ by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, avg_fin_const,
          avg_fin_mul, h1, h2, mul_zero, add_zero]
        rfl
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_add, inv_mul_cancel_left₀ hcard]
      push_cast; dsimp only [m₂]; ring

private lemma avg_sum_centered_pow_four {α : Type*} [Fintype α] [Nonempty α] {g : α → ℝ}
    (hg : ∑ a : α, g a = 0) :
    ∀ p : ℕ, ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, (∑ r : Fin p, g (b r)) ^ 4 =
      (p : ℝ) * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 4) +
        3 * (p : ℝ) * ((p : ℝ) - 1) * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 2) ^ 2
  | 0 => by simp
  | p + 1 => by
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      set m₂ : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 2
      set m₄ : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (g a) ^ 4
      set s₃ : ℝ := ((Fintype.card α : ℝ) ^ p)⁻¹ * ∑ b : Fin p → α, (∑ r : Fin p, g (b r)) ^ 3
      have h1 := avg_sum_centered_pow_one hg p
      have h2 := avg_sum_centered_pow_two hg p
      have h4 := avg_sum_centered_pow_four hg p
      rw [avg_fin_pi_succ p (fun b ↦ (∑ r : Fin (p + 1), g (b r)) ^ 4)]
      have hstep : ∀ a : α,
          ((Fintype.card α : ℝ) ^ p)⁻¹ *
              ∑ b : Fin p → α, (∑ r : Fin (p + 1), g (Fin.cons (α := fun _ ↦ α) a b r)) ^ 4 =
            (g a) ^ 4 + 6 * ((p : ℝ) * m₂) * (g a) ^ 2 + (4 * s₃) * g a +
              ((p : ℝ) * m₄ + 3 * (p : ℝ) * ((p : ℝ) - 1) * m₂ ^ 2) := by
        intro a
        have hexp : ∀ b : Fin p → α,
            (∑ r : Fin (p + 1), g (Fin.cons (α := fun _ ↦ α) a b r)) ^ 4 =
              (g a) ^ 4 + 4 * (g a) ^ 3 * (∑ r : Fin p, g (b r)) +
                6 * (g a) ^ 2 * (∑ r : Fin p, g (b r)) ^ 2 +
                4 * g a * (∑ r : Fin p, g (b r)) ^ 3 + (∑ r : Fin p, g (b r)) ^ 4 := fun b ↦ by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, avg_fin_const,
          avg_fin_mul, h1, h2, h4, mul_zero, add_zero]
        dsimp only [m₂, s₃]; ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_add, hg, mul_zero, add_zero]
      dsimp only [m₂, m₄]; field_simp [hcard]; push_cast; ring

private lemma sum_fin_mbbCenteredBlockSum_eq_zero (Y : ℕ → ℝ) (n l : ℕ) :
    ∑ i : Fin (n - l + 1), mbbCenteredBlockSum Y n l i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (mbbCenteredBlockSum Y n l)]
  exact sum_mbbCenteredBlockSum_eq_zero Y n l

private lemma sum_fin_mbbCenteredBlockSum_pow (Y : ℕ → ℝ) (n l k : ℕ) :
    ∑ i : Fin (n - l + 1), (mbbCenteredBlockSum Y n l i.val) ^ k =
      ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ k :=
  Fin.sum_univ_eq_sum_range (fun i ↦ (mbbCenteredBlockSum Y n l i) ^ k) (n - l + 1)

/-- The conditional MBB expectation of `ProbabilityTheory.mbbCenteredSum` is $0$. -/
theorem integral_mbbCenteredSum (Y : ℕ → ℝ) (n l p : ℕ) :
    ∫ b, mbbCenteredSum Y n l p b ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) = 0 := by
  rw [integral_mbbUnifProb]
  simpa only [mbbCenteredSum_def, Fintype.card_fin] using
    avg_sum_centered_pow_one (sum_fin_mbbCenteredBlockSum_eq_zero Y n l) p

/-- Exact conditional second moment of `ProbabilityTheory.mbbCenteredSum` under
`ProbabilityTheory.mbbUnifProb`: it equals $p$ times the average squared centered block sum. -/
theorem integral_mbbCenteredSum_sq (Y : ℕ → ℝ) (n l p : ℕ) :
    ∫ b, (mbbCenteredSum Y n l p b) ^ 2 ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      (p : ℝ) * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2) := by
  rw [integral_mbbUnifProb]
  have h := avg_sum_centered_pow_two (sum_fin_mbbCenteredBlockSum_eq_zero Y n l) p
  simpa only [mbbCenteredSum_def, Fintype.card_fin, sum_fin_mbbCenteredBlockSum_pow] using h

/-- Exact conditional variance of `ProbabilityTheory.mbbCenteredSum` under
`ProbabilityTheory.mbbUnifProb`. -/
theorem variance_mbbCenteredSum (Y : ℕ → ℝ) (n l p : ℕ) :
    Var[mbbCenteredSum Y n l p; (mbbUnifProb n l p : Measure (MBBDraw n l p))] =
      (p : ℝ) * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_mbbCenteredSum]
  simp only [sub_zero]
  exact integral_mbbCenteredSum_sq Y n l p

/-- Exact conditional fourth moment of `ProbabilityTheory.mbbCenteredSum` under
`ProbabilityTheory.mbbUnifProb`: $p m_4 + 3 p (p - 1) m_2^2$, where $m_k$ denotes the $k$-th
empirical moment of the centered block sums. -/
theorem integral_mbbCenteredSum_pow_four (Y : ℕ → ℝ) (n l p : ℕ) :
    ∫ b, (mbbCenteredSum Y n l p b) ^ 4 ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      (p : ℝ) * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 4) +
        3 * (p : ℝ) * ((p : ℝ) - 1) * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2) ^ 2 := by
  rw [integral_mbbUnifProb]
  have h := avg_sum_centered_pow_four (sum_fin_mbbCenteredBlockSum_eq_zero Y n l) p
  simpa only [mbbCenteredSum_def, Fintype.card_fin, sum_fin_mbbCenteredBlockSum_pow] using h

/-- Exact conditional fourth cumulant identity for `ProbabilityTheory.mbbCenteredSum`:
$\kappa_4^* = \mathbb{E}^*[(S^*)^4] - 3 (\mathbb{E}^*[(S^*)^2])^2 = p (m_4 - 3 m_2^2)$. -/
theorem mbbCenteredSum_fourth_cumulant (Y : ℕ → ℝ) (n l p : ℕ) :
    ∫ b, (mbbCenteredSum Y n l p b) ^ 4 ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) -
        3 * (∫ b, (mbbCenteredSum Y n l p b) ^ 2
          ∂(mbbUnifProb n l p : Measure (MBBDraw n l p))) ^ 2 =
      (p : ℝ) * ((((n - l + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 4) -
          3 * (((n - l + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2) ^ 2) := by
  rw [integral_mbbCenteredSum_pow_four, integral_mbbCenteredSum_sq]
  ring

end CenteredMomentsAndCumulant

section Witnesses

/-- Concrete edge-weight witness for $n = 4, l = 3$ ($n - l + 1 = 2 < l$): the trapezoidal
weights are $(1, 2, 2, 1)$. -/
theorem mbbEdgeWeight_four_three :
    mbbEdgeWeight 4 3 0 = 1 ∧ mbbEdgeWeight 4 3 1 = 2 ∧
      mbbEdgeWeight 4 3 2 = 2 ∧ mbbEdgeWeight 4 3 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mbbEdgeWeight_eq_min (by omega) (by omega) (by omega)] <;>
    decide

/-- Concrete edge-weight witness for $n = 5, l = 2$ ($l < n - l + 1 = 4$): the trapezoidal
weights are $(1, 2, 2, 2, 1)$. -/
theorem mbbEdgeWeight_five_two :
    mbbEdgeWeight 5 2 0 = 1 ∧ mbbEdgeWeight 5 2 1 = 2 ∧ mbbEdgeWeight 5 2 2 = 2 ∧
      mbbEdgeWeight 5 2 3 = 2 ∧ mbbEdgeWeight 5 2 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [mbbEdgeWeight_eq_min (by omega) (by omega) (by omega)] <;>
    decide

/-- On the alternating sequence $Y(j) = (-1)^j$ with $n = 4, l = 3, p = 2$, the conditional MBB
second moment equals $2 > 0$. -/
theorem integral_mbbCenteredSum_sq_alt_four_three_two :
    ∫ b, (mbbCenteredSum (fun j ↦ (-1 : ℝ) ^ j) 4 3 2 b) ^ 2
        ∂(mbbUnifProb 4 3 2 : Measure (MBBDraw 4 3 2)) = 2 := by
  rw [integral_mbbCenteredSum_sq]
  simp only [mbbCenteredBlockSum_def, mbbMean_def, mbbBlockSum_def]
  norm_num [Finset.sum_range_succ]

/-- On the alternating sequence $Y(j) = (-1)^j$ with $n = 4, l = 3, p = 2$, the conditional MBB
fourth cumulant equals $-4$. -/
theorem mbbCenteredSum_fourth_cumulant_alt_four_three_two :
    ∫ b, (mbbCenteredSum (fun j ↦ (-1 : ℝ) ^ j) 4 3 2 b) ^ 4
          ∂(mbbUnifProb 4 3 2 : Measure (MBBDraw 4 3 2)) -
        3 * (∫ b, (mbbCenteredSum (fun j ↦ (-1 : ℝ) ^ j) 4 3 2 b) ^ 2
          ∂(mbbUnifProb 4 3 2 : Measure (MBBDraw 4 3 2))) ^ 2 = -4 := by
  rw [mbbCenteredSum_fourth_cumulant]
  simp only [mbbCenteredBlockSum_def, mbbMean_def, mbbBlockSum_def]
  norm_num [Finset.sum_range_succ]

/-- Non-vacuity witness: there exists a sequence $Y : \mathbb{N} \to \mathbb{R}$ with strictly
positive conditional MBB block-sum variance. -/
theorem exists_integral_mbbCenteredSum_sq_pos :
    ∃ Y : ℕ → ℝ,
      0 < ∫ b, (mbbCenteredSum Y 4 3 2 b) ^ 2
        ∂(mbbUnifProb 4 3 2 : Measure (MBBDraw 4 3 2)) := by
  refine ⟨fun j ↦ (-1 : ℝ) ^ j, ?_⟩
  rw [integral_mbbCenteredSum_sq_alt_four_three_two]
  norm_num

/-- Non-tautology witness: for a constant sequence, the conditional MBB block-sum variance
vanishes identically. -/
theorem exists_integral_mbbCenteredSum_sq_eq_zero :
    ∃ Y : ℕ → ℝ,
      ∫ b, (mbbCenteredSum Y 4 3 2 b) ^ 2
        ∂(mbbUnifProb 4 3 2 : Measure (MBBDraw 4 3 2)) = 0 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [integral_mbbCenteredSum_sq]
  simp only [mbbCenteredBlockSum_def, mbbMean_def, mbbBlockSum_def]
  norm_num [Finset.sum_range_succ]

end Witnesses

end ProbabilityTheory
