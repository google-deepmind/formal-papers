module

public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import PaperLib.Probability.Moments.Central

import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Weighted Poisson Sums and Partition/Moment API for the Poisson Distribution of Order k

This module extends `PaperLib.Probability.Distributions.PoissonOrder.Basic` with three
reusable components for weighted Poisson sums and the Poisson distribution of order `k`
(Adelson 1966; Philippou, Georghiou, and Philippou 1983; Philippou 1984):

1. **Weighted partition bounds and stabilization
   (`ProbabilityTheory.poissonOrderPartitionFinset`)**:
   coordinate bounds, high-index vanishing, sharp part-count bounds
   `⌈n / k⌉ ≤ ∑ i, v i ≤ n` together with constructive existence of a partition achieving every
   intermediate part count `r ∈ [(n + k - 1) / k, n]`, low-order specializations (`k = 0, 1, 2`),
   and the zero-extension stabilization bijection `ProbabilityTheory.extendWeightedPart` for
   `n ≤ k`.
2. **Inhomogeneous weighted Poisson laws (`ProbabilityTheory.weightedPoissonMeasure`)**:
   the pushforward of `Measure.pi fun i : Fin k ↦ poissonMeasure (r i)` along
   `v ↦ ∑ i : Fin k, (i.1 + 1) * v i`, including its probability-measure instance, zero-rate Dirac
   limit, exact singleton PMF over `poissonOrderPartitionFinset k n`, convolution additivity
   `r + s`, entire monomial and exponential integrability on all of `ℝ`, closed
   probability-generating function `exp (∑ i, r i * (t ^ (i + 1) - 1))`, falling-factorial moment
   identity via iterated derivatives of the PGF at `1`, and exact expectation and variance.
3. **Homogeneous specialization and higher-moment API for `ProbabilityTheory.poissonOrderMeasure`**:
   the law identity `poissonOrderMeasure k r = weightedPoissonMeasure (fun _ : Fin k ↦ r)`,
   entire monomial and exponential integrability, factored PGF
   `exp (-k * r) * exp (r * ∑ j ∈ Icc 1 k, t ^ j)`, falling-factorial moments via iterated PGF
   derivatives at `1`, closed-form variance `k * (k + 1) * (2 * k + 1) / 6 * r`, and strict
   overdispersion and law separation from univariate `poissonMeasure` for `2 ≤ k` and `0 < r`.

## Main declarations

- `ProbabilityTheory.mul_apply_le_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.apply_le_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.apply_eq_zero_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.sum_le_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.le_mul_sum_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.div_le_sum_of_mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.exists_mem_poissonOrderPartitionFinset_sum_eq`,
  `ProbabilityTheory.poissonOrderPartitionFinset_zero_right`,
  `ProbabilityTheory.poissonOrderPartitionFinset_zero_left_of_pos`,
  `ProbabilityTheory.poissonOrderPartitionFinset_one_left`,
  `ProbabilityTheory.sum_poissonOrderPartitionFinset_two`,
  `ProbabilityTheory.extendWeightedPart`, `ProbabilityTheory.extendWeightedPart_def`,
  `ProbabilityTheory.extendWeightedPart_apply_of_lt`,
  `ProbabilityTheory.extendWeightedPart_apply_of_le`,
  `ProbabilityTheory.sum_poissonOrderPartitionFinset_of_le`.
- `ProbabilityTheory.weightedPoissonMeasure`, `ProbabilityTheory.weightedPoissonMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_weightedPoissonMeasure`,
  `ProbabilityTheory.weightedPoissonMeasure_zero`,
  `ProbabilityTheory.weightedPoissonMeasure_real_singleton`,
  `ProbabilityTheory.weightedPoissonMeasure_conv`,
  `ProbabilityTheory.integrable_pow_weightedPoissonMeasure`,
  `ProbabilityTheory.integrable_exp_mul_weightedPoissonMeasure`,
  `ProbabilityTheory.pgf_weightedPoissonMeasure`,
  `ProbabilityTheory.factorialMoment_weightedPoissonMeasure_eq_iteratedDeriv_pgf_one`,
  `ProbabilityTheory.integral_natCast_weightedPoissonMeasure`,
  `ProbabilityTheory.variance_natCast_weightedPoissonMeasure`.
- `ProbabilityTheory.poissonOrderMeasure_eq_weightedPoissonMeasure`,
  `ProbabilityTheory.integrable_pow_poissonOrderMeasure`,
  `ProbabilityTheory.integrable_exp_mul_poissonOrderMeasure`,
  `ProbabilityTheory.pgf_poissonOrderMeasure_eq_exp_mul_exp`,
  `ProbabilityTheory.factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_pgf_one`,
  `ProbabilityTheory.integral_natCast_poissonOrderMeasure_eq_sum`,
  `ProbabilityTheory.variance_natCast_poissonOrderMeasure_eq_sum`,
  `ProbabilityTheory.variance_natCast_poissonOrderMeasure`,
  `ProbabilityTheory.integral_lt_variance_poissonOrderMeasure_of_two_le`,
  `ProbabilityTheory.poissonOrderMeasure_ne_poissonMeasure_of_two_le`.

## References

* S. R. Mane, *Factorial moments of the Poisson distribution of order $k$*, arXiv:2311.15184
  (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory NNReal Nat

namespace ProbabilityTheory

/-! ### Weighted partition multiplicity vectors -/

section WeightedPartitions

/-- Every coordinate of `v ∈ poissonOrderPartitionFinset k n` satisfies `(i.1 + 1) * v i ≤ n`. -/
theorem mul_apply_le_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) (i : Fin k) :
    (i.val + 1) * v i ≤ n :=
  (Finset.single_le_sum (f := fun j : Fin k ↦ (j.val + 1) * v j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
    ((mem_poissonOrderPartitionFinset k n v).mp hv)

/-- Every coordinate of `v ∈ poissonOrderPartitionFinset k n` is bounded above by `n`. -/
theorem apply_le_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) (i : Fin k) :
    v i ≤ n :=
  (Nat.le_mul_of_pos_left (v i) (Nat.succ_pos i.val)).trans
    (mul_apply_le_of_mem_poissonOrderPartitionFinset hv i)

/-- Every coordinate of `v ∈ poissonOrderPartitionFinset k n` with weight `i.val + 1 > n`
vanishes. -/
theorem apply_eq_zero_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) {i : Fin k} (hi : n < i.val + 1) :
    v i = 0 := by
  have hle := mul_apply_le_of_mem_poissonOrderPartitionFinset hv i
  rcases Nat.eq_zero_or_pos (v i) with h0 | hpos
  · exact h0
  · exfalso
    have hge : i.val + 1 ≤ (i.val + 1) * v i := Nat.le_mul_of_pos_right _ hpos
    omega

/-- The total number of parts `∑ i : Fin k, v i` of any `v ∈ poissonOrderPartitionFinset k n` is
at most `n`. -/
theorem sum_le_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) :
    ∑ i : Fin k, v i ≤ n :=
  calc
    ∑ i : Fin k, v i ≤ ∑ i : Fin k, (i.val + 1) * v i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (v i) (Nat.succ_pos i.val)
    _ = n := (mem_poissonOrderPartitionFinset k n v).mp hv

/-- For any `v ∈ poissonOrderPartitionFinset k n`, `n ≤ k * ∑ i : Fin k, v i`. -/
theorem le_mul_sum_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) :
    n ≤ k * ∑ i : Fin k, v i :=
  calc
    n = ∑ i : Fin k, (i.val + 1) * v i := ((mem_poissonOrderPartitionFinset k n v).mp hv).symm
    _ ≤ ∑ i : Fin k, k * v i :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (v i) (Nat.succ_le_of_lt i.isLt)
    _ = k * ∑ i : Fin k, v i := (Finset.mul_sum Finset.univ v k).symm

/-- When `0 < k`, the total number of parts of any `v ∈ poissonOrderPartitionFinset k n` is bounded
below by `⌈n / k⌉ = (n + k - 1) / k`. -/
theorem div_le_sum_of_mem_poissonOrderPartitionFinset {k n : ℕ} {v : Fin k → ℕ}
    (hv : v ∈ poissonOrderPartitionFinset k n) (hk : 0 < k) :
    (n + k - 1) / k ≤ ∑ i : Fin k, v i := by
  have hmul := le_mul_sum_of_mem_poissonOrderPartitionFinset hv
  calc
    (n + k - 1) / k ≤ ((∑ i : Fin k, v i) * k + (k - 1)) / k := by
      apply Nat.div_le_div_right
      rw [mul_comm]
      omega
    _ = (k - 1) / k + ∑ i : Fin k, v i := by
      rw [add_comm, Nat.add_mul_div_right _ _ hk]
    _ = ∑ i : Fin k, v i := by
      rw [Nat.div_eq_of_lt (by omega), zero_add]

private lemma exists_mem_poissonOrderPartitionFinset_sum_eq_aux {k : ℕ} (hk : 0 < k) :
    ∀ {r n : ℕ}, 0 < r → r ≤ n → n ≤ k * r →
      ∃ v ∈ poissonOrderPartitionFinset k n, ∑ i : Fin k, v i = r
  | 0, _, hr, _, _ => absurd hr (lt_irrefl 0)
  | 1, n, _, hrn, hnk => by
      have hn_lt : n - 1 < k := by omega
      let i₀ : Fin k := ⟨n - 1, hn_lt⟩
      refine ⟨fun i ↦ if i = i₀ then 1 else 0, ?_, ?_⟩
      · rw [mem_poissonOrderPartitionFinset]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, i₀]
        omega
      · simp
  | r + 2, n, _, hrn, hnk => by
      let j : ℕ := min k (n - (r + 1))
      have hj_pos : 1 ≤ j := le_min (Nat.succ_le_of_lt hk) (by omega)
      have hj_le_k : j ≤ k := min_le_left _ _
      have hj_le_sub : j ≤ n - (r + 1) := min_le_right _ _
      have hr_le_sub : r + 1 ≤ n - j := by omega
      have hsub_le_mul : n - j ≤ k * (r + 1) := by
        rcases le_total k (n - (r + 1)) with hle | hle
        · have hj_eq : j = k := min_eq_left hle
          have hkr : k * (r + 2) = k * (r + 1) + k := by ring
          omega
        · have hj_eq : j = n - (r + 1) := min_eq_right hle
          have h1 : 1 * (r + 1) ≤ k * (r + 1) :=
            Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt hk)
          omega
      obtain ⟨u, hu_mem, hu_sum⟩ :=
        exists_mem_poissonOrderPartitionFinset_sum_eq_aux hk (Nat.succ_pos r) hr_le_sub hsub_le_mul
      let i₀ : Fin k := ⟨j - 1, by omega⟩
      refine ⟨fun i ↦ u i + if i = i₀ then 1 else 0, ?_, ?_⟩
      · rw [mem_poissonOrderPartitionFinset]
        simp_rw [mul_add, Finset.sum_add_distrib, (mem_poissonOrderPartitionFinset k _ u).mp hu_mem]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, i₀]
        omega
      · simp_rw [Finset.sum_add_distrib, hu_sum]
        simp

/-- For `0 < k` and `0 < n`, every integer `r` in the interval `[(n + k - 1) / k, n]` is realized
as the total part count `∑ i : Fin k, v i` of some `v ∈ poissonOrderPartitionFinset k n`. -/
theorem exists_mem_poissonOrderPartitionFinset_sum_eq {k n r : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hr_low : (n + k - 1) / k ≤ r) (hr_high : r ≤ n) :
    ∃ v ∈ poissonOrderPartitionFinset k n, ∑ i : Fin k, v i = r := by
  have hr_pos : 0 < r := by
    have h1 : 1 ≤ (n + k - 1) / k := by
      rw [Nat.le_div_iff_mul_le hk]
      omega
    omega
  have hnk : n ≤ k * r := by
    have hmod := Nat.mod_lt (n + k - 1) hk
    have hdiv := Nat.div_add_mod (n + k - 1) k
    have hmul := Nat.mul_le_mul_left k hr_low
    omega
  exact exists_mem_poissonOrderPartitionFinset_sum_eq_aux hk hr_pos hr_high hnk

/-- At target weight `0`, the only weighted partition multiplicity vector is `0`. -/
@[simp]
theorem poissonOrderPartitionFinset_zero_right (k : ℕ) :
    poissonOrderPartitionFinset k 0 = {0} := by
  ext v
  simp only [mem_poissonOrderPartitionFinset, Finset.mem_singleton, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies, mul_eq_zero, Nat.succ_ne_zero, false_or]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

/-- With `0` allowed part sizes, `poissonOrderPartitionFinset 0 n` is empty for every `0 < n`. -/
theorem poissonOrderPartitionFinset_zero_left_of_pos {n : ℕ} (hn : 0 < n) :
    poissonOrderPartitionFinset 0 n = ∅ := by
  ext v
  simp [mem_poissonOrderPartitionFinset, hn.ne]

/-- At order `k = 1`, the unique weighted partition of `n` is the constant vector `fun _ ↦ n`. -/
theorem poissonOrderPartitionFinset_one_left (n : ℕ) :
    poissonOrderPartitionFinset 1 n = {fun _ ↦ n} := by
  ext v
  simp only [mem_poissonOrderPartitionFinset, Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul,
    Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ congrFun h 0⟩

/-- Parameterization of sums over `poissonOrderPartitionFinset 2 n` by the multiplicity `s` of
parts of size `2` (`0 ≤ s ≤ n / 2`), with `n - 2 * s` parts of size `1`. -/
theorem sum_poissonOrderPartitionFinset_two {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : (Fin 2 → ℕ) → M) :
    ∑ v ∈ poissonOrderPartitionFinset 2 n, f v =
      ∑ s ∈ Finset.range (n / 2 + 1), f ![n - 2 * s, s] := by
  symm
  refine Finset.sum_bij (fun s _ ↦ ![n - 2 * s, s]) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro s hs
    have hs_le : 2 * s ≤ n := by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hs
      omega
    rw [mem_poissonOrderPartitionFinset, Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, one_mul, Matrix.cons_val_zero, Fin.val_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · intro s₁ _ s₂ _ h
    simpa using congrFun h 1
  · intro v hv
    rw [mem_poissonOrderPartitionFinset, Fin.sum_univ_two] at hv
    simp only [Fin.val_zero, zero_add, one_mul, Fin.val_one] at hv
    refine ⟨v 1, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      omega
    · ext i
      fin_cases i
      · simp
        omega
      · simp

/-- Zero-extension of a multiplicity vector `v : Fin m → ℕ` to `Fin k → ℕ`, retaining coordinates
`i.1 < m` and padding coordinates `m ≤ i.1` with `0`. -/
def extendWeightedPart {m k : ℕ} (v : Fin m → ℕ) : Fin k → ℕ :=
  fun i ↦ if h : i.val < m then v ⟨i.val, h⟩ else 0

/-- Unfolding definition of `ProbabilityTheory.extendWeightedPart`. -/
theorem extendWeightedPart_def {m k : ℕ} (v : Fin m → ℕ) :
    extendWeightedPart (k := k) v = fun i ↦ if h : i.val < m then v ⟨i.val, h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem extendWeightedPart_apply_of_lt {m k : ℕ} (v : Fin m → ℕ) {i : Fin k} (hi : i.val < m) :
    extendWeightedPart v i = v ⟨i.val, hi⟩ := by
  simp [extendWeightedPart_def, hi]

@[simp, grind =]
theorem extendWeightedPart_apply_of_le {m k : ℕ} (v : Fin m → ℕ) {i : Fin k}
    (hi : m ≤ i.val) :
    extendWeightedPart v i = 0 := by
  have h : ¬ i.val < m := not_lt.mpr hi
  simp [extendWeightedPart_def, h]

private lemma sum_weighted_extendWeightedPart {m k : ℕ} (hmk : m ≤ k) (u : Fin m → ℕ) :
    ∑ i : Fin k, (i.val + 1) * extendWeightedPart (k := k) u i =
      ∑ j : Fin m, (j.val + 1) * u j := by
  let s : Finset (Fin k) := Finset.univ.image (Fin.castLE hmk)
  have hsub : ∑ i ∈ s, (i.val + 1) * extendWeightedPart (k := k) u i =
      ∑ i : Fin k, (i.val + 1) * extendWeightedPart (k := k) u i := by
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_
    have hge : m ≤ i.val := by
      by_contra hlt
      push Not at hlt
      exact his (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [extendWeightedPart_apply_of_le u hge, mul_zero]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.val_castLE, j.isLt]

/-- Stabilization of weighted partition sums for `n ≤ k`: summing `f` over
`poissonOrderPartitionFinset k n` coincides with summing `f ∘ extendWeightedPart` over
`poissonOrderPartitionFinset n n`. -/
theorem sum_poissonOrderPartitionFinset_of_le {M : Type*} [AddCommMonoid M] {n k : ℕ}
    (hnk : n ≤ k) (f : (Fin k → ℕ) → M) :
    ∑ v ∈ poissonOrderPartitionFinset k n, f v =
      ∑ u ∈ poissonOrderPartitionFinset n n, f (extendWeightedPart u) := by
  symm
  refine Finset.sum_bij (fun u _ ↦ extendWeightedPart u) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro u hu
    rw [mem_poissonOrderPartitionFinset, sum_weighted_extendWeightedPart hnk]
    exact (mem_poissonOrderPartitionFinset n n u).mp hu
  · intro u₁ _ u₂ _ h
    ext j
    have hj := congrFun h (Fin.castLE hnk j)
    simpa [Fin.val_castLE, j.isLt] using hj
  · intro v hv
    let u : Fin n → ℕ := fun j ↦ v (Fin.castLE hnk j)
    have hveq : extendWeightedPart (k := k) u = v := by
      ext i
      by_cases hi : i.val < n
      · simp [u, hi, Fin.castLE]
      · push Not at hi
        rw [extendWeightedPart_apply_of_le u hi,
          apply_eq_zero_of_mem_poissonOrderPartitionFinset hv (Nat.lt_succ_of_le hi)]
    refine ⟨u, ?_, hveq⟩
    rw [mem_poissonOrderPartitionFinset, ← sum_weighted_extendWeightedPart hnk, hveq]
    exact (mem_poissonOrderPartitionFinset k n v).mp hv

end WeightedPartitions

/-! ### Inhomogeneous weighted Poisson sum measure -/

section WeightedPoissonMeasure

private def weightedSumAddMonoidHom (k : ℕ) : (Fin k → ℕ) →+ ℕ where
  toFun v := ∑ i : Fin k, (i.val + 1) * v i
  map_zero' := by simp
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]

private lemma measurable_weightedSum (k : ℕ) :
    Measurable (fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.val + 1) * v i) :=
  Finset.univ.measurable_sum fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- For `r : Fin k → ℝ≥0`, `weightedPoissonMeasure r` is the probability distribution on `ℕ` of
`∑ i : Fin k, (i.val + 1) * N_i` for independent `N_i ~ Poisson(r i)`. -/
noncomputable def weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) : Measure ℕ :=
  (Measure.pi fun i : Fin k ↦ poissonMeasure (r i)).map (fun v ↦ ∑ i : Fin k, (i.val + 1) * v i)

/-- Unfolding definition of `ProbabilityTheory.weightedPoissonMeasure`. -/
theorem weightedPoissonMeasure_def {k : ℕ} (r : Fin k → ℝ≥0) :
    weightedPoissonMeasure r =
      (Measure.pi fun i : Fin k ↦ poissonMeasure (r i)).map
        (fun v ↦ ∑ i : Fin k, (i.val + 1) * v i) := by
  rfl

/-- `weightedPoissonMeasure r` is a probability measure on `ℕ` for every rate vector `r`. -/
instance isProbabilityMeasure_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) :
    IsProbabilityMeasure (weightedPoissonMeasure r) := by
  rw [weightedPoissonMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum k).aemeasurable).mpr
    inferInstance

private lemma pi_dirac_zero (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ Measure.dirac (0 : ℕ)) = Measure.dirac (0 : Fin k → ℕ) := by
  refine Measure.pi_eq (μ := fun _ : Fin k ↦ Measure.dirac (0 : ℕ)) fun s hs ↦ ?_
  classical
  by_cases h0 : ∀ i : Fin k, (0 : ℕ) ∈ s i
  · have hmem : (0 : Fin k → ℕ) ∈ Set.univ.pi s := fun i _ ↦ h0 i
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i), Pi.one_apply]
  · push Not at h0
    obtain ⟨i₀, hi₀⟩ := h0
    have hnmem : (0 : Fin k → ℕ) ∉ Set.univ.pi s := fun hm ↦ hi₀ (hm i₀ (Set.mem_univ i₀))
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hnmem]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

/-- At the zero rate vector `0 : Fin k → ℝ≥0`, `weightedPoissonMeasure 0` reduces to the Dirac
point mass at `0`. -/
@[simp]
theorem weightedPoissonMeasure_zero (k : ℕ) :
    weightedPoissonMeasure (0 : Fin k → ℝ≥0) = Measure.dirac 0 := by
  rw [weightedPoissonMeasure_def]
  simp only [Pi.zero_apply, TauCeti.Probability.poissonMeasure_zero, pi_dirac_zero]
  rw [Measure.map_dirac' (measurable_weightedSum k)]
  simp

/-- Exact singleton probability mass formula for `weightedPoissonMeasure r` at `n : ℕ` as a sum
over `poissonOrderPartitionFinset k n`. -/
theorem weightedPoissonMeasure_real_singleton {k : ℕ} (r : Fin k → ℝ≥0) (n : ℕ) :
    (weightedPoissonMeasure r).real {n} =
      Real.exp (- ∑ i : Fin k, (r i : ℝ)) *
        ∑ v ∈ poissonOrderPartitionFinset k n, ∏ i : Fin k, (r i : ℝ) ^ v i / ((v i)! : ℝ) := by
  let μ : Measure (Fin k → ℕ) := Measure.pi fun i : Fin k ↦ poissonMeasure (r i)
  have hpre : ((fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.val + 1) * v i) ⁻¹' {n}) =
      (poissonOrderPartitionFinset k n : Set (Fin k → ℕ)) := by
    ext v
    simp [mem_poissonOrderPartitionFinset]
  rw [weightedPoissonMeasure_def,
    map_measureReal_apply (measurable_weightedSum k) (measurableSet_singleton n),
    hpre, ← sum_measureReal_singleton (poissonOrderPartitionFinset k n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsing : μ.real {v} = ∏ i : Fin k, (poissonMeasure (r i)).real {v i} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [hsing]
  simp_rw [poissonMeasure_real_singleton, mul_div_assoc]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Convolution of two weighted Poisson measures of the same order `k` adds their rate vectors
coordinatewise. -/
theorem weightedPoissonMeasure_conv {k : ℕ} (r s : Fin k → ℝ≥0) :
    weightedPoissonMeasure r ∗ weightedPoissonMeasure s = weightedPoissonMeasure (r + s) := by
  have hcoe : (fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.val + 1) * v i) =
      ⇑(weightedSumAddMonoidHom k) := rfl
  rw [weightedPoissonMeasure_def, weightedPoissonMeasure_def, weightedPoissonMeasure_def, hcoe,
    ← Measure.map_conv_addMonoidHom (weightedSumAddMonoidHom k) (measurable_weightedSum k),
    TauCeti.Probability.pi_poissonMeasure_conv_pi_poissonMeasure]
  rfl

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    Integrable (fun m : ℕ ↦ z ^ m) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_pow] using
    (TauCeti.Probability.hasSum_pow_poissonMeasure r |z|).summable

/-- Every monomial `m ↦ t ^ m` (`t : ℝ`) is integrable under `weightedPoissonMeasure r`. -/
theorem integrable_pow_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) (t : ℝ) :
    Integrable (fun m : ℕ ↦ t ^ m) (weightedPoissonMeasure r) := by
  rw [weightedPoissonMeasure_def,
    integrable_map_measure (by fun_prop) (measurable_weightedSum k).aemeasurable]
  have hprod : ((fun m : ℕ ↦ t ^ m) ∘ fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.val + 1) * v i) =
      fun v : Fin k → ℕ ↦ ∏ i : Fin k, (t ^ (i.val + 1)) ^ v i := by
    ext v
    simp only [Function.comp_apply, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  exact Integrable.fintype_prod fun i ↦ integrable_pow_poissonMeasure (r i) (t ^ (i.val + 1))

/-- Every real exponential `m ↦ exp (t * m)` (`t : ℝ`) is integrable under
`weightedPoissonMeasure r`. -/
theorem integrable_exp_mul_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) (t : ℝ) :
    Integrable (fun m : ℕ ↦ Real.exp (t * (m : ℝ))) (weightedPoissonMeasure r) := by
  have hexp : (fun m : ℕ ↦ Real.exp (t * (m : ℝ))) = fun m : ℕ ↦ (Real.exp t) ^ m := by
    ext m
    rw [mul_comm t, Real.exp_natCast_mul]
  rw [hexp]
  exact integrable_pow_weightedPoissonMeasure r (Real.exp t)

/-- Probability-generating function of `weightedPoissonMeasure r` on all of `ℝ`:
`pgf id (weightedPoissonMeasure r) t = exp (∑ i : Fin k, r i * (t ^ (i.val + 1) - 1))`. -/
theorem pgf_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) (t : ℝ) :
    TauCeti.Probability.pgf id (weightedPoissonMeasure r) t =
      Real.exp (∑ i : Fin k, (r i : ℝ) * (t ^ (i.val + 1) - 1)) := by
  rw [TauCeti.Probability.pgf_def, weightedPoissonMeasure_def]
  simp only [id_eq]
  rw [integral_map (measurable_weightedSum k).aemeasurable (by fun_prop)]
  have hprod : (fun v : Fin k → ℕ ↦ t ^ (∑ i : Fin k, (i.val + 1) * v i)) =
      fun v : Fin k → ℕ ↦ ∏ i : Fin k, (t ^ (i.val + 1)) ^ v i := by
    ext v
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [hprod, integral_fintype_prod_eq_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [TauCeti.Probability.pgf_def, id_eq] using
    TauCeti.Probability.pgf_poissonMeasure (r i) (t ^ (i.val + 1))

/-- The `n`-th falling-factorial moment of `weightedPoissonMeasure r` equals the `n`-th derivative
of its probability-generating function evaluated at `1`. -/
theorem factorialMoment_weightedPoissonMeasure_eq_iteratedDeriv_pgf_one {k : ℕ}
    (r : Fin k → ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (weightedPoissonMeasure r) =
      iteratedDeriv n (TauCeti.Probability.pgf id (weightedPoissonMeasure r)) 1 := by
  rw [factorialMoment_natCast]
  exact (TauCeti.Probability.iteratedDeriv_pgf_one zero_lt_one
    (integrable_exp_mul_weightedPoissonMeasure r 1) n).symm

/-- Mean of `weightedPoissonMeasure r`:
`∫ m : ℕ, (m : ℝ) ∂weightedPoissonMeasure r = ∑ i : Fin k, (i.val + 1) * r i`. -/
theorem integral_natCast_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) :
    ∫ m : ℕ, (m : ℝ) ∂weightedPoissonMeasure r =
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℝ) * (r i : ℝ) := by
  let μ : Measure (Fin k → ℕ) := Measure.pi fun i : Fin k ↦ poissonMeasure (r i)
  rw [weightedPoissonMeasure_def,
    integral_map (measurable_weightedSum k).aemeasurable (by fun_prop)]
  simp_rw [Nat.cast_sum, Nat.cast_mul]
  have hint (i : Fin k) :
      Integrable (fun v : Fin k → ℕ ↦ ((i.val + 1 : ℕ) : ℝ) * (v i : ℝ)) μ := by
    have h1 : Integrable (fun m : ℕ ↦ (m : ℝ)) (poissonMeasure (r i)) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r i) 1
    exact (integrable_comp_eval (μ := fun i ↦ poissonMeasure (r i)) h1).const_mul _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul,
    integral_comp_eval (μ := fun i ↦ poissonMeasure (r i))
      (f := fun m : ℕ ↦ (m : ℝ)) (by fun_prop),
    TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Variance of `weightedPoissonMeasure r`:
`variance (fun m : ℕ ↦ (m : ℝ)) (weightedPoissonMeasure r) = ∑ i : Fin k, (i.val + 1) ^ 2 * r i`. -/
theorem variance_natCast_weightedPoissonMeasure {k : ℕ} (r : Fin k → ℝ≥0) :
    variance (fun m : ℕ ↦ (m : ℝ)) (weightedPoissonMeasure r) =
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℝ) ^ 2 * (r i : ℝ) := by
  rw [weightedPoissonMeasure_def,
    variance_map (by fun_prop) (measurable_weightedSum k).aemeasurable]
  have hcomp : ((fun m : ℕ ↦ (m : ℝ)) ∘ fun v : Fin k → ℕ ↦ ∑ i : Fin k, (i.val + 1) * v i) =
      ∑ i : Fin k, fun v : Fin k → ℕ ↦ ((i.val + 1 : ℕ) : ℝ) * (v i : ℝ) := by
    ext v
    simp [Nat.cast_sum, Nat.cast_mul]
  have hLp (i : Fin k) :
      MemLp (fun m : ℕ ↦ ((i.val + 1 : ℕ) : ℝ) * (m : ℝ)) 2 (poissonMeasure (r i)) := by
    have hcast : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (poissonMeasure (r i)) := by
      have hid := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r i) 2
      simpa only [Function.comp_def, id_eq, ENNReal.coe_ofNat] using
        (memLp_map_measure_iff (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).mp hid
    exact hcast.const_mul ((i.val + 1 : ℕ) : ℝ)
  rw [hcomp, variance_sum_pi hLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_const_mul, TauCeti.Probability.variance_natCast_poissonMeasure]

end WeightedPoissonMeasure

/-! ### Homogeneous specialization and moment/overdispersion API for `poissonOrderMeasure` -/

section PoissonOrderBridge

private lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∑ i : Fin k, g (i.val + 1) = ∑ j ∈ Finset.Icc 1 k, g j := by
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ i.val + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i _
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_pos i.val, Nat.succ_le_of_lt i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega

/-- The Poisson distribution of order `k` (`poissonOrderMeasure k r`) coincides with the
homogeneous weighted Poisson sum law `weightedPoissonMeasure (fun _ : Fin k ↦ r)`. -/
theorem poissonOrderMeasure_eq_weightedPoissonMeasure (k : ℕ) (r : ℝ≥0) :
    poissonOrderMeasure k r = weightedPoissonMeasure (fun _ : Fin k ↦ r) := by
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun t _ ↦ ?_
  rw [pgf_poissonOrderMeasure, pgf_weightedPoissonMeasure, ← Finset.mul_sum,
    sum_fin_succ_eq_sum_Icc (g := fun j : ℕ ↦ t ^ j - 1)]

/-- Every monomial `m ↦ t ^ m` (`t : ℝ`) is integrable under `poissonOrderMeasure k r`. -/
theorem integrable_pow_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    Integrable (fun m : ℕ ↦ t ^ m) (poissonOrderMeasure k r) := by
  rw [poissonOrderMeasure_eq_weightedPoissonMeasure]
  exact integrable_pow_weightedPoissonMeasure _ t

/-- Every real exponential `m ↦ exp (t * m)` (`t : ℝ`) is integrable under
`poissonOrderMeasure k r`. -/
theorem integrable_exp_mul_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    Integrable (fun m : ℕ ↦ Real.exp (t * (m : ℝ))) (poissonOrderMeasure k r) := by
  rw [poissonOrderMeasure_eq_weightedPoissonMeasure]
  exact integrable_exp_mul_weightedPoissonMeasure _ t

/-- Factored probability-generating function of `poissonOrderMeasure k r` on all of `ℝ`:
`pgf id (poissonOrderMeasure k r) t = exp (-k * r) * exp (r * ∑ j ∈ Icc 1 k, t ^ j)`. -/
theorem pgf_poissonOrderMeasure_eq_exp_mul_exp (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderMeasure k r) t =
      Real.exp (- (k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j) := by
  rw [pgf_poissonOrderMeasure, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one]
  ring

/-- The `n`-th falling-factorial moment of `poissonOrderMeasure k r` equals the `n`-th derivative
of its probability-generating function evaluated at `1`. -/
theorem factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_pgf_one (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      iteratedDeriv n (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) 1 := by
  rw [poissonOrderMeasure_eq_weightedPoissonMeasure]
  exact factorialMoment_weightedPoissonMeasure_eq_iteratedDeriv_pgf_one _ n

/-- Expectation of `poissonOrderMeasure k r` expressed as `(∑ j ∈ Icc 1 k, j) * r`. -/
theorem integral_natCast_poissonOrderMeasure_eq_sum (k : ℕ) (r : ℝ≥0) :
    ∫ m : ℕ, (m : ℝ) ∂poissonOrderMeasure k r =
      (∑ j ∈ Finset.Icc 1 k, (j : ℝ)) * (r : ℝ) := by
  rw [poissonOrderMeasure_eq_weightedPoissonMeasure, integral_natCast_weightedPoissonMeasure,
    ← Finset.sum_mul, sum_fin_succ_eq_sum_Icc]

/-- Variance of `poissonOrderMeasure k r` expressed as `(∑ j ∈ Icc 1 k, j ^ 2) * r`. -/
theorem variance_natCast_poissonOrderMeasure_eq_sum (k : ℕ) (r : ℝ≥0) :
    variance (fun m : ℕ ↦ (m : ℝ)) (poissonOrderMeasure k r) =
      (∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2) * (r : ℝ) := by
  rw [poissonOrderMeasure_eq_weightedPoissonMeasure, variance_natCast_weightedPoissonMeasure,
    ← Finset.sum_mul, sum_fin_succ_eq_sum_Icc (g := fun j : ℕ ↦ (j : ℝ) ^ 2)]

private lemma sum_Icc_sq_cast_eq (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 = (k * (k + 1) * (2 * k + 1) : ℝ) / 6 := by
  rw [← sum_fin_succ_eq_sum_Icc (g := fun j : ℕ ↦ (j : ℝ) ^ 2)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    push_cast
    ring

/-- Closed-form variance of `poissonOrderMeasure k r`:
`variance (fun m : ℕ ↦ (m : ℝ)) (poissonOrderMeasure k r) = k * (k + 1) * (2 * k + 1) / 6 * r`. -/
@[simp]
theorem variance_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    variance (fun m : ℕ ↦ (m : ℝ)) (poissonOrderMeasure k r) =
      (k * (k + 1) * (2 * k + 1) : ℝ) / 6 * (r : ℝ) := by
  rw [variance_natCast_poissonOrderMeasure_eq_sum, sum_Icc_sq_cast_eq]

/-- Strict overdispersion of the Poisson distribution of order `k`: for every `2 ≤ k` and `0 < r`,
its variance strictly exceeds its expectation. -/
theorem integral_lt_variance_poissonOrderMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {r : ℝ≥0} (hr : 0 < r) :
    ∫ m : ℕ, (m : ℝ) ∂poissonOrderMeasure k r <
      variance (fun m : ℕ ↦ (m : ℝ)) (poissonOrderMeasure k r) := by
  rw [integral_natCast_poissonOrderMeasure_eq_div, variance_natCast_poissonOrderMeasure]
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk1 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  exact mul_lt_mul_of_pos_right (by nlinarith) hr'

/-- For every `2 ≤ k` and `0 < r`, `poissonOrderMeasure k r` is strictly separated from the entire
standard univariate Poisson family `poissonMeasure μ` (`μ : ℝ≥0`). -/
theorem poissonOrderMeasure_ne_poissonMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {r : ℝ≥0} (hr : 0 < r) (μ : ℝ≥0) :
    poissonOrderMeasure k r ≠ poissonMeasure μ := by
  intro h
  have hlt := integral_lt_variance_poissonOrderMeasure_of_two_le hk hr
  rw [h, TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] at hlt
  exact lt_irrefl _ hlt

end PoissonOrderBridge

end ProbabilityTheory
