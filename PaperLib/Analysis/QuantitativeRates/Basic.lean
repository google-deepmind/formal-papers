module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.PSeries

/-!
# Quantitative Convergence Rates, Cauchy Moduli, and Rates of Divergence

This module develops basic quantitative notions used in proof mining and quantitative nonlinear
analysis over `Mathlib`:

- Sequence combinators `funPlus` ($\tilde{g}(n) = n + g(n)$) and `maxPrefix`
  ($g^+(n) = \max_{0 \le i \le n} g(i)$), with monotonicity and prefix bounds.
- Cauchy moduli (`IsCauchyModulus`), rates of convergence (`IsRateOfConvergence`), series Cauchy
  moduli (`IsSeriesCauchyModulus`), and rates of divergence (`IsRateOfDivergence`), together with
  bridges to `CauchySeq`, `Filter.Tendsto`, and `Summable`.
- Stability of rates of divergence under tail shifts (`IsRateOfDivergence.shift`,
  `IsRateOfDivergence.shift_of_mem_Icc`), positive scaling (`IsRateOfDivergence.const_mul`), and
  pointwise addition (`IsRateOfDivergence.add`), as well as linear-combination moduli for Cauchy
  sequences, convergent sequences, and series (`isCauchyModulus_linearComb`,
  `isRateOfConvergence_linearComb`, `isSeriesCauchyModulus_linearComb`).
- Asymptotic regularity (`IsAsymptoticallyRegular`) and rates of asymptotic regularity
  (`IsRateOfAsymptoticRegularity`).
- Concrete positive and sharpness witnesses (`isRateOfDivergence_harmonic_pow_four`,
  `isRateOfDivergence_const_pos`, `not_isRateOfDivergence_geom_half`,
  `isRateOfConvergence_inv_succ`).

## Main declarations

- `funPlus`, `maxPrefix`
- `IsCauchyModulus`, `IsRateOfConvergence`, `IsSeriesCauchyModulus`, `IsRateOfDivergence`,
  `IsAsymptoticallyRegular`, `IsRateOfAsymptoticRegularity`
- `cauchySeq_of_isCauchyModulus`, `tendsto_of_isRateOfConvergence`,
  `isCauchyModulus_of_isRateOfConvergence`, `sum_Icc_le_of_isSeriesCauchyModulus`,
  `summable_of_isSeriesCauchyModulus`
- `IsRateOfDivergence.sub_one_le`, `IsRateOfDivergence.shift`,
  `IsRateOfDivergence.shift_of_mem_Icc`, `IsRateOfDivergence.const_mul`,
  `IsRateOfDivergence.add`, `tendsto_sum_atTop_of_isRateOfDivergence`
- `isCauchyModulus_linearComb`, `isRateOfConvergence_linearComb`,
  `isSeriesCauchyModulus_linearComb`
- `isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity`
- `isRateOfDivergence_harmonic_pow_four`, `isRateOfDivergence_const_pos`,
  `not_isRateOfDivergence_geom_half`, `isRateOfConvergence_inv_succ`

## References

* Paulo Firmino, Laurentiu Leustean, *Quantitative results on a generalized viscosity
  approximation method*, arXiv:2512.09968 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology

section Combinators

/-- Shift-addition combinator $\tilde{g}(n) = n + g(n)$ for a function $g : \mathbb{N} \to
\mathbb{N}$. -/
def funPlus (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + g n

/-- Definitional equality for `funPlus`. -/
theorem funPlus_def (g : ℕ → ℕ) : funPlus g = fun n ↦ n + g n :=
  rfl

/-- Evaluation formula for `funPlus`. -/
@[simp, grind =]
theorem funPlus_apply (g : ℕ → ℕ) (n : ℕ) : funPlus g n = n + g n :=
  rfl

/-- Every index $n$ satisfies $n \le \tilde{g}(n)$. -/
theorem le_funPlus (g : ℕ → ℕ) (n : ℕ) : n ≤ funPlus g n :=
  Nat.le_add_right n (g n)

/-- If $g$ is monotone, then $\tilde{g}$ is strictly monotone. -/
theorem funPlus_strictMono {g : ℕ → ℕ} (hg : Monotone g) : StrictMono (funPlus g) :=
  fun _ _ hmn ↦ Nat.add_lt_add_of_lt_of_le hmn (hg hmn.le)

/-- Prefix-maximum majorant $g^+(n) = \max \{ g(i) \mid 0 \le i \le n \}$ of
$g : \mathbb{N} \to \mathbb{N}$. -/
def maxPrefix (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup g

/-- Definitional equality for `maxPrefix`. -/
theorem maxPrefix_def (g : ℕ → ℕ) (n : ℕ) :
    maxPrefix g n = (Finset.range (n + 1)).sup g :=
  rfl

/-- At `n = 0`, `maxPrefix g 0 = g 0`. -/
@[simp, grind =]
theorem maxPrefix_zero (g : ℕ → ℕ) : maxPrefix g 0 = g 0 := by
  simp [maxPrefix]

/-- For every $i \le n$, $g(i) \le g^+(n)$. -/
theorem le_maxPrefix (g : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) : g i ≤ maxPrefix g n :=
  Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Every $n \in \mathbb{N}$ satisfies $g(n) \le g^+(n)$. -/
theorem self_le_maxPrefix (g : ℕ → ℕ) (n : ℕ) : g n ≤ maxPrefix g n :=
  le_maxPrefix g le_rfl

/-- The prefix maximum $g^+$ is monotone on $\mathbb{N}$. -/
theorem maxPrefix_mono (g : ℕ → ℕ) : Monotone (maxPrefix g) := fun _ _ hmn ↦
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))

/-- Recursive formula `maxPrefix g (n + 1) = max (maxPrefix g n) (g (n + 1))`. -/
@[simp]
theorem maxPrefix_succ (g : ℕ → ℕ) (n : ℕ) :
    maxPrefix g (n + 1) = max (maxPrefix g n) (g (n + 1)) := by
  simp [maxPrefix, Finset.range_add_one, Finset.sup_insert, max_comm]

/-- If `g` is already monotone, then `maxPrefix g = g`. -/
theorem maxPrefix_eq_self_of_mono {g : ℕ → ℕ} (hg : Monotone g) : maxPrefix g = g := by
  ext n
  refine le_antisymm ?_ (self_le_maxPrefix g n)
  exact Finset.sup_le fun i hi ↦ hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Idempotence of `maxPrefix`: `(g^+)^+ = g^+`. -/
@[simp]
theorem maxPrefix_maxPrefix (g : ℕ → ℕ) : maxPrefix (maxPrefix g) = maxPrefix g :=
  maxPrefix_eq_self_of_mono (maxPrefix_mono g)

end Combinators

section QuantitativeDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a *Cauchy modulus* of $(x_n)_{n \in
\mathbb{N}}$ in a pseudometric space $X$ if $d(x_{n+p}, x_n) \le (k + 1)^{-1}$ for all
$k, n, p \in \mathbb{N}$ with $n \ge \varphi(k)$. -/
def IsCauchyModulus (x : ℕ → X) (φ : ℕ → ℕ) : Prop :=
  ∀ k n p : ℕ, φ k ≤ n → dist (x (n + p)) (x n) ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsCauchyModulus`. -/
theorem isCauchyModulus_def (x : ℕ → X) (φ : ℕ → ℕ) :
    IsCauchyModulus x φ =
      (∀ k n p : ℕ, φ k ≤ n → dist (x (n + p)) (x n) ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsCauchyModulus`. -/
@[simp, grind =]
theorem isCauchyModulus_iff {x : ℕ → X} {φ : ℕ → ℕ} :
    IsCauchyModulus x φ ↔ ∀ k n p : ℕ, φ k ≤ n → dist (x (n + p)) (x n) ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Any sequence admitting a Cauchy modulus is Cauchy. -/
theorem cauchySeq_of_isCauchyModulus {x : ℕ → X} {φ : ℕ → ℕ} (hφ : IsCauchyModulus x φ) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨φ k, fun m hm n hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact (hφ k n p hn).trans_lt hk
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [dist_comm]
    exact (hφ k m p hm).trans_lt hk

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a *rate of convergence* of $(x_n)_{n \in
\mathbb{N}}$ to $l \in X$ if $d(x_n, l) \le (k + 1)^{-1}$ for all $k, n \in \mathbb{N}$ with
$n \ge \varphi(k)$. -/
def IsRateOfConvergence (x : ℕ → X) (l : X) (φ : ℕ → ℕ) : Prop :=
  ∀ k n : ℕ, φ k ≤ n → dist (x n) l ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsRateOfConvergence`. -/
theorem isRateOfConvergence_def (x : ℕ → X) (l : X) (φ : ℕ → ℕ) :
    IsRateOfConvergence x l φ =
      (∀ k n : ℕ, φ k ≤ n → dist (x n) l ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsRateOfConvergence`. -/
@[simp, grind =]
theorem isRateOfConvergence_iff {x : ℕ → X} {l : X} {φ : ℕ → ℕ} :
    IsRateOfConvergence x l φ ↔ ∀ k n : ℕ, φ k ≤ n → dist (x n) l ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Any sequence with a rate of convergence to $l$ converges to $l$. -/
theorem tendsto_of_isRateOfConvergence {x : ℕ → X} {l : X} {φ : ℕ → ℕ}
    (hφ : IsRateOfConvergence x l φ) : Tendsto x atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact ⟨φ k, fun n hn ↦ (hφ k n hn).trans_lt hk⟩

/-- If $\varphi$ is a rate of convergence of $(x_n)$ to $l$, then $\varphi^*(k) = \varphi(2k + 1)$
is a Cauchy modulus of $(x_n)$. -/
theorem isCauchyModulus_of_isRateOfConvergence {x : ℕ → X} {l : X} {φ : ℕ → ℕ}
    (hφ : IsRateOfConvergence x l φ) : IsCauchyModulus x (fun k ↦ φ (2 * k + 1)) := by
  intro k n p hn
  have h1 : dist (x (n + p)) l ≤ 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) :=
    hφ (2 * k + 1) (n + p) (hn.trans (Nat.le_add_right n p))
  have h2 : dist (x n) l ≤ 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) := hφ (2 * k + 1) n hn
  have htri : dist (x (n + p)) (x n) ≤ dist (x (n + p)) l + dist (x n) l := by
    simpa only [dist_comm l (x n)] using dist_triangle (x (n + p)) l (x n)
  calc dist (x (n + p)) (x n)
      ≤ 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) + 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) := by linarith
    _ = 1 / ((k : ℝ) + 1) := by push_cast; field_simp; ring

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in a pseudometric space is *asymptotically regular* if
$d(x_n, x_{n+1}) \to 0$ as $n \to \infty$. -/
def IsAsymptoticallyRegular (x : ℕ → X) : Prop :=
  Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0)

/-- Definitional equality for `IsAsymptoticallyRegular`. -/
theorem isAsymptoticallyRegular_def (x : ℕ → X) :
    IsAsymptoticallyRegular x = Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) :=
  rfl

/-- Characterization of `IsAsymptoticallyRegular`. -/
@[simp, grind =]
theorem isAsymptoticallyRegular_iff {x : ℕ → X} :
    IsAsymptoticallyRegular x ↔ Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (𝓝 0) :=
  Iff.rfl

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a *rate of asymptotic regularity* of $(x_n)$
if $\varphi$ is a rate of convergence of $(d(x_n, x_{n+1}))$ to $0$. -/
def IsRateOfAsymptoticRegularity (x : ℕ → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (x n) (x (n + 1))) 0 φ

/-- Definitional equality for `IsRateOfAsymptoticRegularity`. -/
theorem isRateOfAsymptoticRegularity_def (x : ℕ → X) (φ : ℕ → ℕ) :
    IsRateOfAsymptoticRegularity x φ =
      IsRateOfConvergence (fun n ↦ dist (x n) (x (n + 1))) 0 φ :=
  rfl

/-- Pointwise characterization of `IsRateOfAsymptoticRegularity`. -/
@[simp, grind =]
theorem isRateOfAsymptoticRegularity_iff {x : ℕ → X} {φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularity x φ ↔
      ∀ k n : ℕ, φ k ≤ n → dist (x n) (x (n + 1)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfAsymptoticRegularity, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]

/-- Any sequence admitting a rate of asymptotic regularity is asymptotically regular. -/
theorem isAsymptoticallyRegular_of_isRateOfAsymptoticRegularity {x : ℕ → X} {φ : ℕ → ℕ}
    (hφ : IsRateOfAsymptoticRegularity x φ) : IsAsymptoticallyRegular x :=
  tendsto_of_isRateOfConvergence hφ

end QuantitativeDefs

section SeriesAndDivergence

/-- A mapping $\varphi : \mathbb{N} \to \mathbb{N}$ is a *Cauchy modulus* of the series
$\sum_{n=0}^\infty a_n$ if it is a Cauchy modulus of the partial sums
$\tilde{a}_n = \sum_{i=0}^n a_i$. -/
def IsSeriesCauchyModulus (a : ℕ → ℝ) (φ : ℕ → ℕ) : Prop :=
  IsCauchyModulus (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) φ

/-- Definitional equality for `IsSeriesCauchyModulus`. -/
theorem isSeriesCauchyModulus_def (a : ℕ → ℝ) (φ : ℕ → ℕ) :
    IsSeriesCauchyModulus a φ =
      IsCauchyModulus (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i) φ :=
  rfl

/-- Characterization of `IsSeriesCauchyModulus`. -/
@[simp, grind =]
theorem isSeriesCauchyModulus_iff {a : ℕ → ℝ} {φ : ℕ → ℕ} :
    IsSeriesCauchyModulus a φ ↔
      ∀ k n p : ℕ, φ k ≤ n →
        |∑ i ∈ Finset.range (n + p + 1), a i - ∑ i ∈ Finset.range (n + 1), a i| ≤
          1 / ((k : ℝ) + 1) := by
  simp only [IsSeriesCauchyModulus, isCauchyModulus_iff, Real.dist_eq]

private lemma sum_range_succ_sub_range_succ (a : ℕ → ℝ) (n p : ℕ) :
    ∑ i ∈ Finset.range (n + p + 1), a i - ∑ i ∈ Finset.range (n + 1), a i =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), a i := by
  have hsplit : ∑ i ∈ Finset.range (n + p + 1), a i =
      ∑ i ∈ Finset.range (n + 1), a i + ∑ i ∈ Finset.Ico (n + 1) (n + p + 1), a i := by
    rw [Finset.sum_range_add_sum_Ico a (by omega : n + 1 ≤ n + p + 1)]
  rw [hsplit, add_sub_cancel_left]
  congr 1

/-- For nonnegative terms $a_i \ge 0$, a series Cauchy modulus bounds every tail block
$\sum_{i=n+1}^{n+p} a_i \le (k + 1)^{-1}$ for $n \ge \varphi(k)$. -/
theorem sum_Icc_le_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {φ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) {k n : ℕ} (hn : φ k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), a i ≤ 1 / ((k : ℝ) + 1) := by
  have h := (isSeriesCauchyModulus_iff.mp hφ) k n p hn
  rw [sum_range_succ_sub_range_succ, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ ha i)] at h
  exact h

/-- A nonnegative series admitting a Cauchy modulus is summable. -/
theorem summable_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {φ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) : Summable a := by
  refine summable_of_sum_range_le ha (c := ∑ i ∈ Finset.range (φ 0 + 1), a i + 1) fun n ↦ ?_
  rcases le_or_gt n (φ 0 + 1) with hn | hn
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun i _ _ ↦ ha i).trans
      (le_add_of_nonneg_right zero_le_one)
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (by omega : φ 0 + 1 ≤ n)
    have hsub : n = φ 0 + p + 1 := by omega
    rw [hsub]
    have hsplit := Finset.sum_range_add_sum_Ico a (by omega : φ 0 + 1 ≤ φ 0 + p + 1)
    have htail := sum_Icc_le_of_isSeriesCauchyModulus ha hφ (k := 0) (n := φ 0) le_rfl p
    have hico : Finset.Ico (φ 0 + 1) (φ 0 + p + 1) = Finset.Icc (φ 0 + 1) (φ 0 + p) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hico] at hsplit
    norm_num at htail
    linarith

/-- A mapping $\theta : \mathbb{N} \to \mathbb{N}$ is a *rate of divergence* of
$\sum_{n=0}^\infty a_n$ if $\sum_{i=0}^{\theta(n)} a_i \ge n$ for all $n \in \mathbb{N}$. -/
def IsRateOfDivergence (a : ℕ → ℝ) (θ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (θ n + 1), a i

/-- Definitional equality for `IsRateOfDivergence`. -/
theorem isRateOfDivergence_def (a : ℕ → ℝ) (θ : ℕ → ℕ) :
    IsRateOfDivergence a θ = (∀ n : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (θ n + 1), a i) :=
  rfl

/-- Characterization of `IsRateOfDivergence`. -/
@[simp, grind =]
theorem isRateOfDivergence_iff {a : ℕ → ℝ} {θ : ℕ → ℕ} :
    IsRateOfDivergence a θ ↔ ∀ n : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (θ n + 1), a i :=
  Iff.rfl

/-- If $a_i \ge 0$ and $\theta$ is a rate of divergence of $\sum a_n$, then $\theta^+$ is also a
rate of divergence of $\sum a_n$. -/
theorem IsRateOfDivergence.maxPrefix {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {θ : ℕ → ℕ}
    (hθ : IsRateOfDivergence a θ) : IsRateOfDivergence a (_root_.maxPrefix θ) := fun n ↦
  (hθ n).trans <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (self_le_maxPrefix θ n) 1))
    fun i _ _ ↦ ha i

/-- If $a_i \ge 0$ and $\sum a_n$ admits a rate of divergence $\theta$, then the partial sums
$\sum_{i=0}^{n-1} a_i$ tend to $+\infty$. -/
theorem tendsto_sum_atTop_of_isRateOfDivergence {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {θ : ℕ → ℕ}
    (hθ : IsRateOfDivergence a θ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  refine ⟨θ K + 1, fun n hn ↦ ?_⟩
  exact hK.trans ((hθ K).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    fun i _ _ ↦ ha i))

/-- If $a_n \in [0, 1]$ for all $n \in \mathbb{N}$ and $\theta$ is a rate of divergence of
$\sum a_n$, then $\theta(n) \ge n - 1$ for all $n \in \mathbb{N}$. -/
theorem IsRateOfDivergence.sub_one_le {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) (n : ℕ) : n - 1 ≤ θ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_contra! hlt
    have hle : θ n + 1 ≤ n - 1 := hlt
    have hsum_le : ∑ i ∈ Finset.range (θ n + 1), a i ≤ (θ n : ℝ) + 1 := by
      calc ∑ i ∈ Finset.range (θ n + 1), a i
          ≤ ∑ _i ∈ Finset.range (θ n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (ha i).2
        _ = (θ n : ℝ) + 1 := by simp
    have hcast : (θ n : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
    linarith [hθ n]

/-- Shifting a divergent nonnegative series by $N$ preserves divergence with rate
$\theta^*(n) = \theta(n + \lceil \sum_{i=0}^{N-1} a_i \rceil) - N$. -/
theorem IsRateOfDivergence.shift {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {θ : ℕ → ℕ}
    (hθ : IsRateOfDivergence a θ) (N : ℕ) :
    IsRateOfDivergence (fun n ↦ a (n + N))
      (fun n ↦ θ (n + Nat.ceil (∑ i ∈ Finset.range N, a i)) - N) := by
  intro n
  set A : ℝ := ∑ i ∈ Finset.range N, a i
  set M : ℕ := θ (n + Nat.ceil A)
  have hsum_shift : ∑ i ∈ Finset.range (M - N + 1), a (i + N) =
      ∑ j ∈ Finset.Ico N (M - N + 1 + N), a j := by
    refine Finset.sum_bij (fun i _ ↦ i + N) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨j - N, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hsum_shift]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero]
    exact Finset.sum_nonneg fun j _ ↦ ha j
  · have hM_ge : N ≤ M := by
      by_contra! hM_lt
      have hM1 : M + 1 ≤ N := hM_lt
      have hsub : ∑ i ∈ Finset.range (M + 1), a i ≤ A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM1) fun i _ _ ↦ ha i
      have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hθM := hθ (n + Nat.ceil A)
      rw [Nat.cast_add] at hθM
      linarith
    have hsplit : ∑ i ∈ Finset.range (M + 1), a i =
        A + ∑ j ∈ Finset.Ico N (M + 1), a j :=
      (Finset.sum_range_add_sum_Ico a (by omega : N ≤ M + 1)).symm
    have hIco : Finset.Ico N (M + 1) ⊆ Finset.Ico N (M - N + 1 + N) := by
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    have hsub_le : ∑ j ∈ Finset.Ico N (M + 1), a j ≤
        ∑ j ∈ Finset.Ico N (M - N + 1 + N), a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hIco fun i _ _ ↦ ha i
    have hθM := hθ (n + Nat.ceil A)
    have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    rw [Nat.cast_add] at hθM
    linarith

/-- For a divergent series with terms in $[0, 1]$, the shifted series admits the
simplified rate of divergence $n \mapsto \theta^+(n + N) - N$. -/
theorem IsRateOfDivergence.shift_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) (N : ℕ) :
    IsRateOfDivergence (fun n ↦ a (n + N)) (fun n ↦ _root_.maxPrefix θ (n + N) - N) := by
  intro n
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (ha i).1
  have hshift := hθ.shift ha0 N n
  have hA_le : ∑ i ∈ Finset.range N, a i ≤ (N : ℝ) := by
    calc ∑ i ∈ Finset.range N, a i ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (ha i).2
      _ = (N : ℝ) := by simp
  have hceil_le : Nat.ceil (∑ i ∈ Finset.range N, a i) ≤ N := Nat.ceil_le.mpr hA_le
  have hθ_le : θ (n + Nat.ceil (∑ i ∈ Finset.range N, a i)) ≤ _root_.maxPrefix θ (n + N) :=
    le_maxPrefix θ (Nat.add_le_add_left hceil_le n)
  exact hshift.trans <| Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le_sub_right hθ_le N) 1))
    fun i _ _ ↦ ha0 (i + N)

/-- Scaling a divergent series by $c > 0$ preserves divergence with rate
$n \mapsto \theta(\lceil n / c \rceil)$. -/
theorem IsRateOfDivergence.const_mul {a : ℕ → ℝ} {θ : ℕ → ℕ}
    (hθ : IsRateOfDivergence a θ) {c : ℝ} (hc : 0 < c) :
    IsRateOfDivergence (fun n ↦ c * a n) (fun n ↦ θ (Nat.ceil ((n : ℝ) / c))) := by
  intro n
  rw [← Finset.mul_sum]
  have hceil : (n : ℝ) / c ≤ (Nat.ceil ((n : ℝ) / c) : ℝ) := Nat.le_ceil _
  have hc_ceil : (n : ℝ) ≤ c * (Nat.ceil ((n : ℝ) / c) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at hmul
  exact hc_ceil.trans (mul_le_mul_of_nonneg_left (hθ _) hc.le)

/-- Sum of two divergent nonnegative series diverges with rate $n \mapsto \min(\theta(n),
\gamma(n))$. -/
theorem IsRateOfDivergence.add {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {θ γ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) (hγ : IsRateOfDivergence b γ) :
    IsRateOfDivergence (fun n ↦ a n + b n) (fun n ↦ min (θ n) (γ n)) := by
  intro n
  dsimp only
  rw [Finset.sum_add_distrib]
  rcases le_total (θ n) (γ n) with h | h
  · rw [min_eq_left h]
    linarith [hθ n, Finset.sum_nonneg (s := Finset.range (θ n + 1)) fun i _ ↦ hb i]
  · rw [min_eq_right h]
    linarith [hγ n, Finset.sum_nonneg (s := Finset.range (γ n + 1)) fun i _ ↦ ha i]

end SeriesAndDivergence

section LinearCombinations

private lemma mul_inv_ceil_two_mul_le {q : ℝ} (hq : 0 < q) (k : ℕ) :
    q * (1 / ((Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ)) ≤
      1 / (2 * ((k : ℝ) + 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos : 0 < 2 * q * ((k : ℝ) + 1) := by positivity
  have hceil_pos : 1 ≤ Nat.ceil (2 * q * ((k : ℝ) + 1)) := Nat.one_le_ceil_iff.mpr hpos
  have hnat : Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1 + 1 = Nat.ceil (2 * q * ((k : ℝ) + 1)) :=
    Nat.sub_add_cancel hceil_pos
  have hcast : ((Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ) =
      (Nat.ceil (2 * q * ((k : ℝ) + 1)) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  have hle : 2 * q * ((k : ℝ) + 1) ≤ (Nat.ceil (2 * q * ((k : ℝ) + 1)) : ℝ) := Nat.le_ceil _
  have hceil_rpos : (0 : ℝ) < (Nat.ceil (2 * q * ((k : ℝ) + 1)) : ℝ) := by
    exact_mod_cast hceil_pos
  rw [mul_one_div, div_le_div_iff₀ hceil_rpos (by positivity)]
  linarith

/-- Positive linear combination of Cauchy sequences preserves Cauchyness with an explicit modulus
for $c_n = q a_n + r b_n$ ($q, r > 0$). -/
theorem isCauchyModulus_linearComb {a b : ℕ → ℝ} {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : IsCauchyModulus a φ₁) (hφ₂ : IsCauchyModulus b φ₂) :
    IsCauchyModulus (fun n ↦ q * a n + r * b n)
      (fun k ↦ max (φ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1))
        (φ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1))) := by
  intro k n p hn
  have hn₁ : φ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1) ≤ n := (le_max_left _ _).trans hn
  have hn₂ : φ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1) ≤ n := (le_max_right _ _).trans hn
  have ha := hφ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1) n p hn₁
  have hb := hφ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1) n p hn₂
  rw [Real.dist_eq] at ha hb ⊢
  calc |q * a (n + p) + r * b (n + p) - (q * a n + r * b n)|
      = |q * (a (n + p) - a n) + r * (b (n + p) - b n)| := by ring_nf
    _ ≤ |q * (a (n + p) - a n)| + |r * (b (n + p) - b n)| := abs_add_le _ _
    _ = q * |a (n + p) - a n| + r * |b (n + p) - b n| := by
        rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hr]
    _ ≤ q * (1 / ((Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ)) +
          r * (1 / ((Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ)) := by gcongr
    _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) :=
        add_le_add (mul_inv_ceil_two_mul_le hq k) (mul_inv_ceil_two_mul_le hr k)
    _ = 1 / ((k : ℝ) + 1) := by field_simp; ring

/-- Positive linear combination of convergent sequences preserves convergence with an explicit rate
for $c_n = q a_n + r b_n$ ($q, r > 0$). -/
theorem isRateOfConvergence_linearComb {a b : ℕ → ℝ} {l₁ l₂ q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : IsRateOfConvergence a l₁ φ₁) (hφ₂ : IsRateOfConvergence b l₂ φ₂) :
    IsRateOfConvergence (fun n ↦ q * a n + r * b n) (q * l₁ + r * l₂)
      (fun k ↦ max (φ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1))
        (φ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1))) := by
  intro k n hn
  have hn₁ : φ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1) ≤ n := (le_max_left _ _).trans hn
  have hn₂ : φ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1) ≤ n := (le_max_right _ _).trans hn
  have ha := hφ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1) n hn₁
  have hb := hφ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1) n hn₂
  rw [Real.dist_eq] at ha hb ⊢
  calc |q * a n + r * b n - (q * l₁ + r * l₂)|
      = |q * (a n - l₁) + r * (b n - l₂)| := by ring_nf
    _ ≤ |q * (a n - l₁)| + |r * (b n - l₂)| := abs_add_le _ _
    _ = q * |a n - l₁| + r * |b n - l₂| := by
        rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hr]
    _ ≤ q * (1 / ((Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ)) +
          r * (1 / ((Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1 : ℕ) + 1 : ℝ)) := by gcongr
    _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) :=
        add_le_add (mul_inv_ceil_two_mul_le hq k) (mul_inv_ceil_two_mul_le hr k)
    _ = 1 / ((k : ℝ) + 1) := by field_simp; ring

/-- Positive linear combination of convergent series preserves convergence with an explicit series
Cauchy modulus for $c_n = q a_n + r b_n$ ($q, r > 0$). -/
theorem isSeriesCauchyModulus_linearComb {a b : ℕ → ℝ} {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : IsSeriesCauchyModulus a φ₁) (hφ₂ : IsSeriesCauchyModulus b φ₂) :
    IsSeriesCauchyModulus (fun n ↦ q * a n + r * b n)
      (fun k ↦ max (φ₁ (Nat.ceil (2 * q * ((k : ℝ) + 1)) - 1))
        (φ₂ (Nat.ceil (2 * r * ((k : ℝ) + 1)) - 1))) := by
  have hsum : (fun n ↦ ∑ i ∈ Finset.range (n + 1), (q * a i + r * b i)) =
      fun n ↦ q * (∑ i ∈ Finset.range (n + 1), a i) + r * (∑ i ∈ Finset.range (n + 1), b i) := by
    ext n
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [IsSeriesCauchyModulus, hsum]
  exact isCauchyModulus_linearComb hq hr hφ₁ hφ₂

end LinearCombinations

section Witnesses

private lemma harmonic_block_ge_half (m : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 / ((i : ℝ) + 1)) := by
  let a : ℕ := 2 ^ m
  let b : ℕ := 2 ^ (m + 1)
  have hlen : (Finset.Ico a b).card = 2 ^ m := by
    rw [Nat.card_Ico]
    dsimp [a, b]
    rw [pow_succ]
    omega
  have hterm : ∀ i ∈ Finset.Ico a b,
      (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / ((i : ℝ) + 1) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hi.2
  calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
        push_cast; rw [pow_succ]; field_simp
    _ = ∑ _i ∈ Finset.Ico a b, (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_const, hlen, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico a b, (1 / ((i : ℝ) + 1)) :=
        Finset.sum_le_sum hterm

private lemma harmonic_sum_ge_half_mul (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), (1 / ((i : ℝ) + 1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsplit : ∑ i ∈ Finset.range (2 ^ (k + 1)), (1 / ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range (2 ^ k), (1 / ((i : ℝ) + 1)) +
          ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 / ((i : ℝ) + 1)) :=
      (Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1))
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))).symm
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    linarith [harmonic_block_ge_half k]

/-- Positive divergence-rate witness: the harmonic series $\sum_{n=0}^\infty \frac{1}{n + 1}$
diverges with rate $\theta(n) = 4^n - 1$. -/
theorem isRateOfDivergence_harmonic_pow_four :
    IsRateOfDivergence (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ 4 ^ n - 1) := by
  intro n
  have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
  have h4eq : 4 ^ n - 1 + 1 = 2 ^ (2 * n) := by
    rw [Nat.sub_add_cancel hpow, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4eq]
  have h := harmonic_sum_ge_half_mul (2 * n)
  push_cast at h
  linarith

/-- Positive divergence-rate witness for a positive constant series $\sum_{n=0}^\infty c$
($c > 0$) with rate $\theta(n) = \lceil n / c \rceil - 1$. -/
theorem isRateOfDivergence_const_pos {c : ℝ} (hc : 0 < c) :
    IsRateOfDivergence (fun _ : ℕ ↦ c) (fun n ↦ Nat.ceil ((n : ℝ) / c) - 1) := by
  intro n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc.le]
  · have hpos : 0 < (n : ℝ) / c := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hc
    have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) / c) := Nat.one_le_ceil_iff.mpr hpos
    have hcast : ((Nat.ceil ((n : ℝ) / c) - 1 + 1 : ℕ) : ℝ) =
        (Nat.ceil ((n : ℝ) / c) : ℝ) := by
      norm_cast; omega
    rw [hcast]
    have hle : (n : ℝ) / c ≤ (Nat.ceil ((n : ℝ) / c) : ℝ) := Nat.le_ceil _
    calc (n : ℝ) = ((n : ℝ) / c) * c := by field_simp
      _ ≤ (Nat.ceil ((n : ℝ) / c) : ℝ) * c := mul_le_mul_of_nonneg_right hle hc.le

/-- Negative sharpness witness: the convergent geometric series $\sum_{n=0}^\infty (1/2)^{n+1}$
admits no rate of divergence. -/
theorem not_isRateOfDivergence_geom_half :
    ¬ ∃ θ : ℕ → ℕ, IsRateOfDivergence (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) θ := by
  rintro ⟨θ, hθ⟩
  have h2 := hθ 2
  have hsum : ∑ i ∈ Finset.range (θ 2 + 1), (1 / 2 : ℝ) ^ (i + 1) =
      1 - (1 / 2 : ℝ) ^ (θ 2 + 1) := by
    induction θ 2 + 1 with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hsum] at h2
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (θ 2 + 1) := by positivity
  linarith

/-- Positive convergence-rate witness: $(1 / (n + 1))_{n \in \mathbb{N}}$ converges to $0$ with
rate `id`. -/
theorem isRateOfConvergence_inv_succ :
    IsRateOfConvergence (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 0 id := by
  intro k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

end Witnesses
