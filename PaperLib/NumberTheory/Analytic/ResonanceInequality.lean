module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Simultaneous Resonance Inequalities, Squarefree Euler Products, and Rankin's Trick

Reusable algebraic, combinatorial, and analytic inequalities for simultaneous resonance and
amplification methods in analytic number theory:

- **Simultaneous large-value and small-value resonance inequalities**: finite-sum and interval
  integral criteria forcing $V < f_j(t)$ from product-minus-cofactor positivity, and $f_j(a) \le V$
  from weighted average upper bounds;
- **Squarefree multiplicative functions, finite Euler products, and Rankin's trick**:
  complex and real squarefree multiplicative functions `sqfreeMult` and `sqfreeMultR`,
  squarefree integers supported on a prime finset `sqfreeNumbersOfPrimes P`, single- and
  triple-sum coprime Euler product factorizations, Rankin's trick tail bounds, and $\log(1 + u)$
  Euler-ratio comparison inequalities;
- **Polynomial sign-alignment inequalities**: bounds controlling $(xy)^3 (x + y)^2$ by positive
  individual terms.

## Main declarations

- **Simultaneous resonance**: `prod_sub_sum_prod_pos_imp_all_gt`, `mul_sub_pos_imp_lt_min`,
  `exists_mem_finset_all_gt_of_sum_pos`, `exists_mem_finset_all_gt_of_ratio`,
  `exists_mem_Icc_all_gt_of_integral_pos`, `exists_mem_Icc_all_gt_of_ratio`,
  `exists_mem_finset_all_le_of_sum_le`, `exists_mem_finset_max_le_of_sum_le`.
- **Squarefree multiplicative functions & Rankin's trick**: `sqfreeMult`, `sqfreeMultR`,
  `sqfreeNumbersOfPrimes`, `mem_sqfreeNumbersOfPrimes_iff`, `prod_prime_injOn_powerset`,
  `sum_sqfreeNumbersOfPrimes_sqfreeMult`, `sum_sqfreeNumbersOfPrimes_sqfreeMultR`,
  `sum_coprime_pairs_sqfreeMult`, `sum_coprime_pairs_sqfreeMultR`,
  `sum_sqfreeNumbersOfPrimes_filter_gt_le`, `sub_sq_le_log_one_add`, `log_one_add_le_self`,
  `log_euler_ratio_ge`.
- **Polynomial sign alignment**: `mul_sq_add_nonpos_of_mul_nonpos`,
  `exists_mul_nonpos_and_indiv_pos`, `cube_mul_add_sq_le_indiv_right`,
  `cube_mul_add_sq_le_indiv_left`.

## References

* Winston Heap, Junxian Li, *Simultaneous extreme values of zeta and L-functions*,
  arXiv:2306.07777 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace AnalyticNumberTheory

/-! ### Simultaneous Large-Value and Small-Value Resonance Inequalities -/

section SimultaneousResonance

/-- Pointwise simultaneous resonance inequality: if $x_j \ge 0$ for all $j \in \iota$, $V \ge 0$,
and $\prod_{j \in \iota} x_j - V \sum_{i \in \iota} \prod_{j \ne i} x_j > 0$, then $x_j > V$
for every $j \in \iota$. -/
theorem prod_sub_sum_prod_pos_imp_all_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx : ∀ j : ι, 0 ≤ x j) {V : ℝ} (hV : 0 ≤ V)
    (hpos : 0 < ∏ j : ι, x j - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, x j) :
    ∀ j : ι, V < x j := by
  intro k
  have herase_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k, x j :=
    Finset.prod_nonneg fun j _ ↦ hx j
  have hsingle : ∏ j ∈ Finset.univ.erase k, x j ≤
      ∑ i : ι, ∏ j ∈ Finset.univ.erase i, x j :=
    Finset.single_le_sum (f := fun i ↦ ∏ j ∈ Finset.univ.erase i, x j)
      (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ hx j) (Finset.mem_univ k)
  have hV_le : V * ∏ j ∈ Finset.univ.erase k, x j ≤
      V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, x j :=
    mul_le_mul_of_nonneg_left hsingle hV
  have hprod_eq : ∏ j : ι, x j = x k * ∏ j ∈ Finset.univ.erase k, x j :=
    (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ k)).symm
  have hmul_pos : 0 < (x k - V) * ∏ j ∈ Finset.univ.erase k, x j := by
    rw [sub_mul, ← hprod_eq]; linarith
  have hsub_pos : 0 < x k - V := by
    by_contra! hle
    exact absurd hmul_pos (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle herase_nn))
  linarith

/-- Two-variable specialization of `prod_sub_sum_prod_pos_imp_all_gt`: if $x, y, V \ge 0$ and
$x y - V x - V y > 0$, then $V < \min(x, y)$. -/
theorem mul_sub_pos_imp_lt_min {x y V : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hV : 0 ≤ V)
    (hpos : 0 < x * y - V * x - V * y) : V < min x y := by
  refine lt_min ?_ ?_
  · by_contra! hxV
    have h1 : (x - V) * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxV) hy
    have h2 : 0 ≤ V * x := mul_nonneg hV hx
    linarith
  · by_contra! hyV
    have h1 : x * (y - V) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hyV)
    have h2 : 0 ≤ V * y := mul_nonneg hV hy
    linarith

/-- Finite-sum simultaneous resonance inequality: if $f_j(a) \ge 0$, $W(a) \ge 0$ on $s$,
$V \ge 0$, and $\sum_{a \in s} \bigl(\prod_j f_j(a) - V \sum_i \prod_{j \ne i} f_j(a)\bigr) W(a)
> 0$, then there exists $a \in s$ such that $V < f_j(a)$ for all $j \in \iota$. -/
theorem exists_mem_finset_all_gt_of_sum_pos {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset α} {f : ι → α → ℝ} (hf : ∀ j : ι, ∀ a : α, 0 ≤ f j a)
    {W : α → ℝ} (hW : ∀ a ∈ s, 0 ≤ W a) {V : ℝ} (hV : 0 ≤ V)
    (hpos : 0 < ∑ a ∈ s,
      (∏ j : ι, f j a - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j a) * W a) :
    ∃ a ∈ s, ∀ j : ι, V < f j a := by
  by_contra! hnot
  have hsum_nonpos : ∑ a ∈ s,
      (∏ j : ι, f j a - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j a) * W a ≤ 0 := by
    refine Finset.sum_nonpos fun a ha ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (hW a ha)
    by_contra! hterm_pos
    obtain ⟨j, hj⟩ := hnot a ha
    exact absurd (prod_sub_sum_prod_pos_imp_all_gt (fun k ↦ hf k a) hV hterm_pos j)
      (not_lt.mpr hj)
  linarith

/-- Ratio form of `exists_mem_finset_all_gt_of_sum_pos`. -/
theorem exists_mem_finset_all_gt_of_ratio {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset α} {f : ι → α → ℝ} (hf : ∀ j : ι, ∀ a : α, 0 ≤ f j a)
    {W : α → ℝ} (hW : ∀ a ∈ s, 0 ≤ W a)
    (hN : 0 < ∑ a ∈ s, (∏ j : ι, f j a) * W a)
    (hD : 0 < ∑ i : ι, ∑ a ∈ s, (∏ j ∈ Finset.univ.erase i, f j a) * W a) :
    let V : ℝ := (∑ a ∈ s, (∏ j : ι, f j a) * W a) /
      (2 * ∑ i : ι, ∑ a ∈ s, (∏ j ∈ Finset.univ.erase i, f j a) * W a)
    0 < V ∧ ∃ a ∈ s, ∀ j : ι, V < f j a := by
  intro V
  have hV_pos : 0 < V := by positivity
  refine ⟨hV_pos, exists_mem_finset_all_gt_of_sum_pos hf hW hV_pos.le ?_⟩
  have hrewrite :
      ∑ a ∈ s, (∏ j : ι, f j a - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j a) * W a =
        (∑ a ∈ s, (∏ j : ι, f j a) * W a) -
          V * ∑ i : ι, ∑ a ∈ s, (∏ j ∈ Finset.univ.erase i, f j a) * W a := by
    simp only [sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := s)]
  have hval : V * ∑ i : ι, ∑ a ∈ s, (∏ j ∈ Finset.univ.erase i, f j a) * W a =
      (∑ a ∈ s, (∏ j : ι, f j a) * W a) / 2 := by
    dsimp only [V]; field_simp [hD.ne']
  linarith

/-- Interval-integral simultaneous resonance inequality: if $a \le b$, $f_j(t) \ge 0$, $W(t) \ge 0$
on $[a, b]$, $V \ge 0$, and $\int_a^b \bigl(\prod_j f_j(t) - V \sum_i \prod_{j \ne i} f_j(t)\bigr)
W(t)\,dt > 0$, then there exists $t \in [a, b]$ such that $V < f_j(t)$ for all $j \in \iota$. -/
theorem exists_mem_Icc_all_gt_of_integral_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a ≤ b) {f : ι → ℝ → ℝ} (hf : ∀ j : ι, ∀ t : ℝ, 0 ≤ f j t)
    {W : ℝ → ℝ} (hW : ∀ t ∈ Set.Icc a b, 0 ≤ W t) {V : ℝ} (hV : 0 ≤ V)
    (hInt : IntervalIntegrable
      (fun t ↦ (∏ j : ι, f j t - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j t) * W t)
      MeasureTheory.volume a b)
    (hpos : 0 < ∫ t in a..b,
      (∏ j : ι, f j t - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j t) * W t) :
    ∃ t ∈ Set.Icc a b, ∀ j : ι, V < f j t := by
  by_contra! hnot
  have hint_nonpos : ∫ t in a..b,
      (∏ j : ι, f j t - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j t) * W t ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on hab hInt
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht ↦ ?_
    · simpa using hle
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hW t ht)
      by_contra! hterm_pos
      obtain ⟨j, hj⟩ := hnot t ht
      exact absurd (prod_sub_sum_prod_pos_imp_all_gt (fun k ↦ hf k t) hV hterm_pos j)
        (not_lt.mpr hj)
  linarith

/-- Ratio form of `exists_mem_Icc_all_gt_of_integral_pos` on $[a, b]$. -/
theorem exists_mem_Icc_all_gt_of_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a ≤ b) {f : ι → ℝ → ℝ} (hf : ∀ j : ι, ∀ t : ℝ, 0 ≤ f j t)
    {W : ℝ → ℝ} (hW : ∀ t ∈ Set.Icc a b, 0 ≤ W t)
    (hIntProd : IntervalIntegrable (fun t ↦ (∏ j : ι, f j t) * W t) MeasureTheory.volume a b)
    (hIntErase : ∀ i : ι, IntervalIntegrable
      (fun t ↦ (∏ j ∈ Finset.univ.erase i, f j t) * W t) MeasureTheory.volume a b)
    (hN : 0 < ∫ t in a..b, (∏ j : ι, f j t) * W t)
    (hD : 0 < ∑ i : ι, ∫ t in a..b, (∏ j ∈ Finset.univ.erase i, f j t) * W t) :
    let V : ℝ := (∫ t in a..b, (∏ j : ι, f j t) * W t) /
      (2 * ∑ i : ι, ∫ t in a..b, (∏ j ∈ Finset.univ.erase i, f j t) * W t)
    0 < V ∧ ∃ t ∈ Set.Icc a b, ∀ j : ι, V < f j t := by
  intro V
  have hV_pos : 0 < V := by positivity
  have hIntSum : IntervalIntegrable
      (fun t ↦ ∑ i : ι, V * ((∏ j ∈ Finset.univ.erase i, f j t) * W t))
      MeasureTheory.volume a b := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ (hIntErase i).const_mul V using 1
    ext t; simp
  have hfun_eq :
      (fun t ↦ (∏ j : ι, f j t - V * ∑ i : ι, ∏ j ∈ Finset.univ.erase i, f j t) * W t) =
        fun t ↦ (∏ j : ι, f j t) * W t -
          ∑ i : ι, V * ((∏ j ∈ Finset.univ.erase i, f j t) * W t) := by
    ext t; simp only [sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine ⟨hV_pos, exists_mem_Icc_all_gt_of_integral_pos hab hf hW hV_pos.le
    (hfun_eq ▸ hIntProd.sub hIntSum) ?_⟩
  rw [hfun_eq, intervalIntegral.integral_sub hIntProd hIntSum,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hIntErase i).const_mul V]
  simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum]
  have hval : V * ∑ i : ι, ∫ t in a..b, (∏ j ∈ Finset.univ.erase i, f j t) * W t =
      (∫ t in a..b, (∏ j : ι, f j t) * W t) / 2 := by
    dsimp only [V]; field_simp [hD.ne']
  linarith

/-- Simultaneous small-value inequality over a finite weighted set: if $f_j(a) \ge 0$,
$W(a) \ge 0$ on $s$ with $\sum_{a \in s} W(a) > 0$, and
$\sum_{a \in s} \bigl(\sum_j f_j(a)\bigr) W(a) \le V \sum_{a \in s} W(a)$, then there exists
$a \in s$ such that $f_j(a) \le V$ simultaneously for every $j \in \iota$. -/
theorem exists_mem_finset_all_le_of_sum_le {ι α : Type*} [Fintype ι] {s : Finset α}
    {f : ι → α → ℝ} (hf : ∀ j : ι, ∀ a : α, 0 ≤ f j a)
    {W : α → ℝ} (hW : ∀ a ∈ s, 0 ≤ W a) (hW_pos : 0 < ∑ a ∈ s, W a)
    {V : ℝ} (hle : ∑ a ∈ s, (∑ j : ι, f j a) * W a ≤ V * ∑ a ∈ s, W a) :
    ∃ a ∈ s, ∀ j : ι, f j a ≤ V := by
  by_contra! hnot
  have hex_pos : ∃ a₀ ∈ s, 0 < W a₀ := by
    by_contra! hW_nonpos
    have hW_zero : ∑ a ∈ s, W a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ le_antisymm (hW_nonpos a ha) (hW a ha)
    linarith
  obtain ⟨a₀, ha₀, hWa₀⟩ := hex_pos
  have hlt_sum : ∀ a ∈ s, V < ∑ j : ι, f j a := fun a ha ↦ by
    obtain ⟨j₀, hj₀⟩ := hnot a ha
    have hsingle : f j₀ a ≤ ∑ j : ι, f j a :=
      Finset.single_le_sum (fun j _ ↦ hf j a) (Finset.mem_univ j₀)
    linarith
  have hsum_lt : V * ∑ a ∈ s, W a < ∑ a ∈ s, (∑ j : ι, f j a) * W a := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun a ha ↦ mul_le_mul_of_nonneg_right (hlt_sum a ha).le (hW a ha))
      ⟨a₀, ha₀, mul_lt_mul_of_pos_right (hlt_sum a₀ ha₀) hWa₀⟩
  linarith

/-- Two-function specialization of `exists_mem_finset_all_le_of_sum_le`. -/
theorem exists_mem_finset_max_le_of_sum_le {α : Type*} {s : Finset α}
    {f₁ f₂ : α → ℝ} (hf₁ : ∀ a : α, 0 ≤ f₁ a) (hf₂ : ∀ a : α, 0 ≤ f₂ a)
    {W : α → ℝ} (hW : ∀ a ∈ s, 0 ≤ W a) (hW_pos : 0 < ∑ a ∈ s, W a)
    {V : ℝ} (hle : ∑ a ∈ s, (f₁ a + f₂ a) * W a ≤ V * ∑ a ∈ s, W a) :
    ∃ a ∈ s, max (f₁ a) (f₂ a) ≤ V := by
  obtain ⟨a, ha, hle_a⟩ := exists_mem_finset_all_le_of_sum_le (ι := Fin 2)
    (f := ![f₁, f₂]) (fun j a ↦ by fin_cases j <;> simp [*]) hW hW_pos
    (by simpa [Fin.sum_univ_two] using hle)
  exact ⟨a, ha, max_le (hle_a 0) (hle_a 1)⟩

end SimultaneousResonance

/-! ### Squarefree Multiplicative Functions, Finite Euler Products, and Rankin's Trick -/

section SquarefreeMultiplicative

/-- Complex-valued squarefree-supported multiplicative function, equal to
$\prod_{p \mid n} g(p)$ when $n$ is squarefree and $0$ otherwise. -/
@[expose]
def sqfreeMult (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0

/-- Definitional equality for `AnalyticNumberTheory.sqfreeMult`. -/
theorem sqfreeMult_def (g : ℕ → ℂ) (n : ℕ) :
    sqfreeMult g n = if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0 := rfl

@[simp, grind =]
theorem sqfreeMult_zero (g : ℕ → ℂ) : sqfreeMult g 0 = 0 := by simp [sqfreeMult_def]

@[simp, grind =]
theorem sqfreeMult_one (g : ℕ → ℂ) : sqfreeMult g 1 = 1 := by simp [sqfreeMult_def]

@[simp, grind =]
theorem sqfreeMult_prime (g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : sqfreeMult g p = g p := by
  simp [sqfreeMult_def, hp.squarefree, hp.primeFactors]

/-- Vanishing of `AnalyticNumberTheory.sqfreeMult` at non-squarefree arguments. -/
theorem sqfreeMult_eq_zero_of_not_squarefree (g : ℕ → ℂ) {n : ℕ} (hn : ¬ Squarefree n) :
    sqfreeMult g n = 0 := by simp [sqfreeMult_def, hn]

/-- Coprime multiplicativity of `AnalyticNumberTheory.sqfreeMult`. -/
theorem sqfreeMult_mul_of_coprime (g : ℕ → ℂ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    sqfreeMult g (m * n) = sqfreeMult g m * sqfreeMult g n := by
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · have hmn : Squarefree (m * n) := (Nat.squarefree_mul hcop).mpr ⟨hm, hn⟩
      rw [sqfreeMult_def, ite_eq_left hmn, sqfreeMult_def, ite_eq_left hm,
        sqfreeMult_def, ite_eq_left hn, Nat.primeFactors_mul hm.ne_zero hn.ne_zero,
        Finset.prod_union hcop.disjoint_primeFactors]
    · have hmn : ¬ Squarefree (m * n) := fun h ↦ hn ((Nat.squarefree_mul hcop).mp h).2
      rw [sqfreeMult_eq_zero_of_not_squarefree g hmn,
        sqfreeMult_eq_zero_of_not_squarefree g hn, mul_zero]
  · have hmn : ¬ Squarefree (m * n) := fun h ↦ hm ((Nat.squarefree_mul hcop).mp h).1
    rw [sqfreeMult_eq_zero_of_not_squarefree g hmn,
      sqfreeMult_eq_zero_of_not_squarefree g hm, zero_mul]

/-- Real-valued squarefree-supported multiplicative function, equal to
$\prod_{p \mid n} g(p)$ when $n$ is squarefree and $0$ otherwise. -/
@[expose]
def sqfreeMultR (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0

/-- Definitional equality for `AnalyticNumberTheory.sqfreeMultR`. -/
theorem sqfreeMultR_def (g : ℕ → ℝ) (n : ℕ) :
    sqfreeMultR g n = if Squarefree n then ∏ p ∈ n.primeFactors, g p else 0 := rfl

private lemma ofReal_sqfreeMultR (g : ℕ → ℝ) (n : ℕ) :
    (sqfreeMultR g n : ℂ) = sqfreeMult (fun p ↦ (g p : ℂ)) n := by
  by_cases hn : Squarefree n
  · rw [sqfreeMultR_def, ite_eq_left hn, sqfreeMult_def, ite_eq_left hn]; push_cast; rfl
  · rw [sqfreeMultR_def, ite_eq_right hn, sqfreeMult_def, ite_eq_right hn, Complex.ofReal_zero]

@[simp, grind =]
theorem sqfreeMultR_zero (g : ℕ → ℝ) : sqfreeMultR g 0 = 0 := by simp [sqfreeMultR_def]

@[simp, grind =]
theorem sqfreeMultR_one (g : ℕ → ℝ) : sqfreeMultR g 1 = 1 := by simp [sqfreeMultR_def]

@[simp, grind =]
theorem sqfreeMultR_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : sqfreeMultR g p = g p := by
  simp [sqfreeMultR_def, hp.squarefree, hp.primeFactors]

/-- Vanishing of `AnalyticNumberTheory.sqfreeMultR` at non-squarefree arguments. -/
theorem sqfreeMultR_eq_zero_of_not_squarefree (g : ℕ → ℝ) {n : ℕ} (hn : ¬ Squarefree n) :
    sqfreeMultR g n = 0 := by simp [sqfreeMultR_def, hn]

/-- Coprime multiplicativity of `AnalyticNumberTheory.sqfreeMultR`. -/
theorem sqfreeMultR_mul_of_coprime (g : ℕ → ℝ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    sqfreeMultR g (m * n) = sqfreeMultR g m * sqfreeMultR g n := by
  apply Complex.ofReal_injective; push_cast; simp_rw [ofReal_sqfreeMultR]
  exact sqfreeMult_mul_of_coprime _ hcop

/-- Nonnegativity of `AnalyticNumberTheory.sqfreeMultR` when $g(p) \ge 0$ on primes. -/
theorem sqfreeMultR_nonneg {g : ℕ → ℝ} (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p) (n : ℕ) :
    0 ≤ sqfreeMultR g n := by
  by_cases hn : Squarefree n
  · rw [sqfreeMultR_def, ite_eq_left hn]
    exact Finset.prod_nonneg fun p hp ↦ hg p (Nat.prime_of_mem_primeFactors hp)
  · rw [sqfreeMultR_def, ite_eq_right hn]

/-- Modulus of `AnalyticNumberTheory.sqfreeMult` via `AnalyticNumberTheory.sqfreeMultR`. -/
theorem norm_sqfreeMult (g : ℕ → ℂ) (n : ℕ) :
    ‖sqfreeMult g n‖ = sqfreeMultR (fun p ↦ ‖g p‖) n := by
  by_cases hn : Squarefree n
  · rw [sqfreeMult_def, ite_eq_left hn, sqfreeMultR_def, ite_eq_left hn, norm_prod]
  · rw [sqfreeMult_def, ite_eq_right hn, sqfreeMultR_def, ite_eq_right hn, norm_zero]

/-- The finite set of squarefree positive integers whose prime factors all lie in $P$. -/
@[expose]
def sqfreeNumbersOfPrimes (P : Finset ℕ) : Finset ℕ :=
  P.powerset.image (fun S ↦ ∏ p ∈ S, p)

/-- Definitional equality for `AnalyticNumberTheory.sqfreeNumbersOfPrimes`. -/
theorem sqfreeNumbersOfPrimes_def (P : Finset ℕ) :
    sqfreeNumbersOfPrimes P = P.powerset.image (fun S ↦ ∏ p ∈ S, p) := rfl

@[simp, grind =]
theorem sqfreeNumbersOfPrimes_empty : sqfreeNumbersOfPrimes ∅ = {1} := by
  simp [sqfreeNumbersOfPrimes_def]

@[simp]
theorem one_mem_sqfreeNumbersOfPrimes (P : Finset ℕ) : 1 ∈ sqfreeNumbersOfPrimes P := by
  rw [sqfreeNumbersOfPrimes_def, Finset.mem_image]
  exact ⟨∅, Finset.empty_mem_powerset P, Finset.prod_empty⟩

/-- Every element $p \in P$ belongs to `AnalyticNumberTheory.sqfreeNumbersOfPrimes P`. -/
theorem prime_mem_sqfreeNumbersOfPrimes {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    p ∈ sqfreeNumbersOfPrimes P := by
  rw [sqfreeNumbersOfPrimes_def, Finset.mem_image]
  exact ⟨{p}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp),
    Finset.prod_singleton _ _⟩

/-- Injectivity of $S \mapsto \prod_{p \in S} p$ on the powerset of a finite set of primes. -/
theorem prod_prime_injOn_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (P.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq; dsimp only at hEq
  rw [← Nat.primeFactors_prod fun p hp ↦ hP p (Finset.mem_powerset.mp hS₁ hp),
    ← Nat.primeFactors_prod fun p hp ↦ hP p (Finset.mem_powerset.mp hS₂ hp), hEq]

private lemma squarefree_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hS' q hq)).mpr fun h ↦ hpS (h ▸ hq))).mpr ⟨hp.squarefree, ih hS'⟩

/-- Membership characterization of `AnalyticNumberTheory.sqfreeNumbersOfPrimes P`. -/
theorem mem_sqfreeNumbersOfPrimes_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ} :
    n ∈ sqfreeNumbersOfPrimes P ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
  rw [sqfreeNumbersOfPrimes_def, Finset.mem_image]
  refine ⟨?_, fun ⟨hn, hsupp⟩ ↦
    ⟨n.primeFactors, Finset.mem_powerset.mpr hsupp, Nat.prod_primeFactors_of_squarefree hn⟩⟩
  rintro ⟨S, hSP, rfl⟩
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hSP hp)
  exact ⟨squarefree_prod_of_primes hS, fun p hp ↦ by
    rw [Nat.primeFactors_prod hS] at hp; exact Finset.mem_powerset.mp hSP hp⟩

/-- Every element of `AnalyticNumberTheory.sqfreeNumbersOfPrimes P` is squarefree. -/
theorem squarefree_of_mem_sqfreeNumbersOfPrimes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : n ∈ sqfreeNumbersOfPrimes P) : Squarefree n :=
  ((mem_sqfreeNumbersOfPrimes_iff hP).mp hn).1

/-- Every element of `AnalyticNumberTheory.sqfreeNumbersOfPrimes P` is strictly positive. -/
theorem pos_of_mem_sqfreeNumbersOfPrimes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : n ∈ sqfreeNumbersOfPrimes P) : 0 < n :=
  Nat.pos_of_ne_zero (squarefree_of_mem_sqfreeNumbersOfPrimes hP hn).ne_zero

private lemma sqfreeMult_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℂ) :
    sqfreeMult g (∏ p ∈ S, p) = ∏ p ∈ S, g p := by
  rw [sqfreeMult_def, ite_eq_left (squarefree_prod_of_primes hS), Nat.primeFactors_prod hS]

/-- Finite Euler product identity for `AnalyticNumberTheory.sqfreeMult` over a finite set of
primes $P$: $\sum_{n \in \mathrm{sqfreeNumbersOfPrimes}(P)} f_g(n) = \prod_{p \in P} (1 + g(p))$. -/
theorem sum_sqfreeNumbersOfPrimes_sqfreeMult {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℂ) :
    ∑ n ∈ sqfreeNumbersOfPrimes P, sqfreeMult g n = ∏ p ∈ P, (1 + g p) := by
  rw [sqfreeNumbersOfPrimes_def, Finset.sum_image (prod_prime_injOn_powerset hP),
    Finset.sum_congr rfl fun S hS ↦
      sqfreeMult_prod_of_primes (fun p hp ↦ hP p (Finset.mem_powerset.mp hS hp)) g]
  simpa [add_comm] using (Finset.prod_one_add (f := g) P).symm

/-- Real-valued finite Euler product identity for `AnalyticNumberTheory.sqfreeMultR` over a finite
set of primes $P$. -/
theorem sum_sqfreeNumbersOfPrimes_sqfreeMultR {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℝ) :
    ∑ n ∈ sqfreeNumbersOfPrimes P, sqfreeMultR g n = ∏ p ∈ P, (1 + g p) := by
  apply Complex.ofReal_injective; push_cast; simp_rw [ofReal_sqfreeMultR]
  exact sum_sqfreeNumbersOfPrimes_sqfreeMult hP (fun p ↦ (g p : ℂ))

private lemma filter_coprime_sqfreeNumbersOfPrimes {P D : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDP : D ⊆ P) :
    (sqfreeNumbersOfPrimes P).filter (fun n ↦ Nat.Coprime n (∏ p ∈ D, p)) =
      sqfreeNumbersOfPrimes (P \ D) := by
  have hPD : ∀ p ∈ P \ D, p.Prime := fun p hp ↦ hP p (Finset.sdiff_subset hp)
  ext n
  rw [Finset.mem_filter, mem_sqfreeNumbersOfPrimes_iff hP, mem_sqfreeNumbersOfPrimes_iff hPD]
  constructor
  · rintro ⟨⟨hn, hsupp⟩, hcop⟩
    refine ⟨hn, fun p hp ↦ Finset.mem_sdiff.mpr ⟨hsupp p hp, fun hpD ↦ ?_⟩⟩
    have hcop_p : Nat.Coprime n p :=
      Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem _ hpD) hcop
    have hdvd : p ∣ Nat.gcd n p := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) dvd_rfl
    rw [hcop_p.gcd_eq_one] at hdvd
    exact (hP p (hsupp p hp)).ne_one (Nat.dvd_one.mp hdvd)
  · rintro ⟨hn, hsupp⟩
    refine ⟨⟨hn, fun p hp ↦ Finset.sdiff_subset (hsupp p hp)⟩,
      Nat.Coprime.prod_right fun q hqD ↦ ?_⟩
    have hq_prime : q.Prime := hP q (hDP hqD)
    refine (hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hn.ne_zero⟩
    exact (Finset.mem_sdiff.mp (hsupp q hmem)).2 hqD

/-- Pairwise-coprime triple-sum Euler product factorization for `AnalyticNumberTheory.sqfreeMult`
over a finite set of primes $P$. -/
theorem sum_coprime_pairs_sqfreeMult {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (u v w : ℕ → ℂ) :
    ∑ d ∈ sqfreeNumbersOfPrimes P, sqfreeMult u d *
      ∑ h ∈ (sqfreeNumbersOfPrimes P).filter (Nat.Coprime · d),
        ∑ k ∈ (sqfreeNumbersOfPrimes P).filter (fun k ↦ Nat.Coprime k d ∧ Nat.Coprime k h),
          sqfreeMult v h * sqfreeMult w k =
      ∏ p ∈ P, (1 + u p + v p + w p) := by
  classical
  have hP_sub : ∀ {S : Finset ℕ}, S ⊆ P → ∀ p ∈ S, p.Prime := fun hS p hp ↦ hP p (hS hp)
  have hmid : ∀ D ∈ P.powerset,
      ∑ h ∈ (sqfreeNumbersOfPrimes P).filter (Nat.Coprime · (∏ p ∈ D, p)),
        ∑ k ∈ (sqfreeNumbersOfPrimes P).filter
          (fun k ↦ Nat.Coprime k (∏ p ∈ D, p) ∧ Nat.Coprime k h),
          sqfreeMult v h * sqfreeMult w k =
        ∏ p ∈ P \ D, (1 + v p + w p) := by
    intro D hD
    have hDP : D ⊆ P := Finset.mem_powerset.mp hD
    rw [filter_coprime_sqfreeNumbersOfPrimes hP hDP]
    have hinner : ∀ h ∈ sqfreeNumbersOfPrimes (P \ D),
        ∑ k ∈ (sqfreeNumbersOfPrimes P).filter
          (fun k ↦ Nat.Coprime k (∏ p ∈ D, p) ∧ Nat.Coprime k h),
          sqfreeMult v h * sqfreeMult w k =
          sqfreeMult v h * ∑ k ∈ (sqfreeNumbersOfPrimes (P \ D)).filter (Nat.Coprime · h),
            sqfreeMult w k := fun h _ ↦ by
      rw [← Finset.mul_sum, ← Finset.filter_filter, filter_coprime_sqfreeNumbersOfPrimes hP hDP]
    rw [Finset.sum_congr rfl hinner]
    conv_lhs => arg 1; rw [sqfreeNumbersOfPrimes_def]
    rw [Finset.sum_image (prod_prime_injOn_powerset (hP_sub Finset.sdiff_subset))]
    have hterm : ∀ H ∈ (P \ D).powerset,
        sqfreeMult v (∏ p ∈ H, p) *
          ∑ k ∈ (sqfreeNumbersOfPrimes (P \ D)).filter (Nat.Coprime · (∏ p ∈ H, p)),
            sqfreeMult w k =
          (∏ p ∈ H, v p) * ∏ p ∈ (P \ D) \ H, (1 + w p) := fun H hH ↦ by
      have hH_sub : H ⊆ P \ D := Finset.mem_powerset.mp hH
      have hPD_sub : (P \ D) \ H ⊆ P := Finset.sdiff_subset.trans Finset.sdiff_subset
      rw [sqfreeMult_prod_of_primes (hP_sub (hH_sub.trans Finset.sdiff_subset)),
        filter_coprime_sqfreeNumbersOfPrimes (hP_sub Finset.sdiff_subset) hH_sub,
        sum_sqfreeNumbersOfPrimes_sqfreeMult (hP_sub hPD_sub)]
    rw [Finset.sum_congr rfl hterm, ← Finset.prod_add]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  conv_lhs => arg 1; rw [sqfreeNumbersOfPrimes_def]
  rw [Finset.sum_image (prod_prime_injOn_powerset hP)]
  have houter : ∀ D ∈ P.powerset,
      sqfreeMult u (∏ p ∈ D, p) *
        ∑ h ∈ (sqfreeNumbersOfPrimes P).filter (Nat.Coprime · (∏ p ∈ D, p)),
          ∑ k ∈ (sqfreeNumbersOfPrimes P).filter
            (fun k ↦ Nat.Coprime k (∏ p ∈ D, p) ∧ Nat.Coprime k h),
            sqfreeMult v h * sqfreeMult w k =
        (∏ p ∈ D, u p) * ∏ p ∈ P \ D, (1 + v p + w p) := fun D hD ↦ by
    rw [sqfreeMult_prod_of_primes (hP_sub (Finset.mem_powerset.mp hD)), hmid D hD]
  rw [Finset.sum_congr rfl houter, ← Finset.prod_add]
  exact Finset.prod_congr rfl fun p _ ↦ by ring

/-- Real-valued pairwise-coprime triple-sum Euler product factorization for
`AnalyticNumberTheory.sqfreeMultR` over a finite set of primes $P$. -/
theorem sum_coprime_pairs_sqfreeMultR {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (u v w : ℕ → ℝ) :
    ∑ d ∈ sqfreeNumbersOfPrimes P, sqfreeMultR u d *
      ∑ h ∈ (sqfreeNumbersOfPrimes P).filter (Nat.Coprime · d),
        ∑ k ∈ (sqfreeNumbersOfPrimes P).filter (fun k ↦ Nat.Coprime k d ∧ Nat.Coprime k h),
          sqfreeMultR v h * sqfreeMultR w k =
      ∏ p ∈ P, (1 + u p + v p + w p) := by
  apply Complex.ofReal_injective; push_cast; simp_rw [ofReal_sqfreeMultR]
  exact sum_coprime_pairs_sqfreeMult hP (fun p ↦ (u p : ℂ)) (fun p ↦ (v p : ℂ))
    (fun p ↦ (w p : ℂ))

private lemma prod_natCast_rpow (S : Finset ℕ) (α : ℝ) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ^ α = ∏ p ∈ S, (p : ℝ) ^ α := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

/-- **Rankin's trick tail bound** for squarefree integers supported on a prime finset $P$. -/
theorem sum_sqfreeNumbersOfPrimes_filter_gt_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p) {α X : ℝ} (hα : 0 < α) (hX : 0 < X) :
    ∑ n ∈ (sqfreeNumbersOfPrimes P).filter (fun n : ℕ ↦ X < (n : ℝ)), sqfreeMultR g n ≤
      X ^ (-α) * ∏ p ∈ P, (1 + g p * (p : ℝ) ^ α) := by
  let gα : ℕ → ℝ := fun p ↦ g p * (p : ℝ) ^ α
  have hgα : ∀ p ∈ P, 0 ≤ gα p := fun p hp ↦ mul_nonneg (hg p hp) (by positivity)
  have hterm_le : ∀ n ∈ (sqfreeNumbersOfPrimes P).filter (fun n : ℕ ↦ X < (n : ℝ)),
      sqfreeMultR g n ≤ X ^ (-α) * sqfreeMultR gα n := fun n hn ↦ by
    rw [Finset.mem_filter, mem_sqfreeNumbersOfPrimes_iff hP] at hn
    rcases hn with ⟨⟨hn_sq, hn_supp⟩, hXn⟩
    have hg_nn : 0 ≤ sqfreeMultR g n := by
      rw [sqfreeMultR_def, ite_eq_left hn_sq]
      exact Finset.prod_nonneg fun p hp ↦ hg p (hn_supp p hp)
    have hone_le : 1 ≤ X ^ (-α) * (n : ℝ) ^ α := by
      rw [Real.rpow_neg hX.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hX α)]
      exact Real.rpow_le_rpow hX.le hXn.le hα.le
    have hmul_eq : sqfreeMultR g n * (n : ℝ) ^ α = sqfreeMultR gα n := by
      rw [sqfreeMultR_def, ite_eq_left hn_sq, sqfreeMultR_def, ite_eq_left hn_sq]
      conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree hn_sq]
      rw [prod_natCast_rpow n.primeFactors α, ← Finset.prod_mul_distrib]
    calc sqfreeMultR g n ≤ sqfreeMultR g n * (X ^ (-α) * (n : ℝ) ^ α) :=
          le_mul_of_one_le_right hg_nn hone_le
      _ = X ^ (-α) * sqfreeMultR gα n := by rw [← hmul_eq]; ring
  calc ∑ n ∈ (sqfreeNumbersOfPrimes P).filter (fun n : ℕ ↦ X < (n : ℝ)), sqfreeMultR g n
      ≤ ∑ n ∈ (sqfreeNumbersOfPrimes P).filter (fun n : ℕ ↦ X < (n : ℝ)),
          X ^ (-α) * sqfreeMultR gα n := Finset.sum_le_sum hterm_le
    _ = X ^ (-α) * ∑ n ∈ (sqfreeNumbersOfPrimes P).filter (fun n : ℕ ↦ X < (n : ℝ)),
          sqfreeMultR gα n := (Finset.mul_sum _ _ _).symm
    _ ≤ X ^ (-α) * ∑ n ∈ sqfreeNumbersOfPrimes P, sqfreeMultR gα n := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦ ?_)
          (Real.rpow_nonneg hX.le _)
        rcases (mem_sqfreeNumbersOfPrimes_iff hP).mp hn with ⟨hn_sq, hn_supp⟩
        rw [sqfreeMultR_def, ite_eq_left hn_sq]
        exact Finset.prod_nonneg fun p hp ↦ hgα p (hn_supp p hp)
    _ = X ^ (-α) * ∏ p ∈ P, (1 + gα p) := by rw [sum_sqfreeNumbersOfPrimes_sqfreeMultR hP]

/-- Elementary quadratic lower bound $u - u^2 \le \log(1 + u)$ for all $u \ge -\tfrac{1}{2}$. -/
theorem sub_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
  have hderiv : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x →
      HasDerivAt f ((1 + x)⁻¹ - (1 - 2 * x)) x := fun x hx ↦ by
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log (by linarith)).comp x ((hasDerivAt_id x).const_add 1)
    have hpoly : HasDerivAt (fun y : ℝ ↦ y - y ^ 2) (1 - 2 * x) x := by
      simpa using (hasDerivAt_id x).fun_sub ((hasDerivAt_id x).fun_pow 2)
    convert hlog.sub hpoly using 1; ring
  have hdiv : ∀ x : ℝ, 1 + x ≠ 0 → (1 + x)⁻¹ - (1 - 2 * x) = x * (1 + 2 * x) / (1 + x) :=
    fun x hx ↦ by field_simp [hx]; ring
  have hcont : ContinuousOn f (Set.Ici (-(1 / 2 : ℝ))) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hnonneg : 0 ≤ f u := by
    rcases le_total u 0 with hu0 | hu0
    · refine hf0 ▸ antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hcont.mono Set.Icc_subset_Ici_self)
          (fun x hx ↦ (hderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ ?_) ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      rw [interior_Icc] at hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      rw [(hderiv x hx.1.le).deriv, hdiv x h1x.ne']
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) h1x.le
    · refine hf0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (hcont.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
          (fun x hx ↦ ?_) (fun x hx ↦ ?_) le_rfl hu0 hu0
      · rw [interior_Ici] at hx
        exact (hderiv x (by linarith [hx.out])).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hx
        have h1x : 0 < 1 + x := by linarith [hx.out]
        rw [(hderiv x (by linarith [hx.out])).deriv, hdiv x h1x.ne']
        exact div_nonneg (mul_nonneg hx.out.le (by linarith [hx.out])) h1x.le
  dsimp only [f] at hnonneg; linarith

/-- Elementary concavity upper bound $\log(1 + u) \le u$ for all $u > -1$. -/
theorem log_one_add_le_self {u : ℝ} (hu : -1 < u) : Real.log (1 + u) ≤ u := by
  simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)

/-- Logarithmic comparison inequality for finite Euler product ratios. -/
theorem log_euler_ratio_ge {P : Finset ℕ} {u v w : ℕ → ℝ}
    (hu : ∀ p ∈ P, 0 ≤ u p)
    (hv : ∀ p ∈ P, -(1 / 2 : ℝ) ≤ v p / (1 + u p))
    (hw : ∀ p ∈ P, -1 < w p / (1 + u p)) :
    ∑ p ∈ P, ((v p - w p) / (1 + u p) - (v p / (1 + u p)) ^ 2) ≤
      Real.log (∏ p ∈ P, ((1 + u p + v p) / (1 + u p + w p))) := by
  have hpos_parts : ∀ p ∈ P,
      0 < 1 + u p ∧ 0 < 1 + v p / (1 + u p) ∧ 0 < 1 + w p / (1 + u p) :=
    fun p hp ↦ ⟨by linarith [hu p hp], by linarith [hv p hp], by linarith [hw p hp]⟩
  have hterm_pos : ∀ p ∈ P, (1 + u p + v p) / (1 + u p + w p) ≠ 0 := fun p hp ↦ by
    obtain ⟨h1u, h1v, h1w⟩ := hpos_parts p hp
    have hnum : 0 < 1 + u p + v p := by
      have : (1 + v p / (1 + u p)) * (1 + u p) = 1 + u p + v p := by field_simp [h1u.ne']
      nlinarith
    have hden : 0 < 1 + u p + w p := by
      have : (1 + w p / (1 + u p)) * (1 + u p) = 1 + u p + w p := by field_simp [h1u.ne']
      nlinarith
    exact div_ne_zero hnum.ne' hden.ne'
  rw [Real.log_prod hterm_pos]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  obtain ⟨h1u, h1v, h1w⟩ := hpos_parts p hp
  have hratio : (1 + u p + v p) / (1 + u p + w p) =
      (1 + v p / (1 + u p)) / (1 + w p / (1 + u p)) := by field_simp [h1u.ne']
  rw [hratio, Real.log_div h1v.ne' h1w.ne']
  have hlow := sub_sq_le_log_one_add (hv p hp)
  have hhigh := log_one_add_le_self (hw p hp)
  have halg : (v p - w p) / (1 + u p) - (v p / (1 + u p)) ^ 2 =
      (v p / (1 + u p) - (v p / (1 + u p)) ^ 2) - w p / (1 + u p) := by ring
  linarith

end SquarefreeMultiplicative

/-! ### Polynomial Sign-Alignment Inequalities -/

section SignAlignment

/-- When $x y \le 0$, the symmetric triple product $x y (x + y)^2$ is nonpositive. -/
theorem mul_sq_add_nonpos_of_mul_nonpos (x y : ℝ) (h : x * y ≤ 0) :
    x * y * (x + y) ^ 2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x + y))

/-- Counterexample showing individual asymmetric triple products $x y^2 (x + y)$ can be strictly
positive even when $x y < 0$. -/
theorem exists_mul_nonpos_and_indiv_pos :
    ∃ x y : ℝ, x * y < 0 ∧ 0 < x * y ^ 2 * (x + y) :=
  ⟨2, -1, by norm_num⟩

/-- Right-asymmetric polynomial sign-alignment inequality: for $|x|, |y| \le M$ ($M > 0$),
$(x y)^3 (x + y)^2 \le 2 M^4 \cdot \mathbf{1}_{x y > 0}\, x y^2 (x + y)$. -/
theorem cube_mul_add_sq_le_indiv_right {x y M : ℝ} (hM : 0 < M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (x * y) ^ 3 * (x + y) ^ 2 ≤
      2 * M ^ 4 * (if 0 < x * y then x * y ^ 2 * (x + y) else 0) := by
  by_cases hxy : 0 < x * y
  · rw [ite_eq_left hxy]
    have hM_nn : 0 ≤ M := hM.le
    have hindiv_nn : 0 ≤ x * y ^ 2 * (x + y) := by
      have heq : x * y ^ 2 * (x + y) = y ^ 2 * (x ^ 2 + x * y) := by ring
      rw [heq]; exact mul_nonneg (sq_nonneg y) (add_nonneg (sq_nonneg x) hxy.le)
    have hfac_le : x ^ 2 * y * (x + y) ≤ 2 * M ^ 4 := by
      have hx2 : x ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn])
      have hy2 : y ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn])
      have hxy_le : x * y ≤ M ^ 2 :=
        (le_abs_self _).trans ((abs_mul x y).symm ▸
          (mul_le_mul hx hy (abs_nonneg y) hM_nn).trans_eq (sq M).symm)
      calc x ^ 2 * y * (x + y) = x ^ 2 * (x * y + y ^ 2) := by ring
        _ ≤ M ^ 2 * (M ^ 2 + M ^ 2) :=
            mul_le_mul hx2 (add_le_add hxy_le hy2) (add_nonneg hxy.le (sq_nonneg y)) (sq_nonneg M)
        _ = 2 * M ^ 4 := by ring
    calc (x * y) ^ 3 * (x + y) ^ 2
        = (x ^ 2 * y * (x + y)) * (x * y ^ 2 * (x + y)) := by ring
      _ ≤ (2 * M ^ 4) * (x * y ^ 2 * (x + y)) := mul_le_mul_of_nonneg_right hfac_le hindiv_nn
  · rw [ite_eq_right hxy, mul_zero]
    have heq : (x * y) ^ 3 * (x + y) ^ 2 = (x * y) ^ 2 * (x * y * (x + y) ^ 2) := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x * y))
      (mul_sq_add_nonpos_of_mul_nonpos x y (le_of_not_gt hxy))

/-- Left-asymmetric polynomial sign-alignment inequality: for $|x|, |y| \le M$ ($M > 0$),
$(x y)^3 (x + y)^2 \le 2 M^4 \cdot \mathbf{1}_{x y > 0}\, x^2 y (x + y)$. -/
theorem cube_mul_add_sq_le_indiv_left {x y M : ℝ} (hM : 0 < M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (x * y) ^ 3 * (x + y) ^ 2 ≤
      2 * M ^ 4 * (if 0 < x * y then x ^ 2 * y * (x + y) else 0) := by
  have h := cube_mul_add_sq_le_indiv_right hM hy hx
  have h1 : (y * x) ^ 3 * (y + x) ^ 2 = (x * y) ^ 3 * (x + y) ^ 2 := by ring
  have h3 : y * x ^ 2 * (y + x) = x ^ 2 * y * (x + y) := by ring
  rwa [h1, mul_comm y x, h3] at h

end SignAlignment

end AnalyticNumberTheory
