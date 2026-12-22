module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Dirichlet's Hyperbola Method and Divisor Summatory Asymptotics

This module develops Dirichlet's hyperbola method and the resulting asymptotic formulas for the
summatory functions of the divisor counting function $d(n) = \sigma_0(n)$ and its reciprocal
$d(n) / n$ (Apostol, *Introduction to Analytic Number Theory*, Theorem 3.3 and Chapter 3,
Exercise 2), using only standard Lean axioms:

1. **Sharp $O(1 / n)$ error for harmonic numbers**: proves the two-sided strict remainder bounds
   $0 < H_n - \log n - \gamma < n^{-1}$ for every $n \ge 1$ from the monotonicity of
   `Real.eulerMascheroniSeq` and `Real.eulerMascheroniSeq'`.
2. **Hyperbola divisor lattice finset and Dirichlet's hyperbola identity**: defines the
   1-indexed lattice finset `Nat.hyperbolaFinset t = {(x, y) ∈ [1, t]^2 | x y ≤ t}`, establishes
   the general divisor-weighted summation bijection
   `∑ p ∈ hyperbolaFinset t, f (p.1 * p.2) = ∑ m ∈ Icc 1 t, σ_0(m) • f m` (yielding both the
   lattice-point count and the reciprocal product sum), and proves Dirichlet's hyperbola identity
   $\sum_{m=1}^{t} d(m) + \lfloor \sqrt{t} \rfloor^2 = 2 \sum_{x=1}^{\lfloor \sqrt{t} \rfloor}
   \lfloor t / x \rfloor$.
3. **Divisor summatory asymptotic**: deduces the $O(\sqrt{t})$ error estimate
   $|\sum_{m=1}^{t} d(m) - (t \log t + (2\gamma - 1) t)| \le C \sqrt{t}$ for all $t \ge 1$.
4. **Reciprocal divisor summatory asymptotic**: applies Abel summation by parts, a telescoping
   square-root remainder bound, and integral comparison on $\log x / x$ to prove
   $|\sum_{m=1}^{t} d(m) / m - ((\log t)^2 / 2 + 2 \gamma \log t)| \le C$ for all $t \ge 1$.
5. **Concrete evaluation witnesses**: explicitly evaluates `hyperbolaFinset 4`, its cardinality,
   the divisor summatory identity at $t = 4$, and the reciprocal divisor sum at $t = 4$.

## Main declarations

* `Real.harmonic_sub_log_sub_eulerMascheroni_pos`,
  `Real.harmonic_sub_log_sub_eulerMascheroni_lt`,
  `Real.abs_harmonic_sub_log_sub_eulerMascheroni_lt`,
  `Real.harmonic_one_sub_log_sub_eulerMascheroni`: sharp two-sided $O(1/n)$ error estimate for
  harmonic numbers minus $\log n + \gamma$ and its witness at $n = 1$.
* `Nat.hyperbolaFinset`, `Nat.hyperbolaFinset_def`, `Nat.mem_hyperbolaFinset`,
  `Nat.hyperbolaFinset_zero`, `Nat.hyperbolaFinset_one`, `Nat.hyperbolaFinset_mono`,
  `Nat.swap_mem_hyperbolaFinset`: hyperbola lattice finset and its basic membership API.
* `Nat.sum_hyperbolaFinset_eq_sum_Icc`, `Nat.card_hyperbolaFinset_eq_sum_Icc`,
  `Nat.sum_hyperbolaFinset_inv_eq_sum_Icc`, `Nat.sum_Icc_card_divisors_hyperbola`:
  lattice-divisor correspondences and Dirichlet's hyperbola identity.
* `Nat.exists_abs_sum_Icc_card_divisors_sub_le`: Dirichlet's $O(\sqrt{t})$ asymptotic formula for
  $\sum_{m=1}^{t} d(m)$.
* `Nat.exists_abs_sum_Icc_card_divisors_div_sub_le`: bounded-error asymptotic formula for
  $\sum_{m=1}^{t} d(m) / m$.
* `Nat.hyperbolaFinset_four`, `Nat.card_hyperbolaFinset_four`,
  `Nat.sum_Icc_card_divisors_four`, `Nat.sum_Icc_card_divisors_hyperbola_four`,
  `Nat.sum_Icc_card_divisors_div_four`, `Nat.sum_hyperbolaFinset_inv_four`: concrete evaluation
  witnesses at $t = 4$.

## References

* Pat Devlin, Paulina Trifonova, *Combinatorial games played randomly: Chomp and nim*,
  arXiv:2401.16670 (2024) (source licensed under CC BY 4.0).
-/

public section

private lemma log_succ_sub_log_lt {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x < x⁻¹ := by
  rw [← Real.log_div (by positivity) hx.ne']
  have hdiv : (x + 1) / x = 1 + x⁻¹ := by field_simp [hx.ne']
  rw [hdiv]
  have hne : 1 + x⁻¹ ≠ 1 := fun h ↦ (inv_pos.mpr hx).ne' (by linarith)
  linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + x⁻¹) hne]

/-! ### Sharp $O(1 / n)$ Error for Harmonic Numbers -/

namespace Real

section HarmonicError

/-- For every `n ≥ 1`, the remainder `harmonic n - log n - γ` is strictly positive. -/
theorem harmonic_sub_log_sub_eulerMascheroni_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant := by
  have hn0 : n ≠ 0 := by omega
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq', hn0, ite_false] at hlt
  linarith

/-- For every `n ≥ 1`, the remainder `harmonic n - log n - γ` is strictly less than `n⁻¹`. -/
theorem harmonic_sub_log_sub_eulerMascheroni_lt {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant < (n : ℝ)⁻¹ := by
  have hlt : (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) < Real.eulerMascheroniConstant := by
    simpa [Real.eulerMascheroniSeq] using Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hlog := log_succ_sub_log_lt (by positivity : (0 : ℝ) < (n : ℝ))
  linarith

/-- Absolute-value $O(1 / n)$ bound for `harmonic n - log n - γ` when `1 ≤ n`. -/
theorem abs_harmonic_sub_log_sub_eulerMascheroni_lt {n : ℕ} (hn : 1 ≤ n) :
    |(harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant| < (n : ℝ)⁻¹ := by
  rw [abs_of_pos (harmonic_sub_log_sub_eulerMascheroni_pos hn)]
  exact harmonic_sub_log_sub_eulerMascheroni_lt hn

/-- Exact evaluation and sharp bounds at `n = 1`. -/
theorem harmonic_one_sub_log_sub_eulerMascheroni :
    (harmonic 1 : ℝ) - Real.log (1 : ℕ) - Real.eulerMascheroniConstant =
        1 - Real.eulerMascheroniConstant ∧
      0 < (harmonic 1 : ℝ) - Real.log (1 : ℕ) - Real.eulerMascheroniConstant ∧
      (harmonic 1 : ℝ) - Real.log (1 : ℕ) - Real.eulerMascheroniConstant < ((1 : ℕ) : ℝ)⁻¹ := by
  refine ⟨by norm_num [harmonic_succ, harmonic_zero], ?_, ?_⟩
  · exact harmonic_sub_log_sub_eulerMascheroni_pos le_rfl
  · exact harmonic_sub_log_sub_eulerMascheroni_lt le_rfl

end HarmonicError

end Real

/-! ### Hyperbola Divisor Lattice Finset and Dirichlet's Hyperbola Identity -/

namespace Nat

section HyperbolaFinset

/-- The finite lattice of positive integer pairs `(x, y)` lying under the hyperbola
`x * y ≤ t`. -/
def hyperbolaFinset (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun p ↦ p.1 * p.2 ≤ t

/-- Definitional unfolding of `Nat.hyperbolaFinset`. -/
theorem hyperbolaFinset_def (t : ℕ) :
    hyperbolaFinset t =
      (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun p ↦ p.1 * p.2 ≤ t := by rfl

/-- Membership characterization for `Nat.hyperbolaFinset`: `(x, y) ∈ hyperbolaFinset t` if
and only if `1 ≤ x`, `1 ≤ y`, and `x * y ≤ t`. -/
@[simp, grind =]
theorem mem_hyperbolaFinset {t : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolaFinset t ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ t := by
  rw [hyperbolaFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy⟩
    exact ⟨hx1, hy1, hxy⟩
  · rintro ⟨hx1, hy1, hxy⟩
    refine ⟨⟨⟨hx1, ?_⟩, ⟨hy1, ?_⟩⟩, hxy⟩
    · exact le_trans (by simpa using Nat.mul_le_mul_left p.1 hy1) hxy
    · exact le_trans (by simpa using Nat.mul_le_mul_right p.2 hx1) hxy

/-- At `t = 0`, the hyperbola lattice finset is empty. -/
@[simp, grind =]
theorem hyperbolaFinset_zero : hyperbolaFinset 0 = ∅ := by
  ext p
  simp only [mem_hyperbolaFinset, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hy, hxy⟩
  nlinarith

/-- At `t = 1`, the hyperbola lattice finset is the singleton `{(1, 1)}`. -/
@[simp, grind =]
theorem hyperbolaFinset_one : hyperbolaFinset 1 = {(1, 1)} := by
  ext ⟨x, y⟩
  simp only [mem_hyperbolaFinset, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    omega

/-- Monotonicity of `Nat.hyperbolaFinset` in `t`. -/
theorem hyperbolaFinset_mono {s t : ℕ} (hst : s ≤ t) :
    hyperbolaFinset s ⊆ hyperbolaFinset t := by
  intro p hp
  rw [mem_hyperbolaFinset] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans hst⟩

/-- Coordinate swap preserves membership in `Nat.hyperbolaFinset t`. -/
theorem swap_mem_hyperbolaFinset {t : ℕ} {p : ℕ × ℕ} :
    (p.2, p.1) ∈ hyperbolaFinset t ↔ p ∈ hyperbolaFinset t := by
  simp only [mem_hyperbolaFinset, mul_comm]
  tauto

/-- Grouping lattice points `(x, y)` in `hyperbolaFinset t` by their product `m = x * y` expresses
any product-dependent sum as a divisor-weighted sum over `m ∈ Icc 1 t`. -/
theorem sum_hyperbolaFinset_eq_sum_Icc {M : Type*} [AddCommMonoid M] (t : ℕ) (f : ℕ → M) :
    ∑ p ∈ hyperbolaFinset t, f (p.1 * p.2) =
      ∑ m ∈ Finset.Icc 1 t, ArithmeticFunction.sigma 0 m • f m := by
  have hsigma :
      ∑ q ∈ (Finset.Icc 1 t).sigma Nat.divisors, f q.1 =
        ∑ m ∈ Finset.Icc 1 t, ArithmeticFunction.sigma 0 m • f m := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [ArithmeticFunction.sigma_zero_apply]
  rw [← hsigma]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) (fun q _ ↦ (q.2, q.1 / q.2))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [mem_hyperbolaFinset] at hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    have hmul_pos : 0 < p.1 * p.2 := Nat.mul_pos hp.1 hp.2.1
    exact ⟨⟨hmul_pos, hp.2.2⟩, ⟨dvd_mul_right p.1 p.2, hmul_pos.ne'⟩⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hm1, hmt⟩, ⟨hdvd, _⟩⟩
    have hd_pos : 0 < q.2 := Nat.pos_of_dvd_of_pos hdvd hm1
    have hq_pos : 0 < q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hd_pos
    rw [mem_hyperbolaFinset]
    exact ⟨hd_pos, hq_pos, (Nat.mul_div_cancel' hdvd).symm ▸ hmt⟩
  · intro p hp
    rw [mem_hyperbolaFinset] at hp
    exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 hp.1)
  · intro q hq
    rw [Finset.mem_sigma, Nat.mem_divisors] at hq
    exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)

/-- The cardinality of `hyperbolaFinset t` equals `∑ m ∈ Icc 1 t, σ_0 m`. -/
theorem card_hyperbolaFinset_eq_sum_Icc (t : ℕ) :
    (hyperbolaFinset t).card = ∑ m ∈ Finset.Icc 1 t, ArithmeticFunction.sigma 0 m := by
  simpa using sum_hyperbolaFinset_eq_sum_Icc t (fun _ ↦ (1 : ℕ))

/-- Summing `(x * y)⁻¹` over `(x, y) ∈ hyperbolaFinset t` equals `∑ m ∈ Icc 1 t, σ_0 m / m`. -/
theorem sum_hyperbolaFinset_inv_eq_sum_Icc (t : ℕ) :
    ∑ p ∈ hyperbolaFinset t, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ =
      ∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ) := by
  have h := sum_hyperbolaFinset_eq_sum_Icc t (fun m : ℕ ↦ (m : ℝ)⁻¹)
  simp only [Nat.cast_mul, nsmul_eq_mul, ← div_eq_mul_inv] at h
  exact h

/-- **Dirichlet's hyperbola identity**: for every `t : ℕ`,
`∑ m ∈ Icc 1 t, σ_0 m + (Nat.sqrt t) ^ 2 = 2 * ∑ x ∈ Icc 1 (Nat.sqrt t), t / x`. -/
theorem sum_Icc_card_divisors_hyperbola (t : ℕ) :
    ∑ m ∈ Finset.Icc 1 t, ArithmeticFunction.sigma 0 m + (Nat.sqrt t) ^ 2 =
      2 * ∑ x ∈ Finset.Icc 1 (Nat.sqrt t), t / x := by
  set s := Nat.sqrt t
  let A : Finset (ℕ × ℕ) := (hyperbolaFinset t).filter fun p ↦ p.1 ≤ s
  let B : Finset (ℕ × ℕ) := (hyperbolaFinset t).filter fun p ↦ p.2 ≤ s
  have hunion : A ∪ B = hyperbolaFinset t := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h1 : p.1 ≤ s
      · exact Or.inl ⟨hp, h1⟩
      · refine Or.inr ⟨hp, ?_⟩
        by_contra h2
        have hmem := mem_hyperbolaFinset.mp hp
        have hsq : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        have hlt : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
        omega
  have hinter : A ∩ B = Finset.Icc 1 s ×ˢ Finset.Icc 1 s := by
    ext p
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_hyperbolaFinset]
    constructor
    · rintro ⟨⟨⟨hx1, hy1, _⟩, hxs⟩, ⟨_, hys⟩⟩
      exact ⟨⟨hx1, hxs⟩, ⟨hy1, hys⟩⟩
    · rintro ⟨⟨hx1, hxs⟩, ⟨hy1, hys⟩⟩
      have hxy : p.1 * p.2 ≤ t := (Nat.mul_le_mul hxs hys).trans (Nat.sqrt_le t)
      exact ⟨⟨⟨hx1, hy1, hxy⟩, hxs⟩, ⟨⟨hx1, hy1, hxy⟩, hys⟩⟩
  have hcard_inter : (A ∩ B).card = s ^ 2 := by
    rw [hinter, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  have hcard_AB : A.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter] at hp ⊢
      exact ⟨swap_mem_hyperbolaFinset.mpr hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [A, B, Finset.mem_filter] at hp ⊢
      exact ⟨(p.2, p.1), ⟨swap_mem_hyperbolaFinset.mpr hp.1, hp.2⟩, Prod.ext rfl rfl⟩
  have hcard_A : A.card = ∑ x ∈ Finset.Icc 1 s, t / x := by
    let slice : ℕ → Finset (ℕ × ℕ) := fun x ↦ {x} ×ˢ Finset.Icc 1 (t / x)
    have hA_eq : A = (Finset.Icc 1 s).biUnion slice := by
      ext ⟨x, y⟩
      simp only [A, slice, Finset.mem_filter, mem_hyperbolaFinset, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hy1, hxy⟩, hxs⟩
        exact ⟨x, ⟨hx1, hxs⟩, rfl, hy1,
          (Nat.le_div_iff_mul_le hx1).mpr (by simpa [mul_comm] using hxy)⟩
      · rintro ⟨x', ⟨hx1, hxs⟩, rfl, hy1, hyt⟩
        exact ⟨⟨hx1, hy1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hx1).mp hyt⟩, hxs⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 s : Set ℕ) slice := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [slice, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact hne (hp₁.1.symm.trans hp₂.1)
    rw [hA_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [slice]
  have hcomb := Finset.card_union_add_card_inter A B
  rw [hunion, hcard_inter, ← hcard_AB, hcard_A, card_hyperbolaFinset_eq_sum_Icc] at hcomb
  omega

end HyperbolaFinset

/-! ### Divisor Summatory Asymptotic (Dirichlet Hyperbola Method) -/

section DivisorAsymptotic

private lemma div_sub_natDiv_bounds (t x : ℕ) (hx : 1 ≤ x) :
    0 ≤ (t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ) ∧
      (t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ) ≤ 1 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have h1 : x * (t / x) ≤ t := Nat.mul_div_le t x
  have h2 : t < x * (t / x + 1) := Nat.lt_mul_div_succ t (by omega)
  have h1r : (x : ℝ) * ((t / x : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
  have h2r : (t : ℝ) < (x : ℝ) * (((t / x : ℕ) : ℝ) + 1) := by exact_mod_cast h2
  have hle : ((t / x : ℕ) : ℝ) ≤ (t : ℝ) / (x : ℝ) := (le_div_iff₀' hx_pos).mpr h1r
  have hlt : (t : ℝ) / (x : ℝ) < ((t / x : ℕ) : ℝ) + 1 := (div_lt_iff₀' hx_pos).mpr h2r
  constructor <;> linarith

/-- **Dirichlet's divisor summatory asymptotic**: there exists `C > 0` such that for all `t ≥ 1`,
`|∑ m ∈ Icc 1 t, σ_0 m - (t * log t + (2 * γ - 1) * t)| ≤ C * √t`. -/
theorem exists_abs_sum_Icc_card_divisors_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      |(∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ)) -
          ((t : ℝ) * Real.log t + (2 * Real.eulerMascheroniConstant - 1) * t)| ≤
        C * Real.sqrt t := by
  refine ⟨8, by norm_num, fun t ht ↦ ?_⟩
  set s : ℕ := Nat.sqrt t
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) ht_pos.le]
    have hsq : (s : ℝ) * (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le t
    linarith [sq (s : ℝ)]
  have hsqrt_lt_succ : Real.sqrt t < (s : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
    have hltr : (t : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hlt
    linarith [sq ((s : ℝ) + 1)]
  have hid : (∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ)) =
      2 * (∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (s : ℝ) ^ 2 := by
    have hnat := Nat.sum_Icc_card_divisors_hyperbola t
    have hreal :
        (∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ)) + (s : ℝ) ^ 2 =
          2 * (∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hfloor_err :
      |(∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ)| ≤ Real.sqrt t := by
    have hharm : (harmonic s : ℝ) = ∑ x ∈ Finset.Icc 1 s, (x : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [hharm, Finset.mul_sum]
    have hdiff :
        (t : ℝ) * (∑ x ∈ Finset.Icc 1 s, (x : ℝ)⁻¹) -
            (∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) =
          ∑ x ∈ Finset.Icc 1 s, ((t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [div_eq_mul_inv]
    rw [Finset.mul_sum] at hdiff
    have hsum_nonneg : 0 ≤ ∑ x ∈ Finset.Icc 1 s, ((t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun x hx ↦ (div_sub_natDiv_bounds t x (Finset.mem_Icc.mp hx).1).1
    have hsum_le :
        ∑ x ∈ Finset.Icc 1 s, ((t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ)) ≤ (s : ℝ) := by
      calc ∑ x ∈ Finset.Icc 1 s, ((t : ℝ) / (x : ℝ) - ((t / x : ℕ) : ℝ))
          ≤ ∑ _x ∈ Finset.Icc 1 s, (1 : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ (div_sub_natDiv_bounds t x (Finset.mem_Icc.mp hx).1).2
        _ = (s : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc]
    rw [abs_sub_comm, hdiff, abs_of_nonneg hsum_nonneg]
    exact hsum_le.trans hs_le_sqrt
  have hlog_sqrt_diff :
      0 ≤ Real.log (Real.sqrt t) - Real.log (s : ℝ) ∧
        Real.log (Real.sqrt t) - Real.log (s : ℝ) < (s : ℝ)⁻¹ := by
    have hle : 0 ≤ Real.log (Real.sqrt t) - Real.log (s : ℝ) := by
      linarith [Real.log_le_log hs_pos hs_le_sqrt]
    have hlt1 := Real.log_lt_log hsqrt_pos hsqrt_lt_succ
    have hlt2 := log_succ_sub_log_lt hs_pos
    exact ⟨hle, by linarith⟩
  have hharm_sqrt_err :
      |(harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant| ≤
        (s : ℝ)⁻¹ := by
    have h1 := Real.harmonic_sub_log_sub_eulerMascheroni_pos hs1
    have h2 := Real.harmonic_sub_log_sub_eulerMascheroni_lt hs1
    rw [abs_le]
    constructor <;> linarith [hlog_sqrt_diff.1, hlog_sqrt_diff.2]
  have hlog_t : Real.log (t : ℝ) = 2 * Real.log (Real.sqrt t) := by
    have hsq : (Real.sqrt t) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
    calc Real.log (t : ℝ) = Real.log ((Real.sqrt t) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
  have ht_div_s : (t : ℝ) / (s : ℝ) ≤ 2 * Real.sqrt t := by
    rw [div_le_iff₀ hs_pos]
    have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have h2s : Real.sqrt t ≤ 2 * (s : ℝ) := by linarith
    calc (t : ℝ) = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
      _ ≤ Real.sqrt t * (2 * (s : ℝ)) := by gcongr
      _ = 2 * Real.sqrt t * (s : ℝ) := by ring
  have hsq_err : |(t : ℝ) - (s : ℝ) ^ 2| ≤ 2 * Real.sqrt t := by
    have hle1 : (s : ℝ) ^ 2 ≤ (t : ℝ) := by
      have : (s : ℝ) * (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le t
      linarith [sq (s : ℝ)]
    have hle2 : (t : ℝ) - (s : ℝ) ^ 2 ≤ 2 * (s : ℝ) := by
      have hlt : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
      have hr : (t : ℝ) ≤ (s : ℝ) * (s : ℝ) + 2 * (s : ℝ) := by
        exact_mod_cast (by nlinarith : t ≤ s * s + 2 * s)
      linarith [sq (s : ℝ)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hmain :
      (∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ)) -
          ((t : ℝ) * Real.log t + (2 * Real.eulerMascheroniConstant - 1) * t) =
        2 * ((∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ)) +
          2 * (t : ℝ) *
            ((harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant) +
          ((t : ℝ) - (s : ℝ) ^ 2) := by
    rw [hid, hlog_t]; ring
  have hterm1 :
      |2 * ((∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ))| ≤
        2 * Real.sqrt t := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm2 :
      |2 * (t : ℝ) *
          ((harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant)| ≤
        4 * Real.sqrt t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (t : ℝ))]
    calc 2 * (t : ℝ) *
          |(harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant|
        ≤ 2 * (t : ℝ) * (s : ℝ)⁻¹ := by gcongr
      _ = 2 * ((t : ℝ) / (s : ℝ)) := by rw [div_eq_mul_inv]; ring
      _ ≤ 2 * (2 * Real.sqrt t) := by gcongr
      _ = 4 * Real.sqrt t := by ring
  rw [hmain]
  calc |2 * ((∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ)) +
          2 * (t : ℝ) *
            ((harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant) +
          ((t : ℝ) - (s : ℝ) ^ 2)|
      ≤ |2 * ((∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ)) +
            2 * (t : ℝ) *
              ((harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant)| +
          |(t : ℝ) - (s : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ |2 * ((∑ x ∈ Finset.Icc 1 s, ((t / x : ℕ) : ℝ)) - (t : ℝ) * (harmonic s : ℝ))| +
          |2 * (t : ℝ) *
            ((harmonic s : ℝ) - Real.log (Real.sqrt t) - Real.eulerMascheroniConstant)| +
          |(t : ℝ) - (s : ℝ) ^ 2| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * Real.sqrt t + 4 * Real.sqrt t + 2 * Real.sqrt t := by gcongr
    _ = 8 * Real.sqrt t := by ring

end DivisorAsymptotic

/-! ### Reciprocal Divisor Summatory Asymptotic (Abel Summation) -/

section ReciprocalAsymptotic

private lemma abel_summation_Icc (a b : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t) :
    ∑ m ∈ Finset.Icc 1 t, a m * b m =
      (∑ k ∈ Finset.Icc 1 t, a k) * b t +
        ∑ m ∈ Finset.Ico 1 t, (∑ k ∈ Finset.Icc 1 m, a k) * (b m - b (m + 1)) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Ico_succ_top ht]
    ring

private lemma sqrt_div_mul_succ_le_telescoping (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) ≤
      2 * ((Real.sqrt m)⁻¹ - (Real.sqrt (m + 1))⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsn_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr hm1_pos
  have hsm_sq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hsn_sq : Real.sqrt (m + 1) * Real.sqrt (m + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt hm1_pos.le
  have hsm_le_sn : Real.sqrt m ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff_mul :
      (Real.sqrt (m + 1) - Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) = 1 := by
    nlinarith [hsm_sq, hsn_sq]
  have hprod_le : Real.sqrt m * Real.sqrt (m + 1) ≤ (m : ℝ) + 1 := by
    calc Real.sqrt m * Real.sqrt (m + 1)
        ≤ Real.sqrt (m + 1) * Real.sqrt (m + 1) := by gcongr
      _ = (m : ℝ) + 1 := hsn_sq
  have hkey :
      Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m) ≤ 2 * ((m : ℝ) + 1) := by
    linarith [hsn_sq, hprod_le]
  have hinv_diff :
      (Real.sqrt m)⁻¹ - (Real.sqrt (m + 1))⁻¹ =
        (Real.sqrt (m + 1) - Real.sqrt m) / (Real.sqrt m * Real.sqrt (m + 1)) := by
    field_simp [hsm_pos.ne', hsn_pos.ne']
  rw [hinv_diff, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.sqrt m * (Real.sqrt m * Real.sqrt (m + 1))
      = (m : ℝ) * Real.sqrt (m + 1) := by rw [← mul_assoc, hsm_sq]
    _ = (m : ℝ) * Real.sqrt (m + 1) *
          ((Real.sqrt (m + 1) - Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m)) := by
        rw [hdiff_mul, mul_one]
    _ = (m : ℝ) * (Real.sqrt (m + 1) - Real.sqrt m) *
          (Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)) := by ring
    _ ≤ (m : ℝ) * (Real.sqrt (m + 1) - Real.sqrt m) * (2 * ((m : ℝ) + 1)) := by
        have hsub_nonneg : 0 ≤ Real.sqrt (m + 1) - Real.sqrt m := sub_nonneg.mpr hsm_le_sn
        gcongr
    _ = 2 * (Real.sqrt (m + 1) - Real.sqrt m) * ((m : ℝ) * ((m : ℝ) + 1)) := by ring

private lemma sum_Ico_sqrt_div_mul_succ_le (t : ℕ) (ht : 1 ≤ t) :
    ∑ m ∈ Finset.Ico 1 t, Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 2 := by
  have htele :
      ∑ m ∈ Finset.Ico 1 t, ((Real.sqrt m)⁻¹ - (Real.sqrt (m + 1))⁻¹) =
        (Real.sqrt 1)⁻¹ - (Real.sqrt t)⁻¹ := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [Finset.sum_Ico_succ_top ht, ih]
      push_cast
      ring
  have hle :
      ∑ m ∈ Finset.Ico 1 t, Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) ≤
        2 * ∑ m ∈ Finset.Ico 1 t, ((Real.sqrt m)⁻¹ - (Real.sqrt (m + 1))⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ sqrt_div_mul_succ_le_telescoping m (Finset.mem_Ico.mp hm).1
  rw [htele, Real.sqrt_one, inv_one] at hle
  have hnonneg : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
  linarith

private lemma log_le_two_sqrt (m : ℕ) (hm : 1 ≤ m) :
    Real.log m ≤ 2 * Real.sqrt m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hlog : Real.log m = 2 * Real.log (Real.sqrt m) := by
    calc Real.log (m : ℝ) = Real.log ((Real.sqrt m) ^ 2) := by rw [Real.sq_sqrt hm_pos.le]
      _ = 2 * Real.log (Real.sqrt m) := by rw [Real.log_pow]; norm_num
  have hle1 : Real.log (Real.sqrt m) ≤ Real.sqrt m - 1 := Real.log_le_sub_one_of_pos hsm_pos
  linarith

private lemma antitoneOn_log_div_Ici_three :
    AntitoneOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (3 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (3 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.div
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by have : (3 : ℝ) ≤ x := hx; linarith))
      continuousOn_id fun x hx ↦ ne_of_gt (by have : (3 : ℝ) ≤ x := hx; linarith)
  · intro x hx
    have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hx_pos : 0 < x := by linarith
    exact ((Real.differentiableAt_log hx_pos.ne').div differentiableAt_id
      hx_pos.ne').differentiableWithinAt
  · intro x hx
    have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hx_pos : 0 < x := by linarith
    have hderiv :
        HasDerivAt (fun y : ℝ ↦ Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
      have h := HasDerivAt.div (c := Real.log) (d := fun y : ℝ ↦ y)
        (Real.hasDerivAt_log hx_pos.ne') (hasDerivAt_id x) hx_pos.ne'
      have heq : (x⁻¹ * x - Real.log x * 1) / x ^ 2 = (1 - Real.log x) / x ^ 2 := by
        field_simp [hx_pos.ne']
      exact heq ▸ h
    rw [hderiv.deriv]
    have hexp : Real.exp 1 < x := Real.exp_one_lt_d9.trans (by linarith)
    have h1_lt_log : 1 < Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) hexp
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

private lemma integral_log_div_three (t : ℕ) (ht : 3 ≤ t) :
    ∫ x in (3 : ℝ)..(t : ℝ), Real.log x / x =
      (Real.log t) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 := by
  have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / x) (Set.uIcc 3 t) := by
    rw [Set.uIcc_of_le ht3]
    refine ContinuousOn.div
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
      continuousOn_id fun x hx ↦ ne_of_gt (by linarith [hx.1])
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ (Real.log x) ^ 2 / 2)
    (fun x hx ↦ ?_) hcont.intervalIntegrable
  rw [Set.uIcc_of_le ht3] at hx
  have hx_pos : 0 < x := by linarith [hx.1]
  have h := ((Real.hasDerivAt_log hx_pos.ne').pow 2).div_const 2
  have heq : ↑(2 : ℕ) * Real.log x ^ (2 - 1) * x⁻¹ / 2 = Real.log x / x := by
    norm_num
    field_simp [hx_pos.ne']
  exact heq ▸ h

private lemma abs_sum_Ico_log_div_succ_sub_sq_le (t : ℕ) (ht : 1 ≤ t) :
    |∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) - (Real.log t) ^ 2 / 2| ≤ 8 := by
  rcases lt_or_ge t 3 with ht3 | ht3
  · have hsum0 : ∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) = 0 := by
      interval_cases t <;> simp
    rw [hsum0, zero_sub, abs_neg]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
    have hlog_le : Real.log t ≤ 1 := by
      have ht_le2 : (t : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp ht3
      linarith [Real.log_le_sub_one_of_pos ht_pos]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have hdiff_sum :
        0 ≤ ∑ m ∈ Finset.Ico 1 t, Real.log m / (m : ℝ) -
            ∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) ∧
          ∑ m ∈ Finset.Ico 1 t, Real.log m / (m : ℝ) -
            ∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) ≤ 4 := by
      rw [← Finset.sum_sub_distrib]
      have hterm :
          ∀ m ∈ Finset.Ico 1 t,
            Real.log m / (m : ℝ) - Real.log m / ((m : ℝ) + 1) =
              Real.log m / ((m : ℝ) * ((m : ℝ) + 1)) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        field_simp [hm_pos.ne']
        ring
      rw [Finset.sum_congr rfl hterm]
      constructor
      · refine Finset.sum_nonneg fun m hm ↦ ?_
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
        have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
        positivity
      · calc ∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) * ((m : ℝ) + 1))
            ≤ ∑ m ∈ Finset.Ico 1 t, (2 * Real.sqrt m) / ((m : ℝ) * ((m : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              gcongr
              exact log_le_two_sqrt m (Finset.mem_Ico.mp hm).1
          _ = 2 * ∑ m ∈ Finset.Ico 1 t, Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ 2 * 2 := by gcongr; exact sum_Ico_sqrt_div_mul_succ_le t ht
          _ = 4 := by norm_num
    let f : ℝ → ℝ := fun x ↦ Real.log x / x
    have hf_anti : AntitoneOn f (Set.Icc ((3 : ℕ) : ℝ) (t : ℝ)) :=
      antitoneOn_log_div_Ici_three.mono (by norm_num; exact Set.Icc_subset_Ici_self)
    have hint_le : ∫ x in (3 : ℝ)..(t : ℝ), f x ≤ ∑ m ∈ Finset.Ico 3 t, f m := by
      simpa using hf_anti.integral_le_sum_Ico ht3
    have hsum_le_int :
        ∑ m ∈ Finset.Ico 3 t, f ((m : ℝ) + 1) ≤ ∫ x in (3 : ℝ)..(t : ℝ), f x := by
      simpa using hf_anti.sum_le_integral_Ico ht3
    have hf3_le : f 3 ≤ 1 := by
      simp only [f]
      have hlog3 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hsum_ub :
        ∑ m ∈ Finset.Ico 3 t, f m ≤ (∫ x in (3 : ℝ)..(t : ℝ), f x) + f 3 := by
      rcases eq_or_lt_of_le ht3 with rfl | ht4
      · simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_ofNat,
          intervalIntegral.integral_same, zero_add, f]
        exact div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
          (by norm_num : (0 : ℝ) ≤ 3)
      · have hsplit1 :
            ∑ m ∈ Finset.Ico 3 t, f (m : ℝ) = f 3 + ∑ m ∈ Finset.Ico 4 t, f (m : ℝ) := by
          simpa using Finset.sum_eq_sum_Ico_succ_bot ht4 (fun m : ℕ ↦ f (m : ℝ))
        have hshift :
            ∑ m ∈ Finset.Ico 4 t, f (m : ℝ) =
              ∑ m ∈ Finset.Ico 3 (t - 1), f ((m : ℝ) + 1) := by
          have hadd := Finset.sum_Ico_add' (fun m : ℕ ↦ f (m : ℝ)) 3 (t - 1) 1
          have h34 : 3 + 1 = 4 := rfl
          have ht1 : t - 1 + 1 = t := by omega
          rw [h34, ht1] at hadd
          rw [← hadd]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast
          rfl
        have hsub_le :
            ∑ m ∈ Finset.Ico 3 (t - 1), f ((m : ℝ) + 1) ≤
              ∑ m ∈ Finset.Ico 3 t, f ((m : ℝ) + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by simp_all; omega) ?_
          intro m hm _
          simp only [f]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
            have := (Finset.mem_Ico.mp hm).1
            exact_mod_cast (by omega : 1 ≤ m + 1)
          have : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm1
          positivity
        linarith
    have hint_val :
        ∫ x in (3 : ℝ)..(t : ℝ), f x = (Real.log t) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 := by
      simpa [f] using integral_log_div_three t ht3
    have hsplit13 :
        ∑ m ∈ Finset.Ico 1 t, Real.log m / (m : ℝ) =
          Real.log 2 / 2 + ∑ m ∈ Finset.Ico 3 t, f m := by
      have h13 : Finset.Ico 1 t = insert 1 (insert 2 (Finset.Ico 3 t)) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [h13, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Real.log_one, zero_div, zero_add, Nat.cast_ofNat]
      rfl
    have hlog2_le : 0 ≤ Real.log 2 / 2 ∧ Real.log 2 / 2 ≤ 1 := by
      have hnn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hle : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      constructor <;> linarith
    have hlog3_sq_le : 0 ≤ (Real.log 3) ^ 2 / 2 ∧ (Real.log 3) ^ 2 / 2 ≤ 2 := by
      have hnn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hle : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      constructor <;> nlinarith
    rw [abs_le]
    constructor <;> linarith

/-- **Reciprocal divisor summatory asymptotic**: there exists `C > 0` such that for all `t ≥ 1`,
`|∑ m ∈ Icc 1 t, σ_0 m / m - ((log t) ^ 2 / 2 + 2 * γ * log t)| ≤ C`. -/
theorem exists_abs_sum_Icc_card_divisors_div_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      |(∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ)) -
          ((Real.log t) ^ 2 / 2 + 2 * Real.eulerMascheroniConstant * Real.log t)| ≤ C := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_Icc_card_divisors_sub_le
  refine ⟨10 + 3 * C₁, by linarith, fun t ht ↦ ?_⟩
  let d : ℕ → ℝ := fun m ↦ (ArithmeticFunction.sigma 0 m : ℝ)
  let D : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, d k
  let b : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹
  let E : ℕ → ℝ := fun m ↦
    D m - ((m : ℝ) * Real.log m + (2 * Real.eulerMascheroniConstant - 1) * m)
  have hE_bound : ∀ m : ℕ, 1 ≤ m → |E m| ≤ C₁ * Real.sqrt m := fun m hm ↦ hC₁ m hm
  have habel := abel_summation_Icc d b t ht
  have hsum_lhs :
      ∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 t, d m * b m :=
    Finset.sum_congr rfl fun m _ ↦ div_eq_mul_inv _ _
  have hb_diff :
      ∀ m ∈ Finset.Ico 1 t, b m - b (m + 1) = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    simp only [b, Nat.cast_add, Nat.cast_one]
    field_simp [hm_pos.ne']
    ring
  have hsum_split :
      ∑ m ∈ Finset.Ico 1 t, D m * (b m - b (m + 1)) =
        ∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) +
          (2 * Real.eulerMascheroniConstant - 1) * ∑ m ∈ Finset.Ico 1 t, ((m : ℝ) + 1)⁻¹ +
          ∑ m ∈ Finset.Ico 1 t, E m / ((m : ℝ) * ((m : ℝ) + 1)) := by
    have hterm :
        ∀ m ∈ Finset.Ico 1 t,
          D m * (b m - b (m + 1)) =
            Real.log m / ((m : ℝ) + 1) +
              (2 * Real.eulerMascheroniConstant - 1) * ((m : ℝ) + 1)⁻¹ +
              E m / ((m : ℝ) * ((m : ℝ) + 1)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [hb_diff m hm]
      have hD : D m = (m : ℝ) * Real.log m +
          (2 * Real.eulerMascheroniConstant - 1) * m + E m := by simp only [E]; ring
      rw [hD]
      field_simp [hm_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hharm_tail :
      ∑ m ∈ Finset.Ico 1 t, ((m : ℝ) + 1)⁻¹ = (harmonic t : ℝ) - 1 := by
    have hharm : (harmonic t : ℝ) = ∑ k ∈ Finset.Icc 1 t, (k : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    have hshift :
        ∑ m ∈ Finset.Ico 1 t, ((m : ℝ) + 1)⁻¹ = ∑ k ∈ Finset.Ico 2 (t + 1), (k : ℝ)⁻¹ := by
      rw [← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ)⁻¹) 1 t 1]
      exact Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
    have h1 : Finset.Icc 1 t = insert 1 (Finset.Ico 2 (t + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hshift, hharm, h1, Finset.sum_insert (by simp)]
    norm_num
  have hDt : D t * b t = Real.log t + (2 * Real.eulerMascheroniConstant - 1) + E t / (t : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hD : D t = (t : ℝ) * Real.log t +
        (2 * Real.eulerMascheroniConstant - 1) * t + E t := by simp only [E]; ring
    simp only [b]
    rw [hD]
    field_simp [ht_pos.ne']
  have hidentity :
      ∑ m ∈ Finset.Icc 1 t, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ) -
          ((Real.log t) ^ 2 / 2 + 2 * Real.eulerMascheroniConstant * Real.log t) =
        (∑ m ∈ Finset.Ico 1 t, Real.log m / ((m : ℝ) + 1) - (Real.log t) ^ 2 / 2) +
          (2 * Real.eulerMascheroniConstant - 1) *
            ((harmonic t : ℝ) - Real.log t - Real.eulerMascheroniConstant) +
          (2 * Real.eulerMascheroniConstant - 1) * Real.eulerMascheroniConstant +
          E t / (t : ℝ) +
          ∑ m ∈ Finset.Ico 1 t, E m / ((m : ℝ) * ((m : ℝ) + 1)) := by
    rw [hsum_lhs, habel, hsum_split, hharm_tail, hDt]
    ring
  rw [hidentity]
  have herr1 := abs_sum_Ico_log_div_succ_sub_sq_le t ht
  have hgamma_lo := Real.one_half_lt_eulerMascheroniConstant
  have hgamma_hi := Real.eulerMascheroniConstant_lt_two_thirds
  have h2g1_nonneg : 0 ≤ 2 * Real.eulerMascheroniConstant - 1 := by linarith
  have herr2 :
      |(2 * Real.eulerMascheroniConstant - 1) *
          ((harmonic t : ℝ) - Real.log t - Real.eulerMascheroniConstant)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h2g1_nonneg]
    have ht_inv : ((t : ℝ)⁻¹) ≤ 1 := by rw [inv_le_one_iff₀]; right; exact_mod_cast ht
    have hrem := (Real.abs_harmonic_sub_log_sub_eulerMascheroni_lt ht).le.trans ht_inv
    nlinarith
  have herr3 :
      |(2 * Real.eulerMascheroniConstant - 1) * Real.eulerMascheroniConstant| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have herr4 : |E t / (t : ℝ)| ≤ C₁ := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hsqrt_le : Real.sqrt t ≤ (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      calc Real.sqrt t ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (t : ℝ) := Real.sqrt_sq ht_pos.le
    rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    calc |E t| ≤ C₁ * Real.sqrt t := hE_bound t ht
      _ ≤ C₁ * (t : ℝ) := by gcongr
  have herr5 : |∑ m ∈ Finset.Ico 1 t, E m / ((m : ℝ) * ((m : ℝ) + 1))| ≤ 2 * C₁ := by
    calc |∑ m ∈ Finset.Ico 1 t, E m / ((m : ℝ) * ((m : ℝ) + 1))|
        ≤ ∑ m ∈ Finset.Ico 1 t, |E m / ((m : ℝ) * ((m : ℝ) + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico 1 t, (C₁ * Real.sqrt m) / ((m : ℝ) * ((m : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hden : 0 < (m : ℝ) * ((m : ℝ) + 1) := by
            have hm1 := (Finset.mem_Ico.mp hm).1
            positivity
          rw [abs_div, abs_of_pos hden]
          exact div_le_div_of_nonneg_right (hE_bound m (Finset.mem_Ico.mp hm).1) hden.le
      _ = C₁ * ∑ m ∈ Finset.Ico 1 t, Real.sqrt m / ((m : ℝ) * ((m : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ C₁ * 2 := by gcongr; exact sum_Ico_sqrt_div_mul_succ_le t ht
      _ = 2 * C₁ := by ring
  grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le, herr1, herr2, herr3, herr4, herr5]
  linarith

end ReciprocalAsymptotic

/-! ### Concrete Evaluation Witnesses -/

section Witnesses

/-- Explicit enumeration of the hyperbola lattice `hyperbolaFinset 4`. -/
theorem hyperbolaFinset_four :
    hyperbolaFinset 4 =
      {(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1), (4, 1)} := by
  ext ⟨x, y⟩
  simp only [mem_hyperbolaFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    have hx4 : x ≤ 4 := by nlinarith
    have hy4 : y ≤ 4 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- The hyperbola lattice `hyperbolaFinset 4` has cardinality `8`. -/
theorem card_hyperbolaFinset_four : (hyperbolaFinset 4).card = 8 := by
  rw [hyperbolaFinset_four]
  decide

/-- The divisor summatory function at `t = 4` evaluates to `8`. -/
theorem sum_Icc_card_divisors_four :
    ∑ m ∈ Finset.Icc 1 4, ArithmeticFunction.sigma 0 m = 8 := by
  rw [← card_hyperbolaFinset_eq_sum_Icc, card_hyperbolaFinset_four]

/-- Concrete witness of Dirichlet's hyperbola identity at `t = 4`. -/
theorem sum_Icc_card_divisors_hyperbola_four :
    ∑ m ∈ Finset.Icc 1 4, ArithmeticFunction.sigma 0 m + (Nat.sqrt 4) ^ 2 = 12 ∧
      2 * ∑ x ∈ Finset.Icc 1 (Nat.sqrt 4), 4 / x = 12 := by
  have hid := sum_Icc_card_divisors_hyperbola 4
  have hsqrt : Nat.sqrt 4 = 2 := by
    have h1 := Nat.sqrt_le 4
    have h2 := Nat.lt_succ_sqrt 4
    nlinarith
  rw [sum_Icc_card_divisors_four, hsqrt] at hid ⊢
  omega

/-- Concrete evaluation of `∑ m ∈ Icc 1 4, σ_0 m / m`. -/
theorem sum_Icc_card_divisors_div_four :
    ∑ m ∈ Finset.Icc 1 4, (ArithmeticFunction.sigma 0 m : ℝ) / (m : ℝ) = 41 / 12 := by
  rw [← sum_hyperbolaFinset_inv_eq_sum_Icc, hyperbolaFinset_four]
  norm_num [Finset.sum_insert]

/-- Concrete evaluation of `∑ p ∈ hyperbolaFinset 4, (p.1 * p.2)⁻¹`. -/
theorem sum_hyperbolaFinset_inv_four :
    ∑ p ∈ hyperbolaFinset 4, ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ = 41 / 12 := by
  rw [sum_hyperbolaFinset_inv_eq_sum_Icc, sum_Icc_card_divisors_div_four]

end Witnesses

end Nat
