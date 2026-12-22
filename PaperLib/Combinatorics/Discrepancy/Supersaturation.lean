module

public import PaperLib.Combinatorics.Discrepancy.WeightedColoring
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Spencer's Supersaturation Theorem for Matrix Discrepancy

This module formalizes Spencer's Supersaturation Theorem (`[Spe85, Theorem 12]`), showing that
for every $m \times n$ real matrix $A$ with entries in $[-1, 1]$ and every scale parameter
$C > 0$, the number of binary sign vectors $b \in \{0, 1\}^n$ whose signed row sums satisfy
$\bigl|\sum_{j=0}^{n-1} A_{i,j} \sigma(b)_j\bigr| \le C \sqrt{n \log(m / n + 2)}$ for all
$i < m$ is at least $(2 - \delta(C))^n$, where $\delta(C) > 0$ tends to $0$ as $C \to \infty$
(and $\delta(C) < 1$ for all $C \ge 1100$).

1. **Spencer threshold, sign-vector set, and discrepancy polytope
   (`Discrepancy.spencerThreshold`, `Discrepancy.spencerSignSet`, `Discrepancy.spencerBody`)**:
   threshold scaling $C \sqrt{n \log(m / n + 2)}$, finite sign-vector solution set, and the
   symmetric convex compact discrepancy body in $[-1, 1]^n$.
2. **Supersaturation deficit function (`Discrepancy.spencerSupersatDelta`)**:
   explicit piecewise rate $\delta(C)$ with strict positivity on $(0, \infty)$, $\delta(C) < 1$
   for $C \ge 1100$, $\delta(C) \le 2$, and $\lim_{C \to \infty} \delta(C) = 0$.
3. **Spencer's Supersaturation Theorem (`Discrepancy.card_spencerSignSet_ge`)**:
   strong induction on $n$ combining weighted discrepancy-bucket entropy compression,
   Hamming-distance pigeonholing on collision pairs, binomial tail bounds, logarithmic-square-root
   submatrix scaling, and bounded-preimage coordinate reassembly.
4. **Sharpness and non-vacuity witnesses
   (`Discrepancy.spencerSignSet_sylvesterOne_one_tenth_eq_empty`,
   `Discrepancy.exists_mem_spencerSignSet_of_le`)**: emptiness for the $2 \times 2$ Sylvester
   Hadamard matrix at $C = 1 / 10$, and unconditional nonemptiness for all $C \ge 1100$.

## Main declarations

- `Discrepancy.spencerThreshold`, `Discrepancy.spencerThreshold_def`,
  `Discrepancy.spencerThreshold_apply`, `Discrepancy.spencerThreshold_nonneg`,
  `Discrepancy.spencerThreshold_mono_C`, `Discrepancy.spencerThreshold_zero_right`: Spencer
  threshold function and basic monotonicity/nonnegativity API.
- `Discrepancy.spencerSignSet`, `Discrepancy.spencerSignSet_def`,
  `Discrepancy.mem_spencerSignSet_iff`, `Discrepancy.spencerSignSet_mono`: finite set of
  low-discrepancy sign tuples.
- `Discrepancy.spencerBody`, `Discrepancy.spencerBody_def`, `Discrepancy.mem_spencerBody_iff`,
  `Discrepancy.zero_mem_spencerBody`, `Discrepancy.spencerBody_mono`,
  `Discrepancy.convex_spencerBody`, `Discrepancy.isCompact_spencerBody`,
  `Discrepancy.signVecOfBool_mem_spencerBody_iff`: continuous Spencer discrepancy polytope,
  convexity, compactness, and sign-vector embedding.
- `Discrepancy.spencerSupersatDelta`, `Discrepancy.spencerSupersatDelta_def`,
  `Discrepancy.spencerSupersatDelta_pos`, `Discrepancy.spencerSupersatDelta_le_two`,
  `Discrepancy.spencerSupersatDelta_lt_one_of_le`, `Discrepancy.tendsto_spencerSupersatDelta`:
  explicit supersaturation base-deficit function and asymptotic decay.
- `Discrepancy.card_spencerSignSet_ge`: Spencer's Supersaturation Theorem.
- `Discrepancy.spencerSignSet_sylvesterOne_one_tenth_eq_empty`,
  `Discrepancy.exists_mem_spencerSignSet_of_le`: sharpness and non-vacuity witnesses.

## References

* Vishesh Jain, Ashwin Sah, Mehtaab Sawhney, *Spencer's theorem in nearly input-sparsity time*,
  arXiv:2206.04549 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Discrepancy

/-! ### Section 1: Spencer Threshold, Sign-Vector Set, and Discrepancy Body -/

section SpencerPolytope

/-- Spencer's discrepancy threshold $C \sqrt{n \log(m / n + 2)}$ for $m$ constraints, $n$
variables, and scale parameter $C$. -/
@[expose] noncomputable def spencerThreshold (m n : ℕ) (C : ℝ) : ℝ :=
  C * √((n : ℝ) * Real.log ((m : ℝ) / n + 2))

/-- Definitional formula for `Discrepancy.spencerThreshold`. -/
lemma spencerThreshold_def (m n : ℕ) (C : ℝ) :
    spencerThreshold m n C = C * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := rfl

/-- Pointwise evaluation of `Discrepancy.spencerThreshold`. -/
lemma spencerThreshold_apply (m n : ℕ) (C : ℝ) :
    spencerThreshold m n C = C * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := rfl

/-- When $n = 0$, `Discrepancy.spencerThreshold` vanishes. -/
lemma spencerThreshold_zero_right (m : ℕ) (C : ℝ) :
    spencerThreshold m 0 C = 0 := by
  simp [spencerThreshold_apply]

private lemma spencerRadicand_nonneg (m n : ℕ) :
    0 ≤ (n : ℝ) * Real.log ((m : ℝ) / n + 2) := by
  have hdiv : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hlog : 0 < Real.log ((m : ℝ) / n + 2) := Real.log_pos (by linarith)
  exact mul_nonneg (Nat.cast_nonneg n) hlog.le

private lemma spencerRadicand_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < (n : ℝ) * Real.log ((m : ℝ) / n + 2) := by
  have hdiv : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hlog : 0 < Real.log ((m : ℝ) / n + 2) := Real.log_pos (by linarith)
  exact mul_pos (Nat.cast_pos.mpr hn) hlog

/-- For $C \ge 0$, `Discrepancy.spencerThreshold m n C` is nonnegative. -/
lemma spencerThreshold_nonneg (m n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ spencerThreshold m n C := by
  rw [spencerThreshold_apply]
  exact mul_nonneg hC (Real.sqrt_nonneg _)

/-- Monotonicity of `Discrepancy.spencerThreshold` in the scale parameter $C$. -/
lemma spencerThreshold_mono_C (m n : ℕ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    spencerThreshold m n C₁ ≤ spencerThreshold m n C₂ := by
  rw [spencerThreshold_apply, spencerThreshold_apply]
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

private lemma spencerThreshold_pos (m : ℕ) {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 < C) :
    0 < spencerThreshold m n C := by
  rw [spencerThreshold_apply]
  exact mul_pos hC (Real.sqrt_pos.mpr (spencerRadicand_pos m hn))

/-- Finite set of binary sign tuples $b : \mathrm{Fin}\,n \to \mathrm{Bool}$ whose signed row
sums under $A : M_{m \times n}(\mathbb{R})$ are all bounded by `spencerThreshold m n C`. -/
@[expose] noncomputable def spencerSignSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun b ↦
    ∀ i : Fin m, |∑ j : Fin n, A i j * signVecOfBool b j| ≤ spencerThreshold m n C

/-- Definitional formula for `Discrepancy.spencerSignSet`. -/
lemma spencerSignSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    spencerSignSet A C =
      Finset.univ.filter fun b ↦
        ∀ i : Fin m, |∑ j : Fin n, A i j * signVecOfBool b j| ≤ spencerThreshold m n C := rfl

/-- Membership characterization for `Discrepancy.spencerSignSet`. -/
lemma mem_spencerSignSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (b : Fin n → Bool) :
    b ∈ spencerSignSet A C ↔
      ∀ i : Fin m, |∑ j : Fin n, A i j * signVecOfBool b j| ≤ spencerThreshold m n C := by
  rw [spencerSignSet_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ b)

/-- Monotonicity of `Discrepancy.spencerSignSet` in the scale parameter $C$. -/
lemma spencerSignSet_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    spencerSignSet A C₁ ⊆ spencerSignSet A C₂ := by
  intro b hb
  rw [mem_spencerSignSet_iff] at hb ⊢
  exact fun i ↦ (hb i).trans (spencerThreshold_mono_C m n hC)

/-- Continuous Spencer discrepancy body $\{x \in [-1, 1]^n \mid \forall i,\,
|\sum_j A_{i,j} x_j| \le \mathrm{spencerThreshold}\,m\,n\,C\}$. -/
@[expose] def spencerBody {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j, |x j| ≤ 1) ∧ ∀ i : Fin m, |∑ j : Fin n, A i j * x j| ≤ spencerThreshold m n C}

/-- Definitional formula for `Discrepancy.spencerBody`. -/
lemma spencerBody_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    spencerBody A C =
      {x | (∀ j, |x j| ≤ 1) ∧
        ∀ i : Fin m, |∑ j : Fin n, A i j * x j| ≤ spencerThreshold m n C} := rfl

/-- Membership characterization for `Discrepancy.spencerBody`. -/
lemma mem_spencerBody_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (x : Fin n → ℝ) :
    x ∈ spencerBody A C ↔
      (∀ j, |x j| ≤ 1) ∧
        ∀ i : Fin m, |∑ j : Fin n, A i j * x j| ≤ spencerThreshold m n C := Iff.rfl

/-- For $C \ge 0$, the origin belongs to `Discrepancy.spencerBody A C`. -/
lemma zero_mem_spencerBody {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (0 : Fin n → ℝ) ∈ spencerBody A C := by
  rw [mem_spencerBody_iff]
  refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
  simpa using spencerThreshold_nonneg m n hC

/-- Monotonicity of `Discrepancy.spencerBody` in the scale parameter $C$. -/
lemma spencerBody_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    spencerBody A C₁ ⊆ spencerBody A C₂ := by
  intro x hx
  rw [mem_spencerBody_iff] at hx ⊢
  exact ⟨hx.1, fun i ↦ (hx.2 i).trans (spencerThreshold_mono_C m n hC)⟩

/-- `Discrepancy.spencerBody A C` is convex over $\mathbb{R}$. -/
theorem convex_spencerBody {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    Convex ℝ (spencerBody A C) := by
  intro x hx y hy a b ha hb hab
  rw [mem_spencerBody_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · calc |a * x j + b * y j|
        ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 j) ha) (mul_le_mul_of_nonneg_left (hy.1 j) hb)
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : ∑ j : Fin n, A i j * (a * x j + b * y j) =
        a * (∑ j : Fin n, A i j * x j) + b * (∑ j : Fin n, A i j * y j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    calc |a * (∑ j : Fin n, A i j * x j) + b * (∑ j : Fin n, A i j * y j)|
          ≤ |a * (∑ j : Fin n, A i j * x j)| + |b * (∑ j : Fin n, A i j * y j)| :=
            abs_add_le _ _
        _ = a * |∑ j : Fin n, A i j * x j| + b * |∑ j : Fin n, A i j * y j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * spencerThreshold m n C + b * spencerThreshold m n C := add_le_add
            (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)
        _ = spencerThreshold m n C := by linear_combination spencerThreshold m n C * hab

/-- `Discrepancy.spencerBody A C` is compact in the product topology on $\mathrm{Fin}\,n \to
\mathbb{R}$. -/
theorem isCompact_spencerBody {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) :
    IsCompact (spencerBody A C) := by
  have heq : spencerBody A C =
      Set.Icc (-1 : Fin n → ℝ) 1 ∩
        ⋂ i : Fin m, {x : Fin n → ℝ | |∑ j : Fin n, A i j * x j| ≤ spencerThreshold m n C} := by
    ext x
    simp only [mem_spencerBody_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.neg_apply,
      Pi.one_apply, Set.mem_iInter, Set.mem_ofPred_eq, abs_le, forall_and]
  rw [heq]
  refine isCompact_Icc.inter_right (isClosed_iInter fun i ↦ ?_)
  have hcont_sum : ∀ s : Finset (Fin n),
      Continuous fun x : Fin n → ℝ ↦ ∑ j ∈ s, A i j * x j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_apply j)).add ih
  exact isClosed_Iic.preimage (continuous_abs.comp (hcont_sum Finset.univ))

/-- A Boolean tuple belongs to `spencerSignSet A C` if and only if `signVecOfBool b` lies in
`spencerBody A C`. -/
@[grind =] lemma signVecOfBool_mem_spencerBody_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (b : Fin n → Bool) :
    signVecOfBool b ∈ spencerBody A C ↔ b ∈ spencerSignSet A C := by
  rw [mem_spencerBody_iff, mem_spencerSignSet_iff]
  exact and_iff_right fun j ↦ ((isSignVector_signVecOfBool b).abs_eq_one j).le

end SpencerPolytope

/-! ### Section 2: Supersaturation Deficit Rate `spencerSupersatDelta` -/

section SupersatDelta

/-- Explicit supersaturation base-deficit function $\delta(C)$, equal to
$\max\bigl(36 \cdot 2^{2 - (2C/3)^2 / 4},\, 1/C\bigr)$ for $C \ge 1100$ and $2$ for $C < 1100$. -/
@[expose] noncomputable def spencerSupersatDelta (C : ℝ) : ℝ :=
  if 1100 ≤ C then max (36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4)) (1 / C) else 2

/-- Definitional formula for `Discrepancy.spencerSupersatDelta`. -/
lemma spencerSupersatDelta_def (C : ℝ) :
    spencerSupersatDelta C =
      if 1100 ≤ C then max (36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4)) (1 / C) else 2 := rfl

private lemma spencerSupersatDelta_of_le {C : ℝ} (hC : 1100 ≤ C) :
    spencerSupersatDelta C = max (36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4)) (1 / C) := by
  simp [spencerSupersatDelta_def, hC]

private lemma spencerSupersatDelta_of_lt {C : ℝ} (hC : C < 1100) :
    spencerSupersatDelta C = 2 := by
  have hnot : ¬ 1100 ≤ C := not_le.mpr hC
  simp [spencerSupersatDelta_def, hnot]

/-- Strict positivity of `Discrepancy.spencerSupersatDelta` for $C > 0$. -/
lemma spencerSupersatDelta_pos : ∀ {C : ℝ}, 0 < C → 0 < spencerSupersatDelta C := by
  intro C hC
  by_cases h1100 : 1100 ≤ C
  · rw [spencerSupersatDelta_of_le h1100]
    exact lt_of_lt_of_le (one_div_pos.mpr hC) (le_max_right _ _)
  · rw [spencerSupersatDelta_of_lt (lt_of_not_ge h1100)]
    norm_num

/-- For $C \ge 1100$, `Discrepancy.spencerSupersatDelta C < 1`. -/
lemma spencerSupersatDelta_lt_one_of_le : ∀ {C : ℝ}, 1100 ≤ C → spencerSupersatDelta C < 1 := by
  intro C hC
  rw [spencerSupersatDelta_of_le hC, max_lt_iff]
  refine ⟨?_, ?_⟩
  · have hexp_le : 2 - (2 / 3 * C) ^ 2 / 4 ≤ (-10 : ℝ) := by nlinarith
    have hrpow : (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    have hval : (2 : ℝ) ^ (-10 : ℝ) = (1 / 1024 : ℝ) := by
      rw [Real.rpow_neg zero_le_two, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    linarith
  · exact div_lt_one (by linarith) |>.mpr (by linarith)

/-- For $C > 0$, `Discrepancy.spencerSupersatDelta C ≤ 2`. -/
lemma spencerSupersatDelta_le_two : ∀ {C : ℝ}, 0 < C → spencerSupersatDelta C ≤ 2 := by
  intro C hC
  by_cases h1100 : 1100 ≤ C
  · rw [spencerSupersatDelta_of_le h1100, max_le_iff]
    refine ⟨?_, (div_le_iff₀ hC).mpr (by linarith)⟩
    have hexp_le : 2 - (2 / 3 * C) ^ 2 / 4 ≤ (-10 : ℝ) := by nlinarith
    have hrpow : (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    have hval : (2 : ℝ) ^ (-10 : ℝ) = (1 / 1024 : ℝ) := by
      rw [Real.rpow_neg zero_le_two, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    linarith
  · rw [spencerSupersatDelta_of_lt (lt_of_not_ge h1100)]

/-- Asymptotic vanishing $\lim_{C \to \infty} \mathrm{spencerSupersatDelta}(C) = 0$. -/
theorem tendsto_spencerSupersatDelta :
    Filter.Tendsto spencerSupersatDelta Filter.atTop (nhds 0) := by
  have hnonneg : ∀ᶠ C : ℝ in Filter.atTop, 0 ≤ spencerSupersatDelta C :=
    (Filter.eventually_gt_atTop 0).mono fun C hC ↦ (spencerSupersatDelta_pos hC).le
  have hle : ∀ᶠ C : ℝ in Filter.atTop,
      spencerSupersatDelta C ≤ 36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) + 1 / C := by
    refine (Filter.eventually_ge_atTop 1100).mono fun C hC ↦ ?_
    rw [spencerSupersatDelta_of_le hC]
    have h1 : 0 ≤ 36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) := by positivity
    have h2 : 0 ≤ 1 / C := by positivity
    exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  have hexp_tendsto :
      Filter.Tendsto (fun C : ℝ ↦ 36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4))
        Filter.atTop (nhds 0) := by
    have hrpow_eq : (fun C : ℝ ↦ 36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4)) =
        fun C : ℝ ↦ 36 * Real.exp (Real.log 2 * (2 - (2 / 3 * C) ^ 2 / 4)) := by
      ext C; rw [Real.rpow_def_of_pos zero_lt_two]
    rw [hrpow_eq, show (0 : ℝ) = 36 * 0 by ring]
    refine Filter.Tendsto.const_mul 36 (Real.tendsto_exp_atBot.comp ?_)
    refine Filter.Tendsto.const_mul_atBot (Real.log_pos one_lt_two) ?_
    have hquad : (fun C : ℝ ↦ 2 - (2 / 3 * C) ^ 2 / 4) =
        fun C : ℝ ↦ 2 + (-(1 / 9 : ℝ)) * (C ^ 2) := by
      ext C; ring
    rw [hquad]
    exact (tendsto_const_nhds (x := (2 : ℝ))).add_atBot
      (Filter.Tendsto.const_mul_atTop_of_neg (r := -(1 / 9 : ℝ)) (by norm_num)
        (Filter.tendsto_pow_atTop (n := 2) (by decide)))
  have hinv_tendsto : Filter.Tendsto (fun C : ℝ ↦ (1 : ℝ) / C) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hsum_tendsto :
      Filter.Tendsto (fun C : ℝ ↦ 36 * (2 : ℝ) ^ (2 - (2 / 3 * C) ^ 2 / 4) + 1 / C)
        Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hexp_tendsto.add hinv_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto hnonneg hle

end SupersatDelta

/-! ### Section 3: Helper Lemmas for Spencer's Supersaturation Theorem -/

section SupersaturationHelpers

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma spencer_small_n_bound (m n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hn : 2 * (n : ℝ) ≤ C ^ 2) :
    (n : ℝ) ≤ spencerThreshold m n C := by
  rw [spencerThreshold_apply]
  have hlog : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) / n + 2) :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by
      have : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
      linarith))
  have hsqrt1 : √(2 * (n : ℝ)) ≤ C := by
    calc √(2 * (n : ℝ)) ≤ √(C ^ 2) := Real.sqrt_le_sqrt hn
      _ = C := Real.sqrt_sq hC
  have hsqrt2 : √((n : ℝ) / 2) ≤ √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  calc (n : ℝ) = √((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
    _ = √((2 * (n : ℝ)) * ((n : ℝ) / 2)) := by congr 1; ring
    _ = √(2 * (n : ℝ)) * √((n : ℝ) / 2) := Real.sqrt_mul (by positivity) _
    _ ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) :=
        mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) hC

private lemma spencer_small_n_card {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {C : ℝ} (h1100 : 1100 ≤ C) (hn : 2 * (n : ℝ) ≤ C ^ 2) :
    (2 - spencerSupersatDelta C) ^ n ≤ ((spencerSignSet A C).card : ℝ) := by
  have huniv : spencerSignSet A C = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro b
    rw [mem_spencerSignSet_iff]
    intro i
    calc |∑ j : Fin n, A i j * signVecOfBool b j|
        ≤ ∑ j : Fin n, |A i j * signVecOfBool b j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A i j| * |signVecOfBool b j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) * 1 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hA i j) ((isSignVector_signVecOfBool b).abs_eq_one j).le
            (abs_nonneg _) zero_le_one
      _ = (n : ℝ) := by simp
      _ ≤ spencerThreshold m n C := spencer_small_n_bound m n (by linarith) hn
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  have hδ_pos := spencerSupersatDelta_pos (by linarith : 0 < C)
  have hδ_lt1 := spencerSupersatDelta_lt_one_of_le h1100
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

private lemma thirty_six_mul_eta_le_delta {C : ℝ} (hC : 1100 ≤ C) :
    36 * (2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4) ≤ spencerSupersatDelta C := by
  rw [spencerSupersatDelta_of_le hC]
  refine le_trans ?_ (le_max_right _ _)
  set E : ℝ := (1 / 16 * C) ^ 2 / 4 - 2
  have hE_pos : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos zero_lt_two E
  have hrpow_inv : (2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4) = ((2 : ℝ) ^ E)⁻¹ := by
    rw [show 2 - (1 / 16 * C) ^ 2 / 4 = -E by dsimp [E]; ring, Real.rpow_neg zero_le_two]
  rw [hrpow_inv, ← div_eq_mul_inv, div_le_div_iff₀ hE_pos (by linarith : 0 < C), one_mul]
  have hCE : C ≤ E := by dsimp [E]; nlinarith
  have hrpow1 : (2 : ℝ) ^ C ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le one_le_two hCE
  set k : ℕ := ⌊C⌋₊
  have hk_ge : 1100 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk_le : (k : ℝ) ≤ C := Nat.floor_le (by linarith)
  have hC_lt : C < (k : ℝ) + 1 := Nat.lt_floor_add_one C
  have hrpow2 : ((2 : ℝ) ^ k : ℝ) ≤ (2 : ℝ) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
  have hbinom : (Nat.choose k 2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (Nat.choose k 2 : ℝ)
        = (1 : ℝ) ^ 2 * (1 : ℝ) ^ (k - 2) * (Nat.choose k 2 : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (k + 1), (1 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) :=
          Finset.single_le_sum
            (f := fun j ↦ (1 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ))
            (fun j _ ↦ by positivity)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega : 2 ≤ k)))
      _ = (1 + 1 : ℝ) ^ k := (add_pow (1 : ℝ) (1 : ℝ) k).symm
      _ = (2 : ℝ) ^ k := by norm_num
  have hchoose_eq : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : Nat.choose k 2 * 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
    have hk1 : 1 ≤ k := by omega
    have hcast : ((Nat.choose k 2 * 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast [hk1] at hcast
    linarith
  have hk_real : (1100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hpoly : 36 * C ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
  linarith

private lemma exists_bucket_fiber_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {C : ℝ} (hC : 1100 ≤ C) (hn : 0 < n) :
    ∃ S : Finset (Fin n → Bool),
      (2 : ℝ) ^ n * Real.exp (-((2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)) * (n : ℝ)) ≤
        (S.card : ℝ) ∧
      ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ i : Fin m,
        |∑ j : Fin n, A i j * (signVecOfBool b₁ j - signVecOfBool b₂ j)| ≤
          2 * ((1 / 16) * spencerThreshold m n C) := by
  classical
  let Δ : ℝ := (1 / 16) * spencerThreshold m n C
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]; exact mul_pos (by norm_num) (spencerThreshold_pos m hn (by linarith))
  let F : Fin m → (Fin n → Bool) → ℤ :=
    fun i b ↦ weightedDiscrepancyBucket Finset.univ (fun j ↦ A i j) Δ (signVecOfBool b)
  let jointMap : (Fin n → Bool) → (Fin m → ℤ) := fun b i ↦ F i b
  set u : ℝ := (m : ℝ) / n
  have hu_nonneg : 0 ≤ u := by positivity
  have hu2_ge2 : 2 ≤ u + 2 := by linarith
  have hu2_pos : 0 < u + 2 := by linarith
  set α : ℝ := (1 / 16 * C) ^ 2 / 4
  have hα_ge2 : 2 ≤ α := by dsimp [α]; nlinarith
  set η₁ : ℝ := (2 : ℝ) ^ (2 - α)
  have hFi : ∀ i : Fin m, uniformEntropy (F i) ≤ 6 * η₁ / (u + 2) ^ 2 := by
    intro i
    set W2 : ℝ := ∑ j : Fin n, (A i j) ^ 2
    by_cases hW2 : W2 = 0
    · rw [uniformEntropy_weightedDiscrepancyBucket_of_sum_sq_eq_zero hW2 Δ]
      positivity
    · have hW2_pos : 0 < W2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)) (Ne.symm hW2)
      have hW2_le : W2 ≤ (n : ℝ) := by
        calc W2 = ∑ j : Fin n, (A i j) ^ 2 := rfl
          _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have := abs_le.mp (hA i j); nlinarith
          _ = (n : ℝ) := by simp
      have hsqrt_pos : 0 < √W2 := Real.sqrt_pos.mpr hW2_pos
      set lam : ℝ := Δ / √W2
      have hlam_pos : 0 < lam := div_pos hΔ_pos hsqrt_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hΔ_sq : Δ ^ 2 = (1 / 16 * C) ^ 2 * ((n : ℝ) * Real.log (u + 2)) := by
        dsimp only [Δ]
        rw [spencerThreshold_apply, ← mul_assoc, mul_pow, Real.sq_sqrt (spencerRadicand_nonneg m n)]
      have hlam_sq_ge : (1 / 16 * C) ^ 2 * Real.log (u + 2) ≤ lam ^ 2 := by
        calc (1 / 16 * C) ^ 2 * Real.log (u + 2)
            = Δ ^ 2 / (n : ℝ) := by rw [hΔ_sq]; field_simp [hn_pos.ne']
          _ ≤ Δ ^ 2 / W2 := div_le_div_of_nonneg_left (sq_nonneg Δ) hW2_pos hW2_le
          _ = lam ^ 2 := by dsimp [lam]; rw [div_pow, Real.sq_sqrt hW2_pos.le]
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (u + 2) :=
        log_two_gt_half.le.trans (Real.log_le_log zero_lt_two hu2_ge2)
      have hlam2 : 2 ≤ lam := by
        have hsq4 : (2 : ℝ) ^ 2 ≤ lam ^ 2 := by nlinarith
        nlinarith [sq_nonneg (lam - 2)]
      have hent := uniformEntropy_weightedDiscrepancyBucket_le
        (S := (Finset.univ : Finset (Fin n))) (w := fun j ↦ A i j) hW2_pos hΔ_pos
      rw [partialColoringGauge_of_two_le hlam2] at hent
      have hexp_le : Real.exp (-lam ^ 2 / 4) ≤ η₁ / (u + 2) ^ 2 := by
        have hle_log : -lam ^ 2 / 4 ≤ -α * Real.log (u + 2) := by
          dsimp [α]; linarith
        calc Real.exp (-lam ^ 2 / 4)
            ≤ Real.exp (Real.log (u + 2) * (-α)) := Real.exp_le_exp.mpr (by linarith)
          _ = (u + 2) ^ (-α) := (Real.rpow_def_of_pos hu2_pos (-α)).symm
          _ = (u + 2) ^ ((-2 : ℝ) + (2 - α)) := by congr 1; ring
          _ = (u + 2) ^ (-2 : ℝ) * (u + 2) ^ (2 - α) := Real.rpow_add hu2_pos (-2) (2 - α)
          _ = (1 / (u + 2) ^ 2) * (u + 2) ^ (2 - α) := by
              rw [Real.rpow_neg hu2_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, one_div]
          _ ≤ (1 / (u + 2) ^ 2) * η₁ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h2α : 0 ≤ α - 2 := by linarith
              rw [show 2 - α = -(α - 2) by ring, Real.rpow_neg hu2_pos.le,
                show η₁ = ((2 : ℝ) ^ (α - 2))⁻¹ by
                  dsimp [η₁]; rw [show 2 - α = -(α - 2) by ring, Real.rpow_neg zero_le_two]]
              exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
                (Real.rpow_le_rpow zero_le_two hu2_ge2 h2α)
          _ = η₁ / (u + 2) ^ 2 := by ring
      calc uniformEntropy (F i)
          ≤ (3 / 5) * (10 * Real.exp (-lam ^ 2 / 4)) := hent
        _ = 6 * Real.exp (-lam ^ 2 / 4) := by ring
        _ ≤ 6 * (η₁ / (u + 2) ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 6 * η₁ / (u + 2) ^ 2 := by ring
  have hH_le : uniformEntropy jointMap ≤ η₁ * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc uniformEntropy jointMap
        ≤ ∑ i : Fin m, uniformEntropy (F i) := uniformEntropy_pi_le F
      _ ≤ ∑ _i : Fin m, (6 * η₁ / (u + 2) ^ 2) := Finset.sum_le_sum fun i _ ↦ hFi i
      _ = (6 * (m : ℝ) / (u + 2) ^ 2) * η₁ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (n : ℝ) * η₁ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _)
          rw [div_le_iff₀ (sq_pos_of_pos hu2_pos)]
          have hm_eq : (m : ℝ) = (n : ℝ) * u := by
            dsimp only [u]; rw [mul_div_cancel₀ _ hn_pos.ne']
          have hsq : 8 * u ≤ (u + 2) ^ 2 := by nlinarith [sq_nonneg (u - 2)]
          rw [hm_eq]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = η₁ * (n : ℝ) := mul_comm _ _
  have : Nonempty (Fin n → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨y, hy⟩ := exists_card_fiber_ge_mul_exp_neg_uniformEntropy jointMap
  refine ⟨Finset.univ.filter fun b : Fin n → Bool ↦ jointMap b = y, ?_, ?_⟩
  · have hcard_dom : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    calc (2 : ℝ) ^ n * Real.exp (-η₁ * (n : ℝ))
        ≤ (Fintype.card (Fin n → Bool) : ℝ) * Real.exp (-uniformEntropy jointMap) := by
            rw [hcard_dom]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ ((Finset.univ.filter fun b : Fin n → Bool ↦ jointMap b = y).card : ℝ) := hy
  · intro b₁ hb₁ b₂ hb₂ i
    have h1 : F i b₁ = y i := congr_fun (Finset.mem_filter.mp hb₁).2 i
    have h2 : F i b₂ = y i := congr_fun (Finset.mem_filter.mp hb₂).2 i
    have hhalf :=
      abs_half_sub_weightedSum_le_of_weightedDiscrepancyBucket_eq hΔ_pos (h1.trans h2.symm)
    rw [weightedSum_apply] at hhalf
    have hsum_eq : ∑ j : Fin n, A i j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2) =
        (∑ j : Fin n, A i j * (signVecOfBool b₁ j - signVecOfBool b₂ j)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq, abs_div, abs_two, div_le_iff₀ zero_lt_two] at hhalf
    dsimp only [Δ] at hhalf
    linarith

private lemma exists_hamming_fiber_ge {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∃ k₀ ≤ n,
      let P := (S ×ˢ S).filter fun p ↦ hammingDist p.1 p.2 = k₀
      (S.card : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ (P.card : ℝ) ∧
      (P.card : ℝ) ≤ (S.card : ℝ) * (Nat.choose n k₀ : ℝ) := by
  let P : ℕ → Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    fun k ↦ (S ×ˢ S).filter fun p ↦ hammingDist p.1 p.2 = k
  have hex_nat : ∃ k₀ ∈ Finset.range (n + 1), S.card ^ 2 ≤ (P k₀).card * (n + 1) := by
    by_contra! hlt
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
    have hpart : ∑ k ∈ Finset.range (n + 1), (P k).card = S.card ^ 2 := by
      have hmaps : ∀ p ∈ S ×ˢ S, hammingDist p.1 p.2 ∈ Finset.range (n + 1) := fun p _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa only [Fintype.card_fin] using
            hammingDist_le_card_fintype (β := fun _ : Fin n ↦ Bool)))
      have hfib := (Finset.card_eq_sum_card_fiberwise hmaps).symm
      rw [Finset.card_product, ← sq] at hfib
      exact hfib
    have hlhs : ∑ k ∈ Finset.range (n + 1), (P k).card * (n + 1) = S.card ^ 2 * (n + 1) := by
      rw [← Finset.sum_mul, hpart]
    have hrhs : ∑ _k ∈ Finset.range (n + 1), S.card ^ 2 = S.card ^ 2 * (n + 1) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    linarith
  obtain ⟨k₀, hk₀_mem, hk₀_nat⟩ := hex_nat
  refine ⟨k₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem), ?_, ?_⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    exact_mod_cast hk₀_nat
  · let Q : (Fin n → Bool) → Finset (Fin n → Bool) :=
      fun b₁ ↦ S.filter fun b₂ ↦ hammingDist b₁ b₂ = k₀
    have hcard_eq : (P k₀).card = ∑ b₁ ∈ S, (Q b₁).card := by
      simp only [P, Q, Finset.card_filter, Finset.sum_product]
    have hQ_le : ∀ b₁ : Fin n → Bool, (Q b₁).card ≤ Nat.choose n k₀ := by
      intro b₁
      have hsub :
          Set.MapsTo (fun b₂ : Fin n → Bool ↦ Finset.univ.filter fun j : Fin n ↦ b₁ j ≠ b₂ j)
            (Q b₁ : Set (Fin n → Bool))
            ((Finset.univ : Finset (Fin n)).powersetCard k₀ : Set (Finset (Fin n))) := by
        intro b₂ hb₂
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb₂).2⟩
      have hinj : Set.InjOn (fun b₂ : Fin n → Bool ↦ Finset.univ.filter fun j : Fin n ↦ b₁ j ≠ b₂ j)
          (Q b₁ : Set (Fin n → Bool)) := by
        intro b₂ _ b₂' _ heq
        ext j
        have hj := Finset.ext_iff.mp heq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> cases hb2' : b₂' j <;> simp_all
      calc (Q b₁).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard k₀).card :=
            Finset.card_le_card_of_injOn _ hsub hinj
        _ = Nat.choose n k₀ := by simp
    have hnat_ub : (P k₀).card ≤ S.card * Nat.choose n k₀ := by
      rw [hcard_eq]
      calc ∑ b₁ ∈ S, (Q b₁).card
          ≤ ∑ _b₁ ∈ S, Nat.choose n k₀ := Finset.sum_le_sum fun b₁ _ ↦ hQ_le b₁
        _ = S.card * Nat.choose n k₀ := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat_ub

private lemma choose_pow_forty_le {n k : ℕ} (hkn : k ≤ n) (hk : 40 * k ≤ 19 * n) :
    (Nat.choose n k : ℝ) ^ 40 ≤ ((40 : ℝ) ^ 40 / (19 ^ 19 * 21 ^ 21)) ^ n := by
  have hbinom := add_pow (19 / 40 : ℝ) (21 / 40 : ℝ) n
  rw [show (19 / 40 + 21 / 40 : ℝ) = 1 by norm_num, one_pow] at hbinom
  have hsingle : (19 / 40 : ℝ) ^ k * (21 / 40 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) ≤ 1 := by
    rw [hbinom]
    exact Finset.single_le_sum
      (f := fun j ↦ (19 / 40 : ℝ) ^ j * (21 / 40 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
  have hpow40 :
      ((19 / 40 : ℝ) ^ k * (21 / 40 : ℝ) ^ (n - k)) ^ 40 * (Nat.choose n k : ℝ) ^ 40 ≤ 1 := by
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hsingle 40
  set d : ℕ := 19 * n - 40 * k
  have hd1 : 40 * k + d = 19 * n := by omega
  have hd2 : 40 * (n - k) = 21 * n + d := by omega
  have hnum_le :
      (19 ^ 19 * 21 ^ 21 : ℝ) ^ n ≤ (19 : ℝ) ^ (40 * k) * (21 : ℝ) ^ (40 * (n - k)) := by
    have h19_le_21 : (19 : ℝ) ^ d ≤ (21 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    calc (19 ^ 19 * 21 ^ 21 : ℝ) ^ n
        = (19 : ℝ) ^ (19 * n) * (21 : ℝ) ^ (21 * n) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = ((19 : ℝ) ^ (40 * k) * (19 : ℝ) ^ d) * (21 : ℝ) ^ (21 * n) := by
            rw [← pow_add, hd1]
      _ = (19 : ℝ) ^ (40 * k) * ((21 : ℝ) ^ (21 * n) * (19 : ℝ) ^ d) := by ring
      _ ≤ (19 : ℝ) ^ (40 * k) * ((21 : ℝ) ^ (21 * n) * (21 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h19_le_21 (by positivity))
              (by positivity)
      _ = (19 : ℝ) ^ (40 * k) * (21 : ℝ) ^ (40 * (n - k)) := by rw [← pow_add, hd2]
  have hbase_le :
      ((19 ^ 19 * 21 ^ 21 : ℝ) / (40 : ℝ) ^ 40) ^ n ≤
        ((19 / 40 : ℝ) ^ k * (21 / 40 : ℝ) ^ (n - k)) ^ 40 := by
    rw [mul_pow, ← pow_mul, ← pow_mul] at hnum_le
    have hden : ((40 : ℝ) ^ 40) ^ n = ((40 : ℝ) ^ n) ^ 40 := by
      rw [← pow_mul, ← pow_mul, mul_comm 40 n]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, div_pow, div_pow, div_mul_div_comm, ← pow_add,
      show k + (n - k) = n by omega, div_pow, mul_pow, ← pow_mul 19 k 40, mul_comm k 40,
      ← pow_mul 21 (n - k) 40, mul_comm (n - k) 40, hden]
    exact div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ ((40 : ℝ) ^ n) ^ 40)
  have hprod_le :
      ((19 ^ 19 * 21 ^ 21 : ℝ) / (40 : ℝ) ^ 40) ^ n * (Nat.choose n k : ℝ) ^ 40 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hbase_le (by positivity)).trans hpow40
  have hpos : 0 < ((19 ^ 19 * 21 ^ 21 : ℝ) / (40 : ℝ) ^ 40) ^ n := by positivity
  have hdiv := (le_div_iff₀' hpos).mpr hprod_le
  rwa [one_div, ← inv_pow, inv_div] at hdiv

private lemma one_le_choose_base : (1 : ℝ) ≤ (40 : ℝ) ^ 40 / (19 ^ 19 * 21 ^ 21) := by
  have hbinom := add_pow (19 / 40 : ℝ) (21 / 40 : ℝ) 40
  rw [show (19 / 40 + 21 / 40 : ℝ) = 1 by norm_num, one_pow] at hbinom
  have hsingle : (19 / 40 : ℝ) ^ 19 * (21 / 40 : ℝ) ^ 21 * (Nat.choose 40 19 : ℝ) ≤ 1 := by
    rw [hbinom]
    exact Finset.single_le_sum
      (f := fun j ↦ (19 / 40 : ℝ) ^ j * (21 / 40 : ℝ) ^ (40 - j) * (Nat.choose 40 j : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 19 < 41))
  have hch_pos : (1 : ℝ) ≤ (Nat.choose 40 19 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by decide : 19 ≤ 40)
  have hprod : (19 ^ 19 * 21 ^ 21 : ℝ) / (40 : ℝ) ^ 40 ≤ 1 := by
    have h1 : (19 / 40 : ℝ) ^ 19 * (21 / 40 : ℝ) ^ 21 ≤ 1 := by nlinarith
    have heq : (19 / 40 : ℝ) ^ 19 * (21 / 40 : ℝ) ^ 21 =
        (19 ^ 19 * 21 ^ 21 : ℝ) / (40 : ℝ) ^ 40 := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
    rwa [heq] at h1
  exact (one_le_div (by positivity)).mpr ((div_le_one (by positivity)).mp hprod)

private lemma nat_choose_three_mul_six (k : ℕ) :
    Nat.choose k 3 * 6 = k * (k - 1) * (k - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3] at h
  linarith

private lemma hamming_index_bounds {n k₀ : ℕ} {C : ℝ} (h1100 : 1100 ≤ C)
    (hn_gt : C ^ 2 < 2 * (n : ℝ)) (hk₀_le : k₀ ≤ n) {S_card : ℕ}
    (hS_lb : (2 : ℝ) ^ n * Real.exp (-((2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)) * (n : ℝ)) ≤
      (S_card : ℝ))
    (hS_ub : (S_card : ℝ) ≤ (Nat.choose n k₀ : ℝ) * ((n : ℝ) + 1)) :
    19 * n < 40 * k₀ ∧ k₀ < n := by
  set η₁ : ℝ := (2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)
  set β : ℝ := (40 : ℝ) ^ 40 / (19 ^ 19 * 21 ^ 21)
  have hβ_pos : 0 < β := by positivity
  by_contra! hbad
  have hchoose_le : (Nat.choose n k₀ : ℝ) ^ 40 ≤ β ^ n := by
    by_cases hk19 : 40 * k₀ ≤ 19 * n
    · exact choose_pow_forty_le hk₀_le hk19
    · have hk_eq : k₀ = n := by have := hbad (Nat.lt_of_not_ge hk19); omega
      rw [hk_eq, Nat.choose_self, Nat.cast_one, one_pow]
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one one_le_choose_base n
  have hpow_lb : (2 : ℝ) ^ (40 * n) * Real.exp (-40 * η₁ * (n : ℝ)) ≤ (S_card : ℝ) ^ 40 := by
    have h40 := pow_le_pow_left₀ (by positivity) hS_lb 40
    rw [mul_pow, ← pow_mul, mul_comm n 40, ← Real.exp_natCast_mul] at h40
    have hexp : (40 : ℕ) * (-η₁ * (n : ℝ)) = -40 * η₁ * (n : ℝ) := by push_cast; ring
    rwa [hexp] at h40
  have hpow_ub : (S_card : ℝ) ^ 40 ≤ β ^ n * ((n : ℝ) + 1) ^ 40 := by
    have h40 := pow_le_pow_left₀ (Nat.cast_nonneg S_card) hS_ub 40
    rw [mul_pow] at h40
    exact h40.trans (mul_le_mul_of_nonneg_right hchoose_le (by positivity))
  have hratio_le : ((2 : ℝ) ^ 40 / β) ^ n ≤ ((n : ℝ) + 1) ^ 40 * Real.exp (40 * η₁ * (n : ℝ)) := by
    rw [div_pow]
    refine (div_le_iff₀ (pow_pos hβ_pos n)).mpr ?_
    have hexp_pos : 0 < Real.exp (40 * η₁ * (n : ℝ)) := Real.exp_pos _
    have hcomb : (2 : ℝ) ^ (40 * n) ≤
        ((n : ℝ) + 1) ^ 40 * Real.exp (40 * η₁ * (n : ℝ)) * β ^ n := by
      have h1 : (2 : ℝ) ^ (40 * n) =
          ((2 : ℝ) ^ (40 * n) * Real.exp (-40 * η₁ * (n : ℝ))) * Real.exp (40 * η₁ * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, show -40 * η₁ * (n : ℝ) + 40 * η₁ * (n : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
      rw [h1]
      calc ((2 : ℝ) ^ (40 * n) * Real.exp (-40 * η₁ * (n : ℝ))) * Real.exp (40 * η₁ * (n : ℝ))
          ≤ (β ^ n * ((n : ℝ) + 1) ^ 40) * Real.exp (40 * η₁ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (hpow_lb.trans hpow_ub) hexp_pos.le
        _ = ((n : ℝ) + 1) ^ 40 * Real.exp (40 * η₁ * (n : ℝ)) * β ^ n := by ring
    have h2 : ((2 : ℝ) ^ 40) ^ n = (2 : ℝ) ^ (40 * n) := by rw [← pow_mul, mul_comm]
    rw [h2]
    exact hcomb
  have h21_20_le : (21 / 20 : ℝ) ≤ (2 : ℝ) ^ 40 / β := by
    have heq : (2 : ℝ) ^ 40 / β = (1 + (-1 / 400 : ℝ)) ^ 19 * (441 / 400 : ℝ) := by
      dsimp [β]; norm_num
    have hbern : 1 + (19 : ℕ) * (-1 / 400 : ℝ) ≤ (1 + (-1 / 400 : ℝ)) ^ 19 :=
      one_add_mul_le_pow (by norm_num) 19
    rw [heq]
    nlinarith
  have hn_ge : 605001 ≤ n := by
    have h121 : (1210000 : ℝ) < 2 * (n : ℝ) := by nlinarith
    have hnat : 1210000 < 2 * n := by exact_mod_cast h121
    omega
  have hexp_n_le : Real.exp (40 * η₁ * (n : ℝ)) ≤ (101 / 100 : ℝ) ^ n := by
    have hη_le : 40 * η₁ ≤ (1 / 1000 : ℝ) := by
      have hexp_le : 2 - (1 / 16 * C) ^ 2 / 4 ≤ (-20 : ℝ) := by nlinarith
      have hrpow : η₁ ≤ (2 : ℝ) ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      have hval : (2 : ℝ) ^ (-20 : ℝ) = (1 / 1048576 : ℝ) := by
        rw [Real.rpow_neg zero_le_two, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      dsimp only [η₁] at *
      linarith
    have hexp1 : Real.exp (40 * η₁) ≤ (101 / 100 : ℝ) := by
      have h1 : Real.exp (40 * η₁) ≤ Real.exp (1 / 1000) := Real.exp_le_exp.mpr hη_le
      have h2 : (999 / 1000 : ℝ) ≤ Real.exp (-1 / 1000) := by
        linarith [Real.add_one_le_exp (-1 / 1000 : ℝ)]
      have h3 : Real.exp (1 / 1000) = (Real.exp (-1 / 1000))⁻¹ := by
        rw [show (1 / 1000 : ℝ) = -(-1 / 1000 : ℝ) by norm_num, Real.exp_neg]
      rw [h3] at h1
      have hinv : (Real.exp (-1 / 1000))⁻¹ ≤ (999 / 1000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h2
      linarith [show (999 / 1000 : ℝ)⁻¹ = 1000 / 999 by norm_num]
    rw [mul_comm (40 * η₁) (n : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 n
  have hpoly_lt : ((n : ℝ) + 1) ^ 40 < (105 / 101 : ℝ) ^ n := by
    set k : ℕ := n / 40
    have hk_ge : 15125 ≤ k := by omega
    have hn_lt : n < 40 * (k + 1) := by omega
    have hk40_le : 40 * k ≤ n := by omega
    have hn1_le : (n : ℝ) + 1 ≤ 41 * (k : ℝ) := by
      have h1 : (n : ℝ) + 1 ≤ 40 * ((k : ℝ) + 1) := by exact_mod_cast hn_lt
      have h2 : (15125 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have hbinom_k := add_pow (4 / 101 : ℝ) (1 : ℝ) k
    rw [show (4 / 101 + 1 : ℝ) = 105 / 101 by norm_num] at hbinom_k
    have hsingle_k : (Nat.choose k 3 : ℝ) * (4 / 101 : ℝ) ^ 3 ≤ (105 / 101 : ℝ) ^ k := by
      calc (Nat.choose k 3 : ℝ) * (4 / 101 : ℝ) ^ 3
          = (4 / 101 : ℝ) ^ 3 * (1 : ℝ) ^ (k - 3) * (Nat.choose k 3 : ℝ) := by ring
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (4 / 101 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) :=
            Finset.single_le_sum
              (f := fun j ↦ (4 / 101 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ))
              (fun j _ ↦ by positivity)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega : 3 ≤ k)))
        _ = (105 / 101 : ℝ) ^ k := hbinom_k.symm
    have hch3_eq : (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
      have hnat := nat_choose_three_mul_six k
      have hk1 : 1 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      have hcast : ((Nat.choose k 3 * 6 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [hk1, hk2] at hcast
      linarith
    have hk_real : (15125 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hlin_lt : (n : ℝ) + 1 < (105 / 101 : ℝ) ^ k := by
      have hquad : (25000000 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
      have h41_lt :
          41 * (k : ℝ) < (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * (4 / 101 : ℝ) ^ 3 := by
        nlinarith
      linarith [hch3_eq ▸ hsingle_k]
    calc ((n : ℝ) + 1) ^ 40 < ((105 / 101 : ℝ) ^ k) ^ 40 :=
          pow_lt_pow_left₀ hlin_lt (by positivity) (by decide)
      _ = (105 / 101 : ℝ) ^ (40 * k) := by rw [← pow_mul, mul_comm k 40]
      _ ≤ (105 / 101 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hk40_le
  have h21_20_pow : (21 / 20 : ℝ) ^ n ≤ ((2 : ℝ) ^ 40 / β) ^ n :=
    pow_le_pow_left₀ (by positivity) h21_20_le n
  have hprod_lt : ((n : ℝ) + 1) ^ 40 * Real.exp (40 * η₁ * (n : ℝ)) < (21 / 20 : ℝ) ^ n := by
    calc ((n : ℝ) + 1) ^ 40 * Real.exp (40 * η₁ * (n : ℝ))
        < (105 / 101 : ℝ) ^ n * Real.exp (40 * η₁ * (n : ℝ)) :=
          mul_lt_mul_of_pos_right hpoly_lt (Real.exp_pos _)
      _ ≤ (105 / 101 : ℝ) ^ n * (101 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hexp_n_le (by positivity)
      _ = (21 / 20 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  linarith

private lemma spencer_submatrix_log_le {m n r : ℕ} (hr_pos : 0 < r) (hr_lt : r < n)
    (hr_le : 40 * r ≤ 21 * n) :
    (r : ℝ) * Real.log ((m : ℝ) / r + 2) ≤ (7 / 8 : ℝ) * (n : ℝ) * Real.log ((m : ℝ) / n + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hr_pos hr_lt)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  set u : ℝ := (m : ℝ) / n
  have hu_nonneg : 0 ≤ u := by positivity
  have hu2_pos : 0 < u + 2 := by linarith
  by_cases hn4r : n ≤ 4 * r
  · have hpoly : (4 * u + 2) ^ 3 ≤ (u + 2) ^ 5 := by
      have hid : 243 * ((u + 2) ^ 5 - (4 * u + 2) ^ 3) =
          (3 * u - 5) ^ 2 * (27 * u ^ 3 + 360 * u ^ 2 + 477 * u + 158) + 591 * u + 1882 := by
        ring
      have hrhs : 0 ≤ (3 * u - 5) ^ 2 * (27 * u ^ 3 + 360 * u ^ 2 + 477 * u + 158) +
          591 * u + 1882 := by positivity
      linarith
    have hmr_le : (m : ℝ) / r + 2 ≤ 4 * u + 2 := by
      have hn4r_r : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hn4r
      have hmr_eq : (m : ℝ) / r = u * ((n : ℝ) / r) := by
        dsimp [u]; field_simp [hn_pos.ne', hr_pos_r.ne']
      have hnr_le4 : (n : ℝ) / r ≤ 4 := (div_le_iff₀ hr_pos_r).mpr hn4r_r
      nlinarith
    have hlog35 : 3 * Real.log ((m : ℝ) / r + 2) ≤ 5 * Real.log (u + 2) := by
      calc 3 * Real.log ((m : ℝ) / r + 2)
          = Real.log (((m : ℝ) / r + 2) ^ 3) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((4 * u + 2) ^ 3) :=
            Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) hmr_le 3)
        _ ≤ Real.log ((u + 2) ^ 5) := Real.log_le_log (by positivity) hpoly
        _ = 5 * Real.log (u + 2) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log ((m : ℝ) / r + 2) ≤ (5 / 3 : ℝ) * Real.log (u + 2) := by linarith
    have hr_le_r : (r : ℝ) ≤ (21 / 40 : ℝ) * (n : ℝ) := by
      have : (40 : ℝ) * (r : ℝ) ≤ 21 * (n : ℝ) := by exact_mod_cast hr_le
      linarith
    have hmr_ge1 : 1 ≤ (m : ℝ) / r + 2 := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) / r := by positivity
      linarith
    have hlog_mr_nonneg : 0 ≤ Real.log ((m : ℝ) / r + 2) := Real.log_nonneg hmr_ge1
    calc (r : ℝ) * Real.log ((m : ℝ) / r + 2)
        ≤ ((21 / 40 : ℝ) * (n : ℝ)) * ((5 / 3 : ℝ) * Real.log (u + 2)) :=
          mul_le_mul hr_le_r hlog_le hlog_mr_nonneg (by positivity)
      _ = (7 / 8 : ℝ) * (n : ℝ) * Real.log (u + 2) := by ring
  · have hn4r_gt : 4 * r < n := lt_of_not_ge hn4r
    set x : ℝ := (r : ℝ) / n
    have hx_pos : 0 < x := div_pos hr_pos_r hn_pos
    have hx_le : x ≤ 1 / 4 := by
      have : 4 * (r : ℝ) < (n : ℝ) := by exact_mod_cast hn4r_gt
      rw [div_le_iff₀ hn_pos]; linarith
    have hxlog_le : x * Real.log (1 / x) ≤ (1 / 4 : ℝ) * Real.log 4 := by
      set t : ℝ := 1 / (4 * x)
      have ht_pos : 0 < t := by positivity
      have h1x : 1 / x = 4 * t := by dsimp [t]; field_simp [hx_pos.ne']
      have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      have hlog_1x : Real.log (1 / x) ≤ Real.log 4 + t - 1 := by
        rw [h1x, Real.log_mul (by norm_num) ht_pos.ne']; linarith
      have hxt : x * t = 1 / 4 := by dsimp [t]; field_simp [hx_pos.ne']
      have hmul : x * Real.log (1 / x) ≤ x * Real.log 4 + 1 / 4 - x := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_1x hx_pos.le]
      have hlog4_ge1 : 1 ≤ Real.log 4 := by
        rw [Real.log_four_eq]; linarith [log_two_gt_half]
      have hdiff : 0 ≤ (1 / 4 - x) * (Real.log 4 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hlog_half : (1 / 4 : ℝ) * Real.log 4 ≤ (1 / 2 : ℝ) * Real.log (u + 2) := by
      rw [Real.log_four_eq]
      have hlog2 : Real.log 2 ≤ Real.log (u + 2) :=
        Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hnr_ge1 : 1 ≤ (n : ℝ) / r := (one_le_div hr_pos_r).mpr (by exact_mod_cast hr_lt.le)
    have hmr_le : (m : ℝ) / r + 2 ≤ ((n : ℝ) / r) * (u + 2) := by
      have hmr_eq : (m : ℝ) / r = ((n : ℝ) / r) * u := by
        dsimp [u]; field_simp [hn_pos.ne', hr_pos_r.ne']
      rw [hmr_eq, mul_add]
      linarith
    have hnr_pos : 0 < (n : ℝ) / r := div_pos hn_pos hr_pos_r
    have hlog_mr : Real.log ((m : ℝ) / r + 2) ≤ Real.log (1 / x) + Real.log (u + 2) := by
      have h1x_eq : (n : ℝ) / r = 1 / x := by dsimp [x]; rw [one_div_div]
      calc Real.log ((m : ℝ) / r + 2)
          ≤ Real.log (((n : ℝ) / r) * (u + 2)) :=
            Real.log_le_log (by positivity) hmr_le
        _ = Real.log ((n : ℝ) / r) + Real.log (u + 2) :=
            Real.log_mul hnr_pos.ne' hu2_pos.ne'
        _ = Real.log (1 / x) + Real.log (u + 2) := by rw [h1x_eq]
    have hr_eq : (r : ℝ) = (n : ℝ) * x := by dsimp [x]; rw [mul_div_cancel₀ _ hn_pos.ne']
    have hlog_u2_nonneg : 0 ≤ Real.log (u + 2) := Real.log_nonneg (by linarith)
    calc (r : ℝ) * Real.log ((m : ℝ) / r + 2)
        ≤ (r : ℝ) * (Real.log (1 / x) + Real.log (u + 2)) :=
          mul_le_mul_of_nonneg_left hlog_mr hr_pos_r.le
      _ = (n : ℝ) * (x * Real.log (1 / x)) + (r : ℝ) * Real.log (u + 2) := by
          rw [hr_eq]; ring
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * Real.log (u + 2)) +
            ((1 / 4 : ℝ) * (n : ℝ)) * Real.log (u + 2) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (hxlog_le.trans hlog_half) hn_pos.le)
            (mul_le_mul_of_nonneg_right ?_ hlog_u2_nonneg)
          have : 4 * (r : ℝ) < (n : ℝ) := by exact_mod_cast hn4r_gt
          linarith
      _ = (3 / 4 : ℝ) * (n : ℝ) * Real.log (u + 2) := by ring
      _ ≤ (7 / 8 : ℝ) * (n : ℝ) * Real.log (u + 2) := by
          nlinarith [mul_nonneg hn_pos.le hlog_u2_nonneg]

private lemma spencer_threshold_split_le {m n r : ℕ} (hr_pos : 0 < r) (hr_lt : r < n)
    (hr_le : 40 * r ≤ 21 * n) {C : ℝ} (hC : 0 ≤ C) :
    (1 / 16 : ℝ) * spencerThreshold m n C + spencerThreshold m r C ≤ spencerThreshold m n C := by
  rw [spencerThreshold_apply, spencerThreshold_apply]
  have hlog_le := spencer_submatrix_log_le (m := m) hr_pos hr_lt hr_le
  rw [mul_assoc] at hlog_le
  have hsqrt_le : √((r : ℝ) * Real.log ((m : ℝ) / r + 2)) ≤
      (15 / 16 : ℝ) * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) := by
    calc √((r : ℝ) * Real.log ((m : ℝ) / r + 2))
        ≤ √((7 / 8 : ℝ) * ((n : ℝ) * Real.log ((m : ℝ) / n + 2))) :=
          Real.sqrt_le_sqrt hlog_le
      _ = √(7 / 8 : ℝ) * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) :=
          Real.sqrt_mul (by norm_num) _
      _ ≤ (15 / 16 : ℝ) * √((n : ℝ) * Real.log ((m : ℝ) / n + 2)) :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  nlinarith

private def diffCoords {n : ℕ} (b₁ b₂ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ b₁ j ≠ b₂ j

private lemma diffCoords_card {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    (diffCoords b₁ b₂).card = hammingDist b₁ b₂ := rfl

private lemma card_compl_diffCoords {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    Fintype.card {j : Fin n // j ∉ diffCoords b₁ b₂} = n - hammingDist b₁ b₂ := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, diffCoords_card]

private noncomputable def complEquiv {n r : ℕ} (D : Finset (Fin n))
    (hD : Fintype.card {j : Fin n // j ∉ D} = r) : {j : Fin n // j ∉ D} ≃ Fin r :=
  Fintype.equivFinOfCardEq hD

private noncomputable def restrictMatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Finset (Fin n)) (hD : Fintype.card {j : Fin n // j ∉ D} = r) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i k ↦ A i ((complEquiv D hD).symm k).val

private lemma restrictMatrix_abs_le_one {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (D : Finset (Fin n))
    (hD : Fintype.card {j : Fin n // j ∉ D} = r) :
    ∀ i k, |restrictMatrix A D hD i k| ≤ 1 := fun i k ↦
  hA i ((complEquiv D hD).symm k).val

private noncomputable def combineSign {n r : ℕ} (b₁ : Fin n → Bool) (D : Finset (Fin n))
    (hD : Fintype.card {j : Fin n // j ∉ D} = r) (w : Fin r → Bool) : Fin n → Bool :=
  fun j ↦ if hj : j ∈ D then b₁ j else w (complEquiv D hD ⟨j, hj⟩)

private lemma combineSign_of_mem {n r : ℕ} (b₁ : Fin n → Bool) (D : Finset (Fin n))
    (hD : Fintype.card {j : Fin n // j ∉ D} = r) (w : Fin r → Bool)
    {j : Fin n} (hj : j ∈ D) :
    combineSign b₁ D hD w j = b₁ j := by
  simp only [combineSign, hj, ↓reduceDIte]

private lemma combineSign_of_not_mem {n r : ℕ} (b₁ : Fin n → Bool) (D : Finset (Fin n))
    (hD : Fintype.card {j : Fin n // j ∉ D} = r) (w : Fin r → Bool)
    {j : Fin n} (hj : j ∉ D) :
    combineSign b₁ D hD w j = w (complEquiv D hD ⟨j, hj⟩) := by
  simp only [combineSign, hj, ↓reduceDIte]

private lemma sum_combineSign_vec_eq {n r : ℕ} (a : Fin n → ℝ)
    (b₁ b₂ : Fin n → Bool) (hD : Fintype.card {j : Fin n // j ∉ diffCoords b₁ b₂} = r)
    (w : Fin r → Bool) :
    ∑ j : Fin n, a j * signVecOfBool (combineSign b₁ (diffCoords b₁ b₂) hD w) j =
      (∑ j : Fin n, a j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2)) +
        ∑ k : Fin r, a ((complEquiv (diffCoords b₁ b₂) hD).symm k).val * signVecOfBool w k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ diffCoords b₁ b₂)]
  congr 1
  · have hhalf : ∀ j : Fin n,
        (if j ∈ diffCoords b₁ b₂ then
            a j * signVecOfBool (combineSign b₁ (diffCoords b₁ b₂) hD w) j
          else 0) =
          a j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2) := by
      intro j
      by_cases hj : j ∈ diffCoords b₁ b₂
      · have hne : b₁ j ≠ b₂ j := (Finset.mem_filter.mp hj).2
        simp only [hj, ↓reduceIte, signVecOfBool_apply,
          combineSign_of_mem b₁ (diffCoords b₁ b₂) hD w hj]
        cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all
        ring
      · have heq : b₁ j = b₂ j := by
          have := Finset.mem_filter.not.mp hj
          simp only [Finset.mem_univ, true_and, not_not] at this
          exact this
        simp only [hj, ↓reduceIte, signVecOfBool_apply, heq, sub_self, zero_div, mul_zero]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ hhalf j
  · let sNot := Finset.univ.filter (· ∉ diffCoords b₁ b₂)
    let eSub : ↥sNot ≃ {j : Fin n // j ∉ diffCoords b₁ b₂} :=
      { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub :
        (∑ j ∈ sNot, a j * signVecOfBool (combineSign b₁ (diffCoords b₁ b₂) hD w) j) =
          ∑ x : {j : Fin n // j ∉ diffCoords b₁ b₂},
            a x.val * signVecOfBool w (complEquiv (diffCoords b₁ b₂) hD x) := by
      rw [← Finset.sum_coe_sort sNot, ← Equiv.sum_comp eSub.symm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [eSub, Equiv.coe_fn_symm_mk]
      simp only [signVecOfBool_apply]
      rw [combineSign_of_not_mem b₁ (diffCoords b₁ b₂) hD w x.property]
    rw [hsub, ← Equiv.sum_comp (complEquiv (diffCoords b₁ b₂) hD).symm]
    simp only [Equiv.apply_symm_apply]

private lemma sum_combineSign_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : Fin n → Bool) (hD : Fintype.card {j : Fin n // j ∉ diffCoords b₁ b₂} = r)
    (w : Fin r → Bool) (i : Fin m) :
    ∑ j : Fin n, A i j * signVecOfBool (combineSign b₁ (diffCoords b₁ b₂) hD w) j =
      (∑ j : Fin n, A i j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2)) +
        ∑ k : Fin r, restrictMatrix A (diffCoords b₁ b₂) hD i k * signVecOfBool w k :=
  sum_combineSign_vec_eq (fun j ↦ A i j) b₁ b₂ hD w

private lemma complEquiv_symm_complEquiv {n r : ℕ} {D₁ D₂ : Finset (Fin n)}
    (hEq : D₁ = D₂) (h₁ : Fintype.card {j : Fin n // j ∉ D₁} = r)
    (h₂ : Fintype.card {j : Fin n // j ∉ D₂} = r) (x : {j : Fin n // j ∉ D₁}) :
    ((complEquiv D₂ h₂).symm (complEquiv D₁ h₁ x)).val = x.val := by
  subst hEq
  simp

private lemma complEquiv_complEquiv_symm {n r : ℕ} {D₁ D₂ : Finset (Fin n)}
    (hEq : D₁ = D₂) (h₁ : Fintype.card {j : Fin n // j ∉ D₁} = r)
    (h₂ : Fintype.card {j : Fin n // j ∉ D₂} = r) (k : Fin r) :
    complEquiv D₂ h₂ ⟨((complEquiv D₁ h₁).symm k).val, hEq ▸
        ((complEquiv D₁ h₁).symm k).property⟩ = k := by
  subst hEq
  simp

private lemma combineSign_injOn_fiber {n k₀ : ℕ}
    (P : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (hP : ∀ p ∈ P, hammingDist p.1 p.2 = k₀)
    (hD : ∀ p : ↥P, Fintype.card {j : Fin n // j ∉ diffCoords p.val.1 p.val.2} = n - k₀)
    (F_z : Finset (Σ _p : ↥P, Fin (n - k₀) → Bool))
    (z : Fin n → Bool)
    (hFz : ∀ x ∈ F_z, combineSign x.1.val.1 (diffCoords x.1.val.1 x.1.val.2) (hD x.1) x.2 = z) :
    (F_z.card : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (n - k₀) := by
  classical
  let ψ : (Σ p : {p // p ∈ P}, Fin (n - k₀) → Bool) → Finset (Fin n) × (Fin (n - k₀) → Bool) :=
    fun x ↦ (diffCoords x.1.val.1 x.1.val.2,
      fun k ↦ x.1.val.1 ((complEquiv (diffCoords x.1.val.1 x.1.val.2) (hD x.1)).symm k).val)
  set target : Finset (Finset (Fin n) × (Fin (n - k₀) → Bool)) :=
    (Finset.univ : Finset (Fin n)).powersetCard k₀ ×ˢ Finset.univ
  have hmaps : Set.MapsTo ψ (F_z : Set (Σ p : {p // p ∈ P}, Fin (n - k₀) → Bool))
      (target : Set (Finset (Fin n) × (Fin (n - k₀) → Bool))) := by
    intro x _
    dsimp only [target]
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, (diffCoords_card x.1.val.1 x.1.val.2).trans
        (hP x.1.val x.1.property)⟩,
      Finset.mem_univ _⟩
  have hinj : Set.InjOn ψ (F_z : Set (Σ p : {p // p ∈ P}, Fin (n - k₀) → Bool)) := by
    rintro ⟨⟨⟨b₁, b₂⟩, hp⟩, w⟩ hx ⟨⟨⟨b₁', b₂'⟩, hp'⟩, w'⟩ hx' hψ
    have hz : combineSign b₁ (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩) w = z := hFz _ hx
    have hz' : combineSign b₁' (diffCoords b₁' b₂') (hD ⟨(b₁', b₂'), hp'⟩) w' = z := hFz _ hx'
    have hDeq : diffCoords b₁ b₂ = diffCoords b₁' b₂' := congrArg Prod.fst hψ
    have hueq :
        (fun k ↦ b₁ ((complEquiv (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩)).symm k).val) =
        (fun k ↦ b₁' ((complEquiv (diffCoords b₁' b₂') (hD ⟨(b₁', b₂'), hp'⟩)).symm k).val) :=
      congrArg Prod.snd hψ
    have hb1 : b₁ = b₁' := by
      ext j
      by_cases hj : j ∈ diffCoords b₁ b₂
      · have hj' : j ∈ diffCoords b₁' b₂' := hDeq ▸ hj
        have h1 : b₁ j = z j := by
          have := congrFun hz j
          simpa only [combineSign, hj, ↓reduceDIte] using this
        have h2 : b₁' j = z j := by
          have := congrFun hz' j
          simpa only [combineSign, hj', ↓reduceDIte] using this
        exact h1.trans h2.symm
      · have hj' : j ∉ diffCoords b₁' b₂' := hDeq ▸ hj
        let k := complEquiv (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩) ⟨j, hj⟩
        have hk_eq := congrFun hueq k
        have hlhs : ((complEquiv (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩)).symm k).val = j := by
          dsimp [k]; simp
        have hrhs : ((complEquiv (diffCoords b₁' b₂') (hD ⟨(b₁', b₂'), hp'⟩)).symm k).val = j :=
          complEquiv_symm_complEquiv hDeq _ _ ⟨j, hj⟩
        rwa [hlhs, hrhs] at hk_eq
    have hb2 : b₂ = b₂' := by
      ext j
      by_cases hj : j ∈ diffCoords b₁ b₂
      · have hj' : j ∈ diffCoords b₁' b₂' := hDeq ▸ hj
        have hne1 : b₁ j ≠ b₂ j := (Finset.mem_filter.mp hj).2
        have hne2 : b₁' j ≠ b₂' j := (Finset.mem_filter.mp hj').2
        have hj1 : b₁ j = b₁' j := congrFun hb1 j
        cases h1 : b₁ j <;> cases h2 : b₂ j <;> cases h2' : b₂' j <;> simp_all
      · have hj' : j ∉ diffCoords b₁' b₂' := hDeq ▸ hj
        have heq1 : b₁ j = b₂ j := by
          have := Finset.mem_filter.not.mp hj
          simp only [Finset.mem_univ, true_and, not_not] at this; exact this
        have heq2 : b₁' j = b₂' j := by
          have := Finset.mem_filter.not.mp hj'
          simp only [Finset.mem_univ, true_and, not_not] at this; exact this
        rw [← heq1, ← heq2, congrFun hb1 j]
    have hw : w = w' := by
      ext k
      set x₁ := (complEquiv (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩)).symm k
      have hx₁' : x₁.val ∉ diffCoords b₁' b₂' := hDeq ▸ x₁.property
      have h1 : combineSign b₁ (diffCoords b₁ b₂) (hD ⟨(b₁, b₂), hp⟩) w x₁.val = w k := by
        simp [combineSign, x₁, x₁.property]
      have h2 : combineSign b₁' (diffCoords b₁' b₂') (hD ⟨(b₁', b₂'), hp'⟩) w' x₁.val = w' k := by
        simp only [combineSign, hx₁', ↓reduceDIte]
        rw [complEquiv_complEquiv_symm hDeq]
      have hz_eq := congrFun (hz.trans hz'.symm) x₁.val
      rwa [h1, h2] at hz_eq
    have hp_sub : (⟨(b₁, b₂), hp⟩ : {p // p ∈ P}) = ⟨(b₁', b₂'), hp'⟩ :=
      Subtype.ext (Prod.ext hb1 hb2)
    exact Sigma.ext hp_sub (heq_of_eq hw)
  have hcard_nat :
      F_z.card ≤ Nat.choose n k₀ * 2 ^ (n - k₀) := by
    calc F_z.card
        ≤ target.card := Finset.card_le_card_of_injOn ψ hmaps hinj
      _ = Nat.choose n k₀ * 2 ^ (n - k₀) := by
          dsimp only [target]
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hchoose_le : Nat.choose n k₀ ≤ 2 ^ n := Nat.choose_le_two_pow n k₀
  have hnat_final : F_z.card ≤ 2 ^ n * 2 ^ (n - k₀) :=
    hcard_nat.trans (Nat.mul_le_mul_right (2 ^ (n - k₀)) hchoose_le)
  exact_mod_cast hnat_final

private lemma spencer_inductive_step_ineq {n k₀ : ℕ} {C : ℝ} (h1100 : 1100 ≤ C)
    (hn_gt : C ^ 2 < 2 * (n : ℝ)) (hk₀_gt : 19 * n < 40 * k₀) :
    (2 - spencerSupersatDelta C) ^ k₀ ≤
      (2 : ℝ) ^ k₀ * Real.exp (-2 * ((2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)) * (n : ℝ)) /
        ((n : ℝ) + 1) := by
  set δ : ℝ := spencerSupersatDelta C
  set η₁ : ℝ := (2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)
  have hδ_pos : 0 < δ := spencerSupersatDelta_pos (by linarith)
  have hδ_lt1 : δ < 1 := spencerSupersatDelta_lt_one_of_le h1100
  have h2mδ : (2 - δ) ^ k₀ = (2 : ℝ) ^ k₀ * (1 - δ / 2) ^ k₀ := by
    rw [← mul_pow]; congr 1; ring
  rw [h2mδ, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1mδ : (1 - δ / 2) ^ k₀ ≤ Real.exp (-(19 / 80 : ℝ) * δ * (n : ℝ)) := by
    calc (1 - δ / 2) ^ k₀
        ≤ (Real.exp (-δ / 2)) ^ k₀ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ / 2)]) k₀
      _ = Real.exp (-(k₀ : ℝ) * δ / 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-(19 / 80 : ℝ) * δ * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hk₀_r : (19 / 40 : ℝ) * (n : ℝ) ≤ (k₀ : ℝ) := by
            have : (19 : ℝ) * (n : ℝ) ≤ 40 * (k₀ : ℝ) := by exact_mod_cast hk₀_gt.le
            linarith
          nlinarith
  have hη_bound : 2 * η₁ ≤ (1 / 18 : ℝ) * δ := by
    have h36 := thirty_six_mul_eta_le_delta h1100
    linarith
  have hlog_bound : Real.log ((n : ℝ) + 1) ≤ (1 / 6 : ℝ) * δ * (n : ℝ) := by
    have hn_ge : 605001 ≤ n := by
      have h121 : (1210000 : ℝ) < 2 * (n : ℝ) := by nlinarith
      have hnat : 1210000 < 2 * n := by exact_mod_cast h121
      omega
    have hn_r : (605001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hδ_inv : 1 / C ≤ δ := by
      dsimp only [δ]
      rw [spencerSupersatDelta_of_le h1100]
      exact le_max_right _ _
    have hC_lt_sqrt : C < √(2 * (n : ℝ)) :=
      Real.lt_sqrt_of_sq_lt hn_gt
    have hδn_lb : (n : ℝ) / √(2 * (n : ℝ)) ≤ δ * (n : ℝ) := by
      calc (n : ℝ) / √(2 * (n : ℝ))
          = (1 / √(2 * (n : ℝ))) * (n : ℝ) := by ring
        _ ≤ (1 / C) * (n : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
            exact one_div_le_one_div_of_le (by linarith) hC_lt_sqrt.le
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_inv (Nat.cast_nonneg n)
    have hlog_sq : 72 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (n : ℝ) := by
      set s₁ : ℝ := √((n : ℝ) + 1)
      set s₂ : ℝ := √s₁
      set s₃ : ℝ := √s₂
      have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
      have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hs₁_pos
      have hs₃_pos : 0 < s₃ := Real.sqrt_pos.mpr hs₂_pos
      have hs₃_pow8 : s₃ ^ 8 = (n : ℝ) + 1 := by
        calc s₃ ^ 8 = ((s₃ ^ 2) ^ 2) ^ 2 := by ring
          _ = (s₂ ^ 2) ^ 2 := by rw [Real.sq_sqrt hs₂_pos.le]
          _ = s₁ ^ 2 := by rw [Real.sq_sqrt hs₁_pos.le]
          _ = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hlog_le_8s₃ : Real.log ((n : ℝ) + 1) ≤ 8 * s₃ := by
        have h1 : Real.log s₃ ≤ s₃ := by linarith [Real.log_le_sub_one_of_pos hs₃_pos]
        calc Real.log ((n : ℝ) + 1)
            = Real.log (s₃ ^ 8) := by rw [hs₃_pow8]
          _ = 8 * Real.log s₃ := by rw [Real.log_pow]; norm_num
          _ ≤ 8 * s₃ := by linarith
      have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h72_le : 72 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 4608 * s₃ ^ 2 := by
        have hsq := pow_le_pow_left₀ hlog_nonneg hlog_le_8s₃ 2
        linarith
      have h4608_pow4 : (4608 * s₃ ^ 2) ^ 4 ≤ (n : ℝ) ^ 4 := by
        have hs2_pow4 : (s₃ ^ 2) ^ 4 = (n : ℝ) + 1 := by
          calc (s₃ ^ 2) ^ 4 = s₃ ^ 8 := by ring
            _ = (n : ℝ) + 1 := hs₃_pow8
        rw [mul_pow, hs2_pow4]
        have hn1_le_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        have hconst : (4608 : ℝ) ^ 4 * 2 ≤ (605001 : ℝ) ^ 3 := by norm_num
        have hn3_ge : (605001 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hn_r 3
        calc (4608 : ℝ) ^ 4 * ((n : ℝ) + 1)
            ≤ (4608 : ℝ) ^ 4 * (2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hn1_le_2n (by positivity)
          _ = ((4608 : ℝ) ^ 4 * 2) * (n : ℝ) := by ring
          _ ≤ (605001 : ℝ) ^ 3 * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hconst (by linarith)
          _ ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hn3_ge (by linarith)
          _ = (n : ℝ) ^ 4 := by ring
      have h4608_le_n : 4608 * s₃ ^ 2 ≤ (n : ℝ) := by
        by_contra! hgt
        have hlt4 := pow_lt_pow_left₀ hgt (by linarith) (by decide : 4 ≠ 0)
        linarith
      exact h72_le.trans h4608_le_n
    have hlog_le_sqrt : Real.log ((n : ℝ) + 1) ≤ (1 / 6 : ℝ) * ((n : ℝ) / √(2 * (n : ℝ))) := by
      have hrhs_sq : ((1 / 6 : ℝ) * ((n : ℝ) / √(2 * (n : ℝ)))) ^ 2 = (n : ℝ) / 72 := by
        simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
        field_simp [show (n : ℝ) ≠ 0 by linarith]
        norm_num
      have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      rw [← Real.sqrt_sq hlog_nonneg,
        ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 6 : ℝ) * ((n : ℝ) / √(2 * (n : ℝ)))), hrhs_sq]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hexp_rhs :
      Real.exp (-(19 / 80 : ℝ) * δ * (n : ℝ)) ≤
        Real.exp (-2 * η₁ * (n : ℝ)) / ((n : ℝ) + 1) := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hn1_pos, ← Real.exp_log hn1_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2ηn : 2 * η₁ * (n : ℝ) ≤ (1 / 18 : ℝ) * δ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hη_bound (Nat.cast_nonneg n)
    have hδn_nonneg : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ_pos.le (Nat.cast_nonneg n)
    linarith
  exact h1mδ.trans hexp_rhs

end SupersaturationHelpers

/-! ### Section 4: Spencer's Supersaturation Theorem and Sharpness Witnesses -/

section MainTheorem

/-- **Spencer's Supersaturation Theorem** (`[Spe85, Theorem 12]`): for every $m \times n$ real
matrix $A$ with $|A_{i,j}| \le 1$ and every scale parameter $C > 0$, at least
$(2 - \mathrm{spencerSupersatDelta}\,C)^n$ binary sign tuples $b \in \{0, 1\}^n$ satisfy
$\bigl|\sum_{j=0}^{n-1} A_{i,j} \sigma(b)_j\bigr| \le \mathrm{spencerThreshold}\,m\,n\,C$ for
every row $i < m$. -/
theorem card_spencerSignSet_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {C : ℝ} (hC : 0 < C) :
    (2 - spencerSupersatDelta C) ^ n ≤ ((spencerSignSet A C).card : ℝ) := by
  by_cases h1100 : 1100 ≤ C
  · revert m A hA
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m A hA
      by_cases hn_small : 2 * (n : ℝ) ≤ C ^ 2
      · exact spencer_small_n_card A hA h1100 hn_small
      · have hn_gt : C ^ 2 < 2 * (n : ℝ) := lt_of_not_ge hn_small
        have hn_pos : 0 < n := by
          by_contra! hn0
          have : n = 0 := by omega
          subst this
          have : C ^ 2 < 0 := by simpa using hn_gt
          nlinarith [sq_nonneg C]
        obtain ⟨S, hS_lb, hS_diff⟩ := exists_bucket_fiber_subset A hA h1100 hn_pos
        obtain ⟨k₀, hk₀_le, hP_lb, hP_ub⟩ := exists_hamming_fiber_ge S
        set P := (S ×ˢ S).filter fun p ↦ hammingDist p.1 p.2 = k₀
        have hS_pos : 0 < (S.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hS_lb
        have hS_le_choose : (S.card : ℝ) ≤ (Nat.choose n k₀ : ℝ) * ((n : ℝ) + 1) := by
          have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 : (S.card : ℝ) ^ 2 / ((n : ℝ) + 1) ≤ (S.card : ℝ) * (Nat.choose n k₀ : ℝ) :=
            hP_lb.trans hP_ub
          rw [div_le_iff₀ hn1_pos, sq, mul_assoc] at h1
          exact le_of_mul_le_mul_left h1 hS_pos
        obtain ⟨hk₀_gt, hk₀_lt⟩ :=
          hamming_index_bounds h1100 hn_gt hk₀_le hS_lb hS_le_choose
        set r : ℕ := n - k₀
        have hr_pos : 0 < r := by omega
        have hr_lt : r < n := by omega
        have hr_le : 40 * r ≤ 21 * n := by omega
        have hP_mem : ∀ p ∈ P, hammingDist p.1 p.2 = k₀ := fun p hp ↦
          (Finset.mem_filter.mp hp).2
        let hD : ∀ p : {p // p ∈ P},
            Fintype.card {j : Fin n // j ∉ diffCoords p.val.1 p.val.2} = r :=
          fun p ↦ (card_compl_diffCoords p.val.1 p.val.2).trans (congrArg (n -
              ·) (hP_mem p.val p.property))
        let A' : ∀ p : {p // p ∈ P}, Matrix (Fin m) (Fin r) ℝ :=
          fun p ↦ restrictMatrix A (diffCoords p.val.1 p.val.2) (hD p)
        let W : ∀ p : {p // p ∈ P}, Finset (Fin r → Bool) :=
          fun p ↦ spencerSignSet (A' p) C
        let Ω : Finset (Σ p : {p // p ∈ P}, Fin r → Bool) := P.attach.sigma W
        set δ : ℝ := spencerSupersatDelta C
        have hδ_lt1 : δ < 1 := spencerSupersatDelta_lt_one_of_le h1100
        have h2mδ_nonneg : 0 ≤ 2 - δ := by linarith
        have hΩ_lb : (P.card : ℝ) * (2 - δ) ^ r ≤ (Ω.card : ℝ) := by
          rw [Finset.card_sigma]
          push_cast
          calc (P.card : ℝ) * (2 - δ) ^ r
              = ∑ _p ∈ P.attach, (2 - δ) ^ r := by
                  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            _ ≤ ∑ p ∈ P.attach, ((W p).card : ℝ) :=
                  Finset.sum_le_sum fun p _ ↦
                    ih r hr_lt (A' p) (restrictMatrix_abs_le_one hA _ (hD p))
        let combine : (Σ p : {p // p ∈ P}, Fin r → Bool) → Fin n → Bool :=
          fun x ↦ combineSign x.1.val.1 (diffCoords x.1.val.1 x.1.val.2) (hD x.1) x.2
        have hmaps : ∀ x ∈ Ω, combine x ∈ spencerSignSet A C := by
          rintro ⟨⟨⟨b₁, b₂⟩, hp⟩, w⟩ hx
          have hw : w ∈ W ⟨(b₁, b₂), hp⟩ := (Finset.mem_sigma.mp hx).2
          rw [mem_spencerSignSet_iff] at hw ⊢
          intro i
          rw [sum_combineSign_eq A b₁ b₂ (hD ⟨(b₁, b₂), hp⟩) w i]
          have hb₁S : b₁ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hb₂S : b₂ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hdiff_i := hS_diff b₁ hb₁S b₂ hb₂S i
          have hhalf_i :
              |∑ j : Fin n, A i j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2)| ≤
                (1 / 16 : ℝ) * spencerThreshold m n C := by
            have hsum_eq :
                ∑ j : Fin n, A i j * ((signVecOfBool b₁ j - signVecOfBool b₂ j) / 2) =
                  (∑ j : Fin n, A i j * (signVecOfBool b₁ j - signVecOfBool b₂ j)) / 2 := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_eq, abs_div, abs_two, div_le_iff₀ zero_lt_two]
            linarith
          have hsplit :=
            spencer_threshold_split_le (m := m) (C := C) hr_pos hr_lt hr_le hC.le
          exact (abs_add_le _ _).trans ((add_le_add hhalf_i (hw i)).trans hsplit)
        have hΩ_ub :
            (Ω.card : ℝ) ≤ ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
          classical
          have hpart : Ω.card =
              ∑ z ∈ spencerSignSet A C, (Ω.filter fun x ↦ combine x = z).card := by
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
          rw [hpart]
          push_cast
          calc ∑ z ∈ spencerSignSet A C, ((Ω.filter fun x ↦ combine x = z).card : ℝ)
              ≤ ∑ _z ∈ spencerSignSet A C, (2 : ℝ) ^ n * (2 : ℝ) ^ r := by
                  refine Finset.sum_le_sum fun z _ ↦ ?_
                  exact combineSign_injOn_fiber P hP_mem hD (Ω.filter fun x ↦ combine x = z) z
                    fun x hx ↦ (Finset.mem_filter.mp hx).2
            _ = ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hcomb_ineq :
            ((S.card : ℝ) ^ 2 / ((n : ℝ) + 1)) * (2 - δ) ^ r ≤
              ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
          calc ((S.card : ℝ) ^ 2 / ((n : ℝ) + 1)) * (2 - δ) ^ r
              ≤ (P.card : ℝ) * (2 - δ) ^ r :=
                mul_le_mul_of_nonneg_right hP_lb (pow_nonneg h2mδ_nonneg r)
            _ ≤ (Ω.card : ℝ) := hΩ_lb
            _ ≤ ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := hΩ_ub
        set η₁ : ℝ := (2 : ℝ) ^ (2 - (1 / 16 * C) ^ 2 / 4)
        have hS2_lb :
            (2 : ℝ) ^ (2 * n) * Real.exp (-2 * η₁ * (n : ℝ)) ≤ (S.card : ℝ) ^ 2 := by
          have h2 := pow_le_pow_left₀ (by positivity) hS_lb 2
          rw [mul_pow, ← pow_mul, mul_comm n 2, ← Real.exp_natCast_mul] at h2
          have hexp : (2 : ℕ) * (-η₁ * (n : ℝ)) = -2 * η₁ * (n : ℝ) := by push_cast; ring
          rwa [hexp] at h2
        have hstep_ineq := spencer_inductive_step_ineq h1100 hn_gt hk₀_gt
        have hn_eq : k₀ + r = n := by omega
        have h2pow_eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ k₀ * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
          rw [← pow_add, ← pow_add, show k₀ + (n + r) = 2 * n by omega]
        have h2mδ_eq : (2 - δ) ^ n = (2 - δ) ^ k₀ * (2 - δ) ^ r := by
          rw [← pow_add, hn_eq]
        have hpos_den : 0 < (2 : ℝ) ^ n * (2 : ℝ) ^ r := by positivity
        rw [h2mδ_eq]
        have hfinal_mul :
            (2 - δ) ^ k₀ * (2 - δ) ^ r * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) ≤
              ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
          calc (2 - δ) ^ k₀ * (2 - δ) ^ r * ((2 : ℝ) ^ n * (2 : ℝ) ^ r)
              ≤ ((2 : ℝ) ^ k₀ * Real.exp (-2 * η₁ * (n : ℝ)) / ((n : ℝ) + 1)) *
                  (2 - δ) ^ r * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hstep_ineq (pow_nonneg h2mδ_nonneg r)) hpos_den.le
            _ = ((2 : ℝ) ^ (2 * n) * Real.exp (-2 * η₁ * (n : ℝ)) / ((n : ℝ) + 1)) *
                  (2 - δ) ^ r := by
                rw [h2pow_eq]; ring
            _ ≤ ((S.card : ℝ) ^ 2 / ((n : ℝ) + 1)) * (2 - δ) ^ r := by
                refine mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hS2_lb (by positivity)) (pow_nonneg h2mδ_nonneg r)
            _ ≤ ((spencerSignSet A C).card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ r) := hcomb_ineq
        exact le_of_mul_le_mul_right hfinal_mul hpos_den
  · have hδ_eq : spencerSupersatDelta C = 2 := spencerSupersatDelta_of_lt (lt_of_not_ge h1100)
    rw [hδ_eq, sub_self]
    cases n with
    | zero =>
      rw [pow_zero]
      have huniv : spencerSignSet A C = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro b
        rw [mem_spencerSignSet_iff]
        intro i
        rw [Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (Nat.not_lt_zero _), abs_zero]
        exact spencerThreshold_nonneg m 0 hC.le
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      norm_num
    | succ n' =>
      rw [zero_pow (Nat.succ_ne_zero n')]
      exact Nat.cast_nonneg _

/-- Sharpness witness: for the $2 \times 2$ Sylvester Hadamard matrix `Matrix.sylvesterMatrix 1`
at scale $C = 1 / 10$, no binary sign vector achieves row discrepancy within
`spencerThreshold 2 2 (1 / 10)`, so `spencerSignSet (Matrix.sylvesterMatrix 1) (1 / 10) = ∅`. -/
theorem spencerSignSet_sylvesterOne_one_tenth_eq_empty :
    spencerSignSet (Matrix.sylvesterMatrix 1) (1 / 10) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_spencerSignSet_iff] at hb
  have hlt_one : spencerThreshold 2 2 (1 / 10) < 1 := by
    rw [spencerThreshold_apply]
    have hlog3 : Real.log ((2 : ℝ) / 2 + 2) < 2 := by
      rw [show (2 : ℝ) / 2 + 2 = 3 by norm_num]
      linarith [Real.log_three_lt_d9]
    have hsqrt_lt : √((2 : ℝ) * Real.log ((2 : ℝ) / 2 + 2)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    norm_num at *
    linarith
  have hrow0 := (hb 0).trans_lt hlt_one
  have hrow1 := (hb 1).trans_lt hlt_one
  change |∑ j : Fin 2, Matrix.sylvesterMatrix 1 0 j * signVecOfBool b j| < 1 at hrow0
  change |∑ j : Fin 2, Matrix.sylvesterMatrix 1 1 j * signVecOfBool b j| < 1 at hrow1
  rw [Fin.sum_univ_two] at hrow0 hrow1
  have hs00 : Matrix.sylvesterMatrix 1 0 0 = 1 := by
    rw [Matrix.sylvesterMatrix_one_apply]; norm_num
  have hs01 : Matrix.sylvesterMatrix 1 0 1 = 1 := by
    rw [Matrix.sylvesterMatrix_one_apply]; norm_num
  have hs10 : Matrix.sylvesterMatrix 1 1 0 = 1 := by
    rw [Matrix.sylvesterMatrix_one_apply]; norm_num
  have hs11 : Matrix.sylvesterMatrix 1 1 1 = -1 := by
    rw [Matrix.sylvesterMatrix_one_apply]; norm_num
  rw [hs00, hs01] at hrow0
  rw [hs10, hs11] at hrow1
  cases hb0 : b 0 <;> cases hb1 : b 1 <;>
    simp [signVecOfBool_apply, hb0, hb1] at hrow0 hrow1
  · norm_num at hrow0
  · norm_num at hrow1
  · norm_num at hrow1
  · norm_num at hrow0

/-- Non-vacuity witness: for every $m \times n$ matrix $A$ with $|A_{i,j}| \le 1$ and every
$C \ge 1100$, the sign-vector set `spencerSignSet A C` is nonempty. -/
theorem exists_mem_spencerSignSet_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {C : ℝ} (hC : 1100 ≤ C) :
    (spencerSignSet A C).Nonempty := by
  rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
  have hlt1 : spencerSupersatDelta C < 1 := spencerSupersatDelta_lt_one_of_le hC
  have hpow_pos : 0 < (2 - spencerSupersatDelta C) ^ n := pow_pos (by linarith) n
  exact hpow_pos.trans_le (card_spencerSignSet_ge A hA (by linarith))

end MainTheorem

end Discrepancy
