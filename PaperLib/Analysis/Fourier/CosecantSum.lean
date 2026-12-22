module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Finite Fourier Cosecant-Squared and Cotangent Sums

This module develops the algebraic and analytic theory of finite cotangent sums, root-of-unity
geometric character sums, and real and complex finite Fourier cosecant-squared sums over
`Finset.Ico 1 n`:

- **Real and complex finite Fourier cosecant-squared sums**: `PaperLib.Real.fourierCosecantSqSum`
  and `PaperLib.Complex.fourierCosecantSqSum`, defining
  `∑ k ∈ Finset.Ico 1 n, cos (2 * π * k * j / n) / sin (π * k / n) ^ 2` and
  `∑ k ∈ Finset.Ico 1 n, exp (2 * π * I * k * j / n) / sin (π * k / n) ^ 2`, together with
  degenerate base evaluations at `n = 0` and `n = 1`.
- **Cyclic difference reindexing on `Fin n`**: `PaperLib.Fin.sum_univ_erase_sub`,
  `PaperLib.Fin.sum_univ_erase_zero_eq_sum_Ico`, `PaperLib.Fin.sum_univ_erase_sub_val`, and
  `PaperLib.Fin.sum_univ_erase_rev_sub_val`, reindexing off-diagonal sums over
  `Finset.univ.erase j` onto `Finset.Ico 1 n`.
- **Reflection cancellation and symmetry**: odd-parity vanishing of the discrete cotangent sum
  `PaperLib.Real.sum_cot_pi_mul_div_eq_zero` and the Fourier-sine cosecant-squared sum
  `PaperLib.Real.sum_sin_two_pi_mul_div_sin_sq_eq_zero` via the involution `k ↦ n - k`,
  real-valuedness `PaperLib.Complex.fourierCosecantSqSum_eq_ofReal` and conjugate-phase invariance
  `PaperLib.Complex.sum_exp_neg_two_pi_I_mul_div_sin_sq`, and `n`-periodicity, modular reduction,
  and reflection `j ↦ n - j` in the frequency argument.
- **Root-of-unity chord and geometric character sums**: interior sine positivity
  `PaperLib.Real.sin_pi_mul_div_pos`, the chord-squared identity
  `PaperLib.Complex.normSq_exp_two_pi_I_mul_div_sub_one`, the cosine second-difference identity
  `PaperLib.Real.cos_add_sub_two_mul_cos_add_cos_sub`, and complete and punctured root-of-unity
  geometric sums `PaperLib.Complex.sum_range_exp_two_pi_I_mul_div`,
  `PaperLib.Complex.sum_Ico_exp_two_pi_I_mul_div`, `PaperLib.Real.sum_range_cos_two_pi_mul_div`, and
  `PaperLib.Real.sum_Ico_cos_two_pi_mul_div`.
- **Quadratic closed form and classical specializations**: the closed-form identity
  `PaperLib.Real.fourierCosecantSqSum_eq` (and `PaperLib.Complex.fourierCosecantSqSum_eq`, raw sum
  forms `PaperLib.Real.sum_cos_two_pi_mul_div_sin_sq` and
  `PaperLib.Complex.sum_exp_two_pi_I_mul_div_sin_sq`, and general modular forms
  `PaperLib.Real.fourierCosecantSqSum_eq_mod` and `PaperLib.Complex.fourierCosecantSqSum_eq_mod`)
  evaluating the sum to `(n ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3` for `1 ≤ n` and `j ≤ n`,
  specializations at `j = 0`, `j = 1`, and `j = n - 1`, polygon mode evaluations at `n = 3, 4, 5`,
  and counterexamples proving sharpness of `1 ≤ n` and `j ≤ n`.

## Main declarations

- `PaperLib.Real.fourierCosecantSqSum`, `PaperLib.Complex.fourierCosecantSqSum`,
  `PaperLib.Complex.fourierCosecantSqSum_eq_ofReal`.
- `PaperLib.Fin.sum_univ_erase_sub`, `PaperLib.Fin.sum_univ_erase_zero_eq_sum_Ico`,
  `PaperLib.Fin.sum_univ_erase_sub_val`, `PaperLib.Fin.sum_univ_erase_rev_sub_val`.
- `PaperLib.Real.sin_pi_mul_div_pos`, `PaperLib.Real.sin_pi_mul_div_ne_zero`,
  `PaperLib.Real.sin_sq_pi_mul_div_pos`, `PaperLib.Real.sum_cot_pi_mul_div_eq_zero`,
  `PaperLib.Real.sum_sin_two_pi_mul_div_sin_sq_eq_zero`,
  `PaperLib.Complex.sum_exp_neg_two_pi_I_mul_div_sin_sq`.
- `PaperLib.Real.fourierCosecantSqSum_add_right`, `PaperLib.Real.fourierCosecantSqSum_mod`,
  `PaperLib.Real.fourierCosecantSqSum_self`, `PaperLib.Real.fourierCosecantSqSum_sub`,
  `PaperLib.Complex.fourierCosecantSqSum_add_right`, `PaperLib.Complex.fourierCosecantSqSum_mod`,
  `PaperLib.Complex.fourierCosecantSqSum_self`, `PaperLib.Complex.fourierCosecantSqSum_sub`.
- `PaperLib.Complex.normSq_exp_two_pi_I_mul_div_sub_one`,
  `PaperLib.Real.cos_add_sub_two_mul_cos_add_cos_sub`,
  `PaperLib.Complex.exp_two_pi_I_div_ne_one`, `PaperLib.Complex.sum_range_exp_two_pi_I_mul_div`,
  `PaperLib.Complex.sum_Ico_exp_two_pi_I_mul_div`, `PaperLib.Real.sum_range_cos_two_pi_mul_div`,
  `PaperLib.Real.sum_Ico_cos_two_pi_mul_div`.
- `PaperLib.Real.fourierCosecantSqSum_eq`, `PaperLib.Complex.fourierCosecantSqSum_eq`,
  `PaperLib.Real.sum_cos_two_pi_mul_div_sin_sq`,
  `PaperLib.Complex.sum_exp_two_pi_I_mul_div_sin_sq`,
  `PaperLib.Real.fourierCosecantSqSum_eq_mod`, `PaperLib.Complex.fourierCosecantSqSum_eq_mod`.
- `PaperLib.Real.fourierCosecantSqSum_zero_right`,
  `PaperLib.Complex.fourierCosecantSqSum_zero_right`,
  `PaperLib.Real.sum_inv_sin_sq_pi_mul_div`, `PaperLib.Complex.sum_inv_sin_sq_pi_mul_div`,
  `PaperLib.Real.fourierCosecantSqSum_one`, `PaperLib.Complex.fourierCosecantSqSum_one`,
  `PaperLib.Complex.sum_exp_two_pi_I_div_sin_sq`,
  `PaperLib.Complex.sum_exp_neg_two_pi_I_div_sin_sq`,
  `PaperLib.Real.fourierCosecantSqSum_pred`, `PaperLib.Complex.fourierCosecantSqSum_pred`.
- `PaperLib.Real.fourierCosecantSqSum_three_zero`, `PaperLib.Real.fourierCosecantSqSum_three_one`,
  `PaperLib.Real.fourierCosecantSqSum_three_two`,
  `PaperLib.Complex.fourierCosecantSqSum_three_zero`,
  `PaperLib.Complex.fourierCosecantSqSum_three_one`,
  `PaperLib.Real.fourierCosecantSqSum_four_zero`, `PaperLib.Real.fourierCosecantSqSum_four_one`,
  `PaperLib.Real.fourierCosecantSqSum_four_two`, `PaperLib.Real.fourierCosecantSqSum_five_one`,
  `PaperLib.Real.fourierCosecantSqSum_two_three`,
  `PaperLib.Real.fourierCosecantSqSum_two_three_ne_quadratic`,
  `PaperLib.Real.fourierCosecantSqSum_zero_zero_ne_quadratic`.

## References

* Anna-Monika Muscas, Daniel Pasca, Cristina Stoica, *Stability of the regular $n$-gon rotating
  equilibria with logarithm interaction*, arXiv:2404.17899 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

/-! ### Cyclic difference reindexing on `Fin n` -/

namespace Fin

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- Reindexing an off-diagonal sum over `Finset.univ.erase j` in `Fin n` by `k ↦ k - j` reduces to
summing over `Finset.univ.erase 0`. -/
theorem sum_univ_erase_sub {n : ℕ} [NeZero n] (j : Fin n) (f : Fin n → M) :
    ∑ k ∈ Finset.univ.erase j, f (k - j) = ∑ m ∈ Finset.univ.erase 0, f m := by
  refine Finset.sum_nbij (fun k ↦ k - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.ne_of_mem_erase hk), Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h
    exact sub_left_inj.mp h
  · intro m hm
    have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
    refine ⟨m + j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, add_sub_cancel_right m j⟩
    exact fun h ↦ hm0 (by simpa using congrArg (· - j) h)

/-- Summing a natural-number-indexed function over nonzero elements of `Fin n` equals summing over
`Finset.Ico 1 n`. -/
theorem sum_univ_erase_zero_eq_sum_Ico {n : ℕ} [NeZero n] (g : ℕ → M) :
    ∑ m ∈ Finset.univ.erase (0 : Fin n), g m.val = ∑ m ∈ Finset.Ico 1 n, g m := by
  refine Finset.sum_nbij Fin.val ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    have hm0 : m.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext h)
    exact Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, m.isLt⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk₁, hkn⟩
    refine ⟨⟨k, hkn⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro h0
    have hval : k = 0 := congrArg Fin.val h0
    omega

/-- Reindexing an off-diagonal sum over `k ∈ Finset.univ.erase j` by the cyclic difference value
`(k - j).val` reduces to summing over `Finset.Ico 1 n`. -/
theorem sum_univ_erase_sub_val {n : ℕ} (j : Fin n) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.erase j, g (k - j).val = ∑ m ∈ Finset.Ico 1 n, g m := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  rw [sum_univ_erase_sub j (fun m ↦ g m.val), sum_univ_erase_zero_eq_sum_Ico]

/-- Reindexing an off-diagonal sum over `k ∈ Finset.univ.erase j` by the reversed cyclic difference
value `(j - k).val` reduces to summing over `Finset.Ico 1 n`. -/
theorem sum_univ_erase_rev_sub_val {n : ℕ} (j : Fin n) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.erase j, g (j - k).val = ∑ m ∈ Finset.Ico 1 n, g m := by
  have hne : NeZero n := ⟨j.pos.ne'⟩
  have hrev : ∑ k ∈ Finset.univ.erase j, g (j - k).val =
      ∑ m ∈ Finset.univ.erase (0 : Fin n), g m.val := by
    refine Finset.sum_nbij (fun k ↦ j - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      exact Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.ne_of_mem_erase hk).symm, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h
      exact sub_right_inj.mp h
    · intro m hm
      have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      refine ⟨j - m, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, sub_sub_cancel j m⟩
      exact fun h ↦ hm0 (sub_eq_self.mp h)
  rw [hrev, sum_univ_erase_zero_eq_sum_Ico]

end AddCommMonoid

end Fin

/-! ### Reflection involution helper on `Finset.Ico 1 n` -/

private lemma sum_Ico_reflect {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 n, f (n - k) = ∑ k ∈ Finset.Ico 1 n, f k := by
  refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk₁, hkn⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ h
    dsimp only at h
    have h₁ := (Finset.mem_Ico.mp hk₁).2
    have h₂ := (Finset.mem_Ico.mp hk₂).2
    omega
  · intro m hm
    rcases Finset.mem_Ico.mp hm with ⟨hm₁, hmn⟩
    exact ⟨n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩

/-! ### Real finite Fourier cosecant-squared sum, odd cancellation, and symmetry -/

namespace Real

/-- The real finite Fourier cosecant-squared sum
`∑ k ∈ Finset.Ico 1 n, cos (2 * π * k * j / n) / sin (π * k / n) ^ 2`. -/
@[expose] noncomputable def fourierCosecantSqSum (n j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2

/-- Definitional unfolding of `Real.fourierCosecantSqSum`. -/
theorem fourierCosecantSqSum_def (n j : ℕ) :
    fourierCosecantSqSum n j =
      ∑ k ∈ Finset.Ico 1 n,
        Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 :=
  rfl

@[simp, grind =]
theorem fourierCosecantSqSum_zero_left (j : ℕ) : fourierCosecantSqSum 0 j = 0 := by
  simp [fourierCosecantSqSum]

@[simp, grind =]
theorem fourierCosecantSqSum_one_left (j : ℕ) : fourierCosecantSqSum 1 j = 0 := by
  simp [fourierCosecantSqSum]

/-- For `1 ≤ k < n`, the half-angle sine `sin (π * k / n)` is strictly positive. -/
theorem sin_pi_mul_div_pos {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n) :
    0 < Real.sin (Real.pi * k / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]

/-- For `1 ≤ k < n`, `sin (π * k / n)` is nonzero. -/
theorem sin_pi_mul_div_ne_zero {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n) :
    Real.sin (Real.pi * k / n) ≠ 0 :=
  (sin_pi_mul_div_pos hk₁ hkn).ne'

/-- For `1 ≤ k < n`, `sin (π * k / n) ^ 2` is strictly positive. -/
theorem sin_sq_pi_mul_div_pos {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n) :
    0 < (Real.sin (Real.pi * k / n)) ^ 2 :=
  sq_pos_of_pos (sin_pi_mul_div_pos hk₁ hkn)

private lemma pi_mul_sub_div {n k : ℕ} (hkn : k < n) :
    Real.pi * ((n - k : ℕ) : ℝ) / n = Real.pi - Real.pi * k / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hkn.le]
  field_simp

/-- The discrete cotangent sum `∑ k ∈ Finset.Ico 1 n, cos (π * k / n) / sin (π * k / n)` vanishes
for every `n : ℕ` by reflection `k ↦ n - k`. -/
theorem sum_cot_pi_mul_div_eq_zero (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n) = 0 := by
  set S : ℝ := ∑ k ∈ Finset.Ico 1 n, Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n)
  have href : S = -S := by
    calc
      S = ∑ k ∈ Finset.Ico 1 n,
            Real.cos (Real.pi * ((n - k : ℕ) : ℝ) / n) /
              Real.sin (Real.pi * ((n - k : ℕ) : ℝ) / n) :=
        (sum_Ico_reflect n
          (fun k ↦ Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n))).symm
      _ = ∑ k ∈ Finset.Ico 1 n,
            -(Real.cos (Real.pi * k / n) / Real.sin (Real.pi * k / n)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        rw [pi_mul_sub_div hkn, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

/-- The Fourier-sine cosecant-squared sum
`∑ k ∈ Finset.Ico 1 n, sin (2 * π * k * j / n) / sin (π * k / n) ^ 2` vanishes for all
`n j : ℕ` by reflection `k ↦ n - k`. -/
theorem sum_sin_two_pi_mul_div_sin_sq_eq_zero (n j : ℕ) :
    ∑ k ∈ Finset.Ico 1 n,
      Real.sin (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 = 0 := by
  set T : ℝ :=
    ∑ k ∈ Finset.Ico 1 n,
      Real.sin (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2
  have href : T = -T := by
    calc
      T = ∑ k ∈ Finset.Ico 1 n,
            Real.sin (2 * Real.pi * ((n - k : ℕ) : ℝ) * j / n) /
              (Real.sin (Real.pi * ((n - k : ℕ) : ℝ) / n)) ^ 2 :=
        (sum_Ico_reflect n (fun k ↦
          Real.sin (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2)).symm
      _ = ∑ k ∈ Finset.Ico 1 n,
            -(Real.sin (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hang : 2 * Real.pi * ((n - k : ℕ) : ℝ) * j / n =
            -(2 * Real.pi * k * j / n) + (j : ℝ) * (2 * Real.pi) := by
          rw [Nat.cast_sub hkn.le]
          field_simp
          ring
        rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_neg, pi_mul_sub_div hkn,
          Real.sin_pi_sub, neg_div]
      _ = -T := by rw [Finset.sum_neg_distrib]
  linarith

/-- `Real.fourierCosecantSqSum n` is `n`-periodic in its second argument. -/
theorem fourierCosecantSqSum_add_right (n j : ℕ) :
    fourierCosecantSqSum n (j + n) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_def, fourierCosecantSqSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := (Finset.mem_Ico.mp hk).2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : 2 * Real.pi * k * ((j + n : ℕ) : ℝ) / n =
      2 * Real.pi * k * j / n + (k : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [hang, Real.cos_add_nat_mul_two_pi]

/-- `Real.fourierCosecantSqSum n j` depends on `j` only modulo `n`. -/
theorem fourierCosecantSqSum_mod (n j : ℕ) :
    fourierCosecantSqSum n (j % n) = fourierCosecantSqSum n j := by
  have hmul : ∀ r q : ℕ, fourierCosecantSqSum n (r + n * q) = fourierCosecantSqSum n r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, fourierCosecantSqSum_add_right, ih]
  conv_rhs => rw [← Nat.mod_add_div j n]
  exact (hmul (j % n) (j / n)).symm

/-- Periodicity specialization `Real.fourierCosecantSqSum n n = Real.fourierCosecantSqSum n 0`. -/
theorem fourierCosecantSqSum_self (n : ℕ) :
    fourierCosecantSqSum n n = fourierCosecantSqSum n 0 := by
  simpa using fourierCosecantSqSum_add_right n 0

/-- Reflection symmetry `Real.fourierCosecantSqSum n (n - j) = Real.fourierCosecantSqSum n j`
for `j ≤ n`. -/
theorem fourierCosecantSqSum_sub {n j : ℕ} (hj : j ≤ n) :
    fourierCosecantSqSum n (n - j) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_def, fourierCosecantSqSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := (Finset.mem_Ico.mp hk).2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : 2 * Real.pi * k * ((n - j : ℕ) : ℝ) / n =
      -(2 * Real.pi * k * j / n) + (k : ℝ) * (2 * Real.pi) := by
    rw [Nat.cast_sub hj]
    field_simp
    ring
  rw [hang, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- Second symmetric difference identity for cosine:
`cos (α + β) - 2 * cos α + cos (α - β) = -4 * cos α * sin (β / 2) ^ 2`. -/
theorem cos_add_sub_two_mul_cos_add_cos_sub (α β : ℝ) :
    Real.cos (α + β) - 2 * Real.cos α + Real.cos (α - β) =
      -4 * Real.cos α * (Real.sin (β / 2)) ^ 2 := by
  have hadd : Real.cos (α + β) + Real.cos (α - β) = 2 * Real.cos α * Real.cos β := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  have htwo : Real.cos β = 2 * (Real.cos (β / 2)) ^ 2 - 1 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring]
    exact Real.cos_two_mul (β / 2)
  have hpyth : 1 - (Real.cos (β / 2)) ^ 2 = (Real.sin (β / 2)) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (β / 2)]
  calc
    Real.cos (α + β) - 2 * Real.cos α + Real.cos (α - β)
      = (Real.cos (α + β) + Real.cos (α - β)) - 2 * Real.cos α := by ring
    _ = 2 * Real.cos α * Real.cos β - 2 * Real.cos α := by rw [hadd]
    _ = 2 * Real.cos α * (2 * (Real.cos (β / 2)) ^ 2 - 1) - 2 * Real.cos α := by rw [htwo]
    _ = -4 * Real.cos α * (1 - (Real.cos (β / 2)) ^ 2) := by ring
    _ = -4 * Real.cos α * (Real.sin (β / 2)) ^ 2 := by rw [hpyth]

end Real

/-! ### Complex finite Fourier cosecant-squared sum and root-of-unity geometric sums -/

namespace Complex

/-- The complex finite Fourier cosecant-squared sum
`∑ k ∈ Finset.Ico 1 n, exp (2 * π * I * k * j / n) / sin (π * k / n) ^ 2`. -/
@[expose] noncomputable def fourierCosecantSqSum (n j : ℕ) : ℂ :=
  ∑ k ∈ Finset.Ico 1 n,
    Complex.exp (2 * Real.pi * Complex.I * k * j / n) / (Real.sin (Real.pi * k / n) : ℂ) ^ 2

/-- Definitional unfolding of `Complex.fourierCosecantSqSum`. -/
theorem fourierCosecantSqSum_def (n j : ℕ) :
    fourierCosecantSqSum n j =
      ∑ k ∈ Finset.Ico 1 n,
        Complex.exp (2 * Real.pi * Complex.I * k * j / n) /
          (Real.sin (Real.pi * k / n) : ℂ) ^ 2 :=
  rfl

@[simp, grind =]
theorem fourierCosecantSqSum_zero_left (j : ℕ) : fourierCosecantSqSum 0 j = 0 := by
  simp [fourierCosecantSqSum]

@[simp, grind =]
theorem fourierCosecantSqSum_one_left (j : ℕ) : fourierCosecantSqSum 1 j = 0 := by
  simp [fourierCosecantSqSum]

private lemma exp_two_pi_I_real_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The complex Fourier cosecant-squared sum coincides with the real Fourier cosecant-squared sum
embedded into `ℂ`, because the imaginary sine summands cancel by odd reflection. -/
theorem fourierCosecantSqSum_eq_ofReal (n j : ℕ) :
    fourierCosecantSqSum n j = (Real.fourierCosecantSqSum n j : ℂ) := by
  rw [fourierCosecantSqSum_def, Real.fourierCosecantSqSum_def]
  have hexp : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * k * j / n) /
          (Real.sin (Real.pi * k / n) : ℂ) ^ 2 =
        ((Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 : ℝ) : ℂ) +
          Complex.I *
            ((Real.sin (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 : ℝ) : ℂ) := by
    intro k
    have hθ : (2 : ℂ) * Real.pi * Complex.I * k * j / n =
        ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hθ, exp_two_pi_I_real_eq]
    push_cast
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Real.sum_sin_two_pi_mul_div_sin_sq_eq_zero, Complex.ofReal_zero, mul_zero, add_zero]

@[simp, grind =]
theorem re_fourierCosecantSqSum (n j : ℕ) :
    (fourierCosecantSqSum n j).re = Real.fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_eq_ofReal, Complex.ofReal_re]

@[simp, grind =]
theorem im_fourierCosecantSqSum (n j : ℕ) :
    (fourierCosecantSqSum n j).im = 0 := by
  rw [fourierCosecantSqSum_eq_ofReal, Complex.ofReal_im]

/-- Complex conjugation fixes `Complex.fourierCosecantSqSum n j`. -/
@[simp, grind =]
theorem conj_fourierCosecantSqSum (n j : ℕ) :
    starRingEnd ℂ (fourierCosecantSqSum n j) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_eq_ofReal, Complex.conj_ofReal]

/-- The negative-phase complex Fourier cosecant-squared sum equals
`Complex.fourierCosecantSqSum`. -/
theorem sum_exp_neg_two_pi_I_mul_div_sin_sq (n j : ℕ) :
    ∑ k ∈ Finset.Ico 1 n,
      Complex.exp (-2 * Real.pi * Complex.I * k * j / n) /
        (Real.sin (Real.pi * k / n) : ℂ) ^ 2 = fourierCosecantSqSum n j := by
  rw [← conj_fourierCosecantSqSum n j, fourierCosecantSqSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_div₀, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `Complex.fourierCosecantSqSum n` is `n`-periodic in its second argument. -/
theorem fourierCosecantSqSum_add_right (n j : ℕ) :
    fourierCosecantSqSum n (j + n) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_eq_ofReal, fourierCosecantSqSum_eq_ofReal,
    Real.fourierCosecantSqSum_add_right]

/-- `Complex.fourierCosecantSqSum n j` depends on `j` only modulo `n`. -/
theorem fourierCosecantSqSum_mod (n j : ℕ) :
    fourierCosecantSqSum n (j % n) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_eq_ofReal, fourierCosecantSqSum_eq_ofReal,
    Real.fourierCosecantSqSum_mod]

/-- Periodicity specialization
`Complex.fourierCosecantSqSum n n = Complex.fourierCosecantSqSum n 0`. -/
theorem fourierCosecantSqSum_self (n : ℕ) :
    fourierCosecantSqSum n n = fourierCosecantSqSum n 0 := by
  rw [fourierCosecantSqSum_eq_ofReal, fourierCosecantSqSum_eq_ofReal,
    Real.fourierCosecantSqSum_self]

/-- Reflection symmetry `Complex.fourierCosecantSqSum n (n - j) = Complex.fourierCosecantSqSum n j`
for `j ≤ n`. -/
theorem fourierCosecantSqSum_sub {n j : ℕ} (hj : j ≤ n) :
    fourierCosecantSqSum n (n - j) = fourierCosecantSqSum n j := by
  rw [fourierCosecantSqSum_eq_ofReal, fourierCosecantSqSum_eq_ofReal,
    Real.fourierCosecantSqSum_sub hj]

/-- Squared modulus of the root-of-unity chord `exp (2 * π * I * k / n) - 1` in terms of
`4 * sin (π * k / n) ^ 2`. -/
theorem normSq_exp_two_pi_I_mul_div_sub_one (n : ℕ) (k : ℤ) :
    Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * k / n) - 1) =
      4 * (Real.sin (Real.pi * k / n)) ^ 2 := by
  set θ : ℝ := Real.pi * k / n
  have hθ : (2 : ℂ) * Real.pi * Complex.I * k / n = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [hθ, exp_two_pi_I_real_eq]
  have hsub : (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I - 1 =
      ((Real.cos (2 * θ) - 1 : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsub, Complex.normSq_add_mul_I]
  have hpyth : (Real.cos (2 * θ)) ^ 2 + (Real.sin (2 * θ)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * θ)
  have htwo : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hpyth2 : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- For `1 ≤ k < n`, the `n`-th root of unity `exp (2 * π * I * k / n)` is distinct from `1`. -/
theorem exp_two_pi_I_div_ne_one {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k < n) :
    Complex.exp (2 * Real.pi * Complex.I * k / n) ≠ 1 := by
  intro h
  have hnorm : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) / n) - 1) = 0 := by
    simp [h]
  rw [normSq_exp_two_pi_I_mul_div_sub_one] at hnorm
  have hpos : 0 < (Real.sin (Real.pi * k / n)) ^ 2 := Real.sin_sq_pi_mul_div_pos hk₁ hkn
  simp only [Int.cast_natCast] at hnorm
  linarith

/-- Complete geometric character sum over `n`-th roots of unity: for `1 ≤ n` and `m : ℤ`,
`∑ k ∈ Finset.range n, exp (2 * π * I * m * k / n)` equals `n` if `(n : ℤ) ∣ m` and `0`
otherwise. -/
theorem sum_range_exp_two_pi_I_mul_div {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ k ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * m * k / n) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * k / n) = ζ ^ k := by
    intro k
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      refine Complex.exp_eq_one_iff.mpr ⟨q, ?_⟩
      push_cast
      field_simp
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ
      rcases Complex.exp_eq_one_iff.mp hζ with ⟨q, hq⟩
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (2 : ℂ) * Real.pi * Complex.I * m =
          (2 : ℂ) * Real.pi * Complex.I * ((n : ℂ) * q) := by
        have hq' : 2 * (Real.pi : ℂ) * Complex.I * m / n = q * (2 * Real.pi * Complex.I) := hq
        rw [div_eq_iff hn0] at hq'
        linear_combination hq'
      have hm_eq : (m : ℂ) = (((n : ℤ) * q : ℤ) : ℂ) := by
        push_cast
        exact mul_left_cancel₀ h2pi hmul
      exact hdiv ⟨q, Int.cast_injective hm_eq⟩
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_natCast_mul]
      refine Complex.exp_eq_one_iff.mpr ⟨m, ?_⟩
      field_simp
    rw [geom_sum_eq hζ_ne n, hζn, sub_self, zero_div]

/-- Punctured geometric character sum over `Finset.Ico 1 n`: for `2 ≤ n` and `m : ℤ`,
`∑ k ∈ Finset.Ico 1 n, exp (2 * π * I * m * k / n)` equals `n - 1` if `(n : ℤ) ∣ m` and `-1`
otherwise. -/
theorem sum_Ico_exp_two_pi_I_mul_div {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    ∑ k ∈ Finset.Ico 1 n, Complex.exp (2 * Real.pi * Complex.I * m * k / n) =
      if (n : ℤ) ∣ m then (n : ℂ) - 1 else -1 := by
  have hrange := sum_range_exp_two_pi_I_mul_div (by omega : 1 ≤ n) m
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hrange
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero] at hrange
  split_ifs with hdiv <;> simp only [hdiv, ↓reduceIte] at hrange
  · linear_combination hrange
  · linear_combination hrange

end Complex

namespace Real

/-- Complete discrete cosine orthogonality sum over `Finset.range n` for `1 ≤ n` and `m : ℤ`. -/
theorem sum_range_cos_two_pi_mul_div {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * m * k / n) =
      if (n : ℤ) ∣ m then (n : ℝ) else 0 := by
  have h := congrArg Complex.re (Complex.sum_range_exp_two_pi_I_mul_div hn m)
  rw [Complex.re_sum] at h
  have hre : ∀ k : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I * m * k / n)).re =
        Real.cos (2 * Real.pi * m * k / n) := by
    intro k
    have hθ : (2 : ℂ) * Real.pi * Complex.I * m * k / n =
        ((2 * Real.pi * (m : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hθ, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre] at h
  rw [h]
  split_ifs <;> simp

/-- Punctured discrete cosine orthogonality sum over `Finset.Ico 1 n` for `2 ≤ n` and `m : ℤ`. -/
theorem sum_Ico_cos_two_pi_mul_div {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    ∑ k ∈ Finset.Ico 1 n, Real.cos (2 * Real.pi * m * k / n) =
      if (n : ℤ) ∣ m then (n : ℝ) - 1 else -1 := by
  have hrange := sum_range_cos_two_pi_mul_div (by omega : 1 ≤ n) m
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hrange
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hrange
  split_ifs with hdiv <;> simp only [hdiv, ↓reduceIte] at hrange <;> linarith

/-! ### Main quadratic closed form for `fourierCosecantSqSum` -/

private lemma two_mul_sum_range (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 = (m : ℝ) * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma fourierCosecantSqSum_second_diff {n j : ℕ} (hn : 2 ≤ n) (hj₁ : 1 ≤ j) (hjn : j < n) :
    fourierCosecantSqSum n (j + 1) - 2 * fourierCosecantSqSum n j +
        fourierCosecantSqSum n (j - 1) = 4 := by
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      Real.cos (2 * Real.pi * k * ((j + 1 : ℕ) : ℝ) / n) / (Real.sin (Real.pi * k / n)) ^ 2 -
        2 * (Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2) +
        Real.cos (2 * Real.pi * k * ((j - 1 : ℕ) : ℝ) / n) / (Real.sin (Real.pi * k / n)) ^ 2 =
        -4 * Real.cos (2 * Real.pi * (j : ℤ) * k / n) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk₁, hkn⟩
    have hsin_ne : (Real.sin (Real.pi * k / n)) ^ 2 ≠ 0 := (sin_sq_pi_mul_div_pos hk₁ hkn).ne'
    have h1 : 2 * Real.pi * k * ((j + 1 : ℕ) : ℝ) / n =
        2 * Real.pi * k * j / n + 2 * Real.pi * k / n := by
      push_cast
      ring
    have h2 : 2 * Real.pi * k * ((j - 1 : ℕ) : ℝ) / n =
        2 * Real.pi * k * j / n - 2 * Real.pi * k / n := by
      rw [Nat.cast_sub hj₁]
      ring
    have hdiff := cos_add_sub_two_mul_cos_add_cos_sub
      (2 * Real.pi * k * j / n) (2 * Real.pi * k / n)
    have hhalf : (2 * Real.pi * k / n) / 2 = Real.pi * k / n := by ring
    rw [hhalf] at hdiff
    rw [h1, h2, show (Real.cos (2 * Real.pi * k * j / n + 2 * Real.pi * k / n)) /
          (Real.sin (Real.pi * k / n)) ^ 2 -
        2 * (Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2) +
        Real.cos (2 * Real.pi * k * j / n - 2 * Real.pi * k / n) /
          (Real.sin (Real.pi * k / n)) ^ 2 =
        (Real.cos (2 * Real.pi * k * j / n + 2 * Real.pi * k / n) -
          2 * Real.cos (2 * Real.pi * k * j / n) +
          Real.cos (2 * Real.pi * k * j / n - 2 * Real.pi * k / n)) /
          (Real.sin (Real.pi * k / n)) ^ 2 by ring,
      hdiff, mul_div_cancel_right₀ _ hsin_ne]
    simp only [Int.cast_natCast]
    congr 2
    ring
  have hsum : fourierCosecantSqSum n (j + 1) - 2 * fourierCosecantSqSum n j +
      fourierCosecantSqSum n (j - 1) =
      ∑ k ∈ Finset.Ico 1 n, (-4 * Real.cos (2 * Real.pi * (j : ℤ) * k / n)) := by
    rw [fourierCosecantSqSum_def, fourierCosecantSqSum_def, fourierCosecantSqSum_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hndiv : ¬ ((n : ℤ) ∣ (j : ℤ)) := by
    intro hdiv
    have hle : (n : ℤ) ≤ (j : ℤ) := Int.le_of_dvd (by omega) hdiv
    omega
  rw [hsum, ← Finset.mul_sum, sum_Ico_cos_two_pi_mul_div hn (j : ℤ)]
  simp only [hndiv, ↓reduceIte]
  ring

private lemma fourierCosecantSqSum_quad_interp {n : ℕ} (hn : 2 ≤ n) :
    ∀ m ≤ n, fourierCosecantSqSum n m =
      fourierCosecantSqSum n 0 +
        (m : ℝ) * (fourierCosecantSqSum n 1 - fourierCosecantSqSum n 0 - 2) +
        2 * (m : ℝ) ^ 2 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp
    · rcases m with _ | k
      · simp
        ring
      · have hj₁ : 1 ≤ k + 1 := by omega
        have hjn : k + 1 < n := by omega
        have hdiff := fourierCosecantSqSum_second_diff hn hj₁ hjn
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        have hsub : k + 1 - 1 = k := rfl
        rw [hsub] at hdiff
        push_cast at ih1 ⊢
        linarith

private lemma sum_range_fourierCosecantSqSum_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range n, fourierCosecantSqSum n j = 0 := by
  simp only [fourierCosecantSqSum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk₁, hkn⟩
  have hdiv : ∀ j : ℕ,
      Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 =
        Real.cos (2 * Real.pi * (k : ℤ) * j / n) * ((Real.sin (Real.pi * k / n)) ^ 2)⁻¹ :=
    fun j ↦ by rw [div_eq_mul_inv]; simp only [Int.cast_natCast]
  simp_rw [hdiv, ← Finset.sum_mul]
  have hndiv : ¬ ((n : ℤ) ∣ (k : ℤ)) := by
    intro hdiv_k
    have hle : (n : ℤ) ≤ (k : ℤ) := Int.le_of_dvd (by omega) hdiv_k
    omega
  rw [sum_range_cos_two_pi_mul_div (by omega : 1 ≤ n) (k : ℤ)]
  simp [hndiv]

/-- Closed-form quadratic evaluation of `Real.fourierCosecantSqSum n j` for `1 ≤ n` and `j ≤ n`:
`fourierCosecantSqSum n j = (n ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3`. -/
theorem fourierCosecantSqSum_eq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    fourierCosecantSqSum n j = ((n : ℝ) ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn₂
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp
    · simp
  · have hn2 : 2 ≤ n := hn₂
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set Δ : ℝ := fourierCosecantSqSum n 1 - fourierCosecantSqSum n 0 - 2
    have hself : fourierCosecantSqSum n n = fourierCosecantSqSum n 0 :=
      fourierCosecantSqSum_self n
    have h_at_n := fourierCosecantSqSum_quad_interp hn2 n le_rfl
    have hΔ_mul : (n : ℝ) * (Δ + 2 * n) = 0 := by linarith
    have hΔ : Δ = -2 * (n : ℝ) := by
      have h0 : Δ + 2 * n = 0 := (mul_eq_zero.mp hΔ_mul).resolve_left hn_ne
      linarith
    have hj_form : ∀ m ≤ n, fourierCosecantSqSum n m =
        fourierCosecantSqSum n 0 - 2 * n * m + 2 * (m : ℝ) ^ 2 := by
      intro m hm
      have hq := fourierCosecantSqSum_quad_interp hn2 m hm
      change fourierCosecantSqSum n m = fourierCosecantSqSum n 0 + m * Δ + 2 * (m : ℝ) ^ 2 at hq
      rw [hq, hΔ]
      ring
    have hmean : ∑ m ∈ Finset.range n, fourierCosecantSqSum n m =
        (n : ℝ) * fourierCosecantSqSum n 0 -
          2 * n * (∑ m ∈ Finset.range n, (m : ℝ)) +
          2 * (∑ m ∈ Finset.range n, (m : ℝ) ^ 2) := by
      calc
        ∑ m ∈ Finset.range n, fourierCosecantSqSum n m =
            ∑ m ∈ Finset.range n,
              (fourierCosecantSqSum n 0 - 2 * n * (m : ℝ) + 2 * (m : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun m hm ↦ hj_form m (Finset.mem_range.mp hm).le
        _ = (n : ℝ) * fourierCosecantSqSum n 0 -
              2 * n * (∑ m ∈ Finset.range n, (m : ℝ)) +
              2 * (∑ m ∈ Finset.range n, (m : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hzero := sum_range_fourierCosecantSqSum_eq_zero hn2
    have h1 := two_mul_sum_range n
    have h2 := six_mul_sum_range_sq n
    have hS0_mul : (n : ℝ) * (3 * fourierCosecantSqSum n 0 - ((n : ℝ) ^ 2 - 1)) = 0 := by
      nlinarith
    have hS0 : fourierCosecantSqSum n 0 = ((n : ℝ) ^ 2 - 1) / 3 := by
      have h0 : 3 * fourierCosecantSqSum n 0 - ((n : ℝ) ^ 2 - 1) = 0 :=
        (mul_eq_zero.mp hS0_mul).resolve_left hn_ne
      linarith
    rw [hj_form j hj, hS0]
    ring

/-- Raw sum closed form for `∑ k ∈ Finset.Ico 1 n, cos (2 * π * k * j / n) / sin (π * k / n) ^ 2`
when `1 ≤ n` and `j ≤ n`. -/
theorem sum_cos_two_pi_mul_div_sin_sq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, Real.cos (2 * Real.pi * k * j / n) / (Real.sin (Real.pi * k / n)) ^ 2 =
      ((n : ℝ) ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3 :=
  fourierCosecantSqSum_eq hn hj

/-- Closed form of `Real.fourierCosecantSqSum n j` for arbitrary `j : ℕ` when `1 ≤ n` via modular
reduction `j % n`. -/
theorem fourierCosecantSqSum_eq_mod {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    fourierCosecantSqSum n j =
      ((n : ℝ) ^ 2 - 6 * n * ((j % n : ℕ) : ℝ) + 6 * ((j % n : ℕ) : ℝ) ^ 2 - 1) / 3 := by
  rw [← fourierCosecantSqSum_mod, fourierCosecantSqSum_eq hn (Nat.mod_lt j hn).le]

/-! ### Classical specializations (`j = 0`, `j = 1`, `j = n - 1`) -/

/-- Specialization of `Real.fourierCosecantSqSum` at `j = 0` for `1 ≤ n`. -/
theorem fourierCosecantSqSum_zero_right {n : ℕ} (hn : 1 ≤ n) :
    fourierCosecantSqSum n 0 = ((n : ℝ) ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_eq hn (Nat.zero_le n)]
  simp

/-- Classical unweighted cosecant-squared sum:
`∑ k ∈ Finset.Ico 1 n, 1 / sin (π * k / n) ^ 2 = (n ^ 2 - 1) / 3` for `1 ≤ n`. -/
theorem sum_inv_sin_sq_pi_mul_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / (Real.sin (Real.pi * k / n)) ^ 2 = ((n : ℝ) ^ 2 - 1) / 3 := by
  have h := fourierCosecantSqSum_zero_right hn
  simpa [fourierCosecantSqSum_def] using h

/-- Fundamental-mode specialization `j = 1` of `Real.fourierCosecantSqSum` for `1 ≤ n`. -/
theorem fourierCosecantSqSum_one {n : ℕ} (hn : 1 ≤ n) :
    fourierCosecantSqSum n 1 = ((n : ℝ) - 1) * (n - 5) / 3 := by
  rw [fourierCosecantSqSum_eq hn hn]
  push_cast
  ring

/-- Complementary fundamental-mode specialization `j = n - 1` of `Real.fourierCosecantSqSum`
for `2 ≤ n`. -/
theorem fourierCosecantSqSum_pred {n : ℕ} (hn : 2 ≤ n) :
    fourierCosecantSqSum n (n - 1) = ((n : ℝ) - 1) * (n - 5) / 3 := by
  rw [fourierCosecantSqSum_sub (by omega : 1 ≤ n), fourierCosecantSqSum_one (by omega)]

end Real

namespace Complex

/-- Closed-form quadratic evaluation of `Complex.fourierCosecantSqSum n j` for `1 ≤ n` and
`j ≤ n`: `fourierCosecantSqSum n j = (n ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3`. -/
theorem fourierCosecantSqSum_eq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    fourierCosecantSqSum n j = ((n : ℂ) ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_eq hn hj]
  push_cast
  ring

/-- Raw sum closed form for
`∑ k ∈ Finset.Ico 1 n, exp (2 * π * I * k * j / n) / sin (π * k / n) ^ 2` when `1 ≤ n` and
`j ≤ n`. -/
theorem sum_exp_two_pi_I_mul_div_sin_sq {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
      Complex.exp (2 * Real.pi * Complex.I * k * j / n) /
        (Real.sin (Real.pi * k / n) : ℂ) ^ 2 =
      ((n : ℂ) ^ 2 - 6 * n * j + 6 * j ^ 2 - 1) / 3 :=
  fourierCosecantSqSum_eq hn hj

/-- Closed form of `Complex.fourierCosecantSqSum n j` for arbitrary `j : ℕ` when `1 ≤ n` via
modular reduction `j % n`. -/
theorem fourierCosecantSqSum_eq_mod {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    fourierCosecantSqSum n j =
      ((n : ℂ) ^ 2 - 6 * n * ((j % n : ℕ) : ℂ) + 6 * ((j % n : ℕ) : ℂ) ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_eq_mod hn j]
  push_cast
  ring

/-- Specialization of `Complex.fourierCosecantSqSum` at `j = 0` for `1 ≤ n`. -/
theorem fourierCosecantSqSum_zero_right {n : ℕ} (hn : 1 ≤ n) :
    fourierCosecantSqSum n 0 = ((n : ℂ) ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_zero_right hn]
  push_cast
  ring

/-- Classical unweighted cosecant-squared sum in `ℂ` for `1 ≤ n`. -/
theorem sum_inv_sin_sq_pi_mul_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / (Real.sin (Real.pi * k / n) : ℂ) ^ 2 = ((n : ℂ) ^ 2 - 1) / 3 := by
  have h := fourierCosecantSqSum_zero_right hn
  simpa [fourierCosecantSqSum_def] using h

/-- Fundamental-mode specialization `j = 1` of `Complex.fourierCosecantSqSum` for `1 ≤ n`. -/
theorem fourierCosecantSqSum_one {n : ℕ} (hn : 1 ≤ n) :
    fourierCosecantSqSum n 1 = ((n : ℂ) - 1) * (n - 5) / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_one hn]
  push_cast
  ring

/-- Raw fundamental-mode complex cosecant-squared sum
`∑ k ∈ Finset.Ico 1 n, exp (2 * π * I * k / n) / sin (π * k / n) ^ 2 = (n - 1) * (n - 5) / 3`
for `1 ≤ n`. -/
theorem sum_exp_two_pi_I_div_sin_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
      Complex.exp (2 * Real.pi * Complex.I * k / n) /
        (Real.sin (Real.pi * k / n) : ℂ) ^ 2 =
      ((n : ℂ) - 1) * (n - 5) / 3 := by
  simpa [fourierCosecantSqSum_def] using fourierCosecantSqSum_one hn

/-- Raw conjugate fundamental-mode complex cosecant-squared sum
`∑ k ∈ Finset.Ico 1 n, exp (-2 * π * I * k / n) / sin (π * k / n) ^ 2 = (n - 1) * (n - 5) / 3`
for `1 ≤ n`. -/
theorem sum_exp_neg_two_pi_I_div_sin_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
      Complex.exp (-2 * Real.pi * Complex.I * k / n) /
        (Real.sin (Real.pi * k / n) : ℂ) ^ 2 =
      ((n : ℂ) - 1) * (n - 5) / 3 := by
  have h := sum_exp_neg_two_pi_I_mul_div_sin_sq n 1
  simpa using h.trans (fourierCosecantSqSum_one hn)

/-- Complementary fundamental-mode specialization `j = n - 1` of `Complex.fourierCosecantSqSum`
for `2 ≤ n`. -/
theorem fourierCosecantSqSum_pred {n : ℕ} (hn : 2 ≤ n) :
    fourierCosecantSqSum n (n - 1) = ((n : ℂ) - 1) * (n - 5) / 3 := by
  rw [fourierCosecantSqSum_sub (by omega : 1 ≤ n), fourierCosecantSqSum_one (by omega)]

end Complex

/-! ### Concrete polygon-mode witnesses and domain-bound sharpness -/

namespace Real

/-- Equilateral-triangle (`n = 3`, `j = 0`) cosecant-squared sum evaluation: `8 / 3`. -/
theorem fourierCosecantSqSum_three_zero : fourierCosecantSqSum 3 0 = 8 / 3 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Equilateral-triangle (`n = 3`, `j = 1`) Fourier cosecant-squared sum evaluation: `-4 / 3`. -/
theorem fourierCosecantSqSum_three_one : fourierCosecantSqSum 3 1 = -4 / 3 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Equilateral-triangle (`n = 3`, `j = 2`) Fourier cosecant-squared sum evaluation: `-4 / 3`. -/
theorem fourierCosecantSqSum_three_two : fourierCosecantSqSum 3 2 = -4 / 3 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Square (`n = 4`, `j = 0`) cosecant-squared sum evaluation: `5`. -/
theorem fourierCosecantSqSum_four_zero : fourierCosecantSqSum 4 0 = 5 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Square (`n = 4`, `j = 1`) Fourier cosecant-squared sum evaluation: `-1`. -/
theorem fourierCosecantSqSum_four_one : fourierCosecantSqSum 4 1 = -1 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Square (`n = 4`, `j = 2`) alternating Fourier cosecant-squared sum evaluation: `-3`. -/
theorem fourierCosecantSqSum_four_two : fourierCosecantSqSum 4 2 = -3 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Regular-pentagon (`n = 5`, `j = 1`) zero-crossing of the fundamental Fourier mode: `0`. -/
theorem fourierCosecantSqSum_five_one : fourierCosecantSqSum 5 1 = 0 := by
  rw [fourierCosecantSqSum_eq (by decide) (by decide)]
  norm_num

/-- Out-of-range evaluation at `n = 2, j = 3`: `fourierCosecantSqSum 2 3 = -1`. -/
theorem fourierCosecantSqSum_two_three : fourierCosecantSqSum 2 3 = -1 := by
  have hper : fourierCosecantSqSum 2 3 = fourierCosecantSqSum 2 1 :=
    fourierCosecantSqSum_add_right 2 1
  rw [hper, fourierCosecantSqSum_one (by decide)]
  norm_num

/-- Sharpness of the upper bound `j ≤ n` in `Real.fourierCosecantSqSum_eq`: at `n = 2, j = 3`,
`fourierCosecantSqSum 2 3 = -1` differs from `(2 ^ 2 - 6 * 2 * 3 + 6 * 3 ^ 2 - 1) / 3 = 7`. -/
theorem fourierCosecantSqSum_two_three_ne_quadratic :
    fourierCosecantSqSum 2 3 ≠ ((2 : ℝ) ^ 2 - 6 * 2 * 3 + 6 * 3 ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_two_three]
  norm_num

/-- Sharpness of the lower bound `1 ≤ n` in `Real.fourierCosecantSqSum_eq`: at `n = 0, j = 0`,
`fourierCosecantSqSum 0 0 = 0` differs from `(0 ^ 2 - 6 * 0 * 0 + 6 * 0 ^ 2 - 1) / 3 = -1 / 3`. -/
theorem fourierCosecantSqSum_zero_zero_ne_quadratic :
    fourierCosecantSqSum 0 0 ≠ ((0 : ℝ) ^ 2 - 6 * 0 * 0 + 6 * 0 ^ 2 - 1) / 3 := by
  rw [fourierCosecantSqSum_zero_left]
  norm_num

end Real

namespace Complex

/-- Equilateral-triangle (`n = 3`, `j = 0`) complex cosecant-squared sum evaluation: `8 / 3`. -/
theorem fourierCosecantSqSum_three_zero : fourierCosecantSqSum 3 0 = 8 / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_three_zero]
  norm_num

/-- Equilateral-triangle (`n = 3`, `j = 1`) complex Fourier cosecant-squared sum evaluation:
`-4 / 3`. -/
theorem fourierCosecantSqSum_three_one : fourierCosecantSqSum 3 1 = -4 / 3 := by
  rw [fourierCosecantSqSum_eq_ofReal, Real.fourierCosecantSqSum_three_one]
  norm_num

end Complex

end PaperLib
