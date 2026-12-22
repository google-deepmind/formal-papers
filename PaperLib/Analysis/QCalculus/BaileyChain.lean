module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Data.Pi.Interval
import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Bailey Pairs, Multi-Fold Bailey Doubling, and Base-Change Transformations

Algebraic Layer 3 theory of univariate and multi-fold Bailey pairs over arbitrary fields built
directly on `TauCeti.qPochhammer`:

1. **Univariate and $l$-fold Bailey pairs**: `IsBaileyPair`, `IsMultiBaileyPair`, linear closure,
   tensor products (`IsMultiBaileyPair.prod`), the $l = 1$ equivalence
   `isBaileyPair_iff_isMultiBaileyPair_one`, and unit/negative witnesses.
2. **Terminating $q$-Chu--Vandermonde kernel and terminating Bailey lemma**:
   `sum_qChuVandermonde_bailey` and `IsBaileyPair.terminating_bailey_lemma`.
3. **Generalized $l$-fold Bailey doubling**: distinct-parameter doubling on `Fin (2 * l)` via
   `evenIdx`, `oddIdx`, `doubledParam`, `doubledBaileyAlpha`, `doubledBaileyBeta`,
   `IsMultiBaileyPair.doubled`, and `IsMultiBaileyPair.doubled_const`.
4. **Finite weak Bailey step and base-change transformations $B_1$ and $B_2$**:
   `sum_weak_bailey_kernel`, `IsBaileyPair.weakBaileyStep`, `sum_baileyBaseChangeB1_kernel`,
   `sum_baileyBaseChangeB2_kernel`, `IsBaileyPair.baseChangeB1`, and `IsBaileyPair.baseChangeB2`.
5. **Non-vacuity and active-hypothesis witnesses**: universal positive/negative witnesses over any
   field and a rational active-hypothesis witness `isBaileyPair_rat_chain_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_succ qPochhammer_succ' qPochhammer_add)

section PrivateHelpers

variable {F : Type*} [Field F]

private lemma qPochhammer_split_le {a q : F} {k m : ℕ} (hkm : k ≤ m) :
    qPochhammer a q m = qPochhammer a q k * qPochhammer (a * q ^ k) q (m - k) := by
  rw [← qPochhammer_add, Nat.add_sub_of_le hkm]

private lemma qPochhammer_ne_zero_of_le {a q : F} {k m : ℕ}
    (hkm : k ≤ m) (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 :=
  left_ne_zero_of_mul (qPochhammer_split_le (a := a) (q := q) hkm ▸ hm)

private lemma qPochhammer_succ_pow (q : F) (m : ℕ) :
    qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_mul_succ_pow (a q : F) (m : ℕ) :
    qPochhammer (a * q) q (m + 1) = qPochhammer (a * q) q m * (1 - a * q ^ (m + 1)) := by
  rw [qPochhammer_succ, mul_assoc, ← pow_succ']

private lemma qPochhammer_add_two_mul (a q : F) {m r : ℕ} (hr : r ≤ m) :
    qPochhammer (a * q) q (m + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q (m - r) := by
  rw [show a * q ^ (2 * r) * q = a * q * q ^ (2 * r) by ring, ← qPochhammer_add,
    show 2 * r + (m - r) = m + r by omega]

private lemma qPochhammer_sq_mul_sq (a q : F) (m : ℕ) :
    qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) m =
      qPochhammer (a * q) q m * qPochhammer (-a * q) q m := by
  have h := qPochhammer_sq_sq (a * q) q m
  rw [mul_pow, show -(a * q) = -a * q by ring] at h; exact h

private lemma one_sub_pow_ne_zero_of_qPochhammer {q : F} {k m : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hm : qPochhammer q q m ≠ 0) : 1 - q ^ k ≠ 0 := by
  have hsub : k = (k - 1) + 1 := by omega
  have hk := qPochhammer_ne_zero_of_le hkm hm
  rw [hsub, qPochhammer_succ_pow, ← hsub] at hk; exact right_ne_zero_of_mul hk

private lemma one_sub_pow_split {q : F} {k n : ℕ} (h : k ≤ n) :
    1 - q ^ n = (1 - q ^ (n - k)) + q ^ (n - k) * (1 - q ^ k) := by
  have hpow : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [← hpow]; ring

private lemma pow_shift_sq (a q : F) (r k : ℕ) :
    a ^ (r + k) * q ^ ((r + k) ^ 2) =
      (a ^ r * q ^ (r ^ 2)) * ((a * q ^ (2 * r)) ^ k * q ^ (k ^ 2)) := by
  rw [show (r + k) ^ 2 = r ^ 2 + 2 * r * k + k ^ 2 by ring, pow_add, pow_add, pow_add,
    mul_pow, ← pow_mul]; ring

private lemma pow_shift_sq_sub (a q : F) (r k : ℕ) :
    a ^ (r + k) * q ^ ((r + k) ^ 2 - (r + k)) =
      (a ^ r * q ^ (r ^ 2 - r)) * ((a * q ^ (2 * r)) ^ k * q ^ (k ^ 2 - k)) := by
  have hr : r ≤ r ^ 2 := by nlinarith
  have hk : k ≤ k ^ 2 := by nlinarith
  have hsq : (r + k) ^ 2 = r ^ 2 + 2 * r * k + k ^ 2 := by ring
  rw [show (r + k) ^ 2 - (r + k) = (r ^ 2 - r) + 2 * r * k + (k ^ 2 - k) by omega,
    pow_add, pow_add, pow_add, mul_pow, ← pow_mul]; ring

private lemma pow_step_shift (A q : F) {m j : ℕ} (hjm : j ≤ m) :
    q ^ (m - j) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) =
      A * q ^ (m + 1) * ((A * q) ^ j * q ^ (j ^ 2)) := by
  have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  rw [show q ^ (m - j) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) =
        A ^ (j + 1) * (q ^ (m - j) * q ^ ((j + 1) ^ 2)) by ring,
    ← pow_add, show m - j + (j + 1) ^ 2 = (m + 1) + j + j ^ 2 by omega,
    pow_succ, mul_pow, pow_add, pow_add]; ring

private lemma div_qPochhammer_succ_cancel {A q x y : F} {j : ℕ} (h1 : 1 - q ^ (j + 1) ≠ 0) :
    (1 - q ^ (j + 1)) * x / (y * (qPochhammer (A * q) q (j + 1) * qPochhammer q q (j + 1))) =
      x / ((1 - A * q) * (y * (qPochhammer (A * q * q) q j * qPochhammer q q j))) := by
  rw [qPochhammer_succ' (A * q) q j, qPochhammer_succ_pow q j,
    show y * ((1 - A * q) * qPochhammer (A * q * q) q j *
          (qPochhammer q q j * (1 - q ^ (j + 1)))) =
        (1 - q ^ (j + 1)) *
          ((1 - A * q) * (y * (qPochhammer (A * q * q) q j * qPochhammer q q j))) by ring,
    mul_div_mul_left _ _ h1]

private lemma sum_qPochhammer_split_step (b : F) (m N : ℕ) (hNm : N ≤ m + 1)
    (hb : qPochhammer b b (m + 1) ≠ 0) (c d : ℕ → F) :
    (1 - b ^ (m + 1)) * ∑ k ∈ Finset.range (N + 1), c k / (qPochhammer b b (m + 1 - k) * d k) =
      (∑ k ∈ Finset.range (min N m + 1), c k / (qPochhammer b b (m - k) * d k)) +
      ∑ j ∈ Finset.range N,
        b ^ (m - j) * (1 - b ^ (j + 1)) * c (j + 1) / (qPochhammer b b (m - j) * d (j + 1)) := by
  have hsplit : (1 - b ^ (m + 1)) *
      (∑ k ∈ Finset.range (N + 1), c k / (qPochhammer b b (m + 1 - k) * d k)) =
      (∑ k ∈ Finset.range (N + 1),
        (1 - b ^ (m + 1 - k)) * c k / (qPochhammer b b (m + 1 - k) * d k)) +
      (∑ k ∈ Finset.range (N + 1),
        b ^ (m + 1 - k) * (1 - b ^ k) * c k / (qPochhammer b b (m + 1 - k) * d k)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ m + 1 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    rw [← add_div, ← add_mul, ← one_sub_pow_split hkle]; ring
  rw [hsplit]; congr 1
  · have hterm : ∀ k ∈ Finset.range (min N m + 1),
        (1 - b ^ (m + 1 - k)) * c k / (qPochhammer b b (m + 1 - k) * d k) =
        c k / (qPochhammer b b (m - k) * d k) := fun k hk ↦ by
      have hkm : k ≤ m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hne := one_sub_pow_ne_zero_of_qPochhammer (k := m + 1 - k) (by omega) (by omega) hb
      rw [hsub, qPochhammer_succ_pow, ← hsub]; field_simp [hne]
    by_cases hN : N ≤ m
    · rw [Nat.min_eq_left hN]
      exact Finset.sum_congr rfl fun k hk ↦ hterm k (by simpa [Nat.min_eq_left hN] using hk)
    · obtain rfl : N = m + 1 := by omega
      rw [show min (m + 1) m = m by omega, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        sub_self, zero_mul, zero_div, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦
        hterm k (by simpa [show min (m + 1) m = m by omega] using hk)
  · rw [Finset.sum_range_succ']
    simp only [pow_zero, sub_self, mul_zero, zero_mul, zero_div, add_zero, Nat.succ_sub_succ]

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (j + 1), f j r) =
      ∑ r ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - r + 1), f (r + k) r := by
  trans ∑ r ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), if r ≤ j then f j r else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Finset.mem_range.mp hj
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun k ↦ r + k)
      (fun k hk ↦ by
        simp only [Finset.mem_range] at hk; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨j - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

end PrivateHelpers

/-! ### Univariate and $l$-fold Bailey pairs -/

section BaileyPairs

variable {F : Type*} [Field F]

/-- A pair `(α, β)` over a field `F` is a Bailey pair relative to `(a, q)` if for all `n : ℕ`,
$\beta_n = \sum_{r = 0}^n \alpha_r / ((a q; q)_{n + r} (q; q)_{n - r})$. -/
def IsBaileyPair (a q : F) (α β : ℕ → F) : Prop :=
  ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
    α r / (qPochhammer (a * q) q (n + r) * qPochhammer q q (n - r))

/-- Defining characterization of `QCalculus.IsBaileyPair`. -/
theorem isBaileyPair_def (a q : F) (α β : ℕ → F) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
      α r / (qPochhammer (a * q) q (n + r) * qPochhammer q q (n - r)) := Iff.rfl

@[simp, grind =] theorem isBaileyPair_iff (a q : F) (α β : ℕ → F) :
    IsBaileyPair a q α β ↔ ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
      α r / (qPochhammer (a * q) q (n + r) * qPochhammer q q (n - r)) := Iff.rfl

section UnivariateAPI

variable {a q : F} {α β α₁ β₁ α₂ β₂ : ℕ → F}

/-- For any Bailey pair `(α, β)`, `β 0 = α 0`. -/
theorem IsBaileyPair.beta_zero (h : IsBaileyPair a q α β) : β 0 = α 0 := by simpa using h 0

/-- The zero sequences `(0, 0)` form a Bailey pair relative to any `(a, q)`. -/
theorem IsBaileyPair.zero (a q : F) : IsBaileyPair a q 0 0 := fun _ ↦ by simp

/-- Pointwise sum of two Bailey pairs relative to `(a, q)`. -/
theorem IsBaileyPair.add (h₁ : IsBaileyPair a q α₁ β₁) (h₂ : IsBaileyPair a q α₂ β₂) :
    IsBaileyPair a q (α₁ + α₂) (β₁ + β₂) := fun n ↦ by
  simp only [Pi.add_apply, add_div, Finset.sum_add_distrib, ← h₁ n, ← h₂ n]

/-- Scalar multiple of a Bailey pair relative to `(a, q)`. -/
theorem IsBaileyPair.smul (c : F) (h : IsBaileyPair a q α β) :
    IsBaileyPair a q (c • α) (c • β) := fun n ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum, ← h n]

/-- Negation of a Bailey pair relative to `(a, q)`. -/
theorem IsBaileyPair.neg (h : IsBaileyPair a q α β) : IsBaileyPair a q (-α) (-β) := by
  simpa using h.smul (-1)

/-- Pointwise difference of two Bailey pairs relative to `(a, q)`. -/
theorem IsBaileyPair.sub (h₁ : IsBaileyPair a q α₁ β₁) (h₂ : IsBaileyPair a q α₂ β₂) :
    IsBaileyPair a q (α₁ - α₂) (β₁ - β₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise congruence for `QCalculus.IsBaileyPair`. -/
theorem IsBaileyPair.congr (h : IsBaileyPair a q α₁ β₁)
    (hα : ∀ r, α₁ r = α₂ r) (hβ : ∀ n, β₁ n = β₂ n) : IsBaileyPair a q α₂ β₂ := fun n ↦ by
  rw [← hβ n, h n]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hα r]

end UnivariateAPI

/-- The unit Bailey $\alpha$-sequence: `1` at `0` and `0` for `r ≥ 1`. -/
def unitBaileyAlpha (r : ℕ) : F := if r = 0 then 1 else 0

/-- Defining formula for `QCalculus.unitBaileyAlpha`. -/
theorem unitBaileyAlpha_def (r : ℕ) :
    unitBaileyAlpha (F := F) r = if r = 0 then 1 else 0 := rfl

@[simp, grind =] theorem unitBaileyAlpha_zero : unitBaileyAlpha (F := F) 0 = 1 := rfl

@[simp, grind =] theorem unitBaileyAlpha_succ (r : ℕ) :
    unitBaileyAlpha (F := F) (r + 1) = 0 := rfl

/-- The unit Bailey $\beta$-sequence $\beta_n = ((a q; q)_n (q; q)_n)^{-1}$. -/
def unitBaileyBeta (a q : F) (n : ℕ) : F := (qPochhammer (a * q) q n * qPochhammer q q n)⁻¹

/-- Defining formula for `QCalculus.unitBaileyBeta`. -/
theorem unitBaileyBeta_def (a q : F) (n : ℕ) :
    unitBaileyBeta a q n = (qPochhammer (a * q) q n * qPochhammer q q n)⁻¹ := rfl

@[simp, grind =] theorem unitBaileyBeta_zero (a q : F) : unitBaileyBeta a q 0 = 1 := by
  simp [unitBaileyBeta_def]

/-- The unit pair `(unitBaileyAlpha, unitBaileyBeta a q)` is a Bailey pair relative to `(a, q)`. -/
theorem isBaileyPair_unit (a q : F) :
    IsBaileyPair a q (unitBaileyAlpha (F := F)) (unitBaileyBeta a q) := fun n ↦ by
  rw [unitBaileyBeta_def, Finset.sum_range_succ']; simp [unitBaileyAlpha_def, one_div]

/-- Negative witness: `(0, fun _ ↦ 1)` is never a Bailey pair over any field `F`. -/
theorem not_isBaileyPair_zero_const_one (a q : F) : ¬ IsBaileyPair a q 0 (fun _ ↦ 1) := by
  intro h; have h0 := h.beta_zero; simp at h0

/-- A pair `(α, β)` on `Fin l → ℕ` is an $l$-fold Bailey pair relative to `(a, q)` if for all
`n : Fin l → ℕ`, $\beta_n = \sum_{r \le n} \alpha_r / \prod_i (a_i q; q)_{n_i + r_i}
(q; q)_{n_i - r_i}$. -/
def IsMultiBaileyPair {l : ℕ} (a : Fin l → F) (q : F) (α β : (Fin l → ℕ) → F) : Prop :=
  ∀ n : Fin l → ℕ, β n = ∑ r ∈ Finset.Iic n,
    α r / ∏ i : Fin l, (qPochhammer (a i * q) q (n i + r i) * qPochhammer q q (n i - r i))

/-- Defining characterization of `QCalculus.IsMultiBaileyPair`. -/
theorem isMultiBaileyPair_def {l : ℕ} (a : Fin l → F) (q : F) (α β : (Fin l → ℕ) → F) :
    IsMultiBaileyPair a q α β ↔ ∀ n : Fin l → ℕ, β n = ∑ r ∈ Finset.Iic n,
      α r / ∏ i : Fin l, (qPochhammer (a i * q) q (n i + r i) * qPochhammer q q (n i - r i)) :=
  Iff.rfl

@[simp, grind =]
theorem isMultiBaileyPair_iff {l : ℕ} (a : Fin l → F) (q : F) (α β : (Fin l → ℕ) → F) :
    IsMultiBaileyPair a q α β ↔ ∀ n : Fin l → ℕ, β n = ∑ r ∈ Finset.Iic n,
      α r / ∏ i : Fin l, (qPochhammer (a i * q) q (n i + r i) * qPochhammer q q (n i - r i)) :=
  Iff.rfl

section MultiAPI

variable {l : ℕ} {a : Fin l → F} {q : F} {α β α₁ β₁ α₂ β₂ : (Fin l → ℕ) → F}

/-- For any $l$-fold Bailey pair `(α, β)`, `β 0 = α 0`. -/
theorem IsMultiBaileyPair.beta_zero (h : IsMultiBaileyPair a q α β) : β 0 = α 0 := by
  have h0 := h 0
  have hIic : (Finset.Iic (0 : Fin l → ℕ)) = {0} := by
    ext r; simp only [Finset.mem_Iic, Finset.mem_singleton]
    exact ⟨fun hr ↦ funext fun i ↦ Nat.le_zero.mp (hr i), fun hr ↦ hr ▸ le_rfl⟩
  rw [hIic, Finset.sum_singleton] at h0; simpa using h0

/-- The zero multi-sequences `(0, 0)` form an $l$-fold Bailey pair relative to any `(a, q)`. -/
theorem IsMultiBaileyPair.zero (a : Fin l → F) (q : F) :
    IsMultiBaileyPair a q 0 0 := fun _ ↦ by simp

/-- Pointwise sum of two $l$-fold Bailey pairs relative to `(a, q)`. -/
theorem IsMultiBaileyPair.add (h₁ : IsMultiBaileyPair a q α₁ β₁)
    (h₂ : IsMultiBaileyPair a q α₂ β₂) : IsMultiBaileyPair a q (α₁ + α₂) (β₁ + β₂) := fun n ↦ by
  simp only [Pi.add_apply, add_div, Finset.sum_add_distrib, ← h₁ n, ← h₂ n]

/-- Scalar multiple of an $l$-fold Bailey pair relative to `(a, q)`. -/
theorem IsMultiBaileyPair.smul (c : F) (h : IsMultiBaileyPair a q α β) :
    IsMultiBaileyPair a q (c • α) (c • β) := fun n ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum, ← h n]

/-- Negation of an $l$-fold Bailey pair relative to `(a, q)`. -/
theorem IsMultiBaileyPair.neg (h : IsMultiBaileyPair a q α β) :
    IsMultiBaileyPair a q (-α) (-β) := by simpa using h.smul (-1)

/-- Pointwise difference of two $l$-fold Bailey pairs relative to `(a, q)`. -/
theorem IsMultiBaileyPair.sub (h₁ : IsMultiBaileyPair a q α₁ β₁)
    (h₂ : IsMultiBaileyPair a q α₂ β₂) : IsMultiBaileyPair a q (α₁ - α₂) (β₁ - β₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise congruence for `QCalculus.IsMultiBaileyPair`. -/
theorem IsMultiBaileyPair.congr (h : IsMultiBaileyPair a q α₁ β₁)
    (hα : ∀ r, α₁ r = α₂ r) (hβ : ∀ n, β₁ n = β₂ n) : IsMultiBaileyPair a q α₂ β₂ := fun n ↦ by
  rw [← hβ n, h n]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hα r]

end MultiAPI

/-- Exact equivalence between univariate Bailey pairs and $1$-fold multi-Bailey pairs. -/
theorem isBaileyPair_iff_isMultiBaileyPair_one (a q : F) (α β : ℕ → F) :
    IsBaileyPair a q α β ↔
      IsMultiBaileyPair (fun _ : Fin 1 ↦ a) q (fun r ↦ α (r 0)) (fun n ↦ β (n 0)) := by
  have hsum : ∀ n : Fin 1 → ℕ,
      (∑ r ∈ Finset.Iic n, α (r 0) /
          ∏ i : Fin 1, (qPochhammer (a * q) q (n i + r i) * qPochhammer q q (n i - r i))) =
        ∑ r ∈ Finset.range (n 0 + 1),
          α r / (qPochhammer (a * q) q (n 0 + r) * qPochhammer q q (n 0 - r)) := fun n ↦ by
    refine Finset.sum_nbij (fun r ↦ r 0)
      (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hr 0)))
      (fun _ _ _ _ heq ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact heq)
      (fun k hk ↦ ⟨fun _ ↦ k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr fun i ↦ by
        rw [Fin.eq_zero i]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩)
      (fun _ _ ↦ by rw [Fin.prod_univ_one])
  exact ⟨fun h n ↦ (hsum n).symm ▸ h (n 0),
    fun h n ↦ by have hn := h (fun _ ↦ n); rwa [hsum] at hn⟩

/-- Tensor product of an $l_1$-fold and an $l_2$-fold Bailey pair with parameters
`Fin.append a₁ a₂`. -/
theorem IsMultiBaileyPair.prod {l₁ l₂ : ℕ} {a₁ : Fin l₁ → F} {a₂ : Fin l₂ → F} {q : F}
    {α₁ β₁ : (Fin l₁ → ℕ) → F} {α₂ β₂ : (Fin l₂ → ℕ) → F}
    (h₁ : IsMultiBaileyPair a₁ q α₁ β₁) (h₂ : IsMultiBaileyPair a₂ q α₂ β₂) :
    IsMultiBaileyPair (Fin.append a₁ a₂) q
      (fun r ↦ α₁ (fun i ↦ r (Fin.castAdd l₂ i)) * α₂ (fun j ↦ r (Fin.natAdd l₁ j)))
      (fun n ↦ β₁ (fun i ↦ n (Fin.castAdd l₂ i)) * β₂ (fun j ↦ n (Fin.natAdd l₁ j))) := by
  intro n; dsimp only
  rw [h₁ _, h₂ _, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun p ↦ Fin.append p.1 p.2)
    (fun p hp ↦ Finset.mem_Iic.mpr fun k ↦ Fin.addCases
      (fun i ↦ by simpa [Fin.append_left] using (Finset.mem_Iic.mp (Finset.mem_product.mp hp).1) i)
      (fun j ↦ by simpa [Fin.append_right] using (Finset.mem_Iic.mp (Finset.mem_product.mp hp).2) j)
      k)
    (fun _ _ _ _ heq ↦ Prod.ext
      (funext fun i ↦ by simpa [Fin.append_left] using congr_fun heq (Fin.castAdd l₂ i))
      (funext fun j ↦ by simpa [Fin.append_right] using congr_fun heq (Fin.natAdd l₁ j)))
    (fun r hr ↦ ⟨(fun i ↦ r (Fin.castAdd l₂ i), fun j ↦ r (Fin.natAdd l₁ j)),
      Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Iic.mpr fun i ↦ Finset.mem_Iic.mp hr _,
          Finset.mem_Iic.mpr fun j ↦ Finset.mem_Iic.mp hr _⟩),
      funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k⟩)
    (fun _ _ ↦ by rw [Fin.prod_univ_add]; simp [div_mul_div_comm])

/-- The $l$-fold unit Bailey $\alpha$-sequence: `1` at `0` and `0` elsewhere. -/
def unitMultiBaileyAlpha {l : ℕ} (r : Fin l → ℕ) : F := if r = 0 then 1 else 0

/-- Defining formula for `QCalculus.unitMultiBaileyAlpha`. -/
theorem unitMultiBaileyAlpha_def {l : ℕ} (r : Fin l → ℕ) :
    unitMultiBaileyAlpha (F := F) r = if r = 0 then 1 else 0 := rfl

@[simp, grind =] theorem unitMultiBaileyAlpha_zero {l : ℕ} :
    unitMultiBaileyAlpha (F := F) (0 : Fin l → ℕ) = 1 := by simp [unitMultiBaileyAlpha_def]

/-- Off the origin, `QCalculus.unitMultiBaileyAlpha` vanishes. -/
theorem unitMultiBaileyAlpha_of_ne_zero {l : ℕ} {r : Fin l → ℕ} (hr : r ≠ 0) :
    unitMultiBaileyAlpha (F := F) r = 0 := by simp [unitMultiBaileyAlpha_def, hr]

/-- The $l$-fold unit Bailey $\beta$-sequence
$\beta_n = (\prod_i (a_i q; q)_{n_i} (q; q)_{n_i})^{-1}$. -/
def unitMultiBaileyBeta {l : ℕ} (a : Fin l → F) (q : F) (n : Fin l → ℕ) : F :=
  (∏ i : Fin l, (qPochhammer (a i * q) q (n i) * qPochhammer q q (n i)))⁻¹

/-- Defining formula for `QCalculus.unitMultiBaileyBeta`. -/
theorem unitMultiBaileyBeta_def {l : ℕ} (a : Fin l → F) (q : F) (n : Fin l → ℕ) :
    unitMultiBaileyBeta a q n =
      (∏ i : Fin l, (qPochhammer (a i * q) q (n i) * qPochhammer q q (n i)))⁻¹ := rfl

@[simp, grind =] theorem unitMultiBaileyBeta_zero {l : ℕ} (a : Fin l → F) (q : F) :
    unitMultiBaileyBeta a q 0 = 1 := by simp [unitMultiBaileyBeta_def]

/-- The $l$-fold unit pair `(unitMultiBaileyAlpha, unitMultiBaileyBeta a q)` is an $l$-fold
Bailey pair relative to `(a, q)`. -/
theorem isMultiBaileyPair_unit {l : ℕ} (a : Fin l → F) (q : F) :
    IsMultiBaileyPair a q (unitMultiBaileyAlpha (F := F)) (unitMultiBaileyBeta a q) := fun n ↦ by
  rw [unitMultiBaileyBeta_def, Finset.sum_eq_single (0 : Fin l → ℕ)]
  · simp [one_div]
  · intro r _ hr; simp [unitMultiBaileyAlpha_of_ne_zero hr]
  · intro h; exact (h (Finset.mem_Iic.mpr fun _ ↦ Nat.zero_le _)).elim

/-- Negative witness: `(0, fun _ ↦ 1)` is never an $l$-fold Bailey pair over any field `F`. -/
theorem not_isMultiBaileyPair_zero_const_one {l : ℕ} (a : Fin l → F) (q : F) :
    ¬ IsMultiBaileyPair a q 0 (fun _ ↦ 1) := by
  intro h; have h0 := h.beta_zero; simp at h0

private lemma IsBaileyPair.sum_weighted_eq {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (N : ℕ) (w d : ℕ → F) :
    (∑ j ∈ Finset.range (N + 1), w j * β j / d j) =
      ∑ r ∈ Finset.range (N + 1), α r *
        ∑ k ∈ Finset.range (N - r + 1),
          w (r + k) / (d (r + k) * qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k) := by
  have h1 : (∑ j ∈ Finset.range (N + 1), w j * β j / d j) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (j + 1),
        α r * (w j / (d j * qPochhammer (a * q) q (j + r) * qPochhammer q q (j - r))) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [h j, Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_range_triangular_swap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Nat.add_sub_cancel_left, show r + k + r = 2 * r + k by omega]

end BaileyPairs

/-! ### Terminating $q$-Chu--Vandermonde kernel and terminating Bailey lemma -/

section TerminatingBailey

variable {F : Type*} [Field F]

private def qcvSum (A q : F) (m₁ m₂ : ℕ) : F :=
  ∑ k ∈ Finset.range (min m₁ m₂ + 1), A ^ k * q ^ (k ^ 2) /
    (qPochhammer q q (m₁ - k) * qPochhammer q q (m₂ - k) *
      qPochhammer (A * q) q k * qPochhammer q q k)

private lemma qcvSum_rec (A q : F) (m₁ m₂ : ℕ) (hq₁ : qPochhammer q q (m₁ + 1) ≠ 0) :
    (1 - q ^ (m₁ + 1)) * qcvSum A q (m₁ + 1) (m₂ + 1) =
      qcvSum A q m₁ (m₂ + 1) +
        (A * q ^ (m₁ + 1) / (1 - A * q)) * qcvSum (A * q) q m₁ m₂ := by
  have hstep := sum_qPochhammer_split_step q m₁ (min (m₁ + 1) (m₂ + 1)) (Nat.min_le_left _ _)
    hq₁ (fun k ↦ A ^ k * q ^ (k ^ 2))
    (fun k ↦ qPochhammer q q (m₂ + 1 - k) * (qPochhammer (A * q) q k * qPochhammer q q k))
  have h1 : qcvSum A q (m₁ + 1) (m₂ + 1) =
      ∑ k ∈ Finset.range (min (m₁ + 1) (m₂ + 1) + 1), A ^ k * q ^ (k ^ 2) /
        (qPochhammer q q (m₁ + 1 - k) *
          (qPochhammer q q (m₂ + 1 - k) * (qPochhammer (A * q) q k * qPochhammer q q k))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, hstep, show min (min (m₁ + 1) (m₂ + 1)) m₁ = min m₁ (m₂ + 1) by omega,
    show min (m₁ + 1) (m₂ + 1) = min m₁ m₂ + 1 by omega]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [qcvSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm₁ : j ≤ m₁ := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    have h1qj := one_sub_pow_ne_zero_of_qPochhammer (k := j + 1) (Nat.succ_pos j) (by omega) hq₁
    rw [Nat.succ_sub_succ,
      show q ^ (m₁ - j) * (1 - q ^ (j + 1)) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) =
        (1 - q ^ (j + 1)) * (q ^ (m₁ - j) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2))) by ring,
      ← mul_assoc (qPochhammer q q (m₁ - j)), div_qPochhammer_succ_cancel h1qj,
      pow_step_shift A q hjm₁, div_mul_div_comm]
    congr 1; ring

/-- Terminating $q$-Chu--Vandermonde summation kernel for Bailey pairs over an arbitrary field `F`,
valid whenever $(q; q)_{m_1} \ne 0$, $(q; q)_{m_2} \ne 0$, and $(A q; q)_{m_1 + m_2} \ne 0$. -/
theorem sum_qChuVandermonde_bailey (A q : F) (m₁ m₂ : ℕ)
    (hq₁ : qPochhammer q q m₁ ≠ 0) (hq₂ : qPochhammer q q m₂ ≠ 0)
    (hA : qPochhammer (A * q) q (m₁ + m₂) ≠ 0) :
    (∑ k ∈ Finset.range (min m₁ m₂ + 1),
        A ^ k * q ^ (k ^ 2) /
          (qPochhammer q q (m₁ - k) * qPochhammer q q (m₂ - k) *
            qPochhammer (A * q) q k * qPochhammer q q k)) =
      qPochhammer (A * q) q (m₁ + m₂) /
        (qPochhammer (A * q) q m₁ * qPochhammer (A * q) q m₂ *
          qPochhammer q q m₁ * qPochhammer q q m₂) := by
  change qcvSum A q m₁ m₂ = _
  induction m₁ generalizing A m₂ with
  | zero =>
    have hA₂ : qPochhammer (A * q) q m₂ ≠ 0 := by simpa using hA
    simp only [qcvSum, Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      zero_pow (by decide : 2 ≠ 0), mul_one, Nat.sub_zero, qPochhammer_zero, one_mul]
    field_simp [hA₂]
  | succ m₁ ih =>
    cases m₂ with
    | zero =>
      have hA₁ : qPochhammer (A * q) q (m₁ + 1) ≠ 0 := by simpa using hA
      simp only [qcvSum, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
        zero_pow (by decide : 2 ≠ 0), mul_one, Nat.sub_zero, qPochhammer_zero]
      field_simp [hA₁]
    | succ m₂ =>
      have hq₁_le := qPochhammer_ne_zero_of_le (Nat.le_succ m₁) hq₁
      have hq₂_le := qPochhammer_ne_zero_of_le (Nat.le_succ m₂) hq₂
      have h1qm₁ := one_sub_pow_ne_zero_of_qPochhammer (k := m₁ + 1) (Nat.succ_pos m₁) le_rfl hq₁
      have h1qm₂ := one_sub_pow_ne_zero_of_qPochhammer (k := m₂ + 1) (Nat.succ_pos m₂) le_rfl hq₂
      have hA_left : qPochhammer (A * q) q (m₁ + 1 + (m₂ + 1)) =
          (1 - A * q) * qPochhammer (A * q * q) q (m₁ + m₂ + 1) := by
        rw [show m₁ + 1 + (m₂ + 1) = (m₁ + m₂ + 1) + 1 by omega, qPochhammer_succ']
      have hrec := qcvSum_rec A q m₁ m₂ hq₁
      rw [ih A (m₂ + 1) hq₁_le hq₂ (qPochhammer_ne_zero_of_le (by omega) hA),
        ih (A * q) m₂ hq₁_le hq₂_le
          (qPochhammer_ne_zero_of_le (Nat.le_succ _) (right_ne_zero_of_mul (hA_left ▸ hA)))]
        at hrec
      have hAq1 := qPochhammer_succ' (A * q) q m₁
      have hAq2 := qPochhammer_succ' (A * q) q m₂
      have hAq12 : qPochhammer (A * q) q (m₁ + (m₂ + 1)) =
          (1 - A * q) * qPochhammer (A * q * q) q (m₁ + m₂) := by
        rw [show m₁ + (m₂ + 1) = (m₁ + m₂) + 1 by omega, qPochhammer_succ']
      have hAqm₁ := qPochhammer_mul_succ_pow A q m₁
      have hAq_tot : qPochhammer (A * q) q (m₁ + 1 + (m₂ + 1)) =
          qPochhammer (A * q) q (m₁ + (m₂ + 1)) * (1 - A * q ^ (m₁ + m₂ + 2)) := by
        rw [show m₁ + 1 + (m₂ + 1) = (m₁ + (m₂ + 1)) + 1 by omega, qPochhammer_mul_succ_pow,
          show m₁ + (m₂ + 1) + 1 = m₁ + m₂ + 2 by omega]
      have hA_m₁1 : qPochhammer (A * q) q (m₁ + 1) ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hA
      have hA_m₂1 : qPochhammer (A * q) q (m₂ + 1) ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hA
      have hstep2 : A * q ^ (m₁ + 1) / (1 - A * q) *
          (qPochhammer (A * q * q) q (m₁ + m₂) /
            (qPochhammer (A * q * q) q m₁ * qPochhammer (A * q * q) q m₂ *
              qPochhammer q q m₁ * qPochhammer q q m₂)) =
          A * q ^ (m₁ + 1) * qPochhammer (A * q) q (m₁ + (m₂ + 1)) * (1 - q ^ (m₂ + 1)) /
            (qPochhammer (A * q) q (m₁ + 1) * qPochhammer (A * q) q (m₂ + 1) *
              qPochhammer q q m₁ * qPochhammer q q (m₂ + 1)) := by
        rw [hAq12, hAq1, hAq2, qPochhammer_succ_pow q m₂]
        field_simp [left_ne_zero_of_mul (hA_left ▸ hA), right_ne_zero_of_mul (hAq1 ▸ hA_m₁1),
          right_ne_zero_of_mul (hAq2 ▸ hA_m₂1), hq₁_le, hq₂_le, h1qm₂]
      refine mul_left_cancel₀ h1qm₁ (hrec.trans ?_)
      rw [hstep2, hAq_tot, qPochhammer_succ_pow q m₁, hAqm₁]
      have hpow_comb : q ^ (m₁ + 1) * q ^ (m₂ + 1) = q ^ (m₁ + m₂ + 2) := by
        rw [← pow_add, show m₁ + 1 + (m₂ + 1) = m₁ + m₂ + 2 by omega]
      field_simp [qPochhammer_ne_zero_of_le (k := m₁) (by omega) hA, hA_m₂1, hq₁_le, hq₂, h1qm₁,
        right_ne_zero_of_mul (hAqm₁ ▸ hA_m₁1)]
      rw [← hpow_comb]; ring

private lemma sum_bailey_kernel_shift {a q : F} {N₁ N₂ r : ℕ} (hr₁ : r ≤ N₁) (hr₂ : r ≤ N₂)
    (hN₁ : qPochhammer q q N₁ ≠ 0) (hN₂ : qPochhammer q q N₂ ≠ 0)
    (ha : qPochhammer (a * q) q (N₁ + N₂) ≠ 0) :
    (qPochhammer (a * q) q (N₁ + N₂))⁻¹ *
      (∑ k ∈ Finset.range (min (N₁ - r) (N₂ - r) + 1),
        q ^ ((r + k) ^ 2) * a ^ (r + k) /
          (qPochhammer q q (N₁ - (r + k)) * qPochhammer q q (N₂ - (r + k)) *
            qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
      q ^ (r ^ 2) * a ^ r /
        (qPochhammer (a * q) q (N₁ + r) * qPochhammer (a * q) q (N₂ + r) *
          qPochhammer q q (N₁ - r) * qPochhammer q q (N₂ - r)) := by
  have hq₁ := qPochhammer_ne_zero_of_le (Nat.sub_le N₁ r) hN₁
  have hq₂ := qPochhammer_ne_zero_of_le (Nat.sub_le N₂ r) hN₂
  have hshift : a * q * q ^ (2 * r) = a * q ^ (2 * r) * q := by ring
  have htot : qPochhammer (a * q) q (N₁ + N₂) =
      qPochhammer (a * q) q (2 * r) *
        qPochhammer (a * q ^ (2 * r) * q) q (N₁ - r + (N₂ - r)) := by
    rw [← hshift, ← qPochhammer_add, show 2 * r + (N₁ - r + (N₂ - r)) = N₁ + N₂ by omega]
  have hA_ne := right_ne_zero_of_mul (htot ▸ ha)
  have hfactor :
      (∑ k ∈ Finset.range (min (N₁ - r) (N₂ - r) + 1),
          q ^ ((r + k) ^ 2) * a ^ (r + k) /
            (qPochhammer q q (N₁ - (r + k)) * qPochhammer q q (N₂ - (r + k)) *
              qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
        (q ^ (r ^ 2) * a ^ r / qPochhammer (a * q) q (2 * r)) *
          qcvSum (a * q ^ (2 * r)) q (N₁ - r) (N₂ - r) := by
    rw [qcvSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.sub_sub, Nat.sub_sub, qPochhammer_add (a * q) q (2 * r) k, hshift,
      mul_comm (q ^ ((r + k) ^ 2)), pow_shift_sq]; ring
  rw [hfactor, qcvSum, sum_qChuVandermonde_bailey (a * q ^ (2 * r)) q (N₁ - r) (N₂ - r)
      hq₁ hq₂ hA_ne,
    htot, qPochhammer_add_two_mul a q hr₁, qPochhammer_add_two_mul a q hr₂]
  set Ptot := qPochhammer (a * q ^ (2 * r) * q) q (N₁ - r + (N₂ - r))
  set P₁ := qPochhammer (a * q ^ (2 * r) * q) q (N₁ - r)
  set P₂ := qPochhammer (a * q ^ (2 * r) * q) q (N₂ - r)
  field_simp [left_ne_zero_of_mul (htot ▸ ha), hA_ne,
    qPochhammer_ne_zero_of_le (Nat.le_add_right _ _) hA_ne,
    qPochhammer_ne_zero_of_le (Nat.le_add_left _ _) hA_ne, hq₁, hq₂]

/-- The terminating Bailey lemma over an arbitrary field `F` for any Bailey pair `(α, β)` relative
to `(a, q)` and any `N₁ N₂ : ℕ` with `(q; q)_{N₁} ≠ 0`, `(q; q)_{N₂} ≠ 0`, and
`(a q; q)_{N₁ + N₂} ≠ 0`. -/
theorem IsBaileyPair.terminating_bailey_lemma {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (N₁ N₂ : ℕ)
    (hN₁ : qPochhammer q q N₁ ≠ 0) (hN₂ : qPochhammer q q N₂ ≠ 0)
    (ha : qPochhammer (a * q) q (N₁ + N₂) ≠ 0) :
    (∑ j ∈ Finset.range (min N₁ N₂ + 1),
        q ^ (j ^ 2) * a ^ j * α j /
          (qPochhammer (a * q) q (N₁ + j) * qPochhammer (a * q) q (N₂ + j) *
            qPochhammer q q (N₁ - j) * qPochhammer q q (N₂ - j))) =
      (qPochhammer (a * q) q (N₁ + N₂))⁻¹ *
        ∑ j ∈ Finset.range (min N₁ N₂ + 1),
          q ^ (j ^ 2) * a ^ j * β j / (qPochhammer q q (N₁ - j) * qPochhammer q q (N₂ - j)) := by
  symm
  rw [h.sum_weighted_eq (min N₁ N₂) (fun j ↦ q ^ (j ^ 2) * a ^ j)
    (fun j ↦ qPochhammer q q (N₁ - j) * qPochhammer q q (N₂ - j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ min N₁ N₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [mul_left_comm, show min N₁ N₂ - r = min (N₁ - r) (N₂ - r) by omega,
    sum_bailey_kernel_shift (hrm.trans (Nat.min_le_left _ _)) (hrm.trans (Nat.min_le_right _ _))
      hN₁ hN₂ ha]
  ring

end TerminatingBailey

/-! ### Generalized $l$-fold Bailey doubling -/

section MultiBaileyDoubling

/-- Even coordinate `2 * i` in `Fin (2 * l)` associated to `i : Fin l`. -/
def evenIdx {l : ℕ} (i : Fin l) : Fin (2 * l) := ⟨2 * i.val, by omega⟩

/-- Odd coordinate `2 * i + 1` in `Fin (2 * l)` associated to `i : Fin l`. -/
def oddIdx {l : ℕ} (i : Fin l) : Fin (2 * l) := ⟨2 * i.val + 1, by omega⟩

@[simp, grind =] theorem evenIdx_val {l : ℕ} (i : Fin l) : (evenIdx i).val = 2 * i.val := rfl

@[simp, grind =] theorem oddIdx_val {l : ℕ} (i : Fin l) : (oddIdx i).val = 2 * i.val + 1 := rfl

private lemma eq_evenIdx_or_oddIdx {l : ℕ} (j : Fin (2 * l)) :
    j = evenIdx ⟨j.val / 2, by omega⟩ ∨ j = oddIdx ⟨j.val / 2, by omega⟩ := by
  by_cases hpar : j.val % 2 = 0
  · exact Or.inl (by ext; simp [evenIdx]; omega)
  · exact Or.inr (by ext; simp [oddIdx]; omega)

/-- Duplicated tuple `(a₀, a₀, a₁, a₁, …, a_{l-1}, a_{l-1})` on `Fin (2 * l)`. -/
def doubledParam {α : Type*} {l : ℕ} (a : Fin l → α) : Fin (2 * l) → α :=
  fun j ↦ a ⟨j.val / 2, by omega⟩

/-- Defining formula for `QCalculus.doubledParam`. -/
theorem doubledParam_def {α : Type*} {l : ℕ} (a : Fin l → α) (j : Fin (2 * l)) :
    doubledParam a j = a ⟨j.val / 2, by omega⟩ := rfl

@[simp, grind =] theorem doubledParam_evenIdx {α : Type*} {l : ℕ} (a : Fin l → α) (i : Fin l) :
    doubledParam a (evenIdx i) = a i := by
  rw [doubledParam_def]; congr 1; apply Fin.ext; dsimp only [evenIdx_val]; omega

@[simp, grind =] theorem doubledParam_oddIdx {α : Type*} {l : ℕ} (a : Fin l → α) (i : Fin l) :
    doubledParam a (oddIdx i) = a i := by
  rw [doubledParam_def]; congr 1; apply Fin.ext; dsimp only [oddIdx_val]; omega

/-- Product over `Fin (2 * l)` factored into even--odd pairs `(evenIdx i, oddIdx i)`. -/
theorem prod_fin_two_mul {M : Type*} [CommMonoid M] {l : ℕ} (f : Fin (2 * l) → M) :
    (∏ j : Fin (2 * l), f j) = ∏ i : Fin l, (f (evenIdx i) * f (oddIdx i)) := by
  let e : Fin l × Fin 2 ≃ Fin (2 * l) :=
    { toFun := fun p ↦ if p.2.val = 0 then evenIdx p.1 else oddIdx p.1
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
      left_inv := fun ⟨i, b⟩ ↦ by
        fin_cases b
        · ext <;> simp [evenIdx]
        · ext; · simp [oddIdx]; omega
          · simp [oddIdx]
      right_inv := fun j ↦ by
        ext; by_cases h : j.val % 2 = 0 <;> simp [h, evenIdx, oddIdx] <;> omega }
  rw [← e.prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.prod_univ_two]; simp [e]

variable {F : Type*} [Field F]

/-- Doubled $\alpha$-sequence on `Fin (2 * l) → ℕ` supported on diagonal multi-indices. -/
def doubledBaileyAlpha {l : ℕ} (a : Fin l → F) (q : F) (α : (Fin l → ℕ) → F)
    (n : Fin (2 * l) → ℕ) : F :=
  if ∀ i : Fin l, n (evenIdx i) = n (oddIdx i) then
    (∏ i : Fin l, q ^ (n (evenIdx i) ^ 2) * a i ^ n (evenIdx i)) * α (fun i ↦ n (evenIdx i))
  else 0

/-- Defining formula for `QCalculus.doubledBaileyAlpha`. -/
theorem doubledBaileyAlpha_def {l : ℕ} (a : Fin l → F) (q : F) (α : (Fin l → ℕ) → F)
    (n : Fin (2 * l) → ℕ) :
    doubledBaileyAlpha a q α n =
      if ∀ i : Fin l, n (evenIdx i) = n (oddIdx i) then
        (∏ i : Fin l, q ^ (n (evenIdx i) ^ 2) * a i ^ n (evenIdx i)) *
          α (fun i ↦ n (evenIdx i))
      else 0 := rfl

@[simp, grind =]
theorem doubledBaileyAlpha_doubledParam {l : ℕ} (a : Fin l → F) (q : F) (α : (Fin l → ℕ) → F)
    (r : Fin l → ℕ) :
    doubledBaileyAlpha a q α (doubledParam r) =
      (∏ i : Fin l, q ^ (r i ^ 2) * a i ^ r i) * α r := by simp [doubledBaileyAlpha_def]

/-- Evaluation of `QCalculus.doubledBaileyAlpha` on any diagonal multi-index. -/
theorem doubledBaileyAlpha_of_eq {l : ℕ} (a : Fin l → F) (q : F) (α : (Fin l → ℕ) → F)
    {n : Fin (2 * l) → ℕ} (hn : ∀ i : Fin l, n (evenIdx i) = n (oddIdx i)) :
    doubledBaileyAlpha a q α n =
      (∏ i : Fin l, q ^ (n (evenIdx i) ^ 2) * a i ^ n (evenIdx i)) *
        α (fun i ↦ n (evenIdx i)) := by simp [doubledBaileyAlpha_def, hn]

/-- Vanishing of `QCalculus.doubledBaileyAlpha` off the diagonal. -/
theorem doubledBaileyAlpha_of_ne {l : ℕ} (a : Fin l → F) (q : F) (α : (Fin l → ℕ) → F)
    {n : Fin (2 * l) → ℕ} (hn : ∃ i : Fin l, n (evenIdx i) ≠ n (oddIdx i)) :
    doubledBaileyAlpha a q α n = 0 := by
  obtain ⟨i, hi⟩ := hn
  rw [doubledBaileyAlpha_def, ite_eq_right_iff]; intro h; exact (hi (h i)).elim

/-- Doubled $\beta$-sequence on `Fin (2 * l) → ℕ` associated to an $l$-fold Bailey pair with
distinct parameters `a : Fin l → F`. -/
def doubledBaileyBeta {l : ℕ} (a : Fin l → F) (q : F) (β : (Fin l → ℕ) → F)
    (n : Fin (2 * l) → ℕ) : F :=
  (∏ i : Fin l, qPochhammer (a i * q) q (n (evenIdx i) + n (oddIdx i)))⁻¹ *
    ∑ k ∈ Finset.Iic (fun i : Fin l ↦ min (n (evenIdx i)) (n (oddIdx i))),
      (∏ i : Fin l, q ^ (k i ^ 2) * a i ^ k i /
        (qPochhammer q q (n (evenIdx i) - k i) * qPochhammer q q (n (oddIdx i) - k i))) * β k

/-- Defining formula for `QCalculus.doubledBaileyBeta`. -/
theorem doubledBaileyBeta_def {l : ℕ} (a : Fin l → F) (q : F) (β : (Fin l → ℕ) → F)
    (n : Fin (2 * l) → ℕ) :
    doubledBaileyBeta a q β n =
      (∏ i : Fin l, qPochhammer (a i * q) q (n (evenIdx i) + n (oddIdx i)))⁻¹ *
        ∑ k ∈ Finset.Iic (fun i : Fin l ↦ min (n (evenIdx i)) (n (oddIdx i))),
          (∏ i : Fin l, q ^ (k i ^ 2) * a i ^ k i /
            (qPochhammer q q (n (evenIdx i) - k i) * qPochhammer q q (n (oddIdx i) - k i))) *
          β k := rfl

private lemma sum_Iic_triangular_swap {l : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Fin l → ℕ) (f : (Fin l → ℕ) → (Fin l → ℕ) → M) :
    (∑ k ∈ Finset.Iic m, ∑ r ∈ Finset.Iic k, f k r) =
      ∑ r ∈ Finset.Iic m, ∑ t ∈ Finset.Iic (m - r), f (r + t) r := by
  trans ∑ r ∈ Finset.Iic m, ∑ k ∈ Finset.Iic m, if r ≤ k then f k r else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_Iic, Finset.mem_filter]
    exact ⟨fun hrk ↦ ⟨hrk.trans (Finset.mem_Iic.mp hk), hrk⟩, fun h ↦ h.2⟩
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm := Finset.mem_Iic.mp hr
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun t ↦ r + t)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_Iic]
        exact ⟨fun i ↦ by
          have hti : t i ≤ m i - r i := Finset.mem_Iic.mp ht i
          have hri : r i ≤ m i := hrm i; dsimp; omega, fun i ↦ Nat.le_add_right _ _⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦ Nat.add_left_cancel (congr_fun heq i))
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hk
        exact ⟨k - r, Finset.mem_coe.mpr (Finset.mem_Iic.mpr fun i ↦
          Nat.sub_le_sub_right (hk.1 i) (r i)), funext fun i ↦ Nat.add_sub_of_le (hk.2 i)⟩)
      fun _ _ ↦ rfl

private lemma sum_Iic_prod {l : ℕ} {R : Type*} [CommSemiring R]
    (m : Fin l → ℕ) (g : Fin l → ℕ → R) :
    (∑ t ∈ Finset.Iic m, ∏ i : Fin l, g i (t i)) =
      ∏ i : Fin l, ∑ u ∈ Finset.range (m i + 1), g i u := by
  have hIic : Finset.Iic m = Fintype.piFinset (fun i : Fin l ↦ Finset.range (m i + 1)) := by
    ext t; simp only [Finset.mem_Iic, Fintype.mem_piFinset, Finset.mem_range]
    exact forall_congr' fun _ ↦ Nat.lt_succ_iff.symm
  rw [hIic, Finset.prod_univ_sum]

/-- Pointwise $l$-fold Bailey doubling identity at a fixed multi-index `n : Fin (2 * l) → ℕ`
with sharp per-index nonvanishing hypotheses. -/
theorem IsMultiBaileyPair.doubled_apply {l : ℕ} {a : Fin l → F} {q : F}
    {α β : (Fin l → ℕ) → F} (h : IsMultiBaileyPair a q α β) (n : Fin (2 * l) → ℕ)
    (heven : ∀ i : Fin l, qPochhammer q q (n (evenIdx i)) ≠ 0)
    (hodd : ∀ i : Fin l, qPochhammer q q (n (oddIdx i)) ≠ 0)
    (ha : ∀ i : Fin l, qPochhammer (a i * q) q (n (evenIdx i) + n (oddIdx i)) ≠ 0) :
    doubledBaileyBeta a q β n =
      ∑ s ∈ Finset.Iic n,
        doubledBaileyAlpha a q α s /
          ∏ j : Fin (2 * l),
            (qPochhammer (doubledParam a j * q) q (n j + s j) * qPochhammer q q (n j - s j)) := by
  let m : Fin l → ℕ := fun i ↦ min (n (evenIdx i)) (n (oddIdx i))
  let D : (Fin (2 * l) → ℕ) → F := fun s ↦
    ∏ j : Fin (2 * l),
      (qPochhammer (doubledParam a j * q) q (n j + s j) * qPochhammer q q (n j - s j))
  have hrhs : (∑ s ∈ Finset.Iic n, doubledBaileyAlpha a q α s / D s) =
      ∑ r ∈ Finset.Iic m, α r * ∏ i : Fin l, (q ^ (r i ^ 2) * a i ^ r i /
        (qPochhammer (a i * q) q (n (evenIdx i) + r i) *
          qPochhammer (a i * q) q (n (oddIdx i) + r i) *
          qPochhammer q q (n (evenIdx i) - r i) * qPochhammer q q (n (oddIdx i) - r i))) := by
    have hfilt : (∑ s ∈ Finset.Iic n, doubledBaileyAlpha a q α s / D s) =
        ∑ s ∈ (Finset.Iic n).filter (fun s ↦ ∀ i : Fin l, s (evenIdx i) = s (oddIdx i)),
          doubledBaileyAlpha a q α s / D s := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_
      simp only [Finset.mem_filter, hs, true_and] at hnot
      rw [doubledBaileyAlpha_of_ne a q α (not_forall.mp hnot), zero_div]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun r ↦ doubledParam r) ?_
      (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congr_fun heq (evenIdx i)) ?_ ?_
    · intro r hr; rw [Finset.mem_filter, Finset.mem_Iic]
      refine ⟨fun j ↦ ?_, fun _ ↦ by simp⟩
      have hrm := Finset.mem_Iic.mp hr ⟨j.val / 2, by omega⟩
      rcases eq_evenIdx_or_oddIdx j with hj | hj <;> rw [hj]
      · rw [doubledParam_evenIdx]; exact hrm.trans (Nat.min_le_left _ _)
      · rw [doubledParam_oddIdx]; exact hrm.trans (Nat.min_le_right _ _)
    · intro s hs; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hs
      refine ⟨fun i ↦ s (evenIdx i), Finset.mem_coe.mpr (Finset.mem_Iic.mpr fun i ↦
        le_min (hs.1 (evenIdx i)) (by rw [hs.2 i]; exact hs.1 (oddIdx i))), funext fun j ↦ ?_⟩
      dsimp only
      rcases eq_evenIdx_or_oddIdx j with hj | hj <;> rw [hj]
      · rw [doubledParam_evenIdx]
      · rw [doubledParam_oddIdx, hs.2 ⟨j.val / 2, by omega⟩]
    · intro r _; dsimp only [D]
      rw [doubledBaileyAlpha_doubledParam, prod_fin_two_mul]
      simp only [doubledParam_evenIdx, doubledParam_oddIdx, Finset.prod_div_distrib]
      rw [mul_comm (∏ i : Fin l, _), mul_div_assoc]
      congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  change doubledBaileyBeta a q β n = ∑ s ∈ Finset.Iic n, doubledBaileyAlpha a q α s / D s
  rw [hrhs, doubledBaileyBeta_def]
  have hsub :
      (∑ k ∈ Finset.Iic m, (∏ i : Fin l, q ^ (k i ^ 2) * a i ^ k i /
        (qPochhammer q q (n (evenIdx i) - k i) * qPochhammer q q (n (oddIdx i) - k i))) * β k) =
      ∑ k ∈ Finset.Iic m, ∑ r ∈ Finset.Iic k, α r * ∏ i : Fin l,
        (q ^ (k i ^ 2) * a i ^ k i /
          (qPochhammer q q (n (evenIdx i) - k i) * qPochhammer q q (n (oddIdx i) - k i) *
            qPochhammer (a i * q) q (k i + r i) * qPochhammer q q (k i - r i))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h k, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_assoc', mul_comm _ (α r), mul_div_assoc]
    congr 1; rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hsub, sum_Iic_triangular_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.mul_sum, ← mul_left_comm]; congr 1
  let g : Fin l → ℕ → F := fun i u ↦ q ^ ((r i + u) ^ 2) * a i ^ (r i + u) /
    (qPochhammer q q (n (evenIdx i) - (r i + u)) * qPochhammer q q (n (oddIdx i) - (r i + u)) *
      qPochhammer (a i * q) q (2 * r i + u) * qPochhammer q q u)
  have hinner :
      (∑ t ∈ Finset.Iic (m - r), ∏ i : Fin l, q ^ ((r + t) i ^ 2) * a i ^ (r + t) i /
        (qPochhammer q q (n (evenIdx i) - (r + t) i) * qPochhammer q q (n (oddIdx i) - (r + t) i) *
          qPochhammer (a i * q) q ((r + t) i + r i) * qPochhammer q q ((r + t) i - r i))) =
      ∏ i : Fin l, ∑ u ∈ Finset.range (min (n (evenIdx i) - r i) (n (oddIdx i) - r i) + 1),
        g i u := by
    trans ∑ t ∈ Finset.Iic (m - r), ∏ i : Fin l, g i (t i)
    · exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun i _ ↦ by
        simp only [g, Pi.add_apply, Nat.add_sub_cancel_left,
          show r i + t i + r i = 2 * r i + t i by omega]
    · rw [sum_Iic_prod (m - r) g]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show (m - r) i = min (n (evenIdx i) - r i) (n (oddIdx i) - r i) by
          simp only [Pi.sub_apply, m]; omega]
  rw [hinner, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hri := Finset.mem_Iic.mp hr i
  exact sum_bailey_kernel_shift (hri.trans (Nat.min_le_left _ _))
    (hri.trans (Nat.min_le_right _ _)) (heven i) (hodd i) (ha i)

/-- Generalized $l$-fold Bailey doubling with distinct parameters `a : Fin l → F`. -/
theorem IsMultiBaileyPair.doubled {l : ℕ} {a : Fin l → F} {q : F}
    {α β : (Fin l → ℕ) → F} (h : IsMultiBaileyPair a q α β)
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0)
    (ha : ∀ (i : Fin l) (m : ℕ), qPochhammer (a i * q) q m ≠ 0) :
    IsMultiBaileyPair (doubledParam a) q (doubledBaileyAlpha a q α) (doubledBaileyBeta a q β) :=
  fun n ↦ h.doubled_apply n (fun _ ↦ hq _) (fun _ ↦ hq _) (fun i ↦ ha i _)

/-- Equal-parameter specialization of $l$-fold Bailey doubling. -/
theorem IsMultiBaileyPair.doubled_const {l : ℕ} {a q : F}
    {α β : (Fin l → ℕ) → F} (h : IsMultiBaileyPair (fun _ : Fin l ↦ a) q α β)
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0) :
    IsMultiBaileyPair (fun _ : Fin (2 * l) ↦ a) q
      (doubledBaileyAlpha (fun _ : Fin l ↦ a) q α)
      (doubledBaileyBeta (fun _ : Fin l ↦ a) q β) :=
  h.doubled hq (fun _ m ↦ ha m)

end MultiBaileyDoubling

/-! ### Finite weak Bailey step and base-change transformations $B_1$ and $B_2$ -/

section WeakBaileyAndBaseChange

variable {F : Type*} [Field F]

private def weakSum (A q : F) (m : ℕ) : F :=
  ∑ k ∈ Finset.range (m + 1),
    A ^ k * q ^ (k ^ 2) / (qPochhammer q q (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)

/-- Algebraic summation kernel for the finite weak Bailey step over any field `F`, valid whenever
$(q; q)_m \ne 0$ and $(A q; q)_m \ne 0$. -/
theorem sum_weak_bailey_kernel (A q : F) (m : ℕ)
    (hq : qPochhammer q q m ≠ 0) (hA : qPochhammer (A * q) q m ≠ 0) :
    (∑ k ∈ Finset.range (m + 1),
        A ^ k * q ^ (k ^ 2) /
          (qPochhammer q q (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)) =
      1 / (qPochhammer (A * q) q m * qPochhammer q q m) := by
  change weakSum A q m = _
  induction m generalizing A with
  | zero => simp [weakSum]
  | succ m ih =>
    have hqm := qPochhammer_ne_zero_of_le (Nat.le_succ m) hq
    have h1qm := one_sub_pow_ne_zero_of_qPochhammer (k := m + 1) (Nat.succ_pos m) le_rfl hq
    have hA_left := qPochhammer_succ' (A * q) q m
    have hAqq := right_ne_zero_of_mul (hA_left ▸ hA)
    have hrec : (1 - q ^ (m + 1)) * weakSum A q (m + 1) =
        weakSum A q m + (A * q ^ (m + 1) / (1 - A * q)) * weakSum (A * q) q m := by
      have hstep := sum_qPochhammer_split_step q m (m + 1) le_rfl hq
        (fun k ↦ A ^ k * q ^ (k ^ 2)) (fun k ↦ qPochhammer (A * q) q k * qPochhammer q q k)
      have h1 : weakSum A q (m + 1) = ∑ k ∈ Finset.range (m + 2), A ^ k * q ^ (k ^ 2) /
          (qPochhammer q q (m + 1 - k) * (qPochhammer (A * q) q k * qPochhammer q q k)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hstep, show min (m + 1) m = m by omega]; congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [weakSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1qj := one_sub_pow_ne_zero_of_qPochhammer (k := j + 1) (Nat.succ_pos j) (by omega) hq
        rw [show q ^ (m - j) * (1 - q ^ (j + 1)) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) =
            (1 - q ^ (j + 1)) * (q ^ (m - j) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2))) by ring,
          div_qPochhammer_succ_cancel h1qj, pow_step_shift A q hjm, div_mul_div_comm]
        congr 1; ring
    rw [ih A hqm (qPochhammer_ne_zero_of_le (Nat.le_succ m) hA), ih (A * q) hqm hAqq] at hrec
    have hAq_succ := qPochhammer_mul_succ_pow A q m
    refine mul_left_cancel₀ h1qm (hrec.trans ?_)
    have hterm2 : A * q ^ (m + 1) / (1 - A * q) *
        (1 / (qPochhammer (A * q * q) q m * qPochhammer q q m)) =
        A * q ^ (m + 1) / (qPochhammer (A * q) q (m + 1) * qPochhammer q q m) := by
      rw [hA_left]; field_simp [left_ne_zero_of_mul (hA_left ▸ hA), hAqq, hqm]
    rw [hterm2, qPochhammer_succ_pow q m, hAq_succ]
    field_simp [qPochhammer_ne_zero_of_le (Nat.le_succ m) hA, hqm, h1qm,
      right_ne_zero_of_mul (hAq_succ ▸ hA)]; ring

/-- Transformed $\alpha$-sequence $\alpha'_r = a^r q^{r^2} \alpha_r$ for the weak Bailey step. -/
def weakBaileyStepAlpha (a q : F) (α : ℕ → F) (r : ℕ) : F := a ^ r * q ^ (r ^ 2) * α r

/-- Defining formula for `QCalculus.weakBaileyStepAlpha`. -/
theorem weakBaileyStepAlpha_def (a q : F) (α : ℕ → F) (r : ℕ) :
    weakBaileyStepAlpha a q α r = a ^ r * q ^ (r ^ 2) * α r := rfl

@[simp, grind =] theorem weakBaileyStepAlpha_zero (a q : F) (α : ℕ → F) :
    weakBaileyStepAlpha a q α 0 = α 0 := by simp [weakBaileyStepAlpha_def]

/-- Transformed $\beta$-sequence $\beta'_n = \sum_{j = 0}^n a^j q^{j^2} \beta_j / (q; q)_{n - j}$
for the weak Bailey step. -/
def weakBaileyStepBeta (a q : F) (β : ℕ → F) (n : ℕ) : F :=
  ∑ j ∈ Finset.range (n + 1), a ^ j * q ^ (j ^ 2) * β j / qPochhammer q q (n - j)

/-- Defining formula for `QCalculus.weakBaileyStepBeta`. -/
theorem weakBaileyStepBeta_def (a q : F) (β : ℕ → F) (n : ℕ) :
    weakBaileyStepBeta a q β n =
      ∑ j ∈ Finset.range (n + 1), a ^ j * q ^ (j ^ 2) * β j / qPochhammer q q (n - j) := rfl

@[simp, grind =] theorem weakBaileyStepBeta_zero (a q : F) (β : ℕ → F) :
    weakBaileyStepBeta a q β 0 = β 0 := by simp [weakBaileyStepBeta_def]

private lemma sum_shift_sq_factor (a q : F) (d : ℕ → F) (n r : ℕ) :
    (∑ k ∈ Finset.range (n - r + 1), a ^ (r + k) * q ^ ((r + k) ^ 2) /
      (d (n - (r + k)) * qPochhammer (a * q) q (2 * r + k) * qPochhammer q q k)) =
    (a ^ r * q ^ (r ^ 2) / qPochhammer (a * q) q (2 * r)) *
      ∑ k ∈ Finset.range (n - r + 1), (a * q ^ (2 * r)) ^ k * q ^ (k ^ 2) /
        (d (n - r - k) * qPochhammer (a * q ^ (2 * r) * q) q k * qPochhammer q q k) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.sub_sub, qPochhammer_add (a * q) q (2 * r) k,
    show a * q * q ^ (2 * r) = a * q ^ (2 * r) * q by ring, pow_shift_sq]; ring

/-- Pointwise finite weak Bailey step identity at a fixed index `n : ℕ`. -/
theorem IsBaileyPair.weakBaileyStep_apply {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (n : ℕ)
    (hq : qPochhammer q q n ≠ 0) (ha : qPochhammer (a * q) q (2 * n) ≠ 0) :
    weakBaileyStepBeta a q β n =
      ∑ r ∈ Finset.range (n + 1), weakBaileyStepAlpha a q α r /
        (qPochhammer (a * q) q (n + r) * qPochhammer q q (n - r)) := by
  rw [weakBaileyStepBeta_def,
    h.sum_weighted_eq n (fun j ↦ a ^ j * q ^ (j ^ 2)) (fun j ↦ qPochhammer q q (n - j))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hadd := qPochhammer_add_two_mul a q hrn
  rw [sum_shift_sq_factor a q (qPochhammer q q) n r,
    sum_weak_bailey_kernel (a * q ^ (2 * r)) q (n - r)
      (qPochhammer_ne_zero_of_le (Nat.sub_le n r) hq)
      (right_ne_zero_of_mul (hadd ▸ qPochhammer_ne_zero_of_le (by omega) ha)),
    weakBaileyStepAlpha_def, hadd]; ring

/-- Finite weak Bailey chain step over any field `F`. -/
theorem IsBaileyPair.weakBaileyStep {a q : F} {α β : ℕ → F} (h : IsBaileyPair a q α β)
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0) :
    IsBaileyPair a q (weakBaileyStepAlpha a q α) (weakBaileyStepBeta a q β) :=
  fun n ↦ h.weakBaileyStep_apply n (hq n) (ha (2 * n))

private def b1Sum (A q : F) (m : ℕ) : F :=
  ∑ k ∈ Finset.range (m + 1), A ^ k * q ^ (k ^ 2) /
    (qPochhammer (q ^ 2) (q ^ 2) (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)

private def b2Sum (A q : F) (m : ℕ) : F :=
  ∑ k ∈ Finset.range (m + 1), A ^ k * q ^ (k ^ 2 - k) /
    (qPochhammer (q ^ 2) (q ^ 2) (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)

private lemma b1Sum_rec (A q : F) (m : ℕ) (hq : qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0) :
    (1 - (q ^ 2) ^ (m + 1)) * b1Sum A q (m + 1) =
      b1Sum A q m + (A * q ^ (2 * m + 1) / (1 - A * q)) *
        (b2Sum (A * q) q m + q * b1Sum (A * q) q m) := by
  have hq1 := left_ne_zero_of_mul (qPochhammer_sq_sq q q (m + 1) ▸ hq)
  have hstep := sum_qPochhammer_split_step (q ^ 2) m (m + 1) le_rfl hq
    (fun k ↦ A ^ k * q ^ (k ^ 2)) (fun k ↦ qPochhammer (A * q) q k * qPochhammer q q k)
  have h1 : b1Sum A q (m + 1) = ∑ k ∈ Finset.range (m + 2), A ^ k * q ^ (k ^ 2) /
      (qPochhammer (q ^ 2) (q ^ 2) (m + 1 - k) *
        (qPochhammer (A * q) q k * qPochhammer q q k)) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, hstep, show min (m + 1) m = m by omega]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [b1Sum, b2Sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1qj := one_sub_pow_ne_zero_of_qPochhammer (k := j + 1) (Nat.succ_pos j) (by omega) hq1
    have hj_sq : j ≤ j ^ 2 := by nlinarith
    have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    have hfac : 1 - (q ^ 2) ^ (j + 1) = (1 - q ^ (j + 1)) * (1 + q ^ (j + 1)) := by
      rw [← pow_mul, mul_comm 2 (j + 1), pow_mul]; ring
    have hnum : (q ^ 2) ^ (m - j) * (1 + q ^ (j + 1)) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) =
        A * q ^ (2 * m + 1) * ((A * q) ^ j * q ^ (j ^ 2 - j)) +
        A * q ^ (2 * m + 1) * (q * ((A * q) ^ j * q ^ (j ^ 2))) := by
      have ha1 : q ^ (2 * (m - j)) * q ^ ((j + 1) ^ 2) =
          q ^ (2 * m + 1) * q ^ j * q ^ (j ^ 2 - j) := by
        rw [← pow_add, show 2 * (m - j) + (j + 1) ^ 2 = (2 * m + 1) + j + (j ^ 2 - j) by omega,
          pow_add, pow_add]
      have ha2 : q ^ (2 * (m - j)) * q ^ (j + 1) * q ^ ((j + 1) ^ 2) =
          q ^ (2 * m + 1) * q * q ^ j * q ^ (j ^ 2) := by
        rw [← pow_add, ← pow_add,
          show 2 * (m - j) + (j + 1) + (j + 1) ^ 2 = (2 * m + 1) + 1 + j + j ^ 2 by omega,
          pow_add, pow_add, pow_add, pow_one]
      rw [← pow_mul, pow_succ A, mul_pow]
      linear_combination A ^ j * A * ha1 + A ^ j * A * ha2
    rw [hfac, show (q ^ 2) ^ (m - j) * ((1 - q ^ (j + 1)) * (1 + q ^ (j + 1))) *
        (A ^ (j + 1) * q ^ ((j + 1) ^ 2)) = (1 - q ^ (j + 1)) *
          ((q ^ 2) ^ (m - j) * (1 + q ^ (j + 1)) * (A ^ (j + 1) * q ^ ((j + 1) ^ 2))) by ring,
      div_qPochhammer_succ_cancel h1qj, hnum, add_div, div_mul_div_comm,
      ← mul_div_assoc q, div_mul_div_comm]
    congr 1 <;> congr 1 <;> ring

private lemma b2Sum_rec (A q : F) (m : ℕ) (hq : qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0) :
    b2Sum A q (m + 1) = b1Sum A q (m + 1) + (A / (1 - A * q)) * b1Sum (A * q) q m := by
  have hq1 := left_ne_zero_of_mul (qPochhammer_sq_sq q q (m + 1) ▸ hq)
  dsimp only [b1Sum, b2Sum]
  have hstep :
      (∑ k ∈ Finset.range (m + 2), A ^ k * q ^ (k ^ 2 - k) /
        (qPochhammer (q ^ 2) (q ^ 2) (m + 1 - k) * qPochhammer (A * q) q k * qPochhammer q q k)) =
      (∑ k ∈ Finset.range (m + 2), A ^ k * q ^ (k ^ 2) /
        (qPochhammer (q ^ 2) (q ^ 2) (m + 1 - k) * qPochhammer (A * q) q k * qPochhammer q q k)) +
      (∑ k ∈ Finset.range (m + 2), (1 - q ^ k) * (A ^ k * q ^ (k ^ 2 - k)) /
        (qPochhammer (q ^ 2) (q ^ 2) (m + 1 - k) *
          (qPochhammer (A * q) q k * qPochhammer q q k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_sq : k ≤ k ^ 2 := by nlinarith
    have hpow : q ^ (k ^ 2 - k) * q ^ k = q ^ (k ^ 2) := by rw [← pow_add, Nat.sub_add_cancel hk_sq]
    rw [← mul_assoc (qPochhammer (q ^ 2) (q ^ 2) (m + 1 - k)), ← add_div]
    congr 1; rw [← hpow]; ring
  rw [hstep]; congr 1; rw [Finset.sum_range_succ']
  simp only [pow_zero, sub_self, zero_mul, zero_div, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1qj := one_sub_pow_ne_zero_of_qPochhammer (k := j + 1) (Nat.succ_pos j) (by omega) hq1
  have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have hnum : A ^ (j + 1) * q ^ ((j + 1) ^ 2 - (j + 1)) = A * ((A * q) ^ j * q ^ (j ^ 2)) := by
    rw [show (j + 1) ^ 2 - (j + 1) = j + j ^ 2 by omega, pow_succ, pow_add, mul_pow]; ring
  rw [Nat.succ_sub_succ, div_qPochhammer_succ_cancel h1qj, hnum, div_mul_div_comm]
  congr 1; ring

private lemma sum_baileyBaseChange_kernels (q : F) (m : ℕ) (A : F)
    (hq : qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) (hA : qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m ≠ 0) :
    b1Sum A q m = qPochhammer (-A * q) q (2 * m) /
        (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m) ∧
    b2Sum A q m = qPochhammer (-A) q (2 * m) /
        (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m) := by
  induction m generalizing A with
  | zero => simp [b1Sum, b2Sum]
  | succ m ih =>
    have hqm := qPochhammer_ne_zero_of_le (Nat.le_succ m) hq
    have h1q2m := one_sub_pow_ne_zero_of_qPochhammer (k := m + 1) (Nat.succ_pos m) le_rfl hq
    have hA_left : qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) (m + 1) =
        (1 - A ^ 2 * q ^ 2) * qPochhammer ((A * q) ^ 2 * q ^ 2) (q ^ 2) m := by
      rw [qPochhammer_succ']; congr 2; ring
    have h1A2_fac : 1 - A ^ 2 * q ^ 2 = (1 - A * q) * (1 + A * q) := by ring
    have h1Aq := left_ne_zero_of_mul (h1A2_fac ▸ left_ne_zero_of_mul (hA_left ▸ hA))
    have h1pAq := right_ne_zero_of_mul (h1A2_fac ▸ left_ne_zero_of_mul (hA_left ▸ hA))
    have hA_shift := right_ne_zero_of_mul (hA_left ▸ hA)
    have ihA := ih A hqm (qPochhammer_ne_zero_of_le (Nat.le_succ m) hA)
    have ihAq := ih (A * q) hqm hA_shift
    have hneg_eq : -(A * q) = -A * q := by ring
    have hP_shift : (1 + A * q) * qPochhammer (-A * q * q) q (2 * m) =
        qPochhammer (-A * q) q (2 * m + 1) := by rw [qPochhammer_succ']; ring
    have hP_mid : qPochhammer (-A * q) q (2 * m + 1) =
        qPochhammer (-A * q) q (2 * m) * (1 + A * q ^ (2 * m + 1)) := by
      rw [qPochhammer_succ, show -A * q * q ^ (2 * m) = -(A * q ^ (2 * m + 1)) by
        rw [pow_succ]; ring]; ring
    have hP_top1 : qPochhammer (-A * q) q (2 * (m + 1)) =
        qPochhammer (-A * q) q (2 * m + 1) * (1 + A * q ^ (2 * m + 2)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, qPochhammer_succ,
        show -A * q * q ^ (2 * m + 1) = -(A * q ^ (2 * m + 2)) by rw [pow_succ]; ring]; ring
    have hA_succ : qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) (m + 1) =
        qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m * (1 - A ^ 2 * q ^ (2 * m + 2)) := by
      rw [qPochhammer_succ, ← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * m = 2 * m + 2 by omega]
    have hq_succ := qPochhammer_succ_pow (q ^ 2) m
    have hf1 : b1Sum A q (m + 1) = qPochhammer (-A * q) q (2 * (m + 1)) /
        (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) (m + 1) * qPochhammer (q ^ 2) (q ^ 2) (m + 1)) := by
      have hrec := b1Sum_rec A q m hq
      rw [ihA.1, ihAq.1, ihAq.2, hneg_eq] at hrec
      set X := qPochhammer (-A * q) q (2 * m); set Y := qPochhammer (-A * q * q) q (2 * m)
      set D := qPochhammer ((A * q) ^ 2 * q ^ 2) (q ^ 2) m; set Qm := qPochhammer (q ^ 2) (q ^ 2) m
      have hterm2 : A * q ^ (2 * m + 1) / (1 - A * q) * (X / (D * Qm) + q * (Y / (D * Qm))) =
          A * q ^ (2 * m + 1) * X * ((1 + A * q) + q * (1 + A * q ^ (2 * m + 1))) /
            (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) (m + 1) * Qm) := by
        rw [hA_left, h1A2_fac]; field_simp [h1Aq, h1pAq, hA_shift, hqm]
        linear_combination A * q ^ (2 * m + 1) * q * (hP_shift.trans hP_mid)
      refine mul_left_cancel₀ h1q2m (hrec.trans ?_)
      rw [hterm2, hP_top1, hP_mid, hq_succ, hA_succ]
      have hqpow : q ^ (2 * m + 1) * q = q ^ (2 * m + 2) := by rw [← pow_succ]
      field_simp [qPochhammer_ne_zero_of_le (Nat.le_succ m) hA, hqm, h1q2m,
        right_ne_zero_of_mul (hA_succ ▸ hA)]
      rw [← hqpow]; ring
    refine ⟨hf1, ?_⟩
    rw [b2Sum_rec A q m hq, hf1, ihAq.1, hneg_eq]
    have hP_top2 : qPochhammer (-A) q (2 * (m + 1)) =
        (1 + A) * qPochhammer (-A * q) q (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, qPochhammer_succ']; ring
    have hq_succ2 : qPochhammer (q ^ 2) (q ^ 2) (m + 1) =
        qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * m + 2)) := by
      rw [hq_succ, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    set Y := qPochhammer (-A * q * q) q (2 * m)
    set D := qPochhammer ((A * q) ^ 2 * q ^ 2) (q ^ 2) m; set Qm := qPochhammer (q ^ 2) (q ^ 2) m
    have hterm2 : A / (1 - A * q) * (Y / (D * Qm)) =
        A * (1 - q ^ (2 * m + 2)) * qPochhammer (-A * q) q (2 * m + 1) /
          (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) (m + 1) *
            qPochhammer (q ^ 2) (q ^ 2) (m + 1)) := by
      rw [hA_left, h1A2_fac, hq_succ2, ← hP_shift]
      field_simp [h1Aq, h1pAq, hA_shift, hqm, right_ne_zero_of_mul (hq_succ2 ▸ hq)]
    rw [hterm2, hP_top1, hP_top2, ← add_div]; congr 1; ring

/-- Summation kernel for Bressoud's $B_1$ base-change transformation over any field `F`, valid
whenever $(q^2; q^2)_m \ne 0$ and $(A^2 q^2; q^2)_m \ne 0$. -/
theorem sum_baileyBaseChangeB1_kernel (A q : F) (m : ℕ)
    (hq : qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) (hA : qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m ≠ 0) :
    (∑ k ∈ Finset.range (m + 1),
        A ^ k * q ^ (k ^ 2) /
          (qPochhammer (q ^ 2) (q ^ 2) (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)) =
      qPochhammer (-A * q) q (2 * m) /
        (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m) :=
  (sum_baileyBaseChange_kernels q m A hq hA).1

/-- Summation kernel for Bressoud's $B_2$ base-change transformation over any field `F`, valid
whenever $(q^2; q^2)_m \ne 0$ and $(A^2 q^2; q^2)_m \ne 0$. -/
theorem sum_baileyBaseChangeB2_kernel (A q : F) (m : ℕ)
    (hq : qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) (hA : qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m ≠ 0) :
    (∑ k ∈ Finset.range (m + 1),
        A ^ k * q ^ (k ^ 2 - k) /
          (qPochhammer (q ^ 2) (q ^ 2) (m - k) * qPochhammer (A * q) q k * qPochhammer q q k)) =
      qPochhammer (-A) q (2 * m) /
        (qPochhammer (A ^ 2 * q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m) :=
  (sum_baileyBaseChange_kernels q m A hq hA).2

/-- Transformed $\alpha$-sequence $\alpha'_r = a^r q^{r^2} \alpha_r$ for the $B_1$ base change. -/
def baileyBaseChangeB1Alpha (a q : F) (α : ℕ → F) (r : ℕ) : F := a ^ r * q ^ (r ^ 2) * α r

/-- Defining formula for `QCalculus.baileyBaseChangeB1Alpha`. -/
theorem baileyBaseChangeB1Alpha_def (a q : F) (α : ℕ → F) (r : ℕ) :
    baileyBaseChangeB1Alpha a q α r = a ^ r * q ^ (r ^ 2) * α r := rfl

@[simp, grind =] theorem baileyBaseChangeB1Alpha_zero (a q : F) (α : ℕ → F) :
    baileyBaseChangeB1Alpha a q α 0 = α 0 := by simp [baileyBaseChangeB1Alpha_def]

/-- Transformed $\beta$-sequence for the $B_1$ base change $(a, q) \mapsto (a^2, q^2)$. -/
def baileyBaseChangeB1Beta (a q : F) (β : ℕ → F) (n : ℕ) : F :=
  (qPochhammer (-a * q) q (2 * n))⁻¹ *
    ∑ j ∈ Finset.range (n + 1), a ^ j * q ^ (j ^ 2) * β j / qPochhammer (q ^ 2) (q ^ 2) (n - j)

/-- Defining formula for `QCalculus.baileyBaseChangeB1Beta`. -/
theorem baileyBaseChangeB1Beta_def (a q : F) (β : ℕ → F) (n : ℕ) :
    baileyBaseChangeB1Beta a q β n =
      (qPochhammer (-a * q) q (2 * n))⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          a ^ j * q ^ (j ^ 2) * β j / qPochhammer (q ^ 2) (q ^ 2) (n - j) := rfl

@[simp, grind =] theorem baileyBaseChangeB1Beta_zero (a q : F) (β : ℕ → F) :
    baileyBaseChangeB1Beta a q β 0 = β 0 := by simp [baileyBaseChangeB1Beta_def]

private lemma baseChange_split_denom {a q : F} {n r : ℕ} (hrn : r ≤ n) :
    qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (-a * q) q (2 * r) *
        qPochhammer ((a * q ^ (2 * r)) ^ 2 * q ^ 2) (q ^ 2) (n - r) := by
  have hshift2 : a ^ 2 * q ^ 2 * (q ^ 2) ^ (2 * r) = (a * q ^ (2 * r)) ^ 2 * q ^ 2 := by
    rw [← pow_mul, mul_pow, ← pow_mul]; ring
  rw [← qPochhammer_sq_mul_sq, ← hshift2, ← qPochhammer_add,
    show 2 * r + (n - r) = n + r by omega]

/-- Pointwise $B_1$ base-change identity at a fixed index `n : ℕ`. -/
theorem IsBaileyPair.baseChangeB1_apply {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (n : ℕ)
    (hq : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0)
    (ha : qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) ≠ 0) :
    baileyBaseChangeB1Beta a q β n =
      ∑ r ∈ Finset.range (n + 1), baileyBaseChangeB1Alpha a q α r /
        (qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) * qPochhammer (q ^ 2) (q ^ 2) (n - r)) := by
  rw [baileyBaseChangeB1Beta_def, h.sum_weighted_eq n (fun j ↦ a ^ j * q ^ (j ^ 2))
    (fun j ↦ qPochhammer (q ^ 2) (q ^ 2) (n - j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hq_nr := qPochhammer_ne_zero_of_le (Nat.sub_le n r) hq
  have ha_nr : qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) ≠ 0 :=
    qPochhammer_ne_zero_of_le (by omega) ha
  have hsplit := baseChange_split_denom (a := a) (q := q) hrn
  have hA_nr := right_ne_zero_of_mul (hsplit ▸ ha_nr)
  have hadd_neg : qPochhammer (-a * q) q (2 * n) =
      qPochhammer (-a * q) q (2 * r) *
        qPochhammer (-(a * q ^ (2 * r)) * q) q (2 * (n - r)) := by
    rw [show -(a * q ^ (2 * r)) * q = -a * q * q ^ (2 * r) by ring,
      ← qPochhammer_add, show 2 * r + 2 * (n - r) = 2 * n by omega]
  have hna2n := right_ne_zero_of_mul (qPochhammer_sq_mul_sq a q (2 * n) ▸ ha)
  rw [sum_shift_sq_factor a q (qPochhammer (q ^ 2) (q ^ 2)) n r,
    sum_baileyBaseChangeB1_kernel (a * q ^ (2 * r)) q (n - r) hq_nr hA_nr,
    baileyBaseChangeB1Alpha_def, hsplit, hadd_neg]
  set P1 := qPochhammer (a * q) q (2 * r); set P2 := qPochhammer (-a * q) q (2 * r)
  set P3 := qPochhammer (-(a * q ^ (2 * r)) * q) q (2 * (n - r))
  set P4 := qPochhammer ((a * q ^ (2 * r)) ^ 2 * q ^ 2) (q ^ 2) (n - r)
  field_simp [left_ne_zero_of_mul (left_ne_zero_of_mul (hsplit ▸ ha_nr)),
    right_ne_zero_of_mul (left_ne_zero_of_mul (hsplit ▸ ha_nr)),
    right_ne_zero_of_mul (hadd_neg ▸ hna2n), hA_nr, hq_nr]

/-- Base-change transformation $B_1$ from $(a, q)$ to $(a^2, q^2)$ over any field `F`. -/
theorem IsBaileyPair.baseChangeB1 {a q : F} {α β : ℕ → F} (h : IsBaileyPair a q α β)
    (hq : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (ha : ∀ m : ℕ, qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) m ≠ 0) :
    IsBaileyPair (a ^ 2) (q ^ 2)
      (baileyBaseChangeB1Alpha a q α) (baileyBaseChangeB1Beta a q β) :=
  fun n ↦ h.baseChangeB1_apply n (hq n) (ha (2 * n))

/-- Transformed $\alpha$-sequence for the $B_2$ base change $(a, q) \mapsto (a^2, q^2)$. -/
def baileyBaseChangeB2Alpha (a q : F) (α : ℕ → F) (r : ℕ) : F :=
  ((1 + a * q ^ (2 * r)) / (1 + a)) * a ^ r * q ^ (r ^ 2 - r) * α r

/-- Defining formula for `QCalculus.baileyBaseChangeB2Alpha`. -/
theorem baileyBaseChangeB2Alpha_def (a q : F) (α : ℕ → F) (r : ℕ) :
    baileyBaseChangeB2Alpha a q α r =
      ((1 + a * q ^ (2 * r)) / (1 + a)) * a ^ r * q ^ (r ^ 2 - r) * α r := rfl

/-- At $r = 0$, `QCalculus.baileyBaseChangeB2Alpha a q α 0 = α 0` whenever `1 + a ≠ 0`. -/
theorem baileyBaseChangeB2Alpha_zero {a : F} (ha1 : 1 + a ≠ 0) (q : F) (α : ℕ → F) :
    baileyBaseChangeB2Alpha a q α 0 = α 0 := by simp [baileyBaseChangeB2Alpha_def, div_self ha1]

/-- Transformed $\beta$-sequence for the $B_2$ base change $(a, q) \mapsto (a^2, q^2)$. -/
def baileyBaseChangeB2Beta (a q : F) (β : ℕ → F) (n : ℕ) : F :=
  (qPochhammer (-a) q (2 * n))⁻¹ *
    ∑ j ∈ Finset.range (n + 1),
      a ^ j * q ^ (j ^ 2 - j) * β j / qPochhammer (q ^ 2) (q ^ 2) (n - j)

/-- Defining formula for `QCalculus.baileyBaseChangeB2Beta`. -/
theorem baileyBaseChangeB2Beta_def (a q : F) (β : ℕ → F) (n : ℕ) :
    baileyBaseChangeB2Beta a q β n =
      (qPochhammer (-a) q (2 * n))⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          a ^ j * q ^ (j ^ 2 - j) * β j / qPochhammer (q ^ 2) (q ^ 2) (n - j) := rfl

@[simp, grind =] theorem baileyBaseChangeB2Beta_zero (a q : F) (β : ℕ → F) :
    baileyBaseChangeB2Beta a q β 0 = β 0 := by simp [baileyBaseChangeB2Beta_def]

/-- Pointwise $B_2$ base-change identity at a fixed index `n : ℕ`. -/
theorem IsBaileyPair.baseChangeB2_apply {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (n : ℕ) (ha1 : 1 + a ≠ 0)
    (hq : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0)
    (ha : qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) ≠ 0) :
    baileyBaseChangeB2Beta a q β n =
      ∑ r ∈ Finset.range (n + 1), baileyBaseChangeB2Alpha a q α r /
        (qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) * qPochhammer (q ^ 2) (q ^ 2) (n - r)) := by
  rw [baileyBaseChangeB2Beta_def, h.sum_weighted_eq n (fun j ↦ a ^ j * q ^ (j ^ 2 - j))
    (fun j ↦ qPochhammer (q ^ 2) (q ^ 2) (n - j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hq_nr := qPochhammer_ne_zero_of_le (Nat.sub_le n r) hq
  have ha_nr : qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) ≠ 0 :=
    qPochhammer_ne_zero_of_le (by omega) ha
  have hsplit := baseChange_split_denom (a := a) (q := q) hrn
  have hA_nr := right_ne_zero_of_mul (hsplit ▸ ha_nr)
  have hna2n : qPochhammer (-a) q (2 * n) ≠ 0 := by
    cases n with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, qPochhammer_succ', sub_neg_eq_add]
      exact mul_ne_zero ha1 (qPochhammer_ne_zero_of_le (by omega)
        (right_ne_zero_of_mul (qPochhammer_sq_mul_sq a q (2 * (k + 1)) ▸ ha)))
  have hadd_neg : qPochhammer (-a) q (2 * n) =
      qPochhammer (-a) q (2 * r) * qPochhammer (-(a * q ^ (2 * r))) q (2 * (n - r)) := by
    rw [show -(a * q ^ (2 * r)) = -a * q ^ (2 * r) by ring,
      ← qPochhammer_add, show 2 * r + 2 * (n - r) = 2 * n by omega]
  have hrel : (1 + a) * qPochhammer (-a * q) q (2 * r) =
      qPochhammer (-a) q (2 * r) * (1 + a * q ^ (2 * r)) := by
    have hL : qPochhammer (-a) q (2 * r + 1) = (1 + a) * qPochhammer (-a * q) q (2 * r) := by
      rw [qPochhammer_succ']; ring
    have hR : qPochhammer (-a) q (2 * r + 1) =
        qPochhammer (-a) q (2 * r) * (1 + a * q ^ (2 * r)) := by rw [qPochhammer_succ]; ring
    rw [← hL, hR]
  have hinner :
      (∑ k ∈ Finset.range (n - r + 1), a ^ (r + k) * q ^ ((r + k) ^ 2 - (r + k)) /
        (qPochhammer (q ^ 2) (q ^ 2) (n - (r + k)) * qPochhammer (a * q) q (2 * r + k) *
          qPochhammer q q k)) =
      (a ^ r * q ^ (r ^ 2 - r) / qPochhammer (a * q) q (2 * r)) *
        b2Sum (a * q ^ (2 * r)) q (n - r) := by
    rw [b2Sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.sub_sub, qPochhammer_add (a * q) q (2 * r) k,
      show a * q * q ^ (2 * r) = a * q ^ (2 * r) * q by ring, pow_shift_sq_sub]; ring
  rw [hinner, b2Sum, sum_baileyBaseChangeB2_kernel (a * q ^ (2 * r)) q (n - r) hq_nr hA_nr,
    baileyBaseChangeB2Alpha_def, hsplit, hadd_neg]
  set P1 := qPochhammer (a * q) q (2 * r); set P2 := qPochhammer (-a * q) q (2 * r)
  set P3 := qPochhammer (-a) q (2 * r)
  set P4 := qPochhammer (-(a * q ^ (2 * r))) q (2 * (n - r))
  set P5 := qPochhammer ((a * q ^ (2 * r)) ^ 2 * q ^ 2) (q ^ 2) (n - r)
  field_simp [ha1, left_ne_zero_of_mul (left_ne_zero_of_mul (hsplit ▸ ha_nr)),
    left_ne_zero_of_mul (hadd_neg ▸ hna2n),
    right_ne_zero_of_mul (left_ne_zero_of_mul (hsplit ▸ ha_nr)),
    right_ne_zero_of_mul (hadd_neg ▸ hna2n), hA_nr, hq_nr]
  linear_combination a ^ r * q ^ (r ^ 2 - r) * α r * hrel

/-- Base-change transformation $B_2$ from $(a, q)$ to $(a^2, q^2)$ over any field `F`. -/
theorem IsBaileyPair.baseChangeB2 {a q : F} {α β : ℕ → F}
    (h : IsBaileyPair a q α β) (ha1 : 1 + a ≠ 0)
    (hq : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0)
    (ha : ∀ m : ℕ, qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) m ≠ 0) :
    IsBaileyPair (a ^ 2) (q ^ 2)
      (baileyBaseChangeB2Alpha a q α) (baileyBaseChangeB2Beta a q β) :=
  fun n ↦ h.baseChangeB2_apply n ha1 (hq n) (ha (2 * n))

end WeakBaileyAndBaseChange

/-! ### Non-vacuity and active-hypothesis witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `QCalculus.IsBaileyPair` over any field `F`. -/
theorem exists_isBaileyPair_and_not {F : Type*} [Field F] (a q : F) :
    (∃ α β : ℕ → F, IsBaileyPair a q α β) ∧ (∃ α β : ℕ → F, ¬ IsBaileyPair a q α β) :=
  ⟨⟨unitBaileyAlpha, unitBaileyBeta a q, isBaileyPair_unit a q⟩,
    ⟨0, fun _ ↦ 1, not_isBaileyPair_zero_const_one a q⟩⟩

/-- Non-vacuity and non-tautology witness for `QCalculus.IsMultiBaileyPair` over any field `F`
and multiplicity `l : ℕ`. -/
theorem exists_isMultiBaileyPair_and_not {F : Type*} [Field F] {l : ℕ} (a : Fin l → F) (q : F) :
    (∃ α β : (Fin l → ℕ) → F, IsMultiBaileyPair a q α β) ∧
      (∃ α β : (Fin l → ℕ) → F, ¬ IsMultiBaileyPair a q α β) :=
  ⟨⟨unitMultiBaileyAlpha, unitMultiBaileyBeta a q, isMultiBaileyPair_unit a q⟩,
    ⟨0, fun _ ↦ 1, not_isMultiBaileyPair_zero_const_one a q⟩⟩

/-- Active-hypothesis witness on `ℚ` at `(a, q) = (1 / 2, 1 / 2)` demonstrating that the unit
Bailey pair simultaneously feeds `weakBaileyStep`, `baseChangeB1`, `baseChangeB2`, and $2$-fold
doubling with all nonvanishing hypotheses satisfied. -/
theorem isBaileyPair_rat_chain_witness :
    IsBaileyPair (1 / 2 : ℚ) (1 / 2)
        (weakBaileyStepAlpha (1 / 2) (1 / 2) unitBaileyAlpha)
        (weakBaileyStepBeta (1 / 2) (1 / 2) (unitBaileyBeta (1 / 2) (1 / 2))) ∧
      IsBaileyPair ((1 / 2 : ℚ) ^ 2) ((1 / 2 : ℚ) ^ 2)
        (baileyBaseChangeB1Alpha (1 / 2) (1 / 2) unitBaileyAlpha)
        (baileyBaseChangeB1Beta (1 / 2) (1 / 2) (unitBaileyBeta (1 / 2) (1 / 2))) ∧
      IsBaileyPair ((1 / 2 : ℚ) ^ 2) ((1 / 2 : ℚ) ^ 2)
        (baileyBaseChangeB2Alpha (1 / 2) (1 / 2) unitBaileyAlpha)
        (baileyBaseChangeB2Beta (1 / 2) (1 / 2) (unitBaileyBeta (1 / 2) (1 / 2))) ∧
      IsMultiBaileyPair (doubledParam (fun _ : Fin 2 ↦ (1 / 2 : ℚ))) (1 / 2)
        (doubledBaileyAlpha (fun _ : Fin 2 ↦ (1 / 2 : ℚ)) (1 / 2) unitMultiBaileyAlpha)
        (doubledBaileyBeta (fun _ : Fin 2 ↦ (1 / 2 : ℚ)) (1 / 2)
          (unitMultiBaileyBeta (fun _ : Fin 2 ↦ (1 / 2 : ℚ)) (1 / 2))) := by
  have hpos : ∀ {c d : ℚ}, c < 1 → 0 ≤ d → d ≤ 1 → ∀ m : ℕ, qPochhammer c d m ≠ 0 :=
    fun hc hd0 hd1 m ↦ (TauCeti.qPochhammer_pos hc hd0 hd1 m).ne'
  have hq := hpos (c := (1 / 2 : ℚ)) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have ha := hpos (c := (1 / 2 : ℚ) * (1 / 2)) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hq2 := hpos (c := (1 / 2 : ℚ) ^ 2) (d := (1 / 2 : ℚ) ^ 2)
    (by norm_num) (by norm_num) (by norm_num)
  have ha2 := hpos (c := (1 / 2 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2) (d := (1 / 2 : ℚ) ^ 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(isBaileyPair_unit (1 / 2 : ℚ) (1 / 2)).weakBaileyStep hq ha,
    (isBaileyPair_unit (1 / 2 : ℚ) (1 / 2)).baseChangeB1 hq2 ha2,
    (isBaileyPair_unit (1 / 2 : ℚ) (1 / 2)).baseChangeB2 (by norm_num) hq2 ha2,
    (isMultiBaileyPair_unit (fun _ : Fin 2 ↦ (1 / 2 : ℚ)) (1 / 2)).doubled hq (fun _ m ↦ ha m)⟩

end Witnesses

end QCalculus
