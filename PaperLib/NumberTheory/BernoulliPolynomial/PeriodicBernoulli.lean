module

public import Mathlib.NumberTheory.ZetaValues

import TauCeti.NumberTheory.ZetaValues

/-!
# Periodic Bernoulli Functions and Multivariable Todd Denominators

This module develops midpoint-regularized periodic Bernoulli functions $\widetilde{B}_k(t)$ on
$\mathbb{Q}$ and $\mathbb{R}$ (built on `Polynomial.bernoulli`, `bernoulliFun`, and
`TauCeti.bernoulliFun_ratCast`), Raabe's multiplication theorem across rational and real
arguments, subinterval representations of reflected periodic Bernoulli kernels, and universal
multivariable Todd denominators $d_{N, n} \in \mathbb{N}$ clearing the denominators of all
weight-$N$ rational Todd coefficients in $n$ variables.

## Main declarations

- `Int.fract_neg_eq_ite`: piecewise reflection formula for `Int.fract (-t)` over a linearly
  ordered floor ring.
- `Rat.periodicBernoulli`, `Real.periodicBernoulli`, `Real.periodicBernoulli_ratCast`:
  midpoint-regularized periodic Bernoulli functions on $\mathbb{Q}$ and $\mathbb{R}$ and their
  compatibility under $\mathbb{Q} \hookrightarrow \mathbb{R}$.
- `Polynomial.bernoulli_eval_raabe`, `Rat.periodicBernoulli_raabe`,
  `Real.periodicBernoulli_raabe`: Raabe's multiplication theorem for Bernoulli polynomial
  evaluations and periodic Bernoulli functions on $\mathbb{Q}$ and $\mathbb{R}$.
- `Real.periodicBernoulli_neg_mul_eq_of_mem_Ioo_nat`: subinterval representation of
  $\widetilde{B}_p(-n x)$ on $(j/n, (j + 1)/n)$.
- `Bernoulli.multiIndexFactorial`, `Bernoulli.multiIndexBernoulli`,
  `Bernoulli.multiIndexToddCoeff`, `Bernoulli.multiIndexToddCoeff_eq_zero_of_odd`,
  `Bernoulli.multiIndexToddDenom`: multi-index factorials, Bernoulli products, multivariable
  rational Todd coefficients (with odd vanishing), and universal weight-$N$ Todd denominators
  $d_{N, n}$.

## References

* Yuan He, *Reciprocity formulas for certain generalized Hardy-Berndt sums*, arXiv:2401.00774
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- Piecewise reflection formula for the fractional part of $-t$ in a linearly ordered floor ring
with order-compatible addition: $\{-t\}$ equals $0$ when $\{t\} = 0$, and $1 - \{t\}$ otherwise. -/
theorem Int.fract_neg_eq_ite {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [FloorRing R] (t : R) :
    Int.fract (-t) = if Int.fract t = 0 then 0 else 1 - Int.fract t := by
  split_ifs with h
  · exact Int.fract_neg_eq_zero.mpr h
  · exact Int.fract_neg h

section PrivateFractAndResidueHelpers

private lemma periodicBernoulliGen_neg {R S : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] [Ring S] [Algebra ℚ S] (B : ℕ → R → S)
    (hB0 : ∀ k, B k 0 = algebraMap ℚ S (bernoulli k))
    (hB_sub : ∀ k x, B k (1 - x) = (-1) ^ k * B k x) (k : ℕ) (t : R) :
    (if Int.fract (-t) = 0 ∧ k = 1 then (0 : S) else B k (Int.fract (-t))) =
      (-1) ^ k * (if Int.fract t = 0 ∧ k = 1 then 0 else B k (Int.fract t)) := by
  by_cases ht : Int.fract t = 0
  · have hnt : Int.fract (-t) = 0 := Int.fract_neg_eq_zero.mpr ht
    by_cases hk : k = 1
    · simp [ht, hnt, hk]
    · simp only [ht, hnt, hk, and_false, ↓reduceIte, hB0]
      rcases Nat.even_or_odd k with heven | hodd
      · rw [heven.neg_one_pow, one_mul]
      · have hgt : 1 < k := by rcases hodd with ⟨m, rfl⟩; omega
        simp [bernoulli_eq_zero_of_odd hodd hgt]
  · have hnt : Int.fract (-t) ≠ 0 := mt Int.fract_neg_eq_zero.mp ht
    simp only [ht, hnt, false_and, ↓reduceIte]; rw [Int.fract_neg ht, hB_sub]

private lemma sum_bij_emod_toNat {M : Type*} [AddCommMonoid M] (m : ℤ) {q : ℕ} (hq : 0 < q)
    (f : ℕ → M) :
    (∑ a ∈ Finset.range q, f ((m + (a : ℤ)) % (q : ℤ)).toNat) = ∑ b ∈ Finset.range q, f b := by
  have hqZ : (0 : ℤ) < (q : ℤ) := mod_cast hq
  refine Finset.sum_bij (fun a _ ↦ ((m + (a : ℤ)) % (q : ℤ)).toNat) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _; rw [Finset.mem_range]
    have hlt := Int.emod_lt_of_pos (m + a) hqZ
    have hnn := Int.emod_nonneg (m + a) hqZ.ne'; omega
  · intro a₁ ha₁ a₂ ha₂ hEq; rw [Finset.mem_range] at ha₁ ha₂
    have hEqZ := congrArg (Nat.cast : ℕ → ℤ) hEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (m + a₁) hqZ.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg (m + a₂) hqZ.ne')] at hEqZ
    have hcongr := Int.ModEq.add_left_cancel' m hEqZ
    have hmod1 : (a₁ : ℤ) % (q : ℤ) = a₁ := Int.emod_eq_of_lt (by omega) (mod_cast ha₁)
    have hmod2 : (a₂ : ℤ) % (q : ℤ) = a₂ := Int.emod_eq_of_lt (by omega) (mod_cast ha₂)
    exact mod_cast (by simpa [Int.ModEq, hmod1, hmod2] using hcongr : (a₁ : ℤ) = (a₂ : ℤ))
  · intro b hb; rw [Finset.mem_range] at hb
    let a := (((b : ℤ) - m) % (q : ℤ)).toNat
    have hlt := Int.emod_lt_of_pos ((b : ℤ) - m) hqZ
    have hnn := Int.emod_nonneg ((b : ℤ) - m) hqZ.ne'
    refine ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
    have haZ : (a : ℤ) = ((b : ℤ) - m) % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hmod : (m + (a : ℤ)) % (q : ℤ) = b := by
      rw [haZ, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt (by omega) (mod_cast hb)]
    rw [hmod, Int.toNat_natCast]

private lemma sum_range_periodic_div {R M : Type*} [Field R] [LinearOrder R] [FloorRing R]
    [IsStrictOrderedRing R] [AddCommMonoid M] {q : ℕ} (hq : 0 < q) (f : R → M)
    (hf : ∀ (x : R) (z : ℤ), f (x + (z : R)) = f x) (t : R) :
    (∑ a ∈ Finset.range q, f (t + (a : R) / (q : R))) =
      ∑ b ∈ Finset.range q, f (Int.fract ((q : R) * t) / (q : R) + (b : R) / (q : R)) := by
  have hq0 : (q : R) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqZ : (0 : ℤ) < (q : ℤ) := mod_cast hq
  let m : ℤ := ⌊(q : R) * t⌋
  let r : R := Int.fract ((q : R) * t)
  have hqt : (q : R) * t = (m : R) + r := (Int.floor_add_fract ((q : R) * t)).symm
  have hterm : ∀ a ∈ Finset.range q, f (t + (a : R) / (q : R)) =
        f (r / (q : R) + (((m + (a : ℤ)) % (q : ℤ)).toNat : R) / (q : R)) := by
    intro a _
    let d : ℤ := (m + (a : ℤ)) / (q : ℤ)
    let u : ℕ := ((m + (a : ℤ)) % (q : ℤ)).toNat
    have hu : (u : ℤ) = (m + (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
    have hdivR : (m : R) + (a : R) = (q : R) * (d : R) + (u : R) :=
      mod_cast (hu ▸ (Int.mul_ediv_add_emod (m + a) q).symm)
    have hshift : t + (a : R) / (q : R) = (r / (q : R) + (u : R) / (q : R)) + (d : R) := by
      have ht : t = ((m : R) + r) / (q : R) := by rw [← hqt, mul_div_cancel_left₀ _ hq0]
      rw [ht]; field_simp [hq0]; linear_combination hdivR
    rw [hshift, hf]
  rw [Finset.sum_congr rfl hterm]
  exact sum_bij_emod_toNat m hq (fun b ↦ f (r / (q : R) + (b : R) / (q : R)))

private lemma fract_div_add_div_eq_self_and_ne_zero {R : Type*} [Field R] [LinearOrder R]
    [FloorRing R] [IsStrictOrderedRing R] {r : R} (hr_pos : 0 < r) (hr1 : r < 1) {b q : ℕ}
    (hb : b < q) :
    Int.fract (r / (q : R) + (b : R) / (q : R)) = r / (q : R) + (b : R) / (q : R) ∧
      Int.fract (r / (q : R) + (b : R) / (q : R)) ≠ 0 := by
  have hqR : (0 : R) < (q : R) := mod_cast Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have hpos : 0 < r / (q : R) + (b : R) / (q : R) :=
    add_pos_of_pos_of_nonneg (div_pos hr_pos hqR) (by positivity)
  have hlt1 : r / (q : R) + (b : R) / (q : R) < 1 := by
    have hle : (b : R) + 1 ≤ (q : R) := mod_cast hb
    calc r / (q : R) + (b : R) / (q : R) = (r + (b : R)) / (q : R) := by ring
      _ < (q : R) / (q : R) := div_lt_div_of_pos_right (by linarith) hqR
      _ = 1 := div_self hqR.ne'
  have hfr : Int.fract (r / (q : R) + (b : R) / (q : R)) = r / (q : R) + (b : R) / (q : R) :=
    Int.fract_eq_iff.mpr ⟨le_of_lt hpos, hlt1, ⟨0, by simp⟩⟩
  exact ⟨hfr, hfr.symm ▸ hpos.ne'⟩

private lemma periodicBernoulliGen_raabe {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    [IsStrictOrderedRing R] (B : R → R) {k q : ℕ} (hq : 0 < q)
    (h0 : ∑ a ∈ Finset.range q,
        (if Int.fract ((a : R) / q) = 0 ∧ k = 1 then (0 : R) else B (Int.fract ((a : R) / q))) =
      (q : R) ^ (1 - (k : ℤ)) * (if Int.fract (0 : R) = 0 ∧ k = 1 then 0 else B (Int.fract 0)))
    (hB : ∀ x : R, ∑ a ∈ Finset.range q, B (x + (a : R) / q) =
      (q : R) ^ (1 - (k : ℤ)) * B ((q : R) * x))
    (t : R) :
    ∑ a ∈ Finset.range q,
        (if Int.fract (t + (a : R) / q) = 0 ∧ k = 1 then (0 : R)
          else B (Int.fract (t + (a : R) / q))) =
      (q : R) ^ (1 - (k : ℤ)) *
        (if Int.fract ((q : R) * t) = 0 ∧ k = 1 then 0 else B (Int.fract ((q : R) * t))) := by
  have hq0 : (q : R) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [sum_range_periodic_div hq
    (fun x ↦ if Int.fract x = 0 ∧ k = 1 then (0 : R) else B (Int.fract x))
    (fun x z ↦ by simp) t]
  set r : R := Int.fract ((q : R) * t)
  by_cases hr_zero : r = 0
  · simp only [hr_zero, zero_div, zero_add, h0, Int.fract_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hr_zero)
    have hfr_each : ∀ b ∈ Finset.range q,
        (if Int.fract (r / (q : R) + (b : R) / q) = 0 ∧ k = 1 then (0 : R)
          else B (Int.fract (r / (q : R) + (b : R) / q))) =
          B (r / (q : R) + (b : R) / q) := fun b hb ↦ by
      obtain ⟨hfr, hne⟩ := fract_div_add_div_eq_self_and_ne_zero hr_pos (Int.fract_lt_one _)
        (Finset.mem_range.mp hb)
      simp only [hne, false_and, ↓reduceIte]; rw [hfr]
    rw [Finset.sum_congr rfl hfr_each, hB (r / (q : R)), mul_div_cancel₀ _ hq0]
    simp [hr_zero]

end PrivateFractAndResidueHelpers

namespace Polynomial

/-- Raabe's multiplication theorem for Bernoulli polynomial evaluations on $\mathbb{Q}$:
$\sum_{a=0}^{q-1} B_k(x + a/q) = q^{1 - k} B_k(q x)$ for $q \ge 1$. -/
theorem bernoulli_eval_raabe (k q : ℕ) (hq : 0 < q) (x : ℚ) :
    ∑ a ∈ Finset.range q, (Polynomial.bernoulli k).eval (x + (a : ℚ) / q) =
      (q : ℚ) ^ (1 - (k : ℤ)) * (Polynomial.bernoulli k).eval ((q : ℚ) * x) := by
  apply Rat.cast_injective (α := ℝ)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast,
    ← TauCeti.bernoulliFun_ratCast, Rat.cast_add, Rat.cast_div]
  rw [bernoulliFun_mul k hq.ne' (x : ℝ), zpow_sub₀ hq0, zpow_one, zpow_natCast]
  field_simp [hq0]

end Polynomial

namespace Rat

/-- The $k$-th midpoint-regularized periodic Bernoulli function $\widetilde{B}_k(t) \in \mathbb{Q}$
for $t \in \mathbb{Q}$ (vanishing at $t \in \mathbb{Z}$ when $k = 1$). -/
noncomputable def periodicBernoulli (k : ℕ) (t : ℚ) : ℚ :=
  if Int.fract t = 0 ∧ k = 1 then 0 else (Polynomial.bernoulli k).eval (Int.fract t)

/-- Definitional unfolding of `Rat.periodicBernoulli`. -/
theorem periodicBernoulli_def (k : ℕ) (t : ℚ) :
    Rat.periodicBernoulli k t =
      if Int.fract t = 0 ∧ k = 1 then 0 else (Polynomial.bernoulli k).eval (Int.fract t) := rfl

/-- The zeroth periodic Bernoulli function $\widetilde{B}_0(t)$ is $1$ on $\mathbb{Q}$. -/
@[simp, grind =] theorem periodicBernoulli_zero (t : ℚ) : Rat.periodicBernoulli 0 t = 1 := by
  simp [Rat.periodicBernoulli]

/-- At $k = 1$, `Rat.periodicBernoulli` vanishes when $\langle t \rangle = 0$. -/
@[simp, grind =] theorem periodicBernoulli_one_of_fract_eq_zero {t : ℚ} (ht : Int.fract t = 0) :
    Rat.periodicBernoulli 1 t = 0 := by simp [Rat.periodicBernoulli, ht]

/-- Away from $k = 1$ with $\langle t \rangle = 0$, `Rat.periodicBernoulli` agrees with
`Polynomial.bernoulli` evaluated at `Int.fract t`. -/
theorem periodicBernoulli_eq_eval_fract {k : ℕ} {t : ℚ} (h : ¬ (Int.fract t = 0 ∧ k = 1)) :
    Rat.periodicBernoulli k t = (Polynomial.bernoulli k).eval (Int.fract t) := by
  simp [Rat.periodicBernoulli, h]

/-- When $t \in \mathbb{Q}$ has nonzero fractional part,
$\widetilde{B}_k(t) = B_k(\langle t \rangle)$. -/
theorem periodicBernoulli_of_fract_ne_zero (k : ℕ) {t : ℚ} (ht : Int.fract t ≠ 0) :
    Rat.periodicBernoulli k t = (Polynomial.bernoulli k).eval (Int.fract t) :=
  periodicBernoulli_eq_eval_fract fun h ↦ ht h.1

/-- Explicit formula for $\widetilde{B}_1(t)$ on $\mathbb{Q}$: $0$ if $\langle t \rangle = 0$ and
$\langle t \rangle - 1/2$ otherwise. -/
theorem periodicBernoulli_one (t : ℚ) :
    Rat.periodicBernoulli 1 t = if Int.fract t = 0 then 0 else Int.fract t - 1 / 2 := by
  simp [Rat.periodicBernoulli, Polynomial.bernoulli_one]

/-- Integer periodicity $\widetilde{B}_k(t + z) = \widetilde{B}_k(t)$ on $\mathbb{Q}$. -/
@[simp] theorem periodicBernoulli_add_intCast (k : ℕ) (t : ℚ) (z : ℤ) :
    Rat.periodicBernoulli k (t + (z : ℚ)) = Rat.periodicBernoulli k t := by
  simp [Rat.periodicBernoulli]

/-- Unit shift invariance $\widetilde{B}_k(t + 1) = \widetilde{B}_k(t)$ on $\mathbb{Q}$. -/
@[simp, grind =] theorem periodicBernoulli_add_one (k : ℕ) (t : ℚ) :
    Rat.periodicBernoulli k (t + 1) = Rat.periodicBernoulli k t := by
  simpa using periodicBernoulli_add_intCast k t 1

/-- The $k$-th periodic Bernoulli function $\widetilde{B}_k$ is $1$-periodic on $\mathbb{Q}$. -/
theorem periodic_periodicBernoulli (k : ℕ) : Function.Periodic (Rat.periodicBernoulli k) 1 :=
  periodicBernoulli_add_one k

/-- Evaluation of $\widetilde{B}_k(0)$ on $\mathbb{Q}$: $0$ for $k = 1$, and $B_k$ otherwise. -/
theorem periodicBernoulli_eval_zero (k : ℕ) :
    Rat.periodicBernoulli k 0 = if k = 1 then 0 else bernoulli k := by
  by_cases hk : k = 1 <;> simp [Rat.periodicBernoulli, hk]

/-- Vanishing of $\widetilde{B}_k(0)$ on $\mathbb{Q}$ for every odd $k \ge 1$. -/
theorem periodicBernoulli_zero_of_odd {k : ℕ} (hk : Odd k) :
    Rat.periodicBernoulli k 0 = 0 := by
  rw [periodicBernoulli_eval_zero]; split_ifs with h1
  · rfl
  · exact bernoulli_eq_zero_of_odd hk (by rcases hk with ⟨m, rfl⟩; omega)

/-- Parity reflection $\widetilde{B}_k(-t) = (-1)^k \widetilde{B}_k(t)$ on $\mathbb{Q}$. -/
theorem periodicBernoulli_neg (k : ℕ) (t : ℚ) :
    Rat.periodicBernoulli k (-t) = (-1) ^ k * Rat.periodicBernoulli k t :=
  periodicBernoulliGen_neg (fun n x ↦ (Polynomial.bernoulli n).eval x)
    (fun n ↦ by simp [Polynomial.bernoulli_eval_zero]) Polynomial.bernoulli_eval_one_sub k t

/-- Zero-shift Raabe multiplication formula for `Rat.periodicBernoulli`:
$\sum_{a=0}^{q-1} \widetilde{B}_k(a/q) = q^{1 - k} \widetilde{B}_k(0)$ for $q \ge 1$. -/
theorem periodicBernoulli_raabe_zero (k q : ℕ) (hq : 0 < q) :
    ∑ a ∈ Finset.range q, Rat.periodicBernoulli k ((a : ℚ) / q) =
      (q : ℚ) ^ (1 - (k : ℤ)) * Rat.periodicBernoulli k 0 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hfract : ∀ a ∈ Finset.range q, Int.fract ((a : ℚ) / q) = (a : ℚ) / q := fun a ha ↦ by
    rw [Finset.mem_range] at ha
    exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (mod_cast ha)⟩
  have hzero : ∀ a ∈ Finset.range q, Int.fract ((a : ℚ) / q) = 0 ↔ a = 0 := fun a ha ↦ by
    rw [hfract a ha, div_eq_zero_iff, or_iff_left hq0, Nat.cast_eq_zero]
  have hite : ∀ t : ℚ, Rat.periodicBernoulli k t = (Polynomial.bernoulli k).eval (Int.fract t) +
        (1 / 2 : ℚ) * (if k = 1 then 1 else 0) * (if Int.fract t = 0 then 1 else 0) := fun t ↦ by
    rw [periodicBernoulli_def]
    by_cases ht : Int.fract t = 0 <;> by_cases hk : k = 1 <;>
      simp [ht, hk, Polynomial.bernoulli_one]
  simp_rw [hite]; rw [Finset.sum_add_distrib]
  have hsum1 : ∑ a ∈ Finset.range q, (Polynomial.bernoulli k).eval (Int.fract ((a : ℚ) / q)) =
      (q : ℚ) ^ (1 - (k : ℤ)) * (Polynomial.bernoulli k).eval 0 := by
    have hcongr : ∑ a ∈ Finset.range q, (Polynomial.bernoulli k).eval (Int.fract ((a : ℚ) / q)) =
        ∑ a ∈ Finset.range q, (Polynomial.bernoulli k).eval (0 + (a : ℚ) / q) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hfract a ha, zero_add]
    rw [hcongr, Polynomial.bernoulli_eval_raabe k q hq 0, mul_zero]
  have hsum2 : ∑ a ∈ Finset.range q,
        (1 / 2 : ℚ) * (if k = 1 then 1 else 0) * (if Int.fract ((a : ℚ) / q) = 0 then 1 else 0) =
      (q : ℚ) ^ (1 - (k : ℤ)) *
        ((1 / 2 : ℚ) * (if k = 1 then 1 else 0) * (if Int.fract (0 : ℚ) = 0 then 1 else 0)) := by
    have hcongr : ∑ a ∈ Finset.range q, (1 / 2 : ℚ) * (if k = 1 then 1 else 0) *
            (if Int.fract ((a : ℚ) / q) = 0 then 1 else 0) =
        ∑ a ∈ Finset.range q, if a = 0 then (1 / 2 : ℚ) * (if k = 1 then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      by_cases ha0 : a = 0 <;> simp [ha0, mt (hzero a ha).mp]
    rw [hcongr, Finset.sum_ite_eq' (Finset.range q) 0]
    simp only [Finset.mem_range, hq, ↓reduceIte, Int.fract_zero, mul_one]
    by_cases hk : k = 1 <;> simp [hk]
  rw [hsum1, hsum2, Int.fract_zero, ← mul_add]

/-- Shifted Raabe multiplication formula for `Rat.periodicBernoulli`:
$\sum_{a=0}^{q-1} \widetilde{B}_k(t + a/q) = q^{1-k} \widetilde{B}_k(q t)$ for $q \ge 1$. -/
theorem periodicBernoulli_raabe (k q : ℕ) (hq : 0 < q) (t : ℚ) :
    ∑ a ∈ Finset.range q, Rat.periodicBernoulli k (t + (a : ℚ) / q) =
      (q : ℚ) ^ (1 - (k : ℤ)) * Rat.periodicBernoulli k ((q : ℚ) * t) :=
  periodicBernoulliGen_raabe (fun x ↦ (Polynomial.bernoulli k).eval x) hq
    (periodicBernoulli_raabe_zero k q hq) (Polynomial.bernoulli_eval_raabe k q hq) t

end Rat

namespace Real

/-- The $k$-th midpoint-regularized periodic Bernoulli function $\widetilde{B}_k(t) \in \mathbb{R}$
for $t \in \mathbb{R}$ (vanishing at $t \in \mathbb{Z}$ when $k = 1$, and coinciding with
`bernoulliFun` at `Int.fract t` otherwise). -/
noncomputable def periodicBernoulli (k : ℕ) (t : ℝ) : ℝ :=
  if Int.fract t = 0 ∧ k = 1 then 0 else bernoulliFun k (Int.fract t)

/-- Definitional unfolding of `Real.periodicBernoulli`. -/
theorem periodicBernoulli_def (k : ℕ) (t : ℝ) :
    Real.periodicBernoulli k t =
      if Int.fract t = 0 ∧ k = 1 then 0 else bernoulliFun k (Int.fract t) := rfl

/-- The zeroth periodic Bernoulli function $\widetilde{B}_0(t)$ is $1$ on $\mathbb{R}$. -/
@[simp, grind =] theorem periodicBernoulli_zero (t : ℝ) : Real.periodicBernoulli 0 t = 1 := by
  simp [Real.periodicBernoulli]

/-- At $k = 1$, `Real.periodicBernoulli` vanishes when $\langle t \rangle = 0$. -/
@[simp, grind =] theorem periodicBernoulli_one_of_fract_eq_zero {t : ℝ} (ht : Int.fract t = 0) :
    Real.periodicBernoulli 1 t = 0 := by simp [Real.periodicBernoulli, ht]

/-- Away from $k = 1$ with $\langle t \rangle = 0$, `Real.periodicBernoulli` agrees with
Mathlib's `bernoulliFun` at `Int.fract t`. -/
theorem periodicBernoulli_eq_bernoulliFun_fract {k : ℕ} {t : ℝ}
    (h : ¬ (Int.fract t = 0 ∧ k = 1)) :
    Real.periodicBernoulli k t = bernoulliFun k (Int.fract t) := by simp [Real.periodicBernoulli, h]

/-- When $t \in \mathbb{R}$ has nonzero fractional part,
$\widetilde{B}_k(t) = B_k(\langle t \rangle)$. -/
theorem periodicBernoulli_of_fract_ne_zero (k : ℕ) {t : ℝ} (ht : Int.fract t ≠ 0) :
    Real.periodicBernoulli k t = bernoulliFun k (Int.fract t) :=
  periodicBernoulli_eq_bernoulliFun_fract fun h ↦ ht h.1

/-- Explicit formula for $\widetilde{B}_1(t)$ on $\mathbb{R}$: $0$ if $\langle t \rangle = 0$ and
$\langle t \rangle - 1/2$ otherwise. -/
theorem periodicBernoulli_one (t : ℝ) :
    Real.periodicBernoulli 1 t = if Int.fract t = 0 then 0 else Int.fract t - 1 / 2 := by
  simp [Real.periodicBernoulli]

/-- Compatibility of `Rat.periodicBernoulli` and `Real.periodicBernoulli` under the canonical cast
$\mathbb{Q} \to \mathbb{R}$. -/
@[simp, norm_cast] theorem periodicBernoulli_ratCast (k : ℕ) (t : ℚ) :
    ((Rat.periodicBernoulli k t : ℚ) : ℝ) = Real.periodicBernoulli k (t : ℝ) := by
  rw [Rat.periodicBernoulli_def, Real.periodicBernoulli_def, ← Rat.cast_fract]
  by_cases ht : Int.fract t = 0 <;> by_cases hk : k = 1 <;>
    simp [ht, hk, bernoulliFun_eval_zero, TauCeti.bernoulliFun_ratCast, -Rat.cast_fract]

/-- Integer periodicity $\widetilde{B}_k(t + z) = \widetilde{B}_k(t)$ on $\mathbb{R}$. -/
@[simp] theorem periodicBernoulli_add_intCast (k : ℕ) (t : ℝ) (z : ℤ) :
    Real.periodicBernoulli k (t + (z : ℝ)) = Real.periodicBernoulli k t := by
  simp [Real.periodicBernoulli]

/-- Unit shift invariance $\widetilde{B}_k(t + 1) = \widetilde{B}_k(t)$ on $\mathbb{R}$. -/
@[simp, grind =] theorem periodicBernoulli_add_one (k : ℕ) (t : ℝ) :
    Real.periodicBernoulli k (t + 1) = Real.periodicBernoulli k t := by
  simpa using periodicBernoulli_add_intCast k t 1

/-- The $k$-th periodic Bernoulli function $\widetilde{B}_k$ is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_periodicBernoulli (k : ℕ) : Function.Periodic (Real.periodicBernoulli k) 1 :=
  periodicBernoulli_add_one k

/-- Evaluation of $\widetilde{B}_k(0)$ on $\mathbb{R}$: $0$ for $k = 1$, and $B_k$ otherwise. -/
theorem periodicBernoulli_eval_zero (k : ℕ) :
    Real.periodicBernoulli k 0 = if k = 1 then (0 : ℝ) else bernoulli k := by
  by_cases hk : k = 1 <;> simp [Real.periodicBernoulli, hk, bernoulliFun_eval_zero]

/-- Vanishing of $\widetilde{B}_k(0)$ on $\mathbb{R}$ for every odd $k \ge 1$. -/
theorem periodicBernoulli_zero_of_odd {k : ℕ} (hk : Odd k) :
    Real.periodicBernoulli k 0 = 0 := by
  rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) from Rat.cast_zero.symm, ← periodicBernoulli_ratCast,
    Rat.periodicBernoulli_zero_of_odd hk, Rat.cast_zero]

/-- Parity reflection $\widetilde{B}_k(-t) = (-1)^k \widetilde{B}_k(t)$ on $\mathbb{R}$. -/
theorem periodicBernoulli_neg (k : ℕ) (t : ℝ) :
    Real.periodicBernoulli k (-t) = (-1) ^ k * Real.periodicBernoulli k t :=
  periodicBernoulliGen_neg bernoulliFun (fun n ↦ by simp [bernoulliFun_eval_zero])
    (fun _ _ ↦ bernoulliFun_eval_one_sub) k t

/-- For $n \ge 1$ and $x \in (j/n, (j + 1)/n)$, the reflected periodic Bernoulli kernel satisfies
$\widetilde{B}_p(-n x) = B_p(1 + j - n x)$. -/
theorem periodicBernoulli_neg_mul_eq_of_mem_Ioo_nat {p n j : ℕ} {x : ℝ} (hn : 0 < n)
    (hx : x ∈ Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n)) :
    Real.periodicBernoulli p (-(n : ℝ) * x) = bernoulliFun p (1 + (j : ℝ) - (n : ℝ) * x) := by
  rcases hx with ⟨hx1, hx2⟩; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (j : ℝ) < (n : ℝ) * x := by rwa [div_lt_iff₀ hn', mul_comm] at hx1
  have h2 : (n : ℝ) * x < (j : ℝ) + 1 := by rwa [lt_div_iff₀ hn', mul_comm] at hx2
  have hfr : Int.fract (-(n : ℝ) * x) = 1 + (j : ℝ) - (n : ℝ) * x :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-(j : ℤ) - 1, by push_cast; ring⟩⟩
  have hne : Int.fract (-(n : ℝ) * x) ≠ 0 := by rw [hfr]; linarith
  rw [periodicBernoulli_of_fract_ne_zero p hne, hfr]

/-- Zero-shift Raabe multiplication formula for `Real.periodicBernoulli`:
$\sum_{a=0}^{q-1} \widetilde{B}_k(a/q) = q^{1 - k} \widetilde{B}_k(0)$ for $q \ge 1$. -/
theorem periodicBernoulli_raabe_zero (k q : ℕ) (hq : 0 < q) :
    ∑ a ∈ Finset.range q, Real.periodicBernoulli k ((a : ℝ) / q) =
      (q : ℝ) ^ (1 - (k : ℤ)) * Real.periodicBernoulli k 0 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.periodicBernoulli_raabe_zero k q hq)
  push_cast at h; exact h

/-- Shifted Raabe multiplication formula for `Real.periodicBernoulli`:
$\sum_{a=0}^{q-1} \widetilde{B}_k(t + a/q) = q^{1-k} \widetilde{B}_k(q t)$ for $q \ge 1$ and all
$t \in \mathbb{R}$. -/
theorem periodicBernoulli_raabe (k q : ℕ) (hq : 0 < q) (t : ℝ) :
    ∑ a ∈ Finset.range q, Real.periodicBernoulli k (t + (a : ℝ) / q) =
      (q : ℝ) ^ (1 - (k : ℤ)) * Real.periodicBernoulli k ((q : ℝ) * t) :=
  periodicBernoulliGen_raabe (bernoulliFun k) hq (periodicBernoulli_raabe_zero k q hq) (fun x ↦ by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [bernoulliFun_mul k hq.ne' x, zpow_sub₀ hq0, zpow_one, zpow_natCast]; field_simp [hq0]) t

end Real

namespace Bernoulli

section MultiIndex

variable {ι : Type*} [Fintype ι]

/-- Multi-index factorial $\mathbf{i}! = \prod_{k} (i_k)!$ for $i \colon \iota \to \mathbb{N}$. -/
def multiIndexFactorial (i : ι → ℕ) : ℕ := ∏ k, (i k).factorial

/-- Definitional unfolding of `Bernoulli.multiIndexFactorial`. -/
theorem multiIndexFactorial_def (i : ι → ℕ) : multiIndexFactorial i = ∏ k, (i k).factorial := rfl

/-- The zero multi-index has factorial $\mathbf{0}! = 1$. -/
@[simp, grind =] theorem multiIndexFactorial_zero : multiIndexFactorial (0 : ι → ℕ) = 1 := by
  simp [multiIndexFactorial]

/-- Every multi-index factorial $\mathbf{i}!$ is strictly positive. -/
theorem multiIndexFactorial_pos (i : ι → ℕ) : 0 < multiIndexFactorial i :=
  Finset.prod_pos fun k _ ↦ Nat.factorial_pos (i k)

/-- Multi-index Bernoulli number $B_{\mathbf{i}} = \prod_{k} B_{i_k} \in \mathbb{Q}$, using the
convention $B_1 = -1/2$. -/
def multiIndexBernoulli (i : ι → ℕ) : ℚ := ∏ k, bernoulli (i k)

/-- Definitional unfolding of `Bernoulli.multiIndexBernoulli`. -/
theorem multiIndexBernoulli_def (i : ι → ℕ) : multiIndexBernoulli i = ∏ k, bernoulli (i k) := rfl

/-- At the zero multi-index, the multi-index Bernoulli number is $B_{\mathbf{0}} = 1$. -/
@[simp, grind =] theorem multiIndexBernoulli_zero : multiIndexBernoulli (0 : ι → ℕ) = 1 := by
  simp [multiIndexBernoulli]

/-- If at least one coordinate $i_k$ is odd and $\ne 1$, then $B_{\mathbf{i}} = 0$. -/
theorem multiIndexBernoulli_eq_zero_of_odd {i : ι → ℕ} {k : ι} (hodd : Odd (i k)) (hne : i k ≠ 1) :
    multiIndexBernoulli i = 0 := by
  rw [multiIndexBernoulli_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (bernoulli_eq_zero_of_odd hodd (by rcases hodd with ⟨m, hm⟩; omega))

/-- The rational multivariable Todd coefficient
$\mathrm{td}(\mathbf{r}) = \prod_{i} \frac{B_{r_i}}{r_i!} \in \mathbb{Q}$ for a multi-index
$r \colon \iota \to \mathbb{N}$. -/
def multiIndexToddCoeff (r : ι → ℕ) : ℚ := ∏ i, bernoulli (r i) / ((r i).factorial : ℚ)

/-- Definitional unfolding of `Bernoulli.multiIndexToddCoeff`. -/
theorem multiIndexToddCoeff_def (r : ι → ℕ) :
    multiIndexToddCoeff r = ∏ i, bernoulli (r i) / ((r i).factorial : ℚ) := rfl

/-- At the zero multi-index, `Bernoulli.multiIndexToddCoeff` equals $1$. -/
@[simp, grind =] theorem multiIndexToddCoeff_zero : multiIndexToddCoeff (0 : ι → ℕ) = 1 := by
  simp [multiIndexToddCoeff]

/-- Quotient representation $\mathrm{td}(\mathbf{r}) = B_{\mathbf{r}} / \mathbf{r}!$ relating
`Bernoulli.multiIndexToddCoeff` to `Bernoulli.multiIndexBernoulli` and
`Bernoulli.multiIndexFactorial`. -/
theorem multiIndexToddCoeff_eq_div (r : ι → ℕ) :
    multiIndexToddCoeff r = multiIndexBernoulli r / (multiIndexFactorial r : ℚ) := by
  simp [multiIndexToddCoeff, multiIndexBernoulli, multiIndexFactorial, Finset.prod_div_distrib]

/-- If at least one coordinate $r_k$ is odd and $\ne 1$, then the multivariable Todd coefficient
$\mathrm{td}(\mathbf{r})$ vanishes. -/
theorem multiIndexToddCoeff_eq_zero_of_odd {r : ι → ℕ} {k : ι} (hodd : Odd (r k))
    (hne : r k ≠ 1) :
    multiIndexToddCoeff r = 0 := by
  rw [multiIndexToddCoeff_eq_div, multiIndexBernoulli_eq_zero_of_odd hodd hne, zero_div]

end MultiIndex

/-- The universal multivariable Todd denominator $d_{N, n} \in \mathbb{N}$, defined as the least
common multiple over `Finset.Nat.antidiagonalTuple n N` of the denominator of
`Bernoulli.multiIndexToddCoeff` at $r$. -/
def multiIndexToddDenom (N n : ℕ) : ℕ :=
  (Finset.Nat.antidiagonalTuple n N).lcm fun r ↦ (multiIndexToddCoeff r).den

/-- Definitional unfolding of `Bernoulli.multiIndexToddDenom`. -/
theorem multiIndexToddDenom_def (N n : ℕ) :
    multiIndexToddDenom N n =
      (Finset.Nat.antidiagonalTuple n N).lcm fun r ↦ (multiIndexToddCoeff r).den := rfl

/-- The universal multivariable Todd denominator $d_{N, n}$ is strictly positive for all
$N, n \in \mathbb{N}$. -/
theorem multiIndexToddDenom_pos (N n : ℕ) : 0 < multiIndexToddDenom N n := by
  rw [multiIndexToddDenom_def]; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨r, _, hden⟩
  exact (multiIndexToddCoeff r).den_nz hden

/-- For every multi-index $r \colon \mathrm{Fin}\,n \to \mathbb{N}$ of total weight
$\sum_i r_i = N$, the denominator of `Bernoulli.multiIndexToddCoeff r` divides
`Bernoulli.multiIndexToddDenom N n`. -/
theorem den_multiIndexToddCoeff_dvd_multiIndexToddDenom {N n : ℕ} {r : Fin n → ℕ}
    (hr : ∑ i, r i = N) :
    (multiIndexToddCoeff r).den ∣ multiIndexToddDenom N n :=
  Finset.dvd_lcm (Finset.Nat.mem_antidiagonalTuple.mpr hr)

/-- For every multi-index $r \colon \mathrm{Fin}\,n \to \mathbb{N}$ of total weight
$\sum_i r_i = N$, the product $d_{N, n} \cdot \mathrm{td}(r)$ is an integer. -/
theorem exists_intCast_eq_multiIndexToddDenom_mul_multiIndexToddCoeff {N n : ℕ} {r : Fin n → ℕ}
    (hr : ∑ i, r i = N) :
    ∃ z : ℤ, (z : ℚ) = (multiIndexToddDenom N n : ℚ) * multiIndexToddCoeff r := by
  rcases den_multiIndexToddCoeff_dvd_multiIndexToddDenom hr with ⟨k, hk⟩
  have hden0 : ((multiIndexToddCoeff r).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexToddCoeff r).den_nz
  refine ⟨(k : ℤ) * (multiIndexToddCoeff r).num, ?_⟩
  symm; conv_lhs => rw [← Rat.num_div_den (multiIndexToddCoeff r)]
  rw [hk]; push_cast; field_simp

/-- At weight $N = 0$, the universal multivariable Todd denominator $d_{0, n}$ is $1$ for every
$n \in \mathbb{N}$. -/
@[simp, grind =] theorem multiIndexToddDenom_zero_left (n : ℕ) : multiIndexToddDenom 0 n = 1 := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun r hr ↦ ?_) (one_dvd _)
  rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_eq_zero_iff] at hr
  have hr0 : r = 0 := funext fun i ↦ hr i (Finset.mem_univ i)
  subst hr0; simp

/-- Concrete evaluation $d_{1, 1} = 2$. -/
@[simp, grind =] theorem multiIndexToddDenom_one_one : multiIndexToddDenom 1 1 = 2 := by
  have hval : (multiIndexToddCoeff (fun _ : Fin 1 ↦ 1)).den = 2 := by
    simp only [multiIndexToddCoeff, Fin.prod_univ_one, bernoulli_one, Nat.factorial_one,
      Nat.cast_one, div_one]; norm_num
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun r hr ↦ ?_) ?_
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_one] at hr
    have hr1 : r = fun _ ↦ 1 := funext fun i ↦ by fin_cases i; exact hr
    rw [hr1, hval]
  · exact hval ▸ den_multiIndexToddCoeff_dvd_multiIndexToddDenom
      (N := 1) (n := 1) (r := fun _ ↦ 1) (by simp)

/-- Concrete evaluation $d_{2, 1} = 12$. -/
@[simp, grind =] theorem multiIndexToddDenom_two_one : multiIndexToddDenom 2 1 = 12 := by
  have hval : (multiIndexToddCoeff (fun _ : Fin 1 ↦ 2)).den = 12 := by
    simp only [multiIndexToddCoeff, Fin.prod_univ_one, bernoulli_two, Nat.factorial_two,
      Nat.cast_ofNat]; norm_num
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun r hr ↦ ?_) ?_
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_one] at hr
    have hr2 : r = fun _ ↦ 2 := funext fun i ↦ by fin_cases i; exact hr
    rw [hr2, hval]
  · exact hval ▸ den_multiIndexToddCoeff_dvd_multiIndexToddDenom
      (N := 2) (n := 1) (r := fun _ ↦ 2) (by simp)

end Bernoulli
