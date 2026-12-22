module

public import PaperLib.NumberTheory.LSeries.DirichletConvexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.LSeries.DirichletLargeValues
import PaperLib.NumberTheory.LSeries.FourthLargeValues
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.NatDivisors

/-!
# Log-Power Divisor-Tuple Bounds and Powers of Dyadic Dirichlet Polynomials

This module establishes elementary, $\varepsilon$-free logarithmic bounds for divisor-tuple
counting functions and applies them to high powers of dyadic Dirichlet polynomials twisted by
Dirichlet characters:

1. **Divisor-tuple counts** (`PaperLib.Nat.divTupleCount`): the number $\tau_r(m)$ of ordered
   $r$-tuples of positive integers multiplying to $m$, together with submultiplicativity
  (`PaperLib.Nat.divTupleCount_mul_le`), Dirichlet convolution (`PaperLib.Nat.divTupleCount_add`),
  the pointwise
  product bound $\tau_r(m)\tau_s(m) \le \tau_{rs}(m)$
  (`PaperLib.Nat.divTupleCount_mul_divTupleCount_le`),
   and the harmonic sum bound
   $\sum_{1 \le m \le N} \tau_r(m) / m \le (\log N + 1)^r$
   (`PaperLib.Nat.sum_Icc_divTupleCount_div_le`).
2. **Powers of dyadic Dirichlet polynomials** (`PaperLib.DirichletCharacter.dirichletPolyPowCoeff`):
   exact expansion of $(\sum_{M < n \le 2M} a(n)\chi(n)n^{-s})^k$ over $(M^k, (2M)^k]$
  (`PaperLib.DirichletCharacter.dyadic_dirichletPoly_pow_eq`), dyadic splitting into $k$
  sub-intervals
   (`PaperLib.DirichletCharacter.sum_Ioc_dyadic_split`), divisor-tuple coefficient bounds
  (`PaperLib.DirichletCharacter.norm_dirichletPolyPowCoeff_le`), and the $\varepsilon$-free
  mean-square
   coefficient estimate (`PaperLib.DirichletCharacter.sum_Ioc_norm_dirichletPolyPowCoeff_sq_le`).

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Finset PaperLib

section
open Nat

namespace PaperLib.Nat

/-! ### Section 1: Divisor-tuple counts and harmonic log-power bounds -/

/-- The `r`-fold divisor-tuple count `τ_r(m)`: the number of ordered `r`-tuples of positive
integers whose product equals `m`. -/
def divTupleCount : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | r + 1, m => ∑ d ∈ m.divisors, divTupleCount r d

/-- Base case `r = 0` of `PaperLib.Nat.divTupleCount`. -/
@[simp]
theorem divTupleCount_zero (m : ℕ) : divTupleCount 0 m = if m = 1 then 1 else 0 :=
  (rfl)

/-- Recursive step of `PaperLib.Nat.divTupleCount`. -/
theorem divTupleCount_succ (r m : ℕ) :
    divTupleCount (r + 1) m = ∑ d ∈ m.divisors, divTupleCount r d :=
  (rfl)

/-- `τ_r(0) = 0` for all `r : ℕ`. -/
@[simp]
theorem divTupleCount_zero_right (r : ℕ) : divTupleCount r 0 = 0 := by
  cases r with
  | zero => simp [divTupleCount_zero]
  | succ r => simp [divTupleCount_succ]

/-- `τ_r(1) = 1` for all `r : ℕ`. -/
@[simp]
theorem divTupleCount_one_right (r : ℕ) : divTupleCount r 1 = 1 := by
  induction r with
  | zero => simp [divTupleCount_zero]
  | succ r ih => simp [divTupleCount_succ, ih]

/-- For `r = 1`, `τ_1(m) = 1` if `1 ≤ m` and `0` otherwise. -/
theorem divTupleCount_one (m : ℕ) : divTupleCount 1 m = if 1 ≤ m then 1 else 0 := by
  rw [divTupleCount_succ]
  cases m with
  | zero => simp
  | succ n =>
    simp [divTupleCount_zero, Finset.sum_ite_eq', Nat.mem_divisors]

/-- For every `m : ℕ`, `τ_2(m)` equals the divisor count `m.divisors.card`. -/
theorem divTupleCount_two (m : ℕ) : divTupleCount 2 m = m.divisors.card := by
  rw [divTupleCount_succ]
  have h1 : ∑ d ∈ m.divisors, divTupleCount 1 d = ∑ _d ∈ m.divisors, 1 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    simp [divTupleCount_one, hd1]
  rw [h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Submultiplicativity of `PaperLib.Nat.divTupleCount`: `τ_r(a * b) ≤ τ_r(a) * τ_r(b)`. -/
theorem divTupleCount_mul_le (r a b : ℕ) :
    divTupleCount r (a * b) ≤ divTupleCount r a * divTupleCount r b := by
  classical
  induction r generalizing a b with
  | zero =>
    simp only [divTupleCount_zero]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
  | succ r ih =>
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases hb0 : b = 0
    · simp [hb0]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p ↦ p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd.1
      exact Finset.mem_image.mpr
        ⟨(d₁, d₂), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    calc divTupleCount (r + 1) (a * b)
        = ∑ d ∈ (a * b).divisors, divTupleCount r d := divTupleCount_succ r (a * b)
      _ ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p ↦ p.1 * p.2), divTupleCount r d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, divTupleCount r (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, divTupleCount r p.1 * divTupleCount r p.2 :=
          Finset.sum_le_sum fun p _ ↦ ih p.1 p.2
      _ = (∑ d₁ ∈ a.divisors, divTupleCount r d₁) * (∑ d₂ ∈ b.divisors, divTupleCount r d₂) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ = divTupleCount (r + 1) a * divTupleCount (r + 1) b := by
          rw [divTupleCount_succ, divTupleCount_succ]

/-- Dirichlet convolution identity for divisor-tuple counts:
`τ_{r + s}(m) = ∑_{d ∣ m} τ_r(d) * τ_s(m / d)`. -/
theorem divTupleCount_add (r s m : ℕ) :
    divTupleCount (r + s) m = ∑ d ∈ m.divisors, divTupleCount r d * divTupleCount s (m / d) := by
  induction s generalizing m with
  | zero =>
    rw [add_zero]
    by_cases hm0 : m = 0
    · simp [hm0]
    have hterm : ∀ d ∈ m.divisors,
        divTupleCount r d * divTupleCount 0 (m / d) = if d = m then divTupleCount r m else 0 := by
      intro d hd
      rw [divTupleCount_zero]
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hiff : m / d = 1 ↔ d = m := by
        constructor
        · intro h
          have := Nat.mul_div_cancel' hd_dvd
          rw [h, mul_one] at this
          exact this
        · rintro rfl
          exact Nat.div_self hd_pos
      by_cases hdm : d = m
      · subst hdm; simp [Nat.div_self hd_pos]
      · simp [hdm, mt hiff.mp hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.mem_divisors, hm0]
  | succ s ih =>
    by_cases hm0 : m = 0
    · simp [hm0]
    rw [← Nat.add_assoc, divTupleCount_succ]
    simp_rw [ih]
    have hbij :
        ∑ c ∈ m.divisors, ∑ d ∈ c.divisors, divTupleCount r d * divTupleCount s (c / d) =
          ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors, divTupleCount r d * divTupleCount s e := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 / x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma] at hx ⊢
        obtain ⟨hc_mem, hd_mem⟩ := hx
        have hc_dvd : x.1 ∣ m := (Nat.mem_divisors.mp hc_mem).1
        have hd_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hd_mem).1
        have hdm_dvd : x.2 ∣ m := hd_dvd.trans hc_dvd
        have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hd_mem
        refine ⟨Nat.mem_divisors.mpr ⟨hdm_dvd, hm0⟩,
          Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
        · obtain ⟨q, hq⟩ := hc_dvd
          refine ⟨q, ?_⟩
          have h1 : x.2 * (x.1 / x.2 * q) = x.2 * (m / x.2) := by
            calc x.2 * (x.1 / x.2 * q) = (x.2 * (x.1 / x.2)) * q := by ring
              _ = x.1 * q := by rw [Nat.mul_div_cancel' hd_dvd]
              _ = m := hq.symm
              _ = x.2 * (m / x.2) := (Nat.mul_div_cancel' hdm_dvd).symm
          exact (Nat.mul_left_cancel hd_pos h1).symm
        · intro hdiv0
          dsimp only at hdiv0
          have hle : x.2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm_dvd
          rcases Nat.div_eq_zero_iff.mp hdiv0 with h0 | hlt <;> omega
      · intro y hy
        rw [Finset.mem_sigma] at hy ⊢
        obtain ⟨hd_mem, he_mem⟩ := hy
        have hd_dvd : y.1 ∣ m := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 0 < y.1 := Nat.pos_of_mem_divisors hd_mem
        have he_dvd : y.2 ∣ m / y.1 := (Nat.mem_divisors.mp he_mem).1
        have he_pos : 0 < y.2 := Nat.pos_of_mem_divisors he_mem
        refine ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, mul_ne_zero hd_pos.ne' he_pos.ne'⟩⟩
        obtain ⟨q, hq⟩ := he_dvd
        refine ⟨q, ?_⟩
        calc m = y.1 * (m / y.1) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = y.1 * (y.2 * q) := by rw [hq]
          _ = (y.1 * y.2) * q := by ring
      · intro x hx
        rw [Finset.mem_sigma] at hx
        have hd_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hx.2).1
        exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
      · intro y hy
        rw [Finset.mem_sigma] at hy
        have hd_pos : 0 < y.1 := Nat.pos_of_mem_divisors hy.1
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 hd_pos))
      · intro _ _
        rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [divTupleCount_succ, Finset.mul_sum]

/-- Pointwise product bound for divisor-tuple counts:
`τ_r(m) * τ_s(m) ≤ τ_{r * s}(m)`. -/
theorem divTupleCount_mul_divTupleCount_le (r s m : ℕ) :
    divTupleCount r m * divTupleCount s m ≤ divTupleCount (r * s) m := by
  induction r generalizing m with
  | zero =>
    simp only [divTupleCount_zero, Nat.zero_mul]
    split_ifs with hm
    · subst hm; simp
    · simp
  | succ r ih =>
    by_cases hm0 : m = 0
    · simp [hm0]
    calc divTupleCount (r + 1) m * divTupleCount s m
        = ∑ d ∈ m.divisors, divTupleCount r d * divTupleCount s m := by
          rw [divTupleCount_succ, Finset.sum_mul]
      _ ≤ ∑ d ∈ m.divisors,
            divTupleCount r d * (divTupleCount s d * divTupleCount s (m / d)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
          refine Nat.mul_le_mul_left _ ?_
          simpa only [hdm] using divTupleCount_mul_le s d (m / d)
      _ = ∑ d ∈ m.divisors,
            (divTupleCount r d * divTupleCount s d) * divTupleCount s (m / d) := by
          refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ ∑ d ∈ m.divisors, divTupleCount (r * s) d * divTupleCount s (m / d) := by
          refine Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_right _ (ih d)
      _ = divTupleCount (r * s + s) m := (divTupleCount_add (r * s) s m).symm
      _ = divTupleCount ((r + 1) * s) m := by rw [Nat.succ_mul]

/-- Harmonic sum bound for divisor-tuple counts:
`∑_{1 ≤ m ≤ N} τ_r(m) / m ≤ (log N + 1)^r` for all `r : ℕ` and `1 ≤ N`. -/
theorem sum_Icc_divTupleCount_div_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (divTupleCount r m : ℝ) / (m : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ r := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  induction r with
  | zero =>
    have h1 : ∑ m ∈ Finset.Icc 1 N, (divTupleCount 0 m : ℝ) / (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, if m = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [divTupleCount_zero]
      split_ifs with hm
      · simp [hm]
      · simp
    rw [h1, Finset.sum_ite_eq']
    simp [Finset.mem_Icc, hN]
  | succ r ih =>
    have hrew : ∑ m ∈ Finset.Icc 1 N, (divTupleCount (r + 1) m : ℝ) / (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
          (divTupleCount r d : ℝ) / ((d : ℝ) * ((m / d : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [divTupleCount_succ, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hdm_r : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
      rw [← div_eq_mul_inv, hdm_r]
    rw [hrew]
    have hswap := Nat.sum_Icc_sum_divisors N
      (fun d q : ℕ ↦ (divTupleCount r d : ℝ) / ((d : ℝ) * (q : ℝ)))
    rw [hswap]
    have hinner : ∀ d ∈ Finset.Icc 1 N,
        ∑ q ∈ Finset.Icc 1 (N / d), (divTupleCount r d : ℝ) / ((d : ℝ) * (q : ℝ)) ≤
          ((divTupleCount r d : ℝ) / (d : ℝ)) * (Real.log (N : ℝ) + 1) := by
      intro d _
      have hfac : ∑ q ∈ Finset.Icc 1 (N / d), (divTupleCount r d : ℝ) / ((d : ℝ) * (q : ℝ)) =
          ((divTupleCount r d : ℝ) / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : Finset.Icc 1 (N / d) ⊆ Finset.Icc 1 N :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
      calc ∑ q ∈ Finset.Icc 1 (N / d), (q : ℝ)⁻¹
          ≤ ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ Real.log (N : ℝ) + 1 := Nat.sum_Icc_inv_le_log_add_one hN
    calc ∑ d ∈ Finset.Icc 1 N,
            ∑ q ∈ Finset.Icc 1 (N / d), (divTupleCount r d : ℝ) / ((d : ℝ) * (q : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 N,
            ((divTupleCount r d : ℝ) / (d : ℝ)) * (Real.log (N : ℝ) + 1) :=
          Finset.sum_le_sum hinner
      _ = (∑ d ∈ Finset.Icc 1 N, (divTupleCount r d : ℝ) / (d : ℝ)) *
            (Real.log (N : ℝ) + 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (Real.log (N : ℝ) + 1) ^ r * (Real.log (N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (Real.log (N : ℝ) + 1) ^ (r + 1) := by rw [pow_succ]

end PaperLib.Nat
end

section
open DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Section 2: Powers of dyadic Dirichlet polynomials and mean-square coefficient bounds -/

/-- The `k`-fold multiplicative Dirichlet convolution of `a` restricted to the dyadic interval
`(M, 2 * M]`. -/
def dirichletPolyPowCoeff (a : ℕ → ℂ) (M : ℕ) : ℕ → ℕ → ℂ
  | 0, m => if m = 1 then 1 else 0
  | k + 1, m =>
      ∑ d ∈ m.divisors,
        if d ∈ Finset.Ioc M (2 * M) then a d * dirichletPolyPowCoeff a M k (m / d) else 0

/-- Base case `k = 0` of `PaperLib.DirichletCharacter.dirichletPolyPowCoeff`. -/
@[simp]
theorem dirichletPolyPowCoeff_zero (a : ℕ → ℂ) (M m : ℕ) :
    dirichletPolyPowCoeff a M 0 m = if m = 1 then 1 else 0 :=
  (rfl)

/-- Recursive step of `PaperLib.DirichletCharacter.dirichletPolyPowCoeff`. -/
theorem dirichletPolyPowCoeff_succ (a : ℕ → ℂ) (M k m : ℕ) :
    dirichletPolyPowCoeff a M (k + 1) m =
      ∑ d ∈ m.divisors,
        if d ∈ Finset.Ioc M (2 * M) then a d * dirichletPolyPowCoeff a M k (m / d) else 0 :=
  (rfl)

/-- Support inclusion on `[M^k, (2*M)^k]` for all `k : ℕ`. -/
private lemma dirichletPolyPowCoeff_eq_zero_of_not_mem_Icc {a : ℕ → ℂ} {M k m : ℕ}
    (hm : m ∉ Finset.Icc (M ^ k) ((2 * M) ^ k)) :
    dirichletPolyPowCoeff a M k m = 0 := by
  induction k generalizing m with
  | zero =>
    rw [dirichletPolyPowCoeff_zero]
    simp only [pow_zero, Finset.mem_Icc] at hm
    have hne : m ≠ 1 := by omega
    simp [hne]
  | succ k ih =>
    rw [dirichletPolyPowCoeff_succ]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    split_ifs with hd_mem
    · have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [Finset.mem_Ioc] at hd_mem
      have hnot : m / d ∉ Finset.Icc (M ^ k) ((2 * M) ^ k) := by
        intro hmem
        rw [Finset.mem_Icc] at hmem
        apply hm
        rw [Finset.mem_Icc, ← hdm, pow_succ', pow_succ']
        exact ⟨Nat.mul_le_mul hd_mem.1.le hmem.1, Nat.mul_le_mul hd_mem.2 hmem.2⟩
      rw [ih hnot, mul_zero]
    · rfl

/-- For `1 ≤ M` and `1 ≤ k`, `dirichletPolyPowCoeff a M k` is supported strictly inside
`(M ^ k, (2 * M) ^ k]`. -/
theorem dirichletPolyPowCoeff_eq_zero_of_not_mem_Ioc {a : ℕ → ℂ} {M k m : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hm : m ∉ Finset.Ioc (M ^ k) ((2 * M) ^ k)) :
    dirichletPolyPowCoeff a M k m = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [dirichletPolyPowCoeff_succ]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  split_ifs with hd_mem
  · have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    rw [Finset.mem_Ioc] at hd_mem
    have hnot : m / d ∉ Finset.Icc (M ^ k') ((2 * M) ^ k') := by
      intro hmem
      rw [Finset.mem_Icc] at hmem
      apply hm
      rw [Finset.mem_Ioc, ← hdm, pow_succ', pow_succ']
      have hMk_pos : 0 < M ^ k' := pow_pos (by omega) k'
      have hlt : M * M ^ k' < d * (m / d) :=
        calc M * M ^ k' < d * M ^ k' := Nat.mul_lt_mul_of_pos_right hd_mem.1 hMk_pos
          _ ≤ d * (m / d) := Nat.mul_le_mul_left d hmem.1
      exact ⟨hlt, Nat.mul_le_mul hd_mem.2 hmem.2⟩
    rw [dirichletPolyPowCoeff_eq_zero_of_not_mem_Icc hnot, mul_zero]
  · rfl

private lemma dyadic_dirichletPoly_pow_eq_Icc {l : ℕ} (χ : DirichletCharacter ℂ l)
    (a : ℕ → ℂ) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-s)) ^ k =
      ∑ m ∈ Finset.Icc (M ^ k) ((2 * M) ^ k),
        dirichletPolyPowCoeff a M k m * χ m * (m : ℂ) ^ (-s) := by
  induction k with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hterm : ∀ p ∈ Finset.Ioc M (2 * M) ×ˢ Finset.Icc (M ^ k) ((2 * M) ^ k),
        a p.1 * χ p.1 * (p.1 : ℂ) ^ (-s) *
          (dirichletPolyPowCoeff a M k p.2 * χ p.2 * (p.2 : ℂ) ^ (-s)) =
        (a p.1 * dirichletPolyPowCoeff a M k p.2) *
          (χ (p.1 * p.2) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) := by
      intro p _
      have hcpow : ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) = (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) := by
        rw [Nat.cast_mul, Complex.natCast_mul_cpow]
      rw [hcpow, map_mul]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hmaps : ∀ p ∈ Finset.Ioc M (2 * M) ×ˢ Finset.Icc (M ^ k) ((2 * M) ^ k),
        p.1 * p.2 ∈ Finset.Icc (M ^ (k + 1)) ((2 * M) ^ (k + 1)) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc] at hp
      rw [Finset.mem_Icc, pow_succ', pow_succ']
      exact ⟨Nat.mul_le_mul hp.1.1.le hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [dirichletPolyPowCoeff_succ, Finset.sum_mul, Finset.sum_mul]
    have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by omega) (k + 1)) (Finset.mem_Icc.mp hm).1
    have hfiber :
        ∑ p ∈ (Finset.Ioc M (2 * M) ×ˢ Finset.Icc (M ^ k) ((2 * M) ^ k)).filter
            (fun p ↦ p.1 * p.2 = m),
          a p.1 * dirichletPolyPowCoeff a M k p.2 *
            (χ (p.1 * p.2) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) =
        ∑ d ∈ m.divisors.filter (fun d ↦ d ∈ Finset.Ioc M (2 * M) ∧
            m / d ∈ Finset.Icc (M ^ k) ((2 * M) ^ k)),
          a d * dirichletPolyPowCoeff a M k (m / d) * χ m * (m : ℂ) ^ (-s) := by
      refine Finset.sum_nbij' (fun p ↦ p.1) (fun d ↦ (d, m / d)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨hp1, hp2⟩, hmul⟩ := hp
        have hp1_pos : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le M) (Finset.mem_Ioc.mp hp1).1
        rw [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨p.2, hmul.symm⟩, hm_pos.ne'⟩, hp1, ?_⟩
        rw [← hmul, Nat.mul_div_cancel_left p.2 hp1_pos]
        exact hp2
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hd_dvd, _⟩, hd1, hd2⟩ := hd
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hd1, hd2⟩, Nat.mul_div_cancel' hd_dvd⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        have hp1_pos : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le M) (Finset.mem_Ioc.mp hp.1.1).1
        ext
        · rfl
        · rw [← hp.2, Nat.mul_div_cancel_left p.2 hp1_pos]
      · intro _ _
        rfl
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hp1_pos : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le M)
          (Finset.mem_Ioc.mp (Finset.mem_product.mp hp.1).1).1
        rw [← hp.2, Nat.mul_div_cancel_left p.2 hp1_pos]
        have hχmul : χ (↑p.1 * ↑p.2) = χ ↑(p.1 * p.2) := by rw [Nat.cast_mul]
        rw [hχmul]
        ring
    rw [hfiber]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd1 : d ∈ Finset.Ioc M (2 * M)
    · by_cases hd2 : m / d ∈ Finset.Icc (M ^ k) ((2 * M) ^ k)
      · simp [hd1, hd2]
      · simp [hd1, hd2, dirichletPolyPowCoeff_eq_zero_of_not_mem_Icc hd2]
    · simp [hd1]

/-- Exact expansion of the `k`-th power of a dyadic Dirichlet polynomial over `(M^k, (2*M)^k]`
for `1 ≤ M` and `1 ≤ k`. -/
theorem dyadic_dirichletPoly_pow_eq {l : ℕ} (χ : DirichletCharacter ℂ l) (a : ℕ → ℂ)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (s : ℂ) :
    (∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-s)) ^ k =
      ∑ m ∈ Finset.Ioc (M ^ k) ((2 * M) ^ k),
        dirichletPolyPowCoeff a M k m * χ m * (m : ℂ) ^ (-s) := by
  rw [dyadic_dirichletPoly_pow_eq_Icc χ a hM k s]
  refine (Finset.sum_subset (Finset.Ioc_subset_Icc_self) fun m _ hm ↦ ?_).symm
  rw [dirichletPolyPowCoeff_eq_zero_of_not_mem_Ioc hM hk hm, zero_mul, zero_mul]

/-- Divisor-tuple norm bound on the `k`-th power coefficients when `‖a n‖ ≤ C_a * τ(n)` on
`(M, 2 * M]`. -/
theorem norm_dirichletPolyPowCoeff_le {a : ℕ → ℂ} {M : ℕ} {C_a : ℝ} (hCa : 0 ≤ C_a)
    (ha : ∀ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ≤ C_a * (n.divisors.card : ℝ)) (k m : ℕ) :
    ‖dirichletPolyPowCoeff a M k m‖ ≤ C_a ^ k * (Nat.divTupleCount (2 * k) m : ℝ) := by
  induction k generalizing m with
  | zero =>
    rw [dirichletPolyPowCoeff_zero, pow_zero, one_mul, Nat.mul_zero, Nat.divTupleCount_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [dirichletPolyPowCoeff_succ]
    calc ‖∑ d ∈ m.divisors,
            if d ∈ Finset.Ioc M (2 * M) then a d * dirichletPolyPowCoeff a M k (m / d) else 0‖
        ≤ ∑ d ∈ m.divisors,
            ‖if d ∈ Finset.Ioc M (2 * M) then a d * dirichletPolyPowCoeff a M k (m / d) else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ m.divisors,
            (C_a * (d.divisors.card : ℝ)) *
              (C_a ^ k * (Nat.divTupleCount (2 * k) (m / d) : ℝ)) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          split_ifs with hd
          · rw [norm_mul]
            exact mul_le_mul (ha d hd) (ih (m / d)) (norm_nonneg _) (by positivity)
          · simp only [norm_zero]; positivity
      _ = C_a ^ (k + 1) * ∑ d ∈ m.divisors,
            (Nat.divTupleCount 2 d : ℝ) * (Nat.divTupleCount (2 * k) (m / d) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Nat.divTupleCount_two d, pow_succ']
          ring
      _ = C_a ^ (k + 1) * (Nat.divTupleCount (2 + 2 * k) m : ℝ) := by
          rw [Nat.divTupleCount_add, Nat.cast_sum]
          congr 1
          refine Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl
      _ = C_a ^ (k + 1) * (Nat.divTupleCount (2 * (k + 1)) m : ℝ) := by
          rw [show 2 + 2 * k = 2 * (k + 1) by omega]

/-- Splitting `(A, 2^k * A]` into `k` consecutive dyadic blocks `(2^j * A, 2 * (2^j * A)]`. -/
theorem sum_Ioc_dyadic_pow_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (A k : ℕ) :
    ∑ m ∈ Finset.Ioc A (2 ^ k * A), f m =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.Ioc (2 ^ j * A) (2 * (2 ^ j * A)), f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle1 : A ≤ 2 ^ k * A := Nat.le_mul_of_pos_left A (pow_pos (by norm_num) k)
    have hle2 : 2 ^ k * A ≤ 2 * (2 ^ k * A) := Nat.le_mul_of_pos_left _ (by norm_num)
    have hunion : Finset.Ioc A (2 ^ (k + 1) * A) =
        Finset.Ioc A (2 ^ k * A) ∪ Finset.Ioc (2 ^ k * A) (2 * (2 ^ k * A)) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_union]
      rw [pow_succ', mul_assoc]
      omega
    have hdisj : Disjoint (Finset.Ioc A (2 ^ k * A)) (Finset.Ioc (2 ^ k * A) (2 * (2 ^ k * A)))
      := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_Ioc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]

/-- Splitting `(M^k, (2*M)^k]` into `k` consecutive dyadic blocks
`(2^j * M^k, 2 * (2^j * M^k)]`. -/
theorem sum_Ioc_dyadic_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (M k : ℕ) :
    ∑ m ∈ Finset.Ioc (M ^ k) ((2 * M) ^ k), f m =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k)), f m := by
  rw [mul_pow, sum_Ioc_dyadic_pow_split]

/-- Mean-square coefficient bound for a dyadic block `(N, 2 * N]` of the `k`-th power of a
divisor-bounded dyadic Dirichlet polynomial:
`∑_{N < m ≤ 2N} ‖b m‖^2 * m^(-2σ) ≤ 2 * C_a^(2k) * N^(1 - 2σ) * (log(2N) + 1)^(4k^2)`. -/
theorem sum_Ioc_norm_dirichletPolyPowCoeff_sq_le {a : ℕ → ℂ} {M k N : ℕ} {C_a σ : ℝ}
    (hCa : 0 ≤ C_a)
    (ha : ∀ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ≤ C_a * (n.divisors.card : ℝ))
    (hN : 1 ≤ N) (hσ : 0 ≤ σ) :
    ∑ m ∈ Finset.Ioc N (2 * N), ‖dirichletPolyPowCoeff a M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
      2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) * (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2N : 1 ≤ 2 * N := by omega
  have hterm : ∀ m ∈ Finset.Ioc N (2 * N),
      ‖dirichletPolyPowCoeff a M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
        (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
          ((Nat.divTupleCount (4 * k ^ 2) m : ℝ) / (m : ℝ)) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le N) hm.1
    have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.le
    have hm2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm.2
    have hcoeff : ‖dirichletPolyPowCoeff a M k m‖ ^ 2 ≤
        C_a ^ (2 * k) * (Nat.divTupleCount (4 * k ^ 2) m : ℝ) := by
      have h1 := norm_dirichletPolyPowCoeff_le hCa ha k m
      have hsq : ‖dirichletPolyPowCoeff a M k m‖ ^ 2 ≤
          (C_a ^ k) ^ 2 * ((Nat.divTupleCount (2 * k) m : ℝ) *
            (Nat.divTupleCount (2 * k) m : ℝ)) := by
        calc ‖dirichletPolyPowCoeff a M k m‖ ^ 2
            ≤ (C_a ^ k * (Nat.divTupleCount (2 * k) m : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (C_a ^ k) ^ 2 * ((Nat.divTupleCount (2 * k) m : ℝ) *
                (Nat.divTupleCount (2 * k) m : ℝ)) := by ring
      have hmul_div :
          (Nat.divTupleCount (2 * k) m : ℝ) * (Nat.divTupleCount (2 * k) m : ℝ) ≤
            (Nat.divTupleCount (4 * k ^ 2) m : ℝ) := by
        have hnat : Nat.divTupleCount (2 * k) m * Nat.divTupleCount (2 * k) m ≤
            Nat.divTupleCount (2 * k * (2 * k)) m :=
          Nat.divTupleCount_mul_divTupleCount_le (2 * k) (2 * k) m
        rw [show 2 * k * (2 * k) = 4 * k ^ 2 by ring] at hnat
        exact_mod_cast hnat
      calc ‖dirichletPolyPowCoeff a M k m‖ ^ 2
          ≤ (C_a ^ k) ^ 2 * (Nat.divTupleCount (4 * k ^ 2) m : ℝ) :=
            hsq.trans (mul_le_mul_of_nonneg_left hmul_div (sq_nonneg _))
        _ = C_a ^ (2 * k) * (Nat.divTupleCount (4 * k ^ 2) m : ℝ) := by
            rw [← pow_mul, mul_comm k 2]
    have hmpow : (m : ℝ) ^ (-2 * σ) ≤ 2 * (N : ℝ) ^ (1 - 2 * σ) / (m : ℝ) := by
      have hdec : (m : ℝ) ^ (-2 * σ) ≤ (N : ℝ) ^ (-2 * σ) := by
        rw [show (-2 * σ : ℝ) = -(2 * σ) by ring, Real.rpow_neg hm_pos.le,
          Real.rpow_neg hN_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
          (Real.rpow_le_rpow hN_pos.le hNm (by linarith))
      have h1 : (1 : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm2N
      have hNpow : (N : ℝ) * (N : ℝ) ^ (-2 * σ) = (N : ℝ) ^ (1 - 2 * σ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-2 * σ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + (-2 * σ)) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (1 - 2 * σ) := by congr 1; ring
      calc (m : ℝ) ^ (-2 * σ)
          ≤ (N : ℝ) ^ (-2 * σ) * 1 := by linarith
        _ ≤ (N : ℝ) ^ (-2 * σ) * (2 * (N : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le _)
        _ = 2 * ((N : ℝ) * (N : ℝ) ^ (-2 * σ)) / (m : ℝ) := by ring
        _ = 2 * (N : ℝ) ^ (1 - 2 * σ) / (m : ℝ) := by rw [hNpow]
    calc ‖dirichletPolyPowCoeff a M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
        ≤ (C_a ^ (2 * k) * (Nat.divTupleCount (4 * k ^ 2) m : ℝ)) *
            (2 * (N : ℝ) ^ (1 - 2 * σ) / (m : ℝ)) :=
          mul_le_mul hcoeff hmpow (Real.rpow_nonneg hm_pos.le _) (by positivity)
      _ = (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
            ((Nat.divTupleCount (4 * k ^ 2) m : ℝ) / (m : ℝ)) := by ring
  have hsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    exact ⟨by omega, hm.2⟩
  calc ∑ m ∈ Finset.Ioc N (2 * N), ‖dirichletPolyPowCoeff a M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
      ≤ ∑ m ∈ Finset.Ioc N (2 * N),
          (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
            ((Nat.divTupleCount (4 * k ^ 2) m : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
          ∑ m ∈ Finset.Ioc N (2 * N), (Nat.divTupleCount (4 * k ^ 2) m : ℝ) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
          ∑ m ∈ Finset.Icc 1 (2 * N), (Nat.divTupleCount (4 * k ^ 2) m : ℝ) / (m : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ)) *
          (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k ^ 2) := by
        refine mul_le_mul_of_nonneg_left
          (Nat.sum_Icc_divTupleCount_div_le (4 * k ^ 2) h2N) (by positivity)
    _ = 2 * C_a ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2) := by
        push_cast; rfl

/-- Covering `(X, Y₁]` by `K = Nat.clog 2 (Y₁ / X + 1)` consecutive dyadic intervals
`(2^j * X, 2 * (2^j * X)]`, truncating terms above `Y₁`. -/
theorem sum_Ioc_dyadic_cover {β : Type*} [AddCommMonoid β] (f : ℕ → β) {X Y₁ : ℕ}
    (hX : 1 ≤ X) :
    let K : ℕ := Nat.clog 2 (Y₁ / X + 1)
    ∑ n ∈ Finset.Ioc X Y₁, f n =
      ∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)), if n ≤ Y₁ then f n else 0 := by
  intro K
  rw [← sum_Ioc_dyadic_pow_split (fun n ↦ if n ≤ Y₁ then f n else 0) X K]
  have hle : Y₁ ≤ 2 ^ K * X := by
    have h1 : Y₁ / X + 1 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    have h2 : Y₁ < X * (Y₁ / X + 1) := by
      have hdiv := Nat.div_add_mod Y₁ X
      have hmod := Nat.mod_lt Y₁ (by omega : 0 < X)
      nlinarith
    have h3 : X * (Y₁ / X + 1) ≤ 2 ^ K * X := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right X h1
    omega
  have hsub : Finset.Ioc X Y₁ ⊆ Finset.Ioc X (2 ^ K * X) := Finset.Ioc_subset_Ioc_right hle
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [(Finset.mem_Ioc.mp hn).2]
  · intro n hn hnot
    simp only [Finset.mem_Ioc] at hn hnot
    have hgt : ¬ n ≤ Y₁ := fun h ↦ hnot ⟨hn.1, h⟩
    simp [hgt]

/-- Choosing an exponent `k ∈ {1, ..., 14}` placing `M^k` in `[Q^(2/3), Q^(4/3)]` whenever
`Q^(1/20) ≤ M ≤ Q^(81/100)` and `1 ≤ Q`. -/
theorem exists_pow_in_two_thirds_four_thirds {Q : ℝ} {M : ℕ} (hQ : 1 ≤ Q)
    (hM_lo : Q ^ (1 / 20 : ℝ) ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ Q ^ (81 / 100 : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧
      Q ^ (2 / 3 : ℝ) ≤ ((M ^ k : ℕ) : ℝ) ∧ ((M ^ k : ℕ) : ℝ) ≤ Q ^ (4 / 3 : ℝ) := by
  classical
  have hQ_pos : 0 < Q := by linarith
  by_cases hge : Q ^ (2 / 3 : ℝ) ≤ (M : ℝ)
  · refine ⟨1, le_rfl, by omega, by simpa using hge, ?_⟩
    simpa only [pow_one] using hM_hi.trans
      (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num))
  · have hlt : (M : ℝ) < Q ^ (2 / 3 : ℝ) := lt_of_not_ge hge
    have hex : ∃ m : ℕ, 1 ≤ m ∧ Q ^ (2 / 3 : ℝ) ≤ ((M ^ m : ℕ) : ℝ) := by
      refine ⟨14, by omega, ?_⟩
      rw [Nat.cast_pow]
      calc Q ^ (2 / 3 : ℝ)
          ≤ Q ^ ((1 / 20 : ℝ) * (14 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
        _ = (Q ^ (1 / 20 : ℝ)) ^ (14 : ℕ) := by
            rw [Real.rpow_mul hQ_pos.le, Real.rpow_natCast]
        _ ≤ (M : ℝ) ^ (14 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg hQ_pos.le _) hM_lo 14
    set k : ℕ := Nat.find hex
    have hk_spec : 1 ≤ k ∧ Q ^ (2 / 3 : ℝ) ≤ ((M ^ k : ℕ) : ℝ) := Nat.find_spec hex
    have hk_le14 : k ≤ 14 := by
      refine Nat.find_min' hex ⟨by omega, ?_⟩
      rw [Nat.cast_pow]
      calc Q ^ (2 / 3 : ℝ)
          ≤ Q ^ ((1 / 20 : ℝ) * (14 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
        _ = (Q ^ (1 / 20 : ℝ)) ^ (14 : ℕ) := by
            rw [Real.rpow_mul hQ_pos.le, Real.rpow_natCast]
        _ ≤ (M : ℝ) ^ (14 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg hQ_pos.le _) hM_lo 14
    have hk_ge2 : 2 ≤ k := by
      by_contra h1
      have hk1 : k = 1 := by omega
      have := hk_spec.2
      rw [hk1, pow_one] at this
      linarith
    have hprev : ((M ^ (k - 1) : ℕ) : ℝ) < Q ^ (2 / 3 : ℝ) := by
      have hnot := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hnot
      exact hnot (by omega)
    have hhi : ((M ^ k : ℕ) : ℝ) ≤ Q ^ (4 / 3 : ℝ) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, pow_succ, Nat.cast_mul]
      calc ((M ^ (k - 1) : ℕ) : ℝ) * (M : ℝ)
          ≤ Q ^ (2 / 3 : ℝ) * Q ^ (2 / 3 : ℝ) :=
            mul_le_mul hprev.le hlt.le (Nat.cast_nonneg M) (Real.rpow_nonneg hQ_pos.le _)
        _ = Q ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hQ_pos]; norm_num
    exact ⟨k, hk_spec.1, hk_le14, hk_spec.2, hhi⟩

/-- Lower bound `1 ≤ Real.log (Q + 2)` for all `Q ≥ 1`. -/
theorem one_le_log_add_two {Q : ℝ} (hQ : 1 ≤ Q) : 1 ≤ Real.log (Q + 2) := by
  have he3 : Real.exp 1 ≤ Q + 2 := by linarith [Real.exp_one_lt_d9]
  have h := Real.log_le_log (Real.exp_pos 1) he3
  rwa [Real.log_exp] at h

/-- Logarithmic comparison `Real.log (2 * Q) ≤ 2 * Real.log (Q + 2)` for `Q ≥ 1`. -/
theorem log_two_mul_le_two_mul_log_add_two {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log (2 * Q) ≤ 2 * Real.log (Q + 2) := by
  have h2 : 2 * Q ≤ (Q + 2) ^ 2 := by nlinarith
  calc Real.log (2 * Q) ≤ Real.log ((Q + 2) ^ 2) := Real.log_le_log (by positivity) h2
    _ = 2 * Real.log (Q + 2) := by rw [Real.log_pow]; norm_num

/-- Logarithmic comparison `Real.log (l * (T + 4)) ≤ 2 * Real.log (l * T + 2)` for `l ≥ 1`,
`T ≥ 1`. -/
theorem log_mul_add_four_le_two_mul_log_add_two {l : ℕ} [NeZero l] {T : ℝ} (hT : 1 ≤ T) :
    Real.log ((l : ℝ) * (T + 4)) ≤ 2 * Real.log ((l : ℝ) * T + 2) := by
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  have h5Q : (l : ℝ) * (T + 4) ≤ 5 * ((l : ℝ) * T) := by nlinarith
  have h5 : (l : ℝ) * (T + 4) ≤ ((l : ℝ) * T + 2) ^ 2 := by
    nlinarith [sq_nonneg ((l : ℝ) * T - 1 / 2)]
  calc Real.log ((l : ℝ) * (T + 4))
      ≤ Real.log (((l : ℝ) * T + 2) ^ 2) := Real.log_le_log (by positivity) h5
    _ = 2 * Real.log ((l : ℝ) * T + 2) := by rw [Real.log_pow]; norm_num

/-- Absorption of `(Real.log (Q + 2)) ^ B` into `C * Q ^ δ` for any `B : ℕ` and `δ > 0`. -/
theorem exists_log_add_two_pow_le_rpow (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q → (Real.log (Q + 2)) ^ B ≤ C * Q ^ δ := by
  rcases eq_or_ne B 0 with rfl | hB0
  · refine ⟨1, zero_lt_one, fun Q hQ ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hQ hδ.le
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    set η : ℝ := δ / (B : ℝ)
    have hη_pos : 0 < η := div_pos hδ hBpos
    refine ⟨(η⁻¹ * (3 : ℝ) ^ η) ^ B, by positivity, fun Q hQ ↦ ?_⟩
    have hlog1 : Real.log (Q + 2) ≤ η⁻¹ * (Q + 2) ^ η := by
      simpa only [div_eq_inv_mul] using Real.log_le_rpow_div (by linarith : 0 ≤ Q + 2) hη_pos
    have hQ3 : (Q + 2) ^ η ≤ (3 : ℝ) ^ η * Q ^ η := by
      calc (Q + 2) ^ η ≤ (3 * Q) ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη_pos.le
        _ = (3 : ℝ) ^ η * Q ^ η := Real.mul_rpow (by norm_num) (by linarith)
    have h1 : Real.log (Q + 2) ≤ (η⁻¹ * (3 : ℝ) ^ η) * Q ^ η :=
      hlog1.trans (by nlinarith [inv_pos.mpr hη_pos])
    have hpow : (Q ^ η) ^ B = Q ^ δ := by
      rw [← Real.rpow_natCast (Q ^ η) B, ← Real.rpow_mul (by linarith)]
      congr 1; dsimp only [η]; field_simp [hBpos.ne']
    calc (Real.log (Q + 2)) ^ B
        ≤ ((η⁻¹ * (3 : ℝ) ^ η) * Q ^ η) ^ B :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 B
      _ = (η⁻¹ * (3 : ℝ) ^ η) ^ B * (Q ^ η) ^ B := mul_pow _ _ B
      _ = (η⁻¹ * (3 : ℝ) ^ η) ^ B * Q ^ δ := by rw [hpow]

/-- Elementary partial-sum bound `∑_{1 ≤ m ≤ X} m^(-1/2) ≤ 2 * √X`. -/
theorem sum_Icc_rpow_neg_half_le (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
    have hIcc : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : X + 1 ∉ Finset.Icc 1 X := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hpos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos X)
    have hinv : ((X + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((X + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    rw [hinv]
    have hsq_pos : 0 < Real.sqrt ((X + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have hstep : (Real.sqrt ((X + 1 : ℕ) : ℝ))⁻¹ + 2 * Real.sqrt (X : ℝ) ≤
        2 * Real.sqrt ((X + 1 : ℕ) : ℝ) := by
      have hmul : 1 + 2 * Real.sqrt (X : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ) ≤
          2 * ((X + 1 : ℕ) : ℝ) := by
        have h2 : (2 * Real.sqrt (X : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ)) ^ 2 ≤
            (2 * (X : ℝ) + 1) ^ 2 := by
          have hsq1 : (2 * Real.sqrt (X : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ)) ^ 2 =
              4 * (X : ℝ) * ((X + 1 : ℕ) : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg X), Real.sq_sqrt hpos.le]; ring
          rw [hsq1]; push_cast; nlinarith
        have hle := le_of_sq_le_sq h2 (by positivity)
        push_cast at hle ⊢; linarith
      have hdiv := (div_le_iff₀ hsq_pos).mpr (by
        calc 1 + 2 * Real.sqrt (X : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ)
            ≤ 2 * ((X + 1 : ℕ) : ℝ) := hmul
          _ = 2 * Real.sqrt ((X + 1 : ℕ) : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt hpos.le])
      calc (Real.sqrt ((X + 1 : ℕ) : ℝ))⁻¹ + 2 * Real.sqrt (X : ℝ)
          = (1 + 2 * Real.sqrt (X : ℝ) * Real.sqrt ((X + 1 : ℕ) : ℝ)) /
              Real.sqrt ((X + 1 : ℕ) : ℝ) := by field_simp [hsq_pos.ne']
        _ ≤ 2 * Real.sqrt ((X + 1 : ℕ) : ℝ) := hdiv
    linarith

/-- Pigeonhole over the `k` dyadic sub-blocks of `(M^k, (2*M)^k]` for a family of large-value
points of a dyadic Dirichlet polynomial. -/
theorem dyadic_dirichletPoly_pow_pigeonhole {l : ℕ} {M k : ℕ} {V : ℝ}
    (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hV : 0 < V)
    (hlarge : ∀ χ, ∀ ρ ∈ R χ,
      V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)‖) :
    let b : ℕ → ℂ := dirichletPolyPowCoeff a M k
    let R_sub : ℕ → DirichletCharacter ℂ l → Finset ℂ := fun i χ ↦
      (R χ).filter fun ρ ↦ V ^ k / (k : ℝ) ≤
        ‖∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
          b m * χ m * (m : ℂ) ^ (-ρ)‖
    ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
      ∑ i ∈ Finset.range k, ∑ χ : DirichletCharacter ℂ l, ((R_sub i χ).card : ℝ) := by
  classical
  intro b R_sub
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcov : ∀ χ, R χ ⊆ (Finset.range k).biUnion fun i ↦ R_sub i χ := by
    intro χ ρ hρ
    have hpow : V ^ k ≤ ∑ i ∈ Finset.range k,
        ‖∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
          b m * χ m * (m : ℂ) ^ (-ρ)‖ := by
      calc V ^ k ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)‖ ^ k :=
            pow_le_pow_left₀ hV.le (hlarge χ ρ hρ) k
        _ = ‖(∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)) ^ k‖ :=
            (norm_pow _ k).symm
        _ = ‖∑ m ∈ Finset.Ioc (M ^ k) ((2 * M) ^ k), b m * χ m * (m : ℂ) ^ (-ρ)‖ := by
            rw [dyadic_dirichletPoly_pow_eq χ a hM hk ρ]
        _ = ‖∑ i ∈ Finset.range k, ∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
              b m * χ m * (m : ℂ) ^ (-ρ)‖ := by
            rw [sum_Ioc_dyadic_split]
        _ ≤ ∑ i ∈ Finset.range k, ‖∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
              b m * χ m * (m : ℂ) ^ (-ρ)‖ := norm_sum_le _ _
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_range, R_sub, Finset.mem_filter, not_exists,
      not_and, not_le] at hnot
    have hlt : ∑ i ∈ Finset.range k,
        ‖∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
          b m * χ m * (m : ℂ) ^ (-ρ)‖ < ∑ _i ∈ Finset.range k, (V ^ k / (k : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        fun i hi ↦ hnot i (Finset.mem_range.mp hi) hρ
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'] at hlt
    linarith
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      ≤ ∑ χ : DirichletCharacter ℂ l,
          (((Finset.range k).biUnion fun i ↦ R_sub i χ).card : ℝ) :=
        Finset.sum_le_sum fun χ _ ↦ Nat.cast_le.mpr (Finset.card_le_card (hcov χ))
    _ ≤ ∑ χ : DirichletCharacter ℂ l, ∑ i ∈ Finset.range k, ((R_sub i χ).card : ℝ) := by
        refine Finset.sum_le_sum fun χ _ ↦ ?_
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range k, ∑ χ : DirichletCharacter ℂ l, ((R_sub i χ).card : ℝ) :=
        Finset.sum_comm

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
    calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

/-- Combined dyadic cover and powering reduction on `(⌈Q^(1/20)⌉₊, ⌊Q^(81/100)⌋₊]` for `16 ≤ Q`:
reduces a `1`-separated large-value family of a divisor-bounded Dirichlet polynomial to dyadic
blocks `(N, 2*N]` with `Q^(2/3) ≤ N ≤ 2^14 * Q^(4/3)`, mean-square coefficient sum
`G ≤ (2 * (4 * exp 2)^28 * 18^784) * (log(Q+2))^812 * N^(1 - 2σ)`, and threshold
`V_k ≥ (14 * 12^14 * (log(Q+2))^14)⁻¹`. -/
theorem dyadic_cover_pow_pigeonhole {l : ℕ} {Q σ B : ℝ}
    (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ)
    (hQ : 16 ≤ Q) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (ha : ∀ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
      ‖a n‖ ≤ 4 * Real.exp 2 * Real.log (Q + 2) * (n.divisors.card : ℝ))
    (hlarge : ∀ χ, ∀ ρ ∈ R χ,
      1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈Q ^ (1 / 20 : ℝ)⌉₊ ⌊Q ^ (81 / 100 : ℝ)⌋₊,
        a n * χ n * (n : ℂ) ^ (-ρ)‖)
    (hblock : ∀ (N : ℕ) (b : ℕ → ℂ) (R_sub : DirichletCharacter ℂ l → Finset ℂ) (V_k : ℝ),
      1 ≤ N → Q ^ (2 / 3 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ (2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ) →
      (14 * (12 : ℝ) ^ 14 * (Real.log (Q + 2)) ^ 14)⁻¹ ≤ V_k →
      (∀ χ, R_sub χ ⊆ R χ) →
      (∀ χ, ∀ ρ ∈ R_sub χ,
        V_k ≤ ‖∑ m ∈ Finset.Ioc N (2 * N), b m * χ m * (m : ℂ) ^ (-ρ)‖) →
      (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)) ≤
        (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) *
          (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ) →
      ∑ χ : DirichletCharacter ℂ l, ((R_sub χ).card : ℝ) ≤ B) :
    ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ 42 * Real.log (Q + 2) * B := by
  classical
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  set X : ℕ := ⌈Q ^ (1 / 20 : ℝ)⌉₊
  set Y₁ : ℕ := ⌊Q ^ (81 / 100 : ℝ)⌋₊
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hQ_pos _)
  have hXY : X ≤ Y₁ := by
    have hX2 : (X : ℝ) ≤ 2 * Q ^ (1 / 20 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Q ^ (1 / 20 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
      linarith [Nat.ceil_lt_add_one (a := Q ^ (1 / 20 : ℝ)) (by linarith)]
    have h2Q : (2 : ℝ) ≤ Q ^ (76 / 100 : ℝ) := by
      have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (76 / 100 : ℝ) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((4 : ℝ) * (76 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h16.trans (Real.rpow_le_rpow (by norm_num) hQ (by norm_num))
    refine Nat.le_floor ?_
    calc (X : ℝ) ≤ 2 * Q ^ (1 / 20 : ℝ) := hX2
      _ ≤ Q ^ (76 / 100 : ℝ) * Q ^ (1 / 20 : ℝ) := by gcongr
      _ = Q ^ (81 / 100 : ℝ) := by rw [← Real.rpow_add hQ_pos]; norm_num
  set K : ℕ := Nat.clog 2 (Y₁ / X + 1)
  have hK1 : 1 ≤ K := Nat.clog_pos one_lt_two (Nat.lt_add_of_pos_left (Nat.div_pos hXY hX1))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_le : (K : ℝ) ≤ 3 * Real.log (Q + 2) := by
    have hpow : 2 ^ (K - 1) < Y₁ / X + 1 :=
      Nat.pow_pred_clog_lt_self (b := 2) (Nat.lt_add_of_pos_left (Nat.div_pos hXY hX1))
    have h2le : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ Q := by
      have hnat : 2 ^ (K - 1) ≤ Y₁ := (Nat.lt_succ_iff.mp hpow).trans (Nat.div_le_self Y₁ X)
      calc ((2 ^ (K - 1) : ℕ) : ℝ) ≤ (Y₁ : ℝ) := Nat.cast_le.mpr hnat
        _ ≤ Q ^ (81 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hQ_pos.le _)
        _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q := Real.rpow_one Q
    have hlog := Real.log_le_log (by positivity) h2le
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have hlogQ : Real.log Q ≤ Real.log (Q + 2) := Real.log_le_log hQ_pos (by linarith)
    have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1, Nat.cast_one]
    rw [hKsub] at hlog
    nlinarith [one_half_le_log_two]
  set a_trunc : ℕ → ℂ := fun n ↦ if n ≤ Y₁ then a n else 0
  set V : ℝ := (4 * (K : ℝ))⁻¹
  have hV_pos : 0 < V := by positivity
  set R_dyad : ℕ → DirichletCharacter ℂ l → Finset ℂ := fun j χ ↦
    (R χ).filter fun ρ ↦ V ≤
      ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)), a_trunc n * χ n * (n : ℂ) ^ (-ρ)‖
  have hcov_dyad : ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
      ∑ j ∈ Finset.range K, ∑ χ : DirichletCharacter ℂ l, ((R_dyad j χ).card : ℝ) := by
    have hcov : ∀ χ, R χ ⊆ (Finset.range K).biUnion fun j ↦ R_dyad j χ := by
      intro χ ρ hρ
      have h1 : 1 / 4 ≤ ∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)), a_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ := by
        have hsum_eq := sum_Ioc_dyadic_cover
          (fun n ↦ a n * χ n * (n : ℂ) ^ (-ρ)) hX1 (Y₁ := Y₁)
        have hrew : ∀ j, ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
            (if n ≤ Y₁ then a n * χ n * (n : ℂ) ^ (-ρ) else 0) =
            ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)), a_trunc n * χ n * (n : ℂ) ^ (-ρ) :=
          fun j ↦ Finset.sum_congr rfl fun n _ ↦ by dsimp only [a_trunc]; split_ifs <;> simp
        calc (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X Y₁, a n * χ n * (n : ℂ) ^ (-ρ)‖ := hlarge χ ρ hρ
          _ = ‖∑ j ∈ Finset.range K,
                ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                  a_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ := by rw [hsum_eq]; simp_rw [hrew]; rfl
          _ ≤ _ := norm_sum_le _ _
      by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_range, R_dyad, Finset.mem_filter, not_exists,
        not_and, not_le] at hnot
      have hlt : ∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)), a_trunc n * χ n * (n : ℂ) ^ (-ρ)‖ <
          ∑ _j ∈ Finset.range K, V :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          fun j hj ↦ hnot j (Finset.mem_range.mp hj) hρ
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hKV : (K : ℝ) * V = 1 / 4 := by dsimp only [V]; field_simp [hK_pos.ne']
      linarith
    calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
        ≤ ∑ χ : DirichletCharacter ℂ l,
            (((Finset.range K).biUnion fun j ↦ R_dyad j χ).card : ℝ) :=
          Finset.sum_le_sum fun χ _ ↦ Nat.cast_le.mpr (Finset.card_le_card (hcov χ))
      _ ≤ ∑ χ : DirichletCharacter ℂ l, ∑ j ∈ Finset.range K, ((R_dyad j χ).card : ℝ) :=
          Finset.sum_le_sum fun χ _ ↦ by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range K, ∑ χ : DirichletCharacter ℂ l, ((R_dyad j χ).card : ℝ) :=
          Finset.sum_comm
  have hdyad_bd : ∀ j ∈ Finset.range K,
      ∑ χ : DirichletCharacter ℂ l, ((R_dyad j χ).card : ℝ) ≤ 14 * B := by
    intro j hj
    set M : ℕ := 2 ^ j * X
    have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (by norm_num) j) hX1
    have hM_lo : Q ^ (1 / 20 : ℝ) ≤ (M : ℝ) := by
      have hXM : (X : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left X (by positivity))
      exact (Nat.le_ceil _).trans hXM
    have hM_hi : (M : ℝ) ≤ Q ^ (81 / 100 : ℝ) := by
      have hjlt : 2 ^ j < Y₁ / X + 1 :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Finset.mem_range.mp hj)
      have hMY₁ : M ≤ Y₁ := (Nat.mul_le_mul_right X (Nat.lt_succ_iff.mp hjlt)).trans
        (Nat.div_mul_le_self Y₁ X)
      exact (Nat.cast_le.mpr hMY₁).trans (Nat.floor_le (Real.rpow_nonneg hQ_pos.le _))
    obtain ⟨k, hk1, hk14, hMk_lo, hMk_hi⟩ :=
      exists_pow_in_two_thirds_four_thirds hQ1 hM_lo hM_hi
    have hpig := dyadic_dirichletPoly_pow_pigeonhole a_trunc (R_dyad j) hM1 hk1 hV_pos
      fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2
    refine hpig.trans ?_
    have hi_bd : ∀ i ∈ Finset.range k,
        ∑ χ : DirichletCharacter ℂ l,
          (((R_dyad j χ).filter fun ρ ↦ V ^ k / (k : ℝ) ≤
            ‖∑ m ∈ Finset.Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
              dirichletPolyPowCoeff a_trunc M k m * χ m * (m : ℂ) ^ (-ρ)‖).card : ℝ) ≤ B := by
      intro i hi
      set N : ℕ := 2 ^ i * M ^ k
      have hN1 : 1 ≤ N := Nat.mul_pos (pow_pos (by norm_num) i) (pow_pos hM1 k)
      have hN_lo : Q ^ (2 / 3 : ℝ) ≤ (N : ℝ) :=
        hMk_lo.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))
      have hN_hi : (N : ℝ) ≤ (2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ) := by
        have h2i : ((2 ^ i : ℕ) : ℝ) ≤ (2 : ℝ) ^ 14 := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hi; omega)
        rw [Nat.cast_mul]
        exact mul_le_mul h2i hMk_hi (Nat.cast_nonneg _) (by positivity)
      have hVk_lo : (14 * (12 : ℝ) ^ 14 * (Real.log (Q + 2)) ^ 14)⁻¹ ≤ V ^ k / (k : ℝ) := by
        have h4K : 4 * (K : ℝ) ≤ 12 * Real.log (Q + 2) := by linarith
        have h12 : (1 : ℝ) ≤ 12 * Real.log (Q + 2) := by linarith
        have hVk1 : ((12 * Real.log (Q + 2)) ^ 14)⁻¹ ≤ V ^ k := by
          dsimp only [V]
          rw [inv_pow]
          exact inv_anti₀ (by positivity)
            ((pow_le_pow_left₀ (by positivity) h4K k).trans (pow_le_pow_right₀ h12 hk14))
        have hk_le14 : (k : ℝ) ≤ 14 := by exact_mod_cast hk14
        rw [div_eq_mul_inv]
        calc (14 * (12 : ℝ) ^ 14 * (Real.log (Q + 2)) ^ 14)⁻¹
            = ((12 * Real.log (Q + 2)) ^ 14)⁻¹ * (14 : ℝ)⁻¹ := by
              rw [mul_pow, ← mul_inv]; ring_nf
          _ ≤ V ^ k * (k : ℝ)⁻¹ :=
              mul_le_mul hVk1 (inv_anti₀ (Nat.cast_pos.mpr hk1) hk_le14) (by positivity)
                (by positivity)
      have ha_M : ∀ n ∈ Finset.Ioc M (2 * M),
          ‖a_trunc n‖ ≤ 4 * Real.exp 2 * Real.log (Q + 2) * (n.divisors.card : ℝ) := by
        intro n hn
        dsimp only [a_trunc]
        split_ifs with hnY
        · refine ha n (Finset.mem_Ioc.mpr ⟨?_, hnY⟩)
          have hXM : X ≤ M := Nat.le_mul_of_pos_left X (by positivity)
          exact lt_of_le_of_lt hXM (Finset.mem_Ioc.mp hn).1
        · simp only [norm_zero]; positivity
      have hG_bd : ∑ m ∈ Finset.Ioc N (2 * N),
            ‖dirichletPolyPowCoeff a_trunc M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
          (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) *
            (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ) := by
        have hG0 := sum_Ioc_norm_dirichletPolyPowCoeff_sq_le (by positivity) ha_M hN1 hσ (k := k)
        have h2N : 2 * (N : ℝ) ≤ (Q + 2) ^ 17 := by
          have h215 : (2 : ℝ) ^ 15 ≤ (Q + 2) ^ 15 := pow_le_pow_left₀ (by norm_num) (by linarith) 15
          have hQ43 : Q ^ (4 / 3 : ℝ) ≤ (Q + 2) ^ 2 := by
            calc Q ^ (4 / 3 : ℝ) ≤ Q ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
              _ = Q ^ (2 : ℕ) := Real.rpow_natCast Q 2
              _ ≤ (Q + 2) ^ 2 := pow_le_pow_left₀ hQ_pos.le (by linarith) 2
          calc 2 * (N : ℝ) ≤ 2 * ((2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ)) := by gcongr
            _ = (2 : ℝ) ^ 15 * Q ^ (4 / 3 : ℝ) := by ring
            _ ≤ (Q + 2) ^ 15 * (Q + 2) ^ 2 := mul_le_mul h215 hQ43 (by positivity) (by positivity)
            _ = (Q + 2) ^ 17 := by ring
        have hlog2N : Real.log (2 * (N : ℝ)) + 1 ≤ 18 * Real.log (Q + 2) := by
          have h1 := Real.log_le_log (by positivity) h2N
          rw [Real.log_pow] at h1; push_cast at h1; linarith
        have h4e2 : (1 : ℝ) ≤ 4 * Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith
        have hCa_pow : (4 * Real.exp 2 * Real.log (Q + 2)) ^ (2 * k) ≤
            (4 * Real.exp 2) ^ 28 * (Real.log (Q + 2)) ^ 28 := by
          rw [mul_pow]
          exact mul_le_mul (pow_le_pow_right₀ h4e2 (by omega))
            (pow_le_pow_right₀ hlog1 (by omega)) (by positivity) (by positivity)
        have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
          have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ))]
        have hlog_pow : (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2) ≤
            (18 : ℝ) ^ 784 * (Real.log (Q + 2)) ^ 784 := by
          have h4k2 : 4 * k ^ 2 ≤ 784 := by nlinarith
          calc (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2)
              ≤ (18 * Real.log (Q + 2)) ^ (4 * k ^ 2) :=
                pow_le_pow_left₀ hlog2N_nn hlog2N _
            _ = (18 : ℝ) ^ (4 * k ^ 2) * (Real.log (Q + 2)) ^ (4 * k ^ 2) := mul_pow _ _ _
            _ ≤ (18 : ℝ) ^ 784 * (Real.log (Q + 2)) ^ 784 :=
                mul_le_mul (pow_le_pow_right₀ (by norm_num) h4k2)
                  (pow_le_pow_right₀ hlog1 h4k2) (by positivity) (by positivity)
        have hlog812 : (Real.log (Q + 2)) ^ 28 * (Real.log (Q + 2)) ^ 784 =
            (Real.log (Q + 2)) ^ 812 := by rw [← pow_add]
        calc ∑ m ∈ Finset.Ioc N (2 * N),
              ‖dirichletPolyPowCoeff a_trunc M k m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
            ≤ 2 * (4 * Real.exp 2 * Real.log (Q + 2)) ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
                (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2) := hG0
          _ ≤ 2 * ((4 * Real.exp 2) ^ 28 * (Real.log (Q + 2)) ^ 28) * (N : ℝ) ^ (1 - 2 * σ) *
                ((18 : ℝ) ^ 784 * (Real.log (Q + 2)) ^ 784) := by
              have : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ (4 * k ^ 2) := pow_nonneg hlog2N_nn _
              gcongr
          _ = (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) *
                ((Real.log (Q + 2)) ^ 28 * (Real.log (Q + 2)) ^ 784) * (N : ℝ) ^ (1 - 2 * σ) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) *
                (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ) := by
              rw [hlog812]
      exact hblock N (dirichletPolyPowCoeff a_trunc M k) _ (V ^ k / (k : ℝ)) hN1 hN_lo hN_hi
        hVk_lo (fun χ ↦ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun χ ρ hρ ↦ (Finset.mem_filter.mp hρ).2) hG_bd
    calc ∑ i ∈ Finset.range k, ∑ χ : DirichletCharacter ℂ l, _
        ≤ ∑ _i ∈ Finset.range k, B := Finset.sum_le_sum hi_bd
      _ = (k : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 14 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk14) hB
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)
      ≤ ∑ j ∈ Finset.range K, ∑ χ : DirichletCharacter ℂ l, ((R_dyad j χ).card : ℝ) := hcov_dyad
    _ ≤ ∑ _j ∈ Finset.range K, (14 * B) := Finset.sum_le_sum hdyad_bd
    _ = (K : ℝ) * (14 * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * Real.log (Q + 2)) * (14 * B) := by gcongr
    _ = 42 * Real.log (Q + 2) * B := by ring

private lemma highSigma_G_mul_N_div_Vk_sq_le {Q σ G V_k : ℝ} {N : ℕ}
    (hQ : 16 ≤ Q) (hσ_lo : 7 / 8 ≤ σ) (hσ_hi : σ < 1) (hN1 : 1 ≤ N)
    (hN_hi : (N : ℝ) ≤ (2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ)) (_hG_nn : 0 ≤ G)
    (hG_bd : G ≤ (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) *
      (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ))
    (hVk_lo : (14 * (12 : ℝ) ^ 14 * (Real.log (Q + 2)) ^ 14)⁻¹ ≤ V_k) :
    G * (N : ℝ) / V_k ^ 2 ≤
      (2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784) * (2 : ℝ) ^ 14 *
        (14 * (12 : ℝ) ^ 14) ^ 2 * (Real.log (Q + 2)) ^ 840 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
  let C_G : ℝ := 2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784
  let C_V : ℝ := 14 * (12 : ℝ) ^ 14
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  have hVk_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hVk_lo
  have hVk_inv : V_k⁻¹ ≤ C_V * (Real.log (Q + 2)) ^ 14 := by
    have h1 := inv_anti₀ (by positivity) hVk_lo
    rwa [inv_inv] at h1
  have hVk2 : (V_k ^ 2)⁻¹ ≤ C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by
    rw [← inv_pow]
    calc (V_k⁻¹) ^ 2 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hVk_inv 2
      _ = C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by rw [mul_pow, ← pow_mul]
  have hN_pow : (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) = (N : ℝ) ^ (2 - 2 * σ) := by
    calc (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)
        = (N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 - 2 * σ) + 1) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) ^ (2 - 2 * σ) := by congr 1; ring
  have hN2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
    have h2p : ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) ≤ (2 : ℝ) ^ 14 := by
      calc ((2 : ℝ) ^ 14) ^ (2 - 2 * σ)
          ≤ ((2 : ℝ) ^ 14) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ 14 := Real.rpow_one _
    calc (N : ℝ) ^ (2 - 2 * σ)
        ≤ ((2 : ℝ) ^ 14 * Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow hN_pos.le hN_hi (by linarith)
      _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * (Q ^ (4 / 3 : ℝ)) ^ (2 - 2 * σ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ 14) ^ (2 - 2 * σ) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
          rw [← Real.rpow_mul hQ_pos.le]; congr 2; ring
      _ ≤ (2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by gcongr
  have hL840 : (Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28 =
      (Real.log (Q + 2)) ^ 840 := by rw [← pow_add]
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCV_pos : 0 < C_V := by dsimp only [C_V]; positivity
  have hre1 : ∀ a b c d e f : ℝ, (a * b * c) * d * (e * f) = a * e * (b * f) * (c * d) :=
    fun _ _ _ _ _ _ ↦ by ring
  have hre2 : ∀ a b c d e : ℝ, a * b * c * (d * e) = a * d * b * c * e :=
    fun _ _ _ _ _ ↦ by ring
  rw [div_eq_mul_inv]
  calc G * (N : ℝ) * (V_k ^ 2)⁻¹
      ≤ (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) * (N : ℝ) *
          (C_V ^ 2 * (Real.log (Q + 2)) ^ 28) := by gcongr
    _ = C_G * C_V ^ 2 * ((Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28) *
          ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ)) := hre1 _ _ _ _ _ _
    _ ≤ C_G * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
          ((2 : ℝ) ^ 14 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
        rw [hL840, hN_pow]; gcongr
    _ = C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
          Q ^ ((8 / 3 : ℝ) * (1 - σ)) := hre2 _ _ _ _ _

/-- Fourth-moment high-$\sigma$ large-values bound for a divisor-bounded Dirichlet polynomial
supported on `(⌈Q^(1/20)⌉₊, ⌊Q^(81/100)⌋₊]` with `7/8 ≤ σ < 1` and `16 ≤ Q = l * T`. -/
theorem exists_highSigma_large_values_fourthMoment_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_I > (0 : ℝ), ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (a : ℕ → ℂ)
      (R : DirichletCharacter ℂ l → Finset ℂ),
      1 ≤ T → 16 ≤ (l : ℝ) * T → 7 / 8 ≤ σ → σ < 1 →
      (∀ n ∈ Finset.Ioc ⌈((l : ℝ) * T) ^ (1 / 20 : ℝ)⌉₊ ⌊((l : ℝ) * T) ^ (81 / 100 : ℝ)⌋₊,
        ‖a n‖ ≤ 4 * Real.exp 2 * Real.log ((l : ℝ) * T + 2) * (n.divisors.card : ℝ)) →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ χ, ∀ ρ ∈ R χ,
        1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈((l : ℝ) * T) ^ (1 / 20 : ℝ)⌉₊
          ⌊((l : ℝ) * T) ^ (81 / 100 : ℝ)⌋₊, a n * χ n * (n : ℂ) ^ (-ρ)‖) →
      ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
        C_I * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by
  obtain ⟨C_lv, hC_lv, hlv⟩ := exists_large_values_fourthMoment_le (ε := ε / 4) (by linarith)
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_log_add_two_pow_le_rpow 3361 (δ := ε / 4) (by linarith)
  let C_G : ℝ := 2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784
  let C_V : ℝ := 14 * (12 : ℝ) ^ 14
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCV_pos : 0 < C_V := by dsimp only [C_V]; positivity
  let K_blk : ℝ := C_G * (2 : ℝ) ^ 14 * C_V ^ 2 + C_G ^ 4 * C_V ^ 8
  let C_I : ℝ := 42 * C_lv * K_blk * C_log
  refine ⟨C_I, by dsimp only [C_I, K_blk]; positivity,
    fun {l} _ {σ T} a R hT hQ16 hσ_lo hσ_hi ha hbox hsep hlarge ↦ ?_⟩
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  set B : ℝ := C_lv * Q ^ (ε / 4) * K_blk * (Real.log (Q + 2)) ^ 3360 *
    Q ^ ((8 / 3 : ℝ) * (1 - σ))
  have hdyad := dyadic_cover_pow_pigeonhole (Q := Q) (σ := σ) (B := B) a R hQ16 (by linarith)
    (by dsimp only [B, K_blk]; positivity) ha hlarge fun N b R_sub V_k hN1 hN_lo hN_hi hVk_lo
      hsub hlarge_sub hG_bd ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hVk_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hVk_lo
    have hVk_inv : V_k⁻¹ ≤ C_V * (Real.log (Q + 2)) ^ 14 := by
      have h1 := inv_anti₀ (by positivity) hVk_lo; rwa [inv_inv] at h1
    have hlv_bd := hlv b R_sub hT hN1 (by linarith) hσ_hi.le hVk_pos
      (fun χ ρ hρ ↦ let h := hbox χ ρ (hsub χ hρ); ⟨h.1, h.2.1.le, h.2.2⟩)
      (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hsep χ ρ₁ (hsub χ h₁) ρ₂ (hsub χ h₂)) hlarge_sub
    dsimp only at hlv_bd
    set G : ℝ := ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hterm1 : G * (N : ℝ) / V_k ^ 2 ≤
        C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
      have h1 := highSigma_G_mul_N_div_Vk_sq_le hQ16 hσ_lo hσ_hi hN1 hN_hi hG_nn hG_bd hVk_lo
      have hpow : (Real.log (Q + 2)) ^ 840 ≤ (Real.log (Q + 2)) ^ 3360 :=
        pow_le_pow_right₀ hlog1 (by norm_num)
      exact h1.trans (by gcongr)
    have hterm2 : G ^ 4 * (N : ℝ) ^ 2 * Q / V_k ^ 8 ≤
        C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
      have hG4 : G ^ 4 ≤ C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ) := by
        have hNp : ((N : ℝ) ^ (1 - 2 * σ)) ^ 4 = (N : ℝ) ^ (4 - 8 * σ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
        calc G ^ 4 ≤ (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) ^ 4 :=
              pow_le_pow_left₀ hG_nn hG_bd 4
          _ = C_G ^ 4 * ((Real.log (Q + 2)) ^ 812) ^ 4 * ((N : ℝ) ^ (1 - 2 * σ)) ^ 4 := by
              rw [mul_pow, mul_pow]
          _ = C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ) := by
              rw [← pow_mul, hNp]
      have hNQ : (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
        have hN6 : (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (6 - 8 * σ) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
        have hN_dec : (N : ℝ) ^ (6 - 8 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (6 - 8 * σ) := by
          rw [show (6 - 8 * σ : ℝ) = -(8 * σ - 6) by ring, Real.rpow_neg hN_pos.le,
            Real.rpow_neg (Real.rpow_nonneg hQ_pos.le _)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQ_pos _) _)
            (Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hN_lo (by linarith))
        calc (N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q = (N : ℝ) ^ (6 - 8 * σ) * Q := by rw [hN6]
          _ ≤ (Q ^ (2 / 3 : ℝ)) ^ (6 - 8 * σ) * Q := by gcongr
          _ = Q ^ ((2 / 3 : ℝ) * (6 - 8 * σ)) * Q ^ (1 : ℝ) := by
              rw [← Real.rpow_mul hQ_pos.le, Real.rpow_one]
          _ = Q ^ ((2 / 3 : ℝ) * (6 - 8 * σ) + 1) := (Real.rpow_add hQ_pos _ _).symm
          _ ≤ Q ^ ((8 / 3 : ℝ) * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hVk8 : (V_k ^ 8)⁻¹ ≤ C_V ^ 8 * (Real.log (Q + 2)) ^ 112 := by
        rw [← inv_pow]
        calc (V_k⁻¹) ^ 8 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hVk_inv 8
          _ = C_V ^ 8 * (Real.log (Q + 2)) ^ 112 := by rw [mul_pow, ← pow_mul]
      have hL3360 : (Real.log (Q + 2)) ^ 3248 * (Real.log (Q + 2)) ^ 112 =
          (Real.log (Q + 2)) ^ 3360 := by rw [← pow_add]
      have hre : ∀ a b c d e f g : ℝ,
          (a * b * c) * d * e * (f * g) = a * f * (b * g) * (c * d * e) :=
        fun _ _ _ _ _ _ _ ↦ by ring
      rw [div_eq_mul_inv]
      calc G ^ 4 * (N : ℝ) ^ 2 * Q * (V_k ^ 8)⁻¹
          ≤ (C_G ^ 4 * (Real.log (Q + 2)) ^ 3248 * (N : ℝ) ^ (4 - 8 * σ)) * (N : ℝ) ^ 2 * Q *
              (C_V ^ 8 * (Real.log (Q + 2)) ^ 112) := by gcongr
        _ = C_G ^ 4 * C_V ^ 8 * ((Real.log (Q + 2)) ^ 3248 * (Real.log (Q + 2)) ^ 112) *
              ((N : ℝ) ^ (4 - 8 * σ) * (N : ℝ) ^ 2 * Q) := hre _ _ _ _ _ _ _
        _ ≤ C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by
            rw [hL3360]; gcongr
    have hB_eq : ∀ u v w x y : ℝ, u * (v * x * y + w * x * y) = u * (v + w) * x * y :=
      fun _ _ _ _ _ ↦ by ring
    calc ∑ χ : DirichletCharacter ℂ l, ((R_sub χ).card : ℝ)
        ≤ C_lv * Q ^ (ε / 4) * (G * (N : ℝ) / V_k ^ 2 + G ^ 4 * (N : ℝ) ^ 2 * Q / V_k ^ 8) :=
          hlv_bd
      _ ≤ C_lv * Q ^ (ε / 4) *
            (C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 3360 *
              Q ^ ((8 / 3 : ℝ) * (1 - σ)) +
              C_G ^ 4 * C_V ^ 8 * (Real.log (Q + 2)) ^ 3360 * Q ^ ((8 / 3 : ℝ) * (1 - σ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = B := hB_eq _ _ _ _ _
  have hL3361 : Real.log (Q + 2) * (Real.log (Q + 2)) ^ 3360 = (Real.log (Q + 2)) ^ 3361 := by
    rw [← pow_succ']
  have hQ_comb : Q ^ (ε / 4) * Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) =
      Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by
    rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; ring
  have hreA : ∀ a b c d e f : ℝ,
      42 * a * (b * c * d * e * f) = (42 * b * d) * (a * e) * (c * f) :=
    fun _ _ _ _ _ _ ↦ by ring
  have hreB : ∀ a b c d e : ℝ, a * (b * c) * (d * e) = (a * b) * (c * d * e) :=
    fun _ _ _ _ _ ↦ by ring
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ 42 * Real.log (Q + 2) * B := hdyad
    _ = (42 * C_lv * K_blk) * (Real.log (Q + 2) * (Real.log (Q + 2)) ^ 3360) *
          (Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := hreA _ _ _ _ _ _
    _ ≤ (42 * C_lv * K_blk) * (C_log * Q ^ (ε / 4)) *
          (Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := by
        rw [hL3361]; gcongr; exact hlog_bd Q hQ1
    _ = C_I * (Q ^ (ε / 4) * Q ^ (ε / 4) * Q ^ ((8 / 3 : ℝ) * (1 - σ))) := hreB _ _ _ _ _
    _ = C_I * Q ^ ((8 / 3 : ℝ) * (1 - σ) + ε / 2) := by rw [hQ_comb]

/-- Convexity-absorption ($\varepsilon$-free) high-$\sigma$ large-values bound for a
divisor-bounded Dirichlet polynomial supported on `(⌈Q^(1/20)⌉₊, ⌊Q^(81/100)⌋₊]` with
`99/100 ≤ σ < 1` and `eulerFactorHalf l ≤ E₀`. -/
theorem exists_highSigma_large_values_convexity_le :
    ∃ C_I > (0 : ℝ), ∀ E₀ : ℝ, 1 ≤ E₀ → ∃ Q₁ : ℝ, 16 ≤ Q₁ ∧
      ∀ {l : ℕ} [NeZero l] {σ T : ℝ} (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ),
        1 ≤ T → Q₁ ≤ (l : ℝ) * T → 99 / 100 ≤ σ → σ < 1 → eulerFactorHalf l ≤ E₀ →
        (∀ n ∈ Finset.Ioc ⌈((l : ℝ) * T) ^ (1 / 20 : ℝ)⌉₊ ⌊((l : ℝ) * T) ^ (81 / 100 : ℝ)⌋₊,
          ‖a n‖ ≤ 4 * Real.exp 2 * Real.log ((l : ℝ) * T + 2) * (n.divisors.card : ℝ)) →
        (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        (∀ χ, ∀ ρ ∈ R χ,
          1 / 4 ≤ ‖∑ n ∈ Finset.Ioc ⌈((l : ℝ) * T) ^ (1 / 20 : ℝ)⌉₊
            ⌊((l : ℝ) * T) ^ (81 / 100 : ℝ)⌋₊, a n * χ n * (n : ℂ) ^ (-ρ)‖) →
        ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤
          C_I * (Real.log ((l : ℝ) * T + 2)) ^ 841 * ((l : ℝ) * T) ^ ((8 / 3 : ℝ) * (1 - σ)) := by
  obtain ⟨C₀_lv, C₁_lv, hC₀_lv, hC₁_lv, hlv⟩ := exists_large_values_convexity_le
  obtain ⟨C_abs, hC_abs, habs_log⟩ := exists_log_add_two_pow_le_rpow 840 (δ :=
    3 / 100) (by norm_num)
  let C_G : ℝ := 2 * (4 * Real.exp 2) ^ 28 * (18 : ℝ) ^ 784
  let C_V : ℝ := 14 * (12 : ℝ) ^ 14
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCV_pos : 0 < C_V := by dsimp only [C_V]; positivity
  let C_I : ℝ := 42 * C₁_lv * C_G * (2 : ℝ) ^ 14 * C_V ^ 2
  refine ⟨C_I, by dsimp only [C_I]; positivity, fun E₀ hE₀ ↦ ?_⟩
  let A_abs : ℝ := 2 * C₀_lv * E₀ * C_G * C_V ^ 2 * C_abs
  have hA_pos : 0 < A_abs := by dsimp only [A_abs]; positivity
  let Q₁ : ℝ := max 16 (A_abs ^ (100 / 3 : ℝ))
  refine ⟨Q₁, le_max_left _ _,
    fun {l} _ {σ T} a R hT hQQ₁ hσ_lo hσ_hi hE_le ha hbox hsep hlarge ↦ ?_⟩
  set Q : ℝ := (l : ℝ) * T
  have hQ16 : 16 ≤ Q := (le_max_left _ _).trans hQQ₁
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hlog1 : 1 ≤ Real.log (Q + 2) := one_le_log_add_two hQ1
  set B : ℝ := C₁_lv * C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
    Q ^ ((8 / 3 : ℝ) * (1 - σ))
  have hdyad := dyadic_cover_pow_pigeonhole (Q := Q) (σ := σ) (B := B) a R hQ16 (by linarith)
    (by dsimp only [B]; positivity) ha hlarge fun N b R_sub V_k hN1 hN_lo hN_hi hVk_lo
      hsub hlarge_sub hG_bd ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hVk_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hVk_lo
    have hVk_inv : V_k⁻¹ ≤ C_V * (Real.log (Q + 2)) ^ 14 := by
      have h1 := inv_anti₀ (by positivity) hVk_lo; rwa [inv_inv] at h1
    have hVk2 : (V_k ^ 2)⁻¹ ≤ C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by
      rw [← inv_pow]
      calc (V_k⁻¹) ^ 2 ≤ (C_V * (Real.log (Q + 2)) ^ 14) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hVk_inv 2
        _ = C_V ^ 2 * (Real.log (Q + 2)) ^ 28 := by rw [mul_pow, ← pow_mul]
    set G : ℝ := ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hef_nn : 0 ≤ eulerFactorHalf l := (eulerFactorHalf_pos l).le
    have hL840 : (Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28 =
        (Real.log (Q + 2)) ^ 840 := by rw [← pow_add]
    have habs : C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ) ≤
        V_k ^ 2 / 2 := by
      have hN_sqrt : (N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ) ≤ Q ^ (-(32 / 100 : ℝ)) := by
        have hmul : (N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 - 2 * σ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; congr 1; ring
        rw [hmul]
        have hdec : (N : ℝ) ^ (3 / 2 - 2 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (3 / 2 - 2 * σ) := by
          rw [show (3 / 2 - 2 * σ : ℝ) = -(2 * σ - 3 / 2) by ring, Real.rpow_neg hN_pos.le,
            Real.rpow_neg (Real.rpow_nonneg hQ_pos.le _)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hQ_pos _) _)
            (Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hN_lo (by linarith))
        calc (N : ℝ) ^ (3 / 2 - 2 * σ) ≤ (Q ^ (2 / 3 : ℝ)) ^ (3 / 2 - 2 * σ) := hdec
          _ = Q ^ ((2 / 3 : ℝ) * (3 / 2 - 2 * σ)) := (Real.rpow_mul hQ_pos.le _ _).symm
          _ ≤ Q ^ (-(32 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hA_le_Q : A_abs ≤ Q ^ (3 / 100 : ℝ) := by
        have h1 : A_abs ^ (100 / 3 : ℝ) ≤ Q := (le_max_right _ _).trans hQQ₁
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 100)
        rw [← Real.rpow_mul hA_pos.le] at h2; norm_num at h2; exact h2
      have hQ_comb : Q ^ (3 / 100 : ℝ) * Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ) =
          Q ^ (-(3 / 100 : ℝ)) := by
        rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; norm_num
      have hre1 : ∀ a b c d e f g h i : ℝ,
          (2 * (a * b)) * (c * d * (e * f * g) * h * i) =
            (2 * c * d * e * a) * (f * b) * (g * h) * i :=
        fun _ _ _ _ _ _ _ _ _ ↦ by ring
      have hre2 : ∀ a b c d e : ℝ, a * (b * c) * d * e = (a * b) * (c * d * e) :=
        fun _ _ _ _ _ ↦ by ring
      have hprod1 : (2 * (V_k ^ 2)⁻¹) *
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) ≤ 1 := by
        calc (2 * (V_k ^ 2)⁻¹) *
              (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ))
            ≤ (2 * (C_V ^ 2 * (Real.log (Q + 2)) ^ 28)) *
                (C₀_lv * E₀ * (C_G * (Real.log (Q + 2)) ^ 812 * (N : ℝ) ^ (1 - 2 * σ)) *
                  Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) := by gcongr
          _ = (2 * C₀_lv * E₀ * C_G * C_V ^ 2) *
                ((Real.log (Q + 2)) ^ 812 * (Real.log (Q + 2)) ^ 28) *
                ((N : ℝ) ^ (1 - 2 * σ) * Real.sqrt (N : ℝ)) * Q ^ (13 / 50 : ℝ) :=
              hre1 _ _ _ _ _ _ _ _ _
          _ ≤ (2 * C₀_lv * E₀ * C_G * C_V ^ 2) * (C_abs * Q ^ (3 / 100 : ℝ)) *
                Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ) := by
              rw [hL840]; gcongr; exact habs_log Q hQ1
          _ = A_abs * (Q ^ (3 / 100 : ℝ) * Q ^ (-(32 / 100 : ℝ)) * Q ^ (13 / 50 : ℝ)) :=
              hre2 _ _ _ _ _
          _ = A_abs * Q ^ (-(3 / 100 : ℝ)) := by rw [hQ_comb]
          _ ≤ Q ^ (3 / 100 : ℝ) * Q ^ (-(3 / 100 : ℝ)) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hQ_pos]; norm_num
      have hV2_pos : 0 < V_k ^ 2 := sq_pos_of_pos hVk_pos
      have hrew : (2 * (V_k ^ 2)⁻¹) *
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) =
          (C₀_lv * eulerFactorHalf l * G * Real.sqrt (N : ℝ) * Q ^ (13 / 50 : ℝ)) /
            (V_k ^ 2 / 2) := by field_simp [hV2_pos.ne']
      rw [hrew, div_le_one (by linarith)] at hprod1
      exact hprod1
    have hlv_bd := hlv b R_sub hT hN1 (by linarith) hσ_hi.le hVk_pos
      (fun χ ρ hρ ↦ let h := hbox χ ρ (hsub χ hρ); ⟨h.1, h.2.1.le, h.2.2⟩)
      (fun χ ρ₁ h₁ ρ₂ h₂ ↦ hsep χ ρ₁ (hsub χ h₁) ρ₂ (hsub χ h₂)) hlarge_sub habs
    have hterm1 := highSigma_G_mul_N_div_Vk_sq_le hQ16 (by linarith) hσ_hi hN1 hN_hi hG_nn
      hG_bd hVk_lo
    have hB_eq : ∀ a b c d e f : ℝ, a * (b * c * d * e * f) = a * b * c * d * e * f :=
      fun _ _ _ _ _ _ ↦ by ring
    calc ∑ χ : DirichletCharacter ℂ l, ((R_sub χ).card : ℝ)
        ≤ C₁_lv * (G * (N : ℝ) / V_k ^ 2) := hlv_bd
      _ ≤ C₁_lv * (C_G * (2 : ℝ) ^ 14 * C_V ^ 2 * (Real.log (Q + 2)) ^ 840 *
            Q ^ ((8 / 3 : ℝ) * (1 - σ))) := mul_le_mul_of_nonneg_left hterm1 hC₁_lv.le
      _ = B := hB_eq _ _ _ _ _ _
  have hL841 : Real.log (Q + 2) * (Real.log (Q + 2)) ^ 840 = (Real.log (Q + 2)) ^ 841 := by
    rw [← pow_succ']
  have hfin : ∀ a b c d e f g : ℝ,
      42 * a * (b * c * d * e * f * g) = (42 * b * c * d * e) * (a * f) * g :=
    fun _ _ _ _ _ _ _ ↦ by ring
  calc ∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ) ≤ 42 * Real.log (Q + 2) * B := hdyad
    _ = C_I * (Real.log (Q + 2) * (Real.log (Q + 2)) ^ 840) * Q ^ ((8 / 3 : ℝ) * (1 - σ)) :=
        hfin _ _ _ _ _ _ _
    _ = C_I * (Real.log (Q + 2)) ^ 841 * Q ^ ((8 / 3 : ℝ) * (1 - σ)) := by rw [hL841]

end PaperLib.DirichletCharacter
end
