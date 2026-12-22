module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# Richert Strip Bounds for Prime-Power Dirichlet $L$-Functions and $\zeta(s)$

Given a Postnikov–Korobov exponential character-sum hypothesis `HasPrimePowCharSumBound p`
covering all primitive Dirichlet characters of conductor `p ^ γ` (`γ : ℕ`, including `γ = 0` for
`riemannZeta`), this module derives Richert-type vertical-strip upper bounds on
`7 / 8 ≤ s.re ≤ 2` via partial summation (`LFunction_eq_mul_integral` and Euler–Maclaurin),
dyadic decomposition, Abel summation, and Young's inequality:

`‖χ.LFunction s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H`

where `H = max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3)`.

## Main declarations

* `DirichletCharacter.HasPrimePowCharSumBound`, `DirichletCharacter.hasPrimePowCharSumBound_def`:
  Postnikov–Korobov exponential character-sum bound hypothesis for primitive `p`-power characters
  (including `γ = 0` for `riemannZeta`).
* `DirichletCharacter.exists_norm_LFunction_le_richert_of_hasPrimePowCharSumBound`: Richert
  strip bound for primitive nonprincipal characters of conductor `p ^ γ` (`1 ≤ γ`) on
  `7 / 8 ≤ s.re ≤ 2`.
* `DirichletCharacter.exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound`: Richert
  strip bound for `riemannZeta` on `7 / 8 ≤ s.re ≤ 2`, `1 ≤ |s.im|`.
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Character-sum hypothesis predicate -/

/-- Hypothesis predicate for a Postnikov–Korobov exponential character-sum bound for primitive
Dirichlet characters of prime-power conductor `p ^ γ` (including `γ = 0`, where `χ = 1` mod `1`
corresponds to `riemannZeta`). -/
def HasPrimePowCharSumBound (p : ℕ) : Prop :=
  ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ H₀ : ℝ, 4 ≤ H₀ ∧
    ∀ (γ : ℕ) (χ : DirichletCharacter ℂ (p ^ γ)),
      χ.IsPrimitive →
      ∀ (t : ℝ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|t| + 3)
      H₀ ≤ H →
      ∀ (N M : ℕ),
        Real.exp ((Real.log H) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
        (N : ℝ) ≤ 4 * H ^ 3 →
        N < M → M ≤ 2 * N →
        ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
          C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2)

/-- Definitional expansion of `HasPrimePowCharSumBound`. -/
theorem hasPrimePowCharSumBound_def (p : ℕ) :
    HasPrimePowCharSumBound p ↔
      ∃ c₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ H₀ : ℝ, 4 ≤ H₀ ∧
        ∀ (γ : ℕ) (χ : DirichletCharacter ℂ (p ^ γ)),
          χ.IsPrimitive →
          ∀ (t : ℝ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|t| + 3)
          H₀ ≤ H →
          ∀ (N M : ℕ),
            Real.exp ((Real.log H) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
            (N : ℝ) ≤ 4 * H ^ 3 →
            N < M → M ≤ 2 * N →
            ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
              C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2) :=
  Iff.rfl

/-! ### Section 2: Elementary inequalities, Abel summation, and dyadic sums -/

private lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have hIcc : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hm2 : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      rw [max_eq_left hm1] at ih; rw [max_eq_left hm2]
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        rw [← Real.log_div hpos.ne' hpos1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hpos1)
        refine (le_of_eq ?_).trans h1; push_cast; field_simp; ring
      linarith

private lemma abel_sum_Icc_eq {N M : ℕ} (hNM : N < M) (a : ℕ → ℝ) (b : ℕ → ℂ) :
    ∑ n ∈ Icc (N + 1) M, (a n : ℂ) * b n =
      (a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
        ∑ n ∈ Ico (N + 1) M,
          ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k + 1) (Icc (N + 1) (N + 1 + k)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hIco : Ico (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k) (Ico (N + 1) (N + 1 + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), sum_insert (by simp), hIco, sum_insert (by simp),
      ih (by omega)]
    push_cast; ring_nf

private lemma norm_sum_abel_antitone {N M : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (hNM : N < M) (haM : 0 ≤ a M)
    (hanti : ∀ n ∈ Ico (N + 1) M, a (n + 1) ≤ a n)
    (hS : ∀ m ∈ Icc (N + 1) M, ‖∑ n ∈ Icc (N + 1) m, b n‖ ≤ B) :
    ‖∑ n ∈ Icc (N + 1) M, (a n : ℂ) * b n‖ ≤ a (N + 1) * B := by
  rw [abel_sum_Icc_eq hNM a b]
  have htele : ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1)) = a (N + 1) - a M := by
    clear haM hanti hS
    obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Ico (N + 1) (N + 1 + (k + 1)) =
          insert (N + 1 + k) (Ico (N + 1) (N + 1 + k)) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, sum_insert (by simp), ih (by omega)]; ring_nf
  calc ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
          ∑ n ∈ Ico (N + 1) M,
            ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖
      ≤ ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n)‖ +
          ‖∑ n ∈ Ico (N + 1) M,
            ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖ :=
        norm_add_le _ _
    _ ≤ a M * B + ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1)) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg haM]
          exact mul_le_mul_of_nonneg_left (hS M (mem_Icc.mpr ⟨by omega, le_rfl⟩)) haM
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          have hnn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hanti n hn)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (hS n (mem_Icc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩)) hnn
    _ = (a M + ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1))) * B := by
        rw [← sum_mul]; ring
    _ = a (N + 1) * B := by rw [htele]; ring

private lemma norm_sum_dyadic_le {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) :
    ∀ (k A B : ℕ), 1 ≤ A → B ≤ 2 ^ k * A →
      (∀ N M : ℕ, A ≤ N → N < M → M ≤ 2 * N → M ≤ B →
        ‖∑ n ∈ Icc (N + 1) M, f n‖ ≤ C) →
      ‖∑ n ∈ Icc (A + 1) B, f n‖ ≤ (k : ℝ) * C
  | 0, A, B, _, hB, _ => by
      have hE : Icc (A + 1) B = ∅ := Icc_eq_empty (by simp at hB; omega)
      simp [hE]
  | k + 1, A, B, hA, hB, hblock => by
      by_cases hBA : B ≤ A
      · have hE : Icc (A + 1) B = ∅ := Icc_eq_empty (by omega)
        rw [hE, sum_empty, norm_zero]; positivity
      · by_cases h2A : B ≤ 2 * A
        · have h1 := hblock A B le_rfl (by omega) h2A le_rfl
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ k + 1)
          nlinarith
        · have hsplit : Icc (A + 1) B = Icc (A + 1) (2 * A) ∪ Icc (2 * A + 1) B := by
            ext x; simp only [mem_Icc, mem_union]; omega
          have hdisj : Disjoint (Icc (A + 1) (2 * A)) (Icc (2 * A + 1) B) := by
            rw [disjoint_left]; intro x h1 h2
            have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
          rw [hsplit, sum_union hdisj]
          have h1 : ‖∑ n ∈ Icc (A + 1) (2 * A), f n‖ ≤ C :=
            hblock A (2 * A) le_rfl (by omega) le_rfl (by omega)
          have h2 : ‖∑ n ∈ Icc (2 * A + 1) B, f n‖ ≤ (k : ℝ) * C :=
            norm_sum_dyadic_le hC k (2 * A) B (by omega)
              (by rw [pow_succ'] at hB; linarith)
              (fun N M hN hNM hM2N hMB ↦ hblock N M (by omega) hNM hM2N hMB)
          calc ‖(∑ n ∈ Icc (A + 1) (2 * A), f n) + ∑ n ∈ Icc (2 * A + 1) B, f n‖
              ≤ ‖∑ n ∈ Icc (A + 1) (2 * A), f n‖ +
                  ‖∑ n ∈ Icc (2 * A + 1) B, f n‖ :=
                norm_add_le _ _
            _ ≤ C + (k : ℝ) * C := add_le_add h1 h2
            _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

private lemma cpow_neg_split {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (s.im : ℂ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : -s = (-s.re : ℂ) + (-(I * (s.im : ℂ))) := by
    apply Complex.ext <;> simp
  rw [hre, Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow hn0.le, Complex.ofReal_neg]

/-- Elementary Young inequality with exponents `(3/2, 3)`: for all `x, y ≥ 0`,
`x * y ≤ (2 / 3) * x ^ (3 / 2) + (1 / 3) * y ^ 3`. -/
private lemma mul_le_rpow_three_halves_add_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * y ^ 3 := by
  set a : ℝ := Real.sqrt x
  have ha : 0 ≤ a := Real.sqrt_nonneg x
  have hsq : a ^ 2 = x := Real.sq_sqrt hx
  have h32 : x ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [← hsq, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
    have hmul : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  rw [h32, ← hsq]
  have hcube : 0 ≤ (a - y) ^ 2 * (2 * a + y) := by positivity
  nlinarith

/-- Scaled Young inequality: for `c > 0`, `η ≥ 0`, `u ≥ 0`, `L > 0`,
`η * u ≤ c ^ (-(1 / 2)) * η ^ (3 / 2) * L + c * u ^ 3 / L ^ 2`. -/
private lemma mul_le_young_richert {c η u L : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (hL : 0 < L) :
    η * u ≤ c ^ (-(1 / 2 : ℝ)) * η ^ (3 / 2 : ℝ) * L + c * u ^ 3 / L ^ 2 := by
  set α : ℝ := (3 * c) ^ (1 / 3 : ℝ)
  have hα : 0 < α := by positivity
  have hα3 : α ^ 3 = 3 * c := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hy := mul_le_rpow_three_halves_add_cube
    (x := η * L ^ (2 / 3 : ℝ) / α) (y := α * u / L ^ (2 / 3 : ℝ)) (by positivity) (by positivity)
  have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL _
  have hlhs : (η * L ^ (2 / 3 : ℝ) / α) * (α * u / L ^ (2 / 3 : ℝ)) = η * u := by
    field_simp [hα.ne', hL23_pos.ne']
  have hrhs2 : (1 / 3 : ℝ) * (α * u / L ^ (2 / 3 : ℝ)) ^ 3 = c * u ^ 3 / L ^ 2 := by
    rw [div_pow, mul_pow, hα3, ← Real.rpow_natCast (L ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul hL.le]
    norm_num
    ring
  have hrhs1 : (2 / 3 : ℝ) * (η * L ^ (2 / 3 : ℝ) / α) ^ (3 / 2 : ℝ) ≤
      c ^ (-(1 / 2 : ℝ)) * η ^ (3 / 2 : ℝ) * L := by
    rw [Real.div_rpow (by positivity) hα.le, Real.mul_rpow hη hL23_pos.le,
      ← Real.rpow_mul hL.le, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hα32 : α ^ (3 / 2 : ℝ) = (3 * c) ^ (1 / 2 : ℝ) := by
      dsimp only [α]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hα32, Real.mul_rpow (by norm_num) hc.le, Real.rpow_neg hc.le]
    have h3half : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hchalf : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
    have h23 : (2 / 3 : ℝ) / (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hrew : (2 / 3 : ℝ) *
        (η ^ (3 / 2 : ℝ) * L / ((3 : ℝ) ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ))) =
        ((2 / 3 : ℝ) / (3 : ℝ) ^ (1 / 2 : ℝ)) *
          ((c ^ (1 / 2 : ℝ))⁻¹ * η ^ (3 / 2 : ℝ) * L) := by
      field_simp [hchalf.ne']
    rw [hrew]
    exact mul_le_of_le_one_left (by positivity) h23
  linarith

/-! ### Section 3: Truncated partial-summation tail for nonprincipal Dirichlet $L$-functions -/

/-- Exact truncated partial-summation identity for a nonprincipal Dirichlet character `χ` on
`0 < s.re`: splitting `LFunction_eq_mul_integral` at `N ≥ 1` yields the finite sum up to `N`
minus `(∑_{1 ≤ k ≤ N} χ(k)) N^{-s}` plus `s ∫_N^∞ A(⌊t⌋) t^{-(s+1)}`. -/
private lemma LFunction_eq_sum_sub_add_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s =
      (∑ n ∈ Icc 1 N, χ n * (n : ℂ) ^ (-s)) -
        (∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨q, Eventually.of_forall fun n ↦ ?_⟩
    simpa using χ.norm_sum_Icc_le_level hχ n
  have hint : IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun k ↦ χ k) hO hs
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))) +
      (∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))) := by
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))]
  have hfin : ∀ M : ℕ, 1 ≤ M →
      s * ∫ t in (1 : ℝ)..(M : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) =
        (∑ n ∈ Icc 1 M, χ n * (n : ℂ) ^ (-s)) - (∑ k ∈ Icc 1 M, χ k) * (M : ℂ) ^ (-s) := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t : ℂ) ^ (-(s + 1)) =
            (∑ j ∈ Icc 1 k, χ j) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(s + 1)) := by
          rw [Nat.cast_succ, ← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith)]
          have hae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
              (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t : ℂ) ^ (-(s + 1)) =
                (∑ j ∈ Icc 1 k, χ j) * (t : ℂ) ^ (-(s + 1)) := by
            have hne_pt : ({(k : ℝ) + 1} : Set ℝ)ᶜ ∈ ae volume :=
              compl_mem_ae_iff.mpr (measure_singleton _)
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae hne_pt] with t ht hneq
            have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hneq
            have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨ht.1.le, hlt⟩
            rw [hfl]
          exact integral_congr_ae hae
        have hpow_int : s * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(s + 1)) =
            (k : ℂ) ^ (-s) - ((k : ℂ) + 1) ^ (-s) := by
          have hF : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
              HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-s)) / s)
                ((t : ℂ) ^ (-(s + 1))) t := by
            intro t ht
            rw [Set.uIcc_of_le (by linarith)] at ht
            have ht_pos : 0 < t := hk_pos.trans_le ht.1
            have hne : -(s + 1) ≠ -1 := fun h ↦ hs0 (by linear_combination -h)
            have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
            convert hd using 1
            ext x
            rw [show -(s + 1) + 1 = -s by ring, div_neg, neg_div]
          have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1))) volume
              (k : ℝ) ((k : ℝ) + 1) := by
            refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
              (Or.inr (hk_pos.trans_le ht.1).ne')).continuousWithinAt
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
          have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
          rw [hcast, Complex.ofReal_natCast]
          field_simp [hs0]
          ring
        have hint1 : IntervalIntegrable
            (fun t : ℝ ↦ (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t : ℂ) ^ (-(s + 1)))
            volume (1 : ℝ) (k : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hk1)).mpr
            (hint.mono_set Set.Ioc_subset_Ioi_self)
        have hint2 : IntervalIntegrable
            (fun t : ℝ ↦ (∑ j ∈ Icc 1 ⌊t⌋₊, χ j) * (t : ℂ) ^ (-(s + 1)))
            volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
            (hint.mono_set fun t ht ↦ by
              have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
              exact lt_of_le_of_lt this ht.1)
        have hassoc : s * ((∑ j ∈ Icc 1 k, χ j) *
            ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(s + 1))) =
            (∑ j ∈ Icc 1 k, χ j) * (s * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(s + 1))) := by
          ring
        have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih hk1,
          hstep, hassoc, hpow_int, hIcc, sum_insert (by simp), sum_insert (by simp)]
        push_cast; ring_nf
  rw [χ.LFunction_eq_mul_integral hχ hs, hsplit, mul_add,
    ← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N), hfin N hN]

/-- Quantitative truncation error bound for nonprincipal `χ.LFunction s` on `0 < s.re`:
`‖χ.LFunction s - ∑_{1 ≤ n ≤ N} χ(n) n^{-s}‖ ≤ q * (1 + ‖s‖ / s.re) * N^{-s.re}`. -/
private lemma norm_LFunction_sub_sum_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s - ∑ n ∈ Icc 1 N, χ n * (n : ℂ) ^ (-s)‖ ≤
      (q : ℝ) * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [LFunction_eq_sum_sub_add_integral hχ hN hs]
  have hrew : ((∑ n ∈ Icc 1 N, χ n * (n : ℂ) ^ (-s)) - (∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s) +
      s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))) -
      ∑ n ∈ Icc 1 N, χ n * (n : ℂ) ^ (-s) =
      -((∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s)) +
      s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
    abel
  rw [hrew]
  have hbd1 : ‖-((∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s))‖ ≤ (q : ℝ) * (N : ℝ) ^ (-s.re) := by
    rw [norm_neg, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos, neg_re]
    exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hχ N)
      (Real.rpow_nonneg hNpos.le _)
  have hbd2 : ‖s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖ ≤
      (q : ℝ) * (‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul]
    have hint : ‖∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖ ≤
        (q : ℝ) / s.re * (N : ℝ) ^ (-s.re) := by
      calc _ ≤ ∫ t in Set.Ioi (N : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
            refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
              (by linarith : -(s.re + 1) < -1) hNpos).const_mul (q : ℝ)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have htpos : 0 < t := hNpos.trans ht
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
            simp only [neg_re, add_re, one_re]
            exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hχ _)
              (Real.rpow_nonneg htpos.le _)
        _ = (q : ℝ) / s.re * (N : ℝ) ^ (-s.re) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hNpos,
              show -(s.re + 1) + 1 = -s.re by ring]
            field_simp [hs.ne']
    calc ‖s‖ * ‖∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * ((q : ℝ) / s.re * (N : ℝ) ^ (-s.re)) :=
          mul_le_mul_of_nonneg_left hint (norm_nonneg _)
      _ = (q : ℝ) * (‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by ring
  calc ‖-((∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s)) +
          s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖-((∑ k ∈ Icc 1 N, χ k) * (N : ℂ) ^ (-s))‖ +
          ‖s * ∫ t in Set.Ioi (N : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_add_le _ _
    _ ≤ (q : ℝ) * (N : ℝ) ^ (-s.re) + (q : ℝ) * (‖s‖ / s.re) * (N : ℝ) ^ (-s.re) :=
        add_le_add hbd1 hbd2
    _ = (q : ℝ) * (1 + ‖s‖ / s.re) * (N : ℝ) ^ (-s.re) := by ring

/-! ### Section 4: Richert Dirichlet-polynomial bound from `HasPrimePowCharSumBound` -/

/-- Shared Richert bound for the truncated Dirichlet polynomial `∑_{1 ≤ n ≤ N_tot} χ(n) n^{-s}`
at `N_tot = ⌈H ^ 3⌉₊`, valid uniformly for every `γ : ℕ` (including `γ = 0`) and primitive `χ`. -/
private lemma norm_sum_dirichlet_richert_le {p γ : ℕ} {χ : DirichletCharacter ℂ (p ^ γ)}
    {c₀ C₀ H : ℝ} {s : ℂ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hH : 16 ≤ H)
    (hσ_lo : (7 / 8 : ℝ) ≤ s.re)
    (hblock : ∀ N M : ℕ,
      Real.exp ((Real.log H) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
      (N : ℝ) ≤ 4 * H ^ 3 → N < M → M ≤ 2 * N →
      ‖∑ n ∈ Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (s.im : ℂ)))‖ ≤
        C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / (Real.log H) ^ 2)) :
    let B : ℝ := max 1 (c₀ ^ (-(1 / 2 : ℝ)))
    let η : ℝ := max 0 (1 - s.re)
    ‖∑ n ∈ Icc 1 ⌈H ^ 3⌉₊, χ n * (n : ℂ) ^ (-s)‖ ≤
      (16 + 10 * C₀) * H ^ (B * η ^ (3 / 2 : ℝ)) * Real.log H := by
  intro B η
  set L : ℝ := Real.log H
  set N_tot : ℕ := ⌈H ^ 3⌉₊
  set N₁ : ℕ := ⌈Real.exp (L ^ (2 / 3 : ℝ))⌉₊
  have hHpos : 0 < H := by linarith
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h1 : Real.exp 2 ≤ 16 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hLpos : 0 < L := by linarith
  have hη_nn : 0 ≤ η := le_max_left _ _
  have hη_ge : 1 - s.re ≤ η := le_max_right _ _
  have hB_ge1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB_gec : c₀ ^ (-(1 / 2 : ℝ)) ≤ B := le_max_right _ _
  have hσ_pos : 0 < s.re := by linarith
  have hH3_ge2H : 2 * H ≤ H ^ 3 := by
    have : H ^ 3 - 2 * H = H * (H ^ 2 - 2) := by ring
    nlinarith
  have hN_tot_ge : H ^ 3 ≤ (N_tot : ℝ) := Nat.le_ceil _
  have hN_tot_le : (N_tot : ℝ) ≤ 2 * H ^ 3 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ 3)
    linarith
  have hN₁_ge : Real.exp (L ^ (2 / 3 : ℝ)) ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN₁_le : (N₁ : ℝ) ≤ 2 * Real.exp (L ^ (2 / 3 : ℝ)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (L ^ (2 / 3 : ℝ))).le
    have h2 : (1 : ℝ) ≤ Real.exp (L ^ (2 / 3 : ℝ)) := Real.one_le_exp (by positivity)
    linarith
  have hN₁_1 : 1 ≤ N₁ := by
    have : (1 : ℝ) ≤ N₁ := (Real.one_le_exp (by positivity)).trans hN₁_ge
    exact_mod_cast this
  have hL23_le : L ^ (2 / 3 : ℝ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hN₁_le_tot : N₁ ≤ N_tot := by
    have h1 : 2 * Real.exp (L ^ (2 / 3 : ℝ)) ≤ H ^ 3 := by
      calc 2 * Real.exp (L ^ (2 / 3 : ℝ)) ≤ 2 * Real.exp L := by gcongr
        _ = 2 * H := by rw [Real.exp_log hHpos]
        _ ≤ H ^ 3 := hH3_ge2H
    have : (N₁ : ℝ) ≤ (N_tot : ℝ) := hN₁_le.trans (h1.trans hN_tot_ge)
    exact_mod_cast this
  -- Part A: prefix `1 ≤ n ≤ N₁`
  have hprefix : ‖∑ n ∈ Icc 1 N₁, χ n * (n : ℂ) ^ (-s)‖ ≤
      16 * H ^ (B * η ^ (3 / 2 : ℝ)) * L := by
    have hN₁_pow : (N₁ : ℝ) ^ η ≤ 2 * Real.exp 1 * H ^ (B * η ^ (3 / 2 : ℝ)) := by
      have hy := mul_le_rpow_three_halves_add_cube
        (x := η * L ^ (2 / 3 : ℝ)) (y := (1 : ℝ)) (by positivity) zero_le_one
      rw [mul_one, one_pow, mul_one, Real.mul_rpow hη_nn (by positivity),
        ← Real.rpow_mul hLpos.le, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hy
      have hexp_le : η * L ^ (2 / 3 : ℝ) ≤ 1 + B * η ^ (3 / 2 : ℝ) * L := by
        have h1 : (2 / 3 : ℝ) * (η ^ (3 / 2 : ℝ) * L) ≤ B * η ^ (3 / 2 : ℝ) * L := by
          have : (0 : ℝ) ≤ η ^ (3 / 2 : ℝ) * L := by positivity
          nlinarith
        linarith
      calc (N₁ : ℝ) ^ η ≤ (2 * Real.exp (L ^ (2 / 3 : ℝ))) ^ η :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN₁_le hη_nn
        _ = (2 : ℝ) ^ η * (Real.exp (L ^ (2 / 3 : ℝ))) ^ η :=
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (η * L ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_mul, mul_comm (L ^ (2 / 3 : ℝ)) η]
            gcongr
            have hη1 : η ≤ 1 := by
              dsimp only [η]; exact max_le (by norm_num) (by linarith)
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hη1).trans_eq (Real.rpow_one _)
        _ ≤ 2 * Real.exp (1 + B * η ^ (3 / 2 : ℝ) * L) := by gcongr
        _ = 2 * Real.exp 1 * Real.exp (B * η ^ (3 / 2 : ℝ) * L) := by
            rw [Real.exp_add]; ring
        _ = 2 * Real.exp 1 * H ^ (B * η ^ (3 / 2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hHpos, mul_comm (B * η ^ (3 / 2 : ℝ)) L]
    have hlogN₁ : Real.log (max (N₁ : ℝ) 1) ≤ L + 1 := by
      rw [max_eq_left (Nat.one_le_cast.mpr hN₁_1)]
      calc Real.log (N₁ : ℝ) ≤ Real.log (2 * Real.exp (L ^ (2 / 3 : ℝ))) :=
            Real.log_le_log (by positivity) hN₁_le
        _ = Real.log 2 + L ^ (2 / 3 : ℝ) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = L + 1 := by ring
    have hterm : ∀ n ∈ Icc 1 N₁, ‖χ n * (n : ℂ) ^ (-s)‖ ≤ (N₁ : ℝ) ^ η * (1 / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      calc ‖χ n‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (1 - s.re) * (1 / (n : ℝ)) := by
            rw [one_mul, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ η * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hη_ge) (by positivity)
        _ ≤ (N₁ : ℝ) ^ η * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr (mem_Icc.mp hn).2) hη_nn)
              (by positivity)
    have hlog_nn : 0 ≤ Real.log (max (N₁ : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
    calc ‖∑ n ∈ Icc 1 N₁, χ n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Icc 1 N₁, ‖χ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 N₁, (N₁ : ℝ) ^ η * (1 / (n : ℝ)) := sum_le_sum hterm
      _ = (N₁ : ℝ) ^ η * ∑ n ∈ Icc 1 N₁, (1 / (n : ℝ)) := by rw [← mul_sum]
      _ ≤ (N₁ : ℝ) ^ η * (1 + Real.log (max (N₁ : ℝ) 1)) := by
            gcongr; exact sum_inv_Icc_le_one_add_log N₁
      _ ≤ (2 * Real.exp 1 * H ^ (B * η ^ (3 / 2 : ℝ))) * (2 * L) :=
            mul_le_mul hN₁_pow (by linarith) (by linarith) (by positivity)
      _ = (4 * Real.exp 1) * (H ^ (B * η ^ (3 / 2 : ℝ)) * L) := by ring
      _ ≤ 16 * (H ^ (B * η ^ (3 / 2 : ℝ)) * L) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
      _ = 16 * H ^ (B * η ^ (3 / 2 : ℝ)) * L := by ring
  -- Part B: dyadic blocks `N₁ < n ≤ N_tot`
  have hdyad_block : ∀ N M : ℕ, N₁ ≤ N → N < M → M ≤ 2 * N → M ≤ N_tot →
      ‖∑ n ∈ Icc (N + 1) M, χ n * (n : ℂ) ^ (-s)‖ ≤ C₀ * H ^ (B * η ^ (3 / 2 : ℝ)) := by
    intro N M hN hNM hM2N hMB
    have hN_ge : Real.exp (L ^ (2 / 3 : ℝ)) ≤ (N : ℝ) := hN₁_ge.trans (Nat.cast_le.mpr hN)
    have hN_le : (N : ℝ) ≤ 4 * H ^ 3 := by
      have h1 : (N : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (hNM.le.trans hMB)
      linarith
    have hN1 : (1 : ℝ) ≤ N := (Real.one_le_exp (by positivity)).trans hN_ge
    have hNpos : (0 : ℝ) < N := by linarith
    have hrew : ∑ n ∈ Icc (N + 1) M, χ n * (n : ℂ) ^ (-s) =
        ∑ n ∈ Icc (N + 1) M,
          (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-(I * (s.im : ℂ)))) := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [cpow_neg_split (by have := (mem_Icc.mp hn).1; omega)]; ring
    rw [hrew]
    have habel := norm_sum_abel_antitone (a := fun n ↦ (n : ℝ) ^ (-s.re))
      (b := fun n ↦ χ n * (n : ℂ) ^ (-(I * (s.im : ℂ)))) hNM
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (mem_Ico.mp hn).1; omega)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith) hσ_pos.le))
      (fun m hm ↦ hblock N m hN_ge hN_le (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hM2N))
    have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hNpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
        (Real.rpow_le_rpow hNpos.le (by exact_mod_cast (by omega : N ≤ N + 1)) hσ_pos.le)
    have hsave : (N : ℝ) ^ η * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2) ≤
        H ^ (B * η ^ (3 / 2 : ℝ)) := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hy := mul_le_young_richert hc₀ hη_nn hlogN_nn hLpos
      have hBmul : c₀ ^ (-(1 / 2 : ℝ)) * η ^ (3 / 2 : ℝ) * L ≤ B * η ^ (3 / 2 : ℝ) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_gec (by positivity)) hLpos.le
      rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hHpos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have heq1 : -c₀ * (Real.log (N : ℝ)) ^ 3 / L ^ 2 =
          -(c₀ * (Real.log (N : ℝ)) ^ 3 / L ^ 2) := by ring
      linarith
    have hpow : (N : ℝ) ^ (-s.re) * (N : ℝ) = (N : ℝ) ^ (1 - s.re) := by
      calc (N : ℝ) ^ (-s.re) * (N : ℝ) = (N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 - s.re) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    calc ‖∑ n ∈ Icc (N + 1) M,
            (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-(I * (s.im : ℂ))))‖
        ≤ ((N + 1 : ℕ) : ℝ) ^ (-s.re) *
            (C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2)) := habel
      _ ≤ (N : ℝ) ^ (-s.re) *
            (C₀ * (N : ℝ) * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2)) := by gcongr
      _ = C₀ * (((N : ℝ) ^ (-s.re) * (N : ℝ)) * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2)) := by
            ring
      _ = C₀ * ((N : ℝ) ^ (1 - s.re) * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2)) := by
            rw [hpow]
      _ ≤ C₀ * ((N : ℝ) ^ η * Real.exp (-c₀ * (Real.log N) ^ 3 / L ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 hη_ge)
                (Real.exp_pos _).le) hC₀.le
      _ ≤ C₀ * H ^ (B * η ^ (3 / 2 : ℝ)) := by gcongr
  have hdyad : ‖∑ n ∈ Icc (N₁ + 1) N_tot, χ n * (n : ℂ) ^ (-s)‖ ≤
      10 * C₀ * H ^ (B * η ^ (3 / 2 : ℝ)) * L := by
    set k : ℕ := ⌈6 * L + 2⌉₊
    have hk_le : (k : ℝ) ≤ 10 * L := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * L + 2)
      linarith
    have hN_tot_pow : N_tot ≤ 2 ^ k * N₁ := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hk_ge : 6 * L + 2 ≤ (k : ℝ) := Nat.le_ceil _
      have h2k : 2 * H ^ 3 ≤ (2 : ℝ) ^ k := by
        have h1 : Real.log (2 * H ^ 3) ≤ (k : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have hlog2_le : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast; nlinarith
        calc 2 * H ^ 3 = Real.exp (Real.log (2 * H ^ 3)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
          _ = (2 : ℝ) ^ k := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      have hcast : (N_tot : ℝ) ≤ ((2 ^ k * N₁ : ℕ) : ℝ) := by
        push_cast; nlinarith [show (1 : ℝ) ≤ N₁ by exact_mod_cast hN₁_1]
      exact_mod_cast hcast
    have hd := norm_sum_dyadic_le (f := fun n ↦ χ n * (n : ℂ) ^ (-s))
      (by positivity : (0 : ℝ) ≤ C₀ * H ^ (B * η ^ (3 / 2 : ℝ)))
      k N₁ N_tot hN₁_1 hN_tot_pow hdyad_block
    calc ‖∑ n ∈ Icc (N₁ + 1) N_tot, χ n * (n : ℂ) ^ (-s)‖
        ≤ (k : ℝ) * (C₀ * H ^ (B * η ^ (3 / 2 : ℝ))) := hd
      _ ≤ (10 * L) * (C₀ * H ^ (B * η ^ (3 / 2 : ℝ))) := by gcongr
      _ = 10 * C₀ * H ^ (B * η ^ (3 / 2 : ℝ)) * L := by ring
  -- Combine prefix and dyadic blocks
  have hsplit : ∑ n ∈ Icc 1 N_tot, χ n * (n : ℂ) ^ (-s) =
      (∑ n ∈ Icc 1 N₁, χ n * (n : ℂ) ^ (-s)) +
        ∑ n ∈ Icc (N₁ + 1) N_tot, χ n * (n : ℂ) ^ (-s) := by
    have hU : Icc 1 N_tot = Icc 1 N₁ ∪ Icc (N₁ + 1) N_tot := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hD : Disjoint (Icc 1 N₁) (Icc (N₁ + 1) N_tot) := by
      rw [disjoint_left]; intro x h1 h2; have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
    rw [hU, sum_union hD]
  rw [hsplit]
  calc ‖(∑ n ∈ Icc 1 N₁, χ n * (n : ℂ) ^ (-s)) +
          ∑ n ∈ Icc (N₁ + 1) N_tot, χ n * (n : ℂ) ^ (-s)‖
      ≤ ‖∑ n ∈ Icc 1 N₁, χ n * (n : ℂ) ^ (-s)‖ +
          ‖∑ n ∈ Icc (N₁ + 1) N_tot, χ n * (n : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ 16 * H ^ (B * η ^ (3 / 2 : ℝ)) * L + 10 * C₀ * H ^ (B * η ^ (3 / 2 : ℝ)) * L :=
        add_le_add hprefix hdyad
    _ = (16 + 10 * C₀) * H ^ (B * η ^ (3 / 2 : ℝ)) * L := by ring

/-! ### Section 5: Main Richert strip bounds -/

/-- **Richert vertical-strip bound for primitive prime-power Dirichlet $L$-functions**:
given `HasPrimePowCharSumBound p`, there exist constants `B > 0`, `C > 0`, `H₁ ≥ 4` (depending
only on `p`) such that for every `γ ≥ 1`, every primitive `χ : DirichletCharacter ℂ (p ^ γ)`,
and every `s : ℂ` with `7 / 8 ≤ s.re ≤ 2` and `H := max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3) ≥ H₁`,
`‖χ.LFunction s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H`. -/
theorem exists_norm_LFunction_le_richert_of_hasPrimePowCharSumBound
    (p : ℕ) (hp : p.Prime) (hsum : HasPrimePowCharSumBound p) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ H₁ : ℝ, 4 ≤ H₁ ∧
      ∀ (γ : ℕ) [NeZero (p ^ γ)] (χ : DirichletCharacter ℂ (p ^ γ)),
        χ.IsPrimitive → 1 ≤ γ →
        ∀ (s : ℂ), let H : ℝ := max ((p ^ γ : ℕ) : ℝ) (|s.im| + 3)
        7 / 8 ≤ s.re → s.re ≤ 2 → H₁ ≤ H →
        ‖χ.LFunction s‖ ≤
          C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
  obtain ⟨c₀, hc₀, C₀, hC₀, H₀, hH₀, hchar⟩ := hsum
  set B : ℝ := max 1 (c₀ ^ (-(1 / 2 : ℝ)))
  set C : ℝ := 20 + 10 * C₀
  set H₁ : ℝ := max H₀ 16
  refine ⟨B, by positivity, C, by positivity, H₁, by linarith [le_max_right H₀ 16], ?_⟩
  intro γ _ χ hχ hγ s H hσ_lo hσ_hi hH
  have hH_H₀ : H₀ ≤ H := (le_max_left H₀ 16).trans hH
  have hH16 : 16 ≤ H := (le_max_right H₀ 16).trans hH
  have hHpos : 0 < H := by linarith
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hcond : χ.conductor = 1 := by rw [h1]; exact conductor_one
    have hpg : p ^ γ = 1 := by rw [← hχ, hcond]
    have : 2 ≤ p ^ γ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  set N_tot : ℕ := ⌈H ^ 3⌉₊
  have hH3_ge1 : (1 : ℝ) ≤ H ^ 3 := one_le_pow₀ (by linarith)
  have hN_tot_ge : H ^ 3 ≤ (N_tot : ℝ) := Nat.le_ceil _
  have hN_tot_1r : (1 : ℝ) ≤ (N_tot : ℝ) := hH3_ge1.trans hN_tot_ge
  have hN_tot_1 : 1 ≤ N_tot := by exact_mod_cast hN_tot_1r
  have htail : ‖χ.LFunction s - ∑ n ∈ Icc 1 N_tot, χ n * (n : ℂ) ^ (-s)‖ ≤ 4 := by
    have h1 := norm_LFunction_sub_sum_le hχ_ne1 hN_tot_1 (by linarith : 0 < s.re)
    have hq_le : ((p ^ γ : ℕ) : ℝ) ≤ H := le_max_left _ _
    have hs_norm : ‖s‖ ≤ H := by
      have htri := Complex.norm_le_abs_re_add_abs_im s
      have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hσ_hi⟩
      have him : |s.im| + 3 ≤ H := le_max_right _ _
      linarith
    have hfac : 1 + ‖s‖ / s.re ≤ 2 * H := by
      have hdiv : ‖s‖ / s.re ≤ H / (7 / 8 : ℝ) :=
        div_le_div₀ (by linarith) hs_norm (by norm_num) hσ_lo
      linarith
    have hNpow : (N_tot : ℝ) ^ (-s.re) ≤ H ^ (-(21 / 8 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hHpos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hHpos _) ?_
      calc H ^ (21 / 8 : ℝ) = (H ^ 3) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_natCast H 3, ← Real.rpow_mul hHpos.le]; norm_num
        _ ≤ (N_tot : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hN_tot_ge (by norm_num)
        _ ≤ (N_tot : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hN_tot_1r hσ_lo
    calc ‖χ.LFunction s - ∑ n ∈ Icc 1 N_tot, χ n * (n : ℂ) ^ (-s)‖
        ≤ ((p ^ γ : ℕ) : ℝ) * (1 + ‖s‖ / s.re) * (N_tot : ℝ) ^ (-s.re) := h1
      _ ≤ H * (2 * H) * H ^ (-(21 / 8 : ℝ)) := by gcongr
      _ = 2 * H ^ (-(5 / 8 : ℝ)) := by
            have : H * (2 * H) = 2 * H ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
            rw [this, mul_assoc, ← Real.rpow_add hHpos]; norm_num
      _ ≤ 2 * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      _ ≤ 4 := by norm_num
  have hmain := norm_sum_dirichlet_richert_le hc₀ hC₀ hH16 hσ_lo
    (fun N M hN_lo hN_hi hNM hM2N ↦ hchar γ χ hχ s.im hH_H₀ N M hN_lo hN_hi hNM hM2N)
  have hpow_ge1 : (1 : ℝ) ≤ H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hL_ge1 : (1 : ℝ) ≤ Real.log H := by
    have : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) this
  have h4_le : (4 : ℝ) ≤ 4 * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
    nlinarith
  have htri := norm_add_le (χ.LFunction s - ∑ n ∈ Icc 1 N_tot, χ n * (n : ℂ) ^ (-s))
    (∑ n ∈ Icc 1 N_tot, χ n * (n : ℂ) ^ (-s))
  rw [sub_add_cancel] at htri
  dsimp only [C]
  linarith

/-- **Richert vertical-strip bound for `riemannZeta`**:
given `HasPrimePowCharSumBound p` (whose `γ = 0` case bounds pure zeta exponential sums),
there exist constants `B > 0`, `C > 0`, `H₁ ≥ 4` (depending only on `p`) such that for every
`s : ℂ` with `7 / 8 ≤ s.re ≤ 2`, `1 ≤ |s.im|`, and `H := |s.im| + 3 ≥ H₁`,
`‖riemannZeta s‖ ≤ C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H`. -/
theorem exists_norm_riemannZeta_le_richert_of_hasPrimePowCharSumBound
    (p : ℕ) (hsum : HasPrimePowCharSumBound p) :
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ H₁ : ℝ, 4 ≤ H₁ ∧
      ∀ (s : ℂ), let H : ℝ := |s.im| + 3
      7 / 8 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → H₁ ≤ H →
      ‖riemannZeta s‖ ≤
        C * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
  obtain ⟨c₀, hc₀, C₀, hC₀, H₀, hH₀, hchar⟩ := hsum
  set B : ℝ := max 1 (c₀ ^ (-(1 / 2 : ℝ)))
  set C : ℝ := 20 + 10 * C₀
  set H₁ : ℝ := max H₀ 16
  refine ⟨B, by positivity, C, by positivity, H₁, by linarith [le_max_right H₀ 16], ?_⟩
  intro s H hσ_lo hσ_hi him1 hH
  have hH_H₀ : H₀ ≤ H := (le_max_left H₀ 16).trans hH
  have hH16 : 16 ≤ H := (le_max_right H₀ 16).trans hH
  have hHpos : 0 < H := by linarith
  set N_tot : ℕ := ⌈H ^ 3⌉₊
  have hH3_ge1 : (1 : ℝ) ≤ H ^ 3 := one_le_pow₀ (by linarith)
  have hN_tot_ge : H ^ 3 ≤ (N_tot : ℝ) := Nat.le_ceil _
  have hN_tot_le : (N_tot : ℝ) ≤ 2 * H ^ 3 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ 3)
    linarith
  have hN_tot_1r : (1 : ℝ) ≤ (N_tot : ℝ) := hH3_ge1.trans hN_tot_ge
  have hN_tot_1 : 1 ≤ N_tot := by exact_mod_cast hN_tot_1r
  have htail : ‖riemannZeta s - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s)‖ ≤ 4 := by
    have h1 := RiemannZeta.norm_riemannZeta_sub_sum_le hN_tot_1 (by linarith : 0 < s.re)
      (by intro h0; rw [h0, abs_zero] at him1; linarith)
    have ht1 : (N_tot : ℝ) ^ (1 - s.re) / |s.im| ≤ 2 := by
      have him_ge : H / 4 ≤ |s.im| := by dsimp only [H]; linarith
      have hpow : (N_tot : ℝ) ^ (1 - s.re) ≤ 2 * H ^ (3 / 8 : ℝ) := by
        calc (N_tot : ℝ) ^ (1 - s.re) ≤ (N_tot : ℝ) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN_tot_1r (by linarith)
          _ ≤ (2 * H ^ 3) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hN_tot_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 8 : ℝ) * H ^ (3 / 8 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast H 3,
                ← Real.rpow_mul hHpos.le]; norm_num
          _ ≤ 2 * H ^ (3 / 8 : ℝ) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one _)
      have hH38 : H ^ (3 / 8 : ℝ) ≤ H / 4 := by
        have h16 : (4 : ℝ) ≤ H ^ (5 / 8 : ℝ) := by
          have : (4 : ℝ) ≤ (16 : ℝ) ^ (5 / 8 : ℝ) := by
            have h16eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
            rw [h16eq, ← Real.rpow_mul (by norm_num),
              show (4 : ℝ) * (5 / 8 : ℝ) = 5 / 2 by norm_num]
            have h2sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h2sq]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          exact this.trans (Real.rpow_le_rpow (by norm_num) hH16 (by norm_num))
        have hprod : 4 * H ^ (3 / 8 : ℝ) ≤ H := by
          calc 4 * H ^ (3 / 8 : ℝ) ≤ H ^ (5 / 8 : ℝ) * H ^ (3 / 8 : ℝ) := by gcongr
            _ = H ^ (1 : ℝ) := by rw [← Real.rpow_add hHpos]; norm_num
            _ = H := Real.rpow_one H
        linarith
      calc (N_tot : ℝ) ^ (1 - s.re) / |s.im|
          ≤ (2 * (H / 4)) / (H / 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) him_ge
        _ = 2 := by field_simp [hHpos.ne']
    have ht2 : ‖s‖ / s.re * (N_tot : ℝ) ^ (-s.re) ≤ 2 := by
      have hs_norm : ‖s‖ ≤ H := by
        have htri := Complex.norm_le_abs_re_add_abs_im s
        have hre : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hσ_hi⟩
        dsimp only [H]; linarith
      have hNpow : (N_tot : ℝ) ^ (-s.re) ≤ H ^ (-(21 / 8 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hHpos.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos hHpos _) ?_
        calc H ^ (21 / 8 : ℝ) = (H ^ 3) ^ (7 / 8 : ℝ) := by
              rw [← Real.rpow_natCast H 3, ← Real.rpow_mul hHpos.le]; norm_num
          _ ≤ (N_tot : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hN_tot_ge (by norm_num)
          _ ≤ (N_tot : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hN_tot_1r hσ_lo
      have hdiv : ‖s‖ / s.re ≤ 2 * H := by
        have : ‖s‖ / s.re ≤ H / (7 / 8 : ℝ) :=
          div_le_div₀ (by linarith) hs_norm (by norm_num) hσ_lo
        linarith
      have hHmul : H * H ^ (-(21 / 8 : ℝ)) = H ^ (-(13 / 8 : ℝ)) := by
        calc H * H ^ (-(21 / 8 : ℝ)) = H ^ (1 : ℝ) * H ^ (-(21 / 8 : ℝ)) := by rw [Real.rpow_one]
          _ = H ^ (-(13 / 8 : ℝ)) := by rw [← Real.rpow_add hHpos]; norm_num
      calc ‖s‖ / s.re * (N_tot : ℝ) ^ (-s.re)
          ≤ (2 * H) * H ^ (-(21 / 8 : ℝ)) := by gcongr
        _ = 2 * (H * H ^ (-(21 / 8 : ℝ))) := by ring
        _ = 2 * H ^ (-(13 / 8 : ℝ)) := by rw [hHmul]
        _ ≤ 2 * 1 := by
              gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        _ = 2 := mul_one 2
    linarith
  have hχ1 : (1 : DirichletCharacter ℂ (p ^ 0)).IsPrimitive := by
    rw [isPrimitive_def, conductor_one, pow_zero]
  have hH_eq : max ((p ^ 0 : ℕ) : ℝ) (|s.im| + 3) = H := by
    dsimp only [H]; rw [pow_zero, Nat.cast_one]; exact max_eq_right (by linarith [abs_nonneg s.im])
  have hmain := norm_sum_dirichlet_richert_le (χ := (1 : DirichletCharacter ℂ (p ^ 0)))
    hc₀ hC₀ hH16 hσ_lo (fun N M hN_lo hN_hi hNM hM2N ↦ by
      have h0 := hchar 0 (1 : DirichletCharacter ℂ (p ^ 0)) hχ1 s.im
        (by rwa [hH_eq]) N M (by rwa [hH_eq]) (by rwa [hH_eq]) hNM hM2N
      rwa [hH_eq] at h0)
  have hsum_eq : ∑ n ∈ Icc 1 N_tot, (1 : DirichletCharacter ℂ (p ^ 0)) n * (n : ℂ) ^ (-s) =
      ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s) := by
    refine sum_congr rfl fun n _ ↦ ?_
    have hone : (1 : DirichletCharacter ℂ (p ^ 0)) n = 1 := by
      have hunit : IsUnit ((n : ZMod (p ^ 0))) := by
        rw [pow_zero]; exact isUnit_of_subsingleton _
      exact MulChar.one_apply hunit
    rw [hone, one_mul]
  rw [hsum_eq] at hmain
  have hpow_ge1 : (1 : ℝ) ≤ H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hL_ge1 : (1 : ℝ) ≤ Real.log H := by
    have : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) this
  have h4_le : (4 : ℝ) ≤ 4 * H ^ (B * (max 0 (1 - s.re)) ^ (3 / 2 : ℝ)) * Real.log H := by
    nlinarith
  have htri := norm_add_le (riemannZeta s - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s))
    (∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s))
  rw [sub_add_cancel] at htri
  dsimp only [C]
  linarith

end DirichletCharacter
