/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.SmoothNumbers.Rankin

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SmoothNumbers.Basic
import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.NumberTheory.SmoothNumbers.MaxPrimeFac
import TauCeti.NumberTheory.SmoothNumbers.Rankin

/-!
# Weighted Lattice Simplices and Ennola's Smooth-Number Asymptotic

This module formalizes finite nonnegative integer lattice simplices, the two-sided Pólya–Ennola
lattice-simplex volume bounds, Ennola's smooth-number main term, and Ennola's uniform asymptotic
formula for $y$-smooth positive integers up to $x$ in the small-prime regime
$2 \le y \le (\log x)^{1 / 2}$. All results in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* the finite weighted nonnegative integer lattice simplex `Nat.weightedSimplex w T`
  ($\Delta_{\mathbb{N}}(w, T) = \{a \in \mathbb{N}^r : \sum_i a_i w_i \le T\}$ for $T \ge 0$ and
  $w_i > 0$), its coordinate-free membership equivalence, low-dimensional closed forms at
  $r = 0, 1$, and a concrete two-dimensional benchmark at $w = (2, 3)$, $T = 6$;
* the two-sided Pólya–Ennola volume bounds
  `Nat.div_factorial_mul_prod_le_card_weightedSimplex` and
  `Nat.card_weightedSimplex_le_add_sum_pow_div`, proved by one-dimensional fiber slicing over
  `Fin.cons` / `Fin.tail` and elementary polynomial telescoping;
* Ennola's smooth-number main term `Nat.ennolaMainTerm x y`, its equivalence with the prime-log
  simplex volume $(\log x)^{\pi(\lfloor y \rfloor_+)} / (\pi(\lfloor y \rfloor_+)! \prod_{p \le y}
  \log p)$, the prime-valuation lattice-simplex cardinality identity
  `Nat.card_smoothUpToReal_eq_card_weightedSimplex`, and global two-sided bounds on
  $|\mathcal{S}(x, y)|$ valid for all $x > 1$ and $y \ge 0$;
* Ennola's quantitative asymptotic (`Nat.abs_card_smoothUpToReal_sub_ennolaMainTerm_le`,
  `Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le`, and
  `Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le_of_le_sqrt`), derived unconditionally
  from Chebyshev's elementary bound `Chebyshev.theta_le_log4_mul_x`.

## Main definitions

- `Nat.weightedSimplex`: finite weighted nonnegative integer lattice simplex
  $\Delta_{\mathbb{N}}(w, T) \subset \mathbb{N}^r$.
- `Nat.ennolaMainTerm`: Ennola's smooth-number main term $M_{\mathrm{Enn}}(x, y)$.

## Main results

- `Nat.mem_weightedSimplex_iff`, `Nat.weightedSimplex_of_neg`, `Nat.card_weightedSimplex_zero`,
  `Nat.card_weightedSimplex_one`, `Nat.card_weightedSimplex_two_three_six`: membership
  characterization and low-dimensional lattice-point counts.
- `Nat.div_factorial_mul_prod_le_card_weightedSimplex`,
  `Nat.card_weightedSimplex_le_add_sum_pow_div`: two-sided Pólya–Ennola lattice-simplex volume
  bounds.
- `Nat.ennolaMainTerm_eq_div_factorial_mul_prod_primesLE`,
  `Nat.card_smoothUpToReal_eq_card_weightedSimplex`,
  `Nat.ennolaMainTerm_le_card_smoothUpToReal`, `Nat.card_smoothUpToReal_le_ennolaMainTerm_mul`,
  `Nat.ennolaMainTerm_pos`, `Nat.ennolaMainTerm_nonneg`: prime-valuation simplex bijection,
  positivity, and global smooth-counting sandwich.
- `Nat.abs_card_smoothUpToReal_sub_ennolaMainTerm_le`,
  `Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le`,
  `Nat.exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le_of_le_sqrt`: Ennola's 1969 uniform
  smooth-number asymptotic on $2 \le y \le (\log x)^{1 / 2}$.

## References

- V. Ennola, *On numbers with small prime divisors*, Ann. Acad. Sci. Fenn. Ser. A I **440** (1969),
  1–16, `doi:10.5186/aasfm.1969.440`.
- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux **5** (1993), no. 2, 411–484, `doi:10.5802/jtnb.101`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. **163**, Amer. Math. Soc., 2015, `doi:10.1090/gsm/163`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Stud. Adv. Math. **97**, Cambridge Univ. Press, 2006,
  `doi:10.1017/cbo9780511618314`.
* C. L. Stewart, *On sequences of integers with small prime factors*, arXiv:2308.02444 (2023)
  (source licensed under CC BY 4.0).

## Tags

smooth numbers, weighted lattice simplex, Pólya–Ennola bounds, Ennola asymptotic
-/

public section

namespace Nat

/-! ### Weighted Nonnegative Integer Lattice Simplices -/

section WeightedSimplex

/-- The finite weighted nonnegative integer lattice simplex
$\Delta_{\mathbb{N}}(w, T) = \{a \in \mathbb{N}^r : \sum_{i = 0}^{r - 1} a_i w_i \le T\}$ for
$T \ge 0$ and strictly positive weights $w_i > 0$, and $\emptyset$ outside that domain. -/
@[expose] noncomputable def weightedSimplex {r : ℕ} (w : Fin r → ℝ) (T : ℝ) :
    Finset (Fin r → ℕ) :=
  if 0 ≤ T ∧ ∀ i, 0 < w i then
    (Fintype.piFinset fun i ↦ Finset.range (⌊T / w i⌋₊ + 1)).filter
      fun a ↦ ∑ i, (a i : ℝ) * w i ≤ T
  else ∅

/-- Explicit definition of `Nat.weightedSimplex`. -/
theorem weightedSimplex_def {r : ℕ} (w : Fin r → ℝ) (T : ℝ) :
    weightedSimplex w T =
      if 0 ≤ T ∧ ∀ i, 0 < w i then
        (Fintype.piFinset fun i ↦ Finset.range (⌊T / w i⌋₊ + 1)).filter
          fun a ↦ ∑ i, (a i : ℝ) * w i ≤ T
      else ∅ :=
  rfl

/-- For strictly positive weights `w` and nonnegative threshold `0 ≤ T`, a tuple `a : Fin r → ℕ`
belongs to `Nat.weightedSimplex w T` if and only if `∑ i, (a i : ℝ) * w i ≤ T`. -/
@[simp, grind =]
theorem mem_weightedSimplex_iff {r : ℕ} {w : Fin r → ℝ} {T : ℝ}
    (hw : ∀ i, 0 < w i) (hT : 0 ≤ T) {a : Fin r → ℕ} :
    a ∈ weightedSimplex w T ↔ ∑ i, (a i : ℝ) * w i ≤ T := by
  rw [weightedSimplex_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hT, hw⟩ hnot,
    Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg hT (hw i).le),
    le_div_iff₀ (hw i)]
  have hle : (a i : ℝ) * w i ≤ ∑ j, (a j : ℝ) * w j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg (a j)) (hw j).le)
      (Finset.mem_univ i)
  exact hle.trans hsum

/-- When `T < 0`, the weighted lattice simplex `Nat.weightedSimplex w T` is empty. -/
@[simp]
theorem weightedSimplex_of_neg {r : ℕ} (w : Fin r → ℝ) {T : ℝ} (hT : T < 0) :
    weightedSimplex w T = ∅ := by
  have hcond : ¬ (0 ≤ T ∧ ∀ i, 0 < w i) := fun h ↦ by linarith [h.1]
  rw [weightedSimplex_def]
  simp only [hcond, ↓reduceIte]

/-- In dimension `r = 0`, for every `0 ≤ T`, `Nat.weightedSimplex w T` consists of the unique
empty tuple and has cardinality `1`. -/
@[simp]
theorem card_weightedSimplex_zero (w : Fin 0 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (weightedSimplex w T).card = 1 := by
  have hw : ∀ i : Fin 0, 0 < w i := fun i ↦ Fin.elim0 i
  have huniv : weightedSimplex w T = Finset.univ := by
    ext a
    rw [mem_weightedSimplex_iff hw hT]
    exact ⟨fun _ ↦ Finset.mem_univ a, fun _ ↦ by simp [hT]⟩
  rw [huniv, Finset.card_univ]
  exact Fintype.card_unique

private lemma mul_le_of_mem_range_floor_div {T w₀ : ℝ} (hw₀ : 0 < w₀) (hT : 0 ≤ T)
    {k : ℕ} (hk : k ∈ Finset.range (⌊T / w₀⌋₊ + 1)) :
    (k : ℝ) * w₀ ≤ T :=
  (le_div_iff₀ hw₀).mp
    ((Nat.le_floor_iff (div_nonneg hT hw₀.le)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private lemma card_weightedSimplex_succ {r : ℕ} {w : Fin (r + 1) → ℝ} {T : ℝ}
    (hw : ∀ i, 0 < w i) (hT : 0 ≤ T) :
    (weightedSimplex w T).card =
      ∑ k ∈ Finset.range (⌊T / w 0⌋₊ + 1),
        (weightedSimplex (Fin.tail w) (T - (k : ℝ) * w 0)).card := by
  set N := ⌊T / w 0⌋₊
  have hw_tail : ∀ i : Fin r, 0 < Fin.tail w i := fun i ↦ hw i.succ
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun a _ ↦ (⟨a 0, Fin.tail a⟩ : Σ _ : ℕ, Fin r → ℕ))
    (fun p _ ↦ Fin.cons p.1 p.2) (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun a _ ↦ Fin.cons_self_tail a) (fun ⟨k, b⟩ _ ↦ by simp)
  · have hsum := (mem_weightedSimplex_iff hw hT).mp ha
    rw [Fin.sum_univ_succ] at hsum
    have htail_nn : 0 ≤ ∑ i : Fin r, (a i.succ : ℝ) * w i.succ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw i.succ).le
    have ha0_mul : (a 0 : ℝ) * w 0 ≤ T := by linarith
    have ha0_le : a 0 ≤ N :=
      (Nat.le_floor_iff (div_nonneg hT (hw 0).le)).mpr ((le_div_iff₀ (hw 0)).mpr ha0_mul)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha0_le), ?_⟩
    dsimp only
    rw [mem_weightedSimplex_iff hw_tail (by linarith)]
    dsimp only [Fin.tail]
    linarith
  · rcases Finset.mem_sigma.mp hp with ⟨hk, hb⟩
    have hk_mul : (p.1 : ℝ) * w 0 ≤ T := mul_le_of_mem_range_floor_div (hw 0) hT hk
    have hb_sum := (mem_weightedSimplex_iff hw_tail (by linarith)).mp hb
    rw [mem_weightedSimplex_iff hw hT, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    dsimp only [Fin.tail] at hb_sum
    linarith

/-- In dimension `r = 1`, for `0 < w 0` and `0 ≤ T`, the weighted lattice simplex
`Nat.weightedSimplex w T` has cardinality `⌊T / w 0⌋₊ + 1`. -/
theorem card_weightedSimplex_one {w : Fin 1 → ℝ} {T : ℝ} (hw : 0 < w 0) (hT : 0 ≤ T) :
    (weightedSimplex w T).card = ⌊T / w 0⌋₊ + 1 := by
  have hw_all : ∀ i : Fin 1, 0 < w i := fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hw
  rw [card_weightedSimplex_succ hw_all hT]
  have hterm : ∀ k ∈ Finset.range (⌊T / w 0⌋₊ + 1),
      (weightedSimplex (Fin.tail w) (T - (k : ℝ) * w 0)).card = 1 := fun k hk ↦
    card_weightedSimplex_zero (Fin.tail w) (sub_nonneg.mpr (mul_le_of_mem_range_floor_div hw hT hk))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Concrete two-dimensional benchmark (`r = 2`): the simplex
$\{(a_0, a_1) \in \mathbb{N}^2 : 2 a_0 + 3 a_1 \le 6\}$ contains exactly `7` lattice points. -/
theorem card_weightedSimplex_two_three_six :
    (weightedSimplex ![2, 3] 6).card = 7 := by
  have hw : ∀ i : Fin 2, (0 : ℝ) < (![2, 3] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  rw [card_weightedSimplex_succ hw (by norm_num)]
  have hfl : ⌊(6 : ℝ) / (![2, 3] : Fin 2 → ℝ) 0⌋₊ = 3 := by
    rw [Matrix.cons_val_zero]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [hfl]
  have htail : ∀ k ∈ Finset.range 4,
      (weightedSimplex (Fin.tail (![2, 3] : Fin 2 → ℝ))
        (6 - (k : ℝ) * (![2, 3] : Fin 2 → ℝ) 0)).card =
        ⌊(6 - (k : ℝ) * 2) / 3⌋₊ + 1 := by
    intro k hk
    have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa using card_weightedSimplex_one
      (w := Fin.tail (![2, 3] : Fin 2 → ℝ)) (T := 6 - (k : ℝ) * 2)
      (by norm_num) (by linarith)
  rw [Finset.sum_congr rfl htail]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hf0 : ⌊(6 - ((0 : ℕ) : ℝ) * 2) / 3⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hf1 : ⌊(6 - ((1 : ℕ) : ℝ) * 2) / 3⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hf2 : ⌊(6 - ((2 : ℕ) : ℝ) * 2) / 3⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  have hf3 : ⌊(6 - ((3 : ℕ) : ℝ) * 2) / 3⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  rw [hf0, hf1, hf2, hf3]

end WeightedSimplex

/-! ### Two-Sided Pólya–Ennola Lattice-Simplex Volume Bounds -/

section PolyaEnnolaSimplexBounds

private lemma mul_sub_pow_le_pow_sub_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (r : ℕ) :
    (((r + 1 : ℕ) : ℝ) * (a - b)) * b ^ r ≤ a ^ (r + 1) - b ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hpow : b ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ hb hba (m + 1)
    have hmul1 : b * ((((m + 1 : ℕ) : ℝ) * (a - b)) * b ^ m) ≤
        b * (a ^ (m + 1) - b ^ (m + 1)) := mul_le_mul_of_nonneg_left ih hb
    have hmul2 : (a - b) * b ^ (m + 1) ≤ (a - b) * a ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hba)
    have hid : a ^ (m + 2) - b ^ (m + 2) =
        b * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * a ^ (m + 1) := by ring
    push_cast at hmul1 ⊢
    linarith [show (((m : ℝ) + 1 + 1) * (a - b)) * b ^ (m + 1) =
      b * (((m : ℝ) + 1) * (a - b) * b ^ m) + (a - b) * b ^ (m + 1) by ring]

private lemma pow_sub_pow_le_mul_sub_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (r : ℕ) :
    a ^ (r + 1) - b ^ (r + 1) ≤ (((r + 1 : ℕ) : ℝ) * (a - b)) * a ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have ha : 0 ≤ a := hb.trans hba
    have hpow : b ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ hb hba (m + 1)
    have hmul1 : a * (a ^ (m + 1) - b ^ (m + 1)) ≤
        a * ((((m + 1 : ℕ) : ℝ) * (a - b)) * a ^ m) := mul_le_mul_of_nonneg_left ih ha
    have hmul2 : (a - b) * b ^ (m + 1) ≤ (a - b) * a ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hba)
    have hid : a ^ (m + 2) - b ^ (m + 2) =
        a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by ring
    push_cast at hmul1 ⊢
    linarith [show (((m : ℝ) + 1 + 1) * (a - b)) * a ^ (m + 1) =
      a * (((m : ℝ) + 1) * (a - b) * a ^ m) + (a - b) * a ^ (m + 1) by ring]

private lemma pow_succ_le_mul_sum_sub_pow {s : ℝ} (hs : 0 ≤ s) (r : ℕ) :
    s ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (s - (k : ℝ)) ^ r := by
  set N := ⌊s⌋₊
  have hNs : (N : ℝ) ≤ s := Nat.floor_le hs
  have hsN : s < (N : ℝ) + 1 := Nat.lt_floor_add_one s
  let f : ℕ → ℝ := fun k ↦ (s - (k : ℝ)) ^ (r + 1)
  have htel : s ^ (r + 1) - (s - (N : ℝ)) ^ (r + 1) =
      ∑ k ∈ Finset.range N, (f k - f (k + 1)) := by
    simpa [f] using (Finset.sum_range_sub' f N).symm
  have hstep : ∑ k ∈ Finset.range N, (f k - f (k + 1)) ≤
      ∑ k ∈ Finset.range N, ((r + 1 : ℕ) : ℝ) * (s - (k : ℝ)) ^ r := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hb : 0 ≤ s - ((k + 1 : ℕ) : ℝ) := by linarith
    have hba : s - ((k + 1 : ℕ) : ℝ) ≤ s - (k : ℝ) := by push_cast; linarith
    have hd := pow_sub_pow_le_mul_sub_pow hb hba r
    have hsub : (s - (k : ℝ)) - (s - ((k + 1 : ℕ) : ℝ)) = 1 := by push_cast; ring
    simpa only [f, hsub, mul_one] using hd
  have hlast : (s - (N : ℝ)) ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * (s - (N : ℝ)) ^ r := by
    rw [_root_.pow_succ']
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) r)
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    linarith
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  linarith

private lemma mul_sum_sub_pow_le_add_one_pow_succ {u : ℝ} {N : ℕ} (hNu : (N : ℝ) ≤ u) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), (u - (k : ℝ)) ^ r ≤ (u + 1) ^ (r + 1) := by
  let g : ℕ → ℝ := fun k ↦ (u + 1 - (k : ℝ)) ^ (r + 1)
  have htel : ∑ k ∈ Finset.range (N + 1), (g k - g (k + 1)) =
      (u + 1) ^ (r + 1) - (u - (N : ℝ)) ^ (r + 1) := by
    rw [Finset.sum_range_sub' g (N + 1)]
    dsimp [g]
    push_cast
    ring_nf
  have hstep : ∑ k ∈ Finset.range (N + 1), ((r + 1 : ℕ) : ℝ) * (u - (k : ℝ)) ^ r ≤
      ∑ k ∈ Finset.range (N + 1), (g k - g (k + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : (k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hb : 0 ≤ u - (k : ℝ) := by linarith
    have hba : u - (k : ℝ) ≤ u + 1 - (k : ℝ) := by linarith
    have hd := mul_sub_pow_le_pow_sub_pow hb hba r
    have hsub : (u + 1 - (k : ℝ)) - (u - (k : ℝ)) = 1 := by ring
    have hg1 : g (k + 1) = (u - (k : ℝ)) ^ (r + 1) := by dsimp [g]; push_cast; ring_nf
    simpa only [g, hg1, hsub, mul_one] using hd
  have hrem : 0 ≤ (u - (N : ℝ)) ^ (r + 1) := pow_nonneg (by linarith) (r + 1)
  rw [Finset.mul_sum]
  linarith

/-- **Pólya–Ennola simplex volume lower bound**: for strictly positive weights `w : Fin r → ℝ` and
`0 ≤ T`,
$\frac{T^r}{r! \prod_i w_i} \le |\Delta_{\mathbb{N}}(w, T)|$. -/
theorem div_factorial_mul_prod_le_card_weightedSimplex
    {r : ℕ} {w : Fin r → ℝ} {T : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 ≤ T) :
    T ^ r / ((r.factorial : ℝ) * ∏ i, w i) ≤ (weightedSimplex w T).card := by
  induction r generalizing T with
  | zero =>
    simp [card_weightedSimplex_zero w hT]
  | succ r ih =>
    have hw_tail : ∀ i : Fin r, 0 < Fin.tail w i := fun i ↦ hw i.succ
    have hD_pos : 0 < (r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Finset.prod_pos fun i _ ↦ hw_tail i)
    have hw0 : 0 < w 0 := hw 0
    set s := T / w 0
    have hs : 0 ≤ s := div_nonneg hT hw0.le
    -- Step 1: Slice along the first coordinate and apply the induction hypothesis to each fiber.
    rw [card_weightedSimplex_succ hw hT, Nat.cast_sum]
    have hsum_ge :
        (w 0 ^ r / ((r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i)) *
          ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (s - (k : ℝ)) ^ r ≤
        ∑ k ∈ Finset.range (⌊s⌋₊ + 1),
          ((weightedSimplex (Fin.tail w) (T - (k : ℝ) * w 0)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mul : (k : ℝ) * w 0 ≤ T := mul_le_of_mem_range_floor_div hw0 hT hk
      have hfib := ih hw_tail (by linarith : 0 ≤ T - (k : ℝ) * w 0)
      have hrew : T - (k : ℝ) * w 0 = w 0 * (s - (k : ℝ)) := by
        dsimp [s]; field_simp [hw0.ne']
      refine le_trans ?_ hfib
      rw [hrew, mul_pow, mul_div_right_comm]
    -- Step 2: Bound the 1D Riemann sum from below by `s ^ (r + 1) / (r + 1)` and reassemble.
    have h1d_div : s ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (s - (k : ℝ)) ^ r :=
      (div_le_iff₀' (by positivity)).mpr (pow_succ_le_mul_sum_sub_pow hs r)
    have hlhs_eq : T ^ (r + 1) / (((r + 1).factorial : ℝ) * ∏ i : Fin (r + 1), w i) =
        (w 0 ^ r / ((r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i)) *
          (s ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) := by
      have hT_eq : T = w 0 * s := (mul_div_cancel₀ T hw0.ne').symm
      rw [Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]
      simp only [Fin.tail]
      rw [hT_eq, mul_pow, _root_.pow_succ]
      field_simp [hw0.ne', hD_pos.ne']
    rw [hlhs_eq]
    exact (mul_le_mul_of_nonneg_left h1d_div (div_nonneg (pow_nonneg hw0.le r) hD_pos.le)).trans
      hsum_ge

/-- **Pólya–Ennola simplex volume upper bound**: for strictly positive weights `w : Fin r → ℝ` and
`0 ≤ T`,
$|\Delta_{\mathbb{N}}(w, T)| \le \frac{(T + \sum_i w_i)^r}{r! \prod_i w_i}$. -/
theorem card_weightedSimplex_le_add_sum_pow_div
    {r : ℕ} {w : Fin r → ℝ} {T : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 ≤ T) :
    ((weightedSimplex w T).card : ℝ) ≤
      (T + ∑ i, w i) ^ r / ((r.factorial : ℝ) * ∏ i, w i) := by
  induction r generalizing T with
  | zero =>
    simp [card_weightedSimplex_zero w hT]
  | succ r ih =>
    have hw_tail : ∀ i : Fin r, 0 < Fin.tail w i := fun i ↦ hw i.succ
    have hD_pos : 0 < (r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Finset.prod_pos fun i _ ↦ hw_tail i)
    have hw0 : 0 < w 0 := hw 0
    set W' := ∑ i : Fin r, Fin.tail w i
    have hW'_nn : 0 ≤ W' := Finset.sum_nonneg fun i _ ↦ (hw_tail i).le
    set s := T / w 0
    have hs : 0 ≤ s := div_nonneg hT hw0.le
    set u := (T + W') / w 0
    have hNu : (⌊s⌋₊ : ℝ) ≤ u :=
      (Nat.floor_le hs).trans (div_le_div_of_nonneg_right (by linarith) hw0.le)
    -- Step 1: Slice along the first coordinate and apply the induction hypothesis to each fiber.
    rw [card_weightedSimplex_succ hw hT, Nat.cast_sum]
    have hsum_le :
        ∑ k ∈ Finset.range (⌊s⌋₊ + 1),
          ((weightedSimplex (Fin.tail w) (T - (k : ℝ) * w 0)).card : ℝ) ≤
        (w 0 ^ r / ((r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i)) *
          ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (u - (k : ℝ)) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mul : (k : ℝ) * w 0 ≤ T := mul_le_of_mem_range_floor_div hw0 hT hk
      have hfib := ih hw_tail (by linarith : 0 ≤ T - (k : ℝ) * w 0)
      have hrew : T - (k : ℝ) * w 0 + W' = w 0 * (u - (k : ℝ)) := by
        dsimp [u]; field_simp [hw0.ne']; ring
      refine hfib.trans_eq ?_
      rw [hrew, mul_pow, mul_div_right_comm]
    -- Step 2: Bound the 1D Riemann sum from above by `(u + 1) ^ (r + 1) / (r + 1)` and reassemble.
    have h1d_div : ∑ k ∈ Finset.range (⌊s⌋₊ + 1), (u - (k : ℝ)) ^ r ≤
        (u + 1) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) :=
      (le_div_iff₀' (by positivity)).mpr (mul_sum_sub_pow_le_add_one_pow_succ hNu r)
    have hrhs_eq : (T + ∑ i : Fin (r + 1), w i) ^ (r + 1) /
          (((r + 1).factorial : ℝ) * ∏ i : Fin (r + 1), w i) =
        (w 0 ^ r / ((r.factorial : ℝ) * ∏ i : Fin r, Fin.tail w i)) *
          ((u + 1) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) := by
      have hu1_eq : T + ∑ i : Fin (r + 1), w i = w 0 * (u + 1) := by
        rw [Fin.sum_univ_succ]
        dsimp [u, W', Fin.tail]
        field_simp [hw0.ne']
        ring
      rw [Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]
      simp only [Fin.tail]
      rw [hu1_eq, mul_pow, _root_.pow_succ]
      field_simp [hw0.ne', hD_pos.ne']
    rw [hrhs_eq]
    exact hsum_le.trans
      (mul_le_mul_of_nonneg_left h1d_div (div_nonneg (pow_nonneg hw0.le r) hD_pos.le))

end PolyaEnnolaSimplexBounds

/-! ### Ennola's Main Term and Smooth-Counting Simplex Sandwich -/

section EnnolaMainTerm

/-- Ennola's smooth-number main term
$M_{\mathrm{Enn}}(x, y) = \frac{(\log x)^{\pi(\lfloor y \rfloor_+)}}{\prod_{i = 0}^{\pi(\lfloor y
\rfloor_+) - 1} (i + 1) \log p_i}$, where $p_i$ denotes the $i$-th prime (`Nat.nth Nat.Prime i`). -/
@[expose] noncomputable def ennolaMainTerm (x y : ℝ) : ℝ :=
  (Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) /
    ∏ i ∈ Finset.range (Nat.primeCounting ⌊y⌋₊),
      (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i))

/-- Explicit definition of `Nat.ennolaMainTerm`. -/
theorem ennolaMainTerm_def (x y : ℝ) :
    ennolaMainTerm x y =
      (Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) /
        ∏ i ∈ Finset.range (Nat.primeCounting ⌊y⌋₊),
          (((i + 1 : ℕ) : ℝ) * Real.log (Nat.nth Nat.Prime i)) :=
  rfl

/-- Equivalence between `Nat.ennolaMainTerm` and the prime-log simplex volume expression
$\frac{(\log x)^{\pi(\lfloor y \rfloor_+)}}{\pi(\lfloor y \rfloor_+)! \prod_{p \le \lfloor y
\rfloor_+} \log p}$. -/
theorem ennolaMainTerm_eq_div_factorial_mul_prod_primesLE (x y : ℝ) :
    ennolaMainTerm x y =
      (Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) /
        (((Nat.primeCounting ⌊y⌋₊).factorial : ℝ) *
          ∏ p ∈ Nat.primesLE ⌊y⌋₊, Real.log p) := by
  have hfac :
      ∏ i ∈ Finset.range (Nat.primeCounting ⌊y⌋₊), ((i + 1 : ℕ) : ℝ) =
        ((Nat.primeCounting ⌊y⌋₊).factorial : ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial (Nat.primeCounting ⌊y⌋₊)
  rw [ennolaMainTerm_def, Finset.prod_mul_distrib, hfac,
    Nat.prod_primesLE_eq_prod_range_nth (fun p : ℕ ↦ Real.log (p : ℝ)) ⌊y⌋₊]

private lemma log_nth_prime_pos (i : ℕ) : 0 < Real.log (Nat.nth Nat.Prime i) :=
  Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime i).one_lt)

/-- Prime-valuation lattice-simplex cardinality identity: for `1 ≤ x` and `0 ≤ y`, the smooth
integer set `Nat.smoothUpToReal x y` has the same cardinality as the weighted lattice simplex
with weights $w_i = \log p_i$ ($0 \le i < \pi(\lfloor y \rfloor_+)$) and threshold $\log x$. -/
theorem card_smoothUpToReal_eq_card_weightedSimplex {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (Nat.smoothUpToReal x y).card =
      (weightedSimplex
        (fun i : Fin (Nat.primeCounting ⌊y⌋₊) ↦ Real.log (Nat.nth Nat.Prime i))
        (Real.log x)).card := by
  set r := Nat.primeCounting ⌊y⌋₊
  let w : Fin r → ℝ := fun i ↦ Real.log (Nat.nth Nat.Prime i)
  have hw : ∀ i : Fin r, 0 < w i := fun i ↦ log_nth_prime_pos i
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let prodPow : (Fin r → ℕ) → ℕ := fun a ↦ ∏ i : Fin r, (Nat.nth Nat.Prime i) ^ (a i)
  let expVec : ℕ → (Fin r → ℕ) := fun n i ↦ n.factorization (Nat.nth Nat.Prime i)
  have hprod_pos : ∀ a : Fin r → ℕ, 0 < prodPow a := fun a ↦
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i).pos (a i)
  -- Step 1: Establish logarithm, left-inverse, and right-inverse identities for `prodPow`/`expVec`.
  have hlog_prod : ∀ a : Fin r → ℕ,
      Real.log (prodPow a : ℝ) = ∑ i : Fin r, (a i : ℝ) * w i := by
    intro a
    dsimp [prodPow, w]
    push_cast
    rw [Real.log_prod fun i _ ↦ pow_ne_zero (a i)
      (Nat.cast_ne_zero.mpr (Nat.prime_nth_prime i).ne_zero)]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_pow _ _
  have hexp_prod : ∀ a : Fin r → ℕ, expVec (prodPow a) = a := by
    intro a
    ext i
    dsimp [expVec, prodPow]
    rw [Nat.factorization_prod fun j _ ↦ pow_ne_zero (a j) (Nat.prime_nth_prime j).ne_zero]
    change (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) (Nat.nth Nat.Prime i))
      (∑ j : Fin r, ((Nat.nth Nat.Prime j) ^ (a j)).factorization) = a i
    rw [map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        a j * (Nat.nth Nat.Prime j).factorization (Nat.nth Nat.Prime i) =
          if j = i then a i else 0 := by
      intro j _
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, (Nat.prime_nth_prime j).factorization_self, mul_one]
      · simp only [hji, ↓reduceIte]
        rw [Nat.factorization_eq_zero_of_not_dvd, mul_zero]
        intro hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i)
          (Nat.prime_nth_prime j)).mp hdvd
        exact hji (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime heq.symm))
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hprod_exp : ∀ n : ℕ, n ∈ Nat.factoredNumbers (Nat.primesLE ⌊y⌋₊) →
      prodPow (expVec n) = n := by
    intro n hn_fac
    have htau := TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp) hn_fac
    rw [Nat.prod_primesLE_eq_prod_range_nth (fun p ↦ p ^ padicValNat p n) ⌊y⌋₊,
      ← Fin.prod_univ_eq_prod_range
        (fun k ↦ (Nat.nth Nat.Prime k) ^ padicValNat (Nat.nth Nat.Prime k) n) r] at htau
    conv_rhs => rw [← htau]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [expVec]
      rw [Nat.padicValNat_def, Nat.factorization_def n (Nat.prime_nth_prime i)]
  -- Step 2: Exhibit the bijection between `Nat.smoothUpToReal x y` and `weightedSimplex w (log x)`.
  rw [Nat.smoothUpToReal_eq_factoredNumbersIcc hy]
  refine Finset.card_bij' (fun n _ ↦ expVec n) (fun a _ ↦ prodPow a)
    (fun n hn ↦ ?_) (fun a ha ↦ ?_) (fun n hn ↦ ?_) (fun a _ ↦ hexp_prod a)
  · rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers] at hn
    have hprod_eq := hprod_exp n hn.1
    rw [mem_weightedSimplex_iff hw hlogx_nn, ← hlog_prod, hprod_eq]
    have hn_pos : 0 < (n : ℝ) := by
      rw [← hprod_eq]; exact_mod_cast hprod_pos (expVec n)
    exact Real.log_le_log hn_pos ((Nat.le_floor_iff hx0).mp hn.2)
  · have hsum := (mem_weightedSimplex_iff hw hlogx_nn).mp ha
    rw [← hlog_prod] at hsum
    have hprod_posR : (0 : ℝ) < prodPow a := by exact_mod_cast hprod_pos a
    have hprod_le_x : (prodPow a : ℝ) ≤ x :=
      (Real.log_le_log_iff hprod_posR (zero_lt_one.trans_le hx)).mp hsum
    rw [Nat.mem_factoredNumbersIcc]
    refine ⟨⟨hprod_pos a, (Nat.le_floor_iff hx0).mpr hprod_le_x⟩, fun p hp ↦ ?_⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ prodPow a := Nat.dvd_of_mem_primeFactors hp
    rcases Prime.dvd_finsetProd_iff hp_prime.prime _ |>.mp hp_dvd with ⟨i, _, hpi⟩
    have hp_eq : p = Nat.nth Nat.Prime i :=
      (Nat.prime_dvd_prime_iff_eq hp_prime (Nat.prime_nth_prime i)).mp
        (hp_prime.dvd_of_dvd_pow hpi)
    rw [hp_eq, Nat.primesLE_eq_image_nth]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩
  · rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers] at hn
    exact hprod_exp n hn.1

/-- Global lower bound: for all `1 ≤ x` and `0 ≤ y`, Ennola's main term `Nat.ennolaMainTerm x y`
never exceeds the smooth integer count `(Nat.smoothUpToReal x y).card`. -/
theorem ennolaMainTerm_le_card_smoothUpToReal {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    ennolaMainTerm x y ≤ (Nat.smoothUpToReal x y).card := by
  set r := Nat.primeCounting ⌊y⌋₊
  have hw : ∀ i : Fin r, 0 < Real.log (Nat.nth Nat.Prime i) := fun i ↦ log_nth_prime_pos i
  rw [card_smoothUpToReal_eq_card_weightedSimplex hx hy,
    ennolaMainTerm_eq_div_factorial_mul_prod_primesLE,
    Nat.prod_primesLE_eq_prod_range_nth (fun p : ℕ ↦ Real.log (p : ℝ)) ⌊y⌋₊,
    ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k)) r]
  exact div_factorial_mul_prod_le_card_weightedSimplex hw (Real.log_nonneg hx)

/-- Global upper bound: for all `1 < x` and `0 ≤ y`,
$|\mathcal{S}(x, y)| \le M_{\mathrm{Enn}}(x, y)\bigl(1 + \theta(y) / \log x\bigr)^{\pi(\lfloor y
\rfloor_+)}$. -/
theorem card_smoothUpToReal_le_ennolaMainTerm_mul {x y : ℝ} (hx : 1 < x) (hy : 0 ≤ y) :
    ((Nat.smoothUpToReal x y).card : ℝ) ≤
      ennolaMainTerm x y * (1 + Chebyshev.theta y / Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) := by
  set r := Nat.primeCounting ⌊y⌋₊
  let w : Fin r → ℝ := fun i ↦ Real.log (Nat.nth Nat.Prime i)
  have hw : ∀ i : Fin r, 0 < w i := fun i ↦ log_nth_prime_pos i
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  rw [card_smoothUpToReal_eq_card_weightedSimplex hx.le hy]
  refine (card_weightedSimplex_le_add_sum_pow_div hw hlogx_pos.le).trans_eq ?_
  have hsum_w : ∑ i : Fin r, w i = Chebyshev.theta y := by
    dsimp [w]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k)) r,
      ← Nat.sum_primesLE_eq_sum_range_nth (fun p : ℕ ↦ Real.log (p : ℝ)) ⌊y⌋₊,
      ← Chebyshev.theta_eq_sum_primesLE]
  have hprod_w : ∏ i : Fin r, w i = ∏ p ∈ Nat.primesLE ⌊y⌋₊, Real.log p := by
    dsimp [w]
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k)) r,
      ← Nat.prod_primesLE_eq_prod_range_nth (fun p : ℕ ↦ Real.log (p : ℝ)) ⌊y⌋₊]
  have hfac : Real.log x + Chebyshev.theta y =
      Real.log x * (1 + Chebyshev.theta y / Real.log x) := by
    field_simp [hlogx_pos.ne']
  rw [hsum_w, hprod_w, hfac, mul_pow, mul_div_right_comm,
    ennolaMainTerm_eq_div_factorial_mul_prod_primesLE]

private lemma card_smoothUpToReal_pos {x y : ℝ} (hx : 1 ≤ x) :
    (0 : ℝ) < (Nat.smoothUpToReal x y).card := by
  refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, ?_⟩)
  rw [Nat.mem_smoothUpToReal_iff_prime_dvd]
  exact ⟨le_rfl, by exact_mod_cast hx, fun p hp hdiv ↦
    False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))⟩

/-- For `1 < x` and `2 ≤ y`, Ennola's main term `Nat.ennolaMainTerm x y` is strictly positive. -/
theorem ennolaMainTerm_pos {x y : ℝ} (hx : 1 < x) (hy : 2 ≤ y) :
    0 < ennolaMainTerm x y := by
  have hub := card_smoothUpToReal_le_ennolaMainTerm_mul hx (zero_le_two.trans hy)
  have hfac_pos : 0 < (1 + Chebyshev.theta y / Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) :=
    pow_pos (add_pos zero_lt_one (_root_.div_pos (Chebyshev.theta_pos hy) (Real.log_pos hx))) _
  exact pos_of_mul_pos_left ((card_smoothUpToReal_pos hx.le).trans_le hub) hfac_pos.le

/-- For `1 ≤ x` and `0 ≤ y`, Ennola's main term `Nat.ennolaMainTerm x y` is nonnegative. -/
theorem ennolaMainTerm_nonneg {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    0 ≤ ennolaMainTerm x y := by
  rcases hx.eq_or_lt with rfl | hx_lt
  · rw [ennolaMainTerm_eq_div_factorial_mul_prod_primesLE, Real.log_one]
    refine div_nonneg (pow_nonneg le_rfl _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    exact Finset.prod_nonneg fun p hp ↦
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  · have hub := card_smoothUpToReal_le_ennolaMainTerm_mul hx_lt hy
    have hfac_nn : 0 ≤ (1 + Chebyshev.theta y / Real.log x) ^ (Nat.primeCounting ⌊y⌋₊) :=
      pow_nonneg (add_nonneg zero_le_one
        (_root_.div_nonneg (Chebyshev.theta_nonneg y) (Real.log_pos hx_lt).le)) _
    exact (pos_of_mul_pos_left ((card_smoothUpToReal_pos hx_lt.le).trans_le hub) hfac_nn).le

end EnnolaMainTerm

/-! ### Ennola's Smooth-Number Asymptotic for Small Prime Factors -/

section EnnolaAsymptotic

private lemma log_four_le_seven_fifths : Real.log (4 : ℝ) ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private lemma primeCounting_floor_le_chebyshev {y : ℝ} (hy : 2 ≤ y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (18 / 5 : ℝ) * y / Real.log y := by
  have hy0 : 0 ≤ y := zero_le_two.trans hy
  have hy_pos : 0 < y := zero_lt_two.trans_le hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  set P := Nat.primesLE ⌊y⌋₊
  have hcard_P : (P.card : ℝ) = (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
    dsimp [P]
    rw [Nat.primesLE_eq_image_nth, Finset.card_image_of_injective _
      (Nat.nth_injective Nat.infinite_setOfPred_prime), Finset.card_range]
  set P₁ := P.filter fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y
  set P₂ := P.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ Real.sqrt y)
  have hsplit : (P.card : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := P) (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y)).symm
  -- Primes `p ≤ √y`: count bounded by `√y ≤ (4 / 5) * y / log y`.
  have hP1_sub : P₁ ⊆ Finset.Icc 1 ⌊Real.sqrt y⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hple⟩
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primesLE hpP).one_le, (Nat.le_floor_iff hsq_pos.le).mpr hple⟩
  have hP1_le_sq : (P₁.card : ℝ) ≤ Real.sqrt y := by
    have h1 : P₁.card ≤ ⌊Real.sqrt y⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card hP1_sub
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hsq_pos.le)
  have hlog_sq_le : Real.log (Real.sqrt y) ≤ (2 / 5 : ℝ) * Real.sqrt y := by
    have hdiv : Real.log (Real.sqrt y / Real.exp 1) ≤ Real.sqrt y / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (_root_.div_pos hsq_pos (Real.exp_pos 1))
    rw [Real.log_div hsq_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hdiv
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.sqrt y / Real.exp 1 ≤ Real.sqrt y / (5 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hsq_pos.le (by norm_num) he
    linarith
  have hsq_le : Real.sqrt y ≤ (4 / 5 : ℝ) * y / Real.log y := by
    rw [le_div_iff₀ hlogy_pos]
    have hlogy_eq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      rw [Real.log_sqrt hy0]; ring
    calc
      Real.sqrt y * Real.log y
        = Real.sqrt y * (2 * Real.log (Real.sqrt y)) := by rw [hlogy_eq]
      _ ≤ Real.sqrt y * (2 * ((2 / 5 : ℝ) * Real.sqrt y)) :=
        mul_le_mul_of_nonneg_left (by linarith) hsq_pos.le
      _ = (4 / 5 : ℝ) * (Real.sqrt y) ^ 2 := by ring
      _ = (4 / 5 : ℝ) * y := by rw [Real.sq_sqrt hy0]
  -- Primes `√y < p ≤ y`: each contributes at least `(1 / 2) * log y` to `θ(y) ≤ (log 4) * y`.
  have hP2_le : (P₂.card : ℝ) ≤ (14 / 5 : ℝ) * y / Real.log y := by
    have hsum_ge : (P₂.card : ℝ) * (Real.log y / 2) ≤ ∑ p ∈ P₂, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hgt : Real.sqrt y < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      rw [← Real.log_sqrt hy0]
      exact Real.log_le_log hsq_pos hgt.le
    have hsum_le_theta : ∑ p ∈ P₂, Real.log (p : ℝ) ≤ Chebyshev.theta y := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P)
        fun p hp _ ↦ Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    have htheta_le : Chebyshev.theta y ≤ (7 / 5 : ℝ) * y :=
      (Chebyshev.theta_le_log4_mul_x hy0).trans
        (mul_le_mul_of_nonneg_right log_four_le_seven_fifths hy0)
    rw [le_div_iff₀ hlogy_pos]
    linarith
  rw [← hcard_P, hsplit]
  have hcomb : (4 / 5 : ℝ) * y / Real.log y + (14 / 5 : ℝ) * y / Real.log y =
      (18 / 5 : ℝ) * y / Real.log y := by ring
  linarith

private lemma exp_sub_one_le_mul_exp {t : ℝ} :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)]) (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  linarith

private lemma exp_le_two_thousand_of_le {t : ℝ} (ht : t ≤ 15 / 2) :
    Real.exp t ≤ 2000 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    Real.exp t ≤ Real.exp (15 / 2 : ℝ) := Real.exp_le_exp.mpr ht
    _ = (Real.exp (1 / 2 : ℝ)) ^ 15 := by
      rw [← Real.exp_natCast_mul]; congr 1; norm_num
    _ ≤ (33 / 20 : ℝ) ^ 15 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 15
    _ ≤ 2000 := by norm_num

/-- Explicit quantitative form of **Ennola's smooth-number asymptotic** (Ennola 1969): for all
`0 < x` and `2 ≤ y ≤ Real.sqrt (Real.log x)`,
$\bigl|\,|\mathcal{S}(x, y)| - M_{\mathrm{Enn}}(x, y)\,\bigr|
  \le 12288\, M_{\mathrm{Enn}}(x, y)\, \frac{y^2}{(\log x)(\log y)}$. -/
theorem abs_card_smoothUpToReal_sub_ennolaMainTerm_le {x y : ℝ}
    (hx : 0 < x) (hy : 2 ≤ y) (hyx : y ≤ Real.sqrt (Real.log x)) :
    |((Nat.smoothUpToReal x y).card : ℝ) - ennolaMainTerm x y| ≤
      12288 * ennolaMainTerm x y * (y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹) := by
  -- Step 1: Establish domain positivity (`1 < x`, `0 < log x`, `69 / 100 ≤ log y`) and apply the
  -- global simplex sandwich.
  have hlogx_pos : 0 < Real.log x := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hyx
    linarith
  have hx1 : 1 < x := (Real.log_pos_iff hx.le).mp hlogx_pos
  have hy0 : 0 ≤ y := zero_le_two.trans hy
  have hy_sq_le : y ^ 2 ≤ Real.log x := by
    calc
      y ^ 2 ≤ (Real.sqrt (Real.log x)) ^ 2 := pow_le_pow_left₀ hy0 hyx 2
      _ = Real.log x := Real.sq_sqrt hlogx_pos.le
  have hlogy_ge : (69 / 100 : ℝ) ≤ Real.log y :=
    (by linarith [Real.log_two_gt_d9] : (69 / 100 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two hy)
  have hlogy_pos : 0 < Real.log y := by linarith
  set r := Nat.primeCounting ⌊y⌋₊
  set M := ennolaMainTerm x y
  have hM_nn : 0 ≤ M := (ennolaMainTerm_pos hx1 hy).le
  have hlo := ennolaMainTerm_le_card_smoothUpToReal hx1.le hy0
  have hhi := card_smoothUpToReal_le_ennolaMainTerm_mul hx1 hy0
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  -- Step 2: Bound the exponential argument `t = π(⌊y⌋₊) * θ(y) / log x` via Chebyshev's bound.
  set u := Chebyshev.theta y / Real.log x
  have hu_nn : 0 ≤ u := _root_.div_nonneg (Chebyshev.theta_nonneg y) hlogx_pos.le
  set t := (r : ℝ) * u
  have hpow_le_exp : (1 + u) ^ r ≤ Real.exp t := by
    calc
      (1 + u) ^ r ≤ (Real.exp u) ^ r :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) r
      _ = Real.exp t := by rw [← Real.exp_natCast_mul]
  have htheta_bd : Chebyshev.theta y ≤ (7 / 5 : ℝ) * y :=
    (Chebyshev.theta_le_log4_mul_x hy0).trans
      (mul_le_mul_of_nonneg_right log_four_le_seven_fifths hy0)
  have hpi_bd : (r : ℝ) ≤ (18 / 5 : ℝ) * y / Real.log y :=
    primeCounting_floor_le_chebyshev hy
  set E := y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹
  have hE_nn : 0 ≤ E := by positivity
  have ht_le : t ≤ (126 / 25 : ℝ) * E := by
    have hmul := mul_le_mul hpi_bd
      (div_le_div_of_nonneg_right htheta_bd hlogx_pos.le) hu_nn
      (div_nonneg (by positivity) hlogy_pos.le)
    have hrew : ((18 / 5 : ℝ) * y / Real.log y) * (((7 / 5 : ℝ) * y) / Real.log x) =
        (126 / 25 : ℝ) * E := by
      dsimp [E]
      field_simp [hlogx_pos.ne', hlogy_pos.ne']
      ring
    linarith
  -- Step 3: Bound `t ≤ 15 / 2`, linearize `exp t - 1 ≤ t * exp t`, and conclude.
  have hE_le : E ≤ 100 / 69 := by
    have h1 : y ^ 2 * (Real.log x)⁻¹ ≤ 1 := by
      rwa [← div_eq_mul_inv, div_le_one hlogx_pos]
    have h2 : (Real.log y)⁻¹ ≤ 100 / 69 := by
      rw [inv_le_comm₀ hlogy_pos (by norm_num)]
      linarith
    calc
      E = (y ^ 2 * (Real.log x)⁻¹) * (Real.log y)⁻¹ := by dsimp [E]
      _ ≤ 1 * (100 / 69) := mul_le_mul h1 h2 (inv_nonneg.mpr hlogy_pos.le) zero_le_one
      _ = 100 / 69 := one_mul _
  have ht_le_bound : t ≤ 15 / 2 := by linarith
  have hexp_bd : Real.exp t - 1 ≤ 12288 * E := by
    have hlin : Real.exp t - 1 ≤ t * 2000 :=
      exp_sub_one_le_mul_exp.trans
        (mul_le_mul_of_nonneg_left (exp_le_two_thousand_of_le ht_le_bound)
          (mul_nonneg (Nat.cast_nonneg r) hu_nn))
    linarith
  calc
    ((Nat.smoothUpToReal x y).card : ℝ) - M
      ≤ M * ((1 + u) ^ r - 1) := by linarith
    _ ≤ M * (Real.exp t - 1) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ ≤ M * (12288 * E) := mul_le_mul_of_nonneg_left hexp_bd hM_nn
    _ = 12288 * M * E := by ring

/-- **Ennola's smooth-number asymptotic** (`rpow` form, Ennola 1969): there exists an absolute
constant `C > 0` such that for all `0 < x` and `2 ≤ y ≤ (Real.log x) ^ (1 / 2)`,
$\bigl|\,|\mathcal{S}(x, y)| - M_{\mathrm{Enn}}(x, y)\,\bigr|
  \le C\, M_{\mathrm{Enn}}(x, y)\, \bigl(y^2 (\log x)^{-1} (\log y)^{-1}\bigr)$. -/
theorem exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → 2 ≤ y → y ≤ (Real.log x) ^ ((1 : ℝ) / 2) →
      |((Nat.smoothUpToReal x y).card : ℝ) - ennolaMainTerm x y| ≤
        C * ennolaMainTerm x y * (y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹) :=
  ⟨12288, by norm_num, fun x y hx hy hyx ↦
    abs_card_smoothUpToReal_sub_ennolaMainTerm_le hx hy (by rwa [Real.sqrt_eq_rpow])⟩

/-- **Ennola's smooth-number asymptotic** (`Real.sqrt` form, Ennola 1969): there exists an
absolute constant `C > 0` such that for all `0 < x` and `2 ≤ y ≤ Real.sqrt (Real.log x)`,
$\bigl|\,|\mathcal{S}(x, y)| - M_{\mathrm{Enn}}(x, y)\,\bigr|
  \le C\, M_{\mathrm{Enn}}(x, y)\, \bigl(y^2 (\log x)^{-1} (\log y)^{-1}\bigr)$. -/
theorem exists_abs_card_smoothUpToReal_sub_ennolaMainTerm_le_of_le_sqrt :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → 2 ≤ y → y ≤ Real.sqrt (Real.log x) →
      |((Nat.smoothUpToReal x y).card : ℝ) - ennolaMainTerm x y| ≤
        C * ennolaMainTerm x y * (y ^ 2 * (Real.log x)⁻¹ * (Real.log y)⁻¹) :=
  ⟨12288, by norm_num, fun _ _ hx hy hyx ↦
    abs_card_smoothUpToReal_sub_ennolaMainTerm_le hx hy hyx⟩

end EnnolaAsymptotic

end Nat
