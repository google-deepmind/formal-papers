module

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Beatty.Wythoff

import Mathlib.Tactic.Linarith

/-!
# The Fibonacci Predecessor Shift and Wythoff–Zeckendorf Correspondence

Building on the Carlitz–Knuth Fibonacci successor shift `Nat.fibSuccShift`
($\sigma(n) = \sum_{k \in Z(n)} F_{k + 1}$) and the natural-number Beatty infrastructure
`Beatty.natSeq`, this module introduces the companion Fibonacci predecessor shift
`Nat.fibPredShift` ($\tau(n) = \sum_{k \in Z(n)} F_{k - 1}$) and establishes the classical
Wythoff–Zeckendorf correspondence linking the complementary golden-ratio Beatty sequences
$\lfloor n \varphi \rfloor_+$ and $\lfloor n \varphi^2 \rfloor_+$ directly to Zeckendorf
combinatorics.

## Main declarations

* `Nat.fibPredShift`: the Fibonacci predecessor-shift operator
  $\tau(n) := \sum_{k \in Z(n)} F_{k - 1}$, satisfying $\sigma(n) = n + \tau(n)$,
  $\tau(\sigma(n)) = n$, monotonicity, unit-or-zero step increments, and exact evaluations on
  $F_k$, $F_{2 m} - 1$, and $F_{2 m + 1} - 1$.
* `List.IsZeckendorfRep.sum_pow_goldenConj_bounds`,
  `List.IsZeckendorfRep.neg_goldenConj_sq_lt_sum_pow`,
  `List.IsZeckendorfRep.sum_pow_goldenConj_lt_neg`, `Nat.fibSuccShift_sub_goldenRatio_mul`,
  `Nat.goldenRatio_sub_two_lt_fibSuccShift_sub_mul`, `Nat.fibSuccShift_sub_goldenRatio_mul_lt`:
  sharp alternating $\psi^k$ bounds and discrepancy bounds
  $\varphi - 2 < \sigma(m) - \varphi m < \varphi - 1$.
* `Beatty.natSeq_goldenRatio_succ`, `Beatty.natSeq_goldenRatio_of_pos`,
  `Beatty.natSeq_inv_goldenRatio_succ`, `Beatty.natSeq_inv_goldenRatio_eq_sub`,
  `Beatty.natSeq_goldenRatio_sq_succ`,
  `Beatty.natSeq_goldenRatio_sq_eq_fibSuccShift`: closed-form Zeckendorf-shift formulas for the
  Beatty sequences of $\varphi$, $\varphi^{-1}$, and $\varphi^2$, with carry-absorbing identities
  `Nat.fibPredShift_fibSuccShift_add_one` and `Nat.fibSuccShift_fibSuccShift_add_one`.
* `Beatty.mem_natSeq_goldenRatio_pos_iff`, `Beatty.mem_natSeq_goldenRatio_sq_pos_iff`:
  Silber–Carlitz–Scoville–Hoggatt characterization of positive lower and upper Wythoff numbers by
  the parity of their least Zeckendorf index `x.zeckendorf.getLast?`.
* `Beatty.natSeq_goldenRatio_fib_odd`, `Beatty.natSeq_goldenRatio_sq_fib_odd`,
  `Beatty.natSeq_goldenRatio_fib_even`, `Beatty.natSeq_goldenRatio_sq_fib_even`: explicit
  Fibonacci and shifted-Fibonacci Wythoff pairs at odd and even Fibonacci indices.

## References

* Jeffrey Shallit, *Proving properties of some greedily-defined integer recurrences via automata
  theory*, arXiv:2308.06544 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### The Fibonacci Predecessor Shift -/

namespace Nat

/-- The Fibonacci predecessor-shift operator $\tau(n) := \sum_{k \in Z(n)} F_{k - 1}$, sending each
Fibonacci summand $F_k$ in the Zeckendorf representation of $n$ to $F_{k - 1}$. -/
def fibPredShift (n : ℕ) : ℕ :=
  (n.zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum

/-- Definitional unfolding of `Nat.fibPredShift`. -/
theorem fibPredShift_def (n : ℕ) :
    fibPredShift n = (n.zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum := by
  rfl

/-- `fibPredShift` maps `0` to `0`. -/
@[simp, grind =]
theorem fibPredShift_zero : fibPredShift 0 = 0 := by
  simp [fibPredShift_def]

/-- On individual Fibonacci numbers `fib k` (`2 ≤ k`), `fibPredShift` shifts the index downward to
`fib (k - 1)`. -/
theorem fibPredShift_fib {k : ℕ} (hk : 2 ≤ k) :
    fibPredShift (fib k) = fib (k - 1) := by
  rw [fibPredShift_def, zeckendorf_fib hk]
  simp

/-- `fibPredShift` maps `1` to `1`. -/
@[simp, grind =]
theorem fibPredShift_one : fibPredShift 1 = 1 :=
  fibPredShift_fib (k := 2) (by decide)

private lemma list_sum_map_add (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun k ↦ f k + g k).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Additive splitting $\sigma(n) = n + \tau(n)$ relating `fibSuccShift` and `fibPredShift`. -/
theorem fibSuccShift_eq_add_fibPredShift (n : ℕ) :
    fibSuccShift n = n + fibPredShift n := by
  rw [fibSuccShift_def, fibPredShift_def]
  have hcongr : (n.zeckendorf.map fun k ↦ fib (k + 1)) =
      n.zeckendorf.map fun k ↦ fib k + fib (k - 1) := by
    refine List.map_congr_left fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk
    rw [fib_add_one (by omega), add_comm]
  rw [hcongr, list_sum_map_add, sum_zeckendorf_fib]

/-- Subtraction identity $\sigma(n) - n = \tau(n)$ for all $n \in \mathbb{N}$. -/
theorem fibSuccShift_sub_self (n : ℕ) : fibSuccShift n - n = fibPredShift n := by
  rw [fibSuccShift_eq_add_fibPredShift, Nat.add_sub_cancel_left]

/-- `fibPredShift` is a left inverse to `fibSuccShift`: $\tau(\sigma(n)) = n$. -/
@[simp, grind =]
theorem fibPredShift_fibSuccShift (n : ℕ) : fibPredShift (fibSuccShift n) = n := by
  rw [fibPredShift_def, zeckendorf_fibSuccShift, List.map_map]
  simp [Function.comp_def, sum_zeckendorf_fib]

/-- Second iterate identity $\sigma(\sigma(n)) = \sigma(n) + n$ for all $n \in \mathbb{N}$. -/
theorem fibSuccShift_fibSuccShift (n : ℕ) :
    fibSuccShift (fibSuccShift n) = fibSuccShift n + n := by
  rw [fibSuccShift_eq_add_fibPredShift, fibPredShift_fibSuccShift]

private lemma isZeckendorfRep_append_two_of_forall_four_le {l : List ℕ}
    (hl : l.IsZeckendorfRep) (h4 : ∀ k ∈ l, 4 ≤ k) : (l ++ [2]).IsZeckendorfRep := by
  induction l with
  | nil => exact List.isZeckendorfRep_singleton_iff.mpr (by decide)
  | cons a t ih =>
    have ha4 : 4 ≤ a := h4 a List.mem_cons_self
    rw [List.isZeckendorfRep_cons_iff] at hl
    rcases hl with ⟨_, hhead, ht⟩
    rw [List.cons_append, List.isZeckendorfRep_cons_iff]
    refine ⟨by omega, ?_, ih ht (fun k hk ↦ h4 k (List.mem_cons_of_mem a hk))⟩
    cases t with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.mem_some_iff, forall_eq']
      omega
    | cons b t' =>
      simp only [List.cons_append, List.head?_cons, Option.mem_some_iff, forall_eq'] at hhead ⊢
      exact hhead

/-- When `2 ∉ n.zeckendorf`, adding `1` to `fibSuccShift n` appends `2` without any Zeckendorf
carry cascade: `(fibSuccShift n + 1).zeckendorf = n.zeckendorf.map (· + 1) ++ [2]`. -/
theorem zeckendorf_fibSuccShift_add_one {n : ℕ} (h2 : 2 ∉ n.zeckendorf) :
    (fibSuccShift n + 1).zeckendorf = n.zeckendorf.map (· + 1) ++ [2] := by
  have h4 : ∀ k ∈ n.zeckendorf.map (· + 1), 4 ≤ k := by
    intro k hk
    rw [List.mem_map] at hk
    rcases hk with ⟨j, hj, rfl⟩
    have hj2 : 2 ≤ j := (isZeckendorfRep_zeckendorf n).two_le_of_mem hj
    have hjne : j ≠ 2 := fun h ↦ h2 (h ▸ hj)
    omega
  have hrep : (n.zeckendorf.map (· + 1) ++ [2]).IsZeckendorfRep :=
    isZeckendorfRep_append_two_of_forall_four_le (isZeckendorfRep_zeckendorf n).map_succ h4
  have hsum : ((n.zeckendorf.map (· + 1) ++ [2]).map fib).sum = fibSuccShift n + 1 := by
    rw [List.map_append, List.sum_append, List.map_map, Function.comp_def, ← fibSuccShift_def]
    rfl
  rw [← hsum]
  exact zeckendorf_sum_fib hrep

/-- Odd-indexed Fibonacci summation formula starting at `fib 1`:
`∑ i ∈ Finset.range m, fib (2 * i + 1) = fib (2 * m)`. -/
theorem sum_range_fib_two_mul_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, fib (2 * i + 1) = fib (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 2 by omega, fib_add_two]

/-- Odd-indexed Fibonacci summation formula starting at `fib 3`:
`∑ i ∈ Finset.range m, fib (2 * i + 3) = fib (2 * m + 2) - 1`. -/
theorem sum_range_fib_two_mul_add_three (m : ℕ) :
    ∑ i ∈ Finset.range m, fib (2 * i + 3) = fib (2 * m + 2) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ fib (2 * m + 2) := fib_pos.mpr (by omega)
    have hstep : fib (2 * (m + 1) + 2) = fib (2 * m + 2) + fib (2 * m + 3) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega]
      exact fib_add_two
    omega

/-- For `1 ≤ m`, the Zeckendorf representation of `fib (2 * m) - 1` is the decreasing list of odd
indices `[2 * m - 1, 2 * m - 3, ..., 3]` of length `m - 1`. -/
theorem zeckendorf_fib_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    zeckendorf (fib (2 * m) - 1) = ((List.range (m - 1)).map fun i ↦ 2 * i + 3).reverse := by
  have hshift : ((List.range (m - 1)).map fun i ↦ 2 * i + 3).reverse =
      (zeckendorf (fib (2 * (m - 1) + 1) - 1)).map (· + 1) := by
    rw [zeckendorf_fib_two_mul_add_one_sub_one, List.map_reverse, List.map_map]
    rfl
  have hrep : (((List.range (m - 1)).map fun i ↦ 2 * i + 3).reverse).IsZeckendorfRep :=
    hshift ▸ (isZeckendorfRep_zeckendorf _).map_succ
  have hsum : ((((List.range (m - 1)).map fun i ↦ 2 * i + 3).reverse).map fib).sum =
      fib (2 * m) - 1 := by
    rw [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def,
      show 2 * m = 2 * (m - 1) + 2 by omega]
    simpa [Finset.sum, Finset.range, Multiset.range] using sum_range_fib_two_mul_add_three (m - 1)
  rw [← hsum]
  exact zeckendorf_sum_fib hrep

/-- Evaluation of `fibPredShift` at `fib (2 * m) - 1` for `1 ≤ m`:
`fibPredShift (fib (2 * m) - 1) = fib (2 * m - 1) - 1`. -/
theorem fibPredShift_fib_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    fibPredShift (fib (2 * m) - 1) = fib (2 * m - 1) - 1 := by
  rw [fibPredShift_def, zeckendorf_fib_two_mul_sub_one hm, List.map_reverse, List.sum_reverse,
    List.map_map, Function.comp_def, show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
  simpa [Finset.sum, Finset.range, Multiset.range] using sum_range_fib_two_mul_add_two (m - 1)

/-- Evaluation of `fibPredShift` at `fib (2 * m + 1) - 1`:
`fibPredShift (fib (2 * m + 1) - 1) = fib (2 * m)`. -/
theorem fibPredShift_fib_two_mul_add_one_sub_one (m : ℕ) :
    fibPredShift (fib (2 * m + 1) - 1) = fib (2 * m) := by
  rw [fibPredShift_def, zeckendorf_fib_two_mul_add_one_sub_one, List.map_reverse, List.sum_reverse,
    List.map_map, Function.comp_def]
  simpa [Finset.sum, Finset.range, Multiset.range] using sum_range_fib_two_mul_add_one m

end Nat

/-! ### Alternating Conjugate-Power Bounds and Golden-Ratio Discrepancy -/

namespace List

private lemma goldenConj_pow_add_two (k : ℕ) :
    Real.goldenConj ^ (k + 2) = Real.goldenConj ^ (k + 1) + Real.goldenConj ^ k := by
  calc
    Real.goldenConj ^ (k + 2) = Real.goldenConj ^ k * Real.goldenConj ^ 2 := by ring
    _ = Real.goldenConj ^ k * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
    _ = Real.goldenConj ^ (k + 1) + Real.goldenConj ^ k := by ring

private lemma goldenConj_pow_step {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenConj ^ (n + 1) = Real.goldenConj ^ n + Real.goldenConj ^ (n - 1) := by
  have h := goldenConj_pow_add_two (n - 1)
  rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h

private lemma goldenConj_pow_pos_of_even {k : ℕ} (hk : Even k) : 0 < Real.goldenConj ^ k := by
  obtain ⟨r, rfl⟩ := hk
  rw [pow_add]
  exact mul_self_pos.mpr (pow_ne_zero r Real.goldenConj_ne_zero)

private lemma goldenConj_pow_neg_of_odd {k : ℕ} (hk : Odd k) : Real.goldenConj ^ k < 0 := by
  obtain ⟨r, rfl⟩ := hk
  rw [pow_succ]
  exact mul_neg_of_pos_of_neg (goldenConj_pow_pos_of_even ⟨r, by omega⟩) Real.goldenConj_neg

/-- **Sharp bounded-index conjugate-power inequality on valid Zeckendorf lists.** For every `n ≥ 1`
and every valid Zeckendorf representation `l` whose entries are at most `n`, the alternating sum
`∑_{k ∈ l} ψ^k` is bounded below by `-ψ^2 + (if Odd n then ψ^(n + 1) else ψ^n)` and above by
`-ψ + (if Even n then ψ^(n + 1) else ψ^n)`. -/
theorem IsZeckendorfRep.sum_pow_goldenConj_bounds :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {l : List ℕ}, l.IsZeckendorfRep → (∀ k ∈ l, k ≤ n) →
      -(Real.goldenConj ^ 2) +
          (if Odd n then Real.goldenConj ^ (n + 1) else Real.goldenConj ^ n) ≤
        (l.map fun k ↦ Real.goldenConj ^ k).sum ∧
      (l.map fun k ↦ Real.goldenConj ^ k).sum ≤
        -Real.goldenConj + (if Even n then Real.goldenConj ^ (n + 1) else Real.goldenConj ^ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn l hl hbound
    rcases le_or_gt n 2 with hn2 | hn3
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · cases l with
        | nil =>
          have hodd1 : Odd 1 := ⟨0, rfl⟩
          have hne1 : ¬ Even 1 := by decide
          simp [hodd1, hne1]
        | cons a t =>
          have := hl.two_le_of_mem List.mem_cons_self
          have := hbound a List.mem_cons_self
          omega
      · have hno2 : ¬ Odd 2 := by decide
        have hev2 : Even 2 := ⟨1, rfl⟩
        have hpsi3 : -Real.goldenConj + Real.goldenConj ^ (2 + 1) = Real.goldenConj ^ 2 := by
          have h := goldenConj_pow_step (n := 2) (by decide)
          rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at h
          linarith
        have hpos2 : 0 < Real.goldenConj ^ 2 := goldenConj_pow_pos_of_even hev2
        cases l with
        | nil =>
          simp only [hno2, ↓reduceIte, hev2, List.map_nil, List.sum_nil]
          exact ⟨by linarith, by linarith⟩
        | cons a t =>
          have ha_eq : a = 2 := le_antisymm (hbound a List.mem_cons_self)
            (hl.two_le_of_mem List.mem_cons_self)
          rw [ha_eq] at hl ⊢
          cases t with
          | nil =>
            simp only [hno2, ↓reduceIte, hev2, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            exact ⟨by linarith, by linarith⟩
          | cons b t' =>
            rw [List.isZeckendorfRep_cons_iff] at hl
            have := hl.2.2.two_le_of_mem List.mem_cons_self
            have := hl.2.1 b (by simp); omega
    · have hstep : Real.goldenConj ^ (n + 1) =
          Real.goldenConj ^ n + Real.goldenConj ^ (n - 1) := goldenConj_pow_step (by omega)
      by_cases htop : ∀ k ∈ l, k ≤ n - 1
      · have ihm := ih (n - 1) (by omega) (by omega) hl htop
        rcases Nat.even_or_odd n with hevn | hoddn
        · have hodd_p : Odd (n - 1) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at hevn; omega)
          simp only [hodd_p, ↓reduceIte, Nat.not_even_iff_odd.mpr hodd_p,
            show n - 1 + 1 = n by omega] at ihm
          simp only [Nat.not_odd_iff_even.mpr hevn, ↓reduceIte, hevn]
          have hpos : 0 < Real.goldenConj ^ n := goldenConj_pow_pos_of_even hevn
          exact ⟨ihm.1, by linarith⟩
        · have hev_p : Even (n - 1) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at hoddn; omega)
          simp only [Nat.not_odd_iff_even.mpr hev_p, ↓reduceIte, hev_p,
            show n - 1 + 1 = n by omega] at ihm
          simp only [hoddn, ↓reduceIte, Nat.not_even_iff_odd.mpr hoddn]
          have hneg : Real.goldenConj ^ n < 0 := goldenConj_pow_neg_of_odd hoddn
          exact ⟨by linarith, ihm.2⟩
      · cases l with
        | nil => exact (htop (by simp)).elim
        | cons a t =>
          have hale : a ≤ n := hbound a List.mem_cons_self
          have ht_le_a : ∀ k ∈ t, k + 2 ≤ a := (List.pairwise_cons.mp hl.pairwise_add_two_le).1
          have ha_eq : a = n := by
            by_contra hne
            refine htop fun k hk ↦ ?_
            rcases List.mem_cons.mp hk with rfl | hkt
            · omega
            · have := ht_le_a k hkt; omega
          rw [ha_eq] at hl ht_le_a ⊢
          have iht := ih (n - 2) (by omega) (by omega) hl.of_cons
            (fun k hk ↦ by have := ht_le_a k hk; omega)
          simp only [List.map_cons, List.sum_cons]
          rcases Nat.even_or_odd n with hevn | hoddn
          · have hevn2 : Even (n - 2) := Nat.even_iff.mpr (by rw [Nat.even_iff] at hevn; omega)
            simp only [Nat.not_odd_iff_even.mpr hevn2, ↓reduceIte, hevn2,
              show n - 2 + 1 = n - 1 by omega] at iht
            simp only [Nat.not_odd_iff_even.mpr hevn, ↓reduceIte, hevn]
            have hpos : 0 < Real.goldenConj ^ (n - 2) := goldenConj_pow_pos_of_even hevn2
            exact ⟨by linarith, by linarith⟩
          · have hoddn2 : Odd (n - 2) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at hoddn; omega)
            simp only [hoddn2, ↓reduceIte, Nat.not_even_iff_odd.mpr hoddn2,
              show n - 2 + 1 = n - 1 by omega] at iht
            simp only [hoddn, ↓reduceIte, Nat.not_even_iff_odd.mpr hoddn]
            have hneg : Real.goldenConj ^ (n - 2) < 0 := goldenConj_pow_neg_of_odd hoddn2
            exact ⟨by linarith, by linarith⟩

private lemma exists_upper_bound_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k ∈ l, k ≤ n := by
  cases l with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons a t =>
    have ha2 : 2 ≤ a := hl.two_le_of_mem List.mem_cons_self
    have hgt : ∀ k ∈ t, a > k := (List.pairwise_cons.mp hl.pairwise_gt).1
    refine ⟨a, by omega, fun k hk ↦ ?_⟩
    rcases List.mem_cons.mp hk with rfl | hkt
    · exact le_rfl
    · exact (hgt k hkt).le

/-- Strict lower bound `-(ψ^2) < ∑_{k ∈ l} ψ^k` for any valid Zeckendorf representation `l`. -/
theorem IsZeckendorfRep.neg_goldenConj_sq_lt_sum_pow {l : List ℕ} (hl : l.IsZeckendorfRep) :
    -(Real.goldenConj ^ 2) < (l.map fun k ↦ Real.goldenConj ^ k).sum := by
  obtain ⟨n, hn1, hbound⟩ := exists_upper_bound_of_isZeckendorfRep hl
  have hlo := (hl.sum_pow_goldenConj_bounds hn1 hbound).1
  rcases Nat.even_or_odd n with hevn | hoddn
  · simp only [Nat.not_odd_iff_even.mpr hevn, ↓reduceIte] at hlo
    linarith [goldenConj_pow_pos_of_even hevn]
  · simp only [hoddn, ↓reduceIte] at hlo
    have hevn1 : Even (n + 1) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at hoddn; omega)
    linarith [goldenConj_pow_pos_of_even hevn1]

/-- Strict upper bound `∑_{k ∈ l} ψ^k < -ψ` for any valid Zeckendorf representation `l`. -/
theorem IsZeckendorfRep.sum_pow_goldenConj_lt_neg {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.map fun k ↦ Real.goldenConj ^ k).sum < -Real.goldenConj := by
  obtain ⟨n, hn1, hbound⟩ := exists_upper_bound_of_isZeckendorfRep hl
  have hhi := (hl.sum_pow_goldenConj_bounds hn1 hbound).2
  rcases Nat.even_or_odd n with hevn | hoddn
  · simp only [hevn, ↓reduceIte] at hhi
    have hodd1 : Odd (n + 1) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at hevn; omega)
    linarith [goldenConj_pow_neg_of_odd hodd1]
  · simp only [Nat.not_even_iff_odd.mpr hoddn, ↓reduceIte] at hhi
    linarith [goldenConj_pow_neg_of_odd hoddn]

end List

namespace Nat

private lemma list_fib_succ_sub_goldenRatio_mul (l : List ℕ) :
    ((l.map fun k ↦ fib (k + 1)).sum : ℝ) - Real.goldenRatio * ((l.map fib).sum : ℝ) =
      (l.map fun k ↦ Real.goldenConj ^ k).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [Real.fib_succ_sub_goldenRatio_mul_fib a]

/-- Exact golden-ratio discrepancy formula:
`(fibSuccShift m : ℝ) - φ * m = ∑_{k ∈ m.zeckendorf} ψ^k`. -/
theorem fibSuccShift_sub_goldenRatio_mul (m : ℕ) :
    (fibSuccShift m : ℝ) - Real.goldenRatio * (m : ℝ) =
      (m.zeckendorf.map fun k ↦ Real.goldenConj ^ k).sum := by
  have h := list_fib_succ_sub_goldenRatio_mul m.zeckendorf
  rwa [← fibSuccShift_def, sum_zeckendorf_fib] at h

/-- Strict lower golden-ratio discrepancy bound `φ - 2 < fibSuccShift m - φ * m`. -/
theorem goldenRatio_sub_two_lt_fibSuccShift_sub_mul (m : ℕ) :
    Real.goldenRatio - 2 < (fibSuccShift m : ℝ) - Real.goldenRatio * (m : ℝ) := by
  rw [fibSuccShift_sub_goldenRatio_mul]
  linarith [(isZeckendorfRep_zeckendorf m).neg_goldenConj_sq_lt_sum_pow,
    Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]

/-- Strict upper golden-ratio discrepancy bound `fibSuccShift m - φ * m < φ - 1`. -/
theorem fibSuccShift_sub_goldenRatio_mul_lt (m : ℕ) :
    (fibSuccShift m : ℝ) - Real.goldenRatio * (m : ℝ) < Real.goldenRatio - 1 := by
  rw [fibSuccShift_sub_goldenRatio_mul]
  linarith [(isZeckendorfRep_zeckendorf m).sum_pow_goldenConj_lt_neg,
    Real.goldenRatio_add_goldenConj]

end Nat

/-! ### Wythoff–Beatty Closed Forms and Shift Dualities -/

namespace Beatty

/-- Closed form for the lower Wythoff–Beatty sequence at successor indices:
`natSeq Real.goldenRatio (n + 1) = Nat.fibSuccShift n + 1`. -/
theorem natSeq_goldenRatio_succ (n : ℕ) :
    natSeq Real.goldenRatio (n + 1) = Nat.fibSuccShift n + 1 := by
  rw [natSeq_def, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)]
  have hlo := Nat.goldenRatio_sub_two_lt_fibSuccShift_sub_mul n
  have hhi := Nat.fibSuccShift_sub_goldenRatio_mul_lt n
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Closed form for the lower Wythoff–Beatty sequence at positive indices `1 ≤ n`:
`natSeq Real.goldenRatio n = Nat.fibSuccShift (n - 1) + 1`. -/
theorem natSeq_goldenRatio_of_pos {n : ℕ} (hn : 1 ≤ n) :
    natSeq Real.goldenRatio n = Nat.fibSuccShift (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using natSeq_goldenRatio_succ m

/-- Closed form for the Beatty sequence of $\varphi^{-1}$ at successor indices:
`natSeq Real.goldenRatio⁻¹ (n + 1) = Nat.fibPredShift n`. -/
theorem natSeq_inv_goldenRatio_succ (n : ℕ) :
    natSeq Real.goldenRatio⁻¹ (n + 1) = Nat.fibPredShift n := by
  have hinv_pos : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hinv_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have hsplit : (Nat.fibSuccShift n : ℝ) = (n : ℝ) + (Nat.fibPredShift n : ℝ) := by
    exact_mod_cast Nat.fibSuccShift_eq_add_fibPredShift n
  have hlo := Nat.goldenRatio_sub_two_lt_fibSuccShift_sub_mul n
  have hhi := Nat.fibSuccShift_sub_goldenRatio_mul_lt n
  rw [natSeq_def, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hinv_pos), hinv_eq]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Subtraction identity relating the Beatty sequences of $\varphi^{-1}$ and $\varphi$ for `1 ≤ n`:
`natSeq Real.goldenRatio⁻¹ n = natSeq Real.goldenRatio n - n`. -/
theorem natSeq_inv_goldenRatio_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    natSeq Real.goldenRatio⁻¹ n = natSeq Real.goldenRatio n - n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [natSeq_inv_goldenRatio_succ, natSeq_goldenRatio_succ, Nat.add_sub_add_right,
    Nat.fibSuccShift_sub_self]

/-- Unconditional additive decomposition `natSeq φ n = natSeq φ⁻¹ n + n` for all `n : ℕ`. -/
theorem natSeq_goldenRatio_eq_add_inv (n : ℕ) :
    natSeq Real.goldenRatio n = natSeq Real.goldenRatio⁻¹ n + n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [natSeq_goldenRatio_succ, natSeq_inv_goldenRatio_succ, Nat.fibSuccShift_eq_add_fibPredShift]
    omega

end Beatty

namespace Nat

/-- `fibPredShift` is monotone on `ℕ`. -/
theorem fibPredShift_mono : Monotone Nat.fibPredShift := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hlt : fibSuccShift n < fibSuccShift (n + 1) := fibSuccShift_strictMono (Nat.lt_succ_self n)
  rw [fibSuccShift_eq_add_fibPredShift, fibSuccShift_eq_add_fibPredShift] at hlt
  omega

/-- Every unit increment `n ↦ n + 1` increases `fibPredShift` by either `0` or `1`. -/
theorem fibPredShift_succ_eq_or (n : ℕ) :
    Nat.fibPredShift (n + 1) = Nat.fibPredShift n ∨
      Nat.fibPredShift (n + 1) = Nat.fibPredShift n + 1 := by
  have hle : fibPredShift n ≤ fibPredShift (n + 1) := fibPredShift_mono (Nat.le_succ n)
  have hlo := goldenRatio_sub_two_lt_fibSuccShift_sub_mul n
  have hhi := fibSuccShift_sub_goldenRatio_mul_lt (n + 1)
  have hphi2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hdiff_real : (fibSuccShift (n + 1) : ℝ) < (fibSuccShift n : ℝ) + 3 := by
    push_cast at hhi
    linarith
  have hdiff_nat : fibSuccShift (n + 1) < fibSuccShift n + 3 := by exact_mod_cast hdiff_real
  rw [fibSuccShift_eq_add_fibPredShift (n + 1), fibSuccShift_eq_add_fibPredShift n] at hdiff_nat
  omega

/-- For every natural number `n`, `fibPredShift n ≤ n`. -/
theorem fibPredShift_le (n : ℕ) : Nat.fibPredShift n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rcases fibPredShift_succ_eq_or n with h | h <;> omega

/-- Unconditional carry-absorbing identity $\tau(\sigma(m) + 1) = m + 1$ for all $m \in \mathbb{N}$
(including when $2 \in Z(m)$ triggers a Zeckendorf carry cascade in $\sigma(m) + 1$). -/
theorem fibPredShift_fibSuccShift_add_one (m : ℕ) :
    Nat.fibPredShift (Nat.fibSuccShift m + 1) = m + 1 := by
  rw [← Beatty.natSeq_inv_goldenRatio_succ (fibSuccShift m + 1), Beatty.natSeq_def]
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hinv_lt_one : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hlo := goldenRatio_sub_two_lt_fibSuccShift_sub_mul m
  have hhi := fibSuccShift_sub_goldenRatio_mul_lt m
  have hmul_lo : ((m : ℝ) + 1) * Real.goldenRatio < (fibSuccShift m : ℝ) + 2 := by linarith
  have hmul_hi : (fibSuccShift m : ℝ) + 2 < ((m : ℝ) + 1) * Real.goldenRatio + 1 := by linarith
  have hdiv_lo : (m : ℝ) + 1 < ((fibSuccShift m : ℝ) + 2) * Real.goldenRatio⁻¹ := by
    have h := mul_lt_mul_of_pos_right hmul_lo hinv_pos
    rwa [mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one] at h
  have hdiv_hi : ((fibSuccShift m : ℝ) + 2) * Real.goldenRatio⁻¹ < (m : ℝ) + 2 := by
    have h := mul_lt_mul_of_pos_right hmul_hi hinv_pos
    have h1 : (((m : ℝ) + 1) * Real.goldenRatio + 1) * Real.goldenRatio⁻¹ =
        (m : ℝ) + 1 + Real.goldenRatio⁻¹ := by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one, one_mul]
    linarith
  rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hinv_pos.le)]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Unconditional carry-absorbing identity $\sigma(\sigma(m) + 1) = \sigma(m) + m + 2$ for all
$m \in \mathbb{N}$. -/
theorem fibSuccShift_fibSuccShift_add_one (m : ℕ) :
    Nat.fibSuccShift (Nat.fibSuccShift m + 1) = Nat.fibSuccShift m + m + 2 := by
  rw [fibSuccShift_eq_add_fibPredShift (fibSuccShift m + 1), fibPredShift_fibSuccShift_add_one]
  omega

/-- When `2 ∉ n.zeckendorf`, `fibSuccShift` is a right inverse to `fibPredShift`:
`fibSuccShift (fibPredShift n) = n`. -/
theorem fibSuccShift_fibPredShift_of_two_notMem {n : ℕ} (h2 : 2 ∉ n.zeckendorf) :
    Nat.fibSuccShift (Nat.fibPredShift n) = n := by
  obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr h2
  rw [fibPredShift_fibSuccShift]

/-- When `2 ∉ m.zeckendorf`, `fibSuccShift (m + 1) = fibSuccShift m + 2`. -/
theorem fibSuccShift_add_one_of_two_notMem {m : ℕ} (h2 : 2 ∉ m.zeckendorf) :
    Nat.fibSuccShift (m + 1) = Nat.fibSuccShift m + 2 := by
  obtain ⟨r, rfl⟩ := mem_range_fibSuccShift_iff.mpr h2
  rw [fibSuccShift_fibSuccShift_add_one, fibSuccShift_fibSuccShift]

/-- When `2 ∉ m.zeckendorf`, `fibPredShift (m + 1) = fibPredShift m + 1`. -/
theorem fibPredShift_add_one_of_two_notMem {m : ℕ} (h2 : 2 ∉ m.zeckendorf) :
    Nat.fibPredShift (m + 1) = Nat.fibPredShift m + 1 := by
  have h := fibSuccShift_add_one_of_two_notMem h2
  rw [fibSuccShift_eq_add_fibPredShift (m + 1), fibSuccShift_eq_add_fibPredShift m] at h
  omega

private lemma eq_append_two_of_two_mem_isZeckendorfRep {l : List ℕ}
    (hl : l.IsZeckendorfRep) (h2 : 2 ∈ l) :
    ∃ l₀ : List ℕ, l = l₀ ++ [2] ∧ l₀.IsZeckendorfRep ∧ ∀ j ∈ l₀, 4 ≤ j := by
  induction l with
  | nil => simp at h2
  | cons a t ih =>
    have hpair : ∀ y ∈ t, y + 2 ≤ a := (List.pairwise_cons.mp hl.pairwise_add_two_le).1
    have ht : t.IsZeckendorfRep := hl.of_cons
    rcases List.mem_cons.mp h2 with rfl | h2t
    · cases t with
      | nil => exact ⟨[], rfl, List.IsZeckendorfRep_nil, by simp⟩
      | cons b t' =>
        have := ht.two_le_of_mem List.mem_cons_self
        have := hpair b List.mem_cons_self
        omega
    · obtain ⟨l₀, rfl, hl₀, h4⟩ := ih ht h2t
      have ha4 : 4 ≤ a := hpair 2 h2t
      have hal₀ : (a :: l₀).IsZeckendorfRep := by
        rw [List.isZeckendorfRep_cons_iff]
        exact ⟨by omega,
          fun b hb ↦ hpair b (List.mem_append_left [2] (List.mem_of_mem_head? hb)), hl₀⟩
      refine ⟨a :: l₀, rfl, hal₀, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjl₀
      · exact ha4
      · exact h4 j hjl₀

/-- When `2 ∈ n.zeckendorf`, composing `fibSuccShift` after `fibPredShift` overshoots `n` by `1`:
`fibSuccShift (fibPredShift n) = n + 1`. -/
theorem fibSuccShift_fibPredShift_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    Nat.fibSuccShift (Nat.fibPredShift n) = n + 1 := by
  obtain ⟨l₀, hl₀_eq, hl₀_rep, h4⟩ :=
    eq_append_two_of_two_mem_isZeckendorfRep (isZeckendorfRep_zeckendorf n) h2
  let k : ℕ := (l₀.map fib).sum
  have hk_zeck : k.zeckendorf = l₀ := zeckendorf_sum_fib hl₀_rep
  have hn_eq : n = k + 1 := by
    have hsum := sum_zeckendorf_fib n
    rw [hl₀_eq, List.map_append, List.sum_append] at hsum
    exact hsum.symm
  have hk_not2 : 2 ∉ k.zeckendorf := fun hmem ↦ by
    have := h4 2 (hk_zeck ▸ hmem); omega
  obtain ⟨m, hm_eq⟩ := mem_range_fibSuccShift_iff.mpr hk_not2
  have hm_not2 : 2 ∉ m.zeckendorf := fun hmem ↦ by
    have h3 : 3 ∈ l₀ := by
      rw [← hk_zeck, ← hm_eq, zeckendorf_fibSuccShift, List.mem_map]
      exact ⟨2, hmem, rfl⟩
    have := h4 3 h3; omega
  rw [hn_eq, ← hm_eq, fibPredShift_fibSuccShift_add_one,
    fibSuccShift_add_one_of_two_notMem hm_not2]

/-- When `2 ∈ m.zeckendorf`, `fibPredShift (m + 1) = fibPredShift m`. -/
theorem fibPredShift_add_one_of_two_mem {m : ℕ} (h2 : 2 ∈ m.zeckendorf) :
    Nat.fibPredShift (m + 1) = Nat.fibPredShift m := by
  rw [← fibSuccShift_fibPredShift_of_two_mem h2, fibPredShift_fibSuccShift]

/-- When `2 ∈ m.zeckendorf`, `fibSuccShift (m + 1) = fibSuccShift m + 1`. -/
theorem fibSuccShift_add_one_of_two_mem {m : ℕ} (h2 : 2 ∈ m.zeckendorf) :
    Nat.fibSuccShift (m + 1) = Nat.fibSuccShift m + 1 := by
  rw [fibSuccShift_eq_add_fibPredShift (m + 1), fibSuccShift_eq_add_fibPredShift m,
    fibPredShift_add_one_of_two_mem h2]
  omega

end Nat

namespace Beatty

/-- Closed form for the upper Wythoff–Beatty sequence at successor indices:
`natSeq (Real.goldenRatio ^ 2) (n + 1) = Nat.fibSuccShift n + n + 2`. -/
theorem natSeq_goldenRatio_sq_succ (n : ℕ) :
    natSeq (Real.goldenRatio ^ 2) (n + 1) = Nat.fibSuccShift n + n + 2 := by
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_succ]
  omega

/-- Every upper Wythoff–Beatty term is the Fibonacci successor shift of the corresponding lower
Wythoff–Beatty term:
`natSeq (Real.goldenRatio ^ 2) n = Nat.fibSuccShift (natSeq Real.goldenRatio n)`. -/
theorem natSeq_goldenRatio_sq_eq_fibSuccShift (n : ℕ) :
    natSeq (Real.goldenRatio ^ 2) n = Nat.fibSuccShift (natSeq Real.goldenRatio n) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [natSeq_goldenRatio_sq_succ, natSeq_goldenRatio_succ,
      Nat.fibSuccShift_fibSuccShift_add_one]

/-- `Nat.fibPredShift` is a left inverse to the lower Wythoff–Beatty sequence on all of `ℕ`:
`Nat.fibPredShift (natSeq Real.goldenRatio n) = n`. -/
theorem fibPredShift_natSeq_goldenRatio (n : ℕ) :
    Nat.fibPredShift (natSeq Real.goldenRatio n) = n := by
  cases n with
  | zero => simp
  | succ m => rw [natSeq_goldenRatio_succ, Nat.fibPredShift_fibSuccShift_add_one]

/-- `Nat.fibPredShift` maps each upper Wythoff–Beatty term to its companion lower Wythoff–Beatty
term: `Nat.fibPredShift (natSeq (Real.goldenRatio ^ 2) n) = natSeq Real.goldenRatio n`. -/
theorem fibPredShift_natSeq_goldenRatio_sq (n : ℕ) :
    Nat.fibPredShift (natSeq (Real.goldenRatio ^ 2) n) = natSeq Real.goldenRatio n := by
  rw [natSeq_goldenRatio_sq_eq_fibSuccShift, Nat.fibPredShift_fibSuccShift]

/-- On the lower Wythoff set, the complementary Beatty index agrees with `Nat.fibPredShift`. -/
theorem index_goldenRatio_of_mem_lower {x : ℕ}
    (hx : x ∈ natSeq Real.goldenRatio '' Set.Ioi 0) :
    index Real.goldenRatio (Real.goldenRatio ^ 2) x = Nat.fibPredShift x := by
  rcases hx with ⟨n, _, rfl⟩
  rw [index_natSeq_left holderConjugate_goldenRatio Real.goldenRatio_irrational,
    fibPredShift_natSeq_goldenRatio]

/-- On the upper Wythoff set, the complementary Beatty index agrees with the two-fold iterate of
`Nat.fibPredShift`. -/
theorem index_goldenRatio_of_mem_upper {x : ℕ}
    (hx : x ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :
    index Real.goldenRatio (Real.goldenRatio ^ 2) x =
      Nat.fibPredShift (Nat.fibPredShift x) := by
  rcases hx with ⟨n, _, rfl⟩
  rw [index_natSeq_right holderConjugate_goldenRatio Real.goldenRatio_irrational,
    fibPredShift_natSeq_goldenRatio_sq, fibPredShift_natSeq_goldenRatio]

/-! ### Zeckendorf Parity Characterization and Fibonacci Wythoff Pairs -/

private lemma wythoff_zeckendorf_getLast_parity :
    ∀ {x : ℕ}, 1 ≤ x →
      (x ∈ natSeq Real.goldenRatio '' Set.Ioi 0 → ∀ k ∈ x.zeckendorf.getLast?, Even k) ∧
      (x ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 → ∀ k ∈ x.zeckendorf.getLast?, Odd k) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn, hnx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [natSeq_goldenRatio_succ] at hnx
      subst hnx
      by_cases h2 : 2 ∈ m.zeckendorf
      · have heq : Nat.fibSuccShift m + 1 = Nat.fibSuccShift (m + 1) :=
          (Nat.fibSuccShift_add_one_of_two_mem h2).symm
        have hlt : m + 1 < Nat.fibSuccShift m + 1 :=
          heq ▸ Nat.lt_fibSuccShift (Nat.le_add_left 1 m)
        have hmem_union : m + 1 ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
            natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
          rw [natSeq_pos_union holderConjugate_goldenRatio Real.goldenRatio_irrational]
          exact Nat.succ_pos m
        have hnot_lower : m + 1 ∉ natSeq Real.goldenRatio '' Set.Ioi 0 := by
          rintro ⟨r, hr, hrm⟩
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
          rw [natSeq_goldenRatio_succ] at hrm
          exact (Nat.mem_range_fibSuccShift_iff.mp ⟨q, by omega⟩) h2
        have ihm := (ih (m + 1) hlt (Nat.le_add_left 1 m)).2 (hmem_union.resolve_left hnot_lower)
        intro k hk
        rw [heq, Nat.zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def,
          Option.map_eq_some_iff] at hk
        rcases hk with ⟨k₀, hk₀, rfl⟩
        have hodd : Odd k₀ := ihm k₀ hk₀
        exact Nat.even_iff.mpr (by rw [Nat.odd_iff] at hodd; omega)
      · intro k hk
        rw [Nat.zeckendorf_fibSuccShift_add_one h2, List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton, Option.mem_some_iff] at hk
        exact hk ▸ ⟨1, rfl⟩
    · rintro ⟨n, hn, hnx⟩
      rw [natSeq_goldenRatio_sq_eq_fibSuccShift] at hnx
      subst hnx
      have ha_pos : 1 ≤ natSeq Real.goldenRatio n := natSeq_pos Real.one_lt_goldenRatio.le hn
      have ha_lt : natSeq Real.goldenRatio n < Nat.fibSuccShift (natSeq Real.goldenRatio n) :=
        Nat.lt_fibSuccShift ha_pos
      have iha := (ih (natSeq Real.goldenRatio n) ha_lt ha_pos).1 ⟨n, hn, rfl⟩
      intro k hk
      rw [Nat.zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def,
        Option.map_eq_some_iff] at hk
      rcases hk with ⟨k₀, hk₀, rfl⟩
      have heven : Even k₀ := iha k₀ hk₀
      exact Nat.odd_iff.mpr (by rw [Nat.even_iff] at heven; omega)

private lemma list_exists_mem_getLast : ∀ {l : List ℕ}, l ≠ [] → ∃ k₀ : ℕ, k₀ ∈ l.getLast?
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨k₀, hk₀⟩ := list_exists_mem_getLast (List.cons_ne_nil b t)
    exact ⟨k₀, by simpa using hk₀⟩

private lemma exists_mem_zeckendorf_getLast_of_pos {x : ℕ} (hx : 1 ≤ x) :
    ∃ k₀ : ℕ, k₀ ∈ x.zeckendorf.getLast? := by
  refine list_exists_mem_getLast fun hemp ↦ ?_
  have hsum := Nat.sum_zeckendorf_fib x
  rw [hemp] at hsum
  simp only [List.map_nil, List.sum_nil] at hsum
  omega

/-- **Zeckendorf parity characterization of the lower Wythoff set.** A positive integer `1 ≤ x`
belongs to `natSeq Real.goldenRatio '' Set.Ioi 0` if and only if the least (terminal) index in its
Zeckendorf representation `x.zeckendorf` is even. -/
theorem mem_natSeq_goldenRatio_pos_iff {x : ℕ} (hx : 1 ≤ x) :
    x ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ↔ ∀ k ∈ x.zeckendorf.getLast?, Even k := by
  refine ⟨(wythoff_zeckendorf_getLast_parity hx).1, fun heven ↦ ?_⟩
  have hcov : x ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_pos_union holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact hx
  rcases hcov with hL | hU
  · exact hL
  · obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos hx
    exact False.elim ((Nat.not_odd_iff_even.mpr (heven k₀ hk₀))
      ((wythoff_zeckendorf_getLast_parity hx).2 hU k₀ hk₀))

/-- **Zeckendorf parity characterization of the upper Wythoff set.** A positive integer `1 ≤ x`
belongs to `natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0` if and only if the least (terminal) index
in its Zeckendorf representation `x.zeckendorf` is odd. -/
theorem mem_natSeq_goldenRatio_sq_pos_iff {x : ℕ} (hx : 1 ≤ x) :
    x ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 ↔ ∀ k ∈ x.zeckendorf.getLast?, Odd k := by
  refine ⟨(wythoff_zeckendorf_getLast_parity hx).2, fun hodd ↦ ?_⟩
  have hcov : x ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_pos_union holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact hx
  rcases hcov with hL | hU
  · obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos hx
    exact False.elim ((Nat.not_odd_iff_even.mpr
      ((wythoff_zeckendorf_getLast_parity hx).1 hL k₀ hk₀)) (hodd k₀ hk₀))
  · exact hU

/-- First positive lower Wythoff number: `natSeq Real.goldenRatio 1 = 1`. -/
theorem natSeq_goldenRatio_one : natSeq Real.goldenRatio 1 = 1 := by
  simpa using natSeq_goldenRatio_succ 0

/-- First positive upper Wythoff number: `natSeq (Real.goldenRatio ^ 2) 1 = 2`. -/
theorem natSeq_goldenRatio_sq_one : natSeq (Real.goldenRatio ^ 2) 1 = 2 := by
  simpa using natSeq_goldenRatio_sq_succ 0

/-- At every odd Fibonacci index `Nat.fib (2 * m + 1)` (`1 ≤ m`), the lower Wythoff–Beatty term is
`Nat.fib (2 * m + 2)`. -/
theorem natSeq_goldenRatio_fib_odd {m : ℕ} (hm : 1 ≤ m) :
    natSeq Real.goldenRatio (Nat.fib (2 * m + 1)) = Nat.fib (2 * m + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hpos : 1 ≤ Nat.fib (2 * (k + 1) + 1) := Nat.fib_pos.mpr (by omega)
  rw [natSeq_goldenRatio_of_pos hpos, Nat.fibSuccShift_eq_add_fibPredShift,
    Nat.fibPredShift_fib_two_mul_add_one_sub_one]
  have hstep : Nat.fib (2 * (k + 1) + 2) =
      Nat.fib (2 * (k + 1)) + Nat.fib (2 * (k + 1) + 1) := by
    rw [show 2 * (k + 1) + 2 = (2 * (k + 1)) + 2 by omega]
    exact Nat.fib_add_two
  omega

/-- At every odd Fibonacci index `Nat.fib (2 * m + 1)` (`1 ≤ m`), the upper Wythoff–Beatty term is
`Nat.fib (2 * m + 3)`. -/
theorem natSeq_goldenRatio_sq_fib_odd {m : ℕ} (hm : 1 ≤ m) :
    natSeq (Real.goldenRatio ^ 2) (Nat.fib (2 * m + 1)) = Nat.fib (2 * m + 3) := by
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_fib_odd hm]
  have hstep : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega]
    exact Nat.fib_add_two
  omega

/-- At every even Fibonacci index `Nat.fib (2 * m)` (`2 ≤ m`), the lower Wythoff–Beatty term is
`Nat.fib (2 * m + 1) - 1`. -/
theorem natSeq_goldenRatio_fib_even {m : ℕ} (hm : 2 ≤ m) :
    natSeq Real.goldenRatio (Nat.fib (2 * m)) = Nat.fib (2 * m + 1) - 1 := by
  have hm1 : 1 ≤ m := by omega
  have hpos : 1 ≤ Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
  have hpos_pred : 1 ≤ Nat.fib (2 * m - 1) := Nat.fib_pos.mpr (by omega)
  rw [natSeq_goldenRatio_of_pos hpos, Nat.fibSuccShift_eq_add_fibPredShift,
    Nat.fibPredShift_fib_two_mul_sub_one hm1]
  have hstep : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
    rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, show 2 * m = (2 * m - 1) + 1 by omega]
    exact Nat.fib_add_two
  omega

/-- At every even Fibonacci index `Nat.fib (2 * m)` (`2 ≤ m`), the upper Wythoff–Beatty term is
`Nat.fib (2 * m + 2) - 1`. -/
theorem natSeq_goldenRatio_sq_fib_even {m : ℕ} (hm : 2 ≤ m) :
    natSeq (Real.goldenRatio ^ 2) (Nat.fib (2 * m)) = Nat.fib (2 * m + 2) - 1 := by
  have hpos : 1 ≤ Nat.fib (2 * m + 1) := Nat.fib_pos.mpr (by omega)
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_fib_even hm]
  have hstep : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
  omega

end Beatty

/-! ### Boundary Sharpness and Carry-Cascade Witnesses -/

namespace Nat

/-- Sharpness witness for `zeckendorf_fibSuccShift_add_one`: at `n = 1`, `2 ∈ (1 : ℕ).zeckendorf`
triggers the Fibonacci carry `fib 3 + fib 2 = fib 4`, so `(fibSuccShift 1 + 1).zeckendorf = [4]`
differs from `(1 : ℕ).zeckendorf.map (· + 1) ++ [2] = [3, 2]`. -/
theorem zeckendorf_fibSuccShift_add_one_counterexample :
    2 ∈ (1 : ℕ).zeckendorf ∧
      (fibSuccShift 1 + 1).zeckendorf = [4] ∧
      (fibSuccShift 1 + 1).zeckendorf ≠ (1 : ℕ).zeckendorf.map (· + 1) ++ [2] := by
  have hz1 : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) (by decide)
  have hs1 : fibSuccShift 1 = 2 := fibSuccShift_fib (k := 2) (by decide)
  have hz3 : (3 : ℕ).zeckendorf = [4] := zeckendorf_fib (k := 4) (by decide)
  rw [hs1, show (2 + 1 : ℕ) = 3 from rfl, hz3, hz1]
  decide

end Nat

namespace Beatty

/-- Sharpness witness for the positivity hypothesis `1 ≤ x` in `mem_natSeq_goldenRatio_pos_iff` and
`mem_natSeq_goldenRatio_sq_pos_iff`: at `x = 0`, `(0 : ℕ).zeckendorf = []` satisfies both terminal
parity predicates vacuously while `0` lies in neither positive Beatty image. -/
theorem zero_notMem_natSeq_goldenRatio_pos_sharpness :
    0 ∉ natSeq Real.goldenRatio '' Set.Ioi 0 ∧
      0 ∉ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 ∧
      (∀ k ∈ (0 : ℕ).zeckendorf.getLast?, Even k) ∧
      (∀ k ∈ (0 : ℕ).zeckendorf.getLast?, Odd k) := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · rintro ⟨m, hm, hm0⟩
    exact (natSeq_pos Real.one_lt_goldenRatio.le hm).ne' hm0
  · rintro ⟨m, hm, hm0⟩
    exact (natSeq_pos holderConjugate_goldenRatio.symm.lt.le hm).ne' hm0

/-- Concrete multi-summand cascade and parity witness at `n = 4` (`4 = fib 4 + fib 2`):
`(4 : ℕ).zeckendorf = [4, 2]`, `fibPredShift 4 = 3`, `fibSuccShift 4 = 7` lies in the upper
Wythoff set (`7.zeckendorf = [5, 3]` ends in `3`), while `natSeq φ 5 = 8` lies in the lower
Wythoff set via the two-step carry `7 + 1 = 8 = fib 6` (`8.zeckendorf = [6]` ends in `6`). -/
theorem wythoff_cascade_four_witness :
    (4 : ℕ).zeckendorf = [4, 2] ∧
      Nat.fibPredShift 4 = 3 ∧
      Nat.fibSuccShift 4 = 7 ∧
      Nat.fibSuccShift (Nat.fibPredShift 4) = 5 ∧
      natSeq Real.goldenRatio 5 = 8 ∧
      natSeq (Real.goldenRatio ^ 2) 5 = 13 ∧
      4 ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∧
      7 ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
  have hrep42 : ([4, 2] : List ℕ).IsZeckendorfRep := by
    rw [List.isZeckendorfRep_cons_iff]
    exact ⟨by decide, by simp, List.isZeckendorfRep_singleton_iff.mpr (by decide)⟩
  have hz4 : (4 : ℕ).zeckendorf = [4, 2] := by
    have hsum : (([4, 2] : List ℕ).map Nat.fib).sum = 4 := rfl
    exact hsum ▸ Nat.zeckendorf_sum_fib hrep42
  have hp4 : Nat.fibPredShift 4 = 3 := by rw [Nat.fibPredShift_def, hz4]; rfl
  have hs4 : Nat.fibSuccShift 4 = 7 := by rw [Nat.fibSuccShift_def, hz4]; rfl
  have hsp4 : Nat.fibSuccShift (Nat.fibPredShift 4) = 5 :=
    Nat.fibSuccShift_fibPredShift_of_two_mem (by rw [hz4]; simp)
  have hlower5 : natSeq Real.goldenRatio 5 = 8 :=
    natSeq_goldenRatio_fib_odd (m := 2) (by decide)
  have hupper5 : natSeq (Real.goldenRatio ^ 2) 5 = 13 :=
    natSeq_goldenRatio_sq_fib_odd (m := 2) (by decide)
  have h4mem : 4 ∈ natSeq Real.goldenRatio '' Set.Ioi 0 := by
    rw [mem_natSeq_goldenRatio_pos_iff (by decide), hz4]
    decide
  have h7mem : 7 ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [mem_natSeq_goldenRatio_sq_pos_iff (by decide)]
    have hz7 : (7 : ℕ).zeckendorf = [5, 3] := by
      rw [← hs4, Nat.zeckendorf_fibSuccShift, hz4]
      rfl
    rw [hz7]
    decide
  exact ⟨hz4, hp4, hs4, hsp4, hlower5, hupper5, h4mem, h7mem⟩

end Beatty
