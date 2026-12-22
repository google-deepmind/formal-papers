/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Vandermonde
public import TauCeti.Probability.MarkovChain.Recurrence

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import TauCeti.Probability.MarkovChain.Occupation

/-!
# Multinomial Return Decay and Pólya's Dimension Theorem on Integer Lattices

Building on the lattice walk kernel `latticeWalk d` and balanced-sign coordinate-profile
decomposition in `PaperLib.Probability.RandomWalk.LatticeWalk`, we establish the trinomial and
multinomial `ℓ²` concentration bounds above dimension two (`(n + 1) ^ (-3 / 2)` return decay for
`3 ≤ d`), prove Pólya's 1921 dimension recurrence dichotomy (`d ≤ 2` vs `3 ≤ d`) and the
almost-sure visit dichotomy, establish universal null recurrence and nonexistence of nonzero finite
invariant measures across all dimensions `d ≥ 1`, and exhibit explicit dimensional separation
witnesses contrasting `d = 2` and `d = 3`.

## Main results

- `PaperLib.ProbabilityTheory.coordProfileProb_three_le`,
  `PaperLib.ProbabilityTheory.tsum_coordProfileProb_three_sq_le`: trinomial concentration bounds
  `coordProfileProb 3 n k ≤ 3 / (n + 1)` and `∑' k, coordProfileProb 3 n k ^ 2 ≤ 3 / (n + 1)`.
- `PaperLib.ProbabilityTheory.tsum_coordProfileProb_sq_le`,
  `PaperLib.ProbabilityTheory.latticeWalk_pow_two_mul_real_self_le_div_rpow`: multinomial `ℓ²`
  decay `∑' k, coordProfileProb d n k ^ 2 ≤ d / (n + 1)` and spatial return bound
  `((latticeWalk d ^ (2 * n)) x).real {x} ≤ d / (n + 1) ^ (3 / 2)` for `3 ≤ d`.
- `PaperLib.ProbabilityTheory.latticeWalk_tsum_pow_apply_self_eq_top_iff`,
  `PaperLib.ProbabilityTheory.latticeWalk_tsum_pow_apply_self_lt_top_iff`,
  `PaperLib.ProbabilityTheory.latticeWalk_isRecurrent_iff`,
  `PaperLib.ProbabilityTheory.latticeWalk_isTransient_iff`: Pólya's Green-series and
  recurrence/transience characterizations (`d ≤ 2` vs `3 ≤ d`).
- `PaperLib.ProbabilityTheory.latticeWalk_ae_forall_infinite_visits`,
  `PaperLib.ProbabilityTheory.latticeWalk_ae_forall_finite_visits`: almost-sure infinite vs finite
  visit dichotomy for every lattice point.
- `PaperLib.ProbabilityTheory.tendsto_latticeWalk_pow_real_self`,
  `PaperLib.ProbabilityTheory.latticeWalk_meanReturnTime_eq_top`,
  `PaperLib.ProbabilityTheory.latticeWalk_eq_zero_of_invariant`: universal return-probability
  decay, infinite mean positive return time, and nonexistence of nonzero finite invariant measures
  across all dimensions `d ≥ 1`.
- `PaperLib.ProbabilityTheory.latticeWalk_two_isRecurrent_zero`,
  `PaperLib.ProbabilityTheory.latticeWalk_three_isTransient_zero`,
  `PaperLib.ProbabilityTheory.latticeWalk_three_tsum_pow_zero_lt_top`,
  `PaperLib.ProbabilityTheory.latticeWalk_three_escape_prob_pos`: explicit threshold witnesses at
  `d = 2` and `d = 3`.

## Implementation notes

## References

- G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. **84** (1921), 149–160, `DOI: 10.1007/bf01458701`.
- K. L. Chung and W. H. J. Fuchs, *On the distribution of values of sums of random variables*,
  Mem. Amer. Math. Soc. **6** (1951), `DOI: 10.1090/memo/0006`.
- F. Spitzer, *Principles of Random Walk*, Springer, 1964, `DOI: 10.1007/978-1-4684-6257-9`.
- G. F. Lawler, *Intersections of Random Walks*, Birkhäuser, 1991,
  `DOI: 10.1007/978-1-4612-0771-9`.
* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).

## Tags

random walk, integer lattice, Pólya theorem, recurrence, transience, null recurrence
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal Finset

namespace PaperLib.ProbabilityTheory

/-! ### Multinomial Concentration and Three-Halves Return Decay Above Dimension Two
-/

section MultinomialDecay

private lemma balanced_three_factorial_le_aux (n : ℕ) :
    ∀ S : ℕ, ∀ a b c : ℕ, a + b + c = n → a ^ 2 + b ^ 2 + c ^ 2 = S →
      (n / 3).factorial ^ (3 - n % 3) * (n / 3 + 1).factorial ^ (n % 3) ≤
        a.factorial * b.factorial * c.factorial := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro a b c habc hS
    have hshift : ∀ x y z : ℕ, x + y + z = n → x ^ 2 + y ^ 2 + z ^ 2 = S → y + 2 ≤ x →
        (n / 3).factorial ^ (3 - n % 3) * (n / 3 + 1).factorial ^ (n % 3) ≤
          x.factorial * y.factorial * z.factorial := by
      intro x y z hxyz hSq hxy
      obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      have hlt : x' ^ 2 + (y + 1) ^ 2 + z ^ 2 < S := by nlinarith
      have hfact : x'.factorial * (y + 1).factorial ≤ (x' + 1).factorial * y.factorial := by
        simp only [Nat.factorial_succ]
        calc x'.factorial * ((y + 1) * y.factorial)
            = (y + 1) * (x'.factorial * y.factorial) := by ring
          _ ≤ (x' + 1) * (x'.factorial * y.factorial) := Nat.mul_le_mul_right _ (by omega)
          _ = (x' + 1) * x'.factorial * y.factorial := by ring
      exact (ih _ hlt x' (y + 1) z (by omega) rfl).trans (Nat.mul_le_mul_right _ hfact)
    by_cases hab : b + 2 ≤ a
    · exact hshift a b c habc hS hab
    · by_cases hba : a + 2 ≤ b
      · simpa [mul_comm, mul_left_comm, mul_assoc] using
          hshift b a c (by omega) (by linarith) hba
      · by_cases hbc : c + 2 ≤ b
        · simpa [mul_comm, mul_left_comm, mul_assoc] using
            hshift b c a (by omega) (by linarith) hbc
        · by_cases hcb : b + 2 ≤ c
          · simpa [mul_comm, mul_left_comm, mul_assoc] using
              hshift c b a (by omega) (by linarith) hcb
          · by_cases hca : a + 2 ≤ c
            · simpa [mul_comm, mul_left_comm, mul_assoc] using
                hshift c a b (by omega) (by linarith) hca
            · by_cases hac : c + 2 ≤ a
              · simpa [mul_comm, mul_left_comm, mul_assoc] using
                  hshift a c b (by omega) (by linarith) hac
              · set m := n / 3; set r := n % 3
                have _hmr : 3 * m + r = n := Nat.div_add_mod n 3
                have _hr : r < 3 := Nat.mod_lt n (by omega)
                rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
                · obtain ⟨rfl, rfl, rfl⟩ : a = m ∧ b = m ∧ c = m :=
                    ⟨by omega, by omega, by omega⟩
                  rw [hr0]; apply le_of_eq; ring
                · rcases (by omega : (a = m + 1 ∧ b = m ∧ c = m) ∨
                      (a = m ∧ b = m + 1 ∧ c = m) ∨ (a = m ∧ b = m ∧ c = m + 1)) with
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    { rw [hr1]; apply le_of_eq; ring }
                · rcases (by omega : (a = m ∧ b = m + 1 ∧ c = m + 1) ∨
                      (a = m + 1 ∧ b = m ∧ c = m + 1) ∨
                      (a = m + 1 ∧ b = m + 1 ∧ c = m)) with
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    { rw [hr2]; apply le_of_eq; ring }

private lemma balanced_three_mul_factorial_bound (m : ℕ) :
    ((m : ℝ) + 1) * ((3 * m).factorial : ℝ) ≤
      (3 : ℝ) ^ (3 * m) * ((m.factorial : ℝ) ^ 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (3 * (m + 1)).factorial =
        (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
      rw [show 3 * (m + 1) = 3 * m + 3 by omega]; simp only [Nat.factorial_succ]; ring
    have hpow : (3 : ℝ) ^ (3 * (m + 1)) = 27 * (3 : ℝ) ^ (3 * m) := by
      rw [show 3 * (m + 1) = 3 * m + 3 by omega, pow_add]; norm_num; ring
    rw [hstep, Nat.factorial_succ m, hpow]; push_cast
    have hpoly : ((m : ℝ) + 1 + 1) *
          ((3 * (m : ℝ) + 3) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1)) ≤
        27 * ((m : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
    have h1 := mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg (α := ℝ) (3 * m).factorial)
    have h2 := mul_le_mul_of_nonneg_left ih
      (show (0 : ℝ) ≤ 27 * ((m : ℝ) + 1) ^ 3 by positivity)
    linarith [show 27 * ((m : ℝ) + 1) ^ 3 * ((3 : ℝ) ^ (3 * m) * (m.factorial : ℝ) ^ 3) =
      27 * (3 : ℝ) ^ (3 * m) * (((m : ℝ) + 1) * (m.factorial : ℝ)) ^ 3 by ring]

/-- Pointwise upper bound `coordProfileProb 3 n k ≤ 3 / (n + 1)` on every trinomial profile weight
at `d = 3`. -/
theorem coordProfileProb_three_le (n : ℕ) (k : Fin 3 → ℕ) :
    coordProfileProb 3 n k ≤ 3 / ((n : ℝ) + 1) := by
  by_cases hsum : ∑ i : Fin 3, k i = n
  · rw [coordProfileProb_def, card_coordProfile_eq_multinomial, ite_eq_left hsum]
    have hspec := Nat.multinomial_spec Finset.univ k
    rw [hsum, Fin.prod_univ_three] at hspec
    have hsum3 : k 0 + k 1 + k 2 = n := by simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hmin := balanced_three_factorial_le_aux n (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)
      (k 0) (k 1) (k 2) hsum3 rfl
    set m := n / 3; set r := n % 3
    have _hmr : 3 * m + r = n := Nat.div_add_mod n 3
    have _hr : r < 3 := Nat.mod_lt n (by omega)
    have hbal := balanced_three_mul_factorial_bound m
    have hfact_pos : (0 : ℝ) < ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) := by
      positivity
    rw [Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
    have hspec_real : ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) = (n.factorial : ℝ) := by exact_mod_cast hspec
    have hmin_real : ((m.factorial ^ (3 - r) * (m + 1).factorial ^ r : ℕ) : ℝ) ≤
        ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) := by exact_mod_cast hmin
    have hbal_r : ((n : ℝ) + 1) * (n.factorial : ℝ) ≤
        3 * (3 : ℝ) ^ n * ((m.factorial ^ (3 - r) * (m + 1).factorial ^ r : ℕ) : ℝ) := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
      · have hn_eq : n = 3 * m := by omega
        rw [hr0, hn_eq]
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [Nat.cast_nonneg (α := ℝ) ((3 * m).factorial),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 * m),
          pow_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial) 3]
      · have hn_eq : n = 3 * m + 1 := by omega
        rw [hr1, hn_eq]
        simp only [show 3 - 1 = 2 by rfl, pow_one, Nat.factorial_succ, pow_add,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        have h1 : (3 * (m : ℝ) + 1 + 1) * (3 * (m : ℝ) + 1) ≤
            9 * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (3 * m).factorial)
        have h3 := mul_le_mul_of_nonneg_left hbal
          (show (0 : ℝ) ≤ 9 * ((m : ℝ) + 1) by positivity)
        linarith [show 9 * ((m : ℝ) + 1) * ((3 : ℝ) ^ (3 * m) * (m.factorial : ℝ) ^ 3) =
          3 * ((3 : ℝ) ^ (3 * m) * 3) *
            ((m.factorial : ℝ) ^ 2 * (((m : ℝ) + 1) * (m.factorial : ℝ))) by ring]
      · have hn_eq : n = 3 * m + 2 := by omega
        rw [hr2, hn_eq]
        have hfact2 : (3 * m + 2).factorial = (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
          simp only [Nat.factorial_succ]; ring
        rw [hfact2, show 3 - 2 = 1 by rfl, pow_one, Nat.factorial_succ, pow_add]; push_cast
        have h1 : (3 * (m : ℝ) + 2 + 1) * ((3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1)) ≤
            27 * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (3 * m).factorial)
        have h3 := mul_le_mul_of_nonneg_left hbal
          (show (0 : ℝ) ≤ 27 * ((m : ℝ) + 1) ^ 2 by positivity)
        linarith [show 27 * ((m : ℝ) + 1) ^ 2 * ((3 : ℝ) ^ (3 * m) * (m.factorial : ℝ) ^ 3) =
          3 * ((3 : ℝ) ^ (3 * m) * 3 ^ 2) *
            ((m.factorial : ℝ) * (((m : ℝ) + 1) * (m.factorial : ℝ)) ^ 2) by ring]
    have hmul_min :=
      mul_le_mul_of_nonneg_left hmin_real (show (0 : ℝ) ≤ 3 * (3 : ℝ) ^ n by positivity)
    have hkey : ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) *
        ((Nat.multinomial Finset.univ k : ℝ) * ((n : ℝ) + 1)) ≤
        ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) * (3 * (3 : ℝ) ^ n) := by
      calc ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) *
            ((Nat.multinomial Finset.univ k : ℝ) * ((n : ℝ) + 1))
          = ((n : ℝ) + 1) * (((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) *
              (Nat.multinomial Finset.univ k : ℝ)) := by ring
        _ = ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [hspec_real]
        _ ≤ 3 * (3 : ℝ) ^ n * ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) :=
            hbal_r.trans hmul_min
        _ = ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) * (3 * (3 : ℝ) ^ n) := by
            ring
    exact le_of_mul_le_mul_left hkey hfact_pos
  · rw [coordProfileProb_eq_zero_of_sum_ne hsum]; positivity

/-- Squared `ℓ²` bound `∑' k, coordProfileProb 3 n k ^ 2 ≤ 3 / (n + 1)` at `d = 3`. -/
theorem tsum_coordProfileProb_three_sq_le (n : ℕ) :
    ∑' k : Fin 3 → ℕ, coordProfileProb 3 n k ^ 2 ≤ 3 / ((n : ℝ) + 1) := by
  calc ∑' k : Fin 3 → ℕ, coordProfileProb 3 n k ^ 2
      ≤ ∑' k : Fin 3 → ℕ, (3 / ((n : ℝ) + 1)) * coordProfileProb 3 n k := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_coordProfileProb_sq 3 n)
          ((summable_coordProfileProb 3 n).mul_left _)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (coordProfileProb_three_le n k)
          (coordProfileProb_nonneg 3 n k)
    _ = (3 / ((n : ℝ) + 1)) * ∑' k : Fin 3 → ℕ, coordProfileProb 3 n k := tsum_mul_left
    _ = 3 / ((n : ℝ) + 1) := by rw [tsum_coordProfileProb 3 n, mul_one]

private lemma coordProfileProb_snoc (d n : ℕ) [NeZero d] (k : Fin d → ℕ) (r : ℕ) :
    coordProfileProb (d + 1) n (Fin.snoc k r) =
      if ∑ i : Fin d, k i + r = n then
        ((n.choose (∑ i : Fin d, k i) : ℝ) *
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (∑ i : Fin d, k i) *
          (1 / ((d : ℝ) + 1)) ^ r) * coordProfileProb d (∑ i : Fin d, k i) k
      else 0 := by
  set m := ∑ i : Fin d, k i
  rw [coordProfileProb_def, card_coordProfile_snoc]
  split_ifs with hmr
  · rw [coordProfileProb_def, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hd0 : (d : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne d))
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    change (n.choose m : ℝ) * (#{g : Fin m → Fin d | coordProfile g = k} : ℝ) /
        ((d : ℝ) + 1) ^ n =
      (n.choose m : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) ^ m * (1 / ((d : ℝ) + 1)) ^ r *
        ((#{f : Fin m → Fin d | coordProfile f = k} : ℝ) / (d : ℝ) ^ m)
    rw [div_pow, div_pow, one_pow, ← hmr, pow_add ((d : ℝ) + 1) m r]; field_simp
  · simp

private lemma tsum_coordProfileProb_succ_sq (d n : ℕ) [NeZero d] :
    ∑' k : Fin (d + 1) → ℕ, coordProfileProb (d + 1) n k ^ 2 =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) ^ m *
          (1 / ((d : ℝ) + 1)) ^ (n - m)) ^ 2 *
          ∑' k : Fin d → ℕ, coordProfileProb d m k ^ 2 := by
  classical
  let S_m (m : ℕ) : Finset (Fin d → ℕ) :=
    (Finset.univ : Finset (Fin m → Fin d)).image coordProfile
  let T : Finset (Fin (d + 1) → ℕ) :=
    (Finset.range (n + 1)).biUnion (fun m ↦
      (S_m m).image (fun k ↦ Fin.snoc (α := fun _ ↦ ℕ) k (n - m)))
  rw [tsum_eq_sum (s := T)]
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hinj : Set.InjOn (fun k : Fin d → ℕ ↦ Fin.snoc (α := fun _ ↦ ℕ) k (n - m))
          (S_m m) := fun k₁ _ k₂ _ h ↦ funext fun i ↦ by simpa using congrFun h i.castSucc
      rw [Finset.sum_image hinj]
      have htsum_m : (∑' k : Fin d → ℕ, coordProfileProb d m k ^ 2) =
          ∑ k ∈ S_m m, coordProfileProb d m k ^ 2 :=
        tsum_eq_sum fun _ hk ↦ by
          rw [coordProfileProb_eq_zero_of_notMem_image hk, zero_pow two_ne_zero]
      rw [htsum_m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hk
      rw [coordProfileProb_snoc, sum_coordProfile g,
        ite_eq_left (by omega : m + (n - m) = n), mul_pow]
    · intro m₁ hm₁ m₂ hm₂ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨k₂, -, h_eq⟩ := Finset.mem_image.mp hu₂
      have hm₁_le : m₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
      have hm₂_le : m₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
      have hlast := congrFun h_eq (Fin.last d); simp only [Fin.snoc_last] at hlast; omega
  · intro k hk
    by_cases hsum : ∑ i : Fin (d + 1), k i = n
    · have hinit_le : ∑ i : Fin d, Fin.init k i ≤ n := by
        rw [← hsum, Fin.sum_univ_castSucc]; simp [Fin.init]
      let m := ∑ i : Fin d, Fin.init k i
      have hlast : k (Fin.last d) = n - m := by
        rw [Fin.sum_univ_castSucc] at hsum; change m + k (Fin.last d) = n at hsum; omega
      have hk_snoc : k = Fin.snoc (Fin.init k) (n - m) := by rw [← hlast, Fin.snoc_init_self]
      by_cases hmem : Fin.init k ∈ S_m m
      · exact (hk (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hinit_le),
          Finset.mem_image.mpr ⟨Fin.init k, hmem, hk_snoc.symm⟩⟩)).elim
      · rw [hk_snoc, coordProfileProb_snoc]
        change (if m + (n - m) = n then _ * coordProfileProb d m (Fin.init k) else 0) ^ 2 = 0
        rw [coordProfileProb_eq_zero_of_notMem_image hmem, mul_zero, ite_self,
          zero_pow two_ne_zero]
    · rw [coordProfileProb_eq_zero_of_sum_ne hsum, zero_pow two_ne_zero]

private lemma sum_binomial_weights (d' N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ j *
        (1 / ((d' : ℝ) + 1)) ^ (N - j) = 1 := by
  have h1 : ((d' : ℝ) / ((d' : ℝ) + 1) + 1 / ((d' : ℝ) + 1)) ^ N = 1 := by
    rw [← add_div, div_self (by positivity), one_pow]
  rw [add_pow] at h1
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
  ring

/-- Multinomial `ℓ²` concentration bound `∑' k, coordProfileProb d n k ^ 2 ≤ d / (n + 1)` for
all dimensions `3 ≤ d`. -/
theorem tsum_coordProfileProb_sq_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2 ≤ (d : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
  clear hd
  induction r generalizing n with
  | zero => simpa using tsum_coordProfileProb_three_sq_le n
  | succ r ih =>
    let d' := r + 3
    have : NeZero d' := ⟨by omega⟩
    change ∑' k : Fin (d' + 1) → ℕ, coordProfileProb (d' + 1) n k ^ 2 ≤
      ((d' + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)
    rw [tsum_coordProfileProb_succ_sq d' n]
    let w : ℕ → ℝ := fun m ↦
      (n.choose m : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ m * (1 / ((d' : ℝ) + 1)) ^ (n - m)
    have hw_nonneg (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
    have hw_sum : ∑ m ∈ Finset.range (n + 1), w m = 1 := sum_binomial_weights d' n
    have hstep1 : ∑ m ∈ Finset.range (n + 1),
          w m ^ 2 * ∑' k : Fin d' → ℕ, coordProfileProb d' m k ^ 2 ≤
        ∑ m ∈ Finset.range (n + 1), w m * ((d' : ℝ) / ((m : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hw_le : w m ≤ 1 := hw_sum ▸ Finset.single_le_sum (fun j _ ↦ hw_nonneg j) hm
      have hw2 : w m ^ 2 ≤ w m := by nlinarith [hw_nonneg m]
      exact (mul_le_mul_of_nonneg_right hw2 (tsum_nonneg fun _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (ih m) (hw_nonneg m))
    have habsorb (m : ℕ) :
        w m * ((d' : ℝ) / ((m : ℝ) + 1)) =
          (((d' + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) *
            (((n + 1).choose (m + 1) : ℝ) *
              ((d' : ℝ) / ((d' : ℝ) + 1)) ^ (m + 1) *
              (1 / ((d' : ℝ) + 1)) ^ (n - m)) := by
      have hch : ((n : ℝ) + 1) * (n.choose m : ℝ) =
          ((m : ℝ) + 1) * ((n + 1).choose (m + 1) : ℝ) := by
        exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq n m] :
          (n + 1) * n.choose m = (m + 1) * (n + 1).choose (m + 1))
      dsimp [w]; rw [pow_succ ((d' : ℝ) / ((d' : ℝ) + 1)) m]; push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hd1 : (d' : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      calc (n.choose m : ℝ) * (d' : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ m * ((n : ℝ) + 1)
          = (d' : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ m *
              (((n : ℝ) + 1) * (n.choose m : ℝ)) := by ring
        _ = (d' : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ m *
              (((m : ℝ) + 1) * ((n + 1).choose (m + 1) : ℝ)) := by rw [hch]
        _ = (d' : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ m * ((m : ℝ) + 1) *
              ((n + 1).choose (m + 1) : ℝ) := by ring
    have hbinom_tail : ∑ m ∈ Finset.range (n + 1),
          (((n + 1).choose (m + 1) : ℝ) *
            ((d' : ℝ) / ((d' : ℝ) + 1)) ^ (m + 1) *
            (1 / ((d' : ℝ) + 1)) ^ (n - m)) ≤ 1 := by
      let u : ℕ → ℝ := fun j ↦
        ((n + 1).choose j : ℝ) * ((d' : ℝ) / ((d' : ℝ) + 1)) ^ j *
          (1 / ((d' : ℝ) + 1)) ^ (n + 1 - j)
      have hu_sum : ∑ j ∈ Finset.range (n + 2), u j = 1 := sum_binomial_weights d' (n + 1)
      rw [Finset.sum_range_succ' u (n + 1)] at hu_sum
      have h0 : 0 ≤ u 0 := by dsimp [u]; positivity
      have hcongr : ∑ m ∈ Finset.range (n + 1),
          (((n + 1).choose (m + 1) : ℝ) *
            ((d' : ℝ) / ((d' : ℝ) + 1)) ^ (m + 1) *
            (1 / ((d' : ℝ) + 1)) ^ (n - m)) = ∑ m ∈ Finset.range (n + 1), u (m + 1) :=
        Finset.sum_congr rfl fun m _ ↦ by dsimp [u]; rw [Nat.succ_sub_succ_eq_sub]
      linarith
    calc ∑ m ∈ Finset.range (n + 1),
            w m ^ 2 * ∑' k : Fin d' → ℕ, coordProfileProb d' m k ^ 2
        ≤ ∑ m ∈ Finset.range (n + 1), w m * ((d' : ℝ) / ((m : ℝ) + 1)) := hstep1
      _ = (((d' + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) *
            ∑ m ∈ Finset.range (n + 1),
              (((n + 1).choose (m + 1) : ℝ) *
                ((d' : ℝ) / ((d' : ℝ) + 1)) ^ (m + 1) *
                (1 / ((d' : ℝ) + 1)) ^ (n - m)) := by simp_rw [habsorb, ← Finset.mul_sum]
      _ ≤ ((d' + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) :=
            mul_le_of_le_one_right (by positivity) hbinom_tail

/-- Spatial `(n + 1) ^ (-3 / 2)` return-probability decay: for every dimension `3 ≤ d`,
`((latticeWalk d ^ (2 * n)) x).real {x} ≤ d / (n + 1) ^ (3 / 2)`. -/
theorem latticeWalk_pow_two_mul_real_self_le_div_rpow {d : ℕ} (hd : 3 ≤ d) [NeZero d] (n : ℕ)
    (x : Fin d → ℤ) :
    ((latticeWalk d ^ (2 * n)) x).real {x} ≤ (d : ℝ) / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  rw [latticeWalk_pow_two_mul_real_self_eq]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcb_le : (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
    have hsqrt := Real.sqrt_le_sqrt (TauCeti.centralBinom_div_four_pow_sq_le n)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_eq_rpow] at hsqrt
  calc ((n.centralBinom : ℝ) / 4 ^ n) * ∑' k : Fin d → ℕ, coordProfileProb d n k ^ 2
      ≤ (1 / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2)) * ((d : ℝ) / ((n : ℝ) + 1)) :=
        mul_le_mul hcb_le (tsum_coordProfileProb_sq_le hd n)
          (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = (d : ℝ) / (((n : ℝ) + 1) ^ ((1 : ℝ) / 2) * ((n : ℝ) + 1) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; field_simp
    _ = (d : ℝ) / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hn1]; norm_num

end MultinomialDecay

/-! ### Pólya's Dimension Theorem and Universal Null Recurrence
-/

section PolyaDimension

private lemma latticeWalk_tsum_pow_apply_self_eq_even (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, (latticeWalk d ^ m) x {x} =
      ∑' n : ℕ, (latticeWalk d ^ (2 * n)) x {x} := by
  rw [← tsum_even_add_odd (f := fun m : ℕ ↦ (latticeWalk d ^ m) x {x})
    CompleteLattice.summable CompleteLattice.summable]
  simp [latticeWalk_pow_odd_apply_self]

private lemma latticeWalk_one_tsum_pow_apply_self_eq_top (x : Fin 1 → ℤ) :
    ∑' m : ℕ, (latticeWalk 1 ^ m) x {x} = ⊤ := by
  have h1 := (Kernel.isRecurrent_iff_tsum_eq_top (κ := integerWalk ⟨1 / 2, by norm_num⟩)
    (x := x 0)).mp ((integerWalk_isRecurrent_iff ⟨1 / 2, by norm_num⟩ (x 0)).mpr rfl)
  simpa only [latticeWalk_one_pow_apply_singleton] using h1

private lemma latticeWalk_two_tsum_pow_apply_self_eq_top (x : Fin 2 → ℤ) :
    ∑' m : ℕ, (latticeWalk 2 ^ m) x {x} = ⊤ := by
  rw [latticeWalk_tsum_pow_apply_self_eq_even]
  have hreal_not_summable :
      ¬ Summable (fun n : ℕ ↦ ((latticeWalk 2 ^ (2 * n)) x).real {x}) := by
    intro hs
    apply Real.not_summable_natCast_inv
    have hshift : Summable (fun n : ℕ ↦ ((latticeWalk 2 ^ (2 * (n + 1))) x).real {x}) :=
      (summable_nat_add_iff 1).mpr hs
    have hcomp : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hshift.mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hlb :=
        one_div_four_mul_le_latticeWalk_two_pow_two_mul_real_self (Nat.le_add_left 1 n) x
      have _hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc (((n + 1 : ℕ) : ℝ))⁻¹ = 4 * (1 / (4 * ((n + 1 : ℕ) : ℝ))) := by field_simp
        _ ≤ 4 * ((latticeWalk 2 ^ (2 * (n + 1))) x).real {x} :=
            mul_le_mul_of_nonneg_left hlb (by norm_num)
    exact (summable_nat_add_iff 1).mp hcomp
  by_contra hne_top
  exact hreal_not_summable ((ENNReal.summable_toReal hne_top).congr fun _ ↦ rfl)

private lemma latticeWalk_tsum_pow_apply_self_lt_top_of_three_le {d : ℕ} (hd : 3 ≤ d)
    [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, (latticeWalk d ^ m) x {x} < ⊤ := by
  rw [latticeWalk_tsum_pow_apply_self_eq_even]
  have hp : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ ((3 : ℝ) / 2)) :=
    (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
  have hdom : Summable (fun n : ℕ ↦ (d : ℝ) / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
    (hp.mul_left (d : ℝ)).congr fun n ↦ by
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_one_div]
  have hsum_real : Summable (fun n : ℕ ↦ ((latticeWalk d ^ (2 * n)) x).real {x}) :=
    hdom.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ latticeWalk_pow_two_mul_real_self_le_div_rpow hd n x)
  have heq_ofReal : (fun n : ℕ ↦ (latticeWalk d ^ (2 * n)) x {x}) =
      fun n ↦ ENNReal.ofReal (((latticeWalk d ^ (2 * n)) x).real {x}) :=
    funext fun _ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
  exact ENNReal.ofReal_lt_top

/-- Green-series divergence characterization for `latticeWalk d`: the diagonal Green series at `x`
is infinite if and only if `d ≤ 2`. -/
theorem latticeWalk_tsum_pow_apply_self_eq_top_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, (latticeWalk d ^ m) x {x} = ⊤ ↔ d ≤ 2 := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨fun htop ↦ ?_, fun hd2 ↦ ?_⟩
  · by_contra hgt
    exact (latticeWalk_tsum_pow_apply_self_lt_top_of_three_le (by omega) x).ne htop
  · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · exact latticeWalk_one_tsum_pow_apply_self_eq_top x
    · exact latticeWalk_two_tsum_pow_apply_self_eq_top x

/-- Green-series convergence characterization for `latticeWalk d`: the diagonal Green series at `x`
is finite if and only if `3 ≤ d`. -/
theorem latticeWalk_tsum_pow_apply_self_lt_top_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, (latticeWalk d ^ m) x {x} < ⊤ ↔ 3 ≤ d := by
  rw [lt_top_iff_ne_top, Ne, latticeWalk_tsum_pow_apply_self_eq_top_iff]; omega

/-- **Pólya's Dimension Theorem (recurrence characterization)**: `latticeWalk d` is recurrent at
`x : Fin d → ℤ` if and only if `d ≤ 2`. -/
@[simp, grind =]
theorem latticeWalk_isRecurrent_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (latticeWalk d).IsRecurrent x ↔ d ≤ 2 := by
  rw [Kernel.isRecurrent_iff_tsum_eq_top, latticeWalk_tsum_pow_apply_self_eq_top_iff]

/-- **Pólya's Dimension Theorem (transience characterization)**: `latticeWalk d` is transient at
`x : Fin d → ℤ` if and only if `3 ≤ d`. -/
@[simp, grind =]
theorem latticeWalk_isTransient_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (latticeWalk d).IsTransient x ↔ 3 ≤ d := by
  rw [Kernel.isTransient_iff, latticeWalk_isRecurrent_iff]; omega

/-- In dimensions `d ≤ 2`, from any initial measure `ν` on `Fin d → ℤ` (in particular any
initial probability measure), almost every sample path of `latticeWalk d` visits every lattice
point infinitely often. -/
theorem latticeWalk_ae_forall_infinite_visits {d : ℕ} [NeZero d] (hd : d ≤ 2)
    (ν : Measure (Fin d → ℤ)) :
    ∀ᵐ ω ∂markovChainLaw ν (latticeWalk d),
      ∀ y : Fin d → ℤ, {m | ω m = y}.Infinite :=
  ((latticeWalk_isRecurrent_iff d 0).mpr hd).ae_forall_infinite_setOf_eq ν

/-- In dimensions `3 ≤ d`, from any initial measure `ν` on `Fin d → ℤ`, almost every path of
`latticeWalk d` visits every lattice point only finitely often. -/
theorem latticeWalk_ae_forall_finite_visits {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (ν : Measure (Fin d → ℤ)) :
    ∀ᵐ ω ∂markovChainLaw ν (latticeWalk d),
      ∀ y : Fin d → ℤ, {m | ω m = y}.Finite := by
  refine ae_all_iff.mpr fun y ↦ ?_
  have htrans : (latticeWalk d).IsTransient y := (latticeWalk_isTransient_iff d y).mpr hd
  simpa only [ae_iff, Set.Infinite] using
    Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero ν (latticeWalk d)
      (Kernel.isTransient_iff_return_probability_lt_one.mp htrans)

/-- Across every dimension `d ≥ 1`, individual return probabilities of `latticeWalk d` decay to
zero as `m → ∞`. -/
theorem tendsto_latticeWalk_pow_real_self (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    Tendsto (fun m : ℕ ↦ ((latticeWalk d ^ m) x).real {x}) atTop (𝓝 0) := by
  have hbound (m : ℕ) :
      ((latticeWalk d ^ m) x).real {x} ≤ ((m / 2).centralBinom : ℝ) / 4 ^ (m / 2) := by
    rcases (by omega : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1) with hm | hm
    · conv_lhs => rw [hm]
      exact latticeWalk_pow_two_mul_real_self_le_centralBinom d (m / 2) x
    · conv_lhs => rw [hm]
      simp only [measureReal_def, latticeWalk_pow_odd_apply_self, ENNReal.toReal_zero]
      positivity
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound
    (TauCeti.tendsto_centralBinom_div_four_pow.comp (Nat.tendsto_div_const_atTop (by omega)))

private lemma tendsto_latticeWalk_integral_visitCount_div (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (TauCeti.visitCount (fun k ↦ ω (k + 1)) x n : ℝ) / n
      ∂markovChainLaw (Measure.dirac x) (latticeWalk d)) atTop (𝓝 0) := by
  simp_rw [integral_div, (latticeWalk d).integral_visitCount_succ_markovChainLaw_dirac]
  simpa only [div_eq_inv_mul, Function.comp_apply] using
    ((tendsto_latticeWalk_pow_real_self d x).comp (tendsto_add_atTop_nat 1)).cesaro

/-- Across every dimension `d ≥ 1`, the extended mean positive return time of `latticeWalk d` is
infinite (null recurrence for `d ≤ 2`, transience for `3 ≤ d`). -/
@[simp]
theorem latticeWalk_meanReturnTime_eq_top (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (latticeWalk d).meanReturnTime x = ⊤ := by
  classical
  let P := markovChainLaw (Measure.dirac x) (latticeWalk d)
  by_contra hfinite
  have hpos : 0 < ((latticeWalk d).meanReturnTime x)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hfinite)
      (ENNReal.inv_ne_top.mpr (ne_zero_of_lt
        (lt_of_lt_of_le zero_lt_one (Kernel.one_le_meanReturnTime (κ := latticeWalk d) (x := x)))))
  exact hpos.ne' (tendsto_nhds_unique
    (HasLaw.id (μ := P)).tendsto_integral_visitCount_div_markovChainLaw_dirac
    (tendsto_latticeWalk_integral_visitCount_div d x))

private lemma latticeWalk_pow_two_mul_apply_singleton_le_diag (d : ℕ) [NeZero d] (n : ℕ)
    (x y : Fin d → ℤ) :
    (latticeWalk d ^ (2 * n)) y {x} ≤ (latticeWalk d ^ (2 * n)) 0 {0} := by
  have henn_ck (u v : Fin d → ℤ) : (latticeWalk d ^ (2 * n)) u {v} =
      ∑' w : Fin d → ℤ, (latticeWalk d ^ n) u {w} * (latticeWalk d ^ n) v {w} := by
    rw [two_mul, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton v),
      lintegral_countable']
    exact tsum_congr fun w ↦ by rw [latticeWalk_pow_symm d n w v, mul_comm]
  have hck (u v : Fin d → ℤ) : ((latticeWalk d ^ (2 * n)) u).real {v} =
      ∑' w : Fin d → ℤ,
        ((latticeWalk d ^ n) u).real {w} * ((latticeWalk d ^ n) v).real {w} := by
    rw [measureReal_def, henn_ck u v, ENNReal.tsum_toReal_eq fun _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hsum_sq (u : Fin d → ℤ) :
      Summable (fun w : Fin d → ℤ ↦ ((latticeWalk d ^ n) u).real {w} ^ 2) := by
    have hne : (∑' w : Fin d → ℤ,
        (latticeWalk d ^ n) u {w} * (latticeWalk d ^ n) u {w}) ≠ ⊤ := by
      rw [← henn_ck u u]; exact measure_ne_top _ _
    exact (ENNReal.summable_toReal hne).congr fun _ ↦ by
      rw [ENNReal.toReal_mul, sq, measureReal_def]
  have hsum_prod :
      Summable (fun w : Fin d → ℤ ↦ ((latticeWalk d ^ n) y).real {w} *
        ((latticeWalk d ^ n) x).real {w}) :=
    ((hsum_sq y).add (hsum_sq x)).of_nonneg_of_le (fun _ ↦ by positivity) fun w ↦ by
      nlinarith [sq_nonneg (((latticeWalk d ^ n) y).real {w} - ((latticeWalk d ^ n) x).real {w})]
  have h2 : 2 * ∑' w : Fin d → ℤ,
        ((latticeWalk d ^ n) y).real {w} * ((latticeWalk d ^ n) x).real {w} ≤
      ∑' w : Fin d → ℤ,
        (((latticeWalk d ^ n) y).real {w} ^ 2 + ((latticeWalk d ^ n) x).real {w} ^ 2) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun w ↦ ?_) (hsum_prod.mul_left 2) ((hsum_sq y).add (hsum_sq x))
    nlinarith [sq_nonneg (((latticeWalk d ^ n) y).real {w} - ((latticeWalk d ^ n) x).real {w})]
  rw [(hsum_sq y).tsum_add (hsum_sq x)] at h2
  have hy_diag : ∑' w : Fin d → ℤ, ((latticeWalk d ^ n) y).real {w} ^ 2 =
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    simp_rw [sq, ← hck y y, measureReal_def, latticeWalk_pow_self_eq_zero]
  have hx_diag : ∑' w : Fin d → ℤ, ((latticeWalk d ^ n) x).real {w} ^ 2 =
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    simp_rw [sq, ← hck x x, measureReal_def, latticeWalk_pow_self_eq_zero]
  have hreal_le : ((latticeWalk d ^ (2 * n)) y).real {x} ≤
      ((latticeWalk d ^ (2 * n)) 0).real {0} := by
    rw [hck y x]; linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_le

/-- Across every dimension `d ≥ 1`, `latticeWalk d` admits no nonzero finite invariant measure on
`Fin d → ℤ`. -/
theorem latticeWalk_eq_zero_of_invariant (d : ℕ) [NeZero d] {π : Measure (Fin d → ℤ)}
    [IsFiniteMeasure π] (hπ : (latticeWalk d).Invariant π) : π = 0 := by
  apply Measure.ext_iff_singleton.mpr
  intro x
  change π {x} = 0
  have htsum_univ : ∑' y : Fin d → ℤ, π {y} = π Set.univ := by
    simpa using (lintegral_countable' (μ := π) (fun _ : Fin d → ℤ ↦ (1 : ℝ≥0∞))).symm
  have hbound (n : ℕ) : π {x} ≤ π Set.univ * (latticeWalk d ^ (2 * n)) 0 {0} := by
    have hinv_n : (latticeWalk d ^ (2 * n)).Invariant π := hπ.pow (2 * n)
    rw [Kernel.invariant_iff_singleton] at hinv_n
    rw [← hinv_n x]
    calc ∑' y : Fin d → ℤ, π {y} * (latticeWalk d ^ (2 * n)) y {x}
        ≤ ∑' y : Fin d → ℤ, π {y} * (latticeWalk d ^ (2 * n)) 0 {0} :=
          tsum_le_tsum fun y ↦ mul_le_mul_right
            (latticeWalk_pow_two_mul_apply_singleton_le_diag d n x y) (π {y})
      _ = (∑' y : Fin d → ℤ, π {y}) * (latticeWalk d ^ (2 * n)) 0 {0} :=
          ENNReal.tsum_mul_right
      _ = π Set.univ * (latticeWalk d ^ (2 * n)) 0 {0} := by rw [htsum_univ]
  have hmul2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim_real :
      Tendsto (fun n : ℕ ↦ ((latticeWalk d ^ (2 * n)) 0).real {0}) atTop (𝓝 0) :=
    (tendsto_latticeWalk_pow_real_self d 0).comp hmul2
  have hlim_enn : Tendsto (fun n : ℕ ↦ (latticeWalk d ^ (2 * n)) 0 {0}) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (latticeWalk d ^ (2 * n)) 0 {0}) =
        fun n ↦ ENNReal.ofReal (((latticeWalk d ^ (2 * n)) 0).real {0}) :=
      funext fun _ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  have hprod_lim : Tendsto (fun n : ℕ ↦ π Set.univ * (latticeWalk d ^ (2 * n)) 0 {0})
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim_enn (Or.inr (measure_ne_top π _))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hprod_lim hbound)

end PolyaDimension

/-! ### Threshold Separation Witnesses Between `d = 2` and `d = 3`
-/

section Witnesses

/-- Planar simple symmetric walk `latticeWalk 2` is recurrent at the origin `0 : Fin 2 → ℤ`. -/
theorem latticeWalk_two_isRecurrent_zero : (latticeWalk 2).IsRecurrent 0 :=
  (latticeWalk_isRecurrent_iff 2 0).mpr le_rfl

/-- Spatial simple symmetric walk `latticeWalk 3` is transient at the origin `0 : Fin 3 → ℤ`. -/
theorem latticeWalk_three_isTransient_zero : (latticeWalk 3).IsTransient 0 :=
  (latticeWalk_isTransient_iff 3 0).mpr le_rfl

/-- The diagonal Green series of `latticeWalk 3` at `0 : Fin 3 → ℤ` is strictly finite. -/
theorem latticeWalk_three_tsum_pow_zero_lt_top :
    ∑' m : ℕ, (latticeWalk 3 ^ m) 0 {0} < ⊤ :=
  (latticeWalk_tsum_pow_apply_self_lt_top_iff 3 0).mpr le_rfl

/-- Started at `0 : Fin 3 → ℤ`, the spatial walk `latticeWalk 3` escapes to infinity without
ever returning to `0` at positive times with strictly positive probability. -/
theorem latticeWalk_three_escape_prob_pos :
    0 < markovChainLaw (Measure.dirac 0) (latticeWalk 3)
      {ω | Function.hittingAfter ω {0} 1 = ⊤} := by
  let P := markovChainLaw (Measure.dirac (0 : Fin 3 → ℤ)) (latticeWalk 3)
  let A : Set (ℕ → Fin 3 → ℤ) := {ω | Function.hittingAfter ω {0} 1 ≠ ⊤}
  have hA : MeasurableSet A :=
    TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton 0) 1
  have hlt : P A < 1 :=
    Kernel.isTransient_iff_return_probability_lt_one.mp latticeWalk_three_isTransient_zero
  have hcompl : Aᶜ = {ω | Function.hittingAfter ω {0} 1 = ⊤} := by ext ω; simp [A]
  rw [← hcompl, prob_compl_eq_one_sub hA]
  exact tsub_pos_of_lt hlt

end Witnesses

end PaperLib.ProbabilityTheory
