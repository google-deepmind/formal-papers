module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.TriangleCounting
public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.ArithmeticBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Half-Edge and Literal Double-Counting for Cherkashin–Kulikov–Raigorodskii Families

This module combines the half-edge capacity bounds (`HalfEdgeStructure`), the triangle-literal
`y₃`-counting and `k₃a` / `k₃b` split (`TriangleCounting`), and the linear-programming bounds
(`ArithmeticBounds`) to establish the four main counting theorems for `3`-core-free and
single-`3`-core Cherkashin–Kulikov–Raigorodskii families `V ⊆ {0, 1, -1}ⁿ`:
`card_le_two_mul_nonempty_lits`, `no_core_twin_le_ckrFormula`,
`no_core_std_le_ckrFormula_of_slacks`, and `one_core_rest_le_ckrFormula`.
All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ} {V : Finset (Fin n → ℤ)}

/-! ## Private Helpers -/

private theorem finset_pair_of_subset {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hs : s.card = 2) (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} :=
  (eq_of_subset_of_card_le (fun _ h ↦ by
    simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> assumption)
    (by rw [hs, card_pair hxy])).symm

private theorem twoCycle_l {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₁ = .star l₂.1 := (isTwoCycle_iff.mp h).1

private theorem twoCycle_r {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₂ = .star l₁.1 := (isTwoCycle_iff.mp h).2

private theorem star_at_bool_eq {a b : Fin n} (s : Bool)
    (ht : litKind V (a, true) = .star b) (hf : litKind V (a, false) = .star b) :
    litKind V (a, s) = .star b := by cases s <;> assumption

/-! ## Private LP Fallbacks and Main Double-Counting Theorems -/

private theorem lp_no_core_twin_no_hc2s
    {n s t c2s d2s ptw k3a k3b t2 t1 t0 x1_in x1_out y3 x3 y1 y2 z2 z3 G H dead : ℕ}
    (hn : 5 ≤ n) (hst : s + t ≤ 2 * n) (hptw : 1 ≤ ptw)
    (hd2 : if c2s = 0 then d2s = 0 else d2s < c2s) (ht2d : t2 ≤ 2 * d2s) (ht_sum : t2 + t1 + t0 = t)
    (hy3_eq : y3 = 2 * t2 + t1) (hy3_k3 : y3 ≤ 2 * c2s + k3a + k3b) (ht0_k3a : 2 * k3a ≤ t0)
    (hx1_in : x1_in ≤ d2s + 2 * ptw) (hx1_out : x1_out + 4 * c2s + 6 * ptw ≤ 2 * s)
    (hcap : x1_in + x1_out + y3 ≤ (c2s + 2 * ptw) * (n - 2)) (hG : x1_in + x1_out + 3 * x3 + y1 ≤ G)
    (hH : z2 + 2 * y2 ≤ 2 * H) (hGH : G + H + dead + 2 * c2s + 4 * ptw ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + 2 * (k3a + k3b) ≤ t2 + 3 * t1 + 4 * t0) :
    ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  set rem := x3 + y1 + y2 + z2 + z3
  have hR1 : 3 * rem + 2 * (dead + 2 * c2s + 4 * ptw) + 2 * (x1_in + x1_out) +
      2 * (k3a + k3b) + y3 + t2 ≤ 4 * s + 4 * t := by
    dsimp only [rem]; linarith only [ht_sum, hy3_eq, hG, hH, hGH, hB]
  have hy3_hi : y3 + 2 * k3a ≤ t + t2 := by linarith only [ht_sum, hy3_eq, ht0_k3a]
  have hsmall : ∀ (hn' : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11),
      x1_in + x1_out + y3 + rem ≤ if n = 5 then 16 else if n = 6 then 16 else if n = 7 then 20
        else if n = 8 then 28 else if n = 9 then 32 else if n = 10 then 32 else 38 := fun hn' ↦ by
    by_cases hc0 : c2s = 0
    · subst hc0
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, zero_add] at hcap ⊢
      · exact Nat.le_of_lt_succ (by linarith only [hst, hptw, hy3_k3, hcap, hR1])
      · exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 5 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 5 hy3_k3))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 3 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 2 hcap) (Nat.mul_le_mul_left 3 hy3_k3))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 7 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 7 hy3_k3))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
          (Nat.add_le_add hcap (Nat.mul_le_mul_left 2 hy3_k3))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 9 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 4 hcap) (Nat.mul_le_mul_left 9 hy3_k3))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
    · simp only [hc0, ↓reduceIte] at hd2
      have hx1 : x1_in + x1_out + 3 * c2s + 4 * ptw + 1 ≤ 2 * s := by
        linarith only [hx1_in, hx1_out, hd2]
      rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hcap ⊢
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 8 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 9 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 4 hy3_hi) (Nat.mul_le_mul_left 2 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 10 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi) (Nat.mul_le_mul_left 3 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 11 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 8 hy3_hi) (Nat.mul_le_mul_left 4 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 12 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 10 hy3_hi) (Nat.mul_le_mul_left 5 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 13 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 12 hy3_hi) (Nat.mul_le_mul_left 6 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
          (Nat.add_le_add hcap (Nat.add_le_add hy3_k3
            (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst, hptw])
  refine ⟨?_, fun hn8 ↦ by
    have := hsmall (Or.inr (Or.inr (Or.inr (Or.inl hn8)))); subst hn8
    simpa [rem, add_assoc] using this⟩
  by_cases h12 : 12 ≤ n
  · have hd_le : d2s ≤ c2s := by
      by_cases hc0 : c2s = 0 <;> simp only [hc0, ↓reduceIte] at hd2 <;> linarith only [hc0, hd2]
    have hle : x1_in + x1_out + y3 + rem + 3 ≤ 4 * n :=
      Nat.le_of_lt_succ (by linarith only [hst, hptw, hd_le, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
    rw [ckrFormula_def]
    have h6 : (6 * (n : ℤ) - 28) ≤ max (6 * (n : ℤ) - 28)
        (4 * (n : ℤ) - 4 * (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else 2)) :=
      le_max_left _ _
    have hle' : ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) + 3 ≤ 4 * (n : ℤ) := by
      exact_mod_cast (by simpa [rem, add_assoc] using hle)
    have hge : 4 * (n : ℤ) - 3 ≤ 6 * (n : ℤ) - 28 ∨ n = 12 := by
      clear hst hptw hd2 ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out hcap hG hH hGH hB hR1
        hy3_hi hsmall hd_le hle h6 hle'; omega
    rcases hge with hge | rfl
    · linarith only [hle', hge, h6]
    · exact le_trans (b := (45 : ℤ))
        (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using (by linarith only [hle] :
          x1_in + x1_out + y3 + rem ≤ 45))) (by decide)
  · have hn' : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
      clear hst hptw hd2 ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out hcap hG hH hGH hB hR1
        hy3_hi hsmall; omega
    have hle := hsmall hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [ckrFormula_def]
       exact le_trans (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using hle)) (by decide))

private theorem lp_no_core_split_no_hc2s
    {n s t c2 d2 k3a k3b t2 t1 t0 x1_in x1_out y3 x3 y1 y2 z2 z3 G H dead : ℕ}
    (hn : 5 ≤ n) (hst : s + t ≤ 2 * n) (h2c : 2 * c2 ≤ s) (h2t1 : 2 ≤ t1)
    (h1k3b : 1 ≤ k3b) (hd2 : if c2 = 0 then d2 = 0 else d2 < c2) (hvert : 2 * c2 - d2 ≤ n)
    (ht2d : t2 ≤ 2 * d2) (ht_sum : t2 + t1 + t0 = t) (hy3_eq : y3 = 2 * t2 + t1)
    (hy3_k3 : y3 ≤ 2 * c2 + k3a + k3b) (ht0_k3a : 2 * k3a ≤ t0) (hx1_in : x1_in ≤ d2)
    (hx1_out : x1_out + 4 * c2 ≤ 2 * s)
    (h2cyc_cap : x1_in + x1_out + y3 + (if c2 = 3 ∧ d2 = 1 then 1 else 0) ≤ c2 * (n - 2))
    (hcap_path3 : (n = 7 ∧ c2 = 3 ∧ d2 = 2) → x1_in + x1_out + y3 + 2 ≤ 15 + dead)
    (hdead_six : (n = 6 ∧ c2 = 2 ∧ d2 = 0) →
      (x1_in + x1_out + y3 = 8 → 4 ≤ dead) ∧ (x1_in + x1_out + y3 = 7 → 2 ≤ dead))
    (hG : x1_in + x1_out + 3 * x3 + y1 ≤ G) (hH : z2 + 2 * y2 ≤ 2 * H)
    (hGH : G + H + dead + 2 * c2 ≤ 2 * s)
    (hB : 3 * z3 + 2 * z2 + y1 + y2 + 2 * (k3a + k3b) ≤ t2 + 3 * t1 + 4 * t0)
    (h6 : ¬ (n = 6 ∧ 1 ≤ d2)) :
    ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 ≤ 28) := by
  set rem := x3 + y1 + y2 + z2 + z3
  have hR1 : 3 * rem + 2 * (dead + 2 * c2) + 2 * (x1_in + x1_out) + 2 * (k3a + k3b) + y3 + t2 ≤
      4 * s + 4 * t := by dsimp only [rem]; linarith only [ht_sum, hy3_eq, hG, hH, hGH, hB]
  have hR2 : 3 * rem + (dead + 2 * c2) + (x1_in + x1_out) + 4 * (k3a + k3b) + 2 * y3 + 2 * t2 ≤
      2 * s + 8 * t := by dsimp only [rem]; linarith only [ht_sum, hy3_eq, hG, hH, hGH, hB]
  have hy3_hi : y3 + 2 * k3a ≤ t + t2 := by linarith only [ht_sum, hy3_eq, ht0_k3a]
  have hvert' : 2 * c2 ≤ n + d2 := Nat.le_add_of_sub_le hvert
  have hcap : x1_in + x1_out + y3 ≤ c2 * (n - 2) := le_trans (Nat.le_add_right _ _) h2cyc_cap
  have hmid : ∀ (hm : n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11),
      x1_in + x1_out + y3 + rem ≤ if n = 5 then 16 else if n = 8 then 28 else
        if n = 9 then 32 else if n = 10 then 32 else 38 := fun hm ↦ by
    by_cases hc0 : c2 = 0
    · subst hc0; simp only [zero_mul] at hcap
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Nat.reduceEqDiff, ↓reduceIte]
         exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1]))
    · simp only [hc0, ↓reduceIte] at hd2
      have hx1 : x1_in + x1_out + 3 * c2 + 1 ≤ 2 * s := by linarith only [hx1_in, hx1_out, hd2]
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hcap ⊢
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 8 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 11 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 8 hy3_hi) (Nat.mul_le_mul_left 4 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 12 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 10 hy3_hi) (Nat.mul_le_mul_left 5 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 13 hR1)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hcap)
            (Nat.add_le_add (Nat.mul_le_mul_left 7 hy3_k3)
              (Nat.add_le_add (Nat.mul_le_mul_left 12 hy3_hi) (Nat.mul_le_mul_left 6 hx1))))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
      · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
          (Nat.add_le_add hcap (Nat.add_le_add hy3_k3
            (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) hx1)))
        exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
  refine ⟨?_, fun hn8 ↦ by
    have := hmid (Or.inr (Or.inl hn8)); subst hn8
    simpa [rem, add_assoc] using this⟩
  by_cases h12 : 12 ≤ n
  · have hle : x1_in + x1_out + y3 + rem + 3 ≤ 4 * n := by
      by_cases hc0 : c2 = 0
      · subst hc0; simp only [zero_mul] at hcap
        exact Nat.le_of_lt_succ (by linarith only [hn, hst, hcap, hR1])
      · simp only [hc0, ↓reduceIte] at hd2
        exact Nat.le_of_lt_succ (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1, hd2])
    rw [ckrFormula_def]
    have h6' : (6 * (n : ℤ) - 28) ≤ max (6 * (n : ℤ) - 28)
        (4 * (n : ℤ) - 4 * (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else 2)) :=
      le_max_left _ _
    have hle' : ((x1_in + x1_out + y3 + x3 + y1 + y2 + z2 + z3 : ℕ) : ℤ) + 3 ≤ 4 * (n : ℤ) := by
      exact_mod_cast (by simpa [rem, add_assoc] using hle)
    have hge : 4 * (n : ℤ) - 3 ≤ 6 * (n : ℤ) - 28 ∨ n = 12 := by
      clear hst h2c h2t1 h1k3b hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
        h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert' hcap hmid hle h6' hle'
      omega
    rcases hge with hge | rfl
    · linarith only [hle', hge, h6']
    · exact le_trans (b := (45 : ℤ))
        (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using (by linarith only [hle] :
          x1_in + x1_out + y3 + rem ≤ 45))) (by decide)
  · by_cases hm : n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11
    · have hle := hmid hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        (rw [ckrFormula_def]
         exact le_trans (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using hle)) (by decide))
    · have h67 : n = 6 ∨ n = 7 := by
        clear hst h2c h2t1 h1k3b hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
          h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert' hcap hmid; omega
      rcases h67 with rfl | rfl
      · have hd0 : d2 = 0 := by
          have : ¬ 1 ≤ d2 := fun h ↦ h6 ⟨rfl, h⟩
          clear hst h2c h2t1 h1k3b hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
            h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert' hcap hmid h12 hm
          omega
        subst hd0; have hc2_le : c2 ≤ 3 := by linarith only [hvert']
        have ht20 : t2 = 0 := by linarith only [ht2d]
        have hx10 : x1_in = 0 := by linarith only [hx1_in]
        have hle : x1_in + x1_out + y3 + rem ≤ 16 := by
          interval_cases c2
          · simp only [zero_mul] at hcap
            exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1])
          · simp only [Nat.reduceSub, one_mul] at hcap
            exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
          · have ⟨h8, h7⟩ := hdead_six ⟨rfl, rfl, rfl⟩; simp only [Nat.reduceSub] at hcap
            by_cases hsum8 : x1_in + x1_out + y3 = 8
            · have hd := h8 hsum8
              exact Nat.le_of_lt_succ (by linarith only [hst, hsum8, hR1, hd])
            · by_cases hsum7 : x1_in + x1_out + y3 = 7
              · have hd := h7 hsum7
                exact Nat.le_of_lt_succ (by linarith only [hst, hsum7, hR1, hd])
              · have hle6 : x1_in + x1_out + y3 ≤ 6 := by
                  have h8' : x1_in + x1_out + y3 ≤ 8 := hcap
                  clear hst h2c h2t1 h1k3b hd2 hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in
                    hx1_out h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hvert'
                    hcap hmid h12 hm hc2_le ht20 hx10 h8 h7; omega
                exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hle6, hR1])
          · exact Nat.le_of_lt_succ (by linarith only [hst, ht20, hy3_hi, hx10, hx1_out, hR1])
        rw [ckrFormula_def]
        exact le_trans (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using hle)) (by decide)
      · have hc2_le : c2 ≤ 6 := by
          by_cases hc0 : c2 = 0
          · linarith only [hc0]
          · simp only [hc0, ↓reduceIte] at hd2; linarith only [hvert', hd2]
        have hle : x1_in + x1_out + y3 + rem ≤ 20 := by
          interval_cases c2
          · simp only [zero_mul] at hcap
            exact Nat.le_of_lt_succ (by linarith only [hst, hcap, hR1])
          · simp only [Nat.reduceSub, one_mul] at hcap
            exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2; simp only [Nat.reduceSub] at hcap
            interval_cases d2 <;>
              exact Nat.le_of_lt_succ (by linarith only [hst, hy3_k3, hcap, hR1])
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
            interval_cases d2
            · exact Nat.le_of_lt_succ (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
            · simp only [Nat.reduceSub, and_self, ↓reduceIte] at h2cyc_cap
              have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
                (Nat.add_le_add h2cyc_cap (Nat.add_le_add hy3_k3
                  (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) (Nat.add_le_add hx1_in hx1_out))))
              exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
            · have hp3 := hcap_path3 ⟨rfl, rfl, rfl⟩
              have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR1)
                (Nat.add_le_add hp3 (Nat.add_le_add hy3_k3
                  (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi) (Nat.add_le_add hx1_in hx1_out))))
              exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
            have hd_cases : d2 = 1 ∨ d2 = 2 ∨ d2 = 3 := by
              clear hst h2c h2t1 h1k3b hvert ht2d ht_sum hy3_eq hy3_k3 ht0_k3a hx1_in hx1_out
                h2cyc_cap hcap_path3 hdead_six hG hH hGH hB h6 hR1 hR2 hy3_hi hcap hmid h12 hm
                hc2_le; omega
            rcases hd_cases with rfl | rfl | rfl
            · exact Nat.le_of_lt_succ (by linarith only [hst, ht2d, hy3_hi, hx1_in, hx1_out, hR1])
            · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 4 hR1)
                (Nat.add_le_add hR2 (Nat.add_le_add (Nat.mul_le_mul_left 3 hy3_k3)
                  (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi)
                    (Nat.mul_le_mul_left 6 (Nat.add_le_add hx1_in hx1_out)))))
              exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
            · have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 4 hR1)
                (Nat.add_le_add hR2 (Nat.add_le_add (Nat.mul_le_mul_left 3 hy3_k3)
                  (Nat.add_le_add (Nat.mul_le_mul_left 6 hy3_hi)
                    (Nat.mul_le_mul_left 6 (Nat.add_le_add hx1_in hx1_out)))))
              exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
            exact Nat.le_of_lt_succ
              (by linarith only [hst, h2c, h2t1, h1k3b, hd2, ht_sum, hy3_eq, hx1_in, hx1_out,
                hR1])
          · simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hd2
            have hd5 : d2 = 5 := by linarith only [hvert', hd2]
            subst hd5
            have hcomb := Nat.add_le_add (Nat.mul_le_mul_left 2 hR2)
              (Nat.add_le_add (Nat.mul_le_mul_left 2 hy3_hi)
                (Nat.add_le_add (Nat.mul_le_mul_left 4 hx1_in) (Nat.mul_le_mul_left 7 hx1_out)))
            exact Nat.le_of_lt_succ (by linarith only [hcomb, hst])
        rw [ckrFormula_def]
        exact le_trans (Int.ofNat_le.mpr (by simpa [rem, add_assoc] using hle)) (by decide)

/-- Universal double-counting bound `|V| ≤ 2(s + t)` in any `3`-core-free CKR family without
paired coordinates and with triangle links of size at most `4`. -/
theorem card_le_two_mul_nonempty_lits (hV : IsCKRFamily V) (hNoCore : ∀ A, ¬ IsThreeCore V A)
    (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4) :
    V.card ≤ 2 * (univ.filter fun l : Lit n ↦ (litVecs V l).Nonempty).card := by
  classical rw [← card_starLits_add_triLits hV, card_V_eq]
  have ⟨ht_sum, hy3_eq⟩ := triPart_counts hV hNoCore hNoPair
  have hB := bound_B_of_small hV hNoCore hNoPair hTri (empty_subset _) (empty_subset _)
    (fun _ h ↦ absurd h (by simp))
  simp only [card_empty, add_zero] at hB
  exact lp_universal_no_core degTwoStdVerts_card_le (bound_t2 hV hNoCore hNoPair) ht_sum hy3_eq
    (bound_x1In hV hNoPair) (bound_x1Out hV) (bound_G hV) (bound_H hV) halfEdge_partition_le hB

/-- CKR upper bound for `3`-core-free acyclic families containing at least one twin `2`-cycle. -/
theorem no_core_twin_le_ckrFormula (hn : 5 ≤ n) (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A) (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4)
    (hAcyc : ¬ HasStdCycle V) (htw : (twinPairs V).Nonempty) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → V.card ≤ 28) := by
  classical rw [card_V_eq]
  have ⟨ht_sum, hy3_eq⟩ := triPart_counts hV hNoCore hNoPair
  obtain ⟨k3a, k3b, hy3_k3, ht0_k3a, _, hB, hc2s_or⟩ :=
    split_k3_bounds hV hNoCore hNoPair hTri
  have hcap := card_twoCycleVecs_eq (V := V) ▸ bound_twoCycleVecs_cap hV hNoPair
  rcases hc2s_or with _ | _
  · exact lp_no_core_twin_bound hn (card_starLits_add_triLits_le hV) (card_pos.mpr htw)
      (degTwoStdVerts_card_lt_of_acyclic hAcyc)
      (bound_t2 hV hNoCore hNoPair) ht_sum hy3_eq hy3_k3 ht0_k3a (bound_x1In hV hNoPair)
      (bound_x1Out hV) hcap (bound_G hV) (bound_H hV) halfEdge_partition_le hB
  · exact lp_no_core_twin_no_hc2s hn (card_starLits_add_triLits_le hV) (card_pos.mpr htw)
      (degTwoStdVerts_card_lt_of_acyclic hAcyc) (bound_t2 hV hNoCore hNoPair) ht_sum hy3_eq
      hy3_k3 ht0_k3a (bound_x1In hV hNoPair) (bound_x1Out hV) hcap (bound_G hV) (bound_H hV)
      halfEdge_partition_le hB

/-- CKR upper bound for `3`-core-free acyclic families without twin `2`-cycles, given the
small-configuration slack inequalities. -/
theorem no_core_std_le_ckrFormula_of_slacks (hn : 5 ≤ n) (hV : IsCKRFamily V)
    (hNoCore : ∀ A, ¬ IsThreeCore V A) (hNoPair : ¬ HasPairedCoord V)
    (hTri : ∀ l T, litKind V l = .triangle T → (litVecs V l).card ≤ 4)
    (hAcyc : ¬ HasStdCycle V) (hNoTwin : twinPairs V = ∅)
    (h6d : ¬ (n = 6 ∧ (degTwoStdVerts V).Nonempty))
    (h31 : (stdTwoCycles V).card = 3 ∧ (degTwoStdVerts V).card = 1 →
      (twoCycleVecs V).card + 1 ≤ 3 * (n - 2))
    (h32 : n = 7 ∧ (stdTwoCycles V).card = 3 ∧ (degTwoStdVerts V).card = 2 →
      (twoCycleVecs V).card + 2 ≤ 15 + (deadHalfEdges V).card)
    (h62 : n = 6 ∧ (stdTwoCycles V).card = 2 ∧ (degTwoStdVerts V).card = 0 →
      ((twoCycleVecs V).card = 8 → 4 ≤ (deadHalfEdges V).card) ∧
      ((twoCycleVecs V).card = 7 → 2 ≤ (deadHalfEdges V).card)) :
    (V.card : ℤ) ≤ ckrFormula n ∧ (n = 8 → V.card ≤ 28) := by
  classical rw [card_V_eq]
  have hptw0 : (twinPairs V).card = 0 := by rw [hNoTwin, card_empty]
  have ⟨ht_sum, hy3_eq⟩ := triPart_counts hV hNoCore hNoPair
  obtain ⟨k3a, k3b, hy3_k3, ht0_k3a, _, hB, hc2s_or⟩ :=
    split_k3_bounds hV hNoCore hNoPair hTri
  have hcap0 := card_twoCycleVecs_eq (V := V) ▸ bound_twoCycleVecs_cap hV hNoPair
  simp only [hptw0, mul_zero, add_zero] at hcap0
  have h2cyc_cap : (tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card +
      (if (stdTwoCycles V).card = 3 ∧ (degTwoStdVerts V).card = 1 then 1 else 0) ≤
      (stdTwoCycles V).card * (n - 2) := by
    split_ifs with h; · rw [← card_twoCycleVecs_eq, h.1]; exact h31 h
    · omega
  have hcap_p3 : (n = 7 ∧ (stdTwoCycles V).card = 3 ∧ (degTwoStdVerts V).card = 2) →
      (tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card + 2 ≤
        15 + (deadHalfEdges V).card := fun h ↦ by rw [← card_twoCycleVecs_eq]; exact h32 h
  have hdead6 : (n = 6 ∧ (stdTwoCycles V).card = 2 ∧ (degTwoStdVerts V).card = 0) →
      ((tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card = 8 → 4 ≤ (deadHalfEdges V).card) ∧
      ((tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card = 7 →
        2 ≤ (deadHalfEdges V).card) := fun h ↦ by rw [← card_twoCycleVecs_eq]; exact h62 h
  have h6 : ¬ (n = 6 ∧ 1 ≤ (degTwoStdVerts V).card) := fun ⟨h1, h2⟩ ↦ h6d ⟨h1, card_pos.mp h2⟩
  have hx1_in : (tcPart V 0).card ≤ (degTwoStdVerts V).card := by
    have := bound_x1In hV hNoPair; omega
  have hx1_out : (tcPart V 1).card + 4 * (stdTwoCycles V).card ≤ 2 * (starLits V).card := by
    have := bound_x1Out hV; omega
  have hGH : (starHalfEdges V).card + (triHalfEdges V).card + (deadHalfEdges V).card +
      2 * (stdTwoCycles V).card ≤ 2 * (starLits V).card := by
        have := halfEdge_partition_le (V := V); omega
  have hvert : 2 * (stdTwoCycles V).card - (degTwoStdVerts V).card ≤ n := by
    have := vert_count_bound (V := V); omega
  rcases hc2s_or with hc2s | ⟨_, h2t1, h1k3b⟩
  · simp only [hptw0, mul_zero, add_zero] at hc2s
    exact lp_no_core_split_bound hn (card_starLits_add_triLits_le hV) hc2s
      (degTwoStdVerts_card_lt_of_acyclic hAcyc) hvert (bound_t2 hV hNoCore hNoPair) ht_sum hy3_eq
      hy3_k3 ht0_k3a hx1_in hx1_out h2cyc_cap hcap_p3 hdead6 (bound_G hV) (bound_H hV)
      hGH hB h6
  · have h2c : 2 * (stdTwoCycles V).card ≤ (starLits V).card := by
      have := two_mul_c2_add_three_mul_ptw_le_s (V := V); omega
    exact lp_no_core_split_no_hc2s hn (card_starLits_add_triLits_le hV) h2c h2t1 h1k3b
      (degTwoStdVerts_card_lt_of_acyclic hAcyc) hvert (bound_t2 hV hNoCore hNoPair) ht_sum hy3_eq
      hy3_k3 ht0_k3a hx1_in hx1_out h2cyc_cap hcap_p3 hdead6 (bound_G hV) (bound_H hV) hGH hB h6

/-- Residual CKR upper bound outside a unique `3`-core, combining the single-`3`-core clean and
twin-`2`-cycle LP bounds. -/
theorem one_core_rest_le_ckrFormula {n0 n1 n2 m : ℕ} (hsplit : 3 + n0 + n1 + n2 = n)
    (hn0 : 1 ≤ n0) (hn1 : 1 ≤ n1) (hm : m = n0 + n1) {W : Finset (Fin m → ℤ)}
    (hW : IsCKRFamily W) (Z1 : Finset (Fin m)) (hZ1_card : Z1.card = n1)
    (hZ1_empty : ∀ z ∈ Z1, ∃ b, litVecs W (z, b) = ∅)
    (hu0_ne : n0 = 1 → ∀ u, u ∉ Z1 → ∀ b, (litVecs W (u, b)).Nonempty)
    (hNoCore : ∀ A, ¬ IsThreeCore W A) (hNoPair : ¬ HasPairedCoord W)
    (hTri : ∀ l T, litKind W l = .triangle T → (litVecs W l).card ≤ 4) :
    ((4 + 3 * n1 + 3 * n2 + W.card : ℕ) : ℤ) ≤ ckrFormula n ∧
      (n = 8 → 4 + 3 * n1 + 3 * n2 + W.card ≤ 28) := by
  classical
  set U0 : Finset (Fin m) := univ \ Z1
  have hU0_card : U0.card = n0 := by
    have := card_sdiff_add_card_eq_card (subset_univ Z1); simp only [card_univ,
      Fintype.card_fin] at this
    change U0.card + Z1.card = m at this; omega
  have hempty_val : ∀ {z : Fin m} {b : Bool} {v : Fin m → ℤ}, litVecs W (z, b) = ∅ →
      v ∈ W → z ∈ vecSupp v → v z = litSign (!b) := fun {z b v} hzb hv hzv ↦ by
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hW.isTernarySeq hv) hzv with h | h <;> cases b
    · simpa
    · exact absurd (mem_litVecs (l := (z, true)).mpr ⟨hv, by simpa using h⟩) (by rw [hzb]; simp)
    · exact absurd (mem_litVecs (l := (z, false)).mpr ⟨hv, by simpa using h⟩) (by rw [hzb]; simp)
    · simpa
  have hst : (starLits W).card + (triLits W).card ≤ 2 * n0 + n1 := by
    let f : Fin m → Lit m := fun z ↦ if h : z ∈ Z1 then (z, (hZ1_empty z h).choose) else (z, true)
    have hdisj : Disjoint (univ.filter fun l : Lit m ↦ (litVecs W l).Nonempty) (Z1.image f) :=
      disjoint_left.mpr fun l h1 h2 ↦ by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h2; simp only [f, hz, ↓reduceDIte] at h1
        exact (ne_empty_iff_nonempty.mpr (mem_filter.mp h1).2) (hZ1_empty z hz).choose_spec
    have hfc : (Z1.image f).card = n1 := by
      rw [card_image_of_injOn fun z₁ h₁ z₂ h₂ heq ↦ by
        simp only [f, mem_coe.mp h₁, mem_coe.mp h₂, ↓reduceDIte, Prod.mk.injEq] at heq; exact heq.1,
          hZ1_card]
    have hle : (univ.filter fun l : Lit m ↦ (litVecs W l).Nonempty).card + (Z1.image f).card ≤
      2 * m := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])
    rw [← card_starLits_add_triLits hW, hfc] at hle; omega
  have htri_Z1_le3 : ∀ l T, litKind W l = .triangle T → 2 ≤ (T ∩ Z1).card →
      (litVecs W l).card ≤ 3 := fun l T hT h2Z ↦
    card_tri_le_three_of_forced hW hT fun e he ↦ by
      obtain ⟨heT, he2⟩ := mem_powersetCard.mp he; have ⟨hT3, _, _, _, _⟩ :=
        litKind_triangle_spec hW hT
      have hne : (e ∩ Z1).Nonempty := by
        by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
        have hdis : Disjoint e (T ∩ Z1) := disjoint_left.mpr fun x h1 h2 ↦
          notMem_empty x (h0 ▸ mem_inter.mpr ⟨h1, (mem_inter.mp h2).2⟩)
        have := card_le_card (union_subset heT (inter_subset_left (s₂ := Z1)))
        rw [card_union_of_disjoint hdis] at this; omega
      obtain ⟨z, hz⟩ := hne; obtain ⟨hze, hzZ⟩ := mem_inter.mp hz; obtain ⟨bz, hbz⟩ :=
        hZ1_empty z hzZ
      exact ⟨z, hze, litSign (!bz), fun w hwl hwe ↦
        hempty_val hbz (mem_litVecs.mp hwl).1 (erase_subset l.1 _ (hwe.symm ▸ hze))⟩
  have hy3_not_Z1 : ∀ e ∈ stdTwoCycles W, (y3OfCyc W e).Nonempty → ∀ l ∈ e, l.1 ∈ U0 := by
    intro e he ⟨v, hv⟩ l hl; obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp he
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨wa, hwa, _, hwaa⟩, ⟨wb, hwb, _, hwbb⟩⟩ :=
      y3OfCyc_elem_spec hW hstd hv
    refine mem_sdiff.mpr ⟨mem_univ _, fun hz ↦ ?_⟩; obtain ⟨bz, hbz⟩ := hZ1_empty l.1 hz
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · rcases Bool.eq_or_eq_not bz sa with rfl | rfl <;>
        [exact (ne_empty_iff_nonempty.mpr (litKind_star_spec (twoCycle_l hstd.1)).1) hbz;
         exact (ne_empty_iff_nonempty.mpr ⟨wa, mem_litVecs.mpr ⟨(mem_litVecs.mp hwa).1, hwaa⟩⟩) hbz]
    · rcases Bool.eq_or_eq_not bz sb with rfl | rfl <;>
        [exact (ne_empty_iff_nonempty.mpr (litKind_star_spec (twoCycle_r hstd.1)).1) hbz;
         exact (ne_empty_iff_nonempty.mpr ⟨wb, mem_litVecs.mpr ⟨(mem_litVecs.mp hwb).1, hwbb⟩⟩) hbz]
  have hy3_cap : (tcPart W 2).card ≤ 3 * (stdTwoCycles W).card := by
    rw [← sum_card_y3OfCyc hW hNoPair]
    exact (sum_le_sum (g := fun _ ↦ 3) fun e he ↦ by
      obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp he
      exact (y3OfCyc_analysis hW hNoCore hNoPair hstd).1).trans (by simp [mul_comm])
  have ⟨ht_sum, hy3_eq⟩ := triPart_counts hW hNoCore hNoPair
  have hG := bound_G hW; have hH := bound_H hW; have hGH_base := halfEdge_partition_le (V := W)
  have hB0 : 3 * (remPart W 4).card + 2 * (remPart W 3).card + (remPart W 1).card +
      (remPart W 2).card ≤
        (triPart W 2).card + 3 * (triPart W 1).card + 4 * (triPart W 0).card := by
    simpa using bound_B_of_small hW hNoCore hNoPair hTri (empty_subset _) (empty_subset _)
      (fun _ h ↦ absurd h (by simp))
  have hW_eq : 4 + 3 * n1 + 3 * n2 + W.card = 4 + 3 * n1 + 3 * n2 +
      ((tcPart W 0).card + (tcPart W 1).card) + (tcPart W 2).card + (remPart W 0).card +
      (remPart W 1).card + (remPart W 2).card + (remPart W 3).card + (remPart W 4).card := by
    rw [card_V_eq]; omega
  rw [hW_eq]
  by_cases htw_e : twinPairs W = ∅
  · have hptw0 : (twinPairs W).card = 0 := by rw [htw_e, card_empty]
    have hc2s : 2 * (stdTwoCycles W).card ≤ (starLits W).card := by
      have := two_mul_c2_add_three_mul_ptw_le_s (V := W); omega
    have h2cyc_cap : (tcPart W 0).card + (tcPart W 1).card + (tcPart W 2).card ≤
        (stdTwoCycles W).card * (n0 + n1 - 2) := by
      have hcap := card_twoCycleVecs_eq (V := W) ▸ bound_twoCycleVecs_cap hW hNoPair
      rw [hptw0, mul_zero, add_zero] at hcap; exact hcap.trans (Nat.mul_le_mul_left _ (by omega))
    by_cases h1 : n0 = 1
    · obtain ⟨u, hu⟩ := card_eq_one.mp (hU0_card.trans h1)
      have huZ : u ∉ Z1 := (mem_sdiff.mp (hu ▸ mem_singleton_self u)).2
      have hZ1_of_ne : ∀ z : Fin m, z ≠ u → z ∈ Z1 := fun z hzu ↦ by
        by_contra hz; exact hzu (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨mem_univ _, hz⟩))
      have hy3_0 : (tcPart W 2).card = 0 := by
        rw [← sum_card_y3OfCyc hW hNoPair]; refine sum_eq_zero fun e he ↦ ?_; by_contra hne
        obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp he
        have hpos := card_pos.mp (Nat.pos_of_ne_zero hne)
        exact hstd.1.fst_ne (card_le_one.mp (hU0_card ▸ h1.le) a
          (hy3_not_Z1 _ he hpos (a, sa) (by simp)) b (hy3_not_Z1 _ he hpos (b, sb) (by simp)))
      set Pu : Finset (Lit m) := {(u, true), (u, false)}
      set Su := Pu.filter (· ∈ starLits W); set Tu := Pu.filter (· ∈ triLits W)
      have hu0 : Su.card + Tu.card = 2 := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun l h1' h2' ↦ by
          obtain ⟨c, hc⟩ := mem_starLits.mp (mem_filter.mp h1').2
          obtain ⟨T, hT⟩ := mem_triLits.mp (mem_filter.mp h2').2; rw [hc] at hT; cases hT)]
        have heq : Su ∪ Tu = Pu := by
          ext l; simp only [Su, Tu, Pu, mem_union, mem_filter, mem_insert, mem_singleton]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hl ↦ ?_⟩
          cases hk : litKind W l with
          | empty => exact absurd ((litKind_empty_iff hW).mp hk) (ne_empty_iff_nonempty.mpr
              (by rcases hl with rfl | rfl <;> exact hu0_ne h1 u huZ _))
          | star c => exact Or.inl ⟨hl, mem_starLits.mpr ⟨c, hk⟩⟩
          | triangle T => exact Or.inr ⟨hl, mem_triLits.mpr ⟨T, hk⟩⟩
        rw [heq, card_pair (fun h ↦ Bool.noConfusion (congrArg Prod.snd h))]
      set E_Z1 := (stdTwoCycles W).filter fun e ↦ ∀ l ∈ e, l.1 ∈ Z1
      set E_u := (stdTwoCycles W).filter fun e ↦ ∃ l ∈ e, l.1 = u
      have hEu_le : E_u.card ≤ Su.card := by
        let g : Finset (Lit m) → Lit m :=
          fun e ↦ if h : ∃ l ∈ e, l.1 = u then h.choose else (u, true)
        have hg_inj : Set.InjOn g (E_u : Set (Finset (Lit m))) := fun e₁ h₁ e₂ h₂ heq ↦ by
          obtain ⟨he1, hex1⟩ := mem_filter.mp h₁; obtain ⟨he2, hex2⟩ := mem_filter.mp h₂
          have h1g : g e₁ ∈ e₁ := by simp only [g, hex1, ↓reduceDIte]; exact hex1.choose_spec.1
          have h2g : g e₂ ∈ e₂ := by simp only [g, hex2, ↓reduceDIte]; exact hex2.choose_spec.1
          exact stdTwoCycles_eq_of_mem he1 he2 h1g (heq ▸ h2g)
        rw [← card_image_of_injOn hg_inj]; refine card_le_card fun _ hx ↦ ?_
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx; obtain ⟨heS, hex⟩ := mem_filter.mp he
        have hm : g e ∈ e ∧ (g e).1 = u := by simp only [g, hex, ↓reduceDIte]; exact hex.choose_spec
        obtain ⟨l₁, l₂, hstd, heq_e⟩ := mem_stdTwoCycles.mp heS
        have hl_star : g e ∈ starLits W := by
          rw [heq_e] at hm ⊢; rw [mem_insert, mem_singleton] at hm
          rcases hm.1 with h | h
          · rw [h]; exact mem_starLits.mpr ⟨l₂.1, twoCycle_l hstd.1⟩
          · rw [h]; exact mem_starLits.mpr ⟨l₁.1, twoCycle_r hstd.1⟩
        refine mem_filter.mpr ⟨?_, hl_star⟩
        rcases hge : g e with ⟨x, s⟩; rw [hge] at hm; cases hm.2; cases s <;> simp [Pu]
      have hEZ1_ge : (stdTwoCycles W).card - Su.card ≤ E_Z1.card := by
        have hsub : stdTwoCycles W ⊆ E_Z1 ∪ E_u := fun e he ↦ by
          by_cases hex : ∃ l ∈ e, l.1 = u
          · exact mem_union_right _ (mem_filter.mpr ⟨he, hex⟩)
          · push Not at hex
            exact mem_union_left _ (mem_filter.mpr ⟨he, fun l hl ↦ hZ1_of_ne l.1 (hex l hl)⟩)
        have := (card_le_card hsub).trans (card_union_le _ _); omega
      set D := Su ∪ E_Z1.biUnion id
      have hD_disj : Disjoint Su (E_Z1.biUnion id) := disjoint_left.mpr fun l h1' h2' ↦ by
        obtain ⟨e, he, hle⟩ := mem_biUnion.mp h2'; simp only [id_eq] at hle
        have hlu : l.1 = u := by
          rcases mem_insert.mp (mem_filter.mp h1').1 with rfl | h
          · rfl
          · rw [mem_singleton.mp h]
        exact huZ (hlu ▸ (mem_filter.mp he).2 l hle)
      have hEZ_card : (E_Z1.biUnion id).card = 2 * E_Z1.card := by
        rw [card_biUnion]
        · rw [sum_congr rfl (g := fun _ ↦ 2) fun e he ↦ by
            obtain ⟨_, _, hst, rfl⟩ := mem_stdTwoCycles.mp (mem_filter.mp he).1
            exact card_pair (fun h ↦ hst.1.fst_ne (congrArg Prod.fst h)),
            sum_const, smul_eq_mul, mul_comm]
        · intro e₁ h₁ e₂ h₂ hne; exact disjoint_left.mpr fun l hl1 hl2 ↦
            hne (stdTwoCycles_eq_of_mem (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hl1 hl2)
      have hD_le : D.card ≤ (deadHalfEdges W).card := (card_le_card fun l hl ↦ by
        have ⟨c, hcZ, hkc⟩ : ∃ c ∈ Z1, litKind W l = .star c := by
          rcases mem_union.mp hl with hS | hE
          · obtain ⟨hP, hst⟩ := mem_filter.mp hS; obtain ⟨c, hc⟩ := mem_starLits.mp hst
            have hcu : c ≠ u := by
              have hcl := (litKind_star_mem_vecSupp hc).1
              simp only [Pu, mem_insert, mem_singleton] at hP
              rcases hP with rfl | rfl <;> exact hcl
            exact ⟨c, hZ1_of_ne c hcu, hc⟩
          · obtain ⟨e, he, hle⟩ := mem_biUnion.mp hE; simp only [id_eq] at hle
            obtain ⟨l₁, l₂, hst, rfl⟩ := mem_stdTwoCycles.mp (mem_filter.mp he).1
            simp only [mem_insert, mem_singleton] at hle
            rcases hle with rfl | rfl <;>
              [exact ⟨l₂.1, (mem_filter.mp he).2 l₂ (by simp), twoCycle_l hst.1⟩;
               exact ⟨l₁.1, (mem_filter.mp he).2 l₁ (by simp), twoCycle_r hst.1⟩]
        obtain ⟨bc, hbc⟩ := hZ1_empty c hcZ
        exact mem_image (f := Prod.fst).mpr ⟨(l, (c, bc)), mem_deadHalfEdges.mpr ⟨hkc, fun h2c ↦
          (ne_empty_iff_nonempty.mpr (litKind_star_spec (twoCycle_r h2c)).1) hbc,
          filter_eq_empty_iff.mpr fun v hv ⟨_, hvc⟩ ↦
            notMem_empty v (hbc ▸ mem_litVecs (l := (c, bc)).mpr ⟨hv, hvc⟩)⟩, rfl⟩).trans
        card_image_le
      have hTu_sub : Tu ⊆ triPart W 0 := fun l hl ↦ mem_triPart.mpr ⟨(mem_filter.mp hl).2,
        Nat.eq_zero_of_le_zero ((card_le_card y3OfLit_subset_tcPart_two).trans hy3_0.le)⟩
      have hTu_sm : ∀ l ∈ Tu ∪ ∅, (litVecs W l).card ≤ 3 := fun l hl ↦ by
        rw [union_empty] at hl; obtain ⟨hP, hT'⟩ := mem_filter.mp hl
        obtain ⟨T, hT⟩ := mem_triLits.mp hT'
        have ⟨hT3, hlT, _, _, _⟩ := litKind_triangle_spec hW hT
        have hlu : l.1 = u := by
          simp only [Pu, mem_insert, mem_singleton] at hP; rcases hP with rfl | rfl <;> rfl
        have hTZ : T ⊆ Z1 := fun z hz ↦ hZ1_of_ne z fun hzu ↦ hlT (hlu ▸ hzu ▸ hz)
        exact htri_Z1_le3 l T hT (by rw [inter_eq_left.mpr hTZ, hT3]; decide)
      have hB1 : 3 * (remPart W 4).card + 2 * (remPart W 3).card + (remPart W 1).card +
          (remPart W 2).card + Tu.card ≤ (triPart W 2).card + 3 * (triPart W 1).card +
          4 * (triPart W 0).card := by
        simpa using bound_B_of_small hW hNoCore hNoPair hTri hTu_sub (empty_subset _) hTu_sm
      rw [card_union_of_disjoint hD_disj, hEZ_card] at hD_le
      exact lp_one_core_clean hsplit hn0 hn1 hst hc2s (fun _ ↦ hu0) ht_sum hy3_eq hy3_cap
        (fun _ ↦ hy3_0) (fun h2 ↦ by omega) h2cyc_cap (by omega) hH
        (by simp only [h1, ↓reduceIte]; omega)
        (by simp only [h1, ↓reduceIte]; exact hB1)
    · have hy3_n0_two : n0 = 2 → (tcPart W 2).card ≤ 3 := fun h2 ↦ by
        rw [← sum_card_y3OfCyc hW hNoPair]
        set Epos := (stdTwoCycles W).filter fun e ↦ (y3OfCyc W e).Nonempty
        have hE1 : Epos.card ≤ 1 := card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
          obtain ⟨he1, hne1⟩ := mem_filter.mp h₁; obtain ⟨he2, hne2⟩ := mem_filter.mp h₂
          obtain ⟨⟨a₁, s₁⟩, ⟨b₁, t₁⟩, hst1, rfl⟩ := mem_stdTwoCycles.mp he1
          obtain ⟨⟨a₂, s₂⟩, ⟨b₂, t₂⟩, hst2, rfl⟩ := mem_stdTwoCycles.mp he2
          have hUeq : U0 = {a₁, b₁} := finset_pair_of_subset (hU0_card.trans h2) hst1.1.fst_ne
            (hy3_not_Z1 _ he1 hne1 (a₁, s₁) (by simp)) (hy3_not_Z1 _ he1 hne1 (b₁, t₁) (by simp))
          have ha2 : a₂ ∈ ({a₁, b₁} : Finset (Fin m)) :=
            hUeq ▸ hy3_not_Z1 _ he2 hne2 (a₂, s₂) (by simp)
          have hb2 : b₂ ∈ ({a₁, b₁} : Finset (Fin m)) :=
            hUeq ▸ hy3_not_Z1 _ he2 hne2 (b₂, t₂) (by simp)
          simp only [mem_insert, mem_singleton] at ha2 hb2
          have hsame : ∀ x y : Fin m, ∀ sx sy sx' sy' : Bool, IsStdTwoCycle W (x, sx) (y, sy) →
              IsStdTwoCycle W (x, sx') (y, sy') → ({(x, sx), (y, sy)} : Finset (Lit m)) =
              {(x, sx'), (y, sy')} := fun x y sx sy sx' sy' h1' h2' ↦ by
            have hsx : sx = sx' := by_contra fun h ↦ h1'.2.1 (by
              have : sx' = !sx := by cases sx <;> cases sx' <;> simp_all
              simpa [litNeg_def, this] using twoCycle_l h2'.1)
            subst hsx; rw [isStdTwoCycle_unique_right h1' h2']
          rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact absurd rfl hst2.1.fst_ne
          · exact hsame _ _ _ _ _ _ hst1 hst2
          · exact (hsame _ _ _ _ _ _ hst1 (isStdTwoCycle_symm hst2)).trans (pair_comm _ _)
          · exact absurd rfl hst2.1.fst_ne
        rw [← sum_subset (filter_subset _ _) fun e he hne ↦ by
          have h0 : y3OfCyc W e = ∅ :=
            not_nonempty_iff_eq_empty.mp fun h ↦ hne (mem_filter.mpr ⟨he, h⟩)
          rw [h0, card_empty]]
        exact (sum_le_sum (g := fun _ ↦ 3) fun e he ↦ by
          obtain ⟨⟨a, sa⟩, ⟨b, sb⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp (mem_filter.mp he).1
          exact (y3OfCyc_analysis hW hNoCore hNoPair hstd).1).trans
          (by simp only [sum_const, smul_eq_mul]; change Epos.card * 3 ≤ 3; linarith only [hE1])
      exact lp_one_core_clean (s0_loss := 0) (t0_loss := 0) hsplit hn0 hn1 hst hc2s
        (fun h ↦ absurd h h1) ht_sum hy3_eq hy3_cap (fun h ↦ absurd h h1) hy3_n0_two h2cyc_cap
        (by omega) hH (by simp only [h1, ↓reduceIte]; omega)
        (by simp only [h1, ↓reduceIte, add_zero]; exact hB0)
  · have htw : (twinPairs W).Nonempty := ne_empty_iff_nonempty.mp htw_e
    have htw_U0 : ∀ t ∈ twinPairs W, t.1 ∈ U0 ∧ t.2.1 ∈ U0 := fun ⟨a, b, sb⟩ ht ↦ by
      have htw' := mem_twinPairs.mp ht
      refine ⟨mem_sdiff.mpr ⟨mem_univ _, fun hz ↦ ?_⟩, mem_sdiff.mpr ⟨mem_univ _, fun hz ↦ ?_⟩⟩
      · obtain ⟨ba, hba⟩ := hZ1_empty a hz
        exact (ne_empty_iff_nonempty.mpr
          (litKind_star_spec (star_at_bool_eq ba htw'.2.1 htw'.2.2.1)).1) hba
      · obtain ⟨bb, hbb⟩ := hZ1_empty b hz
        rcases Bool.eq_or_eq_not bb sb with rfl | rfl
        · exact (ne_empty_iff_nonempty.mpr (litKind_star_spec htw'.2.2.2.1).1) hbb
        · exact hNoPair ⟨a, b, htw'.1, htw'.2.1, htw'.2.2.1, fun v hv hbv ↦
            (litKind_star_mem_vecSupp htw'.2.2.2.1).2 v (mem_litVecs.mpr ⟨hv, by
              simpa [Bool.not_not] using hempty_val hbb hv hbv⟩)⟩
    have ⟨⟨a₀, b₀, sb₀⟩, ht₀⟩ := htw
    have htw0 : IsTwinTwoCycle W a₀ b₀ sb₀ := mem_twinPairs.mp ht₀
    have h2n0 : 2 ≤ n0 := hU0_card ▸ (card_pair htw0.1).symm.trans_le (card_le_card fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact (htw_U0 _ ht₀).1; exact (htw_U0 _ ht₀).2])
    by_cases h2 : n0 = 2
    · have hUeq : U0 = {a₀, b₀} := finset_pair_of_subset (hU0_card.trans h2)
        htw0.1 (htw_U0 _ ht₀).1 (htw_U0 _ ht₀).2
      have hptw1 : (twinPairs W).card = 1 := by
        have heq : twinPairs W = {(a₀, b₀, sb₀)} := by
          ext ⟨a, b, sb⟩; simp only [mem_singleton, Prod.mk.injEq]
          refine ⟨fun ht ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ ht₀⟩
          have haU : a ∈ ({a₀, b₀} : Finset (Fin m)) := hUeq ▸ (htw_U0 _ ht).1
          simp only [mem_insert, mem_singleton] at haU
          rcases haU with rfl | rfl
          · have htw' : IsTwinTwoCycle W a b sb := mem_twinPairs.mp ht
            obtain ⟨rfl, rfl⟩ := isTwinTwoCycle_unique_of_fst htw' htw0; exact ⟨rfl, rfl, rfl⟩
          · exact absurd rfl (isTwinTwoCycle_fst_ne_snd (mem_twinPairs.mp ht) htw0)
        rw [heq, card_singleton]
      have hy3_0 : (tcPart W 2).card = 0 := by
        rw [← sum_card_y3OfCyc hW hNoPair]; refine sum_eq_zero fun e he ↦ ?_; by_contra hne
        obtain ⟨⟨x, sx⟩, ⟨y, sy⟩, hstd, rfl⟩ := mem_stdTwoCycles.mp he
        have hpos := card_pos.mp (Nat.pos_of_ne_zero hne)
        have hxU : x ∈ ({a₀, b₀} : Finset (Fin m)) := hUeq ▸ hy3_not_Z1 _ he hpos (x, sx) (by simp)
        have hyU : y ∈ ({a₀, b₀} : Finset (Fin m)) := hUeq ▸ hy3_not_Z1 _ he hpos (y, sy) (by simp)
        simp only [mem_insert, mem_singleton] at hxU hyU
        rcases hxU with rfl | rfl
        · exact not_isStdTwoCycle_of_twin_fst htw0 hstd
        · rcases hyU with rfl | rfl
          · exact not_isStdTwoCycle_of_twin_fst htw0 (isStdTwoCycle_symm hstd)
          · exact hstd.1.fst_ne rfl
      set S0_tw : Finset (Lit m) := if (b₀, !sb₀) ∈ triLits W then {(b₀, !sb₀)} else ∅
      have hloss : 1 ≤ (deadHalfEdges W).card + S0_tw.card := by
        cases hk : litKind W (b₀, !sb₀) with
        | empty => exfalso; exact hNoPair ⟨a₀, b₀, htw0.1, htw0.2.1, htw0.2.2.1, fun v hv hbv ↦
            (litKind_star_mem_vecSupp htw0.2.2.2.1).2 v (mem_litVecs.mpr ⟨hv, by
              simpa [Bool.not_not] using hempty_val ((litKind_empty_iff hW).mp hk) hv hbv⟩)⟩
        | star c =>
          have hcZ : c ∈ Z1 := by
            by_contra hnc; have hcU : c ∈ ({a₀, b₀} : Finset (Fin m)) :=
              hUeq ▸ mem_sdiff.mpr ⟨mem_univ _, hnc⟩
            simp only [mem_insert, mem_singleton] at hcU
            rcases hcU with rfl | rfl
            · exact htw0.2.2.2.2 hk
            · exact (litKind_star_mem_vecSupp hk).1 rfl
          obtain ⟨bc, hbc⟩ := hZ1_empty c hcZ
          have : 1 ≤ (deadHalfEdges W).card := card_pos.mpr ⟨((b₀, !sb₀), (c, bc)),
            mem_deadHalfEdges.mpr ⟨hk, fun h2c ↦ (ne_empty_iff_nonempty.mpr
              (litKind_star_spec (twoCycle_r h2c)).1) hbc, filter_eq_empty_iff.mpr fun v hv ⟨_,
                hvc⟩ ↦
              notMem_empty v (hbc ▸ mem_litVecs (l := (c, bc)).mpr ⟨hv, hvc⟩)⟩⟩
          omega
        | triangle T =>
          have : S0_tw.card = 1 := by
            simp [S0_tw, show (b₀, !sb₀) ∈ triLits W from mem_triLits.mpr ⟨T, hk⟩]
          omega
      have hS0_sub : S0_tw ⊆ triPart W 0 := fun l hl ↦ by
        simp only [S0_tw] at hl; split_ifs at hl with h
        · exact mem_singleton.mp hl ▸ mem_triPart.mpr ⟨h, Nat.eq_zero_of_le_zero
            ((card_le_card y3OfLit_subset_tcPart_two).trans hy3_0.le)⟩
        · exact absurd hl (notMem_empty _)
      have hS0_sm : ∀ l ∈ S0_tw ∪ ∅, (litVecs W l).card ≤ 3 := fun l hl ↦ by
        rw [union_empty] at hl; simp only [S0_tw] at hl; split_ifs at hl with h
        · obtain rfl := mem_singleton.mp hl; obtain ⟨T, hT⟩ := mem_triLits.mp h
          have ⟨hT3, hbT, _, _, _⟩ := litKind_triangle_spec hW hT
          have hsub : T.erase a₀ ⊆ T ∩ Z1 := fun z hz ↦ by
            obtain ⟨hza, hzT⟩ := mem_erase.mp hz; refine mem_inter.mpr ⟨hzT, by_contra fun hnz ↦ ?_⟩
            have hzU : z ∈ ({a₀, b₀} : Finset (Fin m)) := hUeq ▸ mem_sdiff.mpr ⟨mem_univ _, hnz⟩
            simp only [mem_insert, mem_singleton] at hzU
            rcases hzU with rfl | rfl <;> [exact hza rfl; exact hbT hzT]
          exact htri_Z1_le3 _ T hT ((by
            by_cases haT : a₀ ∈ T
            · rw [card_erase_of_mem haT, hT3]
            · rw [erase_eq_of_notMem haT, hT3]; omega :
            2 ≤ (T.erase a₀).card).trans (card_le_card hsub))
        · exact absurd hl (notMem_empty _)
      exact lp_one_core_twin hsplit h2n0 hn1 (card_pos.mpr htw) hst
        ht_sum hy3_eq hy3_cap (fun _ ↦ ⟨hy3_0, hptw1, hloss⟩)
        (by omega) hH hGH_base
        (by simpa using bound_B_of_small hW hNoCore hNoPair hTri hS0_sub (empty_subset _) hS0_sm)
    · exact lp_one_core_twin (lossB := 0) hsplit h2n0 hn1 (card_pos.mpr htw) hst
        ht_sum hy3_eq hy3_cap (fun h ↦ absurd h h2)
        (by omega) hH hGH_base (by simpa using hB0)

end

end Combinatorics.CKR
