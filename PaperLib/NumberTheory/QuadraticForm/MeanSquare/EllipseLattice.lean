module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Ellipse Lattice Point Counting with Congruences

This module proves elementary `O(√x)` lattice-point counting asymptotics in ellipses
`{ (u, v) ∈ ℤ² | 1 ≤ f(u, v) ≤ x }` subject to congruence conditions
`(u, v) ≡ (u₀, v₀) (mod M)` for every positive-definite integral binary quadratic form
`f : TauCeti.BinaryQuadraticForm ℤ`, using only standard Lean axioms.

## Main declarations

* `TauCeti.BinaryQuadraticForm.ellipseLatticeCountMod`: counts integer lattice points
  `(u, v)` with `1 ≤ f(u, v) ≤ x` and `(u, v) ≡ (u₀, v₀) (mod M)`.
* `TauCeti.BinaryQuadraticForm.sum_ellipseLatticeCountMod_eq_sum_reprShell_filter`:
  summing `ellipseLatticeCountMod` over a residue set `S ⊆ (ZMod M)²` equals the sum of
  shell counts filtered by `S`.
* `TauCeti.BinaryQuadraticForm.isBigO_ellipseLatticeCountMod_sub`:
  `ellipseLatticeCountMod f M u₀ v₀ x - (2 π / (M² √(-Δ(f)))) x = O(√x)`.
* `TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sub`:
  unrestricted ellipse lattice count `∑_{1 ≤ n ≤ x} r_f(n) - (2 π / √(-Δ(f))) x = O(√x)`.
* `TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_coprime_subset_sub`:
  subset-filtered ellipse count `O(√x)` asymptotic for any `S : Finset (ZMod M × ZMod M)`.
* `TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_coprime_sub`:
  coprime-filtered sum `∑_{1 ≤ n ≤ x, gcd(n, M) = 1} r_f(n)` with `O(√x)` error term.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Asymptotics Filter Finset
open scoped Real

namespace TauCeti.BinaryQuadraticForm

/-- Number of integer pairs `(u, v)` with `1 ≤ f(u, v) ≤ x` and `(u, v) ≡ (u₀, v₀) (mod M)`. -/
noncomputable def ellipseLatticeCountMod
    (f : BinaryQuadraticForm ℤ) (M : ℕ) (u₀ v₀ : ZMod M) (x : ℝ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    #{p ∈ f.reprShell n | (p.1 : ZMod M) = u₀ ∧ (p.2 : ZMod M) = v₀}

/-- Defining formula for `ellipseLatticeCountMod`. -/
theorem ellipseLatticeCountMod_def
    (f : BinaryQuadraticForm ℤ) (M : ℕ) (u₀ v₀ : ZMod M) (x : ℝ) :
    f.ellipseLatticeCountMod M u₀ v₀ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        #{p ∈ f.reprShell n | (p.1 : ZMod M) = u₀ ∧ (p.2 : ZMod M) = v₀} := by
  rfl

/-- For `x < 1`, there are no positive integers `n ≤ ⌊x⌋₊`, so `ellipseLatticeCountMod` is `0`. -/
@[simp]
theorem ellipseLatticeCountMod_of_lt_one
    {f : BinaryQuadraticForm ℤ} {M : ℕ} {u₀ v₀ : ZMod M} {x : ℝ} (hx : x < 1) :
    f.ellipseLatticeCountMod M u₀ v₀ x = 0 := by
  rw [ellipseLatticeCountMod_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At `x = 0`, `ellipseLatticeCountMod` vanishes. -/
theorem ellipseLatticeCountMod_zero
    (f : BinaryQuadraticForm ℤ) (M : ℕ) (u₀ v₀ : ZMod M) :
    f.ellipseLatticeCountMod M u₀ v₀ 0 = 0 :=
  ellipseLatticeCountMod_of_lt_one zero_lt_one

/-- Summing `ellipseLatticeCountMod` over a finite set of residue classes `S ⊆ (ZMod M)²` equals
the sum of shell counts filtered by membership in `S`. -/
theorem sum_ellipseLatticeCountMod_eq_sum_reprShell_filter
    (f : BinaryQuadraticForm ℤ) (M : ℕ) (S : Finset (ZMod M × ZMod M)) (x : ℝ) :
    ∑ w ∈ S, f.ellipseLatticeCountMod M w.1 w.2 x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        #{p ∈ f.reprShell n | ((p.1 : ZMod M), (p.2 : ZMod M)) ∈ S} := by
  simp_rw [ellipseLatticeCountMod_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcard :
      ∑ w ∈ S, #{p ∈ f.reprShell n | (p.1 : ZMod M) = w.1 ∧ (p.2 : ZMod M) = w.2} =
        ∑ w ∈ S, ∑ p ∈ f.reprShell n,
          if ((p.1 : ZMod M), (p.2 : ZMod M)) = w then 1 else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [Prod.ext_iff]
  rw [hcard, Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ((p.1 : ZMod M), (p.2 : ZMod M)) ∈ S <;> simp [hp]

/-! ### Elementary 1D integer-interval and Riemann-sum bounds -/

/-- Integers in `[L, R]` congruent to `u₀ (mod M)`. -/
private noncomputable def zmodIcc (M : ℕ) (u₀ : ZMod M) (L R : ℝ) : Finset ℤ :=
  {u ∈ (Finset.Icc ⌈L⌉ ⌊R⌋ : Finset ℤ) | (u : ZMod M) = u₀}

/-- The number of integers in `[A, B]` differs from `B - A` by at most `1`. -/
private theorem abs_card_Icc_ceil_floor_sub_le_one {A B : ℝ} (hAB : A ≤ B) :
    |(#(Finset.Icc ⌈A⌉ ⌊B⌋) : ℝ) - (B - A)| ≤ 1 := by
  by_cases h : ⌈A⌉ ≤ ⌊B⌋
  · have hcard : (#(Finset.Icc ⌈A⌉ ⌊B⌋) : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
      rw [Int.card_Icc]
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊B⌋ + 1 - ⌈A⌉ by omega)
    rw [hcard, abs_le]
    exact ⟨by linarith [Int.sub_one_lt_floor B, Int.ceil_lt_add_one A],
      by linarith [Int.floor_le B, Int.le_ceil A]⟩
  · push Not at h
    rw [Finset.Icc_eq_empty (not_le.mpr h), Finset.card_empty, Nat.cast_zero, zero_sub,
      abs_neg, abs_of_nonneg (by linarith)]
    have h5 : (⌊B⌋ : ℝ) + 1 ≤ (⌈A⌉ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [Int.lt_floor_add_one B, Int.ceil_lt_add_one A]

/-- Upper bound on the number of integers in `[A, B]`. -/
private theorem card_Icc_ceil_floor_le {A B : ℝ} (hAB : A ≤ B) :
    (#(Finset.Icc ⌈A⌉ ⌊B⌋) : ℝ) ≤ (B - A) + 1 := by
  linarith [(abs_le.mp (abs_card_Icc_ceil_floor_sub_le_one hAB)).2]

/-- Bijection identifying integers in `[L, R]` congruent to `u₀ (mod M)` with an integer
interval. -/
private theorem card_zmodIcc_eq {M : ℕ} (hM : 0 < M) (u₀ : ZMod M) (L R : ℝ) :
    #(zmodIcc M u₀ L R) =
      #(Finset.Icc ⌈(L - (u₀.val : ℝ)) / (M : ℝ)⌉ ⌊(R - (u₀.val : ℝ)) / (M : ℝ)⌋) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have : NeZero M := ⟨hM.ne'⟩
  have hcast : (((u₀.val : ℤ) : ZMod M)) = u₀ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Finset.card_bij (fun u _ ↦ (u - (u₀.val : ℤ)) / (M : ℤ)) ?_ ?_ ?_
  · intro u hu
    simp only [zmodIcc, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    have hdvd : (M : ℤ) ∣ (u - (u₀.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hu.2, hcast, sub_self]
    have heqR : (M : ℝ) * (((u - (u₀.val : ℤ)) / (M : ℤ) : ℤ) : ℝ) =
        (u : ℝ) - (u₀.val : ℝ) := by exact_mod_cast Int.mul_ediv_cancel' hdvd
    have hreal : ((((u - (u₀.val : ℤ)) / (M : ℤ) : ℤ) : ℝ)) =
        ((u : ℝ) - (u₀.val : ℝ)) / (M : ℝ) := by
      field_simp [hMpos.ne']; linarith
    exact ⟨Int.ceil_le.mpr (hreal ▸ div_le_div_of_nonneg_right
        (sub_le_sub_right (Int.ceil_le.mp hu.1.1) _) hMpos.le),
      Int.le_floor.mpr (hreal ▸ div_le_div_of_nonneg_right
        (sub_le_sub_right (Int.le_floor.mp hu.1.2) _) hMpos.le)⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [zmodIcc, Finset.mem_filter] at hu₁ hu₂
    have h1 := Int.mul_ediv_cancel' (show (M : ℤ) ∣ (u₁ - (u₀.val : ℤ)) by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hu₁.2, hcast, sub_self])
    have h2 := Int.mul_ediv_cancel' (show (M : ℤ) ∣ (u₂ - (u₀.val : ℤ)) by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hu₂.2, hcast, sub_self])
    rw [hEq] at h1; linarith
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(u₀.val : ℤ) + (M : ℤ) * k, ?_, ?_⟩
    · simp only [zmodIcc, Finset.mem_filter, Finset.mem_Icc]
      have hLk : L ≤ (u₀.val : ℝ) + (M : ℝ) * (k : ℝ) := by
        linarith [(div_le_iff₀ hMpos).mp (Int.ceil_le.mp hk.1)]
      have hkR : (u₀.val : ℝ) + (M : ℝ) * (k : ℝ) ≤ R := by
        linarith [(le_div_iff₀ hMpos).mp (Int.le_floor.mp hk.2)]
      exact ⟨⟨Int.ceil_le.mpr (by exact_mod_cast hLk),
        Int.le_floor.mpr (by exact_mod_cast hkR)⟩, by simp⟩
    · have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
      simp [Int.mul_ediv_cancel_left _ hMne]

/-- 1D congruence-interval estimate: `#(zmodIcc M u₀ L R)` differs from `(R - L) / M` by at most
`1`. -/
private theorem abs_card_zmodIcc_sub_le_one
    {M : ℕ} (hM : 0 < M) (u₀ : ZMod M) {L R : ℝ} (hLR : L ≤ R) :
    |(#(zmodIcc M u₀ L R) : ℝ) - (R - L) / (M : ℝ)| ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [card_zmodIcc_eq hM u₀ L R,
    show (R - L) / (M : ℝ) = (R - (u₀.val : ℝ)) / (M : ℝ) - (L - (u₀.val : ℝ)) / (M : ℝ) by ring]
  exact abs_card_Icc_ceil_floor_sub_le_one
    (div_le_div_of_nonneg_right (sub_le_sub_right hLR _) hMpos.le)

/-- Antitone Riemann-sum bound on `[c, d]` with arithmetic progression `r + M * k`. -/
private theorem abs_riemann_sum_antitone_le
    {h : ℝ → ℝ} {c d r M G : ℝ} (hcd : c ≤ d) (hM : 0 < M) (hG : 0 ≤ G)
    (hcont : ContinuousOn h (Set.Icc c d)) (hanti : AntitoneOn h (Set.Icc c d))
    (hnonneg : ∀ t ∈ Set.Icc c d, 0 ≤ h t) (hle : ∀ t ∈ Set.Icc c d, h t ≤ G) :
    |M * ∑ k ∈ Finset.Icc ⌈(c - r) / M⌉ ⌊(d - r) / M⌋, h (r + M * (k : ℝ)) -
        ∫ t in c..d, h t| ≤ 2 * M * G := by
  set k₀ : ℤ := ⌈(c - r) / M⌉
  set k₁ : ℤ := ⌊(d - r) / M⌋
  set S : Finset ℤ := Finset.Icc k₀ k₁
  have hint_sub : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
      IntervalIntegrable h MeasureTheory.volume u v := fun u v hcu huv hvd ↦
    (hcont.mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hcu hvd)).intervalIntegrable
  have hint_nonneg : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d → 0 ≤ ∫ t in u..v, h t :=
    fun u v hcu huv hvd ↦ intervalIntegral.integral_nonneg huv fun t ht ↦
      hnonneg t ⟨hcu.trans ht.1, ht.2.trans hvd⟩
  have hint_upper : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
      ∫ t in u..v, h t ≤ G * (v - u) := fun u v hcu huv hvd ↦ by
    calc ∫ t in u..v, h t
        ≤ ∫ _t in u..v, G := intervalIntegral.integral_mono_on huv
          (hint_sub u v hcu huv hvd) intervalIntegrable_const
          (fun t ht ↦ hle t ⟨hcu.trans ht.1, ht.2.trans hvd⟩)
      _ = G * (v - u) := by simp [mul_comm]
  by_cases hne : k₀ ≤ k₁
  · set n : ℕ := (k₁ - k₀).toNat
    have hn : (k₀ : ℤ) + (n : ℤ) = k₁ := by
      have : (n : ℤ) = k₁ - k₀ := Int.toNat_of_nonneg (by omega)
      omega
    let t : ℕ → ℝ := fun j ↦ r + M * ((k₀ + (j : ℤ) : ℤ) : ℝ)
    have ht_step : ∀ j : ℕ, t (j + 1) - t j = M := fun j ↦ by
      simp only [t, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; ring
    have ht_mono : ∀ j : ℕ, t j ≤ t (j + 1) := fun j ↦ by linarith [ht_step j]
    have hc_le_t0 : c ≤ t 0 := by
      have := (div_le_iff₀ hM).mp (Int.ceil_le.mp (le_refl k₀))
      simp only [t, Nat.cast_zero, add_zero]; linarith
    have ht0_sub_c : t 0 - c ≤ M := by
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((c - r) / M)) hM
      rw [mul_add, mul_div_cancel₀ _ hM.ne', mul_one] at h2
      simp only [t, Nat.cast_zero, add_zero]; linarith
    have htn_le_d : t n ≤ d := by
      have := (le_div_iff₀ hM).mp (Int.le_floor.mp (le_refl k₁))
      have htn : t n = r + M * (k₁ : ℝ) := by simp only [t, hn]
      linarith
    have hd_sub_tn : d - t n ≤ M := by
      have h2 := mul_lt_mul_of_pos_left (Int.sub_one_lt_floor ((d - r) / M)) hM
      rw [mul_sub, mul_div_cancel₀ _ hM.ne', mul_one] at h2
      have htn : t n = r + M * (k₁ : ℝ) := by simp only [t, hn]
      linarith
    have ht_mem : ∀ j ≤ n, t j ∈ Set.Icc c d := fun j hj ↦ by
      have hjR : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
      have h1 : t 0 ≤ t j := by
        simp only [t, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : t j ≤ t n := by
        simp only [t, Int.cast_add, Int.cast_natCast]; nlinarith
      exact ⟨hc_le_t0.trans h1, h2.trans htn_le_d⟩
    have hsum_eq : ∑ k ∈ S, h (r + M * (k : ℝ)) = ∑ j ∈ Finset.range (n + 1), h (t j) := by
      refine Finset.sum_bij (fun k _ ↦ (k - k₀).toNat)
        (fun k hk ↦ by simp only [S, Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun a ha b hb hab ↦ by simp only [S, Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ ⟨k₀ + (j : ℤ),
          by simp only [S, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩)
        (fun k hk ↦ by
          simp only [S, Finset.mem_Icc] at hk
          have hkeq : k₀ + (((k - k₀).toNat : ℕ) : ℤ) = k := by omega
          simp only [t, hkeq])
    have hmid_split :
        ∫ x in t 0..t n, h x = ∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1), h x :=
      (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
        hint_sub (t j) (t (j + 1)) (ht_mem j (by omega)).1 (ht_mono j)
          (ht_mem (j + 1) (by omega)).2).symm
    have htotal_split :
        ∫ x in c..d, h x =
          (∫ x in c..t 0, h x) + (∫ x in t 0..t n, h x) + (∫ x in t n..d, h x) := by
      have h0n : t 0 ≤ t n := by
        simp only [t, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub c (t 0) le_rfl hc_le_t0 (ht_mem 0 (Nat.zero_le _)).2)
        (hint_sub (t 0) (t n) hc_le_t0 h0n htn_le_d)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub c (t n) le_rfl (hc_le_t0.trans h0n) htn_le_d)
        (hint_sub (t n) d (hc_le_t0.trans h0n) htn_le_d le_rfl)
      linarith
    have hmid_lower :
        M * ∑ j ∈ Finset.range n, h (t (j + 1)) ≤ ∫ x in t 0..t n, h x := by
      rw [hmid_split, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      calc M * h (t (j + 1))
          = ∫ _x in t j..t (j + 1), h (t (j + 1)) := by simp [ht_step j]
        _ ≤ ∫ x in t j..t (j + 1), h x := intervalIntegral.integral_mono_on (ht_mono j)
            intervalIntegrable_const
            (hint_sub _ _ (ht_mem j (by omega)).1 (ht_mono j) (ht_mem (j + 1) (by omega)).2)
            fun x hx ↦ hanti ⟨(ht_mem j (by omega)).1.trans hx.1,
              hx.2.trans (ht_mem (j + 1) (by omega)).2⟩ (ht_mem (j + 1) (by omega)) hx.2
    have hmid_upper :
        ∫ x in t 0..t n, h x ≤ M * ∑ j ∈ Finset.range n, h (t j) := by
      rw [hmid_split, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j < n := Finset.mem_range.mp hj
      calc ∫ x in t j..t (j + 1), h x
          ≤ ∫ _x in t j..t (j + 1), h (t j) := intervalIntegral.integral_mono_on (ht_mono j)
            (hint_sub _ _ (ht_mem j (by omega)).1 (ht_mono j) (ht_mem (j + 1) (by omega)).2)
            intervalIntegrable_const
            fun x hx ↦ hanti (ht_mem j (by omega))
              ⟨(ht_mem j (by omega)).1.trans hx.1, hx.2.trans (ht_mem (j + 1) (by omega)).2⟩ hx.1
        _ = M * h (t j) := by simp [ht_step j]
    have hsum_succ := Finset.sum_range_succ' (fun j ↦ h (t j)) n
    have hsum_last := Finset.sum_range_succ (fun j ↦ h (t j)) n
    have hleft_nn := hint_nonneg c (t 0) le_rfl hc_le_t0 (ht_mem 0 (Nat.zero_le _)).2
    have hright_nn := hint_nonneg (t n) d (ht_mem n le_rfl).1 htn_le_d le_rfl
    have hleft_ub : ∫ x in c..t 0, h x ≤ M * G := by
      have := hint_upper c (t 0) le_rfl hc_le_t0 (ht_mem 0 (Nat.zero_le _)).2
      nlinarith
    have hright_ub : ∫ x in t n..d, h x ≤ M * G := by
      have := hint_upper (t n) d (ht_mem n le_rfl).1 htn_le_d le_rfl
      nlinarith
    have ht0_le : h (t 0) ≤ G := hle (t 0) (ht_mem 0 (Nat.zero_le _))
    have htn_nn : 0 ≤ h (t n) := hnonneg (t n) (ht_mem n le_rfl)
    rw [hsum_eq, htotal_split, abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hne
    have hempty : S = ∅ := Finset.Icc_eq_empty (not_le.mpr hne)
    rw [hempty, Finset.sum_empty, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (hint_nonneg c d le_rfl hcd le_rfl)]
    have h3 : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hne
    have h4 : (d - r) / M < (c - r) / M + 1 := by
      linarith [Int.lt_floor_add_one ((d - r) / M), Int.ceil_lt_add_one ((c - r) / M)]
    have h5 := mul_lt_mul_of_pos_left h4 hM
    rw [mul_div_cancel₀ _ hM.ne', mul_add, mul_div_cancel₀ _ hM.ne', mul_one] at h5
    nlinarith [hint_upper c d le_rfl hcd le_rfl]

/-- Monotone Riemann-sum bound on `[c, d]`, deduced by reflection from the antitone case. -/
private theorem abs_riemann_sum_monotone_le
    {h : ℝ → ℝ} {c d r M G : ℝ} (hcd : c ≤ d) (hM : 0 < M) (hG : 0 ≤ G)
    (hcont : ContinuousOn h (Set.Icc c d)) (hmono : MonotoneOn h (Set.Icc c d))
    (hnonneg : ∀ t ∈ Set.Icc c d, 0 ≤ h t) (hle : ∀ t ∈ Set.Icc c d, h t ≤ G) :
    |M * ∑ k ∈ Finset.Icc ⌈(c - r) / M⌉ ⌊(d - r) / M⌋, h (r + M * (k : ℝ)) -
        ∫ t in c..d, h t| ≤ 2 * M * G := by
  have hmain := abs_riemann_sum_antitone_le (h := fun t ↦ h (-t)) (r := -r) (neg_le_neg hcd) hM hG
    (hcont.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun x hx y hy hxy ↦ hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy))
    (fun t ht ↦ hnonneg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ hle (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hint : ∫ t in (-d)..(-c), h (-t) = ∫ t in c..d, h t := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have hsum :
      ∑ k ∈ Finset.Icc ⌈(-d - -r) / M⌉ ⌊(-c - -r) / M⌋, h (-(-r + M * (k : ℝ))) =
        ∑ k ∈ Finset.Icc ⌈(c - r) / M⌉ ⌊(d - r) / M⌋, h (r + M * (k : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢
        have h1 := Int.ceil_le.mp hk.1; have h2 := Int.le_floor.mp hk.2
        have eq1 : (c - r) / M = -((-c - -r) / M) := by ring
        have eq2 : (d - r) / M = -((-d - -r) / M) := by ring
        exact ⟨Int.ceil_le.mpr (by rw [Int.cast_neg]; linarith),
          Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)⟩)
      (fun _ _ _ _ hab ↦ by omega)
      (fun k hk ↦ ⟨-k, by
        simp only [Finset.mem_Icc] at hk ⊢
        have h1 := Int.ceil_le.mp hk.1; have h2 := Int.le_floor.mp hk.2
        have eq1 : (-d - -r) / M = -((d - r) / M) := by ring
        have eq2 : (-c - -r) / M = -((c - r) / M) := by ring
        exact ⟨Int.ceil_le.mpr (by rw [Int.cast_neg]; linarith),
          Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)⟩, neg_neg k⟩)
      (fun k _ ↦ by congr 1; simp only [Int.cast_neg]; ring)
  rwa [hsum, hint] at hmain

/-- Unimodal Riemann-sum bound on `[-V, V]` for a function monotone on `[-V, 0]` and antitone on
`[0, V]`. -/
private theorem abs_riemann_sum_unimodal_le
    {g : ℝ → ℝ} {V r M G : ℝ} (hV : 0 ≤ V) (hM : 0 < M) (hG : 0 ≤ G)
    (hcont : ContinuousOn g (Set.Icc (-V) V))
    (hmono : MonotoneOn g (Set.Icc (-V) 0)) (hanti : AntitoneOn g (Set.Icc 0 V))
    (hnonneg : ∀ t ∈ Set.Icc (-V) V, 0 ≤ g t) (hle : ∀ t ∈ Set.Icc (-V) V, g t ≤ G) :
    |M * ∑ k ∈ Finset.Icc ⌈(-V - r) / M⌉ ⌊(V - r) / M⌋, g (r + M * (k : ℝ)) -
        ∫ t in (-V)..V, g t| ≤ 5 * M * G := by
  set S : Finset ℤ := Finset.Icc ⌈(-V - r) / M⌉ ⌊(V - r) / M⌋
  set S₁ : Finset ℤ := Finset.Icc ⌈(-V - r) / M⌉ ⌊(0 - r) / M⌋
  set S₂ : Finset ℤ := Finset.Icc ⌈(0 - r) / M⌉ ⌊(V - r) / M⌋
  have h1 := abs_riemann_sum_monotone_le (r := r) (neg_nonpos.mpr hV) hM hG
    (hcont.mono (Set.Icc_subset_Icc_right hV)) hmono
    (fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans hV⟩) (fun t ht ↦ hle t ⟨ht.1, ht.2.trans hV⟩)
  have h2 := abs_riemann_sum_antitone_le (r := r) hV hM hG
    (hcont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hV))) hanti
    (fun t ht ↦ hnonneg t ⟨(neg_nonpos.mpr hV).trans ht.1, ht.2⟩)
    (fun t ht ↦ hle t ⟨(neg_nonpos.mpr hV).trans ht.1, ht.2⟩)
  have hint : ∫ t in (-V)..V, g t = (∫ t in (-V)..0, g t) + ∫ t in 0..V, g t := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact (hcont.mono (by
        rw [Set.uIcc_of_le (neg_nonpos.mpr hV)]
        exact Set.Icc_subset_Icc_right hV)).intervalIntegrable
    · exact (hcont.mono (by
        rw [Set.uIcc_of_le hV]
        exact Set.Icc_subset_Icc_left (neg_nonpos.mpr hV))).intervalIntegrable
  have hunion : S₁ ∪ S₂ = S := by
    ext k; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hL, hR⟩ ↦ ?_⟩
    · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
      · exact ⟨hL, hR.trans (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hM.le))⟩
      · exact ⟨(Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) hM.le)).trans hL, hR⟩
    · by_cases hk : (k : ℝ) ≤ (0 - r) / M
      · exact Or.inl ⟨hL, Int.le_floor.mpr hk⟩
      · exact Or.inr ⟨Int.ceil_le.mpr (le_of_not_ge hk), hR⟩
  have hinter_card : #(S₁ ∩ S₂) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_Icc] at ha hb
    have ha1 := Int.le_floor.mp ha.1.2; have ha2 := Int.ceil_le.mp ha.2.1
    have hb1 := Int.le_floor.mp hb.1.2; have hb2 := Int.ceil_le.mp hb.2.1
    exact_mod_cast (show (a : ℝ) = (b : ℝ) by linarith)
  have hsum_rel :
      ∑ k ∈ S, g (r + M * (k : ℝ)) + ∑ k ∈ S₁ ∩ S₂, g (r + M * (k : ℝ)) =
        ∑ k ∈ S₁, g (r + M * (k : ℝ)) + ∑ k ∈ S₂, g (r + M * (k : ℝ)) := by
    rw [← hunion, Finset.sum_union_inter]
  have hinter_bound : |∑ k ∈ S₁ ∩ S₂, g (r + M * (k : ℝ))| ≤ G := by
    have hmem : ∀ k ∈ S₁ ∩ S₂, r + M * (k : ℝ) ∈ Set.Icc (-V) V := fun k hk ↦ by
      have hkS : k ∈ S := hunion ▸ Finset.mem_union_left S₂ (Finset.mem_inter.mp hk).1
      simp only [S, Finset.mem_Icc] at hkS
      exact ⟨by linarith [(div_le_iff₀ hM).mp (Int.ceil_le.mp hkS.1)],
        by linarith [(le_div_iff₀ hM).mp (Int.le_floor.mp hkS.2)]⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun k hk ↦ hnonneg _ (hmem k hk))]
    calc ∑ k ∈ S₁ ∩ S₂, g (r + M * (k : ℝ))
        ≤ ∑ _k ∈ S₁ ∩ S₂, G := Finset.sum_le_sum fun k hk ↦ hle _ (hmem k hk)
      _ = (#(S₁ ∩ S₂) : ℝ) * G := by simp
      _ ≤ 1 * G := mul_le_mul_of_nonneg_right (by exact_mod_cast hinter_card) hG
      _ = G := one_mul G
  have hdiff :
      M * ∑ k ∈ S, g (r + M * (k : ℝ)) - ∫ t in (-V)..V, g t =
        (M * ∑ k ∈ S₁, g (r + M * (k : ℝ)) - ∫ t in (-V)..0, g t) +
        (M * ∑ k ∈ S₂, g (r + M * (k : ℝ)) - ∫ t in 0..V, g t) -
        M * ∑ k ∈ S₁ ∩ S₂, g (r + M * (k : ℝ)) := by
    rw [hint]; linarith [congrArg (M * ·) hsum_rel]
  rw [hdiff]
  have habs := abs_sub
    ((M * ∑ k ∈ S₁, g (r + M * (k : ℝ)) - ∫ t in (-V)..0, g t) +
      (M * ∑ k ∈ S₂, g (r + M * (k : ℝ)) - ∫ t in 0..V, g t))
    (M * ∑ k ∈ S₁ ∩ S₂, g (r + M * (k : ℝ)))
  have habs2 := abs_add_le
    (M * ∑ k ∈ S₁, g (r + M * (k : ℝ)) - ∫ t in (-V)..0, g t)
    (M * ∑ k ∈ S₂, g (r + M * (k : ℝ)) - ∫ t in 0..V, g t)
  rw [abs_mul, abs_of_pos hM] at habs
  nlinarith

/-- Exact evaluation of the semi-ellipse area integral. -/
private theorem integral_sqrt_sub_mul_sq {A q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    ∫ t in (-Real.sqrt (A / q))..Real.sqrt (A / q), Real.sqrt (A - q * t ^ 2) =
      (Real.pi / 2) * A / Real.sqrt q := by
  set V : ℝ := Real.sqrt (A / q)
  have hVpos : 0 < V := Real.sqrt_pos.mpr (div_pos hA hq)
  have hVsq : q * V ^ 2 = A := by
    rw [Real.sq_sqrt (div_pos hA hq).le]; exact mul_div_cancel₀ A hq.ne'
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t ↦ Real.sqrt (A - q * t ^ 2)) (a := -1) (b := 1) hVpos.ne'
  rw [show V * (-1 : ℝ) = -V by ring, mul_one, smul_eq_mul] at hcomp
  have hscale :
      ∫ s in (-1 : ℝ)..1, Real.sqrt (A - q * (V * s) ^ 2) = Real.sqrt A * (Real.pi / 2) := by
    have hfun : ∀ s : ℝ, Real.sqrt (A - q * (V * s) ^ 2) =
        Real.sqrt A * Real.sqrt (1 - s ^ 2) := fun s ↦ by
      rw [show A - q * (V * s) ^ 2 = A * (1 - s ^ 2) by
        calc A - q * (V * s) ^ 2 = A - (q * V ^ 2) * s ^ 2 := by ring
          _ = A - A * s ^ 2 := by rw [hVsq]
          _ = A * (1 - s ^ 2) := by ring, Real.sqrt_mul hA.le]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  have hmul : ∫ t in (-V)..V, Real.sqrt (A - q * t ^ 2) = V * (Real.sqrt A * (Real.pi / 2)) := by
    have h1 : V⁻¹ * ∫ t in (-V)..V, Real.sqrt (A - q * t ^ 2) = Real.sqrt A * (Real.pi / 2) := by
      rw [← hcomp, hscale]
    have h2 := congrArg (V * ·) h1
    rwa [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul] at h2
  rw [hmul, show V = Real.sqrt A / Real.sqrt q from Real.sqrt_div hA.le q]
  have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
  field_simp [Real.sqrt_ne_zero'.mpr hq]
  nlinarith [hsq]

/-! ### Relating `ellipseLatticeCountMod` to slice sums -/

/-- Completing the square for a binary quadratic form over `ℝ`. -/
private theorem four_mul_a_mul_eval_real (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    4 * (f.a : ℝ) * (f.eval u v : ℝ) =
      (2 * (f.a : ℝ) * (u : ℝ) + (f.b : ℝ) * (v : ℝ)) ^ 2 +
        ((-f.discrim : ℤ) : ℝ) * (v : ℝ) ^ 2 := by
  rw [eval_def, discrim_def, discrim]; push_cast; ring

/-- Nonnegativity of `f.eval u v` for positive-definite `f`. -/
private theorem eval_nonneg_of_posDef
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0) (u v : ℤ) :
    0 ≤ f.eval u v := by
  have hq : (0 : ℝ) < ((-f.discrim : ℤ) : ℝ) := Int.cast_pos.mpr (Int.neg_pos.mpr hD)
  have ha' : (0 : ℝ) < (f.a : ℝ) := Int.cast_pos.mpr ha
  have haR : (0 : ℝ) < 4 * (f.a : ℝ) := by linarith
  have h1 : 0 ≤ 4 * (f.a : ℝ) * (f.eval u v : ℝ) := by
    rw [four_mul_a_mul_eval_real]; positivity
  exact_mod_cast nonneg_of_mul_nonneg_right h1 haR

/-- The slice count of lattice points `(u, v)` with `f(u, v) ≤ x` and `(u, v) ≡ (u₀, v₀) (mod M)`
differs from `ellipseLatticeCountMod f M u₀ v₀ x` by at most `1` (the origin `(0, 0)`). -/
private theorem abs_ellipseLatticeCountMod_sub_sliceSum_le_one
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {M : ℕ} (hM : 0 < M) (u₀ v₀ : ZMod M) {x : ℝ} (hx : 1 ≤ x) :
    let a : ℝ := (f.a : ℝ)
    let b : ℝ := (f.b : ℝ)
    let q : ℝ := ((-f.discrim : ℤ) : ℝ)
    let V : ℝ := Real.sqrt (4 * a * x / q)
    let L : ℝ → ℝ := fun t ↦ (-b * t - Real.sqrt (4 * a * x - q * t ^ 2)) / (2 * a)
    let R : ℝ → ℝ := fun t ↦ (-b * t + Real.sqrt (4 * a * x - q * t ^ 2)) / (2 * a)
    |(f.ellipseLatticeCountMod M u₀ v₀ x : ℝ) -
      ∑ k ∈ Finset.Icc ⌈(-V - (v₀.val : ℝ)) / (M : ℝ)⌉ ⌊(V - (v₀.val : ℝ)) / (M : ℝ)⌋,
        (#(zmodIcc M u₀ (L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))
          (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))) : ℝ)| ≤ 1 := by
  intro a b q V L R
  have haR : 0 < a := Int.cast_pos.mpr ha
  have hqR : 0 < q := Int.cast_pos.mpr (Int.neg_pos.mpr hD)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have : NeZero M := ⟨hM.ne'⟩
  have hv₀_cast : (((v₀.val : ℤ) : ZMod M)) = v₀ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hVnn : 0 ≤ V := Real.sqrt_nonneg _
  have hVsq : q * V ^ 2 = 4 * a * x := by
    rw [Real.sq_sqrt (by positivity)]; exact mul_div_cancel₀ _ hqR.ne'
  set Iv : Finset ℤ := Finset.Icc ⌈(-V - (v₀.val : ℝ)) / (M : ℝ)⌉ ⌊(V - (v₀.val : ℝ)) / (M : ℝ)⌋
  let vOf : ℤ → ℤ := fun k ↦ (v₀.val : ℤ) + (M : ℤ) * k
  let innerSet : ℤ → Finset ℤ := fun k ↦ zmodIcc M u₀ (L ((vOf k : ℤ) : ℝ)) (R ((vOf k : ℤ) : ℝ))
  set E₀ : Finset (ℤ × ℤ) := Iv.biUnion fun k ↦ (innerSet k).image fun u ↦ (u, vOf k)
  set E₁ : Finset (ℤ × ℤ) :=
    (Finset.Icc 1 ⌊x⌋₊).biUnion fun n ↦
      {p ∈ f.reprShell n | (p.1 : ZMod M) = u₀ ∧ (p.2 : ZMod M) = v₀}
  have hE₁_card : f.ellipseLatticeCountMod M u₀ v₀ x = #E₁ := by
    rw [ellipseLatticeCountMod_def, Finset.card_biUnion]
    intro n₁ _ n₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter] at hp₁ hp₂
      have h1 := (mem_reprShell_iff_of_posDef ha hD).mp hp₁.1
      have h2 := (mem_reprShell_iff_of_posDef ha hD).mp hp₂.1
      exact hne (by exact_mod_cast h1.symm.trans h2)
  have hE₀_card : (#E₀ : ℝ) = ∑ k ∈ Iv,
      (#(zmodIcc M u₀ (L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))
        (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))) : ℝ) := by
    have hnat : #E₀ = ∑ k ∈ Iv, #(innerSet k) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun k _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
          simp only [Finset.mem_image] at hp₁ hp₂
          obtain ⟨u₁, _, rfl⟩ := hp₁; obtain ⟨u₂, _, heq⟩ := hp₂
          have hv : vOf k₁ = vOf k₂ := (Prod.mk.inj heq).2.symm
          have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
          exact hne (mul_left_cancel₀ hMne (by simp only [vOf] at hv; linarith))
    rw [hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hvcast : ((vOf k : ℤ) : ℝ) = (v₀.val : ℝ) + (M : ℝ) * (k : ℝ) := by simp [vOf]
      simp only [innerSet, hvcast]
  have hmem_E₀ : ∀ p : ℤ × ℤ, p ∈ E₀ ↔
      (f.eval p.1 p.2 : ℝ) ≤ x ∧ (p.1 : ZMod M) = u₀ ∧ (p.2 : ZMod M) = v₀ := by
    intro p; constructor
    · intro hp
      simp only [E₀, Finset.mem_biUnion, Finset.mem_image] at hp
      obtain ⟨k, hkIv, u, hu, rfl⟩ := hp
      simp only [innerSet, zmodIcc, Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [Iv, Finset.mem_Icc] at hkIv
      have hvR : ((vOf k : ℤ) : ℝ) = (v₀.val : ℝ) + (M : ℝ) * (k : ℝ) := by simp [vOf]
      have hqv_le : q * ((vOf k : ℤ) : ℝ) ^ 2 ≤ 4 * a * x := by
        have habs : |((vOf k : ℤ) : ℝ)| ≤ V := abs_le.mpr
          ⟨by rw [hvR]; linarith [(div_le_iff₀ hMpos).mp (Int.ceil_le.mp hkIv.1)],
           by rw [hvR]; linarith [(le_div_iff₀ hMpos).mp (Int.le_floor.mp hkIv.2)]⟩
        have hsq : ((vOf k : ℤ) : ℝ) ^ 2 ≤ V ^ 2 := by
          rw [← sq_abs ((vOf k : ℤ) : ℝ)]
          nlinarith [abs_nonneg ((vOf k : ℤ) : ℝ)]
        calc q * ((vOf k : ℤ) : ℝ) ^ 2 ≤ q * V ^ 2 := mul_le_mul_of_nonneg_left hsq hqR.le
          _ = 4 * a * x := hVsq
      have h2a : 0 < 2 * a := by linarith
      have habs_lin : |2 * a * (u : ℝ) + b * ((vOf k : ℤ) : ℝ)| ≤
          Real.sqrt (4 * a * x - q * ((vOf k : ℤ) : ℝ) ^ 2) := abs_le.mpr
        ⟨by linarith [(div_le_iff₀ h2a).mp (Int.ceil_le.mp hu.1.1)],
         by linarith [(le_div_iff₀ h2a).mp (Int.le_floor.mp hu.1.2)]⟩
      have hsq_lin : (2 * a * (u : ℝ) + b * ((vOf k : ℤ) : ℝ)) ^ 2 ≤
          4 * a * x - q * ((vOf k : ℤ) : ℝ) ^ 2 := by
        have h1 : (2 * a * (u : ℝ) + b * ((vOf k : ℤ) : ℝ)) ^ 2 ≤
            (Real.sqrt (4 * a * x - q * ((vOf k : ℤ) : ℝ) ^ 2)) ^ 2 := by
          rw [← sq_abs (2 * a * (u : ℝ) + b * ((vOf k : ℤ) : ℝ))]
          nlinarith [abs_nonneg (2 * a * (u : ℝ) + b * ((vOf k : ℤ) : ℝ)),
            Real.sqrt_nonneg (4 * a * x - q * ((vOf k : ℤ) : ℝ) ^ 2)]
        rwa [Real.sq_sqrt (by linarith)] at h1
      have h4 := four_mul_a_mul_eval_real f u (vOf k)
      have heval_le : (f.eval u (vOf k) : ℝ) ≤ x := by
        have : 4 * a * (f.eval u (vOf k) : ℝ) ≤ 4 * a * x := by
          change 4 * (f.a : ℝ) * (f.eval u (vOf k) : ℝ) ≤ 4 * a * x; rw [h4]; linarith
        nlinarith
      exact ⟨heval_le, hu.2, by simp [vOf]⟩
    · rintro ⟨heval_le, hu_mod, hv_mod⟩
      obtain ⟨k, hk⟩ : (M : ℤ) ∣ (p.2 - (v₀.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hv_mod, hv₀_cast, sub_self]
      have hp2 : vOf k = p.2 := by simp only [vOf]; linarith
      have h4 := four_mul_a_mul_eval_real f p.1 p.2
      have h4le : (2 * a * (p.1 : ℝ) + b * (p.2 : ℝ)) ^ 2 + q * (p.2 : ℝ) ^ 2 ≤ 4 * a * x := by
        have : 4 * a * (f.eval p.1 p.2 : ℝ) ≤ 4 * a * x := by nlinarith
        linarith [h4]
      have hqv_le : q * (p.2 : ℝ) ^ 2 ≤ 4 * a * x := by
        nlinarith [sq_nonneg (2 * a * (p.1 : ℝ) + b * (p.2 : ℝ))]
      have hp2_abs : |(p.2 : ℝ)| ≤ V := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hVnn]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hvR : (p.2 : ℝ) = (v₀.val : ℝ) + (M : ℝ) * (k : ℝ) := by rw [← hp2]; simp [vOf]
      have hkIv : k ∈ Iv := by
        simp only [Iv, Finset.mem_Icc]
        have ⟨hlo, hhi⟩ := abs_le.mp hp2_abs; rw [hvR] at hlo hhi
        exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hMpos).mpr (by linarith)),
          Int.le_floor.mpr ((le_div_iff₀ hMpos).mpr (by linarith))⟩
      have ⟨hlin_lo, hlin_hi⟩ := abs_le.mp (show |2 * a * (p.1 : ℝ) + b * (p.2 : ℝ)| ≤
          Real.sqrt (4 * a * x - q * (p.2 : ℝ) ^ 2) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
      have h2a : 0 < 2 * a := by linarith
      have hu_mem : p.1 ∈ innerSet k := by
        simp only [innerSet, zmodIcc, hp2, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Int.ceil_le.mpr ((div_le_iff₀ h2a).mpr (by linarith)),
          Int.le_floor.mpr ((le_div_iff₀ h2a).mpr (by linarith))⟩, hu_mod⟩
      simp only [E₀, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨k, hkIv, p.1, hu_mem, by ext <;> simp [hp2]⟩
  have hE₁_eq : E₁ = E₀.erase (0, 0) := by
    ext p; rw [Finset.mem_erase, hmem_E₀]
    simp only [E₁, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨hn1, hnx⟩, hshell, hu_mod, hv_mod⟩
      have heval : f.eval p.1 p.2 = (n : ℤ) := (mem_reprShell_iff_of_posDef ha hD).mp hshell
      have hpne : p ≠ (0, 0) := fun h0 ↦ by
        have he0 : f.eval p.1 p.2 = 0 := by rw [h0]; simp [eval_def]
        omega
      exact ⟨hpne, by rw [heval]; exact_mod_cast (Nat.le_floor_iff (by linarith)).mp hnx,
        hu_mod, hv_mod⟩
    · rintro ⟨hpne, hle, hu_mod, hv_mod⟩
      have hnn := eval_nonneg_of_posDef ha hD p.1 p.2
      have hne0 : f.eval p.1 p.2 ≠ 0 := fun h0 ↦
        hpne (Prod.ext ((eval_eq_zero_iff_of_posDef ha hD).mp h0).1
          ((eval_eq_zero_iff_of_posDef ha hD).mp h0).2)
      set n : ℕ := (f.eval p.1 p.2).toNat
      have hn_cast : (n : ℤ) = f.eval p.1 p.2 := Int.toNat_of_nonneg hnn
      have hle_n : (n : ℝ) ≤ x := by exact_mod_cast hn_cast.symm ▸ hle
      exact ⟨n, ⟨by omega, (Nat.le_floor_iff (by linarith)).mpr hle_n⟩,
        (mem_reprShell_iff_of_posDef ha hD).mpr hn_cast.symm, hu_mod, hv_mod⟩
  rw [hE₁_card, ← hE₀_card, hE₁_eq]
  by_cases h0 : (0, 0) ∈ E₀
  · rw [Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.one_le_card.mpr ⟨(0, 0), h0⟩),
      Nat.cast_one]; simp
  · rw [Finset.erase_eq_of_notMem h0]; simp

/-! ### Main `O(√x)` ellipse lattice counting asymptotics -/

/-- Elementary `O(√x)` ellipse lattice point count with congruence conditions
`(u, v) ≡ (u₀, v₀) (mod M)` for a positive-definite integral binary quadratic form. -/
theorem isBigO_ellipseLatticeCountMod_sub
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {M : ℕ} (hM : 0 < M) (u₀ v₀ : ZMod M) :
    (fun x : ℝ ↦ (f.ellipseLatticeCountMod M u₀ v₀ x : ℝ) -
        (2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt ((-f.discrim : ℤ) : ℝ))) * x)
      =O[Filter.atTop] Real.sqrt := by
  set a : ℝ := (f.a : ℝ)
  set b : ℝ := (f.b : ℝ)
  set q : ℝ := ((-f.discrim : ℤ) : ℝ)
  have haR : 0 < a := Int.cast_pos.mpr ha
  have hqR : 0 < q := Int.cast_pos.mpr (Int.neg_pos.mpr hD)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set C : ℝ := 2 + 2 * Real.sqrt (4 * a / q) / (M : ℝ) +
    5 * Real.sqrt (4 * a) / ((M : ℝ) * a)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have h1_le_sqrt : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  set V : ℝ := Real.sqrt (4 * a * x / q)
  have hVnn : 0 ≤ V := Real.sqrt_nonneg _
  have hVeq : V = Real.sqrt (4 * a / q) * Real.sqrt x := by
    dsimp only [V]
    rw [show 4 * a * x / q = (4 * a / q) * x by ring, Real.sqrt_mul (by positivity)]
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (4 * a * x - q * t ^ 2)
  let L : ℝ → ℝ := fun t ↦ (-b * t - g t) / (2 * a)
  let R : ℝ → ℝ := fun t ↦ (-b * t + g t) / (2 * a)
  set Iv : Finset ℤ := Finset.Icc ⌈(-V - (v₀.val : ℝ)) / (M : ℝ)⌉ ⌊(V - (v₀.val : ℝ)) / (M : ℝ)⌋
  set S_slice : ℝ := ∑ k ∈ Iv,
    (#(zmodIcc M u₀ (L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))
      (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))) : ℝ)
  set S_riem : ℝ := (1 / ((M : ℝ) * a)) * ∑ k ∈ Iv, g ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ))
  have hstep1 : |(f.ellipseLatticeCountMod M u₀ v₀ x : ℝ) - S_slice| ≤ 1 :=
    abs_ellipseLatticeCountMod_sub_sliceSum_le_one ha hD hM u₀ v₀ hx
  have hstep2 : |S_slice - S_riem| ≤ 2 * V / (M : ℝ) + 1 := by
    have hdiff_eq : S_slice - S_riem = ∑ k ∈ Iv,
        ((#(zmodIcc M u₀ (L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))
          (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))) : ℝ) -
          (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) - L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ))) /
            (M : ℝ)) := by
      simp only [S_slice, S_riem, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hRL : (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) -
          L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ))) / (M : ℝ) =
          1 / ((M : ℝ) * a) * g ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) := by
        simp only [L, R]; field_simp [haR.ne', hMpos.ne']; ring
      rw [hRL]
    rw [hdiff_eq]
    have hcard_Iv : (#Iv : ℝ) ≤ 2 * V / (M : ℝ) + 1 := by
      rw [show 2 * V / (M : ℝ) =
        (V - (v₀.val : ℝ)) / (M : ℝ) - (-V - (v₀.val : ℝ)) / (M : ℝ) by ring]
      exact card_Icc_ceil_floor_le (div_le_div_of_nonneg_right (by linarith) hMpos.le)
    calc |∑ k ∈ Iv, _|
        ≤ ∑ k ∈ Iv, |(#(zmodIcc M u₀ (L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))
            (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)))) : ℝ) -
            (R ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) - L ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ))) /
              (M : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Iv, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
          abs_card_zmodIcc_sub_le_one hM u₀ (by
            simp only [L, R]
            exact div_le_div_of_nonneg_right
              (by linarith [Real.sqrt_nonneg
                    (4 * a * x - q * ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) ^ 2)])
              (by linarith))
      _ = (#Iv : ℝ) := by simp
      _ ≤ 2 * V / (M : ℝ) + 1 := hcard_Iv
  have hint_eval :
      (1 / ((M : ℝ) ^ 2 * a)) * ∫ t in (-V)..V, g t =
        (2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt q)) * x := by
    rw [integral_sqrt_sub_mul_sq (A := 4 * a * x) (by positivity) hqR]
    field_simp [haR.ne', hMpos.ne', (Real.sqrt_pos.mpr hqR).ne']; ring
  have hstep3 :
      |S_riem - (2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt q)) * x| ≤
        (5 * Real.sqrt (4 * a) / ((M : ℝ) * a)) * Real.sqrt x := by
    rw [← hint_eval]
    have hfac :
        S_riem - (1 / ((M : ℝ) ^ 2 * a)) * ∫ t in (-V)..V, g t =
          (1 / ((M : ℝ) ^ 2 * a)) *
            ((M : ℝ) * ∑ k ∈ Iv, g ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) - ∫ t in (-V)..V, g t) := by
      simp only [S_riem]; field_simp [haR.ne', hMpos.ne']
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have hriem := abs_riemann_sum_unimodal_le (g := g) (r := (v₀.val : ℝ)) hVnn hMpos
      (Real.sqrt_nonneg (4 * a * x))
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt.continuousOn
      (fun s hs t ht hst ↦ Real.sqrt_le_sqrt (by
        have : t ^ 2 ≤ s ^ 2 := by nlinarith [hs.2, ht.2]
        nlinarith [hqR]))
      (fun s hs t ht hst ↦ Real.sqrt_le_sqrt (by
        have : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, ht.1]
        nlinarith [hqR]))
      (fun _ _ ↦ Real.sqrt_nonneg _)
      (fun t _ ↦ Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
    calc 1 / ((M : ℝ) ^ 2 * a) * |(M : ℝ) * ∑ k ∈ Iv, g ((v₀.val : ℝ) + (M : ℝ) * (k : ℝ)) -
            ∫ t in (-V)..V, g t|
        ≤ 1 / ((M : ℝ) ^ 2 * a) * (5 * (M : ℝ) * Real.sqrt (4 * a * x)) :=
          mul_le_mul_of_nonneg_left hriem (by positivity)
      _ = (5 * Real.sqrt (4 * a) / ((M : ℝ) * a)) * Real.sqrt x := by
          rw [Real.sqrt_mul (by positivity) x]; field_simp [haR.ne', hMpos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 := abs_sub_le (f.ellipseLatticeCountMod M u₀ v₀ x : ℝ) S_slice
    ((2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt q)) * x)
  have h2 := abs_sub_le S_slice S_riem ((2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt q)) * x)
  calc |(f.ellipseLatticeCountMod M u₀ v₀ x : ℝ) -
          (2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt q)) * x|
      ≤ 1 + (2 * V / (M : ℝ) + 1) + (5 * Real.sqrt (4 * a) / ((M : ℝ) * a)) * Real.sqrt x := by
        linarith
    _ = 2 + (2 * Real.sqrt (4 * a / q) / (M : ℝ) +
          5 * Real.sqrt (4 * a) / ((M : ℝ) * a)) * Real.sqrt x := by
        rw [hVeq]; ring
    _ ≤ C * Real.sqrt x := by simp only [C]; nlinarith

/-- Unrestricted `O(√x)` ellipse lattice point count for any positive-definite integral binary
quadratic form. -/
theorem isBigO_sum_reprCount_sub
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ)) -
        (2 * Real.pi / Real.sqrt ((-f.discrim : ℤ) : ℝ)) * x)
      =O[Filter.atTop] Real.sqrt := by
  have h := isBigO_ellipseLatticeCountMod_sub ha hD (M := 1) one_pos (0 : ZMod 1) (0 : ZMod 1)
  refine h.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  simp only [ellipseLatticeCountMod_def, reprCount_def, Nat.cast_one, one_pow, one_mul,
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfilt : {p ∈ f.reprShell n | (p.1 : ZMod 1) = 0 ∧ (p.2 : ZMod 1) = 0} = f.reprShell n := by
    ext p; simp [Subsingleton.elim _ (0 : ZMod 1)]
  rw [hfilt]

/-- `O(√x)` ellipse lattice point count summed over any subset `S ⊆ (ZMod M)²` of residue
classes. -/
theorem isBigO_sum_reprCount_coprime_subset_sub
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {M : ℕ} (hM : 0 < M) (S : Finset (ZMod M × ZMod M)) :
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (#{p ∈ f.reprShell n | ((p.1 : ZMod M), (p.2 : ZMod M)) ∈ S} : ℝ)) -
        ((#S : ℝ) / (M : ℝ) ^ 2) * (2 * Real.pi / Real.sqrt ((-f.discrim : ℤ) : ℝ)) * x)
      =O[Filter.atTop] Real.sqrt := by
  have hsum :
      (fun x : ℝ ↦
          ∑ w ∈ S, ((f.ellipseLatticeCountMod M w.1 w.2 x : ℝ) -
            (2 * Real.pi / ((M : ℝ) ^ 2 * Real.sqrt ((-f.discrim : ℤ) : ℝ))) * x))
        =O[Filter.atTop] Real.sqrt := by
    induction S using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact Asymptotics.isBigO_zero _ _
    | cons w s hw ih =>
      simp_rw [Finset.sum_cons]
      exact (isBigO_ellipseLatticeCountMod_sub ha hD hM w.1 w.2).add ih
  refine hsum.congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_ellipseLatticeCountMod_eq_sum_reprShell_filter,
    Nat.cast_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Coprime-value `O(√x)` ellipse lattice point count: summing `f.reprCount n` over `1 ≤ n ≤ x`
with `Nat.Coprime n M`. -/
theorem isBigO_sum_reprCount_coprime_sub
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {M : ℕ} [NeZero M] :
    (fun x : ℝ ↦
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n.Coprime M), (f.reprCount n : ℝ)) -
        ((#{v : ZMod M × ZMod M | Nat.Coprime (f.eval v.1.val v.2.val).natAbs M} : ℝ) /
            (M : ℝ) ^ 2) *
          (2 * Real.pi / Real.sqrt ((-f.discrim : ℤ) : ℝ)) * x)
      =O[Filter.atTop] Real.sqrt := by
  set S : Finset (ZMod M × ZMod M) :=
    Finset.univ.filter fun v ↦ Nat.Coprime (f.eval v.1.val v.2.val).natAbs M
  refine (isBigO_sum_reprCount_coprime_subset_sub ha hD (NeZero.pos M) S).congr
    (fun x ↦ ?_) (fun _ ↦ rfl)
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmod_iff : ∀ p ∈ f.reprShell n,
      (((p.1 : ZMod M), (p.2 : ZMod M)) ∈ S) ↔ n.Coprime M := by
    intro p hp
    have heval : f.eval p.1 p.2 = (n : ℤ) := (mem_reprShell_iff_of_posDef ha hD).mp hp
    have hu : (((p.1 : ZMod M).val : ℤ) : ZMod M) = (p.1 : ZMod M) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hv : (((p.2 : ZMod M).val : ℤ) : ZMod M) = (p.2 : ZMod M) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hval_eq :
        ((f.eval ((p.1 : ZMod M).val : ℤ) ((p.2 : ZMod M).val : ℤ) : ℤ) : ZMod M) =
          (n : ZMod M) := by
      calc ((f.eval ((p.1 : ZMod M).val : ℤ) ((p.2 : ZMod M).val : ℤ) : ℤ) : ZMod M)
          = ((f.eval p.1 p.2 : ℤ) : ZMod M) := by
            simp only [eval_def, Int.cast_add, Int.cast_mul, Int.cast_pow, hu, hv]
        _ = (n : ZMod M) := by rw [heval, Int.cast_natCast]
    have hnn := eval_nonneg_of_posDef ha hD ((p.1 : ZMod M).val : ℤ) ((p.2 : ZMod M).val : ℤ)
    have hnat_eq :
        (((f.eval ((p.1 : ZMod M).val : ℤ) ((p.2 : ZMod M).val : ℤ)).natAbs : ℕ) : ZMod M) =
          (n : ZMod M) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]; exact hval_eq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hnat_eq]
  split_ifs with hcop
  · rw [reprCount_def]
    congr 1
    rw [Finset.filter_eq_self.mpr fun p hp ↦ (hmod_iff p hp).mpr hcop]
  · have hempty : {p ∈ f.reprShell n | ((p.1 : ZMod M), (p.2 : ZMod M)) ∈ S} = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp hmem ↦ hcop ((hmod_iff p hp).mp hmem)
    simp [hempty]

end TauCeti.BinaryQuadraticForm
