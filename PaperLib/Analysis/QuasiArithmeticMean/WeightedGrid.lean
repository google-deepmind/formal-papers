module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dyadic Bisection Grid and Continuous Extension

This module constructs the dyadic bisection grid and its order-preserving continuous extension for a
continuous, strictly coordinate-monotone, idempotent, symmetric, bisymmetric binary mean `M` on a
convex set `I ⊆ ℝ`:

1. **Dyadic Bisection Grid**: `MeasureTheory.wqmDyadicGrid` iterates midpoint subdivision by `M` on
   `[a, b]`, with shift invariance (`wqmDyadicGrid_shift`), interval containment
   (`wqmDyadicGrid_mem_Icc`), strict monotonicity (`wqmDyadicGrid_lt_of_lt`,
   `wqmDyadicGrid_le_of_div_le`), and dyadic midpoint identity (`wqmDyadicGrid_mid`).
2. **Continuous Dyadic Extension**: `MeasureTheory.wqmDyadicExt` extends the dyadic grid to a
   continuous, strictly increasing midpoint-preserving bijection `[0, 1] → [a, b]`
   (`wqmDyadicExt_strictMonoOn`, `wqmDyadicExt_continuousOn`, `wqmDyadicExt_image_eq`,
   `wqmDyadicExt_mid`), alongside dyadic approximation `MeasureTheory.wqm_dyadic_approx_Icc`.

## Main declarations

* `MeasureTheory.wqmDyadicGrid`, `MeasureTheory.wqmDyadicGrid_zero`,
  `MeasureTheory.wqmDyadicGrid_zero_zero`, `MeasureTheory.wqmDyadicGrid_zero_succ`,
  `MeasureTheory.wqmDyadicGrid_even`, `MeasureTheory.wqmDyadicGrid_odd`,
  `MeasureTheory.wqmDyadicGrid_shift`, `MeasureTheory.wqmDyadicGrid_pow`,
  `MeasureTheory.wqm_mid_mem_Icc`, `MeasureTheory.wqmDyadicGrid_mem_Icc`,
  `MeasureTheory.wqmDyadicGrid_adj_lt`, `MeasureTheory.wqmDyadicGrid_lt_of_lt`,
  `MeasureTheory.wqmDyadicGrid_le_of_div_le`, `MeasureTheory.wqmDyadicGrid_mid`.
* `MeasureTheory.wqmDyadicExt`, `MeasureTheory.wqmDyadicExt_def`,
  `MeasureTheory.wqmDyadicExt_dyadic`, `MeasureTheory.wqmDyadicExt_zero`,
  `MeasureTheory.wqmDyadicExt_one`, `MeasureTheory.wqmDyadicExt_mem_Icc`,
  `MeasureTheory.wqmDyadicExt_strictMonoOn`, `MeasureTheory.wqmDyadicExt_continuousOn`,
  `MeasureTheory.wqmDyadicExt_image_eq`, `MeasureTheory.wqm_dyadic_approx_Icc`,
  `MeasureTheory.wqmDyadicExt_mid`.

## References

* Daniel Lazarev, *A Structural Characterization of Entropy Functionals*, arXiv:2608.13917
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

section DyadicGridHelpers

private lemma wqm_one_div_two_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (1 : ℝ) / (2 ^ k : ℝ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, ?_⟩
  have hpow_ge : (k : ℝ) + 1 ≤ (2 ^ k : ℝ) := by
    exact_mod_cast (by have := Nat.lt_pow_self (n := k) one_lt_two; omega : k + 1 ≤ 2 ^ k)
  have hle : (1 : ℝ) / (2 ^ k : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hpow_ge
  exact hle.trans_lt hk

/-- Dyadic midpoint subdivision grid `wqmDyadicGrid M a b n k` induced by `M` on `[a, b]`. -/
def wqmDyadicGrid (M : ℝ → ℝ → ℝ) (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then a else b
  | n + 1, k =>
    if k % 2 = 0 then wqmDyadicGrid M a b n (k / 2)
    else M (wqmDyadicGrid M a b n (k / 2)) (wqmDyadicGrid M a b n (k / 2 + 1))

/-- Base row of `wqmDyadicGrid` at level `0`. -/
theorem wqmDyadicGrid_zero (M : ℝ → ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    wqmDyadicGrid M a b 0 k = if k = 0 then a else b :=
  rfl

/-- Left endpoint of `wqmDyadicGrid` at `(0, 0)`. -/
@[simp]
theorem wqmDyadicGrid_zero_zero (M : ℝ → ℝ → ℝ) (a b : ℝ) :
    wqmDyadicGrid M a b 0 0 = a :=
  rfl

/-- Right endpoint of `wqmDyadicGrid` at `(0, k + 1)`. -/
@[simp]
theorem wqmDyadicGrid_zero_succ (M : ℝ → ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    wqmDyadicGrid M a b 0 (k + 1) = b :=
  rfl

/-- Even-index alignment of `wqmDyadicGrid` across consecutive dyadic levels. -/
lemma wqmDyadicGrid_even (M : ℝ → ℝ → ℝ) (a b : ℝ) (n j : ℕ) :
    wqmDyadicGrid M a b (n + 1) (2 * j) = wqmDyadicGrid M a b n j := by
  simp [wqmDyadicGrid, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Odd-index midpoint rule of `wqmDyadicGrid`. -/
lemma wqmDyadicGrid_odd (M : ℝ → ℝ → ℝ) (a b : ℝ) (n j : ℕ) :
    wqmDyadicGrid M a b (n + 1) (2 * j + 1) =
      M (wqmDyadicGrid M a b n j) (wqmDyadicGrid M a b n (j + 1)) := by
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [wqmDyadicGrid, hdiv]

/-- Dyadic refinement invariance of `wqmDyadicGrid` under multiplying the numerator by `2 ^ d`. -/
lemma wqmDyadicGrid_shift (M : ℝ → ℝ → ℝ) (a b : ℝ) (n d k : ℕ) :
    wqmDyadicGrid M a b (n + d) (k * 2 ^ d) = wqmDyadicGrid M a b n k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ, ← mul_assoc, mul_comm (k * 2 ^ d) 2, wqmDyadicGrid_even, ih]

/-- Right endpoint value `b` at index `2 ^ k` on level `k` of `wqmDyadicGrid`. -/
lemma wqmDyadicGrid_pow (M : ℝ → ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    wqmDyadicGrid M a b k (2 ^ k) = b := by
  have h := wqmDyadicGrid_shift M a b 0 k 1
  simpa [wqmDyadicGrid] using h

/-- Closure of compact subintervals `[a, b] ⊆ I` under a coordinate-monotone idempotent mean
`M`. -/
lemma wqm_mid_mem_Icc {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    M x y ∈ Set.Icc a b := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hxI : x ∈ I := hsub hx
  have hyI : y ∈ I := hsub hy
  refine ⟨?_, ?_⟩
  · calc a = M a a := (hM_idem a ha).symm
      _ ≤ M x a := (hM_mono a ha).1.monotoneOn ha hxI hx.1
      _ ≤ M x y := (hM_mono x hxI).2.monotoneOn ha hyI hy.1
  · calc M x y ≤ M b y := (hM_mono y hyI).1.monotoneOn hxI hb hx.2
      _ ≤ M b b := (hM_mono b hb).2.monotoneOn hyI hb hy.2
      _ = b := hM_idem b hb

/-- Every point `wqmDyadicGrid M a b n k` with `k ≤ 2 ^ n` lies in `[a, b]`. -/
lemma wqmDyadicGrid_mem_Icc {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∀ n k : ℕ, k ≤ 2 ^ n → wqmDyadicGrid M a b n k ∈ Set.Icc a b
  | 0, k, hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
  | n + 1, k, hk => by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [wqmDyadicGrid_even]
      exact wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n j (by omega)
    · rw [wqmDyadicGrid_odd]
      exact wqm_mid_mem_Icc hI hM_mono hM_idem ha hb
        (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n j (by omega))
        (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + 1) (by omega))

/-- Adjacent points at level `n` of `wqmDyadicGrid` are strictly ordered when `a < b`. -/
lemma wqmDyadicGrid_adj_lt {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∀ n k : ℕ, k < 2 ^ n → wqmDyadicGrid M a b n k < wqmDyadicGrid M a b n (k + 1)
  | 0, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact hab
  | n + 1, k, hk => by
    have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j < 2 ^ n := by omega
      have huI : wqmDyadicGrid M a b n j ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le n j hj.le)
      have hvI : wqmDyadicGrid M a b n (j + 1) ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le n (j + 1) hj)
      have huv := wqmDyadicGrid_adj_lt hI hM_mono hM_idem ha hb hab n j hj
      rw [wqmDyadicGrid_even, wqmDyadicGrid_odd]
      calc wqmDyadicGrid M a b n j
          = M (wqmDyadicGrid M a b n j) (wqmDyadicGrid M a b n j) := (hM_idem _ huI).symm
        _ < M (wqmDyadicGrid M a b n j) (wqmDyadicGrid M a b n (j + 1)) :=
          (hM_mono _ huI).2 huI hvI huv
    · have hj : j < 2 ^ n := by omega
      have huI : wqmDyadicGrid M a b n j ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le n j hj.le)
      have hvI : wqmDyadicGrid M a b n (j + 1) ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le n (j + 1) hj)
      have huv := wqmDyadicGrid_adj_lt hI hM_mono hM_idem ha hb hab n j hj
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, wqmDyadicGrid_odd, wqmDyadicGrid_even]
      calc M (wqmDyadicGrid M a b n j) (wqmDyadicGrid M a b n (j + 1))
          < M (wqmDyadicGrid M a b n (j + 1)) (wqmDyadicGrid M a b n (j + 1)) :=
            (hM_mono _ hvI).1 huI hvI huv
        _ = wqmDyadicGrid M a b n (j + 1) := hM_idem _ hvI

/-- Strict monotonicity of `wqmDyadicGrid M a b n` in the grid index `k ≤ 2 ^ n` when `a < b`. -/
lemma wqmDyadicGrid_lt_of_lt {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (n : ℕ) {k₁ k₂ : ℕ} (hk12 : k₁ < k₂) (hk2 : k₂ ≤ 2 ^ n) :
    wqmDyadicGrid M a b n k₁ < wqmDyadicGrid M a b n k₂ := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk12) with rfl | hk12'
    · exact wqmDyadicGrid_adj_lt hI hM_mono hM_idem ha hb hab n k₁ hk2
    · exact (ih hk12' (Nat.le_of_succ_le hk2)).trans
        (wqmDyadicGrid_adj_lt hI hM_mono hM_idem ha hb hab n k₂ hk2)

/-- Cross-level monotonicity of `wqmDyadicGrid` with respect to the dyadic rational value
`k / 2 ^ n`. -/
lemma wqmDyadicGrid_le_of_div_le {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {n₁ k₁ n₂ k₂ : ℕ} (hk2 : k₂ ≤ 2 ^ n₂)
    (hle : (k₁ : ℝ) / (2 ^ n₁ : ℝ) ≤ (k₂ : ℝ) / (2 ^ n₂ : ℝ)) :
    wqmDyadicGrid M a b n₁ k₁ ≤ wqmDyadicGrid M a b n₂ k₂ := by
  have hp1 : (0 : ℝ) < (2 ^ n₁ : ℝ) := by positivity
  have hp2 : (0 : ℝ) < (2 ^ n₂ : ℝ) := by positivity
  have hmul : (k₁ : ℝ) * (2 ^ n₂ : ℝ) ≤ (k₂ : ℝ) * (2 ^ n₁ : ℝ) := by
    rw [div_le_div_iff₀ hp1 hp2] at hle
    exact hle
  have hnat : k₁ * 2 ^ n₂ ≤ k₂ * 2 ^ n₁ := by exact_mod_cast hmul
  set m : ℕ := max n₁ n₂
  have hm1 : n₁ + (m - n₁) = m := Nat.add_sub_cancel' (le_max_left n₁ n₂)
  have hm2 : n₂ + (m - n₂) = m := Nat.add_sub_cancel' (le_max_right n₁ n₂)
  have hk_le : k₁ * 2 ^ (m - n₁) ≤ k₂ * 2 ^ (m - n₂) := by
    have hpow : 0 < 2 ^ n₁ * 2 ^ n₂ := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpow
    calc k₁ * 2 ^ (m - n₁) * (2 ^ n₁ * 2 ^ n₂)
        = (k₁ * 2 ^ n₂) * (2 ^ n₁ * 2 ^ (m - n₁)) := by ring
      _ ≤ (k₂ * 2 ^ n₁) * (2 ^ n₁ * 2 ^ (m - n₁)) := Nat.mul_le_mul_right _ hnat
      _ = k₂ * (2 ^ (n₁ + (m - n₁))) * 2 ^ n₁ := by rw [pow_add]; ring
      _ = k₂ * (2 ^ (n₂ + (m - n₂))) * 2 ^ n₁ := by rw [hm1, hm2]
      _ = k₂ * 2 ^ (m - n₂) * (2 ^ n₁ * 2 ^ n₂) := by rw [pow_add]; ring
  have hk2_m : k₂ * 2 ^ (m - n₂) ≤ 2 ^ m := by
    calc k₂ * 2 ^ (m - n₂) ≤ 2 ^ n₂ * 2 ^ (m - n₂) := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ (n₂ + (m - n₂)) := (pow_add 2 n₂ (m - n₂)).symm
      _ = 2 ^ m := by rw [hm2]
  rw [← wqmDyadicGrid_shift M a b n₁ (m - n₁) k₁, ← wqmDyadicGrid_shift M a b n₂ (m - n₂) k₂,
    hm1, hm2]
  rcases eq_or_lt_of_le hk_le with heq | hlt
  · rw [heq]
  · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab m hlt hk2_m).le

private lemma wqmDyadicGrid_adj_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ (n + 1) - 1 →
      wqmDyadicGrid M a b (n + 1) k =
        M (wqmDyadicGrid M a b (n + 1) (k - 1)) (wqmDyadicGrid M a b (n + 1) (k + 1))
  | 0, k, hk1, hk2 => by
    have hk : k = 1 := by omega
    subst hk
    rfl
  | n + 1, k, hk1, hk2 => by
    have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ 2 ^ (n + 1) - 1 := by omega
      have hk_sub : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
      have h_prev : j - 1 + 1 = j := by omega
      have hw0 :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab (n + 1) (j - 1) (by omega))
      have hw1 :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab (n + 1) j (by omega))
      have hw2 :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab (n + 1) (j + 1) (by omega))
      have ih :=
        wqmDyadicGrid_adj_mid hI hM_mono hM_idem hM_symm hM_bisymm ha hb hab n j hj1 hj2
      rw [hk_sub, wqmDyadicGrid_odd, wqmDyadicGrid_odd, wqmDyadicGrid_even, h_prev]
      rw [hM_symm _ hw1 _ hw2, hM_bisymm _ hw0 _ hw1 _ hw2 _ hw1, ← ih, hM_idem _ hw1,
        hM_idem _ hw1]
    · rw [show 2 * j + 1 - 1 = 2 * j by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
        wqmDyadicGrid_odd, wqmDyadicGrid_even, wqmDyadicGrid_even]

private lemma wqmDyadicGrid_even_step_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (n : ℕ) :
    ∀ m : ℕ, ∀ j : ℕ, j + 2 * m ≤ 2 ^ n →
      wqmDyadicGrid M a b n (j + m) =
        M (wqmDyadicGrid M a b n j) (wqmDyadicGrid M a b n (j + 2 * m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
    rcases m with _ | _ | m'
    · intro j _
      simp only [add_zero, mul_zero]
      exact (hM_idem _ (hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n j
        (by omega)))).symm
    · intro j hj
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn' : n = 0 := by omega
        subst hn'
        omega
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hmid := wqmDyadicGrid_adj_mid hI hM_mono hM_idem hM_symm hM_bisymm ha hb hab n' (j + 1)
        (by omega) (by omega)
      simpa only [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 * 1 by omega] using hmid
    · set k : ℕ := m' + 1
      intro j hj
      have h_step1 := ih 1 (by omega) (j + k) (by omega)
      have h_stepk1 := ih k (by omega) j (by omega)
      have h_stepk2 := ih k (by omega) (j + 2) (by omega)
      have h_stepk0 := ih (k - 1) (by omega) (j + 2) (by omega)
      rw [show j + k + 1 = j + (k + 1) by omega,
        show j + k + 2 * 1 = j + 2 + k by omega] at h_step1
      rw [show j + 2 + 2 * k = j + 2 * (k + 1) by omega] at h_stepk2
      rw [show j + 2 + (k - 1) = j + (k + 1) by omega,
        show j + 2 + 2 * (k - 1) = j + 2 * k by omega] at h_stepk0
      set u0 := wqmDyadicGrid M a b n j
      set u1 := wqmDyadicGrid M a b n (j + 2)
      set u2 := wqmDyadicGrid M a b n (j + 2 * k)
      set u3 := wqmDyadicGrid M a b n (j + 2 * (k + 1))
      set um := wqmDyadicGrid M a b n (j + (k + 1))
      have hu0 : u0 ∈ I := hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n j (by omega))
      have hu1 : u1 ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + 2) (by omega))
      have hu2 : u2 ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + 2 * k) (by omega))
      have hu3 : u3 ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + 2 * (k + 1)) (by omega))
      have hum : um ∈ I :=
        hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + (k + 1)) (by omega))
      have hu03 : M u0 u3 ∈ I :=
        hsub (wqm_mid_mem_Icc hI hM_mono hM_idem ha hb
          (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n j (by omega))
          (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n (j + 2 * (k + 1)) (by omega)))
      have h_lhs : um = M (M u0 u3) um := by
        calc um = M (wqmDyadicGrid M a b n (j + k)) (wqmDyadicGrid M a b n (j + 2 + k)) := h_step1
          _ = M (M u0 u2) (M u1 u3) := by rw [h_stepk1, h_stepk2]
          _ = M (M u0 u2) (M u3 u1) := by rw [hM_symm u1 hu1 u3 hu3]
          _ = M (M u0 u3) (M u2 u1) := hM_bisymm u0 hu0 u2 hu2 u3 hu3 u1 hu1
          _ = M (M u0 u3) (M u1 u2) := by rw [hM_symm u2 hu2 u1 hu1]
          _ = M (M u0 u3) um := by rw [← h_stepk0]
      have h_rhs : M um um = M (M u0 u3) um := (hM_idem um hum).trans h_lhs
      exact ((hM_mono um hum).1.injOn hu03 hum h_rhs.symm).symm

/-- Midpoint identity on `wqmDyadicGrid` for a symmetric, bisymmetric, idempotent mean `M`. -/
lemma wqmDyadicGrid_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    {n₁ k₁ n₂ k₂ : ℕ} (hk1 : k₁ ≤ 2 ^ n₁) (hk2 : k₂ ≤ 2 ^ n₂) :
    ∃ n mid : ℕ, mid ≤ 2 ^ n ∧
      (mid : ℝ) / (2 ^ n : ℝ) = ((k₁ : ℝ) / (2 ^ n₁ : ℝ) + (k₂ : ℝ) / (2 ^ n₂ : ℝ)) / 2 ∧
      wqmDyadicGrid M a b n mid = M (wqmDyadicGrid M a b n₁ k₁) (wqmDyadicGrid M a b n₂ k₂) := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  set n : ℕ := max n₁ n₂ + 1
  have hn1 : n₁ + (n - n₁) = n := Nat.add_sub_cancel' (by omega)
  have hn2 : n₂ + (n - n₂) = n := Nat.add_sub_cancel' (by omega)
  set i₁ : ℕ := k₁ * 2 ^ (n - n₁)
  set i₂ : ℕ := k₂ * 2 ^ (n - n₂)
  have hi1_even : 2 ∣ i₁ := by
    obtain ⟨d, hd⟩ : ∃ d, n - n₁ = d + 1 := ⟨n - n₁ - 1, by omega⟩
    refine ⟨k₁ * 2 ^ d, ?_⟩
    dsimp [i₁]
    rw [hd, pow_succ]
    ring
  have hi2_even : 2 ∣ i₂ := by
    obtain ⟨d, hd⟩ : ∃ d, n - n₂ = d + 1 := ⟨n - n₂ - 1, by omega⟩
    refine ⟨k₂ * 2 ^ d, ?_⟩
    dsimp [i₂]
    rw [hd, pow_succ]
    ring
  have hi1_le : i₁ ≤ 2 ^ n := by
    calc i₁ = k₁ * 2 ^ (n - n₁) := rfl
      _ ≤ 2 ^ n₁ * 2 ^ (n - n₁) := Nat.mul_le_mul_right _ hk1
      _ = 2 ^ n := by rw [← pow_add, hn1]
  have hi2_le : i₂ ≤ 2 ^ n := by
    calc i₂ = k₂ * 2 ^ (n - n₂) := rfl
      _ ≤ 2 ^ n₂ * 2 ^ (n - n₂) := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ n := by rw [← pow_add, hn2]
  set mid : ℕ := (i₁ + i₂) / 2
  have h_even_sum : 2 * mid = i₁ + i₂ := by omega
  have hmid_le : mid ≤ 2 ^ n := by omega
  have hmid_real :
      (mid : ℝ) / (2 ^ n : ℝ) = ((k₁ : ℝ) / (2 ^ n₁ : ℝ) + (k₂ : ℝ) / (2 ^ n₂ : ℝ)) / 2 := by
    have hp1 : (0 : ℝ) < (2 ^ n₁ : ℝ) := by positivity
    have hp2 : (0 : ℝ) < (2 ^ n₂ : ℝ) := by positivity
    have hpn : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h1 : (i₁ : ℝ) / (2 ^ n : ℝ) = (k₁ : ℝ) / (2 ^ n₁ : ℝ) := by
      rw [div_eq_div_iff hpn.ne' hp1.ne']
      have hpow : (2 ^ n : ℝ) = (2 ^ n₁ : ℝ) * (2 ^ (n - n₁) : ℝ) := by
        exact_mod_cast (show 2 ^ n = 2 ^ n₁ * 2 ^ (n - n₁) by rw [← pow_add, hn1])
      rw [hpow]
      push_cast [i₁]
      ring
    have h2 : (i₂ : ℝ) / (2 ^ n : ℝ) = (k₂ : ℝ) / (2 ^ n₂ : ℝ) := by
      rw [div_eq_div_iff hpn.ne' hp2.ne']
      have hpow : (2 ^ n : ℝ) = (2 ^ n₂ : ℝ) * (2 ^ (n - n₂) : ℝ) := by
        exact_mod_cast (show 2 ^ n = 2 ^ n₂ * 2 ^ (n - n₂) by rw [← pow_add, hn2])
      rw [hpow]
      push_cast [i₂]
      ring
    have hsum : (2 : ℝ) * (mid : ℝ) = (i₁ : ℝ) + (i₂ : ℝ) := by exact_mod_cast h_even_sum
    rw [← h1, ← h2]
    field_simp [hpn.ne']
    linarith
  have hg1 : wqmDyadicGrid M a b n₁ k₁ = wqmDyadicGrid M a b n i₁ := by
    simpa [hn1] using (wqmDyadicGrid_shift M a b n₁ (n - n₁) k₁).symm
  have hg2 : wqmDyadicGrid M a b n₂ k₂ = wqmDyadicGrid M a b n i₂ := by
    simpa [hn2] using (wqmDyadicGrid_shift M a b n₂ (n - n₂) k₂).symm
  refine ⟨n, mid, hmid_le, hmid_real, ?_⟩
  rw [hg1, hg2]
  rcases le_total i₁ i₂ with h12 | h21
  · set m : ℕ := (i₂ - i₁) / 2
    rw [show mid = i₁ + m by omega, show i₂ = i₁ + 2 * m by omega]
    exact wqmDyadicGrid_even_step_mid hI hM_mono hM_idem hM_symm hM_bisymm ha hb hab n m i₁
      (by omega)
  · set m : ℕ := (i₁ - i₂) / 2
    have hu1 : wqmDyadicGrid M a b n i₁ ∈ I :=
      hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n i₁ hi1_le)
    have hu2 : wqmDyadicGrid M a b n i₂ ∈ I :=
      hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n i₂ hi2_le)
    rw [hM_symm _ hu1 _ hu2, show mid = i₂ + m by omega, show i₁ = i₂ + 2 * m by omega]
    exact wqmDyadicGrid_even_step_mid hI hM_mono hM_idem hM_symm hM_bisymm ha hb hab n m i₂
      (by omega)

end DyadicGridHelpers

section DyadicExtension

/-- Continuous dyadic extension `wqmDyadicExt M a b t` on `[0, 1]` defined via the supremum of
dyadic grid values below `t`. -/
noncomputable def wqmDyadicExt (M : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) ≤ t ∧
    y = wqmDyadicGrid M a b n k }

/-- Definitional expansion of `MeasureTheory.wqmDyadicExt`. -/
theorem wqmDyadicExt_def (M : ℝ → ℝ → ℝ) (a b t : ℝ) :
    wqmDyadicExt M a b t =
      sSup { y : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) ≤ t ∧
        y = wqmDyadicGrid M a b n k } :=
  rfl

private lemma wqmDyadicExt_set_nonempty (M : ℝ → ℝ → ℝ) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    { y : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) ≤ t ∧
      y = wqmDyadicGrid M a b n k }.Nonempty :=
  ⟨a, 0, 0, by simp, by simpa using ht, rfl⟩

private lemma wqmDyadicExt_set_bddAbove {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (t : ℝ) :
    BddAbove { y : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) ≤ t ∧
      y = wqmDyadicGrid M a b n k } := by
  refine ⟨b, ?_⟩
  rintro y ⟨n, k, hk, _, rfl⟩
  exact (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n k hk).2

/-- Evaluation of `wqmDyadicExt M a b` at any dyadic rational `k / 2 ^ n` with `k ≤ 2 ^ n`. -/
lemma wqmDyadicExt_dyadic {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {n k : ℕ} (hk : k ≤ 2 ^ n) :
    wqmDyadicExt M a b ((k : ℝ) / (2 ^ n : ℝ)) = wqmDyadicGrid M a b n k := by
  have ht0 : 0 ≤ (k : ℝ) / (2 ^ n : ℝ) := by positivity
  refine le_antisymm ?_ ?_
  · refine csSup_le (wqmDyadicExt_set_nonempty M a b ht0) ?_
    rintro y ⟨n', k', _, hle, rfl⟩
    exact wqmDyadicGrid_le_of_div_le hI hM_mono hM_idem ha hb hab hk hle
  · exact le_csSup (wqmDyadicExt_set_bddAbove hI hM_mono hM_idem ha hb hab.le _)
      ⟨n, k, hk, le_rfl, rfl⟩

/-- Left endpoint evaluation `wqmDyadicExt M a b 0 = a`. -/
lemma wqmDyadicExt_zero {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    wqmDyadicExt M a b 0 = a := by
  have h := wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab (n := 0) (k := 0) (by simp)
  simpa only [Nat.cast_zero, zero_div, wqmDyadicGrid_zero_zero] using h

/-- Right endpoint evaluation `wqmDyadicExt M a b 1 = b`. -/
lemma wqmDyadicExt_one {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    wqmDyadicExt M a b 1 = b := by
  have h := wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab (n := 0) (k := 1) (by simp)
  simpa only [Nat.cast_one, pow_zero, div_one, wqmDyadicGrid_zero_succ] using h

/-- Range containment `wqmDyadicExt M a b t ∈ [a, b]` for all `t ∈ [0, 1]`. -/
lemma wqmDyadicExt_mem_Icc {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    wqmDyadicExt M a b t ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · exact le_csSup (wqmDyadicExt_set_bddAbove hI hM_mono hM_idem ha hb hab t)
      ⟨0, 0, by simp, by simpa using ht.1, rfl⟩
  · exact csSup_le (wqmDyadicExt_set_nonempty M a b ht.1)
      (by rintro y ⟨n, k, hk, _, rfl⟩
          exact (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab n k hk).2)

private lemma wqm_tendsto_nhdsWithin_prod {f g : ℕ → ℝ} {a b : ℝ} {I : Set ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hfI : ∀ k, f k ∈ I) (hgI : ∀ k, g k ∈ I) :
    Tendsto (fun k ↦ (f k, g k)) atTop (𝓝[I ×ˢ I] (a, b)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hf.prodMk_nhds hg)
    (Eventually.of_forall fun k ↦ ⟨hfI k, hgI k⟩)

private lemma wqmDyadicExt_floor_squeeze {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    Tendsto (fun k : ℕ ↦ wqmDyadicGrid M a b k (Nat.floor ((2 ^ k : ℝ) * t))) atTop
        (𝓝 (wqmDyadicExt M a b t)) ∧
      Tendsto (fun k : ℕ ↦ wqmDyadicGrid M a b k (Nat.floor ((2 ^ k : ℝ) * t) + 1)) atTop
        (𝓝 (wqmDyadicExt M a b t)) := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  let j : ℕ → ℕ := fun k ↦ Nat.floor ((2 ^ k : ℝ) * t)
  let useq : ℕ → ℝ := fun k ↦ wqmDyadicGrid M a b k (j k)
  let vseq : ℕ → ℝ := fun k ↦ wqmDyadicGrid M a b k (j k + 1)
  have hj_lt : ∀ k : ℕ, j k < 2 ^ k := by
    intro k
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    exact (Nat.floor_lt (mul_nonneg hpow.le ht.1)).mpr
      (by simpa [mul_one] using mul_lt_mul_of_pos_left ht.2 hpow)
  have hu_le : ∀ k : ℕ, useq k ≤ wqmDyadicExt M a b t := by
    intro k
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hdiv : (j k : ℝ) / (2 ^ k : ℝ) ≤ t := by
      rw [div_le_iff₀ hpow, mul_comm]
      exact Nat.floor_le (mul_nonneg hpow.le ht.1)
    exact le_csSup (wqmDyadicExt_set_bddAbove hI hM_mono hM_idem ha hb hab.le t)
      ⟨k, j k, (hj_lt k).le, hdiv, rfl⟩
  have hv_ge : ∀ k : ℕ, wqmDyadicExt M a b t ≤ vseq k := by
    intro k
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hlt_div : t < ((j k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
      rw [lt_div_iff₀ hpow, mul_comm]
      push_cast [j]
      exact Nat.lt_floor_add_one _
    refine csSup_le (wqmDyadicExt_set_nonempty M a b ht.1) ?_
    rintro y ⟨n, m, _, hm_le, rfl⟩
    exact wqmDyadicGrid_le_of_div_le hI hM_mono hM_idem ha hb hab (hj_lt k) (hm_le.trans hlt_div.le)
  have hj_step1 : ∀ k : ℕ, 2 * j k ≤ j (k + 1) := by
    intro k
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    refine Nat.le_floor ?_
    push_cast [j]
    rw [pow_succ']
    calc (2 : ℝ) * (Nat.floor ((2 ^ k : ℝ) * t) : ℝ)
        ≤ 2 * ((2 ^ k : ℝ) * t) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hpow.le ht.1)) zero_le_two
      _ = 2 * (2 ^ k : ℝ) * t := by ring
  have hj_step2 : ∀ k : ℕ, j (k + 1) + 1 ≤ 2 * (j k + 1) := by
    intro k
    have hpow : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    suffices h : j (k + 1) < 2 * (j k + 1) by omega
    refine (Nat.floor_lt (mul_nonneg hpow.le ht.1)).mpr ?_
    push_cast [j]
    rw [pow_succ']
    calc 2 * (2 ^ k : ℝ) * t = 2 * ((2 ^ k : ℝ) * t) := by ring
      _ < 2 * ((Nat.floor ((2 ^ k : ℝ) * t) : ℝ) + 1) :=
        mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) two_pos
  have hu_mono : Monotone useq := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    dsimp [useq]
    rw [← wqmDyadicGrid_even M a b k (j k)]
    rcases eq_or_lt_of_le (hj_step1 k) with heq | hlt
    · rw [heq]
    · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + 1) hlt
        (hj_lt (k + 1)).le).le
  have hv_anti : Antitone vseq := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp [vseq]
    rcases eq_or_lt_of_le (hj_step2 k) with heq | hlt
    · rw [heq, ← wqmDyadicGrid_even M a b k (j k + 1)]
    · rw [← wqmDyadicGrid_even M a b k (j k + 1)]
      exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + 1) hlt
        (by have := hj_lt k; omega)).le
  have hu_bdd : BddAbove (Set.range useq) :=
    ⟨wqmDyadicExt M a b t, by rintro _ ⟨k, rfl⟩; exact hu_le k⟩
  have hv_bdd : BddBelow (Set.range vseq) :=
    ⟨wqmDyadicExt M a b t, by rintro _ ⟨k, rfl⟩; exact hv_ge k⟩
  set u : ℝ := ⨆ k : ℕ, useq k
  set v : ℝ := ⨅ k : ℕ, vseq k
  have hu_lim : Tendsto useq atTop (𝓝 u) := tendsto_atTop_ciSup hu_mono hu_bdd
  have hv_lim : Tendsto vseq atTop (𝓝 v) := tendsto_atTop_ciInf hv_anti hv_bdd
  have hu_le_ext : u ≤ wqmDyadicExt M a b t := ciSup_le hu_le
  have hext_le_v : wqmDyadicExt M a b t ≤ v := le_ciInf hv_ge
  have hu_mem : u ∈ Set.Icc a b := by
    have h0 := (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le 0 (j 0) (hj_lt 0).le).1
    have h1 :=
      (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ⟨ht.1, ht.2.le⟩).2
    exact ⟨h0.trans (le_ciSup hu_bdd 0), hu_le_ext.trans h1⟩
  have hv_mem : v ∈ Set.Icc a b := by
    have h0 :=
      (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ⟨ht.1, ht.2.le⟩).1
    have h1 := (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le 0 (j 0 + 1) (hj_lt 0)).2
    exact ⟨h0.trans hext_le_v, (ciInf_le hv_bdd 0).trans h1⟩
  have hmid_lim : Tendsto (fun k : ℕ ↦ M (useq k) (vseq k)) atTop (𝓝 (M u v)) := by
    have hp_within := wqm_tendsto_nhdsWithin_prod hu_lim hv_lim
      (fun k ↦ hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k (j k) (hj_lt k).le))
      (fun k ↦ hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k (j k + 1) (hj_lt k)))
    exact (hM_cont (u, v) ⟨hsub hu_mem, hsub hv_mem⟩).tendsto.comp hp_within
  have huv_eq : u = v := by
    by_contra huv_ne
    have huv_lt : u < v := lt_of_le_of_ne (hu_le_ext.trans hext_le_v) huv_ne
    have hM_btwn1 : u < M u v := by
      calc u = M u u := (hM_idem u (hsub hu_mem)).symm
        _ < M u v := (hM_mono u (hsub hu_mem)).2 (hsub hu_mem) (hsub hv_mem) huv_lt
    have hM_btwn2 : M u v < v := by
      calc M u v < M v v := (hM_mono v (hsub hv_mem)).1 (hsub hu_mem) (hsub hv_mem) huv_lt
        _ = v := hM_idem v (hsub hv_mem)
    have h_ev : ∀ᶠ k : ℕ in atTop, u < M (useq k) (vseq k) ∧ M (useq k) (vseq k) < v :=
      (hmid_lim.eventually (Ioo_mem_nhds hM_btwn1 hM_btwn2)).mono fun _ h ↦ h
    obtain ⟨k, hk1, hk2⟩ := h_ev.exists
    have hM_grid : M (useq k) (vseq k) = wqmDyadicGrid M a b (k + 1) (2 * j k + 1) :=
      (wqmDyadicGrid_odd M a b k (j k)).symm
    rcases le_or_gt (2 * j k + 1) (j (k + 1)) with hle | hgt
    · have hle_u : M (useq k) (vseq k) ≤ u := by
        rw [hM_grid]
        have hle' : wqmDyadicGrid M a b (k + 1) (2 * j k + 1) ≤ useq (k + 1) := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · simp [useq, heq]
          · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + 1) hlt
              (hj_lt (k + 1)).le).le
        exact hle'.trans (le_ciSup hu_bdd (k + 1))
      linarith
    · have hge_v : v ≤ M (useq k) (vseq k) := by
        rw [hM_grid]
        have hge' : vseq (k + 1) ≤ wqmDyadicGrid M a b (k + 1) (2 * j k + 1) := by
          have hle' : j (k + 1) + 1 ≤ 2 * j k + 1 := by omega
          rcases eq_or_lt_of_le hle' with heq | hlt
          · simp [vseq, heq]
          · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + 1) hlt
              (by have := hj_lt k; omega)).le
        exact (ciInf_le hv_bdd (k + 1)).trans hge'
      linarith
  have hu_ext : u = wqmDyadicExt M a b t := le_antisymm hu_le_ext (hext_le_v.trans huv_eq.symm.le)
  have hv_ext : v = wqmDyadicExt M a b t := huv_eq.symm.trans hu_ext
  exact ⟨hu_ext ▸ hu_lim, hv_ext ▸ hv_lim⟩

/-- `wqmDyadicExt M a b` is strictly increasing on `[0, 1]` whenever `a < b`. -/
lemma wqmDyadicExt_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    StrictMonoOn (wqmDyadicExt M a b) (Set.Icc 0 1) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := wqm_one_div_two_pow_lt (show (0 : ℝ) < (t - s) / 2 by linarith)
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  set m : ℕ := Nat.floor ((2 ^ k : ℝ) * s)
  have hm_le : (m : ℝ) ≤ (2 ^ k : ℝ) * s := Nat.floor_le (mul_nonneg hpow.le hs.1)
  have hm_lt : (2 ^ k : ℝ) * s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_lt : s < ((m + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
    rw [lt_div_iff₀ hpow, mul_comm]
    push_cast [m]
    linarith
  have hm2_lt : ((m + 2 : ℕ) : ℝ) / (2 ^ k : ℝ) < t := by
    have h2 : (2 : ℝ) / (2 ^ k : ℝ) < t - s := by
      rw [show (2 : ℝ) / (2 ^ k : ℝ) = 2 * ((1 : ℝ) / (2 ^ k : ℝ)) by ring]
      linarith
    have hms : (m : ℝ) / (2 ^ k : ℝ) ≤ s := by
      rw [div_le_iff₀ hpow, mul_comm]
      exact hm_le
    calc ((m + 2 : ℕ) : ℝ) / (2 ^ k : ℝ)
        = (m : ℝ) / (2 ^ k : ℝ) + 2 / (2 ^ k : ℝ) := by push_cast; ring
      _ < s + (t - s) := add_lt_add_of_le_of_lt hms h2
      _ = t := by ring
  have hm2_le_pow : m + 2 ≤ 2 ^ k := by
    have hlt_one : ((m + 2 : ℕ) : ℝ) / (2 ^ k : ℝ) < 1 := hm2_lt.trans_le ht.2
    have hlt_nat : ((m + 2 : ℕ) : ℝ) < (2 ^ k : ℝ) := (div_lt_one hpow).mp hlt_one
    exact Nat.le_of_lt (by exact_mod_cast hlt_nat)
  have h1 : wqmDyadicExt M a b s ≤ wqmDyadicGrid M a b k (m + 1) := by
    refine csSup_le (wqmDyadicExt_set_nonempty M a b hs.1) ?_
    rintro y ⟨n, r, _, hr_le, rfl⟩
    exact wqmDyadicGrid_le_of_div_le hI hM_mono hM_idem ha hb hab (by omega) (hr_le.trans hs_lt.le)
  have h2 : wqmDyadicGrid M a b k (m + 1) < wqmDyadicGrid M a b k (m + 2) :=
    wqmDyadicGrid_adj_lt hI hM_mono hM_idem ha hb hab k (m + 1) (by omega)
  have h3 : wqmDyadicGrid M a b k (m + 2) ≤ wqmDyadicExt M a b t :=
    le_csSup (wqmDyadicExt_set_bddAbove hI hM_mono hM_idem ha hb hab.le t)
      ⟨k, m + 2, hm2_le_pow, hm2_lt.le, rfl⟩
  exact h1.trans_lt (h2.trans_le h3)

private lemma wqmDyadicExt_continuousWithinAt_one {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ContinuousWithinAt (wqmDyadicExt M a b) (Set.Icc 0 1) 1 := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  have h_mono : MonotoneOn (wqmDyadicExt M a b) (Set.Icc 0 1) :=
    (wqmDyadicExt_strictMonoOn hI hM_mono hM_idem ha hb hab).monotoneOn
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let wseq : ℕ → ℝ := fun k ↦ wqmDyadicGrid M a b k (2 ^ k - 1)
  have hw_mono : Monotone wseq := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    dsimp [wseq]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [← wqmDyadicGrid_even M a b k (2 ^ k - 1)]
    have hle : 2 * (2 ^ k - 1) ≤ 2 ^ (k + 1) - 1 := by
      rw [pow_succ']
      omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + 1) hlt (by omega)).le
  have hw_bdd : BddAbove (Set.range wseq) :=
    ⟨b, by rintro _ ⟨k, rfl⟩; exact (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k _
      (Nat.sub_le _ _)).2⟩
  set w : ℝ := ⨆ k : ℕ, wseq k
  have hw_lim : Tendsto wseq atTop (𝓝 w) := tendsto_atTop_ciSup hw_mono hw_bdd
  have hw_mem : w ∈ Set.Icc a b := by
    refine ⟨(wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le 0 0 (by simp)).1.trans
      (le_ciSup hw_bdd 0), ciSup_le fun k ↦
      (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k _ (Nat.sub_le _ _)).2⟩
  have hM_lim : Tendsto (fun k : ℕ ↦ M (wseq k) b) atTop (𝓝 (M w b)) := by
    have hp_within := wqm_tendsto_nhdsWithin_prod hw_lim tendsto_const_nhds
      (fun k ↦ hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k _ (Nat.sub_le _ _)))
      (fun _ ↦ hb)
    exact (hM_cont (w, b) ⟨hsub hw_mem, hb⟩).tendsto.comp hp_within
  have hM_shift : ∀ k : ℕ, M (wseq k) b = wseq (k + 1) := by
    intro k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h_eq : wqmDyadicGrid M a b k (2 ^ k) = wqmDyadicGrid M a b k ((2 ^ k - 1) + 1) := by
      congr 1
      omega
    have hb_grid : b = wqmDyadicGrid M a b k ((2 ^ k - 1) + 1) :=
      (wqmDyadicGrid_pow M a b k).symm.trans h_eq
    have hodd := wqmDyadicGrid_odd M a b k (2 ^ k - 1)
    dsimp [wseq]
    nth_rw 2 [hb_grid]
    rw [← hodd]
    congr 1
    rw [pow_succ']
    omega
  have hM_eq : M w b = w := by
    have h1 : Tendsto (fun k : ℕ ↦ M (wseq k) b) atTop (𝓝 w) := by
      simp_rw [hM_shift]
      exact (tendsto_add_atTop_iff_nat 1).mpr hw_lim
    exact tendsto_nhds_unique hM_lim h1
  have hw_eq_b : w = b :=
    (hM_mono w (hsub hw_mem)).2.injOn (hsub hw_mem) hb
      ((hM_idem w (hsub hw_mem)).trans hM_eq.symm)
  rw [hw_eq_b] at hw_lim
  obtain ⟨k, hk⟩ := (hw_lim.eventually (Ioi_mem_nhds (sub_lt_self b hε))).exists
  have h1_val : wqmDyadicExt M a b 1 = b := wqmDyadicExt_one hI hM_mono hM_idem ha hb hab
  refine ⟨(1 : ℝ) / (2 ^ k : ℝ), by positivity, fun {s} hs hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hdist
  have h_div_le : ((2 ^ k - 1 : ℕ) : ℝ) / (2 ^ k : ℝ) ≤ s := by
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [div_le_iff₀ hpow]
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 ^ k : ℝ) - 1 := by
      rw [Nat.cast_sub h2k]
      push_cast
      ring
    rw [hcast]
    have h_mul2 : (1 - s) * (2 ^ k : ℝ) < 1 := (lt_div_iff₀ hpow).mp hdist
    linarith
  have h_low : wseq k ≤ wqmDyadicExt M a b s := by
    have hdy := wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab (Nat.sub_le (2 ^ k) 1)
    change wqmDyadicGrid M a b k (2 ^ k - 1) ≤ wqmDyadicExt M a b s
    rw [← hdy]
    exact h_mono ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le (2 ^ k) 1)
      (by positivity)⟩ hs h_div_le
  have h_high : wqmDyadicExt M a b s ≤ b :=
    (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le hs).2
  rw [h1_val, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_high), neg_sub]
  linarith

private lemma wqmDyadicExt_continuousWithinAt_Ico {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ContinuousWithinAt (wqmDyadicExt M a b) (Set.Icc 0 1) t := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  have h_mono : MonotoneOn (wqmDyadicExt M a b) (Set.Icc 0 1) :=
    (wqmDyadicExt_strictMonoOn hI hM_mono hM_idem ha hb hab).monotoneOn
  obtain ⟨hu_lim, hv_lim⟩ :=
    wqmDyadicExt_floor_squeeze hI hM_cont hM_mono hM_idem ha hb hab ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · obtain ⟨k, hk⟩ := (hv_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))).exists
    have h0_val : wqmDyadicExt M a b 0 = a := wqmDyadicExt_zero hI hM_mono hM_idem ha hb hab
    refine ⟨(1 : ℝ) / (2 ^ k : ℝ), by positivity, fun {s} hs hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hdist
    have hk_floor : Nat.floor ((2 ^ k : ℝ) * (0 : ℝ)) = 0 := by simp
    rw [hk_floor, zero_add] at hk
    have h_high : wqmDyadicExt M a b s ≤ wqmDyadicGrid M a b k 1 := by
      have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [← wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab h1_le]
      exact h_mono hs ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h1_le) (by positivity)⟩
        (by simpa [one_div] using hdist.le)
    have h_low : a ≤ wqmDyadicExt M a b s :=
      (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le hs).1
    rw [h0_val]
    rw [h0_val] at hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_low)]
    linarith
  · obtain ⟨k0, hk0⟩ := wqm_one_div_two_pow_lt ht0
    let j : ℕ → ℕ := fun k ↦ Nat.floor ((2 ^ k : ℝ) * t)
    have hj_pos : ∀ k ≥ k0, 1 ≤ j k := by
      intro k hk
      have hpow0 : (0 : ℝ) < (2 ^ k0 : ℝ) := by positivity
      have hpow : (2 ^ k0 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
      refine Nat.le_floor ?_
      rw [Nat.cast_one]
      have h1 : 1 < (2 ^ k0 : ℝ) * t := by
        rw [← div_lt_iff₀' hpow0]
        exact hk0
      exact h1.le.trans (mul_le_mul_of_nonneg_right hpow ht.1)
    have hj_lt : ∀ k : ℕ, j k < 2 ^ k := by
      intro k
      have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      exact (Nat.floor_lt (mul_nonneg hpow.le ht.1)).mpr
        (by simpa [mul_one] using mul_lt_mul_of_pos_left ht.2 hpow)
    have hj_step : ∀ k : ℕ, 2 * j k ≤ j (k + 1) := by
      intro k
      have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      refine Nat.le_floor ?_
      push_cast [j]
      rw [pow_succ']
      calc (2 : ℝ) * (Nat.floor ((2 ^ k : ℝ) * t) : ℝ)
          ≤ 2 * ((2 ^ k : ℝ) * t) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hpow.le ht.1)) zero_le_two
        _ = 2 * (2 ^ k : ℝ) * t := by ring
    let wseq : ℕ → ℝ := fun k ↦ wqmDyadicGrid M a b (k + k0) (j (k + k0) - 1)
    have hw_mono : Monotone wseq := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      dsimp [wseq]
      have h1 : 1 ≤ j (k + k0) := hj_pos (k + k0) (by omega)
      have hstep := hj_step (k + k0)
      rw [show k + 1 + k0 = (k + k0) + 1 by omega,
        ← wqmDyadicGrid_even M a b (k + k0) (j (k + k0) - 1)]
      have hle : 2 * (j (k + k0) - 1) ≤ j (k + k0 + 1) - 1 := by omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + k0 + 1) hlt
          (by have := hj_lt (k + k0 + 1); omega)).le
    have hw_bdd : BddAbove (Set.range wseq) :=
      ⟨b, by rintro _ ⟨k, rfl⟩; exact (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le _ _
        (by have := hj_lt (k + k0); omega)).2⟩
    set w : ℝ := ⨆ k : ℕ, wseq k
    have hw_lim : Tendsto wseq atTop (𝓝 w) := tendsto_atTop_ciSup hw_mono hw_bdd
    have hw_le_ext : w ≤ wqmDyadicExt M a b t := by
      refine ciSup_le fun k ↦ ?_
      have hpow : (0 : ℝ) < (2 ^ (k + k0) : ℝ) := by positivity
      have hdiv : ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) ≤ t := by
        rw [div_le_iff₀ hpow, mul_comm]
        have hle : ((j (k + k0) - 1 : ℕ) : ℝ) ≤ (j (k + k0) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
        exact hle.trans (Nat.floor_le (mul_nonneg hpow.le ht.1))
      exact le_csSup (wqmDyadicExt_set_bddAbove hI hM_mono hM_idem ha hb hab.le t)
        ⟨k + k0, j (k + k0) - 1, by have := hj_lt (k + k0); omega, hdiv, rfl⟩
    have hw_mem : w ∈ Set.Icc a b := by
      refine ⟨(wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le k0 (j k0 - 1)
        (by have := hj_lt k0; omega)).1.trans (by simpa [wseq] using le_ciSup hw_bdd 0),
        hw_le_ext.trans (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ⟨ht0.le, ht.2.le⟩).2⟩
    have hu_shift : Tendsto (fun k : ℕ ↦ wqmDyadicGrid M a b (k + k0) (j (k + k0))) atTop
        (𝓝 (wqmDyadicExt M a b t)) :=
      (tendsto_add_atTop_iff_nat k0).mpr hu_lim
    have hM_lim : Tendsto
        (fun k : ℕ ↦ M (wseq k) (wqmDyadicGrid M a b (k + k0) (j (k + k0)))) atTop
        (𝓝 (M w (wqmDyadicExt M a b t))) := by
      have hext_mem := wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ⟨ht0.le, ht.2.le⟩
      have hp_within := wqm_tendsto_nhdsWithin_prod hw_lim hu_shift
        (fun k ↦ hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le (k + k0)
          (j (k + k0) - 1) (by have := hj_lt (k + k0); omega)))
        (fun k ↦ hsub (wqmDyadicGrid_mem_Icc hI hM_mono hM_idem ha hb hab.le (k + k0)
          (j (k + k0)) (hj_lt (k + k0)).le))
      exact (hM_cont (w, wqmDyadicExt M a b t) ⟨hsub hw_mem, hsub hext_mem⟩).tendsto.comp hp_within
    have hM_between : ∀ k : ℕ,
        wseq k ≤ M (wseq k) (wqmDyadicGrid M a b (k + k0) (j (k + k0))) ∧
        M (wseq k) (wqmDyadicGrid M a b (k + k0) (j (k + k0))) ≤ wseq (k + 1) := by
      intro k
      have h1 : 1 ≤ j (k + k0) := hj_pos (k + k0) (by omega)
      have hstep := hj_step (k + k0)
      have hsub_add : (j (k + k0) - 1) + 1 = j (k + k0) := by omega
      have hodd := wqmDyadicGrid_odd M a b (k + k0) (j (k + k0) - 1)
      rw [hsub_add] at hodd
      have h_mid_eq : M (wseq k) (wqmDyadicGrid M a b (k + k0) (j (k + k0))) =
          wqmDyadicGrid M a b (k + k0 + 1) (2 * (j (k + k0) - 1) + 1) := hodd.symm
      rw [h_mid_eq]
      refine ⟨?_, ?_⟩
      · dsimp [wseq]
        rw [show k + k0 + 1 = (k + k0) + 1 by omega,
          ← wqmDyadicGrid_even M a b (k + k0) (j (k + k0) - 1)]
        exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + k0 + 1)
          (by omega) (by have := hj_lt (k + k0); omega)).le
      · dsimp [wseq]
        rw [show k + 1 + k0 = (k + k0) + 1 by omega]
        have hle : 2 * (j (k + k0) - 1) + 1 ≤ j (k + k0 + 1) - 1 := by omega
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact (wqmDyadicGrid_lt_of_lt hI hM_mono hM_idem ha hb hab (k + k0 + 1) hlt
            (by have := hj_lt (k + k0 + 1); omega)).le
    have hM_eq : M w (wqmDyadicExt M a b t) = w := by
      have h_squeeze : Tendsto
          (fun k : ℕ ↦ M (wseq k) (wqmDyadicGrid M a b (k + k0) (j (k + k0)))) atTop (𝓝 w) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hw_lim
          ((tendsto_add_atTop_iff_nat 1).mpr hw_lim)
          (fun k ↦ (hM_between k).1) (fun k ↦ (hM_between k).2)
      exact tendsto_nhds_unique hM_lim h_squeeze
    have hw_eq_ext : w = wqmDyadicExt M a b t := by
      have hext_mem := wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ⟨ht0.le, ht.2.le⟩
      exact (hM_mono w (hsub hw_mem)).2.injOn (hsub hw_mem) (hsub hext_mem)
        ((hM_idem w (hsub hw_mem)).trans hM_eq.symm)
    rw [hw_eq_ext] at hw_lim
    have hv_shift : Tendsto (fun k : ℕ ↦ wqmDyadicGrid M a b (k + k0) (j (k + k0) + 1)) atTop
        (𝓝 (wqmDyadicExt M a b t)) :=
      (tendsto_add_atTop_iff_nat k0).mpr hv_lim
    obtain ⟨k, hkw, hkv⟩ := ((hw_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).and
      (hv_shift.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))).exists
    have h1N : 1 ≤ j (k + k0) := hj_pos (k + k0) (by omega)
    have hpowN : (0 : ℝ) < (2 ^ (k + k0) : ℝ) := by positivity
    have h_left_lt : ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) < t := by
      rw [div_lt_iff₀ hpowN, mul_comm]
      have hcast : ((j (k + k0) - 1 : ℕ) : ℝ) = (j (k + k0) : ℝ) - 1 := by
        rw [Nat.cast_sub h1N]
        push_cast
        ring
      rw [hcast]
      linarith [Nat.floor_le (mul_nonneg hpowN.le ht.1)]
    have h_right_lt : t < ((j (k + k0) + 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) := by
      rw [lt_div_iff₀ hpowN, mul_comm]
      push_cast [j]
      exact Nat.lt_floor_add_one _
    set δ : ℝ := min (t - ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ))
      (((j (k + k0) + 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) - t)
    have hδ : 0 < δ := lt_min (sub_pos.mpr h_left_lt) (sub_pos.mpr h_right_lt)
    refine ⟨δ, hδ, fun {s} hs hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hs_low : ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) ≤ s := by
      linarith [min_le_left (t - ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ))
        (((j (k + k0) + 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) - t)]
    have hs_high : s ≤ ((j (k + k0) + 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) := by
      linarith [min_le_right (t - ((j (k + k0) - 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ))
        (((j (k + k0) + 1 : ℕ) : ℝ) / (2 ^ (k + k0) : ℝ) - t)]
    have h_low_val : wseq k ≤ wqmDyadicExt M a b s := by
      have hle_pow : j (k + k0) - 1 ≤ 2 ^ (k + k0) := by have := hj_lt (k + k0); omega
      dsimp [wseq]
      rw [← wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab hle_pow]
      exact h_mono ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle_pow) (by positivity)⟩
        hs hs_low
    have h_high_val : wqmDyadicExt M a b s ≤ wqmDyadicGrid M a b (k + k0) (j (k + k0) + 1) := by
      have hle_pow : j (k + k0) + 1 ≤ 2 ^ (k + k0) := hj_lt (k + k0)
      rw [← wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab hle_pow]
      exact h_mono hs ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle_pow) (by positivity)⟩
        hs_high
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- `wqmDyadicExt M a b` is continuous on `[0, 1]` whenever `M` is continuous on `I ×ˢ I` and
`a < b`. -/
lemma wqmDyadicExt_continuousOn {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ContinuousOn (wqmDyadicExt M a b) (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact wqmDyadicExt_continuousWithinAt_one hI hM_cont hM_mono hM_idem ha hb hab
  · exact wqmDyadicExt_continuousWithinAt_Ico hI hM_cont hM_mono hM_idem ha hb hab ⟨ht.1, ht1⟩

/-- The image of `[0, 1]` under `wqmDyadicExt M a b` is `[a, b]` when `a < b`. -/
lemma wqmDyadicExt_image_eq {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    wqmDyadicExt M a b '' Set.Icc 0 1 = Set.Icc a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ht
  · have h0 := wqmDyadicExt_zero hI hM_mono hM_idem ha hb hab
    have h1 := wqmDyadicExt_one hI hM_mono hM_idem ha hb hab
    have hivt := intermediate_value_Icc zero_le_one
      (wqmDyadicExt_continuousOn hI hM_cont hM_mono hM_idem ha hb hab)
    rwa [h0, h1] at hivt

/-- Every point `r ∈ [0, 1]` is a limit of dyadic rationals `kseq m / 2 ^ nseq m` in `[0, 1]`. -/
lemma wqm_dyadic_approx_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ nseq kseq : ℕ → ℕ, (∀ m, kseq m ≤ 2 ^ nseq m) ∧
      Tendsto (fun m ↦ (kseq m : ℝ) / (2 ^ nseq m : ℝ)) atTop (𝓝 r) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · exact ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
  · refine ⟨fun m ↦ m, fun m ↦ Nat.floor ((2 ^ m : ℝ) * r), fun m ↦ ?_, ?_⟩
    · have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      exact (Nat.floor_lt (mul_nonneg hpow.le hr.1) |>.mpr
        (by simpa [mul_one] using mul_lt_mul_of_pos_left hr1 hpow)).le
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := wqm_one_div_two_pow_lt hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hpowN : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
      have hle1 : (Nat.floor ((2 ^ m : ℝ) * r) : ℝ) / (2 ^ m : ℝ) ≤ r := by
        rw [div_le_iff₀ hpow, mul_comm]
        exact Nat.floor_le (mul_nonneg hr.1 hpow.le)
      have hlt2 : r < ((Nat.floor ((2 ^ m : ℝ) * r) : ℝ) + 1) / (2 ^ m : ℝ) := by
        rw [lt_div_iff₀ hpow, mul_comm]
        exact Nat.lt_floor_add_one _
      have h_diff : r - (Nat.floor ((2 ^ m : ℝ) * r) : ℝ) / (2 ^ m : ℝ) < 1 / (2 ^ m : ℝ) := by
        have : ((Nat.floor ((2 ^ m : ℝ) * r) : ℝ) + 1) / (2 ^ m : ℝ) =
            (Nat.floor ((2 ^ m : ℝ) * r) : ℝ) / (2 ^ m : ℝ) + 1 / (2 ^ m : ℝ) := by ring
        linarith
      have h_pow_le : (1 : ℝ) / (2 ^ m : ℝ) ≤ 1 / (2 ^ N : ℝ) :=
        one_div_le_one_div_of_le hpowN (by exact_mod_cast Nat.pow_le_pow_right two_pos hm)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      exact h_diff.trans_le (h_pow_le.trans hN.le)

/-- `wqmDyadicExt M a b` sends arithmetic midpoints `(s + t) / 2` in `[0, 1]` to `M`-midpoints. -/
lemma wqmDyadicExt_mid {I : Set ℝ} (hI : Convex ℝ I) {M : ℝ → ℝ → ℝ}
    (hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I))
    (hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I)
    (hM_idem : ∀ x ∈ I, M x x = x)
    (hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x)
    (hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    wqmDyadicExt M a b ((s + t) / 2) = M (wqmDyadicExt M a b s) (wqmDyadicExt M a b t) := by
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  obtain ⟨ns, ks, hks_le, hks_lim⟩ := wqm_dyadic_approx_Icc hs
  obtain ⟨nt, kt, hkt_le, hkt_lim⟩ := wqm_dyadic_approx_Icc ht
  let d_s : ℕ → ℝ := fun m ↦ (ks m : ℝ) / (2 ^ ns m : ℝ)
  let d_t : ℕ → ℝ := fun m ↦ (kt m : ℝ) / (2 ^ nt m : ℝ)
  have hds_mem : ∀ m, d_s m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hks_le m) (by positivity)⟩
  have hdt_mem : ∀ m, d_t m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hkt_le m) (by positivity)⟩
  have hmid_mem : (s + t) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hdmid_mem : ∀ m, (d_s m + d_t m) / 2 ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨by linarith [(hds_mem m).1, (hdt_mem m).1], by linarith [(hds_mem m).2, (hdt_mem m).2]⟩
  have h_cont := wqmDyadicExt_continuousOn hI hM_cont hM_mono hM_idem ha hb hab
  have h_lhs_lim : Tendsto (fun m ↦ wqmDyadicExt M a b ((d_s m + d_t m) / 2)) atTop
      (𝓝 (wqmDyadicExt M a b ((s + t) / 2))) := by
    have h_within : Tendsto (fun m ↦ (d_s m + d_t m) / 2) atTop
        (𝓝[Set.Icc 0 1] ((s + t) / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hks_lim.add hkt_lim).div_const 2) (Eventually.of_forall hdmid_mem)
    exact (h_cont ((s + t) / 2) hmid_mem).tendsto.comp h_within
  have h_s_lim : Tendsto (fun m ↦ wqmDyadicExt M a b (d_s m)) atTop
      (𝓝 (wqmDyadicExt M a b s)) := by
    have h_within : Tendsto d_s atTop (𝓝[Set.Icc 0 1] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_lim
        (Eventually.of_forall hds_mem)
    exact (h_cont s hs).tendsto.comp h_within
  have h_t_lim : Tendsto (fun m ↦ wqmDyadicExt M a b (d_t m)) atTop
      (𝓝 (wqmDyadicExt M a b t)) := by
    have h_within : Tendsto d_t atTop (𝓝[Set.Icc 0 1] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hkt_lim
        (Eventually.of_forall hdt_mem)
    exact (h_cont t ht).tendsto.comp h_within
  have h_rhs_lim : Tendsto (fun m ↦ M (wqmDyadicExt M a b (d_s m)) (wqmDyadicExt M a b (d_t m)))
      atTop (𝓝 (M (wqmDyadicExt M a b s) (wqmDyadicExt M a b t))) := by
    have hp_within := wqm_tendsto_nhdsWithin_prod h_s_lim h_t_lim
      (fun m ↦ hsub (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le (hds_mem m)))
      (fun m ↦ hsub (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le (hdt_mem m)))
    exact (hM_cont (wqmDyadicExt M a b s, wqmDyadicExt M a b t)
      ⟨hsub (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le hs),
       hsub (wqmDyadicExt_mem_Icc hI hM_mono hM_idem ha hb hab.le ht)⟩).tendsto.comp hp_within
  have h_eq_seq : ∀ m, wqmDyadicExt M a b ((d_s m + d_t m) / 2) =
      M (wqmDyadicExt M a b (d_s m)) (wqmDyadicExt M a b (d_t m)) := by
    intro m
    obtain ⟨n, mid, hmid_le, hmid_real, hgrid⟩ :=
      wqmDyadicGrid_mid hI hM_mono hM_idem hM_symm hM_bisymm ha hb hab.le (hks_le m) (hkt_le m)
    rw [wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab (hks_le m),
      wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab (hkt_le m),
      ← hmid_real, wqmDyadicExt_dyadic hI hM_mono hM_idem ha hb hab hmid_le, hgrid]
  exact tendsto_nhds_unique h_lhs_lim (h_rhs_lim.congr fun m ↦ (h_eq_seq m).symm)

end DyadicExtension

end MeasureTheory
