module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max

/-!
# Dyadic Rectangles, Square-Function Quasi-Norms, and Dyadic Packing Inequalities

This module develops finite-grid dyadic geometry and packing inequalities on $\mathcal{D}^d$
(products of dyadic intervals in $[0, 1)^d$):

1. **Elementary `rpow` and dyadic geometric-series inequalities**: finite Minkowski inequality
   `lp_sum_le_of_nonneg`, finite `rpow` super- and sub-additivity, and dyadic scale-summation
   bounds.
2. **Dyadic intervals and rectangles**: `DyadicInterval`, `DyadicRect d`, grid membership
   `memGrid`, containment `contains`, $m$-step dyadic subdivision `subIntervals`, exact
   grid-refinement invariance of `dyadicGridAvg`, and the dyadic square-function quasi-norm
   `dyadicSquarePow` / `dyadicSquareNorm`.
3. **Dyadic packing and $h_p(\mathcal{D}^d) \hookrightarrow \ell_q(\mathcal{D}^d)$**: the
   $d$-dimensional dyadic packing bound
   $\sum_{R \subseteq \Omega} |R|^s \le (1 - 2^{1 - s})^{-d} |\Omega|^s$ ($s > 1$) via induction on
   $d$ and Minkowski's inequality, yielding `sum_rpow_le_mul_dyadicSquareNorm_rpow` for $0 < p < q$.

## Main declarations

- `PolydiscHardy.lp_sum_le_of_nonneg`, `PolydiscHardy.sum_rpow_le_rpow_sum_of_nonneg`,
  `PolydiscHardy.rpow_sum_le_sum_rpow_of_nonneg`, `PolydiscHardy.exists_zpow_two_lt_le`,
  `PolydiscHardy.sum_zpow_two_rpow_lt_le`, `PolydiscHardy.sum_zpow_two_neg_rpow_ge_le`
- `PolydiscHardy.DyadicInterval`, `PolydiscHardy.DyadicRect`, `PolydiscHardy.DyadicInterval.len`,
  `PolydiscHardy.DyadicInterval.contains`, `PolydiscHardy.DyadicInterval.subIntervals`,
  `PolydiscHardy.DyadicRect.vol`, `PolydiscHardy.DyadicRect.maxLevel`
- `PolydiscHardy.dyadicGridAvg`, `PolydiscHardy.dyadicSqAt`, `PolydiscHardy.dyadicSquarePow`,
  `PolydiscHardy.dyadicSquareNorm`
- `PolydiscHardy.sum_len_rpow_le_of_subset_grid`, `PolydiscHardy.sum_vol_rpow_le_of_subset_grid`,
  `PolydiscHardy.sum_rpow_le_mul_dyadicSquareNorm_rpow`
-/

public section

open Finset Function

namespace PolydiscHardy

/-! ### Section 1: Elementary finite `rpow` and geometric-series inequalities -/

section ElemRpow

/-- Finite Minkowski inequality for nonnegative real functions and `1 ≤ s`. -/
theorem lp_sum_le_of_nonneg {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {s : ℝ} (hs : 1 ≤ s) {f : ι → κ → ℝ} (hf : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ f i j) :
    (∑ j ∈ T, (∑ i ∈ S, f i j) ^ s) ^ (1 / s) ≤
      ∑ i ∈ S, (∑ j ∈ T, f i j ^ s) ^ (1 / s) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  induction S using Finset.induction with
  | empty =>
    simp [Real.zero_rpow hs0.ne', Real.zero_rpow (inv_ne_zero hs0.ne')]
  | insert a S ha ih =>
    have hf_a : ∀ j ∈ T, 0 ≤ f a j := fun j hj ↦ hf a (mem_insert_self a S) j hj
    have hf_S : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ f i j :=
      fun i hi j hj ↦ hf i (mem_insert_of_mem hi) j hj
    have hsum_nonneg : ∀ j ∈ T, 0 ≤ ∑ i ∈ S, f i j :=
      fun j hj ↦ sum_nonneg fun i hi ↦ hf_S i hi j hj
    have hstep := Real.Lp_add_le_of_nonneg T hs hf_a hsum_nonneg
    have hrew : (∑ j ∈ T, (∑ i ∈ insert a S, f i j) ^ s) ^ (1 / s) =
        (∑ j ∈ T, (f a j + ∑ i ∈ S, f i j) ^ s) ^ (1 / s) := by
      congr 1; exact sum_congr rfl fun j _ ↦ by rw [sum_insert ha]
    rw [hrew, sum_insert ha]
    exact hstep.trans (add_le_add_right (ih hf_S) _)

/-- For `1 ≤ s` and nonnegative terms, `∑ a_i^s ≤ (∑ a_i)^s`. -/
theorem sum_rpow_le_rpow_sum_of_nonneg {ι : Type*} (S : Finset ι) {s : ℝ} (hs : 1 ≤ s)
    {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ^ s ≤ (∑ i ∈ S, f i) ^ s := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  induction S using Finset.induction with
  | empty => simp [Real.zero_rpow hs0.ne']
  | insert a S ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a S)
    have hfS : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ S, f i := sum_nonneg hfS
    rw [sum_insert ha, sum_insert ha]
    exact (add_le_add_right (ih hfS) _).trans (Real.add_rpow_le_rpow_add hfa hS hs)

/-- For `0 < s ≤ 1` and nonnegative terms, `(∑ a_i)^s ≤ ∑ a_i^s`. -/
theorem rpow_sum_le_sum_rpow_of_nonneg {ι : Type*} (S : Finset ι) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i) ^ s ≤ ∑ i ∈ S, f i ^ s := by
  classical
  induction S using Finset.induction with
  | empty => simp [Real.zero_rpow hs0.ne']
  | insert a S ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a S)
    have hfS : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ S, f i := sum_nonneg hfS
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow hfa hS hs0.le hs1).trans (add_le_add_right (ih hfS) _)

/-- Finite geometric series upper bound: for `0 ≤ r < 1`, `∑ k < n, r^k ≤ (1 - r)⁻¹`. -/
theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1r]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [inv_mul_cancel₀ h1r.ne']
  linarith

/-- For any positive real `y > 0`, there exists `k : ℤ` with `2^k < y ≤ 2^(k+1)`. -/
theorem exists_zpow_two_lt_le {y : ℝ} (hy : 0 < y) :
    ∃ k : ℤ, (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1) := by
  let k : ℤ := ⌈Real.logb 2 y⌉ - 1
  refine ⟨k, ?_, ?_⟩
  · have hlt : (k : ℝ) < Real.logb 2 y := by
      dsimp [k]; push_cast
      linarith [Int.ceil_lt_add_one (Real.logb 2 y)]
    have h2 : (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ (Real.logb 2 y) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
    rwa [Real.rpow_intCast, Real.rpow_logb zero_lt_two (by norm_num) hy] at h2
  · have hle : Real.logb 2 y ≤ ((k + 1 : ℤ) : ℝ) := by
      dsimp [k]; push_cast
      linarith [Int.le_ceil (Real.logb 2 y)]
    have h2 : (2 : ℝ) ^ (Real.logb 2 y) ≤ (2 : ℝ) ^ (((k + 1 : ℤ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hle
    rwa [Real.rpow_intCast, Real.rpow_logb zero_lt_two (by norm_num) hy] at h2

/-- Dyadic lower geometric sum: for `α > 0`, `y > 0`, and any finite `K : Finset ℤ`,
`∑ k ∈ K with 2^k < y, (2^k)^α ≤ (1 - 2^(-α))⁻¹ * y^α`. -/
theorem sum_zpow_two_rpow_lt_le {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (K : Finset ℤ) :
    ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < y), ((2 : ℝ) ^ k) ^ α ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * y ^ α := by
  obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := exists_zpow_two_lt_le hy
  let M := K.sup (fun k : ℤ ↦ (k₀ - k).toNat) + 1
  have hsub : K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < y) ⊆
      ((range M).image (fun m : ℕ ↦ k₀ - (m : ℤ))) := by
    intro k hk
    rw [mem_filter] at hk
    have hk_le : k ≤ k₀ := by
      by_contra hgt
      push Not at hgt
      have h2 : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    rw [mem_image]
    refine ⟨(k₀ - k).toNat, ?_, by omega⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := fun k : ℤ ↦ (k₀ - k).toNat) hk.1
  have hle1 : ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < y), ((2 : ℝ) ^ k) ^ α ≤
      ∑ m ∈ range M, ((2 : ℝ) ^ (k₀ - (m : ℤ))) ^ α := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [sum_image]
    intro a _ b _ hab
    dsimp only at hab
    have h1 : (a : ℤ) = (b : ℤ) := by omega
    exact Int.ofNat.inj h1
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ (k₀ - (m : ℤ))) ^ α =
      ((2 : ℝ) ^ k₀) ^ α * ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
    rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  simp_rw [hterm, ← mul_sum] at hle1
  have hr1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hgeom := geom_sum_le_inv_one_sub (by positivity) hr1 M
  have h2k₀ : ((2 : ℝ) ^ k₀) ^ α ≤ y ^ α :=
    Real.rpow_le_rpow (by positivity) hk₀_lt.le hα.le
  calc ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < y), ((2 : ℝ) ^ k) ^ α
      ≤ ((2 : ℝ) ^ k₀) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        hle1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ y ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        mul_le_mul_of_nonneg_right h2k₀ (inv_nonneg.mpr (sub_pos.mpr hr1).le)
    _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * y ^ α := mul_comm _ _

/-- Dyadic upper geometric sum: for `α > 0`, `y > 0`, and any finite `K : Finset ℤ`,
`∑ k ∈ K with y ≤ 2^k, (2^k)^(-α) ≤ (1 - 2^(-α))⁻¹ * y^(-α)`. -/
theorem sum_zpow_two_neg_rpow_ge_le {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (K : Finset ℤ) :
    ∑ k ∈ K.filter (fun k : ℤ ↦ y ≤ (2 : ℝ) ^ k), ((2 : ℝ) ^ k) ^ (-α) ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * y ^ (-α) := by
  obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := exists_zpow_two_lt_le hy
  let k₁ : ℤ := k₀ + 1
  let M := K.sup (fun k : ℤ ↦ (k - k₁).toNat) + 1
  have hsub : K.filter (fun k : ℤ ↦ y ≤ (2 : ℝ) ^ k) ⊆
      ((range M).image (fun m : ℕ ↦ k₁ + (m : ℤ))) := by
    intro k hk
    rw [mem_filter] at hk
    have hk_ge : k₁ ≤ k := by
      by_contra hlt
      push Not at hlt
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ :=
        zpow_le_zpow_right₀ one_le_two (by dsimp [k₁] at hlt; omega)
      linarith
    rw [mem_image]
    refine ⟨(k - k₁).toNat, ?_, by omega⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := fun k : ℤ ↦ (k - k₁).toNat) hk.1
  have hle1 : ∑ k ∈ K.filter (fun k : ℤ ↦ y ≤ (2 : ℝ) ^ k), ((2 : ℝ) ^ k) ^ (-α) ≤
      ∑ m ∈ range M, ((2 : ℝ) ^ (k₁ + (m : ℤ))) ^ (-α) := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [sum_image]
    intro a _ b _ hab
    dsimp only at hab
    have h1 : (a : ℤ) = (b : ℤ) := by omega
    exact Int.ofNat.inj h1
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ (k₁ + (m : ℤ))) ^ (-α) =
      ((2 : ℝ) ^ k₁) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
    rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  simp_rw [hterm, ← mul_sum] at hle1
  have hr1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hgeom := geom_sum_le_inv_one_sub (by positivity) hr1 M
  have h2k₁ : ((2 : ℝ) ^ k₁) ^ (-α) ≤ y ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hy hk₀_le (neg_nonpos.mpr hα.le)
  calc ∑ k ∈ K.filter (fun k : ℤ ↦ y ≤ (2 : ℝ) ^ k), ((2 : ℝ) ^ k) ^ (-α)
      ≤ ((2 : ℝ) ^ k₁) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        hle1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ y ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
        mul_le_mul_of_nonneg_right h2k₁ (inv_nonneg.mpr (sub_pos.mpr hr1).le)
    _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * y ^ (-α) := mul_comm _ _

end ElemRpow

/-! ### Section 2: Dyadic intervals, rectangles, and grid averages -/

/-- A dyadic interval $[pos \cdot 2^{-level}, (pos + 1) \cdot 2^{-level}) \subseteq [0, 1)$. -/
@[ext]
structure DyadicInterval where
  /-- Dyadic scale `level ≥ 0` (interval length is `2 ^ (-level)`). -/
  level : ℕ
  /-- Position index in `Fin (2 ^ level)`. -/
  pos : Fin (2 ^ level)
  deriving DecidableEq

/-- A $d$-dimensional dyadic rectangle in $[0, 1)^d$. -/
abbrev DyadicRect (d : ℕ) := Fin d → DyadicInterval

namespace DyadicInterval

/-- Length $2^{-\text{level}}$ of a dyadic interval. -/
noncomputable def len (I : DyadicInterval) : ℝ := ((2 : ℝ) ^ I.level)⁻¹

@[simp]
theorem len_def (I : DyadicInterval) : I.len = ((2 : ℝ) ^ I.level)⁻¹ := by rfl

theorem len_pos (I : DyadicInterval) : 0 < I.len := by rw [len_def]; positivity

theorem len_nonneg (I : DyadicInterval) : 0 ≤ I.len := I.len_pos.le

/-- Root dyadic interval $[0, 1)$. -/
def root : DyadicInterval := ⟨0, ⟨0, by norm_num⟩⟩

@[simp]
theorem root_level : root.level = 0 := by rfl

theorem eq_root_of_level_zero {I : DyadicInterval} (h : I.level = 0) : I = root := by
  rcases I with ⟨l, ⟨p, hp⟩⟩
  dsimp only at h
  subst h
  have hp0 : p = 0 := by omega
  subst hp0
  rfl

/-- Decidable grid membership: `x ∈ Fin (2 ^ N)` lies in `I` (for `I.level ≤ N`). -/
@[expose] def memGrid (I : DyadicInterval) {N : ℕ} (x : Fin (2 ^ N)) : Prop :=
  I.level ≤ N ∧ x.val / 2 ^ (N - I.level) = I.pos.val

theorem root_memGrid {N : ℕ} (x : Fin (2 ^ N)) : root.memGrid x :=
  ⟨Nat.zero_le N, by
    change x.val / 2 ^ (N - 0) = 0
    rw [Nat.sub_zero]
    exact Nat.div_eq_of_lt x.isLt⟩

instance instDecidableMemGrid (I : DyadicInterval) {N : ℕ} (x : Fin (2 ^ N)) :
    Decidable (I.memGrid x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Dyadic containment: `I` contains `J` (i.e., $J \subseteq I$ as subintervals of $[0, 1)$). -/
@[expose] def contains (I J : DyadicInterval) : Prop :=
  I.level ≤ J.level ∧ J.pos.val / 2 ^ (J.level - I.level) = I.pos.val

instance instDecidableContains (I J : DyadicInterval) : Decidable (I.contains J) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem contains_refl (I : DyadicInterval) : I.contains I := by
  simp [contains]

theorem contains_trans {I J K : DyadicInterval} (hIJ : I.contains J) (hJK : J.contains K) :
    I.contains K := by
  refine ⟨hIJ.1.trans hJK.1, ?_⟩
  have hsub : K.level - I.level = (K.level - J.level) + (J.level - I.level) := by
    have := hIJ.1; have := hJK.1; omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, hJK.2, hIJ.2]

theorem eq_of_contains_and_level_eq {I J : DyadicInterval} (hIJ : I.contains J)
    (hl : I.level = J.level) : I = J := by
  rcases I with ⟨l₁, ⟨p₁, hp₁⟩⟩
  rcases J with ⟨l₂, ⟨p₂, hp₂⟩⟩
  dsimp only at hl
  subst hl
  have hpos := hIJ.2
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hpos
  subst hpos
  rfl

theorem contains_antisymm {I J : DyadicInterval} (hIJ : I.contains J) (hJI : J.contains I) :
    I = J :=
  eq_of_contains_and_level_eq hIJ (le_antisymm hIJ.1 hJI.1)

/-- If `I` contains `J`, then grid membership in `J` implies grid membership in `I`. -/
theorem memGrid_of_contains {I J : DyadicInterval} (hIJ : I.contains J)
    {N : ℕ} {x : Fin (2 ^ N)} (hx : J.memGrid x) : I.memGrid x := by
  refine ⟨hIJ.1.trans hx.1, ?_⟩
  have hsub : N - I.level = (N - J.level) + (J.level - I.level) := by
    have := hIJ.1; have := hx.1; omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, hx.2, hIJ.2]

/-- Dyadic nesting: if `I` and `J` share a grid point at level `N`, one contains the other. -/
theorem contains_or_contains_of_memGrid {I J : DyadicInterval} {N : ℕ} {x : Fin (2 ^ N)}
    (hI : I.memGrid x) (hJ : J.memGrid x) : I.contains J ∨ J.contains I := by
  rcases le_total I.level J.level with hle | hle
  · left
    refine ⟨hle, ?_⟩
    have hsub : N - I.level = (N - J.level) + (J.level - I.level) := by
      have := hI.1; have := hJ.1; omega
    rw [← hJ.2, Nat.div_div_eq_div_mul, ← pow_add, ← hsub, hI.2]
  · right
    refine ⟨hle, ?_⟩
    have hsub : N - J.level = (N - I.level) + (I.level - J.level) := by
      have := hI.1; have := hJ.1; omega
    rw [← hI.2, Nat.div_div_eq_div_mul, ← pow_add, ← hsub, hJ.2]

/-- Every dyadic interval of level `≤ N` contains `2 ^ (N - I.level)` grid points. -/
theorem card_filter_memGrid (I : DyadicInterval) {N : ℕ} (hN : I.level ≤ N) :
    (univ.filter fun x : Fin (2 ^ N) ↦ I.memGrid x).card = 2 ^ (N - I.level) := by
  let f : Fin (2 ^ (N - I.level)) → Fin (2 ^ N) := fun r ↦
    ⟨I.pos.val * 2 ^ (N - I.level) + r.val, by
      have h1 : I.pos.val + 1 ≤ 2 ^ I.level := I.pos.isLt
      have h2 : (I.pos.val + 1) * 2 ^ (N - I.level) ≤ 2 ^ I.level * 2 ^ (N - I.level) :=
        Nat.mul_le_mul_right _ h1
      rw [← pow_add, Nat.add_sub_of_le hN] at h2
      have := r.isLt; nlinarith⟩
  have hfinj : Function.Injective f := fun a b hab ↦ by
    apply Fin.ext
    have hval := congrArg Fin.val hab
    dsimp [f] at hval; omega
  have heq : (univ.filter fun x : Fin (2 ^ N) ↦ I.memGrid x) = univ.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, memGrid, hN, true_and]
    constructor
    · intro hdiv
      refine ⟨⟨x.val % 2 ^ (N - I.level), Nat.mod_lt _ (by positivity)⟩, ?_⟩
      apply Fin.ext
      dsimp [f]
      rw [← hdiv, mul_comm]
      exact Nat.div_add_mod x.val (2 ^ (N - I.level))
    · rintro ⟨r, rfl⟩
      dsimp [f]
      have hpos : 0 < 2 ^ (N - I.level) := by positivity
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
  rw [heq, card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]

/-- Normalized grid measure of `I` equals `I.len`. -/
theorem card_filter_memGrid_real (I : DyadicInterval) {N : ℕ} (hN : I.level ≤ N) :
    ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ I.memGrid x).card : ℝ) = I.len := by
  rw [card_filter_memGrid I hN, len_def]
  have hN' : (2 : ℝ) ^ N = (2 : ℝ) ^ I.level * (2 : ℝ) ^ (N - I.level) := by
    rw [← pow_add, Nat.add_sub_of_le hN]
  rw [Nat.cast_pow, Nat.cast_ofNat, hN']
  field_simp

/-- The $2^m$ dyadic subintervals of `I` at level `I.level + m`. -/
def subIntervals (m : ℕ) (I : DyadicInterval) : Finset DyadicInterval :=
  univ.image fun r : Fin (2 ^ m) ↦
    ⟨I.level + m, ⟨I.pos.val * 2 ^ m + r.val, by
      have h1 : I.pos.val + 1 ≤ 2 ^ I.level := I.pos.isLt
      have h2 : (I.pos.val + 1) * 2 ^ m ≤ 2 ^ I.level * 2 ^ m := Nat.mul_le_mul_right _ h1
      rw [← pow_add] at h2
      have := r.isLt; nlinarith⟩⟩

theorem card_subIntervals (m : ℕ) (I : DyadicInterval) : (I.subIntervals m).card = 2 ^ m := by
  rw [subIntervals, card_image_of_injective]
  · simp
  · intro a b hab
    apply Fin.ext
    have hval := congrArg (fun J : DyadicInterval ↦ J.pos.val) hab
    dsimp at hval; omega

theorem mem_subIntervals_iff {m : ℕ} {I J : DyadicInterval} :
    J ∈ I.subIntervals m ↔ J.level = I.level + m ∧ I.contains J := by
  rw [subIntervals, mem_image]
  constructor
  · rintro ⟨r, _, rfl⟩
    refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
    have hsub : I.level + m - I.level = m := Nat.add_sub_cancel_left _ _
    rw [hsub]
    have hpos : 0 < 2 ^ m := by positivity
    dsimp
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
  · rintro ⟨hl, _, hdiv⟩
    have hsub : J.level - I.level = m := by omega
    rw [hsub] at hdiv
    refine ⟨⟨J.pos.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, mem_univ _, ?_⟩
    rcases J with ⟨lJ, ⟨pJ, hpJ⟩⟩
    dsimp only at hl hdiv
    subst hl
    apply DyadicInterval.ext
    · rfl
    · simp only [Fin.heq_ext_iff rfl]
      rw [← hdiv, mul_comm]
      exact Nat.div_add_mod pJ (2 ^ m)

theorem eq_of_mem_subIntervals {m : ℕ} {I₁ I₂ J : DyadicInterval}
    (h1 : J ∈ I₁.subIntervals m) (h2 : J ∈ I₂.subIntervals m) : I₁ = I₂ := by
  rw [mem_subIntervals_iff] at h1 h2
  have hl : I₁.level = I₂.level := by omega
  rcases I₁ with ⟨l₁, ⟨p₁, hp₁⟩⟩
  rcases I₂ with ⟨l₂, ⟨p₂, hp₂⟩⟩
  dsimp only at hl
  subst hl
  have hp : p₁ = p₂ := h1.2.2.symm.trans h2.2.2
  subst hp
  rfl

theorem len_of_mem_subIntervals {m : ℕ} {I J : DyadicInterval} (h : J ∈ I.subIntervals m) :
    J.len = ((2 : ℝ) ^ m)⁻¹ * I.len := by
  rw [mem_subIntervals_iff] at h
  rw [len_def, len_def, h.1, pow_add, mul_inv, mul_comm]

/-- Parent of a dyadic interval of positive level. -/
def parent (I : DyadicInterval) (h : 0 < I.level) : DyadicInterval :=
  ⟨I.level - 1, ⟨I.pos.val / 2, by
    rw [Nat.div_lt_iff_lt_mul zero_lt_two]
    have h2 : 2 ^ (I.level - 1) * 2 = 2 ^ I.level := by
      rw [← pow_succ, Nat.sub_add_cancel h]
    rw [h2]; exact I.pos.isLt⟩⟩

theorem parent_contains (I : DyadicInterval) (h : 0 < I.level) : (I.parent h).contains I := by
  refine ⟨Nat.sub_le _ _, ?_⟩
  change I.pos.val / 2 ^ (I.level - (I.level - 1)) = I.pos.val / 2
  have h1 : I.level - (I.level - 1) = 1 := by omega
  rw [h1, pow_one]

@[simp]
theorem parent_level (I : DyadicInterval) (h : 0 < I.level) :
    (I.parent h).level = I.level - 1 := by rfl

theorem parent_len (I : DyadicInterval) (h : 0 < I.level) : (I.parent h).len = 2 * I.len := by
  rw [len_def, len_def]
  change ((2 : ℝ) ^ (I.level - 1))⁻¹ = 2 * ((2 : ℝ) ^ I.level)⁻¹
  have h2 : (2 : ℝ) ^ I.level = 2 * (2 : ℝ) ^ (I.level - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h]
  rw [h2]; field_simp

/-- Grid-level refinement step: lifting `y : Fin (2 ^ (N + 1))` to `y / 2 : Fin (2 ^ N)`
preserves membership in every interval of level `≤ N`. -/
theorem memGrid_succ_iff {I : DyadicInterval} {N : ℕ} (hN : I.level ≤ N)
    (y : Fin (2 ^ (N + 1))) :
    I.memGrid y ↔ I.memGrid (⟨y.val / 2, by
      rw [Nat.div_lt_iff_lt_mul zero_lt_two, ← pow_succ]; exact y.isLt⟩ : Fin (2 ^ N)) := by
  simp only [memGrid, hN, hN.trans (Nat.le_succ N), true_and]
  have hsub : 2 ^ (N + 1 - I.level) = 2 * 2 ^ (N - I.level) := by
    have : N + 1 - I.level = 1 + (N - I.level) := by omega
    rw [this, pow_add, pow_one]
  rw [hsub, ← Nat.div_div_eq_div_mul]

/-- The unique dyadic interval at level `N` containing `x : Fin (2 ^ N)`. -/
def singletonGrid {N : ℕ} (x : Fin (2 ^ N)) : DyadicInterval := ⟨N, x⟩

@[simp]
theorem singletonGrid_level {N : ℕ} (x : Fin (2 ^ N)) : (singletonGrid x).level = N := by rfl

theorem memGrid_singletonGrid {N : ℕ} (x y : Fin (2 ^ N)) :
    (singletonGrid x).memGrid y ↔ y = x := by
  simp only [singletonGrid, memGrid, le_refl, Nat.sub_self, pow_zero, Nat.div_one, true_and]
  exact Fin.ext_iff.symm

instance instCountable : Countable DyadicInterval := by
  have hinj : Function.Injective (fun I : DyadicInterval ↦ (I.level, I.pos.val)) := by
    intro ⟨l₁, ⟨p₁, hp₁⟩⟩ ⟨l₂, ⟨p₂, hp₂⟩⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  exact Function.Injective.countable hinj

instance instInfinite : Infinite DyadicInterval :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨n, ⟨0, by positivity⟩⟩) fun a b h ↦
    congrArg DyadicInterval.level h

end DyadicInterval

namespace DyadicRect

/-- Volume $\prod_i |R_i|$ of a dyadic rectangle. -/
noncomputable def vol {d : ℕ} (R : DyadicRect d) : ℝ := ∏ i : Fin d, (R i).len

@[simp]
theorem vol_def {d : ℕ} (R : DyadicRect d) : R.vol = ∏ i : Fin d, (R i).len := by rfl

theorem vol_pos {d : ℕ} (R : DyadicRect d) : 0 < R.vol :=
  Finset.prod_pos fun i _ ↦ (R i).len_pos

theorem vol_nonneg {d : ℕ} (R : DyadicRect d) : 0 ≤ R.vol := R.vol_pos.le

/-- Decidable grid membership for a $d$-dimensional dyadic rectangle. -/
@[expose] def memGrid {d : ℕ} (R : DyadicRect d) {N : ℕ} (x : Fin d → Fin (2 ^ N)) : Prop :=
  ∀ i : Fin d, (R i).memGrid (x i)

instance instDecidableMemGrid {d : ℕ} (R : DyadicRect d) {N : ℕ} (x : Fin d → Fin (2 ^ N)) :
    Decidable (R.memGrid x) :=
  inferInstanceAs (Decidable (∀ i : Fin d, (R i).memGrid (x i)))

/-- Maximum coordinate dyadic level across a finite set of rectangles. -/
def maxLevel {d : ℕ} (F : Finset (DyadicRect d)) : ℕ :=
  F.sup fun R ↦ univ.sup fun i : Fin d ↦ (R i).level

theorem level_le_maxLevel {d : ℕ} {F : Finset (DyadicRect d)} {R : DyadicRect d} (hR : R ∈ F)
    (i : Fin d) : (R i).level ≤ maxLevel F :=
  (Finset.le_sup (f := fun j : Fin d ↦ (R j).level) (mem_univ i)).trans
    (Finset.le_sup (f := fun Q : DyadicRect d ↦ univ.sup fun j : Fin d ↦ (Q j).level) hR)

theorem card_filter_memGrid {d : ℕ} (R : DyadicRect d) {N : ℕ} (hN : ∀ i, (R i).level ≤ N) :
    ((univ.filter fun x : Fin d → Fin (2 ^ N) ↦ R.memGrid x).card : ℝ) =
      (2 : ℝ) ^ (N * d) * R.vol := by
  have heq : (univ.filter fun x : Fin d → Fin (2 ^ N) ↦ R.memGrid x) =
      Fintype.piFinset fun i : Fin d ↦ univ.filter fun t : Fin (2 ^ N) ↦ (R i).memGrid t := by
    ext x; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]; rfl
  rw [heq, Fintype.card_piFinset, Nat.cast_prod, vol_def]
  have hprod : (2 : ℝ) ^ (N * d) = ∏ _ : Fin d, (2 : ℝ) ^ N := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [DyadicInterval.card_filter_memGrid (R i) (hN i), DyadicInterval.len_def]
  have hNi : (2 : ℝ) ^ N = (2 : ℝ) ^ (R i).level * (2 : ℝ) ^ (N - (R i).level) := by
    rw [← pow_add, Nat.add_sub_of_le (hN i)]
  rw [Nat.cast_pow, Nat.cast_ofNat, hNi]
  field_simp

theorem infinite_of_pos {d : ℕ} (hd : 1 ≤ d) : Infinite (DyadicRect d) := by
  let i₀ : Fin d := ⟨0, hd⟩
  exact Infinite.of_injective (fun I : DyadicInterval ↦ fun _ : Fin d ↦ I) fun a b h ↦
    congrFun h i₀

theorem nonempty_equiv_nat {d : ℕ} (hd : 1 ≤ d) : Nonempty (ℕ ≃ DyadicRect d) := by
  have hinf : Infinite (DyadicRect d) := infinite_of_pos hd
  have henc : Encodable (DyadicRect d) := Encodable.ofCountable (DyadicRect d)
  exact ⟨(@Denumerable.ofEncodableOfInfinite (DyadicRect d) henc hinf).eqv.symm⟩

end DyadicRect

/-- Normalized grid average of a function on `(Fin d → Fin (2 ^ N))`. -/
noncomputable def dyadicGridAvg {d : ℕ} (N : ℕ) (g : (Fin d → Fin (2 ^ N)) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (N * d))⁻¹ * ∑ x : Fin d → Fin (2 ^ N), g x

theorem dyadicGridAvg_def {d : ℕ} (N : ℕ) (g : (Fin d → Fin (2 ^ N)) → ℝ) :
    dyadicGridAvg N g = ((2 : ℝ) ^ (N * d))⁻¹ * ∑ x : Fin d → Fin (2 ^ N), g x := by rfl

theorem dyadicGridAvg_nonneg {d : ℕ} (N : ℕ) {g : (Fin d → Fin (2 ^ N)) → ℝ}
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ dyadicGridAvg N g :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ hg x)

theorem dyadicGridAvg_mono {d : ℕ} (N : ℕ) {f g : (Fin d → Fin (2 ^ N)) → ℝ}
    (h : ∀ x, f x ≤ g x) : dyadicGridAvg N f ≤ dyadicGridAvg N g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ h x) (by positivity)

theorem dyadicGridAvg_const {d : ℕ} (N : ℕ) (c : ℝ) :
    dyadicGridAvg (d := d) N (fun _ ↦ c) = c := by
  rw [dyadicGridAvg, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  field_simp

theorem dyadicGridAvg_add {d : ℕ} (N : ℕ) (f g : (Fin d → Fin (2 ^ N)) → ℝ) :
    dyadicGridAvg N (fun x ↦ f x + g x) = dyadicGridAvg N f + dyadicGridAvg N g := by
  rw [dyadicGridAvg, dyadicGridAvg, dyadicGridAvg, sum_add_distrib, mul_add]

theorem dyadicGridAvg_const_mul {d : ℕ} (N : ℕ) (c : ℝ) (g : (Fin d → Fin (2 ^ N)) → ℝ) :
    dyadicGridAvg N (fun x ↦ c * g x) = c * dyadicGridAvg N g := by
  rw [dyadicGridAvg, dyadicGridAvg, ← mul_sum]; ring

/-- Grid coarsening map `Fin (2 ^ (N + 1)) → Fin (2 ^ N)` dividing each coordinate by `2`. -/
def gridHalf {N : ℕ} (y : Fin (2 ^ (N + 1))) : Fin (2 ^ N) :=
  ⟨y.val / 2, by rw [Nat.div_lt_iff_lt_mul zero_lt_two, ← pow_succ]; exact y.isLt⟩

/-- Grid refinement invariance: averaging `g ∘ (gridHalf ∘ ·)` at level `N + 1` equals averaging
`g` at level `N`. -/
theorem dyadicGridAvg_succ_comp {d : ℕ} (N : ℕ) (g : (Fin d → Fin (2 ^ N)) → ℝ) :
    dyadicGridAvg (N + 1) (fun y ↦ g (fun i ↦ gridHalf (y i))) = dyadicGridAvg N g := by
  let e : ((Fin d → Fin (2 ^ N)) × (Fin d → Fin 2)) ≃ (Fin d → Fin (2 ^ (N + 1))) :=
    { toFun := fun p i ↦ ⟨2 * (p.1 i).val + (p.2 i).val, by
        have h1 := (p.1 i).isLt; have h2 := (p.2 i).isLt; rw [pow_succ]; omega⟩
      invFun := fun y ↦ (fun i ↦ gridHalf (y i),
        fun i ↦ ⟨(y i).val % 2, Nat.mod_lt _ zero_lt_two⟩)
      left_inv := fun ⟨x, b⟩ ↦ by
        ext i
        · change (2 * (x i).val + (b i).val) / 2 = (x i).val
          have := (b i).isLt; omega
        · change (2 * (x i).val + (b i).val) % 2 = (b i).val
          have := (b i).isLt; omega
      right_inv := fun y ↦ by
        ext i
        change 2 * ((y i).val / 2) + (y i).val % 2 = (y i).val
        omega }
  rw [dyadicGridAvg, dyadicGridAvg, ← e.sum_comp]
  have hcomp : ∀ p : (Fin d → Fin (2 ^ N)) × (Fin d → Fin 2),
      g (fun i ↦ gridHalf (e p i)) = g p.1 := fun ⟨x, b⟩ ↦ by
    congr 1; ext i
    change (2 * (x i).val + (b i).val) / 2 = (x i).val
    have := (b i).isLt; omega
  simp_rw [hcomp, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [add_mul, one_mul, pow_add, mul_inv]
  have h2d : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_cast
  rw [h2d]
  field_simp

/-! ### Section 3: Dyadic square-function quasi-norm -/

/-- Value of the squared dyadic square function at grid point `x` at level `N`. -/
noncomputable def dyadicSqAt {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ)
    (N : ℕ) (x : Fin d → Fin (2 ^ N)) : ℝ :=
  ∑ R ∈ F, if R.memGrid x then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0

theorem dyadicSqAt_def {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ)
    (N : ℕ) (x : Fin d → Fin (2 ^ N)) :
    dyadicSqAt p F w N x =
      ∑ R ∈ F, if R.memGrid x then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0 := by rfl

theorem dyadicSqAt_nonneg {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ)
    (N : ℕ) (x : Fin d → Fin (2 ^ N)) : 0 ≤ dyadicSqAt p F w N x :=
  sum_nonneg fun R _ ↦ by
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _)
    · exact le_rfl

theorem dyadicSqAt_succ {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ)
    {N : ℕ} (hN : DyadicRect.maxLevel F ≤ N) (y : Fin d → Fin (2 ^ (N + 1))) :
    dyadicSqAt p F w (N + 1) y = dyadicSqAt p F w N (fun i ↦ gridHalf (y i)) := by
  refine sum_congr rfl fun R hR ↦ ?_
  have hmem : R.memGrid y ↔ R.memGrid (fun i ↦ gridHalf (y i)) :=
    forall_congr' fun i ↦
      DyadicInterval.memGrid_succ_iff ((DyadicRect.level_le_maxLevel hR i).trans hN) (y i)
  simp [hmem]

/-- The $p$-th power of the dyadic square-function quasi-norm of `(F, w)`. -/
noncomputable def dyadicSquarePow {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) : ℝ :=
  dyadicGridAvg (DyadicRect.maxLevel F) fun x ↦
    (dyadicSqAt p F w (DyadicRect.maxLevel F) x) ^ (p / 2)

/-- The dyadic square-function quasi-norm `‖(w_R)_{R ∈ F}‖_{h_p(D^d)}`. -/
noncomputable def dyadicSquareNorm {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) : ℝ :=
  (dyadicSquarePow p F w) ^ (1 / p)

/-- Evaluating `dyadicSquarePow` at any grid level `N ≥ maxLevel F` gives the same value. -/
theorem dyadicSquarePow_eq_gridAvg {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) {N : ℕ} (hN : DyadicRect.maxLevel F ≤ N) :
    dyadicSquarePow p F w = dyadicGridAvg N fun x ↦ (dyadicSqAt p F w N x) ^ (p / 2) := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih, ← dyadicGridAvg_succ_comp k]
    congr 1; ext y; rw [dyadicSqAt_succ p F w hk y]

theorem dyadicSquarePow_nonneg {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) : 0 ≤ dyadicSquarePow p F w :=
  dyadicGridAvg_nonneg _ fun x ↦ Real.rpow_nonneg (dyadicSqAt_nonneg p F w _ x) _

theorem dyadicSquareNorm_nonneg {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) : 0 ≤ dyadicSquareNorm p F w :=
  Real.rpow_nonneg (dyadicSquarePow_nonneg p F w) _

theorem dyadicSquareNorm_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) : (dyadicSquareNorm p F w) ^ p = dyadicSquarePow p F w := by
  rw [dyadicSquareNorm, ← Real.rpow_mul (dyadicSquarePow_nonneg p F w),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem dyadicSquarePow_congr {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    {w₁ w₂ : DyadicRect d → ℝ} (h : ∀ R ∈ F, |w₁ R| = |w₂ R|) :
    dyadicSquarePow p F w₁ = dyadicSquarePow p F w₂ := by
  unfold dyadicSquarePow dyadicSqAt
  congr 1; ext x; congr 1
  refine sum_congr rfl fun R hR ↦ ?_
  have hsq : w₁ R ^ 2 = w₂ R ^ 2 := by rw [← sq_abs, ← sq_abs (w₂ R), h R hR]
  simp [hsq]

theorem dyadicSquarePow_mono_subset {d : ℕ} {p : ℝ} (hp : 0 < p) {F₁ F₂ : Finset (DyadicRect d)}
    (hsub : F₁ ⊆ F₂) (w : DyadicRect d → ℝ) :
    dyadicSquarePow p F₁ w ≤ dyadicSquarePow p F₂ w := by
  have hN : DyadicRect.maxLevel F₁ ≤ DyadicRect.maxLevel F₂ := Finset.sup_mono hsub
  rw [dyadicSquarePow_eq_gridAvg p F₁ w hN, dyadicSquarePow_eq_gridAvg p F₂ w le_rfl]
  refine dyadicGridAvg_mono _ fun x ↦
    Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _) ?_ (half_pos hp).le
  exact sum_le_sum_of_subset_of_nonneg hsub fun R _ _ ↦ by
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _)
    · exact le_rfl

theorem dyadicSquarePow_singleton {d : ℕ} {p : ℝ} (hp : 0 < p) (R : DyadicRect d)
    (w : DyadicRect d → ℝ) :
    dyadicSquarePow p {R} w = |w R| ^ p := by
  let N := DyadicRect.maxLevel ({R} : Finset (DyadicRect d))
  have hN : ∀ i, (R i).level ≤ N := fun i ↦ DyadicRect.level_le_maxLevel (mem_singleton_self R) i
  rw [dyadicSquarePow, dyadicGridAvg]
  have hpt : ∀ x : Fin d → Fin (2 ^ N),
      (dyadicSqAt p {R} w N x) ^ (p / 2) =
        if R.memGrid x then |w R| ^ p * R.vol⁻¹ else 0 := fun x ↦ by
    simp only [dyadicSqAt, sum_singleton]
    split_ifs
    · rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _),
        ← sq_abs (w R), ← Real.rpow_natCast |w R| 2, ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_mul R.vol_nonneg]
      have h1 : (2 : ℝ) * (p / 2) = p := by ring
      have h2 : -(2 / p) * (p / 2) = -1 := by field_simp [hp.ne']
      rw [Nat.cast_ofNat, h1, h2, Real.rpow_neg_one]
    · exact Real.zero_rpow (half_pos hp).ne'
  change ((2 : ℝ) ^ (N * d))⁻¹ *
    ∑ x : Fin d → Fin (2 ^ N), (dyadicSqAt p {R} w N x) ^ (p / 2) = |w R| ^ p
  simp_rw [hpt, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  rw [DyadicRect.card_filter_memGrid R hN]
  have hvol : R.vol ≠ 0 := R.vol_pos.ne'
  have h2N : (2 : ℝ) ^ (N * d) ≠ 0 := by positivity
  field_simp

theorem dyadicSquarePow_smul {d : ℕ} (p : ℝ) (F : Finset (DyadicRect d))
    (c : ℝ) (w : DyadicRect d → ℝ) :
    dyadicSquarePow p F (fun R ↦ c * w R) = |c| ^ p * dyadicSquarePow p F w := by
  rw [dyadicSquarePow, dyadicSquarePow, ← dyadicGridAvg_const_mul]
  congr 1; ext x
  have hsq : dyadicSqAt p F (fun R ↦ c * w R) (DyadicRect.maxLevel F) x =
      c ^ 2 * dyadicSqAt p F w (DyadicRect.maxLevel F) x := by
    simp only [dyadicSqAt, mul_sum]
    refine sum_congr rfl fun R _ ↦ ?_
    split_ifs <;> ring
  rw [hsq, Real.mul_rpow (sq_nonneg c) (dyadicSqAt_nonneg _ _ _ _ _),
    ← sq_abs c, ← Real.rpow_natCast |c| 2, ← Real.rpow_mul (abs_nonneg c)]
  have h1 : (2 : ℝ) * (p / 2) = p := by ring
  rw [Nat.cast_ofNat, h1]

theorem dyadicSquarePow_add_le {d : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (F : Finset (DyadicRect d)) {w₁ w₂ : DyadicRect d → ℝ}
    (hw₁ : ∀ R ∈ F, 0 ≤ w₁ R) (hw₂ : ∀ R ∈ F, 0 ≤ w₂ R) :
    dyadicSquarePow p F (fun R ↦ w₁ R + w₂ R) ≤
      dyadicSquarePow p F w₁ + dyadicSquarePow p F w₂ := by
  rw [dyadicSquarePow, dyadicSquarePow, dyadicSquarePow, ← dyadicGridAvg_add]
  refine dyadicGridAvg_mono _ fun x ↦ ?_
  have hmink : (dyadicSqAt p F (fun R ↦ w₁ R + w₂ R) (DyadicRect.maxLevel F) x) ^ ((1 : ℝ) / 2) ≤
      (dyadicSqAt p F w₁ (DyadicRect.maxLevel F) x) ^ ((1 : ℝ) / 2) +
      (dyadicSqAt p F w₂ (DyadicRect.maxLevel F) x) ^ ((1 : ℝ) / 2) := by
    let α : DyadicRect d → ℝ := fun R ↦ if R.memGrid x then R.vol ^ (-(1 / p)) else 0
    have hα : ∀ R, 0 ≤ α R := fun R ↦ by
      dsimp [α]; split_ifs
      · exact Real.rpow_nonneg R.vol_nonneg _
      · exact le_rfl
    have hsq_eq : ∀ w : DyadicRect d → ℝ,
        dyadicSqAt p F w (DyadicRect.maxLevel F) x = ∑ R ∈ F, (w R * α R) ^ (2 : ℝ) := fun w ↦ by
      refine sum_congr rfl fun R _ ↦ ?_
      rw [Real.rpow_two]; dsimp [α]
      split_ifs
      · rw [mul_pow, ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg]
        congr 2; push_cast; ring
      · simp
    rw [hsq_eq, hsq_eq, hsq_eq]
    have hrew : (∑ R ∈ F, ((w₁ R + w₂ R) * α R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        (∑ R ∈ F, (w₁ R * α R + w₂ R * α R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      congr 1; exact sum_congr rfl fun R _ ↦ by rw [add_mul]
    rw [hrew]
    exact Real.Lp_add_le_of_nonneg F (by norm_num : (1 : ℝ) ≤ 2)
      (fun R hR ↦ mul_nonneg (hw₁ R hR) (hα R))
      (fun R hR ↦ mul_nonneg (hw₂ R hR) (hα R))
  have hp_pow := Real.rpow_le_rpow
    (Real.rpow_nonneg (dyadicSqAt_nonneg p F (fun R ↦ w₁ R + w₂ R) (DyadicRect.maxLevel F) x) _)
    hmink hp.le
  have hsub := Real.rpow_add_le_add_rpow
    (Real.rpow_nonneg (dyadicSqAt_nonneg p F w₁ (DyadicRect.maxLevel F) x) ((1 : ℝ) / 2))
    (Real.rpow_nonneg (dyadicSqAt_nonneg p F w₂ (DyadicRect.maxLevel F) x) ((1 : ℝ) / 2))
    hp.le hp1
  have hsimp : ∀ a : ℝ, 0 ≤ a → (a ^ ((1 : ℝ) / 2)) ^ p = a ^ (p / 2) := fun a ha ↦ by
    rw [← Real.rpow_mul ha]; congr 1; ring
  rw [hsimp _ (dyadicSqAt_nonneg _ _ _ _ _)] at hp_pow
  rw [hsimp _ (dyadicSqAt_nonneg _ _ _ _ _), hsimp _ (dyadicSqAt_nonneg _ _ _ _ _)] at hsub
  exact hp_pow.trans hsub

/-! ### Section 4: Dyadic packing inequality and $h_p(\mathcal{D}^d) \hookrightarrow \ell_q$ -/

/-- **1D dyadic packing inequality**: for any finite set `S` of dyadic intervals of level `≤ N`
contained in `Ω ⊆ Fin (2 ^ N)` and any `s > 1`,
`∑ I ∈ S, I.len ^ s ≤ (1 - 2 ^ (1 - s))⁻¹ * (2 ^ (-N) * |Ω|) ^ s`. -/
theorem sum_len_rpow_le_of_subset_grid {N : ℕ} (Ω : Finset (Fin (2 ^ N)))
    (S : Finset DyadicInterval) (hlevel : ∀ I ∈ S, I.level ≤ N)
    (hsub : ∀ I ∈ S, ∀ x : Fin (2 ^ N), I.memGrid x → x ∈ Ω)
    {s : ℝ} (hs : 1 < s) :
    ∑ I ∈ S, I.len ^ s ≤
      (1 - (2 : ℝ) ^ (1 - s))⁻¹ * (((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ)) ^ s := by
  classical
  let M : Finset DyadicInterval :=
    S.filter fun J ↦ ∀ K ∈ S, K.contains J → K = J
  have hM_sub : M ⊆ S := filter_subset _ _
  have hex_max : ∀ I ∈ S, ∃ J ∈ M, J.contains I := fun I hI ↦ by
    let anc := S.filter fun K ↦ K.contains I
    have hne : anc.Nonempty := ⟨I, mem_filter.mpr ⟨hI, I.contains_refl⟩⟩
    obtain ⟨J, hJ, hmin⟩ := anc.exists_min_image DyadicInterval.level hne
    rw [mem_filter] at hJ
    refine ⟨J, mem_filter.mpr ⟨hJ.1, fun K hK hKJ ↦ ?_⟩, hJ.2⟩
    have hKI : K.contains I := DyadicInterval.contains_trans hKJ hJ.2
    have hle1 : J.level ≤ K.level := hmin K (mem_filter.mpr ⟨hK, hKI⟩)
    exact DyadicInterval.eq_of_contains_and_level_eq hKJ (le_antisymm hKJ.1 hle1)
  have hM_disj : ∀ J₁ ∈ M, ∀ J₂ ∈ M, J₁ ≠ J₂ →
      Disjoint (univ.filter fun x : Fin (2 ^ N) ↦ J₁.memGrid x)
               (univ.filter fun x : Fin (2 ^ N) ↦ J₂.memGrid x) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_filter] at hx₁ hx₂
    rcases DyadicInterval.contains_or_contains_of_memGrid hx₁.2 hx₂.2 with h12 | h21
    · exact hne ((mem_filter.mp hJ₂).2 J₁ (hM_sub hJ₁) h12)
    · exact hne ((mem_filter.mp hJ₁).2 J₂ (hM_sub hJ₂) h21).symm
  have hS_eq : S = M.biUnion (fun J ↦ S.filter fun I ↦ J.contains I) := by
    ext I
    simp only [mem_biUnion, mem_filter]
    constructor
    · intro hI; obtain ⟨J, hJ, hJI⟩ := hex_max I hI; exact ⟨J, hJ, hI, hJI⟩
    · rintro ⟨_, _, hI, _⟩; exact hI
  have hpair : Set.PairwiseDisjoint (M : Set DyadicInterval)
      (fun J ↦ S.filter fun I ↦ J.contains I) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    simp only [Function.onFun, disjoint_left]
    intro I hI₁ hI₂
    rw [mem_filter] at hI₁ hI₂
    have hI_nonempty : (univ.filter fun x : Fin (2 ^ N) ↦ I.memGrid x).Nonempty := by
      rw [← card_pos, DyadicInterval.card_filter_memGrid I (hlevel I hI₁.1)]
      positivity
    obtain ⟨x, hx⟩ := hI_nonempty
    rw [mem_filter] at hx
    exact (disjoint_left.mp (hM_disj J₁ hJ₁ J₂ hJ₂ hne)
      (mem_filter.mpr ⟨mem_univ x, DyadicInterval.memGrid_of_contains hI₁.2 hx.2⟩))
      (mem_filter.mpr ⟨mem_univ x, DyadicInterval.memGrid_of_contains hI₂.2 hx.2⟩)
  have hchild : ∀ J ∈ M,
      ∑ I ∈ S.filter (fun I ↦ J.contains I), I.len ^ s ≤
        (1 - (2 : ℝ) ^ (1 - s))⁻¹ * J.len ^ s := fun J hJ ↦ by
    have hsub_union : S.filter (fun I ↦ J.contains I) ⊆
        (range (N - J.level + 1)).biUnion (fun k ↦ J.subIntervals k) := by
      intro I hI
      rw [mem_filter] at hI
      rw [mem_biUnion]
      refine ⟨I.level - J.level, ?_, ?_⟩
      · rw [mem_range, Nat.lt_succ_iff]
        have := hlevel I hI.1; have := hI.2.1; omega
      · rw [DyadicInterval.mem_subIntervals_iff]
        exact ⟨by have := hI.2.1; omega, hI.2⟩
    have hpair_k : Set.PairwiseDisjoint (range (N - J.level + 1) : Set ℕ)
        (fun k ↦ J.subIntervals k) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, disjoint_left]
      intro I h1 h2
      rw [DyadicInterval.mem_subIntervals_iff] at h1 h2
      exact hne (by omega)
    calc ∑ I ∈ S.filter (fun I ↦ J.contains I), I.len ^ s
        ≤ ∑ I ∈ (range (N - J.level + 1)).biUnion (fun k ↦ J.subIntervals k), I.len ^ s :=
          sum_le_sum_of_subset_of_nonneg hsub_union fun I _ _ ↦ Real.rpow_nonneg I.len_nonneg _
      _ = ∑ k ∈ range (N - J.level + 1), ∑ I ∈ J.subIntervals k, I.len ^ s :=
          sum_biUnion hpair_k
      _ = ∑ k ∈ range (N - J.level + 1), ((2 : ℝ) ^ (1 - s)) ^ k * J.len ^ s := by
          refine sum_congr rfl fun k _ ↦ ?_
          have hterm : ∀ I ∈ J.subIntervals k, I.len ^ s =
              (((2 : ℝ) ^ k)⁻¹) ^ s * J.len ^ s := fun I hI ↦ by
            rw [DyadicInterval.len_of_mem_subIntervals hI,
              Real.mul_rpow (by positivity) J.len_nonneg]
          rw [sum_congr rfl hterm, sum_const, DyadicInterval.card_subIntervals, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) k, ← Real.rpow_mul zero_le_two]
          congr 1; ring
      _ = (∑ k ∈ range (N - J.level + 1), ((2 : ℝ) ^ (1 - s)) ^ k) * J.len ^ s := by
          rw [sum_mul]
      _ ≤ (1 - (2 : ℝ) ^ (1 - s))⁻¹ * J.len ^ s := by
          have hr1 : (2 : ℝ) ^ (1 - s) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
          exact mul_le_mul_of_nonneg_right
            (geom_sum_le_inv_one_sub (by positivity) hr1 _) (Real.rpow_nonneg J.len_nonneg _)
  have hsum_len : ∑ J ∈ M, J.len ≤ ((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ) := by
    have hdisj_union :
        (M.biUnion fun J ↦ univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x) ⊆ Ω := by
      intro x hx
      rw [mem_biUnion] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hsub J (hM_sub hJ) x (mem_filter.mp hxJ).2
    have hcard := card_le_card hdisj_union
    rw [card_biUnion (fun J₁ hJ₁ J₂ hJ₂ hne ↦ hM_disj J₁ hJ₁ J₂ hJ₂ hne)] at hcard
    have hcard_r : (∑ J ∈ M, ((univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x).card : ℝ)) ≤
        (Ω.card : ℝ) := by exact_mod_cast hcard
    calc ∑ J ∈ M, J.len
        = ∑ J ∈ M, ((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x).card : ℝ) :=
          sum_congr rfl fun J hJ ↦
            (DyadicInterval.card_filter_memGrid_real J (hlevel J (hM_sub hJ))).symm
      _ = ((2 : ℝ) ^ N)⁻¹ * ∑ J ∈ M,
            ((univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x).card : ℝ) := by rw [← mul_sum]
      _ ≤ ((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ) := mul_le_mul_of_nonneg_left hcard_r (by positivity)
  have h1s : 0 < 1 - (2 : ℝ) ^ (1 - s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  calc ∑ I ∈ S, I.len ^ s
      = ∑ J ∈ M, ∑ I ∈ S.filter (fun I ↦ J.contains I), I.len ^ s := by
        conv_lhs => rw [hS_eq]
        exact sum_biUnion hpair
    _ ≤ ∑ J ∈ M, (1 - (2 : ℝ) ^ (1 - s))⁻¹ * J.len ^ s := sum_le_sum hchild
    _ = (1 - (2 : ℝ) ^ (1 - s))⁻¹ * ∑ J ∈ M, J.len ^ s := by rw [← mul_sum]
    _ ≤ (1 - (2 : ℝ) ^ (1 - s))⁻¹ * (∑ J ∈ M, J.len) ^ s :=
        mul_le_mul_of_nonneg_left
          (sum_rpow_le_rpow_sum_of_nonneg M hs.le fun J _ ↦ J.len_nonneg)
          (inv_nonneg.mpr h1s.le)
    _ ≤ (1 - (2 : ℝ) ^ (1 - s))⁻¹ * (((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sum_nonneg fun J _ ↦ J.len_nonneg) hsum_len (by linarith))
          (inv_nonneg.mpr h1s.le)

/-- **$d$-dimensional dyadic packing inequality**: for any finite family `F` of dyadic rectangles
of level `≤ N` contained in `Ω ⊆ Fin d → Fin (2 ^ N)` and any `s > 1`,
`∑ R ∈ F, R.vol ^ s ≤ (1 - 2 ^ (1 - s))⁻¹ ^ d * (2 ^ (-N * d) * |Ω|) ^ s`. -/
theorem sum_vol_rpow_le_of_subset_grid {d N : ℕ} (Ω : Finset (Fin d → Fin (2 ^ N)))
    (F : Finset (DyadicRect d)) (hlevel : ∀ R ∈ F, ∀ i, (R i).level ≤ N)
    (hsub : ∀ R ∈ F, ∀ x : Fin d → Fin (2 ^ N), R.memGrid x → x ∈ Ω)
    {s : ℝ} (hs : 1 < s) :
    ∑ R ∈ F, R.vol ^ s ≤
      ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d * (((2 : ℝ) ^ (N * d))⁻¹ * (Ω.card : ℝ)) ^ s := by
  classical
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have h1s : 0 < 1 - (2 : ℝ) ^ (1 - s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  induction d with
  | zero =>
    simp only [pow_zero, mul_zero, inv_one, one_mul]
    rcases F.eq_empty_or_nonempty with rfl | ⟨R₀, hR₀⟩
    · rw [sum_empty]; positivity
    · have hF_eq : F = {R₀} := by
        ext R; simp only [mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim R R₀, fun h ↦ h ▸ hR₀⟩
      have hΩ_eq : Ω = univ := by
        ext x; simp only [mem_univ, iff_true]
        exact hsub R₀ hR₀ x fun i ↦ Fin.elim0 i
      rw [hF_eq, hΩ_eq, sum_singleton, DyadicRect.vol_def, Fin.prod_univ_zero, card_univ,
        Fintype.card_unique, Nat.cast_one]
  | succ d ih =>
    let F' : Finset (DyadicRect d) := F.image fun R ↦ R ∘ Fin.succ
    let S : DyadicRect d → Finset DyadicInterval := fun R' ↦
      (F.filter fun R ↦ R ∘ Fin.succ = R').image fun R ↦ R 0
    let U : DyadicRect d → Finset (Fin (2 ^ N)) := fun R' ↦
      univ.filter fun x₀ : Fin (2 ^ N) ↦ ∃ I ∈ S R', I.memGrid x₀
    have hsum_split : ∑ R ∈ F, R.vol ^ s =
        ∑ R' ∈ F', R'.vol ^ s * ∑ I ∈ S R', I.len ^ s := by
      have hF_biUnion : F = F'.biUnion (fun R' ↦ F.filter fun R ↦ R ∘ Fin.succ = R') := by
        ext R; simp only [mem_biUnion, mem_filter, F', mem_image]
        exact ⟨fun hR ↦ ⟨R ∘ Fin.succ, ⟨R, hR, rfl⟩, hR, rfl⟩,
          fun ⟨_, _, hR, _⟩ ↦ hR⟩
      have hpair : Set.PairwiseDisjoint (F' : Set (DyadicRect d))
          (fun R' ↦ F.filter fun R ↦ R ∘ Fin.succ = R') := by
        intro R₁ _ R₂ _ hne
        simp only [Function.onFun, disjoint_left]; intro R h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      conv_lhs => rw [hF_biUnion]
      rw [sum_biUnion hpair]
      refine sum_congr rfl fun R' _ ↦ ?_
      rw [mul_sum]
      change ∑ R ∈ F.filter (fun R ↦ R ∘ Fin.succ = R'), (DyadicRect.vol R) ^ s =
        ∑ I ∈ (F.filter fun R ↦ R ∘ Fin.succ = R').image (fun R ↦ R 0), R'.vol ^ s * I.len ^ s
      rw [sum_image]
      · refine sum_congr rfl fun R hR ↦ ?_
        have htail : R ∘ Fin.succ = R' := (mem_filter.mp hR).2
        have hvol : DyadicRect.vol R = (R 0).len * R'.vol := by
          rw [DyadicRect.vol_def, DyadicRect.vol_def, Fin.prod_univ_succ]
          congr 1; exact prod_congr rfl fun i _ ↦ by rw [← htail]; rfl
        rw [hvol, Real.mul_rpow (R 0).len_nonneg R'.vol_nonneg, mul_comm]
      · intro R₁ hR₁ R₂ hR₂ h0
        have h1 : R₁ ∘ Fin.succ = R' := (mem_filter.mp (Finset.mem_coe.mp hR₁)).2
        have h2 : R₂ ∘ Fin.succ = R' := (mem_filter.mp (Finset.mem_coe.mp hR₂)).2
        funext i; refine Fin.cases ?_ ?_ i
        · exact h0
        · intro j; exact congrFun (h1.trans h2.symm) j
    have h1D : ∀ R' ∈ F', ∑ I ∈ S R', I.len ^ s ≤
        (1 - (2 : ℝ) ^ (1 - s))⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ((U R').card : ℝ)) ^ s := fun R' _ ↦ by
      refine sum_len_rpow_le_of_subset_grid (U R') (S R') ?_ ?_ hs
      · intro I hI
        obtain ⟨R, hR, rfl⟩ := mem_image.mp hI
        exact hlevel R (mem_filter.mp hR).1 0
      · intro I hI x₀ hx₀
        exact mem_filter.mpr ⟨mem_univ x₀, I, hI, hx₀⟩
    let v : Fin (2 ^ N) → DyadicRect d → ℝ := fun x₀ R' ↦
      if x₀ ∈ U R' then ((2 : ℝ) ^ N)⁻¹ * R'.vol else 0
    have hv_nonneg : ∀ x₀ ∈ (univ : Finset (Fin (2 ^ N))), ∀ R' ∈ F', 0 ≤ v x₀ R' :=
      fun x₀ _ R' _ ↦ by
        dsimp [v]; split_ifs
        · exact mul_nonneg (by positivity) R'.vol_nonneg
        · exact le_rfl
    have hsum_v : ∀ R' ∈ F',
        R'.vol * (((2 : ℝ) ^ N)⁻¹ * ((U R').card : ℝ)) = ∑ x₀ : Fin (2 ^ N), v x₀ R' :=
      fun R' _ ↦ by
        dsimp [v]
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
          filter_mem_eq_inter, univ_inter]
        ring
    have hmink := lp_sum_le_of_nonneg univ F' hs.le hv_nonneg
    let Ωslice : Fin (2 ^ N) → Finset (Fin d → Fin (2 ^ N)) := fun x₀ ↦
      univ.filter fun x' ↦ Fin.cons x₀ x' ∈ Ω
    have hslice_bound : ∀ x₀ : Fin (2 ^ N),
        (∑ R' ∈ F', v x₀ R' ^ s) ^ (1 / s) ≤
          ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
            (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * ((Ωslice x₀).card : ℝ)) := fun x₀ ↦ by
      let G : Finset (DyadicRect d) := F'.filter fun R' ↦ x₀ ∈ U R'
      have hG_level : ∀ R' ∈ G, ∀ i, (R' i).level ≤ N := fun R' hR' i ↦ by
        obtain ⟨R, hR, htail⟩ := mem_image.mp (mem_filter.mp hR').1
        rw [← htail]; exact hlevel R hR i.succ
      have hG_sub : ∀ R' ∈ G, ∀ x' : Fin d → Fin (2 ^ N), R'.memGrid x' → x' ∈ Ωslice x₀ := by
        intro R' hR' x' hx'
        have hx₀U : x₀ ∈ U R' := (mem_filter.mp hR').2
        obtain ⟨I, hIS, hx₀I⟩ := (mem_filter.mp hx₀U).2
        obtain ⟨R, hRfilt, rfl⟩ := mem_image.mp hIS
        rcases mem_filter.mp hRfilt with ⟨hRF, hRtail⟩
        refine mem_filter.mpr ⟨mem_univ x', hsub R hRF (Fin.cons x₀ x') fun i ↦ ?_⟩
        refine Fin.cases ?_ ?_ i
        · simpa using hx₀I
        · intro j; simpa [← congrFun hRtail j] using hx' j
      have hih := ih (Ωslice x₀) G hG_level hG_sub
      have hsum_eq : ∑ R' ∈ F', v x₀ R' ^ s =
          (((2 : ℝ) ^ N)⁻¹) ^ s * ∑ R' ∈ G, R'.vol ^ s := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun R' _ ↦ ?_
        dsimp [v]; split_ifs
        · rw [Real.mul_rpow (by positivity) R'.vol_nonneg]
        · exact Real.zero_rpow hs0.ne'
      have hsumG_nn : 0 ≤ ∑ R' ∈ G, R'.vol ^ s :=
        sum_nonneg fun R' _ ↦ Real.rpow_nonneg R'.vol_nonneg _
      rw [hsum_eq, Real.mul_rpow (by positivity) hsumG_nn,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hs0.ne', Real.rpow_one]
      have hpow := Real.rpow_le_rpow hsumG_nn hih (one_div_pos.mpr hs0).le
      rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr h1s.le) d) (by positivity),
        ← Real.rpow_natCast ((1 - (2 : ℝ) ^ (1 - s))⁻¹) d,
        ← Real.rpow_mul (inv_nonneg.mpr h1s.le),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hs0.ne', Real.rpow_one,
        mul_one_div] at hpow
      calc ((2 : ℝ) ^ N)⁻¹ * (∑ R' ∈ G, R'.vol ^ s) ^ (1 / s)
          ≤ ((2 : ℝ) ^ N)⁻¹ * (((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
              (((2 : ℝ) ^ (N * d))⁻¹ * ((Ωslice x₀).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
              (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * ((Ωslice x₀).card : ℝ)) := by
            rw [mul_add, mul_one, pow_add, mul_inv]; ring
    have hcard_sum : ∑ x₀ : Fin (2 ^ N), ((Ωslice x₀).card : ℝ) = (Ω.card : ℝ) := by
      have hnat : ∑ x₀ : Fin (2 ^ N), (Ωslice x₀).card = Ω.card := by
        rw [← card_sigma]
        refine card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
        · intro ⟨x₀, x'⟩ hp
          exact (mem_filter.mp (mem_sigma.mp hp).2).2
        · intro ⟨x₁, x₁'⟩ _ ⟨x₂, x₂'⟩ _ heq
          have h0 : x₁ = x₂ := by
            have := congrFun heq 0; simpa using this
          have ht : x₁' = x₂' := funext fun j ↦ by
            have := congrFun heq j.succ; simpa using this
          subst h0; subst ht; rfl
        · intro x hx
          refine ⟨⟨x 0, x ∘ Fin.succ⟩,
            mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
          · change Fin.cons (x 0) (Fin.tail x) ∈ Ω
            rwa [Fin.cons_self_tail]
          · exact Fin.cons_self_tail x
      exact_mod_cast hnat
    have hmink_bound : (∑ R' ∈ F', (∑ x₀ : Fin (2 ^ N), v x₀ R') ^ s) ^ (1 / s) ≤
        ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
          (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * (Ω.card : ℝ)) := by
      calc (∑ R' ∈ F', (∑ x₀ : Fin (2 ^ N), v x₀ R') ^ s) ^ (1 / s)
          ≤ ∑ x₀ : Fin (2 ^ N), (∑ R' ∈ F', v x₀ R' ^ s) ^ (1 / s) := hmink
        _ ≤ ∑ x₀ : Fin (2 ^ N), ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
              (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * ((Ωslice x₀).card : ℝ)) :=
            sum_le_sum fun x₀ _ ↦ hslice_bound x₀
        _ = ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
              (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * ∑ x₀ : Fin (2 ^ N), ((Ωslice x₀).card : ℝ)) := by
            simp_rw [← mul_sum]
        _ = ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ ((d : ℝ) / s) *
              (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * (Ω.card : ℝ)) := by rw [hcard_sum]
    have hsumv_nn : 0 ≤ ∑ R' ∈ F', (∑ x₀ : Fin (2 ^ N), v x₀ R') ^ s :=
      sum_nonneg fun R' hR' ↦
        Real.rpow_nonneg (sum_nonneg fun x₀ _ ↦ hv_nonneg x₀ (mem_univ _) R' hR') _
    have hmink_s := Real.rpow_le_rpow (Real.rpow_nonneg hsumv_nn _) hmink_bound hs0.le
    rw [← Real.rpow_mul hsumv_nn, one_div_mul_cancel hs0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr h1s.le) _) (by positivity),
      ← Real.rpow_mul (inv_nonneg.mpr h1s.le), div_mul_cancel₀ _ hs0.ne',
      Real.rpow_natCast] at hmink_s
    calc ∑ R ∈ F, R.vol ^ s
        = ∑ R' ∈ F', R'.vol ^ s * ∑ I ∈ S R', I.len ^ s := hsum_split
      _ ≤ ∑ R' ∈ F', R'.vol ^ s *
            ((1 - (2 : ℝ) ^ (1 - s))⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ((U R').card : ℝ)) ^ s) :=
          sum_le_sum fun R' hR' ↦
            mul_le_mul_of_nonneg_left (h1D R' hR') (Real.rpow_nonneg R'.vol_nonneg _)
      _ = (1 - (2 : ℝ) ^ (1 - s))⁻¹ *
            ∑ R' ∈ F', (∑ x₀ : Fin (2 ^ N), v x₀ R') ^ s := by
          rw [mul_sum]
          refine sum_congr rfl fun R' hR' ↦ ?_
          rw [← hsum_v R' hR', Real.mul_rpow R'.vol_nonneg (by positivity)]; ring
      _ ≤ (1 - (2 : ℝ) ^ (1 - s))⁻¹ *
            (((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
              (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * (Ω.card : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hmink_s (inv_nonneg.mpr h1s.le)
      _ = ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ (d + 1) *
            (((2 : ℝ) ^ (N * (d + 1)))⁻¹ * (Ω.card : ℝ)) ^ s := by
          rw [pow_succ']; ring

/-- **Continuous embedding $h_p(\mathcal{D}^d) \hookrightarrow \ell_q(\mathcal{D}^d)$**:
for `0 < p < q`, every finite `F`, and nonnegative `w`,
`∑ R ∈ F, (w R) ^ q ≤ C(p, q, d) * (dyadicSquareNorm p F w) ^ q`. -/
theorem sum_rpow_le_mul_dyadicSquareNorm_rpow {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (F : Finset (DyadicRect d)) {w : DyadicRect d → ℝ} (hw : ∀ R ∈ F, 0 ≤ w R) :
    ∑ R ∈ F, (w R) ^ q ≤
      (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
        ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) * (dyadicSquareNorm p F w) ^ q := by
  classical
  have hq : 0 < q := lt_trans hp hpq
  let s : ℝ := q / p
  have hs : 1 < s := (one_lt_div hp).mpr hpq
  let N := DyadicRect.maxLevel F
  let Fpos := F.filter fun R ↦ 0 < w R
  have hsum_pos : ∑ R ∈ F, (w R) ^ q = ∑ R ∈ Fpos, (w R) ^ q := by
    rw [sum_filter]
    refine sum_congr rfl fun R hR ↦ ?_
    split_ifs with h
    · rfl
    · have h0 : w R = 0 := le_antisymm (not_lt.mp h) (hw R hR)
      rw [h0, Real.zero_rpow hq.ne']
  let scale : DyadicRect d → ℤ := fun R ↦
    if h : 0 < w R then
      (exists_zpow_two_lt_le (mul_pos h (Real.rpow_pos_of_pos R.vol_pos (-(1 / p))))).choose
    else 0
  have hscale_spec : ∀ R ∈ Fpos,
      (2 : ℝ) ^ (scale R) < w R * R.vol ^ (-(1 / p)) ∧
      w R * R.vol ^ (-(1 / p)) ≤ (2 : ℝ) ^ (scale R + 1) := fun R hR ↦ by
    have hwR : 0 < w R := (mem_filter.mp hR).2
    dsimp [scale]; simp only [hwR, ↓reduceDIte]
    exact (exists_zpow_two_lt_le
      (mul_pos hwR (Real.rpow_pos_of_pos R.vol_pos (-(1 / p))))).choose_spec
  let K : Finset ℤ := Fpos.image scale
  let B : ℤ → Finset (DyadicRect d) := fun k ↦ Fpos.filter fun R ↦ scale R = k
  let Ω : ℤ → Finset (Fin d → Fin (2 ^ N)) := fun k ↦
    univ.filter fun x ↦ (2 : ℝ) ^ k < (dyadicSqAt p F w N x) ^ ((1 : ℝ) / 2)
  have hB_sub_Ω : ∀ k ∈ K, ∀ R ∈ B k, ∀ x : Fin d → Fin (2 ^ N), R.memGrid x → x ∈ Ω k := by
    intro k _ R hR x hx
    rcases mem_filter.mp hR with ⟨hRpos, hRk⟩
    have hRF : R ∈ F := (mem_filter.mp hRpos).1
    have hlt := (hscale_spec R hRpos).1
    rw [hRk] at hlt
    have hsq_ge : (w R * R.vol ^ (-(1 / p))) ^ 2 ≤ dyadicSqAt p F w N x := by
      have hterm : (w R * R.vol ^ (-(1 / p))) ^ 2 = (w R) ^ 2 * R.vol ^ (-(2 / p)) := by
        rw [mul_pow, ← Real.rpow_natCast (R.vol ^ _), ← Real.rpow_mul R.vol_nonneg]
        congr 2; push_cast; ring
      rw [hterm, dyadicSqAt]
      have hle := single_le_sum
        (f := fun Q : DyadicRect d ↦ if Q.memGrid x then (w Q) ^ 2 * Q.vol ^ (-(2 / p)) else 0)
        (fun Q _ ↦ by
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg Q.vol_nonneg _)
          · exact le_rfl) hRF
      simpa [hx] using hle
    refine mem_filter.mpr ⟨mem_univ x, lt_of_lt_of_le hlt ?_⟩
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq_ge (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hnn : 0 ≤ w R * R.vol ^ (-(1 / p)) :=
      mul_nonneg (hw R hRF) (Real.rpow_nonneg R.vol_nonneg _)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one] at hpow
  have hBk : ∀ k ∈ K,
      ∑ R ∈ B k, (w R) ^ q ≤
        (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          (((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ))) ^ s := fun k hk ↦ by
    have hpt : ∀ R ∈ B k, (w R) ^ q ≤ ((2 : ℝ) ^ (k + 1)) ^ q * R.vol ^ s := fun R hR ↦ by
      rcases mem_filter.mp hR with ⟨hRpos, hRk⟩
      have hle := (hscale_spec R hRpos).2
      rw [hRk] at hle
      have hnn : 0 ≤ w R * R.vol ^ (-(1 / p)) :=
        mul_nonneg (hw R (mem_filter.mp hRpos).1) (Real.rpow_nonneg R.vol_nonneg _)
      have hqpow := Real.rpow_le_rpow hnn hle hq.le
      rw [Real.mul_rpow (hw R (mem_filter.mp hRpos).1) (Real.rpow_nonneg R.vol_nonneg _),
        ← Real.rpow_mul R.vol_nonneg] at hqpow
      have hvol : R.vol ^ (-(1 / p) * q) * R.vol ^ s = 1 := by
        rw [← Real.rpow_add R.vol_pos]
        have : -(1 / p) * q + s = 0 := by dsimp [s]; ring
        rw [this, Real.rpow_zero]
      calc (w R) ^ q = (w R) ^ q * R.vol ^ (-(1 / p) * q) * R.vol ^ s := by
            rw [mul_assoc, hvol, mul_one]
        _ ≤ ((2 : ℝ) ^ (k + 1)) ^ q * R.vol ^ s :=
            mul_le_mul_of_nonneg_right hqpow (Real.rpow_nonneg R.vol_nonneg _)
    have hpack := sum_vol_rpow_le_of_subset_grid (Ω k) (B k)
      (fun R hR i ↦ DyadicRect.level_le_maxLevel (mem_filter.mp (mem_filter.mp hR).1).1 i)
      (hB_sub_Ω k hk) hs
    have h2k1 : ((2 : ℝ) ^ (k + 1)) ^ q = (2 : ℝ) ^ q * (((2 : ℝ) ^ k) ^ p) ^ s := by
      rw [zpow_add_one₀ two_ne_zero, Real.mul_rpow (by positivity) zero_le_two, mul_comm,
        ← Real.rpow_mul (by positivity)]
      congr 2; dsimp [s]; field_simp [hp.ne']
    calc ∑ R ∈ B k, (w R) ^ q
        ≤ ∑ R ∈ B k, ((2 : ℝ) ^ (k + 1)) ^ q * R.vol ^ s := sum_le_sum hpt
      _ = ((2 : ℝ) ^ (k + 1)) ^ q * ∑ R ∈ B k, R.vol ^ s := by rw [← mul_sum]
      _ ≤ ((2 : ℝ) ^ (k + 1)) ^ q * (((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
            (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hpack (by positivity)
      _ = (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
            (((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ))) ^ s := by
          conv_rhs => rw [Real.mul_rpow (by positivity) (by positivity)]
          rw [h2k1]; ring
  have hlayer : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ)) ≤
      (1 - (2 : ℝ) ^ (-p))⁻¹ * dyadicSquarePow p F w := by
    have hswap : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ)) =
        dyadicGridAvg N fun x ↦
          ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < (dyadicSqAt p F w N x) ^ ((1 : ℝ) / 2)),
            ((2 : ℝ) ^ k) ^ p := by
      rw [dyadicGridAvg, mul_sum]
      have hcard_eq : ∀ k : ℤ, ((Ω k).card : ℝ) =
          ∑ x : Fin d → Fin (2 ^ N),
            if (2 : ℝ) ^ k < (dyadicSqAt p F w N x) ^ ((1 : ℝ) / 2) then (1 : ℝ) else 0 :=
        fun k ↦ by simp [Ω]
      simp_rw [hcard_eq, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, dyadicSquarePow, ← dyadicGridAvg_const_mul]
    refine dyadicGridAvg_mono N fun x ↦ ?_
    set y : ℝ := (dyadicSqAt p F w N x) ^ ((1 : ℝ) / 2)
    have hy0 : 0 ≤ y := Real.rpow_nonneg (dyadicSqAt_nonneg _ _ _ _ _) _
    have h1p : 0 < 1 - (2 : ℝ) ^ (-p) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
    rcases hy0.eq_or_lt with hy_eq | hy_pos
    · have hfilt : K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < y) = ∅ := by
        ext k; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
        intro _; rw [← hy_eq]; positivity
      rw [hfilt, sum_empty]
      exact mul_nonneg (inv_nonneg.mpr h1p.le) (Real.rpow_nonneg (dyadicSqAt_nonneg _ _ _ _ _) _)
    · have hgeo := sum_zpow_two_rpow_lt_le hp hy_pos K
      have hyp : y ^ p = (dyadicSqAt p F w N x) ^ (p / 2) := by
        dsimp [y]; rw [← Real.rpow_mul (dyadicSqAt_nonneg _ _ _ _ _)]; congr 1; ring
      rwa [hyp] at hgeo
  have hFpos_eq : Fpos = K.biUnion B := by
    ext R; simp only [mem_biUnion, B, K, mem_filter, mem_image]
    exact ⟨fun hR ↦ ⟨scale R, ⟨R, hR, rfl⟩, hR, rfl⟩, fun ⟨_, _, hR, _⟩ ↦ hR⟩
  have hB_disj : Set.PairwiseDisjoint (K : Set ℤ) B := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, disjoint_left]; intro R h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have h1s : 0 < 1 - (2 : ℝ) ^ (1 - s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have h1p : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
  have hnorm_q : (dyadicSquarePow p F w) ^ s = (dyadicSquareNorm p F w) ^ q := by
    rw [dyadicSquareNorm, ← Real.rpow_mul (dyadicSquarePow_nonneg p F w)]
    congr 1; dsimp [s]; ring
  have hc_nn : 0 ≤ (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d :=
    mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr h1s.le) d)
  calc ∑ R ∈ F, (w R) ^ q
      = ∑ k ∈ K, ∑ R ∈ B k, (w R) ^ q := by rw [hsum_pos, hFpos_eq, sum_biUnion hB_disj]
    _ ≤ ∑ k ∈ K, (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          (((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ))) ^ s :=
        sum_le_sum hBk
    _ = (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          ∑ k ∈ K, (((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ))) ^ s := by
        rw [← mul_sum]
    _ ≤ (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          (∑ k ∈ K, ((2 : ℝ) ^ k) ^ p * (((2 : ℝ) ^ (N * d))⁻¹ * ((Ω k).card : ℝ))) ^ s :=
        mul_le_mul_of_nonneg_left
          (sum_rpow_le_rpow_sum_of_nonneg K hs.le fun k _ ↦ by positivity) hc_nn
    _ ≤ (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          ((1 - (2 : ℝ) ^ (-p))⁻¹ * dyadicSquarePow p F w) ^ s :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sum_nonneg fun k _ ↦ by positivity) hlayer (by linarith)) hc_nn
    _ = (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - s))⁻¹) ^ d *
          ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ s * (dyadicSquareNorm p F w) ^ q := by
        rw [Real.mul_rpow (inv_nonneg.mpr h1p.le) (dyadicSquarePow_nonneg p F w), hnorm_q]; ring

end PolydiscHardy

end
