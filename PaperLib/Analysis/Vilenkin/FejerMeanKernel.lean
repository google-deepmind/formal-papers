module

public import PaperLib.Analysis.Fourier.Vilenkin.System

import PaperLib.Analysis.HarmonicAnalysis.Duren.Continuous

/-!
# Vilenkin Length, Fejér Kernels, Gát's Formula, and Jordan Lower Bounds

This module defines the Vilenkin length `|n|` and Vilenkin--Fejér kernel `K_n` on
`Vilenkin.Group m`, establishes convolution, symmetry, and finite-coordinate dependence properties
for `K_n` and `fejerMean`, proves Gát's explicit formula for `K_{M_A}` off `I_A`, and derives
Jordan's trigonometric lower bound and sharp pointwise estimates for `K_{M_A}`.

## Main declarations

- `Vilenkin.length`: the Vilenkin length `|n| = max {k : digit m n k ≠ 0}` for `n ≥ 1` (and `0` at
  `n = 0`), with `Vilenkin.lt_radix_succ_length`, `Vilenkin.radix_length_le`,
  `Vilenkin.digit_length_ne_zero`, `Vilenkin.sum_digit_mul_radix_length`, and
  `Vilenkin.length_radix`.
- `Vilenkin.fejerMeanKernel`: the `n`-th Vilenkin--Fejér kernel
  `K_n(x) = n⁻¹ * ∑ k < n, D_k(x)`, together with `Vilenkin.fejerMeanKernel_zero`,
  `Vilenkin.fejerMeanKernel_one`, `Vilenkin.fejerMean_one`, `Vilenkin.dependsOn_fejerMeanKernel`,
  `Vilenkin.continuous_fejerMeanKernel`, `Vilenkin.measurable_fejerMeanKernel`,
  `Vilenkin.integrable_fejerMeanKernel`, `Vilenkin.fejerMeanKernel_neg`,
  `Vilenkin.norm_fejerMeanKernel_le`, `Vilenkin.fejerMeanKernel_eq_inv_mul_sum_weight`,
  `Vilenkin.fejerMean_eq_integral_fejerMeanKernel`, and
  `Vilenkin.fejerMean_eq_zero_of_subset_zeroCylinder`.
- `Vilenkin.fejerMeanKernel_radix_of_mem`, `Vilenkin.norm_fejerMeanKernel_radix_of_mem`,
  `Vilenkin.radix_sq_div_four_le_of_mem`, `Vilenkin.one_le_radix_mul_norm_fejerMeanKernel_of_mem`:
  diagonal evaluation `K_{M_A}(z) = (M_A - 1) / 2` on `zeroCylinder m A`.
- `Vilenkin.fejerMeanKernel_radix_gat`, `Vilenkin.fejerMeanKernel_radix_of_notMem_sub`,
  `Vilenkin.fejerMeanKernel_radix_of_mem_sub`: Gát's explicit formula for `K_{M_A}(z)` on
  `I_t \ I_{t + 1}` for `t < A`.
- `Vilenkin.norm_one_sub_rademacher_ge`, `Vilenkin.four_div_le_norm_one_sub_rademacher`,
  `Vilenkin.norm_fejerMeanKernel_radix_le_of_notMem`, `Vilenkin.norm_fejerMeanKernel_radix_le`,
  `Vilenkin.one_le_radix_one_mul_norm_fejerMeanKernel`: Jordan's lower bound on `‖1 - r_t(z)‖` and
  sharp pointwise bounds on `‖K_{M_A}(z)‖`.

## References

* George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*, arXiv:1410.6416 (2014)
  (source licensed under CC-PDDC).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace Vilenkin

open PaperLib.Vilenkin

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

/-! ### Section 1: Vilenkin length and block character splittings -/

private lemma exists_le_lt_radix_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∃ k ≤ n, n < radix m (k + 1) :=
  ⟨n, le_rfl, lt_of_lt_of_le (by
    calc n < 2 ^ (n + 1) := by
          have := Nat.lt_two_pow_self (n := n)
          have : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ']; omega
          omega) (two_pow_le_radix hm (n + 1))⟩

/-- The Vilenkin length `|n| = max {k : digit m n k ≠ 0}` for `n ≥ 1`, and `0` for `n = 0`. -/
def length (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ k ≤ n, n < radix m (k + 1) then Nat.find h else 0

/-- Definitional unfolding of `Vilenkin.length`. -/
theorem length_def (m : ℕ → ℕ) (n : ℕ) :
    length m n = if h : ∃ k ≤ n, n < radix m (k + 1) then Nat.find h else 0 := rfl

private theorem length_eq_find {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    length m n = Nat.find (exists_le_lt_radix_succ hm n) := by
  rw [length_def]
  split_ifs with h
  · rfl
  · exact absurd (exists_le_lt_radix_succ hm n) h

/-- The Vilenkin length of `0` is `0`. -/
@[simp, grind =]
theorem length_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) : length m 0 = 0 := by
  rw [length_eq_find hm, Nat.find_eq_zero]
  exact ⟨le_rfl, radix_pos (hm_pos hm) 1⟩

/-- Upper radix bound `n < radix m (length m n + 1)`. -/
theorem lt_radix_succ_length {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    n < radix m (length m n + 1) := by
  rw [length_eq_find hm]
  exact (Nat.find_spec (exists_le_lt_radix_succ hm n)).2

/-- Lower radix bound `radix m (length m n) ≤ n` for `0 < n`. -/
theorem radix_length_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 0 < n) :
    radix m (length m n) ≤ n := by
  rw [length_eq_find hm]
  set hex := exists_le_lt_radix_succ hm n
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
  · rw [h0, radix_zero]; exact hn
  · have hlt : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one
    have hle : Nat.find hex - 1 ≤ n := le_trans (Nat.sub_le _ _) (Nat.find_spec hex).1
    have hprev := Nat.find_min hex hlt
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
    rw [not_and, hsub] at hprev
    exact le_of_not_gt (hprev hle)

/-- Top digit `digit m n (length m n)` is nonzero for `0 < n`. -/
theorem digit_length_ne_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} (hn : 0 < n) :
    digit m n (length m n) ≠ 0 := by
  have hle := radix_length_le hm hn
  have hlt := lt_radix_succ_length hm n
  rw [radix_succ] at hlt
  have hpos := radix_pos (hm_pos hm) (length m n)
  have hdiv_pos : 0 < n / radix m (length m n) := Nat.div_pos hle hpos
  have hdiv_lt : n / radix m (length m n) < m (length m n) := (Nat.div_lt_iff_lt_mul hpos).2 hlt
  rw [digit_def, Nat.mod_eq_of_lt hdiv_lt]
  exact hdiv_pos.ne'

/-- Digits strictly above `length m n` vanish. -/
theorem digit_eq_zero_of_length_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n k : ℕ}
    (hk : length m n < k) : digit m n k = 0 :=
  digit_eq_zero_of_lt ((lt_radix_succ_length hm n).trans_le (radix_le_radix (hm_pos hm) hk))

/-- Finite radix expansion truncated at `length m n + 1`: `∑ k ≤ |n|, n_k M_k = n`. -/
theorem sum_digit_mul_radix_length {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∑ k ∈ Finset.range (length m n + 1), digit m n k * radix m k = n :=
  sum_digit_mul_radix_eq (hm_pos hm) (lt_radix_succ_length hm n)

/-- Finite radix expansion for any cutoff `K ≥ length m n + 1`. -/
theorem sum_digit_mul_radix_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n K : ℕ}
    (hK : length m n + 1 ≤ K) :
    ∑ k ∈ Finset.range K, digit m n k * radix m k = n :=
  sum_digit_mul_radix_eq (hm_pos hm)
    ((lt_radix_succ_length hm n).trans_le (radix_le_radix (hm_pos hm) hK))

/-- Upper bound `length m n ≤ K` whenever `n < radix m (K + 1)`. -/
theorem length_le_of_lt_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n K : ℕ}
    (hn : n < radix m (K + 1)) : length m n ≤ K := by
  by_contra hgt
  have hle : radix m (K + 1) ≤ radix m (length m n) :=
    radix_le_radix (hm_pos hm) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
  have hn0 : 0 < n := by
    by_contra hz
    obtain rfl : n = 0 := by omega
    rw [length_zero hm] at hgt
    exact hgt (Nat.zero_le K)
  exact absurd (hle.trans (radix_length_le hm hn0)) (not_le_of_gt hn)

/-- Strict upper bound `length m n < K` whenever `n < radix m K` and `0 < K`. -/
theorem length_lt_of_lt_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n K : ℕ} (hK : 0 < K)
    (hn : n < radix m K) : length m n < K := by
  have hk1 : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  have hle := length_le_of_lt_radix hm (K := K - 1) (by simpa [hk1] using hn)
  omega

/-- Exact Vilenkin length of a radix product: `length m (radix m k) = k`. -/
@[simp]
theorem length_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    length m (radix m k) = k := by
  apply le_antisymm
  · exact length_le_of_lt_radix hm (radix_strictMono hm (Nat.lt_succ_self k))
  · by_contra hlt
    have hk : length m (radix m k) + 1 ≤ k := Nat.lt_of_not_ge hlt
    exact ((lt_radix_succ_length hm (radix m k)).trans_le (radix_le_radix (hm_pos hm) hk)).false

/-- Multiplicative splitting of `vilenkinFun` at arbitrary multiple `a * radix m A + b` when
`b < radix m A`. -/
theorem vilenkinFun_mul_radix_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {a b A : ℕ}
    (hb : b < radix m A) (x : Group m) :
    vilenkinFun m (a * radix m A + b) x = vilenkinFun m (a * radix m A) x * vilenkinFun m b x := by
  set K := max (Nat.log 2 (a * radix m A + b) + 1) A
  have hKA : A ≤ K := le_max_right _ _
  have hb_lt : b < radix m K := hb.trans_le (radix_le_radix (hm_pos hm) hKA)
  have hsum_lt : a * radix m A + b < radix m K :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      ((Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)).trans (two_pow_le_radix hm K))
  have ha_lt : a * radix m A < radix m K := (Nat.le_add_right _ b).trans_lt hsum_lt
  rw [vilenkinFun_eq_prod_of_lt hm hsum_lt, vilenkinFun_eq_prod_of_lt hm ha_lt,
    vilenkinFun_eq_prod_of_lt hm hb_lt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkA : k < A
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m (Nat.succ_le_of_lt hkA)
    have hmul : a * radix m A = (a * t * m k) * radix m k := by rw [ht, radix_succ]; ring
    have hd_sum : digit m (a * radix m A + b) k = digit m b k := by
      rw [digit_def, hmul, add_comm ((a * t * m k) * radix m k) b,
        Nat.add_mul_div_right _ _ (radix_pos (hm_pos hm) k),
        Nat.add_mul_mod_self_right, digit_def]
    have hd_a : digit m (a * radix m A) k = 0 := by
      rw [digit_def, hmul, Nat.mul_div_cancel _ (radix_pos (hm_pos hm) k), Nat.mul_mod_left]
    rw [hd_sum, hd_a, pow_zero, one_mul]
  · have hAk : A ≤ k := Nat.le_of_not_lt hkA
    obtain ⟨q, hq⟩ := radix_dvd_of_le m hAk
    have hd_sum : digit m (a * radix m A + b) k = digit m (a * radix m A) k := by
      rw [digit_def, digit_def, hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        add_comm (a * radix m A) b, Nat.add_mul_div_right _ _ (radix_pos (hm_pos hm) A),
        Nat.div_eq_of_lt hb, zero_add, Nat.mul_div_cancel _ (radix_pos (hm_pos hm) A)]
    have hd_b : digit m b k = 0 :=
      digit_eq_zero_of_lt (hb.trans_le (radix_le_radix (hm_pos hm) hAk))
    rw [hd_sum, hd_b, pow_zero, mul_one]

/-- Block-shifted Dirichlet kernel identity `D_{a M_A + b} = D_{a M_A} + \psi_{a M_A} D_b` for
`b ≤ M_A`. -/
theorem dirichletKernel_mul_radix_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A a : ℕ) {b : ℕ}
    (hb : b ≤ radix m A) (x : Group m) :
    dirichletKernel m (a * radix m A + b) x =
      dirichletKernel m (a * radix m A) x +
        vilenkinFun m (a * radix m A) x * dirichletKernel m b x := by
  rw [dirichletKernel_def, Finset.sum_range_add, dirichletKernel_def, dirichletKernel_def,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact vilenkinFun_mul_radix_add hm ((Finset.mem_range.mp hj).trans_le hb) x

/-- Finite geometric sum of generalized Rademacher powers:
`∑ s < m_k, r_k(x)^s = if x k = 0 then m_k else 0`. -/
theorem sum_range_rademacher_pow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) (x : Group m) :
    ∑ s ∈ Finset.range (m k), rademacher m k x ^ s = if x k = 0 then (m k : ℂ) else 0 := by
  have hne : NeZero (m k) := hm_neZero hm k
  have hbij : ∑ s ∈ Finset.range (m k), rademacher m k x ^ s =
      ∑ s ∈ Finset.range (m k), ZMod.stdAddChar ((s : ZMod (m k)) * x k) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [rademacher_eq_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rw [hbij]
  have hsum : ∑ s ∈ Finset.range (m k), ZMod.stdAddChar ((s : ZMod (m k)) * x k) =
      ∑ t : ZMod (m k), (ZMod.stdAddChar (N := m k)).mulShift (x k) t := by
    refine Finset.sum_bij (fun s _ ↦ (s : ZMod (m k))) (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h_eq ↦ by
        have hv := congrArg ZMod.val h_eq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hs₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.1 hs₂)] at hv)
      (fun t _ ↦ ⟨t.val, Finset.mem_range.2 (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩)
      (fun s _ ↦ by rw [AddChar.mulShift_apply, mul_comm])
  rw [hsum]
  split_ifs with hxk
  · simp [hxk]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (m k) hxk)

/-! ### Section 2: Vilenkin–Fejér kernels and basic properties -/

/-- The `n`-th Vilenkin--Fejér kernel `K_n(x) = n⁻¹ * ∑ k < n, D_k(x)`. -/
noncomputable def fejerMeanKernel (m : ℕ → ℕ) (n : ℕ) (x : Group m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x

/-- Definitional unfolding of `Vilenkin.fejerMeanKernel`. -/
theorem fejerMeanKernel_def (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    fejerMeanKernel m n x = (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x := rfl

/-- The `0`-th Fejér kernel vanishes identically. -/
@[simp]
theorem fejerMeanKernel_zero (m : ℕ → ℕ) (x : Group m) : fejerMeanKernel m 0 x = 0 := by
  simp [fejerMeanKernel_def]

/-- The `1`-st Fejér kernel vanishes identically (since `D_0 = 0`). -/
@[simp]
theorem fejerMeanKernel_one (m : ℕ → ℕ) (x : Group m) : fejerMeanKernel m 1 x = 0 := by
  simp [fejerMeanKernel_def]

/-- The `1`-st Fejér mean vanishes identically (since `S_0 f = 0`). -/
@[simp]
theorem fejerMean_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : Group m → ℂ) (x : Group m) :
    fejerMean m hm 1 f x = 0 := by
  simp [fejerMean_def]

/-- For `n ≤ radix m K`, `fejerMeanKernel m n` depends only on coordinates `k < K`. -/
theorem dependsOn_fejerMeanKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n K : ℕ}
    (hn : n ≤ radix m K) : DependsOn (fejerMeanKernel m n) (Finset.range K) := fun x y hxy ↦ by
  rw [fejerMeanKernel_def, fejerMeanKernel_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    dependsOn_dirichletKernel hm ((Finset.mem_range.1 hk).le.trans hn) hxy

/-- Every Vilenkin--Fejér kernel `fejerMeanKernel m n` is continuous on `Vilenkin.Group m`. -/
@[fun_prop]
theorem continuous_fejerMeanKernel (m : ℕ → ℕ) (n : ℕ) : Continuous (fejerMeanKernel m n) := by
  change Continuous fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_dirichletKernel m k)

/-- Every Vilenkin--Fejér kernel `fejerMeanKernel m n` is measurable on `Vilenkin.Group m`. -/
@[fun_prop]
theorem measurable_fejerMeanKernel (m : ℕ → ℕ) (n : ℕ) : Measurable (fejerMeanKernel m n) := by
  change Measurable fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_dirichletKernel m k)

/-- Every Vilenkin--Fejér kernel `fejerMeanKernel m n` is `haarMeasure m hm`-integrable. -/
theorem integrable_fejerMeanKernel (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    Integrable (fejerMeanKernel m n) (haarMeasure m hm) := by
  change Integrable (fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x) _
  exact (integrable_finsetSum _ fun k _ ↦ integrable_dirichletKernel m hm k).const_mul _

/-- Conjugation symmetry `D_n(-x) = star (D_n(x))`. -/
theorem dirichletKernel_neg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    dirichletKernel m n (-x) = star (dirichletKernel m n x) := by
  simp [dirichletKernel_def, vilenkinFun_neg hm, star_vilenkinFun_eq_inv]

/-- Conjugation symmetry `K_n(-x) = star (K_n(x))`. -/
theorem fejerMeanKernel_neg {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Group m) :
    fejerMeanKernel m n (-x) = star (fejerMeanKernel m n x) := by
  simp [fejerMeanKernel_def, dirichletKernel_neg hm]

/-- Pointwise bound `‖dirichletKernel m n x‖ ≤ n`. -/
theorem norm_dirichletKernel_le_nat (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖dirichletKernel m n x‖ ≤ n := by
  rw [dirichletKernel_def]
  exact (norm_sum_le _ _).trans (by simp [norm_vilenkinFun])

/-- Pointwise bound `‖fejerMeanKernel m n x‖ ≤ n`. -/
theorem norm_fejerMeanKernel_le (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ‖fejerMeanKernel m n x‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [fejerMeanKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, dirichletKernel m k x‖
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖dirichletKernel m k x‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (n : ℝ) := by
        gcongr with k hk
        exact (norm_dirichletKernel_le_nat m k x).trans
          (Nat.cast_le.mpr (Finset.mem_range.1 hk).le)
    _ = n := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp

/-- Weighted character-sum representation of `K_n`:
`K_n(x) = n⁻¹ ∑ k < n, (n - 1 - k) * ψ_k(x)`. -/
theorem fejerMeanKernel_eq_inv_mul_sum_weight (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    fejerMeanKernel m n x =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, ((n - 1 - k : ℕ) : ℂ) * vilenkinFun m k x := by
  rw [fejerMeanKernel_def]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dirichletKernel_def, ← Finset.sum_add_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
        add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.1 hk
    have hnat : n - k = (n - 1 - k) + 1 := by omega
    conv_rhs => rw [hnat]
    push_cast; ring

/-- Cleared-denominator identity `n * K_n(x) = ∑ k < n, (n - 1 - k) * ψ_k(x)` for `0 < n`. -/
theorem mul_fejerMeanKernel_eq_sum_weight (m : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (x : Group m) :
    (n : ℂ) * fejerMeanKernel m n x =
      ∑ k ∈ Finset.range n, ((n - 1 - k : ℕ) : ℂ) * vilenkinFun m k x := by
  rw [fejerMeanKernel_eq_inv_mul_sum_weight, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Convolution representation of Fejér means:
`σ_n f(x) = ∫ t, f(t) * K_n(x - t) ∂(haarMeasure m hm)`. -/
theorem fejerMean_eq_integral_fejerMeanKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) (x : Group m) :
    fejerMean m hm n f x = ∫ t, f t * fejerMeanKernel m n (x - t) ∂haarMeasure m hm := by
  rw [fejerMean_def]
  simp_rw [partialSum_eq_integral_dirichletKernel hm _ hf x]
  have hint : ∀ k ∈ Finset.range n,
      Integrable (fun t ↦ f t * dirichletKernel m k (x - t)) (haarMeasure m hm) := fun k _ ↦ by
    have hm_sub : Measurable (fun t : Group m ↦ dirichletKernel m k (x - t)) := by
      have heq : (fun t : Group m ↦ dirichletKernel m k (x - t)) =
          dirichletKernel m k ∘ (fun t ↦ x + (-t)) := by
        ext t; rw [Function.comp_apply, sub_eq_add_neg]
      rw [heq]
      exact (measurable_dirichletKernel m k).comp ((measurable_const_add x).comp measurable_neg)
    exact hf.mul_bdd (c := (k : ℝ)) hm_sub.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ norm_dirichletKernel_le_nat m k (x - t))
  rw [← integral_finsetSum _ hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [fejerMeanKernel_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Vanishing of `fejerMean m hm n a` for `n ≤ radix m N` when `a` is supported on `I_N` and has
zero integral over `I_N`. -/
theorem fejerMean_eq_zero_of_subset_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {N n : ℕ}
    {a : Group m → ℂ} (hsupp : ∀ x ∉ zeroCylinder m N, a x = 0)
    (hmean : ∫ x in zeroCylinder m N, a x ∂haarMeasure m hm = 0) (hn : n ≤ radix m N)
    (x : Group m) : fejerMean m hm n a x = 0 := by
  have hint : ∫ x, a x ∂haarMeasure m hm = 0 := by
    have hind : a = (zeroCylinder m N).indicator a := by
      ext y
      by_cases hy : y ∈ zeroCylinder m N
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hsupp y hy]
    rw [hind, integral_indicator (measurableSet_zeroCylinder m N), hmean]
  rw [fejerMean_def]
  have hsum : ∑ k ∈ Finset.range n, partialSum m hm k a x = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun j hj ↦
        fourierCoeff_eq_zero_of_subset_zeroCylinder hm hsupp hint
          (hj.trans_le ((Finset.mem_range.1 hk).le.trans hn))) x
  rw [hsum, mul_zero]

/-! ### Section 3: Diagonal evaluation of `K_{M_A}` and Gát's formula -/

private theorem sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), f k =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem two_mul_sum_range_id (n : ℕ) : 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ k => simp; ring

/-- Diagonal evaluation of `K_{M_A}` on `I_A`: `K_{M_A}(z) = (M_A - 1) / 2` for `z ∈ I_A`. -/
theorem fejerMeanKernel_radix_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A : ℕ} {z : Group m}
    (hz : z ∈ zeroCylinder m A) :
    fejerMeanKernel m (radix m A) z = ((radix m A - 1 : ℕ) : ℂ) / 2 := by
  rw [fejerMeanKernel_def]
  have hD : ∀ k ∈ Finset.range (radix m A), dirichletKernel m k z = (k : ℂ) := fun k hk ↦ by
    rw [dirichletKernel_def]
    have h1 : ∀ j ∈ Finset.range k, vilenkinFun m j z = 1 := fun j hj ↦
      vilenkinFun_eq_one_of_mem_zeroCylinder hm
        ((Finset.mem_range.mp hj).trans (Finset.mem_range.mp hk)) hz
    simp [Finset.sum_congr rfl h1]
  have hsum : (2 : ℂ) * ∑ k ∈ Finset.range (radix m A), (k : ℂ) =
      (radix m A : ℂ) * ((radix m A - 1 : ℕ) : ℂ) := by
    simpa using congrArg (Nat.cast (R := ℂ)) (two_mul_sum_range_id (radix m A))
  have hM : (radix m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) A)
  rw [Finset.sum_congr rfl hD,
    show ∑ k ∈ Finset.range (radix m A), (k : ℂ) =
      (radix m A : ℂ) * ((radix m A - 1 : ℕ) : ℂ) / 2 by rw [← hsum]; ring]
  field_simp

/-- Exact norm of `K_{M_A}(z)` for `z ∈ I_A`: `‖K_{M_A}(z)‖ = (M_A - 1) / 2`. -/
theorem norm_fejerMeanKernel_radix_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A : ℕ} {z : Group m}
    (hz : z ∈ zeroCylinder m A) :
    ‖fejerMeanKernel m (radix m A) z‖ = ((radix m A - 1 : ℕ) : ℝ) / 2 := by
  rw [fejerMeanKernel_radix_of_mem hm hz, norm_div, Complex.norm_natCast, Complex.norm_ofNat]

/-- Upper norm bound for `K_{M_A}(z)` on `I_A`: `‖K_{M_A}(z)‖ ≤ M_A / 2`. -/
theorem norm_fejerMeanKernel_radix_le_half_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A : ℕ}
    {z : Group m} (hz : z ∈ zeroCylinder m A) :
    ‖fejerMeanKernel m (radix m A) z‖ ≤ (radix m A : ℝ) / 2 := by
  rw [norm_fejerMeanKernel_radix_of_mem hm hz]; gcongr; exact Nat.sub_le _ _

/-- Lower bound `M_A^2 / 4 ≤ M_A * ‖K_{M_A}(z)‖` for `A ≥ 1` and `z ∈ I_A`. -/
theorem radix_sq_div_four_le_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A : ℕ} (hA : 1 ≤ A)
    {z : Group m} (hz : z ∈ zeroCylinder m A) :
    (radix m A : ℝ) ^ 2 / 4 ≤ (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ := by
  rw [norm_fejerMeanKernel_radix_of_mem hm hz]
  have htwo : (2 : ℝ) ≤ (radix m A : ℝ) := by
    exact_mod_cast (two_pow_le_radix hm A).trans'
      (by calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA)
  rw [Nat.cast_sub (radix_pos (hm_pos hm) A), Nat.cast_one]; nlinarith

/-- Lower bound `1 ≤ M_A * ‖K_{M_A}(z)‖` for `A ≥ 1` and `z ∈ I_A`. -/
theorem one_le_radix_mul_norm_fejerMeanKernel_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A : ℕ}
    (hA : 1 ≤ A) {z : Group m} (hz : z ∈ zeroCylinder m A) :
    1 ≤ (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) z‖ := by
  have htwo : (2 : ℝ) ≤ (radix m A : ℝ) := by
    exact_mod_cast (two_pow_le_radix hm A).trans'
      (by calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA)
  exact (by nlinarith : (1 : ℝ) ≤ (radix m A : ℝ) ^ 2 / 4).trans
    (radix_sq_div_four_le_of_mem hm hA hz)

private theorem sub_val_smul_basisElem_apply_self {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (t : ℕ) (z : Group m) : (z - (z t).val • basisElem m t) t = 0 := by
  have : NeZero (m t) := hm_neZero hm t
  rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_self, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val, sub_self]

private theorem sub_val_smul_basisElem_apply_of_ne {m : ℕ → ℕ} (t : ℕ) {k : ℕ}
    (hkt : k ≠ t) (z : Group m) : (z - (z t).val • basisElem m t) k = z k := by
  simp [basisElem_apply_of_ne m hkt]

private theorem sub_val_smul_basisElem_mem_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {t : ℕ} {z : Group m} (hz : z ∈ zeroCylinder m t) :
    z - (z t).val • basisElem m t ∈ zeroCylinder m (t + 1) :=
  mem_zeroCylinder_iff.2 fun k hk ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkt | rfl
    · rw [sub_val_smul_basisElem_apply_of_ne t hkt.ne z]; exact mem_zeroCylinder_iff.1 hz k hkt
    · exact sub_val_smul_basisElem_apply_self hm k z

private theorem vilenkinFun_mul_radix_succ_sub_val {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (t c' : ℕ) (z : Group m) :
    vilenkinFun m (c' * radix m (t + 1)) z =
      vilenkinFun m (c' * radix m (t + 1)) (z - (z t).val • basisElem m t) := by
  rw [vilenkinFun_def, vilenkinFun_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkt : k = t
  · subst hkt
    have hdig : digit m (c' * radix m (k + 1)) k = 0 := by
      rw [digit_def, radix_succ,
        show c' * (m k * radix m k) = (c' * m k) * radix m k by ring,
        Nat.mul_div_cancel _ (radix_pos (hm_pos hm) k), Nat.mul_mod_left]
    rw [hdig, pow_zero, pow_zero]
  · rw [rademacher_def, rademacher_def, sub_val_smul_basisElem_apply_of_ne t hkt z]

private theorem sum_range_sub_coeff_mul {α : Type*} [CommRing α] (f : ℕ → α) (Q : ℕ) :
    ∑ a ∈ Finset.range Q, ∑ c ∈ Finset.range a, f c =
      ∑ c ∈ Finset.range Q, ((Q - 1 - c : ℕ) : α) * f c := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
        add_zero]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hnat : Q - c = (Q - 1 - c) + 1 := by have := Finset.mem_range.mp hc; omega
    conv_rhs => rw [hnat]
    push_cast; ring

private lemma rademacher_ne_one_of_coord_ne_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {t : ℕ} {z : Group m} (hnt : z t ≠ 0) : rademacher m t z ≠ 1 := by
  have : NeZero (m t) := hm_neZero hm t
  rw [rademacher_eq_stdAddChar]
  intro h1
  exact hnt (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))

private theorem sum_range_natCast_mul_rademacher_pow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {t : ℕ} {z : Group m} (hnt : z t ≠ 0) :
    ∑ d ∈ Finset.range (m t), (d : ℂ) * rademacher m t z ^ d =
      -(m t : ℂ) / (1 - rademacher m t z) := by
  set ω := rademacher m t z
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm (rademacher_ne_one_of_coord_ne_zero hm hnt))
  have hsum0 : ∑ d ∈ Finset.range (m t), ω ^ d = 0 := by
    rw [sum_range_rademacher_pow hm t z, ite_eq_right hnt]
  have hmul : (1 - ω) * ∑ d ∈ Finset.range (m t), (d : ℂ) * ω ^ d = -(m t : ℂ) := by
    rw [Finset.mul_sum]
    have hrew : ∀ d ∈ Finset.range (m t), (1 - ω) * ((d : ℂ) * ω ^ d) =
        ((d : ℂ) * ω ^ d - ((d + 1 : ℕ) : ℂ) * ω ^ (d + 1)) + ω ^ (d + 1) := fun d _ ↦ by
      push_cast; rw [pow_succ]; ring
    have hshift : ∑ d ∈ Finset.range (m t), ω ^ (d + 1) = 0 := by
      have h1 : ∀ d ∈ Finset.range (m t), ω ^ (d + 1) = ω * ω ^ d := fun d _ ↦ pow_succ' ω d
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum0, mul_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun d ↦ (d : ℂ) * ω ^ d) (m t), hshift, add_zero, Nat.cast_zero,
      zero_mul, zero_sub, rademacher_pow_base (hm_pos hm t) z, mul_one]
  exact eq_div_of_mul_eq h1ω (by rw [mul_comm]; exact hmul)

private lemma radix_add_eq_mul_prod (m : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    radix m b = (∏ j ∈ Finset.Ico a b, m j) * radix m a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab' ih =>
    rw [radix_succ, ih, Finset.prod_Ico_succ_top hab']
    ring

private theorem sum_range_vilenkinFun_mul_radix_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {t A : ℕ} (htA : t < A) {z : Group m} (hmem : z ∈ zeroCylinder m t) :
    ∑ c' ∈ Finset.range (∏ j ∈ Finset.Ico (t + 1) A, m j),
        vilenkinFun m (c' * radix m (t + 1)) z =
      (zeroCylinder m A).indicator
        (fun _ ↦ ((∏ j ∈ Finset.Ico (t + 1) A, m j : ℕ) : ℂ))
        (z - (z t).val • basisElem m t) := by
  set R := ∏ j ∈ Finset.Ico (t + 1) A, m j
  set z' := z - (z t).val • basisElem m t
  have hMA : radix m A = R * radix m (t + 1) := radix_add_eq_mul_prod m htA
  have hz' := sub_val_smul_basisElem_mem_succ hm hmem
  have hcongr : ∑ c' ∈ Finset.range R, vilenkinFun m (c' * radix m (t + 1)) z =
      ∑ c' ∈ Finset.range R, vilenkinFun m (c' * radix m (t + 1)) z' :=
    Finset.sum_congr rfl fun c' _ ↦ vilenkinFun_mul_radix_succ_sub_val hm t c' z
  have hdir : dirichletKernel m (radix m A) z' =
      (radix m (t + 1) : ℂ) * ∑ c' ∈ Finset.range R, vilenkinFun m (c' * radix m (t + 1)) z' := by
    rw [dirichletKernel_def, hMA, sum_range_mul_eq]
    have hterm : ∀ c' ∈ Finset.range R, (∑ i ∈ Finset.range (radix m (t + 1)),
          vilenkinFun m (c' * radix m (t + 1) + i) z') =
          (radix m (t + 1) : ℂ) * vilenkinFun m (c' * radix m (t + 1)) z' := fun c' _ ↦ by
      have hi : ∀ i ∈ Finset.range (radix m (t + 1)),
          vilenkinFun m (c' * radix m (t + 1) + i) z' =
            vilenkinFun m (c' * radix m (t + 1)) z' := fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        rw [vilenkinFun_mul_radix_add hm hi_lt,
          vilenkinFun_eq_one_of_mem_zeroCylinder hm hi_lt hz', mul_one]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hMpos : (radix m (t + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) (t + 1))
  rw [hcongr]
  by_cases hA : z' ∈ zeroCylinder m A
  · rw [Set.indicator_of_mem hA]
    rw [dirichletKernel_radix_of_mem hm hA, hMA, Nat.cast_mul, mul_comm (R : ℂ)] at hdir
    exact mul_left_cancel₀ hMpos hdir.symm
  · rw [Set.indicator_of_notMem hA]
    rw [dirichletKernel_radix_of_notMem hm hA] at hdir
    exact (mul_eq_zero.mp hdir.symm).resolve_left hMpos

/-- Gát's combined formula for `K_{M_A}(z)` on `I_t \ I_{t+1}` (`t < A`) in indicator form. -/
theorem fejerMeanKernel_radix_gat {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ} (htA : t < A)
    {z : Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0) :
    fejerMeanKernel m (radix m A) z =
      (zeroCylinder m A).indicator
        (fun _ ↦ (radix m t : ℂ) / (1 - rademacher m t z))
        (z - (z t).val • basisElem m t) := by
  set R := ∏ j ∈ Finset.Ico (t + 1) A, m j
  set Q := R * m t
  set z' := z - (z t).val • basisElem m t
  have hMA_succ : radix m A = R * radix m (t + 1) := radix_add_eq_mul_prod m htA
  have hMA : radix m A = Q * radix m t := by rw [hMA_succ, radix_succ]; dsimp [Q]; ring
  have hchar_split : ∀ c' d : ℕ, d < m t →
      vilenkinFun m ((c' * m t + d) * radix m t) z =
        vilenkinFun m (c' * radix m (t + 1)) z * rademacher m t z ^ d := fun c' d hd ↦ by
    have harg : (c' * m t + d) * radix m t = c' * radix m (t + 1) + d * radix m t := by
      rw [radix_succ]; ring
    have hd_lt : d * radix m t < radix m (t + 1) := by
      rw [radix_succ]; exact Nat.mul_lt_mul_of_pos_right hd (radix_pos (hm_pos hm) t)
    rw [harg, vilenkinFun_mul_radix_add hm hd_lt, vilenkinFun_mul_radix hm hd]
  have hsum_zero : ∑ a ∈ Finset.range Q, vilenkinFun m (a * radix m t) z = 0 := by
    dsimp [Q]; rw [sum_range_mul_eq]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have hi : ∀ d ∈ Finset.range (m t), vilenkinFun m ((c' * m t + d) * radix m t) z =
        vilenkinFun m (c' * radix m (t + 1)) z * rademacher m t z ^ d :=
      fun d hd ↦ hchar_split c' d (Finset.mem_range.mp hd)
    rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, sum_range_rademacher_pow hm t z,
      ite_eq_right hnt, mul_zero]
  have hsum_weighted : ∑ a ∈ Finset.range Q, (a : ℂ) * vilenkinFun m (a * radix m t) z =
      (∑ c' ∈ Finset.range R, vilenkinFun m (c' * radix m (t + 1)) z) *
        (-(m t : ℂ) / (1 - rademacher m t z)) := by
    dsimp [Q]; rw [sum_range_mul_eq]
    have hterm : ∀ c' ∈ Finset.range R, (∑ d ∈ Finset.range (m t),
          ((c' * m t + d : ℕ) : ℂ) * vilenkinFun m ((c' * m t + d) * radix m t) z) =
          vilenkinFun m (c' * radix m (t + 1)) z *
            ∑ d ∈ Finset.range (m t), (d : ℂ) * rademacher m t z ^ d := fun c' _ ↦ by
      have hd_eq : ∀ d ∈ Finset.range (m t), ((c' * m t + d : ℕ) : ℂ) *
            vilenkinFun m ((c' * m t + d) * radix m t) z =
            ((c' * m t : ℂ) * vilenkinFun m (c' * radix m (t + 1)) z) * rademacher m t z ^ d +
              vilenkinFun m (c' * radix m (t + 1)) z * ((d : ℂ) * rademacher m t z ^ d) :=
        fun d hd ↦ by rw [hchar_split c' d (Finset.mem_range.mp hd)]; push_cast; ring
      rw [Finset.sum_congr rfl hd_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_range_rademacher_pow hm t z, ite_eq_right hnt, mul_zero, zero_add]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_natCast_mul_rademacher_pow hm hnt]
    simp_rw [← radix_succ]
  have hDir_mul : ∀ a : ℕ, dirichletKernel m (a * radix m t) z =
      (radix m t : ℂ) * ∑ c ∈ Finset.range a, vilenkinFun m (c * radix m t) z := fun a ↦ by
    rw [dirichletKernel_def, sum_range_mul_eq]
    have hinner : ∀ c ∈ Finset.range a, (∑ b ∈ Finset.range (radix m t),
          vilenkinFun m (c * radix m t + b) z) =
          (radix m t : ℂ) * vilenkinFun m (c * radix m t) z := fun c _ ↦ by
      have hb : ∀ b ∈ Finset.range (radix m t),
          vilenkinFun m (c * radix m t + b) z = vilenkinFun m (c * radix m t) z := fun b hb ↦ by
        have hb_lt := Finset.mem_range.mp hb
        rw [vilenkinFun_mul_radix_add hm hb_lt,
          vilenkinFun_eq_one_of_mem_zeroCylinder hm hb_lt hmem, mul_one]
      rw [Finset.sum_congr rfl hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hMA_ne : (radix m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) A)
  have hMA_mul : (radix m A : ℂ) * fejerMeanKernel m (radix m A) z = -(radix m t : ℂ) ^ 2 *
      ∑ c ∈ Finset.range Q, (c : ℂ) * vilenkinFun m (c * radix m t) z := by
    rw [fejerMeanKernel_def, ← mul_assoc, mul_inv_cancel₀ hMA_ne, one_mul, hMA, sum_range_mul_eq]
    have ha_sum : ∀ a ∈ Finset.range Q, (∑ b ∈ Finset.range (radix m t),
          dirichletKernel m (a * radix m t + b) z) =
          (radix m t : ℂ) * dirichletKernel m (a * radix m t) z +
            (∑ b ∈ Finset.range (radix m t), (b : ℂ)) * vilenkinFun m (a * radix m t) z :=
        fun a _ ↦ by
      have hb_eq : ∀ b ∈ Finset.range (radix m t),
          dirichletKernel m (a * radix m t + b) z =
            dirichletKernel m (a * radix m t) z +
              (b : ℂ) * vilenkinFun m (a * radix m t) z := fun b hb ↦ by
        have hb_lt := Finset.mem_range.mp hb
        have hDb : dirichletKernel m b z = (b : ℂ) := by
          rw [dirichletKernel_def]
          have hj : ∀ j ∈ Finset.range b, vilenkinFun m j z = 1 := fun j hj ↦
            vilenkinFun_eq_one_of_mem_zeroCylinder hm ((Finset.mem_range.mp hj).trans hb_lt) hmem
          simp [Finset.sum_congr rfl hj]
        rw [dirichletKernel_mul_radix_add hm t a hb_lt.le z, hDb, mul_comm _ (b : ℂ)]
      rw [Finset.sum_congr rfl hb_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl ha_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_zero, mul_zero, add_zero]
    simp_rw [hDir_mul, ← Finset.mul_sum]
    rw [sum_range_sub_coeff_mul]
    have hc_eq : ∀ c ∈ Finset.range Q,
        ((Q - 1 - c : ℕ) : ℂ) * vilenkinFun m (c * radix m t) z =
          ((Q - 1 : ℕ) : ℂ) * vilenkinFun m (c * radix m t) z -
            (c : ℂ) * vilenkinFun m (c * radix m t) z := fun c hc ↦ by
      have hcast : ((Q - 1 - c : ℕ) : ℂ) = ((Q - 1 : ℕ) : ℂ) - (c : ℂ) :=
        Nat.cast_sub (Nat.le_pred_of_lt (Finset.mem_range.mp hc))
      rw [hcast]; ring
    rw [Finset.sum_congr rfl hc_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero,
      mul_zero, zero_sub]
    ring
  rw [hsum_weighted, sum_range_vilenkinFun_mul_radix_succ hm htA hmem] at hMA_mul
  by_cases hz'A : z' ∈ zeroCylinder m A
  · rw [Set.indicator_of_mem hz'A] at hMA_mul ⊢
    apply mul_left_cancel₀ hMA_ne
    rw [hMA_mul, hMA_succ, radix_succ, Nat.cast_mul, Nat.cast_mul]; ring
  · rw [Set.indicator_of_notMem hz'A] at hMA_mul ⊢
    apply mul_left_cancel₀ hMA_ne
    rw [hMA_mul]; ring

/-- Gát's formula for `K_{M_A}(z)` when `t < A`, `z ∈ I_t`, `z t ≠ 0`, and
`z - (z t).val • e_t ∉ I_A`: `K_{M_A}(z) = 0`. -/
theorem fejerMeanKernel_radix_of_notMem_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ}
    (htA : t < A) {z : Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0)
    (hnot : z - (z t).val • basisElem m t ∉ zeroCylinder m A) :
    fejerMeanKernel m (radix m A) z = 0 := by
  rw [fejerMeanKernel_radix_gat hm htA hmem hnt, Set.indicator_of_notMem hnot]

/-- Gát's formula for `K_{M_A}(z)` when `t < A`, `z ∈ I_t`, `z t ≠ 0`, and
`z - (z t).val • e_t ∈ I_A`: `K_{M_A}(z) = M_t / (1 - r_t(z))`. -/
theorem fejerMeanKernel_radix_of_mem_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ} (htA : t < A)
    {z : Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0)
    (hsub : z - (z t).val • basisElem m t ∈ zeroCylinder m A) :
    fejerMeanKernel m (radix m A) z = (radix m t : ℂ) / (1 - rademacher m t z) := by
  rw [fejerMeanKernel_radix_gat hm htA hmem hnt, Set.indicator_of_mem hsub]

/-! ### Section 4: Jordan lower bound and sharp pointwise bounds on `K_{M_A}` -/

/-- Triangle inequality upper bound `‖1 - r_t(z)‖ ≤ 2`. -/
theorem norm_one_sub_rademacher_le_two (m : ℕ → ℕ) (t : ℕ) (z : Group m) :
    ‖1 - rademacher m t z‖ ≤ 2 := by
  calc ‖1 - rademacher m t z‖
      ≤ ‖(1 : ℂ)‖ + ‖rademacher m t z‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_rademacher]; norm_num

/-- Jordan's trigonometric lower bound on `‖1 - r_t(z)‖`:
`4 * min (z t).val (m t - (z t).val) / m t ≤ ‖1 - r_t(z)‖`. -/
theorem norm_one_sub_rademacher_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (t : ℕ) (z : Group m) :
    4 * (min (z t).val (m t - (z t).val) : ℝ) / (m t : ℝ) ≤ ‖1 - rademacher m t z‖ := by
  have : NeZero (m t) := hm_neZero hm t
  set α : ℕ := (z t).val
  have hα_lt : α < m t := ZMod.val_lt (z t)
  have hm_posR : (0 : ℝ) < (m t : ℝ) := Nat.cast_pos.mpr (hm_pos hm t)
  set u : ℝ := if 2 * α ≤ m t then (α : ℝ) / (m t : ℝ) else ((α : ℝ) - (m t : ℝ)) / (m t : ℝ)
  have hrad : rademacher m t z = (Real.fourierChar u : ℂ) := by
    rw [rademacher_def, Real.fourierChar_apply]
    by_cases h2 : 2 * α ≤ m t
    · simp only [u, h2, ↓reduceIte]; congr 1; push_cast; ring
    · simp only [u, h2, ↓reduceIte]
      have hmC : (m t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos hm t).ne'
      have harg : ((2 * Real.pi * (((α : ℝ) - (m t : ℝ)) / (m t : ℝ)) : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * ((z t).val : ℂ) / (m t : ℂ) - 2 * Real.pi * Complex.I := by
        dsimp [α]; push_cast; field_simp
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hu_abs : |u| = min (α : ℝ) ((m t : ℝ) - (α : ℝ)) / (m t : ℝ) := by
    by_cases h2 : 2 * α ≤ m t
    · have h2R : (α : ℝ) ≤ (m t : ℝ) - (α : ℝ) := by
        have : (2 * α : ℝ) ≤ (m t : ℝ) := by exact_mod_cast h2
        linarith
      simp only [u, h2, ↓reduceIte, abs_div, abs_of_pos hm_posR, min_eq_left h2R, Nat.abs_cast]
    · have h2R : (m t : ℝ) - (α : ℝ) ≤ (α : ℝ) := by
        have : (m t : ℝ) < (2 * α : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h2
        linarith
      have hsub : (α : ℝ) - (m t : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hα_lt.le)
      simp only [u, h2, ↓reduceIte, abs_div, abs_of_pos hm_posR, abs_of_nonpos hsub,
        neg_sub, min_eq_right h2R]
  have hu_le : |u| ≤ 1 / 2 := by
    rw [hu_abs, div_le_div_iff₀ hm_posR two_pos]
    linarith [min_le_left (α : ℝ) ((m t : ℝ) - (α : ℝ)),
      min_le_right (α : ℝ) ((m t : ℝ) - (α : ℝ))]
  rw [hrad, norm_sub_rev, PaperLib.Real.norm_fourierChar_sub_one u]
  have hj := PaperLib.Real.two_mul_abs_le_abs_sin_pi_mul hu_le
  rw [hu_abs] at hj
  calc 4 * min (α : ℝ) ((m t : ℝ) - (α : ℝ)) / (m t : ℝ)
      = 2 * (2 * (min (α : ℝ) ((m t : ℝ) - (α : ℝ)) / (m t : ℝ))) := by ring
    _ ≤ 2 * |Real.sin (Real.pi * u)| := by linarith

/-- Lower bound `4 / m t ≤ ‖1 - r_t(z)‖` for `z t ≠ 0`. -/
theorem four_div_le_norm_one_sub_rademacher {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (t : ℕ)
    {z : Group m} (hz : z t ≠ 0) : (4 : ℝ) / (m t : ℝ) ≤ ‖1 - rademacher m t z‖ := by
  have : NeZero (m t) := hm_neZero hm t
  have hpos : 0 < (z t).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (z t)).mp hz)
  have h2 : ((z t).val : ℝ) + 1 ≤ (m t : ℝ) := by exact_mod_cast ZMod.val_lt (z t)
  have hmin : (1 : ℝ) ≤ min ((z t).val : ℝ) ((m t : ℝ) - ((z t).val : ℝ)) :=
    le_min (by exact_mod_cast hpos) (by linarith)
  have hdiv : (4 : ℝ) / (m t : ℝ) ≤ 4 * (min (z t).val (m t - (z t).val) : ℝ) / (m t : ℝ) := by
    gcongr; linarith
  exact hdiv.trans (norm_one_sub_rademacher_ge hm t z)

/-- Sharp upper bound on `‖K_{M_A}(z)‖` for `t < A`, `z ∈ I_t`, and `z t ≠ 0`. -/
theorem norm_fejerMeanKernel_radix_le_of_notMem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ}
    (htA : t < A) {z : Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0) :
    ‖fejerMeanKernel m (radix m A) z‖ ≤
      (m t * radix m t : ℝ) / (4 * (min (z t).val (m t - (z t).val) : ℝ)) := by
  have : NeZero (m t) := hm_neZero hm t
  have hpos : 0 < (z t).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (z t)).mp hnt)
  have hm_pos' : (0 : ℝ) < (m t : ℝ) := Nat.cast_pos.mpr (hm_pos hm t)
  have hmin_pos : (0 : ℝ) < min ((z t).val : ℝ) ((m t : ℝ) - ((z t).val : ℝ)) :=
    lt_min (by exact_mod_cast hpos) (sub_pos.mpr (by exact_mod_cast ZMod.val_lt (z t)))
  by_cases hsub : z - (z t).val • basisElem m t ∈ zeroCylinder m A
  · rw [fejerMeanKernel_radix_of_mem_sub hm htA hmem hnt hsub, norm_div, Complex.norm_natCast]
    have hdenom_pos : 0 < 4 * (min (z t).val (m t - (z t).val) : ℝ) / (m t : ℝ) := by positivity
    calc _ ≤ (radix m t : ℝ) / (4 * (min (z t).val (m t - (z t).val) : ℝ) / (m t : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdenom_pos
            (norm_one_sub_rademacher_ge hm t z)
      _ = _ := by field_simp
  · rw [fejerMeanKernel_radix_of_notMem_sub hm htA hmem hnt hsub, norm_zero]; positivity

/-- Uniform upper bound `‖K_{M_A}(z)‖ ≤ m_t * M_t / 4` for `t < A`, `z ∈ I_t`, `z t ≠ 0`. -/
theorem norm_fejerMeanKernel_radix_le_div_four_of_notMem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ}
    (htA : t < A) {z : Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0) :
    ‖fejerMeanKernel m (radix m A) z‖ ≤ (m t * radix m t : ℝ) / 4 := by
  have : NeZero (m t) := hm_neZero hm t
  have hpos : 0 < (z t).val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (z t)).mp hnt)
  have h2 : ((z t).val : ℝ) + 1 ≤ (m t : ℝ) := by exact_mod_cast ZMod.val_lt (z t)
  have hmin : (1 : ℝ) ≤ min ((z t).val : ℝ) ((m t : ℝ) - ((z t).val : ℝ)) :=
    le_min (by exact_mod_cast hpos) (by linarith)
  exact (norm_fejerMeanKernel_radix_le_of_notMem hm htA hmem hnt).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))

/-- Global upper bound `‖K_{M_A}(z)‖ ≤ M_A / 2` for every `A : ℕ` and `z : Group m`. -/
theorem norm_fejerMeanKernel_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) (z : Group m) :
    ‖fejerMeanKernel m (radix m A) z‖ ≤ (radix m A : ℝ) / 2 := by
  classical
  by_cases hz : z ∈ zeroCylinder m A
  · exact norm_fejerMeanKernel_radix_le_half_of_mem hm hz
  · have hex : ∃ k < A, z k ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (mem_zeroCylinder_iff.2 h)
    let S := (Finset.range A).filter (fun k ↦ z k ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨k, hkA, hzk⟩ := hex
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkA, hzk⟩⟩
    set t := S.min' hS
    have ht_mem := Finset.min'_mem S hS
    have htA : t < A := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have hnt : z t ≠ 0 := (Finset.mem_filter.mp ht_mem).2
    have hmem : z ∈ zeroCylinder m t := mem_zeroCylinder_iff.2 fun k hkt ↦ by
      by_contra hzk
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkt.trans htA), hzk⟩
      exact (Finset.min'_le S k hkS).not_gt hkt
    have hM_le : (m t * radix m t : ℝ) ≤ (radix m A : ℝ) := by
      exact_mod_cast (by rw [← radix_succ]; exact radix_le_radix (hm_pos hm) htA)
    calc _ ≤ (m t * radix m t : ℝ) / 4 :=
          norm_fejerMeanKernel_radix_le_div_four_of_notMem hm htA hmem hnt
      _ ≤ (radix m A : ℝ) / 4 := by gcongr
      _ ≤ (radix m A : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) (radix m A)]

/-- Pointwise lower bound `1 ≤ M_1 * ‖K_{M_1}(z)‖` for every `z : Group m`. -/
theorem one_le_radix_one_mul_norm_fejerMeanKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (z : Group m) :
    1 ≤ (radix m 1 : ℝ) * ‖fejerMeanKernel m (radix m 1) z‖ := by
  by_cases hz : z ∈ zeroCylinder m 1
  · exact one_le_radix_mul_norm_fejerMeanKernel_of_mem hm le_rfl hz
  · have hnt : z 0 ≠ 0 := fun h0 ↦ hz (mem_zeroCylinder_iff.2 fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact h0)
    have hmem0 : z ∈ zeroCylinder m 0 := by simp
    have hsub1 : z - (z 0).val • basisElem m 0 ∈ zeroCylinder m 1 :=
      sub_val_smul_basisElem_mem_succ hm hmem0
    rw [fejerMeanKernel_radix_of_mem_sub hm Nat.zero_lt_one hmem0 hnt hsub1,
      radix_zero, Nat.cast_one, norm_div, norm_one]
    have hden_pos : 0 < ‖1 - rademacher m 0 z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (rademacher_ne_one_of_coord_ne_zero hm hnt)))
    rw [radix_succ, radix_zero, mul_one, one_div, le_mul_inv_iff₀ hden_pos, one_mul]
    exact (norm_one_sub_rademacher_le_two m 0 z).trans (by exact_mod_cast hm 0)

end Vilenkin
