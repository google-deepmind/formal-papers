module

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Narayana Walk Weights and Marchenko–Pastur Catalan Power Series

This module develops the combinatorial and formal power-series infrastructure for Narayana walk
weights `W_{p, m}(μ, ν)` and the Marchenko–Pastur Catalan generating series `H_{μ, ν}(z)`.

## Main declarations

* `ProbabilityTheory.narayanaWalkWeight`, `_def`, `_of_le`, `_zero_left`, `_zero_right`,
  `_eq_zero_of_lt`, `_self`, `_symm`, `_nonneg`, `_pos_of_nonneg`, `_pos`, `_one_one`, `_two_one`,
  `_two_two`, `_zero_fourth`, `_zero_third`, `_one_zero_right`, `_one_zero_left`, `_smul`,
  `_unit_eq`, `_one_unit_eq_catalan`, `_one_eq_sum_range_narayanaNumber`,
  `_one_eq_sum_narayanaNumber`, `_one_one_eq_eval_modNarayanaPoly`: Narayana walk weights,
  symmetries, positivity, small values, boundary/unit/Catalan/Narayana evaluations.
* `ProbabilityTheory.rowRootedTreeCount`, `ProbabilityTheory.colRootedTreeCount`,
  `ProbabilityTheory.rowRootedTreeCount_zero`, `ProbabilityTheory.colRootedTreeCount_zero`,
  `ProbabilityTheory.rowRootedTreeCount_succ`, `ProbabilityTheory.colRootedTreeCount_succ`,
  `ProbabilityTheory.colRootedTreeCount_eq_swap`, `ProbabilityTheory.rowRootedTreeCount_one_one`:
  first-return recurrences for row- and column-rooted planar bipartite trees.
* `ProbabilityTheory.mpPhi`, `ProbabilityTheory.mpPhi_def`,
  `ProbabilityTheory.constantCoeff_mpPhi`, `ProbabilityTheory.mpPhi_symm`,
  `ProbabilityTheory.mpPhi_eq_add`: quadratic Lagrange-inversion kernel `ϕ_{μ, ν}`.
* `ProbabilityTheory.rowTreeSeries`, `ProbabilityTheory.colTreeSeries`,
  `ProbabilityTheory.coeff_zero_rowTreeSeries`, `ProbabilityTheory.constantCoeff_rowTreeSeries`,
  `ProbabilityTheory.coeff_zero_colTreeSeries`, `ProbabilityTheory.constantCoeff_colTreeSeries`,
  `ProbabilityTheory.coeff_succ_rowTreeSeries`, `ProbabilityTheory.coeff_succ_colTreeSeries`,
  `ProbabilityTheory.rowTreeSeries_eq`, `ProbabilityTheory.colTreeSeries_eq`,
  `ProbabilityTheory.colTreeSeries_eq_swap`, `ProbabilityTheory.rowTreeSeries_natCast_eq`,
  `ProbabilityTheory.colTreeSeries_natCast_eq`, `ProbabilityTheory.coeff_rowTreeSeries_natCast`,
  `ProbabilityTheory.coeff_colTreeSeries_natCast`: planar tree generating series `G_R, G_C`.
* `ProbabilityTheory.mpCatalanSeries`, `ProbabilityTheory.mpCatalanSeries_def`,
  `ProbabilityTheory.constantCoeff_mpCatalanSeries`, `ProbabilityTheory.coeff_zero_mpCatalanSeries`,
  `ProbabilityTheory.coeff_one_mpCatalanSeries`, `ProbabilityTheory.mpCatalanSeries_eq`,
  `ProbabilityTheory.mpCatalanSeries_symm`, `ProbabilityTheory.eq_mpCatalanSeries_of_fixed`,
  `ProbabilityTheory.rowTreeSeries_eq_one_add_smul`,
  `ProbabilityTheory.colTreeSeries_eq_one_add_smul`,
  `ProbabilityTheory.rowTreeSeries_mul_colTreeSeries_eq_subst`,
  `ProbabilityTheory.coeff_mpCatalanSeries_pow`,
  `ProbabilityTheory.coeff_pow_rowTreeSeries_mul_colTreeSeries`,
  `ProbabilityTheory.coeff_sub_pow_rowTreeSeries_mul_colTreeSeries`,
  `ProbabilityTheory.coeff_pow_rowTreeSeries_mul_colTreeSeries_natCast`,
  `ProbabilityTheory.sum_antidiagonal_rootedTreeCount_eq_narayanaWalkWeight`,
  `ProbabilityTheory.sum_finsuppAntidiag_rootedTreeCount_eq_narayanaWalkWeight`,
  `ProbabilityTheory.sum_piAntidiag_rootedTreeCount_eq_narayanaWalkWeight`,
  `ProbabilityTheory.sum_filter_rootedTreeCount_eq_narayanaWalkWeight`,
  `ProbabilityTheory.sum_range_rootedTreeCount_one_eq_narayanaWalkWeight`: Catalan series,
  Lagrange–Bürmann powers, and planar tree-tuple enumerations.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace ProbabilityTheory

section NarayanaWalkWeight

/-- The Narayana walk weight
`W_{p, m}(μ, ν) = (m / p) ∑_{a=0}^{p - m} C(p, a) C(p, p - m - a) ν^a μ^{p - m - a}`
for `1 ≤ m ≤ p`, and `0` otherwise. -/
@[expose] noncomputable def narayanaWalkWeight (p m : ℕ) (μ ν : ℝ) : ℝ :=
  if 1 ≤ m ∧ m ≤ p then
    ((m : ℝ) / p) * ∑ a ∈ Finset.range (p - m + 1),
      (p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a)
  else 0

/-- Definitional expansion of `ProbabilityTheory.narayanaWalkWeight`. -/
theorem narayanaWalkWeight_def (p m : ℕ) (μ ν : ℝ) :
    narayanaWalkWeight p m μ ν =
      if 1 ≤ m ∧ m ≤ p then
        ((m : ℝ) / p) * ∑ a ∈ Finset.range (p - m + 1),
          (p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a)
      else 0 :=
  rfl

/-- Unconditional expansion of `narayanaWalkWeight` on the domain `1 ≤ m ≤ p`. -/
theorem narayanaWalkWeight_of_le {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) (μ ν : ℝ) :
    narayanaWalkWeight p m μ ν =
      ((m : ℝ) / p) * ∑ a ∈ Finset.range (p - m + 1),
        (p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a) := by
  rw [narayanaWalkWeight_def, ite_eq_left ⟨hm, hmp⟩]

/-- At `p = 0`, `narayanaWalkWeight 0 m μ ν = 0`. -/
@[simp, grind =]
theorem narayanaWalkWeight_zero_left (m : ℕ) (μ ν : ℝ) :
    narayanaWalkWeight 0 m μ ν = 0 := by
  rw [narayanaWalkWeight_def, ite_eq_right (by omega)]

/-- At `m = 0`, `narayanaWalkWeight p 0 μ ν = 0`. -/
@[simp, grind =]
theorem narayanaWalkWeight_zero_right (p : ℕ) (μ ν : ℝ) :
    narayanaWalkWeight p 0 μ ν = 0 := by
  rw [narayanaWalkWeight_def, ite_eq_right (by omega)]

/-- `narayanaWalkWeight p m μ ν = 0` whenever `p < m`. -/
theorem narayanaWalkWeight_eq_zero_of_lt {p m : ℕ} (h : p < m) (μ ν : ℝ) :
    narayanaWalkWeight p m μ ν = 0 := by
  rw [narayanaWalkWeight_def, ite_eq_right (by omega)]

/-- Diagonal value `narayanaWalkWeight p p μ ν = 1` for `1 ≤ p`. -/
@[simp]
theorem narayanaWalkWeight_self {p : ℕ} (hp : 1 ≤ p) (μ ν : ℝ) :
    narayanaWalkWeight p p μ ν = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [narayanaWalkWeight_of_le hp le_rfl, Nat.sub_self, zero_add, Finset.sum_range_one]
  simp [div_self hp0]

/-- Parameter symmetry `W_{p, m}(μ, ν) = W_{p, m}(ν, μ)`. -/
theorem narayanaWalkWeight_symm (p m : ℕ) (μ ν : ℝ) :
    narayanaWalkWeight p m μ ν = narayanaWalkWeight p m ν μ := by
  rw [narayanaWalkWeight_def, narayanaWalkWeight_def]
  split_ifs with h
  · congr 1; rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ p - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self ha']; ring
  · rfl

/-- Nonnegativity of `narayanaWalkWeight p m μ ν` for `μ ≥ 0` and `ν ≥ 0`. -/
theorem narayanaWalkWeight_nonneg (p m : ℕ) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    0 ≤ narayanaWalkWeight p m μ ν := by
  rw [narayanaWalkWeight_def]; split_ifs with h
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ by positivity)
  · rfl

private lemma narayanaWalkWeight_pos_of_nonneg_right {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) : 0 < narayanaWalkWeight p m μ ν := by
  rw [narayanaWalkWeight_of_le hm hmp]
  refine mul_pos (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (by omega))) ?_
  refine Finset.sum_pos' (fun a _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le p m))) (pow_pos hμ _)

/-- Strict positivity of `narayanaWalkWeight p m μ ν` for `1 ≤ m ≤ p`, `μ ≥ 0`, `ν ≥ 0`,
provided `m = p` or at least one of `μ`, `ν` is strictly positive. -/
theorem narayanaWalkWeight_pos_of_nonneg {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) {μ ν : ℝ}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hpos : m = p ∨ 0 < μ ∨ 0 < ν) :
    0 < narayanaWalkWeight p m μ ν := by
  rcases hpos with rfl | hμ_pos | hν_pos
  · rw [narayanaWalkWeight_self hm]; exact zero_lt_one
  · exact narayanaWalkWeight_pos_of_nonneg_right hm hmp hμ_pos hν
  · rw [narayanaWalkWeight_symm]; exact narayanaWalkWeight_pos_of_nonneg_right hm hmp hν_pos hμ

/-- Strict positivity of `narayanaWalkWeight p m μ ν` for `1 ≤ m ≤ p`, `μ > 0`, and `ν > 0`. -/
theorem narayanaWalkWeight_pos {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) : 0 < narayanaWalkWeight p m μ ν :=
  narayanaWalkWeight_pos_of_nonneg hm hmp hμ.le hν.le (.inr (.inl hμ))

/-- Small value `W_{1, 1}(μ, ν) = 1`. -/
theorem narayanaWalkWeight_one_one (μ ν : ℝ) : narayanaWalkWeight 1 1 μ ν = 1 :=
  narayanaWalkWeight_self le_rfl μ ν

/-- Small value `W_{2, 1}(μ, ν) = μ + ν`. -/
theorem narayanaWalkWeight_two_one (μ ν : ℝ) : narayanaWalkWeight 2 1 μ ν = μ + ν := by
  rw [narayanaWalkWeight_of_le le_rfl (by omega)]; norm_num [Finset.sum_range_succ]; ring

/-- Small value `W_{2, 2}(μ, ν) = 1`. -/
theorem narayanaWalkWeight_two_two (μ ν : ℝ) : narayanaWalkWeight 2 2 μ ν = 1 :=
  narayanaWalkWeight_self (by omega) μ ν

/-- Specialization at `ν = 0`: `W_{p, m}(μ, 0) = (m / p) * C(p, p - m) * μ^{p - m}`
for `1 ≤ m ≤ p`. -/
theorem narayanaWalkWeight_zero_fourth {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) (μ : ℝ) :
    narayanaWalkWeight p m μ 0 = (m : ℝ) / p * (p.choose (p - m) : ℝ) * μ ^ (p - m) := by
  rw [narayanaWalkWeight_of_le hm hmp, Finset.sum_range_succ']; simp [mul_assoc]

/-- Specialization at `μ = 0`: `W_{p, m}(0, ν) = (m / p) * C(p, p - m) * ν^{p - m}`
for `1 ≤ m ≤ p`. -/
theorem narayanaWalkWeight_zero_third {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) (ν : ℝ) :
    narayanaWalkWeight p m 0 ν = (m : ℝ) / p * (p.choose (p - m) : ℝ) * ν ^ (p - m) := by
  rw [narayanaWalkWeight_symm, narayanaWalkWeight_zero_fourth hm hmp]

/-- Boundary value `W_{p, 1}(μ, 0) = μ^{p - 1}` for `1 ≤ p`. -/
theorem narayanaWalkWeight_one_zero_right {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) :
    narayanaWalkWeight p 1 μ 0 = μ ^ (p - 1) := by
  rw [narayanaWalkWeight_zero_fourth le_rfl hp, Nat.choose_symm hp,
    Nat.choose_one_right, Nat.cast_one]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp0]

/-- Boundary value `W_{p, 1}(0, ν) = ν^{p - 1}` for `1 ≤ p`. -/
theorem narayanaWalkWeight_one_zero_left {p : ℕ} (hp : 1 ≤ p) (ν : ℝ) :
    narayanaWalkWeight p 1 0 ν = ν ^ (p - 1) := by
  rw [narayanaWalkWeight_symm, narayanaWalkWeight_one_zero_right hp]

/-- Degree-`(p - m)` scaling homogeneity `W_{p, m}(c μ, c ν) = c^{p - m} W_{p, m}(μ, ν)`. -/
theorem narayanaWalkWeight_smul (p m : ℕ) (c μ ν : ℝ) :
    narayanaWalkWeight p m (c * μ) (c * ν) = c ^ (p - m) * narayanaWalkWeight p m μ ν := by
  rw [narayanaWalkWeight_def, narayanaWalkWeight_def]
  split_ifs with h
  · rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ p - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [mul_pow, mul_pow]
    have hpow : c ^ a * c ^ (p - m - a) = c ^ (p - m) := by
      rw [← pow_add, Nat.add_sub_of_le ha']
    linear_combination
      ((p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a)) * hpow
  · ring

/-- Vandermonde evaluation at unit parameters:
`W_{p, m}(1, 1) = (m / p) * C(2p, p - m)` for `1 ≤ m ≤ p`. -/
theorem narayanaWalkWeight_unit_eq {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) :
    narayanaWalkWeight p m 1 1 = (m : ℝ) / p * ((2 * p).choose (p - m) : ℝ) := by
  rw [narayanaWalkWeight_of_le hm hmp]; congr 1; simp only [one_pow, mul_one]; norm_cast
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Catalan evaluation at `m = 1`: `W_{p, 1}(1, 1) = catalan p` for `1 ≤ p`. -/
theorem narayanaWalkWeight_one_unit_eq_catalan {p : ℕ} (hp : 1 ≤ p) :
    narayanaWalkWeight p 1 1 1 = (catalan p : ℝ) := by
  rw [narayanaWalkWeight_unit_eq le_rfl hp]
  have hcb : (2 * p).choose (p - 1) = p * catalan p := by
    have h1 := Nat.choose_succ_right_eq (2 * p) (p - 1)
    rw [Nat.sub_add_cancel hp, show 2 * p - (p - 1) = p + 1 by omega] at h1
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) (by linarith)
  have hcb' : ((2 * p).choose (p - 1) : ℝ) = (p : ℝ) * (catalan p : ℝ) := by exact_mod_cast hcb
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcb', Nat.cast_one]; field_simp [hp0]

/-- For `1 ≤ p`, `W_{p, 1}(μ, ν) = ∑_{a=0}^{p-1} N(p, a + 1) ν^a μ^{p - 1 - a}`. -/
theorem narayanaWalkWeight_one_eq_sum_range_narayanaNumber {p : ℕ} (hp : 1 ≤ p) (μ ν : ℝ) :
    narayanaWalkWeight p 1 μ ν =
      ∑ a ∈ Finset.range p,
        (PaperLib.Nat.narayanaNumber p (a + 1) : ℝ) * ν ^ a * μ ^ (p - 1 - a) := by
  rw [narayanaWalkWeight_of_le le_rfl hp, Nat.sub_add_cancel hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hap : a + 1 ≤ p := Finset.mem_range.mp ha
  have hmul : (p : ℝ) * (PaperLib.Nat.narayanaNumber p (a + 1) : ℝ) =
      (p.choose (a + 1) : ℝ) * (p.choose a : ℝ) := by
    have h := PaperLib.Nat.mul_narayanaNumber (n := p) (k := a + 1) (Nat.succ_pos a)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hsymm : p.choose (p - 1 - a) = p.choose (a + 1) := by
    rw [← Nat.choose_symm hap]; congr 1; omega
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoef : ((1 : ℕ) : ℝ) / p * ((p.choose a : ℝ) * (p.choose (p - 1 - a) : ℝ)) =
      (PaperLib.Nat.narayanaNumber p (a + 1) : ℝ) := by
    rw [hsymm, Nat.cast_one]; field_simp [hp0]; linear_combination -hmul
  calc ((1 : ℕ) : ℝ) / p * ((p.choose a : ℝ) * (p.choose (p - 1 - a) : ℝ) * ν ^ a * μ ^ (p - 1 - a))
      = (((1 : ℕ) : ℝ) / p * ((p.choose a : ℝ) * (p.choose (p - 1 - a) : ℝ))) *
          ν ^ a * μ ^ (p - 1 - a) := by ring
    _ = (PaperLib.Nat.narayanaNumber p (a + 1) : ℝ) * ν ^ a * μ ^ (p - 1 - a) := by rw [hcoef]

/-- Homogeneous Narayana polynomial identity: for `1 ≤ p`,
`W_{p, 1}(μ, ν) = ∑_{k=1}^p N(p, k) ν^{k - 1} μ^{p - k}`. -/
theorem narayanaWalkWeight_one_eq_sum_narayanaNumber {p : ℕ} (hp : 1 ≤ p) (μ ν : ℝ) :
    narayanaWalkWeight p 1 μ ν =
      ∑ k ∈ Finset.Icc 1 p,
        (PaperLib.Nat.narayanaNumber p k : ℝ) * ν ^ (k - 1) * μ ^ (p - k) := by
  rw [narayanaWalkWeight_one_eq_sum_range_narayanaNumber hp]
  rw [show Finset.Icc 1 p = (Finset.range p).map ⟨Nat.succ, Nat.succ_injective⟩ by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk1, hkp⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show p - (a + 1) = p - 1 - a by omega]

/-- Bridge to `PaperLib.Polynomial.modNarayanaPoly`: for `1 ≤ p`,
`W_{p, 1}(1, ν) = P_{p - 1}(ν)`. -/
theorem narayanaWalkWeight_one_one_eq_eval_modNarayanaPoly {p : ℕ} (hp : 1 ≤ p) (ν : ℝ) :
    narayanaWalkWeight p 1 1 ν = (PaperLib.Polynomial.modNarayanaPoly (p - 1)).eval ν := by
  rw [narayanaWalkWeight_one_eq_sum_range_narayanaNumber hp,
    PaperLib.Polynomial.modNarayanaPoly_def, Polynomial.eval_finsetSum, Nat.sub_add_cancel hp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]

end NarayanaWalkWeight

section RootedTreeCounts

mutual
  /-- Number of row-rooted planar bipartite tree walks of length `2k` on `(M, N)` vertices. -/
  @[expose] def rowRootedTreeCount (M N : ℕ) : ℕ → ℕ
    | 0 => 1
    | k + 1 => N * ∑ j : Fin (k + 1), colRootedTreeCount M N j * rowRootedTreeCount M N (k - j)
  termination_by k => k
  decreasing_by all_goals have hj := j.isLt; omega

  /-- Number of column-rooted planar bipartite tree walks of length `2k` on `(M, N)` vertices. -/
  @[expose] def colRootedTreeCount (M N : ℕ) : ℕ → ℕ
    | 0 => 1
    | k + 1 => M * ∑ j : Fin (k + 1), rowRootedTreeCount M N j * colRootedTreeCount M N (k - j)
  termination_by k => k
  decreasing_by all_goals have hj := j.isLt; omega
end

/-- Base value `rowRootedTreeCount M N 0 = 1`. -/
@[simp, grind =]
theorem rowRootedTreeCount_zero (M N : ℕ) : rowRootedTreeCount M N 0 = 1 := by
  rw [rowRootedTreeCount]

/-- Base value `colRootedTreeCount M N 0 = 1`. -/
@[simp, grind =]
theorem colRootedTreeCount_zero (M N : ℕ) : colRootedTreeCount M N 0 = 1 := by
  rw [colRootedTreeCount]

/-- First-return recurrence for `rowRootedTreeCount`. -/
theorem rowRootedTreeCount_succ (M N k : ℕ) :
    rowRootedTreeCount M N (k + 1) =
      N * ∑ j ∈ Finset.range (k + 1),
        colRootedTreeCount M N j * rowRootedTreeCount M N (k - j) := by
  rw [rowRootedTreeCount]; congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ colRootedTreeCount M N j * rowRootedTreeCount M N (k - j)) (k + 1)

/-- First-return recurrence for `colRootedTreeCount`. -/
theorem colRootedTreeCount_succ (M N k : ℕ) :
    colRootedTreeCount M N (k + 1) =
      M * ∑ j ∈ Finset.range (k + 1),
        rowRootedTreeCount M N j * colRootedTreeCount M N (k - j) := by
  rw [colRootedTreeCount]; congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ rowRootedTreeCount M N j * colRootedTreeCount M N (k - j)) (k + 1)

private lemma rootedTreeCount_swap_aux (M N k : ℕ) :
    colRootedTreeCount M N k = rowRootedTreeCount N M k ∧
      rowRootedTreeCount M N k = colRootedTreeCount N M k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      constructor
      · rw [colRootedTreeCount_succ, rowRootedTreeCount_succ]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(ih j (by omega)).2, (ih (m - j) (by omega)).1]
      · rw [rowRootedTreeCount_succ, colRootedTreeCount_succ]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(ih j (by omega)).1, (ih (m - j) (by omega)).2]

/-- Symmetry `colRootedTreeCount M N k = rowRootedTreeCount N M k`. -/
theorem colRootedTreeCount_eq_swap (M N k : ℕ) :
    colRootedTreeCount M N k = rowRootedTreeCount N M k :=
  (rootedTreeCount_swap_aux M N k).1

/-- Specialization at `(M, N) = (1, 1)` recovers the Catalan numbers. -/
theorem rowRootedTreeCount_one_one (k : ℕ) : rowRootedTreeCount 1 1 k = catalan k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [rowRootedTreeCount_succ, one_mul, catalan_succ,
        Fin.sum_univ_eq_sum_range (fun j ↦ catalan j * catalan (m - j)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [colRootedTreeCount_eq_swap, ih j (by omega), ih (m - j) (by omega)]

end RootedTreeCounts

section MarchenkoPasturSeries

/-- The Marchenko–Pastur Lagrange-inversion kernel `ϕ_{μ, ν}(h) = (1 + ν h)(1 + μ h)`
in `PowerSeries ℝ`. -/
@[expose] noncomputable def mpPhi (μ ν : ℝ) : PowerSeries ℝ :=
  (1 + ν • PowerSeries.X) * (1 + μ • PowerSeries.X)

/-- Definitional expansion of `ProbabilityTheory.mpPhi`. -/
theorem mpPhi_def (μ ν : ℝ) : mpPhi μ ν = (1 + ν • PowerSeries.X) * (1 + μ • PowerSeries.X) := rfl

/-- The constant coefficient of `mpPhi μ ν` is `1`. -/
@[simp]
theorem constantCoeff_mpPhi (μ ν : ℝ) : PowerSeries.constantCoeff (mpPhi μ ν) = 1 := by
  simp [mpPhi_def, PowerSeries.constantCoeff_smul]

/-- Parameter symmetry `mpPhi μ ν = mpPhi ν μ`. -/
theorem mpPhi_symm (μ ν : ℝ) : mpPhi μ ν = mpPhi ν μ := by rw [mpPhi_def, mpPhi_def, mul_comm]

/-- Expanded quadratic polynomial form `mpPhi μ ν = 1 + (μ + ν) • X + (μ * ν) • X ^ 2`. -/
theorem mpPhi_eq_add (μ ν : ℝ) :
    mpPhi μ ν = 1 + (μ + ν) • PowerSeries.X + (μ * ν) • PowerSeries.X ^ 2 := by
  rw [mpPhi_def]; simp only [PowerSeries.smul_eq_C_mul, map_add, map_mul]; ring

private noncomputable def treeCoeffPair (μ ν : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    (ν * ∑ j : Fin (k + 1), (treeCoeffPair μ ν j).2 * (treeCoeffPair μ ν (k - j)).1,
     μ * ∑ j : Fin (k + 1), (treeCoeffPair μ ν j).1 * (treeCoeffPair μ ν (k - j)).2)
decreasing_by all_goals have hj := j.isLt; omega

/-- Row-rooted planar bipartite tree generating series `G_R(z)` over `ℝ`. -/
noncomputable def rowTreeSeries (μ ν : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (treeCoeffPair μ ν k).1

/-- Column-rooted planar bipartite tree generating series `G_C(z)` over `ℝ`. -/
noncomputable def colTreeSeries (μ ν : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (treeCoeffPair μ ν k).2

/-- The degree-`0` coefficient of `rowTreeSeries μ ν` is `1`. -/
@[simp, grind =]
theorem coeff_zero_rowTreeSeries (μ ν : ℝ) : PowerSeries.coeff 0 (rowTreeSeries μ ν) = 1 := by
  simp [rowTreeSeries, treeCoeffPair]

/-- The constant coefficient of `rowTreeSeries μ ν` is `1`. -/
@[simp, grind =]
theorem constantCoeff_rowTreeSeries (μ ν : ℝ) :
    PowerSeries.constantCoeff (rowTreeSeries μ ν) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_rowTreeSeries]

/-- The degree-`0` coefficient of `colTreeSeries μ ν` is `1`. -/
@[simp, grind =]
theorem coeff_zero_colTreeSeries (μ ν : ℝ) : PowerSeries.coeff 0 (colTreeSeries μ ν) = 1 := by
  simp [colTreeSeries, treeCoeffPair]

/-- The constant coefficient of `colTreeSeries μ ν` is `1`. -/
@[simp, grind =]
theorem constantCoeff_colTreeSeries (μ ν : ℝ) :
    PowerSeries.constantCoeff (colTreeSeries μ ν) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_colTreeSeries]

/-- Coefficient recurrence for `rowTreeSeries μ ν`. -/
theorem coeff_succ_rowTreeSeries (μ ν : ℝ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (rowTreeSeries μ ν) =
      ν * ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j (colTreeSeries μ ν) *
          PowerSeries.coeff (k - j) (rowTreeSeries μ ν) := by
  simp only [rowTreeSeries, colTreeSeries, PowerSeries.coeff_mk]; rw [treeCoeffPair]; dsimp only
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ (treeCoeffPair μ ν j).2 * (treeCoeffPair μ ν (k - j)).1) (k + 1)

/-- Coefficient recurrence for `colTreeSeries μ ν`. -/
theorem coeff_succ_colTreeSeries (μ ν : ℝ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (colTreeSeries μ ν) =
      μ * ∑ j ∈ Finset.range (k + 1),
        PowerSeries.coeff j (rowTreeSeries μ ν) *
          PowerSeries.coeff (k - j) (colTreeSeries μ ν) := by
  simp only [rowTreeSeries, colTreeSeries, PowerSeries.coeff_mk]; rw [treeCoeffPair]; dsimp only
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ (treeCoeffPair μ ν j).1 * (treeCoeffPair μ ν (k - j)).2) (k + 1)

/-- Generating series identity `G_R = 1 + ν z G_R G_C`. -/
theorem rowTreeSeries_eq (μ ν : ℝ) :
    rowTreeSeries μ ν = 1 + ν • (PowerSeries.X * rowTreeSeries μ ν * colTreeSeries μ ν) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_succ_rowTreeSeries, map_add, PowerSeries.coeff_one, ite_eq_right k.succ_ne_zero,
      zero_add, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, PowerSeries.coeff_succ_X_mul,
      mul_comm (rowTreeSeries μ ν), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Generating series identity `G_C = 1 + μ z G_R G_C`. -/
theorem colTreeSeries_eq (μ ν : ℝ) :
    colTreeSeries μ ν = 1 + μ • (PowerSeries.X * rowTreeSeries μ ν * colTreeSeries μ ν) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_succ_colTreeSeries, map_add, PowerSeries.coeff_one, ite_eq_right k.succ_ne_zero,
      zero_add, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma treeCoeffPair_swap (μ ν : ℝ) (k : ℕ) :
    (treeCoeffPair μ ν k).2 = (treeCoeffPair ν μ k).1 ∧
      (treeCoeffPair μ ν k).1 = (treeCoeffPair ν μ k).2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [treeCoeffPair]
    | succ m =>
      constructor
      · simp only [treeCoeffPair]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt; rw [(ih j.val (by omega)).2, (ih (m - j.val) (by omega)).1]
      · simp only [treeCoeffPair]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt; rw [(ih j.val (by omega)).1, (ih (m - j.val) (by omega)).2]

/-- Parameter swap symmetry `colTreeSeries μ ν = rowTreeSeries ν μ`. -/
theorem colTreeSeries_eq_swap (μ ν : ℝ) : colTreeSeries μ ν = rowTreeSeries ν μ := by
  refine PowerSeries.ext fun k ↦ ?_
  simp only [colTreeSeries, rowTreeSeries, PowerSeries.coeff_mk]
  exact (treeCoeffPair_swap μ ν k).1

private lemma treeCoeffPair_natCast (M N k : ℕ) :
    (treeCoeffPair (M : ℝ) (N : ℝ) k).1 = (rowRootedTreeCount M N k : ℝ) ∧
      (treeCoeffPair (M : ℝ) (N : ℝ) k).2 = (colRootedTreeCount M N k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [treeCoeffPair]
    | succ m =>
      constructor
      · rw [rowRootedTreeCount_succ, treeCoeffPair]; push_cast; congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (treeCoeffPair (M : ℝ) (N : ℝ) j).2 *
          (treeCoeffPair (M : ℝ) (N : ℝ) (m - j)).1) (m + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(ih j (by omega)).2, (ih (m - j) (by omega)).1]
      · rw [colRootedTreeCount_succ, treeCoeffPair]; push_cast; congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (treeCoeffPair (M : ℝ) (N : ℝ) j).1 *
          (treeCoeffPair (M : ℝ) (N : ℝ) (m - j)).2) (m + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(ih j (by omega)).1, (ih (m - j) (by omega)).2]

/-- At natural-number parameters `(M, N)`, `rowTreeSeries` has coefficients
`(rowRootedTreeCount M N k : ℝ)`. -/
theorem rowTreeSeries_natCast_eq (M N : ℕ) :
    rowTreeSeries (M : ℝ) (N : ℝ) = PowerSeries.mk fun k ↦ (rowRootedTreeCount M N k : ℝ) := by
  refine PowerSeries.ext fun k ↦ ?_
  simp only [rowTreeSeries, PowerSeries.coeff_mk]; exact (treeCoeffPair_natCast M N k).1

/-- At natural-number parameters `(M, N)`, `colTreeSeries` has coefficients
`(colRootedTreeCount M N k : ℝ)`. -/
theorem colTreeSeries_natCast_eq (M N : ℕ) :
    colTreeSeries (M : ℝ) (N : ℝ) = PowerSeries.mk fun k ↦ (colRootedTreeCount M N k : ℝ) := by
  refine PowerSeries.ext fun k ↦ ?_
  simp only [colTreeSeries, PowerSeries.coeff_mk]; exact (treeCoeffPair_natCast M N k).2

/-- Coefficient formula for `rowTreeSeries (M : ℝ) (N : ℝ)`. -/
@[simp]
theorem coeff_rowTreeSeries_natCast (M N k : ℕ) :
    PowerSeries.coeff k (rowTreeSeries (M : ℝ) (N : ℝ)) = (rowRootedTreeCount M N k : ℝ) := by
  rw [rowTreeSeries_natCast_eq, PowerSeries.coeff_mk]

/-- Coefficient formula for `colTreeSeries (M : ℝ) (N : ℝ)`. -/
@[simp]
theorem coeff_colTreeSeries_natCast (M N k : ℕ) :
    PowerSeries.coeff k (colTreeSeries (M : ℝ) (N : ℝ)) = (colRootedTreeCount M N k : ℝ) := by
  rw [colTreeSeries_natCast_eq, PowerSeries.coeff_mk]

/-- The Marchenko–Pastur Catalan power series `H_{μ, ν}(z) = z G_R(z) G_C(z)` solving
`H = z (1 + ν H) (1 + μ H)`. -/
noncomputable def mpCatalanSeries (μ ν : ℝ) : PowerSeries ℝ :=
  PowerSeries.X * rowTreeSeries μ ν * colTreeSeries μ ν

/-- Definitional factorization `H_{μ, ν}(z) = z G_R(z) G_C(z)`. -/
theorem mpCatalanSeries_def (μ ν : ℝ) :
    mpCatalanSeries μ ν = PowerSeries.X * rowTreeSeries μ ν * colTreeSeries μ ν := by
  rw [mpCatalanSeries]

/-- The constant coefficient of `mpCatalanSeries μ ν` is `0`. -/
@[simp, grind =]
theorem constantCoeff_mpCatalanSeries (μ ν : ℝ) :
    PowerSeries.constantCoeff (mpCatalanSeries μ ν) = 0 := by
  rw [mpCatalanSeries_def, mul_assoc, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The degree-`0` coefficient of `mpCatalanSeries μ ν` is `0`. -/
@[simp]
theorem coeff_zero_mpCatalanSeries (μ ν : ℝ) :
    PowerSeries.coeff 0 (mpCatalanSeries μ ν) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mpCatalanSeries]

/-- The linear coefficient of `mpCatalanSeries μ ν` is `1`. -/
@[simp]
theorem coeff_one_mpCatalanSeries (μ ν : ℝ) :
    PowerSeries.coeff 1 (mpCatalanSeries μ ν) = 1 := by
  rw [mpCatalanSeries_def, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_rowTreeSeries,
    constantCoeff_colTreeSeries, mul_one]

/-- Representation `G_R = 1 + ν • H_{μ, ν}`. -/
theorem rowTreeSeries_eq_one_add_smul (μ ν : ℝ) :
    rowTreeSeries μ ν = 1 + ν • mpCatalanSeries μ ν := by
  rw [rowTreeSeries_eq, mpCatalanSeries_def]

/-- Representation `G_C = 1 + μ • H_{μ, ν}`. -/
theorem colTreeSeries_eq_one_add_smul (μ ν : ℝ) :
    colTreeSeries μ ν = 1 + μ • mpCatalanSeries μ ν := by
  rw [colTreeSeries_eq, mpCatalanSeries_def]

/-- Functional equation `H_{μ, ν} = X * (1 + ν • H_{μ, ν}) * (1 + μ • H_{μ, ν})`. -/
theorem mpCatalanSeries_eq (μ ν : ℝ) :
    mpCatalanSeries μ ν =
      PowerSeries.X * (1 + ν • mpCatalanSeries μ ν) * (1 + μ • mpCatalanSeries μ ν) := by
  conv_lhs =>
    rw [mpCatalanSeries_def, rowTreeSeries_eq_one_add_smul, colTreeSeries_eq_one_add_smul]

/-- Parameter symmetry `H_{μ, ν} = H_{ν, μ}`. -/
theorem mpCatalanSeries_symm (μ ν : ℝ) : mpCatalanSeries μ ν = mpCatalanSeries ν μ := by
  rw [mpCatalanSeries_def, mpCatalanSeries_def, ← colTreeSeries_eq_swap ν μ,
    ← colTreeSeries_eq_swap μ ν]
  ring

/-- Uniqueness of the fixed point solving `H = X * (1 + ν • H) * (1 + μ • H)`. -/
theorem eq_mpCatalanSeries_of_fixed {μ ν : ℝ} {H : PowerSeries ℝ}
    (hH : H = PowerSeries.X * (1 + ν • H) * (1 + μ • H)) : H = mpCatalanSeries μ ν := by
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      conv_lhs => rw [hH]
      simp [mul_assoc]
    | succ k =>
      conv_lhs => rw [hH, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      conv_rhs =>
        rw [mpCatalanSeries_eq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij' := Finset.mem_antidiagonal.mp hij
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul,
        ih ij.1 (by omega), ih ij.2 (by omega)]

/-- Kernel substitution identity `G_R * G_C = ϕ_{μ, ν} ∘ H_{μ, ν}`. -/
theorem rowTreeSeries_mul_colTreeSeries_eq_subst (μ ν : ℝ) :
    rowTreeSeries μ ν * colTreeSeries μ ν = (mpPhi μ ν).subst (mpCatalanSeries μ ν) := by
  have hsub : PowerSeries.HasSubst (mpCatalanSeries μ ν) :=
    .of_constantCoeff_zero' (constantCoeff_mpCatalanSeries μ ν)
  rw [← PowerSeries.coe_substAlgHom hsub, mpPhi_def, map_mul, map_add, map_add, map_one,
    map_smul, map_smul, PowerSeries.substAlgHom_X, ← rowTreeSeries_eq_one_add_smul,
    ← colTreeSeries_eq_one_add_smul]

end MarchenkoPasturSeries

section LagrangeBurmannInversion

private noncomputable def binR (n : ℕ) (r : ℤ) : ℝ :=
  if 0 ≤ r then (n.choose r.toNat : ℝ) else 0

private lemma binR_natCast (n m : ℕ) : binR n (m : ℤ) = (n.choose m : ℝ) := by simp [binR]

private lemma binR_of_neg (n : ℕ) {r : ℤ} (hr : r < 0) : binR n r = 0 := by
  simp [binR, not_le.mpr hr]

private lemma binR_succ (n : ℕ) (r : ℤ) : binR (n + 1) r = binR n r + binR n (r - 1) := by
  rcases lt_or_ge r 0 with h | h
  · rw [binR_of_neg _ h, binR_of_neg _ h, binR_of_neg _ (by omega), add_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases m with
    | zero => simp [binR]
    | succ m =>
      have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hm, binR_natCast, binR_natCast, binR_natCast, Nat.choose_succ_succ', add_comm]
      push_cast; ring

private lemma binR_ratio (n : ℕ) (r : ℤ) :
    (r : ℝ) * binR n r = ((n : ℝ) + 1 - r) * binR n (r - 1) := by
  rcases lt_or_ge r 0 with h | h
  · rw [binR_of_neg _ h, binR_of_neg _ (by omega), mul_zero, mul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases m with
    | zero => simp [binR_of_neg _ (by omega : (-1 : ℤ) < 0)]
    | succ m =>
      have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hm, binR_natCast, binR_natCast]
      rcases le_or_gt m n with hmn | hmn
      · have hch := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n m)
        push_cast [Nat.cast_sub hmn] at hch ⊢; linarith
      · rw [Nat.choose_eq_zero_of_lt hmn, Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma binR_key_identity {p : ℕ} (hp : 1 ≤ p) (k : ℕ) {a b : ℤ}
    (hab : a + b = (p : ℤ) - k) :
    ((k : ℝ) + 1) / ((p : ℝ) + 1) * binR (p + 1) a * binR (p + 1) b =
      (k : ℝ) / p * binR p a * binR p b +
        ((k : ℝ) + 1) / p * binR p (a - 1) * binR p b +
        ((k : ℝ) + 1) / p * binR p a * binR p (b - 1) +
        ((k : ℝ) + 2) / p * binR p (a - 1) * binR p (b - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hR1 := binR_ratio p a
  have hR2 := binR_ratio p b
  have hab' : (k : ℝ) = (p : ℝ) - ((a : ℝ) + b) := by
    have hcast : (a : ℝ) + b = (p : ℝ) - k := by exact_mod_cast hab
    linarith
  rw [binR_succ p a, binR_succ p b, hab']
  field_simp [hp0, hp1]
  linear_combination (binR p b + binR p (b - 1)) * hR1 + (binR p a + binR p (a - 1)) * hR2

private noncomputable def narayanaWeightAux (p m : ℕ) (μ ν : ℝ) : ℝ :=
  if m = 0 then (if p = 0 then 1 else 0) else narayanaWalkWeight p m μ ν

private lemma narayanaWeightAux_eq_sum_binR {p m : ℕ} (hp : 1 ≤ p) (hm : m ≤ p) (μ ν : ℝ) :
    narayanaWeightAux p m μ ν =
      ∑ a ∈ Finset.range (p - m + 1),
        ((m : ℝ) / p * binR p a * binR p (p - m - a)) * ν ^ a * μ ^ (p - m - a) := by
  cases m with
  | zero => simp [narayanaWeightAux, show p ≠ 0 by omega]
  | succ j =>
    rw [narayanaWeightAux, ite_eq_right (Nat.succ_ne_zero j),
      narayanaWalkWeight_of_le (Nat.succ_pos j) hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ p - (j + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsub : ((p : ℤ) - ((j + 1 : ℕ) : ℤ) - (a : ℤ)) = ((p - (j + 1) - a : ℕ) : ℤ) := by
      omega
    rw [hsub, binR_natCast, binR_natCast]; push_cast; ring

private lemma narayanaWeightAux_mul_nu {p k : ℕ} (hp : 1 ≤ p) (hkp : k ≤ p) (μ ν : ℝ) :
    ν * narayanaWeightAux p (k + 1) μ ν =
      ∑ a ∈ Finset.range (p - k + 1),
        (((k : ℝ) + 1) / p * binR p ((a : ℤ) - 1) * binR p ((p - k : ℕ) - a)) *
          ν ^ a * μ ^ (p - k - a) := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · have h0 : narayanaWeightAux k (k + 1) μ ν = 0 := by
      simp [narayanaWeightAux, narayanaWalkWeight_eq_zero_of_lt (Nat.lt_succ_self k)]
    rw [h0, mul_zero, Nat.sub_self, zero_add, Finset.sum_range_one]
    simp [binR_of_neg k (by omega : (-1 : ℤ) < 0)]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p - k ≠ 0)
    have hpk1 : p - (k + 1) = d := by omega
    rw [narayanaWeightAux_eq_sum_binR hp hlt, hpk1, hd, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, binR_of_neg p (by omega : (-1 : ℤ) < 0), mul_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have hsub1 : ((d + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by
      push_cast; ring
    have hsub2 : (p : ℤ) - ((k + 1 : ℕ) : ℤ) - (j : ℤ) = (d : ℤ) - (j : ℤ) := by omega
    rw [hj1, hsub1, hsub2, show d + 1 - (j + 1) = d - j by omega, pow_succ']; push_cast; ring

private lemma narayanaWeightAux_mul_mu {p k : ℕ} (hp : 1 ≤ p) (hkp : k ≤ p) (μ ν : ℝ) :
    μ * narayanaWeightAux p (k + 1) μ ν =
      ∑ a ∈ Finset.range (p - k + 1),
        (((k : ℝ) + 1) / p * binR p a * binR p (((p - k : ℕ) : ℤ) - a - 1)) *
          ν ^ a * μ ^ (p - k - a) := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · have h0 : narayanaWeightAux k (k + 1) μ ν = 0 := by
      simp [narayanaWeightAux, narayanaWalkWeight_eq_zero_of_lt (Nat.lt_succ_self k)]
    rw [h0, mul_zero, Nat.sub_self, zero_add, Finset.sum_range_one]
    simp [binR_of_neg k (by omega : (-1 : ℤ) < 0)]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p - k ≠ 0)
    have hpk1 : p - (k + 1) = d := by omega
    rw [narayanaWeightAux_eq_sum_binR hp hlt, hpk1, hd, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [sub_self, zero_sub, binR_of_neg p (by omega : (-1 : ℤ) < 0), mul_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show ((d + 1 : ℕ) : ℤ) - (a : ℤ) - 1 = (d : ℤ) - (a : ℤ) by push_cast; ring,
      show (p : ℤ) - ((k + 1 : ℕ) : ℤ) - (a : ℤ) = (d : ℤ) - (a : ℤ) by omega,
      show d + 1 - a = (d - a) + 1 by omega, pow_succ']; push_cast; ring

private lemma narayanaWeightAux_mul_mu_nu {p k : ℕ} (hp : 1 ≤ p) (hkp : k ≤ p) (μ ν : ℝ) :
    (μ * ν) * narayanaWeightAux p (k + 2) μ ν =
      ∑ a ∈ Finset.range (p - k + 1),
        (((k : ℝ) + 2) / p * binR p ((a : ℤ) - 1) * binR p (((p - k : ℕ) : ℤ) - a - 1)) *
          ν ^ a * μ ^ (p - k - a) := by
  rcases le_or_gt (p - k) 1 with hd1 | hd2
  · have h0 : narayanaWeightAux p (k + 2) μ ν = 0 := by
      simp [narayanaWeightAux, narayanaWalkWeight_eq_zero_of_lt (by omega : p < k + 2)]
    rw [h0, mul_zero]; symm
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha' : a ≤ p - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rw [Nat.cast_zero, zero_sub, binR_of_neg p (by omega : (-1 : ℤ) < 0)]; simp
    · rw [binR_of_neg p (by omega : ((p - k : ℕ) : ℤ) - (a : ℤ) - 1 < 0)]; simp
  · obtain ⟨d, hd⟩ : ∃ d, p - k = d + 2 := ⟨p - k - 2, by omega⟩
    rw [narayanaWeightAux_eq_sum_binR hp (by omega : k + 2 ≤ p),
      show p - (k + 2) = d by omega, hd, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, sub_self, binR_of_neg p (by omega : (-1 : ℤ) < 0),
      mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
      show ((d + 2 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - 1 = (d : ℤ) - (j : ℤ) by push_cast; ring,
      show (p : ℤ) - ((k + 2 : ℕ) : ℤ) - (j : ℤ) = (d : ℤ) - (j : ℤ) by omega,
      show d + 2 - (j + 1) = (d - j) + 1 by omega, pow_succ', pow_succ']; push_cast; ring

private lemma narayanaWeightAux_succ_succ (p k : ℕ) (μ ν : ℝ) :
    narayanaWeightAux (p + 1) (k + 1) μ ν =
      narayanaWeightAux p k μ ν + (μ + ν) * narayanaWeightAux p (k + 1) μ ν +
        (μ * ν) * narayanaWeightAux p (k + 2) μ ν := by
  cases p with
  | zero =>
    cases k with
    | zero => simp [narayanaWeightAux]
    | succ k =>
      simp [narayanaWeightAux, narayanaWalkWeight_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ m =>
    set p := m + 1
    have hp : 1 ≤ p := Nat.succ_pos m
    rcases lt_or_ge p k with hpk | hkp
    · simp [narayanaWeightAux, show k ≠ 0 by omega,
        narayanaWalkWeight_eq_zero_of_lt (by omega : p + 1 < k + 1),
        narayanaWalkWeight_eq_zero_of_lt hpk,
        narayanaWalkWeight_eq_zero_of_lt (by omega : p < k + 1),
        narayanaWalkWeight_eq_zero_of_lt (by omega : p < k + 2)]
    · rw [show (μ + ν) * narayanaWeightAux p (k + 1) μ ν =
          μ * narayanaWeightAux p (k + 1) μ ν + ν * narayanaWeightAux p (k + 1) μ ν by ring]
      rw [narayanaWeightAux_eq_sum_binR (by omega : 1 ≤ p + 1) (by omega : k + 1 ≤ p + 1),
        show p + 1 - (k + 1) = p - k by omega, narayanaWeightAux_eq_sum_binR hp hkp,
        narayanaWeightAux_mul_nu hp hkp, narayanaWeightAux_mul_mu hp hkp,
        narayanaWeightAux_mul_mu_nu hp hkp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' : a ≤ p - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hkey := binR_key_identity hp k (a := (a : ℤ)) (b := ((p - k : ℕ) : ℤ) - a) (by omega)
      rw [show ((p + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - (a : ℤ) = ((p - k : ℕ) : ℤ) - a by omega,
        show ((p : ℤ) - (k : ℤ) - (a : ℤ)) = ((p - k : ℕ) : ℤ) - a by omega]
      push_cast; linear_combination (ν ^ a * μ ^ (p - k - a)) * hkey

private lemma coeff_succ_mpCatalanSeries_pow_succ (k p : ℕ) (μ ν : ℝ) :
    PowerSeries.coeff (p + 1) (mpCatalanSeries μ ν ^ (k + 1)) =
      PowerSeries.coeff p (mpCatalanSeries μ ν ^ k) +
        (μ + ν) * PowerSeries.coeff p (mpCatalanSeries μ ν ^ (k + 1)) +
        (μ * ν) * PowerSeries.coeff p (mpCatalanSeries μ ν ^ (k + 2)) := by
  have hH : mpCatalanSeries μ ν ^ (k + 1) =
      PowerSeries.X * (mpCatalanSeries μ ν ^ k +
        (μ + ν) • mpCatalanSeries μ ν ^ (k + 1) +
        (μ * ν) • mpCatalanSeries μ ν ^ (k + 2)) := by
    calc mpCatalanSeries μ ν ^ (k + 1)
        = mpCatalanSeries μ ν * mpCatalanSeries μ ν ^ k := pow_succ' _ _
      _ = (PowerSeries.X * (1 + ν • mpCatalanSeries μ ν) * (1 + μ • mpCatalanSeries μ ν)) *
            mpCatalanSeries μ ν ^ k := by rw [← mpCatalanSeries_eq]
      _ = _ := by simp only [PowerSeries.smul_eq_C_mul, map_add, map_mul]; ring
  conv_lhs => rw [hH]
  simp only [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_smul, smul_eq_mul]

private lemma coeff_mpCatalanSeries_pow_aux (p m : ℕ) (μ ν : ℝ) :
    PowerSeries.coeff p (mpCatalanSeries μ ν ^ m) = narayanaWeightAux p m μ ν := by
  induction p generalizing m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_mpCatalanSeries]
    cases m <;> simp [narayanaWeightAux]
  | succ p ih =>
    cases m with
    | zero => simp [narayanaWeightAux, PowerSeries.coeff_one]
    | succ k =>
      rw [coeff_succ_mpCatalanSeries_pow_succ, ih k, ih (k + 1), ih (k + 2),
        narayanaWeightAux_succ_succ]

/-- **Lagrange–Bürmann evaluation for `mpCatalanSeries`**: for all `p, m : ℕ` with `1 ≤ m`,
`[z^p] H_{μ, ν}(z)^m = W_{p, m}(μ, ν)`. -/
theorem coeff_mpCatalanSeries_pow (p m : ℕ) (hm : 1 ≤ m) (μ ν : ℝ) :
    PowerSeries.coeff p (mpCatalanSeries μ ν ^ m) = narayanaWalkWeight p m μ ν := by
  rw [coeff_mpCatalanSeries_pow_aux, narayanaWeightAux, ite_eq_right (by omega)]

end LagrangeBurmannInversion

section PlanarTreeEnumeration

/-- Coefficient of `(G_R * G_C)^r` at `z^n` equals `W_{n + r, r}(μ, ν)` for `1 ≤ r`. -/
theorem coeff_pow_rowTreeSeries_mul_colTreeSeries (n r : ℕ) (hr : 1 ≤ r) (μ ν : ℝ) :
    PowerSeries.coeff n ((rowTreeSeries μ ν * colTreeSeries μ ν) ^ r) =
      narayanaWalkWeight (n + r) r μ ν := by
  have hpow : PowerSeries.X ^ r * (rowTreeSeries μ ν * colTreeSeries μ ν) ^ r =
      mpCatalanSeries μ ν ^ r := by
    rw [mpCatalanSeries_def, mul_assoc, ← mul_pow]
  rw [← coeff_mpCatalanSeries_pow (n + r) r hr μ ν, ← hpow, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left r n), Nat.add_sub_cancel]

/-- Coefficient of `(G_R * G_C)^r` at `z^{p - r}` equals `W_{p, r}(μ, ν)` for `1 ≤ r ≤ p`. -/
theorem coeff_sub_pow_rowTreeSeries_mul_colTreeSeries {p r : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (μ ν : ℝ) :
    PowerSeries.coeff (p - r) ((rowTreeSeries μ ν * colTreeSeries μ ν) ^ r) =
      narayanaWalkWeight p r μ ν := by
  have h := coeff_pow_rowTreeSeries_mul_colTreeSeries (p - r) r hr μ ν
  rwa [Nat.sub_add_cancel hrp] at h

private lemma coeff_pow_rowTreeSeries_natCast (M N k r : ℕ) :
    PowerSeries.coeff k (rowTreeSeries (M : ℝ) (N : ℝ) ^ r) =
      ((∑ a ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) k,
          ∏ i : Fin r, rowRootedTreeCount M N (a i) : ℕ) : ℝ) := by
  conv_lhs => rw [← Finset.card_fin r, ← Finset.prod_const, PowerSeries.coeff_prod]
  simp only [Nat.cast_sum, Nat.cast_prod, coeff_rowTreeSeries_natCast]

private lemma coeff_pow_colTreeSeries_natCast (M N k r : ℕ) :
    PowerSeries.coeff k (colTreeSeries (M : ℝ) (N : ℝ) ^ r) =
      ((∑ b ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) k,
          ∏ i : Fin r, colRootedTreeCount M N (b i) : ℕ) : ℝ) := by
  conv_lhs => rw [← Finset.card_fin r, ← Finset.prod_const, PowerSeries.coeff_prod]
  simp only [Nat.cast_sum, Nat.cast_prod, coeff_colTreeSeries_natCast]

/-- Explicit antidiagonal count of `r` row-rooted and `r` column-rooted planar trees
for `[z^n] (G_R(z) G_C(z))^r` at natural-number parameters `(M, N)`. -/
theorem coeff_pow_rowTreeSeries_mul_colTreeSeries_natCast (M N n r : ℕ) :
    PowerSeries.coeff n
        ((rowTreeSeries (M : ℝ) (N : ℝ) * colTreeSeries (M : ℝ) (N : ℝ)) ^ r) =
      ((∑ kl ∈ Finset.antidiagonal n,
          (∑ a ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) kl.1,
            ∏ i : Fin r, rowRootedTreeCount M N (a i)) *
          (∑ b ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) kl.2,
            ∏ i : Fin r, colRootedTreeCount M N (b i)) : ℕ) : ℝ) := by
  rw [mul_pow, PowerSeries.coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [coeff_pow_rowTreeSeries_natCast, coeff_pow_colTreeSeries_natCast, Nat.cast_mul]

/-- Antidiagonal tree-tuple sum formula for `W_{p, r}(M, N)` (`1 ≤ r ≤ p`). -/
theorem sum_antidiagonal_rootedTreeCount_eq_narayanaWalkWeight {M N p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    ((∑ kl ∈ Finset.antidiagonal (p - r),
        (∑ a ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) kl.1,
          ∏ i : Fin r, rowRootedTreeCount M N (a i)) *
        (∑ b ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) kl.2,
          ∏ i : Fin r, colRootedTreeCount M N (b i)) : ℕ) : ℝ) =
      narayanaWalkWeight p r (M : ℝ) (N : ℝ) := by
  rw [← coeff_pow_rowTreeSeries_mul_colTreeSeries_natCast,
    coeff_sub_pow_rowTreeSeries_mul_colTreeSeries hr hrp]

/-- `Finset.finsuppAntidiag` tree-tuple sum formula over `Fin r ⊕ Fin r` for
`W_{p, r}(M, N)` (`1 ≤ r ≤ p`). -/
theorem sum_finsuppAntidiag_rootedTreeCount_eq_narayanaWalkWeight {M N p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    ((∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r ⊕ Fin r)) (p - r),
        (∏ i : Fin r, rowRootedTreeCount M N (l (.inl i))) *
          (∏ i : Fin r, colRootedTreeCount M N (l (.inr i))) : ℕ) : ℝ) =
      narayanaWalkWeight p r (M : ℝ) (N : ℝ) := by
  let f : Fin r ⊕ Fin r → PowerSeries ℝ :=
    Sum.elim (fun _ ↦ rowTreeSeries (M : ℝ) (N : ℝ)) (fun _ ↦ colTreeSeries (M : ℝ) (N : ℝ))
  have hprod : ∏ x ∈ (Finset.univ : Finset (Fin r ⊕ Fin r)), f x =
      (rowTreeSeries (M : ℝ) (N : ℝ) * colTreeSeries (M : ℝ) (N : ℝ)) ^ r := by
    rw [Fintype.prod_sum_type]; simp [f, mul_pow]
  have hcoeff := PowerSeries.coeff_prod f (p - r) (Finset.univ : Finset (Fin r ⊕ Fin r))
  rw [hprod, coeff_sub_pow_rowTreeSeries_mul_colTreeSeries hr hrp] at hcoeff
  rw [hcoeff, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.prod_sum_type, Nat.cast_mul]; simp [f]

/-- `Finset.piAntidiag` tree-tuple sum formula over `Fin r ⊕ Fin r` for
`W_{p, r}(M, N)` (`1 ≤ r ≤ p`). -/
theorem sum_piAntidiag_rootedTreeCount_eq_narayanaWalkWeight {M N p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    ((∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r ⊕ Fin r)) (p - r),
        (∏ i : Fin r, rowRootedTreeCount M N (l (.inl i))) *
          (∏ i : Fin r, colRootedTreeCount M N (l (.inr i))) : ℕ) : ℝ) =
      narayanaWalkWeight p r (M : ℝ) (N : ℝ) := by
  rw [← sum_finsuppAntidiag_rootedTreeCount_eq_narayanaWalkWeight (M := M) hr hrp]
  congr 1
  refine Finset.sum_bij' (fun l _ ↦ Finsupp.equivFunOnFinite.symm l)
    (fun l _ ↦ Finsupp.equivFunOnFinite l) ?_ ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_piAntidiag] at hl; rw [Finset.mem_finsuppAntidiag]
    exact ⟨by simpa using hl.1, Finset.subset_univ _⟩
  · intro l hl; rw [Finset.mem_finsuppAntidiag] at hl; rw [Finset.mem_piAntidiag]
    exact ⟨by simpa using hl.1, fun _ _ ↦ Finset.mem_univ _⟩
  · intro l _; simp
  · intro l _; simp
  · intro l _; simp

/-- Filtered bounded-tuple tree count formula for `W_{p, r}(M, N)` (`1 ≤ r ≤ p`). -/
theorem sum_filter_rootedTreeCount_eq_narayanaWalkWeight {M N p r : ℕ}
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    ((∑ ab ∈ Finset.univ.filter (fun ab :
          (Fin r → Fin (p - r + 1)) × (Fin r → Fin (p - r + 1)) ↦
          ∑ i : Fin r, (ab.1 i).val + ∑ i : Fin r, (ab.2 i).val = p - r),
        (∏ i : Fin r, rowRootedTreeCount M N (ab.1 i).val) *
          (∏ i : Fin r, colRootedTreeCount M N (ab.2 i).val) : ℕ) : ℝ) =
      narayanaWalkWeight p r (M : ℝ) (N : ℝ) := by
  rw [← sum_piAntidiag_rootedTreeCount_eq_narayanaWalkWeight (M := M) hr hrp]
  congr 1
  refine Finset.sum_bij'
    (fun ab _ ↦ Sum.elim (fun i ↦ (ab.1 i).val) (fun i ↦ (ab.2 i).val))
    (fun l hl ↦
      (fun i ↦ ⟨l (.inl i), Nat.lt_succ_of_le <| by
          have hsum := (Finset.mem_piAntidiag.mp hl).1; rw [Fintype.sum_sum_type] at hsum
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (le_trans (Nat.le_add_right _ _) hsum.le)⟩,
       fun i ↦ ⟨l (.inr i), Nat.lt_succ_of_le <| by
          have hsum := (Finset.mem_piAntidiag.mp hl).1; rw [Fintype.sum_sum_type] at hsum
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (le_trans (Nat.le_add_left _ _) hsum.le)⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro ab hab; rw [Finset.mem_filter] at hab; rw [Finset.mem_piAntidiag]
    exact ⟨by simpa [Fintype.sum_sum_type] using hab.2, fun _ _ ↦ Finset.mem_univ _⟩
  · intro l hl; rw [Finset.mem_piAntidiag] at hl; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [Fintype.sum_sum_type] using hl.1⟩
  · intro ab _; ext i <;> rfl
  · intro l _; funext x; cases x <;> rfl
  · intro ab _; rfl

/-- Tree-pair sum formula at `r = 1`:
`∑_{j=0}^{p-1} T_R(M, N, j) * T_C(M, N, p - 1 - j) = W_{p, 1}(M, N)` for `1 ≤ p`. -/
theorem sum_range_rootedTreeCount_one_eq_narayanaWalkWeight {M N p : ℕ} (hp : 1 ≤ p) :
    ((∑ j ∈ Finset.range p,
        rowRootedTreeCount M N j * colRootedTreeCount M N (p - 1 - j) : ℕ) : ℝ) =
      narayanaWalkWeight p 1 (M : ℝ) (N : ℝ) := by
  have h := coeff_sub_pow_rowTreeSeries_mul_colTreeSeries (p := p) (r := 1) le_rfl hp
    (M : ℝ) (N : ℝ)
  rw [pow_one, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (rowTreeSeries (M : ℝ) (N : ℝ)) *
        PowerSeries.coeff j (colTreeSeries (M : ℝ) (N : ℝ))),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hp] at h
  simp only [coeff_rowTreeSeries_natCast, coeff_colTreeSeries_natCast] at h; norm_cast at h
end PlanarTreeEnumeration
end ProbabilityTheory
