module

public import PaperLib.Analysis.NonlinearParabolicRegularity.QSeeleyExtension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Lagrange

/-!
# Infinite-Order Seeley Moment Weights and Hyperplane `C^∞` Extension

Constructs the infinite-order Seeley moment sequence `seeleyInfWeight : ℕ → ℝ` satisfying
`∑' k, seeleyInfWeight k * (-2 ^ k) ^ m = 1` for every `m : ℕ` with rapid decay
`∑' k, |seeleyInfWeight k| * (2 ^ k) ^ m < ∞`, and establishes a general `C^∞` hyperplane
extension theorem (`seeleyInf_halfSpace_extension`) on any normed space.

## Main declarations

* Infinite-order Seeley moment weights: `seeleyInfWeight`, `seeleyInfWeight_pos_mul_neg_one_pow`,
  `seeleyInfWeight_ne_zero`, `summable_abs_seeleyInfWeight_mul_pow`,
  `summable_seeleyInfWeight_mul_pow`, `tsum_seeleyInfWeight_mul_pow`,
  `summable_abs_seeleyInfWeight`, `tsum_seeleyInfWeight`.
* General hyperplane scaling and `C^∞` extension: `hyperplaneScale`, `hyperplaneScaleEquiv`,
  `seeleyInfExtend`, `seeleyInfDerivExtend`, `seeleyInf_halfSpace_extension`.

## Source correspondence

* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### Section 1: Infinite-order Seeley moment weights -/

section SeeleyInfWeights

private theorem one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hfs (hfa.trans hga)

private theorem prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (h1 i (hst hi))
  have hsd : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real fun i hi ↦ h1 i (Finset.mem_sdiff.mp hi).1
  nlinarith

private def seeleyInfApprox (N k : ℕ) : ℝ :=
  if k ≤ N then
    ∏ j ∈ (Finset.range (N + 1)).erase k, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)
  else 0

private def seeleyInfHead (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

private def seeleyInfTail (k N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ioc k N, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

private theorem seeleyInfApprox_eq_head_mul_tail {k N : ℕ} (hk : k ≤ N) :
    seeleyInfApprox N k = seeleyInfHead k * seeleyInfTail k N := by
  simp only [seeleyInfApprox, hk, ↓reduceIte, seeleyInfHead, seeleyInfTail]
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ioc] at hj2
    omega
  have hunion : (Finset.range (N + 1)).erase k = Finset.range k ∪ Finset.Ioc k N := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hunion, Finset.prod_union hdisj]

private theorem seeleyInfApprox_moment_sum {N m : ℕ} (hm : m ≤ N) :
    ∑ k ∈ Finset.range (N + 1), seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m = 1 := by
  let s : Finset ℕ := Finset.range (N + 1)
  let v : ℕ → ℝ := fun j ↦ -((2 : ℝ) ^ j)
  have hvs : Set.InjOn v s := fun a _ b _ hab ↦
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (by dsimp [v] at hab; linarith)
  have hdeg : (Polynomial.X ^ m : Polynomial ℝ).degree < s.card := by
    rw [Polynomial.degree_X_pow, Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hm
  have heval := congrArg (Polynomial.evalRingHom (1 : ℝ))
    (Lagrange.eq_interpolate (s := s) (v := v) hvs hdeg)
  rw [Lagrange.interpolate_eq_sum, map_sum] at heval
  have hlhs : Polynomial.evalRingHom (1 : ℝ) (Polynomial.X ^ m) = 1 := by simp
  rw [hlhs] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [seeleyInfApprox, hkN, ↓reduceIte, Finset.prod_div_distrib,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, v]
  have hnum : ∏ j ∈ s.erase k, (1 + (2 : ℝ) ^ j) = ∏ j ∈ s.erase k, (1 - -((2 : ℝ) ^ j)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hden : ∏ j ∈ s.erase k, ((2 : ℝ) ^ j - (2 : ℝ) ^ k) =
      ∏ j ∈ s.erase k, (-((2 : ℝ) ^ k) - -((2 : ℝ) ^ j)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hnum, hden]; ring

private theorem seeleyInfTail_factor_ge_one {k j : ℕ} (hkj : k < j) :
    1 ≤ (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) := by
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hkj
  rw [le_div_iff₀ (sub_pos.mpr hpow)]
  linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]

private theorem seeleyInfTail_factor_le_exp {k j : ℕ} (hkj : k < j) :
    (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
      Real.exp (4 * ((1 / 2 : ℝ) ^ (j - k))) := by
  have hsub : 0 < (2 : ℝ) ^ j - (2 : ℝ) ^ k :=
    sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) hkj)
  have hsplit : (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) =
      1 + (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) := by
    field_simp [hsub.ne']; ring
  have hhalf : (2 : ℝ) ^ j / 2 ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ k := by
    have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
    rw [pow_succ] at hle; linarith
  have hnum : 1 + (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have hfrac : (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
      4 * ((1 / 2 : ℝ) ^ (j - k)) := by
    refine (div_le_div₀ (by positivity) hnum (by positivity) hhalf).trans_eq ?_
    conv_lhs => rw [(Nat.sub_add_cancel hkj.le).symm, pow_add]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2jk : (2 : ℝ) ^ (j - k) ≠ 0 := by positivity
    rw [one_div_pow]; field_simp [h2k, h2jk]; ring
  rw [hsplit]
  linarith [Real.add_one_le_exp (4 * ((1 / 2 : ℝ) ^ (j - k)))]

private theorem seeleyInfTail_ge_one (k N : ℕ) : 1 ≤ seeleyInfTail k N :=
  one_le_prod_real fun _ hj ↦ seeleyInfTail_factor_ge_one (Finset.mem_Ioc.mp hj).1

private theorem seeleyInfTail_mono (k : ℕ) : Monotone (seeleyInfTail k) := fun _ _ hNM ↦
  prod_le_prod_of_subset_one_le (Finset.Ioc_subset_Ioc_right hNM) fun _ hj ↦
    seeleyInfTail_factor_ge_one (Finset.mem_Ioc.mp hj).1

private theorem seeleyInfTail_le_exp_four (k N : ℕ) : seeleyInfTail k N ≤ Real.exp 4 := by
  have hprod : seeleyInfTail k N ≤
      ∏ j ∈ Finset.Ioc k N, Real.exp (4 * ((1 / 2 : ℝ) ^ (j - k))) :=
    prod_le_prod_nonneg
      (fun _ hj ↦ zero_le_one.trans (seeleyInfTail_factor_ge_one (Finset.mem_Ioc.mp hj).1))
      (fun _ hj ↦ seeleyInfTail_factor_le_exp (Finset.mem_Ioc.mp hj).1)
  refine hprod.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Ioc k N, (1 / 2 : ℝ) ^ (j - k) ≤ 1 := by
    have hgeom : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := by
      have h1 : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r =
          2 * (1 - (1 / 2 : ℝ) ^ (N - k)) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      have h2 : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ (r + 1) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']
      rw [h2, h1]; linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - k))]
    refine le_trans (le_of_eq ?_) hgeom
    refine Finset.sum_bij (fun j _ ↦ j - k - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Ioc] at hj1 hj2; omega
    · intro r hr; rw [Finset.mem_range] at hr
      refine ⟨k + r + 1, ?_, by omega⟩; rw [Finset.mem_Ioc]; omega
    · intro j hj; rw [Finset.mem_Ioc] at hj; congr 1; omega
  linarith

/-- Infinite-order Seeley reflection weight at node `-2 ^ k`, obtained as the limit of the
Lagrange interpolation weights at `-2 ^ 0, -2 ^ 1, ..., -2 ^ N` evaluated at `1`. -/
def seeleyInfWeight (k : ℕ) : ℝ :=
  seeleyInfHead k * ⨆ N, seeleyInfTail k N

private theorem tendsto_seeleyInfApprox (k : ℕ) :
    Tendsto (fun N ↦ seeleyInfApprox N k) atTop (𝓝 (seeleyInfWeight k)) := by
  have hbdd : BddAbove (Set.range (seeleyInfTail k)) :=
    ⟨Real.exp 4, by rintro _ ⟨N, rfl⟩; exact seeleyInfTail_le_exp_four k N⟩
  have hmul := (tendsto_atTop_ciSup (seeleyInfTail_mono k) hbdd).const_mul (seeleyInfHead k)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (seeleyInfApprox_eq_head_mul_tail hN).symm

/-- The `k`-th Seeley weight has strict sign `(-1) ^ k`. -/
theorem seeleyInfWeight_pos_mul_neg_one_pow (k : ℕ) :
    0 < (-1 : ℝ) ^ k * seeleyInfWeight k := by
  have hbdd : BddAbove (Set.range (seeleyInfTail k)) :=
    ⟨Real.exp 4, by rintro _ ⟨N, rfl⟩; exact seeleyInfTail_le_exp_four k N⟩
  have htail_pos : 0 < ⨆ N, seeleyInfTail k N :=
    lt_of_lt_of_le zero_lt_one ((seeleyInfTail_ge_one k k).trans (le_ciSup hbdd k))
  have hhead_pos : 0 < (-1 : ℝ) ^ k * seeleyInfHead k := by
    simp only [seeleyInfHead]
    have hpow : (-1 : ℝ) ^ k = ∏ _ ∈ Finset.range k, (-1 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hpowlt : (2 : ℝ) ^ j < (2 : ℝ) ^ k :=
      pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.mp hj)
    have heq : (-1 : ℝ) * ((1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)) =
        (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ k - (2 : ℝ) ^ j) := by
      field_simp [(sub_ne_zero.mpr hpowlt.ne), (sub_ne_zero.mpr hpowlt.ne')]; ring
    rw [heq]
    exact div_pos (by positivity) (sub_pos.mpr hpowlt)
  simpa only [seeleyInfWeight, mul_assoc] using mul_pos hhead_pos htail_pos

/-- Every infinite-order Seeley weight `seeleyInfWeight k` is nonzero. -/
theorem seeleyInfWeight_ne_zero (k : ℕ) : seeleyInfWeight k ≠ 0 := fun h0 ↦ by
  have hpos := seeleyInfWeight_pos_mul_neg_one_pow k
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem abs_seeleyInfHead_le (k : ℕ) :
    |seeleyInfHead k| ≤
      (2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1)) := by
  simp only [seeleyInfHead]
  rw [Finset.abs_prod]
  have hprod : ∏ j ∈ Finset.range k, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤
      ∏ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ (k - 1)) := by
    refine prod_le_prod_nonneg (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
    have hjk := Finset.mem_range.mp hj
    have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ k := pow_lt_pow_right₀ (by norm_num) hjk
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ j),
      abs_of_neg (sub_neg.mpr hpow), neg_sub]
    have hnum : 1 + (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    have hden : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ j := by
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt hjk)
      conv_rhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ k)).symm, pow_succ]
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hprod.trans_eq ?_
  rw [Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_range, ← pow_mul, mul_comm (k - 1) k]

private theorem sum_range_succ_mul_two (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem abs_seeleyInfApprox_mul_pow_le_half_pow {m k : ℕ} (hk : 2 * m + 5 ≤ k) (N : ℕ) :
    |seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m| ≤ Real.exp 4 * (1 / 2 : ℝ) ^ k := by
  by_cases hkN : k ≤ N
  · rw [seeleyInfApprox_eq_head_mul_tail hkN, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      abs_of_pos (zero_lt_one.trans_le (seeleyInfTail_ge_one k N))]
    have h1 : |seeleyInfHead k| * seeleyInfTail k N * ((2 : ℝ) ^ k) ^ m ≤
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
          Real.exp 4 * ((2 : ℝ) ^ k) ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (abs_seeleyInfHead_le k) (seeleyInfTail_le_exp_four k N)
          (zero_le_one.trans (seeleyInfTail_ge_one k N)) (by positivity))
        (by positivity)
    refine h1.trans ?_
    have hexp_le : (∑ j ∈ Finset.range k, (j + 1)) + k * m + k ≤ k * (k - 1) := by
      have h2 := sum_range_succ_mul_two k
      have hmul : 2 * ((∑ j ∈ Finset.range k, (j + 1)) + k * m + k) ≤ 2 * (k * (k - 1)) := by
        rw [mul_add, mul_add, h2]
        have hkm : k * (k - 1) + k = k * k := by
          cases k with
          | zero => omega
          | succ r => simp [Nat.mul_succ]
        nlinarith
      omega
    have hdiv : ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
        ((2 : ℝ) ^ k) ^ m ≤ (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, div_mul_eq_mul_div, ← pow_add, one_div_pow,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp_le
    calc ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
            Real.exp 4 * ((2 : ℝ) ^ k) ^ m
        = Real.exp 4 * (((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
            ((2 : ℝ) ^ k) ^ m) := by ring
      _ ≤ Real.exp 4 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos 4).le
  · simp only [seeleyInfApprox, hkN, ↓reduceIte, zero_mul, abs_zero]
    positivity

private def seeleyInfMajorant (m k : ℕ) : ℝ :=
  if k < 2 * m + 5 then |seeleyInfHead k| * Real.exp 4 * ((2 : ℝ) ^ k) ^ m
  else Real.exp 4 * (1 / 2 : ℝ) ^ k

private theorem summable_seeleyInfMajorant (m : ℕ) : Summable (seeleyInfMajorant m) := by
  have hgeom : Summable (fun k : ℕ ↦ Real.exp 4 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine (summable_congr_cofinite ?_).mpr hgeom
  refine Filter.eventually_cofinite.mpr ((Set.finite_lt_nat (2 * m + 5)).subset fun k hk ↦ ?_)
  by_contra hlt
  have hlt' : ¬ k < 2 * m + 5 := hlt
  exact hk (by simp [seeleyInfMajorant, hlt'])

private theorem abs_seeleyInfApprox_mul_pow_le_majorant (m N k : ℕ) :
    |seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m| ≤ seeleyInfMajorant m k := by
  by_cases hlt : k < 2 * m + 5
  · simp only [seeleyInfMajorant, hlt, ↓reduceIte]
    by_cases hkN : k ≤ N
    · rw [seeleyInfApprox_eq_head_mul_tail hkN, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
        abs_of_pos (zero_lt_one.trans_le (seeleyInfTail_ge_one k N))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (seeleyInfTail_le_exp_four k N) (abs_nonneg _)) (by positivity)
    · simp only [seeleyInfApprox, hkN, ↓reduceIte, zero_mul, abs_zero]; positivity
  · simp only [seeleyInfMajorant, hlt, ↓reduceIte]
    exact abs_seeleyInfApprox_mul_pow_le_half_pow (by omega) N

/-- Rapid decay of the infinite-order Seeley weights: `∑' k, |seeleyInfWeight k| * (2 ^ k) ^ m`
converges for every moment order `m : ℕ`. -/
theorem summable_abs_seeleyInfWeight_mul_pow (m : ℕ) :
    Summable (fun k : ℕ ↦ |seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ m) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_seeleyInfMajorant m)
  have ht : Tendsto (fun N ↦ |seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m|) atTop
      (𝓝 (|seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ m|)) :=
    ((tendsto_seeleyInfApprox k).mul_const _).abs
  have hle := le_of_tendsto ht
    (Eventually.of_forall fun N ↦ abs_seeleyInfApprox_mul_pow_le_majorant m N k)
  simpa only [abs_mul, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    using hle

/-- The signed moment series `k ↦ seeleyInfWeight k * (-(2 ^ k)) ^ m` is summable for every
`m : ℕ`. -/
theorem summable_seeleyInfWeight_mul_pow (m : ℕ) :
    Summable (fun k : ℕ ↦ seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ m) := by
  refine Summable.of_norm_bounded (summable_abs_seeleyInfWeight_mul_pow m) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]

/-- **Seeley infinite-order moment identity**: for every `m : ℕ`,
`∑' k, seeleyInfWeight k * (-(2 ^ k)) ^ m = 1`. -/
theorem tsum_seeleyInfWeight_mul_pow (m : ℕ) :
    ∑' k : ℕ, seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ m = 1 := by
  have ht : Tendsto (fun N ↦ ∑' k : ℕ, seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m) atTop
      (𝓝 (∑' k : ℕ, seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ m)) :=
    tendsto_tsum_of_dominated_convergence (summable_seeleyInfMajorant m)
      (fun k ↦ (tendsto_seeleyInfApprox k).mul_const _)
      (Eventually.of_forall fun N k ↦ by
        simpa only [Real.norm_eq_abs] using abs_seeleyInfApprox_mul_pow_le_majorant m N k)
  have hev : (fun N ↦ ∑' k : ℕ, seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop m] with N hN
    have hfin : ∑' k : ℕ, seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m =
        ∑ k ∈ Finset.range (N + 1), seeleyInfApprox N k * (-((2 : ℝ) ^ k)) ^ m :=
      tsum_eq_sum fun k hk ↦ by
        have hkN : ¬ k ≤ N := by rw [Finset.mem_range] at hk; omega
        simp [seeleyInfApprox, hkN]
    rw [hfin, seeleyInfApprox_moment_sum hN]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

/-- Absolute summability of the Seeley weights `seeleyInfWeight`. -/
theorem summable_abs_seeleyInfWeight :
    Summable (fun k : ℕ ↦ |seeleyInfWeight k|) := by
  simpa using summable_abs_seeleyInfWeight_mul_pow 0

/-- The infinite-order Seeley weights sum to `1`. -/
theorem tsum_seeleyInfWeight : ∑' k : ℕ, seeleyInfWeight k = 1 := by
  simpa using tsum_seeleyInfWeight_mul_pow 0

end SeeleyInfWeights

/-! ### Section 2: General hyperplane scaling and `C^∞` Seeley extension -/

section HyperplaneSeeley

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear scaling of the normal component along `e` relative to the hyperplane `ker ℓ`,
sending `z ↦ z + ((s - 1) * ℓ z) • e`. When `ℓ e = 1`, this scales `e` by `s` and fixes `ker ℓ`. -/
@[expose] def hyperplaneScale (ℓ : E →L[ℝ] ℝ) (e : E) (s : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((s - 1) • ℓ).smulRight e

/-- Pointwise evaluation of the hyperplane scaling map `hyperplaneScale ℓ e s z`. -/
@[simp] lemma hyperplaneScale_apply (ℓ : E →L[ℝ] ℝ) (e : E) (s : ℝ) (z : E) :
    hyperplaneScale ℓ e s z = z + ((s - 1) * ℓ z) • e := by
  simp [hyperplaneScale]

/-- Functional evaluation `ℓ (hyperplaneScale ℓ e s z) = s * ℓ z` when `ℓ e = 1`. -/
lemma map_hyperplaneScale (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1) (s : ℝ) (z : E) :
    ℓ (hyperplaneScale ℓ e s z) = s * ℓ z := by
  simp only [hyperplaneScale_apply, map_add, map_smul, smul_eq_mul, hℓe, mul_one]; ring

/-- Multiplicative composition law for `hyperplaneScale` along `e` when `ℓ e = 1`. -/
lemma hyperplaneScale_comp (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1) (s₁ s₂ : ℝ) (z : E) :
    hyperplaneScale ℓ e s₁ (hyperplaneScale ℓ e s₂ z) = hyperplaneScale ℓ e (s₁ * s₂) z := by
  simp only [hyperplaneScale_apply, map_add, map_smul, hℓe, mul_one, smul_add, smul_smul,
    add_assoc, ← add_smul]
  congr 2; ring

/-- Identity property `hyperplaneScale ℓ e 1 z = z`. -/
lemma hyperplaneScale_one (ℓ : E →L[ℝ] ℝ) (e : E) (z : E) : hyperplaneScale ℓ e 1 z = z := by simp

/-- Pointwise invariance of `hyperplaneScale ℓ e s` on `ker ℓ`. -/
lemma hyperplaneScale_of_ker (ℓ : E →L[ℝ] ℝ) (e : E) (s : ℝ) {z : E} (hz : ℓ z = 0) :
    hyperplaneScale ℓ e s z = z := by simp [hz]

/-- Scaling action `hyperplaneScale ℓ e s e = s • e` when `ℓ e = 1`. -/
lemma hyperplaneScale_self (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1) (s : ℝ) :
    hyperplaneScale ℓ e s e = s • e := by
  simp only [hyperplaneScale_apply, hℓe, mul_one]; rw [sub_smul, one_smul, add_sub_cancel]

/-- For `s ≠ 0` and `ℓ e = 1`, `hyperplaneScale ℓ e s` is a continuous linear equivalence with
inverse `hyperplaneScale ℓ e s⁻¹`. -/
@[expose] def hyperplaneScaleEquiv (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {s : ℝ} (hs : s ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (hyperplaneScale ℓ e s) (hyperplaneScale ℓ e s⁻¹)
    (by
      ext z
      rw [ContinuousLinearMap.comp_apply, hyperplaneScale_comp ℓ hℓe, mul_inv_cancel₀ hs,
        hyperplaneScale_one, ContinuousLinearMap.id_apply])
    (by
      ext z
      rw [ContinuousLinearMap.comp_apply, hyperplaneScale_comp ℓ hℓe, inv_mul_cancel₀ hs,
        hyperplaneScale_one, ContinuousLinearMap.id_apply])

/-- Coercion of `hyperplaneScaleEquiv` to its underlying scaling action. -/
@[simp] lemma hyperplaneScaleEquiv_apply (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {s : ℝ} (hs : s ≠ 0) (z : E) :
    hyperplaneScaleEquiv ℓ hℓe hs z = hyperplaneScale ℓ e s z := rfl

private lemma opNorm_hyperplaneScale_neg_two_pow_le (ℓ : E →L[ℝ] ℝ) (e : E) (k : ℕ) :
    ‖hyperplaneScale ℓ e (-((2 : ℝ) ^ k))‖ ≤ (1 + 2 * ‖ℓ‖ * ‖e‖) * (2 : ℝ) ^ k := by
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [hyperplaneScale_apply]
  have h1 : ‖z + ((-((2 : ℝ) ^ k) - 1) * ℓ z) • e‖ ≤
      ‖z‖ + |(-((2 : ℝ) ^ k) - 1) * ℓ z| * ‖e‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have hcoef : |-((2 : ℝ) ^ k) - 1| ≤ 2 * (2 : ℝ) ^ k := by
    rw [abs_of_neg (by linarith : -((2 : ℝ) ^ k) - 1 < 0)]; linarith
  have hℓz : |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm z
  have hterm : |(-((2 : ℝ) ^ k) - 1) * ℓ z| * ‖e‖ ≤
      (2 * ‖ℓ‖ * ‖e‖) * (2 : ℝ) ^ k * ‖z‖ := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef hℓz (abs_nonneg _) (by positivity)) (norm_nonneg e)]
  calc ‖z + ((-((2 : ℝ) ^ k) - 1) * ℓ z) • e‖
      ≤ ‖z‖ + (2 * ‖ℓ‖ * ‖e‖) * (2 : ℝ) ^ k * ‖z‖ := by linarith
    _ ≤ (2 : ℝ) ^ k * ‖z‖ + (2 * ‖ℓ‖ * ‖e‖) * (2 : ℝ) ^ k * ‖z‖ := by
        nlinarith [norm_nonneg z]
    _ = (1 + 2 * ‖ℓ‖ * ‖e‖) * (2 : ℝ) ^ k * ‖z‖ := by ring

private def compCLML (S : E →L[ℝ] E) (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.compContinuousLinearMap (fun _ ↦ S)
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
    (‖S‖ ^ m)
    fun M ↦ by
      change ‖M.compContinuousLinearMap (fun _ ↦ S)‖ ≤ ‖S‖ ^ m * ‖M‖
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using
        M.norm_compContinuousLinearMap_le (fun _ : Fin m ↦ S)

private lemma seeleyInf_multilinear_sum (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1) :
    ∀ (m p : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ) (v : Fin m → E),
      ∑' k : ℕ, seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ p *
        M (fun i ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i)) = M v
  | 0, p, M, v => by
    have hv : ∀ k, M (fun i : Fin 0 ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i)) = M v :=
      fun _ ↦ congrArg M (Subsingleton.elim _ _)
    simp_rw [hv, tsum_mul_right, tsum_seeleyInfWeight_mul_pow p, one_mul]
  | m + 1, p, M, v => by
    let vN : E := ℓ (v 0) • e
    let vT : E := v 0 - vN
    have hv0 : v 0 = vN + vT := by simp [vT]
    have hvN : ∀ k, hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) vN = (-((2 : ℝ) ^ k)) • vN := fun k ↦ by
      dsimp only [vN]; rw [map_smul, hyperplaneScale_self ℓ hℓe, smul_comm]
    have hvT : ∀ k, hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) vT = vT := fun k ↦
      hyperplaneScale_of_ker ℓ e _ (by simp [vT, vN, hℓe])
    have hstep : ∀ k,
        seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ p *
          M (fun i ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i)) =
        seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ (p + 1) *
          (M.curryLeft vN) (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)) +
        seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ p *
          (M.curryLeft vT) (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)) := by
      intro k
      have hcons : (fun i : Fin (m + 1) ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i)) =
          Fin.cons (hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v 0))
            (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons, hv0, map_add, hvN k, hvT k]
      have hM : M (Fin.cons ((-((2 : ℝ) ^ k)) • vN + vT)
          (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ))) =
          (-((2 : ℝ) ^ k)) * M.curryLeft vN
            (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)) +
          M.curryLeft vT (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)) := by
        change M.curryLeft ((-((2 : ℝ) ^ k)) • vN + vT) _ = _
        rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hM, pow_succ]; ring
    simp_rw [hstep]
    let C : ℝ := 1 + 2 * ‖ℓ‖ * ‖e‖
    have hsum_bound : ∀ (q : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ),
        Summable (fun k : ℕ ↦ seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ q *
          L (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ))) := by
      intro q L
      refine Summable.of_norm_bounded (g := fun k ↦
        (‖L‖ * C ^ m * ∏ i : Fin m, ‖v i.succ‖) *
          (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ (q + m)))
        ((summable_abs_seeleyInfWeight_mul_pow (q + m)).mul_left _) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have hprod : ∏ i : Fin m, ‖hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)‖ ≤
          (C * (2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖ := by
        calc ∏ i : Fin m, ‖hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)‖
            ≤ ∏ i : Fin m, (C * (2 : ℝ) ^ k * ‖v i.succ‖) :=
              prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                  (opNorm_hyperplaneScale_neg_two_pow_le ℓ e k) (norm_nonneg _))
          _ = (C * (2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hL0 : |L (fun i : Fin m ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ))| ≤
          ‖L‖ * ∏ i : Fin m, ‖hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ)‖ := by
        simpa [Real.norm_eq_abs] using L.le_opNorm _
      have hL := hL0.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg L))
      calc |seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ q *
            |L (fun i ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) (v i.succ))|
          ≤ |seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ q *
              (‖L‖ * ((C * (2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (‖L‖ * C ^ m * ∏ i : Fin m, ‖v i.succ‖) *
              (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ (q + m)) := by
            rw [mul_pow, pow_add]; ring
    rw [Summable.tsum_add (hsum_bound (p + 1) _) (hsum_bound p _),
      seeleyInf_multilinear_sum ℓ hℓe m (p + 1) _ _, seeleyInf_multilinear_sum ℓ hℓe m p _ _]
    have hcons0 : v = Fin.cons (vN + vT) (fun i : Fin m ↦ v i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [hv0]
    conv_rhs => rw [hcons0]
    exact (congrArg (fun L ↦ L (fun i : Fin m ↦ v i.succ)) (map_add M.curryLeft vN vT)).symm

/-- Mean-value differentiability across a hyperplane: if `h` is continuous on an open set `U`,
`h'` is continuous at `z ∈ U` with `ℓ z = 0`, and `HasFDerivAt h (h' w) w` holds for all
`w ∈ U` off `{ℓ = 0}`, then `HasFDerivAt h (h' z) z`. -/
private lemma hasFDerivAt_of_continuous_of_hyperplane
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U) (hℓz : ℓ z = 0)
    {h : E → F} {h' : E → E →L[ℝ] F}
    (hh_cont : ContinuousOn h U) (hh'_cont : ContinuousAt h' z)
    (hh_deriv : ∀ w ∈ U, ℓ w ≠ 0 → HasFDerivAt h (h' w) w) :
    HasFDerivAt h (h' z) z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨δ₂, hδ₂, hballD⟩ := Metric.continuousAt_iff.mp hh'_cont c hc
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hstep_ne : ∀ y ∈ ball z δ, ℓ y ≠ 0 → ‖h y - h z - h' z (y - z)‖ ≤ c * ‖y - z‖ := by
    intro y hy hℓy
    let γ : ℝ → E := fun t ↦ z + t • (y - z)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z δ := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm, show γ t - z = t • (y - z) by simp [γ],
        norm_smul, Real.norm_of_nonneg ht.1]
      have hy_lt : ‖y - z‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hy
      calc t * ‖y - z‖ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖y - z‖ := one_mul _
        _ < δ := hy_lt
    have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
      hballU (ball_subset_ball (min_le_left _ _) (hγ_ball t ht))
    let ψ : ℝ → F := fun t ↦ h (γ t) - h' z (γ t)
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      exact (hh_cont.comp hγ_cont.continuousOn hγ_U).sub
        ((h' z).continuous.comp hγ_cont).continuousOn
    have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((h' (γ t) - h' z) (y - z)) t := by
      intro t ht
      have hγ_d : HasDerivAt γ (y - z) t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - z)).const_add z
      have hℓγ : ℓ (γ t) ≠ 0 := by
        simp only [γ, map_add, map_smul, map_sub, smul_eq_mul, hℓz, zero_add, sub_zero]
        exact mul_ne_zero ht.1.ne' hℓy
      have hh_d := (hh_deriv (γ t) (hγ_U t (Ioo_subset_Icc_self ht)) hℓγ).comp_hasDerivAt t hγ_d
      have hlin_d := ((h' z).hasFDerivAt (x := γ t)).comp_hasDerivAt t hγ_d
      exact (hh_d.fun_sub hlin_d).congr_deriv (by simp [sub_apply])
    have hψ_bound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(h' (γ t) - h' z) (y - z)‖ ≤ c * ‖y - z‖ := fun t ht ↦ by
      have ht2 : dist (γ t) z < δ₂ :=
        lt_of_lt_of_le (mem_ball.mp (hγ_ball t (Ioo_subset_Icc_self ht))) (min_le_right _ _)
      have hdist : ‖h' (γ t) - h' z‖ ≤ c :=
        (show ‖h' (γ t) - h' z‖ < c by simpa only [dist_eq_norm] using hballD ht2).le
      exact ((h' (γ t) - h' z).le_opNorm (y - z)).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
    have hsec : ∀ k : ℕ, ‖ψ 1 - ψ ((k + 2 : ℝ)⁻¹)‖ ≤ c * ‖y - z‖ := fun k ↦ by
      let s : ℝ := (k + 2 : ℝ)⁻¹
      have hs0 : 0 < s := by positivity
      have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
        (f := ψ) (f' := fun t ↦ (h' (γ t) - h' z) (y - z)) (C := c * ‖y - z‖)
        (hψ_cont.mono (Icc_subset_Icc hs0.le le_rfl))
        (fun t ht ↦ (hψ_deriv t ⟨lt_of_lt_of_le hs0 ht.1, ht.2⟩).hasDerivWithinAt)
        (fun t ht ↦ hψ_bound t ⟨lt_of_lt_of_le hs0 ht.1, ht.2⟩)
        1 (right_mem_Icc.mpr hs1.le)
      have hnn : 0 ≤ c * ‖y - z‖ := mul_nonneg hc.le (norm_nonneg _)
      exact hseg.trans (by nlinarith)
    have htend_s : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹)) atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ⟨by positivity, ?_⟩⟩
      · have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h0.congr fun k ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
      · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have htend_ψ : Tendsto (fun k : ℕ ↦ ‖ψ 1 - ψ ((k + 2 : ℝ)⁻¹)‖) atTop (𝓝 ‖ψ 1 - ψ 0‖) :=
      ((tendsto_const_nhds (x := ψ 1)).sub
        ((hψ_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp htend_s)).norm
    have hψ01 : ψ 1 - ψ 0 = h y - h z - h' z (y - z) := by
      simp only [ψ, γ, one_smul, add_sub_cancel, zero_smul, add_zero, map_sub]; abel
    rw [← hψ01]
    exact le_of_tendsto htend_ψ (Eventually.of_forall hsec)
  filter_upwards [ball_mem_nhds z hδ] with y hy
  by_cases hℓy : ℓ y = 0
  · let yseq : ℕ → E := fun k ↦ y + ((k + 1 : ℝ)⁻¹) • e
    have htend_y : Tendsto yseq atTop (𝓝 y) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by simp
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := y)).add (hinv.smul (tendsto_const_nhds (x := e)))
    have hbound_k : ∀ᶠ k in atTop,
        ‖h (yseq k) - h z - h' z (yseq k - z)‖ ≤ c * ‖yseq k - z‖ := by
      filter_upwards [htend_y.eventually (isOpen_ball.mem_nhds hy)] with k hk
      refine hstep_ne (yseq k) hk ?_
      simp only [yseq, map_add, map_smul, smul_eq_mul, hℓy, hℓe, zero_add, mul_one]; positivity
    have hh_cont_y :=
      hh_cont.continuousAt (hU.mem_nhds (hballU (ball_subset_ball (min_le_left _ _) hy)))
    have htend_lhs : Tendsto (fun k ↦ ‖h (yseq k) - h z - h' z (yseq k - z)‖) atTop
        (𝓝 ‖h y - h z - h' z (y - z)‖) :=
      (((hh_cont_y.tendsto.comp htend_y).sub (tendsto_const_nhds (x := h z))).sub
        ((h' z).continuous.continuousAt.tendsto.comp
          (htend_y.sub (tendsto_const_nhds (x := z))))).norm
    have htend_rhs := ((htend_y.sub (tendsto_const_nhds (x := z))).norm).const_mul c
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hbound_k
  · exact hstep_ne y hy hℓy

/-- Infinite-order Seeley extension of a scalar function `f` across `{ℓ z = 0}`. -/
@[expose] def seeleyInfExtend (ℓ : E →L[ℝ] ℝ) (e : E) (f : E → ℝ) (z : E) : ℝ :=
  if 0 ≤ ℓ z then f z
  else ∑' k : ℕ, seeleyInfWeight k * f (hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z)

/-- Agreement of `seeleyInfExtend` with `f` on the nonnegative half-space `{0 ≤ ℓ z}`. -/
@[simp] lemma seeleyInfExtend_of_nonneg (ℓ : E →L[ℝ] ℝ) (e : E) (f : E → ℝ)
    {z : E} (hz : 0 ≤ ℓ z) : seeleyInfExtend ℓ e f z = f z := by simp [seeleyInfExtend, hz]

/-- Infinite-order Seeley extension of an `m`-th multilinear derivative family `F` across
`{ℓ z = 0}`. -/
@[expose] def seeleyInfDerivExtend (ℓ : E →L[ℝ] ℝ) (e : E)
    (F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    (m : ℕ) (z : E) : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
  if 0 ≤ ℓ z then F m z
  else ∑' k : ℕ, seeleyInfWeight k •
    (F m (hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z)).compContinuousLinearMap
      (fun _ ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k)))

/-- Agreement of `seeleyInfDerivExtend` with `F m` on the nonnegative half-space `{0 ≤ ℓ z}`. -/
@[simp] lemma seeleyInfDerivExtend_of_nonneg (ℓ : E →L[ℝ] ℝ) (e : E)
    (F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    (m : ℕ) {z : E} (hz : 0 ≤ ℓ z) : seeleyInfDerivExtend ℓ e F m z = F m z := by
  simp [seeleyInfDerivExtend, hz]

private lemma iteratedFDeriv_comp_cle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E ≃L[ℝ] E) (f : E → F) (x : E) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ g) x =
      (iteratedFDeriv ℝ m f (g x)).compContinuousLinearMap (fun _ ↦ (g : E →L[ℝ] E)) := by
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) m
  simpa only [preimage_univ, iteratedFDerivWithin_univ] using h

private lemma seeleyInfDerivExtend_neg_hasFDerivAt
    (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {W_op W_cl : Set E} (hW_op : IsOpen W_op) (hW_sub : W_op ⊆ W_cl)
    (hS_cl : ∀ k : ℕ, ∀ z ∈ W_cl, ℓ z ≤ 0 → hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z ∈ W_cl)
    (hS_op : ∀ k : ℕ, ∀ z ∈ W_op, ℓ z < 0 → hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z ∈ W_op)
    {f : E → ℝ} {F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    {B : ℕ → ℝ} (hB_nn : ∀ m, 0 ≤ B m)
    (hB : ∀ m, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B m)
    (hf_cd : ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}))
    (hF_eq : ∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z)
    (m : ℕ) {z : E} (hz : z ∈ W_op) (hlt : ℓ z < 0) :
    HasFDerivAt (seeleyInfDerivExtend ℓ e F m)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
        (seeleyInfDerivExtend ℓ e F (m + 1) z)) z := by
  let C : ℝ := 1 + 2 * ‖ℓ‖ * ‖e‖
  let S : ℕ → E →L[ℝ] E := fun k ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k))
  have hS_ne : ∀ k : ℕ, -((2 : ℝ) ^ k) ≠ 0 := fun k ↦ neg_ne_zero.mpr (by positivity)
  let SE : ℕ → E ≃L[ℝ] E := fun k ↦ hyperplaneScaleEquiv ℓ hℓe (hS_ne k)
  let term : ∀ j : ℕ, ℕ → E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ :=
    fun j k w ↦ seeleyInfWeight k • (F j (S k w)).compContinuousLinearMap (fun _ ↦ S k)
  let Gneg : ∀ j : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ :=
    fun j w ↦ ∑' k : ℕ, term j k w
  have hS_mem_cl : ∀ k, ∀ w ∈ W_cl, ℓ w ≤ 0 → S k w ∈ W_cl ∩ {p | 0 ≤ ℓ p} := fun k w hw hℓw ↦
    ⟨hS_cl k w hw hℓw, by
      change 0 ≤ ℓ (S k w); rw [map_hyperplaneScale ℓ hℓe]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]⟩
  have hS_mem_op : ∀ k, ∀ w ∈ W_op, ℓ w < 0 → S k w ∈ W_op ∩ {p | 0 < ℓ p} := fun k w hw hℓw ↦
    ⟨hS_op k w hw hℓw, by
      change 0 < ℓ (S k w); rw [map_hyperplaneScale ℓ hℓe]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]⟩
  have hterm_norm : ∀ j k w, w ∈ W_cl → ℓ w ≤ 0 →
      ‖term j k w‖ ≤ (B j * C ^ j) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ j) := by
    intro j k w hw hℓw
    simp only [term, norm_smul, Real.norm_eq_abs]
    have hprod : ∏ _ : Fin j, ‖S k‖ ≤ (C * (2 : ℝ) ^ k) ^ j := by
      calc ∏ _ : Fin j, ‖S k‖
          ≤ ∏ _ : Fin j, (C * (2 : ℝ) ^ k) :=
            prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
              opNorm_hyperplaneScale_neg_two_pow_le ℓ e k
        _ = (C * (2 : ℝ) ^ k) ^ j := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : ‖(F j (S k w)).compContinuousLinearMap (fun _ ↦ S k)‖ ≤
        B j * (C * (2 : ℝ) ^ k) ^ j :=
      ((F j (S k w)).norm_compContinuousLinearMap_le (fun _ ↦ S k)).trans
        (mul_le_mul (hB j (S k w) (hS_mem_cl k w hw hℓw)) hprod
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hB_nn j))
    calc |seeleyInfWeight k| * ‖(F j (S k w)).compContinuousLinearMap (fun _ ↦ S k)‖
        ≤ |seeleyInfWeight k| * (B j * (C * (2 : ℝ) ^ k) ^ j) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (B j * C ^ j) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ j) := by rw [mul_pow]; ring
  have hterm_sum : ∀ j w, w ∈ W_cl → ℓ w ≤ 0 → Summable (fun k ↦ term j k w) :=
    fun j w hw hℓw ↦
      Summable.of_norm_bounded ((summable_abs_seeleyInfWeight_mul_pow j).mul_left (B j * C ^ j))
        fun k ↦ hterm_norm j k w hw hℓw
  have hopen_neg : IsOpen (W_op ∩ {w | ℓ w < 0}) :=
    hW_op.inter (isOpen_lt ℓ.continuous continuous_const)
  have hopen_pos : IsOpen (W_op ∩ {p | 0 < ℓ p}) :=
    hW_op.inter (isOpen_lt continuous_const ℓ.continuous)
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.mp hopen_neg z ⟨hz, hlt⟩
  have hterm_deriv : ∀ k : ℕ, ∀ w ∈ ball z ρ, HasFDerivAt (term m k)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
        (term (m + 1) k w)) w := fun k w hw ↦ by
    have hw_op : w ∈ W_op ∩ {p | ℓ p < 0} := hball_sub hw
    have hSk_mem := hS_mem_op k w hw_op.1 hw_op.2
    have hf_cd_k : ContDiffAt ℝ ∞ (f ∘ SE k) w :=
      (hf_cd.contDiffAt (hopen_pos.mem_nhds hSk_mem)).comp w (SE k).contDiff.contDiffAt
    have hd_k := (hf_cd_k.differentiableAt_iteratedFDeriv (m := m)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
    rw [fderiv_iteratedFDeriv, Function.comp_apply] at hd_k
    have hd_smul := hd_k.const_smul (seeleyInfWeight k)
    have hev_term :
        term m k =ᶠ[𝓝 w] fun p ↦ seeleyInfWeight k • iteratedFDeriv ℝ m (f ∘ SE k) p := by
      filter_upwards [hopen_neg.mem_nhds hw_op] with p hp
      simp only [term]
      rw [hF_eq m (S k p) (hS_mem_op k p hp.1 hp.2), iteratedFDeriv_comp_cle (SE k) f p m]; rfl
    have hval : seeleyInfWeight k •
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
            (iteratedFDeriv ℝ (m + 1) (f ∘ SE k) w) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
          (term (m + 1) k w) := by
      rw [← map_smul]; congr 1; simp only [term]
      rw [hF_eq (m + 1) (S k w) hSk_mem, iteratedFDeriv_comp_cle (SE k) f w (m + 1)]; rfl
    rw [hval] at hd_smul
    exact hd_smul.congr_of_eventuallyEq hev_term
  have htsum_d := hasFDerivAt_tsum_of_isPreconnected
    (u := fun k ↦ (B (m + 1) * C ^ (m + 1)) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ (m + 1)))
    ((summable_abs_seeleyInfWeight_mul_pow (m + 1)).mul_left _)
    isOpen_ball (convex_ball z ρ).isPreconnected hterm_deriv
    (fun k w hw ↦ by
      rw [LinearIsometryEquiv.norm_map]
      exact hterm_norm (m + 1) k w (hW_sub (hball_sub hw).1) (hball_sub hw).2.le)
    (mem_ball_self hρ) (hterm_sum m z (hW_sub hz) hlt.le) (mem_ball_self hρ)
  let curryL :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ).toContinuousLinearEquiv
  have hcomm : curryL (Gneg (m + 1) z) = ∑' k : ℕ, curryL (term (m + 1) k z) :=
    curryL.toContinuousLinearMap.map_tsum (hterm_sum (m + 1) z (hW_sub hz) hlt.le)
  have hcomm' : ∑' k : ℕ, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
      (term (m + 1) k z) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ) (Gneg (m + 1) z) :=
    hcomm.symm
  rw [hcomm'] at htsum_d
  have hG_eq_neg : seeleyInfDerivExtend ℓ e F (m + 1) z = Gneg (m + 1) z := by
    change (if 0 ≤ ℓ z then F (m + 1) z else Gneg (m + 1) z) = Gneg (m + 1) z
    simp only [not_le.mpr hlt, ↓reduceIte]
  rw [hG_eq_neg]
  have hev_G : seeleyInfDerivExtend ℓ e F m =ᶠ[𝓝 z] Gneg m := by
    filter_upwards [hopen_neg.mem_nhds ⟨hz, hlt⟩] with w hw
    have hwlt : ℓ w < 0 := Set.mem_ofPred_eq.mp hw.2
    change (if 0 ≤ ℓ w then F m w else Gneg m w) = Gneg m w
    simp only [not_le.mpr hwlt, ↓reduceIte]
  exact htsum_d.congr_of_eventuallyEq hev_G

/-- **General hyperplane infinite-order Seeley extension theorem**: if `f` is `C^∞` on
`W_op ∩ {0 < ℓ}` and its iterated derivatives extend to continuous uniformly bounded multilinear
maps `F m` on `W_cl ∩ {0 ≤ ℓ}` (with `W_op ⊆ W_cl` open and both invariant under negative
hyperplane reflections `hyperplaneScale ℓ e (-2 ^ k)`), then `seeleyInfExtend ℓ e f` agrees with
`f` on `{0 ≤ ℓ}`, is `C^∞` on `W_op`, and has `iteratedFDeriv ℝ m` equal on `W_op` to
`seeleyInfDerivExtend ℓ e F m`, which is continuous on all of `W_cl`. -/
theorem seeleyInf_halfSpace_extension
    (ℓ : E →L[ℝ] ℝ) {e : E} (hℓe : ℓ e = 1)
    {W_op W_cl : Set E} (hW_op : IsOpen W_op) (hW_sub : W_op ⊆ W_cl)
    (hS_cl : ∀ k : ℕ, ∀ z ∈ W_cl, ℓ z ≤ 0 → hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z ∈ W_cl)
    (hS_op : ∀ k : ℕ, ∀ z ∈ W_op, ℓ z < 0 → hyperplaneScale ℓ e (-((2 : ℝ) ^ k)) z ∈ W_op)
    {f : E → ℝ} {F : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ}
    (hF_cont : ∀ m, ContinuousOn (F m) (W_cl ∩ {z | 0 ≤ ℓ z}))
    (hF_bdd : ∀ m, ∃ B ≥ 0, ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, ‖F m z‖ ≤ B)
    (hf_cd : ContDiffOn ℝ ∞ f (W_op ∩ {z | 0 < ℓ z}))
    (hF_eq : ∀ m, ∀ z ∈ W_op ∩ {z | 0 < ℓ z}, F m z = iteratedFDeriv ℝ m f z)
    (hF0_eq : ∀ z ∈ W_cl ∩ {z | 0 ≤ ℓ z}, F 0 z ![] = f z) :
    (∀ z ∈ W_cl, 0 ≤ ℓ z → seeleyInfExtend ℓ e f z = f z) ∧
    (∀ m, ContinuousOn (seeleyInfDerivExtend ℓ e F m) W_cl) ∧
    ContDiffOn ℝ ∞ (seeleyInfExtend ℓ e f) W_op ∧
    (∀ m, ∀ z ∈ W_op,
      seeleyInfDerivExtend ℓ e F m z = iteratedFDeriv ℝ m (seeleyInfExtend ℓ e f) z) ∧
    (∀ z ∈ W_cl, seeleyInfDerivExtend ℓ e F 0 z ![] = seeleyInfExtend ℓ e f z) := by
  let C : ℝ := 1 + 2 * ‖ℓ‖ * ‖e‖
  let S : ℕ → E →L[ℝ] E := fun k ↦ hyperplaneScale ℓ e (-((2 : ℝ) ^ k))
  let term : ∀ m : ℕ, ℕ → E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
    fun m k z ↦ seeleyInfWeight k • (F m (S k z)).compContinuousLinearMap (fun _ ↦ S k)
  let Gneg : ∀ m : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ :=
    fun m z ↦ ∑' k : ℕ, term m k z
  choose B hB_nn hB using hF_bdd
  have hS_mem_cl : ∀ k, ∀ z ∈ W_cl, ℓ z ≤ 0 → S k z ∈ W_cl ∩ {w | 0 ≤ ℓ w} := fun k z hz hℓz ↦
    ⟨hS_cl k z hz hℓz, by
      change 0 ≤ ℓ (S k z); rw [map_hyperplaneScale ℓ hℓe]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]⟩
  have hterm_norm : ∀ (m k : ℕ) (z : E), z ∈ W_cl → ℓ z ≤ 0 →
      ‖term m k z‖ ≤ (B m * C ^ m) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ m) := by
    intro m k z hz hℓz
    simp only [term, norm_smul, Real.norm_eq_abs]
    have hprod : ∏ _ : Fin m, ‖S k‖ ≤ (C * (2 : ℝ) ^ k) ^ m := by
      calc ∏ _ : Fin m, ‖S k‖
          ≤ ∏ _ : Fin m, (C * (2 : ℝ) ^ k) :=
            prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
              opNorm_hyperplaneScale_neg_two_pow_le ℓ e k
        _ = (C * (2 : ℝ) ^ k) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : ‖(F m (S k z)).compContinuousLinearMap (fun _ ↦ S k)‖ ≤
        B m * (C * (2 : ℝ) ^ k) ^ m :=
      ((F m (S k z)).norm_compContinuousLinearMap_le (fun _ ↦ S k)).trans
        (mul_le_mul (hB m (S k z) (hS_mem_cl k z hz hℓz)) hprod
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hB_nn m))
    calc |seeleyInfWeight k| * ‖(F m (S k z)).compContinuousLinearMap (fun _ ↦ S k)‖
        ≤ |seeleyInfWeight k| * (B m * (C * (2 : ℝ) ^ k) ^ m) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (B m * C ^ m) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ m) := by rw [mul_pow]; ring
  have hterm_sum : ∀ m z, z ∈ W_cl → ℓ z ≤ 0 → Summable (fun k ↦ term m k z) := fun m z hz hℓz ↦
    Summable.of_norm_bounded ((summable_abs_seeleyInfWeight_mul_pow m).mul_left (B m * C ^ m))
      fun k ↦ hterm_norm m k z hz hℓz
  have hGneg_eq_bdry : ∀ m z, z ∈ W_cl → ℓ z = 0 → Gneg m z = F m z := fun m z hz hℓz ↦ by
    ext v
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ v
    change ev (∑' k : ℕ, term m k z) = F m z v
    rw [ev.map_tsum (hterm_sum m z hz hℓz.le)]
    have hev_term : ∀ k : ℕ, ev (term m k z) =
        seeleyInfWeight k * (-((2 : ℝ) ^ k)) ^ 0 * F m z (fun i ↦ S k (v i)) := fun k ↦ by
      simp only [ev, term, ContinuousMultilinearMap.apply_apply, smul_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_eq_mul, pow_zero, mul_one]
      rw [hyperplaneScale_of_ker ℓ e _ hℓz]
    simp_rw [hev_term]
    exact seeleyInf_multilinear_sum ℓ hℓe m 0 (F m z) v
  have hGneg_cont : ∀ m, ContinuousOn (Gneg m) (W_cl ∩ {z | ℓ z ≤ 0}) := fun m ↦
    continuousOn_tsum (u := fun k ↦ (B m * C ^ m) * (|seeleyInfWeight k| * ((2 : ℝ) ^ k) ^ m))
      (fun k ↦ ((compCLML (S k) m).continuous.comp_continuousOn
        ((hF_cont m).comp (S k).continuous.continuousOn
          fun (z : E) (hz : z ∈ W_cl ∩ {z | ℓ z ≤ 0}) ↦
            hS_mem_cl k z hz.1 hz.2)).const_smul
          (seeleyInfWeight k))
      ((summable_abs_seeleyInfWeight_mul_pow m).mul_left _)
      (fun k z hz ↦ hterm_norm m k z hz.1 hz.2)
  have hG_cont : ∀ m, ContinuousOn (seeleyInfDerivExtend ℓ e F m) W_cl := fun m ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_if_le continuous_const (ℓ.continuous.comp continuous_subtypeVal)
      ((hF_cont m).comp continuous_subtypeVal.continuousOn
        fun z (hz : 0 ≤ ℓ z.val) ↦ ⟨z.property, hz⟩)
      ((hGneg_cont m).comp continuous_subtypeVal.continuousOn
        fun z (hz : ℓ z.val ≤ 0) ↦ ⟨z.property, hz⟩)
      fun z hz ↦ (hGneg_eq_bdry m z.val z.property hz.symm).symm
  have hG0_eval : ∀ z ∈ W_cl, seeleyInfDerivExtend ℓ e F 0 z ![] = seeleyInfExtend ℓ e f z := by
    intro z hz
    by_cases hℓz : 0 ≤ ℓ z
    · simp only [seeleyInfDerivExtend_of_nonneg _ _ _ _ hℓz, seeleyInfExtend_of_nonneg _ _ _ hℓz]
      exact hF0_eq z ⟨hz, hℓz⟩
    · have hlt := not_le.mp hℓz
      simp only [seeleyInfDerivExtend, seeleyInfExtend, hℓz, ↓reduceIte]
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) ℝ ![]
      change ev (∑' k : ℕ, term 0 k z) = _
      rw [ev.map_tsum (hterm_sum 0 z hz hlt.le)]
      refine tsum_congr fun k ↦ ?_
      simp only [ev, term, ContinuousMultilinearMap.apply_apply, smul_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_eq_mul]
      rw [show (fun i : Fin 0 ↦ S k (![] i)) = ![] from Subsingleton.elim _ _,
        hF0_eq (S k z) (hS_mem_cl k z hz hlt.le)]
  have hG_deriv_ne : ∀ m, ∀ z ∈ W_op, ℓ z ≠ 0 →
      HasFDerivAt (seeleyInfDerivExtend ℓ e F m)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
          (seeleyInfDerivExtend ℓ e F (m + 1) z)) z := by
    intro m z hz hℓz
    rcases lt_or_gt_of_ne hℓz with hlt | hgt
    · exact seeleyInfDerivExtend_neg_hasFDerivAt ℓ hℓe hW_op hW_sub hS_cl hS_op
        hB_nn hB hf_cd hF_eq m hz hlt
    · have hopen_pos : IsOpen (W_op ∩ {w | 0 < ℓ w}) :=
        hW_op.inter (isOpen_lt continuous_const ℓ.continuous)
      have hd := ((hf_cd.contDiffAt (hopen_pos.mem_nhds ⟨hz, hgt⟩)).differentiableAt_iteratedFDeriv
        (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).hasFDerivAt
      rw [fderiv_iteratedFDeriv, Function.comp_apply,
        ← hF_eq (m + 1) z ⟨hz, hgt⟩, ← seeleyInfDerivExtend_of_nonneg ℓ e F (m + 1) hgt.le] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hopen_pos.mem_nhds ⟨hz, hgt⟩] with w hw
      rw [seeleyInfDerivExtend_of_nonneg _ _ _ _ hw.2.le, hF_eq m w hw]
  have hG_deriv : ∀ m, ∀ z ∈ W_op, HasFDerivAt (seeleyInfDerivExtend ℓ e F m)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ)
        (seeleyInfDerivExtend ℓ e F (m + 1) z)) z := by
    intro m z hz
    by_cases hℓz : ℓ z = 0
    · refine hasFDerivAt_of_continuous_of_hyperplane ℓ hℓe hW_op hz hℓz
        ((hG_cont m).mono hW_sub) ?_ (hG_deriv_ne m)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) ℝ).continuous
        |>.continuousAt.comp (((hG_cont (m + 1)).mono hW_sub).continuousAt (hW_op.mem_nhds hz))
    · exact hG_deriv_ne m z hz hℓz
  have hG_eq_it : ∀ m, ∀ z ∈ W_op,
      seeleyInfDerivExtend ℓ e F m z = iteratedFDeriv ℝ m (seeleyInfExtend ℓ e f) z := by
    intro m
    induction m with
    | zero =>
      intro z hz; ext v
      rw [show v = ![] from Subsingleton.elim _ _, iteratedFDeriv_zero_apply,
        hG0_eval z (hW_sub hz)]
    | succ m ih =>
      intro z hz
      have hev : iteratedFDeriv ℝ m (seeleyInfExtend ℓ e f) =ᶠ[𝓝 z]
          seeleyInfDerivExtend ℓ e F m := by
        filter_upwards [hW_op.mem_nhds hz] with w hw; exact (ih w hw).symm
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq,
        (hG_deriv m z hz).fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hcd_op : ContDiffOn ℝ ∞ (seeleyInfExtend ℓ e f) W_op := by
    rw [contDiffOn_iff_continuousOn_differentiableOn hW_op.uniqueDiffOn]
    refine ⟨fun m _ ↦ ((hG_cont m).mono hW_sub).congr fun z hz ↦ ?_, fun m _ ↦ ?_⟩
    · rw [iteratedFDerivWithin_of_isOpen m hW_op hz, ← hG_eq_it m z hz]
    · have hdiff : DifferentiableOn ℝ (seeleyInfDerivExtend ℓ e F m) W_op :=
        fun z hz ↦ (hG_deriv m z hz).differentiableAt.differentiableWithinAt
      exact hdiff.congr fun z hz ↦ by
        rw [iteratedFDerivWithin_of_isOpen m hW_op hz, ← hG_eq_it m z hz]
  exact ⟨fun z _ hℓz ↦ seeleyInfExtend_of_nonneg ℓ e f hℓz, hG_cont, hcd_op, hG_eq_it, hG0_eval⟩

end HyperplaneSeeley


end TauCeti.PDE

end
