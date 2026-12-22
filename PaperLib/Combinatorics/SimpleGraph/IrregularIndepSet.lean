module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.BipartiteLift
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Polymatroid
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent Set Bounds for Irregular Graphs (Sah–Sawhney–Stoner–Zhao)

Formalizes the Sah–Sawhney–Stoner–Zhao (2019) edge-product upper bound on the Merrifield–Simmons
index $i(G)$ for finite simple graphs without isolated vertices, via a three-variable power
inequality, weighted entropy-chain induction, and Zhao's bipartite double cover lift.

## Main declarations

* `SimpleGraph.merrifieldSimmonsIndex_le_prod_edge_of_isBipartiteWith`: bipartite bound.
* `SimpleGraph.merrifieldSimmonsIndex_le_prod_edge_of_forall_degree_pos`: general irregular bound.
* `SimpleGraph.merrifieldSimmonsIndex_le_rpow_nineteen_div_six`: degree-$[2, 4]$ bound
  $i(G) \le 19^{|V| / 6}$.
* Witnesses: `SimpleGraph.merrifieldSimmonsIndex_completeBipartiteGraph_fin`,
  `SimpleGraph.degree_completeBipartiteGraph_fin`,
  `SimpleGraph.merrifieldSimmonsIndex_eq_rpow_completeBipartiteGraph_two_four`,
  `SimpleGraph.merrifieldSimmonsIndex_eq_prod_edge_completeBipartiteGraph_two_four`,
  `SimpleGraph.merrifieldSimmonsIndex_lt_prod_edge_top_fin_three`,
  `SimpleGraph.not_merrifieldSimmonsIndex_le_prod_edge_bot_fin_two`.

## References

* Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, et al., *Product and
  Quotient Set Dominance in Finite Groups*, arXiv:2610.12912 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory InformationTheory

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Three-Variable Power Inequality -/
section ThreeVarInequality

private lemma two_le_two_pow_pred {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
  have h : 2 ≤ 2 ^ (k - 1) :=
    (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simpa using (Nat.cast_le (α := ℝ)).mpr h

private lemma nat_le_two_pow_sub_one (m : ℕ) : m ≤ 2 ^ m - 1 := by
  have h : m + 1 ≤ 2 ^ m := by
    induction m with | zero => simp | succ m ih => rw [pow_succ, mul_two]; omega
  omega

private lemma rpow_add_coeff_nat_le (k j : ℕ) (hj : j + 1 < k) :
    k.choose (j + 1) * (2 ^ (k - 1)) ^ (k - 1 - j) ≤
      (k - 1).choose (j + 1) * (2 * 2 ^ (k - 1)) ^ (k - 2 - j) +
        (k - 1).choose j * (2 * 2 ^ (k - 1)) ^ (k - 1 - j) := by
  set c : ℕ := 2 ^ (k - 1)
  have hpascal : k.choose (j + 1) = (k - 1).choose (j + 1) + (k - 1).choose j := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.choose_succ_succ, add_comm]
  have habs := Nat.choose_succ_right_eq (k - 1) j
  have hm_le := nat_le_two_pow_sub_one (k - 1 - j)
  have hmul : (j + 1) * ((k - 1).choose (j + 1) * c) ≤
      (j + 1) * ((k - 1).choose j * (2 ^ (k - 1 - j) - 1) * c) := by
    calc (j + 1) * ((k - 1).choose (j + 1) * c) = (k - 1).choose (j + 1) * (j + 1) * c := by ring
      _ = (k - 1).choose j * (k - 1 - j) * c := by rw [habs]
      _ ≤ (k - 1).choose j * (2 ^ (k - 1 - j) - 1) * c := by gcongr
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hcancel := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hstep1 : k.choose (j + 1) * c ≤ (k - 1).choose j * 2 ^ (k - 1 - j) * c := by
    rw [hpascal, add_mul]
    calc (k - 1).choose (j + 1) * c + (k - 1).choose j * c
        ≤ (k - 1).choose j * (2 ^ (k - 1 - j) - 1) * c + (k - 1).choose j * c := by gcongr
      _ = (k - 1).choose j * ((2 ^ (k - 1 - j) - 1) + 1) * c := by ring
      _ = (k - 1).choose j * 2 ^ (k - 1 - j) * c := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  have hpow_split : c ^ (k - 1 - j) = c * c ^ (k - 2 - j) := by
    rw [show k - 1 - j = (k - 2 - j) + 1 by omega, pow_succ']
  calc k.choose (j + 1) * c ^ (k - 1 - j) = k.choose (j + 1) * c * c ^ (k - 2 - j) := by
          rw [hpow_split]; ring
    _ ≤ (k - 1).choose j * 2 ^ (k - 1 - j) * c * c ^ (k - 2 - j) := by gcongr
    _ = (k - 1).choose j * (2 * c) ^ (k - 1 - j) := by rw [mul_pow, hpow_split]; ring
    _ ≤ _ := Nat.le_add_left _ _

private lemma pow_add_le_mul_pow_pred {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (x + (2 : ℝ) ^ (k - 1) - 1) ^ k ≤ x * (x + 2 * (2 : ℝ) ^ (k - 1) - 1) ^ (k - 1) := by
  let y : ℝ := x - 1; have hy : 0 ≤ y := sub_nonneg.mpr hx
  let c : ℝ := (2 : ℝ) ^ (k - 1); have hk_eq : k - 1 + 1 = k := by omega
  rw [show x + c - 1 = y + c by dsimp [y]; ring, show x + 2 * c - 1 = y + 2 * c by dsimp [y]; ring,
    show x = 1 + y by dsimp [y]; ring, add_pow y c k, add_pow y (2 * c) (k - 1), add_mul,
    one_mul, Finset.mul_sum]
  have hlhs : ∑ m ∈ Finset.range (k + 1), y ^ m * c ^ (k - m) * (k.choose m : ℝ) = c ^ k +
      (∑ j ∈ Finset.range (k - 1), y ^ (j + 1) * c ^ (k - 1 - j) * (k.choose (j + 1) : ℝ)) +
      y ^ k := by
    rw [Finset.sum_range_succ', ← hk_eq, Finset.sum_range_succ]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      Nat.sub_self, Nat.choose_self]
    rw [show ∑ j ∈ Finset.range (k - 1), y ^ (j + 1) * c ^ (k - 1 + 1 - (j + 1)) *
        ((k - 1 + 1).choose (j + 1) : ℝ) =
        ∑ j ∈ Finset.range (k - 1), y ^ (j + 1) * c ^ (k - 1 - j) * (k.choose (j + 1) : ℝ) from
      Finset.sum_congr rfl fun j _ ↦ by rw [hk_eq, show k - (j + 1) = k - 1 - j by omega], hk_eq]
    ring
  have hrhs1 : ∑ m ∈ Finset.range (k - 1 + 1),
      y ^ m * (2 * c) ^ (k - 1 - m) * ((k - 1).choose m : ℝ) = c ^ k +
      ∑ j ∈ Finset.range (k - 1),
        y ^ (j + 1) * (2 * c) ^ (k - 2 - j) * ((k - 1).choose (j + 1) : ℝ) := by
    rw [Finset.sum_range_succ', show y ^ 0 * (2 * c) ^ (k - 1 - 0) * ((k - 1).choose 0 : ℝ) =
      c ^ k from by
        simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
          mul_pow]; change c * c ^ (k - 1) = c ^ k; rw [← pow_succ', hk_eq], add_comm]
    exact congrArg (c ^ k + ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [show k - 1 - (j + 1) = k - 2 - j by omega])
  have hrhs2 : ∑ m ∈ Finset.range (k - 1 + 1), y * (y ^ m * (2 * c) ^ (k - 1 - m) *
      ((k - 1).choose m : ℝ)) = (∑ j ∈ Finset.range (k - 1),
        y ^ (j + 1) * (2 * c) ^ (k - 1 - j) * ((k - 1).choose j : ℝ)) + y ^ k := by
    rw [Finset.sum_range_succ]; simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, show y * y ^ (k - 1) = y ^ k by rw [← pow_succ', hk_eq]]
    exact congrArg (· + y ^ k) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring)
  have hsum_le : ∑ j ∈ Finset.range (k - 1),
        y ^ (j + 1) * c ^ (k - 1 - j) * (k.choose (j + 1) : ℝ) ≤
      (∑ j ∈ Finset.range (k - 1),
        y ^ (j + 1) * (2 * c) ^ (k - 2 - j) * ((k - 1).choose (j + 1) : ℝ)) +
      ∑ j ∈ Finset.range (k - 1),
        y ^ (j + 1) * (2 * c) ^ (k - 1 - j) * ((k - 1).choose j : ℝ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hnat : ((k.choose (j + 1) * (2 ^ (k - 1)) ^ (k - 1 - j) : ℕ) : ℝ) ≤
        (((k - 1).choose (j + 1) * (2 * 2 ^ (k - 1)) ^ (k - 2 - j) +
          (k - 1).choose j * (2 * 2 ^ (k - 1)) ^ (k - 1 - j) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (rpow_add_coeff_nat_le k j (by rw [Finset.mem_range] at hj; omega))
    push_cast at hnat; have := mul_le_mul_of_nonneg_left hnat (pow_nonneg hy (j + 1))
    dsimp only [c]; linarith
  rw [hlhs, hrhs1, hrhs2]; linarith

private lemma hasDerivAt_add_mul_log (a u : ℝ) (hu : u + a ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s + a) * Real.log (s + a)) (Real.log (u + a) + 1) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + a) 1 u := (hasDerivAt_id u).add_const a
  convert hlin.mul (hlin.log hu) using 1; field_simp [hu]

private lemma deriv_one_nonpos_aux {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    let c : ℝ := (2 : ℝ) ^ (k - 1)
    (k : ℝ) * ((x + c - 1) * Real.log (x + c - 1) + c * Real.log c) - x * Real.log x -
      ((k - 1 : ℕ) : ℝ) * (x + 2 * c - 1) * Real.log (x + 2 * c - 1) ≤ 0 := by
  intro c; have hc_ge : (2 : ℝ) ≤ c := two_le_two_pow_pred hk
  let g : ℝ → ℝ := fun u ↦ (k : ℝ) * ((u + (c - 1)) * Real.log (u + (c - 1))) +
    (k : ℝ) * c * Real.log c - (u + 0) * Real.log (u + 0) -
    ((k - 1 : ℕ) : ℝ) * ((u + (2 * c - 1)) * Real.log (u + (2 * c - 1)))
  let g' : ℝ → ℝ := fun u ↦
    (k : ℝ) * Real.log (u + c - 1) - Real.log u - ((k - 1 : ℕ) : ℝ) * Real.log (u + 2 * c - 1)
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
  have hg1 : g 1 = 0 := by
    dsimp only [g]; rw [show (1 : ℝ) + (c - 1) = c by ring,
      show (1 : ℝ) + (2 * c - 1) = 2 * c by ring, add_zero, Real.log_one, mul_zero, sub_zero,
      Real.log_mul two_ne_zero (by linarith),
      show Real.log c = ((k - 1 : ℕ) : ℝ) * Real.log 2 by dsimp only [c]; rw [Real.log_pow],
      hk_cast]; ring
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' u) u := fun u hu ↦ by
    have hu1 : (1 : ℝ) ≤ u := hu
    have h1 := ((hasDerivAt_add_mul_log (c - 1) u (by linarith)).const_mul (k : ℝ)).add_const
      ((k : ℝ) * c * Real.log c)
    have h3 := (h1.sub (hasDerivAt_add_mul_log 0 u (by linarith))).sub
      ((hasDerivAt_add_mul_log (2 * c - 1) u (by linarith)).const_mul ((k - 1 : ℕ) : ℝ))
    convert h3 using 1; dsimp only [g']; rw [add_zero, show u + (c - 1) = u + c - 1 by ring,
      show u + (2 * c - 1) = u + 2 * c - 1 by ring, hk_cast]; ring
  have hnonpos : ∀ u ∈ interior (Set.Ici (1 : ℝ)), deriv g u ≤ 0 := fun u hu ↦ by
    have hu1 : (1 : ℝ) ≤ u := interior_subset hu; rw [(hderiv u hu1).deriv]
    have hlog := Real.log_le_log (pow_pos (by linarith) k) (pow_add_le_mul_pow_pred hk hu1)
    rw [Real.log_pow, Real.log_mul (by linarith) (pow_pos (by linarith) (k - 1)).ne',
      Real.log_pow] at hlog; dsimp only [g']; linarith
  have hgx : g x ≤ 0 := hg1 ▸ antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    hnonpos (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
  dsimp only [g] at hgx; rw [add_zero, show x + (c - 1) = x + c - 1 by ring,
    show x + (2 * c - 1) = x + 2 * c - 1 by ring] at hgx; linarith

private lemma convex_rpow_aux {k : ℕ} (hk : 2 ≤ k) {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    let c : ℝ := (2 : ℝ) ^ (k - 1)
    c * (((x + c - 1) / c) ^ t + 1) ≤ x ^ t + 2 * c - 1 := by
  intro c; have hc_ge : (2 : ℝ) ≤ c := two_le_two_pow_pred hk; have hc_pos : 0 < c := by linarith
  have ha : 0 ≤ 1 / c := by positivity
  have hb : 0 ≤ (c - 1) / c := div_nonneg (by linarith) hc_pos.le
  have hab : 1 / c + (c - 1) / c = 1 := by
    rw [← add_div, show 1 + (c - 1) = c by ring, div_self hc_pos.ne']
  have hconv := (convexOn_rpow ht).2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ x))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) ha hb hab
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  rw [show 1 / c * x + (c - 1) / c = (x + c - 1) / c by
    rw [one_div, inv_mul_eq_div, ← add_div]; ring] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hc_pos.le
  rw [show c * (1 / c * x ^ t + (c - 1) / c) = x ^ t + c - 1 by
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul, mul_div_cancel₀ _ hc_pos.ne']
    ring] at hmul; linarith

private lemma rpow_add_le_of_le {k : ℕ} (hk : 2 ≤ k) {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    let c : ℝ := (2 : ℝ) ^ (k - 1)
    ((x + c - 1) ^ r + c ^ r) ^ k ≤
      (x ^ r + 2 * c - 1) * (x + 2 * c - 1) ^ (((k - 1 : ℕ) : ℝ) * r) := by
  intro c; let A : ℝ := x + c - 1; let B : ℝ := x + 2 * c - 1; let d : ℝ := 2 * c - 1
  have hc_ge : (2 : ℝ) ≤ c := two_le_two_pow_pred hk; have hc_pos : 0 < c := by linarith
  have hA_ge : c ≤ A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hx_pos : 0 < x := by linarith
  let f : ℝ → ℝ := fun t ↦ (k : ℝ) * Real.log (A ^ t + c ^ t) - Real.log (x ^ t + d) -
    (((k - 1 : ℕ) : ℝ) * Real.log B) * t
  let f' : ℝ → ℝ := fun t ↦ (k : ℝ) * (A ^ t * Real.log A + c ^ t * Real.log c) /
    (A ^ t + c ^ t) - x ^ t * Real.log x / (x ^ t + d) - ((k - 1 : ℕ) : ℝ) * Real.log B
  have hsum_pos : ∀ t : ℝ, 0 < A ^ t + c ^ t := fun t ↦
    add_pos (Real.rpow_pos_of_pos hA_pos t) (Real.rpow_pos_of_pos hc_pos t)
  have hxsum_pos : ∀ t : ℝ, 0 < x ^ t + d := fun t ↦ add_pos (Real.rpow_pos_of_pos hx_pos t) hd_pos
  have hf1 : f 1 = 0 := by
    dsimp only [f]
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (k - 1) + 1)
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, show A + c = B by dsimp [A, B]; ring,
      show x + d = B by dsimp [B, d]; ring, mul_one, hk_cast]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 := ((Real.hasStrictDerivAt_const_rpow hA_pos t).hasDerivAt.add
      (Real.hasStrictDerivAt_const_rpow hc_pos t).hasDerivAt).log (hsum_pos t).ne'
    have h2 := ((Real.hasStrictDerivAt_const_rpow hx_pos t).hasDerivAt.add_const d).log
      (hxsum_pos t).ne'
    have h3 : HasDerivAt (fun s : ℝ ↦ (((k - 1 : ℕ) : ℝ) * Real.log B) * s)
        (((k - 1 : ℕ) : ℝ) * Real.log B) t := by
      simpa using (hasDerivAt_id t).const_mul (((k - 1 : ℕ) : ℝ) * Real.log B)
    convert ((h1.const_mul (k : ℝ)).sub h2).sub h3 using 1; dsimp only [f', Pi.add_apply]; ring
  have hf'1_nonpos : f' 1 ≤ 0 := by
    have hB_mul : B * f' 1 = (k : ℝ) * (A * Real.log A + c * Real.log c) - x * Real.log x -
        ((k - 1 : ℕ) : ℝ) * B * Real.log B := by
      dsimp only [f']; rw [Real.rpow_one, Real.rpow_one, Real.rpow_one,
        show A + c = B by dsimp [A, B]; ring, show x + d = B by dsimp [B, d]; ring]
      field_simp [hB_pos.ne']
    have := deriv_one_nonpos_aux hk hx
    have hBf : B * f' 1 ≤ 0 := by dsimp only [A, B] at hB_mul ⊢; linarith
    nlinarith
  have hnonpos : ∀ t ∈ interior (Set.Ici (1 : ℝ)), deriv f t ≤ 0 := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ t := interior_subset ht; rw [(hderiv t).deriv]
    let p : ℝ → ℝ := fun s ↦ c ^ s / (A ^ s + c ^ s); let q : ℝ → ℝ := fun s ↦ d / (x ^ s + d)
    let L : ℝ := ((k - 1 : ℕ) : ℝ) * Real.log B + Real.log x - (k : ℝ) * Real.log A
    have hL_nn : 0 ≤ L := by
      have hlog := Real.log_le_log (pow_pos hA_pos k) (pow_add_le_mul_pow_pred hk hx)
      rw [Real.log_pow, Real.log_mul hx_pos.ne' (pow_pos hB_pos (k - 1)).ne', Real.log_pow] at hlog
      dsimp only [L, A, B] at hlog ⊢; linarith
    have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ div_pos hd_pos (hxsum_pos s)
    have hq_le : q t ≤ q 1 := div_le_div_of_nonneg_left hd_pos.le (hxsum_pos 1)
      (by linarith [Real.rpow_le_rpow_of_exponent_le hx ht1])
    have hpq_ge : p 1 / q 1 ≤ p t / q t := by
      have h1 : p 1 / q 1 = c / d := by
        dsimp only [p, q]; rw [Real.rpow_one, Real.rpow_one, Real.rpow_one,
          show A + c = B by dsimp [A, B]; ring, show x + d = B by dsimp [B, d]; ring]
        field_simp [hB_pos.ne', hd_pos.ne']
      have hconv := convex_rpow_aux hk hx ht1; dsimp only [] at hconv
      have ht_eq : p t / q t = (x ^ t + d) / (d * ((A / c) ^ t + 1)) := by
        dsimp only [p, q]; rw [Real.div_rpow hA_pos.le hc_pos.le t]
        field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hc_pos t).ne', (hsum_pos t).ne']
      rw [h1, ht_eq, div_le_div_iff₀ hd_pos
        (mul_pos hd_pos (add_pos (Real.rpow_pos_of_pos (div_pos hA_pos hc_pos) t) zero_lt_one))]
      dsimp only [A, d] at hconv ⊢; nlinarith [hd_pos]
    have hdiv_eq : ∀ s : ℝ, f' s / q s = -L / q s - (k : ℝ) * (p s / q s) * Real.log (A / c) +
        Real.log x := fun s ↦ by
      dsimp only [f', p, q, L]; rw [Real.log_div hA_pos.ne' hc_pos.ne']
      field_simp [hd_pos.ne', (hsum_pos s).ne', (hxsum_pos s).ne']; ring
    have hterm1 : -L / q t ≤ -L / q 1 := by
      have h := div_le_div_of_nonneg_left hL_nn (hq_pos t) hq_le; rw [neg_div, neg_div]; linarith
    have hterm2 : -(k : ℝ) * (p t / q t) * Real.log (A / c) ≤
        -(k : ℝ) * (p 1 / q 1) * Real.log (A / c) := by
      have hlog_Ac_nn : 0 ≤ Real.log (A / c) := Real.log_nonneg ((one_le_div hc_pos).mpr hA_ge)
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpq_ge (Nat.cast_nonneg k)) hlog_Ac_nn]
    have hf_div_nonpos : f' t / q t ≤ 0 := (by rw [hdiv_eq t, hdiv_eq 1]; linarith :
      f' t / q t ≤ f' 1 / q 1).trans (div_nonpos_of_nonpos_of_nonneg hf'1_nonpos (hq_pos 1).le)
    nlinarith [hq_pos t, div_mul_cancel₀ (f' t) (hq_pos t).ne']
  have hfr : f r ≤ 0 := hf1 ▸ antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦
      (hderiv t).differentiableAt.differentiableWithinAt)
    hnonpos (by simp : (1 : ℝ) ∈ Set.Ici 1) hr hr
  have hexp_le : Real.exp ((k : ℝ) * Real.log (A ^ r + c ^ r)) ≤
      Real.exp (Real.log (x ^ r + d) + (((k - 1 : ℕ) : ℝ) * r) * Real.log B) :=
    Real.exp_le_exp.mpr (by dsimp only [f] at hfr; linarith)
  rw [mul_comm (k : ℝ), Real.exp_mul, Real.exp_log (hsum_pos r), Real.rpow_natCast,
    Real.exp_add, Real.exp_log (hxsum_pos r), mul_comm (((k - 1 : ℕ) : ℝ) * r), Real.exp_mul,
    Real.exp_log hB_pos] at hexp_le
  dsimp only [A, B, d] at hexp_le; rw [← add_sub_assoc] at hexp_le; exact hexp_le

end ThreeVarInequality

/-! ### 2. Weighted Entropy-Chain Induction -/
section EntropyChain
private noncomputable def finPrefixCondEnt {k : ℕ} (p : PMF (Fin k → Bool)) (j : Fin k) : ℝ :=
  condEntropyRVReal (fun x : Fin k → Bool ↦ x j)
    (fun (x : Fin k → Bool) (i : Fin j.val) ↦ x ⟨i.val, i.isLt.trans j.isLt⟩)
    p.toMeasure

private lemma two_point_gibbs_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) :
    a * Real.log (u / a) + b * Real.log (v / b) ≤ Real.log (u + v) := by
  have huv : 0 < u + v := add_pos hu hv
  have hterm : ∀ {t z : ℝ}, 0 ≤ t → 0 < z →
      t * Real.log (z / t) - t * Real.log (u + v) ≤ z / (u + v) - t := fun {t z} ht hz ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [zero_mul, sub_zero]; exact div_nonneg hz.le huv.le
    · have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hz (mul_pos huv ht_pos))) ht_pos.le
      rw [Real.log_div hz.ne' (mul_pos huv ht_pos).ne', Real.log_mul huv.ne' ht_pos.ne'] at hlog
      have hl : t * Real.log (z / t) - t * Real.log (u + v) =
          t * (Real.log z - (Real.log (u + v) + Real.log t)) := by
        rw [Real.log_div hz.ne' ht_pos.ne']; ring
      have hr : t * (z / ((u + v) * t) - 1) = z / (u + v) - t := by field_simp [ht_pos.ne', huv.ne']
      linarith
  have ha_le := hterm ha hu; have hb_le := hterm hb hv
  have hsum : u / (u + v) + v / (u + v) = 1 := by field_simp [huv.ne']
  have hadd : (a + b) * Real.log (u + v) = Real.log (u + v) := by rw [hab, one_mul]
  linarith

private lemma geom_mean_add_le {k : ℕ} (hk : 1 ≤ k) {u v : Fin k → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (huv : ∀ j, 0 < u j + v j) :
    (∏ j : Fin k, u j) ^ (1 / (k : ℝ)) + (∏ j : Fin k, v j) ^ (1 / (k : ℝ)) ≤
      (∏ j : Fin k, (u j + v j)) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin k)), (1 / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hk_pos.ne']
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (k : ℝ))
    (fun j ↦ u j / (u j + v j)) (fun _ _ ↦ by positivity) hw_sum
    (fun j _ ↦ div_nonneg (hu j) (huv j).le)
  have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (k : ℝ))
    (fun j ↦ v j / (u j + v j)) (fun _ _ ↦ by positivity) hw_sum
    (fun j _ ↦ div_nonneg (hv j) (huv j).le)
  have hprod_pos : 0 < (∏ j : Fin k, (u j + v j)) ^ (1 / (k : ℝ)) :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ huv j) _
  have hsum_rhs : (∑ j : Fin k, 1 / (k : ℝ) * (u j / (u j + v j))) +
      ∑ j : Fin k, 1 / (k : ℝ) * (v j / (u j + v j)) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin k, (1 / (k : ℝ) * (u j / (u j + v j)) + 1 / (k : ℝ) * (v j / (u j + v j)))
        = ∑ j : Fin k, (1 / (k : ℝ)) * ((u j + v j) / (u j + v j)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ _j : Fin k, (1 / (k : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [div_self (huv j).ne', mul_one]
      _ = 1 := hw_sum
  have hrew : ∀ (z : Fin k → ℝ), (∀ j, 0 ≤ z j) →
      (∏ j : Fin k, (z j / (u j + v j)) ^ (1 / (k : ℝ))) *
        (∏ j : Fin k, (u j + v j)) ^ (1 / (k : ℝ)) = (∏ j : Fin k, z j) ^ (1 / (k : ℝ)) :=
    fun z hz ↦ by
      rw [Real.finsetProd_rpow Finset.univ (fun j ↦ z j / (u j + v j))
          (fun j _ ↦ div_nonneg (hz j) (huv j).le) _,
        ← Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ div_nonneg (hz j) (huv j).le)
          (Finset.prod_nonneg fun j _ ↦ (huv j).le),
        ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ div_mul_cancel₀ _ (huv j).ne'
  have hmul := mul_le_mul_of_nonneg_right (by linarith :
    (∏ j : Fin k, (u j / (u j + v j)) ^ (1 / (k : ℝ))) +
      (∏ j : Fin k, (v j / (u j + v j)) ^ (1 / (k : ℝ))) ≤ 1) hprod_pos.le
  rw [add_mul, one_mul, hrew u hu, hrew v hv] at hmul; exact hmul

private lemma finPrefixCondEnt_eq_sub_subsetEntropyReal {k : ℕ}
    (p : PMF (Fin k → Bool)) (j : Fin k) :
    finPrefixCondEnt p j =
      subsetEntropyReal p.toMeasure (Finset.univ.filter (· ≤ j)) -
        subsetEntropyReal p.toMeasure (Finset.univ.filter (· < j)) := by
  let U : (Fin k → Bool) → Bool := fun x ↦ x j
  let V : (Fin k → Bool) → (Fin j.val → Bool) := fun x i ↦ x ⟨i.val, i.isLt.trans j.isLt⟩
  have hU : Measurable U := measurable_pi_apply j
  have hV : Measurable V := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let Sle : Finset (Fin k) := Finset.univ.filter (· ≤ j)
  let Slt : Finset (Fin k) := Finset.univ.filter (· < j)
  let eLe : Bool × (Fin j.val → Bool) ≃ᵐ (↥Sle → Bool) :=
    { toEquiv :=
        { toFun := fun ⟨b, f⟩ r ↦ if h : r.val.val < j.val then f ⟨r.val.val, h⟩ else b
          invFun := fun g ↦ (g ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩,
            fun i ↦ g ⟨⟨i.val, i.isLt.trans j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr i.isLt.le⟩⟩)
          left_inv := fun ⟨b, f⟩ ↦ by ext1 <;> [simp; (ext ⟨i, hi⟩; simp [hi])]
          right_inv := fun g ↦ by
            ext ⟨r, hr⟩; have hr_le : r.val ≤ j.val := (Finset.mem_filter.mp hr).2
            by_cases hlt : r.val < j.val
            · simp [hlt]
            · have hrj : r = j := Fin.ext (by omega); subst hrj; simp }
      measurable_toFun := measurable_pi_iff.mpr fun r ↦ by
        dsimp only [Equiv.coe_fn_mk]
        split_ifs <;> [exact (measurable_pi_apply _).comp measurable_snd; exact measurable_fst]
      measurable_invFun := Measurable.prodMk (measurable_pi_apply _)
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) }
  let eLt : (Fin j.val → Bool) ≃ᵐ (↥Slt → Bool) :=
    { toEquiv :=
        { toFun := fun f r ↦ f ⟨r.val.val, (Finset.mem_filter.mp r.property).2⟩
          invFun := fun g i ↦ g ⟨⟨i.val, i.isLt.trans j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
  have hLe_comp : eLe ∘ (fun x ↦ (U x, V x)) = Sle.restrict := by
    funext x; ext ⟨r, hr⟩; have hr_le : r.val ≤ j.val := (Finset.mem_filter.mp hr).2
    dsimp only [Function.comp_apply, eLe, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk, U, V,
      Finset.restrict]
    split_ifs with hlt <;> [rfl; (have hrj : r = j := Fin.ext (by omega); subst hrj; rfl)]
  have h1 : shannonEntropyRVReal (fun x ↦ (U x, V x)) p.toMeasure =
      subsetEntropyReal p.toMeasure Sle := by
    rw [← shannonEntropyRVReal_comp_equiv eLe (hU.prodMk hV).aemeasurable, hLe_comp,
      subsetEntropyReal_eq_shannonEntropyReal, shannonEntropyRVReal_def]
  have h2 : shannonEntropyRVReal V p.toMeasure = subsetEntropyReal p.toMeasure Slt := by
    rw [← shannonEntropyRVReal_comp_equiv eLt hV.aemeasurable,
      show (⇑eLt ∘ V) = Slt.restrict from rfl,
      subsetEntropyReal_eq_shannonEntropyReal, shannonEntropyRVReal_def]
  have hchain := shannonEntropyRVReal_prod_eq_right
    (P := p.toMeasure) hU.aemeasurable hV.aemeasurable
  change condEntropyRVReal U V p.toMeasure = _; linarith

private lemma subsetEntropyReal_pmf_map_insert_zero {k : ℕ}
    (p : PMF (Fin (k + 1) → Bool)) (S : Finset (Fin k)) :
    let π₀ : (Fin (k + 1) → Bool) → Bool := fun x ↦ x 0
    let tail : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun x i ↦ x i.succ
    subsetEntropyReal p.toMeasure (insert 0 (S.image Fin.succ)) =
      pmfShannonEntropyReal (p.map π₀) +
        ∑ c : Bool, if hc : p.map π₀ c ≠ 0 then
          (p.map π₀ c).toReal * subsetEntropyReal ((p.fiberCond π₀ c hc).map tail).toMeasure S
        else 0 := by
  intro π₀ tail; let S' : Finset (Fin (k + 1)) := insert 0 (S.image Fin.succ)
  have hmeasS' : Measurable (S'.restrict : (Fin (k + 1) → Bool) → (↥S' → Bool)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val
  have hmeasS : Measurable (S.restrict : (Fin k → Bool) → (↥S → Bool)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map _ p hmeasS',
    shannonEntropyReal_toMeasure]
  let eS : (↥S' → Bool) ≃ Bool × (↥S → Bool) :=
    { toFun := fun f ↦ (f ⟨0, Finset.mem_insert_self 0 _⟩,
        fun i ↦ f ⟨i.val.succ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩)
      invFun := fun ⟨c, g⟩ r ↦ if h : r.val = 0 then c else
        g ⟨⟨r.val.val - 1, by have := r.val.isLt; omega⟩, by
          have hrS : r.val ∈ S.image Fin.succ := (Finset.mem_insert.mp r.property).resolve_left h
          rcases Finset.mem_image.mp hrS with ⟨i', hi', hii'⟩
          have hr_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h)
          have heq : (⟨r.val.val - 1, by have := r.val.isLt; omega⟩ : Fin k) = i' := by
            ext; simp [← hii']
          exact heq ▸ hi'⟩
      left_inv := fun f ↦ by
        ext ⟨r, hr⟩; by_cases h : r = 0
        · subst h; simp
        · simp only [h, ↓reduceDIte]; congr 1; ext
          exact Nat.succ_pred_eq_of_pos (Fin.pos_of_ne_zero h)
      right_inv := fun ⟨c, g⟩ ↦ by ext1 <;> [simp; (ext ⟨i, hi⟩; simp)] }
  let qS : PMF (Bool × (↥S → Bool)) := p.map fun x ↦ (π₀ x, S.restrict (tail x))
  have hmap_qS : (p.map S'.restrict).map eS = qS := by simp only [qS, PMF.map_comp]; rfl
  rw [← pmfShannonEntropyReal_map_of_injective _ eS.injective, hmap_qS,
    pmfShannonEntropyReal_grouping qS Prod.fst]
  have hfst : qS.map Prod.fst = p.map π₀ := by simp only [qS, PMF.map_comp]; rfl
  have hsum_eq : (∑ y : Bool, if hy : qS.map Prod.fst y ≠ 0 then
      (qS.map Prod.fst y).toReal * pmfShannonEntropyReal (qS.fiberCond Prod.fst y hy) else 0) =
      ∑ c : Bool, if hc : p.map π₀ c ≠ 0 then
        (p.map π₀ c).toReal *
          subsetEntropyReal ((p.fiberCond π₀ c hc).map tail).toMeasure S else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : p.map π₀ c ≠ 0
    · have hc' : qS.map Prod.fst c ≠ 0 := hfst.symm ▸ hc
      rw [dite_eq_left hc', dite_eq_left hc, hfst]; congr 1
      have hinj : Set.InjOn Prod.snd (qS.fiberCond Prod.fst c hc').support := by
        rintro ⟨c₁, y₁⟩ hy₁ ⟨c₂, y₂⟩ hy₂ heq
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff] at hy₁ hy₂
        exact Prod.ext (hy₁.1.trans hy₂.1.symm) heq
      have hcond_eq : (qS.fiberCond Prod.fst c hc').map Prod.snd =
          ((p.fiberCond π₀ c hc).map tail).map S.restrict := by
        rw [PMF.map_comp]; ext y
        simp only [PMF.map_apply, PMF.fiberCond_apply, qS, hfst, tsum_fintype]
        rw [Finset.sum_eq_single (c, y)]
        · rw [Set.indicator_of_mem (by simp : (c, y) ∈ Prod.fst ⁻¹' {c}),
            ite_eq_left rfl, PMF.map_apply, tsum_fintype, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h1 : π₀ x = c <;> by_cases h2 : S.restrict (tail x) = y <;>
            simp [h1, h2, Prod.ext_iff, eq_comm, Ne.symm]
        · rintro ⟨c', y'⟩ _ hne; by_cases hy' : y' = y
          · subst hy'; simp [show c' ≠ c from fun h ↦ hne (Prod.ext h rfl)]
          · simp [Ne.symm hy']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [← (pmfShannonEntropyReal_map_eq_iff _ Prod.snd).mpr hinj, hcond_eq,
        subsetEntropyReal_eq_shannonEntropyReal,
        PMF.toMeasure_map _ ((p.fiberCond π₀ c hc).map tail) hmeasS, shannonEntropyReal_toMeasure]
    · have hc' : ¬ qS.map Prod.fst c ≠ 0 := by rwa [hfst]
      rw [dite_eq_right hc', dite_eq_right hc]
  rw [hsum_eq, hfst]

private lemma finPrefixCondEnt_succ {k : ℕ} (p : PMF (Fin (k + 1) → Bool)) (j : Fin k) :
    let π₀ : (Fin (k + 1) → Bool) → Bool := fun x ↦ x 0
    let tail : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun x i ↦ x i.succ
    finPrefixCondEnt p j.succ =
      ∑ c : Bool, if hc : p.map π₀ c ≠ 0 then
        (p.map π₀ c).toReal * finPrefixCondEnt ((p.fiberCond π₀ c hc).map tail) j
      else 0 := by
  intro π₀ tail; rw [finPrefixCondEnt_eq_sub_subsetEntropyReal]
  have hle_eq : (Finset.univ.filter (· ≤ j.succ) : Finset (Fin (k + 1))) =
      insert 0 ((Finset.univ.filter (· ≤ j)).image Fin.succ) := by
    ext i; induction i using Fin.cases with | zero => simp | succ r => simp [Fin.succ_le_succ_iff]
  have hlt_eq : (Finset.univ.filter (· < j.succ) : Finset (Fin (k + 1))) =
      insert 0 ((Finset.univ.filter (· < j)).image Fin.succ) := by
    ext i; induction i using Fin.cases with | zero => simp | succ r => simp [Fin.succ_lt_succ_iff]
  rw [hle_eq, hlt_eq, subsetEntropyReal_pmf_map_insert_zero, subsetEntropyReal_pmf_map_insert_zero,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : p.map π₀ c ≠ 0
  · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc,
      finPrefixCondEnt_eq_sub_subsetEntropyReal, mul_sub]
  · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc, sub_zero]

private lemma finPrefixCondEnt_le_log_two {k : ℕ} (q : PMF (Fin k → Bool)) (j : Fin k) :
    finPrefixCondEnt q j ≤ Real.log 2 := by
  have hU : Measurable (fun x : Fin k → Bool ↦ x j) := measurable_pi_apply j
  have hV : Measurable (fun (x : Fin k → Bool) (i : Fin j.val) ↦
      x ⟨i.val, i.isLt.trans j.isLt⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  refine (condEntropyRVReal_le_shannonEntropyRVReal hU.aemeasurable hV.aemeasurable).trans ?_
  rw [shannonEntropyRVReal_def]
  simpa [Fintype.card_bool] using shannonEntropyReal_le_log_card (q.toMeasure.map fun x ↦ x j)

private lemma finPrefixCondEnt_zero_succ {k : ℕ} (p : PMF (Fin (k + 1) → Bool)) :
    let π₀ : (Fin (k + 1) → Bool) → Bool := fun x ↦ x 0
    finPrefixCondEnt p 0 =
      Real.negMulLog (p.map π₀ false).toReal + Real.negMulLog (p.map π₀ true).toReal := by
  intro π₀; rw [finPrefixCondEnt_eq_sub_subsetEntropyReal]
  have hle : (Finset.univ.filter (· ≤ (0 : Fin (k + 1))) : Finset (Fin (k + 1))) = {0} := by
    ext i; simp
  have hlt : (Finset.univ.filter (· < (0 : Fin (k + 1))) : Finset (Fin (k + 1))) = ∅ := by
    ext i; simp
  have hmap0 : p.toMeasure.map ({0} : Finset (Fin (k + 1))).restrict =
      ((p.map π₀).map (fun c (_ : ↥({0} : Finset (Fin (k + 1)))) ↦ c)).toMeasure := by
    rw [PMF.toMeasure_map ({0} : Finset (Fin (k + 1))).restrict p
        (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val), PMF.map_comp]
    congr 2; funext x; ext ⟨r, hr⟩
    have hr0 : r = 0 := Finset.mem_singleton.mp hr; subst hr0; rfl
  rw [hle, hlt, subsetEntropyReal_empty, sub_zero, subsetEntropyReal_eq_shannonEntropyReal,
    hmap0, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦
      congrFun h ⟨0, Finset.mem_singleton_self 0⟩), pmfShannonEntropyReal_def,
    Fintype.sum_bool, add_comm]

private lemma prob_all_false_succ {k : ℕ} (p : PMF (Fin (k + 1) → Bool))
    (hc : p.map (fun x ↦ x 0) false ≠ 0) :
    let π₀ : (Fin (k + 1) → Bool) → Bool := fun x ↦ x 0
    let tail : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun x i ↦ x i.succ
    (p.map π₀ false).toReal * (((p.fiberCond π₀ false hc).map tail) (fun _ ↦ false)).toReal =
      (p (fun _ ↦ false)).toReal := by
  intro π₀ tail
  have hterm : ((p.fiberCond π₀ false hc).map tail) (fun _ ↦ false) =
      p (fun _ ↦ false) * (p.map π₀ false)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun _ ↦ false)]
    · split_ifs with h
      · simp [PMF.fiberCond_apply, π₀]
      · exact False.elim (h rfl)
    · intro x _ hx
      by_cases htail : (fun _ : Fin k ↦ false) = tail x
      · have hx0 : π₀ x ≠ false := fun h0 ↦ hx <| by
          ext i; induction i using Fin.cases with
          | zero => exact h0 | succ r => exact (congrFun htail r).symm
        split_ifs; simp [PMF.fiberCond_apply, π₀, hx0]
      · simp only [ite_eq_right_iff]; intro heq; exact False.elim (htail heq)
    · simp [tail]
  rw [hterm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h_ne : (p.map π₀ false).toReal ≠ 0 :=
    (ENNReal.toReal_pos hc ((p.map π₀).apply_ne_top false)).ne'
  field_simp [h_ne]

private lemma prob_all_false_eq_zero_of_head {k : ℕ} (p : PMF (Fin (k + 1) → Bool))
    (hc : p.map (fun x ↦ x 0) false = 0) : p (fun _ ↦ false) = 0 := by
  have hle : p (fun _ ↦ false) ≤ p.map (fun x ↦ x 0) false := by
    rw [PMF.map_apply, tsum_fintype]
    exact le_trans (by simp)
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (fun _ ↦ false)))
  exact le_antisymm (hle.trans_eq hc) zero_le

private lemma entropy_chain_bound {k : ℕ} (hk : 1 ≤ k) (p : PMF (Fin k → Bool))
    {w : Fin k → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_le : ∀ j, w j ≤ 1) (hw_mono : Monotone w) :
    ∑ j : Fin k, w j * finPrefixCondEnt p j + (p (fun _ ↦ false)).toReal * Real.log 2 ≤
      (1 / (k : ℝ)) *
        ∑ j : Fin k, w j * Real.log ((2 : ℝ) ^ (1 / w j) + (2 : ℝ) ^ k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hcond : finPrefixCondEnt p 0 = pmfShannonEntropyReal p := by
      rw [finPrefixCondEnt_eq_sub_subsetEntropyReal,
        show (Finset.univ.filter (· ≤ (0 : Fin 1))) = Finset.univ from by
          ext i; simp [Fin.eq_zero i],
        show (Finset.univ.filter (· < (0 : Fin 1))) = ∅ from by ext i; simp [Fin.eq_zero i],
        subsetEntropyReal_univ, subsetEntropyReal_empty, sub_zero, shannonEntropyReal_toMeasure]
    let f0 : Fin 1 → Bool := fun _ ↦ false; let f1 : Fin 1 → Bool := fun _ ↦ true
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
      ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : g 0 <;> [left; right] <;> ext i <;> rw [Fin.eq_zero i, h0]
    have hfne : f0 ≠ f1 := fun h ↦ Bool.false_ne_true (congrFun h 0)
    have hsum1 : (p f0).toReal + (p f1).toReal = 1 := by
      have h := p.sum_toReal_eq_one; rwa [huniv, Finset.sum_pair hfne] at h
    rw [hcond, pmfShannonEntropyReal_def, huniv, Finset.sum_pair hfne]
    set a : ℝ := (p f0).toReal; set b : ℝ := (p f1).toReal
    have hu_pos : 0 < (2 : ℝ) ^ (1 / w 0) := Real.rpow_pos_of_pos zero_lt_two _
    have hg := two_point_gibbs_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hsum1 hu_pos zero_lt_one
    have ha_t : w 0 * Real.negMulLog a + a * Real.log 2 =
        w 0 * (a * Real.log ((2 : ℝ) ^ (1 / w 0) / a)) := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p f0)) with ha0 | ha_pos
      · simp [a, ← ha0]
      · rw [Real.log_div hu_pos.ne' ha_pos.ne', Real.log_rpow zero_lt_two, Real.negMulLog]
        have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'; field_simp; ring
    have hb_t : w 0 * Real.negMulLog b = w 0 * (b * Real.log (1 / b)) := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p f1)) with hb0 | hb_pos
      · simp [b, ← hb0]
      · rw [Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub, Real.negMulLog]; ring
    rw [show w 0 * (Real.negMulLog a + Real.negMulLog b) + a * Real.log 2 =
        w 0 * (a * Real.log ((2 : ℝ) ^ (1 / w 0) / a) + b * Real.log (1 / b)) by linarith,
      Nat.cast_one, div_one, one_mul, pow_one,
      show (2 : ℝ) ^ (1 / w 0) + 2 - 1 = (2 : ℝ) ^ (1 / w 0) + 1 by ring]
    exact mul_le_mul_of_nonneg_left hg (hw_pos 0).le
  | succ k hk ih =>
    let π₀ : (Fin (k + 1) → Bool) → Bool := fun x ↦ x 0
    let tail : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun x i ↦ x i.succ
    let a : ℝ := (p.map π₀ false).toReal; let b : ℝ := (p.map π₀ true).toReal
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg; have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
    have hab : a + b = 1 := by
      have h := (p.map π₀).sum_toReal_eq_one; rwa [Fintype.sum_bool, add_comm] at h
    let U : ℝ := (1 / (k : ℝ)) *
      ∑ j : Fin k, w j.succ * Real.log ((2 : ℝ) ^ (1 / w j.succ) + (2 : ℝ) ^ k - 1)
    let V : ℝ := (1 / (k : ℝ)) * ∑ j : Fin k, w j.succ * Real.log ((2 : ℝ) ^ k)
    have hV_eq : V = ∑ j : Fin k, w j.succ * Real.log 2 := by
      dsimp only [V]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [Real.log_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hk_pos.ne']
    have hsplit :
        ∑ j : Fin (k + 1), w j * finPrefixCondEnt p j + (p (fun _ ↦ false)).toReal * Real.log 2 ≤
          w 0 * (Real.negMulLog a + Real.negMulLog b) + a * U + b * V := by
      rw [Fin.sum_univ_succ, finPrefixCondEnt_zero_succ p]
      simp_rw [finPrefixCondEnt_succ p, Fintype.sum_bool, mul_add, Finset.sum_add_distrib]
      have ha_branch : (∑ j : Fin k, w j.succ * (if hc : p.map π₀ false ≠ 0 then
            a * finPrefixCondEnt ((p.fiberCond π₀ false hc).map tail) j else 0)) +
          (p (fun _ ↦ false)).toReal * Real.log 2 ≤ a * U := by
        by_cases hfa : p.map π₀ false = 0
        · simp [hfa, prob_all_false_eq_zero_of_head p hfa, show a = 0 by simp [a, hfa]]
        · have hih := mul_le_mul_of_nonneg_left (ih ((p.fiberCond π₀ false hfa).map tail)
            (fun j ↦ hw_pos j.succ) (fun j ↦ hw_le j.succ)
            (fun i j hij ↦ hw_mono (Fin.succ_le_succ_iff.mpr hij))) ha_nn
          have hsum_f : (∑ j : Fin k, w j.succ * (if hc : p.map π₀ false ≠ 0 then
              a * finPrefixCondEnt ((p.fiberCond π₀ false hc).map tail) j else 0)) =
              a * ∑ j : Fin k, w j.succ *
                finPrefixCondEnt ((p.fiberCond π₀ false hfa).map tail) j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left hfa]; ring
          rw [hsum_f, ← prob_all_false_succ p hfa]; linarith
      have hb_branch : (∑ j : Fin k, w j.succ * (if hc : p.map π₀ true ≠ 0 then
            b * finPrefixCondEnt ((p.fiberCond π₀ true hc).map tail) j else 0)) ≤ b * V := by
        by_cases htr : p.map π₀ true = 0
        · simp [htr, show b = 0 by simp [b, htr]]
        · have hsum_t : (∑ j : Fin k, w j.succ * (if hc : p.map π₀ true ≠ 0 then
              b * finPrefixCondEnt ((p.fiberCond π₀ true hc).map tail) j else 0)) =
              b * ∑ j : Fin k, w j.succ *
                finPrefixCondEnt ((p.fiberCond π₀ true htr).map tail) j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left htr]; ring
          rw [hsum_t, hV_eq]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (finPrefixCondEnt_le_log_two _ j) (hw_pos j.succ).le) hb_nn
      linarith
    have hgibbs : w 0 * (Real.negMulLog a + Real.negMulLog b) + a * U + b * V ≤
        w 0 * Real.log (Real.exp (U / w 0) + Real.exp (V / w 0)) := by
      have hg := two_point_gibbs_le ha_nn hb_nn hab
        (Real.exp_pos (U / w 0)) (Real.exp_pos (V / w 0))
      have ha_t : w 0 * Real.negMulLog a + a * U =
          w 0 * (a * Real.log (Real.exp (U / w 0) / a)) := by
        rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
        · simp [← ha0]
        · rw [Real.log_div (Real.exp_pos _).ne' ha_pos.ne', Real.log_exp, Real.negMulLog]
          have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'; field_simp; ring
      have hb_t : w 0 * Real.negMulLog b + b * V =
          w 0 * (b * Real.log (Real.exp (V / w 0) / b)) := by
        rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
        · simp [← hb0]
        · rw [Real.log_div (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp, Real.negMulLog]
          have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'; field_simp; ring
      linarith [mul_le_mul_of_nonneg_left hg (hw_pos 0).le]
    let u_j : Fin k → ℝ := fun j ↦
      ((2 : ℝ) ^ (1 / w j.succ) + (2 : ℝ) ^ k - 1) ^ (w j.succ / w 0)
    let v_j : Fin k → ℝ := fun j ↦ ((2 : ℝ) ^ k) ^ (w j.succ / w 0)
    have hpow2_k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k :=
        (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) hk)
      exact_mod_cast this
    have hu_base_pos : ∀ j : Fin k, 0 < (2 : ℝ) ^ (1 / w j.succ) + (2 : ℝ) ^ k - 1 := fun j ↦ by
      linarith [Real.one_le_rpow one_le_two (div_nonneg zero_le_one (hw_pos j.succ).le)]
    have hu_pos : ∀ j : Fin k, 0 < u_j j := fun j ↦ Real.rpow_pos_of_pos (hu_base_pos j) _
    have hv_pos : ∀ j : Fin k, 0 < v_j j := fun j ↦ Real.rpow_pos_of_pos (pow_pos zero_lt_two k) _
    have hexpU : Real.exp (U / w 0) = (∏ j : Fin k, u_j j) ^ (1 / (k : ℝ)) := by
      have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'
      rw [Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hu_pos j),
        Real.log_prod fun j _ ↦ (hu_pos j).ne']
      congr 1; dsimp only [U, u_j]
      rw [div_eq_mul_one_div, mul_comm _ (1 / w 0), mul_left_comm, Finset.mul_sum,
        mul_comm _ (1 / (k : ℝ))]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_rpow (hu_base_pos j)]; ring
    have hexpV : Real.exp (V / w 0) = (∏ j : Fin k, v_j j) ^ (1 / (k : ℝ)) := by
      have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'
      rw [Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hv_pos j),
        Real.log_prod fun j _ ↦ (hv_pos j).ne']
      congr 1; dsimp only [V, v_j]
      rw [div_eq_mul_one_div, mul_comm _ (1 / w 0), mul_left_comm, Finset.mul_sum,
        mul_comm _ (1 / (k : ℝ))]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_rpow (pow_pos zero_lt_two k)]; ring
    have hlog_gm : w 0 * Real.log (Real.exp (U / w 0) + Real.exp (V / w 0)) ≤
        w 0 * Real.log ((∏ j : Fin k, (u_j j + v_j j)) ^ (1 / (k : ℝ))) := by
      rw [hexpU, hexpV]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (add_pos
        (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hu_pos j) _)
        (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hv_pos j) _))
        (geom_mean_add_le hk (fun j ↦ (hu_pos j).le) (fun j ↦ (hv_pos j).le)
          (fun j ↦ add_pos (hu_pos j) (hv_pos j)))) (hw_pos 0).le
    have hfinal : w 0 * Real.log ((∏ j : Fin k, (u_j j + v_j j)) ^ (1 / (k : ℝ))) ≤
        (1 / ((k + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (k + 1), w j * Real.log ((2 : ℝ) ^ (1 / w j) + (2 : ℝ) ^ (k + 1) - 1) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw0 : w 0 ≠ 0 := (hw_pos 0).ne'
      have hlog_step : ∀ j : Fin k, ((k + 1 : ℕ) : ℝ) * Real.log (u_j j + v_j j) ≤
          Real.log ((2 : ℝ) ^ (1 / w 0) + (2 : ℝ) ^ (k + 1) - 1) + (k : ℝ) * (w j.succ / w 0) *
            Real.log ((2 : ℝ) ^ (1 / w j.succ) + (2 : ℝ) ^ (k + 1) - 1) := fun j ↦ by
        have h3 := rpow_add_le_of_le (k := k + 1) (x := (2 : ℝ) ^ (1 / w j.succ))
          (r := w j.succ / w 0) (by omega)
          (Real.one_le_rpow one_le_two (div_nonneg zero_le_one (hw_pos j.succ).le))
          ((one_le_div (hw_pos 0)).mpr (hw_mono (Fin.zero_le j.succ)))
        dsimp only [] at h3
        have hxr : ((2 : ℝ) ^ (1 / w j.succ)) ^ (w j.succ / w 0) = (2 : ℝ) ^ (1 / w 0) := by
          rw [← Real.rpow_mul zero_le_two, div_mul_div_cancel₀ (hw_pos j.succ).ne']
        rw [show (2 : ℝ) ^ (k + 1 - 1) = (2 : ℝ) ^ k by simp,
          show 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by rw [pow_succ'], hxr,
          show ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) by simp] at h3
        have hpos_b : ∀ i : Fin (k + 1), 0 < (2 : ℝ) ^ (1 / w i) + (2 : ℝ) ^ (k + 1) - 1 :=
          fun i ↦ by linarith [Real.one_le_rpow one_le_two (div_nonneg zero_le_one (hw_pos i).le),
            show (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by rw [pow_succ']; linarith]
        have hlog := Real.log_le_log (pow_pos (add_pos (hu_pos j) (hv_pos j)) (k + 1)) h3
        rw [Real.log_pow, Real.log_mul (hpos_b 0).ne'
          (Real.rpow_pos_of_pos (hpos_b j.succ) _).ne', Real.log_rpow (hpos_b j.succ)] at hlog
        push_cast at hlog ⊢; exact hlog
      have hsum_step := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hlog_step j
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_step
      rw [Real.log_rpow (Finset.prod_pos fun j _ ↦ add_pos (hu_pos j) (hv_pos j)),
        Real.log_prod fun j _ ↦ (add_pos (hu_pos j) (hv_pos j)).ne']
      have hmul := mul_le_mul_of_nonneg_left hsum_step
        (div_nonneg (hw_pos 0).le (mul_nonneg hk_pos.le hk1_pos.le))
      calc w 0 * (1 / (k : ℝ) * ∑ j : Fin k, Real.log (u_j j + v_j j))
          = w 0 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (((k + 1 : ℕ) : ℝ) * ∑ j : Fin k, Real.log (u_j j + v_j j)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']
        _ ≤ _ := hmul
        _ = (1 / ((k + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (k + 1), w j * Real.log ((2 : ℝ) ^ (1 / w j) + (2 : ℝ) ^ (k + 1) - 1) := by
            rw [Fin.sum_univ_succ, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
            push_cast; congr 1
            · field_simp [hk_pos.ne', hk1_pos.ne']
            · refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hk_pos.ne', hk1_pos.ne', hw0]
    exact hsplit.trans (hgibbs.trans (hlog_gm.trans hfinal))

end EntropyChain

/-! ### 3. Bipartite Edge-Product Bound -/
section BipartiteEdgeBound
private noncomputable def indepFinsetUniformPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : PMF (V → Bool) :=
  have _ : Nonempty ↥G.indepFinsets := ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩
  (PMF.uniformFintype ↥G.indepFinsets).map fun S v ↦ decide (v ∈ S.val)

private lemma polymatroid_union_sub_le_sum_insert_sub {W : Type*} [DecidableEq W]
    {f : Finset W → ℝ} (hf : IsPolymatroidRank f) (A B : Finset W) (N : W → Finset W)
    (hN : ∀ b ∈ B, N b ⊆ A) :
    f (A ∪ B) - f A ≤ ∑ b ∈ B, (f (insert b (N b)) - f (N b)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B' hb ih =>
    rw [Finset.sum_insert hb, Finset.union_insert]
    have hNb : N b ⊆ A ∪ B' :=
      (hN b (Finset.mem_insert_self b B')).trans Finset.subset_union_left
    linarith [hf.insert_sub_le_insert_sub hNb b,
      ih fun b' hb' ↦ hN b' (Finset.mem_insert_of_mem hb')]

private lemma indepFinsetUniformPMF_local_cond_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (b : V) :
    subsetEntropyReal (indepFinsetUniformPMF G).toMeasure (insert b (G.neighborFinset b)) -
        subsetEntropyReal (indepFinsetUniformPMF G).toMeasure (G.neighborFinset b) ≤
      (((indepFinsetUniformPMF G).map (G.neighborFinset b).restrict) (fun _ ↦ false)).toReal *
        Real.log 2 := by
  let p : PMF (V → Bool) := indepFinsetUniformPMF G
  let S : Finset V := G.neighborFinset b; let y₀ : ↥S → Bool := fun _ ↦ false
  have hmeas : ∀ T : Finset V, Measurable (T.restrict : (V → Bool) → (↥T → Bool)) :=
    fun T ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  let qSb : PMF (↥(insert b S) → Bool) := p.map (insert b S).restrict
  let qS : PMF (↥S → Bool) := p.map S.restrict
  let π : (↥(insert b S) → Bool) → (↥S → Bool) :=
    Finset.restrict₂ (π := fun _ : V ↦ Bool) (Finset.subset_insert b S)
  have hmap_π : qSb.map π = qS := by simp only [qSb, qS, PMF.map_comp]; rfl
  change subsetEntropyReal p.toMeasure (insert b S) - subsetEntropyReal p.toMeasure S ≤
    (qS y₀).toReal * Real.log 2
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map _ p (hmeas (insert b S)), PMF.toMeasure_map _ p (hmeas S),
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
  have hgroup := pmfShannonEntropyReal_grouping qSb π
  have hdiff : pmfShannonEntropyReal qSb - pmfShannonEntropyReal qS =
      ∑ y : ↥S → Bool, if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy)) else 0 := by
    have hsum : (∑ y : ↥S → Bool, if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy)) else 0) =
        ∑ y : ↥S → Bool, if hy : qSb.map π y ≠ 0 then
          (qSb.map π y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y hy) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : qS y ≠ 0
      · have hy' : qSb.map π y ≠ 0 := hmap_π.symm ▸ hy
        rw [dite_eq_left hy, dite_eq_left hy']
        congr 1; exact congrArg (fun m ↦ (m y).toReal) hmap_π.symm
      · have hy' : ¬ qSb.map π y ≠ 0 := by rwa [hmap_π]
        rw [dite_eq_right hy, dite_eq_right hy']
    linarith [hgroup, show pmfShannonEntropyReal (qSb.map π) = pmfShannonEntropyReal qS by
      rw [hmap_π]]
  rw [hdiff]
  have hzero : ∀ y : ↥S → Bool, y ≠ y₀ →
      (if hy : qS y ≠ 0 then
        (qS y).toReal * pmfShannonEntropyReal (qSb.fiberCond π y (hmap_π.symm ▸ hy))
      else 0) = 0 := fun y hy_ne ↦ by
    split_ifs with hy
    · have hex : ∃ v : ↥S, y v = true := by
        by_contra hnot; apply hy_ne; funext v
        cases hvv : y v <;> [rfl; exact False.elim (hnot ⟨v, hvv⟩)]
      obtain ⟨v, hv⟩ := hex; let c := qSb.fiberCond π y (hmap_π.symm ▸ hy)
      have hfalse : ∀ z ∈ c.support, z ⟨b, Finset.mem_insert_self b S⟩ = false := by
        intro z hz
        rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hz
        obtain ⟨hπz, hzq⟩ := hz
        have _ : Nonempty ↥G.indepFinsets := ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩
        have hzq' : z ∈ ((PMF.uniformFintype ↥G.indepFinsets).map
            ((insert b S).restrict ∘ fun I w ↦ decide (w ∈ I.val))).support := by
          dsimp only [qSb, p, indepFinsetUniformPMF] at hzq; rwa [PMF.map_comp] at hzq
        obtain ⟨I, _, hIz⟩ := (PMF.mem_support_map_iff _ _ z).mp hzq'
        have hvI : v.val ∈ I.val := by
          have h1 : decide (v.val ∈ I.val) = y v := by
            have := congrFun hπz v; rw [← hIz] at this; simpa [π] using this
          exact of_decide_eq_true (hv ▸ h1)
        have hbv : G.Adj b v.val := (mem_neighborFinset G b v.val).mp v.property
        have hbI : b ∉ I.val :=
            fun hbI ↦ ((G.mem_indepFinsets I.val).mp I.property) hbI hvI hbv.ne hbv
        rw [← hIz]; simp [hbI]
      have hinj : Set.InjOn (fun _ : ↥(insert b S) → Bool ↦ ()) c.support := by
        intro z₁ hz₁ z₂ hz₂ _
        have hz₁π : π z₁ = y := (PMF.support_fiberCond _ _ _ _ ▸ hz₁).1
        have hz₂π : π z₂ = y := (PMF.support_fiberCond _ _ _ _ ▸ hz₂).1
        funext ⟨w, hw⟩; rcases Finset.mem_insert.mp hw with rfl | hwS
        · rw [hfalse z₁ hz₁, hfalse z₂ hz₂]
        · simpa [π] using (congrFun hz₁π ⟨w, hwS⟩).trans (congrFun hz₂π ⟨w, hwS⟩).symm
      have hc0 : pmfShannonEntropyReal c = 0 := le_antisymm
        (by rw [← (pmfShannonEntropyReal_map_eq_iff c (fun _ ↦ ())).mpr hinj]
            simpa using pmfShannonEntropyReal_le_log_card (c.map fun _ ↦ ()))
        (pmfShannonEntropyReal_nonneg c)
      rw [hc0, mul_zero]
    · rfl
  rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ hzero y hy)
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  split_ifs with hy₀
  · let c₀ := qSb.fiberCond π y₀ (hmap_π.symm ▸ hy₀)
    let evalB : (↥(insert b S) → Bool) → Bool := fun z ↦ z ⟨b, Finset.mem_insert_self b S⟩
    have hinj : Set.InjOn evalB c₀.support := by
      intro z₁ hz₁ z₂ hz₂ heval
      have hz₁π : π z₁ = y₀ := (PMF.support_fiberCond _ _ _ _ ▸ hz₁).1
      have hz₂π : π z₂ = y₀ := (PMF.support_fiberCond _ _ _ _ ▸ hz₂).1
      funext ⟨w, hw⟩; rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact heval
      · simpa [π] using (congrFun hz₁π ⟨w, hwS⟩).trans (congrFun hz₂π ⟨w, hwS⟩).symm
    have hcle : pmfShannonEntropyReal c₀ ≤ Real.log 2 := by
      rw [← (pmfShannonEntropyReal_map_eq_iff c₀ evalB).mpr hinj]
      simpa using pmfShannonEntropyReal_le_log_card (c₀.map evalB)
    exact mul_le_mul_of_nonneg_left hcle ENNReal.toReal_nonneg
  · exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

private lemma subsetEntropyReal_map_comp_embedding {α V : Type*}
    (p : PMF (V → Bool)) (g : α → V) (hg : Function.Injective g) (T : Finset α) :
    subsetEntropyReal p.toMeasure (by classical exact T.image g) =
      subsetEntropyReal (p.map fun x j ↦ x (g j)).toMeasure T := by
  classical
  have hmeas_img : Measurable ((T.image g).restrict : (V → Bool) → (↥(T.image g) → Bool)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val
  have hmeas_T : Measurable (T.restrict : (α → Bool) → (↥T → Bool)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.val
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map _ p hmeas_img, PMF.toMeasure_map _ (p.map fun x j ↦ x (g j)) hmeas_T,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, PMF.map_comp]
  let equivT : ↥T ≃ ↥(T.image g) :=
    { toFun := fun j ↦ ⟨g j.val, Finset.mem_image_of_mem g j.property⟩
      invFun := fun r ↦ ⟨(Finset.mem_image.mp r.property).choose,
          (Finset.mem_image.mp r.property).choose_spec.1⟩
      left_inv := fun j ↦ Subtype.ext <| hg (Finset.mem_image.mp
        (Finset.mem_image_of_mem g j.property)).choose_spec.2
      right_inv := fun r ↦ Subtype.ext (Finset.mem_image.mp r.property).choose_spec.2 }
  let e : (↥(T.image g) → Bool) ≃ (↥T → Bool) :=
    { toFun := fun f j ↦ f (equivT j), invFun := fun h r ↦ h (equivT.symm r)
      left_inv := fun f ↦ by ext r; simp
      right_inv := fun h ↦ by ext j; simp }
  have hmap : (p.map (T.image g).restrict).map e = p.map (T.restrict ∘ fun x j ↦ x (g j)) := by
    rw [PMF.map_comp]; rfl
  rw [← hmap, pmfShannonEntropyReal_map_of_injective _ e.injective]

private lemma filter_le_image_eq_insert_filter_lt {n : ℕ} {α : Type*} [DecidableEq α]
    (h : Fin n → α) (k : Fin n) :
    (Finset.univ.filter (· ≤ k)).image h =
      insert (h k) ((Finset.univ.filter (· < k)).image h) := by
  ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨r, hr, hv⟩ ↦ (lt_or_eq_of_le hr).elim (fun hlt ↦ Or.inr ⟨r, hlt, hv⟩)
    (fun heq ↦ Or.inl (heq ▸ hv.symm)),
    fun hv ↦ hv.elim (fun heq ↦ ⟨k, le_rfl, heq.symm⟩) fun ⟨r, hlt, hv⟩ ↦ ⟨r, hlt.le, hv⟩⟩

/-- **Sah–Sawhney–Stoner–Zhao bipartite edge-product bound**: if `G` is a finite bipartite simple
graph with bipartition `(A, B)` covering `V` and every vertex has positive degree, then
`G.merrifieldSimmonsIndex ≤ ∏ e ∈ G.edgeFinset, (2 ^ d(u) + 2 ^ d(v) - 1) ^ (1 / (d(u) * d(v)))`. -/
theorem merrifieldSimmonsIndex_le_prod_edge_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {A B : Finset V}
    (hAB : G.IsBipartiteWith A B) (hcov : (A : Set V) ∪ B = Set.univ)
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) ^
          (1 / ((G.degree u : ℝ) * G.degree v)),
          fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e := by
  classical
  have hunion : A ∪ B = Finset.univ := Finset.coe_injective (by simpa using hcov)
  have _ : Nonempty ↥G.indepFinsets := ⟨⟨∅, G.empty_mem_indepFinsets⟩⟩
  let ind : ↥G.indepFinsets → (V → Bool) := fun S v ↦ decide (v ∈ S.val)
  have hind_inj : Function.Injective ind := fun S₁ S₂ h ↦ Subtype.ext <| by
    ext v; simpa [ind] using congrFun h v
  let p : PMF (V → Bool) := indepFinsetUniformPMF G
  let f : Finset V → ℝ := subsetEntropyReal p.toMeasure
  have hf : IsPolymatroidRank f := isPolymatroidRank_subsetEntropyReal p.toMeasure
  have hf_univ : f Finset.univ = Real.log (G.merrifieldSimmonsIndex : ℝ) := by
    have hp_eq : p = (PMF.uniformFintype ↥G.indepFinsets).map ind := by
      dsimp only [p, indepFinsetUniformPMF]
    simp only [f, subsetEntropyReal_univ, shannonEntropyReal_toMeasure, hp_eq,
      pmfShannonEntropyReal_map_of_injective _ hind_inj,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_coe,
      merrifieldSimmonsIndex_def]
  have hB_sub : f Finset.univ - f A ≤
      ∑ b ∈ B, (((p.map (G.neighborFinset b).restrict) (fun _ ↦ false)).toReal * Real.log 2) :=
    calc f Finset.univ - f A = f (A ∪ B) - f A := by rw [hunion]
      _ ≤ ∑ b ∈ B, (f (insert b (G.neighborFinset b)) - f (G.neighborFinset b)) :=
            polymatroid_union_sub_le_sum_insert_sub hf A B (fun b ↦ G.neighborFinset b)
              fun b hb ↦ isBipartiteWith_neighborFinset_subset' hAB hb
      _ ≤ ∑ b ∈ B, (((p.map (G.neighborFinset b).restrict) (fun _ ↦ false)).toReal * Real.log 2) :=
            Finset.sum_le_sum fun b _ ↦ indepFinsetUniformPMF_local_cond_bound G b
  let m : ℕ := A.card; let e₀ : Fin m ≃ ↥A := A.equivFin.symm
  let d₀ : Fin m → ℕ := fun i ↦ G.degree (e₀ i).val
  let eA : Fin m ≃ ↥A := (Tuple.sortDesc d₀).trans e₀; let a : Fin m → V := fun i ↦ (eA i).val
  have ha_inj : Function.Injective a := fun _ _ h ↦ eA.injective (Subtype.ext h)
  have ha_anti : Antitone (fun i ↦ G.degree (a i)) := Tuple.antitone_sortDesc d₀
  have ha_img : (Finset.univ : Finset (Fin m)).image a = A := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eA i).property, fun hv ↦ ⟨eA.symm ⟨v, hv⟩, by simp⟩⟩
  let A_le : Fin m → Finset V := fun i ↦ (Finset.univ.filter (· ≤ i)).image a
  let A_lt : Fin m → Finset V := fun i ↦ (Finset.univ.filter (· < i)).image a
  have hfA_swap :
      f A = ∑ i : Fin m, ∑ b ∈ G.neighborFinset (a i),
        (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i)) := by
    rw [show f A = ∑ i : Fin m, (f (A_le i) - f (A_lt i)) from by
      rw [← ha_img]; exact hf.eq_sum_fin_insert_sub a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi_pos : (0 : ℝ) < G.degree (a i) := Nat.cast_pos.mpr (hdeg (a i))
    rw [← Finset.sum_mul, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_one_div_cancel hdi_pos.ne', one_mul]
  let S_b : V → Finset (Fin m) :=
    fun b ↦ Finset.univ.filter fun i : Fin m ↦ a i ∈ G.neighborFinset b
  have hswap :
      (∑ i : Fin m, ∑ b ∈ G.neighborFinset (a i),
          (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i))) =
        ∑ b ∈ B, ∑ i ∈ S_b b, (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun (z : Σ _ : Fin m, V) _ ↦ ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, b⟩ hz; rw [Finset.mem_sigma] at hz ⊢
      exact ⟨isBipartiteWith_neighborFinset_subset hAB (eA i).property hz.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (mem_neighborFinset G b (a i)).mpr ((mem_neighborFinset G (a i) b).mp hz.2).symm⟩⟩
    · rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ heq; cases heq; rfl
    · rintro ⟨b, i⟩ hz; rw [Finset.mem_sigma] at hz
      exact ⟨⟨i, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
        (mem_neighborFinset G (a i) b).mpr
          ((mem_neighborFinset G b (a i)).mp (Finset.mem_filter.mp hz.2).2).symm⟩, rfl⟩
    · rintro ⟨i, b⟩ _; rfl
  have hb_bound : ∀ b ∈ B,
      (∑ i ∈ S_b b, (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i))) +
          ((p.map (G.neighborFinset b).restrict) (fun _ ↦ false)).toReal * Real.log 2 ≤
        (1 / (G.degree b : ℝ)) * ∑ u ∈ G.neighborFinset b,
          (1 / (G.degree u : ℝ)) * Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ) := by
    intro b hb
    have hSb_img : (S_b b).image a = G.neighborFinset b := by
      ext u; simp only [Finset.mem_image, S_b, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hia⟩ ↦ hia ▸ hi, fun hu ↦
        ⟨eA.symm ⟨u, isBipartiteWith_neighborFinset_subset' hAB hb hu⟩,
          by simpa [a] using hu, by simp [a]⟩⟩
    have hSb_card : (S_b b).card = G.degree b := by
      rw [← G.card_neighborFinset_eq_degree, ← hSb_img, Finset.card_image_of_injective _ ha_inj]
    let ι_b : Fin (G.degree b) ≃o S_b b := (S_b b).orderIsoOfFin hSb_card
    let u_b : Fin (G.degree b) → Fin m := fun j ↦ (ι_b j).val
    let g_b : Fin (G.degree b) → V := a ∘ u_b
    have hu_b_strict : StrictMono u_b := fun _ _ hj ↦ ι_b.strictMono hj
    have hg_b_inj : Function.Injective g_b := ha_inj.comp hu_b_strict.injective
    let q_b : PMF (Fin (G.degree b) → Bool) := p.map fun x j ↦ x (g_b j)
    let w_b : Fin (G.degree b) → ℝ := fun j ↦ 1 / (G.degree (g_b j) : ℝ)
    have hw_pos : ∀ j, 0 < w_b j := fun j ↦ by
      have : 0 < G.degree (g_b j) := hdeg (g_b j); positivity
    have hw_le : ∀ j, w_b j ≤ 1 := fun j ↦
      div_le_one_of_le₀ (by exact_mod_cast hdeg (g_b j)) (by positivity)
    have hw_mono : Monotone w_b := fun _ _ hj ↦ one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (hdeg _)) (Nat.cast_le.mpr (ha_anti (hu_b_strict.monotone hj)))
    have hchain := entropy_chain_bound (hdeg b) q_b hw_pos hw_le hw_mono
    have hp0_eq : ((p.map (G.neighborFinset b).restrict) (fun _ ↦ false)).toReal =
        (q_b (fun _ ↦ false)).toReal := by
      have hgb_img : (Finset.univ : Finset (Fin (G.degree b))).image g_b = G.neighborFinset b := by
        rw [← hSb_img]; ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, g_b, u_b, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨(ι_b j).val, (ι_b j).property, hj⟩,
          fun ⟨i, hi, hiv⟩ ↦ ⟨ι_b.symm ⟨i, hi⟩, by simpa using hiv⟩⟩
      have hv_img : ∀ v : ↥(G.neighborFinset b),
          v.val ∈ (Finset.univ : Finset (Fin (G.degree b))).image g_b :=
              fun v ↦ hgb_img.symm ▸ v.property
      let eqNb : Fin (G.degree b) ≃ ↥(G.neighborFinset b) :=
        { toFun := fun j ↦ ⟨g_b j, hgb_img ▸ Finset.mem_image_of_mem g_b (Finset.mem_univ j)⟩
          invFun := fun v ↦ (Finset.mem_image.mp (hv_img v)).choose
          left_inv := fun j ↦ hg_b_inj (Finset.mem_image.mp (hv_img
            ⟨g_b j, hgb_img ▸ Finset.mem_image_of_mem g_b (Finset.mem_univ j)⟩)).choose_spec.2
          right_inv := fun v ↦ Subtype.ext (Finset.mem_image.mp (hv_img v)).choose_spec.2 }
      have hpmf_eq : (p.map (G.neighborFinset b).restrict) (fun _ ↦ false) =
          q_b (fun _ ↦ false) := by
        simp only [q_b, PMF.map_apply]; refine tsum_congr fun x ↦ ?_
        have hiff : (G.neighborFinset b).restrict x = (fun _ ↦ false) ↔
            (fun j ↦ x (g_b j)) = (fun _ ↦ false) :=
          ⟨fun h ↦ funext fun j ↦ congrFun h (eqNb j), fun h ↦ funext fun v ↦ by
            have hv := congrFun h (eqNb.symm v)
            have hv_eq : g_b (eqNb.symm v) = v.val := congrArg Subtype.val (eqNb.apply_symm_apply v)
            change x v.val = false; rw [← hv_eq]; exact hv⟩
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (hiff.mp h1.symm).symm)
        · exact False.elim (h1 (hiff.mpr h2.symm).symm)
        · rfl
      rw [hpmf_eq]
    have hsum_cmp :
        ∑ i ∈ S_b b, (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i)) ≤
          ∑ j : Fin (G.degree b), w_b j * finPrefixCondEnt q_b j := by
      have hsum_Sb :
          ∑ i ∈ S_b b, (1 / (G.degree (a i) : ℝ)) * (f (A_le i) - f (A_lt i)) =
            ∑ j : Fin (G.degree b), w_b j * (f (A_le (u_b j)) - f (A_lt (u_b j))) :=
        (Finset.sum_bij (fun (j : Fin (G.degree b)) _ ↦ (ι_b j).val) (fun j _ ↦ (ι_b j).property)
          (fun _ _ _ _ h ↦ ι_b.injective (Subtype.ext h))
          (fun i hi ↦ ⟨ι_b.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
      rw [hsum_Sb]; refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos j).le
      have hsub_lt : (Finset.univ.filter (· < j)).image g_b ⊆ A_lt (u_b j) := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
        exact Finset.mem_image.mpr ⟨u_b r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hu_b_strict (Finset.mem_filter.mp hr).2⟩, rfl⟩
      have hsubmod := hf.insert_sub_le_insert_sub hsub_lt (g_b j)
      dsimp only [A_le, A_lt]
      rw [filter_le_image_eq_insert_filter_lt a (u_b j)]
      change f (insert (g_b j) (A_lt (u_b j))) - f (A_lt (u_b j)) ≤ finPrefixCondEnt q_b j
      refine hsubmod.trans_eq ?_; dsimp only [f]
      rw [← filter_le_image_eq_insert_filter_lt g_b j,
        subsetEntropyReal_map_comp_embedding p g_b hg_b_inj,
        subsetEntropyReal_map_comp_embedding p g_b hg_b_inj,
        finPrefixCondEnt_eq_sub_subsetEntropyReal]
    have hrhs_eq :
        (1 / (G.degree b : ℝ)) * ∑ j : Fin (G.degree b),
            w_b j * Real.log ((2 : ℝ) ^ (1 / w_b j) + (2 : ℝ) ^ G.degree b - 1) =
          (1 / (G.degree b : ℝ)) * ∑ u ∈ G.neighborFinset b,
            (1 / (G.degree u : ℝ)) *
              Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ) := by
      congr 1
      have hterm_eq : ∀ j : Fin (G.degree b),
          w_b j * Real.log ((2 : ℝ) ^ (1 / w_b j) + (2 : ℝ) ^ G.degree b - 1) =
            (1 / (G.degree (g_b j) : ℝ)) *
              Real.log ((2 ^ G.degree (g_b j) + 2 ^ G.degree b - 1 : ℕ) : ℝ) := fun j ↦ by
        have hw_inv : 1 / w_b j = (G.degree (g_b j) : ℝ) := by
          dsimp only [w_b]; rw [one_div_one_div]
        have h1 : 1 ≤ 2 ^ G.degree (g_b j) := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ G.degree b := Nat.one_le_two_pow
        rw [hw_inv, Real.rpow_natCast, Nat.cast_sub (by omega)]; push_cast; rfl
      simp_rw [hterm_eq]; rw [← hSb_img, Finset.sum_image (fun _ _ _ _ h ↦ ha_inj h)]
      exact Finset.sum_bij (fun (j : Fin (G.degree b)) _ ↦ (ι_b j).val) (fun j _ ↦ (ι_b j).property)
        (fun _ _ _ _ h ↦ ι_b.injective (Subtype.ext h))
        (fun i hi ↦ ⟨ι_b.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    rw [hp0_eq, ← hrhs_eq]; linarith
  have hlog_bound :
      Real.log (G.merrifieldSimmonsIndex : ℝ) ≤
        ∑ b ∈ B, ∑ u ∈ G.neighborFinset b,
          (1 / ((G.degree u : ℝ) * G.degree b)) *
            Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ) := by
    have hsum_B := Finset.sum_le_sum hb_bound; rw [Finset.sum_add_distrib] at hsum_B
    have hrhs_B :
        ∑ b ∈ B, (1 / (G.degree b : ℝ)) * ∑ u ∈ G.neighborFinset b,
            (1 / (G.degree u : ℝ)) * Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ) =
          ∑ b ∈ B, ∑ u ∈ G.neighborFinset b,
            (1 / ((G.degree u : ℝ) * G.degree b)) *
              Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    linarith [hf_univ, hB_sub, hfA_swap, hswap, hrhs_B]
  let wEdge : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (1 / ((G.degree u : ℝ) * G.degree v)) *
        Real.log ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ),
      fun u v ↦ by dsimp only; rw [mul_comm (G.degree u : ℝ), add_comm (2 ^ G.degree u)]⟩
  have hedge_sum :
      (∑ b ∈ B, ∑ u ∈ G.neighborFinset b,
          (1 / ((G.degree u : ℝ) * G.degree b)) *
            Real.log ((2 ^ G.degree u + 2 ^ G.degree b - 1 : ℕ) : ℝ)) =
        ∑ e ∈ G.edgeFinset, wEdge e := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (z : Σ _ : V, V) _ ↦ s(z.2, z.1)) ?_ ?_ ?_ ?_
    · rintro ⟨b, u⟩ hz; rw [Finset.mem_sigma] at hz
      rw [mem_edgeFinset, mem_edgeSet, adj_comm]; exact (mem_neighborFinset G b u).mp hz.2
    · rintro ⟨b₁, u₁⟩ h₁ ⟨b₂, u₂⟩ h₂ heq; rw [Finset.mem_sigma] at h₁ h₂
      have hu₁A : u₁ ∈ A := isBipartiteWith_neighborFinset_subset' hAB h₁.1 h₁.2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hu1b2, _⟩
      · rfl
      · dsimp only at hu1b2
        exact False.elim (Set.disjoint_left.mp hAB.disjoint hu₁A (by rw [hu1b2]; exact h₂.1))
    · intro e he; induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases hAB.mem_of_adj he with ⟨_, hyB⟩ | ⟨hxB, _⟩
      · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨hyB, (mem_neighborFinset G y x).mpr he.symm⟩, rfl⟩
      · exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hxB, (mem_neighborFinset G x y).mpr he⟩, Sym2.eq_swap⟩
    · rintro ⟨b, u⟩ _; rfl
  rw [hedge_sum] at hlog_bound
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (Nat.cast_pos.mpr G.one_le_merrifieldSimmonsIndex), Real.exp_sum] at hexp
  refine hexp.trans_eq (Finset.prod_congr rfl fun e _ ↦ ?_)
  induction e using Sym2.ind with | _ u v =>
  have hbase_pos : (0 : ℝ) < ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ G.degree u := Nat.one_le_two_pow; have : 1 ≤ 2 ^ G.degree v := Nat.one_le_two_pow
    exact Nat.cast_pos.mpr (by omega)
  dsimp only [wEdge, Sym2.lift_mk]
  rw [Real.rpow_def_of_pos hbase_pos]; congr 1; ring

end BipartiteEdgeBound

/-! ### 4. General Graphs via Bipartite Double Cover and Degree-[2, 4] Corollary -/
section GeneralAndDegreeBounds
/-- **Sah–Sawhney–Stoner–Zhao irregular graph bound**: for any finite simple graph `G` with
`∀ v, 0 < G.degree v`,
`i(G) ≤ ∏ e ∈ G.edgeFinset, (2 ^ d(u) + 2 ^ d(v) - 1) ^ (1 / (d(u) * d(v)))`. -/
theorem merrifieldSimmonsIndex_le_prod_edge_of_forall_degree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) ^
          (1 / ((G.degree u : ℝ) * G.degree v)),
          fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e := by
  classical
  let H : SimpleGraph (V ⊕ V) := G.bipartiteDoubleCover
  let A : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inl
  let B : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hAB : H.IsBipartiteWith A B := by
    have h := G.isBipartiteWith_bipartiteDoubleCover
    rwa [show (A : Set (V ⊕ V)) = {x | x.isLeft} from by ext (v | v) <;> simp [A],
      show (B : Set (V ⊕ V)) = {x | x.isRight} from by ext (v | v) <;> simp [B]]
  have hcov : (A : Set (V ⊕ V)) ∪ B = Set.univ := by ext (v | v) <;> simp [A, B]
  have hdegH : ∀ x : V ⊕ V, 0 < H.degree x := fun x ↦ by
    rw [degree_bipartiteDoubleCover]; rcases x with v | v <;> exact hdeg v
  have hbip := merrifieldSimmonsIndex_le_prod_edge_of_isBipartiteWith hAB hcov hdegH
  let wG : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) ^ (1 / ((G.degree u : ℝ) * G.degree v)),
    fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩
  let wH : Sym2 (V ⊕ V) → ℝ := Sym2.lift ⟨fun u v ↦
    ((2 ^ H.degree u + 2 ^ H.degree v - 1 : ℕ) : ℝ) ^ (1 / ((H.degree u : ℝ) * H.degree v)),
    fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩
  have hprod_eq : (∏ e ∈ H.edgeFinset, wH e) = (∏ e ∈ G.edgeFinset, wG e) ^ 2 := by
    have hbij : (∏ e ∈ H.edgeFinset, wH e) = ∏ d : G.Dart, wG d.edge := by
      refine (Finset.prod_bij (fun (d : G.Dart) _ ↦ s(Sum.inl d.fst, Sum.inr d.snd))
        (fun d _ ↦ mem_edgeFinset.mpr (by simp [H, d.adj])) ?_ ?_ ?_).symm
      · rintro ⟨⟨u₁, v₁⟩, _⟩ _ ⟨⟨u₂, v₂⟩, _⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases Sum.inl.inj h1; cases Sum.inr.inj h2; rfl
        · exact False.elim (Sum.inl_ne_inr h1)
      · intro e he; induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he; rcases x with u | u <;> rcases y with v | v
        · exact False.elim (by simp [H] at he)
        · exact ⟨⟨(u, v), he⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨(v, u), he.symm⟩, Finset.mem_univ _, Sym2.eq_swap⟩
        · exact False.elim (by simp [H] at he)
      · intro d _; dsimp only [wH, wG, Dart.edge, Sym2.lift_mk]
        rw [degree_bipartiteDoubleCover (.inl d.fst), degree_bipartiteDoubleCover (.inr d.snd)]; rfl
    have hfib : (∏ d : G.Dart, wG d.edge) = ∏ e ∈ G.edgeFinset, (wG e) ^ 2 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
        (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [Finset.prod_congr rfl fun (d : G.Dart) hd ↦ by rw [(Finset.mem_filter.mp hd).2],
        Finset.prod_const, G.dart_edge_fiber_card e (mem_edgeFinset.mp he)]
    rw [hbij, hfib, Finset.prod_pow]
  have hzhao : (G.merrifieldSimmonsIndex : ℝ) ^ 2 ≤ (H.merrifieldSimmonsIndex : ℝ) := by
    exact_mod_cast sq_merrifieldSimmonsIndex_le_bipartiteDoubleCover G
  have hprod_nn : 0 ≤ ∏ e ∈ G.edgeFinset, wG e := Finset.prod_nonneg fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_of_pow_le_pow_left₀ (by norm_num) hprod_nn (hzhao.trans (hbip.trans_eq hprod_eq))

private lemma pow_six_le_nineteen_pow {a b : ℕ} (ha2 : 2 ≤ a) (ha4 : a ≤ 4)
    (hb2 : 2 ≤ b) (hb4 : b ≤ 4) : (2 ^ a + 2 ^ b - 1) ^ 6 ≤ 19 ^ (a + b) := by
  interval_cases a <;> interval_cases b <;> norm_num

private lemma sum_edgeFinset_inv_degree_eq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] (hpos : ∀ v : V, 0 < G.degree v) :
    ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 6,
          fun u v ↦ by dsimp only; rw [add_comm]⟩ e = (Fintype.card V : ℝ) / 6 := by
  classical
  let expEdge : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 6,
      fun u v ↦ by dsimp only; rw [add_comm]⟩
  have hdart_edge : ∑ d : G.Dart, (1 / (G.degree d.fst : ℝ)) / 6 =
      ∑ e ∈ G.edgeFinset, expEdge e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
      (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    let d₀ : G.Dart := ⟨(u, v), mem_edgeFinset.mp he⟩
    rw [show (Finset.univ : Finset G.Dart).filter (fun d ↦ d.edge = s(u, v)) = {d₀, d₀.symm} from
      d₀.edge_fiber, Finset.sum_pair d₀.symm_ne.symm]
    change (1 / (G.degree u : ℝ)) / 6 + (1 / (G.degree v : ℝ)) / 6 =
      (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 6; ring
  have hdart_fst : ∑ d : G.Dart, (1 / (G.degree d.fst : ℝ)) / 6 = (Fintype.card V : ℝ) / 6 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
            (1 / (G.degree d.fst : ℝ)) / 6
        = ∑ v : V, (G.degree v : ℝ) * ((1 / (G.degree v : ℝ)) / 6) :=
            Finset.sum_congr rfl fun v _ ↦ by
              have hcard : (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card = G.degree v := by
                convert G.dart_fst_fiber_card_eq_degree v
              rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
                Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ _v : V, (1 / 6 : ℝ) := Finset.sum_congr rfl fun v _ ↦ by
            have hv : (G.degree v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hpos v)).ne'; field_simp
      _ = (Fintype.card V : ℝ) / 6 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact hdart_edge.symm.trans hdart_fst

/-- **Degree-`[2, 4]` independent-set bound (Sah–Sawhney–Stoner–Zhao)**: if every vertex of a
finite simple graph `G` has degree between `2` and `4` (`2 ≤ G.degree v ∧ G.degree v ≤ 4`), then
`(G.merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((Fintype.card V : ℝ) / 6)`. -/
theorem merrifieldSimmonsIndex_le_rpow_nineteen_div_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v : V, 2 ≤ G.degree v ∧ G.degree v ≤ 4) :
    (G.merrifieldSimmonsIndex : ℝ) ≤ (19 : ℝ) ^ ((Fintype.card V : ℝ) / 6) := by
  classical
  have hpos : ∀ v : V, 0 < G.degree v := fun v ↦ by have := (hdeg v).1; omega
  have hirr := merrifieldSimmonsIndex_le_prod_edge_of_forall_degree_pos hpos
  let expEdge : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 6,
      fun u v ↦ by dsimp only; rw [add_comm]⟩
  have hprod_le :
      (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) ^ (1 / ((G.degree u : ℝ) * G.degree v)),
        fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e) ≤
        ∏ e ∈ G.edgeFinset, (19 : ℝ) ^ (expEdge e) :=
    Finset.prod_le_prod₀ (fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
      fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
        dsimp only [Sym2.lift_mk, expEdge]
        have ha_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hpos u)
        have hb_pos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hpos v)
        have h1 : 1 ≤ 2 ^ G.degree u := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ G.degree v := Nat.one_le_two_pow
        have hge1 : 1 ≤ 2 ^ G.degree u + 2 ^ G.degree v := by omega
        have hnat : (((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) ^ 6 : ℕ) : ℝ) ≤
            ((19 ^ (G.degree u + G.degree v) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (pow_six_le_nineteen_pow (hdeg u).1 (hdeg u).2 (hdeg v).1 (hdeg v).2)
        rw [Nat.cast_pow, Nat.cast_sub hge1, Nat.cast_pow] at hnat; push_cast at hnat
        have hbase_nn : 0 ≤ (2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ G.degree u := by exact_mod_cast h1
          have : (1 : ℝ) ≤ (2 : ℝ) ^ G.degree v := by exact_mod_cast h2
          linarith
        have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn 6) hnat
          (by positivity : 0 ≤ 1 / (6 * (G.degree u : ℝ) * G.degree v))
        rw [← Real.rpow_natCast ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) 6,
          ← Real.rpow_mul hbase_nn, ← Real.rpow_natCast (19 : ℝ) (G.degree u + G.degree v),
          ← Real.rpow_mul (by norm_num),
          show ((6 : ℕ) : ℝ) * (1 / (6 * (G.degree u : ℝ) * G.degree v)) =
            1 / ((G.degree u : ℝ) * G.degree v) by norm_num; field_simp [ha_pos.ne', hb_pos.ne'],
          show ((G.degree u + G.degree v : ℕ) : ℝ) * (1 / (6 * (G.degree u : ℝ) * G.degree v)) =
            (1 / (G.degree u : ℝ) + 1 / (G.degree v : ℝ)) / 6 by
            push_cast; field_simp [ha_pos.ne', hb_pos.ne']; ring] at hrpow
        rwa [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
  calc (G.merrifieldSimmonsIndex : ℝ) ≤ _ := hirr.trans hprod_le
    _ = (19 : ℝ) ^ (∑ e ∈ G.edgeFinset, expEdge e) :=
          (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 19) expEdge G.edgeFinset).symm
    _ = (19 : ℝ) ^ ((Fintype.card V : ℝ) / 6) := by rw [sum_edgeFinset_inv_degree_eq_card G hpos]

end GeneralAndDegreeBounds

/-! ### 5. Nontrivial Witnesses (Equality, Strictness, and Sharpness) -/

section Witnesses

/-- Scoped decidable adjacency for `completeBipartiteGraph (Fin a) (Fin b)`. -/
scoped instance instDecidableRelCompleteBipartiteGraphFinAdj (a b : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- Closed form `2 ^ a + 2 ^ b - 1` for the Merrifield–Simmons index of the complete bipartite
graph `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem merrifieldSimmonsIndex_completeBipartiteGraph_fin (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).merrifieldSimmonsIndex = 2 ^ a + 2 ^ b - 1 := by
  classical
  rw [merrifieldSimmonsIndex_def]
  let L : Finset (Finset (Fin a ⊕ Fin b)) := (Finset.univ : Finset (Fin a)).powerset.map
    (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding
  let R : Finset (Finset (Fin a ⊕ Fin b)) := (Finset.univ : Finset (Fin b)).powerset.map
    (Finset.mapEmbedding ⟨Sum.inr, Sum.inr_injective⟩).toEmbedding
  have hunion : (completeBipartiteGraph (Fin a) (Fin b)).indepFinsets = L ∪ R := by
    ext I; simp only [mem_indepFinsets, Finset.mem_union, L, R, Finset.mem_map, Finset.mem_powerset,
      Finset.subset_univ, true_and, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · intro hI; by_cases hleft : ∃ i : Fin a, Sum.inl i ∈ I
      · obtain ⟨_, hi₀⟩ := hleft; refine Or.inl ⟨Finset.univ.filter fun i ↦ Sum.inl i ∈ I, ?_⟩
        ext x; rcases x with i | j
        · simp
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
          intro hj; exact hI hi₀ hj (by simp) (by simp)
      · rw [not_exists] at hleft; refine Or.inr ⟨Finset.univ.filter fun j ↦ Sum.inr j ∈ I, ?_⟩
        ext x; rcases x with i | j <;> simp [hleft]
    · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩) <;> intro x hx y hy _ hadj <;>
        rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩ <;>
        rcases Finset.mem_map.mp hy with ⟨_, _, rfl⟩ <;> simp at hadj
  have hinter : L ∩ R = {∅} := by
    ext I; simp only [Finset.mem_inter, Finset.mem_singleton, L, R, Finset.mem_map,
      Finset.mem_powerset, Finset.subset_univ, true_and, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩; ext x; rcases x with i | j
      · have h : Sum.inl i ∉ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        rw [hB] at h; simpa using h
      · have h : Sum.inr j ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        rw [hA] at h; simpa using h
    · rintro rfl; exact ⟨⟨∅, by simp⟩, ⟨∅, by simp⟩⟩
  have hadd := Finset.card_union_add_card_inter L R
  rw [← hunion, hinter, Finset.card_singleton, show L.card = 2 ^ a by simp [L],
    show R.card = 2 ^ b by simp [R]] at hadd; omega

/-- Vertex degrees in `completeBipartiteGraph (Fin a) (Fin b)`: left vertices have degree `b`
and right vertices have degree `a`. -/
theorem degree_completeBipartiteGraph_fin (a b : ℕ) :
    (∀ i : Fin a, (completeBipartiteGraph (Fin a) (Fin b)).degree (.inl i) = b) ∧
      (∀ j : Fin b, (completeBipartiteGraph (Fin a) (Fin b)).degree (.inr j) = a) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> rw [← card_neighborSet_eq_degree]
  · refine (Fintype.card_congr {
      toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inr w, _ => w | Sum.inl _, hx => False.elim (by simp at hx)
      invFun := fun w ↦ ⟨Sum.inr w, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [exact False.elim (by simp at hx); rfl]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin b)
  · refine (Fintype.card_congr {
      toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inl w, _ => w | Sum.inr _, hx => False.elim (by simp at hx)
      invFun := fun w ↦ ⟨Sum.inl w, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [rfl; exact False.elim (by simp at hx)]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin a)

/-- Equality witness for `merrifieldSimmonsIndex_le_rpow_nineteen_div_six` on $K_{2, 4}$
(`completeBipartiteGraph (Fin 2) (Fin 4)`): all degrees lie in `[2, 4]`, and
`i(K_{2, 4}) = 19 = 19 ^ (6 / 6)`. -/
theorem merrifieldSimmonsIndex_eq_rpow_completeBipartiteGraph_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).merrifieldSimmonsIndex = 19 ∧
      (∀ v : Fin 2 ⊕ Fin 4, 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 4)).degree v ∧
        (completeBipartiteGraph (Fin 2) (Fin 4)).degree v ≤ 4) ∧
      ((completeBipartiteGraph (Fin 2) (Fin 4)).merrifieldSimmonsIndex : ℝ) =
        (19 : ℝ) ^ ((Fintype.card (Fin 2 ⊕ Fin 4) : ℝ) / 6) := by
  have hms : (completeBipartiteGraph (Fin 2) (Fin 4)).merrifieldSimmonsIndex = 19 := by
    rw [merrifieldSimmonsIndex_completeBipartiteGraph_fin]; norm_num
  obtain ⟨hL, hR⟩ := degree_completeBipartiteGraph_fin 2 4
  refine ⟨hms, by rintro (i | j) <;> [rw [hL i]; rw [hR j]] <;> omega, ?_⟩
  rw [hms, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- Equality witness for the bipartite/general edge-product bound on $K_{2, 4}$
(`completeBipartiteGraph (Fin 2) (Fin 4)`): `i(K_{2, 4}) = 19` equals the product of
`(2 ^ 4 + 2 ^ 2 - 1) ^ (1 / (4 * 2)) = 19 ^ (1 / 8)` over the `8` edges. -/
theorem merrifieldSimmonsIndex_eq_prod_edge_completeBipartiteGraph_two_four :
    ((completeBipartiteGraph (Fin 2) (Fin 4)).merrifieldSimmonsIndex : ℝ) =
      ∏ e ∈ (completeBipartiteGraph (Fin 2) (Fin 4)).edgeFinset,
        Sym2.lift ⟨fun u v ↦
            ((2 ^ (completeBipartiteGraph (Fin 2) (Fin 4)).degree u +
              2 ^ (completeBipartiteGraph (Fin 2) (Fin 4)).degree v - 1 : ℕ) : ℝ) ^
              (1 / (((completeBipartiteGraph (Fin 2) (Fin 4)).degree u : ℝ) *
                (completeBipartiteGraph (Fin 2) (Fin 4)).degree v)),
          fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e := by
  let G := completeBipartiteGraph (Fin 2) (Fin 4)
  have hms : (G.merrifieldSimmonsIndex : ℝ) = 19 := by
    dsimp only [G]; rw [merrifieldSimmonsIndex_completeBipartiteGraph_fin]; norm_num
  obtain ⟨hL, hR⟩ := degree_completeBipartiteGraph_fin 2 4
  have hterm : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        ((2 ^ G.degree u + 2 ^ G.degree v - 1 : ℕ) : ℝ) ^ (1 / ((G.degree u : ℝ) * G.degree v)),
        fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e = (19 : ℝ) ^ (1 / 8 : ℝ) :=
    fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he; rcases u with i | j <;> rcases v with i' | j'
      · simp [G] at he
      · rw [Sym2.lift_mk]; dsimp only; rw [hL i, hR j']; norm_num
      · rw [Sym2.lift_mk]; dsimp only; rw [hR j, hL i']; norm_num
      · simp [G] at he
  have hcard_edge : G.edgeFinset.card = 8 := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 2 ⊕ Fin 4, G.degree v = 16 := by
      rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ ↦ hL i,
        Finset.sum_congr rfl fun j _ ↦ hR j]; norm_num
    omega
  rw [hms, Finset.prod_congr rfl hterm, Finset.prod_const, hcard_edge,
    ← Real.rpow_natCast ((19 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Strict inequality witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): every vertex has degree `2`,
while `i(K₃) = 4 < 7 ^ (3 / 4)` and `4 < 19 ^ (3 / 6)`. -/
theorem merrifieldSimmonsIndex_lt_prod_edge_top_fin_three :
    (∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2) ∧
      ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) <
        ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, Sym2.lift ⟨fun u v ↦
          ((2 ^ (⊤ : SimpleGraph (Fin 3)).degree u +
            2 ^ (⊤ : SimpleGraph (Fin 3)).degree v - 1 : ℕ) : ℝ) ^
            (1 / (((⊤ : SimpleGraph (Fin 3)).degree u : ℝ) *
              (⊤ : SimpleGraph (Fin 3)).degree v)),
          fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e ∧
      ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) <
        (19 : ℝ) ^ ((Fintype.card (Fin 3) : ℝ) / 6) := by
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by simp
  have hms : ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) = 4 := by simp
  have hcard_edge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hterm : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, Sym2.lift ⟨fun u v ↦
        ((2 ^ (⊤ : SimpleGraph (Fin 3)).degree u +
          2 ^ (⊤ : SimpleGraph (Fin 3)).degree v - 1 : ℕ) : ℝ) ^
          (1 / (((⊤ : SimpleGraph (Fin 3)).degree u : ℝ) * (⊤ : SimpleGraph (Fin 3)).degree v)),
        fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e = (7 : ℝ) ^ (1 / 4 : ℝ) :=
    fun e _ ↦ by induction e using Sym2.ind with | _ u v =>
      rw [Sym2.lift_mk]; dsimp only; rw [hdeg u, hdeg v]; norm_num
  refine ⟨hdeg, ?_, ?_⟩
  · rw [hms, Finset.prod_congr rfl hterm, Finset.prod_const, hcard_edge,
      ← Real.rpow_natCast ((7 : ℝ) ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) (by
      rw [← Real.rpow_natCast ((7 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num)
  · rw [hms, Fintype.card_fin]; push_cast
    exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg (by norm_num) _) (by
      rw [← Real.rpow_natCast ((19 : ℝ) ^ ((3 : ℝ) / 6)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num)

/-- Sharpness witness for the positive-degree hypothesis `∀ v, 0 < G.degree v`: the edgeless graph
`⊥ : SimpleGraph (Fin 2)` has `4` independent sets, exceeding the empty edge product `1` and the
`19 ^ (2 / 6)` bound. -/
theorem not_merrifieldSimmonsIndex_le_prod_edge_bot_fin_two :
    (∀ v : Fin 2, (⊥ : SimpleGraph (Fin 2)).degree v = 0) ∧
      ¬ (((⊥ : SimpleGraph (Fin 2)).merrifieldSimmonsIndex : ℝ) ≤
        ∏ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeFinset, Sym2.lift ⟨fun u v ↦
          ((2 ^ (⊥ : SimpleGraph (Fin 2)).degree u +
            2 ^ (⊥ : SimpleGraph (Fin 2)).degree v - 1 : ℕ) : ℝ) ^
            (1 / (((⊥ : SimpleGraph (Fin 2)).degree u : ℝ) *
              (⊥ : SimpleGraph (Fin 2)).degree v)),
          fun u v ↦ by dsimp only; rw [add_comm, mul_comm]⟩ e) ∧
      ¬ (((⊥ : SimpleGraph (Fin 2)).merrifieldSimmonsIndex : ℝ) ≤
        (19 : ℝ) ^ ((Fintype.card (Fin 2) : ℝ) / 6)) := by
  refine ⟨fun v ↦ by simp, ?_, ?_⟩
  · rw [show ((⊥ : SimpleGraph (Fin 2)).merrifieldSimmonsIndex : ℝ) = 4 by simp,
      edgeFinset_bot, Finset.prod_empty]; norm_num
  · rw [show ((⊥ : SimpleGraph (Fin 2)).merrifieldSimmonsIndex : ℝ) = 4 by simp,
      Fintype.card_fin]; push_cast; intro hle
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hle 3
    rw [← Real.rpow_natCast ((19 : ℝ) ^ ((2 : ℝ) / 6)) 3, ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow

end Witnesses

end SimpleGraph
