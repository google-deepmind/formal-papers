/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.DyadicTruncation
public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Sobolev

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases

/-!
# Quantitative Equivalence of Sobolev and Nash Inequalities and Faber–Krahn Bounds

This module proves the Bakry–Coulhon–Ledoux–Saloff-Coste quantitative equivalence between
homogeneous $\ell^2$-Sobolev inequalities and Nash inequalities on arbitrary vertex subsets of
locally summable weighted graphs $(X, b)$, derives the resulting $\ell^2$-Dirichlet Poincaré and
Faber–Krahn spectral lower bounds, and verifies positive and negative benchmarks on $K_3$.

## Main declarations

- **Nash–Sobolev equivalence**: `WeightedGraph.nash_of_sobolev_finsupp`,
  `WeightedGraph.sobolev_of_nash_finsupp`, `WeightedGraph.sobolev_iff_nash_finsupp`,
  `WeightedGraph.nash_of_isoperimetry`, `WeightedGraph.nash_of_global_isoperimetry`.
- **Dirichlet $\ell^2$-Poincaré and Faber–Krahn bounds**:
  `WeightedGraph.dirichlet_l2_poincare_of_nash`,
  `WeightedGraph.faber_krahn_finsuppDirichletEnergy_of_nash`,
  `WeightedGraph.dirichlet_l2_poincare_of_isoperimetry`,
  `WeightedGraph.faber_krahn_finsuppDirichletEnergy_of_isoperimetry`.
- **Complete-graph $K_3$ benchmarks**: `WeightedGraph.nash_completeGraph_fin3_pair`,
  `WeightedGraph.sobolev_completeGraph_fin3_pair`,
  `WeightedGraph.not_nash_completeGraph_fin3_univ`.

## References

* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).
-/

public section

namespace WeightedGraph

/-! ### Quantitative Equivalence of Sobolev and Nash Inequalities -/

section NashSobolev

variable {X : Type*}

/-- **From Sobolev to Nash inequality** (pointwise for a single $f \in C_c(X)$): for $n > 2$,
$p = \frac{2n}{n - 2}$, and $A \ge 0$, if $f$ satisfies the $\ell^2$-Sobolev bound with constant
$A$, then $f$ satisfies the Nash inequality with the same constant $B = A$. -/
theorem nash_of_sobolev_finsupp {b : X → X → ℝ} (hb : IsGraphWeight b) {n p A : ℝ}
    (hn : 2 < n) (hp : p = 2 * n / (n - 2)) (hA : 0 ≤ A) (f : X →₀ ℝ)
    (hsob : (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (2 / p) ≤
      A * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) :
    (∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
      A * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
        (∑ x ∈ f.support, |f x| * weightedDegree b x) ^ (4 / n) := by
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn; have hn_pos : 0 < n := by linarith
  have hp_gt2 : 2 < p := by rw [hp, lt_div_iff₀ hn2_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hp1_gt1 : 1 < p - 1 := by linarith
  set L₂ := ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x
  set L₁ := ∑ x ∈ f.support, |f x| * weightedDegree b x
  set Lp := ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x
  set E := ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2
  have hL₂_nn : 0 ≤ L₂ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (weightedDegree_nonneg hb x)
  have hL₁_nn : 0 ≤ L₁ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (abs_nonneg _) (weightedDegree_nonneg hb x)
  have hLp_nn : 0 ≤ Lp := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (weightedDegree_nonneg hb x)
  have hAE_nn : 0 ≤ A * E :=
    mul_nonneg hA (tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _))
  have hhold := Real.inner_le_weight_mul_Lp_of_nonneg f.support hp1_gt1.le
    (fun x ↦ |f x| * weightedDegree b x) (fun x ↦ |f x|)
    (fun x ↦ mul_nonneg (abs_nonneg _) (weightedDegree_nonneg hb x)) (fun _ ↦ abs_nonneg _)
  rw [show ∑ x ∈ f.support, (|f x| * weightedDegree b x) * |f x| = L₂ from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ x ∈ f.support, (|f x| * weightedDegree b x) * |f x| ^ (p - 1) = Lp from
      Finset.sum_congr rfl fun x _ ↦ by
        have hrp := Real.rpow_add' (abs_nonneg (f x)) (y := 1) (z := p - 1) (by linarith)
        rw [add_sub_cancel, Real.rpow_one] at hrp; rw [mul_right_comm, ← hrp]] at hhold
  have hLp_bound : Lp ^ (p - 1)⁻¹ ≤ (A * E) ^ (p / (2 * (p - 1))) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hLp_nn (2 / p)) hsob
      (by positivity : 0 ≤ p / (2 * (p - 1)))
    rwa [← Real.rpow_mul hLp_nn, show 2 / p * (p / (2 * (p - 1))) = (p - 1)⁻¹ by
      field_simp [hp_pos.ne', (zero_lt_one.trans hp1_gt1).ne']] at h
  have hpow := Real.rpow_le_rpow hL₂_nn
    (hhold.trans (mul_le_mul_of_nonneg_left hLp_bound (Real.rpow_nonneg hL₁_nn _)))
    (by positivity : 0 ≤ 1 + 2 / n)
  have hp1_val : p - 1 = (n + 2) / (n - 2) := by rw [hp]; field_simp [hn2_pos.ne']; ring
  have hn_add2_ne : n + 2 ≠ 0 := by linarith
  rwa [Real.mul_rpow (Real.rpow_nonneg hL₁_nn _) (Real.rpow_nonneg hAE_nn _),
    ← Real.rpow_mul hL₁_nn, ← Real.rpow_mul hAE_nn,
    show (1 - (p - 1)⁻¹) * (1 + 2 / n) = 4 / n by
      rw [hp1_val]; field_simp [hn_pos.ne', hn2_pos.ne', hn_add2_ne]; ring,
    show p / (2 * (p - 1)) * (1 + 2 / n) = 1 by
      rw [hp1_val, hp]; field_simp [hn_pos.ne', hn2_pos.ne', hn_add2_ne],
    Real.rpow_one, mul_comm] at hpow

private lemma dyadicTrunc_l2_ge {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) (k : ℤ) :
    (2 : ℝ) ^ (2 * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f k) ≤
      ∑ x ∈ (dyadicTrunc f k).support, |dyadicTrunc f k x| ^ 2 * weightedDegree b x := by
  refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (dyadicUpperFinset_subset_support_dyadicTrunc f k) fun x _ _ ↦
      mul_nonneg (sq_nonneg _) (weightedDegree_nonneg hb x))
  rw [vertexMeasure_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [dyadicTrunc_of_mem_dyadicUpperSet (mem_dyadicUpperFinset_iff.mp hx), sq_abs,
    ← Real.rpow_intCast 2 k, ← Real.rpow_two, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) 2]

private lemma dyadicTrunc_l1_le {b : X → X → ℝ} (hb : IsGraphWeight b) (f : X →₀ ℝ) (k : ℤ) :
    ∑ x ∈ (dyadicTrunc f k).support, |dyadicTrunc f k x| * weightedDegree b x ≤
      (2 : ℝ) ^ (k : ℝ) * vertexMeasure b (dyadicUpperFinset f (k - 1)) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (support_dyadicTrunc_subset_dyadicUpperFinset f k)
    fun x _ _ ↦ mul_nonneg (abs_nonneg _) (weightedDegree_nonneg hb x)).trans ?_
  rw [vertexMeasure_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (weightedDegree_nonneg hb x)
  rw [abs_of_nonneg (dyadicTrunc_nonneg f k x), Real.rpow_intCast]; exact dyadicTrunc_le f k x

private lemma dyadic_step_of_nash {b : X → X → ℝ} (hb : IsGraphWeight b) {D : Set X} {n p B : ℝ}
    (hn : 2 < n) (hp : p = 2 * n / (n - 2)) (hB : 0 ≤ B)
    (hnash : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ D →
      (∑ x ∈ g.support, |g x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * weightedDegree b x) ^ (4 / n))
    {f : X →₀ ℝ} (hf : (f.support : Set X) ⊆ D) (k : ℤ) :
    (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ)) * vertexMeasure b (dyadicUpperFinset f k) ≤
      (2 : ℝ) ^ p * B ^ (n / (n + 2)) *
        (∑' q : X × X, b q.1 q.2 * (dyadicTrunc f k q.2 - dyadicTrunc f k q.1) ^ 2) ^
          (n / (n + 2)) *
        ((2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1))) ^
          (4 / (n + 2)) := by
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hn_add2_pos : 0 < n + 2 := by linarith
  set fk := dyadicTrunc f k
  have hfk_supp : (fk.support : Set X) ⊆ D :=
    (Finset.coe_subset.mpr (support_dyadicTrunc_subset f k)).trans hf
  set ak := (2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1))
  set ak1 := (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ)) * vertexMeasure b (dyadicUpperFinset f k)
  set bk := ∑' q : X × X, b q.1 q.2 * (fk q.2 - fk q.1) ^ 2
  have hak_nn : 0 ≤ ak := mul_nonneg (by positivity) (vertexMeasure_nonneg hb _)
  have hak1_nn : 0 ≤ ak1 := mul_nonneg (by positivity) (vertexMeasure_nonneg hb _)
  have hbk_nn : 0 ≤ bk := tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
  have hl2 : (2 : ℝ) ^ (2 * (k : ℝ) - p * ((k : ℝ) + 1)) * ak1 ≤
      ∑ x ∈ fk.support, |fk x| ^ 2 * weightedDegree b x := by
    rw [show (2 : ℝ) ^ (2 * (k : ℝ) - p * ((k : ℝ) + 1)) * ak1 =
      (2 : ℝ) ^ (2 * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f k) by
        dsimp only [ak1]
        rw [Int.cast_add, Int.cast_one, ← mul_assoc, ← Real.rpow_add two_pos, sub_add_cancel]]
    exact dyadicTrunc_l2_ge hb f k
  have hl1 : ∑ x ∈ fk.support, |fk x| * weightedDegree b x ≤
      (2 : ℝ) ^ ((1 - p) * (k : ℝ)) * ak := by
    rw [show (2 : ℝ) ^ ((1 - p) * (k : ℝ)) * ak =
      (2 : ℝ) ^ (k : ℝ) * vertexMeasure b (dyadicUpperFinset f (k - 1)) by
        dsimp only [ak]; rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring]
    exact dyadicTrunc_l1_le hb f k
  have hstep2 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (by positivity) hak1_nn) _)
    ((Real.rpow_le_rpow (mul_nonneg (by positivity) hak1_nn) hl2 (by positivity)).trans <|
      (hnash fk hfk_supp).trans <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg (abs_nonneg _) (weightedDegree_nonneg hb x))
        hl1 (by positivity)) (mul_nonneg hB hbk_nn))
    (by positivity : 0 ≤ n / (n + 2))
  rw [← Real.rpow_mul (mul_nonneg (by positivity) hak1_nn),
    show (1 + 2 / n) * (n / (n + 2)) = 1 by field_simp [hn_pos.ne', hn_add2_pos.ne'],
    Real.rpow_one,
    Real.mul_rpow (mul_nonneg hB hbk_nn) (Real.rpow_nonneg (mul_nonneg (by positivity) hak_nn) _),
    Real.mul_rpow hB hbk_nn, ← Real.rpow_mul (mul_nonneg (by positivity) hak_nn),
    Real.mul_rpow (by positivity) hak_nn, ← Real.rpow_mul two_pos.le] at hstep2
  have hmul := mul_le_mul_of_nonneg_left hstep2
    (by positivity : 0 ≤ (2 : ℝ) ^ (p * ((k : ℝ) + 1) - 2 * (k : ℝ)))
  rw [show (2 : ℝ) ^ (p * ((k : ℝ) + 1) - 2 * (k : ℝ)) *
    ((2 : ℝ) ^ (2 * (k : ℝ) - p * ((k : ℝ) + 1)) * ak1) = ak1 by
      rw [← mul_assoc, ← Real.rpow_add two_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero,
        one_mul]] at hmul
  have hexp_ak : 4 / n * (n / (n + 2)) = 4 / (n + 2) := by
    field_simp [hn_pos.ne', hn_add2_pos.ne']
  calc ak1 ≤ ((2 : ℝ) ^ (p * ((k : ℝ) + 1) - 2 * (k : ℝ)) *
        (2 : ℝ) ^ ((1 - p) * (k : ℝ) * (4 / n * (n / (n + 2))))) *
        B ^ (n / (n + 2)) * bk ^ (n / (n + 2)) * ak ^ (4 / n * (n / (n + 2))) := by linarith
    _ = (2 : ℝ) ^ p * B ^ (n / (n + 2)) * bk ^ (n / (n + 2)) * ak ^ (4 / (n + 2)) := by
        rw [← Real.rpow_add two_pos, show p * ((k : ℝ) + 1) - 2 * (k : ℝ) +
          (1 - p) * (k : ℝ) * (4 / n * (n / (n + 2))) = p by
            rw [hexp_ak, hp]; field_simp [hn2_pos.ne', hn_add2_pos.ne']; ring, hexp_ak]

private lemma tsum_dyadic_le_of_step {n C : ℝ} (hn : 2 < n) (hC : 0 ≤ C) {a bk : ℤ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hbk_nn : ∀ k, 0 ≤ bk k) (ha_sum : Summable a) (hbk_sum : Summable bk)
    (hstep : ∀ k : ℤ, a (k + 1) ≤ C * (bk k ^ (n / (n + 2)) * a k ^ (4 / (n + 2)))) :
    ∑' k : ℤ, a k ≤ C * ((∑' k : ℤ, bk k) ^ (n / (n + 2)) * (∑' k : ℤ, a k) ^ (4 / (n + 2))) := by
  have hn_pos : 0 < n := by linarith
  have hn_add2_pos : 0 < n + 2 := by linarith
  set Sa := ∑' k : ℤ, a k; have hSa_nn : 0 ≤ Sa := tsum_nonneg ha_nn
  have hsq_le : ∀ k, (a k) ^ 2 ≤ Sa * a k := fun k ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum k fun _ _ ↦ ha_nn _) (ha_nn k)
  have ha2_sum : Summable fun k : ℤ ↦ (a k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le (ha_sum.mul_left Sa)
  have ha2_le : ∑' k : ℤ, (a k) ^ 2 ≤ Sa ^ 2 := by
    rw [sq, ← tsum_mul_left]; exact ha2_sum.tsum_le_tsum hsq_le (ha_sum.mul_left Sa)
  have hconj : ((n + 2) / n).HolderConjugate ((n + 2) / 2) :=
    Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hn_pos]; linarith,
      by field_simp [hn_pos.ne', hn_add2_pos.ne']⟩
  have hu_eq_fn : (fun k : ℤ ↦ (bk k ^ (n / (n + 2))) ^ ((n + 2) / n)) = bk := by
    ext k; rw [← Real.rpow_mul (hbk_nn k),
      show n / (n + 2) * ((n + 2) / n) = 1 by field_simp [hn_pos.ne', hn_add2_pos.ne'],
      Real.rpow_one]
  have hv_eq_fn : (fun k : ℤ ↦ (a k ^ (4 / (n + 2))) ^ ((n + 2) / 2)) = fun k ↦ (a k) ^ 2 := by
    ext k; rw [← Real.rpow_mul (ha_nn k),
      show 4 / (n + 2) * ((n + 2) / 2) = 2 by field_simp [hn_add2_pos.ne']; ring, Real.rpow_two]
  obtain ⟨huv_sum, huv_le⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
    (fun k ↦ Real.rpow_nonneg (hbk_nn k) _) (fun k ↦ Real.rpow_nonneg (ha_nn k) _)
    (hu_eq_fn.symm ▸ hbk_sum) (hv_eq_fn.symm ▸ ha2_sum)
  rw [hu_eq_fn, hv_eq_fn, one_div_div, one_div_div] at huv_le
  calc Sa = ∑' k : ℤ, a (k + 1) := ((Equiv.addRight (1 : ℤ)).tsum_eq a).symm
    _ ≤ C * ∑' k : ℤ, bk k ^ (n / (n + 2)) * a k ^ (4 / (n + 2)) := by
        rw [← tsum_mul_left]
        exact ((Equiv.addRight (1 : ℤ)).summable_iff.mpr ha_sum).tsum_le_tsum
          hstep (huv_sum.mul_left C)
    _ ≤ C * ((∑' k : ℤ, bk k) ^ (n / (n + 2)) * Sa ^ (4 / (n + 2))) := by
        refine mul_le_mul_of_nonneg_left (huv_le.trans (mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (tsum_nonneg hbk_nn) _))) hC
        have h := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) ha2_le
          (by positivity : 0 ≤ 2 / (n + 2))
        rwa [← Real.rpow_two Sa, ← Real.rpow_mul hSa_nn,
          show (2 : ℝ) * (2 / (n + 2)) = 4 / (n + 2) by ring] at h

/-- **From Nash to Sobolev inequality** on $C_c(D)$ ($D \subseteq X$): for $n > 2$,
$p = \frac{2n}{n - 2}$, and $B \ge 0$, if every $g \in C_c(X)$ supported in $D$ satisfies the Nash
inequality with constant $B$, then every $f \in C_c(X)$ supported in $D$ satisfies the homogeneous
$\ell^2$-Sobolev inequality with constant $A = (2^p - 1)^{2 / p} 2^{2(p - 1)} B$. -/
theorem sobolev_of_nash_finsupp {b : X → X → ℝ} (hb : IsGraphWeight b) (D : Set X) {n p B : ℝ}
    (hn : 2 < n) (hp : p = 2 * n / (n - 2)) (hB : 0 ≤ B)
    (hnash : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ D →
      (∑ x ∈ g.support, |g x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * weightedDegree b x) ^ (4 / n))
    (f : X →₀ ℝ) (hf : (f.support : Set X) ⊆ D) :
    (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (2 / p) ≤
      ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B *
        ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hn_pos : 0 < n := by linarith
  have hn_add2_pos : 0 < n + 2 := by linarith
  have hp_pos : 0 < p := zero_lt_two.trans (by rw [hp, lt_div_iff₀ hn2_pos]; linarith)
  have h2p_sub1_nn : 0 ≤ (2 : ℝ) ^ p - 1 :=
    sub_nonneg.mpr (Real.one_lt_rpow one_lt_two hp_pos).le
  let a : ℤ → ℝ := fun k ↦
    (2 : ℝ) ^ (p * (k : ℝ)) * vertexMeasure b (dyadicUpperFinset f (k - 1))
  let bk : ℤ → ℝ := fun k ↦
    ∑' q : X × X, b q.1 q.2 * (dyadicTrunc f k q.2 - dyadicTrunc f k q.1) ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (by positivity) (vertexMeasure_nonneg hb _)
  have hbk_nn : ∀ k, 0 ≤ bk k := fun _ ↦
    tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
  set Sa := ∑' k : ℤ, a k; have hSa_nn : 0 ≤ Sa := tsum_nonneg ha_nn
  set E := ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2
  have hE_nn : 0 ≤ E := tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
  have hLp_nn : 0 ≤ ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (weightedDegree_nonneg hb x)
  have hLp_le_Sa : ∑ x ∈ f.support, |f x| ^ p * weightedDegree b x ≤ ((2 : ℝ) ^ p - 1) * Sa :=
    sum_rpow_weightedDegree_le_dyadic hb hp_pos f
  rcases eq_or_lt_of_le hSa_nn with hSa0 | hSa_pos
  · rw [← hSa0, mul_zero] at hLp_le_Sa
    rw [le_antisymm hLp_le_Sa hLp_nn, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2p_sub1_nn _) (by positivity)) hB)
      hE_nn
  · have hSa_bound1 := tsum_dyadic_le_of_step (C := (2 : ℝ) ^ p * B ^ (n / (n + 2))) hn
      (mul_nonneg (by positivity) (Real.rpow_nonneg hB _)) ha_nn hbk_nn
      (summable_dyadic_vertexMeasure b hp_pos f)
      (summable_tsum_weight_mul_sq_dyadicTrunc_sub hb f) fun k ↦ by
        have h := dyadic_step_of_nash hb hn hp hB hnash hf k
        rw [show a (k + 1) = (2 : ℝ) ^ (p * ((k + 1 : ℤ) : ℝ)) *
          vertexMeasure b (dyadicUpperFinset f k) by dsimp only [a]; rw [add_sub_cancel_right]]
        linarith
    have hSa_split : Sa = Sa ^ ((n - 2) / (n + 2)) * Sa ^ (4 / (n + 2)) := by
      rw [← Real.rpow_add hSa_pos,
        show (n - 2) / (n + 2) + 4 / (n + 2) = 1 by field_simp [hn_add2_pos.ne']; ring,
        Real.rpow_one]
    have hSa_cancel : Sa ^ ((n - 2) / (n + 2)) ≤
        (2 : ℝ) ^ p * B ^ (n / (n + 2)) * (∑' k : ℤ, bk k) ^ (n / (n + 2)) :=
      le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hSa_pos (4 / (n + 2)))
    have hSbk_nn : 0 ≤ ∑' k : ℤ, bk k := tsum_nonneg hbk_nn
    have hSa_pow := Real.rpow_le_rpow (Real.rpow_nonneg hSa_nn _) hSa_cancel
      (by positivity : 0 ≤ (n + 2) / n)
    rw [← Real.rpow_mul hSa_nn, Real.mul_rpow
      (mul_nonneg (by positivity) (Real.rpow_nonneg hB _)) (Real.rpow_nonneg hSbk_nn _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hB _), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul hB, ← Real.rpow_mul hSbk_nn,
      show (n - 2) / (n + 2) * ((n + 2) / n) = 2 / p by
        rw [hp]; field_simp [hn_pos.ne', hn2_pos.ne', hn_add2_pos.ne'],
      show p * ((n + 2) / n) = 2 * (p - 1) by rw [hp]; field_simp [hn_pos.ne', hn2_pos.ne']; ring,
      show n / (n + 2) * ((n + 2) / n) = 1 by field_simp [hn_pos.ne', hn_add2_pos.ne'],
      Real.rpow_one, Real.rpow_one] at hSa_pow
    calc (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (2 / p)
        ≤ ((2 : ℝ) ^ p - 1) ^ (2 / p) * Sa ^ (2 / p) := by
          rw [← Real.mul_rpow h2p_sub1_nn hSa_nn]
          exact Real.rpow_le_rpow hLp_nn hLp_le_Sa (by positivity)
      _ ≤ ((2 : ℝ) ^ p - 1) ^ (2 / p) * ((2 : ℝ) ^ (2 * (p - 1)) * B * E) :=
          mul_le_mul_of_nonneg_left (hSa_pow.trans (mul_le_mul_of_nonneg_left
            (tsum_finsuppDirichletEnergy_dyadicTrunc_le hb f) (mul_nonneg (by positivity) hB)))
            (Real.rpow_nonneg h2p_sub1_nn _)
      _ = ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B * E := by ring

/-- **Equivalence of homogeneous $\ell^2$-Sobolev and Nash inequalities** on $C_c(D)$ for any
subset $D \subseteq X$, dimension $n > 2$, and Sobolev exponent $p = \frac{2n}{n - 2}$. -/
theorem sobolev_iff_nash_finsupp {b : X → X → ℝ} (hb : IsGraphWeight b) (D : Set X) {n p : ℝ}
    (hn : 2 < n) (hp : p = 2 * n / (n - 2)) :
    (∃ A > 0, ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ D →
      (∑ x ∈ f.support, |f x| ^ p * weightedDegree b x) ^ (2 / p) ≤
        A * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) ↔
    (∃ B > 0, ∀ f : X →₀ ℝ, (f.support : Set X) ⊆ D →
      (∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
          (∑ x ∈ f.support, |f x| * weightedDegree b x) ^ (4 / n)) := by
  refine ⟨fun ⟨A, hA_pos, hA⟩ ↦
    ⟨A, hA_pos, fun f hf ↦ nash_of_sobolev_finsupp hb hn hp hA_pos.le f (hA f hf)⟩, ?_⟩
  rintro ⟨B, hB_pos, hB⟩; have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hp_pos : 0 < p := zero_lt_two.trans (by rw [hp, lt_div_iff₀ hn2_pos]; linarith)
  have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp_pos)
  exact ⟨((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B, by positivity,
    sobolev_of_nash_finsupp hb D hn hp hB_pos.le hB⟩

/-- **Nash inequality from local subset isoperimetry**: under local subset isoperimetry at volume
threshold $v_0 > 0$ with dimension $n > 2$, every $f \in C_c(X)$ satisfying
$\mu(\mathrm{supp}(f)) \le v_0$ obeys the Nash inequality with constant
$B = \left(\frac{2(n - 1)}{c(n - 2)}\right)^2$. -/
theorem nash_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b) {c v₀ n : ℝ}
    (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {f : X →₀ ℝ} (hsupp : vertexMeasure b f.support ≤ v₀) :
    (∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
      (2 * (n - 1) / (c * (n - 2))) ^ 2 *
        (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
        (∑ x ∈ f.support, |f x| * weightedDegree b x) ^ (4 / n) :=
  nash_of_sobolev_finsupp hb hn rfl (sq_nonneg _) f
    (dirichlet_l2_sobolev_of_isoperimetry hb hc hv₀ hn hiso hsupp)

/-- **Global Nash inequality ($v_0 = \infty$)**: for $n > 2$, global subset isoperimetry implies
the Nash inequality on all of $C_c(X)$ with constant
$B = \left(\frac{2(n - 1)}{c(n - 2)}\right)^2$. -/
theorem nash_of_global_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b) {c n : ℝ}
    (hc : 0 < c) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    (∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
      (2 * (n - 1) / (c * (n - 2))) ^ 2 *
        (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
        (∑ x ∈ f.support, |f x| * weightedDegree b x) ^ (4 / n) :=
  nash_of_sobolev_finsupp hb hn rfl (sq_nonneg _) f
    (dirichlet_l2_sobolev_of_global_isoperimetry hb hc hn hiso f)

end NashSobolev

/-! ### Dirichlet $\ell^2$-Poincaré Inequality, Faber–Krahn Bound, and $K_3$ Benchmarks -/

section DirichletPoincareAndBenchmarks

variable {X : Type*}

/-- **From Nash inequality to $\ell^2$-Dirichlet Poincaré inequality** on a finite domain
$D \subseteq X$: if $n > 2$ and the Nash inequality holds on $C_c(D)$ with constant $B > 0$, then
$\sum_{x \in \mathrm{supp}(f)} |f(x)|^2 \deg_b(x) \le
B \mu(D)^{2 / n} \sum_{x, y \in X} b(x, y) (f(y) - f(x))^2$ for every $f \in C_c(X)$ supported in
$D$. -/
theorem dirichlet_l2_poincare_of_nash {b : X → X → ℝ} (hb : IsGraphWeight b) (D : Finset X)
    {n B : ℝ} (hn : 2 < n) (hB : 0 < B)
    (hnash : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ (D : Set X) →
      (∑ x ∈ g.support, |g x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * weightedDegree b x) ^ (4 / n))
    (f : X →₀ ℝ) (hf : (f.support : Set X) ⊆ (D : Set X)) :
    ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x ≤
      B * (vertexMeasure b D) ^ (2 / n) * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  have hn_pos : 0 < n := by linarith
  set L₂ := ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x
  set L₁ := ∑ x ∈ f.support, |f x| * weightedDegree b x
  set E := ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2
  have hL₂_nn : 0 ≤ L₂ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (weightedDegree_nonneg hb x)
  have hL₁_nn : 0 ≤ L₁ :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (abs_nonneg _) (weightedDegree_nonneg hb x)
  have hE_nn : 0 ≤ E := tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
  have hμ_nn : 0 ≤ vertexMeasure b D := vertexMeasure_nonneg hb D
  rcases eq_or_lt_of_le hL₂_nn with hL₂0 | hL₂_pos
  · rw [← hL₂0]; exact mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hμ_nn _)) hE_nn
  · have hfD : f.support ⊆ D := Finset.coe_subset.mp hf
    have hcs := Real.inner_le_weight_mul_Lp_of_nonneg D one_le_two
      (weightedDegree b) (fun x ↦ |f x|) (weightedDegree_nonneg hb) (fun _ ↦ abs_nonneg _)
    rw [← vertexMeasure_def,
      show ∑ x ∈ D, weightedDegree b x * |f x| = L₁ by
        dsimp only [L₁]
        rw [Finset.sum_subset hfD fun _ _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, abs_zero, zero_mul]]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      show ∑ x ∈ D, weightedDegree b x * |f x| ^ (2 : ℝ) = L₂ by
        dsimp only [L₂]
        rw [Finset.sum_subset hfD fun _ _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, abs_zero, sq, zero_mul, zero_mul]]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, mul_comm]] at hcs
    have hcs_pow := Real.rpow_le_rpow hL₁_nn hcs (by positivity : 0 ≤ 4 / n)
    rw [Real.mul_rpow (Real.rpow_nonneg hμ_nn _) (Real.rpow_nonneg hL₂_nn _),
      ← Real.rpow_mul hμ_nn, ← Real.rpow_mul hL₂_nn,
      show (1 - (2 : ℝ)⁻¹) * (4 / n) = 2 / n by ring,
      show (2 : ℝ)⁻¹ * (4 / n) = 2 / n by ring] at hcs_pow
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hL₂_pos (2 / n))
    calc L₂ * L₂ ^ (2 / n)
        = L₂ ^ (1 : ℝ) * L₂ ^ (2 / n) := by rw [Real.rpow_one]
      _ = L₂ ^ (1 + 2 / n) := (Real.rpow_add hL₂_pos 1 (2 / n)).symm
      _ ≤ B * E * ((vertexMeasure b D) ^ (2 / n) * L₂ ^ (2 / n)) :=
          (hnash f hf).trans (mul_le_mul_of_nonneg_left hcs_pow (mul_nonneg hB.le hE_nn))
      _ = (B * (vertexMeasure b D) ^ (2 / n) * E) * L₂ ^ (2 / n) := by ring

/-- **Faber–Krahn spectral lower bound for `finsuppDirichletEnergy` from Nash inequality**
on a finite domain $D \subseteq X$ with positive vertex measure $\mu(D) > 0$. -/
theorem faber_krahn_finsuppDirichletEnergy_of_nash {b : X → X → ℝ} (hb : IsGraphWeight b)
    (D : Finset X)
    {n B : ℝ} (hn : 2 < n) (hB : 0 < B) (hμ : 0 < vertexMeasure b D)
    (hnash : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ (D : Set X) →
      (∑ x ∈ g.support, |g x| ^ 2 * weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * weightedDegree b x) ^ (4 / n))
    (f : X →₀ ℝ) (hf : (f.support : Set X) ⊆ (D : Set X)) :
    1 / (2 * B * (vertexMeasure b D) ^ (2 / n)) *
        ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x ≤ finsuppDirichletEnergy b f := by
  have hpoinc := dirichlet_l2_poincare_of_nash hb D hn hB hnash f hf
  rw [← two_mul_finsuppDirichletEnergy] at hpoinc
  rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos (mul_pos two_pos hB) (Real.rpow_pos_of_pos hμ _))]
  linarith

/-- **$\ell^2$-Dirichlet Poincaré inequality from local subset isoperimetry**: under local subset
isoperimetry at volume threshold $v_0 > 0$ with $n > 2$, every finite subset $D \subseteq X$ with
$\mu(D) \le v_0$ and every $f \in C_c(X)$ supported in $D$ satisfy
$\sum_{x \in \mathrm{supp}(f)} |f(x)|^2 \deg_b(x) \le
\left(\frac{2(n - 1)}{c(n - 2)}\right)^2 \mu(D)^{2 / n}
\sum_{x, y \in X} b(x, y) (f(y) - f(x))^2$. -/
theorem dirichlet_l2_poincare_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {D : Finset X} (hD : vertexMeasure b D ≤ v₀)
    {f : X →₀ ℝ} (hf : (f.support : Set X) ⊆ (D : Set X)) :
    ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x ≤
      (2 * (n - 1) / (c * (n - 2))) ^ 2 * (vertexMeasure b D) ^ (2 / n) *
        ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2 := by
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := sub_pos.mpr hn
  have hB : 0 < (2 * (n - 1) / (c * (n - 2))) ^ 2 := by positivity
  exact dirichlet_l2_poincare_of_nash hb D hn hB
    (fun g hg ↦ nash_of_isoperimetry hb hc hv₀ hn hiso
      ((vertexMeasure_mono hb (Finset.coe_subset.mp hg)).trans hD)) f hf

/-- **Faber–Krahn spectral lower bound for `finsuppDirichletEnergy` from local subset
isoperimetry**:
for $n > 2$ and any finite subset $D \subseteq X$ with $0 < \mu(D) \le v_0$, every $f \in C_c(X)$
supported in $D$ satisfies
$\frac{c^2 (n - 2)^2}{8 (n - 1)^2 \mu(D)^{2 / n}} \sum_{x \in \mathrm{supp}(f)} |f(x)|^2 \deg_b(x)
\le h_{b, 0}(f)$. -/
theorem faber_krahn_finsuppDirichletEnergy_of_isoperimetry {b : X → X → ℝ} (hb : IsGraphWeight b)
    {c v₀ n : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 2 < n)
    (hiso : ∀ Ω : Finset X, vertexMeasure b Ω ≤ v₀ →
      c * (vertexMeasure b Ω) ^ (1 - 1 / n) ≤ edgeBoundaryMeasure b Ω)
    {D : Finset X} (hμ : 0 < vertexMeasure b D) (hD : vertexMeasure b D ≤ v₀)
    {f : X →₀ ℝ} (hf : (f.support : Set X) ⊆ (D : Set X)) :
    c ^ 2 * (n - 2) ^ 2 / (8 * (n - 1) ^ 2 * (vertexMeasure b D) ^ (2 / n)) *
        ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree b x ≤ finsuppDirichletEnergy b f := by
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := sub_pos.mpr hn
  have hB : 0 < (2 * (n - 1) / (c * (n - 2))) ^ 2 := by positivity
  have hfk := faber_krahn_finsuppDirichletEnergy_of_nash hb D hn hB hμ
    (fun g hg ↦ nash_of_isoperimetry hb hc hv₀ hn hiso
      ((vertexMeasure_mono hb (Finset.coe_subset.mp hg)).trans hD)) f hf
  refine (le_of_eq ?_).trans hfk
  congr 1
  field_simp [hc.ne', hn1.ne', hn2.ne', (Real.rpow_pos_of_pos hμ (2 / n)).ne']
  ring

private lemma weightedDegree_completeGraph_fin3 (x : Fin 3) :
    weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x = 2 := by
  rw [weightedDegree_simpleGraphWeight]
  exact_mod_cast (show (⊤ : SimpleGraph (Fin 3)).degree x = 2 by fin_cases x <;> decide)

/-- Positive benchmark check on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): on the proper $2$-vertex subset
$D = \{0, 1\}$, the Nash inequality holds for every $n > 2$ with explicit constant $B = 1$. -/
theorem nash_completeGraph_fin3_pair {n : ℝ} (hn : 2 < n) (f : Fin 3 →₀ ℝ)
    (hf : (f.support : Set (Fin 3)) ⊆ (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) :
    (∑ x ∈ f.support, |f x| ^ 2 *
      weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (1 + 2 / n) ≤
      1 * (∑' q : Fin 3 × Fin 3,
        simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) q.1 q.2 * (f q.2 - f q.1) ^ 2) *
        (∑ x ∈ f.support, |f x| *
          weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (4 / n) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hf2 : f 2 = 0 := by
    by_contra hne
    have hmem : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hf (Finsupp.mem_support_iff.mpr hne)
    simp at hmem
  have hn_pos : 0 < n := by linarith
  set L₂ := ∑ x ∈ f.support, |f x| ^ 2 * weightedDegree (simpleGraphWeight G) x
  set L₁ := ∑ x ∈ f.support, |f x| * weightedDegree (simpleGraphWeight G) x
  set E := ∑' q : Fin 3 × Fin 3, simpleGraphWeight G q.1 q.2 * (f q.2 - f q.1) ^ 2
  have hL₂_val : L₂ = 2 * (f 0 ^ 2 + f 1 ^ 2) := by
    dsimp only [L₂, G]; rw [Finset.sum_subset (Finset.subset_univ f.support) fun _ _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, sq, zero_mul, zero_mul]]
    simp only [Fin.sum_univ_three, weightedDegree_completeGraph_fin3, hf2, sq_abs]; ring
  have hL₁_val : L₁ = 2 * (|f 0| + |f 1|) := by
    dsimp only [L₁, G]; rw [Finset.sum_subset (Finset.subset_univ f.support) fun _ _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, abs_zero, zero_mul]]
    simp only [Fin.sum_univ_three, weightedDegree_completeGraph_fin3, hf2, abs_zero]; ring
  have hE_val : E = 2 * (f 1 - f 0) ^ 2 + 2 * f 0 ^ 2 + 2 * f 1 ^ 2 := by
    dsimp only [E, G]; rw [tsum_fintype, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, simpleGraphWeight_eq_ite, SimpleGraph.top_adj, ne_eq,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, not_true_eq_false, ↓reduceIte, hf2]; ring
  have hL₂_nn : 0 ≤ L₂ := by rw [hL₂_val]; positivity
  have hL₁_nn : 0 ≤ L₁ := by rw [hL₁_val]; positivity
  have hL₂_le_E : L₂ ≤ E := by rw [hL₂_val, hE_val]; nlinarith [sq_nonneg (f 1 - f 0)]
  have hL₂_pow : L₂ ^ (2 / n) ≤ L₁ ^ (4 / n) := by
    have h := Real.rpow_le_rpow hL₂_nn (show L₂ ≤ L₁ ^ (2 : ℝ) by
      rw [Real.rpow_two, hL₂_val, hL₁_val]
      nlinarith [sq_abs (f 0), sq_abs (f 1), abs_nonneg (f 0), abs_nonneg (f 1),
        sq_nonneg (f 0), sq_nonneg (f 1)]) (by positivity : 0 ≤ 2 / n)
    rwa [← Real.rpow_mul hL₁_nn, show (2 : ℝ) * (2 / n) = 4 / n by ring] at h
  rw [show L₂ ^ (1 + 2 / n) = L₂ * L₂ ^ (2 / n) by
    rcases eq_or_lt_of_le hL₂_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add hpos, Real.rpow_one], one_mul]
  exact mul_le_mul hL₂_le_E hL₂_pow (Real.rpow_nonneg hL₂_nn _) (hL₂_nn.trans hL₂_le_E)

/-- Positive Sobolev benchmark on $K_3$: on $D = \{0, 1\}$, the homogeneous $\ell^2$-Sobolev
inequality holds for every $n > 2$ and $p = \frac{2n}{n - 2}$. -/
theorem sobolev_completeGraph_fin3_pair {n p : ℝ} (hn : 2 < n) (hp : p = 2 * n / (n - 2)) :
    ∃ A > 0, ∀ f : Fin 3 →₀ ℝ,
      (f.support : Set (Fin 3)) ⊆ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) →
        (∑ x ∈ f.support, |f x| ^ p *
          weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (2 / p) ≤
          A * ∑' q : Fin 3 × Fin 3,
            simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) q.1 q.2 * (f q.2 - f q.1) ^ 2 :=
  (sobolev_iff_nash_finsupp (isGraphWeight_simpleGraphWeight (⊤ : SimpleGraph (Fin 3)))
    (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) hn hp).mpr
    ⟨1, zero_lt_one, nash_completeGraph_fin3_pair hn⟩

/-- Negative sharpness check on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): on $D = \mathrm{univ}$, no
constant $B > 0$ satisfies the Nash inequality because $f \equiv 1$ has zero Dirichlet energy. -/
theorem not_nash_completeGraph_fin3_univ (n : ℝ) :
    ¬ ∃ B > 0, ∀ f : Fin 3 →₀ ℝ,
      (f.support : Set (Fin 3)) ⊆ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) →
        (∑ x ∈ f.support, |f x| ^ 2 *
          weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (1 + 2 / n) ≤
          B * (∑' q : Fin 3 × Fin 3,
            simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) q.1 q.2 * (f q.2 - f q.1) ^ 2) *
            (∑ x ∈ f.support, |f x| *
              weightedDegree (simpleGraphWeight (⊤ : SimpleGraph (Fin 3))) x) ^ (4 / n) := by
  rintro ⟨B, -, hB⟩
  let f : Fin 3 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hf_apply : ∀ x : Fin 3, f x = 1 := fun _ ↦ rfl
  have hspec := hB f (by simp)
  rw [show f.support = Finset.univ by ext x; simp [Finsupp.mem_support_iff, hf_apply x],
    Fin.sum_univ_three,
    show (∑' q : Fin 3 × Fin 3,
      simpleGraphWeight (⊤ : SimpleGraph (Fin 3)) q.1 q.2 * (f q.2 - f q.1) ^ 2) = 0 by
        simp [hf_apply],
    mul_zero, zero_mul] at hspec
  simp only [weightedDegree_completeGraph_fin3, hf_apply, abs_one, one_pow, one_mul] at hspec
  exact not_lt_of_ge hspec (Real.rpow_pos_of_pos (by positivity) _)

end DirichletPoincareAndBenchmarks

end WeightedGraph
