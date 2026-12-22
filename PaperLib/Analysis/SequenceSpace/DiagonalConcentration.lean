/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Diagonal Concentration of $\ell^p$-Dominated Probability Measures on $\mathbb{Z}^2$

A probability measure $\mu$ on $\mathbb{Z}^2$ whose point masses satisfy an off-diagonal decay bound
\[
  \mu\{(i, j)\} \le c \lambda^{|i - j|} x_i y_j
\]
with $c \le 1$, $0 \le \lambda \le 4/5$, and unit vectors $x, y \in \ell^p(\mathbb{Z}, \mathbb{R})$
($1 < p < 2$) with nonnegative entries satisfies $c \ge 1/9$ and concentrates near a diagonal point
$(k, k) \in \mathbb{Z}^2$ (`SequenceSpace.diagonalConcentration_of_isProbabilityMeasure`). We also
provide discrete probability-density bridges (`SequenceSpace.weightedProductMeasure`) and
sharpness/counterexample witnesses.

## Main declarations

* `SequenceSpace.diagonalConcentration_inv_nine_le`: lower bound `1 / 9 ≤ c` whenever `μ` is a
  probability measure on `ℤ × ℤ` dominated by `c * λ ^ (i - j).natAbs * x i * y j` with
  `0 ≤ λ ≤ 4 / 5` and unit nonnegative `x, y ∈ lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)` (`1 < p < 2`).
* `SequenceSpace.diagonalConcentration_of_isProbabilityMeasure`: full concentration theorem on
  `MeasureTheory.Measure (ℤ × ℤ)` `[IsProbabilityMeasure μ]` with explicit constant `C > 0`
  depending only on `p ∈ (1, 2)` and exponent `min (2 / (p - 1)) (2 + 1 / (p - 1))`
  (simplifying to `2 / (p - 1)` for `3 / 2 ≤ p < 2` in
  `SequenceSpace.diagonalConcentration_of_three_halves_le`).
* `SequenceSpace.weightedProductMeasure`: canonical finitely-supported probability measure on
  `ℤ × ℤ` induced by a nonnegative density summing to `1`, with
  `SequenceSpace.diagonalConcentration_finset`: specialization to finitely supported densities and
  sequences.
* `SequenceSpace.diagonalConcentration_dirac_witness`,
  `SequenceSpace.diagonalConcentration_c_gt_one_counterexample`: positive and sharpness
  witnesses.

## References

* Ben Green, Aled Walker, *Extremal problems for GCDs*, arXiv:2012.02078 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SequenceSpace

private lemma p_real_toReal {p : ℝ} (hp : 0 < p) : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal hp.le

private lemma p_ne_zero {p : ℝ} (hp : 0 < p) : ENNReal.ofReal p ≠ 0 := by
  simpa using hp

private lemma lp_norm_rpow_eq_tsum {p : ℝ} (hp : 0 < p)
    (x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) :
    HasSum (fun i : ℤ ↦ x i ^ p) (‖x‖ ^ p) := by
  have hpr : 0 < (ENNReal.ofReal p).toReal := by rwa [p_real_toReal hp]
  have hs := lp.hasSum_norm hpr x
  simpa [p_real_toReal hp, Real.norm_of_nonneg (hx _)] using hs

private lemma lp_sum_rpow_le_one {p : ℝ} (hp : 0 < p)
    (x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hx1 : ‖x‖ = 1)
    (s : Finset ℤ) : ∑ i ∈ s, x i ^ p ≤ 1 := by
  have hs := lp_norm_rpow_eq_tsum hp x hx
  rw [hx1, Real.one_rpow] at hs
  exact sum_le_hasSum s (fun i _ ↦ Real.rpow_nonneg (hx i) p) hs

private lemma lp_coord_le_one {p : ℝ} (hp : 0 < p)
    (x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hx1 : ‖x‖ = 1)
    (i : ℤ) : x i ≤ 1 := by
  have h := lp.norm_apply_le_norm (p_ne_zero hp) x i
  rw [Real.norm_of_nonneg (hx i), hx1] at h
  exact h

private lemma rpow_le_rpow_of_le_one {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : t ≤ t ^ r := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow hr0.ne']
  · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ r := Real.rpow_le_rpow_of_exponent_ge hpos ht1 hr1

private lemma exists_max_diag_prod {p : ℝ} (hp : 0 < p)
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧ ∀ i : ℤ, x i * y i ≤ x k * y k := by
  by_cases h0 : ∀ i : ℤ, x i * y i = 0
  · exact ⟨0, Or.inl rfl, fun i ↦ by rw [h0 i, h0 0]⟩
  · push Not at h0
    rcases h0 with ⟨i₀, hi₀⟩
    have hpos : 0 < x i₀ * y i₀ :=
      lt_of_le_of_ne (mul_nonneg (hx i₀) (hy i₀)) hi₀.symm
    have hxt : Tendsto (fun i : ℤ ↦ x i ^ p) cofinite (𝓝 0) :=
      (lp_norm_rpow_eq_tsum hp x hx).summable.tendsto_cofinite_zero
    have hyt : Tendsto (fun i : ℤ ↦ y i ^ p) cofinite (𝓝 0) :=
      (lp_norm_rpow_eq_tsum hp y hy).summable.tendsto_cofinite_zero
    have hx_tend : Tendsto (fun i : ℤ ↦ x i) cofinite (𝓝 0) := by
      have hcomp := ((Real.continuous_rpow_const (inv_pos.mpr hp).le).tendsto 0).comp hxt
      rw [Real.zero_rpow (inv_pos.mpr hp).ne'] at hcomp
      refine hcomp.congr fun i ↦ ?_
      simp [Function.comp_apply, Real.rpow_rpow_inv (hx i) hp.ne']
    have hy_tend : Tendsto (fun i : ℤ ↦ y i) cofinite (𝓝 0) := by
      have hcomp := ((Real.continuous_rpow_const (inv_pos.mpr hp).le).tendsto 0).comp hyt
      rw [Real.zero_rpow (inv_pos.mpr hp).ne'] at hcomp
      refine hcomp.congr fun i ↦ ?_
      simp [Function.comp_apply, Real.rpow_rpow_inv (hy i) hp.ne']
    have hprod_tend : Tendsto (fun i : ℤ ↦ x i * y i) cofinite (𝓝 0) := by
      simpa using hx_tend.mul hy_tend
    have hfin : {i : ℤ | x i₀ * y i₀ / 2 ≤ x i * y i}.Finite := by
      have hev : ∀ᶠ i : ℤ in cofinite, x i * y i < x i₀ * y i₀ / 2 :=
        hprod_tend.eventually (gt_mem_nhds (by linarith))
      rw [eventually_cofinite] at hev
      simpa [not_lt] using hev
    let s : Finset ℤ := hfin.toFinset
    have hi₀s : i₀ ∈ s :=
      hfin.mem_toFinset.mpr (show x i₀ * y i₀ / 2 ≤ x i₀ * y i₀ by linarith)
    rcases s.exists_max_image (fun i ↦ x i * y i) ⟨i₀, hi₀s⟩ with ⟨k, hks, hkmax⟩
    have hxkpos : 0 < x i₀ * y i₀ / 2 := by linarith
    have hkpos : 0 < x k * y k := lt_of_lt_of_le hxkpos (hfin.mem_toFinset.mp hks)
    refine ⟨k, Or.inr ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · exact (mul_pos_iff.mp hkpos).elim (·.1) fun h ↦ False.elim (by linarith [hx k, h.1])
    · exact (mul_pos_iff.mp hkpos).elim (·.2) fun h ↦ False.elim (by linarith [hy k, h.2])
    · by_cases hi : i ∈ s
      · exact hkmax i hi
      · have hilt : x i * y i < x i₀ * y i₀ / 2 := by
          simpa [s] using hfin.mem_toFinset.not.mp hi
        exact hilt.le.trans (hfin.mem_toFinset.mp hks)

private lemma hasSum_measureReal_singleton (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ] :
    HasSum (fun z : ℤ × ℤ ↦ μ.real {z}) 1 := by
  have hpart : (⋃ z : ℤ × ℤ, ({z} : Set (ℤ × ℤ))) = Set.univ := by
    ext z; simp
  have hdisj : Pairwise fun a b : ℤ × ℤ ↦ Disjoint ({a} : Set (ℤ × ℤ)) {b} :=
    fun a b hab ↦ Set.disjoint_singleton.mpr hab
  have hmeas : μ (⋃ z : ℤ × ℤ, ({z} : Set (ℤ × ℤ))) = ∑' z : ℤ × ℤ, μ {z} :=
    measure_iUnion hdisj fun _ ↦ measurableSet_singleton _
  rw [hpart, measure_univ] at hmeas
  have hsumm_enn : Summable (fun z : ℤ × ℤ ↦ μ {z}) := CompleteLattice.summable
  have htsum_ne_top : (∑' z : ℤ × ℤ, μ {z}) ≠ ⊤ := by rw [← hmeas]; exact ENNReal.one_ne_top
  have h0 : Tendsto (fun s : Finset (ℤ × ℤ) ↦ ∑ z ∈ s, μ {z})
      atTop (𝓝 (∑' z : ℤ × ℤ, μ {z})) := hsumm_enn.hasSum
  have htend : Tendsto (fun s : Finset (ℤ × ℤ) ↦ ∑ z ∈ s, μ.real {z})
      atTop (𝓝 (∑' z : ℤ × ℤ, μ {z}).toReal) := by
    have h1 := (ENNReal.continuousAt_toReal htsum_ne_top).tendsto.comp h0
    refine h1.congr' ?_
    filter_upwards with s
    simp only [Function.comp_apply, measureReal_def]
    exact ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ {z}
  rw [← hmeas, ENNReal.toReal_one] at htend
  exact htend

private lemma measureReal_set_eq_tsum (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (S : Set (ℤ × ℤ)) :
    μ.real S = ∑' z : ℤ × ℤ, S.indicator (fun w ↦ μ.real {w}) z := by
  have hpart : (⋃ z ∈ S, ({z} : Set (ℤ × ℤ))) = S := by ext z; simp
  have hdisj : S.PairwiseDisjoint (fun z : ℤ × ℤ ↦ ({z} : Set (ℤ × ℤ))) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  have hmeas : μ S = ∑' z : S, μ {z.val} := by
    conv_lhs => rw [← hpart]
    exact measure_biUnion S.to_countable hdisj fun _ _ ↦ measurableSet_singleton _
  have hsumm_sub : Summable (fun z : S ↦ μ.real {z.val}) :=
    (hasSum_measureReal_singleton μ).summable.comp_injective Subtype.val_injective
  have htoReal : μ.real S = ∑' z : S, μ.real {z.val} := by
    rw [measureReal_def, hmeas]
    have hne : (∑' z : S, μ {z.val}) ≠ ⊤ := by rw [← hmeas]; exact measure_ne_top μ S
    have h0 : Tendsto (fun F : Finset S ↦ ∑ z ∈ F, μ {z.val})
        atTop (𝓝 (∑' z : S, μ {z.val})) := CompleteLattice.summable.hasSum
    have h1 : Tendsto (fun F : Finset S ↦ ∑ z ∈ F, μ.real {z.val}) atTop
        (𝓝 (∑' z : S, μ {z.val}).toReal) := by
      refine ((ENNReal.continuousAt_toReal hne).tendsto.comp h0).congr fun F ↦ ?_
      simp only [Function.comp_apply, measureReal_def]
      exact ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ {z.val}
    exact hsumm_sub.hasSum.unique h1 |>.symm
  rw [htoReal, ← tsum_subtype (S : Set (ℤ × ℤ)) fun w ↦ μ.real {w}]

private lemma measureReal_le_of_finset_sum_le (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (S : Set (ℤ × ℤ)) {B : ℝ}
    (hF : ∀ F : Finset (ℤ × ℤ), (∀ z ∈ F, z ∈ S) → ∑ z ∈ F, μ.real {z} ≤ B) :
    μ.real S ≤ B := by
  classical
  rw [measureReal_set_eq_tsum μ S]
  have hsumm : Summable (S.indicator fun w ↦ μ.real {w}) :=
    (hasSum_measureReal_singleton μ).summable.indicator S
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  let s' := s.filter (· ∈ S)
  calc ∑ z ∈ s, S.indicator (fun w ↦ μ.real {w}) z
      = ∑ z ∈ s, (if z ∈ S then μ.real {z} else 0) :=
        Finset.sum_congr rfl fun z _ ↦ Set.indicator_apply S (fun w ↦ μ.real {w}) z
    _ = ∑ z ∈ s', μ.real {z} := by rw [Finset.sum_filter]
    _ ≤ B := hF s' fun z hz ↦ (Finset.mem_filter.mp hz).2

private lemma sum_finset_rpow_half_mul_le {p : ℝ}
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (I : Finset ℤ) (m : ℤ) {Bx By : ℝ}
    (hBx : ∑ i ∈ I, x i ^ p ≤ Bx) (hBy : ∑ i ∈ I, y (i + m) ^ p ≤ By) :
    ∑ i ∈ I, (x i * y (i + m)) ^ (p / 2) ≤ √Bx * √By := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun i ↦ x i ^ (p / 2)) (fun i ↦ y (i + m) ^ (p / 2))
  have hsq : ∀ i ∈ I, x i ^ (p / 2) * y (i + m) ^ (p / 2) = (x i * y (i + m)) ^ (p / 2) :=
    fun i _ ↦ (Real.mul_rpow (hx i) (hy (i + m))).symm
  have hsqx : ∀ i ∈ I, (x i ^ (p / 2)) ^ 2 = x i ^ p := fun i _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    congr 1; ring
  have hsqy : ∀ i ∈ I, (y (i + m) ^ (p / 2)) ^ 2 = y (i + m) ^ p := fun i _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy (i + m))]
    congr 1; ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_congr rfl hsqx, Finset.sum_congr rfl hsqy] at hcs
  have hBx0 : 0 ≤ Bx := (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) p).trans hBx
  have hBy0 : 0 ≤ By := (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy (i + m)) p).trans hBy
  have hprod : (∑ i ∈ I, (x i * y (i + m)) ^ (p / 2)) ^ 2 ≤ (√Bx * √By) ^ 2 := by
    calc (∑ i ∈ I, (x i * y (i + m)) ^ (p / 2)) ^ 2
        ≤ (∑ i ∈ I, x i ^ p) * ∑ i ∈ I, y (i + m) ^ p := hcs
      _ ≤ Bx * By := mul_le_mul hBx hBy
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy (i + m)) p) hBx0
      _ = (√Bx * √By) ^ 2 := by rw [mul_pow, Real.sq_sqrt hBx0, Real.sq_sqrt hBy0]
  exact le_of_sq_le_sq hprod (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sum_nat_Icc_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a b : ℕ) :
    ∑ n ∈ Finset.Icc a b, r ^ n ≤ r ^ a / (1 - r) := by
  have hhas : HasSum (fun k : ℕ ↦ r ^ (k + a)) (r ^ a / (1 - r)) := by
    simpa [div_eq_mul_inv, add_comm, pow_add] using
      (hasSum_geometric_of_lt_one h0 h1).mul_left (r ^ a)
  classical
  let s : Finset ℕ := (Finset.Icc a b).image (· - a)
  calc ∑ n ∈ Finset.Icc a b, r ^ n
      = ∑ k ∈ s, r ^ (k + a) :=
        Finset.sum_bij (fun n _ ↦ n - a) (fun n hn ↦ Finset.mem_image_of_mem _ hn)
          (fun x hx y hy h ↦ by rw [Finset.mem_Icc] at hx hy; omega)
          (fun k hk ↦ by rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩)
          (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Nat.sub_add_cancel hn.1])
    _ ≤ r ^ a / (1 - r) := sum_le_hasSum s (fun k _ ↦ pow_nonneg h0 _) hhas

private lemma sum_abs_geom_nonzero_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (M : Finset ℤ) (hM0 : (0 : ℤ) ∉ M) :
    ∑ m ∈ M, lam ^ m.natAbs ≤ 2 * lam / (1 - lam) := by
  classical
  let N := M.image Int.natAbs
  have hN0 : 0 ∉ N := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨m, hm, hm0⟩
    exact hM0 (Int.natAbs_eq_zero.mp hm0 ▸ hm)
  have hfib : ∑ m ∈ M, lam ^ m.natAbs ≤ ∑ n ∈ N, 2 * lam ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := N) (fun m hm ↦ Finset.mem_image_of_mem _ hm)]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hsub : M.filter (fun m ↦ m.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := fun m hm ↦ by
      have hm' := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq m with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hcard : (M.filter fun m ↦ m.natAbs = n).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ m ∈ M with m.natAbs = n, lam ^ m.natAbs
        = ((M.filter fun m ↦ m.natAbs = n).card : ℝ) * lam ^ n := by
          rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]]; simp
      _ ≤ 2 * lam ^ n := by gcongr; exact_mod_cast hcard
  have hK : ∃ K : ℕ, N ⊆ Finset.Icc 1 K := by
    by_cases hNe : N.Nonempty
    · exact ⟨N.max' hNe, fun n hn ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun h ↦ hN0 (h ▸ hn), N.le_max' n hn⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hNe; exact ⟨0, by simp [hNe]⟩
  rcases hK with ⟨K, hNK⟩
  calc ∑ m ∈ M, lam ^ m.natAbs
      ≤ ∑ n ∈ N, 2 * lam ^ n := hfib
    _ = 2 * ∑ n ∈ N, lam ^ n := (Finset.mul_sum ..).symm
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 K, lam ^ n := by gcongr
    _ ≤ 2 * (lam ^ 1 / (1 - lam)) := by
        gcongr; exact sum_nat_Icc_pow_le h0 h1 1 K
    _ = 2 * lam / (1 - lam) := by simp [pow_one, mul_div_assoc']

private lemma sum_abs_geom_all_le {lam : ℝ} (h0 : 0 ≤ lam) (h45 : lam ≤ 4 / 5)
    (M : Finset ℤ) : ∑ m ∈ M, lam ^ m.natAbs ≤ 9 := by
  classical
  have h1 : lam < 1 := by linarith
  have hsub : M ⊆ insert 0 (M.erase 0) := fun m hm ↦ by
    by_cases hm0 : m = 0 <;> simp [hm0, hm]
  calc ∑ m ∈ M, lam ^ m.natAbs
      ≤ ∑ m ∈ insert 0 (M.erase 0), lam ^ m.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg h0 _
    _ = lam ^ (0 : ℤ).natAbs + ∑ m ∈ M.erase 0, lam ^ m.natAbs :=
        Finset.sum_insert (Finset.notMem_erase 0 M)
    _ = 1 + ∑ m ∈ M.erase 0, lam ^ m.natAbs := by simp
    _ ≤ 1 + 2 * lam / (1 - lam) := by
        gcongr; exact sum_abs_geom_nonzero_le h0 h1 _ (Finset.notMem_erase 0 M)
    _ ≤ 9 := by
        have hpos : 0 < 1 - lam := sub_pos.mpr h1
        have h2 : 2 * lam / (1 - lam) ≤ 8 := (div_le_iff₀ hpos).mpr (by linarith)
        linarith

private lemma sum_off_k_rpow_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) {k : ℤ} (_hmax : ∀ i : ℤ, x i * y i ≤ x k * y k)
    (I : Finset ℤ) (hkI : k ∉ I) :
    ∑ i ∈ I, x i ^ p ≤ 2 * (1 - x k * y k) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set γ : ℝ := 1 - x k * y k
  have hxk0 : 0 ≤ x k := hx k
  have hyk0 : 0 ≤ y k := hy k
  have hxk1 : x k ≤ 1 := lp_coord_le_one hp0 x hx hx1 k
  have hyk1 : y k ≤ 1 := lp_coord_le_one hp0 y hy hy1 k
  have hxy1 : x k * y k ≤ 1 := (mul_le_mul hxk1 hyk1 hyk0 zero_le_one).trans_eq (mul_one 1)
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hxy1
  have hγ1 : γ ≤ 1 := by simp only [γ]; linarith [mul_nonneg hxk0 hyk0]
  have hbern : 1 - p * γ ≤ (1 - γ) ^ p := by
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ -γ) hp1.le
  have h1γ_le_xk : 1 - γ ≤ x k := by
    simp only [γ, sub_sub_cancel]; exact mul_le_of_le_one_right hxk0 hyk1
  have hxk_pow : 1 - p * γ ≤ x k ^ p :=
    hbern.trans (Real.rpow_le_rpow (by linarith) h1γ_le_xk hp0.le)
  have hsum_ins := lp_sum_rpow_le_one hp0 x hx hx1 (insert k I)
  rw [Finset.sum_insert hkI] at hsum_ins
  calc ∑ i ∈ I, x i ^ p
      ≤ 1 - x k ^ p := by linarith
    _ ≤ p * γ := by linarith
    _ ≤ 2 * γ := by gcongr

private lemma coord_ne_k_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k)
    {i : ℤ} (hik : i ≠ k) :
    x i ≤ (2 * (1 - x k * y k)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hs := sum_off_k_rpow_le hp1 hp2 x y hx hy hx1 hy1 hmax {i} (by simpa [eq_comm] using hik)
  simp only [Finset.sum_singleton] at hs
  calc x i = (x i ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (hx i) hp0.ne').symm
    _ = (x i ^ p) ^ (1 / p) := by rw [one_div]
    _ ≤ (2 * (1 - x k * y k)) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (hx i) p) hs (one_div_nonneg.mpr hp0.le)

/-- **Lower bound on the domination factor.**
If a probability measure `μ` on `ℤ × ℤ` satisfies `μ.real {(i, j)} ≤ c * lam ^ |i - j| * x i * y j`
for all `i, j ∈ ℤ` with `0 ≤ lam ≤ 4 / 5` and unit nonnegative sequences
`x, y ∈ ℓ^p(ℤ)` (`1 < p < 2`), then `1 / 9 ≤ c`. -/
theorem diagonalConcentration_inv_nine_le {p c lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam0 : 0 ≤ lam) (hlam45 : lam ≤ 4 / 5)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    (hbd : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) :
    1 / 9 ≤ c := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp2_0 : 0 < p / 2 := by linarith
  have hp2_1 : p / 2 ≤ 1 := by linarith
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have hle0 : ∀ z : ℤ × ℤ, μ.real {z} ≤ 0 := fun ⟨i, j⟩ ↦
      (hbd i j).trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc_le (pow_nonneg hlam0 _)) (hx0 i)) (hy0 j))
    have h1 := hasSum_measureReal_singleton μ
    have hsum0 : ∑' z : ℤ × ℤ, μ.real {z} ≤ 0 :=
      h1.summable.tsum_le_of_sum_le fun s ↦ Finset.sum_nonpos fun z _ ↦ hle0 z
    rw [h1.tsum_eq] at hsum0
    linarith
  have hfin : ∀ F : Finset (ℤ × ℤ), ∑ z ∈ F, μ.real {z} ≤ c * 9 := by
    intro F
    classical
    let M : Finset ℤ := F.image fun z ↦ z.1 - z.2
    have hsum_F : ∑ z ∈ F, μ.real {z} ≤
        c * ∑ m ∈ M, lam ^ m.natAbs *
          ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) := by
      calc ∑ z ∈ F, μ.real {z}
          ≤ ∑ z ∈ F, c * lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            linarith [hbd z.1 z.2]
        _ ≤ ∑ z ∈ F, c * lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) ^ (p / 2) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            have hxy0 : 0 ≤ x z.1 * y z.2 := mul_nonneg (hx0 z.1) (hy0 z.2)
            have hxy1 : x z.1 * y z.2 ≤ 1 := (mul_le_mul
              (lp_coord_le_one hp0 x hx0 hx1 z.1) (lp_coord_le_one hp0 y hy0 hy1 z.2)
              (hy0 z.2) zero_le_one).trans_eq (mul_one 1)
            have hrpow := rpow_le_rpow_of_le_one hxy0 hxy1 hp2_0 hp2_1
            have hcoef : 0 ≤ c * lam ^ (z.1 - z.2).natAbs :=
              mul_nonneg hc_pos.le (pow_nonneg hlam0 _)
            exact mul_le_mul_of_nonneg_left hrpow hcoef
        _ = c * ∑ z ∈ F, lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) ^ (p / 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_; ring
        _ = c * ∑ m ∈ M, lam ^ m.natAbs *
              ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (t := M)
              (fun z hz ↦ Finset.mem_image_of_mem _ hz)]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [(Finset.mem_filter.mp hz).2]
    have hrow : ∀ m ∈ M, ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) ≤ 1 := by
      intro m _
      let I : Finset ℤ := (F.filter fun z ↦ z.1 - z.2 = m).image Prod.fst
      have heq_I : ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) =
          ∑ i ∈ I, (x i * y (i + (-m))) ^ (p / 2) :=
        Finset.sum_bij (fun z _ ↦ z.1) (fun z hz ↦ Finset.mem_image_of_mem _ hz)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2; ext <;> omega)
          (fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
          (fun z hz ↦ by
            have hz' := (Finset.mem_filter.mp hz).2
            have hzv : z.2 = z.1 + (-m) := by omega
            rw [hzv])
      rw [heq_I]
      have hBx : ∑ i ∈ I, x i ^ p ≤ 1 := lp_sum_rpow_le_one hp0 x hx0 hx1 I
      have hBy : ∑ i ∈ I, y (i + (-m)) ^ p ≤ 1 := by
        let J : Finset ℤ := I.image fun i ↦ i + (-m)
        have heq_J : ∑ i ∈ I, y (i + (-m)) ^ p = ∑ j ∈ J, y j ^ p :=
          Finset.sum_bij (fun i _ ↦ i + (-m)) (fun i hi ↦ Finset.mem_image_of_mem _ hi)
            (fun a _ b _ h ↦ by omega)
            (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [heq_J]; exact lp_sum_rpow_le_one hp0 y hy0 hy1 J
      calc ∑ i ∈ I, (x i * y (i + (-m))) ^ (p / 2)
          ≤ √1 * √1 := sum_finset_rpow_half_mul_le x y hx0 hy0 I (-m) hBx hBy
        _ = 1 := by norm_num
    calc ∑ z ∈ F, μ.real {z}
        ≤ c * ∑ m ∈ M, lam ^ m.natAbs *
            ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) := hsum_F
      _ ≤ c * ∑ m ∈ M, lam ^ m.natAbs * 1 := by gcongr with m hm; exact hrow m hm
      _ = c * ∑ m ∈ M, lam ^ m.natAbs := by simp
      _ ≤ c * 9 := by gcongr; exact sum_abs_geom_all_le hlam0 hlam45 M
  have htsum := (hasSum_measureReal_singleton μ).summable.tsum_le_of_sum_le hfin
  rw [(hasSum_measureReal_singleton μ).tsum_eq] at htsum
  linarith

private lemma sigma1_bound {p c lam γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1) (hlam0 : 0 < lam) (hlam45 : lam ≤ 4 / 5)
    (hγ0 : 0 < γ)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) :
    μ.real {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} ≤ 40 * lam * γ ^ (2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p_pos : 0 < 2 / p - 1 := by
    rw [sub_pos, lt_div_iff₀ hp0]; linarith
  have h2gamma_pos : 0 < 2 * γ := by linarith
  have hlam1 : lam < 1 := by linarith
  refine measureReal_le_of_finset_sum_le μ _ fun F hF ↦ ?_
  classical
  let M : Finset ℤ := F.image fun z ↦ z.1 - z.2
  have hM0 : (0 : ℤ) ∉ M := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hz, h0⟩
    exact (hF z hz).1 (by omega)
  have hF_bd : ∑ z ∈ F, μ.real {z} ≤
      (2 * γ) ^ (2 / p - 1) * ∑ m ∈ M, lam ^ m.natAbs *
        ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) := by
    calc ∑ z ∈ F, μ.real {z}
        ≤ ∑ z ∈ F, lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hxy : 0 ≤ lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2 :=
            mul_nonneg (mul_nonneg (pow_nonneg hlam0.le _) (hx0 z.1)) (hy0 z.2)
          calc μ.real {z} ≤ c * lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2 := hbd z.1 z.2
            _ = c * (lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2) := by ring
            _ ≤ 1 * (lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2) :=
                mul_le_mul_of_nonneg_right hc hxy
            _ = lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) := by ring
      _ ≤ ∑ z ∈ F, lam ^ (z.1 - z.2).natAbs *
            ((2 * γ) ^ (2 / p - 1) * (x z.1 * y z.2) ^ (p / 2)) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzk := hF z hz
          have hx_ne : x z.1 ≤ (2 * γ) ^ (1 / p) :=
            hγ_eq ▸ coord_ne_k_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax hzk.2.1
          have hy_ne : y z.2 ≤ (2 * γ) ^ (1 / p) := by
            have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
            exact hγ_yx ▸ coord_ne_k_le hp1 hp2 y x hy0 hx0 hy1 hx1
              (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) hzk.2.2
          have hxy0 : 0 ≤ x z.1 * y z.2 := mul_nonneg (hx0 z.1) (hy0 z.2)
          have hxy_le : x z.1 * y z.2 ≤ (2 * γ) ^ (2 / p) := by
            calc x z.1 * y z.2
                ≤ (2 * γ) ^ (1 / p) * (2 * γ) ^ (1 / p) :=
                  mul_le_mul hx_ne hy_ne (hy0 z.2) (Real.rpow_nonneg h2gamma_pos.le _)
              _ = (2 * γ) ^ (1 / p + 1 / p) := (Real.rpow_add h2gamma_pos _ _).symm
              _ = (2 * γ) ^ (2 / p) := by congr 1; ring
          have hsplit :
              x z.1 * y z.2 = (x z.1 * y z.2) ^ (1 - p / 2) * (x z.1 * y z.2) ^ (p / 2) := by
            rw [← Real.rpow_add' hxy0 (by norm_num : (1 - p / 2) + p / 2 ≠ 0)]; simp
          have hrpow1 : (x z.1 * y z.2) ^ (1 - p / 2) ≤ (2 * γ) ^ (2 / p - 1) := by
            calc (x z.1 * y z.2) ^ (1 - p / 2)
                ≤ ((2 * γ) ^ (2 / p)) ^ (1 - p / 2) :=
                  Real.rpow_le_rpow hxy0 hxy_le (by linarith)
              _ = (2 * γ) ^ (2 / p * (1 - p / 2)) :=
                  (Real.rpow_mul h2gamma_pos.le _ _).symm
              _ = (2 * γ) ^ (2 / p - 1) := by congr 1; field_simp [hp0.ne']
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam0.le _)
          conv_lhs => rw [hsplit]
          exact mul_le_mul_of_nonneg_right hrpow1 (Real.rpow_nonneg hxy0 _)
      _ = (2 * γ) ^ (2 / p - 1) *
            ∑ z ∈ F, lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) ^ (p / 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_; ring
      _ = (2 * γ) ^ (2 / p - 1) * ∑ m ∈ M, lam ^ m.natAbs *
            ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (t := M) (fun z hz ↦ Finset.mem_image_of_mem _ hz)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
  have hrow : ∀ m ∈ M, ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) ≤ 2 * γ := by
    intro m _
    let I : Finset ℤ := (F.filter fun z ↦ z.1 - z.2 = m).image Prod.fst
    have hkI : k ∉ I := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, hz, rfl⟩
      exact (hF z (Finset.mem_filter.mp hz).1).2.1 rfl
    have heq_I : ∑ z ∈ F with z.1 - z.2 = m, (x z.1 * y z.2) ^ (p / 2) =
        ∑ i ∈ I, (x i * y (i + (-m))) ^ (p / 2) := by
      refine Finset.sum_bij (fun z _ ↦ z.1)
        (fun z hz ↦ Finset.mem_image_of_mem _ hz)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          ext <;> omega)
        (fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
        (fun z hz ↦ by
          have hz' := (Finset.mem_filter.mp hz).2
          have : z.2 = z.1 + (-m) := by omega
          rw [this])
    rw [heq_I]
    have hBx : ∑ i ∈ I, x i ^ p ≤ 2 * γ :=
      hγ_eq ▸ sum_off_k_rpow_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax I hkI
    let J : Finset ℤ := I.image fun i ↦ i + (-m)
    have hkJ : k ∉ J := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hik⟩
      rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
      have hz' := (Finset.mem_filter.mp hz).2
      exact (hF z (Finset.mem_filter.mp hz).1).2.2 (by omega)
    have hBy : ∑ i ∈ I, y (i + (-m)) ^ p ≤ 2 * γ := by
      have heq_J : ∑ i ∈ I, y (i + (-m)) ^ p = ∑ j ∈ J, y j ^ p := by
        refine Finset.sum_bij (fun i _ ↦ i + (-m))
          (fun i hi ↦ Finset.mem_image_of_mem _ hi)
          (fun a _ b _ h ↦ by omega)
          (fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq_J]
      have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
      exact hγ_yx ▸ sum_off_k_rpow_le hp1 hp2 y x hy0 hx0 hy1 hx1
        (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) J hkJ
    calc ∑ i ∈ I, (x i * y (i + (-m))) ^ (p / 2)
        ≤ √(2 * γ) * √(2 * γ) := sum_finset_rpow_half_mul_le x y hx0 hy0 I (-m) hBx hBy
      _ = 2 * γ := Real.mul_self_sqrt h2gamma_pos.le
  have hgeom : ∑ m ∈ M, lam ^ m.natAbs ≤ 10 * lam := by
    have h1 := sum_abs_geom_nonzero_le hlam0.le hlam1 M hM0
    have hpos : 0 < 1 - lam := sub_pos.mpr hlam1
    refine h1.trans ?_
    rw [div_le_iff₀ hpos]
    nlinarith
  have h2pow : (2 : ℝ) ^ (2 / p) ≤ 4 := by
    calc (2 : ℝ) ^ (2 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_iff₀ hp0]; linarith)
      _ = 4 := by norm_num
  calc ∑ z ∈ F, μ.real {z}
      ≤ (2 * γ) ^ (2 / p - 1) * ∑ m ∈ M, lam ^ m.natAbs * (2 * γ) :=
        hF_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_left (hrow m hm) (pow_nonneg hlam0.le _))
          (Real.rpow_nonneg h2gamma_pos.le _))
    _ = (2 * γ) ^ (2 / p) * ∑ m ∈ M, lam ^ m.natAbs := by
        rw [← Finset.sum_mul, ← mul_assoc, mul_right_comm ((2 * γ) ^ (2 / p - 1)),
          ← Real.rpow_add_one h2gamma_pos.ne']
        congr 2; ring
    _ ≤ (2 * γ) ^ (2 / p) * (10 * lam) := by gcongr
    _ = 10 * ((2 : ℝ) ^ (2 / p)) * lam * γ ^ (2 / p) := by
        rw [Real.mul_rpow (by norm_num) hγ0.le]; ring
    _ ≤ 10 * 4 * lam * γ ^ (2 / p) := by gcongr
    _ = 40 * lam * γ ^ (2 / p) := by norm_num

private lemma sigma5_bound {p c γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1) (hγ0 : 0 < γ)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i : ℤ, μ.real {(i, i)} ≤ c * x i * y i) :
    μ.real {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k} ≤ 4 * γ ^ (2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2gamma_pos : 0 < 2 * γ := by linarith
  refine measureReal_le_of_finset_sum_le μ _ fun F hF ↦ ?_
  classical
  let I : Finset ℤ := F.image Prod.fst
  have hkI : k ∉ I := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hz, rfl⟩
    exact (hF z hz).2 rfl
  have heq_I : ∑ z ∈ F, x z.1 * y z.2 = ∑ i ∈ I, x i * y i := by
    refine Finset.sum_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_image_of_mem _ hz)
      (fun a ha b hb h ↦ by
        have ha1 := (hF a ha).1
        have hb1 := (hF b hb).1
        ext <;> omega)
      (fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩)
      (fun z hz ↦ by rw [(hF z hz).1])
  have hF_bd : ∑ z ∈ F, μ.real {z} ≤ ∑ z ∈ F, x z.1 * y z.2 := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz1 : z = (z.1, z.1) := Prod.ext rfl (hF z hz).1.symm
    calc μ.real {z} = μ.real {(z.1, z.1)} := by rw [← hz1]
      _ ≤ c * x z.1 * y z.1 := hbd z.1
      _ = c * (x z.1 * y z.1) := by ring
      _ ≤ 1 * (x z.1 * y z.1) := mul_le_mul_of_nonneg_right hc (mul_nonneg (hx0 z.1) (hy0 z.1))
      _ = x z.1 * y z.2 := by rw [one_mul, (hF z hz).1]
  have hBx : ∑ i ∈ I, x i ^ p ≤ 2 * γ :=
    hγ_eq ▸ sum_off_k_rpow_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax I hkI
  have hBy : ∑ i ∈ I, y (i + 0) ^ p ≤ 2 * γ := by
    have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
    simpa using hγ_yx ▸ sum_off_k_rpow_le hp1 hp2 y x hy0 hx0 hy1 hx1
      (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) I hkI
  have hI_bd : ∑ i ∈ I, x i * y i ≤ (2 * γ) ^ (2 / p - 1) * ∑ i ∈ I, (x i * y i) ^ (p / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≠ k := fun h ↦ hkI (h ▸ hi)
    have hx_ne : x i ≤ (2 * γ) ^ (1 / p) :=
      hγ_eq ▸ coord_ne_k_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax hik
    have hy_ne : y i ≤ (2 * γ) ^ (1 / p) := by
      have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
      exact hγ_yx ▸ coord_ne_k_le hp1 hp2 y x hy0 hx0 hy1 hx1
        (fun j ↦ by rw [mul_comm (y j), mul_comm (y k)]; exact hmax j) hik
    have hxy0 : 0 ≤ x i * y i := mul_nonneg (hx0 i) (hy0 i)
    have hxy_le : x i * y i ≤ (2 * γ) ^ (2 / p) := by
      calc x i * y i ≤ (2 * γ) ^ (1 / p) * (2 * γ) ^ (1 / p) :=
            mul_le_mul hx_ne hy_ne (hy0 i) (Real.rpow_nonneg h2gamma_pos.le _)
        _ = (2 * γ) ^ (2 / p) := by
            rw [← Real.rpow_add h2gamma_pos]; congr 1; ring
    have hsplit : x i * y i = (x i * y i) ^ (1 - p / 2) * (x i * y i) ^ (p / 2) := by
      rw [← Real.rpow_add' hxy0 (by norm_num : (1 - p / 2) + p / 2 ≠ 0)]; simp
    have hrpow1 : (x i * y i) ^ (1 - p / 2) ≤ (2 * γ) ^ (2 / p - 1) := by
      calc (x i * y i) ^ (1 - p / 2) ≤ ((2 * γ) ^ (2 / p)) ^ (1 - p / 2) :=
            Real.rpow_le_rpow hxy0 hxy_le (by linarith)
        _ = (2 * γ) ^ (2 / p - 1) := by
            rw [← Real.rpow_mul h2gamma_pos.le]; congr 1; field_simp [hp0.ne']
    conv_lhs => rw [hsplit]
    exact mul_le_mul_of_nonneg_right hrpow1 (Real.rpow_nonneg hxy0 _)
  have hcs : ∑ i ∈ I, (x i * y i) ^ (p / 2) ≤ 2 * γ := by
    simpa using (sum_finset_rpow_half_mul_le x y hx0 hy0 I 0 hBx hBy).trans_eq
      (Real.mul_self_sqrt h2gamma_pos.le)
  have h2pow : (2 : ℝ) ^ (2 / p) ≤ 4 := by
    calc (2 : ℝ) ^ (2 / p) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_iff₀ hp0]; linarith)
      _ = 4 := by norm_num
  calc ∑ z ∈ F, μ.real {z}
      ≤ ∑ z ∈ F, x z.1 * y z.2 := hF_bd
    _ = ∑ i ∈ I, x i * y i := heq_I
    _ ≤ (2 * γ) ^ (2 / p - 1) * ∑ i ∈ I, (x i * y i) ^ (p / 2) := hI_bd
    _ ≤ (2 * γ) ^ (2 / p - 1) * (2 * γ) := by gcongr
    _ = (2 * γ) ^ (2 / p) := by
        rw [← Real.rpow_add_one h2gamma_pos.ne']; congr 1; ring
    _ = (2 : ℝ) ^ (2 / p) * γ ^ (2 / p) := Real.mul_rpow (by norm_num) hγ0.le
    _ ≤ 4 * γ ^ (2 / p) := by gcongr

private lemma sigma2_bound {p c lam γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1) (hlam0 : 0 < lam) (hlam45 : lam ≤ 4 / 5) (hγ0 : 0 < γ)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) :
    μ.real {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ≤ 10 * lam ^ 2 * γ ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2gamma_pos : 0 < 2 * γ := by linarith
  refine measureReal_le_of_finset_sum_le μ _ fun F hF ↦ ?_
  classical
  let J : Finset ℤ := F.image Prod.snd
  have hkJ : k ∉ J := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hz, rfl⟩
    have h2 := (hF z hz).2
    simp at h2
  have hxk1 : x k ≤ 1 := lp_coord_le_one hp0 x hx0 hx1 k
  have hF_bd : ∑ z ∈ F, μ.real {z} ≤
      (25 / 16 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p - 1 / 2) *
        ∑ j ∈ J, (4 / 5 : ℝ) ^ (j - k).natAbs * y j ^ (p / 2) := by
    have hstep1 : ∑ z ∈ F, μ.real {z} ≤
        ∑ z ∈ F, (25 / 16 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p - 1 / 2) *
          ((4 / 5 : ℝ) ^ (z.2 - k).natAbs * y z.2 ^ (p / 2)) := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hzk := hF z hz
      have hjk : z.2 ≠ k := fun h ↦ by have h2 := hzk.2; simp [h] at h2
      have hlam_split : lam ^ (z.1 - z.2).natAbs ≤
          (25 / 16 : ℝ) * lam ^ 2 * (4 / 5 : ℝ) ^ (z.2 - k).natAbs := by
        have hnat_eq : (z.1 - z.2).natAbs = (z.2 - k).natAbs := by
          have hz1k : z.1 = k := hzk.1
          rw [hz1k]; omega
        rw [hnat_eq]
        have hbase : 5 * lam / 4 ≤ 1 := by linarith
        have heq : lam = (5 * lam / 4) * (4 / 5 : ℝ) := by ring
        calc lam ^ (z.2 - k).natAbs
            = (5 * lam / 4) ^ (z.2 - k).natAbs * (4 / 5 : ℝ) ^ (z.2 - k).natAbs := by
              rw [← mul_pow, ← heq]
          _ ≤ (5 * lam / 4) ^ 2 * (4 / 5 : ℝ) ^ (z.2 - k).natAbs :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by positivity) hbase hzk.2) (by positivity)
          _ = (25 / 16 : ℝ) * lam ^ 2 * (4 / 5 : ℝ) ^ (z.2 - k).natAbs := by ring
      have hy_ne : y z.2 ≤ (2 * γ) ^ (1 / p) := by
        have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
        exact hγ_yx ▸ coord_ne_k_le hp1 hp2 y x hy0 hx0 hy1 hx1
          (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) hjk
      have hy_split : y z.2 = y z.2 ^ (1 - p / 2) * y z.2 ^ (p / 2) := by
        rw [← Real.rpow_add' (hy0 z.2) (by norm_num : (1 - p / 2) + p / 2 ≠ 0)]; simp
      have hy_pow : y z.2 ^ (1 - p / 2) ≤ (2 * γ) ^ (1 / p - 1 / 2) := by
        calc y z.2 ^ (1 - p / 2) ≤ ((2 * γ) ^ (1 / p)) ^ (1 - p / 2) :=
              Real.rpow_le_rpow (hy0 z.2) hy_ne (by linarith)
          _ = (2 * γ) ^ (1 / p - 1 / 2) := by
              rw [← Real.rpow_mul h2gamma_pos.le]; congr 1; field_simp [hp0.ne']
      calc μ.real {z} ≤ c * lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2 := hbd z.1 z.2
        _ = c * x z.1 * (lam ^ (z.1 - z.2).natAbs * y z.2) := by ring
        _ ≤ 1 * (lam ^ (z.1 - z.2).natAbs * y z.2) := by
            have hprod0 : 0 ≤ lam ^ (z.1 - z.2).natAbs * y z.2 :=
              mul_nonneg (pow_nonneg hlam0.le _) (hy0 z.2)
            have hcx : c * x z.1 ≤ 1 := by
              have hxle1 : x z.1 ≤ 1 := by rw [hzk.1]; exact hxk1
              have hx_nonneg : 0 ≤ x z.1 := hx0 z.1
              nlinarith
            exact mul_le_mul_of_nonneg_right hcx hprod0
        _ = lam ^ (z.1 - z.2).natAbs * y z.2 := one_mul _
        _ ≤ ((25 / 16 : ℝ) * lam ^ 2 * (4 / 5 : ℝ) ^ (z.2 - k).natAbs) *
              ((2 * γ) ^ (1 / p - 1 / 2) * y z.2 ^ (p / 2)) := by
            refine mul_le_mul hlam_split ?_ (hy0 z.2) (by positivity)
            conv_lhs => rw [hy_split]
            exact mul_le_mul_of_nonneg_right hy_pow (Real.rpow_nonneg (hy0 z.2) _)
        _ = (25 / 16 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p - 1 / 2) *
              ((4 / 5 : ℝ) ^ (z.2 - k).natAbs * y z.2 ^ (p / 2)) := by ring
    refine hstep1.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun z _ ↦ z.2)
      (fun z hz ↦ Finset.mem_image_of_mem _ hz)
      (fun a ha b hb h ↦ by
        have ha1 := (hF a ha).1
        have hb1 := (hF b hb).1
        ext <;> omega)
      (fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
    (fun j ↦ (4 / 5 : ℝ) ^ (j - k).natAbs) (fun j ↦ y j ^ (p / 2))
  have hsq1 : ∑ j ∈ J, ((4 / 5 : ℝ) ^ (j - k).natAbs) ^ 2 ≤ 4 := by
    let M : Finset ℤ := J.image (· - k)
    have heqM : ∑ j ∈ J, ((4 / 5 : ℝ) ^ (j - k).natAbs) ^ 2 =
        ∑ m ∈ M, (16 / 25 : ℝ) ^ m.natAbs := by
      refine Finset.sum_bij (fun j _ ↦ j - k)
        (fun j hj ↦ Finset.mem_image_of_mem _ hj)
        (fun a _ b _ h ↦ by omega)
        (fun m hm ↦ by rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
        (fun j _ ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    rw [heqM]
    let N : Finset ℕ := M.image Int.natAbs
    have hM_fib : ∑ m ∈ M, (16 / 25 : ℝ) ^ m.natAbs ≤ ∑ n ∈ N, 2 * (16 / 25 : ℝ) ^ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := N) (fun m hm ↦ Finset.mem_image_of_mem _ hm)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hcard : (M.filter fun m ↦ m.natAbs = n).card ≤ 2 := by
        have hsub : M.filter (fun m ↦ m.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := fun m hm ↦ by
          have hm' := (Finset.mem_filter.mp hm).2
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq m with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      calc ∑ m ∈ M with m.natAbs = n, (16 / 25 : ℝ) ^ m.natAbs
          = ((M.filter fun m ↦ m.natAbs = n).card : ℝ) * (16 / 25 : ℝ) ^ n := by
            rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]]; simp
        _ ≤ 2 * (16 / 25 : ℝ) ^ n := by gcongr; exact_mod_cast hcard
    have hN2 : ∀ n ∈ N, 2 ≤ n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨z, hz, rfl⟩
      exact (hF z hz).2
    have hK : ∃ K : ℕ, N ⊆ Finset.Icc 2 K := by
      by_cases hNe : N.Nonempty
      · exact ⟨N.max' hNe, fun n hn ↦ Finset.mem_Icc.mpr ⟨hN2 n hn, N.le_max' n hn⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hNe
        exact ⟨1, by simp [hNe]⟩
    rcases hK with ⟨K, hNK⟩
    calc ∑ m ∈ M, (16 / 25 : ℝ) ^ m.natAbs
        ≤ 2 * ∑ n ∈ N, (16 / 25 : ℝ) ^ n := by simpa [Finset.mul_sum] using hM_fib
      _ ≤ 2 * ∑ n ∈ Finset.Icc 2 K, (16 / 25 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hNK fun _ _ _ ↦ by positivity) (by norm_num)
      _ ≤ 2 * ((16 / 25 : ℝ) ^ 2 / (1 - 16 / 25)) := by
          gcongr; exact sum_nat_Icc_pow_le (by positivity) (by norm_num) 2 K
      _ ≤ 4 := by norm_num
  have hsq2 : ∑ j ∈ J, (y j ^ (p / 2)) ^ 2 ≤ 2 * γ := by
    have hpow : ∀ j ∈ J, (y j ^ (p / 2)) ^ 2 = y j ^ p := fun j _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hy0 j)]; congr 1; ring
    rw [Finset.sum_congr rfl hpow]
    have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
    exact hγ_yx ▸ sum_off_k_rpow_le hp1 hp2 y x hy0 hx0 hy1 hx1
      (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) J hkJ
  have hsumJ_sq : (∑ j ∈ J, (4 / 5 : ℝ) ^ (j - k).natAbs * y j ^ (p / 2)) ^ 2 ≤
      (2 * √(2 * γ)) ^ 2 := by
    calc (∑ j ∈ J, (4 / 5 : ℝ) ^ (j - k).natAbs * y j ^ (p / 2)) ^ 2
        ≤ (∑ j ∈ J, ((4 / 5 : ℝ) ^ (j - k).natAbs) ^ 2) * ∑ j ∈ J, (y j ^ (p / 2)) ^ 2 := hcs
      _ ≤ 4 * (2 * γ) :=
          mul_le_mul hsq1 hsq2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
      _ = (2 * √(2 * γ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h2gamma_pos.le]; ring
  have hsumJ : ∑ j ∈ J, (4 / 5 : ℝ) ^ (j - k).natAbs * y j ^ (p / 2) ≤
      2 * (2 * γ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hsumJ_sq
    exact le_of_sq_le_sq hsumJ_sq (by positivity)
  have h2pow : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp0).mpr hp1.le)
      _ = 2 := by norm_num
  calc ∑ z ∈ F, μ.real {z}
      ≤ (25 / 16 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p - 1 / 2) *
          (2 * (2 * γ) ^ (1 / 2 : ℝ)) :=
        hF_bd.trans (mul_le_mul_of_nonneg_left hsumJ (by positivity))
    _ = (25 / 8 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p) := by
        rw [show (25 / 16 : ℝ) * lam ^ 2 * (2 * γ) ^ (1 / p - 1 / 2) * (2 * (2 * γ) ^ (1 / 2 : ℝ)) =
            (25 / 8 : ℝ) * lam ^ 2 * ((2 * γ) ^ (1 / p - 1 / 2) * (2 * γ) ^ (1 / 2 : ℝ)) by ring,
          ← Real.rpow_add h2gamma_pos]
        congr 2; ring
    _ = (25 / 8 : ℝ) * ((2 : ℝ) ^ (1 / p)) * lam ^ 2 * γ ^ (1 / p) := by
        rw [Real.mul_rpow (by norm_num) hγ0.le]; ring
    _ ≤ (25 / 8 : ℝ) * 2 * lam ^ 2 * γ ^ (1 / p) := by gcongr
    _ ≤ 10 * lam ^ 2 * γ ^ (1 / p) := by
        have hpos : 0 ≤ lam ^ 2 * γ ^ (1 / p) := by positivity
        nlinarith

private lemma sigma3_bound {p c lam γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1) (hlam0 : 0 < lam) (hlam45 : lam ≤ 4 / 5) (hγ0 : 0 < γ)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) :
    μ.real {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ≤ 10 * lam ^ 2 * γ ^ (1 / p) := by
  let swap : ℤ × ℤ ≃ᵐ ℤ × ℤ := MeasurableEquiv.prodComm
  let ν : Measure (ℤ × ℤ) := μ.map swap
  have hswap : ∀ w : ℤ × ℤ, swap w = (w.2, w.1) := fun _ ↦ rfl
  have hν_single : ∀ i j : ℤ, ν.real {(i, j)} = μ.real {(j, i)} := fun i j ↦ by
    have hpre : swap ⁻¹' {(i, j)} = {(j, i)} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, hswap, Prod.ext_iff]
      exact and_comm
    rw [measureReal_def, measureReal_def,
      Measure.map_apply swap.measurable (measurableSet_singleton _), hpre]
  have hν_bd : ∀ i j : ℤ, ν.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * y i * x j := fun i j ↦ by
    rw [hν_single i j, show (i - j).natAbs = (j - i).natAbs by omega]
    calc μ.real {(j, i)} ≤ c * lam ^ (j - i).natAbs * x j * y i := hbd j i
      _ = c * lam ^ (j - i).natAbs * y i * x j := by ring
  have hset : μ.real {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} =
      ν.real {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} := by
    have hpre : swap ⁻¹' {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} =
        {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} := by
      ext z; simp [hswap]
    rw [measureReal_def, measureReal_def, Measure.map_apply swap.measurable .of_discrete, hpre]
  rw [hset]
  exact sigma2_bound hp1 hp2 hc hlam0 hlam45 hγ0 ν y x hy0 hx0 hy1 hx1
    (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i)
    (by rw [hγ_eq, mul_comm]) hν_bd

private lemma sigma4_bound {p c lam γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1) (hlam0 : 0 ≤ lam) (hγ0 : 0 < γ)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) :
    μ.real {z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ≤ 8 * lam * γ ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hxk1 : x k ≤ 1 := lp_coord_le_one hp0 x hx0 hx1 k
  have hyk1 : y k ≤ 1 := lp_coord_le_one hp0 y hy0 hy1 k
  have h2pow : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp0).mpr hp1.le)
      _ = 2 := by norm_num
  have hsingle : ∀ z : ℤ × ℤ, (z.1 - k).natAbs + (z.2 - k).natAbs = 1 →
      μ.real {z} ≤ 2 * lam * γ ^ (1 / p) := by
    intro z hz
    have hnat : (z.1 - z.2).natAbs = 1 := by omega
    have hxy : x z.1 * y z.2 ≤ (2 * γ) ^ (1 / p) := by
      rcases (by omega : (z.1 = k ∧ z.2 ≠ k) ∨ (z.2 = k ∧ z.1 ≠ k)) with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · have hγ_yx : γ = 1 - y k * x k := by rw [hγ_eq, mul_comm]
        have hy2 := hγ_yx ▸ coord_ne_k_le hp1 hp2 y x hy0 hx0 hy1 hx1
          (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) h2
        calc x z.1 * y z.2 ≤ 1 * (2 * γ) ^ (1 / p) :=
              mul_le_mul (h1 ▸ hxk1) hy2 (hy0 z.2) zero_le_one
          _ = (2 * γ) ^ (1 / p) := one_mul _
      · have hx1' := hγ_eq ▸ coord_ne_k_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax h1
        calc x z.1 * y z.2 ≤ (2 * γ) ^ (1 / p) * 1 :=
              mul_le_mul hx1' (h2 ▸ hyk1) (hy0 z.2) (Real.rpow_nonneg (by linarith) _)
          _ = (2 * γ) ^ (1 / p) := mul_one _
    calc μ.real {z} ≤ c * lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2 := hbd z.1 z.2
      _ = c * (lam ^ 1 * (x z.1 * y z.2)) := by rw [hnat]; ring
      _ ≤ 1 * (lam * (2 * γ) ^ (1 / p)) := by
          have hr : lam ^ 1 * (x z.1 * y z.2) ≤ lam * (2 * γ) ^ (1 / p) := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_left hxy hlam0
          exact mul_le_mul hc hr (mul_nonneg (pow_nonneg hlam0 1) (mul_nonneg (hx0 z.1) (hy0 z.2)))
            zero_le_one
      _ = (2 : ℝ) ^ (1 / p) * lam * γ ^ (1 / p) := by
          rw [one_mul, Real.mul_rpow (by norm_num) hγ0.le]; ring
      _ ≤ 2 * lam * γ ^ (1 / p) := by gcongr
  refine measureReal_le_of_finset_sum_le μ _ fun F hF ↦ ?_
  have hF_sub : F ⊆ {(k, k + 1), (k, k - 1), (k + 1, k), (k - 1, k)} := fun ⟨z1, z2⟩ hz ↦ by
    have hzk : (z1 - k).natAbs + (z2 - k).natAbs = 1 := hF (z1, z2) hz
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
  have hcard : F.card ≤ 4 := (Finset.card_le_card hF_sub).trans <|
    (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1
  calc ∑ z ∈ F, μ.real {z}
      ≤ ∑ _z ∈ F, 2 * lam * γ ^ (1 / p) := Finset.sum_le_sum fun z hz ↦ hsingle z (hF z hz)
    _ = (F.card : ℝ) * (2 * lam * γ ^ (1 / p)) := by simp
    _ ≤ 4 * (2 * lam * γ ^ (1 / p)) := by gcongr; exact_mod_cast hcard
    _ = 8 * lam * γ ^ (1 / p) := by ring

private lemma diag_bound {p c γ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hc : c ≤ 1)
    (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
    (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1)
    {k : ℤ} (hmax : ∀ i : ℤ, x i * y i ≤ x k * y k) (hγ_eq : γ = 1 - x k * y k)
    (hbd : ∀ i : ℤ, μ.real {(i, i)} ≤ c * x i * y i) :
    μ.real {z : ℤ × ℤ | z.1 = z.2} ≤ 1 - (1 - p / 2) * γ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hγ1 : γ ≤ 1 := by rw [hγ_eq]; linarith [mul_nonneg (hx0 k) (hy0 k)]
  have h1γ_bound : (1 - γ) ^ (1 - p / 2) ≤ 1 - (1 - p / 2) * γ := by
    simpa [sub_eq_add_neg, mul_neg] using
      rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -γ)
        (by linarith : 0 ≤ 1 - p / 2) (by linarith : 1 - p / 2 ≤ 1)
  refine measureReal_le_of_finset_sum_le μ _ fun F hF ↦ ?_
  classical
  let I : Finset ℤ := F.image Prod.fst
  have heq_I : ∑ z ∈ F, x z.1 * y z.2 = ∑ i ∈ I, x i * y i := by
    refine Finset.sum_bij (fun z _ ↦ z.1)
      (fun z hz ↦ Finset.mem_image_of_mem _ hz)
      (fun a ha b hb h ↦ Prod.ext h ((hF a ha).symm.trans (h.trans (hF b hb))))
      (fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
      (fun z hz ↦ by rw [hF z hz])
  have hF_bd : ∑ z ∈ F, μ.real {z} ≤ ∑ z ∈ F, x z.1 * y z.2 := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz1 : z = (z.1, z.1) := Prod.ext rfl (hF z hz).symm
    calc μ.real {z} = μ.real {(z.1, z.1)} := by rw [← hz1]
      _ ≤ c * x z.1 * y z.1 := hbd z.1
      _ = c * (x z.1 * y z.1) := by ring
      _ ≤ 1 * (x z.1 * y z.1) := mul_le_mul_of_nonneg_right hc (mul_nonneg (hx0 z.1) (hy0 z.1))
      _ = x z.1 * y z.2 := by rw [one_mul, hF z hz]
  have hI_bd : ∑ i ∈ I, x i * y i ≤ (1 - γ) ^ (1 - p / 2) * ∑ i ∈ I, (x i * y i) ^ (p / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxy0 : 0 ≤ x i * y i := mul_nonneg (hx0 i) (hy0 i)
    have hxy_le : x i * y i ≤ 1 - γ := by rw [hγ_eq, sub_sub_cancel]; exact hmax i
    have hsplit : x i * y i = (x i * y i) ^ (1 - p / 2) * (x i * y i) ^ (p / 2) := by
      rw [← Real.rpow_add' hxy0 (by norm_num : (1 - p / 2) + p / 2 ≠ 0)]; simp
    have hrpow : (x i * y i) ^ (1 - p / 2) ≤ (1 - γ) ^ (1 - p / 2) :=
      Real.rpow_le_rpow hxy0 hxy_le (by linarith)
    conv_lhs => rw [hsplit]
    exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hxy0 _)
  have hBx : ∑ i ∈ I, x i ^ p ≤ 1 := lp_sum_rpow_le_one hp0 x hx0 hx1 I
  have hBy : ∑ i ∈ I, y (i + 0) ^ p ≤ 1 := by
    simpa using lp_sum_rpow_le_one hp0 y hy0 hy1 I
  have hcs : ∑ i ∈ I, (x i * y i) ^ (p / 2) ≤ 1 := by
    simpa using (sum_finset_rpow_half_mul_le x y hx0 hy0 I 0 hBx hBy).trans_eq (by norm_num)
  calc ∑ z ∈ F, μ.real {z}
      ≤ ∑ i ∈ I, x i * y i := hF_bd.trans_eq heq_I
    _ ≤ (1 - γ) ^ (1 - p / 2) * ∑ i ∈ I, (x i * y i) ^ (p / 2) := hI_bd
    _ ≤ (1 - γ) ^ (1 - p / 2) * 1 :=
        mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg (by linarith) _)
    _ = (1 - γ) ^ (1 - p / 2) := mul_one _
    _ ≤ 1 - (1 - p / 2) * γ := h1γ_bound

/-- **Diagonal concentration of `ℓ^p`-dominated probability measures on `ℤ × ℤ`.**
For every `p ∈ (1, 2)`, there is a constant `C > 0` depending only on `p` such that if
`μ` is a probability measure on `ℤ × ℤ` satisfying `μ.real {(i, j)} ≤ c * lam ^ |i - j| * x i * y j`
with `c ≤ 1`, `0 ≤ lam ≤ 4 / 5`, and unit nonnegative `x, y ∈ ℓ^p(ℤ, ℝ)`, then there exists
`k : ℤ` (which may be taken `0` or in the intersection of the positive supports of `x` and `y`)
such that
\[
  \mu\{(i, j) : |i - k| + |j - k| \ge 2\} \le C \lambda^{\min(2/(p-1),\, 2 + 1/(p-1))}.
\] -/
theorem diagonalConcentration_of_isProbabilityMeasure {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C > 0, ∀ {c lam : ℝ} (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
      (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → ‖x‖ = 1 → ‖y‖ = 1 →
      (∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ≤
          C * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let K : ℝ := (68 / (1 - p / 2)) ^ (p / (p - 1))
  let C : ℝ := 44 * K ^ (2 / p) + 20 * K ^ (1 / p) + 1
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by positivity [show 0 < 1 - p / 2 by linarith]) _
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun {c lam} μ _ x y hc hlam0 hlam45 hx0 hy0 hx1 hy1 hbd ↦ ?_⟩
  rcases exists_max_diag_prod hp0 x y hx0 hy0 with ⟨k, hk_supp, hmax⟩
  refine ⟨k, hk_supp, ?_⟩
  set γ : ℝ := 1 - x k * y k
  have hxk1 : x k ≤ 1 := lp_coord_le_one hp0 x hx0 hx1 k
  have hyk1 : y k ≤ 1 := lp_coord_le_one hp0 y hy0 hy1 k
  have hγ0 : 0 ≤ γ := by
    have hxy1 : x k * y k ≤ 1 := (mul_le_mul hxk1 hyk1 (hy0 k) zero_le_one).trans_eq (mul_one 1)
    exact sub_nonneg.mpr hxy1
  have hγ1 : γ ≤ 1 := by simp only [γ]; linarith [mul_nonneg (hx0 k) (hy0 k)]
  have hzero_case : γ = 0 →
      μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ≤
        C * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
    intro hγz
    have hfar0 : ∀ F : Finset (ℤ × ℤ),
        (∀ z ∈ F, 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs) → ∑ z ∈ F, μ.real {z} ≤ 0 := by
      intro F hF
      refine Finset.sum_nonpos fun z hz ↦ ?_
      have hne : z.1 ≠ k ∨ z.2 ≠ k := by have h := hF z hz; omega
      have hxy0 : x z.1 * y z.2 = 0 := by
        rcases hne with h1 | h2
        · have hxle := coord_ne_k_le hp1 hp2 x y hx0 hy0 hx1 hy1 hmax h1
          rw [← show γ = 1 - x k * y k from rfl, hγz, mul_zero,
            Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hxle
          simp [le_antisymm hxle (hx0 z.1)]
        · have hyle := coord_ne_k_le hp1 hp2 y x hy0 hx0 hy1 hx1
            (fun i ↦ by rw [mul_comm (y i), mul_comm (y k)]; exact hmax i) h2
          rw [mul_comm (y k), ← show γ = 1 - x k * y k from rfl, hγz, mul_zero,
            Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hyle
          simp [le_antisymm hyle (hy0 z.2)]
      calc μ.real {z} ≤ c * lam ^ (z.1 - z.2).natAbs * x z.1 * y z.2 := hbd z.1 z.2
        _ = c * lam ^ (z.1 - z.2).natAbs * (x z.1 * y z.2) := by ring
        _ = 0 := by simp [hxy0]
    exact (measureReal_le_of_finset_sum_le μ _ hfar0).trans
      (mul_nonneg hC0.le (Real.rpow_nonneg hlam0 _))
  by_cases hlam_eq : lam = 0
  · subst hlam_eq
    have hoff0 : ∀ F : Finset (ℤ × ℤ), (∀ z ∈ F, z.1 ≠ z.2) → ∑ z ∈ F, μ.real {z} ≤ 0 := by
      intro F hF
      refine Finset.sum_nonpos fun z hz ↦ ?_
      have hne : (z.1 - z.2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hF z hz))
      calc μ.real {z} ≤ c * (0 : ℝ) ^ (z.1 - z.2).natAbs * x z.1 * y z.2 := hbd z.1 z.2
        _ = 0 := by simp [zero_pow hne]
    have hoff_real : μ.real {z : ℤ × ℤ | z.1 ≠ z.2} ≤ 0 :=
      measureReal_le_of_finset_sum_le μ _ hoff0
    have hdiag_real : μ.real {z : ℤ × ℤ | z.1 = z.2} ≤ 1 - (1 - p / 2) * γ :=
      diag_bound hp1 hp2 hc μ x y hx0 hy0 hx1 hy1 hmax rfl fun i ↦ by simpa using hbd i i
    have huniv : Set.univ ⊆ {z : ℤ × ℤ | z.1 = z.2} ∪ {z : ℤ × ℤ | z.1 ≠ z.2} := by
      intro z _; by_cases h : z.1 = z.2 <;> simp [h]
    have hsum1 : (1 : ℝ) ≤ μ.real {z : ℤ × ℤ | z.1 = z.2} + μ.real {z : ℤ × ℤ | z.1 ≠ z.2} :=
      calc (1 : ℝ) = μ.real Set.univ := by simp
        _ ≤ μ.real ({z : ℤ × ℤ | z.1 = z.2} ∪ {z : ℤ × ℤ | z.1 ≠ z.2}) := measureReal_mono huniv
        _ ≤ μ.real {z : ℤ × ℤ | z.1 = z.2} + μ.real {z : ℤ × ℤ | z.1 ≠ z.2} :=
            measureReal_union_le _ _
    have hγ_le0 : (1 - p / 2) * γ ≤ 0 := by
      change (1 - p / 2) * (1 - x k * y k) ≤ 0
      linarith
    have hpos : 0 < 1 - p / 2 := by linarith
    have hγz : γ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hγ_le0 hpos) hγ0
    exact hzero_case hγz
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_eq)
    by_cases hγz : γ = 0
    · exact hzero_case hγz
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
      have hs1 := sigma1_bound hp1 hp2 hc hlam_pos hlam45 hγ_pos μ x y hx0 hy0 hx1 hy1 hmax
        rfl hbd
      have hs2 := sigma2_bound hp1 hp2 hc hlam_pos hlam45 hγ_pos μ x y hx0 hy0 hx1 hy1 hmax
        rfl hbd
      have hs3 := sigma3_bound hp1 hp2 hc hlam_pos hlam45 hγ_pos μ x y hx0 hy0 hx1 hy1 hmax
        rfl hbd
      have hs4 := sigma4_bound hp1 hp2 hc hlam0 hγ_pos μ x y hx0 hy0 hx1 hy1 hmax rfl hbd
      have hs5 := sigma5_bound hp1 hp2 hc hγ_pos μ x y hx0 hy0 hx1 hy1 hmax rfl fun i ↦ by
        simpa using hbd i i
      have hsdiag := diag_bound hp1 hp2 hc μ x y hx0 hy0 hx1 hy1 hmax rfl fun i ↦ by
        simpa using hbd i i
      have huniv : Set.univ ⊆
          {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} ∪
          ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
          ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
          ({z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ∪
          {z : ℤ × ℤ | z.1 = z.2}))) := by
        intro z _
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        by_cases h12 : z.1 = z.2
        · exact Or.inr (Or.inr (Or.inr (Or.inr h12)))
        · by_cases h1k : z.1 = k
          · by_cases h2 : (z.2 - k).natAbs = 1
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
            · exact Or.inr (Or.inl ⟨h1k, by omega⟩)
          · by_cases h2k : z.2 = k
            · by_cases h1 : (z.1 - k).natAbs = 1
              · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
              · exact Or.inr (Or.inr (Or.inl ⟨h2k, by omega⟩))
            · exact Or.inl ⟨h12, h1k, h2k⟩
      have huniv_bd : (1 : ℝ) ≤
          μ.real {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} +
          μ.real {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} +
          μ.real {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} +
          μ.real {z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} +
          μ.real {z : ℤ × ℤ | z.1 = z.2} := by
        calc (1 : ℝ) = μ.real Set.univ := by simp
          _ ≤ μ.real ({z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} ∪
              ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              ({z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ∪
              {z : ℤ × ℤ | z.1 = z.2})))) := measureReal_mono huniv
          _ ≤ _ := by
            have u1 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k}
              ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              ({z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ∪
              {z : ℤ × ℤ | z.1 = z.2})))
            have u2 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs}
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              ({z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ∪
              {z : ℤ × ℤ | z.1 = z.2}))
            have u3 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs}
              ({z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1} ∪
              {z : ℤ × ℤ | z.1 = z.2})
            have u4 := measureReal_union_le (μ := μ)
              {z : ℤ × ℤ | (z.1 - k).natAbs + (z.2 - k).natAbs = 1}
              {z : ℤ × ℤ | z.1 = z.2}
            linarith
      have hγ_21 : γ ^ (2 / p) ≤ γ ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ1 (by gcongr; norm_num)
      have hlam_21 : lam ^ 2 ≤ lam := by nlinarith
      have hmain_ineq : (1 - p / 2) * γ ≤ 68 * lam * γ ^ (1 / p) := by
        calc (1 - p / 2) * γ ≤ 40 * lam * γ ^ (2 / p) + 10 * lam ^ 2 * γ ^ (1 / p) +
              10 * lam ^ 2 * γ ^ (1 / p) + 8 * lam * γ ^ (1 / p) := by linarith
          _ ≤ 40 * lam * γ ^ (1 / p) + 10 * lam * γ ^ (1 / p) +
              10 * lam * γ ^ (1 / p) + 8 * lam * γ ^ (1 / p) := by
              have h1 : 0 ≤ γ ^ (1 / p) := Real.rpow_nonneg hγ_pos.le _
              gcongr
          _ = 68 * lam * γ ^ (1 / p) := by ring
      have hγ_rpow : γ ^ (1 - 1 / p) ≤ (68 / (1 - p / 2)) * lam := by
        have hpos : 0 < 1 - p / 2 := by linarith
        have hγpow_pos : 0 < γ ^ (1 / p) := Real.rpow_pos_of_pos hγ_pos _
        have hsplit : γ = γ ^ (1 - 1 / p) * γ ^ (1 / p) := by
          rw [← Real.rpow_add hγ_pos]; simp
        conv at hmain_ineq => lhs; rw [hsplit]
        have hmul : (1 - p / 2) * γ ^ (1 - 1 / p) ≤ 68 * lam :=
          le_of_mul_le_mul_right (by linarith [hmain_ineq]) hγpow_pos
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith
      have hγ_up : γ ≤ K * lam ^ (p / (p - 1)) := by
        have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
        have hexp : 0 < p / (p - 1) := div_pos hp0 hp1_pos
        calc γ = (γ ^ (1 - 1 / p)) ^ (p / (p - 1)) := by
              rw [← Real.rpow_mul hγ_pos.le]
              have hexp_one : (1 - 1 / p) * (p / (p - 1)) = 1 := by
                field_simp [hp0.ne', hp1_pos.ne']
              rw [hexp_one, Real.rpow_one]
          _ ≤ ((68 / (1 - p / 2)) * lam) ^ (p / (p - 1)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hγ_pos.le _) hγ_rpow hexp.le
          _ = K * lam ^ (p / (p - 1)) :=
              Real.mul_rpow (by positivity [show 0 < 1 - p / 2 by linarith]) hlam_pos.le
      have hγ2p : γ ^ (2 / p) ≤ K ^ (2 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
        calc γ ^ (2 / p) ≤ (K * lam ^ (p / (p - 1))) ^ (2 / p) :=
              Real.rpow_le_rpow hγ_pos.le hγ_up (by positivity)
          _ = K ^ (2 / p) * (lam ^ (p / (p - 1))) ^ (2 / p) :=
              Real.mul_rpow hK0.le (Real.rpow_nonneg hlam_pos.le _)
          _ = K ^ (2 / p) * lam ^ (2 / (p - 1)) := by
              rw [← Real.rpow_mul hlam_pos.le]
              congr 2; field_simp [hp0.ne', sub_ne_zero.mpr hp1.ne']
          _ ≤ K ^ (2 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hlam_pos (by linarith) (min_le_left _ _))
                (by positivity)
      have hlamγ1p : lam ^ 2 * γ ^ (1 / p) ≤
          K ^ (1 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
        calc lam ^ 2 * γ ^ (1 / p) ≤ lam ^ 2 * (K * lam ^ (p / (p - 1))) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hγ_pos.le hγ_up (by positivity)) (sq_nonneg _)
          _ = K ^ (1 / p) * (lam ^ (2 : ℝ) * lam ^ (1 / (p - 1))) := by
              rw [Real.mul_rpow hK0.le (Real.rpow_nonneg hlam_pos.le _),
                ← Real.rpow_mul hlam_pos.le, Real.rpow_two]
              have hprod_exp : p / (p - 1) * (1 / p) = 1 / (p - 1) := by
                field_simp [hp0.ne', sub_ne_zero.mpr hp1.ne']
              rw [hprod_exp]; ring
          _ = K ^ (1 / p) * lam ^ (2 + 1 / (p - 1)) := by rw [← Real.rpow_add hlam_pos]
          _ ≤ K ^ (1 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hlam_pos (by linarith) (min_le_right _ _))
                (by positivity)
      have hfar_sub : {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ⊆
          {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} ∪
          ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
          ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
          {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k})) := by
        intro z hz
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
        by_cases h1k : z.1 = k
        · exact Or.inr (Or.inl ⟨h1k, by omega⟩)
        · by_cases h2k : z.2 = k
          · exact Or.inr (Or.inr (Or.inl ⟨h2k, by omega⟩))
          · by_cases h12 : z.1 = z.2
            · exact Or.inr (Or.inr (Or.inr ⟨h12, h1k⟩))
            · exact Or.inl ⟨h12, h1k, h2k⟩
      calc μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs}
          ≤ μ.real ({z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} ∪
              ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k}))) := measureReal_mono hfar_sub
        _ ≤ μ.real {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k} +
              μ.real {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} +
              μ.real {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} +
              μ.real {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k} := by
            have h1 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.1 ≠ z.2 ∧ z.1 ≠ k ∧ z.2 ≠ k}
              ({z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs} ∪
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k}))
            have h2 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.1 = k ∧ 2 ≤ (z.2 - k).natAbs}
              ({z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs} ∪
              {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k})
            have h3 := measureReal_union_le (μ := μ) {z : ℤ × ℤ | z.2 = k ∧ 2 ≤ (z.1 - k).natAbs}
              {z : ℤ × ℤ | z.1 = z.2 ∧ z.1 ≠ k}
            linarith
        _ ≤ 40 * lam * γ ^ (2 / p) + 10 * lam ^ 2 * γ ^ (1 / p) +
              10 * lam ^ 2 * γ ^ (1 / p) + 4 * γ ^ (2 / p) := by linarith
        _ ≤ 40 * 1 * γ ^ (2 / p) + 20 * (lam ^ 2 * γ ^ (1 / p)) + 4 * γ ^ (2 / p) := by
            have h40 : lam * γ ^ (2 / p) ≤ 1 * γ ^ (2 / p) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hγ_pos.le _)
            linarith
        _ = 44 * γ ^ (2 / p) + 20 * (lam ^ 2 * γ ^ (1 / p)) := by ring
        _ ≤ 44 * (K ^ (2 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1))) +
              20 * (K ^ (1 / p) * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1))) := by gcongr
        _ ≤ C * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
            have hpow0 : 0 ≤ lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) :=
              Real.rpow_nonneg hlam_pos.le _
            simp only [C]; nlinarith

/-- Specialization of `SequenceSpace.diagonalConcentration_of_isProbabilityMeasure` to
`3 / 2 ≤ p < 2`, where `min (2 / (p - 1)) (2 + 1 / (p - 1)) = 2 / (p - 1)`. -/
theorem diagonalConcentration_of_three_halves_le {p : ℝ} (hp32 : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∃ C > 0, ∀ {c lam : ℝ} (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
      (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p)),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → ‖x‖ = 1 → ‖y‖ = 1 →
      (∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ≤
          C * lam ^ (2 / (p - 1)) := by
  have hp1 : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have h1le : 1 / (p - 1) ≤ 2 := (div_le_iff₀ hp1_pos).mpr (by linarith)
  have h2eq : 2 / (p - 1) = 1 / (p - 1) + 1 / (p - 1) := by ring
  have hmin : min (2 / (p - 1)) (2 + 1 / (p - 1)) = 2 / (p - 1) :=
    min_eq_left (by linarith [h2eq, h1le])
  simpa only [hmin] using diagonalConcentration_of_isProbabilityMeasure hp1 hp2

section FinsetBridge

/-- Discrete probability measure on `ℤ × ℤ` associated to a finitely supported nonnegative weight
function `w` summing to `1` over `S`. -/
noncomputable def weightedProductMeasure (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    Measure (ℤ × ℤ) :=
  ∑ z ∈ S, ENNReal.ofReal (w z) • Measure.dirac z

/-- Unfolding identity for `SequenceSpace.weightedProductMeasure`. -/
lemma weightedProductMeasure_def (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    weightedProductMeasure S w = ∑ z ∈ S, ENNReal.ofReal (w z) • Measure.dirac z := rfl

/-- If `w` is nonnegative on `S` and sums to `1` over `S`, then
`SequenceSpace.weightedProductMeasure S w` is a probability measure on `ℤ × ℤ`. -/
lemma isProbabilityMeasure_weightedProductMeasure {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw0 : ∀ z ∈ S, 0 ≤ w z) (hw1 : ∑ z ∈ S, w z = 1) :
    IsProbabilityMeasure (weightedProductMeasure S w) := by
  refine ⟨?_⟩
  rw [weightedProductMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

/-- Real singleton mass of `SequenceSpace.weightedProductMeasure S w` equals `w z` on `S` and `0`
outside `S`. -/
lemma measureReal_weightedProductMeasure_singleton {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw0 : ∀ z ∈ S, 0 ≤ w z) (z : ℤ × ℤ) :
    (weightedProductMeasure S w).real {z} = if z ∈ S then w z else 0 := by
  classical
  rw [weightedProductMeasure_def, measureReal_def, sum_apply]
  have hterm : ∀ u ∈ S,
      (ENNReal.ofReal (w u) • Measure.dirac u) ({z} : Set (ℤ × ℤ)) =
        if u = z then ENNReal.ofReal (w z) else 0 := fun u _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' u (measurableSet_singleton z),
      Set.indicator_apply]
    by_cases huz : u = z
    · subst huz; simp
    · simp [Set.mem_singleton_iff, huz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hzS
  · exact ENNReal.toReal_ofReal (hw0 z hzS)
  · simp

/-- Real measure of a subset `T ⊆ ℤ × ℤ` under `SequenceSpace.weightedProductMeasure S w` equals
the finite sum of `w` over `S ∩ T`. -/
lemma measureReal_weightedProductMeasure_set {S : Finset (ℤ × ℤ)} {w : ℤ × ℤ → ℝ}
    (hw0 : ∀ z ∈ S, 0 ≤ w z) (T : Set (ℤ × ℤ)) [DecidablePred (· ∈ T)] :
    (weightedProductMeasure S w).real T = ∑ z ∈ S with z ∈ T, w z := by
  classical
  rw [weightedProductMeasure_def, measureReal_def, sum_apply]
  have hterm : ∀ u ∈ S,
      (ENNReal.ofReal (w u) • Measure.dirac u) T = if u ∈ T then ENNReal.ofReal (w u) else 0 :=
    fun u _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' u .of_discrete, Set.indicator_apply]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg fun u hu ↦ hw0 u (Finset.mem_filter.mp hu).1]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun u hu ↦ hw0 u (Finset.mem_filter.mp hu).1)

/-- Finitely-supported specialization of
`SequenceSpace.diagonalConcentration_of_isProbabilityMeasure` for nonnegative weights `w` on
`S : Finset (ℤ × ℤ)` and finitely supported sequences `x, y : ℤ → ℝ`. -/
theorem diagonalConcentration_finset {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C > 0, ∀ {c lam : ℝ} (S : Finset (ℤ × ℤ)) (sx sy : Finset ℤ)
      (w : ℤ × ℤ → ℝ) (x y : ℤ → ℝ),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ z ∈ S, 0 ≤ w z) → ∑ z ∈ S, w z = 1 →
      (∀ i, 0 ≤ x i) → (∀ i ∉ sx, x i = 0) → ∑ i ∈ sx, x i ^ p = 1 →
      (∀ j, 0 ≤ y j) → (∀ j ∉ sy, y j = 0) → ∑ j ∈ sy, y j ^ p = 1 →
      (∀ i j : ℤ, (if (i, j) ∈ S then w (i, j) else 0) ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        ∑ z ∈ S with 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs, w z ≤
          C * lam ^ min (2 / (p - 1)) (2 + 1 / (p - 1)) := by
  rcases diagonalConcentration_of_isProbabilityMeasure hp1 hp2 with ⟨C, hC0, hmain⟩
  refine ⟨C, hC0, fun {c lam} S sx sy w x y hc hlam0 hlam45 hw0 hw1
      hx0 hxs hx1 hy0 hys hy1 hbd ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmem_x : Memℓp x (ENNReal.ofReal p) := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := sx) fun i hi ↦ ?_)
    rw [p_real_toReal hp0, hxs i hi, norm_zero, Real.zero_rpow hp0.ne']
  have hmem_y : Memℓp y (ENNReal.ofReal p) := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := sy) fun j hj ↦ ?_)
    rw [p_real_toReal hp0, hys j hj, norm_zero, Real.zero_rpow hp0.ne']
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  let xl : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨x, hmem_x⟩
  let yl : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨y, hmem_y⟩
  have hxl_norm : ‖xl‖ = 1 := by
    have hhas : HasSum (fun i ↦ xl i ^ p) 1 := by
      rw [← hx1]
      exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        dsimp [xl]; rw [hxs i hi, Real.zero_rpow hp0.ne']
    have hpow : ‖xl‖ ^ p = 1 := (lp_norm_rpow_eq_tsum hp0 xl hx0).unique hhas
    calc ‖xl‖ = (‖xl‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg xl) hp0.ne').symm
      _ = 1 := by rw [hpow, Real.one_rpow]
  have hyl_norm : ‖yl‖ = 1 := by
    have hhas : HasSum (fun j ↦ yl j ^ p) 1 := by
      rw [← hy1]
      exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        dsimp [yl]; rw [hys j hj, Real.zero_rpow hp0.ne']
    have hpow : ‖yl‖ ^ p = 1 := (lp_norm_rpow_eq_tsum hp0 yl hy0).unique hhas
    calc ‖yl‖ = (‖yl‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg yl) hp0.ne').symm
      _ = 1 := by rw [hpow, Real.one_rpow]
  let μ := weightedProductMeasure S w
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_weightedProductMeasure hw0 hw1
  have hbd' : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * xl i * yl j := fun i j ↦ by
    rw [measureReal_weightedProductMeasure_singleton hw0]; exact hbd i j
  rcases hmain μ xl yl hc hlam0 hlam45 hx0 hy0 hxl_norm hyl_norm hbd' with ⟨k, hk_supp, hconc⟩
  refine ⟨k, hk_supp, ?_⟩
  classical
  have hmeas := measureReal_weightedProductMeasure_set hw0
    {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs}
  simp only [Set.mem_ofPred_eq] at hmeas
  rwa [← hmeas]

end FinsetBridge

section Witnesses

/-- Positive witness on a diagonal Dirac measure at `(0, 0)` with `c = 1` and `lam = 1 / 2`. -/
theorem diagonalConcentration_dirac_witness :
    let p : ℝ := 3 / 2
    let μ : Measure (ℤ × ℤ) := Measure.dirac (0, 0)
    let x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := lp.single (ENNReal.ofReal p) 0 1
    IsProbabilityMeasure μ ∧
      (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1 ∧
      (∀ i j : ℤ, μ.real {(i, j)} ≤ 1 * (1 / 2 : ℝ) ^ (i - j).natAbs * x i * x j) ∧
      μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - 0).natAbs + (z.2 - 0).natAbs} = 0 := by
  intro p μ x
  refine ⟨inferInstance, fun i ↦ ?_, ?_, fun i j ↦ ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi; simp [x]
    · simp [x, hi]
  · simp [x, lp.norm_single (by norm_num [p] : (0 : ℝ≥0∞) < ENNReal.ofReal p)]
  · by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp [μ, x, measureReal_def]
    · subst hi; simp [μ, x, measureReal_def, Ne.symm hj]
    · subst hj; simp [μ, x, measureReal_def, Ne.symm hi]
    · simp [μ, x, measureReal_def, Ne.symm hi, Ne.symm hj]
  · simp [μ, measureReal_def, Measure.dirac_apply' _ .of_discrete]

/-- Sharpness witness for the hypothesis `c ≤ 1`: when `c = 2`
and `lam = 0`, two equal mass atoms at `(0, 0)` and `(1, 1)` satisfy every remaining hypothesis yet
retain mass `1 / 2` outside `|i - k| + |j - k| ≤ 1` for every `k : ℤ`. -/
theorem diagonalConcentration_c_gt_one_counterexample :
    ∃ (μ : Measure (ℤ × ℤ)) (x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal (3 / 2))) (c : ℝ),
      IsProbabilityMeasure μ ∧ 1 < c ∧
      (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1 ∧
      (∀ i j : ℤ, μ.real {(i, j)} ≤ c * (0 : ℝ) ^ (i - j).natAbs * x i * x j) ∧
      ∀ k : ℤ, 1 / 2 ≤ μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} := by
  let p : ℝ := 3 / 2
  let a : ℝ := (2 : ℝ) ^ (-(1 / p))
  have hp0 : 0 < p := by norm_num [p]
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num [p])⟩
  let xf : ℤ → ℝ := fun i ↦ if i = 0 ∨ i = 1 then a else 0
  have hmem : Memℓp xf (ENNReal.ofReal p) := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := {0, 1}) fun i hi ↦ ?_)
    rw [p_real_toReal hp0]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [xf, hi.1, hi.2, Real.zero_rpow hp0.ne']
  let x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨xf, hmem⟩
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by dsimp [x, xf]; split_ifs <;> positivity
  have hx1 : ‖x‖ = 1 := by
    have ha_pow : a ^ p = 1 / 2 := by
      dsimp [a, p]; rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hsum : ∑ i ∈ ({0, 1} : Finset ℤ), x i ^ p = 1 := by
      simp [x, xf, ha_pow]; norm_num
    have hhas : HasSum (fun i ↦ x i ^ p) 1 := by
      rw [← hsum]
      exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        dsimp [x, xf]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Real.zero_rpow hp0.ne']
    have hnormp : ‖x‖ ^ p = 1 := (lp_norm_rpow_eq_tsum hp0 x hx0).unique hhas
    calc ‖x‖ = (‖x‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg x) hp0.ne').symm
      _ = 1 := by rw [hnormp, Real.one_rpow]
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 1)}
  let w : ℤ × ℤ → ℝ := fun _ ↦ 1 / 2
  let μ := weightedProductMeasure S w
  have hw0 : ∀ z ∈ S, 0 ≤ w z := fun _ _ ↦ by norm_num [w]
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_weightedProductMeasure hw0 (by norm_num [S, w])
  refine ⟨μ, x, 2, hμ, by norm_num, hx0, hx1, fun i j ↦ ?_, fun k ↦ ?_⟩
  · rw [measureReal_weightedProductMeasure_singleton hw0]
    have ha2 : (1 / 2 : ℝ) ≤ 2 * a * a := by
      dsimp [a, p]; rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      have hge : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (3 / 2 : ℝ)) + -(1 / (3 / 2 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [show (1 / 2 : ℝ) = 2 * (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    by_cases h00 : i = 0 ∧ j = 0
    · rcases h00 with ⟨rfl, rfl⟩; simpa [S, w, x, xf] using ha2
    · by_cases h11 : i = 1 ∧ j = 1
      · rcases h11 with ⟨rfl, rfl⟩; simpa [S, w, x, xf] using ha2
      · have hnot : (i, j) ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; tauto
        simp only [hnot, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg le_rfl _)) (hx0 i))
          (hx0 j)
  · classical
    rw [measureReal_weightedProductMeasure_set hw0]
    rcases (by omega : ((0 : ℤ) - k).natAbs + ((0 : ℤ) - k).natAbs ≥ 2 ∨
        ((1 : ℤ) - k).natAbs + ((1 : ℤ) - k).natAbs ≥ 2) with hk0 | hk1
    · have hsub : {(0, 0)} ⊆ S.filter fun z ↦ 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs :=
        fun z hz ↦ Finset.mem_filter.mpr ⟨by simp [S, Finset.mem_singleton.mp hz], by
          rw [Finset.mem_singleton.mp hz]; exact hk0⟩
      calc (1 / 2 : ℝ) = ∑ _z ∈ ({(0, 0)} : Finset (ℤ × ℤ)), w _z := by norm_num [w]
        _ ≤ ∑ z ∈ S with 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs, w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by norm_num [w]
    · have hsub : {(1, 1)} ⊆ S.filter fun z ↦ 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs :=
        fun z hz ↦ Finset.mem_filter.mpr ⟨by simp [S, Finset.mem_singleton.mp hz], by
          rw [Finset.mem_singleton.mp hz]; exact hk1⟩
      calc (1 / 2 : ℝ) = ∑ _z ∈ ({(1, 1)} : Finset (ℤ × ℤ)), w _z := by norm_num [w]
        _ ≤ ∑ z ∈ S with 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs, w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by norm_num [w]

end Witnesses

end SequenceSpace
