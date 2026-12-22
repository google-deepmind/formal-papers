/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Subsum Density, Limit Comparison, and Odd Prime Reciprocals

This module develops reusable real-analytic, topological, and prime-enumeration tools centered on
the Kakeya–Hornich / Nitecki subsum density theorem and its multiplicative subproduct counterpart:

1. **Topological closure preservation** (`Continuous.closure_image_eq_of_closure_eq`,
   `ContinuousOn.closure_image_eq_of_closure_eq`): if two sets `A, B ⊆ X` have the same closure,
   then their images under a continuous map (or a map continuous on a set containing both `A` and
   `B`) have the same closure in the codomain.
2. **Limit comparison test for positive series** (`Real.summable_of_tendsto_div_nonneg`,
   `Real.summable_iff_of_tendsto_div_pos`, `Real.tendsto_log_one_div_div_one_sub`,
   `Real.summable_log_one_div_iff_one_sub`): if `x k / y k → L > 0` for strictly positive sequences
   `x, y : ℕ → ℝ`, then `Summable x ↔ Summable y`; in particular, for `a : ℕ → ℝ` with
   `0 < a k < 1` and `a k → 1`, `Summable (fun k ↦ Real.log (1 / a k)) ↔ Summable (1 - a ·)`.
3. **Subsum and subproduct density** (`Real.exists_nonempty_finset_sum_Ioo`,
   `Real.closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`,
   `Real.closure_all_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`,
   `Real.closure_range_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`,
   `Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log`,
   `Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_one_sub`,
   `Real.closure_range_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log`):
   if `x : ℕ → ℝ` is nonnegative, tends to `0`, and is not summable, then its nonempty finite
   subsums are dense in `Set.Ici (0 : ℝ)` (and likewise for arbitrary finite subsums). Applying
   `Real.exp` and `y ↦ 1 / y` via closure preservation yields density of nonempty finite
   subproducts in `Set.Icc (0 : ℝ) 1` whenever `0 < a k < 1`, `a k → 1`, and
   `¬ Summable (fun k ↦ Real.log (1 / a k))`.
4. **Odd primes enumeration and divergence of odd prime reciprocals** (`Nat.oddPrime` and its full
   API, `Nat.not_summable_one_div_oddPrime`, `Nat.not_summable_one_div_oddPrime_add_const`,
   `Nat.not_summable_one_div_oddPrime_succ`): `Nat.oddPrime k` enumerates
   `{p : ℕ | p.Prime ∧ p ≠ 2}` strictly monotonically starting at `3`, and its shifted reciprocal
   series diverge by reduction to `Nat.Primes.not_summable_one_div` and limit comparison.
5. **Concrete witnesses** (`Real.closure_finset_sum_harmonic_eq_Ici`,
   `Real.closure_finset_sum_one_div_oddPrime_eq_Ici`,
   `Real.closure_finset_prod_oddPrime_div_succ_eq_Icc`,
   `Real.not_closure_finset_sum_half_pow_eq_Ici`,
   `Real.not_closure_finset_sum_const_one_eq_Ici`): positive additive and multiplicative density
   witnesses alongside negative sharpness counterexamples showing both `¬ Summable x` and
   `Tendsto x atTop (𝓝 0)` are essential.

## Main declarations

* `Continuous.closure_image_eq_of_closure_eq`, `ContinuousOn.closure_image_eq_of_closure_eq`:
  preservation of equal closures under continuous and `ContinuousOn` maps.
* `Real.summable_of_tendsto_div_nonneg`, `Real.summable_iff_of_tendsto_div_pos`: limit comparison
  tests for nonnegative and strictly positive real series.
* `Real.tendsto_log_one_div_div_one_sub`, `Real.summable_log_one_div_iff_one_sub`: asymptotic
  equivalence between `Real.log (1 / a k)` and `1 - a k` as `a k → 1⁻`.
* `Real.exists_nonempty_finset_sum_Ioo`,
  `Real.closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`,
  `Real.closure_all_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`,
  `Real.closure_range_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`: Kakeya–Hornich / Nitecki
  additive subsum density theorems on `Set.Ici (0 : ℝ)`.
* `Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log`,
  `Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_one_sub`,
  `Real.closure_range_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log`: multiplicative
  subproduct density theorems on `Set.Icc (0 : ℝ) 1`.
* `Nat.oddPrime`, `Nat.oddPrime_def`, `Nat.oddPrime_prime`, `Nat.oddPrime_ne_two`,
  `Nat.three_le_oddPrime`, `Nat.strictMono_oddPrime`, `Nat.oddPrime_injective`,
  `Nat.range_oddPrime`, `Nat.oddPrime_zero`, `Nat.tendsto_oddPrime_atTop`,
  `Nat.oddPrime_eq_nth_prime_succ`: enumeration of the odd primes and its order/limit API.
* `Nat.not_summable_one_div_oddPrime`, `Nat.not_summable_one_div_oddPrime_add_const`,
  `Nat.not_summable_one_div_oddPrime_succ`: divergence of odd-prime and shifted odd-prime
  reciprocal series.
* `Real.closure_finset_sum_harmonic_eq_Ici`, `Real.closure_finset_sum_one_div_oddPrime_eq_Ici`,
  `Real.closure_finset_prod_oddPrime_div_succ_eq_Icc`,
  `Real.not_closure_finset_sum_half_pow_eq_Ici`,
  `Real.not_closure_finset_sum_const_one_eq_Ici`: concrete positive and sharpness witnesses.

## References

* Mihai-Silviu Lazorec, *Element orders in extraspecial groups*, arXiv:2405.04141 (2024) (source
  licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology

/-! ### Topological closure preservation -/

section ClosurePreservation

/-- If `f : X → Y` is continuous and `A, B : Set X` satisfy `closure A = closure B`, then
`closure (f '' A) = closure (f '' B)`. -/
public theorem Continuous.closure_image_eq_of_closure_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {A B : Set X} (hAB : closure A = closure B) :
    closure (f '' A) = closure (f '' B) := by
  calc
    closure (f '' A) = closure (f '' closure A) := (closure_image_closure hf).symm
    _ = closure (f '' closure B) := by rw [hAB]
    _ = closure (f '' B) := closure_image_closure hf

/-- If `f : X → Y` is continuous on `s : Set X` and `A, B ⊆ s` satisfy `closure A = closure B`,
then `closure (f '' A) = closure (f '' B)`. -/
public theorem ContinuousOn.closure_image_eq_of_closure_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) {A B : Set X} (hA : A ⊆ s) (hB : B ⊆ s)
    (hAB : closure A = closure B) :
    closure (f '' A) = closure (f '' B) := by
  let g : s → Y := s.domRestrict f
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  let A' : Set s := ((↑) : s → X) ⁻¹' A
  let B' : Set s := ((↑) : s → X) ⁻¹' B
  have hA' : ((↑) : s → X) '' A' = A := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      A']
    exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hA hxA, hxA⟩⟩
  have hB' : ((↑) : s → X) '' B' = B := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      B']
    exact ⟨fun ⟨_, hxB⟩ ↦ hxB, fun hxB ↦ ⟨hB hxB, hxB⟩⟩
  have hcl : closure A' = closure B' := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hA', hB', hAB]
  have hgA : g '' A' = f '' A := by
    rw [← hA', Set.image_image]
    rfl
  have hgB : g '' B' = f '' B := by
    rw [← hB', Set.image_image]
    rfl
  rw [← hgA, ← hgB]
  exact hg.closure_image_eq_of_closure_eq hcl

end ClosurePreservation

/-! ### Limit comparison test for positive sequences -/

namespace Real

section LimitComparison

/-- One-sided limit comparison test: if `0 ≤ x k`, `0 < y k`, `x k / y k → L`, and `Summable y`,
then `Summable x`. -/
public theorem summable_of_tendsto_div_nonneg {x y : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hy : ∀ k, 0 < y k) {L : ℝ} (h : Tendsto (fun k ↦ x k / y k) atTop (𝓝 L))
    (hy_sum : Summable y) : Summable x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds (lt_add_one L)))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k ↦ hx (k + N)) (fun k ↦ ?_)
    (((summable_nat_add_iff N).mpr hy_sum).mul_left (L + 1))
  have hk_lt : x (k + N) / y (k + N) < L + 1 := hN (k + N) (Nat.le_add_left N k)
  exact ((div_lt_iff₀ (hy (k + N))).mp hk_lt).le

/-- Limit comparison test for strictly positive sequences: if `0 < x k`, `0 < y k`, and
`x k / y k → L` with `0 < L`, then `Summable x ↔ Summable y`. -/
public theorem summable_iff_of_tendsto_div_pos {x y : ℕ → ℝ} (hx : ∀ k, 0 < x k)
    (hy : ∀ k, 0 < y k) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun k ↦ x k / y k) atTop (𝓝 L)) : Summable x ↔ Summable y := by
  refine ⟨fun hx_sum ↦ ?_,
    fun hy_sum ↦ summable_of_tendsto_div_nonneg (fun k ↦ (hx k).le) hy h hy_sum⟩
  have hinv : Tendsto (fun k ↦ y k / x k) atTop (𝓝 L⁻¹) := by
    simpa only [inv_div] using h.inv₀ hL.ne'
  exact summable_of_tendsto_div_nonneg (fun k ↦ (hy k).le) hx hinv hx_sum

/-- For `a : ℕ → ℝ` with `0 < a k < 1` and `a k → 1`, the ratio `Real.log (1 / a k) / (1 - a k)`
converges to `1`. -/
public theorem tendsto_log_one_div_div_one_sub {a : ℕ → ℝ} (ha_mem : ∀ k, 0 < a k ∧ a k < 1)
    (ha_one : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k ↦ Real.log (1 / a k) / (1 - a k)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k ↦ 1 / a k) atTop (𝓝 1) := by
    simpa only [one_div, inv_one] using ha_one.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun k ↦ ?_) (fun k ↦ ?_)
  · obtain ⟨ha_pos, ha_lt⟩ := ha_mem k
    have hsub : 0 < 1 - a k := sub_pos.mpr ha_lt
    have hle : 1 - a k ≤ Real.log (1 / a k) := by
      simpa only [one_div, inv_inv] using Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr ha_pos)
    exact (le_div_iff₀ hsub).mpr (by linarith)
  · obtain ⟨ha_pos, ha_lt⟩ := ha_mem k
    have hsub : 0 < 1 - a k := sub_pos.mpr ha_lt
    have hle : Real.log (1 / a k) ≤ 1 / a k - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr ha_pos)
    have hdiv : (1 / a k - 1) / (1 - a k) = 1 / a k := by
      field_simp [ha_pos.ne', hsub.ne']
    exact ((div_le_div_iff_of_pos_right hsub).mpr hle).trans_eq hdiv

/-- For `a : ℕ → ℝ` with `0 < a k < 1` and `a k → 1`, `Real.log (1 / a k)` is summable if and
only if `1 - a k` is summable. -/
public theorem summable_log_one_div_iff_one_sub {a : ℕ → ℝ} (ha_mem : ∀ k, 0 < a k ∧ a k < 1)
    (ha_one : Tendsto a atTop (𝓝 1)) :
    Summable (fun k ↦ Real.log (1 / a k)) ↔ Summable (fun k ↦ 1 - a k) := by
  refine summable_iff_of_tendsto_div_pos (fun k ↦ ?_) (fun k ↦ sub_pos.mpr (ha_mem k).2)
    one_pos (tendsto_log_one_div_div_one_sub ha_mem ha_one)
  have h1 : 1 < 1 / a k := (one_lt_div (ha_mem k).1).mpr (ha_mem k).2
  exact Real.log_pos h1

end LimitComparison

/-! ### Kakeya–Hornich / Nitecki subsum and subproduct density -/

section SubsumDensity

/-- Greedy open-interval approximation: if `x : ℕ → ℝ` is nonnegative, tends to `0`, and is not
summable, then for every `t ≥ 0` and `ε > 0`, there is a nonempty finite subset `I : Finset ℕ`
with `t < ∑ k ∈ I, x k < t + ε`. -/
public theorem exists_nonempty_finset_sum_Ioo {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    (hx_zero : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ I : Finset ℕ, I.Nonempty ∧ t < ∑ k ∈ I, x k ∧ ∑ k ∈ I, x k < t + ε := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_zero.eventually (Iio_mem_nhds hε))
  have htail_div : ¬ Summable (fun j : ℕ ↦ x (N + j)) := by
    have hshift : ¬ Summable (fun j : ℕ ↦ x (j + N)) := by
      rwa [summable_nat_add_iff N]
    simpa only [add_comm] using hshift
  have htail_tendsto : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, x (N + j)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ hx_nonneg (N + j)).mp htail_div
  have hex : ∃ m : ℕ, t < ∑ j ∈ Finset.range m, x (N + j) :=
    (htail_tendsto.eventually_gt_atTop t).exists
  let m : ℕ := Nat.find hex
  have hm_gt : t < ∑ j ∈ Finset.range m, x (N + j) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Finset.range_zero, Finset.sum_empty] at hm_gt
    exact absurd hm_gt (not_lt.mpr ht)
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hm'_le : ∑ j ∈ Finset.range m', x (N + j) ≤ t := by
    have hmin := Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m') hm_eq.symm)
    exact not_lt.mp hmin
  have hstep_lt : x (N + m') < ε := hN (N + m') (Nat.le_add_right N m')
  have hm_lt : ∑ j ∈ Finset.range (m' + 1), x (N + j) < t + ε := by
    rw [Finset.sum_range_succ]
    linarith
  have hm_gt' : t < ∑ j ∈ Finset.range (m' + 1), x (N + j) := by
    rw [← Nat.succ_eq_add_one, ← hm_eq]
    exact hm_gt
  let I : Finset ℕ := (Finset.range (m' + 1)).image (fun j ↦ N + j)
  have hI_ne : I.Nonempty :=
    ⟨N + 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos m'))⟩
  have hI_sum : ∑ k ∈ I, x k = ∑ j ∈ Finset.range (m' + 1), x (N + j) :=
    Finset.sum_image (fun a _ b _ hab ↦ add_left_cancel hab)
  exact ⟨I, hI_ne, hI_sum.symm ▸ hm_gt', hI_sum.symm ▸ hm_lt⟩

/-- **Kakeya–Hornich / Nitecki subsum density theorem**: if `x : ℕ → ℝ` satisfies `0 ≤ x k`,
`Tendsto x atTop (𝓝 0)`, and `¬ Summable x`, then the set of nonempty finite subsums
`{ r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ k ∈ I, x k }` has closure `Set.Ici (0 : ℝ)`. -/
public theorem closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable {x : ℕ → ℝ}
    (hx_nonneg : ∀ k, 0 ≤ x k) (hx_zero : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ k ∈ I, x k } = Set.Ici (0 : ℝ) := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Ici
    rcases hr with ⟨I, _, rfl⟩
    exact Finset.sum_nonneg fun k _ ↦ hx_nonneg k
  · intro t ht
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨I, hI_ne, ht_lt, hlt_eps⟩ :=
      exists_nonempty_finset_sum_Ioo hx_nonneg hx_zero hx_div ht hε
    refine ⟨∑ k ∈ I, x k, ⟨I, hI_ne, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
    linarith

/-- Arbitrary-`Finset` variant of `Real.closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`
allowing the empty subset `I = ∅` (which contributes `0`). -/
public theorem closure_all_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable {x : ℕ → ℝ}
    (hx_nonneg : ∀ k, 0 ≤ x k) (hx_zero : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure { r : ℝ | ∃ I : Finset ℕ, r = ∑ k ∈ I, x k } = Set.Ici (0 : ℝ) := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Ici
    rcases hr with ⟨I, rfl⟩
    exact Finset.sum_nonneg fun k _ ↦ hx_nonneg k
  · rw [← closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable hx_nonneg hx_zero hx_div]
    refine closure_mono fun r hr ↦ ?_
    rcases hr with ⟨I, _, rfl⟩
    exact ⟨I, rfl⟩

/-- `Set.range` variant of `Real.closure_all_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable`
for all finite subsums `∑ k ∈ I, x k`. -/
public theorem closure_range_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable {x : ℕ → ℝ}
    (hx_nonneg : ∀ k, 0 ≤ x k) (hx_zero : Tendsto x atTop (𝓝 0)) (hx_div : ¬ Summable x) :
    closure (Set.range fun I : Finset ℕ ↦ ∑ k ∈ I, x k) = Set.Ici (0 : ℝ) := by
  have hset : Set.range (fun I : Finset ℕ ↦ ∑ k ∈ I, x k) =
      { r : ℝ | ∃ I : Finset ℕ, r = ∑ k ∈ I, x k } := by
    ext r
    simp [eq_comm]
  rw [hset]
  exact closure_all_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable hx_nonneg hx_zero hx_div

/-- Multiplicative subproduct density theorem on `(0, 1]`: if `a : ℕ → ℝ` satisfies
`0 < a k < 1`, `Tendsto a atTop (𝓝 1)`, and `¬ Summable (fun k ↦ Real.log (1 / a k))`, then the
nonempty finite subproducts `{ r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∏ k ∈ I, a k }` have
closure `Set.Icc (0 : ℝ) 1`. -/
public theorem closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log {a : ℕ → ℝ}
    (ha_mem : ∀ k, 0 < a k ∧ a k < 1) (ha_one : Tendsto a atTop (𝓝 1))
    (ha_div : ¬ Summable (fun k ↦ Real.log (1 / a k))) :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∏ k ∈ I, a k } = Set.Icc (0 : ℝ) 1 := by
  let x : ℕ → ℝ := fun k ↦ Real.log (1 / a k)
  let S : Set ℝ := { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ k ∈ I, x k }
  have hx_nonneg : ∀ k, 0 ≤ x k := fun k ↦
    (Real.log_pos ((one_lt_div (ha_mem k).1).mpr (ha_mem k).2)).le
  have hx_zero : Tendsto x atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ 1 / a k) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using ha_one.inv₀ one_ne_zero
    simpa [x] using hinv.log one_ne_zero
  have hS_cl : closure S = closure (Set.Ici (0 : ℝ)) := by
    rw [closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable hx_nonneg hx_zero ha_div,
      isClosed_Ici.closure_eq]
  have hexp_cl : closure (Real.exp '' S) = closure (Set.Ici (1 : ℝ)) := by
    have h := Real.continuous_exp.closure_image_eq_of_closure_eq hS_cl
    rwa [Real.image_exp_Ici, Real.exp_zero] at h
  have hexp_sub : Real.exp '' S ⊆ Set.Ici (1 : ℝ) := by
    rintro _ ⟨r, ⟨I, _, rfl⟩, rfl⟩
    change (1 : ℝ) ≤ Real.exp (∑ k ∈ I, x k)
    exact Real.one_le_exp (Finset.sum_nonneg fun k _ ↦ hx_nonneg k)
  have hinv_cont : ContinuousOn (fun y : ℝ ↦ 1 / y) (Set.Ici (1 : ℝ)) :=
    continuousOn_const.div continuousOn_id fun y hy ↦ by linarith [Set.mem_Ici.mp hy]
  have hinv_cl := hinv_cont.closure_image_eq_of_closure_eq hexp_sub subset_rfl hexp_cl
  have hlhs : (fun y : ℝ ↦ 1 / y) '' (Real.exp '' S) =
      { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∏ k ∈ I, a k } := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨_, ⟨s, ⟨I, hI, rfl⟩, rfl⟩, rfl⟩
      refine ⟨I, hI, ?_⟩
      rw [Real.exp_sum, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [x]
      rw [Real.exp_log (one_div_pos.mpr (ha_mem k).1), one_div, inv_inv]
    · rintro ⟨I, hI, rfl⟩
      refine ⟨Real.exp (∑ k ∈ I, x k), ⟨∑ k ∈ I, x k, ⟨I, hI, rfl⟩, rfl⟩, ?_⟩
      rw [Real.exp_sum, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [x]
      rw [Real.exp_log (one_div_pos.mpr (ha_mem k).1), one_div, inv_inv]
  have hrhs : (fun y : ℝ ↦ 1 / y) '' Set.Ici (1 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ioc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨one_div_pos.mpr (by linarith), div_le_one_of_le₀ hy (by linarith)⟩
    · rintro ⟨hr_pos, hr_le⟩
      refine ⟨1 / r, (one_le_div hr_pos).mpr hr_le, ?_⟩
      rw [one_div_one_div]
  have hcl_Ioc : closure (Set.Ioc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (closure_minimal Set.Ioc_subset_Icc_self isClosed_Icc) ?_
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact closure_mono Set.Ioo_subset_Ioc_self
  rw [← hlhs, hinv_cl, hrhs, hcl_Ioc]

/-- Multiplicative subproduct density theorem assuming divergence of `∑ (1 - a k)`: if
`0 < a k < 1`, `Tendsto a atTop (𝓝 1)`, and `¬ Summable (fun k ↦ 1 - a k)`, then the nonempty
finite subproducts of `a` are dense in `Set.Icc (0 : ℝ) 1`. -/
public theorem closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_one_sub {a : ℕ → ℝ}
    (ha_mem : ∀ k, 0 < a k ∧ a k < 1) (ha_one : Tendsto a atTop (𝓝 1))
    (ha_div : ¬ Summable (fun k ↦ 1 - a k)) :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∏ k ∈ I, a k } = Set.Icc (0 : ℝ) 1 :=
  closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log ha_mem ha_one
    ((summable_log_one_div_iff_one_sub ha_mem ha_one).not.mpr ha_div)

/-- Arbitrary-`Finset` `Set.range` variant of
`Real.closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log`. -/
public theorem closure_range_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log {a : ℕ → ℝ}
    (ha_mem : ∀ k, 0 < a k ∧ a k < 1) (ha_one : Tendsto a atTop (𝓝 1))
    (ha_div : ¬ Summable (fun k ↦ Real.log (1 / a k))) :
    closure (Set.range fun I : Finset ℕ ↦ ∏ k ∈ I, a k) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨I, rfl⟩
    exact ⟨Finset.prod_nonneg fun k _ ↦ (ha_mem k).1.le,
      Finset.prod_le_one₀ (fun k _ ↦ (ha_mem k).1.le) fun k _ ↦ (ha_mem k).2.le⟩
  · rw [← closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_neg_log ha_mem ha_one ha_div]
    refine closure_mono fun r hr ↦ ?_
    rcases hr with ⟨I, _, rfl⟩
    exact ⟨I, rfl⟩

end SubsumDensity

end Real

/-! ### Odd primes enumeration and divergence of odd prime reciprocals -/

namespace Nat

section OddPrimes

/-- The `k`-th odd prime (zero-indexed, so `oddPrime 0 = 3`, `oddPrime 1 = 5`, ...), defined via
`Nat.nth` on the predicate `fun p : ℕ ↦ p.Prime ∧ p ≠ 2`. -/
@[expose] public noncomputable def oddPrime (k : ℕ) : ℕ :=
  Nat.nth (fun p : ℕ ↦ p.Prime ∧ p ≠ 2) k

/-- Definitional expansion of `Nat.oddPrime`. -/
public theorem oddPrime_def (k : ℕ) :
    oddPrime k = Nat.nth (fun p : ℕ ↦ p.Prime ∧ p ≠ 2) k := rfl

private lemma infinite_setOfPred_oddPrime : ({p : ℕ | p.Prime ∧ p ≠ 2} : Set ℕ).Infinite :=
  Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)

/-- Every value `Nat.oddPrime k` is prime. -/
@[simp]
public theorem oddPrime_prime (k : ℕ) : (oddPrime k).Prime :=
  (Nat.nth_mem_of_infinite infinite_setOfPred_oddPrime k).1

/-- Every value `Nat.oddPrime k` differs from `2`. -/
public theorem oddPrime_ne_two (k : ℕ) : oddPrime k ≠ 2 :=
  (Nat.nth_mem_of_infinite infinite_setOfPred_oddPrime k).2

/-- Every odd prime satisfies `3 ≤ Nat.oddPrime k`. -/
public theorem three_le_oddPrime (k : ℕ) : 3 ≤ oddPrime k := by
  have h2 : 2 ≤ oddPrime k := (oddPrime_prime k).two_le
  have hne : oddPrime k ≠ 2 := oddPrime_ne_two k
  omega

/-- The odd prime enumeration `Nat.oddPrime` is strictly increasing. -/
public theorem strictMono_oddPrime : StrictMono oddPrime :=
  Nat.nth_strictMono infinite_setOfPred_oddPrime

/-- The odd prime enumeration `Nat.oddPrime` is injective. -/
public theorem oddPrime_injective : Function.Injective oddPrime :=
  strictMono_oddPrime.injective

/-- The range of `Nat.oddPrime` is `{p : ℕ | p.Prime ∧ p ≠ 2}`. -/
public theorem range_oddPrime : Set.range oddPrime = {p : ℕ | p.Prime ∧ p ≠ 2} :=
  Nat.range_nth_of_infinite infinite_setOfPred_oddPrime

/-- The initial odd prime is `Nat.oddPrime 0 = 3`. -/
@[simp]
public theorem oddPrime_zero : oddPrime 0 = 3 := by
  rw [oddPrime_def, Nat.nth_zero]
  refine le_antisymm (Nat.sInf_le ⟨Nat.prime_three, by decide⟩) ?_
  refine le_csInf ⟨3, Nat.prime_three, by decide⟩ fun p hp ↦ ?_
  have h2 : 2 ≤ p := hp.1.two_le
  have hne : p ≠ 2 := hp.2
  omega

/-- `Nat.oddPrime k` tends to `∞` as `k → ∞`. -/
public theorem tendsto_oddPrime_atTop : Tendsto oddPrime atTop atTop :=
  strictMono_oddPrime.tendsto_atTop

/-- `Nat.oddPrime k` agrees with the shifted prime enumeration `Nat.nth Nat.Prime (k + 1)`. -/
public theorem oddPrime_eq_nth_prime_succ (k : ℕ) : oddPrime k = Nat.nth Nat.Prime (k + 1) := by
  let f : ℕ → ℕ := fun i ↦ Nat.nth Nat.Prime (i + 1)
  have hf_mono : StrictMono f := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp
    (strictMono_id.add_const 1)
  have hf_maps : Set.MapsTo f Set.univ {p : ℕ | p.Prime ∧ p ≠ 2} := by
    intro i _
    refine ⟨Nat.prime_nth_prime (i + 1), ?_⟩
    have hlt : Nat.nth Nat.Prime 0 < f i :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    exact hlt.ne'
  have hf_surj : Set.SurjOn f Set.univ {p : ℕ | p.Prime ∧ p ≠ 2} := by
    intro p ⟨hp, hne⟩
    obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Nat.nth_prime_zero_eq_two] at hn
      exact hne hn.symm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact ⟨i, trivial, hn⟩
  have h_eq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun p hp ↦ by
      obtain ⟨i, _, hi⟩ := hf_surj hp
      exact ⟨i, fun hfin ↦ absurd hfin infinite_setOfPred_oddPrime, hi⟩)
    (fun i _ ↦ hf_maps trivial)
    (hf_mono.strictMonoOn _)
  exact (h_eq fun hfin ↦ absurd hfin infinite_setOfPred_oddPrime).symm

/-- The sum of the reciprocals of the odd primes diverges, deduced from
`Nat.Primes.not_summable_one_div`. -/
public theorem not_summable_one_div_oddPrime :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (oddPrime k : ℝ)) := by
  intro h
  let f : ℕ ⊕ Unit → Nat.Primes := Sum.elim (fun k ↦ ⟨oddPrime k, oddPrime_prime k⟩)
    (fun _ ↦ ⟨2, Nat.prime_two⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl ka =>
      cases b with
      | inl kb =>
        congr 1
        exact oddPrime_injective (congrArg Subtype.val hab)
      | inr _ =>
        exact absurd (congrArg Subtype.val hab) (oddPrime_ne_two ka)
    | inr _ =>
      cases b with
      | inl kb =>
        exact absurd (congrArg Subtype.val hab).symm (oddPrime_ne_two kb)
      | inr _ =>
        rfl
  have hf_surj : Function.Surjective f := by
    intro p
    by_cases hp2 : (p : ℕ) = 2
    · exact ⟨Sum.inr (), Subtype.ext hp2.symm⟩
    · have hp_mem : (p : ℕ) ∈ Set.range oddPrime := by
        rw [range_oddPrime]
        exact ⟨p.prop, hp2⟩
      obtain ⟨k, hk⟩ := hp_mem
      exact ⟨Sum.inl k, Subtype.ext hk⟩
  let e : ℕ ⊕ Unit ≃ Nat.Primes := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hsum_sum : Summable (fun x : ℕ ⊕ Unit ↦ (1 : ℝ) / (e x : ℝ)) := by
    refine Summable.sum (f := fun x : ℕ ⊕ Unit ↦ (1 : ℝ) / (e x : ℝ)) ?_ Summable.of_finite
    change Summable (fun k : ℕ ↦ (1 : ℝ) / (oddPrime k : ℝ))
    exact h
  exact Nat.Primes.not_summable_one_div
    ((e.summable_iff (f := fun p : Nat.Primes ↦ (1 / p : ℝ))).mp hsum_sum)

/-- Divergence of shifted odd-prime reciprocals `1 / (oddPrime k + c)` for any real shift
`c > -3` (guaranteeing strictly positive denominators). -/
public theorem not_summable_one_div_oddPrime_add_const {c : ℝ} (hc : -3 < c) :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((oddPrime k : ℝ) + c)) := by
  have hden_pos : ∀ k : ℕ, 0 < (oddPrime k : ℝ) + c := fun k ↦ by
    have h3 : (3 : ℝ) ≤ (oddPrime k : ℝ) := by exact_mod_cast three_le_oddPrime k
    linarith
  have hx_pos : ∀ k : ℕ, 0 < (1 : ℝ) / ((oddPrime k : ℝ) + c) :=
    fun k ↦ one_div_pos.mpr (hden_pos k)
  have hy_pos : ∀ k : ℕ, 0 < (1 : ℝ) / (oddPrime k : ℝ) := fun k ↦
    one_div_pos.mpr (by exact_mod_cast (oddPrime_prime k).pos)
  have hratio : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((oddPrime k : ℝ) + c)) /
      ((1 : ℝ) / (oddPrime k : ℝ))) atTop (𝓝 1) := by
    have hoddR : Tendsto (fun k : ℕ ↦ (oddPrime k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_oddPrime_atTop
    have hinv0 : Tendsto (fun k : ℕ ↦ c / (oddPrime k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hoddR
    have hden : Tendsto (fun k : ℕ ↦ 1 + c / (oddPrime k : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    have hlim : Tendsto (fun k ↦ 1 / (1 + c / (oddPrime k : ℝ))) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
    refine hlim.congr' ?_
    filter_upwards with k
    have hp0 : (oddPrime k : ℝ) ≠ 0 := by exact_mod_cast (oddPrime_prime k).ne_zero
    have hden0 : (oddPrime k : ℝ) + c ≠ 0 := (hden_pos k).ne'
    field_simp [hp0, hden0]
  rw [Real.summable_iff_of_tendsto_div_pos hx_pos hy_pos one_pos hratio]
  exact not_summable_one_div_oddPrime

/-- Divergence of the shifted odd-prime reciprocal series `∑ 1 / (oddPrime k + 1)`. -/
public theorem not_summable_one_div_oddPrime_succ :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (oddPrime k + 1 : ℝ)) :=
  not_summable_one_div_oddPrime_add_const (by norm_num)

end OddPrimes

end Nat

/-! ### Concrete positive and sharpness witnesses -/

namespace Real

section Witnesses

/-- Positive additive witness: the nonempty finite subsums of the harmonic sequence
`1 / (k + 1 : ℝ)` are dense in `Set.Ici (0 : ℝ)`. -/
public theorem closure_finset_sum_harmonic_eq_Ici :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ k ∈ I, (1 : ℝ) / (k + 1 : ℝ) } =
      Set.Ici (0 : ℝ) := by
  refine closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable (fun k ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_
  exact_mod_cast mt (_root_.summable_nat_add_iff 1).mp Real.not_summable_one_div_natCast

/-- Positive additive prime witness: the nonempty finite subsums of the odd-prime reciprocals
`1 / (Nat.oddPrime k : ℝ)` are dense in `Set.Ici (0 : ℝ)`. -/
public theorem closure_finset_sum_one_div_oddPrime_eq_Ici :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = ∑ k ∈ I, (1 : ℝ) / (Nat.oddPrime k : ℝ) } = Set.Ici (0 : ℝ) := by
  refine closure_finset_sum_eq_Ici_of_tendsto_zero_of_not_summable (fun k ↦ by positivity) ?_
    Nat.not_summable_one_div_oddPrime
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_oddPrime_atTop)

/-- Positive multiplicative prime witness: the nonempty finite subproducts of
`p / (p + 1)` over the odd primes `p = Nat.oddPrime k` are dense in `Set.Icc (0 : ℝ) 1`. -/
public theorem closure_finset_prod_oddPrime_div_succ_eq_Icc :
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = ∏ k ∈ I, (Nat.oddPrime k : ℝ) / (Nat.oddPrime k + 1 : ℝ) } = Set.Icc (0 : ℝ) 1 := by
  let a : ℕ → ℝ := fun k ↦ (Nat.oddPrime k : ℝ) / (Nat.oddPrime k + 1 : ℝ)
  have ha_mem : ∀ k, 0 < a k ∧ a k < 1 := fun k ↦ by
    have hp : (0 : ℝ) < (Nat.oddPrime k : ℝ) := by exact_mod_cast (Nat.oddPrime_prime k).pos
    exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have ha_one : Tendsto a atTop (𝓝 1) := by
    have hoddR : Tendsto (fun k : ℕ ↦ (Nat.oddPrime k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_oddPrime_atTop
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (Nat.oddPrime k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hoddR
    have hden : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (Nat.oddPrime k : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv0
    have hlim : Tendsto (fun k ↦ 1 / (1 + (1 : ℝ) / (Nat.oddPrime k : ℝ))) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
    refine hlim.congr' ?_
    filter_upwards with k
    have hp0 : (Nat.oddPrime k : ℝ) ≠ 0 := by exact_mod_cast (Nat.oddPrime_prime k).ne_zero
    dsimp only [a]
    field_simp [hp0]
  have ha_div : ¬ Summable (fun k ↦ 1 - a k) := by
    have heq : (fun k ↦ 1 - a k) = fun k ↦ (1 : ℝ) / (Nat.oddPrime k + 1 : ℝ) := by
      ext k
      have hden0 : (Nat.oddPrime k : ℝ) + 1 ≠ 0 := by
        have hp : (0 : ℝ) < (Nat.oddPrime k : ℝ) := by exact_mod_cast (Nat.oddPrime_prime k).pos
        linarith
      dsimp only [a]
      field_simp [hden0]
      ring
    rw [heq]
    exact Nat.not_summable_one_div_oddPrime_succ
  exact closure_finset_prod_eq_Icc_of_tendsto_one_of_not_summable_one_sub ha_mem ha_one ha_div

/-- Negative sharpness witness for `¬ Summable x`: the geometric sequence `(1 / 2 : ℝ) ^ (k + 1)`
is summable and tends to `0`, yet its nonempty finite subsums are bounded by `1` and therefore do
not have closure equal to `Set.Ici (0 : ℝ)`. -/
public theorem not_closure_finset_sum_half_pow_eq_Ici :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) ∧
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) ∧
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = ∑ k ∈ I, (1 / 2 : ℝ) ^ (k + 1) } ≠ Set.Ici (0 : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hzero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨hsum, hzero, fun heq ↦ ?_⟩
  have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    calc
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)
          = ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
            simp only [pow_succ']
      _ = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := summable_geometric_two.tsum_mul_left (1 / 2)
      _ = (1 / 2 : ℝ) * 2 := by rw [tsum_geometric_two]
      _ = 1 := by norm_num
  have hcl_sub : closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
      r = ∑ k ∈ I, (1 / 2 : ℝ) ^ (k + 1) } ⊆ Set.Icc (0 : ℝ) 1 := by
    refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
    rcases hr with ⟨I, _, rfl⟩
    refine ⟨Finset.sum_nonneg fun k _ ↦ by positivity, ?_⟩
    exact (hsum.sum_le_tsum I fun k _ ↦ by positivity).trans_eq htsum
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := hcl_sub (heq ▸ (by norm_num : (2 : ℝ) ∈ Set.Ici (0 : ℝ)))
  norm_num at h2

/-- Negative sharpness witness for `Tendsto x atTop (𝓝 0)`: the constant sequence `1` is
nonnegative and non-summable, yet every nonempty finite subsum is at least `1`, so its subsum
closure is not `Set.Ici (0 : ℝ)`. -/
public theorem not_closure_finset_sum_const_one_eq_Ici :
    (∀ _k : ℕ, (0 : ℝ) ≤ (1 : ℝ)) ∧
    ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) ∧
    closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ r = ∑ _k ∈ I, (1 : ℝ) } ≠
      Set.Ici (0 : ℝ) := by
  refine ⟨fun _ ↦ zero_le_one, ?_, fun heq ↦ ?_⟩
  · intro h
    have h0 := h.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  · have hcl_sub : closure { r : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧
        r = ∑ _k ∈ I, (1 : ℝ) } ⊆ Set.Ici (1 : ℝ) := by
      refine closure_minimal (fun r hr ↦ ?_) isClosed_Ici
      rcases hr with ⟨I, hI, rfl⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Set.mem_Ici]
      exact_mod_cast hI.card_pos
    have h0 : (0 : ℝ) ∈ Set.Ici (1 : ℝ) := hcl_sub (heq ▸ (by norm_num : (0 : ℝ) ∈ Set.Ici (0 : ℝ)))
    norm_num at h0

end Witnesses

end Real
