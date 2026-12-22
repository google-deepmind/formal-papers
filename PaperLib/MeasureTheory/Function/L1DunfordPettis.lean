/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Brace's Lemma and the Dunford–Pettis Property of `L¹(μ)`

Dunford and Pettis proved that every weakly compact continuous linear operator out of `L¹(μ)` maps
weakly convergent sequences to norm-convergent sequences, so `L¹(μ)` enjoys the Dunford–Pettis
property (`TauCeti.HasDunfordPettisProperty`). This module proves Brace's lemma on weak convergence
in `L^∞(μ)` and establishes the Dunford–Pettis theorem for `L¹(μ)` over **arbitrary** measure spaces
`(α, μ)`, with no finiteness or `σ`-finiteness hypotheses. The development has four parts:

1. **Second-moment heavy intersections and Brace's lemma**: on a finite measure space `(α, μ)`, an
   infinite family of measurable sets of uniformly positive measure inside `E` admits a strictly
   increasing subsequence whose finite intersections all have positive `μ`-measure. Combined with
   Mazur's lemma in `L^∞(μ)` norm, every weakly null sequence in `L^∞(μ)` converges to `0` in
   `μ`-measure and in `L¹(μ)` norm, so `L^∞(μ) →L[ℝ] L¹(μ)` is a Dunford–Pettis operator.
2. **Finite measure spaces**: pairing a weakly null sequence in `L¹(μ)` (uniformly integrable by
   the Dunford–Pettis weak compactness theorem) against a weakly null sequence in
   `L¹(μ)* ≃ₗᵢ[ℝ] L^∞(μ)` (converging to `0` in `L¹(μ)` by Brace's lemma) yields `f n (x n) → 0`.
3. **Arbitrary measure spaces**: weighting the countable family of rational superlevel sets of any
   sequence `(x n)` in `L¹(μ)` produces a finite Radon–Nikodym measure `ν = μ.withDensity w`, a
   contractive projection `P : L¹(μ) →L[ℝ] L¹(ν)`, and a linear isometry `ι : L¹(ν) →ₗᵢ[ℝ] L¹(μ)`
   satisfying `ι (P (x n)) = x n` for every `n`, reducing the general case to `L¹(ν)`.
4. **Sharpness examples**: `L¹(ℕ, count)` is a nontrivial space over an infinite measure with the
   Dunford–Pettis property, whereas infinite-dimensional `L²(μ)` spaces (including `L²(ℕ, count)`)
   fail the Dunford–Pettis property.

## Main results

* `MeasureTheory.Lp.exists_infinite_heavy_inter`: second-moment extraction of an infinite tail of
  uniformly positive pairwise intersections on a finite measure space.
* `MeasureTheory.Lp.exists_strictMono_measure_biInter_pos`: recursive extraction of a strictly
  increasing subsequence of measurable sets whose finite intersections all have positive measure.
* `MeasureTheory.Lp.tendsto_measure_ge_of_tendsto_toWeakSpace_top`,
  `MeasureTheory.Lp.tendstoInMeasure_zero_of_tendsto_toWeakSpace_top`: **Brace's lemma** (weakly
  null sequences in `L^∞(μ)` on a finite measure space converge to `0` in measure).
* `MeasureTheory.Lp.tendsto_L1_norm_of_tendsto_toWeakSpace_top`,
  `MeasureTheory.Lp.isDunfordPettis_LpToL1CLM_top`: weakly null sequences in `L^∞(μ)` on a finite
  measure space converge to `0` in `L¹(μ)` norm, and `L^∞(μ) →L[ℝ] L¹(μ)` is Dunford–Pettis.
* `MeasureTheory.Lp.hasDunfordPettisProperty_one_of_isFiniteMeasure`: `L¹(μ)` has the
  Dunford–Pettis property when `μ` is a finite measure.
* `MeasureTheory.Lp.exists_isFiniteMeasure_retraction_of_seq`: countable-support finite-measure
  `L¹` retraction/isometry factorization of any sequence in `L¹(μ)` on an arbitrary measure space.
* `MeasureTheory.Lp.hasDunfordPettisProperty_one`,
  `ContinuousLinearMap.IsWeaklyCompact.isDunfordPettis_Lp_one`: **Dunford–Pettis theorem for
  `L¹(μ)`** on arbitrary measure spaces `(α, μ)`.
* `MeasureTheory.Lp.nontrivial_Lp_count_nat`, `MeasureTheory.Lp.not_isFiniteMeasure_count_nat`,
  `MeasureTheory.Lp.hasDunfordPettisProperty_Lp_one_count_nat`,
  `MeasureTheory.Lp.not_hasDunfordPettisProperty_two_of_pairwise_disjoint`,
  `MeasureTheory.Lp.not_hasDunfordPettisProperty_Lp_two_count_nat`: positive and negative examples
  separating `L¹` from `L²` on `(ℕ, Measure.count)`.

## References

* J. W. Brace, *Convergence on filters and simple equicontinuity*, Illinois J. Math. **9** (1965),
  286–296, `doi:10.1215/ijm/1256067889`.
* N. Dunford and B. J. Pettis, *Linear operations on summable functions*, Trans. Amer. Math. Soc.
  **47** (1940), 323–392, `doi:10.1090/s0002-9947-1940-0002020-4`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `ISBN 978-3-319-31555-3`.
* John Stachurski, Thomas J. Sargent, *Dynamic Programs on Partially Ordered Sets*,
  arXiv:2308.02148 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

section WeakHelpers

/-- Every weakly null sequence in a real normed space is uniformly norm-bounded by a nonnegative
constant. -/
private lemma exists_nonneg_norm_le_of_tendsto_toWeakSpace_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖x n‖ ≤ M := by
  have hx0 : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    simpa only [map_zero] using hx
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 hx0.isBounded_range_of_toWeakSpace
  exact ⟨max M₀ 0, le_max_right M₀ 0, fun n ↦
    (hM₀ (x n) (mem_range_self n)).trans (le_max_left M₀ 0)⟩

/-- A continuous linear map preserves weakly null sequences. -/
private lemma tendsto_toWeakSpace_zero_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {x : ℕ → E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 0) := by
  have hx0 : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    simpa only [map_zero] using hx
  have hT0 : Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 (toWeakSpace ℝ F (T 0))) :=
    ((WeakSpace.map T).continuous.tendsto _).comp hx0
  rwa [map_zero, map_zero] at hT0

end WeakHelpers

section Brace

/-- Cauchy–Schwarz second-moment bound on measurable sets of large measure inside `E` whose
pairwise intersections inside `E` are bounded by `c ^ 2 / (2 * μ.real E)`. -/
private lemma second_moment_inter_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {B : ℕ → Set α} (hB : ∀ j, MeasurableSet (B j)) {E : Set α}
    {c : ℝ} (hc : 0 ≤ c) (hE : 0 < μ.real E) (hmeas : ∀ j, c ≤ μ.real (E ∩ B j))
    (hpair : ∀ j k, j ≠ k → μ.real (E ∩ (B j ∩ B k)) ≤ c ^ 2 / (2 * μ.real E))
    (K : ℕ) (hK : 0 < K) :
    (K : ℝ) * (c ^ 2 / 2) ≤ (μ.real E) ^ 2 := by
  set c' : ℝ := c ^ 2 / (2 * μ.real E)
  set ν : Measure α := μ.restrict E
  set S : α → ℝ := fun x ↦ ∑ j ∈ Finset.range K, (B j).indicator (1 : α → ℝ) x
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hB j)
  have hS_bound (x : α) : ‖S x‖ ≤ K := by
    have h0 : 0 ≤ S x := Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [Real.norm_of_nonneg h0]
    exact (Finset.sum_le_sum fun _ _ ↦
      indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans_eq (by simp)
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (MemLp.of_bound hS_meas.aestronglyMeasurable K (.of_forall hS_bound))
    (memLp_const (1 : ℝ) (μ := ν))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hCS
  rw [measureReal_restrict_apply_univ E] at hCS
  have hind_int (s : Set α) (hs : MeasurableSet s) : Integrable (s.indicator (1 : α → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hs
  have hind_eq (s : Set α) (hs : MeasurableSet s) :
      ∫ x, s.indicator (1 : α → ℝ) x ∂ν = μ.real (E ∩ s) := by
    rw [integral_indicator_one hs, measureReal_restrict_apply hs, inter_comm]
  have h_first : (K : ℝ) * c ≤ ∫ x, S x ∂ν := by
    rw [show ∫ x, S x ∂ν = ∑ j ∈ Finset.range K, ∫ x, (B j).indicator (1 : α → ℝ) x ∂ν from
      integral_finsetSum _ fun j _ ↦ hind_int _ (hB j)]
    calc (K : ℝ) * c = ∑ _j ∈ Finset.range K, c := by simp
      _ ≤ ∑ j ∈ Finset.range K, ∫ x, (B j).indicator (1 : α → ℝ) x ∂ν :=
          Finset.sum_le_sum fun j _ ↦ (hind_eq _ (hB j)).symm ▸ hmeas j
  have h_sq_eq (x : α) : S x ^ 2 = ∑ j ∈ Finset.range K,
      ∑ k ∈ Finset.range K, (B j ∩ B k).indicator (1 : α → ℝ) x := by
    simp only [S, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxj : x ∈ B j <;> by_cases hxk : x ∈ B k <;> simp [hxj, hxk]
  have h_second : ∫ x, S x ^ 2 ∂ν ≤ (K : ℝ) * μ.real E + (K : ℝ) ^ 2 * c' := by
    simp_rw [h_sq_eq]
    rw [integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hind_int _ ((hB j).inter (hB k))]
    calc ∑ j ∈ Finset.range K, ∫ x, ∑ k ∈ Finset.range K, (B j ∩ B k).indicator (1 : α → ℝ) x ∂ν
        = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, μ.real (E ∩ (B j ∩ B k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ hind_int _ ((hB j).inter (hB k))]
          exact Finset.sum_congr rfl fun k _ ↦ hind_eq _ ((hB j).inter (hB k))
      _ ≤ ∑ _j ∈ Finset.range K, (μ.real E + (K : ℝ) * c') := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← Finset.add_sum_erase _ _ hj]
          have hdiag : μ.real (E ∩ (B j ∩ B j)) ≤ μ.real E :=
            measureReal_mono inter_subset_left (measure_ne_top μ E)
          have hoff : ∑ k ∈ (Finset.range K).erase j, μ.real (E ∩ (B j ∩ B k)) ≤ (K : ℝ) * c' :=
            (Finset.sum_le_sum fun k hk ↦ hpair j k (Finset.ne_of_mem_erase hk).symm).trans <| by
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_erase_le.trans (by simp)) (by positivity)
          linarith
      _ = (K : ℝ) * μ.real E + (K : ℝ) ^ 2 * c' := by simp [sq, mul_assoc]
  have h_comb : (K : ℝ) ^ 2 * c ^ 2 ≤ ((K : ℝ) * μ.real E + (K : ℝ) ^ 2 * c') * μ.real E :=
    ((mul_pow (K : ℝ) c 2).symm.trans_le (pow_le_pow_left₀ (by positivity) h_first 2)).trans
      (hCS.trans (mul_le_mul_of_nonneg_right h_second hE.le))
  have h_prod : (K : ℝ) ^ 2 * c' * μ.real E = (K : ℝ) ^ 2 * (c ^ 2 / 2) := by
    simp only [c']; field_simp [hE.ne']
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.2 hK
  nlinarith

/-- On a finite measure space `(α, μ)`, if `(A n)` is a sequence of measurable sets, `E` is an
arbitrary subset of `α`, `I ⊆ ℕ` is infinite, and `c ≤ μ.real (E ∩ A n)` for all `n ∈ I` with
`0 < c`, then there exist `m ∈ I`, `c' > 0`, and an infinite subset `I' ⊆ {n ∈ I | m < n}` such
that `c' ≤ μ.real (E ∩ A m ∩ A n)` for all `n ∈ I'`. -/
theorem exists_infinite_heavy_inter {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    {E : Set α} {I : Set ℕ} (hI : I.Infinite)
    {c : ℝ} (hc : 0 < c) (hmeas : ∀ n ∈ I, c ≤ μ.real (E ∩ A n)) :
    ∃ m ∈ I, ∃ c' > 0, ∃ I' : Set ℕ,
      I'.Infinite ∧ (∀ n ∈ I', n ∈ I ∧ m < n) ∧ ∀ n ∈ I', c' ≤ μ.real (E ∩ A m ∩ A n) := by
  classical
  obtain ⟨n₀, hn₀⟩ := hI.nonempty
  have hμE_pos : 0 < μ.real E :=
    hc.trans_le ((hmeas n₀ hn₀).trans (measureReal_mono inter_subset_left (measure_ne_top μ E)))
  set c' : ℝ := c ^ 2 / (2 * μ.real E)
  have hc' : 0 < c' := by positivity
  by_contra hnot
  have hfin : ∀ m ∈ I, ∃ B : ℕ, ∀ n ∈ I, B < n → μ.real (E ∩ A m ∩ A n) < c' := fun m hm ↦ by
    set J : Set ℕ := {n ∈ I | m < n ∧ c' ≤ μ.real (E ∩ A m ∩ A n)}
    have hJfin : J.Finite := not_infinite.1 fun hJinf ↦
      hnot ⟨m, hm, c', hc', J, hJinf, fun _ hn ↦ ⟨hn.1, hn.2.1⟩, fun _ hn ↦ hn.2.2⟩
    obtain ⟨B, hB⟩ := hJfin.bddAbove
    refine ⟨max m B, fun n hn hlt ↦ ?_⟩
    by_contra! hge
    exact ((le_max_right m B).trans_lt hlt).not_ge (hB ⟨hn, (le_max_left m B).trans_lt hlt, hge⟩)
  let bound (m : ℕ) : ℕ := if hm : m ∈ I then (hfin m hm).choose else 0
  have hbound {m n : ℕ} (hm : m ∈ I) (hn : n ∈ I) (hlt : bound m < n) :
      μ.real (E ∩ A m ∩ A n) < c' := by
    simp only [bound, hm, ↓reduceDIte] at hlt
    exact (hfin m hm).choose_spec n hn hlt
  let step (p : ℕ × ℕ) : ℕ × ℕ :=
    let next := (hI.exists_gt (max p.2 (bound p.1))).choose
    (next, max p.2 (bound next))
  let seq : ℕ → ℕ × ℕ := Nat.rec (n₀, bound n₀) fun _ p ↦ step p
  have hseq_mem (k : ℕ) : (seq k).1 ∈ I := by
    induction k with
    | zero => exact hn₀
    | succ k _ => exact (hI.exists_gt (max (seq k).2 (bound (seq k).1))).choose_spec.1
  have hseq_bound_le (k : ℕ) : bound (seq k).1 ≤ (seq k).2 := by cases k <;> simp [seq, step]
  have hseq_add (j d : ℕ) : (seq j).2 ≤ (seq (j + d)).2 := by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (le_max_left _ _)
  have hseq_gt {j k : ℕ} (hjk : j < k) : bound (seq j).1 < (seq k).1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    exact ((hseq_bound_le j).trans ((hseq_add j d).trans (le_max_left _ _))).trans_lt
      (hI.exists_gt (max (seq (j + d)).2 (bound (seq (j + d)).1))).choose_spec.2
  have hpair (j k : ℕ) (hne : j ≠ k) : μ.real (E ∩ (A (seq j).1 ∩ A (seq k).1)) ≤ c' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← inter_assoc]; exact (hbound (hseq_mem j) (hseq_mem k) (hseq_gt hlt)).le
    · rw [inter_comm (A (seq j).1), ← inter_assoc]
      exact (hbound (hseq_mem k) (hseq_mem j) (hseq_gt hgt)).le
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((μ.real E) ^ 2 / (c ^ 2 / 2))
  have h_le := second_moment_inter_bound (fun j ↦ hA (seq j).1) hc.le hμE_pos
    (fun j ↦ hmeas _ (hseq_mem j)) hpair (K₀ + 1) (Nat.succ_pos K₀)
  have hc2 : 0 < c ^ 2 / 2 := by positivity
  have hK₀' := (div_lt_iff₀ hc2).1 hK₀
  have hKK₀ : (K₀ : ℝ) < (K₀ + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self K₀
  nlinarith

/-- On a finite measure space `(α, μ)`, if `(A n)` is a sequence of measurable sets and `I ⊆ ℕ` is
an infinite index set with `c ≤ μ.real (A n)` for all `n ∈ I` (`0 < c`), then there exists a
strictly increasing subsequence `φ : ℕ → ℕ` taking values in `I` whose finite intersections
`⋂ j ≤ N, A (φ j)` all have strictly positive `μ`-measure. -/
theorem exists_strictMono_measure_biInter_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    {I : Set ℕ} (hI : I.Infinite) {c : ℝ} (hc : 0 < c) (hmeas : ∀ n ∈ I, c ≤ μ.real (A n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, φ k ∈ I) ∧ ∀ N : ℕ, 0 < μ (⋂ j ≤ N, A (φ j)) := by
  classical
  let Inv (E : Set α) (J : Set ℕ) : Prop := J.Infinite ∧ ∃ d > 0, ∀ n ∈ J, d ≤ μ.real (E ∩ A n)
  have h_step (E : Set α) (J : Set ℕ) (hEJ : Inv E J) :
      ∃ m ∈ J, ∃ J' : Set ℕ, (∀ n ∈ J', n ∈ J ∧ m < n) ∧ Inv (E ∩ A m) J' := by
    obtain ⟨hJinf, d, hd, hdJ⟩ := hEJ
    obtain ⟨m, hmJ, c', hc', J', hJ'inf, hJ'sub, hJ'meas⟩ :=
      exists_infinite_heavy_inter hA hJinf hd hdJ
    exact ⟨m, hmJ, J', hJ'sub, hJ'inf, c', hc', hJ'meas⟩
  let next (p : Set α × Set ℕ) : ℕ × Set α × Set ℕ :=
    if hp : Inv p.1 p.2 then
      ((h_step p.1 p.2 hp).choose, p.1 ∩ A (h_step p.1 p.2 hp).choose,
        (h_step p.1 p.2 hp).choose_spec.2.choose)
    else (0, ∅, ∅)
  let state : ℕ → Set α × Set ℕ := Nat.rec (univ, I) fun _ p ↦ ((next p).2.1, (next p).2.2)
  let φ (k : ℕ) : ℕ := (next (state k)).1
  have hInv (k : ℕ) : Inv (state k).1 (state k).2 := by
    induction k with
    | zero =>
      refine ⟨hI, c, hc, fun n hn ↦ ?_⟩
      change c ≤ μ.real (univ ∩ A n)
      simpa only [univ_inter] using hmeas n hn
    | succ k ih =>
      change Inv (next (state k)).2.1 (next (state k)).2.2
      simp only [next, ih, ↓reduceDIte]
      exact (h_step (state k).1 (state k).2 ih).choose_spec.2.choose_spec.2
  have hspec (k : ℕ) : φ k ∈ (state k).2 ∧ (state (k + 1)).1 = (state k).1 ∩ A (φ k) ∧
      ∀ n ∈ (state (k + 1)).2, n ∈ (state k).2 ∧ φ k < n := by
    have ih := hInv k
    have hφ : φ k = (h_step (state k).1 (state k).2 ih).choose := by
      simp only [φ, next, ih, ↓reduceDIte]
    have hE : (state (k + 1)).1 = (state k).1 ∩ A (φ k) := by
      change (next (state k)).2.1 = _; simp only [next, ih, ↓reduceDIte, hφ]
    have hJ : (state (k + 1)).2 = (h_step (state k).1 (state k).2 ih).choose_spec.2.choose := by
      change (next (state k)).2.2 = _; simp only [next, ih, ↓reduceDIte]
    refine ⟨?_, hE, ?_⟩
    · rw [hφ]; exact (h_step (state k).1 (state k).2 ih).choose_spec.1
    · rw [hJ, hφ]; exact (h_step (state k).1 (state k).2 ih).choose_spec.2.choose_spec.1
  have hsubI (k : ℕ) : (state k).2 ⊆ I := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact fun n hn ↦ ih ((hspec k).2.2 n hn).1
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ ((hspec k).2.2 (φ (k + 1)) (hspec (k + 1)).1).2
  have hstate_sub (N : ℕ) : (state (N + 1)).1 ⊆ ⋂ j ≤ N, A (φ j) := by
    induction N with
    | zero =>
      rw [(hspec 0).2.1]; change univ ∩ A (φ 0) ⊆ _; rw [univ_inter]
      exact subset_iInter₂ fun j hj ↦ by rw [Nat.le_zero.1 hj]
    | succ N ih =>
      rw [(hspec (N + 1)).2.1]
      refine subset_iInter₂ fun j hj ↦ ?_
      rcases Nat.of_le_succ hj with hjN | rfl
      · exact inter_subset_left.trans (ih.trans (iInter₂_subset j hjN))
      · exact inter_subset_right
  refine ⟨φ, hφ_mono, fun k ↦ hsubI k (hspec k).1, fun N ↦ ?_⟩
  obtain ⟨hJinf, d, hd, hdJ⟩ := hInv (N + 1)
  obtain ⟨n₁, hn₁⟩ := hJinf.nonempty
  have hreal_pos : 0 < μ.real (state (N + 1)).1 :=
    hd.trans_le ((hdJ n₁ hn₁).trans (measureReal_mono inter_subset_left (measure_ne_top μ _)))
  have hne : μ (state (N + 1)).1 ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hreal_pos
  exact (pos_iff_ne_zero.2 hne).trans_le (measure_mono (hstate_sub N))

/-- One-sided superlevel helper for Brace's lemma: if `(u n)` is weakly null in `Lp ℝ ∞ μ` on a
finite measure space, then `μ {a | ε ≤ u n a} → 0` for every `ε > 0`. -/
private lemma tendsto_measure_ge_of_tendsto_toWeakSpace_top_one_sided {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → Lp ℝ ∞ μ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (u n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {a | ε ≤ (u n : α → ℝ) a}) atTop (𝓝 0) := by
  set A : ℕ → Set α := fun n ↦ {a | ε ≤ (u n : α → ℝ) a}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_le measurable_const (Lp.stronglyMeasurable (u n)).measurable
  suffices hreal : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 0) by
    have hconv := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hconv
    exact hconv.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top μ (A n))
  by_contra hnot
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hfreq_ge : ∃ᶠ n in atTop, δ ≤ μ.real (A n) := hfreq.mono fun n hn ↦ by
    by_contra! hlt
    exact hn (hball (by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hlt))
  set I : Set ℕ := {n | δ ≤ μ.real (A n)}
  have hI : I.Infinite := Set.infinite_iff_exists_gt.2 fun a ↦ by
    obtain ⟨b, hab, hb⟩ := (frequently_atTop'.1 hfreq_ge) a; exact ⟨b, hb, hab⟩
  obtain ⟨φ, hφ, -, hpos⟩ := exists_strictMono_measure_biInter_pos hA hI hδ fun n hn ↦ hn
  have huφ : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (u (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ ∞ μ) 0)) := by rw [map_zero]; exact hu.comp hφ.tendsto_atTop
  obtain ⟨s, w, hw_nonneg, hw_sum, hnorm⟩ :=
    TauCeti.exists_sum_smul_mem_of_tendsto_weak huφ 0 (Metric.ball_mem_nhds 0 (half_pos hε))
  simp only [zero_add, Metric.mem_ball, dist_zero_right] at hnorm
  have hs_ne : s.Nonempty := by
    by_contra hs_empty
    rw [Finset.not_nonempty_iff_eq_empty.1 hs_empty, Finset.sum_empty] at hw_sum
    exact zero_ne_one hw_sum
  set N : ℕ := s.max' hs_ne
  set g : Lp ℝ ∞ μ := ∑ i ∈ s, w i • u (φ i)
  have hg_coe : ∀ᵐ a ∂μ, (g : α → ℝ) a = ∑ i ∈ s, w i * (u (φ i) : α → ℝ) a := by
    have hfn (t : Finset ℕ) : ∀ᵐ a ∂μ,
        ((∑ i ∈ t, w i • u (φ i) : Lp ℝ ∞ μ) : α → ℝ) a = ∑ i ∈ t, w i * (u (φ i) : α → ℝ) a := by
      classical
      induction t using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ ∞ μ] with a ha
        rw [Finset.sum_empty, ha, Pi.zero_apply, Finset.sum_empty]
      | insert i t hit ih =>
        filter_upwards [Lp.coeFn_add (w i • u (φ i)) (∑ j ∈ t, w j • u (φ j)),
          Lp.coeFn_smul (w i) (u (φ i)), ih] with a hadd hsmul hsum
        rw [Finset.sum_insert hit, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum,
          Finset.sum_insert hit]
    exact hfn s
  have hae_lt : ∀ᵐ a ∂μ, ∑ i ∈ s, w i * (u (φ i) : α → ℝ) a < ε / 2 := by
    filter_upwards [hg_coe, Lp.ae_norm_le_norm_top g] with a hga hgnorm
    exact (hga.symm.trans_le ((le_abs_self _).trans hgnorm)).trans_lt hnorm
  set B : Set α := ⋂ j ≤ N, A (φ j)
  have hB_ae : ¬ (∀ᵐ a ∂μ, a ∉ B) := measure_eq_zero_iff_ae_notMem.not.1 (hpos N).ne'
  have hex : ∃ a ∈ B, ∑ i ∈ s, w i * (u (φ i) : α → ℝ) a < ε / 2 := by
    by_contra! hall
    exact hB_ae (hae_lt.mono fun a ha hBa ↦ (hall a hBa).not_gt ha)
  obtain ⟨a, haB, halt⟩ := hex
  have hge : ε ≤ ∑ i ∈ s, w i * (u (φ i) : α → ℝ) a := by
    calc ε = (∑ i ∈ s, w i) * ε := by rw [hw_sum, one_mul]
      _ = ∑ i ∈ s, w i * ε := Finset.sum_mul s w ε
      _ ≤ ∑ i ∈ s, w i * (u (φ i) : α → ℝ) a := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (mem_iInter₂.1 haB i (Finset.le_max' s i hi)) (hw_nonneg i hi)
  linarith

/-- **Brace's lemma** (superlevel form): on a finite measure space `(α, μ)`, if a sequence
`h : ℕ → Lp ℝ ∞ μ` converges weakly to `0`, then `μ {a | ε ≤ ‖h n a‖} → 0` for every `ε > 0`. -/
theorem tendsto_measure_ge_of_tendsto_toWeakSpace_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → Lp ℝ ∞ μ}
    (hh : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (h n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {a | ε ≤ ‖(h n : α → ℝ) a‖}) atTop (𝓝 0) := by
  have hh_neg : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (-h n)) atTop (𝓝 0) := by
    simpa only [map_neg, neg_zero] using hh.neg
  have hpos := tendsto_measure_ge_of_tendsto_toWeakSpace_top_one_sided hh hε
  have hneg := tendsto_measure_ge_of_tendsto_toWeakSpace_top_one_sided hh_neg hε
  have hsum : Tendsto (fun n ↦ μ {a | ε ≤ (h n : α → ℝ) a} +
      μ {a | ε ≤ ((-h n : Lp ℝ ∞ μ) : α → ℝ) a}) atTop (𝓝 0) := by simpa using hpos.add hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  set Nn : Set α := {a | ((-h n : Lp ℝ ∞ μ) : α → ℝ) a ≠ -(h n : α → ℝ) a}
  have hNn : μ Nn = 0 := Lp.coeFn_neg (h n)
  have hsub : {a | ε ≤ ‖(h n : α → ℝ) a‖} ⊆
      ({a | ε ≤ (h n : α → ℝ) a} ∪ {a | ε ≤ ((-h n : Lp ℝ ∞ μ) : α → ℝ) a}) ∪ Nn := fun a ha ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, le_abs] at ha
    by_cases haN : a ∈ Nn
    · exact Or.inr haN
    · rw [mem_ofPred_eq, not_not] at haN
      exact ha.elim (Or.inl ∘ Or.inl) fun ha2 ↦
        Or.inl (Or.inr (by rw [mem_ofPred_eq, haN]; exact ha2))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (by rw [hNn, add_zero]; exact measure_union_le _ _))

/-- **Brace's lemma** (`TendstoInMeasure` form): on a finite measure space `(α, μ)`, every weakly
null sequence in `Lp ℝ ∞ μ` converges to `0` in `μ`-measure. -/
theorem tendstoInMeasure_zero_of_tendsto_toWeakSpace_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → Lp ℝ ∞ μ}
    (hh : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (h n)) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ↦ (h n : α → ℝ)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero] using tendsto_measure_ge_of_tendsto_toWeakSpace_top hh hε

/-- On a finite measure space `(α, μ)`, every weakly null sequence in `Lp ℝ ∞ μ` converges to `0`
in `L¹(μ)` norm: `∫ a, ‖h n a‖ ∂μ → 0`. -/
theorem tendsto_L1_norm_of_tendsto_toWeakSpace_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → Lp ℝ ∞ μ}
    (hh : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (h n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ a, ‖(h n : α → ℝ) a‖ ∂μ) atTop (𝓝 0) := by
  -- Step 1: Bound `‖h n‖_∞ ≤ M` uniformly and split the integral at threshold `r`.
  obtain ⟨M, hM_nonneg, hM⟩ := exists_nonneg_norm_le_of_tendsto_toWeakSpace_zero hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r : ℝ := ε / (2 * (μ.real univ + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hmeas_tendsto : Tendsto (fun n ↦ μ.real {a | r ≤ ‖(h n : α → ℝ) a‖}) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_measure_ge_of_tendsto_toWeakSpace_top hh hr)
  have hM_tendsto : Tendsto (fun n ↦ M * μ.real {a | r ≤ ‖(h n : α → ℝ) a‖}) atTop (𝓝 0) := by
    simpa using hmeas_tendsto.const_mul M
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hM_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  -- Step 2: Majorize `‖h n‖` by `r + M · 1_{‖h n‖ ≥ r}` and integrate.
  set S : Set α := {a | r ≤ ‖(h n : α → ℝ) a‖}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (h n)).measurable.norm
  have hint_h : Integrable (fun a ↦ ‖(h n : α → ℝ) a‖) μ :=
    ((Lp.memLp (h n)).integrable le_top).norm
  have hint_maj : Integrable (fun a ↦ r + M * S.indicator (1 : α → ℝ) a) μ :=
    (integrable_const r).add (((integrable_const (1 : ℝ)).indicator hS).const_mul M)
  have hae_le : ∀ᵐ a ∂μ, ‖(h n : α → ℝ) a‖ ≤ r + M * S.indicator (1 : α → ℝ) a := by
    filter_upwards [Lp.ae_norm_le_norm_top (h n)] with a ha
    by_cases haS : a ∈ S
    · simp only [haS, indicator_of_mem, Pi.one_apply, mul_one]; linarith [ha.trans (hM n), hr]
    · simp only [haS, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
      exact le_of_not_ge haS
  have hint_le : ∫ a, ‖(h n : α → ℝ) a‖ ∂μ ≤ r * μ.real univ + M * μ.real S := by
    calc ∫ a, ‖(h n : α → ℝ) a‖ ∂μ
        ≤ ∫ a, (r + M * S.indicator (1 : α → ℝ) a) ∂μ := integral_mono_ae hint_h hint_maj hae_le
      _ = (∫ _a, r ∂μ) + ∫ a, M * S.indicator (1 : α → ℝ) a ∂μ :=
          integral_add (integrable_const r) (((integrable_const (1 : ℝ)).indicator hS).const_mul M)
      _ = r * μ.real univ + M * μ.real S := by
          rw [integral_const, smul_eq_mul, mul_comm (μ.real univ) r, integral_const_mul,
            integral_indicator_one hS]
  have hr_lt : r * μ.real univ < ε / 2 := by
    have hden : 0 < 2 * (μ.real univ + 1) := by positivity
    rw [show r * μ.real univ = ε * μ.real univ / (2 * (μ.real univ + 1)) from div_mul_eq_mul_div ..,
      div_lt_div_iff₀ hden two_pos]
    nlinarith [measureReal_nonneg (μ := μ) (s := univ)]
  have hMS_lt : M * μ.real S < ε / 2 := by
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_nonneg measureReal_nonneg)] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  linarith

/-- On a finite measure space `(α, μ)`, the canonical inclusion `L^∞(μ) →L[ℝ] L¹(μ)` is a
Dunford–Pettis operator. -/
theorem isDunfordPettis_LpToL1CLM_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    (Lp.ofExponentLEL (ν := μ) ℝ ℝ (le_top : (1 : ℝ≥0∞) ≤ ∞)).IsDunfordPettis := by
  refine ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.2 fun h hh ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_L1_norm_of_tendsto_toWeakSpace_top hh).congr fun n ↦ ?_
  rw [sub_zero, L1.norm_eq_integral_norm, Lp.coeFn_ofExponentLEL]

end Brace

section FiniteMeasure

/-- **Dunford–Pettis theorem for `L¹(μ)` on finite measure spaces**: if `μ` is a finite measure on
`α`, then `Lp ℝ 1 μ` has the Dunford–Pettis property. -/
theorem hasDunfordPettisProperty_one_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    TauCeti.HasDunfordPettisProperty ℝ (Lp ℝ 1 μ) := by
  refine TauCeti.hasDunfordPettisProperty_iff.2 fun x f hx hf ↦ ?_
  -- Step 1: Extract uniform integrability of `(x n)` and Riesz dual densities `h n ∈ L^∞(μ)`.
  set A : Set (Lp ℝ 1 μ) := insert 0 (range x)
  have hK : IsCompact (toWeakSpace ℝ (Lp ℝ 1 μ) '' A) := by
    rw [image_insert_eq, map_zero, ← range_comp]; exact hx.isCompact_insert_range
  have hUI : UniformIntegrable (fun g : A ↦ (g : α → ℝ)) 1 μ :=
    uniformIntegrable_of_isCompact_closure_toWeakSpace (by rwa [hK.isClosed.closure_eq])
  let e := (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).symm.toContinuousLinearEquiv.toContinuousLinearMap
  set h : ℕ → Lp ℝ ∞ μ := fun n ↦ (dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).symm (f n)
  have hh : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ ∞ μ) (h n)) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_map e hf
  have hL1 : Tendsto (fun n ↦ ∫ a, ‖(h n : α → ℝ) a‖ ∂μ) atTop (𝓝 0) :=
    tendsto_L1_norm_of_tendsto_toWeakSpace_top hh
  obtain ⟨M, hM_nonneg, hM⟩ := exists_nonneg_norm_le_of_tendsto_toWeakSpace_zero hh
  -- Step 2: Truncate `(x n)` at uniform-integrability level `C` and bound `‖f n (x n)‖`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ : ℝ := ε / (2 * (M + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨C, hC⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε₁)
  have hC_tendsto : Tendsto (fun n ↦ (C : ℝ) * ∫ a, ‖(h n : α → ℝ) a‖ ∂μ) atTop (𝓝 0) := by
    simpa using hL1.const_mul (C : ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hC_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  set T : Set α := {a | C ≤ ‖(x n : α → ℝ) a‖₊}
  have hT_meas : MeasurableSet T :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (x n)).measurable.nnNorm
  have htail_int : ∫ a, ‖T.indicator (x n : α → ℝ) a‖ ∂μ ≤ ε₁ := by
    have hsm : AEStronglyMeasurable (T.indicator (x n : α → ℝ)) μ :=
      (Lp.aestronglyMeasurable (x n)).indicator hT_meas
    rw [integral_norm_eq_lintegral_eNorm hsm, ← eLpNorm_one_eq_lintegral_eNorm hsm]
    exact ENNReal.toReal_le_of_le_ofReal hε₁.le (hC ⟨x n, mem_insert_of_mem 0 (mem_range_self n)⟩)
  have hint_h : Integrable (fun a ↦ ‖(h n : α → ℝ) a‖) μ :=
    ((Lp.memLp (h n)).integrable le_top).norm
  have hint_tail : Integrable (fun a ↦ ‖T.indicator (x n : α → ℝ) a‖) μ :=
    ((L1.integrable_coeFn (x n)).indicator hT_meas).norm
  have hae_prod : ∀ᵐ a ∂μ, ‖(h n : α → ℝ) a * (x n : α → ℝ) a‖ ≤
      (C : ℝ) * ‖(h n : α → ℝ) a‖ + M * ‖T.indicator (x n : α → ℝ) a‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top (h n)] with a ha
    rw [norm_mul]
    by_cases haT : a ∈ T
    · rw [indicator_of_mem haT]
      linarith [mul_le_mul_of_nonneg_right (ha.trans (hM n)) (norm_nonneg ((x n : α → ℝ) a)),
        mul_nonneg C.coe_nonneg (norm_nonneg ((h n : α → ℝ) a))]
    · rw [show ‖T.indicator (x n : α → ℝ) a‖ = 0 by simp [haT], mul_zero, add_zero]
      have hlt : ‖(x n : α → ℝ) a‖ ≤ (C : ℝ) := by exact_mod_cast (not_le.1 haT).le
      exact (mul_le_mul_of_nonneg_left hlt (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hnorm_le : ‖f n (x n)‖ ≤ (C : ℝ) * (∫ a, ‖(h n : α → ℝ) a‖ ∂μ) + M * ε₁ := by
    rw [← integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top (f n) (x n)]
    refine (norm_integral_le_of_norm_le ((hint_h.const_mul _).add (hint_tail.const_mul _))
      hae_prod).trans ?_
    rw [integral_add' (hint_h.const_mul _) (hint_tail.const_mul _), integral_const_mul,
      integral_const_mul]
    gcongr
  have hC_lt : (C : ℝ) * (∫ a, ‖(h n : α → ℝ) a‖ ∂μ) < ε / 2 := by
    have hdist := hN n hn
    have hnonneg : 0 ≤ (C : ℝ) * ∫ a, ‖(h n : α → ℝ) a‖ ∂μ :=
      mul_nonneg C.coe_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
  have hM_lt : M * ε₁ < ε / 2 := by
    have hden : 0 < 2 * (M + 1) := by positivity
    rw [show M * ε₁ = M * ε / (2 * (M + 1)) from (mul_div_assoc M ε (2 * (M + 1))).symm,
      div_lt_div_iff₀ hden two_pos]
    nlinarith
  rw [dist_zero_right]
  linarith

end FiniteMeasure

section ArbitraryMeasure

universe u

/-- Given measurable sets `C m` of finite `μ`-measure, the dyadic Radon–Nikodym weight
`w a = ∑' m, (C m).indicator (fun _ ↦ c m) a` with
`c m = (2 ^ (m + 1) * ((μ (C m)).toNNReal + 1))⁻¹` is measurable, integrates to `< ∞`, and is
strictly positive on every `C m`. -/
private lemma exists_dyadic_weight_of_measure_ne_top {α : Type u} [MeasurableSpace α]
    (μ : Measure α) {C : ℕ → Set α} (hC_meas : ∀ m, MeasurableSet (C m))
    (hC_fin : ∀ m, μ (C m) ≠ ∞) :
    ∃ w : α → ℝ≥0, Measurable w ∧ IsFiniteMeasure (μ.withDensity (fun a ↦ (w a : ℝ≥0∞))) ∧
      ∀ m a, a ∈ C m → w a ≠ 0 := by
  let c (m : ℕ) : ℝ≥0 := ((2 : ℝ≥0) ^ (m + 1) * ((μ (C m)).toNNReal + 1))⁻¹
  have hc_pos (m : ℕ) : 0 < c m := inv_pos.2 (mul_pos (pow_pos two_pos _) (by positivity))
  have hc_le (m : ℕ) : c m ≤ ((2 : ℝ≥0)⁻¹) ^ (m + 1) := by
    rw [inv_pow]
    refine inv_anti₀ (pow_pos two_pos _) ?_
    calc (2 : ℝ≥0) ^ (m + 1) = (2 : ℝ≥0) ^ (m + 1) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ≥0) ^ (m + 1) * ((μ (C m)).toNNReal + 1) := by gcongr; exact le_add_self
  have hsum_geom : Summable (fun m : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ (m + 1)) := by
    have hreal : Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ (m + 1)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        (add_left_injective 1)
    exact NNReal.summable_coe.1 (by simpa using hreal)
  have hsum_ind (a : α) : Summable (fun m : ℕ ↦ (C m).indicator (fun _ ↦ c m) a) :=
    NNReal.summable_of_le (fun m ↦ (indicator_le_self' (fun _ _ ↦ zero_le) a).trans (hc_le m))
      hsum_geom
  let w : α → ℝ≥0 := fun a ↦ ∑' m, (C m).indicator (fun _ ↦ c m) a
  have hw_meas : Measurable w := Measurable.tsum fun m ↦ measurable_const.indicator (hC_meas m)
  refine ⟨w, hw_meas, isFiniteMeasure_withDensity ?_, fun m a ha hwa ↦ ?_⟩
  · have h_coe (a : α) : (w a : ℝ≥0∞) = ∑' m, (C m).indicator (fun _ ↦ (c m : ℝ≥0∞)) a := by
      rw [ENNReal.coe_tsum (hsum_ind a)]
      exact tsum_congr fun m ↦ by by_cases ha : a ∈ C m <;> simp [ha]
    simp_rw [h_coe]
    rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hC_meas m)).aemeasurable]
    have hterm : (fun m ↦ ∫⁻ a, (C m).indicator (fun _ ↦ (c m : ℝ≥0∞)) a ∂μ) ≤
        fun m ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := fun m ↦ by
      dsimp only
      rw [lintegral_indicator_const (hC_meas m), (ENNReal.coe_toNNReal (hC_fin m)).symm,
        ← ENNReal.coe_mul]
      have hnn : c m * (μ (C m)).toNNReal ≤ ((2 : ℝ≥0)⁻¹) ^ (m + 1) := by
        rw [inv_pow]
        calc c m * (μ (C m)).toNNReal ≤ c m * ((μ (C m)).toNNReal + 1) := by
              gcongr; exact le_self_add
          _ = ((2 : ℝ≥0) ^ (m + 1))⁻¹ := by
              simp only [c, mul_inv]; rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      exact (ENNReal.coe_le_coe.2 hnn).trans_eq (by simp [ENNReal.inv_pow])
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
    have hcoe_tsum : (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)) =
        ((∑' m : ℕ, ((2 : ℝ≥0)⁻¹) ^ (m + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_tsum hsum_geom]; simp [ENNReal.inv_pow]
    rw [hcoe_tsum]; exact ENNReal.coe_ne_top
  · have hle_w : c m ≤ w a := by
      simpa only [ha, indicator_of_mem] using (hsum_ind a).le_tsum m fun _ _ ↦ zero_le
    exact (hc_pos m).ne' (le_antisymm (hwa ▸ hle_w) zero_le)

/-- For any measure space `(α, μ)` and any sequence `x : ℕ → Lp ℝ 1 μ`, there exist a measure `ν`
on `α`, a contractive continuous linear map `P : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 ν`, and a linear isometry
`ι : Lp ℝ 1 ν →ₗᵢ[ℝ] Lp ℝ 1 μ` such that `ν` is a finite measure, `‖P‖ ≤ 1`, and
`ι (P (x n)) = x n` for every `n : ℕ`. -/
theorem exists_isFiniteMeasure_retraction_of_seq {α : Type u} [MeasurableSpace α]
    (μ : Measure α) (x : ℕ → Lp ℝ 1 μ) :
    ∃ (ν : Measure α) (P : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 ν) (ι : Lp ℝ 1 ν →ₗᵢ[ℝ] Lp ℝ 1 μ),
      IsFiniteMeasure ν ∧ ‖P‖ ≤ 1 ∧ ∀ n, ι (P (x n)) = x n := by
  -- Step 1: Cover the supports of `(x n)` by finite-measure superlevel sets and weight them.
  set C : ℕ → Set α := fun m ↦
    {a | (1 : ℝ) / ((m.unpair.2 : ℝ) + 1) ≤ ‖(x m.unpair.1 : α → ℝ) a‖}
  have hC_meas (m : ℕ) : MeasurableSet (C m) :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (x m.unpair.1)).measurable.norm
  have hC_fin (m : ℕ) : μ (C m) ≠ ∞ := by
    set n := m.unpair.1; set k := m.unpair.2
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have hsub : C m ⊆ {a | ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) ≤ ‖(x n : α → ℝ) a‖ₑ} :=
      fun a ha ↦ by rw [mem_ofPred_eq, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ha
    have hmarkov := (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable (x n)).eNorm _)
    have hlt_top : ∫⁻ a, ‖(x n : α → ℝ) a‖ₑ ∂μ < ∞ := by
      rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (x n))]
      exact Lp.eLpNorm_lt_top (x n)
    intro htop
    rw [htop, ENNReal.mul_top hpos.ne'] at hmarkov
    exact hlt_top.ne (top_unique hmarkov)
  obtain ⟨w, hw_meas, hν_fin, hw_pos⟩ := exists_dyadic_weight_of_measure_ne_top μ hC_meas hC_fin
  -- Step 2: Build the isometry `ι : L¹(ν) →ₗᵢ L¹(μ)` and contraction `P : L¹(μ) →L L¹(ν)`.
  set ν : Measure α := μ.withDensity (fun a ↦ (w a : ℝ≥0∞))
  let ι : Lp ℝ 1 ν →ₗᵢ[ℝ] Lp ℝ 1 μ := withDensitySMulLI μ hw_meas
  set U : Set α := {a | w a ≠ 0}
  have hU_meas : MeasurableSet U := (hw_meas (measurableSet_singleton 0)).compl
  let wInv : α → ℝ≥0 := fun a ↦ (w a)⁻¹
  have hw_mul_inv (a : α) (r : ℝ) :
      (w a : ℝ) • ((wInv a : ℝ) • r) = U.indicator (fun _ ↦ r) a := by
    by_cases ha : w a = 0
    · have haU : a ∉ U := by simp [U, ha]
      simp [wInv, ha, haU]
    · have haU : a ∈ U := ha
      have h1 : (w a : ℝ) * (w a : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast ha)
      rw [indicator_of_mem haU]; simp only [wInv, NNReal.coe_inv, smul_eq_mul]
      rw [← mul_assoc, h1, one_mul]
  have hMem (g : Lp ℝ 1 μ) : MemLp (fun a ↦ (wInv a : ℝ) • (g : α → ℝ) a) 1 ν := by
    rw [memLp_one_iff_integrable, integrable_withDensity_iff_integrable_coe_smul hw_meas]
    have heq : (fun a ↦ (w a : ℝ) • (wInv a : ℝ) • (g : α → ℝ) a) = U.indicator (g : α → ℝ) := by
      ext a; rw [hw_mul_inv]; by_cases ha : a ∈ U <;> simp [ha]
    rw [heq]; exact (L1.integrable_coeFn g).indicator hU_meas
  let P₀ (g : Lp ℝ 1 μ) : Lp ℝ 1 ν := (hMem g).toLp (fun a ↦ (wInv a : ℝ) • (g : α → ℝ) a)
  have hιP₀ (g : Lp ℝ 1 μ) : ∀ᵐ a ∂μ, (ι (P₀ g) : α → ℝ) a = U.indicator (g : α → ℝ) a := by
    filter_upwards [(memL1_smul_of_L1_withDensity hw_meas (P₀ g)).coeFn_toLp,
      (ae_withDensity_iff hw_meas.coe_nnreal_ennreal).1 (hMem g).coeFn_toLp] with a hι hP
    dsimp only [ι]
    rw [withDensitySMulLI_apply, hι]
    by_cases ha : w a = 0
    · have haU : a ∉ U := by simp [U, ha]
      simp [ha, haU]
    · rw [NNReal.smul_def, hP (ENNReal.coe_ne_zero.2 ha), hw_mul_inv]
      by_cases haU : a ∈ U <;> simp [haU]
  let P_lin : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 ν :=
    { toFun := P₀
      map_add' := fun g₁ g₂ ↦ ι.injective <| by
        rw [map_add]; refine Lp.ext ?_
        filter_upwards [hιP₀ (g₁ + g₂), Lp.coeFn_add (ι (P₀ g₁)) (ι (P₀ g₂)),
          hιP₀ g₁, hιP₀ g₂, Lp.coeFn_add g₁ g₂] with a h12 hadd h1 h2 hg
        rw [h12, hadd, Pi.add_apply, h1, h2]
        by_cases ha : a ∈ U
        · simp only [ha, indicator_of_mem]; rw [hg, Pi.add_apply]
        · simp only [ha, not_false_eq_true, indicator_of_notMem, add_zero]
      map_smul' := fun r g ↦ ι.injective <| by
        rw [map_smul]; refine Lp.ext ?_
        filter_upwards [hιP₀ (r • g), Lp.coeFn_smul r (ι (P₀ g)),
          hιP₀ g, Lp.coeFn_smul r g] with a hrg hsmul hg1 hg2
        rw [RingHom.id_apply, hrg, hsmul, Pi.smul_apply, hg1]
        by_cases ha : a ∈ U
        · simp only [ha, indicator_of_mem]; rw [hg2, Pi.smul_apply]
        · simp only [ha, not_false_eq_true, indicator_of_notMem, smul_zero] }
  have hP_norm (g : Lp ℝ 1 μ) : ‖P_lin g‖ ≤ 1 * ‖g‖ := by
    rw [one_mul, ← ι.norm_map (P_lin g)]; refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hιP₀ g] with a ha
    change ‖(ι (P₀ g) : α → ℝ) a‖ ≤ ‖(g : α → ℝ) a‖
    rw [ha]; exact norm_indicator_le_norm_self (g : α → ℝ) a
  -- Step 3: Verify `ι (P (x n)) = x n` since `U` contains the support of every `x n`.
  let P : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 ν := P_lin.mkContinuous 1 hP_norm
  refine ⟨ν, P, ι, hν_fin, P_lin.mkContinuous_norm_le zero_le_one hP_norm, fun n ↦ Lp.ext ?_⟩
  filter_upwards [hιP₀ (x n)] with a ha
  change (ι (P₀ (x n)) : α → ℝ) a = (x n : α → ℝ) a
  rw [ha]
  by_cases haU : a ∈ U
  · exact indicator_of_mem haU _
  · rw [indicator_of_notMem haU]
    by_contra hx_ne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (Ne.symm hx_ne))
    have haC : a ∈ C (Nat.pair n k) := by
      simp only [C, Nat.unpair_pair, mem_ofPred_eq]; exact hk.le
    exact haU (hw_pos (Nat.pair n k) a haC)

/-- **Dunford–Pettis theorem for `L¹(μ)` on arbitrary measure spaces**: for every measure space
`(α, μ)` (with no finiteness or `σ`-finiteness assumption), `Lp ℝ 1 μ` has the Dunford–Pettis
property. -/
theorem hasDunfordPettisProperty_one {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    TauCeti.HasDunfordPettisProperty ℝ (Lp ℝ 1 μ) := by
  rw [TauCeti.hasDunfordPettisProperty_def]
  intro F _ _ _ T hT
  refine ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.2 fun x hx ↦ ?_
  obtain ⟨ν, P, ι, hν, -, hretract⟩ := exists_isFiniteMeasure_retraction_of_seq μ x
  have : IsFiniteMeasure ν := hν
  have hPx : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 ν) (P (x n))) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_map P hx
  have hTι_dp : (T.comp ι.toContinuousLinearMap).IsDunfordPettis :=
    (hasDunfordPettisProperty_one_of_isFiniteMeasure ν).isDunfordPettis
      (hT.comp_clm ι.toContinuousLinearMap)
  refine (ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hTι_dp hPx).congr fun n ↦ ?_
  simp [ContinuousLinearMap.comp_apply, hretract n]

end ArbitraryMeasure

end MeasureTheory.Lp

namespace ContinuousLinearMap.IsWeaklyCompact

open MeasureTheory

/-- Every weakly compact continuous linear operator from `Lp ℝ 1 μ` into a real normed space `F`
(on an arbitrary measure space `(α, μ)`, with `F` in any universe and not assumed complete) is a
Dunford–Pettis operator. -/
theorem isDunfordPettis_Lp_one
    {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Lp ℝ 1 μ →L[ℝ] F}
    (hT : T.IsWeaklyCompact) : T.IsDunfordPettis :=
  (MeasureTheory.Lp.hasDunfordPettisProperty_one μ).isDunfordPettis hT

end ContinuousLinearMap.IsWeaklyCompact

namespace MeasureTheory.Lp

section Examples

/-- For any nonzero exponent `p`, `Lp ℝ p (Measure.count : Measure ℕ)` is `[Nontrivial]`. -/
theorem nontrivial_Lp_count_nat {p : ℝ≥0∞} (hp : p ≠ 0) :
    Nontrivial (Lp ℝ p (Measure.count : Measure ℕ)) := by
  refine ⟨⟨indicatorConstLp p (measurableSet_singleton 0) (by simp) (1 : ℝ), 0, ?_⟩⟩
  intro h
  have hnorm := congrArg norm h
  rw [norm_indicatorConstLp' hp (by simp), measureReal_def, Measure.count_singleton,
    ENNReal.toReal_one, Real.one_rpow, norm_one, mul_one, norm_zero] at hnorm
  exact one_ne_zero hnorm

/-- Counting measure on `ℕ` is not a finite measure. -/
theorem not_isFiniteMeasure_count_nat : ¬ IsFiniteMeasure (Measure.count : Measure ℕ) := by
  intro h
  have hlt := h.measure_univ_lt_top
  simp at hlt

/-- `Lp ℝ 1 (Measure.count : Measure ℕ)` is nontrivial, its underlying measure is not finite,
and it has the Dunford–Pettis property. -/
theorem hasDunfordPettisProperty_Lp_one_count_nat :
    Nontrivial (Lp ℝ 1 (Measure.count : Measure ℕ)) ∧
      ¬ IsFiniteMeasure (Measure.count : Measure ℕ) ∧
      TauCeti.HasDunfordPettisProperty ℝ (Lp ℝ 1 (Measure.count : Measure ℕ)) :=
  ⟨nontrivial_Lp_count_nat one_ne_zero, not_isFiniteMeasure_count_nat,
    hasDunfordPettisProperty_one (Measure.count : Measure ℕ)⟩

/-- Whenever `μ` carries a sequence of pairwise disjoint measurable sets of positive finite
measure, the Hilbert space `Lp ℝ 2 μ` is infinite-dimensional and hence does not have the
Dunford–Pettis property. -/
theorem not_hasDunfordPettisProperty_two_of_pairwise_disjoint {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (hpos : ∀ k, μ (A k) ≠ 0) (hfin : ∀ k, μ (A k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on A)) :
    ¬ TauCeti.HasDunfordPettisProperty ℝ (Lp ℝ 2 μ) := by
  rw [TauCeti.hasDunfordPettisProperty_iff_finiteDimensional_of_innerProductSpace]
  exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint hA hfin hpos hdisj

/-- `Lp ℝ 2 (Measure.count : Measure ℕ)` is nontrivial and does not have the Dunford–Pettis
property. -/
theorem not_hasDunfordPettisProperty_Lp_two_count_nat :
    Nontrivial (Lp ℝ 2 (Measure.count : Measure ℕ)) ∧
      ¬ TauCeti.HasDunfordPettisProperty ℝ (Lp ℝ 2 (Measure.count : Measure ℕ)) :=
  ⟨nontrivial_Lp_count_nat two_ne_zero,
    not_hasDunfordPettisProperty_two_of_pairwise_disjoint
      (A := fun k : ℕ ↦ ({k} : Set ℕ))
      (fun k ↦ measurableSet_singleton k)
      (fun k ↦ by simp)
      (fun k ↦ by simp)
      (fun _ _ h ↦ disjoint_singleton.2 h)⟩

end Examples

end MeasureTheory.Lp
