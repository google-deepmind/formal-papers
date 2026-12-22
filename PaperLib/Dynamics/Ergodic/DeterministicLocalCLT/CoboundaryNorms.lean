module

public import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.Defs
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Moment, Characteristic-Function, and `L²` Estimates for the Kosloff–Volný Coboundary Series

This module establishes the single-scale moment and characteristic-function identities, almost-sure
finite support, `L²` convergence, zero expectation, and uniform multi-regime Birkhoff-sum bounds
for the Kosloff–Volný coboundary series observable `kvObservable`:

1. **Single-scale moments and characteristic functions**: for `1 ≤ n`, `1 ≤ k`, and disjoint
   shifted blocks `n + kvScaleStep k - 1 ≤ kvScaleDelay k`, the Birkhoff sum
   `birkhoffSum T (kvCoboundaryTerm T fBar k) n` decomposes as a difference of two independent,
   identically distributed convolution blocks, yielding exact formulas for its second moment and
   characteristic function.
2. **Borel–Cantelli finite support and `L²` series properties**: geometric decay of
   `μ {x | kvCoboundaryTerm T fBar k x ≠ 0}` implies almost-sure finite support in `k`, full
   measurability of `kvObservable`, geometric `L²` norm decay of individual scales, `L²` partial-sum
   convergence, `MemLp (kvObservable T fBar) 2 μ`, and `∫ x, kvObservable T fBar x ∂μ = 0`.
3. **Uniform Birkhoff-sum bounds across all regimes**: telescoping along `min n (kvScaleDelay k)`
   yields pointwise and `L²` bounds valid simultaneously for `n ≤ kvScaleDelay k` and
   `n > kvScaleDelay k`.

## Main results

* `PaperLib.Dynamics.measurable_kvCoboundaryTerm`, `PaperLib.Dynamics.memLp_kvCoboundaryTerm`,
  `PaperLib.Dynamics.measurable_birkhoffSum_kvCoboundaryTerm`: measurability and `L²`
  integrability of single-scale coboundary terms and their Birkhoff sums.
* `PaperLib.Dynamics.integral_birkhoffSum_kvCoboundaryTerm_eq_zero`,
  `PaperLib.Dynamics.integral_birkhoffSum_kvCoboundaryTerm_sq`,
  `PaperLib.Dynamics.charFun_birkhoffSum_kvCoboundaryTerm`: single-scale mean, variance, and
  characteristic function identities.
* `PaperLib.Dynamics.measure_kvCoboundaryTerm_ne_zero_le`,
  `PaperLib.Dynamics.ae_finite_support_kvCoboundaryTerm`,
  `PaperLib.Dynamics.measurable_kvObservable`, `PaperLib.Dynamics.eLpNorm_kvCoboundaryTerm_le`,
  `PaperLib.Dynamics.eLpNorm_kvObservable_sub_partialSum_le`,
  `PaperLib.Dynamics.memLp_kvObservable`,
  `PaperLib.Dynamics.tendsto_eLpNorm_kvObservable_partialSum`,
  `PaperLib.Dynamics.integral_kvObservable_eq_zero`: Borel–Cantelli support finiteness, `L²`
  convergence, and zero mean of `kvObservable`.
* `PaperLib.Dynamics.norm_birkhoffSum_kvCoboundaryTerm_le`,
  `PaperLib.Dynamics.eLpNorm_birkhoffSum_kvCoboundaryTerm_le`: uniform pointwise and `L²` bounds
  on `birkhoffSum T (kvCoboundaryTerm T fBar k) n` across all `(n, k)`.

## References

* Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*,
  *Ann. Inst. H. Poincaré Probab. Statist.* **58** (2022), 548–566,
  doi:10.1214/21-AIHP1169.
* I. P. Cornfeld, S. V. Fomin, and Ya. G. Sinai, *Ergodic Theory*,
  Grundlehren der mathematischen Wissenschaften, Vol. 245, Springer, 1982,
  doi:10.1007/978-1-4615-6927-5.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section Measurability

variable {X : Type*} [MeasurableSpace X]

/-- Each coboundary term `kvCoboundaryTerm T fBar k` is measurable whenever `T` and each `fBar k`
(`1 ≤ k`) are measurable. -/
theorem measurable_kvCoboundaryTerm {T : X → X} {fBar : ℕ → X → ℤ}
    (hTm : Measurable T) (hfBar : ∀ k, 1 ≤ k → Measurable (fBar k)) (k : ℕ) :
    Measurable (kvCoboundaryTerm T fBar k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (funext (kvCoboundaryTerm_zero T fBar)).symm ▸ measurable_const
  · rw [funext (kvCoboundaryTerm_of_one_le T fBar hk)]
    exact Finset.measurable_sum _ fun j _ ↦ ((hfBar k hk).comp (hTm.iterate j)).sub
      ((hfBar k hk).comp (hTm.iterate (j + kvScaleDelay k)))

/-- The real-valued `n`-th Birkhoff sum of `kvCoboundaryTerm T fBar k` is measurable. -/
theorem measurable_birkhoffSum_kvCoboundaryTerm {μ : Measure X} {T : X → X}
    {fBar : ℕ → X → ℤ} (hTm : Measurable T) (hfBar : IsKVBlockSeq μ T fBar) (n k : ℕ) :
    Measurable (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) := by
  simp only [birkhoffSum, Int.cast_sum]
  exact Finset.measurable_sum _ fun m _ ↦ Measurable.of_discrete.comp
    ((measurable_kvCoboundaryTerm hTm hfBar.measurable_fBar k).comp (hTm.iterate m))

/-- The Kosloff–Volný observable `kvObservable T fBar = ∑' k, kvCoboundaryTerm T fBar k` is
measurable whenever `T` and each `fBar k` (`1 ≤ k`) are measurable. -/
theorem measurable_kvObservable {T : X → X} {fBar : ℕ → X → ℤ}
    (hTm : Measurable T) (hfBar : ∀ k, 1 ≤ k → Measurable (fBar k)) :
    Measurable (kvObservable T fBar) := by
  have hg := measurable_kvCoboundaryTerm hTm hfBar
  let E : Set X := ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k), {x | kvCoboundaryTerm T fBar k x = 0}
  have hE : MeasurableSet E := MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ (hg k) (measurableSet_singleton 0)
  have hval_notE : ∀ x, x ∉ E → kvObservable T fBar x = 0 := fun x hx ↦ by
    rw [kvObservable_def]
    refine tsum_eq_zero_of_not_summable fun hsum ↦ hx ?_
    have h0 := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop] at h0
    rcases h0 1 zero_lt_one with ⟨K, hK⟩
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦ ?_⟩
    have hd := hK k hk
    rw [Int.dist_eq, Int.cast_zero, sub_zero] at hd
    have ⟨h1, h2⟩ := abs_lt.mp (show |kvCoboundaryTerm T fBar k x| < 1 by exact_mod_cast hd)
    exact Set.mem_ofPred.mpr (by omega)
  refine measurable_to_countable' fun z ↦ ?_
  have hpre : kvObservable T fBar ⁻¹' {z} =
      (⋃ K : ℕ, (⋂ k : ℕ, ⋂ (_ : K ≤ k), {x | kvCoboundaryTerm T fBar k x = 0}) ∩
        {x | ∑ k ∈ Finset.range K, kvCoboundaryTerm T fBar k x = z}) ∪
      (if z = 0 then Eᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ E
    · rcases Set.mem_iUnion.mp hx with ⟨K0, hK0⟩
      have hK0' : ∀ k, K0 ≤ k → kvCoboundaryTerm T fBar k x = 0 := fun k hk ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp hK0 k) hk
      have hnot : x ∉ (if z = 0 then Eᶜ else ∅) := by split_ifs <;> simp [hx]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, hnot, or_false,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hfz ↦ ⟨K0, hK0', by rwa [kvObservable_def, tsum_eq_sum
          fun k hk ↦ hK0' k (not_lt.mp (Finset.mem_range.not.mp hk))] at hfz⟩,
        fun ⟨K, hK, hsumK⟩ ↦ by rw [kvObservable_def, tsum_eq_sum
          fun k hk ↦ hK k (not_lt.mp (Finset.mem_range.not.mp hk))]; exact hsumK⟩
    · have hnoK : ¬ ∃ K : ℕ, (∀ k, K ≤ k → kvCoboundaryTerm T fBar k x = 0) ∧
          ∑ k ∈ Finset.range K, kvCoboundaryTerm T fBar k x = z := fun ⟨K, hK, _⟩ ↦
        hx (Set.mem_iUnion.mpr ⟨K, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr (hK k)⟩)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hval_notE x hx, hnoK, false_or]
      by_cases hz : z = 0 <;> simp [hz, hx, Ne.symm]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun K ↦ MeasurableSet.inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hg k) (measurableSet_singleton 0))
    ((Finset.measurable_sum (Finset.range K) fun k _ ↦ hg k) (measurableSet_singleton z))) ?_
  split_ifs
  · exact hE.compl
  · exact MeasurableSet.empty

end Measurability

section TelescopingAndMoments

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}

private lemma sum_range_sub_shift (g : ℕ → ℝ) (n d : ℕ) :
    ∑ m ∈ Finset.range n, (g m - g (m + d)) =
      ∑ m ∈ Finset.range (min n d), (g m - g (m + max n d)) := by
  by_cases hnd : n ≤ d
  · simp [min_eq_left hnd, max_eq_right hnd]
  · push Not at hnd
    have hdn : d ≤ n := hnd.le
    rw [min_eq_right hdn, max_eq_left hdn, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ m ∈ Finset.range n, g m =
        ∑ m ∈ Finset.range d, g m + ∑ m ∈ Finset.range (n - d), g (m + d) := by
      conv_lhs => rw [show n = d + (n - d) by omega, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
    have h2 : ∑ m ∈ Finset.range n, g (m + d) =
        ∑ m ∈ Finset.range (n - d), g (m + d) + ∑ m ∈ Finset.range d, g (m + n) := by
      conv_lhs => rw [show n = (n - d) + d by omega, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [show n - d + m + d = m + n by omega]
    rw [h1, h2]
    ring

private def kvConvBlock (T : X → X) (fBar : ℕ → X → ℤ) (m k : ℕ) (x : X) : ℝ :=
  ∑ r ∈ Finset.range (m + kvScaleStep k - 1),
    (kvConvWeight m (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ)

omit [MeasurableSpace X] in
private lemma birkhoffSum_kvCoboundaryTerm_eq_min_sub_max {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (x : X) :
    ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ) =
      kvConvBlock T fBar (min n (kvScaleDelay k)) k x -
        kvConvBlock T fBar (min n (kvScaleDelay k)) k (T^[max n (kvScaleDelay k)] x) := by
  let d := kvScaleDelay k
  let p := kvScaleStep k
  let m0 := min n d
  let s0 := max n d
  have hm0 : 1 ≤ m0 := le_min hn (kvScaleDelay_pos k)
  have hp : 1 ≤ p := kvScaleStep_pos k
  simp only [birkhoffSum, kvCoboundaryTerm_of_one_le T fBar hk, Int.cast_sum, Int.cast_sub]
  rw [Finset.sum_comm]
  have htel : ∀ j ∈ Finset.range p,
      ∑ m ∈ Finset.range n,
        ((fBar k (T^[j] (T^[m] x)) : ℝ) - (fBar k (T^[j + d] (T^[m] x)) : ℝ)) =
      ∑ m ∈ Finset.range m0,
        ((fBar k (T^[m + j] x) : ℝ) - (fBar k (T^[m + j] (T^[s0] x)) : ℝ)) := fun j _ ↦ by
    let g : ℕ → ℝ := fun m ↦ (fBar k (T^[m + j] x) : ℝ)
    have hlhs : ∑ m ∈ Finset.range n,
        ((fBar k (T^[j] (T^[m] x)) : ℝ) - (fBar k (T^[j + d] (T^[m] x)) : ℝ)) =
        ∑ m ∈ Finset.range n, (g m - g (m + d)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g, ← Function.iterate_add_apply]
      rw [add_comm j m, show j + d + m = m + d + j by omega]
    rw [hlhs, sum_range_sub_shift g n d]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, ← Function.iterate_add_apply]
    rw [show m + max n d + j = m + j + s0 by omega]
  rw [Finset.sum_congr rfl htel, Finset.sum_comm]
  have hconv := sum_kvConvWeight_nsmul hm0 hp
    (fun r ↦ (fBar k (T^[r] x) : ℝ) - (fBar k (T^[r] (T^[s0] x)) : ℝ))
  rw [hconv]
  simp only [kvConvBlock, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, m0, s0, d, p]

omit [MeasurableSpace X] in
private lemma birkhoffSum_kvCoboundaryTerm_eq_sub {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hnd : n ≤ kvScaleDelay k) (x : X) :
    ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ) =
      kvConvBlock T fBar n k x - kvConvBlock T fBar n k (T^[kvScaleDelay k] x) := by
  simpa only [min_eq_left hnd, max_eq_right hnd] using
    birkhoffSum_kvCoboundaryTerm_eq_min_sub_max (T := T) (fBar := fBar) hn hk x

/-- Pointwise telescoping bound on the `n`-th Birkhoff sum of `kvCoboundaryTerm T fBar k`, valid
across both regimes `n ≤ kvScaleDelay k` and `n > kvScaleDelay k`. -/
theorem norm_birkhoffSum_kvCoboundaryTerm_le
    (hfBar : IsKVBlockSeq μ T fBar) (n k : ℕ) (x : X) :
    ‖((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)‖ ≤
      2 * (min n (kvScaleDelay k) : ℝ) * (kvScaleStep k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [birkhoffSum]
  · let d := kvScaleDelay k
    let p := kvScaleStep k
    let m0 := min n d
    let s0 := max n d
    simp only [birkhoffSum, kvCoboundaryTerm_of_one_le T fBar hk, Int.cast_sum, Int.cast_sub]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range p,
        ‖∑ m ∈ Finset.range n,
          ((fBar k (T^[j] (T^[m] x)) : ℝ) - (fBar k (T^[j + d] (T^[m] x)) : ℝ))‖ ≤
          2 * (m0 : ℝ) := fun j _ ↦ by
      let g : ℕ → ℝ := fun m ↦ (fBar k (T^[m + j] x) : ℝ)
      have hg_le : ∀ m, ‖g m‖ ≤ 1 := fun m ↦ by
        have hmem := hfBar.mem_range_fBar k hk (T^[m + j] x)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h <;> simp [g, h]
      have hlhs : ∑ m ∈ Finset.range n,
          ((fBar k (T^[j] (T^[m] x)) : ℝ) - (fBar k (T^[j + d] (T^[m] x)) : ℝ)) =
          ∑ m ∈ Finset.range n, (g m - g (m + d)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [g, ← Function.iterate_add_apply]
        rw [add_comm j m, show j + d + m = m + d + j by omega]
      rw [hlhs, sum_range_sub_shift g n d]
      calc ‖∑ m ∈ Finset.range m0, (g m - g (m + s0))‖
          ≤ ∑ m ∈ Finset.range m0, ‖g m - g (m + s0)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range m0, (2 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            linarith [norm_sub_le (g m) (g (m + s0)), hg_le m, hg_le (m + s0)]
        _ = 2 * (m0 : ℝ) := by simp; ring
    calc ‖∑ j ∈ Finset.range p, ∑ m ∈ Finset.range n,
            ((fBar k (T^[j] (T^[m] x)) : ℝ) - (fBar k (T^[j + d] (T^[m] x)) : ℝ))‖
        ≤ ∑ _j ∈ Finset.range p, (2 * (m0 : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = 2 * (min n (kvScaleDelay k) : ℝ) * (kvScaleStep k : ℝ) := by
          simp [m0, d, p]; ring

private lemma integral_comp_fBar_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure μ] (hTm : Measurable T) (hfBar : IsKVBlockSeq μ T fBar)
    {k : ℕ} (hk : 1 ≤ k) {r : ℕ}
    (hr : r < 2 * kvScaleDelay k + kvScaleStep k + 1) (ψ : ℤ → E) :
    ∫ x, ψ (fBar k (T^[r] x)) ∂μ =
      (kvScaleAlphaSq k / 2) • ψ 1 + (kvScaleAlphaSq k / 2) • ψ (-1) +
      (1 - kvScaleAlphaSq k) • ψ 0 := by
  have hm : Measurable (fun x ↦ fBar k (T^[r] x)) :=
    (hfBar.measurable_fBar k hk).comp (hTm.iterate r)
  let A : ℤ → Set X := fun c ↦ {x | fBar k (T^[r] x) = c}
  have hAm : ∀ c, MeasurableSet (A c) := fun c ↦ hm (measurableSet_singleton c)
  have hdisj1 : Disjoint (A 1) (A (-1)) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [A, Set.mem_ofPred_eq] at h1 h2
    omega
  have hdisj2 : Disjoint (A 1 ∪ A (-1)) (A 0) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [A, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have huniv : A 1 ∪ A (-1) ∪ A 0 = Set.univ := Set.ext fun x ↦ by
    have hmem := hfBar.mem_range_fBar k hk (T^[r] x)
    simp only [A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    tauto
  have hcomp_int : Integrable (fun x ↦ ψ (fBar k (T^[r] x))) μ := by
    refine Integrable.of_bound ((Measurable.of_discrete.comp hm).aestronglyMeasurable)
      (max (max ‖ψ 1‖ ‖ψ (-1)‖) ‖ψ 0‖) (ae_of_all μ fun x ↦ ?_)
    have hmem := hfBar.mem_range_fBar k hk (T^[r] x)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h]
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hdisj2 (hAm 0) hcomp_int.integrableOn hcomp_int.integrableOn,
    setIntegral_union hdisj1 (hAm (-1)) hcomp_int.integrableOn hcomp_int.integrableOn,
    setIntegral_congr_fun (hAm 1) (fun x (hx : fBar k (T^[r] x) = 1) ↦ by rw [hx]),
    setIntegral_congr_fun (hAm (-1)) (fun x (hx : fBar k (T^[r] x) = -1) ↦ by rw [hx]),
    setIntegral_congr_fun (hAm 0) (fun x (hx : fBar k (T^[r] x) = 0) ↦ by rw [hx]),
    setIntegral_const, setIntegral_const, setIntegral_const]
  have hmarg := hfBar.measureReal_iterate k hk ⟨r, hr⟩
  rw [hmarg.1, hmarg.2.1, hmarg.2.2]

private lemma integral_fBar_iterate_eq_zero [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {k : ℕ} (hk : 1 ≤ k) {r : ℕ}
    (hr : r < 2 * kvScaleDelay k + kvScaleStep k + 1) :
    ∫ x, (fBar k (T^[r] x) : ℝ) ∂μ = 0 := by
  have h := integral_comp_fBar_iterate hTm hfBar hk hr (fun z : ℤ ↦ (z : ℝ))
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, smul_eq_mul] at h
  linarith

private lemma integral_fBar_iterate_sq [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {k : ℕ} (hk : 1 ≤ k) {r : ℕ}
    (hr : r < 2 * kvScaleDelay k + kvScaleStep k + 1) :
    ∫ x, ((fBar k (T^[r] x) : ℝ)) ^ 2 ∂μ = kvScaleAlphaSq k := by
  have h := integral_comp_fBar_iterate hTm hfBar hk hr (fun z : ℤ ↦ ((z : ℝ)) ^ 2)
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, smul_eq_mul] at h
  linarith

private lemma charFun_mul_fBar_iterate [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {k : ℕ} (hk : 1 ≤ k) {r : ℕ}
    (hr : r < 2 * kvScaleDelay k + kvScaleStep k + 1) (c u : ℝ) :
    charFun (μ.map (fun x ↦ c * (fBar k (T^[r] x) : ℝ))) u =
      ((1 - kvScaleAlphaSq k * (1 - Real.cos (c * u)) : ℝ) : ℂ) := by
  have hm : Measurable (fun x ↦ c * (fBar k (T^[r] x) : ℝ)) :=
    measurable_const.mul
      (Measurable.of_discrete.comp ((hfBar.measurable_fBar k hk).comp (hTm.iterate r)))
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h := integral_comp_fBar_iterate hTm hfBar hk hr
    (fun z : ℤ ↦ Complex.exp (((u * (c * (z : ℝ)) : ℝ) : ℂ) * Complex.I))
  have hLHS : ∫ x, Complex.exp ((u : ℂ) * ((c * (fBar k (T^[r] x) : ℝ) : ℝ) : ℂ) * Complex.I) ∂μ =
      (kvScaleAlphaSq k / 2) • Complex.exp (((u * c : ℝ) : ℂ) * Complex.I) +
      (kvScaleAlphaSq k / 2) • Complex.exp (((-(u * c) : ℝ) : ℂ) * Complex.I) +
      (1 - kvScaleAlphaSq k) • (1 : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    simpa [mul_neg, mul_one, mul_zero] using h
  rw [hLHS]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, mul_one]
  have hcos : Complex.exp ((u : ℂ) * (c : ℂ) * Complex.I) +
      Complex.exp (-((u : ℂ) * (c : ℂ)) * Complex.I) = 2 * (Real.cos (c * u) : ℂ) := by
    have h1 : (u : ℂ) * (c : ℂ) = ((c * u : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  linear_combination (kvScaleAlphaSq k : ℂ) / 2 * hcos

private lemma memLp_fBar_iterate [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    MemLp (fun x ↦ (fBar k (T^[r] x) : ℝ)) 2 μ := by
  refine MemLp.of_bound
    ((Measurable.of_discrete.comp
      ((hfBar.measurable_fBar k hk).comp (hTm.iterate r))).aestronglyMeasurable)
    1 (ae_of_all μ fun x ↦ ?_)
  have hmem := hfBar.mem_range_fBar k hk (T^[r] x)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- Each coboundary term `kvCoboundaryTerm T fBar k` belongs to `L²(X, μ)`. -/
theorem memLp_kvCoboundaryTerm [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) (k : ℕ) :
    MemLp (fun x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [show (fun x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) = fun x ↦
        ∑ j ∈ Finset.range (kvScaleStep k),
          ((fBar k (T^[j] x) : ℝ) - (fBar k (T^[j + kvScaleDelay k] x) : ℝ)) by
      funext x
      simp [kvCoboundaryTerm_of_one_le T fBar hk]]
    exact memLp_finsetSum _ fun j _ ↦ (memLp_fBar_iterate hTm hfBar hk j).sub
      (memLp_fBar_iterate hTm hfBar hk (j + kvScaleDelay k))

private lemma memLp_kvConvBlock [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    MemLp (kvConvBlock T fBar m k) 2 μ :=
  memLp_finsetSum _ fun r _ ↦ (memLp_fBar_iterate hTm hfBar hk r).const_mul _

private lemma iIndepFun_convBlock_terms (hfBar : IsKVBlockSeq μ T fBar) {m k : ℕ}
    (hk : 1 ≤ k)
    (hmd : m + kvScaleStep k - 1 ≤ 2 * kvScaleDelay k + kvScaleStep k + 1) :
    iIndepFun ((Finset.range (m + kvScaleStep k - 1)).restrict
      (fun r x ↦ (kvConvWeight m (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ))) μ := by
  let L := m + kvScaleStep k - 1
  let N := 2 * kvScaleDelay k + kvScaleStep k + 1
  have hind_full : iIndepFun (fun r : Fin N ↦ fun x ↦
      (kvConvWeight m (kvScaleStep k) r.val : ℝ) * (fBar k (T^[r.val] x) : ℝ)) μ :=
    ((hfBar.iIndepFun_iterate k hk).comp
      (fun r z ↦ (kvConvWeight m (kvScaleStep k) r.val : ℝ) * (z : ℝ))
      (fun _ ↦ Measurable.of_discrete)).congr fun _ ↦ ae_of_all μ fun _ ↦ rfl
  let emb : ℕ → Fin N := fun r ↦ if hr : r < N then ⟨r, hr⟩ else ⟨0, by positivity⟩
  have hemb : Function.Injective (fun r : Finset.range L ↦ emb r.val) := fun a b hab ↦ by
    have ha : a.val < N := lt_of_lt_of_le (Finset.mem_range.mp a.property) hmd
    have hb : b.val < N := lt_of_lt_of_le (Finset.mem_range.mp b.property) hmd
    simp only [emb, ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
    exact Subtype.ext hab
  refine (hind_full.precomp hemb).congr fun r ↦ ae_of_all μ fun x ↦ ?_
  have hr : r.val < N := lt_of_lt_of_le (Finset.mem_range.mp r.property) hmd
  simp [Finset.restrict, emb, hr]

private lemma integral_sq_sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {s : Finset ι} {g : ι → X → ℝ}
    (hmem : ∀ i ∈ s, MemLp (g i) 2 μ) (hmean : ∀ i ∈ s, ∫ x, g i x ∂μ = 0)
    (hind : iIndepFun (s.restrict g) μ) :
    ∫ x, (∑ i ∈ s, g i x) ^ 2 ∂μ = ∑ i ∈ s, ∫ x, (g i x) ^ 2 ∂μ := by
  have hvar : variance (∑ i ∈ s, g i) μ = ∑ i ∈ s, variance (g i) μ :=
    IndepFun.variance_sum hmem fun i hi j hj hij ↦ by
      simpa [Finset.restrict] using hind.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simp [hij])
  have hsum_int : ∫ x, (∑ i ∈ s, g i x) ∂μ = 0 :=
    (integral_finsetSum s fun i hi ↦ (hmem i hi).integrable one_le_two).trans
      (Finset.sum_eq_zero hmean)
  have hvar_eq : ∀ {f : X → ℝ}, MemLp f 2 μ → ∫ x, f x ∂μ = 0 →
      variance f μ = ∫ x, (f x) ^ 2 ∂μ := fun hf hf0 ↦ by
    rw [variance_eq_sub hf, hf0]
    simp
  have hsum_fn : (∑ i ∈ s, g i) = fun x ↦ ∑ i ∈ s, g i x := by funext x; simp
  rw [← hvar_eq (hsum_fn ▸ memLp_finsetSum' s hmem) hsum_int, ← hsum_fn, hvar]
  exact Finset.sum_congr rfl fun i hi ↦ hvar_eq (hmem i hi) (hmean i hi)

private lemma integral_kvConvBlock_sq [IsProbabilityMeasure μ] (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {m k : ℕ} (hk : 1 ≤ k)
    (hmd : m + kvScaleStep k - 1 ≤ 2 * kvScaleDelay k + kvScaleStep k + 1) :
    ∫ x, (kvConvBlock T fBar m k x) ^ 2 ∂μ = kvScaleAlphaSq k *
      ∑ r ∈ Finset.range (m + kvScaleStep k - 1),
        (kvConvWeight m (kvScaleStep k) r : ℝ) ^ 2 := by
  let L := m + kvScaleStep k - 1
  let g0 : ℕ → X → ℝ := fun r x ↦
    (kvConvWeight m (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ)
  have hmem : ∀ r ∈ Finset.range L, MemLp (g0 r) 2 μ := fun r _ ↦
    (memLp_fBar_iterate hTm hfBar hk r).const_mul _
  have hmean : ∀ r ∈ Finset.range L, ∫ x, g0 r x ∂μ = 0 := fun r hr ↦ by
    change ∫ x, (kvConvWeight m (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ) ∂μ = 0
    rw [integral_const_mul,
      integral_fBar_iterate_eq_zero hTm hfBar hk (lt_of_lt_of_le (Finset.mem_range.mp hr) hmd),
      mul_zero]
  change ∫ x, (∑ r ∈ Finset.range L, g0 r x) ^ 2 ∂μ = _
  rw [integral_sq_sum_of_iIndepFun hmem hmean (iIndepFun_convBlock_terms hfBar hk hmd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [show (fun x ↦ (g0 r x) ^ 2) = fun x ↦
      (kvConvWeight m (kvScaleStep k) r : ℝ) ^ 2 * ((fBar k (T^[r] x) : ℝ)) ^ 2 by
    funext x; simp [g0, mul_pow], integral_const_mul,
    integral_fBar_iterate_sq hTm hfBar hk (lt_of_lt_of_le (Finset.mem_range.mp hr) hmd), mul_comm]

private lemma indepFun_kvConvBlock_shift (hTm : Measurable T)
    (hfBar : IsKVBlockSeq μ T fBar) {n k : ℕ} (hk : 1 ≤ k)
    (hnd : n + kvScaleStep k - 1 ≤ kvScaleDelay k) :
    IndepFun (kvConvBlock T fBar n k)
      (fun x ↦ kvConvBlock T fBar n k (T^[kvScaleDelay k] x)) μ := by
  let L := n + kvScaleStep k - 1
  let d := kvScaleDelay k
  let N := 2 * d + kvScaleStep k + 1
  let S1 : Set (Fin N) := {r | r.val < L}
  let S2 : Set (Fin N) := {r | d ≤ r.val ∧ r.val < d + L}
  have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [S1, S2, Set.mem_ofPred_eq] at h1 h2
    omega
  have hind := (hfBar.iIndepFun_iterate k hk).indepFun_set S1 S2 hdisj
    (fun r ↦ (hfBar.measurable_fBar k hk).comp (hTm.iterate r.val))
  let φ1 : (S1 → ℤ) → ℝ := fun g ↦ ∑ r ∈ (Finset.range L).attach,
    (kvConvWeight n (kvScaleStep k) r.val : ℝ) *
      (g ⟨⟨r.val, by have :=
          Finset.mem_range.mp r.property; omega⟩, Finset.mem_range.mp r.property⟩ : ℝ)
  let φ2 : (S2 → ℤ) → ℝ := fun g ↦ ∑ r ∈ (Finset.range L).attach,
    (kvConvWeight n (kvScaleStep k) r.val : ℝ) *
      (g ⟨⟨r.val + d, by have := Finset.mem_range.mp r.property; omega⟩,
        ⟨by simp, by simp; have := Finset.mem_range.mp r.property; omega⟩⟩ : ℝ)
  have hφ1 : Measurable φ1 := Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Measurable.of_discrete.comp (measurable_pi_apply _))
  have hφ2 : Measurable φ2 := Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Measurable.of_discrete.comp (measurable_pi_apply _))
  refine (hind.comp hφ1 hφ2).congr (ae_of_all μ fun x ↦ ?_) (ae_of_all μ fun x ↦ ?_)
  · simp only [Function.comp_apply, φ1, kvConvBlock]
    exact Finset.sum_attach (Finset.range L)
      (fun r ↦ (kvConvWeight n (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ))
  · simp only [Function.comp_apply, φ2, kvConvBlock]
    rw [← Finset.sum_attach (Finset.range L)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Function.iterate_add_apply]

private lemma integral_comp_measurePreserving {f : X → ℝ} (hT : MeasurePreserving T μ μ)
    (hf : AEStronglyMeasurable f μ) : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have hf' : AEStronglyMeasurable f (μ.map T) := by rwa [hT.map_eq]
  simpa [hT.map_eq] using (integral_map hT.measurable.aemeasurable hf').symm

/-- Every Birkhoff sum `birkhoffSum T (kvCoboundaryTerm T fBar k) n` has expectation `0`. -/
theorem integral_birkhoffSum_kvCoboundaryTerm_eq_zero [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (n k : ℕ) :
    ∫ x, ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ) ∂μ = 0 := by
  have hterm0 : ∫ x, (kvCoboundaryTerm T fBar k x : ℝ) ∂μ = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show (fun x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) = fun x ↦
          ∑ j ∈ Finset.range (kvScaleStep k),
            ((fBar k (T^[j] x) : ℝ) - (fBar k (T^[j + kvScaleDelay k] x) : ℝ)) by
        funext x; simp [kvCoboundaryTerm_of_one_le T fBar hk],
        integral_finsetSum (f := fun j x ↦
          (fBar k (T^[j] x) : ℝ) - (fBar k (T^[j + kvScaleDelay k] x) : ℝ)) _ fun j _ ↦
          ((memLp_fBar_iterate hT.measurable hfBar hk j).integrable one_le_two).sub
            ((memLp_fBar_iterate hT.measurable hfBar hk _).integrable one_le_two)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hd_pos := kvScaleDelay_pos k
      rw [integral_sub ((memLp_fBar_iterate hT.measurable hfBar hk j).integrable one_le_two)
          ((memLp_fBar_iterate hT.measurable hfBar hk _).integrable one_le_two),
        integral_fBar_iterate_eq_zero hT.measurable hfBar hk (by omega),
        integral_fBar_iterate_eq_zero hT.measurable hfBar hk (by omega), sub_self]
  simp only [birkhoffSum, Int.cast_sum]
  rw [integral_finsetSum (f := fun m x ↦ (kvCoboundaryTerm T fBar k (T^[m] x) : ℝ)) _ fun m _ ↦
    ((memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving
      (hT.iterate m)).integrable one_le_two]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_comp_measurePreserving (hT.iterate m)
    (memLp_kvCoboundaryTerm hT.measurable hfBar k).aestronglyMeasurable, hterm0]

/-- Exact second-moment identity for the `n`-th Birkhoff sum of `kvCoboundaryTerm T fBar k` when
the unshifted and shifted convolution blocks are disjoint
(`n + kvScaleStep k - 1 ≤ kvScaleDelay k`). -/
theorem integral_birkhoffSum_kvCoboundaryTerm_sq [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hnd : n + kvScaleStep k - 1 ≤ kvScaleDelay k) :
    ∫ x, (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2 ∂μ =
      2 * kvScaleAlphaSq k *
        ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 := by
  have hp_pos : 1 ≤ kvScaleStep k := kvScaleStep_pos k
  have hnd_le : n ≤ kvScaleDelay k := by omega
  let A := kvConvBlock T fBar n k
  let B := fun x ↦ kvConvBlock T fBar n k (T^[kvScaleDelay k] x)
  have hA_mem : MemLp A 2 μ := memLp_kvConvBlock hT.measurable hfBar n hk
  have hB_mem : MemLp B 2 μ := hA_mem.comp_measurePreserving (hT.iterate _)
  have hA0 : ∫ x, A x ∂μ = 0 := by
    change ∫ x, ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
      (kvConvWeight n (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ) ∂μ = 0
    rw [integral_finsetSum (f := fun r x ↦
      (kvConvWeight n (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ)) _ fun r _ ↦
      ((memLp_fBar_iterate hT.measurable hfBar hk r).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [integral_const_mul, integral_fBar_iterate_eq_zero hT.measurable hfBar hk (by omega),
      mul_zero]
  have hB0 : ∫ x, B x ∂μ = 0 := by
    rw [integral_comp_measurePreserving (hT.iterate _) hA_mem.aestronglyMeasurable, hA0]
  have hBsq : ∫ x, (B x) ^ 2 ∂μ = ∫ x, (A x) ^ 2 ∂μ :=
    integral_comp_measurePreserving (f := fun y ↦ (A y) ^ 2)
      (hT.iterate _) hA_mem.integrable_sq.aestronglyMeasurable
  have hcross : ∫ x, A x * B x ∂μ = 0 := by
    rw [(indepFun_kvConvBlock_shift hT.measurable hfBar hk hnd).integral_fun_mul_eq_mul_integral
      hA_mem.aestronglyMeasurable hB_mem.aestronglyMeasurable, hA0, hB0, mul_zero]
  have hsum_int : Integrable (fun x ↦ (A x) ^ 2 + (B x) ^ 2) μ :=
    hA_mem.integrable_sq.add hB_mem.integrable_sq
  have hAB_int : Integrable (fun x ↦ 2 * (A x * B x)) μ :=
    (hA_mem.integrable_mul hB_mem).const_mul 2
  rw [show (fun x ↦ (((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) ^ 2) =
      fun x ↦ ((A x) ^ 2 + (B x) ^ 2) - 2 * (A x * B x) by
    funext x
    rw [birkhoffSum_kvCoboundaryTerm_eq_sub hn hk hnd_le x]
    ring,
    integral_sub hsum_int hAB_int, integral_add hA_mem.integrable_sq hB_mem.integrable_sq,
    integral_const_mul, hcross, mul_zero, sub_zero, hBsq,
    integral_kvConvBlock_sq hT.measurable hfBar hk (by omega)]
  ring

/-- Exact characteristic-function product formula for the `n`-th Birkhoff sum of
`kvCoboundaryTerm T fBar k` when `n + kvScaleStep k - 1 ≤ kvScaleDelay k`. -/
theorem charFun_birkhoffSum_kvCoboundaryTerm [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hnd : n + kvScaleStep k - 1 ≤ kvScaleDelay k) (t : ℝ) :
    charFun (μ.map (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) t =
      (((∏ r ∈ Finset.range (n + kvScaleStep k - 1),
        (1 - kvScaleAlphaSq k *
          (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * t)))) ^ 2 : ℝ) : ℂ) := by
  have hp_pos : 1 ≤ kvScaleStep k := kvScaleStep_pos k
  have hnd_le : n ≤ kvScaleDelay k := by omega
  let L := n + kvScaleStep k - 1
  let A := kvConvBlock T fBar n k
  let B := fun x ↦ kvConvBlock T fBar n k (T^[kvScaleDelay k] x)
  have hA_meas : Measurable A := Finset.measurable_sum _ fun r _ ↦
    measurable_const.mul
      (Measurable.of_discrete.comp ((hfBar.measurable_fBar k hk).comp (hT.measurable.iterate r)))
  have hB_meas : Measurable B := hA_meas.comp (hT.measurable.iterate _)
  have hind := (indepFun_kvConvBlock_shift hT.measurable hfBar hk hnd).neg_right
  rw [show (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) = A + (-B) by
    funext x
    simp [A, B, birkhoffSum_kvCoboundaryTerm_eq_sub hn hk hnd_le x, sub_eq_add_neg],
    congr_fun (hind.charFun_map_add_eq_mul hA_meas.aemeasurable hB_meas.neg.aemeasurable) t]
  have hcharA : ∀ v : ℝ, charFun (μ.map A) v = ((∏ r ∈ Finset.range L,
      (1 - kvScaleAlphaSq k *
        (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * v))) : ℝ) : ℂ) := fun v ↦ by
    let g0 : ℕ → X → ℝ := fun r x ↦
      (kvConvWeight n (kvScaleStep k) r : ℝ) * (fBar k (T^[r] x) : ℝ)
    have hm0 : ∀ r ∈ Finset.range L, AEMeasurable (g0 r) μ := fun r _ ↦
      (measurable_const.mul (Measurable.of_discrete.comp
        ((hfBar.measurable_fBar k hk).comp (hT.measurable.iterate r)))).aemeasurable
    rw [show A = fun x ↦ ∑ r ∈ Finset.range L, g0 r x from rfl, congr_fun
      ((iIndepFun_convBlock_terms hfBar hk (by omega)).charFun_map_fun_finsetSum_eq_prod hm0) v]
    simp only [Finset.prod_apply, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun r hr ↦
      charFun_mul_fBar_iterate hT.measurable hfBar hk (by have := Finset.mem_range.mp hr; omega) _ v
  have hnegB : charFun (μ.map (-B)) t = charFun (μ.map A) (-t) := by
    rw [show (-B) = fun x ↦ (-1 : ℝ) • B x by funext x; simp,
      charFun_map_smul_comp hB_meas.aemeasurable, neg_one_smul]
    congr 1
    rw [show B = A ∘ T^[kvScaleDelay k] from rfl,
      ← Measure.map_map hA_meas (hT.measurable.iterate _), (hT.iterate _).map_eq]
  rw [Pi.mul_apply, hnegB, hcharA t, hcharA (-t), ← Complex.ofReal_mul]
  congr 1
  have hsymm : (∏ r ∈ Finset.range L,
      (1 - kvScaleAlphaSq k *
        (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * (-t))))) =
      ∏ r ∈ Finset.range L,
      (1 - kvScaleAlphaSq k *
        (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * t))) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [mul_neg, Real.cos_neg]
  rw [hsymm, ← sq]

/-! ### Borel–Cantelli Support Finiteness and `L²` Series Properties -/

/-- Upper bound `μ {x | kvCoboundaryTerm T fBar k x ≠ 0} ≤ 2 * p_k * α_k ^ 2` for `1 ≤ k`. -/
theorem measure_kvCoboundaryTerm_ne_zero_le [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar)
    {k : ℕ} (hk : 1 ≤ k) :
    μ {x | kvCoboundaryTerm T fBar k x ≠ 0} ≤
      ENNReal.ofReal (2 * (kvScaleStep k : ℝ) * kvScaleAlphaSq k) := by
  have hsub : {x | kvCoboundaryTerm T fBar k x ≠ 0} ⊆
      (⋃ j ∈ Finset.range (kvScaleStep k), {x | fBar k (T^[j] x) ≠ 0}) ∪
      (⋃ j ∈ Finset.range (kvScaleStep k),
        {x | fBar k (T^[j + kvScaleDelay k] x) ≠ 0}) := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, kvCoboundaryTerm_of_one_le T fBar hk] at hx
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
    exact hx (Finset.sum_eq_zero fun j hj ↦ by rw [h.1 j hj, h.2 j hj, sub_self])
  have hsingle : ∀ r < 2 * kvScaleDelay k + kvScaleStep k + 1,
      μ {x | fBar k (T^[r] x) ≠ 0} ≤ ENNReal.ofReal (kvScaleAlphaSq k) := fun r hr ↦ by
    have hm : Measurable (fun x ↦ fBar k (T^[r] x)) :=
      (hfBar.measurable_fBar k hk).comp (hT.measurable.iterate r)
    have hA0 : MeasurableSet {x | fBar k (T^[r] x) = 0} := hm (measurableSet_singleton 0)
    have hreal : (μ {x | fBar k (T^[r] x) = 0}).toReal = 1 - kvScaleAlphaSq k := by
      simpa [Measure.real_def] using (hfBar.measureReal_iterate k hk ⟨r, hr⟩).2.2
    rw [show {x | fBar k (T^[r] x) ≠ 0} = ({x | fBar k (T^[r] x) = 0})ᶜ from rfl,
      measure_compl hA0 (measure_ne_top μ _), measure_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), hreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by linarith [kvScaleAlphaSq_le_quarter k])]
    simp
  have hd_pos := kvScaleDelay_pos k
  refine (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _))).trans ?_
  refine (add_le_add
    (Finset.sum_le_sum fun j hj ↦ hsingle j (by have := Finset.mem_range.mp hj; omega))
    (Finset.sum_le_sum fun j hj ↦ hsingle _ (by have := Finset.mem_range.mp hj; omega))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← two_mul, ← mul_assoc]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

private lemma two_mul_step_mul_kvScaleAlphaSq_le {k : ℕ} (hk : 1 ≤ k) :
    2 * (kvScaleStep k : ℝ) * kvScaleAlphaSq k ≤ (1 / 2 : ℝ) ^ k := by
  rw [kvScaleAlphaSq_of_one_le hk]
  have hp_pos : (0 : ℝ) < kvScaleStep k := Nat.cast_pos.mpr (kvScaleStep_pos k)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ Real.log ((k : ℝ) + 1) / Real.log 2 := by
    rw [one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hk)
  have hp_ge : (2 : ℝ) ^ (k - 1) ≤ kvScaleStep k := by
    exact_mod_cast two_pow_pred_le_kvScaleStep k
  have hsimp : 2 * (kvScaleStep k : ℝ) *
      ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
        (kvScaleStep k : ℝ) ^ 2)⁻¹ =
      (2 * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) * (kvScaleStep k : ℝ))⁻¹ := by
    field_simp [hp_pos.ne']
    ring
  rw [hsimp]
  have hden : (2 : ℝ) ^ k ≤
      2 * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) * (kvScaleStep k : ℝ) := by
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hkL : (1 : ℝ) ≤ (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) := by nlinarith
    rw [hpow]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]
  exact (inv_anti₀ (by positivity) hden).trans_eq (by rw [one_div, inv_pow])

/-- By the first Borel–Cantelli lemma, the coboundary terms `kvCoboundaryTerm T fBar k x` are
almost surely finitely supported in `k`. -/
theorem ae_finite_support_kvCoboundaryTerm [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    ∀ᵐ x ∂μ, {k : ℕ | kvCoboundaryTerm T fBar k x ≠ 0}.Finite := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∑' k : ℕ, μ {x | kvCoboundaryTerm T fBar k x ≠ 0}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (measure_kvCoboundaryTerm_ne_zero_le hT hfBar hk).trans
          (ENNReal.ofReal_le_ofReal (two_mul_step_mul_kvScaleAlphaSq_le hk)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  rcases Filter.eventually_atTop.mp hx with ⟨K, hK⟩
  exact (Set.finite_lt_nat K).subset fun k hk ↦ by_contra fun hge ↦ hK k (not_lt.mp hge) hk

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all μ fun x ↦ sq_nonneg (f x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by norm_num)]
  norm_num

/-- Geometric `L²` norm decay `eLpNorm (kvCoboundaryTerm T fBar k) 2 μ ≤ (1 / √2) ^ k` for all
`k : ℕ`. -/
theorem eLpNorm_kvCoboundaryTerm_le [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (k : ℕ) :
    eLpNorm (fun x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ ≤
      ENNReal.ofReal ((1 / Real.sqrt 2) ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_kvCoboundaryTerm hT.measurable hfBar k)]
    have hsq := integral_birkhoffSum_kvCoboundaryTerm_sq hT hfBar le_rfl hk
      (by simpa using kvScaleStep_le_kvScaleDelay hk)
    simp only [birkhoffSum_one_apply] at hsq
    have hsum1 : ∑ r ∈ Finset.range (1 + kvScaleStep k - 1),
        (kvConvWeight 1 (kvScaleStep k) r : ℝ) ^ 2 = (kvScaleStep k : ℝ) := by
      simp only [Nat.add_sub_cancel_left]
      have h1 : ∀ r ∈ Finset.range (kvScaleStep k), kvConvWeight 1 (kvScaleStep k) r = 1 :=
        fun r hr ↦ by
          have hr' := Finset.mem_range.mp hr
          rw [kvConvWeight_def]
          omega
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun r hr ↦ by simp [h1 r hr]]
      simp
    rw [hsq, hsum1, show 2 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) =
      2 * (kvScaleStep k : ℝ) * kvScaleAlphaSq k by ring]
    refine ENNReal.ofReal_le_ofReal
      ((Real.sqrt_le_sqrt (two_mul_step_mul_kvScaleAlphaSq_le hk)).trans_eq ?_)
    have hsq' : ((1 / Real.sqrt 2) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsq', Real.sqrt_sq (by positivity)]

private lemma summable_eLpNorm_kvCoboundaryTerm [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    (∑' k : ℕ, eLpNorm (fun x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ) ≠ ⊤ := by
  have hlt : 1 / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hgeom : Summable (fun k : ℕ ↦ (1 / Real.sqrt 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (eLpNorm_kvCoboundaryTerm_le hT hfBar))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
  exact ENNReal.ofReal_ne_top

/-- Fatou `L²` tail bound for the difference between `kvObservable T fBar` and its `K`-th partial
sum. -/
theorem eLpNorm_kvObservable_sub_partialSum_le [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (K : ℕ) :
    eLpNorm (fun x ↦ (kvObservable T fBar x : ℝ) -
      ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ ≤
      ∑' k : ℕ, eLpNorm (fun x ↦ (kvCoboundaryTerm T fBar (k + K) x : ℝ)) 2 μ := by
  let diff : X → ℝ := fun x ↦ (kvObservable T fBar x : ℝ) -
    ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)
  let tail : ℕ → X → ℝ := fun m x ↦ ∑ k ∈ Finset.range m, (kvCoboundaryTerm T fBar (k + K) x : ℝ)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ tail m x) atTop (𝓝 (diff x)) := by
    filter_upwards [ae_finite_support_kvCoboundaryTerm hT hfBar] with x hx
    rcases hx.bddAbove with ⟨N, hN⟩
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun m hm ↦ ?_
    have htsum : kvObservable T fBar x =
        ∑ k ∈ Finset.range (m + K), kvCoboundaryTerm T fBar k x :=
      (kvObservable_def T fBar x).trans (tsum_eq_sum fun k hk ↦ by_contra fun hne ↦
        hk (Finset.mem_range.mpr (by have := hN hne; omega)))
    simp only [diff, tail, htsum, Int.cast_sum]
    rw [add_comm m K, Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (fun m ↦ (memLp_finsetSum _ fun k _ ↦
      memLp_kvCoboundaryTerm hT.measurable hfBar (k + K)).aestronglyMeasurable) diff
    (((Measurable.of_discrete.comp
      (measurable_kvObservable hT.measurable hfBar.measurable_fBar)).aestronglyMeasurable).sub
      (memLp_finsetSum _ fun k _ ↦
        memLp_kvCoboundaryTerm hT.measurable hfBar k).aestronglyMeasurable) hae).trans
    (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun m ↦ ?_))
  rw [show (fun a ↦ ∑ i ∈ Finset.range m, (kvCoboundaryTerm T fBar (i + K) a : ℝ)) =
    ∑ k ∈ Finset.range m, (fun x ↦ (kvCoboundaryTerm T fBar (k + K) x : ℝ)) by funext x; simp]
  exact (eLpNorm_sum_le one_le_two).trans (sum_le_tsum _)

/-- The Kosloff–Volný coboundary series observable `kvObservable T fBar` belongs to `L²(X, μ)`. -/
theorem memLp_kvObservable [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    MemLp (fun x ↦ (kvObservable T fBar x : ℝ)) 2 μ := by
  rw [memLp_iff_eLpNorm_of_pos (by positivity)]
  have h := eLpNorm_kvObservable_sub_partialSum_le hT hfBar 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at h
  exact lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (summable_eLpNorm_kvCoboundaryTerm hT hfBar))

/-- Partial sums `∑ k ∈ Finset.range K, kvCoboundaryTerm T fBar k` converge to `kvObservable T fBar`
in `L²(X, μ)` as `K → ∞`. -/
theorem tendsto_eLpNorm_kvObservable_partialSum [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun K : ℕ ↦
      eLpNorm (fun x ↦ (kvObservable T fBar x : ℝ) -
        ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ (summable_eLpNorm_kvCoboundaryTerm hT hfBar))
    (fun _ ↦ bot_le) (eLpNorm_kvObservable_sub_partialSum_le hT hfBar)

/-- The Kosloff–Volný coboundary series observable `kvObservable T fBar` has expectation `0`. -/
theorem integral_kvObservable_eq_zero [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    ∫ x, (kvObservable T fBar x : ℝ) ∂μ = 0 := by
  have htoReal : Tendsto (fun K : ℕ ↦
      (eLpNorm (fun x ↦ (kvObservable T fBar x : ℝ) -
        ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_kvObservable_partialSum hT hfBar)
  refine norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htoReal
      (fun _ ↦ norm_nonneg _) fun K ↦ ?_))
  have hK0 : ∫ x, ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ) ∂μ = 0 :=
    (integral_finsetSum (f := fun k x ↦ (kvCoboundaryTerm T fBar k x : ℝ)) _ fun k _ ↦
      (memLp_kvCoboundaryTerm hT.measurable hfBar k).integrable one_le_two).trans
      (Finset.sum_eq_zero fun k _ ↦ by
        simpa [birkhoffSum_one_apply] using
          integral_birkhoffSum_kvCoboundaryTerm_eq_zero hT hfBar 1 k)
  have hdiff : MemLp (fun x ↦ (kvObservable T fBar x : ℝ) -
      ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)) 2 μ :=
    (memLp_kvObservable hT hfBar).sub
      (memLp_finsetSum _ fun k _ ↦ memLp_kvCoboundaryTerm hT.measurable hfBar k)
  rw [← sub_zero (∫ x, (kvObservable T fBar x : ℝ) ∂μ), ← hK0,
    ← integral_sub ((memLp_kvObservable hT hfBar).integrable one_le_two)
      ((memLp_finsetSum _ fun k _ ↦
        memLp_kvCoboundaryTerm hT.measurable hfBar k).integrable one_le_two)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show ∫ x, ‖(kvObservable T fBar x : ℝ) -
      ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)‖ ∂μ =
      (eLpNorm (fun x ↦ (kvObservable T fBar x : ℝ) -
        ∑ k ∈ Finset.range K, (kvCoboundaryTerm T fBar k x : ℝ)) 1 μ).toReal by
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hdiff.integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]]
  exact ENNReal.toReal_mono hdiff.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- Uniform `L²` norm bound on the `n`-th Birkhoff sum of `kvCoboundaryTerm T fBar k` across all
`(n, k)` (`n ≤ kvScaleDelay k` and `n > kvScaleDelay k`). -/
theorem eLpNorm_birkhoffSum_kvCoboundaryTerm_le [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (n k : ℕ) :
    eLpNorm (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt
        (4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 * (min n (kvScaleDelay k) : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffSum]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [birkhoffSum]
  let d := kvScaleDelay k
  let p := kvScaleStep k
  let m0 := min n d
  let s0 := max n d
  have hm0 : 1 ≤ m0 := le_min hn (kvScaleDelay_pos k)
  have hp : 1 ≤ p := kvScaleStep_pos k
  have hm0_le : m0 ≤ d := min_le_right n d
  let A := kvConvBlock T fBar m0 k
  let B : X → ℝ := fun x ↦ A (T^[s0] x)
  have hAB : (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) =
      A + (-B) := by
    funext x
    simp [A, B, m0, s0, d, birkhoffSum_kvCoboundaryTerm_eq_min_sub_max hn hk x, sub_eq_add_neg]
  have hA_meas : Measurable A := Finset.measurable_sum _ fun r _ ↦
    measurable_const.mul
      (Measurable.of_discrete.comp ((hfBar.measurable_fBar k hk).comp (hT.measurable.iterate r)))
  have hA_norm : eLpNorm A 2 μ ≤
      ENNReal.ofReal (Real.sqrt (kvScaleAlphaSq k * (p : ℝ) ^ 2 * (m0 : ℝ))) := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (memLp_kvConvBlock hT.measurable hfBar m0 hk),
      integral_kvConvBlock_sq hT.measurable hfBar hk (by omega)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hsum_w : ∑ r ∈ Finset.range (m0 + p - 1),
        (kvConvWeight m0 p r : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * (m0 : ℝ) := by
      have hnat := (sum_kvConvWeight_sq_le hm0 hp).trans
        (Nat.mul_le_mul_right _ (min_le_right m0 p))
      have hcast : ∑ r ∈ Finset.range (m0 + p - 1), (kvConvWeight m0 p r : ℝ) ^ 2 ≤
          (p : ℝ) * ((m0 : ℝ) * (p : ℝ)) := by exact_mod_cast hnat
      linarith
    calc kvScaleAlphaSq k * ∑ r ∈ Finset.range (m0 + p - 1), (kvConvWeight m0 p r : ℝ) ^ 2
        ≤ kvScaleAlphaSq k * ((p : ℝ) ^ 2 * (m0 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_w (kvScaleAlphaSq_nonneg k)
      _ = kvScaleAlphaSq k * (p : ℝ) ^ 2 * (m0 : ℝ) := by ring
  have hB_norm : eLpNorm (-B) 2 μ = eLpNorm A 2 μ :=
    (eLpNorm_neg B 2 μ).trans
      (eLpNorm_comp_measurePreserving hA_meas.aestronglyMeasurable (hT.iterate s0))
  rw [hAB]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [hB_norm]
  refine (add_le_add hA_norm hA_norm).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← two_mul]
  congr 1
  calc 2 * Real.sqrt (kvScaleAlphaSq k * (p : ℝ) ^ 2 * (m0 : ℝ))
      = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (kvScaleAlphaSq k * (p : ℝ) ^ 2 * (m0 : ℝ)) := by
        rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt ((2 : ℝ) ^ 2 * (kvScaleAlphaSq k * (p : ℝ) ^ 2 * (m0 : ℝ))) :=
        (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt
          (4 * kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 * (min n (kvScaleDelay k) : ℝ)) := by
        congr 1; simp only [m0, d, p, Nat.cast_min]; ring

end TelescopingAndMoments

end PaperLib.Dynamics
