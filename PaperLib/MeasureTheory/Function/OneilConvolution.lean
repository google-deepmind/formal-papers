/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convolution
public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import PaperLib.MeasureTheory.Measure.Atomless

import PaperLib.MeasureTheory.Function.Equimeasurable

/-!
# O'Neil's Convolution Rearrangement Inequality

On a measurable additive commutative group `G` equipped with an atomless, `s`-finite,
right-translation-invariant, and reflection-invariant measure `μ`, O'Neil's convolution
rearrangement inequality bounds the maximal rearrangement `(f * g)**(t)` at every `t > 0` by

`(f * g)**(t) ≤ t · f**(t) · g**(t) + ∫_{t}^{∞} f*(s) g*(s) ds`.

Following R. O'Neil (1963), this module establishes:

1. **Supremum set-integral representation on atomless measure spaces**
   (`MeasureTheory.Measure.lintegral_decreasingRearrangement_eq_iSup_setLIntegral`): for any
   atomless measure `μ` on `α`, any `μ`-almost everywhere measurable `f : α → ℝ≥0∞`, and any
   `t > 0` with `ENNReal.ofReal t ≤ μ Set.univ`,
   `∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s` equals the supremum of `∫⁻ x in A, f x ∂μ`
   over measurable sets `A ⊆ α` of measure `ENNReal.ofReal t`.
2. **O'Neil's convolution rearrangement inequality for extended-real and Bochner convolutions**
   (`MeasureTheory.Measure.oneil_maximalRearrangement_lintegral_convolution_le`,
   `MeasureTheory.Measure.oneil_maximalRearrangement_convolution_le`,
   `MeasureTheory.Measure.oneil_maximalRearrangement_convolution_lsmul_le`): decomposing `f` and
   `g` at the levels `f*(t)` and `g*(t)` into excess parts and bounded truncations, applying the
   Hardy–Littlewood rearrangement inequality
   (`MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul`), and combining with
   translation and reflection invariance yields O'Neil's inequality for both `ℝ≥0∞`-valued
   convolutions and vector-valued Bochner convolutions `f ⋆[L, μ] g`.
3. **Sharpness, strictness, and tail-necessity witnesses on `(ℝ, volume)`**
   (`MeasureTheory.Measure.exists_oneil_lintegral_convolution_eq_real`,
   `MeasureTheory.Measure.exists_oneil_lintegral_convolution_lt_real`,
   `MeasureTheory.Measure.exists_oneil_lintegral_convolution_tail_necessary_real`): explicit
   indicator evaluations on `ℝ` showing exact equality at `t = 2`, strict inequality at `t = 1`,
   and failure of the bound at `t = 1 / 2` when the tail integral is omitted.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `MeasureTheory.Measure.lintegral_decreasingRearrangement_eq_iSup_setLIntegral`: variational
  representation of `∫⁻ s in Set.Ioc 0 t, μ.decreasingRearrangement f s` as the supremum of set
  integrals `∫⁻ x in A, f x ∂μ` over measurable sets `A` of measure `ENNReal.ofReal t`.
* `MeasureTheory.Measure.oneil_maximalRearrangement_lintegral_convolution_le`: O'Neil's maximal
  rearrangement inequality for extended nonnegative convolution `x ↦ ∫⁻ y, f (x - y) * g y ∂μ`.
* `MeasureTheory.Measure.oneil_maximalRearrangement_convolution_le`: O'Neil's maximal
  rearrangement inequality for Bochner convolution `f ⋆[L, μ] g`.
* `MeasureTheory.Measure.oneil_maximalRearrangement_convolution_lsmul_le`: specialization of
  `oneil_maximalRearrangement_convolution_le` to scalar-multiplication convolution.
* `MeasureTheory.Measure.exists_oneil_lintegral_convolution_eq_real`,
  `MeasureTheory.Measure.exists_oneil_lintegral_convolution_lt_real`,
  `MeasureTheory.Measure.exists_oneil_lintegral_convolution_tail_necessary_real`: concrete
  sharpness, strictness, and tail-necessity witnesses on `(ℝ, volume)`.

## References

* Richard O'Neil, *Convolution operators and L(p, q) spaces*, Duke Math. J. **30** (1963),
  129–142, `doi:10.1215/s0012-7094-63-03015-1`.
* Colin Bennett and Robert Sharpley, *Interpolation of Operators*, Academic Press, 1988,
  `doi:10.1016/s0079-8169(08)x6053-2`.
* Loukas Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`, ISBN 978-1-4939-1193-6.
* Elias M. Stein and Guido Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton Mathematical Series **32**, Princeton University Press, 1972,
  `doi:10.1515/9781400883899`, ISBN 978-0-691-08078-9.
* Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in
  dimension four*, arXiv:1105.1528 (2011) (source licensed under CC BY 3.0).

## Tags

rearrangement, decreasing rearrangement, maximal rearrangement, convolution, O'Neil inequality
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal Convolution

namespace MeasureTheory.Measure

section SetRepresentation

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

private lemma lintegral_add_fun (f g : α → ℝ≥0∞) (hf : AEMeasurable f μ) :
    ∫⁻ x, (f x + g x) ∂μ = (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ :=
  lintegral_add_left' hf g

private lemma setLIntegral_le_lintegral_decreasingRearrangement_Ioc
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {t : ℝ} (ht : 0 < t)
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A = ENNReal.ofReal t) :
    ∫⁻ x in A, f x ∂μ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
  let indA : α → ℝ≥0∞ := A.indicator fun _ ↦ 1
  have h_ind : ∫⁻ x in A, f x ∂μ = ∫⁻ x, f x * indA x ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> simp [indA, hx]
  rw [h_ind]
  calc
    ∫⁻ x, f x * indA x ∂μ
      ≤ ∫⁻ s in Ioi 0, μ.decreasingRearrangement f s * μ.decreasingRearrangement indA s :=
        lintegral_mul_le_lintegral_decreasingRearrangement_mul hf
          (aemeasurable_const.indicator hA)
    _ ≤ ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun s ↦ ?_
        dsimp only [indA]
        simp only [decreasingRearrangement_indicator, hμA]
        by_cases hs0 : 0 < s
        · by_cases hst : s < t
          · have hst' : ENNReal.ofReal s < ENNReal.ofReal t :=
              (ENNReal.ofReal_lt_ofReal_iff ht).2 hst
            simp [hs0, hst', hst.le]
          · have hst' : ¬ ENNReal.ofReal s < ENNReal.ofReal t := by
              rw [ENNReal.ofReal_lt_ofReal_iff ht]
              exact hst
            simp [hs0, hst']
        · simp [hs0]

private lemma iSup_setLIntegral_eq_top_of_decreasingRearrangement_eq_top
    [IsAtomless μ] {f : α → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t)
    (htμ : ENNReal.ofReal t ≤ μ Set.univ) (hc_top : μ.decreasingRearrangement f t = ∞) :
    ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ = ∞ := by
  refine top_unique ?_
  -- Step 1: Select disjoint-scaled superlevel subsets E k of measure t / 2 ^ (k + 1)
  have h_ex : ∀ k : ℕ, ∃ E : Set α, MeasurableSet E ∧
      E ⊆ {x | ((k + 1) * 2 ^ (k + 1) : ℝ≥0∞) < f x} ∧
      μ E = ENNReal.ofReal (t / 2 ^ (k + 1)) := by
    intro k
    refine IsAtomless.exists_subset_measure_eq (measurableSet_lt measurable_const hf) ?_
    have hlt : ((k + 1) * 2 ^ (k + 1) : ℝ≥0∞) < μ.decreasingRearrangement f t :=
      hc_top ▸ ENNReal.coe_lt_top
    have hle : ENNReal.ofReal (t / 2 ^ (k + 1)) ≤ ENNReal.ofReal t :=
      ENNReal.ofReal_le_ofReal (div_le_self ht.le (one_le_pow₀ (by norm_num)))
    exact hle.trans (((lt_decreasingRearrangement_iff μ).1 hlt).le)
  choose E hEm hEsub hEμ using h_ex
  set A₀ := ⋃ k : ℕ, E k
  have hA₀m : MeasurableSet A₀ := MeasurableSet.iUnion hEm
  have h_geom : ∑' k : ℕ, t / 2 ^ (k + 1) = t := by
    simpa [pow_succ', div_div] using (hasSum_geometric_two' t).tsum_eq
  have h_geom_sum : Summable (fun k : ℕ ↦ t / 2 ^ (k + 1)) := by
    simpa [pow_succ', div_div] using (hasSum_geometric_two' t).summable
  have hμA₀ : μ A₀ ≤ ENNReal.ofReal t := by
    calc
      μ A₀ ≤ ∑' k : ℕ, μ (E k) := measure_iUnion_le E
      _ = ∑' k : ℕ, ENNReal.ofReal (t / 2 ^ (k + 1)) := by simp [hEμ]
      _ = ENNReal.ofReal (∑' k : ℕ, t / 2 ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h_geom_sum).symm
      _ = ENNReal.ofReal t := by rw [h_geom]
  -- Step 2: Top up A₀ to exact measure ENNReal.ofReal t using atomlessness
  have hdiff : ENNReal.ofReal t - μ A₀ ≤ μ (Set.univ \ A₀) := by
    rw [measure_sdiff (subset_univ A₀) hA₀m.nullMeasurableSet
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμA₀)]
    exact tsub_le_tsub_right htμ _
  obtain ⟨C, hCm, hCsub, hCμ⟩ :=
    IsAtomless.exists_subset_measure_eq (MeasurableSet.univ.diff hA₀m) hdiff
  set A := A₀ ∪ C
  have hdisj : Disjoint A₀ C := disjoint_sdiff_right.mono_right hCsub
  have hμA : μ A = ENNReal.ofReal t := by
    rw [measure_union hdisj hCm, hCμ, add_tsub_cancel_of_le hμA₀]
  -- Step 3: Lower bound ∫⁻ x in A, f x ∂μ by (k + 1) * t → ∞
  have h_int_top : ∫⁻ x in A, f x ∂μ = ∞ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) / t)
    have hr_le : (r : ℝ≥0∞) ≤ ENNReal.ofReal ((k + 1 : ℝ) * t) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (r : ℝ) ≤ (k : ℝ) * t := (div_le_iff₀ ht).1 hk
      nlinarith
    refine hr_le.trans ?_
    calc
      ENNReal.ofReal ((k + 1 : ℝ) * t)
        = ((k + 1) * 2 ^ (k + 1) : ℝ≥0∞) * ENNReal.ofReal (t / 2 ^ (k + 1)) := by
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one, mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ (k + 1)),
              ENNReal.div_mul_cancel (by positivity) (by finiteness)]
      _ = ∫⁻ _ in E k, ((k + 1) * 2 ^ (k + 1) : ℝ≥0∞) ∂μ := by rw [setLIntegral_const, hEμ]
      _ ≤ ∫⁻ x in E k, f x ∂μ := setLIntegral_mono' (hEm k) fun x hx ↦ (hEsub k hx).le
      _ ≤ ∫⁻ x in A, f x ∂μ := lintegral_mono_set ((subset_iUnion E k).trans subset_union_left)
  exact h_int_top ▸ le_iSup₂_of_le A (hA₀m.union hCm) (le_iSup_of_le hμA le_rfl)

private lemma lintegral_decreasingRearrangement_le_iSup_setLIntegral_of_measurable
    [IsAtomless μ] {f : α → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t)
    (htμ : ENNReal.ofReal t ≤ μ Set.univ) :
    ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s ≤
      ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ := by
  set c := μ.decreasingRearrangement f t
  set R := ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ
  have hR_of : ∀ A : Set α, MeasurableSet A → μ A = ENNReal.ofReal t → ∫⁻ x in A, f x ∂μ ≤ R :=
    fun A hA hμA ↦ le_iSup₂_of_le A hA (le_iSup_of_le hμA le_rfl)
  -- Step 1: Handle c = ∞ via unbounded superlevel pieces
  by_cases hc_top : c = ∞
  · exact le_top.trans (iSup_setLIntegral_eq_top_of_decreasingRearrangement_eq_top
      μ hf ht htμ hc_top).ge
  -- Step 2: Express ∫⁻ s in Ioc 0 t, f* s in terms of S := {x | c < f x}
  set S := {x | c < f x}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hf
  have hμS : μ S ≤ ENNReal.ofReal t := (decreasingRearrangement_le_iff μ).1 le_rfl
  have hμS_top : μ S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμS
  have h_sub_S : ∫⁻ x, (f x - c) ∂μ = ∫⁻ x in S, (f x - c) ∂μ := by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx]
    · have hle : f x ≤ c := not_lt.1 hx
      simp [hx, tsub_eq_zero_of_le hle]
  have h_int_S : ∫⁻ x in S, f x ∂μ = ∫⁻ x, (f x - c) ∂μ + μ S * c := by
    rw [h_sub_S, mul_comm (μ S) c, ← setLIntegral_const S c,
      ← lintegral_add_fun (μ.restrict S) (fun x ↦ f x - c) (fun _ ↦ c)
        (hf.sub measurable_const).aemeasurable]
    exact setLIntegral_congr_fun hSm fun x (hx : c < f x) ↦ (tsub_add_cancel_of_le hx.le).symm
  rw [← integratedDecreasingRearrangement_apply,
    integratedDecreasingRearrangement_eq_lintegral_sub μ hf.aemeasurable t]
  -- Step 3: Split into attained level c vs unattained infinite-tail level c
  by_cases h_attain : c = 0 ∨ ∃ b < c, μ {x | b < f x} ≠ ∞
  · have hμ_ge : ENNReal.ofReal t ≤ μ {x | c ≤ f x} := by
      rcases h_attain with hc0_eq | ⟨b₀, hb₀c, hμb₀⟩
      · have huniv : {x | c ≤ f x} = Set.univ := by ext x; simp [hc0_eq]
        rwa [huniv]
      · obtain ⟨u, hu_mono, hu_mem, hu_tend⟩ := exists_seq_strictMono_tendsto' (pos_of_gt hb₀c)
        let b : ℕ → ℝ≥0∞ := fun n ↦ max b₀ (u n)
        have hb_lt : ∀ n, b n < c := fun n ↦ max_lt hb₀c (hu_mem n).2
        have hb_tend : Tendsto b atTop (𝓝 c) := by
          simpa [b, max_eq_right hb₀c.le] using (tendsto_const_nhds (x := b₀)).max hu_tend
        have h_inter : (⋂ n : ℕ, {x | b n < f x}) = {x | c ≤ f x} := by
          ext x
          simp only [mem_iInter, mem_ofPred_eq]
          exact ⟨fun hx ↦ le_of_tendsto' hb_tend fun n ↦ (hx n).le,
            fun hx n ↦ (hb_lt n).trans_le hx⟩
        have h_anti : Antitone (fun n : ℕ ↦ {x | b n < f x}) := fun m n hmn x hx ↦
          lt_of_le_of_lt (max_le_max_left b₀ (hu_mono.monotone hmn)) hx
        rw [← h_inter, h_anti.measure_iInter
          (fun n ↦ (measurableSet_lt measurable_const hf).nullMeasurableSet)
          ⟨0, ne_top_of_le_ne_top hμb₀
            (measure_mono fun x hx ↦ (le_max_left b₀ (u 0)).trans_lt hx)⟩]
        exact le_iInf fun n ↦ ((lt_decreasingRearrangement_iff μ).1 (hb_lt n)).le
    set E := {x | c ≤ f x} \ S
    have hS_sub : S ⊆ {x | c ≤ f x} := fun x (hx : c < f x) ↦ hx.le
    have hdiff : ENNReal.ofReal t - μ S ≤ μ E := by
      rw [measure_sdiff hS_sub hSm.nullMeasurableSet hμS_top]
      exact tsub_le_tsub_right hμ_ge _
    obtain ⟨B, hBm, hBsub, hBμ⟩ := IsAtomless.exists_subset_measure_eq
      ((measurableSet_le measurable_const hf).diff hSm) hdiff
    set A := S ∪ B
    have hdisj : Disjoint S B := disjoint_sdiff_right.mono_right hBsub
    have hμA : μ A = ENNReal.ofReal t := by
      rw [measure_union hdisj hBm, hBμ, add_tsub_cancel_of_le hμS]
    have hB_int : ∫⁻ x in B, f x ∂μ = μ B * c := by
      calc
        ∫⁻ x in B, f x ∂μ = ∫⁻ _ in B, c ∂μ :=
          setLIntegral_congr_fun hBm fun x hx ↦ le_antisymm (not_lt.1 (hBsub hx).2) (hBsub hx).1
        _ = μ B * c := by rw [setLIntegral_const, mul_comm]
    have h_eq : ∫⁻ x in A, f x ∂μ = ∫⁻ x, (f x - c) ∂μ + ENNReal.ofReal t * c := by
      rw [lintegral_union hBm hdisj, h_int_S, hB_int, add_assoc, ← add_mul,
        ← measure_union hdisj hBm, hμA]
    exact h_eq ▸ hR_of A (hSm.union hBm) hμA
  · push Not at h_attain
    obtain ⟨hc0_ne, h_inf⟩ := h_attain
    have : Nonempty {b : ℝ≥0∞ // b < c} := ⟨⟨0, pos_iff_ne_zero.2 hc0_ne⟩⟩
    have h_sup_c : (ENNReal.ofReal t - μ S) * c ≤
        ⨆ p : {b : ℝ≥0∞ // b < c}, (ENNReal.ofReal t - μ S) * p.val := by
      have h_eq_sup : c = ⨆ p : {b : ℝ≥0∞ // b < c}, p.val := by
        refine le_antisymm (le_of_forall_lt fun d hdc ↦ ?_) (iSup_le fun p ↦ p.property.le)
        obtain ⟨b, hdb, hbc⟩ := exists_between hdc
        exact lt_of_lt_of_le hdb (le_iSup (fun p : {b : ℝ≥0∞ // b < c} ↦ p.val) ⟨b, hbc⟩)
      conv_lhs => rw [h_eq_sup, ENNReal.mul_iSup]
    calc
      ∫⁻ x, (f x - c) ∂μ + ENNReal.ofReal t * c
        = ∫⁻ x, (f x - c) ∂μ + μ S * c + (ENNReal.ofReal t - μ S) * c := by
            rw [add_assoc, ← add_mul, add_tsub_cancel_of_le hμS]
      _ ≤ ∫⁻ x, (f x - c) ∂μ + μ S * c +
            ⨆ p : {b : ℝ≥0∞ // b < c}, (ENNReal.ofReal t - μ S) * p.val :=
            add_le_add_right h_sup_c _
      _ = ⨆ p : {b : ℝ≥0∞ // b < c},
            (∫⁻ x, (f x - c) ∂μ + μ S * c + (ENNReal.ofReal t - μ S) * p.val) :=
            ENNReal.add_iSup _
      _ ≤ R := by
            refine iSup_le fun p ↦ ?_
            set E := {x | p.val < f x} \ S
            have hμE : μ E = ∞ := by
              have h_un : {x | p.val < f x} ⊆ S ∪ E := fun x hx ↦
                if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩
              have h_le : ∞ ≤ μ S + μ E := by
                rw [← h_inf p.val p.property]
                exact (measure_mono h_un).trans (measure_union_le S E)
              by_contra hE_top
              exact absurd (top_le_iff.1 h_le) (ENNReal.add_ne_top.2 ⟨hμS_top, hE_top⟩)
            obtain ⟨B, hBm, hBsub, hBμ⟩ := IsAtomless.exists_subset_measure_eq
              ((measurableSet_lt measurable_const hf).diff hSm) (hμE ▸ le_top)
            set A := S ∪ B
            have hdisj : Disjoint S B := disjoint_sdiff_right.mono_right hBsub
            have hμA : μ A = ENNReal.ofReal t := by
              rw [measure_union hdisj hBm, hBμ, add_tsub_cancel_of_le hμS]
            calc
              ∫⁻ x, (f x - c) ∂μ + μ S * c + (ENNReal.ofReal t - μ S) * p.val
                = ∫⁻ x in S, f x ∂μ + ∫⁻ _ in B, p.val ∂μ := by
                    rw [h_int_S, setLIntegral_const, hBμ, mul_comm p.val]
              _ ≤ ∫⁻ x in S, f x ∂μ + ∫⁻ x in B, f x ∂μ :=
                    add_le_add_right (setLIntegral_mono' hBm fun x hx ↦ (hBsub hx).1.le) _
              _ = ∫⁻ x in A, f x ∂μ := (lintegral_union hBm hdisj).symm
              _ ≤ R := hR_of A (hSm.union hBm) hμA

/-- On an atomless measure space `(α, μ)`, for any `μ`-almost everywhere measurable
`f : α → ℝ≥0∞` and any `t > 0` with `ENNReal.ofReal t ≤ μ Set.univ`, the integral of the
decreasing rearrangement of `f` on `(0, t]` equals the supremum of set integrals
`∫⁻ x in A, f x ∂μ` over measurable subsets `A ⊆ α` of measure `ENNReal.ofReal t`. -/
theorem lintegral_decreasingRearrangement_eq_iSup_setLIntegral
    [IsAtomless μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {t : ℝ} (ht : 0 < t)
    (htμ : ENNReal.ofReal t ≤ μ Set.univ) :
    ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s =
      ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t), ∫⁻ x in A, f x ∂μ := by
  refine le_antisymm ?_
    (iSup₂_le fun A hA ↦ iSup_le fun hμA ↦
      setLIntegral_le_lintegral_decreasingRearrangement_Ioc μ hf ht hA hμA)
  have h_ae := hf.ae_eq_mk
  rw [decreasingRearrangement_congr_ae μ h_ae]
  calc
    ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (hf.mk f) s
      ≤ ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t),
          ∫⁻ x in A, hf.mk f x ∂μ :=
        lintegral_decreasingRearrangement_le_iSup_setLIntegral_of_measurable
          μ hf.measurable_mk ht htμ
    _ = ⨆ (A : Set α) (_ : MeasurableSet A) (_ : μ A = ENNReal.ofReal t),
          ∫⁻ x in A, f x ∂μ := by
        refine iSup_congr fun A ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
        exact lintegral_congr_ae (ae_restrict_of_ae h_ae.symm)

end SetRepresentation

section ConvolutionInequality

private lemma measurePreserving_sub_left_of_right_invariant
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsAddRightInvariant] [μ.IsNegInvariant] (x : G) :
    MeasurePreserving (fun y ↦ x - y) μ μ := by
  have h : (fun y ↦ x - y) = (fun y ↦ -y) ∘ (fun y ↦ y + (-x)) := by
    ext y; simp [sub_eq_neg_add, add_comm]
  rw [h]
  exact (measurePreserving_neg μ).comp (measurePreserving_add_right μ (-x))

private lemma decreasingRearrangement_min_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (a : ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ min (f x) a) s =
      min (μ.decreasingRearrangement f s) a := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_decreasingRearrangement_iff, lt_min_iff, lt_decreasingRearrangement_iff]
  by_cases hca : c < a
  · have hset : {y | c < min (f y) a} = {y | c < f y} := by ext y; simp [lt_min_iff, hca]
    rw [hset]; simp [hca]
  · have hset : {y | c < min (f y) a} = ∅ := by ext y; simp [lt_min_iff, hca]
    rw [hset]; simp [hca]

private lemma lintegral_decreasingRearrangement_min_mul_min {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioi 0,
        μ.decreasingRearrangement (fun x ↦ min (f x) (μ.decreasingRearrangement f t)) s *
          μ.decreasingRearrangement (fun x ↦ min (g x) (μ.decreasingRearrangement g t)) s =
      ENNReal.ofReal t * (μ.decreasingRearrangement f t * μ.decreasingRearrangement g t) +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s := by
  rw [← Ioc_union_Ioi_eq_Ioi ht.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  congr 1
  · calc
      ∫⁻ s in Ioc 0 t,
          μ.decreasingRearrangement (fun x ↦ min (f x) (μ.decreasingRearrangement f t)) s *
            μ.decreasingRearrangement (fun x ↦ min (g x) (μ.decreasingRearrangement g t)) s
        = ∫⁻ _ in Ioc 0 t, μ.decreasingRearrangement f t * μ.decreasingRearrangement g t := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            rw [decreasingRearrangement_min_const, decreasingRearrangement_min_const,
              min_eq_right (antitone_decreasingRearrangement μ f hs.2),
              min_eq_right (antitone_decreasingRearrangement μ g hs.2)]
      _ = ENNReal.ofReal t * (μ.decreasingRearrangement f t * μ.decreasingRearrangement g t) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) ↦ ?_
    rw [decreasingRearrangement_min_const, decreasingRearrangement_min_const,
      min_eq_left (antitone_decreasingRearrangement μ f hs.le),
      min_eq_left (antitone_decreasingRearrangement μ g hs.le)]

private lemma setLIntegral_convolution_le_of_measurable
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht : 0 < t) {A : Set G} (hA : MeasurableSet A) (hμA : μ A = ENNReal.ofReal t) :
    ∫⁻ x in A, ∫⁻ y, f (x - y) * g y ∂μ ∂μ ≤
      ENNReal.ofReal t * (ENNReal.ofReal t * μ.maximalRearrangement f t *
        μ.maximalRearrangement g t +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s) := by
  -- Step 1: Decompose f and g at levels f*(t) and g*(t) and split the double integral
  set a := μ.decreasingRearrangement f t
  set b := μ.decreasingRearrangement g t
  set u : G → ℝ≥0∞ := fun x ↦ f x - a
  set φ : G → ℝ≥0∞ := fun x ↦ min (f x) a
  set v : G → ℝ≥0∞ := fun y ↦ g y - b
  set ψ : G → ℝ≥0∞ := fun y ↦ min (g y) b
  have hu : Measurable u := hf.sub measurable_const
  have hφ : Measurable φ := hf.min measurable_const
  have hv : Measurable v := hg.sub measurable_const
  have hψ : Measurable ψ := hg.min measurable_const
  have hf_split : ∀ x, f x = u x + φ x := fun x ↦ by
    rcases le_total (f x) a with hxa | hax
    · simp [u, φ, tsub_eq_zero_of_le hxa, min_eq_left hxa]
    · simp [u, φ, tsub_add_cancel_of_le hax, min_eq_right hax]
  have hg_split : ∀ y, g y = v y + ψ y := fun y ↦ by
    rcases le_total (g y) b with hyb | hby
    · simp [v, ψ, tsub_eq_zero_of_le hyb, min_eq_left hyb]
    · simp [v, ψ, tsub_add_cancel_of_le hby, min_eq_right hby]
  have h_inner_meas : ∀ (p q : G → ℝ≥0∞), Measurable p → Measurable q →
      Measurable fun x ↦ ∫⁻ y, p (x - y) * q y ∂μ := fun p q hp hq ↦
    ((hp.comp (measurable_fst.sub measurable_snd)).mul
      (hq.comp measurable_snd)).lintegral_prod_right'
  have h_split_int :
      ∫⁻ x in A, ∫⁻ y, f (x - y) * g y ∂μ ∂μ =
        ((∫⁻ x in A, ∫⁻ y, u (x - y) * v y ∂μ ∂μ) +
          ∫⁻ x in A, ∫⁻ y, u (x - y) * ψ y ∂μ ∂μ) +
        ((∫⁻ x in A, ∫⁻ y, φ (x - y) * v y ∂μ ∂μ) +
          ∫⁻ x in A, ∫⁻ y, φ (x - y) * ψ y ∂μ ∂μ) := by
    have h1 : (fun x ↦ ∫⁻ y, f (x - y) * g y ∂μ) =
        fun x ↦ ((∫⁻ y, u (x - y) * v y ∂μ) + ∫⁻ y, u (x - y) * ψ y ∂μ) +
          ((∫⁻ y, φ (x - y) * v y ∂μ) + ∫⁻ y, φ (x - y) * ψ y ∂μ) := by
      ext x
      have hexp : ∀ y, f (x - y) * g y =
          (u (x - y) * v y + u (x - y) * ψ y) + (φ (x - y) * v y + φ (x - y) * ψ y) :=
        fun y ↦ by rw [hf_split (x - y), hg_split y]; ring
      simp only [hexp]
      rw [lintegral_add_fun μ (fun y ↦ u (x - y) * v y + u (x - y) * ψ y)
        (fun y ↦ φ (x - y) * v y + φ (x - y) * ψ y)
        (((hu.comp (measurable_const.sub measurable_id)).mul hv).add
          ((hu.comp (measurable_const.sub measurable_id)).mul hψ)).aemeasurable,
        lintegral_add_fun μ (fun y ↦ u (x - y) * v y) (fun y ↦ u (x - y) * ψ y)
          ((hu.comp (measurable_const.sub measurable_id)).mul hv).aemeasurable,
        lintegral_add_fun μ (fun y ↦ φ (x - y) * v y) (fun y ↦ φ (x - y) * ψ y)
          ((hφ.comp (measurable_const.sub measurable_id)).mul hv).aemeasurable]
    rw [h1,
      lintegral_add_fun (μ.restrict A)
        (fun x ↦ (∫⁻ y, u (x - y) * v y ∂μ) + ∫⁻ y, u (x - y) * ψ y ∂μ)
        (fun x ↦ (∫⁻ y, φ (x - y) * v y ∂μ) + ∫⁻ y, φ (x - y) * ψ y ∂μ)
        ((h_inner_meas u v hu hv).add (h_inner_meas u ψ hu hψ)).aemeasurable,
      lintegral_add_fun (μ.restrict A) (fun x ↦ ∫⁻ y, u (x - y) * v y ∂μ)
        (fun x ↦ ∫⁻ y, u (x - y) * ψ y ∂μ) (h_inner_meas u v hu hv).aemeasurable,
      lintegral_add_fun (μ.restrict A) (fun x ↦ ∫⁻ y, φ (x - y) * v y ∂μ)
        (fun x ↦ ∫⁻ y, φ (x - y) * ψ y ∂μ) (h_inner_meas φ v hφ hv).aemeasurable]
  -- Step 2: Bound each of the four cross-terms
  have hT1 : ∫⁻ x in A, ∫⁻ y, u (x - y) * v y ∂μ ∂μ ≤ (∫⁻ z, u z ∂μ) * ∫⁻ y, v y ∂μ := by
    calc
      ∫⁻ x in A, ∫⁻ y, u (x - y) * v y ∂μ ∂μ
        ≤ ∫⁻ x, ∫⁻ y, u (x - y) * v y ∂μ ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y, ∫⁻ x, u (x - y) * v y ∂μ ∂μ := lintegral_lintegral_swap
          ((hu.comp (measurable_fst.sub measurable_snd)).mul
            (hv.comp measurable_snd)).aemeasurable
      _ = ∫⁻ y, (∫⁻ x, u (x - y) ∂μ) * v y ∂μ := lintegral_congr fun y ↦
          lintegral_mul_const _ (hu.comp (measurable_id.sub measurable_const))
      _ = ∫⁻ y, (∫⁻ z, u z ∂μ) * v y ∂μ :=
          lintegral_congr fun y ↦ by rw [lintegral_sub_right_eq_self u y]
      _ = (∫⁻ z, u z ∂μ) * ∫⁻ y, v y ∂μ := lintegral_const_mul _ hv
  have hT2 : ∫⁻ x in A, ∫⁻ y, u (x - y) * ψ y ∂μ ∂μ ≤
      (∫⁻ z, u z ∂μ) * (ENNReal.ofReal t * b) := by
    calc
      ∫⁻ x in A, ∫⁻ y, u (x - y) * ψ y ∂μ ∂μ
        ≤ ∫⁻ x in A, ∫⁻ y, u (x - y) * b ∂μ ∂μ := setLIntegral_mono' hA fun x _ ↦
            lintegral_mono fun y ↦ mul_le_mul_right (min_le_right _ _) _
      _ = ∫⁻ _ in A, (∫⁻ z, u z ∂μ) * b ∂μ := by
            refine setLIntegral_congr_fun hA fun x _ ↦ ?_
            have hum : Measurable fun y ↦ u (x - y) :=
              hu.comp (measurable_const.sub measurable_id)
            rw [lintegral_mul_const _ hum]
            congr 1
            have hmp := measurePreserving_sub_left_of_right_invariant μ x
            simpa using hmp.lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding u
      _ = (∫⁻ z, u z ∂μ) * (ENNReal.ofReal t * b) := by rw [setLIntegral_const, hμA]; ring
  have hT3 : ∫⁻ x in A, ∫⁻ y, φ (x - y) * v y ∂μ ∂μ ≤ (ENNReal.ofReal t * a) * ∫⁻ y, v y ∂μ := by
    calc
      ∫⁻ x in A, ∫⁻ y, φ (x - y) * v y ∂μ ∂μ
        ≤ ∫⁻ x in A, ∫⁻ y, a * v y ∂μ ∂μ := setLIntegral_mono' hA fun x _ ↦
            lintegral_mono fun y ↦ mul_le_mul_left (min_le_right _ _) _
      _ = ∫⁻ _ in A, (a * ∫⁻ y, v y ∂μ) ∂μ :=
            setLIntegral_congr_fun hA fun x _ ↦ lintegral_const_mul _ hv
      _ = (ENNReal.ofReal t * a) * ∫⁻ y, v y ∂μ := by rw [setLIntegral_const, hμA]; ring
  have hT4 : ∫⁻ x in A, ∫⁻ y, φ (x - y) * ψ y ∂μ ∂μ ≤
      ENNReal.ofReal t * (ENNReal.ofReal t * (a * b) +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s) := by
    calc
      ∫⁻ x in A, ∫⁻ y, φ (x - y) * ψ y ∂μ ∂μ
        ≤ ∫⁻ _ in A, (ENNReal.ofReal t * (a * b) +
              ∫⁻ s in Ioi t, μ.decreasingRearrangement f s *
                μ.decreasingRearrangement g s) ∂μ := by
            refine setLIntegral_mono' hA fun x _ ↦ ?_
            have hsub_eq : μ.decreasingRearrangement (fun y ↦ φ (x - y)) =
                μ.decreasingRearrangement φ :=
              ((measurePreserving_sub_left_of_right_invariant μ x).equimeasurable_comp
                hφ.aemeasurable).decreasingRearrangement_eq
            calc
              ∫⁻ y, φ (x - y) * ψ y ∂μ
                ≤ ∫⁻ s in Ioi 0, μ.decreasingRearrangement (fun y ↦ φ (x - y)) s *
                    μ.decreasingRearrangement ψ s :=
                  lintegral_mul_le_lintegral_decreasingRearrangement_mul
                    (hφ.comp (measurable_const.sub measurable_id)).aemeasurable hψ.aemeasurable
              _ = ENNReal.ofReal t * (a * b) +
                    ∫⁻ s in Ioi t, μ.decreasingRearrangement f s *
                      μ.decreasingRearrangement g s := by
                  rw [hsub_eq, lintegral_decreasingRearrangement_min_mul_min μ f g ht]
      _ = ENNReal.ofReal t * (ENNReal.ofReal t * (a * b) +
            ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s) := by
            rw [setLIntegral_const, hμA, mul_comm]
  -- Step 3: Recombine the four bounds using ∫⁻ (f - f*(t)) + t * f*(t) = t * f**(t)
  have hf_sub_id : ∫⁻ z, u z ∂μ + ENNReal.ofReal t * a =
      ENNReal.ofReal t * μ.maximalRearrangement f t := by
    rw [ofReal_mul_maximalRearrangement, ← integratedDecreasingRearrangement_apply,
      integratedDecreasingRearrangement_eq_lintegral_sub μ hf.aemeasurable t]
  have hg_sub_id : ∫⁻ y, v y ∂μ + ENNReal.ofReal t * b =
      ENNReal.ofReal t * μ.maximalRearrangement g t := by
    rw [ofReal_mul_maximalRearrangement, ← integratedDecreasingRearrangement_apply,
      integratedDecreasingRearrangement_eq_lintegral_sub μ hg.aemeasurable t]
  rw [h_split_int]
  calc
    ((∫⁻ x in A, ∫⁻ y, u (x - y) * v y ∂μ ∂μ) +
        ∫⁻ x in A, ∫⁻ y, u (x - y) * ψ y ∂μ ∂μ) +
      ((∫⁻ x in A, ∫⁻ y, φ (x - y) * v y ∂μ ∂μ) +
        ∫⁻ x in A, ∫⁻ y, φ (x - y) * ψ y ∂μ ∂μ)
      ≤ ((∫⁻ z, u z ∂μ) * ∫⁻ y, v y ∂μ + (∫⁻ z, u z ∂μ) * (ENNReal.ofReal t * b)) +
          ((ENNReal.ofReal t * a) * ∫⁻ y, v y ∂μ +
            ENNReal.ofReal t * (ENNReal.ofReal t * (a * b) +
              ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s)) :=
        add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)
    _ = (∫⁻ z, u z ∂μ + ENNReal.ofReal t * a) * (∫⁻ y, v y ∂μ + ENNReal.ofReal t * b) +
          ENNReal.ofReal t *
            ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s := by
        ring
    _ = ENNReal.ofReal t * (ENNReal.ofReal t * μ.maximalRearrangement f t *
          μ.maximalRearrangement g t +
          ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s) := by
        rw [hf_sub_id, hg_sub_id]; ring

/-- **O'Neil's convolution rearrangement inequality** for `ℝ≥0∞`-valued functions: on a measurable
additive commutative group `G` equipped with an atomless, `s`-finite, right-translation-invariant,
and reflection-invariant measure `μ`, for any `μ`-almost everywhere measurable `f, g : G → ℝ≥0∞`
and any `t > 0` with `ENNReal.ofReal t ≤ μ Set.univ`,
```
μ.maximalRearrangement (fun x ↦ ∫⁻ y, f (x - y) * g y ∂μ) t ≤
  ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t +
    ∫⁻ s in Set.Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s
```
-/
theorem oneil_maximalRearrangement_lintegral_convolution_le
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [IsAtomless μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {t : ℝ} (ht : 0 < t) (htμ : ENNReal.ofReal t ≤ μ Set.univ) :
    μ.maximalRearrangement (fun x ↦ ∫⁻ y, f (x - y) * g y ∂μ) t ≤
      ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement f s * μ.decreasingRearrangement g s := by
  have hff₀ : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  have hgg₀ : g =ᵐ[μ] hg.mk g := hg.ae_eq_mk
  have h_conv_eq : (fun x ↦ ∫⁻ y, f (x - y) * g y ∂μ) =
      fun x ↦ ∫⁻ y, hf.mk f (x - y) * hg.mk g y ∂μ := by
    ext x
    refine lintegral_congr_ae ?_
    have hsub : (fun y ↦ f (x - y)) =ᵐ[μ] fun y ↦ hf.mk f (x - y) :=
      (measurePreserving_sub_left_of_right_invariant μ x).quasiMeasurePreserving.ae_eq_comp hff₀
    filter_upwards [hsub, hgg₀] with y hy1 hy2
    rw [hy1, hy2]
  rw [h_conv_eq, maximalRearrangement_congr_ae μ hff₀, maximalRearrangement_congr_ae μ hgg₀,
    decreasingRearrangement_congr_ae μ hff₀, decreasingRearrangement_congr_ae μ hgg₀]
  by_contra hlt
  push Not at hlt
  have h_mul_lt := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top hlt
  rw [mul_comm _ (ENNReal.ofReal t), mul_comm _ (ENNReal.ofReal t)] at h_mul_lt
  have h_meas : Measurable fun x ↦ ∫⁻ y, hf.mk f (x - y) * hg.mk g y ∂μ :=
    ((hf.measurable_mk.comp (measurable_fst.sub measurable_snd)).mul
      (hg.measurable_mk.comp measurable_snd)).lintegral_prod_right'
  rw [ofReal_mul_maximalRearrangement μ (fun x ↦ ∫⁻ y, hf.mk f (x - y) * hg.mk g y ∂μ) t,
    lintegral_decreasingRearrangement_eq_iSup_setLIntegral μ h_meas.aemeasurable ht htμ]
    at h_mul_lt
  exact not_le_of_gt h_mul_lt (iSup₂_le fun A hA ↦ iSup_le fun hμA ↦
    setLIntegral_convolution_le_of_measurable μ hf.measurable_mk hg.measurable_mk ht hA hμA)

/-- **O'Neil's convolution rearrangement inequality** for Bochner convolutions: on a measurable
additive commutative group `G` equipped with an atomless, `s`-finite, right-translation-invariant,
and reflection-invariant measure `μ`, for any continuous bilinear map `L : E →L[𝕜] E' →L[𝕜] F`,
any `μ`-almost everywhere strongly measurable `f : G → E` and `g : G → E'`, and any `t > 0` with
`ENNReal.ofReal t ≤ μ Set.univ`,
```
μ.maximalRearrangement (fun x ↦ ‖(f ⋆[L, μ] g) x‖ₑ) t ≤
  ‖L‖ₑ * (ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
    μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
    ∫⁻ s in Set.Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
      μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s)
```
-/
theorem oneil_maximalRearrangement_convolution_le
    {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [IsAtomless μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {t : ℝ} (ht : 0 < t) (htμ : ENNReal.ofReal t ≤ μ Set.univ) :
    μ.maximalRearrangement (fun x ↦ ‖(f ⋆[L, μ] g) x‖ₑ) t ≤
      ‖L‖ₑ * (ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
        μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
          μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s) := by
  have h_ptwise : (fun x ↦ ‖(f ⋆[L, μ] g) x‖ₑ) ≤
      fun x ↦ ‖L‖ₑ * ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ∂μ := by
    intro x
    calc
      ‖(f ⋆[L, μ] g) x‖ₑ
        ≤ ∫⁻ y, ‖L (f y) (g (x - y))‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ‖L‖ₑ * (‖f y‖ₑ * ‖g (x - y)‖ₑ) ∂μ := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
              ← mul_assoc]
            exact ENNReal.ofReal_le_ofReal (L.le_opNorm₂ (f y) (g (x - y)))
      _ = ‖L‖ₑ * ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ = ‖L‖ₑ * ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ∂μ := by
            congr 1
            have hmp := measurePreserving_sub_left_of_right_invariant μ x
            simpa [sub_sub_cancel] using hmp.lintegral_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ ‖f (x - z)‖ₑ * ‖g z‖ₑ)
  calc
    μ.maximalRearrangement (fun x ↦ ‖(f ⋆[L, μ] g) x‖ₑ) t
      ≤ μ.maximalRearrangement (fun x ↦ ‖L‖ₑ * ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ∂μ) t :=
          maximalRearrangement_mono μ h_ptwise t
    _ = ‖L‖ₑ * μ.maximalRearrangement (fun x ↦ ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ∂μ) t :=
          maximalRearrangement_const_mul μ _ ‖L‖ₑ t
    _ ≤ ‖L‖ₑ * (ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
          μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
          ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
            μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s) :=
          mul_le_mul_right
            (oneil_maximalRearrangement_lintegral_convolution_le μ hf.eNorm hg.eNorm ht htμ) _

/-- Specialization of `MeasureTheory.Measure.oneil_maximalRearrangement_convolution_le` to
scalar-multiplication convolution `f ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] g`. -/
theorem oneil_maximalRearrangement_convolution_lsmul_le
    {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [IsAtomless μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    {f g : G → 𝕜} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {t : ℝ} (ht : 0 < t) (htμ : ENNReal.ofReal t ≤ μ Set.univ) :
    μ.maximalRearrangement (fun x ↦ ‖(f ⋆[ContinuousLinearMap.lsmul 𝕜 𝕜, μ] g) x‖ₑ) t ≤
      ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
        μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
        ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
          μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s := by
  let L : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.lsmul 𝕜 𝕜
  have hL : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_lsmul_le
  calc
    μ.maximalRearrangement (fun x ↦ ‖(f ⋆[L, μ] g) x‖ₑ) t
      ≤ ‖L‖ₑ * (ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
            μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
            ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
              μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s) :=
          oneil_maximalRearrangement_convolution_le μ L hf hg ht htμ
    _ ≤ 1 * (ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
          μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
          ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
            μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s) :=
          mul_le_mul hL le_rfl bot_le bot_le
    _ = ENNReal.ofReal t * μ.maximalRearrangement (fun x ↦ ‖f x‖ₑ) t *
          μ.maximalRearrangement (fun x ↦ ‖g x‖ₑ) t +
          ∫⁻ s in Ioi t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s *
            μ.decreasingRearrangement (fun x ↦ ‖g x‖ₑ) s := one_mul _

end ConvolutionInequality

section SharpnessWitnesses

private noncomputable def unitIntervalIndicatorReal : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator 1

private lemma measurable_unitIntervalIndicatorReal : Measurable unitIntervalIndicatorReal :=
  measurable_const.indicator measurableSet_Ioo

private lemma decreasingRearrangement_unitIntervalIndicatorReal (s : ℝ) :
    (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s =
      if ENNReal.ofReal s < 1 then 1 else 0 := by
  change (volume : Measure ℝ).decreasingRearrangement
      ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞)) s = _
  rw [decreasingRearrangement_indicator, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma lintegral_Ioc_decreasingRearrangement_unitIntervalIndicatorReal
    {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ s in Ioc 0 t,
      (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s = 1 := by
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 t) := by
    refine disjoint_iff_inter_eq_empty.2 ?_
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith [h1.2, h2]
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one ht, lintegral_union measurableSet_Ioc hdisj]
  have h1 : ∫⁻ s in Ioc 0 1,
      (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s = 1 := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    calc
      ∫⁻ s in Ioo (0 : ℝ) 1,
          (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s
        = ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            rw [decreasingRearrangement_unitIntervalIndicatorReal]
            refine ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot ?_)
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hs.2
      _ = 1 := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  have h2 : ∫⁻ s in Ioc 1 t,
      (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioc fun s hs ↦ ?_
    rw [decreasingRearrangement_unitIntervalIndicatorReal]
    have hlt : ¬ ENNReal.ofReal s < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact not_lt.2 hs.1.le
    simp [hlt]
  rw [h1, h2, add_zero]

private lemma lintegral_Ioi_decreasingRearrangement_unitIntervalIndicatorReal
    {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ s in Ioi t,
      (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s *
        (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s = 0 := by
  refine setLIntegral_eq_zero measurableSet_Ioi fun s (hs : t < s) ↦ ?_
  rw [decreasingRearrangement_unitIntervalIndicatorReal]
  have hlt : ¬ ENNReal.ofReal s < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact not_lt.2 (ht.trans_lt hs).le
  simp [hlt]

private noncomputable def selfConvUnitInterval (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, unitIntervalIndicatorReal (x - y) * unitIntervalIndicatorReal y

private lemma measurable_selfConvUnitInterval : Measurable selfConvUnitInterval :=
  ((measurable_unitIntervalIndicatorReal.comp (measurable_fst.sub measurable_snd)).mul
    (measurable_unitIntervalIndicatorReal.comp measurable_snd)).lintegral_prod_right'

private lemma selfConvolution_unitIntervalIndicatorReal_apply (x : ℝ) :
    selfConvUnitInterval x = ENNReal.ofReal (min 1 x - max 0 (x - 1)) := by
  have h_eq : (fun y ↦ unitIntervalIndicatorReal (x - y) * unitIntervalIndicatorReal y) =
      (Ioo (max 0 (x - 1)) (min 1 x)).indicator 1 := by
    ext y
    have h_iff : y ∈ Ioo (max 0 (x - 1)) (min 1 x) ↔ x - y ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 := by
      simp only [mem_Ioo, lt_min_iff, max_lt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1, h3⟩,
        fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h3, by linarith⟩, h4, by linarith⟩⟩
    by_cases hy : y ∈ Ioo (max 0 (x - 1)) (min 1 x)
    · obtain ⟨hxy, hy01⟩ := h_iff.1 hy
      simp [unitIntervalIndicatorReal, hy, hxy, hy01]
    · have hnot : ¬ (x - y ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1) := fun h ↦ hy (h_iff.2 h)
      by_cases hy01 : y ∈ Ioo 0 1
      · have hxy : x - y ∉ Ioo 0 1 := fun h ↦ hnot ⟨h, hy01⟩
        simp [unitIntervalIndicatorReal, hy, hxy, hy01]
      · simp [unitIntervalIndicatorReal, hy, hy01]
  rw [selfConvUnitInterval, h_eq, lintegral_indicator measurableSet_Ioo]
  simp [Real.volume_Ioo]

private lemma lintegral_selfConvolution_unitIntervalIndicatorReal :
    ∫⁻ x, selfConvUnitInterval x = 1 := by
  have hu1 : ∫⁻ x, unitIntervalIndicatorReal x = 1 := by
    rw [unitIntervalIndicatorReal, lintegral_indicator measurableSet_Ioo]
    simp [Real.volume_Ioo]
  have hm : Measurable fun p : ℝ × ℝ ↦
      unitIntervalIndicatorReal (p.1 - p.2) * unitIntervalIndicatorReal p.2 :=
    (measurable_unitIntervalIndicatorReal.comp (measurable_fst.sub measurable_snd)).mul
      (measurable_unitIntervalIndicatorReal.comp measurable_snd)
  rw [show (∫⁻ x, selfConvUnitInterval x) =
      ∫⁻ x, ∫⁻ y, unitIntervalIndicatorReal (x - y) * unitIntervalIndicatorReal y from rfl,
    lintegral_lintegral_swap hm.aemeasurable]
  calc
    ∫⁻ y, ∫⁻ x, unitIntervalIndicatorReal (x - y) * unitIntervalIndicatorReal y
      = ∫⁻ y, (∫⁻ x, unitIntervalIndicatorReal (x - y)) * unitIntervalIndicatorReal y :=
          lintegral_congr fun y ↦ lintegral_mul_const _
            (measurable_unitIntervalIndicatorReal.comp (measurable_id.sub measurable_const))
    _ = ∫⁻ y, 1 * unitIntervalIndicatorReal y := lintegral_congr fun y ↦ by
          rw [lintegral_sub_right_eq_self unitIntervalIndicatorReal y, hu1]
    _ = 1 := by simp [hu1]

private lemma le_decreasingRearrangement_selfConvolution_of_mem_Ioo
    (δ : ℝ) {c s : ℝ} (hδ1 : δ < 1) (hc0 : 0 < c) (hcδ : c < δ) (hs : s < 2 - 2 * δ) :
    ENNReal.ofReal c ≤ (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s := by
  refine le_of_lt ((lt_decreasingRearrangement_iff volume).2 ?_)
  have hsub : Ioo δ (2 - δ) ⊆ {x | ENNReal.ofReal c < selfConvUnitInterval x} := by
    intro x hx
    simp only [mem_Ioo] at hx
    simp only [mem_ofPred_eq, selfConvolution_unitIntervalIndicatorReal_apply]
    have h_val : δ ≤ min 1 x - max 0 (x - 1) := by
      rcases le_total x 1 with hx1 | hx1
      · rw [max_eq_left (by linarith), min_eq_right hx1]; linarith
      · rw [max_eq_right (by linarith), min_eq_left hx1]; linarith
    exact (ENNReal.ofReal_lt_ofReal_iff (hc0.trans (hcδ.trans_le h_val))).2
      (hcδ.trans_le h_val)
  calc
    ENNReal.ofReal s < ENNReal.ofReal (2 - 2 * δ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hs
    _ = volume (Ioo δ (2 - δ)) := by rw [Real.volume_Ioo]; ring_nf
    _ ≤ volume {x | ENNReal.ofReal c < selfConvUnitInterval x} := measure_mono hsub

/-- Sharpness witness for O'Neil's convolution inequality on `(ℝ, volume)`: for the unit-interval
indicator `f = g = (Set.Ioo (0 : ℝ) 1).indicator 1` and `t = 2`, O'Neil's inequality holds with
exact equality. -/
theorem exists_oneil_lintegral_convolution_eq_real :
    ∃ (f g : ℝ → ℝ≥0∞) (t : ℝ), AEMeasurable f volume ∧ AEMeasurable g volume ∧ 0 < t ∧
      volume.maximalRearrangement (fun x ↦ ∫⁻ y, f (x - y) * g y) t =
        ENNReal.ofReal t * volume.maximalRearrangement f t * volume.maximalRearrangement g t +
          ∫⁻ s in Ioi t, volume.decreasingRearrangement f s *
            volume.decreasingRearrangement g s := by
  refine ⟨unitIntervalIndicatorReal, unitIntervalIndicatorReal, 2,
    measurable_unitIntervalIndicatorReal.aemeasurable,
    measurable_unitIntervalIndicatorReal.aemeasurable, by norm_num, ?_⟩
  change volume.maximalRearrangement selfConvUnitInterval 2 = _
  have hh_zero : ∀ s : ℝ, 2 < s →
      (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s = 0 := by
    intro s hs
    rw [← nonpos_iff_eq_zero, decreasingRearrangement_le_iff]
    have hsub : {x | (0 : ℝ≥0∞) < selfConvUnitInterval x} ⊆ Ioo 0 2 := by
      intro x (hx : 0 < selfConvUnitInterval x)
      rw [selfConvolution_unitIntervalIndicatorReal_apply, ENNReal.ofReal_pos] at hx
      simp only [mem_Ioo]
      constructor <;> by_contra hle <;> push Not at hle
      · have : min 1 x ≤ max 0 (x - 1) := le_trans (min_le_right _ _) (le_max_of_le_left hle)
        linarith
      · have : min 1 x ≤ max 0 (x - 1) :=
          le_trans (min_le_left _ _) (le_max_of_le_right (by linarith))
        linarith
    calc
      (volume : Measure ℝ) {x | (0 : ℝ≥0∞) < selfConvUnitInterval x}
        ≤ volume (Ioo (0 : ℝ) 2) := measure_mono hsub
      _ = ENNReal.ofReal 2 := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs.le
  have hh_ioc :
      ∫⁻ s in Ioc 0 2, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s = 1 := by
    have h_ioi :
        ∫⁻ s in Ioi 0, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s = 1 := by
      rw [lintegral_decreasingRearrangement volume measurable_selfConvUnitInterval.aemeasurable]
      exact lintegral_selfConvolution_unitIntervalIndicatorReal
    rw [← h_ioi, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi fun s hs ↦ hh_zero s hs, add_zero]
  rw [maximalRearrangement_of_pos _ _ (by norm_num : (0 : ℝ) < 2),
    maximalRearrangement_of_pos _ _ (by norm_num : (0 : ℝ) < 2),
    hh_ioc, lintegral_Ioc_decreasingRearrangement_unitIntervalIndicatorReal (by norm_num),
    lintegral_Ioi_decreasingRearrangement_unitIntervalIndicatorReal (by norm_num)]
  simp only [mul_one, add_zero]
  rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofReal_ne_top, one_mul]

/-- Strictness witness for O'Neil's convolution inequality on `(ℝ, volume)`: for
`f = g = (Set.Ioo (0 : ℝ) 1).indicator 1` and `t = 1`, O'Neil's inequality holds strictly. -/
theorem exists_oneil_lintegral_convolution_lt_real :
    ∃ (f g : ℝ → ℝ≥0∞) (t : ℝ), AEMeasurable f volume ∧ AEMeasurable g volume ∧ 0 < t ∧
      volume.maximalRearrangement (fun x ↦ ∫⁻ y, f (x - y) * g y) t <
        ENNReal.ofReal t * volume.maximalRearrangement f t * volume.maximalRearrangement g t +
          ∫⁻ s in Ioi t, volume.decreasingRearrangement f s *
            volume.decreasingRearrangement g s := by
  refine ⟨unitIntervalIndicatorReal, unitIntervalIndicatorReal, 1,
    measurable_unitIntervalIndicatorReal.aemeasurable,
    measurable_unitIntervalIndicatorReal.aemeasurable, zero_lt_one, ?_⟩
  change volume.maximalRearrangement selfConvUnitInterval 1 < _
  have h_pos_tail :
      0 < ∫⁻ s in Ioi 1, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s := by
    calc
      0 < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 8) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
            (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      _ = ∫⁻ _ in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal (1 / 8) := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; norm_num
      _ ≤ ∫⁻ s in Ioo (1 : ℝ) (3 / 2),
            (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s :=
          setLIntegral_mono' measurableSet_Ioo fun s hs ↦
            le_decreasingRearrangement_selfConvolution_of_mem_Ioo (1 / 4)
              (by norm_num) (by norm_num) (by norm_num) (by linarith [hs.2])
      _ ≤ ∫⁻ s in Ioi 1, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s :=
          lintegral_mono_set Ioo_subset_Ioi_self
  have h_sum :
      (∫⁻ s in Ioc 0 1, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s) +
        (∫⁻ s in Ioi 1, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s) =
        1 := by
    rw [← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_decreasingRearrangement volume measurable_selfConvUnitInterval.aemeasurable,
      lintegral_selfConvolution_unitIntervalIndicatorReal]
  have h_ioc_lt :
      ∫⁻ s in Ioc 0 1, (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s < 1 := by
    by_contra hge
    push Not at hge
    exact lt_irrefl 1 (h_sum ▸ lt_of_le_of_lt hge
      (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (h_sum ▸ le_self_add))
        h_pos_tail.ne'))
  rw [maximalRearrangement_of_pos _ _ zero_lt_one,
    maximalRearrangement_of_pos _ _ zero_lt_one,
    lintegral_Ioc_decreasingRearrangement_unitIntervalIndicatorReal le_rfl,
    lintegral_Ioi_decreasingRearrangement_unitIntervalIndicatorReal le_rfl]
  simpa using h_ioc_lt

/-- Tail-necessity witness on `(ℝ, volume)`: for `f = g = (Set.Ioo (0 : ℝ) 1).indicator 1` and
`t = 1 / 2`, the leading product term `ENNReal.ofReal t * f**(t) * g**(t)` is strictly smaller
than `(f * g)**(t)`, showing that the tail integral `∫⁻ s in Set.Ioi t, f*(s) * g*(s)` cannot
be omitted. -/
theorem exists_oneil_lintegral_convolution_tail_necessary_real :
    ∃ (f g : ℝ → ℝ≥0∞) (t : ℝ), AEMeasurable f volume ∧ AEMeasurable g volume ∧ 0 < t ∧
      ENNReal.ofReal t * volume.maximalRearrangement f t * volume.maximalRearrangement g t <
        volume.maximalRearrangement (fun x ↦ ∫⁻ y, f (x - y) * g y) t := by
  refine ⟨unitIntervalIndicatorReal, unitIntervalIndicatorReal, 1 / 2,
    measurable_unitIntervalIndicatorReal.aemeasurable,
    measurable_unitIntervalIndicatorReal.aemeasurable, by norm_num, ?_⟩
  change _ < volume.maximalRearrangement selfConvUnitInterval (1 / 2)
  have hu_half :
      (volume : Measure ℝ).maximalRearrangement unitIntervalIndicatorReal (1 / 2) = 1 := by
    rw [maximalRearrangement_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
    have h_ioc : ∫⁻ s in Ioc (0 : ℝ) (1 / 2),
        (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s =
          ENNReal.ofReal (1 / 2) := by
      calc
        ∫⁻ s in Ioc (0 : ℝ) (1 / 2),
            (volume : Measure ℝ).decreasingRearrangement unitIntervalIndicatorReal s
          = ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), (1 : ℝ≥0∞) := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              rw [decreasingRearrangement_unitIntervalIndicatorReal]
              refine ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot ?_)
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (hs.2.trans_lt (by norm_num))
        _ = ENNReal.ofReal (1 / 2) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
    rw [h_ioc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top]
  have hh_ge : ENNReal.ofReal (5 / 8) ≤
      (volume : Measure ℝ).maximalRearrangement selfConvUnitInterval (1 / 2) := by
    rw [maximalRearrangement_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
    have h_ioc : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (5 / 8) ≤
        ∫⁻ s in Ioc (0 : ℝ) (1 / 2),
          (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s := by
      calc
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (5 / 8)
          = ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (5 / 8) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) (1 / 2),
              (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s :=
              setLIntegral_mono' measurableSet_Ioo fun s hs ↦
                le_decreasingRearrangement_selfConvolution_of_mem_Ioo (3 / 4)
                  (by norm_num) (by norm_num) (by norm_num) (by linarith [hs.2])
        _ ≤ ∫⁻ s in Ioc (0 : ℝ) (1 / 2),
              (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s :=
              lintegral_mono_set Ioo_subset_Ioc_self
    calc
      ENNReal.ofReal (5 / 8)
        = (ENNReal.ofReal (1 / 2))⁻¹ * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (5 / 8)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel
              (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (1 / 2))⁻¹ *
            ∫⁻ s in Ioc (0 : ℝ) (1 / 2),
              (volume : Measure ℝ).decreasingRearrangement selfConvUnitInterval s :=
            mul_le_mul_right h_ioc _
  rw [hu_half, mul_one, mul_one]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)) hh_ge

end SharpnessWitnesses

end MeasureTheory.Measure
