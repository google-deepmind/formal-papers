/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.LocalEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# General (Non-Ergodic) Brin–Katok Local Entropy Formula

This module establishes the general (non-ergodic) Brin–Katok local entropy theorem (1983) on
compact Borel metric spaces for arbitrary invariant Borel probability measures (covering finite and
infinite Kolmogorov–Sinai entropy), via nested small-diameter partition upper bounds and
Hamming-ball / Borel–Cantelli lower bounds, together with finite-entropy real integrability
corollaries, stated directly on the canonical local entropy carriers
`PaperLib.MeasureTheory.brinKatokLowerEntropy` and `PaperLib.MeasureTheory.brinKatokUpperEntropy`
from `PaperLib.Dynamics.Ergodic.BrinKatok.Basic`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.MeasureTheory.lintegral_brinKatokUpperEntropy_le_kolmogorovSinaiEntropy`: integrated
  Brin–Katok upper bound via nested small-diameter partitions and Shannon–McMillan–Breiman.
- `PaperLib.MeasureTheory.ae_condInfoFun_iSup_le_brinKatokLowerEntropy`,
  `PaperLib.MeasureTheory.kolmogorovSinaiEntropy_le_lintegral_brinKatokLowerEntropy`: pointwise and
  integrated Brin–Katok lower bounds via compact-core separation and Hamming-ball counting.
- `PaperLib.MeasureTheory.ae_brinKatokLowerEntropy_eq_brinKatokUpperEntropy`,
  `PaperLib.MeasureTheory.ae_hasLocalEntropy_brinKatokUpperEntropy`,
  `PaperLib.MeasureTheory.lintegral_brinKatokLowerEntropy_eq_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.lintegral_brinKatokUpperEntropy_eq_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.ae_lt_top_brinKatokUpperEntropy`,
  `PaperLib.MeasureTheory.ae_lt_top_brinKatokLowerEntropy`,
  `PaperLib.MeasureTheory.integrable_toReal_brinKatokUpperEntropy`,
  `PaperLib.MeasureTheory.integrable_toReal_brinKatokLowerEntropy`,
  `PaperLib.MeasureTheory.integral_toReal_brinKatokUpperEntropy_eq_toReal_kolmogorovSinaiEntropy`,
  `PaperLib.MeasureTheory.integral_toReal_brinKatokLowerEntropy_eq_toReal_kolmogorovSinaiEntropy`:
  general Brin–Katok local entropy theorem and finite-entropy real integrability corollaries.

## References

- M. Brin and A. Katok, *On local entropy*, in *Geometric Dynamics* (Rio de Janeiro, 1981),
  Lecture Notes in Math. 1007, Springer, 1983, pp. 30–38, `doi:10.1007/bfb0061408`.
- T. Downarowicz, *Entropy in Dynamical Systems*, New Math. Monogr. 18, Cambridge University
  Press, 2011, `doi:10.1017/cbo9780511976155`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia Math. Appl. 54, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511809187`.
- P. Walters, *An Introduction to Ergodic Theory*, Grad. Texts in Math. 79, Springer-Verlag,
  1982, `doi:10.1007/978-1-4612-5775-2`.
* Maria Carvalho, Sebastián A. Pérez, *A formula for the local metric pressure*,
  arXiv:1901.07198 (2019) (source licensed under CC BY 4.0).
-/

public section

open Dynamics Filter Finset Function Set _root_.MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Brin–Katok Upper Bound via Nested Small-Diameter Partitions -/

section UpperBound

variable {X : Type*}

private lemma exists_atom_mem_parts (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
  exact ⟨A, hA, hxA⟩

private lemma eq_of_mem_parts_of_mem {P : Finpartition (Set.univ : Set X)}
    {A B : Set X} (hA : A ∈ P.parts) (hB : B ∈ P.parts) {x : X} (hxA : x ∈ A) (hxB : x ∈ B) :
    A = B := by by_contra hne; exact Set.disjoint_left.mp (P.disjoint hA hB hne) hxA hxB

private lemma exists_subset_preimage_of_mem_dynRef {P : Finpartition (Set.univ : Set X)}
    {f : X → X} : ∀ {n k : ℕ}, k < n → ∀ {A : Set X}, A ∈ (P.dynamicalRefinement f n).parts →
      ∃ C ∈ P.parts, A ⊆ f^[k] ⁻¹' C
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, A, hA => by
      rw [Finpartition.dynamicalRefinement_succ] at hA
      obtain ⟨_, C, D, ⟨hC, _, hB⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hA
      cases k with
      | zero => exact ⟨C, hC, Set.inter_subset_left⟩
      | succ k' =>
        obtain ⟨C', hC', hBC'⟩ :=
          exists_subset_preimage_of_mem_dynRef (Nat.lt_of_succ_lt_succ hk) hB
        exact ⟨C', hC', Set.inter_subset_right.trans fun x hx ↦ by
          simpa [Set.mem_preimage, Function.iterate_succ_apply] using hBC' hx⟩

private lemma eq_of_forall_mem_preimage_dynRef {P : Finpartition (Set.univ : Set X)} {f : X → X} :
    ∀ (n : ℕ) {A₁ A₂ : Set X},
      A₁ ∈ (P.dynamicalRefinement f n).parts → A₂ ∈ (P.dynamicalRefinement f n).parts →
      (∀ k < n, ∃ C ∈ P.parts, A₁ ⊆ f^[k] ⁻¹' C ∧ A₂ ⊆ f^[k] ⁻¹' C) → A₁ = A₂
  | 0, _, _, h1, h2, _ =>
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h1)).trans
        (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h2)).symm
  | n + 1, _, _, h1, h2, hall => by
      rw [Finpartition.dynamicalRefinement_succ] at h1 h2
      obtain ⟨h1ne, C₁, B₁, ⟨hC₁, _, hB₁⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using h1
      obtain ⟨h2ne, C₂, B₂, ⟨hC₂, _, hB₂⟩, rfl⟩ := by
        simpa [Finpartition.parts_inf, Set.bot_eq_empty] using h2
      obtain ⟨x₁, hx₁C, hx₁D⟩ := h1ne
      obtain ⟨x₂, hx₂C, hx₂D⟩ := h2ne
      have hC_eq : C₁ = C₂ := by
        obtain ⟨C, hC, h1C, h2C⟩ := hall 0 (Nat.zero_lt_succ n)
        exact (eq_of_mem_parts_of_mem hC₁ hC hx₁C (h1C ⟨hx₁C, hx₁D⟩)).trans
          (eq_of_mem_parts_of_mem hC₂ hC hx₂C (h2C ⟨hx₂C, hx₂D⟩)).symm
      have hB_eq : B₁ = B₂ := eq_of_forall_mem_preimage_dynRef n hB₁ hB₂ fun k hk ↦ by
        obtain ⟨C, hC, h1C, h2C⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        obtain ⟨E₁, hE₁, hBE₁⟩ := exists_subset_preimage_of_mem_dynRef hk hB₁
        obtain ⟨E₂, hE₂, hBE₂⟩ := exists_subset_preimage_of_mem_dynRef hk hB₂
        have he1 := eq_of_mem_parts_of_mem hE₁ hC (hBE₁ hx₁D)
          (by simpa [Function.iterate_succ_apply] using h1C ⟨hx₁C, hx₁D⟩)
        have he2 := eq_of_mem_parts_of_mem hE₂ hC (hBE₂ hx₂D)
          (by simpa [Function.iterate_succ_apply] using h2C ⟨hx₂C, hx₂D⟩)
        exact ⟨C, hC, he1 ▸ hBE₁, he2 ▸ hBE₂⟩
      rw [hC_eq, hB_eq]

private lemma dynamicalRefinement_mono_left {P Q : Finpartition (Set.univ : Set X)} (hPQ : P ≤ Q)
    (f : X → X) (n : ℕ) : P.dynamicalRefinement f n ≤ Q.dynamicalRefinement f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    exact inf_le_inf hPQ (Finpartition.preimage_mono ih f)

private lemma exists_finpartition_diam_lt [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet A) ∧ (∀ A ∈ P.parts, ∀ x ∈ A, ∀ y ∈ A, dist x y < ε) := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
  let s : Finset X := ht_fin.toFinset
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : Fin s.card → Set X := fun r ↦ Metric.ball (e r).val (ε / 2)
  let D : Fin s.card → Set X := fun r ↦ B r \ ⋃ (j : Fin s.card) (_ : j < r), B j
  have hD_disj : Pairwise (Disjoint on D) := fun r₁ r₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨r₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨r₂, hgt, hx₂.1⟩)
  have hD_univ : (⋃ r : Fin s.card, D r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    have hex : ∃ n : ℕ, ∃ hn : n < s.card, x ∈ B ⟨n, hn⟩ :=
      ⟨(e.symm ⟨c, ht_fin.mem_toFinset.mpr hct⟩).val,
          (e.symm ⟨c, ht_fin.mem_toFinset.mpr hct⟩).isLt,
        by simpa [B] using hxc⟩
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hxj ↦ Nat.not_lt.mpr (Nat.find_min' hex ⟨j.isLt, hxj⟩) hj
  let P : Finpartition (Set.univ : Set X) := Finpartition.ofErase (Finset.univ.image D)
    (Finset.supIndep_iff_pairwiseDisjoint.mpr fun u hu v hv huv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hD_disj fun h ↦ huv (congrArg D h))
    (by rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sUnion_range, hD_univ])
  refine ⟨P, fun A hA ↦ ?_, fun A hA x hx y hy ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA).2
    have hxB : dist x (e r).val < ε / 2 := Metric.mem_ball.mp (Set.sdiff_subset hx)
    have hyB : dist y (e r).val < ε / 2 := Metric.mem_ball.mp (Set.sdiff_subset hy)
    have htri := dist_triangle x (e r).val y; rw [dist_comm (e r).val y] at htri; linarith

private lemma exists_nested_finpartition_seq [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    ∃ Q : ℕ → Finpartition (Set.univ : Set X), Antitone Q ∧
      (∀ k : ℕ, ∀ A ∈ (Q k).parts, MeasurableSet A) ∧
      (∀ k : ℕ, ∀ A ∈ (Q k).parts, ∀ x ∈ A, ∀ y ∈ A, dist x y < 1 / ((k : ℝ) + 1)) := by
  choose R hR_meas hR_diam using fun k : ℕ ↦
    exists_finpartition_diam_lt (X := X) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  let Q : ℕ → Finpartition (Set.univ : Set X) := Nat.rec (R 0) fun k qk ↦ qk ⊓ R (k + 1)
  refine ⟨Q, antitone_nat_of_succ_le fun k ↦ inf_le_left, fun k ↦ ?_, fun k A hA x hx y hy ↦ ?_⟩
  · induction k with
    | zero => exact hR_meas 0
    | succ k ih => exact fun _ hC ↦ Finpartition.measurableSet_of_mem_inf ih (hR_meas (k + 1)) hC
  · have hQ_le_R : Q k ≤ R k := by
      cases k with | zero => exact le_rfl | succ k => exact inf_le_right
    obtain ⟨C, hC, hAC⟩ := hQ_le_R hA; exact hR_diam k C hC x (hAC hx) y (hAC hy)

private lemma atom_dynRef_subset_bowenBall [PseudoMetricSpace X]
    {P : Finpartition (Set.univ : Set X)} {f : X → X} {ε : ℝ}
    (hdiam : ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) (n : ℕ) {A : Set X}
    (hA : A ∈ (P.dynamicalRefinement f n).parts) {x : X} (hx : x ∈ A) :
    A ⊆ bowenBall f n x ε := fun y hy k hk ↦ by
  obtain ⟨C, hC, hAC⟩ := exists_subset_preimage_of_mem_dynRef hk hA
  exact hdiam C hC _ (hAC hy) _ (hAC hx)

private lemma ae_notMem_zero_parts [MeasurableSpace X] (μ : Measure X)
    (P : Finpartition (Set.univ : Set X)) :
    ∀ᵐ x ∂μ, ∀ A ∈ P.parts, x ∈ A → μ A ≠ 0 := by
  let Z : Set X := ⋃ A ∈ P.parts.filter (fun A ↦ μ A = 0), A
  have hZ0 : μ Z = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have hnotZ : ∀ᵐ x ∂μ, x ∉ Z := by rw [ae_iff]; simpa using hZ0
  filter_upwards [hnotZ] with x hxZ A hA hxA h0
  exact hxZ (Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, h0⟩, hxA⟩)

private lemma ae_brinKatokUpperScale_le_condInfoFun [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} (hmp : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {ε : ℝ}
    (hdiam : ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) :
    ∀ᵐ x ∂μ, brinKatokUpperScale μ f ε x ≤
      ENNReal.ofReal (μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P |
        MeasurableSpace.invariants f] x) := by
  have hnotZ : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ A ∈ (P.dynamicalRefinement f n).parts, x ∈ A → μ A ≠ 0 :=
    ae_all_iff.mpr fun n ↦ ae_notMem_zero_parts μ (P.dynamicalRefinement f n)
  let I_inf : X → ℝ :=
    μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f]
  have hI_nn : 0 ≤ᵐ[μ] I_inf :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ condInfoFun_nonneg _ μ P _)
  filter_upwards [hmp.ae_tendsto_infoFun_dynamicalRefinement_div hP, hnotZ, hI_nn]
    with x hx_lim hxZ hx_nn
  refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_pos _ ↦ ?_
  let η : ℝ := (η_nn : ℝ); have hη : 0 < η := NNReal.coe_pos.mpr hη_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hx_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)))
  have hev_le : ∀ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞) ≤ ENNReal.ofReal (I_inf x + η) := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    obtain ⟨A, hA, hxA⟩ := exists_atom_mem_parts (P.dynamicalRefinement f n) x
    have hμA_ne : μ A ≠ 0 := hxZ n A hA hxA
    have hinfo := (hN n ((le_max_left N 1).trans hn)).le
    rw [infoFun_apply_of_mem μ hA hxA] at hinfo
    have hlog : -Real.log (μ.real A) ≤ (I_inf x + η) * n := by
      have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this; linarith
    have hneg_le : negLogENNReal (μ (bowenBall f n x ε)) ≤
        ENNReal.ofReal (I_inf x + η) * (n : ℝ≥0∞) := calc
      negLogENNReal (μ (bowenBall f n x ε)) ≤ negLogENNReal (μ A) :=
          negLogENNReal_anti (measure_mono (atom_dynRef_subset_bowenBall hdiam n hA hxA))
      _ = ENNReal.ofReal (-Real.log (μ.real A)) := by
          rw [negLogENNReal_of_ne_zero hμA_ne, Measure.real_def]
      _ ≤ ENNReal.ofReal ((I_inf x + η) * n) := ENNReal.ofReal_le_ofReal hlog
      _ = ENNReal.ofReal (I_inf x + η) * (n : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul (add_nonneg hx_nn hη.le), ENNReal.ofReal_natCast]
    calc negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)
        ≤ (ENNReal.ofReal (I_inf x + η) * (n : ℝ≥0∞)) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right hneg_le _
      _ = ENNReal.ofReal (I_inf x + η) :=
          ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)
  calc brinKatokUpperScale μ f ε x
      ≤ ENNReal.ofReal (I_inf x + η) := by
          rw [brinKatokUpperScale_def]
          exact limsup_le_of_le (by isBoundedDefault) hev_le
    _ = ENNReal.ofReal (I_inf x) + η_nn := by
          rw [ENNReal.ofReal_add hx_nn hη.le, ENNReal.ofReal_coe_nnreal]

private lemma ae_infoFun_le_of_le [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {P R : Finpartition (Set.univ : Set X)} (hRP : R ≤ P) :
    ∀ᵐ x ∂μ, infoFun μ P x ≤ infoFun μ R x := by
  filter_upwards [ae_notMem_zero_parts μ R] with x hxZ
  obtain ⟨B, hB, hxB⟩ := exists_atom_mem_parts R x; obtain ⟨A, hA, hBA⟩ := hRP hB
  have hμB_ne : μ B ≠ 0 := hxZ B hB hxB
  rw [infoFun_apply_of_mem μ hA (hBA hxB), infoFun_apply_of_mem μ hB hxB]
  exact neg_le_neg (Real.log_le_log (ENNReal.toReal_pos hμB_ne (measure_ne_top μ B))
    (measureReal_mono hBA))

/-- **Brin–Katok integrated upper bound**: on any compact Borel metric space with an `f`-invariant
Borel probability measure `μ`,
`∫⁻ x, brinKatokUpperEntropy μ f x ∂μ ≤ kolmogorovSinaiEntropy f μ`. -/
theorem lintegral_brinKatokUpperEntropy_le_kolmogorovSinaiEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hmp : MeasurePreserving f μ μ) :
    ∫⁻ x, brinKatokUpperEntropy μ f x ∂μ ≤ kolmogorovSinaiEntropy f μ := by
  obtain ⟨Q, hQ_anti, hQ_meas, hQ_diam⟩ := exists_nested_finpartition_seq (X := X)
  let I_inf : ℕ → X → ℝ := fun k ↦
    μ[condInfoFun (⨆ m : ℕ, futureSigma f (Q k) m) μ (Q k) | MeasurableSpace.invariants f]
  have hI_mono : ∀ k : ℕ, ∀ᵐ x ∂μ, I_inf k x ≤ I_inf (k + 1) x := fun k ↦ by
    have hinfo_le := ae_all_iff.mpr fun n ↦
      ae_infoFun_le_of_le (μ := μ) (dynamicalRefinement_mono_left (hQ_anti (Nat.le_succ k)) f n)
    filter_upwards [hmp.ae_tendsto_infoFun_dynamicalRefinement_div (hQ_meas k),
      hmp.ae_tendsto_infoFun_dynamicalRefinement_div (hQ_meas (k + 1)), hinfo_le]
      with x hxk hxk1 hle
    exact le_of_tendsto_of_tendsto hxk hxk1 (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (hle n) (one_div_nonneg.mpr (Nat.cast_nonneg n)))
  let g : ℕ → X → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (I_inf k x)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦ ENNReal.measurable_ofReal.comp
    ((stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le f)).measurable)
  let F : ℕ → X → ℝ≥0∞ := Nat.rec (g 0) fun k Fk x ↦ max (Fk x) (g (k + 1) x)
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    induction k with | zero => exact hg_meas 0 | succ k ih => exact ih.max (hg_meas (k + 1))
  have hF_ae_eq : ∀ k : ℕ, F k =ᵐ[μ] g k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      filter_upwards [ih, hI_mono k] with x hxk hk1
      change max (F k x) (g (k + 1) x) = g (k + 1) x
      rw [hxk, max_eq_right (ENNReal.ofReal_le_ofReal hk1)]
  have hup_ae : ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f x ≤ ⨆ k : ℕ, F k x := by
    have hscale := ae_all_iff.mpr fun k ↦
      ae_brinKatokUpperScale_le_condInfoFun hmp (hQ_meas k) (hQ_diam k)
    filter_upwards [hscale, ae_all_iff.mpr hF_ae_eq] with x hx hFx
    rw [brinKatokUpperEntropy_eq_iSup_inv_succ]
    exact iSup_le fun k ↦ ((hx k).trans_eq (hFx k).symm).trans (le_iSup (fun j ↦ F j x) k)
  have hlint_k : ∀ k : ℕ, ∫⁻ x, F k x ∂μ =
      ENNReal.ofReal (dynamicalPartitionEntropy f μ (Q k)) := fun k ↦ by
    rw [lintegral_congr_ae (hF_ae_eq k), ← ofReal_integral_eq_lintegral_ofReal integrable_condExp
        (condExp_nonneg (Eventually.of_forall fun _ ↦ condInfoFun_nonneg _ μ (Q k) _)),
      integral_condExp (MeasurableSpace.invariants_le f),
      hmp.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy (hQ_meas k)]
  calc ∫⁻ x, brinKatokUpperEntropy μ f x ∂μ ≤ ∫⁻ x, (⨆ k : ℕ, F k x) ∂μ := lintegral_mono_ae hup_ae
    _ = ⨆ k : ℕ, ∫⁻ x, F k x ∂μ :=
        lintegral_iSup hF_meas (monotone_nat_of_le_succ fun k x ↦ le_max_left _ _)
    _ = ⨆ k : ℕ, ENNReal.ofReal (dynamicalPartitionEntropy f μ (Q k)) := by simp_rw [hlint_k]
    _ ≤ kolmogorovSinaiEntropy f μ := iSup_le fun k ↦
        le_iSup₂ (f := fun (P : Finpartition (Set.univ : Set X))
          (_ : ∀ A ∈ P.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy f μ P))
          (Q k) (hQ_meas k)

end UpperBound

/-! ### Brin–Katok Lower Bound and Squeeze -/

section LowerBoundAndSqueeze

variable {X : Type*}

private lemma card_hamming_ball_le_exp {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) (S : Finset (Fin n → ι))
    (hS : ∀ w ∈ S, ∀ w' ∈ S,
      ((Finset.univ.filter fun k : Fin n ↦ w k ≠ w' k).card : ℝ) ≤ γ * n) :
    (S.card : ℝ) ≤ Real.exp ((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
      γ * Real.log (Fintype.card ι))) := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨w₀, hw₀S⟩ := hSne
    let K : ℕ := Nat.floor (γ * n)
    have hK_le : (K : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
    let diffSet : (Fin n → ι) → Finset (Fin n) := fun w ↦ Finset.univ.filter fun k ↦ w k ≠ w₀ k
    let subs : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).powerset.filter (·.card ≤ K)
    have hmaps : ∀ w ∈ S, diffSet w ∈ subs := fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Nat.le_floor (hS w hw w₀ hw₀S)⟩
    have hfiber : ∀ J ∈ subs,
        (S.filter fun w ↦ diffSet w = J).card ≤ (Fintype.card ι) ^ J.card := fun J _ ↦ by
      let φ : (Fin n → ι) → (J → ι) := fun w k ↦ w k.val
      have hinj : Set.InjOn φ (S.filter fun w ↦ diffSet w = J : Set (Fin n → ι)) := by
        intro w₁ h₁ w₂ h₂ heq; ext k
        by_cases hk : k ∈ J
        · exact congrFun heq ⟨k, hk⟩
        · have hk1 : w₁ k = w₀ k := by by_contra h; exact hk ((Finset.mem_filter.mp h₁).2 ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
          have hk2 : w₂ k = w₀ k := by by_contra h; exact hk ((Finset.mem_filter.mp h₂).2 ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
          rw [hk1, hk2]
      exact (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp)
    have hcard_sum : (S.card : ℝ) ≤ ∑ J ∈ subs, ((Fintype.card ι : ℝ) ^ J.card) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm ▸ Finset.sum_le_sum hfiber
    have h1m : 0 < 1 - γ := by linarith
    have hchernoff : ∑ J ∈ subs, (γ ^ J.card * (1 - γ) ^ (n - J.card)) ≤ 1 := by
      have hpart : (Finset.univ : Finset (Fin n)).powerset = (Finset.range (n + 1)).biUnion
          fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
        ext J; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨J.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J), trivial, rfl⟩
      have hfull : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
          γ ^ J.card * (1 - γ) ^ (n - J.card) = (γ + (1 - γ)) ^ n := by
        rw [add_pow, hpart, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2],
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
        · exact fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun J hJa hJb ↦
            hab ((Finset.mem_powersetCard.mp hJa).2.symm.trans (Finset.mem_powersetCard.mp hJb).2)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity).trans_eq (hfull.trans (by simp))
    let fac : ℝ := γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) * (Fintype.card ι : ℝ) ^ (-(γ * n))
    have hterm : ∀ J ∈ subs, ((Fintype.card ι : ℝ) ^ J.card) * fac ≤
        γ ^ J.card * (1 - γ) ^ (n - J.card) := fun J hJ ↦ by
      have hJle : (J.card : ℝ) ≤ γ * n := (Nat.cast_le.mpr (Finset.mem_filter.mp hJ).2).trans hK_le
      have hJn : J.card ≤ n := by simpa using Finset.card_le_univ J
      have hι_le : (Fintype.card ι : ℝ) ^ J.card * (Fintype.card ι : ℝ) ^ (-(γ * n)) ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith)
      have hpow_le : γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) ≤
          γ ^ J.card * (1 - γ) ^ (n - J.card) := by
        have hrew1 : γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n) =
            (1 - γ) ^ (n : ℝ) * (γ / (1 - γ)) ^ (γ * n) := by
          rw [Real.div_rpow hγ0.le h1m.le, div_eq_mul_inv, ← mul_assoc,
            mul_comm ((1 - γ) ^ (n : ℝ)), mul_assoc, ← Real.rpow_neg h1m.le,
            ← Real.rpow_add h1m]; congr 2; ring
        have hrew2 : γ ^ J.card * (1 - γ) ^ (n - J.card) =
            (1 - γ) ^ (n : ℝ) * (γ / (1 - γ)) ^ (J.card : ℝ) := by
          rw [Real.div_rpow hγ0.le h1m.le, Real.rpow_natCast, Real.rpow_natCast,
            Real.rpow_natCast, div_eq_mul_inv, ← mul_assoc, mul_comm ((1 - γ) ^ n), mul_assoc]
          congr 1; rw [← pow_sub₀ (1 - γ) h1m.ne' hJn]
        rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
          (div_pos hγ0 h1m) ((div_le_one h1m).mpr (by linarith)) hJle) (by positivity)
      calc ((Fintype.card ι : ℝ) ^ J.card) * fac =
            ((Fintype.card ι : ℝ) ^ J.card * (Fintype.card ι : ℝ) ^ (-(γ * n))) *
              (γ ^ (γ * n) * (1 - γ) ^ ((1 - γ) * n)) := by dsimp only [fac]; ring
        _ ≤ 1 * (γ ^ J.card * (1 - γ) ^ (n - J.card)) :=
            mul_le_mul hι_le hpow_le (by positivity) zero_le_one
        _ = γ ^ J.card * (1 - γ) ^ (n - J.card) := one_mul _
    have hfactor_eq : fac = Real.exp (-((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
        γ * Real.log (Fintype.card ι)))) := by
      dsimp only [fac]; rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1m,
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < Fintype.card ι),
        ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [Real.negMulLog]; ring
    have hmul_le : (S.card : ℝ) * fac ≤ 1 := calc
      (S.card : ℝ) * fac ≤ (∑ J ∈ subs, ((Fintype.card ι : ℝ) ^ J.card)) * fac :=
          mul_le_mul_of_nonneg_right hcard_sum (by positivity)
      _ = ∑ J ∈ subs, ((Fintype.card ι : ℝ) ^ J.card) * fac := Finset.sum_mul _ _ _
      _ ≤ ∑ J ∈ subs, (γ ^ J.card * (1 - γ) ^ (n - J.card)) := Finset.sum_le_sum hterm
      _ ≤ 1 := hchernoff
    rw [hfactor_eq] at hmul_le
    calc (S.card : ℝ) = ((S.card : ℝ) * Real.exp (-((n : ℝ) * (Real.negMulLog γ +
            Real.negMulLog (1 - γ) + γ * Real.log (Fintype.card ι))))) *
            Real.exp ((n : ℝ) * (Real.negMulLog γ + Real.negMulLog (1 - γ) +
              γ * Real.log (Fintype.card ι))) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp _ := mul_le_mul_of_nonneg_right hmul_le (Real.exp_pos _).le
      _ = Real.exp _ := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp [(Real.exp_pos _).le]

private lemma exists_compact_cores_sep [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hPne : P.parts.Nonempty) {t : ℝ} (ht : 0 < t) :
    ∃ (K : P.parts → Set X) (dMin : ℝ), (∀ A : P.parts, K A ⊆ A.val ∧ IsCompact (K A)) ∧
      μ (⋃ A : P.parts, K A)ᶜ < ENNReal.ofReal t ∧ 0 < dMin ∧
      ∀ A B : P.parts, A ≠ B → ∀ x ∈ K A, ∀ y ∈ K B, dMin ≤ dist x y := by
  classical
  have : Nonempty P.parts := Finset.Nonempty.coe_sort hPne
  choose K hKA hKcomp hKdiff using fun (A : P.parts) ↦
    (hP A.val A.property).exists_isCompact_sdiff_lt (measure_ne_top μ A.val)
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < t / (2 * P.parts.card))).ne'
  have hsep : ∀ A B : P.parts, A ≠ B →
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K A, ∀ y ∈ K B, d ≤ dist x y := fun A B hAB ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := (hKcomp A).exists_thickening_subset_open
      (hKcomp B).isClosed.isOpen_compl
      ((P.disjoint A.property B.property (fun h ↦ hAB (Subtype.ext h))).mono (hKA A)
          (hKA B)).subset_compl_right
    refine ⟨r, hr_pos, fun x hx y hy ↦ ?_⟩; by_contra hlt; push Not at hlt
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy
  let pairs := (Finset.univ : Finset (P.parts × P.parts)).filter fun p ↦ p.1 ≠ p.2
  choose dP hdP_pos hdP_le using fun (p : {p // p ∈ pairs}) ↦
    hsep p.val.1 p.val.2 (Finset.mem_filter.mp p.property).2
  let dMin : ℝ := if hne : pairs.Nonempty then
    (pairs.attach.image dP).min' (Finset.Nonempty.image (Finset.attach_nonempty_iff.mpr hne) _)
    else 1
  refine ⟨K, dMin, fun A ↦ ⟨hKA A, hKcomp A⟩, ?_, ?_, ?_⟩
  · have hsub : (⋃ A : P.parts, K A)ᶜ ⊆ ⋃ A : P.parts, (A.val \ K A) := fun x hx ↦
      let ⟨A, hA, hxA⟩ := exists_atom_mem_parts P x
      Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hxA, fun hK ↦ hx (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hK⟩)⟩
    have hreal_lt : ∑ A : P.parts, μ.real (A.val \ K A) < t :=
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun A _ ↦
        ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
          (hKdiff A)).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_le (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        calc (P.parts.card : ℝ) * (t / (2 * P.parts.card)) = t / 2 := by field_simp
          _ ≤ t := half_le_self ht.le)
    have hsum_eq : (∑ A : P.parts, μ (A.val \ K A)) =
        ENNReal.ofReal (∑ A : P.parts, μ.real (A.val \ K A)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
      exact Finset.sum_congr rfl fun A _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    exact ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans_lt
      (hsum_eq ▸ (ENNReal.ofReal_lt_ofReal_iff ht).mpr hreal_lt)
  · dsimp only [dMin]; split_ifs
    · rw [Finset.lt_min'_iff]; rintro d hd
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hd; exact hdP_pos p
    · exact zero_lt_one
  · intro A B hAB x hx y hy
    have hp : (A, B) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩
    have hne : pairs.Nonempty := ⟨(A, B), hp⟩
    have hle1 : dMin ≤ dP ⟨(A, B), hp⟩ := by
      dsimp only [dMin]; split_ifs
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem dP (Finset.mem_attach _ _))
    exact hle1.trans (hdP_le ⟨(A, B), hp⟩ x hx y hy)

private lemma exists_maximal_sep_ball_cover [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (n : ℕ) {ε c : ℝ} (hε : 0 < ε) (Bn : Set X)
    (hBn : ∀ x ∈ Bn, ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) < μ (bowenBall f n x (ε / 2))) :
    ∃ S : Finset X, (S : Set X) ⊆ Bn ∧ IsMetricSeparated f Bn n ε S ∧
      (S.card : ℝ) ≤ Real.exp ((n : ℝ) * c) ∧ Bn ⊆ ⋃ x ∈ S, bowenBall f n x ε := by
  classical
  have hdisj_card : ∀ S : Finset X, (S : Set X) ⊆ Bn → IsMetricSeparated f Bn n ε S →
      (S.card : ℝ) ≤ Real.exp ((n : ℝ) * c) := fun S hSB hSsep ↦ by
    have hSdisj : (S : Set X).PairwiseDisjoint fun x ↦ bowenBall f n x (ε / 2) :=
      fun x₁ hx₁ x₂ hx₂ hne ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        obtain ⟨k, hk, hdist⟩ := hSsep.2 hx₁ hx₂ hne
        have hd1 := mem_bowenBall_iff.mp hy₁ k hk; have hd2 := mem_bowenBall_iff.mp hy₂ k hk
        have htri := dist_triangle (f^[k] x₁) (f^[k] y) (f^[k] x₂)
        rw [dist_comm (f^[k] x₁) (f^[k] y)] at htri; linarith
    have hsum_le : (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) ≤ 1 := calc
      (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c))
          = ∑ _x ∈ S, ENNReal.ofReal (Real.exp (-(n : ℝ) * c)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, μ (bowenBall f n x (ε / 2)) := Finset.sum_le_sum fun x hx ↦ (hBn x (hSB hx)).le
        _ = μ (⋃ x ∈ S, bowenBall f n x (ε / 2)) := (measure_biUnion_finset hSdisj
            fun x _ ↦ (isOpen_bowenBall hf n x (ε / 2)).measurableSet).symm
        _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hreal_le : (S.card : ℝ) * Real.exp (-(n : ℝ) * c) ≤ 1 := by
      have htr := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at htr
    calc (S.card : ℝ) = ((S.card : ℝ) * Real.exp (-(n : ℝ) * c)) * Real.exp ((n : ℝ) * c) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp ((n : ℝ) * c) := by
          simpa using mul_le_mul_of_nonneg_right hreal_le (Real.exp_pos _).le
  let M : ℕ := Nat.floor (Real.exp ((n : ℝ) * c))
  let sizes : Finset ℕ := (Finset.range (M + 1)).filter fun m ↦
    ∃ S : Finset X, (S : Set X) ⊆ Bn ∧ IsMetricSeparated f Bn n ε S ∧ S.card = m
  have h0_mem : 0 ∈ sizes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M),
    ⟨∅, by simp, ⟨fun _ hx ↦ absurd hx (Finset.notMem_empty _),
      fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩, rfl⟩⟩
  let m₀ : ℕ := sizes.max' ⟨0, h0_mem⟩
  obtain ⟨S, hSB, hSsep, hScard⟩ := (Finset.mem_filter.mp (sizes.max'_mem ⟨0, h0_mem⟩)).2
  refine ⟨S, hSB, hSsep, hdisj_card S hSB hSsep, fun y hyB ↦ ?_⟩
  by_cases hyS : y ∈ S
  · exact Set.mem_iUnion₂.mpr
      ⟨y, hyS, mem_bowenBall_iff.mpr fun k _ ↦ by simpa [dist_self] using hε⟩
  · by_contra hnot; simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have hsep_ins : IsMetricSeparated f Bn n ε (insert y S : Finset X) := by
      refine ⟨Finset.coe_insert y S ▸ Set.insert_subset hyB hSB, fun u hu v hv huv ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · have hb := hnot v hv; rw [mem_bowenBall_iff] at hb; push Not at hb; exact hb
      · have hb := hnot u hu; rw [mem_bowenBall_iff] at hb; push Not at hb
        obtain ⟨k, hk, hd⟩ := hb; exact ⟨k, hk, by rwa [dist_comm]⟩
      · exact hSsep.2 hu hv huv
    have hins_le : m₀ + 1 ≤ M := by
      have := Nat.le_floor (hdisj_card (insert y S)
        (Finset.coe_insert y S ▸ Set.insert_subset hyB hSB) hsep_ins)
      rwa [Finset.card_insert_of_notMem hyS, hScard] at this
    exact absurd (Finset.le_max' sizes (m₀ + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hins_le), insert y S,
        Finset.coe_insert y S ▸ Set.insert_subset hyB hSB, hsep_ins,
        by rw [Finset.card_insert_of_notMem hyS, hScard]⟩)) (Nat.not_succ_le_self m₀)

private lemma ae_rat_lower_bound [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (a : ℚ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂μ, (a : ℝ) ≤
        μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f] x →
      ENNReal.ofReal ((a : ℝ) - 2 * η) ≤ brinKatokLowerEntropy μ f x := by
  classical
  by_cases haη : (a : ℝ) - 2 * η ≤ 0
  · exact Eventually.of_forall fun x _ ↦ by rw [ENNReal.ofReal_eq_zero.mpr haη]; exact zero_le
  push Not at haη
  let I_inf : X → ℝ :=
    μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f]
  have hPne : P.parts.Nonempty := P.parts_nonempty fun h0 ↦ by
    have := measure_univ (μ := μ); rw [h0, Set.bot_eq_empty, measure_empty] at this
    exact zero_ne_one this
  have : Nonempty P.parts := Finset.Nonempty.coe_sort hPne
  -- Step 1: Choose Hamming-ball error parameter `γ > 0` so `errFn γ < η / 2`.
  let errFn : ℝ → ℝ := fun t ↦
    Real.negMulLog (2 * t) + Real.negMulLog (1 - 2 * t) + (2 * t) * Real.log P.parts.card
  have hcont : Continuous errFn := by dsimp only [errFn]; fun_prop
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp <|
    (hcont.continuousAt (x := 0)).eventually <| by
      simp only [errFn, mul_zero, sub_zero, Real.negMulLog_zero, Real.negMulLog_one,
        zero_mul, add_zero]
      exact gt_mem_nhds (half_pos hη)
  let γ : ℝ := min (r₀ / 2) (1 / 8)
  have hγ_pos : 0 < γ := lt_min (half_pos hr₀_pos) (by norm_num)
  have h2γ_half : 2 * γ < 1 / 2 := by have : γ ≤ 1 / 8 := min_le_right _ _; linarith
  have hγ_err : errFn γ < η / 2 := by
    refine hr₀ ?_; rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  let Fail : Set X :=
    {x : X | (a : ℝ) ≤ I_inf x ∧ brinKatokLowerEntropy μ f x < ENNReal.ofReal ((a : ℝ) - 2 * η)}
  suffices hFail_lt : ∀ m : ℕ, μ Fail ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) by
    have hFail_zero : μ Fail = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
      rw [zero_add]; rcases eq_top_or_lt_top ε with rfl | hε_top
      · exact le_top
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top.ne)
        exact (hFail_lt m).trans ((ENNReal.ofReal_le_ofReal hm.le).trans_eq
          (ENNReal.ofReal_toReal hε_top.ne))
    have hnotF : ∀ᵐ x ∂μ, x ∉ Fail := by rw [ae_iff]; simpa using hFail_zero
    filter_upwards [hnotF] with x hx hIa; by_contra hlt; push Not at hlt; exact hx ⟨hIa, hlt⟩
  -- Step 2: Construct separated compact cores `K A ⊆ A` with small complement `Bbad`.
  intro m; let δ : ℝ := 1 / ((m : ℝ) + 1)
  obtain ⟨K, dMin, hK_prop, hBbad_enn, hdMin_pos, hdMin_le⟩ :=
    exists_compact_cores_sep (μ := μ) P hP hPne (by positivity : 0 < δ * γ / 2)
  have hKA := fun A ↦ (hK_prop A).1; have hKcomp := fun A ↦ (hK_prop A).2
  let ε : ℝ := dMin / 3; have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let Bbad : Set X := (⋃ A : P.parts, K A)ᶜ
  have hBbad_meas : MeasurableSet Bbad :=
    (MeasurableSet.iUnion fun A : P.parts ↦ (hKcomp A).isClosed.measurableSet).compl
  have hBbad_lt : μ.real Bbad < δ * γ / 2 :=
    ((ENNReal.toReal_lt_toReal (measure_ne_top μ Bbad) ENNReal.ofReal_ne_top).mpr
      hBbad_enn).trans_eq (ENNReal.toReal_ofReal (by positivity))
  -- Step 3: Bound the exceptional set `EBad` via Markov on the invariant conditional expectation.
  let gBad : X → ℝ := μ[Bbad.indicator (1 : X → ℝ) | MeasurableSpace.invariants f]
  let EBad : Set X := {x : X | γ / 2 ≤ gBad x}
  have hEBad_le : μ EBad ≤ ENNReal.ofReal δ := by
    have hg_nn : 0 ≤ᵐ[μ] gBad :=
      condExp_nonneg (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hg_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (gBad x)) μ :=
      (integrable_condExp (m := MeasurableSpace.invariants f)
        (μ := μ) (f := Bbad.indicator (1 : X → ℝ))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hmarkov : ENNReal.ofReal (γ / 2) * μ EBad ≤ ∫⁻ x, ENNReal.ofReal (gBad x) ∂μ :=
      (mul_le_mul_right (measure_mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx) _).trans <|
        mul_meas_ge_le_lintegral₀ hg_meas _
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp hg_nn,
      integral_condExp (MeasurableSpace.invariants_le f),
      show Bbad.indicator (1 : X → ℝ) = Bbad.indicator (fun _ ↦ 1) from rfl,
      integral_indicator_const _ hBbad_meas, smul_eq_mul, mul_one] at hmarkov
    have hreal : (γ / 2) * μ.real EBad ≤ μ.real Bbad := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
        ENNReal.toReal_ofReal measureReal_nonneg] at htr
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ EBad)]
    exact ENNReal.ofReal_le_ofReal
      (le_of_mul_le_mul_left (by linarith : (γ / 2) * μ.real EBad ≤ (γ / 2) * δ) (by positivity))
  -- Step 4: Define `Good N₀` and bound `μ (B n)` exponentially via maximal separated covers.
  let Good : ℕ → Set X := fun N ↦ {x : X | x ∉ EBad ∧ (a : ℝ) ≤ I_inf x ∧
    ∀ n ≥ N, (a : ℝ) - η / 2 ≤ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement f n) x ∧
      birkhoffAverage ℝ f (Bbad.indicator 1) n x ≤ γ}
  have hGood_ae : ∀ᵐ x ∂μ, x ∉ EBad → (a : ℝ) ≤ I_inf x → ∃ N₀ : ℕ, x ∈ Good N₀ := by
    filter_upwards [hmp.ae_tendsto_infoFun_dynamicalRefinement_div hP,
      hmp.ae_tendsto_birkhoffAverage_condExp ((integrable_const (1 : ℝ)).indicator hBbad_meas)]
      with x hx1 hx2 hxE hxIa
    have hg_lt : gBad x < γ := by have : gBad x < γ / 2 := not_le.mp hxE; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hx1.eventually (lt_mem_nhds (by linarith : (a : ℝ) - η / 2 < I_inf x))).and
        (hx2.eventually (gt_mem_nhds hg_lt)))
    exact ⟨N₀, hxE, hxIa, fun n hn ↦ ⟨(hN₀ n hn).1.le, (hN₀ n hn).2.le⟩⟩
  have hGood_bc : ∀ N₀ : ℕ, ∀ᵐ x ∂μ, x ∈ Good N₀ →
      ENNReal.ofReal ((a : ℝ) - 2 * η) ≤ brinKatokLowerEntropy μ f x := fun N₀ ↦ by
    let K₀ : ℕ := max N₀ 1
    let B : ℕ → Set X := fun n ↦ {x : X | x ∈ Good N₀ ∧
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ((a : ℝ) - 2 * η))) < μ (bowenBall f n x (ε / 2))}
    have hB_bound : ∀ n : ℕ, K₀ ≤ n → μ (B n) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * η)) := by
      intro n hnK
      have hn0 : N₀ ≤ n := (le_max_left _ _).trans hnK
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hnK)
      obtain ⟨S, _, _, hS_card_le, hS_cov⟩ := exists_maximal_sep_ball_cover hf n hε_pos (B n)
        fun _ hx ↦ hx.2
      have hUx_bound : ∀ x ∈ S, μ.real (B n ∩ bowenBall f n x ε) ≤
          Real.exp ((n : ℝ) * errFn γ) * Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2)) := fun x _ ↦ by
        let U : Set X := B n ∩ bowenBall f n x ε
        let 𝒜 : Finset (Set X) := (P.dynamicalRefinement f n).parts.filter fun A ↦ (A ∩ U).Nonempty
        have hA_meas : ∀ A ∈ 𝒜, μ.real A ≤ Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2)) := fun A hA ↦ by
          obtain ⟨hAp, y, hyA, hyU⟩ := Finset.mem_filter.mp hA
          have hinfo := (hyU.1.1.2.2 n hn0).1; rw [infoFun_apply_of_mem μ hAp hyA] at hinfo
          by_cases hμ0 : μ.real A = 0
          · rw [hμ0]; exact (Real.exp_pos _).le
          · have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0)
            have hlog : (n : ℝ) * ((a : ℝ) - η / 2) ≤ -Real.log (μ.real A) := by
              have := mul_le_mul_of_nonneg_left hinfo hn_pos.le
              rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this
            exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
        have h𝒜_card : (𝒜.card : ℝ) ≤ Real.exp ((n : ℝ) * errFn γ) := by
          choose itin hitin_sub using fun (A : {A // A ∈ 𝒜}) (k : Fin n) ↦
            exists_subset_preimage_of_mem_dynRef k.isLt (Finset.mem_filter.mp A.property).1
          have hinj : Function.Injective itin := fun A₁ A₂ heq ↦ Subtype.ext <|
            eq_of_forall_mem_preimage_dynRef n (Finset.mem_filter.mp A₁.property).1
              (Finset.mem_filter.mp A₂.property).1 fun k hk ↦ ⟨itin A₁ ⟨k, hk⟩,
                (hitin_sub A₁ ⟨k, hk⟩).1, (hitin_sub A₁ ⟨k, hk⟩).2,
                congrFun heq ⟨k, hk⟩ ▸ (hitin_sub A₂ ⟨k, hk⟩).2⟩
          let W : Finset (Fin n → P.parts) :=
            𝒜.attach.image fun A k ↦ ⟨itin A k, (hitin_sub A k).1⟩
          have hWcard : W.card = 𝒜.card := by
            rw [Finset.card_image_of_injective _ fun A₁ A₂ heq ↦ hinj (funext fun k ↦
              Subtype.ext_iff.mp (congrFun heq k)), Finset.card_attach]
          rw [← hWcard]
          have hW_ham : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
              ((Finset.univ.filter fun k : Fin n ↦ w₁ k ≠ w₂ k).card : ℝ) ≤ (2 * γ) * n := by
            intro w₁ hw₁ w₂ hw₂
            obtain ⟨A₁, -, rfl⟩ := Finset.mem_image.mp hw₁
            obtain ⟨A₂, -, rfl⟩ := Finset.mem_image.mp hw₂
            obtain ⟨y₁, hy₁A, hy₁B, hy₁ball⟩ := (Finset.mem_filter.mp A₁.property).2
            obtain ⟨y₂, hy₂A, hy₂B, hy₂ball⟩ := (Finset.mem_filter.mp A₂.property).2
            have hsub_bad : (Finset.univ.filter fun k : Fin n ↦
                  (⟨itin A₁ k, (hitin_sub A₁ k).1⟩ : P.parts) ≠
                  (⟨itin A₂ k, (hitin_sub A₂ k).1⟩ : P.parts)) ⊆
                (Finset.univ.filter fun k : Fin n ↦ f^[k.val] y₁ ∈ Bbad) ∪
                (Finset.univ.filter fun k : Fin n ↦ f^[k.val] y₂ ∈ Bbad) := fun k hk ↦ by
              have hne := (Finset.mem_filter.mp hk).2
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              by_contra hboth; push Not at hboth
              obtain ⟨C₁, h1K⟩ := Set.mem_iUnion.mp
                (Set.not_notMem.mp fun h ↦ hboth.1 (Finset.mem_univ k) h)
              obtain ⟨C₂, h2K⟩ := Set.mem_iUnion.mp
                (Set.not_notMem.mp fun h ↦ hboth.2 (Finset.mem_univ k) h)
              have hC1 := eq_of_mem_parts_of_mem C₁.property (hitin_sub A₁ k).1
                (hKA C₁ h1K) ((hitin_sub A₁ k).2 hy₁A)
              have hC2 := eq_of_mem_parts_of_mem C₂.property (hitin_sub A₂ k).1
                (hKA C₂ h2K) ((hitin_sub A₂ k).2 hy₂A)
              have hdist_ge := hdMin_le C₁ C₂ (fun h ↦ hne (Subtype.ext (hC1.symm.trans (h ▸ hC2))))
                _ h1K _ h2K
              have hd1 := mem_bowenBall_iff.mp hy₁ball k.val k.isLt
              have hd2 := mem_bowenBall_iff.mp hy₂ball k.val k.isLt
              have htri := dist_triangle (f^[k.val] y₁) (f^[k.val] x) (f^[k.val] y₂)
              rw [dist_comm (f^[k.val] x)
                  (f^[k.val] y₂)] at htri; dsimp only [ε] at hd1 hd2; linarith
            have hbirk_card : ∀ y : X, birkhoffAverage ℝ f (Bbad.indicator 1) n y ≤ γ →
                ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] y ∈ Bbad).card : ℝ) ≤ γ * n := by
              intro y hby
              have hsum_eq : birkhoffSum f (Bbad.indicator (1 : X → ℝ)) n y =
                  ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] y ∈ Bbad).card : ℝ) := by
                rw [birkhoffSum, Finset.sum_range, Finset.card_filter, Nat.cast_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : f^[k.val] y ∈ Bbad <;> simp [h]
              have havg : (n : ℝ)⁻¹ * ((Finset.univ.filter fun k : Fin n ↦
                  f^[k.val] y ∈ Bbad).card : ℝ) ≤ γ := by
                rw [← hsum_eq]; simpa [birkhoffAverage, smul_eq_mul] using hby
              have := mul_le_mul_of_nonneg_left havg hn_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at this
            have hc1 := hbirk_card y₁ (hy₁B.1.2.2 n hn0).2
            have hc2 := hbirk_card y₂ (hy₂B.1.2.2 n hn0).2
            have hcard_le : ((Finset.univ.filter fun k : Fin n ↦
                  (⟨itin A₁ k, (hitin_sub A₁ k).1⟩ : P.parts) ≠
                  (⟨itin A₂ k, (hitin_sub A₂ k).1⟩ : P.parts)).card : ℝ) ≤
                ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] y₁ ∈ Bbad).card : ℝ) +
                ((Finset.univ.filter fun k : Fin n ↦ f^[k.val] y₂ ∈ Bbad).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
            linarith
          simpa [errFn, Fintype.card_coe] using
            card_hamming_ball_le_exp n (by positivity : 0 < 2 * γ) h2γ_half W hW_ham
        have hU_sub : U ⊆ ⋃ A ∈ 𝒜, A := fun y hy ↦
          let ⟨A, hA, hyA⟩ := exists_atom_mem_parts (P.dynamicalRefinement f n) y
          Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, ⟨y, hyA, hy⟩⟩, hyA⟩
        have hdisj : (𝒜 : Set (Set X)).PairwiseDisjoint id := fun A hA C hC hne ↦
          (P.dynamicalRefinement f n).disjoint (Finset.mem_filter.mp hA).1
            (Finset.mem_filter.mp hC).1 hne
        have hmeas : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA ↦
          P.measurableSet_of_mem_dynamicalRefinement hP hf.measurable n (Finset.mem_filter.mp hA).1
        calc μ.real U ≤ μ.real (⋃ A ∈ 𝒜, A) := measureReal_mono hU_sub (measure_ne_top μ _)
          _ = ∑ A ∈ 𝒜, μ.real A := by
              simpa only [id_eq] using measureReal_biUnion_finset (s := 𝒜) (f := id)
                hdisj hmeas (fun _ _ ↦ measure_ne_top μ _)
          _ ≤ ∑ _A ∈ 𝒜, Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2)) := Finset.sum_le_sum hA_meas
          _ = (𝒜.card : ℝ) * Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.exp ((n : ℝ) * errFn γ) * Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2)) :=
              mul_le_mul_of_nonneg_right h𝒜_card (Real.exp_pos _).le
      have hB_enn : μ (B n) ≤ ∑ x ∈ S, μ (B n ∩ bowenBall f n x ε) := by
        refine (measure_mono fun y hy ↦ ?_).trans (measure_biUnion_finset_le _ _)
        obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp (hS_cov hy)
        exact Set.mem_iUnion₂.mpr ⟨x, hxS, hy, hyx⟩
      have hB_real : μ.real (B n) ≤ Real.exp (-(n : ℝ) * η) := by
        have h1 : μ.real (B n) ≤ ∑ x ∈ S, μ.real (B n ∩ bowenBall f n x ε) := by
          have := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) hB_enn
          simpa [Measure.real, ENNReal.toReal_sum] using this
        have hη_le : -3 * η / 2 + errFn γ ≤ -η := by linarith
        calc μ.real (B n) ≤ ∑ x ∈ S, μ.real (B n ∩ bowenBall f n x ε) := h1
          _ ≤ (S.card : ℝ) * (Real.exp ((n : ℝ) * errFn γ) *
                Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2))) :=
              (Finset.sum_le_sum hUx_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ Real.exp ((n : ℝ) * ((a : ℝ) - 2 * η)) *
                (Real.exp ((n : ℝ) * errFn γ) * Real.exp (-(n : ℝ) * ((a : ℝ) - η / 2))) :=
              mul_le_mul_of_nonneg_right hS_card_le (by positivity)
          _ = Real.exp ((n : ℝ) * (-3 * η / 2 + errFn γ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(n : ℝ) * η) :=
              Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hη_le (Nat.cast_nonneg n)).trans_eq
                (by ring))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B n))]
      exact ENNReal.ofReal_le_ofReal hB_real
    -- Step 5: Apply Borel–Cantelli on `Good N₀` and assemble the measure bound on `Fail`.
    have hsum_ne_top : (∑' k : ℕ, μ (B (k + K₀))) ≠ ∞ := by
      have hgeom : Summable fun k : ℕ ↦ (Real.exp (-η)) ^ k :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      have htop : (∑' k : ℕ, ENNReal.ofReal ((Real.exp (-η)) ^ k)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun k : ℕ ↦ (Real.exp (-η)) ^ k)
          (fun _ ↦ by positivity) hgeom]
        exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top htop (tsum_le_tsum fun k ↦ ?_)
      refine (hB_bound (k + K₀) (Nat.le_add_left K₀ k)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
      have hk_le : (k : ℝ) ≤ (k + K₀ : ℕ) := Nat.cast_le.mpr (Nat.le_add_right k K₀); nlinarith
    filter_upwards [ae_eventually_notMem hsum_ne_top] with x hx_not hxG
    have hev : ∀ᶠ n : ℕ in atTop, x ∉ B n := by
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hx_not
      refine eventually_atTop.mpr ⟨M₁ + K₀, fun n hn ↦ ?_⟩
      have hsub := hM₁ (n - K₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at hsub
    have hev_le : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((a : ℝ) - 2 * η) ≤
          negLogENNReal (μ (bowenBall f n x (ε / 2))) / (n : ℝ≥0∞) := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn _
      have hle_ball : μ (bowenBall f n x (ε / 2)) ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * ((a : ℝ) - 2 * η))) := by
        by_contra hlt; push Not at hlt; exact hn ⟨hxG, hlt⟩
      have hneg_ge : ENNReal.ofReal ((a : ℝ) - 2 * η) * (n : ℝ≥0∞) ≤
          negLogENNReal (μ (bowenBall f n x (ε / 2))) := calc
        ENNReal.ofReal ((a : ℝ) - 2 * η) * (n : ℝ≥0∞)
            = ENNReal.ofReal (((a : ℝ) - 2 * η) * (n : ℝ)) := by
                rw [ENNReal.ofReal_mul haη.le, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (-Real.log (Real.exp (-(n : ℝ) * ((a : ℝ) - 2 * η)))) := by
                rw [Real.log_exp]; congr 1; ring
        _ = negLogENNReal (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((a : ℝ) - 2 * η)))) :=
                (negLogENNReal_ofReal (Real.exp_pos _)).symm
        _ ≤ negLogENNReal (μ (bowenBall f n x (ε / 2))) := negLogENNReal_anti hle_ball
      calc ENNReal.ofReal ((a : ℝ) - 2 * η)
          = (ENNReal.ofReal ((a : ℝ) - 2 * η) * (n : ℝ≥0∞)) / (n : ℝ≥0∞) :=
              (ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
                (ENNReal.natCast_ne_top n)).symm
        _ ≤ negLogENNReal (μ (bowenBall f n x (ε / 2))) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right hneg_ge _
    calc ENNReal.ofReal ((a : ℝ) - 2 * η)
        ≤ brinKatokLowerScale μ f (ε / 2) x := by
            rw [brinKatokLowerScale_def]
            exact le_liminf_of_le (by isBoundedDefault) hev_le
      _ ≤ brinKatokLowerEntropy μ f x :=
          brinKatokLowerScale_le_brinKatokLowerEntropy μ f x (half_pos hε_pos)
  have hNull_good : μ (Fail ∩ (EBad ∪ ⋃ N₀ : ℕ, Good N₀)ᶜ) = 0 :=
    measure_mono_null (fun x ⟨hxF, hxNot⟩ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hxNot
      simp only [Set.mem_ofPred_eq, not_imp, not_exists]; exact ⟨hxNot.1, hxF.1, hxNot.2⟩)
      (ae_iff.mp hGood_ae)
  have hNull_bc : μ (⋃ N₀ : ℕ, Fail ∩ Good N₀) = 0 :=
    measure_iUnion_null fun N₀ ↦ measure_mono_null (fun x ⟨hxF, hxG⟩ ↦ by
      simp only [Set.mem_ofPred_eq]; exact fun h ↦ absurd (h hxG) hxF.2.not_ge)
      (ae_iff.mp (hGood_bc N₀))
  have hsub_fail : Fail ⊆ EBad ∪ (⋃ N₀ : ℕ, Fail ∩ Good N₀) ∪
      (Fail ∩ (EBad ∪ ⋃ N₀ : ℕ, Good N₀)ᶜ) := fun x hxF ↦ by
    by_cases hxE : x ∈ EBad
    · exact Or.inl (Or.inl hxE)
    · by_cases hxG : ∃ N₀ : ℕ, x ∈ Good N₀
      · obtain ⟨N₀, hxG0⟩ := hxG; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨N₀, hxF, hxG0⟩))
      · exact Or.inr ⟨hxF, fun h ↦ by
          rcases h with h | h; exacts [hxE h, hxG (Set.mem_iUnion.mp h)]⟩
  calc μ Fail ≤ μ EBad + μ (⋃ N₀ : ℕ, Fail ∩ Good N₀) +
          μ (Fail ∩ (EBad ∪ ⋃ N₀ : ℕ, Good N₀)ᶜ) :=
        (measure_mono hsub_fail).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ = μ EBad := by rw [hNull_bc, hNull_good, add_zero, add_zero]
    _ ≤ ENNReal.ofReal δ := hEBad_le

/-- **Brin–Katok pointwise lower bound for any finite measurable partition**: for any continuous
measure-preserving transformation `f` on a compact Borel metric probability space `(X, μ)` and any
finite measurable partition `P`, `ENNReal.ofReal (I_∞(P, x)) ≤ brinKatokLowerEntropy μ f x`
a.e. -/
theorem ae_condInfoFun_iSup_le_brinKatokLowerEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ᵐ x ∂μ, ENNReal.ofReal
        (μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f] x) ≤
      brinKatokLowerEntropy μ f x := by
  let I_inf : X → ℝ :=
    μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f]
  have hall : ∀ᵐ x ∂μ, ∀ (a : ℚ) (r : ℕ), (a : ℝ) ≤ I_inf x →
      ENNReal.ofReal ((a : ℝ) - 2 * (1 / ((r : ℝ) + 1))) ≤ brinKatokLowerEntropy μ f x := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro r
    exact ae_rat_lower_bound hf hmp hP a (by positivity)
  filter_upwards [hall] with x hx
  by_cases hx_pos : 0 < I_inf x
  · refine ENNReal.le_of_forall_pos_le_add fun ε_nn hε_pos _ ↦ ?_
    let ε : ℝ := (ε_nn : ℝ); have hε : 0 < ε := NNReal.coe_pos.mpr hε_pos
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
    obtain ⟨a, ha_lt, ha_le⟩ := exists_rat_btwn (sub_lt_self (I_inf x) (half_pos hε))
    have hle1 : ENNReal.ofReal (I_inf x - ε) ≤ brinKatokLowerEntropy μ f x :=
      (ENNReal.ofReal_le_ofReal (by linarith : I_inf x - ε ≤ _)).trans (hx a r ha_le.le)
    calc ENNReal.ofReal (I_inf x) ≤ ENNReal.ofReal ((I_inf x - ε) + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (I_inf x - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ ≤ brinKatokLowerEntropy μ f x + ε_nn := by
          rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left hle1 _
  · push Not at hx_pos; rw [ENNReal.ofReal_eq_zero.mpr hx_pos]; exact zero_le

/-- **Brin–Katok integrated lower bound**:
`kolmogorovSinaiEntropy f μ ≤ ∫⁻ x, brinKatokLowerEntropy μ f x ∂μ`. -/
theorem kolmogorovSinaiEntropy_le_lintegral_brinKatokLowerEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) :
    kolmogorovSinaiEntropy f μ ≤ ∫⁻ x, brinKatokLowerEntropy μ f x ∂μ := by
  rw [kolmogorovSinaiEntropy_def]; refine iSup₂_le fun P hP ↦ ?_
  let I_inf : X → ℝ :=
    μ[condInfoFun (⨆ m : ℕ, futureSigma f P m) μ P | MeasurableSpace.invariants f]
  have heq : ENNReal.ofReal (dynamicalPartitionEntropy f μ P) =
      ∫⁻ x, ENNReal.ofReal (I_inf x) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
        (condExp_nonneg (Eventually.of_forall fun _ ↦ condInfoFun_nonneg _ μ P _)),
      integral_condExp (MeasurableSpace.invariants_le f),
      hmp.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hP]
  exact heq ▸ lintegral_mono_ae (ae_condInfoFun_iSup_le_brinKatokLowerEntropy hf hmp hP)

/-- **Brin–Katok Local Entropy Theorem (pointwise equality)**:
`brinKatokLowerEntropy μ f = brinKatokUpperEntropy μ f` `μ`-a.e.
(including when `h_μ(f) = ⊤`). -/
theorem ae_brinKatokLowerEntropy_eq_brinKatokUpperEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, brinKatokLowerEntropy μ f x = brinKatokUpperEntropy μ f x := by
  obtain ⟨Q, _, hQ_meas, hQ_diam⟩ := exists_nested_finpartition_seq (X := X)
  have hlow := ae_all_iff.mpr fun k ↦
    ae_condInfoFun_iSup_le_brinKatokLowerEntropy hf hmp (hQ_meas k)
  have hup := ae_all_iff.mpr fun k ↦
    ae_brinKatokUpperScale_le_condInfoFun hmp (hQ_meas k) (hQ_diam k)
  filter_upwards [hlow, hup] with x hx_low hx_up
  refine le_antisymm (brinKatokLowerEntropy_le_upperEntropy μ f x) ?_
  rw [brinKatokUpperEntropy_eq_iSup_inv_succ]
  exact iSup_le fun k ↦ (hx_up k).trans (hx_low k)

/-- Almost everywhere, `(μ, f)` has local entropy equal to `brinKatokUpperEntropy μ f x`. -/
theorem ae_hasLocalEntropy_brinKatokUpperEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, HasLocalEntropy μ f x (brinKatokUpperEntropy μ f x) :=
  (ae_brinKatokLowerEntropy_eq_brinKatokUpperEntropy hf hmp).mono fun _ hx ↦ ⟨hx, rfl⟩

/-- **Brin–Katok Local Entropy Theorem (`lintegral` identity for `brinKatokLowerEntropy`)**. -/
theorem lintegral_brinKatokLowerEntropy_eq_kolmogorovSinaiEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) :
    ∫⁻ x, brinKatokLowerEntropy μ f x ∂μ = kolmogorovSinaiEntropy f μ :=
  le_antisymm ((lintegral_mono fun x ↦ brinKatokLowerEntropy_le_upperEntropy μ f x).trans
    (lintegral_brinKatokUpperEntropy_le_kolmogorovSinaiEntropy hmp))
    (kolmogorovSinaiEntropy_le_lintegral_brinKatokLowerEntropy hf hmp)

/-- **Brin–Katok Local Entropy Theorem (`lintegral` identity for `brinKatokUpperEntropy`)**. -/
theorem lintegral_brinKatokUpperEntropy_eq_kolmogorovSinaiEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) :
    ∫⁻ x, brinKatokUpperEntropy μ f x ∂μ = kolmogorovSinaiEntropy f μ :=
  (lintegral_congr_ae (Filter.EventuallyEq.symm
    (ae_brinKatokLowerEntropy_eq_brinKatokUpperEntropy hf hmp))).trans
    (lintegral_brinKatokLowerEntropy_eq_kolmogorovSinaiEntropy hf hmp)

/-- When `kolmogorovSinaiEntropy f μ < ⊤`, `brinKatokUpperEntropy μ f x < ⊤` for `μ`-a.e. `x`. -/
theorem ae_lt_top_brinKatokUpperEntropy [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f x < ⊤ :=
  ae_lt_top (measurable_brinKatokUpperEntropy hf.measurable)
    ((lintegral_brinKatokUpperEntropy_eq_kolmogorovSinaiEntropy hf hmp).trans_lt hfin).ne

/-- When `kolmogorovSinaiEntropy f μ < ⊤`, `brinKatokLowerEntropy μ f x < ⊤` for `μ`-a.e. `x`. -/
theorem ae_lt_top_brinKatokLowerEntropy [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    ∀ᵐ x ∂μ, brinKatokLowerEntropy μ f x < ⊤ :=
  (ae_lt_top_brinKatokUpperEntropy hf hmp hfin).mono fun x hx ↦
    (brinKatokLowerEntropy_le_upperEntropy μ f x).trans_lt hx

/-- When `kolmogorovSinaiEntropy f μ < ⊤`, `(brinKatokUpperEntropy μ f ·).toReal` is
`μ`-integrable. -/
theorem integrable_toReal_brinKatokUpperEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    Integrable (fun x ↦ (brinKatokUpperEntropy μ f x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_brinKatokUpperEntropy hf.measurable).aemeasurable
    ((lintegral_brinKatokUpperEntropy_eq_kolmogorovSinaiEntropy hf hmp).trans_lt hfin).ne

/-- When `kolmogorovSinaiEntropy f μ < ⊤`, `(brinKatokLowerEntropy μ f ·).toReal` is
`μ`-integrable. -/
theorem integrable_toReal_brinKatokLowerEntropy [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    Integrable (fun x ↦ (brinKatokLowerEntropy μ f x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_brinKatokLowerEntropy hf.measurable).aemeasurable
    ((lintegral_brinKatokLowerEntropy_eq_kolmogorovSinaiEntropy hf hmp).trans_lt hfin).ne

/-- When `kolmogorovSinaiEntropy f μ < ⊤`,
`∫ x, (brinKatokUpperEntropy μ f x).toReal ∂μ = (kolmogorovSinaiEntropy f μ).toReal`. -/
theorem integral_toReal_brinKatokUpperEntropy_eq_toReal_kolmogorovSinaiEntropy [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    ∫ x, (brinKatokUpperEntropy μ f x).toReal ∂μ = (kolmogorovSinaiEntropy f μ).toReal := by
  rw [integral_toReal (measurable_brinKatokUpperEntropy hf.measurable).aemeasurable
    (ae_lt_top_brinKatokUpperEntropy hf hmp hfin),
    lintegral_brinKatokUpperEntropy_eq_kolmogorovSinaiEntropy hf hmp]

/-- When `kolmogorovSinaiEntropy f μ < ⊤`,
`∫ x, (brinKatokLowerEntropy μ f x).toReal ∂μ = (kolmogorovSinaiEntropy f μ).toReal`. -/
theorem integral_toReal_brinKatokLowerEntropy_eq_toReal_kolmogorovSinaiEntropy [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hfin : kolmogorovSinaiEntropy f μ < ⊤) :
    ∫ x, (brinKatokLowerEntropy μ f x).toReal ∂μ = (kolmogorovSinaiEntropy f μ).toReal := by
  rw [integral_toReal (measurable_brinKatokLowerEntropy hf.measurable).aemeasurable
    (ae_lt_top_brinKatokLowerEntropy hf hmp hfin),
    lintegral_brinKatokLowerEntropy_eq_kolmogorovSinaiEntropy hf hmp]

end LowerBoundAndSqueeze

end PaperLib.MeasureTheory
