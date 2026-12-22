/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Parabolic Hausdorff Dimension Comparison Bounds, Slices, and Witnesses

This module proves the a priori comparison inequalities between `dimH` and
`MeasureTheory.parabolicHausdorffDim`, including the exact coincidence
`MeasureTheory.parabolicHausdorffDim_one_eq_dimH` at $\alpha = 1$, finiteness for all
$\alpha > 0$, finite `.toReal` forms, the purely geometric horizontal-slice formula
`MeasureTheory.parabolicHausdorffDim_image_const`, and concrete zero- and
strictly-positive-dimension separation witnesses.

## Main declarations

* `MeasureTheory.hausdorffMeasure_le_parabolicHausdorffMeasure`,
  `MeasureTheory.dimH_le_parabolicHausdorffDim`: `dimH A ≤ parabolicHausdorffDim d α A`.
* `MeasureTheory.dimH_le_of_le_one`,
  `MeasureTheory.parabolicHausdorffDim_le_dimH_add_of_le_one`,
  `MeasureTheory.dimH_le_of_one_le`,
  `MeasureTheory.parabolicHausdorffDim_le_dimH_add_of_one_le`: a priori comparison inequalities
  in `ℝ≥0∞`, together with finite `.toReal` forms (`toReal_dimH_le_*`,
  `toReal_parabolicHausdorffDim_*`).
* `MeasureTheory.parabolicHausdorffDim_one_eq_dimH`,
  `MeasureTheory.parabolicHausdorffDim_lt_top`, `MeasureTheory.parabolicHausdorffDim_ne_top`.
* `MeasureTheory.parabolicHausdorffDim_image_const_le`,
  `MeasureTheory.hausdorffMeasure_le_parabolicHausdorffMeasure_image_const`,
  `MeasureTheory.parabolicHausdorffDim_image_const_of_le_one`,
  `MeasureTheory.parabolicHausdorffDim_image_const`: horizontal-slice formula
  `parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) =`
  `ENNReal.ofReal (max α 1) * dimH T`.
* `MeasureTheory.parabolicHausdorffDim_singleton_zero_witness`,
  `MeasureTheory.parabolicHausdorffDim_two_unitTimeSegment_witness`: concrete witnesses.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Module
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Comparison with Euclidean Hausdorff Dimension -/

section ComparisonBounds

private lemma nat_ceil_le_two_mul {y : ℝ} (hy : 1 ≤ y) : (⌈y⌉₊ : ℝ) ≤ 2 * y :=
  (Nat.ceil_lt_add_one (zero_le_one.trans hy)).le.trans (by linarith)

private lemma card_fin_pi_le (d M : ℕ) {y : ℝ} (hM : (M : ℝ) ≤ 2 * y) :
    (Fintype.card (Fin d → Fin M) : ℝ) ≤ (2 : ℝ) ^ d * y ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM d

private lemma le_ofReal_add_of_forall {d : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ β : ℝ, a < β → d ≤ ENNReal.ofReal β) : d ≤ ENNReal.ofReal a :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (h (a + ε) (by linarith [NNReal.coe_pos.2 hε])).trans_eq
      (by rw [ENNReal.ofReal_add ha ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])

private lemma exists_pos_ofReal_le (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ ε₀ > 0, ENNReal.ofReal ε₀ ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

private lemma hausdorffMeasure_eq_zero_of_toReal_lt {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Set X} (htop : dimH A ≠ ⊤) {β : ℝ} (hβ : (dimH A).toReal < β) :
    μH[β] A = 0 := by
  have hβ_pos : 0 < β := ENNReal.toReal_nonneg.trans_lt hβ
  let β₀ : ℝ≥0 := Real.toNNReal β
  have hβ₀ : (β₀ : ℝ) = β := Real.coe_toNNReal β hβ_pos.le
  rw [← hβ₀]
  refine hausdorffMeasure_of_dimH_lt ?_
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < (β₀ : ℝ) from hβ₀.symm ▸ hβ_pos), hβ₀]
  exact hβ

private lemma tsum_ofReal_div_two_pow_add_two {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    (∑' k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) = ENNReal.ofReal (ε₀ / 2) := by
  have hterm : ∀ k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) =
      ENNReal.ofReal (ε₀ / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv, mul_inv,
      show ε₀ * (((2 : ℝ) ^ k)⁻¹ * 4⁻¹) = (ε₀ / 4) * ((2 : ℝ)⁻¹) ^ k by
        rw [inv_pow]; ring,
      ENNReal.ofReal_mul (div_nonneg hε₀ zero_le_four), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (div_nonneg hε₀ zero_le_four)]
  congr 1; ring

private lemma ediam_alphaParabolicCylinder_one_rpow (d : ℕ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 ≤ β) :
    Metric.ediam (alphaParabolicCylinder d 1 t s x) ^ β =
      ENNReal.ofReal (√(1 + d) ^ β * s ^ β) := by
  rw [ediam_alphaParabolicCylinder d 1 t hs x,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hβ]
  congr 1
  rw [one_div, inv_one, Real.rpow_one, show s ^ 2 + d * s ^ 2 = (1 + d) * s ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hs, Real.mul_rpow (Real.sqrt_nonneg _) hs]

private lemma mem_iUnion_Icc_subinterval {a L s τ : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hτ : τ ∈ Icc a (a + L)) :
    ∃ m : Fin ⌈L / s⌉₊, τ ∈ Icc (a + (m : ℕ) * s) (a + (m : ℕ) * s + s) := by
  have hN : 0 < ⌈L / s⌉₊ := Nat.ceil_pos.2 (div_pos hL hs)
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · refine ⟨⟨⌈L / s⌉₊ - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
    have hm_lt : ((⌈L / s⌉₊ - 1 : ℕ) : ℝ) < L / s := by
      by_contra! hle; exact absurd (Nat.ceil_le.2 hle) (by omega)
    have hm1 : ((⌈L / s⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈L / s⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    exact ⟨by linarith [(lt_div_iff₀ hs).1 hm_lt],
      by linarith [(div_le_iff₀ hs).1 ((Nat.le_ceil (L / s)).trans_eq hm1.symm)]⟩
  · have hm_nonneg : 0 ≤ (τ - a) / s := div_nonneg (sub_nonneg.2 hτ.1) hs.le
    refine ⟨⟨⌊(τ - a) / s⌋₊, (Nat.floor_lt hm_nonneg).2
      ((div_lt_div_of_pos_right (by linarith) hs).trans_le (Nat.le_ceil _))⟩,
      by linarith [(le_div_iff₀ hs).1 (Nat.floor_le hm_nonneg)],
      by linarith [(div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((τ - a) / s))]⟩

private lemma subset_alphaParabolicCylinder_one {d : ℕ}
    {T : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    {p₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hp₀ : p₀ ∈ T) {s : ℝ} (hs : 0 ≤ s)
    (hediam : Metric.ediam T ≤ ENNReal.ofReal (s / 2)) :
    T ⊆ alphaParabolicCylinder d 1 ((WithLp.ofLp p₀).1 - s / 2) s
      (WithLp.toLp 2 fun j : Fin d ↦ (WithLp.ofLp p₀).2 j - s / 2) := by
  intro q hq
  have hT_top : Metric.ediam T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hediam
  have hdist : dist q p₀ ≤ s / 2 := (Metric.dist_le_diam_of_mem' hT_top hq hp₀).trans
    (ENNReal.toReal_le_of_le_ofReal (by linarith) hediam)
  rw [WithLp.prod_dist_eq_of_L2] at hdist
  have hf : |(WithLp.ofLp q).1 - (WithLp.ofLp p₀).1| ≤ s / 2 := by
    have h1 : dist q.fst p₀.fst ≤ √(dist q.fst p₀.fst ^ 2 + dist q.snd p₀.snd ^ 2) :=
      (Real.sqrt_sq (@dist_nonneg ℝ _ q.fst p₀.fst)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (dist q.snd p₀.snd))))
    simpa [Real.dist_eq] using h1.trans hdist
  have hgx : ∀ j : Fin d, |(WithLp.ofLp q).2 j - (WithLp.ofLp p₀).2 j| ≤ s / 2 := fun j ↦ by
    have h1 : dist (q.snd j) (p₀.snd j) ≤ dist q.snd p₀.snd := by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (q.snd - p₀.snd) j
    have h2 : dist q.snd p₀.snd ≤ √(dist q.fst p₀.fst ^ 2 + dist q.snd p₀.snd ^ 2) :=
      (Real.sqrt_sq (@dist_nonneg (EuclideanSpace ℝ (Fin d)) _ q.snd p₀.snd)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (dist q.fst p₀.fst))))
    simpa [Real.dist_eq] using (h1.trans h2).trans hdist
  rw [mem_alphaParabolicCylinder_iff]
  refine ⟨⟨by linarith [(abs_le.1 hf).1], by linarith [(abs_le.1 hf).2]⟩, fun j ↦ ?_⟩
  have hj := abs_le.1 (hgx j); simp only [one_div, inv_one, Real.rpow_one]
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

private lemma ofReal_const_mul_max_diam_rpow_le {X : Type*} [PseudoMetricSpace X]
    {T : Set X} (hk : T.Nonempty) (htop : Metric.ediam T ≠ ⊤)
    {C β η ε : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hη : C * η ^ β ≤ ε) :
    ENNReal.ofReal (C * max (2 * Metric.diam T) η ^ β) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ β) * (⨆ _ : T.Nonempty, Metric.ediam T ^ β) +
        ENNReal.ofReal ε := by
  rcases le_or_gt (2 * Metric.diam T) η with hle | hgt
  · rw [max_eq_right hle]; exact (ENNReal.ofReal_le_ofReal hη).trans le_add_self
  · rw [max_eq_left hgt.le, Real.mul_rpow zero_le_two Metric.diam_nonneg, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hβ,
      Metric.diam, ENNReal.ofReal_toReal htop, iSup_pos hk]
    exact le_self_add

private lemma hausdorffMeasure_eq_zero_of_cylinder_split {d : ℕ} {α β γ : ℝ} (C : ℝ)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hγ0 : parabolicHausdorffMeasure d α γ A = 0)
    (hsplit : ∀ (t c : ℝ) (x : EuclideanSpace ℝ (Fin d)), c ∈ Ioc 0 1 →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        (alphaParabolicCylinder d α t c x ⊆ ⋃ m, Q m) ∧
        (∀ m, Metric.ediam (Q m) ≤
          ENNReal.ofReal √(1 + d) * Metric.ediam (alphaParabolicCylinder d α t c x)) ∧
        (∑ m : κ, Metric.ediam (Q m) ^ β ≤
          ENNReal.ofReal C * Metric.ediam (alphaParabolicCylinder d α t c x) ^ γ)) :
    μH[β] A = 0 := by
  classical
  rw [Measure.hausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ENNReal.ofReal (√(1 + d) * δ) ≤ r := by
    by_cases htop : r = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · refine ⟨r.toReal / √(1 + d), div_pos (ENNReal.toReal_pos hr.ne' htop) (by positivity), ?_⟩
      rw [mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal htop]
  have hpre0 : parabolicHausdorffPreMeasure d α γ δ A = 0 :=
    le_antisymm (hγ0 ▸ le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
      parabolicHausdorffPreMeasure d α γ δ A) δ hδ) bot_le
  let η : ℝ≥0∞ := (ε : ℝ≥0∞) / ENNReal.ofReal C
  have hlt : parabolicHausdorffPreMeasure d α γ δ A < η :=
    hpre0.symm ▸ ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofReal_ne_top
  rw [parabolicHausdorffPreMeasure_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, hcov, hcyl, hdiam, hsum⟩ := hlt
  have hpiece : ∀ k : ℕ, ∃ (κ : Type) (_ : Fintype κ)
      (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      (P k ⊆ ⋃ m, Q m) ∧ (∀ m, Metric.ediam (Q m) ≤ r) ∧
      (∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ β ≤
        ENNReal.ofReal C * (⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ γ)) := fun k ↦ by
    by_cases hk : (P k).Nonempty
    · obtain ⟨t, c, x, hc, hPk⟩ := (isAlphaParabolicCylinder_iff.1 (hcyl k hk))
      obtain ⟨κ, hfin, Q, hQcov, hQdiam, hQsum⟩ := hsplit t c x hc
      refine ⟨κ, hfin, Q, hPk ▸ hQcov, fun m ↦ (hQdiam m).trans ?_, ?_⟩
      · rw [← hPk]
        exact (mul_le_mul_right (hdiam k) _).trans
          ((ENNReal.ofReal_mul (by positivity)).symm.trans_le hδr)
      · calc ∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ β
            ≤ ∑ m : κ, Metric.ediam (Q m) ^ β :=
              Finset.sum_le_sum fun m _ ↦ iSup_le fun _ ↦ le_rfl
          _ ≤ ENNReal.ofReal C * Metric.ediam (alphaParabolicCylinder d α t c x) ^ γ := hQsum
          _ = ENNReal.ofReal C * (⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ γ) := by
              rw [iSup_pos hk, hPk]
    · exact ⟨Empty, inferInstance, Empty.elim, by simp [not_nonempty_iff_eq_empty.1 hk],
        fun m ↦ m.elim, by simp [hk]⟩
  choose κ hfin Q hQcov hQdiam hQsum using hpiece
  let ι := Σ k : ℕ, κ k
  have : Countable ι := inferInstance; have : Encodable ι := Encodable.ofCountable ι
  let R := fun n ↦ (Encodable.decode₂ ι n).elim ∅ fun p ↦ Q p.1 p.2
  have hRcov : A ⊆ ⋃ n, R n := hcov.trans <| iUnion_subset fun k _ hx ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hQcov k hx)
    exact mem_iUnion.2 ⟨Encodable.encode (⟨k, m⟩ : ι),
      by simpa [R, Encodable.decode₂_encode] using hm⟩
  have hRdiam : ∀ n, Metric.ediam (R n) ≤ r := fun n ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [R, h]
    | some p => simpa [R, h] using hQdiam p.1 p.2
  have hinf : (⨅ (t : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (_ : A ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ β) ≤
      ∑' n, ⨆ _ : (R n).Nonempty, Metric.ediam (R n) ^ β :=
    iInf_le_of_le R <| iInf_le_of_le hRcov <| iInf_le_of_le hRdiam le_rfl
  refine hinf.trans ?_
  rw [tsum_decode₂_ediam_rpow β (fun p : ι ↦ Q p.1 p.2), tsum_sigma']
  calc ∑' k : ℕ, ∑' m : κ k, ⨆ _ : (Q k m).Nonempty, Metric.ediam (Q k m) ^ β
      = ∑' k : ℕ, ∑ m : κ k, ⨆ _ : (Q k m).Nonempty, Metric.ediam (Q k m) ^ β := by
        simp only [tsum_fintype]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal C * (⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ γ) :=
        tsum_le_tsum hQsum
    _ = ENNReal.ofReal C * ∑' k : ℕ, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ γ :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * η := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

private lemma parabolicHausdorffMeasure_eq_zero_of_hausdorff_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {α β γ C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    {A₀ : Set X} (hμ0 : μH[β] A₀ = 0)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (π : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → X) (hπ : ∀ p ∈ A, π p ∈ A₀)
    (hbuild : ∀ δ > 0, ∃ δ' > 0, ∀ T : Set X, T.Nonempty → Metric.ediam T ≤ ENNReal.ofReal δ' →
      ∀ η ∈ Ioc 0 (2 * δ'),
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        (A ∩ π ⁻¹' T ⊆ ⋃ m, Q m) ∧
        (∀ m, (Q m).Nonempty → IsAlphaParabolicCylinder d α (Q m)) ∧
        (∀ m, Metric.ediam (Q m) ≤ ENNReal.ofReal δ) ∧
        (∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ ≤
          ENNReal.ofReal (C * max (2 * Metric.diam T) η ^ β))) :
    parabolicHausdorffMeasure d α γ A = 0 := by
  classical
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  obtain ⟨ε₀, hε₀, hε₀_le⟩ := exists_pos_ofReal_le ε hε
  obtain ⟨δ', hδ'_pos, hcell⟩ := hbuild δ hδ
  have hμ_lt : μH[β] A₀ < ENNReal.ofReal (ε₀ / (2 * C * (2 : ℝ) ^ β)) :=
    hμ0.symm ▸ ENNReal.ofReal_pos.2 (div_pos hε₀ (by positivity))
  rw [Measure.hausdorffMeasure_apply] at hμ_lt
  have hlt' := hμ_lt.trans_le' (le_iSup₂ (ENNReal.ofReal δ') (ENNReal.ofReal_pos.2 hδ'_pos))
  simp only [iInf_lt_iff] at hlt'
  obtain ⟨T, hTcov, hTdiam, hTsum⟩ := hlt'
  let η : ℕ → ℝ := fun k ↦ min (2 * δ') ((ε₀ / ((2 : ℝ) ^ (k + 2) * C)) ^ (1 / β))
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_min (by linarith) (Real.rpow_pos_of_pos (div_pos hε₀ (by positivity)) _)
  have hη_bound : ∀ k, C * (η k) ^ β ≤ ε₀ / (2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hle := min_le_right (2 * δ') ((ε₀ / ((2 : ℝ) ^ (k + 2) * C)) ^ (1 / β))
    calc C * (η k) ^ β ≤ C * ((ε₀ / ((2 : ℝ) ^ (k + 2) * C)) ^ (1 / β)) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hη_pos k).le hle hβ.le) hC.le
      _ = ε₀ / (2 : ℝ) ^ (k + 2) := by
          rw [← Real.rpow_mul (div_nonneg hε₀.le (by positivity)), one_div_mul_cancel hβ.ne',
            Real.rpow_one]; field_simp [hC.ne']
  have hpiece : ∀ k : ℕ, ∃ (κ : Type) (_ : Fintype κ)
      (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      (A ∩ π ⁻¹' T k ⊆ ⋃ m, Q m) ∧
      (∀ m, (Q m).Nonempty → IsAlphaParabolicCylinder d α (Q m)) ∧
      (∀ m, Metric.ediam (Q m) ≤ ENNReal.ofReal δ) ∧
      (∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ β) * (⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) +
          ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) := fun k ↦ by
    by_cases hk : (T k).Nonempty
    · obtain ⟨κ, hfin, Q, hQcov, hQcyl, hQdiam, hQsum⟩ :=
        hcell (T k) hk (hTdiam k) (η k) ⟨hη_pos k, min_le_left _ _⟩
      exact ⟨κ, hfin, Q, hQcov, hQcyl, hQdiam, hQsum.trans (ofReal_const_mul_max_diam_rpow_le hk
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTdiam k)) hC.le hβ.le (hη_bound k))⟩
    · exact ⟨Empty, inferInstance, Empty.elim,
        by simp [not_nonempty_iff_eq_empty.1 hk], fun m ↦ m.elim, fun m ↦ m.elim, by simp⟩
  choose κ hfin Q hQcov hQcyl hQdiam hQsum using hpiece
  refine ⟨Σ k : ℕ, κ k, inferInstance, fun p ↦ Q p.1 p.2, fun p hp ↦ ?_,
    fun p ↦ hQcyl p.1 p.2, fun p ↦ hQdiam p.1 p.2, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hTcov (hπ p hp))
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hQcov k ⟨hp, hk⟩)
    exact mem_iUnion.2 ⟨⟨k, m⟩, hm⟩
  · rw [tsum_sigma']
    have h1 : (∑' k : ℕ, ∑' m : κ k, ⨆ _ : (Q k m).Nonempty, Metric.ediam (Q k m) ^ γ) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ β) * (∑' k, ⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) +
          ∑' k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) := by
      simp_rw [tsum_fintype]; refine (tsum_le_tsum hQsum).trans ?_
      rw [tsum_add, ENNReal.tsum_mul_left]
    have h2 : ENNReal.ofReal (C * (2 : ℝ) ^ β) *
        (∑' k, ⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) ≤ ENNReal.ofReal (ε₀ / 2) :=
      (mul_le_mul_right hTsum.le _).trans_eq <| by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hC.ne']
    refine h1.trans ((add_le_add h2 (tsum_ofReal_div_two_pow_add_two hε₀.le).le).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]; exact hε₀_le

private lemma parabolicHausdorffMeasure_eq_zero_of_cube_split {d : ℕ} {α β γ C : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hC : 0 < C)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hμ0 : μH[β] A = 0)
    (hsplit : ∀ (t s : ℝ) (x : EuclideanSpace ℝ (Fin d)), s ∈ Ioc 0 1 →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        (∀ m, (Q m).Nonempty → IsAlphaParabolicCylinder d α (Q m)) ∧
        (∀ m, Metric.ediam (Q m) ≤ ENNReal.ofReal (√(1 + d) * s)) ∧
        (alphaParabolicCylinder d 1 t s x ⊆ ⋃ m, Q m) ∧
        ((Fintype.card κ : ℝ) * (√(1 + d) * s) ^ γ ≤ C * s ^ β)) :
    parabolicHausdorffMeasure d α γ A = 0 := by
  refine parabolicHausdorffMeasure_eq_zero_of_hausdorff_cover hβ hC hμ0 id (fun _ h ↦ h)
    fun δ hδ ↦ ?_
  let δ' : ℝ := min (1 / 2) (δ / (2 * √(1 + d)))
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (div_pos hδ (by positivity))
  have h2δ'_le1 : 2 * δ' ≤ 1 := by linarith [min_le_left (1 / 2) (δ / (2 * √(1 + d)))]
  have h2δ'_le_δ : √(1 + d) * (2 * δ') ≤ δ := by
    have h1 : 2 * δ' ≤ δ / √(1 + d) := by
      linarith [min_le_right (1 / 2) (δ / (2 * √(1 + d))),
        show 2 * (δ / (2 * √(1 + d))) = δ / √(1 + d) by ring]
    exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨δ', hδ'_pos, fun T hT hTdiam η hη ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := hT; let s := max (2 * Metric.diam T) η
  have hs_pos : 0 < s := hη.1.trans_le (le_max_right _ _)
  have h2diam : 2 * Metric.diam T ≤ 2 * δ' :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ'_pos.le hTdiam) zero_le_two
  have hs_le_2δ' : s ≤ 2 * δ' := max_le h2diam hη.2
  have htop : Metric.ediam T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTdiam
  have hdiam_eq : (Metric.ediam T).toReal = Metric.diam T := rfl
  have hed_le : Metric.ediam T ≤ ENNReal.ofReal (s / 2) := by
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith [hdiam_eq, le_max_left (2 * Metric.diam T) η])
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ (WithLp.ofLp p₀).2 j - s / 2
  obtain ⟨κ, hfin, Q, hQcyl, hQdiam, hQcov, hQsum⟩ :=
    hsplit ((WithLp.ofLp p₀).1 - s / 2) s x₀ ⟨hs_pos, hs_le_2δ'.trans h2δ'_le1⟩
  refine ⟨κ, hfin, Q, (inter_subset_right.trans (subset_alphaParabolicCylinder_one hp₀ hs_pos.le
    hed_le)).trans hQcov, hQcyl, fun m ↦ (hQdiam m).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hs_le_2δ' (by positivity)).trans h2δ'_le_δ)), ?_⟩
  calc ∑ m : κ, ⨆ _ : (Q m).Nonempty, Metric.ediam (Q m) ^ γ
      ≤ ∑ _m : κ, ENNReal.ofReal ((√(1 + d) * s) ^ γ) :=
        Finset.sum_le_sum fun m _ ↦ iSup_le fun _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ]
          exact ENNReal.rpow_le_rpow (hQdiam m) hγ
    _ = ENNReal.ofReal ((Fintype.card κ : ℝ) * (√(1 + d) * s) ^ γ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C * s ^ β) := ENNReal.ofReal_le_ofReal hQsum

/-- Hausdorff measure is always bounded above by $\alpha$-parabolic Hausdorff measure. -/
theorem hausdorffMeasure_le_parabolicHausdorffMeasure (d : ℕ) (α β : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    μH[β] A ≤ parabolicHausdorffMeasure d α β A := by
  rw [Measure.hausdorffMeasure_apply, parabolicHausdorffMeasure_def]
  refine iSup₂_le fun r hr ↦ ?_; obtain ⟨δ, hδ, hδr⟩ := exists_pos_ofReal_le r hr
  refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦
    parabolicHausdorffPreMeasure d α β δ A) δ hδ)
  rw [parabolicHausdorffPreMeasure_def]
  exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ le_iInf fun _ ↦
    iInf_mono' fun hdiam ↦ ⟨fun k ↦ (hdiam k).trans hδr, le_rfl⟩

/-- Monotonicity lower bound: `dimH A ≤ parabolicHausdorffDim d α A`. -/
theorem dimH_le_parabolicHausdorffDim (d : ℕ) (α : ℝ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH A ≤ parabolicHausdorffDim d α A := by
  rw [dimH_eq_iInf, parabolicHausdorffDim_def]
  exact iInf₂_mono' fun β hβ ↦ ⟨β, le_antisymm
    ((hausdorffMeasure_le_parabolicHausdorffMeasure d α (β : ℝ) A).trans hβ.le) bot_le, le_rfl⟩

/-- A priori Hausdorff dimension upper bound for `0 < α ≤ 1`:
`dimH A ≤ ENNReal.ofReal α * parabolicHausdorffDim d α A + ENNReal.ofReal (1 - α)`. -/
theorem dimH_le_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH A ≤ ENNReal.ofReal α * parabolicHausdorffDim d α A + ENNReal.ofReal (1 - α) := by
  by_cases htop : parabolicHausdorffDim d α A = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα0).ne', top_add]; exact le_top
  let φ : ℝ := (parabolicHausdorffDim d α A).toReal
  have hφ_nonneg : 0 ≤ φ := ENNReal.toReal_nonneg
  have hφ_eq : parabolicHausdorffDim d α A = ENNReal.ofReal φ := (ENNReal.ofReal_toReal htop).symm
  rw [hφ_eq, ← ENNReal.ofReal_mul hα0.le, ← ENNReal.ofReal_add (mul_nonneg hα0.le hφ_nonneg)
    (sub_nonneg.2 hα1)]
  refine le_ofReal_add_of_forall (by nlinarith) fun β hβ ↦ ?_
  have hβ_pos : 0 < β := lt_of_le_of_lt (by nlinarith) hβ
  let γ : ℝ := β / α + 1 - 1 / α
  have hφ_lt_γ : φ < γ := by
    have h1 : α * φ < β - (1 - α) := by linarith
    calc φ = (α * φ) / α := by field_simp [hα0.ne']
      _ < (β - (1 - α)) / α := div_lt_div_of_pos_right h1 hα0
      _ = γ := by dsimp [γ]; field_simp [hα0.ne']; ring
  have hγ_pos : 0 < γ := hφ_nonneg.trans_lt hφ_lt_γ
  have hγ0 : parabolicHausdorffMeasure d α γ A = 0 :=
    parabolicHausdorffMeasure_of_dim_lt_ofReal hγ_pos.le
      (hφ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hγ_pos).2 hφ_lt_γ)
  let β₀ : ℝ≥0 := Real.toNNReal β
  have hβ₀ : (β₀ : ℝ) = β := Real.coe_toNNReal β hβ_pos.le
  have hμ0 : μH[(β₀ : ℝ)] A = 0 := by
    rw [hβ₀]
    refine hausdorffMeasure_eq_zero_of_cylinder_split (2 * √(1 + d) ^ β) hγ0
      fun t c x hc ↦ ?_
    let s : ℝ := c ^ (1 / α); have hs_pos : 0 < s := Real.rpow_pos_of_pos hc.1 _
    have hs_le_c : s ≤ c := by
      dsimp [s]; simpa using Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 ((one_le_div hα0).2 hα1)
    let Q : Fin ⌈c / s⌉₊ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      fun m ↦ alphaParabolicCylinder d 1 (t + (m : ℕ) * s) s x
    refine ⟨Fin ⌈c / s⌉₊, inferInstance, Q, fun p hp ↦ ?_, fun m ↦ ?_, ?_⟩
    · rw [mem_alphaParabolicCylinder_iff] at hp
      obtain ⟨m, hm⟩ := mem_iUnion_Icc_subinterval hc.1 hs_pos hp.1
      refine mem_iUnion.2 ⟨m, ?_⟩; rw [mem_alphaParabolicCylinder_iff]
      exact ⟨hm, fun j ↦ by simpa [one_div, Real.rpow_one, s] using hp.2 j⟩
    · rw [ediam_alphaParabolicCylinder d 1 _ hs_pos.le x,
        ediam_alphaParabolicCylinder d α _ hc.1.le x, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ1 := diam_alphaParabolicCylinder_le_of_le_one zero_lt_one le_rfl (t + (m : ℕ) * s)
        ⟨hs_pos, hs_le_c.trans hc.2⟩ x
      rw [diam_alphaParabolicCylinder d 1 _ hs_pos.le x] at hQ1
      rw [← diam_alphaParabolicCylinder d α t hc.1.le x]
      exact hQ1.trans (mul_le_mul_of_nonneg_left
        (hs_le_c.trans (le_diam_alphaParabolicCylinder d α t hc.1.le x)) (Real.sqrt_nonneg _))
    · have hcard : (Fintype.card (Fin ⌈c / s⌉₊) : ℝ) ≤ 2 * c ^ (1 - 1 / α) := by
        have hcs : c / s = c ^ (1 - 1 / α) := by dsimp [s]; rw [Real.rpow_sub hc.1, Real.rpow_one]
        rw [Fintype.card_fin, hcs]
        exact nat_ceil_le_two_mul (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc.1 hc.2
          (sub_nonpos.2 ((one_le_div hα0).2 hα1)))
      dsimp only [Q]
      simp_rw [ediam_alphaParabolicCylinder_one_rpow d _ hs_pos.le x hβ_pos.le,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ediam_alphaParabolicCylinder d α t hc.1.le x,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hγ_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg zero_le_two
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsβ : s ^ β = c ^ (β / α) := by dsimp [s]; rw [← Real.rpow_mul hc.1.le]; ring_nf
      have hcγ : c ^ γ ≤ (√(c ^ 2 + d * (c ^ (1 / α)) ^ 2)) ^ γ := by
        refine Real.rpow_le_rpow hc.1.le ?_ hγ_pos.le
        rw [← diam_alphaParabolicCylinder d α t hc.1.le x]
        exact le_diam_alphaParabolicCylinder d α t hc.1.le x
      calc (Fintype.card (Fin ⌈c / s⌉₊) : ℝ) * (√(1 + d) ^ β * s ^ β)
          ≤ (2 * c ^ (1 - 1 / α)) * (√(1 + d) ^ β * c ^ (β / α)) := by
            rw [hsβ]; gcongr
            exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hc.1.le _)
        _ = 2 * √(1 + d) ^ β * (c ^ (1 - 1 / α) * c ^ (β / α)) := by ring
        _ = 2 * √(1 + d) ^ β * c ^ γ := by
            rw [← Real.rpow_add hc.1, show 1 - 1 / α + β / α = γ by dsimp [γ]; ring]
        _ ≤ 2 * √(1 + d) ^ β * (√(c ^ 2 + d * (c ^ (1 / α)) ^ 2)) ^ γ := by gcongr
  refine (dimH_le_of_hausdorffMeasure_ne_top (d := β₀)
    (by rw [hμ0]; exact ENNReal.zero_ne_top)).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, hβ₀]

/-- A priori Hausdorff dimension upper bound for `1 ≤ α` (`[NeZero d]`):
`dimH A ≤ ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α A +`
`ENNReal.ofReal ((1 - 1 / α) * d)`. -/
theorem dimH_le_of_one_le {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    dimH A ≤
      ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α A + ENNReal.ofReal ((1 - 1 / α) * d) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  by_cases htop : parabolicHausdorffDim d α A = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (one_div_pos.2 hα0)).ne', top_add]; exact le_top
  let φ : ℝ := (parabolicHausdorffDim d α A).toReal
  have hφ_nonneg : 0 ≤ φ := ENNReal.toReal_nonneg
  have hφ_eq : parabolicHausdorffDim d α A = ENNReal.ofReal φ := (ENNReal.ofReal_toReal htop).symm
  have h1α : 0 ≤ 1 - 1 / α := sub_nonneg.2 (div_le_one_of_le₀ hα hα0.le)
  rw [hφ_eq, ← ENNReal.ofReal_mul (one_div_nonneg.2 hα0.le),
    ← ENNReal.ofReal_add (mul_nonneg (one_div_nonneg.2 hα0.le) hφ_nonneg)
      (mul_nonneg h1α (Nat.cast_nonneg d))]
  refine le_ofReal_add_of_forall (by positivity) fun β hβ ↦ ?_
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  let γ : ℝ := α * β + (1 - α) * d
  have hφ_lt_γ : φ < γ := by
    have h1 : (1 / α) * φ < β - (1 - 1 / α) * d := by linarith
    have h2 : φ < α * (β - (1 - 1 / α) * d) := by
      calc φ = α * ((1 / α) * φ) := by field_simp [hα0.ne']
        _ < α * (β - (1 - 1 / α) * d) := mul_lt_mul_of_pos_left h1 hα0
    calc φ < α * (β - (1 - 1 / α) * d) := h2
      _ = γ := by dsimp [γ]; field_simp [hα0.ne']; ring
  have hγ_pos : 0 < γ := hφ_nonneg.trans_lt hφ_lt_γ
  have hγ0 : parabolicHausdorffMeasure d α γ A = 0 :=
    parabolicHausdorffMeasure_of_dim_lt_ofReal hγ_pos.le
      (hφ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hγ_pos).2 hφ_lt_γ)
  let β₀ : ℝ≥0 := Real.toNNReal β
  have hβ₀ : (β₀ : ℝ) = β := Real.coe_toNNReal β hβ_pos.le
  have hμ0 : μH[(β₀ : ℝ)] A = 0 := by
    rw [hβ₀]
    refine hausdorffMeasure_eq_zero_of_cylinder_split ((2 : ℝ) ^ d * √(1 + d) ^ β) hγ0
      fun t c x hc ↦ ?_
    let M : ℕ := ⌈c ^ (1 / α) / c⌉₊; let κ := Fin d → Fin M
    let Q : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      fun m ↦ alphaParabolicCylinder d 1 t c (WithLp.toLp 2 fun j : Fin d ↦ x j + (m j : ℕ) * c)
    refine ⟨κ, inferInstance, Q, fun p hp ↦ ?_, fun m ↦ ?_, ?_⟩
    · rw [mem_alphaParabolicCylinder_iff] at hp
      choose m hm using fun j : Fin d ↦
        mem_iUnion_Icc_subinterval (Real.rpow_pos_of_pos hc.1 _) hc.1 (hp.2 j)
      refine mem_iUnion.2 ⟨m, ?_⟩; rw [mem_alphaParabolicCylinder_iff]
      exact ⟨hp.1, fun j ↦ by simpa [one_div, Real.rpow_one, add_assoc] using hm j⟩
    · rw [ediam_alphaParabolicCylinder d 1 _ hc.1.le _,
        ediam_alphaParabolicCylinder d α _ hc.1.le x, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ1 := diam_alphaParabolicCylinder_le_of_le_one zero_lt_one le_rfl t hc
        (WithLp.toLp 2 fun j : Fin d ↦ x j + (m j : ℕ) * c)
      rw [diam_alphaParabolicCylinder d 1 _ hc.1.le _] at hQ1
      rw [← diam_alphaParabolicCylinder d α t hc.1.le x]
      exact hQ1.trans (mul_le_mul_of_nonneg_left
        (le_diam_alphaParabolicCylinder d α t hc.1.le x) (Real.sqrt_nonneg _))
    · have hM_le : (M : ℝ) ≤ 2 * c ^ (1 / α - 1) := by
        have hdiv : c ^ (1 / α) / c = c ^ (1 / α - 1) := by rw [Real.rpow_sub hc.1, Real.rpow_one]
        dsimp [M]; rw [hdiv]
        exact nat_ceil_le_two_mul (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc.1 hc.2
          (sub_nonpos.2 (div_le_one_of_le₀ hα hα0.le)))
      have hcard : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ d * c ^ ((1 / α - 1) * d) := by
        have h1 := card_fin_pi_le d M hM_le
        rwa [← Real.rpow_natCast (c ^ (1 / α - 1)) d, ← Real.rpow_mul hc.1.le] at h1
      dsimp only [Q]
      simp_rw [ediam_alphaParabolicCylinder_one_rpow d _ hc.1.le _ hβ_pos.le,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ediam_alphaParabolicCylinder d α t hc.1.le x,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hγ_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg zero_le_two d)
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcγ : (c ^ (1 / α)) ^ γ ≤ (√(c ^ 2 + d * (c ^ (1 / α)) ^ 2)) ^ γ := by
        refine Real.rpow_le_rpow (Real.rpow_nonneg hc.1.le _) ?_ hγ_pos.le
        rw [← diam_alphaParabolicCylinder d α t hc.1.le x]
        exact rpow_le_diam_alphaParabolicCylinder t hc.1.le x
      have hexp : (c ^ (1 / α)) ^ γ = c ^ ((1 / α - 1) * d + β) := by
        rw [← Real.rpow_mul hc.1.le]; congr 1; dsimp [γ]; field_simp [hα0.ne']; ring
      calc (Fintype.card κ : ℝ) * (√(1 + d) ^ β * c ^ β)
          ≤ ((2 : ℝ) ^ d * c ^ ((1 / α - 1) * d)) * (√(1 + d) ^ β * c ^ β) := by
            gcongr
            exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hc.1.le _)
        _ = (2 : ℝ) ^ d * √(1 + d) ^ β * (c ^ ((1 / α - 1) * d) * c ^ β) := by ring
        _ = (2 : ℝ) ^ d * √(1 + d) ^ β * (c ^ (1 / α)) ^ γ := by rw [← Real.rpow_add hc.1, hexp]
        _ ≤ (2 : ℝ) ^ d * √(1 + d) ^ β * (√(c ^ 2 + d * (c ^ (1 / α)) ^ 2)) ^ γ := by gcongr
  refine (dimH_le_of_hausdorffMeasure_ne_top (d := β₀)
    (by rw [hμ0]; exact ENNReal.zero_ne_top)).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, hβ₀]

/-- A priori parabolic Hausdorff dimension upper bound for `0 < α ≤ 1`:
`parabolicHausdorffDim d α A ≤ dimH A + ENNReal.ofReal ((1 / α - 1) * d)`. -/
theorem parabolicHausdorffDim_le_dimH_add_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A ≤ dimH A + ENNReal.ofReal ((1 / α - 1) * d) := by
  have h1α : 0 ≤ (1 / α - 1) * d :=
    mul_nonneg (sub_nonneg.2 ((one_le_div hα0).2 hα1)) (Nat.cast_nonneg d)
  have htop := (dimH_lt_top_spacetime d A).ne
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h1α]
  refine le_ofReal_add_of_forall (by positivity) fun γ hγ ↦ ?_
  let β : ℝ := γ - (1 / α - 1) * d
  have hβ_lt : (dimH A).toReal < β := by linarith
  have hβ_pos : 0 < β := ENNReal.toReal_nonneg.trans_lt hβ_lt
  have hγ_pos : 0 < γ := hβ_pos.trans_le (by linarith)
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  refine parabolicHausdorffMeasure_eq_zero_of_cube_split hβ_pos hγ_pos.le
    (by positivity : 0 < (2 : ℝ) ^ d * √(1 + d) ^ γ)
    (hausdorffMeasure_eq_zero_of_toReal_lt htop hβ_lt) fun t s x hs ↦ ?_
  let w : ℝ := s ^ (1 / α); let M : ℕ := ⌈s / w⌉₊; let κ := Fin d → Fin M
  let x' (m : κ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ x j + (m j : ℕ) * w
  refine ⟨κ, inferInstance, fun m ↦ alphaParabolicCylinder d α t s (x' m),
    fun m _ ↦ isAlphaParabolicCylinder_alphaParabolicCylinder hs (x' m),
    fun m ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · rw [ediam_alphaParabolicCylinder d α _ hs.1.le (x' m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← diam_alphaParabolicCylinder d α t hs.1.le (x' m)]
    exact diam_alphaParabolicCylinder_le_of_le_one hα0 hα1 t hs (x' m)
  · rw [mem_alphaParabolicCylinder_iff] at hp
    choose m hm using fun j : Fin d ↦ mem_iUnion_Icc_subinterval hs.1
      (Real.rpow_pos_of_pos hs.1 _) (by simpa [one_div, Real.rpow_one] using hp.2 j)
    refine mem_iUnion.2 ⟨m, ?_⟩; rw [mem_alphaParabolicCylinder_iff]
    exact ⟨hp.1, fun j ↦ by simpa [x', w, add_assoc] using hm j⟩
  · have hM_le : (M : ℝ) ≤ 2 * s ^ (1 - 1 / α) := by
      have hdiv : s / w = s ^ (1 - 1 / α) := by dsimp [w]; rw [Real.rpow_sub hs.1, Real.rpow_one]
      dsimp [M]; rw [hdiv]
      exact nat_ceil_le_two_mul (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        hs.1 hs.2 (sub_nonpos.2 ((one_le_div hα0).2 hα1)))
    have hcard : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ d * s ^ ((1 - 1 / α) * d) := by
      have h1 := card_fin_pi_le d M hM_le
      rwa [← Real.rpow_natCast (s ^ (1 - 1 / α)) d, ← Real.rpow_mul hs.1.le] at h1
    calc (Fintype.card κ : ℝ) * (√(1 + d) * s) ^ γ
        = (Fintype.card κ : ℝ) * (√(1 + d) ^ γ * s ^ γ) := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.1.le]
      _ ≤ ((2 : ℝ) ^ d * s ^ ((1 - 1 / α) * d)) * (√(1 + d) ^ γ * s ^ γ) :=
          mul_le_mul hcard le_rfl
            (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hs.1.le _))
            (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))
      _ = (2 : ℝ) ^ d * √(1 + d) ^ γ * (s ^ ((1 - 1 / α) * d) * s ^ γ) := by ring
      _ = (2 : ℝ) ^ d * √(1 + d) ^ γ * s ^ β := by
          rw [← Real.rpow_add hs.1, show (1 - 1 / α) * d + γ = β by dsimp [β]; ring]

/-- A priori parabolic Hausdorff dimension upper bound for `1 ≤ α`:
`parabolicHausdorffDim d α A ≤ dimH A + ENNReal.ofReal (α - 1)`. -/
theorem parabolicHausdorffDim_le_dimH_add_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A ≤ dimH A + ENNReal.ofReal (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have htop := (dimH_lt_top_spacetime d A).ne
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.2 hα)]
  refine le_ofReal_add_of_forall (by linarith [ENNReal.toReal_nonneg (a := dimH A)]) fun γ hγ ↦ ?_
  let β : ℝ := γ - (α - 1)
  have hβ_lt : (dimH A).toReal < β := by linarith
  have hβ_pos : 0 < β := ENNReal.toReal_nonneg.trans_lt hβ_lt
  have hγ_pos : 0 < γ := hβ_pos.trans_le (by linarith)
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  refine parabolicHausdorffMeasure_eq_zero_of_cube_split hβ_pos hγ_pos.le
    (by positivity : 0 < 2 * √(1 + d) ^ γ)
    (hausdorffMeasure_eq_zero_of_toReal_lt htop hβ_lt) fun t s x hs ↦ ?_
  let c : ℝ := s ^ α; have hc_pos : 0 < c := Real.rpow_pos_of_pos hs.1 _
  have hc_mem : c ∈ Ioc 0 1 := ⟨hc_pos, Real.rpow_le_one hs.1.le hs.2 hα0.le⟩
  have hc_rpow : c ^ (1 / α) = s := by
    dsimp [c]; rw [← Real.rpow_mul hs.1.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
  refine ⟨Fin ⌈s / c⌉₊, inferInstance, fun m ↦ alphaParabolicCylinder d α (t + (m : ℕ) * c) c x,
    fun m _ ↦ isAlphaParabolicCylinder_alphaParabolicCylinder hc_mem _,
    fun m ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · rw [ediam_alphaParabolicCylinder d α (t + (m : ℕ) * c) hc_pos.le x]
    refine ENNReal.ofReal_le_ofReal ?_
    calc √(c ^ 2 + d * (c ^ (1 / α)) ^ 2)
        = Metric.diam (alphaParabolicCylinder d α (t + (m : ℕ) * c) c x) :=
          (diam_alphaParabolicCylinder d α (t + (m : ℕ) * c) hc_pos.le x).symm
      _ ≤ √(1 + d) * c ^ (1 / α) := diam_alphaParabolicCylinder_le_of_one_le hα _ hc_mem x
      _ = √(1 + d) * s := by rw [hc_rpow]
  · rw [mem_alphaParabolicCylinder_iff] at hp
    obtain ⟨m, hm⟩ := mem_iUnion_Icc_subinterval hs.1 hc_pos hp.1
    refine mem_iUnion.2 ⟨m, ?_⟩; rw [mem_alphaParabolicCylinder_iff]
    exact ⟨hm, fun j ↦ by rw [hc_rpow]; simpa [one_div, Real.rpow_one] using hp.2 j⟩
  · have hN_le : (⌈s / c⌉₊ : ℝ) ≤ 2 * s ^ (1 - α) := by
      have hdiv : s / c = s ^ (1 - α) := by dsimp [c]; rw [Real.rpow_sub hs.1, Real.rpow_one]
      rw [hdiv]
      exact nat_ceil_le_two_mul
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (sub_nonpos.2 hα))
    calc (Fintype.card (Fin ⌈s / c⌉₊) : ℝ) * (√(1 + d) * s) ^ γ
        = (⌈s / c⌉₊ : ℝ) * (√(1 + d) ^ γ * s ^ γ) := by
          rw [Fintype.card_fin, Real.mul_rpow (Real.sqrt_nonneg _) hs.1.le]
      _ ≤ (2 * s ^ (1 - α)) * (√(1 + d) ^ γ * s ^ γ) :=
          mul_le_mul hN_le le_rfl
            (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hs.1.le _))
            (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))
      _ = 2 * √(1 + d) ^ γ * (s ^ (1 - α) * s ^ γ) := by ring
      _ = 2 * √(1 + d) ^ γ * s ^ β := by
          rw [← Real.rpow_add hs.1, show 1 - α + γ = β by dsimp [β]; ring]

/-- **Coincidence at `α = 1`**: `1`-parabolic Hausdorff dimension equals genuine `dimH`. -/
@[simp]
theorem parabolicHausdorffDim_one_eq_dimH (d : ℕ)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d 1 A = dimH A :=
  le_antisymm (by simpa using parabolicHausdorffDim_le_dimH_add_of_le_one zero_lt_one le_rfl A)
    (dimH_le_parabolicHausdorffDim d 1 A)

/-- For every `α > 0`, `parabolicHausdorffDim d α A < ⊤`. -/
theorem parabolicHausdorffDim_lt_top {d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A < ⊤ := by
  rcases le_or_gt α 1 with hα1 | hα1
  · exact (parabolicHausdorffDim_le_dimH_add_of_le_one hα hα1 A).trans_lt
      (ENNReal.add_lt_top.2 ⟨dimH_lt_top_spacetime d A, ENNReal.ofReal_lt_top⟩)
  · exact (parabolicHausdorffDim_le_dimH_add_of_one_le hα1.le A).trans_lt
      (ENNReal.add_lt_top.2 ⟨dimH_lt_top_spacetime d A, ENNReal.ofReal_lt_top⟩)

theorem parabolicHausdorffDim_ne_top {d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffDim d α A ≠ ⊤ := (parabolicHausdorffDim_lt_top hα A).ne

/-- Real-valued `.toReal` form of `dimH A ≤ parabolicHausdorffDim d α A`. -/
theorem toReal_dimH_le_parabolicHausdorffDim {d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (dimH A).toReal ≤ (parabolicHausdorffDim d α A).toReal :=
  ENNReal.toReal_mono (parabolicHausdorffDim_ne_top hα A) (dimH_le_parabolicHausdorffDim d α A)

/-- Real-valued `.toReal` form of the Hausdorff dimension upper bound for `0 < α ≤ 1`. -/
theorem toReal_dimH_le_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (dimH A).toReal ≤ α * (parabolicHausdorffDim d α A).toReal + (1 - α) := by
  have h1 : ENNReal.ofReal α * parabolicHausdorffDim d α A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (parabolicHausdorffDim_ne_top hα0 A)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
    (dimH_le_of_le_one hα0 hα1 A)
  rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα0.le, ENNReal.toReal_ofReal (sub_nonneg.2 hα1)] at h

/-- Real-valued `.toReal` form of the parabolic Hausdorff dimension upper bound (`0 < α ≤ 1`). -/
theorem toReal_parabolicHausdorffDim_add_le_dimH_of_le_one {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (parabolicHausdorffDim d α A).toReal + (1 - 1 / α) * d ≤ (dimH A).toReal := by
  have h1α : 0 ≤ (1 / α - 1) * d :=
    mul_nonneg (sub_nonneg.2 ((one_le_div hα0).2 hα1)) (Nat.cast_nonneg d)
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(dimH_lt_top_spacetime d A).ne, ENNReal.ofReal_ne_top⟩)
    (parabolicHausdorffDim_le_dimH_add_of_le_one hα0 hα1 A)
  rw [ENNReal.toReal_add (dimH_lt_top_spacetime d A).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h1α] at h
  linarith

/-- Real-valued `.toReal` form of the Hausdorff dimension upper bound (`1 ≤ α`, `[NeZero d]`). -/
theorem toReal_dimH_le_of_one_le {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (dimH A).toReal ≤ (1 / α) * (parabolicHausdorffDim d α A).toReal + (1 - 1 / α) * d := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have h1α : 0 ≤ (1 - 1 / α) * d :=
    mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ hα hα0.le)) (Nat.cast_nonneg d)
  have h1 : ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (parabolicHausdorffDim_ne_top hα0 A)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
    (dimH_le_of_one_le hα A)
  rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_nonneg.2 hα0.le), ENNReal.toReal_ofReal h1α] at h

/-- Real-valued `.toReal` form of the parabolic Hausdorff dimension upper bound (`1 ≤ α`). -/
theorem toReal_parabolicHausdorffDim_add_le_dimH_of_one_le {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    (parabolicHausdorffDim d α A).toReal + 1 - α ≤ (dimH A).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(dimH_lt_top_spacetime d A).ne, ENNReal.ofReal_ne_top⟩)
    (parabolicHausdorffDim_le_dimH_add_of_one_le hα A)
  rw [ENNReal.toReal_add (dimH_lt_top_spacetime d A).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.2 hα)] at h
  linarith

end ComparisonBounds

/-! ### Horizontal Slices and Constant-Drift Graph Dimension -/

section HorizontalSlice

/-- Upper bound for horizontal slices: for any `T : Set ℝ`,
`C : EuclideanSpace ℝ (Fin d)`, and `α > 0`,
`parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) ≤`
`ENNReal.ofReal (max α 1) * dimH T`. -/
theorem parabolicHausdorffDim_image_const_le {d : ℕ} {α : ℝ} (hα : 0 < α)
    (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) ≤
      ENNReal.ofReal (max α 1) * dimH T := by
  let M : ℝ := max α 1; have hM_pos : 0 < M := lt_max_iff.2 (Or.inr zero_lt_one)
  have hT_top : dimH T ≠ ⊤ := (Real.dimH_lt_top T).ne
  rw [← ENNReal.ofReal_toReal hT_top, ← ENNReal.ofReal_mul hM_pos.le]
  refine le_ofReal_add_of_forall (by positivity) fun γ hγ ↦ ?_
  let β : ℝ := γ / M
  have hβ_lt : (dimH T).toReal < β := by
    calc (dimH T).toReal = (M * (dimH T).toReal) / M := by field_simp [hM_pos.ne']
      _ < γ / M := div_lt_div_of_pos_right hγ hM_pos
  have hβ_pos : 0 < β := ENNReal.toReal_nonneg.trans_lt hβ_lt
  have hγ_pos : 0 < γ := (mul_nonneg hM_pos.le ENNReal.toReal_nonneg).trans_lt hγ
  refine parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hγ_pos.le ?_
  let K : ℝ := √(1 + d); have hK_pos : 0 < K := by positivity
  let D : ℝ := K ^ γ; have hD_pos : 0 < D := by positivity
  refine parabolicHausdorffMeasure_eq_zero_of_hausdorff_cover hβ_pos hD_pos
    (hausdorffMeasure_eq_zero_of_toReal_lt hT_top hβ_lt)
    (fun p ↦ (WithLp.ofLp p).1) (by rintro _ ⟨t, ht, rfl⟩; exact ht) fun δ hδ ↦ ?_
  let δ' : ℝ := min (1 / 2) (min (δ / (2 * K)) ((δ / K) ^ α / 2))
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (lt_min (div_pos hδ (by positivity))
    (div_pos (Real.rpow_pos_of_pos (div_pos hδ hK_pos) α) zero_lt_two))
  have h2δ'_le1 : 2 * δ' ≤ 1 := by
    linarith [min_le_left (1 / 2) (min (δ / (2 * K)) ((δ / K) ^ α / 2))]
  refine ⟨δ', hδ'_pos, fun I hI hIdiam η hη ↦ ?_⟩
  let c := max (2 * Metric.diam I) η; have hc_pos : 0 < c := hη.1.trans_le (le_max_right _ _)
  have h2diam : 2 * Metric.diam I ≤ 2 * δ' :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ'_pos.le hIdiam) zero_le_two
  have hc_le_2δ' : c ≤ 2 * δ' := max_le h2diam hη.2
  have hc_mem : c ∈ Ioc 0 1 := ⟨hc_pos, hc_le_2δ'.trans h2δ'_le1⟩
  let P := alphaParabolicCylinder d α (hI.some - c / 2) c C
  have hdiamP : Metric.diam P ≤ K * c ^ (1 / M) := by
    rcases le_or_gt α 1 with hα1 | hα1
    · simpa [M, max_eq_right hα1, K] using
        diam_alphaParabolicCylinder_le_of_le_one hα hα1 _ hc_mem C
    · simpa [M, max_eq_left hα1.le, K] using
        diam_alphaParabolicCylinder_le_of_one_le hα1.le _ hc_mem C
  have hKc_le_δ : K * c ^ (1 / M) ≤ δ := by
    have hδ'_le1 : δ' ≤ δ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'_le2 : δ' ≤ (δ / K) ^ α / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rcases le_or_gt α 1 with hα1 | hα1
    · have h1 : 2 * δ' ≤ δ / K := by linarith [show 2 * (δ / (2 * K)) = δ / K by ring]
      calc K * c ^ (1 / M) = K * c := by simp [M, max_eq_right hα1]
        _ ≤ K * (2 * δ') := by gcongr
        _ ≤ K * (δ / K) := by gcongr
        _ = δ := mul_div_cancel₀ _ hK_pos.ne'
    · have h2 : 2 * δ' ≤ (δ / K) ^ α := by linarith
      calc K * c ^ (1 / M) ≤ K * ((δ / K) ^ α) ^ (1 / α) := by
            rw [show M = α from max_eq_left hα1.le]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hc_pos.le (hc_le_2δ'.trans h2) (one_div_nonneg.2 hα.le)) hK_pos.le
        _ = δ := by
            rw [← Real.rpow_mul (div_pos hδ hK_pos).le, mul_one_div_cancel hα.ne', Real.rpow_one,
              mul_div_cancel₀ _ hK_pos.ne']
  refine ⟨PUnit, inferInstance, fun _ ↦ P, ?_,
    fun _ _ ↦ isAlphaParabolicCylinder_alphaParabolicCylinder hc_mem C, fun _ ↦ ?_, ?_⟩
  · rintro _ ⟨⟨t, ht, rfl⟩, htI⟩
    refine mem_iUnion.2 ⟨PUnit.unit, ?_⟩; rw [mem_alphaParabolicCylinder_iff]
    have hdist : dist t hI.some ≤ c / 2 :=
      (Metric.dist_le_diam_of_mem' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIdiam)
        htI hI.some_mem).trans (by linarith [le_max_left (2 * Metric.diam I) η])
    rw [Real.dist_eq, abs_le] at hdist
    exact ⟨⟨by linarith [hdist.1], by linarith [hdist.2]⟩,
      fun j ↦ ⟨le_rfl, by linarith [Real.rpow_nonneg hc_pos.le (1 / α)]⟩⟩
  · rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_; change Metric.diam P ≤ _
    exact hdiamP.trans hKc_le_δ
  · rw [Finset.univ_unique, Finset.sum_singleton]; refine iSup_le fun _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder _ _ _ _ _).isBounded.ediam_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hγ_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_; change (Metric.diam P) ^ γ ≤ _
    calc (Metric.diam P) ^ γ ≤ (K * c ^ (1 / M)) ^ γ :=
          Real.rpow_le_rpow Metric.diam_nonneg hdiamP hγ_pos.le
      _ = D * (c ^ (1 / M)) ^ γ := Real.mul_rpow hK_pos.le (Real.rpow_nonneg hc_pos.le _)
      _ = D * c ^ β := by
          rw [← Real.rpow_mul hc_pos.le]; congr 2; dsimp [β]; field_simp [hM_pos.ne']

/-- Geometric temporal-projection Hausdorff measure lower bound for horizontal slices (`1 ≤ α`,
`[NeZero d]`). -/
theorem hausdorffMeasure_le_parabolicHausdorffMeasure_image_const {d : ℕ} [NeZero d]
    {α γ : ℝ} (hα : 1 ≤ α) (hγ : 0 ≤ γ) (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    μH[γ] T ≤ parabolicHausdorffMeasure d α (α * γ) ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rw [Measure.hausdorffMeasure_apply, parabolicHausdorffMeasure_def]
  refine iSup₂_le fun r hr ↦ ?_; obtain ⟨δ, hδ, hδr⟩ := exists_pos_ofReal_le r hr
  refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure d α (α * γ) δ
    ((fun t ↦ WithLp.toLp 2 (t, C)) '' T)) δ hδ)
  rw [parabolicHausdorffPreMeasure_def]
  refine le_iInf₂ fun P hcov ↦ le_iInf fun hcyl ↦ le_iInf fun hdiam ↦ ?_
  choose t c x hc hP using fun k (hk : (P k).Nonempty) ↦ isAlphaParabolicCylinder_iff.1 (hcyl k hk)
  let I : ℕ → Set ℝ := fun k ↦ if hk : (P k).Nonempty then Icc (t k hk) (t k hk + c k hk) else ∅
  have hIcov : T ⊆ ⋃ k, I k := fun τ hτ ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ⟨τ, hτ, rfl⟩)
    have hne : (P k).Nonempty := ⟨WithLp.toLp 2 (τ, C), hk⟩
    refine mem_iUnion.2 ⟨k, ?_⟩; dsimp only [I]; split_ifs
    exact (mem_alphaParabolicCylinder_iff.1 (hP k hne ▸ hk)).1
  have hIdiam : ∀ k, Metric.ediam (I k) ≤ r := fun k ↦ by
    dsimp only [I]; split_ifs with hk
    · have hc_le : c k hk ≤ Metric.diam (P k) := by
        rw [hP k hk]; exact le_diam_alphaParabolicCylinder d α _ (hc k hk).1.le (x k hk)
      calc Metric.ediam (Icc (t k hk) (t k hk + c k hk))
          = ENNReal.ofReal (c k hk) := by rw [Real.ediam_Icc, add_sub_cancel_left]
        _ ≤ Metric.ediam (P k) := by
            rw [← ENNReal.ofReal_toReal (hcyl k hk).ediam_ne_top]
            refine ENNReal.ofReal_le_ofReal ?_; change _ ≤ Metric.diam (P k); exact hc_le
        _ ≤ ENNReal.ofReal δ := hdiam k
        _ ≤ r := hδr
    · simp
  have hinf : (⨅ (t : ℕ → Set ℝ) (_ : T ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ γ) ≤
      ∑' k, ⨆ _ : (I k).Nonempty, Metric.ediam (I k) ^ γ :=
    iInf_le_of_le I <| iInf_le_of_le hIcov <| iInf_le_of_le hIdiam le_rfl
  refine hinf.trans (tsum_le_tsum fun k ↦ ?_)
  dsimp only [I]; split_ifs with hk
  · rw [iSup_pos hk]; refine iSup_le fun _ ↦ ?_
    have hc_le : (c k hk) ^ (1 / α) ≤ Metric.diam (P k) := by
      rw [hP k hk]; exact rpow_le_diam_alphaParabolicCylinder _ (hc k hk).1.le (x k hk)
    calc Metric.ediam (Icc (t k hk) (t k hk + c k hk)) ^ γ
        = (ENNReal.ofReal (c k hk)) ^ γ := by rw [Real.ediam_Icc, add_sub_cancel_left]
      _ = ((ENNReal.ofReal ((c k hk) ^ (1 / α)))) ^ (α * γ) := by
          rw [ENNReal.ofReal_rpow_of_pos (hc k hk).1,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hc k hk).1 _),
            ← Real.rpow_mul (hc k hk).1.le]
          congr 2; rw [← mul_assoc, one_div_mul_cancel hα0.ne', one_mul]
      _ ≤ Metric.ediam (P k) ^ (α * γ) := by
          refine ENNReal.rpow_le_rpow ?_ (mul_nonneg hα0.le hγ)
          rw [← ENNReal.ofReal_toReal (hcyl k hk).ediam_ne_top]
          refine ENNReal.ofReal_le_ofReal ?_; change _ ≤ Metric.diam (P k); exact hc_le
  · simp

/-- Exact horizontal-slice formula for `0 < α ≤ 1` (valid for all `d : ℕ`). -/
theorem parabolicHausdorffDim_image_const_of_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) = dimH T := by
  refine le_antisymm ?_ ?_
  · simpa [max_eq_right hα1] using parabolicHausdorffDim_image_const_le hα0 T C
  · rw [← (isometry_toLp_pair_right C).dimH_image T]; exact dimH_le_parabolicHausdorffDim d α _

/-- **Horizontal-slice / constant-drift dimension formula**:
for `0 < α` and `[NeZero d]`,
`parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) =`
`ENNReal.ofReal (max α 1) * dimH T`. -/
theorem parabolicHausdorffDim_image_const {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α)
    (T : Set ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    parabolicHausdorffDim d α ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) =
      ENNReal.ofReal (max α 1) * dimH T := by
  rcases le_or_gt α 1 with hα1 | hα1
  · simpa [max_eq_right hα1] using parabolicHausdorffDim_image_const_of_le_one hα hα1 T C
  · refine le_antisymm (parabolicHausdorffDim_image_const_le hα T C) ?_
    rw [max_eq_left hα1.le, parabolicHausdorffDim_def]; refine le_iInf₂ fun β hβ ↦ ?_
    let a : ℝ≥0 := Real.toNNReal α
    have ha : (a : ℝ) = α := Real.coe_toNNReal α hα.le
    have ha0 : a ≠ 0 := by rw [← NNReal.coe_ne_zero, ha]; exact hα.ne'
    let γ : ℝ≥0 := β / a
    have hαγ : α * (γ : ℝ) = (β : ℝ) := by rw [← ha, ← NNReal.coe_mul, mul_div_cancel₀ β ha0]
    have hμ0 : μH[(γ : ℝ)] T = 0 := by
      have hle : μH[(γ : ℝ)] T ≤ parabolicHausdorffMeasure d α (β : ℝ)
          ((fun t ↦ WithLp.toLp 2 (t, C)) '' T) := by
        simpa [hαγ] using hausdorffMeasure_le_parabolicHausdorffMeasure_image_const hα1.le
            γ.val_nonneg T C
      rw [hβ] at hle; exact le_antisymm hle bot_le
    have hdim_le : dimH T ≤ (γ : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ0]; exact ENNReal.zero_ne_top)
    calc ENNReal.ofReal α * dimH T ≤ ENNReal.ofReal α * (γ : ℝ≥0∞) := by gcongr
      _ = (β : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul hα.le, hαγ]

end HorizontalSlice

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Zero-dimension witness: a singleton in `ℝ × ℝ` has zero `2`-parabolic Hausdorff dimension. -/
theorem parabolicHausdorffDim_singleton_zero_witness :
    parabolicHausdorffDim 1 2 ({(0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))} : Set _) = 0 :=
  parabolicHausdorffDim_singleton zero_lt_two 0

/-- Positive separation witness: for `[NeZero d]`, `{(t, 0) | t ∈ [0, 1]}` has `dimH = 1`
and `parabolicHausdorffDim d 2 = 2`, exhibiting `dimH S < parabolicHausdorffDim d 2 S`. -/
theorem parabolicHausdorffDim_two_unitTimeSegment_witness (d : ℕ) [NeZero d] :
    let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
      (fun t : ℝ ↦ WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin d)))) '' Set.Icc 0 1
    dimH S = 1 ∧ parabolicHausdorffDim d 2 S = 2 := by
  intro S
  have hIcc : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior
        (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩),
      Module.finrank_self, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [(isometry_toLp_pair_right (0 : EuclideanSpace ℝ (Fin d))).dimH_image, hIcc]
  · rw [parabolicHausdorffDim_image_const zero_lt_two, hIcc, mul_one]; norm_num

end Witnesses

end MeasureTheory
