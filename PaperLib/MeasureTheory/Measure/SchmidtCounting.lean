/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Schmidt's Dyadic Borel–Cantelli Counting Theorem

This module proves Wolfgang M. Schmidt's classical metrical counting theorem
(*Trans. Amer. Math. Soc.* **95** (1960), 516–529, Theorem 1) for a measurable family of
Borel measures `N : Ω → Measure (Fin d → ℝ)` on punctured Euclidean space `ℝ^d \ {0}` (`d ≥ 1`)
whose first moment matches Lebesgue volume and whose second-moment discrepancy satisfies a linear
variance bound with respect to Lebesgue measure. All proofs rely solely on standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.exists_volume_interpolated_sequence`: continuous volume interpolation
  of an increasing family `{A_T}_{T > 0}` of bounded Borel subsets of `ℝ^d \ {0}` with diverging
  volume by a monotone sequence `{B_k}_{k : ℕ}` of bounded Borel subsets of `ℝ^d \ {0}`
  satisfying `volume (B k) = k` and a single Borel null set `N ⊆ ℝ^d \ {0}` such that
  `B ⌊(volume (A T)).toReal⌋₊ ⊆ A T ⊆ B (⌊(volume (A T)).toReal⌋₊ + 1) ∪ N` for every `T > 0`.
- `PaperLib.MeasureTheory.schmidt_counting_ae_of_tendsto_atTop`: for diverging families
  `(volume (A T)).toReal → ∞` and any `ε > 0`, almost every `ω` admits `T₀ > 0` such that
  `|(N ω (A T)).toReal - (volume (A T)).toReal| ≤ (volume (A T)).toReal ^ (1 / 2 + ε)` for all
  `T > T₀`.
- `PaperLib.MeasureTheory.schmidt_counting_ae`: general form without assuming divergence of
  `volume (A T)`, yielding for almost every `ω` a random constant `K > 0` and threshold `T₀ > 0`
  with `|(N ω (A T)).toReal - (volume (A T)).toReal| ≤ K * (volume (A T)).toReal ^ (1 / 2 + ε)`
  for all `T > T₀`.
- `PaperLib.MeasureTheory.schmidt_counting_tendsto_one_ae`: strong law of large numbers
  corollary showing `(N ω (A T)).toReal / (volume (A T)).toReal → 1` almost everywhere as `T → ∞`
  whenever `(volume (A T)).toReal → ∞`.

## References

* W. M. Schmidt, *A Metrical Theorem In Geometry of Numbers*, Trans. Amer. Math. Soc. **95**
  (1960), 516–529, Theorem 1, doi:10.1090/s0002-9947-1960-0117222-9.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).

## Tags

Schmidt counting theorem, Borel-Cantelli, dyadic decomposition, volume interpolation
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Continuous Volume Interpolation -/

section VolumeInterpolation

private lemma volume_ball_zero_fin {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Fin d → ℝ) r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [Nat.ne_of_gt (Nat.pos_of_ne_zero (by omega : d ≠ 0))]
  · have hball :
        Metric.ball (0 : Fin d → ℝ) r = Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-r) r) := by
      ext x
      simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrpos, Real.norm_eq_abs, abs_lt,
        mem_univ_pi, mem_Ioo]
    rw [hball, volume_pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * r)]

private lemma continuousOn_volume_inter_ball_toReal {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Fin d → ℝ)} (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) :
    ContinuousOn (fun r : ℝ ↦ (volume (D ∩ Metric.ball (0 : Fin d → ℝ) r)).toReal) (Ici 0) := by
  have hlip : ∀ r₁ ∈ Ici (0 : ℝ), ∀ r₂ ∈ Ici (0 : ℝ), r₁ ≤ r₂ →
      |(volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₂)).toReal -
          (volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₁)).toReal| ≤
        (2 * r₂) ^ d - (2 * r₁) ^ d := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁' : 0 ≤ r₁ := hr₁
    have hr₂' : 0 ≤ r₂ := hr₂
    have hsub : D ∩ Metric.ball (0 : Fin d → ℝ) r₁ ⊆ D ∩ Metric.ball (0 : Fin d → ℝ) r₂ :=
      inter_subset_inter_right D (Metric.ball_subset_ball hle)
    have hfin₂ : volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₂) ≠ ⊤ :=
      (hD_bdd.subset inter_subset_left).measure_lt_top.ne
    have hfin₁ : volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₁) ≠ ⊤ :=
      (hD_bdd.subset inter_subset_left).measure_lt_top.ne
    have hmeas₁ : MeasurableSet (D ∩ Metric.ball (0 : Fin d → ℝ) r₁) :=
      hD_meas.inter Metric.isOpen_ball.measurableSet
    have hmono : (volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₁)).toReal ≤
        (volume (D ∩ Metric.ball (0 : Fin d → ℝ) r₂)).toReal :=
      ENNReal.toReal_mono hfin₂ (measure_mono hsub)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),
      ← ENNReal.toReal_sub_of_le (measure_mono hsub) hfin₂,
      ← measure_sdiff hsub hmeas₁.nullMeasurableSet hfin₁]
    have hdiff_sub :
        (D ∩ Metric.ball (0 : Fin d → ℝ) r₂) \ (D ∩ Metric.ball (0 : Fin d → ℝ) r₁) ⊆
          Metric.ball (0 : Fin d → ℝ) r₂ \ Metric.ball (0 : Fin d → ℝ) r₁ := by
      rintro x ⟨⟨hxD, hx₂⟩, hnx₁⟩
      exact ⟨hx₂, fun hx₁ ↦ hnx₁ ⟨hxD, hx₁⟩⟩
    have hball_fin₂ : volume (Metric.ball (0 : Fin d → ℝ) r₂) ≠ ⊤ := by
      rw [volume_ball_zero_fin hd hr₂']; exact ENNReal.ofReal_ne_top
    have hball_fin₁ : volume (Metric.ball (0 : Fin d → ℝ) r₁) ≠ ⊤ := by
      rw [volume_ball_zero_fin hd hr₁']; exact ENNReal.ofReal_ne_top
    calc
      (volume ((D ∩ Metric.ball (0 : Fin d → ℝ) r₂) \
          (D ∩ Metric.ball (0 : Fin d → ℝ) r₁))).toReal
        ≤ (volume (Metric.ball (0 : Fin d → ℝ) r₂ \ Metric.ball (0 : Fin d → ℝ) r₁)).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top hball_fin₂ (measure_mono sdiff_subset))
            (measure_mono hdiff_sub)
      _ = (volume (Metric.ball (0 : Fin d → ℝ) r₂) -
            volume (Metric.ball (0 : Fin d → ℝ) r₁)).toReal := by
          rw [measure_sdiff (Metric.ball_subset_ball hle)
            Metric.isOpen_ball.measurableSet.nullMeasurableSet hball_fin₁]
      _ = (volume (Metric.ball (0 : Fin d → ℝ) r₂)).toReal -
            (volume (Metric.ball (0 : Fin d → ℝ) r₁)).toReal :=
          ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hle)) hball_fin₂
      _ = (2 * r₂) ^ d - (2 * r₁) ^ d := by
          rw [volume_ball_zero_fin hd hr₂', volume_ball_zero_fin hd hr₁',
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp
    ((continuous_const.mul continuous_id).pow d : Continuous (fun r : ℝ ↦ (2 * r) ^ d)) r₀ ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rcases le_total r₀ r with hle | hle
  · exact (hlip r₀ hr₀ r hr hle).trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hδ_bound r hdist))
  · rw [abs_sub_comm]
    refine (hlip r hr r₀ hr₀ hle).trans_lt ((le_abs_self _).trans_lt ?_)
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using hδ_bound r hdist

private def volLeSet {d : ℕ} (A : ℝ → Set (Fin d → ℝ)) (k : ℕ) : Set ℝ :=
  {T : ℝ | 0 < T ∧ (volume (A T)).toReal ≤ (k : ℝ)}

private def volGeSet {d : ℕ} (A : ℝ → Set (Fin d → ℝ)) (k : ℕ) : Set ℝ :=
  {T : ℝ | 0 < T ∧ (k : ℝ) ≤ (volume (A T)).toReal}

private def lowerApprox {d : ℕ} (A : ℝ → Set (Fin d → ℝ)) (k : ℕ) : Set (Fin d → ℝ) :=
  ⋃ T ∈ volLeSet A k, A T

private def upperApprox {d : ℕ} (A : ℝ → Set (Fin d → ℝ)) (k : ℕ) : Set (Fin d → ℝ) :=
  ⋂ T ∈ volGeSet A k, A T

private lemma vol_toReal_mono {d : ℕ} {A : ℝ → Set (Fin d → ℝ)}
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
    (volume (A S)).toReal ≤ (volume (A T)).toReal :=
  ENNReal.toReal_mono (hA_bdd T (lt_of_lt_of_le hS hST)).measure_lt_top.ne
    (measure_mono (hA_mono hS hST))

private lemma exists_vol_gt {d : ℕ} {A : ℝ → Set (Fin d → ℝ)}
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) (c : ℝ) :
    ∃ T > 0, c < (volume (A T)).toReal := by
  obtain ⟨T, hT1, hT2⟩ := ((hA_top.eventually_gt_atTop c).and (eventually_gt_atTop 0)).exists
  exact ⟨T, hT2, hT1⟩

private lemma lowerApprox_props {d : ℕ} {A : ℝ → Set (Fin d → ℝ)}
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) (k : ℕ) :
    MeasurableSet (lowerApprox A k) ∧ Bornology.IsBounded (lowerApprox A k) ∧
      (0 : Fin d → ℝ) ∉ lowerApprox A k ∧ volume (lowerApprox A k) ≤ (k : ℝ≥0∞) := by
  obtain ⟨Thi, hThi_pos, hThi_gt⟩ := exists_vol_gt hA_top (k : ℝ)
  have hle_Thi : ∀ T ∈ volLeSet A k, T ≤ Thi := by
    intro T hT
    by_contra hlt; push Not at hlt
    linarith [vol_toReal_mono hA_bdd hA_mono hThi_pos hlt.le, hT.2]
  have hsub_Thi : lowerApprox A k ⊆ A Thi :=
    iUnion₂_subset fun T hT ↦ hA_mono hT.1 (hle_Thi T hT)
  have hbdd : Bornology.IsBounded (lowerApprox A k) := (hA_bdd Thi hThi_pos).subset hsub_Thi
  have hzero : (0 : Fin d → ℝ) ∉ lowerApprox A k := fun h ↦ hA_zero Thi hThi_pos (hsub_Thi h)
  rcases (volLeSet A k).eq_empty_or_nonempty with hemp | hne
  · have hM : lowerApprox A k = ∅ := by simp [lowerApprox, hemp]
    exact ⟨hM ▸ MeasurableSet.empty, hbdd, hzero, by simp [hM]⟩
  · have hbdd_above : BddAbove (volLeSet A k) := ⟨Thi, hle_Thi⟩
    set s := sSup (volLeSet A k)
    by_cases hs : s ∈ volLeSet A k
    · have hM : lowerApprox A k = A s :=
        Subset.antisymm (iUnion₂_subset fun T hT ↦ hA_mono hT.1 (le_csSup hbdd_above hT))
          (subset_biUnion_of_mem hs)
      refine ⟨hM ▸ hA_meas s hs.1, hbdd, hzero, ?_⟩
      rw [hM, ← ENNReal.ofReal_toReal (hA_bdd s hs.1).measure_lt_top.ne,
        ← ENNReal.ofReal_natCast k]
      exact ENNReal.ofReal_le_ofReal hs.2
    · have ⟨t₀, ht₀⟩ := hne
      have ht₀_le : t₀ ≤ s := le_csSup hbdd_above ht₀
      have ht₀_lt : t₀ < s := lt_of_le_of_ne ht₀_le (fun h ↦ hs (h ▸ ht₀))
      let t : ℕ → ℝ := fun n ↦ s - (s - t₀) / ((n : ℝ) + 1)
      have ht_ge : ∀ n, t₀ ≤ t n := fun n ↦ by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (s - t₀) / ((n : ℝ) + 1) ≤ s - t₀ := div_le_self (sub_nonneg.mpr ht₀_le) h1
        dsimp [t]; linarith
      have ht_lt : ∀ n, t n < s := fun n ↦ by
        have hpos : (0 : ℝ) < (s - t₀) / ((n : ℝ) + 1) := by positivity
        dsimp [t]; linarith
      have ht_mem : ∀ n, t n ∈ volLeSet A k := fun n ↦ by
        obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hne (ht_lt n)
        have htn_pos : 0 < t n := lt_of_lt_of_le ht₀.1 (ht_ge n)
        exact ⟨htn_pos, (vol_toReal_mono hA_bdd hA_mono htn_pos htu.le).trans hu.2⟩
      have ht_mono : Monotone t := fun m n hmn ↦ by
        dsimp [t]
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        have hdiv : (s - t₀) / ((n : ℝ) + 1) ≤ (s - t₀) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀_le) (by positivity) hle
        linarith
      have ht_tendsto : Tendsto t atTop (𝓝 s) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (s - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [t] using tendsto_const_nhds.sub hdiv
      have hM : lowerApprox A k = ⋃ n : ℕ, A (t n) := by
        refine Subset.antisymm (iUnion₂_subset fun T hT ↦ ?_)
          (iUnion_subset fun n ↦ subset_biUnion_of_mem (ht_mem n))
        have hT_lt : T < s := lt_of_le_of_ne (le_csSup hbdd_above hT) (fun h ↦ hs (h ▸ hT))
        obtain ⟨n, hn⟩ := (ht_tendsto.eventually (Ioi_mem_nhds hT_lt)).exists
        exact (hA_mono hT.1 (le_of_lt hn)).trans (subset_iUnion (fun m ↦ A (t m)) n)
      refine ⟨hM ▸ MeasurableSet.iUnion (fun n ↦ hA_meas (t n) (ht_mem n).1), hbdd, hzero, ?_⟩
      have hvol_tendsto :
          Tendsto (fun n ↦ volume (A (t n))) atTop (𝓝 (volume (lowerApprox A k))) :=
        hM ▸ tendsto_measure_iUnion_atTop (fun m n hmn ↦ hA_mono (ht_mem m).1 (ht_mono hmn))
      refine le_of_tendsto hvol_tendsto (Eventually.of_forall fun n ↦ ?_)
      rw [← ENNReal.ofReal_toReal (hA_bdd (t n) (ht_mem n).1).measure_lt_top.ne,
        ← ENNReal.ofReal_natCast k]
      exact ENNReal.ofReal_le_ofReal (ht_mem n).2

private lemma upperApprox_props {d : ℕ} {A : ℝ → Set (Fin d → ℝ)}
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) (k : ℕ) :
    MeasurableSet (upperApprox A k) ∧ Bornology.IsBounded (upperApprox A k) ∧
      (0 : Fin d → ℝ) ∉ upperApprox A k ∧ (k : ℝ≥0∞) ≤ volume (upperApprox A k) := by
  obtain ⟨T₀, hT₀_pos, hT₀_gt⟩ := exists_vol_gt hA_top (k : ℝ)
  have hne : (volGeSet A k).Nonempty := ⟨T₀, hT₀_pos, hT₀_gt.le⟩
  have hbdd_below : BddBelow (volGeSet A k) := ⟨0, fun T hT ↦ hT.1.le⟩
  have hsub_T₀ : upperApprox A k ⊆ A T₀ := biInter_subset_of_mem ⟨hT₀_pos, hT₀_gt.le⟩
  have hbdd : Bornology.IsBounded (upperApprox A k) := (hA_bdd T₀ hT₀_pos).subset hsub_T₀
  have hzero : (0 : Fin d → ℝ) ∉ upperApprox A k := fun h ↦ hA_zero T₀ hT₀_pos (hsub_T₀ h)
  set p := sInf (volGeSet A k)
  have hp_nonneg : 0 ≤ p := le_csInf hne fun T hT ↦ hT.1.le
  by_cases hp : p ∈ volGeSet A k
  · have hP : upperApprox A k = A p :=
      Subset.antisymm (biInter_subset_of_mem hp)
        (subset_iInter₂ fun T hT ↦ hA_mono hp.1 (csInf_le hbdd_below hT))
    refine ⟨hP ▸ hA_meas p hp.1, hbdd, hzero, ?_⟩
    rw [hP, ← ENNReal.ofReal_toReal (hA_bdd p hp.1).measure_lt_top.ne, ← ENNReal.ofReal_natCast k]
    exact ENNReal.ofReal_le_ofReal hp.2
  · have hp_lt : p < T₀ := lt_of_le_of_ne (csInf_le hbdd_below ⟨hT₀_pos, hT₀_gt.le⟩)
      (fun h ↦ hp (h ▸ ⟨hT₀_pos, hT₀_gt.le⟩))
    let t : ℕ → ℝ := fun n ↦ p + (T₀ - p) / ((n : ℝ) + 1)
    have ht_gt : ∀ n, p < t n := fun n ↦ by
      have hpos : (0 : ℝ) < (T₀ - p) / ((n : ℝ) + 1) := by positivity
      dsimp [t]; linarith
    have ht_pos : ∀ n, 0 < t n := fun n ↦ lt_of_le_of_lt hp_nonneg (ht_gt n)
    have ht_mem : ∀ n, t n ∈ volGeSet A k := fun n ↦ by
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne (ht_gt n)
      exact ⟨ht_pos n, hu.2.trans (vol_toReal_mono hA_bdd hA_mono hu.1 hut.le)⟩
    have ht_anti : Antitone t := fun m n hmn ↦ by
      dsimp [t]
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hdiv : (T₀ - p) / ((n : ℝ) + 1) ≤ (T₀ - p) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hp_lt.le) (by positivity) hle
      linarith
    have ht_tendsto : Tendsto t atTop (𝓝 p) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (T₀ - p) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t] using tendsto_const_nhds.add hdiv
    have hP : upperApprox A k = ⋂ n : ℕ, A (t n) := by
      refine Subset.antisymm (subset_iInter fun n ↦ biInter_subset_of_mem (ht_mem n))
        (subset_iInter₂ fun T hT ↦ ?_)
      have hp_lt_T : p < T := lt_of_le_of_ne (csInf_le hbdd_below hT) (fun h ↦ hp (h ▸ hT))
      obtain ⟨n, hn⟩ := (ht_tendsto.eventually (Iio_mem_nhds hp_lt_T)).exists
      exact (iInter_subset (fun m ↦ A (t m)) n).trans (hA_mono (ht_pos n) (le_of_lt hn))
    refine ⟨hP ▸ MeasurableSet.iInter (fun n ↦ hA_meas (t n) (ht_pos n)), hbdd, hzero, ?_⟩
    have hvol_tendsto : Tendsto (fun n ↦ volume (A (t n))) atTop (𝓝 (volume (upperApprox A k))) :=
      hP ▸ tendsto_measure_iInter_atTop
        (fun n ↦ (hA_meas (t n) (ht_pos n)).nullMeasurableSet)
        (fun m n hmn ↦ hA_mono (ht_pos n) (ht_anti hmn))
        ⟨0, (hA_bdd (t 0) (ht_pos 0)).measure_lt_top.ne⟩
    refine ge_of_tendsto hvol_tendsto (Eventually.of_forall fun n ↦ ?_)
    rw [← ENNReal.ofReal_toReal (hA_bdd (t n) (ht_pos n)).measure_lt_top.ne,
      ← ENNReal.ofReal_natCast k]
    exact ENNReal.ofReal_le_ofReal (ht_mem n).2

private lemma interp_rad_spec {d : ℕ} (hd : 1 ≤ d) {M P : Set (Fin d → ℝ)}
    (hM_meas : MeasurableSet M) (hP_meas : MeasurableSet P) (hP_bdd : Bornology.IsBounded P)
    (hMP : M ⊆ P) {k : ℕ} (hM_vol : volume M ≤ (k : ℝ≥0∞)) (hP_vol : (k : ℝ≥0∞) ≤ volume P) :
    let f : ℝ → ℝ := fun r ↦ (volume (M ∪ ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) r))).toReal
    let J : Set ℝ := {r : ℝ | 0 ≤ r ∧ (k : ℝ) ≤ f r}
    J.Nonempty ∧ volume (M ∪ ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) (sInf J))) = (k : ℝ≥0∞) := by
  intro f J
  have hM_fin : volume M ≠ ⊤ := (hP_bdd.subset hMP).measure_lt_top.ne
  have hP_fin : volume P ≠ ⊤ := hP_bdd.measure_lt_top.ne
  have hf_eq : ∀ r, f r = (volume M).toReal +
      (volume ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) r)).toReal := fun r ↦ by
    have hdisj : Disjoint M ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) r) :=
      disjoint_sdiff_self_right.mono_right inter_subset_left
    have hmeas_r : MeasurableSet ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) r) :=
      (hP_meas.diff hM_meas).inter Metric.isOpen_ball.measurableSet
    have hfin_r : volume ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) r) ≠ ⊤ :=
      (hP_bdd.subset (inter_subset_left.trans sdiff_subset)).measure_lt_top.ne
    dsimp [f]
    rw [measure_union hdisj hmeas_r, ENNReal.toReal_add hM_fin hfin_r]
  have hf_cont : ContinuousOn f (Ici 0) :=
    (continuousOn_const.add (continuousOn_volume_inter_ball_toReal hd (hP_meas.diff hM_meas)
      (hP_bdd.subset sdiff_subset))).congr fun r _ ↦ hf_eq r
  have hne : J.Nonempty := by
    obtain ⟨R, hR⟩ := hP_bdd.subset_closedBall (0 : Fin d → ℝ)
    let R' := max R 0 + 1
    have hP_sub : P ⊆ Metric.ball (0 : Fin d → ℝ) R' :=
      hR.trans (Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 0]))
    have hunion : M ∪ ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) R') = P := by
      rw [inter_eq_left.mpr (sdiff_subset.trans hP_sub), union_sdiff_cancel hMP]
    refine ⟨R', by dsimp [R']; positivity, ?_⟩
    dsimp [f]; rw [hunion]
    simpa using ENNReal.toReal_mono hP_fin hP_vol
  have hbdd_below : BddBelow J := ⟨0, fun r hr ↦ hr.1⟩
  have hclosed : IsClosed J := by
    have hJ : J = Ici (0 : ℝ) ∩ f ⁻¹' Ici (k : ℝ) := by ext r; simp [J]
    rw [hJ]
    exact hf_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hmem : sInf J ∈ J := hclosed.csInf_mem hne hbdd_below
  have hf_eq_k : f (sInf J) = (k : ℝ) := by
    refine le_antisymm ?_ hmem.2
    rcases hmem.1.eq_or_lt with h0 | hpos
    · rw [← h0]; dsimp [f]
      simp only [Metric.ball_zero, inter_empty, union_empty]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) hM_vol
    · let s : ℕ → ℝ := fun n ↦ sInf J - sInf J / ((n : ℝ) + 2)
      have hs_nonneg : ∀ n, 0 ≤ s n := fun n ↦ by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : sInf J / ((n : ℝ) + 2) ≤ sInf J := div_le_self hpos.le h1
        dsimp [s]; linarith
      have hs_lt : ∀ n, s n < sInf J := fun n ↦ by
        have hpos' : (0 : ℝ) < sInf J / ((n : ℝ) + 2) := by positivity
        dsimp [s]; linarith
      have hs_not : ∀ n, f (s n) < (k : ℝ) := fun n ↦ by
        by_contra hge; push Not at hge
        linarith [csInf_le hbdd_below ⟨hs_nonneg n, hge⟩, hs_lt n]
      have hs_tendsto : Tendsto s atTop (𝓝[Ici 0] (sInf J)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hs_nonneg⟩
        have hdiv : Tendsto (fun n : ℕ ↦ sInf J / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s] using tendsto_const_nhds.sub hdiv
      exact le_of_tendsto ((hf_cont (sInf J) hmem.1).tendsto.comp hs_tendsto)
        (Eventually.of_forall fun n ↦ (hs_not n).le)
  refine ⟨hne, ?_⟩
  have hsub : M ∪ ((P \ M) ∩ Metric.ball (0 : Fin d → ℝ) (sInf J)) ⊆ P :=
    union_subset hMP (inter_subset_left.trans sdiff_subset)
  rw [← ENNReal.ofReal_toReal (hP_bdd.subset hsub).measure_lt_top.ne]
  change ENNReal.ofReal (f (sInf J)) = (k : ℝ≥0∞)
  rw [hf_eq_k, ENNReal.ofReal_natCast]

/-- Given an increasing family `{A_T}_{T > 0}` of bounded Borel subsets of `ℝ^d \ {0}` (`d ≥ 1`)
whose Lebesgue volume diverges as `T → ∞`, there exist a monotone sequence `{B_k}_{k : ℕ}` of
bounded Borel subsets of `ℝ^d \ {0}` with exact integer volumes `volume (B k) = k` and a Borel
null set `N ⊆ ℝ^d \ {0}` such that every `A T` is sandwiched as
`B ⌊(volume (A T)).toReal⌋₊ ⊆ A T ⊆ B (⌊(volume (A T)).toReal⌋₊ + 1) ∪ N`. -/
theorem exists_volume_interpolated_sequence {d : ℕ} (hd : 1 ≤ d)
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) :
    ∃ (B : ℕ → Set (Fin d → ℝ)) (N : Set (Fin d → ℝ)),
      (∀ k, MeasurableSet (B k)) ∧
      (∀ k, Bornology.IsBounded (B k)) ∧
      (∀ k, (0 : Fin d → ℝ) ∉ B k) ∧
      Monotone B ∧
      (∀ k, volume (B k) = (k : ℝ≥0∞)) ∧
      MeasurableSet N ∧
      (0 : Fin d → ℝ) ∉ N ∧
      volume N = 0 ∧
      (∀ T, 0 < T →
        B ⌊(volume (A T)).toReal⌋₊ ⊆ A T ∧
        A T ⊆ B (⌊(volume (A T)).toReal⌋₊ + 1) ∪ N) := by
  classical
  -- Step 1: Construct lower/upper volume envelopes and radial interpolation sets.
  have hM := fun k ↦ lowerApprox_props hA_meas hA_bdd hA_zero hA_mono hA_top k
  have hP := fun k ↦ upperApprox_props hA_meas hA_bdd hA_zero hA_mono hA_top k
  let hit : ℕ → Prop := fun k ↦ ∃ T > 0, (volume (A T)).toReal = (k : ℝ)
  let D : ℕ → Set (Fin d → ℝ) := fun k ↦ upperApprox A k \ lowerApprox A k
  let f : ℕ → ℝ → ℝ := fun k r ↦
    (volume (lowerApprox A k ∪ (D k ∩ Metric.ball (0 : Fin d → ℝ) r))).toReal
  let J : ℕ → Set ℝ := fun k ↦ {r : ℝ | 0 ≤ r ∧ (k : ℝ) ≤ f k r}
  let rad : ℕ → ℝ := fun k ↦ sInf (J k)
  let B : ℕ → Set (Fin d → ℝ) := fun k ↦
    if hit k then upperApprox A k
    else lowerApprox A k ∪ (D k ∩ Metric.ball (0 : Fin d → ℝ) (rad k))
  let Npiece : ℕ → Set (Fin d → ℝ) := fun k ↦
    if hit k then lowerApprox A k \ upperApprox A k else ∅
  let N : Set (Fin d → ℝ) := ⋃ k : ℕ, Npiece k
  have hMP_of_hit : ∀ {k}, hit k → upperApprox A k ⊆ lowerApprox A k := by
    rintro k ⟨T, hT_pos, hT_eq⟩
    exact (biInter_subset_of_mem (s := volGeSet A k) ⟨hT_pos, hT_eq.ge⟩).trans
      (subset_biUnion_of_mem (s := volLeSet A k) ⟨hT_pos, hT_eq.le⟩)
  have hMP_of_not_hit : ∀ {k}, ¬ hit k → lowerApprox A k ⊆ upperApprox A k := by
    intro k hnh
    refine iUnion₂_subset fun T₁ hT₁ ↦ subset_iInter₂ fun T₂ hT₂ ↦ hA_mono hT₁.1 ?_
    by_contra hgt; push Not at hgt
    exact hnh ⟨T₁, hT₁.1, le_antisymm hT₁.2
      (hT₂.2.trans (vol_toReal_mono hA_bdd hA_mono hT₂.1 hgt.le))⟩
  have hvol_hit : ∀ {k}, hit k →
      volume (upperApprox A k) = (k : ℝ≥0∞) ∧ volume (lowerApprox A k) = (k : ℝ≥0∞) := by
    intro k hk
    have h2 : volume (upperApprox A k) ≤ volume (lowerApprox A k) := measure_mono (hMP_of_hit hk)
    exact ⟨le_antisymm (h2.trans (hM k).2.2.2) (hP k).2.2.2,
      le_antisymm (hM k).2.2.2 ((hP k).2.2.2.trans h2)⟩
  have hrad_spec : ∀ {k}, ¬ hit k → (J k).Nonempty ∧
      volume (lowerApprox A k ∪ (D k ∩ Metric.ball (0 : Fin d → ℝ) (rad k))) = (k : ℝ≥0∞) :=
    fun hnh ↦ interp_rad_spec hd (hM _).1 (hP _).1 (hP _).2.1 (hMP_of_not_hit hnh)
      (hM _).2.2.2 (hP _).2.2.2
  -- Step 2: Verify measurability, exact integer volume, and monotonicity of `B`.
  have hB_sub_P : ∀ k, B k ⊆ upperApprox A k := fun k ↦ by
    dsimp [B]; split_ifs with hk
    · exact Subset.rfl
    · exact union_subset (hMP_of_not_hit hk) (inter_subset_left.trans sdiff_subset)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    dsimp [B]; split_ifs
    · exact (hP k).1
    · exact (hM k).1.union (((hP k).1.diff (hM k).1).inter Metric.isOpen_ball.measurableSet)
  have hB_vol : ∀ k, volume (B k) = (k : ℝ≥0∞) := fun k ↦ by
    dsimp [B]; split_ifs with hk
    · exact (hvol_hit hk).1
    · exact (hrad_spec hk).2
  have hB_mono : Monotone B := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hP_le : upperApprox A k ⊆ upperApprox A (k + 1) :=
      subset_iInter₂ fun T hT ↦ biInter_subset_of_mem (s := volGeSet A k) ⟨hT.1, hcast.trans hT.2⟩
    by_cases hk1 : hit (k + 1)
    · simpa [B, hk1] using (hB_sub_P k).trans hP_le
    · have hMk1_sub : lowerApprox A (k + 1) ⊆ B (k + 1) := by
        simp only [B, hk1, ↓reduceIte]; exact subset_union_left
      by_cases hmid : ∃ T > 0, (k : ℝ) ≤ (volume (A T)).toReal ∧
          (volume (A T)).toReal ≤ ((k + 1 : ℕ) : ℝ)
      · obtain ⟨T, hT_pos, hT_ge, hT_le⟩ := hmid
        have h1 : upperApprox A k ⊆ A T :=
          biInter_subset_of_mem (s := volGeSet A k) ⟨hT_pos, hT_ge⟩
        have h2 : A T ⊆ lowerApprox A (k + 1) :=
          subset_biUnion_of_mem (s := volLeSet A (k + 1)) ⟨hT_pos, hT_le⟩
        exact (hB_sub_P k).trans (h1.trans (h2.trans hMk1_sub))
      · push Not at hmid
        have hnk : ¬ hit k := fun ⟨T, hT_pos, hT_eq⟩ ↦ by linarith [hmid T hT_pos hT_eq.ge]
        have hLe_eq : volLeSet A k = volLeSet A (k + 1) := by
          ext T; simp only [volLeSet, mem_ofPred_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hcast⟩, fun ⟨h1, h2⟩ ↦
            ⟨h1, le_of_not_gt fun hgt ↦ (hmid T h1 hgt.le).not_ge h2⟩⟩
        have hGe_eq : volGeSet A k = volGeSet A (k + 1) := by
          ext T; simp only [volGeSet, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hmid T h1 h2).le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hcast.trans h2⟩⟩
        have hM_eq : lowerApprox A k = lowerApprox A (k + 1) := by simp [lowerApprox, hLe_eq]
        have hP_eq : upperApprox A k = upperApprox A (k + 1) := by simp [upperApprox, hGe_eq]
        have hD_eq : D k = D (k + 1) := by simp [D, hM_eq, hP_eq]
        have hf_eq' : f k = f (k + 1) := by ext r; simp [f, hM_eq, hD_eq]
        have hJ_sub : J (k + 1) ⊆ J k := fun r hr ↦ ⟨hr.1, by rw [hf_eq']; exact hcast.trans hr.2⟩
        have hrad_le : rad k ≤ rad (k + 1) :=
          csInf_le_csInf ⟨0, fun r hr ↦ hr.1⟩ (hrad_spec hk1).1 hJ_sub
        simp only [B, hnk, hk1, ↓reduceIte, hM_eq, hD_eq]
        exact union_subset_union_right _
          (inter_subset_inter_right _ (Metric.ball_subset_ball hrad_le))
  -- Step 3: Verify measurability, zero-avoidance, and null volume of `N`.
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion fun k ↦ by
    dsimp [Npiece]; split_ifs
    · exact (hM k).1.diff (hP k).1
    · exact MeasurableSet.empty
  have hN_zero : (0 : Fin d → ℝ) ∉ N := by
    simp only [N, mem_iUnion, not_exists]
    intro k; dsimp [Npiece]; split_ifs
    · exact fun h ↦ (hM k).2.2.1 h.1
    · exact notMem_empty _
  have hN_vol : volume N = 0 := by
    refine nonpos_iff_eq_zero.mp <|
      (measure_iUnion_le _).trans_eq (tsum_eq_zero_iff.mpr fun k ↦ ?_)
    dsimp [Npiece]; split_ifs with hk
    · rw [measure_sdiff (hMP_of_hit hk) (hP k).1.nullMeasurableSet
        (by rw [(hvol_hit hk).1]; exact ENNReal.natCast_ne_top k),
        (hvol_hit hk).2, (hvol_hit hk).1, tsub_self]
    · exact measure_empty
  refine ⟨B, N, hB_meas, fun k ↦ (hP k).2.1.subset (hB_sub_P k),
    fun k h ↦ (hP k).2.2.1 (hB_sub_P k h), hB_mono, hB_vol, hN_meas, hN_zero, hN_vol, ?_⟩
  -- Step 4: Establish the sandwich inclusions for every `T > 0`.
  intro T hT_pos
  set k := ⌊(volume (A T)).toReal⌋₊
  have hk_le : (k : ℝ) ≤ (volume (A T)).toReal := Nat.floor_le ENNReal.toReal_nonneg
  have hk_lt : (volume (A T)).toReal < ((k + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (volume (A T)).toReal
  refine ⟨(hB_sub_P k).trans (biInter_subset_of_mem (s := volGeSet A k) ⟨hT_pos, hk_le⟩), ?_⟩
  refine (subset_biUnion_of_mem (s := volLeSet A (k + 1)) ⟨hT_pos, hk_lt.le⟩).trans ?_
  by_cases hk1 : hit (k + 1)
  · intro x hx
    by_cases hxP : x ∈ upperApprox A (k + 1)
    · left; simp only [B, hk1, ↓reduceIte]; exact hxP
    · right; exact mem_iUnion.mpr ⟨k + 1, by simp only [Npiece, hk1, ↓reduceIte]; exact ⟨hx, hxP⟩⟩
  · refine Subset.trans ?_ subset_union_left
    simp only [B, hk1, ↓reduceIte]; exact subset_union_left

end VolumeInterpolation

/-! ### Dyadic Decomposition and Cauchy–Schwarz Bound -/

section DyadicDecomposition

private def dyadicPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).biUnion fun r ↦
    (Finset.range (2 ^ (m - r))).image fun j ↦ (r, j)

private lemma mem_dyadicPairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ dyadicPairs m ↔ p.1 < m ∧ p.2 < 2 ^ (m - p.1) := by
  simp only [dyadicPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨fun ⟨r, hr, j, hj, h⟩ ↦ h ▸ ⟨hr, hj⟩, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, p.2, h2, Prod.mk.eta⟩⟩

private lemma sum_dyadicPairs {α : Type*} [AddCommMonoid α] (m : ℕ) (h : ℕ × ℕ → α) :
    ∑ p ∈ dyadicPairs m, h p =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)), h (r, j) := by
  unfold dyadicPairs
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_image fun _ _ _ _ hab ↦ (Prod.mk.inj hab).2
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro p ⟨_, _, rfl⟩ ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

private lemma exists_dyadic_decomp (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∀ m k : ℕ, k < 2 ^ m →
      ∃ S : Finset (ℕ × ℕ), S ⊆ dyadicPairs m ∧ S.card ≤ m ∧
        g k = ∑ p ∈ S, (g ((p.2 + 1) * 2 ^ p.1) - g (p.2 * 2 ^ p.1)) := by
  intro m
  induction m generalizing g with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp [hg0]⟩
  | succ m ih =>
    intro k hk
    by_cases hlt : k < 2 ^ m
    · obtain ⟨S, hS_sub, hS_card, hS_sum⟩ := ih g hg0 k hlt
      refine ⟨S, fun p hp ↦ ?_, hS_card.trans (Nat.le_succ m), hS_sum⟩
      obtain ⟨h1, h2⟩ := mem_dyadicPairs_iff.mp (hS_sub hp)
      exact mem_dyadicPairs_iff.mpr
        ⟨h1.trans (Nat.lt_succ_self m),
          h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · push Not at hlt
      let k' := k - 2 ^ m
      have hk' : k' < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      let g' : ℕ → ℝ := fun n ↦ g (2 ^ m + n) - g (2 ^ m)
      obtain ⟨S', hS'_sub, hS'_card, hS'_sum⟩ := ih g' (by simp [g']) k' hk'
      let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, 2 ^ (m - p.1) + p.2)
      have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
        have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
        have h2 : 2 ^ (m - p.1) + p.2 = 2 ^ (m - q.1) + q.2 := (Prod.mk.inj hpq).2
        rw [h1] at h2
        exact Prod.ext h1 (Nat.add_left_cancel h2)
      have hnot_mem : (m, 0) ∉ S'.image φ := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro p hp heq
        have h1 : p.1 < m := (mem_dyadicPairs_iff.mp (hS'_sub hp)).1
        have h2 : p.1 = m := (Prod.mk.inj heq).1
        omega
      refine ⟨insert (m, 0) (S'.image φ), ?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact mem_dyadicPairs_iff.mpr ⟨Nat.lt_succ_self m, by simp⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hq1, hq2⟩ := mem_dyadicPairs_iff.mp (hS'_sub hq)
          have hpow : 2 ^ (m + 1 - q.1) = 2 ^ (m - q.1) + 2 ^ (m - q.1) := by
            have heq : m + 1 - q.1 = (m - q.1) + 1 := by omega
            rw [heq, pow_succ]; ring
          exact mem_dyadicPairs_iff.mpr ⟨hq1.trans (Nat.lt_succ_self m), by dsimp [φ]; omega⟩
      · rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective S' hφ_inj]
        exact Nat.add_le_add_right hS'_card 1
      · rw [Finset.sum_insert hnot_mem, Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)]
        have hhead : g ((0 + 1) * 2 ^ m) - g (0 * 2 ^ m) = g (2 ^ m) := by simp [hg0]
        rw [hhead]
        have htail : ∑ p ∈ S', (g (((φ p).2 + 1) * 2 ^ (φ p).1) - g ((φ p).2 * 2 ^ (φ p).1)) =
            g' k' := by
          rw [hS'_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp1 : p.1 < m := (mem_dyadicPairs_iff.mp (hS'_sub hp)).1
          have hpow : 2 ^ (m - p.1) * 2 ^ p.1 = 2 ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hp1.le]
          have h1 : ((φ p).2 + 1) * 2 ^ (φ p).1 = 2 ^ m + (p.2 + 1) * 2 ^ p.1 := by
            dsimp [φ]; rw [← hpow]; ring
          have h2 : (φ p).2 * 2 ^ (φ p).1 = 2 ^ m + p.2 * 2 ^ p.1 := by
            dsimp [φ]; rw [← hpow]; ring
          rw [h1, h2]; dsimp [g']; ring
        rw [htail]; dsimp [g', k']; rw [Nat.add_sub_of_le hlt]; ring

private lemma sq_le_mul_sum_dyadic (g : ℕ → ℝ) (hg0 : g 0 = 0) {m k : ℕ} (hk : k < 2 ^ m) :
    (g k) ^ 2 ≤ (m : ℝ) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
      (g ((j + 1) * 2 ^ r) - g (j * 2 ^ r)) ^ 2 := by
  obtain ⟨S, hS_sub, hS_card, hS_sum⟩ := exists_dyadic_decomp g hg0 m k hk
  rw [hS_sum]
  let d : ℕ × ℕ → ℝ := fun p ↦ g ((p.2 + 1) * 2 ^ p.1) - g (p.2 * 2 ^ p.1)
  calc
    (∑ p ∈ S, d p) ^ 2
      ≤ (S.card : ℝ) * ∑ p ∈ S, (d p) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (S.card : ℝ) * ∑ p ∈ dyadicPairs m, (d p) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg _)
    _ ≤ (m : ℝ) * ∑ p ∈ dyadicPairs m, (d p) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (m : ℝ) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)), (d (r, j)) ^ 2 := by
        rw [sum_dyadicPairs]

end DyadicDecomposition

/-! ### Schmidt's Dyadic Borel–Cantelli Counting Theorems -/

section SchmidtCounting

private lemma dyadic_sum_lintegral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (N : Ω → Measure (Fin d → ℝ))
    (hmeas : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Measurable (fun ω ↦ N ω A))
    {C : ℝ} (hC : 0 ≤ C)
    (hvar : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Bornology.IsBounded A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, ENNReal.ofReal (((N ω A).toReal - (volume A).toReal) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (volume A).toReal))
    {B : ℕ → Set (Fin d → ℝ)}
    (hB_meas : ∀ k, MeasurableSet (B k)) (hB_bdd : ∀ k, Bornology.IsBounded (B k))
    (hB_zero : ∀ k, (0 : Fin d → ℝ) ∉ B k) (hB_mono : Monotone B)
    (hB_vol : ∀ k, volume (B k) = (k : ℝ≥0∞)) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
        ((N ω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal -
          (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal) ^ 2) ∂μ ≤
      ENNReal.ofReal (C * (m : ℝ) * (2 : ℝ) ^ m) := by
  let D : ℕ → ℕ → Set (Fin d → ℝ) := fun r j ↦ B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r)
  let Δ : ℕ → ℕ → Ω → ℝ := fun r j ω ↦ (N ω (D r j)).toReal - (volume (D r j)).toReal
  have hD_meas : ∀ r j, MeasurableSet (D r j) := fun r j ↦ (hB_meas _).diff (hB_meas _)
  have hD_bdd : ∀ r j, Bornology.IsBounded (D r j) := fun r j ↦ (hB_bdd _).subset sdiff_subset
  have hD_sub : ∀ r j, D r j ⊆ {x | x ≠ 0} := fun r j x hx h0 ↦ hB_zero _ (h0 ▸ hx.1)
  have hD_vol : ∀ r j, (volume (D r j)).toReal = (2 : ℝ) ^ r := fun r j ↦ by
    have hle : j * 2 ^ r ≤ (j + 1) * 2 ^ r := Nat.mul_le_mul_right _ (Nat.le_add_right j 1)
    have hfin : volume (B (j * 2 ^ r)) ≠ ⊤ := by rw [hB_vol]; exact ENNReal.natCast_ne_top _
    rw [measure_sdiff (hB_mono hle) (hB_meas _).nullMeasurableSet hfin, hB_vol, hB_vol,
      ENNReal.toReal_sub_of_le (Nat.cast_le.mpr hle) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast; ring
  have hΔ_meas : ∀ r j, Measurable (fun ω ↦ ENNReal.ofReal ((Δ r j ω) ^ 2)) := fun r j ↦
    ENNReal.measurable_ofReal.comp
      ((((hmeas (D r j) (hD_meas r j)).ennreal_toReal).sub measurable_const).pow_const 2)
  have hrewrite :
      (fun ω ↦ ENNReal.ofReal (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
        (Δ r j ω) ^ 2)) =
      (fun ω ↦ ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
        ENNReal.ofReal ((Δ r j ω) ^ 2)) := by
    ext ω
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun r _ ↦ ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)
  rw [hrewrite, lintegral_finsetSum _ (fun r _ ↦ Finset.measurable_sum _ fun j _ ↦ hΔ_meas r j)]
  calc
    ∑ r ∈ Finset.range m,
        ∫⁻ ω, ∑ j ∈ Finset.range (2 ^ (m - r)), ENNReal.ofReal ((Δ r j ω) ^ 2) ∂μ
      = ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
          ∫⁻ ω, ENNReal.ofReal ((Δ r j ω) ^ 2) ∂μ :=
        Finset.sum_congr rfl fun r _ ↦ lintegral_finsetSum _ (fun j _ ↦ hΔ_meas r j)
    _ ≤ ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
          ENNReal.ofReal (C * (volume (D r j)).toReal) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦
          hvar (D r j) (hD_meas r j) (hD_bdd r j) (hD_sub r j)
    _ = ENNReal.ofReal (∑ r ∈ Finset.range m, ∑ _j ∈ Finset.range (2 ^ (m - r)),
          C * (2 : ℝ) ^ r) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hD_vol r j]
    _ = ENNReal.ofReal (C * (m : ℝ) * (2 : ℝ) ^ m) := by
        congr 1
        have hinner : ∀ r ∈ Finset.range m,
            ∑ _j ∈ Finset.range (2 ^ (m - r)), C * (2 : ℝ) ^ r = C * (2 : ℝ) ^ m := by
          intro r hr
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          calc
            (2 : ℝ) ^ (m - r) * (C * (2 : ℝ) ^ r) = C * ((2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r) := by
              ring
            _ = C * (2 : ℝ) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hr).le]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma summable_dyadic_markov_bound {C ε' : ℝ} (hC : 0 ≤ C) (hε' : 0 < ε') :
    (∑' m : ℕ, ENNReal.ofReal
      (2 * C * (2 : ℝ) ^ (2 * ε') * (m : ℝ) ^ 2 * (((2 : ℝ) ^ (2 * ε'))⁻¹) ^ m)) ≠ ⊤ := by
  let q : ℝ := ((2 : ℝ) ^ (2 * ε'))⁻¹
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * ε') := Real.one_lt_rpow (by norm_num) (by linarith)
  have hq_pos : 0 < q := inv_pos.mpr (lt_trans zero_lt_one hpow_gt)
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq_pos]
    exact inv_lt_one_of_one_lt₀ hpow_gt
  have hsum : Summable (fun m : ℕ ↦ 2 * C * (2 : ℝ) ^ (2 * ε') * (m : ℝ) ^ 2 * q ^ m) := by
    simpa [mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).mul_left (2 * C * (2 : ℝ) ^ (2 * ε'))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

private lemma dyadic_markov_event_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C ε' : ℝ} {S : ℕ → Ω → ℝ}
    (hS_meas : ∀ m, Measurable (fun ω ↦ ENNReal.ofReal (S m ω)))
    (hS_int : ∀ m, ∫⁻ ω, ENNReal.ofReal (S m ω) ∂μ ≤ ENNReal.ofReal (C * (m : ℝ) * (2 : ℝ) ^ m))
    (m : ℕ) :
    μ (if m = 0 then ∅ else
        {ω : Ω | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') / (m : ℝ)) ≤
          ENNReal.ofReal (S m ω)}) ≤
      ENNReal.ofReal (2 * C * (2 : ℝ) ^ (2 * ε') * (m : ℝ) ^ 2 *
        (((2 : ℝ) ^ (2 * ε'))⁻¹) ^ m) := by
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    set t : ℝ := ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') / (m : ℝ)
    have ht_pos : 0 < t := by positivity
    have hmarkov : ENNReal.ofReal t * μ {ω : Ω | ENNReal.ofReal t ≤ ENNReal.ofReal (S m ω)} ≤
        ENNReal.ofReal (C * (m : ℝ) * (2 : ℝ) ^ m) :=
      (mul_meas_ge_le_lintegral (hS_meas m) (ENNReal.ofReal t)).trans (hS_int m)
    have hdiv : μ {ω : Ω | ENNReal.ofReal t ≤ ENNReal.ofReal (S m ω)} ≤
        ENNReal.ofReal (C * (m : ℝ) * (2 : ℝ) ^ m) / ENNReal.ofReal t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hmarkov
    refine hdiv.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos ht_pos]
    congr 1
    have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
      ring
    have hrpow_split :
        ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') =
          (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (2 * ε')) ^ (m - 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        mul_comm ((m - 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hq_shift :
        (((2 : ℝ) ^ (2 * ε')) ^ (m - 1))⁻¹ =
          (2 : ℝ) ^ (2 * ε') * (((2 : ℝ) ^ (2 * ε'))⁻¹) ^ m := by
      rw [inv_pow]
      have hne : ((2 : ℝ) ^ (2 * ε')) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
      field_simp [hne]
    dsimp [t]
    rw [div_div_eq_mul_div, hrpow_split, h2m]
    have hne1 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    calc
      C * (m : ℝ) * (2 * (2 : ℝ) ^ (m - 1)) * (m : ℝ) /
          ((2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (2 * ε')) ^ (m - 1))
        = 2 * C * (m : ℝ) ^ 2 * (((2 : ℝ) ^ (2 * ε')) ^ (m - 1))⁻¹ := by field_simp [hne1]
      _ = 2 * C * (2 : ℝ) ^ (2 * ε') * (m : ℝ) ^ 2 * (((2 : ℝ) ^ (2 * ε'))⁻¹) ^ m := by
          rw [hq_shift]; ring

private lemma schmidt_deterministic_bound {d : ℕ} {A : ℝ → Set (Fin d → ℝ)}
    {B : ℕ → Set (Fin d → ℝ)} {N₀ : Set (Fin d → ℝ)}
    (hB_meas : ∀ k, MeasurableSet (B k)) (hB_mono : Monotone B)
    (hB_vol : ∀ k, volume (B k) = (k : ℝ≥0∞))
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop)
    (hsandwich : ∀ T, 0 < T →
      B ⌊(volume (A T)).toReal⌋₊ ⊆ A T ∧ A T ⊆ B (⌊(volume (A T)).toReal⌋₊ + 1) ∪ N₀)
    {ε : ℝ} (hε : 0 < ε) (Nω : Measure (Fin d → ℝ))
    (hN₀ω : Nω N₀ = 0) (hB0ω : Nω (B 0) = 0) (hBfinω : ∀ k : ℕ, Nω (B k) ≠ ⊤)
    {M₀ : ℕ}
    (hbc : ∀ m ≥ M₀, m ≠ 0 →
      (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
        ((Nω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal -
          (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal) ^ 2) <
        ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * (ε / 2)) / (m : ℝ)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
      |(Nω (A T)).toReal - (volume (A T)).toReal| ≤
        (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) := by
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  let M₁ : ℕ := max M₀ 1
  -- Step 1: Bound the discrepancy at integer scales `k ≥ 2 ^ M₁` via dyadic decomposition.
  have hBk_bound : ∀ k : ℕ, 2 ^ M₁ ≤ k →
      |(Nω (B k)).toReal - (k : ℝ)| ≤ (k : ℝ) ^ ((1 / 2 : ℝ) + ε') := by
    intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
    let m : ℕ := Nat.log 2 k + 1
    have hm_ge : M₁ ≤ m := by
      have := Nat.le_log_of_pow_le (by norm_num) hk; omega
    have hm_ne0 : m ≠ 0 := by omega
    have hk_lt : k < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) k
    have h2m_le : 2 ^ (m - 1) ≤ k := by
      have : m - 1 = Nat.log 2 k := by omega
      rw [this]; exact Nat.pow_log_le_self 2 hk_pos.ne'
    have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne0
    have hmS_lt : (m : ℝ) * (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
        ((Nω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal -
          (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal) ^ 2) <
        ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') := by
      have := (lt_div_iff₀ hm_real).mp (hbc m ((le_max_left M₀ 1).trans hm_ge) hm_ne0)
      linarith
    let g : ℕ → ℝ := fun n ↦ (Nω (B n)).toReal - (n : ℝ)
    have hg_diff : ∀ r j, g ((j + 1) * 2 ^ r) - g (j * 2 ^ r) =
        (Nω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal -
          (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal := fun r j ↦ by
      have hsub : B (j * 2 ^ r) ⊆ B ((j + 1) * 2 ^ r) :=
        hB_mono (Nat.mul_le_mul_right _ (Nat.le_add_right j 1))
      have hN : (Nω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal =
          (Nω (B ((j + 1) * 2 ^ r))).toReal - (Nω (B (j * 2 ^ r))).toReal := by
        rw [measure_sdiff hsub (hB_meas _).nullMeasurableSet (hBfinω _),
          ENNReal.toReal_sub_of_le (measure_mono hsub) (hBfinω _)]
      have hV : (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal =
          (((j + 1) * 2 ^ r : ℕ) : ℝ) - ((j * 2 ^ r : ℕ) : ℝ) := by
        rw [measure_sdiff hsub (hB_meas _).nullMeasurableSet
          (by rw [hB_vol]; exact ENNReal.natCast_ne_top _),
          ENNReal.toReal_sub_of_le (measure_mono hsub)
            (by rw [hB_vol]; exact ENNReal.natCast_ne_top _), hB_vol, hB_vol,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      rw [hN, hV]; dsimp [g]; ring
    have hsq_le : (g k) ^ 2 ≤ ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') :=
      ((sq_le_mul_sum_dyadic g (by simp [g, hB0ω]) hk_lt).trans_eq
        (by simp_rw [hg_diff])).trans hmS_lt.le
    have hsq_bound : |g k| ^ 2 ≤ ((k : ℝ) ^ ((1 / 2 : ℝ) + ε')) ^ 2 := by
      rw [sq_abs]
      calc
        (g k) ^ 2 ≤ ((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') := hsq_le
        _ ≤ (k : ℝ) ^ (1 + 2 * ε') :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2m_le) (by positivity)
        _ = ((k : ℝ) ^ ((1 / 2 : ℝ) + ε')) ^ 2 := by
            rw [← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg k)]
            congr 1; ring
    have hrhs_nonneg : 0 ≤ (k : ℝ) ^ ((1 / 2 : ℝ) + ε') := Real.rpow_nonneg (Nat.cast_nonneg k) _
    nlinarith [sq_nonneg (|g k| - (k : ℝ) ^ ((1 / 2 : ℝ) + ε')), abs_nonneg (g k)]
  -- Step 2: Transfer the integer-scale bound to `A T` via sandwiching for large `T`.
  let C₂ : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) + ε') + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  let threshV : ℝ := max ((2 ^ M₁ : ℕ) : ℝ) (C₂ ^ (1 / ε'))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hA_top.eventually_ge_atTop threshV)
  refine ⟨max T₁ 1, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT.le
  set v : ℝ := (volume (A T)).toReal
  set k : ℕ := ⌊v⌋₊
  have hv_ge : threshV ≤ v := hT₁ T ((le_max_left T₁ 1).trans hT.le)
  have hk_ge_pow : 2 ^ M₁ ≤ k := Nat.le_floor ((le_max_left _ _).trans hv_ge)
  have hk_ge1 : 1 ≤ k := (Nat.one_le_pow M₁ 2 (by norm_num)).trans hk_ge_pow
  have hk_le_v : (k : ℝ) ≤ v := Nat.floor_le ENNReal.toReal_nonneg
  have hv_lt_k1 : v < (k : ℝ) + 1 := Nat.lt_floor_add_one v
  have hv_ge1 : (1 : ℝ) ≤ v := (by exact_mod_cast hk_ge1 : (1 : ℝ) ≤ (k : ℝ)).trans hk_le_v
  obtain ⟨hBk_sub, hAT_sub⟩ := hsandwich T hT_pos
  have hAT_le : Nω (A T) ≤ Nω (B (k + 1)) := by
    have h2 : Nω (B (k + 1) ∪ N₀) ≤ Nω (B (k + 1)) + Nω N₀ := measure_union_le _ _
    rw [hN₀ω, add_zero] at h2
    exact (measure_mono hAT_sub).trans h2
  have hN_lo : (Nω (B k)).toReal ≤ (Nω (A T)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (hBfinω (k + 1)) hAT_le) (measure_mono hBk_sub)
  have hN_hi : (Nω (A T)).toReal ≤ (Nω (B (k + 1))).toReal :=
    ENNReal.toReal_mono (hBfinω (k + 1)) hAT_le
  have hbd_k := (abs_le.mp (hBk_bound k hk_ge_pow)).1
  have hbd_k1 := (abs_le.mp (hBk_bound (k + 1) (hk_ge_pow.trans (Nat.le_succ k)))).2
  have hk_pow_le : (k : ℝ) ^ ((1 / 2 : ℝ) + ε') ≤ ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε') :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) (by positivity)
  have habs_le : |(Nω (A T)).toReal - v| ≤ ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε') + 1 := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [abs_le]
    constructor
    · linarith
    · linarith [hbd_k1, hcast]
  have hk1_le_2v : ((k + 1 : ℕ) : ℝ) ≤ 2 * v := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    push_cast; linarith
  have hpow_C₂ : ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε') + 1 ≤ C₂ * v ^ ((1 / 2 : ℝ) + ε') := by
    have h1 : ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε') ≤
        (2 : ℝ) ^ ((1 / 2 : ℝ) + ε') * v ^ ((1 / 2 : ℝ) + ε') := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) hk1_le_2v (by positivity)
    have h2 : (1 : ℝ) ≤ v ^ ((1 / 2 : ℝ) + ε') := Real.one_le_rpow hv_ge1 (by positivity)
    dsimp [C₂]; linarith
  have hC₂_le : C₂ ≤ v ^ ε' := calc
    C₂ = (C₂ ^ (1 / ε')) ^ ε' := by
      rw [← Real.rpow_mul hC₂_pos.le, one_div_mul_cancel hε'.ne', Real.rpow_one]
    _ ≤ v ^ ε' := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hv_ge) hε'.le
  calc
    |(Nω (A T)).toReal - v| ≤ C₂ * v ^ ((1 / 2 : ℝ) + ε') := habs_le.trans hpow_C₂
    _ ≤ v ^ ε' * v ^ ((1 / 2 : ℝ) + ε') :=
        mul_le_mul_of_nonneg_right hC₂_le (Real.rpow_nonneg (by linarith) _)
    _ = v ^ ((1 / 2 : ℝ) + ε) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [ε']; ring

/-- **Schmidt's dyadic Borel–Cantelli counting theorem** (diverging-volume form):
let `N : Ω → Measure (Fin d → ℝ)` (`d ≥ 1`) be a measurable family of Borel measures on `ℝ^d`
whose first moment over `(Ω, μ)` equals Lebesgue volume on measurable subsets of `ℝ^d \ {0}` and
whose second moment satisfies the linear variance bound
`∫⁻ ω, ENNReal.ofReal (((N ω A).toReal - (volume A).toReal) ^ 2) ∂μ ≤`
`ENNReal.ofReal (C * (volume A).toReal)` on bounded measurable subsets of `ℝ^d \ {0}`.
Then for any increasing family `{A_T}_{T > 0}` of bounded Borel subsets of `ℝ^d \ {0}` with
`(volume (A T)).toReal → ∞` and any `ε > 0`, almost every `ω` satisfies
`|(N ω (A T)).toReal - (volume (A T)).toReal| ≤ (volume (A T)).toReal ^ (1 / 2 + ε)`
for all sufficiently large `T`. -/
theorem schmidt_counting_ae_of_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 1 ≤ d)
    (N : Ω → Measure (Fin d → ℝ))
    (hmeas : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Measurable (fun ω ↦ N ω A))
    (hfirst : ∀ A : Set (Fin d → ℝ), MeasurableSet A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, N ω A ∂μ = volume A)
    {C : ℝ} (hC : 0 ≤ C)
    (hvar : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Bornology.IsBounded A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, ENNReal.ofReal (((N ω A).toReal - (volume A).toReal) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (volume A).toReal))
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
      |(N ω (A T)).toReal - (volume (A T)).toReal| ≤
        (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨B, N₀, hB_meas, hB_bdd, hB_zero, hB_mono, hB_vol, hN₀_meas, hN₀_zero, hN₀_vol,
    hsandwich⟩ := exists_volume_interpolated_sequence hd A hA_meas hA_bdd hA_zero hA_mono hA_top
  have hN₀_sub : N₀ ⊆ {x | x ≠ 0} := fun x hx h0 ↦ hN₀_zero (h0 ▸ hx)
  have hB_sub : ∀ k, B k ⊆ {x | x ≠ 0} := fun k x hx h0 ↦ hB_zero k (h0 ▸ hx)
  have hae_N₀ : ∀ᵐ ω ∂μ, N ω N₀ = 0 :=
    (lintegral_eq_zero_iff (hmeas N₀ hN₀_meas)).mp (by rw [hfirst N₀ hN₀_meas hN₀_sub, hN₀_vol])
  have hae_B0 : ∀ᵐ ω ∂μ, N ω (B 0) = 0 :=
    (lintegral_eq_zero_iff (hmeas (B 0) (hB_meas 0))).mp
      (by rw [hfirst (B 0) (hB_meas 0) (hB_sub 0), hB_vol 0]; simp)
  have hae_Bfin : ∀ᵐ ω ∂μ, ∀ k : ℕ, N ω (B k) ≠ ⊤ := by
    rw [ae_all_iff]
    intro k
    have hlt : ∫⁻ ω, N ω (B k) ∂μ ≠ ⊤ := by
      rw [hfirst (B k) (hB_meas k) (hB_sub k), hB_vol k]; exact ENNReal.natCast_ne_top k
    filter_upwards [ae_lt_top (hmeas (B k) (hB_meas k)) hlt] with ω hω using hω.ne
  let S : ℕ → Ω → ℝ := fun m ω ↦
    ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (2 ^ (m - r)),
      ((N ω (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal -
        (volume (B ((j + 1) * 2 ^ r) \ B (j * 2 ^ r))).toReal) ^ 2
  have hS_meas : ∀ m, Measurable (fun ω ↦ ENNReal.ofReal (S m ω)) := fun m ↦
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun r _ ↦
      Finset.measurable_sum _ fun j _ ↦
        (((hmeas _ ((hB_meas _).diff (hB_meas _))).ennreal_toReal).sub
          measurable_const).pow_const 2)
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  let E : ℕ → Set Ω := fun m ↦ if m = 0 then ∅ else
    {ω : Ω | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (1 + 2 * ε') / (m : ℝ)) ≤
      ENNReal.ofReal (S m ω)}
  have htsum_ne_top : (∑' m : ℕ, μ (E m)) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_dyadic_markov_bound hC hε') <|
      tsum_le_tsum fun m ↦ dyadic_markov_event_bound μ hS_meas
        (dyadic_sum_lintegral_bound μ N hmeas hC hvar hB_meas hB_bdd hB_zero hB_mono hB_vol) m
  filter_upwards [hae_N₀, hae_B0, hae_Bfin, ae_eventually_notMem htsum_ne_top]
    with ω hN₀ω hB0ω hBfinω hbcω
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hbcω
  refine schmidt_deterministic_bound hB_meas hB_mono hB_vol hA_top hsandwich hε (N ω)
    hN₀ω hB0ω hBfinω (M₀ := M₀) fun m hm hm0 ↦ ?_
  have hnotE := hM₀ m hm
  simp only [E, hm0, ↓reduceIte, mem_ofPred_eq] at hnotE
  by_contra hge; push Not at hge
  exact hnotE (ENNReal.ofReal_le_ofReal hge)

/-- **Schmidt's dyadic Borel–Cantelli counting theorem** (general form, without assuming diverging
volume): under the same first-moment and linear variance hypotheses as
`PaperLib.MeasureTheory.schmidt_counting_ae_of_tendsto_atTop`, for every increasing family
`{A_T}_{T > 0}` of bounded Borel subsets of `ℝ^d \ {0}` (`d ≥ 1`) and every `ε > 0`, almost every
`ω` admits a positive constant `K > 0` and threshold `T₀ > 0` such that
`|(N ω (A T)).toReal - (volume (A T)).toReal| ≤ K * (volume (A T)).toReal ^ (1 / 2 + ε)`
for all `T > T₀`. -/
theorem schmidt_counting_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 1 ≤ d)
    (N : Ω → Measure (Fin d → ℝ))
    (hmeas : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Measurable (fun ω ↦ N ω A))
    (hfirst : ∀ A : Set (Fin d → ℝ), MeasurableSet A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, N ω A ∂μ = volume A)
    {C : ℝ} (hC : 0 ≤ C)
    (hvar : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Bornology.IsBounded A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, ENNReal.ofReal (((N ω A).toReal - (volume A).toReal) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (volume A).toReal))
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ < T →
      |(N ω (A T)).toReal - (volume (A T)).toReal| ≤
        K * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) := by
  let Ainf : Set (Fin d → ℝ) := ⋃ n : ℕ, A ((n : ℝ) + 1)
  have hAinf_meas : MeasurableSet Ainf := MeasurableSet.iUnion fun n ↦ hA_meas _ (by positivity)
  have hAinf_sub : Ainf ⊆ {x | x ≠ 0} := fun x hx h0 ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hA_zero _ (by positivity) (h0 ▸ hn)
  have hAT_sub_Ainf : ∀ T > 0, A T ⊆ Ainf := fun T hT ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt T
    exact (hA_mono hT (by linarith)).trans (subset_iUnion (fun k : ℕ ↦ A ((k : ℝ) + 1)) n)
  have hvol_tendsto : Tendsto (fun n : ℕ ↦ volume (A ((n : ℝ) + 1))) atTop (𝓝 (volume Ainf)) :=
    tendsto_measure_iUnion_atTop fun m n hmn ↦
      hA_mono (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  -- Case 1: Diverging limiting volume `volume Ainf = ⊤`.
  by_cases htop : volume Ainf = ⊤
  · have hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      rw [htop] at hvol_tendsto
      obtain ⟨n, hn⟩ := (hvol_tendsto.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)).exists
      refine ⟨(n : ℝ) + 1, fun T hT ↦ ?_⟩
      have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
      have hle := ENNReal.toReal_mono (hA_bdd T hT_pos).measure_lt_top.ne
        (hn.le.trans (measure_mono (hA_mono (by positivity) hT)))
      rw [ENNReal.toReal_ofReal (le_max_right M 0)] at hle
      exact (le_max_left M 0).trans hle
    filter_upwards [schmidt_counting_ae_of_tendsto_atTop μ hd N hmeas hfirst hC hvar
      A hA_meas hA_bdd hA_zero hA_mono hA_top hε] with ω ⟨T₀, hT₀, hbound⟩
    exact ⟨1, zero_lt_one, T₀, hT₀, fun T hT ↦ by simpa using hbound T hT⟩
  · -- Case 2: Null limiting volume `volume Ainf = 0`.
    by_cases hzero : volume Ainf = 0
    · have hae_zero : ∀ᵐ ω ∂μ, N ω Ainf = 0 :=
        (lintegral_eq_zero_iff (hmeas Ainf hAinf_meas)).mp
          (by rw [hfirst Ainf hAinf_meas hAinf_sub, hzero])
      filter_upwards [hae_zero] with ω hω
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun T hT ↦ ?_⟩
      have hT_pos : 0 < T := zero_lt_one.trans hT
      have hNT : N ω (A T) = 0 := measure_mono_null (hAT_sub_Ainf T hT_pos) hω
      have hVT : volume (A T) = 0 := measure_mono_null (hAT_sub_Ainf T hT_pos) hzero
      rw [hNT, hVT]
      simp [Real.rpow_nonneg]
    · -- Case 3: Positive finite limiting volume `0 < volume Ainf < ⊤`.
      have hae_fin : ∀ᵐ ω ∂μ, N ω Ainf < ⊤ :=
        ae_lt_top (hmeas Ainf hAinf_meas) (by rw [hfirst Ainf hAinf_meas hAinf_sub]; exact htop)
      set M : ℝ := (volume Ainf).toReal
      have hM_pos : 0 < M := ENNReal.toReal_pos hzero htop
      have hlt : ENNReal.ofReal (M / 2) < volume Ainf := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (half_lt_self hM_pos)
      obtain ⟨n, hn⟩ := (hvol_tendsto.eventually (Ioi_mem_nhds hlt)).exists
      filter_upwards [hae_fin] with ω hω
      let p : ℝ := (M / 2) ^ ((1 / 2 : ℝ) + ε)
      have hp_pos : 0 < p := Real.rpow_pos_of_pos (half_pos hM_pos) _
      let K : ℝ := ((N ω Ainf).toReal + M) / p + 1
      have hK_pos : 0 < K := by
        have : 0 ≤ ((N ω Ainf).toReal + M) / p := by positivity
        dsimp [K]; linarith
      refine ⟨K, hK_pos, (n : ℝ) + 1, by positivity, fun T hT ↦ ?_⟩
      have hT_pos : 0 < T := lt_trans (by positivity) hT
      have hN_le : (N ω (A T)).toReal ≤ (N ω Ainf).toReal :=
        ENNReal.toReal_mono hω.ne (measure_mono (hAT_sub_Ainf T hT_pos))
      have hV_le : (volume (A T)).toReal ≤ M :=
        ENNReal.toReal_mono htop (measure_mono (hAT_sub_Ainf T hT_pos))
      have hV_ge : M / 2 ≤ (volume (A T)).toReal := by
        have h2 := ENNReal.toReal_mono (hA_bdd T hT_pos).measure_lt_top.ne
          (hn.le.trans (measure_mono (hA_mono (by positivity) hT.le)))
        rwa [ENNReal.toReal_ofReal (half_pos hM_pos).le] at h2
      have habs : |(N ω (A T)).toReal - (volume (A T)).toReal| ≤ (N ω Ainf).toReal + M := by
        calc
          |(N ω (A T)).toReal - (volume (A T)).toReal|
            ≤ |(N ω (A T)).toReal| + |(volume (A T)).toReal| := abs_sub _ _
          _ = (N ω (A T)).toReal + (volume (A T)).toReal := by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ (N ω Ainf).toReal + M := add_le_add hN_le hV_le
      calc
        |(N ω (A T)).toReal - (volume (A T)).toReal| ≤ (N ω Ainf).toReal + M := habs
        _ ≤ K * p := by
            dsimp [K]; rw [add_mul, div_mul_cancel₀ _ hp_pos.ne', one_mul]; linarith
        _ ≤ K * (volume (A T)).toReal ^ ((1 / 2 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (half_pos hM_pos).le hV_ge (by positivity)) hK_pos.le

/-- Strong law of large numbers corollary of Schmidt's counting theorem: under the hypotheses of
`PaperLib.MeasureTheory.schmidt_counting_ae_of_tendsto_atTop`, the counting ratio
`(N ω (A T)).toReal / (volume (A T)).toReal` converges to `1` as `T → ∞` for `μ`-almost every
`ω`. -/
theorem schmidt_counting_tendsto_one_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (hd : 1 ≤ d)
    (N : Ω → Measure (Fin d → ℝ))
    (hmeas : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Measurable (fun ω ↦ N ω A))
    (hfirst : ∀ A : Set (Fin d → ℝ), MeasurableSet A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, N ω A ∂μ = volume A)
    {C : ℝ} (hC : 0 ≤ C)
    (hvar : ∀ A : Set (Fin d → ℝ), MeasurableSet A → Bornology.IsBounded A → A ⊆ {x | x ≠ 0} →
      ∫⁻ ω, ENNReal.ofReal (((N ω A).toReal - (volume A).toReal) ^ 2) ∂μ ≤
        ENNReal.ofReal (C * (volume A).toReal))
    (A : ℝ → Set (Fin d → ℝ))
    (hA_meas : ∀ T, 0 < T → MeasurableSet (A T))
    (hA_bdd : ∀ T, 0 < T → Bornology.IsBounded (A T))
    (hA_zero : ∀ T, 0 < T → (0 : Fin d → ℝ) ∉ A T)
    (hA_mono : ∀ ⦃S T⦄, 0 < S → S ≤ T → A S ⊆ A T)
    (hA_top : Tendsto (fun T ↦ (volume (A T)).toReal) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto (fun T ↦ (N ω (A T)).toReal / (volume (A T)).toReal) atTop (𝓝 1) := by
  filter_upwards [schmidt_counting_ae_of_tendsto_atTop μ hd N hmeas hfirst hC hvar
    A hA_meas hA_bdd hA_zero hA_mono hA_top (ε := 1 / 4) (by norm_num)] with ω ⟨T₀, _, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hA_top)
  filter_upwards [eventually_gt_atTop T₀, hA_top.eventually_gt_atTop 0] with T hT hVpos
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
  have hrew : (N ω (A T)).toReal / (volume (A T)).toReal - 1 =
      ((N ω (A T)).toReal - (volume (A T)).toReal) / (volume (A T)).toReal := by
    field_simp [hVpos.ne']
  rw [hrew, abs_div, abs_of_pos hVpos]
  calc
    |(N ω (A T)).toReal - (volume (A T)).toReal| / (volume (A T)).toReal
      ≤ (volume (A T)).toReal ^ ((1 / 2 : ℝ) + 1 / 4) / (volume (A T)).toReal :=
        div_le_div_of_nonneg_right (hbound T hT) hVpos.le
    _ = (volume (A T)).toReal ^ (-(1 / 4 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (volume (A T)).toReal]
        rw [← Real.rpow_sub hVpos]; congr 1; norm_num

end SchmidtCounting

end PaperLib.MeasureTheory
