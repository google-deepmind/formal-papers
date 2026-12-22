/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.AnisotropicDyadic
public import PaperLib.MeasureTheory.Geometric.ParabolicHausdorff.Comparison
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Parabolic Frostman's Lemma for Compact, Analytic, and Borel Sets

Proves the parabolic Frostman lemma for `MeasureTheory.parabolicHausdorffMeasure` and
`MeasureTheory.parabolicHausdorffDim` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`:
every analytic (hence every Borel) set `E` with `0 < parabolicHausdorffMeasure d α β E` or
`ENNReal.ofReal β < parabolicHausdorffDim d α E` supports a Borel probability measure `μ`
(`IsProbabilityMeasure μ`, `μ Eᶜ = 0`) satisfying the anisotropic cylinder decay estimate
$$\mu\bigl([t, t + c] \times \prod_{j=1}^d [x_j, x_j + c^{1/\alpha}]\bigr)
  \le C\, c^{\beta / \max(\alpha, 1)}
  \qquad (c \in (0, 1],\; t \in \mathbb{R},\; x \in \mathbb{R}^d).$$

## Main declarations

* `MeasureTheory.exists_isCompact_subset_parabolicHausdorffMeasure_pos_of_analyticSet`: compact
  subset extraction preserving positive $\alpha$-parabolic Hausdorff measure for analytic sets.
* `MeasureTheory.exists_parabolicFrostmanMeasure_of_isCompact`: parabolic Frostman lemma for
  compact sets.
* `MeasureTheory.exists_parabolicFrostmanMeasure_of_analyticSet`,
  `MeasureTheory.exists_parabolicFrostmanMeasure_of_dim_lt`,
  `MeasureTheory.exists_parabolicFrostmanMeasure_of_measurableSet`,
  `MeasureTheory.exists_parabolicFrostmanMeasure_of_le_one`,
  `MeasureTheory.exists_parabolicFrostmanMeasure_of_one_le`: parabolic Frostman probability measures
  for analytic and Borel sets with unified and piecewise exponents.
* `MeasureTheory.exists_parabolicFrostmanMeasure_unitSegment_witness`,
  `MeasureTheory.not_exists_parabolicFrostmanMeasure_singleton_witness`: positive and negative
  sharpness witnesses.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

section ParabolicFrostmanInternal

private noncomputable def pfSchedA (α : ℝ) (k : ℕ) : ℕ :=
  if α ≤ 1 then k else Nat.floor (α * (k : ℝ))

private noncomputable def pfSchedB (α : ℝ) (k : ℕ) : ℕ :=
  if α ≤ 1 then Nat.floor ((k : ℝ) / α) else k

private noncomputable def pfWeight (β : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * β))

private lemma pfSchedA_zero (α : ℝ) : pfSchedA α 0 = 0 := by
  dsimp [pfSchedA]; split_ifs <;> simp

private lemma pfSchedB_zero (α : ℝ) : pfSchedB α 0 = 0 := by
  dsimp [pfSchedB]; split_ifs <;> simp

private lemma monotone_pfSchedA {α : ℝ} (hα : 0 < α) : Monotone (pfSchedA α) := by
  intro m n hmn; dsimp [pfSchedA]; split_ifs
  · exact hmn
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hα.le)

private lemma monotone_pfSchedB {α : ℝ} (hα : 0 < α) : Monotone (pfSchedB α) := by
  intro m n hmn; dsimp [pfSchedB]; split_ifs
  · exact Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hα.le)
  · exact hmn

private lemma pfWeight_lt_top (β : ℝ) (k : ℕ) : pfWeight β k < ⊤ :=
  ENNReal.ofReal_lt_top

private lemma two_zpow_neg_eq_rpow (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [← Real.rpow_intCast]; norm_cast

private lemma two_zpow_neg_le_one (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

private lemma two_rpow_neg_eq_two_mul_neg_succ (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
  rw [← Real.rpow_intCast]
  calc (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (1 + ((-(k + 1 : ℤ) : ℤ) : ℝ)) := by
        congr 1; push_cast; ring
    _ = 2 * (2 : ℝ) ^ (((-(k + 1 : ℤ) : ℤ) : ℝ)) := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]

private lemma exists_dyadic_shell_Ioc {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) < s ∧ s ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) atTop (𝓝 0) := by
    have hinv : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) =
        fun m : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ m := by
      ext m; rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_neg, zpow_one,
        inv_pow, mul_comm]
    rw [hinv]
    simpa using (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) < s := (htend.eventually (gt_mem_nhds hs0)).exists
  classical
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases hk : k with
  | zero => simpa using hs1
  | succ m =>
    have hm : ¬ (2 : ℝ) ^ (-(m + 1 : ℤ)) < s :=
      Nat.find_min hex (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hk.symm)
    exact_mod_cast le_of_not_gt hm

private lemma pfWeight_le_of_shell_bound {d : ℕ} {α β : ℝ} (hβ : 0 ≤ β)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c s : ℝ} (hc0 : 0 < c) {k : ℕ}
    (hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < s)
    (hs_diam : s ≤ Metric.diam (alphaParabolicCylinder d α t c x))
    (hs_rpow : s = c ^ (1 / max α 1)) :
    pfWeight β k ≤ ENNReal.ofReal ((2 : ℝ) ^ β * c ^ (β / max α 1)) ∧
    pfWeight β k ≤ ENNReal.ofReal ((2 : ℝ) ^ β) *
      Metric.ediam (alphaParabolicCylinder d α t c x) ^ β := by
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 * s := by
    rw [two_rpow_neg_eq_two_mul_neg_succ]; linarith
  have hs0 : 0 ≤ s := by
    rw [hs_rpow]; exact Real.rpow_nonneg hc0.le _
  have hpow1 : (2 : ℝ) ^ (-(k : ℝ) * β) ≤ (2 : ℝ) ^ β * c ^ (β / max α 1) := by
    calc (2 : ℝ) ^ (-(k : ℝ) * β) = ((2 : ℝ) ^ (-(k : ℝ))) ^ β :=
          Real.rpow_mul zero_le_two _ _
      _ ≤ (2 * s) ^ β := Real.rpow_le_rpow (by positivity) h2k hβ
      _ = (2 : ℝ) ^ β * s ^ β := Real.mul_rpow zero_le_two hs0
      _ = (2 : ℝ) ^ β * c ^ (β / max α 1) := by
          rw [hs_rpow, ← Real.rpow_mul hc0.le, one_div_mul_eq_div]
  have hpow2 : (2 : ℝ) ^ (-(k : ℝ) * β) ≤
      (2 : ℝ) ^ β * Metric.diam (alphaParabolicCylinder d α t c x) ^ β := by
    calc (2 : ℝ) ^ (-(k : ℝ) * β) = ((2 : ℝ) ^ (-(k : ℝ))) ^ β :=
          Real.rpow_mul zero_le_two _ _
      _ ≤ (2 * Metric.diam (alphaParabolicCylinder d α t c x)) ^ β :=
          Real.rpow_le_rpow (by positivity) (h2k.trans (by linarith)) hβ
      _ = (2 : ℝ) ^ β * Metric.diam (alphaParabolicCylinder d α t c x) ^ β :=
          Real.mul_rpow zero_le_two Metric.diam_nonneg
  refine ⟨ENNReal.ofReal_le_ofReal hpow1, (ENNReal.ofReal_le_ofReal hpow2).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hβ, Metric.diam,
    ENNReal.ofReal_toReal (isCompact_alphaParabolicCylinder d α t c x).isBounded.ediam_ne_top]

private lemma exists_pfLevel_for_cylinder {d : ℕ} [NeZero d] {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ∈ Ioc 0 1) :
    ∃ k : ℕ, c ≤ (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) ∧
      c ^ (1 / α) ≤ (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) ∧
      pfWeight β k ≤ ENNReal.ofReal ((2 : ℝ) ^ β * c ^ (β / max α 1)) ∧
      pfWeight β k ≤ ENNReal.ofReal ((2 : ℝ) ^ β) *
        Metric.ediam (alphaParabolicCylinder d α t c x) ^ β := by
  rcases le_or_gt α 1 with hα1 | hα1
  · obtain ⟨k, hlo, hhi⟩ := exists_dyadic_shell_Ioc hc.1 hc.2
    have hbounds := pfWeight_le_of_shell_bound hβ t x hc.1 hlo
      (le_diam_alphaParabolicCylinder d α t hc.1.le x) (by simp [max_eq_right hα1])
    refine ⟨k, ?_, ?_, hbounds.1, hbounds.2⟩
    · simpa [pfSchedA, hα1] using hhi
    · have h1 : c ^ (1 / α) ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ (1 / α) :=
        Real.rpow_le_rpow hc.1.le hhi (one_div_nonneg.2 hα.le)
      have h2 : ((2 : ℝ) ^ (-(k : ℤ))) ^ (1 / α) = (2 : ℝ) ^ (-((k : ℝ) / α)) := by
        rw [two_zpow_neg_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have h3 : (2 : ℝ) ^ (-((k : ℝ) / α)) ≤ (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) := by
        rw [two_zpow_neg_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        simp only [pfSchedB, hα1, ↓reduceIte]
        exact neg_le_neg (Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hα.le))
      exact h1.trans (h2 ▸ h3)
  · let s : ℝ := c ^ (1 / α)
    have hs : s ∈ Ioc 0 1 :=
      ⟨Real.rpow_pos_of_pos hc.1 _, Real.rpow_le_one hc.1.le hc.2 (by positivity)⟩
    obtain ⟨k, hlo, hhi⟩ := exists_dyadic_shell_Ioc hs.1 hs.2
    have hnot : ¬ α ≤ 1 := not_le.mpr hα1
    have hbounds := pfWeight_le_of_shell_bound hβ t x hc.1 hlo
      (rpow_le_diam_alphaParabolicCylinder (d := d) (α := α) t hc.1.le x)
      (by simp [s, max_eq_left hα1.le])
    refine ⟨k, ?_, ?_, hbounds.1, hbounds.2⟩
    · have hc_eq : c = s ^ α := by
        dsimp [s]; rw [← Real.rpow_mul hc.1.le, one_div_mul_cancel hα.ne', Real.rpow_one]
      have h1 : s ^ α ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ α := Real.rpow_le_rpow hs.1.le hhi hα.le
      have h2 : ((2 : ℝ) ^ (-(k : ℤ))) ^ α = (2 : ℝ) ^ (-(α * (k : ℝ))) := by
        rw [two_zpow_neg_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
      have h3 : (2 : ℝ) ^ (-(α * (k : ℝ))) ≤ (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) := by
        rw [two_zpow_neg_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        simp only [pfSchedA, hnot, ↓reduceIte]
        exact neg_le_neg (Nat.floor_le (mul_nonneg hα.le (Nat.cast_nonneg k)))
      exact (hc_eq ▸ h1).trans (h2 ▸ h3)
    · dsimp only [s] at hhi; simpa [pfSchedB, hnot] using hhi

private lemma anisoDyadicBox_subset_cylinders {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (Q : AnisoDyadicBox d (pfSchedA α) (pfSchedB α)) :
    ∃ (κ : Type) (_ : Fintype κ) (P : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      Fintype.card κ ≤ max 2 (2 ^ d) ∧
      Q.toSet ⊆ ⋃ m, P m ∧
      (∀ m, IsAlphaParabolicCylinder d α (P m)) ∧
      (∀ m, Metric.ediam (P m) ^ β ≤ ENNReal.ofReal (√(1 + d) ^ β) * pfWeight β Q.level) := by
  let k := Q.level
  rcases le_or_gt α 1 with hα1 | hα1
  · let c : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have hc : c ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, two_zpow_neg_le_one k⟩
    have hside : (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) ≤ 2 * c ^ (1 / α) := by
      have hfloor : (k : ℝ) / α < (pfSchedB α k : ℝ) + 1 := by
        simpa [pfSchedB, hα1] using Nat.lt_floor_add_one ((k : ℝ) / α)
      have hc_eq : c ^ (1 / α) = (2 : ℝ) ^ (-((k : ℝ) / α)) := by
        dsimp [c]; rw [two_zpow_neg_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [hc_eq, two_zpow_neg_eq_rpow]
      calc (2 : ℝ) ^ (-(pfSchedB α k : ℝ))
          ≤ (2 : ℝ) ^ (1 - (k : ℝ) / α) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 * (2 : ℝ) ^ (-((k : ℝ) / α)) := by
            rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one]
    let t₀ : ℝ := (Q.tCoord : ℝ) * c
    let x₀ (m : Fin d → Bool) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
      (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) + if m j then c ^ (1 / α) else 0
    let P (m : Fin d → Bool) := alphaParabolicCylinder d α t₀ c (x₀ m)
    refine ⟨Fin d → Bool, inferInstance, P, ?_, fun p hp ↦ ?_,
      fun m ↦ isAlphaParabolicCylinder_alphaParabolicCylinder hc (x₀ m), fun m ↦ ?_⟩
    · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact le_max_right _ _
    · rw [AnisoDyadicBox.mem_toSet_iff] at hp
      have hchoose : ∀ j : Fin d, ∃ b : Bool, p.snd j ∈ Icc ((x₀ (fun _ ↦ b)) j)
          ((x₀ (fun _ ↦ b)) j + c ^ (1 / α)) := fun j ↦ by
        have hj := hp.2 j
        have hlo : (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) ≤ p.snd j := hj.1
        have hhi : p.snd j ≤ (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) +
            (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) := by
          have := hj.2.le
          have hadd : ((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) =
              (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) +
                (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) := by ring
          linarith
        by_cases hmid : p.snd j ≤ (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) +
            c ^ (1 / α)
        · refine ⟨false, ?_⟩
          simp only [x₀, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ⟨hlo, hmid⟩
        · refine ⟨true, ?_⟩
          have hmid' : (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) + c ^ (1 / α) ≤
              p.snd j := le_of_not_ge hmid
          have hhi' : p.snd j ≤ (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(pfSchedB α k : ℤ)) +
              c ^ (1 / α) + c ^ (1 / α) := by linarith
          simp only [x₀, ↓reduceIte]
          exact ⟨hmid', hhi'⟩
      choose b hb using hchoose
      refine mem_iUnion.mpr ⟨b, mem_alphaParabolicCylinder_iff.mpr ⟨?_, fun j ↦ hb j⟩⟩
      have hp1 : p.fst ∈ Ico ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
          (((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by
        simpa [pfSchedA, hα1, k] using hp.1
      have hp1' : (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ p.fst ∧
          p.fst ≤ ((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := ⟨hp1.1, hp1.2.le⟩
      have hadd : ((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
          (Q.tCoord : ℝ) * c + c := by dsimp [c]; ring
      change t₀ ≤ p.fst ∧ p.fst ≤ t₀ + c
      exact ⟨hp1'.1, by linarith [hp1'.2, hadd]⟩
    · have hdiam : Metric.diam (P m) ≤ √(1 + d) * c :=
        diam_alphaParabolicCylinder_le_of_le_one hα hα1 t₀ hc (x₀ m)
      have hpow : Metric.diam (P m) ^ β ≤ √(1 + d) ^ β * (2 : ℝ) ^ (-(k : ℝ) * β) := by
        calc Metric.diam (P m) ^ β ≤ (√(1 + d) * c) ^ β :=
              Real.rpow_le_rpow Metric.diam_nonneg hdiam hβ
          _ = √(1 + d) ^ β * c ^ β := Real.mul_rpow (Real.sqrt_nonneg _) hc.1.le
          _ = √(1 + d) ^ β * (2 : ℝ) ^ (-(k : ℝ) * β) := by
              congr 1; dsimp [c]; rw [two_zpow_neg_eq_rpow, ← Real.rpow_mul zero_le_two]
      have hcomp := (isCompact_alphaParabolicCylinder d α t₀ c (x₀ m)).isBounded.ediam_ne_top
      rw [← ENNReal.ofReal_toReal hcomp, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ]
      exact (ENNReal.ofReal_le_ofReal hpow).trans_eq
        (by rw [ENNReal.ofReal_mul (by positivity), pfWeight])
  · have hnot : ¬ α ≤ 1 := not_le.mpr hα1
    let c : ℝ := (2 : ℝ) ^ (-(α * (k : ℝ)))
    have hc : c ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr (mul_nonneg hα.le (Nat.cast_nonneg k)))⟩
    have hc_rpow : c ^ (1 / α) = (2 : ℝ) ^ (-(k : ℤ)) := by
      dsimp [c]; rw [two_zpow_neg_eq_rpow, ← Real.rpow_mul zero_le_two]
      congr 1; field_simp [hα.ne']
    have hside : (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) ≤ 2 * c := by
      have hfloor : α * (k : ℝ) < (pfSchedA α k : ℝ) + 1 := by
        simpa [pfSchedA, hnot] using Nat.lt_floor_add_one (α * (k : ℝ))
      rw [two_zpow_neg_eq_rpow]
      calc (2 : ℝ) ^ (-(pfSchedA α k : ℝ))
          ≤ (2 : ℝ) ^ (1 - α * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 * c := by dsimp [c]; rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one]
    let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
      (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
    let t₀ (m : Bool) : ℝ :=
      (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + if m then c else 0
    let P (m : Bool) := alphaParabolicCylinder d α (t₀ m) c x₀
    refine ⟨Bool, inferInstance, P, ?_, fun p hp ↦ ?_,
      fun m ↦ isAlphaParabolicCylinder_alphaParabolicCylinder hc x₀, fun m ↦ ?_⟩
    · simp only [Fintype.card_bool]; exact le_max_left _ _
    · rw [AnisoDyadicBox.mem_toSet_iff] at hp
      have hlo : (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) ≤ p.fst := hp.1.1
      have hhi : p.fst ≤ (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) +
          (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) := by
        have := hp.1.2.le
        have hadd : ((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) =
            (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) +
              (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) := by ring
        linarith
      have hx : ∀ j : Fin d, p.snd j ∈ Icc (x₀ j) (x₀ j + c ^ (1 / α)) := fun j ↦ by
        have hxj : p.snd j ∈ Ico ((Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
            (((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by
          simpa [pfSchedB, hnot, k] using hp.2 j
        have hadd : ((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
            x₀ j + c ^ (1 / α) := by dsimp [x₀]; rw [hc_rpow]; ring
        exact ⟨hxj.1, by linarith [hxj.2, hadd]⟩
      by_cases hmid : p.fst ≤ (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + c
      · refine mem_iUnion.mpr ⟨false, mem_alphaParabolicCylinder_iff.mpr ⟨?_, hx⟩⟩
        simp only [t₀, Bool.false_eq_true, ↓reduceIte, add_zero]
        change (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) ≤ p.fst ∧
          p.fst ≤ (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + c
        exact ⟨hlo, hmid⟩
      · have hmid' : (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + c ≤ p.fst :=
          le_of_not_ge hmid
        refine mem_iUnion.mpr ⟨true, mem_alphaParabolicCylinder_iff.mpr ⟨?_, hx⟩⟩
        simp only [t₀, ↓reduceIte]
        change (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + c ≤ p.fst ∧
          p.fst ≤ (Q.tCoord : ℝ) * (2 : ℝ) ^ (-(pfSchedA α k : ℤ)) + c + c
        exact ⟨hmid', by linarith⟩
    · have hdiam : Metric.diam (P m) ≤ √(1 + d) * (2 : ℝ) ^ (-(k : ℝ)) := by
        have h1 := diam_alphaParabolicCylinder_le_of_one_le hα1.le (t₀ m) hc x₀
        rwa [hc_rpow, two_zpow_neg_eq_rpow] at h1
      have hpow : Metric.diam (P m) ^ β ≤ √(1 + d) ^ β * (2 : ℝ) ^ (-(k : ℝ) * β) := by
        calc Metric.diam (P m) ^ β ≤ (√(1 + d) * (2 : ℝ) ^ (-(k : ℝ))) ^ β :=
              Real.rpow_le_rpow Metric.diam_nonneg hdiam hβ
          _ = √(1 + d) ^ β * ((2 : ℝ) ^ (-(k : ℝ))) ^ β :=
              Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
          _ = √(1 + d) ^ β * (2 : ℝ) ^ (-(k : ℝ) * β) := by
              rw [← Real.rpow_mul zero_le_two]
      have hcomp := (isCompact_alphaParabolicCylinder d α (t₀ m) c x₀).isBounded.ediam_ne_top
      rw [← ENNReal.ofReal_toReal hcomp, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ]
      exact (ENNReal.ofReal_le_ofReal hpow).trans_eq
        (by rw [ENNReal.ofReal_mul (by positivity), pfWeight])

private lemma parabolicHausdorffContent_le_anisoDyadicContent {d : ℕ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffContent d α β S ≤
      (max 2 (2 ^ d) : ℕ) * ENNReal.ofReal (√(1 + d) ^ β) *
        anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β) S := by
  classical
  let Kconst : ℝ≥0∞ := (max 2 (2 ^ d) : ℕ) * ENNReal.ofReal (√(1 + d) ^ β)
  have hK_ne_zero : Kconst ≠ 0 := by positivity
  have hK_ne_top : Kconst ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [anisoDyadicContent_def, ENNReal.mul_iInf_of_ne hK_ne_zero hK_ne_top]
  refine le_iInf fun 𝒰 ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hK_ne_zero hK_ne_top]
  refine le_iInf fun h𝒰cov ↦ ?_
  have hpiece : ∀ Q : 𝒰, ∃ (κ : Type) (_ : Fintype κ)
      (P : κ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      Fintype.card κ ≤ max 2 (2 ^ d) ∧
      Q.val.toSet ⊆ ⋃ m, P m ∧
      (∀ m, IsAlphaParabolicCylinder d α (P m)) ∧
      (∀ m, Metric.ediam (P m) ^ β ≤ ENNReal.ofReal (√(1 + d) ^ β) * pfWeight β Q.val.level) :=
    fun Q ↦ anisoDyadicBox_subset_cylinders hα hβ Q.val
  choose κ hfin P hcard hQcov hQcyl hQpow using hpiece
  let ι := Σ Q : 𝒰, κ Q
  have : Countable ι := inferInstance; have : Encodable ι := Encodable.ofCountable ι
  let R : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ (Encodable.decode₂ ι n).elim ∅ (fun q : ι ↦ P q.1 q.2)
  have hRcov : S ⊆ ⋃ n, R n := h𝒰cov.trans <| iUnion₂_subset fun Q hQ _ hp ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hQcov ⟨Q, hQ⟩ hp)
    exact mem_iUnion.mpr ⟨Encodable.encode (⟨⟨Q, hQ⟩, m⟩ : ι),
      by simpa [R, Encodable.decode₂_encode] using hm⟩
  have hRcyl : ∀ n, (R n).Nonempty → IsAlphaParabolicCylinder d α (R n) := fun n hn ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [R, h] at hn
    | some q => simpa [R, h] using hQcyl q.1 q.2
  rw [parabolicHausdorffContent_def]
  refine (iInf₂_le R hRcov).trans ((iInf_le _ hRcyl).trans ?_)
  rw [tsum_decode₂_ediam_rpow β (fun q : ι ↦ P q.1 q.2), tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun Q ↦ ?_
  rw [tsum_fintype]
  calc ∑ m : κ Q, ⨆ _ : (P Q m).Nonempty, Metric.ediam (P Q m) ^ β
      ≤ ∑ _m : κ Q, ENNReal.ofReal (√(1 + d) ^ β) * pfWeight β Q.val.level :=
        Finset.sum_le_sum fun m _ ↦ iSup_le fun _ ↦ hQpow Q m
    _ = (Fintype.card (κ Q) : ℝ≥0∞) * (ENNReal.ofReal (√(1 + d) ^ β) * pfWeight β Q.val.level) := by
        simp
    _ ≤ Kconst * pfWeight β Q.val.level := by
        dsimp only [Kconst]; rw [← mul_assoc]; gcongr; exact_mod_cast hcard Q

private def pfOpenBox {d : ℕ} (t₀ t₁ : ℝ) (x₀ x₁ : Fin d → ℝ) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | p.fst ∈ Ioo t₀ t₁ ∧ ∀ j : Fin d, p.snd j ∈ Ioo (x₀ j) (x₁ j)}

private lemma isOpen_pfOpenBox {d : ℕ} (t₀ t₁ : ℝ) (x₀ x₁ : Fin d → ℝ) :
    IsOpen (pfOpenBox t₀ t₁ x₀ x₁) := by
  rw [show pfOpenBox t₀ t₁ x₀ x₁ = (WithLp.fst ⁻¹' Ioo t₀ t₁) ∩
      ⋂ j : Fin d, (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ p.snd j) ⁻¹'
        Ioo (x₀ j) (x₁ j) from by ext p; simp [pfOpenBox]]
  exact (isOpen_Ioo.preimage (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin d)))).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage ((EuclideanSpace.proj j).continuous.comp
      (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin d)))))

private lemma pfCoord_inter_Ioo_bounds {M : ℕ} {u v s : ℝ} (hs : 0 < s) (huv : v - u < 2 * s)
    {c : Fin M} (h : (Ioo u v ∩ Ico ((c : ℝ) * s) (((c : ℕ) + 1 : ℝ) * s)).Nonempty) :
    ⌊u / s⌋ ≤ (c : ℤ) ∧ (c : ℤ) ≤ ⌊u / s⌋ + 2 := by
  obtain ⟨y, hyIoo, hyIco⟩ := h
  have h1 : (⌊u / s⌋ : ℝ) < (c : ℝ) + 1 :=
    (Int.floor_le _).trans_lt ((div_lt_iff₀ hs).mpr (hyIoo.1.trans hyIco.2))
  have h2 : (c : ℝ) < v / s := (lt_div_iff₀ hs).mpr (hyIco.1.trans_lt hyIoo.2)
  have hsplit : v / s = u / s + (v - u) / s := by ring
  have hdiv : (v - u) / s < 2 := (div_lt_iff₀ hs).mpr (by linarith)
  have hfl2 : u / s < (⌊u / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (⌊u / s⌋ : ℤ) < (c : ℤ) + 1 := by
    exact_mod_cast (by simpa using h1 : ((⌊u / s⌋ : ℤ) : ℝ) < (((c : ℤ) + 1 : ℤ) : ℝ))
  have hhi : (c : ℤ) < ⌊u / s⌋ + 3 := by
    have hhiR : (c : ℝ) < (⌊u / s⌋ : ℝ) + 3 := by linarith
    exact_mod_cast (by simpa using hhiR : ((c : ℤ) : ℝ) < ((⌊u / s⌋ + 3 : ℤ) : ℝ))
  exact ⟨by omega, by omega⟩

private lemma anisoDyadicContent_pfOpenBox_le {d : ℕ} (a b : ℕ → ℕ) (w : ℕ → ℝ≥0∞) (k : ℕ)
    {t₀ t₁ : ℝ} {x₀ x₁ : Fin d → ℝ}
    (ht : t₁ - t₀ < 2 * (2 : ℝ) ^ (-(a k : ℤ)))
    (hx : ∀ j : Fin d, x₁ j - x₀ j < 2 * (2 : ℝ) ^ (-(b k : ℤ))) :
    anisoDyadicContent d a b w (anisoHalfOpenUnitCube d ∩ pfOpenBox t₀ t₁ x₀ x₁) ≤
      (3 : ℝ≥0∞) ^ (1 + d) * w k := by
  classical
  let ℱ : Finset (Fin (2 ^ a k) × (Fin d → Fin (2 ^ b k))) :=
    Finset.univ.filter fun c ↦
      (pfOpenBox t₀ t₁ x₀ x₁ ∩ (⟨k, c.1, c.2⟩ : AnisoDyadicBox d a b).toSet).Nonempty
  let 𝒰box : Finset (AnisoDyadicBox d a b) := ℱ.image fun c ↦ ⟨k, c.1, c.2⟩
  have hcov : anisoHalfOpenUnitCube d ∩ pfOpenBox t₀ t₁ x₀ x₁ ⊆
      ⋃ Q ∈ (𝒰box : Set (AnisoDyadicBox d a b)), Q.toSet := by
    intro p ⟨hpU, hpG⟩
    let Q₀ := AnisoDyadicBox.ofPoint a b k hpU
    have hpQ₀ := AnisoDyadicBox.mem_ofPoint (a := a) (b := b) k hpU
    refine mem_iUnion₂.mpr ⟨⟨k, Q₀.tCoord, Q₀.xCoord⟩, ?_, hpQ₀⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(Q₀.tCoord, Q₀.xCoord),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hpG, hpQ₀⟩⟩, rfl⟩)
  have hcard : ℱ.card ≤ 3 ^ (1 + d) := by
    let lt := ⌊t₀ / (2 : ℝ) ^ (-(a k : ℤ))⌋
    let lx := fun j : Fin d ↦ ⌊x₀ j / (2 : ℝ) ^ (-(b k : ℤ))⌋
    let box := Finset.Icc lt (lt + 2) ×ˢ Fintype.piFinset fun j ↦ Finset.Icc (lx j) (lx j + 2)
    let emb : Fin (2 ^ a k) × (Fin d → Fin (2 ^ b k)) → ℤ × (Fin d → ℤ) :=
      fun c ↦ ((c.1 : ℤ), fun j ↦ (c.2 j : ℤ))
    have hinj : Set.InjOn emb ℱ := fun c₁ _ c₂ _ hEq ↦ Prod.ext
      (Fin.ext (Nat.cast_injective (Int.ofNat.inj (congrArg Prod.fst hEq))))
      (funext fun j ↦ Fin.ext (Nat.cast_injective (Int.ofNat.inj
        (congrArg (fun p : ℤ × (Fin d → ℤ) ↦ p.2 j) hEq))))
    have hmaps : ∀ c ∈ ℱ, emb c ∈ box := fun c hc ↦ by
      obtain ⟨p, hpG, hpC⟩ := (Finset.mem_filter.mp hc).2
      rw [AnisoDyadicBox.mem_toSet_iff] at hpC
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
        Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_⟩
      · exact pfCoord_inter_Ioo_bounds (by positivity) ht ⟨p.fst, hpG.1, hpC.1⟩
      · exact pfCoord_inter_Ioo_bounds (by positivity) (hx j) ⟨p.snd j, hpG.2 j, hpC.2 j⟩
    calc ℱ.card ≤ box.card := Finset.card_le_card_of_injOn emb hmaps hinj
      _ = (Finset.Icc lt (lt + 2)).card *
            ∏ j : Fin d, (Finset.Icc (lx j) (lx j + 2)).card := by
          rw [Finset.card_product, Fintype.card_piFinset]
      _ = 3 * 3 ^ d := by
          have h3 : ∀ a : ℤ, (Finset.Icc a (a + 2)).card = 3 := fun a ↦ by rw [Int.card_Icc]; omega
          simp [h3]
      _ = 3 ^ (1 + d) := by rw [pow_add, pow_one]
  refine (iInf₂_le (𝒰box : Set (AnisoDyadicBox d a b)) hcov).trans ?_
  rw [tsum_fintype]
  have hsum_le : ∑ Q : 𝒰box, w (Q : AnisoDyadicBox d a b).level ≤ (ℱ.card : ℝ≥0∞) * w k := by
    calc ∑ Q : 𝒰box, w (Q : AnisoDyadicBox d a b).level
        = ∑ _Q : 𝒰box, w k := Finset.sum_congr rfl fun Q _ ↦ by
            obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp Q.property; rw [← hEq]
      _ = (𝒰box.card : ℝ≥0∞) * w k := by simp
      _ ≤ (ℱ.card : ℝ≥0∞) * w k := by gcongr; exact Finset.card_image_le
  have hcard' : (ℱ.card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ (1 + d) := by exact_mod_cast hcard
  exact hsum_le.trans (mul_le_mul_left hcard' (w k))

private lemma anisoDyadicContent_inter_iUnion_pfOpenBox_le {d : ℕ} (a b : ℕ → ℕ)
    (w : ℕ → ℝ≥0∞) {ι : Type*} (s : Finset ι)
    (V : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (B : ι → ℝ≥0∞)
    (hV : ∀ j ∈ s, anisoDyadicContent d a b w (anisoHalfOpenUnitCube d ∩ V j) ≤ B j) :
    anisoDyadicContent d a b w (anisoHalfOpenUnitCube d ∩ ⋃ j ∈ s, V j) ≤ ∑ j ∈ s, B j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.sum_insert hu]
    have hsplit : anisoHalfOpenUnitCube d ∩ ⋃ j ∈ insert u s, V j =
        (anisoHalfOpenUnitCube d ∩ V u) ∪ (anisoHalfOpenUnitCube d ∩ ⋃ j ∈ s, V j) := by
      ext p; simp [and_or_left]
    rw [hsplit]
    exact (anisoDyadicContent_union_le _ _).trans (add_le_add
      (hV u (Finset.mem_insert_self u s)) (ih fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)))

private lemma exists_prefixSet_subset_open_of_compact_spacetime {d : ℕ}
    {f : (ℕ → ℕ) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.val)
    {V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hV : IsOpen V)
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b k i} ⊆ V := by
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by ext σ; simp [Cset, Pi.le_def]
    rw [hpi]; exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  have hcyl : ∀ σ ∈ Cset, ∃ m : ℕ, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → f τ ∈ V := by
    intro σ hσ
    have hopen := (isOpen_iff_mem_nhds.mp (hV.preimage hf_cont)) σ (hK (mem_image_of_mem f hσ))
    rw [nhds_pi, Filter.mem_pi'] at hopen
    obtain ⟨I, U, hU, hIU⟩ := hopen
    refine ⟨I.sup (· + 1), fun τ hτ ↦ hIU fun i hi ↦ ?_⟩
    have him : i < I.sup (· + 1) := by have := Finset.le_sup (f := (· + 1)) hi; omega
    rw [hτ i him]; exact mem_of_mem_nhds (hU i)
  choose mσ hmσ using fun σ : Cset ↦ hcyl σ.val σ.property
  let cyl : Cset → Set (ℕ → ℕ) := fun σ ↦ {τ : ℕ → ℕ | ∀ i < mσ σ, τ i = σ.val i}
  have hcyl_open : ∀ σ : Cset, IsOpen (cyl σ) := fun σ ↦ by
    have heq : cyl σ = ⋂ i ∈ Finset.range (mσ σ), (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ.val i} := by
      ext τ; simp [cyl]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {σ.val i}).preimage (continuous_apply i)
  obtain ⟨Fσ, hCFσ⟩ := hC_comp.elim_finite_subcover cyl hcyl_open
    (fun σ hσ ↦ mem_iUnion.mpr ⟨⟨σ, hσ⟩, fun _ _ ↦ rfl⟩)
  refine ⟨Fσ.sup mσ, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  let τ : ℕ → ℕ := fun i ↦ if i < Fσ.sup mσ then σ i else 0
  have hτC : τ ∈ Cset := fun i ↦ by
    dsimp only [τ]; split_ifs with hi
    · have h1 := hσ ⟨i, hi⟩; rwa [hb _ ⟨i, hi⟩] at h1
    · exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀F, hτcyl⟩ := mem_iUnion₂.mp (hCFσ hτC)
  refine hmσ σ₀ σ fun i hi ↦ ?_
  have hik : i < Fσ.sup mσ := lt_of_lt_of_le hi (Finset.le_sup hσ₀F)
  simpa [τ, hik] using hτcyl i hi

private lemma exists_finset_open_cover_of_parabolicMeasure_zero {d : ℕ} [NeZero d] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hK_comp : IsCompact K) (hPK0 : parabolicHausdorffMeasure d α β K = 0)
    {δ : ℝ≥0∞} (hδ_pos : 0 < δ) :
    ∃ (J : Finset ℕ) (V : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      (∀ j, IsOpen (V j)) ∧ K ⊆ (⋃ j ∈ J, V j) ∧
      anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β)
        (anisoHalfOpenUnitCube d ∩ ⋃ j ∈ J, V j) < δ := by
  let C : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (1 + d) * ENNReal.ofReal ((2 : ℝ) ^ β)
  have hC_pos : 0 < C := by positivity
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
  let η : ℝ≥0∞ := δ / C
  have hη_pos : 0 < η := ENNReal.div_pos hδ_pos.ne' hC_top
  have hH_lt : parabolicHausdorffPreMeasure d α β 1 K < η := by
    have hle : parabolicHausdorffPreMeasure d α β 1 K ≤ parabolicHausdorffMeasure d α β K :=
      le_iSup₂ (f := fun r (_ : 0 < r) ↦ parabolicHausdorffPreMeasure d α β r K) 1 zero_lt_one
    rw [hPK0] at hle; exact hle.trans_lt hη_pos
  simp only [parabolicHausdorffPreMeasure_def, iInf_lt_iff] at hH_lt
  obtain ⟨P, hcov, hcyl, _, hsum⟩ := hH_lt
  have hopen_pick : ∀ j : ℕ, ∃ (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      IsOpen V ∧ P j ⊆ V ∧
      anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β)
        (anisoHalfOpenUnitCube d ∩ V) ≤
          C * (⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) := fun j ↦ by
    by_cases hj : (P j).Nonempty
    · obtain ⟨t, c, x, hc, hPj⟩ := isAlphaParabolicCylinder_iff.mp (hcyl j hj)
      obtain ⟨k, _, _, _, hwk⟩ := exists_pfLevel_for_cylinder (d := d) hα hβ.le t x hc
      let st : ℝ := (2 : ℝ) ^ (-(pfSchedA α k : ℤ))
      let sx : ℝ := (2 : ℝ) ^ (-(pfSchedB α k : ℤ))
      let V := pfOpenBox (t - st / 4) (t + c + st / 4) (fun i ↦ x i - sx / 4)
        (fun i ↦ x i + c ^ (1 / α) + sx / 4)
      have hst : 0 < st := by positivity
      have hsx : 0 < sx := by positivity
      refine ⟨V, isOpen_pfOpenBox _ _ _ _, ?_, ?_⟩
      · intro p hp
        rw [hPj, mem_alphaParabolicCylinder_iff] at hp
        have hp1 : t ≤ p.fst ∧ p.fst ≤ t + c := hp.1
        have hp2 : ∀ j, x j ≤ p.snd j ∧ p.snd j ≤ x j + c ^ (1 / α) := hp.2
        dsimp only [V, pfOpenBox, mem_ofPred_eq, mem_Ioo]
        exact ⟨⟨by linarith [hp1.1, hst], by linarith [hp1.2, hst]⟩,
          fun i ↦ ⟨by linarith [(hp2 i).1, hsx], by linarith [(hp2 i).2, hsx]⟩⟩
      · have hle := anisoDyadicContent_pfOpenBox_le (pfSchedA α) (pfSchedB α) (pfWeight β) k
          (t₀ := t - st / 4) (t₁ := t + c + st / 4) (x₀ := fun i ↦ x i - sx / 4)
          (x₁ := fun i ↦ x i + c ^ (1 / α) + sx / 4)
          (by linarith [hst]) (fun _ ↦ by linarith [hsx])
        refine hle.trans ?_
        rw [iSup_pos hj, hPj, mul_assoc]
        exact mul_le_mul_right hwk ((3 : ℝ≥0∞) ^ (1 + d))
    · refine ⟨∅, isOpen_empty, by simp [not_nonempty_iff_eq_empty.mp hj], by simp⟩
  choose V hV_open hPV hV_bound using hopen_pick
  obtain ⟨J, hKJ⟩ := hK_comp.elim_finite_subcover V hV_open (hcov.trans (iUnion_mono hPV))
  refine ⟨J, V, hV_open, hKJ, ?_⟩
  have hle1 : anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β)
      (anisoHalfOpenUnitCube d ∩ ⋃ j ∈ J, V j) ≤
      ∑ j ∈ J, C * (⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) :=
    anisoDyadicContent_inter_iUnion_pfOpenBox_le _ _ _ J V _ (fun j _ ↦ hV_bound j)
  calc anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β)
        (anisoHalfOpenUnitCube d ∩ ⋃ j ∈ J, V j)
      ≤ ∑ j ∈ J, C * (⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) := hle1
    _ = C * ∑ j ∈ J, (⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * ∑' j, (⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ β) :=
        mul_le_mul_right (sum_le_tsum J) C
    _ < C * η := ENNReal.mul_lt_mul_right hC_pos.ne' hC_top hsum
    _ ≤ δ := ENNReal.mul_div_le

private lemma exists_isCompact_subset_parabolicMeasure_pos_unitCube {d : ℕ} [NeZero d]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE_an : AnalyticSet E)
    (hE_sub : E ⊆ anisoHalfOpenUnitCube d)
    (hpos : 0 < anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β) E) :
    ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      IsCompact K ∧ K ⊆ E ∧ 0 < parabolicHausdorffMeasure d α β K := by
  have hE_ne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp at hpos
    · exact hne
  obtain ⟨γ, tγ, hγ_pol, g, hg_cont, hg_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hE_an
  let _ : TopologicalSpace γ := tγ
  have _ : PolishSpace γ := hγ_pol
  have _ : Nonempty γ := by
    obtain ⟨y, hy⟩ := hE_ne; rw [← hg_range] at hy; obtain ⟨b, _⟩ := hy; exact ⟨b⟩
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
  let f : (ℕ → ℕ) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := g ∘ p
  have hf_cont : Continuous f := hg_cont.comp hp_cont
  have hf_range : range f = E := by rw [range_comp, hp_surj.range_eq, image_univ, hg_range]
  let w := pfWeight β
  have hw0 : w 0 < ⊤ := pfWeight_lt_top β 0
  obtain ⟨c, hc0, hc_lt⟩ :
      ∃ c : ℝ≥0∞, 0 < c ∧ c < anisoDyadicContent d (pfSchedA α) (pfSchedB α) w E := by
    have hE_le : anisoDyadicContent d (pfSchedA α) (pfSchedB α) w E ≤ w 0 :=
      anisoDyadicContent_le_of_subset (pfSchedA_zero α) (pfSchedB_zero α) w hE_sub
    refine ⟨anisoDyadicContent d (pfSchedA α) (pfSchedB α) w E / 2,
      ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top,
      ENNReal.half_lt_self hpos.ne' (hE_le.trans_lt hw0).ne⟩
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.val ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < anisoDyadicContent d (pfSchedA α) (pfSchedB α) w (f '' prefixSet k b) →
      ∃ m : ℕ, c < anisoDyadicContent d (pfSchedA α) (pfSchedB α) w
        (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}) := fun k b hb ↦ by
    let Am : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun m ↦
      f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun _ _ hm ↦ image_mono fun _ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hsub_u : ∀ m, Am m ⊆ anisoHalfOpenUnitCube d := fun _ _ ⟨σ, _, hfx⟩ ↦
      hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y; dsimp only [Am, prefixSet]; simp only [mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨_, σ, ⟨h1, _⟩, hfx⟩ ↦ ⟨σ, h1, hfx⟩,
        fun ⟨σ, h1, hfx⟩ ↦ ⟨σ k, σ, ⟨h1, le_rfl⟩, hfx⟩⟩
    have hsup : c < ⨆ m, anisoDyadicContent d (pfSchedA α) (pfSchedB α) w (Am m) := by
      rw [← anisoDyadicContent_iUnion_of_monotone (pfSchedA_zero α) (pfSchedB_zero α)
        (monotone_pfSchedA hα) (monotone_pfSchedB hα) hw0 hmono hsub_u, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦
    {b : Fin k → ℕ // c < anisoDyadicContent d (pfSchedA α) (pfSchedB α) w (f '' prefixSet k b)}
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = E := by rw [← hf_range]; ext y; simp [prefixSet]
    rwa [heq]⟩
  let nextB : ∀ k, P k → P (k + 1) := fun k pk ↦
    ⟨Fin.snoc pk.val (Classical.choose (hstep k pk.val pk.property)), by
      have hm := Classical.choose_spec (hstep k pk.val pk.property)
      have heq : prefixSet (k +
          1) (Fin.snoc pk.val (Classical.choose (hstep k pk.val pk.property))) =
          {σ : ℕ → ℕ | (∀ i : Fin k, σ i.val ≤ pk.val i) ∧
            σ k ≤ Classical.choose (hstep k pk.val pk.property)} := by
        ext σ; simp only [prefixSet, mem_ofPred_eq]; constructor
        · intro h; refine ⟨fun i ↦ ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using h i.castSucc
          · simpa [Fin.snoc_last] using h (Fin.last k)
        · rintro ⟨h1, h2⟩ j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [Fin.snoc_last] using h2
          · simpa [Fin.snoc_castSucc] using h1 i
      rwa [heq]⟩
  let B : ∀ k : ℕ, P k := fun k ↦ Nat.rec hB0 nextB k
  have hB_le : ∀ (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) (i : Fin k₁),
      (B k₂).val ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = (B k₁).val i := fun k₁ k₂ h ↦ by
    induction h with
    | refl => intro _; rfl
    | @step m hm ih =>
      intro i
      have hcompat : (B (m + 1)).val (Fin.castSucc ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
          (B m).val ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by
        rw [show (B (m + 1)).val =
          Fin.snoc (B m).val (Classical.choose (hstep m (B m).val (B m).property)) from rfl]
        exact Fin.snoc_castSucc _ _ _
      exact hcompat.trans (ih i)
  let bound : ℕ → ℕ := fun i ↦ (B (i + 1)).val (Fin.last i)
  have hB_eq_bound : ∀ (k : ℕ) (i : Fin k), (B k).val i = bound i.val := fun k i ↦ by
    have h1 := hB_le (i.val + 1) k i.isLt (Fin.last i.val)
    rwa [show (⟨(Fin.last i.val : ℕ), lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin k) = i from
      Fin.ext rfl] at h1
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by ext σ; simp [Cset, Pi.le_def]
    rw [hpi]; exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  let K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub_E : K ⊆ E := hf_range ▸ image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub_E, ?_⟩
  by_contra hK0
  push Not at hK0
  have hPK0 : parabolicHausdorffMeasure d α β K = 0 := le_bot_iff.mp hK0
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain ⟨p₀, hp₀⟩ : K.Nonempty := Set.Nonempty.image f ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩
    have h1 : (1 : ℝ≥0∞) ≤ parabolicHausdorffContent d α 0 K := by
      rw [parabolicHausdorffContent_def]
      refine le_iInf₂ fun P' hcov' ↦ le_iInf fun _ ↦ ?_
      obtain ⟨k', hk'⟩ := mem_iUnion.mp (hcov' hp₀)
      calc (1 : ℝ≥0∞) = ⨆ _ : (P' k').Nonempty, Metric.ediam (P' k') ^ (0 : ℝ) := by
            simp [show (P' k').Nonempty from ⟨p₀, hk'⟩]
        _ ≤ ∑' j, ⨆ _ : (P' j).Nonempty, Metric.ediam (P' j) ^ (0 : ℝ) :=
            le_tsum (fun j ↦ ⨆ _ : (P' j).Nonempty, Metric.ediam (P' j) ^ (0 : ℝ)) k'
    exact not_lt_of_ge (h1.trans ((parabolicHausdorffContent_le_measure d α 0 K).trans_eq hPK0))
      zero_lt_one
  · obtain ⟨J, V, hV_open, hKJ, hsum_J⟩ :=
      exists_finset_open_cover_of_parabolicMeasure_zero hα hβ_pos hK_comp hPK0 hc0
    obtain ⟨k, hpref_sub_V⟩ :=
      exists_prefixSet_subset_open_of_compact_spacetime hf_cont hB_eq_bound
        (isOpen_biUnion fun j _ ↦ hV_open j) hKJ
    have hpref_sub_u : f '' prefixSet k (B k).val ⊆ anisoHalfOpenUnitCube d :=
      fun _ ⟨σ, _, hfx⟩ ↦ hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
    exact lt_irrefl c ((B k).property.trans
      ((anisoDyadicContent_mono (subset_inter hpref_sub_u hpref_sub_V)).trans_lt hsum_J))

private noncomputable def pfShiftVec {d : ℕ} (z : ℤ × (Fin d → ℤ)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 ((z.1 : ℝ), WithLp.toLp 2 fun j : Fin d ↦ (z.2 j : ℝ))

private noncomputable def pfAffine {d : ℕ} (α r : ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (r ^ α * p.fst + t₀, r • p.snd + x₀)

private lemma continuous_pfAffine {d : ℕ} (α r : ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (pfAffine α r t₀ x₀) :=
  (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).comp
    (((continuous_const.mul (WithLp.continuous_fst 2 ℝ _)).add continuous_const).prodMk
      (((WithLp.continuous_snd 2 ℝ _).const_smul r).add continuous_const))

private lemma preimage_pfAffine_cylinder {d : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t c : ℝ) (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    pfAffine α r t₀ x₀ ⁻¹' alphaParabolicCylinder d α t c x =
      alphaParabolicCylinder d α (r ^ (-α) * (t - t₀)) (r ^ (-α) * c)
        (r⁻¹ • (x - x₀)) := by
  have h1 : r ^ α * r ^ (-α) = 1 := by
    rw [Real.rpow_neg hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr α).ne']
  have hrpow : (r ^ (-α) * c) ^ (1 / α) = r⁻¹ * c ^ (1 / α) := by
    rw [Real.mul_rpow (by positivity) hc, ← Real.rpow_mul hr.le, neg_mul,
      mul_one_div_cancel hα.ne', Real.rpow_neg_one]
  have hr_neg_nn : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr.le (-α)
  have hr_pos_nn : 0 ≤ r ^ α := Real.rpow_nonneg hr.le α
  ext p
  simp only [mem_preimage, mem_alphaParabolicCylinder_iff, pfAffine, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mem_Icc]
  rw [hrpow]
  have htime : r ^ α * p.fst + t₀ ∈ Icc t (t + c) ↔
      p.fst ∈ Icc (r ^ (-α) * (t - t₀)) (r ^ (-α) * (t - t₀) + r ^ (-α) * c) := by
    constructor <;> rintro ⟨ha, hb⟩
    · refine ⟨?_, ?_⟩
      · calc r ^ (-α) * (t - t₀) ≤ r ^ (-α) * (r ^ α * p.fst) :=
              mul_le_mul_of_nonneg_left (by linarith) hr_neg_nn
          _ = p.fst := by rw [← mul_assoc, mul_comm (r ^ (-α)), h1, one_mul]
      · calc p.fst = r ^ (-α) * (r ^ α * p.fst) := by
              rw [← mul_assoc, mul_comm (r ^ (-α)), h1, one_mul]
          _ ≤ r ^ (-α) * (t + c - t₀) := mul_le_mul_of_nonneg_left (by linarith) hr_neg_nn
          _ = r ^ (-α) * (t - t₀) + r ^ (-α) * c := by ring
    · refine ⟨?_, ?_⟩
      · calc t = r ^ α * (r ^ (-α) * (t - t₀)) + t₀ := by rw [← mul_assoc, h1, one_mul]; ring
          _ ≤ r ^ α * p.fst + t₀ := by linarith [mul_le_mul_of_nonneg_left ha hr_pos_nn]
      · calc r ^ α * p.fst + t₀ ≤ r ^ α * (r ^ (-α) * (t - t₀) + r ^ (-α) * c) + t₀ := by
              linarith [mul_le_mul_of_nonneg_left hb hr_pos_nn]
          _ = t + c := by rw [mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h1, one_mul]; ring
  have hspace : ∀ j : Fin d, r * p.snd j + x₀ j ∈ Icc (x j) (x j + c ^ (1 / α)) ↔
      p.snd j ∈ Icc (r⁻¹ * (x j - x₀ j)) (r⁻¹ * (x j - x₀ j) + r⁻¹ * c ^ (1 / α)) := fun j ↦ by
    constructor <;> rintro ⟨ha, hb⟩
    · refine ⟨?_, ?_⟩
      · calc r⁻¹ * (x j - x₀ j) ≤ r⁻¹ * (r * p.snd j) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)
          _ = p.snd j := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      · calc p.snd j = r⁻¹ * (r * p.snd j) := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
          _ ≤ r⁻¹ * (x j + c ^ (1 / α) - x₀ j) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)
          _ = r⁻¹ * (x j - x₀ j) + r⁻¹ * c ^ (1 / α) := by ring
    · refine ⟨?_, ?_⟩
      · calc x j = r * (r⁻¹ * (x j - x₀ j)) + x₀ j := by
              rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]; ring
          _ ≤ r * p.snd j + x₀ j := by linarith [mul_le_mul_of_nonneg_left ha hr.le]
      · calc r * p.snd j + x₀ j ≤ r * (r⁻¹ * (x j - x₀ j) + r⁻¹ * c ^ (1 / α)) + x₀ j := by
              linarith [mul_le_mul_of_nonneg_left hb hr.le]
          _ = x j + c ^ (1 / α) := by
              rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, ← mul_assoc,
                mul_inv_cancel₀ hr.ne', one_mul]; ring
  exact ⟨fun ⟨ht, hx⟩ ↦ ⟨htime.mp ht, fun j ↦ (hspace j).mp (hx j)⟩,
    fun ⟨ht, hx⟩ ↦ ⟨htime.mpr ht, fun j ↦ (hspace j).mpr (hx j)⟩⟩

private lemma parabolicHausdorffMeasure_translate {d : ℕ} (α β : ℝ)
    (v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    parabolicHausdorffMeasure d α β ((fun p ↦ p + v) '' S) = parabolicHausdorffMeasure d α β S := by
  have hdir : ∀ (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) (A : Set _),
      parabolicHausdorffMeasure d α β ((fun p ↦ p + u) '' A) ≤
        parabolicHausdorffMeasure d α β A := fun u A ↦ by
    have hiso : Isometry (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ p + u) :=
      Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]
    rw [parabolicHausdorffMeasure_def, parabolicHausdorffMeasure_def]
    refine iSup₂_le fun δ hδ ↦ le_trans ?_
      (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure d α β δ A) δ hδ)
    rw [parabolicHausdorffPreMeasure_def, parabolicHausdorffPreMeasure_def]
    refine le_iInf₂ fun P hcov ↦ le_iInf fun hcyl ↦ le_iInf fun hdiam ↦ ?_
    let P' : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun k ↦ (fun p ↦ p + u) '' P k
    have hcov' : (fun p ↦ p + u) '' A ⊆ ⋃ k, P' k := by
      rintro _ ⟨a, ha, rfl⟩; obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ha)
      exact mem_iUnion.mpr ⟨k, a, hk, rfl⟩
    have hcyl' : ∀ k, (P' k).Nonempty → IsAlphaParabolicCylinder d α (P' k) := fun k hne ↦ by
      obtain ⟨_, a, haP, rfl⟩ := hne
      obtain ⟨t, c, x, hc, hPk⟩ := isAlphaParabolicCylinder_iff.mp (hcyl k ⟨a, haP⟩)
      refine ⟨t + u.fst, c, x + u.snd, hc, ?_⟩
      ext q; simp only [P', hPk, mem_image, mem_alphaParabolicCylinder_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp1 : t ≤ p.fst ∧ p.fst ≤ t + c := hp.1
        have hp2 : ∀ j, x j ≤ p.snd j ∧ p.snd j ≤ x j + c ^ (1 / α) := hp.2
        refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
        · change t + u.fst ≤ p.fst + u.fst; linarith [hp1.1]
        · change p.fst + u.fst ≤ t + u.fst + c; linarith [hp1.2]
        · change x j + u.snd j ≤ p.snd j + u.snd j; linarith [(hp2 j).1]
        · change p.snd j + u.snd j ≤ x j + u.snd j + c ^ (1 / α); linarith [(hp2 j).2]
      · rintro ⟨hq1, hq2⟩
        have hq1' : t + u.fst ≤ q.fst ∧ q.fst ≤ t + u.fst + c := hq1
        have hq2' : ∀ j, x j + u.snd j ≤ q.snd j ∧ q.snd j ≤ x j + u.snd j + c ^ (1 / α) := hq2
        refine ⟨q - u, ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩, sub_add_cancel q u⟩
        · change t ≤ q.fst - u.fst; linarith [hq1'.1]
        · change q.fst - u.fst ≤ t + c; linarith [hq1'.2]
        · change x j ≤ q.snd j - u.snd j; linarith [(hq2' j).1]
        · change q.snd j - u.snd j ≤ x j + c ^ (1 / α); linarith [(hq2' j).2]
    have hdiam' : ∀ k, Metric.ediam (P' k) ≤ ENNReal.ofReal δ := fun k ↦
      (hiso.ediam_image (P k)).le.trans (hdiam k)
    apply (iInf₂_le P' hcov').trans
    apply (iInf₂_le hcyl' hdiam').trans_eq
    refine tsum_congr fun k ↦ ?_
    have hne_iff : (P' k).Nonempty ↔ (P k).Nonempty := image_nonempty
    by_cases hne : (P k).Nonempty
    · rw [iSup_pos (hne_iff.mpr hne), iSup_pos hne, hiso.ediam_image]
    · simp [hne, mt hne_iff.mp hne]
  refine le_antisymm (hdir v S) ?_
  have hin : (fun p ↦ p + (-v)) '' ((fun p ↦ p + v) '' S) = S := by ext p; simp [add_assoc]
  calc parabolicHausdorffMeasure d α β S
      = parabolicHausdorffMeasure d α β ((fun p ↦ p + (-v)) '' ((fun p ↦ p + v) '' S)) := by
        rw [hin]
    _ ≤ parabolicHausdorffMeasure d α β ((fun p ↦ p + v) '' S) := hdir (-v) _

private lemma parabolicHausdorffMeasure_eq_zero_of_hausdorffMeasure_zero_zero {α β : ℝ}
    (_hα : 0 < α) (hβ : 0 < β)
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0)))} (hH0 : μH[β] A = 0) :
    parabolicHausdorffMeasure 0 α β A = 0 := by
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  obtain ⟨ε₀, hε₀, hε₀_le⟩ : ∃ ε₀ > 0, ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  let δ' : ℝ := min (1 / 2) (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by positivity)
  have h2δ'_le1 : 2 * δ' ≤ 1 := by linarith [min_le_left (1 / 2) (δ / 2)]
  have h2δ'_le_δ : 2 * δ' ≤ δ := by linarith [min_le_right (1 / 2) (δ / 2)]
  have hH_lt : μH[β] A < ENNReal.ofReal (ε₀ / (2 * (2 : ℝ) ^ β)) :=
    hH0.symm ▸ ENNReal.ofReal_pos.2 (div_pos hε₀ (by positivity))
  rw [Measure.hausdorffMeasure_apply] at hH_lt
  have hlt' := hH_lt.trans_le' (le_iSup₂ (ENNReal.ofReal δ') (ENNReal.ofReal_pos.2 hδ'_pos))
  simp only [iInf_lt_iff] at hlt'
  obtain ⟨T, hTcov, hTdiam, hTsum⟩ := hlt'
  let η : ℕ → ℝ := fun k ↦ min (2 * δ') ((ε₀ / ((2 : ℝ) ^ (k + 2))) ^ (1 / β))
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    lt_min (by linarith) (Real.rpow_pos_of_pos (div_pos hε₀ (by positivity)) _)
  have hη_pow : ∀ k, ENNReal.ofReal (η k) ^ β ≤ ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) :=
    fun k ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (hη_pos k).le hβ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (η k) ^ β ≤ ((ε₀ / (2 : ℝ) ^ (k + 2)) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow (hη_pos k).le (min_le_right _ _) hβ.le
        _ = ε₀ / (2 : ℝ) ^ (k + 2) := by
            rw [← Real.rpow_mul (div_nonneg hε₀.le (by positivity)),
              one_div_mul_cancel hβ.ne', Real.rpow_one]
  classical
  let P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) := fun k ↦
    if hk : (T k).Nonempty then
      alphaParabolicCylinder 0 α (hk.some.fst - max (2 * Metric.diam (T k)) (η k) / 2)
        (max (2 * Metric.diam (T k)) (η k)) 0
    else ∅
  have hc_mem : ∀ k (hk : (T k).Nonempty),
      max (2 * Metric.diam (T k)) (η k) ∈ Ioc 0 1 := fun k _ ↦ by
    have h2 : 2 * Metric.diam (T k) ≤ 2 * δ' :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ'_pos.le (hTdiam k)) zero_le_two
    exact ⟨(hη_pos k).trans_le (le_max_right _ _),
      (max_le h2 (min_le_left _ _)).trans h2δ'_le1⟩
  refine ⟨ℕ, inferInstance, P, fun q hq ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (hTcov hq)
    have hne : (T k).Nonempty := ⟨q, hk⟩
    refine mem_iUnion.mpr ⟨k, ?_⟩
    simp only [P, hne, ↓reduceDIte, mem_alphaParabolicCylinder_iff]
    set c := max (2 * Metric.diam (T k)) (η k)
    have htop : Metric.ediam (T k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTdiam k)
    have hdist : dist q.fst hne.some.fst ≤ c / 2 := by
      have hd1 : dist q hne.some ≤ Metric.diam (T k) :=
        Metric.dist_le_diam_of_mem' htop hk hne.some_mem
      have hd2 : dist q.fst hne.some.fst ≤ dist q hne.some := by
        rw [WithLp.prod_dist_eq_of_L2]
        exact (Real.sqrt_sq (@dist_nonneg ℝ _ q.fst hne.some.fst)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      exact hd2.trans (hd1.trans (by linarith [le_max_left (2 * Metric.diam (T k)) (η k)]))
    rw [Real.dist_eq, abs_le] at hdist
    have hc_pos : 0 < c := (hc_mem k hne).1
    refine ⟨⟨?_, ?_⟩, fun j ↦ j.elim0⟩
    · change hne.some.fst - c / 2 ≤ q.fst; linarith [hdist.1, hc_pos]
    · change q.fst ≤ hne.some.fst - c / 2 + c; linarith [hdist.2, hc_pos]
  · dsimp only [P] at hk ⊢; split_ifs at hk with hne
    · simp only [hne, ↓reduceDIte]
      exact isAlphaParabolicCylinder_alphaParabolicCylinder (hc_mem k hne) 0
    · simp at hk
  · dsimp only [P]; split_ifs with hne
    · rw [ediam_alphaParabolicCylinder 0 α _ (hc_mem k hne).1.le 0]
      simp only [Nat.cast_zero, zero_mul, add_zero, Real.sqrt_sq (hc_mem k hne).1.le]
      exact ENNReal.ofReal_le_ofReal ((max_le
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ'_pos.le (hTdiam k))
          zero_le_two) (min_le_left _ _)).trans h2δ'_le_δ)
    · simp
  · have hterm : ∀ k, (⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β) ≤
        ENNReal.ofReal ((2 : ℝ) ^ β) * (⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) +
          ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) := fun k ↦ by
      dsimp only [P]; split_ifs with hne
      · refine iSup_le fun _ ↦ ?_
        rw [ediam_alphaParabolicCylinder 0 α _ (hc_mem k hne).1.le 0]
        simp only [Nat.cast_zero, zero_mul, add_zero, Real.sqrt_sq (hc_mem k hne).1.le]
        rcases le_or_gt (2 * Metric.diam (T k)) (η k) with hle | hgt
        · rw [max_eq_right hle]; exact (hη_pow k).trans le_add_self
        · have h2enn : (2 : ℝ≥0∞) ^ β = ENNReal.ofReal ((2 : ℝ) ^ β) := by
            rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg zero_le_two hβ.le]
          rw [max_eq_left hgt.le, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ hβ.le, Metric.diam,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTdiam k)),
            iSup_pos hne, h2enn]
          exact le_self_add
      · simp
    calc ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β
        ≤ ∑' k, (ENNReal.ofReal ((2 : ℝ) ^ β) * (⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) +
            ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) := tsum_le_tsum hterm
      _ = ENNReal.ofReal ((2 : ℝ) ^ β) * (∑' k, ⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β) +
            ∑' k, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) := by
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal ((2 : ℝ) ^ β) *
                  (∑' k, ⨆ _ : (T k).Nonempty, Metric.ediam (T k) ^ β)
                ≤ ENNReal.ofReal ((2 : ℝ) ^ β) *
                    ENNReal.ofReal (ε₀ / (2 * (2 : ℝ) ^ β)) :=
                  mul_le_mul_right hTsum.le _
              _ = ENNReal.ofReal (ε₀ / 2) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
          · have hgeom : (∑' k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2))) =
                ENNReal.ofReal (ε₀ / 2) := by
              have hterm' : ∀ k : ℕ, ENNReal.ofReal (ε₀ / (2 : ℝ) ^ (k + 2)) =
                  ENNReal.ofReal (ε₀ / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
                rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv, mul_inv,
                  show ε₀ * (((2 : ℝ) ^ k)⁻¹ * 4⁻¹) =
                    (ε₀ / 4) * ((2 : ℝ)⁻¹) ^ k by rw [inv_pow]; ring,
                  ENNReal.ofReal_mul (div_nonneg hε₀.le zero_le_four),
                  ENNReal.ofReal_pow (by positivity),
                  ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
              simp_rw [hterm', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
                ENNReal.one_sub_inv_two, inv_inv, ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul (div_nonneg hε₀.le zero_le_four)]
              congr 1; ring
            exact hgeom.le
      _ ≤ ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]; exact hε₀_le

end ParabolicFrostmanInternal

section ParabolicFrostmanPublic

/-- **Compact subset extraction for `parabolicHausdorffMeasure` on analytic sets**:
for every `d : ℕ`, `α > 0`, `β ≥ 0`, and analytic set
`E ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` with `0 < parabolicHausdorffMeasure d α β E`,
there exists a compact subset `K ⊆ E` with `0 < parabolicHausdorffMeasure d α β K`. -/
theorem exists_isCompact_subset_parabolicHausdorffMeasure_pos_of_analyticSet
    {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : AnalyticSet E)
    (hpos : 0 < parabolicHausdorffMeasure d α β E) :
    ∃ K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      IsCompact K ∧ K ⊆ E ∧ 0 < parabolicHausdorffMeasure d α β K := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain ⟨p, hp⟩ : E.Nonempty := by
      rcases E.eq_empty_or_nonempty with rfl | hne
      · simp at hpos
      · exact hne
    refine ⟨{p}, isCompact_singleton, singleton_subset_iff.mpr hp,
      lt_of_lt_of_le zero_lt_one (le_trans ?_ (le_iSup₂ (f := fun r (_ : 0 < r) ↦
        parabolicHausdorffPreMeasure d α 0 r {p}) 1 zero_lt_one))⟩
    rw [parabolicHausdorffPreMeasure_def]
    refine le_iInf₂ fun P hcov ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov rfl)
    calc (1 : ℝ≥0∞) = ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ (0 : ℝ) := by
          simp [show (P k).Nonempty from ⟨p, hk⟩]
      _ ≤ ∑' j, ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ (0 : ℝ) :=
          le_tsum (fun j ↦ ⨆ _ : (P j).Nonempty, Metric.ediam (P j) ^ (0 : ℝ)) k
  by_cases hd0 : d = 0
  · subst hd0
    let e := euclideanConsEquiv 0
    have hH_pos : 0 < μH[β] (e '' E) := by
      rw [e.isometry.hausdorffMeasure_image (Or.inr e.surjective) E]
      by_contra h0
      exact hpos.ne' (parabolicHausdorffMeasure_eq_zero_of_hausdorffMeasure_zero_zero
        hα hβ_pos (le_bot_iff.mp (not_lt.mp h0)))
    obtain ⟨K₀, hK₀_comp, hK₀_sub, hK₀_pos⟩ :=
      exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hβ
        (hE.image_of_continuous e.continuous) hH_pos
    refine ⟨e.symm '' K₀, hK₀_comp.image e.symm.continuous,
      fun _ ⟨q, hq, hEq⟩ ↦ by subst hEq; obtain ⟨p, hp, rfl⟩ := hK₀_sub hq; simpa using hp, ?_⟩
    have hle : μH[β] (e.symm '' K₀) ≤ parabolicHausdorffMeasure 0 α β (e.symm '' K₀) :=
      hausdorffMeasure_le_parabolicHausdorffMeasure 0 α β _
    rw [e.symm.isometry.hausdorffMeasure_image (Or.inr e.symm.surjective) K₀] at hle
    exact hK₀_pos.trans_le hle
  have : NeZero d := ⟨hd0⟩
  have hex_z : ∃ z : ℤ × (Fin d → ℤ),
      0 < parabolicHausdorffMeasure d α β (E ∩ anisoGridCell d 1 1 z) := by
    by_contra hall; push Not at hall
    have hsub : E ⊆ ⋃ z : ℤ × (Fin d → ℤ), E ∩ anisoGridCell d 1 1 z := fun p hp ↦ by
      have huniv : p ∈ ⋃ z : ℤ × (Fin d → ℤ), anisoGridCell d 1 1 z := by
        rw [iUnion_anisoGridCell_eq_univ zero_lt_one zero_lt_one]; exact mem_univ p
      obtain ⟨z, hz⟩ := mem_iUnion.mp huniv
      exact mem_iUnion.mpr ⟨z, hp, hz⟩
    have hnull : parabolicHausdorffMeasure d α β E = 0 :=
      le_antisymm ((parabolicHausdorffMeasure_mono d α β hsub).trans
        ((parabolicHausdorffMeasure_iUnion_le d α β _).trans
          (by simp [fun z ↦ le_bot_iff.mp (hall z)]))) bot_le
    exact hpos.ne' hnull
  obtain ⟨z, hz_pos⟩ := hex_z
  let τ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ p + (-pfShiftVec z)
  let E' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := τ '' (E ∩ anisoGridCell d 1 1 z)
  have hE'_sub : E' ⊆ anisoHalfOpenUnitCube d := by
    rintro _ ⟨p, ⟨_, hpG⟩, rfl⟩
    rw [mem_anisoGridCell_iff] at hpG
    refine ⟨?_, fun j ↦ ?_⟩
    · have hp1 := hpG.1; simp only [mul_one, mem_Ico] at hp1
      simp only [τ, WithLp.add_fst, WithLp.neg_fst, pfShiftVec, WithLp.toLp_fst, mem_Ico]
      exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    · have hp2 := hpG.2 j; simp only [mul_one, mem_Ico] at hp2
      simp only [τ, WithLp.add_snd, WithLp.neg_snd, PiLp.add_apply, PiLp.neg_apply,
        pfShiftVec, WithLp.toLp_snd, mem_Ico]
      exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
  have hE'_an : AnalyticSet E' := by
    have hpair : E ∩ anisoGridCell d 1 1 z =
        ⋂ b : Bool, if b then E else anisoGridCell d 1 1 z := by
      ext p; simp [Bool.forall_bool, and_comm]
    have hInter : AnalyticSet (E ∩ anisoGridCell d 1 1 z) := by
      rw [hpair]
      exact AnalyticSet.iInter fun b ↦ by
        cases b <;> [exact (measurableSet_anisoGridCell d 1 1 z).analyticSet; exact hE]
    exact hInter.image_of_continuous (continuous_id.add continuous_const)
  have hE'_Ppos : 0 < parabolicHausdorffMeasure d α β E' := by
    dsimp only [E', τ]; rw [parabolicHausdorffMeasure_translate]; exact hz_pos
  have hE'_cpos : 0 < parabolicHausdorffContent d α β E' := by
    by_contra h0
    exact hE'_Ppos.ne' ((parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero hβ E').mpr
      (le_bot_iff.mp (not_lt.mp h0)))
  have hE'_apos : 0 < anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β) E' := by
    by_contra h0
    have h0' : anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β) E' = 0 :=
      le_bot_iff.mp (not_lt.mp h0)
    have hle := parabolicHausdorffContent_le_anisoDyadicContent hα hβ E'
    rw [h0', mul_zero] at hle
    exact hE'_cpos.ne' (le_bot_iff.mp hle)
  obtain ⟨K', hK'_comp, hK'_sub, hK'_pos⟩ :=
    exists_isCompact_subset_parabolicMeasure_pos_unitCube hα hβ hE'_an hE'_sub hE'_apos
  refine ⟨(fun q ↦ q + pfShiftVec z) '' K', hK'_comp.image (continuous_id.add continuous_const),
    fun _ ⟨q, hqK', hEq⟩ ↦ by
      subst hEq; obtain ⟨p, ⟨hpE, _⟩, rfl⟩ := hK'_sub hqK'; simpa [τ, add_assoc] using hpE,
    by rw [parabolicHausdorffMeasure_translate]; exact hK'_pos⟩

/-- **Compact Parabolic Frostman's Lemma**: for `d : ℕ`, `α > 0`, `β ≥ 0`, and compact `K` with
`0 < parabolicHausdorffMeasure d α β K`, there exists a Borel probability measure `μ` supported
on `K` (`μ Kᶜ = 0`) and `C > 0` with `c ^ (β / max α 1)` parabolic cylinder decay. -/
theorem exists_parabolicFrostmanMeasure_of_isCompact {d : ℕ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK : IsCompact K)
    (hpos : 0 < parabolicHausdorffMeasure d α β K) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain ⟨p₀, hp₀⟩ : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with rfl | hne <;> [simp at hpos; exact hne]
    refine ⟨Measure.dirac p₀, 1, Measure.dirac.isProbabilityMeasure, by simp [hp₀], zero_lt_one,
      fun t x c hc ↦ ?_⟩
    simp only [zero_div, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans (by simp)
  by_cases hd0 : d = 0
  · subst hd0
    let e := euclideanConsEquiv 0
    have hKe_pos : 0 < μH[β] (e '' K) := by
      rw [e.isometry.hausdorffMeasure_image (Or.inr e.surjective) K]
      by_contra h0
      exact hpos.ne' (parabolicHausdorffMeasure_eq_zero_of_hausdorffMeasure_zero_zero
        hα hβ_pos (le_bot_iff.mp (not_lt.mp h0)))
    obtain ⟨μ₀, C₀, _, hcompl₀, hpos₀, hFrost₀⟩ :=
      exists_frostmanMeasure_of_isCompact hβ (hK.image e.continuous) hKe_pos
    have hm_pos : 0 < μ₀ univ := hpos₀.trans_le (measure_mono (subset_univ _))
    let μ := ((μ₀ univ)⁻¹ • μ₀).map e.symm
    have hesymm_K : e.symm ⁻¹' K = e '' K := by
      ext q; simp only [mem_preimage, mem_image]
      exact ⟨fun hq ↦ ⟨e.symm q, hq, by simp⟩, fun ⟨p, hp, hEq⟩ ↦ by simpa [← hEq] using hp⟩
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
        smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm_pos.ne' (measure_ne_top μ₀ univ)]⟩
    let C : ℝ := ((μ₀ univ)⁻¹ * C₀).toReal + 1
    have hC_pos : 0 < C := by positivity
    have hC_ge : (μ₀ univ)⁻¹ * C₀ ≤ ENNReal.ofReal C :=
      (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm_pos.ne')
        hFrost₀.const_ne_top)).symm.le.trans (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith))
    refine ⟨μ, C, hprob, ?_, hC_pos, fun t x c hc ↦ ?_⟩
    · rw [Measure.map_apply e.symm.continuous.measurable hK.measurableSet.compl,
        preimage_compl, hesymm_K, smul_apply, hcompl₀, smul_zero]
    · let ctr : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0)) := WithLp.toLp 2 (t + c / 2, 0)
      have hsub : alphaParabolicCylinder 0 α t c x ⊆ Metric.closedBall ctr (c / 2) := by
        intro p hp; rw [mem_alphaParabolicCylinder_iff] at hp
        have hp1 : t ≤ p.fst ∧ p.fst ≤ t + c := hp.1
        rw [Metric.mem_closedBall, WithLp.prod_dist_eq_of_L2]
        have hsnd : dist p.snd ctr.snd = 0 := Subsingleton.elim p.snd ctr.snd ▸ dist_self _
        rw [hsnd]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.dist_eq, Real.sqrt_sq (abs_nonneg _), abs_le]
        change -(c / 2) ≤ p.fst - (t + c / 2) ∧ p.fst - (t + c / 2) ≤ c / 2
        exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      have hball : e.symm ⁻¹' Metric.closedBall ctr (c / 2) =
          Metric.closedBall (e ctr) (c / 2) := by
        ext q; simp only [mem_preimage, Metric.mem_closedBall]
        rw [← e.symm.isometry.dist_eq q (e ctr)]; simp
      have hcle1 : c ^ β ≤ c ^ (β / max α 1) :=
        Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 (div_le_self hβ (le_max_right α 1))
      calc μ (alphaParabolicCylinder 0 α t c x)
          ≤ μ (Metric.closedBall ctr (c / 2)) := measure_mono hsub
        _ = (μ₀ univ)⁻¹ * μ₀ (Metric.closedBall (e ctr) (c / 2)) := by
            rw [Measure.map_apply e.symm.continuous.measurable
              Metric.isClosed_closedBall.measurableSet, hball, smul_apply, smul_eq_mul]
        _ ≤ (μ₀ univ)⁻¹ * (C₀ * ENNReal.ofReal (c / 2) ^ β) :=
            mul_le_mul_right (hFrost₀.measure_closedBall_le_of_top (e ctr) (by linarith [hc.1])) _
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal c ^ β := by
            rw [← mul_assoc]
            exact mul_le_mul' hC_ge
              (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hc.1])) hβ)
        _ = ENNReal.ofReal (C * c ^ β) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hc.1.le hβ, ← ENNReal.ofReal_mul hC_pos.le]
        _ ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcle1 hC_pos.le)
  have : NeZero d := ⟨hd0⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let minBound : ℝ := min 1 (min ((2 * M + 1)⁻¹) ((2 * M + 1)⁻¹ ^ (1 / α)))
  have hmin_pos : 0 < minBound := by positivity
  let r : ℝ := minBound / 2
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_le_one : r ≤ 1 := by have hle : minBound ≤ 1 := min_le_left _ _; dsimp [r]; linarith
  have hr_alpha_le_one : r ^ α ≤ 1 := Real.rpow_le_one hr_pos.le hr_le_one hα.le
  let vM : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ M
  let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    pfAffine α r (r ^ α * M) (r • vM)
  let Tinv : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    pfAffine α r⁻¹ (-M) (-vM)
  have hrpow_inv : (r⁻¹) ^ α = r ^ (-α) := by rw [Real.rpow_neg hr_pos.le, Real.inv_rpow hr_pos.le]
  have hTinv_T : ∀ p, Tinv (T p) = p := fun p ↦ by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change (r⁻¹) ^ α * (r ^ α * p.fst + r ^ α * M) + (-M) = p.fst
      rw [mul_add, ← mul_assoc, hrpow_inv, Real.rpow_neg hr_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hr_pos α).ne', one_mul, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hr_pos α).ne', one_mul]; ring
    · change r⁻¹ • (r • p.snd + r • vM) + (-vM) = p.snd
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, one_smul,
        add_assoc, add_neg_cancel, add_zero]
  have hT_Tinv : ∀ q, T (Tinv q) = q := fun q ↦ by
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · change r ^ α * ((r⁻¹) ^ α * q.fst + (-M)) + r ^ α * M = q.fst
      rw [mul_add, ← mul_assoc, hrpow_inv, Real.rpow_neg hr_pos.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hr_pos α).ne', one_mul]; ring
    · change r • (r⁻¹ • q.snd + (-vM)) + r • vM = q.snd
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, smul_neg, add_assoc,
        neg_add_cancel, add_zero]
  let K' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := T '' K
  have hK'_comp : IsCompact K' := hK.image (continuous_pfAffine α r _ _)
  have hK'_sub : K' ⊆ anisoHalfOpenUnitCube d := by
    rintro _ ⟨p, hpK, rfl⟩
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hpK
    have hp1 : |p.fst| ≤ R := by
      have hle : |p.fst| ≤ ‖p‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by simp [Real.norm_eq_abs, sq_abs]))
      exact hle.trans hnorm
    have hp2 : ∀ j : Fin d, |p.snd j| ≤ R := fun j ↦ by
      have h1 : |p.snd j| ≤ ‖p.snd‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.snd j
      have h2 : ‖p.snd‖ ≤ ‖p‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      exact h1.trans (h2.trans hnorm)
    have h2M_pos : 0 < 2 * M + 1 := by positivity
    have hr_le_inv : r < (2 * M + 1)⁻¹ := by
      have h1 : minBound ≤ (2 * M + 1)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [r]; linarith
    have hr_alpha_lt_inv : r ^ α < (2 * M + 1)⁻¹ := by
      have h1 : minBound ≤ (2 * M + 1)⁻¹ ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
      have hr_lt : r < (2 * M + 1)⁻¹ ^ (1 / α) := by dsimp [r]; linarith
      calc r ^ α < ((2 * M + 1)⁻¹ ^ (1 / α)) ^ α := Real.rpow_lt_rpow hr_pos.le hr_lt hα
        _ = (2 * M + 1)⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr h2M_pos.le),
              one_div_mul_cancel hα.ne', Real.rpow_one]
    refine ⟨⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
    · change 0 ≤ r ^ α * p.fst + r ^ α * M; rw [← mul_add]
      exact mul_nonneg (by positivity) (by linarith [(abs_le.mp hp1).1, le_max_left R 0])
    · change r ^ α * p.fst + r ^ α * M < 1; rw [← mul_add]
      have hlt : p.fst + M < 2 * M + 1 := by linarith [(abs_le.mp hp1).2, le_max_left R 0]
      calc r ^ α * (p.fst + M) < (2 * M + 1)⁻¹ * (2 * M + 1) :=
            mul_lt_mul' hr_alpha_lt_inv.le hlt (by linarith [(abs_le.mp hp1).1, le_max_left R 0])
              (by positivity)
        _ = 1 := inv_mul_cancel₀ h2M_pos.ne'
    · change 0 ≤ r * p.snd j + r * M; rw [← mul_add]
      exact mul_nonneg hr_pos.le (by linarith [(abs_le.mp (hp2 j)).1, le_max_left R 0])
    · change r * p.snd j + r * M < 1; rw [← mul_add]
      have hlt : p.snd j + M < 2 * M + 1 := by linarith [(abs_le.mp (hp2 j)).2, le_max_left R 0]
      calc r * (p.snd j + M) < (2 * M + 1)⁻¹ * (2 * M + 1) :=
            mul_lt_mul' hr_le_inv.le hlt (by linarith [(abs_le.mp (hp2 j)).1, le_max_left R 0])
              (by positivity)
        _ = 1 := inv_mul_cancel₀ h2M_pos.ne'
  have hK'_pos : 0 < parabolicHausdorffMeasure d α β K' := by
    by_contra hK'0
    have hK'0' : parabolicHausdorffMeasure d α β K' = 0 := le_bot_iff.mp (not_lt.mp hK'0)
    have hK0 : parabolicHausdorffMeasure d α β K = 0 := by
      let S : ℝ := max (r ^ (-α)) r⁻¹
      have hS_pos : 0 < S := lt_max_of_lt_left (Real.rpow_pos_of_pos hr_pos _)
      have hTinv_lip : ∀ q₁ q₂, dist (Tinv q₁) (Tinv q₂) ≤ S * dist q₁ q₂ := fun q₁ q₂ ↦ by
        rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
        have hf : dist (Tinv q₁).fst (Tinv q₂).fst = r ^ (-α) * dist q₁.fst q₂.fst := by
          simp [Tinv, pfAffine, hrpow_inv, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hr_pos (-α))]
        have hs : dist (Tinv q₁).snd (Tinv q₂).snd = r⁻¹ * dist q₁.snd q₂.snd := by
          simp only [Tinv, pfAffine, WithLp.toLp_snd, add_sub_add_right_eq_sub, ← smul_sub,
            dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]
        rw [hf, hs, ← Real.sqrt_sq hS_pos.le, ← Real.sqrt_mul (sq_nonneg S)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (r ^ (-α)) ^ 2 ≤ S ^ 2 := sq_le_sq'
          (by linarith [Real.rpow_pos_of_pos hr_pos (-α), hS_pos]) (le_max_left _ _)
        have h2 : (r⁻¹) ^ 2 ≤ S ^ 2 := sq_le_sq' (by linarith [inv_pos.mpr hr_pos, hS_pos])
          (le_max_right _ _)
        nlinarith [sq_nonneg (dist q₁.fst q₂.fst), sq_nonneg (dist q₁.snd q₂.snd)]
      refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
      let S_enn : ℝ≥0∞ := ENNReal.ofReal (S ^ β)
      have hS_top : S_enn ≠ ⊤ := ENNReal.ofReal_ne_top
      let δ' : ℝ := min (r ^ α / 2) (δ / (2 * S))
      have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
      have hH_lt : parabolicHausdorffPreMeasure d α β δ' K' < ε / S_enn := by
        have hle := le_iSup₂ (f := fun δ₀ (_ : 0 < δ₀) ↦ parabolicHausdorffPreMeasure d α β δ₀ K')
          δ' hδ'_pos
        rw [← parabolicHausdorffMeasure_def, hK'0'] at hle
        exact hle.trans_lt (ENNReal.div_pos hε.ne' hS_top)
      simp only [parabolicHausdorffPreMeasure_def, iInf_lt_iff] at hH_lt
      obtain ⟨P', hP'cov, hP'cyl, hP'diam, hP'sum⟩ := hH_lt
      let P : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun k ↦ Tinv '' P' k
      have hK_cov : K ⊆ ⋃ k, P k := fun p hpK ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hP'cov (mem_image_of_mem T hpK))
        exact mem_iUnion.mpr ⟨k, T p, hk, hTinv_T p⟩
      have hP_cyl : ∀ k, (P k).Nonempty → IsAlphaParabolicCylinder d α (P k) := fun k hne ↦ by
        obtain ⟨_, q₀, hq₀, rfl⟩ := hne
        obtain ⟨t', c', x', hc', hP'k⟩ := isAlphaParabolicCylinder_iff.mp (hP'cyl k ⟨q₀, hq₀⟩)
        have hc'_le_diam : c' ≤ Metric.diam (P' k) := by
          rw [hP'k]; exact le_diam_alphaParabolicCylinder d α t' hc'.1.le x'
        have hdiam_le : Metric.diam (P' k) ≤ δ' :=
          ENNReal.toReal_le_of_le_ofReal hδ'_pos.le (hP'diam k)
        have hc'_lt_r : c' < r ^ α := by
          linarith [min_le_left (r ^ α / 2) (δ / (2 * S)), show (0 : ℝ) < r ^ α from by positivity]
        have hcr : r ^ (-α) * c' ∈ Ioc 0 1 := by
          refine ⟨mul_pos (Real.rpow_pos_of_pos hr_pos _) hc'.1, ?_⟩
          have heq1 : r ^ (-α) * r ^ α = 1 := by
            rw [Real.rpow_neg hr_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr_pos α).ne']
          linarith [mul_le_mul_of_nonneg_left hc'_lt_r.le (Real.rpow_nonneg hr_pos.le (-α))]
        have hP_eq : P k = T ⁻¹' P' k := by
          ext p; simp only [P, mem_image, mem_preimage]
          exact ⟨fun ⟨q, hq, hEq⟩ ↦ hEq ▸ (hT_Tinv q).symm ▸ hq, fun hp ↦ ⟨T p, hp, hTinv_T p⟩⟩
        rw [hP_eq, hP'k]
        exact ⟨r ^ (-α) * (t' - r ^ α * M), r ^ (-α) * c', r⁻¹ • (x' - r • vM), hcr,
          preimage_pfAffine_cylinder hα hr_pos (r ^ α * M) (r • vM) t' c' hc'.1.le x'⟩
      have hP_ediam_le : ∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal S * Metric.ediam (P' k) :=
        fun k ↦ Metric.ediam_le fun p₁ hp₁ p₂ hp₂ ↦ by
          obtain ⟨q₁, hq₁, rfl⟩ := hp₁; obtain ⟨q₂, hq₂, rfl⟩ := hp₂
          rw [edist_dist, ← ENNReal.ofReal_toReal (hP'cyl k ⟨q₁, hq₁⟩).ediam_ne_top,
            ← ENNReal.ofReal_mul hS_pos.le]
          exact ENNReal.ofReal_le_ofReal ((hTinv_lip q₁ q₂).trans (mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem' (hP'cyl k ⟨q₁, hq₁⟩).ediam_ne_top hq₁ hq₂) hS_pos.le))
      have hP_diam : ∀ k, Metric.ediam (P k) ≤ ENNReal.ofReal δ := fun k ↦ by
        refine (hP_ediam_le k).trans ((mul_le_mul_right (hP'diam k) _).trans ?_)
        rw [← ENNReal.ofReal_mul hS_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc S * δ' ≤ S * (δ / (2 * S)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS_pos.le
          _ = δ / 2 := by field_simp [hS_pos.ne']
          _ ≤ δ := by linarith
      refine ⟨ℕ, inferInstance, P, hK_cov, hP_cyl, hP_diam, ?_⟩
      calc ∑' k, ⨆ _ : (P k).Nonempty, Metric.ediam (P k) ^ β
          ≤ ∑' k, S_enn * (⨆ _ : (P' k).Nonempty, Metric.ediam (P' k) ^ β) := by
            refine tsum_le_tsum fun k ↦ iSup_le fun ⟨_, q₀, hq₀, _⟩ ↦ ?_
            have hne' : (P' k).Nonempty := ⟨q₀, hq₀⟩
            dsimp only [S_enn]
            rw [iSup_pos hne', ← ENNReal.ofReal_rpow_of_nonneg hS_pos.le hβ_pos.le,
              ← ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le]
            exact ENNReal.rpow_le_rpow (hP_ediam_le k) hβ_pos.le
        _ = S_enn * ∑' k, ⨆ _ : (P' k).Nonempty, Metric.ediam (P' k) ^ β := ENNReal.tsum_mul_left
        _ ≤ S_enn * (ε / S_enn) := by gcongr
        _ ≤ ε := ENNReal.mul_div_le
    exact hpos.ne' hK0
  have hK'_cpos : 0 < parabolicHausdorffContent d α β K' := by
    by_contra h0
    exact hK'_pos.ne' ((parabolicHausdorffMeasure_eq_zero_iff_content_eq_zero hβ K').mpr
      (le_bot_iff.mp (not_lt.mp h0)))
  have hK'_apos : 0 < anisoDyadicContent d (pfSchedA α) (pfSchedB α) (pfWeight β) K' := by
    by_contra h0
    have hle := parabolicHausdorffContent_le_anisoDyadicContent hα hβ K'
    rw [le_bot_iff.mp (not_lt.mp h0), bot_eq_zero, mul_zero] at hle
    exact hK'_cpos.ne' (le_bot_iff.mp hle)
  obtain ⟨μ₀, hfin₀, hcompl₀, hge₀, _, _, hbox₀⟩ :=
    exists_anisoFrostmanMeasure_of_isCompact_closedBox (pfSchedA_zero α) (pfSchedB_zero α)
      (monotone_pfSchedA hα) (monotone_pfSchedB hα) (fun k ↦ pfWeight_lt_top β k) hK'_comp hK'_sub
  have hm₀_pos : 0 < μ₀ univ := (hK'_apos.trans_le hge₀).trans_le (measure_mono (subset_univ _))
  let μ := ((μ₀ univ)⁻¹ • μ₀).map Tinv
  have hTinv_pre_K : Tinv ⁻¹' K = K' := by
    ext q; simp only [mem_preimage, K', mem_image]
    exact ⟨fun hq ↦ ⟨Tinv q, hq, hT_Tinv q⟩, fun ⟨p, hp, hEq⟩ ↦ hEq ▸ (hTinv_T p).symm ▸ hp⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply (continuous_pfAffine α r⁻¹ _ _).measurable MeasurableSet.univ,
      preimage_univ, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hm₀_pos.ne' (measure_ne_top μ₀ univ)]⟩
  let C : ℝ := ((μ₀ univ)⁻¹ * (3 : ℝ≥0∞) ^ (1 + d) * ENNReal.ofReal ((2 : ℝ) ^ β)).toReal *
    (r ^ α) ^ (β / max α 1) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨μ, C, hprob, ?_, hC_pos, fun t x c hc ↦ ?_⟩
  · rw [Measure.map_apply (continuous_pfAffine α r⁻¹ _ _).measurable hK.measurableSet.compl,
      preimage_compl, hTinv_pre_K, smul_apply, hcompl₀, smul_zero]
  · let t' : ℝ := r ^ α * (t + M)
    let c' : ℝ := r ^ α * c
    let x' : EuclideanSpace ℝ (Fin d) := r • (x + vM)
    have hc' : c' ∈ Ioc 0 1 := ⟨mul_pos (Real.rpow_pos_of_pos hr_pos _) hc.1,
      (mul_le_mul hr_alpha_le_one hc.2 hc.1.le zero_le_one).trans_eq (one_mul 1)⟩
    have hpre_cyl : Tinv ⁻¹' alphaParabolicCylinder d α t c x =
        alphaParabolicCylinder d α t' c' x' := by
      have h1 := preimage_pfAffine_cylinder hα (inv_pos.mpr hr_pos) (-M) (-vM) t c hc.1.le x
      have hr_inv_neg : (r⁻¹) ^ (-α) = r ^ α := by
        rw [Real.rpow_neg (inv_nonneg.mpr hr_pos.le), Real.inv_rpow hr_pos.le, inv_inv]
      convert h1 using 2
      · rw [hr_inv_neg]; dsimp [t']; ring
      · rw [hr_inv_neg]
      · rw [inv_inv, sub_neg_eq_add]
    obtain ⟨k, hct, hcx, hwk, _⟩ := exists_pfLevel_for_cylinder (d := d) hα hβ t' x' hc'
    have hbox_le : μ₀ (alphaParabolicCylinder d α t' c' x') ≤
        (3 : ℝ≥0∞) ^ (1 + d) * pfWeight β k :=
      hbox₀ k t' x'.ofLp hc'.1.le hct (Real.rpow_nonneg hc'.1.le _) hcx
    let Kcoef : ℝ≥0∞ := (μ₀ univ)⁻¹ * (3 : ℝ≥0∞) ^ (1 + d) * ENNReal.ofReal ((2 : ℝ) ^ β)
    have hcoef_top : Kcoef ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm₀_pos.ne')
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) ENNReal.ofReal_ne_top
    calc μ (alphaParabolicCylinder d α t c x)
        = (μ₀ univ)⁻¹ * μ₀ (alphaParabolicCylinder d α t' c' x') := by
          rw [Measure.map_apply (continuous_pfAffine α r⁻¹ _ _).measurable
            (isCompact_alphaParabolicCylinder d α t c x).measurableSet,
            hpre_cyl, smul_apply, smul_eq_mul]
      _ ≤ (μ₀ univ)⁻¹ * ((3 : ℝ≥0∞) ^ (1 + d) * pfWeight β k) := by gcongr
      _ ≤ (μ₀ univ)⁻¹ * ((3 : ℝ≥0∞) ^ (1 + d) *
            ENNReal.ofReal ((2 : ℝ) ^ β * c' ^ (β / max α 1))) := by gcongr
      _ = Kcoef * ENNReal.ofReal ((r ^ α) ^ (β / max α 1) * c ^ (β / max α 1)) := by
          dsimp [c']; rw [Real.mul_rpow (by positivity) hc.1.le, ENNReal.ofReal_mul (by positivity)]
          dsimp only [Kcoef]; ac_rfl
      _ = ENNReal.ofReal (Kcoef.toReal * ((r ^ α) ^ (β / max α 1) * c ^ (β / max α 1))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcoef_top]
      _ ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC_ge : Kcoef.toReal * (r ^ α) ^ (β / max α 1) ≤ C := by dsimp [C, Kcoef]; linarith
          calc Kcoef.toReal * ((r ^ α) ^ (β / max α 1) * c ^ (β / max α 1))
              = (Kcoef.toReal * (r ^ α) ^ (β / max α 1)) * c ^ (β / max α 1) := by ring
            _ ≤ C * c ^ (β / max α 1) :=
                mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hc.1.le _)

/-- **Analytic Parabolic Frostman's Lemma**: for any `d : ℕ`, `α > 0`, `β ≥ 0`, and analytic set
`E ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` with `0 < parabolicHausdorffMeasure d α β E`,
there exists a Borel probability measure `μ` supported on `E` with `c ^ (β / max α 1)` decay. -/
theorem exists_parabolicFrostmanMeasure_of_analyticSet {d : ℕ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : AnalyticSet E)
    (hpos : 0 < parabolicHausdorffMeasure d α β E) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) := by
  obtain ⟨K, hK_comp, hKE, hK_pos⟩ :=
    exists_isCompact_subset_parabolicHausdorffMeasure_pos_of_analyticSet hα hβ hE hpos
  obtain ⟨μ, C, hprob, hKcompl, hC_pos, hbound⟩ :=
    exists_parabolicFrostmanMeasure_of_isCompact hα hβ hK_comp hK_pos
  exact ⟨μ, C, hprob, measure_mono_null (compl_subset_compl.mpr hKE) hKcompl, hC_pos, hbound⟩

/-- **Dimension-threshold Parabolic Frostman's Lemma** for analytic sets. -/
theorem exists_parabolicFrostmanMeasure_of_dim_lt {d : ℕ} {α β : ℝ} (hα : 0 < α)
    {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : AnalyticSet E)
    (hdim : ENNReal.ofReal β < parabolicHausdorffDim d α E) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) := by
  by_cases hβ : β < 0
  · obtain ⟨p₀, hp₀⟩ : E.Nonempty := by
      rcases E.eq_empty_or_nonempty with rfl | hne <;> [simp at hdim; exact hne]
    refine ⟨Measure.dirac p₀, 1, Measure.dirac.isProbabilityMeasure, by simp [hp₀], zero_lt_one,
      fun t x c hc ↦ ?_⟩
    have hpow : 1 ≤ c ^ (β / max α 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc.1 hc.2
      (div_nonpos_of_nonpos_of_nonneg hβ.le (by positivity))
    exact (measure_mono (subset_univ _)).trans
      ((by simp : Measure.dirac p₀ univ ≤ ENNReal.ofReal 1).trans
        (ENNReal.ofReal_le_ofReal (by linarith)))
  · lift β to ℝ≥0 using (not_lt.mp hβ)
    have hlt : (β : ℝ≥0∞) < parabolicHausdorffDim d α E := by
      rwa [ENNReal.ofReal_coe_nnreal] at hdim
    exact exists_parabolicFrostmanMeasure_of_analyticSet hα β.val_nonneg hE
      (parabolicHausdorffMeasure_of_lt_dim hlt ▸ ENNReal.zero_lt_top)

/-- **Borel Parabolic Frostman's Lemma** for Borel measurable sets. -/
theorem exists_parabolicFrostmanMeasure_of_measurableSet {d : ℕ} {α β : ℝ} (hα : 0 < α)
    {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : MeasurableSet E)
    (hdim : ENNReal.ofReal β < parabolicHausdorffDim d α E) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ (β / max α 1)) :=
  exists_parabolicFrostmanMeasure_of_dim_lt hα hE.analyticSet hdim

/-- Parabolic Frostman's lemma specialized to `0 < α ≤ 1`, giving `c ^ β` cylinder decay. -/
theorem exists_parabolicFrostmanMeasure_of_le_one {d : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : AnalyticSet E)
    (hdim : ENNReal.ofReal β < parabolicHausdorffDim d α E) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ β) := by
  simpa [max_eq_right hα1] using exists_parabolicFrostmanMeasure_of_dim_lt hα0 hE hdim

/-- Parabolic Frostman's lemma specialized to `1 ≤ α`, giving `c ^ (β / α)` cylinder decay. -/
theorem exists_parabolicFrostmanMeasure_of_one_le {d : ℕ} {α β : ℝ} (hα : 1 ≤ α)
    {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hE : AnalyticSet E)
    (hdim : ENNReal.ofReal β < parabolicHausdorffDim d α E) :
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder d α t c x) ≤ ENNReal.ofReal (C * c ^ (β / α)) := by
  simpa [max_eq_left hα] using
    exists_parabolicFrostmanMeasure_of_dim_lt (zero_lt_one.trans_le hα) hE hdim
end ParabolicFrostmanPublic
/-! ### Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- Positive witness in `ℝ × ℝ`: the unit time segment `[0, 1] × {0}` supports a Borel
probability measure with `c ^ (1 / 2)` parabolic cylinder decay for `β = 1` (`1 < 2`). -/
theorem exists_parabolicFrostmanMeasure_unitSegment_witness :
    let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      (fun t : ℝ ↦ WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin 1)))) '' Set.Icc 0 1
    ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) (C : ℝ),
      IsProbabilityMeasure μ ∧ μ Sᶜ = 0 ∧ 0 < C ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) {c : ℝ}, c ∈ Ioc 0 1 →
        μ (alphaParabolicCylinder 1 2 t c x) ≤ ENNReal.ofReal (C * c ^ ((1 : ℝ) / 2)) := by
  intro S
  have hK : IsCompact S := isCompact_Icc.image (isometry_toLp_pair_right _).continuous
  have hdim : ENNReal.ofReal (1 : ℝ) < parabolicHausdorffDim 1 2 S := by
    rw [(parabolicHausdorffDim_two_unitTimeSegment_witness 1).2]
    exact ENNReal.ofReal_one.symm ▸ by norm_num
  exact exists_parabolicFrostmanMeasure_of_one_le (by norm_num) hK.measurableSet.analyticSet hdim

/-- Negative sharpness witness in `ℝ × ℝ`: no Borel probability measure supported on `{(0, 0)}`
satisfies a `c ^ (β / 2)` (`β > 0`) parabolic cylinder decay bound. -/
theorem not_exists_parabolicFrostmanMeasure_singleton_witness {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ (μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))) (C : ℝ),
        IsProbabilityMeasure μ ∧
        μ ({(0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))} : Set _)ᶜ = 0 ∧
        0 < C ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) {c : ℝ}, c ∈ Ioc 0 1 →
          μ (alphaParabolicCylinder 1 2 t c x) ≤ ENNReal.ofReal (C * c ^ (β / 2)) := by
  rintro ⟨μ, C, hprob, hcompl, hC_pos, hbound⟩
  have h0_mem : ∀ c : ℝ, 0 ≤ c →
      (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) ∈
        alphaParabolicCylinder 1 2 0 c 0 := fun c hc ↦ by
    simp only [mem_alphaParabolicCylinder_iff, PiLp.zero_apply, mem_Icc, zero_add]
    exact ⟨⟨le_rfl, hc⟩, fun _ ↦ ⟨le_rfl, Real.rpow_nonneg hc _⟩⟩
  have hsing : μ ({(0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))} : Set _) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ)
      (MeasurableSet.singleton (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))
    rw [hcompl, add_zero, measure_univ] at h1; exact h1
  have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (C * c ^ (β / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const (half_pos hβ).le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have h1 : Tendsto (fun c : ℝ ↦ C * c ^ (β / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (half_pos hβ).ne'] using h0.const_mul C
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  obtain ⟨c, hc_lt, hc_mem⟩ :=
    ((htend.eventually (gt_mem_nhds zero_lt_one)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hle : (1 : ℝ≥0∞) ≤ μ (alphaParabolicCylinder 1 2 0 c 0) :=
    hsing ▸ measure_mono (singleton_subset_iff.mpr (h0_mem c hc_mem.1.le))
  exact not_lt_of_ge (hle.trans (hbound 0 0 hc_mem)) hc_lt
end Witnesses
end MeasureTheory
