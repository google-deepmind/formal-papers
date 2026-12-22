/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FollowTheLeader.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Total Variation Bounds and $L^1$ Time-Lipschitz Regularity for Follow-the-Leader

Total variation diminishing (TVD) estimates, initial cell-average variation control, and
uniform $L^1(\mathbb{R})$ time-Lipschitz regularity for the weighted Follow-the-Leader (FtL)
piecewise constant Eulerian density reconstruction.

## Main declarations

* `FollowTheLeader.ftlDiscreteTV`, `FollowTheLeader.ftlDiscreteTV_def`,
  `FollowTheLeader.ftlDiscreteTV_nonneg`: discrete total variation of cell densities extended by
  `0` at both ends.
* `FollowTheLeader.eVariationOn_ftlEulerianDensity`: exact identification of `eVariationOn` of
  the piecewise constant Eulerian density with `ENNReal.ofReal (ftlDiscreteTV ...)`.
* `FollowTheLeader.ftlDiscreteTV_antitone` and `FollowTheLeader.ftlDiscreteTV_le_init`: the
  total variation diminishing property along global Follow-the-Leader trajectories.
* `FollowTheLeader.ftlDiscreteTV_init_le_eVariationOn`: initial cell-average total variation
  control by the pointwise total variation of an integrable compactly supported initial datum.
* `FollowTheLeader.integral_abs_ftlEulerianDensity_sub_le`: global $L^1(\mathbb{R})$
  time-Lipschitz bound with constant $(M K + V_{\max})\,\mathrm{TV}(\rho_{\mathrm{disc}}(0))$.
* `FollowTheLeader.ftlDiscreteTV_witness`: active non-degenerate benchmark witness verifying all
  main bounds.

## References

* Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy, *Traffic Flow Reconstruction from
  Limited Collected Data*, arXiv:2602.11336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FollowTheLeader

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private lemma fin_inf'_pos {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) :
    0 < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  rw [hi]; exact hf i

/-! ### 1. Discrete Total Variation and Eulerian Variation Identification -/

section DiscreteTV

/-- Discrete total variation of a finite cell-density profile `ρ : Fin n → ℝ`, extended by `0`
on both sides: `|ρ₀| + ∑_{i=0}^{n-2} |ρ_{i+1} - ρ_i| + |ρ_{n-1}|` for `0 < n`, and `0` for
`n = 0`. -/
@[expose]
def ftlDiscreteTV {n : ℕ} (ρ : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    |ρ ⟨0, h⟩| +
      (∑ i : Fin (n - 1), |ρ ⟨i.val + 1, by omega⟩ - ρ ⟨i.val, by omega⟩|) +
      |ρ ⟨n - 1, by omega⟩|
  else 0

/-- Definitional formula for `ftlDiscreteTV`. -/
theorem ftlDiscreteTV_def {n : ℕ} (ρ : Fin n → ℝ) :
    ftlDiscreteTV ρ =
      if h : 0 < n then
        |ρ ⟨0, h⟩| +
          (∑ i : Fin (n - 1), |ρ ⟨i.val + 1, by omega⟩ - ρ ⟨i.val, by omega⟩|) +
          |ρ ⟨n - 1, by omega⟩|
      else 0 := rfl

@[simp]
theorem ftlDiscreteTV_zero (ρ : Fin 0 → ℝ) : ftlDiscreteTV ρ = 0 := by simp [ftlDiscreteTV_def]

/-- Nonnegativity of discrete total variation `ftlDiscreteTV`. -/
theorem ftlDiscreteTV_nonneg {n : ℕ} (ρ : Fin n → ℝ) : 0 ≤ ftlDiscreteTV ρ := by
  rw [ftlDiscreteTV_def]
  split_ifs with h
  · exact add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)
  · exact le_rfl

/-- Extension of `ρ : Fin n → ℝ` by `0` at indices `0` and `n + 1`. -/
private def ftlExtDensity {n : ℕ} (ρ : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if h : 1 ≤ k.val ∧ k.val ≤ n then ρ ⟨k.val - 1, by omega⟩ else 0

private lemma ftlExtDensity_zero {n : ℕ} (ρ : Fin n → ℝ) : ftlExtDensity ρ 0 = 0 := by
  simp [ftlExtDensity]

private lemma ftlExtDensity_last {n : ℕ} (ρ : Fin n → ℝ) :
    ftlExtDensity ρ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = 0 := by simp [ftlExtDensity]

private lemma ftlExtDensity_val {n : ℕ} (ρ : Fin n → ℝ) {k : Fin (n + 2)}
    (h1 : 1 ≤ k.val) (h2 : k.val ≤ n) : ftlExtDensity ρ k = ρ ⟨k.val - 1, by omega⟩ := by
  unfold ftlExtDensity; rw [dite_eq_left ⟨h1, h2⟩]

private lemma ftlDiscreteTV_eq_sum_ftlExtDensity {n : ℕ} (ρ : Fin n → ℝ) :
    ftlDiscreteTV ρ =
      ∑ j : Fin (n + 1), |ftlExtDensity ρ j.succ - ftlExtDensity ρ j.castSucc| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ftlDiscreteTV_zero, ftlExtDensity]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [ftlDiscreteTV_def, dite_eq_left hn, Fin.sum_univ_succ]
    have h0 : ftlExtDensity ρ (0 : Fin (m + 2)).castSucc = 0 := ftlExtDensity_zero ρ
    have h1 : ftlExtDensity ρ (0 : Fin (m + 2)).succ = ρ ⟨0, hn⟩ := by
      rw [ftlExtDensity_val ρ (by simp) (by simp)]; exact congrArg ρ (Fin.ext (by simp))
    rw [h0, h1, sub_zero, Fin.sum_univ_castSucc]
    have hlast1 : ftlExtDensity ρ (Fin.last m).succ.succ = 0 := by
      rw [show (Fin.last m).succ.succ = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ from Fin.ext (by simp),
        ftlExtDensity_last]
    have hlast0 : ftlExtDensity ρ (Fin.last m).succ.castSucc = ρ ⟨m, Nat.lt_succ_self m⟩ := by
      rw [ftlExtDensity_val ρ (by simp) (by simp)]; exact congrArg ρ (Fin.ext (by simp))
    rw [hlast1, hlast0, zero_sub, abs_neg,
      show (⟨m.succ - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp)]
    have hmid : (∑ i : Fin (m + 1 - 1), |ρ ⟨i.val + 1, by omega⟩ - ρ ⟨i.val, by omega⟩|) =
        ∑ x : Fin m,
          |ftlExtDensity ρ x.castSucc.succ.succ - ftlExtDensity ρ x.castSucc.succ.castSucc| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ftlExtDensity_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
          (by simp [Fin.val_castSucc, Fin.val_succ]),
        ftlExtDensity_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
          (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl
    rw [hmid, add_assoc]

private lemma ftlDiscreteTV_sub_le {n : ℕ} (a b : Fin n → ℝ) :
    ftlDiscreteTV b ≤ ftlDiscreteTV a + 2 * ∑ i : Fin n, |b i - a i| := by
  rw [ftlDiscreteTV_eq_sum_ftlExtDensity b, ftlDiscreteTV_eq_sum_ftlExtDensity a]
  have hterm : ∀ j : Fin (n + 1), |ftlExtDensity b j.succ - ftlExtDensity b j.castSucc| ≤
      |ftlExtDensity a j.succ - ftlExtDensity a j.castSucc| +
        |ftlExtDensity b j.succ - ftlExtDensity a j.succ| +
        |ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc| := fun j ↦ by
    have h1 := abs_sub (ftlExtDensity a j.succ - ftlExtDensity a j.castSucc +
      (ftlExtDensity b j.succ - ftlExtDensity a j.succ))
      (ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc)
    have h2 := abs_add_le (ftlExtDensity a j.succ - ftlExtDensity a j.castSucc)
      (ftlExtDensity b j.succ - ftlExtDensity a j.succ)
    rw [show ftlExtDensity b j.succ - ftlExtDensity b j.castSucc =
      (ftlExtDensity a j.succ - ftlExtDensity a j.castSucc +
        (ftlExtDensity b j.succ - ftlExtDensity a j.succ)) -
        (ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc) by ring]
    linarith
  have hs1 : ∑ j : Fin (n + 1), |ftlExtDensity b j.succ - ftlExtDensity a j.succ| =
      ∑ i : Fin n, |b i - a i| := by
    rw [Fin.sum_univ_castSucc, show (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from
      Fin.ext (by simp), ftlExtDensity_last, ftlExtDensity_last, sub_self, abs_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ftlExtDensity_val b (by simp [Fin.val_castSucc, Fin.val_succ])
        (by simp [Fin.val_castSucc, Fin.val_succ]),
      ftlExtDensity_val a (by simp [Fin.val_castSucc, Fin.val_succ])
        (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl
  have hs2 : ∑ j : Fin (n + 1), |ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc| =
      ∑ i : Fin n, |b i - a i| := by
    rw [Fin.sum_univ_succ, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
      ftlExtDensity_zero, ftlExtDensity_zero, sub_self, abs_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ftlExtDensity_val b (by simp [Fin.val_castSucc, Fin.val_succ])
        (by simp [Fin.val_castSucc, Fin.val_succ]),
      ftlExtDensity_val a (by simp [Fin.val_castSucc, Fin.val_succ])
        (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl
  calc
    ∑ j : Fin (n + 1), |ftlExtDensity b j.succ - ftlExtDensity b j.castSucc|
        ≤ ∑ j : Fin (n + 1), (|ftlExtDensity a j.succ - ftlExtDensity a j.castSucc| +
            |ftlExtDensity b j.succ - ftlExtDensity a j.succ| +
            |ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc|) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin (n + 1), |ftlExtDensity a j.succ - ftlExtDensity a j.castSucc|) +
          (∑ j : Fin (n + 1), |ftlExtDensity b j.succ - ftlExtDensity a j.succ|) +
          (∑ j : Fin (n + 1), |ftlExtDensity b j.castSucc - ftlExtDensity a j.castSucc|) := by
          simp only [Finset.sum_add_distrib]
    _ = _ := by rw [hs1, hs2]; ring

/-- Piecewise constant step function with values `ρ i` on `[x i, x (i + 1))`. -/
private def ftlStep {n : ℕ} (ρ : Fin n → ℝ) (x : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin n, if z ∈ Set.Ico (x i.castSucc) (x i.succ) then ρ i else 0

private lemma ftlStep_eq_of_mem_Ico {n : ℕ} (ρ : Fin n → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {i : Fin n} {z : ℝ} (hz : z ∈ Set.Ico (x i.castSucc) (x i.succ)) :
    ftlStep ρ x z = ρ i := by
  rw [ftlStep, Finset.sum_eq_single i]
  · rw [ite_eq_left hz]
  · intro j _ hji
    refine ite_eq_right fun hzj ↦ hji ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exfalso; linarith [hz.1, hzj.2, hx (Fin.succ_le_castSucc_iff.mpr hlt)]
    · rfl
    · exfalso; linarith [hz.2, hzj.1, hx (Fin.succ_le_castSucc_iff.mpr hgt)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma ftlStep_eq_zero_of_notMem_Ico {n : ℕ} (ρ : Fin n → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {z : ℝ} (hz : z ∉ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)) :
    ftlStep ρ x z = 0 := by
  rw [ftlStep]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hzi ↦ hz ?_
  exact ⟨(hx (Fin.zero_le i.castSucc)).trans hzi.1,
    hzi.2.trans_le (hx (Nat.le_of_lt_succ i.succ.isLt))⟩

private lemma exists_mem_Ico_cell {n : ℕ} {x : Fin (n + 1) → ℝ} {z : ℝ}
    (hz : z ∈ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)) :
    ∃ i : Fin n, z ∈ Set.Ico (x i.castSucc) (x i.succ) := by
  by_contra! hex
  have hle : ∀ k : Fin (n + 1), x k ≤ z := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact hz.1
    | succ i ih => by_contra! hlt; exact hex i ⟨ih, hlt⟩
  exact (hle ⟨n, Nat.lt_succ_self n⟩).not_gt hz.2

private def ftlCellPos {n : ℕ} (x : Fin (n + 1) → ℝ) (z : ℝ) : Fin (n + 2) :=
  ⟨(Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun k ↦ x k ≤ z
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega⟩

private lemma monotone_ftlCellPos {n : ℕ} (x : Fin (n + 1) → ℝ) : Monotone (ftlCellPos x) :=
  fun _ _ hz ↦ Fin.mk_le_mk.mpr (Finset.card_le_card fun _ hk ↦ by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hz⟩)

private lemma ftlCellPos_mem_Ico {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) {i : Fin n}
    {z : ℝ} (hz : z ∈ Set.Ico (x i.castSucc) (x i.succ)) :
    ftlCellPos x z = ⟨i.val + 1, by omega⟩ := by
  ext
  change (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z).card = i.val + 1
  have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z) =
      Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ i.val := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxk ↦ by
        by_contra! hik; have hle : i.succ ≤ k := Fin.mk_le_mk.mpr hik
        linarith [hz.2, hx hle, hxk],
      fun hki ↦ (hx (Fin.mk_le_mk.mpr hki)).trans hz.1⟩
  have him : (Finset.univ.filter fun k : Fin (n + 1) ↦ k.val ≤ i.val) =
      Finset.univ.map ⟨Fin.castLE (by omega : i.val + 1 ≤ n + 1),
        Fin.castLE_injective (by omega)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.lt_succ_iff.mp j.isLt⟩
  rw [hfilt, him, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma ftlStep_eq_ftlExtDensity_comp {n : ℕ} (ρ : Fin n → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) : ftlStep ρ x = ftlExtDensity ρ ∘ ftlCellPos x := by
  ext z; change ftlStep ρ x z = ftlExtDensity ρ (ftlCellPos x z)
  by_cases hz : z ∈ Set.Ico (x 0) (x ⟨n, Nat.lt_succ_self n⟩)
  · obtain ⟨i, hi⟩ := exists_mem_Ico_cell hz
    rw [ftlStep_eq_of_mem_Ico ρ hx hi, ftlCellPos_mem_Ico hx hi,
      ftlExtDensity_val ρ (by simp) (by simp)]
    exact congrArg ρ (Fin.ext (by simp))
  · rw [ftlStep_eq_zero_of_notMem_Ico ρ hx hz]
    rcases lt_or_ge z (x 0) with hlt | hge
    · have hc0 : ftlCellPos x z = 0 := by
        ext; change (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun k _ ↦ not_le.mpr (lt_of_lt_of_le hlt (hx (Fin.zero_le k)))
      rw [hc0, ftlExtDensity_zero]
    · have hlast : x ⟨n, Nat.lt_succ_self n⟩ ≤ z := by by_contra! hlt'; exact hz ⟨hge, hlt'⟩
      have hcn : ftlCellPos x z = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        ext; change (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z).card = n + 1
        have hall : (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ z) = Finset.univ := by
          rw [Finset.filter_eq_self]
          exact fun k _ ↦ (hx (Nat.le_of_lt_succ k.isLt)).trans hlast
        rw [hall, Finset.card_univ, Fintype.card_fin]
      rw [hcn, ftlExtDensity_last]

private lemma eVariationOn_ftlStep {n : ℕ} (ρ : Fin n → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) :
    eVariationOn (ftlStep ρ x) Set.univ = ENNReal.ofReal (ftlDiscreteTV ρ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ftlStep ρ x = fun _ ↦ 0 := by ext z; simp [ftlStep]
    rw [hzero, eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha ▸ hb ▸ rfl),
      ftlDiscreteTV_zero, ENNReal.ofReal_zero]
  · apply le_antisymm
    · let uFin : ℕ → Fin (n + 2) := fun j ↦ ⟨min j (n + 1), by omega⟩
      have huFin_mono : Monotone uFin := fun a b hab ↦ Fin.mk_le_mk.mpr (min_le_min_right _ hab)
      have huFin_univ : uFin '' Set.Iic (n + 1) = Set.univ := by
        ext k; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨k.val, Nat.le_of_lt_succ k.isLt, ?_⟩⟩
        ext; exact min_eq_left (Nat.le_of_lt_succ k.isLt)
      calc
        eVariationOn (ftlStep ρ x) Set.univ
            = eVariationOn (ftlExtDensity ρ ∘ ftlCellPos x) Set.univ := by
              rw [ftlStep_eq_ftlExtDensity_comp ρ hx.monotone]
        _ ≤ eVariationOn (ftlExtDensity ρ) (ftlCellPos x '' Set.univ) :=
              eVariationOn.comp_le_of_monotoneOn _ _ ((monotone_ftlCellPos x).monotoneOn _)
                (Set.mapsTo_image _ _)
        _ ≤ eVariationOn (ftlExtDensity ρ) Set.univ := eVariationOn.mono _ (Set.subset_univ _)
        _ = eVariationOn (ftlExtDensity ρ) (uFin '' Set.Iic (n + 1)) := by rw [huFin_univ]
        _ = ∑ j ∈ Finset.range (n + 1),
              edist (ftlExtDensity ρ (uFin j)) (ftlExtDensity ρ (uFin (j + 1))) :=
              eVariationOn.image_range_of_monotone _ huFin_mono (n + 1)
        _ = ∑ j : Fin (n + 1),
              ENNReal.ofReal |ftlExtDensity ρ j.succ - ftlExtDensity ρ j.castSucc| := by
              rw [← Fin.sum_univ_eq_sum_range (fun j ↦
                edist (ftlExtDensity ρ (uFin j)) (ftlExtDensity ρ (uFin (j + 1))))]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h0 : uFin j.val = j.castSucc := by ext; simp [uFin]
              have h1 : uFin (j.val + 1) = j.succ := by
                ext; simp [uFin, Nat.min_eq_left (Nat.succ_le_of_lt j.isLt)]
              rw [h0, h1, edist_comm, edist_dist, Real.dist_eq]
        _ = ENNReal.ofReal (ftlDiscreteTV ρ) := by
              rw [ftlDiscreteTV_eq_sum_ftlExtDensity,
                ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    · let y : Fin (n + 2) → ℝ := fun k ↦
        if h0 : k.val = 0 then x 0 - 1
        else if hk : k.val ≤ n then (x ⟨k.val - 1, by omega⟩ + x ⟨k.val, by omega⟩) / 2
        else x ⟨n, Nat.lt_succ_self n⟩ + 1
      have hy_zero : y 0 = x 0 - 1 := by simp [y]
      have hy_last : y ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = x ⟨n, Nat.lt_succ_self n⟩ + 1 := by
        simp [y]
      have hy_mid : ∀ i : Fin n, y ⟨i.val + 1, by omega⟩ = (x i.castSucc + x i.succ) / 2 :=
        fun i ↦ by dsimp only [y]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]; congr 2
      have hy_val : ∀ k : Fin (n + 2), ftlStep ρ x (y k) = ftlExtDensity ρ k := fun k ↦ by
        rcases eq_or_ne k.val 0 with hk0 | hk0
        · rw [show k = 0 from Fin.ext hk0, hy_zero, ftlExtDensity_zero]
          exact ftlStep_eq_zero_of_notMem_Ico ρ hx.monotone fun h ↦ by linarith [h.1]
        · rcases le_or_gt k.val n with hkn | hkn
          · let i : Fin n := ⟨k.val - 1, by omega⟩
            have hyk : y k = (x i.castSucc + x i.succ) / 2 :=
              (show k = ⟨i.val + 1, by omega⟩ from Fin.ext (by simp [i]; omega)) ▸ hy_mid i
            rw [hyk, ftlExtDensity_val ρ (by omega) hkn]
            exact ftlStep_eq_of_mem_Ico ρ hx.monotone
              ⟨by linarith [hx i.castSucc_lt_succ], by linarith [hx i.castSucc_lt_succ]⟩
          · have hklt : k.val < n + 2 := k.isLt
            rw [show k = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext (by dsimp; omega),
              hy_last, ftlExtDensity_last]
            exact ftlStep_eq_zero_of_notMem_Ico ρ hx.monotone fun h ↦ by linarith [h.2]
      have hy_strict : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        rcases eq_or_ne k.val 0 with hk0 | hk0
        · let i0 : Fin n := ⟨0, hn⟩
          rw [show k.castSucc = 0 from Fin.ext hk0, hy_zero,
            show k.succ = ⟨i0.val + 1, by omega⟩ from Fin.ext (by simp [i0, hk0]), hy_mid i0]
          linarith [hx i0.castSucc_lt_succ, show x i0.castSucc = x 0 from congrArg x (Fin.ext rfl)]
        · rcases lt_or_ge k.val n with hkn | hkn
          · let i1 : Fin n := ⟨k.val - 1, by omega⟩; let i2 : Fin n := ⟨k.val, hkn⟩
            rw [show k.castSucc = ⟨i1.val + 1, by omega⟩ from Fin.ext (by simp [i1]; omega),
              show k.succ = ⟨i2.val + 1, by omega⟩ from Fin.ext (by simp [i2]),
              hy_mid i1, hy_mid i2]
            have heq : i1.succ = i2.castSucc := Fin.ext (by simp [i1, i2]; omega)
            linarith [hx i1.castSucc_lt_succ, hx i2.castSucc_lt_succ, congrArg x heq]
          · have hk_eq_n : k.val = n := by omega
            let im : Fin n := ⟨n - 1, by omega⟩
            rw [show k.castSucc = ⟨im.val + 1, by omega⟩ from Fin.ext (by simp [im]; omega),
              show k.succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext (by simp [hk_eq_n]),
              hy_mid im, hy_last]
            have him : im.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp [im]; omega)
            linarith [hx im.castSucc_lt_succ, congrArg x him]
      let yNat : ℕ → ℝ := fun j ↦ y ⟨min j (n + 1), by omega⟩
      have hyNat_mono : Monotone yNat := fun _ _ hab ↦
        hy_strict.monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hab))
      calc
        ENNReal.ofReal (ftlDiscreteTV ρ)
            = ∑ j : Fin (n + 1), ENNReal.ofReal |ftlExtDensity ρ j.succ -
                ftlExtDensity ρ j.castSucc| := by
              rw [ftlDiscreteTV_eq_sum_ftlExtDensity,
                ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        _ = ∑ j ∈ Finset.range (n + 1),
              edist (ftlStep ρ x (yNat (j + 1))) (ftlStep ρ x (yNat j)) := by
              rw [← Fin.sum_univ_eq_sum_range (fun j ↦
                edist (ftlStep ρ x (yNat (j + 1))) (ftlStep ρ x (yNat j)))]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h0 : yNat j.val = y j.castSucc := by dsimp only [yNat]; congr 1; ext; simp
              have h1 : yNat (j.val + 1) = y j.succ := by
                dsimp only [yNat]; congr 1; ext; simp [Nat.min_eq_left (Nat.succ_le_of_lt j.isLt)]
              rw [h0, h1, hy_val, hy_val, edist_dist, Real.dist_eq]
        _ ≤ eVariationOn (ftlStep ρ x) Set.univ :=
              eVariationOn.sum_le hyNat_mono (fun _ ↦ Set.mem_univ _)

/-- Exact identification of the pointwise total variation of the piecewise constant Eulerian
density `ftlEulerianDensity w x` on `ℝ` with
`ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity w x))`. -/
theorem eVariationOn_ftlEulerianDensity {n : ℕ} {w : Fin n → ℝ} {x : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hx : StrictMono x) :
    eVariationOn (ftlEulerianDensity w x) Set.univ =
      ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity w x)) := by
  have hpos : ∀ i, 0 < ftlDiscreteDensity w x i := fun i ↦
    ftlDiscreteDensity_pos (hw i) (hx i.castSucc_lt_succ)
  change eVariationOn (ftlStep (ftlDiscreteDensity w x) x) Set.univ = _
  simpa only [abs_of_pos (hpos _)] using eVariationOn_ftlStep (ftlDiscreteDensity w x) hx

end DiscreteTV

/-! ### 2. Total Variation Diminishing Property -/

section TVD

private lemma ftlDiscreteTV_convex_step_le {n : ℕ} {a b c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 0 ≤ c i ∧ c i ≤ 1)
    (hb : ∀ i : Fin n, b i = (1 - c i) * a i + c i * ftlExtDensity a ⟨i.val + 2, by omega⟩) :
    ftlDiscreteTV b ≤ ftlDiscreteTV a := by
  let A : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then ftlExtDensity a ⟨k, hk⟩ else 0
  let B : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then ftlExtDensity b ⟨k, hk⟩ else 0
  let d : ℕ → ℝ := fun k ↦ if h0 : 0 < k then if hk : k ≤ n then c ⟨k - 1, by omega⟩ else 0 else 0
  have hd_bounds : ∀ k : ℕ, 0 ≤ d k ∧ d k ≤ 1 := fun k ↦ by
    dsimp only [d]; split_ifs
    · exact hc ⟨k - 1, by omega⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hd0 : d 0 = 0 := by simp [d]
  have hd_last : d (n + 1) = 0 := by simp [d]
  have hB_eq : ∀ k : ℕ, k ≤ n + 1 → B k = (1 - d k) * A k + d k * A (k + 1) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [A, B, ftlExtDensity_zero, hd0]
    · rcases le_or_gt k n with hkn | hkn
      · let i : Fin n := ⟨k - 1, by omega⟩
        have hBk : B k = b i := by
          dsimp only [B]; rw [dite_eq_left (by omega : k < n + 2),
            ftlExtDensity_val b (by simp; omega) (by simp; omega)]
        have hAk : A k = a i := by
          dsimp only [A]; rw [dite_eq_left (by omega : k < n + 2),
            ftlExtDensity_val a (by simp; omega) (by simp; omega)]
        have hAk1 : A (k + 1) = ftlExtDensity a ⟨i.val + 2, by omega⟩ := by
          dsimp only [A]; rw [dite_eq_left (by omega : k + 1 < n + 2)]
          congr 1; ext; simp [i]; omega
        have hdk : d k = c i := by
          dsimp only [d]; rw [dite_eq_left (by omega : 0 < k), dite_eq_left hkn]
        rw [hBk, hAk, hAk1, hdk, hb i]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        simp only [B, A, dite_eq_left (Nat.lt_succ_self (n + 1)), ftlExtDensity_last, hd_last]; ring
  have hstep : ∀ k : ℕ, k ≤ n →
      |B (k + 1) - B k| ≤ (1 - d k) * |A (k + 1) - A k| + d (k + 1) * |A (k + 2) - A (k + 1)| :=
    fun k hk ↦ by
      rw [hB_eq (k + 1) (by omega), hB_eq k (by omega),
        show ((1 - d (k + 1)) * A (k + 1) + d (k + 1) * A (k + 2)) -
            ((1 - d k) * A k + d k * A (k + 1)) =
          (1 - d k) * (A (k + 1) - A k) + d (k + 1) * (A (k + 2) - A (k + 1)) by ring]
      have h1 : 0 ≤ 1 - d k := sub_nonneg.mpr (hd_bounds k).2
      have h2 : 0 ≤ d (k + 1) := (hd_bounds (k + 1)).1
      calc
        |(1 - d k) * (A (k + 1) - A k) + d (k + 1) * (A (k + 2) - A (k + 1))|
            ≤ |(1 - d k) * (A (k + 1) - A k)| + |d (k + 1) * (A (k + 2) - A (k + 1))| :=
              abs_add_le _ _
        _ = (1 - d k) * |A (k + 1) - A k| + d (k + 1) * |A (k + 2) - A (k + 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  have hsum_shift : ∑ k ∈ Finset.range (n + 1), d (k + 1) * |A (k + 2) - A (k + 1)| =
      ∑ k ∈ Finset.range (n + 1), d k * |A (k + 1) - A k| := by
    calc
      ∑ k ∈ Finset.range (n + 1), d (k + 1) * |A (k + 2) - A (k + 1)|
          = ∑ k ∈ Finset.range n, d (k + 1) * |A (k + 2) - A (k + 1)| +
              d (n + 1) * |A (n + 2) - A (n + 1)| := Finset.sum_range_succ _ n
      _ = ∑ k ∈ Finset.range n, d (k + 1) * |A (k + 2) - A (k + 1)| + d 0 * |A 1 - A 0| := by
              rw [hd_last, hd0, zero_mul, zero_mul]
      _ = _ := (Finset.sum_range_succ' (fun k ↦ d k * |A (k + 1) - A k|) n).symm
  have htv_eq : ∀ (ρ : Fin n → ℝ) (F : ℕ → ℝ),
      (∀ (k : ℕ) (hk : k < n + 2), F k = ftlExtDensity ρ ⟨k, hk⟩) →
      ftlDiscreteTV ρ = ∑ k ∈ Finset.range (n + 1), |F (k + 1) - F k| := fun ρ F hF ↦ by
    rw [ftlDiscreteTV_eq_sum_ftlExtDensity, ← Fin.sum_univ_eq_sum_range (fun k ↦ |F (k + 1) - F k|)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt; rw [hF (j.val + 1) (by omega), hF j.val (by omega)]; rfl
  rw [htv_eq b B (fun _ hk ↦ dite_eq_left hk), htv_eq a A (fun _ hk ↦ dite_eq_left hk)]
  calc
    ∑ k ∈ Finset.range (n + 1), |B (k + 1) - B k|
        ≤ ∑ k ∈ Finset.range (n + 1),
            ((1 - d k) * |A (k + 1) - A k| + d (k + 1) * |A (k + 2) - A (k + 1)|) :=
          Finset.sum_le_sum fun k hk ↦ hstep k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = ∑ k ∈ Finset.range (n + 1), (1 - d k) * |A (k + 1) - A k| +
          ∑ k ∈ Finset.range (n + 1), d (k + 1) * |A (k + 2) - A (k + 1)| := Finset.sum_add_distrib
    _ = ∑ k ∈ Finset.range (n + 1), ((1 - d k) * |A (k + 1) - A k| + d k * |A (k + 1) - A k|) := by
          rw [hsum_shift, ← Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.range (n + 1), |A (k + 1) - A k| := Finset.sum_congr rfl fun _ _ ↦ by ring

private def ftlDensityDeriv {n : ℕ} (v : ℝ → ℝ) (w : Fin n → ℝ) (ρ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  -(ρ i) ^ 2 / w i * (v (ftlExtDensity ρ ⟨i.val + 2, by omega⟩) - v (ρ i))

private lemma hasDerivAt_ftlDiscreteDensity_eq {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j)
    (hx₀ : StrictMono x₀) {τ : ℝ} (hτ : 0 ≤ τ) (i : Fin n) :
    HasDerivAt (fun s ↦ ftlDiscreteDensity w (ftlTraj v vMax w x₀ s) i)
      (ftlDensityDeriv v w (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)) i) τ := by
  have hd := hasDerivAt_ftlDiscreteDensity hv hw hx₀ hτ i
  convert hd using 2; dsimp only [ftlDensityDeriv]; congr 2
  by_cases hlt : i.val + 1 < n
  · rw [dite_eq_left hlt]; congr 1; rw [ftlExtDensity_val _ (by simp) (by simp; omega)]; rfl
  · rw [dite_eq_right hlt, ← hv.zero_eq]; congr 1
    rw [show (⟨i.val + 2, by omega⟩ : Fin (n + 2)) = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from
      Fin.ext (by simp; omega), ftlExtDensity_last]

private lemma continuousOn_ftlDiscreteDensity {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) (i : Fin n) :
    ContinuousOn (fun τ ↦ ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i) (Set.Ici 0) :=
  continuousOn_const.div
    ((((continuous_apply i.succ).comp (continuous_ftlTraj v vMax w x₀)).sub
      ((continuous_apply i.castSucc).comp (continuous_ftlTraj v vMax w x₀))).continuousOn)
    fun _ hτ ↦ (sub_pos.mpr (strictMono_ftlTraj hv hw hx₀ hτ i.castSucc_lt_succ)).ne'

private lemma continuousOn_ftlExtDensity_next {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) (i : Fin n) :
    ContinuousOn
      (fun τ ↦ ftlExtDensity (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ))
        ⟨i.val + 2, by omega⟩) (Set.Ici 0) := by
  by_cases hlt : i.val + 1 < n
  · exact (continuousOn_ftlDiscreteDensity hv hw hx₀ ⟨i.val + 1, hlt⟩).congr fun _ _ ↦ by
      dsimp only; rw [ftlExtDensity_val _ (by simp) (by simp; omega)]; rfl
  · have hlast : (⟨i.val + 2, by omega⟩ : Fin (n + 2)) = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
      Fin.ext (by simp; omega)
    exact continuousOn_const.congr fun _ _ ↦ by dsimp only; rw [hlast, ftlExtDensity_last]

private lemma continuousOn_ftlDensityDeriv {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) (i : Fin n) :
    ContinuousOn (fun τ ↦ ftlDensityDeriv v w (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)) i)
      (Set.Ici 0) := by
  have hρi := continuousOn_ftlDiscreteDensity hv hw hx₀ i
  have hv_i := hv.continuousOn.comp hρi
    fun _ hτ ↦ (ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ i).le
  have hv_next := hv.continuousOn.comp (continuousOn_ftlExtDensity_next hv hw hx₀ i) fun _ hτ ↦ by
    dsimp only [ftlExtDensity]; split_ifs
    · exact (ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ _).le
    · exact le_rfl
  exact ((hρi.pow 2).neg.div_const (w i)).mul (hv_next.sub hv_i)

private lemma ftlDiscreteTV_euler_step_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {K : ℝ≥0}
    (hK : LipschitzOnWith K v (Set.Icc 0 (ftlMaxInitialDensity hn w x₀)))
    {τ h : ℝ} (hτ : 0 ≤ τ) (hh0 : 0 ≤ h)
    (hh : h ≤ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i : Fin n ↦ w i / ((ftlMaxInitialDensity hn w x₀) ^ 2 * ((K : ℝ) + 1))) :
    let ρ := ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)
    ftlDiscreteTV (fun i ↦ ρ i + h * ftlDensityDeriv v w ρ i) ≤ ftlDiscreteTV ρ := by
  intro ρ; let M : ℝ := ftlMaxInitialDensity hn w x₀
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hρ_mem : ∀ k : Fin (n + 2), ftlExtDensity ρ k ∈ Set.Icc 0 M := fun k ↦ by
    dsimp only [ftlExtDensity]; split_ifs
    · exact ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ _).le,
        ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ _⟩
    · exact ⟨le_rfl, hM.le⟩
  let c : Fin n → ℝ := fun i ↦
    let ρNext := ftlExtDensity ρ ⟨i.val + 2, by omega⟩
    if ρNext = ρ i then 0 else h * ((ρ i) ^ 2 / w i) * (-(v ρNext - v (ρ i)) / (ρNext - ρ i))
  have hc_bounds : ∀ i : Fin n, 0 ≤ c i ∧ c i ≤ 1 := fun i ↦ by
    dsimp only [c]; set ρNext := ftlExtDensity ρ ⟨i.val + 2, by omega⟩
    have hρi_mem : ρ i ∈ Set.Icc 0 M :=
      ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ i).le,
        ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ i⟩
    have hρN_mem : ρNext ∈ Set.Icc 0 M := hρ_mem ⟨i.val + 2, by omega⟩
    by_cases heq : ρNext = ρ i
    · rw [ite_eq_left heq]; exact ⟨le_rfl, zero_le_one⟩
    · rw [ite_eq_right heq]
      have hfac_nn : 0 ≤ h * ((ρ i) ^ 2 / w i) :=
        mul_nonneg hh0 (div_nonneg (sq_nonneg _) (hw i).le)
      have hquot_nn : 0 ≤ -(v ρNext - v (ρ i)) / (ρNext - ρ i) := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact div_nonneg_of_nonpos (by linarith [hv.antitoneOn hρN_mem.1 hρi_mem.1 hlt.le])
            (by linarith)
        · exact div_nonneg (by linarith [hv.antitoneOn hρi_mem.1 hρN_mem.1 hgt.le]) (by linarith)
      refine ⟨mul_nonneg hfac_nn hquot_nn, ?_⟩
      have hlip : |v ρNext - v (ρ i)| ≤ (K : ℝ) * |ρNext - ρ i| := by
        simpa only [Real.dist_eq] using hK.dist_le_mul ρNext hρN_mem (ρ i) hρi_mem
      have hpos_d : 0 < |ρNext - ρ i| := abs_pos.mpr (sub_ne_zero.mpr heq)
      have hq_le : -(v ρNext - v (ρ i)) / (ρNext - ρ i) ≤ (K : ℝ) := by
        calc
          -(v ρNext - v (ρ i)) / (ρNext - ρ i) ≤ |-(v ρNext - v (ρ i)) / (ρNext - ρ i)| :=
            le_abs_self _
          _ = |v ρNext - v (ρ i)| / |ρNext - ρ i| := by rw [abs_div, abs_neg]
          _ ≤ ((K : ℝ) * |ρNext - ρ i|) / |ρNext - ρ i| := div_le_div_of_nonneg_right hlip hpos_d.le
          _ = (K : ℝ) := mul_div_cancel_right₀ _ hpos_d.ne'
      have hhi : h ≤ w i / (M ^ 2 * ((K : ℝ) + 1)) :=
        hh.trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hρsq : (ρ i) ^ 2 ≤ M ^ 2 := by nlinarith [hρi_mem.1, hρi_mem.2]
      have hden_pos : 0 < M ^ 2 * ((K : ℝ) + 1) := mul_pos (sq_pos_of_pos hM) (by positivity)
      have hfac_le : h * ((ρ i) ^ 2 / w i) ≤ 1 / ((K : ℝ) + 1) := by
        calc
          h * ((ρ i) ^ 2 / w i) ≤ (w i / (M ^ 2 * ((K : ℝ) + 1))) * (M ^ 2 / w i) :=
            mul_le_mul hhi (div_le_div_of_nonneg_right hρsq (hw i).le)
              (div_nonneg (sq_nonneg _) (hw i).le) (div_nonneg (hw i).le hden_pos.le)
          _ = 1 / ((K : ℝ) + 1) := by field_simp [(hw i).ne', hM.ne']
      calc
        h * ((ρ i) ^ 2 / w i) * (-(v ρNext - v (ρ i)) / (ρNext - ρ i))
            ≤ (1 / ((K : ℝ) + 1)) * (K : ℝ) := mul_le_mul hfac_le hq_le hquot_nn (by positivity)
        _ = (K : ℝ) / ((K : ℝ) + 1) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb_eq : ∀ i : Fin n, ρ i + h * ftlDensityDeriv v w ρ i =
      (1 - c i) * ρ i + c i * ftlExtDensity ρ ⟨i.val + 2, by omega⟩ := fun i ↦ by
    dsimp only [c, ftlDensityDeriv]; set ρNext := ftlExtDensity ρ ⟨i.val + 2, by omega⟩
    by_cases heq : ρNext = ρ i
    · rw [ite_eq_left heq, heq, sub_self, mul_zero, mul_zero, add_zero]; ring
    · rw [ite_eq_right heq]; field_simp [sub_ne_zero.mpr heq, (hw i).ne']; ring
  exact ftlDiscreteTV_convex_step_le hc_bounds hb_eq

/-- Total variation diminishing (TVD) property for the weighted Follow-the-Leader system: along
any global trajectory with `0 < n`, `t ↦ ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj ... t))` is
antitone on `[0, ∞)`. -/
theorem ftlDiscreteTV_antitone {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj v vMax w x₀ t)) ≤
      ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj v vMax w x₀ s)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  let M : ℝ := ftlMaxInitialDensity hn w x₀
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  obtain ⟨K, hK⟩ := hv.lipschitzOnWith_Icc (a := 0) (b := M) le_rfl
  let ρ : ℝ → Fin n → ℝ := fun τ ↦ ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)
  let ρ' : ℝ → Fin n → ℝ := fun τ ↦ ftlDensityDeriv v w (ρ τ)
  let h₀ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun i : Fin n ↦ w i / (M ^ 2 * ((K : ℝ) + 1))
  have hh₀ : 0 < h₀ :=
    fin_inf'_pos hn _ fun i ↦ div_pos (hw i) (mul_pos (sq_pos_of_pos hM) (by positivity))
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let ε₀ : ℝ := ε / (2 * (n : ℝ) * (t - s) + 1)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  have hunif : ∀ i : Fin n, ∃ δ > 0, ∀ τ₁ ∈ Set.Icc s t, ∀ τ₂ ∈ Set.Icc s t,
      |τ₂ - τ₁| < δ → |ρ' τ₂ i - ρ' τ₁ i| ≤ ε₀ := fun i ↦ by
    have hu := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous
      ((continuousOn_ftlDensityDeriv hv hw hx₀ i).mono fun _ (h : _ ∈ Set.Icc s t) ↦ hs.trans h.1)
    rw [Metric.uniformContinuousOn_iff] at hu; obtain ⟨δ, hδ, hdist⟩ := hu ε₀ hε₀
    exact ⟨δ, hδ, fun τ₁ hτ₁ τ₂ hτ₂ hltδ ↦
      (hdist τ₂ hτ₂ τ₁ hτ₁ (by simpa only [Real.dist_eq] using hltδ)).le⟩
  choose δ hδ_pos hδ_bound using hunif
  let δmin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δ
  have hδmin_pos : 0 < δmin := fin_inf'_pos hn δ hδ_pos
  let η : ℝ := min h₀ δmin
  have hη_pos : 0 < η := lt_min hh₀ hδmin_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / η)
  have hN_pos : 0 < N := by
    by_contra! hN0; have : N = 0 := Nat.le_zero.mp hN0; subst this
    linarith [div_pos (sub_pos.mpr hlt) hη_pos]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (t - s) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hN_real
  have hh_lt_η : h < η :=
    (div_lt_iff₀ hN_real).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη_pos).mp hN)
  have hh_le_h₀ : h ≤ h₀ := hh_lt_η.le.trans (min_le_left _ _)
  have hh_lt_δmin : h < δmin := hh_lt_η.trans_le (min_le_right _ _)
  have hstep_tv : ∀ τ : ℝ, s ≤ τ → τ + h ≤ t →
      ftlDiscreteTV (ρ (τ + h)) ≤ ftlDiscreteTV (ρ τ) + 2 * (n : ℝ) * ε₀ * h := by
    intro τ hτs hτt; have hτ0 : 0 ≤ τ := hs.trans hτs
    have hEuler := ftlDiscreteTV_euler_step_le hn hv hw hx₀ hK hτ0 hh_pos.le hh_le_h₀
    have herr : ∀ i : Fin n, |ρ (τ + h) i - (ρ τ i + h * ρ' τ i)| ≤ ε₀ * h := fun i ↦ by
      let g : ℝ → ℝ := fun σ ↦ ρ σ i - σ * ρ' τ i
      have hderiv : ∀ σ ∈ Set.Icc τ (τ + h),
          HasDerivWithinAt g (ρ' σ i - ρ' τ i) (Set.Icc τ (τ + h)) σ := fun σ hσ ↦ by
        have h1 := hasDerivAt_ftlDiscreteDensity_eq hv hw hx₀ (hτ0.trans hσ.1) i
        have h2 : HasDerivAt (fun u : ℝ ↦ u * ρ' τ i) (ρ' τ i) σ := by
          simpa only [one_mul] using (hasDerivAt_id' σ).mul_const (ρ' τ i)
        exact (h1.fun_sub h2).hasDerivWithinAt
      have hbound : ∀ σ ∈ Set.Icc τ (τ + h), ‖ρ' σ i - ρ' τ i‖ ≤ ε₀ := fun σ hσ ↦ by
        have hdiff_lt : |σ - τ| < δ i :=
          (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).trans_lt
            (hh_lt_δmin.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
        exact hδ_bound i τ ⟨hτs, (le_add_of_nonneg_right hh_pos.le).trans hτt⟩ σ
          ⟨hτs.trans hσ.1, hσ.2.trans hτt⟩ hdiff_lt
      have hmvt := (convex_Icc τ (τ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (left_mem_Icc.mpr (le_add_of_nonneg_right hh_pos.le))
        (right_mem_Icc.mpr (le_add_of_nonneg_right hh_pos.le))
      have hg_diff : g (τ + h) - g τ = ρ (τ + h) i - (ρ τ i + h * ρ' τ i) := by dsimp [g]; ring
      have hnorm_t : ‖(τ + h) - τ‖ = h := by rw [add_sub_cancel_left, Real.norm_of_nonneg hh_pos.le]
      rwa [hg_diff, hnorm_t, Real.norm_eq_abs] at hmvt
    have hsum_err : ∑ i : Fin n, |ρ (τ + h) i - (ρ τ i + h * ρ' τ i)| ≤ (n : ℝ) * (ε₀ * h) :=
      (Finset.sum_le_sum fun i _ ↦ herr i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    calc
      ftlDiscreteTV (ρ (τ + h)) ≤ ftlDiscreteTV (fun i ↦ ρ τ i + h * ρ' τ i) +
          2 * ∑ i : Fin n, |ρ (τ + h) i - (ρ τ i + h * ρ' τ i)| := ftlDiscreteTV_sub_le _ _
      _ ≤ ftlDiscreteTV (ρ τ) + 2 * ((n : ℝ) * (ε₀ * h)) := by gcongr
      _ = ftlDiscreteTV (ρ τ) + 2 * (n : ℝ) * ε₀ * h := by ring
  have hind : ∀ k : ℕ, k ≤ N → ftlDiscreteTV (ρ (s + (k : ℝ) * h)) ≤
      ftlDiscreteTV (ρ s) + (k : ℝ) * (2 * (n : ℝ) * ε₀ * h) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hks : s ≤ s + (k : ℝ) * h :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
      have hkt : s + (k : ℝ) * h + h ≤ t := by
        have hle : ((k : ℝ) + 1) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
        have hNh : (N : ℝ) * h = t - s := mul_div_cancel₀ _ hN_real.ne'; linarith
      have h1 := hstep_tv (s + (k : ℝ) * h) hks hkt; have h2 := ih (Nat.le_of_succ_le hk)
      rw [show s + ((k + 1 : ℕ) : ℝ) * h = s + (k : ℝ) * h + h by push_cast; ring]
      push_cast; linarith
  have hN_bound := hind N le_rfl
  rw [show s + (N : ℝ) * h = t by rw [mul_div_cancel₀ _ hN_real.ne']; ring,
    show (N : ℝ) * (2 * (n : ℝ) * ε₀ * h) = 2 * (n : ℝ) * (t - s) * ε₀ by
      calc
        _ = 2 * (n : ℝ) * ε₀ * ((N : ℝ) * h) := by ring
        _ = 2 * (n : ℝ) * (t - s) * ε₀ := by rw [mul_div_cancel₀ _ hN_real.ne']; ring] at hN_bound
  have hε_lt : 2 * (n : ℝ) * (t - s) * ε₀ < ε := by
    dsimp only [ε₀]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ) * (t - s) + 1)]; linarith
  exact hN_bound.trans_lt (by linarith)

/-- Total variation at any time `t ≥ 0` is bounded above by the initial discrete total variation. -/
theorem ftlDiscreteTV_le_init {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj v vMax w x₀ t)) ≤
      ftlDiscreteTV (ftlDiscreteDensity w x₀) := by
  simpa only [ftlTraj_zero] using ftlDiscreteTV_antitone hn hv hw hx₀ le_rfl ht

end TVD

/-! ### 3. Initial Cell-Average Variation Bound -/

section InitialTVBound

private def listTV : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => |b - a| + listTV (b :: rest)

private def NoMonoTriple : List ℝ → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | u :: v :: w :: rest =>
      ¬ ((u ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ u)) ∧ NoMonoTriple (v :: w :: rest)

private lemma exists_drop_of_not_noMonoTriple {α : Type*} (f : α → ℝ) (b₀ : ℝ) :
    ∀ (M : List α) (a₀ : ℝ), ¬ NoMonoTriple (a₀ :: (M.map f ++ [b₀])) →
      ∃ M₁ : List α, ∃ t : α, ∃ M₂ : List α, M = M₁ ++ t :: M₂ ∧
        listTV (a₀ :: ((M₁ ++ M₂).map f ++ [b₀])) = listTV (a₀ :: (M.map f ++ [b₀]))
  | [], _, h => by simp [NoMonoTriple] at h
  | x :: M', a₀, h => by
    obtain ⟨c, rest, hrest⟩ := List.exists_cons_of_ne_nil (by simp : (M'.map f ++ [b₀]) ≠ [])
    have hL : a₀ :: ((x :: M').map f ++ [b₀]) = a₀ :: f x :: c :: rest := by simp [hrest]
    rw [hL, NoMonoTriple] at h
    by_cases hmono : (a₀ ≤ f x ∧ f x ≤ c) ∨ (c ≤ f x ∧ f x ≤ a₀)
    · refine ⟨[], x, M', rfl, ?_⟩
      rw [List.nil_append, List.map_cons, List.cons_append, hrest]
      simp only [listTV]
      have habs : |c - a₀| = |f x - a₀| + |c - f x| := by
        rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans h2)), abs_of_nonneg (sub_nonneg.mpr h1),
            abs_of_nonneg (sub_nonneg.mpr h2)]; ring
        · rw [abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)), abs_of_nonpos (sub_nonpos.mpr h2),
            abs_of_nonpos (sub_nonpos.mpr h1)]; ring
      linarith
    · have hsub : ¬ NoMonoTriple (f x :: (M'.map f ++ [b₀])) := fun hbad ↦
        h ⟨hmono, by simpa [hrest] using hbad⟩
      obtain ⟨M₁, t, M₂, hMeq, htv⟩ := exists_drop_of_not_noMonoTriple f b₀ M' (f x) hsub
      refine ⟨x :: M₁, t, M₂, by simp [hMeq], ?_⟩
      obtain ⟨c1, r1, hr1⟩ :=
        List.exists_cons_of_ne_nil (by simp : ((M₁ ++ M₂).map f ++ [b₀]) ≠ [])
      have hL1 : a₀ :: ((x :: M₁ ++ M₂).map f ++ [b₀]) = a₀ :: f x :: c1 :: r1 := by
        change a₀ :: (f x :: ((M₁ ++ M₂).map f ++ [b₀])) = _; rw [hr1]
      rw [hL1, hL]; simp only [listTV]
      have htveq : |c1 - f x| + listTV (c1 :: r1) = |c - f x| + listTV (c :: rest) := by
        have htv' := htv; rw [hr1, hrest] at htv'; exact htv'
      linarith

private lemma exists_sublist_noMonoTriple {α : Type*} (f : α → ℝ) (a₀ b₀ : ℝ) :
    ∀ m : ℕ, ∀ M : List α, M.length ≤ m →
      ∃ M' : List α, List.Sublist M' M ∧ NoMonoTriple (a₀ :: (M'.map f ++ [b₀])) ∧
        listTV (a₀ :: (M'.map f ++ [b₀])) = listTV (a₀ :: (M.map f ++ [b₀]))
  | 0, M, hm => by
    have hM : M = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hm)
    subst hM; exact ⟨[], List.Sublist.refl _, trivial, rfl⟩
  | m + 1, M, hm => by
    by_cases hno : NoMonoTriple (a₀ :: (M.map f ++ [b₀]))
    · exact ⟨M, List.Sublist.refl _, hno, rfl⟩
    · obtain ⟨M₁, t, M₂, rfl, htv⟩ := exists_drop_of_not_noMonoTriple f b₀ M a₀ hno
      have hlen : (M₁ ++ M₂).length ≤ m := by
        simp only [List.length_append, List.length_cons] at hm ⊢; omega
      obtain ⟨M', hsub, hno', htv'⟩ := exists_sublist_noMonoTriple f a₀ b₀ m (M₁ ++ M₂) hlen
      exact ⟨M', hsub.trans ((List.Sublist.refl M₁).append (List.sublist_cons_self t M₂)),
        hno', htv'.trans htv⟩

private lemma listTV_eq_sum_get :
    ∀ (L : List ℝ) (_ : 1 ≤ L.length),
      listTV L = ∑ j : Fin (L.length - 1), |L[j.val + 1] - L[j.val]|
  | [], hL => by simp at hL
  | [_], _ => by simp [listTV]
  | a :: b :: rest, _ => by
    rw [listTV, listTV_eq_sum_get (b :: rest) (by simp)]
    let g : Fin ((b :: rest).length - 1 + 1) → ℝ := fun j ↦
      |(a :: b :: rest)[j.val + 1]'(by simp; omega) - (a :: b :: rest)[j.val]'(by simp)|
    have hg : (∑ j : Fin ((a :: b :: rest).length - 1),
        |(a :: b :: rest)[j.val + 1] - (a :: b :: rest)[j.val]|) =
        ∑ j : Fin ((b :: rest).length - 1 + 1), g j :=
      Finset.sum_bij (fun j _ ↦ ⟨j.val, by have := j.isLt; simp at this ⊢; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ Fin.ext (by simpa using Fin.mk.inj hab))
        (fun j _ ↦ ⟨⟨j.val, by have := j.isLt; simp at this ⊢; omega⟩,
          Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hg, Fin.sum_univ_succ]; congr 1

private lemma noMonoTriple_get :
    ∀ (L : List ℝ) (k : ℕ) (hk : k + 2 < L.length), NoMonoTriple L →
      ¬ ((L[k] ≤ L[k + 1] ∧ L[k + 1] ≤ L[k + 2]) ∨ (L[k + 2] ≤ L[k + 1] ∧ L[k + 1] ≤ L[k]))
  | [], _, hk, _ => by simp at hk
  | [_], _, hk, _ => by simp at hk
  | [_, _], _, hk, _ => by simp at hk
  | _ :: _ :: _ :: _, 0, _, h => h.1
  | _ :: v :: w :: rest, k + 1, hk, h =>
      noMonoTriple_get (v :: w :: rest) k (by simp at hk ⊢; omega) h.2

private lemma noMonoTriple_gap_le {r : ℕ} {a b : Fin (r + 2) → ℝ}
    (hb0 : b 0 = a 0)
    (hbr : b ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ = a ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)
    (halt : ∀ (k : Fin (r + 2)) (_ : 1 ≤ k.val) (hr : k.val ≤ r),
      (a ⟨k.val - 1, by omega⟩ < a k ∧ a ⟨k.val + 1, by omega⟩ < a k ∧ a k ≤ b k) ∨
      (a k < a ⟨k.val - 1, by omega⟩ ∧ a k < a ⟨k.val + 1, by omega⟩ ∧ b k ≤ a k))
    (j : Fin (r + 1)) :
    |a j.succ - a j.castSucc| ≤ |b j.succ - b j.castSucc| := by
  have hj := j.isLt
  have hcs : (⟨(j.castSucc : Fin (r + 2)).val + 1, by simp; omega⟩ : Fin (r + 2)) = j.succ :=
    Fin.ext (by simp)
  have hsp : (⟨(j.succ : Fin (r + 2)).val - 1, by simp; omega⟩ : Fin (r + 2)) = j.castSucc :=
    Fin.ext (by simp)
  rcases lt_trichotomy (a j.castSucc) (a j.succ) with hlt | heq | hgt
  · have hL : b j.castSucc ≤ a j.castSucc := by
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · rw [show j.castSucc = 0 from Fin.ext hj0, hb0]
      · rcases halt j.castSucc (by simp; omega) (by simp; omega) with ⟨_, hbad, _⟩ | ⟨_, _, hgood⟩
        · rw [hcs] at hbad; linarith
        · exact hgood
    have hR : a j.succ ≤ b j.succ := by
      rcases eq_or_ne (j.val + 1) (r + 1) with hjr | hjr
      · rw [show j.succ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ from Fin.ext hjr, hbr]
      · rcases halt j.succ (by simp) (by simp; omega) with ⟨_, _, hgood⟩ | ⟨hbad, _, _⟩
        · exact hgood
        · rw [hsp] at hbad; linarith
    rw [abs_of_pos (sub_pos.mpr hlt)]
    exact (show a j.succ - a j.castSucc ≤ b j.succ - b j.castSucc by linarith).trans (le_abs_self _)
  · rw [heq, sub_self, abs_zero]; exact abs_nonneg _
  · have hL : a j.castSucc ≤ b j.castSucc := by
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · rw [show j.castSucc = 0 from Fin.ext hj0, hb0]
      · rcases halt j.castSucc (by simp; omega) (by simp; omega) with ⟨_, _, hgood⟩ | ⟨_, hbad, _⟩
        · exact hgood
        · rw [hcs] at hbad; linarith
    have hR : b j.succ ≤ a j.succ := by
      rcases eq_or_ne (j.val + 1) (r + 1) with hjr | hjr
      · rw [show j.succ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ from Fin.ext hjr, hbr]
      · rcases halt j.succ (by simp) (by simp; omega) with ⟨hbad, _, _⟩ | ⟨_, _, hgood⟩
        · rw [hsp] at hbad; linarith
        · exact hgood
    rw [abs_of_neg (sub_neg.mpr hgt), neg_sub, abs_sub_comm]
    exact (show a j.castSucc - a j.succ ≤ b j.castSucc - b j.succ by linarith).trans (le_abs_self _)

/-- Total variation of initial discrete cell densities is bounded above by the pointwise total
variation of any integrable initial profile `ρbar` supported in `[x₀ 0, x₀ n]` matching all
cell integrals. -/
theorem ftlDiscreteTV_init_le_eVariationOn {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {ρbar : ℝ → ℝ} (hx₀ : StrictMono x₀)
    (hsupp : ∀ z ∉ Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩), ρbar z = 0)
    (hint : IntegrableOn ρbar (Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩)) volume)
    (havg : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρbar z = w i) :
    ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity w x₀)) ≤ eVariationOn ρbar Set.univ := by
  let ρ : Fin n → ℝ := ftlDiscreteDensity w x₀
  have hcell_int : ∀ i : Fin n, IntervalIntegrable ρbar volume (x₀ i.castSucc) (x₀ i.succ) :=
    fun i ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le (hx₀ i.castSucc_lt_succ).le).mpr
      (hint.mono_set (Set.Icc_subset_Icc (hx₀.monotone (Fin.zero_le _))
        (hx₀.monotone (Nat.le_of_lt_succ i.succ.isLt))))
  have hwitness : ∀ i : Fin n,
      (∃ z ∈ Set.Ioo (x₀ i.castSucc) (x₀ i.succ), ρbar z ≤ ρ i) ∧
      (∃ z ∈ Set.Ioo (x₀ i.castSucc) (x₀ i.succ), ρ i ≤ ρbar z) := fun i ↦ by
    have hgap : x₀ i.succ - x₀ i.castSucc ≠ 0 := (sub_pos.mpr (hx₀ i.castSucc_lt_succ)).ne'
    have hz1 : ∫ z in x₀ i.castSucc..x₀ i.succ, (ρbar z - ρ i) = 0 := by
      rw [intervalIntegral.integral_sub (hcell_int i) intervalIntegrable_const, havg i,
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [ρ, ftlDiscreteDensity_apply]; rw [mul_div_cancel₀ _ hgap, sub_self]
    have hz2 : ∫ z in x₀ i.castSucc..x₀ i.succ, (ρ i - ρbar z) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcell_int i), havg i,
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [ρ, ftlDiscreteDensity_apply]; rw [mul_div_cancel₀ _ hgap, sub_self]
    constructor
    · by_contra! hgt
      linarith [intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hcell_int i).sub intervalIntegrable_const) (fun z hz ↦ sub_pos.mpr (hgt z hz))
        (hx₀ i.castSucc_lt_succ)]
    · by_contra! hlt
      linarith [intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_const.sub (hcell_int i)) (fun z hz ↦ sub_pos.mpr (hlt z hz))
        (hx₀ i.castSucc_lt_succ)]
  choose zlo hzlo_mem hzlo_le using fun i ↦ (hwitness i).1
  choose zhi hzhi_mem hzhi_ge using fun i ↦ (hwitness i).2
  let M₀ : List (Fin n) := List.finRange n
  obtain ⟨M', hsub, hnoMono, htv_eq⟩ := exists_sublist_noMonoTriple ρ 0 0 M₀.length M₀ le_rfl
  let L : List ℝ := 0 :: (M'.map ρ ++ [0]); have hL_len : L.length = M'.length + 2 := by simp [L]
  let r : ℕ := M'.length
  let a : Fin (r + 2) → ℝ := fun k ↦ L[k.val]'(by rw [hL_len]; exact k.isLt)
  have ha0 : a 0 = 0 := by simp [a, L]
  have ha_last : a ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ = 0 := by simp [a, L, r]
  have hfull_tv : listTV (0 :: (M₀.map ρ ++ [0])) = ftlDiscreteTV ρ := by
    rw [listTV_eq_sum_get _ (by simp [M₀]), ftlDiscreteTV_eq_sum_ftlExtDensity ρ]
    have hlen : (0 :: (M₀.map ρ ++ [0])).length - 1 = n + 1 := by simp [M₀]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (by simpa using Fin.mk.inj hab))
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ ?_
    have hget : ∀ (k : ℕ) (hk : k < n + 2),
        (0 :: (M₀.map ρ ++ [0]))[k]'(by simp [M₀]; omega) = ftlExtDensity ρ ⟨k, hk⟩ := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [ftlExtDensity_zero]
      · rcases le_or_gt k n with hkn | hkn
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hk' : k' < (M₀.map ρ).length := by simp [M₀]; omega
          have hk'n : k' < n := by
            simp only [List.length_map, List.length_finRange, M₀] at hk'; exact hk'
          rw [show (0 :: (M₀.map ρ ++ [0]))[k' + 1]'(by simp [M₀]; omega) =
              (M₀.map ρ)[k']'hk' by simp [List.getElem_append_left hk'],
            List.getElem_map, show M₀[k']'(by simp [M₀]; omega) = ⟨k', hk'n⟩ by simp [M₀],
            ftlExtDensity_val ρ (by simp) (by simp; omega)]
          exact congrArg ρ (Fin.ext (by simp))
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          rw [show (0 :: (M₀.map ρ ++ [0]))[n + 1]'(by simp [M₀]) = 0 by simp [M₀],
            ftlExtDensity_last]
    have hjlt : j.val < n + 1 := by omega
    have hs : (⟨j.val, hjlt⟩ : Fin (n + 1)).succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
    have hc : (⟨j.val, hjlt⟩ : Fin (n + 1)).castSucc = ⟨j.val, by omega⟩ := Fin.ext rfl
    rw [hs, hc, ← hget (j.val + 1) (by omega), ← hget j.val (by omega)]
  let z : Fin (r + 2) → ℝ := fun k ↦
    if hk0 : k.val = 0 then x₀ 0 - 1
    else if hkr : k.val ≤ r then
      let i := M'[k.val - 1]'(by omega); if a ⟨k.val - 1, by omega⟩ < a k then zhi i else zlo i
    else x₀ ⟨n, Nat.lt_succ_self n⟩ + 1
  have hz_zero : z 0 = x₀ 0 - 1 := by simp [z]
  have hz_last : z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ = x₀ ⟨n, Nat.lt_succ_self n⟩ + 1 := by simp [z]
  have hM'_pair : M'.Pairwise (· < ·) := (List.pairwise_lt_finRange n).sublist hsub
  have hz_strict : StrictMono z := by
    have hz_cell : ∀ (j : ℕ) (hj : j < r),
        z ⟨j + 1, by omega⟩ ∈ Set.Ioo (x₀ (M'[j]'hj).castSucc) (x₀ (M'[j]'hj).succ) :=
      fun j hj ↦ by
        dsimp only [z]
        rw [dite_eq_right (by omega : j + 1 ≠ 0), dite_eq_left (by omega : j + 1 ≤ r)]
        split_ifs <;> [exact hzhi_mem _; exact hzlo_mem _]
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [show k.castSucc = 0 from Fin.ext hk0, hz_zero]
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [show k.succ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ from Fin.ext (by simp [hk0, hr0]),
          hz_last]
        have h0n : x₀ 0 < x₀ ⟨n, Nat.lt_succ_self n⟩ := by
          have : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
          rw [this]; exact hx₀ (Fin.mk_lt_mk.mpr hn)
        linarith
      · rw [show k.succ = ⟨0 + 1, by omega⟩ from Fin.ext (by simp [hk0])]
        linarith [(hz_cell 0 hrpos).1, hx₀.monotone (Fin.zero_le (M'[0]'hrpos).castSucc)]
    · rcases lt_or_ge k.val r with hkr | hkr
      · rw [show k.castSucc = ⟨(k.val - 1) + 1, by omega⟩ from Fin.ext (by simp; omega),
          show k.succ = ⟨k.val + 1, by omega⟩ from Fin.ext (by simp)]
        have hlt_ij : M'[k.val - 1]'(by omega) < M'[k.val]'hkr :=
          List.pairwise_iff_getElem.mp hM'_pair (k.val - 1) k.val (by omega) hkr (by omega)
        linarith [(hz_cell (k.val - 1) (by omega)).2, (hz_cell k.val hkr).1,
          hx₀.monotone (Fin.succ_le_castSucc_iff.mpr hlt_ij)]
      · have hk_eq_r : k.val = r := by omega
        have hk_pos : 0 < r := by omega
        rw [show k.castSucc = ⟨(r - 1) + 1, by omega⟩ from Fin.ext (by simp [hk_eq_r]; omega),
          show k.succ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ from Fin.ext (by simp [hk_eq_r]),
          hz_last]
        have hlast : (M'[r - 1]'(by omega)).succ ≤ ⟨n, Nat.lt_succ_self n⟩ := Fin.le_last _
        linarith [(hz_cell (r - 1) (by omega)).2, hx₀.monotone hlast]
  have hb0 : ρbar (z 0) = a 0 := by rw [hz_zero, ha0, hsupp _ fun h ↦ by linarith [h.1]]
  have hbr : ρbar (z ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) = a ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by
    rw [hz_last, ha_last, hsupp _ fun h ↦ by linarith [h.2]]
  have halt : ∀ (k : Fin (r + 2)) (_ : 1 ≤ k.val) (hr : k.val ≤ r),
      (a ⟨k.val - 1, by omega⟩ < a k ∧ a ⟨k.val + 1, by omega⟩ < a k ∧ a k ≤ ρbar (z k)) ∨
      (a k < a ⟨k.val - 1, by omega⟩ ∧ a k < a ⟨k.val + 1, by omega⟩ ∧ ρbar (z k) ≤ a k) := by
    intro k hk1 hkr
    have hnomono := noMonoTriple_get L (k.val - 1) (by rw [hL_len]; omega) hnoMono
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.val ≠ 0)
    have hk'_lt : k' < r := by omega
    have ha_eq : a k = ρ (M'[k.val - 1]'(by omega)) := by
      have hk'_map : k' < (M'.map ρ).length := by simp [r, hk'_lt]
      have hget_k : L[k.val]'(by rw [hL_len]; exact k.isLt) = (M'.map ρ)[k']'hk'_map := by
        simp only [L, hk', List.getElem_cons_succ, List.getElem_append_left hk'_map]
      rw [show a k = L[k.val]'(by rw [hL_len]; exact k.isLt) from rfl, hget_k, List.getElem_map]
      congr 2; omega
    have hzk : z k = if a ⟨k.val - 1, by omega⟩ < a k then zhi (M'[k.val - 1]'(by omega))
        else zlo (M'[k.val - 1]'(by omega)) := by
      dsimp only [z]; rw [dite_eq_right (by omega : k.val ≠ 0), dite_eq_left hkr]
    have hnomono' : ¬ ((a ⟨k.val - 1, by omega⟩ ≤ a k ∧ a k ≤ a ⟨k.val + 1, by omega⟩) ∨
        (a ⟨k.val + 1, by omega⟩ ≤ a k ∧ a k ≤ a ⟨k.val - 1, by omega⟩)) := by
      simpa [a, show (k.val - 1) + 1 = k.val by omega,
        show (k.val - 1) + 2 = k.val + 1 by omega] using hnomono
    rcases lt_trichotomy (a ⟨k.val - 1, by omega⟩) (a k) with h1 | h1 | h1 <;>
      rcases lt_trichotomy (a k) (a ⟨k.val + 1, by omega⟩) with h2 | h2 | h2
    · exfalso; exact hnomono' (Or.inl ⟨h1.le, h2.le⟩)
    · exfalso; exact hnomono' (Or.inl ⟨h1.le, h2.le⟩)
    · left; exact ⟨h1, h2, by rw [hzk, ite_eq_left h1, ha_eq]; exact hzhi_ge _⟩
    · exfalso; exact hnomono' (Or.inl ⟨h1.le, h2.le⟩)
    · exfalso; exact hnomono' (Or.inl ⟨h1.le, h2.le⟩)
    · exfalso; exact hnomono' (Or.inr ⟨h2.le, h1.ge⟩)
    · right; exact ⟨h1, h2, by rw [hzk, ite_eq_right (not_lt.mpr h1.le), ha_eq]; exact hzlo_le _⟩
    · exfalso; exact hnomono' (Or.inr ⟨h2.ge, h1.le⟩)
    · exfalso; exact hnomono' (Or.inr ⟨h2.le, h1.le⟩)
  let zNat : ℕ → ℝ := fun k ↦ z ⟨min k (r + 1), by omega⟩
  have hzNat_mono : Monotone zNat := fun _ _ hc ↦
    hz_strict.monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hc))
  have htv_sum : ftlDiscreteTV ρ = ∑ j : Fin (r + 1), |a j.succ - a j.castSucc| := by
    rw [← hfull_tv, ← htv_eq, listTV_eq_sum_get L (by rw [hL_len]; omega)]
    have hlen' : L.length - 1 = r + 1 := by rw [hL_len]; omega
    exact Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (by simpa using Fin.mk.inj hab))
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  calc
    ENNReal.ofReal (ftlDiscreteTV ρ)
        = ENNReal.ofReal (∑ j : Fin (r + 1), |a j.succ - a j.castSucc|) := by rw [htv_sum]
    _ ≤ ENNReal.ofReal (∑ j : Fin (r + 1), |ρbar (z j.succ) - ρbar (z j.castSucc)|) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ ↦ noMonoTriple_gap_le hb0 hbr halt j)
    _ = ∑ j : Fin (r + 1), ENNReal.ofReal |ρbar (z j.succ) - ρbar (z j.castSucc)| :=
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    _ = ∑ j ∈ Finset.range (r + 1), edist (ρbar (zNat (j + 1))) (ρbar (zNat j)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ edist (ρbar (zNat (j + 1))) (ρbar (zNat j)))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h0 : zNat j.val = z j.castSucc := by dsimp only [zNat]; congr 1; ext; simp
          have h1 : zNat (j.val + 1) = z j.succ := by
            dsimp only [zNat]; congr 1; ext; simp [Nat.min_eq_left (Nat.succ_le_of_lt j.isLt)]
          rw [h0, h1, edist_dist, Real.dist_eq]
    _ ≤ eVariationOn ρbar Set.univ := eVariationOn.sum_le hzNat_mono (fun _ ↦ Set.mem_univ _)

end InitialTVBound

/-! ### 4. Global $L^1(\mathbb{R})$ Time-Lipschitz Continuity -/

section L1TimeLipschitz

private lemma ftlStep_eq_sum_sub {n : ℕ} (ρ : Fin n → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) (z : ℝ) :
    ftlStep ρ x z =
      ∑ k : Fin (n + 1),
        (ftlExtDensity ρ k.succ - ftlExtDensity ρ k.castSucc) *
          (if x k ≤ z then (1 : ℝ) else 0) := by
  let S : Fin (n + 1) → ℝ := fun k ↦ if x k ≤ z then 1 else 0
  have h1 : ftlStep ρ x z = ∑ i : Fin n, ρ i * (S i.castSucc - S i.succ) := by
    rw [ftlStep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [S]
    have hle := hx i.castSucc_lt_succ.le
    by_cases h1' : x i.castSucc ≤ z <;> by_cases h2' : z < x i.succ
    · rw [ite_eq_left ⟨h1', h2'⟩, ite_eq_left h1', ite_eq_right (not_le.mpr h2')]; ring
    · rw [ite_eq_right (fun h ↦ h2' h.2), ite_eq_left h1', ite_eq_left (not_lt.mp h2')]; ring
    · rw [ite_eq_right (fun h ↦ h1' h.1), ite_eq_right h1',
        ite_eq_right (fun h ↦ h1' (hle.trans h))]; ring
    · exfalso; exact h1' (hle.trans (not_lt.mp h2'))
  have hs1 : ∑ k : Fin (n + 1), ftlExtDensity ρ k.succ * S k = ∑ i : Fin n, ρ i * S i.castSucc := by
    rw [Fin.sum_univ_castSucc, show (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from
      Fin.ext (by simp), ftlExtDensity_last, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ftlExtDensity_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
      (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl
  have hs2 : ∑ k : Fin (n + 1), ftlExtDensity ρ k.castSucc * S k = ∑ i : Fin n, ρ i * S i.succ := by
    rw [Fin.sum_univ_succ, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
      ftlExtDensity_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ftlExtDensity_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
      (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl
  calc
    ftlStep ρ x z = (∑ i : Fin n, ρ i * S i.castSucc) - ∑ i : Fin n, ρ i * S i.succ := by
      rw [h1]; simp only [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ k : Fin (n + 1), ftlExtDensity ρ k.succ * S k) -
          ∑ k : Fin (n + 1), ftlExtDensity ρ k.castSucc * S k := by rw [← hs1, ← hs2]
    _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_abs_step_indicator_sub (a b : ℝ) :
    Integrable (fun z : ℝ ↦ |(if b ≤ z then (1 : ℝ) else 0) - (if a ≤ z then 1 else 0)|) volume ∧
      ∫ z : ℝ, |(if b ≤ z then (1 : ℝ) else 0) - (if a ≤ z then 1 else 0)| = |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    refine ⟨h.1.congr (.of_forall fun z ↦ abs_sub_comm _ _), ?_⟩
    rw [abs_sub_comm b a, ← h.2]; exact integral_congr_ae (.of_forall fun z ↦ abs_sub_comm _ _)
  · have heq : (fun z : ℝ ↦ |(if b ≤ z then (1 : ℝ) else 0) - (if a ≤ z then 1 else 0)|) =
        (Set.Ico a b).indicator fun _ ↦ (1 : ℝ) := by
      ext z; rw [Set.indicator_apply]
      by_cases hza : a ≤ z <;> by_cases hzb : b ≤ z
      · rw [ite_eq_left hzb, ite_eq_left hza, sub_self, abs_zero,
          ite_eq_right fun h ↦ hzb.not_gt h.2]
      · rw [ite_eq_right hzb, ite_eq_left hza, zero_sub, abs_neg, abs_one,
          ite_eq_left ⟨hza, not_le.mp hzb⟩]
      · exfalso; exact hza (hab.trans hzb)
      · rw [ite_eq_right hzb, ite_eq_right hza, sub_self, abs_zero, ite_eq_right fun h ↦ hza h.1]
    rw [heq]
    exact ⟨(integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (hs := measure_Ico_lt_top.ne)),
      by rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
        max_eq_left (sub_nonneg.mpr hab), smul_eq_mul, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hab)]⟩

private lemma abs_ftlTraj_sub_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {VMax : ℝ} (hVMax : |vMax| ≤ VMax) (hVM : |v (ftlMaxInitialDensity hn w x₀)| ≤ VMax)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (k : Fin (n + 1)) :
    |ftlTraj v vMax w x₀ t₂ k - ftlTraj v vMax w x₀ t₁ k| ≤ VMax * |t₂ - t₁| := by
  let M : ℝ := ftlMaxInitialDensity hn w x₀; have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hv_bound : ∀ r ∈ Set.Icc 0 M, |v r| ≤ VMax := fun r hr ↦ by
    have hlo := hv.antitoneOn hr.1 hM.le hr.2; have hhi := hv.le_vMax hr.1
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hVM).1], by linarith [(abs_le.mp hVMax).2]⟩
  have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ ftlTraj v vMax w x₀ s k) d (Set.Ici 0) τ ∧ ‖d‖ ≤ VMax := by
    intro τ hτ
    by_cases hk : k.val < n
    · let i : Fin n := ⟨k.val, hk⟩; rw [show k = i.castSucc from Fin.ext rfl]
      have hmem : ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i ∈ Set.Icc 0 M :=
        ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ i).le,
          ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ i⟩
      refine ⟨v (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i), ?_, ?_⟩
      · simpa only [ftlDiscreteDensity_apply] using
          (hasDerivAt_ftlTraj_follower hv hw hx₀ hτ i).hasDerivWithinAt
      · rw [Real.norm_eq_abs]; exact hv_bound _ hmem
    · have hklt : k.val < n + 1 := k.isLt
      rw [show k = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext (by dsimp; omega)]
      refine ⟨vMax, (hasDerivAt_ftlTraj_leader v vMax w x₀ τ).hasDerivWithinAt,
        by rwa [Real.norm_eq_abs]⟩
  choose d hd_deriv hd_bound using hderiv
  let d' : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ Set.Ici (0 : ℝ) then d τ hτ else 0
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := d')
    (fun τ hτ ↦ by dsimp only [d']; rw [dite_eq_left hτ]; exact hd_deriv τ hτ)
    (fun τ hτ ↦ by dsimp only [d']; rw [dite_eq_left hτ]; exact hd_bound τ hτ) ht₁ ht₂
  simpa only [Real.norm_eq_abs] using hmvt

private lemma integral_abs_ftlEulerianDensity_sub_step_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ}
    {vMax : ℝ} {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {K VMax : ℝ}
    (hK : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀), |v a - v b| ≤ K * |a - b|)
    (hVMax : |vMax| ≤ VMax) (hVM : |v (ftlMaxInitialDensity hn w x₀)| ≤ VMax)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let M := ftlMaxInitialDensity hn w x₀
    let δmin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ w i / M)
    ∫ z, |ftlEulerianDensity w (ftlTraj v vMax w x₀ t₂) z -
        ftlEulerianDensity w (ftlTraj v vMax w x₀ t₁) z| ≤
      (VMax + (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K)) *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t₂ - t₁) := by
  intro M δmin
  have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  have hδmin_pos : 0 < δmin := fin_inf'_pos hn _ fun i ↦ div_pos (hw i) hM
  have hK_nn : 0 ≤ K := by
    have h0M := hK 0 ⟨le_rfl, hM.le⟩ M ⟨hM.le, le_rfl⟩
    rw [zero_sub, abs_neg, abs_of_pos hM] at h0M
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0M) hM
  have hVMax_nn : 0 ≤ VMax := (abs_nonneg _).trans hVMax
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ici 0 := fun _ h ↦ ht₁.trans h.1
  let x := ftlTraj v vMax w x₀
  let ρ : ℝ → Fin n → ℝ := fun τ ↦ ftlDiscreteDensity w (x τ)
  let E_mid : ℝ → ℝ := fun z ↦ ftlStep (ρ t₂) (x t₁) z
  have hEmid_int : Integrable E_mid volume := by
    have hdef : E_mid = ∑ i : Fin n, (Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator
        (fun _ ↦ ρ t₂ i) := by ext z; simp [E_mid, ftlStep, Set.indicator_apply]
    rw [hdef]; exact integrable_finsetSum' _ fun i _ ↦
      (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (hs := measure_Ico_lt_top.ne))
  have hint_tot : Integrable (fun z ↦
      |ftlEulerianDensity w (x t₂) z - ftlEulerianDensity w (x t₁) z|) volume :=
    ((integrable_ftlEulerianDensity w _).sub (integrable_ftlEulerianDensity w _)).abs
  have hint_1 : Integrable (fun z ↦ |E_mid z - ftlEulerianDensity w (x t₁) z|) volume :=
    (hEmid_int.sub (integrable_ftlEulerianDensity w _)).abs
  have hint_2 : Integrable (fun z ↦ |ftlEulerianDensity w (x t₂) z - E_mid z|) volume :=
    ((integrable_ftlEulerianDensity w _).sub hEmid_int).abs
  have hsplit : ∫ z, |ftlEulerianDensity w (x t₂) z - ftlEulerianDensity w (x t₁) z| ≤
      (∫ z, |E_mid z - ftlEulerianDensity w (x t₁) z|) +
        ∫ z, |ftlEulerianDensity w (x t₂) z - E_mid z| := by
    rw [← integral_add hint_1 hint_2]
    refine integral_mono hint_tot (hint_1.add hint_2) fun z ↦ ?_
    rw [show ftlEulerianDensity w (x t₂) z - ftlEulerianDensity w (x t₁) z =
      (E_mid z - ftlEulerianDensity w (x t₁) z) + (ftlEulerianDensity w (x t₂) z - E_mid z) by ring]
    exact abs_add_le _ _
  have hterm1 : ∫ z, |E_mid z - ftlEulerianDensity w (x t₁) z| ≤
      (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t₂ - t₁) := by
    have hind_int : ∀ i : Fin n, Integrable ((Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator
        (fun _ ↦ |ρ t₂ i - ρ t₁ i|)) volume := fun i ↦
      (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (hs := measure_Ico_lt_top.ne))
    have hpt1 : ∀ z : ℝ, |E_mid z - ftlEulerianDensity w (x t₁) z| ≤
        ∑ i : Fin n, (Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator
          (fun _ ↦ |ρ t₂ i - ρ t₁ i|) z := fun z ↦ by
      have heq_sub : E_mid z - ftlEulerianDensity w (x t₁) z = ∑ i : Fin n,
          (Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator (fun _ ↦ ρ t₂ i - ρ t₁ i) z := by
        change ftlStep (ρ t₂) (x t₁) z - ftlStep (ρ t₁) (x t₁) z = _
        rw [ftlStep, ftlStep, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Set.indicator_apply]; split_ifs <;> ring
      rw [heq_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
    have h1_sum : ∫ z, |E_mid z - ftlEulerianDensity w (x t₁) z| ≤
        ∑ i : Fin n, (x t₁ i.succ - x t₁ i.castSucc) * |ρ t₂ i - ρ t₁ i| := by
      calc
        ∫ z, |E_mid z - ftlEulerianDensity w (x t₁) z|
            ≤ ∫ z, ∑ i : Fin n, (Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator
                (fun _ ↦ |ρ t₂ i - ρ t₁ i|) z :=
              integral_mono hint_1 (integrable_finsetSum Finset.univ fun i _ ↦ hind_int i) hpt1
        _ = ∑ i : Fin n, ∫ z, (Set.Ico (x t₁ i.castSucc) (x t₁ i.succ)).indicator
                (fun _ ↦ |ρ t₂ i - ρ t₁ i|) z := integral_finsetSum Finset.univ fun i _ ↦ hind_int i
        _ = ∑ i : Fin n, (x t₁ i.succ - x t₁ i.castSucc) * |ρ t₂ i - ρ t₁ i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hgap := sub_nonneg.mpr (strictMono_ftlTraj hv hw hx₀ ht₁ i.castSucc_lt_succ).le
            rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
              max_eq_left hgap, smul_eq_mul]
    have hcont_diff : ∀ i : Fin n, ContinuousOn
        (fun τ ↦ |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i|) (Set.Icc t₁ t₂) :=
      fun i ↦ (((continuousOn_ftlExtDensity_next hv hw hx₀ i).mono hsub).sub
        ((continuousOn_ftlDiscreteDensity hv hw hx₀ i).mono hsub)).abs
    have hsum_int : ∀ i : Fin n,
        IntervalIntegrable (fun τ ↦ |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i|)
          volume t₁ t₂ := fun i ↦ (hcont_diff i).intervalIntegrable_of_Icc ht₁₂
    have hcell_bound : ∀ i : Fin n, (x t₁ i.succ - x t₁ i.castSucc) * |ρ t₂ i - ρ t₁ i| ≤
        (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
          ∫ τ in t₁..t₂, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| := fun i ↦ by
      have hint_d : IntervalIntegrable (fun τ ↦ ftlDensityDeriv v w (ρ τ) i) volume t₁ t₂ :=
        ((continuousOn_ftlDensityDeriv hv hw hx₀ i).mono hsub).intervalIntegrable_of_Icc ht₁₂
      have hftc : ρ t₂ i - ρ t₁ i = ∫ τ in t₁..t₂, ftlDensityDeriv v w (ρ τ) i :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
          rw [Set.uIcc_of_le ht₁₂] at hτ
          exact hasDerivAt_ftlDiscreteDensity_eq hv hw hx₀ (ht₁.trans hτ.1) i) hint_d).symm
      have hgap1_nn := sub_nonneg.mpr (strictMono_ftlTraj hv hw hx₀ ht₁ i.castSucc_lt_succ).le
      have h_abs_int : |ρ t₂ i - ρ t₁ i| ≤ ∫ τ in t₁..t₂, |ftlDensityDeriv v w (ρ τ) i| := by
        rw [hftc]; exact intervalIntegral.abs_integral_le_integral_abs ht₁₂
      have hint_rhs : IntervalIntegrable (fun τ ↦
          (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
            |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i|) volume t₁ t₂ :=
        (continuousOn_const.mul (hcont_diff i)).intervalIntegrable_of_Icc ht₁₂
      have hpt_τ : ∀ τ ∈ Set.Icc t₁ t₂,
          (x t₁ i.succ - x t₁ i.castSucc) * |ftlDensityDeriv v w (ρ τ) i| ≤
            (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
              |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := ht₁.trans hτ.1
        set y1 := x t₁ i.succ - x t₁ i.castSucc; set yτ := x τ i.succ - x τ i.castSucc
        have hyτ_low : δmin ≤ yτ := (Finset.inf'_le _ (Finset.mem_univ i)).trans
          (ftlTraj_discrete_max_principle hn hv hw hx₀ hτ0 i).1
        have hyτ_pos : 0 < yτ := hδmin_pos.trans_le hyτ_low
        have hτ_le_h : |τ - t₁| ≤ t₂ - t₁ := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hy1_le : y1 ≤ yτ + 2 * VMax * (t₂ - t₁) := by
          have hs' := abs_ftlTraj_sub_le hn hv hw hx₀ hVMax hVM ht₁ hτ0 i.succ
          have hc' := abs_ftlTraj_sub_le hn hv hw hx₀ hVMax hVM ht₁ hτ0 i.castSucc
          have h1 : x t₁ i.succ - x τ i.succ ≤ VMax * (t₂ - t₁) := by
            linarith [(abs_le.mp hs').1, mul_le_mul_of_nonneg_left hτ_le_h hVMax_nn]
          have h2 : x τ i.castSucc - x t₁ i.castSucc ≤ VMax * (t₂ - t₁) := by
            linarith [(abs_le.mp hc').2, mul_le_mul_of_nonneg_left hτ_le_h hVMax_nn]
          dsimp only [y1, yτ]; linarith
        have hratio : y1 / yτ ≤ 1 + 2 * VMax * (t₂ - t₁) / δmin := by
          have h1 : y1 / yτ ≤ (yτ + 2 * VMax * (t₂ - t₁)) / yτ :=
            div_le_div_of_nonneg_right hy1_le hyτ_pos.le
          have h2 : (yτ + 2 * VMax * (t₂ - t₁)) / yτ = 1 + 2 * VMax * (t₂ - t₁) / yτ := by
            field_simp [hyτ_pos.ne']
          have h3 : 1 + 2 * VMax * (t₂ - t₁) / yτ ≤ 1 + 2 * VMax * (t₂ - t₁) / δmin := by gcongr
          linarith
        have hρi_mem : ρ τ i ∈ Set.Icc 0 M :=
          ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ0 i).le,
            ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ0 i⟩
        have hρN_mem : ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ ∈ Set.Icc 0 M := by
          dsimp only [ftlExtDensity]; split_ifs
          · exact ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ0 _).le,
              ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ0 _⟩
          · exact ⟨le_rfl, hM.le⟩
        have hd_abs : |ftlDensityDeriv v w (ρ τ) i| =
            ((ρ τ i) ^ 2 / w i) * |v (ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩) - v (ρ τ i)| := by
          dsimp only [ftlDensityDeriv]
          rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (hw i)]
        have hρsq_eq : y1 * ((ρ τ i) ^ 2 / w i) = (y1 / yτ) * ρ τ i := by
          have hρdef : ρ τ i = w i / yτ := rfl; rw [hρdef]; field_simp [(hw i).ne', hyτ_pos.ne']
        calc y1 * |ftlDensityDeriv v w (ρ τ) i|
            = (y1 / yτ) * ρ τ i * |v (ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩) - v (ρ τ i)| :=
                by rw [hd_abs, ← mul_assoc, hρsq_eq]
          _ ≤ (1 + 2 * VMax * (t₂ - t₁) / δmin) * M *
                (K * |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i|) :=
                mul_le_mul (mul_le_mul hratio hρi_mem.2 hρi_mem.1 (by positivity))
                  (hK _ hρN_mem _ hρi_mem) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      calc (x t₁ i.succ - x t₁ i.castSucc) * |ρ t₂ i - ρ t₁ i|
          ≤ (x t₁ i.succ - x t₁ i.castSucc) * ∫ τ in t₁..t₂, |ftlDensityDeriv v w (ρ τ) i| :=
              mul_le_mul_of_nonneg_left h_abs_int hgap1_nn
        _ = ∫ τ in t₁..t₂, (x t₁ i.succ - x t₁ i.castSucc) * |ftlDensityDeriv v w (ρ τ) i| :=
              (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ τ in t₁..t₂, (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
              |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| :=
              intervalIntegral.integral_mono_on ht₁₂ (hint_d.abs.const_mul _) hint_rhs hpt_τ
        _ = _ := intervalIntegral.integral_const_mul _ _
    have htv_sum_le : ∀ τ ∈ Set.Icc t₁ t₂,
        ∑ i : Fin n, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| ≤
          ftlDiscreteTV (ftlDiscreteDensity w x₀) := fun τ hτ ↦ by
      have hle_tv : ∑ i : Fin n, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| ≤
          ftlDiscreteTV (ρ τ) := by
        rw [ftlDiscreteTV_eq_sum_ftlExtDensity, Fin.sum_univ_succ]
        refine le_add_of_nonneg_of_le (abs_nonneg _) (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
        have hs0 : ftlExtDensity (ρ τ) i.succ.castSucc = ρ τ i := by
          rw [ftlExtDensity_val (ρ τ) (by simp) (by simp)]; exact congrArg (ρ τ) (Fin.ext (by simp))
        have hs1 : ftlExtDensity (ρ τ) i.succ.succ = ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ :=
          congrArg (ftlExtDensity (ρ τ)) (Fin.ext (by simp))
        rw [hs0, hs1]
      exact hle_tv.trans (ftlDiscreteTV_le_init hn hv hw hx₀ (ht₁.trans hτ.1))
    have hsum_ii : IntervalIntegrable
        (fun τ ↦ ∑ i : Fin n, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i|) volume t₁ t₂ :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_diff i).intervalIntegrable_of_Icc ht₁₂
    calc ∫ z, |E_mid z - ftlEulerianDensity w (x t₁) z|
        ≤ ∑ i : Fin n, (x t₁ i.succ - x t₁ i.castSucc) * |ρ t₂ i - ρ t₁ i| := h1_sum
      _ ≤ ∑ i : Fin n, (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
            ∫ τ in t₁..t₂, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| :=
            Finset.sum_le_sum fun i _ ↦ hcell_bound i
      _ = (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
            ∫ τ in t₁..t₂, ∑ i : Fin n, |ftlExtDensity (ρ τ) ⟨i.val + 2, by omega⟩ - ρ τ i| := by
            rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum fun i _ ↦ hsum_int i]
      _ ≤ (1 + 2 * VMax * (t₂ - t₁) / δmin) * (M * K) *
            ∫ _ in t₁..t₂, ftlDiscreteTV (ftlDiscreteDensity w x₀) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on ht₁₂ hsum_ii intervalIntegrable_const htv_sum_le)
              (by positivity)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hterm2 : ∫ z, |ftlEulerianDensity w (x t₂) z - E_mid z| ≤
      VMax * ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t₂ - t₁) := by
    have hpt2 : ∀ z : ℝ, |ftlEulerianDensity w (x t₂) z - E_mid z| ≤
        ∑ k : Fin (n + 1), |ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc| *
          |(if x t₂ k ≤ z then (1 : ℝ) else 0) - (if x t₁ k ≤ z then 1 else 0)| := fun z ↦ by
      have heq_sub : ftlEulerianDensity w (x t₂) z - E_mid z =
          ∑ k : Fin (n + 1), (ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc) *
            ((if x t₂ k ≤ z then (1 : ℝ) else 0) - (if x t₁ k ≤ z then 1 else 0)) := by
        change ftlStep (ρ t₂) (x t₂) z - ftlStep (ρ t₂) (x t₁) z = _
        rw [ftlStep_eq_sum_sub (ρ t₂) (strictMono_ftlTraj hv hw hx₀ ht₂).monotone z,
          ftlStep_eq_sum_sub (ρ t₂) (strictMono_ftlTraj hv hw hx₀ ht₁).monotone z,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    have hind_int2 : ∀ k : Fin (n + 1), Integrable
        (fun z : ℝ ↦ |ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc| *
          |(if x t₂ k ≤ z then (1 : ℝ) else 0) - (if x t₁ k ≤ z then 1 else 0)|) volume :=
      fun k ↦ (integrable_abs_step_indicator_sub (x t₁ k) (x t₂ k)).1.const_mul _
    calc ∫ z, |ftlEulerianDensity w (x t₂) z - E_mid z|
        ≤ ∫ z, ∑ k : Fin (n + 1),
            |ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc| *
              |(if x t₂ k ≤ z then (1 : ℝ) else 0) - (if x t₁ k ≤ z then 1 else 0)| :=
            integral_mono hint_2 (integrable_finsetSum Finset.univ fun k _ ↦ hind_int2 k) hpt2
      _ = ∑ k : Fin (n + 1), |ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc| *
            |x t₂ k - x t₁ k| := by
          rw [integral_finsetSum Finset.univ fun k _ ↦ hind_int2 k]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, (integrable_abs_step_indicator_sub (x t₁ k) (x t₂ k)).2]
      _ ≤ ∑ k : Fin (n + 1), |ftlExtDensity (ρ t₂) k.succ - ftlExtDensity (ρ t₂) k.castSucc| *
            (VMax * (t₂ - t₁)) := Finset.sum_le_sum fun k _ ↦ by
          have hlipk := abs_ftlTraj_sub_le hn hv hw hx₀ hVMax hVM ht₁ ht₂ k
          rw [abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hlipk
          exact mul_le_mul_of_nonneg_left hlipk (abs_nonneg _)
      _ = ftlDiscreteTV (ρ t₂) * (VMax * (t₂ - t₁)) := by
          rw [← Finset.sum_mul, ← ftlDiscreteTV_eq_sum_ftlExtDensity]
      _ ≤ ftlDiscreteTV (ftlDiscreteDensity w x₀) * (VMax * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_right (ftlDiscreteTV_le_init hn hv hw hx₀ ht₂)
            (mul_nonneg hVMax_nn (sub_nonneg.mpr ht₁₂))
      _ = VMax * ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t₂ - t₁) := by ring
  exact (hsplit.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- Global $L^1(\mathbb{R})$ time-Lipschitz continuity of the Eulerian piecewise constant density
along a Follow-the-Leader trajectory, with Lipschitz constant
`(M * K + VMax) * ftlDiscreteTV ρ₀`. -/
theorem integral_abs_ftlEulerianDensity_sub_le {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {K VMax : ℝ}
    (hK : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀), |v a - v b| ≤ K * |a - b|)
    (hVMax : |vMax| ≤ VMax) (hVM : |v (ftlMaxInitialDensity hn w x₀)| ≤ VMax)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z, |ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z -
        ftlEulerianDensity w (ftlTraj v vMax w x₀ s) z| ≤
      (ftlMaxInitialDensity hn w x₀ * K + VMax) *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · have h := this ht hs (le_of_not_ge hst)
    rw [abs_sub_comm t s]
    calc
      ∫ z, |ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z -
          ftlEulerianDensity w (ftlTraj v vMax w x₀ s) z|
          = ∫ z, |ftlEulerianDensity w (ftlTraj v vMax w x₀ s) z -
              ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z| :=
            integral_congr_ae (.of_forall fun z ↦ abs_sub_comm _ _)
      _ ≤ _ := h
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  let M : ℝ := ftlMaxInitialDensity hn w x₀; have hM : 0 < M := ftlMaxInitialDensity_pos hn hw hx₀
  let δmin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ w i / M)
  have hδmin_pos : 0 < δmin := fin_inf'_pos hn _ fun i ↦ div_pos (hw i) hM
  have hK_nn : 0 ≤ K := by
    have h0M := hK 0 ⟨le_rfl, hM.le⟩ M ⟨hM.le, le_rfl⟩
    rw [zero_sub, abs_neg, abs_of_pos hM] at h0M
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0M) hM
  have hVMax_nn : 0 ≤ VMax := (abs_nonneg _).trans hVMax
  have htv0_nn : 0 ≤ ftlDiscreteTV (ftlDiscreteDensity w x₀) := ftlDiscreteTV_nonneg _
  rw [abs_of_pos (sub_pos.mpr hlt)]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let B : ℝ := 2 * VMax * (t - s) ^ 2 / δmin * (M * K) * ftlDiscreteTV (ftlDiscreteDensity w x₀)
  have hB_nn : 0 ≤ B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
  have hN_pos : 0 < N := by
    by_contra! hN0
    have : N = 0 := Nat.le_zero.mp hN0; subst this; linarith [div_nonneg hB_nn hε.le]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := (t - s) / N; have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hN_real
  let E : ℝ → ℝ → ℝ := fun τ z ↦ ftlEulerianDensity w (ftlTraj v vMax w x₀ τ) z
  let τ : ℕ → ℝ := fun k ↦ s + (k : ℝ) * h
  have hτ_nn : ∀ k : ℕ, 0 ≤ τ k := fun k ↦ add_nonneg hs (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
  have hτ_step : ∀ k : ℕ, τ k ≤ τ (k + 1) := fun k ↦ by dsimp [τ]; push_cast; linarith
  have hτ_N : τ N = t := by dsimp [τ, h]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
  have htri_N : ∀ z : ℝ, |E t z - E s z| ≤ ∑ k ∈ Finset.range N, |E (τ (k + 1)) z - E (τ k) z| :=
    fun z ↦ by
      have : E (τ N) z - E (τ 0) z = E t z - E s z := by simp [τ, hτ_N]
      rw [← this, ← Finset.sum_range_sub (fun k ↦ E (τ k) z) N]; exact Finset.abs_sum_le_sum_abs _ _
  have hint_st : Integrable (fun z ↦ |E t z - E s z|) volume :=
    ((integrable_ftlEulerianDensity w _).sub (integrable_ftlEulerianDensity w _)).abs
  have hint_k : ∀ k : ℕ, Integrable (fun z ↦ |E (τ (k + 1)) z - E (τ k) z|) volume := fun k ↦
    ((integrable_ftlEulerianDensity w _).sub (integrable_ftlEulerianDensity w _)).abs
  have hstep_est : ∀ k ∈ Finset.range N, ∫ z, |E (τ (k + 1)) z - E (τ k) z| ≤
      (VMax + (1 + 2 * VMax * h / δmin) * (M * K)) *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * h := fun k _ ↦ by
    have hdiff : τ (k + 1) - τ k = h := by dsimp only [τ]; push_cast; ring
    simpa only [hdiff] using integral_abs_ftlEulerianDensity_sub_step_le hn hv hw hx₀ hK hVMax hVM
      (hτ_nn k) (hτ_step k)
  have hsum_bound : ∫ z, |E t z - E s z| ≤
      (M * K + VMax) * ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t - s) + B / N := by
    calc
      ∫ z, |E t z - E s z|
          ≤ ∫ z, ∑ k ∈ Finset.range N, |E (τ (k + 1)) z - E (τ k) z| :=
            integral_mono hint_st (integrable_finsetSum (Finset.range N) fun k _ ↦ hint_k k) htri_N
      _ = ∑ k ∈ Finset.range N, ∫ z, |E (τ (k + 1)) z - E (τ k) z| :=
            integral_finsetSum (Finset.range N) fun k _ ↦ hint_k k
      _ ≤ ∑ _k ∈ Finset.range N, (VMax + (1 + 2 * VMax * h / δmin) * (M * K)) *
            ftlDiscreteTV (ftlDiscreteDensity w x₀) * h := Finset.sum_le_sum hstep_est
      _ = (VMax + (1 + 2 * VMax * ((t - s) / N) / δmin) * (M * K)) *
            ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t - s) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [mul_left_comm (N : ℝ), show (N : ℝ) * h = t - s from mul_div_cancel₀ _ hN_real.ne']
      _ = (M * K + VMax) * ftlDiscreteTV (ftlDiscreteDensity w x₀) * (t - s) + B / N := by
            dsimp only [B]; field_simp [hδmin_pos.ne', hN_real.ne']; ring
  have hBN_lt : B / N < ε :=
    (div_lt_iff₀ hN_real).mpr (by rw [mul_comm, ← div_lt_iff₀ hε]; exact hN)
  linarith

end L1TimeLipschitz

/-! ### 5. Active Non-Degenerate Benchmark Witness -/

section Witnesses

/-- Active non-degenerate witness (`n = 2`, weights `![1, 2]`, initial positions `![0, 1, 4]`,
velocity `r ↦ 1 - r`): verifies exact discrete TV `= 2`, `eVariationOn` equality, TVD monotonicity,
and global $L^1(\mathbb{R})$ time-Lipschitz continuity with constant `4`. -/
theorem ftlDiscreteTV_witness {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let v : ℝ → ℝ := fun r ↦ 1 - r; let w : Fin 2 → ℝ := ![1, 2]; let x₀ : Fin 3 → ℝ := ![0, 1, 4]
    ftlDiscreteTV (ftlDiscreteDensity w x₀) = 2 ∧
      eVariationOn (ftlEulerianDensity w x₀) Set.univ = ENNReal.ofReal 2 ∧
      ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj v 1 w x₀ t)) ≤
        ftlDiscreteTV (ftlDiscreteDensity w (ftlTraj v 1 w x₀ s)) ∧
      ∫ z, |ftlEulerianDensity w (ftlTraj v 1 w x₀ t) z -
          ftlEulerianDensity w (ftlTraj v 1 w x₀ s) z| ≤ 4 * |t - s| := by
  intro v w x₀
  have hw : ∀ j : Fin 2, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hx₀ : StrictMono x₀ :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num [x₀]
  have htv0 : ftlDiscreteTV (ftlDiscreteDensity w x₀) = 2 := by
    norm_num [ftlDiscreteTV_def, ftlDiscreteDensity_apply, w, x₀, Fin.sum_univ_one]
  have heVar : eVariationOn (ftlEulerianDensity w x₀) Set.univ = ENNReal.ofReal 2 := by
    rw [eVariationOn_ftlEulerianDensity hw hx₀, htv0]
  have htvd := ftlDiscreteTV_antitone (n := 2) (by decide) isFtLVelocity_one_sub hw hx₀ hs hst
  have hM : ftlMaxInitialDensity (n := 2) (by decide) w x₀ = 1 := by
    rw [ftlMaxInitialDensity_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [w, x₀]) ?_
    simpa [w, x₀] using Finset.le_sup' (fun j : Fin 2 ↦ w j / (x₀ j.succ - x₀ j.castSucc))
      (Finset.mem_univ (0 : Fin 2))
  have hK : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity (n := 2) (by decide) w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity (n := 2) (by decide) w x₀),
      |v a - v b| ≤ 1 * |a - b| := fun a _ b _ ↦ by
    simp only [v, one_mul]; rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
  have hVMax : |(1 : ℝ)| ≤ 1 := by norm_num
  have hVM : |v (ftlMaxInitialDensity (n := 2) (by decide) w x₀)| ≤ 1 := by rw [hM]; norm_num [v]
  have hl1 := integral_abs_ftlEulerianDensity_sub_le (n := 2) (by decide)
    isFtLVelocity_one_sub hw hx₀ hK hVMax hVM hs (hs.trans hst)
  rw [hM, htv0] at hl1
  exact ⟨htv0, heVar, htvd, by linarith⟩

end Witnesses

end FollowTheLeader
