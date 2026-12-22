/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.SourceCoding.IntervalBinning.Monotonic

/-!
# Piecewise-Monotonic PMF Interval Binning Convergence

Piecewise-monotonic probability mass functions `PaperLib.InformationTheory.IsPiecewiseMonotone`
and disjoint-interval monotonic mixture distributions
`PaperLib.InformationTheory.DisjointIntervalMixture` on finite alphabets `Fin T`, together with
non-asymptotic $\mathcal{O}\bigl((s \log_2 T) / (k - 2s)\bigr)$ base-$2$ binned bit-cost
redundancy bounds and a unimodal sharpness/non-vacuity witness on $\mathrm{Fin}\,8$. All results
are proved under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.IsPiecewiseMonotone`,
  `PaperLib.InformationTheory.isPiecewiseMonotone_def`,
  `PaperLib.InformationTheory.isPiecewiseMonotone_iff`,
  `PaperLib.InformationTheory.isPiecewiseMonotone_blockPMF`,
  `PaperLib.InformationTheory.isPiecewiseMonotone_single_iff`: piecewise monotonicity on an
  interval partition, block conditional monotonicity, and single-bin equivalence.
- `PaperLib.InformationTheory.DisjointIntervalMixture`,
  `PaperLib.InformationTheory.disjointIntervalMixture_def`,
  `PaperLib.InformationTheory.disjointIntervalMixture_iff`,
  `PaperLib.InformationTheory.exists_isPiecewiseMonotone_of_disjointIntervalMixture`,
  `PaperLib.InformationTheory.disjointIntervalMixture_of_isPiecewiseMonotone`: disjoint-interval
  monotonic mixtures and equivalence with piecewise-monotonic PMFs.

## Main results

- `PaperLib.InformationTheory.logb_mul_div_sub_one_mono`: monotonicity of
  $m \mapsto \frac{m \log_2 m}{m - 1}$ on integers $m \ge 2$.
- `PaperLib.InformationTheory.exists_intervalPartition_piecewiseMonotone_bound`,
  `PaperLib.InformationTheory.exists_intervalPartition_disjointIntervalMixture_bound`,
  `PaperLib.InformationTheory.exists_intervalPartition_piecewiseMonotone_simplified_bound`,
  `PaperLib.InformationTheory.exists_intervalPartition_disjointIntervalMixture_simplified_bound`,
  `PaperLib.InformationTheory.exists_intervalPartition_piecewiseMonotone_bound_of_le`:
  base-$2$ binned bit-cost redundancy bounds for $s$-piecewise-monotonic and $s$-component
  disjoint-interval monotonic mixture distributions using at most $k > 2s$ bins.
- `PaperLib.InformationTheory.exists_fin_eight_bimodal_piecewiseMonotone`: explicit $s = 2$
  unimodal distribution on $\mathrm{Fin}\,8$ (strictly increasing on $[0, 3]$ and strictly
  decreasing on $[4, 7]$, neither globally monotone nor globally antitone).

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Chapter 5, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
* B. M. Kurkoski and H. Yagi, *Quantization of Binary-Input Discrete Memoryless Channels* (2014),
  *IEEE Transactions on Information Theory*, `doi:10.1109/tit.2014.2327016`.
* Martin Loncaric, Niels Jeppesen, Ben Zinberg, *Pcodec: Better Compression for Numerical
  Sequences*, arXiv:2502.06112 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory (pmfEntropyBase)

namespace PaperLib.InformationTheory

/-! ### Piecewise-monotonic PMFs and disjoint-interval mixtures -/

section Definitions

/-- A probability mass function `p : PMF (Fin T)` is piecewise monotonic with respect to a
contiguous interval partition `Q : IntervalPartition T` if on every bin `j` of `Q`, the local
mass profile `x ↦ (p ⟨Q.lower j + x.1, Q.add_lt_of_lt_length j x.2⟩).toReal` is either monotone
or antitone. -/
def IsPiecewiseMonotone {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T)) : Prop :=
  ∀ j : Fin Q.numBins,
    Monotone (fun x : Fin (Q.length j) ↦
      (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal) ∨
    Antitone (fun x : Fin (Q.length j) ↦
      (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal)

/-- Definitional unfolding of `IsPiecewiseMonotone`. -/
lemma isPiecewiseMonotone_def {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T)) :
    IsPiecewiseMonotone Q p =
      (∀ j : Fin Q.numBins,
        Monotone (fun x : Fin (Q.length j) ↦
          (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal) ∨
        Antitone (fun x : Fin (Q.length j) ↦
          (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal)) := by rfl

/-- Equivalence characterization of `IsPiecewiseMonotone`. -/
lemma isPiecewiseMonotone_iff {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T)) :
    IsPiecewiseMonotone Q p ↔
      ∀ j : Fin Q.numBins,
        Monotone (fun x : Fin (Q.length j) ↦
          (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal) ∨
        Antitone (fun x : Fin (Q.length j) ↦
          (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal) := by
  exact Iff.rfl

/-- If `p` is piecewise monotonic with respect to `Q`, then every nonzero-weight conditional
block distribution `Q.blockPMF p j hj` is monotonic (either monotone or antitone). -/
theorem isPiecewiseMonotone_blockPMF {T : ℕ} {Q : IntervalPartition T} {p : PMF (Fin T)}
    (hp : IsPiecewiseMonotone Q p) (j : Fin Q.numBins) (hj : Q.weight p j ≠ 0) :
    Monotone (fun x : Fin (Q.length j) ↦ (Q.blockPMF p j hj x).toReal) ∨
      Antitone (fun x : Fin (Q.length j) ↦ (Q.blockPMF p j hj x).toReal) := by
  have hw_pos : 0 < Q.weight p j := lt_of_le_of_ne (Q.weight_nonneg p j) (Ne.symm hj)
  rcases (isPiecewiseMonotone_iff Q p).mp hp j with hmono | hanti
  · refine Or.inl fun x y hxy ↦ ?_
    dsimp only
    rw [Q.blockPMF_apply_toReal p j hj x, Q.blockPMF_apply_toReal p j hj y]
    exact div_le_div_of_nonneg_right (hmono hxy) hw_pos.le
  · refine Or.inr fun x y hxy ↦ ?_
    dsimp only
    rw [Q.blockPMF_apply_toReal p j hj x, Q.blockPMF_apply_toReal p j hj y]
    exact div_le_div_of_nonneg_right (hanti hxy) hw_pos.le

/-- Piecewise monotonicity with respect to `IntervalPartition.single T hT` is equivalent to
global monotonicity (monotone or antitone) of `p`. -/
theorem isPiecewiseMonotone_single_iff {T : ℕ} (hT : 0 < T) (p : PMF (Fin T)) :
    IsPiecewiseMonotone (IntervalPartition.single T hT) p ↔
      Monotone (fun x : Fin T ↦ (p x).toReal) ∨
        Antitone (fun x : Fin T ↦ (p x).toReal) := by
  rw [isPiecewiseMonotone_iff]
  let i0 : Fin (IntervalPartition.single T hT).numBins :=
    ⟨0, by rw [IntervalPartition.single_numBins]; exact Nat.one_pos⟩
  have hQ_len : (IntervalPartition.single T hT).length i0 = T :=
    IntervalPartition.single_length T hT i0
  let e : Fin ((IntervalPartition.single T hT).length i0) ≃ Fin T := finCongr hQ_len
  have he_apply : ∀ x : Fin ((IntervalPartition.single T hT).length i0),
      (⟨(IntervalPartition.single T hT).lower i0 + x.val,
        (IntervalPartition.single T hT).add_lt_of_lt_length i0 x.isLt⟩ : Fin T) = e x := by
    intro x
    ext
    simp [IntervalPartition.single_lower, e]
  constructor
  · intro h
    rcases h i0 with hmono | hanti
    · refine Or.inl fun x y hxy ↦ ?_
      have hle : e.symm x ≤ e.symm y := by
        change (e.symm x).val ≤ (e.symm y).val
        simpa [e] using hxy
      have h1 := hmono hle
      dsimp only at h1 ⊢
      rw [he_apply, e.apply_symm_apply, he_apply, e.apply_symm_apply] at h1
      exact h1
    · refine Or.inr fun x y hxy ↦ ?_
      have hle : e.symm x ≤ e.symm y := by
        change (e.symm x).val ≤ (e.symm y).val
        simpa [e] using hxy
      have h1 := hanti hle
      dsimp only at h1 ⊢
      rw [he_apply, e.apply_symm_apply, he_apply, e.apply_symm_apply] at h1
      exact h1
  · intro h j
    have hj0 : j = i0 := by
      ext
      have hj_lt : j.val < 1 := (IntervalPartition.single_numBins T hT) ▸ j.isLt
      change j.val = 0
      omega
    subst hj0
    rcases h with hmono | hanti
    · refine Or.inl fun x y hxy ↦ ?_
      change (p ⟨(IntervalPartition.single T hT).lower i0 + x.val,
        (IntervalPartition.single T hT).add_lt_of_lt_length i0 x.isLt⟩).toReal ≤
        (p ⟨(IntervalPartition.single T hT).lower i0 + y.val,
          (IntervalPartition.single T hT).add_lt_of_lt_length i0 y.isLt⟩).toReal
      rw [he_apply x, he_apply y]
      exact hmono (by simpa [e] using hxy)
    · refine Or.inr fun x y hxy ↦ ?_
      change (p ⟨(IntervalPartition.single T hT).lower i0 + y.val,
        (IntervalPartition.single T hT).add_lt_of_lt_length i0 y.isLt⟩).toReal ≤
        (p ⟨(IntervalPartition.single T hT).lower i0 + x.val,
          (IntervalPartition.single T hT).add_lt_of_lt_length i0 x.isLt⟩).toReal
      rw [he_apply x, he_apply y]
      exact hanti (by simpa [e] using hxy)

/-- A probability mass function `p : PMF (Fin T)` is an `s`-component disjoint-interval
monotonic mixture if there exists a contiguous interval partition `Q : IntervalPartition T` with
`Q.numBins = s`, mixture weights `u : Fin s → ℝ` (`0 ≤ u j` and `∑ j, u j = 1`), and component
distributions `comp : Fin s → PMF (Fin T)` supported and monotonic (`MonotoneOn` or `AntitoneOn`)
on `Q.binSet j` such that `(p x).toReal = ∑ j, u j * (comp j x).toReal` for all `x : Fin T`. -/
def DisjointIntervalMixture (T s : ℕ) (p : PMF (Fin T)) : Prop :=
  ∃ (Q : IntervalPartition T) (hQ : Q.numBins = s) (u : Fin s → ℝ) (comp : Fin s → PMF (Fin T)),
    (∀ j : Fin s, 0 ≤ u j) ∧
    (∑ j : Fin s, u j = 1) ∧
    (∀ j : Fin s, (comp j).support ⊆ (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
    (∀ j : Fin s,
      MonotoneOn (fun x : Fin T ↦ (comp j x).toReal)
        (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T)) ∨
      AntitoneOn (fun x : Fin T ↦ (comp j x).toReal)
        (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
    (∀ x : Fin T, (p x).toReal = ∑ j : Fin s, u j * (comp j x).toReal)

/-- Definitional unfolding of `DisjointIntervalMixture`. -/
lemma disjointIntervalMixture_def (T s : ℕ) (p : PMF (Fin T)) :
    DisjointIntervalMixture T s p =
      (∃ (Q : IntervalPartition T) (hQ : Q.numBins = s) (u : Fin s → ℝ)
        (comp : Fin s → PMF (Fin T)),
        (∀ j : Fin s, 0 ≤ u j) ∧
        (∑ j : Fin s, u j = 1) ∧
        (∀ j : Fin s, (comp j).support ⊆ (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
        (∀ j : Fin s,
          MonotoneOn (fun x : Fin T ↦ (comp j x).toReal)
            (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T)) ∨
          AntitoneOn (fun x : Fin T ↦ (comp j x).toReal)
            (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
        (∀ x : Fin T, (p x).toReal = ∑ j : Fin s, u j * (comp j x).toReal)) := by rfl

/-- Equivalence characterization of `DisjointIntervalMixture`. -/
lemma disjointIntervalMixture_iff (T s : ℕ) (p : PMF (Fin T)) :
    DisjointIntervalMixture T s p ↔
      ∃ (Q : IntervalPartition T) (hQ : Q.numBins = s) (u : Fin s → ℝ)
        (comp : Fin s → PMF (Fin T)),
        (∀ j : Fin s, 0 ≤ u j) ∧
        (∑ j : Fin s, u j = 1) ∧
        (∀ j : Fin s, (comp j).support ⊆ (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
        (∀ j : Fin s,
          MonotoneOn (fun x : Fin T ↦ (comp j x).toReal)
            (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T)) ∨
          AntitoneOn (fun x : Fin T ↦ (comp j x).toReal)
            (Q.binSet ⟨j.val, hQ ▸ j.isLt⟩ : Set (Fin T))) ∧
        (∀ x : Fin T, (p x).toReal = ∑ j : Fin s, u j * (comp j x).toReal) := by
  exact Iff.rfl

private lemma localCoord_mem_binSet {T : ℕ} (Q : IntervalPartition T) (j : Fin Q.numBins)
    (x : Fin (Q.length j)) :
    (⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩ : Fin T) ∈ Q.binSet j := by
  rw [Q.mem_binSet_iff]
  have hx : x.val < Q.upper j - Q.lower j + 1 := Q.length_def j ▸ x.isLt
  have hle : Q.lower j ≤ Q.upper j := Q.lower_le_upper j
  dsimp only
  omega

/-- Every `s`-component disjoint-interval monotonic mixture is piecewise monotonic on an
interval partition with `s` bins. -/
theorem exists_isPiecewiseMonotone_of_disjointIntervalMixture {T s : ℕ} {p : PMF (Fin T)}
    (hp : DisjointIntervalMixture T s p) :
    ∃ Q : IntervalPartition T, Q.numBins = s ∧ IsPiecewiseMonotone Q p := by
  obtain ⟨Q, hQ, u, comp, hu_nn, _, hsupp, hmono, hmix⟩ := (disjointIntervalMixture_iff T s p).mp hp
  refine ⟨Q, hQ, (isPiecewiseMonotone_iff Q p).mpr fun j' ↦ ?_⟩
  let j : Fin s := ⟨j'.val, hQ ▸ j'.isLt⟩
  have hbin_val : ∀ y ∈ Q.binSet j', (p y).toReal = u j * (comp j y).toReal := by
    intro y hy
    rw [hmix y]
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj_not ↦
      False.elim (hj_not (Finset.mem_univ j)))
    let k' : Fin Q.numBins := ⟨k.val, hQ ▸ k.isLt⟩
    have hne' : j' ≠ k' := fun h ↦ hkj (Fin.ext (congrArg Fin.val h).symm)
    have hdisj := Q.pairwiseDisjoint_binSet (Set.mem_univ j') (Set.mem_univ k') hne'
    have hy_not_k : y ∉ Q.binSet k' := Finset.disjoint_left.mp hdisj hy
    have hy_not_supp : y ∉ (comp k).support := fun hmem ↦ hy_not_k (hsupp k hmem)
    rw [PMF.mem_support_iff, not_not] at hy_not_supp
    simp [hy_not_supp]
  let f : Fin (Q.length j') → Fin T := fun x ↦ ⟨Q.lower j' + x.val, Q.add_lt_of_lt_length j' x.isLt⟩
  have hf_mem : ∀ x : Fin (Q.length j'), f x ∈ Q.binSet j' := localCoord_mem_binSet Q j'
  have hf_mono : Monotone f := fun x y hxy ↦
    Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.mk_le_mk.mp hxy) (Q.lower j'))
  rcases hmono j with hmon | hant
  · refine Or.inl fun x y hxy ↦ ?_
    change (p (f x)).toReal ≤ (p (f y)).toReal
    rw [hbin_val (f x) (hf_mem x), hbin_val (f y) (hf_mem y)]
    exact mul_le_mul_of_nonneg_left (hmon (hf_mem x) (hf_mem y) (hf_mono hxy)) (hu_nn j)
  · refine Or.inr fun x y hxy ↦ ?_
    change (p (f y)).toReal ≤ (p (f x)).toReal
    rw [hbin_val (f x) (hf_mem x), hbin_val (f y) (hf_mem y)]
    exact mul_le_mul_of_nonneg_left (hant (hf_mem x) (hf_mem y) (hf_mono hxy)) (hu_nn j)

private noncomputable def binComponentPMF {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (j : Fin Q.numBins) : PMF (Fin T) := by
  classical
  exact if hw : Q.weight p j = 0 then
    PMF.pure ⟨Q.lower j, Q.lower_lt j⟩
  else
    PMF.ofFintype (fun x : Fin T ↦
      if x ∈ Q.binSet j then ENNReal.ofReal ((p x).toReal / Q.weight p j) else 0) (by
      have hnn : ∀ x ∈ Q.binSet j, 0 ≤ (p x).toReal / Q.weight p j :=
        fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg (Q.weight_nonneg p j)
      calc
        ∑ x : Fin T, (if x ∈ Q.binSet j then ENNReal.ofReal ((p x).toReal / Q.weight p j) else 0)
          = ∑ x ∈ Q.binSet j, ENNReal.ofReal ((p x).toReal / Q.weight p j) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
        _ = ENNReal.ofReal (∑ x ∈ Q.binSet j, (p x).toReal / Q.weight p j) :=
              (ENNReal.ofReal_sum_of_nonneg hnn).symm
        _ = ENNReal.ofReal (Q.weight p j / Q.weight p j) := by
              rw [← Finset.sum_div, Q.weight_def]
        _ = 1 := by rw [div_self hw, ENNReal.ofReal_one])

private lemma binComponentPMF_support {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (j : Fin Q.numBins) :
    (binComponentPMF Q p j).support ⊆ (Q.binSet j : Set (Fin T)) := by
  classical
  intro x hx
  rw [PMF.mem_support_iff] at hx
  dsimp [binComponentPMF] at hx
  split_ifs at hx with hw
  · rw [PMF.pure_apply] at hx
    have hxeq : x = ⟨Q.lower j, Q.lower_lt j⟩ := by
      by_contra hne
      exact hx (ite_eq_right hne)
    subst hxeq
    exact (Q.mem_binSet_iff j _).mpr ⟨le_rfl, Q.lower_le_upper j⟩
  · rw [PMF.ofFintype_apply] at hx
    by_contra hnot
    exact hx (ite_eq_right hnot)

private lemma binComponentPMF_toReal_of_ne_zero {T : ℕ} (Q : IntervalPartition T)
    (p : PMF (Fin T)) (j : Fin Q.numBins) (hw : Q.weight p j ≠ 0) {x : Fin T}
    (hx : x ∈ Q.binSet j) :
    (binComponentPMF Q p j x).toReal = (p x).toReal / Q.weight p j := by
  classical
  dsimp [binComponentPMF]
  rw [dite_eq_right hw, PMF.ofFintype_apply, ite_eq_left hx,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (Q.weight_nonneg p j))]

private lemma binComponentPMF_monotoneOn {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (hp : IsPiecewiseMonotone Q p) (j : Fin Q.numBins) :
    MonotoneOn (fun x : Fin T ↦ (binComponentPMF Q p j x).toReal) (Q.binSet j : Set (Fin T)) ∨
      AntitoneOn (fun x : Fin T ↦ (binComponentPMF Q p j x).toReal)
        (Q.binSet j : Set (Fin T)) := by
  classical
  by_cases hw : Q.weight p j = 0
  · refine Or.inr fun x hx y _hy hxy ↦ ?_
    dsimp [binComponentPMF]
    rw [dite_eq_left hw, PMF.pure_apply, PMF.pure_apply]
    let x₀ : Fin T := ⟨Q.lower j, Q.lower_lt j⟩
    have hx_ge : x₀ ≤ x := Fin.mk_le_mk.mpr ((Q.mem_binSet_iff j x).mp hx).1
    by_cases hy0 : y = x₀
    · have hx0 : x = x₀ := le_antisymm (hxy.trans hy0.le) hx_ge
      rw [hx0, hy0]
    · rw [ite_eq_right hy0, ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
  · have hw_pos : 0 < Q.weight p j := lt_of_le_of_ne (Q.weight_nonneg p j) (Ne.symm hw)
    have hcoord : ∀ z ∈ Q.binSet j, ∃ xz : Fin (Q.length j),
        z = ⟨Q.lower j + xz.val, Q.add_lt_of_lt_length j xz.isLt⟩ := by
      intro z hz
      rw [Q.mem_binSet_iff] at hz
      have hxz : z.val - Q.lower j < Q.length j := by rw [Q.length_def]; omega
      exact ⟨⟨z.val - Q.lower j, hxz⟩, Fin.ext (by dsimp; omega)⟩
    rcases (isPiecewiseMonotone_iff Q p).mp hp j with hmono | hanti
    · refine Or.inl fun x hx y hy hxy ↦ ?_
      dsimp only
      rw [binComponentPMF_toReal_of_ne_zero Q p j hw hx,
        binComponentPMF_toReal_of_ne_zero Q p j hw hy]
      obtain ⟨xx, rfl⟩ := hcoord x hx
      obtain ⟨yy, rfl⟩ := hcoord y hy
      have hxy' : xx ≤ yy := Fin.mk_le_mk.mpr (by
        have : Q.lower j + xx.val ≤ Q.lower j + yy.val := hxy
        omega)
      exact div_le_div_of_nonneg_right (hmono hxy') hw_pos.le
    · refine Or.inr fun x hx y hy hxy ↦ ?_
      dsimp only
      rw [binComponentPMF_toReal_of_ne_zero Q p j hw hx,
        binComponentPMF_toReal_of_ne_zero Q p j hw hy]
      obtain ⟨xx, rfl⟩ := hcoord x hx
      obtain ⟨yy, rfl⟩ := hcoord y hy
      have hxy' : xx ≤ yy := Fin.mk_le_mk.mpr (by
        have : Q.lower j + xx.val ≤ Q.lower j + yy.val := hxy
        omega)
      exact div_le_div_of_nonneg_right (hanti hxy') hw_pos.le

/-- Conversely, every `p : PMF (Fin T)` that is piecewise monotonic with respect to a contiguous
interval partition `Q : IntervalPartition T` with `Q.numBins = s` is an `s`-component
disjoint-interval monotonic mixture. -/
theorem disjointIntervalMixture_of_isPiecewiseMonotone {T s : ℕ} (Q : IntervalPartition T)
    (hQ : Q.numBins = s) (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    DisjointIntervalMixture T s p := by
  classical
  let e : Fin s ≃ Fin Q.numBins := finCongr hQ.symm
  let u : Fin s → ℝ := fun j ↦ Q.weight p (e j)
  let comp : Fin s → PMF (Fin T) := fun j ↦ binComponentPMF Q p (e j)
  refine (disjointIntervalMixture_iff T s p).mpr ⟨Q, hQ, u, comp,
    fun j ↦ Q.weight_nonneg p (e j), ?_, fun j ↦ binComponentPMF_support Q p (e j),
    fun j ↦ binComponentPMF_monotoneOn Q p hp (e j), fun x ↦ ?_⟩
  · dsimp [u]
    rw [e.sum_comp (fun j' ↦ Q.weight p j'), Q.sum_weight p]
  · have hx_mem : x ∈ Finset.univ.biUnion Q.binSet := by rw [Q.biUnion_binSet]; simp
    obtain ⟨j₀', _, hx_j₀⟩ := Finset.mem_biUnion.mp hx_mem
    let j₀ : Fin s := e.symm j₀'
    have hej₀ : e j₀ = j₀' := e.apply_symm_apply j₀'
    rw [Finset.sum_eq_single j₀]
    · dsimp [u, comp]
      rw [hej₀]
      by_cases hw : Q.weight p j₀' = 0
      · have hpx0 : (p x).toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
            ((Q.weight_def p j₀').symm.trans hw) x hx_j₀
        rw [hw, zero_mul, hpx0]
      · rw [binComponentPMF_toReal_of_ne_zero Q p j₀' hw hx_j₀, mul_div_cancel₀ _ hw]
    · intro k _ hkj
      have hne' : j₀' ≠ e k := fun h ↦ hkj (by dsimp [j₀]; rw [h, e.symm_apply_apply])
      have hdisj := Q.pairwiseDisjoint_binSet (Set.mem_univ j₀') (Set.mem_univ (e k)) hne'
      have hx_not_k : x ∉ Q.binSet (e k) := Finset.disjoint_left.mp hdisj hx_j₀
      have hx_not_supp : x ∉ (comp k).support :=
        fun hmem ↦ hx_not_k (binComponentPMF_support Q p (e k) hmem)
      rw [PMF.mem_support_iff, not_not] at hx_not_supp
      simp [comp, hx_not_supp]
    · intro hj_not
      exact False.elim (hj_not (Finset.mem_univ j₀))

end Definitions

/-! ### Piecewise-monotonic convergence bounds -/

section ConvergenceBounds

/-- For integers `2 ≤ m ≤ T`, `Real.logb 2 m * ((m : ℝ) / ((m : ℝ) - 1))` is monotone in `m`. -/
theorem logb_mul_div_sub_one_mono {m T : ℕ} (hm : 2 ≤ m) (hmT : m ≤ T) :
    Real.logb 2 m * ((m : ℝ) / ((m : ℝ) - 1)) ≤ Real.logb 2 T * ((T : ℝ) / ((T : ℝ) - 1)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmT_real : (m : ℝ) ≤ T := by exact_mod_cast hmT
  have hm_pos : (0 : ℝ) < m := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_div : Real.log m - Real.log T ≤ (m : ℝ) / T - 1 := by
    rw [← Real.log_div hm_pos.ne' hT_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm_pos hT_pos)
  have hlog_m : Real.log m ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
  have hid :
      ((m : ℝ) - 1) * (T : ℝ) * Real.log T - ((T : ℝ) - 1) * (m : ℝ) * Real.log m =
        ((T : ℝ) - m) * ((m : ℝ) - 1 - Real.log m) +
          ((m : ℝ) - 1) * (T : ℝ) * ((m : ℝ) / T - 1 - (Real.log m - Real.log T)) := by
    field_simp [hT_pos.ne']
    ring
  have hterm1 : 0 ≤ ((T : ℝ) - m) * ((m : ℝ) - 1 - Real.log m) :=
    mul_nonneg (sub_nonneg.mpr hmT_real) (sub_nonneg.mpr hlog_m)
  have hterm2 :
      0 ≤ ((m : ℝ) - 1) * (T : ℝ) * ((m : ℝ) / T - 1 - (Real.log m - Real.log T)) :=
    mul_nonneg (mul_nonneg hm1_pos.le hT_pos.le) (sub_nonneg.mpr hlog_div)
  have hnum_le :
      ((T : ℝ) - 1) * (m : ℝ) * Real.log m ≤ ((m : ℝ) - 1) * (T : ℝ) * Real.log T := by
    linarith
  rw [Real.logb, Real.logb, div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    Real.log m * (m : ℝ) * (Real.log 2 * ((T : ℝ) - 1))
      = Real.log 2 * (((T : ℝ) - 1) * (m : ℝ) * Real.log m) := by ring
    _ ≤ Real.log 2 * (((m : ℝ) - 1) * (T : ℝ) * Real.log T) :=
        mul_le_mul_of_nonneg_left hnum_le hlog2_pos.le
    _ = Real.log T * (T : ℝ) * (Real.log 2 * ((m : ℝ) - 1)) := by ring

private noncomputable def binBudget {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (s k : ℕ) (j : Fin Q.numBins) : ℕ :=
  2 + Nat.floor (((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j)

private lemma two_le_binBudget {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (s k : ℕ) (j : Fin Q.numBins) : 2 ≤ binBudget Q p s k j :=
  Nat.le_add_right 2 _

private lemma sum_binBudget_le {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    {s k : ℕ} (hQ : Q.numBins = s) (hk : 2 * s < k) :
    ∑ j : Fin Q.numBins, binBudget Q p s k j ≤ k := by
  have hk_gt : 2 * (s : ℝ) < k := by exact_mod_cast hk
  have hk_rem_nn : 0 ≤ (k : ℝ) - 2 * (s : ℝ) := by linarith
  have hterm : ∀ j : Fin Q.numBins,
      (binBudget Q p s k j : ℝ) ≤ 2 + ((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j := by
    intro j
    rw [binBudget, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add_right (Nat.floor_le (mul_nonneg hk_rem_nn (Q.weight_nonneg p j))) 2
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  calc
    ∑ j : Fin Q.numBins, (binBudget Q p s k j : ℝ)
      ≤ ∑ j : Fin Q.numBins, (2 + ((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Q.numBins : ℝ) * 2 + ((k : ℝ) - 2 * (s : ℝ)) * ∑ j : Fin Q.numBins, Q.weight p j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = (k : ℝ) := by
        rw [Q.sum_weight p, hQ]
        ring

private lemma mul_weight_lt_binBudget_sub_one {T : ℕ} (Q : IntervalPartition T) (p : PMF (Fin T))
    (s k : ℕ) (j : Fin Q.numBins) :
    ((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j < (binBudget Q p s k j : ℝ) - 1 := by
  rw [binBudget, Nat.cast_add, Nat.cast_ofNat]
  linarith [Nat.lt_floor_add_one (((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j)]

private lemma exists_subPartition_of_piecewiseMonotone {T : ℕ}
    (Q : IntervalPartition T) (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p)
    (j : Fin Q.numBins) (k_j : ℕ) (hk_j : 2 ≤ k_j) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_bound : Q.weight p j ≠ 0 →
      Q.weight p j * ((3 * Real.logb 2 (Q.length j) / ((k_j : ℝ) - 1)) *
        ((Q.length j : ℝ) / ((Q.length j : ℝ) - 1))) ≤ C) :
    ∃ Bj : IntervalPartition (Q.length j), Bj.numBins ≤ k_j ∧
      (if h : Q.weight p j = 0 then (0 : ℝ) else
        Q.weight p j * (Bj.bitCostBase 2 (Q.blockPMF p j h) -
          pmfEntropyBase 2 (Q.blockPMF p j h))) ≤ C := by
  by_cases hw : Q.weight p j = 0
  · refine ⟨IntervalPartition.single (Q.length j) (Q.length_pos j), ?_, ?_⟩
    · rw [IntervalPartition.single_numBins]
      omega
    · rw [dite_eq_left hw]
      exact hC_nn
  · obtain ⟨Bj, hnum, hgap⟩ := exists_intervalPartition_monotonic_bound_of_pos
      (Q.length_pos j) hk_j (Q.blockPMF p j hw) (isPiecewiseMonotone_blockPMF hp j hw)
    refine ⟨Bj, hnum, ?_⟩
    rw [dite_eq_right hw]
    exact (mul_le_mul_of_nonneg_left hgap (Q.weight_nonneg p j)).trans (hC_bound hw)

/-- For integers `1 ≤ s`, `2 ≤ T`, and `2 * s < k`, any contiguous interval partition
`Q : IntervalPartition T` with `Q.numBins = s`, and any `p : PMF (Fin T)` satisfying
`IsPiecewiseMonotone Q p`, there exists a contiguous interval partition `B : IntervalPartition T`
with `B.numBins ≤ k` such that
`B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
  (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1))`. -/
theorem exists_intervalPartition_piecewiseMonotone_bound {T s k : ℕ}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (Q : IntervalPartition T) (hQ : Q.numBins = s)
    (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  have _hs_pos : 0 < s := hs
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hk_gt : 2 * (s : ℝ) < k := by exact_mod_cast hk
  have hk_rem_pos : (0 : ℝ) < (k : ℝ) - 2 * (s : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogbT_pos : 0 < Real.logb 2 T := div_pos hlogT_pos hlog2_pos
  set C : ℝ := (3 * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1))
  have hC_pos : 0 < C :=
    mul_pos (div_pos (mul_pos (by norm_num) hlogbT_pos) hk_rem_pos) (div_pos (by linarith) hT1_pos)
  have hsub : ∀ j : Fin Q.numBins, ∃ Bj : IntervalPartition (Q.length j),
      Bj.numBins ≤ binBudget Q p s k j ∧
      (if h : Q.weight p j = 0 then (0 : ℝ) else
        Q.weight p j * (Bj.bitCostBase 2 (Q.blockPMF p j h) -
          pmfEntropyBase 2 (Q.blockPMF p j h))) ≤ C := by
    intro j
    refine exists_subPartition_of_piecewiseMonotone Q p hp j
      (binBudget Q p s k j) (two_le_binBudget Q p s k j) hC_pos.le fun hw_ne ↦ ?_
    have hw_pos : 0 < Q.weight p j := lt_of_le_of_ne (Q.weight_nonneg p j) (Ne.symm hw_ne)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Q.length_pos j)) with hlen1 | hlen2
    · rw [← hlen1, Nat.cast_one, Real.logb_one]
      simp [hC_pos.le]
    · have hlen_le : Q.length j ≤ T :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq Q.sum_length
      have hlog_mono := logb_mul_div_sub_one_mono hlen2 hlen_le
      have hden_pos : 0 < ((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j := mul_pos hk_rem_pos hw_pos
      have hden_lt := mul_weight_lt_binBudget_sub_one Q p s k j
      have hdiv_le : 3 / ((binBudget Q p s k j : ℝ) - 1) ≤
          3 / (((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden_lt.le
      have hlen2_real : (2 : ℝ) ≤ Q.length j := by exact_mod_cast hlen2
      have hlogb_m_nn : 0 ≤ Real.logb 2 (Q.length j) :=
        div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
      calc
        Q.weight p j * ((3 * Real.logb 2 (Q.length j) / ((binBudget Q p s k j : ℝ) - 1)) *
            ((Q.length j : ℝ) / ((Q.length j : ℝ) - 1)))
          = Q.weight p j * ((3 / ((binBudget Q p s k j : ℝ) - 1)) *
              (Real.logb 2 (Q.length j) * ((Q.length j : ℝ) / ((Q.length j : ℝ) - 1)))) := by
              ring
        _ ≤ Q.weight p j * ((3 / (((k : ℝ) - 2 * (s : ℝ)) * Q.weight p j)) *
              (Real.logb 2 T * ((T : ℝ) / ((T : ℝ) - 1)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le hlog_mono
                (mul_nonneg hlogb_m_nn (div_nonneg (by linarith) (by linarith)))
                (div_nonneg (by norm_num) (by linarith))) hw_pos.le
        _ = C := by
              dsimp [C]
              field_simp [hw_pos.ne', hk_rem_pos.ne', hT1_pos.ne']
  let B_sub : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j) :=
    fun j ↦ Classical.choose (hsub j)
  have hB_num : ∀ j : Fin Q.numBins, (B_sub j).numBins ≤ binBudget Q p s k j :=
    fun j ↦ (Classical.choose_spec (hsub j)).1
  have hB_gap : ∀ j : Fin Q.numBins,
      (if h : Q.weight p j = 0 then (0 : ℝ) else
        Q.weight p j * ((B_sub j).bitCostBase 2 (Q.blockPMF p j h) -
          pmfEntropyBase 2 (Q.blockPMF p j h))) ≤ C :=
    fun j ↦ (Classical.choose_spec (hsub j)).2
  refine ⟨Q.bind B_sub, ?_, ?_⟩
  · rw [Q.bind_numBins]
    exact (Finset.sum_le_sum fun j _ ↦ hB_num j).trans (sum_binBudget_le Q p hQ hk)
  · have hgap : (Q.bind B_sub).bitCostBase 2 p - pmfEntropyBase 2 p ≤
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) := by
      rw [Q.bitCostBase_bind_sub_pmfEntropyBase_blockPMF B_sub 2 p]
      calc
        ∑ j : Fin Q.numBins, (if h : Q.weight p j = 0 then (0 : ℝ) else
            Q.weight p j * ((B_sub j).bitCostBase 2 (Q.blockPMF p j h) -
              pmfEntropyBase 2 (Q.blockPMF p j h)))
          ≤ ∑ _j : Fin Q.numBins, C := Finset.sum_le_sum fun j _ ↦ hB_gap j
        _ = (Q.numBins : ℝ) * C := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) *
              ((T : ℝ) / ((T : ℝ) - 1)) := by
            rw [hQ]
            dsimp [C]
            ring
    linarith

/-- Extension of `exists_intervalPartition_piecewiseMonotone_bound` to partitions `Q` with
`Q.numBins ≤ s` (when `2 * s < k`). -/
theorem exists_intervalPartition_piecewiseMonotone_bound_of_le {T s k : ℕ}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (Q : IntervalPartition T) (hQ : Q.numBins ≤ s)
    (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  have _hs_pos : 0 < s := hs
  have hm_pos : 1 ≤ Q.numBins := Q.numBins_pos (by omega)
  have hmk : 2 * Q.numBins < k := by omega
  obtain ⟨B, hnum, hcost⟩ :=
    exists_intervalPartition_piecewiseMonotone_bound hm_pos hT hmk Q rfl p hp
  refine ⟨B, hnum, hcost.trans ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hm_real : (Q.numBins : ℝ) ≤ s := by exact_mod_cast hQ
  have hk_real : (2 : ℝ) * s < k := by exact_mod_cast hk
  have hden_s : (0 : ℝ) < (k : ℝ) - 2 * (s : ℝ) := by linarith
  have hden_m : (0 : ℝ) < (k : ℝ) - 2 * (Q.numBins : ℝ) := by linarith
  have hfrac : (Q.numBins : ℝ) / ((k : ℝ) - 2 * (Q.numBins : ℝ)) ≤
      (s : ℝ) / ((k : ℝ) - 2 * (s : ℝ)) := by
    rw [div_le_div_iff₀ hden_m hden_s]
    nlinarith
  have hlogb_nn : 0 ≤ Real.logb 2 T :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  have htail_nn : 0 ≤ 3 * Real.logb 2 T * ((T : ℝ) / ((T : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by norm_num) hlogb_nn) (div_nonneg (by linarith) hT1_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hfrac htail_nn
  have heq1 : (Q.numBins : ℝ) / ((k : ℝ) - 2 * (Q.numBins : ℝ)) *
      (3 * Real.logb 2 T * ((T : ℝ) / ((T : ℝ) - 1))) =
      (3 * (Q.numBins : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (Q.numBins : ℝ))) *
        ((T : ℝ) / ((T : ℝ) - 1)) := by ring
  have heq2 : (s : ℝ) / ((k : ℝ) - 2 * (s : ℝ)) *
      (3 * Real.logb 2 T * ((T : ℝ) / ((T : ℝ) - 1))) =
      (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) *
        ((T : ℝ) / ((T : ℝ) - 1)) := by ring
  linarith

/-- Binned bit-cost convergence bound for `s`-component disjoint-interval monotonic mixture
distributions `DisjointIntervalMixture T s p` (`1 ≤ s`, `2 ≤ T`, `2 * s < k`). -/
theorem exists_intervalPartition_disjointIntervalMixture_bound {T s k : ℕ}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (p : PMF (Fin T)) (hp : DisjointIntervalMixture T s p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * ((T : ℝ) / ((T : ℝ) - 1)) := by
  obtain ⟨Q, hQ, hpw⟩ := exists_isPiecewiseMonotone_of_disjointIntervalMixture hp
  exact exists_intervalPartition_piecewiseMonotone_bound hs hT hk Q hQ p hpw

/-- Simplified practical binned bit-cost bound for `s`-piecewise-monotonic PMFs (`1 ≤ s`,
`2 ≤ T`, `2 * s < k`), using `T / (T - 1) ≤ 2`. -/
theorem exists_intervalPartition_piecewiseMonotone_simplified_bound {T s k : ℕ}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (Q : IntervalPartition T) (hQ : Q.numBins = s)
    (p : PMF (Fin T)) (hp : IsPiecewiseMonotone Q p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        6 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ)) := by
  obtain ⟨B, hnum, hcost⟩ :=
    exists_intervalPartition_piecewiseMonotone_bound hs hT hk Q hQ p hp
  refine ⟨B, hnum, hcost.trans ?_⟩
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith
  have hdiv2 : (T : ℝ) / ((T : ℝ) - 1) ≤ 2 := (div_le_iff₀ hT1_pos).mpr (by linarith)
  have hk_gt : 2 * (s : ℝ) < k := by exact_mod_cast hk
  have hk_rem_pos : (0 : ℝ) < (k : ℝ) - 2 * (s : ℝ) := by linarith
  have hlogb_nn : 0 ≤ Real.logb 2 T :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  have hpref_nn : 0 ≤ 3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg s)) hlogb_nn)
      hk_rem_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv2 hpref_nn
  have heq : (3 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ))) * 2 =
      6 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ)) := by ring
  linarith

/-- Simplified practical binned bit-cost bound for `s`-component disjoint-interval monotonic
mixture distributions (`1 ≤ s`, `2 ≤ T`, `2 * s < k`), using `T / (T - 1) ≤ 2`. -/
theorem exists_intervalPartition_disjointIntervalMixture_simplified_bound {T s k : ℕ}
    (hs : 1 ≤ s) (hT : 2 ≤ T) (hk : 2 * s < k)
    (p : PMF (Fin T)) (hp : DisjointIntervalMixture T s p) :
    ∃ B : IntervalPartition T, B.numBins ≤ k ∧
      B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
        6 * (s : ℝ) * Real.logb 2 T / ((k : ℝ) - 2 * (s : ℝ)) := by
  obtain ⟨Q, hQ, hpw⟩ := exists_isPiecewiseMonotone_of_disjointIntervalMixture hp
  exact exists_intervalPartition_piecewiseMonotone_simplified_bound hs hT hk Q hQ p hpw

end ConvergenceBounds

/-! ### Unimodal non-vacuity witness on `Fin 8` -/

section Witnesses

/-- Non-vacuity witness on `Fin 8`: an explicit unimodal distribution `p` with `s = 2` pieces
(`[0, 3]` strictly increasing and `[4, 7]` strictly decreasing) that is neither globally monotone
nor globally antitone, satisfies `IsPiecewiseMonotone Q p`, and satisfies the piecewise-monotonic
convergence bound for every `k > 4`. -/
theorem exists_fin_eight_bimodal_piecewiseMonotone :
    ∃ (Q : IntervalPartition 8) (hQ : Q.numBins = 2) (p : PMF (Fin 8)),
      StrictMono (fun x : Fin (Q.length ⟨0, by omega⟩) ↦
        (p ⟨Q.lower ⟨0, by omega⟩ + x.val, Q.add_lt_of_lt_length ⟨0, by omega⟩ x.isLt⟩).toReal) ∧
      StrictAnti (fun x : Fin (Q.length ⟨1, by omega⟩) ↦
        (p ⟨Q.lower ⟨1, by omega⟩ + x.val, Q.add_lt_of_lt_length ⟨1, by omega⟩ x.isLt⟩).toReal) ∧
      IsPiecewiseMonotone Q p ∧
      ¬ Monotone (fun x : Fin 8 ↦ (p x).toReal) ∧
      ¬ Antitone (fun x : Fin 8 ↦ (p x).toReal) ∧
      ∀ k : ℕ, 4 < k →
        ∃ B : IntervalPartition 8, B.numBins ≤ k ∧
          B.bitCostBase 2 p ≤ pmfEntropyBase 2 p +
            (3 * (2 : ℝ) * Real.logb 2 8 / ((k : ℝ) - 2 * (2 : ℝ))) *
              ((8 : ℝ) / ((8 : ℝ) - 1)) := by
  let Q : IntervalPartition 8 :=
    { numBins := 2
      lower := ![0, 4]
      upper := ![3, 7]
      lower_le_upper := by intro i; fin_cases i <;> decide
      empty_iff := by decide
      lower_zero := by intro _; rfl
      upper_last := by intro _; rfl
      succ_lower := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rfl }
  let f : Fin 8 → ℝ := ![1 / 20, 2 / 20, 3 / 20, 4 / 20, 4 / 20, 3 / 20, 2 / 20, 1 / 20]
  have hf_nn : ∀ x : Fin 8, 0 ≤ f x := by
    intro x
    fin_cases x <;> norm_num [f]
  have hf_sum : ∑ x : Fin 8, f x = 1 := by
    rw [Fin.sum_univ_eight]
    dsimp [f]
    norm_num
  let p : PMF (Fin 8) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (f x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf_nn x), hf_sum, ENNReal.ofReal_one])
  have hp_toReal : ∀ x : Fin 8, (p x).toReal = f x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hf_nn x)]
  have hstrict_mono : StrictMono (fun x : Fin (Q.length ⟨0, by decide⟩) ↦
      (p ⟨Q.lower ⟨0, by decide⟩ + x.val,
        Q.add_lt_of_lt_length ⟨0, by decide⟩ x.isLt⟩).toReal) := by
    rintro ⟨xv, hx⟩ ⟨yv, hy⟩ hxy
    rw [Q.length_def] at hx hy
    have hx4 : xv < 4 := hx
    have hy4 : yv < 4 := hy
    change (p ⟨Q.lower ⟨0, by decide⟩ + xv, _⟩).toReal <
      (p ⟨Q.lower ⟨0, by decide⟩ + yv, _⟩).toReal
    rw [hp_toReal, hp_toReal]
    have hlt : xv < yv := hxy
    interval_cases xv <;> interval_cases yv <;> first | omega | norm_num [Q, f]
  have hstrict_anti : StrictAnti (fun x : Fin (Q.length ⟨1, by decide⟩) ↦
      (p ⟨Q.lower ⟨1, by decide⟩ + x.val,
        Q.add_lt_of_lt_length ⟨1, by decide⟩ x.isLt⟩).toReal) := by
    rintro ⟨xv, hx⟩ ⟨yv, hy⟩ hxy
    rw [Q.length_def] at hx hy
    have hx4 : xv < 4 := hx
    have hy4 : yv < 4 := hy
    change (p ⟨Q.lower ⟨1, by decide⟩ + yv, _⟩).toReal <
      (p ⟨Q.lower ⟨1, by decide⟩ + xv, _⟩).toReal
    rw [hp_toReal, hp_toReal]
    have hlt : xv < yv := hxy
    interval_cases xv <;> interval_cases yv <;> first | omega | norm_num [Q, f]
  have hpw : IsPiecewiseMonotone Q p := by
    rw [isPiecewiseMonotone_iff]
    intro j
    fin_cases j
    · exact Or.inl hstrict_mono.monotone
    · exact Or.inr hstrict_anti.antitone
  have hnot_mono : ¬ Monotone (fun x : Fin 8 ↦ (p x).toReal) := by
    intro hm
    have hle := hm (by decide : (4 : Fin 8) ≤ 7)
    simp only [hp_toReal] at hle
    norm_num [f] at hle
  have hnot_anti : ¬ Antitone (fun x : Fin 8 ↦ (p x).toReal) := by
    intro ha
    have hle := ha (by decide : (0 : Fin 8) ≤ 3)
    simp only [hp_toReal] at hle
    norm_num [f] at hle
  refine ⟨Q, rfl, p, hstrict_mono, hstrict_anti, hpw, hnot_mono, hnot_anti, fun k hk ↦ ?_⟩
  exact exists_intervalPartition_piecewiseMonotone_bound (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 8) hk Q rfl p hpw

end Witnesses

end PaperLib.InformationTheory

end
