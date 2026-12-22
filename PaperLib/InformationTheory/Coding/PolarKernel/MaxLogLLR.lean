/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PolarKernel.Arikan
public import PaperLib.InformationTheory.Coding.PolarKernel.Basic

import Mathlib.Tactic.FinCases

/-!
# Max-Log Bit LLRs and Logarithmic Path-Score Equivalence for Arıkan's Kernel

This module bridges the general binary polarization kernel framework (`PolarKernel.Basic`) with
Arıkan's recursive min-sum and check-node LLR calculus (`PolarKernel.Arikan`), defining the
approximate max-log bit log-likelihood ratio `InformationTheory.polarApproxBitLLR` and proving the
exact logarithmic path-score characterization for `InformationTheory.polarTransformMatrix t`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.polarApproxBitLLR`: approximate max-log bit LLR
  $\ln(\widetilde W_n^{(i)}(u_0^{i-1}.0 \mid y) / \widetilde W_n^{(i)}(u_0^{i-1}.1 \mid y))$.

## Main results

* `InformationTheory.polarApproxBitLLR_def`: definitional unfolding of
  `InformationTheory.polarApproxBitLLR`.
* `InformationTheory.polarApproxBitLLR_eq_log_sub`: difference-of-logarithms formula
  `R(0) - R(1)` for `InformationTheory.polarApproxBitLLR` under positive prefix weights.
* `InformationTheory.arikanLLR_eq_polarApproxBitLLR`: exact equivalence between
  `InformationTheory.arikanLLR` and `InformationTheory.polarApproxBitLLR` for channels with
  positive transition weights.
* `InformationTheory.arikanPathScore_eq_log_sub_max`: exact logarithmic characterization of
  `InformationTheory.arikanPathScore` up to the global maximum log-likelihood constant.
* `InformationTheory.arikanPathScore_eq_log_sub_max_bsc_witness`: concrete binary symmetric
  channel witness for `InformationTheory.arikanPathScore_eq_log_sub_max`.

## References

* E. Arıkan, *Channel Polarization: A Method for Constructing Capacity-Achieving Codes for
  Symmetric Binary-Input Memoryless Channels*, IEEE Trans. Inform. Theory **55** (2009), no. 7,
  3051–3073, doi:10.1109/tit.2009.2021379.
* A. Balatsoukas-Stimming, M. Bastani Parizi, and A. P. Burg, *LLR-Based Successive Cancellation
  List Decoding of Polar Codes*, IEEE Trans. Signal Process. **63** (2015), no. 19, 5165–5179,
  doi:10.1109/tsp.2015.2439211.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008,
  doi:10.1017/cbo9780511791338, ISBN 978-0-521-85229-6.
* Grigorii Trofimiuk, Peter Trifonov, *Window Processing of Binary Polarization Kernels*,
  arXiv:2010.07884 (2021) (source licensed under CC BY 4.0).

## Tags

polar codes, max-log LLR, successive cancellation decoding, path score, Arikan kernel
-/

public section

noncomputable section

open scoped BigOperators
open Finset Matrix

namespace InformationTheory

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin1_eq_const {α : Type*} (v : Fin 1 → α) (c : α) (hv : v 0 = c) :
    v = fun _ : Fin 1 ↦ c := by
  ext k
  obtain rfl : k = 0 := Fin.ext (by omega)
  exact hv

/-- Approximate max-log bit LLR
$\ln \frac{\widetilde W_n^{(i)}(u_0^{i-1}.0 \mid y)}{\widetilde W_n^{(i)}(u_0^{i-1}.1 \mid y)}$
of the $i$-th polarized bit given previous prefix `uPrev : Fin i → ZMod 2` and output word `y`. -/
@[expose] def polarApproxBitLLR {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y) : ℝ :=
  Real.log (polarApproxPrefixWeight W G i (Fin.snoc uPrev 0) y /
    polarApproxPrefixWeight W G i (Fin.snoc uPrev 1) y)

/-- Definitional unfolding of `polarApproxBitLLR`. -/
lemma polarApproxBitLLR_def {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y) :
    polarApproxBitLLR W G i uPrev y =
      Real.log (polarApproxPrefixWeight W G i (Fin.snoc uPrev 0) y /
        polarApproxPrefixWeight W G i (Fin.snoc uPrev 1) y) :=
  rfl

/-- Difference-of-logarithms formula `R(0) - R(1)` for `polarApproxBitLLR`. -/
theorem polarApproxBitLLR_eq_log_sub {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (i : ℕ) (uPrev : Fin i → ZMod 2) (y : Fin n → Y)
    (h0 : 0 < polarApproxPrefixWeight W G i (Fin.snoc uPrev 0) y)
    (h1 : 0 < polarApproxPrefixWeight W G i (Fin.snoc uPrev 1) y) :
    polarApproxBitLLR W G i uPrev y =
      Real.log (polarApproxPrefixWeight W G i (Fin.snoc uPrev 0) y) -
        Real.log (polarApproxPrefixWeight W G i (Fin.snoc uPrev 1) y) :=
  Real.log_div h0.ne' h1.ne'

/-- Exact equivalence between `arikanLLR` and `polarApproxBitLLR` for channels with positive
transition weights. -/
theorem arikanLLR_eq_polarApproxBitLLR {Y : Type*} (W : ZMod 2 → Y → ℝ) (t i : ℕ)
    (hi : i < 2 ^ t) (v : Fin i → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) :
    arikanLLR t i v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
      polarApproxBitLLR W (polarTransformMatrix t) i v yOut :=
  arikanLLR_eq_log_ratio W t i hi v yOut hy

private lemma polarApproxPrefixWeight_zero_snoc {Y : Type*} {n : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin n) (Fin n) (ZMod 2)) (hn : 0 < n) (b : ZMod 2) (yOut : Fin n → Y) :
    polarApproxPrefixWeight W K 0 (fun _ : Fin 1 ↦ b) yOut =
      sSup ((fun w : Fin n → ZMod 2 ↦ channelBlockLikelihood W (w ᵥ* K) yOut) ''
        {w | w ⟨0, hn⟩ = b}) := by
  rw [polarApproxPrefixWeight_eq_sSup]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_polarPrefixFinset_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw ⟨0, Nat.one_pos⟩ hn, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, fun k hk ↦ ?_, rfl⟩
    obtain rfl : k = 0 := Fin.ext (by omega)
    exact hw

private lemma mem_polarPrefixFinset_snoc_of {n i : ℕ} {v : Fin (i + 1) → ZMod 2}
    {w : Fin n → ZMod 2} (hw : w ∈ polarPrefixFinset n i v) (hi : i + 1 < n) (b : ZMod 2)
    (hbit : w ⟨i + 1, hi⟩ = b) : w ∈ polarPrefixFinset n (i + 1) (Fin.snoc v b) := by
  rw [mem_polarPrefixFinset_iff] at hw ⊢
  intro k hk
  induction k using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact hbit
  | cast j => rw [Fin.snoc_castSucc]; exact hw j hk

private lemma polarApproxPrefixWeight_succ_eq_max {Y : Type*} {n i : ℕ} (W : ZMod 2 → Y → ℝ)
    (K : Matrix (Fin n) (Fin n) (ZMod 2)) (hi : i + 1 < n) (v : Fin (i + 1) → ZMod 2)
    (yOut : Fin n → Y) :
    polarApproxPrefixWeight W K i v yOut =
      max (polarApproxPrefixWeight W K (i + 1) (Fin.snoc v 0) yOut)
        (polarApproxPrefixWeight W K (i + 1) (Fin.snoc v 1) yOut) := by
  have hpart : polarPrefixFinset n i v =
      polarPrefixFinset n (i + 1) (Fin.snoc v 0) ∪
      polarPrefixFinset n (i + 1) (Fin.snoc v 1) := by
    ext w
    rw [Finset.mem_union]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · rcases zmod2_cases (w ⟨i + 1, hi⟩) with hbit | hbit
      · exact Or.inl (mem_polarPrefixFinset_snoc_of hw hi 0 hbit)
      · exact Or.inr (mem_polarPrefixFinset_snoc_of hw hi 1 hbit)
    · rw [mem_polarPrefixFinset_iff, mem_polarPrefixFinset_iff, mem_polarPrefixFinset_iff]
      rintro (hw | hw) k hk
      · have h := hw k.castSucc hk
        rwa [Fin.snoc_castSucc] at h
      · have h := hw k.castSucc hk
        rwa [Fin.snoc_castSucc] at h
  rw [polarApproxPrefixWeight_def, polarApproxPrefixWeight_def, polarApproxPrefixWeight_def]
  simp_rw [hpart]
  exact Finset.sup'_union (polarPrefixFinset_nonempty n (i + 1) (Fin.snoc v 0))
    (polarPrefixFinset_nonempty n (i + 1) (Fin.snoc v 1)) _

private lemma log_div_max_eq_scPathPenalty {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : ZMod 2) :
    Real.log (if v = 0 then a else b) - Real.log (max a b) =
      scPathPenalty (Real.log (a / b)) v := by
  rw [scPathPenalty_eq_min, Real.log_div ha.ne' hb.ne']
  rcases zmod2_cases v with rfl | rfl
  · simp only [↓reduceIte, one_mul]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact (min_eq_left (sub_nonpos.mpr (Real.log_le_log ha hab))).symm
    · rw [max_eq_left hab, sub_self]
      exact (min_eq_right (sub_nonneg.mpr (Real.log_le_log hb hab))).symm
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, neg_one_mul, neg_sub]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, sub_self]
      exact (min_eq_right (sub_nonneg.mpr (Real.log_le_log ha hab))).symm
    · rw [max_eq_left hab]
      exact (min_eq_left (sub_nonpos.mpr (Real.log_le_log hb hab))).symm

/-- Exact log-domain characterization of `arikanPathScore`: for any channel with positive
transition weights, `arikanPathScore t i v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k)))`
equals `Real.log (polarApproxPrefixWeight W (polarTransformMatrix t) i v yOut)` minus the global
maximum log-likelihood
`Real.log (⨆ w, channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut)`. -/
theorem arikanPathScore_eq_log_sub_max {Y : Type*} (W : ZMod 2 → Y → ℝ) (t i : ℕ)
    (hi : i < 2 ^ t) (v : Fin (i + 1) → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) :
    arikanPathScore t i v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
      Real.log (polarApproxPrefixWeight W (polarTransformMatrix t) i v yOut) -
        Real.log (⨆ w : Fin (2 ^ t) → ZMod 2,
          channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut) := by
  let llr : Fin (2 ^ t) → ℝ := fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))
  induction i with
  | zero =>
    -- Step 1: Base case `i = 0`, decomposing the global supremum by `w 0 ∈ {0, 1}`.
    rw [arikanPathScore_zero]
    have h0_lt : 0 < 2 ^ t := Nat.one_le_two_pow
    have hllr0 : arikanLLR t 0 Fin.elim0 llr =
        Real.log
          (polarApproxPrefixWeight W (polarTransformMatrix t) 0 (fun _ : Fin 1 ↦ 0) yOut /
           polarApproxPrefixWeight W (polarTransformMatrix t) 0 (fun _ : Fin 1 ↦ 1) yOut) := by
      have hs0 : @Fin.snoc 0 (fun _ ↦ ZMod 2) Fin.elim0 0 = (fun _ : Fin 1 ↦ 0) :=
        fin1_eq_const _ 0 rfl
      have hs1 : @Fin.snoc 0 (fun _ ↦ ZMod 2) Fin.elim0 1 = (fun _ : Fin 1 ↦ 1) :=
        fin1_eq_const _ 1 rfl
      rw [arikanLLR_eq_log_ratio W t 0 h0_lt Fin.elim0 yOut hy, hs0, hs1]
    let A₀ := polarApproxPrefixWeight W (polarTransformMatrix t) 0 (fun _ : Fin 1 ↦ 0) yOut
    let A₁ := polarApproxPrefixWeight W (polarTransformMatrix t) 0 (fun _ : Fin 1 ↦ 1) yOut
    have hA₀ : 0 < A₀ := polarApproxPrefixWeight_pos W (polarTransformMatrix t) 0 _ yOut hy
    have hA₁ : 0 < A₁ := polarApproxPrefixWeight_pos W (polarTransformMatrix t) 0 _ yOut hy
    have hM_eq : (⨆ w : Fin (2 ^ t) → ZMod 2,
        channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut) = max A₀ A₁ := by
      have hset : (Set.univ : Set (Fin (2 ^ t) → ZMod 2)) =
          {w | w ⟨0, h0_lt⟩ = 0} ∪ {w | w ⟨0, h0_lt⟩ = 1} := by
        ext w
        simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
        exact zmod2_cases (w ⟨0, h0_lt⟩)
      have himg : Set.range (fun w : Fin (2 ^ t) → ZMod 2 ↦
          channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut) =
          ((fun w ↦ channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut) ''
            {w | w ⟨0, h0_lt⟩ = 0}) ∪
          ((fun w ↦ channelBlockLikelihood W (w ᵥ* polarTransformMatrix t) yOut) ''
            {w | w ⟨0, h0_lt⟩ = 1}) := by
        rw [← Set.image_univ, hset, Set.image_union]
      rw [← sSup_range, himg,
        csSup_union
          (Set.Finite.bddAbove ((Set.finite_univ.subset (Set.subset_univ _)).image _))
          ⟨_, ⟨0, rfl, rfl⟩⟩
          (Set.Finite.bddAbove ((Set.finite_univ.subset (Set.subset_univ _)).image _))
          ⟨_, ⟨fun _ ↦ 1, rfl, rfl⟩⟩,
        ← polarApproxPrefixWeight_zero_snoc W (polarTransformMatrix t) h0_lt 0 yOut,
        ← polarApproxPrefixWeight_zero_snoc W (polarTransformMatrix t) h0_lt 1 yOut]
    have hv_eq : polarApproxPrefixWeight W (polarTransformMatrix t) 0 v yOut =
        if v 0 = 0 then A₀ else A₁ := by
      rcases zmod2_cases (v 0) with hv0 | hv0
      · simp [fin1_eq_const v 0 hv0, A₀]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h10, fin1_eq_const v 1 hv0, A₁]
    rw [hllr0, hv_eq, hM_eq]
    exact (log_div_max_eq_scPathPenalty hA₀ hA₁ (v 0)).symm
  | succ i ih =>
    -- Step 2: Inductive step `i + 1`, splitting `v` into `vPrev` and `v (Fin.last (i + 1))`.
    have hi_lt : i < 2 ^ t := Nat.lt_of_succ_lt hi
    let vPrev : Fin (i + 1) → ZMod 2 := fun k ↦ v k.castSucc
    have ih' := ih hi_lt vPrev
    rw [arikanPathScore_succ, ih']
    have hllr : arikanLLR t (i + 1) vPrev llr =
        Real.log
          (polarApproxPrefixWeight W (polarTransformMatrix t) (i + 1) (Fin.snoc vPrev 0) yOut /
           polarApproxPrefixWeight W (polarTransformMatrix t) (i + 1) (Fin.snoc vPrev 1) yOut) :=
      arikanLLR_eq_log_ratio W t (i + 1) hi vPrev yOut hy
    let A₀ := polarApproxPrefixWeight W (polarTransformMatrix t) (i + 1) (Fin.snoc vPrev 0) yOut
    let A₁ := polarApproxPrefixWeight W (polarTransformMatrix t) (i + 1) (Fin.snoc vPrev 1) yOut
    have hA₀ : 0 < A₀ :=
      polarApproxPrefixWeight_pos W (polarTransformMatrix t) (i + 1) _ yOut hy
    have hA₁ : 0 < A₁ :=
      polarApproxPrefixWeight_pos W (polarTransformMatrix t) (i + 1) _ yOut hy
    have hprev_eq : polarApproxPrefixWeight W (polarTransformMatrix t) i vPrev yOut = max A₀ A₁ :=
      polarApproxPrefixWeight_succ_eq_max W (polarTransformMatrix t) hi vPrev yOut
    have hsnoc : v = Fin.snoc vPrev (v (Fin.last (i + 1))) := by
      ext k
      induction k using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc, vPrev]
    have hv_eq : polarApproxPrefixWeight W (polarTransformMatrix t) (i + 1) v yOut =
        if v (Fin.last (i + 1)) = 0 then A₀ else A₁ := by
      rcases zmod2_cases (v (Fin.last (i + 1))) with hvlast | hvlast
      · nth_rw 1 [hsnoc]; rw [hvlast]; simp [A₀]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        nth_rw 1 [hsnoc]; rw [hvlast]; simp [h10, A₁]
    rw [hllr, hprev_eq, hv_eq, ← log_div_max_eq_scPathPenalty hA₀ hA₁ (v (Fin.last (i + 1)))]
    ring

/-- Concrete binary symmetric channel witness for `arikanPathScore_eq_log_sub_max` at $t = 1$,
$i = 1$. -/
theorem arikanPathScore_eq_log_sub_max_bsc_witness :
    let W : ZMod 2 → ZMod 2 → ℝ := fun x y ↦ if x = y then 4 / 5 else 1 / 5
    let v : Fin 2 → ZMod 2 := fun k ↦ if k.val = 0 then 0 else 1
    let yOut : Fin (2 ^ 1) → ZMod 2 := fun k ↦ if k.val = 0 then 0 else 1
    arikanPathScore 1 1 v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
      Real.log (polarApproxPrefixWeight W (polarTransformMatrix 1) 1 v yOut) -
        Real.log (⨆ w : Fin (2 ^ 1) → ZMod 2,
          channelBlockLikelihood W (w ᵥ* polarTransformMatrix 1) yOut) := by
  intro W v yOut
  refine arikanPathScore_eq_log_sub_max W 1 1 (by decide) v yOut fun k ↦ ?_
  fin_cases k <;> simp [W, yOut]

end InformationTheory

end
