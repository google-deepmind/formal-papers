/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Positive Ordinates of Nontrivial Zeta Zeros, Ramanujan Constants, and Zero-Sum Tails

This module establishes the ordered enumeration of positive imaginary parts of nontrivial zeros
of the Riemann zeta function (counted with multiplicity), the unconditional Riemann--von Mangoldt
asymptotic `t_k ~ 2 π k / log k`, certified (under standard Lean axioms) numerical bounds on `exp
γ`,
`τ`, `c_1`,
`c_2`, the oscillatory zero sum and its truncations, the conditional Hadamard--RH identities, and
the unconditional tail asymptotic `E_K ~ (log K)^2 / (2 π^2 K)`.

## Main declarations

* `Complex.UpperHalfZetaZeroIdx`, `Complex.upperHalfZetaZeroEquivNat`, `Complex.zetaZeroPosOrd`:
  canonical nondecreasing enumeration of the positive ordinates of nontrivial zeta zeros.
* `Complex.tendsto_zetaZeroCount_div_main`, `Complex.tendsto_zetaZeroCount_atTop`,
  `Complex.infinite_upperHalfZetaZeroIdx`, `Complex.tendsto_zetaZeroPosOrd_atTop`,
  `Complex.tendsto_zetaZeroPosOrd_div`: unconditional Riemann--von Mangoldt growth and ordinate
  asymptotic `t_k ~ 2 π (k + 1) / log (k + 1)`.
* `Complex.ramanujanTau`, `Complex.ramanujanC1`, `Complex.ramanujanC2`: Ramanujan's constants
  `τ = 2 + γ - log (4 π)` and `c₁, c₂ = e^γ (2(√2 - 1) ∓ τ)`, together with certified (Lean with
  standard axioms)
  numerical bounds (`Real.exp_eulerMascheroniConstant_gt`, `Real.exp_eulerMascheroniConstant_lt`,
  `Complex.ramanujanTau_gt`, `Complex.ramanujanTau_lt`, `Complex.ramanujanC1_gt`,
  `Complex.ramanujanC1_lt`, `Complex.ramanujanC2_gt`, `Complex.ramanujanC2_lt`).
* `Complex.zetaZeroOscTerm`, `Complex.zetaZeroOscSum`, `Complex.zetaZeroOscSumTrunc`,
  `Complex.zetaZeroTail`, `Complex.ramanujanOscR`, `Complex.ramanujanOscRTrunc`: oscillatory
  zero sum, truncations, tail `E_K`, and Ramanujan comparison function `R(u)`.
* `Complex.tsum_two_div_quarter_add_zetaZeroPosOrd_sq_eq_tau`,
  `Complex.zetaZeroTail_eq_tau_sub_of_rh`, `Complex.abs_zetaZeroOscSum_le_tau_of_rh`,
  `Complex.ramanujanC1_le_ramanujanOscR_of_rh`, `Complex.ramanujanOscR_le_ramanujanC2_of_rh`,
  `Complex.sqrt_mul_tsum_S1_eq_zetaZeroOscSum_of_rh`: conditional Hadamard--RH identities and
  envelope bounds.
* `Complex.tendsto_zetaZeroTail_div`: unconditional tail asymptotic
  `E_K ~ (log K)^2 / (2 π^2 K)`.

## References

* Daniel A. Goldston, Timothy S. Trudgian, Caroline L. Turnage-Butterbaugh, *On the
  Montgomery-Odlyzko method regarding gaps between zeros of the zeta-function*, arXiv:2201.10676
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex ComplexConjugate Filter MeasureTheory Real Set Topology
open scoped BigOperators

namespace Complex

/-! ### 1. Ordered Positive Ordinates of Nontrivial Zeta Zeros -/

/-- Index type for nontrivial zeros of `riemannZeta` (with multiplicity) in the upper half-plane
`Im ρ > 0`. -/
abbrev UpperHalfZetaZeroIdx : Type := {i : ZetaZeroIdx // 0 < (zetaZeroVal i).im}

/-- The Riemann--von Mangoldt zero-counting function satisfies
`N(T) / ((T / (2 π)) * log T) → 1` as `T → ∞`. -/
theorem tendsto_zetaZeroCount_div_main :
    Tendsto (fun T : ℝ ↦ (zetaZeroCount T : ℝ) / ((T / (2 * Real.pi)) * Real.log T))
      atTop (𝓝 1) := by
  have hlog_inv : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hTlog_atTop : Tendsto (fun T : ℝ ↦ (T / (2 * Real.pi)) * Real.log T) atTop atTop :=
    (tendsto_id.atTop_div_const (by positivity)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hmain_ratio :
      Tendsto (fun T : ℝ ↦ riemannVonMangoldtMain T / ((T / (2 * Real.pi)) * Real.log T))
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.log (2 * Real.pi * Real.exp 1) / Real.log T)
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hlog_inv.const_mul (Real.log (2 * Real.pi * Real.exp 1))
    have h2 : Tendsto (fun T : ℝ ↦ (7 / 8 : ℝ) / ((T / (2 * Real.pi)) * Real.log T))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hTlog_atTop).const_mul (7 / 8 : ℝ)
    refine (by simpa using (tendsto_const_nhds.sub h1).add h2 :
      Tendsto (fun T : ℝ ↦ 1 - Real.log (2 * Real.pi * Real.exp 1) / Real.log T +
        (7 / 8 : ℝ) / ((T / (2 * Real.pi)) * Real.log T)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hden : (T / (2 * Real.pi)) * Real.log T ≠ 0 := by positivity
    rw [riemannVonMangoldtMain_eq, Real.log_div hTpos.ne' (by positivity)]
    field_simp [hden, hlogT.ne']
  have herr :
      Tendsto (fun T : ℝ ↦
          ((zetaZeroCount T : ℝ) - riemannVonMangoldtMain T) /
            ((T / (2 * Real.pi)) * Real.log T))
        atTop (𝓝 0) := by
    have hbound :
        Tendsto (fun T : ℝ ↦ (5 * Real.log T + 22) / ((T / (2 * Real.pi)) * Real.log T))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (10 * Real.pi) * T⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (10 * Real.pi)
      have h2 : Tendsto (fun T : ℝ ↦ (22 : ℝ) * ((T / (2 * Real.pi)) * Real.log T)⁻¹)
          atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hTlog_atTop).const_mul (22 : ℝ)
      refine (by simpa using h1.add h2 :
        Tendsto (fun T : ℝ ↦ (10 * Real.pi) * T⁻¹ +
          (22 : ℝ) * ((T / (2 * Real.pi)) * Real.log T)⁻¹) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
      have hTpos : 0 < T := by linarith
      have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
      field_simp [hTpos.ne', hlogT.ne', Real.pi_pos.ne']
      ring
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hden : 0 < (T / (2 * Real.pi)) * Real.log T :=
      mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (abs_zetaZeroCount_sub_main_le hT) hden.le
  refine (by simpa using hmain_ratio.add herr :
    Tendsto (fun T : ℝ ↦ riemannVonMangoldtMain T / ((T / (2 * Real.pi)) * Real.log T) +
      ((zetaZeroCount T : ℝ) - riemannVonMangoldtMain T) /
        ((T / (2 * Real.pi)) * Real.log T)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
  have hden : (T / (2 * Real.pi)) * Real.log T ≠ 0 :=
    (mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))).ne'
  field_simp [hden]; ring

/-- The zero-counting function `N(T)` tends to `∞` as `T → ∞`. -/
theorem tendsto_zetaZeroCount_atTop : Tendsto zetaZeroCount atTop atTop := by
  have hTlog : Tendsto (fun T : ℝ ↦ (T / (2 * Real.pi)) * Real.log T) atTop atTop :=
    (tendsto_id.atTop_div_const (by positivity)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hreal : Tendsto (fun T : ℝ ↦ (zetaZeroCount T : ℝ)) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_zetaZeroCount_div_main hTlog).congr' ?_
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
    have hden : (T / (2 * Real.pi)) * Real.log T ≠ 0 :=
      (mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))).ne'
    exact div_mul_cancel₀ _ hden
  rw [tendsto_atTop_atTop] at hreal ⊢
  intro b
  obtain ⟨T₀, hT₀⟩ := hreal (b : ℝ)
  exact ⟨T₀, fun T hT ↦ Nat.cast_le.mp (hT₀ T hT)⟩

/-- There are infinitely many nontrivial zeros of `riemannZeta` in the upper half-plane. -/
theorem infinite_upperHalfZetaZeroIdx : Infinite UpperHalfZetaZeroIdx := by
  refine Infinite.of_not_fintype fun hfin ↦ ?_
  obtain ⟨T, hT⟩ :=
    (tendsto_atTop_atTop.mp tendsto_zetaZeroCount_atTop) (Fintype.card UpperHalfZetaZeroIdx + 1)
  have hle : zetaZeroCount T ≤ Fintype.card UpperHalfZetaZeroIdx := by
    rw [zetaZeroCount_eq_card]
    let f : (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset → UpperHalfZetaZeroIdx :=
      fun x ↦ ⟨x.val, ((finite_zetaZeroIdx_im_mem_Ioo 0 T).mem_toFinset.mp x.property).1⟩
    have hf : Function.Injective f := fun x y hxy ↦
      Subtype.ext (congrArg (fun u : UpperHalfZetaZeroIdx ↦ u.val) hxy)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  linarith [hT T le_rfl]

private lemma finite_upperHalf_im_le (T : ℝ) :
    {u : UpperHalfZetaZeroIdx | (zetaZeroVal u.val).im ≤ T}.Finite := by
  have hpre : ((Subtype.val : UpperHalfZetaZeroIdx → ZetaZeroIdx) ⁻¹'
      {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Ioo 0 (T + 1)}).Finite :=
    (finite_zetaZeroIdx_im_mem_Ioo 0 (T + 1)).preimage Subtype.val_injective.injOn
  exact hpre.subset fun u hu ↦ ⟨u.property, lt_of_le_of_lt hu (lt_add_one T)⟩

private lemma exists_upperHalf_with_min_im (s : Set UpperHalfZetaZeroIdx) (hs : s.Nonempty) :
    ∃ u ∈ s, ∀ v ∈ s, (zetaZeroVal u.val).im ≤ (zetaZeroVal v.val).im := by
  classical
  obtain ⟨u₀, hu₀⟩ := hs
  let F : Finset UpperHalfZetaZeroIdx := (finite_upperHalf_im_le (zetaZeroVal u₀.val).im).toFinset
  have hu₀F : u₀ ∈ F := by
    change u₀ ∈ (finite_upperHalf_im_le (zetaZeroVal u₀.val).im).toFinset
    rw [Set.Finite.mem_toFinset]
    exact le_refl (zetaZeroVal u₀.val).im
  obtain ⟨u, huF, humin⟩ :=
    Finset.exists_min_image (F.filter (· ∈ s)) (fun w ↦ (zetaZeroVal w.val).im)
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀F, hu₀⟩⟩
  have hu_le : (zetaZeroVal u.val).im ≤ (zetaZeroVal u₀.val).im :=
    (finite_upperHalf_im_le _).mem_toFinset.mp (Finset.mem_filter.mp huF).1
  refine ⟨u, (Finset.mem_filter.mp huF).2, fun v hv ↦ ?_⟩
  by_cases hvle : (zetaZeroVal v.val).im ≤ (zetaZeroVal u₀.val).im
  · exact humin v (Finset.mem_filter.mpr ⟨(finite_upperHalf_im_le _).mem_toFinset.mpr hvle, hv⟩)
  · linarith

private lemma exists_upperHalf_compl_nonempty (F : Finset UpperHalfZetaZeroIdx) :
    ((F : Set UpperHalfZetaZeroIdx)ᶜ).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
  exact infinite_upperHalfZetaZeroIdx.not_finite (Set.finite_univ_iff.mp (hempty ▸ F.finite_toSet))

/-- Existence of a bijection `ℕ ≃ UpperHalfZetaZeroIdx` ordering upper-half-plane nontrivial zeros
by nondecreasing imaginary part. -/
theorem exists_upperHalfZetaZeroEquivNat :
    ∃ e : ℕ ≃ UpperHalfZetaZeroIdx, Monotone (fun k : ℕ ↦ (zetaZeroVal (e k).val).im) := by
  classical
  let seq : ℕ → UpperHalfZetaZeroIdx := Nat.strongRec fun n rec ↦
    let used : Finset UpperHalfZetaZeroIdx := Finset.univ.image fun j : Fin n ↦ rec j.val j.isLt
    Classical.choose (exists_upperHalf_with_min_im (used : Set UpperHalfZetaZeroIdx)ᶜ
      (exists_upperHalf_compl_nonempty used))
  have hspec : ∀ n : ℕ,
      let used : Finset UpperHalfZetaZeroIdx := Finset.univ.image fun j : Fin n ↦ seq j.val
      seq n ∉ used ∧
        ∀ v : UpperHalfZetaZeroIdx, v ∉ used →
          (zetaZeroVal (seq n).val).im ≤ (zetaZeroVal v.val).im := by
    intro n; dsimp only []
    have hstep : seq n = Classical.choose
        (exists_upperHalf_with_min_im
          ((Finset.univ.image fun j : Fin n ↦ seq j.val : Finset UpperHalfZetaZeroIdx) :
            Set UpperHalfZetaZeroIdx)ᶜ
          (exists_upperHalf_compl_nonempty _)) := by
      conv_lhs => rw [show seq n = Nat.strongRec (fun n rec ↦
        let used : Finset UpperHalfZetaZeroIdx := Finset.univ.image fun j : Fin n ↦ rec j.val j.isLt
        Classical.choose (exists_upperHalf_with_min_im (used : Set UpperHalfZetaZeroIdx)ᶜ
          (exists_upperHalf_compl_nonempty used))) n from rfl, Nat.strongRec]
    have hc := Classical.choose_spec
      (exists_upperHalf_with_min_im
        ((Finset.univ.image fun j : Fin n ↦ seq j.val : Finset UpperHalfZetaZeroIdx) :
          Set UpperHalfZetaZeroIdx)ᶜ
        (exists_upperHalf_compl_nonempty _))
    rw [← hstep] at hc
    exact ⟨hc.1, fun v hv ↦ hc.2 v hv⟩
  have hinj : Function.Injective seq := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact ((hspec n).1 (Finset.mem_image.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, hmn⟩)).elim
    · rfl
    · exact ((hspec m).1 (Finset.mem_image.mpr ⟨⟨n, hgt⟩, Finset.mem_univ _, hmn.symm⟩)).elim
  have hmono : Monotone (fun n : ℕ ↦ (zetaZeroVal (seq n).val).im) := by
    refine monotone_nat_of_le_succ fun n ↦ (hspec n).2 (seq (n + 1)) fun hmem ↦ ?_
    rcases Finset.mem_image.mp hmem with ⟨⟨j, hj⟩, _, heq⟩
    have := hinj heq; omega
  have hsurj : Function.Surjective seq := by
    intro v; by_contra hnot; push Not at hnot
    have hle : ∀ n : ℕ, (zetaZeroVal (seq n).val).im ≤ (zetaZeroVal v.val).im := fun n ↦
      (hspec n).2 v fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨⟨j, _⟩, _, heq⟩; exact hnot j heq
    exact (Set.infinite_of_injective_forall_mem hinj hle)
      (finite_upperHalf_im_le (zetaZeroVal v.val).im)
  exact ⟨Equiv.ofBijective seq ⟨hinj, hsurj⟩, hmono⟩

/-- Canonical bijection `ℕ ≃ UpperHalfZetaZeroIdx` enumerating the upper-half-plane nontrivial
zeros of `riemannZeta` (counted with multiplicity) in nondecreasing order of imaginary part. -/
noncomputable def upperHalfZetaZeroEquivNat : ℕ ≃ UpperHalfZetaZeroIdx :=
  Classical.choose exists_upperHalfZetaZeroEquivNat

/-- The `k`-th positive ordinate `t_k = Im ρ_k` of the nontrivial zeros of `riemannZeta`
(0-indexed, counted with multiplicity, in nondecreasing order). -/
noncomputable def zetaZeroPosOrd (k : ℕ) : ℝ :=
  (zetaZeroVal (upperHalfZetaZeroEquivNat k).val).im

/-- Definitional formula for `zetaZeroPosOrd`. -/
theorem zetaZeroPosOrd_def (k : ℕ) :
    zetaZeroPosOrd k = (zetaZeroVal (upperHalfZetaZeroEquivNat k).val).im := rfl

/-- Every positive ordinate `t_k` is strictly positive. -/
theorem zetaZeroPosOrd_pos (k : ℕ) : 0 < zetaZeroPosOrd k :=
  (upperHalfZetaZeroEquivNat k).property

/-- The sequence of positive ordinates `k ↦ t_k` is nondecreasing. -/
theorem zetaZeroPosOrd_mono : Monotone zetaZeroPosOrd := by
  have h := Classical.choose_spec exists_upperHalfZetaZeroEquivNat
  intro a b hab
  exact h hab

/-- There are at most `k` nontrivial zeros with `0 < Im ρ < t_k`. -/
theorem zetaZeroCount_zetaZeroPosOrd_le (k : ℕ) :
    zetaZeroCount (zetaZeroPosOrd k) ≤ k := by
  classical
  rw [zetaZeroCount_eq_card]
  let idx : ZetaZeroIdx → ℕ := fun i ↦
    if h : 0 < (zetaZeroVal i).im then upperHalfZetaZeroEquivNat.symm ⟨i, h⟩ else k
  have hsub : (finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).toFinset.image idx ⊆
      Finset.range k := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_ioo := (finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).mem_toFinset.mp hi
    simp only [idx, hi_ioo.1, ↓reduceDIte, Finset.mem_range]
    by_contra hge
    have hmono := zetaZeroPosOrd_mono (Nat.le_of_not_lt hge)
    have heq : zetaZeroPosOrd (upperHalfZetaZeroEquivNat.symm ⟨i, hi_ioo.1⟩) =
        (zetaZeroVal i).im := by rw [zetaZeroPosOrd_def, Equiv.apply_symm_apply]
    linarith [hi_ioo.2]
  have hinj : Set.InjOn idx
      ((finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).toFinset : Set ZetaZeroIdx) := by
    intro i hi j hj hij
    have hi_pos : 0 < (zetaZeroVal i).im :=
      ((finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).mem_toFinset.mp hi).1
    have hj_pos : 0 < (zetaZeroVal j).im :=
      ((finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).mem_toFinset.mp hj).1
    simp only [idx, hi_pos, hj_pos, ↓reduceDIte] at hij
    exact congrArg Subtype.val (upperHalfZetaZeroEquivNat.symm.injective hij)
  calc (finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).toFinset.card
      = ((finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k)).toFinset.image idx).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

/-- For any `ε > 0`, there are at least `k + 1` nontrivial zeros with `0 < Im ρ < t_k + ε`. -/
theorem le_zetaZeroCount_zetaZeroPosOrd_add (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    k + 1 ≤ zetaZeroCount (zetaZeroPosOrd k + ε) := by
  classical
  rw [zetaZeroCount_eq_card]
  have hsub :
      (Finset.range (k + 1)).image (fun j : ℕ ↦ (upperHalfZetaZeroEquivNat j).val) ⊆
        (finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k + ε)).toFinset := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨(upperHalfZetaZeroEquivNat j).property,
      (zetaZeroPosOrd_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_lt
        (lt_add_of_pos_right _ hε)⟩
  have hinj : Function.Injective (fun j : ℕ ↦ (upperHalfZetaZeroEquivNat j).val) :=
    fun _ _ hab ↦ upperHalfZetaZeroEquivNat.injective (Subtype.ext hab)
  calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range (k + 1)).symm
    _ = ((Finset.range (k + 1)).image (fun j : ℕ ↦ (upperHalfZetaZeroEquivNat j).val)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (finite_zetaZeroIdx_im_mem_Ioo 0 (zetaZeroPosOrd k + ε)).toFinset.card :=
        Finset.card_le_card hsub

/-- The positive ordinates `t_k` tend to `∞` as `k → ∞`. -/
theorem tendsto_zetaZeroPosOrd_atTop : Tendsto zetaZeroPosOrd atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨zetaZeroCount M, fun k hk ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hle := zetaZeroCount_mono hlt.le
  have hle' := le_zetaZeroCount_zetaZeroPosOrd_add k (sub_pos.mpr hlt)
  rw [add_sub_cancel] at hle'; omega

private lemma tendsto_log_add_one_div_log :
    Tendsto (fun T : ℝ ↦ Real.log (T + 1) / Real.log T) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun T : ℝ ↦ (Real.log (T + 1) - Real.log T) / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (Real.tendsto_log_comp_add_sub_log 1).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  refine (by simpa using tendsto_const_nhds.add hdiv :
      Tendsto (fun T : ℝ ↦ 1 + (Real.log (T + 1) - Real.log T) / Real.log T)
        atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  field_simp [hlog]; ring

private lemma tendsto_zetaZeroPosOrd_mul_log_div :
    Tendsto
      (fun k : ℕ ↦
        (zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k) / ((k : ℝ) + 1))
      atTop (𝓝 1) := by
  have hTlog_atTop : Tendsto (fun T : ℝ ↦ (T / (2 * Real.pi)) * Real.log T) atTop atTop :=
    (tendsto_id.atTop_div_const (by positivity)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hN_div := tendsto_zetaZeroCount_div_main.comp tendsto_zetaZeroPosOrd_atTop
  have hN_add_div := tendsto_zetaZeroCount_div_main.comp
    (tendsto_zetaZeroPosOrd_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hshift_ratio :
      Tendsto
        (fun T : ℝ ↦
          (((T + 1) / (2 * Real.pi)) * Real.log (T + 1)) / ((T / (2 * Real.pi)) * Real.log T))
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (T + 1) / T) atTop (𝓝 1) := by
      refine (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ)) :
        Tendsto (fun T : ℝ ↦ 1 + T⁻¹) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
    refine (by simpa using h1.mul tendsto_log_add_one_div_log :
      Tendsto (fun T : ℝ ↦ ((T + 1) / T) * (Real.log (T + 1) / Real.log T)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    field_simp [hT.ne', Real.pi_pos.ne', (Real.log_pos hT).ne']
  have hN_add_div' :
      Tendsto
        (fun k : ℕ ↦
          (zetaZeroCount (zetaZeroPosOrd k + 1) : ℝ) /
            ((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)))
        atTop (𝓝 1) := by
    have hmul := hN_add_div.mul (hshift_ratio.comp tendsto_zetaZeroPosOrd_atTop)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_zetaZeroPosOrd_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with k hk
    exact div_mul_div_cancel₀
      (mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))).ne'
  have hN_inv :
      Tendsto
        (fun k : ℕ ↦
          ((k : ℝ) + 1) / ((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)))
        atTop (𝓝 1) := by
    have hlo' :
        Tendsto
          (fun k : ℕ ↦
            ((zetaZeroCount (zetaZeroPosOrd k) : ℝ) + 1) /
              ((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)))
          atTop (𝓝 1) := by
      have h1 := tendsto_inv_atTop_zero.comp (hTlog_atTop.comp tendsto_zetaZeroPosOrd_atTop)
      simpa [add_div] using hN_div.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hN_add_div' ?_ ?_
    · filter_upwards [tendsto_zetaZeroPosOrd_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
        with k hk
      have hden : 0 < (zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k) :=
        mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_right (zetaZeroCount_zetaZeroPosOrd_le k) 1) hden.le
    · filter_upwards [tendsto_zetaZeroPosOrd_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
        with k hk
      have hden : 0 < (zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k) :=
        mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos (by linarith))
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast le_zetaZeroCount_zetaZeroPosOrd_add k zero_lt_one) hden.le
  simpa [inv_div] using hN_inv.inv₀ one_ne_zero

/-- Unconditional Riemann--von Mangoldt ordinate asymptotic:
`t_k / (2 π (k + 1) / log (k + 1)) → 1` as `k → ∞`. -/
theorem tendsto_zetaZeroPosOrd_div :
    Tendsto
      (fun k : ℕ ↦
        zetaZeroPosOrd k / (2 * Real.pi * ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)))
      atTop (𝓝 1) := by
  have hlog_ratio :
      Tendsto (fun k : ℕ ↦ Real.log (zetaZeroPosOrd k) / Real.log ((k : ℝ) + 1))
        atTop (𝓝 1) := by
    have hlog_prod :
        Tendsto
          (fun k : ℕ ↦
            Real.log (((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)) /
              ((k : ℝ) + 1)))
          atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_zetaZeroPosOrd_mul_log_div
      rw [Real.log_one] at h; exact h
    have hlog_log_div :
        Tendsto (fun k : ℕ ↦ Real.log (Real.log (zetaZeroPosOrd k)) / Real.log (zetaZeroPosOrd k))
          atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      exact h.comp (Real.tendsto_log_atTop.comp tendsto_zetaZeroPosOrd_atTop)
    have hlog_inv : Tendsto (fun k : ℕ ↦ (Real.log (zetaZeroPosOrd k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_zetaZeroPosOrd_atTop)
    have hlog_k_div_log_t :
        Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / Real.log (zetaZeroPosOrd k))
          atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦
          Real.log (((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)) /
            ((k : ℝ) + 1)) / Real.log (zetaZeroPosOrd k)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hlog_prod.mul hlog_inv
      have h2 : Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi) / Real.log (zetaZeroPosOrd k))
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hlog_inv.const_mul (Real.log (2 * Real.pi))
      refine (by simpa using ((tendsto_const_nhds.sub h2).add hlog_log_div).sub h1 :
        Tendsto (fun k : ℕ ↦ 1 - Real.log (2 * Real.pi) / Real.log (zetaZeroPosOrd k) +
          Real.log (Real.log (zetaZeroPosOrd k)) / Real.log (zetaZeroPosOrd k) -
          Real.log (((zetaZeroPosOrd k / (2 * Real.pi)) * Real.log (zetaZeroPosOrd k)) /
            ((k : ℝ) + 1)) / Real.log (zetaZeroPosOrd k)) atTop (𝓝 1)).congr' ?_
      filter_upwards [tendsto_zetaZeroPosOrd_atTop.eventually (eventually_ge_atTop (3 : ℝ))]
        with k hk
      have ht : 0 < zetaZeroPosOrd k := by linarith
      have hlogt : 0 < Real.log (zetaZeroPosOrd k) := Real.log_pos (by linarith)
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hlogt.ne',
        Real.log_div ht.ne' (by positivity)]
      field_simp [hlogt.ne']; ring
    simpa [inv_div] using hlog_k_div_log_t.inv₀ one_ne_zero
  have hdiv := tendsto_zetaZeroPosOrd_mul_log_div.div hlog_ratio one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_zetaZeroPosOrd_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with k hk ht
  have hlogt : Real.log (zetaZeroPosOrd k) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogk : Real.log ((k : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
  simp only [Pi.div_apply]
  field_simp [hlogt, hlogk, Real.pi_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]

/-! ### 2. Ramanujan Constants & Certified standard Lean axioms Numerical Bounds -/

/-- The Hadamard--Ramanujan zero-sum constant `τ = 2 + γ - log (4 π) ≈ 0.0461914179`. -/
noncomputable def ramanujanTau : ℝ :=
  2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)

/-- Definitional formula for `ramanujanTau`. -/
theorem ramanujanTau_def :
    ramanujanTau = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := rfl

/-- Ramanujan's lower envelope constant `c₁ = e^γ (2(√2 - 1) - τ) ≈ 1.3932184418`. -/
noncomputable def ramanujanC1 : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - ramanujanTau)

/-- Definitional formula for `ramanujanC1`. -/
theorem ramanujanC1_def :
    ramanujanC1 =
      Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - ramanujanTau) := rfl

/-- Ramanujan's upper envelope constant `c₂ = e^γ (2(√2 - 1) + τ) ≈ 1.5577589626`. -/
noncomputable def ramanujanC2 : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) + ramanujanTau)

/-- Definitional formula for `ramanujanC2`. -/
theorem ramanujanC2_def :
    ramanujanC2 =
      Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) + ramanujanTau) := rfl

/-- The constant `τ = 2 + γ - log (4 π)` is strictly positive. -/
theorem ramanujanTau_pos : 0 < ramanujanTau := by
  rw [ramanujanTau_def]
  linarith [zero_lt_one_add_half_eulerMascheroni_sub_half_log_four_pi]

/-- Exact difference between Ramanujan's envelope constants: `c₂ - c₁ = 2 e^γ τ`. -/
theorem ramanujanC2_sub_ramanujanC1 :
    ramanujanC2 - ramanujanC1 = 2 * Real.exp Real.eulerMascheroniConstant * ramanujanTau := by
  rw [ramanujanC2_def, ramanujanC1_def]; ring

/-- Exact sum of Ramanujan's envelope constants: `c₁ + c₂ = 4 e^γ (√2 - 1)`. -/
theorem ramanujanC1_add_ramanujanC2 :
    ramanujanC1 + ramanujanC2 =
      4 * Real.exp Real.eulerMascheroniConstant * (Real.sqrt 2 - 1) := by
  rw [ramanujanC1_def, ramanujanC2_def]; ring

/-- Strict ordering `c₁ < c₂`. -/
theorem ramanujanC1_lt_ramanujanC2 : ramanujanC1 < ramanujanC2 := by
  have hpos : 0 < 2 * Real.exp Real.eulerMascheroniConstant * ramanujanTau :=
    mul_pos (mul_pos two_pos (Real.exp_pos _)) ramanujanTau_pos
  linarith [ramanujanC2_sub_ramanujanC1]

end Complex

namespace Real

/-- Certified lower bound `178 / 100 < e^γ`. -/
theorem exp_eulerMascheroniConstant_gt :
    (178 : ℝ) / 100 < Real.exp Real.eulerMascheroniConstant := by
  have hγ : (577 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_gt_d6]
  have h1 := Real.exp_lt_exp.mpr hγ
  have h2 := Real.sum_le_exp_of_nonneg (x := (577 / 1000 : ℝ)) (by norm_num) 6
  have h3 : (178 : ℝ) / 100 <
      ∑ k ∈ Finset.range 6, (577 / 1000 : ℝ) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Certified upper bound `e^γ < 1782 / 1000`. -/
theorem exp_eulerMascheroniConstant_lt :
    Real.exp Real.eulerMascheroniConstant < 1782 / 1000 := by
  have hγ : Real.eulerMascheroniConstant < 5775 / 10000 := by
    linarith [Real.eulerMascheroniConstant_lt_d6]
  have h1 := Real.exp_lt_exp.mpr hγ
  have h2 := Real.exp_bound (x := (5775 / 10000 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have h3 : ∑ m ∈ Finset.range 6, (5775 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
      |(5775 / 10000 : ℝ)| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ))) <
      1782 / 1000 := by norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [(abs_sub_le_iff.mp h2).1]

end Real

namespace Complex

private lemma log_four_pi_split :
    Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log 3 + Real.log (Real.pi / 3) := by
  rw [show 4 * Real.pi = (2 : ℝ) ^ (2 : ℕ) * 3 * (Real.pi / 3) by ring,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  norm_num

private lemma log_four_pi_gt : (25309 : ℝ) / 10000 < Real.log (4 * Real.pi) := by
  have hpi3 : Real.exp (461 / 10000 : ℝ) < Real.pi / 3 := by
    have hb := Real.exp_bound (x := (461 / 10000 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    have hnum : ∑ m ∈ Finset.range 4, (461 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(461 / 10000 : ℝ)| ^ 4 * ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ))) <
        3.141592 / 3 := by norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_sub_le_iff.mp hb).1, Real.pi_gt_d6]
  have hlogpi3 := (Real.lt_log_iff_exp_lt (by positivity)).mpr hpi3
  rw [log_four_pi_split]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private lemma log_four_pi_lt : Real.log (4 * Real.pi) < 253115 / 100000 := by
  have hpi3 : Real.pi / 3 < Real.exp (462 / 10000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (462 / 10000 : ℝ)) (by norm_num) 4
    have hnum : (3.141593 : ℝ) / 3 <
        ∑ m ∈ Finset.range 4, (462 / 10000 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [Real.pi_lt_d6]
  have hlogpi3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hpi3
  rw [log_four_pi_split]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Certified lower bound `45 / 1000 < τ`. -/
theorem ramanujanTau_gt : (45 : ℝ) / 1000 < ramanujanTau := by
  rw [ramanujanTau_def]; linarith [Real.eulerMascheroniConstant_gt_d6, log_four_pi_lt]

/-- Certified upper bound `τ < 47 / 1000`. -/
theorem ramanujanTau_lt : ramanujanTau < 47 / 1000 := by
  rw [ramanujanTau_def]; linarith [Real.eulerMascheroniConstant_lt_d6, log_four_pi_gt]

private lemma sqrt_two_gt : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt : Real.sqrt 2 < 14143 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Certified lower bound `138 / 100 < c₁`. -/
theorem ramanujanC1_gt : (138 : ℝ) / 100 < ramanujanC1 := by
  rw [ramanujanC1_def]
  have h1 := Real.exp_eulerMascheroniConstant_gt
  have h2 : (7814 : ℝ) / 10000 < 2 * (Real.sqrt 2 - 1) - ramanujanTau := by
    linarith [sqrt_two_gt, ramanujanTau_lt]
  nlinarith

/-- Ramanujan's lower constant `c₁` is strictly positive. -/
theorem ramanujanC1_pos : 0 < ramanujanC1 := by linarith [ramanujanC1_gt]

/-- Certified upper bound `c₁ < 141 / 100`. -/
theorem ramanujanC1_lt : ramanujanC1 < 141 / 100 := by
  rw [ramanujanC1_def]
  have h1 := Real.exp_eulerMascheroniConstant_lt
  have h2 : 2 * (Real.sqrt 2 - 1) - ramanujanTau < 7836 / 10000 := by
    linarith [sqrt_two_lt, ramanujanTau_gt]
  have hpos := Real.exp_pos Real.eulerMascheroniConstant
  nlinarith

/-- Certified lower bound `154 / 100 < c₂`. -/
theorem ramanujanC2_gt : (154 : ℝ) / 100 < ramanujanC2 := by
  rw [ramanujanC2_def]
  have h1 := Real.exp_eulerMascheroniConstant_gt
  have h2 : (8734 : ℝ) / 10000 < 2 * (Real.sqrt 2 - 1) + ramanujanTau := by
    linarith [sqrt_two_gt, ramanujanTau_gt]
  nlinarith

/-- Certified upper bound `c₂ < 157 / 100`. -/
theorem ramanujanC2_lt : ramanujanC2 < 157 / 100 := by
  rw [ramanujanC2_def]
  have h1 := Real.exp_eulerMascheroniConstant_lt
  have h2 : 2 * (Real.sqrt 2 - 1) + ramanujanTau < 8756 / 10000 := by
    linarith [sqrt_two_lt, ramanujanTau_lt]
  have hpos := Real.exp_pos Real.eulerMascheroniConstant
  nlinarith

/-! ### 3. Oscillatory Zero Sum, Truncations, Tails, and Hadamard--RH Identities -/

/-- Individual term `2 cos(t_k u) / (1 / 4 + t_k^2)` of Ramanujan's oscillatory zero sum. -/
noncomputable def zetaZeroOscTerm (u : ℝ) (k : ℕ) : ℝ :=
  2 * Real.cos (zetaZeroPosOrd k * u) / (1 / 4 + (zetaZeroPosOrd k) ^ 2)

/-- Definitional formula for `zetaZeroOscTerm`. -/
theorem zetaZeroOscTerm_def (u : ℝ) (k : ℕ) :
    zetaZeroOscTerm u k =
      2 * Real.cos (zetaZeroPosOrd k * u) / (1 / 4 + (zetaZeroPosOrd k) ^ 2) := rfl

/-- Ramanujan's oscillatory sum over all positive ordinates:
`∑'_{k : ℕ} 2 cos(t_k u) / (1 / 4 + t_k^2)`. -/
noncomputable def zetaZeroOscSum (u : ℝ) : ℝ :=
  ∑' k : ℕ, zetaZeroOscTerm u k

/-- Definitional formula for `zetaZeroOscSum`. -/
theorem zetaZeroOscSum_def (u : ℝ) :
    zetaZeroOscSum u = ∑' k : ℕ, zetaZeroOscTerm u k := rfl

/-- Finite truncation of `zetaZeroOscSum` to the first `K` positive ordinates. -/
noncomputable def zetaZeroOscSumTrunc (K : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, zetaZeroOscTerm u k

/-- Definitional formula for `zetaZeroOscSumTrunc`. -/
theorem zetaZeroOscSumTrunc_def (K : ℕ) (u : ℝ) :
    zetaZeroOscSumTrunc K u = ∑ k ∈ Finset.range K, zetaZeroOscTerm u k := rfl

/-- The empty truncation `zetaZeroOscSumTrunc 0 u` vanishes. -/
@[simp] theorem zetaZeroOscSumTrunc_zero (u : ℝ) : zetaZeroOscSumTrunc 0 u = 0 := by
  simp [zetaZeroOscSumTrunc_def]

/-- Inductive step for `zetaZeroOscSumTrunc`. -/
@[simp] theorem zetaZeroOscSumTrunc_succ (K : ℕ) (u : ℝ) :
    zetaZeroOscSumTrunc (K + 1) u = zetaZeroOscSumTrunc K u + zetaZeroOscTerm u K := by
  simp [zetaZeroOscSumTrunc_def, Finset.sum_range_succ]

/-- Positive zero-sum tail `E_K = ∑'_{k : ℕ} 2 / (1 / 4 + t_{k + K}^2)`. -/
noncomputable def zetaZeroTail (K : ℕ) : ℝ :=
  ∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2)

/-- Definitional formula for `zetaZeroTail`. -/
theorem zetaZeroTail_def (K : ℕ) :
    zetaZeroTail K = ∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2) := rfl

/-- Ramanujan's comparison function `R(u) = e^γ (2(√2 - 1) - ∑_k 2 cos(t_k u)/(1/4 + t_k^2))`. -/
noncomputable def ramanujanOscR (u : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - zetaZeroOscSum u)

/-- Definitional formula for `ramanujanOscR`. -/
theorem ramanujanOscR_def (u : ℝ) :
    ramanujanOscR u =
      Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - zetaZeroOscSum u) := rfl

/-- Truncated Ramanujan comparison function `R_K(u)` using the first `K` positive ordinates. -/
noncomputable def ramanujanOscRTrunc (K : ℕ) (u : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - zetaZeroOscSumTrunc K u)

/-- Definitional formula for `ramanujanOscRTrunc`. -/
theorem ramanujanOscRTrunc_def (K : ℕ) (u : ℝ) :
    ramanujanOscRTrunc K u =
      Real.exp Real.eulerMascheroniConstant *
        (2 * (Real.sqrt 2 - 1) - zetaZeroOscSumTrunc K u) := rfl

/-- Value of the empty truncation `R_0(u) = 2 e^γ (√2 - 1)`. -/
@[simp] theorem ramanujanOscRTrunc_zero (u : ℝ) :
    ramanujanOscRTrunc 0 u = Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1)) := by
  simp [ramanujanOscRTrunc_def]

/-- Unconditional summability of `k ↦ 1 / (1 / 4 + t_k^2)`. -/
theorem summable_inv_quarter_add_zetaZeroPosOrd_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) := by
  have hnorm_sum :
      Summable (fun k : ℕ ↦ 4 * (‖zetaZeroVal (upperHalfZetaZeroEquivNat k).val‖ ^ (2 : ℕ))⁻¹) := by
    have hsub :=
      summable_zetaZeroVal_inv_norm_sq.subtype (fun i : ZetaZeroIdx ↦ 0 < (zetaZeroVal i).im)
    exact ((Equiv.summable_iff upperHalfZetaZeroEquivNat).mpr hsub).mul_left 4
  refine hnorm_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  set z := zetaZeroVal (upperHalfZetaZeroEquivNat k).val
  have hz_strip := zetaZeroVal_mem_criticalStrip (upperHalfZetaZeroEquivNat k).val
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hle : ‖z‖ ^ 2 ≤ 4 * (1 / 4 + z.im ^ 2) := by
    rw [hnorm_sq]; nlinarith [hz_strip.1, hz_strip.2.1]
  have hpos1 : 0 < 1 / 4 + z.im ^ 2 := by positivity
  have hpos2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (zetaZeroVal_ne_zero _))
  rw [zetaZeroPosOrd_def, show 4 * (‖z‖ ^ 2)⁻¹ = 4 / ‖z‖ ^ 2 by ring, div_le_div_iff₀ hpos1 hpos2]
  linarith

private lemma summable_two_div_quarter_add_zetaZeroPosOrd_sq :
    Summable (fun k : ℕ ↦ 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) :=
  (summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2).congr fun _ ↦ by ring

/-- Unconditional summability of the oscillatory zero-sum terms `zetaZeroOscTerm u`. -/
theorem summable_zetaZeroOscTerm (u : ℝ) : Summable (zetaZeroOscTerm u) := by
  refine summable_two_div_quarter_add_zetaZeroPosOrd_sq.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, zetaZeroOscTerm_def, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / 4 + (zetaZeroPosOrd k) ^ 2), abs_of_pos two_pos]
  gcongr
  exact mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)

/-- The zero-sum tail `E_K` is nonnegative. -/
theorem zetaZeroTail_nonneg (K : ℕ) : 0 ≤ zetaZeroTail K := by
  rw [zetaZeroTail_def]; exact tsum_nonneg fun _ ↦ by positivity

/-- The zero-sum tail `E_K` is strictly positive. -/
theorem zetaZeroTail_pos (K : ℕ) : 0 < zetaZeroTail K := by
  rw [zetaZeroTail_def]
  have hsum : Summable (fun k : ℕ ↦ 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2)) :=
    (summable_nat_add_iff K).mpr summable_two_div_quarter_add_zetaZeroPosOrd_sq
  exact (show (0 : ℝ) < 2 / (1 / 4 + (zetaZeroPosOrd (0 + K)) ^ 2) by positivity).trans_le
    (hsum.le_tsum 0 fun _ _ ↦ by positivity)

/-- The zero-sum tail equals the full sum minus the first `K` terms. -/
theorem zetaZeroTail_eq_sub_sum (K : ℕ) :
    zetaZeroTail K =
      (∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) -
        ∑ k ∈ Finset.range K, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2) := by
  rw [zetaZeroTail_def]
  linarith [summable_two_div_quarter_add_zetaZeroPosOrd_sq.sum_add_tsum_nat_add K]

/-- The zero-sum tail `E_K` is antitone (nonincreasing) in `K`. -/
theorem zetaZeroTail_antitone : Antitone zetaZeroTail := by
  intro K₁ K₂ hK
  rw [zetaZeroTail_eq_sub_sum K₁, zetaZeroTail_eq_sub_sum K₂]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
    (f := fun k : ℕ ↦ 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) fun _ _ _ ↦ by positivity
  linarith

/-- The zero-sum tail `E_K` tends to `0` as `K → ∞`. -/
theorem tendsto_zetaZeroTail_zero : Tendsto zetaZeroTail atTop (𝓝 0) := by
  set S : ℝ := ∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)
  have hsub : Tendsto (fun K : ℕ ↦ S - ∑ k ∈ Finset.range K, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2))
      atTop (𝓝 (S - S)) :=
    tendsto_const_nhds.sub summable_two_div_quarter_add_zetaZeroPosOrd_sq.hasSum.tendsto_sum_nat
  rw [sub_self] at hsub
  exact hsub.congr fun K ↦ (zetaZeroTail_eq_sub_sum K).symm

/-- Unconditional truncation error bound for the oscillatory zero sum:
`|zetaZeroOscSum u - zetaZeroOscSumTrunc K u| ≤ zetaZeroTail K`. -/
theorem abs_zetaZeroOscSum_sub_trunc_le (K : ℕ) (u : ℝ) :
    |zetaZeroOscSum u - zetaZeroOscSumTrunc K u| ≤ zetaZeroTail K := by
  rw [zetaZeroOscSum_def, zetaZeroOscSumTrunc_def, zetaZeroTail_def]
  have hdiff : (∑' k : ℕ, zetaZeroOscTerm u k) - ∑ k ∈ Finset.range K, zetaZeroOscTerm u k =
      ∑' k : ℕ, zetaZeroOscTerm u (k + K) := by
    linarith [(summable_zetaZeroOscTerm u).sum_add_tsum_nat_add K]
  rw [hdiff]
  have hsum_osc : Summable (fun k : ℕ ↦ zetaZeroOscTerm u (k + K)) :=
    (summable_nat_add_iff K).mpr (summable_zetaZeroOscTerm u)
  have hsum_tail : Summable (fun k : ℕ ↦ 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2)) :=
    (summable_nat_add_iff K).mpr summable_two_div_quarter_add_zetaZeroPosOrd_sq
  calc |∑' k : ℕ, zetaZeroOscTerm u (k + K)|
      ≤ ∑' k : ℕ, |zetaZeroOscTerm u (k + K)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_osc.norm
    _ ≤ ∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2) := by
        refine hsum_osc.abs.tsum_le_tsum (fun k ↦ ?_) hsum_tail
        rw [zetaZeroOscTerm_def, abs_div, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2),
          abs_of_pos two_pos]
        gcongr
        exact mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)

/-- Unconditional truncation error bound for `ramanujanOscR`:
`|R(u) - R_K(u)| ≤ e^γ E_K`. -/
theorem abs_ramanujanOscR_sub_trunc_le (K : ℕ) (u : ℝ) :
    |ramanujanOscR u - ramanujanOscRTrunc K u| ≤
      Real.exp Real.eulerMascheroniConstant * zetaZeroTail K := by
  rw [ramanujanOscR_def, ramanujanOscRTrunc_def]
  have hfac :
      Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) - zetaZeroOscSum u) -
        Real.exp Real.eulerMascheroniConstant *
          (2 * (Real.sqrt 2 - 1) - zetaZeroOscSumTrunc K u) =
      -(Real.exp Real.eulerMascheroniConstant *
        (zetaZeroOscSum u - zetaZeroOscSumTrunc K u)) := by ring
  rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_zetaZeroOscSum_sub_trunc_le K u) (Real.exp_pos _).le

/-- Under `RiemannHypothesis`, every nontrivial zero indexed by `ZetaZeroIdx` has real part `1/2`.
-/
theorem zetaZeroVal_re_eq_half_of_rh (hRH : RiemannHypothesis) (i : ZetaZeroIdx) :
    (zetaZeroVal i).re = 1 / 2 := by
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hξ := zetaEntireCompletion_zetaZeroVal i
  have hne0 := zetaZeroVal_ne_zero i
  have hne1 : zetaZeroVal i ≠ 1 := fun h ↦ by simp [h] at hstrip
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hne0 hne1] at hξ
  have hcomp0 : completedRiemannZeta (zetaZeroVal i) = 0 :=
    (mul_eq_zero.mp hξ).resolve_left (mul_ne_zero hne0 (sub_ne_zero.mpr hne1))
  have hζ : riemannZeta (zetaZeroVal i) = 0 := by
    rw [riemannZeta_def_of_ne_zero hne0, hcomp0, zero_div]
  exact (riemannHypothesis_iff_strip.mp hRH) (zetaZeroVal i) hstrip.1 hstrip.2.1 hζ

/-- Under `RiemannHypothesis`, the Hadamard zero-sum identity reads
`∑'_{k : ℕ} 2 / (1 / 4 + t_k^2) = τ = 2 + γ - log (4 π)`. -/
theorem tsum_two_div_quarter_add_zetaZeroPosOrd_sq_eq_tau (hRH : RiemannHypothesis) :
    (∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) = ramanujanTau := by
  have hre := congrArg Complex.re tsum_upperHalf_zetaZero_inv_add_conj
  have hre_rhs :
      (1 + (Real.eulerMascheroniConstant : ℂ) / 2 - Complex.log (4 * Real.pi) / 2).re =
        ramanujanTau / 2 := by
    have hlog : ((Real.log (4 * Real.pi) : ℝ) : ℂ) = Complex.log (4 * Real.pi) := by
      rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
    rw [← hlog, ramanujanTau_def]
    simp only [sub_re, add_re, one_re, div_ofNat_re, ofReal_re]; ring
  have hre_lhs :
      (∑' i : UpperHalfZetaZeroIdx,
          ((zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹)).re =
        ∑' i : UpperHalfZetaZeroIdx,
          (((zetaZeroVal i.val)⁻¹ + (starRingEnd ℂ (zetaZeroVal i.val))⁻¹)).re :=
    Complex.reCLM.map_tsum summable_upperHalf_zetaZero_inv_add_conj
  rw [hre_rhs, hre_lhs] at hre
  have hreindex : (∑' k : ℕ, 1 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) = ramanujanTau / 2 := by
    rw [← hre, ← upperHalfZetaZeroEquivNat.tsum_eq]
    congr 1; ext k
    set z := zetaZeroVal (upperHalfZetaZeroEquivNat k).val
    have hre_z : z.re = 1 / 2 := zetaZeroVal_re_eq_half_of_rh hRH _
    have hns : Complex.normSq z = 1 / 4 + (zetaZeroPosOrd k) ^ 2 := by
      rw [Complex.normSq_apply, hre_z, zetaZeroPosOrd_def]; ring
    rw [← map_inv₀, Complex.add_conj, Complex.ofReal_re, Complex.inv_re, hre_z, hns]
    ring
  rw [show (∑' k : ℕ, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2)) =
      2 * ∑' k : ℕ, 1 / (1 / 4 + (zetaZeroPosOrd k) ^ 2) by
    rw [← tsum_mul_left]; congr 1; ext k; ring, hreindex]
  ring

/-- Under `RiemannHypothesis`, the zero-sum tail satisfies
`E_K = τ - ∑_{k < K} 2 / (1 / 4 + t_k^2)`. -/
theorem zetaZeroTail_eq_tau_sub_of_rh (hRH : RiemannHypothesis) (K : ℕ) :
    zetaZeroTail K =
      ramanujanTau - ∑ k ∈ Finset.range K, 2 / (1 / 4 + (zetaZeroPosOrd k) ^ 2) := by
  rw [zetaZeroTail_eq_sub_sum, tsum_two_div_quarter_add_zetaZeroPosOrd_sq_eq_tau hRH]

/-- Under `RiemannHypothesis`, `|zetaZeroOscSum u| ≤ τ` for all `u ∈ ℝ`. -/
theorem abs_zetaZeroOscSum_le_tau_of_rh (hRH : RiemannHypothesis) (u : ℝ) :
    |zetaZeroOscSum u| ≤ ramanujanTau := by
  have h := abs_zetaZeroOscSum_sub_trunc_le 0 u
  rw [zetaZeroOscSumTrunc_zero, sub_zero, zetaZeroTail_eq_tau_sub_of_rh hRH 0,
    Finset.range_zero, Finset.sum_empty, sub_zero] at h
  exact h

/-- Under `RiemannHypothesis`, `c₁ ≤ R(u)` for all `u ∈ ℝ`. -/
theorem ramanujanC1_le_ramanujanOscR_of_rh (hRH : RiemannHypothesis) (u : ℝ) :
    ramanujanC1 ≤ ramanujanOscR u := by
  rw [ramanujanC1_def, ramanujanOscR_def]
  have h := (abs_le.mp (abs_zetaZeroOscSum_le_tau_of_rh hRH u)).2
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Under `RiemannHypothesis`, `R(u) ≤ c₂` for all `u ∈ ℝ`. -/
theorem ramanujanOscR_le_ramanujanC2_of_rh (hRH : RiemannHypothesis) (u : ℝ) :
    ramanujanOscR u ≤ ramanujanC2 := by
  rw [ramanujanOscR_def, ramanujanC2_def]
  have h := (abs_le.mp (abs_zetaZeroOscSum_le_tau_of_rh hRH u)).1
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Under `RiemannHypothesis`, for every `x > 0`, the conjugate-paired complex sum
`√x * ∑_{Im ρ > 0} (x^{ρ - 1} / (ρ (1 - ρ)) + x^{conj ρ - 1} / ((conj ρ) (1 - conj ρ)))`
equals the real oscillatory sum `zetaZeroOscSum (log x)`. -/
theorem sqrt_mul_tsum_S1_eq_zetaZeroOscSum_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) *
        (∑' i : UpperHalfZetaZeroIdx,
          ((x : ℂ) ^ (zetaZeroVal i.val - 1) / (zetaZeroVal i.val * (1 - zetaZeroVal i.val)) +
            (x : ℂ) ^ (starRingEnd ℂ (zetaZeroVal i.val) - 1) /
              (starRingEnd ℂ (zetaZeroVal i.val) * (1 - starRingEnd ℂ (zetaZeroVal i.val))))) =
      (zetaZeroOscSum (Real.log x) : ℂ) := by
  have hrhs : (zetaZeroOscSum (Real.log x) : ℂ) =
      ∑' k : ℕ, (zetaZeroOscTerm (Real.log x) k : ℂ) := by
    rw [zetaZeroOscSum_def]
    exact Complex.ofRealCLM.map_tsum (summable_zetaZeroOscTerm (Real.log x))
  rw [← upperHalfZetaZeroEquivNat.tsum_eq, hrhs, ← tsum_mul_left]
  congr 1; ext k
  set z := zetaZeroVal (upperHalfZetaZeroEquivNat k).val
  set t := zetaZeroPosOrd k
  have hre_z : z.re = 1 / 2 := zetaZeroVal_re_eq_half_of_rh hRH _
  have him_z : z.im = t := rfl
  have hz_eq : z = (1 / 2 : ℂ) + (t : ℂ) * I := by apply Complex.ext <;> simp [hre_z, him_z]
  have hcz_eq : starRingEnd ℂ z = (1 / 2 : ℂ) - (t : ℂ) * I := by
    apply Complex.ext <;> simp [hre_z, him_z]
  have hden1 : z * (1 - z) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
    rw [hz_eq]; push_cast; ring_nf; rw [I_sq]; ring
  have hden2 : starRingEnd ℂ z * (1 - starRingEnd ℂ z) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
    rw [hcz_eq]; push_cast; ring_nf; rw [I_sq]; ring
  have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsqrt_eq : (Real.sqrt x : ℂ) = Complex.exp ((1 / 2 : ℂ) * (Real.log x : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hpow1 : (Real.sqrt x : ℂ) * (x : ℂ) ^ (z - 1) = Complex.exp ((t * Real.log x : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, hlogx, hsqrt_eq, ← Complex.exp_add, hz_eq]
    congr 1; push_cast; ring
  have hpow2 : (Real.sqrt x : ℂ) * (x : ℂ) ^ (starRingEnd ℂ z - 1) =
      Complex.exp (-(t * Real.log x : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, hlogx, hsqrt_eq, ← Complex.exp_add, hcz_eq]
    congr 1; push_cast; ring
  rw [hden1, hden2, mul_add, ← mul_div_assoc, ← mul_div_assoc, hpow1, hpow2, ← add_div,
    zetaZeroOscTerm_def]
  have hcos : Complex.exp ((t * Real.log x : ℝ) * I) +
      Complex.exp (-(t * Real.log x : ℝ) * I) = 2 * (Real.cos (t * Real.log x) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring
  rw [hcos]; push_cast; rfl

/-! ### 4. Unconditional Tail Asymptotic `E_K ~ (log K)^2 / (2 π^2 K)` -/

private lemma hasDerivAt_log_sq {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.log s * Real.log s)
      (t⁻¹ * Real.log t + Real.log t * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').mul (Real.hasDerivAt_log ht.ne')
  convert h using 1
  · ext s; exact sq (Real.log s)
  · ring

private lemma hasDerivAt_neg_log_poly_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -((Real.log s) ^ 2 + 2 * Real.log s + 2) / s)
      ((Real.log t) ^ 2 / t ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -((Real.log s) ^ 2 + 2 * Real.log s + 2))
      (-(2 * Real.log t * t⁻¹ + 2 * t⁻¹)) t :=
    (((hasDerivAt_log_sq ht).add ((Real.hasDerivAt_log ht.ne').const_mul 2)).add_const 2).neg
  refine (hnum.div (hasDerivAt_id t) ht.ne').congr_deriv ?_
  simp only [id_eq]; field_simp [ht.ne']; ring

private lemma tendsto_neg_log_poly_div_zero :
    Tendsto (fun s : ℝ ↦ -((Real.log s) ^ 2 + 2 * Real.log s + 2) / s) atTop (𝓝 0) := by
  have h2 : Tendsto (fun s : ℝ ↦ (Real.log s) ^ 2 / s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
  have h1 : Tendsto (fun s : ℝ ↦ Real.log s / s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have h0 : Tendsto (fun s : ℝ ↦ (2 : ℝ) / s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have hcomb := ((h2.add (h1.const_mul 2)).add h0).neg
  rw [mul_zero, add_zero, add_zero, neg_zero] at hcomb
  exact hcomb.congr fun s ↦ by ring

private lemma integrableOn_log_sq_div_sq {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 2) (Ioi x) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht ↦ hasDerivAt_neg_log_poly_div (lt_trans zero_lt_one (lt_of_lt_of_le hx ht)))
    (fun _ _ ↦ by positivity) tendsto_neg_log_poly_div_zero

private lemma integral_Ioi_log_sq_div_sq {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, (Real.log t) ^ 2 / t ^ 2 = ((Real.log x) ^ 2 + 2 * Real.log x + 2) / x := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht ↦ hasDerivAt_neg_log_poly_div (lt_trans zero_lt_one (lt_of_lt_of_le hx ht)))
    (fun _ _ ↦ by positivity) tendsto_neg_log_poly_div_zero
  rw [h]; ring

private lemma integral_log_sq_div_sq_atTop :
    Tendsto
      (fun x : ℝ ↦ (∫ t in Ioi x, (Real.log t) ^ 2 / t ^ 2) / ((Real.log x) ^ 2 / x))
      atTop (𝓝 1) := by
  have hinv := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ ↦ 2 / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  have h2 : Tendsto (fun x : ℝ ↦ 2 / (Real.log x) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, sq] using (hinv.mul hinv).const_mul 2
  refine (by simpa using (tendsto_const_nhds.add h1).add h2 :
      Tendsto (fun x : ℝ ↦ 1 + 2 / Real.log x + 2 / (Real.log x) ^ 2) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [integral_Ioi_log_sq_div_sq (by linarith)]
  field_simp [(by linarith : x ≠ 0), (Real.log_pos (by linarith)).ne']

private lemma antitoneOn_log_sq_div_sq :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 2) (Ici (Real.exp 1)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · intro t ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
    exact (((Real.continuousAt_log ht0.ne').pow 2).div (continuousAt_id.pow 2)
      (pow_ne_zero 2 ht0.ne')).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans ht
    exact (((Real.differentiableAt_log ht0.ne').pow 2).div (differentiableAt_id.pow 2)
      (pow_ne_zero 2 ht0.ne')).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans ht
    have hlog_ge : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht.le
    have hd : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ 2 / s ^ 2)
        ((2 * Real.log t * t⁻¹ * t ^ 2 - (Real.log t) ^ 2 * (2 * t)) / (t ^ 2) ^ 2) t :=
      (hasDerivAt_log_sq ht0).div (by simpa [pow_one] using hasDerivAt_pow 2 t)
        (pow_ne_zero 2 ht0.ne')
    rw [hd.deriv,
      show (2 * Real.log t * t⁻¹ * t ^ 2 - (Real.log t) ^ 2 * (2 * t)) / (t ^ 2) ^ 2 =
        2 * Real.log t * (1 - Real.log t) / t ^ 3 by field_simp [ht0.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private lemma summable_log_sq_div_sq :
    Summable (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  have h3 : Real.exp 1 ≤ ((3 : ℕ) : ℝ) := by
    have : ((3 : ℕ) : ℝ) = 3 := by norm_num
    linarith [Real.exp_one_lt_d9]
  exact (antitoneOn_log_sq_div_sq.mono (Set.Ici_subset_Ici.mpr h3)).summable_of_integrableOn_Ioi
    (integrableOn_log_sq_div_sq (by norm_num)) fun _ _ ↦ by positivity

private lemma tendsto_tsum_log_sq_div_sq_tail :
    Tendsto
      (fun K : ℕ ↦
        (∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2) /
          ((Real.log K) ^ 2 / K))
      atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun t ↦ (Real.log t) ^ 2 / t ^ 2
  have hanti : ∀ K : ℕ, 3 ≤ K → AntitoneOn f (Ici (K : ℝ)) := by
    intro K hK
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact antitoneOn_log_sq_div_sq.mono (Set.Ici_subset_Ici.mpr (by linarith [Real.exp_one_lt_d9]))
  have hshift_lo :
      Tendsto (fun K : ℕ ↦ (∫ t in Ioi ((K + 1 : ℕ) : ℝ), f t) / ((Real.log K) ^ 2 / K))
        atTop (𝓝 1) := by
    have h1 := integral_log_sq_div_sq_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hx_r : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
      have h : Tendsto (fun x : ℝ ↦ (1 + x⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
        (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
    have h2 : Tendsto (fun K : ℕ ↦
        ((Real.log ((K + 1 : ℕ) : ℝ)) ^ 2 / ((K + 1 : ℕ) : ℝ)) / ((Real.log K) ^ 2 / K))
        atTop (𝓝 1) := by
      have hmul := ((tendsto_log_add_one_div_log.pow 2).mul hx_r).comp tendsto_natCast_atTop_atTop
      rw [one_pow, one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with K hK
      have hlogK : Real.log K ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < K))).ne'
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : (K : ℝ) ≠ 0), (by positivity : (K : ℝ) + 1 ≠ 0), hlogK]
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hlog : 0 < Real.log ((K + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < K + 1))
    have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    exact div_mul_div_cancel₀ (div_pos (sq_pos_of_pos hlog) hK1).ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift_lo
    (integral_log_sq_div_sq_atTop.comp tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with K hK
    have hden : 0 < (Real.log K) ^ 2 / K := by
      have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
      positivity
    have hle := (hanti (K + 1) (by omega)).integral_le_tsum_comp_add (K + 1)
      summable_log_sq_div_sq fun _ _ ↦ by dsimp [f]; positivity
    have heq : (∑' k : ℕ, f ((k + (K + 1) : ℕ) : ℝ)) =
        ∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2 := by
      congr 1; ext k; dsimp only [f]
      rw [show ((k + (K + 1) : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [heq] at hle
    exact div_le_div_of_nonneg_right hle hden.le
  · filter_upwards [eventually_ge_atTop 3] with K hK
    have hden : 0 < (Real.log K) ^ 2 / K := by
      have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
      positivity
    have hle := (hanti K hK).tsum_comp_add_le_integral K
      (integrableOn_log_sq_div_sq (by exact_mod_cast (by omega : 1 < K)))
      fun _ _ ↦ by dsimp [f]; positivity
    have heq : (∑' k : ℕ, f ((k + K + 1 : ℕ) : ℝ)) =
        ∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2 := by
      congr 1; ext k; dsimp only [f]
      rw [show ((k + K + 1 : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [heq] at hle
    exact div_le_div_of_nonneg_right hle hden.le

/-- Unconditional tail asymptotic: `E_K / ((log K)^2 / (2 π^2 K)) → 1` as `K → ∞`. -/
theorem tendsto_zetaZeroTail_div :
    Tendsto
      (fun K : ℕ ↦ zetaZeroTail K / ((Real.log K) ^ 2 / (2 * Real.pi ^ 2 * K)))
      atTop (𝓝 1) := by
  have hterm_ratio :
      Tendsto
        (fun n : ℕ ↦
          (2 / (1 / 4 + (zetaZeroPosOrd n) ^ 2)) /
            ((1 / (2 * Real.pi ^ 2)) *
              ((Real.log ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2)))
        atTop (𝓝 1) := by
    have hq :
        Tendsto
          (fun n : ℕ ↦
            (1 / 4 + (zetaZeroPosOrd n) ^ 2) /
              (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) ^ 2)
          atTop (𝓝 1) := by
      have hsq :
          Tendsto
            (fun n : ℕ ↦
              (zetaZeroPosOrd n / (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))) ^ 2)
            atTop (𝓝 1) := by simpa using tendsto_zetaZeroPosOrd_div.pow 2
      have hbase_atTop :
          Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))
            atTop atTop := by
        have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          exact div_pos (Real.log_pos hx) (by linarith)
        have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop :=
          (Filter.Tendsto.inv_tendsto_nhdsGT_zero
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)).congr
            fun x ↦ inv_div _ _
        have hmul := hinv.const_mul_atTop (show (0 : ℝ) < 2 * Real.pi by positivity)
        refine (hmul.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n ↦ ?_
        simp only [Function.comp_apply]; ring
      have hquarter :
          Tendsto
            (fun n : ℕ ↦
              (1 / 4 : ℝ) / (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) ^ 2)
            atTop (𝓝 0) := by
        have hsq_atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hbase_atTop
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq_atTop).const_mul (1 / 4 : ℝ)
      have hadd := hquarter.add hsq
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n _
      rw [div_pow (zetaZeroPosOrd n), ← add_div]
    have hinv := hq.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    field_simp [hlog, Real.pi_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0),
      (by positivity : 1 / 4 + (zetaZeroPosOrd n) ^ 2 ≠ 0)]
  have hsum_ref : Summable (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1)) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr summable_log_sq_div_sq
  have htail_ratio :
      Tendsto
        (fun K : ℕ ↦
          zetaZeroTail K /
            ((1 / (2 * Real.pi ^ 2)) *
              ∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2))
        atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hterm_ratio (ε / 2) (half_pos hε)
    refine ⟨max N 2, fun K hK ↦ ?_⟩
    have hKN : N ≤ K := (le_max_left N 2).trans hK
    have hK2 : 2 ≤ K := (le_max_right N 2).trans hK
    let a : ℕ → ℝ := fun k ↦ 2 / (1 / 4 + (zetaZeroPosOrd (k + K)) ^ 2)
    let b : ℕ → ℝ := fun k ↦
      (1 / (2 * Real.pi ^ 2)) *
        ((Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2)
    have hsum1 : Summable a :=
      (summable_nat_add_iff K).mpr summable_two_div_quarter_add_zetaZeroPosOrd_sq
    have hsum2 : Summable b := by
      have h := (summable_nat_add_iff K).mpr (hsum_ref.mul_left (1 / (2 * Real.pi ^ 2)))
      simpa [b, Nat.cast_add] using h
    have hS_eq :
        (1 / (2 * Real.pi ^ 2)) *
          ∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2 =
        ∑' k : ℕ, b k := tsum_mul_left.symm
    have hS_pos : 0 < ∑' k : ℕ, b k := by
      have h0pos : 0 < b 0 := by
        dsimp only [b]
        have hlog : 0 < Real.log ((0 + K : ℕ) + 1 : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < 0 + K + 1))
        positivity
      exact h0pos.trans_le (hsum2.le_tsum 0 fun _ _ ↦ by dsimp [b]; positivity)
    have hle_half : |∑' k : ℕ, (a k - b k)| ≤ (ε / 2) * ∑' k : ℕ, b k := by
      rw [← tsum_mul_left]
      calc |∑' k : ℕ, (a k - b k)|
          ≤ ∑' k : ℕ, |a k - b k| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm
        _ ≤ ∑' k : ℕ, (ε / 2) * b k := by
            refine (hsum1.sub hsum2).abs.tsum_le_tsum (fun k ↦ ?_) (hsum2.mul_left (ε / 2))
            have hdist := hN (k + K) (le_trans hKN (Nat.le_add_left K k))
            have hbk : 0 < b k := by
              dsimp only [b]
              have hlog : 0 < Real.log ((k + K : ℕ) + 1 : ℝ) :=
                Real.log_pos (by exact_mod_cast (by omega : 1 < k + K + 1))
              positivity
            change |a k / b k - 1| < ε / 2 at hdist
            rw [show a k / b k - 1 = (a k - b k) / b k by field_simp [hbk.ne'],
              abs_div, abs_of_pos hbk, div_lt_iff₀ hbk] at hdist
            exact hdist.le
    rw [hS_eq, Real.dist_eq, zetaZeroTail_def]
    change |(∑' k : ℕ, a k) / (∑' k : ℕ, b k) - 1| < ε
    rw [show (∑' k : ℕ, a k) / (∑' k : ℕ, b k) - 1 =
        ((∑' k : ℕ, a k) - ∑' k : ℕ, b k) / (∑' k : ℕ, b k) by field_simp [hS_pos.ne'],
      ← hsum1.tsum_sub hsum2, abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos]
    exact hle_half.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hS_pos)
  have hmul := htail_ratio.mul tendsto_tsum_log_sq_div_sq_tail
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hsum_k : Summable (fun k : ℕ ↦
      (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff K).mpr hsum_ref
  have hS_ne :
      (∑' k : ℕ, (Real.log ((k + K : ℕ) + 1 : ℝ)) ^ 2 / ((k + K : ℕ) + 1 : ℝ) ^ 2) ≠ 0 := by
    have h0pos : 0 < (Real.log ((0 + K : ℕ) + 1 : ℝ)) ^ 2 / ((0 + K : ℕ) + 1 : ℝ) ^ 2 := by
      have hlog : 0 < Real.log ((0 + K : ℕ) + 1 : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 0 + K + 1))
      positivity
    exact (h0pos.trans_le (hsum_k.le_tsum 0 fun _ _ ↦ by positivity)).ne'
  have hlogK : Real.log K ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < K))).ne'
  field_simp [hS_ne, hlogK, Real.pi_pos.ne', (by positivity : (K : ℝ) ≠ 0)]

end Complex
