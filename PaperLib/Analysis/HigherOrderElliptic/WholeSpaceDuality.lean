/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.L1
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Space Variable-Coefficient Elliptic Isomorphism and Uniqueness by Duality

This module establishes the foundational whole-space perturbation and duality machinery on
`EuclideanSpace ℝ (Fin N)` around strongly elliptic constant-coefficient operators of order `2m`:

* Canonical multi-index splitting `splitMultiIndex` peeling up to degree `j` from a multi-index.
* Whole-space `L^r` isomorphism `exists_surjective_wholeSpaceVarOp_add_smul` via Neumann-series
  perturbation around `wholeSpaceConstResolvent`.
* Density of complex test functions `denseRange_ofComplexTestFunction_top` on `ℝ^N` and uniqueness
  by duality `ae_eq_zero_of_integral_wholeSpaceVarOp_eq_zero` for the distributional kernel in
  `L^r(ℝ^N; ℂ)`.

Everything is proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Canonical Multi-Index Splitting -/

section SplitMultiIndex

/-- Canonical splitting of a multi-index `β : MultiIndex N` into `(β₁, β₂)` with `β₁ + β₂ = β` and
`MultiIndex.degree β₁ = min (MultiIndex.degree β) j`, peeling greedily across `i : Fin N`. -/
def splitMultiIndex {N : ℕ} (β : MultiIndex N) (j : ℕ) : MultiIndex N × MultiIndex N :=
  let β₁ : MultiIndex N := fun i ↦ min (β i) (j - ∑ t ∈ Finset.univ.filter (· < i), β t)
  (β₁, fun i ↦ β i - β₁ i)

theorem splitMultiIndex_def {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    splitMultiIndex β j =
      (fun i ↦ min (β i) (j - ∑ t ∈ Finset.univ.filter (· < i), β t),
       fun i ↦ β i - min (β i) (j - ∑ t ∈ Finset.univ.filter (· < i), β t)) := by rfl

@[simp] theorem splitMultiIndex_fst_le {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    (splitMultiIndex β j).1 ≤ β := fun _ ↦ min_le_left _ _

@[simp] theorem splitMultiIndex_snd_le {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    (splitMultiIndex β j).2 ≤ β := fun _ ↦ Nat.sub_le _ _

@[simp] theorem splitMultiIndex_add {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    (splitMultiIndex β j).1 + (splitMultiIndex β j).2 = β := by
  ext i; exact Nat.add_sub_of_le (min_le_left _ _)

private lemma sum_splitMultiIndex_fst_lt {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    ∀ n : ℕ, n ≤ N →
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < n), (splitMultiIndex β j).1 i =
        min (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < n), β i) j := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    let i₀ : Fin N := ⟨n, hn⟩
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.val < n + 1) =
        insert i₀ (Finset.univ.filter (fun i : Fin N ↦ i.val < n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]; omega
    have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin N ↦ i.val < n) := by simp [i₀]
    have hlt_eq : Finset.univ.filter (· < i₀) = Finset.univ.filter (fun i : Fin N ↦ i.val < n) := by
      ext i; simp [Fin.lt_def, i₀]
    rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hn)]
    have hfst : (splitMultiIndex β j).1 i₀ =
        min (β i₀) (j - ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < n), β i) := by
      simp only [splitMultiIndex_def, hlt_eq]
    rw [hfst]; set P := ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < n), β i; omega

theorem degree_splitMultiIndex_fst {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    MultiIndex.degree (splitMultiIndex β j).1 = min (MultiIndex.degree β) j := by
  have h := sum_splitMultiIndex_fst_lt β j N le_rfl
  rw [show Finset.univ.filter (fun i : Fin N ↦ i.val < N) = Finset.univ by ext i; simp] at h
  simpa only [MultiIndex.degree_def] using h

theorem degree_splitMultiIndex_fst_le {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    MultiIndex.degree (splitMultiIndex β j).1 ≤ j := by
  rw [degree_splitMultiIndex_fst]; exact min_le_right _ _

theorem degree_splitMultiIndex_snd {N : ℕ} (β : MultiIndex N) (j : ℕ) :
    MultiIndex.degree (splitMultiIndex β j).2 = MultiIndex.degree β - j := by
  have hadd := congrArg MultiIndex.degree (splitMultiIndex_add β j)
  rw [MultiIndex.degree_add, degree_splitMultiIndex_fst] at hadd; omega

theorem degree_splitMultiIndex_snd_le {N m k : ℕ} (hk : k < 2 * m) {β : MultiIndex N}
    (hβ : MultiIndex.degree β ≤ 2 * m) :
    MultiIndex.degree (splitMultiIndex β (2 * m - 1 - k)).2 ≤ k + 1 := by
  rw [degree_splitMultiIndex_snd]; omega

theorem degree_splitMultiIndex_of_eq {N m k : ℕ} (hk : k < 2 * m) {β : MultiIndex N}
    (hβ : MultiIndex.degree β = 2 * m) :
    MultiIndex.degree (splitMultiIndex β (2 * m - 1 - k)).1 = 2 * m - 1 - k ∧
      MultiIndex.degree (splitMultiIndex β (2 * m - 1 - k)).2 = k + 1 := by
  rw [degree_splitMultiIndex_fst, degree_splitMultiIndex_snd, hβ]; omega

end SplitMultiIndex

/-! ### 2. Whole-Space Variable-Coefficient `L^r` Isomorphism -/

section VariableOpIso

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev TopSet (N : ℕ) : Set (Euc N) := ((⊤ : Opens (Euc N)) : Set (Euc N))

private abbrev vol (N : ℕ) : Measure (Euc N) := volume

private abbrev volTop (N : ℕ) : Measure (Euc N) := volume.restrict (TopSet N)

private lemma vol_eq_restrict_top (N : ℕ) : vol N = volTop N := by simp [vol, volTop, TopSet]

private lemma norm_toLp_top_le_of_ae_norm_le {N : ℕ} {μ : Measure (Euc N)}
    {f : Euc N → ℂ} (hf : MemLp f ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hbound
  · exact hf.aestronglyMeasurable

private lemma exists_twoSidedInv_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : ‖K‖ < 1) :
    ∃ S : E →L[ℂ] E,
      (ContinuousLinearMap.id ℂ E + K).comp S = ContinuousLinearMap.id ℂ E ∧
      S.comp (ContinuousLinearMap.id ℂ E + K) = ContinuousLinearMap.id ℂ E := by
  let U : (E →L[ℂ] E)ˣ := Units.oneSub (-K) (by rwa [norm_neg])
  have hU : (U : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E + K := by
    change ContinuousLinearMap.id ℂ E - (-K) = _; rw [sub_neg_eq_add]
  exact ⟨↑U⁻¹, by have h := U.mul_inv; rwa [hU] at h, by have h := U.inv_mul; rwa [hU] at h⟩

private lemma norm_mul_holder_le {N : ℕ} {μ : Measure (Euc N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp ℂ ⊤ μ) (g : Lp ℂ p μ) : ‖(ContinuousLinearMap.mul ℂ ℂ).holder p a g‖ ≤ ‖a‖ * ‖g‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖g‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ a g
    _ ≤ 1 * ‖a‖ * ‖g‖ := by gcongr
    _ = ‖a‖ * ‖g‖ := by rw [one_mul]

private lemma coeFn_sum_lp {N : ℕ} {ι : Type} {μ : Measure (Euc N)} {p : ℝ≥0∞} (s : Finset ι)
    (F : ι → Lp ℂ p μ) : (∑ i ∈ s, F i : Lp ℂ p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : Euc N → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma locallyIntegrable_lp_vol {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : Lp ℂ r (vol N)) :
    LocallyIntegrable (u : Euc N → ℂ) volume := by
  have h1 : LocallyIntegrableOn (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) u : _ → ℂ) univ
      volume := by
    simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
      Lp.locallyIntegrableOn (castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) u) Fact.out
  exact locallyIntegrableOn_univ.1 (by
    convert h1 using 1; ext x; exact (coeFn_castLpₗᵢ (vol_eq_restrict_top N) u x).symm)

private lemma ellipticOpLpL_sub_eq {N m : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (a b : MultiIndex N → Euc N → ℂ)
    (ha : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (a β) ⊤ (volTop N))
    (hb : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (b β) ⊤ (volTop N))
    (hab : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (fun x ↦ a β x - b β x) ⊤ (volTop N))
    (u : ComplexWkp (vol N) ⊤ r (2 * m)) :
    ellipticOpLpL ⊤ r m a ha u - ellipticOpLpL ⊤ r m b hb u =
      ellipticOpLpL ⊤ r m (fun β x ↦ a β x - b β x) hab u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (ellipticOpLpL ⊤ r m a ha u) (ellipticOpLpL ⊤ r m b hb u),
    coeFn_ellipticOpLpL_ae ⊤ r m a ha u, coeFn_ellipticOpLpL_ae ⊤ r m b hb u,
    coeFn_ellipticOpLpL_ae ⊤ r m (fun β x ↦ a β x - b β x) hab u] with x hsub ha_x hb_x hab_x
  rw [hsub, Pi.sub_apply, ha_x, hb_x, hab_x, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma norm_ellipticOpLpL_le {N m : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (a : MultiIndex N → Euc N → ℂ)
    (ha : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (a β) ⊤ (volTop N))
    (u : ComplexWkp (vol N) ⊤ r (2 * m)) :
    ‖ellipticOpLpL ⊤ r m a ha u‖ ≤ ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
      ‖(ha β.val (mem_multiIndicesLe.1 β.property)).toLp (a β.val)‖ *
        ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) u‖ := by
  let term : {β // β ∈ multiIndicesLe N (2 * m)} → Lp ℂ r (volTop N) := fun β ↦
    (ContinuousLinearMap.mul ℂ ℂ).holder r ((ha β.val (mem_multiIndicesLe.1 β.property)).toLp
        (a β.val))
      (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) u)
  have happ : ellipticOpLpL ⊤ r m a ha u =
      (-1 : ℂ) ^ m • ∑ β ∈ (multiIndicesLe N (2 * m)).attach, term β := by
    refine Lp.ext ?_
    have hterms : ∀ᵐ x ∂(volTop N), ∀ β : {β // β ∈ multiIndicesLe N (2 * m)},
        (term β : _ → ℂ) x =
          a β.val x * (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) u : _ → ℂ) x :=
      ae_all_iff.2 fun β ↦ by
        filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := r)
            ((ha β.val (mem_multiIndicesLe.1 β.property)).toLp (a β.val))
            (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) u),
          (ha β.val (mem_multiIndicesLe.1 β.property)).coeFn_toLp] with x h1 h2
        dsimp only [term]; rw [h1, h2]; rfl
    filter_upwards [coeFn_ellipticOpLpL_ae ⊤ r m a ha u,
      Lp.coeFn_smul ((-1 : ℂ) ^ m) (∑ β ∈ (multiIndicesLe N (2 * m)).attach, term β),
      coeFn_sum_lp (multiIndicesLe N (2 * m)).attach term, hterms] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    congr 1; exact Finset.sum_congr rfl fun β _ ↦ (h4 β).symm
  rw [happ, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ norm_mul_holder_le _ _)

private lemma opNorm_varOp_perturbation_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m)
      (f : Lp ℂ r (volTop N)),
      μ ^ (2 * m - MultiIndex.degree α) *
          ‖weakMultiDeriv α hα (wholeSpaceConstResolvent hN hm hr1 hr_top c hc hμ f)‖ ≤ C * ‖f‖)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_small : ((multiIndicesLe N (2 * m)).card : ℝ) * (ε₀ * C) ≤ 1 / 4)
    (b : MultiIndex N → Euc N → ℂ)
    (hb_bdd : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (b β) ⊤ (volTop N))
    (hb_osc : ∀ β, MultiIndex.degree β = 2 * m → ∀ᵐ x ∂(vol N), ‖b β x - c β‖ ≤ ε₀)
    {μ : ℝ} (hμ1 : 1 ≤ μ)
    (hμ_large : (∑ β ∈ (multiIndicesLe N (2 * m)).attach,
      ‖(hb_bdd β.val (mem_multiIndicesLe.1 β.property)).toLp (b β.val)‖) * (C / μ) ≤ 1 / 4)
    (a_const : MultiIndex N → Euc N → ℂ)
    (ha_eq : ∀ β, a_const β = fun _ ↦ if MultiIndex.degree β = 2 * m then c β else 0)
    (ha_const : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (a_const β) ⊤ (volTop N)) :
    ‖(ellipticOpLpL ⊤ r m b hb_bdd - ellipticOpLpL ⊤ r m a_const ha_const).comp
      (wholeSpaceConstResolvent hN hm hr1 hr_top c hc (lt_of_lt_of_le zero_lt_one hμ1))‖ ≤
        1 / 2 := by
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let R₀ := wholeSpaceConstResolvent (r := r) hN hm hr1 hr_top c hc hμpos
  have hb_diff : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (fun x ↦ b β x - a_const β x) ⊤
      (volTop N) := fun β hβ ↦ (hb_bdd β hβ).sub (ha_const β hβ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  change ‖ellipticOpLpL ⊤ r m b hb_bdd (R₀ f) - ellipticOpLpL ⊤ r m a_const ha_const (R₀ f)‖ ≤ _
  rw [ellipticOpLpL_sub_eq b a_const hb_bdd ha_const hb_diff (R₀ f)]
  refine (norm_ellipticOpLpL_le _ hb_diff (R₀ f)).trans ?_
  have hterm_le : ∀ β : {β // β ∈ multiIndicesLe N (2 * m)},
      ‖(hb_diff β.val (mem_multiIndicesLe.1 β.property)).toLp (fun x ↦ b β.val x -
          a_const β.val x)‖ *
          ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (R₀ f)‖ ≤
        (ε₀ * C + ‖(hb_bdd β.val (mem_multiIndicesLe.1 β.property)).toLp (b β.val)‖ *
            (C / μ)) * ‖f‖ := by
    intro β
    have hβle : MultiIndex.degree β.val ≤ 2 * m := mem_multiIndicesLe.1 β.property
    have hderiv := hC hμpos β.val hβle f
    by_cases hdeg : MultiIndex.degree β.val = 2 * m
    · have hdiff_le : ‖(hb_diff β.val hβle).toLp (fun x ↦ b β.val x - a_const β.val x)‖ ≤ ε₀ := by
        refine norm_toLp_top_le_of_ae_norm_le (hb_diff β.val hβle) hε₀.le ?_
        have hosc : ∀ᵐ x ∂(volTop N), ‖b β.val x - c β.val‖ ≤ ε₀ := by
          simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using hb_osc β.val hdeg
        filter_upwards [hosc] with x hx; simpa [ha_eq β.val, hdeg] using hx
      have hwd_le : ‖weakMultiDeriv β.val hβle (R₀ f)‖ ≤ C * ‖f‖ := by simpa [hdeg] using hderiv
      calc _ ≤ ε₀ * (C * ‖f‖) := mul_le_mul hdiff_le hwd_le (norm_nonneg _) hε₀.le
        _ ≤ _ := by rw [add_mul, mul_assoc]; exact le_add_of_nonneg_right (by positivity)
    · have hdiff_eq : (hb_diff β.val hβle).toLp (fun x ↦ b β.val x - a_const β.val x) =
          (hb_bdd β.val hβle).toLp (b β.val) := Lp.ext (by
        filter_upwards [(hb_diff β.val hβle).coeFn_toLp,
            (hb_bdd β.val hβle).coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp [ha_eq β.val, hdeg])
      have hpow_ge : μ ≤ μ ^ (2 * m - MultiIndex.degree β.val) :=
        (pow_one μ).symm.trans_le (pow_le_pow_right₀ hμ1 (by omega))
      have hwd_le : ‖weakMultiDeriv β.val hβle (R₀ f)‖ ≤ (C / μ) * ‖f‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hμpos, mul_comm]
        exact (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans hderiv
      rw [hdiff_eq]
      calc _ ≤ ‖(hb_bdd β.val hβle).toLp (b β.val)‖ * ((C / μ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hwd_le (norm_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg hε₀.le hCpos.le, norm_nonneg f]
  refine (Finset.sum_le_sum fun β _ ↦ hterm_le β).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
    nsmul_eq_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-- **Variable-coefficient whole-space `L^r` isomorphism.** For a strongly elliptic
constant-coefficient top-order symbol `c` of order `2m`, there exists a small oscillation threshold
`ε₀ > 0` (depending only on `N, m, r, c`) such that for every bounded variable-coefficient family
`b` whose top-order coefficients stay within `ε₀` of `c` almost everywhere, the shifted operator
`u ↦ L_b u + μ^{2m} u : W^{2m, r}(ℝ^N; ℂ) →L[ℂ] L^r(ℝ^N; ℂ)` admits a continuous two-sided inverse
for all sufficiently large `μ ≥ μ₀`. -/
theorem exists_surjective_wholeSpaceVarOp_add_smul {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
        (hb_bdd : ∀ β, MultiIndex.degree β ≤ 2 * m →
          MemLp (b β) ⊤ (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))),
        (∀ β, MultiIndex.degree β = 2 * m →
          ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ‖b β x - c β‖ ≤ ε₀) →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ ∀ {μ : ℝ}, μ₀ ≤ μ →
        ∃ R : Lp ℂ r (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ]
          ComplexWkp (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ r (2 * m),
          (∀ f, ellipticOpLpL ⊤ r m b hb_bdd (R f) +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f) = f) ∧
            (∀ u, R (ellipticOpLpL ⊤ r m b hb_bdd u +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u) = u) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_const_norm_weakMultiDeriv_wholeSpaceConstResolvent_le (r := r) hN hm hr1 hr_top c hc
  let n_top : ℝ := ((multiIndicesLe N (2 * m)).card : ℝ) + 1
  have hn_top : 0 < n_top := by positivity
  let ε₀ : ℝ := 1 / (4 * n_top * C)
  have hε₀ : 0 < ε₀ := by positivity
  have hε_small : ((multiIndicesLe N (2 * m)).card : ℝ) * (ε₀ * C) ≤ 1 / 4 := by
    have hcard : ((multiIndicesLe N (2 * m)).card : ℝ) ≤ n_top := by dsimp only [n_top]; linarith
    have hεC : n_top * (ε₀ * C) = 1 / 4 := by dsimp only [ε₀]; field_simp [hn_top.ne', hCpos.ne']
    nlinarith [mul_nonneg hε₀.le hCpos.le]
  refine ⟨ε₀, hε₀, fun b hb_bdd hb_osc ↦ ?_⟩
  let a_const : MultiIndex N → Euc N → ℂ :=
    fun β _ ↦ if MultiIndex.degree β = 2 * m then c β else 0
  have ha_const : ∀ β, MultiIndex.degree β ≤ 2 * m → MemLp (a_const β) ⊤ (volTop N) :=
    fun _ _ ↦ memLp_top_const _
  let M_low : ℝ :=
    ∑ β ∈ (multiIndicesLe N (2 * m)).attach, ‖(hb_bdd β.val
        (mem_multiIndicesLe.1 β.property)).toLp (b β.val)‖
  have hM_low : 0 ≤ M_low := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨max 1 (4 * (M_low + 1) * C), le_max_left _ _, fun {μ} hμ ↦ ?_⟩
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hμ_large : M_low * (C / μ) ≤ 1 / 4 := by
    have hμ_ge : 4 * (M_low + 1) * C ≤ μ := (le_max_right _ _).trans hμ
    rw [mul_div_assoc', div_le_iff₀ hμpos]; nlinarith
  let L : ComplexWkp (vol N) ⊤ r (2 * m) →L[ℂ] Lp ℂ r (volTop N) :=
    ellipticOpLpL ⊤ r m b hb_bdd + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp
  let L₀ : ComplexWkp (vol N) ⊤ r (2 * m) →L[ℂ] Lp ℂ r (volTop N) :=
    ellipticOpLpL ⊤ r m a_const ha_const + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp
  let R₀ := wholeSpaceConstResolvent (r := r) hN hm hr1 hr_top c hc hμpos
  have hL₀R₀ : ∀ f, L₀ (R₀ f) = f :=
    ellipticOpLpL_wholeSpaceConstResolvent_add_smul hN hm hr1 hr_top c hc hμpos
      a_const (fun _ ↦ rfl) ha_const
  have hR₀L₀ : ∀ u, R₀ (L₀ u) = u :=
    wholeSpaceConstResolvent_ellipticOpLpL_add_smul hN hm hr1 hr_top c hc hμpos
      a_const (fun _ ↦ rfl) ha_const
  let K : Lp ℂ r (volTop N) →L[ℂ] Lp ℂ r (volTop N) :=
    (ellipticOpLpL ⊤ r m b hb_bdd - ellipticOpLpL ⊤ r m a_const ha_const).comp R₀
  have hcomp_eq : L.comp R₀ = ContinuousLinearMap.id ℂ (Lp ℂ r (volTop N)) + K := by
    ext1 f
    have hsub : K f = L (R₀ f) - L₀ (R₀ f) := by
      change ellipticOpLpL ⊤ r m b hb_bdd (R₀ f) - ellipticOpLpL ⊤ r m a_const ha_const (R₀ f) = _
      simp [L, L₀]
    change L (R₀ f) = f + K f; rw [hsub, hL₀R₀ f, add_sub_cancel]
  have hK_norm : ‖K‖ ≤ 1 / 2 := opNorm_varOp_perturbation_le hN hm hr1 hr_top c hc hCpos hC hε₀
    hε_small b hb_bdd hb_osc hμ1 hμ_large a_const (fun _ ↦ rfl) ha_const
  obtain ⟨S, hS_right, hS_left⟩ := exists_twoSidedInv_one_add K (by linarith)
  have hUS : ∀ f, L (R₀ (S f)) = f := fun f ↦ by
    have h := congrArg (fun T : Lp ℂ r (volTop N) →L[ℂ] Lp ℂ r (volTop N) ↦ T f) hS_right
    rwa [← hcomp_eq] at h
  have hSU : ∀ g, S (L (R₀ g)) = g := fun g ↦ by
    have h := congrArg (fun T : Lp ℂ r (volTop N) →L[ℂ] Lp ℂ r (volTop N) ↦ T g) hS_left
    rwa [← hcomp_eq] at h
  refine ⟨R₀.comp S, hUS, fun u ↦ ?_⟩
  change R₀ (S (L u)) = u
  calc R₀ (S (L u)) = R₀ (S (L (R₀ (L₀ u)))) := by rw [hR₀L₀ u]
    _ = R₀ (L₀ u) := by rw [hSU (L₀ u)]
    _ = u := hR₀L₀ u

end VariableOpIso

/-! ### 3. Test-Function Density on `ℝ^N` and Uniqueness by Duality -/

section DualityUniqueness

/-- Complex smooth compactly supported test functions are dense in `ComplexWkp volume ⊤ p k`
for `1 ≤ p < ∞`. -/
theorem denseRange_ofComplexTestFunction_top {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : ℕ) :
    DenseRange (ComplexWkp.ofComplexTestFunction
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (Ω := ⊤) (p := p) k) := by
  rw [DenseRange, dense_iff_closure_eq, ← complexWkp0Submodule_eq_closure_range]
  refine Set.eq_univ_of_forall fun u ↦ ?_
  change u ∈ complexWkp0Submodule volume ⊤ p k; rw [mem_complexWkp0Submodule_iff]
  have hreal : ∀ w : TauCeti.Wkp (vol N) ⊤ p k, w ∈ TauCeti.wkp0Submodule volume ⊤ p k := fun w ↦ by
    have hmem := Wkp.denseRange_ofTestFunctionₗ_top hp k w
    rwa [← TauCeti.coe_wkp0Submodule] at hmem
  exact ⟨hreal u.re, hreal u.im⟩

private lemma ae_eq_of_integral_mul_complex_testFunction {N : ℕ}
    {f g : Euc N → ℂ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ), ∫ x, f x * φ x = ∫ x, g x * φ x) : f =ᵐ[volume] g := by
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.sub hg).locallyIntegrableOn univ) fun φ hφ hφc _ ↦ by
      let Φ : 𝓓((⊤ : Opens (Euc N)), ℂ) := ⟨fun x ↦ (φ x : ℂ), Complex.ofRealCLM.contDiff.comp hφ,
        hφc.comp_left Complex.ofReal_zero, subset_univ _⟩
      have h1 : Integrable (fun x ↦ Φ x * f x) volume := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hf.locallyIntegrableOn _)
      have h2 : Integrable (fun x ↦ Φ x * g x) volume := by
        simpa only [ContinuousLinearMap.mul_apply'] using
          Φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hg.locallyIntegrableOn _)
      rw [show (fun x ↦ φ x • (f - g) x) = fun x ↦ (Φ x * f x) - (Φ x * g x) from
          funext fun x ↦ by
            change (φ x : ℂ) * (f x - g x) = (φ x : ℂ) * f x - (φ x : ℂ) * g x; ring,
        integral_sub h1 h2, integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (f x)),
        integral_congr_ae (.of_forall fun x ↦ mul_comm (Φ x) (g x)), h Φ, sub_self]
  filter_upwards [hzero] with x hx; simpa [sub_eq_zero] using hx (mem_univ x)

private lemma continuous_integral_mul_lp {N : ℕ} {r r' : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    (hrr' : r.HolderConjugate r') (h : Lp ℂ r (vol N)) :
    Continuous fun ψ : Lp ℂ r' (volTop N) ↦ ∫ x, (h : Euc N → ℂ) x * (ψ : Euc N → ℂ) x := by
  have : ENNReal.HolderTriple r r' 1 := hrr'
  let h_ν : Lp ℂ r (volTop N) := castLpₗᵢ (𝕜 := ℂ) (vol_eq_restrict_top N) h
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  have hint : ∀ ψ : Lp ℂ r' (volTop N),
      Integrable (fun x ↦ (h : Euc N → ℂ) x * (ψ : _ → ℂ) x) volume := fun ψ ↦ by
    have hP : Integrable (((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ : Lp ℂ 1 (volTop N)) :
        _ → ℂ) volume := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
        L1.integrable_coeFn ((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ)
    have h1 : (((ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν ψ : Lp ℂ 1 (volTop N)) : _ → ℂ) =ᵐ[vol N]
        fun x ↦ (h_ν : _ → ℂ) x * (ψ : _ → ℂ) x := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ,
        ContinuousLinearMap.mul_apply'] using (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r :=
          1) h_ν ψ
    exact hP.congr (h1.mono fun x hx ↦ by dsimp only [h_ν] at hx ⊢; rw [hx, coeFn_castLpₗᵢ])
  refine LipschitzWith.continuous (K := ‖h_ν‖₊) (LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hint ψ₁) (hint ψ₂)]
  let P : Lp ℂ 1 (volTop N) := (ContinuousLinearMap.mul ℂ ℂ).holder 1 h_ν (ψ₁ - ψ₂)
  have hP_ae : (P : _ → ℂ) =ᵐ[volume] fun x ↦
      (h : _ → ℂ) x * (ψ₁ : _ → ℂ) x - (h : _ → ℂ) x * (ψ₂ : _ → ℂ) x := by
    have h1 : (P : _ → ℂ) =ᵐ[volume] fun x ↦
        (h_ν : _ → ℂ) x * ((ψ₁ - ψ₂ : Lp ℂ r' (volTop N)) : _ → ℂ) x := by
      simpa only [P, volTop, TopSet, Opens.coe_top, Measure.restrict_univ,
        ContinuousLinearMap.mul_apply'] using
        (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) h_ν (ψ₁ - ψ₂)
    have hsub : ((ψ₁ - ψ₂ : Lp ℂ r' (volTop N)) : _ → ℂ) =ᵐ[volume] (ψ₁ : _ → ℂ) - (ψ₂ : _ →
      ℂ) := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub ψ₁ ψ₂
    filter_upwards [h1, hsub] with x hx1 hx2; rw [hx1, coeFn_castLpₗᵢ, hx2, Pi.sub_apply, mul_sub]
  calc ‖∫ x, ((h : _ → ℂ) x * (ψ₁ : _ → ℂ) x - (h : _ → ℂ) x * (ψ₂ : _ → ℂ) x)‖
      = ‖∫ x, (P : _ → ℂ) x‖ := by rw [integral_congr_ae hP_ae]
    _ ≤ ∫ x, ‖(P : _ → ℂ) x‖ := norm_integral_le_integral_norm _
    _ = ‖P‖ := by
        simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
          (L1.norm_eq_integral_norm P).symm
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖h_ν‖ * ‖ψ₁ - ψ₂‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ h_ν (ψ₁ - ψ₂)
    _ ≤ 1 * ‖h_ν‖ * ‖ψ₁ - ψ₂‖ := by gcongr
    _ = (‖h_ν‖₊ : ℝ) * ‖ψ₁ - ψ₂‖ := by rw [one_mul]; rfl

private lemma one_lt_conjExponent_and_ne_top {r : ℝ≥0∞} (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    1 < r.conjExponent ∧ r.conjExponent ≠ ⊤ := by
  have hrr' := ENNReal.HolderConjugate.conjExponent hr1.le
  rw [hrr'.conj_eq]
  refine ⟨ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.2
    (ENNReal.sub_ne_top hr_top)).ne', ?_⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr1).ne'⟩

/-- **Uniqueness by duality for variable-coefficient whole-space elliptic operators.** Under the
small-oscillation threshold `ε₀ > 0` for the Hölder conjugate exponent `r'`, any `h ∈ L^r(ℝ^N; ℂ)`
annihilating `(L_b + μ^{2m} I) φ` for every test function `φ ∈ 𝓓(ℝ^N; ℂ)` vanishes in `L^r`. -/
theorem ae_eq_zero_of_integral_wholeSpaceVarOp_eq_zero {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (c : MultiIndex N → ℂ)
    (hc : IsStronglyEllipticConst m c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ),
        (∀ β, MultiIndex.degree β ≤ 2 * m →
          MemLp (b β) ⊤ (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) →
        (∀ β, MultiIndex.degree β = 2 * m →
          ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ‖b β x - c β‖ ≤ ε₀) →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ ∀ {μ : ℝ}, μ₀ ≤ μ →
        ∀ h : Lp ℂ r (volume : Measure (EuclideanSpace ℝ (Fin N))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℂ),
            ∫ x, (h : EuclideanSpace ℝ (Fin N) → ℂ) x *
              (((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
                  b β x * coordMultiDeriv β (φ : EuclideanSpace ℝ (Fin N) → ℂ) x) +
                (μ : ℂ) ^ (2 * m) * φ x) = 0) →
          h = 0 := by
  let r' : ℝ≥0∞ := r.conjExponent
  have hrr' : r.HolderConjugate r' := ENNReal.HolderConjugate.conjExponent hr1.le
  obtain ⟨hr'1, hr'_top⟩ := one_lt_conjExponent_and_ne_top hr1 hr_top
  have : Fact (1 ≤ r') := ⟨hr'1.le⟩
  obtain ⟨ε₀, hε₀, hsurj⟩ :=
    exists_surjective_wholeSpaceVarOp_add_smul (r := r') hN hm hr'1 hr'_top c hc
  refine ⟨ε₀, hε₀, fun b hb_bdd hb_osc ↦ ?_⟩
  obtain ⟨μ₀, hμ₀, hR⟩ := hsurj b hb_bdd hb_osc
  refine ⟨μ₀, hμ₀, fun {μ} hμ h hdist ↦ ?_⟩
  obtain ⟨R, hR_right, _⟩ := hR hμ
  let L : ComplexWkp (vol N) ⊤ r' (2 * m) →L[ℂ] Lp ℂ r' (volTop N) :=
    ellipticOpLpL ⊤ r' m b hb_bdd + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp
  let Φ : Lp ℂ r' (volTop N) → ℂ := fun ψ ↦ ∫ x, (h : Euc N → ℂ) x * (ψ : Euc N → ℂ) x
  have hΦL_test : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ),
      Φ (L (ComplexWkp.ofComplexTestFunction (2 * m) φ)) = 0 := fun φ ↦ by
    let uφ := ComplexWkp.ofComplexTestFunction (μ := vol N) (Ω := ⊤) (p := r') (2 * m) φ
    have hto : (ComplexWkp.toLp uφ : _ → ℂ) =ᵐ[volume] (φ : _ → ℂ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        ComplexWkp.toLp_ofComplexTestFunction_ae (2 * m) φ
    have hderiv : ∀ᵐ x ∂(volume : Measure (Euc N)), ∀ β : {β // β ∈ multiIndicesLe N (2 * m)},
        (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) uφ : _ → ℂ) x =
          coordMultiDeriv β.val (φ : _ → ℂ) x :=
      ae_all_iff.2 fun β ↦ by
        have hcompat := weakMultiDeriv_contDiff_compat β.val (mem_multiIndicesLe.1 β.property) uφ
          (f := (φ : _ → ℂ)) (φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
          (ComplexWkp.toLp_ofComplexTestFunction_ae (2 * m) φ)
        have hcompat' : (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) uφ : _ →
            ℂ) =ᵐ[volume]
            coordMultiDeriv β.val (φ : _ → ℂ) := by
          simpa only [vol, Opens.coe_top, Measure.restrict_univ] using hcompat
        exact hcompat'
    have hadd : (L uφ : _ → ℂ) =ᵐ[volume] (ellipticOpLpL ⊤ r' m b hb_bdd uφ : _ → ℂ) +
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uφ : _ → ℂ) := by
      simpa only [L, add_apply, smul_apply, volTop, TopSet, Opens.coe_top, Measure.restrict_univ]
        using Lp.coeFn_add (ellipticOpLpL ⊤ r' m b hb_bdd uφ)
          (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uφ)
    have hsmul : (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uφ : _ → ℂ) =ᵐ[volume]
        ((μ : ℂ) ^ (2 * m)) • (ComplexWkp.toLp uφ : _ → ℂ) := by
      simpa only [volTop, TopSet, Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp uφ)
    have hop : (ellipticOpLpL ⊤ r' m b hb_bdd uφ : _ → ℂ) =ᵐ[volume] fun x ↦
        (-1 : ℂ) ^ m * ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
          b β.val x * (weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) uφ : _ → ℂ) x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        coeFn_ellipticOpLpL_ae ⊤ r' m b hb_bdd uφ
    have hLu : (L uφ : _ → ℂ) =ᵐ[volume] fun x ↦
        ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
          b β x * coordMultiDeriv β (φ : _ → ℂ) x) + (μ : ℂ) ^ (2 * m) * φ x := by
      filter_upwards [hadd, hsmul, hop, hto, hderiv] with x hx1 hx2 hx3 hx4 hx5
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]; congr 1; congr 1
      rw [← Finset.sum_attach (multiIndicesLe N (2 * m))
        (fun β ↦ b β x * coordMultiDeriv β (φ : _ → ℂ) x)]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hx5 β]
    change ∫ x, (h : _ → ℂ) x * (L uφ : _ → ℂ) x = 0
    rw [integral_congr_ae (hLu.mono fun x hx ↦ congrArg ((h : _ → ℂ) x * ·) hx)]; exact hdist φ
  have hΦL_all : ∀ u : ComplexWkp (vol N) ⊤ r' (2 * m), Φ (L u) = 0 := fun u ↦
    congrFun ((denseRange_ofComplexTestFunction_top hr'_top (2 * m)).equalizer
      ((continuous_integral_mul_lp hrr' h).comp L.continuous) continuous_const (funext hΦL_test)) u
  have hzero_test : ∀ φ : 𝓓((⊤ : Opens (Euc N)), ℂ), ∫ x, (h : Euc N → ℂ) x * φ x = 0 := fun φ ↦ by
    let ψ : Lp ℂ r' (volTop N) := ComplexWkp.toLp
      (ComplexWkp.ofComplexTestFunction (μ := vol N) (Ω := ⊤) (p := r') 0 φ)
    have hψ : (ψ : _ → ℂ) =ᵐ[volume] (φ : _ → ℂ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        ComplexWkp.toLp_ofComplexTestFunction_ae (μ := vol N) (Ω := ⊤) (p := r') 0 φ
    have h0 := hΦL_all (R ψ); rw [show L (R ψ) = ψ from hR_right ψ] at h0; rw [← h0]
    exact integral_congr_ae (hψ.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  refine Lp.ext ?_
  have hae : (h : _ → ℂ) =ᵐ[volume] (fun _ ↦ (0 : ℂ)) :=
    ae_eq_of_integral_mul_complex_testFunction (locallyIntegrable_lp_vol h)
      (locallyIntegrable_const (0 : ℂ)) fun φ ↦ by simpa using hzero_test φ
  filter_upwards [hae, Lp.coeFn_zero ℂ r (vol N)] with x h1 h2; rw [h1, h2]; rfl

end DualityUniqueness

end HigherOrderElliptic
