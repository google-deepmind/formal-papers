/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesTheory
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Bridge
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Puiseux
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Restricted Analytic Division Language and Puiseux Tameness

Defines the Denef–van den Dries function family `Real.restrictedAnalyticDivFamily` obtained by
adjoining restricted division `Real.restrictedDiv` (`x / y` when `|x| ≤ |y|` and `y ≠ 0`, else
`0`) to `Real.restrictedAnalyticFamily`, and establishes closure of `Real.IsPuiseuxAtZero` under
all `restrictedAnalyticDivFamily` term functions, yielding eventual truth stability of
quantifier-free sets along Puiseux curves and immediate one-dimensional o-minimality
(`Real.isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDiv`).

## Main declarations

* `Real.restrictedDiv`, `Real.pfRestrictedDivF`, `Real.restrictedAnalyticDivFamily`.
* `Real.IsPuiseuxAtZero.comp_isTermFun_anDiv`,
  `Real.eventually_mem_or_notMem_of_isQFDefinableIn_anDiv`,
  `Real.isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDiv`.
-/

public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 1. Restricted Division and Term / QF Combinators -/

/-- Restricted division on `ℝ`: returns `x / y` when `|x| ≤ |y|` and `y ≠ 0`, and `0`
otherwise. Factored onto canonical `Real.restrictedDivFun`. -/
@[expose] noncomputable def restrictedDiv (x y : ℝ) : ℝ :=
  restrictedDivFun ![x, y]

lemma restrictedDiv_def (x y : ℝ) :
    restrictedDiv x y = if |x| ≤ |y| ∧ y ≠ 0 then x / y else 0 := rfl

lemma restrictedDiv_of_abs_le {x y : ℝ} (hxy : |x| ≤ |y|) (hy : y ≠ 0) :
    restrictedDiv x y = x / y :=
  restrictedDivFun_of_le_of_ne_zero hxy hy

lemma restrictedDiv_of_not {x y : ℝ} (h : ¬ (|x| ≤ |y| ∧ y ≠ 0)) :
    restrictedDiv x y = 0 :=
  restrictedDivFun_of_not h

lemma abs_restrictedDiv_le_one (x y : ℝ) : |restrictedDiv x y| ≤ 1 :=
  abs_restrictedDivFun_le_one ![x, y]

@[simp] lemma restrictedDiv_zero_right (x : ℝ) : restrictedDiv x 0 = 0 :=
  restrictedDivFun_zero_right x

/-- Binary restricted division function `(v₀, v₁) ↦ restrictedDiv v₀ v₁` on
`Fin 2 → ℝ`. Compatibility alias for `Real.restrictedDivFun`. -/
@[expose] noncomputable def pfRestrictedDivF : (Fin 2 → ℝ) → ℝ :=
  restrictedDivFun

@[simp] lemma pfRestrictedDivF_apply (v : Fin 2 → ℝ) :
    pfRestrictedDivF v = restrictedDiv (v 0) (v 1) := rfl

/-- Denef–van den Dries function family $\mathcal{F}_{\mathrm{an}, D}$: restricted real-analytic
functions together with binary restricted division. Factored onto `Real.anDivFamily`. -/
@[expose] noncomputable def restrictedAnalyticDivFamily : Real.FunctionFamily :=
  anDivFamily

lemma restrictedDivFun_mem_restrictedAnalyticDivFamily :
    pfRestrictedDivF ∈ restrictedAnalyticDivFamily 2 :=
  Or.inr rfl

lemma restrictedAnalyticFamily_subset_anDiv (n : ℕ) :
    restrictedAnalyticFamily n ⊆ restrictedAnalyticDivFamily n :=
  Set.subset_union_left

/-- Composition of a term function with a tuple of term functions is a term function. -/
lemma isTermFun_comp {F : Real.FunctionFamily} {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : IsTermFun F f) {g : Fin k → (Fin n → ℝ) → ℝ} (hg : ∀ j, IsTermFun F (g j)) :
    IsTermFun F (fun x : Fin n → ℝ ↦ f (fun j ↦ g j x)) :=
  hf.comp g hg

lemma isTermFun_neg {F : Real.FunctionFamily} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) : IsTermFun F (fun x ↦ -f x) :=
  hf.neg

lemma isTermFun_sub {F : Real.FunctionFamily} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (hg : IsTermFun F g) : IsTermFun F (fun x ↦ f x - g x) :=
  hf.sub hg

lemma isTermFun_restrictedDiv {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun restrictedAnalyticDivFamily f)
    (hg : IsTermFun restrictedAnalyticDivFamily g) :
    IsTermFun restrictedAnalyticDivFamily (fun x ↦ restrictedDiv (f x) (g x)) := by
  have h := IsTermFun.apply pfRestrictedDivF restrictedDivFun_mem_restrictedAnalyticDivFamily
    (fun i : Fin 2 ↦ Fin.cases f (fun _ ↦ g) i)
    (fun i ↦ by fin_cases i <;> assumption)
  exact h

lemma isTermFun_restrictedAnalytic {n m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube m)) {h : Fin m → (Fin n → ℝ) → ℝ}
    (hh : ∀ i, IsTermFun restrictedAnalyticDivFamily (h i)) :
    IsTermFun restrictedAnalyticDivFamily (fun x ↦ (unitCube m).indicator g (fun i ↦ h i x)) :=
  IsTermFun.apply _ (restrictedAnalyticFamily_subset_anDiv m
    (indicator_unitCube_mem_restrictedAnalyticFamily hg)) h hh

/-- Preimage of a QF-definable set under a tuple of term functions is QF-definable. -/
lemma isQFDefinableIn_preimage_isTermFun {F : Real.FunctionFamily} {n k : ℕ}
    {S : Set (Fin k → ℝ)} (hS : IsQFDefinableIn F S)
    {g : Fin k → (Fin n → ℝ) → ℝ} (hg : ∀ j, IsTermFun F (g j)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} :=
  hS.comp g hg

lemma isQFDefinableIn_biUnion {F : Real.FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i ∈ s, A i) :=
  IsQFDefinableIn.biUnion s A hA

lemma isQFDefinableIn_iUnion {F : Real.FunctionFamily} {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i, A i) :=
  IsQFDefinableIn.iUnion A hA

lemma isQFDefinableIn_iInter {F : Real.FunctionFamily} {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i, A i) :=
  IsQFDefinableIn.iInter A hA

lemma isQFDefinableIn_of_isSemialgebraic (F : Real.FunctionFamily) {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    IsQFDefinableIn F S :=
  isQFDefinableIn_mono (fun _ ↦ Set.empty_subset _)
    (isQFDefinableIn_emptyFunctionFamily_iff.mpr hS)

/-! ### 2. Puiseux Closure of `restrictedAnalyticDivFamily` and 1D O-Minimality -/

/-- A Puiseux germ at `0⁺` that is eventually bounded has a finite right-hand limit at `0⁺`. -/
lemma IsPuiseuxAtZero.exists_tendsto_of_eventually_bdd {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g)
    {M : ℝ} (hbdd : ∀ᶠ t : ℝ in 𝓝[>] 0, |g t| ≤ M) :
    ∃ c : ℝ, |c| ≤ M ∧ Tendsto g (𝓝[>] 0) (𝓝 c) := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · have hM0 : 0 ≤ M := by
      obtain ⟨t, ht0, htM⟩ := (h0.and hbdd).exists
      simpa [ht0] using htM
    exact ⟨0, by simpa using hM0, tendsto_const_nhds.congr' h0.symm⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
    have htend_rpow : Tendsto (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) 0 :=
          continuousAt_id.rpow_const (Or.inr hp_pos.le)
        simpa [Real.zero_rpow hp_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ Real.rpow_pos_of_pos ht _
    have htend_pow : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [zero_pow hp.ne'] using
          ((continuous_pow p : Continuous fun t : ℝ ↦ t ^ p).tendsto 0).mono_left
            nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ pow_pos ht p
    have hm_nn : 0 ≤ m := by
      by_contra hm_neg
      push Not at hm_neg
      let r : ℕ := (-m).toNat
      have hr_pos : 0 < r := by omega
      have hr_eq : (r : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have htr0 : Tendsto (fun t : ℝ ↦ |t ^ r * g (t ^ p)|) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' (g := fun t : ℝ ↦ t ^ r * M)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
        · filter_upwards [htend_pow.eventually hbdd, self_mem_nhdsWithin] with t ht ht0
          rw [abs_mul, abs_of_pos (pow_pos ht0 r)]
          exact mul_le_mul_of_nonneg_left ht (pow_pos ht0 r).le
        · have h1 : Tendsto (fun t : ℝ ↦ t ^ r * M) (𝓝[>] 0) (𝓝 (0 ^ r * M)) :=
            (((continuous_pow r : Continuous fun t : ℝ ↦ t ^ r).mul continuous_const).tendsto
              0).mono_left nhdsWithin_le_nhds
          simpa [zero_pow hr_pos.ne'] using h1
      have htrh : Tendsto (fun t : ℝ ↦ |t ^ r * g (t ^ p)|) (𝓝[>] 0) (𝓝 |h 0|) := by
        refine (hh.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
        rw [ht, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hr_eq, neg_add_cancel,
          zpow_zero, one_mul]
      exact hh0 (abs_eq_zero.mp (tendsto_nhds_unique htrh htr0))
    let d : ℕ := m.toNat
    have hd : (d : ℤ) = m := Int.toNat_of_nonneg hm_nn
    let u : ℝ → ℝ := fun t ↦ t ^ d * h t
    have hu_cont : ContinuousAt u 0 := ((continuous_pow d).continuousAt).mul hh.continuousAt
    have htend_g : Tendsto g (𝓝[>] 0) (𝓝 (u 0)) := by
      have hcomp : Tendsto (fun t : ℝ ↦ u (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0) (𝓝 (u 0)) :=
        (hu_cont.tendsto.mono_left nhdsWithin_le_nhds).comp htend_rpow
      refine hcomp.congr' ?_
      filter_upwards [htend_rpow.eventually hev, self_mem_nhdsWithin] with t ht ht0
      have hpow : (t ^ ((p : ℝ)⁻¹)) ^ p = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
      rw [hpow] at ht
      simpa only [u, ← zpow_natCast, hd] using ht.symm
    refine ⟨u 0, ?_, htend_g⟩
    exact le_of_tendsto htend_g.abs hbdd

/-- `IsPuiseuxAtZero` is closed under restricted division. -/
lemma IsPuiseuxAtZero.restrictedDiv {f g : ℝ → ℝ}
    (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g) :
    IsPuiseuxAtZero (fun t ↦ Real.restrictedDiv (f t) (g t)) := by
  rcases hg.eventually_sign_const with hg0 | hgpos | hgneg
  · refine isPuiseuxAtZero_congr (f := 0) ?_ isPuiseuxAtZero_zero
    filter_upwards [hg0] with t ht
    simp [Real.restrictedDiv, ht]
  · have hgne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := hgpos.mono fun _ ht ↦ ht.ne'
    have hdiff : IsPuiseuxAtZero (fun t ↦ f t * f t - g t * g t) :=
      (hf.mul hf).sub (hg.mul hg)
    rcases hdiff.eventually_sign_const with hd0 | hdpos | hdneg
    · refine isPuiseuxAtZero_congr (f := fun t ↦ f t / g t) ?_ (hf.div hg)
      filter_upwards [hd0, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        have hsub : f t * f t - g t * g t = 0 := hdt
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
    · refine isPuiseuxAtZero_congr (f := 0) ?_ isPuiseuxAtZero_zero
      filter_upwards [hdpos] with t hdt
      have hnot : ¬ (|f t| ≤ |g t| ∧ g t ≠ 0) := fun h ↦ by
        have hsq : f t ^ 2 ≤ g t ^ 2 := sq_le_sq.mpr h.1
        nlinarith
      exact (restrictedDiv_of_not hnot).symm
    · refine isPuiseuxAtZero_congr (f := fun t ↦ f t / g t) ?_ (hf.div hg)
      filter_upwards [hdneg, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
  · have hgne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := hgneg.mono fun _ ht ↦ ht.ne
    have hdiff : IsPuiseuxAtZero (fun t ↦ f t * f t - g t * g t) :=
      (hf.mul hf).sub (hg.mul hg)
    rcases hdiff.eventually_sign_const with hd0 | hdpos | hdneg
    · refine isPuiseuxAtZero_congr (f := fun t ↦ f t / g t) ?_ (hf.div hg)
      filter_upwards [hd0, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        have hsub : f t * f t - g t * g t = 0 := hdt
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
    · refine isPuiseuxAtZero_congr (f := 0) ?_ isPuiseuxAtZero_zero
      filter_upwards [hdpos] with t hdt
      have hnot : ¬ (|f t| ≤ |g t| ∧ g t ≠ 0) := fun h ↦ by
        have hsq : f t ^ 2 ≤ g t ^ 2 := sq_le_sq.mpr h.1
        nlinarith
      exact (restrictedDiv_of_not hnot).symm
    · refine isPuiseuxAtZero_congr (f := fun t ↦ f t / g t) ?_ (hf.div hg)
      filter_upwards [hdneg, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm

/-- `IsPuiseuxAtZero` is closed under composition with restricted real-analytic functions. -/
lemma IsPuiseuxAtZero.comp_indicator_unitCube {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (unitCube m)) {g : Fin m → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxAtZero (g i)) :
    IsPuiseuxAtZero (fun t ↦ (unitCube m).indicator F (fun i ↦ g i t)) := by
  have hcoord : ∀ i : Fin m,
      (∀ᶠ t : ℝ in 𝓝[>] 0, |g i t| ≤ 1) ∨
        (∀ᶠ t : ℝ in 𝓝[>] 0, 1 < |g i t|) := by
    intro i
    have hdiff : IsPuiseuxAtZero (fun t ↦ g i t * g i t - 1) :=
      ((hg i).mul (hg i)).sub (isPuiseuxAtZero_const 1)
    rcases hdiff.eventually_sign_const with h0 | hpos | hneg
    · left
      filter_upwards [h0] with t ht
      have hsq : (g i t) ^ 2 ≤ 1 ^ 2 := by
        have h0' : g i t * g i t - 1 = 0 := ht
        nlinarith
      simpa using sq_le_sq.mp hsq
    · right
      filter_upwards [hpos] with t ht
      have hsq : (1 : ℝ) ^ 2 < (g i t) ^ 2 := by nlinarith
      simpa using sq_lt_sq.mp hsq
    · left
      filter_upwards [hneg] with t ht
      have hsq : (g i t) ^ 2 ≤ 1 ^ 2 := by nlinarith
      simpa using sq_le_sq.mp hsq
  by_cases hout : ∃ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < |g i t|
  · rcases hout with ⟨i, hi⟩
    refine isPuiseuxAtZero_congr (f := 0) ?_ isPuiseuxAtZero_zero
    filter_upwards [hi] with t ht
    have hnot : (fun j ↦ g j t) ∉ unitCube m := by
      intro hmem
      have hbi := mem_unitCube_iff.mp hmem i
      have habs : |g i t| ≤ 1 := abs_le.mpr hbi
      linarith
    exact (Set.indicator_of_notMem hnot F).symm
  · have hin : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, |g i t| ≤ 1 :=
      fun i ↦ (hcoord i).resolve_right fun h ↦ hout ⟨i, h⟩
    choose c hc_abs hc_tend using fun i ↦ (hg i).exists_tendsto_of_eventually_bdd (hin i)
    have hc_mem : c ∈ unitCube m := mem_unitCube_iff.mpr fun i ↦ abs_le.mp (hc_abs i)
    have hcomp : IsPuiseuxAtZero (fun t ↦ F (fun i ↦ g i t)) :=
      IsPuiseuxAtZero.comp_analyticAt (hF c hc_mem) hg hc_tend
    refine isPuiseuxAtZero_congr ?_ hcomp
    filter_upwards [Filter.eventually_all.mpr hin] with t ht
    have hmem : (fun i ↦ g i t) ∈ unitCube m :=
      mem_unitCube_iff.mpr fun i ↦ abs_le.mp (ht i)
    exact (Set.indicator_of_mem hmem F).symm

/-- Every `restrictedAnalyticDivFamily` term function evaluated along a tuple of Puiseux germs
at `0⁺` is again a Puiseux germ at `0⁺`. -/
theorem IsPuiseuxAtZero.comp_isTermFun_anDiv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun restrictedAnalyticDivFamily f) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxAtZero (g i)) :
    IsPuiseuxAtZero (fun t ↦ f (fun i ↦ g i t)) := by
  induction hf with
  | proj i => exact hg i
  | const r => exact isPuiseuxAtZero_const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | @apply m h hh _ _ ih =>
    rcases hh with ⟨F, hF, rfl⟩ | hdiv
    · exact IsPuiseuxAtZero.comp_indicator_unitCube hF ih
    · rcases m with _ | _ | _ | m
      · exact hdiv.elim
      · exact hdiv.elim
      · have hr : h = pfRestrictedDivF := hdiv
        subst hr
        exact (ih 0).restrictedDiv (ih 1)
      · exact hdiv.elim

/-- `IsPuiseuxWith p` is closed under restricted division (preserving the denominator `p`). -/
lemma IsPuiseuxWith.restrictedDiv {p : ℕ} {f g : ℝ → ℝ}
    (hf : IsPuiseuxWith p f) (hg : IsPuiseuxWith p g) :
    IsPuiseuxWith p (fun t ↦ Real.restrictedDiv (f t) (g t)) := by
  have hp : 0 < p := hf.pos
  rcases hg.toIsPuiseuxAtZero.eventually_sign_const with hg0 | hgpos | hgneg
  · refine (isPuiseuxWith_zero hp).congr ?_
    filter_upwards [hg0] with t ht
    simp [Real.restrictedDiv, ht]
  · have hgne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := hgpos.mono fun _ ht ↦ ht.ne'
    have hdiff : IsPuiseuxWith p (fun t ↦ f t * f t - g t * g t) := (hf.mul hf).sub (hg.mul hg)
    rcases hdiff.toIsPuiseuxAtZero.eventually_sign_const with hd0 | hdpos | hdneg
    · refine (hf.div hg).congr ?_
      filter_upwards [hd0, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        have hsub : f t * f t - g t * g t = 0 := hdt
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
    · refine (isPuiseuxWith_zero hp).congr ?_
      filter_upwards [hdpos] with t hdt
      have hnot : ¬ (|f t| ≤ |g t| ∧ g t ≠ 0) := fun h ↦ by
        have hsq : f t ^ 2 ≤ g t ^ 2 := sq_le_sq.mpr h.1
        nlinarith
      exact (restrictedDiv_of_not hnot).symm
    · refine (hf.div hg).congr ?_
      filter_upwards [hdneg, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by rw [← sq_le_sq]; nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
  · have hgne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := hgneg.mono fun _ ht ↦ ht.ne
    have hdiff : IsPuiseuxWith p (fun t ↦ f t * f t - g t * g t) := (hf.mul hf).sub (hg.mul hg)
    rcases hdiff.toIsPuiseuxAtZero.eventually_sign_const with hd0 | hdpos | hdneg
    · refine (hf.div hg).congr ?_
      filter_upwards [hd0, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by
        rw [← sq_le_sq]
        have hsub : f t * f t - g t * g t = 0 := hdt
        nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm
    · refine (isPuiseuxWith_zero hp).congr ?_
      filter_upwards [hdpos] with t hdt
      have hnot : ¬ (|f t| ≤ |g t| ∧ g t ≠ 0) := fun h ↦ by
        have hsq : f t ^ 2 ≤ g t ^ 2 := sq_le_sq.mpr h.1
        nlinarith
      exact (restrictedDiv_of_not hnot).symm
    · refine (hf.div hg).congr ?_
      filter_upwards [hdneg, hgne] with t hdt hgt
      have habs : |f t| ≤ |g t| := by rw [← sq_le_sq]; nlinarith
      exact (restrictedDiv_of_abs_le habs hgt).symm

/-- `IsPuiseuxWith p` is closed under composition with restricted real-analytic functions. -/
lemma IsPuiseuxWith.comp_indicator_unitCube {p m : ℕ} (hp : 0 < p) {F : (Fin m → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (unitCube m)) {g : Fin m → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxWith p (g i)) :
    IsPuiseuxWith p (fun t ↦ (unitCube m).indicator F (fun i ↦ g i t)) := by
  have hcoord : ∀ i : Fin m,
      (∀ᶠ t : ℝ in 𝓝[>] 0, |g i t| ≤ 1) ∨
        (∀ᶠ t : ℝ in 𝓝[>] 0, 1 < |g i t|) := by
    intro i
    have hdiff : IsPuiseuxAtZero (fun t ↦ g i t * g i t - 1) :=
      (((hg i).toIsPuiseuxAtZero).mul (hg i).toIsPuiseuxAtZero).sub (isPuiseuxAtZero_const 1)
    rcases hdiff.eventually_sign_const with h0 | hpos | hneg
    · left
      filter_upwards [h0] with t ht
      have hsq : (g i t) ^ 2 ≤ 1 ^ 2 := by
        have h0' : g i t * g i t - 1 = 0 := ht
        nlinarith
      simpa using sq_le_sq.mp hsq
    · right
      filter_upwards [hpos] with t ht
      have hsq : (1 : ℝ) ^ 2 < (g i t) ^ 2 := by nlinarith
      simpa using sq_lt_sq.mp hsq
    · left
      filter_upwards [hneg] with t ht
      have hsq : (g i t) ^ 2 ≤ 1 ^ 2 := by nlinarith
      simpa using sq_le_sq.mp hsq
  by_cases hout : ∃ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < |g i t|
  · rcases hout with ⟨i, hi⟩
    refine (isPuiseuxWith_zero hp).congr ?_
    filter_upwards [hi] with t ht
    have hnot : (fun j ↦ g j t) ∉ unitCube m := fun hmem ↦ by
      have habs : |g i t| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hmem i)
      linarith
    exact (Set.indicator_of_notMem hnot F).symm
  · have hin : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, |g i t| ≤ 1 :=
      fun i ↦ (hcoord i).resolve_right fun h ↦ hout ⟨i, h⟩
    choose c hc_abs hc_tend using fun i ↦
      (hg i).toIsPuiseuxAtZero.exists_tendsto_of_eventually_bdd (hin i)
    have hc_mem : c ∈ unitCube m := mem_unitCube_iff.mpr fun i ↦ abs_le.mp (hc_abs i)
    have hcomp : IsPuiseuxWith p (fun t ↦ F (fun i ↦ g i t)) :=
      IsPuiseuxWith.comp_analyticAt hp (hF c hc_mem) hg hc_tend
    refine hcomp.congr ?_
    filter_upwards [Filter.eventually_all.mpr hin] with t ht
    exact (Set.indicator_of_mem (mem_unitCube_iff.mpr fun i ↦ abs_le.mp (ht i)) F).symm

/-- Every `restrictedAnalyticDivFamily` term function preserves `IsPuiseuxWith p`. -/
theorem IsPuiseuxWith.comp_isTermFun_anDiv {p n : ℕ} (hp : 0 < p) {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun restrictedAnalyticDivFamily f) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxWith p (g i)) :
    IsPuiseuxWith p (fun t ↦ f (fun i ↦ g i t)) := by
  induction hf with
  | proj i => exact hg i
  | const r => exact isPuiseuxWith_const hp r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | @apply m h hh _ _ ih =>
    rcases hh with ⟨F, hF, rfl⟩ | hdiv
    · exact IsPuiseuxWith.comp_indicator_unitCube hp hF ih
    · rcases m with _ | _ | _ | m
      · exact hdiv.elim
      · exact hdiv.elim
      · have hr : h = pfRestrictedDivF := hdiv
        subst hr
        exact (ih 0).restrictedDiv (ih 1)
      · exact hdiv.elim

/-- Along any tuple of Puiseux germs at `0⁺`, membership in a QF-definable
`restrictedAnalyticDivFamily` set is eventually constant. -/
theorem eventually_mem_or_notMem_of_isQFDefinableIn_anDiv {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn restrictedAnalyticDivFamily S)
    {g : Fin n → ℝ → ℝ} (hg : ∀ i, IsPuiseuxAtZero (g i)) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∈ S) ∨
      (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∉ S) := by
  induction hS with
  | @sublevel f₁ f₂ hf₁ hf₂ =>
    have hdiff : IsPuiseuxAtZero (fun t ↦ f₁ (fun i ↦ g i t) - f₂ (fun i ↦ g i t)) :=
      (IsPuiseuxAtZero.comp_isTermFun_anDiv hf₁ hg).sub
        (IsPuiseuxAtZero.comp_isTermFun_anDiv hf₂ hg)
    rcases hdiff.eventually_sign_const with h0 | hpos | hneg
    · left
      filter_upwards [h0] with t ht
      have h0' : f₁ (fun i ↦ g i t) - f₂ (fun i ↦ g i t) = 0 := ht
      change f₁ (fun i ↦ g i t) ≤ f₂ (fun i ↦ g i t)
      linarith
    · right
      filter_upwards [hpos] with t ht
      change ¬ f₁ (fun i ↦ g i t) ≤ f₂ (fun i ↦ g i t)
      linarith
    · left
      filter_upwards [hneg] with t ht
      change f₁ (fun i ↦ g i t) ≤ f₂ (fun i ↦ g i t)
      linarith
  | empty => exact Or.inr (Eventually.of_forall fun _ ↦ Set.notMem_empty _)
  | univ => exact Or.inl (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  | compl _ ih =>
    rcases ih with h | h
    · exact Or.inr (h.mono fun _ ht ↦ not_not.mpr ht)
    · exact Or.inl h
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · exact Or.inl (h₁.mono fun _ ht ↦ Or.inl ht)
    · rcases ih₂ with h₂ | h₂
      · exact Or.inl (h₂.mono fun _ ht ↦ Or.inr ht)
      · right
        filter_upwards [h₁, h₂] with t ht₁ ht₂ hmem
        exact hmem.elim ht₁ ht₂
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁
    · rcases ih₂ with h₂ | h₂
      · left
        filter_upwards [h₁, h₂] with t ht₁ ht₂
        exact ⟨ht₁, ht₂⟩
      · exact Or.inr (h₂.mono fun _ ht hmem ↦ ht hmem.2)
    · exact Or.inr (h₁.mono fun _ ht hmem ↦ ht hmem.1)

/-- **One-dimensional o-minimality for QF-definable sets in `restrictedAnalyticDivFamily`**:
every 1D QF-definable set has finite frontier, hence is a finite union of points and open
intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDiv {S : Set ℝ}
    (hS : IsQFDefinableIn restrictedAnalyticDivFamily {x : Fin 1 → ℝ | x 0 ∈ S}) :
    S.IsFiniteUnionOfPointsAndIntervals := by
  rw [Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier]
  -- Step 1: `frontier S` is bounded above and below (test `t⁻¹` and `-t⁻¹`).
  have hpos_inf : ∃ R₁ > 0, (∀ x > R₁, x ∈ S) ∨ (∀ x > R₁, x ∉ S) := by
    have hp : ∀ i : Fin 1, IsPuiseuxAtZero (fun t : ℝ ↦ t⁻¹) :=
      fun _ ↦ isPuiseuxAtZero_id.inv
    rcases eventually_mem_or_notMem_of_isQFDefinableIn_anDiv hS hp with hin | hout
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hin
      rcases hin with ⟨δ, hδ, hmem⟩
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inl fun x hx ↦ ?_⟩
      have hx0 : 0 < x := lt_trans (inv_pos.mpr hδ) hx
      have hdist : dist x⁻¹ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hx0)]
        exact (inv_lt_comm₀ hx0 hδ).mpr hx
      have h := hmem hdist (inv_pos.mpr hx0)
      simpa [inv_inv] using h
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hout
      rcases hout with ⟨δ, hδ, hmem⟩
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inr fun x hx ↦ ?_⟩
      have hx0 : 0 < x := lt_trans (inv_pos.mpr hδ) hx
      have hdist : dist x⁻¹ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hx0)]
        exact (inv_lt_comm₀ hx0 hδ).mpr hx
      have h := hmem hdist (inv_pos.mpr hx0)
      simpa [inv_inv] using h
  have hneg_inf : ∃ R₂ > 0, (∀ x < -R₂, x ∈ S) ∨ (∀ x < -R₂, x ∉ S) := by
    have hp : ∀ i : Fin 1, IsPuiseuxAtZero (fun t : ℝ ↦ -(t⁻¹)) :=
      fun _ ↦ isPuiseuxAtZero_id.inv.neg
    rcases eventually_mem_or_notMem_of_isQFDefinableIn_anDiv hS hp with hin | hout
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hin
      rcases hin with ⟨δ, hδ, hmem⟩
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inl fun x hx ↦ ?_⟩
      have hnx0 : 0 < -x := by linarith [inv_pos.mpr hδ]
      have hdist : dist (-x)⁻¹ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hnx0)]
        exact (inv_lt_comm₀ hnx0 hδ).mpr (by linarith)
      have h := hmem hdist (inv_pos.mpr hnx0)
      simpa [inv_inv, neg_neg] using h
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hout
      rcases hout with ⟨δ, hδ, hmem⟩
      refine ⟨δ⁻¹, inv_pos.mpr hδ, Or.inr fun x hx ↦ ?_⟩
      have hnx0 : 0 < -x := by linarith [inv_pos.mpr hδ]
      have hdist : dist (-x)⁻¹ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hnx0)]
        exact (inv_lt_comm₀ hnx0 hδ).mpr (by linarith)
      have h := hmem hdist (inv_pos.mpr hnx0)
      simpa [inv_inv, neg_neg] using h
  rcases hpos_inf with ⟨R₁, hR₁, hgt⟩
  rcases hneg_inf with ⟨R₂, hR₂, hlt⟩
  let R : ℝ := max R₁ R₂
  have hfr_sub : frontier S ⊆ Set.Icc (-R) R := by
    intro x hx
    constructor
    · by_contra hlow
      push Not at hlow
      have hxR₂ : x < -R₂ := lt_of_lt_of_le hlow (neg_le_neg (le_max_right _ _))
      rcases hlt with hsub | hdisj
      · have hmem_int : x ∈ interior S :=
          mem_interior.mpr ⟨Set.Iio (-R₂), hsub, isOpen_Iio, hxR₂⟩
        exact hx.2 hmem_int
      · have hnot_cl : x ∉ closure S := by
          rw [mem_closure_iff]
          intro hcl
          obtain ⟨y, hy1, hy2⟩ := hcl (Set.Iio (-R₂)) isOpen_Iio hxR₂
          exact hdisj y hy1 hy2
        exact hnot_cl hx.1
    · by_contra hhigh
      push Not at hhigh
      have hxR₁ : R₁ < x := lt_of_le_of_lt (le_max_left _ _) hhigh
      rcases hgt with hsub | hdisj
      · have hmem_int : x ∈ interior S :=
          mem_interior.mpr ⟨Set.Ioi R₁, hsub, isOpen_Ioi, hxR₁⟩
        exact hx.2 hmem_int
      · have hnot_cl : x ∉ closure S := by
          rw [mem_closure_iff]
          intro hcl
          obtain ⟨y, hy1, hy2⟩ := hcl (Set.Ioi R₁) isOpen_Ioi hxR₁
          exact hdisj y hy1 hy2
        exact hnot_cl hx.1
  have hcomp : IsCompact (frontier S) :=
    isCompact_Icc.of_isClosed_subset isClosed_frontier hfr_sub
  -- Step 2: Every point of `frontier S` is isolated (test `x₀ + t` and `x₀ - t`).
  have hisol : ∀ x₀ : ℝ, ∃ δ > 0,
      ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ), y ≠ x₀ → y ∉ frontier S := by
    intro x₀
    have hright : ∃ δ₁ > 0, (∀ y ∈ Set.Ioo x₀ (x₀ + δ₁), y ∈ S) ∨
        (∀ y ∈ Set.Ioo x₀ (x₀ + δ₁), y ∉ S) := by
      have hp : ∀ _ : Fin 1, IsPuiseuxAtZero (fun t : ℝ ↦ x₀ + t) :=
        fun _ ↦ (isPuiseuxAtZero_const x₀).add isPuiseuxAtZero_id
      rcases eventually_mem_or_notMem_of_isQFDefinableIn_anDiv hS hp with hin | hout
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hin
        rcases hin with ⟨δ, hδ, hmem⟩
        refine ⟨δ, hδ, Or.inl fun y hy ↦ ?_⟩
        have hdist : dist (y - x₀) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
        simpa [add_sub_cancel] using hmem hdist (sub_pos.mpr hy.1)
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hout
        rcases hout with ⟨δ, hδ, hmem⟩
        refine ⟨δ, hδ, Or.inr fun y hy ↦ ?_⟩
        have hdist : dist (y - x₀) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
        simpa [add_sub_cancel] using hmem hdist (sub_pos.mpr hy.1)
    have hleft : ∃ δ₂ > 0, (∀ y ∈ Set.Ioo (x₀ - δ₂) x₀, y ∈ S) ∨
        (∀ y ∈ Set.Ioo (x₀ - δ₂) x₀, y ∉ S) := by
      have hp : ∀ _ : Fin 1, IsPuiseuxAtZero (fun t : ℝ ↦ x₀ - t) :=
        fun _ ↦ (isPuiseuxAtZero_const x₀).sub isPuiseuxAtZero_id
      rcases eventually_mem_or_notMem_of_isQFDefinableIn_anDiv hS hp with hin | hout
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hin
        rcases hin with ⟨δ, hδ, hmem⟩
        refine ⟨δ, hδ, Or.inl fun y hy ↦ ?_⟩
        have hdist : dist (x₀ - y) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.2)]; linarith [hy.1]
        simpa [sub_sub_cancel] using hmem hdist (sub_pos.mpr hy.2)
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hout
        rcases hout with ⟨δ, hδ, hmem⟩
        refine ⟨δ, hδ, Or.inr fun y hy ↦ ?_⟩
        have hdist : dist (x₀ - y) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.2)]; linarith [hy.1]
        simpa [sub_sub_cancel] using hmem hdist (sub_pos.mpr hy.2)
    rcases hright with ⟨δ₁, hδ₁, hr⟩
    rcases hleft with ⟨δ₂, hδ₂, hl⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hne hfr ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hylt | hygt
    · have hyI : y ∈ Set.Ioo (x₀ - δ₂) x₀ :=
        ⟨by linarith [hy.1, min_le_right δ₁ δ₂], hylt⟩
      rcases hl with hsub | hdisj
      · exact hfr.2 (mem_interior.mpr ⟨Set.Ioo (x₀ - δ₂) x₀, hsub, isOpen_Ioo, hyI⟩)
      · have hcl := mem_closure_iff.mp hfr.1 (Set.Ioo (x₀ - δ₂) x₀) isOpen_Ioo hyI
        obtain ⟨z, hz1, hz2⟩ := hcl
        exact hdisj z hz1 hz2
    · have hyI : y ∈ Set.Ioo x₀ (x₀ + δ₁) :=
        ⟨hygt, by linarith [hy.2, min_le_left δ₁ δ₂]⟩
      rcases hr with hsub | hdisj
      · exact hfr.2 (mem_interior.mpr ⟨Set.Ioo x₀ (x₀ + δ₁), hsub, isOpen_Ioo, hyI⟩)
      · have hcl := mem_closure_iff.mp hfr.1 (Set.Ioo x₀ (x₀ + δ₁)) isOpen_Ioo hyI
        obtain ⟨z, hz1, hz2⟩ := hcl
        exact hdisj z hz1 hz2
  -- Step 3: Compact + discrete ⇒ finite via a finite open subcover.
  choose δ hδ hdisj using hisol
  have hcov : frontier S ⊆ ⋃ x ∈ frontier S, Set.Ioo (x - δ x) (x + δ x) := fun x hx ↦
    Set.mem_biUnion hx ⟨by linarith [hδ x], by linarith [hδ x]⟩
  obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
    hcomp.elim_finite_subcover_image (fun x _ ↦ isOpen_Ioo) hcov
  refine hFfin.subset fun y hy ↦ ?_
  obtain ⟨x, hxF, hyI⟩ := Set.mem_iUnion₂.mp (hFcov hy)
  by_contra hynF
  have hne : y ≠ x := fun h ↦ hynF (h ▸ hxF)
  exact hdisj x y hyI hne hy

end Real
