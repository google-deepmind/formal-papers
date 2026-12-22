/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticQE
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# O-Minimality of `ℝ_{an, D}` and `ℝ_{an, D, inv, (·)^{1/k}}`

Proves first-order o-minimality of `realExpansion Real.anDivFamily` and
`realExpansion Real.anDivRootFamily` via right-at-zero meromorphic germs (`IsMeromorphicAtPosZero`)
and piecewise meromorphic functions on `ℝ`, and constructs the geometric o-minimal structure
`anDivOMinimalStructure`.

The right-at-zero meromorphic germ API (`IsMeromorphicAtPosZero`) is also reused downstream for
syntactic Puiseux expansions and uniform polynomial boundedness of `ℝ_{an, D, inv, (·)^{1/k}}`.

## Main declarations

* `Real.IsMeromorphicAtPosZero`: germs on `(0, δ)` represented as a quotient of real-analytic
  functions at `0`, with sign trichotomy, Laurent normal form `u^r * h u`, removable singularity,
  and closure under `restrictedAnalytic`, `restrictedDiv`, `wInvFun`, and `nthRootUnaryFun`
  after power substitution.
* `FirstOrder.Language.isOMinimal_realExpansion_anDivFamily`: first-order o-minimality of
  `realExpansion Real.anDivFamily` on `ℝ`.
* `FirstOrder.Language.isOMinimal_realExpansion_anDivRootFamily`: first-order o-minimality of
  `realExpansion Real.anDivRootFamily` on `ℝ`.
* `Real.anDivOMinimalStructure`: the geometric o-minimal structure `ℝ_{an, D, inv, (·)^{1/k}}`.
-/

public section

open Filter Topology

namespace Real

/-! ### 1. Right-at-Zero Real Meromorphic Germs -/

/-- A function `f : ℝ → ℝ` is *meromorphic at `0+`* if it agrees on a right neighborhood `(0, δ)`
with a quotient `P / Q` of functions real-analytic at `0`, with `Q ≠ 0` on `(0, δ)`. -/
@[expose] def IsMeromorphicAtPosZero (f : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ Q 0 ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Q u ≠ 0 ∧ f u = P u / Q u

lemma isMeromorphicAtPosZero_def (f : ℝ → ℝ) :
    IsMeromorphicAtPosZero f =
      (∃ P Q : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ Q 0 ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), Q u ≠ 0 ∧ f u = P u / Q u) := rfl

lemma isMeromorphicAtPosZero_iff {f : ℝ → ℝ} :
    IsMeromorphicAtPosZero f ↔
      ∃ P Q : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ Q 0 ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), Q u ≠ 0 ∧ f u = P u / Q u := Iff.rfl

private lemma eventually_nhdsGT_zero_of_nhds {p : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), p u) : ∀ᶠ u in 𝓝[>] (0 : ℝ), p u :=
  nhdsWithin_le_nhds h

private lemma exists_delta_of_eventually_nhdsGT_zero {p : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), p u) :
    ∃ δ > (0 : ℝ), ∀ {u : ℝ}, dist u 0 < δ → 0 < u → p u := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  rcases h with ⟨δ, hδ, hP⟩
  exact ⟨δ, hδ, fun hu hpos ↦ hP hu hpos⟩

/-- Every real-analytic function at `0` either vanishes on a neighborhood of `0` or equals
`u ^ k * h u` near `0` with `h` real-analytic at `0` and `h 0 ≠ 0`. -/
lemma analyticAt_zero_eq_zero_or_pow_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ u in 𝓝 (0 : ℝ), f u = 0) ∨
      ∃ (k : ℕ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 (0 : ℝ), f u = u ^ k * h u := by
  by_cases htop : analyticOrderAt f 0 = ⊤
  · exact Or.inl (analyticOrderAt_eq_top.mp htop)
  · right
    let k : ℕ := WithTop.untop (analyticOrderAt f 0) htop
    have hk : analyticOrderAt f 0 = (k : ENat) := (WithTop.coe_untop _ htop).symm
    obtain ⟨h, hh_an, hh0, hfeq⟩ := hf.analyticOrderAt_eq_natCast.mp hk
    refine ⟨k, h, hh_an, hh0, ?_⟩
    filter_upwards [hfeq] with u hu
    simpa [sub_zero, smul_eq_mul] using hu

/-- Congruence of `IsMeromorphicAtPosZero` under eventual equality in `𝓝[>] 0`. -/
lemma IsMeromorphicAtPosZero.congr {f g : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f)
    (hfg : f =ᶠ[𝓝[>] (0 : ℝ)] g) : IsMeromorphicAtPosZero g := by
  rcases hf with ⟨P, Q, hP, hQ, hPQ⟩
  refine ⟨P, Q, hP, hQ, ?_⟩
  filter_upwards [hPQ, hfg] with u ⟨hQne, hfPQ⟩ hfg_u
  exact ⟨hQne, hfg_u.symm.trans hfPQ⟩

/-- Every function real-analytic at `0` is meromorphic at `0+`. -/
lemma IsMeromorphicAtPosZero.of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    IsMeromorphicAtPosZero f :=
  ⟨f, fun _ ↦ 1, hf, analyticAt_const, Filter.Eventually.of_forall fun u ↦ ⟨one_ne_zero, by simp⟩⟩

lemma IsMeromorphicAtPosZero.const (c : ℝ) : IsMeromorphicAtPosZero (fun _ ↦ c) :=
  .of_analyticAt analyticAt_const

lemma IsMeromorphicAtPosZero.id : IsMeromorphicAtPosZero (fun u : ℝ ↦ u) :=
  .of_analyticAt analyticAt_id

lemma IsMeromorphicAtPosZero.inv_id : IsMeromorphicAtPosZero (fun u : ℝ ↦ u⁻¹) :=
  ⟨fun _ ↦ 1, fun u ↦ u, analyticAt_const, analyticAt_id,
    eventually_nhdsWithin_of_forall fun _ hu ↦ ⟨ne_of_gt hu, by simp [one_div]⟩⟩

lemma IsMeromorphicAtPosZero.add {f g : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) (hg : IsMeromorphicAtPosZero g) :
    IsMeromorphicAtPosZero (fun u ↦ f u + g u) := by
  rcases hf with ⟨P₁, Q₁, hP₁, hQ₁, h₁⟩
  rcases hg with ⟨P₂, Q₂, hP₂, hQ₂, h₂⟩
  refine ⟨fun u ↦ P₁ u * Q₂ u + P₂ u * Q₁ u, fun u ↦ Q₁ u * Q₂ u,
    (hP₁.mul hQ₂).add (hP₂.mul hQ₁), hQ₁.mul hQ₂, ?_⟩
  filter_upwards [h₁, h₂] with u ⟨hQ₁ne, hf_u⟩ ⟨hQ₂ne, hg_u⟩
  refine ⟨mul_ne_zero hQ₁ne hQ₂ne, ?_⟩
  rw [hf_u, hg_u]
  field_simp [hQ₁ne, hQ₂ne]

lemma IsMeromorphicAtPosZero.neg {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f) :
    IsMeromorphicAtPosZero (fun u ↦ -f u) := by
  rcases hf with ⟨P, Q, hP, hQ, hPQ⟩
  refine ⟨fun u ↦ -P u, Q, hP.neg, hQ, ?_⟩
  filter_upwards [hPQ] with u ⟨hQne, hfu⟩
  exact ⟨hQne, by rw [hfu, neg_div]⟩

lemma IsMeromorphicAtPosZero.sub {f g : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) (hg : IsMeromorphicAtPosZero g) :
    IsMeromorphicAtPosZero (fun u ↦ f u - g u) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma IsMeromorphicAtPosZero.mul {f g : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) (hg : IsMeromorphicAtPosZero g) :
    IsMeromorphicAtPosZero (fun u ↦ f u * g u) := by
  rcases hf with ⟨P₁, Q₁, hP₁, hQ₁, h₁⟩
  rcases hg with ⟨P₂, Q₂, hP₂, hQ₂, h₂⟩
  refine ⟨fun u ↦ P₁ u * P₂ u, fun u ↦ Q₁ u * Q₂ u, hP₁.mul hP₂, hQ₁.mul hQ₂, ?_⟩
  filter_upwards [h₁, h₂] with u ⟨hQ₁ne, hf_u⟩ ⟨hQ₂ne, hg_u⟩
  exact ⟨mul_ne_zero hQ₁ne hQ₂ne, by rw [hf_u, hg_u, div_mul_div_comm]⟩

lemma IsMeromorphicAtPosZero.pow {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f) :
    ∀ n : ℕ, IsMeromorphicAtPosZero (fun u ↦ (f u) ^ n)
  | 0 => by simpa using IsMeromorphicAtPosZero.const 1
  | n + 1 => by simpa [pow_succ] using (hf.pow n).mul hf

/-- **Laurent Normal Form at `0+`**: every function meromorphic at `0+` is either eventually zero
on `(0, δ)` or agrees on `(0, δ)` with `u ^ r * h u` for some `r : ℤ` and real-analytic `h` at `0`
with `h 0 ≠ 0`. -/
lemma IsMeromorphicAtPosZero.exists_zpow_mul_analyticAt {f : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) :
    (∀ᶠ u in 𝓝[>] (0 : ℝ), f u = 0) ∨
      ∃ (r : ℤ) (h : ℝ → ℝ), AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), f u = u ^ r * h u := by
  rcases hf with ⟨P, Q, hP, hQ, hPQ⟩
  rcases analyticAt_zero_eq_zero_or_pow_mul hP with hP0 | ⟨p, P₁, hP₁, hP₁0, hPeq⟩
  · left
    filter_upwards [hPQ, eventually_nhdsGT_zero_of_nhds hP0] with u ⟨_, hfu⟩ hPu
    rw [hfu, hPu, zero_div]
  · rcases analyticAt_zero_eq_zero_or_pow_mul hQ with hQ0 | ⟨q, Q₁, hQ₁, hQ₁0, hQeq⟩
    · exfalso
      have hcontra : ∀ᶠ u in 𝓝[>] (0 : ℝ), False := by
        filter_upwards [hPQ, eventually_nhdsGT_zero_of_nhds hQ0] with u ⟨hQne, _⟩ hQu
        exact hQne hQu
      exact hcontra.exists.choose_spec
    · right
      refine ⟨(p : ℤ) - (q : ℤ), fun u ↦ P₁ u / Q₁ u, hP₁.div hQ₁ hQ₁0,
        div_ne_zero hP₁0 hQ₁0, ?_⟩
      filter_upwards [hPQ, eventually_nhdsGT_zero_of_nhds hPeq,
        eventually_nhdsGT_zero_of_nhds hQeq,
        eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ hu]
        with u ⟨_, hfu⟩ hPu hQu hu_pos
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      rw [hfu, hPu, hQu, zpow_sub₀ hu_ne, zpow_natCast, zpow_natCast]
      ring

/-- **Sign Trichotomy at `0+`**: every function meromorphic at `0+` is eventually identically `0`,
eventually strictly positive, or eventually strictly negative on `(0, δ)`. -/
lemma IsMeromorphicAtPosZero.sign_trichotomy {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f) :
    (∀ᶠ u in 𝓝[>] (0 : ℝ), f u = 0) ∨
    (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < f u) ∨
    (∀ᶠ u in 𝓝[>] (0 : ℝ), f u < 0) := by
  rcases hf.exists_zpow_mul_analyticAt with h0 | ⟨r, h, hh_an, hh0, hfeq⟩
  · exact Or.inl h0
  · rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · right; right
      have hlt : ∀ᶠ u in 𝓝[>] (0 : ℝ), h u < 0 :=
        eventually_nhdsGT_zero_of_nhds (hh_an.continuousAt.eventually (Iio_mem_nhds hneg))
      filter_upwards [hfeq, hlt,
        eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ hu] with u hfu hhu hu_pos
      rw [hfu]
      exact mul_neg_of_pos_of_neg (zpow_pos hu_pos r) hhu
    · right; left
      have hgt : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < h u :=
        eventually_nhdsGT_zero_of_nhds (hh_an.continuousAt.eventually (Ioi_mem_nhds hpos))
      filter_upwards [hfeq, hgt,
        eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ hu] with u hfu hhu hu_pos
      rw [hfu]
      exact mul_pos (zpow_pos hu_pos r) hhu

/-- Division of meromorphic germs at `0+` when the denominator is eventually nonzero. -/
lemma IsMeromorphicAtPosZero.div {f g : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) (hg : IsMeromorphicAtPosZero g)
    (hgne : ∀ᶠ u in 𝓝[>] (0 : ℝ), g u ≠ 0) :
    IsMeromorphicAtPosZero (fun u ↦ f u / g u) := by
  rcases hf with ⟨P₁, Q₁, hP₁, hQ₁, h₁⟩
  rcases hg with ⟨P₂, Q₂, hP₂, hQ₂, h₂⟩
  refine ⟨fun u ↦ P₁ u * Q₂ u, fun u ↦ Q₁ u * P₂ u, hP₁.mul hQ₂, hQ₁.mul hP₂, ?_⟩
  filter_upwards [h₁, h₂, hgne] with u ⟨hQ₁ne, hf_u⟩ ⟨hQ₂ne, hg_u⟩ hgne_u
  have hP₂ne : P₂ u ≠ 0 := by
    intro h0; apply hgne_u; rw [hg_u, h0, zero_div]
  refine ⟨mul_ne_zero hQ₁ne hP₂ne, ?_⟩
  rw [hf_u, hg_u]
  field_simp [hQ₁ne, hQ₂ne, hP₂ne]

/-- **Removable Singularity at `0+`**: a meromorphic germ at `0+` that is eventually bounded by `M`
agrees on `(0, δ)` with a function real-analytic at `0` whose value at `0` has `|h 0| ≤ M`. -/
lemma IsMeromorphicAtPosZero.exists_analyticAt_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hf : IsMeromorphicAtPosZero f) (hM : 0 ≤ M)
    (hbdd : ∀ᶠ u in 𝓝[>] (0 : ℝ), |f u| ≤ M) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ |h 0| ≤ M ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), f u = h u := by
  rcases hf.exists_zpow_mul_analyticAt with h0 | ⟨r, h, hh_an, hh0, hfeq⟩
  · exact ⟨fun _ ↦ 0, analyticAt_const, by simpa using hM, h0⟩
  · have hr_nonneg : 0 ≤ r := by
      by_contra hlt
      push Not at hlt
      let k : ℕ := (-r).toNat
      have hk_pos : 0 < k := by omega
      have hkr : r = -(k : ℤ) := by omega
      have habs_pos : 0 < |h 0| := abs_pos.mpr hh0
      have hhalf : ∀ᶠ u in 𝓝[>] (0 : ℝ), |h 0| / 2 < |h u| :=
        eventually_nhdsGT_zero_of_nhds
          (hh_an.continuousAt.abs.eventually (Ioi_mem_nhds (half_lt_self habs_pos)))
      let δ : ℝ := min 1 ((|h 0| / (2 * (M + 1))) / 2)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
          u < δ ∧ 0 < u ∧ |f u| ≤ M ∧ f u = u ^ r * h u ∧ |h 0| / 2 < |h u| :=
        (eventually_nhdsGT_zero_of_nhds (Iio_mem_nhds hδ_pos)).and
          ((eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ hu).and
            (hbdd.and (hfeq.and hhalf)))
      obtain ⟨u, huδ, hupos, hfbdd, hfu, hhu⟩ := hev.exists
      have hu1 : u < 1 := lt_of_lt_of_le huδ (min_le_left _ _)
      have hpow_le : u ^ k ≤ u := by
        simpa using pow_le_pow_of_le_one hupos.le hu1.le hk_pos
      have hfabs : |f u| = |h u| / u ^ k := by
        rw [hfu, abs_mul, hkr, zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_of_pos hupos]
        ring
      have h1 : |h u| ≤ M * u ^ k := by
        rw [hfabs, div_le_iff₀ (pow_pos hupos k)] at hfbdd
        exact hfbdd
      have h2 : M * u ^ k ≤ (M + 1) * u := by
        have hMu : M * u ^ k ≤ M * u := mul_le_mul_of_nonneg_left hpow_le hM
        linarith
      have h3 : (M + 1) * u < |h 0| / 2 := by
        have hu2 : u < (|h 0| / (2 * (M + 1))) / 2 := lt_of_lt_of_le huδ (min_le_right _ _)
        have hM1 : (0 : ℝ) < M + 1 := by linarith
        have hmul : (M + 1) * u < (M + 1) * ((|h 0| / (2 * (M + 1))) / 2) :=
          mul_lt_mul_of_pos_left hu2 hM1
        have hsimp : (M + 1) * ((|h 0| / (2 * (M + 1))) / 2) = |h 0| / 4 := by
          field_simp [hM1.ne']; ring
        linarith
      linarith
    let m : ℕ := r.toNat
    have hm : (m : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    let g : ℝ → ℝ := fun u ↦ u ^ m * h u
    have hg_an : AnalyticAt ℝ g 0 := (analyticAt_id.pow m).mul hh_an
    have hg_eq : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u = g u := by
      filter_upwards [hfeq] with u hfu
      dsimp only [g]
      rw [hfu, ← hm, zpow_natCast]
    have hg_bdd : |g 0| ≤ M := by
      have htend : Tendsto (fun u ↦ |g u|) (𝓝[>] (0 : ℝ)) (𝓝 |g 0|) :=
        hg_an.continuousAt.abs.continuousWithinAt
      refine le_of_tendsto htend ?_
      filter_upwards [hbdd, hg_eq] with u hbu hgu
      rwa [← hgu]
    exact ⟨g, hg_an, hg_bdd, hg_eq⟩

/-- Precomposition of a meromorphic germ at `0+` with `u ↦ u ^ d` (`d ≥ 1`) remains meromorphic
at `0+`. -/
lemma IsMeromorphicAtPosZero.comp_pow {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f)
    {d : ℕ} (hd : 1 ≤ d) :
    IsMeromorphicAtPosZero (fun u ↦ f (u ^ d)) := by
  rcases hf with ⟨P, Q, hP, hQ, hPQ⟩
  have htend : Tendsto (fun u : ℝ ↦ u ^ d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hu ↦ pow_pos hu d)
    have hcont : Continuous (fun u : ℝ ↦ u ^ d) := continuous_pow d
    simpa [zero_pow (by omega : d ≠ 0)] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hP' : AnalyticAt ℝ (fun u : ℝ ↦ P (u ^ d)) 0 :=
    hP.comp_of_eq (analyticAt_id.pow d) (zero_pow (by omega : d ≠ 0))
  have hQ' : AnalyticAt ℝ (fun u : ℝ ↦ Q (u ^ d)) 0 :=
    hQ.comp_of_eq (analyticAt_id.pow d) (zero_pow (by omega : d ≠ 0))
  exact ⟨fun u ↦ P (u ^ d), fun u ↦ Q (u ^ d), hP', hQ', htend.eventually hPQ⟩

/-- Composition of a restricted analytic function on `unitCube k` with `k` meromorphic germs at
`0+` is meromorphic at `0+`. -/
lemma IsMeromorphicAtPosZero.comp_restrictedAnalytic {k : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (Real.unitCube k))
    {g : Fin k → ℝ → ℝ} (hg : ∀ j, IsMeromorphicAtPosZero (g j)) :
    IsMeromorphicAtPosZero (fun u ↦ (Real.unitCube k).indicator h (fun j ↦ g j u)) := by
  by_cases hall : ∀ j : Fin k, ∀ᶠ u in 𝓝[>] (0 : ℝ), |g j u| ≤ 1
  · choose G hG_an hG0 hGeq using fun j ↦
      (hg j).exists_analyticAt_of_bounded zero_le_one (hall j)
    have hG0_cube : (fun j ↦ G j 0) ∈ Real.unitCube k :=
      Real.mem_unitCube_iff.mpr fun j ↦ abs_le.mp (hG0 j)
    have hcomp_an : AnalyticAt ℝ (fun u ↦ h (fun j ↦ G j u)) 0 :=
      (hh _ hG0_cube).comp (analyticAt_pi_iff.mpr hG_an)
    refine (IsMeromorphicAtPosZero.of_analyticAt hcomp_an).congr ?_
    have hall' : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j : Fin k, |g j u| ≤ 1 ∧ g j u = G j u :=
      Filter.eventually_all.mpr fun j ↦ (hall j).and (hGeq j)
    filter_upwards [hall'] with u hu
    have hmem : (fun j ↦ g j u) ∈ Real.unitCube k :=
      Real.mem_unitCube_iff.mpr fun j ↦ abs_le.mp (hu j).1
    have hfun : (fun j ↦ g j u) = (fun j ↦ G j u) := funext fun j ↦ (hu j).2
    rw [Set.indicator_of_mem hmem, hfun]
  · push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    have hdiff : IsMeromorphicAtPosZero (fun u ↦ (g j₀ u) ^ 2 - 1) :=
      ((hg j₀).pow 2).sub (IsMeromorphicAtPosZero.const 1)
    have hgt1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 < |g j₀ u| := by
      rcases hdiff.sign_trichotomy with h0 | hpos | hneg
      · exfalso; apply hj₀
        filter_upwards [h0] with u hu
        have hsq : (g j₀ u) ^ 2 ≤ 1 := by linarith
        simpa using hsq
      · filter_upwards [hpos] with u hu
        have hsq : 1 < (g j₀ u) ^ 2 := by linarith
        simpa using hsq
      · exfalso; apply hj₀
        filter_upwards [hneg] with u hu
        have hsq : (g j₀ u) ^ 2 ≤ 1 := by linarith
        simpa using hsq
    refine (IsMeromorphicAtPosZero.const 0).congr ?_
    filter_upwards [hgt1] with u hu
    have hnot : (fun j ↦ g j u) ∉ Real.unitCube k := fun hmem ↦ by
      have habs : |g j₀ u| ≤ 1 := abs_le.mpr ((Real.mem_unitCube_iff.mp hmem) j₀)
      linarith
    exact (Set.indicator_of_notMem hnot h).symm

/-- Composition of `Real.wResDivFun` with two meromorphic germs at `0+` is meromorphic at
`0+`. -/
lemma IsMeromorphicAtPosZero.comp_restrictedDiv {f g : ℝ → ℝ}
    (hf : IsMeromorphicAtPosZero f) (hg : IsMeromorphicAtPosZero g) :
    IsMeromorphicAtPosZero (fun u ↦ Real.wResDivFun ![f u, g u]) := by
  rcases hg.sign_trichotomy with hg0 | hgpos | hgneg
  · refine (IsMeromorphicAtPosZero.const 0).congr ?_
    filter_upwards [hg0] with u hu
    symm; exact Real.wResDivFun_of_not (x := ![f u, g u]) fun h ↦ h.2 hu
  · have hdiff : IsMeromorphicAtPosZero (fun u ↦ (g u) ^ 2 - (f u) ^ 2) :=
      (hg.pow 2).sub (hf.pow 2)
    rcases hdiff.sign_trichotomy with hd0 | hdpos | hdneg
    · refine (hf.div hg (hgpos.mono fun _ h ↦ ne_of_gt h)).congr ?_
      filter_upwards [hgpos, hd0] with u hgu hdu
      have hle : |f u| ≤ |g u| := sq_le_sq.mp (by linarith)
      exact (Real.restrictedDivFun_of_le_ne (x := ![f u, g u]) hle (ne_of_gt hgu)).symm
    · refine (hf.div hg (hgpos.mono fun _ h ↦ ne_of_gt h)).congr ?_
      filter_upwards [hgpos, hdpos] with u hgu hdu
      have hle : |f u| ≤ |g u| := sq_le_sq.mp (by linarith)
      exact (Real.restrictedDivFun_of_le_ne (x := ![f u, g u]) hle (ne_of_gt hgu)).symm
    · refine (IsMeromorphicAtPosZero.const 0).congr ?_
      filter_upwards [hdneg] with u hdu
      have hgt : |g u| < |f u| := sq_lt_sq.mp (by linarith)
      exact (Real.wResDivFun_of_not (x := ![f u, g u]) fun h ↦ not_lt.mpr h.1 hgt).symm
  · have hdiff : IsMeromorphicAtPosZero (fun u ↦ (g u) ^ 2 - (f u) ^ 2) :=
      (hg.pow 2).sub (hf.pow 2)
    rcases hdiff.sign_trichotomy with hd0 | hdpos | hdneg
    · refine (hf.div hg (hgneg.mono fun _ h ↦ ne_of_lt h)).congr ?_
      filter_upwards [hgneg, hd0] with u hgu hdu
      have hle : |f u| ≤ |g u| := sq_le_sq.mp (by linarith)
      exact (Real.restrictedDivFun_of_le_ne (x := ![f u, g u]) hle (ne_of_lt hgu)).symm
    · refine (hf.div hg (hgneg.mono fun _ h ↦ ne_of_lt h)).congr ?_
      filter_upwards [hgneg, hdpos] with u hgu hdu
      have hle : |f u| ≤ |g u| := sq_le_sq.mp (by linarith)
      exact (Real.restrictedDivFun_of_le_ne (x := ![f u, g u]) hle (ne_of_lt hgu)).symm
    · refine (IsMeromorphicAtPosZero.const 0).congr ?_
      filter_upwards [hdneg] with u hdu
      have hgt : |g u| < |f u| := sq_lt_sq.mp (by linarith)
      exact (Real.wResDivFun_of_not (x := ![f u, g u]) fun h ↦ not_lt.mpr h.1 hgt).symm

/-- Composition of `Real.wInvFun` with a meromorphic germ at `0+` is meromorphic at `0+`. -/
lemma IsMeromorphicAtPosZero.comp_invUnary {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f) :
    IsMeromorphicAtPosZero (fun u ↦ Real.wInvFun ![f u]) := by
  rcases hf.sign_trichotomy with h0 | hpos | hneg
  · refine (IsMeromorphicAtPosZero.const 0).congr ?_
    filter_upwards [h0] with u hu
    exact (Real.invUnaryFun_of_zero (x := ![f u]) hu).symm
  · refine ((IsMeromorphicAtPosZero.const 1).div hf (hpos.mono fun _ h ↦ ne_of_gt h)).congr ?_
    filter_upwards [hpos] with u hu
    rw [Real.invUnaryFun_of_ne_zero (x := ![f u]) (ne_of_gt hu), one_div]; rfl
  · refine ((IsMeromorphicAtPosZero.const 1).div hf (hneg.mono fun _ h ↦ ne_of_lt h)).congr ?_
    filter_upwards [hneg] with u hu
    rw [Real.invUnaryFun_of_ne_zero (x := ![f u]) (ne_of_lt hu), one_div]; rfl

/-- Composition of `Real.nthRootUnaryFun d` (`d ≥ 1`) with `u ↦ f (u ^ d)` for a meromorphic germ
`f` at `0+` is meromorphic at `0+`. -/
lemma IsMeromorphicAtPosZero.comp_nthRoot_pow {f : ℝ → ℝ} (hf : IsMeromorphicAtPosZero f)
    {d : ℕ} (hd : 1 ≤ d) :
    IsMeromorphicAtPosZero (fun u ↦ Real.nthRootUnaryFun d ![f (u ^ d)]) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : d ≠ 0 := by omega
  have htend : Tendsto (fun u : ℝ ↦ u ^ d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hu ↦ pow_pos hu d)
    have hcont : Continuous (fun u : ℝ ↦ u ^ d) := continuous_pow d
    simpa [zero_pow hd_ne] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rcases hf.sign_trichotomy with h0 | hpos | hneg
  · refine (IsMeromorphicAtPosZero.const 0).congr ?_
    filter_upwards [htend.eventually h0] with u hu
    exact (Real.nthRootUnaryFun_of_nonpos d (x := ![f (u ^ d)]) (le_of_eq hu)).symm
  · rcases hf.exists_zpow_mul_analyticAt with h0 | ⟨r, h, hh_an, hh0, hfeq⟩
    · refine (IsMeromorphicAtPosZero.const 0).congr ?_
      filter_upwards [htend.eventually h0] with u hu
      exact (Real.nthRootUnaryFun_of_nonpos d (x := ![f (u ^ d)]) (le_of_eq hu)).symm
    · have hh0_pos : 0 < h 0 := by
        by_contra hle
        push Not at hle
        have hlt : h 0 < 0 := lt_of_le_of_ne hle hh0
        have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < f v ∧ f v = v ^ r * h v ∧ h v < 0 ∧ 0 < v :=
          hpos.and (hfeq.and ((eventually_nhdsGT_zero_of_nhds
            (hh_an.continuousAt.eventually (Iio_mem_nhds hlt))).and
            (eventually_nhdsWithin_of_forall fun _ (hv : (0 : ℝ) < _) ↦ hv)))
        obtain ⟨v, hfpos, hfv, hhv, hvpos⟩ := hev.exists
        have hnegv : v ^ r * h v < 0 := mul_neg_of_pos_of_neg (zpow_pos hvpos r) hhv
        linarith
      let g : ℝ → ℝ := fun u ↦ Real.exp (((d : ℝ)⁻¹) * Real.log (h (u ^ d)))
      have hhpow_an : AnalyticAt ℝ (fun u : ℝ ↦ h (u ^ d)) 0 :=
        hh_an.comp_of_eq (analyticAt_id.pow d) (zero_pow hd_ne)
      have hhpow0 : 0 < h ((0 : ℝ) ^ d) := by simpa [zero_pow hd_ne] using hh0_pos
      have hg_an : AnalyticAt ℝ g 0 :=
        (analyticAt_const.mul (hhpow_an.log hhpow0)).rexp'
      have hpow_mero : IsMeromorphicAtPosZero (fun u : ℝ ↦ u ^ r) := by
        by_cases hr : 0 ≤ r
        · refine (IsMeromorphicAtPosZero.of_analyticAt
            (f := fun u : ℝ ↦ u ^ r.toNat) (analyticAt_id.pow r.toNat)).congr ?_
          exact Filter.Eventually.of_forall fun u ↦ by
            change u ^ r.toNat = u ^ r
            rw [← zpow_natCast, Int.toNat_of_nonneg hr]
        · let n : ℕ := (-r).toNat
          have hr' : r = -(n : ℤ) := by dsimp only [n]; omega
          refine ⟨fun _ ↦ 1, fun u ↦ u ^ n, analyticAt_const,
            analyticAt_id.pow n,
            eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_⟩
          refine ⟨pow_ne_zero _ (ne_of_gt hu), ?_⟩
          change u ^ r = 1 / u ^ n
          rw [hr', zpow_neg, zpow_natCast, one_div]
      refine (hpow_mero.mul (IsMeromorphicAtPosZero.of_analyticAt hg_an)).congr ?_
      have hhd_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < h (u ^ d) :=
        eventually_nhdsGT_zero_of_nhds
          (hhpow_an.continuousAt.eventually (Ioi_mem_nhds hhpow0))
      filter_upwards [htend.eventually hpos, htend.eventually hfeq, hhd_pos,
        eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ hu]
        with u hfu_pos hfu_eq hhu_pos hu_pos
      rw [Real.nthRootUnaryFun_of_pos d (x := ![f (u ^ d)]) hfu_pos]
      change u ^ r * g u = (f (u ^ d)) ^ ((d : ℝ)⁻¹)
      rw [hfu_eq]
      have h1 : ((u ^ d) ^ r * h (u ^ d)) ^ ((d : ℝ)⁻¹) =
          ((u ^ d) ^ r) ^ ((d : ℝ)⁻¹) * (h (u ^ d)) ^ ((d : ℝ)⁻¹) :=
        Real.mul_rpow (zpow_nonneg (pow_nonneg hu_pos.le d) r) hhu_pos.le
      have h2 : ((u ^ d) ^ r) ^ ((d : ℝ)⁻¹) = u ^ r := by
        rw [← zpow_natCast u d, ← zpow_mul, ← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_mul hu_pos.le]
        congr 1
        push_cast
        field_simp [hd_pos.ne']
      have h3 : (h (u ^ d)) ^ ((d : ℝ)⁻¹) = g u := by
        dsimp only [g]
        rw [Real.rpow_def_of_pos hhu_pos, mul_comm]
      rw [h1, h2, h3]
  · refine (IsMeromorphicAtPosZero.const 0).congr ?_
    filter_upwards [htend.eventually hneg] with u hu
    exact (Real.nthRootUnaryFun_of_nonpos d (x := ![f (u ^ d)]) hu.le).symm

/-! ### 2. Piecewise Meromorphic Functions on `ℝ` -/

/-- A function `f : ℝ → ℝ` is *piecewise meromorphic* if outside a finite singular set `S` it is
real-analytic, and at every point `a ∈ S` (from left and right) and at `±∞` it is meromorphic. -/
private def IsPiecewiseMeromorphic (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℝ,
    (∀ t : ℝ, t ∉ S → AnalyticAt ℝ f t) ∧
    (∀ a ∈ S, IsMeromorphicAtPosZero (fun u ↦ f (a + u)) ∧
              IsMeromorphicAtPosZero (fun u ↦ f (a - u))) ∧
    IsMeromorphicAtPosZero (fun u ↦ f u⁻¹) ∧
    IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹))

private lemma isPiecewiseMeromorphic_enlarge {f : ℝ → ℝ} {S S' : Finset ℝ}
    (hsub : S ⊆ S')
    (han : ∀ t : ℝ, t ∉ S → AnalyticAt ℝ f t)
    (hS : ∀ a ∈ S, IsMeromorphicAtPosZero (fun u ↦ f (a + u)) ∧
                   IsMeromorphicAtPosZero (fun u ↦ f (a - u)))
    (hinfP : IsMeromorphicAtPosZero (fun u ↦ f u⁻¹))
    (hinfN : IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹))) :
    (∀ t : ℝ, t ∉ S' → AnalyticAt ℝ f t) ∧
    (∀ a ∈ S', IsMeromorphicAtPosZero (fun u ↦ f (a + u)) ∧
               IsMeromorphicAtPosZero (fun u ↦ f (a - u))) ∧
    IsMeromorphicAtPosZero (fun u ↦ f u⁻¹) ∧
    IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹)) := by
  refine ⟨fun t ht ↦ han t (fun h ↦ ht (hsub h)), fun a ha ↦ ?_, hinfP, hinfN⟩
  by_cases haS : a ∈ S
  · exact hS a haS
  · have hfa : AnalyticAt ℝ f a := han a haS
    refine ⟨IsMeromorphicAtPosZero.of_analyticAt
        (hfa.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)),
      IsMeromorphicAtPosZero.of_analyticAt
        (hfa.comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp))⟩

private lemma isPiecewiseMeromorphic_const (c : ℝ) : IsPiecewiseMeromorphic (fun _ ↦ c) :=
  ⟨∅, fun _ _ ↦ analyticAt_const, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    .const c, .const c⟩

private lemma isPiecewiseMeromorphic_id : IsPiecewiseMeromorphic (fun t : ℝ ↦ t) :=
  ⟨∅, fun _ _ ↦ analyticAt_id, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    .inv_id, .neg .inv_id⟩

private lemma isPiecewiseMeromorphic_add {f g : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) (hg : IsPiecewiseMeromorphic g) :
    IsPiecewiseMeromorphic (fun t ↦ f t + g t) := by
  classical
  rcases hf with ⟨Sf, hfan, hfS, hfP, hfN⟩
  rcases hg with ⟨Sg, hgan, hgS, hgP, hgN⟩
  let S := Sf ∪ Sg
  obtain ⟨hfan', hfS', _, _⟩ := isPiecewiseMeromorphic_enlarge Finset.subset_union_left
    hfan hfS hfP hfN
  obtain ⟨hgan', hgS', _, _⟩ := isPiecewiseMeromorphic_enlarge Finset.subset_union_right
    hgan hgS hgP hgN
  exact ⟨S, fun t ht ↦ (hfan' t ht).add (hgan' t ht),
    fun a ha ↦ ⟨(hfS' a ha).1.add (hgS' a ha).1, (hfS' a ha).2.add (hgS' a ha).2⟩,
    hfP.add hgP, hfN.add hgN⟩

private lemma isPiecewiseMeromorphic_neg {f : ℝ → ℝ} (hf : IsPiecewiseMeromorphic f) :
    IsPiecewiseMeromorphic (fun t ↦ -f t) := by
  rcases hf with ⟨Sf, hfan, hfS, hfP, hfN⟩
  exact ⟨Sf, fun t ht ↦ (hfan t ht).neg,
    fun a ha ↦ ⟨(hfS a ha).1.neg, (hfS a ha).2.neg⟩, hfP.neg, hfN.neg⟩

private lemma isPiecewiseMeromorphic_sub {f g : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) (hg : IsPiecewiseMeromorphic g) :
    IsPiecewiseMeromorphic (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using isPiecewiseMeromorphic_add hf (isPiecewiseMeromorphic_neg hg)

private lemma isPiecewiseMeromorphic_mul {f g : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) (hg : IsPiecewiseMeromorphic g) :
    IsPiecewiseMeromorphic (fun t ↦ f t * g t) := by
  classical
  rcases hf with ⟨Sf, hfan, hfS, hfP, hfN⟩
  rcases hg with ⟨Sg, hgan, hgS, hgP, hgN⟩
  let S := Sf ∪ Sg
  obtain ⟨hfan', hfS', _, _⟩ := isPiecewiseMeromorphic_enlarge Finset.subset_union_left
    hfan hfS hfP hfN
  obtain ⟨hgan', hgS', _, _⟩ := isPiecewiseMeromorphic_enlarge Finset.subset_union_right
    hgan hgS hgP hgN
  exact ⟨S, fun t ht ↦ (hfan' t ht).mul (hgan' t ht),
    fun a ha ↦ ⟨(hfS' a ha).1.mul (hgS' a ha).1, (hfS' a ha).2.mul (hgS' a ha).2⟩,
    hfP.mul hgP, hfN.mul hgN⟩

private lemma isPiecewiseMeromorphic_pow {f : ℝ → ℝ} (hf : IsPiecewiseMeromorphic f) :
    ∀ n : ℕ, IsPiecewiseMeromorphic (fun t ↦ (f t) ^ n)
  | 0 => by simpa using isPiecewiseMeromorphic_const 1
  | n + 1 => by
    simpa [pow_succ] using isPiecewiseMeromorphic_mul (isPiecewiseMeromorphic_pow hf n) hf

/-- Helper: on a compact interval `[c, d] ⊆ U` where `U` is preconnected and `f` is analytic on
`U`, either `f ≡ 0` on `U` or `{t ∈ [c, d] | f t = 0}` is finite. -/
private lemma finite_zeros_on_Icc_of_analyticOnNhd {U : Set ℝ} {f : ℝ → ℝ} {c d : ℝ}
    (hU_conn : IsPreconnected U) (hIcc_sub : Set.Icc c d ⊆ U)
    (hf : AnalyticOnNhd ℝ f U) (hnot0 : ¬ Set.EqOn f 0 U) :
    ({t ∈ Set.Icc c d | f t = 0}).Finite := by
  let Z : Set ℝ := {t ∈ Set.Icc c d | f t = 0}
  have hZ_closed : IsClosed Z :=
    (hf.continuousOn.mono hIcc_sub).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
  have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ ht ↦ ht.1
  have hZ_iso : ∀ t ∈ Z, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ∩ Z = {t} := by
    intro t ht
    have hft : AnalyticAt ℝ f t := hf t (hIcc_sub ht.1)
    rcases hft.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exact (hnot0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn
        (hIcc_sub ht.1) hzero)).elim
    · rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨V, hVsub, hVopen, htV⟩ := mem_nhds_iff.mp hne
      refine ⟨V, hVopen, htV, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxV, hxZ⟩
        by_contra hne_xt
        exact hVsub hxV hne_xt hxZ.2
      · rintro rfl; exact ⟨htV, ht⟩
  choose V hVopen htV hVinter using hZ_iso
  have hcov : Z ⊆ ⋃ t : Z, V t.val t.property := fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htV t ht⟩
  obtain ⟨F, hF⟩ := hZ_comp.elim_finite_subcover (fun t : Z ↦ V t.val t.property)
    (fun t ↦ hVopen t.val t.property) hcov
  have hZ_sub : Z ⊆ (Subtype.val '' (F : Set Z)) := by
    intro x hx
    have hxU := hF hx
    simp only [Set.mem_iUnion] at hxU
    rcases hxU with ⟨t, htF, hxV⟩
    have hxt : x ∈ V t.val t.property ∩ Z := ⟨hxV, hx⟩
    rw [hVinter t.val t.property] at hxt
    exact ⟨t, htF, hxt.symm⟩
  exact (F.finite_toSet.image Subtype.val).subset hZ_sub

/-- Every open ray or open interval `I` on which `f` is analytic and meromorphic at the endpoints
has either `f ≡ 0` on `I` or finitely many zeros in `I`. -/
private lemma finite_zeros_on_Ioo_of_meromorphic {f : ℝ → ℝ} {a b : ℝ}
    (han : AnalyticOnNhd ℝ f (Set.Ioo a b))
    (ha : IsMeromorphicAtPosZero (fun u ↦ f (a + u)))
    (hb : IsMeromorphicAtPosZero (fun u ↦ f (b - u))) :
    Set.EqOn f 0 (Set.Ioo a b) ∨ ({t ∈ Set.Ioo a b | f t = 0}).Finite := by
  by_cases hab : b ≤ a
  · right; have hem : Set.Ioo a b = ∅ := Set.Ioo_eq_empty (not_lt.mpr hab)
    simp [hem]
  push Not at hab
  by_cases h0 : Set.EqOn f 0 (Set.Ioo a b)
  · exact Or.inl h0
  right
  have ha_ne : ∀ᶠ u in 𝓝[>] (0 : ℝ), f (a + u) ≠ 0 := by
    rcases ha.sign_trichotomy with ha0 | hapos | haneg
    · exfalso; apply h0
      obtain ⟨δ, hδ, hδ_eq⟩ := exists_delta_of_eventually_nhdsGT_zero ha0
      let c : ℝ := a + min (δ / 2) ((b - a) / 2)
      have hc_mem : c ∈ Set.Ioo a b := by
        dsimp only [c]; constructor
        · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
          linarith
        · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
          linarith
      have hcev : f =ᶠ[𝓝 c] 0 := by
        let ε : ℝ := min (min (δ / 2) ((b - a) / 2) / 2) (δ / 4)
        have hε : 0 < ε := lt_min (half_pos (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))))
          (by positivity)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds c hε) fun t ht ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have hta_pos : 0 < t - a := by
          have : ε ≤ min (δ / 2) ((b - a) / 2) / 2 := min_le_left _ _
          dsimp only [c] at ht; linarith
        have hta_lt : t - a < δ := by
          have h1 : ε ≤ δ / 4 := min_le_right _ _
          have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
          dsimp only [c] at ht; linarith
        have hmem : dist (t - a) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hta_pos]; exact hta_lt
        simpa [add_sub_cancel] using hδ_eq hmem hta_pos
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hc_mem hcev
    · exact hapos.mono fun _ h ↦ ne_of_gt h
    · exact haneg.mono fun _ h ↦ ne_of_lt h
  have hb_ne : ∀ᶠ u in 𝓝[>] (0 : ℝ), f (b - u) ≠ 0 := by
    rcases hb.sign_trichotomy with hb0 | hbpos | hbneg
    · exfalso; apply h0
      obtain ⟨δ, hδ, hδ_eq⟩ := exists_delta_of_eventually_nhdsGT_zero hb0
      let c : ℝ := b - min (δ / 2) ((b - a) / 2)
      have hc_mem : c ∈ Set.Ioo a b := by
        dsimp only [c]; constructor
        · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
          linarith
        · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
          linarith
      have hcev : f =ᶠ[𝓝 c] 0 := by
        let ε : ℝ := min (min (δ / 2) ((b - a) / 2) / 2) (δ / 4)
        have hε : 0 < ε := lt_min (half_pos (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))))
          (by positivity)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds c hε) fun t ht ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have hbt_pos : 0 < b - t := by
          have : ε ≤ min (δ / 2) ((b - a) / 2) / 2 := min_le_left _ _
          dsimp only [c] at ht; linarith
        have hbt_lt : b - t < δ := by
          have h1 : ε ≤ δ / 4 := min_le_right _ _
          have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
          dsimp only [c] at ht; linarith
        have hmem : dist (b - t) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hbt_pos]; exact hbt_lt
        simpa [sub_sub_cancel] using hδ_eq hmem hbt_pos
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hc_mem hcev
    · exact hbpos.mono fun _ h ↦ ne_of_gt h
    · exact hbneg.mono fun _ h ↦ ne_of_lt h
  obtain ⟨δ₁, hδ₁, hδ₁_ne⟩ := exists_delta_of_eventually_nhdsGT_zero ha_ne
  obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := exists_delta_of_eventually_nhdsGT_zero hb_ne
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((b - a) / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by linarith)
  have hIcc_sub : Set.Icc (a + δ) (b - δ) ⊆ Set.Ioo a b := fun t ht ↦ ⟨by linarith [ht.1],
    by linarith [ht.2]⟩
  have hsub : {t ∈ Set.Ioo a b | f t = 0} ⊆ {t ∈ Set.Icc (a + δ) (b - δ) | f t = 0} := by
    intro t ⟨⟨hat, htb⟩, hft⟩
    refine ⟨⟨?_, ?_⟩, hft⟩
    · by_contra hlt
      push Not at hlt
      have hta_pos : 0 < t - a := sub_pos.mpr hat
      have hta_lt : t - a < δ₁ := by
        have : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hdist : dist (t - a) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hta_pos]; exact hta_lt
      exact hδ₁_ne hdist hta_pos (by simpa [add_sub_cancel] using hft)
    · by_contra hlt
      push Not at hlt
      have hbt_pos : 0 < b - t := sub_pos.mpr htb
      have hbt_lt : b - t < δ₂ := by
        have : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hdist : dist (b - t) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hbt_pos]; exact hbt_lt
      exact hδ₂_ne hdist hbt_pos (by simpa [sub_sub_cancel] using hft)
  exact (finite_zeros_on_Icc_of_analyticOnNhd isPreconnected_Ioo hIcc_sub han h0).subset hsub

private lemma finite_zeros_on_Ioi_of_meromorphic {f : ℝ → ℝ} {a : ℝ}
    (han : AnalyticOnNhd ℝ f (Set.Ioi a))
    (ha : IsMeromorphicAtPosZero (fun u ↦ f (a + u)))
    (hinf : IsMeromorphicAtPosZero (fun u ↦ f u⁻¹)) :
    Set.EqOn f 0 (Set.Ioi a) ∨ ({t ∈ Set.Ioi a | f t = 0}).Finite := by
  by_cases h0 : Set.EqOn f 0 (Set.Ioi a)
  · exact Or.inl h0
  right
  have ha_ne : ∀ᶠ u in 𝓝[>] (0 : ℝ), f (a + u) ≠ 0 := by
    rcases ha.sign_trichotomy with ha0 | hapos | haneg
    · exfalso; apply h0
      obtain ⟨δ, hδ, hδ_eq⟩ := exists_delta_of_eventually_nhdsGT_zero ha0
      let c : ℝ := a + δ / 2
      have hcev : f =ᶠ[𝓝 c] 0 := by
        refine Filter.mem_of_superset
          (Metric.ball_mem_nhds c (show (0 : ℝ) < δ / 4 by linarith)) fun t ht ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have hta_pos : 0 < t - a := by dsimp only [c] at ht; linarith
        have hta_lt : t - a < δ := by dsimp only [c] at ht; linarith
        have hdist : dist (t - a) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hta_pos]; exact hta_lt
        simpa [add_sub_cancel] using hδ_eq hdist hta_pos
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
        (show a < c by dsimp only [c]; linarith) hcev
    · exact hapos.mono fun _ h ↦ ne_of_gt h
    · exact haneg.mono fun _ h ↦ ne_of_lt h
  have hinf_ne : ∀ᶠ u in 𝓝[>] (0 : ℝ), f u⁻¹ ≠ 0 := by
    rcases hinf.sign_trichotomy with hinf0 | hpos | hneg
    · exfalso; apply h0
      obtain ⟨δ, hδ, hδ_eq⟩ := exists_delta_of_eventually_nhdsGT_zero hinf0
      let M : ℝ := max (max a 0) (2 / δ) + 1
      have hM_pos : 0 < M := by positivity
      have hMa : a < M := lt_of_le_of_lt ((le_max_left a 0).trans (le_max_left _ _)) (lt_add_one _)
      have hMev : f =ᶠ[𝓝 M] 0 := by
        refine Filter.mem_of_superset
          (Metric.ball_mem_nhds M (show (0 : ℝ) < 1 / 2 by norm_num)) fun t ht ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have ht_pos : 0 < t := by
          have : (1 : ℝ) ≤ M := by
            have : (0 : ℝ) ≤ max (max a 0) (2 / δ) := (le_max_right a 0).trans (le_max_left _ _)
            dsimp only [M]; linarith
          linarith
        have ht_gt : 2 / δ < t := by
          have : 2 / δ + 1 ≤ M := by
            have := le_max_right (max a 0) (2 / δ)
            dsimp only [M]; linarith
          linarith
        have hinv_lt : t⁻¹ < δ := by
          rw [inv_lt_comm₀ ht_pos hδ]
          have : 1 / δ < 2 / δ := div_lt_div_of_pos_right (by norm_num) hδ
          simpa [one_div] using this.trans ht_gt
        have hdist : dist t⁻¹ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht_pos)]; exact hinv_lt
        simpa [inv_inv] using hδ_eq hdist (inv_pos.mpr ht_pos)
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hMa hMev
    · exact hpos.mono fun _ h ↦ ne_of_gt h
    · exact hneg.mono fun _ h ↦ ne_of_lt h
  obtain ⟨δ₁, hδ₁, hδ₁_ne⟩ := exists_delta_of_eventually_nhdsGT_zero ha_ne
  obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := exists_delta_of_eventually_nhdsGT_zero hinf_ne
  let c : ℝ := a + δ₁ / 2
  let d : ℝ := max (c + 1) (2 / δ₂)
  have hIcc_sub : Set.Icc c d ⊆ Set.Ioi a := fun t ht ↦ by
    have : a < c := by dsimp only [c]; linarith
    exact this.trans_le ht.1
  have hsub : {t ∈ Set.Ioi a | f t = 0} ⊆ {t ∈ Set.Icc c d | f t = 0} := by
    intro t ⟨hat, hft⟩
    refine ⟨⟨?_, ?_⟩, hft⟩
    · by_contra hlt; push Not at hlt
      have hta_pos : 0 < t - a := sub_pos.mpr hat
      have hta_lt : t - a < δ₁ := by dsimp only [c] at hlt; linarith
      have hdist : dist (t - a) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hta_pos]; exact hta_lt
      exact hδ₁_ne hdist hta_pos (by simpa [add_sub_cancel] using hft)
    · by_contra hlt; push Not at hlt
      have ht_gt : 2 / δ₂ < t := lt_of_le_of_lt (le_max_right _ _) hlt
      have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
      have hinv_lt : t⁻¹ < δ₂ := by
        rw [inv_lt_comm₀ ht_pos hδ₂]
        have : 1 / δ₂ < 2 / δ₂ := div_lt_div_of_pos_right (by norm_num) hδ₂
        simpa [one_div] using this.trans ht_gt
      have hdist : dist t⁻¹ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr ht_pos)]; exact hinv_lt
      exact hδ₂_ne hdist (inv_pos.mpr ht_pos) (by simpa [inv_inv] using hft)
  exact (finite_zeros_on_Icc_of_analyticOnNhd isPreconnected_Ioi hIcc_sub han h0).subset hsub

private lemma finite_zeros_on_Iio_of_meromorphic {f : ℝ → ℝ} {b : ℝ}
    (han : AnalyticOnNhd ℝ f (Set.Iio b))
    (hb : IsMeromorphicAtPosZero (fun u ↦ f (b - u)))
    (hinf : IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹))) :
    Set.EqOn f 0 (Set.Iio b) ∨ ({t ∈ Set.Iio b | f t = 0}).Finite := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hgan : AnalyticOnNhd ℝ g (Set.Ioi (-b)) := fun t ht ↦
    (han (-t) (by change -t < b; linarith [show -b < t from ht])).comp analyticAt_id.neg
  have hga : IsMeromorphicAtPosZero (fun u ↦ g (-b + u)) := by
    convert hb using 1; ext u; dsimp only [g]; congr 1; ring
  have hginf : IsMeromorphicAtPosZero (fun u ↦ g u⁻¹) := hinf
  rcases finite_zeros_on_Ioi_of_meromorphic hgan hga hginf with h0 | hfin
  · left; intro t ht
    have hgt : -t ∈ Set.Ioi (-b) := by change -b < -t; linarith [show t < b from ht]
    simpa [g] using h0 hgt
  · right
    have heq : {t ∈ Set.Iio b | f t = 0} = Neg.neg '' {s ∈ Set.Ioi (-b) | g s = 0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, Set.mem_Ioi, g]
      constructor
      · rintro ⟨ht, hft⟩; exact ⟨-t, ⟨by linarith, by simpa using hft⟩, neg_neg t⟩
      · rintro ⟨s, ⟨hs, hfs⟩, rfl⟩; exact ⟨by linarith, hfs⟩
    rw [heq]; exact hfin.image _

private lemma finite_zeros_on_univ_of_meromorphic {f : ℝ → ℝ}
    (han : AnalyticOnNhd ℝ f Set.univ)
    (hinfP : IsMeromorphicAtPosZero (fun u ↦ f u⁻¹))
    (hinfN : IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹))) :
    Set.EqOn f 0 Set.univ ∨ ({t : ℝ | f t = 0}).Finite := by
  by_cases h0 : Set.EqOn f 0 Set.univ
  · exact Or.inl h0
  right
  have ha0 : IsMeromorphicAtPosZero (fun u ↦ f (0 + u)) :=
    IsMeromorphicAtPosZero.of_analyticAt
      ((han 0 trivial).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp))
  have hb0 : IsMeromorphicAtPosZero (fun u ↦ f (0 - u)) :=
    IsMeromorphicAtPosZero.of_analyticAt
      ((han 0 trivial).comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp))
  have hpos_not0 : ¬ Set.EqOn f 0 (Set.Ioi 0) := fun h ↦ h0 <|
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial <|
      Filter.mem_of_superset (Ioi_mem_nhds zero_lt_one) (fun t ht ↦ h ht)
  have hneg_not0 : ¬ Set.EqOn f 0 (Set.Iio 0) := fun h ↦ h0 <|
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial <|
      Filter.mem_of_superset (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)) (fun t ht ↦ h ht)
  have h1 := (finite_zeros_on_Ioi_of_meromorphic (han.mono (Set.subset_univ _)) ha0
    hinfP).resolve_left hpos_not0
  have h2 := (finite_zeros_on_Iio_of_meromorphic (han.mono (Set.subset_univ _)) hb0
    hinfN).resolve_left hneg_not0
  have hsub : {t : ℝ | f t = 0} ⊆ ({0} ∪ {t ∈ Set.Ioi 0 | f t = 0}) ∪
      {t ∈ Set.Iio 0 | f t = 0} := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr ⟨hlt, ht⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨hgt, ht⟩)
  exact (((Set.finite_singleton 0).union h1).union h2).subset hsub

/-- **Finiteness of Isolated Zeros for Piecewise Meromorphic Functions**: if `f` is piecewise
meromorphic with singular set `S`, there exists a finite set `Z : Finset ℝ` (`S ⊆ Z`) such that
for every `t ∉ Z`, either `f t ≠ 0` or `f` vanishes identically on the entire connected component
of `t` in `Zᶜ`. In particular, on every open interval `I ⊆ Zᶜ`, `f` has constant sign (`= 0`,
`> 0`, or `< 0`). -/
private lemma isPiecewiseMeromorphic_exists_finset_constant_sign {f : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) :
    ∃ Z : Finset ℝ,
      (∀ t : ℝ, t ∉ Z → AnalyticAt ℝ f t) ∧
      (∀ a ∈ Z, IsMeromorphicAtPosZero (fun u ↦ f (a + u)) ∧
                IsMeromorphicAtPosZero (fun u ↦ f (a - u))) ∧
      IsMeromorphicAtPosZero (fun u ↦ f u⁻¹) ∧
      IsMeromorphicAtPosZero (fun u ↦ f (-u⁻¹)) ∧
      (∀ I : Set ℝ, IsPreconnected I → I ⊆ (Z : Set ℝ)ᶜ →
        (∀ t ∈ I, f t = 0) ∨ (∀ t ∈ I, 0 < f t) ∨ (∀ t ∈ I, f t < 0)) := by
  classical
  rcases hf with ⟨S, han, hS, hinfP, hinfN⟩
  have hS_comp_fin : ∃ Z₀ : Finset ℝ,
      ∀ t : ℝ, t ∉ S → t ∉ Z₀ → f t = 0 → f =ᶠ[𝓝 t] 0 := by
    by_cases hSem : S = ∅
    · subst hSem
      have han_univ : AnalyticOnNhd ℝ f Set.univ := fun t _ ↦ han t (by simp)
      rcases finite_zeros_on_univ_of_meromorphic han_univ hinfP hinfN with h0 | hfin
      · exact ⟨∅, fun t _ _ _ ↦ Filter.Eventually.of_forall fun x ↦ h0 trivial⟩
      · exact ⟨hfin.toFinset, fun t _ htZ hft ↦ (htZ (hfin.mem_toFinset.mpr hft)).elim⟩
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSem
      let m := S.min' hSne
      let M := S.max' hSne
      have hmS : m ∈ S := Finset.min'_mem S hSne
      have hMS : M ∈ S := Finset.max'_mem S hSne
      have han_Iio : AnalyticOnNhd ℝ f (Set.Iio m) := fun t ht ↦ han t fun htS ↦
        not_le.mpr ht (Finset.min'_le S t htS)
      have han_Ioi : AnalyticOnNhd ℝ f (Set.Ioi M) := fun t ht ↦ han t fun htS ↦
        not_le.mpr ht (Finset.le_max' S t htS)
      have hZ_lo : ∃ Zlo : Finset ℝ, ∀ t < m, t ∉ Zlo → f t = 0 → f =ᶠ[𝓝 t] 0 := by
        rcases finite_zeros_on_Iio_of_meromorphic han_Iio (hS m hmS).2 hinfN with h0 | hfin
        · exact ⟨∅, fun t ht _ _ ↦ Filter.mem_of_superset (Iio_mem_nhds ht) h0⟩
        · exact ⟨hfin.toFinset, fun t ht htZ hft ↦ (htZ (hfin.mem_toFinset.mpr ⟨ht, hft⟩)).elim⟩
      have hZ_hi : ∃ Zhi : Finset ℝ, ∀ t > M, t ∉ Zhi → f t = 0 → f =ᶠ[𝓝 t] 0 := by
        rcases finite_zeros_on_Ioi_of_meromorphic han_Ioi (hS M hMS).1 hinfP with h0 | hfin
        · exact ⟨∅, fun t ht _ _ ↦ Filter.mem_of_superset (Ioi_mem_nhds ht) h0⟩
        · exact ⟨hfin.toFinset, fun t ht htZ hft ↦ (htZ (hfin.mem_toFinset.mpr ⟨ht, hft⟩)).elim⟩
      -- Handle every adjacent pair `(a, b)` in `S` with no element of `S` strictly between them.
      let adjPairs : Finset (ℝ × ℝ) :=
        (S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ ∀ s ∈ S, ¬(p.1 < s ∧ s < p.2)
      have hZ_mid : ∀ p ∈ adjPairs,
          ∃ Zp : Finset ℝ, ∀ t ∈ Set.Ioo p.1 p.2, t ∉ Zp → f t = 0 → f =ᶠ[𝓝 t] 0 := by
        intro p hp
        obtain ⟨hpSS, hlt, hno⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpSS
        have han_p : AnalyticOnNhd ℝ f (Set.Ioo p.1 p.2) := fun t ht ↦
          han t fun htS ↦ hno t htS ht
        rcases finite_zeros_on_Ioo_of_meromorphic han_p (hS p.1 hp1).1 (hS p.2 hp2).2 with
          h0 | hfin
        · exact ⟨∅, fun t ht _ _ ↦ Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) h0⟩
        · exact ⟨hfin.toFinset, fun t ht htZ hft ↦ (htZ (hfin.mem_toFinset.mpr ⟨ht, hft⟩)).elim⟩
      choose Zlo hZlo using hZ_lo
      choose Zhi hZhi using hZ_hi
      choose Zmid hZmid using fun p : adjPairs ↦ hZ_mid p.val p.property
      let Z₀ : Finset ℝ := Zlo ∪ Zhi ∪ Finset.univ.biUnion Zmid
      refine ⟨Z₀, fun t htS htZ hft ↦ ?_⟩
      by_cases htm : t < m
      · exact hZlo t htm (fun h ↦ htZ (Finset.mem_union_left _ (Finset.mem_union_left _ h))) hft
      · by_cases htM : M < t
        · exact hZhi t htM (fun h ↦ htZ (Finset.mem_union_left _ (Finset.mem_union_right _ h))) hft
        · push Not at htm htM
          let Slt := S.filter (· < t)
          let Sgt := S.filter (t < ·)
          have hSlt_ne : Slt.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmS,
            lt_of_le_of_ne htm (fun h ↦ htS (h ▸ hmS))⟩⟩
          have hSgt_ne : Sgt.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hMS,
            lt_of_le_of_ne htM (fun h ↦ htS (h.symm ▸ hMS))⟩⟩
          let a := Slt.max' hSlt_ne
          let b := Sgt.min' hSgt_ne
          have ha_mem : a ∈ Slt := Finset.max'_mem Slt hSlt_ne
          have hb_mem : b ∈ Sgt := Finset.min'_mem Sgt hSgt_ne
          have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
          have hat : a < t := (Finset.mem_filter.mp ha_mem).2
          have hbS : b ∈ S := (Finset.mem_filter.mp hb_mem).1
          have htb : t < b := (Finset.mem_filter.mp hb_mem).2
          have hp_adj : (a, b) ∈ adjPairs := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haS, hbS⟩, hat.trans htb,
              fun s hs ⟨has, hsb⟩ ↦ ?_⟩
            rcases lt_trichotomy s t with hst | rfl | hts
            · have hle : s ≤ a := Finset.le_max' Slt s (Finset.mem_filter.mpr ⟨hs, hst⟩)
              linarith
            · exact htS hs
            · have hle : b ≤ s := Finset.min'_le Sgt s (Finset.mem_filter.mpr ⟨hs, hts⟩)
              linarith
          have htZmid : t ∉ Zmid ⟨(a, b), hp_adj⟩ := fun h ↦
            htZ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨(a, b), hp_adj⟩,
              Finset.mem_univ _, h⟩))
          exact hZmid ⟨(a, b), hp_adj⟩ t ⟨hat, htb⟩ htZmid hft
  obtain ⟨Z₀, hZ₀⟩ := hS_comp_fin
  let Z : Finset ℝ := S ∪ Z₀
  obtain ⟨han', hS', _, _⟩ := isPiecewiseMeromorphic_enlarge Finset.subset_union_left
    han hS hinfP hinfN
  refine ⟨Z, han', hS', hinfP, hinfN, fun I hIconn hIsub ↦ ?_⟩
  by_cases hzero : ∃ t ∈ I, f t = 0
  · rcases hzero with ⟨t₀, ht₀I, hft₀⟩
    left
    have ht₀Z : t₀ ∉ Z := hIsub ht₀I
    have ht₀S : t₀ ∉ S := fun h ↦ ht₀Z (Finset.mem_union_left _ h)
    have ht₀Z₀ : t₀ ∉ Z₀ := fun h ↦ ht₀Z (Finset.mem_union_right _ h)
    have hev0 : f =ᶠ[𝓝 t₀] 0 := hZ₀ t₀ ht₀S ht₀Z₀ hft₀
    have hanI : AnalyticOnNhd ℝ f I := fun t ht ↦ han' t (hIsub ht)
    exact fun t ht ↦ hanI.eqOn_zero_of_preconnected_of_eventuallyEq_zero hIconn ht₀I hev0 ht
  · push Not at hzero
    by_cases hpos : ∃ t ∈ I, 0 < f t
    · right; left
      rcases hpos with ⟨t₀, ht₀I, hft₀⟩
      intro t htI
      by_contra hle; push Not at hle
      have hcont : ContinuousOn f I :=
        fun x hx ↦ (han' x (hIsub hx)).continuousAt.continuousWithinAt
      obtain ⟨c, hcI, hfc⟩ := hIconn.intermediate_value htI ht₀I hcont ⟨hle, hft₀.le⟩
      exact hzero c hcI hfc
    · push Not at hpos
      right; right
      intro t htI
      exact lt_of_le_of_ne (hpos t htI) (hzero t htI)

/-- The complement of a finite set `Z : Finset ℝ` is a finite union of open intervals and rays,
all disjoint from `Z`. -/
private lemma exists_finset_openIntervals_cover_compl (Z : Finset ℝ) :
    ∃ ℐ : Finset (Set ℝ),
      (∀ I ∈ ℐ, I.IsOpenIntervalOrRay ∧ IsPreconnected I ∧ I ⊆ (Z : Set ℝ)ᶜ) ∧
      (Z : Set ℝ)ᶜ = ⋃ I ∈ ℐ, I := by
  classical
  by_cases hZ : Z = ∅
  · subst hZ
    refine ⟨{Set.univ}, fun I hI ↦ ?_, by simp⟩
    rcases Finset.mem_singleton.mp hI with rfl
    exact ⟨.univ, isPreconnected_univ, by simp⟩
  · have hZne : Z.Nonempty := Finset.ne_empty_iff_nonempty.mp hZ
    let m := Z.min' hZne
    let M := Z.max' hZne
    let adjPairs : Finset (ℝ × ℝ) :=
      (Z ×ˢ Z).filter fun p ↦ p.1 < p.2 ∧ ∀ s ∈ Z, ¬(p.1 < s ∧ s < p.2)
    let ℐ : Finset (Set ℝ) :=
      insert (Set.Iio m) (insert (Set.Ioi M) (adjPairs.image fun p ↦ Set.Ioo p.1 p.2))
    refine ⟨ℐ, fun I hI ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hI with rfl | hI1
      · exact ⟨.Iio m, isPreconnected_Iio, fun t ht htZ ↦ not_le.mpr ht (Finset.min'_le Z t htZ)⟩
      · rcases Finset.mem_insert.mp hI1 with rfl | hI2
        · exact ⟨.Ioi M, isPreconnected_Ioi, fun t ht htZ ↦ not_le.mpr ht (Finset.le_max' Z t htZ)⟩
        · rcases Finset.mem_image.mp hI2 with ⟨p, hp, rfl⟩
          obtain ⟨_, _, hno⟩ := Finset.mem_filter.mp hp
          exact ⟨.Ioo p.1 p.2, isPreconnected_Ioo, fun t ht htZ ↦ hno t htZ ht⟩
    · ext t
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_iUnion, ℐ, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro htZ
        by_cases htm : t < m
        · exact ⟨Set.Iio m, Or.inl rfl, htm⟩
        · by_cases htM : M < t
          · exact ⟨Set.Ioi M, Or.inr (Or.inl rfl), htM⟩
          · push Not at htm htM
            let Zlt := Z.filter (· < t)
            let Zgt := Z.filter (t < ·)
            have hZlt_ne : Zlt.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.min'_mem Z hZne,
              lt_of_le_of_ne htm (fun h ↦ htZ (h ▸ Finset.min'_mem Z hZne))⟩⟩
            have hZgt_ne : Zgt.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.max'_mem Z hZne,
              lt_of_le_of_ne htM (fun h ↦ htZ (h.symm ▸ Finset.max'_mem Z hZne))⟩⟩
            let a := Zlt.max' hZlt_ne
            let b := Zgt.min' hZgt_ne
            have ha := Finset.mem_filter.mp (Finset.max'_mem Zlt hZlt_ne)
            have hb := Finset.mem_filter.mp (Finset.min'_mem Zgt hZgt_ne)
            have hp : (a, b) ∈ adjPairs := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, ha.2.trans hb.2,
                fun s hs ⟨has, hsb⟩ ↦ ?_⟩
              rcases lt_trichotomy s t with hst | rfl | hts
              · have := Finset.le_max' Zlt s (Finset.mem_filter.mpr ⟨hs, hst⟩); linarith
              · exact htZ hs
              · have := Finset.min'_le Zgt s (Finset.mem_filter.mpr ⟨hs, hts⟩); linarith
            exact ⟨Set.Ioo a b, Or.inr (Or.inr ⟨(a, b), hp, rfl⟩), ⟨ha.2, hb.2⟩⟩
      · rintro ⟨I, rfl | rfl | ⟨p, hp, rfl⟩, htI⟩ htZ
        · exact not_le.mpr htI (Finset.min'_le Z t htZ)
        · exact not_le.mpr htI (Finset.le_max' Z t htZ)
        · exact (Finset.mem_filter.mp hp).2.2 t htZ htI

private lemma isPiecewiseMeromorphic_comp_restrictedDiv {f g : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) (hg : IsPiecewiseMeromorphic g) :
    IsPiecewiseMeromorphic (fun t ↦ Real.wResDivFun ![f t, g t]) := by
  classical
  have hdiff : IsPiecewiseMeromorphic (fun t ↦ (g t) ^ 2 - (f t) ^ 2) :=
    isPiecewiseMeromorphic_sub (isPiecewiseMeromorphic_pow hg 2) (isPiecewiseMeromorphic_pow hf 2)
  rcases hf with ⟨Sf, hfan, hfS, hfP, hfN⟩
  obtain ⟨Zg, hgan, hgZ, hgP, hgN, hg_sign⟩ :=
    isPiecewiseMeromorphic_exists_finset_constant_sign hg
  obtain ⟨Zd, _, _, _, _, hd_sign⟩ :=
    isPiecewiseMeromorphic_exists_finset_constant_sign hdiff
  let S : Finset ℝ := Sf ∪ Zg ∪ Zd
  obtain ⟨hfan', hfS', _, _⟩ := isPiecewiseMeromorphic_enlarge
    (Finset.subset_union_left.trans Finset.subset_union_left) hfan hfS hfP hfN
  obtain ⟨hgan', hgS', _, _⟩ := isPiecewiseMeromorphic_enlarge
    (Finset.subset_union_right.trans Finset.subset_union_left) hgan hgZ hgP hgN
  refine ⟨S, fun t htS ↦ ?_, fun a ha ↦ ?_,
    hfP.comp_restrictedDiv hgP, hfN.comp_restrictedDiv hgN⟩
  · -- Pick a small open interval `I` around `t` disjoint from `S`.
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl t htS
    let I := Set.Ioo (t - ε) (t + ε)
    have hI_sub : I ⊆ (S : Set ℝ)ᶜ := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hI_sub_Zg : I ⊆ (Zg : Set ℝ)ᶜ := fun x hx h ↦
      hI_sub hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hI_sub_Zd : I ⊆ (Zd : Set ℝ)ᶜ := fun x hx h ↦
      hI_sub hx (Finset.mem_union_right _ h)
    have htI : t ∈ I := ⟨by linarith, by linarith⟩
    have hI_nhds : I ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    rcases hg_sign I isPreconnected_Ioo hI_sub_Zg with hg0 | hgpos | hgneg
    · refine (analyticAt_const (v := (0 : ℝ))).congr (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
      exact (Real.wResDivFun_of_not (x := ![f x, g x]) fun h ↦ h.2 (hg0 x hx)).symm
    · rcases hd_sign I isPreconnected_Ioo hI_sub_Zd with hd0 | hdpos | hdneg
      · refine ((hfan' t htS).div (hgan' t htS) (ne_of_gt (hgpos t htI))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hle : |f x| ≤ |g x| := sq_le_sq.mp (by linarith [hd0 x hx])
        exact (Real.restrictedDivFun_of_le_ne (x := ![f x, g x]) hle (ne_of_gt (hgpos x hx))).symm
      · refine ((hfan' t htS).div (hgan' t htS) (ne_of_gt (hgpos t htI))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hle : |f x| ≤ |g x| := sq_le_sq.mp (by linarith [hdpos x hx])
        exact (Real.restrictedDivFun_of_le_ne (x := ![f x, g x]) hle (ne_of_gt (hgpos x hx))).symm
      · refine (analyticAt_const (v := (0 : ℝ))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hgt : |g x| < |f x| := sq_lt_sq.mp (by linarith [hdneg x hx])
        exact (Real.wResDivFun_of_not (x := ![f x, g x]) fun h ↦ not_lt.mpr h.1 hgt).symm
    · rcases hd_sign I isPreconnected_Ioo hI_sub_Zd with hd0 | hdpos | hdneg
      · refine ((hfan' t htS).div (hgan' t htS) (ne_of_lt (hgneg t htI))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hle : |f x| ≤ |g x| := sq_le_sq.mp (by linarith [hd0 x hx])
        exact (Real.restrictedDivFun_of_le_ne (x := ![f x, g x]) hle (ne_of_lt (hgneg x hx))).symm
      · refine ((hfan' t htS).div (hgan' t htS) (ne_of_lt (hgneg t htI))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hle : |f x| ≤ |g x| := sq_le_sq.mp (by linarith [hdpos x hx])
        exact (Real.restrictedDivFun_of_le_ne (x := ![f x, g x]) hle (ne_of_lt (hgneg x hx))).symm
      · refine (analyticAt_const (v := (0 : ℝ))).congr
          (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
        have hgt : |g x| < |f x| := sq_lt_sq.mp (by linarith [hdneg x hx])
        exact (Real.wResDivFun_of_not (x := ![f x, g x]) fun h ↦ not_lt.mpr h.1 hgt).symm
  · exact ⟨(hfS' a ha).1.comp_restrictedDiv (hgS' a ha).1,
      (hfS' a ha).2.comp_restrictedDiv (hgS' a ha).2⟩

private lemma isPiecewiseMeromorphic_comp_restrictedAnalytic {k : ℕ} {h : (Fin k → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (Real.unitCube k))
    {g : Fin k → ℝ → ℝ} (hg : ∀ j, IsPiecewiseMeromorphic (g j)) :
    IsPiecewiseMeromorphic (fun t ↦ (Real.unitCube k).indicator h (fun j ↦ g j t)) := by
  classical
  have hg_sq : ∀ j, IsPiecewiseMeromorphic (fun t ↦ 1 - (g j t) ^ 2) := fun j ↦
    isPiecewiseMeromorphic_sub (isPiecewiseMeromorphic_const 1)
      (isPiecewiseMeromorphic_pow (hg j) 2)
  choose Sg hgan hgS hgP hgN using hg
  choose Zsq _ _ _ _ hsq_sign using fun j ↦
    isPiecewiseMeromorphic_exists_finset_constant_sign (hg_sq j)
  let S : Finset ℝ := (Finset.univ.biUnion Sg) ∪ (Finset.univ.biUnion Zsq)
  have hgenl : ∀ j,
      (∀ t : ℝ, t ∉ S → AnalyticAt ℝ (g j) t) ∧
      (∀ a ∈ S, IsMeromorphicAtPosZero (fun u ↦ g j (a + u)) ∧
                IsMeromorphicAtPosZero (fun u ↦ g j (a - u))) := fun j ↦ by
    have hsub : Sg j ⊆ S :=
      (Finset.subset_biUnion_of_mem Sg (Finset.mem_univ j)).trans Finset.subset_union_left
    have h := isPiecewiseMeromorphic_enlarge hsub (hgan j) (hgS j) (hgP j) (hgN j)
    exact ⟨h.1, h.2.1⟩
  refine ⟨S, fun t htS ↦ ?_, fun a ha ↦ ?_,
    IsMeromorphicAtPosZero.comp_restrictedAnalytic hh hgP,
    IsMeromorphicAtPosZero.comp_restrictedAnalytic hh hgN⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl t htS
    let I := Set.Ioo (t - ε) (t + ε)
    have hI_sub : I ⊆ (S : Set ℝ)ᶜ := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hI_nhds : I ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    by_cases hall : ∀ j : Fin k, ∀ x ∈ I, |g j x| ≤ 1
    · have hgt_cube : (fun j ↦ g j t) ∈ Real.unitCube k :=
        Real.mem_unitCube_iff.mpr fun j ↦ abs_le.mp (hall j t ⟨by linarith, by linarith⟩)
      have hcomp_an : AnalyticAt ℝ (fun x ↦ h (fun j ↦ g j x)) t :=
        (hh _ hgt_cube).comp (analyticAt_pi_iff.mpr fun j ↦ (hgenl j).1 t htS)
      refine hcomp_an.congr (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
      have hmem : (fun j ↦ g j x) ∈ Real.unitCube k :=
        Real.mem_unitCube_iff.mpr fun j ↦ abs_le.mp (hall j x hx)
      exact (Set.indicator_of_mem hmem h).symm
    · push Not at hall
      rcases hall with ⟨j₀, x₀, hx₀I, hgt₀⟩
      have hI_sub_Z : I ⊆ (Zsq j₀ : Set ℝ)ᶜ := fun x hx h ↦
        hI_sub hx (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, h⟩))
      have hneg_all : ∀ x ∈ I, 1 - (g j₀ x) ^ 2 < 0 := by
        rcases hsq_sign j₀ I isPreconnected_Ioo hI_sub_Z with h0 | hpos | hneg
        · exfalso; have h1 : (g j₀ x₀) ^ 2 ≤ 1 := by linarith [h0 x₀ hx₀I]
          have h2 : |g j₀ x₀| ≤ 1 := by simpa using h1
          linarith
        · exfalso; have h1 : (g j₀ x₀) ^ 2 ≤ 1 := by linarith [hpos x₀ hx₀I]
          have h2 : |g j₀ x₀| ≤ 1 := by simpa using h1
          linarith
        · exact hneg
      refine (analyticAt_const (v := (0 : ℝ))).congr
        (Filter.mem_of_superset hI_nhds fun x hx ↦ ?_)
      have hnot : (fun j ↦ g j x) ∉ Real.unitCube k := fun hmem ↦ by
        have habs : |g j₀ x| ≤ 1 := abs_le.mpr ((Real.mem_unitCube_iff.mp hmem) j₀)
        have hsq : (g j₀ x) ^ 2 ≤ 1 := by simpa using habs
        linarith [hneg_all x hx]
      exact (Set.indicator_of_notMem hnot h).symm
  · exact ⟨IsMeromorphicAtPosZero.comp_restrictedAnalytic hh (fun j ↦ ((hgenl j).2 a ha).1),
      IsMeromorphicAtPosZero.comp_restrictedAnalytic hh (fun j ↦ ((hgenl j).2 a ha).2)⟩

/-- Every `1`-variable `Real.anDivFamily` term function is piecewise meromorphic on `ℝ`. -/
private lemma isPiecewiseMeromorphic_of_isTermFun_anDivFamily {f : (Fin 1 → ℝ) → ℝ}
    (hf : FirstOrder.Language.IsTermFun Real.anDivFamily f) :
    IsPiecewiseMeromorphic (fun t : ℝ ↦ f ![t]) := by
  induction hf with
  | proj i =>
    fin_cases i
    exact isPiecewiseMeromorphic_id
  | const r => exact isPiecewiseMeromorphic_const r
  | add _ _ ih₁ ih₂ => exact isPiecewiseMeromorphic_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact isPiecewiseMeromorphic_mul ih₁ ih₂
  | @apply k F hF g _ ih =>
    rcases hF with ⟨h, hh, rfl⟩ | hdiv
    · exact isPiecewiseMeromorphic_comp_restrictedAnalytic hh ih
    · match k with
      | 0 => exact hdiv.elim
      | 1 => exact hdiv.elim
      | 2 =>
        rcases Set.mem_singleton_iff.mp hdiv with rfl
        have heq : (fun t : ℝ ↦ Real.restrictedDivFun (fun j : Fin 2 ↦ g j ![t])) =
            (fun t : ℝ ↦ Real.restrictedDivFun ![g 0 ![t], g 1 ![t]]) := by
          ext t; congr 1; ext j; fin_cases j <;> rfl
        rw [heq]
        exact isPiecewiseMeromorphic_comp_restrictedDiv (ih 0) (ih 1)
      | _ + 3 => exact hdiv.elim

/-- The sublevel set `{t : ℝ | f t ≤ 0}` of any piecewise meromorphic function is a finite union
of points and open intervals. -/
private lemma isFiniteUnionOfPointsAndIntervals_sublevel_of_isPiecewiseMeromorphic {f : ℝ → ℝ}
    (hf : IsPiecewiseMeromorphic f) :
    Set.IsFiniteUnionOfPointsAndIntervals {t : ℝ | f t ≤ 0} := by
  classical
  obtain ⟨Z, _, _, _, _, hsign⟩ := isPiecewiseMeromorphic_exists_finset_constant_sign hf
  obtain ⟨ℐ, hℐ, hcov⟩ := exists_finset_openIntervals_cover_compl Z
  let ℐle : Finset (Set ℝ) := ℐ.filter fun I ↦ ∀ t ∈ I, f t ≤ 0
  let P : Set ℝ := {t ∈ (Z : Set ℝ) | f t ≤ 0}
  have heq : {t : ℝ | f t ≤ 0} = P ∪ ⋃ I ∈ ℐle, I := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, ℐle, Finset.mem_filter, P,
      Finset.mem_coe]
    constructor
    · intro hft
      by_cases htZ : t ∈ Z
      · exact Or.inl ⟨htZ, hft⟩
      · right
        have htC : t ∈ (Z : Set ℝ)ᶜ := htZ
        rw [hcov, Set.mem_iUnion] at htC
        rcases htC with ⟨I, hI⟩
        rw [Set.mem_iUnion] at hI
        rcases hI with ⟨hIℐ, htI⟩
        refine ⟨I, ⟨hIℐ, ?_⟩, htI⟩
        rcases hsign I (hℐ I hIℐ).2.1 (hℐ I hIℐ).2.2 with h0 | hpos | hneg
        · exact fun x hx ↦ (h0 x hx).le
        · exact (not_lt.mpr hft (hpos t htI)).elim
        · exact fun x hx ↦ (hneg x hx).le
    · rintro (⟨_, hft⟩ | ⟨I, ⟨_, hle⟩, htI⟩)
      · exact hft
      · exact hle t htI
  rw [heq]
  have hPfin : P.Finite := Z.finite_toSet.subset fun _ h ↦ h.1
  exact (Set.IsFiniteUnionOfPointsAndIntervals.of_finite hPfin).union
    (Set.IsFiniteUnionOfPointsAndIntervals.biUnion_finset ℐle fun I hI ↦
      .of_isOpenIntervalOrRay (hℐ I (Finset.mem_filter.mp hI).1).1)

end Real

namespace FirstOrder.Language

/-! ### 3. First-Order O-Minimality and Geometric Structure of `ℝ_{an, D, inv, (·)^{1/k}}` -/

/-- Every `1`-dimensional quantifier-free definable set in `Real.anDivFamily` is a finite union
of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDivFamily
    {S : Set (Fin 1 → ℝ)} (hS : IsQFDefinableIn Real.anDivFamily S) :
    Set.IsFiniteUnionOfPointsAndIntervals {t : ℝ | ![t] ∈ S} := by
  induction hS with
  | @sublevel f g hf hg =>
    have hpm : Real.IsPiecewiseMeromorphic (fun t : ℝ ↦ f ![t] - g ![t]) :=
      Real.isPiecewiseMeromorphic_sub
        (Real.isPiecewiseMeromorphic_of_isTermFun_anDivFamily hf)
        (Real.isPiecewiseMeromorphic_of_isTermFun_anDivFamily hg)
    convert Real.isFiniteUnionOfPointsAndIntervals_sublevel_of_isPiecewiseMeromorphic hpm using 1
    ext t
    simp only [Set.mem_ofPred_eq, mem_basicSublevelSet_iff, sub_nonpos]
  | empty => simpa using Set.IsFiniteUnionOfPointsAndIntervals.empty
  | univ => simpa using Set.IsFiniteUnionOfPointsAndIntervals.univ
  | compl _ ih =>
    convert ih.compl using 1
  | union _ _ ih₁ ih₂ =>
    convert ih₁.union ih₂ using 1; ext t; rfl
  | inter _ _ ih₁ ih₂ =>
    convert ih₁.inter ih₂ using 1; ext t; rfl

/-- **O-Minimality of `ℝ_{an, D, inv, (·)^{1/k}}`**: every `ℝ`-definable subset of `ℝ` in
`realExpansion Real.anDivRootFamily` is a finite union of points and open intervals. -/
theorem isOMinimal_realExpansion_anDivRootFamily :
    (realExpansion Real.anDivRootFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  have hqf : IsQFDefinableIn Real.anDivFamily {v : Fin 1 → ℝ | v 0 ∈ s} :=
    isQFDefinableIn_anDivFamily_of_definable_anDivRootFamily hs
  simpa using isFiniteUnionOfPointsAndIntervals_of_isQFDefinableIn_anDivFamily hqf

/-- **O-Minimality of `ℝ_{an, D}`**: every `ℝ`-definable subset of `ℝ` in
`realExpansion Real.anDivFamily` is a finite union of points and open intervals. -/
theorem isOMinimal_realExpansion_anDivFamily :
    (realExpansion Real.anDivFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  exact isOMinimal_realExpansion_anDivRootFamily.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono Real.anDivFamily_subset_anDivRootFamily hs)

/-- **O-Minimality of `ℝ_{an}`**: every `ℝ`-definable subset of `ℝ` in
`realExpansion Real.restrictedAnalyticFamily` is a finite union of points and open intervals. -/
theorem isOMinimal_realExpansion_restrictedAnalyticFamily :
    (realExpansion Real.restrictedAnalyticFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  exact isOMinimal_realExpansion_anDivRootFamily.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono Real.restrictedAnalyticFamily_subset_anDivRootFamily hs)

end FirstOrder.Language

namespace Real

/-- The geometric o-minimal structure `ℝ_{an, D, inv, (·)^{1/k}}` induced by
`FirstOrder.Language.isOMinimal_realExpansion_anDivRootFamily`. -/
@[expose] noncomputable def anDivOMinimalStructure : OMinimalStructure :=
  FirstOrder.Language.toOMinimalStructureOfRealExpansion
    FirstOrder.Language.isOMinimal_realExpansion_anDivRootFamily

lemma anDivOMinimalStructure_def :
    anDivOMinimalStructure =
      FirstOrder.Language.toOMinimalStructureOfRealExpansion
        FirstOrder.Language.isOMinimal_realExpansion_anDivRootFamily := rfl

lemma anDivOMinimalStructure_isDefinable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    anDivOMinimalStructure.IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (FirstOrder.Language.realExpansion Real.anDivRootFamily) S :=
  FirstOrder.Language.toOMinimalStructureOfRealExpansion_isDefinable_iff _

lemma anDivOMinimalStructure_isDefinable_iff_isQFDefinableIn_anDivFamily
    {n : ℕ} {S : Set (Fin n → ℝ)} :
    anDivOMinimalStructure.IsDefinable S ↔
      FirstOrder.Language.IsQFDefinableIn Real.anDivFamily S := by
  rw [anDivOMinimalStructure_isDefinable_iff]
  refine ⟨FirstOrder.Language.isQFDefinableIn_anDivFamily_of_definable_anDivRootFamily,
    fun h ↦ ?_⟩
  exact ((FirstOrder.Language.realExpansion_isQFDefinable_iff_isQFDefinableIn
    (Set.univ : Set ℝ)).mpr (h.mono Real.anDivFamily_subset_anDivRootFamily)).definable

theorem isExpansion_anDivOMinimalStructure_anDivRootFamily :
    anDivOMinimalStructure.IsExpansion Real.anDivRootFamily :=
  FirstOrder.Language.isExpansion_toOMinimalStructureOfRealExpansion
    FirstOrder.Language.isOMinimal_realExpansion_anDivRootFamily

theorem isExpansion_anDivOMinimalStructure_anDivFamily :
    anDivOMinimalStructure.IsExpansion Real.anDivFamily :=
  isExpansion_anDivOMinimalStructure_anDivRootFamily.mono Real.anDivFamily_subset_anDivRootFamily

theorem isExpansion_anDivOMinimalStructure_restrictedAnalyticFamily :
    anDivOMinimalStructure.IsExpansion Real.restrictedAnalyticFamily :=
  isExpansion_anDivOMinimalStructure_anDivRootFamily.mono
    Real.restrictedAnalyticFamily_subset_anDivRootFamily

end Real
