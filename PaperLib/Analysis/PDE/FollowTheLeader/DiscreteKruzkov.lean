/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FollowTheLeader.Basic
public import PaperLib.Analysis.PDE.FollowTheLeader.Variation
public import PaperLib.Analysis.PDE.FollowTheLeader.Wasserstein
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Kružkov Entropy Inequality for Follow-the-Leader Densities

Proves joint space-time measurability, initial total-variation comparison with continuous initial
data, and the discrete Kružkov entropy inequality for Follow-the-Leader piecewise-constant Eulerian
densities.

## Main declarations

* `FollowTheLeader.measurable_ftlEulerianDensity`, `FollowTheLeader.ftlMaxInitialDensity_le_of_le`,
  `FollowTheLeader.eVariationOn_indicator_Icc_le`,
  `FollowTheLeader.ftlDiscreteTV_init_le_eVariationOn_Icc`.
* `FollowTheLeader.abs_kruzkovFlux_sub_le_Icc`, `FollowTheLeader.ae_eq_of_cdfDensity_eq`,
  `FollowTheLeader.integrableOn_abs_sub_Ioc_prod_of_supp`,
  `FollowTheLeader.setIntegral_Ioc_prod_le_mul`, `FollowTheLeader.exists_diagonal_subseq`,
  `FollowTheLeader.hasDerivAt_snd_of_contDiff`, `FollowTheLeader.integrable_ftl_kruzkov_pair`.
* `FollowTheLeader.ftlEulerianDensity_discrete_kruzkov_ineq`,
  `FollowTheLeader.ftlEulerianDensity_discrete_kruzkov_ineq_sSup`.

## References

* Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy, *Traffic Flow Reconstruction from
  Limited Collected Data*, arXiv:2602.11336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace FollowTheLeader

open TauCeti.PDE

/-! ### 1. Measurability, Initial Bounds, and Variation Helpers -/

section Helpers

/-- Joint space-time measurability of `(t, z) ↦ ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z`. -/
theorem measurable_ftlEulerianDensity {n : ℕ} (v : ℝ → ℝ) (vMax : ℝ) (w : Fin n → ℝ)
    (x₀ : Fin (n + 1) → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2) := by
  let x := ftlTraj v vMax w x₀
  have hxm : ∀ k : Fin (n + 1), Measurable (fun p : ℝ × ℝ ↦ x p.1 k) := fun k ↦
    ((continuous_apply k).comp ((continuous_ftlTraj v vMax w x₀).comp continuous_fst)).measurable
  rw [show (fun p : ℝ × ℝ ↦ ftlEulerianDensity w (x p.1) p.2) = fun p ↦ ∑ i : Fin n,
      if p.2 ∈ Set.Ico (x p.1 i.castSucc) (x p.1 i.succ) then ftlDiscreteDensity w (x p.1) i
      else 0 from funext fun p ↦ by simp [ftlEulerianDensity_apply]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    ((measurableSet_le (hxm i.castSucc) measurable_snd).inter
      (measurableSet_lt measurable_snd (hxm i.succ)))
    (measurable_const.div ((hxm i.succ).sub (hxm i.castSucc))) measurable_const

/-- If `ρ₀ ≤ Mbar` a.e. and `w i = ∫_{x₀ i}^{x₀ (i+1)} ρ₀`, then
`ftlMaxInitialDensity hn w x₀ ≤ Mbar`. -/
theorem ftlMaxInitialDensity_le_of_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {ρ₀ : ℝ → ℝ} {Mbar : ℝ} (hx₀ : StrictMono x₀)
    (hρ_int : Integrable ρ₀ volume) (hρ_le : ∀ᵐ z ∂volume, ρ₀ z ≤ Mbar)
    (hmass : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρ₀ z = w i) :
    ftlMaxInitialDensity hn w x₀ ≤ Mbar := by
  rw [ftlMaxInitialDensity_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hlt := hx₀ i.castSucc_lt_succ; have hgap : 0 < x₀ i.succ - x₀ i.castSucc := sub_pos.mpr hlt
  have hle : w i ≤ ∫ _ in Set.Ioc (x₀ i.castSucc) (x₀ i.succ), Mbar := by
    rw [← hmass i, intervalIntegral.integral_of_le hlt.le]
    exact setIntegral_mono_ae_restrict hρ_int.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_restrict_of_ae hρ_le)
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left hgap.le, smul_eq_mul, mul_comm] at hle
  rwa [div_le_iff₀ hgap]

private def clampIccExt (a A B b z : ℝ) : ℝ :=
  if z < A then a - 1 else if B < z then b + 1 else z

private lemma monotone_clampIccExt {a A B b : ℝ} (haA : a ≤ A) (hAB : A ≤ B) (hBb : B ≤ b) :
    Monotone (clampIccExt a A B b) := fun x y hxy ↦ by
  dsimp only [clampIccExt]
  rcases lt_or_ge x A with hxA | hxA <;> rcases lt_or_ge y A with hyA | hyA
  · rw [ite_eq_left hxA, ite_eq_left hyA]
  · rw [ite_eq_left hxA, ite_eq_right (not_lt.mpr hyA)]; split_ifs <;> linarith
  · exfalso; linarith
  · rw [ite_eq_right (not_lt.mpr hxA), ite_eq_right (not_lt.mpr hyA)]
    rcases le_or_gt x B with hxB | hxB <;> rcases le_or_gt y B with hyB | hyB
    · rw [ite_eq_right (not_lt.mpr hxB), ite_eq_right (not_lt.mpr hyB)]; exact hxy
    · rw [ite_eq_right (not_lt.mpr hxB), ite_eq_left hyB]; linarith
    · exfalso; linarith
    · rw [ite_eq_left hxB, ite_eq_left hyB]

/-- Restricting a function supported in `[a, b]` to `[A, B] ⊆ [a, b]` does not increase
total variation on `ℝ`. -/
theorem eVariationOn_indicator_Icc_le {f : ℝ → ℝ} {a A B b : ℝ}
    (haA : a ≤ A) (hAB : A ≤ B) (hBb : B ≤ b) (hsupp : ∀ z ∉ Set.Icc a b, f z = 0) :
    eVariationOn (fun z ↦ if z ∈ Set.Icc A B then f z else 0) Set.univ ≤
      eVariationOn f Set.univ := by
  let g : ℝ → ℝ := fun z ↦ if z ∈ Set.Icc A B then f z else 0
  refine iSup_le ?_; rintro ⟨m, u, hu, _⟩; let u' : ℕ → ℝ := fun i ↦ clampIccExt a A B b (u i)
  have hfeq : ∀ i : ℕ, f (u' i) = g (u i) := fun i ↦ by
    dsimp only [u', clampIccExt, g]; rcases lt_or_ge (u i) A with h1 | h1
    · rw [ite_eq_left h1, hsupp (a - 1) fun h ↦ by linarith [h.1],
        ite_eq_right fun h ↦ h1.not_ge h.1]
    · rcases lt_or_ge B (u i) with h2 | h2
      · rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2,
          hsupp (b + 1) fun h ↦ by linarith [h.2], ite_eq_right fun h ↦ h2.not_ge h.2]
      · rw [ite_eq_right (not_lt.mpr h1), ite_eq_right (not_lt.mpr h2), ite_eq_left ⟨h1, h2⟩]
  exact (Finset.sum_congr rfl fun i _ ↦ show edist (g (u (i + 1))) (g (u i)) =
    edist (f (u' (i + 1))) (f (u' i)) by rw [hfeq, hfeq]).trans_le
    (eVariationOn.sum_le ((monotone_clampIccExt haA hAB hBb).comp hu) fun _ ↦ Set.mem_univ _)

/-- Discrete total variation of initial cell densities is bounded by
`eVariationOn ρbar Set.univ`. -/
theorem ftlDiscreteTV_init_le_eVariationOn_Icc {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} {ρbar : ℝ → ℝ} {a b : ℝ}
    (hx₀ : StrictMono x₀) (ha : a ≤ x₀ 0) (hb : x₀ ⟨n, Nat.lt_succ_self n⟩ ≤ b)
    (hsupp : ∀ z ∉ Set.Icc a b, ρbar z = 0) (hρ_int : Integrable ρbar volume)
    (havg : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρbar z = w i) :
    ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity w x₀)) ≤ eVariationOn ρbar Set.univ := by
  let A := x₀ 0; let B := x₀ ⟨n, Nat.lt_succ_self n⟩
  let ρ' : ℝ → ℝ := fun z ↦ if z ∈ Set.Icc A B then ρbar z else 0
  have hρ'_int : Integrable ρ' volume := by
    rw [show ρ' = (Set.Icc A B).indicator ρbar by ext z; simp [ρ', Set.indicator_apply]]
    exact hρ_int.indicator measurableSet_Icc
  exact (ftlDiscreteTV_init_le_eVariationOn hn hx₀ (ρbar := ρ') (fun _ hz ↦ ite_eq_right hz)
    hρ'_int.integrableOn fun i ↦ by
      have hle := (hx₀ i.castSucc_lt_succ).le
      rw [intervalIntegral.integral_of_le hle, ← havg i, intervalIntegral.integral_of_le hle]
      exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ite_eq_left
        ⟨(hx₀.monotone (Fin.zero_le _)).trans hz.1.le,
          hz.2.trans (hx₀.monotone (Nat.le_of_lt_succ i.succ.isLt))⟩).trans
    (eVariationOn_indicator_Icc_le ha (hx₀.monotone (Fin.zero_le _)) hb hsupp)

/-- Lipschitz bound on `[0, M]` for Kružkov's scalar entropy flux `kruzkovFlux f k`. -/
lemma abs_kruzkovFlux_sub_le_Icc {f : ℝ → ℝ} {M L : ℝ}
    (hL : ∀ a ∈ Set.Icc 0 M, ∀ b ∈ Set.Icc 0 M, |f a - f b| ≤ L * |a - b|)
    (k : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc 0 M) (hv : v ∈ Set.Icc 0 M) :
    |kruzkovFlux f k u - kruzkovFlux f k v| ≤ L * |u - v| := by
  rw [kruzkovFlux_apply, kruzkovFlux_apply]; by_cases hku : k ≤ u <;> by_cases hkv : k ≤ v
  · rw [ite_eq_left hku, ite_eq_left hkv, sub_sub_sub_cancel_right]; exact hL u hu v hv
  · have hvk : v < k := not_le.mp hkv
    have hk : k ∈ Set.Icc 0 M := ⟨hv.1.trans hvk.le, hku.trans hu.2⟩
    rw [ite_eq_left hku, ite_eq_right hkv,
      show f u - f k - (f k - f v) = (f u - f k) + (f v - f k) by ring]
    calc _ ≤ |f u - f k| + |f v - f k| := abs_add_le _ _
      _ ≤ L * |u - k| + L * |v - k| := add_le_add (hL u hu k hk) (hL v hv k hk)
      _ = L * |u - v| := by rw [abs_of_nonneg (sub_nonneg.mpr hku),
          abs_of_neg (sub_neg.mpr hvk), abs_of_pos (sub_pos.mpr (hvk.trans_le hku))]; ring
  · have huk : u < k := not_le.mp hku
    have hk : k ∈ Set.Icc 0 M := ⟨hu.1.trans huk.le, hkv.trans hv.2⟩
    rw [ite_eq_right hku, ite_eq_left hkv,
      show f k - f u - (f v - f k) = (f k - f u) + (f k - f v) by ring]
    calc _ ≤ |f k - f u| + |f k - f v| := abs_add_le _ _
      _ ≤ L * |k - u| + L * |k - v| := add_le_add (hL k hk u hu) (hL k hk v hv)
      _ = L * |u - v| := by rw [abs_of_pos (sub_pos.mpr huk),
          abs_of_nonpos (sub_nonpos.mpr hkv), abs_of_neg (sub_neg.mpr (huk.trans_le hkv))]; ring
  · rw [ite_eq_right hku, ite_eq_right hkv, show f k - f u - (f k - f v) = -(f u - f v) by ring,
      abs_neg]; exact hL u hu v hv

/-- Two integrable functions on `ℝ` with identical cumulative density functions `cdfDensity` agree
a.e. with respect to Lebesgue measure. -/
lemma ae_eq_of_cdfDensity_eq {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hcdf : ∀ x, cdfDensity f x = cdfDensity g x) : f =ᵐ[volume] g := by
  have hint : ∀ x, ∫ y in (0 : ℝ)..x, (f y - g y) = 0 := fun x ↦ by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable,
      ← cdfDensity_sub_cdfDensity hf 0 x, ← cdfDensity_sub_cdfDensity hg 0 x, hcdf x, hcdf 0]
    ring
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (hf.sub hg).locallyIntegrable]
    with x hx
  have hx0 : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, (f y - g y)) 0 x := by
    simpa only [hint] using hasDerivAt_const x (0 : ℝ)
  exact sub_eq_zero.mp ((hx 0).unique hx0)

/-- Space-time `L^1` integrability of `|f - g|` on `(0, T] × ℝ` for jointly measurable functions
taking values in `[0, M]` and supported within the cone `x ∈ [a + c t, b + d t]`. -/
lemma integrableOn_abs_sub_Ioc_prod_of_supp {f g : ℝ → ℝ → ℝ} {a b c d M T : ℝ}
    (hf_m : Measurable (Function.uncurry f)) (hg_m : Measurable (Function.uncurry g))
    (hf_mem : ∀ t ≥ 0, ∀ z, 0 ≤ f t z ∧ f t z ≤ M)
    (hg_mem : ∀ t ≥ 0, ∀ z, 0 ≤ g t z ∧ g t z ≤ M)
    (hf_supp : ∀ t ≥ 0, ∀ z ∉ Set.Icc (a + c * t) (b + d * t), f t z = 0)
    (hg_supp : ∀ t ≥ 0, ∀ z ∉ Set.Icc (a + c * t) (b + d * t), g t z = 0) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |f p.1 p.2 - g p.1 p.2|) (Set.Ioc 0 T ×ˢ Set.univ)
      volume := by
  let R_T : ℝ := max (|a| + |c| * max T 0) (|b| + |d| * max T 0) + 1
  let S_box : Set (ℝ × ℝ) := Set.Ioc 0 T ×ˢ Set.Icc (-R_T) R_T
  have hS_comp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (-R_T) R_T) :=
    isCompact_Icc.prod isCompact_Icc
  have hm_meas : Measurable (fun p : ℝ × ℝ ↦ |f p.1 p.2 - g p.1 p.2|) :=
    continuous_abs.measurable.comp (hf_m.sub hg_m)
  have hsub : IntegrableOn (fun _ : ℝ × ℝ ↦ 2 * M) S_box volume :=
    (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
  have hbox_int : Integrable (S_box.indicator fun _ : ℝ × ℝ ↦ 2 * M) volume :=
    hsub.integrable_indicator (measurableSet_Ioc.prod measurableSet_Icc)
  refine hbox_int.integrableOn.mono'
    (hm_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  by_cases hps : p ∈ S_box
  · rw [Set.indicator_of_mem hps, Real.norm_eq_abs, abs_abs]
    have hf_bd := hf_mem p.1 hp.1.1.le p.2
    have hg_bd := hg_mem p.1 hp.1.1.le p.2
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hf_bd.1, abs_of_nonneg hg_bd.1]; linarith [hf_bd.2, hg_bd.2])
  · have hz_not : p.2 ∉ Set.Icc (-R_T) R_T := fun hm ↦ hps ⟨hp.1, hm⟩
    have hr : p.2 ∉ Set.Icc (a + c * p.1) (b + d * p.1) := fun hm ↦ by
      apply hz_not
      have hml := le_max_left (|a| + |c| * max T 0) (|b| + |d| * max T 0)
      have hmr := le_max_right (|a| + |c| * max T 0) (|b| + |d| * max T 0)
      have h1 : |a + c * p.1| ≤ R_T := by
        calc |a + c * p.1| ≤ |a| + |c * p.1| := abs_add_le _ _
          _ = |a| + |c| * p.1 := by rw [abs_mul, abs_of_nonneg hp.1.1.le]
          _ ≤ |a| + |c| * max T 0 := by gcongr; exact hp.1.2.trans (le_max_left _ _)
          _ ≤ R_T := by dsimp only [R_T]; linarith
      have h2 : |b + d * p.1| ≤ R_T := by
        calc |b + d * p.1| ≤ |b| + |d * p.1| := abs_add_le _ _
          _ = |b| + |d| * p.1 := by rw [abs_mul, abs_of_nonneg hp.1.1.le]
          _ ≤ |b| + |d| * max T 0 := by gcongr; exact hp.1.2.trans (le_max_left _ _)
          _ ≤ R_T := by dsimp only [R_T]; linarith
      exact ⟨by linarith [(abs_le.mp h1).1, hm.1], by linarith [(abs_le.mp h2).2, hm.2]⟩
    rw [Set.indicator_of_notMem hps, hf_supp p.1 hp.1.1.le p.2 hr,
      hg_supp p.1 hp.1.1.le p.2 hr, sub_self, abs_zero, norm_zero]

/-- Fubini strip bound `∫_{(0, T] × ℝ} h ≤ T * B` from uniform-in-time slice bounds
`∫_ℝ h(t, z) dz ≤ B` for `t ∈ [0, T]`. -/
lemma setIntegral_Ioc_prod_le_mul {h : ℝ → ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Set.Ioc 0 T ×ˢ Set.univ) volume)
    (hslice : ∀ t ∈ Set.Icc 0 T, ∫ z, h t z ≤ B) :
    ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, h p.1 p.2 ≤ T * B := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict (Set.univ : Set ℝ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
  have h1 : ∫ p in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ), h p.1 p.2 =
      ∫ p, h p.1 p.2 ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod
        (volume.restrict (Set.univ : Set ℝ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod' : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
    simpa only [Measure.restrict_univ] using hprod
  rw [h1, integral_prod _ hprod]
  simp only [Measure.restrict_univ]
  calc ∫ t in Set.Ioc (0 : ℝ) T, ∫ z, h t z
      ≤ ∫ _ in Set.Ioc (0 : ℝ) T, B :=
        setIntegral_mono_on hprod'.integral_prod_left
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦
            hslice t ⟨ht.1.le, ht.2⟩
    _ = T * B := by
        rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hT, smul_eq_mul]

/-- Cantor diagonal subsequence extraction for a doubly indexed sequence `F : ℕ → ℕ → ℝ → ℝ`
admitting pointwise convergent subsequences at each level `j`. -/
lemma exists_diagonal_subseq {F : ℕ → ℕ → ℝ → ℝ}
    (hstep : ∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ,
        ∀ z, Tendsto (fun k ↦ F (φ (ψ k)) j z) atTop (𝓝 (g z))) :
    ∃ (σ : ℕ → ℕ) (g : ℕ → ℝ → ℝ), StrictMono σ ∧
      ∀ j z, Tendsto (fun k ↦ F (σ k) j z) atTop (𝓝 (g j z)) := by
  classical
  let step : ℕ → Σ' (φ : ℕ → ℕ), StrictMono φ :=
    Nat.rec ⟨id, strictMono_id⟩ fun j p ↦
      let h := hstep j p.1 p.2
      ⟨p.1 ∘ h.choose, p.2.comp h.choose_spec.1⟩
  let σ : ℕ → ℕ := fun k ↦ (step k).1 k
  have hσ_succ : ∀ k, σ k < σ (k + 1) := fun k ↦ by
    let h := hstep k (step k).1 (step k).2
    change (step k).1 k < (step k).1 (h.choose (k + 1))
    exact (step k).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (h.choose_spec.1.id_le (k + 1)))
  have htail : ∀ j d k, ∃ m ≥ k, (step (j + d)).1 k = (step j).1 m := by
    intro j d; induction d with
    | zero => intro k; exact ⟨k, le_rfl, rfl⟩
    | succ d ih =>
      intro k; let h := hstep (j + d) (step (j + d)).1 (step (j + d)).2
      obtain ⟨m, hm1, hm2⟩ := ih (h.choose k)
      exact ⟨m, (h.choose_spec.1.id_le k).trans hm1, hm2⟩
  refine ⟨σ, fun j ↦ (hstep j (step j).1 (step j).2).choose_spec.2.choose,
    strictMono_nat_of_lt_succ hσ_succ, fun j z ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    ((hstep j (step j).1 (step j).2).choose_spec.2.choose_spec z) ε hε
  refine ⟨max (j + 1) K₀, fun k hk ↦ ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_left (j + 1) K₀).trans hk)
  obtain ⟨m, hm1, hm2⟩ := htail (j + 1) d k
  have hσ_eq : σ k = (step (j + 1)).1 m := by
    have h_step_k : σ k = (step (j + 1 + d)).1 k := by
      dsimp only [σ]; exact congrArg (fun t ↦ (step t).1 k) hd
    exact h_step_k.trans hm2
  rw [hσ_eq]; exact hK₀ m ((le_max_right (j + 1) K₀).trans (hk.trans hm1))

end Helpers

/-! ### 2. Discrete Kružkov Entropy Inequality -/

section DiscreteKruzkov

private def ftlExtCell {n : ℕ} (ρ : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if h : 1 ≤ k.val ∧ k.val ≤ n then ρ ⟨k.val - 1, by omega⟩ else 0

private lemma ftlExtCell_zero {n : ℕ} (ρ : Fin n → ℝ) : ftlExtCell ρ 0 = 0 := by simp [ftlExtCell]

private lemma ftlExtCell_last {n : ℕ} (ρ : Fin n → ℝ) :
    ftlExtCell ρ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = 0 := by simp [ftlExtCell]

private lemma ftlExtCell_val {n : ℕ} (ρ : Fin n → ℝ) {k : Fin (n + 2)}
    (h1 : 1 ≤ k.val) (h2 : k.val ≤ n) : ftlExtCell ρ k = ρ ⟨k.val - 1, by omega⟩ := by
  unfold ftlExtCell; rw [dite_eq_left ⟨h1, h2⟩]

@[simp]
private lemma ftlExtCell_castSucc_succ {n : ℕ} (ρ : Fin n → ℝ) (i : Fin n) :
    ftlExtCell ρ i.castSucc.succ = ρ i := by
  rw [ftlExtCell_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
    (by simp [Fin.val_castSucc, Fin.val_succ])]; rfl

private lemma ftlDiscreteTV_eq_sum_ftlExtCell {n : ℕ} (ρ : Fin n → ℝ) :
    ftlDiscreteTV ρ = ∑ j : Fin (n + 1), |ftlExtCell ρ j.succ - ftlExtCell ρ j.castSucc| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ftlDiscreteTV_zero, ftlExtCell]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h0 : ftlExtCell ρ (0 : Fin (m + 2)).castSucc = 0 := ftlExtCell_zero ρ
    have h1 : ftlExtCell ρ (0 : Fin (m + 2)).succ = ρ ⟨0, hn⟩ := by
      rw [ftlExtCell_val ρ (by simp) (by simp)]; exact congrArg ρ (Fin.ext (by simp))
    have hl1 : ftlExtCell ρ (Fin.last m).succ.succ = 0 := by
      rw [show (Fin.last m).succ.succ = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ from Fin.ext (by simp),
        ftlExtCell_last]
    have hl0 : ftlExtCell ρ (Fin.last m).succ.castSucc = ρ ⟨m, Nat.lt_succ_self m⟩ := by
      rw [ftlExtCell_val ρ (by simp) (by simp)]; exact congrArg ρ (Fin.ext (by simp))
    have hmid : (∑ i : Fin (m + 1 - 1), |ρ ⟨i.val + 1, by omega⟩ - ρ ⟨i.val, by omega⟩|) =
        ∑ x : Fin m, |ftlExtCell ρ x.castSucc.succ.succ -
          ftlExtCell ρ x.castSucc.succ.castSucc| := Finset.sum_congr rfl fun i _ ↦ by
      rw [ftlExtCell_val ρ (by simp [Fin.val_castSucc, Fin.val_succ])
          (by simp [Fin.val_castSucc, Fin.val_succ]), ftlExtCell_val ρ
          (by simp [Fin.val_castSucc, Fin.val_succ]) (by simp [Fin.val_castSucc, Fin.val_succ])]
      congr 2
    rw [ftlDiscreteTV_def, dite_eq_left hn, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      h0, h1, hl1, hl0, sub_zero, zero_sub, abs_neg,
      show (⟨m.succ - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp),
      hmid]; ring

private lemma measurable_sign_sub (k : ℝ) : Measurable (fun s : ℝ ↦ Real.sign (s - k)) := by
  rw [show (fun s : ℝ ↦ Real.sign (s - k)) =
      fun s ↦ if s - k < 0 then -1 else if 0 < s - k then 1 else 0 from funext fun s ↦ by
    rcases lt_trichotomy (s - k) 0 with h | h | h
    · simp [Real.sign_of_neg h, h]
    · simp [h]
    · simp [Real.sign_of_pos h, not_lt.mpr h.le, h]]
  exact Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const
      (measurable_id.sub measurable_const)) measurable_const measurable_const)

private lemma intervalIntegral_zero_sign_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (k u : ℝ) :
    ∫ s in (0 : ℝ)..u, Real.sign (s - k) * deriv f s = kruzkovFlux f k u - kruzkovFlux f k 0 := by
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun s ↦ Real.sign (s - k) * deriv f s)
      volume p q := fun p q ↦ ((hf.continuous_deriv le_rfl).abs.intervalIntegrable p q).mono_fun
    ((measurable_sign_sub k).mul (hf.continuous_deriv le_rfl).measurable).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        rcases lt_trichotomy (s - k) 0 with h | h | h <;>
          simp [*, Real.sign_of_neg, Real.sign_of_pos]))
  have hka : ∀ a : ℝ, ∫ s in k..a, Real.sign (s - k) * deriv f s = kruzkovFlux f k a := fun a ↦ by
    rcases le_or_gt k a with hka | hak
    · rw [kruzkovFlux_apply, ite_eq_left hka, intervalIntegral.integral_of_le hka,
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [Real.sign_of_pos (sub_pos.mpr hs.1), one_mul], ← intervalIntegral.integral_of_le hka]
      exact intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hf.differentiable one_ne_zero s)
        ((hf.continuous_deriv le_rfl).intervalIntegrable k a)
    · rw [kruzkovFlux_apply, ite_eq_right (not_le.mpr hak), intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hak.le, setIntegral_congr_ae measurableSet_Ioc (by
          filter_upwards [volume.ae_ne k] with s hne hs
          rw [Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_ne hs.2 hne)), neg_one_mul]),
        ← intervalIntegral.integral_of_le hak.le, intervalIntegral.integral_neg,
        intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hf.differentiable one_ne_zero s)
          ((hf.continuous_deriv le_rfl).intervalIntegrable a k)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 k) (hint k u),
    intervalIntegral.integral_symm k 0, hka 0, hka u]; ring

private lemma ftlJumpTerm_nonneg {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt_eq : Set.EqOn vExt v (Set.Ici 0)) (k : ℝ) {rPrev rCurr : ℝ}
    (hrPrev : 0 ≤ rPrev) (hrCurr : 0 ≤ rCurr) :
    0 ≤ (|rCurr - k| - |rPrev - k|) * v rCurr +
      (kruzkovFlux (fun r ↦ r * vExt r) k rPrev - kruzkovFlux (fun r ↦ r * vExt r) k rCurr) +
      Real.sign (rPrev - k) * rPrev * (v rCurr - v rPrev) := by
  let f : ℝ → ℝ := fun r ↦ r * vExt r
  have habs : ∀ a b : ℝ, |a - b| = Real.sign (a - b) * (a - b) := fun a b ↦ by
    rcases lt_trichotomy (a - b) 0 with h | h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; ring
    · rw [h, abs_zero, mul_zero]
    · rw [abs_of_pos h, Real.sign_of_pos h, one_mul]
  have hflux : ∀ r : ℝ, kruzkovFlux f k r = Real.sign (r - k) * (f r - f k) := fun r ↦ by
    rw [kruzkovFlux_apply]; rcases lt_trichotomy r k with h | rfl | h
    · rw [ite_eq_right (not_le.mpr h), Real.sign_of_neg (sub_neg.mpr h)]; ring
    · simp
    · rw [ite_eq_left h.le, Real.sign_of_pos (sub_pos.mpr h), one_mul]
  rw [show (|rCurr - k| - |rPrev - k|) * v rCurr + (kruzkovFlux f k rPrev - kruzkovFlux f k rCurr) +
      Real.sign (rPrev - k) * rPrev * (v rCurr - v rPrev) =
      (Real.sign (rPrev - k) - Real.sign (rCurr - k)) * (k * v rCurr - f k) by
    rw [habs rCurr k, habs rPrev k, hflux rPrev, hflux rCurr,
      show f rPrev = rPrev * v rPrev by simp [f, hvExt_eq hrPrev],
      show f rCurr = rCurr * v rCurr by simp [f, hvExt_eq hrCurr]]; ring]
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [Real.sign_of_pos (by linarith : 0 < rPrev - k),
      Real.sign_of_pos (by linarith : 0 < rCurr - k), sub_self, zero_mul]
  · rw [show f k = k * v k by simp [f, hvExt_eq hk0],
      show k * v rCurr - k * v k = k * (v rCurr - v k) by ring]
    rcases lt_trichotomy rCurr k with hlt | rfl | hgt
    · have hsp : -1 ≤ Real.sign (rPrev - k) := by
        rcases lt_trichotomy (rPrev - k) 0 with h | h | h <;>
          simp [*, Real.sign_of_neg, Real.sign_of_pos]
      rw [Real.sign_of_neg (sub_neg.mpr hlt)]
      exact mul_nonneg (by linarith)
        (mul_nonneg hk0 (by linarith [hv.antitoneOn hrCurr hk0 hlt.le]))
    · simp
    · have hsp : Real.sign (rPrev - k) ≤ 1 := by
        rcases lt_trichotomy (rPrev - k) 0 with h | h | h <;>
          simp [*, Real.sign_of_neg, Real.sign_of_pos]
      rw [Real.sign_of_pos (sub_pos.mpr hgt)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos hk0 (by linarith [hv.antitoneOn hk0 hrCurr hgt.le]))

private lemma sum_ftlCell_telescope {n : ℕ} (ρVec : Fin n → ℝ) (a : ℝ → ℝ) (ha0 : a 0 = 0)
    (b : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, a (ρVec i) * (b i.succ - b i.castSucc) =
      ∑ k : Fin (n + 1), (a (ftlExtCell ρVec k.castSucc) - a (ftlExtCell ρVec k.succ)) * b k := by
  have hs1 : ∑ i : Fin n, a (ρVec i) * b i.succ =
      ∑ k : Fin (n + 1), a (ftlExtCell ρVec k.castSucc) * b k := by
    rw [Fin.sum_univ_succ, show (0 : Fin (n + 1)).castSucc = 0 from rfl, ftlExtCell_zero, ha0,
      zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ, ftlExtCell_castSucc_succ]
  have hs2 : ∑ i : Fin n, a (ρVec i) * b i.castSucc =
      ∑ k : Fin (n + 1), a (ftlExtCell ρVec k.succ) * b k := by
    rw [Fin.sum_univ_castSucc, show (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      from Fin.ext (by simp), ftlExtCell_last, ha0, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ftlExtCell_castSucc_succ]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hs1, hs2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_intervalIntegral_cells {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {g : ℝ → ℝ} (hg : ∀ i : Fin n, IntervalIntegrable g volume (x i.castSucc) (x i.succ)) :
    ∑ i : Fin n, ∫ z in x i.castSucc..x i.succ, g z =
      ∫ z in x 0..x ⟨n, Nat.lt_succ_self n⟩, g z := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun _ _ h ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr h)) fun i ↦ hg i.castSucc
    have hcast : ∑ i : Fin m, ∫ z in x i.castSucc.castSucc..x i.castSucc.succ, g z =
        ∑ i : Fin m, ∫ z in x i.castSucc.castSucc..x i.succ.castSucc, g z :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    change (∑ i : Fin m, ∫ z in x i.castSucc.castSucc..x i.castSucc.succ, g z) +
        ∫ z in x (Fin.last m).castSucc..x (Fin.last m).succ, g z = _
    rw [hcast, hih]
    have h1 : IntervalIntegrable g volume (x 0) (x (Fin.last m).castSucc) := by
      have hm : ∀ k : ℕ, (hk : k ≤ m) → IntervalIntegrable g volume (x 0) (x ⟨k, by omega⟩) :=
        fun k ↦ by induction k with
        | zero => intro _; simp
        | succ k' ihk => intro hk; exact (ihk (Nat.le_of_succ_le hk)).trans (hg ⟨k', by omega⟩)
      exact hm m le_rfl
    exact intervalIntegral.integral_add_adjacent_intervals h1 (hg (Fin.last m))

private lemma hasDerivAt_ftlTraj_ext {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ j, 0 < w j)
    (hx₀ : StrictMono x₀) {t : ℝ} (ht : 0 ≤ t) (k : Fin (n + 1)) :
    HasDerivAt (fun τ ↦ ftlTraj v vMax w x₀ τ k)
      (v (ftlExtCell (ftlDiscreteDensity w (ftlTraj v vMax w x₀ t)) k.succ)) t := by
  by_cases hk : k.val < n
  · let i : Fin n := ⟨k.val, hk⟩
    rw [show ftlExtCell (ftlDiscreteDensity w (ftlTraj v vMax w x₀ t)) k.succ =
        ftlDiscreteDensity w (ftlTraj v vMax w x₀ t) i by
      rw [show k.succ = i.castSucc.succ from rfl, ftlExtCell_castSucc_succ],
      show k = i.castSucc from Fin.ext rfl]
    exact hasDerivAt_ftlTraj_follower hv hw hx₀ ht i
  · have hklt := k.isLt
    have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show k.val = n by omega)
    rw [show k.succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext (by simp [hkeq]),
      ftlExtCell_last, hv.zero_eq, hkeq]; exact hasDerivAt_ftlTraj_leader v vMax w x₀ t

private lemma ftlExtCell_succ_succ_eq_if {n : ℕ} (ρVec : Fin n → ℝ) (v : ℝ → ℝ)
    (vMax : ℝ) (hv0 : v 0 = vMax) (i : Fin n) :
    v (ftlExtCell ρVec i.succ.succ) =
      if h : i.val + 1 < n then v (ρVec ⟨i.val + 1, h⟩) else vMax := by
  by_cases h : i.val + 1 < n
  · rw [dite_eq_left h, ftlExtCell_val ρVec (by simp [Fin.val_succ])
      (by simp [Fin.val_succ]; omega)]
    exact congrArg v (congrArg ρVec (Fin.ext (by simp [Fin.val_succ])))
  · rw [dite_eq_right h, show i.succ.succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext (by
      have hi := i.isLt; simp [Fin.val_succ]; omega), ftlExtCell_last, hv0]

private lemma sum_ftlCell_shift_succ {n : ℕ} (ρVec : Fin n → ℝ) (g : ℝ → Fin (n + 1) → ℝ)
    (hg0 : g 0 = 0) :
    ∑ i : Fin n, g (ρVec i) i.succ = ∑ k : Fin (n + 1), g (ftlExtCell ρVec k.castSucc) k := by
  rw [Fin.sum_univ_succ, show (0 : Fin (n + 1)).castSucc = 0 from rfl,
    ftlExtCell_zero, hg0, Pi.zero_apply, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ, ftlExtCell_castSucc_succ]

/-- Partial derivative in the spatial coordinate `y ↦ φ (p.1, y)` of a `C^1` function on
`ℝ × ℝ`. -/
lemma hasDerivAt_snd_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 := by
  change HasDerivAt (φ ∘ fun y ↦ (p.1, y)) (fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))) p.2
  have h1 := ((hφ1.differentiable one_ne_zero p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
  convert h1 using 1; simp

private lemma continuousOn_ftlExtCell {n : ℕ} {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (m : Fin (n + 2)) :
    ContinuousOn (fun τ ↦ ftlExtCell (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)) m)
      (Set.Icc t₁ t₂) := by
  let x := ftlTraj v vMax w x₀; rcases eq_or_ne m.val 0 with hm0 | hm0
  · simp [show m = 0 from Fin.ext hm0, ftlExtCell_zero, continuousOn_const]
  · rcases le_or_gt m.val n with hmn | hmn
    · rw [show (fun τ ↦ ftlExtCell (ftlDiscreteDensity w (x τ)) m) =
          fun τ ↦ ftlDiscreteDensity w (x τ) ⟨m.val - 1, by omega⟩ from
        funext fun τ ↦ ftlExtCell_val _ (Nat.pos_of_ne_zero hm0) hmn]
      exact ContinuousOn.div continuousOn_const
        ((((continuous_apply _).comp (continuous_ftlTraj v vMax w x₀)).continuousOn).sub
          (((continuous_apply _).comp (continuous_ftlTraj v vMax w x₀)).continuousOn))
        fun τ hτ ↦ (sub_pos.mpr
          (strictMono_ftlTraj hv hw hx₀ (ht₁.trans_le hτ.1).le Fin.castSucc_lt_succ)).ne'
    · have hm_val : m.val = n + 1 := by have := m.isLt; omega
      simp [show m = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext hm_val,
        ftlExtCell_last, continuousOn_const]

private lemma ftlExtCell_mem_Icc {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {τ : ℝ} (hτ : 0 ≤ τ) (m : Fin (n + 2)) :
    ftlExtCell (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)) m ∈
      Set.Icc 0 (ftlMaxInitialDensity hn w x₀) := by
  have hM := ftlMaxInitialDensity_pos hn hw hx₀; rcases eq_or_ne m.val 0 with hm0 | hm0
  · simp [show m = 0 from Fin.ext hm0, ftlExtCell_zero, hM.le]
  · rcases le_or_gt m.val n with hmn | hmn
    · rw [ftlExtCell_val _ (Nat.pos_of_ne_zero hm0) hmn]
      exact ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ _).le,
        ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ _⟩
    · have hm_val : m.val = n + 1 := by have := m.isLt; omega
      simp [show m = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ from Fin.ext hm_val,
        ftlExtCell_last, hM.le]

/-- Global space-time integrability of the paired entropy/entropy-flux test integrand
`η(ρ_n) ∂_t φ + q(ρ_n) ∂_x φ` for a compactly supported `C_c^∞((0, ∞) × ℝ)` test function `φ`. -/
lemma integrable_ftl_kruzkov_pair {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} (hv : IsFtLVelocity v vMax)
    (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi 0 ×ˢ Set.univ) φ)
    {η q : ℝ → ℝ} (hη : ContinuousOn η (Set.Icc 0 (ftlMaxInitialDensity hn w x₀)))
    (hη_m : Measurable η) (hq : ContinuousOn q (Set.Icc 0 (ftlMaxInitialDensity hn w x₀)))
    (hq_m : Measurable q) :
    Integrable (fun p : ℝ × ℝ ↦
      η (ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      q (ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)
      volume := by
  let M := ftlMaxInitialDensity hn w x₀
  let ρ := fun t z ↦ ftlEulerianDensity w (ftlTraj v vMax w x₀ t) z
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hφt_eq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
  have hφx_eq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
      fun p ↦ fderiv ℝ φ p (0, 1) := funext fun p ↦ (hasDerivAt_snd_of_contDiff hφ1 p).deriv
  have hφt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [hφt_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hφx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [hφx_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hts_c := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  obtain ⟨Mt, hMt⟩ := hts_c.exists_bound_of_continuousOn hφt_c.continuousOn
  obtain ⟨Mx, hMx⟩ := hts_c.exists_bound_of_continuousOn hφx_c.continuousOn
  let C : ℝ := max Mη 0 * max Mt 0 + max Mq 0 * max Mx 0; have hC : 0 ≤ C := by positivity
  refine ((integrableOn_const (hs := hts_c.measure_lt_top.ne) (C := C)).integrable_indicator
    hts_c.measurableSet).mono (((hη_m.comp (measurable_ftlEulerianDensity v vMax w x₀)).mul
      hφt_c.measurable).add ((hq_m.comp (measurable_ftlEulerianDensity v vMax w x₀)).mul
      hφx_c.measurable)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC) _)]
  by_cases hp : p ∈ tsupport φ
  · rw [indicator_of_mem hp]
    have hp1 : 0 ≤ p.1 := (hφ.isSmoothCompactTestOn.tsupport_subset hp).1.le
    have hρ_mem : ρ p.1 p.2 ∈ Set.Icc 0 M :=
      ⟨ftlEulerianDensity_nonneg (fun j ↦ (hw j).le) (strictMono_ftlTraj hv hw hx₀ hp1).monotone
          p.2, ftlEulerianDensity_ftlTraj_le hn hv hw hx₀ hp1 p.2⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    · exact mul_le_mul ((hMη _ hρ_mem).trans (le_max_left _ _))
        ((hMt p hp).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · exact mul_le_mul ((hMq _ hρ_mem).trans (le_max_left _ _))
        ((hMx p hp).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  · rw [indicator_of_notMem hp]; have hf0 := fderiv_eq_zero_of_notMem_tsupport hp
    simp [show deriv (fun s ↦ φ (s, p.2)) p.1 = 0 by rw [congrFun hφt_eq p, hf0]; simp,
      show deriv (fun y ↦ φ (p.1, y)) p.2 = 0 by rw [congrFun hφx_eq p, hf0]; simp]

private lemma ftlSmoothEntropy_identity {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ}
    (hv : IsFtLVelocity v vMax) (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi 0 ×ˢ Set.univ) φ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hφ_sub : tsupport φ ⊆ Set.Ioo t₁ t₂ ×ˢ Set.univ)
    {η q : ℝ → ℝ} (hη1 : ContDiff ℝ 1 η) (hη_0 : η 0 = 0)
    (hq_cont : Continuous q) (hq_0 : q 0 = 0) :
    let x := ftlTraj v vMax w x₀; let ρd := fun τ ↦ ftlDiscreteDensity w (x τ)
    let ρ := fun τ z ↦ ftlEulerianDensity w (x τ) z
    let J := fun τ (k : Fin (n + 1)) ↦
      (η (ftlExtCell (ρd τ) k.succ) - η (ftlExtCell (ρd τ) k.castSucc)) *
          v (ftlExtCell (ρd τ) k.succ) +
        (q (ftlExtCell (ρd τ) k.castSucc) - q (ftlExtCell (ρd τ) k.succ)) +
        deriv η (ftlExtCell (ρd τ) k.castSucc) * ftlExtCell (ρd τ) k.castSucc *
          (v (ftlExtCell (ρd τ) k.succ) - v (ftlExtCell (ρd τ) k.castSucc))
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          q (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      (∫ τ in t₁..t₂, ∑ i : Fin n,
        deriv η (ρd τ i) * ρd τ i * (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) *
          ((x τ i.succ - x τ i.castSucc)⁻¹ *
            (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))) +
      ∫ τ in t₁..t₂, ∑ k : Fin (n + 1), J τ k * φ (τ, x τ k) := by
  intro x ρd ρ J; have hφ_cd := hφ.isSmoothCompactTestOn.contDiff
  have hφ1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  have hφt_eq : φt = fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
  have hφx_eq : φx = fun p ↦ fderiv ℝ φ p (0, 1) :=
    funext fun p ↦ (hasDerivAt_snd_of_contDiff hφ1 p).deriv
  have hφt_cd : ContDiff ℝ 1 φt := by
    rw [hφt_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff).comp
      ((hφ_cd.of_le (by simp) : ContDiff ℝ 2 φ).fderiv_right (by norm_num))
  have hφt_cont := hφt_cd.continuous; have hφx_cont : Continuous φx := by rw [hφx_eq]; fun_prop
  have hφ_zero_not : ∀ p ∉ Set.Ioo t₁ t₂ ×ˢ Set.univ, φ p = 0 ∧ φt p = 0 ∧ φx p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun hm ↦ hp (hφ_sub hm)
    have hf0 := fderiv_eq_zero_of_notMem_tsupport hnot
    exact ⟨eq_zero_of_notMem_tsupport hnot,
      by rw [congrFun hφt_eq p, hf0]; simp, by rw [congrFun hφx_eq p, hf0]; simp⟩
  have hG_int := integrable_ftl_kruzkov_pair hn hv hw hx₀ hφ
    hη1.continuous.continuousOn hη1.continuous.measurable hq_cont.continuousOn hq_cont.measurable
  have hLHS_fubini :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (η (ρ p.1 p.2) * φt p + q (ρ p.1 p.2) * φx p) =
      ∫ τ in t₁..t₂, ∫ z : ℝ, (η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have h0 := hφ_zero_not p fun hm ↦ hp ⟨ht₁.trans hm.1.1, trivial⟩
        dsimp only [φt, φx] at h0 ⊢; rw [h0.2.1, h0.2.2, mul_zero, mul_zero, add_zero],
      Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc t₁ t₂) fun τ hτ ↦
        integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ by
          have h0 := hφ_zero_not (τ, z) fun hm ↦ hτ ⟨hm.1.1, hm.1.2.le⟩
          dsimp only [φt, φx] at h0 ⊢; simp [h0.2.1, h0.2.2]),
      intervalIntegral.integral_of_le ht₁₂.le]
  have hcell_split : ∀ τ ∈ Set.Icc t₁ t₂,
      ∫ z : ℝ, (η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) =
        ∑ i : Fin n, (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
          q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc))) := fun τ hτ ↦ by
    have hxτ := strictMono_ftlTraj hv hw hx₀ (ht₁.trans_le hτ.1).le
    have hout : ∀ᵐ z ∂volume, z ∉ Set.Ioc (x τ 0) (x τ ⟨n, Nat.lt_succ_self n⟩) →
        η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z) = 0 := by
      filter_upwards [volume.ae_ne (x τ 0)] with z hza hz
      dsimp only [ρ]; rw [ftlEulerianDensity_eq_zero_of_notMem_Ico hxτ.monotone fun hm ↦
        hz ⟨lt_of_le_of_ne hm.1 (Ne.symm hza), hm.2.le⟩, hη_0, hq_0]; ring
    have hi_cell : ∀ i : Fin n, IntervalIntegrable
        (fun z ↦ η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) volume
        (x τ i.castSucc) (x τ i.succ) := fun i ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hxτ i.castSucc_lt_succ).le]
      refine ((((hφt_cont.comp (continuous_const (y := τ) |>.prodMk continuous_id)).const_mul
          (η (ρd τ i))).add ((hφx_cont.comp (continuous_const (y := τ) |>.prodMk
          continuous_id)).const_mul (q (ρd τ i)))).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (x τ i.succ))] with z hz hne
      dsimp only [ρ, ρd, Pi.add_apply, Function.comp_apply, id_eq]
      rw [ftlEulerianDensity_eq_of_mem_Ico hxτ.monotone ⟨hz.1.le, lt_of_le_of_ne hz.2 hne⟩]
    rw [show ∫ z : ℝ, (η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) =
          ∫ z in x τ 0..x τ ⟨n, Nat.lt_succ_self n⟩,
            (η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) by
        rw [intervalIntegral.integral_of_le (hxτ.monotone (Fin.zero_le _)),
          setIntegral_eq_integral_of_ae_compl_eq_zero hout],
      ← sum_intervalIntegral_cells hxτ hi_cell]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hle := (hxτ i.castSucc_lt_succ).le
    have hcongr : ∫ z in x τ i.castSucc..x τ i.succ, (η (ρ τ z) * φt (τ, z) +
        q (ρ τ z) * φx (τ, z)) = ∫ z in x τ i.castSucc..x τ i.succ,
        (η (ρd τ i) * φt (τ, z) + q (ρd τ i) * φx (τ, z)) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [volume.ae_ne (x τ i.succ)] with z hne hz; dsimp only [ρ, ρd]
      rw [ftlEulerianDensity_eq_of_mem_Ico hxτ.monotone ⟨hz.1.le, lt_of_le_of_ne hz.2 hne⟩]
    have hit : IntervalIntegrable (fun z ↦ φt (τ, z)) volume (x τ i.castSucc) (x τ i.succ) :=
      (hφt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hix : IntervalIntegrable (fun z ↦ φx (τ, z)) volume (x τ i.castSucc) (x τ i.succ) :=
      (hφx_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add (hit.const_mul _) (hix.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ φ (τ, y))
        (f' := fun y ↦ φx (τ, y)) (fun z _ ↦ by
          dsimp only [φx]; rw [(hasDerivAt_snd_of_contDiff hφ1 (τ, z)).deriv]
          exact hasDerivAt_snd_of_contDiff hφ1 (τ, z)) hix]
  let Φ : Fin n → ℝ → ℝ := fun i τ ↦ η (ρd τ i) * ∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)
  let Φ' : Fin n → ℝ → ℝ := fun i τ ↦
    deriv η (ρd τ i) * (-(ρd τ i) ^ 2 / w i * (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i))) *
        (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) +
      η (ρd τ i) * (φ (τ, x τ i.succ) * v (ftlExtCell (ρd τ) i.succ.succ) -
        φ (τ, x τ i.castSucc) * v (ρd τ i) + ∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z))
  have h_mov : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ 1 g → ∀ i : Fin n,
      (∀ τ ∈ Set.Icc t₁ t₂, HasDerivAt (fun s ↦ ∫ z in x s i.castSucc..x s i.succ, g (s, z))
        (g (τ, x τ i.succ) * v (ftlExtCell (ρd τ) i.succ.succ) -
          g (τ, x τ i.castSucc) * v (ρd τ i) +
          ∫ z in x τ i.castSucc..x τ i.succ, deriv (fun s ↦ g (s, z)) τ) τ) ∧
      ContinuousOn (fun τ ↦ ∫ z in x τ i.castSucc..x τ i.succ, g (τ, z)) (Set.Icc t₁ t₂) :=
    fun hg i ↦ ⟨fun τ hτ ↦ hasDerivAt_integral_moving hg.contDiffOn (ht₁.trans_le hτ.1)
        (hasDerivAt_ftlTraj_follower hv hw hx₀ (ht₁.trans_le hτ.1).le i)
        (hasDerivAt_ftlTraj_ext hv hw hx₀ (ht₁.trans_le hτ.1).le i.succ),
      fun τ hτ ↦ (hasDerivAt_integral_moving hg.contDiffOn (ht₁.trans_le hτ.1)
        (hasDerivAt_ftlTraj_follower hv hw hx₀ (ht₁.trans_le hτ.1).le i)
        (hasDerivAt_ftlTraj_ext hv hw hx₀ (ht₁.trans_le hτ.1).le
          i.succ)).continuousAt.continuousWithinAt⟩
  have h_cx : ∀ k : Fin (n + 1), ContinuousOn (fun τ ↦ x τ k) (Set.Icc t₁ t₂) := fun k ↦
    ((continuous_apply k).comp (continuous_ftlTraj v vMax w x₀)).continuousOn
  have h_cr := continuousOn_ftlExtCell (t₂ := t₂) hv hw hx₀ ht₁
  have h_cd : ∀ i : Fin n, ContinuousOn (fun τ ↦ ρd τ i) (Set.Icc t₁ t₂) := fun i ↦ by
    simpa only [ftlExtCell_castSucc_succ] using h_cr i.castSucc.succ
  have h_cv : ∀ k : Fin (n + 2),
      ContinuousOn (fun τ ↦ v (ftlExtCell (ρd τ) k)) (Set.Icc t₁ t₂) := fun k ↦
    hv.contDiffOn.continuousOn.comp (h_cr k) fun τ hτ ↦
      (ftlExtCell_mem_Icc hn hv hw hx₀ (ht₁.trans_le hτ.1).le k).1
  have hv1_c : ∀ i : Fin n, ContinuousOn (fun τ ↦ v (ρd τ i)) (Set.Icc t₁ t₂) := fun i ↦ by
    simpa only [ftlExtCell_castSucc_succ] using h_cv i.castSucc.succ
  have hηc : ContinuousOn η Set.univ := hη1.continuous.continuousOn
  have hηdc : ContinuousOn (deriv η) Set.univ := (hη1.continuous_deriv le_rfl).continuousOn
  have hqc : ContinuousOn q Set.univ := hq_cont.continuousOn
  have hφc : ContinuousOn φ Set.univ := hφ1.continuous.continuousOn
  have hΦ'_cont : ∀ i : Fin n, ContinuousOn (Φ' i) (Set.Icc t₁ t₂) := fun i ↦
    (((hηdc.comp (h_cd i) (fun _ _ ↦ trivial)).mul (((((h_cd i).pow 2).neg).div_const
      (w i)).mul ((h_cv i.succ.succ).sub (hv1_c i)))).mul (h_mov hφ1 i).2).add
      ((hηc.comp (h_cd i) (fun _ _ ↦ trivial)).mul ((((hφc.comp (continuousOn_id.prodMk
        (h_cx i.succ)) (fun _ _ ↦ trivial)).mul (h_cv i.succ.succ)).sub ((hφc.comp
        (continuousOn_id.prodMk (h_cx i.castSucc)) (fun _ _ ↦ trivial)).mul (hv1_c i))).add
        (h_mov hφt_cd i).2))
  have hΦ'_zero : ∫ τ in t₁..t₂, ∑ i : Fin n, Φ' i τ = 0 := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (hΦ'_cont i).intervalIntegrable_of_Icc ht₁₂.le]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hbd : ∀ {s : ℝ}, (∀ z, φ (s, z) = 0) → Φ i s = 0 := fun h ↦ by
      dsimp only [Φ]; rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ))
        fun z _ ↦ h z, intervalIntegral.integral_zero, mul_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ i) (fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht₁₂.le] at hτ
        have hd_ρ : HasDerivAt (fun s ↦ ρd s i)
            (-(ρd τ i) ^ 2 / w i * (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i))) τ := by
          simpa only [ftlExtCell_succ_succ_eq_if (ρd τ) v vMax hv.zero_eq i] using
            hasDerivAt_ftlDiscreteDensity hv hw hx₀ (ht₁.trans_le hτ.1).le i
        exact ((hη1.differentiable one_ne_zero (ρd τ i)).hasDerivAt.comp τ hd_ρ).mul
          ((h_mov hφ1 i).1 τ hτ)) ((hΦ'_cont i).intervalIntegrable_of_Icc ht₁₂.le),
      hbd (fun z ↦ (hφ_zero_not _ fun hm ↦ by linarith [hm.1.2]).1),
      hbd (fun z ↦ (hφ_zero_not _ fun hm ↦ by linarith [hm.1.1]).1), sub_zero]
  have hpt_id : ∀ τ ∈ Set.Icc t₁ t₂,
      (∑ i : Fin n, (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
          q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc)))) - (∑ i : Fin n, Φ' i τ) =
      (∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
          (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
            (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))) +
        ∑ k : Fin (n + 1), J τ k * φ (τ, x τ k) := fun τ hτ ↦ by
    have hτ0 := (ht₁.trans_le hτ.1).le
    have hsub : (∑ i : Fin n, (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
          q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc)))) - (∑ i : Fin n, Φ' i τ) =
        (∑ i : Fin n, deriv η (ρd τ i) * ρd τ i * (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) *
          ((x τ i.succ - x τ i.castSucc)⁻¹ * (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)))) -
        (∑ i : Fin n, η (ρd τ i) * (φ (τ, x τ i.succ) * v (ftlExtCell (ρd τ) i.succ.succ) -
          φ (τ, x τ i.castSucc) * v (ρd τ i))) +
        ∑ i : Fin n, q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc)) := by
      rw [← Finset.sum_sub_distrib]; simp_rw [show ∀ i : Fin n,
          (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
            q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc))) - Φ' i τ =
          deriv η (ρd τ i) * ρd τ i * (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) *
              ((x τ i.succ - x τ i.castSucc)⁻¹ * (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z))) -
            η (ρd τ i) * (φ (τ, x τ i.succ) * v (ftlExtCell (ρd τ) i.succ.succ) -
              φ (τ, x τ i.castSucc) * v (ρd τ i)) +
            q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc)) from fun i ↦ by
        dsimp only [Φ']; have hwi := (hw i).ne'
        have hgne := (sub_pos.mpr (strictMono_ftlTraj hv hw hx₀ hτ0 i.castSucc_lt_succ)).ne'
        have hsq : (ρd τ i) ^ 2 / w i = ρd τ i * (x τ i.succ - x τ i.castSucc)⁻¹ := by
          dsimp only [ρd, ftlDiscreteDensity_apply]; field_simp [hwi, hgne]
        rw [show -(ρd τ i) ^ 2 / w i = -((ρd τ i) ^ 2 / w i) by ring, hsq]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hη_tel : - ∑ i : Fin n, η (ρd τ i) * (φ (τ, x τ i.succ) *
          v (ftlExtCell (ρd τ) i.succ.succ) - φ (τ, x τ i.castSucc) * v (ρd τ i)) =
        ∑ k : Fin (n + 1), (η (ftlExtCell (ρd τ) k.succ) - η (ftlExtCell (ρd τ) k.castSucc)) *
            v (ftlExtCell (ρd τ) k.succ) * φ (τ, x τ k) := by
      simp_rw [show ∀ i : Fin n, φ (τ, x τ i.succ) * v (ftlExtCell (ρd τ) i.succ.succ) -
          φ (τ, x τ i.castSucc) * v (ρd τ i) = φ (τ, x τ i.succ) *
          v (ftlExtCell (ρd τ) i.succ.succ) - φ (τ, x τ i.castSucc) *
          v (ftlExtCell (ρd τ) i.castSucc.succ) by intro i; rw [ftlExtCell_castSucc_succ]]
      rw [sum_ftlCell_telescope (ρd τ) η hη_0
        (fun k ↦ φ (τ, x τ k) * v (ftlExtCell (ρd τ) k.succ)), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h_shift := Eq.trans (Finset.sum_congr rfl fun _ _ ↦ rfl) (sum_ftlCell_shift_succ (ρd τ)
      (fun r k ↦ deriv η r * r * (v (ftlExtCell (ρd τ) k.succ) - v r) * φ (τ, x τ k))
      (by ext k; simp))
    have hsplit_avg : ∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
          (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) *
          ((x τ i.succ - x τ i.castSucc)⁻¹ * (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z))) =
        (∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
          (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
            (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))) +
        ∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
          (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * φ (τ, x τ i.succ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, hsplit_avg, sum_ftlCell_telescope (ρd τ) q hq_0 (fun k ↦ φ (τ, x τ k)),
      sub_eq_add_neg ((∑ i : Fin n, _) + ∑ i : Fin n, _), hη_tel, h_shift]
    dsimp only [J]; rw [add_assoc, add_assoc]; congr 1
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1_int : IntervalIntegrable (fun τ ↦ ∑ i : Fin n,
      (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
        q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc)))) volume t₁ t₂ :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((hηc.comp (h_cd i) (fun _ _ ↦ trivial)).mul (h_mov hφt_cd i).2).add
        ((hqc.comp (h_cd i) (fun _ _ ↦ trivial)).mul ((hφc.comp (continuousOn_id.prodMk
          (h_cx i.succ)) (fun _ _ ↦ trivial)).sub (hφc.comp (continuousOn_id.prodMk
          (h_cx i.castSucc)) (fun _ _ ↦ trivial))))).intervalIntegrable_of_Icc ht₁₂.le
  have hE_int : IntervalIntegrable (fun τ ↦ ∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
      (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) *
      ((x τ i.succ - x τ i.castSucc)⁻¹ * (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) -
        φ (τ, x τ i.succ))) volume t₁ t₂ :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((((hηdc.comp (h_cd i) (fun _ _ ↦ trivial)).mul (h_cd i)).mul ((h_cv i.succ.succ).sub
        (hv1_c i))).mul (((ContinuousOn.inv₀ ((h_cx i.succ).sub (h_cx i.castSucc)) fun τ hτ ↦
        (sub_pos.mpr (strictMono_ftlTraj hv hw hx₀ (ht₁.trans_le hτ.1).le
          i.castSucc_lt_succ)).ne').mul (h_mov hφ1 i).2).sub (hφc.comp (continuousOn_id.prodMk
          (h_cx i.succ)) (fun _ _ ↦ trivial))))).intervalIntegrable_of_Icc ht₁₂.le
  have hJ_int : IntervalIntegrable (fun τ ↦ ∑ k : Fin (n + 1), J τ k * φ (τ, x τ k))
      volume t₁ t₂ :=
    (continuousOn_finsetSum Finset.univ fun k _ ↦
      ((((hηc.comp (h_cr k.succ) (fun _ _ ↦ trivial)).sub (hηc.comp (h_cr k.castSucc)
          (fun _ _ ↦ trivial))).mul (h_cv k.succ)).add ((hqc.comp (h_cr k.castSucc)
          (fun _ _ ↦ trivial)).sub (hqc.comp (h_cr k.succ) (fun _ _ ↦ trivial)))).add
        (((hηdc.comp (h_cr k.castSucc) (fun _ _ ↦ trivial)).mul (h_cr k.castSucc)).mul
          ((h_cv k.succ).sub (h_cv k.castSucc))) |>.mul (hφc.comp (continuousOn_id.prodMk
          (h_cx k)) (fun _ _ ↦ trivial))).intervalIntegrable_of_Icc ht₁₂.le
  rw [hLHS_fubini, show ∫ τ in t₁..t₂, ∫ z : ℝ, (η (ρ τ z) * φt (τ, z) + q (ρ τ z) * φx (τ, z)) =
      ∫ τ in t₁..t₂, ∑ i : Fin n, (η (ρd τ i) * (∫ z in x τ i.castSucc..x τ i.succ, φt (τ, z)) +
        q (ρd τ i) * (φ (τ, x τ i.succ) - φ (τ, x τ i.castSucc))) from
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht₁₂.le] at hτ; exact hcell_split τ hτ,
    ← sub_zero (∫ τ in t₁..t₂, _), ← hΦ'_zero, ← intervalIntegral.integral_sub h1_int
      ((continuousOn_finsetSum Finset.univ fun i _ ↦ hΦ'_cont i).intervalIntegrable_of_Icc
        ht₁₂.le), ← intervalIntegral.integral_add hE_int hJ_int]
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [Set.uIcc_of_le ht₁₂.le] at hτ; exact hpt_id τ hτ

private def smoothAbsReg (k ε u : ℝ) : ℝ := √((u - k) ^ 2 + ε ^ 2) - √(k ^ 2 + ε ^ 2)

private def smoothFluxReg (f : ℝ → ℝ) (k ε u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, ((s - k) / √((s - k) ^ 2 + ε ^ 2)) * deriv f s

private lemma smoothAbsReg_contDiff (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothAbsReg k ε) :=
  (((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
    fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').sub
    contDiff_const).of_le le_top

private lemma hasDerivAt_smoothAbsReg (k : ℝ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (smoothAbsReg k ε) ((u - k) / √((u - k) ^ 2 + ε ^ 2)) u := by
  have hpos : 0 < (u - k) ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hrt : √((u - k) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  exact (show 1 / (2 * √((u - k) ^ 2 + ε ^ 2)) * (2 * (u - k) ^ 1 * 1) =
      (u - k) / √((u - k) ^ 2 + ε ^ 2) by field_simp) ▸
    (((Real.hasDerivAt_sqrt hpos.ne').comp u
      ((((hasDerivAt_id u).sub_const k).pow 2).add_const (ε ^ 2))).sub_const √(k ^ 2 + ε ^ 2))

private lemma abs_deriv_smoothAbsReg_le (k : ℝ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |deriv (smoothAbsReg k ε) u| ≤ 1 := by
  rw [(hasDerivAt_smoothAbsReg k hε u).deriv]
  have hrt := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg (u - k)) (sq_pos_of_pos hε))
  rw [abs_div, abs_of_pos hrt, div_le_one hrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma abs_smoothAbsReg_le (k : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {M u : ℝ} (hu : u ∈ Set.Icc 0 M) : |smoothAbsReg k ε u| ≤ M + 2 * |k| + 1 := by
  have h1 : √((u - k) ^ 2 + ε ^ 2) ≤ |u - k| + ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |u - k| + ε)]
    exact Real.sqrt_le_sqrt (by rw [← sq_abs (u - k)]; nlinarith [abs_nonneg (u - k)])
  have h2 : |k| ≤ √(k ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs k]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h3 : √(k ^ 2 + ε ^ 2) ≤ |k| + ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |k| + ε)]
    exact Real.sqrt_le_sqrt (by rw [← sq_abs k]; nlinarith [abs_nonneg k])
  have hab : |u - k| ≤ M + |k| := (abs_sub _ _).trans (by rw [abs_of_nonneg hu.1]; linarith [hu.2])
  have hM0 : 0 ≤ M := hu.1.trans hu.2; dsimp only [smoothAbsReg]; rw [abs_le]
  constructor <;> linarith [Real.sqrt_nonneg ((u - k) ^ 2 + ε ^ 2), abs_nonneg k]

private lemma continuous_smoothFluxReg {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) (k : ℝ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (smoothFluxReg f k ε) := by
  have hin : Continuous (fun s ↦ ((s - k) / √((s - k) ^ 2 + ε ^ 2)) * deriv f s) :=
    ((continuous_id.sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt) fun s ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne').mul
      (hf1.continuous_deriv le_rfl)
  exact continuous_iff_continuousAt.mpr fun u ↦ (intervalIntegral.integral_hasDerivAt_right
    (hin.intervalIntegrable _ _) (hin.stronglyMeasurableAtFilter volume (𝓝 u))
    hin.continuousAt).continuousAt

private lemma abs_smoothFluxReg_le {f : ℝ → ℝ} (k : ℝ) {ε : ℝ} (hε : 0 < ε)
    {M Mf' u : ℝ} (hu : u ∈ Set.Icc 0 M) (hMf' : ∀ s ∈ Set.Icc 0 M, |deriv f s| ≤ Mf') :
    |smoothFluxReg f k ε u| ≤ max Mf' 0 * M := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
    (C := max Mf' 0) fun s hs ↦ by
      rw [Set.uIoc_of_le hu.1] at hs; rw [Real.norm_eq_abs, abs_mul]
      have hle1 : |(s - k) / √((s - k) ^ 2 + ε ^ 2)| ≤ 1 := by
        simpa [← (hasDerivAt_smoothAbsReg k hε s).deriv] using abs_deriv_smoothAbsReg_le k hε s
      exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans
        ((hMf' s ⟨hs.1.le, hs.2.trans hu.2⟩).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hu.2 (le_max_right _ _))

private lemma tendsto_sqrt_sq_add {εseq : ℕ → ℝ} (hε0 : Tendsto εseq atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun m ↦ √(a ^ 2 + (εseq m) ^ 2)) atTop (𝓝 |a|) :=
  (show √(a ^ 2 + (0 : ℝ) ^ 2) = |a| by simp [Real.sqrt_sq_eq_abs]) ▸
    (Real.continuous_sqrt.tendsto (a ^ 2 + (0 : ℝ) ^ 2)).comp (tendsto_const_nhds.add (hε0.pow 2))

private lemma tendsto_smoothAbsReg {εseq : ℕ → ℝ} (hε0 : Tendsto εseq atTop (𝓝 0)) (k u : ℝ) :
    Tendsto (fun m ↦ smoothAbsReg k (εseq m) u) atTop (𝓝 (|u - k| - |k|)) :=
  (tendsto_sqrt_sq_add hε0 (u - k)).sub (tendsto_sqrt_sq_add hε0 k)

private lemma tendsto_deriv_smoothAbsReg {εseq : ℕ → ℝ} (hε_pos : ∀ m, 0 < εseq m)
    (hε0 : Tendsto εseq atTop (𝓝 0)) (k u : ℝ) :
    Tendsto (fun m ↦ deriv (smoothAbsReg k (εseq m)) u) atTop (𝓝 (Real.sign (u - k))) := by
  simp_rw [fun m ↦ (hasDerivAt_smoothAbsReg k (hε_pos m) u).deriv]
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · rw [show Real.sign (u - k) = (u - k) / |u - k| by
      rw [abs_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (sub_neg.mpr hlt), div_neg,
        div_self (sub_ne_zero.mpr hlt.ne)]]
    exact tendsto_const_nhds.div (tendsto_sqrt_sq_add hε0 (u - k))
      (abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne))
  · simp
  · rw [show Real.sign (u - k) = (u - k) / |u - k| by
      rw [abs_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (sub_pos.mpr hgt),
        div_self (sub_ne_zero.mpr hgt.ne')]]
    exact tendsto_const_nhds.div (tendsto_sqrt_sq_add hε0 (u - k))
      (abs_ne_zero.mpr (sub_ne_zero.mpr hgt.ne'))

private lemma tendsto_smoothFluxReg {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {εseq : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < εseq m) (hε0 : Tendsto εseq atTop (𝓝 0)) (k u : ℝ) :
    Tendsto (fun m ↦ smoothFluxReg f k (εseq m) u) atTop
      (𝓝 (kruzkovFlux f k u - kruzkovFlux f k 0)) := by
  rw [← intervalIntegral_zero_sign_mul_deriv hf1 k u]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s ↦ |deriv f s|)
    ?_ ?_ ((hf1.continuous_deriv le_rfl).abs.intervalIntegrable _ _) ?_
  · exact Eventually.of_forall fun m ↦ (((continuous_id.sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt) fun s ↦
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (hε_pos m)))).ne').mul (hf1.continuous_deriv le_rfl)).aestronglyMeasurable
  · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun s _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by
      simpa [← (hasDerivAt_smoothAbsReg k (hε_pos m) s).deriv] using
        abs_deriv_smoothAbsReg_le k (hε_pos m) s)
  · refine Eventually.of_forall fun s _ ↦ ?_
    have hs' := tendsto_deriv_smoothAbsReg hε_pos hε0 k s
    simp_rw [fun m ↦ (hasDerivAt_smoothAbsReg k (hε_pos m) s).deriv] at hs'
    exact hs'.mul tendsto_const_nhds

private lemma ftlSmoothEntropy_E_bound {n : ℕ} (hn : 0 < n) {v : ℝ → ℝ} {vMax : ℝ}
    (hv : IsFtLVelocity v vMax) {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (hx₀ : StrictMono x₀) {Kv T Cφx t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (htT : t₂ - t₁ ≤ T) (hKv : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀), |v a - v b| ≤ Kv * |a - b|)
    (hKv_nn : 0 ≤ Kv) (hCφx_nn : 0 ≤ Cφx) {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ)
    (hCφx : ∀ p : ℝ × ℝ, |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ Cφx)
    {η : ℝ → ℝ} (hη_bd : ∀ u, |deriv η u| ≤ 1) :
    -(T * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w * Kv *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx) ≤
      ∫ τ in t₁..t₂, ∑ i : Fin n, deriv η (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i) *
        ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i *
        (v (ftlExtCell (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ)) i.succ.succ) -
          v (ftlDiscreteDensity w (ftlTraj v vMax w x₀ τ) i)) *
        ((ftlTraj v vMax w x₀ τ i.succ - ftlTraj v vMax w x₀ τ i.castSucc)⁻¹ *
          (∫ z in ftlTraj v vMax w x₀ τ i.castSucc..ftlTraj v vMax w x₀ τ i.succ, φ (τ, z)) -
          φ (τ, ftlTraj v vMax w x₀ τ i.succ)) := by
  let x := ftlTraj v vMax w x₀; let ρd := fun τ ↦ ftlDiscreteDensity w (x τ)
  let W := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
  let M := ftlMaxInitialDensity hn w x₀
  have hTV_nn := ftlDiscreteTV_nonneg (ftlDiscreteDensity w x₀)
  have hW_nn : 0 ≤ W := (hw ⟨0, hn⟩).le.trans (Finset.le_sup' w (Finset.mem_univ ⟨0, hn⟩))
  have hpt : ∀ τ ∈ Set.Icc t₁ t₂, |∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
        (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
          (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))| ≤
      W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx := fun τ hτ ↦ by
    have hτ0 := (ht₁.trans_le hτ.1).le; have hxτ := strictMono_ftlTraj hv hw hx₀ hτ0
    have havg_err : ∀ i : Fin n, |(x τ i.succ - x τ i.castSucc)⁻¹ *
        (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ)| ≤
        Cφx * (x τ i.succ - x τ i.castSucc) := fun i ↦ by
      have hlt := hxτ i.castSucc_lt_succ
      have hgap : 0 < x τ i.succ - x τ i.castSucc := sub_pos.mpr hlt
      have hsub := intervalIntegral.integral_sub (μ := volume) (a := x τ i.castSucc)
        (b := x τ i.succ) (f := fun z ↦ φ (τ, z)) (g := fun _ ↦ φ (τ, x τ i.succ))
        ((hφ1.continuous.comp
          (continuous_const (y := τ) |>.prodMk continuous_id)).intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (a := x τ i.castSucc) (b := x τ i.succ)
          (c := φ (τ, x τ i.succ)))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun z ↦ φ (τ, z) - φ (τ, x τ i.succ)) (a := x τ i.castSucc) (b := x τ i.succ)
        (C := Cφx * (x τ i.succ - x τ i.castSucc)) fun z hz ↦ by
          rw [Set.uIoc_of_le hlt.le] at hz
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ φ (τ, s))
            (fun s _ ↦ (hasDerivAt_snd_of_contDiff hφ1 (τ, s)).differentiableAt)
            (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hCφx (τ, s))
            (convex_Icc _ _) ⟨hlt.le, le_refl _⟩ ⟨hz.1.le, hz.2⟩
          simp only [Real.norm_eq_abs] at hmvt ⊢
          exact hmvt.trans (mul_le_mul_of_nonneg_left (show |z - x τ i.succ| ≤
            x τ i.succ - x τ i.castSucc by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith [hz.1]) hCφx_nn)
      rw [Real.norm_eq_abs, abs_of_pos hgap] at hint_le
      rw [show (x τ i.succ - x τ i.castSucc)⁻¹ * (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) -
          φ (τ, x τ i.succ) = (x τ i.succ - x τ i.castSucc)⁻¹ *
          ∫ z in x τ i.castSucc..x τ i.succ, (φ (τ, z) - φ (τ, x τ i.succ)) by
        rw [hsub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hgap.ne', one_mul], abs_mul,
        abs_of_pos (inv_pos.mpr hgap)]
      calc _ ≤ (x τ i.succ - x τ i.castSucc)⁻¹ *
              (Cφx * (x τ i.succ - x τ i.castSucc) * (x τ i.succ - x τ i.castSucc)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hgap).le
        _ = Cφx * (x τ i.succ - x τ i.castSucc) := by field_simp [hgap.ne']
    have htv_le : ∑ i : Fin n, |ftlExtCell (ρd τ) i.succ.succ - ρd τ i| ≤
        ftlDiscreteTV (ftlDiscreteDensity w x₀) := by
      refine le_trans ?_ (ftlDiscreteTV_le_init hn hv hw hx₀ hτ0)
      rw [ftlDiscreteTV_eq_sum_ftlExtCell, Fin.sum_univ_succ]
      exact le_add_of_nonneg_of_le (abs_nonneg _) (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [show (i.succ).castSucc = i.castSucc.succ from Fin.castSucc_succ i,
          ftlExtCell_castSucc_succ]))
    calc _ ≤ ∑ i : Fin n, |deriv η (ρd τ i) * ρd τ i * (v (ftlExtCell (ρd τ) i.succ.succ) -
          v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
          (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, W * Kv * Cφx * |ftlExtCell (ρd τ) i.succ.succ - ρd τ i| :=
          Finset.sum_le_sum fun i _ ↦ by
            have hρi_mem : ρd τ i ∈ Set.Icc 0 M :=
              ⟨(ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ0 i).le,
                ftlDiscreteDensity_le_ftlMaxInitialDensity hn hv hw hx₀ hτ0 i⟩
            have hv_lip := hKv _ (ftlExtCell_mem_Icc hn hv hw hx₀ hτ0 i.succ.succ) _ hρi_mem
            have hgap : 0 < x τ i.succ - x τ i.castSucc := sub_pos.mpr (hxτ i.castSucc_lt_succ)
            have hρ_gap : |ρd τ i| * (x τ i.succ - x τ i.castSucc) = w i := by
              rw [abs_of_pos (ftlDiscreteDensity_ftlTraj_pos hv hw hx₀ hτ0 i)]
              exact div_mul_cancel₀ _ hgap.ne'
            calc _ = |deriv η (ρd τ i)| * |ρd τ i| * |v (ftlExtCell (ρd τ) i.succ.succ) -
                    v (ρd τ i)| * |(x τ i.succ - x τ i.castSucc)⁻¹ *
                    (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ)| := by
                  simp only [abs_mul]
              _ ≤ 1 * |ρd τ i| * (Kv * |ftlExtCell (ρd τ) i.succ.succ - ρd τ i|) *
                    (Cφx * (x τ i.succ - x τ i.castSucc)) := mul_le_mul (mul_le_mul
                  (mul_le_mul_of_nonneg_right (hη_bd _) (abs_nonneg _)) hv_lip (abs_nonneg _)
                  (by positivity)) (havg_err i) (abs_nonneg _) (by positivity)
              _ = (|ρd τ i| * (x τ i.succ - x τ i.castSucc)) * Kv * Cφx *
                    |ftlExtCell (ρd τ) i.succ.succ - ρd τ i| := by ring
              _ ≤ W * Kv * Cφx * |ftlExtCell (ρd τ) i.succ.succ - ρd τ i| := by
                  rw [hρ_gap]; gcongr; exact Finset.le_sup' w (Finset.mem_univ i)
      _ = W * Kv * Cφx * ∑ i : Fin n, |ftlExtCell (ρd τ) i.succ.succ - ρd τ i| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ W * Kv * Cφx * ftlDiscreteTV (ftlDiscreteDensity w x₀) := by gcongr
      _ = _ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
    (f := fun τ ↦ ∑ i : Fin n, deriv η (ρd τ i) * ρd τ i *
      (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
        (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ)))
    (C := W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx) fun τ hτ ↦ by
      rw [Set.uIoc_of_le ht₁₂.le] at hτ; rw [Real.norm_eq_abs]; exact hpt τ ⟨hτ.1.le, hτ.2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht₁₂)] at hnorm
  have hle_T : W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx * (t₂ - t₁) ≤
      T * W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx :=
    (mul_le_mul_of_nonneg_left htT (by positivity)).trans_eq (by ring)
  linarith [(abs_le.mp hnorm).1]

/-- **Discrete Kružkov entropy inequality** for Follow-the-Leader Eulerian piecewise constant
densities: for any smooth extension `vExt` agreeing with `v` on `[0, ∞)` and any nonnegative
test function `φ ∈ C_c^∞((0, T) × ℝ)` with `|∂_x φ| ≤ Cφx`, the distributional Kružkov entropy
inequality holds up to `-(T * (max_i w_i) * Kv * TV(ρ_disc(0)) * Cφx)`. -/
theorem ftlEulerianDensity_discrete_kruzkov_ineq {n : ℕ} (hn : 0 < n)
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {Kv T Cφx : ℝ}
    (hKv : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀), |v a - v b| ≤ Kv * |a - b|)
    (hT : 0 < T) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi 0 ×ˢ Set.univ) φ)
    (hφ_T : tsupport φ ⊆ Set.Ioo 0 T ×ˢ Set.univ)
    (hCφx : ∀ p : ℝ × ℝ, |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ Cφx) (k : ℝ) :
    -(T * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w * Kv *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2 - k| *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (fun r ↦ r * vExt r) k
              (ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := by
  let W := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
  let x := ftlTraj v vMax w x₀; let ρd := fun τ ↦ ftlDiscreteDensity w (x τ)
  let ρ := fun τ z ↦ ftlEulerianDensity w (x τ) z; let f : ℝ → ℝ := fun r ↦ r * vExt r
  have hf1 : ContDiff ℝ 1 f := contDiff_id.mul hvExt
  let M := ftlMaxInitialDensity hn w x₀; have hM := ftlMaxInitialDensity_pos hn hw hx₀
  have hKv_nn : 0 ≤ Kv := by
    have h0M := hKv 0 ⟨le_rfl, hM.le⟩ M ⟨hM.le, le_rfl⟩
    rw [zero_sub, abs_neg, abs_of_pos hM] at h0M
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0M) hM
  have hW_nn : 0 ≤ W := (hw ⟨0, hn⟩).le.trans (Finset.le_sup' w (Finset.mem_univ ⟨0, hn⟩))
  have hTV_nn := ftlDiscreteTV_nonneg (ftlDiscreteDensity w x₀)
  have hCφx_nn : 0 ≤ Cφx := (abs_nonneg _).trans (hCφx (0, 0))
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  have hφt_eq : φt = fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
  have hφx_eq : φx = fun p ↦ fderiv ℝ φ p (0, 1) :=
    funext fun p ↦ (hasDerivAt_snd_of_contDiff hφ1 p).deriv
  by_cases hts_empty : tsupport φ = ∅
  · have h0 : ∀ p : ℝ × ℝ, φt p = 0 ∧ φx p = 0 := fun p ↦
      have hf0 := fderiv_eq_zero_of_notMem_tsupport (by simp [hts_empty] : p ∉ tsupport φ)
      ⟨by rw [congrFun hφt_eq p, hf0]; simp, by rw [congrFun hφx_eq p, hf0]; simp⟩
    change -(T * W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ρ p.1 p.2 - k| * φt p + kruzkovFlux f k (ρ p.1 p.2) * φx p)
    simp only [fun p ↦ (h0 p).1, fun p ↦ (h0 p).2, mul_zero, add_zero, integral_zero, neg_nonpos]
    positivity
  have hts_ne : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hts_empty
  have hts_comp := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hts_comp.exists_isMinOn hts_ne continuous_fst.continuousOn
  obtain ⟨p_max, hp_max, hp_max_ge⟩ := hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
  let t₁ : ℝ := p_min.1 / 2; let t₂ : ℝ := (p_max.1 + T) / 2
  have ht₁ : 0 < t₁ := half_pos (hφ_T hp_min).1.1
  have ht₁₂ : t₁ < t₂ := by
    have h1 : 0 < p_min.1 := (hφ_T hp_min).1.1; have h2 : p_max.1 < T := (hφ_T hp_max).1.2
    have h3 : p_min.1 ≤ p_max.1 := hp_min_le hp_max; dsimp only [t₁, t₂]; linarith
  have hφ_sub : tsupport φ ⊆ Set.Ioo t₁ t₂ ×ˢ Set.univ := fun p hp ↦
    ⟨⟨by have h0 : 0 < p_min.1 := (hφ_T hp_min).1.1
         have h1 : p_min.1 ≤ p.1 := hp_min_le hp; dsimp only [t₁]; linarith,
      by have h2 : p.1 ≤ p_max.1 := hp_max_ge hp
         have h3 : p_max.1 < T := (hφ_T hp_max).1.2; dsimp only [t₂]; linarith⟩, trivial⟩
  let εseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < εseq m := fun m ↦ by dsimp only [εseq]; positivity
  have hε_le1 : ∀ m, εseq m ≤ 1 := fun m ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_zero : Tendsto εseq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let η : ℕ → ℝ → ℝ := fun m ↦ smoothAbsReg k (εseq m)
  let q : ℕ → ℝ → ℝ := fun m ↦ smoothFluxReg f k (εseq m)
  let E_m : ℕ → ℝ → ℝ := fun m τ ↦ ∑ i : Fin n, deriv (η m) (ρd τ i) * ρd τ i *
    (v (ftlExtCell (ρd τ) i.succ.succ) - v (ρd τ i)) * ((x τ i.succ - x τ i.castSucc)⁻¹ *
      (∫ z in x τ i.castSucc..x τ i.succ, φ (τ, z)) - φ (τ, x τ i.succ))
  let J_m : ℕ → ℝ → Fin (n + 1) → ℝ := fun m τ k0 ↦
    (η m (ftlExtCell (ρd τ) k0.succ) - η m (ftlExtCell (ρd τ) k0.castSucc)) *
        v (ftlExtCell (ρd τ) k0.succ) +
      (q m (ftlExtCell (ρd τ) k0.castSucc) - q m (ftlExtCell (ρd τ) k0.succ)) +
      deriv (η m) (ftlExtCell (ρd τ) k0.castSucc) * ftlExtCell (ρd τ) k0.castSucc *
        (v (ftlExtCell (ρd τ) k0.succ) - v (ftlExtCell (ρd τ) k0.castSucc))
  have h_id : ∀ m, (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η m (ρ p.1 p.2) * φt p + q m (ρ p.1 p.2) * φx p)) = (∫ τ in t₁..t₂, E_m m τ) +
      ∫ τ in t₁..t₂, ∑ k0 : Fin (n + 1), J_m m τ k0 * φ (τ, x τ k0) := fun m ↦
    ftlSmoothEntropy_identity hn hv hw hx₀ hφ ht₁ ht₁₂ hφ_sub
      (smoothAbsReg_contDiff k (hε_pos m)) (by simp [η, smoothAbsReg])
      (continuous_smoothFluxReg hf1 k (hε_pos m)) (by simp [q, smoothFluxReg])
  have hE_bound : ∀ m, -(T * W * Kv * ftlDiscreteTV (ftlDiscreteDensity w x₀) * Cφx) ≤
      ∫ τ in t₁..t₂, E_m m τ := fun m ↦
    ftlSmoothEntropy_E_bound hn hv hw hx₀ ht₁ ht₁₂ (by
        have := (hφ_T hp_min).1.1; have := (hφ_T hp_max).1.2; dsimp only [t₁, t₂]; linarith)
      hKv hKv_nn hCφx_nn hφ1 hCφx (abs_deriv_smoothAbsReg_le k (hε_pos m))
  obtain ⟨Rφ, hRφ⟩ := hts_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let Ksupp : Set (ℝ × ℝ) := Set.Icc t₁ t₂ ×ˢ Set.Icc (-(max Rφ 0 + 1)) (max Rφ 0 + 1)
  have hKsupp_comp : IsCompact Ksupp := isCompact_Icc.prod isCompact_Icc
  have hφ_in_Ksupp : tsupport φ ⊆ Ksupp := fun p hp ↦ by
    have h1 := hφ_sub hp; have h2 := hRφ hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at h2
    have hpx : |p.2| ≤ Rφ := (le_max_right _ _).trans h2
    exact ⟨⟨h1.1.1.le, h1.1.2.le⟩, ⟨by linarith [(abs_le.mp hpx).1, le_max_left Rφ 0],
       by linarith [(abs_le.mp hpx).2, le_max_left Rφ 0]⟩⟩
  have hρ_m := measurable_ftlEulerianDensity v vMax w x₀
  have hφt_cont : Continuous φt := by
    rw [hφt_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hφx_cont : Continuous φx := by
    rw [hφx_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
      (hφ1.continuous_fderiv one_ne_zero)
  obtain ⟨Mt, hMt⟩ := hKsupp_comp.exists_bound_of_continuousOn hφt_cont.continuousOn
  obtain ⟨Mx, hMx⟩ := hKsupp_comp.exists_bound_of_continuousOn hφx_cont.continuousOn
  obtain ⟨Mf', hMf'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (hf1.continuous_deriv le_rfl).continuousOn
  let BL : ℝ := (M + 2 * |k| + 1) * max Mt 0 + (max Mf' 0 * M) * max Mx 0
  have hLHS_lim : Tendsto (fun m ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η m (ρ p.1 p.2) * φt p + q m (ρ p.1 p.2) * φx p)) atTop
      (𝓝 (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, ((|ρ p.1 p.2 - k| - |k|) * φt p +
        (kruzkovFlux f k (ρ p.1 p.2) - kruzkovFlux f k 0) * φx p))) := by
    refine tendsto_integral_of_dominated_convergence (Ksupp.indicator fun _ ↦ BL)
      (fun m ↦ ((((smoothAbsReg_contDiff k (hε_pos m)).continuous.measurable.comp hρ_m).mul
          hφt_cont.measurable).add (((continuous_smoothFluxReg hf1 k (hε_pos m)).measurable.comp
          hρ_m).mul hφx_cont.measurable)).aestronglyMeasurable)
      (((integrableOn_const (C := BL) hKsupp_comp.measure_lt_top.ne
        ).integrable_indicator hKsupp_comp.measurableSet).integrableOn) (fun m ↦ ?_)
      (Eventually.of_forall fun p ↦ ((tendsto_smoothAbsReg hε_zero k _).mul tendsto_const_nhds).add
        ((tendsto_smoothFluxReg hf1 hε_pos hε_zero k _).mul tendsto_const_nhds))
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp_pos
    by_cases hp : p ∈ Ksupp
    · rw [indicator_of_mem hp]
      have hρ_mem : ρ p.1 p.2 ∈ Set.Icc 0 M :=
        ⟨ftlEulerianDensity_nonneg (fun j ↦ (hw j).le)
            (strictMono_ftlTraj hv hw hx₀ hp_pos.1.le).monotone p.2,
          ftlEulerianDensity_ftlTraj_le hn hv hw hx₀ hp_pos.1.le p.2⟩
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      · exact mul_le_mul (abs_smoothAbsReg_le k (hε_pos m) (hε_le1 m) hρ_mem)
          ((hMt p hp).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      · exact mul_le_mul (abs_smoothFluxReg_le k (hε_pos m) hρ_mem hMf')
          ((hMx p hp).trans (le_max_left _ _)) (abs_nonneg _) (mul_nonneg (le_max_right _ _) hM.le)
    · rw [indicator_of_notMem hp]
      have hf0 := fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ_in_Ksupp hm)
      simp [show φt p = 0 by rw [congrFun hφt_eq p, hf0]; simp,
        show φx p = 0 by rw [congrFun hφx_eq p, hf0]; simp]
  have hLHS_eq_clean :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, ((|ρ p.1 p.2 - k| - |k|) * φt p +
          (kruzkovFlux f k (ρ p.1 p.2) - kruzkovFlux f k 0) * φx p) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ρ p.1 p.2 - k| * φt p + kruzkovFlux f k (ρ p.1 p.2) * φx p) := by
    have h_const_t := ((integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn).const_mul
      |k|).integrableOn (s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
    have h_const_x := ((integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn).const_mul
      (kruzkovFlux f k 0)).integrableOn (s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
    have h_main := (integrable_ftl_kruzkov_pair hn hv hw hx₀ hφ (η := fun u ↦ |u - k|)
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      (continuous_kruzkovFlux hf1.continuous k).continuousOn
      (continuous_kruzkovFlux hf1.continuous k).measurable).integrableOn
      (s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
    have h_sub := integral_sub h_main (h_const_t.add h_const_x)
    dsimp only [Pi.add_apply] at h_sub; dsimp only [φt, φx]
    calc _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          ((|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) -
            (|k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
              kruzkovFlux f k 0 * deriv (fun y ↦ φ (p.1, y)) p.2)) :=
          setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ by ring
      _ = _ := by rw [h_sub, integral_add h_const_t h_const_x, integral_const_mul,
          integral_const_mul, integral_deriv_t_smoothCompactTest_eq_zero hφ.isSmoothCompactTestOn,
          integral_deriv_x_smoothCompactTest_eq_zero hφ.isSmoothCompactTestOn,
          mul_zero, mul_zero, add_zero, sub_zero]
  let J_lim : ℝ → Fin (n + 1) → ℝ := fun τ k0 ↦
    (|ftlExtCell (ρd τ) k0.succ - k| - |ftlExtCell (ρd τ) k0.castSucc - k|) *
        v (ftlExtCell (ρd τ) k0.succ) + (kruzkovFlux f k (ftlExtCell (ρd τ) k0.castSucc) -
        kruzkovFlux f k (ftlExtCell (ρd τ) k0.succ)) +
      Real.sign (ftlExtCell (ρd τ) k0.castSucc - k) * ftlExtCell (ρd τ) k0.castSucc *
        (v (ftlExtCell (ρd τ) k0.succ) - v (ftlExtCell (ρd τ) k0.castSucc))
  have hJ_int_lim : Tendsto
      (fun m ↦ ∫ τ in t₁..t₂, ∑ k0 : Fin (n + 1), J_m m τ k0 * φ (τ, x τ k0)) atTop
      (𝓝 (∫ τ in t₁..t₂, ∑ k0 : Fin (n + 1), J_lim τ k0 * φ (τ, x τ k0))) := by
    obtain ⟨Mv, hMv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
      (hv.contDiffOn.continuousOn.mono fun _ h ↦ h.1)
    obtain ⟨Mφ, hMφ⟩ := hKsupp_comp.exists_bound_of_continuousOn hφ1.continuous.continuousOn
    let Vbd : ℝ := max Mv 0; let Φbd : ℝ := max Mφ 0; let Jbd : ℝ := ((n : ℝ) + 1) *
      ((2 * (M + 2 * |k| + 1)) * Vbd + 2 * (max Mf' 0 * M) + M * (2 * Vbd)) * Φbd
    have h_ρext := continuousOn_ftlExtCell (t₂ := t₂) hv hw hx₀ ht₁
    have h_cont_x : ∀ j : Fin (n + 1), ContinuousOn (fun τ ↦ x τ j) (Set.Icc t₁ t₂) :=
      fun j ↦ ((continuous_apply j).comp (continuous_ftlTraj v vMax w x₀)).continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ Jbd) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hcont : ContinuousOn (fun τ ↦ ∑ k0 : Fin (n + 1), J_m m τ k0 * φ (τ, x τ k0))
          (Set.Icc t₁ t₂) := continuousOn_finsetSum Finset.univ fun k0 _ ↦ by
        have hv_c : ∀ m0 : Fin (n + 2), ContinuousOn (fun τ ↦ v (ftlExtCell (ρd τ) m0))
            (Set.Icc t₁ t₂) := fun m0 ↦ hv.contDiffOn.continuousOn.comp (h_ρext m0) fun τ hτ ↦
          (ftlExtCell_mem_Icc hn hv hw hx₀ (ht₁.trans_le hτ.1).le m0).1
        have hηc : ContinuousOn (η m) Set.univ :=
          (smoothAbsReg_contDiff k (hε_pos m)).continuous.continuousOn
        have hqc : ContinuousOn (q m) Set.univ :=
          (continuous_smoothFluxReg hf1 k (hε_pos m)).continuousOn
        have hηdc : ContinuousOn (deriv (η m)) Set.univ :=
          ((smoothAbsReg_contDiff k (hε_pos m)).continuous_deriv le_rfl).continuousOn
        exact ((((hηc.comp (h_ρext k0.succ) (fun _ _ ↦ trivial)).sub (hηc.comp (h_ρext k0.castSucc)
            (fun _ _ ↦ trivial))).mul (hv_c k0.succ)).add ((hqc.comp (h_ρext k0.castSucc)
            (fun _ _ ↦ trivial)).sub (hqc.comp (h_ρext k0.succ) (fun _ _ ↦ trivial)))).add
            (((hηdc.comp (h_ρext k0.castSucc) (fun _ _ ↦ trivial)).mul (h_ρext k0.castSucc)).mul
              ((hv_c k0.succ).sub (hv_c k0.castSucc))) |>.mul
          ((hφ1.continuous.continuousOn (s := Set.univ)).comp
            (continuousOn_id.prodMk (h_cont_x k0)) (fun _ _ ↦ trivial))
      rw [Set.uIoc_of_le ht₁₂.le]
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht₁₂.le] at hτ; rw [Real.norm_eq_abs]; have hτ0 := (ht₁.trans hτ.1).le
      calc _ ≤ ∑ k0, |J_m m τ k0 * φ (τ, x τ k0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k0 : Fin (n + 1),
              ((2 * (M + 2 * |k| + 1)) * Vbd + 2 * (max Mf' 0 * M) + M * (2 * Vbd)) * Φbd :=
            Finset.sum_le_sum fun k0 _ ↦ by
              have hs_mem := ftlExtCell_mem_Icc hn hv hw hx₀ hτ0 k0.succ
              have hc_mem := ftlExtCell_mem_Icc hn hv hw hx₀ hτ0 k0.castSucc
              have h1 : |η m (ftlExtCell (ρd τ) k0.succ) - η m (ftlExtCell (ρd τ) k0.castSucc)| ≤
                  2 * (M + 2 * |k| + 1) := (abs_sub _ _).trans (by
                linarith [abs_smoothAbsReg_le k (hε_pos m) (hε_le1 m) hs_mem,
                  abs_smoothAbsReg_le k (hε_pos m) (hε_le1 m) hc_mem])
              have h2 : |v (ftlExtCell (ρd τ) k0.succ)| ≤ Vbd :=
                (hMv _ hs_mem).trans (le_max_left Mv 0)
              have hc_v : |v (ftlExtCell (ρd τ) k0.castSucc)| ≤ Vbd :=
                (Real.norm_eq_abs _ ▸ hMv _ hc_mem).trans (le_max_left Mv 0)
              have h3 : |q m (ftlExtCell (ρd τ) k0.castSucc) - q m (ftlExtCell (ρd τ) k0.succ)| ≤
                  2 * (max Mf' 0 * M) := (abs_sub _ _).trans (by
                linarith [abs_smoothFluxReg_le k (hε_pos m) hc_mem hMf',
                  abs_smoothFluxReg_le k (hε_pos m) hs_mem hMf'])
              have h4 : |deriv (η m) (ftlExtCell (ρd τ) k0.castSucc) *
                  ftlExtCell (ρd τ) k0.castSucc| ≤ M := by
                rw [abs_mul, abs_of_nonneg hc_mem.1]
                exact (mul_le_of_le_one_left hc_mem.1
                  (abs_deriv_smoothAbsReg_le k (hε_pos m) _)).trans hc_mem.2
              have h5 : |v (ftlExtCell (ρd τ) k0.succ) - v (ftlExtCell (ρd τ) k0.castSucc)| ≤
                  2 * Vbd := (abs_sub _ _).trans (by
                linarith [Real.norm_eq_abs _ ▸ h2, hc_v])
              have hφk : |φ (τ, x τ k0)| ≤ Φbd := by
                by_cases hp : (τ, x τ k0) ∈ Ksupp
                · exact (hMφ _ hp).trans (le_max_left Mφ 0)
                · rw [eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ_in_Ksupp hm), abs_zero]
                  exact le_max_right Mφ 0
              have hJ_abs : |J_m m τ k0| ≤
                  (2 * (M + 2 * |k| + 1)) * Vbd + 2 * (max Mf' 0 * M) + M * (2 * Vbd) := by
                dsimp only [J_m]; refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
                  (add_le_add ?_ h3)) ?_)
                · rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                · rw [abs_mul]; exact mul_le_mul h4 h5 (abs_nonneg _) hM.le
              rw [abs_mul]; exact mul_le_mul hJ_abs hφk (abs_nonneg _) (by
                have : 0 ≤ Vbd := le_max_right _ _; have : 0 ≤ max Mf' 0 := le_max_right _ _
                positivity)
        _ = Jbd := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Jbd]; push_cast; ring
    · refine Eventually.of_forall fun τ _ ↦ tendsto_finsetSum Finset.univ fun k0 _ ↦ ?_
      have h_sub := show Tendsto (fun m ↦ (η m (ftlExtCell (ρd τ) k0.succ) -
          η m (ftlExtCell (ρd τ) k0.castSucc)) * v (ftlExtCell (ρd τ) k0.succ)) atTop
        (𝓝 ((|ftlExtCell (ρd τ) k0.succ - k| - |ftlExtCell (ρd τ) k0.castSucc - k|) *
          v (ftlExtCell (ρd τ) k0.succ))) by
        simpa [sub_sub_sub_cancel_right] using (((tendsto_smoothAbsReg hε_zero k _).sub
          (tendsto_smoothAbsReg hε_zero k _)).mul tendsto_const_nhds)
      have h_q := show Tendsto (fun m ↦ q m (ftlExtCell (ρd τ) k0.castSucc) -
          q m (ftlExtCell (ρd τ) k0.succ)) atTop (𝓝 (kruzkovFlux f k
          (ftlExtCell (ρd τ) k0.castSucc) - kruzkovFlux f k (ftlExtCell (ρd τ) k0.succ))) by
        simpa [sub_sub_sub_cancel_right] using (tendsto_smoothFluxReg hf1 hε_pos hε_zero k _).sub
          (tendsto_smoothFluxReg hf1 hε_pos hε_zero k _)
      have h_d := (((tendsto_deriv_smoothAbsReg hε_pos hε_zero k _).mul tendsto_const_nhds).mul
        tendsto_const_nhds : Tendsto (fun m ↦ deriv (η m) (ftlExtCell (ρd τ) k0.castSucc) *
          ftlExtCell (ρd τ) k0.castSucc * (v (ftlExtCell (ρd τ) k0.succ) -
          v (ftlExtCell (ρd τ) k0.castSucc))) atTop _)
      exact ((h_sub.add h_q).add h_d).mul tendsto_const_nhds
  have hlim_diff := ge_of_tendsto (hLHS_lim.sub hJ_int_lim) (Eventually.of_forall fun m ↦ by
    rw [h_id m, add_sub_cancel_right]; exact hE_bound m)
  have hJ_int_nonneg : 0 ≤ ∫ τ in t₁..t₂, ∑ k0 : Fin (n + 1), J_lim τ k0 * φ (τ, x τ k0) := by
    rw [intervalIntegral.integral_of_le ht₁₂.le]
    exact setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ Finset.sum_nonneg fun k0 _ ↦
      mul_nonneg (ftlJumpTerm_nonneg hv hvExt_eq k
        (ftlExtCell_mem_Icc hn hv hw hx₀ (ht₁.trans hτ.1).le k0.castSucc).1
        (ftlExtCell_mem_Icc hn hv hw hx₀ (ht₁.trans hτ.1).le k0.succ).1) (hφ.nonneg _)
  rw [hLHS_eq_clean] at hlim_diff; linarith

/-- Corollary of `ftlEulerianDensity_discrete_kruzkov_ineq` using the exact supremum
`sSup ((fun p ↦ |∂_x φ p|) '' tsupport φ)`. -/
theorem ftlEulerianDensity_discrete_kruzkov_ineq_sSup {n : ℕ} (hn : 0 < n)
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {w : Fin n → ℝ} {x₀ : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    {Kv T : ℝ}
    (hKv : ∀ a ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀),
      ∀ b ∈ Set.Icc 0 (ftlMaxInitialDensity hn w x₀), |v a - v b| ≤ Kv * |a - b|)
    (hT : 0 < T) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi 0 ×ˢ Set.univ) φ)
    (hφ_T : tsupport φ ⊆ Set.Ioo 0 T ×ˢ Set.univ) (k : ℝ) :
    -(T * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w * Kv *
        ftlDiscreteTV (ftlDiscreteDensity w x₀) *
        sSup ((fun p : ℝ × ℝ ↦ |deriv (fun y ↦ φ (p.1, y)) p.2|) '' tsupport φ)) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2 - k| *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (fun r ↦ r * vExt r) k
              (ftlEulerianDensity w (ftlTraj v vMax w x₀ p.1) p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := by
  let Cφx := sSup ((fun p : ℝ × ℝ ↦ |deriv (fun y ↦ φ (p.1, y)) p.2|) '' tsupport φ)
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hφx_cont : Continuous (fun p : ℝ × ℝ ↦ |deriv (fun y ↦ φ (p.1, y)) p.2|) := by
    rw [show (fun p : ℝ × ℝ ↦ |deriv (fun y ↦ φ (p.1, y)) p.2|) = fun p ↦ |fderiv ℝ φ p (0, 1)|
      from funext fun p ↦ congrArg abs (hasDerivAt_snd_of_contDiff hφ1 p).deriv]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
      (hφ1.continuous_fderiv one_ne_zero)).abs
  have hbdd := (hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.image hφx_cont).bddAbove
  refine ftlEulerianDensity_discrete_kruzkov_ineq hn hv hvExt hvExt_eq hw hx₀ hKv hT hφ hφ_T
    (fun p ↦ ?_) k
  by_cases hp : p ∈ tsupport φ
  · exact le_csSup hbdd ⟨p, hp, rfl⟩
  · have hx0 : deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
      rw [(hasDerivAt_snd_of_contDiff hφ1 p).deriv, fderiv_eq_zero_of_notMem_tsupport hp]; simp
    rw [hx0, abs_zero]; by_cases hne : (tsupport φ).Nonempty
    · rcases hne with ⟨q, hq⟩; exact (abs_nonneg _).trans (le_csSup hbdd ⟨q, hq, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

end DiscreteKruzkov

end FollowTheLeader
