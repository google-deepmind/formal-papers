/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBetaReal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Knizhnik–Zamolodchikov Derivatives for Chamber Beta Integrals

This module proves the coordinatewise Knizhnik–Zamolodchikov differentiation formulas for
`Real.arrangementBetaEntry` when the differentiated point $z_i$ is one of the two endpoints
$z_j$ or $z_{j+1}$ of the integration chamber $(z_j, z_{j+1})$ and all exponents satisfy
$a_k > 1$ (including $a_k > 2$). Rescaling $t = c + (x - c) u$ onto $[0, 1]$ from the fixed
endpoint $c \in \{z_j, z_{j+1}\}$ and integrating by parts in $u$ converts the singular kernel
derivative into the off-diagonal KZ identity.

## Main declarations

* `Real.arrangementBetaEntry_hasDerivAt_left_succ`: derivative of $B^{\mathbb{R}}_{j, j+1}(z)$
  with respect to the left endpoint $z_j$.
* `Real.arrangementBetaEntry_hasDerivAt_left_other`: derivative of $B^{\mathbb{R}}_{j, l}(z)$
  ($l \notin \{j, j + 1\}$) with respect to the left endpoint $z_j$.
* `Real.arrangementBetaEntry_hasDerivAt_right_pred`: derivative of $B^{\mathbb{R}}_{j, j}(z)$
  with respect to the right endpoint $z_{j+1}$.
* `Real.arrangementBetaEntry_hasDerivAt_right_other`: derivative of $B^{\mathbb{R}}_{j, l}(z)$
  ($l \notin \{j, j + 1\}$) with respect to the right endpoint $z_{j+1}$.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace Real

/-! ### 1. Local Coordinate Neighborhoods and Parametric Interval Integrals -/

private noncomputable def nbhdLo {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then (z ⟨i.val - 1, by omega⟩ + z i) / 2 else z i - 1

private noncomputable def nbhdHi {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then (z i + z ⟨i.val + 1, by omega⟩) / 2 else z i + 1

private lemma nbhdLo_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    nbhdLo z i < z i := by
  dsimp only [nbhdLo]
  split_ifs with h
  · have hlt : z ⟨i.val - 1, by omega⟩ < z i := hz (by simp [Fin.lt_def]; omega)
    linarith
  · linarith

private lemma lt_nbhdHi {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    z i < nbhdHi z i := by
  dsimp only [nbhdHi]
  split_ifs with h
  · have hlt : z i < z ⟨i.val + 1, by omega⟩ := hz (by simp [Fin.lt_def])
    linarith
  · linarith

private lemma mem_Ioo_nbhd {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    z i ∈ Set.Ioo (nbhdLo z i) (nbhdHi z i) :=
  ⟨nbhdLo_lt hz i, lt_nbhdHi hz i⟩

private lemma nbhdLo_gt_of_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) {i k : Fin n}
    (hki : k < i) : z k < nbhdLo z i := by
  have h0 : 0 < i.val := by have := Fin.lt_def.mp hki; omega
  have hkle : k ≤ ⟨i.val - 1, by omega⟩ := by
    simp only [Fin.le_def]; have := Fin.lt_def.mp hki; omega
  have hzk : z k ≤ z ⟨i.val - 1, by omega⟩ := hz.monotone hkle
  have hlt : z ⟨i.val - 1, by omega⟩ < z i := hz (by simp [Fin.lt_def]; omega)
  dsimp only [nbhdLo]
  split_ifs
  linarith

private lemma nbhdHi_lt_of_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) {i k : Fin n}
    (hik : i < k) : nbhdHi z i < z k := by
  have hn : i.val + 1 < n := by have := Fin.lt_def.mp hik; omega
  have hlek : ⟨i.val + 1, by omega⟩ ≤ k := by
    simp only [Fin.le_def]; have := Fin.lt_def.mp hik; omega
  have hzk : z ⟨i.val + 1, by omega⟩ ≤ z k := hz.monotone hlek
  have hlt : z i < z ⟨i.val + 1, by omega⟩ := hz (by simp [Fin.lt_def])
  dsimp only [nbhdHi]
  split_ifs
  linarith

private lemma hasDerivAt_intervalIntegral_of_continuousOn {a b lo hi x₀ : ℝ}
    (hab : a ≤ b) (hx₀ : x₀ ∈ Set.Ioo lo hi) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc a b))
    (h_diff : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · t) (F' x t) x) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Set.Icc lo hi ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hslice_F : ∀ x ∈ Set.Ioo lo hi, ContinuousOn (F x) (Set.Icc a b) := fun x hx ↦
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Ioo_subset_Icc_self hx, ht⟩
  have hslice_F' : ContinuousOn (F' x₀) (Set.Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have hF_meas : ∀ᶠ x in nhds x₀,
      AEStronglyMeasurable (F x) (volume.restrict (uIoc a b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    exact ((hslice_F x hx).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl)
  have hF_int : IntervalIntegrable (F x₀) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hslice_F x₀ hx₀).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (uIoc a b)) :=
    (hslice_F'.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl)
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ x ∈ Set.Ioo lo hi, ‖F' x t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact hM (x, t) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self ht⟩
  have h_diff_ae : ∀ᵐ t ∂volume,
      t ∈ uIoc a b → ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact h_diff t (Ioc_subset_Icc_self ht) x hx
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hx₀) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff_ae).2

/-! ### 2. Abstract Parametric Endpoint Beta Differentiation -/

private lemma continuousOn_snd_rpow {lo hi p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ p) (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
  (continuous_snd.rpow_const fun _ ↦ Or.inr hp).continuousOn

private lemma continuousOn_one_sub_snd_rpow {lo hi p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun q : ℝ × ℝ ↦ (1 - q.2) ^ p) (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
  ((continuous_const.sub continuous_snd).rpow_const fun _ ↦ Or.inr hp).continuousOn

private lemma continuous_unit_rpow_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Continuous (fun u : ℝ ↦ c * u ^ p * (1 - u) ^ q * g u) :=
  ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp)).mul
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq)).mul hg

private lemma rpow_eq_pred_mul {x p : ℝ} (hx : 0 < x) :
    x ^ p = x ^ (p - 1) * x := by
  conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]

private lemma parametric_endpoint_self_hasDerivAt {c s lo hi x₀ ac ax : ℝ}
    (hs : s = 1 ∨ s = -1) (hx₀ : x₀ ∈ Set.Ioo lo hi) (hac : 1 < ac) (hax : 1 < ax)
    (hΔ : ∀ x ∈ Set.Icc lo hi, 0 < s * (x - c)) {R R' : ℝ → ℝ}
    (hR_cont : Continuous R)
    (hR'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R' (c + (p.1 - c) * p.2))
      (Set.Icc lo hi ×ˢ Set.Icc 0 1))
    (hR_deriv : ∀ x ∈ Set.Icc lo hi, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt R (R' (c + (x - c) * u)) (c + (x - c) * u)) :
    let Δ : ℝ → ℝ := fun x ↦ s * (x - c)
    let Bfix : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..1,
      s * ac * Δ x ^ (ac + ax) * u ^ (ac - 1) * (1 - u) ^ ax * R (c + (x - c) * u)
    let Bmov : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..1,
      -s * ax * Δ x ^ (ac + ax) * u ^ ac * (1 - u) ^ (ax - 1) * R (c + (x - c) * u)
    HasDerivAt Bfix ((ax * Bfix x₀ - ac * Bmov x₀) / (x₀ - c)) x₀ := by
  intro Δ Bfix Bmov
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx₀_Icc : x₀ ∈ Set.Icc lo hi := Ioo_subset_Icc_self hx₀
  have hΔ₀ : 0 < Δ x₀ := hΔ x₀ hx₀_Icc
  have hxc₀_ne : x₀ - c ≠ 0 := fun h ↦ by
    have : Δ x₀ = 0 := by simp [Δ, h]
    linarith
  have hac0 : 0 < ac := by linarith
  have hax0 : 0 < ax := by linarith
  let tfn : ℝ → ℝ → ℝ := fun x u ↦ c + (x - c) * u
  have ht_cont : Continuous (fun p : ℝ × ℝ ↦ tfn p.1 p.2) :=
    continuous_const.add ((continuous_fst.sub continuous_const).mul continuous_snd)
  have hR_comp : Continuous (fun p : ℝ × ℝ ↦ R (tfn p.1 p.2)) := hR_cont.comp ht_cont
  have hΔ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1) (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
    (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  let F : ℝ → ℝ → ℝ := fun x u ↦
    s * ac * Δ x ^ (ac + ax) * u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x u)
  let F' : ℝ → ℝ → ℝ := fun x u ↦
    ac * Δ x ^ (ac + ax - 1) * u ^ (ac - 1) * (1 - u) ^ ax *
      ((ac + ax) * R (tfn x u) + s * Δ x * u * R' (tfn x u))
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc 0 1) := by
    have hpΔ : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1 ^ (ac + ax))
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      hΔ_cont.rpow_const fun p hp ↦ Or.inl (hΔ p.1 hp.1).ne'
    exact ((((continuousOn_const.mul hpΔ).mul
      (continuousOn_snd_rpow (by linarith))).mul
      (continuousOn_one_sub_snd_rpow hax0.le)).mul hR_comp.continuousOn)
  have hF'_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc 0 1) := by
    have hpΔ : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1 ^ (ac + ax - 1))
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      hΔ_cont.rpow_const fun p hp ↦ Or.inl (hΔ p.1 hp.1).ne'
    have hbracket : ContinuousOn (fun p : ℝ × ℝ ↦
        (ac + ax) * R (tfn p.1 p.2) + s * Δ p.1 * p.2 * R' (tfn p.1 p.2))
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      (continuousOn_const.mul hR_comp.continuousOn).add
        (((continuousOn_const.mul hΔ_cont).mul continuous_snd.continuousOn).mul hR'_cont)
    exact ((((continuousOn_const.mul hpΔ).mul
      (continuousOn_snd_rpow (by linarith))).mul
      (continuousOn_one_sub_snd_rpow hax0.le)).mul hbracket)
  have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · u) (F' x u) x := by
    intro u hu x hx
    have hxIcc := Ioo_subset_Icc_self hx
    have hΔp : 0 < Δ x := hΔ x hxIcc
    have hd_Δ : HasDerivAt (fun x' : ℝ ↦ Δ x' ^ (ac + ax))
        ((ac + ax) * Δ x ^ (ac + ax - 1) * s) x := by
      have hlin : HasDerivAt Δ s x := by
        simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x c)).const_mul s
      exact (hlin.rpow_const (p := ac + ax) (Or.inl hΔp.ne')).congr_deriv (by ring)
    have hd_t : HasDerivAt (fun x' : ℝ ↦ tfn x' u) u x := by
      have h := (hasDerivAt_const x c).add
        (((hasDerivAt_id x).sub (hasDerivAt_const x c)).mul_const u)
      exact h.congr_deriv (by ring)
    have hd_R : HasDerivAt (fun x' : ℝ ↦ R (tfn x' u)) (u * R' (tfn x u)) x := by
      refine ((hR_deriv x hxIcc u hu).comp x hd_t).congr_deriv ?_
      ring
    have hd_prod :=
      ((hd_Δ.const_mul (s * ac)).mul_const (u ^ (ac - 1) * (1 - u) ^ ax)).mul hd_R
    have hF_eq : (F · u) = fun x' : ℝ ↦
        (s * ac * Δ x' ^ (ac + ax) * (u ^ (ac - 1) * (1 - u) ^ ax)) * R (tfn x' u) := by
      funext x'; dsimp only [F]; ring
    rw [hF_eq]
    refine hd_prod.congr_deriv ?_
    have hΔpow : Δ x ^ (ac + ax) = Δ x ^ (ac + ax - 1) * Δ x := rpow_eq_pred_mul hΔp
    dsimp only [F']
    calc
      s * ac * ((ac + ax) * Δ x ^ (ac + ax - 1) * s) * (u ^ (ac - 1) * (1 - u) ^ ax) *
          R (tfn x u) +
        s * ac * Δ x ^ (ac + ax) * (u ^ (ac - 1) * (1 - u) ^ ax) * (u * R' (tfn x u))
        = (s * s) * ac * Δ x ^ (ac + ax - 1) * u ^ (ac - 1) * (1 - u) ^ ax *
            ((ac + ax) * R (tfn x u)) +
          s * ac * (Δ x ^ (ac + ax - 1) * Δ x) * (u ^ (ac - 1) * (1 - u) ^ ax) *
            (u * R' (tfn x u)) := by rw [← hΔpow]; ring
      _ = _ := by rw [hs2]; ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn zero_le_one hx₀ hF_cont hF'_cont hdiff
  have hR_slice : Continuous (fun u : ℝ ↦ R (tfn x₀ u)) :=
    hR_cont.comp (ht_cont.comp (continuous_const.prodMk continuous_id))
  let target : ℝ → ℝ := fun u ↦
    ac * ax * Δ x₀ ^ (ac + ax - 1) *
      (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u) +
        u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u))
  have htarget_int : (∫ u in (0 : ℝ)..1, target u) = (ax * Bfix x₀ - ac * Bmov x₀) / (x₀ - c) := by
    have ht1 : IntervalIntegrable (fun u : ℝ ↦
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u)))
        volume 0 1 := by
      have hc := continuous_unit_rpow_mul (by linarith : 0 ≤ ac - 1) hax0.le hR_slice
        (ac * ax * Δ x₀ ^ (ac + ax - 1))
      exact (hc.congr fun u ↦ by ring).intervalIntegrable _ _
    have ht2 : IntervalIntegrable (fun u : ℝ ↦
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u)))
        volume 0 1 := by
      have hc := continuous_unit_rpow_mul hac0.le (by linarith : 0 ≤ ax - 1) hR_slice
        (ac * ax * Δ x₀ ^ (ac + ax - 1))
      exact (hc.congr fun u ↦ by ring).intervalIntegrable _ _
    have hsplit : target = fun u ↦
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u)) +
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u)) := by
      funext u; dsimp only [target]; ring
    have hΔ₀_pow : Δ x₀ ^ (ac + ax) = Δ x₀ ^ (ac + ax - 1) * Δ x₀ := rpow_eq_pred_mul hΔ₀
    have h1 : (∫ u in (0 : ℝ)..1,
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u))) =
        ax / (x₀ - c) * Bfix x₀ := by
      dsimp only [Bfix]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hxs : Δ x₀ = s * (x₀ - c) := rfl
      calc
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u))
          = (s * s) * ac * ax * Δ x₀ ^ (ac + ax - 1) *
              (u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u)) := by rw [hs2]; ring
        _ = ax / (x₀ - c) * (s * ac * (Δ x₀ ^ (ac + ax - 1) * (s * (x₀ - c))) *
              u ^ (ac - 1) * (1 - u) ^ ax * R (tfn x₀ u)) := by
            field_simp [hxc₀_ne]
        _ = _ := by rw [← hxs, ← hΔ₀_pow]
    have h2 : (∫ u in (0 : ℝ)..1,
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u))) =
        -(ac / (x₀ - c)) * Bmov x₀ := by
      dsimp only [Bmov]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hxs : Δ x₀ = s * (x₀ - c) := rfl
      calc
        ac * ax * Δ x₀ ^ (ac + ax - 1) * (u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u))
          = (s * s) * ac * ax * Δ x₀ ^ (ac + ax - 1) *
              (u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u)) := by rw [hs2]; ring
        _ = -(ac / (x₀ - c)) * (-s * ax * (Δ x₀ ^ (ac + ax - 1) * (s * (x₀ - c))) *
              u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u)) := by
            field_simp [hxc₀_ne]
        _ = _ := by rw [← hxs, ← hΔ₀_pow]
    rw [hsplit, intervalIntegral.integral_add ht1 ht2, h1, h2]
    ring
  let H : ℝ → ℝ := fun u ↦ ac * Δ x₀ ^ (ac + ax - 1) * u ^ ac * (1 - u) ^ ax * R (tfn x₀ u)
  have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
    (continuous_unit_rpow_mul hac0.le hax0.le hR_slice _).continuousOn
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (F' x₀ u - target u) u := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hd_u : HasDerivAt (fun s' : ℝ ↦ s' ^ ac) (ac * u ^ (ac - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have hd_1u : HasDerivAt (fun s' : ℝ ↦ (1 - s') ^ ax) (-ax * (1 - u) ^ (ax - 1)) u := by
      have hb := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).rpow_const
        (p := ax) (Or.inl h1u_pos.ne')
      exact hb.congr_deriv (by simp)
    have hd_tu : HasDerivAt (fun s' : ℝ ↦ tfn x₀ s') (x₀ - c) u := by
      have hb := (hasDerivAt_const u c).add ((hasDerivAt_id u).const_mul (x₀ - c))
      exact hb.congr_deriv (by simp)
    have hd_Ru : HasDerivAt (fun s' : ℝ ↦ R (tfn x₀ s')) ((x₀ - c) * R' (tfn x₀ u)) u := by
      refine ((hR_deriv x₀ hx₀_Icc u (Ioo_subset_Icc_self hu)).comp u hd_tu).congr_deriv ?_
      ring
    have hd_prod := ((hd_u.const_mul (ac * Δ x₀ ^ (ac + ax - 1))).mul hd_1u).mul hd_Ru
    have hH_eq : H = fun s' : ℝ ↦
        (ac * Δ x₀ ^ (ac + ax - 1) * s' ^ ac * (1 - s') ^ ax) * R (tfn x₀ s') := by
      funext s'; dsimp only [H]
    rw [hH_eq]
    refine hd_prod.congr_deriv ?_
    have hpow_u : u ^ ac = u ^ (ac - 1) * u := rpow_eq_pred_mul hu_pos
    have hpow_1u : (1 - u) ^ ax = (1 - u) ^ (ax - 1) * (1 - u) := rpow_eq_pred_mul h1u_pos
    have hxc : x₀ - c = s * Δ x₀ := by dsimp [Δ]; rw [← mul_assoc, hs2, one_mul]
    dsimp only [F', target]
    simp only [Pi.mul_apply]
    rw [hxc, hpow_u, hpow_1u]
    rcases hs with rfl | rfl <;> ring
  have hF'_int0 : IntervalIntegrable (F' x₀) volume 0 1 :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hu ↦ ⟨hx₀_Icc, hu⟩).intervalIntegrable_of_Icc zero_le_one
  have htarget_int0 : IntervalIntegrable target volume 0 1 := by
    have hc1 := continuous_unit_rpow_mul (by linarith : 0 ≤ ac - 1) hax0.le hR_slice
      (ac * ax * Δ x₀ ^ (ac + ax - 1))
    have hc2 := continuous_unit_rpow_mul hac0.le (by linarith : 0 ≤ ax - 1) hR_slice
      (ac * ax * Δ x₀ ^ (ac + ax - 1))
    exact ((hc1.add hc2).congr fun u ↦ by
      simp only [Pi.add_apply]
      dsimp only [target]
      ring).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hH_cont hH_deriv (hF'_int0.sub htarget_int0)
  have hH0 : H 0 = 0 := by simp [H, Real.zero_rpow hac0.ne']
  have hH1 : H 1 = 0 := by simp [H, Real.zero_rpow hax0.ne']
  rw [hH0, hH1, sub_zero, intervalIntegral.integral_sub hF'_int0 htarget_int0, sub_eq_zero,
    htarget_int] at hftc
  exact hd_int.congr_deriv hftc

private lemma parametric_endpoint_other_hasDerivAt {c s lo hi x₀ zl ac ax al : ℝ}
    (hs : s = 1 ∨ s = -1) (hx₀ : x₀ ∈ Set.Ioo lo hi) (hac : 1 < ac) (hax : 1 < ax)
    (hΔ : ∀ x ∈ Set.Icc lo hi, 0 < s * (x - c))
    (hzl : ∀ x ∈ Set.Icc lo hi, ∀ u ∈ Set.Icc (0 : ℝ) 1, c + (x - c) * u - zl ≠ 0)
    (hx₀l : x₀ - zl ≠ 0) {R R' : ℝ → ℝ} (hR_cont : Continuous R)
    (hR'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R' (c + (p.1 - c) * p.2))
      (Set.Icc lo hi ×ˢ Set.Icc 0 1))
    (hR_deriv : ∀ x ∈ Set.Icc lo hi, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt R (R' (c + (x - c) * u)) (c + (x - c) * u)) :
    let Δ : ℝ → ℝ := fun x ↦ s * (x - c)
    let Bl : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..1,
      al * Δ x ^ (ac + ax + 1) * u ^ ac * (1 - u) ^ ax * R (c + (x - c) * u) /
        (c + (x - c) * u - zl)
    let Bmov : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..1,
      -s * ax * Δ x ^ (ac + ax) * u ^ ac * (1 - u) ^ (ax - 1) * R (c + (x - c) * u)
    HasDerivAt Bl ((ax * Bl x₀ - al * Bmov x₀) / (x₀ - zl)) x₀ := by
  intro Δ Bl Bmov
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx₀_Icc : x₀ ∈ Set.Icc lo hi := Ioo_subset_Icc_self hx₀
  have hΔ₀ : 0 < Δ x₀ := hΔ x₀ hx₀_Icc
  have hac0 : 0 < ac := by linarith
  have hax0 : 0 < ax := by linarith
  let tfn : ℝ → ℝ → ℝ := fun x u ↦ c + (x - c) * u
  have ht_cont : Continuous (fun p : ℝ × ℝ ↦ tfn p.1 p.2) :=
    continuous_const.add ((continuous_fst.sub continuous_const).mul continuous_snd)
  have hR_comp : Continuous (fun p : ℝ × ℝ ↦ R (tfn p.1 p.2)) := hR_cont.comp ht_cont
  have hΔ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1) (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
    (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (tfn p.1 p.2 - zl)⁻¹)
      (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
    (ht_cont.sub continuous_const).continuousOn.inv₀ fun p hp ↦ hzl p.1 hp.1 p.2 hp.2
  let F : ℝ → ℝ → ℝ := fun x u ↦
    al * Δ x ^ (ac + ax + 1) * u ^ ac * (1 - u) ^ ax * R (tfn x u) / (tfn x u - zl)
  let F' : ℝ → ℝ → ℝ := fun x u ↦
    al * Δ x ^ (ac + ax) * u ^ ac * (1 - u) ^ ax *
      (s * (1 + ac + ax) * R (tfn x u) * (tfn x u - zl)⁻¹ +
        Δ x * u * R' (tfn x u) * (tfn x u - zl)⁻¹ -
        Δ x * u * R (tfn x u) * ((tfn x u - zl)⁻¹) ^ 2)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc 0 1) := by
    have hpΔ : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1 ^ (ac + ax + 1))
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      hΔ_cont.rpow_const fun p hp ↦ Or.inl (hΔ p.1 hp.1).ne'
    refine (((((continuousOn_const (c := al).mul hpΔ).mul (continuousOn_snd_rpow hac0.le)).mul
      (continuousOn_one_sub_snd_rpow hax0.le)).mul hR_comp.continuousOn).mul
      hinv_cont).congr fun p _ ↦ ?_
    dsimp only [F]; exact (div_eq_mul_inv _ _).symm
  have hF'_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc 0 1) := by
    have hpΔ : ContinuousOn (fun p : ℝ × ℝ ↦ Δ p.1 ^ (ac + ax))
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      hΔ_cont.rpow_const fun p hp ↦ Or.inl (hΔ p.1 hp.1).ne'
    have hdu := hΔ_cont.mul continuous_snd.continuousOn
    have hb1 : ContinuousOn (fun p : ℝ × ℝ ↦
        s * (1 + ac + ax) * R (tfn p.1 p.2) * (tfn p.1 p.2 - zl)⁻¹)
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      (continuousOn_const.mul hR_comp.continuousOn).mul hinv_cont
    have hb2 : ContinuousOn (fun p : ℝ × ℝ ↦
        Δ p.1 * p.2 * R' (tfn p.1 p.2) * (tfn p.1 p.2 - zl)⁻¹)
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      (hdu.mul hR'_cont).mul hinv_cont
    have hb3 : ContinuousOn (fun p : ℝ × ℝ ↦
        Δ p.1 * p.2 * R (tfn p.1 p.2) * ((tfn p.1 p.2 - zl)⁻¹) ^ 2)
        (Set.Icc lo hi ×ˢ Set.Icc 0 1) :=
      (hdu.mul hR_comp.continuousOn).mul (hinv_cont.pow 2)
    exact ((((continuousOn_const.mul hpΔ).mul (continuousOn_snd_rpow hac0.le)).mul
      (continuousOn_one_sub_snd_rpow hax0.le)).mul ((hb1.add hb2).sub hb3))
  have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · u) (F' x u) x := by
    intro u hu x hx
    have hxIcc := Ioo_subset_Icc_self hx
    have hΔp : 0 < Δ x := hΔ x hxIcc
    have hdl : tfn x u - zl ≠ 0 := hzl x hxIcc u hu
    have hd_Δ : HasDerivAt (fun x' : ℝ ↦ Δ x' ^ (ac + ax + 1))
        ((1 + ac + ax) * Δ x ^ (ac + ax) * s) x := by
      have hlin : HasDerivAt Δ s x := by
        simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x c)).const_mul s
      refine (hlin.rpow_const (p := ac + ax + 1) (Or.inl hΔp.ne')).congr_deriv ?_
      rw [add_sub_cancel_right]; ring
    have hd_t : HasDerivAt (fun x' : ℝ ↦ tfn x' u) u x := by
      have h := (hasDerivAt_const x c).add
        (((hasDerivAt_id x).sub (hasDerivAt_const x c)).mul_const u)
      exact h.congr_deriv (by ring)
    have hd_R : HasDerivAt (fun x' : ℝ ↦ R (tfn x' u)) (u * R' (tfn x u)) x := by
      refine ((hR_deriv x hxIcc u hu).comp x hd_t).congr_deriv ?_
      ring
    have hd_inv : HasDerivAt (fun x' : ℝ ↦ (tfn x' u - zl)⁻¹) (-u / (tfn x u - zl) ^ 2) x := by
      have h := (hd_t.sub (hasDerivAt_const x zl)).inv hdl
      simp only [Pi.sub_apply] at h
      exact h.congr_deriv (by ring)
    have hd_prod := ((hd_Δ.const_mul al).mul_const (u ^ ac * (1 - u) ^ ax)).mul (hd_R.mul hd_inv)
    have hF_eq : (F · u) = fun x' : ℝ ↦
        (al * Δ x' ^ (ac + ax + 1) * (u ^ ac * (1 - u) ^ ax)) *
          (R (tfn x' u) * (tfn x' u - zl)⁻¹) := by
      funext x'; dsimp only [F]; ring
    rw [hF_eq]
    refine hd_prod.congr_deriv ?_
    have hΔpow : Δ x ^ (ac + ax + 1) = Δ x ^ (ac + ax) * Δ x := by
      rw [Real.rpow_add hΔp, Real.rpow_one]
    simp only [Pi.mul_apply]
    dsimp only [F']
    set d := tfn x u - zl
    set r0 := R (tfn x u)
    set r1 := R' (tfn x u)
    rw [hΔpow]
    field_simp [hdl]
    ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn zero_le_one hx₀ hF_cont hF'_cont hdiff
  have hR_slice : Continuous (fun u : ℝ ↦ R (tfn x₀ u)) :=
    hR_cont.comp (ht_cont.comp (continuous_const.prodMk continuous_id))
  have hinv_u : ContinuousOn (fun u : ℝ ↦ (tfn x₀ u - zl)⁻¹) (Set.Icc 0 1) :=
    hinv_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hx₀_Icc, hu⟩
  let target : ℝ → ℝ := fun u ↦
    s * al * ax * Δ x₀ ^ (ac + ax) * u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u) / (tfn x₀ u - zl)
  have htarget_int : (∫ u in (0 : ℝ)..1, target u) = (ax * Bl x₀ - al * Bmov x₀) / (x₀ - zl) := by
    have hBl_int : IntervalIntegrable (F x₀) volume 0 1 :=
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hu ↦ ⟨hx₀_Icc, hu⟩).intervalIntegrable_of_Icc zero_le_one
    have hBmov_int : IntervalIntegrable (fun u : ℝ ↦
        -s * ax * Δ x₀ ^ (ac + ax) * u ^ ac * (1 - u) ^ (ax - 1) * R (tfn x₀ u)) volume 0 1 :=
      (continuous_unit_rpow_mul hac0.le (by linarith : 0 ≤ ax - 1) hR_slice _).intervalIntegrable
        _ _
    dsimp only [Bl, Bmov]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hBl_int.const_mul ax) (hBmov_int.const_mul al),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hdl : tfn x₀ u - zl ≠ 0 := hzl x₀ hx₀_Icc u (Ioo_subset_Icc_self hu)
    have hΔ₀_pow : Δ x₀ ^ (ac + ax + 1) = Δ x₀ ^ (ac + ax) * Δ x₀ := by
      rw [Real.rpow_add hΔ₀, Real.rpow_one]
    have hpow_1u : (1 - u) ^ ax = (1 - u) ^ (ax - 1) * (1 - u) := rpow_eq_pred_mul h1u_pos
    have halg : s * Δ x₀ * (1 - u) + (tfn x₀ u - zl) = x₀ - zl := by
      have hxs : s * Δ x₀ = x₀ - c := by dsimp [Δ]; rw [← mul_assoc, hs2, one_mul]
      rw [hxs]; dsimp only [tfn]; ring
    dsimp only [target, F]
    rw [hΔ₀_pow, hpow_1u]
    set d := tfn x₀ u - zl
    set r0 := R (tfn x₀ u)
    field_simp [hdl, hx₀l]
    rw [← halg]
    rcases hs with rfl | rfl <;> ring
  let H : ℝ → ℝ := fun u ↦
    s * al * Δ x₀ ^ (ac + ax) * u ^ (ac + 1) * (1 - u) ^ ax * R (tfn x₀ u) / (tfn x₀ u - zl)
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    refine ((continuous_unit_rpow_mul (by linarith : 0 ≤ ac + 1) hax0.le hR_slice
      (s * al * Δ x₀ ^ (ac + ax))).continuousOn.mul hinv_u).congr fun u _ ↦ ?_
    dsimp only [H]; exact (div_eq_mul_inv _ _).symm
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (F' x₀ u - target u) u := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hdl : tfn x₀ u - zl ≠ 0 := hzl x₀ hx₀_Icc u (Ioo_subset_Icc_self hu)
    have hd_u : HasDerivAt (fun s' : ℝ ↦ s' ^ (ac + 1)) ((ac + 1) * u ^ ac) u := by
      have hb := Real.hasDerivAt_rpow_const (p := ac + 1) (Or.inl hu_pos.ne')
      exact hb.congr_deriv (by rw [add_sub_cancel_right])
    have hd_1u : HasDerivAt (fun s' : ℝ ↦ (1 - s') ^ ax) (-ax * (1 - u) ^ (ax - 1)) u := by
      have hb := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).rpow_const
        (p := ax) (Or.inl h1u_pos.ne')
      exact hb.congr_deriv (by simp)
    have hd_tu : HasDerivAt (fun s' : ℝ ↦ tfn x₀ s') (x₀ - c) u := by
      have hb := (hasDerivAt_const u c).add ((hasDerivAt_id u).const_mul (x₀ - c))
      exact hb.congr_deriv (by simp)
    have hd_Ru : HasDerivAt (fun s' : ℝ ↦ R (tfn x₀ s')) ((x₀ - c) * R' (tfn x₀ u)) u := by
      refine ((hR_deriv x₀ hx₀_Icc u (Ioo_subset_Icc_self hu)).comp u hd_tu).congr_deriv ?_
      ring
    have hd_inv : HasDerivAt (fun s' : ℝ ↦ (tfn x₀ s' - zl)⁻¹)
        (-(x₀ - c) / (tfn x₀ u - zl) ^ 2) u := by
      have h := (hd_tu.sub (hasDerivAt_const u zl)).inv hdl
      simp only [Pi.sub_apply] at h
      exact h.congr_deriv (by ring)
    have hd_prod := (((hd_u.const_mul (s * al * Δ x₀ ^ (ac + ax))).mul hd_1u).mul
      (hd_Ru.mul hd_inv))
    have hH_eq : H = fun s' : ℝ ↦
        (s * al * Δ x₀ ^ (ac + ax) * s' ^ (ac + 1) * (1 - s') ^ ax) *
          (R (tfn x₀ s') * (tfn x₀ s' - zl)⁻¹) := by
      funext s'; dsimp only [H]; ring
    rw [hH_eq]
    refine hd_prod.congr_deriv ?_
    have hpow_u : u ^ (ac + 1) = u ^ ac * u := by rw [Real.rpow_add hu_pos, Real.rpow_one]
    have hpow_1u : (1 - u) ^ ax = (1 - u) ^ (ax - 1) * (1 - u) := rpow_eq_pred_mul h1u_pos
    have hxc : x₀ - c = s * Δ x₀ := by dsimp [Δ]; rw [← mul_assoc, hs2, one_mul]
    dsimp only [F', target]
    simp only [Pi.mul_apply]
    set d := tfn x₀ u - zl
    set r0 := R (tfn x₀ u)
    set r1 := R' (tfn x₀ u)
    rw [hxc, hpow_u, hpow_1u]
    field_simp [hdl]
    rcases hs with rfl | rfl <;> ring
  have hF'_int0 : IntervalIntegrable (F' x₀) volume 0 1 :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hu ↦ ⟨hx₀_Icc, hu⟩).intervalIntegrable_of_Icc zero_le_one
  have htarget_int0 : IntervalIntegrable target volume 0 1 := by
    refine (((continuous_unit_rpow_mul hac0.le (by linarith : 0 ≤ ax - 1) hR_slice
      _).continuousOn.mul hinv_u).congr
      fun u _ ↦ (div_eq_mul_inv _ _).symm).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hH_cont hH_deriv (hF'_int0.sub htarget_int0)
  have hH0 : H 0 = 0 := by simp [H, Real.zero_rpow (by linarith : ac + 1 ≠ 0)]
  have hH1 : H 1 = 0 := by simp [H, Real.zero_rpow hax0.ne']
  rw [hH0, hH1, sub_zero, intervalIntegral.integral_sub hF'_int0 htarget_int0, sub_eq_zero,
    htarget_int] at hftc
  exact hd_int.congr_deriv hftc

/-! ### 3. Endpoint Specialization to `arrangementBetaEntry` -/

private noncomputable def masterRem {n : ℕ} (z a : Fin n → ℝ) (j₀ j₁ : Fin n) (t : ℝ) : ℝ :=
  ∏ k ∈ (Finset.univ.erase j₀).erase j₁, |t - z k| ^ a k

private noncomputable def masterRemDeriv {n : ℕ} (z a : Fin n → ℝ) (j₀ j₁ : Fin n) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * masterRem z a j₀ j₁ t / (t - z k)

private lemma continuous_abs_rpow_gt {a : ℝ} (ha : 1 < a) : Continuous (fun u : ℝ ↦ |u| ^ a) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (arrangement_hasDerivAt_abs_rpow ha u).differentiableAt.continuousAt

private lemma continuous_masterRem {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 1 < a k) (j₀ j₁ : Fin n) : Continuous (masterRem z a j₀ j₁) := by
  refine continuous_finsetProd _ fun k _ ↦ ?_
  exact (continuous_abs_rpow_gt (ha k)).comp (continuous_id.sub continuous_const)

private lemma hasDerivAt_masterRem {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 1 < a k) (j₀ j₁ : Fin n) {t : ℝ}
    (hne : ∀ k ∈ (Finset.univ.erase j₀).erase j₁, t ≠ z k) :
    HasDerivAt (masterRem z a j₀ j₁) (masterRemDeriv z a j₀ j₁ t) t := by
  have h_each : ∀ k ∈ (Finset.univ.erase j₀).erase j₁,
      HasDerivAt (fun s : ℝ ↦ |s - z k| ^ a k)
        (a k * (|t - z k| ^ a k / (t - z k))) t := fun k _ ↦ by
    refine ((arrangement_hasDerivAt_abs_rpow (ha k) (t - z k)).comp t
      ((hasDerivAt_id t).sub (hasDerivAt_const t (z k)))).congr_deriv ?_
    simp
  refine (HasDerivAt.fun_finsetProd h_each).congr_deriv ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [smul_eq_mul]
  rw [masterRem, ← Finset.mul_prod_erase ((Finset.univ.erase j₀).erase j₁) _ hk]
  have hsub : t - z k ≠ 0 := sub_ne_zero.mpr (hne k hk)
  field_simp [hsub]

private lemma arrangementMasterFn_eq_mul_masterRem {n : ℕ} (z a : Fin n → ℝ) {j₀ j₁ : Fin n}
    (hj : j₀ ≠ j₁) (t : ℝ) :
    arrangementMasterFn z a t = |t - z j₀| ^ a j₀ * |t - z j₁| ^ a j₁ * masterRem z a j₀ j₁ t := by
  rw [arrangementMasterFn_apply, masterRem,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase (Finset.univ.erase j₀) _
      (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₁⟩)]
  ring

private lemma masterRem_update_eq {n : ℕ} (z a : Fin n → ℝ) (j₀ j₁ i : Fin n)
    (hi : i = j₀ ∨ i = j₁) (x t : ℝ) :
    masterRem (Function.update z i x) a j₀ j₁ t = masterRem z a j₀ j₁ t := by
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  rcases hi with rfl | rfl
  · rw [Function.update_of_ne hk.2.1]
  · rw [Function.update_of_ne hk.1]

private lemma ne_of_mem_endpoint_nbhd {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (j : Fin (n - 1)) (isRight : Bool) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    let i : Fin n := if isRight then j₁ else j₀
    let cIdx : Fin n := if isRight then j₀ else j₁
    ∀ x ∈ Set.Icc (nbhdLo z i) (nbhdHi z i), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ k ∈ (Finset.univ.erase j₀).erase j₁, z cIdx + (x - z cIdx) * u - z k ≠ 0 := by
  intro j₀ j₁ i cIdx x hx u hu k hk
  have hj₀₁_lt : j₀ < j₁ := by simp [j₀, j₁, Fin.lt_def]
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  cases isRight
  · dsimp only [i, cIdx] at hx ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    have hxc : x < z j₁ := lt_of_le_of_lt hx.2 (nbhdHi_lt_of_lt hz hj₀₁_lt)
    have htx : x ≤ z j₁ + (x - z j₁) * u := by nlinarith [hu.2, sub_pos.mpr hxc]
    have htz₁ : z j₁ + (x - z j₁) * u ≤ z j₁ := by nlinarith [hu.1, sub_pos.mpr hxc]
    rcases lt_or_gt_of_ne hk.2.1 with hlt | hgt
    · have hzk : z k < x := (nbhdLo_gt_of_lt hz hlt).trans_le hx.1
      linarith
    · have h1k : j₁ < k := Fin.lt_def.mpr <| by
        have : j₀.val < k.val := hgt
        have : k.val ≠ j₁.val := fun h ↦ hk.1 (Fin.ext h)
        dsimp [j₀, j₁] at *; omega
      have hzk : z j₁ < z k := hz h1k
      linarith
  · dsimp only [i, cIdx] at hx ⊢
    simp only [↓reduceIte] at hx ⊢
    have hcx : z j₀ < x := lt_of_lt_of_le (nbhdLo_gt_of_lt hz hj₀₁_lt) hx.1
    have htz₀ : z j₀ ≤ z j₀ + (x - z j₀) * u := by nlinarith [hu.1, sub_pos.mpr hcx]
    have htx : z j₀ + (x - z j₀) * u ≤ x := by nlinarith [hu.2, sub_pos.mpr hcx]
    rcases lt_or_gt_of_ne hk.1 with hlt | hgt
    · have hkj₀ : k < j₀ := Fin.lt_def.mpr <| by
        have : k.val < j₁.val := hlt
        have : k.val ≠ j₀.val := fun h ↦ hk.2.1 (Fin.ext h)
        dsimp [j₀, j₁] at *; omega
      have hzk : z k < z j₀ := hz hkj₀
      linarith
    · have hzk : x < z k := lt_of_le_of_lt hx.2 (nbhdHi_lt_of_lt hz hgt)
      linarith

private lemma arrangementBetaEntry_endpoint_uForm {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (a : Fin n → ℝ) (j : Fin (n - 1)) (isRight : Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (nbhdLo z (if isRight then ⟨j.val + 1, by omega⟩ else ⟨j.val, by omega⟩))
      (nbhdHi z (if isRight then ⟨j.val + 1, by omega⟩ else ⟨j.val, by omega⟩))) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    let i : Fin n := if isRight then j₁ else j₀
    let cIdx : Fin n := if isRight then j₀ else j₁
    let s : ℝ := if isRight then 1 else -1
    let Δ : ℝ := s * (x - z cIdx)
    let z' := Function.update z i x
    (arrangementBetaEntry z' a j cIdx = ∫ u in (0 : ℝ)..1,
      s * a cIdx * Δ ^ (a cIdx + a i) * u ^ (a cIdx - 1) * (1 - u) ^ a i *
        masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u)) ∧
    (arrangementBetaEntry z' a j i = ∫ u in (0 : ℝ)..1,
      -s * a i * Δ ^ (a cIdx + a i) * u ^ a cIdx * (1 - u) ^ (a i - 1) *
        masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u)) ∧
    (∀ l : Fin n, l ≠ j₀ → l ≠ j₁ →
      arrangementBetaEntry z' a j l = ∫ u in (0 : ℝ)..1,
        a l * Δ ^ (a cIdx + a i + 1) * u ^ a cIdx * (1 - u) ^ a i *
          masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u) / (z cIdx + (x - z cIdx) * u - z l)) := by
  intro j₀ j₁ i cIdx s Δ z'
  have hj₀₁_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj₀₁_lt : j₀ < j₁ := by simp [j₀, j₁, Fin.lt_def]
  have hi_ne_c : i ≠ cIdx := by cases isRight <;> simp [i, cIdx, hj₀₁_ne, hj₀₁_ne.symm]
  have hs2 : s * s = 1 := by cases isRight <;> norm_num [s]
  have hΔ_pos : 0 < Δ := by
    cases isRight
    · dsimp [Δ, s, cIdx]; linarith [lt_of_le_of_lt hx.2 (nbhdHi_lt_of_lt hz hj₀₁_lt)]
    · dsimp [Δ, s, cIdx]; linarith [lt_of_lt_of_le (nbhdLo_gt_of_lt hz hj₀₁_lt) hx.1]
  have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
  have hxc_eq : x - z cIdx = s * Δ := by dsimp [Δ]; rw [← mul_assoc, hs2, one_mul]
  have hz'_i : z' i = x := Function.update_self i x z
  have hz'_c : z' cIdx = z cIdx := Function.update_of_ne hi_ne_c.symm x z
  have hinterval : ∀ f : ℝ → ℝ,
      ∫ t in z' j₀..z' j₁, f t = Δ * ∫ u in (0 : ℝ)..1, f (z cIdx + (x - z cIdx) * u) := by
    intro f
    have hcomp := intervalIntegral.smul_integral_comp_add_mul
      f (x - z cIdx) (z cIdx) (a := 0) (b := 1)
    have h0 : z cIdx + (x - z cIdx) * 0 = z cIdx := by ring
    have h1 : z cIdx + (x - z cIdx) * 1 = x := by ring
    rw [h0, h1, smul_eq_mul] at hcomp
    cases isRight
    · have hzj₀ : z' j₀ = x := hz'_i
      have hzj₁ : z' j₁ = z cIdx := hz'_c
      have hsym : ∫ t in z' j₀..z' j₁, f t = -∫ t in z cIdx..x, f t := by
        rw [hzj₀, hzj₁, intervalIntegral.integral_symm]
      rw [hsym, ← hcomp, hxc_eq]
      dsimp [s]; ring
    · have hzj₀ : z' j₀ = z cIdx := hz'_c
      have hzj₁ : z' j₁ = x := hz'_i
      rw [hzj₀, hzj₁, ← hcomp, hxc_eq]
      dsimp [s]; ring
  have hmaster : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      arrangementMasterFn z' a (z cIdx + (x - z cIdx) * u) =
        Δ ^ (a cIdx + a i) * u ^ a cIdx * (1 - u) ^ a i *
          masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u) := by
    intro u hu
    have hi_or : i = j₀ ∨ i = j₁ := by cases isRight <;> simp [i]
    rw [arrangementMasterFn_eq_mul_masterRem z' a hj₀₁_ne, masterRem_update_eq z a j₀ j₁ i hi_or]
    have hpair : |z cIdx + (x - z cIdx) * u - z' j₀| ^ a j₀ *
          |z cIdx + (x - z cIdx) * u - z' j₁| ^ a j₁ =
        |z cIdx + (x - z cIdx) * u - z' cIdx| ^ a cIdx *
          |z cIdx + (x - z cIdx) * u - z' i| ^ a i := by
      cases isRight
      · dsimp only [i, cIdx]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · dsimp only [i, cIdx]; simp only [↓reduceIte]
    have htc : z cIdx + (x - z cIdx) * u - z' cIdx = s * (Δ * u) := by
      rw [hz'_c]; linear_combination u * hxc_eq
    have hti : z cIdx + (x - z cIdx) * u - z' i = -s * (Δ * (1 - u)) := by
      rw [hz'_i]; linear_combination (u - 1) * hxc_eq
    have htc_abs : |z cIdx + (x - z cIdx) * u - z' cIdx| = Δ * u := by
      rw [htc, abs_mul, show |s| = 1 by cases isRight <;> simp [s], one_mul,
        abs_of_pos (mul_pos hΔ_pos hu.1)]
    have hti_abs : |z cIdx + (x - z cIdx) * u - z' i| = Δ * (1 - u) := by
      rw [hti, abs_mul, show |-s| = 1 by cases isRight <;> simp [s], one_mul,
        abs_of_pos (mul_pos hΔ_pos (sub_pos.mpr hu.2))]
    rw [hpair, htc_abs, hti_abs, Real.mul_rpow hΔ_pos.le hu.1.le,
      Real.mul_rpow hΔ_pos.le (sub_pos.mpr hu.2).le, Real.rpow_add hΔ_pos]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [arrangementBetaEntry_apply]
    change a cIdx * (∫ t in z' j₀..z' j₁, arrangementMasterFn z' a t / (t - z' cIdx)) = _
    rw [hinterval, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    rw [hmaster u hu, hz'_c]
    have htc : z cIdx + (x - z cIdx) * u - z cIdx = s * (Δ * u) := by
      linear_combination u * hxc_eq
    rw [htc, rpow_eq_pred_mul hu.1]
    set M := masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u)
    have hs_ne : s ≠ 0 := by cases isRight <;> norm_num [s]
    have hu_ne : u ≠ 0 := hu.1.ne'
    calc
      a cIdx * (Δ * (Δ ^ (a cIdx + a i) * (u ^ (a cIdx - 1) * u) * (1 - u) ^ a i * M /
          (s * (Δ * u))))
        = (s * s) * (a cIdx * Δ ^ (a cIdx + a i) * u ^ (a cIdx - 1) * (1 - u) ^ a i * M) *
            (Δ * u) / (s * (Δ * u)) := by rw [hs2]; ring
      _ = _ := by field_simp [hs_ne, hΔ_ne, hu_ne]
  · rw [arrangementBetaEntry_apply]
    change a i * (∫ t in z' j₀..z' j₁, arrangementMasterFn z' a t / (t - z' i)) = _
    rw [hinterval, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    rw [hmaster u hu, hz'_i]
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hti : z cIdx + (x - z cIdx) * u - x = -s * (Δ * (1 - u)) := by
      linear_combination (u - 1) * hxc_eq
    rw [hti, rpow_eq_pred_mul h1u_pos]
    set M := masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u)
    have hs_ne : s ≠ 0 := by cases isRight <;> norm_num [s]
    have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
    calc
      a i * (Δ * (Δ ^ (a cIdx + a i) * u ^ a cIdx * ((1 - u) ^ (a i - 1) * (1 - u)) * M /
          (-s * (Δ * (1 - u)))))
        = (s * s) * (a i * Δ ^ (a cIdx + a i) * u ^ a cIdx * (1 - u) ^ (a i - 1) * M) *
            (Δ * (1 - u)) / (-s * (Δ * (1 - u))) := by rw [hs2]; ring
      _ = _ := by field_simp [hs_ne, hΔ_ne, h1u_ne]
  · intro l hlj₀ hlj₁
    have hli : l ≠ i := by cases isRight <;> simp [i, hlj₀, hlj₁]
    have hz'_l : z' l = z l := Function.update_of_ne hli x z
    rw [arrangementBetaEntry_apply]
    change a l * (∫ t in z' j₀..z' j₁, arrangementMasterFn z' a t / (t - z' l)) = _
    rw [hinterval, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    simp_rw [hz'_l]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
    rw [hmaster u hu]
    conv_rhs => rw [Real.rpow_add hΔ_pos, Real.rpow_one]
    ring

private lemma arrangementBetaEntry_hasDerivAt_endpoint_aux {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (j : Fin (n - 1))
    (isRight : Bool) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    let i : Fin n := if isRight then j₁ else j₀
    let cIdx : Fin n := if isRight then j₀ else j₁
    (HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j cIdx)
      ((a i * arrangementBetaEntry z a j cIdx - a cIdx * arrangementBetaEntry z a j i) /
        (z i - z cIdx)) (z i)) ∧
    (∀ l : Fin n, l ≠ j₀ → l ≠ j₁ →
      HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j l)
        ((a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
          (z i - z l)) (z i)) := by
  intro j₀ j₁ i cIdx
  let s : ℝ := if isRight then 1 else -1
  have hs : s = 1 ∨ s = -1 := by cases isRight <;> simp [s]
  have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
  have hj₀₁_lt : j₀ < j₁ := by simp [j₀, j₁, Fin.lt_def]
  have hzi : z i ∈ Set.Ioo (nbhdLo z i) (nbhdHi z i) := mem_Ioo_nbhd hz i
  have hΔ : ∀ x ∈ Set.Icc (nbhdLo z i) (nbhdHi z i), 0 < s * (x - z cIdx) := by
    intro x hx
    cases isRight
    · dsimp [s, cIdx]; linarith [lt_of_le_of_lt hx.2 (nbhdHi_lt_of_lt hz hj₀₁_lt)]
    · dsimp [s, cIdx]; linarith [lt_of_lt_of_le (nbhdLo_gt_of_lt hz hj₀₁_lt) hx.1]
  have hne_all := ne_of_mem_endpoint_nbhd hz j isRight
  dsimp only at hne_all
  have hR_cont : Continuous (masterRem z a j₀ j₁) := continuous_masterRem z ha1 j₀ j₁
  have hR'_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ masterRemDeriv z a j₀ j₁ (z cIdx + (p.1 - z cIdx) * p.2))
      (Set.Icc (nbhdLo z i) (nbhdHi z i) ×ˢ Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun k hk ↦ ?_
    have hnum : ContinuousOn
        (fun p : ℝ × ℝ ↦ a k * masterRem z a j₀ j₁ (z cIdx + (p.1 - z cIdx) * p.2))
        (Set.Icc (nbhdLo z i) (nbhdHi z i) ×ˢ Set.Icc 0 1) :=
      (continuousOn_const.mul (hR_cont.comp (continuous_const.add
        ((continuous_fst.sub continuous_const).mul continuous_snd))).continuousOn)
    refine hnum.div ((continuous_const.add
        ((continuous_fst.sub continuous_const).mul continuous_snd)).sub
      continuous_const).continuousOn fun p hp ↦ hne_all p.1 hp.1 p.2 hp.2 k hk
  have hR_deriv : ∀ x ∈ Set.Icc (nbhdLo z i) (nbhdHi z i), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (masterRem z a j₀ j₁) (masterRemDeriv z a j₀ j₁ (z cIdx + (x - z cIdx) * u))
        (z cIdx + (x - z cIdx) * u) :=
    fun x hx u hu ↦ hasDerivAt_masterRem z ha1 j₀ j₁ fun k hk ↦
      sub_ne_zero.mp (hne_all x hx u hu k hk)
  have hu_self : Set.EqOn (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j cIdx)
      (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1,
        s * a cIdx * (s * (x - z cIdx)) ^ (a cIdx + a i) * u ^ (a cIdx - 1) * (1 - u) ^ a i *
          masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u))
      (Set.Ioo (nbhdLo z i) (nbhdHi z i)) := fun x hx ↦
    (arrangementBetaEntry_endpoint_uForm hz a j isRight (Ioo_subset_Icc_self hx)).1
  have hu_mov : arrangementBetaEntry z a j i =
      ∫ u in (0 : ℝ)..1,
        -s * a i * (s * (z i - z cIdx)) ^ (a cIdx + a i) * u ^ a cIdx * (1 - u) ^ (a i - 1) *
          masterRem z a j₀ j₁ (z cIdx + (z i - z cIdx) * u) := by
    have h := (arrangementBetaEntry_endpoint_uForm hz a j isRight (Ioo_subset_Icc_self hzi)).2.1
    rw [Function.update_eq_self] at h
    exact h
  have hu_fix : arrangementBetaEntry z a j cIdx =
      ∫ u in (0 : ℝ)..1,
        s * a cIdx * (s * (z i - z cIdx)) ^ (a cIdx + a i) * u ^ (a cIdx - 1) * (1 - u) ^ a i *
          masterRem z a j₀ j₁ (z cIdx + (z i - z cIdx) * u) := by
    have h := hu_self hzi
    dsimp only at h
    rw [Function.update_eq_self] at h
    exact h
  constructor
  · have hd := parametric_endpoint_self_hasDerivAt hs hzi (ha1 cIdx) (ha1 i) hΔ
      hR_cont hR'_cont hR_deriv
    dsimp only at hd
    rw [← hu_fix, ← hu_mov] at hd
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hzi) hu_self)
  · intro l hlj₀ hlj₁
    have hli : l ≠ i := by cases isRight <;> simp [i, hlj₀, hlj₁]
    have hzil : z i - z l ≠ 0 := sub_ne_zero.mpr (hz.injective.ne hli.symm)
    have hzl : ∀ x ∈ Set.Icc (nbhdLo z i) (nbhdHi z i), ∀ u ∈ Set.Icc (0 : ℝ) 1,
        z cIdx + (x - z cIdx) * u - z l ≠ 0 := fun x hx u hu ↦
      hne_all x hx u hu l (Finset.mem_erase.mpr ⟨hlj₁, Finset.mem_erase.mpr ⟨hlj₀, mem_univ l⟩⟩)
    have hu_l : Set.EqOn (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j l)
        (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1,
          a l * (s * (x - z cIdx)) ^ (a cIdx + a i + 1) * u ^ a cIdx * (1 - u) ^ a i *
            masterRem z a j₀ j₁ (z cIdx + (x - z cIdx) * u) / (z cIdx + (x - z cIdx) * u - z l))
        (Set.Ioo (nbhdLo z i) (nbhdHi z i)) := fun x hx ↦
      (arrangementBetaEntry_endpoint_uForm hz a j isRight (Ioo_subset_Icc_self hx)).2.2
        l hlj₀ hlj₁
    have hu_l0 : arrangementBetaEntry z a j l =
        ∫ u in (0 : ℝ)..1,
          a l * (s * (z i - z cIdx)) ^ (a cIdx + a i + 1) * u ^ a cIdx * (1 - u) ^ a i *
            masterRem z a j₀ j₁ (z cIdx + (z i - z cIdx) * u) /
              (z cIdx + (z i - z cIdx) * u - z l) := by
      have h := hu_l hzi
      dsimp only at h
      rw [Function.update_eq_self] at h
      exact h
    have hd := parametric_endpoint_other_hasDerivAt (al := a l) hs hzi (ha1 cIdx) (ha1 i) hΔ hzl
      hzil hR_cont hR'_cont hR_deriv
    dsimp only at hd
    rw [← hu_l0, ← hu_mov] at hd
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hzi) hu_l)

/-- Knizhnik–Zamolodchikov derivative of $B^{\mathbb{R}}_{j, j+1}(z)$ with respect to the left
endpoint $z_j$ for strictly increasing $z$ and exponents $a_k > 2$. -/
theorem arrangementBetaEntry_hasDerivAt_left_succ {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (j : Fin (n - 1)) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z j₀ x) a j j₁)
      ((a j₀ * arrangementBetaEntry z a j j₁ - a j₁ * arrangementBetaEntry z a j j₀) /
        (z j₀ - z j₁)) (z j₀) :=
  (arrangementBetaEntry_hasDerivAt_endpoint_aux hz ha j false).1

/-- Knizhnik–Zamolodchikov derivative of $B^{\mathbb{R}}_{j, l}(z)$ ($l \notin \{j, j + 1\}$) with
respect to the left endpoint $z_j$ for strictly increasing $z$ and exponents $a_k > 2$. -/
theorem arrangementBetaEntry_hasDerivAt_left_other {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (j : Fin (n - 1))
    {l : Fin n} (hl₀ : l.val ≠ j.val) (hl₁ : l.val ≠ j.val + 1) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z j₀ x) a j l)
      ((a j₀ * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j j₀) /
        (z j₀ - z l)) (z j₀) :=
  (arrangementBetaEntry_hasDerivAt_endpoint_aux hz ha j false).2 l
    (fun h ↦ hl₀ (congrArg Fin.val h)) (fun h ↦ hl₁ (congrArg Fin.val h))

/-- Knizhnik–Zamolodchikov derivative of $B^{\mathbb{R}}_{j, j}(z)$ with respect to the right
endpoint $z_{j+1}$ for strictly increasing $z$ and exponents $a_k > 2$. -/
theorem arrangementBetaEntry_hasDerivAt_right_pred {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (j : Fin (n - 1)) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z j₁ x) a j j₀)
      ((a j₁ * arrangementBetaEntry z a j j₀ - a j₀ * arrangementBetaEntry z a j j₁) /
        (z j₁ - z j₀)) (z j₁) :=
  (arrangementBetaEntry_hasDerivAt_endpoint_aux hz ha j true).1

/-- Knizhnik–Zamolodchikov derivative of $B^{\mathbb{R}}_{j, l}(z)$ ($l \notin \{j, j + 1\}$) with
respect to the right endpoint $z_{j+1}$ for strictly increasing $z$ and exponents $a_k > 2$. -/
theorem arrangementBetaEntry_hasDerivAt_right_other {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (j : Fin (n - 1))
    {l : Fin n} (hl₀ : l.val ≠ j.val) (hl₁ : l.val ≠ j.val + 1) :
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z j₁ x) a j l)
      ((a j₁ * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j j₁) /
        (z j₁ - z l)) (z j₁) :=
  (arrangementBetaEntry_hasDerivAt_endpoint_aux hz ha j true).2 l
    (fun h ↦ hl₀ (congrArg Fin.val h)) (fun h ↦ hl₁ (congrArg Fin.val h))

end Real
end
