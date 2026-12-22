/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.GrunskyKernel
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Higher-Order Schwarzian Derivatives and Diagonal Koebe Formula

This module defines the two-variable higher-order Schwarzian derivatives $G_f^{[p,q]}(z, w)$
and diagonal higher-order Schwarzian derivatives $S_f^{[p,q]}(z)$ for schlicht functions
$f \in \mathcal{S}$, establishes joint analyticity, order symmetry, specialization to the
classical Schwarzian $S_f^{[1,1]} = \frac{1}{6} S(f)$, Grunsky power-series expansions, and the
diagonal Koebe series identity.

## Main declarations

* `Complex.higherSchwarzianGen`, `Complex.higherSchwarzianGen_def`,
  `Complex.higherSchwarzian`, `Complex.higherSchwarzian_def`.
* `Complex.analyticOnNhd_higherSchwarzianGen`, `Complex.differentiableOn_higherSchwarzian`,
  `Complex.higherSchwarzianGen_comm`, `Complex.higherSchwarzian_comm`,
  `Complex.higherSchwarzian_one_one`.
* `Complex.hasSum_higherSchwarzianGen`, `Complex.hasSum_higherSchwarzian`,
  `Complex.higherSchwarzianGen_koebeFun`, `Complex.hasSum_grunsky_koebe_diagonal`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope f w z ≠ 0 := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [dslope_same]
    exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hw
  · rw [dslope_of_ne _ hzw, slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr fun hfz ↦ hzw (hf.injOn hz hw hfz)) (sub_ne_zero.mpr hzw)

private lemma iteratedDeriv_add_index (m n : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv n g) = iteratedDeriv (m + n) g := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-! ### Higher-order Schwarzian derivatives and Koebe diagonal evaluation -/

/-- Two-variable higher-order Schwarzian derivative
$G_f^{[p, q]}(z, w) = \partial_z^p \partial_w^q F_f(z, w)$. -/
noncomputable def higherSchwarzianGen (f : ℂ → ℂ) (p q : ℕ) (z w : ℂ) : ℂ :=
  iteratedDeriv p (fun u ↦ iteratedDeriv q (fun v ↦ grunskyKernel f u v) w) z

/-- Definitional formula for `Complex.higherSchwarzianGen`. -/
theorem higherSchwarzianGen_def (f : ℂ → ℂ) (p q : ℕ) (z w : ℂ) :
    higherSchwarzianGen f p q z w =
      iteratedDeriv p (fun u ↦ iteratedDeriv q (fun v ↦ grunskyKernel f u v) w) z := by
  rw [higherSchwarzianGen]

/-- Diagonal higher-order Schwarzian derivative $S_f^{[p, q]}(z) = G_f^{[p, q]}(z, z)$. -/
noncomputable def higherSchwarzian (f : ℂ → ℂ) (p q : ℕ) (z : ℂ) : ℂ :=
  higherSchwarzianGen f p q z z

/-- Definitional formula for `Complex.higherSchwarzian`. -/
theorem higherSchwarzian_def (f : ℂ → ℂ) (p q : ℕ) (z : ℂ) :
    higherSchwarzian f p q z = higherSchwarzianGen f p q z z := by
  rw [higherSchwarzian]

/-- Joint complex analyticity of `Complex.higherSchwarzianGen f p q` on `ball 0 1 ×ˢ ball 0 1`. -/
theorem analyticOnNhd_higherSchwarzianGen {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ) :
    AnalyticOnNhd ℂ (fun r : ℂ × ℂ ↦ higherSchwarzianGen f p q r.1 r.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
  analyticOnNhd_bidisc_iteratedDeriv (analyticOnNhd_grunskyKernel hf) p q

/-- Complex differentiability of `Complex.higherSchwarzian f p q` on `ball 0 1`. -/
theorem differentiableOn_higherSchwarzian {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ) :
    DifferentiableOn ℂ (higherSchwarzian f p q) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
  ((analyticOnNhd_higherSchwarzianGen hf p q (z, z) ⟨hz, hz⟩).comp₂
    analyticAt_id analyticAt_id).differentiableAt.differentiableWithinAt

/-- Symmetry of the two-variable higher-order Schwarzian:
$G_f^{[p, q]}(z, w) = G_f^{[q, p]}(w, z)$ for $f \in \mathcal{S}$ and $z, w \in \mathbb{D}$. -/
theorem higherSchwarzianGen_comm {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    higherSchwarzianGen f p q z w = higherSchwarzianGen f q p w z := by
  rw [higherSchwarzianGen_def, higherSchwarzianGen_def,
    iteratedDeriv_bidisc_comm (analyticOnNhd_grunskyKernel hf) p q hz hw]
  refine Filter.EventuallyEq.iteratedDeriv_eq q
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hw) fun v hv ↦ ?_)
  exact Filter.EventuallyEq.iteratedDeriv_eq p
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun u hu ↦
      grunskyKernel_comm hf hu hv)

/-- Order symmetry of the diagonal higher-order Schwarzian:
$S_f^{[p, q]}(z) = S_f^{[q, p]}(z)$ for $f \in \mathcal{S}$ and $z \in \mathbb{D}$. -/
theorem higherSchwarzian_comm {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    higherSchwarzian f p q z = higherSchwarzian f q p z :=
  higherSchwarzianGen_comm hf p q hz hz

/-- Specialization of the $(1, 1)$-order Schwarzian to the classical Schwarzian derivative:
$S_f^{[1, 1]}(z) = \frac{1}{6} S(f)(z)$ for $f \in \mathcal{S}$ and $z \in \mathbb{D}$. -/
theorem higherSchwarzian_one_one {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    higherSchwarzian f 1 1 z = (1 / 6 : ℂ) * TauCeti.schwarzian f z := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.differentiableOn.analyticOnNhd isOpen_ball
  have hds_an : ∀ w ∈ Metric.ball (0 : ℂ) 1, AnalyticOnNhd ℂ (dslope f w) (Metric.ball 0 1) :=
    fun w hw ↦ ((differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr
      hf.differentiableOn).analyticOnNhd isOpen_ball
  have hkernel_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun v ↦ grunskyKernel f u v) z =
        deriv (dslope f u) z / dslope f u z - deriv (dslope f 0) z / dslope f 0 z := by
    intro u hu
    have hev : (fun v ↦ grunskyKernel f u v) =ᶠ[𝓝 z] fun v ↦ grunskyKernel f v u :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun v hv ↦ grunskyKernel_comm hf hu hv
    rw [hev.deriv_eq, (hasDerivAt_grunskyKernel_left hf hz hu).deriv]
    have hnum := (hds_an u hu z hz).differentiableAt.hasDerivAt
    have hden := (hds_an 0 h0_mem z hz).differentiableAt.hasDerivAt.mul_const (dslope f 0 u)
    have hne0 := mul_ne_zero (dslope_ne_zero_of_isSchlicht hf hz h0_mem)
      (dslope_ne_zero_of_isSchlicht hf hu h0_mem)
    rw [show (fun x ↦ grunskyQuotient f x u) =
        fun x ↦ dslope f u x / (dslope f 0 x * dslope f 0 u) from
      funext fun x ↦ grunskyQuotient_def f x u, (hnum.fun_div hden hne0).deriv, grunskyQuotient_def]
    field_simp [dslope_ne_zero_of_isSchlicht hf hz hu,
      dslope_ne_zero_of_isSchlicht hf hz h0_mem, dslope_ne_zero_of_isSchlicht hf hu h0_mem]
  have hg_an : AnalyticAt ℂ (fun h ↦ f (z + h)) 0 :=
    (hf_an z hz).fun_comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨R, hR, hRg⟩ := hg_an.exists_eq_sum_add_pow_mul 4
  let a₁ : ℂ := deriv f z
  let a₂ : ℂ := iteratedDeriv 2 f z / 2
  let a₃ : ℂ := iteratedDeriv 3 f z / 6
  have ha_eq : ∀ y : ℂ, f y = f z + a₁ * (y - z) + a₂ * (y - z) ^ 2 +
      a₃ * (y - z) ^ 3 + (y - z) ^ 4 * R (y - z) := fun y ↦ by
    have he := hRg (y - z); rw [show z + (y - z) = y by ring] at he
    have hit : ∀ i : ℕ, iteratedDeriv i (fun h ↦ f (z + h)) 0 = iteratedDeriv i f z := fun i ↦ by
      rw [iteratedDeriv_comp_const_add]; simp only [add_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hit, iteratedDeriv_zero,
      iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show Nat.factorial 3 = 6 by decide, pow_zero, Nat.cast_one, div_one, pow_one, smul_eq_mul,
      Nat.cast_ofNat] at he
    rw [he]; dsimp [a₁, a₂, a₃]; ring
  have hD_eq : ∀ u : ℂ, dslope f u z = a₁ + a₂ * (u - z) + a₃ * (u - z) ^ 2 +
      (u - z) ^ 3 * R (u - z) := fun u ↦ by
    rcases eq_or_ne u z with huz | huz
    · subst huz; simp [dslope_same, a₁]
    · rw [dslope_of_ne _ huz.symm, slope_def_field, ha_eq u]
      have hsub : u - z ≠ 0 := sub_ne_zero.mpr huz
      field_simp [hsub]; ring
  have hd_sub : HasDerivAt (fun v : ℂ ↦ v - z) 1 z := by
    simpa using (hasDerivAt_id z).sub_const z
  have hRz : AnalyticAt ℂ (fun u ↦ R (u - z)) z :=
    hR.fun_comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
  have hds_d : HasDerivAt (fun x ↦ a₁ + a₂ * (x - z) + a₃ * (x - z) ^ 2 +
      (x - z) ^ 3 * R (x - z)) a₂ z := by
    have h1 := ((hd_sub.const_mul a₂).const_add a₁).fun_add ((hd_sub.pow 2).const_mul a₃)
    simpa using h1.fun_add ((hd_sub.pow 3).fun_mul hRz.differentiableAt.hasDerivAt)
  have hN_eq : ∀ u : ℂ, deriv (dslope f u) z = a₂ + a₃ * (u - z) + (u - z) ^ 2 * R (u - z) := by
    intro u; by_cases huz : u = z
    · rw [huz]
      have hds_v : dslope f z = fun v ↦ a₁ + a₂ * (v - z) + a₃ * (v - z) ^ 2 +
          (v - z) ^ 3 * R (v - z) := funext fun v ↦ (TauCeti.dslope_comm f z v).symm ▸ hD_eq v
      rw [hds_v, hds_d.deriv]; simp
    · have hev : dslope f u =ᶠ[𝓝 z] fun v ↦ (f v - f u) / (v - u) :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds (Ne.symm huz)) fun v hv ↦ by
          rw [dslope_of_ne _ hv, slope_def_field]
      have hlin : HasDerivAt (fun v : ℂ ↦ v - u) 1 z := by
        simpa using (hasDerivAt_id z).sub_const u
      have hdiv := ((hf_an z hz).differentiableAt.hasDerivAt.sub_const (f u)).fun_div hlin
        (sub_ne_zero.mpr (Ne.symm huz))
      rw [hev.deriv_eq, hdiv.deriv, ha_eq u]
      have hsub : u - z ≠ 0 := sub_ne_zero.mpr huz
      have hsub' : z - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huz)
      field_simp [hsub, hsub']; ring
  have hD_d : HasDerivAt (fun u ↦ dslope f u z) a₂ z := by rw [funext hD_eq]; exact hds_d
  have hN_d : HasDerivAt (fun u ↦ deriv (dslope f u) z) a₃ z := by
    rw [funext hN_eq]
    simpa using ((hd_sub.const_mul a₃).const_add a₂).fun_add
      ((hd_sub.pow 2).fun_mul hRz.differentiableAt.hasDerivAt)
  have ha1_ne : a₁ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz
  have hratio_d := (hN_d.fun_div hD_d (by rw [hD_eq z]; simpa using ha1_ne)).sub_const
    (deriv (dslope f 0) z / dslope f 0 z)
  have hev_k : (fun u ↦ deriv (fun v ↦ grunskyKernel f u v) z) =ᶠ[𝓝 z]
      fun u ↦ deriv (dslope f u) z / dslope f u z - deriv (dslope f 0) z / dslope f 0 z :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun u hu ↦ hkernel_deriv u hu
  rw [higherSchwarzian_def, higherSchwarzianGen_def]
  simp_rw [iteratedDeriv_one]
  rw [hev_k.deriv_eq, hratio_d.deriv, hN_eq z, hD_eq z, TauCeti.schwarzian_def]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    add_zero]
  dsimp [a₁, a₂, a₃]; field_simp [ha1_ne]; ring

/-- Iterated power-series expansion of the two-variable higher-order Schwarzian on
$\mathbb{D} \times \mathbb{D}$: $G_f^{[p, q]}(z, w) = \sum_{k=0}^\infty \frac{(k + p)!}{k!}
\left(\sum_{n=0}^\infty \gamma_{n + q, k + p}(f)\,\frac{(n + q)!}{n!}\,w^n\right) z^k$. -/
theorem hasSum_higherSchwarzianGen {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + p).factorial / (k.factorial : ℂ)) *
        (∑' n : ℕ, grunskyMatrixCoeff f (n + q) (k + p) *
          ((n + q).factorial / (n.factorial : ℂ)) * w ^ n) * z ^ k)
      (higherSchwarzianGen f p q z w) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF_an := analyticOnNhd_grunskyKernel hf
  have hsum := hasSum_bidisc_iteratedTaylor (analyticOnNhd_higherSchwarzianGen hf p q) hz hw
  have hcoeff : ∀ k n : ℕ,
      iteratedDeriv k (fun u ↦ iteratedDeriv n (fun v ↦ higherSchwarzianGen f p q u v) 0) 0 =
        ((n + q).factorial * (k + p).factorial : ℂ) * grunskyMatrixCoeff f (n + q) (k + p) := by
    intro k n
    have hev_u : (fun u ↦ iteratedDeriv n (fun v ↦ higherSchwarzianGen f p q u v) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun u ↦ iteratedDeriv p
          (fun x ↦ iteratedDeriv (n + q) (fun v ↦ grunskyKernel f x v) 0) u := by
      filter_upwards [isOpen_ball.mem_nhds h0] with u hu
      have hev_v : (fun v ↦ higherSchwarzianGen f p q u v) =ᶠ[𝓝 (0 : ℂ)]
          fun v ↦ iteratedDeriv q (fun y ↦ iteratedDeriv p (fun x ↦ grunskyKernel f x y) u) v :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds h0) fun v hv ↦
          iteratedDeriv_bidisc_comm hF_an p q hu hv
      rw [hev_v.iteratedDeriv_eq, iteratedDeriv_add_index,
        ← iteratedDeriv_bidisc_comm hF_an p (n + q) hu h0]
    rw [hev_u.iteratedDeriv_eq, iteratedDeriv_add_index, grunskyMatrixCoeff_def]
    have hf1 : ((n + q).factorial * (k + p).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (mul_inv_cancel_left₀ hf1 _).symm
  refine hsum.congr_fun fun k ↦ ?_
  rw [← tsum_mul_left]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [hcoeff k n]
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hnf, hkf]

/-- Iterated power-series expansion of the diagonal higher-order Schwarzian $S_f^{[p, q]}(z)$ on
$\mathbb{D}$. -/
theorem hasSum_higherSchwarzian {f : ℂ → ℂ} (hf : IsSchlicht f) (p q : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + p).factorial / (k.factorial : ℂ)) *
        (∑' n : ℕ, grunskyMatrixCoeff f (n + q) (k + p) *
          ((n + q).factorial / (n.factorial : ℂ)) * z ^ n) * z ^ k)
      (higherSchwarzian f p q z) :=
  hasSum_higherSchwarzianGen hf p q hz hz

/-- Closed form of the higher-order Schwarzian kernel for the Koebe function:
$G_k^{[p, q]}(z, w) = \partial_z^p \partial_w^q \log(1 - z w)$ for $z, w \in \mathbb{D}$. -/
theorem higherSchwarzianGen_koebeFun (p q : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    higherSchwarzianGen koebeFun p q z w =
      iteratedDeriv p (fun u ↦ iteratedDeriv q (fun v ↦ Complex.log (1 - u * v)) w) z := by
  have hev_u : (fun u ↦ iteratedDeriv q (fun v ↦ grunskyKernel koebeFun u v) w) =ᶠ[𝓝 z]
      fun u ↦ iteratedDeriv q (fun v ↦ Complex.log (1 - u * v)) w :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun u hu ↦
      Filter.EventuallyEq.iteratedDeriv_eq q
        (Filter.Eventually.mono (isOpen_ball.mem_nhds hw) fun v hv ↦
          grunskyKernel_koebeFun hu hv)
  rw [higherSchwarzianGen_def, hev_u.iteratedDeriv_eq]

/-- Koebe diagonal series identity: for $q \ge 1$ and $r \in [0, 1)$,
$\sum_{n=0}^\infty \frac{((n + q)!)^2}{(n + q)(n!)^2} (r^2)^n =
-\mathrm{Re}\bigl(S_k^{[q, q]}(r)\bigr)$. -/
theorem hasSum_grunsky_koebe_diagonal {q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((n + q).factorial : ℝ) ^ 2 /
        (((n + q : ℝ) * (n.factorial : ℝ) ^ 2)) * (r ^ 2) ^ n)
      (-(higherSchwarzian koebeFun q q (r : ℂ)).re) := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1]; exact hr.2
  have hsum := Complex.hasSum_re ((hasSum_higherSchwarzian isSchlicht_koebeFun q q hr_ball).neg)
  refine hsum.congr_fun fun k ↦ ?_
  have hinner : (∑' n : ℕ, grunskyMatrixCoeff koebeFun (n + q) (k + q) *
        ((n + q).factorial / (n.factorial : ℂ)) * (r : ℂ) ^ n) =
      -((k + q : ℂ)⁻¹) * ((k + q).factorial / (k.factorial : ℂ)) * (r : ℂ) ^ k := by
    rw [tsum_eq_single k]
    · rw [grunskyMatrixCoeff_koebeFun, ite_eq_left ⟨rfl, by omega⟩]; push_cast; ring
    · intro n hn; rw [grunskyMatrixCoeff_koebeFun, ite_eq_right (by omega), zero_mul, zero_mul]
  rw [hinner]
  have hre : -(((k + q).factorial / (k.factorial : ℂ)) *
      (-((k + q : ℂ)⁻¹) * ((k + q).factorial / (k.factorial : ℂ)) * (r : ℂ) ^ k) * (r : ℂ) ^ k) =
      ((((k + q).factorial : ℝ) ^ 2 / (((k + q : ℝ) * (k.factorial : ℝ) ^ 2)) * (r ^ 2) ^ k : ℝ) :
        ℂ) := by
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkq : (k + q : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + q ≠ 0)
    push_cast
    rw [show ((r : ℂ) ^ 2) ^ k = (r : ℂ) ^ k * (r : ℂ) ^ k by rw [← pow_mul, ← pow_add, two_mul]]
    field_simp [hkf, hkq]
  rw [hre, Complex.ofReal_re]

end Complex
