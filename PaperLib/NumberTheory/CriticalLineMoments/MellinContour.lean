/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue

import PaperLib.Analysis.MellinTransform.Inversion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin Contour Shifts and Zeta Pole Regularizations

This module develops reusable complex-analytic pole regularizations of the Riemann zeta function
at $s = 1$, simple- and double-pole Cauchy residue formulas on closed rectangles, holomorphic
Mellin inversion for the Gamma function on $\mathrm{Re}(s) = 2$, and vertical contour shifts for
$\Gamma(s)\zeta(s)^2 e^{-sL}$ across the poles at $s = 1, 0, -1$.

## Main declarations

- `RiemannZeta.zetaReg`, `RiemannZeta.zetaMulSubOne`: entire regularizations of
  $\zeta(s) - (s - 1)^{-1}$ and $(s - 1)\zeta(s)$ across $s = 1$.
- `RiemannZeta.rectInt_congr_on_Icc_of_ne`, `RiemannZeta.rectInt_div_sub_eq`,
  `RiemannZeta.rectInt_div_sub_sq_eq`: rectangular boundary congruence and Cauchy residue formulas
  for $F(z) / (z - p)$ and $F(z) / (z - p)^2$.
- `RiemannZeta.exists_rpow_mul_exp_neg_le`,
  `RiemannZeta.exists_norm_Gamma_mul_zeta_sq_le_on_strip`: polynomial-exponential decay and strip
  growth bounds for $\Gamma(s)\zeta(s)^2$.
- `RiemannZeta.mellinZetaSqIntegrand`, `RiemannZeta.integral_two_line_zeta_sq_eq_tsum`,
  `RiemannZeta.integral_two_sub_half_mellinZetaSqIntegrand`,
  `RiemannZeta.integral_half_sub_neg_half_mellinZetaSqIntegrand`,
  `RiemannZeta.integral_neg_half_sub_neg_five_fourths_mellinZetaSqIntegrand`: Dirichlet-series
  Mellin evaluation on $\mathrm{Re}(s) = 2$ and vertical contour shifts across $s = 1, 0, -1$.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology

namespace RiemannZeta

/-! ### 1. Entire Regularizations of $\zeta(s)$ at $s = 1$ -/

/-- Entire regularization of $\zeta(s) - (s - 1)^{-1}$, taking the value $\gamma$ at $s = 1$. -/
noncomputable def zetaReg (s : ℂ) : ℂ :=
  Function.update (fun z : ℂ ↦ riemannZeta z - (z - 1)⁻¹) 1
    (Real.eulerMascheroniConstant : ℂ) s

/-- Definitional expansion of `RiemannZeta.zetaReg`. -/
theorem zetaReg_def (s : ℂ) :
    zetaReg s =
      Function.update (fun z : ℂ ↦ riemannZeta z - (z - 1)⁻¹) 1
        (Real.eulerMascheroniConstant : ℂ) s :=
  rfl

/-- At `s = 1`, `zetaReg 1 = γ`. -/
@[simp, grind =]
theorem zetaReg_one : zetaReg 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [zetaReg_def]

/-- Away from `s = 1`, `zetaReg s = riemannZeta s - (s - 1)⁻¹`. -/
theorem zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaReg s = riemannZeta s - (s - 1)⁻¹ := by
  simp [zetaReg_def, hs]

/-- `zetaReg` is entire (`Differentiable ℂ zetaReg`). -/
theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := Set.univ) (c := (1 : ℂ)) Filter.univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta w - (w - 1)⁻¹) z :=
      (differentiableAt_riemannZeta hne).sub ((differentiableAt_id.sub_const 1).inv
        (sub_ne_zero.mpr hne))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    exact zetaReg_of_ne_one hw
  · rw [continuousAt_iff_punctured_nhds, zetaReg_one]
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [zetaReg_of_ne_one hz, one_div]

/-- Entire regularization $1 + (s - 1)\,\mathrm{zetaReg}(s)$ of $(s - 1)\zeta(s)$. -/
noncomputable def zetaMulSubOne (s : ℂ) : ℂ :=
  1 + (s - 1) * zetaReg s

/-- Definitional expansion of `RiemannZeta.zetaMulSubOne`. -/
theorem zetaMulSubOne_def (s : ℂ) :
    zetaMulSubOne s = 1 + (s - 1) * zetaReg s :=
  rfl

/-- At `s = 1`, `zetaMulSubOne 1 = 1`. -/
@[simp, grind =]
theorem zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  simp [zetaMulSubOne_def]

/-- `zetaMulSubOne` is entire (`Differentiable ℂ zetaMulSubOne`). -/
theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne :=
  (differentiable_const 1).add ((differentiable_id.sub_const 1).mul differentiable_zetaReg)

/-- Derivative of `zetaMulSubOne` at `s = 1` equals Euler's constant `γ`. -/
theorem hasDerivAt_zetaMulSubOne_one :
    HasDerivAt zetaMulSubOne (Real.eulerMascheroniConstant : ℂ) 1 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ s - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  have h2 : HasDerivAt zetaReg (deriv zetaReg 1) 1 :=
    (differentiable_zetaReg 1).hasDerivAt
  have hmul := (h1.mul h2).const_add (1 : ℂ)
  refine hmul.congr_deriv ?_
  simp [zetaReg_one]

/-- Away from `s = 1`, `riemannZeta s = zetaMulSubOne s / (s - 1)`. -/
theorem riemannZeta_eq_zetaMulSubOne_div {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = zetaMulSubOne s / (s - 1) := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [zetaMulSubOne_def, zetaReg_of_ne_one hs]
  field_simp [hne]
  ring

/-! ### 2. Rectangular Boundary Congruence and Pole Residue Formulas -/

private lemma mem_rectEdges_subset_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d ⊆
      Set.Icc a b ×ℂ Set.Icc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
  rintro z (⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩)
  · exact ⟨hx, le_rfl, hcd⟩
  · exact ⟨hx, hcd, le_rfl⟩
  · exact ⟨⟨le_rfl, hab⟩, hy⟩
  · exact ⟨⟨hab, le_rfl⟩, hy⟩

private lemma ne_of_mem_rectEdges {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d)
    {z : ℂ}
    (hz : z ∈ Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d) :
    z ≠ p := by
  rintro rfl
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h

private lemma mem_edge_bot {a b c d x : ℝ} (hx : x ∈ Set.uIcc a b) :
    (x : ℂ) + (c : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inl ⟨by simpa using hx, by simp⟩

private lemma mem_edge_top {a b c d x : ℝ} (hx : x ∈ Set.uIcc a b) :
    (x : ℂ) + (d : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inl ⟨by simpa using hx, by simp⟩

private lemma mem_edge_right {a b c d y : ℝ} (hy : y ∈ Set.uIcc c d) :
    (b : ℂ) + (y : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inr ⟨by simp, by simpa using hy⟩

private lemma mem_edge_left {a b c d y : ℝ} (hy : y ∈ Set.uIcc c d) :
    (a : ℂ) + (y : ℂ) * Complex.I ∈
      Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d :=
  Or.inr ⟨by simp, by simpa using hy⟩

/-- Congruence for `rectInt` on `[a, b] × [c, d]` (`a ≤ b`, `c ≤ d`) from agreement on the closed
rectangle away from a point `p` not lying on any of the four boundary lines. -/
theorem rectInt_congr_on_Icc_of_ne {f g : ℂ → ℂ} {p : ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d)
    (hfg : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, z ≠ p → f z = g z) :
    rectInt f a b c d = rectInt g a b c d := by
  have hedge : ∀ z ∈ Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d,
      f z = g z := fun z hz ↦
    hfg z (mem_rectEdges_subset_Icc hab hcd hz) (ne_of_mem_rectEdges ha hb hc hd hz)
  exact rectInt_congr
    (fun x hx ↦ hedge _ (mem_edge_bot hx))
    (fun x hx ↦ hedge _ (mem_edge_top hx))
    (fun y hy ↦ hedge _ (mem_edge_right hy))
    (fun y hy ↦ hedge _ (mem_edge_left hy))

/-- Cauchy residue formula on `[a, b] × [c, d]` for a simple pole `F z / (z - p)` with
`p ∈ (a, b) × (c, d)` and `F` holomorphic on an open neighborhood of the closed rectangle. -/
theorem rectInt_div_sub_eq {F : ℂ → ℂ} {p : ℂ} {a b c d : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hF : DifferentiableOn ℂ F U) :
    rectInt (fun z : ℂ ↦ F z / (z - p)) a b c d = 2 * (Real.pi : ℂ) * Complex.I * F p := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hpU : p ∈ U := hrect ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩
  have hd1 : DifferentiableOn ℂ (dslope F p) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hpU)).mpr hF
  let edges := Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d
  have hcongr : rectInt (fun z : ℂ ↦ F z / (z - p)) a b c d =
      rectInt (fun z : ℂ ↦ F p * (z - p)⁻¹ + dslope F p z) a b c d := by
    refine rectInt_congr_on_Icc_of_ne hab hcd ha.ne' hb.ne hc.ne' hd.ne fun z _ hzp ↦ ?_
    have hne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hsl := sub_smul_dslope F p z
    rw [smul_eq_mul] at hsl
    calc F z / (z - p) = (F p + (z - p) * dslope F p z) / (z - p) := by
            congr 1; linear_combination -hsl
      _ = F p * (z - p)⁻¹ + dslope F p z := by field_simp [hne]
  have hc_pole : ContinuousOn (fun z : ℂ ↦ F p * (z - p)⁻¹) edges :=
    continuousOn_const.mul (continuousOn_rectEdges_inv_sub ha.ne' hb.ne hc.ne' hd.ne)
  have hc_rem : ContinuousOn (dslope F p) edges :=
    (hd1.mono ((mem_rectEdges_subset_Icc hab hcd).trans hrect)).continuousOn
  rw [hcongr, rectInt_add_continuous hc_pole hc_rem, rectInt_const_mul,
    rectInt_inv_sub ha hb hc hd, rectInt_eq_zero_of_diff hab hcd (hd1.mono hrect)]
  ring

/-- Cauchy residue formula on `[a, b] × [c, d]` for a double pole `F z / (z - p) ^ 2` with
`p ∈ (a, b) × (c, d)` and `F` holomorphic on an open neighborhood of the closed rectangle. -/
theorem rectInt_div_sub_sq_eq {F : ℂ → ℂ} {p : ℂ} {a b c d : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d)
    (hF : DifferentiableOn ℂ F U) :
    rectInt (fun z : ℂ ↦ F z / (z - p) ^ 2) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * deriv F p := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hpU : p ∈ U := hrect ⟨⟨ha.le, hb.le⟩, ⟨hc.le, hd.le⟩⟩
  have hnhds : U ∈ 𝓝 p := hU.mem_nhds hpU
  have hd1 : DifferentiableOn ℂ (dslope F p) U :=
    (Complex.differentiableOn_dslope hnhds).mpr hF
  have hd2 : DifferentiableOn ℂ (dslope (dslope F p) p) U :=
    (Complex.differentiableOn_dslope hnhds).mpr hd1
  let edges := Set.uIcc a b ×ℂ ({c, d} : Set ℝ) ∪ ({a, b} : Set ℝ) ×ℂ Set.uIcc c d
  have hcongr : rectInt (fun z : ℂ ↦ F z / (z - p) ^ 2) a b c d =
      rectInt (fun z : ℂ ↦ F p * ((z - p) ^ 2)⁻¹ +
        (deriv F p * (z - p)⁻¹ + dslope (dslope F p) p z)) a b c d := by
    refine rectInt_congr_on_Icc_of_ne hab hcd ha.ne' hb.ne hc.ne' hd.ne fun z _ hzp ↦ ?_
    have hne : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hsl1 := sub_smul_dslope F p z
    have hsl2 := sub_smul_dslope (dslope F p) p z
    rw [smul_eq_mul] at hsl1 hsl2
    rw [dslope_same] at hsl2
    have hF_eq : F z = F p + (z - p) * (deriv F p + (z - p) * dslope (dslope F p) p z) := by
      have h1 : dslope F p z = deriv F p + (z - p) * dslope (dslope F p) p z := by
        linear_combination -hsl2
      rw [← h1]; linear_combination -hsl1
    rw [hF_eq]
    field_simp [hne]
  have hc_inv : ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹) edges :=
    continuousOn_rectEdges_inv_sub ha.ne' hb.ne hc.ne' hd.ne
  have hc_sq : ContinuousOn (fun z : ℂ ↦ F p * ((z - p) ^ 2)⁻¹) edges :=
    continuousOn_const.mul ((hc_inv.pow 2).congr fun z _ ↦ by simp [inv_pow])
  have hc_lin : ContinuousOn (fun z : ℂ ↦ deriv F p * (z - p)⁻¹) edges :=
    continuousOn_const.mul hc_inv
  have hc_rem : ContinuousOn (dslope (dslope F p) p) edges :=
    (hd2.mono ((mem_rectEdges_subset_Icc hab hcd).trans hrect)).continuousOn
  have hc_tail : ContinuousOn
      (fun z : ℂ ↦ deriv F p * (z - p)⁻¹ + dslope (dslope F p) p z) edges :=
    hc_lin.add hc_rem
  rw [hcongr, rectInt_add_continuous hc_sq hc_tail,
    rectInt_add_continuous hc_lin hc_rem, rectInt_const_mul, rectInt_const_mul,
    rectInt_inv_sub_sq ha.ne' hb.ne hc.ne' hd.ne, rectInt_inv_sub ha hb hc hd,
    rectInt_eq_zero_of_diff hab hcd (hd2.mono hrect)]
  ring

/-! ### 3. Polynomial-Exponential Decay, Holomorphic Mellin Inversion, and Strip Bounds -/

/-- Uniform bound `(1 + u) ^ A * exp (-η * u) ≤ B` on `[0, ∞)` for any `A : ℝ` and `η > 0`. -/
theorem exists_rpow_mul_exp_neg_le {A η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ A * Real.exp (-η * u) ≤ B := by
  let k : ℕ := ⌈max A 0⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hA_le : A ≤ (k : ℝ) :=
    (le_max_left A 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let δ : ℝ := η / (k : ℝ)
  have hδ : 0 < δ := div_pos hη (Nat.cast_pos.mpr hk_pos)
  refine ⟨(1 + 1 / δ) ^ k, by positivity, fun u hu ↦ ?_⟩
  have h1 : (1 + u) ^ A ≤ (1 + u) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA_le
  rw [Real.rpow_natCast] at h1
  have hbase : (1 + u) * Real.exp (-δ * u) ≤ 1 + 1 / δ := by
    have hexp := Real.add_one_le_exp (δ * u)
    have hmul : (1 + u) ≤ (1 + 1 / δ) * Real.exp (δ * u) := by
      have hu_le : u ≤ (1 / δ) * Real.exp (δ * u) := by
        have hdu : δ * u ≤ Real.exp (δ * u) := by linarith
        have := mul_le_mul_of_nonneg_left hdu (by positivity : 0 ≤ 1 / δ)
        rwa [show 1 / δ * (δ * u) = u by field_simp [hδ.ne']] at this
      have h1_le : (1 : ℝ) ≤ Real.exp (δ * u) := by linarith [mul_nonneg hδ.le hu]
      nlinarith
    have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-δ * u)).le
    rwa [mul_assoc, ← Real.exp_add, show δ * u + -δ * u = 0 by ring,
      Real.exp_zero, mul_one] at this
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  rw [mul_pow, ← Real.exp_natCast_mul] at hpow
  have hkδ : (k : ℝ) * (-δ * u) = -η * u := by
    dsimp only [δ]; field_simp [(Nat.cast_pos.mpr hk_pos).ne']
  rw [hkδ] at hpow
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hpow

private lemma exists_norm_Gamma_two_vertical_exp_decay {θ₀ : ℝ} (hθ₀ : θ₀ < Real.pi / 2) :
    ∃ M : ℝ, ∀ t : ℝ,
      ‖Complex.Gamma (2 + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨_, c₂, _, _, hst⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  set η : ℝ := Real.pi / 2 - θ₀
  obtain ⟨B, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := 3 / 2) (sub_pos.mpr hθ₀)
  refine ⟨c₂ * B, fun t ↦ ?_⟩
  have h1 := (hst ((2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)).2
  have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h1
  have hsplit : Real.exp (-Real.pi * |t| / 2) =
      Real.exp (-η * |t|) * Real.exp (-θ₀ * |t|) := by
    rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
  calc ‖Complex.Gamma (2 + (t : ℂ) * Complex.I)‖
      ≤ c₂ * (1 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * |t| / 2) := h1
    _ = c₂ * ((1 + |t|) ^ (3 / 2 : ℝ) * Real.exp (-η * |t|)) * Real.exp (-θ₀ * |t|) := by
        rw [hsplit]; ring
    _ ≤ c₂ * B * Real.exp (-θ₀ * |t|) := by
        gcongr; exact hB_bd |t| (abs_nonneg t)

private lemma holomorphicMellinInv_two_Gamma_eq_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    MeasureTheory.holomorphicMellinInv 2 Complex.Gamma z = Complex.exp (-z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.Gamma ((2 : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hnot : ∀ m : ℕ, (2 : ℂ) + (t : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  have hF_an : AnalyticOnNhd ℂ (MeasureTheory.holomorphicMellinInv 2 Complex.Gamma) U := by
    intro w₀ hw₀
    have hw₀_re : 0 < w₀.re := hw₀
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_re
    have harg_lt : |w₀.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw₀_re)
    let θ₀ : ℝ := (|w₀.arg| + Real.pi / 2) / 2
    have hθ_lt : θ₀ < Real.pi / 2 := by dsimp only [θ₀]; linarith
    obtain ⟨M, hM⟩ := exists_norm_Gamma_two_vertical_exp_decay hθ_lt
    have han_sec := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi
      (c := 2) (M := M) (θ₀ := θ₀) (φ := Complex.Gamma)
      (by linarith [Real.pi_pos]) hmeas hM
    exact han_sec w₀ ⟨hw₀_ne, by dsimp only [θ₀]; linarith⟩
  have hG_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (-w)) U :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ),
      MeasureTheory.holomorphicMellinInv 2 Complex.Gamma w = Complex.exp (-w) := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨O, hO_open, h1O, hOV⟩ := hV
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open 1 h1O
    let x : ℝ := 1 + min (r / 2) (1 / 2)
    have hx_gt1 : 1 < x := by dsimp only [x]; linarith [lt_min (half_pos hr_pos) one_half_pos]
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have hx_mem : (x : ℂ) ∈ V := by
      apply hOV
      refine ⟨hball ?_, Complex.ofReal_ne_one.mpr hx_gt1.ne'⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx_gt1)]
      have : x - 1 = min (r / 2) (1 / 2) := by dsimp only [x]; ring
      rw [this]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    refine ⟨(x : ℂ), hx_mem, ?_⟩
    rw [MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv 2 Complex.Gamma hx_pos,
      Complex.mellinInv_Gamma two_pos hx_pos, Complex.ofReal_exp, Complex.ofReal_neg]
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz

/-- Strip growth bound on `Complex.Gamma s * riemannZeta s ^ 2` for `-(5/4) ≤ s.re ≤ 2` and
`1 ≤ |s.im|`. -/
theorem exists_norm_Gamma_mul_zeta_sq_le_on_strip :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, -(5 / 4 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖Complex.Gamma s * riemannZeta s ^ 2‖ ≤
        C * (1 + |s.im|) ^ A * Real.exp (-Real.pi * |s.im| / 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 4) (by norm_num)
  obtain ⟨Cζ, Aζ, hCζ, hAζ, hζ⟩ := exists_norm_riemannZeta_le_on_strip (-(5 / 4)) 2
  refine ⟨c₂ * Cζ ^ 2, 7 / 2 + 2 * Aζ, by positivity, by positivity,
    fun s hs_lo hs_hi him ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_im, abs_zero] at him; linarith
  have hs1 : s + 1 ≠ 0 := fun h ↦ by
    have h0 : s.im = 0 := by simpa using congrArg Complex.im h
    rw [h0, abs_zero] at him; linarith
  have hG2 : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
      Complex.Gamma_add_one s hs0]
  have hG_eq : Complex.Gamma s = Complex.Gamma (s + 2) / (s * (s + 1)) := by
    rw [hG2]; field_simp [hs0, hs1]
  have hden1 : 1 ≤ ‖s‖ := him.trans (Complex.abs_im_le_norm s)
  have hden2 : 1 ≤ ‖s + 1‖ := by
    have : |(s + 1).im| = |s.im| := by simp
    exact (this ▸ him).trans (Complex.abs_im_le_norm (s + 1))
  have hG_le : ‖Complex.Gamma s‖ ≤
      c₂ * (1 + |s.im|) ^ (7 / 2 : ℝ) * Real.exp (-Real.pi * |s.im| / 2) := by
    rw [hG_eq, norm_div, norm_mul]
    have h1 := (hst (s + 2) (by simp; linarith) (by simp; linarith)).2
    have him2 : |(s + 2).im| = |s.im| := by simp
    have hre2 : (s + 2).re - 1 / 2 ≤ 7 / 2 := by simp; linarith
    rw [him2] at h1
    calc ‖Complex.Gamma (s + 2)‖ / (‖s‖ * ‖s + 1‖)
        ≤ ‖Complex.Gamma (s + 2)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one (by nlinarith)
      _ = ‖Complex.Gamma (s + 2)‖ := div_one _
      _ ≤ c₂ * (1 + |s.im|) ^ ((s + 2).re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2) := h1
      _ ≤ c₂ * (1 + |s.im|) ^ (7 / 2 : ℝ) * Real.exp (-Real.pi * |s.im| / 2) := by
          gcongr; linarith [abs_nonneg s.im]
  have hζ_le := hζ s hs_lo hs_hi him
  have hsq : ((1 + |s.im|) ^ Aζ) ^ 2 = (1 + |s.im|) ^ (2 * Aζ) := by
    rw [sq, ← Real.rpow_add (by positivity)]; congr 1; ring
  rw [norm_mul, norm_pow]
  calc ‖Complex.Gamma s‖ * ‖riemannZeta s‖ ^ 2
      ≤ (c₂ * (1 + |s.im|) ^ (7 / 2 : ℝ) * Real.exp (-Real.pi * |s.im| / 2)) *
          (Cζ * (1 + |s.im|) ^ Aζ) ^ 2 := by gcongr
    _ = c₂ * Cζ ^ 2 * ((1 + |s.im|) ^ (7 / 2 : ℝ) * ((1 + |s.im|) ^ Aζ) ^ 2) *
          Real.exp (-Real.pi * |s.im| / 2) := by ring
    _ = c₂ * Cζ ^ 2 * (1 + |s.im|) ^ (7 / 2 + 2 * Aζ) * Real.exp (-Real.pi * |s.im| / 2) := by
        rw [hsq, ← Real.rpow_add (by positivity)]

/-! ### 4. Mellin Evaluation on $\mathrm{Re}(s) = 2$ and Contour Shifts for $\Gamma(s)\zeta(s)^2$ -/

/-- Shifted Mellin integrand $\Gamma(s)\zeta(s)^2 e^{-sL}$ for the square of the Riemann zeta
function. -/
noncomputable def mellinZetaSqIntegrand (L s : ℂ) : ℂ :=
  Complex.Gamma s * riemannZeta s ^ 2 * Complex.exp (-s * L)

/-- Definitional expansion of `RiemannZeta.mellinZetaSqIntegrand`. -/
theorem mellinZetaSqIntegrand_def (L s : ℂ) :
    mellinZetaSqIntegrand L s = Complex.Gamma s * riemannZeta s ^ 2 * Complex.exp (-s * L) :=
  rfl

private lemma integral_two_line_mellin_term {L : ℂ} (hL_im : |L.im| < Real.pi / 2)
    (hre_exp : 0 < (Complex.exp L).re) {k : ℕ} (hk : 1 ≤ k) :
    ∫ y : ℝ, Complex.Gamma ((2 : ℂ) + (y : ℂ) * Complex.I) *
        ((k : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I) * L)) =
      2 * (Real.pi : ℂ) * Complex.exp (-(k : ℂ) * Complex.exp L) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set z : ℂ := (k : ℂ) * Complex.exp L
  have hz_re : 0 < z.re := by
    dsimp only [z]
    rw [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos hk_pos hre_exp
  have hlog_z : Complex.log z = (Real.log (k : ℝ) : ℂ) + L := by
    have hexp : Complex.exp ((Real.log (k : ℝ) : ℂ) + L) = z := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hk_pos, Complex.ofReal_natCast]
    rw [← hexp, Complex.log_exp]
    · simp only [add_im, ofReal_im, zero_add]
      linarith [(abs_lt.mp hL_im).1, Real.pi_pos]
    · simp only [add_im, ofReal_im, zero_add]
      linarith [(abs_lt.mp hL_im).2, Real.pi_pos]
  have hhm := holomorphicMellinInv_two_Gamma_eq_cexp_neg hz_re
  rw [MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul] at hhm
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul := congrArg ((2 * (Real.pi : ℂ)) * ·) hhm
  rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at hmul
  rw [show 2 * (Real.pi : ℂ) * Complex.exp (-(k : ℂ) * Complex.exp L) =
      2 * (Real.pi : ℂ) * Complex.exp (-z) by dsimp only [z]; rw [neg_mul], ← hmul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, Complex.ofReal_ofNat]
  set s : ℂ := (2 : ℂ) + (y : ℂ) * Complex.I
  have hk_cpow : (k : ℂ) ^ (-s) = Complex.exp (-s * (Real.log (k : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hk_pos.le, mul_comm]
  rw [hk_cpow, ← Complex.exp_add, ← mul_add, ← hlog_z, mul_comm]

/-- Term-by-term Mellin evaluation of $\Gamma(2 + iy)\zeta(2 + iy)^2 e^{-(2 + iy)L}$ as a double
exponential series over $(m, n) \in \mathbb{N}^2$ whenever $\lvert \mathrm{Im}(L) \rvert < \pi/2$
and $\mathrm{Re}(e^L) > 0$. -/
theorem integral_two_line_zeta_sq_eq_tsum {L : ℂ} (hL_im : |L.im| < Real.pi / 2)
    (hre_exp : 0 < (Complex.exp L).re) :
    ∫ y : ℝ, mellinZetaSqIntegrand L ((2 : ℂ) + (y : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * ∑' p : ℕ × ℕ,
        Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * Complex.exp L) := by
  let η : ℝ := (Real.pi / 2 + |L.im|) / 2
  obtain ⟨M', hM'⟩ := exists_norm_Gamma_two_vertical_exp_decay (θ₀ := η)
    (by dsimp only [η]; linarith)
  have hη_sub : 0 < η - |L.im| := by dsimp only [η]; linarith
  have hmeas_G : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.Gamma ((2 : ℂ) + (y : ℂ) * Complex.I)) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hnot : ∀ m : ℕ, (2 : ℂ) + (t : ℂ) * Complex.I ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (Complex.differentiableAt_Gamma _ hnot).continuousAt.comp
      (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  have hint_base : Integrable (fun y : ℝ ↦
      M' * Real.exp (-2 * L.re) * Real.exp (-(η - |L.im|) * |y|)) volume := by
    have h1 := TauCeti.integrable_exp_neg_mul_abs hη_sub
    exact (h1.congr (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul _
  have hhas2 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) (riemannZeta 2).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 2) (by norm_num)
  let F_p : ℕ × ℕ → ℝ → ℂ := fun p y ↦
    Complex.Gamma ((2 : ℂ) + (y : ℂ) * Complex.I) *
      ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I) * L))
  have hterm_norm : ∀ (p : ℕ × ℕ) (y : ℝ),
      ‖F_p p y‖ ≤ (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) *
        (M' * Real.exp (-2 * L.re) * Real.exp (-(η - |L.im|) * |y|)) := by
    intro p y
    set k : ℕ := (p.1 + 1) * (p.2 + 1)
    have hk : 1 ≤ k := Nat.mul_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only [F_p]
    rw [norm_mul, norm_mul, show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
      show (-((2 : ℂ) + (y : ℂ) * Complex.I)).re = -2 by simp, Complex.norm_exp]
    have hre_exp_y : (-((2 : ℂ) + (y : ℂ) * Complex.I) * L).re = -2 * L.re + y * L.im := by
      simp [Complex.mul_re]
    rw [hre_exp_y, Real.exp_add]
    have hyL : y * L.im ≤ |L.im| * |y| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
    have hk_rpow : (k : ℝ) ^ (-2 : ℝ) =
        ((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ) := by
      dsimp only [k]; push_cast; exact Real.mul_rpow (by positivity) (by positivity)
    rw [← hk_rpow]
    have hM_nn : 0 ≤ M' * Real.exp (-η * |y|) := (norm_nonneg _).trans (hM' y)
    calc ‖Complex.Gamma ((2 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ((k : ℝ) ^ (-2 : ℝ) * (Real.exp (-2 * L.re) * Real.exp (y * L.im)))
        ≤ (M' * Real.exp (-η * |y|)) *
            ((k : ℝ) ^ (-2 : ℝ) * (Real.exp (-2 * L.re) * Real.exp (|L.im| * |y|))) := by
          gcongr; exact hM' y
      _ = (k : ℝ) ^ (-2 : ℝ) * (M' * Real.exp (-2 * L.re) *
            (Real.exp (-η * |y|) * Real.exp (|L.im| * |y|))) := by ring
      _ = (k : ℝ) ^ (-2 : ℝ) *
            (M' * Real.exp (-2 * L.re) * Real.exp (-(η - |L.im|) * |y|)) := by
          rw [← Real.exp_add]; congr 3; ring
  have hint_p : ∀ p : ℕ × ℕ, Integrable (F_p p) volume := by
    intro p
    refine (hint_base.const_mul
      (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ))).mono' ?_
      (Eventually.of_forall (hterm_norm p))
    refine hmeas_G.mul ?_
    set k : ℕ := (p.1 + 1) * (p.2 + 1)
    have hk : 1 ≤ k := Nat.mul_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hcont : Continuous fun y : ℝ ↦
        ((k : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I) * L)) := by
      have hcont_exp : Continuous fun y : ℝ ↦
          Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I) * (Real.log (k : ℝ) : ℂ)) *
            Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I) * L) := by fun_prop
      refine hcont_exp.congr fun y ↦ ?_
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hk_pos.le, mul_comm]
    exact hcont.aestronglyMeasurable
  let I_base : ℝ := ∫ y : ℝ, M' * Real.exp (-2 * L.re) * Real.exp (-(η - |L.im|) * |y|)
  have hsum_prod : Summable (fun p : ℕ × ℕ ↦
      (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) * I_base) :=
    (hhas2.summable.mul_of_nonneg hhas2.summable
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right I_base
  have hsum_int : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖F_p p y‖) := by
    refine hsum_prod.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle := integral_mono (hint_p p).norm
      (hint_base.const_mul (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)))
      (hterm_norm p)
    rwa [integral_const_mul] at hle
  have hrew : ∀ y : ℝ, mellinZetaSqIntegrand L ((2 : ℂ) + (y : ℂ) * Complex.I) =
      ∑' p : ℕ × ℕ, F_p p y := by
    intro y
    set s : ℂ := (2 : ℂ) + (y : ℂ) * Complex.I
    have hs1 : 1 < s.re := by simp [s]
    have hsum_norm : Summable (fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + 1) ^ s‖) := by
      refine hhas2.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [one_div, norm_inv, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, show s.re = 2 by simp [s],
        ← Real.rpow_neg hm_pos.le]
    dsimp only [mellinZetaSqIntegrand]
    rw [sq (riemannZeta s), zeta_eq_tsum_one_div_nat_add_one_cpow hs1,
      tsum_mul_tsum_of_summable_norm hsum_norm hsum_norm,
      mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [F_p]
    have hm_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hmul_cpow : (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) ^ (-s) =
        (1 / ((p.1 : ℂ) + 1) ^ s) * (1 / ((p.2 : ℂ) + 1) ^ s) := by
      have h1 : (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) =
          (((p.1 : ℝ) + 1 : ℝ) : ℂ) * ((p.2 : ℂ) + 1) := by push_cast; ring
      rw [h1, Complex.ofReal_mul_cpow hm_pos.le,
        Complex.cpow_neg, Complex.cpow_neg]
      push_cast; ring
    rw [hmul_cpow]
  simp_rw [hrew]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_p hsum_int, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  exact integral_two_line_mellin_term hL_im hre_exp
    (Nat.mul_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2))

private lemma norm_mellinZetaSqIntegrand_le_on_strip {L : ℂ} :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, -(5 / 4 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖mellinZetaSqIntegrand L s‖ ≤
        C * Real.exp (-s.re * L.re) * (1 + |s.im|) ^ A *
          Real.exp (-(Real.pi / 2 - |L.im|) * |s.im|) := by
  obtain ⟨C, A, hC, hA, hbd⟩ := exists_norm_Gamma_mul_zeta_sq_le_on_strip
  refine ⟨C, A, hC, hA, fun s hlo hhi him ↦ ?_⟩
  dsimp only [mellinZetaSqIntegrand]
  rw [norm_mul, Complex.norm_exp]
  have hre : (-s * L).re = -s.re * L.re + s.im * L.im := by simp [Complex.mul_re]; ring
  rw [hre, Real.exp_add]
  have him_le : s.im * L.im ≤ |L.im| * |s.im| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
  calc ‖Complex.Gamma s * riemannZeta s ^ 2‖ * (Real.exp (-s.re * L.re) * Real.exp (s.im * L.im))
      ≤ (C * (1 + |s.im|) ^ A * Real.exp (-Real.pi * |s.im| / 2)) *
          (Real.exp (-s.re * L.re) * Real.exp (|L.im| * |s.im|)) := by
        gcongr; exact hbd s hlo hhi him
    _ = C * Real.exp (-s.re * L.re) * (1 + |s.im|) ^ A *
          (Real.exp (-Real.pi * |s.im| / 2) * Real.exp (|L.im| * |s.im|)) := by ring
    _ = C * Real.exp (-s.re * L.re) * (1 + |s.im|) ^ A *
          Real.exp (-(Real.pi / 2 - |L.im|) * |s.im|) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Vertical integrability of `mellinZetaSqIntegrand L` on `Re(s) = σ` for
`σ ∈ [-5/4, 2] \ {1, 0, -1}` and `|L.im| < π / 2`. -/
theorem integrable_mellinZetaSqIntegrand_vertical {L : ℂ} (hL_im : |L.im| < Real.pi / 2)
    {σ : ℝ} (hσ_lo : -(5 / 4 : ℝ) ≤ σ) (hσ_hi : σ ≤ 2)
    (hσ1 : σ ≠ 1) (hσ0 : σ ≠ 0) (hσm1 : σ ≠ -1) :
    Integrable (fun y : ℝ ↦ mellinZetaSqIntegrand L ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨C, A, _, _, hstrip⟩ := norm_mellinZetaSqIntegrand_le_on_strip (L := L)
  let η : ℝ := (Real.pi / 2 - |L.im|) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hL_im)
  obtain ⟨B, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := A) hη
  have hcont : Continuous
      (fun y : ℝ ↦ mellinZetaSqIntegrand L ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hs_ne1 : s ≠ 1 := fun h ↦ hσ1 (by simpa [s] using congrArg Complex.re h)
    have hnot : ∀ m : ℕ, s ≠ -m := fun m h ↦ by
      have hre := congrArg Complex.re h
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, neg_re, natCast_re] at hre
      rcases m with _ | _ | m
      · exact hσ0 (by simpa using hre)
      · exact hσm1 (by simpa using hre)
      · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd : DifferentiableAt ℂ (mellinZetaSqIntegrand L) s :=
      ((Complex.differentiableAt_Gamma s hnot).mul
        ((differentiableAt_riemannZeta hs_ne1).pow 2)).mul
        (Complex.differentiable_exp.differentiableAt.comp s
          (differentiableAt_id.neg.mul_const L))
    exact hd.continuousAt.comp (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  let K : ℝ := max (max M₀ 0 * Real.exp η) (C * Real.exp (-σ * L.re) * B)
  have hdom : Integrable (fun y : ℝ ↦ K * Real.exp (-η * |y|)) volume := by
    have h1 := TauCeti.integrable_exp_neg_mul_abs hη
    exact (h1.congr (Eventually.of_forall fun y ↦ by rw [neg_mul])).const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt (1 : ℝ) |y| with hy | hy
  · have h1 := hstrip ((σ : ℂ) + (y : ℂ) * Complex.I) (by simp [hσ_lo]) (by simp [hσ_hi])
      (by simpa)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at h1
    have hsplit : Real.exp (-(Real.pi / 2 - |L.im|) * |y|) =
        Real.exp (-η * |y|) * Real.exp (-η * |y|) := by
      rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
    calc ‖mellinZetaSqIntegrand L ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (-σ * L.re) * ((1 + |y|) ^ A * Real.exp (-η * |y|)) *
            Real.exp (-η * |y|) := by
          rw [hsplit] at h1; linarith [h1]
      _ ≤ C * Real.exp (-σ * L.re) * B * Real.exp (-η * |y|) := by
          gcongr; exact hB_bd |y| (abs_nonneg y)
      _ ≤ K * Real.exp (-η * |y|) := by
          gcongr; exact le_max_right _ _
  · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_lt.mp hy |> fun h ↦ ⟨h.1.le, h.2.le⟩
    have h1 := hM₀ y hy_Icc
    have hexp_ge : Real.exp (-η) ≤ Real.exp (-η * |y|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])
    calc ‖mellinZetaSqIntegrand L ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ max M₀ 0 := h1.trans (le_max_left _ _)
      _ = (max M₀ 0 * Real.exp η) * Real.exp (-η) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ K * Real.exp (-η * |y|) :=
          mul_le_mul (le_max_left _ _) hexp_ge (Real.exp_pos _).le (by positivity)

private lemma tendsto_horiz_mellinZetaSqIntegrand_zero {L : ℂ} (hL_im : |L.im| < Real.pi / 2)
    {a b : ℝ} (ha : -(5 / 4 : ℝ) ≤ a) (hb : b ≤ 2) (hab : a ≤ b) (ε : ℝ) (hε : |ε| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in a..b, mellinZetaSqIntegrand L ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨C, A, _, _, hstrip⟩ := norm_mellinZetaSqIntegrand_le_on_strip (L := L)
  let η : ℝ := (Real.pi / 2 - |L.im|) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hL_im)
  obtain ⟨B, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := A) hη
  let E_max : ℝ := Real.exp (max (5 / 4 * |L.re|) (2 * |L.re|))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_upper : Tendsto (fun R : ℝ ↦ (C * E_max * B * (b - a)) * Real.exp (-η * R))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hη)).const_mul (C * E_max * B * (b - a))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have habs_εR : |ε * R| = R := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  have hbd_x : ∀ x ∈ Set.uIoc a b,
      ‖mellinZetaSqIntegrand L ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)‖ ≤
        C * E_max * B * Real.exp (-η * R) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx_lo : -(5 / 4 : ℝ) ≤ x := ha.trans hx.1.le
    have hx_hi : x ≤ 2 := hx.2.trans hb
    have h1 := hstrip ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)
      (by simp [hx_lo]) (by simp [hx_hi]) (by simp [habs_εR, hR])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, habs_εR] at h1
    have hexp_x : Real.exp (-x * L.re) ≤ E_max := by
      apply Real.exp_le_exp.mpr
      have habs_x : |x| ≤ 2 := abs_le.mpr ⟨by linarith, hx_hi⟩
      have : -x * L.re ≤ |-x * L.re| := le_abs_self _
      rw [abs_mul, abs_neg] at this
      exact this.trans ((mul_le_mul_of_nonneg_right habs_x (abs_nonneg _)).trans
        (le_max_right _ _))
    have hsplit : Real.exp (-(Real.pi / 2 - |L.im|) * R) =
        Real.exp (-η * R) * Real.exp (-η * R) := by
      rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
    calc ‖mellinZetaSqIntegrand L ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)‖
        ≤ C * Real.exp (-x * L.re) * ((1 + R) ^ A * Real.exp (-η * R)) *
            Real.exp (-η * R) := by
          rw [hsplit] at h1; linarith [h1]
      _ ≤ C * E_max * B * Real.exp (-η * R) := by
          gcongr; exact hB_bd R (by linarith)
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm_int
  exact hnorm_int.trans_eq (by ring)

/-- Helper turning rectangular residue convergence as `R → ∞` into a vertical-line difference. -/
private lemma vertical_diff_of_rectInt_eventually_eq {L : ℂ} (hL_im : |L.im| < Real.pi / 2)
    {a b : ℝ} {ca cb res : ℂ} (ha : -(5 / 4 : ℝ) ≤ a) (hb : b ≤ 2) (hab : a ≤ b)
    (ha_eq : ((a : ℝ) : ℂ) = ca) (hb_eq : ((b : ℝ) : ℂ) = cb)
    (ha1 : a ≠ 1) (ha0 : a ≠ 0) (ham1 : a ≠ -1)
    (hb1 : b ≠ 1) (hb0 : b ≠ 0) (hbm1 : b ≠ -1)
    (hrect : ∀ᶠ R : ℝ in atTop,
      rectInt (mellinZetaSqIntegrand L) a b (-R) R = 2 * (Real.pi : ℂ) * Complex.I * res) :
    (∫ y : ℝ, mellinZetaSqIntegrand L (cb + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, mellinZetaSqIntegrand L (ca + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * res := by
  have hint_b : Integrable
      (fun y : ℝ ↦ mellinZetaSqIntegrand L (cb + (y : ℂ) * Complex.I)) volume :=
    (integrable_mellinZetaSqIntegrand_vertical hL_im (hab.trans' ha) hb hb1 hb0 hbm1).congr
      (Eventually.of_forall fun y ↦ by rw [hb_eq])
  have hint_a : Integrable
      (fun y : ℝ ↦ mellinZetaSqIntegrand L (ca + (y : ℂ) * Complex.I)) volume :=
    (integrable_mellinZetaSqIntegrand_vertical hL_im ha (hab.trans hb) ha1 ha0 ham1).congr
      (Eventually.of_forall fun y ↦ by rw [ha_eq])
  have htend_b : Tendsto
      (fun R : ℝ ↦ ∫ y in (-R)..R, mellinZetaSqIntegrand L ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, mellinZetaSqIntegrand L (cb + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_b
      tendsto_neg_atTop_atBot tendsto_id).congr fun R ↦
        intervalIntegral.integral_congr fun y _ ↦ by rw [← hb_eq]
  have htend_a : Tendsto
      (fun R : ℝ ↦ ∫ y in (-R)..R, mellinZetaSqIntegrand L ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, mellinZetaSqIntegrand L (ca + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_a
      tendsto_neg_atTop_atBot tendsto_id).congr fun R ↦
        intervalIntegral.integral_congr fun y _ ↦ by rw [← ha_eq]
  have htend_bot : Tendsto
      (fun R : ℝ ↦ ∫ x in a..b, mellinZetaSqIntegrand L ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_horiz_mellinZetaSqIntegrand_zero hL_im ha hb hab (-1)
      (by norm_num)).congr fun R ↦ by simp
  have htend_top : Tendsto
      (fun R : ℝ ↦ ∫ x in a..b, mellinZetaSqIntegrand L ((x : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_horiz_mellinZetaSqIntegrand_zero hL_im ha hb hab 1
      (by norm_num)).congr fun R ↦ by simp
  have htend_rect : Tendsto (fun R : ℝ ↦ rectInt (mellinZetaSqIntegrand L) a b (-R) R) atTop
      (𝓝 (Complex.I * ((∫ y : ℝ, mellinZetaSqIntegrand L (cb + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, mellinZetaSqIntegrand L (ca + (y : ℂ) * Complex.I))))) := by
    simpa [rectInt_def, mul_sub] using
      (((htend_bot.sub htend_top).add (htend_b.const_mul Complex.I)).sub
        (htend_a.const_mul Complex.I))
  have heq_I := tendsto_nhds_unique htend_rect
    (tendsto_const_nhds.congr' (hrect.mono fun _ h ↦ h.symm))
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h := congrArg (Complex.I⁻¹ * ·) heq_I
  rwa [inv_mul_cancel_left₀ hI_ne,
    show Complex.I⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * res) = 2 * (Real.pi : ℂ) * res by
      field_simp [hI_ne]] at h

/-- Contour shift of `mellinZetaSqIntegrand L` between `Re(s) = 2` and `Re(s) = 1/2` across the
double pole at `s = 1`. -/
theorem integral_two_sub_half_mellinZetaSqIntegrand {L : ℂ} (hL_im : |L.im| < Real.pi / 2) :
    (∫ y : ℝ, mellinZetaSqIntegrand L ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, mellinZetaSqIntegrand L ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * (((Real.eulerMascheroniConstant : ℂ) - L) * Complex.exp (-L)) := by
  let U : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℂ := fun s ↦ Complex.Gamma s * zetaMulSubOne s ^ 2 * Complex.exp (-s * L)
  have hF_diff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs_re : (1 / 4 : ℝ) < s.re := hs
    have hnot : ∀ m : ℕ, s ≠ -m := fun m h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (((Complex.differentiableAt_Gamma s hnot).mul
      ((differentiable_zetaMulSubOne s).pow 2)).mul
      (Complex.differentiable_exp.differentiableAt.comp s
        (differentiableAt_id.neg.mul_const L))).differentiableWithinAt
  have hderiv_F1 : deriv F 1 =
      ((Real.eulerMascheroniConstant : ℂ) - L) * Complex.exp (-L) := by
    have hd_G : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant) 1 :=
      Complex.hasDerivAt_Gamma_one
    have hd_Z2 : HasDerivAt (fun s : ℂ ↦ zetaMulSubOne s ^ 2)
        (2 * (Real.eulerMascheroniConstant : ℂ)) 1 := by
      refine (hasDerivAt_zetaMulSubOne_one.mul hasDerivAt_zetaMulSubOne_one).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ sq (zetaMulSubOne s)) |>.congr_deriv ?_
      rw [zetaMulSubOne_one]; ring
    have hd_exp : HasDerivAt (fun s : ℂ ↦ Complex.exp (-s * L)) (-L * Complex.exp (-L)) 1 := by
      have hlin : HasDerivAt (fun s : ℂ ↦ -s * L) (-L) 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).neg.mul_const L
      refine hlin.cexp.congr_deriv ?_
      rw [neg_one_mul]; ring
    have hd_F : HasDerivAt F (((Real.eulerMascheroniConstant : ℂ) - L) * Complex.exp (-L)) 1 := by
      refine ((hd_G.mul hd_Z2).mul hd_exp).congr_deriv ?_
      simp only [Complex.Gamma_one, zetaMulSubOne_one, Pi.mul_apply, neg_one_mul]
      ring
    exact hd_F.deriv
  refine vertical_diff_of_rectInt_eventually_eq hL_im (a := 1 / 2) (b := 2)
    (by norm_num) le_rfl (by norm_num) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hsub : Set.Icc (1 / 2 : ℝ) 2 ×ℂ Set.Icc (-R) R ⊆ U :=
    fun z hz ↦ lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) hz.1.1
  have hcongr : rectInt (mellinZetaSqIntegrand L) (1 / 2) 2 (-R) R =
      rectInt (fun s : ℂ ↦ F s / (s - 1) ^ 2) (1 / 2) 2 (-R) R := by
    refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith)
      (p := 1) (by simp) (by simp)
      (by simp; linarith) (by simp; linarith) fun s _ hs ↦ ?_
    dsimp only [mellinZetaSqIntegrand, F]
    rw [riemannZeta_eq_zetaMulSubOne_div hs, div_pow]
    have hne : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs)
    field_simp [hne]
  rw [hcongr, rectInt_div_sub_sq_eq hU_open hsub (by simp; norm_num) (by simp)
    (by simp; linarith) (by simp; linarith) hF_diff, hderiv_F1]

/-- Contour shift of `mellinZetaSqIntegrand L` between `Re(s) = 1/2` and `Re(s) = -1/2` across the
simple pole at `s = 0` (residue `ζ(0)^2 = 1/4`). -/
theorem integral_half_sub_neg_half_mellinZetaSqIntegrand {L : ℂ}
    (hL_im : |L.im| < Real.pi / 2) :
    (∫ y : ℝ, mellinZetaSqIntegrand L ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, mellinZetaSqIntegrand L ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * (1 / 4 : ℂ) := by
  let U : Set ℂ := {s : ℂ | -(3 / 4 : ℝ) < s.re ∧ s.re < 3 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  let F : ℂ → ℂ := fun s ↦ Complex.Gamma (s + 1) * riemannZeta s ^ 2 * Complex.exp (-s * L)
  have hF_diff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs_ne1 : s ≠ 1 := fun h ↦ by
      have h2 : s.re < 3 / 4 := hs.2; rw [h, one_re] at h2; norm_num at h2
    have hnot : ∀ m : ℕ, s + 1 ≠ -m := fun m h ↦ by
      have hre : s.re + 1 = -(m : ℝ) := by simpa using congrArg Complex.re h
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
    exact (((Complex.differentiableAt_Gamma (s + 1) hnot).comp s
      (differentiableAt_id.add_const 1)).mul
      ((differentiableAt_riemannZeta hs_ne1).pow 2) |>.mul
      (Complex.differentiable_exp.differentiableAt.comp s
        (differentiableAt_id.neg.mul_const L))).differentiableWithinAt
  have hF0 : F 0 = (1 / 4 : ℂ) := by
    dsimp only [F]
    rw [zero_add, Complex.Gamma_one, riemannZeta_zero, neg_zero, zero_mul, Complex.exp_zero]
    norm_num
  refine vertical_diff_of_rectInt_eventually_eq hL_im (a := -(1 / 2)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hsub : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Set.Icc (-R) R ⊆ U :=
    fun z hz ↦ ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hcongr : rectInt (mellinZetaSqIntegrand L) (-(1 / 2)) (1 / 2) (-R) R =
      rectInt (fun s : ℂ ↦ F s / (s - 0)) (-(1 / 2)) (1 / 2) (-R) R := by
    refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith)
      (p := 0) (by simp) (by simp) (by simp; linarith) (by simp; linarith) fun s _ hs ↦ ?_
    dsimp only [mellinZetaSqIntegrand, F]
    rw [Complex.Gamma_add_one s hs, sub_zero]
    field_simp [hs]
  rw [hcongr, rectInt_div_sub_eq hU_open hsub (by simp) (by simp)
    (by simp; linarith) (by simp; linarith) hF_diff, hF0]

/-- Contour shift of `mellinZetaSqIntegrand L` between `Re(s) = -1/2` and `Re(s) = -5/4` across the
simple pole at `s = -1` (residue `-ζ(-1)^2 * exp L`). -/
theorem integral_neg_half_sub_neg_five_fourths_mellinZetaSqIntegrand {L : ℂ}
    (hL_im : |L.im| < Real.pi / 2) :
    (∫ y : ℝ, mellinZetaSqIntegrand L ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, mellinZetaSqIntegrand L ((-(5 / 4 : ℂ)) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * (-riemannZeta (-1) ^ 2 * Complex.exp L) := by
  let U : Set ℂ := {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s.re < -(1 / 4 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  let F : ℂ → ℂ := fun s ↦
    (Complex.Gamma (s + 2) / s) * riemannZeta s ^ 2 * Complex.exp (-s * L)
  have hF_diff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by
      have h2 : s.re < -(1 / 4 : ℝ) := hs.2; rw [h, zero_re] at h2; norm_num at h2
    have hs_ne1 : s ≠ 1 := fun h ↦ by
      have h2 : s.re < -(1 / 4 : ℝ) := hs.2; rw [h, one_re] at h2; norm_num at h2
    have hnot : ∀ m : ℕ, s + 2 ≠ -m := fun m h ↦ by
      have hre : s.re + 2 = -(m : ℝ) := by simpa using congrArg Complex.re h
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) m]
    exact ((((Complex.differentiableAt_Gamma (s + 2) hnot).comp s
      (differentiableAt_id.add_const 2)).div differentiableAt_id hs_ne0).mul
      ((differentiableAt_riemannZeta hs_ne1).pow 2) |>.mul
      (Complex.differentiable_exp.differentiableAt.comp s
        (differentiableAt_id.neg.mul_const L))).differentiableWithinAt
  have hFm1 : F (-1) = -riemannZeta (-1) ^ 2 * Complex.exp L := by
    dsimp only [F]
    rw [show (-1 : ℂ) + 2 = 1 by ring, Complex.Gamma_one, neg_neg, one_mul]
    ring
  refine vertical_diff_of_rectInt_eventually_eq hL_im (a := -(5 / 4)) (b := -(1 / 2))
    le_rfl (by norm_num) (by norm_num) (by push_cast; rfl) (by push_cast; rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hsub : Set.Icc (-(5 / 4 : ℝ)) (-(1 / 2)) ×ℂ Set.Icc (-R) R ⊆ U :=
    fun z hz ↦ ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hcongr : rectInt (mellinZetaSqIntegrand L) (-(5 / 4)) (-(1 / 2)) (-R) R =
      rectInt (fun s : ℂ ↦ F s / (s - (-1))) (-(5 / 4)) (-(1 / 2)) (-R) R := by
    refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith)
      (p := -1) (by simp; norm_num) (by simp)
      (by simp; linarith) (by simp; linarith) fun s hs_rect hsm1 ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ by
      have hre0 : s.re ≤ -(1 / 2 : ℝ) := hs_rect.1.2
      rw [h, zero_re] at hre0; norm_num at hre0
    have hs1 : s + 1 ≠ 0 := fun h ↦ hsm1 (by linear_combination h)
    have hG2 : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
      rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1,
        Complex.Gamma_add_one s hs0]
    dsimp only [mellinZetaSqIntegrand, F]
    rw [hG2, sub_neg_eq_add]
    field_simp [hs0, hs1]
  rw [hcongr, rectInt_div_sub_eq hU_open hsub (by simp; norm_num) (by simp; norm_num)
    (by simp; linarith) (by simp; linarith) hF_diff, hFm1]

end RiemannZeta
