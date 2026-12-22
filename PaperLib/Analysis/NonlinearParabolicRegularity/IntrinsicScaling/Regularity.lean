module

public import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Barenblatt
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Barenblatt Regularity, Mass Conservation, and Exact Porous-Medium PDE

This module establishes the analytical regularity and PDE properties of the Barenblatt–Pattle
fundamental profile $B_{m, A}(t, x)$ and Darcy pressure $v_{m, A}(t, x)$ on a finite-dimensional
real inner product space $E$: global Lipschitz regularity of the Darcy pressure, global spatial
$\frac{1}{m - 1}$-Hölder regularity of the profile for $m \ge 2$, failure of Fréchet
differentiability along the free-boundary sphere $\|x_0\| = R_{n, m, A}(t)$ for $m > 2$,
$C^\infty$ smoothness inside the positivity cone, compact support, Haar $L^1$ integrability and
exact mass conservation, the Aronson–Bénilan pressure Laplacian saturation identity
$\Delta v = -\alpha / t$, and the exact porous-medium PDE $\partial_t B = \Delta(B^m)$.

## Main declarations

* `TauCeti.PDE.abs_barenblattPressure_sub_le`, `TauCeti.PDE.lipschitzWith_barenblattPressure`,
  `TauCeti.PDE.abs_barenblattProfile_sub_le`, `TauCeti.PDE.holderWith_barenblattProfile`: global
  Lipschitz regularity of the Darcy pressure and global $\frac{1}{m - 1}$-Hölder regularity of
  the Barenblatt profile for $m \ge 2$.
* `TauCeti.PDE.not_differentiableAt_barenblattProfile_of_norm_eq`,
  `TauCeti.PDE.exists_norm_eq_barenblattRadius_and_not_differentiableAt`: free-boundary failure
  of Fréchet differentiability for $m > 2$ and non-vacuous witness on any nontrivial space.
* `TauCeti.PDE.contDiffAt_barenblattProfile_rpow`, `TauCeti.PDE.contDiffAt_barenblattPressure`,
  `TauCeti.PDE.differentiableAt_barenblattProfile_time`: interior $C^\infty$ spatial smoothness
  and time differentiability inside the positivity cone.
* `TauCeti.PDE.hasCompactSupport_barenblattProfile`, `TauCeti.PDE.integrable_barenblattProfile`,
  `TauCeti.PDE.integral_barenblattProfile_eq_one_time`,
  `TauCeti.PDE.integral_barenblattProfile_pos`: compact support, Haar $L^1$ integrability, exact
  mass conservation, and strict positivity of total mass.
* `TauCeti.PDE.laplacian_barenblattPressure_eq`,
  `TauCeti.PDE.deriv_barenblattProfile_eq_laplacian_rpow`: Aronson–Bénilan saturation
  $\Delta v = -\alpha / t$ and exact porous-medium PDE $\partial_t B = \Delta(B^m)$ inside the
  positivity cone.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Topology

/-! ### Private Hölder and scalar-profile helpers -/

private lemma holderOnWith_of_abs_sub_le {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {S : Set X} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ C * dist x y ^ γ) :
    HolderOnWith C.toNNReal γ.toNNReal f S := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal γ hγ, ENNReal.coe_nnreal_eq,
    Real.coe_toNNReal C hC, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma add_rpow_le_rpow_add_rpow {a d γ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : (a + d) ^ γ ≤ a ^ γ + d ^ γ := by
  by_cases hsum : a + d = 0
  · have ha0 : a = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [ha0, hd0, Real.zero_rpow hγ0.ne']
  · have hpos : 0 < a + d := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have h_unit : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ γ := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · simp [Real.zero_rpow hγ0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hγ1
    have hu := h_unit _ (div_nonneg ha hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have hv := h_unit _ (div_nonneg hd hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have h1 : 1 ≤ (a ^ γ + d ^ γ) / (a + d) ^ γ := by
      calc (1 : ℝ) = a / (a + d) + d / (a + d) := by rw [← add_div, div_self hpos.ne']
        _ ≤ (a / (a + d)) ^ γ + (d / (a + d)) ^ γ := add_le_add hu hv
        _ = (a ^ γ + d ^ γ) / (a + d) ^ γ := by
          rw [Real.div_rpow ha hpos.le, Real.div_rpow hd hpos.le, add_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos γ)).mp h1 |>.trans_eq' (one_mul _)

private lemma abs_rpow_sub_rpow_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : |a ^ γ - b ^ γ| ≤ |a - b| ^ γ := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hba)
  have hd : 0 ≤ a - b := sub_nonneg.mpr hba
  have hle : b ^ γ ≤ a ^ γ := Real.rpow_le_rpow hb hba hγ0.le
  have h := add_rpow_le_rpow_add_rpow hb hd hγ0 hγ1
  rw [add_sub_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hd]
  linarith

private lemma abs_max_sub_sq_sub_le {A c s₁ s₂ : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |max (A - c * s₁ ^ 2) 0 - max (A - c * s₂ ^ 2) 0| ≤ 2 * Real.sqrt (A * c) * |s₁ - s₂| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm, abs_sub_comm s₁ s₂]
    exact this hs₂ hs₁ (le_of_not_ge hle)
  set R : ℝ := Real.sqrt (A / c) with hR_def
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hA hc)
  have hR_sq : c * R ^ 2 = A := by
    rw [hR_def, Real.sq_sqrt (div_nonneg hA.le hc.le), mul_div_cancel₀ _ hc.ne']
  have hcR : c * R = Real.sqrt (A * c) := by
    have hc_sq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
    rw [hR_def, Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
    have hcs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    calc c * (Real.sqrt A / Real.sqrt c)
        = (Real.sqrt c * Real.sqrt c) * (Real.sqrt A / Real.sqrt c) := by rw [← hc_sq]
      _ = Real.sqrt A * Real.sqrt c := by field_simp
  have hmono : max (A - c * s₂ ^ 2) 0 ≤ max (A - c * s₁ ^ 2) 0 := by gcongr
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases h1 : R ≤ s₁
  · have hA1 : A - c * s₁ ^ 2 ≤ 0 := by nlinarith [sq_le_sq' (by linarith) h1]
    have hA2 : A - c * s₂ ^ 2 ≤ 0 := by nlinarith [sq_le_sq' (by linarith) hle]
    rw [max_eq_right hA1, max_eq_right hA2, sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  · push Not at h1
    have hA1 : 0 ≤ A - c * s₁ ^ 2 := by nlinarith [sq_le_sq' (by linarith) h1.le]
    by_cases h2 : s₂ ≤ R
    · have hA2 : 0 ≤ A - c * s₂ ^ 2 := by nlinarith [sq_le_sq' (by linarith) h2]
      rw [max_eq_left hA1, max_eq_left hA2]
      calc (A - c * s₁ ^ 2) - (A - c * s₂ ^ 2) = c * (s₁ + s₂) * (s₂ - s₁) := by ring
        _ ≤ c * (2 * R) * (s₂ - s₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le)
            (sub_nonneg.mpr hle)
        _ = 2 * Real.sqrt (A * c) * (s₂ - s₁) := by rw [← hcR]; ring
    · push Not at h2
      have hA2 : A - c * s₂ ^ 2 ≤ 0 := by nlinarith [sq_le_sq' (by linarith) h2.le]
      rw [max_eq_left hA1, max_eq_right hA2, sub_zero]
      calc A - c * s₁ ^ 2 = c * R ^ 2 - c * s₁ ^ 2 := by rw [hR_sq]
        _ = c * (R + s₁) * (R - s₁) := by ring
        _ ≤ c * (2 * R) * (s₂ - s₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le) (by linarith)
            (by linarith) (by positivity)
        _ = 2 * Real.sqrt (A * c) * (s₂ - s₁) := by rw [← hcR]; ring

private lemma two_mul_porousMediumKappa_div_sub_one (n : ℕ) {m : ℝ} (hm : 1 < m) :
    2 * m * porousMediumKappa n m / (m - 1) = porousMediumBeta n m := by
  have hn : 0 ≤ (n : ℝ) * (m - 1) := mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hm).le
  have hd : 0 < (n : ℝ) * (m - 1) + 2 := by linarith
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [porousMediumKappa_of_ne_zero hm0 hd.ne', porousMediumBeta_of_ne_zero hd.ne']
  field_simp

private lemma kappa_mul_barenblattRadius_sq (n : ℕ) {m A t : ℝ} (hm : 1 < m) (hA : 0 < A)
    (ht : 0 < t) :
    porousMediumKappa n m * barenblattRadius n m A t ^ 2 *
      t ^ (-(2 * porousMediumBeta n m)) = A := by
  have hκ : 0 < porousMediumKappa n m := porousMediumKappa_pos n hm
  rw [barenblattRadius_of_pos n hm hA ht, mul_pow, Real.sq_sqrt (div_nonneg hA.le hκ.le),
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have ht_inv : t ^ (porousMediumBeta n m * 2) * t ^ (-(2 * porousMediumBeta n m)) = 1 := by
    rw [← Real.rpow_add ht]; ring_nf; exact Real.rpow_zero t
  calc porousMediumKappa n m * (A / porousMediumKappa n m * t ^ (porousMediumBeta n m * 2)) *
          t ^ (-(2 * porousMediumBeta n m))
      = porousMediumKappa n m * (A / porousMediumKappa n m) *
          (t ^ (porousMediumBeta n m * 2) * t ^ (-(2 * porousMediumBeta n m))) := by ring
    _ = A := by rw [ht_inv, mul_one, mul_div_cancel₀ _ hκ.ne']

/-! ### Global spatial Hölder regularity vs. free-boundary non-differentiability -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eventually_profile_core_pos {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    ∀ᶠ y in 𝓝 x, 0 < A - porousMediumKappa (Module.finrank ℝ E) m * ‖y‖ ^ 2 *
      t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) := by
  have hcont : Continuous fun y : E ↦
      A - porousMediumKappa (Module.finrank ℝ E) m * ‖y‖ ^ 2 *
        t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) :=
    continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).mul continuous_const)
  exact hcont.continuousAt.eventually
    (lt_mem_nhds ((sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mpr hx))

private lemma abs_profile_core_sub_le {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    (x y : E) :
    |max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 -
        max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖y‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0| ≤
      2 * Real.sqrt (A * porousMediumKappa (Module.finrank ℝ E) m) *
        t ^ (-porousMediumBeta (Module.finrank ℝ E) m) * ‖x - y‖ := by
  set n := Module.finrank ℝ E
  set β := porousMediumBeta n m
  set κ := porousMediumKappa n m
  have hκ : 0 < κ := porousMediumKappa_pos n hm
  have hc : 0 < κ * t ^ (-(2 * β)) := mul_pos hκ (Real.rpow_pos_of_pos ht _)
  have hsqrt : Real.sqrt (A * (κ * t ^ (-(2 * β)))) = Real.sqrt (A * κ) * t ^ (-β) := by
    have ht_sq : t ^ (-(2 * β)) = (t ^ (-β)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; ring_nf
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hA.le hκ.le), ht_sq,
      Real.sqrt_sq (Real.rpow_nonneg ht.le _)]
  have hrew : ∀ z : E, A - κ * ‖z‖ ^ 2 * t ^ (-(2 * β)) = A - κ * t ^ (-(2 * β)) * ‖z‖ ^ 2 :=
    fun z ↦ by ring
  rw [hrew x, hrew y]
  calc |max (A - κ * t ^ (-(2 * β)) * ‖x‖ ^ 2) 0 - max (A - κ * t ^ (-(2 * β)) * ‖y‖ ^ 2) 0|
      ≤ 2 * Real.sqrt (A * (κ * t ^ (-(2 * β)))) * |‖x‖ - ‖y‖| :=
        abs_max_sub_sq_sub_le hA hc (norm_nonneg x) (norm_nonneg y)
    _ ≤ 2 * Real.sqrt (A * (κ * t ^ (-(2 * β)))) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)
    _ = 2 * Real.sqrt (A * κ) * t ^ (-β) * ‖x - y‖ := by rw [hsqrt]; ring

private lemma not_differentiableAt_of_outward_zero_inward_pos {f : E → ℝ} {x₀ : E} {ε : ℝ}
    (hx₀_ne : x₀ ≠ 0) (hf0 : f x₀ = 0) (hε : 0 < ε)
    (hout : ∀ s : ℝ, 0 ≤ s → f (x₀ + s • x₀) = 0)
    (hin : ∀ h : ℝ, 0 < h → h < 1 → ε * h ≤ f (x₀ - h • x₀)) :
    ¬ DifferentiableAt ℝ f x₀ := by
  intro hdf
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  set L := fderiv ℝ f x₀
  have ho := hdf.hasFDerivAt.isLittleO
  -- Outward ray `x₀ + s • x₀` (`s > 0`): `f` vanishes, so `|L x₀| ≤ δ ‖x₀‖` for every `δ > 0`.
  have hLx₀ : L x₀ = 0 := by
    by_contra hne
    have hc_pos : 0 < |L x₀| / (2 * ‖x₀‖) := div_pos (abs_pos.mpr hne) (by positivity)
    have h_out_cont : Tendsto (fun s : ℝ ↦ x₀ + s • x₀) (𝓝[>] 0) (𝓝 x₀) := by
      have h0 : Tendsto (fun s : ℝ ↦ x₀ + s • x₀) (𝓝 0) (𝓝 (x₀ + (0 : ℝ) • x₀)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const x₀)
      rw [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hev := h_out_cont.eventually (Asymptotics.isLittleO_iff.mp ho hc_pos)
    obtain ⟨s, hs_le, hs_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsub : x₀ + s • x₀ - x₀ = s • x₀ := add_sub_cancel_left x₀ (s • x₀)
    rw [hout s (le_of_lt hs_pos), hf0, hsub, map_smul, smul_eq_mul, sub_self, zero_sub,
      norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos, norm_smul,
      Real.norm_of_nonneg (le_of_lt hs_pos)] at hs_le
    have hcancel : s * |L x₀| ≤ s * (|L x₀| / 2) := by
      calc s * |L x₀| ≤ |L x₀| / (2 * ‖x₀‖) * (s * ‖x₀‖) := hs_le
        _ = s * (|L x₀| / 2) := by field_simp [hnx.ne']
    have habs_pos : 0 < |L x₀| := abs_pos.mpr hne
    nlinarith
  -- Inward ray `x₀ - h • x₀` (`h ∈ (0, 1)`): `f(x₀ - h • x₀) ≥ ε * h`, contradicting `o(h ‖x₀‖)`.
  have hc_in : 0 < ε / (2 * ‖x₀‖) := div_pos hε (by positivity)
  have h_in_cont : Tendsto (fun h : ℝ ↦ x₀ - h • x₀) (𝓝[>] 0) (𝓝 x₀) := by
    have h0 : Tendsto (fun h : ℝ ↦ x₀ - h • x₀) (𝓝 0) (𝓝 (x₀ - (0 : ℝ) • x₀)) :=
      tendsto_const_nhds.sub (tendsto_id.smul_const x₀)
    rw [zero_smul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_in := h_in_cont.eventually (Asymptotics.isLittleO_iff.mp ho hc_in)
  obtain ⟨h, hh_le, hh0, hh1⟩ := (hev_in.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hsub_in : x₀ - h • x₀ - x₀ = -(h • x₀) := sub_sub_cancel_left x₀ (h • x₀)
  have hfh_nonneg : 0 ≤ f (x₀ - h • x₀) := le_trans (by positivity) (hin h hh0 hh1)
  rw [hf0, hsub_in, map_neg, map_smul, hLx₀, smul_zero, neg_zero, sub_zero, sub_zero,
    Real.norm_of_nonneg hfh_nonneg, norm_neg, norm_smul,
    Real.norm_of_nonneg hh0.le] at hh_le
  have hupper : f (x₀ - h • x₀) ≤ ε * h / 2 := by
    calc f (x₀ - h • x₀) ≤ ε / (2 * ‖x₀‖) * (h * ‖x₀‖) := hh_le
      _ = ε * h / 2 := by field_simp [hnx.ne']
  have hpos_εh : 0 < ε * h := mul_pos hε hh0
  linarith [hin h hh0 hh1]

variable [FiniteDimensional ℝ E]

/-- Pointwise global Lipschitz bound for the Darcy pressure $x \mapsto v_{m, A}(t, x)$ when
$m > 1$, $A > 0$, and $t > 0$. -/
theorem abs_barenblattPressure_sub_le {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    (x y : E) :
    |barenblattPressure m A t x - barenblattPressure m A t y| ≤
      m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (A * porousMediumKappa (Module.finrank ℝ E) m) *
          t ^ (-porousMediumBeta (Module.finrank ℝ E) m)) * ‖x - y‖ := by
  rw [barenblattPressure_of_pos m A ht x, barenblattPressure_of_pos m A ht y, ← mul_sub, abs_mul]
  have hpref : 0 ≤ m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) :=
    mul_nonneg (div_nonneg (zero_lt_one.trans hm).le (sub_pos.mpr hm).le)
      (Real.rpow_nonneg ht.le _)
  rw [abs_of_nonneg hpref]
  exact (mul_le_mul_of_nonneg_left (abs_profile_core_sub_le hm hA ht x y) hpref).trans_eq (by ring)

/-- For $m > 1$, $A > 0$, and $t > 0$, the Darcy pressure $x \mapsto v_{m, A}(t, x)$ is globally
Lipschitz continuous on $E$. -/
theorem lipschitzWith_barenblattPressure {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    LipschitzWith
      (m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (A * porousMediumKappa (Module.finrank ℝ E) m) *
          t ^ (-porousMediumBeta (Module.finrank ℝ E) m))).toNNReal
      (barenblattPressure (E := E) m A t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hm0 : 0 ≤ m := (zero_lt_one.trans hm).le
  have hm1 : 0 ≤ m - 1 := (sub_pos.mpr hm).le
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact abs_barenblattPressure_sub_le hm hA ht x y

/-- Global spatial $\frac{1}{m - 1}$-Hölder estimate for the Barenblatt profile when $m \ge 2$,
$A > 0$, and $t > 0$. -/
theorem abs_barenblattProfile_sub_le {m A t : ℝ} (hm : 2 ≤ m) (hA : 0 < A) (ht : 0 < t)
    (x y : E) :
    |barenblattProfile m A t x - barenblattProfile m A t y| ≤
      t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (A * porousMediumKappa (Module.finrank ℝ E) m) *
          t ^ (-porousMediumBeta (Module.finrank ℝ E) m)) ^ (1 / (m - 1)) *
        ‖x - y‖ ^ (1 / (m - 1)) := by
  have hm1 : 1 < m := by linarith
  set γ : ℝ := 1 / (m - 1)
  have hγ0 : 0 < γ := div_pos zero_lt_one (sub_pos.mpr hm1)
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by linarith) (sub_pos.mpr hm1).le
  have hκ : 0 ≤ porousMediumKappa (Module.finrank ℝ E) m := (porousMediumKappa_pos _ hm1).le
  rw [barenblattProfile_of_pos m A ht x, barenblattProfile_of_pos m A ht y, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hrpow := (abs_rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hγ0 hγ1).trans
    ((Real.rpow_le_rpow (abs_nonneg _) (abs_profile_core_sub_le hm1 hA ht x y) hγ0.le).trans_eq
      (Real.mul_rpow (by positivity) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg ht.le _)).trans_eq (by ring)

/-- Bundled global `HolderWith` regularity of the Barenblatt profile $x \mapsto B_{m, A}(t, x)$
for $m \ge 2$, $A > 0$, and $t > 0$. -/
theorem holderWith_barenblattProfile {m A t : ℝ} (hm : 2 ≤ m) (hA : 0 < A) (ht : 0 < t) :
    HolderWith
      (t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
        (2 * Real.sqrt (A * porousMediumKappa (Module.finrank ℝ E) m) *
          t ^ (-porousMediumBeta (Module.finrank ℝ E) m)) ^ (1 / (m - 1))).toNNReal
      (1 / (m - 1)).toNNReal
      (barenblattProfile (E := E) m A t) := by
  rw [← holderOnWith_univ]
  have hm1 : 1 < m := by linarith
  have hκ : 0 ≤ porousMediumKappa (Module.finrank ℝ E) m := (porousMediumKappa_pos _ hm1).le
  refine holderOnWith_of_abs_sub_le (by positivity)
    (div_nonneg zero_le_one (sub_pos.mpr hm1).le) fun x _ y _ ↦ ?_
  simpa [dist_eq_norm] using abs_barenblattProfile_sub_le hm hA ht x y

/-- Failure of $C^1$ regularity across the free boundary: for $m > 2$, $A > 0$, and $t > 0$, at
every free-boundary interface point $x_0 \in E$ with $\|x_0\| = R_{n, m, A}(t)$, the spatial slice
$x \mapsto B_{m, A}(t, x)$ is not Fréchet differentiable at $x_0$. -/
theorem not_differentiableAt_barenblattProfile_of_norm_eq {m A t : ℝ} (hm : 2 < m) (hA : 0 < A)
    (ht : 0 < t) {x₀ : E} (hx₀ : ‖x₀‖ = barenblattRadius (Module.finrank ℝ E) m A t) :
    ¬ DifferentiableAt ℝ (barenblattProfile m A t) x₀ := by
  have hm1 : 1 < m := by linarith
  have hfx₀ : barenblattProfile m A t x₀ = 0 := by
    have hnot : ¬ 0 < barenblattProfile m A t x₀ := by
      rw [barenblattProfile_pos_iff hm1 hA ht, hx₀]; exact lt_irrefl _
    linarith [barenblattProfile_nonneg m A t x₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hR := barenblattRadius_pos (Module.finrank ℝ E) hm1 hA ht
    rw [h0, norm_zero] at hx₀
    linarith
  refine not_differentiableAt_of_outward_zero_inward_pos hx₀_ne hfx₀
    (ε := t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) * A ^ (1 / (m - 1)))
    (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hA _)) (fun s hs ↦ ?_)
    (fun h hh0 hh1 ↦ ?_)
  · have hnorm_ge : barenblattRadius (Module.finrank ℝ E) m A t ≤ ‖x₀ + s • x₀‖ := by
      rw [show x₀ + s • x₀ = (1 + s) • x₀ by rw [add_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by linarith), hx₀]
      nlinarith [barenblattRadius_nonneg (Module.finrank ℝ E) m A t]
    have hnot : ¬ 0 < barenblattProfile m A t (x₀ + s • x₀) := by
      rw [barenblattProfile_pos_iff hm1 hA ht]; exact not_lt.mpr hnorm_ge
    exact le_antisymm (not_lt.mp hnot) (barenblattProfile_nonneg m A t _)
  · have hR_ident := kappa_mul_barenblattRadius_sq (Module.finrank ℝ E) hm1 hA ht
    have hnorm_sq : ‖x₀ - h • x₀‖ ^ 2 =
        (1 - h) ^ 2 * barenblattRadius (Module.finrank ℝ E) m A t ^ 2 := by
      rw [show x₀ - h • x₀ = (1 - h) • x₀ by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by linarith), hx₀, mul_pow]
    have hcore_ge : A * h ≤ A - porousMediumKappa (Module.finrank ℝ E) m * ‖x₀ - h • x₀‖ ^ 2 *
        t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) := by
      rw [hnorm_sq]
      nlinarith [hR_ident, show h ^ 2 ≤ h by nlinarith]
    have hγ0 : 0 < 1 / (m - 1) := div_pos zero_lt_one (sub_pos.mpr hm1)
    have hγ1 : 1 / (m - 1) < 1 := (div_lt_one (sub_pos.mpr hm1)).mpr (by linarith)
    have hh_pow : h ≤ h ^ (1 / (m - 1)) := by
      simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_of_exponent_gt hh0 hh1 hγ1).le
    rw [barenblattProfile_of_pos m A ht]
    set ε := t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) * A ^ (1 / (m - 1))
    have hf_ge : ε * h ^ (1 / (m - 1)) ≤ t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) *
        max (A - porousMediumKappa (Module.finrank ℝ E) m * ‖x₀ - h • x₀‖ ^ 2 *
          t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))) 0 ^ (1 / (m - 1)) := by
      calc ε * h ^ (1 / (m - 1))
          = t ^ (-porousMediumAlpha (Module.finrank ℝ E) m) * (A * h) ^ (1 / (m - 1)) := by
            rw [Real.mul_rpow hA.le hh0.le, ← mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (mul_nonneg hA.le hh0.le) (hcore_ge.trans (le_max_left _ _)) hγ0.le)
            (Real.rpow_nonneg ht.le _)
    calc ε * h ≤ ε * h ^ (1 / (m - 1)) := by gcongr
      _ ≤ _ := hf_ge

/-- Non-vacuous free-boundary singularity witness on any nontrivial finite-dimensional real inner
product space $E$: for $m > 2$, $A > 0$, and $t > 0$, there exists $x_0 \in E$ on the
free-boundary sphere $\|x_0\| = R_{n, m, A}(t)$ at which $x \mapsto B_{m, A}(t, x)$ fails to be
Fréchet differentiable. -/
theorem exists_norm_eq_barenblattRadius_and_not_differentiableAt [Nontrivial E] {m A t : ℝ}
    (hm : 2 < m) (hA : 0 < A) (ht : 0 < t) :
    ∃ x₀ : E, ‖x₀‖ = barenblattRadius (Module.finrank ℝ E) m A t ∧
      ¬ DifferentiableAt ℝ (barenblattProfile m A t) x₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hR : 0 ≤ barenblattRadius (Module.finrank ℝ E) m A t :=
    barenblattRadius_nonneg (Module.finrank ℝ E) m A t
  let x₀ : E := (barenblattRadius (Module.finrank ℝ E) m A t / ‖v‖) • v
  have hx₀ : ‖x₀‖ = barenblattRadius (Module.finrank ℝ E) m A t := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hvn.le), div_mul_cancel₀ _ hvn.ne']
  exact ⟨x₀, hx₀, not_differentiableAt_barenblattProfile_of_norm_eq hm hA ht hx₀⟩

/-! ### Smoothness inside the positivity cone -/

/-- Inside the positivity cone $\|x\| < R_{n, m, A}(t)$ ($m > 1$, $A > 0$, $t > 0$), the nonlinear
flux $y \mapsto B_{m, A}(t, y)^m$ is $C^\infty$ near $x$. -/
theorem contDiffAt_barenblattProfile_rpow {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    ContDiffAt ℝ ⊤ (fun y : E ↦ barenblattProfile m A t y ^ m) x := by
  set φ : E → ℝ := fun y ↦
    A - porousMediumKappa (Module.finrank ℝ E) m * ‖y‖ ^ 2 *
      t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).mul contDiff_const)
  have heq : (fun y : E ↦ barenblattProfile m A t y ^ m) =ᶠ[𝓝 x]
      fun y : E ↦ t ^ (-porousMediumAlpha (Module.finrank ℝ E) m * m) * φ y ^ (m / (m - 1)) := by
    filter_upwards [eventually_profile_core_pos hm hA ht hx] with y hy
    rw [barenblattProfile_of_pos m A ht y, max_eq_left hy.le,
      Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hy.le, one_div_mul_eq_div]
  exact (contDiffAt_const.mul
    (hφ_cd.contDiffAt.rpow_const_of_ne
      ((sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mpr hx).ne')
    ).congr_of_eventuallyEq heq

/-- Inside the positivity cone $\|x\| < R_{n, m, A}(t)$ ($m > 1$, $A > 0$, $t > 0$), the Darcy
pressure $y \mapsto v_{m, A}(t, y)$ is $C^\infty$ near $x$. -/
theorem contDiffAt_barenblattPressure {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    ContDiffAt ℝ ⊤ (barenblattPressure (E := E) m A t) x := by
  set φ : E → ℝ := fun y ↦
    A - porousMediumKappa (Module.finrank ℝ E) m * ‖y‖ ^ 2 *
      t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m))
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).mul contDiff_const)
  have heq : barenblattPressure (E := E) m A t =ᶠ[𝓝 x] fun y : E ↦
      m / (m - 1) * t ^ (-(m - 1) * porousMediumAlpha (Module.finrank ℝ E) m) * φ y := by
    filter_upwards [eventually_profile_core_pos hm hA ht hx] with y hy
    rw [barenblattPressure_of_pos m A ht y, max_eq_left hy.le]
  exact (contDiffAt_const.mul hφ_cd.contDiffAt).congr_of_eventuallyEq heq

private lemma hasDerivAt_barenblattProfile_time {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    let n := Module.finrank ℝ E
    let α := porousMediumAlpha n m
    let β := porousMediumBeta n m
    let κ := porousMediumKappa n m
    let F₀ := A - κ * ‖x‖ ^ 2 * t ^ (-(2 * β))
    HasDerivAt (fun s ↦ barenblattProfile m A s x)
      ((-α) * t ^ (-α - 1) * F₀ ^ (1 / (m - 1)) +
        t ^ (-α) * (1 / (m - 1) * F₀ ^ (1 / (m - 1) - 1) *
          (2 * β * κ * ‖x‖ ^ 2 * t ^ (-(2 * β) - 1)))) t := by
  set n := Module.finrank ℝ E
  set α := porousMediumAlpha n m
  set β := porousMediumBeta n m
  set κ := porousMediumKappa n m
  set ψ : ℝ → ℝ := fun s ↦ A - κ * ‖x‖ ^ 2 * s ^ (-(2 * β))
  have hψ_pos : 0 < ψ t := (sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mpr hx
  have hψ_deriv : HasDerivAt ψ (2 * β * κ * ‖x‖ ^ 2 * t ^ (-(2 * β) - 1)) t := by
    have hr := Real.hasDerivAt_rpow_const (p := -(2 * β)) (Or.inl ht.ne')
    convert (hasDerivAt_const t A).fun_sub (hr.const_mul (κ * ‖x‖ ^ 2)) using 1; ring
  have hψ_rpow : HasDerivAt (fun s ↦ ψ s ^ (1 / (m - 1)))
      (1 / (m - 1) * ψ t ^ (1 / (m - 1) - 1) *
        (2 * β * κ * ‖x‖ ^ 2 * t ^ (-(2 * β) - 1))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := 1 / (m - 1)) (Or.inl hψ_pos.ne')).comp t hψ_deriv
  have hprod := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).mul hψ_rpow
  have heq : (fun s ↦ barenblattProfile m A s x) =ᶠ[𝓝 t]
      fun s ↦ s ^ (-α) * ψ s ^ (1 / (m - 1)) := by
    filter_upwards [lt_mem_nhds ht, hψ_deriv.continuousAt.eventually (lt_mem_nhds hψ_pos)]
      with s hs hψs
    rw [barenblattProfile_of_pos m A hs x, max_eq_left hψs.le]
  exact hprod.congr_of_eventuallyEq heq

/-- Inside the positivity cone $\|x\| < R_{n, m, A}(t)$ ($m > 1$, $A > 0$, $t > 0$), the time
trajectory $s \mapsto B_{m, A}(s, x)$ is differentiable at $t$. -/
theorem differentiableAt_barenblattProfile_time {m A t : ℝ} (hm : 1 < m) (hA : 0 < A)
    (ht : 0 < t) {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    DifferentiableAt ℝ (fun s ↦ barenblattProfile m A s x) t :=
  (hasDerivAt_barenblattProfile_time hm hA ht hx).differentiableAt

/-! ### Mass conservation and exact PDE on finite-dimensional inner product spaces -/

/-- On a finite-dimensional real inner product space $E$, every spatial slice
$x \mapsto B_{m, A}(t, x)$ ($m > 1$) has compact support. -/
theorem hasCompactSupport_barenblattProfile {m : ℝ} (hm : 1 < m) (A t : ℝ) :
    HasCompactSupport (barenblattProfile (E := E) m A t) := by
  by_cases ht : 0 < t
  · by_cases hA : 0 < A
    · rw [HasCompactSupport, tsupport_barenblattProfile hm hA ht]
      exact isCompact_closedBall 0 _
    · have hzero : barenblattProfile (E := E) m A t = 0 := by
        ext x
        rw [barenblattProfile_of_pos m A ht x]
        have hnonpos : A - porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
            t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) ≤ 0 := by
          have hprod : 0 ≤ porousMediumKappa (Module.finrank ℝ E) m * ‖x‖ ^ 2 *
              t ^ (-(2 * porousMediumBeta (Module.finrank ℝ E) m)) :=
            mul_nonneg (mul_nonneg (porousMediumKappa_pos _ hm).le (sq_nonneg _))
              (Real.rpow_nonneg ht.le _)
          linarith [not_lt.mp hA]
        rw [max_eq_right hnonpos, Real.zero_rpow (div_pos zero_lt_one (sub_pos.mpr hm)).ne',
          mul_zero]
        rfl
      rw [hzero]; exact HasCompactSupport.zero
  · rw [show barenblattProfile (E := E) m A t = 0 from
      funext (barenblattProfile_of_nonpos m A (not_lt.mp ht))]
    exact HasCompactSupport.zero

/-- For $m > 1$, every spatial slice $x \mapsto B_{m, A}(t, x)$ is integrable with respect to any
additive Haar measure $\mu$ on $E$. -/
theorem integrable_barenblattProfile [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {m : ℝ} (hm : 1 < m) (A t : ℝ) :
    Integrable (barenblattProfile (E := E) m A t) mu :=
  (continuous_barenblattProfile hm A t).integrable_of_hasCompactSupport
    (hasCompactSupport_barenblattProfile hm A t)

/-- Exact conservation of $L^1$ mass under additive Haar measures: for every $t > 0$,
$\int_E B_{m, A}(t, x) \, d\mu(x) = \int_E B_{m, A}(1, x) \, d\mu(x)$. -/
theorem integral_barenblattProfile_eq_one_time [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] (m A : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, barenblattProfile m A t x ∂mu = ∫ x, barenblattProfile m A 1 x ∂mu := by
  set n := Module.finrank ℝ E
  set α := porousMediumAlpha n m
  set β := porousMediumBeta n m
  have hpoint : ∀ x : E,
      barenblattProfile m A t x = t ^ (-α) * barenblattProfile m A 1 (t ^ (-β) • x) := fun x ↦ by
    have hsim := barenblattProfile_mul_smul m A ht zero_lt_one (t ^ (-β) • x)
    have hsmul : t ^ β • (t ^ (-β) • x) = x := by
      rw [smul_smul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul]
    rwa [mul_one, hsmul] at hsim
  simp_rw [hpoint]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg mu (barenblattProfile (E := E) m A 1) (t ^ (-β))
      (hR := Real.rpow_nonneg ht.le _),
    smul_eq_mul, ← mul_assoc]
  have hscale : t ^ (-α) * ((t ^ (-β)) ^ n)⁻¹ = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht,
      show -α + -(-β * (n : ℝ)) = 0 by linarith [porousMediumAlpha_eq_mul_beta n m],
      Real.rpow_zero]
  rw [hscale, one_mul]

/-- Strict positivity of the conserved Haar $L^1$ mass: for $m > 1$, $A > 0$, and $t > 0$,
$\int_E B_{m, A}(t, x) \, d\mu(x) > 0$. -/
theorem integral_barenblattProfile_pos [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t) :
    0 < ∫ x, barenblattProfile m A t x ∂mu :=
  (continuous_barenblattProfile hm A t).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_barenblattProfile hm A t)
    (fun x ↦ barenblattProfile_nonneg m A t x) (barenblattProfile_zero_pos (E := E) hm hA ht).ne'

/-- Aronson–Bénilan saturation identity inside the positivity cone: for $m > 1$, $A > 0$, $t > 0$,
and $\|x\| < R_{n, m, A}(t)$, the Darcy pressure satisfies
$\Delta v_{m, A}(t, x) = -\frac{\alpha_{n, m}}{t}$. -/
theorem laplacian_barenblattPressure_eq {m A t : ℝ} (hm : 1 < m) (hA : 0 < A) (ht : 0 < t)
    {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    Δ (barenblattPressure (E := E) m A t) x =
      -porousMediumAlpha (Module.finrank ℝ E) m / t := by
  set n := Module.finrank ℝ E
  set α := porousMediumAlpha n m
  set β := porousMediumBeta n m
  set κ := porousMediumKappa n m
  set c₀ : ℝ := m / (m - 1) * t ^ (-(m - 1) * α) * A
  set c₁ : ℝ := -(m / (m - 1) * t ^ (-(m - 1) * α) * κ * t ^ (-(2 * β)))
  set ρ : ℝ → ℝ := fun σ ↦ c₀ + c₁ * σ
  have heq : barenblattPressure (E := E) m A t =ᶠ[𝓝 x] fun y : E ↦ ρ (‖y‖ ^ 2) := by
    filter_upwards [eventually_profile_core_pos hm hA ht hx] with y hy
    rw [barenblattPressure_of_pos m A ht y, max_eq_left hy.le]
    dsimp only [ρ, c₀, c₁]; ring
  have hρ_cd : ContDiff ℝ 2 ρ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hρ_deriv : deriv ρ = fun _ ↦ c₁ := by
    ext σ
    have hd : HasDerivAt ρ c₁ σ := by
      simpa [ρ] using (hasDerivAt_const σ c₀).fun_add ((hasDerivAt_id σ).const_mul c₁)
    exact hd.deriv
  rw [(laplacian_congr_nhds heq).eq_of_nhds, hρ_cd.contDiffAt.laplacian_comp_norm_sq, hρ_deriv,
    deriv_const]
  have ht_pow : t ^ (-(m - 1) * α) * t ^ (-(2 * β)) = t⁻¹ := by
    rw [← Real.rpow_add ht,
      show -(m - 1) * α + -(2 * β) = -1 by
        linarith [sub_one_mul_porousMediumAlpha_add_two_mul_beta_of_one_lt n hm],
      Real.rpow_neg_one]
  calc 4 * ‖x‖ ^ 2 * 0 + 2 * (n : ℝ) * c₁
      = -(n : ℝ) * (2 * m * κ / (m - 1)) * (t ^ (-(m - 1) * α) * t ^ (-(2 * β))) := by
        dsimp only [c₁]; ring
    _ = -(n : ℝ) * β * t⁻¹ := by rw [two_mul_porousMediumKappa_div_sub_one n hm, ht_pow]
    _ = -α / t := by dsimp only [α, β]; rw [porousMediumAlpha_eq_mul_beta n m]; ring

private lemma norm_gradient_norm_sq (x : E) :
    ‖∇ (fun y : E ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) x = toDual ℝ E ((2 : ℝ) • x) := by
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]; ext w; simp [two_mul]
  have hgrad : ∇ (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x :=
    (toDual ℝ E).injective (by rw [toDual_gradient, hfd])
  rw [hgrad, norm_smul, Real.norm_of_nonneg (by positivity)]; ring

private lemma deriv_const_mul_sub_rpow_pair {a A c m σ₀ : ℝ} (hm : 1 < m)
    (hpos : 0 < A - c * σ₀) :
    ContDiffAt ℝ 2 (fun σ ↦ a * (A - c * σ) ^ (m / (m - 1))) σ₀ ∧
      deriv (fun σ ↦ a * (A - c * σ) ^ (m / (m - 1))) σ₀ =
        -c * (m / (m - 1)) * a * (A - c * σ₀) ^ (1 / (m - 1)) ∧
      deriv (deriv (fun σ ↦ a * (A - c * σ) ^ (m / (m - 1)))) σ₀ =
        c ^ 2 * (m / (m - 1) ^ 2) * a * (A - c * σ₀) ^ (1 / (m - 1) - 1) := by
  have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have h_sub_exp : m / (m - 1) - 1 = 1 / (m - 1) := by field_simp; ring
  have hcd : ContDiffAt ℝ 2 (fun σ ↦ a * (A - c * σ) ^ (m / (m - 1))) σ₀ :=
    contDiffAt_const.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hpos.ne')
  have hderiv_nhds : ∀ᶠ σ in 𝓝 σ₀,
      deriv (fun s ↦ a * (A - c * s) ^ (m / (m - 1))) σ =
        -c * (m / (m - 1)) * a * (A - c * σ) ^ (1 / (m - 1)) := by
    have hcont : ContinuousAt (fun σ : ℝ ↦ A - c * σ) σ₀ :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with σ hσ
    have hlin := (hasDerivAt_const σ A).fun_sub ((hasDerivAt_id' σ).const_mul c)
    rw [mul_one, zero_sub] at hlin
    have hmul := ((Real.hasDerivAt_rpow_const (p := m / (m - 1)) (Or.inl hσ.ne')).comp σ
      hlin).const_mul a
    rw [h_sub_exp] at hmul
    exact hmul.deriv.trans (by ring)
  have hlin0 := (hasDerivAt_const σ₀ A).fun_sub ((hasDerivAt_id' σ₀).const_mul c)
  rw [mul_one, zero_sub] at hlin0
  have hmul2 := ((Real.hasDerivAt_rpow_const (p := 1 / (m - 1)) (Or.inl hpos.ne')).comp
    σ₀ hlin0).const_mul (-c * (m / (m - 1)) * a)
  refine ⟨hcd, hderiv_nhds.self_of_nhds, ?_⟩
  rw [(hmul2.congr_of_eventuallyEq hderiv_nhds).deriv]
  field_simp

/-- Exact porous-medium PDE inside the positivity cone: for $m > 1$, $A > 0$, $t > 0$, and
$\|x\| < R_{n, m, A}(t)$, $\partial_t B_{m, A}(t, x) = \Delta (B_{m, A}(t, \cdot)^m)(x)$. -/
theorem deriv_barenblattProfile_eq_laplacian_rpow {m A t : ℝ} (hm : 1 < m) (hA : 0 < A)
    (ht : 0 < t) {x : E} (hx : ‖x‖ < barenblattRadius (Module.finrank ℝ E) m A t) :
    deriv (fun s ↦ barenblattProfile m A s x) t =
      Δ (fun y : E ↦ barenblattProfile m A t y ^ m) x := by
  set n := Module.finrank ℝ E
  set α := porousMediumAlpha n m
  set β := porousMediumBeta n m
  set κ := porousMediumKappa n m
  set c : ℝ := κ * t ^ (-(2 * β))
  set F₀ : ℝ := A - κ * ‖x‖ ^ 2 * t ^ (-(2 * β))
  have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hF₀_pos : 0 < F₀ := (sub_porousMediumKappa_mul_norm_sq_pos_iff hm hA ht x).mpr hx
  set H : ℝ → ℝ := fun σ ↦ t ^ (-α * m) * (A - c * σ) ^ (m / (m - 1))
  set q : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq_x : A - c * q x = F₀ := by dsimp only [F₀, c, q]; ring
  have hAq_pos : 0 < A - c * q x := by rwa [hq_x]
  have heq : (fun y : E ↦ barenblattProfile m A t y ^ m) =ᶠ[𝓝 x] H ∘ q := by
    filter_upwards [eventually_profile_core_pos hm hA ht hx] with y hy
    rw [Function.comp_apply, barenblattProfile_of_pos m A ht y, max_eq_left hy.le,
      Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hy.le, one_div_mul_eq_div]
    dsimp only [H, q, c, α, β, κ, n]; ring_nf
  obtain ⟨hH_cd, hH1, hH2⟩ :=
    deriv_const_mul_sub_rpow_pair (a := t ^ (-α * m)) hm hAq_pos
  have hq_cd : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
  rw [(hasDerivAt_barenblattProfile_time hm hA ht hx).deriv, (laplacian_congr_nhds heq).eq_of_nhds,
    hH_cd.laplacian_comp hq_cd, norm_gradient_norm_sq x, TauCeti.laplacian_norm_sq x,
    hH1, hH2, hq_x]
  have hκβ : 2 * m * κ / (m - 1) = β := two_mul_porousMediumKappa_div_sub_one n hm
  have hαβ : α = (n : ℝ) * β := porousMediumAlpha_eq_mul_beta n m
  have hexp1 : -α * m + -(2 * β) = -α - 1 := by
    linarith [sub_one_mul_porousMediumAlpha_add_two_mul_beta_of_one_lt n hm]
  have ht1 : t ^ (-α * m) * t ^ (-(2 * β)) = t ^ (-α - 1) := by rw [← Real.rpow_add ht, hexp1]
  have ht2 : t ^ (-α * m) * (t ^ (-(2 * β))) ^ 2 = t ^ (-α) * t ^ (-(2 * β) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; push_cast; linarith [hexp1]
  have hcoeff1 : -κ * (m / (m - 1)) * (2 * (n : ℝ)) = -α := by
    calc -κ * (m / (m - 1)) * (2 * (n : ℝ)) = -(n : ℝ) * (2 * m * κ / (m - 1)) := by ring
      _ = -α := by rw [hκβ, hαβ]; ring
  have hcoeff2 : 4 * κ ^ 2 * (m / (m - 1) ^ 2) = 1 / (m - 1) * (2 * β * κ) := by
    calc 4 * κ ^ 2 * (m / (m - 1) ^ 2)
        = 1 / (m - 1) * (2 * (2 * m * κ / (m - 1)) * κ) := by field_simp; ring
      _ = 1 / (m - 1) * (2 * β * κ) := by rw [hκβ]
  dsimp only [c]
  calc (-α) * t ^ (-α - 1) * F₀ ^ (1 / (m - 1)) +
          t ^ (-α) * (1 / (m - 1) * F₀ ^ (1 / (m - 1) - 1) *
            (2 * β * κ * ‖x‖ ^ 2 * t ^ (-(2 * β) - 1)))
      = (4 * κ ^ 2 * (m / (m - 1) ^ 2)) * (t ^ (-α * m) * (t ^ (-(2 * β))) ^ 2) *
            F₀ ^ (1 / (m - 1) - 1) * ‖x‖ ^ 2 +
          (-κ * (m / (m - 1)) * (2 * (n : ℝ))) * (t ^ (-α * m) * t ^ (-(2 * β))) *
            F₀ ^ (1 / (m - 1)) := by rw [hcoeff1, hcoeff2, ht1, ht2]; ring
    _ = (κ * t ^ (-(2 * β))) ^ 2 * (m / (m - 1) ^ 2) * t ^ (-α * m) *
            F₀ ^ (1 / (m - 1) - 1) * (4 * ‖x‖ ^ 2) +
          -(κ * t ^ (-(2 * β))) * (m / (m - 1)) * t ^ (-α * m) * F₀ ^ (1 / (m - 1)) *
            (2 * (n : ℝ)) := by ring

end InnerProductSpace

end TauCeti.PDE
