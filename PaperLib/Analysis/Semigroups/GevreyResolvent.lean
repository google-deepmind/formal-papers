module

public import PaperLib.Analysis.Semigroups.GevreySmoothness
public import PaperLib.Analysis.Semigroups.HalfLineShift
public import PaperLib.Analysis.Semigroups.HankelInversion
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Taylor's Gevrey Resolvent Theorem

This module proves **Taylor's Gevrey resolvent theorem** for uniformly bounded complex-linear
$C_0$-semigroups on complex Banach spaces (Taylor, 1989, Chapter II / Theorem 4; Chen–Triggiani,
1990), under standard Lean axioms:

1. **Taylor's Gevrey resolvent theorem**:
   If `S` is a complex-linear $C_0$-semigroup on a complex Banach space `X` satisfying
   `S.HasGrowthBound 0 M`, `0 < Ψ < 1`, `0 < R₀`, `K > 0`, `iω ∈ ρ(A)` and
   `‖R(iω, A)‖ ≤ K |ω|^{-Ψ}` for `|ω| ≥ R₀`, then `S.IsGevreySemigroupOfOrder (1 / Ψ)`.
   The corresponding `Filter.limsup` formulation on `Filter.cocompact ℝ` is also deduced.
2. **Concrete non-vacuity and sharpness witnesses**:
   Positive witness via `ofBounded (-ContinuousLinearMap.id ℝ ℂ)`, spectral and growth-bound
   sharpness witnesses on `ℂ`, and a non-Gevrey contraction semigroup witness via the
   $L^1((0, \infty))$ right shift.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.isGevreySemigroupOfOrder_of_resolvent_imag_rpow`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isGevreySemigroupOfOrder_of_limsup_resolvent_imag`
* `Semigroups.GevreyResolvent.ofBounded_neg_one_id_complex_gevrey`
* `Semigroups.GevreyResolvent.not_resolvent_imag_unitary_id_complex`
* `Semigroups.GevreyResolvent.not_hasGrowthBound_zero_exp_id_complex`
* `Semigroups.GevreyResolvent.not_isGevreySemigroupOfOrder_rightShiftHalfLineL1`

## References

* Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B.
  Rodrigues Mendes, *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as
  Timoshenko Beams with Thermoelastic Effects and Intermediate Damping*, arXiv:2309.04906 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Semigroups.GevreyContour Set Topology
open scoped Interval NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 1. Taylor's Gevrey Resolvent Theorem -/

section TaylorResolvents

private lemma nat_add_two_le_two_pow (n : ℕ) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

private lemma nat_add_two_rpow_le_factorial {Ψ : ℝ} (hΨ : 0 < Ψ) (n : ℕ) :
    (n + 2 : ℝ) ^ ((n + 2 : ℝ) / Ψ) ≤
      (2 * Real.exp 2) ^ (1 / Ψ) * ((4 * Real.exp 1) ^ (1 / Ψ)) ^ n *
        (n.factorial : ℝ) ^ (1 / Ψ) := by
  have hfac_pos : (0 : ℝ) < ((n + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (n + 2 : ℝ) ^ (n + 2) ≤ Real.exp (n + 2 : ℝ) * ((n + 2).factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (n + 2 : ℝ) (by positivity) (n + 2))
  have hfac_le : ((n + 2).factorial : ℝ) ≤ 2 * 4 ^ n * (n.factorial : ℝ) := by
    have ha : n + 2 ≤ 2 ^ (n + 1) := nat_add_two_le_two_pow n
    have hb : n + 1 ≤ 2 ^ n := by
      cases n with
      | zero => norm_num
      | succ m => exact nat_add_two_le_two_pow m
    have h24 : 2 ^ (n + 1) * 2 ^ n = 2 * 4 ^ n := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have hnat : (n + 2).factorial ≤ 2 * 4 ^ n * n.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      calc (n + 2) * ((n + 1) * n.factorial) = ((n + 2) * (n + 1)) * n.factorial := by ring
        _ ≤ (2 ^ (n + 1) * 2 ^ n) * n.factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
        _ = (2 * 4 ^ n) * n.factorial := by rw [h24]
    exact_mod_cast hnat
  have hexp_eq : Real.exp (n + 2 : ℝ) = Real.exp 2 * (Real.exp 1) ^ n := by
    rw [add_comm (n : ℝ) 2, Real.exp_add, ← Real.exp_natCast_mul, mul_one]
  have hbase : (n + 2 : ℝ) ^ (n + 2) ≤
      (2 * Real.exp 2) * (4 * Real.exp 1) ^ n * (n.factorial : ℝ) := by
    refine h2.trans ?_
    rw [hexp_eq]
    calc Real.exp 2 * (Real.exp 1) ^ n * ((n + 2).factorial : ℝ)
        ≤ Real.exp 2 * (Real.exp 1) ^ n * (2 * 4 ^ n * (n.factorial : ℝ)) := by gcongr
      _ = (2 * Real.exp 2) * (4 * Real.exp 1) ^ n * (n.factorial : ℝ) := by rw [mul_pow]; ring
  have hrpow := Real.rpow_le_rpow (by positivity) hbase (one_div_pos.mpr hΨ).le
  have hlhs : ((n + 2 : ℝ) ^ (n + 2)) ^ (1 / Ψ) = (n + 2 : ℝ) ^ ((n + 2 : ℝ) / Ψ) := by
    rw [← Real.rpow_natCast (n + 2 : ℝ) (n + 2), ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hrhs : ((2 * Real.exp 2) * (4 * Real.exp 1) ^ n * (n.factorial : ℝ)) ^ (1 / Ψ) =
      (2 * Real.exp 2) ^ (1 / Ψ) * ((4 * Real.exp 1) ^ (1 / Ψ)) ^ n *
        (n.factorial : ℝ) ^ (1 / Ψ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (4 * Real.exp 1) n, ← Real.rpow_mul (by positivity),
      mul_comm (n : ℝ) (1 / Ψ), Real.rpow_mul (by positivity), Real.rpow_natCast]
  rwa [hlhs, hrhs] at hrpow

private lemma contDiffOn_Ioi_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (hf : ∀ (r : ℕ) {t : ℝ}, 0 < t → HasDerivAt (f r) (f (r + 1) t) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f 0) (Set.Ioi 0) ∧
      ∀ (n : ℕ) {t : ℝ}, 0 < t → iteratedDeriv n (f 0) t = f n t := by
  have h_all : ∀ (k r : ℕ), ContDiffOn ℝ k (f r) (Set.Ioi 0) := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hf r (mem_Ioi.mp ht)).continuousAt.continuousWithinAt
    | succ k ihk =>
      intro r
      rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun t ht ↦ (hf r (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt,
        fun htop ↦ absurd htop (WithTop.coe_ne_top),
        ContDiffOn.congr (ihk (r + 1)) fun t ht ↦ (hf r (mem_Ioi.mp ht)).deriv⟩
  refine ⟨contDiffOn_infty.mpr fun k ↦ h_all k 0, fun n t ht ↦ ?_⟩
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (f 0) =ᶠ[𝓝 t] f n := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact ih u (mem_Ioi.mp hu)
    rw [hev.deriv_eq, (hf n ht).deriv]

/-- **Taylor's Gevrey resolvent theorem** (algebraic decay formulation): if `S` is a uniformly
bounded (`HasGrowthBound 0 M`) complex-linear $C_0$-semigroup on a complex Banach space `X`,
`0 < Ψ < 1`, `R₀ > 0`, `K > 0`, `iω ∈ ρ(A)` and `‖R(iω, A)‖ ≤ K |ω|^{-Ψ}` for `|ω| ≥ R₀`, then
`S.IsGevreySemigroupOfOrder (1 / Ψ)`. -/
theorem isGevreySemigroupOfOrder_of_resolvent_imag_rpow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ R₀ K : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1) (hR₀ : 0 < R₀)
    (hK : 0 < K)
    (hres : ∀ ω : ℝ, R₀ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ)) :
    S.IsGevreySemigroupOfOrder (1 / Ψ) := by
  set R₁ : ℝ := max R₀ 1
  have hR₁ : 1 ≤ R₁ := le_max_right R₀ 1
  have hR₀_le : R₀ ≤ R₁ := le_max_left R₀ 1
  have hres₁ : ∀ ω : ℝ, R₁ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet :=
    fun ω hω ↦ hres ω (hR₀_le.trans hω)
  have hbound₁ : ∀ ω : ℝ, R₁ ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K * |ω| ^ (-Ψ) :=
    fun ω hω ↦ hbound ω (hR₀_le.trans hω)
  set K₁ : ℝ := max K 1
  set c : ℝ := (2 * K₁)⁻¹
  have hc_pos : 0 < c := by positivity
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  let G : ℕ → ℝ → (X →L[ℂ] X) := fun n t ↦
    if 0 < t then (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      contourGamma c Ψ R₁ 1 (S.gevreyResKer hS n t) else 0
  let restr : (X →L[ℂ] X) →L[ℝ] (X →L[ℝ] X) :=
    ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ
  let Gℝ : ℕ → ℝ → (X →L[ℝ] X) := fun n t ↦ restr (G n t)
  have hG_deriv : ∀ (n : ℕ) {t : ℝ}, 0 < t → HasDerivAt (G n) (G (n + 1) t) t := by
    intro n t ht
    have h0 :=
      (S.hasDerivAt_contourGamma_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres₁ hbound₁ n ht).const_smul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    have hG_at : G (n + 1) t =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          contourGamma c Ψ R₁ 1 (S.gevreyResKer hS (n + 1) t) := by
      dsimp only [G]; rw [ite_eq_left ht]
    rw [hG_at]
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    dsimp only [G]; rw [ite_eq_left (mem_Ioi.mp hu)]
    rfl
  have hGℝ_deriv : ∀ (n : ℕ) {t : ℝ}, 0 < t → HasDerivAt (Gℝ n) (Gℝ (n + 1) t) t :=
    fun n t ht ↦ restr.hasFDerivAt.comp_hasDerivAt t (hG_deriv n ht)
  obtain ⟨hcd_Gℝ, hderiv_Gℝ⟩ := contDiffOn_Ioi_of_step Gℝ hGℝ_deriv
  have hGℝ0_eq : Set.EqOn (fun t : ℝ ↦ S.realOperator t) (Gℝ 0) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    ext z
    have hG0 : G 0 t = S.complexLinearOperator hS t.toNNReal := by
      dsimp only [G]
      rw [ite_eq_left ht0]
      exact S.contourGamma_gevreyResKer_zero_eq_complexLinearOperator hS hb hΨ0 hΨ1 hR₁ hK
        hres₁ hbound₁ ht0
    change S.realOperator t z = G 0 t z
    conv_lhs => rw [← Real.coe_toNNReal t ht0.le]
    rw [hG0, S.complexLinearOperator_apply hS, S.realOperator_coe]
  refine (S.isGevreySemigroupOfOrder_iff_contDiffOn (one_div_pos.mpr hΨ0)).mpr ⟨?_, ?_⟩
  · exact hcd_Gℝ.congr hGℝ0_eq
  · intro a b ha hab
    have hinv_int : ∫ ω in Ioi R₁, ω ^ (-2 : ℝ) = R₁⁻¹ := by
      have hd : ∀ ω ∈ Ici R₁, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (ω ^ (-2 : ℝ)) ω := by
        intro ω hω
        have hω_pos : 0 < ω := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR₁) hω
        have h1 := (hasDerivAt_inv hω_pos.ne').neg
        refine h1.congr_deriv ?_
        rw [neg_neg, Real.rpow_neg hω_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have htend : Tendsto (fun x : ℝ ↦ -x⁻¹) atTop (𝓝 0) := by
        simpa only [neg_zero] using
          (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).neg
      have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)) htend
      simpa [sub_zero, neg_neg] using hi
    have hR₁_inv_le : R₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR₁
    let C_ray : ℝ := (c * Ψ + 1) * (2 * M * K₁) * (2 * Real.exp 2) ^ (1 / Ψ) /
      (Ψ * c * a) ^ (2 / Ψ)
    let R_ray : ℝ := (c + 1) * ((4 * Real.exp 1) / (Ψ * c * a)) ^ (1 / Ψ)
    let R_seg : ℝ := c * R₁ ^ Ψ + R₁ + 1
    let C₀ : ℝ := max ((2 * Real.pi)⁻¹ * (2 * C_ray + 2 * ((1 + c * R₁ ^ Ψ) * Real.exp b *
        (2 * M * K₁)) + 2 * R₁ * Real.exp b * M)) 1
    let R₀_bd : ℝ := max R_ray R_seg
    have hC_ray_pos : 0 < C_ray := by positivity
    have hR_ray_pos : 0 < R_ray := by positivity
    have hR_seg_pos : 0 < R_seg := by positivity
    refine ⟨C₀, by positivity, R₀_bd, by positivity, fun n t ht ↦ ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hev : (fun u : ℝ ↦ S.realOperator u) =ᶠ[𝓝 t] Gℝ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      exact hGℝ0_eq hu
    rw [hev.iteratedDeriv_eq, hderiv_Gℝ n ht0]
    change ‖(G n t).restrictScalars ℝ‖ ≤ _
    rw [ContinuousLinearMap.norm_restrictScalars]
    dsimp only [G]
    rw [ite_eq_left ht0, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by simp]
    have hfac_ge : (1 : ℝ) ≤ (n.factorial : ℝ) ^ (1 / Ψ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n))
        (one_div_pos.mpr hΨ0).le
    have hray_norm : ∀ sg_c sg_im : ℝ, |sg_c| = 1 → |sg_im| = 1 →
        ‖∫ ω in Ioi R₁, (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)‖ ≤
          C_ray * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      intro sg_c sg_im hsg_c hsg_im
      set M_n : ℝ := (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
        ((n + 2 : ℝ) / (Ψ * c * a)) ^ ((n + 2 : ℝ) / Ψ)
      have h_int_dom : IntegrableOn (fun ω : ℝ ↦ M_n * ω ^ (-2 : ℝ)) (Ioi R₁) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul M_n
      have h_bd_ae : ∀ᵐ ω ∂volume.restrict (Ioi R₁),
          ‖(((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)‖ ≤
            M_n * ω ^ (-2 : ℝ) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦
          (S.tail_bound_gevreyResKer hS hb hΨ0 hΨ1 hR₁ hK hres₁ hbound₁ hsg_c hsg_im n ha ht.1 hω).2
      have h_le1 : ‖∫ ω in Ioi R₁,
          (((sg_c * c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
            S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + ((sg_im * ω : ℝ) : ℂ) * Complex.I)‖ ≤
          M_n := by
        calc ‖∫ ω in Ioi R₁, _‖
            ≤ ∫ ω in Ioi R₁, ‖_‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ω in Ioi R₁, M_n * ω ^ (-2 : ℝ) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) h_int_dom h_bd_ae
          _ = M_n * R₁⁻¹ := by rw [integral_const_mul, hinv_int]
          _ ≤ M_n * 1 := mul_le_mul_of_nonneg_left hR₁_inv_le (by positivity)
          _ = M_n := mul_one _
      have hnat := nat_add_two_rpow_le_factorial hΨ0 n
      have h_Mn_le : M_n ≤ C_ray * R_ray ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
        have hden_pos : 0 < Ψ * c * a := by positivity
        have hfrac_eq : ((n + 2 : ℝ) / (Ψ * c * a)) ^ ((n + 2 : ℝ) / Ψ) =
            (n + 2 : ℝ) ^ ((n + 2 : ℝ) / Ψ) / (Ψ * c * a) ^ ((n + 2 : ℝ) / Ψ) :=
          Real.div_rpow (by positivity) hden_pos.le ((n + 2 : ℝ) / Ψ)
        have hden_pow : (Ψ * c * a) ^ ((n + 2 : ℝ) / Ψ) =
            (Ψ * c * a) ^ (2 / Ψ) * ((Ψ * c * a) ^ (1 / Ψ)) ^ n := by
          rw [show ((n + 2 : ℝ) / Ψ) = 2 / Ψ + (1 / Ψ) * (n : ℝ) by ring,
            Real.rpow_add hden_pos, Real.rpow_mul hden_pos.le, Real.rpow_natCast]
        have hR_ray_eq : R_ray = (c + 1) * (4 * Real.exp 1) ^ (1 / Ψ) / (Ψ * c * a) ^ (1 / Ψ) := by
          dsimp only [R_ray]
          rw [Real.div_rpow (by positivity) hden_pos.le (1 / Ψ)]; ring
        dsimp only [M_n]
        rw [hfrac_eq, hden_pow]
        calc (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
              ((n + 2 : ℝ) ^ ((n + 2 : ℝ) / Ψ) /
                ((Ψ * c * a) ^ (2 / Ψ) * ((Ψ * c * a) ^ (1 / Ψ)) ^ n))
            ≤ (c * Ψ + 1) * (2 * M * K₁) * (c + 1) ^ n *
                (((2 * Real.exp 2) ^ (1 / Ψ) * ((4 * Real.exp 1) ^ (1 / Ψ)) ^ n *
                  (n.factorial : ℝ) ^ (1 / Ψ)) /
                  ((Ψ * c * a) ^ (2 / Ψ) * ((Ψ * c * a) ^ (1 / Ψ)) ^ n)) := by gcongr
          _ = C_ray * ((c + 1) * (4 * Real.exp 1) ^ (1 / Ψ) / (Ψ * c * a) ^ (1 / Ψ)) ^ n *
                (n.factorial : ℝ) ^ (1 / Ψ) := by
              dsimp only [C_ray]; rw [div_pow, mul_pow]; ring
          _ = C_ray * R_ray ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by rw [← hR_ray_eq]
      exact h_le1.trans (h_Mn_le.trans (by
        have hRr : R_ray ≤ R₀_bd := le_max_left _ _
        gcongr))
    have hhoriz_norm : ∀ sg : ℝ, |sg| = 1 →
        ‖∫ x in (-c * R₁ ^ Ψ)..1,
          S.gevreyResKer hS n t ((x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I)‖ ≤
          ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) *
            R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      intro sg hsg
      have hbd : ∀ x ∈ Set.uIoc (-c * R₁ ^ Ψ) 1,
          ‖S.gevreyResKer hS n t ((x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I)‖ ≤
            Real.exp b * (2 * M * K₁) * R_seg ^ n := by
        intro x hx
        have hx_icc := Set.uIoc_subset_uIcc hx
        have h_seg_le : -c * R₁ ^ Ψ ≤ 1 := by
          have : 0 ≤ c * R₁ ^ Ψ := by positivity
          linarith
        rw [Set.uIcc_of_le h_seg_le] at hx_icc
        set s : ℂ := (x : ℂ) + ((sg * R₁ : ℝ) : ℂ) * Complex.I
        have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
        have him : |s.im| = R₁ := by simp [s, abs_mul, hsg, abs_of_pos hR₁_pos]
        have hre : -(2 * max K 1)⁻¹ * |s.im| ^ Ψ ≤ s.re := by
          rw [him]; simpa [s, c, K₁] using hx_icc.1
        have hr_bd := (resolvent_mem_and_norm_le_of_imag_rpow hS hb hR₁ hK hres₁ hbound₁
          (by rw [him]) hre).2
        have hr_le : ‖LinearPMap.resolvent (S.complexGenerator hS) s‖ ≤ 2 * M * K₁ := by
          have h1 : |s.im| ^ (-Ψ) ≤ 1 := by
            rw [him]; exact Real.rpow_le_one_of_one_le_of_nonpos hR₁ (neg_nonpos.mpr hΨ0.le)
          exact hr_bd.trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity))
        have hsn_le : ‖s‖ ≤ R_seg := by
          have hsum := Complex.norm_le_abs_re_add_abs_im s
          have hre_abs : |s.re| ≤ c * R₁ ^ Ψ + 1 := by
            have : s.re = x := by simp [s]
            rw [this, abs_le]
            refine ⟨by linarith [hx_icc.1], ?_⟩
            have : 0 ≤ c * R₁ ^ Ψ := by positivity
            linarith [hx_icc.2]
          rw [him] at hsum
          dsimp only [R_seg]; linarith
        have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ ≤ Real.exp b := by
          rw [Complex.norm_exp, Real.exp_le_exp]
          have hre_st : (s * (t : ℂ)).re = x * t := by simp [s]
          rw [hre_st]
          calc x * t ≤ 1 * t := mul_le_mul_of_nonneg_right hx_icc.2 ht0.le
            _ = t := one_mul t
            _ ≤ b := ht.2
        rw [gevreyResKer_def, norm_smul, norm_mul, norm_pow]
        calc (‖s‖ ^ n * ‖Complex.exp (s * (t : ℂ))‖) *
              ‖LinearPMap.resolvent (S.complexGenerator hS) s‖
            ≤ (R_seg ^ n * Real.exp b) * (2 * M * K₁) := by gcongr
          _ = Real.exp b * (2 * M * K₁) * R_seg ^ n := by ring
      have h_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen_eq : 1 - (-c * R₁ ^ Ψ) = 1 + c * R₁ ^ Ψ := by ring
      have hlen : |1 - (-c * R₁ ^ Ψ)| = 1 + c * R₁ ^ Ψ := by
        rw [hlen_eq, abs_of_nonneg (by positivity)]
      rw [hlen] at h_int
      refine h_int.trans ?_
      have hRs : R_seg ≤ R₀_bd := le_max_right _ _
      calc (Real.exp b * (2 * M * K₁) * R_seg ^ n) * (1 + c * R₁ ^ Ψ)
          = ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) * R_seg ^ n * 1 := by ring
        _ ≤ ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) * R₀_bd ^ n *
              (n.factorial : ℝ) ^ (1 / Ψ) := by gcongr
    have hvert_norm :
        ‖Complex.I • ∫ y in (-R₁)..R₁, S.gevreyResKer hS n t ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (2 * R₁ * Real.exp b * M) * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      have hbd : ∀ y ∈ Set.uIoc (-R₁) R₁,
          ‖S.gevreyResKer hS n t ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp b * M * R_seg ^ n := by
        intro y hy
        have hy_icc := Set.uIoc_subset_uIcc hy
        rw [Set.uIcc_of_le (by linarith)] at hy_icc
        set s : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
        have hsn_le : ‖s‖ ≤ R_seg := by
          have hsum := Complex.norm_le_abs_re_add_abs_im s
          have hre1 : |s.re| = 1 := by simp [s]
          have him1 : |s.im| ≤ R₁ := by
            have : s.im = y := by simp [s]
            rw [this, abs_le]; exact hy_icc
          rw [hre1] at hsum
          dsimp only [R_seg]
          have : 0 ≤ c * R₁ ^ Ψ := by positivity
          linarith
        have hexp_le : ‖Complex.exp (s * (t : ℂ))‖ ≤ Real.exp b := by
          rw [Complex.norm_exp, Real.exp_le_exp]
          have hre_st : (s * (t : ℂ)).re = t := by simp [s]
          rw [hre_st]; exact ht.2
        have hs_re : (0 : ℝ) < s.re := by simp [s]
        have hr_le : ‖LinearPMap.resolvent (S.complexGenerator hS) s‖ ≤ M := by
          simpa [s] using S.norm_resolvent_complexGenerator_le hS hb hs_re
        rw [gevreyResKer_def, norm_smul, norm_mul, norm_pow]
        calc (‖s‖ ^ n * ‖Complex.exp (s * (t : ℂ))‖) *
              ‖LinearPMap.resolvent (S.complexGenerator hS) s‖
            ≤ (R_seg ^ n * Real.exp b) * M := by gcongr
          _ = Real.exp b * M * R_seg ^ n := by ring
      have h_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |R₁ - (-R₁)| = 2 * R₁ := by
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
      rw [hlen] at h_int
      refine h_int.trans ?_
      have hRs : R_seg ≤ R₀_bd := le_max_right _ _
      calc (Real.exp b * M * R_seg ^ n) * (2 * R₁)
          = (2 * R₁ * Real.exp b * M) * R_seg ^ n * 1 := by ring
        _ ≤ (2 * R₁ * Real.exp b * M) * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by gcongr
    have h1 := hray_norm 1 (-1) (by norm_num) (by norm_num)
    have h2 := hhoriz_norm (-1) (by norm_num)
    have h4 := hhoriz_norm 1 (by norm_num)
    have h5 := hray_norm (-1) 1 (by norm_num) (by norm_num)
    have h1' : ‖∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)‖ ≤
        C_ray * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      simpa only [one_mul, neg_mul, Complex.ofReal_neg, sub_eq_add_neg] using h1
    have h2' : ‖∫ x in (-c * R₁ ^ Ψ)..1,
          S.gevreyResKer hS n t ((x : ℂ) - (R₁ : ℂ) * Complex.I)‖ ≤
        ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) *
          R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      simpa only [neg_mul, one_mul, Complex.ofReal_neg, sub_eq_add_neg] using h2
    have h4' : ‖∫ x in (-c * R₁ ^ Ψ)..1,
          S.gevreyResKer hS n t ((x : ℂ) + (R₁ : ℂ) * Complex.I)‖ ≤
        ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) *
          R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      simpa only [one_mul] using h4
    have h5' : ‖∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ ≤
        C_ray * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      simpa only [neg_mul, one_mul, Complex.ofReal_neg] using h5
    have hcg_le : ‖contourGamma c Ψ R₁ 1 (S.gevreyResKer hS n t)‖ ≤
        (2 * C_ray + 2 * ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) +
          2 * R₁ * Real.exp b * M) * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
      rw [contourGamma_def]
      simp only [Complex.ofReal_one]
      have htri : ∀ a₁ a₂ a₃ a₄ a₅ : X →L[ℂ] X,
          ‖a₁ + a₂ + a₃ - a₄ + a₅‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := by
        intro a₁ a₂ a₃ a₄ a₅
        linarith [norm_add_le (a₁ + a₂ + a₃ - a₄) a₅, norm_sub_le (a₁ + a₂ + a₃) a₄,
          norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
      linarith [htri
        (∫ ω in Ioi R₁, (((c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
        (∫ x in (-c * R₁ ^ Ψ)..1, S.gevreyResKer hS n t ((x : ℂ) - (R₁ : ℂ) * Complex.I))
        (Complex.I • ∫ y in (-R₁)..R₁, S.gevreyResKer hS n t ((1 : ℂ) + (y : ℂ) * Complex.I))
        (∫ x in (-c * R₁ ^ Ψ)..1, S.gevreyResKer hS n t ((x : ℂ) + (R₁ : ℂ) * Complex.I))
        (∫ ω in Ioi R₁, (((-c * Ψ * ω ^ (Ψ - 1) : ℝ) : ℂ) + Complex.I) •
          S.gevreyResKer hS n t (((-c * ω ^ Ψ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))]
    have hpi_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    calc (2 * Real.pi)⁻¹ * ‖contourGamma c Ψ R₁ 1 (S.gevreyResKer hS n t)‖
        ≤ (2 * Real.pi)⁻¹ *
            ((2 * C_ray + 2 * ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) +
              2 * R₁ * Real.exp b * M) * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ)) :=
          mul_le_mul_of_nonneg_left hcg_le hpi_nn
      _ = ((2 * Real.pi)⁻¹ * (2 * C_ray + 2 * ((1 + c * R₁ ^ Ψ) * Real.exp b * (2 * M * K₁)) +
            2 * R₁ * Real.exp b * M)) * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by ring
      _ ≤ C₀ * R₀_bd ^ n * (n.factorial : ℝ) ^ (1 / Ψ) := by
          gcongr; exact le_max_left _ _

/-- **Taylor's Gevrey resolvent theorem** (`Filter.limsup` formulation on `Filter.cocompact ℝ`):
if `S` is uniformly bounded (`HasGrowthBound 0 M`), complex linear, `0 < Ψ < 1`, `iω ∈ ρ(A)` for
large `|ω|`, and `limsup_{|ω| → ∞} |ω|^Ψ ‖R(iω, A)‖ < ∞`, then
`S.IsGevreySemigroupOfOrder (1 / Ψ)`. -/
theorem isGevreySemigroupOfOrder_of_limsup_resolvent_imag {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M Ψ : ℝ} (hb : S.HasGrowthBound 0 M) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ < 1)
    (hres : ∀ᶠ ω : ℝ in cocompact ℝ,
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hlim : Filter.limsup (fun ω : ℝ ↦
        ((|ω| ^ Ψ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : ℝ) :
          EReal))
      (cocompact ℝ) < ⊤) :
    S.IsGevreySemigroupOfOrder (1 / Ψ) := by
  obtain ⟨K, hK_bd, _⟩ := EReal.exists_between_coe_real (max_lt hlim (EReal.coe_lt_top 0))
  have hK_pos : 0 < K := EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hK_bd)
  have hK_lt : Filter.limsup (fun ω : ℝ ↦
      ((|ω| ^ Ψ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ : ℝ) :
        EReal))
      (cocompact ℝ) < (K : EReal) :=
    (le_max_left _ _).trans_lt hK_bd
  have hev : ∀ᶠ ω : ℝ in cocompact ℝ,
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
        |ω| ^ Ψ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ < K := by
    refine hres.and ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hK_lt] with ω hω
    exact EReal.coe_lt_coe_iff.mp hω
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  obtain ⟨C, hC_comp, hC_sub⟩ := hev
  obtain ⟨r, hr_ball⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hC_comp.isBounded
  set R₀ : ℝ := max r 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hout : ∀ ω : ℝ, R₀ ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
        |ω| ^ Ψ * ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ < K := by
    intro ω hω
    refine hC_sub ?_
    intro hmemC
    have hball := hr_ball hmemC
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    linarith [le_max_left r 1]
  refine S.isGevreySemigroupOfOrder_of_resolvent_imag_rpow hS hb hΨ0 hΨ1 hR₀_pos hK_pos
    (fun ω hω ↦ (hout ω hω).1) (fun ω hω ↦ ?_)
  have hω_pos : 0 < |ω| := lt_of_lt_of_le hR₀_pos hω
  have hlt := (hout ω hω).2
  rw [Real.rpow_neg hω_pos.le, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos hω_pos Ψ)]
  exact hlt.le

end TaylorResolvents

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### 2. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace Semigroups.GevreyResolvent

open TauCeti.Semigroups TauCeti.Semigroups.StronglyContinuousSemigroup

private lemma pow_scalar_id_restrictScalars (c : ℂ) (t : ℝ) (n : ℕ) (x : ℂ) :
    ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n) x =
      (t * c) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', show ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) *
        (t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n) x =
        (t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))
          (((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n) x) from rfl,
      ih, smul_apply, ContinuousLinearMap.coe_restrictScalars', smul_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, pow_succ']
    ring

private lemma exp_scalar_id_restrictScalars (c : ℂ) (t : ℝ) (x : ℂ) :
    NormedSpace.exp (t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) x =
      Complex.exp ((t : ℂ) * c) * x := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsumm : Summable fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ •
        ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n)) :=
    NormedSpace.expSeries_summable' _
  have heval : (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ •
      ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n))) x =
      ∑' n : ℕ, (((n.factorial : ℝ)⁻¹ •
        ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n)) x) :=
    (ContinuousLinearMap.apply ℝ ℂ x).map_tsum hsumm
  have hpt : (fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ •
        ((t • ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) ^ n)) x) =
      fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * ((t * c) ^ n * x) := by
    ext n
    rw [smul_apply, pow_scalar_id_restrictScalars, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  rw [heval, hpt]
  have hexp : ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * (t * c) ^ n = Complex.exp ((t : ℂ) * c) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul]
  rw [← hexp, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  ring

private lemma scalar_semigroup_props (c : ℂ) :
    let Aℂ : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
    let S : StronglyContinuousSemigroup ℂ := ofBounded (Aℂ.restrictScalars ℝ)
    ∃ hS : S.IsComplexLinear, S.complexGenerator hS = Aℂ.toLinearMap.toPMap ⊤ := by
  intro Aℂ S
  have hgen : S.generator = (Aℂ.toLinearMap.toPMap ⊤).restrictScalars ℝ := by
    rw [ofBounded_generator]
    refine LinearPMap.ext ?_ fun x _ _ ↦ by simp
    ext x; simp
  have hS : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hgen
  exact ⟨hS, S.complexGenerator_eq_of_generator_eq_restrictScalars hS hgen⟩

private lemma mem_resolventSet_scalar_id_iff (c z : ℂ) :
    z ∈ ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤).continuousResolventSet ↔
      z ≠ c := by
  rw [ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff]
  constructor
  · intro hz hzc
    subst hzc
    have hu := hz
    change IsUnit (algebraMap ℂ (ℂ →L[ℂ] ℂ) z - z • ContinuousLinearMap.id ℂ ℂ) at hu
    have hzero : algebraMap ℂ (ℂ →L[ℂ] ℂ) z - z • ContinuousLinearMap.id ℂ ℂ = 0 := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hzero] at hu
    exact not_isUnit_zero hu
  · intro hne
    change IsUnit (algebraMap ℂ (ℂ →L[ℂ] ℂ) z - c • ContinuousLinearMap.id ℂ ℂ)
    refine ⟨⟨(z - c) • ContinuousLinearMap.id ℂ ℂ, (z - c)⁻¹ • ContinuousLinearMap.id ℂ ℂ,
        ?_, ?_⟩, ?_⟩
    · refine ContinuousLinearMap.ext fun w ↦ ?_; simp [sub_ne_zero.mpr hne]
    · refine ContinuousLinearMap.ext fun w ↦ ?_; simp [sub_ne_zero.mpr hne]
    · refine ContinuousLinearMap.ext fun w ↦ ?_; simp [Algebra.algebraMap_eq_smul_one, sub_smul]

private lemma resolvent_scalar_id_apply (c z : ℂ) (hne : z ≠ c) (w : ℂ) :
    LinearPMap.resolvent
        ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) z w =
      (z - c)⁻¹ * w := by
  have hz : z ∈
      ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤).continuousResolventSet :=
    (mem_resolventSet_scalar_id_iff c z).mpr hne
  have h1 := LinearPMap.smul_sub_apply_resolvent hz w
  change z * LinearPMap.resolvent
      ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) z w -
      c * LinearPMap.resolvent
        ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) z w = w at h1
  have h2 : (z - c) * LinearPMap.resolvent
      ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) z w = w := by
    calc (z - c) * _ = z * _ - c * _ := by ring
      _ = w := h1
  calc LinearPMap.resolvent
        ((c • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤) z w
      = (z - c)⁻¹ * ((z - c) * _) := by rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne),
          one_mul]
    _ = (z - c)⁻¹ * w := by rw [h2]

/-- **Positive non-vacuity witness**: the bounded-generator semigroup generated by `-id` on `ℂ`
satisfies all hypotheses of `isGevreySemigroupOfOrder_of_resolvent_imag_rpow` jointly with
`M = 1`, `Ψ = 1 / 2`, `R₀ = 1`, `K = 1`, and is therefore of Gevrey class `2` (`1 / (1 / 2)`). -/
theorem ofBounded_neg_one_id_complex_gevrey :
    let Aℂ : ℂ →L[ℂ] ℂ := (-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let S : StronglyContinuousSemigroup ℂ := ofBounded (Aℂ.restrictScalars ℝ)
    ∃ hS : S.IsComplexLinear,
      S.HasGrowthBound 0 1 ∧
        (∀ ω : ℝ, 1 ≤ |ω| →
          ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
            ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
              1 * |ω| ^ (-(1 / 2 : ℝ))) ∧
        S.IsGevreySemigroupOfOrder 2 := by
  let Aℂ : ℂ →L[ℂ] ℂ := (-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let S : StronglyContinuousSemigroup ℂ := ofBounded (Aℂ.restrictScalars ℝ)
  obtain ⟨hS, hcG⟩ := scalar_semigroup_props (-1)
  have hb : S.HasGrowthBound 0 1 := by
    refine hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
    rw [zero_mul, Real.exp_zero, mul_one, ofBounded_realOperator_of_nonneg _ ht]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [exp_scalar_id_restrictScalars, norm_mul, Complex.norm_exp, one_mul]
    have hre : ((t : ℂ) * (-1 : ℂ)).re = -t := by simp
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
  have hspec : ∀ ω : ℝ, 1 ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
          1 * |ω| ^ (-(1 / 2 : ℝ)) := by
    intro ω hω
    have hne : ((ω : ℂ) * Complex.I) ≠ (-1 : ℂ) := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    rw [hcG]
    refine ⟨(mem_resolventSet_scalar_id_iff (-1) _).mpr hne, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [resolvent_scalar_id_apply (-1) _ hne x, norm_mul, norm_inv]
    have hns : ‖((ω : ℂ) * Complex.I - (-1 : ℂ))‖ = Real.sqrt (1 + ω ^ 2) := by
      have heq : (ω : ℂ) * Complex.I - (-1 : ℂ) = (1 : ℂ) + (ω : ℂ) * Complex.I := by ring
      rw [heq]
      simpa only [Complex.ofReal_one, one_pow] using Complex.norm_add_mul_I 1 ω
    rw [hns]
    have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω
    have hle : |ω| ≤ 1 + ω ^ 2 := by
      have hsq : |ω| ≤ |ω| ^ 2 := le_self_pow₀ hω (by norm_num)
      rw [sq_abs] at hsq; linarith
    have hsqrt : Real.sqrt |ω| ≤ Real.sqrt (1 + ω ^ 2) := Real.sqrt_le_sqrt hle
    have hsqrt_inv : (Real.sqrt (1 + ω ^ 2))⁻¹ ≤ 1 * |ω| ^ (-(1 / 2 : ℝ)) := by
      rw [one_mul, Real.rpow_neg hω_pos.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hω_pos) hsqrt
    exact mul_le_mul_of_nonneg_right hsqrt_inv (norm_nonneg x)
  refine ⟨hS, hb, hspec, ?_⟩
  have hg := S.isGevreySemigroupOfOrder_of_resolvent_imag_rpow hS hb
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one zero_lt_one
    (fun ω hω ↦ (hspec ω hω).1) (fun ω hω ↦ (hspec ω hω).2)
  rwa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at hg

/-- **Spectral sharpness witness**: boundedness (`HasGrowthBound 0 1`) alone does not ensure
`iω ∈ ρ(A)` at large `|ω|`; for the unitary rotation group `exp(it)` on `ℂ`, `i ∈ σ(A)`. -/
theorem not_resolvent_imag_unitary_id_complex :
    ∃ (S : StronglyContinuousSemigroup ℂ) (hS : S.IsComplexLinear),
      S.HasGrowthBound 0 1 ∧
        ¬ (∀ ω : ℝ, 1 ≤ |ω| →
          ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet) := by
  let Aℂ : ℂ →L[ℂ] ℂ := Complex.I • ContinuousLinearMap.id ℂ ℂ
  let S : StronglyContinuousSemigroup ℂ := ofBounded (Aℂ.restrictScalars ℝ)
  obtain ⟨hS, hcG⟩ := scalar_semigroup_props Complex.I
  have hb : S.HasGrowthBound 0 1 := by
    refine hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
    rw [zero_mul, Real.exp_zero, mul_one, ofBounded_realOperator_of_nonneg _ ht]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [exp_scalar_id_restrictScalars, norm_mul, Complex.norm_exp, one_mul]
    have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  refine ⟨S, hS, hb, fun hall ↦ ?_⟩
  have h1 := hall 1 (by simp)
  rw [hcG, mem_resolventSet_scalar_id_iff] at h1
  exact h1 (by simp)

/-- **Uniform-boundedness sharpness witness**: an unbounded semigroup (`ofBounded id` on `ℂ`) can
satisfy the full imaginary-axis resolvent decay `‖R(iω, A)‖ ≤ |ω|^{-1/2}` for `|ω| ≥ 1` while
failing `HasGrowthBound 0 M` for every `M : ℝ`. -/
theorem not_hasGrowthBound_zero_exp_id_complex :
    ∃ (S : StronglyContinuousSemigroup ℂ) (hS : S.IsComplexLinear),
      (∀ ω : ℝ, 1 ≤ |ω| →
        ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
            |ω| ^ (-(1 / 2 : ℝ))) ∧
        ¬ ∃ M : ℝ, S.HasGrowthBound 0 M := by
  let Aℂ : ℂ →L[ℂ] ℂ := (1 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let S : StronglyContinuousSemigroup ℂ := ofBounded (Aℂ.restrictScalars ℝ)
  obtain ⟨hS, hcG⟩ := scalar_semigroup_props 1
  have hspec : ∀ ω : ℝ, 1 ≤ |ω| →
      ((ω : ℂ) * Complex.I) ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤
          |ω| ^ (-(1 / 2 : ℝ)) := by
    intro ω hω
    have hne : ((ω : ℂ) * Complex.I) ≠ (1 : ℂ) := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    rw [hcG]
    refine ⟨(mem_resolventSet_scalar_id_iff 1 _).mpr hne, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [resolvent_scalar_id_apply 1 _ hne x, norm_mul, norm_inv]
    have hns : ‖((ω : ℂ) * Complex.I - (1 : ℂ))‖ = Real.sqrt (1 + ω ^ 2) := by
      have heq : ‖((ω : ℂ) * Complex.I - (1 : ℂ))‖ = ‖(-1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
        congr 1; ring
      rw [heq]
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_sq, one_pow] using
        Complex.norm_add_mul_I (-1) ω
    rw [hns]
    have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω
    have hle : |ω| ≤ 1 + ω ^ 2 := by
      have hsq : |ω| ≤ |ω| ^ 2 := le_self_pow₀ hω (by norm_num)
      rw [sq_abs] at hsq; linarith
    have hsqrt_inv : (Real.sqrt (1 + ω ^ 2))⁻¹ ≤ |ω| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hω_pos.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ (Real.sqrt_pos.mpr hω_pos) (Real.sqrt_le_sqrt hle)
    exact mul_le_mul_of_nonneg_right hsqrt_inv (norm_nonneg x)
  refine ⟨S, hS, hspec, ?_⟩
  rintro ⟨M, hb⟩
  have hbd : ∀ t : ℝ, 0 ≤ t → Real.exp t ≤ M := by
    intro t ht
    have hop := hb.bound t ht
    rw [zero_mul, Real.exp_zero, mul_one, ofBounded_realOperator_of_nonneg _ ht] at hop
    have hx := (S.realOperator t).le_opNorm (1 : ℂ)
    rw [ofBounded_realOperator_of_nonneg _ ht] at hx
    have hev : NormedSpace.exp (t • (Aℂ.restrictScalars ℝ)) (1 : ℂ) = Real.exp t := by
      rw [exp_scalar_id_restrictScalars, mul_one, mul_one, Complex.ofReal_exp]
    rw [hev, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, norm_one, mul_one] at hx
    exact hx.trans hop
  have htend : Tendsto Real.exp atTop atTop := Real.tendsto_exp_atTop
  obtain ⟨t, ht1, ht2⟩ :=
    ((htend.eventually (eventually_gt_atTop M)).and (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hbd t ht2]

/-- **Non-Gevrey contraction witness**: the right-shift contraction semigroup on
$L^1((0, \infty), \mathbb{R})$ (`MeasureTheory.rightShiftHalfLineL1Semigroup`) fails
`IsGevreySemigroupOfOrder δ` for every `δ : ℝ`, because shifting `1_{(0, 1]}` to `1_{(1, 2]}`
produces a jump discontinuity at `a = 1` outside $W^{1,1}_0((0, \infty), \mathbb{R})$. -/
theorem not_isGevreySemigroupOfOrder_rightShiftHalfLineL1 (δ : ℝ) :
    ¬ rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.IsGevreySemigroupOfOrder δ := by
  intro hG
  set S := rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup
  let f₀ : ℝ → ℝ := Set.indicator (Ioc 0 1) 1
  have hf₀_int : IntegrableOn f₀ (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let φ₀ : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) :=
    (memLp_one_iff_integrable.mpr hf₀_int).toLp f₀
  let φ₁ : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) := S.realOperator 1 φ₀
  have hmem1 : φ₁ ∈ S.domain := by
    have h := hG.2.1 1 1 φ₀ zero_lt_one
    rwa [LinearPMap.domainPow_one, S.generator_domain] at h
  obtain ⟨ψ, hψ_lim⟩ := (S.mem_domain_iff_tendsto φ₁).mp hmem1
  let ψ_ext : ℝ → ℝ := fun u ↦ if 0 < u then (ψ : ℝ → ℝ) u else 0
  have hψ_loc : LocallyIntegrable ψ_ext volume := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    have hsub : Ioo (x - 1) (x + 1) ⊆ Ioi 0 ∪ Iic 0 := fun s _ ↦
      (lt_or_ge 0 s).imp id fun h ↦ mem_Iic.mpr h
    have hpos : IntegrableOn ψ_ext (Ioi 0) :=
      IntegrableOn.congr_fun_ae (memLp_one_iff_integrable.mp (Lp.memLp ψ))
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by simp [ψ_ext, mem_Ioi.mp hu])
    have hneg : IntegrableOn ψ_ext (Iic 0) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic 0)).congr_fun
        (fun _ hu ↦ (ite_eq_right (not_lt.mpr (mem_Iic.mp hu))).symm) measurableSet_Iic
    exact (hpos.union hneg).mono_set hsub
  let G : ℝ → ℝ := fun a ↦ ∫ s in (0 : ℝ)..a, ψ_ext s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_iff.mpr
        ((hψ_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)) 0
  have hGa_eq : ∀ {a : ℝ}, 0 < a → G a = ∫ s in Ioc 0 a, (ψ : ℝ → ℝ) s := by
    intro a ha
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ha.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp only [ψ_ext, hu.1, ↓reduceIte]
  let q : ℝ → Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) :=
    fun t ↦ (1 / t) • (S.realOperator t φ₁ - φ₁)
  have h_int_tendsto : ∀ {x : ℝ}, 0 < x →
      Tendsto (fun t : ℝ ↦ ∫ s in Ioc 0 x, (q t : ℝ → ℝ) s) (𝓝[>] 0) (𝓝 (G x)) := by
    intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ t : ℝ, ‖(∫ s in Ioc 0 x, (q t : ℝ → ℝ) s) - G x‖ ≤ ‖q t - ψ‖ := by
      intro t
      rw [hGa_eq hx]
      have hsub_ae : ((q t - ψ : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioc 0 x)] fun s ↦ (q t : ℝ → ℝ) s - (ψ : ℝ → ℝ) s :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (Lp.coeFn_sub (q t) ψ)
      have hqt_int : IntegrableOn (q t : ℝ → ℝ) (Ioc 0 x) :=
        IntegrableOn.mono_set (memLp_one_iff_integrable.mp (Lp.memLp (q t))) Ioc_subset_Ioi_self
      have hψ_int : IntegrableOn (ψ : ℝ → ℝ) (Ioc 0 x) :=
        IntegrableOn.mono_set (memLp_one_iff_integrable.mp (Lp.memLp ψ)) Ioc_subset_Ioi_self
      have heq_sub : (∫ s in Ioc 0 x, (q t : ℝ → ℝ) s) - ∫ s in Ioc 0 x, (ψ : ℝ → ℝ) s =
          ∫ s in Ioc 0 x, ((q t - ψ : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℝ) s := by
        rw [integral_congr_ae hsub_ae, integral_sub hqt_int hψ_int]
      rw [heq_sub]
      calc ‖∫ s in Ioc 0 x, ((q t - ψ : Lp ℝ 1 _) : ℝ → ℝ) s‖
          ≤ ∫ s in Ioc 0 x, ‖((q t - ψ : Lp ℝ 1 _) : ℝ → ℝ) s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi (0 : ℝ), ‖((q t - ψ : Lp ℝ 1 _) : ℝ → ℝ) s‖ :=
            integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
              (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((memLp_one_iff_integrable.mp (Lp.memLp (q t - ψ))).norm)
        _ = ‖q t - ψ‖ := (L1.norm_eq_integral_norm (q t - ψ)).symm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim)
  have hshift_ae : ∀ {r : ℝ}, 0 ≤ r → ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      (S.realOperator r φ₀ : ℝ → ℝ) a = if r < a ∧ a ≤ r + 1 then (1 : ℝ) else 0 := by
    intro r hr
    have hclm := rightShiftHalfLineL1CLM_ae_eq hr φ₀
    have hf₀_ae := MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf₀_int)
    have hmap_eq : Measure.map (fun a : ℝ ↦ a - r) (volume.restrict (Ioi r)) =
        volume.restrict (Ioi 0) := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_sub_const r) hs,
        Measure.restrict_apply (hs.preimage (measurable_sub_const r)),
        Measure.restrict_apply hs]
      have hpre : ((fun a : ℝ ↦ a - r) ⁻¹' s) ∩ Ioi r = (fun a : ℝ ↦ a - r) ⁻¹' (s ∩ Ioi 0) := by
        ext a; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        exact ⟨fun ⟨has, har⟩ ↦ ⟨has, by linarith⟩, fun ⟨has, har⟩ ↦ ⟨has, by linarith⟩⟩
      rw [hpre]
      exact (measurePreserving_sub_right volume r).measure_preimage
        (hs.inter measurableSet_Ioi).nullMeasurableSet
    have hqmp : QuasiMeasurePreserving (fun a : ℝ ↦ a - r)
        (volume.restrict (Ioi r)) (volume.restrict (Ioi 0)) :=
      ⟨(measurable_sub_const r).aemeasurable, hmap_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
    have h_ae_oir : ∀ᵐ a ∂volume.restrict (Ioi r), (φ₀ : ℝ → ℝ) (a - r) = f₀ (a - r) :=
      hqmp.ae hf₀_ae
    have h_union : volume.restrict (Ioi (0 : ℝ)) =
        volume.restrict (Ioc 0 r) + volume.restrict (Ioi r) := by
      have hu := Measure.restrict_union (μ := volume)
        (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := r)) measurableSet_Ioi
      rw [Set.Ioc_union_Ioi_eq_Ioi hr] at hu
      exact hu
    have h_split : ∀ᵐ a ∂(volume.restrict (Ioc 0 r) + volume.restrict (Ioi r)),
        (S.realOperator r φ₀ : ℝ → ℝ) a = if r < a ∧ a ≤ r + 1 then (1 : ℝ) else 0 := by
      rw [ae_add_measure_iff]
      constructor
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hclm,
          ae_restrict_mem measurableSet_Ioc] with a ha1 ha2
        change (rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.realOperator r φ₀ :
          ℝ → ℝ) a = _
        rw [rightShiftHalfLineL1Semigroup_realOperator, ha1,
          ite_eq_right (not_lt.mpr ha2.2), ite_eq_right (fun h ↦ not_lt.mpr ha2.2 h.1)]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hr) hclm,
          h_ae_oir, ae_restrict_mem measurableSet_Ioi] with a ha1 ha2 ha3
        change (rightShiftHalfLineL1Semigroup.toStronglyContinuousSemigroup.realOperator r φ₀ :
          ℝ → ℝ) a = _
        rw [rightShiftHalfLineL1Semigroup_realOperator, ha1,
          ite_eq_left (mem_Ioi.mp ha3), ha2]
        dsimp only [f₀]
        simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; exact ⟨mem_Ioi.mp ha3, by linarith [h1.2]⟩
        · exfalso; apply h1; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · rfl
    rw [ae_iff, congrFun (congrArg DFunLike.coe h_union) _]
    exact ae_iff.mp h_split
  have hq_ae : ∀ {t : ℝ}, 0 < t → ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      (q t : ℝ → ℝ) a = (1 / t) *
        ((if 1 + t < a ∧ a ≤ 2 + t then (1 : ℝ) else 0) -
          (if 1 < a ∧ a ≤ 2 then (1 : ℝ) else 0)) := by
    intro t ht
    have h_op : S.realOperator t φ₁ = S.realOperator (t + 1) φ₀ :=
      (S.realOperator_add_apply t 1 ht.le zero_le_one φ₀).symm
    filter_upwards [Lp.coeFn_smul (1 / t) (S.realOperator t φ₁ - φ₁),
      Lp.coeFn_sub (S.realOperator t φ₁) φ₁,
      h_op ▸ hshift_ae (add_pos ht zero_lt_one).le,
      hshift_ae zero_le_one] with a hsm hsub h1t h1
    rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, h1t, h1]
    have heq1 : t + 1 < a ∧ a ≤ t + 1 + 1 ↔ 1 + t < a ∧ a ≤ 2 + t := by
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [heq1, one_add_one_eq_two]
  have hG_left : ∀ x ∈ Ioo (0 : ℝ) 1, G x = 0 := by
    intro x hx
    have h_ev : (fun t : ℝ ↦ ∫ s in Ioc 0 x, (q t : ℝ → ℝ) s) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hae : (q t : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hq_ae ht0),
          ae_restrict_mem measurableSet_Ioc] with s hs hsx
        rw [hs, ite_eq_right (fun h ↦ by linarith [hsx.2, hx.2, h.1, ht0]),
          ite_eq_right (fun h ↦ by linarith [hsx.2, hx.2, h.1]), sub_zero, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    exact tendsto_nhds_unique (h_int_tendsto hx.1) (tendsto_const_nhds.congr' h_ev.symm)
  have hG_right : ∀ x ∈ Ioo (1 : ℝ) 2, G x = -1 := by
    intro x hx
    have h_ev : (fun t : ℝ ↦ ∫ s in Ioc 0 x, (q t : ℝ → ℝ) s) =ᶠ[𝓝[>] 0] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx.1)))] with t ⟨ht0, htx⟩
      have hae : (q t : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)]
          fun s ↦ (1 / t) * (Set.indicator (Ioc (1 + t) x) (fun _ ↦ (1 : ℝ)) s -
            Set.indicator (Ioc 1 x) (fun _ ↦ (1 : ℝ)) s) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hq_ae ht0),
          ae_restrict_mem measurableSet_Ioc] with s hs hsx
        rw [hs]
        simp only [Set.indicator_apply, Set.mem_Ioc]
        congr 1; congr 1
        · by_cases ha : 1 + t < s
          · have h1 : s ≤ 2 + t := by linarith [hsx.2, hx.2, mem_Ioi.mp ht0]
            simp [ha, hsx.2, h1]
          · simp [ha]
        · by_cases ha : 1 < s
          · have h1 : s ≤ 2 := by linarith [hsx.2, hx.2]
            simp [ha, hsx.2, h1]
          · simp [ha]
      rw [integral_congr_ae hae, integral_const_mul]
      have hi1 : IntegrableOn (Set.indicator (Ioc (1 + t) x) (fun _ ↦ (1 : ℝ))) (Ioc 0 x) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
      have hi2 : IntegrableOn (Set.indicator (Ioc 1 x) (fun _ ↦ (1 : ℝ))) (Ioc 0 x) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
      rw [integral_sub hi1 hi2,
        setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by linarith [mem_Ioi.mp ht0])),
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le_one),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        Measure.real, Measure.real, Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [mem_Iio.mp htx]),
        ENNReal.toReal_ofReal (by linarith [hx.1])]
      have ht_ne : t ≠ 0 := (mem_Ioi.mp ht0).ne'
      field_simp [ht_ne]
      ring
    exact tendsto_nhds_unique (h_int_tendsto (lt_trans zero_lt_one hx.1))
      (tendsto_const_nhds.congr' h_ev.symm)
  let al : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2 : ℝ)
  let ar : ℕ → ℝ := fun n ↦ 1 + 1 / (n + 2 : ℝ)
  have hal_mem : ∀ n : ℕ, al n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hle : 1 / (n + 2 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by dsimp [al]; linarith, by dsimp [al]; linarith⟩
  have har_mem : ∀ n : ℕ, ar n ∈ Ioo (1 : ℝ) 2 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hle : 1 / (n + 2 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by dsimp [ar]; linarith, by dsimp [ar]; linarith⟩
  have hal_t : Tendsto al atTop (𝓝 1) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply]; push_cast; ring
    simpa [al] using tendsto_const_nhds.sub h_inv
  have har_t : Tendsto ar atTop (𝓝 1) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply]; push_cast; ring
    simpa [ar] using tendsto_const_nhds.add h_inv
  have hG1_0 : G 1 = 0 := tendsto_nhds_unique ((hG_cont.tendsto 1).comp hal_t)
    (tendsto_const_nhds.congr fun n ↦ (hG_left (al n) (hal_mem n)).symm)
  have hG1_1 : G 1 = -1 := tendsto_nhds_unique ((hG_cont.tendsto 1).comp har_t)
    (tendsto_const_nhds.congr fun n ↦ (hG_right (ar n) (har_mem n)).symm)
  linarith

end Semigroups.GevreyResolvent

end

