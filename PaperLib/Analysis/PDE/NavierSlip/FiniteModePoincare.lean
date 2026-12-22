module

public import PaperLib.Analysis.PDE.NavierSlip.HorizFourier
public import PaperLib.Analysis.PDE.NavierSlip.VerticalModes

import PaperLib.Analysis.PDE.NavierSlip.FiniteModeBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-Mode Divergence-Free Poincaré Approximation on Periodic Channel Slabs

Finite orthonormal family of smooth, horizontally $2\pi L$-periodic, divergence-free,
compactly supported velocity modes on $\mathbb{R} \times [-1, 1]$ enforcing an arbitrarily small
Poincaré constant $\eta > 0$ on their $L^2((0, 2\pi L) \times (-1, 1))$ orthogonal complement
among impermeable $C^1$ divergence-free periodic vector fields (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.exists_orthonormal_divFree_poincare_modes`: existence of a finite orthonormal
  family of smooth, horizontally periodic, divergence-free, vertically compactly supported modes
  achieving `cellL2NormSq L w ≤ η * ‖∇w‖_{L^2}^2` on its orthogonal complement.

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open NavierSlip

namespace PaperLib.NavierSlip

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def coord0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

private def coord1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

@[simp] private theorem coord0_apply (x : E2) : coord0 x = x 0 := rfl

@[simp] private theorem coord1_apply (x : E2) : coord1 x = x 1 := rfl

private theorem fderiv_coord_eq {U : Set E2} (hU : IsOpen U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 1 w U) (i : Fin 2) {x : E2} (hx : x ∈ U) (v : E2) :
    fderiv ℝ (fun z ↦ w z i) x v = (fderiv ℝ w x v) i := by
  have hdw := (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hfd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdw.hasFDerivAt
  exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hfd.fderiv

private theorem horizFourierCoeff_v1_eq_zero_of_bdry {L : ℝ} (hL : 0 < L)
    {w : E2 → E2} (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) (n : ℤ) :
    horizFourierCoeff L (fun x ↦ w x 1) n (-1) = 0 ∧
      horizFourierCoeff L (fun x ↦ w x 1) n 1 = 0 := by
  simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    Complex.real_smul, smul_eq_mul]
  constructor
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
        (fun x₁ _ ↦ by simp [(hw_bdry x₁).2]),
      intervalIntegral.integral_zero, mul_zero]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ))
        (fun x₁ _ ↦ by simp [(hw_bdry x₁).1]),
      intervalIntegral.integral_zero, mul_zero]

/-! ### Main Poincaré estimate via Parseval decomposition -/

private def aTerm (L : ℝ) (w : E2 → E2) (n : ℤ) : ℝ :=
  (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) n y‖ ^ 2) +
    (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 1) n y‖ ^ 2)

private def bTerm (L : ℝ) (w : E2 → E2) (n : ℤ) : ℝ :=
  horizFreq L n ^ 2 * (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) n y‖ ^ 2) +
    (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ (fderiv ℝ w x e₁) 0) n y‖ ^ 2) +
    horizFreq L n ^ 2 * (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 1) n y‖ ^ 2) +
    (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ (fderiv ℝ w x e₁) 1) n y‖ ^ 2)

private theorem aTerm_nonneg (L : ℝ) (w : E2 → E2) (n : ℤ) : 0 ≤ aTerm L w n :=
  add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)

private theorem bTerm_nonneg (L : ℝ) (w : E2 → E2) (n : ℤ) : 0 ≤ bTerm L w n := by
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
  · exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  · exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
  · exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

private theorem aTerm_neg (L : ℝ) (w : E2 → E2) (n : ℤ) : aTerm L w (-n) = aTerm L w n := by
  simp only [aTerm, horizFourierCoeff_neg_index, norm_star]

private theorem bTerm_neg (L : ℝ) (w : E2 → E2) (n : ℤ) : bTerm L w (-n) = bTerm L w n := by
  simp only [bTerm, horizFreq_apply, Int.cast_neg, neg_div, neg_sq,
    horizFourierCoeff_neg_index, norm_star]

private theorem horizFourierCoeff_congr_on_strip {L : ℝ} (hL : 0 < L) {f g : E2 → ℝ}
    (hfg : ∀ x ∈ closedChannelStrip, f x = g x) (n : ℤ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    horizFourierCoeff L f n y = horizFourierCoeff L g n y := by
  simp only [horizFourierCoeff_apply_pos hL, AddCircle.fourierCoeffOn_eq_integral]
  congr 2; ext x₁
  rw [hfg (pt2 x₁ y) (mem_closedChannelStrip_iff.2 (by simpa using hy))]

private theorem parseval_aTerm_bTerm {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_per : IsHorizPeriodic L w) :
    Summable (aTerm L w) ∧ Summable (bTerm L w) ∧
    cellL2NormSq L w = (2 * Real.pi * L) * ∑' n : ℤ, aTerm L w n ∧
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ l : Fin 2,
        ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2) =
      (2 * Real.pi * L) * ∑' n : ℤ, bTerm L w n := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  let d00 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₀) 0
  let d01 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₁) 0
  let d10 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₀) 1
  let d11 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₁) 1
  have hw_cont : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hfd_cont : ContinuousOn (fderiv ℝ w) closedChannelStrip :=
    (hw.continuousOn_fderiv_of_isOpen hU le_rfl).mono hstrip
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hw₁_cont : ContinuousOn w₁ closedChannelStrip := coord1.continuous.comp_continuousOn hw_cont
  have hd00_cont : ContinuousOn d00 closedChannelStrip :=
    coord0.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  have hd01_cont : ContinuousOn d01 closedChannelStrip :=
    coord0.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  have hd10_cont : ContinuousOn d10 closedChannelStrip :=
    coord1.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  have hd11_cont : ContinuousOn d11 closedChannelStrip :=
    coord1.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  obtain ⟨hs0, hp0⟩ := parseval_periodicCell hL hw₀_cont
  obtain ⟨hs1, hp1⟩ := parseval_periodicCell hL hw₁_cont
  obtain ⟨hs00, hp00⟩ := parseval_periodicCell hL hd00_cont
  obtain ⟨hs01, hp01⟩ := parseval_periodicCell hL hd01_cont
  obtain ⟨hs10, hp10⟩ := parseval_periodicCell hL hd10_cont
  obtain ⟨hs11, hp11⟩ := parseval_periodicCell hL hd11_cont
  have hw₀_cd : ContDiffOn ℝ 1 w₀ U := coord0.contDiff.comp_contDiffOn hw
  have hw₁_cd : ContDiffOn ℝ 1 w₁ U := coord1.contDiff.comp_contDiffOn hw
  have hw₀_per : IsHorizPeriodic L w₀ := isHorizPeriodic_iff.2 fun x₁ x₂ ↦
    congrArg (fun z : E2 ↦ z 0) (isHorizPeriodic_iff.1 hw_per x₁ x₂)
  have hw₁_per : IsHorizPeriodic L w₁ := isHorizPeriodic_iff.2 fun x₁ x₂ ↦
    congrArg (fun z : E2 ↦ z 1) (isHorizPeriodic_iff.1 hw_per x₁ x₂)
  have hnorm00 : ∀ n : ℤ, (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d00 n y‖ ^ 2) =
      horizFreq L n ^ 2 * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ n y‖ ^ 2 := fun n ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    rw [horizFourierCoeff_congr_on_strip hL
        (fun x hx ↦ (fderiv_coord_eq hU hw 0 (hstrip hx) e₀).symm) n hy,
      horizFourierCoeff_horizDeriv hL hU hstrip hw₀_cd hw₀_per n hy,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hnorm10 : ∀ n : ℤ, (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d10 n y‖ ^ 2) =
      horizFreq L n ^ 2 * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₁ n y‖ ^ 2 := fun n ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    rw [horizFourierCoeff_congr_on_strip hL
        (fun x hx ↦ (fderiv_coord_eq hU hw 1 (hstrip hx) e₀).symm) n hy,
      horizFourierCoeff_horizDeriv hL hU hstrip hw₁_cd hw₁_per n hy,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have ha_sum : Summable (aTerm L w) := hs0.add hs1
  have hb00 : Summable (fun n : ℤ ↦ horizFreq L n ^ 2 *
      ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ n y‖ ^ 2) :=
    hs00.congr fun n ↦ hnorm00 n
  have hb10 : Summable (fun n : ℤ ↦ horizFreq L n ^ 2 *
      ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₁ n y‖ ^ 2) :=
    hs10.congr fun n ↦ hnorm10 n
  have hb_sum : Summable (bTerm L w) := ((hb00.add hs01).add hb10).add hs11
  refine ⟨ha_sum, hb_sum, ?_, ?_⟩
  · have hi0 := intervalIntegrable_iterated_of_continuousOn hL.le (hw₀_cont.pow 2)
    have hi1 := intervalIntegrable_iterated_of_continuousOn hL.le (hw₁_cont.pow 2)
    dsimp only [Pi.pow_apply] at hi0 hi1
    have hsplit : cellL2NormSq L w =
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, w₀ (pt2 x₁ x₂) ^ 2) +
          (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, w₁ (pt2 x₁ x₂) ^ 2) := by
      rw [cellL2NormSq_apply, ← intervalIntegral.integral_add hi0.2 hi1.2]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [← intervalIntegral.integral_add (hi0.1 x₁ hx₁) (hi1.1 x₁ hx₁)]
      refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w₀, w₁, Real.norm_eq_abs, sq_abs]
    rw [hsplit, hp0, hp1, ← mul_add, ← hs0.tsum_add hs1]
    rfl
  · have hi00 := intervalIntegrable_iterated_of_continuousOn hL.le (hd00_cont.pow 2)
    have hi01 := intervalIntegrable_iterated_of_continuousOn hL.le (hd01_cont.pow 2)
    have hi10 := intervalIntegrable_iterated_of_continuousOn hL.le (hd10_cont.pow 2)
    have hi11 := intervalIntegrable_iterated_of_continuousOn hL.le (hd11_cont.pow 2)
    dsimp only [Pi.pow_apply] at hi00 hi01 hi10 hi11
    have hsplit : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ l : Fin 2,
          ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2) =
        ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, d00 (pt2 x₁ x₂) ^ 2) +
         (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, d01 (pt2 x₁ x₂) ^ 2)) +
        ((∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, d10 (pt2 x₁ x₂) ^ 2) +
         (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, d11 (pt2 x₁ x₂) ^ 2)) := by
      rw [← intervalIntegral.integral_add hi00.2 hi01.2,
        ← intervalIntegral.integral_add hi10.2 hi11.2,
        ← intervalIntegral.integral_add (hi00.2.add hi01.2) (hi10.2.add hi11.2)]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [← intervalIntegral.integral_add (hi00.1 x₁ hx₁) (hi01.1 x₁ hx₁),
        ← intervalIntegral.integral_add (hi10.1 x₁ hx₁) (hi11.1 x₁ hx₁),
        ← intervalIntegral.integral_add ((hi00.1 x₁ hx₁).add (hi01.1 x₁ hx₁))
          ((hi10.1 x₁ hx₁).add (hi11.1 x₁ hx₁))]
      refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
      simp only [Fin.sum_univ_two, d00, d01, d10, d11, e₀, e₁]
    rw [hsplit, hp00, hp01, hp10, hp11]
    simp_rw [hnorm00, hnorm10]
    rw [← mul_add, ← mul_add, ← mul_add, ← hb00.tsum_add hs01, ← hb10.tsum_add hs11,
      ← (hb00.add hs01).tsum_add (hb10.add hs11)]
    refine congrArg ((2 * Real.pi * L) * ·) (tsum_congr fun n ↦ ?_)
    dsimp [bTerm, d01, d11, w₀, w₁]
    ring

private theorem aTerm_zero_le {L η : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (M₀ : ℕ) (hM₀ : (2 / (((M₀ : ℝ) + 1) * Real.pi)) ^ 2 ≤ η / 4)
    {δ C_cut : ℝ}
    (hv1_zero_mode : ∀ y ∈ Icc (-1 : ℝ) 1, horizFourierCoeff L (fun x ↦ w x 1) 0 y = 0)
    (h0_bound : ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) 0‖ ^ 2 ≤
      4 * δ * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2)
    (hm_bound : ∀ m : Fin M₀,
      ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) 0) (m.val + 1)‖ ^ 2 ≤
        4 * δ * (C_cut + 1) ^ 2 *
          ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 0) 0 y‖ ^ 2) :
    aTerm L w 0 ≤ (2 + 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2) * δ * aTerm L w 0 +
      (η / 4) * bTerm L w 0 := by
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let d01 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₁) 0
  have hw_cont : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hd01_cont : ContinuousOn d01 closedChannelStrip :=
    coord0.continuous.comp_continuousOn (((hw.continuousOn_fderiv_of_isOpen hU le_rfl).mono
      hstrip).clm_apply continuousOn_const)
  have hw₀_cd : ContDiffOn ℝ 1 w₀ U := coord0.contDiff.comp_contDiffOn hw
  have hderiv : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (horizFourierCoeff L w₀ 0) (horizFourierCoeff L d01 0 y) y := fun y hy ↦ by
    rw [← horizFourierCoeff_congr_on_strip hL
      (fun x hx ↦ fderiv_coord_eq hU hw 0 (hstrip hx) e₁) 0 hy]
    exact hasDerivAt_horizFourierCoeff hL hU hstrip hw₀_cd 0 hy
  obtain ⟨hsum_cos, hpars⟩ := parseval_vertCos (continuousOn_horizFourierCoeff hL hw₀_cont 0)
  have htail := (vertCos_tail_le (continuousOn_horizFourierCoeff hL hd01_cont 0) hderiv M₀).trans
    (mul_le_mul_of_nonneg_right hM₀ (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      sq_nonneg _))
  have hsplit := (hsum_cos.sum_add_tsum_nat_add M₀).symm
  rw [← Fin.sum_univ_eq_sum_range] at hsplit
  have hshift : (∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (k + M₀ + 1)‖ ^ 2) =
      ∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (M₀ + k + 1)‖ ^ 2 :=
    tsum_congr fun k ↦ by rw [add_comm k M₀]
  have hm_sum : (∑ m : Fin M₀, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (m.val + 1)‖ ^ 2) ≤
      4 * (M₀ : ℝ) * (C_cut + 1) ^ 2 * δ *
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2 := by
    calc (∑ m : Fin M₀, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (m.val + 1)‖ ^ 2)
        ≤ ∑ _m : Fin M₀, 4 * δ * (C_cut + 1) ^ 2 *
            ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hm_bound m
      _ = 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2 * δ *
            ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hv1_zero : ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 1) 0 y‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy
      simp [hv1_zero_mode y hy]]
    exact intervalIntegral.integral_zero
  have hb_ge : ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d01 0 y‖ ^ 2 ≤ bTerm L w 0 := by
    have hnn1 : 0 ≤ horizFreq L 0 ^ 2 * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ horizFreq L 0 ^ 2 *
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ w x 1) 0 y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have hnn3 : 0 ≤
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ (fderiv ℝ w x e₁) 1) 0 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    dsimp [bTerm, d01, w₀] at *; linarith
  have ha_eq : aTerm L w 0 = ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2 := by
    dsimp [aTerm, w₀]; rw [hv1_zero, add_zero]
  have hη4 : 0 ≤ η / 4 := (sq_nonneg _).trans hM₀
  calc aTerm L w 0
      = (1 / 2 : ℝ) * ‖vertCosCoeff (horizFourierCoeff L w₀ 0) 0‖ ^ 2 +
          ((∑ m : Fin M₀, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (m.val + 1)‖ ^ 2) +
            ∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ 0) (k + M₀ + 1)‖ ^ 2) := by
          rw [ha_eq, hpars, hsplit, hshift]
    _ ≤ (1 / 2 : ℝ) * (4 * δ * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2) +
          (4 * (M₀ : ℝ) * (C_cut + 1) ^ 2 * δ *
            (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ 0 y‖ ^ 2) +
            (η / 4) * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d01 0 y‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h0_bound (by norm_num)) (add_le_add hm_sum htail)
    _ ≤ (2 + 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2) * δ * aTerm L w 0 + (η / 4) * bTerm L w 0 := by
          rw [ha_eq]
          nlinarith [hb_ge, hη4]

private theorem aTerm_pos_le {L η : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    (hw_bdry : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0)
    (N M₀ : ℕ) (hM₀ : (2 / (((M₀ : ℝ) + 1) * Real.pi)) ^ 2 ≤ η / 4)
    {δ C_cut : ℝ} (hδ_nn : 0 ≤ δ) (n : Fin N)
    (hv0_zero : vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) ((n.val : ℤ) + 1)) 0 = 0)
    (hm_bound : ∀ m : Fin M₀,
      ‖vertCosCoeff (horizFourierCoeff L (fun x ↦ w x 0) ((n.val : ℤ) + 1)) (m.val + 1)‖ ^ 2 +
        ‖vertSinCoeff (horizFourierCoeff L (fun x ↦ w x 1) ((n.val : ℤ) + 1)) m.val‖ ^ 2 ≤
        8 * δ * ((C_cut + 1) ^ 2 * (((m.val : ℝ) + 1) * Real.pi / 2) ^ 2 +
          horizFreq L ((n.val : ℤ) + 1) ^ 2) *
          ((∫ y in (-1 : ℝ)..1,
              ‖horizFourierCoeff L (fun x ↦ w x 0) ((n.val : ℤ) + 1) y‖ ^ 2) +
            ∫ y in (-1 : ℝ)..1,
              ‖horizFourierCoeff L (fun x ↦ w x 1) ((n.val : ℤ) + 1) y‖ ^ 2)) :
    aTerm L w ((n.val : ℤ) + 1) ≤
      8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * ((M₀ : ℝ) * Real.pi / 2) ^ 2 + ((N : ℝ) / L) ^ 2) * δ *
        aTerm L w ((n.val : ℤ) + 1) + (η / 4) * bTerm L w ((n.val : ℤ) + 1) := by
  let nZ : ℤ := (n.val : ℤ) + 1
  let α_max : ℝ := (M₀ : ℝ) * Real.pi / 2
  let k_max : ℝ := (N : ℝ) / L
  let w₀ : E2 → ℝ := fun x ↦ w x 0
  let w₁ : E2 → ℝ := fun x ↦ w x 1
  let d01 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₁) 0
  let d11 : E2 → ℝ := fun x ↦ (fderiv ℝ w x e₁) 1
  have hw_cont : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hw₀_cont : ContinuousOn w₀ closedChannelStrip := coord0.continuous.comp_continuousOn hw_cont
  have hw₁_cont : ContinuousOn w₁ closedChannelStrip := coord1.continuous.comp_continuousOn hw_cont
  have hfd_cont : ContinuousOn (fderiv ℝ w) closedChannelStrip :=
    (hw.continuousOn_fderiv_of_isOpen hU le_rfl).mono hstrip
  have hd01_cont : ContinuousOn d01 closedChannelStrip :=
    coord0.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  have hd11_cont : ContinuousOn d11 closedChannelStrip :=
    coord1.continuous.comp_continuousOn (hfd_cont.clm_apply continuousOn_const)
  have hw₀_cd : ContDiffOn ℝ 1 w₀ U := coord0.contDiff.comp_contDiffOn hw
  have hw₁_cd : ContDiffOn ℝ 1 w₁ U := coord1.contDiff.comp_contDiffOn hw
  have hderiv0 : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (horizFourierCoeff L w₀ nZ) (horizFourierCoeff L d01 nZ y) y := fun y hy ↦ by
    rw [← horizFourierCoeff_congr_on_strip hL
      (fun x hx ↦ fderiv_coord_eq hU hw 0 (hstrip hx) e₁) nZ hy]
    exact hasDerivAt_horizFourierCoeff hL hU hstrip hw₀_cd nZ hy
  have hderiv1 : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (horizFourierCoeff L w₁ nZ) (horizFourierCoeff L d11 nZ y) y := fun y hy ↦ by
    rw [← horizFourierCoeff_congr_on_strip hL
      (fun x hx ↦ fderiv_coord_eq hU hw 1 (hstrip hx) e₁) nZ hy]
    exact hasDerivAt_horizFourierCoeff hL hU hstrip hw₁_cd nZ hy
  obtain ⟨hsum_cos, hpars_cos⟩ := parseval_vertCos (continuousOn_horizFourierCoeff hL hw₀_cont nZ)
  obtain ⟨hsum_sin, hpars_sin⟩ := parseval_vertSin (continuousOn_horizFourierCoeff hL hw₁_cont nZ)
  have htail0 := (vertCos_tail_le (continuousOn_horizFourierCoeff hL hd01_cont nZ) hderiv0 M₀).trans
    (mul_le_mul_of_nonneg_right hM₀ (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      sq_nonneg _))
  have hbdry1 := horizFourierCoeff_v1_eq_zero_of_bdry hL hw_bdry nZ
  have htail1 := (vertSin_tail_le (continuousOn_horizFourierCoeff hL hd11_cont nZ) hderiv1
    hbdry1.1 hbdry1.2 M₀).trans (mul_le_mul_of_nonneg_right hM₀
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
  have hsplit0 := (hsum_cos.sum_add_tsum_nat_add M₀).symm
  rw [← Fin.sum_univ_eq_sum_range] at hsplit0
  have hshift0 : (∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (k + M₀ + 1)‖ ^ 2) =
      ∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (M₀ + k + 1)‖ ^ 2 :=
    tsum_congr fun k ↦ by rw [add_comm k M₀]
  have hsplit1 := (hsum_sin.sum_add_tsum_nat_add M₀).symm
  rw [← Fin.sum_univ_eq_sum_range] at hsplit1
  have hshift1 : (∑' k : ℕ, ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) (k + M₀)‖ ^ 2) =
      ∑' k : ℕ, ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) (M₀ + k)‖ ^ 2 :=
    tsum_congr fun k ↦ by rw [add_comm k M₀]
  have hm_sum : (∑ m : Fin M₀, (‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1)‖ ^ 2 +
        ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val‖ ^ 2)) ≤
      8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) * δ * aTerm L w nZ := by
    calc (∑ m : Fin M₀, (‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1)‖ ^ 2 +
            ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val‖ ^ 2))
        ≤ ∑ _m : Fin M₀, 8 * δ * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) * aTerm L w nZ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm_bd := hm_bound m
          have hα_le : ((m.val : ℝ) + 1) * Real.pi / 2 ≤ α_max := by
            have hmle : (m.val : ℝ) + 1 ≤ M₀ := by exact_mod_cast Nat.succ_le_of_lt m.isLt
            dsimp [α_max]; nlinarith [Real.pi_pos]
          have hk_le : horizFreq L nZ ≤ k_max := by
            have hnle : (n.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt n.isLt
            dsimp [k_max, nZ]; rw [horizFreq_apply]; push_cast
            exact div_le_div_of_nonneg_right hnle hL.le
          have hα_nn : 0 ≤ ((m.val : ℝ) + 1) * Real.pi / 2 := by positivity
          have hk_nn : 0 ≤ horizFreq L nZ := by dsimp [nZ]; rw [horizFreq_apply]; positivity
          have hcoef : (C_cut + 1) ^ 2 * (((m.val : ℝ) + 1) * Real.pi / 2) ^ 2 +
              horizFreq L nZ ^ 2 ≤ (C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_nn hα_le 2) (sq_nonneg _))
              (pow_le_pow_left₀ hk_nn hk_le 2)
          exact hm_bd.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef (by positivity)) (aTerm_nonneg L w nZ))
      _ = 8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) * δ * aTerm L w nZ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have ha_eq : aTerm L w nZ =
      (∑ m : Fin M₀, (‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (m.val + 1)‖ ^ 2 +
        ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) m.val‖ ^ 2)) +
      ((∑' k : ℕ, ‖vertCosCoeff (horizFourierCoeff L w₀ nZ) (k + M₀ + 1)‖ ^ 2) +
        (∑' k : ℕ, ‖vertSinCoeff (horizFourierCoeff L w₁ nZ) (k + M₀)‖ ^ 2)) := by
    dsimp [aTerm, w₀, w₁]
    rw [hpars_cos, hv0_zero, norm_zero, zero_pow (by norm_num), mul_zero, zero_add,
      hpars_sin, hsplit0, hsplit1, hshift0, hshift1, Finset.sum_add_distrib]
    ring
  have hb_ge : (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d01 nZ y‖ ^ 2) +
      ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d11 nZ y‖ ^ 2 ≤ bTerm L w nZ := by
    have hnn1 : 0 ≤ horizFreq L nZ ^ 2 *
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₀ nZ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ horizFreq L nZ ^ 2 *
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L w₁ nZ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    dsimp [bTerm, d01, d11, w₀, w₁] at *; linarith
  have hη4 : 0 ≤ η / 4 := (sq_nonneg _).trans hM₀
  calc aTerm L w nZ
      ≤ 8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) * δ * aTerm L w nZ +
          ((η / 4) * (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d01 nZ y‖ ^ 2) +
            (η / 4) * ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L d11 nZ y‖ ^ 2) := by
          conv_lhs => rw [ha_eq]
          exact add_le_add hm_sum (add_le_add htail0 htail1)
    _ ≤ 8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) * δ * aTerm L w nZ +
          (η / 4) * bTerm L w nZ := by nlinarith [hb_ge, hη4]

private theorem tsum_int_split_Icc (f : ℤ → ℝ) (hf : Summable f) (N : ℕ) :
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    Summable (fun n ↦ if n ∈ S then 0 else f n) ∧
      ∑' n : ℤ, f n = (∑ n ∈ S, f n) + ∑' n : ℤ, if n ∈ S then 0 else f n := by
  intro S
  let fIn : ℤ → ℝ := fun n ↦ if n ∈ S then f n else 0
  have hsIn : Summable fIn :=
    summable_of_ne_finset_zero fun n hn ↦ ite_eq_right_iff.2 fun h ↦ absurd h hn
  have htsIn : ∑' n : ℤ, fIn n = ∑ n ∈ S, f n :=
    (tsum_eq_sum fun n hn ↦ ite_eq_right_iff.2 fun h ↦ absurd h hn).trans
      (Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.2 fun h ↦ absurd hn h)
  have hsub : f - fIn = fun n ↦ if n ∈ S then 0 else f n := by
    ext n; by_cases h : n ∈ S <;> simp [fIn, h]
  have hsOut : Summable (fun n ↦ if n ∈ S then 0 else f n) := hsub ▸ hf.sub hsIn
  refine ⟨hsOut, ?_⟩
  have hsum_eq : f = fun n ↦ fIn n + (if n ∈ S then 0 else f n) := by
    ext n; by_cases h : n ∈ S <;> simp [fIn, h]
  conv_lhs => rw [hsum_eq]
  rw [hsIn.tsum_add hsOut, htsIn]

/-- Existence of a finite $L^2((0, 2\pi L) \times (-1, 1))$-orthonormal family of smooth,
horizontally $2\pi L$-periodic, divergence-free, vertically compactly supported velocity modes
forcing a Poincaré inequality with arbitrarily small constant $\eta > 0$ on their orthogonal
complement among impermeable $C^1$ divergence-free periodic fields. -/
theorem exists_orthonormal_divFree_poincare_modes {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ (M : ℕ) (φ : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (δ_supp : ℝ), 0 < δ_supp ∧ δ_supp < 1 ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) ∧
      (∀ j, IsHorizPeriodic L (φ j)) ∧
      (∀ j, IsClassicalDivergenceFreeOn Set.univ (φ j)) ∧
      (∀ j x₁ y, 1 - δ_supp ≤ |y| → φ j (pt2 x₁ y) = 0) ∧
      (∀ j k, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪φ j (pt2 x₁ x₂), φ k (pt2 x₁ x₂)⟫_ℝ = if j = k then 1 else 0) ∧
      (∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsOpen U → closedChannelStrip ⊆ U →
        ContDiffOn ℝ 1 w U →
        IsHorizPeriodic L w →
        IsClassicalDivergenceFreeOn channelStrip w →
        (∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) →
        (∀ j : Fin M, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ = 0) →
        cellL2NormSq L w ≤
          η * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
            ∑ i : Fin 2, ∑ l : Fin 2,
              ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2) := by
  obtain ⟨C_cut, hC_cut_pos, hC_cut_bd⟩ := exists_bound_deriv_vertCutoff
  let N : ℕ := Nat.ceil (L * Real.sqrt (4 / η)) + 1
  let M₀ : ℕ := Nat.ceil (2 / (Real.pi * Real.sqrt (η / 4))) + 1
  have hN_bound : 4 / η ≤ (((N : ℝ) + 1) / L) ^ 2 := by
    have h1 : L * Real.sqrt (4 / η) ≤ (N : ℝ) + 1 := by
      have hc := Nat.le_ceil (L * Real.sqrt (4 / η))
      have hn : (Nat.ceil (L * Real.sqrt (4 / η)) : ℝ) ≤ N := by
        exact_mod_cast Nat.le_succ _
      linarith
    have h2 : Real.sqrt (4 / η) ≤ ((N : ℝ) + 1) / L := (le_div_iff₀ hL).2 (by linarith)
    calc 4 / η = (Real.sqrt (4 / η)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (((N : ℝ) + 1) / L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hM₀_bound : (2 / (((M₀ : ℝ) + 1) * Real.pi)) ^ 2 ≤ η / 4 := by
    have hsq_pos : 0 < Real.sqrt (η / 4) := Real.sqrt_pos.2 (by positivity)
    have h1 : 2 / (Real.pi * Real.sqrt (η / 4)) ≤ (M₀ : ℝ) + 1 := by
      have hc := Nat.le_ceil (2 / (Real.pi * Real.sqrt (η / 4)))
      have hn : (Nat.ceil (2 / (Real.pi * Real.sqrt (η / 4))) : ℝ) ≤ M₀ := by
        exact_mod_cast Nat.le_succ _
      linarith
    have h2 : 2 ≤ ((M₀ : ℝ) + 1) * Real.pi * Real.sqrt (η / 4) := by
      have hmul := (div_le_iff₀ (by positivity : 0 < Real.pi * Real.sqrt (η / 4))).1 h1
      linarith
    have h3 : 2 / (((M₀ : ℝ) + 1) * Real.pi) ≤ Real.sqrt (η / 4) :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    calc (2 / (((M₀ : ℝ) + 1) * Real.pi)) ^ 2
        ≤ (Real.sqrt (η / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = η / 4 := Real.sq_sqrt (by positivity)
  let α_max : ℝ := (M₀ : ℝ) * Real.pi / 2
  let k_max : ℝ := (N : ℝ) / L
  let C_low : ℝ := max (2 + 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2)
    (8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2))
  have hC_low_ge : 2 ≤ C_low :=
    (by positivity : (0 : ℝ) ≤ 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2) |> fun h ↦
      (by linarith : (2 : ℝ) ≤ 2 + 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2).trans (le_max_left _ _)
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (2 * C_low))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨hδ_pos, hδ_lt⟩
  have hC_low_mul : C_low * δ ≤ 1 / 2 := by
    calc C_low * δ ≤ C_low * (1 / (2 * C_low)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = 1 / 2 := by field_simp [(by linarith : C_low ≠ 0)]
  have hC_cut : ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ := fun y ↦ hC_cut_bd δ hδ_mem y
  obtain ⟨M, φ, hφ_cd, hφ_per, hφ_div, hφ_supp, hφ_orth, hφ_bounds⟩ :=
    exists_orthonormal_divFree_mode_bounds hL N M₀ hδ_mem hC_cut_pos hC_cut
  refine ⟨M, φ, δ / 4, by positivity, by linarith, hφ_cd, hφ_per, hφ_div, hφ_supp, hφ_orth, ?_⟩
  intro U w hU hstrip hw hw_per hdiv hw_bdry hw_orth
  obtain ⟨hv1_zero_mode, hv0_zero, h0_bd, hm0_bd, hnm_bd⟩ :=
    hφ_bounds hU hstrip hw hw_per hdiv hw_bdry hw_orth
  obtain ⟨ha_sum, hb_sum, hcell_eq, hgrad_eq⟩ := parseval_aTerm_bTerm hL hU hstrip hw hw_per
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hlow : ∀ n ∈ S, aTerm L w n ≤ C_low * δ * aTerm L w n + (η / 4) * bTerm L w n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have hpos_lt : Int.natAbs n - 1 < N := by omega
      let n' : Fin N := ⟨Int.natAbs n - 1, hpos_lt⟩
      have hn_eq : -n = (n'.val : ℤ) + 1 := by dsimp [n']; omega
      have hbd := aTerm_pos_le hL hU hstrip hw hw_bdry N M₀ hM₀_bound hδ_pos.le n'
        (hv0_zero (by omega)) (hnm_bd n')
      rw [← hn_eq, aTerm_neg, bTerm_neg] at hbd
      have hC_le : 8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) ≤ C_low :=
        le_max_right _ _
      exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le hδ_pos.le) (aTerm_nonneg L w n)) le_rfl)
    · have hbd := aTerm_zero_le hL hU hstrip hw M₀ hM₀_bound hv1_zero_mode h0_bd hm0_bd
      have hC_le : 2 + 4 * (M₀ : ℝ) * (C_cut + 1) ^ 2 ≤ C_low := le_max_left _ _
      exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le hδ_pos.le) (aTerm_nonneg L w 0)) le_rfl)
    · have hpos_lt : Int.natAbs n - 1 < N := by omega
      let n' : Fin N := ⟨Int.natAbs n - 1, hpos_lt⟩
      have hn_eq : n = (n'.val : ℤ) + 1 := by dsimp [n']; omega
      have hbd := aTerm_pos_le hL hU hstrip hw hw_bdry N M₀ hM₀_bound hδ_pos.le n'
        (hv0_zero (by omega)) (hnm_bd n')
      rw [← hn_eq] at hbd
      have hC_le : 8 * (M₀ : ℝ) * ((C_cut + 1) ^ 2 * α_max ^ 2 + k_max ^ 2) ≤ C_low :=
        le_max_right _ _
      exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le hδ_pos.le) (aTerm_nonneg L w n)) le_rfl)
  have hlow_sum : ∑ n ∈ S, aTerm L w n ≤
      C_low * δ * (∑ n ∈ S, aTerm L w n) + (η / 4) * (∑ n ∈ S, bTerm L w n) := by
    calc ∑ n ∈ S, aTerm L w n
        ≤ ∑ n ∈ S, (C_low * δ * aTerm L w n + (η / 4) * bTerm L w n) :=
          Finset.sum_le_sum fun n hn ↦ hlow n hn
      _ = C_low * δ * (∑ n ∈ S, aTerm L w n) + (η / 4) * (∑ n ∈ S, bTerm L w n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhigh : ∀ n : ℤ,
      (if n ∈ S then 0 else aTerm L w n) ≤ (η / 4) * (if n ∈ S then 0 else bTerm L w n) := by
    intro n
    by_cases hn : n ∈ S
    · simp [hn]
    · simp only [hn, ite_false]
      have hnot : ¬ (-(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)) := by simpa [S] using hn
      have habs_int : (N : ℤ) + 1 ≤ |n| := by
        rcases le_or_gt 0 n with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have habs_real : ((N : ℝ) + 1) ≤ |(n : ℝ)| := by exact_mod_cast habs_int
      have hfreq : ((N : ℝ) + 1) / L ≤ |horizFreq L n| := by
        rw [horizFreq_apply, abs_div, abs_of_pos hL]
        exact div_le_div_of_nonneg_right habs_real hL.le
      have hfreq_sq : 4 / η ≤ horizFreq L n ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) / L) hfreq 2
        rw [sq_abs] at hsq
        exact hN_bound.trans hsq
      have ha_le : aTerm L w n ≤ (η / 4) * (horizFreq L n ^ 2 * aTerm L w n) := by
        have h1 : 1 ≤ (η / 4) * horizFreq L n ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hfreq_sq (by positivity : 0 ≤ η / 4)
          rwa [show (η / 4) * (4 / η) = 1 by field_simp [hη.ne']] at hmul
        calc aTerm L w n = 1 * aTerm L w n := (one_mul _).symm
          _ ≤ ((η / 4) * horizFreq L n ^ 2) * aTerm L w n :=
              mul_le_mul_of_nonneg_right h1 (aTerm_nonneg L w n)
          _ = (η / 4) * (horizFreq L n ^ 2 * aTerm L w n) := by ring
      have hfa_le : horizFreq L n ^ 2 * aTerm L w n ≤ bTerm L w n := by
        have hd1 : 0 ≤
            ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ (fderiv ℝ w x e₁) 0) n y‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hd2 : 0 ≤
            ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (fun x ↦ (fderiv ℝ w x e₁) 1) n y‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        dsimp [aTerm, bTerm] at *; linarith
      exact ha_le.trans (mul_le_mul_of_nonneg_left hfa_le (by positivity))
  obtain ⟨ha_out_sum, ha_split⟩ := tsum_int_split_Icc (aTerm L w) ha_sum N
  obtain ⟨hb_out_sum, hb_split⟩ := tsum_int_split_Icc (bTerm L w) hb_sum N
  have hhigh_sum : (∑' n : ℤ, if n ∈ S then 0 else aTerm L w n) ≤
      (η / 4) * ∑' n : ℤ, if n ∈ S then 0 else bTerm L w n := by
    rw [← tsum_mul_left]
    exact ha_out_sum.tsum_le_tsum hhigh (hb_out_sum.mul_left (η / 4))
  have ha_S_le : ∑ n ∈ S, aTerm L w n ≤ ∑' n : ℤ, aTerm L w n :=
    ha_sum.sum_le_tsum S fun n _ ↦ aTerm_nonneg L w n
  have htot_a : ∑' n : ℤ, aTerm L w n ≤
      C_low * δ * (∑' n : ℤ, aTerm L w n) + (η / 4) * (∑' n : ℤ, bTerm L w n) := by
    conv_lhs => rw [ha_split]
    rw [hb_split, mul_add]
    have hlow_S' : C_low * δ * (∑ n ∈ S, aTerm L w n) ≤ C_low * δ * ∑' n : ℤ, aTerm L w n :=
      mul_le_mul_of_nonneg_left ha_S_le (mul_nonneg (by linarith) hδ_pos.le)
    dsimp only [S] at hlow_sum hhigh_sum hlow_S'
    linarith [hlow_sum, hhigh_sum, hlow_S']
  have hhalf_a : ∑' n : ℤ, aTerm L w n ≤
      (1 / 2 : ℝ) * (∑' n : ℤ, aTerm L w n) + (η / 4) * (∑' n : ℤ, bTerm L w n) :=
    htot_a.trans (add_le_add (mul_le_mul_of_nonneg_right hC_low_mul
      (tsum_nonneg fun n ↦ aTerm_nonneg L w n)) le_rfl)
  have hb_nonneg : 0 ≤ ∑' n : ℤ, bTerm L w n := tsum_nonneg fun n ↦ bTerm_nonneg L w n
  have ha_le_b : ∑' n : ℤ, aTerm L w n ≤ η * ∑' n : ℤ, bTerm L w n := by
    have h2 : ∑' n : ℤ, aTerm L w n ≤ (η / 2) * ∑' n : ℤ, bTerm L w n := by linarith
    nlinarith [hb_nonneg]
  rw [hcell_eq, hgrad_eq]
  calc (2 * Real.pi * L) * ∑' n : ℤ, aTerm L w n
      ≤ (2 * Real.pi * L) * (η * ∑' n : ℤ, bTerm L w n) :=
        mul_le_mul_of_nonneg_left ha_le_b (by positivity)
    _ = η * ((2 * Real.pi * L) * ∑' n : ℤ, bTerm L w n) := by ring

end PaperLib.NavierSlip

end

end
