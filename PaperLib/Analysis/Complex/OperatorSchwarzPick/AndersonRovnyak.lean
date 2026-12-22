module

public import PaperLib.Analysis.Complex.OperatorSchwarzPick.DefectMobius
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Anderson–Rovnyak Higher-Order Operator Schwarz–Pick Inequalities

This module establishes the Anderson–Rovnyak higher-order operator Schwarz–Pick inequalities for
holomorphic contraction-valued maps `B : 𝔻 → 𝔹(H)` on a complex Hilbert space, the Allu–Halder
shifted-disk Taylor coefficient bound when `f(0)` is normal, and the unilateral-shift counterexample
demonstrating that normality of `f(0)` is sharp and necessary.

## Main declarations

- `ContinuousLinearMap.norm_iteratedDeriv_div_factorial_le_of_norm_lt_one`:
  the strict-contraction Anderson–Rovnyak bound when `‖B a‖ < 1`.
- `ContinuousLinearMap.norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball`,
  `ContinuousLinearMap.norm_iteratedDeriv_le_of_mapsTo_ball`:
  the full Anderson–Rovnyak higher-order operator Schwarz–Pick theorem on `Metric.ball (0 : ℂ) 1`.
- `ContinuousLinearMap.norm_iteratedDeriv_div_factorial_shiftedDisk_le`:
  the Allu–Halder shifted-disk Taylor coefficient bound for holomorphic contractions with normal
  constant term `IsStarNormal (f 0)`.
- `ContinuousLinearMap.exists_differentiableOn_ball_not_isStarNormal_norm_deriv_gt`:
  counterexample on `lp (fun _ : ℕ ↦ ℂ) 2` via the unilateral right shift showing that
  `IsStarNormal (f 0)` cannot be omitted.

## References

* Goutam Haldar, Kawsar Ali, Sujoy Majumder, Dilip Chandra Pramanik, *Bohr-type inequalities for
  certain integral transforms of operator-valued analytic functions on shifted disc*,
  arXiv:2610.05194 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Metric Filter Topology
open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace ContinuousLinearMap

section AndersonRovnyak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_one_add_star_mul {F : ℂ → H →L[ℂ] H}
    (hF_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1)
    {C : H →L[ℂ] H} (hC : ‖C‖ < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    IsUnit (1 + star C * F w) := by
  have hnorm : ‖-(star C * F w)‖ < 1 := by
    rw [norm_neg]
    calc
      ‖star C * F w‖ ≤ ‖star C‖ * ‖F w‖ := opNorm_comp_le _ _
      _ = ‖C‖ * ‖F w‖ := by rw [norm_star]
      _ ≤ ‖C‖ * 1 := mul_le_mul_of_nonneg_left (hF_norm w hw) (norm_nonneg C)
      _ < 1 := by simpa using hC
  simpa [sub_neg_eq_add] using (Units.oneSub (-(star C * F w)) hnorm).isUnit

private lemma potapovHalmos_rep_of_norm_lt_one
    {B : ℂ → H →L[ℂ] H} (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hBa : ‖B a‖ < 1) :
    let C : H →L[ℂ] H := B a
    let ψ : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
    let F : ℂ → H →L[ℂ] H := fun w ↦ defectMobius C (B (ψ w))
    let G : ℂ → H →L[ℂ] H := fun w ↦ Ring.inverse (1 + F w * star C) * F w
    ∀ w ∈ Metric.ball (0 : ℂ) 1, B (ψ w) = C + codefectOp C * G w * rightDefectOp C := by
  intro C ψ F G w hw
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hnega_lt : ‖-a‖ < 1 := by simpa using ha_lt
  have hψw : ψ w ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt hw
  have hTw : ‖B (ψ w)‖ ≤ 1 := hB_norm (ψ w) hψw
  have hF_norm : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖F u‖ ≤ 1 := fun u hu ↦
    norm_defectMobius_le_one hBa
      (hB_norm (ψ u) (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt hu))
  set W : H →L[ℂ] H := F w
  have hinv : B (ψ w) = defectMobius (-C) W :=
    (defectMobius_neg_defectMobius hBa hTw).symm
  rw [hinv, defectMobius_def, codefectOp_neg, rightDefectOp_neg, sub_neg_eq_add, star_neg, neg_mul,
    sub_neg_eq_add]
  obtain ⟨u, hu⟩ := isUnit_codefectOp_of_norm_lt_one hBa
  obtain ⟨v, hv⟩ := isUnit_one_add_star_mul hF_norm hBa hw
  obtain ⟨q, hq⟩ := isUnit_one_add_mul_star hF_norm hBa hw
  have hCCs : (1 : H →L[ℂ] H) - C * star C = codefectOp C * codefectOp C :=
    (codefectOp_mul_self hBa.le).symm
  have hWadd : W + C = C * (1 + star C * W) + codefectOp C * codefectOp C * W := by
    rw [← hCCs]
    noncomm_ring
  have hinter : codefectOp C * C = C * rightDefectOp C :=
    (mul_rightDefectOp_eq_codefectOp_mul C).symm
  have hu_inv : Ring.inverse (codefectOp C) * codefectOp C = 1 := by
    rw [← hu, Ring.inverse_unit, Units.inv_mul]
  have hv_inv : (1 + star C * W) * Ring.inverse (1 + star C * W) = 1 := by
    rw [← hv, Ring.inverse_unit, Units.mul_inv]
  have hq_inv : Ring.inverse (1 + W * star C) * (1 + W * star C) = 1 := by
    rw [← hq, Ring.inverse_unit, Units.inv_mul]
  have hGW : W * Ring.inverse (1 + star C * W) = G w := by
    have hcomm : (1 + W * star C) * W = W * (1 + star C * W) := by noncomm_ring
    calc
      W * Ring.inverse (1 + star C * W)
        = (Ring.inverse (1 + W * star C) * (1 + W * star C)) *
            (W * Ring.inverse (1 + star C * W)) := by rw [hq_inv, one_mul]
      _ = Ring.inverse (1 + W * star C) * ((1 + W * star C) * W) *
            Ring.inverse (1 + star C * W) := by simp only [mul_assoc]
      _ = Ring.inverse (1 + W * star C) * W *
            ((1 + star C * W) * Ring.inverse (1 + star C * W)) := by
          rw [hcomm]
          simp only [mul_assoc]
      _ = G w := by rw [hv_inv, mul_one]
  calc
    Ring.inverse (codefectOp C) * (W + C) * Ring.inverse (1 + star C * W) * rightDefectOp C
      = Ring.inverse (codefectOp C) *
          (C * (1 + star C * W) + codefectOp C * codefectOp C * W) *
          Ring.inverse (1 + star C * W) * rightDefectOp C := by rw [hWadd]
    _ = (Ring.inverse (codefectOp C) * C) *
          ((1 + star C * W) * Ring.inverse (1 + star C * W)) * rightDefectOp C +
          (Ring.inverse (codefectOp C) * codefectOp C) * codefectOp C *
            (W * Ring.inverse (1 + star C * W)) * rightDefectOp C := by
        noncomm_ring
    _ = (Ring.inverse (codefectOp C) * (C * rightDefectOp C)) +
          codefectOp C * G w * rightDefectOp C := by
        rw [hv_inv, hu_inv, hGW]
        simp only [mul_one, one_mul, mul_assoc]
    _ = C + codefectOp C * G w * rightDefectOp C := by
        rw [← hinter, ← mul_assoc, hu_inv, one_mul]

private lemma eq_pow_mul_iterated_dslope_of_iteratedDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (k : ℕ) {r : ℂ → E} (hr : DifferentiableOn ℂ r (Metric.ball (0 : ℂ) 1))
    (hvan : ∀ j < k, iteratedDeriv j r 0 = 0) :
    DifferentiableOn ℂ ((Function.swap dslope (0 : ℂ))^[k] r) (Metric.ball (0 : ℂ) 1) ∧
      ∀ w : ℂ, r w = w ^ k • (Function.swap dslope (0 : ℂ))^[k] r w := by
  induction k generalizing r with
  | zero =>
    exact ⟨hr, fun w ↦ by simp⟩
  | succ k ih =>
    have hr0 : r 0 = 0 := by
      simpa using hvan 0 (Nat.zero_lt_succ k)
    let r₁ : ℂ → E := dslope r 0
    have hr₁ : DifferentiableOn ℂ r₁ (Metric.ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 zero_lt_one)).mpr hr
    have hr_eq : ∀ w : ℂ, r w = (w - 0) ^ 1 • r₁ w := fun w ↦ by
      have hsub := (sub_smul_dslope_of_zero hr0 w).symm
      rw [sub_zero] at hsub
      simpa [r₁] using hsub
    have hvan₁ : ∀ j < k, iteratedDeriv j r₁ 0 = 0 := by
      intro j hj
      have hr₁_cd : ContDiffAt ℂ (1 + j : ℕ) r₁ 0 :=
        ((hr₁.contDiffOn Metric.isOpen_ball).contDiffAt
          (Metric.ball_mem_nhds 0 zero_lt_one)).of_le le_top
      have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 j hr₁_cd
      have hfun_eq : (fun w : ℂ ↦ (w - 0) ^ 1 • r₁ w) = r := (funext hr_eq).symm
      rw [hfun_eq, hvan (1 + j) (by omega), smul_zero] at hshift
      have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hsmul := congrArg ((j.factorial : ℂ) • ·) hshift.symm
      simpa [smul_smul, mul_inv_cancel₀ hj0] using hsmul
    obtain ⟨hdiff_k, hfac_k⟩ := ih hr₁ hvan₁
    refine ⟨?_, fun w ↦ ?_⟩
    · simpa [Function.iterate_succ_apply] using hdiff_k
    · rw [Function.iterate_succ_apply, hr_eq w, sub_zero, pow_one, hfac_k w, smul_smul, pow_succ']

private lemma ascFactorial_eq_choose_mul_factorial (r m : ℕ) :
    (r + 1).ascFactorial m = (r + m).choose r * m.factorial := by
  apply Nat.mul_left_cancel r.factorial_pos
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r m)
  rw [Nat.add_sub_cancel_left] at h
  calc
    r.factorial * (r + 1).ascFactorial m
      = (r + m).factorial := Nat.factorial_mul_ascFactorial r m
    _ = (r + m).choose r * r.factorial * m.factorial := h.symm
    _ = r.factorial * ((r + m).choose r * m.factorial) := by ring

private lemma iteratedDeriv_one_sub_mul_inv_pow (c : ℂ) (m r : ℕ) {ζ : ℂ}
    (hζ : 1 - c * ζ ≠ 0) :
    iteratedDeriv m (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) ζ =
      ((Nat.ascFactorial (r + 1) m : ℕ) : ℂ) * c ^ m *
        ((1 - c * ζ)⁻¹) ^ (r + 1 + m) := by
  induction m generalizing r with
  | zero => simp [Nat.ascFactorial_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    let U : Set ℂ := {t : ℂ | 1 - c * t ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_compl_singleton.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hderiv_ev : deriv (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) =ᶠ[𝓝 ζ]
        fun t : ℂ ↦ (((r + 1 : ℕ) : ℂ) * c) * ((1 - c * t)⁻¹) ^ ((r + 1) + 1) := by
      filter_upwards [hU_open.mem_nhds hζ] with t ht
      have ht_line : HasDerivAt (fun s : ℂ ↦ 1 - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
      have ht_inv : HasDerivAt (fun s : ℂ ↦ (1 - c * s)⁻¹) (-(-c) / (1 - c * t) ^ 2) t :=
        ht_line.inv ht
      have ht_pow := ht_inv.fun_pow (r + 1)
      rw [ht_pow.deriv, Nat.add_sub_cancel]
      have hid : ((1 - c * t)⁻¹) ^ r * (-(-c) / (1 - c * t) ^ 2) =
          c * ((1 - c * t)⁻¹) ^ ((r + 1) + 1) := by
        rw [neg_neg, div_eq_mul_inv, ← inv_pow]
        ring
      rw [mul_assoc, hid]
      ring
    rw [hderiv_ev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (r + 1)]
    have hasc : (r + 1) * (r + 1 + 1).ascFactorial m = (r + 1).ascFactorial (m + 1) := by
      rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]
    have hascC : ((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ) =
        (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) := by
      exact_mod_cast hasc
    calc
      (((r + 1 : ℕ) : ℂ) * c) *
          ((((r + 2).ascFactorial m : ℕ) : ℂ) * c ^ m *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + 1 + m))
        = (((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ)) * (c * c ^ m) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by ring_nf
      _ = (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) * c ^ (m + 1) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by
          rw [hascC, ← pow_succ']

private lemma sum_Icc_choose_mul_pow (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ m ∈ Finset.Icc 1 n, ((n - 1).choose (m - 1) : ℝ) * x ^ (n - m) = (1 + x) ^ (n - 1) := by
  have hbij : ∑ m ∈ Finset.Icc 1 n, ((n - 1).choose (m - 1) : ℝ) * x ^ (n - m) =
      ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * x ^ ((n - 1) - j) :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by simp⟩)
      (fun m hm ↦ by
        have := (Finset.mem_Icc.mp hm).1
        rw [show (n - 1) - (m - 1) = n - m by omega])
  rw [hbij, show n = (n - 1) + 1 by omega]
  calc
    ∑ j ∈ Finset.range ((n - 1) + 1), ((n - 1).choose j : ℝ) * x ^ ((n - 1) - j)
      = ∑ j ∈ Finset.range ((n - 1) + 1),
          (1 : ℝ) ^ j * x ^ ((n - 1) - j) * ((n - 1).choose j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul, mul_comm]
    _ = (1 + x) ^ (n - 1) := (add_pow (1 : ℝ) x (n - 1)).symm

/-- **Strict-contraction Anderson–Rovnyak bound**: if `B : ℂ → H →L[ℂ] H` is complex
differentiable on `Metric.ball (0 : ℂ) 1` with `‖B z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`,
and `a ∈ Metric.ball (0 : ℂ) 1` satisfies `‖B a‖ < 1`, then for every integer `n ≥ 1`,
`(1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
  ‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖ / (1 - ‖a‖ ^ 2)`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_norm_lt_one
    {B : ℂ → H →L[ℂ] H}
    (hB : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1))
    (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hBa : ‖B a‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      ‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖ / (1 - ‖a‖ ^ 2) := by
  set C : H →L[ℂ] H := B a
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hnega_lt : ‖-a‖ < 1 := by simpa using ha_lt
  let ψ : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - a) / (1 - starRingEnd ℂ a * ζ)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt
  have hψ_maps : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnega_lt
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hinv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ψ (φ ζ) = ζ := fun ζ hζ ↦
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hζ
  have hψ0 : ψ 0 = a := by simp [ψ]
  let F : ℂ → H →L[ℂ] H := fun w ↦ defectMobius C (B (ψ w))
  have hBψ_diff : DifferentiableOn ℂ (fun w ↦ B (ψ w)) (Metric.ball (0 : ℂ) 1) :=
    hB.comp hψ_diff hψ_maps
  have hBψ_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖B (ψ w)‖ ≤ 1 := fun w hw ↦
    hB_norm (ψ w) (hψ_maps hw)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_defectMobius_comp hBa hBψ_diff hBψ_norm
  have hF_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw ↦
    norm_defectMobius_le_one hBa (hBψ_norm w hw)
  have hF0 : F 0 = 0 := by simp [F, hψ0, C]
  let G : ℂ → H →L[ℂ] H := fun w ↦ Ring.inverse (1 + F w * star C) * F w
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_defectQuot hF_diff hF_norm hBa
  have hG0 : G 0 = 0 := by simp [G, hF0]
  let Gcoeff : ℕ → H →L[ℂ] H := fun m ↦ (m.factorial : ℂ)⁻¹ • iteratedDeriv m G 0
  have hGcoeff_le : ∀ {m : ℕ}, 1 ≤ m → ‖Gcoeff m‖ ≤ 1 := fun {m} hm ↦
    norm_taylorCoeff_defectQuot_le_one hF_diff hF_norm hF0 hBa hm
  have hrep := potapovHalmos_rep_of_norm_lt_one hB_norm ha hBa
  have hB_eq : Set.EqOn B (fun ζ ↦ C + codefectOp C * G (φ ζ) * rightDefectOp C)
      (Metric.ball (0 : ℂ) 1) := by
    intro ζ hζ
    simpa only [C, ψ, φ, F, G, hinv ζ hζ] using hrep (φ ζ) (hφ_maps hζ)
  let P : ℂ → H →L[ℂ] H := fun w ↦ ∑ m ∈ Finset.Icc 1 n, w ^ m • Gcoeff m
  let r : ℂ → H →L[ℂ] H := fun w ↦ G w - P w
  have hP_diff : DifferentiableOn ℂ P (Metric.ball (0 : ℂ) 1) :=
    (Differentiable.fun_sum fun m _ ↦
      (differentiable_pow m).smul_const (Gcoeff m)).differentiableOn
  have hr_diff : DifferentiableOn ℂ r (Metric.ball (0 : ℂ) 1) := hG_diff.sub hP_diff
  have hG_cd : ContDiffOn ℂ ⊤ G (Metric.ball (0 : ℂ) 1) := hG_diff.contDiffOn isOpen_ball
  have hP_cd : ContDiffOn ℂ ⊤ P (Metric.ball (0 : ℂ) 1) := hP_diff.contDiffOn isOpen_ball
  have hball0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hvan_r : ∀ j < n + 1, iteratedDeriv j r 0 = 0 := by
    intro j hj
    have hGj_cd : ContDiffAt ℂ j G 0 := (hG_cd.of_le le_top).contDiffAt hball0
    have hPj_cd : ContDiffAt ℂ j P 0 := (hP_cd.of_le le_top).contDiffAt hball0
    have hsub : iteratedDeriv j r 0 = iteratedDeriv j G 0 - iteratedDeriv j P 0 := by
      change iteratedDeriv j (G - P) 0 = _
      exact iteratedDeriv_sub hGj_cd hPj_cd
    have hterm_cd : ∀ m ∈ Finset.Icc 1 n, ContDiffAt ℂ j (fun w : ℂ ↦ w ^ m • Gcoeff m) 0 :=
      fun m _ ↦ (by fun_prop : ContDiffAt ℂ j (fun w : ℂ ↦ w ^ m) 0).smul_const (Gcoeff m)
    have hPj : iteratedDeriv j P 0 =
        ∑ m ∈ Finset.Icc 1 n, (if j = m then (m.factorial : ℂ) else 0) • Gcoeff m := by
      dsimp only [P]
      rw [iteratedDeriv_fun_sum hterm_cd]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℂ j (fun w : ℂ ↦ w ^ m) 0)
        (Gcoeff m), iteratedDeriv_fun_pow_zero]
      simp only [apply_ite Nat.cast, Nat.cast_zero]
    rw [hsub, hPj]
    by_cases hj0 : j = 0
    · subst hj0
      have h0_not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
      have hsum0 : (∑ m ∈ Finset.Icc 1 n,
          (if (0 : ℕ) = m then (m.factorial : ℂ) else 0) • Gcoeff m) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : (0 : ℕ) ≠ m := fun h ↦ h0_not (h ▸ hm)
        simp [hne]
      rw [hsum0, sub_zero]
      simpa using hG0
    · have hj_mem : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum_j : (∑ m ∈ Finset.Icc 1 n,
          (if j = m then (m.factorial : ℂ) else 0) • Gcoeff m) = (j.factorial : ℂ) • Gcoeff j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj
          simp [hmj.symm]
        · intro hnot
          exact False.elim (hnot hj_mem)
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [hsum_j]
      dsimp only [Gcoeff]
      rw [smul_smul, mul_inv_cancel₀ hj_ne, one_smul, sub_self]
  obtain ⟨hR_diff, hr_fac⟩ :=
    eq_pow_mul_iterated_dslope_of_iteratedDeriv_eq_zero (n + 1) hr_diff hvan_r
  set R : ℂ → H →L[ℂ] H := (Function.swap dslope (0 : ℂ))^[n + 1] r
  have hden_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 - starRingEnd ℂ a * ζ)⁻¹)
      (Metric.ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hne := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ ha
    exact ((differentiableWithinAt_const 1).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).inv hne
  let S₃ : ℂ → H →L[ℂ] H :=
    fun ζ ↦ (ζ - a) • (((1 - starRingEnd ℂ a * ζ)⁻¹) ^ (n + 1) • R (φ ζ))
  have hS₃_diff : DifferentiableOn ℂ S₃ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_id.sub (differentiableOn_const a)).smul
      ((hden_diff.pow (n + 1)).smul (hR_diff.comp hφ_diff hφ_maps))
  have hGφ_split : (fun ζ ↦ G (φ ζ)) =
      (fun ζ ↦ ∑ m ∈ Finset.Icc 1 n, (φ ζ) ^ m • Gcoeff m) +
        (fun ζ ↦ (ζ - a) ^ n • S₃ ζ) := by
    ext ζ
    have hG_eq : G (φ ζ) = P (φ ζ) + r (φ ζ) := by
      dsimp only [r]
      abel
    have hrem : r (φ ζ) = (ζ - a) ^ n • S₃ ζ := by
      rw [hr_fac (φ ζ)]
      dsimp only [S₃, φ]
      rw [div_pow, div_eq_mul_inv, inv_pow, smul_smul, smul_smul]
      congr 1
    rw [hG_eq, hrem]
    rfl
  have hterm_cd : ∀ m ∈ Finset.Icc 1 n,
      ContDiffAt ℂ n (fun ζ : ℂ ↦ (φ ζ) ^ m • Gcoeff m) a := by
    intro m _
    have hd : DifferentiableOn ℂ (fun ζ : ℂ ↦ (φ ζ) ^ m) (Metric.ball (0 : ℂ) 1) :=
      hφ_diff.pow m
    have hcd : ContDiffAt ℂ n (fun ζ : ℂ ↦ (φ ζ) ^ m) a :=
      ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds ha)).of_le le_top
    exact hcd.smul_const (Gcoeff m)
  have hPφ_cd : ContDiffAt ℂ n (fun ζ : ℂ ↦ ∑ m ∈ Finset.Icc 1 n, (φ ζ) ^ m • Gcoeff m) a :=
    ContDiffAt.sum hterm_cd
  have hS₃_cd : ContDiffAt ℂ n S₃ a :=
    ((hS₃_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds ha)).of_le le_top
  have hrem_cd : ContDiffAt ℂ n (fun ζ : ℂ ↦ (ζ - a) ^ n • S₃ ζ) a :=
    ((by fun_prop : ContDiffAt ℂ n (fun ζ : ℂ ↦ (ζ - a) ^ n) a)).smul hS₃_cd
  have hrem_deriv : iteratedDeriv n (fun ζ : ℂ ↦ (ζ - a) ^ n • S₃ ζ) a = 0 := by
    rw [TauCeti.iteratedDeriv_pow_sub_smul_self hS₃_cd]
    have hS₃a : S₃ a = 0 := by simp [S₃]
    rw [hS₃a, smul_zero]
  have hGφ_deriv : iteratedDeriv n (fun ζ ↦ G (φ ζ)) a =
      ∑ m ∈ Finset.Icc 1 n, (iteratedDeriv n (fun ζ ↦ (φ ζ) ^ m) a) • Gcoeff m := by
    rw [hGφ_split, iteratedDeriv_add hPφ_cd hrem_cd, hrem_deriv, add_zero,
      iteratedDeriv_fun_sum hterm_cd]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hd : DifferentiableOn ℂ (fun ζ : ℂ ↦ (φ ζ) ^ m) (Metric.ball (0 : ℂ) 1) :=
      hφ_diff.pow m
    have hcd : ContDiffAt ℂ n (fun ζ : ℂ ↦ (φ ζ) ^ m) a :=
      ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds ha)).of_le le_top
    exact iteratedDeriv_smul_const hcd (Gcoeff m)
  have hzz : 1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hscalar_term : ∀ m ∈ Finset.Icc 1 n,
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun ζ ↦ (φ ζ) ^ m) a =
        (((n - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (n - m) *
          ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ n := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    let r_idx : ℕ := m - 1
    let k : ℕ := n - m
    have hr_succ : r_idx + 1 = m := Nat.sub_add_cancel hm1
    have hmk : r_idx + 1 + k = n := by dsimp [r_idx, k]; omega
    let hfun : ℂ → ℂ := fun ζ ↦ ((1 - starRingEnd ℂ a * ζ)⁻¹) ^ m
    have hhfun_cd : ContDiffAt ℂ (m + k : ℕ) hfun a := by
      rw [show m + k = n by omega]
      have hd : DifferentiableOn ℂ hfun (Metric.ball (0 : ℂ) 1) := hden_diff.pow m
      exact ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds ha)).of_le le_top
    have hφm_eq : (fun ζ : ℂ ↦ (φ ζ) ^ m) = fun ζ : ℂ ↦ (ζ - a) ^ m • hfun ζ := by
      ext ζ
      dsimp only [φ, hfun]
      rw [div_pow, div_eq_mul_inv, inv_pow, smul_eq_mul]
    have hleib := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul m k
      (by simpa [Nat.cast_add] using hhfun_cd)
    rw [show m + k = n by omega, ← hφm_eq] at hleib
    rw [smul_eq_mul, smul_eq_mul] at hleib
    rw [hleib]
    have hinv_k : iteratedDeriv k hfun a =
        ((Nat.ascFactorial (r_idx + 1) k : ℕ) : ℂ) * (starRingEnd ℂ a) ^ k *
          ((1 - starRingEnd ℂ a * a)⁻¹) ^ n := by
      dsimp only [hfun]
      rw [← hr_succ, iteratedDeriv_one_sub_mul_inv_pow (starRingEnd ℂ a) k r_idx
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha), hmk]
    rw [hinv_k, hzz]
    have hasc : (Nat.ascFactorial (r_idx + 1) k : ℂ) =
        ((r_idx + k).choose r_idx : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast ascFactorial_eq_choose_mul_factorial r_idx k
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrk : r_idx + k = n - 1 := by dsimp [r_idx, k]; omega
    rw [hasc, hrk]
    field_simp [hk_ne]
    ring
  have hGφ_coeff : (n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a =
      ∑ m ∈ Finset.Icc 1 n,
        ((((n - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (n - m) *
          ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ n) • Gcoeff m := by
    rw [hGφ_deriv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [smul_smul, hscalar_term m hm]
  have hB_deriv : iteratedDeriv n B a =
      codefectOp C * iteratedDeriv n (fun ζ ↦ G (φ ζ)) a * rightDefectOp C := by
    have hev : B =ᶠ[𝓝 a] fun ζ ↦ C + codefectOp C * G (φ ζ) * rightDefectOp C :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) hB_eq
    have hGφ_cd : ContDiffAt ℂ n (fun ζ ↦ G (φ ζ)) a :=
      (((hG_diff.comp hφ_diff hφ_maps).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds ha)).of_le le_top
    let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
      (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (codefectOp C)).comp
        ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (rightDefectOp C))
    have hL_apply : ∀ X : H →L[ℂ] H, L X = codefectOp C * X * rightDefectOp C := fun X ↦ rfl
    have hL_cd : ContDiffAt ℂ n (fun ζ ↦ codefectOp C * G (φ ζ) * rightDefectOp C) a :=
      L.contDiff.contDiffAt.comp a hGφ_cd
    have hn_ne : n ≠ 0 := by omega
    rw [hev.iteratedDeriv_eq n]
    change iteratedDeriv n
      ((fun _ : ℂ ↦ C) + fun ζ ↦ codefectOp C * G (φ ζ) * rightDefectOp C) a = _
    rw [iteratedDeriv_add contDiffAt_const hL_cd, iteratedDeriv_const, ite_eq_right hn_ne,
      zero_add]
    simp_rw [← hL_apply]
    have hcomp : iteratedFDeriv ℂ n (L ∘ fun ζ ↦ G (φ ζ)) a =
        L.compContinuousMultilinearMap (iteratedFDeriv ℂ n (fun ζ ↦ G (φ ζ)) a) :=
      L.iteratedFDeriv_comp_left hGφ_cd le_rfl
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    exact DFunLike.congr_fun hcomp (fun _ ↦ 1)
  have h1a2_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hsum_norm : ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a‖ ≤
      (1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n := by
    rw [hGφ_coeff]
    calc
      ‖∑ m ∈ Finset.Icc 1 n,
          ((((n - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (n - m) *
            ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ n) • Gcoeff m‖
        ≤ ∑ m ∈ Finset.Icc 1 n,
            ‖((((n - 1).choose (m - 1) : ℕ) : ℂ) * (starRingEnd ℂ a) ^ (n - m) *
              ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹ ^ n) • Gcoeff m‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ Finset.Icc 1 n,
            ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n *
              ‖Gcoeff m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_smul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj,
            norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg h1a2_pos.le]
      _ ≤ ∑ m ∈ Finset.Icc 1 n,
            ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n * 1 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hle := hGcoeff_le (Finset.mem_Icc.mp hm).1
          gcongr
      _ = (∑ m ∈ Finset.Icc 1 n, ((n - 1).choose (m - 1) : ℝ) * ‖a‖ ^ (n - m)) *
            ((1 - ‖a‖ ^ 2)⁻¹) ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n := by
          rw [sum_Icc_choose_mul_pow n hn ‖a‖]
  have hB_coeff_norm : ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      ‖codefectOp C‖ * ‖rightDefectOp C‖ * ((1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n) := by
    have hsmul : (n.factorial : ℂ)⁻¹ • (codefectOp C * iteratedDeriv n (fun ζ ↦ G (φ ζ)) a *
        rightDefectOp C) = codefectOp C * ((n.factorial : ℂ)⁻¹ •
          iteratedDeriv n (fun ζ ↦ G (φ ζ)) a) * rightDefectOp C := by
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [hB_deriv, hsmul]
    calc
      ‖codefectOp C * ((n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a) *
          rightDefectOp C‖
        ≤ ‖codefectOp C * ((n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a)‖ *
            ‖rightDefectOp C‖ := opNorm_comp_le _ _
      _ ≤ (‖codefectOp C‖ * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a‖) *
            ‖rightDefectOp C‖ :=
          mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖codefectOp C‖ * ‖rightDefectOp C‖ *
            ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun ζ ↦ G (φ ζ)) a‖ := by ring
      _ ≤ ‖codefectOp C‖ * ‖rightDefectOp C‖ * ((1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
  have h1a_nonneg : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha_lt.le
  have hmul := mul_le_mul_of_nonneg_left hB_coeff_norm (pow_nonneg h1a_nonneg (n - 1))
  have halg : (1 - ‖a‖) ^ (n - 1) *
      (‖codefectOp C‖ * ‖rightDefectOp C‖ * ((1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n)) =
      ‖codefectOp C‖ * ‖rightDefectOp C‖ / (1 - ‖a‖ ^ 2) := by
    have hprod : (1 - ‖a‖) ^ (n - 1) * (1 + ‖a‖) ^ (n - 1) = (1 - ‖a‖ ^ 2) ^ (n - 1) := by
      rw [← mul_pow]
      congr 1
      ring
    have hn_succ : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    calc
      (1 - ‖a‖) ^ (n - 1) *
          (‖codefectOp C‖ * ‖rightDefectOp C‖ * ((1 + ‖a‖) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n))
        = ‖codefectOp C‖ * ‖rightDefectOp C‖ *
            (((1 - ‖a‖) ^ (n - 1) * (1 + ‖a‖) ^ (n - 1)) * ((1 - ‖a‖ ^ 2)⁻¹) ^ n) := by ring
      _ = ‖codefectOp C‖ * ‖rightDefectOp C‖ *
            ((1 - ‖a‖ ^ 2) ^ (n - 1) * ((1 - ‖a‖ ^ 2)⁻¹) ^ ((n - 1) + 1)) := by
          rw [hprod, ← hn_succ]
      _ = ‖codefectOp C‖ * ‖rightDefectOp C‖ / (1 - ‖a‖ ^ 2) := by
          rw [pow_succ', inv_pow]
          field_simp [h1a2_pos.ne']
          ring
  exact hmul.trans_eq halg

/-- **Anderson–Rovnyak higher-order operator Schwarz–Pick inequality**: if
`B : ℂ → H →L[ℂ] H` is complex differentiable on `Metric.ball (0 : ℂ) 1` with `‖B z‖ ≤ 1` for
all `z ∈ Metric.ball (0 : ℂ) 1`, then for every `a ∈ Metric.ball (0 : ℂ) 1` and every integer
`n ≥ 1`,
`(1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
  ‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖ / (1 - ‖a‖ ^ 2)`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball
    {B : ℂ → H →L[ℂ] H}
    (hB : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1))
    (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      ‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖ / (1 - ‖a‖ ^ 2) := by
  let lhs : ℝ → ℝ := fun t ↦ t * ((1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖)
  let rhs : ℝ → ℝ := fun t ↦
    √‖1 - ((t ^ 2 : ℝ) : ℂ) • (B a * star (B a))‖ *
      √‖1 - ((t ^ 2 : ℝ) : ℂ) • (star (B a) * B a)‖ / (1 - ‖a‖ ^ 2)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), lhs t ≤ rhs t := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    let Bt : ℂ → H →L[ℂ] H := fun z ↦ (t : ℂ) • B z
    have hBt_diff : DifferentiableOn ℂ Bt (Metric.ball (0 : ℂ) 1) :=
      hB.const_smul (t : ℂ)
    have hBt_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Bt z‖ ≤ 1 := fun z hz ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      calc
        t * ‖B z‖ ≤ 1 * 1 := mul_le_mul ht1.le (hB_norm z hz) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hBta_lt : ‖Bt a‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      calc
        t * ‖B a‖ ≤ t * 1 := mul_le_mul_of_nonneg_left (hB_norm a ha) ht0.le
        _ < 1 := by simpa using ht1
    have hstrict :=
      norm_iteratedDeriv_div_factorial_le_of_norm_lt_one hBt_diff hBt_norm ha hBta_lt hn
    have hlhs_eq : (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n Bt a‖ = lhs t := by
      dsimp only [Bt, lhs]
      rw [iteratedDeriv_fun_const_smul_field, smul_comm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      ring
    have hstar_mul : star (Bt a) * Bt a = ((t ^ 2 : ℝ) : ℂ) • (star (B a) * B a) := by
      dsimp only [Bt]
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
        smul_smul, Complex.ofReal_pow, sq]
    have hmul_star : Bt a * star (Bt a) = ((t ^ 2 : ℝ) : ℂ) • (B a * star (B a)) := by
      dsimp only [Bt]
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
        smul_smul, Complex.ofReal_pow, sq]
    have hrhs_eq : ‖codefectOp (Bt a)‖ * ‖rightDefectOp (Bt a)‖ / (1 - ‖a‖ ^ 2) = rhs t := by
      dsimp only [rhs]
      rw [norm_codefectOp_eq hBta_lt.le, norm_rightDefectOp_eq hBta_lt.le, hmul_star, hstar_mul]
    rwa [hlhs_eq, hrhs_eq] at hstrict
  have hlhs_cont : Continuous lhs := by
    unfold lhs
    fun_prop
  have hrhs_cont : Continuous rhs := by
    unfold rhs
    fun_prop
  have hlim := le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt
    hrhs_cont.continuousWithinAt hev
  have hlhs1 : lhs 1 = (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ := by
    simp [lhs]
  have hrhs1 : rhs 1 = ‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖ / (1 - ‖a‖ ^ 2) := by
    dsimp only [rhs]
    rw [norm_codefectOp_eq (hB_norm a ha), norm_rightDefectOp_eq (hB_norm a ha)]
    simp
  rwa [hlhs1, hrhs1] at hlim

/-- **Anderson–Rovnyak higher-order operator Schwarz–Pick inequality (unnormalized derivative)**:
if `B : ℂ → H →L[ℂ] H` is complex differentiable on `Metric.ball (0 : ℂ) 1` with `‖B z‖ ≤ 1` for
all `z ∈ Metric.ball (0 : ℂ) 1`, then for every `a ∈ Metric.ball (0 : ℂ) 1` and every integer
`n ≥ 1`,
`(1 - ‖a‖) ^ (n - 1) * ‖iteratedDeriv n B a‖ ≤
  (n.factorial : ℝ) * (‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖) / (1 - ‖a‖ ^ 2)`. -/
theorem norm_iteratedDeriv_le_of_mapsTo_ball
    {B : ℂ → H →L[ℂ] H}
    (hB : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1))
    (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖iteratedDeriv n B a‖ ≤
      (n.factorial : ℝ) * (‖codefectOp (B a)‖ * ‖rightDefectOp (B a)‖) / (1 - ‖a‖ ^ 2) := by
  have hdiv := norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball hB hB_norm ha hn
  have hfact_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul := mul_le_mul_of_nonneg_left hdiv hfact_pos.le
  have hlhs : (n.factorial : ℝ) *
      ((1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖) =
      (1 - ‖a‖) ^ (n - 1) * ‖iteratedDeriv n B a‖ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hcomm : (n.factorial : ℝ) *
        ((1 - ‖a‖) ^ (n - 1) * ((n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n B a‖)) =
        (1 - ‖a‖) ^ (n - 1) *
          ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n B a‖) := by
      ring
    rw [hcomm, mul_inv_cancel₀ hfact_pos.ne', one_mul]
  rw [hlhs, ← mul_div_assoc] at hmul
  exact hmul

end AndersonRovnyak

section ShiftedDisk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma iteratedDeriv_comp_affine_shiftedDisk (γ : ℝ) (hγ1 : γ < 1) (n : ℕ)
    {f : ℂ → H →L[ℂ] H}
    (hf : DifferentiableOn ℂ f (Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ)))) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv n (fun z ↦ f ((z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ))) w =
        (((1 - γ : ℝ) : ℂ)⁻¹) ^ n •
          iteratedDeriv n f ((w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_ne : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_pos.ne'
  let g : ℂ → ℂ := fun z ↦ (z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)
  let Ω : Set ℂ := Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ))
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) Ω := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : g w - -((γ / (1 - γ) : ℝ) : ℂ) = w / ((1 - γ : ℝ) : ℂ) := by
      dsimp only [g]
      push_cast
      field_simp [h1γ_ne]
      ring
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg h1γ_pos.le]
    exact div_lt_div_of_pos_right hw h1γ_pos
  induction n generalizing f with
  | zero =>
    intro w _
    simp
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ']
    have hev : deriv (fun z ↦ f (g z)) =ᶠ[𝓝 w]
        fun z ↦ ((1 - γ : ℝ) : ℂ)⁻¹ • deriv f (g z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      have hfz : DifferentiableAt ℂ f (g z) :=
        hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hg_maps hz))
      have hgz : HasDerivAt g ((1 - γ : ℝ) : ℂ)⁻¹ z := by
        have h1 : HasDerivAt (fun t : ℂ ↦ t - (γ : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
        simpa [g, div_eq_inv_mul] using h1.const_mul ((1 - γ : ℝ) : ℂ)⁻¹
      have hcomp := hfz.hasDerivAt.scomp z hgz
      change deriv (f ∘ g) z = _
      rw [hcomp.deriv]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_const_smul_field,
      ih (hf.deriv Metric.isOpen_ball) w hw, smul_smul, pow_succ', ← iteratedDeriv_succ']

/-- **Allu–Halder shifted-disk operator coefficient bound**: if `0 ≤ γ < 1` and
`f : ℂ → H →L[ℂ] H` is complex differentiable on the shifted disk
`Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ))` with operator norm at most `1` thereon,
and if `f 0` is normal (`IsStarNormal (f 0)`), then for every integer `n ≥ 1`,
`‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ ≤ ‖1 - star (f 0) * f 0‖ / (1 + γ)`. -/
theorem norm_iteratedDeriv_div_factorial_shiftedDisk_le
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H}
    (hf : DifferentiableOn ℂ f (Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ))))
    (hf_norm : ∀ z ∈ Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ)), ‖f z‖ ≤ 1)
    (hnormal : IsStarNormal (f 0)) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ ≤ ‖1 - star (f 0) * f 0‖ / (1 + γ) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ_ne : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_pos.ne'
  let g : ℂ → ℂ := fun w ↦ (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)
  let Ω : Set ℂ := Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ))
  have hg_diff : Differentiable ℂ g := by
    dsimp only [g]
    fun_prop
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) Ω := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : g w - -((γ / (1 - γ) : ℝ) : ℂ) = w / ((1 - γ : ℝ) : ℂ) := by
      dsimp only [g]
      push_cast
      field_simp [h1γ_ne]
      ring
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg h1γ_pos.le]
    exact div_lt_div_of_pos_right hw h1γ_pos
  let B : ℂ → H →L[ℂ] H := fun w ↦ f (g w)
  have hB_diff : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1) :=
    hf.comp hg_diff.differentiableOn hg_maps
  have hB_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖B w‖ ≤ 1 := fun w hw ↦
    hf_norm (g w) (hg_maps hw)
  have ha : (γ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hγ0] using hγ1
  have hgγ : g (γ : ℂ) = 0 := by simp [g]
  have hBγ : B (γ : ℂ) = f 0 := by simp [B, hgγ]
  have har := norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball hB_diff hB_norm ha hn
  have hderiv_B : iteratedDeriv n B (γ : ℂ) =
      (((1 - γ : ℝ) : ℂ)⁻¹) ^ n • iteratedDeriv n f 0 := by
    have h := iteratedDeriv_comp_affine_shiftedDisk γ hγ1 n hf (γ : ℂ) ha
    change iteratedDeriv n B (γ : ℂ) =
      (((1 - γ : ℝ) : ℂ)⁻¹) ^ n • iteratedDeriv n f (g (γ : ℂ)) at h
    rwa [hgγ] at h
  have hnorm_a : ‖(γ : ℂ)‖ = γ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hγ0]
  have hlhs : (1 - ‖(γ : ℂ)‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B (γ : ℂ)‖ =
      (1 - γ)⁻¹ * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ := by
    rw [hnorm_a, hderiv_B, smul_comm, norm_smul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg h1γ_pos.le]
    have hn_succ : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    calc
      (1 - γ) ^ (n - 1) * (((1 - γ)⁻¹) ^ n * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖)
        = ((1 - γ) ^ (n - 1) * ((1 - γ)⁻¹) ^ ((n - 1) + 1)) *
            ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ := by rw [← hn_succ]; ring
      _ = (1 - γ)⁻¹ * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ := by
          rw [pow_succ', inv_pow]
          field_simp [h1γ_pos.ne']
  have hf0_norm : ‖f 0‖ ≤ 1 := hBγ ▸ hB_norm (γ : ℂ) ha
  have hcomm : f 0 * star (f 0) = star (f 0) * f 0 := hnormal.star_comm_self.eq.symm
  have hrhs : ‖codefectOp (B (γ : ℂ))‖ * ‖rightDefectOp (B (γ : ℂ))‖ / (1 - ‖(γ : ℂ)‖ ^ 2) =
      ‖1 - star (f 0) * f 0‖ / (1 - γ ^ 2) := by
    rw [hBγ, hnorm_a, norm_codefectOp_eq hf0_norm, norm_rightDefectOp_eq hf0_norm, hcomm,
      Real.mul_self_sqrt (norm_nonneg _)]
  rw [hlhs, hrhs] at har
  have hmul := mul_le_mul_of_nonneg_left har h1γ_pos.le
  have hlhs_cancel : (1 - γ) * ((1 - γ)⁻¹ * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖) =
      ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ h1γ_pos.ne', one_mul]
  have h1pγ_pos : 0 < 1 + γ := by linarith
  have hrhs_cancel : (1 - γ) * (‖1 - star (f 0) * f 0‖ / (1 - γ ^ 2)) =
      ‖1 - star (f 0) * f 0‖ / (1 + γ) := by
    have hsq : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
    rw [hsq]
    field_simp [h1γ_pos.ne', h1pγ_pos.ne']
  rwa [hlhs_cancel, hrhs_cancel] at hmul

end ShiftedDisk

section UnilateralShiftCounterexample

private noncomputable def shiftSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | k + 1 => x k

private lemma shiftSeq_memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (shiftSeq x) 2 := by
  refine memℓp_gen ?_
  have hx : Summable fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp x).summable (by norm_num)
  refine (summable_nat_add_iff 1).mp ?_
  simpa [shiftSeq] using hx

private noncomputable def rightShiftIsometry :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨shiftSeq x, shiftSeq_memℓp x⟩
  map_add' x y := by
    ext k
    change shiftSeq (x + y) k = shiftSeq x k + shiftSeq y k
    rcases k with _ | k <;> simp [shiftSeq]
  map_smul' c x := by
    ext k
    change shiftSeq (c • x) k = c * shiftSeq x k
    rcases k with _ | k <;> simp [shiftSeq]
  norm_map' x := by
    let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftSeq x, shiftSeq_memℓp x⟩
    have hy_sq : ‖y‖ ^ 2 = ∑' k : ℕ, ‖y k‖ ^ (2 : ℝ≥0∞).toReal := by
      have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
      simpa using hr
    have hx_sq : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
      have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      simpa using hr
    have hsum_y : Summable fun k : ℕ ↦ ‖y k‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.memℓp y).summable (by norm_num)
    have hsplit := hsum_y.tsum_eq_zero_add
    have hy0 : ‖y 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      simp [y, shiftSeq]
    have hysucc : (∑' k : ℕ, ‖y (k + 1)‖ ^ (2 : ℝ≥0∞).toReal) =
        ∑' k : ℕ, ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
      refine tsum_congr fun k ↦ ?_
      simp [y, shiftSeq]
    have hsq_eq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hy_sq, hsplit, hy0, zero_add, hysucc, ← hx_sq]
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hsq_eq

/-- **Sharpness counterexample for non-normal constant term**: on `H = lp (fun _ : ℕ ↦ ℂ) 2`,
let `S` be the unilateral right shift and `P₀` be the orthogonal projection onto coordinate `0`.
Then `f z = √(99 / 100) • S + ((1 / 10 : ℂ) * z) • P₀` is complex differentiable on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1` for all `z ∈ Metric.ball (0 : ℂ) 1`, yet `f 0` is not
normal and `‖1 - star (f 0) * f 0‖ < ‖iteratedDeriv 1 f 0‖`. -/
theorem exists_differentiableOn_ball_not_isStarNormal_norm_deriv_gt :
    ∃ f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        ¬ IsStarNormal (f 0) ∧
        ‖1 - star (f 0) * f 0‖ < ‖iteratedDeriv 1 f 0‖ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let S : H →L[ℂ] H := rightShiftIsometry.toContinuousLinearMap
  let coord0 : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  let P₀ : H →L[ℂ] H := coord0.smulRight e₀
  let c : ℝ := √(99 / 100 : ℝ)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = 99 / 100 := Real.sq_sqrt (by norm_num)
  have hSS : star S * S = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    change ⟪adjoint S (S x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [adjoint_inner_left]
    exact rightShiftIsometry.inner_map_map x y
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℂ), norm_one]
  let f : ℂ → H →L[ℂ] H := fun z ↦ (c : ℂ) • S + ((1 / 10 : ℂ) * z) • P₀
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · have hf_diff : Differentiable ℂ f := by
      dsimp only [f]
      fun_prop
    exact hf_diff.differentiableOn
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hortho : ⟪(c : ℂ) • S x, ((1 / 10 : ℂ) * z) • P₀ x⟫_ℂ = 0 := by
      have hSP : ⟪S x, P₀ x⟫_ℂ = 0 := by
        change ⟪S x, x 0 • lp.single 2 0 (1 : ℂ)⟫_ℂ = 0
        rw [inner_smul_right, lp.inner_single_right 0 (1 : ℂ) (S x)]
        have hSx0 : (S x) 0 = 0 := rfl
        simp [hSx0]
      rw [inner_smul_left, inner_smul_right, hSP, mul_zero, mul_zero]
    have hpyth : ‖f z x‖ ^ 2 = ‖(c : ℂ) • S x‖ ^ 2 + ‖((1 / 10 : ℂ) * z) • P₀ x‖ ^ 2 := by
      have hfx : f z x = (c : ℂ) • S x + ((1 / 10 : ℂ) * z) • P₀ x := rfl
      rw [hfx]
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
    have hS_norm : ‖(c : ℂ) • S x‖ ^ 2 = (99 / 100 : ℝ) * ‖x‖ ^ 2 := by
      change ‖(c : ℂ) • rightShiftIsometry x‖ ^ 2 = (99 / 100 : ℝ) * ‖x‖ ^ 2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg,
        rightShiftIsometry.norm_map x, mul_pow, hc_sq]
    have hP₀_norm : ‖P₀ x‖ = ‖x 0‖ := by
      change ‖x 0 • e₀‖ = ‖x 0‖
      rw [norm_smul, he₀_norm, mul_one]
    have hx0_le : ‖x 0‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
    have hz_le : ‖(1 / 10 : ℂ) * z‖ ≤ 1 / 10 := by
      rw [norm_mul, show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num]
      calc
        (1 / 10 : ℝ) * ‖z‖ ≤ (1 / 10 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hz.le (by norm_num)
        _ = 1 / 10 := mul_one _
    have hP_term : ‖((1 / 10 : ℂ) * z) • P₀ x‖ ^ 2 ≤ (1 / 100 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_smul, hP₀_norm, mul_pow]
      have h1 : ‖(1 / 10 : ℂ) * z‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      have h2 : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
      calc
        ‖(1 / 10 : ℂ) * z‖ ^ 2 * ‖x 0‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = (1 / 100 : ℝ) * ‖x‖ ^ 2 := by norm_num
    have hsq_le : ‖f z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg x)).2
  · intro hnorm
    have heq : (star (f 0) * f 0) e₀ = (f 0 * star (f 0)) e₀ :=
      DFunLike.congr_fun hnorm.star_comm_self.eq e₀
    have hf0 : f 0 = (c : ℂ) • S := by
      simp only [f, mul_zero]
      rw [zero_smul ℂ P₀, add_zero]
    have hstarSe₀ : star S e₀ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      change ⟪adjoint S e₀, star S e₀⟫_ℂ = 0
      rw [adjoint_inner_left]
      have hinner : ⟪e₀, S (star S e₀)⟫_ℂ = 0 := by
        dsimp only [e₀]
        rw [lp.inner_single_left 0 (1 : ℂ) (S (star S e₀))]
        have h0 : (S (star S e₀)) 0 = 0 := rfl
        simp [h0]
      exact hinner
    have hlhs : (star (f 0) * f 0) e₀ = ((99 / 100 : ℝ) : ℂ) • e₀ := by
      rw [hf0, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
        smul_smul, hSS, smul_apply, one_apply_eq_self, ← Complex.ofReal_mul, ← sq, hc_sq]
    have hrhs : (f 0 * star (f 0)) e₀ = 0 := by
      change f 0 (star (f 0) e₀) = 0
      rw [hf0, star_smul, Complex.star_def, Complex.conj_ofReal]
      change ((c : ℂ) • S) ((c : ℂ) • star S e₀) = 0
      rw [hstarSe₀, smul_zero, map_zero]
    rw [hlhs, hrhs] at heq
    have h0 := congrArg (fun v : H ↦ v 0) heq
    change ((99 / 100 : ℝ) : ℂ) * e₀ 0 = 0 at h0
    have he₀0 : e₀ 0 = 1 := lp.single_apply_self 2 0 1
    rw [he₀0, mul_one] at h0
    norm_num at h0
  · have hf0 : f 0 = (c : ℂ) • S := by
      simp only [f, mul_zero]
      rw [zero_smul ℂ P₀, add_zero]
    have hsub : (1 : H →L[ℂ] H) - star (f 0) * f 0 = ((1 / 100 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [hf0, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
        smul_smul, hSS, ← Complex.ofReal_mul, ← sq, hc_sq]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      nth_rw 1 [← one_smul ℂ x]
      rw [← sub_smul]
      congr 1
      norm_num
    have he₀_ne : e₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have : Nontrivial H := ⟨⟨e₀, 0, he₀_ne⟩⟩
    have hlhs_norm : ‖(1 : H →L[ℂ] H) - star (f 0) * f 0‖ = 1 / 100 := by
      rw [hsub, norm_smul, norm_one, mul_one, Complex.norm_real]
      norm_num
    have hderiv1 : iteratedDeriv 1 f 0 = (1 / 10 : ℂ) • P₀ := by
      rw [iteratedDeriv_one]
      have hf_eq : f = fun z : ℂ ↦ (c : ℂ) • S + z • ((1 / 10 : ℂ) • P₀) := by
        refine funext fun z ↦ ContinuousLinearMap.ext fun x ↦ ?_
        simp only [f, add_apply, smul_apply]
        rw [← mul_smul, mul_comm (1 / 10 : ℂ) z, mul_smul]
      rw [hf_eq]
      have hd : HasDerivAt (fun z : ℂ ↦ (c : ℂ) • S + z • ((1 / 10 : ℂ) • P₀))
          ((1 / 10 : ℂ) • P₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((1 / 10 : ℂ) • P₀)).const_add
          ((c : ℂ) • S)
      exact hd.deriv
    have hPe₀ : P₀ e₀ = e₀ := by
      change e₀ 0 • e₀ = e₀
      have he₀0 : e₀ 0 = 1 := lp.single_apply_self 2 0 1
      rw [he₀0, one_smul]
    have hrhs_ge : (1 / 10 : ℝ) ≤ ‖iteratedDeriv 1 f 0‖ := by
      rw [hderiv1]
      calc
        (1 / 10 : ℝ) = ‖((1 / 10 : ℂ) • P₀) e₀‖ := by
          rw [smul_apply, hPe₀, norm_smul, he₀_norm, mul_one]
          norm_num
        _ ≤ ‖(1 / 10 : ℂ) • P₀‖ * ‖e₀‖ := le_opNorm _ _
        _ = ‖(1 / 10 : ℂ) • P₀‖ := by rw [he₀_norm, mul_one]
    linarith

end UnilateralShiftCounterexample

end ContinuousLinearMap
