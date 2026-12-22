module

public import PaperLib.Analysis.Sobolev.CircleReal.NemytskiiBoot
public import PaperLib.Analysis.Sobolev.CircleReal.NemytskiiNat

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fractional and Real-Order Regularity of Nemytskii Operators

This module extends the Nemytskii composition theory on `Sobolev.CircleRealSobolev s` from
integer orders `k ≥ 1` (`NemytskiiNat`) to fractional orders `1 + θ` (`0 < θ < 1`) on `H²`
and to all real Sobolev orders `s ≥ 2` with `g ∈ C^⌈s⌉₊(ℝ, ℝ)` (and `g ∈ C^∞(ℝ, ℝ)`).

## Main statements

* `Sobolev.CircleRealSobolev.exists_toRealContinuousMap_nemytskii`,
  `Sobolev.CircleRealSobolev.toRealContinuousMap_nemytskii`: for `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`,
  `nemytskii` realizes `g ∘ u` in `CircleRealSobolev s`.
* `Sobolev.CircleRealSobolev.inclusion_nemytskii`: Sobolev inclusion commutes with `nemytskii`.
* `Sobolev.CircleRealSobolev.exists_norm_nemytskii_le`: uniform closed-ball bounds on `H^s`.
* `Sobolev.CircleRealSobolev.continuous_nemytskii`: norm-to-norm continuity on `H^s`.
* `Sobolev.CircleRealSobolev.derivative_nemytskii`: distributional chain rule
  `derivative hts (nemytskii _ g u) = mul ht (nemytskii ht (deriv g) (inclusion _ u))
  (derivative hts u)` for `1 / 2 < t` and `t + 1 ≤ s`.
* `Sobolev.CircleRealSobolev.toRealContinuousMap_nemytskii_of_contDiff_top`,
  `Sobolev.CircleRealSobolev.exists_norm_nemytskii_le_of_contDiff_top`,
  `Sobolev.CircleRealSobolev.continuous_nemytskii_of_contDiff_top`,
  `Sobolev.CircleRealSobolev.derivative_nemytskii_of_contDiff_top`: smooth `C^∞` specializations.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, Section 3.
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real TauCeti Topology
open scoped ContDiff NNReal Sobolev.CircleRealSobolev

namespace Sobolev.CircleRealSobolev

variable {s t θ : ℝ}

/-! ### Fractional `H^{1 + θ}` and real `s ≥ 2` regularity -/

private def sobolevEvalConst (r : ℝ) : ℝ :=
  √(∑' n, CircleSobolev.weight (-(2 * r)) n)

private lemma sobolevEvalConst_nonneg (r : ℝ) : 0 ≤ sobolevEvalConst r :=
  Real.sqrt_nonneg _

private lemma abs_toRealContinuousMap_le {r : ℝ} (hr : 1 / 2 < r) (u : CircleRealSobolev r)
    (x : AddCircle (2 * π)) :
    |toRealContinuousMap hr u x| ≤ sobolevEvalConst r * ‖u‖ := by
  simpa only [sobolevEvalConst, Real.norm_eq_abs] using
    ((toRealContinuousMap hr u).norm_coe_le_norm x).trans (norm_toRealContinuousMap_le hr u)

private lemma half_lt_nat_of_one_le (k : ℕ) (hk : 1 ≤ k) : (1 / 2 : ℝ) < (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private theorem exists_bound_abs_on_Icc {h : ℝ → ℝ} (hh : Continuous h) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ M → |h y| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn : ContinuousOn h (Set.Icc (-M) M))
  refine ⟨max B 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hyI : y ∈ Set.Icc (-M) M := abs_le.1 hy
  exact (by simpa [Real.norm_eq_abs] using hB y hyI : |h y| ≤ B).trans (le_max_left _ _)

private theorem lipschitzWith_of_hasDerivAt_addCircle {f : C(AddCircle (2 * π), ℝ)} {f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f y) (f' x) x) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, |f' x| ≤ K) : LipschitzWith K.toNNReal f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  set k := round ((2 * π)⁻¹ * (x - y))
  have hk : ((k * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hy : ((y : ℝ) : AddCircle (2 * π)) = ((y + k * (2 * π) : ℝ) : AddCircle (2 * π)) := by
    rw [AddCircle.coe_add, hk, add_zero]
  have hdist : dist (x : AddCircle (2 * π)) y = |x - (y + k * (2 * π))| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, sub_add_eq_sub_sub]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ f z) (f' := f') (s := Set.univ)
    (fun z _ ↦ (hf z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hK z)
    (Set.mem_univ (y + k * (2 * π))) (Set.mem_univ x)
  simp only [Real.norm_eq_abs] at hmvt
  rw [← hy] at hmvt
  rw [Real.dist_eq, Real.coe_toNNReal K hK0, hdist]
  exact hmvt

private theorem exists_nemytskii_one_add_lift (hθ0 : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (Cθ : ℝ) (hCθ0 : 0 ≤ Cθ)
    (hCθ : ∀ (f : C(AddCircle (2 * π), ℝ)) {K : ℝ≥0}, LipschitzWith K f →
      ∀ b : CircleRealSobolev θ, ∃ w : CircleRealSobolev θ,
        inclusion hθ0.le w = mulContinuous f (inclusion hθ0.le b) ∧
        ‖w‖ ≤ Cθ * (‖f‖ + K) * ‖b‖)
    (u : CircleRealSobolev 2) :
    ∃ w : CircleRealSobolev (1 + θ),
      (∀ x : AddCircle (2 * π),
        toRealContinuousMap (by linarith) w x = h (toRealContinuousMap (by norm_num) u x)) ∧
      ∃ v : CircleRealSobolev θ,
        derivative (show θ + 1 ≤ 1 + θ by linarith) w = v ∧
        inclusion hθ0.le v =
          mulContinuous
            ⟨fun x ↦ deriv h (toRealContinuousMap (by norm_num) u x),
              (hh.continuous_deriv (by norm_num)).comp
                (toRealContinuousMap (by norm_num) u).continuous⟩
            (ofRealContinuousMap
              (toRealContinuousMap (by norm_num)
                (derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) u))) ∧
        (∀ M₂ : ℝ, 0 ≤ M₂ →
          (∀ y : ℝ, |y| ≤ sobolevEvalConst 2 * ‖u‖ →
            |deriv (deriv h) y| ≤ M₂) →
          ‖v‖ ≤ Cθ * (‖(⟨fun x ↦ deriv h (toRealContinuousMap (by norm_num) u x),
            (hh.continuous_deriv (by norm_num)).comp
              (toRealContinuousMap (by norm_num) u).continuous⟩ :
            C(AddCircle (2 * π), ℝ))‖ +
            M₂ * (sobolevEvalConst 1 * ‖u‖)) * ‖u‖) := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h2 : (1 / 2 : ℝ) < 2 := by norm_num
  have h1θ : (1 / 2 : ℝ) < 1 + θ := by linarith
  let u' := derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) u
  let f : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ deriv h (toRealContinuousMap h2 u x),
      (hh.continuous_deriv (by norm_num)).comp (toRealContinuousMap h2 u).continuous⟩
  let b₀ : C(AddCircle (2 * π), ℝ) := toRealContinuousMap h1 u'
  let gC : C(AddCircle (2 * π), ℝ) := f * b₀
  let F : C(AddCircle (2 * π), ℝ) :=
    ⟨fun x ↦ h (toRealContinuousMap h2 u x),
      hh.continuous.comp (toRealContinuousMap h2 u).continuous⟩
  have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (gC x) x := fun x ↦ by
    have hdu := hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) u x
    have hdh : HasDerivAt h (deriv h (toRealContinuousMap h2 u x))
        (toRealContinuousMap h2 u x) :=
      ((hh.differentiable (by positivity)).differentiableAt).hasDerivAt
    simpa only [Function.comp_def, F, gC, f, b₀, mul_apply, ContinuousMap.coe_mk]
      using hdh.comp x hdu
  have hflift : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f y)
      (deriv (deriv h) (toRealContinuousMap h2 u x) * b₀ x) x := fun x ↦ by
    have hdu := hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) u x
    have hdh' : HasDerivAt (deriv h) (deriv (deriv h) (toRealContinuousMap h2 u x))
        (toRealContinuousMap h2 u x) :=
      ((hh.deriv'.differentiable one_ne_zero).differentiableAt).hasDerivAt
    simpa only [Function.comp_def, f, b₀, ContinuousMap.coe_mk] using hdh'.comp x hdu
  have hlip_of (M₂ : ℝ) (hM₂0 : 0 ≤ M₂)
      (hM₂ : ∀ y : ℝ, |y| ≤ sobolevEvalConst 2 * ‖u‖ → |deriv (deriv h) y| ≤ M₂) :
      LipschitzWith (M₂ * (sobolevEvalConst 1 * ‖u‖)).toNNReal f := by
    refine lipschitzWith_of_hasDerivAt_addCircle hflift
      (mul_nonneg hM₂0 (mul_nonneg (sobolevEvalConst_nonneg 1) (norm_nonneg u))) fun x ↦ ?_
    have hu_x : |toRealContinuousMap h2 u x| ≤ sobolevEvalConst 2 * ‖u‖ :=
      abs_toRealContinuousMap_le h2 u x
    have hu'_x : |b₀ x| ≤ sobolevEvalConst 1 * ‖u‖ :=
      (abs_toRealContinuousMap_le h1 u' x).trans
        (mul_le_mul_of_nonneg_left (norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)
          (sobolevEvalConst_nonneg 1))
    rw [abs_mul]
    exact mul_le_mul (hM₂ _ hu_x) hu'_x (abs_nonneg _) hM₂0
  obtain ⟨M₂0, hM₂0_nn, hM₂0_bd⟩ :=
    exists_bound_abs_on_Icc (hh.deriv'.continuous_deriv le_rfl) (sobolevEvalConst 2 * ‖u‖)
  obtain ⟨v, hv_inc, _⟩ :=
    hCθ f (hlip_of M₂0 hM₂0_nn hM₂0_bd) (inclusion hθ1.le u')
  have hv_eq : inclusion hθ0.le v = mulContinuous f (ofRealContinuousMap b₀) := by
    rw [hv_inc, inclusion_inclusion, ofRealContinuousMap_toRealContinuousMap]
  have hgv : ofRealContinuousMap gC = inclusion hθ0.le v := by
    rw [hv_eq, mulContinuous_ofRealContinuousMap]
  obtain ⟨w₀, hFw₀, hdw₀, _⟩ :=
    exists_toRealContinuousMap_eq_and_derivative_eq_of_mem hθ0.le F gC hF v hgv
  let w : CircleRealSobolev (1 + θ) := castOrder (add_comm θ 1) w₀
  refine ⟨w, fun x ↦ ?_, v, ?_, hv_eq, fun M₂ hM₂0 hM₂ ↦ ?_⟩
  · rw [toRealContinuousMap_castOrder (add_comm θ 1) h1θ w₀]
    simp [hFw₀, F]
  · refine ext_coeff fun n ↦ ?_
    have hn := congrArg (fun a : CircleRealSobolev θ ↦ a.coeff n) hdw₀
    simpa [w, coeff_castOrder] using hn
  · obtain ⟨v', hv'_inc, hv'_norm⟩ :=
      hCθ f (hlip_of M₂ hM₂0 hM₂) (inclusion hθ1.le u')
    have hv_v' : v = v' := inclusion_injective hθ0.le (by
      rw [hv_eq, hv'_inc, inclusion_inclusion, ofRealContinuousMap_toRealContinuousMap])
    rw [hv_v']
    refine hv'_norm.trans ?_
    have hcoe : ((M₂ * (sobolevEvalConst 1 * ‖u‖)).toNNReal : ℝ) =
        M₂ * (sobolevEvalConst 1 * ‖u‖) :=
      Real.coe_toNNReal _ (mul_nonneg hM₂0 (mul_nonneg (sobolevEvalConst_nonneg 1) (norm_nonneg u)))
    have hb_norm : ‖inclusion hθ1.le u'‖ ≤ ‖u‖ :=
      (norm_inclusion_le hθ1.le u').trans
        (norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)
    have hpos : 0 ≤ Cθ * (‖f‖ + M₂ * (sobolevEvalConst 1 * ‖u‖)) :=
      mul_nonneg hCθ0 (add_nonneg (norm_nonneg f)
        (mul_nonneg hM₂0 (mul_nonneg (sobolevEvalConst_nonneg 1) (norm_nonneg u))))
    rw [hcoe]
    exact mul_le_mul_of_nonneg_left hb_norm hpos

private theorem exists_norm_nemytskii_one_add_le (hθ0 : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (Cθ : ℝ) (hCθ0 : 0 ≤ Cθ)
    (hCθ : ∀ (f : C(AddCircle (2 * π), ℝ)) {K : ℝ≥0}, LipschitzWith K f →
      ∀ b : CircleRealSobolev θ, ∃ w : CircleRealSobolev θ,
        inclusion hθ0.le w = mulContinuous f (inclusion hθ0.le b) ∧
        ‖w‖ ≤ Cθ * (‖f‖ + K) * ‖b‖) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev 2, ‖u‖ ≤ R →
      ‖nemytskii (show 1 / 2 < 1 + θ by linarith) h
        (inclusion (show 1 + θ ≤ 2 by linarith) u)‖ ≤ B := by
  have h1 : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) := half_lt_nat_of_one_le 1 le_rfl
  have h1θ : (1 / 2 : ℝ) < 1 + θ := by linarith
  have hK₁0 : 0 ≤ sobolevEvalConst 1 := sobolevEvalConst_nonneg 1
  obtain ⟨B₁, _, hB₁⟩ := exists_norm_nemytskii_le_nat (k := 1) le_rfl (hh.of_le (by norm_num)) R
  obtain ⟨Ch', hCh'0, hCh'⟩ :=
    norm_toRealContinuousMap_comp_le (by norm_num : (1 / 2 : ℝ) < 2)
      (hh.continuous_deriv (by norm_num)) R
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_abs_on_Icc (hh.deriv'.continuous_deriv le_rfl)
      (sobolevEvalConst 2 * max R 0)
  let B₀ : ℝ := Cθ * (Ch' + M₂ * (sobolevEvalConst 1 * max R 0)) * max R 0
  refine ⟨√(2 * B₁ ^ 2 + 2 * B₀ ^ 2), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
  obtain ⟨w, hw, v, hdw, _, hv_bd⟩ := exists_nemytskii_one_add_lift hθ0 hθ1 hh Cθ hCθ0 hCθ u
  have h1θ_eq : nemytskii h1θ h (inclusion (show 1 + θ ≤ 2 by linarith) u) = w := by
    refine nemytskii_eq_of_forall_toRealContinuousMap_apply h1θ fun x ↦ ?_
    rw [hw x, toRealContinuousMap_inclusion]
  rw [h1θ_eq]
  have huR : ‖u‖ ≤ max R 0 := hu.trans (le_max_left R 0)
  have hv_norm : ‖v‖ ≤ B₀ := by
    have hM₂u : ∀ y : ℝ, |y| ≤ sobolevEvalConst 2 * ‖u‖ → |deriv (deriv h) y| ≤ M₂ :=
      fun y hy ↦ hM₂ y (hy.trans (mul_le_mul_of_nonneg_left huR (sobolevEvalConst_nonneg 2)))
    refine (hv_bd M₂ hM₂0 hM₂u).trans ?_
    have hf_norm := hCh' u hu
    dsimp only [B₀]
    gcongr
  have hinc_w_norm : ‖inclusion (show θ ≤ 1 + θ by linarith) w‖ ≤ B₁ := by
    let u₁ : CircleRealSobolev (1 : ℕ) :=
      castOrder Nat.cast_one.symm (inclusion (show (1 : ℝ) ≤ 2 by norm_num) u)
    have h1u : castOrder Nat.cast_one.symm
        (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) w) = nemytskii h1 h u₁ := by
      refine (nemytskii_eq_of_forall_toRealContinuousMap_apply h1 fun x ↦ ?_).symm
      rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1, toRealContinuousMap_inclusion,
        hw x, toRealContinuousMap_castOrder Nat.cast_one.symm, toRealContinuousMap_inclusion]
    have hinc_le : ‖u₁‖ ≤ R := by
      simpa only [u₁, norm_castOrder] using (norm_inclusion_le _ u).trans hu
    calc
      ‖inclusion (show θ ≤ 1 + θ by linarith) w‖
        = ‖inclusion hθ1.le (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) w)‖ := by
          rw [inclusion_inclusion]
      _ ≤ ‖inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) w‖ := norm_inclusion_le hθ1.le _
      _ = ‖castOrder Nat.cast_one.symm (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) w)‖ :=
          (norm_castOrder _ _).symm
      _ ≤ B₁ := h1u ▸ hB₁ u₁ hinc_le
  have hsq := norm_sq_le_of_derivative (show θ + 1 = 1 + θ by ring) w
  rw [hdw] at hsq
  have hsq_le : ‖w‖ ^ 2 ≤ 2 * B₁ ^ 2 + 2 * B₀ ^ 2 := by
    have h1_sq : ‖inclusion (show θ ≤ 1 + θ by linarith) w‖ ^ 2 ≤ B₁ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hinc_w_norm 2
    have h2_sq : ‖v‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
    calc ‖w‖ ^ 2 ≤ _ := hsq
      _ ≤ 2 * B₁ ^ 2 + 2 * B₀ ^ 2 := by gcongr
  rw [← Real.sqrt_sq (norm_nonneg w)]
  exact Real.sqrt_le_sqrt hsq_le

private theorem continuous_nemytskii_one_add (hθ0 : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (Cθ : ℝ) (hCθ0 : 0 ≤ Cθ)
    (hCθ : ∀ (f : C(AddCircle (2 * π), ℝ)) {K : ℝ≥0}, LipschitzWith K f →
      ∀ b : CircleRealSobolev θ, ∃ w : CircleRealSobolev θ,
        inclusion hθ0.le w = mulContinuous f (inclusion hθ0.le b) ∧
        ‖w‖ ≤ Cθ * (‖f‖ + K) * ‖b‖) :
    Continuous (fun u : CircleRealSobolev 2 ↦
      nemytskii (show 1 / 2 < 1 + θ by linarith) h
        (inclusion (show 1 + θ ≤ 2 by linarith) u)) := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h1N : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) := half_lt_nat_of_one_le 1 le_rfl
  have h2 : (1 / 2 : ℝ) < 2 := by norm_num
  have h1θ : (1 / 2 : ℝ) < 1 + θ := by linarith
  have hK₁0 : 0 ≤ sobolevEvalConst 1 := sobolevEvalConst_nonneg 1
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_one : Continuous (nemytskii h1N h) :=
    continuous_nemytskii_nat (k := 1) le_rfl (hh.of_le (by norm_num))
  have hcont_one' : Continuous (fun v : CircleRealSobolev 2 ↦
      nemytskii h1N h
        (castOrder Nat.cast_one.symm (inclusion (show (1 : ℝ) ≤ 2 by norm_num) v))) :=
    hcont_one.comp ((continuous_castOrder Nat.cast_one.symm).comp
      (inclusion (show (1 : ℝ) ≤ 2 by norm_num)).continuous)
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.continuousAt_iff.1 hcont_one'.continuousAt (ε / 2)
    (by positivity)
  set M : ℝ := sobolevEvalConst 2 * (‖u‖ + 1)
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_abs_on_Icc (hh.continuous_deriv (by norm_num)) M
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_abs_on_Icc (hh.deriv'.continuous_deriv le_rfl) M
  let u' := derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) u
  have hlip_u_bd : 0 ≤ M₂ * (sobolevEvalConst 1 * ‖u‖) :=
    mul_nonneg hM₂0 (mul_nonneg hK₁0 (norm_nonneg u))
  let C_u : ℝ := (Cθ + 1) * (M₁ + M₂ * (sobolevEvalConst 1 * ‖u‖) + 1)
  have hC_u_pos : 0 < C_u := by positivity
  let C_d : ℝ := Cθ * (‖u‖ + 1)
  have hC_d_nonneg : 0 ≤ C_d := mul_nonneg hCθ0 (by positivity)
  let η_f : ℝ := ε / (12 * (C_d + 1))
  have hη_f : 0 < η_f := by positivity
  let η_d : ℝ := η_f / (1 + sobolevEvalConst 1 * (‖u‖ + 1))
  have hη_d : 0 < η_d := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    norm_toRealContinuousMap_sub_comp_tendsto_zero h2 (hh.continuous_deriv (by norm_num)) u hη_f
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
    norm_toRealContinuousMap_sub_comp_tendsto_zero h2 (hh.deriv'.continuous_deriv le_rfl) u hη_d
  let δ₃ : ℝ := min 1 (min (η_f / (sobolevEvalConst 1 * (M₂ + 1) + 1)) (ε / (5 * C_u)))
  have hδ₃ : 0 < δ₃ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨min δ₀ (min δ₁ (min δ₂ δ₃)), lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
    fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv0 : dist v u < δ₀ := by
    rw [dist_eq_norm]
    exact hv.trans_le (min_le_left _ _)
  have hvδ₁ : ‖v - u‖ ≤ δ₁ :=
    (hv.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hvδ₂ : ‖v - u‖ ≤ δ₂ :=
    ((hv.le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hvδ₃ : ‖v - u‖ ≤ δ₃ :=
    ((hv.le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hv1 : ‖v - u‖ ≤ 1 := hvδ₃.trans (min_le_left _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := add_comm _ _
  obtain ⟨wu, hwu, vu, hdwu, hvu_eq, _⟩ :=
    exists_nemytskii_one_add_lift hθ0 hθ1 hh Cθ hCθ0 hCθ u
  obtain ⟨wv, hwv, vv, hdwv, hvv_eq, _⟩ :=
    exists_nemytskii_one_add_lift hθ0 hθ1 hh Cθ hCθ0 hCθ v
  have hnu : nemytskii h1θ h (inclusion (show 1 + θ ≤ 2 by linarith) u) = wu :=
    nemytskii_eq_of_forall_toRealContinuousMap_apply h1θ fun x ↦ by
      rw [hwu x, toRealContinuousMap_inclusion]
  have hnv : nemytskii h1θ h (inclusion (show 1 + θ ≤ 2 by linarith) v) = wv :=
    nemytskii_eq_of_forall_toRealContinuousMap_apply h1θ fun x ↦ by
      rw [hwv x, toRealContinuousMap_inclusion]
  rw [hnu, hnv]
  have hinc_lt : ‖inclusion (show θ ≤ 1 + θ by linarith) (wv - wu)‖ < ε / 2 := by
    have h1u : castOrder Nat.cast_one.symm
        (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) wu) = nemytskii h1N h
          (castOrder Nat.cast_one.symm (inclusion (show (1 : ℝ) ≤ 2 by norm_num) u)) :=
      (nemytskii_eq_of_forall_toRealContinuousMap_apply h1N fun x ↦ by
        rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1N, toRealContinuousMap_inclusion,
          hwu x, toRealContinuousMap_castOrder Nat.cast_one.symm,
          toRealContinuousMap_inclusion]).symm
    have h1v : castOrder Nat.cast_one.symm
        (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) wv) = nemytskii h1N h
          (castOrder Nat.cast_one.symm (inclusion (show (1 : ℝ) ≤ 2 by norm_num) v)) :=
      (nemytskii_eq_of_forall_toRealContinuousMap_apply h1N fun x ↦ by
        rw [toRealContinuousMap_castOrder Nat.cast_one.symm h1N, toRealContinuousMap_inclusion,
          hwv x, toRealContinuousMap_castOrder Nat.cast_one.symm,
          toRealContinuousMap_inclusion]).symm
    have hcomp := hδ₀_spec hv0
    rw [dist_eq_norm, ← h1u, ← h1v, ← castOrder_sub, norm_castOrder, ← map_sub] at hcomp
    calc
      ‖inclusion (show θ ≤ 1 + θ by linarith) (wv - wu)‖
        = ‖inclusion hθ1.le (inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) (wv - wu))‖ := by
          rw [inclusion_inclusion]
      _ ≤ ‖inclusion (show (1 : ℝ) ≤ 1 + θ by linarith) (wv - wu)‖ :=
          norm_inclusion_le hθ1.le _
      _ < ε / 2 := hcomp
  have hder_lt : ‖vv - vu‖ < ε / 2 := by
    let v' := derivative (show (1 : ℝ) + 1 ≤ 2 by norm_num) v
    let fu : C(AddCircle (2 * π), ℝ) :=
      ⟨fun x ↦ deriv h (toRealContinuousMap h2 u x),
        (hh.continuous_deriv (by norm_num)).comp (toRealContinuousMap h2 u).continuous⟩
    let fv : C(AddCircle (2 * π), ℝ) :=
      ⟨fun x ↦ deriv h (toRealContinuousMap h2 v x),
        (hh.continuous_deriv (by norm_num)).comp (toRealContinuousMap h2 v).continuous⟩
    let bu : C(AddCircle (2 * π), ℝ) := toRealContinuousMap h1 u'
    let bv : C(AddCircle (2 * π), ℝ) := toRealContinuousMap h1 v'
    have hux (x : AddCircle (2 * π)) : |toRealContinuousMap h2 u x| ≤ M :=
      (abs_toRealContinuousMap_le h2 u x).trans
        (mul_le_mul_of_nonneg_left (by linarith) (sobolevEvalConst_nonneg 2))
    have hflift_u : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ fu y)
        (deriv (deriv h) (toRealContinuousMap h2 u x) * bu x) x := fun x ↦ by
      have hdu := hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) u x
      have hdh' : HasDerivAt (deriv h) (deriv (deriv h) (toRealContinuousMap h2 u x))
          (toRealContinuousMap h2 u x) :=
        ((hh.deriv'.differentiable one_ne_zero).differentiableAt).hasDerivAt
      simpa only [Function.comp_def, fu, bu, ContinuousMap.coe_mk] using hdh'.comp x hdu
    have hlip_u : LipschitzWith (M₂ * (sobolevEvalConst 1 * ‖u‖)).toNNReal fu := by
      refine lipschitzWith_of_hasDerivAt_addCircle hflift_u hlip_u_bd fun x ↦ ?_
      have hbu_x : |bu x| ≤ sobolevEvalConst 1 * ‖u‖ :=
        (abs_toRealContinuousMap_le h1 u' x).trans
          (mul_le_mul_of_nonneg_left (norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) u)
            hK₁0)
      rw [abs_mul]
      exact mul_le_mul (hM₂ _ (hux _)) hbu_x (abs_nonneg _) hM₂0
    have hflift_diff : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (fv - fu) y)
        (deriv (deriv h) (toRealContinuousMap h2 v x) * bv x -
          deriv (deriv h) (toRealContinuousMap h2 u x) * bu x) x := fun x ↦ by
      have hdv := ((hh.deriv'.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp x
        (hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) v x))
      have hdu := ((hh.deriv'.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp x
        (hasDerivAt_toRealContinuousMap h1 (show (1 : ℝ) + 1 ≤ 2 by norm_num) u x))
      convert hdv.sub hdu using 1
      funext y
      rfl
    have hlip_diff_bd : ∀ x : ℝ,
        |deriv (deriv h) (toRealContinuousMap h2 v x) * bv x -
          deriv (deriv h) (toRealContinuousMap h2 u x) * bu x| ≤ 2 * η_f := fun x ↦ by
      have hbx : |bv x| ≤ sobolevEvalConst 1 * (‖u‖ + 1) :=
        (abs_toRealContinuousMap_le h1 v' x).trans (mul_le_mul_of_nonneg_left
          ((norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) v).trans hv_norm) hK₁0)
      have hbdiff : |bv x - bu x| ≤ sobolevEvalConst 1 * ‖v - u‖ := by
        have hx := abs_toRealContinuousMap_le h1 (v' - u') x
        have heq : toRealContinuousMap h1 (v' - u') x = bv x - bu x := by simp [bv, bu]
        rw [heq] at hx
        have hdv' : ‖v' - u'‖ ≤ ‖v - u‖ := by
          simpa only [v', u', ← map_sub] using
            norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) (v - u)
        exact hx.trans (mul_le_mul_of_nonneg_left hdv' hK₁0)
      have hddh_diff :
          |deriv (deriv h) (toRealContinuousMap h2 v x) -
            deriv (deriv h) (toRealContinuousMap h2 u x)| ≤ η_d := by
        let ddf : C(AddCircle (2 * π), ℝ) :=
          ⟨fun y ↦ deriv (deriv h) (toRealContinuousMap h2 v y) -
              deriv (deriv h) (toRealContinuousMap h2 u y),
            ((hh.deriv'.continuous_deriv le_rfl).comp (toRealContinuousMap h2 v).continuous).sub
              ((hh.deriv'.continuous_deriv le_rfl).comp (toRealContinuousMap h2 u).continuous)⟩
        have h1' := (ddf.norm_coe_le_norm x).trans (hδ₂_spec v hvδ₂)
        simpa only [ddf, ContinuousMap.coe_mk, Real.norm_eq_abs] using h1'
      have hdecomp :
          deriv (deriv h) (toRealContinuousMap h2 v x) * bv x -
            deriv (deriv h) (toRealContinuousMap h2 u x) * bu x =
            (deriv (deriv h) (toRealContinuousMap h2 v x) -
              deriv (deriv h) (toRealContinuousMap h2 u x)) * bv x +
            deriv (deriv h) (toRealContinuousMap h2 u x) * (bv x - bu x) := by
        ring
      have hv_diff_le : ‖v - u‖ ≤ η_f / (sobolevEvalConst 1 * (M₂ + 1) + 1) :=
        hvδ₃.trans (min_le_right _ _ |>.trans (min_le_left _ _))
      have hterm_b : η_d * (sobolevEvalConst 1 * (‖u‖ + 1)) ≤ η_f := by
        dsimp only [η_d]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hη_f.le
      have hterm_c : M₂ * (sobolevEvalConst 1 * ‖v - u‖) ≤ η_f := by
        have h1' : M₂ * (sobolevEvalConst 1 * ‖v - u‖) ≤
            (sobolevEvalConst 1 * (M₂ + 1) + 1) * ‖v - u‖ := by
          have hk0 : 0 ≤ sobolevEvalConst 1 * ‖v - u‖ := mul_nonneg hK₁0 (norm_nonneg _)
          have hm : M₂ * (sobolevEvalConst 1 * ‖v - u‖) ≤
              (M₂ + 1) * (sobolevEvalConst 1 * ‖v - u‖) :=
            mul_le_mul_of_nonneg_right (by linarith) hk0
          have hk1 : (M₂ + 1) * sobolevEvalConst 1 ≤ sobolevEvalConst 1 * (M₂ + 1) + 1 := by
            linarith
          calc
            M₂ * (sobolevEvalConst 1 * ‖v - u‖) ≤ (M₂ + 1) * sobolevEvalConst 1 * ‖v - u‖ := by
              linarith
            _ ≤ (sobolevEvalConst 1 * (M₂ + 1) + 1) * ‖v - u‖ :=
              mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
        have h2' : (sobolevEvalConst 1 * (M₂ + 1) + 1) * ‖v - u‖ ≤ η_f := by
          have hpos : 0 ≤ sobolevEvalConst 1 * (M₂ + 1) + 1 :=
            add_nonneg (mul_nonneg hK₁0 (by linarith)) zero_le_one
          have hne : sobolevEvalConst 1 * (M₂ + 1) + 1 ≠ 0 := by
            have := mul_nonneg hK₁0 (show 0 ≤ M₂ + 1 by linarith)
            linarith
          calc
            (sobolevEvalConst 1 * (M₂ + 1) + 1) * ‖v - u‖
              ≤ (sobolevEvalConst 1 * (M₂ + 1) + 1) *
                  (η_f / (sobolevEvalConst 1 * (M₂ + 1) + 1)) :=
                mul_le_mul_of_nonneg_left hv_diff_le hpos
            _ = η_f := by field_simp [hne]
        exact h1'.trans h2'
      rw [hdecomp]
      calc
        |_ + _|
          ≤ |deriv (deriv h) (toRealContinuousMap h2 v x) -
              deriv (deriv h) (toRealContinuousMap h2 u x)| * |bv x| +
            |deriv (deriv h) (toRealContinuousMap h2 u x)| * |bv x - bu x| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ η_d * (sobolevEvalConst 1 * (‖u‖ + 1)) + M₂ * (sobolevEvalConst 1 * ‖v - u‖) := by
            gcongr
            exact hM₂ _ (hux _)
        _ ≤ η_f + η_f := add_le_add hterm_b hterm_c
        _ = 2 * η_f := by ring
    have hlip_diff : LipschitzWith (2 * η_f).toNNReal (fv - fu) :=
      lipschitzWith_of_hasDerivAt_addCircle hflift_diff (by positivity) hlip_diff_bd
    obtain ⟨w_diff, hw_diff_inc, hw_diff_norm⟩ := hCθ (fv - fu) hlip_diff (inclusion hθ1.le v')
    obtain ⟨w_u, hw_u_inc, hw_u_norm⟩ := hCθ fu hlip_u (inclusion hθ1.le (v' - u'))
    have hvv_vu : vv - vu = w_diff + w_u := by
      refine inclusion_injective hθ0.le ?_
      rw [map_sub, map_add, hvv_eq, hvu_eq, hw_diff_inc, hw_u_inc,
        ofRealContinuousMap_toRealContinuousMap, ofRealContinuousMap_toRealContinuousMap,
        inclusion_inclusion, inclusion_inclusion]
      change mulContinuous fv (inclusion (show (0 : ℝ) ≤ 1 by norm_num) v') -
          mulContinuous fu (inclusion (show (0 : ℝ) ≤ 1 by norm_num) u') =
        mulContinuous (fv - fu) (inclusion (show (0 : ℝ) ≤ 1 by norm_num) v') +
          mulContinuous fu (inclusion (show (0 : ℝ) ≤ 1 by norm_num) (v' - u'))
      rw [map_sub, sub_apply, map_sub, map_sub]
      abel
    have hnorm_diff : ‖w_diff‖ ≤ ε / 4 := by
      have hf_diff : ‖fv - fu‖ ≤ η_f := hδ₁_spec v hvδ₁
      have hcoe : ((2 * η_f).toNNReal : ℝ) = 2 * η_f := Real.coe_toNNReal _ (by positivity)
      have hbv : ‖inclusion hθ1.le v'‖ ≤ ‖u‖ + 1 :=
        (norm_inclusion_le hθ1.le v').trans
          ((norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) v).trans hv_norm)
      have hfrac : 3 * C_d * η_f ≤ ε / 4 := by
        dsimp only [η_f]
        have heq : 3 * C_d * (ε / (12 * (C_d + 1))) = (C_d / (C_d + 1)) * (ε / 4) := by
          field_simp [show C_d + 1 ≠ 0 by linarith]
          ring
        have hle1 : C_d / (C_d + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        rw [heq]
        calc
          (C_d / (C_d + 1)) * (ε / 4) ≤ 1 * (ε / 4) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = ε / 4 := _root_.one_mul _
      calc
        ‖w_diff‖ ≤ Cθ * (‖fv - fu‖ + (2 * η_f).toNNReal) * ‖inclusion hθ1.le v'‖ := hw_diff_norm
        _ ≤ Cθ * (η_f + 2 * η_f) * (‖u‖ + 1) := by
            rw [hcoe]
            gcongr
        _ = 3 * C_d * η_f := by dsimp only [C_d]; ring
        _ ≤ ε / 4 := hfrac
    have hnorm_u : ‖w_u‖ < ε / 4 := by
      have hfu_norm : ‖fu‖ ≤ M₁ := by
        rw [ContinuousMap.norm_le _ hM₁0]
        intro x
        simpa [fu, Real.norm_eq_abs] using hM₁ _ (hux x)
      have hcoe : ((M₂ * (sobolevEvalConst 1 * ‖u‖)).toNNReal : ℝ) =
          M₂ * (sobolevEvalConst 1 * ‖u‖) :=
        Real.coe_toNNReal _ hlip_u_bd
      have hbdiff : ‖inclusion hθ1.le (v' - u')‖ ≤ ‖v - u‖ := by
        have h1' : ‖inclusion hθ1.le (v' - u')‖ ≤ ‖v' - u'‖ := norm_inclusion_le hθ1.le _
        have h2' : ‖v' - u'‖ ≤ ‖v - u‖ := by
          simpa only [v', u', ← map_sub] using
            norm_derivative_le (show (1 : ℝ) + 1 ≤ 2 by norm_num) (v - u)
        exact h1'.trans h2'
      have hv_eps : ‖v - u‖ ≤ ε / (5 * C_u) :=
        hvδ₃.trans (min_le_right _ _ |>.trans (min_le_right _ _))
      have hle_wu : ‖w_u‖ ≤ ε / 5 := by
        have h1' : Cθ * (‖fu‖ + M₂ * (sobolevEvalConst 1 * ‖u‖)) ≤
            (Cθ + 1) * (M₁ + M₂ * (sobolevEvalConst 1 * ‖u‖) + 1) := by
          have ha : Cθ ≤ Cθ + 1 := by linarith
          have hb : ‖fu‖ + M₂ * (sobolevEvalConst 1 * ‖u‖) ≤
              M₁ + M₂ * (sobolevEvalConst 1 * ‖u‖) + 1 := by linarith
          exact mul_le_mul ha hb (add_nonneg (norm_nonneg _) hlip_u_bd) (by linarith)
        calc
          ‖w_u‖ ≤ Cθ * (‖fu‖ + (M₂ * (sobolevEvalConst 1 * ‖u‖)).toNNReal) *
              ‖inclusion hθ1.le (v' - u')‖ := hw_u_norm
          _ ≤ (Cθ + 1) * (M₁ + M₂ * (sobolevEvalConst 1 * ‖u‖) + 1) * ‖v - u‖ := by
              rw [hcoe]
              exact mul_le_mul h1' hbdiff (norm_nonneg _) (by positivity)
          _ = C_u * ‖v - u‖ := rfl
          _ ≤ C_u * (ε / (5 * C_u)) := mul_le_mul_of_nonneg_left hv_eps hC_u_pos.le
          _ = ε / 5 := by field_simp [hC_u_pos.ne']
      linarith
    rw [hvv_vu]
    exact (norm_add_le w_diff w_u).trans_lt (by linarith)
  have hsq := norm_sq_le_of_derivative (show θ + 1 = 1 + θ by ring) (wv - wu)
  have hsq_der : derivative (show θ + 1 ≤ 1 + θ by linarith) (wv - wu) = vv - vu := by
    rw [map_sub, hdwv, hdwu]
  rw [hsq_der] at hsq
  have hlt : ‖wv - wu‖ ^ 2 < ε ^ 2 := by
    calc ‖wv - wu‖ ^ 2 ≤ _ := hsq
      _ < 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 := by gcongr
      _ = ε ^ 2 := by ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private theorem exists_nemytskii_one_add (hθ0 : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) :
    (∀ u : CircleRealSobolev 2, ∃ w : CircleRealSobolev (1 + θ),
      ∀ x : AddCircle (2 * π),
        toRealContinuousMap (by linarith) w x = h (toRealContinuousMap (by norm_num) u x)) ∧
    (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev 2, ‖u‖ ≤ R →
      ‖nemytskii (show 1 / 2 < 1 + θ by linarith) h
        (inclusion (show 1 + θ ≤ 2 by linarith) u)‖ ≤ B) ∧
    Continuous (fun u : CircleRealSobolev 2 ↦
      nemytskii (show 1 / 2 < 1 + θ by linarith) h
        (inclusion (show 1 + θ ≤ 2 by linarith) u)) := by
  obtain ⟨Cθ, hCθ0, hCθ⟩ := exists_inclusion_eq_mulContinuous_of_lipschitzWith hθ0 hθ1
  exact ⟨fun u ↦ let ⟨w, hw, _⟩ :=
      exists_nemytskii_one_add_lift hθ0 hθ1 hh Cθ hCθ0 hCθ u; ⟨w, hw⟩,
    exists_norm_nemytskii_one_add_le hθ0 hθ1 hh Cθ hCθ0 hCθ,
    continuous_nemytskii_one_add hθ0 hθ1 hh Cθ hCθ0 hCθ⟩

private lemma half_lt_nat_add_theta (hθ0 : 0 < θ) (j : ℕ) (hj : 1 ≤ j) :
    (1 / 2 : ℝ) < (j : ℝ) + θ := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

private lemma half_lt_max_two_nat_add_theta (j : ℕ) (θ : ℝ) :
    (1 / 2 : ℝ) < max 2 ((j : ℝ) + θ) :=
  lt_of_lt_of_le (by norm_num) (le_max_left 2 _)

private theorem aux_frac_reg (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℕ) (hj : 1 ≤ j) :
    ∀ {h : ℝ → ℝ}, ContDiff ℝ (j + 1) h →
      (∀ u : CircleRealSobolev (max 2 ((j : ℝ) + θ)),
        ∃ w : CircleRealSobolev ((j : ℝ) + θ), ∀ x : AddCircle (2 * π),
          toRealContinuousMap (half_lt_nat_add_theta hθ0 j hj) w x =
            h (toRealContinuousMap (half_lt_max_two_nat_add_theta j θ) u x)) ∧
      (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev (max 2 ((j : ℝ) + θ)), ‖u‖ ≤ R →
        ‖nemytskii (half_lt_nat_add_theta hθ0 j hj) h
          (inclusion (le_max_right 2 ((j : ℝ) + θ)) u)‖ ≤ B) ∧
      Continuous (fun u : CircleRealSobolev (max 2 ((j : ℝ) + θ)) ↦
        nemytskii (half_lt_nat_add_theta hθ0 j hj) h
          (inclusion (le_max_right 2 ((j : ℝ) + θ)) u)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro h hh
    have hmax : max 2 (((1 : ℕ) : ℝ) + θ) = 2 := by
      push_cast
      exact max_eq_left (by linarith)
    have h1θ : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) + θ := half_lt_nat_add_theta hθ0 1 le_rfl
    have hh2 : ContDiff ℝ 2 h := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hh
    have hbase := exists_nemytskii_one_add hθ0 hθ1 hh2
    let hcast_eq : (1 : ℝ) + θ = ((1 : ℕ) : ℝ) + θ := by push_cast; rfl
    refine ⟨fun u ↦ ?_, fun R ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hbase.1 (castOrder hmax u)
      refine ⟨castOrder hcast_eq w, fun x ↦ ?_⟩
      rw [toRealContinuousMap_castOrder hcast_eq h1θ w, hw x, toRealContinuousMap_castOrder hmax]
    · obtain ⟨B, hB0, hB⟩ := hbase.2.1 R
      refine ⟨B, hB0, fun u hu ↦ ?_⟩
      have hu' : ‖castOrder hmax u‖ ≤ R := by simpa [norm_castOrder] using hu
      have hex' : ∃ w, ∀ x : AddCircle (2 * π),
          toRealContinuousMap (show 1 / 2 < 1 + θ by linarith) w x =
            h (toRealContinuousMap (show 1 / 2 < 1 + θ by linarith)
              (inclusion (show 1 + θ ≤ 2 by linarith) (castOrder hmax u)) x) := by
        obtain ⟨w₀, hw₀⟩ := hbase.1 (castOrder hmax u)
        exact ⟨w₀, fun x ↦ by rw [hw₀ x, toRealContinuousMap_inclusion]⟩
      have heq : nemytskii h1θ h (inclusion (le_max_right 2 (((1 : ℕ) : ℝ) + θ)) u) =
          castOrder hcast_eq
            (nemytskii (by linarith) h (inclusion (by linarith) (castOrder hmax u))) := by
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply h1θ fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hcast_eq h1θ,
          toRealContinuousMap_nemytskii_of_exists (by linarith) hex' x,
          toRealContinuousMap_inclusion, toRealContinuousMap_inclusion,
          toRealContinuousMap_castOrder hmax]
      rw [heq, norm_castOrder]
      exact hB (castOrder hmax u) hu'
    · have heq : (fun u : CircleRealSobolev (max 2 (((1 : ℕ) : ℝ) + θ)) ↦
          nemytskii h1θ h (inclusion (le_max_right 2 (((1 : ℕ) : ℝ) + θ)) u)) =
          fun u ↦ castOrder hcast_eq
            (nemytskii (by linarith) h (inclusion (by linarith) (castOrder hmax u))) := by
        funext u
        have hex' : ∃ w, ∀ x : AddCircle (2 * π),
            toRealContinuousMap (show 1 / 2 < 1 + θ by linarith) w x =
              h (toRealContinuousMap (show 1 / 2 < 1 + θ by linarith)
                (inclusion (show 1 + θ ≤ 2 by linarith) (castOrder hmax u)) x) := by
          obtain ⟨w₀, hw₀⟩ := hbase.1 (castOrder hmax u)
          exact ⟨w₀, fun x ↦ by rw [hw₀ x, toRealContinuousMap_inclusion]⟩
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply h1θ fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hcast_eq h1θ,
          toRealContinuousMap_nemytskii_of_exists (by linarith) hex' x,
          toRealContinuousMap_inclusion, toRealContinuousMap_inclusion,
          toRealContinuousMap_castOrder hmax]
      rw [heq]
      exact (continuous_castOrder hcast_eq).comp
        (hbase.2.2.comp (continuous_castOrder hmax))
  | succ j hj ih =>
    intro h hh
    have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj_half : (1 / 2 : ℝ) < (j : ℝ) + θ := half_lt_nat_add_theta hθ0 j hj
    have hj1_half : (1 / 2 : ℝ) < ((j + 1 : ℕ) : ℝ) + θ :=
      half_lt_nat_add_theta hθ0 (j + 1) (by omega)
    have hmax1_half : (1 / 2 : ℝ) < max 2 (((j + 1 : ℕ) : ℝ) + θ) :=
      half_lt_max_two_nat_add_theta (j + 1) θ
    have hmax_eq : max 2 (((j + 1 : ℕ) : ℝ) + θ) = ((j + 1 : ℕ) : ℝ) + θ := by
      push_cast
      exact max_eq_right (by linarith)
    have hmax_step : max 2 ((j : ℝ) + θ) ≤ max 2 (((j + 1 : ℕ) : ℝ) + θ) := by
      push_cast
      exact max_le_max_left 2 (by linarith)
    have hj_der_le : ((j : ℝ) + θ) + 1 ≤ max 2 (((j + 1 : ℕ) : ℝ) + θ) := by
      rw [hmax_eq]
      push_cast
      linarith
    have hj_eq : ((j : ℝ) + θ) + 1 = ((j + 1 : ℕ) : ℝ) + θ := by push_cast; ring
    have hh_prev : ContDiff ℝ (j + 1) h := hh.of_le (by exact_mod_cast Nat.le_succ (j + 1))
    have hdh : ContDiff ℝ (j + 1) (deriv h) := hh.deriv'
    obtain ⟨_, hbd_prev, hcont_prev⟩ := ih hh_prev
    obtain ⟨hmem_dh, hbd_dh, hcont_dh⟩ := ih hdh
    have hlift (u : CircleRealSobolev (max 2 (((j + 1 : ℕ) : ℝ) + θ))) :
        ∃ w : CircleRealSobolev (((j + 1 : ℕ) : ℝ) + θ),
          (∀ x : AddCircle (2 * π),
            toRealContinuousMap hj1_half w x =
              h (toRealContinuousMap hmax1_half u x)) ∧
          derivative (by push_cast; linarith : ((j : ℝ) + θ) + 1 ≤ ((j + 1 : ℕ) : ℝ) + θ) w =
            mul hj_half
              (nemytskii hj_half (deriv h)
                (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step u)))
              (derivative hj_der_le u) ∧
          ‖w‖ ^ 2 ≤ ‖(⟨fun x ↦ h (toRealContinuousMap hmax1_half u x),
            hh.continuous.comp (toRealContinuousMap hmax1_half u).continuous⟩ :
            C(AddCircle (2 * π), ℝ))‖ ^ 2 +
            4 * ‖mul hj_half
              (nemytskii hj_half (deriv h)
                (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step u)))
              (derivative hj_der_le u)‖ ^ 2 := by
      let u_j := inclusion hmax_step u
      let u_inc := inclusion (le_max_right 2 ((j : ℝ) + θ)) u_j
      let v₁ := nemytskii hj_half (deriv h) u_inc
      let u' := derivative hj_der_le u
      let v := mul hj_half v₁ u'
      let F : C(AddCircle (2 * π), ℝ) :=
        ⟨fun x ↦ h (toRealContinuousMap hmax1_half u x),
          hh.continuous.comp (toRealContinuousMap hmax1_half u).continuous⟩
      let gC : C(AddCircle (2 * π), ℝ) := toRealContinuousMap hj_half v
      have hmem_inc : ∃ w, ∀ x : AddCircle (2 * π),
          toRealContinuousMap hj_half w x = deriv h (toRealContinuousMap hj_half u_inc x) := by
        obtain ⟨w', hw'⟩ := hmem_dh u_j
        refine ⟨w', fun x ↦ ?_⟩
        dsimp only [u_inc, u_j]
        rw [hw' x, toRealContinuousMap_inclusion, toRealContinuousMap_inclusion,
          toRealContinuousMap_inclusion]
      have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (gC x) x := fun x ↦ by
        have hd_u : HasDerivAt (fun y : ℝ ↦ toRealContinuousMap hmax1_half u y)
            (toRealContinuousMap hj_half u' x) x :=
          hasDerivAt_toRealContinuousMap hj_half hj_der_le u x
        have hd_h : HasDerivAt h (deriv h (toRealContinuousMap hmax1_half u x))
            (toRealContinuousMap hmax1_half u x) :=
          ((hh.differentiable (by positivity)).differentiableAt).hasDerivAt
        have hcomp := hd_h.comp x hd_u
        have hval : deriv h (toRealContinuousMap hmax1_half u x) *
            toRealContinuousMap hj_half u' x = gC x := by
          simp only [gC, v, toRealContinuousMap_mul, mul_apply]
          rw [toRealContinuousMap_nemytskii_of_exists hj_half hmem_inc]
          simp [u_inc, u_j]
        simpa only [Function.comp_def, F, ContinuousMap.coe_mk, hval] using hcomp
      have hgv : ofRealContinuousMap gC = inclusion (by positivity : 0 ≤ (j : ℝ) + θ) v := by
        rw [ofRealContinuousMap_toRealContinuousMap hj_half]
      obtain ⟨w₀, hFw₀, hdw₀, hnw₀⟩ :=
        exists_toRealContinuousMap_eq_and_derivative_eq_of_mem (by positivity : 0 ≤ (j : ℝ) + θ)
          F gC hF v hgv
      let w : CircleRealSobolev (((j + 1 : ℕ) : ℝ) + θ) := castOrder hj_eq w₀
      refine ⟨w, fun x ↦ ?_, ?_, ?_⟩
      · rw [toRealContinuousMap_castOrder hj_eq hj1_half w₀]
        simp [hFw₀, F]
      · refine ext_coeff fun n ↦ ?_
        have hn := congrArg (fun a : CircleRealSobolev ((j : ℝ) + θ) ↦ a.coeff n) hdw₀
        simpa [w, v, v₁, u_inc, u_j, u', coeff_castOrder] using hn
      · simpa [w, v, v₁, F, u_inc, u_j, u', norm_castOrder] using hnw₀
    refine ⟨fun u ↦ let ⟨w, hw, _, _⟩ := hlift u; ⟨w, hw⟩, fun R ↦ ?_, ?_⟩
    · obtain ⟨Ch, _, hCh⟩ := norm_toRealContinuousMap_comp_le hmax1_half hh.continuous R
      obtain ⟨Cdh, _, hCdh⟩ := hbd_dh R
      let Cm := ‖mul hj_half‖
      refine ⟨√(Ch ^ 2 + 4 * (Cm * Cdh * max R 0) ^ 2), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
      obtain ⟨w, hw, _, hwnorm⟩ := hlift u
      have hinc_u : nemytskii hj1_half h
          (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) u) = w := by
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply hj1_half fun x ↦ ?_
        rw [hw x, toRealContinuousMap_inclusion]
      rw [hinc_u]
      have hinc_le : ‖inclusion hmax_step u‖ ≤ R := (norm_inclusion_le hmax_step u).trans hu
      have hmul_le : ‖mul hj_half
          (nemytskii hj_half (deriv h)
            (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step u)))
          (derivative hj_der_le u)‖ ≤ Cm * Cdh * max R 0 := by
        have h1 := (mul hj_half).le_opNorm₂
          (nemytskii hj_half (deriv h)
            (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step u)))
          (derivative hj_der_le u)
        have h2 := hCdh (inclusion hmax_step u) hinc_le
        have h3 := (norm_derivative_le hj_der_le u).trans (hu.trans (le_max_left R 0))
        calc
          _ ≤ Cm * _ * _ := h1
          _ ≤ Cm * Cdh * max R 0 := by gcongr
      have hsq : ‖w‖ ^ 2 ≤ Ch ^ 2 + 4 * (Cm * Cdh * max R 0) ^ 2 := by
        have hhu := hCh u hu
        have hmul_sq : _ ^ 2 ≤ (Cm * Cdh * max R 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul_le 2
        calc ‖w‖ ^ 2 ≤ _ := hwnorm
          _ ≤ Ch ^ 2 + 4 * (Cm * Cdh * max R 0) ^ 2 := by gcongr
      rw [← Real.sqrt_sq (norm_nonneg w)]
      exact Real.sqrt_le_sqrt hsq
    · rw [continuous_iff_continuousAt]
      intro u
      have hinc_le : (j : ℝ) + θ ≤ ((j + 1 : ℕ) : ℝ) + θ := by push_cast; linarith
      have hder_le' : ((j : ℝ) + θ) + 1 ≤ ((j + 1 : ℕ) : ℝ) + θ := by push_cast; linarith
      have h_inc : Continuous fun v : CircleRealSobolev (max 2 (((j + 1 : ℕ) : ℝ) + θ)) ↦
          inclusion hinc_le (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v)) := by
        have heq : (fun v : CircleRealSobolev (max 2 (((j + 1 : ℕ) : ℝ) + θ)) ↦
            inclusion hinc_le (nemytskii hj1_half h
              (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v))) =
            fun v ↦ nemytskii hj_half h
              (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step v)) := by
          funext v
          obtain ⟨w, hw, _, _⟩ := hlift v
          refine (nemytskii_eq_of_forall_toRealContinuousMap_apply hj_half fun x ↦ ?_).symm
          have hv_eq : nemytskii hj1_half h
              (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v) = w :=
            nemytskii_eq_of_forall_toRealContinuousMap_apply hj1_half fun y ↦ by
              rw [hw y, toRealContinuousMap_inclusion]
          rw [hv_eq, toRealContinuousMap_inclusion, hw x, toRealContinuousMap_inclusion,
            toRealContinuousMap_inclusion]
        rw [heq]
        exact hcont_prev.comp (inclusion hmax_step).continuous
      have h_der : Continuous fun v : CircleRealSobolev (max 2 (((j + 1 : ℕ) : ℝ) + θ)) ↦
          derivative hder_le' (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v)) := by
        have heq : (fun v : CircleRealSobolev (max 2 (((j + 1 : ℕ) : ℝ) + θ)) ↦
            derivative hder_le' (nemytskii hj1_half h
              (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v))) =
            fun v ↦ mul hj_half
              (nemytskii hj_half (deriv h)
                (inclusion (le_max_right 2 ((j : ℝ) + θ)) (inclusion hmax_step v)))
              (derivative hj_der_le v) := by
          funext v
          obtain ⟨w, hw, hdw, _⟩ := hlift v
          have hv_eq : nemytskii hj1_half h
              (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v) = w :=
            nemytskii_eq_of_forall_toRealContinuousMap_apply hj1_half fun y ↦ by
              rw [hw y, toRealContinuousMap_inclusion]
          rw [hv_eq, hdw]
        rw [heq]
        exact (mul hj_half).continuous₂.comp₂
          (hcont_dh.comp (inclusion hmax_step).continuous) (derivative hj_der_le).continuous
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.1 h_inc.continuousAt (ε / 2)
        (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 h_der.continuousAt (ε / 2)
        (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {v} hv ↦ ?_⟩
      have hv1 := hδ₁_spec (hv.trans_le (min_le_left _ _))
      have hv2 := hδ₂_spec (hv.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hv1 hv2 ⊢
      have hsq := norm_sq_le_of_derivative hj_eq
        (nemytskii hj1_half h (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v) -
          nemytskii hj1_half h (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) u))
      rw [map_sub, map_sub] at hsq
      have h1_sq : 2 * ‖inclusion hinc_le
          (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v)) -
          inclusion hinc_le (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) u))‖ ^ 2 <
          2 * (ε / 2) ^ 2 := by gcongr
      have h2_sq : 2 * ‖derivative hder_le'
          (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v)) -
          derivative hder_le' (nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) u))‖ ^ 2 <
          2 * (ε / 2) ^ 2 := by gcongr
      have hlt : ‖nemytskii hj1_half h
          (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) v) -
          nemytskii hj1_half h
            (inclusion (le_max_right 2 (((j + 1 : ℕ) : ℝ) + θ)) u)‖ ^ 2 < ε ^ 2 := by
        linarith [hsq, h1_sq, h2_sq, show 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 = ε ^ 2 by ring]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private theorem aux_real_reg (hs2 : 2 ≤ s) {g : ℝ → ℝ} (hg : ContDiff ℝ ⌈s⌉₊ g) :
    (∀ u : CircleRealSobolev s, ∃ w : CircleRealSobolev s,
      ∀ x : AddCircle (2 * π),
        toRealContinuousMap (by linarith) w x = g (toRealContinuousMap (by linarith) u x)) ∧
    (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev s, ‖u‖ ≤ R →
      ‖nemytskii (by linarith) g u‖ ≤ B) ∧
    Continuous (nemytskii (show 1 / 2 < s by linarith) g) := by
  have hs_half : (1 / 2 : ℝ) < s := by linarith
  let k : ℕ := Nat.floor s
  have hk2 : 2 ≤ k := Nat.le_floor (by exact_mod_cast hs2)
  have hk1 : 1 ≤ k := by omega
  have hks : (k : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hsk1 : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
  by_cases hθ0 : s - (k : ℝ) = 0
  · have hsk : (k : ℝ) = s := by linarith
    have hceil : ⌈s⌉₊ = k := by rw [← hsk, Nat.ceil_natCast]
    have hg_k : ContDiff ℝ k g := hceil ▸ hg
    have hk_half : (1 / 2 : ℝ) < (k : ℝ) := half_lt_nat_of_one_le k hk1
    refine ⟨fun u ↦ ?_, fun R ↦ ?_, ?_⟩
    · refine ⟨castOrder hsk (nemytskii hk_half g (castOrder hsk.symm u)), fun x ↦ ?_⟩
      rw [toRealContinuousMap_castOrder hsk hs_half,
        toRealContinuousMap_nemytskii_nat hk1 hg_k (castOrder hsk.symm u) x,
        toRealContinuousMap_castOrder hsk.symm]
    · obtain ⟨B, hB0, hB⟩ := exists_norm_nemytskii_le_nat hk1 hg_k R
      refine ⟨B, hB0, fun u hu ↦ ?_⟩
      have heq : nemytskii hs_half g u =
          castOrder hsk (nemytskii hk_half g (castOrder hsk.symm u)) := by
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply hs_half fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hsk hs_half,
          toRealContinuousMap_nemytskii_nat hk1 hg_k (castOrder hsk.symm u) x,
          toRealContinuousMap_castOrder hsk.symm]
      rw [heq, norm_castOrder]
      exact hB (castOrder hsk.symm u) (by simpa [norm_castOrder] using hu)
    · have heq : nemytskii hs_half g =
          fun u ↦ castOrder hsk (nemytskii hk_half g (castOrder hsk.symm u)) := by
        funext u
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply hs_half fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hsk hs_half,
          toRealContinuousMap_nemytskii_nat hk1 hg_k (castOrder hsk.symm u) x,
          toRealContinuousMap_castOrder hsk.symm]
      rw [heq]
      exact (continuous_castOrder hsk).comp
        ((continuous_nemytskii_nat hk1 hg_k).comp (continuous_castOrder hsk.symm))
  · have hθ_pos : 0 < s - (k : ℝ) := lt_of_le_of_ne (sub_nonneg.2 hks) (Ne.symm hθ0)
    have hθ_lt : s - (k : ℝ) < 1 := by linarith
    have hceil : ⌈s⌉₊ = k + 1 := (Nat.ceil_eq_iff (by positivity : k + 1 ≠ 0)).2
      ⟨by simp; linarith, by push_cast; linarith⟩
    have hg_k1 : ContDiff ℝ (k + 1) g := by simpa [hceil] using hg
    have hfrac := aux_frac_reg hθ_pos hθ_lt k hk1 hg_k1
    have hmax : max 2 ((k : ℝ) + (s - k)) = s := by
      rw [add_sub_cancel]
      exact max_eq_right hs2
    have hks_eq : (k : ℝ) + (s - k) = s := add_sub_cancel _ _
    have hkt_half : (1 / 2 : ℝ) < (k : ℝ) + (s - k) :=
      half_lt_nat_add_theta hθ_pos k hk1
    refine ⟨fun u ↦ ?_, fun R ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hfrac.1 (castOrder hmax.symm u)
      refine ⟨castOrder hks_eq w, fun x ↦ ?_⟩
      rw [toRealContinuousMap_castOrder hks_eq hs_half w, hw x,
        toRealContinuousMap_castOrder hmax.symm]
    · obtain ⟨B, hB0, hB⟩ := hfrac.2.1 R
      refine ⟨B, hB0, fun u hu ↦ ?_⟩
      have hex' : ∃ w, ∀ x : AddCircle (2 * π),
          toRealContinuousMap hkt_half w x =
            g (toRealContinuousMap hkt_half
              (inclusion (le_max_right 2 ((k : ℝ) + (s - k))) (castOrder hmax.symm u)) x) := by
        obtain ⟨w₀, hw₀⟩ := hfrac.1 (castOrder hmax.symm u)
        exact ⟨w₀, fun x ↦ by rw [hw₀ x, toRealContinuousMap_inclusion]⟩
      have heq : nemytskii hs_half g u =
          castOrder hks_eq (nemytskii hkt_half g
            (inclusion (le_max_right 2 ((k : ℝ) + (s - k))) (castOrder hmax.symm u))) := by
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply hs_half fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hks_eq hs_half,
          toRealContinuousMap_nemytskii_of_exists hkt_half hex' x,
          toRealContinuousMap_inclusion, toRealContinuousMap_castOrder hmax.symm]
      rw [heq, norm_castOrder]
      exact hB (castOrder hmax.symm u) (by simpa [norm_castOrder] using hu)
    · have heq : nemytskii hs_half g =
          fun u ↦ castOrder hks_eq (nemytskii hkt_half g
            (inclusion (le_max_right 2 ((k : ℝ) + (s - k))) (castOrder hmax.symm u))) := by
        funext u
        have hex' : ∃ w, ∀ x : AddCircle (2 * π),
            toRealContinuousMap hkt_half w x =
              g (toRealContinuousMap hkt_half
                (inclusion (le_max_right 2 ((k : ℝ) + (s - k))) (castOrder hmax.symm u)) x) := by
          obtain ⟨w₀, hw₀⟩ := hfrac.1 (castOrder hmax.symm u)
          exact ⟨w₀, fun x ↦ by rw [hw₀ x, toRealContinuousMap_inclusion]⟩
        refine nemytskii_eq_of_forall_toRealContinuousMap_apply hs_half fun x ↦ ?_
        rw [toRealContinuousMap_castOrder hks_eq hs_half,
          toRealContinuousMap_nemytskii_of_exists hkt_half hex' x,
          toRealContinuousMap_inclusion, toRealContinuousMap_castOrder hmax.symm]
      rw [heq]
      exact (continuous_castOrder hks_eq).comp
        (hfrac.2.2.comp (continuous_castOrder hmax.symm))

/-- For every real order `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`, `g ∘ u` is realized in
`CircleRealSobolev s`. -/
theorem exists_toRealContinuousMap_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⌈s⌉₊ g) (u : CircleRealSobolev s) :
    ∃ w : CircleRealSobolev s, ∀ x : AddCircle (2 * π),
      toRealContinuousMap (by linarith) w x = g (toRealContinuousMap (by linarith) u x) :=
  (aux_real_reg hs2 hg).1 u

/-- Pointwise evaluation of `nemytskii` for `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`. -/
@[simp]
theorem toRealContinuousMap_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⌈s⌉₊ g) (u : CircleRealSobolev s) (x : AddCircle (2 * π)) :
    toRealContinuousMap (by linarith) (nemytskii (by linarith) g u) x =
      g (toRealContinuousMap (by linarith) u x) :=
  toRealContinuousMap_nemytskii_of_exists (show 1 / 2 < s by linarith)
    (exists_toRealContinuousMap_nemytskii hs2 hg u) x

/-- Sobolev inclusion commutes with `nemytskii` for `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`. -/
theorem inclusion_nemytskii (hs2 : 2 ≤ s) (ht : 1 / 2 < t) (hts : t ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⌈s⌉₊ g) (u : CircleRealSobolev s) :
    inclusion hts (nemytskii (by linarith) g u) = nemytskii ht g (inclusion hts u) :=
  inclusion_nemytskii_of_exists ht hts (exists_toRealContinuousMap_nemytskii hs2 hg u)

/-- Uniform norm bound on closed balls for `nemytskii` when `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`. -/
theorem exists_norm_nemytskii_le (hs2 : 2 ≤ s) {g : ℝ → ℝ} (hg : ContDiff ℝ ⌈s⌉₊ g) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev s, ‖u‖ ≤ R →
      ‖nemytskii (by linarith) g u‖ ≤ B :=
  (aux_real_reg hs2 hg).2.1 R

/-- Continuity of `nemytskii` on `CircleRealSobolev s` for `s ≥ 2` and `g ∈ C^⌈s⌉₊(ℝ, ℝ)`. -/
theorem continuous_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ} (hg : ContDiff ℝ ⌈s⌉₊ g) :
    Continuous (nemytskii (show 1 / 2 < s by linarith) g) :=
  (aux_real_reg hs2 hg).2.2

/-- Distributional chain rule `(g ∘ u)' = (g' ∘ u) * u'` in `CircleRealSobolev t` whenever
`s ≥ 2`, `g ∈ C^⌈s⌉₊(ℝ, ℝ)`, `t + 1 ≤ s`, and `1 / 2 < t`. -/
theorem derivative_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ} (hg : ContDiff ℝ ⌈s⌉₊ g)
    {t : ℝ} (hts : t + 1 ≤ s) (ht : 1 / 2 < t) (u : CircleRealSobolev s) :
    derivative hts (nemytskii (by linarith) g u) =
      mul ht (nemytskii ht (deriv g) (inclusion (by linarith) u)) (derivative hts u) := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have ht1 : t ≤ s := by linarith
  have h2_ceil : 2 ≤ ⌈s⌉₊ := by simpa using Nat.ceil_mono hs2
  have h1_ceil : 1 ≤ ⌈s⌉₊ := by omega
  have hceil_eq : (⌈s⌉₊ : ℕ∞ω) = ((⌈s⌉₊ - 1 : ℕ) : ℕ∞ω) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel h1_ceil).symm
  have hg_der : ContDiff ℝ (⌈s⌉₊ - 1 : ℕ) (deriv g) := by
    rw [hceil_eq] at hg
    exact hg.deriv'
  have hmem_dg : ∃ w : CircleRealSobolev t, ∀ x : AddCircle (2 * π),
      toRealContinuousMap ht w x = deriv g (toRealContinuousMap ht (inclusion ht1 u) x) := by
    by_cases ht2 : 2 ≤ t
    · have hceil_le : ⌈t⌉₊ ≤ ⌈s⌉₊ - 1 := by
        have hts' : t + 1 ≤ (⌈s⌉₊ : ℝ) := hts.trans (Nat.le_ceil s)
        have htle : t ≤ ((⌈s⌉₊ - 1 : ℕ) : ℝ) := by
          have : ((⌈s⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈s⌉₊ : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel h1_ceil
          linarith
        exact Nat.ceil_le.2 htle
      exact exists_toRealContinuousMap_nemytskii ht2
        (hg_der.of_le (by exact_mod_cast hceil_le)) _
    · have hlt2 : t < 2 := lt_of_not_ge ht2
      by_cases ht1_le : t ≤ 1
      · have hdg1 : ContDiff ℝ (1 : ℕ) (deriv g) :=
          hg_der.of_le (by exact_mod_cast (by omega : 1 ≤ ⌈s⌉₊ - 1))
        let u₁ : CircleRealSobolev (1 : ℕ) :=
          castOrder Nat.cast_one.symm (inclusion (by linarith) u)
        let h1N : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) := half_lt_nat_of_one_le 1 le_rfl
        refine ⟨inclusion ht1_le (castOrder Nat.cast_one (nemytskii h1N (deriv g) u₁)), fun x ↦ ?_⟩
        rw [toRealContinuousMap_inclusion, toRealContinuousMap_castOrder Nat.cast_one h1,
          toRealContinuousMap_nemytskii_nat le_rfl hdg1 u₁ x,
          toRealContinuousMap_castOrder Nat.cast_one.symm, toRealContinuousMap_inclusion,
          toRealContinuousMap_inclusion]
      · have hθ0 : 0 < t - 1 := sub_pos.2 (lt_of_not_ge ht1_le)
        have hθ1 : t - 1 < 1 := by linarith
        have hdg2 : ContDiff ℝ 2 (deriv g) := by
          have hs_gt2 : 2 < s := by linarith
          have hceil3 : 3 ≤ ⌈s⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hs_gt2)
          exact hg_der.of_le (by exact_mod_cast (by omega : 2 ≤ ⌈s⌉₊ - 1))
        have hbase := exists_nemytskii_one_add hθ0 hθ1 hdg2
        obtain ⟨w₁, hw₁⟩ := hbase.1 (inclusion (by linarith : 2 ≤ s) u)
        refine ⟨castOrder (by ring) w₁, fun x ↦ ?_⟩
        rw [toRealContinuousMap_castOrder (by ring) ht w₁, hw₁ x, toRealContinuousMap_inclusion,
          toRealContinuousMap_inclusion]
  refine toRealContinuousMap_injective ht (ContinuousMap.ext fun x ↦ ?_)
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd_lhs := hasDerivAt_toRealContinuousMap ht hts (nemytskii (by linarith) g u) r
  have hd_u := hasDerivAt_toRealContinuousMap ht hts u r
  have hd_g : HasDerivAt g (deriv g (toRealContinuousMap (by linarith) u r))
      (toRealContinuousMap (by linarith) u r) :=
    ((hg.differentiable (by positivity)).differentiableAt).hasDerivAt
  have hd_comp : HasDerivAt (fun y : ℝ ↦ toRealContinuousMap (by linarith)
      (nemytskii (by linarith) g u) y)
      (deriv g (toRealContinuousMap (by linarith) u r) *
        toRealContinuousMap ht (derivative hts u) r) r := by
    have hc := hd_g.comp r hd_u
    simpa only [Function.comp_def, toRealContinuousMap_nemytskii hs2 hg u] using hc
  rw [hd_lhs.unique hd_comp, toRealContinuousMap_mul, mul_apply,
    toRealContinuousMap_nemytskii_of_exists ht hmem_dg, toRealContinuousMap_inclusion]

/-- Pointwise evaluation of `nemytskii` for smooth `g ∈ C^∞(ℝ, ℝ)` (`s ≥ 2`). -/
theorem toRealContinuousMap_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (u : CircleRealSobolev s) (x : AddCircle (2 * π)) :
    toRealContinuousMap (by linarith) (nemytskii (by linarith) g u) x =
      g (toRealContinuousMap (by linarith) u x) :=
  toRealContinuousMap_nemytskii hs2 (contDiff_infty.1 hg ⌈s⌉₊) u x

/-- Uniform closed-ball norm bound for `nemytskii` when `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem exists_norm_nemytskii_le_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : CircleRealSobolev s, ‖u‖ ≤ R →
      ‖nemytskii (by linarith) g u‖ ≤ B :=
  exists_norm_nemytskii_le hs2 (contDiff_infty.1 hg ⌈s⌉₊) R

/-- Continuity of `nemytskii` for `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem continuous_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    Continuous (nemytskii (show 1 / 2 < s by linarith) g) :=
  continuous_nemytskii hs2 (contDiff_infty.1 hg ⌈s⌉₊)

/-- Chain rule for `nemytskii` when `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem derivative_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {t : ℝ} (hts : t + 1 ≤ s) (ht : 1 / 2 < t)
    (u : CircleRealSobolev s) :
    derivative hts (nemytskii (by linarith) g u) =
      mul ht (nemytskii ht (deriv g) (inclusion (by linarith) u)) (derivative hts u) :=
  derivative_nemytskii hs2 (contDiff_infty.1 hg ⌈s⌉₊) hts ht u

end Sobolev.CircleRealSobolev
