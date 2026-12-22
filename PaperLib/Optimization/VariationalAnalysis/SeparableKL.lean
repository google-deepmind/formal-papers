/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Separable Power Perturbations, Inexact Kurdyka–Łojasiewicz Descent, and Recursive Envelopes

This module develops reusable variational-analysis infrastructure for inexact nonsmooth descent
methods under the subdifferential Kurdyka–Łojasiewicz (`KL`) property:

1. **Separable power perturbation and KL preservation**: `VariationalAnalysis.addAbsRpow`, the
   exact `C¹` derivative calculus of `w ↦ |w| ^ q` (`1 < q`), the separable limiting
   subdifferential characterization `VariationalAnalysis.mem_limitingSubdiff_addAbsRpow_iff`, and
   local/global KL preservation (`VariationalAnalysis.hasLocalSubdiffKLAt_addAbsRpow_zero`,
   `VariationalAnalysis.hasLocalSubdiffKLAt_addAbsRpow_of_ne_zero`,
   `VariationalAnalysis.isSubdiffKLFun_addAbsRpow`).
2. **Abstract inexact/perturbed KL finite-length convergence**:
   `VariationalAnalysis.summable_norm_sub_and_tendsto_of_inexact_kl_descent`, lifting
   Attouch–Bolte–Svaiter finite-length convergence to perturbed descent and inexact relative-error
   sequences via the augmented energy `addAbsRpow E q`.
3. **Recursive inexactness envelope and summability**: `VariationalAnalysis.recInexactEnvelope`,
   domination (`VariationalAnalysis.le_recInexactEnvelope`), summability preservation for linear,
   quadratic, and weighted power series (`VariationalAnalysis.summable_recInexactEnvelope`,
   `VariationalAnalysis.summable_sq_recInexactEnvelope`,
   `VariationalAnalysis.summable_nat_mul_rpow_recInexactEnvelope`), and polynomial decay
   (`VariationalAnalysis.tendsto_power_decay`).
4. **Non-vacuity and sharpness witnesses**: `[Nontrivial]` witnesses for `isSubdiffKLFun_addAbsRpow`
   and sharpness of the decaying-contraction hypothesis on `recInexactEnvelope`.

## Main declarations

- `VariationalAnalysis.addAbsRpow`, `VariationalAnalysis.hasDerivAt_abs_rpow`,
  `VariationalAnalysis.contDiff_abs_rpow`,
  `VariationalAnalysis.mem_limitingSubdiff_addAbsRpow_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_addAbsRpow_of_mem`,
  `VariationalAnalysis.norm_le_of_mem_limitingSubdiff_addAbsRpow`.
- `VariationalAnalysis.hasLocalSubdiffKLAt_addAbsRpow_zero`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_addAbsRpow_of_ne_zero`,
  `VariationalAnalysis.isSubdiffKLFun_addAbsRpow`.
- `VariationalAnalysis.summable_norm_sub_and_tendsto_of_inexact_kl_descent`.
- `VariationalAnalysis.recInexactEnvelope`, `VariationalAnalysis.le_recInexactEnvelope`,
  `VariationalAnalysis.summable_recInexactEnvelope`,
  `VariationalAnalysis.summable_sq_recInexactEnvelope`,
  `VariationalAnalysis.summable_nat_mul_rpow_recInexactEnvelope`,
  `VariationalAnalysis.tendsto_power_decay`.
- `VariationalAnalysis.exists_nontrivial_isSubdiffKLFun_addAbsRpow`,
  `VariationalAnalysis.exists_nontrivial_summable_recInexactEnvelope`,
  `VariationalAnalysis.exists_nontrivial_not_summable_recInexactEnvelope_of_tau_one`.

## References

* Xiaoning Bai, Shangzhi Zeng, Jin Zhang, Lezhi Zhang, *Alternating Gradient-Type Algorithm for
  Bilevel Optimization with Inexact Lower-Level Solutions via Moreau Envelope-based
  Reformulation*, arXiv:2412.18929 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

private lemma sum_range_shift_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (K N : ℕ) :
    ∑ j ∈ Finset.range N, f (K + j) ≤ f K + ∑ j ∈ Finset.range N, f (K + j + 1) := by
  induction N with
  | zero => simp [hf K]
  | succ N _ =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hcongr : ∑ j ∈ Finset.range N, f (K + (j + 1)) = ∑ j ∈ Finset.range N, f (K + j + 1) := rfl
    rw [add_zero, hcongr]
    linarith [hf (K + N + 1)]

/-! ### Separable Power Perturbation and KL Preservation -/

section AddAbsRpowDef

variable {E : Type*}

/-- The separable power perturbation `(x, w) ↦ φ x + |w| ^ q` of an extended-real functional
`φ : E → EReal` by a scalar variable `w : ℝ` with exponent `q : ℝ`. -/
noncomputable def addAbsRpow (φ : E → EReal) (q : ℝ) (p : E × ℝ) : EReal :=
  φ p.1 + ((|p.2| ^ q : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.addAbsRpow`. -/
theorem addAbsRpow_def (φ : E → EReal) (q : ℝ) (p : E × ℝ) :
    addAbsRpow φ q p = φ p.1 + ((|p.2| ^ q : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `VariationalAnalysis.addAbsRpow` on a pair `(x, w)`. -/
@[simp, grind =]
theorem addAbsRpow_apply (φ : E → EReal) (q : ℝ) (x : E) (w : ℝ) :
    addAbsRpow φ q (x, w) = φ x + ((|w| ^ q : ℝ) : EReal) := rfl

/-- `addAbsRpow φ q p ≠ ⊥` if and only if `φ p.1 ≠ ⊥`. -/
@[simp, grind =]
theorem addAbsRpow_ne_bot_iff {φ : E → EReal} {q : ℝ} {p : E × ℝ} :
    addAbsRpow φ q p ≠ ⊥ ↔ φ p.1 ≠ ⊥ := by
  rw [addAbsRpow_def, EReal.add_ne_bot_iff]; simp [EReal.coe_ne_bot]

/-- `addAbsRpow φ q p` is never `⊥` when `φ p.1 ≠ ⊥`. -/
theorem addAbsRpow_ne_bot {φ : E → EReal} {q : ℝ} {p : E × ℝ} (h : φ p.1 ≠ ⊥) :
    addAbsRpow φ q p ≠ ⊥ :=
  addAbsRpow_ne_bot_iff.2 h

/-- `addAbsRpow φ q p ≠ ⊤` if and only if `φ p.1 ≠ ⊤`. -/
@[simp, grind =]
theorem addAbsRpow_ne_top_iff {φ : E → EReal} {q : ℝ} {p : E × ℝ} :
    addAbsRpow φ q p ≠ ⊤ ↔ φ p.1 ≠ ⊤ := by
  rw [addAbsRpow_def]
  exact ⟨fun h ht ↦ h (by rw [ht, EReal.top_add_coe]),
    fun ht ↦ EReal.add_ne_top ht (EReal.coe_ne_top _)⟩

/-- Real value of `addAbsRpow φ q p` when `φ p.1` is finite. -/
theorem addAbsRpow_toReal {φ : E → EReal} {q : ℝ} {p : E × ℝ}
    (hbot : φ p.1 ≠ ⊥) (htop : φ p.1 ≠ ⊤) :
    (addAbsRpow φ q p).toReal = (φ p.1).toReal + |p.2| ^ q := by
  conv_lhs => rw [addAbsRpow_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

end AddAbsRpowDef

section AbsRpowCalculus

private lemma abs_rpow_deriv_formula {q : ℝ} (hq : 1 < q) (w : ℝ) :
    (if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))) =
      q * (max w 0) ^ (q - 1) - q * (max (-w) 0) ^ (q - 1) := by
  have hq1 : q - 1 ≠ 0 := (sub_pos.2 hq).ne'
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · simp [hw.not_ge, max_eq_right hw.le, max_eq_left (neg_nonneg.2 hw.le), Real.zero_rpow hq1]
  · simp [Real.zero_rpow hq1]
  · simp [hw.le, Real.zero_rpow hq1]

private lemma abs_of_abs_rpow_deriv {q : ℝ} (hq : 1 < q) (w : ℝ) :
    |if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))| = q * |w| ^ (q - 1) := by
  have hq0 : 0 ≤ q := by linarith
  by_cases hw : 0 ≤ w
  · simp [hw, abs_of_nonneg hw, abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg hw _))]
  · have hwn : 0 ≤ -w := neg_nonneg.2 (le_of_not_ge hw)
    simp [hw, abs_of_nonpos (le_of_not_ge hw),
      abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg hwn _))]

/-- Exact derivative of `w ↦ |w| ^ q` on `ℝ` for every exponent `q > 1`. -/
theorem hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ q)
      (if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))) w := by
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · simp only [hw.not_ge, ↓reduceIte]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ q) (q * (-w) ^ (q - 1) * (-1)) w := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := -w) (p := q) (Or.inl (neg_pos.2 hw).ne')).comp w
          (hasDerivAt_neg w)
    refine (by simpa [mul_neg_one] using hd1 : HasDerivAt _ _ w).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hw] with t ht
    rw [abs_of_neg ht]
  · simp only [le_refl, ↓reduceIte, Real.zero_rpow hq1_pos.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (q - 1)) :=
        (Real.continuous_rpow_const hq1_pos.le).comp continuous_abs
      exact (hc.tendsto' 0 0 (by rw [abs_zero, Real.zero_rpow hq1_pos.ne'])).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have habs_pos : 0 < |t| := abs_pos.2 ht
    have hq_pos : 0 < q := by linarith
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, abs_zero, Real.zero_rpow hq_pos.ne', sub_zero,
      abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q), inv_mul_eq_div]
    calc |t| ^ q / |t| = |t| ^ q / |t| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |t| ^ (q - 1) := (Real.rpow_sub habs_pos q 1).symm
      _ ≤ |t| ^ (q - 1) := le_rfl
  · simp only [hw.le, ↓reduceIte]
    refine (Real.hasDerivAt_rpow_const (x := w) (p := q) (Or.inl hw.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hw] with t ht
    rw [abs_of_pos ht]

/-- For every `q > 1`, the scalar function `t ↦ |t| ^ q` is continuously differentiable (`C¹`) on
`ℝ`. -/
theorem contDiff_abs_rpow {q : ℝ} (hq : 1 < q) : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_abs_rpow hq w).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun t : ℝ ↦ |t| ^ q) =
      fun w ↦ q * (max w 0) ^ (q - 1) - q * (max (-w) 0) ^ (q - 1) := by
    ext w; rw [(hasDerivAt_abs_rpow hq w).deriv, abs_rpow_deriv_formula hq w]
  rw [hderiv_eq]
  have hq1 : 0 ≤ q - 1 := (sub_pos.2 hq).le
  exact (continuous_const.mul ((Real.continuous_rpow_const hq1).comp
    (continuous_id.max continuous_const))).sub
    (continuous_const.mul ((Real.continuous_rpow_const hq1).comp
      (continuous_neg.max continuous_const)))

end AbsRpowCalculus

section SeparableSubdiffAndKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_frechetSubdiff_comp_fst {φ : E → EReal} {x : E} {w : ℝ} {ζ : E × ℝ →L[ℝ] ℝ}
    (hζ : ζ ∈ frechetSubdiff (fun p : E × ℝ ↦ φ p.1) (x, w)) :
    ζ.comp (ContinuousLinearMap.inl ℝ E ℝ) ∈ frechetSubdiff φ x ∧ ζ (0, 1) = 0 := by
  rcases hζ with ⟨hbot, htop, hineq⟩
  dsimp only at hbot htop
  refine ⟨⟨hbot, htop, fun ε hε ↦ ?_⟩, ?_⟩
  · have hcont : ContinuousAt (fun y : E ↦ (y, w)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hineq ε hε)] with y hy
    have hsub : (y, w) - (x, w) = (y - x, (0 : ℝ)) := by ext <;> simp
    have hnorm : ‖(y - x, (0 : ℝ))‖ = ‖y - x‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    change (((φ x).toReal + ζ (y - x, (0 : ℝ)) - ε * ‖y - x‖ : ℝ) : EReal) ≤ φ y
    simpa only [hsub, hnorm] using hy
  · by_contra hne
    have hpos : 0 < |ζ (0, 1)| := abs_pos.2 hne
    have hcont : ContinuousAt (fun t : ℝ ↦ (x, w + t)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        (((φ x).toReal + ζ ((x, w + t) - (x, w)) -
          (|ζ (0, 1)| / 2) * ‖(x, w + t) - (x, w)‖ : ℝ) : EReal) ≤ φ x := by
      have h1 := hcont.eventually
        (by simpa only [add_zero] using hineq (|ζ (0, 1)| / 2) (half_pos hpos))
      exact h1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    let t : ℝ := if 0 ≤ ζ (0, 1) then δ / 2 else -(δ / 2)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      by_cases h0 : 0 ≤ ζ (0, 1) <;> simp [t, h0, abs_of_pos (half_pos hδ)] <;> linarith
    have ht_ineq := hball ht_dist
    have hsub : (x, w + t) - (x, w) = t • ((0 : E), (1 : ℝ)) := by ext <;> simp
    have hnorm : ‖t • ((0 : E), (1 : ℝ))‖ = |t| := by
      rw [norm_smul, Real.norm_eq_abs, Prod.norm_def, norm_zero, norm_one,
        max_eq_right zero_le_one, mul_one]
    conv_rhs at ht_ineq => rw [← EReal.coe_toReal htop hbot]
    rw [hsub, map_smul, smul_eq_mul, hnorm, EReal.coe_le_coe_iff] at ht_ineq
    have hprod : t * ζ (0, 1) = (δ / 2) * |ζ (0, 1)| := by
      by_cases h0 : 0 ≤ ζ (0, 1)
      · simp [t, h0, abs_of_nonneg h0]
      · simp only [t, h0, ↓reduceIte, neg_mul, abs_of_neg (lt_of_not_ge h0), mul_neg]
    have habs_t : |t| = δ / 2 := by
      by_cases h0 : 0 ≤ ζ (0, 1) <;> simp [t, h0, abs_of_pos (half_pos hδ)]
    rw [hprod, habs_t] at ht_ineq
    nlinarith [half_pos hδ]

private lemma mem_limitingSubdiff_comp_fst {φ : E → EReal} {x : E} {w : ℝ} {ζ : E × ℝ →L[ℝ] ℝ}
    (hζ : ζ ∈ limitingSubdiff (fun p : E × ℝ ↦ φ p.1) (x, w)) :
    ζ.comp (ContinuousLinearMap.inl ℝ E ℝ) ∈ limitingSubdiff φ x ∧ ζ (0, 1) = 0 := by
  rcases hζ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hsplit := fun n ↦ mem_frechetSubdiff_comp_fst (hmem n)
  have hc_inl : Continuous (fun ω : E × ℝ →L[ℝ] ℝ ↦ ω.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous
  refine ⟨⟨hbot, htop, fun n ↦ (u n).1, fun n ↦ (η n).comp (ContinuousLinearMap.inl ℝ E ℝ),
    fun n ↦ (hsplit n).1, (continuous_fst.tendsto (x, w)).comp hu, hval,
    (hc_inl.tendsto ζ).comp hη⟩, ?_⟩
  exact tendsto_nhds_unique
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto ζ).comp hη)
    (tendsto_const_nhds.congr fun n ↦ (hsplit n).2.symm)

/-- Exact separable limiting subdifferential characterization for `addAbsRpow φ q` (`1 < q`):
a covector `ξ : E × ℝ →L[ℝ] ℝ` belongs to `limitingSubdiff (addAbsRpow φ q) (x, w)` if and only if
its first component `ξ ∘ inl` belongs to `limitingSubdiff φ x` and its scalar component `ξ (0, 1)`
equals the exact derivative of `t ↦ |t| ^ q` at `w`. -/
theorem mem_limitingSubdiff_addAbsRpow_iff {φ : E → EReal} {q : ℝ} (hq : 1 < q)
    {x : E} {w : ℝ} {ξ : E × ℝ →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff (addAbsRpow φ q) (x, w) ↔
      ξ.comp (ContinuousLinearMap.inl ℝ E ℝ) ∈ limitingSubdiff φ x ∧
        ξ (0, 1) = if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1)) := by
  set d : ℝ := if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))
  have hg_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ q) := contDiff_abs_rpow hq
  have hg_prod : ContDiff ℝ 1 (fun p : E × ℝ ↦ |p.2| ^ q) :=
    hg_c1.comp (ContinuousLinearMap.snd ℝ E ℝ).contDiff
  have h1_deriv : HasFDerivAt (fun t : ℝ ↦ |t| ^ q) (d • ContinuousLinearMap.id ℝ ℝ) w := by
    have hmap : ContinuousLinearMap.toSpanSingleton ℝ d = d • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro t; simp [mul_comm]
    rw [← hmap]
    exact (hasDerivAt_abs_rpow hq w).hasFDerivAt
  have hg_fderiv : HasFDerivAt (fun p : E × ℝ ↦ |p.2| ^ q)
      (d • ContinuousLinearMap.snd ℝ E ℝ) (x, w) := by
    have hcomp := h1_deriv.comp (x, w) (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, w)))
    have hlin : (d • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ) =
        d • ContinuousLinearMap.snd ℝ E ℝ := by
      apply ContinuousLinearMap.ext; rintro ⟨v, t⟩; simp
    rwa [hlin] at hcomp
  constructor
  · intro hξ
    have hshift : ξ - fderiv ℝ (fun p : E × ℝ ↦ |p.2| ^ q) (x, w) ∈
        limitingSubdiff (fun p : E × ℝ ↦ φ p.1) (x, w) :=
      (mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg_prod.contDiffAt).1 hξ
    rw [hg_fderiv.fderiv] at hshift
    obtain ⟨h1, h2⟩ := mem_limitingSubdiff_comp_fst hshift
    have hcomp_eq : (ξ - d • ContinuousLinearMap.snd ℝ E ℝ).comp
        (ContinuousLinearMap.inl ℝ E ℝ) = ξ.comp (ContinuousLinearMap.inl ℝ E ℝ) := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hcomp_eq] at h1
    exact ⟨h1, sub_eq_zero.1 (by simpa using h2)⟩
  · rintro ⟨hξx, hξw⟩
    have hw_mem : d • ContinuousLinearMap.id ℝ ℝ ∈
        limitingSubdiff (fun t : ℝ ↦ ((|t| ^ q : ℝ) : EReal)) w := by
      rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_c1.contDiffAt, Set.mem_singleton_iff,
        h1_deriv.fderiv]
    have hprod := mem_limitingSubdiff_add_prod hξx hw_mem
    have heq : (ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (d • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ) = ξ := by
      apply ContinuousLinearMap.ext; rintro ⟨v, t⟩
      have hdecomp : (v, t) = (v, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
      calc ((ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
            (d • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)) (v, t)
          = ξ (v, 0) + t * d := by simp [mul_comm]
        _ = ξ (v, 0) + t * ξ (0, 1) := by rw [hξw]
        _ = ξ ((v, 0) + t • ((0 : E), (1 : ℝ))) := by rw [map_add, map_smul, smul_eq_mul]
        _ = ξ (v, t) := by rw [← hdecomp]
    rw [heq] at hprod
    exact hprod

/-- Forward separable inclusion for `addAbsRpow φ q` (`1 < q`): any `ξ_x ∈ limitingSubdiff φ x`
lifts to an explicit limiting subgradient of `addAbsRpow φ q` at `(x, w)`. -/
theorem mem_limitingSubdiff_addAbsRpow_of_mem {φ : E → EReal} {q : ℝ} (hq : 1 < q)
    {x : E} {w : ℝ} {ξ_x : E →L[ℝ] ℝ} (hξ : ξ_x ∈ limitingSubdiff φ x) :
    ξ_x.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))) •
          ContinuousLinearMap.snd ℝ E ℝ ∈
      limitingSubdiff (addAbsRpow φ q) (x, w) := by
  set d : ℝ := if 0 ≤ w then q * w ^ (q - 1) else -(q * (-w) ^ (q - 1))
  rw [mem_limitingSubdiff_addAbsRpow_iff hq]
  refine ⟨?_, ?_⟩
  · have heq : (ξ_x.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        d • ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ) = ξ_x := by
      apply ContinuousLinearMap.ext; intro v; simp
    rwa [heq]
  · change ξ_x 0 + d * 1 = d
    simp

/-- Dual-norm upper bound for limiting subgradients of `addAbsRpow φ q` (`1 < q`):
every `ξ ∈ limitingSubdiff (addAbsRpow φ q) (x, w)` satisfies
`‖ξ‖ ≤ ‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + q * |w| ^ (q - 1)`. -/
theorem norm_le_of_mem_limitingSubdiff_addAbsRpow {φ : E → EReal} {q : ℝ} (hq : 1 < q)
    {x : E} {w : ℝ} {ξ : E × ℝ →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff (addAbsRpow φ q) (x, w)) :
    ‖ξ‖ ≤ ‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + q * |w| ^ (q - 1) := by
  have hξw := ((mem_limitingSubdiff_addAbsRpow_iff hq).1 hξ).2
  have hq0 : 0 ≤ q := by linarith
  have hqpow_nn : 0 ≤ q * |w| ^ (q - 1) := mul_nonneg hq0 (Real.rpow_nonneg (abs_nonneg w) _)
  refine ContinuousLinearMap.opNorm_le_bound ξ (add_nonneg (norm_nonneg _) hqpow_nn) fun p ↦ ?_
  have hdecomp : p = (p.1, (0 : ℝ)) + p.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have heval : ξ p = (ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 + p.2 * ξ (0, 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul]; rfl
  rw [Real.norm_eq_abs, heval]
  calc |(ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 + p.2 * ξ (0, 1)|
      ≤ |(ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1| + |p.2 * ξ (0, 1)| := abs_add_le _ _
    _ = ‖(ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1‖ + ‖p.2‖ * |ξ (0, 1)| := by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ ≤ ‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ * ‖p.1‖ + ‖p.2‖ * (q * |w| ^ (q - 1)) := by
          rw [hξw, abs_of_abs_rpow_deriv hq w]
          linarith [(ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)).le_opNorm p.1]
    _ ≤ ‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ * ‖p‖ + ‖p‖ * (q * |w| ^ (q - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (norm_snd_le p) hqpow_nn)
    _ = (‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + q * |w| ^ (q - 1)) * ‖p‖ := by ring

private lemma norm_comp_inl_le (ξ : E × ℝ →L[ℝ] ℝ) :
    ‖ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun v ↦ by
    calc ‖ξ (v, (0 : ℝ))‖ ≤ ‖ξ‖ * ‖(v, (0 : ℝ))‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ‖v‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]

private lemma abs_apply_zero_one_le (ξ : E × ℝ →L[ℝ] ℝ) : |ξ (0, 1)| ≤ ‖ξ‖ := by
  calc |ξ (0, 1)| = ‖ξ ((0 : E), (1 : ℝ))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ξ‖ * ‖((0 : E), (1 : ℝ))‖ := ξ.le_opNorm _
    _ = ‖ξ‖ := by rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]

private lemma hasDerivAt_two_mul_half_add {η r : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : TauCeti.IsDesingularizingOn η ψ₁) (h₂ : TauCeti.IsDesingularizingOn η ψ₂)
    (hr : r ∈ Ioo 0 η) :
    HasDerivAt (fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2)))
      (deriv ψ₁ (r / 2) + deriv ψ₂ (r / 2)) r := by
  have hr2 : r / 2 ∈ Ioo 0 η := ⟨half_pos hr.1, by linarith [hr.2, h₁.eta_pos]⟩
  have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) r := by
    simpa using (hasDerivAt_id r).div_const (2 : ℝ)
  have hd1 := ((h₁.differentiableAt hr2).hasDerivAt).comp r hd_half
  have hd2 := ((h₂.differentiableAt hr2).hasDerivAt).comp r hd_half
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ψ₁ (t / 2) + ψ₂ (t / 2))
      (deriv ψ₁ (r / 2) * (1 / 2) + deriv ψ₂ (r / 2) * (1 / 2)) r := hd1.add hd2
  simpa only [show 2 * (deriv ψ₁ (r / 2) * (1 / 2) + deriv ψ₂ (r / 2) * (1 / 2)) =
      deriv ψ₁ (r / 2) + deriv ψ₂ (r / 2) by ring] using hd_sum.const_mul (2 : ℝ)

private lemma isDesingularizingOn_two_mul_half_add {η : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : TauCeti.IsDesingularizingOn η ψ₁) (h₂ : TauCeti.IsDesingularizingOn η ψ₂) :
    TauCeti.IsDesingularizingOn η (fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / 2) (Ico 0 η) (Ico 0 η) := fun t ht ↦
    ⟨div_nonneg ht.1 zero_le_two, by linarith [ht.2, h₁.eta_pos]⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) (Ico 0 η) :=
    continuousOn_const.mul
      ((h₁.continuousOn.comp (continuous_id.div_const 2).continuousOn hmaps).add
        (h₂.continuousOn.comp (continuous_id.div_const 2).continuousOn hmaps))
  have hconc : ConcaveOn ℝ (Ico 0 η) (fun t : ℝ ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))) := by
    refine ⟨convex_Ico 0 η, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb := (h₁.concaveOn.add h₂.concaveOn).2 (hmaps hx) (hmaps hy) ha hb hab
    simp only [smul_eq_mul, Pi.add_apply] at hcomb ⊢
    rw [show (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) by ring]
    linarith
  refine ⟨h₁.eta_pos, by simp [h₁.map_zero, h₂.map_zero], hcont, hconc, fun r hr ↦ ?_⟩
  have hr2 : r / 2 ∈ Ioo 0 η := ⟨half_pos hr.1, by linarith [hr.2, h₁.eta_pos]⟩
  have hd := hasDerivAt_two_mul_half_add h₁ h₂ hr
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ add_pos (h₁.deriv_pos hr2) (h₂.deriv_pos hr2)⟩

/-- **Separable KL sum rule at `w₀ = 0`**: if `φ` satisfies `HasLocalSubdiffKLAt φ x₀` and `1 < q`,
then `addAbsRpow φ q` satisfies `HasLocalSubdiffKLAt` at `(x₀, 0)`. -/
theorem hasLocalSubdiffKLAt_addAbsRpow_zero {φ : E → EReal} {x₀ : E} {q : ℝ}
    (hkl : HasLocalSubdiffKLAt φ x₀) (hq : 1 < q) :
    HasLocalSubdiffKLAt (addAbsRpow φ q) (x₀, 0) := by
  rcases hkl with ⟨hbot₀, htop₀, U, hU, η, ψ₁, hψ₁, hkl₁⟩
  have hq_pos : 0 < q := by linarith
  have hθ_mem : 1 - 1 / q ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hq_pos).2 hq], by linarith [div_pos one_pos hq_pos]⟩
  let ψ₂ : ℝ → ℝ := TauCeti.lojasiewiczProfile (1 / q) (1 - 1 / q)
  have hψ₂ : TauCeti.IsDesingularizingOn η ψ₂ :=
    TauCeti.isDesingularizingOn_lojasiewiczProfile hψ₁.eta_pos (div_pos one_pos hq_pos) hθ_mem
  let ψ : ℝ → ℝ := fun t ↦ 2 * (ψ₁ (t / 2) + ψ₂ (t / 2))
  have hval₀ : (addAbsRpow φ q (x₀, 0)).toReal = (φ x₀).toReal := by
    rw [addAbsRpow_toReal hbot₀ htop₀, abs_zero, Real.zero_rpow hq_pos.ne', add_zero]
  refine ⟨addAbsRpow_ne_bot hbot₀, addAbsRpow_ne_top_iff.2 htop₀,
    U ×ˢ Set.univ, prod_mem_nhds hU Filter.univ_mem, η, ψ,
    isDesingularizingOn_two_mul_half_add hψ₁ hψ₂, ?_⟩
  rintro ⟨x, w⟩ ⟨hxU, -⟩ hp_bot hp_top hp_val ξ hξ
  have hx_bot : φ x ≠ ⊥ := addAbsRpow_ne_bot_iff.1 hp_bot
  have hx_top : φ x ≠ ⊤ := addAbsRpow_ne_top_iff.1 hp_top
  rw [hval₀] at hp_val ⊢
  set t : ℝ := (addAbsRpow φ q (x, w)).toReal - (φ x₀).toReal
  set a : ℝ := (φ x).toReal - (φ x₀).toReal
  set b : ℝ := |w| ^ q
  have ht_eq : t = a + b := by dsimp only [t, a, b]; rw [addAbsRpow_toReal hx_bot hx_top]; ring
  have ht_mem : t ∈ Ioo 0 η := ⟨sub_pos.2 hp_val.1, by linarith [hp_val.2]⟩
  have ht2_mem : t / 2 ∈ Ioo 0 η := ⟨half_pos ht_mem.1, by linarith [ht_mem.2, hψ₁.eta_pos]⟩
  obtain ⟨hξx, hξw⟩ := (mem_limitingSubdiff_addAbsRpow_iff hq).1 hξ
  rw [(hasDerivAt_two_mul_half_add hψ₁ hψ₂ ht_mem).deriv]
  by_cases ha : t / 2 ≤ a
  · have hb_nn : 0 ≤ b := Real.rpow_nonneg (abs_nonneg w) q
    have ha_mem : a ∈ Ioo 0 η := ⟨(half_pos ht_mem.1).trans_le ha, by linarith [ht_mem.2]⟩
    have h1 := hkl₁ x hxU hx_bot hx_top ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
      (ξ.comp (ContinuousLinearMap.inl ℝ E ℝ)) hξx
    have hderiv_le : deriv ψ₁ a ≤ deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2) :=
      (hψ₁.antitoneOn_deriv ht2_mem ha_mem ha).trans
        (le_add_of_nonneg_right (hψ₂.deriv_pos ht2_mem).le)
    exact h1.trans (mul_le_mul hderiv_le (norm_comp_inl_le ξ) (norm_nonneg _)
      (add_pos (hψ₁.deriv_pos ht2_mem) (hψ₂.deriv_pos ht2_mem)).le)
  · have hb_gt : t / 2 < b := by linarith
    have hb_pos : 0 < b := (half_pos ht_mem.1).trans hb_gt
    have hξ_abs : |ξ (0, 1)| = q * b ^ (1 - 1 / q) := by
      rw [hξw, abs_of_abs_rpow_deriv hq w]
      dsimp only [b]
      rw [← Real.rpow_mul (abs_nonneg w)]
      congr 2
      field_simp [hq_pos.ne']
    have hpow_le : b ^ (-(1 - 1 / q)) ≤ (t / 2) ^ (-(1 - 1 / q)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos ht_mem.1) hb_gt.le (neg_nonpos.2 hθ_mem.1)
    have hprod_eq : ((1 / q) * b ^ (-(1 - 1 / q))) * (q * b ^ (1 - 1 / q)) = 1 := by
      have hrp : b ^ (-(1 - 1 / q)) * b ^ (1 - 1 / q) = 1 := by
        rw [← Real.rpow_add hb_pos, neg_add_cancel, Real.rpow_zero]
      calc ((1 / q) * b ^ (-(1 - 1 / q))) * (q * b ^ (1 - 1 / q))
          = ((1 / q) * q) * (b ^ (-(1 - 1 / q)) * b ^ (1 - 1 / q)) := by ring
        _ = 1 := by rw [one_div_mul_cancel hq_pos.ne', hrp, mul_one]
    have hderiv_le : (1 / q) * b ^ (-(1 - 1 / q)) ≤ deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2) := by
      have h1 : (1 / q) * b ^ (-(1 - 1 / q)) ≤ deriv ψ₂ (t / 2) := by
        rw [TauCeti.deriv_lojasiewiczProfile hθ_mem.2 (half_pos ht_mem.1)]
        exact mul_le_mul_of_nonneg_left hpow_le (div_pos one_pos hq_pos).le
      exact h1.trans (le_add_of_nonneg_left (hψ₁.deriv_pos ht2_mem).le)
    calc (1 : ℝ) = ((1 / q) * b ^ (-(1 - 1 / q))) * |ξ (0, 1)| := by rw [hξ_abs, hprod_eq]
      _ ≤ (deriv ψ₁ (t / 2) + deriv ψ₂ (t / 2)) * ‖ξ‖ :=
          mul_le_mul hderiv_le (abs_apply_zero_one_le ξ) (abs_nonneg _)
            (add_pos (hψ₁.deriv_pos ht2_mem) (hψ₂.deriv_pos ht2_mem)).le

/-- **Separable KL property away from `w₀ = 0`**: whenever `w₀ ≠ 0`, `1 < q`, and `φ x₀` is finite,
`addAbsRpow φ q` satisfies `HasLocalSubdiffKLAt` at `(x₀, w₀)` unconditionally. -/
theorem hasLocalSubdiffKLAt_addAbsRpow_of_ne_zero {φ : E → EReal} {x₀ : E} {w₀ q : ℝ}
    (hw₀ : w₀ ≠ 0) (hq : 1 < q) (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt (addAbsRpow φ q) (x₀, w₀) := by
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < |w₀| / 2 := half_pos (abs_pos.2 hw₀)
  let m : ℝ := q * (|w₀| / 2) ^ (q - 1)
  have hm_pos : 0 < m := mul_pos hq_pos (Real.rpow_pos_of_pos hr_pos _)
  let ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile m⁻¹ 0
  refine ⟨addAbsRpow_ne_bot hbot, addAbsRpow_ne_top_iff.2 htop,
    Set.univ ×ˢ Metric.ball w₀ (|w₀| / 2),
    prod_mem_nhds Filter.univ_mem (Metric.ball_mem_nhds w₀ hr_pos), 1, ψ,
    TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos (inv_pos.2 hm_pos) ⟨le_rfl, zero_lt_one⟩,
    ?_⟩
  rintro ⟨x, w⟩ ⟨-, hw_ball⟩ _ _ hp_val ξ hξ
  have hw_lb : |w₀| / 2 ≤ |w| := by
    rw [Metric.mem_ball, Real.dist_eq] at hw_ball
    have htri := abs_sub_abs_le_abs_sub w₀ w
    rw [abs_sub_comm] at htri
    linarith
  have hm_le : m ≤ |ξ (0, 1)| := by
    rw [((mem_limitingSubdiff_addAbsRpow_iff hq).1 hξ).2, abs_of_abs_rpow_deriv hq w]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le hw_lb (sub_pos.2 hq).le) hq_pos.le
  rw [TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.2 hp_val.1), neg_zero,
    Real.rpow_zero, mul_one]
  calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
    _ ≤ m⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_left (hm_le.trans (abs_apply_zero_one_le ξ))
        (inv_pos.2 hm_pos).le

/-- **Global KL preservation under separable `|w|^q` perturbation (`1 < q`)**: if `IsSubdiffKLFun φ`
and `1 < q`, then `IsSubdiffKLFun (addAbsRpow φ q)`. -/
theorem isSubdiffKLFun_addAbsRpow {φ : E → EReal} {q : ℝ}
    (hkl : IsSubdiffKLFun φ) (hq : 1 < q) :
    IsSubdiffKLFun (addAbsRpow φ q) := by
  rintro ⟨x, w⟩ ⟨ξ, hξ⟩
  have hξx : ξ.comp (ContinuousLinearMap.inl ℝ E ℝ) ∈ limitingSubdiff φ x :=
    ((mem_limitingSubdiff_addAbsRpow_iff hq).1 hξ).1
  by_cases hw : w = 0
  · subst hw; exact hasLocalSubdiffKLAt_addAbsRpow_zero (hkl x ⟨_, hξx⟩) hq
  · exact hasLocalSubdiffKLAt_addAbsRpow_of_ne_zero hw hq
      (ne_bot_of_mem_limitingSubdiff hξx) (ne_top_of_mem_limitingSubdiff hξx)

end SeparableSubdiffAndKL

/-! ### Abstract Inexact/Perturbed KL Finite-Length Convergence Theorem -/

section InexactKLDescent

private lemma rpow_add_le_of_le_one {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hr0.ne', add_zero]
  · have hdiv : ∀ c : ℝ, 0 ≤ c → c ≤ a + b → c / (a + b) ≤ (c / (a + b)) ^ r := fun c hc hle ↦ by
      rcases eq_or_lt_of_le hc with rfl | hc'
      · simp [Real.zero_rpow hr0.ne']
      · conv_lhs => rw [← Real.rpow_one (c / (a + b))]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hc' hab) ((div_le_one hab).2 hle) hr1
    have hsum1 : (1 : ℝ) ≤ (a ^ r + b ^ r) / (a + b) ^ r := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab.ne']
        _ ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r :=
            add_le_add (hdiv a ha (by linarith)) (hdiv b hb (by linarith))
        _ = (a ^ r + b ^ r) / (a + b) ^ r := by
            rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, add_div]
    exact (one_le_div (Real.rpow_pos_of_pos hab r)).1 hsum1

private lemma rpow_tsum_le_tsum_rpow {f : ℕ → ℝ} {r : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hsum : Summable f) (hrsum : Summable (fun i ↦ (f i) ^ r)) :
    (∑' i, f i) ^ r ≤ ∑' i, (f i) ^ r := by
  have hfin : ∀ N : ℕ, (∑ i ∈ Finset.range N, f i) ^ r ≤ ∑ i ∈ Finset.range N, (f i) ^ r :=
    fun N ↦ by
      induction N with
      | zero => simp [Real.zero_rpow hr0.ne']
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (rpow_add_le_of_le_one (Finset.sum_nonneg fun i _ ↦ hf i) (hf N) hr0 hr1).trans
          (add_le_add ih le_rfl)
  exact le_of_tendsto_of_tendsto
    (((Real.continuous_rpow_const hr0.le).tendsto _).comp hsum.hasSum.tendsto_sum_nat)
    hrsum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

private lemma summable_tsum_tail_of_summable_nat_mul {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hg_sum : Summable g) (hwsum : Summable (fun n : ℕ ↦ (n : ℝ) * g n)) :
    Summable (fun k ↦ ∑' i, g (i + (k + 1))) := by
  refine summable_of_sum_range_le (c := ∑' n : ℕ, (n : ℝ) * g n)
    (fun _ ↦ tsum_nonneg fun _ ↦ hg _) fun K ↦ ?_
  have hbound : ∀ M : ℕ, ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range M, g (i + (k + 1)) ≤
      ∑' n : ℕ, (n : ℝ) * g n := fun M ↦ by
    have hstep1 : ∀ k ∈ Finset.range K,
        ∑ i ∈ Finset.range M, g (i + (k + 1)) ≤
          ∑ n ∈ Finset.range (K + M), if k < n then g n else 0 := fun k hk ↦ by
      rw [← Finset.sum_filter]
      have hsub : (Finset.range M).image (fun i ↦ i + (k + 1)) ⊆
          (Finset.range (K + M)).filter (k < ·) := by
        intro n hn; rcases Finset.mem_image.1 hn with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hk hi; rw [Finset.mem_filter, Finset.mem_range]; omega
      calc ∑ i ∈ Finset.range M, g (i + (k + 1))
          = ∑ n ∈ (Finset.range M).image (fun i ↦ i + (k + 1)), g n :=
              (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
        _ ≤ ∑ n ∈ (Finset.range (K + M)).filter (k < ·), g n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hg n
    calc ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range M, g (i + (k + 1))
        ≤ ∑ k ∈ Finset.range K, ∑ n ∈ Finset.range (K + M), if k < n then g n else 0 :=
            Finset.sum_le_sum hstep1
      _ = ∑ n ∈ Finset.range (K + M), ∑ k ∈ Finset.range K, if k < n then g n else 0 :=
            Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range (K + M), (n : ℝ) * g n := Finset.sum_le_sum fun n _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.range K).filter (· < n)).card ≤ n :=
              (Finset.card_le_card fun k hk ↦
                Finset.mem_range.2 (Finset.mem_filter.1 hk).2).trans_eq (Finset.card_range n)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (hg n)
      _ ≤ ∑' n : ℕ, (n : ℝ) * g n :=
            hwsum.sum_le_tsum (Finset.range (K + M)) fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (hg n)
  have hlim : Tendsto (fun M ↦ ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range M, g (i + (k + 1)))
      atTop (𝓝 (∑ k ∈ Finset.range K, ∑' i, g (i + (k + 1)))) := by
    clear hbound
    induction K with
    | zero => simp
    | succ K ih =>
      have hk := ((summable_nat_add_iff (K + 1)).2 hg_sum).hasSum.tendsto_sum_nat
      simpa only [Finset.sum_range_succ] using ih.add hk
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

private lemma summable_tail_rpow_of_weighted {ν : ℕ → ℝ} {q : ℝ} (hq : 1 < q)
    (hν_nn : ∀ k, 0 ≤ ν k) (hν_wsum : Summable (fun k : ℕ ↦ (k : ℝ) * (ν k) ^ (1 - 1 / q))) :
    Summable ν ∧ Summable (fun k ↦ ((∑' i, ν (i + (k + 1))) ^ (1 / q)) ^ (q - 1)) := by
  have hq_pos : 0 < q := by linarith
  set r : ℝ := 1 - 1 / q
  have hr_pos : 0 < r := by dsimp [r]; linarith [(div_lt_one hq_pos).2 hq]
  have hr_le : r ≤ 1 := by dsimp [r]; linarith [div_pos one_pos hq_pos]
  have hνr_sum : Summable (fun k ↦ (ν k) ^ r) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).2 hν_wsum).of_nonneg_of_le
      (fun k ↦ Real.rpow_nonneg (hν_nn _) r) fun k ↦ by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        simpa using mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg (hν_nn (k + 1)) r)
  have hν_sum : Summable ν := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hνr_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds zero_lt_one))
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).2 hνr_sum).of_nonneg_of_le (fun k ↦ hν_nn _) fun k ↦ ?_
    have hν_le1 : ν (k + N) ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact (Real.one_lt_rpow hgt hr_pos).not_ge (hN (k + N) (Nat.le_add_left N k))
    rcases eq_or_lt_of_le (hν_nn (k + N)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hr_pos.ne']
    · conv_lhs => rw [← Real.rpow_one (ν (k + N))]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hν_le1 hr_le
  refine ⟨hν_sum, ?_⟩
  have htail := summable_tsum_tail_of_summable_nat_mul
    (fun n ↦ Real.rpow_nonneg (hν_nn n) r) hνr_sum hν_wsum
  refine htail.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (Real.rpow_nonneg
    (tsum_nonneg fun i ↦ hν_nn _) _) _) fun k ↦ ?_
  have hS_nn : 0 ≤ ∑' i, ν (i + (k + 1)) := tsum_nonneg fun i ↦ hν_nn _
  rw [← Real.rpow_mul hS_nn, show (1 / q) * (q - 1) = r by dsimp [r]; field_simp [hq_pos.ne']]
  exact rpow_tsum_le_tsum_rpow (fun i ↦ hν_nn (i + (k + 1))) hr_pos hr_le
    ((summable_nat_add_iff (k + 1)).2 hν_sum) ((summable_nat_add_iff (k + 1)).2 hνr_sum)

private lemma summable_of_inexact_kl_telescoping {d e δ : ℕ → ℝ} {c_star a b η : ℝ} {ψ : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd_nn : ∀ k, 0 ≤ d k) (hδ_nn : ∀ k, 0 ≤ δ k)
    (hδ_sum : Summable δ) (hdes : TauCeti.IsDesingularizingOn η ψ)
    (he_anti : Antitone e) (he_desc : ∀ k, e (k + 1) + a * d (k + 1) ^ 2 ≤ e k)
    (he_gt : ∀ k, c_star < e k) {K : ℕ}
    (hK : ∀ k ≥ K, e k < c_star + η ∧ 1 ≤ deriv ψ (e k - c_star) * (b * d k + δ k)) :
    Summable d := by
  let Δ : ℕ → ℝ := fun k ↦ ψ (e k - c_star) - ψ (e (k + 1) - c_star)
  have hstep_ineq : ∀ k ≥ K, 2 * d (k + 1) ≤ d k + (1 / b) * δ k + (b / a) * Δ k := fun k hk ↦ by
    obtain ⟨he_k, h1_le⟩ := hK k hk
    have hderiv_pos : 0 < deriv ψ (e k - c_star) :=
      hdes.deriv_pos ⟨sub_pos.2 (he_gt k), by linarith⟩
    have htan : deriv ψ (e k - c_star) * (e k - e (k + 1)) ≤ Δ k := by
      simpa [Δ, sub_sub_sub_cancel_right] using hdes.mul_sub_le_sub
        (sub_nonneg.2 (he_gt (k + 1)).le) (sub_le_sub_right (he_anti (Nat.le_succ k)) c_star)
        (by linarith) (sub_pos.2 (he_gt k))
    have hΔ_nn : 0 ≤ Δ k :=
      (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ k)))).trans htan
    have hbd_nn : 0 ≤ b * d k + δ k := add_nonneg (mul_nonneg hb.le (hd_nn k)) (hδ_nn k)
    have hquad : d (k + 1) ^ 2 ≤ (d k + (1 / b) * δ k) * ((b / a) * Δ k) := by
      have hmul1 : a * d (k + 1) ^ 2 ≤
          (deriv ψ (e k - c_star) * (b * d k + δ k)) * (e k - e (k + 1)) := by
        calc a * d (k + 1) ^ 2 = 1 * (a * d (k + 1) ^ 2) := (one_mul _).symm
          _ ≤ (deriv ψ (e k - c_star) * (b * d k + δ k)) * (e k - e (k + 1)) :=
              mul_le_mul h1_le (by linarith [he_desc k]) (mul_nonneg ha.le (sq_nonneg _))
                (mul_nonneg hderiv_pos.le hbd_nn)
      have hmul2 : a * d (k + 1) ^ 2 ≤ (b * d k + δ k) * Δ k := by
        calc a * d (k + 1) ^ 2
            ≤ (b * d k + δ k) * (deriv ψ (e k - c_star) * (e k - e (k + 1))) := by linarith
          _ ≤ (b * d k + δ k) * Δ k := mul_le_mul_of_nonneg_left htan hbd_nn
      rw [show (d k + (1 / b) * δ k) * ((b / a) * Δ k) = ((b * d k + δ k) * Δ k) / a by
        field_simp [ha.ne', hb.ne']]
      exact (le_div_iff₀ ha).2 (by linarith)
    have hsq : (2 * d (k + 1)) ^ 2 ≤ (d k + (1 / b) * δ k + (b / a) * Δ k) ^ 2 := by
      nlinarith [sq_nonneg ((d k + (1 / b) * δ k) - (b / a) * Δ k)]
    have hpos_rhs : 0 ≤ d k + (1 / b) * δ k + (b / a) * Δ k :=
      add_nonneg (add_nonneg (hd_nn k) (mul_nonneg (div_pos one_pos hb).le (hδ_nn k)))
        (mul_nonneg (div_pos hb ha).le hΔ_nn)
    nlinarith [hd_nn (k + 1)]
  have htel_Δ : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ (K + j) =
      ψ (e K - c_star) - ψ (e (K + N) - c_star) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; simp only [Δ, show K + (N + 1) = K + N + 1 by omega]; ring
  have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, d (K + j + 1) ≤
      d K + (1 / b) * (∑' m, δ (m + K)) + (b / a) * ψ (e K - c_star) := fun N ↦ by
    have hsum_ineq : 2 * ∑ j ∈ Finset.range N, d (K + j + 1) ≤
        (∑ j ∈ Finset.range N, d (K + j)) + (1 / b) * (∑ j ∈ Finset.range N, δ (K + j)) +
          (b / a) * (∑ j ∈ Finset.range N, Δ (K + j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (Nat.le_add_right K j)
    have hδ_le : ∑ j ∈ Finset.range N, δ (K + j) ≤ ∑' m, δ (m + K) := by
      calc ∑ j ∈ Finset.range N, δ (K + j)
          = ∑ j ∈ Finset.range N, δ (j + K) := Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
        _ ≤ ∑' m, δ (m + K) := ((summable_nat_add_iff K).2 hδ_sum).sum_le_tsum _ fun _ _ ↦ hδ_nn _
    have hψ_nn : 0 ≤ ψ (e (K + N) - c_star) :=
      hdes.nonneg ⟨sub_nonneg.2 (he_gt _).le, by linarith [(hK (K + N) (by omega)).1]⟩
    rw [htel_Δ N] at hsum_ineq
    have hshift := sum_range_shift_le hd_nn K N
    have hb_nn : 0 ≤ 1 / b := (div_pos one_pos hb).le
    have hba_nn : 0 ≤ b / a := (div_pos hb ha).le
    nlinarith
  exact (summable_nat_add_iff (K + 1)).1 (summable_of_sum_range_le (fun _ ↦ hd_nn _) fun N ↦ by
    convert hpartial N using 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega)

/-- **Abstract inexact/perturbed Kurdyka–Łojasiewicz finite-length convergence theorem**. Let
`E : E₁ × E₂ → EReal` never take `-∞` and satisfy `IsSubdiffKLFun E` on a product of
finite-dimensional real normed spaces `E₁ × E₂`. Suppose a sequence `(z (k + 1), u k)` is bounded
with finite values `E (z (k + 1), u k) ≠ ⊤` and satisfies:
- (H1, perturbed sufficient decrease):
  `E (z (k + 1), u k) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ E (z k, u (k - 1)) + ν k` for `k ≥ 1`,
- (H2, inexact relative error):
  `∃ ξ ∈ limitingSubdiff E (z (k + 1), u k), ‖ξ‖ ≤ b * ‖z (k + 1) - z k‖ + μ k`,
- (H3, subsequence continuity): every convergent subsequence `(z (σ j + 1), u (σ j)) → p` has
  `E p ≠ ⊤` and `(E (z (σ j + 1), u (σ j))).toReal → (E p).toReal`,
with `0 < a`, `0 < b`, `1 < q`, nonnegative errors `ν, μ`, `Summable μ`, and
`Summable (fun k ↦ (k : ℝ) * (ν k) ^ (1 - 1 / q))`. Then `z` has finite length
`Summable (fun k ↦ ‖z (k + 1) - z k‖)` and converges to some `z_star : E₁`. -/
theorem summable_norm_sub_and_tendsto_of_inexact_kl_descent
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {E : E₁ × E₂ → EReal}
    (hbot : ∀ p, E p ≠ ⊥)
    (hkl : IsSubdiffKLFun E)
    {z : ℕ → E₁} {u : ℕ → E₂} {ν μ : ℕ → ℝ} {a b q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 1 < q)
    (hν_nn : ∀ k, 0 ≤ ν k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (hμ_sum : Summable μ)
    (hν_wsum : Summable (fun k : ℕ ↦ (k : ℝ) * (ν k) ^ (1 - 1 / q)))
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ (z (k + 1), u k))))
    (htop : ∀ k, E (z (k + 1), u k) ≠ ⊤)
    (hH1 : ∀ k ≥ 1, E (z (k + 1), u k) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
      E (z k, u (k - 1)) + ((ν k : ℝ) : EReal))
    (hH2 : ∀ k, ∃ ξ ∈ limitingSubdiff E (z (k + 1), u k),
      ‖ξ‖ ≤ b * ‖z (k + 1) - z k‖ + μ k)
    (hH3 : ∀ (p : E₁ × E₂) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j ↦ (z (σ j + 1), u (σ j))) atTop (𝓝 p) →
      E p ≠ ⊤ ∧ Tendsto (fun j ↦ (E (z (σ j + 1), u (σ j))).toReal) atTop (𝓝 (E p).toReal)) :
    Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧ ∃ z_star : E₁, Tendsto z atTop (𝓝 z_star) := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hν_sum, hw_pow_sum⟩ := summable_tail_rpow_of_weighted hq hν_nn hν_wsum
  let S : ℕ → ℝ := fun k ↦ ∑' i, ν (i + k)
  let w : ℕ → ℝ := fun k ↦ (S k) ^ (1 / q)
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ tsum_nonneg fun i ↦ hν_nn (i + k)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (hS_nn k) _
  have hw_pow : ∀ k, |w k| ^ q = S k := fun k ↦ by
    rw [abs_of_nonneg (hw_nn k)]; dsimp [w]
    rw [← Real.rpow_mul (hS_nn k), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hS_rec : ∀ k, S k = ν k + S (k + 1) := fun k ↦ by
    simpa only [S, zero_add, add_assoc, add_comm 1 k] using
      ((summable_nat_add_iff k).2 hν_sum).tsum_eq_zero_add
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ (∑' n, ν n) - ∑ n ∈ Finset.range k, ν n) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' n, ν n)).sub hν_sum.hasSum.tendsto_sum_nat
    exact hsub.congr fun k ↦ by linarith [hν_sum.sum_add_tsum_nat_add k]
  have hw_lim : Tendsto w atTop (𝓝 0) :=
    ((Real.continuous_rpow_const (div_pos one_pos hq_pos).le).tendsto' 0 0
      (Real.zero_rpow (div_pos one_pos hq_pos).ne')).comp hS_lim
  let E_tilde : (E₁ × E₂) × ℝ → EReal := addAbsRpow E q
  let x : ℕ → E₁ × E₂ := fun k ↦ (z (k + 1), u k)
  let y : ℕ → (E₁ × E₂) × ℝ := fun k ↦ (x k, w (k + 1))
  let e : ℕ → ℝ := fun k ↦ (E_tilde (y k)).toReal
  have hE_tilde_bot : ∀ p, E_tilde p ≠ ⊥ := fun p ↦ addAbsRpow_ne_bot (hbot p.1)
  have hy_top : ∀ k, E_tilde (y k) ≠ ⊤ := fun k ↦ addAbsRpow_ne_top_iff.2 (htop k)
  have he_eq : ∀ k, e k = (E (x k)).toReal + S (k + 1) := fun k ↦ by
    dsimp only [e, E_tilde, y]; rw [addAbsRpow_toReal (hbot (x k)) (htop k), hw_pow (k + 1)]
  have he_desc : ∀ k, e (k + 1) + a * ‖z (k + 2) - z (k + 1)‖ ^ 2 ≤ e k := fun k ↦ by
    have hk := hH1 (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hk
    rw [← EReal.coe_toReal (htop (k + 1)) (hbot (x (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (x k)), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hk
    rw [he_eq (k + 1), he_eq k, hS_rec (k + 1)]; linarith
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha.le (sq_nonneg ‖z (k + 2) - z (k + 1)‖)]
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    have hw_bdd : Bornology.IsBounded (Set.range (fun k ↦ w (k + 1))) :=
      Metric.isBounded_range_of_tendsto _ (hw_lim.comp (tendsto_add_atTop_nat 1))
    exact (hbdd.prod hw_bdd).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)
  let Ω : Set ((E₁ × E₂) × ℝ) := PaperLib.Optimization.omegaLimitSet y
  have hΩ_val : ∀ (p : (E₁ × E₂) × ℝ) (σ : ℕ → ℕ), StrictMono σ → Tendsto (y ∘ σ) atTop (𝓝 p) →
      E_tilde p ≠ ⊤ ∧ Tendsto (fun j ↦ e (σ j)) atTop (𝓝 (E_tilde p).toReal) := by
    intro p σ hσ_mono hσ_lim
    have hp2 : p.2 = 0 := tendsto_nhds_unique ((continuous_snd.tendsto p).comp hσ_lim)
      (hw_lim.comp ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop))
    obtain ⟨hp1_top, hp1_val⟩ := hH3 p.1 σ hσ_mono ((continuous_fst.tendsto p).comp hσ_lim)
    refine ⟨addAbsRpow_ne_top_iff.2 hp1_top, ?_⟩
    rw [show (E_tilde p).toReal = (E p.1).toReal by
      dsimp [E_tilde]; rw [addAbsRpow_toReal (hbot p.1) hp1_top, hp2, abs_zero,
        Real.zero_rpow hq_pos.ne', add_zero]]
    have hS_sub : Tendsto (fun j ↦ S (σ j + 1)) atTop (𝓝 0) :=
      hS_lim.comp ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop)
    simpa [add_zero] using (hp1_val.add hS_sub).congr fun j ↦ (he_eq (σ j)).symm
  obtain ⟨p₀, hp₀Ω⟩ := PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hy_bdd
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp₀Ω
  obtain ⟨_, hσ₀_val⟩ := hΩ_val p₀ σ₀ hσ₀_mono hσ₀_lim
  let c_star : ℝ := (E_tilde p₀).toReal
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦ le_of_tendsto hσ₀_val
    (eventually_ge_atTop k |>.mono fun j hj ↦ he_anti (hj.trans (hσ₀_mono.id_le j)))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hconv := tendsto_atTop_ciInf he_anti ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    rwa [tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val] at hconv
  have hΩ_const : ∀ p ∈ Ω, E_tilde p = (c_star : EReal) := fun p hp ↦ by
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    obtain ⟨hp_top, hσ_val⟩ := hΩ_val p σ hσ_mono hσ_lim
    rw [← tendsto_nhds_unique hσ_val (he_lim.comp hσ_mono.tendsto_atTop),
      EReal.coe_toReal hp_top (hE_tilde_bot p)]
  have hstep_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    have hsq_sum : Summable (fun k ↦ a * ‖z (k + 2) - z (k + 1)‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ mul_nonneg ha.le (sq_nonneg _)) fun N ↦ by
        have htel : ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := by
          induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        calc ∑ k ∈ Finset.range N, a * ‖z (k + 2) - z (k + 1)‖ ^ 2
            ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) :=
                Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]
          _ = e 0 - e N := htel
          _ ≤ e 0 - c_star := by linarith [hc_le N]
    have hsq0 : Tendsto (fun k ↦ ‖z (k + 2) - z (k + 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha.ne'] using hsq_sum.tendsto_atTop_zero.const_mul a⁻¹
    exact (tendsto_add_atTop_iff_nat 1).1
      (((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsq0).congr fun _ ↦
        Real.sqrt_sq (norm_nonneg _))
  let δ : ℕ → ℝ := fun k ↦ μ k + q * (w (k + 1)) ^ (q - 1)
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦
    add_nonneg (hμ_nn k) (mul_nonneg hq_pos.le (Real.rpow_nonneg (hw_nn _) _))
  have hδ_sum : Summable δ := hμ_sum.add (hw_pow_sum.mul_left q)
  have hrel : ∀ k, ∃ ξ ∈ limitingSubdiff E_tilde (y k),
      ‖ξ‖ ≤ b * ‖z (k + 1) - z k‖ + δ k := fun k ↦ by
    obtain ⟨ξx, hξx_mem, hξx_norm⟩ := hH2 k
    let ξ := ξx.comp (ContinuousLinearMap.fst ℝ (E₁ × E₂) ℝ) +
      (if 0 ≤ w (k + 1) then q * (w (k + 1)) ^ (q - 1)
        else -(q * (-w (k + 1)) ^ (q - 1))) • ContinuousLinearMap.snd ℝ (E₁ × E₂) ℝ
    have hξ_mem : ξ ∈ limitingSubdiff E_tilde (y k) :=
      mem_limitingSubdiff_addAbsRpow_of_mem hq hξx_mem
    have hcomp : ξ.comp (ContinuousLinearMap.inl ℝ (E₁ × E₂) ℝ) = ξx := by
      apply ContinuousLinearMap.ext; intro v; simp [ξ, hw_nn (k + 1)]
    have hnb := norm_le_of_mem_limitingSubdiff_addAbsRpow hq hξ_mem
    rw [hcomp, abs_of_nonneg (hw_nn (k + 1))] at hnb
    exact ⟨ξ, hξ_mem, by dsimp [δ]; linarith⟩
  have hΩ_crit : ∀ p ∈ Ω, (0 : (E₁ × E₂) × ℝ →L[ℝ] ℝ) ∈ limitingSubdiff E_tilde p := fun p hp ↦ by
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    choose ξ hξ_mem hξ_norm using hrel
    have hξ_lim : Tendsto (fun j ↦ ξ (σ j)) atTop (𝓝 (0 : (E₁ × E₂) × ℝ →L[ℝ] ℝ)) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ hξ_norm (σ j)) (by
          simpa using ((hstep_tendsto.comp hσ_mono.tendsto_atTop).const_mul b).add
            (hδ_sum.tendsto_atTop_zero.comp hσ_mono.tendsto_atTop)))
    exact mem_limitingSubdiff_of_tendsto (hE_tilde_bot p)
      (by rw [hΩ_const p hp]; exact EReal.coe_ne_top _) (fun j ↦ hξ_mem (σ j)) hσ_lim
      (by rw [hΩ_const p hp, EReal.toReal_coe]; exact he_lim.comp hσ_mono.tendsto_atTop) hξ_lim
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      rw [← summable_nat_add_iff (k₀ + 1)]
      refine (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦ ?_
      have hk_ge : k₀ ≤ k + k₀ := Nat.le_add_left k₀ k
      have h1 : e (k + k₀ + 1) = c_star :=
        le_antisymm ((he_anti (hk_ge.trans (Nat.le_succ _))).trans_eq hk₀) (hc_le _)
      have h2 : e (k + k₀) = c_star := le_antisymm ((he_anti hk_ge).trans_eq hk₀) (hc_le _)
      have hsq : a * ‖z (k + k₀ + 2) - z (k + k₀ + 1)‖ ^ 2 ≤ 0 := by linarith [he_desc (k + k₀)]
      have hz0 : ‖z (k + k₀ + 2) - z (k + k₀ + 1)‖ = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hsq ha) (sq_nonneg _))
      rw [show k + (k₀ + 1) + 1 = k + k₀ + 2 by omega, show k + (k₀ + 1) = k + k₀ + 1 by omega, hz0]
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := exists_uniform_subdiffKL_of_isCompact
        (PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hy_bdd) ⟨p₀, hp₀Ω⟩ hΩ_const
        (fun p hp ↦ (isSubdiffKLFun_addAbsRpow hkl hq) p ⟨0, hΩ_crit p hp⟩)
      obtain ⟨K, hK⟩ := eventually_atTop.1
        (((PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hy_bdd).eventually
          (Iio_mem_nhds hε_pos)).and
          (he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos))))
      refine summable_of_inexact_kl_telescoping ha hb (fun _ ↦ norm_nonneg _) hδ_nn hδ_sum hKL.1
        he_anti he_desc he_gt (K := K) fun k hk ↦ ?_
      obtain ⟨hdist_k, he_k⟩ := hK k hk
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hrel k
      have hkl_k := hKL.2 (y k) hdist_k (hE_tilde_bot _) (hy_top k) ⟨he_gt k, he_k⟩ ξ hξ_mem
      have hdp : 0 < deriv ψ (e k - c_star) := hKL.1.deriv_pos ⟨sub_pos.2 (he_gt k), by linarith⟩
      exact ⟨he_k, hkl_k.trans (mul_le_mul_of_nonneg_left hξ_norm hdp.le)⟩
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := z) (by simpa [dist_eq_norm, norm_sub_rev] using hsumm))
  exact ⟨hsumm, z_star, hz_lim⟩

end InexactKLDescent

/-! ### Recursive Inexactness Envelope and Summability -/

section RecInexactEnvelope

/-- Recursive inexactness envelope starting from `max g₀ (s 0)` and updated by
`e (k + 1) = max (s (k + 1)) (τ (k + 1) * e k)`. -/
def recInexactEnvelope (g₀ : ℝ) (s τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => max g₀ (s 0)
  | k + 1 => max (s (k + 1)) (τ (k + 1) * recInexactEnvelope g₀ s τ k)

/-- Definitional recursion formula of `VariationalAnalysis.recInexactEnvelope`. -/
theorem recInexactEnvelope_def (g₀ : ℝ) (s τ : ℕ → ℝ) :
    recInexactEnvelope g₀ s τ =
      Nat.rec (max g₀ (s 0)) (fun k prev ↦ max (s (k + 1)) (τ (k + 1) * prev)) := by
  ext k; induction k with | zero => rfl | succ k ih => simp only [recInexactEnvelope, ih]

/-- Initial value of `VariationalAnalysis.recInexactEnvelope`. -/
@[simp, grind =]
theorem recInexactEnvelope_zero (g₀ : ℝ) (s τ : ℕ → ℝ) :
    recInexactEnvelope g₀ s τ 0 = max g₀ (s 0) := rfl

/-- Step recurrence of `VariationalAnalysis.recInexactEnvelope`. -/
@[simp, grind =]
theorem recInexactEnvelope_succ (g₀ : ℝ) (s τ : ℕ → ℝ) (k : ℕ) :
    recInexactEnvelope g₀ s τ (k + 1) =
      max (s (k + 1)) (τ (k + 1) * recInexactEnvelope g₀ s τ k) := rfl

/-- Nonnegativity of `recInexactEnvelope g₀ s τ` when `0 ≤ g₀` and `∀ k, 0 ≤ s k`. -/
theorem recInexactEnvelope_nonneg {g₀ : ℝ} {s τ : ℕ → ℝ}
    (hg₀ : 0 ≤ g₀) (hs : ∀ k, 0 ≤ s k) (k : ℕ) :
    0 ≤ recInexactEnvelope g₀ s τ k := by
  cases k with
  | zero => exact hg₀.trans (le_max_left _ _)
  | succ k => exact (hs (k + 1)).trans (le_max_left _ _)

/-- **Domination by the recursive inexactness envelope**: any sequence `g` satisfying `g 0 ≤ g₀`
and `g (k + 1) ≤ max (s (k + 1)) (τ (k + 1) * g k)` with `τ ≥ 0` is dominated pointwise by
`recInexactEnvelope g₀ s τ`. -/
theorem le_recInexactEnvelope {g₀ : ℝ} {g s τ : ℕ → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (h0 : g 0 ≤ g₀)
    (hstep : ∀ k, g (k + 1) ≤ max (s (k + 1)) (τ (k + 1) * g k)) (k : ℕ) :
    g k ≤ recInexactEnvelope g₀ s τ k := by
  induction k with
  | zero => exact h0.trans (le_max_left _ _)
  | succ k ih =>
    exact (hstep k).trans (max_le_max_left _ (mul_le_mul_of_nonneg_left ih (hτ (k + 1))))

private lemma summable_of_rec_le_add_half {u v : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hv : ∀ k, 0 ≤ v k) (hv_sum : Summable v)
    (hrec : ∃ K, ∀ k ≥ K, u (k + 1) ≤ v (k + 1) + (1 / 2) * u k) :
    Summable u := by
  rcases hrec with ⟨K, hK⟩
  have hsumK : Summable (fun m ↦ v (m + (K + 1))) := (summable_nat_add_iff (K + 1)).2 hv_sum
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, u (K + j + 1) ≤
      2 * (∑' m, v (m + (K + 1))) + u K := fun N ↦ by
    have h1 : ∑ j ∈ Finset.range N, u (K + j + 1) ≤
        (∑ j ∈ Finset.range N, v (K + j + 1)) + (1 / 2) * ∑ j ∈ Finset.range N, u (K + j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hK (K + j) (Nat.le_add_right K j)
    have hv_le : ∑ j ∈ Finset.range N, v (K + j + 1) ≤ ∑' m, v (m + (K + 1)) := by
      calc ∑ j ∈ Finset.range N, v (K + j + 1)
          = ∑ j ∈ Finset.range N, v (j + (K + 1)) :=
              Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
        _ ≤ ∑' m, v (m + (K + 1)) := hsumK.sum_le_tsum (Finset.range N) fun _ _ ↦ hv _
    linarith [sum_range_shift_le hu K N]
  exact (summable_nat_add_iff (K + 1)).1 (summable_of_sum_range_le (fun _ ↦ hu _) fun N ↦ by
    convert hpart N using 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega)

/-- Summability preservation for `recInexactEnvelope` under vanishing contraction factors
`τ k → 0`. -/
theorem summable_recInexactEnvelope {g₀ : ℝ} {s τ : ℕ → ℝ}
    (hg₀ : 0 ≤ g₀) (hs : ∀ k, 0 ≤ s k)
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hs_sum : Summable s) :
    Summable (recInexactEnvelope g₀ s τ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hτ_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine summable_of_rec_le_add_half (recInexactEnvelope_nonneg hg₀ hs) hs hs_sum ⟨K, fun k hk ↦ ?_⟩
  rw [recInexactEnvelope_succ]
  have h1 : τ (k + 1) * recInexactEnvelope g₀ s τ k ≤ (1 / 2) * recInexactEnvelope g₀ s τ k :=
    mul_le_mul_of_nonneg_right (hK (k + 1) (hk.trans (Nat.le_succ k)))
      (recInexactEnvelope_nonneg hg₀ hs k)
  exact max_le
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (recInexactEnvelope_nonneg hg₀ hs k)))
    (h1.trans (le_add_of_nonneg_left (hs (k + 1))))

/-- Quadratic summability preservation for `recInexactEnvelope` under vanishing contraction factors
`τ k → 0`. -/
theorem summable_sq_recInexactEnvelope {g₀ : ℝ} {s τ : ℕ → ℝ}
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hs_sum : Summable (fun k ↦ (s k) ^ 2)) :
    Summable (fun k ↦ (recInexactEnvelope g₀ s τ k) ^ 2) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((by simpa using hτ_lim.pow 2 : Tendsto (fun k ↦ (τ k) ^ 2) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine summable_of_rec_le_add_half (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hs_sum
    ⟨K, fun k hk ↦ ?_⟩
  rw [recInexactEnvelope_succ]
  have hτ_le : (τ (k + 1)) ^ 2 ≤ 1 / 2 := hK (k + 1) (hk.trans (Nat.le_succ k))
  rcases le_total (s (k + 1)) (τ (k + 1) * recInexactEnvelope g₀ s τ k) with hle | hle
  · rw [max_eq_right hle, mul_pow]
    have h1 := mul_le_mul_of_nonneg_right hτ_le (sq_nonneg (recInexactEnvelope g₀ s τ k))
    linarith [sq_nonneg (s (k + 1))]
  · rw [max_eq_left hle]; linarith [sq_nonneg (recInexactEnvelope g₀ s τ k)]

/-- Weighted power summability preservation for `recInexactEnvelope`: for any `p > 0` and
nonnegative `τ k → 0`, `Summable (fun k : ℕ ↦ (k : ℝ) * (s k) ^ p)` implies
`Summable (fun k : ℕ ↦ (k : ℝ) * (recInexactEnvelope g₀ s τ k) ^ p)`. -/
theorem summable_nat_mul_rpow_recInexactEnvelope {g₀ p : ℝ} {s τ : ℕ → ℝ}
    (hp : 0 < p) (hg₀ : 0 ≤ g₀) (hs : ∀ k, 0 ≤ s k) (hτ : ∀ k, 0 ≤ τ k)
    (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hs_sum : Summable (fun k : ℕ ↦ (k : ℝ) * (s k) ^ p)) :
    Summable (fun k : ℕ ↦ (k : ℝ) * (recInexactEnvelope g₀ s τ k) ^ p) := by
  have hτp_lim : Tendsto (fun k ↦ (τ k) ^ p) atTop (𝓝 0) :=
    ((Real.continuous_rpow_const hp.le).tendsto' 0 0 (Real.zero_rpow hp.ne')).comp hτ_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hτp_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine summable_of_rec_le_add_half
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k)
      (Real.rpow_nonneg (recInexactEnvelope_nonneg hg₀ hs k) p))
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (hs k) p)) hs_sum
    ⟨max K₀ 1, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right K₀ 1).trans hk
  have hratio : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  have hτp_le : (τ (k + 1)) ^ p ≤ 1 / 4 :=
    hK₀ (k + 1) (((le_max_left K₀ 1).trans hk).trans (Nat.le_succ k))
  have hrec_nn : 0 ≤ recInexactEnvelope g₀ s τ k := recInexactEnvelope_nonneg hg₀ hs k
  rw [recInexactEnvelope_succ]
  rcases le_total (s (k + 1)) (τ (k + 1) * recInexactEnvelope g₀ s τ k) with hle | hle
  · rw [max_eq_right hle, Real.mul_rpow (hτ (k + 1)) hrec_nn]
    have h1 : ((k + 1 : ℕ) : ℝ) * (τ (k + 1)) ^ p ≤ (1 / 2) * (k : ℝ) := by
      calc ((k + 1 : ℕ) : ℝ) * (τ (k + 1)) ^ p
          ≤ (2 * (k : ℝ)) * (1 / 4) :=
            mul_le_mul hratio hτp_le (Real.rpow_nonneg (hτ (k + 1)) p) (by linarith)
        _ = (1 / 2) * (k : ℝ) := by ring
    have hterm : ((k + 1 : ℕ) : ℝ) * ((τ (k + 1)) ^ p * (recInexactEnvelope g₀ s τ k) ^ p) ≤
        (1 / 2) * ((k : ℝ) * (recInexactEnvelope g₀ s τ k) ^ p) := by
      calc ((k + 1 : ℕ) : ℝ) * ((τ (k + 1)) ^ p * (recInexactEnvelope g₀ s τ k) ^ p)
          = (((k + 1 : ℕ) : ℝ) * (τ (k + 1)) ^ p) * (recInexactEnvelope g₀ s τ k) ^ p := by ring
        _ ≤ ((1 / 2) * (k : ℝ)) * (recInexactEnvelope g₀ s τ k) ^ p :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hrec_nn p)
        _ = (1 / 2) * ((k : ℝ) * (recInexactEnvelope g₀ s τ k) ^ p) := by ring
    exact hterm.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (hs (k + 1)) p)))
  · rw [max_eq_left hle]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg hrec_nn p)))

/-- Polynomial decay `τ₀ / (k + 1) ^ p_τ → 0` as `k → ∞` for any real scale `τ₀` and positive
exponent `p_τ > 0`. -/
theorem tendsto_power_decay (τ₀ : ℝ) {p_τ : ℝ} (hp : 0 < p_τ) :
    Tendsto (fun k : ℕ ↦ τ₀ / ((k : ℝ) + 1) ^ p_τ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end RecInexactEnvelope

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `isSubdiffKLFun_addAbsRpow` on `ℝ × ℝ`: perturbing a
subdifferential KL functional on `ℝ` by `|w| ^ 2` yields a subdifferential KL functional on `ℝ × ℝ`
with a nonempty limiting subdifferential at a nonzero point `(x, 1)`. -/
theorem exists_nontrivial_isSubdiffKLFun_addAbsRpow :
    ∃ (φ : ℝ → EReal) (q : ℝ), 1 < q ∧ IsSubdiffKLFun (addAbsRpow φ q) ∧
      ∃ p : ℝ × ℝ, (limitingSubdiff (addAbsRpow φ q) p).Nonempty := by
  obtain ⟨φ, hkl, x, ξ, hξ⟩ := exists_nontrivial_isSubdiffKLFun
  refine ⟨φ, 2, by norm_num, isSubdiffKLFun_addAbsRpow hkl (by norm_num), (x, 1),
    _, mem_limitingSubdiff_addAbsRpow_of_mem (w := 1) (by norm_num) hξ⟩

/-- `[Nontrivial]` positive witness for `recInexactEnvelope`: a strictly positive geometric source
with polynomial contraction `τ k = 1 / (k + 1)` produces a nonzero summable envelope. -/
theorem exists_nontrivial_summable_recInexactEnvelope :
    ∃ (g₀ : ℝ) (s τ : ℕ → ℝ), 0 < g₀ ∧ (∀ k, 0 ≤ s k) ∧ (∀ k, 0 ≤ τ k) ∧
      Tendsto τ atTop (𝓝 0) ∧ Summable s ∧ Summable (recInexactEnvelope g₀ s τ) ∧
      0 < recInexactEnvelope g₀ s τ 0 := by
  let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ (1 : ℝ)
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ by dsimp [s]; positivity
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ by dsimp [τ]; positivity
  have hs_sum : Summable s := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hτ_lim : Tendsto τ atTop (𝓝 0) := tendsto_power_decay 1 one_pos
  refine ⟨1, s, τ, one_pos, hs_nn, hτ_nn, hτ_lim, hs_sum,
    summable_recInexactEnvelope zero_le_one hs_nn hτ_lim hs_sum, ?_⟩
  simp [s]

/-- `[Nontrivial]` sharpness witness for `recInexactEnvelope`: when `τ k = 1` does not tend to `0`,
even the identically zero (hence summable) source `s ≡ 0` with `g₀ = 1` fails to yield a summable
envelope. -/
theorem exists_nontrivial_not_summable_recInexactEnvelope_of_tau_one :
    ∃ (g₀ : ℝ) (s τ : ℕ → ℝ), 0 ≤ g₀ ∧ (∀ k, 0 ≤ s k) ∧ (∀ k, τ k = 1) ∧
      Summable s ∧ ¬ Summable (recInexactEnvelope g₀ s τ) := by
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 1, zero_le_one, fun _ ↦ le_rfl, fun _ ↦ rfl,
    summable_zero, fun hsum ↦ ?_⟩
  have hconst : ∀ k, recInexactEnvelope 1 (fun _ ↦ 0) (fun _ ↦ 1) k = 1 := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [ih]
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hsum.tendsto_atTop_zero.congr hconst)
  norm_num at h01

end Witnesses

end VariationalAnalysis
