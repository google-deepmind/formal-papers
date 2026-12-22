/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.BranchComparison

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Holomorphic Variation of Hyperelliptic $A$-Periods and Contour Desingularization

Building on `PaperLib.Analysis.HyperellipticPeriod.BranchComparison`, this module establishes
parametric complex differentiability for anchored contour integrals and quadratic-cap desingularized
branch-point integrals, and proves complex differentiability of the canonical hyperelliptic
$A$-period matrix `periodA` along complex moduli families.

## Main declarations

- `Hyperelliptic.differentiableOn_collarCurveIntegral_anchoredSqrt`: parametric complex
  differentiability of `w ↦ ∫ t in a..b, γ' t * ((γ t)^i / anchoredSqrt c r w₀ w (γ t))` along
  fixed smooth curves inside a separating collar.
- `Hyperelliptic.exists_ball_periodA_anchored`: local anchored-branch representation
  `A_loc w = ε(w) • periodA (c w) (r w)` on a ball around `w₀` (with `ε(w) = ±1`, and `ε(w) = 1`
  whenever `c w₀ ∈ Complex.slitPlane`).
- `Hyperelliptic.differentiableOn_periodA`: complex differentiability of
  `w ↦ periodA (c w) (r w)` on open sets `U ⊆ ℂ` when `c w ∈ Complex.slitPlane`,
  `IsOrderedModuli (r w)`, and every non-initial branch point `r w k` (`k ≠ 0`) lies in
  `Complex.slitPlane`.
- `Hyperelliptic.exists_primitive_on_slitAnnulus`: existence of a holomorphic contour primitive on
  open slit annuli `{x ∈ Complex.slitPlane | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`.
- `Hyperelliptic.contourIntegral_eq_on_slitAnnulus`: path independence of contour integrals of
  holomorphic functions on open slit annuli `{x ∈ Complex.slitPlane | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`.
- `Hyperelliptic.exists_quadraticCap_holomorphic`: local holomorphicity and desingularization of
  quadratic endpoint-cap integrals `q(w, u) = r w k₀ + u^2 * (p - r w k₀)` anchored at a collar
  point `p`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Matrix Matrix.Norms.Elementwise Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Parametric integral differentiability and holomorphicity of `periodA` -/

section PeriodAVariation

private lemma cpow_half_sq' (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma mem_slitPlane_of_norm_sub_one_lt_one' {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
  linarith [abs_lt.mp (h1.trans_lt hw)]

private lemma continuousOn_finset_sum_aux' {X : Type*} [TopologicalSpace X]
    {ι : Type*} (u : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℂ)) s)
  | insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x _ ↦ Finset.sum_insert ha

private lemma continuousOn_finset_prod_aux' {X : Type*} [TopologicalSpace X]
    {ι : Type*} (u : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (1 : ℂ)) s)
  | insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x _ ↦ Finset.prod_insert ha

/-- Parametric complex differentiability of `w ↦ ∫ t in a..b, F w t` when `F` and its `w`-derivative
are jointly continuous on `V ×ˢ [[a, b]]`. -/
private lemma differentiableAt_intervalIntegral_of_continuousOn {F : ℂ → ℝ → ℂ}
    {V : Set ℂ} (hV : IsOpen V) {w₀ : ℂ} (hw₀ : w₀ ∈ V) {a b : ℝ}
    (hF_cont : ContinuousOn F.uncurry (V ×ˢ uIcc a b))
    (hF_diff : ∀ t ∈ uIcc a b, DifferentiableOn ℂ (fun w ↦ F w t) V)
    (hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ deriv (fun w ↦ F w p.2) p.1) (V ×ˢ uIcc a b)) :
    DifferentiableAt ℂ (fun w ↦ ∫ t in a..b, F w t) w₀ := by
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (hV.mem_nhds hw₀) hF_cont hF_diff ?_).differentiableAt
  have heq : EqOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w p.2) p.1)
      (fun p : ℂ × ℝ ↦ deriv (fun w ↦ F w p.2) p.1 • ContinuousLinearMap.id ℂ ℂ)
      (V ×ˢ uIcc a b) := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    ext
    have hd := ((hF_diff t ht w hw).differentiableAt (hV.mem_nhds hw)).hasDerivAt.hasFDerivAt.fderiv
    simp [hd, smul_eq_mul]
  exact (hF'_cont.smul continuousOn_const).congr heq

/-- Collar validity of `anchoredSqrt` at fixed `w` and `x` when `‖r w k - r w₀ k‖ < Δ_m / 8`. -/
private lemma collar_anchoredSqrt_hypotheses {g : ℕ} {r : ℂ → Fin (2 * g + 1) → ℂ} {w₀ : ℂ}
    (hr₀ : IsOrderedModuli (r w₀)) (m : Fin g) {w x : ℂ}
    (hwr : ∀ k : Fin (2 * g + 1),
      ‖r w k - r w₀ k‖ <
        (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 8)
    (hx1 : ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ +
      (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4 < ‖x‖)
    (hx2 : ‖x‖ < ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ -
      (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4) :
    (∀ j : Fin g, x ∉ spiralSeg (r w₀) ⟨2 * j.val, by omega⟩ '' Icc 0 1) ∧
    (∀ t : ℝ, 0 ≤ t → x ≠ r w (Fin.last (2 * g)) +
      (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))) ∧
    (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖) ∧
    (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) := by
  let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
  have hΔ_pos : 0 < Δ_m := sub_pos.mpr
    (hr₀ (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) < ⟨2 * m.val + 2, by omega⟩ from
      Nat.lt_succ_self _))
  have hx_gap : ∀ k : Fin (2 * g + 1), Δ_m / 4 ≤ |‖x‖ - ‖r w₀ k‖| := fun k ↦ by
    by_cases hk : k.val ≤ 2 * m.val + 1
    · have hle := hr₀.monotone (show k ≤ ⟨2 * m.val + 1, by omega⟩ from hk)
      rw [abs_of_pos (by linarith)]; linarith
    · have hge := hr₀.monotone (show ⟨2 * m.val + 2, by omega⟩ ≤ k from by
        change 2 * m.val + 2 ≤ k.val; omega)
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hmem
    have hnot := notMem_spiralBranchCuts_of_norm_mem_Ioo hr₀ m ⟨by linarith, by linarith⟩
    exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨j, hmem⟩))
  · intro t ht heq
    have hray0 : ‖r w₀ (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))‖ =
        ‖r w₀ (Fin.last (2 * g))‖ + t := by
      have hsr : spiralRay (r w₀) t = r w₀ (Fin.last (2 * g)) +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)) := by
        rw [spiralRay_def, ofReal_add, add_mul, ← eq_norm_mul_exp_spiralArg]
      rw [← hsr, norm_spiralRay_eq (r w₀) ht]
    have htri : (‖r w₀ (Fin.last (2 * g))‖ + t) -
        ‖r w (Fin.last (2 * g)) - r w₀ (Fin.last (2 * g))‖ ≤ ‖x‖ := by
      rw [heq, ← hray0]
      have h1 := norm_sub_norm_le
        (r w₀ (Fin.last (2 * g)) +
          (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ)))
        (r w₀ (Fin.last (2 * g)) - r w (Fin.last (2 * g)))
      rw [norm_sub_rev (r w₀ _) (r w _)] at h1
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
    have h2_le := hr₀.monotone (Fin.le_last (⟨2 * m.val + 2, by omega⟩ : Fin (2 * g + 1)))
    linarith [hwr (Fin.last (2 * g)), ht]
  · intro k
    exact (hwr k).trans_le (by linarith [hx_gap k, abs_norm_sub_norm_le x (r w₀ k)])
  · intro k
    have h1 : ‖x - r w₀ k‖ - ‖r w k - r w₀ k‖ ≤ ‖x - r w k‖ := by
      calc ‖x - r w₀ k‖ - ‖r w k - r w₀ k‖
          ≤ ‖(x - r w₀ k) - (r w k - r w₀ k)‖ := norm_sub_norm_le _ _
        _ = ‖x - r w k‖ := by ring_nf
    linarith [hwr k, hx_gap k, abs_norm_sub_norm_le x (r w₀ k)]

/-- Parametric holomorphicity of a smooth contour integral
`∫ t in a..b, γ' t * (γ t^i / anchoredSqrt)` along any fixed curve `γ : ℝ → ℂ` lying inside the
separating collar `(R_in m, R_out m)`. -/
theorem differentiableOn_collarCurveIntegral_anchoredSqrt {g : ℕ}
    {U : Set ℂ} {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) {w₀ : ℂ} (hc₀ : c w₀ ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr₀ : IsOrderedModuli (r w₀)) (i m : Fin g) {V : Set ℂ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ U) (hc_ne : ∀ w ∈ V, c w ≠ 0)
    (hc_dist : ∀ w ∈ V, ‖c w - c w₀‖ < ‖c w₀‖)
    (hwr : ∀ w ∈ V, ∀ k : Fin (2 * g + 1),
      ‖r w k - r w₀ k‖ <
        (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 8)
    {a b : ℝ} {γ γ' : ℝ → ℂ}
    (hγ_cont : ContinuousOn γ (uIcc a b)) (hγ'_cont : ContinuousOn γ' (uIcc a b))
    (hγ_collar : ∀ t ∈ uIcc a b,
      ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ +
        (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4 < ‖γ t‖ ∧
      ‖γ t‖ < ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ -
        (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4) :
    DifferentiableOn ℂ
      (fun w ↦ ∫ t in a..b, γ' t * ((γ t) ^ i.val / anchoredSqrt c r w₀ w (γ t))) V := by
  have hK_seg : ∀ x ∈ γ '' uIcc a b, ∀ j : Fin g,
      x ∉ spiralSeg (r w₀) ⟨2 * j.val, by omega⟩ '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩ j hmem
    have hcol := hγ_collar t ht
    have hΔ_nn : 0 ≤ ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ :=
      sub_nonneg.mpr (hr₀.monotone (by change 2 * m.val + 1 ≤ 2 * m.val + 2; omega))
    have hnot := notMem_spiralBranchCuts_of_norm_mem_Ioo hr₀ m
      ⟨by linarith [hcol.1], by linarith [hcol.2]⟩
    exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨j, hmem⟩))
  have hK_ok : ∀ w ∈ V, ∀ x ∈ γ '' uIcc a b,
      (∀ t : ℝ, 0 ≤ t → x ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w₀ k‖) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖x - r w k‖) := by
    rintro w hw _ ⟨t, ht, rfl⟩
    exact (collar_anchoredSqrt_hypotheses hr₀ m (hwr w hw)
      (hγ_collar t ht).1 (hγ_collar t ht).2).2
  have hc_V : DifferentiableOn ℂ c V := hc.mono hV_sub
  have hr_V : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) V := fun k ↦ (hr k).mono hV_sub
  have hanc_prod : ContinuousOn (fun p : ℂ × ℝ ↦ anchoredSqrt c r w₀ p.1 (γ p.2))
      (V ×ˢ uIcc a b) :=
    continuousOn_anchoredSqrt
      (fun p hp ↦ (hc_V.continuousOn p.1 hp.1).comp continuousWithinAt_fst fun _ hq ↦ hq.1) hc₀
      (fun p hp ↦ hc_dist p.1 hp.1)
      (fun k p hp ↦ ((hr_V k).continuousOn p.1 hp.1).comp continuousWithinAt_fst fun _ hq ↦ hq.1)
      (fun p hp ↦ (hγ_cont p.2 hp.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2)
      (fun p hp ↦ hK_seg (γ p.2) (mem_image_of_mem γ hp.2))
      (fun p hp ↦ (hK_ok p.1 hp.1 (γ p.2) (mem_image_of_mem γ hp.2)).1)
      (fun p hp ↦ (hK_ok p.1 hp.1 (γ p.2) (mem_image_of_mem γ hp.2)).2.1)
      (fun p hp ↦ (hK_ok p.1 hp.1 (γ p.2) (mem_image_of_mem γ hp.2)).2.2)
  have hdanc_VK : ContinuousOn
      (fun p : ℂ × ℂ ↦ deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ p.2) p.1) (V ×ˢ (γ '' uIcc a b)) :=
    continuousOn_deriv_anchoredSqrt_left hV_open hc_V hc₀ hc_dist hr_V hr₀ hc_ne
      hK_seg
      (fun w hw x hx ↦ (hK_ok w hw x hx).1)
      (fun w hw x hx ↦ (hK_ok w hw x hx).2.1)
      (fun w hw x hx ↦ (hK_ok w hw x hx).2.2)
  have hdanc_prod : ContinuousOn
      (fun p : ℂ × ℝ ↦ deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ (γ p.2)) p.1) (V ×ˢ uIcc a b) :=
    fun p hp ↦ by
      have hfst_p : ContinuousWithinAt (fun q : ℂ × ℝ ↦ q.1) (V ×ˢ uIcc a b) p :=
        continuousWithinAt_fst
      have hγ_p : ContinuousWithinAt (fun q : ℂ × ℝ ↦ γ q.2) (V ×ˢ uIcc a b) p :=
        (hγ_cont p.2 hp.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2
      exact ContinuousWithinAt.comp
        (g := fun p : ℂ × ℂ ↦ deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ p.2) p.1)
        (f := fun q : ℂ × ℝ ↦ (q.1, γ q.2))
        (t := V ×ˢ (γ '' uIcc a b))
        (hdanc_VK (p.1, γ p.2) ⟨hp.1, mem_image_of_mem γ hp.2⟩)
        (hfst_p.prodMk hγ_p) fun _ hq ↦ ⟨hq.1, mem_image_of_mem γ hq.2⟩
  have hanc_ne_prod : ∀ p ∈ V ×ˢ uIcc a b, anchoredSqrt c r w₀ p.1 (γ p.2) ≠ 0 := fun p hp ↦
    anchoredSqrt_ne_zero hc₀ hr₀ (hc_ne p.1 hp.1) (hK_seg (γ p.2) (mem_image_of_mem γ hp.2))
      fun k heq ↦ by
        have hlt := (hK_ok p.1 hp.1 (γ p.2) (mem_image_of_mem γ hp.2)).2.2 k
        rw [heq, sub_self, norm_zero] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt
  have hF_cont : ContinuousOn
      (Function.uncurry fun w t ↦ γ' t * ((γ t) ^ i.val / anchoredSqrt c r w₀ w (γ t)))
      (V ×ˢ uIcc a b) := fun p hp ↦ by
    have h1 : ContinuousWithinAt (fun q : ℂ × ℝ ↦ γ' q.2) (V ×ˢ uIcc a b) p :=
      (hγ'_cont p.2 hp.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2
    have h2 : ContinuousWithinAt (fun q : ℂ × ℝ ↦ (γ q.2) ^ i.val) (V ×ˢ uIcc a b) p :=
      ((hγ_cont p.2 hp.2).pow i.val).comp continuousWithinAt_snd fun _ hq ↦ hq.2
    exact h1.mul (h2.div (hanc_prod p hp) (hanc_ne_prod p hp))
  have hF_hasDeriv : ∀ p ∈ V ×ˢ uIcc a b,
      HasDerivAt (fun ζ ↦ γ' p.2 * ((γ p.2) ^ i.val / anchoredSqrt c r w₀ ζ (γ p.2)))
        (-(γ' p.2 * (γ p.2) ^ i.val * deriv (fun ζ ↦ anchoredSqrt c r w₀ ζ (γ p.2)) p.1) /
          (anchoredSqrt c r w₀ p.1 (γ p.2)) ^ 2) p.1 := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    have hK_mem : γ t ∈ γ '' uIcc a b := mem_image_of_mem γ ht
    have hd_a : DifferentiableAt ℂ (fun ζ ↦ anchoredSqrt c r w₀ ζ (γ t)) w :=
      differentiableAt_anchoredSqrt_left
        ((hc_V w hw).differentiableAt (hV_open.mem_nhds hw)) hc₀ (hc_dist w hw)
        (fun k ↦ ((hr_V k) w hw).differentiableAt (hV_open.mem_nhds hw))
        (hK_ok w hw (γ t) hK_mem).1 (hK_ok w hw (γ t) hK_mem).2.1 (hK_ok w hw (γ t) hK_mem).2.2
    have hne : anchoredSqrt c r w₀ w (γ t) ≠ 0 := hanc_ne_prod (w, t) ⟨hw, ht⟩
    have hd_inv := (hd_a.hasDerivAt.fun_inv hne).const_mul (γ' t * (γ t) ^ i.val)
    refine (hd_inv.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_deriv
      (by dsimp only; ring)
    dsimp only; rw [div_eq_mul_inv, mul_assoc]
  have hF_diff : ∀ t ∈ uIcc a b, DifferentiableOn ℂ
      (fun w ↦ γ' t * ((γ t) ^ i.val / anchoredSqrt c r w₀ w (γ t))) V :=
    fun t ht w hw ↦ (hF_hasDeriv (w, t) ⟨hw, ht⟩).differentiableAt.differentiableWithinAt
  have hF'_cont : ContinuousOn
      (fun p : ℂ × ℝ ↦
        deriv (fun w ↦ γ' p.2 * ((γ p.2) ^ i.val / anchoredSqrt c r w₀ w (γ p.2))) p.1)
      (V ×ˢ uIcc a b) := by
    refine ContinuousOn.congr ?_ (fun p hp ↦ (hF_hasDeriv p hp).deriv)
    intro p hp
    have h1 : ContinuousWithinAt (fun q : ℂ × ℝ ↦ γ' q.2) (V ×ˢ uIcc a b) p :=
      (hγ'_cont p.2 hp.2).comp continuousWithinAt_snd fun _ hq ↦ hq.2
    have h2 : ContinuousWithinAt (fun q : ℂ × ℝ ↦ (γ q.2) ^ i.val) (V ×ˢ uIcc a b) p :=
      ((hγ_cont p.2 hp.2).pow i.val).comp continuousWithinAt_snd fun _ hq ↦ hq.2
    exact (((h1.mul h2).mul (hdanc_prod p hp)).neg).div
      ((hanc_prod p hp).pow 2) (pow_ne_zero 2 (hanc_ne_prod p hp))
  intro w hw
  exact (differentiableAt_intervalIntegral_of_continuousOn hV_open hw
    hF_cont hF_diff hF'_cont).differentiableWithinAt

/-- Local anchored-branch holomorphicity of `periodA`: near any `w₀ ∈ U`, if every non-initial
branch point lies in `Complex.slitPlane`, there is a ball `ball w₀ δ ⊆ U` on which
`w ↦ ε(w) • periodA (c w) (r w)` equals the holomorphic anchored-branch circle-integral matrix! -/
theorem exists_ball_periodA_anchored {g : ℕ} (hg : 1 ≤ g)
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ∃ δ > 0, ball w₀ δ ⊆ U ∧
      ∃ A_loc : ℂ → Matrix (Fin g) (Fin g) ℂ,
        DifferentiableOn ℂ A_loc (ball w₀ δ) ∧
        ∀ w ∈ ball w₀ δ, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          (c w₀ ∈ Complex.slitPlane → ε = 1) ∧
          A_loc w = ε • periodA (c w) (r w) ∧
          ∀ m : Fin g,
            let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
            let R_in := ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ + Δ_m / 4
            let R_out := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - Δ_m / 4
            ‖r w ⟨2 * m.val + 1, by omega⟩‖ < R_in ∧
            R_out < ‖r w ⟨2 * m.val + 2, by omega⟩‖ ∧
            (∀ x : ℂ, R_in < ‖x‖ → ‖x‖ < R_out →
              anchoredSqrt c r w₀ w x = ε * spiralSqrt (c w) (r w) x) := by
  have hc₀ : c w₀ ≠ 0 := hc_ne w₀ hw₀
  have hr₀ : IsOrderedModuli (r w₀) := hr_mod w₀ hw₀
  obtain ⟨δ₁, hδ₁, hsub₁, hcol₁⟩ :=
    exists_anchoredSqrt_collar_and_sign hg hU hc hc_ne hr hr_mod hr_slit hw₀
  let gaps_m : Fin g → ℝ := fun m ↦
    (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 8
  have hgaps_pos : ∀ m : Fin g, 0 < gaps_m m := fun m ↦ div_pos
    (sub_pos.mpr (hr₀ (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) <
      ⟨2 * m.val + 2, by omega⟩ from Nat.lt_succ_self _))) (by norm_num)
  have hne_g : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
  let η : ℝ := Finset.univ.inf' hne_g gaps_m
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hne_g).mpr fun m _ ↦ hgaps_pos m
  have hev_r : (⋂ k : Fin (2 * g + 1), {w | ‖r w k - r w₀ k‖ < η}) ∈ 𝓝 w₀ :=
    Filter.iInter_mem.mpr fun k ↦ by
      have hr_at := ((hr k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact Filter.mem_of_superset (hr_at (Metric.ball_mem_nhds _ hη_pos))
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hev_r
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  let V : Set ℂ := ball w₀ δ
  have hV_sub₁ : V ⊆ ball w₀ δ₁ := ball_subset_ball (min_le_left _ _)
  have hV_sub₂ : V ⊆ ⋂ k : Fin (2 * g + 1), {w | ‖r w k - r w₀ k‖ < η} :=
    (ball_subset_ball (min_le_right _ _)).trans hball₂
  have hV_sub_U : V ⊆ U := hV_sub₁.trans hsub₁
  let A_loc : ℂ → Matrix (Fin g) (Fin g) ℂ := fun w ↦ Matrix.of fun i m ↦
    ∮ x in C(0, midRadius (r w₀) m), x ^ i.val / anchoredSqrt c r w₀ w x
  refine ⟨δ, hδ_pos, hV_sub_U, A_loc, ?_, ?_⟩
  · refine differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun m ↦ ?_
    change DifferentiableOn ℂ
      (fun w ↦ ∮ x in C(0, midRadius (r w₀) m), x ^ i.val / anchoredSqrt c r w₀ w x) V
    have hR₀_pos : 0 < midRadius (r w₀) m := (norm_nonneg _).trans_lt (midRadius_mem_Ioo hr₀ m).1
    have hrew : (fun w ↦ ∮ x in C(0, midRadius (r w₀) m), x ^ i.val / anchoredSqrt c r w₀ w x) =
        fun w ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 (midRadius (r w₀) m)) θ *
            ((circleMap 0 (midRadius (r w₀) m) θ) ^ i.val /
              anchoredSqrt c r w₀ w (circleMap 0 (midRadius (r w₀) m) θ)) :=
      funext fun w ↦ by simp [circleIntegral, smul_eq_mul]
    rw [hrew]
    exact differentiableOn_collarCurveIntegral_anchoredSqrt hc hc₀ hr hr₀ i m
      isOpen_ball hV_sub_U (fun w hw ↦ hc_ne w (hV_sub_U hw))
      (fun w hw ↦ (hcol₁ w (hV_sub₁ hw)).1.trans (half_lt_self (norm_pos_iff.mpr hc₀)))
      (fun w hw k ↦ (Set.mem_iInter.mp (hV_sub₂ hw) k).trans_le
        (Finset.inf'_le gaps_m (Finset.mem_univ m)))
      (continuous_circleMap 0 (midRadius (r w₀) m)).continuousOn
      ((continuous_circleMap 0 (midRadius (r w₀) m)).mul continuous_const |>.congr
        fun θ ↦ (deriv_circleMap 0 (midRadius (r w₀) m) θ).symm).continuousOn
      (fun θ _ ↦ by
        rw [norm_circleMap_zero, abs_of_pos hR₀_pos, midRadius_def]
        have hm := midRadius_mem_Ioo hr₀ m
        rw [midRadius_def] at hm
        constructor <;> linarith [hm.1, hm.2])
  · intro w hw
    obtain ⟨_, ε, hε_pm, hε_one, hcol_w⟩ := hcol₁ w (hV_sub₁ hw)
    have hε_inv : ε⁻¹ = ε := by rcases hε_pm with rfl | rfl <;> norm_num
    refine ⟨ε, hε_pm, hε_one, ?_, hcol_w⟩
    ext i m
    simp only [A_loc, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hm_w := hcol_w m
    have hR₀_mem0 := midRadius_mem_Ioo hr₀ m
    have hR₀_in : ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ +
        (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4 <
        midRadius (r w₀) m := by
      rw [midRadius_def] at hR₀_mem0 ⊢; linarith [hR₀_mem0.1, hR₀_mem0.2]
    have hR₀_out : midRadius (r w₀) m <
        ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ -
          (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4 := by
      rw [midRadius_def] at hR₀_mem0 ⊢; linarith [hR₀_mem0.1, hR₀_mem0.2]
    have hR₀_pos : 0 < midRadius (r w₀) m := (norm_nonneg _).trans_lt hR₀_mem0.1
    rw [periodA_eq_circleIntegral (hc_ne w (hV_sub_U hw)) (hr_mod w (hV_sub_U hw)) i m
      (hm_w.1.trans hR₀_in) (hR₀_out.trans hm_w.2.1)]
    have hcongr : EqOn (fun x : ℂ ↦ x ^ i.val / anchoredSqrt c r w₀ w x)
        (fun x : ℂ ↦ ε * (x ^ i.val / spiralSqrt (c w) (r w) x))
        (sphere (0 : ℂ) (midRadius (r w₀) m)) := fun x hx ↦ by
      have hnorm : ‖x‖ = midRadius (r w₀) m := mem_sphere_zero_iff_norm.mp hx
      dsimp only
      rw [hm_w.2.2 x (hnorm.symm ▸ hR₀_in) (hnorm.symm ▸ hR₀_out),
        div_mul_eq_div_div_swap, div_eq_mul_inv, hε_inv, mul_comm]
    rw [circleIntegral.integral_congr hR₀_pos.le hcongr, circleIntegral.integral_const_mul]

/-- **Holomorphic variation of the hyperelliptic `A`-period matrix.**
If `U ⊆ ℂ` is open, `c : ℂ → ℂ` and `r : ℂ → Fin (2 * g + 1) → ℂ` are complex differentiable on `U`,
`c w ∈ Complex.slitPlane`, `IsOrderedModuli (r w)`, and every non-initial branch point `r w k`
(`k ≠ 0`) lies in `Complex.slitPlane` for all `w ∈ U`, then `w ↦ periodA (c w) (r w)` is complex
differentiable on `U`. -/
theorem differentiableOn_periodA {g : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U)
    (hc_slit : ∀ w ∈ U, c w ∈ Complex.slitPlane)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    (hr_slit : ∀ w ∈ U, ∀ k : Fin (2 * g + 1), k ≠ 0 → r w k ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun w ↦ periodA (c w) (r w)) U := by
  by_cases hg : 1 ≤ g
  · intro w₀ hw₀
    obtain ⟨δ, hδ, _, A_loc, hA_diff, hA_eq⟩ := exists_ball_periodA_anchored hg hU hc
      (fun w hw ↦ Complex.slitPlane_ne_zero (hc_slit w hw)) hr hr_mod hr_slit hw₀
    have hev : (fun w ↦ periodA (c w) (r w)) =ᶠ[𝓝 w₀] A_loc := by
      filter_upwards [ball_mem_nhds w₀ hδ] with w hw
      obtain ⟨ε, _, hε1, heq, _⟩ := hA_eq w hw
      rw [heq, hε1 (hc_slit w₀ hw₀), one_smul]
    exact ((hA_diff w₀ (mem_ball_self hδ)).differentiableAt
      (ball_mem_nhds w₀ hδ)).congr_of_eventuallyEq hev |>.differentiableWithinAt
  · have hg0 : g = 0 := by omega
    subst hg0
    exact differentiableOn_pi.mpr fun i ↦ Fin.elim0 i

end PeriodAVariation

/-! ### 2. Holomorphic variation of `periodB` and `normalizedPeriodMatrix` -/

section PeriodBVariation

/-- Rectangle primitive theorem: on any open rectangle `R = Ioo u₁ u₂ ×ℂ Ioo v₁ v₂`, every complex
differentiable function `h : ℂ → ℂ` admits an explicit holomorphic primitive `H`. -/
private lemma exists_hasDerivAt_on_openRect {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Ioo u₁ u₂ ×ℂ Ioo v₁ v₂)) :
    ∃ H : ℂ → ℂ, ∀ z ∈ Ioo u₁ u₂ ×ℂ Ioo v₁ v₂, HasDerivAt H (h z) z := by
  let x₀ : ℝ := (u₁ + u₂) / 2
  let y₀ : ℝ := (v₁ + v₂) / 2
  have hx₀ : x₀ ∈ Ioo u₁ u₂ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hy₀ : y₀ ∈ Ioo v₁ v₂ := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  have hopen : IsOpen (Ioo u₁ u₂ ×ℂ Ioo v₁ v₂) := isOpen_Ioo.reProdIm isOpen_Ioo
  let H : ℂ → ℂ := fun z ↦
    (∫ x in x₀..z.re, h ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
      Complex.I * ∫ y in y₀..z.im, h ((z.re : ℂ) + (y : ℂ) * Complex.I)
  refine ⟨H, fun z hz ↦ ?_⟩
  have hh_cont : ContinuousOn h (Ioo u₁ u₂ ×ℂ Ioo v₁ v₂) := hh.continuousOn
  have hh_at_z : ContinuousAt h z := (hh z hz).differentiableAt (hopen.mem_nhds hz) |>.continuousAt
  have huIcc_sub : ∀ {u v a b x : ℝ}, a ∈ Ioo u v → b ∈ Ioo u v → x ∈ [[a, b]] → x ∈ Ioo u v :=
    fun {u v a b x} ha hb hx ↦ by
      rcases le_total a b with hle | hle
      · rw [Set.uIcc_of_le hle] at hx; exact ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
      · rw [Set.uIcc_of_ge hle] at hx; exact ⟨hb.1.trans_le hx.1, hx.2.trans_lt ha.2⟩
  have hint_x : ∀ {a b y : ℝ}, a ∈ Ioo u₁ u₂ → b ∈ Ioo u₁ u₂ → y ∈ Ioo v₁ v₂ →
      IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    fun {a b y} ha hb hy ↦ (hh_cont.comp
      (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I).continuousOn
      fun x hx ↦ ⟨by simpa using huIcc_sub ha hb hx, by simpa using hy⟩).intervalIntegrable
  have hint_y : ∀ {a b x : ℝ}, x ∈ Ioo u₁ u₂ → a ∈ Ioo v₁ v₂ → b ∈ Ioo v₁ v₂ →
      IntervalIntegrable (fun y : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    fun {a b x} hx ha hb ↦ (hh_cont.comp
      (by fun_prop : Continuous fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I).continuousOn
      fun y hy ↦ ⟨by simpa using hx, by simpa using huIcc_sub ha hb hy⟩).intervalIntegrable
  have hdiff_H : ∀ w ∈ Ioo u₁ u₂ ×ℂ Ioo v₁ v₂,
      H w - H z = (∫ x in z.re..w.re, h ((x : ℂ) + (z.im : ℂ) * Complex.I)) +
        Complex.I * ∫ y in z.im..w.im, h ((w.re : ℂ) + (y : ℂ) * Complex.I) := by
    intro w hw
    let z₁ : ℂ := (z.re : ℂ) + (y₀ : ℂ) * Complex.I
    let w₁ : ℂ := (w.re : ℂ) + (z.im : ℂ) * Complex.I
    have hz₁_re : z₁.re = z.re := by simp [z₁]
    have hz₁_im : z₁.im = y₀ := by simp [z₁]
    have hw₁_re : w₁.re = w.re := by simp [w₁]
    have hw₁_im : w₁.im = z.im := by simp [w₁]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z₁ w₁
      (hh.mono fun ζ hζ ↦ ⟨huIcc_sub (hz₁_re ▸ hz.1) (hw₁_re ▸ hw.1) hζ.1,
        huIcc_sub (hz₁_im ▸ hy₀) (hw₁_im ▸ hz.2) hζ.2⟩)
    simp only [hz₁_re, hz₁_im, hw₁_re, hw₁_im, smul_eq_mul] at hrect
    have hx_split := intervalIntegral.integral_add_adjacent_intervals
      (hint_x hx₀ hz.1 hy₀) (hint_x hz.1 hw.1 hy₀)
    have hy_split := intervalIntegral.integral_add_adjacent_intervals
      (hint_y hw.1 hy₀ hz.2) (hint_y hw.1 hz.2 hw.2)
    dsimp only [H]
    linear_combination -hx_split - Complex.I * hy_split + hrect
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball_R⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  obtain ⟨δ₂, hδ₂, hball_ε⟩ := Metric.mem_nhds_iff.mp
    (hh_at_z (Metric.ball_mem_nhds (h z) (half_pos hε)))
  filter_upwards [Metric.ball_mem_nhds z (lt_min hδ₁ hδ₂)] with w hw
  have hw_R : w ∈ Ioo u₁ u₂ ×ℂ Ioo v₁ v₂ :=
    hball_R (ball_subset_ball (min_le_left _ _) hw)
  have hw_dist : ‖w - z‖ < δ₂ := by
    simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball (min_le_right _ _) hw
  have hlin : (w - z) * h z =
      (∫ _x in z.re..w.re, h z) + Complex.I * ∫ _y in z.im..w.im, h z := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
      Complex.real_smul, Complex.real_smul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + Complex.I * ((w.im - z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  have hrem : H w - H z - (w - z) * h z =
      (∫ x in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)) +
        Complex.I * ∫ y in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z) := by
    rw [hdiff_H w hw_R, hlin,
      intervalIntegral.integral_sub (hint_x hz.1 hw_R.1 hz.2) intervalIntegrable_const,
      intervalIntegral.integral_sub (hint_y hw_R.1 hz.2 hw_R.2) intervalIntegrable_const]
    ring
  rw [smul_eq_mul, hrem]
  have hb_x : ∀ x ∈ Ι z.re w.re, ‖h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z‖ ≤ ε / 2 := by
    intro x hx
    have hxd : ‖((x : ℂ) + (z.im : ℂ) * Complex.I) - z‖ ≤ ‖w - z‖ := by
      have heq : ((x : ℂ) + (z.im : ℂ) * Complex.I) - z = ((x - z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hx_le : |x - z.re| ≤ |w.re - z.re| := by
        rcases le_total z.re w.re with hle | hle
        · rw [Set.uIoc_of_le hle] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
        · rw [Set.uIoc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
      exact hx_le.trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z))
    exact (mem_ball_iff_norm.mp (hball_ε (mem_ball_iff_norm.mpr (hxd.trans_lt hw_dist)))).le
  have hb_y : ∀ y ∈ Ι z.im w.im, ‖h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z‖ ≤ ε / 2 := by
    intro y hy
    have hyd : ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ ≤ ‖w - z‖ := by
      have hy_le : |y - z.im| ≤ |w.im - z.im| := by
        rcases le_total z.im w.im with hle | hle
        · rw [Set.uIoc_of_le hle] at hy
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
        · rw [Set.uIoc_of_ge hle] at hy
          rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]; linarith [hy.1]
      have hsq : ‖((w.re : ℂ) + (y : ℂ) * Complex.I) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        have hre : (((w.re : ℂ) + (y : ℂ) * Complex.I) - z).re = (w - z).re := by simp
        have him : (((w.re : ℂ) + (y : ℂ) * Complex.I) - z).im = y - z.im := by simp
        simp only [Complex.normSq_apply, hre, him, Complex.sub_im]
        have hsq_im : (y - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy_le 2
        linarith
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith)
    exact (mem_ball_iff_norm.mp (hball_ε (mem_ball_iff_norm.mpr (hyd.trans_lt hw_dist)))).le
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb_x
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hb_y
  have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  calc ‖(∫ x in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)) +
          Complex.I * ∫ y in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z)‖
      ≤ ‖∫ x in z.re..w.re, (h ((x : ℂ) + (z.im : ℂ) * Complex.I) - h z)‖ +
          ‖Complex.I * ∫ y in z.im..w.im, (h ((w.re : ℂ) + (y : ℂ) * Complex.I) - h z)‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 * |w.re - z.re| + ε / 2 * |w.im - z.im| := by
        rw [norm_mul, Complex.norm_I, one_mul]; linarith
    _ ≤ ε / 2 * ‖w - z‖ + ε / 2 * ‖w - z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
          (mul_le_mul_of_nonneg_left him_le (by positivity))
    _ = ε * ‖w - z‖ := by ring

/-- Existence of a contour primitive on an open slit-annulus
`{x ∈ Complex.slitPlane | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`: any complex differentiable function `f` admits a
function `F : ℂ → ℂ` evaluating every `C¹` contour integral inside the slit-annulus as
`F (γ b) - F (γ a)`. -/
theorem exists_primitive_on_slitAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {x : ℂ | x ∈ Complex.slitPlane ∧ r₁ < ‖x‖ ∧ ‖x‖ < r₂}) :
    ∃ F : ℂ → ℂ, ∀ {a b : ℝ} {γ γ' : ℝ → ℂ}, a ≤ b →
      (∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t ∧
        γ t ∈ Complex.slitPlane ∧ r₁ < ‖γ t‖ ∧ ‖γ t‖ < r₂) →
      ContinuousOn γ' (Icc a b) →
      (∫ t in a..b, f (γ t) * γ' t) = F (γ b) - F (γ a) := by
  let R : Set ℂ := Ioo (Real.log r₁) (Real.log r₂) ×ℂ Ioo (-Real.pi) Real.pi
  have hexp_maps : MapsTo Complex.exp R
      {x : ℂ | x ∈ Complex.slitPlane ∧ r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
    intro z hz
    have hnorm : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.mem_slitPlane_iff]
      by_cases him : z.im = 0
      · left; rw [Complex.exp_re, him, Real.cos_zero, mul_one]; exact Real.exp_pos z.re
      · right; rw [Complex.exp_im]
        refine mul_ne_zero (Real.exp_ne_zero z.re) ?_
        intro hsin
        rcases lt_or_gt_of_ne him with hlt | hgt
        · have hneg : Real.sin z.im < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (neg_lt.mp hz.2.1)
            rwa [Real.sin_neg, Left.neg_pos_iff] at this
          exact hneg.ne hsin
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt hz.2.2).ne' hsin
    · rw [hnorm, ← Real.exp_log hr₁]; exact Real.exp_lt_exp.mpr hz.1.1
    · rw [hnorm, ← Real.exp_log (hr₁.trans hr₁₂)]; exact Real.exp_lt_exp.mpr hz.1.2
  have hlog_mem : ∀ {x : ℂ}, x ∈ Complex.slitPlane → r₁ < ‖x‖ → ‖x‖ < r₂ →
      Complex.log x ∈ R := fun {x} hxs hx1 hx2 ↦
    ⟨⟨by rw [Complex.log_re]; exact Real.log_lt_log hr₁ hx1,
      by rw [Complex.log_re]; exact Real.log_lt_log (hr₁.trans hx1) hx2⟩,
      ⟨Complex.neg_pi_lt_log_im x, by
        rw [Complex.log_im]
        refine lt_of_le_of_ne (Complex.arg_le_pi x) fun hpi ↦ ?_
        have hre_im := Complex.arg_eq_pi_iff.mp hpi
        rcases Complex.mem_slitPlane_iff.mp hxs with hre | him
        · linarith [hre_im.1]
        · exact him hre_im.2⟩⟩
  obtain ⟨H, hH⟩ := exists_hasDerivAt_on_openRect (Real.log_lt_log hr₁ hr₁₂)
    (by linarith [Real.pi_pos])
    ((hf.comp Complex.differentiable_exp.differentiableOn hexp_maps).mul
      Complex.differentiable_exp.differentiableOn)
  refine ⟨fun x ↦ H (Complex.log x), fun {a b γ γ'} hab hγ hγ' ↦ ?_⟩
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦
    (hγ t ht).1.continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ f (γ t) * γ' t) (Icc a b) :=
    (hf.continuousOn.comp hγ_cont fun t ht ↦ (hγ t ht).2).mul hγ'
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ H (Complex.log (γ t)))
    (fun t ht ↦ ?_) (hf_cont.intervalIntegrable_of_Icc hab)
  rw [Set.uIcc_of_le hab] at ht
  obtain ⟨hdγ, hslit, h1, h2⟩ := hγ t ht
  have hne : γ t ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_log : HasDerivAt (fun s ↦ Complex.log (γ s)) (γ' t / γ t) t :=
    ((Complex.hasDerivAt_log hslit).comp t hdγ).congr_deriv (div_eq_inv_mul (γ' t) (γ t)).symm
  have hd_H := (hH (Complex.log (γ t)) (hlog_mem hslit h1 h2)).comp t hd_log
  refine hd_H.congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply, Complex.exp_log hne]
  field_simp [hne]

/-- Path independence on an open slit-annulus `{x ∈ Complex.slitPlane | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`:
any complex differentiable function `f` on the open slit-annulus has identical contour integrals
along any two `C¹` paths sharing endpoints. -/
theorem contourIntegral_eq_on_slitAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {x : ℂ | x ∈ Complex.slitPlane ∧ r₁ < ‖x‖ ∧ ‖x‖ < r₂})
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    {γ₁ γ₁' γ₂ γ₂' : ℝ → ℂ}
    (hγ₁ : ∀ t ∈ Icc a₁ b₁, HasDerivAt γ₁ (γ₁' t) t ∧
      γ₁ t ∈ Complex.slitPlane ∧ r₁ < ‖γ₁ t‖ ∧ ‖γ₁ t‖ < r₂)
    (hγ₁'_cont : ContinuousOn γ₁' (Icc a₁ b₁))
    (hγ₂ : ∀ t ∈ Icc a₂ b₂, HasDerivAt γ₂ (γ₂' t) t ∧
      γ₂ t ∈ Complex.slitPlane ∧ r₁ < ‖γ₂ t‖ ∧ ‖γ₂ t‖ < r₂)
    (hγ₂'_cont : ContinuousOn γ₂' (Icc a₂ b₂))
    (hstart : γ₁ a₁ = γ₂ a₂) (hend : γ₁ b₁ = γ₂ b₂) :
    (∫ t in a₁..b₁, f (γ₁ t) * γ₁' t) = ∫ t in a₂..b₂, f (γ₂ t) * γ₂' t := by
  obtain ⟨F, hF⟩ := exists_primitive_on_slitAnnulus hr₁ hr₁₂ hf
  rw [hF hab₁ hγ₁ hγ₁'_cont, hF hab₂ hγ₂ hγ₂'_cont, hstart, hend]

/-- Holomorphicity and desingularization of a quadratic endpoint cap integral
`q(w, u) = r w k₀ + (u : ℂ)^2 * (p - r w k₀)` anchored at a collar point `p` inside the `m`-th
separating collar `(R_in m, R_out m)`. -/
theorem exists_quadraticCap_holomorphic {g : ℕ}
    {U : Set ℂ} (hU : IsOpen U)
    {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c U) (hc_ne : ∀ w ∈ U, c w ≠ 0)
    {r : ℂ → Fin (2 * g + 1) → ℂ} (hr : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) U)
    (hr_mod : ∀ w ∈ U, IsOrderedModuli (r w))
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (m : Fin g)
    (k₀ : Fin (2 * g + 1)) (p : ℂ)
    (hp_in : ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖ +
      (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4 < ‖p‖)
    (hp_out : ‖p‖ < ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ -
      (‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖) / 4)
    (hq0_avoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin (2 * g + 1), k ≠ k₀ →
      r w₀ k₀ + (u : ℂ) ^ 2 * (p - r w₀ k₀) ≠ r w₀ k)
    (i : Fin g) :
    ∃ δ_cap > 0, ball w₀ δ_cap ⊆ U ∧
      ∃ I_cap : ℂ → ℂ, DifferentiableOn ℂ I_cap (ball w₀ δ_cap) ∧
        ∀ w ∈ ball w₀ δ_cap, ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
          anchoredSqrt c r w₀ w p = ε * spiralSqrt (c w) (r w) p →
          (∀ u ∈ Ioc (0 : ℝ) 1,
            r w k₀ + (u : ℂ) ^ 2 * (p - r w k₀) ∉ spiralBranchCuts (r w)) →
          Tendsto (fun η : ℝ ↦
              ∫ u in η..1,
                (r w k₀ + (u : ℂ) ^ 2 * (p - r w k₀)) ^ i.val /
                  spiralSqrt (c w) (r w) (r w k₀ + (u : ℂ) ^ 2 * (p - r w k₀)) *
                  (2 * (u : ℂ) * (p - r w k₀)))
            (𝓝[>] 0) (𝓝 (ε * I_cap w)) := by
  classical
  have hc₀ : c w₀ ≠ 0 := hc_ne w₀ hw₀
  have hr₀ : IsOrderedModuli (r w₀) := hr_mod w₀ hw₀
  let Δ_m := ‖r w₀ ⟨2 * m.val + 2, by omega⟩‖ - ‖r w₀ ⟨2 * m.val + 1, by omega⟩‖
  have hΔ_pos : 0 < Δ_m := sub_pos.mpr
    (hr₀ (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) < ⟨2 * m.val + 2, by omega⟩ from
      Nat.lt_succ_self _))
  let q : ℂ → ℝ → ℂ := fun w u ↦ r w k₀ + (u : ℂ) ^ 2 * (p - r w k₀)
  have hp_ne_k₀ : p - r w₀ k₀ ≠ 0 := by
    have h0 := collar_anchoredSqrt_hypotheses hr₀ m (w := w₀)
      (fun k ↦ by rw [sub_self, norm_zero]; positivity) hp_in hp_out
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (h0.2.2.1 k₀))
  -- 1. Uniform separation of `q w₀ u` from `r w₀ k` (`k ≠ k₀`) and `p` from `r w₀ k₀`.
  let S_other : Finset (Fin (2 * g + 1)) := Finset.univ.erase k₀
  have hdist_pos : ∀ k ∈ S_other, ∃ η_k > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      η_k ≤ ‖q w₀ u - r w₀ k‖ := fun k hk ↦ by
    have hcont_norm : Continuous fun u : ℝ ↦ ‖q w₀ u - r w₀ k‖ := by
      dsimp only [q]; fun_prop
    obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr zero_le_one) hcont_norm.continuousOn
    refine ⟨‖q w₀ u₀ - r w₀ k‖,
      norm_pos_iff.mpr (sub_ne_zero.mpr (hq0_avoid u₀ hu₀ k (Finset.ne_of_mem_erase hk))),
      fun u hu ↦ isMinOn_iff.mp hmin u hu⟩
  choose η_fn hη_pos hη_le using fun k : S_other ↦ hdist_pos k.val k.property
  let η_min : ℝ := Finset.univ.inf'
    (by
      -- Wait: `S_other` has `2 * g` elements (`0` if `g = 0`! Wait: `i : Fin g` gives `1 ≤ g`!).
      have hg1 : 1 ≤ g := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i.isLt)
      have hcard : Fintype.card S_other = 2 * g := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
        omega
      exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
    η_fn
  have hg1 : 1 ≤ g := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i.isLt)
  have hS_ne : (Finset.univ : Finset S_other).Nonempty := by
    have hcard : Fintype.card S_other = 2 * g := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
      omega
    exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hη_min_pos : 0 < η_min := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ hη_pos k
  let ρ_r : ℝ := min (Δ_m / 8) (min (‖p - r w₀ k₀‖ / 2) (η_min / 4))
  have hρ_r_pos : 0 < ρ_r :=
    lt_min (by positivity) (lt_min (half_pos (norm_pos_iff.mpr hp_ne_k₀)) (by positivity))
  have hev_V : ({w | ‖c w - c w₀‖ < ‖c w₀‖ / 2} ∩
      ⋂ k : Fin (2 * g + 1), {w | ‖r w k - r w₀ k‖ < ρ_r}) ∩ U ∈ 𝓝 w₀ := by
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) (hU.mem_nhds hw₀)
    · have hc_at := (hc.continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      have hc_ball := hc_at (Metric.ball_mem_nhds _ (half_pos (norm_pos_iff.mpr hc₀)))
      exact Filter.mem_of_superset hc_ball
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
    · refine Filter.iInter_mem.mpr fun k ↦ ?_
      have hr_at := ((hr k).continuousOn w₀ hw₀).continuousAt (hU.mem_nhds hw₀)
      exact Filter.mem_of_superset (hr_at (Metric.ball_mem_nhds _ hρ_r_pos))
        fun w hw ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨δ_cap, hδ_cap_pos, hball_V⟩ := Metric.mem_nhds_iff.mp hev_V
  let V : Set ℂ := ball w₀ δ_cap
  have hV_U : V ⊆ U := fun w hw ↦ (hball_V hw).2
  have hV_c : ∀ w ∈ V, ‖c w - c w₀‖ < ‖c w₀‖ / 2 := fun w hw ↦ (hball_V hw).1.1
  have hV_r : ∀ w ∈ V, ∀ k, ‖r w k - r w₀ k‖ < ρ_r :=
    fun w hw k ↦ Set.mem_iInter.mp (hball_V hw).1.2 k
  have hc_V_ne : ∀ w ∈ V, c w ≠ 0 := fun w hw ↦ hc_ne w (hV_U hw)
  -- Base-parameter logarithmic integral `L₀ u` for `u ∈ [0, 1]`.
  let φ₀ : ℝ → ℂ := fun s ↦
    (2 * (s : ℂ) * (p - r w₀ k₀)) * ∑ k ∈ S_other, (q w₀ s - r w₀ k)⁻¹
  have hq0_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k ∈ S_other, q w₀ s - r w₀ k ≠ 0 :=
    fun s hs k hk ↦ sub_ne_zero.mpr (hq0_avoid s hs k (Finset.ne_of_mem_erase hk))
  have hW_open : IsOpen {s : ℝ | ∀ k ∈ S_other, q w₀ s - r w₀ k ≠ 0} := by
    have heq_set : {s : ℝ | ∀ k ∈ S_other, q w₀ s - r w₀ k ≠ 0} =
        ⋂ k ∈ S_other, {s : ℝ | q w₀ s - r w₀ k ≠ 0} := by ext s; simp
    rw [heq_set]
    exact isOpen_biInter_finset fun k _ ↦
      isClosed_singleton.isOpen_compl.preimage (by dsimp only [q]; fun_prop)
  have hIcc_W : Icc (0 : ℝ) 1 ⊆ {s : ℝ | ∀ k ∈ S_other, q w₀ s - r w₀ k ≠ 0} := hq0_ne
  have hφ₀_cont_W : ContinuousOn φ₀ {s : ℝ | ∀ k ∈ S_other, q w₀ s - r w₀ k ≠ 0} :=
    ((by fun_prop : Continuous fun s : ℝ ↦ 2 * (s : ℂ) * (p - r w₀ k₀)).continuousOn).mul
      (continuousOn_finset_sum_aux' S_other fun k hk ↦
        ((by dsimp only [q]; fun_prop : Continuous fun s : ℝ ↦ q w₀ s - r w₀ k).continuousOn).inv₀
          fun s hs ↦ hs k hk)
  let L₀ : ℝ → ℂ := fun u ↦ ∫ s in (1 : ℝ)..u, φ₀ s
  have hL₀_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt L₀ (φ₀ s) s := fun s hs ↦ by
    have hs_W : s ∈ {t : ℝ | ∀ k ∈ S_other, q w₀ t - r w₀ k ≠ 0} := hIcc_W hs
    exact intervalIntegral.integral_hasDerivAt_right
      (hφ₀_cont_W.mono fun t ht ↦ hIcc_W (by
        rcases le_total 1 s with h1 | h1
        · rw [Set.uIcc_of_le h1] at ht
          exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.1, ht.2]⟩
        · rw [Set.uIcc_of_ge h1] at ht; exact ⟨hs.1.trans ht.1, ht.2⟩)).intervalIntegrable
      (hφ₀_cont_W.stronglyMeasurableAtFilter hW_open s hs_W)
      (hφ₀_cont_W.continuousAt (hW_open.mem_nhds hs_W))
  have hL₀_cont : ContinuousOn L₀ (Icc 0 1) :=
    fun s hs ↦ (hL₀_d s hs).continuousAt.continuousWithinAt
  have hexp_L₀ : ∀ u ∈ Icc (0 : ℝ) 1,
      Complex.exp (L₀ u) = ∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k)) := by
    intro u hu
    let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-L₀ s) *
      ∏ k ∈ S_other, ((q w₀ s - r w₀ k) / (p - r w₀ k))
    have hq0_d : ∀ (k : Fin (2 * g + 1)) (s : ℝ),
        HasDerivAt (fun t : ℝ ↦ q w₀ t - r w₀ k) (2 * (s : ℂ) * (p - r w₀ k₀)) s := fun k s ↦ by
      have hd_u2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (s : ℂ)) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).fun_pow 2)
      simpa [q] using ((hasDerivAt_const s (r w₀ k₀)).add
        (hd_u2.mul_const (p - r w₀ k₀))).sub_const (r w₀ k)
    have hprod_d : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ ∏ k ∈ S_other, ((q w₀ t - r w₀ k) / (p - r w₀ k)))
          (φ₀ s * ∏ k ∈ S_other, ((q w₀ s - r w₀ k) / (p - r w₀ k))) s := fun s hs ↦ by
      have hd := HasDerivAt.fun_finsetProd (u := S_other)
        (f := fun k t ↦ (q w₀ t - r w₀ k) / (p - r w₀ k))
        (f' := fun k ↦ (2 * (s : ℂ) * (p - r w₀ k₀)) / (p - r w₀ k)) (x := s)
        fun k _ ↦ (hq0_d k s).div_const (p - r w₀ k)
      refine hd.congr_deriv ?_
      dsimp only [φ₀]
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsplit := Finset.mul_prod_erase S_other
        (fun j ↦ (q w₀ s - r w₀ j) / (p - r w₀ j)) hk
      rw [← hsplit, smul_eq_mul]
      have hne_s : q w₀ s - r w₀ k ≠ 0 := hq0_ne s hs k hk
      have hne_p : p - r w₀ k ≠ 0 := by
        have h1 := hq0_ne 1 ⟨zero_le_one, le_rfl⟩ k hk
        dsimp only [q] at h1
        norm_num at h1
        exact h1
      field_simp [hne_s, hne_p]
    have hψ_d : ∀ s ∈ uIcc u 1, HasDerivAt ψ 0 s := fun s hs ↦ by
      rw [Set.uIcc_of_le hu.2] at hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hs.1, hs.2⟩
      exact (((hL₀_d s hs_Icc).fun_neg).cexp.fun_mul (hprod_d s hs_Icc)).congr_deriv (by ring)
    have hψ_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_d intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hψ_sub
    have hψ1 : ψ 1 = 1 := by
      dsimp only [ψ, L₀, q]
      rw [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hne_p : p - r w₀ k ≠ 0 := by simpa [q] using hq0_ne 1 ⟨zero_le_one, le_rfl⟩ k hk
      simp [hne_p]
    have hψu : ψ u = 1 := by
      have heq1 : ψ u = ψ 1 - (ψ 1 - ψ u) := by ring
      rw [heq1, ← hψ_sub, hψ1, sub_zero]
    calc Complex.exp (L₀ u) = Complex.exp (L₀ u) * ψ u := by rw [hψu, mul_one]
      _ = (Complex.exp (L₀ u) * Complex.exp (-L₀ u)) *
            ∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k)) := by dsimp only [ψ]; ring
      _ = ∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k)) := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  -- Perturbation bounds on `V × [0, 1]`.
  have hcol_p : ∀ w ∈ V,
      (∀ j : Fin g, p ∉ spiralSeg (r w₀) ⟨2 * j.val, by omega⟩ '' Icc 0 1) ∧
      (∀ t : ℝ, 0 ≤ t → p ≠ r w (Fin.last (2 * g)) +
        (t : ℂ) * Complex.exp (Complex.I * (spiralArg (r w₀) (Fin.last (2 * g)) : ℂ))) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖p - r w₀ k‖) ∧
      (∀ k : Fin (2 * g + 1), ‖r w k - r w₀ k‖ < ‖p - r w k‖) :=
    fun w hw ↦ collar_anchoredSqrt_hypotheses hr₀ m
      (fun k ↦ (hV_r w hw k).trans_le (min_le_left _ _)) hp_in hp_out
  have hqw_slit : ∀ w ∈ V, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ∈ S_other,
      (q w u - r w k) / (q w₀ u - r w₀ k) ∈ Complex.slitPlane := fun w hw u hu k hk ↦ by
    refine mem_slitPlane_of_norm_sub_one_lt_one' ?_
    have hne := hq0_ne u hu k hk
    have heq : (q w u - r w k) / (q w₀ u - r w₀ k) - 1 =
        ((1 - (u : ℂ) ^ 2) * (r w k₀ - r w₀ k₀) - (r w k - r w₀ k)) / (q w₀ u - r w₀ k) := by
      dsimp only [q] at hne ⊢; field_simp [hne]; ring
    have hu_le : ‖(1 : ℂ) - (u : ℂ) ^ 2‖ ≤ 1 := by
      have hre : (1 : ℂ) - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hu.1, hu.2])]
      nlinarith [hu.1, hu.2]
    have hnum : ‖(1 - (u : ℂ) ^ 2) * (r w k₀ - r w₀ k₀) - (r w k - r w₀ k)‖ < η_min / 2 := by
      have h1 := norm_sub_le ((1 - (u : ℂ) ^ 2) * (r w k₀ - r w₀ k₀)) (r w k - r w₀ k)
      rw [norm_mul] at h1
      have hr1 : ‖r w k₀ - r w₀ k₀‖ < η_min / 4 :=
        (hV_r w hw k₀).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hr2 : ‖r w k - r w₀ k‖ < η_min / 4 :=
        (hV_r w hw k).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      nlinarith [norm_nonneg (r w k₀ - r w₀ k₀)]
    have hden : η_min ≤ ‖q w₀ u - r w₀ k‖ :=
      (Finset.inf'_le η_fn (Finset.mem_univ ⟨k, hk⟩)).trans (hη_le ⟨k, hk⟩ u hu)
    rw [heq, norm_div]
    exact (div_lt_one (hη_min_pos.trans_le hden)).mpr (by linarith)
  have hpk_slit : ∀ w ∈ V, ∀ k ∈ S_other,
      (p - r w k) / (p - r w₀ k) ∈ Complex.slitPlane := fun w hw k hk ↦ by
    simpa [q] using hqw_slit w hw 1 ⟨zero_le_one, le_rfl⟩ k hk
  -- Desingularized square-root factor `D_cap w u` and integrand `F_cap w u`.
  let D_cap : ℂ → ℝ → ℂ := fun w u ↦
    anchoredSqrt c r w₀ w p * Complex.exp ((1 / 2 : ℂ) * L₀ u) *
      ∏ k ∈ S_other,
        (((q w u - r w k) / (q w₀ u - r w₀ k)) ^ ((1 : ℂ) / 2) /
          ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2))
  have hD_cap_ne : ∀ w ∈ V, ∀ u ∈ Icc (0 : ℝ) 1, D_cap w u ≠ 0 := fun w hw u hu ↦ by
    dsimp only [D_cap]
    have hanc_ne : anchoredSqrt c r w₀ w p ≠ 0 :=
      anchoredSqrt_ne_zero hc₀ hr₀ (hc_V_ne w hw) (hcol_p w hw).1 fun k heq ↦ by
        have hlt := (hcol_p w hw).2.2.2 k; rw [heq, sub_self, norm_zero] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt
    refine mul_ne_zero (mul_ne_zero hanc_ne (Complex.exp_ne_zero _)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ div_ne_zero ?_ ?_
    · intro h0
      have hsq := cpow_half_sq' ((q w u - r w k) / (q w₀ u - r w₀ k))
      rw [h0, zero_pow two_ne_zero] at hsq
      exact Complex.slitPlane_ne_zero (hqw_slit w hw u hu k hk) hsq.symm
    · intro h0
      have hsq := cpow_half_sq' ((p - r w k) / (p - r w₀ k))
      rw [h0, zero_pow two_ne_zero] at hsq
      exact Complex.slitPlane_ne_zero (hpk_slit w hw k hk) hsq.symm
  have hD_cap_sq : ∀ w ∈ V, ∀ u ∈ Icc (0 : ℝ) 1,
      ((u : ℂ) * D_cap w u) ^ 2 = evalPoly (c w) (r w) (q w u) := fun w hw u hu ↦ by
    have hanc_sq := anchoredSqrt_sq hc₀ hr₀ w (hcol_p w hw).1
      (fun k heq ↦ by
        have hlt := (hcol_p w hw).2.2.2 k; rw [heq, sub_self, norm_zero] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt)
    have hexp_sq : (Complex.exp ((1 / 2 : ℂ) * L₀ u)) ^ 2 =
        ∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k)) := by
      rw [← exp_natCast_mul, show (2 : ℕ) * ((1 / 2 : ℂ) * L₀ u) = L₀ u by push_cast; ring,
        hexp_L₀ u hu]
    have hprod_sq : (∏ k ∈ S_other,
        (((q w u - r w k) / (q w₀ u - r w₀ k)) ^ ((1 : ℂ) / 2) /
          ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2))) ^ 2 =
        ∏ k ∈ S_other, (((q w u - r w k) / (q w₀ u - r w₀ k)) / ((p - r w k) / (p - r w₀ k))) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [div_pow, cpow_half_sq', cpow_half_sq']
    have hq_k₀ : q w u - r w k₀ = (u : ℂ) ^ 2 * (p - r w k₀) := by dsimp [q]; ring
    have hcomb : (∏ k ∈ S_other, (p - r w k)) *
        (∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k))) *
        (∏ k ∈ S_other, (((q w u - r w k) / (q w₀ u - r w₀ k)) / ((p - r w k) / (p - r w₀ k)))) =
        ∏ k ∈ S_other, (q w u - r w k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have h1 : p - r w₀ k ≠ 0 := by simpa [q] using hq0_ne 1 ⟨zero_le_one, le_rfl⟩ k hk
      have h2 : q w₀ u - r w₀ k ≠ 0 := hq0_ne u hu k hk
      have h3 : p - r w k ≠ 0 := fun h0 ↦ by
        have hs := hpk_slit w hw k hk; rw [h0, zero_div] at hs
        exact Complex.slitPlane_ne_zero hs rfl
      field_simp [h1, h2, h3]
    dsimp only [D_cap]
    rw [mul_pow, mul_pow, mul_pow, hanc_sq, hexp_sq, hprod_sq, evalPoly_def, evalPoly_def,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ p - r w k) (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ q w u - r w k) (Finset.mem_univ k₀), hq_k₀]
    change (u : ℂ) ^ 2 *
        ((c w * ((p - r w k₀) * ∏ k ∈ S_other, (p - r w k))) *
          (∏ k ∈ S_other, ((q w₀ u - r w₀ k) / (p - r w₀ k))) *
          (∏ k ∈ S_other,
            (((q w u - r w k) / (q w₀ u - r w₀ k)) / ((p - r w k) / (p - r w₀ k))))) =
      c w * (((u : ℂ) ^ 2 * (p - r w k₀)) * ∏ k ∈ S_other, (q w u - r w k))
    linear_combination ((u : ℂ) ^ 2 * c w * (p - r w k₀)) * hcomb
  have hD_cap_one : ∀ w ∈ V, D_cap w 1 = anchoredSqrt c r w₀ w p := fun w hw ↦ by
    dsimp only [D_cap, L₀, q]
    rw [intervalIntegral.integral_same, mul_zero, Complex.exp_zero, mul_one]
    have hprod1 : (∏ k ∈ S_other,
        ((((r w k₀ + ((1 : ℝ) : ℂ) ^ 2 * (p - r w k₀)) - r w k) /
          ((r w₀ k₀ + ((1 : ℝ) : ℂ) ^ 2 * (p - r w₀ k₀)) - r w₀ k)) ^ ((1 : ℂ) / 2) /
          ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2))) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hrw1 : r w k₀ + ((1 : ℝ) : ℂ) ^ 2 * (p - r w k₀) - r w k = p - r w k := by
        norm_num
      have hrw0 : r w₀ k₀ + ((1 : ℝ) : ℂ) ^ 2 * (p - r w₀ k₀) - r w₀ k = p - r w₀ k := by
        norm_num
      rw [hrw1, hrw0]
      refine div_self ?_
      intro h0
      have hsq := cpow_half_sq' ((p - r w k) / (p - r w₀ k))
      rw [h0, zero_pow two_ne_zero] at hsq
      exact Complex.slitPlane_ne_zero (hpk_slit w hw k hk) hsq.symm
    rw [hprod1, mul_one]
  -- Parametric holomorphicity of `I_cap w := ∫ u in 0..1, F_cap w u` on `V`.
  let C_pre : ℂ → ℂ := fun w ↦
    2 * (p - r w k₀) *
      (∏ k ∈ S_other, ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2)) /
      anchoredSqrt c r w₀ w p
  let b_fac : Fin (2 * g + 1) → ℂ → ℝ → ℂ := fun k w u ↦
    ((q w₀ u - r w₀ k) / (q w u - r w k)) ^ ((1 : ℂ) / 2)
  let G_in : ℂ → ℝ → ℂ := fun w u ↦
    Complex.exp (-(1 / 2 : ℂ) * L₀ u) * (q w u) ^ i.val *
      ∏ k ∈ S_other, b_fac k w u
  let I_cap : ℂ → ℂ := fun w ↦ C_pre w * ∫ u in (0 : ℝ)..1, G_in w u
  have hc_V : DifferentiableOn ℂ c V := hc.mono hV_U
  have hr_V : ∀ k, DifferentiableOn ℂ (fun w ↦ r w k) V := fun k ↦ (hr k).mono hV_U
  have hc_dist' : ∀ w ∈ V, ‖c w - c w₀‖ < ‖c w₀‖ :=
    fun w hw ↦ (hV_c w hw).trans (half_lt_self (norm_pos_iff.mpr hc₀))
  have hcpow_contAt : ∀ {z : ℂ}, z ∈ Complex.slitPlane →
      ContinuousAt (fun ζ : ℂ ↦ ζ ^ ((1 : ℂ) / 2)) z :=
    fun {z} hz ↦ ((hasDerivAt_id z).cpow_const hz).differentiableAt.continuousAt
  have hanc_p_diff : ∀ w ∈ V, DifferentiableAt ℂ (fun ζ ↦ anchoredSqrt c r w₀ ζ p) w :=
    fun w hw ↦ differentiableAt_anchoredSqrt_left
      ((hc_V w hw).differentiableAt (isOpen_ball.mem_nhds hw)) hc₀ (hc_dist' w hw)
      (fun k ↦ ((hr_V k) w hw).differentiableAt (isOpen_ball.mem_nhds hw))
      (hcol_p w hw).2.1 (hcol_p w hw).2.2.1 (hcol_p w hw).2.2.2
  have hanc_p_ne : ∀ w ∈ V, anchoredSqrt c r w₀ w p ≠ 0 := fun w hw ↦
    anchoredSqrt_ne_zero hc₀ hr₀ (hc_V_ne w hw) (hcol_p w hw).1 fun k heq ↦ by
      have hlt := (hcol_p w hw).2.2.2 k; rw [heq, sub_self, norm_zero] at hlt
      exact not_lt_of_ge (norm_nonneg _) hlt
  have hC_pre_diff : DifferentiableOn ℂ C_pre V := fun w hw ↦ by
    have hd_num1 : DifferentiableAt ℂ (fun ζ ↦ 2 * (p - r ζ k₀)) w :=
      differentiableAt_const 2 |>.mul
        ((differentiableAt_const p).sub
          (((hr_V k₀) w hw).differentiableAt (isOpen_ball.mem_nhds hw)))
    have hd_prod : DifferentiableAt ℂ
        (fun ζ ↦ ∏ k ∈ S_other, ((p - r ζ k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2)) w := by
      refine DifferentiableAt.fun_finsetProd fun k hk ↦ ?_
      exact ((((differentiableAt_const p).sub
        (((hr_V k) w hw).differentiableAt (isOpen_ball.mem_nhds hw))).div_const
        (p - r w₀ k)).hasDerivAt.cpow_const (hpk_slit w hw k hk)).differentiableAt
    exact ((hd_num1.mul hd_prod).div (hanc_p_diff w hw) (hanc_p_ne w hw)).differentiableWithinAt
  have hqw_inv_slit : ∀ w ∈ V, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ∈ S_other,
      (q w₀ u - r w₀ k) / (q w u - r w k) ∈ Complex.slitPlane := fun w hw u hu k hk ↦ by
    have hz := hqw_slit w hw u hu k hk
    have hne_z : (q w u - r w k) / (q w₀ u - r w₀ k) ≠ 0 := Complex.slitPlane_ne_zero hz
    rw [← inv_div]
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases hz with hre | him
    · left; rw [Complex.inv_re]; exact div_pos hre (Complex.normSq_pos.mpr hne_z)
    · right; rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr him)
        (Complex.normSq_pos.mpr hne_z).ne'
  have hqw_ne : ∀ w ∈ V, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ∈ S_other, q w u - r w k ≠ 0 :=
    fun w hw u hu k hk h0 ↦ by
      have hs := hqw_slit w hw u hu k hk; rw [h0, zero_div] at hs
      exact Complex.slitPlane_ne_zero hs rfl
  -- Joint continuity and `w`-differentiability of `G_in` on `V ×ˢ uIcc 0 1`.
  have hu01 : uIcc (0 : ℝ) 1 = Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hq_cont : ContinuousOn (fun x : ℂ × ℝ ↦ q x.1 x.2) (V ×ˢ uIcc 0 1) := by
    intro x hx
    dsimp only [q]
    have hrk₀_c : ContinuousWithinAt (fun y : ℂ × ℝ ↦ r y.1 k₀) (V ×ˢ uIcc 0 1) x :=
      ((hr_V k₀).continuousOn x.1 hx.1).comp continuousWithinAt_fst fun _ hy ↦ hy.1
    have hu2_c : ContinuousWithinAt (fun y : ℂ × ℝ ↦ (y.2 : ℂ) ^ 2) (V ×ˢ uIcc 0 1) x :=
      (by fun_prop : Continuous fun y : ℂ × ℝ ↦ (y.2 : ℂ) ^ 2).continuousWithinAt
    exact hrk₀_c.add (hu2_c.mul (continuousWithinAt_const.sub hrk₀_c))
  have hb_cont : ∀ k ∈ S_other,
      ContinuousOn (fun x : ℂ × ℝ ↦ b_fac k x.1 x.2) (V ×ˢ uIcc 0 1) := fun k hk x hx ↦ by
    have hu_mem : x.2 ∈ Icc (0 : ℝ) 1 := hu01 ▸ hx.2
    have hnum_c : ContinuousWithinAt (fun y : ℂ × ℝ ↦ q w₀ y.2 - r w₀ k) (V ×ˢ uIcc 0 1) x :=
      (by dsimp only [q]
          fun_prop : Continuous fun y : ℂ × ℝ ↦ q w₀ y.2 - r w₀ k).continuousWithinAt
    have hden_c : ContinuousWithinAt (fun y : ℂ × ℝ ↦ q y.1 y.2 - r y.1 k) (V ×ˢ uIcc 0 1) x :=
      (hq_cont x hx).sub
        (((hr_V k).continuousOn x.1 hx.1).comp continuousWithinAt_fst fun _ hy ↦ hy.1)
    have hquot_c := hnum_c.div hden_c (hqw_ne x.1 hx.1 x.2 hu_mem k hk)
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
      (f := fun y : ℂ × ℝ ↦ (q w₀ y.2 - r w₀ k) / (q y.1 y.2 - r y.1 k))
      (hcpow_contAt (hqw_inv_slit x.1 hx.1 x.2 hu_mem k hk)) hquot_c
  have hexp_u_cont : ContinuousOn (fun x : ℂ × ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * L₀ x.2))
      (V ×ˢ uIcc 0 1) := fun x hx ↦ by
    have hu_mem : x.2 ∈ Icc (0 : ℝ) 1 := hu01 ▸ hx.2
    exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul
        ((hL₀_cont x.2 hu_mem).comp continuousWithinAt_snd fun _ hy ↦ hu01 ▸ hy.2))
  have hG_cont : ContinuousOn G_in.uncurry (V ×ˢ uIcc 0 1) := fun x hx ↦
    ((hexp_u_cont x hx).mul ((hq_cont x hx).pow i.val)).mul
      (continuousOn_finset_prod_aux' S_other hb_cont x hx)
  -- Explicit `w`-derivative of `G_in w u` for `(w, u) ∈ V ×ˢ uIcc 0 1`.
  let q_d : ℂ → ℝ → ℂ := fun w u ↦ (1 - (u : ℂ) ^ 2) * deriv (fun ζ ↦ r ζ k₀) w
  let b_d : Fin (2 * g + 1) → ℂ → ℝ → ℂ := fun k w u ↦
    -((1 : ℂ) / 2) * b_fac k w u *
      ((q_d w u - deriv (fun ζ ↦ r ζ k) w) / (q w u - r w k))
  let G_d : ℂ → ℝ → ℂ := fun w u ↦
    Complex.exp (-(1 / 2 : ℂ) * L₀ u) *
      ((if i.val = 0 then 0 else (i.val : ℂ) * (q w u) ^ (i.val - 1) * q_d w u) *
          (∏ k ∈ S_other, b_fac k w u) +
        (q w u) ^ i.val *
          ∑ k ∈ S_other, (∏ j ∈ S_other.erase k, b_fac j w u) * b_d k w u)
  have hG_hasDeriv : ∀ x ∈ V ×ˢ uIcc 0 1,
      HasDerivAt (fun ζ ↦ G_in ζ x.2) (G_d x.1 x.2) x.1 := by
    rintro ⟨w, u⟩ ⟨hw, hu_u⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := hu01 ▸ hu_u
    have hdr : ∀ k, HasDerivAt (fun ζ ↦ r ζ k) (deriv (fun ζ ↦ r ζ k) w) w :=
      fun k ↦ (((hr_V k) w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hd_q : HasDerivAt (fun ζ ↦ q ζ u) (q_d w u) w := by
      have hd1 := (hdr k₀).fun_add
        (((hasDerivAt_const w p).fun_sub (hdr k₀)).const_mul ((u : ℂ) ^ 2))
      exact hd1.congr_deriv (by dsimp only [q_d]; ring)
    have hd_qi : HasDerivAt (fun ζ ↦ (q ζ u) ^ i.val)
        (if i.val = 0 then 0 else (i.val : ℂ) * (q w u) ^ (i.val - 1) * q_d w u) w := by
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, pow_zero]; exact hasDerivAt_const w 1
      · simp only [hi0, ↓reduceIte]
        exact (hd_q.fun_pow i.val).congr_deriv (by ring)
    have hd_b : ∀ k ∈ S_other, HasDerivAt (fun ζ ↦ b_fac k ζ u) (b_d k w u) w := fun k hk ↦ by
      have hd_den : HasDerivAt (fun ζ ↦ q ζ u - r ζ k)
          (q_d w u - deriv (fun ζ ↦ r ζ k) w) w := hd_q.fun_sub (hdr k)
      have hden_ne : q w u - r w k ≠ 0 := hqw_ne w hw u hu k hk
      have hnum_ne : q w₀ u - r w₀ k ≠ 0 := hq0_ne u hu k hk
      have hd_quot : HasDerivAt (fun ζ ↦ (q w₀ u - r w₀ k) / (q ζ u - r ζ k))
          (-((q w₀ u - r w₀ k) * (q_d w u - deriv (fun ζ ↦ r ζ k) w)) / (q w u - r w k) ^ 2) w := by
        have hd_inv := (hd_den.fun_inv hden_ne).const_mul (q w₀ u - r w₀ k)
        refine (hd_inv.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_deriv
          (by ring)
        dsimp only; rw [div_eq_mul_inv]
      have hd_cpow := hd_quot.cpow_const (c := (1 : ℂ) / 2) (hqw_inv_slit w hw u hu k hk)
      dsimp only [b_fac, b_d]
      have hpow_sub : ((q w₀ u - r w₀ k) / (q w u - r w k)) ^ (((1 : ℂ) / 2) - 1) =
          ((q w₀ u - r w₀ k) / (q w u - r w k)) ^ ((1 : ℂ) / 2) *
            ((q w u - r w k) / (q w₀ u - r w₀ k)) := by
        rw [Complex.cpow_sub _ _ (div_ne_zero hnum_ne hden_ne), Complex.cpow_one,
          div_div_eq_mul_div, mul_div_assoc]
      have hmul_eq : ((1 : ℂ) / 2) *
          (((q w₀ u - r w₀ k) / (q w u - r w k)) ^ (((1 : ℂ) / 2) - 1)) *
          (-((q w₀ u - r w₀ k) * (q_d w u - deriv (fun ζ ↦ r ζ k) w)) / (q w u - r w k) ^ 2) =
          -(1 / 2) * ((q w₀ u - r w₀ k) / (q w u - r w k)) ^ ((1 : ℂ) / 2) *
            ((q_d w u - deriv (fun ζ ↦ r ζ k) w) / (q w u - r w k)) := by
        rw [hpow_sub]
        field_simp [hden_ne, hnum_ne]
      exact hd_cpow.congr_deriv hmul_eq
    have hd_prod := HasDerivAt.fun_finsetProd (u := S_other)
      (f := fun k ζ ↦ b_fac k ζ u) (f' := fun k ↦ b_d k w u) (x := w) hd_b
    exact (((hd_qi.const_mul (Complex.exp (-(1 / 2 : ℂ) * L₀ u))).fun_mul hd_prod)).congr_deriv
      (by dsimp only [G_d]; simp only [smul_eq_mul]; ring)
  have hdr'_cont : ∀ k, ContinuousOn (deriv fun ζ ↦ r ζ k) V :=
    fun k ↦ ((hr_V k).deriv isOpen_ball).continuousOn
  have hqd_cont : ContinuousOn (fun x : ℂ × ℝ ↦ q_d x.1 x.2) (V ×ˢ uIcc 0 1) := fun x hx ↦
    ((by fun_prop : Continuous fun y : ℂ × ℝ ↦ 1 - (y.2 : ℂ) ^ 2).continuousWithinAt).mul
      ((hdr'_cont k₀ x.1 hx.1).comp continuousWithinAt_fst fun _ hy ↦ hy.1)
  have hbd_cont : ∀ k ∈ S_other,
      ContinuousOn (fun x : ℂ × ℝ ↦ b_d k x.1 x.2) (V ×ˢ uIcc 0 1) := fun k hk x hx ↦ by
    have hu_mem : x.2 ∈ Icc (0 : ℝ) 1 := hu01 ▸ hx.2
    have hnum_c := (hqd_cont x hx).sub
      ((hdr'_cont k x.1 hx.1).comp continuousWithinAt_fst fun _ hy ↦ hy.1)
    have hden_c := (hq_cont x hx).sub
      (((hr_V k).continuousOn x.1 hx.1).comp continuousWithinAt_fst fun _ hy ↦ hy.1)
    exact (continuousWithinAt_const.mul (hb_cont k hk x hx)).mul
      (hnum_c.div hden_c (hqw_ne x.1 hx.1 x.2 hu_mem k hk))
  have hGd_cont : ContinuousOn (fun x : ℂ × ℝ ↦ deriv (fun ζ ↦ G_in ζ x.2) x.1)
      (V ×ˢ uIcc 0 1) := by
    refine ContinuousOn.congr ?_ (fun x hx ↦ (hG_hasDeriv x hx).deriv)
    intro x hx
    have hqi'_c : ContinuousWithinAt
        (fun y : ℂ × ℝ ↦ if i.val = 0 then (0 : ℂ)
          else (i.val : ℂ) * (q y.1 y.2) ^ (i.val - 1) * q_d y.1 y.2)
        (V ×ˢ uIcc 0 1) x := by
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]; exact continuousWithinAt_const
      · simp only [hi0, ↓reduceIte]
        exact (continuousWithinAt_const.mul ((hq_cont x hx).pow (i.val - 1))).mul (hqd_cont x hx)
    have hsum_c : ContinuousOn
        (fun y : ℂ × ℝ ↦ ∑ k ∈ S_other, (∏ j ∈ S_other.erase k, b_fac j y.1 y.2) * b_d k y.1 y.2)
        (V ×ˢ uIcc 0 1) :=
      continuousOn_finset_sum_aux' S_other fun k hk y hy ↦
        (continuousOn_finset_prod_aux' (S_other.erase k)
          (fun j hj ↦ hb_cont j (Finset.mem_of_mem_erase hj)) y hy).mul (hbd_cont k hk y hy)
    exact (hexp_u_cont x hx).mul
      ((hqi'_c.mul (continuousOn_finset_prod_aux' S_other hb_cont x hx)).add
        (((hq_cont x hx).pow i.val).mul (hsum_c x hx)))
  have hI_in_diff : DifferentiableOn ℂ (fun w ↦ ∫ u in (0 : ℝ)..1, G_in w u) V :=
    fun w hw ↦ (differentiableAt_intervalIntegral_of_continuousOn isOpen_ball hw hG_cont
      (fun u hu ζ hζ ↦ (hG_hasDeriv (ζ, u) ⟨hζ, hu⟩).differentiableAt.differentiableWithinAt)
      hGd_cont).differentiableWithinAt
  have hI_cap_diff : DifferentiableOn ℂ I_cap V := hC_pre_diff.mul hI_in_diff
  -- Relate `spiralSqrt` along `q w u` (`u ∈ (0, 1]`) to `ε * u * D_cap w u` via connectedness.
  refine ⟨δ_cap, hδ_cap_pos, hV_U, I_cap, hI_cap_diff, fun w hw ε hε_pm hanc_eq hq_notCut ↦ ?_⟩
  have hε_ne : ε ≠ 0 := by rcases hε_pm with rfl | rfl <;> norm_num
  have hε_inv : ε⁻¹ = ε := by rcases hε_pm with rfl | rfl <;> norm_num
  have hε_sq : ε ^ 2 = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
  let σ : ℝ → ℂ := fun u ↦
    spiralSqrt (c w) (r w) (q w u) / ((u : ℂ) * D_cap w u)
  have hσ_sq : ∀ u ∈ Ioc (0 : ℝ) 1, (σ u) ^ 2 = 1 := fun u hu ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hsp_sq := spiralSqrt_sq (c w) (hr_mod w (hV_U hw)) (hq_notCut u hu)
    have hden_ne : (u : ℂ) * D_cap w u ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hu.1.ne') (hD_cap_ne w hw u hu_Icc)
    dsimp only [σ]
    rw [div_pow, hsp_sq, hD_cap_sq w hw u hu_Icc, evalPoly_def,
      div_self (by rw [← evalPoly_def, ← hD_cap_sq w hw u hu_Icc]; exact pow_ne_zero 2 hden_ne)]
  have hσ_cont : ContinuousOn σ (Ioc 0 1) := fun u hu ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hsp_c : ContinuousWithinAt (fun t : ℝ ↦ spiralSqrt (c w) (r w) (q w t)) (Ioc 0 1) u :=
      (ContinuousAt.comp (g := spiralSqrt (c w) (r w)) (f := fun t : ℝ ↦ q w t)
        (differentiableAt_spiralSqrt (c w) (r w) (hq_notCut u hu)).continuousAt
        (by dsimp only [q]
            fun_prop : Continuous fun t : ℝ ↦ q w t).continuousAt).continuousWithinAt
    have hD_c : ContinuousWithinAt (fun t : ℝ ↦ (t : ℂ) * D_cap w t) (Ioc 0 1) u := by
      have hG_at : ContinuousWithinAt (fun t : ℝ ↦ D_cap w t) (Icc 0 1) u := by
        dsimp only [D_cap]
        have h1 : ContinuousWithinAt
            (fun t : ℝ ↦ anchoredSqrt c r w₀ w p * Complex.exp ((1 / 2 : ℂ) * L₀ t))
            (Icc 0 1) u :=
          continuousWithinAt_const.mul
            (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
              (continuousWithinAt_const.mul (hL₀_cont u hu_Icc)))
        have h2 : ContinuousOn
            (fun t : ℝ ↦ ∏ k ∈ S_other,
              (((q w t - r w k) / (q w₀ t - r w₀ k)) ^ ((1 : ℂ) / 2) /
                ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2))) (Icc 0 1) :=
          continuousOn_finset_prod_aux' S_other fun k hk t ht ↦ by
            have hquot_t : ContinuousWithinAt
                (fun s : ℝ ↦ (q w s - r w k) / (q w₀ s - r w₀ k)) (Icc 0 1) t :=
              ((by dsimp only [q]
                   fun_prop : Continuous fun s ↦ q w s - r w k).continuousWithinAt).div
                ((by dsimp only [q]
                     fun_prop : Continuous fun s ↦ q w₀ s - r w₀ k).continuousWithinAt)
                (hq0_ne t ht k hk)
            exact (ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
              (f := fun s : ℝ ↦ (q w s - r w k) / (q w₀ s - r w₀ k))
              (hcpow_contAt (hqw_slit w hw t ht k hk)) hquot_t).div_const _
        exact h1.mul (h2 u hu_Icc)
      exact (Complex.continuous_ofReal.continuousWithinAt).mul
        (hG_at.mono Ioc_subset_Icc_self)
    exact hsp_c.div hD_c (mul_ne_zero (ofReal_ne_zero.mpr hu.1.ne') (hD_cap_ne w hw u hu_Icc))
  have hσ_one : σ 1 = ε := by
    dsimp only [σ]
    have hq1 : q w 1 = p := by dsimp [q]; ring
    rw [hq1, Complex.ofReal_one, one_mul, hD_cap_one w hw, hanc_eq]
    have hsp_ne : spiralSqrt (c w) (r w) p ≠ 0 :=
      spiralSqrt_ne_zero (hc_V_ne w hw) (hr_mod w (hV_U hw))
        (hq1 ▸ hq_notCut 1 ⟨zero_lt_one, le_rfl⟩)
    rw [div_mul_eq_div_div_swap, div_self hsp_ne, one_div, hε_inv]
  have hσ_eq : ∀ u ∈ Ioc (0 : ℝ) 1, σ u = ε := fun u hu ↦ by
    have hpm : ∀ t ∈ Ioc (0 : ℝ) 1, σ t = ε ∨ σ t = -ε := fun t ht ↦ by
      have h0 : (σ t - ε) * (σ t + ε) = 0 := by
        calc (σ t - ε) * (σ t + ε) = (σ t) ^ 2 - ε ^ 2 := by ring
          _ = 0 := by rw [hσ_sq t ht, hε_sq, sub_self]
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    by_contra hne_u
    have hσu_neg : σ u = -ε := (hpm u hu).resolve_left hne_u
    have hconn : IsPreconnected (σ '' Ioc 0 1) := isPreconnected_Ioc.image σ hσ_cont
    let U₁ : Set ℂ := ball ε 1
    let U₂ : Set ℂ := ball (-ε) 1
    have hε_norm : ‖ε‖ = 1 := by rcases hε_pm with rfl | rfl <;> simp
    have hsub : σ '' Ioc 0 1 ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hpm t ht with h1 | h1
      · exact Or.inl (by simp [U₁, h1])
      · exact Or.inr (by simp [U₂, h1])
    have hne1 : (σ '' Ioc 0 1 ∩ U₁).Nonempty :=
      ⟨σ 1, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩, by simp [U₁, hσ_one]⟩
    have hne2 : (σ '' Ioc 0 1 ∩ U₂).Nonempty :=
      ⟨σ u, ⟨u, hu, rfl⟩, by simp [U₂, hσu_neg]⟩
    obtain ⟨z, hz⟩ := hconn U₁ U₂ isOpen_ball isOpen_ball hsub hne1 hne2
    have d1 : dist z ε < 1 := hz.2.1
    have d2 : dist z (-ε) < 1 := hz.2.2
    have d12 : (2 : ℝ) = dist ε (-ε) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, hε_norm, mul_one]; norm_num
    linarith [dist_triangle_left ε (-ε) z]
  -- Pointwise identity on `Ioc 0 1` and `η → 0⁺` limit.
  have hpoint : ∀ u ∈ Ioc (0 : ℝ) 1,
      (q w u) ^ i.val / spiralSqrt (c w) (r w) (q w u) * (2 * (u : ℂ) * (p - r w k₀)) =
        ε * (C_pre w * G_in w u) := fun u hu ↦ by
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have hD_ne : D_cap w u ≠ 0 := hD_cap_ne w hw u hu_Icc
    have hsp_eq : spiralSqrt (c w) (r w) (q w u) = ε * ((u : ℂ) * D_cap w u) := by
      have h1 := hσ_eq u hu
      dsimp only [σ] at h1
      exact (div_eq_iff (mul_ne_zero hu_ne hD_ne)).mp h1
    have hprod_inv : (∏ k ∈ S_other,
        (((q w u - r w k) / (q w₀ u - r w₀ k)) ^ ((1 : ℂ) / 2) /
          ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2)))⁻¹ =
        (∏ k ∈ S_other, ((p - r w k) / (p - r w₀ k)) ^ ((1 : ℂ) / 2)) *
          ∏ k ∈ S_other, b_fac k w u := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      dsimp only [b_fac]
      rw [inv_div, div_eq_mul_inv]
      congr 1
      have harg_ne : ((q w u - r w k) / (q w₀ u - r w₀ k)).arg ≠ Real.pi := by
        intro hpi
        have hre_im := Complex.arg_eq_pi_iff.mp hpi
        rcases Complex.mem_slitPlane_iff.mp (hqw_slit w hw u hu_Icc k hk) with hre | him
        · linarith [hre_im.1]
        · exact him hre_im.2
      simpa only [inv_div] using (Complex.inv_cpow _ ((1 : ℂ) / 2) harg_ne).symm
    have hexp_inv : (Complex.exp ((1 / 2 : ℂ) * L₀ u))⁻¹ =
        Complex.exp (-(1 / 2 : ℂ) * L₀ u) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hsp_eq]
    dsimp only [D_cap, C_pre, G_in]
    rw [div_eq_mul_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev,
      _root_.mul_inv_rev, hprod_inv, hexp_inv, hε_inv]
    have hanc_ne_w := hanc_p_ne w hw
    field_simp [hu_ne, hanc_ne_w]
  -- Pass to `η → 0⁺` via boundedness of `G_in w` on `[0, 1]`.
  let g_u : ℝ → ℂ := fun u ↦ ε * (C_pre w * G_in w u)
  have hg_u_cont : ContinuousOn g_u (Icc 0 1) := fun u hu ↦
    continuousWithinAt_const.mul (continuousWithinAt_const.mul
      ((hG_cont (w, u) ⟨hw, by rwa [hu01]⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        fun t ht ↦ ⟨hw, by rwa [hu01]⟩))
  obtain ⟨M_g, hMg⟩ := (isCompact_Icc.image_of_continuousOn hg_u_cont).isBounded.subset_closedBall 0
  have hMg_le : ∀ u ∈ Icc (0 : ℝ) 1, ‖g_u u‖ ≤ max M_g 0 := fun u hu ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hMg ⟨u, hu, rfl⟩ :
      ‖g_u u‖ ≤ M_g).trans (le_max_left _ _)
  have htend0 : Tendsto (fun η : ℝ ↦ ∫ u in η..1, g_u u) (𝓝[>] 0) (𝓝 (ε * I_cap w)) := by
    have h0 : (∫ u in (0 : ℝ)..1, g_u u) = ε * I_cap w := by
      dsimp only [g_u, I_cap]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← h0, Metric.tendsto_nhds]
    intro r_ε hr_ε
    let δ_η : ℝ := min 1 (r_ε / (max M_g 0 + 1))
    have hδ_η_pos : 0 < δ_η := lt_min one_pos (div_pos hr_ε (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ_η_pos] with η ⟨hη_pos, hη_lt⟩
    have hη_le1 : η ≤ 1 := hη_lt.le.trans (min_le_left _ _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hg_u_cont.mono (by
        rw [Set.uIcc_of_le hη_pos.le]
        exact fun x hx ↦ ⟨hx.1, hx.2.trans hη_le1⟩)).intervalIntegrable (μ := volume))
      ((hg_u_cont.mono (by
        rw [Set.uIcc_of_le hη_le1]
        exact fun x hx ↦ ⟨hη_pos.le.trans hx.1, hx.2⟩)).intervalIntegrable (μ := volume))
    have hdiff_eq : (∫ u in η..1, g_u u) - ∫ u in (0 : ℝ)..1, g_u u =
        -(∫ u in (0 : ℝ)..η, g_u u) := by
      rw [← hsplit]; ring
    rw [dist_eq_norm, hdiff_eq, norm_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M_g 0) fun u hu ↦ by
      rw [Set.uIoc_of_le hη_pos.le] at hu
      exact hMg_le u ⟨hu.1.le, hu.2.trans hη_le1⟩
    rw [sub_zero, abs_of_pos hη_pos] at hbd
    have hη_r : η < r_ε / (max M_g 0 + 1) := hη_lt.trans_le (min_le_right _ _)
    have hmul_lt : (max M_g 0) * η < r_ε := by
      have h1 : (max M_g 0 + 1) * η < r_ε := (lt_div_iff₀' (by positivity)).mp hη_r
      nlinarith [le_max_right M_g 0]
    exact hbd.trans_lt hmul_lt
  refine htend0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hη.2.le] at hu
  exact (hpoint u ⟨hη.1.trans_le hu.1, hu.2⟩).symm

end PeriodBVariation

end Hyperelliptic

end
