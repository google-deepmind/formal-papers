/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Topology.MetricSpace.BiLipschitz

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Interval Lipschitz Calculus, Derivative Inversion, and Algebraic Bernstein Rates

Quantitative Lipschitz calculus on compact subsets and compact real intervals `Set.Icc a b`,
derivative-based monotonicity and inverse Lipschitz criteria, algebraic rescaled interval Bernstein
polynomials in `ℝ[X]` with explicit $O(\sqrt{(\log n) / n})$ error bounds for Lipschitz functions,
and sharpness and counterexample witnesses on `ℝ`.

## Main declarations

* `Real.sSup_abs_image_nonneg`, `Real.abs_le_sSup_abs_image`, `Real.sInf_abs_image_le_abs`,
  `Real.sInf_abs_image_pos_of_ne_zero`: compact supremum and infimum norm helpers avoiding totalized
  empty/unbounded `sSup`/`sInf` defaults.
* `LipschitzOnWith.mul_of_abs_le`, `Real.lipschitzOnWith_mul_of_abs_le`,
  `Real.abs_mul_sub_mul_le_of_lipschitz`, `Real.lipschitzMulConst_pos_iff`,
  `Real.lipschitzOnWith_mul_sSup`, `Real.lipschitzOnWith_mul_sSup_pos`: product Lipschitz bounds
  with constant `Lf * Mg + Lg * Mf` and exact strict-positivity characterization.
* `Real.lipschitzOnWith_inv_of_le_abs`,
  `Real.abs_inv_sub_inv_le_of_lipschitz`, `Real.lipschitzOnWith_inv_sInf`,
  `Real.lipschitzOnWith_div_of_abs_le`, `Real.abs_div_sub_div_le_of_lipschitz`,
  `Real.lipschitzOnWith_div_sInf_sSup`: reciprocal and quotient Lipschitz bounds under uniform
  positive lower bounds.
* `AntilipschitzOnWith.lipschitzOnWith_of_leftInvOn`,
  `AntilipschitzOnWith.lipschitzOnWith_of_mapsTo_leftInvOn`: Lipschitz bound for any left/right
  inverse on the image of an antilipschitz map.
* `Real.strictMonoOn_or_strictAntiOn_of_continuousOn_deriv_ne_zero`,
  `Real.mul_abs_sub_le_abs_sub_of_le_abs_deriv`, `Real.antilipschitzOnWith_of_le_abs_deriv`,
  `Real.lipschitzOnWith_inv_of_le_abs_deriv`, `Real.abs_sub_le_inv_mul_of_le_abs_deriv`,
  `Real.lipschitzOnWith_invFunOn_of_le_abs_deriv`, `Real.sInf_abs_deriv_pos_of_ne_zero`,
  `Real.mul_sInf_abs_sub_le_abs_sub_of_deriv_ne_zero`, `Real.antilipschitzOnWith_of_deriv_ne_zero`,
  `Real.lipschitzOnWith_inv_of_deriv_ne_zero`, `Real.abs_sub_le_inv_sInf_abs_deriv_mul`,
  `Real.lipschitzOnWith_invFunOn_of_deriv_ne_zero`: derivative-based strict monotonicity and
  inverse Lipschitz criteria on `Set.Icc a b` (`a < b`).
* `Polynomial.intervalBernsteinPoly`, `Polynomial.intervalBernsteinPoly_def`,
  `Polynomial.intervalBernsteinPoly_zero_degree`, `Polynomial.intervalBernsteinPoly_const`,
  `Polynomial.degree_intervalBernsteinPoly_le`, `Polynomial.eval_intervalBernsteinPoly`,
  `Polynomial.abs_eval_intervalBernsteinPoly_sub_le_of_lipschitz`,
  `Real.inv_two_sqrt_le_half_sqrt_log_div`,
  `Polynomial.abs_eval_intervalBernsteinPoly_sub_le_log_of_lipschitz`: algebraic rescaled Bernstein
  polynomials in `ℝ[X]` and quantitative $O(\sqrt{1/n})$ and $O(\sqrt{(\log n)/n})$ Lipschitz
  approximation bounds on `[a, b]`.
* `Real.lipschitzOnWith_invFunOn_cubic_add_id`, `Real.zero_mul_sSup_lipschitz_const_eq_zero`,
  `Real.not_lipschitzOnWith_invFunOn_cube`,
  `Real.cube_contDiff_strictMono_and_not_lipschitzOnWith_invFunOn`: positive, zero-function
  sharpness, and cubic non-Lipschitz inverse witnesses on `ℝ`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Function
open scoped NNReal ENNReal Topology

/-! ### 1. Compact Supremum and Infimum Norm Helpers -/

namespace Real

section CompactNormHelpers

variable {α : Type*}

/-- Nonnegativity of `sSup ((fun x ↦ |f x|) '' s)` for any `f : α → ℝ` and `s : Set α`. -/
theorem sSup_abs_image_nonneg (s : Set α) (f : α → ℝ) :
    0 ≤ sSup ((fun x ↦ |f x|) '' s) :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Lower-bound property for `sInf`: for any `x ∈ s`, `sInf ((fun y ↦ |f y|) '' s) ≤ |f x|`. -/
theorem sInf_abs_image_le_abs {s : Set α} {f : α → ℝ} {x : α} (hx : x ∈ s) :
    sInf ((fun y ↦ |f y|) '' s) ≤ |f x| :=
  csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _⟩ ⟨x, hx, rfl⟩

/-- Pointwise domination by the compact supremum norm: if `s` is compact and `f : α → ℝ` is
continuous on `s`, then `|f x| ≤ sSup ((fun y ↦ |f y|) '' s)` for every `x ∈ s`. -/
theorem abs_le_sSup_abs_image [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {f : α → ℝ} (hf : ContinuousOn f s) {x : α} (hx : x ∈ s) :
    |f x| ≤ sSup ((fun y ↦ |f y|) '' s) :=
  le_csSup (hs.bddAbove_image hf.abs) ⟨x, hx, rfl⟩

/-- Strict positivity of the compact infimum norm for zero-free continuous functions: if `s` is
compact and nonempty, `f : α → ℝ` is continuous on `s`, and `f x ≠ 0` for all `x ∈ s`, then
`0 < sInf ((fun x ↦ |f x|) '' s)`. -/
theorem sInf_abs_image_pos_of_ne_zero [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    (hne : s.Nonempty) {f : α → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) :
    0 < sInf ((fun x ↦ |f x|) '' s) := by
  obtain ⟨x, hx, heq, _⟩ := hs.exists_sInf_image_eq_and_le hne hf.abs
  rw [heq]
  exact abs_pos.mpr (h0 x hx)

end CompactNormHelpers

end Real

/-! ### 2. Product, Reciprocal, Quotient, and Left-Inverse Lipschitz Calculus -/

section ProductCalculus

/-- Product Lipschitz bound on an arbitrary extended pseudometric space: if `f, g : α → ℝ` are
`Lf`- and `Lg`-Lipschitz on `s` and uniformly bounded on `s` by `Mf, Mg : ℝ≥0`, then `f * g` is
`(Lf * Mg + Lg * Mf)`-Lipschitz on `s`. -/
theorem LipschitzOnWith.mul_of_abs_le {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ (Mf : ℝ)) (hMg : ∀ x ∈ s, |g x| ≤ (Mg : ℝ)) :
    LipschitzOnWith (Lf * Mg + Lg * Mf) (fun x ↦ f x * g x) s := by
  intro x hx y hy
  by_cases htop : edist x y = ⊤
  · by_cases hzero : Lf * Mg + Lg * Mf = 0
    · have h1 : Lf = 0 ∨ Mg = 0 := mul_eq_zero.mp (add_eq_zero.mp hzero).1
      have h2 : Lg = 0 ∨ Mf = 0 := mul_eq_zero.mp (add_eq_zero.mp hzero).2
      have heq : f x * g x = f y * g y := by
        rcases h1 with rfl | rfl
        · rcases h2 with rfl | rfl
          · have hfx : f x = f y := by simpa using hf hx hy
            have hgx : g x = g y := by simpa using hg hx hy
            rw [hfx, hgx]
          · have hfx0 : f x = 0 := abs_nonpos_iff.mp (by simpa using hMf x hx)
            have hfy0 : f y = 0 := abs_nonpos_iff.mp (by simpa using hMf y hy)
            rw [hfx0, hfy0, zero_mul, zero_mul]
        · have hgx0 : g x = 0 := abs_nonpos_iff.mp (by simpa using hMg x hx)
          have hgy0 : g y = 0 := abs_nonpos_iff.mp (by simpa using hMg y hy)
          rw [hgx0, hgy0, mul_zero, mul_zero]
      simp [heq]
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hzero)]
      exact le_top
  · have hfx_le : edist (f x) (f y) ≤ (Lf : ℝ≥0∞) * edist x y := hf hx hy
    have hgx_le : edist (g x) (g y) ≤ (Lg : ℝ≥0∞) * edist x y := hg hx hy
    rw [edist_dist, Real.dist_eq] at hfx_le
    rw [edist_dist, Real.dist_eq] at hgx_le
    rw [edist_dist, Real.dist_eq]
    have hsplit : |f x * g x - f y * g y| ≤ |f x - f y| * (Mg : ℝ) + (Mf : ℝ) * |g x - g y| := by
      have hid : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hMg x hx) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hMf y hy) (abs_nonneg _))
    have hed : edist x y = ENNReal.ofReal (edist x y).toReal := (ENNReal.ofReal_toReal htop).symm
    have hfx_r : |f x - f y| ≤ (Lf : ℝ) * (edist x y).toReal := by
      rw [hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Lf.coe_nonneg] at hfx_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg Lf.coe_nonneg ENNReal.toReal_nonneg)).mp hfx_le
    have hgx_r : |g x - g y| ≤ (Lg : ℝ) * (edist x y).toReal := by
      rw [hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Lg.coe_nonneg] at hgx_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg Lg.coe_nonneg ENNReal.toReal_nonneg)).mp hgx_le
    have hmul_r :
        |f x * g x - f y * g y| ≤ ((Lf * Mg + Lg * Mf : ℝ≥0) : ℝ) * (edist x y).toReal := by
      refine hsplit.trans ?_
      have h1 : |f x - f y| * (Mg : ℝ) ≤ (Lf : ℝ) * (edist x y).toReal * (Mg : ℝ) :=
        mul_le_mul_of_nonneg_right hfx_r Mg.coe_nonneg
      have h2 : (Mf : ℝ) * |g x - g y| ≤ (Mf : ℝ) * ((Lg : ℝ) * (edist x y).toReal) :=
        mul_le_mul_of_nonneg_left hgx_r Mf.coe_nonneg
      calc
        |f x - f y| * (Mg : ℝ) + (Mf : ℝ) * |g x - g y|
            ≤ (Lf : ℝ) * (edist x y).toReal * (Mg : ℝ) +
                (Mf : ℝ) * ((Lg : ℝ) * (edist x y).toReal) :=
              add_le_add h1 h2
        _ = ((Lf * Mg + Lg * Mf : ℝ≥0) : ℝ) * (edist x y).toReal := by
              push_cast
              ring
    rw [hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Lf * Mg + Lg * Mf).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hmul_r

end ProductCalculus

section LeftInverseLipschitz

/-- If `f : α → β` is `K`-antilipschitz on `s` and `g : β → α` maps `t` into `s` as a right
inverse to `f` on `t` (`f (g y) = y` for `y ∈ t`), then `g` is `K`-Lipschitz on `t`. -/
theorem AntilipschitzOnWith.lipschitzOnWith_of_mapsTo_leftInvOn {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} {g : β → α}
    {s : Set α} {t : Set β} (hf : AntilipschitzOnWith K f s) (hg : MapsTo g t s)
    (hinv : LeftInvOn f g t) : LipschitzOnWith K g t := fun _ hx _ hy ↦ by
  have h := hf (hg hx) (hg hy)
  rwa [hinv hx, hinv hy] at h

/-- If `f : α → β` is `K`-antilipschitz on `s` and `g : β → α` maps `f '' s` into `s` with
`f (g y) = y` for all `y ∈ f '' s`, then `g` is `K`-Lipschitz on `f '' s`. -/
theorem AntilipschitzOnWith.lipschitzOnWith_of_leftInvOn {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K : ℝ≥0} {f : α → β} {g : β → α}
    {s : Set α} (hf : AntilipschitzOnWith K f s) (hg : MapsTo g (f '' s) s)
    (hinv : LeftInvOn f g (f '' s)) : LipschitzOnWith K g (f '' s) :=
  hf.lipschitzOnWith_of_mapsTo_leftInvOn hg hinv

end LeftInverseLipschitz

namespace Real

section RealLipschitzCalculus

/-- Real-bound product Lipschitz rule on an extended pseudometric space: if `f, g : α → ℝ` are
`Lf`- and `Lg`-Lipschitz on `s` and uniformly bounded on `s` by `0 ≤ Mf, Mg`, then `f * g` is
`Real.toNNReal (Lf * Mg + Lg * Mf)`-Lipschitz on `s`. -/
theorem lipschitzOnWith_mul_of_abs_le {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg : ℝ≥0} {Mf Mg : ℝ}
    (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Real.toNNReal ((Lf : ℝ) * Mg + (Lg : ℝ) * Mf)) (fun x ↦ f x * g x) s := by
  have h := hf.mul_of_abs_le hg (Mf := ⟨Mf, hMf0⟩) (Mg := ⟨Mg, hMg0⟩) hMf hMg
  have heq : Real.toNNReal ((Lf : ℝ) * Mg + (Lg : ℝ) * Mf) =
      Lf * ⟨Mg, hMg0⟩ + Lg * ⟨Mf, hMf0⟩ := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  rwa [heq]

/-- Explicit real-line product Lipschitz inequality: if `f, g : ℝ → ℝ` satisfy
`|f x - f y| ≤ Lf * |x - y|`, `|g x - g y| ≤ Lg * |x - y|`, `|f x| ≤ Mf`, and `|g x| ≤ Mg`
on `s`, then `|f x * g x - f y * g y| ≤ (Lf * Mg + Lg * Mf) * |x - y|` for all `x, y ∈ s`. -/
theorem abs_mul_sub_mul_le_of_lipschitz {f g : ℝ → ℝ} {s : Set ℝ} {Lf Lg Mf Mg : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ Lf * |x - y|)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ Lg * |x - y|)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x * g x - f y * g y| ≤ (Lf * Mg + Lg * Mf) * |x - y| := by
  have hid : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [hid]
  have h1 : |(f x - f y) * g x| ≤ (Lf * |x - y|) * Mg := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf x hx y hy) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hMg x hx) ((abs_nonneg _).trans (hf x hx y hy)))
  have h2 : |f y * (g x - g y)| ≤ Mf * (Lg * |x - y|) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hg x hx y hy) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hMf y hy) ((abs_nonneg _).trans (hg x hx y hy)))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Strict-positivity characterization of the product Lipschitz constant `Lf * Mg + Lg * Mf`
under nonnegativity: `0 < Lf * Mg + Lg * Mf ↔ (0 < Lf ∧ 0 < Mg) ∨ (0 < Lg ∧ 0 < Mf)`. -/
theorem lipschitzMulConst_pos_iff {Lf Lg Mf Mg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) :
    0 < Lf * Mg + Lg * Mf ↔ (0 < Lf ∧ 0 < Mg) ∨ (0 < Lg ∧ 0 < Mf) := by
  constructor
  · intro h
    by_contra hnot
    rw [not_or, not_and_or, not_and_or] at hnot
    have h1 : Lf * Mg ≤ 0 := by
      rcases hnot.1 with hLf0 | hMg0
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hLf0) hMg
      · exact mul_nonpos_of_nonneg_of_nonpos hLf (not_lt.mp hMg0)
    have h2 : Lg * Mf ≤ 0 := by
      rcases hnot.2 with hLg0 | hMf0
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hLg0) hMf
      · exact mul_nonpos_of_nonneg_of_nonpos hLg (not_lt.mp hMf0)
    linarith
  · rintro (⟨hLf0, hMg0⟩ | ⟨hLg0, hMf0⟩)
    · exact add_pos_of_pos_of_nonneg (mul_pos hLf0 hMg0) (mul_nonneg hLg hMf)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hLf hMg) (mul_pos hLg0 hMf0)

/-- Compact `sSup` product Lipschitz rule: if `s` is compact and `f, g : α → ℝ` are `Lf`- and
`Lg`-Lipschitz on `s`, then `f * g` is Lipschitz on `s` with constant
`Lf * sSup (|g| '' s) + Lg * sSup (|f| '' s)`. -/
theorem lipschitzOnWith_mul_sSup {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg : ℝ≥0} (hs : IsCompact s)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s) :
    LipschitzOnWith
      (Real.toNNReal ((Lf : ℝ) * sSup ((fun x ↦ |g x|) '' s) +
        (Lg : ℝ) * sSup ((fun x ↦ |f x|) '' s)))
      (fun x ↦ f x * g x) s :=
  lipschitzOnWith_mul_of_abs_le (sSup_abs_image_nonneg s f) (sSup_abs_image_nonneg s g) hf hg
    (fun _ hx ↦ abs_le_sSup_abs_image hs hf.continuousOn hx)
    (fun _ hx ↦ abs_le_sSup_abs_image hs hg.continuousOn hx)

/-- Strict positivity of the compact `sSup` product Lipschitz constant when either factor has a
strictly positive Lipschitz constant and the other factor is not identically zero on `s`. -/
theorem lipschitzOnWith_mul_sSup_pos {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg : ℝ≥0} (hs : IsCompact s)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hpos : (0 < Lf ∧ ∃ x ∈ s, g x ≠ 0) ∨ (0 < Lg ∧ ∃ x ∈ s, f x ≠ 0)) :
    0 < (Lf : ℝ) * sSup ((fun x ↦ |g x|) '' s) + (Lg : ℝ) * sSup ((fun x ↦ |f x|) '' s) := by
  refine (lipschitzMulConst_pos_iff Lf.coe_nonneg Lg.coe_nonneg
    (sSup_abs_image_nonneg s f) (sSup_abs_image_nonneg s g)).mpr ?_
  rcases hpos with ⟨hLf, x, hx, hgx⟩ | ⟨hLg, x, hx, hfx⟩
  · exact Or.inl ⟨NNReal.coe_pos.mpr hLf,
      (abs_pos.mpr hgx).trans_le (abs_le_sSup_abs_image hs hg.continuousOn hx)⟩
  · exact Or.inr ⟨NNReal.coe_pos.mpr hLg,
      (abs_pos.mpr hfx).trans_le (abs_le_sSup_abs_image hs hf.continuousOn hx)⟩

private lemma lipschitzOnWith_inv_of_le_norm_emetric {α 𝕜 : Type*} [PseudoEMetricSpace α]
    [NormedDivisionRing 𝕜] {f : α → 𝕜} {s : Set α} {Lf mf : ℝ≥0}
    (hf : LipschitzOnWith Lf f s) (hmf : 0 < mf) (hle : ∀ x ∈ s, (mf : ℝ) ≤ ‖f x‖) :
    LipschitzOnWith (Lf / mf ^ 2) (fun x ↦ (f x)⁻¹) s := by
  intro x hx y hy
  by_cases htop : edist x y = ⊤
  · by_cases hLf : Lf = 0
    · have hfx : f x = f y := by simpa [hLf] using hf hx hy
      simp [hLf, hfx]
    · have hne : Lf / mf ^ 2 ≠ 0 := div_ne_zero hLf (pow_ne_zero 2 hmf.ne')
      rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hne)]
      exact le_top
  · have hfx_ne : f x ≠ 0 := norm_pos_iff.mp ((NNReal.coe_pos.mpr hmf).trans_le (hle x hx))
    have hfy_ne : f y ≠ 0 := norm_pos_iff.mp ((NNReal.coe_pos.mpr hmf).trans_le (hle y hy))
    have hdist_inv : dist (f x)⁻¹ (f y)⁻¹ ≤ dist (f x) (f y) / (mf : ℝ) ^ 2 := by
      rw [dist_inv_inv₀ hfx_ne hfy_ne]
      have hmf_sq : (0 : ℝ) < (mf : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hmf)
      have hprod : (mf : ℝ) ^ 2 ≤ ‖f x‖ * ‖f y‖ := by
        rw [sq]
        exact mul_le_mul (hle x hx) (hle y hy) (NNReal.coe_nonneg mf) (norm_nonneg _)
      exact div_le_div_of_nonneg_left dist_nonneg hmf_sq hprod
    have hed : edist x y = ENNReal.ofReal (edist x y).toReal := (ENNReal.ofReal_toReal htop).symm
    have hfx_le : edist (f x) (f y) ≤ (Lf : ℝ≥0∞) * edist x y := hf hx hy
    have hfx_r : dist (f x) (f y) ≤ (Lf : ℝ) * (edist x y).toReal := by
      rw [edist_dist, hed, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul Lf.coe_nonneg] at hfx_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg Lf.coe_nonneg ENNReal.toReal_nonneg)).mp hfx_le
    have hfin : dist (f x)⁻¹ (f y)⁻¹ ≤ ((Lf / mf ^ 2 : ℝ≥0) : ℝ) * (edist x y).toReal := by
      refine hdist_inv.trans ?_
      have hdiv :
          dist (f x) (f y) / (mf : ℝ) ^ 2 ≤ ((Lf : ℝ) * (edist x y).toReal) / (mf : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hfx_r (sq_nonneg _)
      refine hdiv.trans_eq ?_
      push_cast
      ring
    rw [edist_dist, hed, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Lf / mf ^ 2).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hfin

/-- Real-bound reciprocal Lipschitz rule: if `f : α → ℝ` is `Lf`-Lipschitz on `s` and
`0 < mf ≤ |f x|` on `s`, then `fun x ↦ (f x)⁻¹` is `Real.toNNReal (Lf / mf ^ 2)`-Lipschitz
on `s`. -/
theorem lipschitzOnWith_inv_of_le_abs {α : Type*} [PseudoEMetricSpace α]
    {f : α → ℝ} {s : Set α} {Lf : ℝ≥0} {mf : ℝ}
    (hf : LipschitzOnWith Lf f s) (hmf : 0 < mf) (hle : ∀ x ∈ s, mf ≤ |f x|) :
    LipschitzOnWith (Real.toNNReal ((Lf : ℝ) / mf ^ 2)) (fun x ↦ (f x)⁻¹) s := by
  have h := lipschitzOnWith_inv_of_le_norm_emetric hf (mf := ⟨mf, hmf.le⟩)
    (NNReal.coe_lt_coe.mp hmf) hle
  have heq : Real.toNNReal ((Lf : ℝ) / mf ^ 2) = Lf / ⟨mf, hmf.le⟩ ^ 2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (div_nonneg Lf.coe_nonneg (sq_nonneg mf))]
    push_cast
    rfl
  rwa [heq]

/-- Explicit real-line reciprocal Lipschitz inequality: if `f : ℝ → ℝ` satisfies
`|f x - f y| ≤ Lf * |x - y|` and `0 < mf ≤ |f x|` on `s`, then
`|(f x)⁻¹ - (f y)⁻¹| ≤ (Lf / mf ^ 2) * |x - y|` for all `x, y ∈ s`. -/
theorem abs_inv_sub_inv_le_of_lipschitz {f : ℝ → ℝ} {s : Set ℝ} {Lf mf : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ Lf * |x - y|)
    (hmf : 0 < mf) (hle : ∀ x ∈ s, mf ≤ |f x|)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |(f x)⁻¹ - (f y)⁻¹| ≤ (Lf / mf ^ 2) * |x - y| := by
  have hfx_ne : f x ≠ 0 := abs_pos.mp (hmf.trans_le (hle x hx))
  have hfy_ne : f y ≠ 0 := abs_pos.mp (hmf.trans_le (hle y hy))
  rw [← Real.dist_eq, dist_inv_inv₀ hfx_ne hfy_ne, Real.dist_eq, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hmf_sq : 0 < mf ^ 2 := sq_pos_of_pos hmf
  have hprod : mf ^ 2 ≤ |f x| * |f y| := by
    rw [sq]
    exact mul_le_mul (hle x hx) (hle y hy) hmf.le (abs_nonneg _)
  have h1 : |f x - f y| / (|f x| * |f y|) ≤ |f x - f y| / mf ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) hmf_sq hprod
  have h2 : |f x - f y| / mf ^ 2 ≤ (Lf * |x - y|) / mf ^ 2 :=
    div_le_div_of_nonneg_right (hf x hx y hy) hmf_sq.le
  exact h1.trans (h2.trans_eq (by ring))

/-- Compact `sInf` reciprocal Lipschitz rule: if `s` is compact and nonempty, `f : α → ℝ` is
`Lf`-Lipschitz on `s`, and `f x ≠ 0` on `s`, then `fun x ↦ (f x)⁻¹` is Lipschitz on `s` with
constant `Lf / (sInf (|f| '' s)) ^ 2`. -/
theorem lipschitzOnWith_inv_sInf {α : Type*} [PseudoEMetricSpace α]
    {f : α → ℝ} {s : Set α} {Lf : ℝ≥0} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : LipschitzOnWith Lf f s) (h0 : ∀ x ∈ s, f x ≠ 0) :
    LipschitzOnWith
      (Real.toNNReal ((Lf : ℝ) / (sInf ((fun x ↦ |f x|) '' s)) ^ 2))
      (fun x ↦ (f x)⁻¹) s :=
  lipschitzOnWith_inv_of_le_abs hf (sInf_abs_image_pos_of_ne_zero hs hne hf.continuousOn h0)
    (fun _ hx ↦ sInf_abs_image_le_abs hx)

/-- Parameterized quotient Lipschitz rule: if `f, g : α → ℝ` are `Lf`- and `Lg`-Lipschitz on `s`,
`|f x| ≤ Mf` (`0 ≤ Mf`), and `0 < mg ≤ |g x|` on `s`, then `fun x ↦ f x / g x` is Lipschitz on `s`
with constant `Mf * Lg / mg ^ 2 + Lf / mg`. -/
theorem lipschitzOnWith_div_of_abs_le {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg : ℝ≥0} {Mf mg : ℝ}
    (hMf0 : 0 ≤ Mf) (hmg0 : 0 < mg)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hmg : ∀ x ∈ s, mg ≤ |g x|) :
    LipschitzOnWith (Real.toNNReal (Mf * (Lg : ℝ) / mg ^ 2 + (Lf : ℝ) / mg))
      (fun x ↦ f x / g x) s := by
  have hinv := lipschitzOnWith_inv_of_le_abs hg hmg0 hmg
  have hinv_bd : ∀ x ∈ s, |(g x)⁻¹| ≤ mg⁻¹ := fun x hx ↦ by
    rw [abs_inv]
    exact inv_anti₀ hmg0 (hmg x hx)
  have hmul := lipschitzOnWith_mul_of_abs_le hMf0 (inv_nonneg.mpr hmg0.le) hf hinv hMf hinv_bd
  have heq :
      Real.toNNReal ((Lf : ℝ) * mg⁻¹ +
          (Real.toNNReal ((Lg : ℝ) / mg ^ 2) : ℝ) * Mf) =
        Real.toNNReal (Mf * (Lg : ℝ) / mg ^ 2 + (Lf : ℝ) / mg) := by
    congr 1
    rw [Real.coe_toNNReal _ (div_nonneg Lg.coe_nonneg (sq_nonneg mg))]
    ring
  rw [heq] at hmul
  simpa only [div_eq_mul_inv] using hmul

/-- Explicit real-line quotient Lipschitz inequality: if `f, g : ℝ → ℝ` satisfy
`|f x - f y| ≤ Lf * |x - y|`, `|g x - g y| ≤ Lg * |x - y|`, `|f x| ≤ Mf`, and
`0 < mg ≤ |g x|` on `s`, then
`|f x / g x - f y / g y| ≤ (Mf * Lg / mg ^ 2 + Lf / mg) * |x - y|` for all `x, y ∈ s`. -/
theorem abs_div_sub_div_le_of_lipschitz {f g : ℝ → ℝ} {s : Set ℝ} {Lf Lg Mf mg : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ Lf * |x - y|)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ Lg * |x - y|)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hmg0 : 0 < mg) (hmg : ∀ x ∈ s, mg ≤ |g x|)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x / g x - f y / g y| ≤ (Mf * Lg / mg ^ 2 + Lf / mg) * |x - y| := by
  have hinv : ∀ u ∈ s, ∀ v ∈ s, |(g u)⁻¹ - (g v)⁻¹| ≤ (Lg / mg ^ 2) * |u - v| :=
    fun _ hu _ hv ↦ abs_inv_sub_inv_le_of_lipschitz hg hmg0 hmg hu hv
  have hinv_bd : ∀ z ∈ s, |(g z)⁻¹| ≤ mg⁻¹ := fun z hz ↦ by
    rw [abs_inv]
    exact inv_anti₀ hmg0 (hmg z hz)
  have hmul := abs_mul_sub_mul_le_of_lipschitz hf hinv hMf hinv_bd hx hy
  simp only [div_eq_mul_inv]
  refine hmul.trans_eq ?_
  ring

/-- Compact `sInf`/`sSup` quotient Lipschitz rule: if `s` is compact and nonempty, `f, g : α → ℝ`
are `Lf`- and `Lg`-Lipschitz on `s`, and `g x ≠ 0` on `s`, then `fun x ↦ f x / g x` is Lipschitz
on `s` with constant `Mf * Lg / mg ^ 2 + Lf / mg` where `Mf = sSup (|f| '' s)` and
`mg = sInf (|g| '' s)`. -/
theorem lipschitzOnWith_div_sInf_sSup {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} {s : Set α} {Lf Lg : ℝ≥0} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : LipschitzOnWith Lf f s) (hg : LipschitzOnWith Lg g s)
    (hg0 : ∀ x ∈ s, g x ≠ 0) :
    LipschitzOnWith
      (Real.toNNReal
        (sSup ((fun x ↦ |f x|) '' s) * (Lg : ℝ) / (sInf ((fun x ↦ |g x|) '' s)) ^ 2 +
          (Lf : ℝ) / sInf ((fun x ↦ |g x|) '' s)))
      (fun x ↦ f x / g x) s :=
  lipschitzOnWith_div_of_abs_le (sSup_abs_image_nonneg s f)
    (sInf_abs_image_pos_of_ne_zero hs hne hg.continuousOn hg0) hf hg
    (fun _ hx ↦ abs_le_sSup_abs_image hs hf.continuousOn hx)
    (fun _ hx ↦ sInf_abs_image_le_abs hx)

end RealLipschitzCalculus

/-! ### 3. Derivative-Based Strict Monotonicity and Inverse Lipschitz Theorems on `[a, b]` -/

section DerivMonotonicityAndInverse

private lemma deriv_pos_or_neg_of_continuousOn_ne_zero {a b : ℝ} (hab : a < b) {f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f' x) ∨ (∀ x ∈ Set.Icc a b, f' x < 0) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  rcases lt_or_gt_of_ne (hne a ha) with ha_neg | ha_pos
  · refine Or.inr fun c hc ↦ ?_
    by_contra hnot
    have hc_nonneg : 0 ≤ f' c := not_lt.mp hnot
    have hivt := intermediate_value_Icc hc.1 (hf'.mono (Set.Icc_subset_Icc_right hc.2))
      ⟨ha_neg.le, hc_nonneg⟩
    rcases hivt with ⟨z, hz, hz0⟩
    exact hne z ⟨hz.1, hz.2.trans hc.2⟩ hz0
  · refine Or.inl fun c hc ↦ ?_
    by_contra hnot
    have hc_nonpos : f' c ≤ 0 := not_lt.mp hnot
    have hivt := intermediate_value_Icc' hc.1 (hf'.mono (Set.Icc_subset_Icc_right hc.2))
      ⟨hc_nonpos, ha_pos.le⟩
    rcases hivt with ⟨z, hz, hz0⟩
    exact hne z ⟨hz.1, hz.2.trans hc.2⟩ hz0

/-- Derivative sign dichotomy, strict monotonicity, and exact interval image on `Set.Icc a b`
(`a < b`): if `f` and `f'` are continuous on `[a, b]`, `HasDerivAt f (f' x) x` holds on `(a, b)`,
and `f' x ≠ 0` on `[a, b]`, then either `f' > 0` everywhere on `[a, b]` (so `f` is strictly
increasing on `[a, b]` with image `[f a, f b]`) or `f' < 0` everywhere on `[a, b]` (so `f` is
strictly decreasing on `[a, b]` with image `[f b, f a]`). -/
theorem strictMonoOn_or_strictAntiOn_of_continuousOn_deriv_ne_zero {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    ((∀ x ∈ Set.Icc a b, 0 < f' x) ∧ StrictMonoOn f (Set.Icc a b) ∧
        f '' Set.Icc a b = Set.Icc (f a) (f b)) ∨
      ((∀ x ∈ Set.Icc a b, f' x < 0) ∧ StrictAntiOn f (Set.Icc a b) ∧
        f '' Set.Icc a b = Set.Icc (f b) (f a)) := by
  have hwin : ∀ x ∈ interior (Set.Icc a b), HasDerivWithinAt f (f' x) (interior (Set.Icc a b)) x :=
    fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hderiv x hx).hasDerivWithinAt
  rcases deriv_pos_or_neg_of_continuousOn_ne_zero hab hf' hne with hpos | hneg
  · have hmono : StrictMonoOn f (Set.Icc a b) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hf hwin
        (fun x hx ↦ hpos x (interior_subset hx))
    exact Or.inl ⟨hpos, hmono, hf.image_Icc_of_monotoneOn hab.le hmono.monotoneOn⟩
  · have hanti : StrictAntiOn f (Set.Icc a b) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hf hwin
        (fun x hx ↦ hneg x (interior_subset hx))
    exact Or.inr ⟨hneg, hanti, hf.image_Icc_of_antitoneOn hab.le hanti.antitoneOn⟩

private lemma mul_sub_le_sub_of_le_deriv_on_Icc {a b m : ℝ}
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Set.Icc a b, m ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ f y - f x := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun z hz ↦ by
    rw [interior_Icc] at hz
    exact (hderiv z hz).differentiableAt.differentiableWithinAt
  have hge : ∀ z ∈ interior (Set.Icc a b), m ≤ deriv f z := fun z hz ↦ by
    have hz' : z ∈ Set.Ioo a b := by simpa only [interior_Icc] using hz
    rw [(hderiv z hz').deriv]
    exact hle z (Ioo_subset_Icc_self hz')
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf hdiff hge x hx y hy hxy

/-- Parameterized derivative lower bound implies a bi-directional distance lower bound on
`Set.Icc a b` (`a < b`): if `0 < m ≤ |f' x|` on `[a, b]`, then `m * |x - y| ≤ |f x - f y|`
for all `x, y ∈ [a, b]`. -/
theorem mul_abs_sub_le_abs_sub_of_le_abs_deriv {a b m : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hm : 0 < m) (hle : ∀ x ∈ Set.Icc a b, m ≤ |f' x|)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    m * |x - y| ≤ |f x - f y| := by
  have hne : ∀ z ∈ Set.Icc a b, f' z ≠ 0 := fun z hz ↦ abs_pos.mp (hm.trans_le (hle z hz))
  have hstep : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      m * |u - v| ≤ |f u - f v| := fun u v hu hv huv ↦ by
    have hdx : 0 ≤ v - u := sub_nonneg.mpr huv
    rcases deriv_pos_or_neg_of_continuousOn_ne_zero hab hf' hne with hpos | hneg
    · have hge : ∀ z ∈ Set.Icc a b, m ≤ f' z := fun z hz ↦ by
        have := hle z hz
        rwa [abs_of_pos (hpos z hz)] at this
      have hlow : m * (v - u) ≤ f v - f u :=
        mul_sub_le_sub_of_le_deriv_on_Icc hf hderiv hge hu hv huv
      have hdf : 0 ≤ f v - f u := (mul_nonneg hm.le hdx).trans hlow
      rwa [abs_sub_comm u v, abs_of_nonneg hdx, abs_sub_comm (f u) (f v), abs_of_nonneg hdf]
    · have hge : ∀ z ∈ Set.Icc a b, m ≤ (-f') z := fun z hz ↦ by
        have := hle z hz
        rwa [abs_of_neg (hneg z hz)] at this
      have hlow : m * (v - u) ≤ (-f) v - (-f) u :=
        mul_sub_le_sub_of_le_deriv_on_Icc hf.fun_neg
          (fun z hz ↦ (hderiv z hz).neg) hge hu hv huv
      have hdf : 0 ≤ f u - f v := by
        have hpos_neg : 0 ≤ (-f) v - (-f) u := (mul_nonneg hm.le hdx).trans hlow
        have hneg_eq : (-f) v - (-f) u = f u - f v := by
          simp only [Pi.neg_apply]
          ring
        linarith
      rw [abs_sub_comm u v, abs_of_nonneg hdx, abs_of_nonneg hdf]
      have hneg_eq : (-f) v - (-f) u = f u - f v := by
        simp only [Pi.neg_apply]
        ring
      linarith
  rcases le_total x y with hxy | hyx
  · exact hstep x y hx hy hxy
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]
    exact hstep y x hy hx hyx

/-- Parameterized derivative lower bound implies `AntilipschitzOnWith (Real.toNNReal m⁻¹) f
(Set.Icc a b)` (`a < b`). -/
theorem antilipschitzOnWith_of_le_abs_deriv {a b m : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hm : 0 < m) (hle : ∀ x ∈ Set.Icc a b, m ≤ |f' x|) :
    AntilipschitzOnWith (Real.toNNReal m⁻¹) f (Set.Icc a b) := by
  refine AntilipschitzOnWith.of_le_mul_dist fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hm.le)]
  exact (le_inv_mul_iff₀ hm).mpr
    (mul_abs_sub_le_abs_sub_of_le_abs_deriv hab hf hf' hderiv hm hle hx hy)

/-- Parameterized inverse Lipschitz theorem on `Set.Icc a b` (`a < b`): if `0 < m ≤ |f' x|` on
`[a, b]`, then any inverse `g` mapping `f '' [a, b]` into `[a, b]` with `f (g y) = y` on
`f '' [a, b]` is `(Real.toNNReal m⁻¹)`-Lipschitz on `f '' [a, b]`. -/
theorem lipschitzOnWith_inv_of_le_abs_deriv {a b m : ℝ} (hab : a < b) {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hm : 0 < m) (hle : ∀ x ∈ Set.Icc a b, m ≤ |f' x|)
    (hmaps : MapsTo g (f '' Set.Icc a b) (Set.Icc a b))
    (hinv : LeftInvOn f g (f '' Set.Icc a b)) :
    LipschitzOnWith (Real.toNNReal m⁻¹) g (f '' Set.Icc a b) :=
  (antilipschitzOnWith_of_le_abs_deriv hab hf hf' hderiv hm hle).lipschitzOnWith_of_leftInvOn
    hmaps hinv

/-- Explicit pointwise inverse Lipschitz inequality under a derivative lower bound `0 < m ≤ |f' x|`
on `[a, b]` (`a < b`): `|g u - g v| ≤ m⁻¹ * |u - v|` for `u, v ∈ f '' [a, b]`. -/
theorem abs_sub_le_inv_mul_of_le_abs_deriv {a b m : ℝ} (hab : a < b) {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hm : 0 < m) (hle : ∀ x ∈ Set.Icc a b, m ≤ |f' x|)
    (hmaps : MapsTo g (f '' Set.Icc a b) (Set.Icc a b))
    (hinv : LeftInvOn f g (f '' Set.Icc a b))
    {u v : ℝ} (hu : u ∈ f '' Set.Icc a b) (hv : v ∈ f '' Set.Icc a b) :
    |g u - g v| ≤ m⁻¹ * |u - v| := by
  have h := (lipschitzOnWith_inv_of_le_abs_deriv hab hf hf' hderiv hm hle hmaps hinv).dist_le_mul
    u hu v hv
  simpa only [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hm.le)] using h

/-- Specialization of `Real.lipschitzOnWith_inv_of_le_abs_deriv` to `Function.invFunOn f
(Set.Icc a b)`. -/
theorem lipschitzOnWith_invFunOn_of_le_abs_deriv {a b m : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hm : 0 < m) (hle : ∀ x ∈ Set.Icc a b, m ≤ |f' x|) :
    LipschitzOnWith (Real.toNNReal m⁻¹)
      (Function.invFunOn f (Set.Icc a b)) (f '' Set.Icc a b) :=
  lipschitzOnWith_inv_of_le_abs_deriv hab hf hf' hderiv hm hle
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_mem hx)
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_eq hx)

/-- Strict positivity of `m := sInf ((fun x ↦ |f' x|) '' Set.Icc a b)` when `a < b`, `f'` is
continuous on `[a, b]`, and `f' x ≠ 0` on `[a, b]`. -/
theorem sInf_abs_deriv_pos_of_ne_zero {a b : ℝ} (hab : a < b) {f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    0 < sInf ((fun x ↦ |f' x|) '' Set.Icc a b) :=
  sInf_abs_image_pos_of_ne_zero isCompact_Icc (Set.nonempty_Icc.mpr hab.le) hf' hne

/-- Sharp compact-infimum lower distance bound on `Set.Icc a b` (`a < b`): letting
`m := sInf ((fun x ↦ |f' x|) '' Set.Icc a b)`, we have `0 < m` and `m * |x - y| ≤ |f x - f y|`
for all `x, y ∈ [a, b]`. -/
theorem mul_sInf_abs_sub_le_abs_sub_of_deriv_ne_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    sInf ((fun z ↦ |f' z|) '' Set.Icc a b) * |x - y| ≤ |f x - f y| :=
  mul_abs_sub_le_abs_sub_of_le_abs_deriv hab hf hf' hderiv
    (sInf_abs_deriv_pos_of_ne_zero hab hf' hne)
    (fun _ hz ↦ sInf_abs_image_le_abs hz) hx hy

/-- Derivative non-vanishing implies `AntilipschitzOnWith` on `Set.Icc a b` (`a < b`) with constant
`(sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹`. -/
theorem antilipschitzOnWith_of_deriv_ne_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    AntilipschitzOnWith (Real.toNNReal (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹)
      f (Set.Icc a b) :=
  antilipschitzOnWith_of_le_abs_deriv hab hf hf' hderiv
    (sInf_abs_deriv_pos_of_ne_zero hab hf' hne)
    (fun _ hz ↦ sInf_abs_image_le_abs hz)

/-- Derivative-based inverse Lipschitz theorem on `Set.Icc a b` (`a < b`): under `ContinuousOn f`,
`ContinuousOn f'`, interior `HasDerivAt`, and `f' x ≠ 0` on `[a, b]`, any inverse `g` mapping
`f '' [a, b]` into `[a, b]` with `f (g y) = y` on `f '' [a, b]` is Lipschitz on `f '' [a, b]`
with constant `(sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹`. -/
theorem lipschitzOnWith_inv_of_deriv_ne_zero {a b : ℝ} (hab : a < b) {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0)
    (hmaps : MapsTo g (f '' Set.Icc a b) (Set.Icc a b))
    (hinv : LeftInvOn f g (f '' Set.Icc a b)) :
    LipschitzOnWith (Real.toNNReal (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹)
      g (f '' Set.Icc a b) :=
  (antilipschitzOnWith_of_deriv_ne_zero hab hf hf' hderiv hne).lipschitzOnWith_of_leftInvOn
    hmaps hinv

/-- Explicit pointwise inverse Lipschitz inequality with sharp infimum constant
`m⁻¹ = (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹` on `f '' [a, b]`. -/
theorem abs_sub_le_inv_sInf_abs_deriv_mul {a b : ℝ} (hab : a < b) {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0)
    (hmaps : MapsTo g (f '' Set.Icc a b) (Set.Icc a b))
    (hinv : LeftInvOn f g (f '' Set.Icc a b))
    {u v : ℝ} (hu : u ∈ f '' Set.Icc a b) (hv : v ∈ f '' Set.Icc a b) :
    |g u - g v| ≤ (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹ * |u - v| :=
  abs_sub_le_inv_mul_of_le_abs_deriv hab hf hf' hderiv
    (sInf_abs_deriv_pos_of_ne_zero hab hf' hne)
    (fun _ hz ↦ sInf_abs_image_le_abs hz) hmaps hinv hu hv

/-- Specialization of `Real.lipschitzOnWith_inv_of_deriv_ne_zero` to the canonical partial
inverse `Function.invFunOn f (Set.Icc a b)`. -/
theorem lipschitzOnWith_invFunOn_of_deriv_ne_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Set.Icc a b, f' x ≠ 0) :
    LipschitzOnWith (Real.toNNReal (sInf ((fun x ↦ |f' x|) '' Set.Icc a b))⁻¹)
      (Function.invFunOn f (Set.Icc a b)) (f '' Set.Icc a b) :=
  lipschitzOnWith_inv_of_deriv_ne_zero hab hf hf' hderiv hne
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_mem hx)
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_eq hx)

end DerivMonotonicityAndInverse

end Real

/-! ### 4. Rescaled Algebraic Interval Bernstein Polynomials and Lipschitz Rates -/

namespace Polynomial

open PaperLib.Polynomial

section IntervalBernsteinPoly

/-- Rescaled algebraic interval Bernstein polynomial on `[a, b]` in `ℝ[X]`, obtained by composing
the `[0, 1]` algebraic Bernstein operator `bernsteinOperator n (fun t ↦ f (a + t * (b - a)))`
with the affine rescaling polynomial `C (b - a)⁻¹ * (X - C a)`. -/
noncomputable def intervalBernsteinPoly (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  (bernsteinOperator n (fun t ↦ f (a + t * (b - a)))).comp (C (b - a)⁻¹ * (X - C a))

/-- Definitional unfolding of `Polynomial.intervalBernsteinPoly`. -/
lemma intervalBernsteinPoly_def (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    intervalBernsteinPoly a b n f =
      (bernsteinOperator n (fun t ↦ f (a + t * (b - a)))).comp (C (b - a)⁻¹ * (X - C a)) :=
  rfl

/-- At degree index `n = 0`, `Polynomial.intervalBernsteinPoly a b 0 f` reduces to `C (f a)`. -/
theorem intervalBernsteinPoly_zero_degree (a b : ℝ) (f : ℝ → ℝ) :
    intervalBernsteinPoly a b 0 f = Polynomial.C (f a) := by
  simp [intervalBernsteinPoly_def]

/-- `Polynomial.intervalBernsteinPoly` reproduces constant functions `x ↦ c` as `C c`. -/
theorem intervalBernsteinPoly_const (a b : ℝ) (n : ℕ) (c : ℝ) :
    intervalBernsteinPoly a b n (fun _ ↦ c) = Polynomial.C c := by
  simp [intervalBernsteinPoly_def]

/-- Degree bound for `Polynomial.intervalBernsteinPoly a b n f`: its degree in `WithBot ℕ` is
at most `n`. -/
theorem degree_intervalBernsteinPoly_le (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (intervalBernsteinPoly a b n f).degree ≤ n := by
  rw [intervalBernsteinPoly_def]
  have h1 : (bernsteinOperator n (fun t ↦ f (a + t * (b - a)))).natDegree ≤ n :=
    natDegree_le_of_degree_le (degree_bernsteinOperator_le n _)
  have h2 : (C (b - a)⁻¹ * (X - C a) : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_sub_le _ _).trans (by simp)
  have hnat : ((bernsteinOperator n (fun t ↦ f (a + t * (b - a)))).comp
      (C (b - a)⁻¹ * (X - C a))).natDegree ≤ n :=
    (natDegree_comp_le).trans (by nlinarith)
  exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)

/-- Pointwise evaluation of `Polynomial.intervalBernsteinPoly a b n f` agrees with
`Polynomial.intervalBernsteinApprox a b n f` everywhere on `ℝ` (in particular for `a ≠ b`). -/
@[simp, grind =]
theorem eval_intervalBernsteinPoly (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (intervalBernsteinPoly a b n f).eval x = intervalBernsteinApprox a b n f x := by
  rw [intervalBernsteinPoly_def, eval_comp, intervalBernsteinApprox_def]
  simp [div_eq_inv_mul, mul_comm]

/-- Quantitative $O(1/\sqrt{n})$ Lipschitz approximation bound for `intervalBernsteinPoly`:
if `a < b`, `n ≠ 0`, `|f u - f v| ≤ L * |u - v|` on `[a, b]`, and `x ∈ [a, b]`, then
`|(intervalBernsteinPoly a b n f).eval x - f x| ≤ L * (b - a) / (2 * Real.sqrt n)`. -/
theorem abs_eval_intervalBernsteinPoly_sub_le_of_lipschitz {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : n ≠ 0) {f : ℝ → ℝ} {L : ℝ}
    (hL : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ L * |u - v|)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(intervalBernsteinPoly a b n f).eval x - f x| ≤ L * (b - a) / (2 * Real.sqrt n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ f (a + t * (b - a))
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ∈ Set.Icc a b := fun t ht ↦
    ⟨by nlinarith [ht.1, hba], by nlinarith [ht.2, hba]⟩
  have hφL : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |φ u - φ v| ≤ (L * (b - a)) * |u - v| := fun u hu v hv ↦ by
    dsimp [φ]
    have hdiff := hL _ (hmem u hu) _ (hmem v hv)
    have harg : |(a + u * (b - a)) - (a + v * (b - a))| = (b - a) * |u - v| := by
      have : (a + u * (b - a)) - (a + v * (b - a)) = (b - a) * (u - v) := by ring
      rw [this, abs_mul, abs_of_pos hba]
    rw [harg] at hdiff
    linarith
  let t : ℝ := (x - a) / (b - a)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have hpt : φ t = f x := by
    dsimp [φ, t]
    rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  have heval : (intervalBernsteinPoly a b n f).eval x = (bernsteinOperator n φ).eval t := by
    rw [eval_intervalBernsteinPoly, intervalBernsteinApprox_def]
  rw [heval, ← hpt]
  exact abs_eval_bernsteinOperator_sub_le_div_two_sqrt_of_lipschitz hn hφL ht

end IntervalBernsteinPoly

end Polynomial

namespace Real

/-- For `n ≥ 3`, `1 / (2 * Real.sqrt n) ≤ (1 / 2) * Real.sqrt (Real.log n / n)`. -/
theorem inv_two_sqrt_le_half_sqrt_log_div {n : ℕ} (hn : 3 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ (1 / 2) * Real.sqrt (Real.log n / n) := by
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp_le : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_three.le.trans hn_real
  have hlog : 1 ≤ Real.log n := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hdiv : (1 : ℝ) / n ≤ Real.log n / n := div_le_div_of_nonneg_right hlog hn_pos.le
  have hsqrt : 1 / Real.sqrt n ≤ Real.sqrt (Real.log n / n) := by
    have h1 : Real.sqrt (1 / (n : ℝ)) = 1 / Real.sqrt n := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [← h1]
    exact Real.sqrt_le_sqrt hdiv
  calc
    1 / (2 * Real.sqrt n) = (1 / 2) * (1 / Real.sqrt n) := by ring
    _ ≤ (1 / 2) * Real.sqrt (Real.log n / n) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)

end Real

namespace Polynomial

/-- Quantitative logarithmic Bernstein approximation rate for Lipschitz functions on `[a, b]`:
for `a < b`, `3 ≤ n`, `|f u - f v| ≤ L * |u - v|` on `[a, b]`, and `x ∈ [a, b]`,
`|(intervalBernsteinPoly a b n f).eval x - f x| ≤ (L * (b - a) / 2) * Real.sqrt (Real.log n / n)`.
-/
theorem abs_eval_intervalBernsteinPoly_sub_le_log_of_lipschitz {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 3 ≤ n) {f : ℝ → ℝ} {L : ℝ}
    (hL : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |f u - f v| ≤ L * |u - v|)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(intervalBernsteinPoly a b n f).eval x - f x| ≤
      (L * (b - a) / 2) * Real.sqrt (Real.log n / n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hL0 : 0 ≤ L := by
    have h0 := hL a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)
    rw [abs_sub_comm a b, abs_of_pos hba] at h0
    have habs : 0 ≤ |f a - f b| := abs_nonneg _
    nlinarith
  have hn0 : n ≠ 0 := by omega
  refine (abs_eval_intervalBernsteinPoly_sub_le_of_lipschitz hab hn0 hL hx).trans ?_
  have hrw : L * (b - a) / (2 * Real.sqrt n) = (L * (b - a)) * (1 / (2 * Real.sqrt n)) := by ring
  rw [hrw]
  refine (mul_le_mul_of_nonneg_left (Real.inv_two_sqrt_le_half_sqrt_log_div hn)
    (mul_nonneg hL0 hba.le)).trans_eq ?_
  ring

end Polynomial

/-! ### 5. Nontrivial Witnesses and Sharpness Counterexamples -/

namespace Real

section Witnesses

/-- Positive derivative-inversion witness on `ℝ`: the map `x ↦ x ^ 3 + x` maps `Set.Icc (-1) 1`
onto `Set.Icc (-2) 2`, and its inverse `Function.invFunOn` is `1`-Lipschitz on `Set.Icc (-2) 2`. -/
theorem lipschitzOnWith_invFunOn_cubic_add_id :
    (fun x : ℝ ↦ x ^ 3 + x) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-2 : ℝ) 2 ∧
      LipschitzOnWith 1 (Function.invFunOn (fun x : ℝ ↦ x ^ 3 + x) (Set.Icc (-1 : ℝ) 1))
        (Set.Icc (-2 : ℝ) 2) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
  let f' : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 1
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hf_cont : ContinuousOn f (Set.Icc (-1) 1) := by fun_prop
  have hf'_cont : ContinuousOn f' (Set.Icc (-1) 1) := by fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x := fun x _ ↦
    (hasDerivAt_pow 3 x).fun_add (hasDerivAt_id x)
  have hne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f' x ≠ 0 := fun x _ ↦ by
    dsimp [f']
    positivity
  have hmono : StrictMonoOn f (Set.Icc (-1) 1) := by
    rcases strictMonoOn_or_strictAntiOn_of_continuousOn_deriv_ne_zero hab hf_cont hf'_cont hderiv
        hne with ⟨_, hm, _⟩ | ⟨hneg, _, _⟩
    · exact hm
    · exfalso
      have h0 : f' 0 < 0 := hneg 0 (by norm_num)
      dsimp [f'] at h0
      linarith
  have himg : f '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-2 : ℝ) 2 := by
    have h := hf_cont.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
    convert h using 2 <;> norm_num [f]
  have hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 : ℝ) ≤ |f' x| := fun x _ ↦ by
    have hp : 1 ≤ f' x := by
      dsimp [f']
      nlinarith [sq_nonneg x]
    exact hp.trans (le_abs_self _)
  have hinv := lipschitzOnWith_inv_of_le_abs_deriv hab hf_cont hf'_cont hderiv zero_lt_one hle
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_mem (f := f) hx)
    (fun _ ⟨_, hx, heq⟩ ↦ heq ▸ Function.invFunOn_apply_eq (f := f) hx)
  rw [himg, inv_one, Real.toNNReal_one] at hinv
  exact ⟨himg, hinv⟩

/-- Zero-function sharpness for the product Lipschitz constant: `f = g = 0` on `Set.Icc 0 1` are
both `1`-Lipschitz (with strictly positive Lipschitz constants `1 > 0`), yet the product bound
`Lf * Mg + Lg * Mf` evaluates to `0`, refuting strict positivity without non-vanishing. -/
theorem zero_mul_sSup_lipschitz_const_eq_zero :
    LipschitzOnWith (1 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      ((1 : ℝ) * sSup ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc (0 : ℝ) 1) +
        (1 : ℝ) * sSup ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc (0 : ℝ) 1)) = 0 := by
  refine ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.weaken zero_le_one, ?_⟩
  have himg : ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc (0 : ℝ) 1) = {0} := by
    ext y
    simp only [abs_zero, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
  rw [himg, csSup_singleton]
  ring

private lemma strictMono_cube : StrictMono (fun x : ℝ ↦ x ^ 3) := by
  intro x y hxy
  have hfact : y ^ 3 - x ^ 3 = (y - x) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) := by ring
  have hpos : 0 < (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 := by
    by_contra hnot
    have hle : (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 ≤ 0 := not_lt.mp hnot
    have hy0 : y = 0 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hx0 : x = 0 := by nlinarith [sq_nonneg (x + y / 2), hy0]
    linarith
  have hdiff : 0 < y ^ 3 - x ^ 3 := by
    rw [hfact]
    exact mul_pos (sub_pos.mpr hxy) hpos
  linarith

/-- Cubic inverse counterexample: the inverse `Function.invFunOn (fun x : ℝ ↦ x ^ 3)
(Set.Icc (-1) 1)` is not `K`-Lipschitz on `Set.Icc (-1 : ℝ) 1` for any `K : ℝ≥0`. -/
theorem not_lipschitzOnWith_invFunOn_cube (K : ℝ≥0) :
    ¬ LipschitzOnWith K (Function.invFunOn (fun x : ℝ ↦ x ^ 3) (Set.Icc (-1 : ℝ) 1))
      (Set.Icc (-1 : ℝ) 1) := by
  intro hK
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  let g : ℝ → ℝ := Function.invFunOn f (Set.Icc (-1 : ℝ) 1)
  have hf_inj : InjOn f (Set.Icc (-1 : ℝ) 1) := strictMono_cube.injective.injOn
  let t : ℝ := 1 / ((K : ℝ) + 2)
  have ht_pos : 0 < t := by positivity
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp [t]
    rw [one_div_le (by positivity) (by norm_num)]
    linarith [K.coe_nonneg]
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have ht3_mem : f t ∈ Set.Icc (-1 : ℝ) 1 := by
    have h0 : 0 ≤ f t := by
      dsimp [f]
      positivity
    exact ⟨by linarith, pow_le_one₀ ht_pos.le (by linarith)⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hg_t3 : g (f t) = t := hf_inj.leftInvOn_invFunOn ht_mem
  have hg_0 : g 0 = 0 := by
    have h0 := hf_inj.leftInvOn_invFunOn h0_mem
    rwa [hf0] at h0
  have hdist := hK.dist_le_mul (f t) ht3_mem 0 h0_mem
  change dist (g (f t)) (g 0) ≤ (K : ℝ) * dist (f t) 0 at hdist
  rw [hg_t3, hg_0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos ht_pos,
    abs_of_nonneg (pow_nonneg ht_pos.le 3)] at hdist
  have h1 : 1 ≤ (K : ℝ) * t ^ 2 := by
    have hdiv : t / t ≤ ((K : ℝ) * (t ^ 3)) / t := div_le_div_of_nonneg_right hdist ht_pos.le
    rw [div_self ht_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [ht_pos.ne']
  have hKt_lt : (K : ℝ) * t < 1 := by
    dsimp [t]
    rw [← div_eq_mul_one_div, div_lt_one (by positivity)]
    linarith
  have hK_lt : (K : ℝ) * t ^ 2 < 1 := by
    have hmul : (K : ℝ) * t ^ 2 = ((K : ℝ) * t) * t := by ring
    rw [hmul]
    calc
      ((K : ℝ) * t) * t ≤ 1 * t := mul_le_mul_of_nonneg_right hKt_lt.le ht_pos.le
      _ < 1 := by linarith
  linarith

/-- Combined sharpness witness for the cubic `x ↦ x ^ 3` on `Set.Icc (-1 : ℝ) 1`: it is smooth
(`ContDiff ℝ ⊤`), strictly increasing everywhere, maps `Set.Icc (-1) 1` onto `Set.Icc (-1) 1`,
yet its inverse `Function.invFunOn` is not `K`-Lipschitz on `Set.Icc (-1) 1` for any `K : ℝ≥0`. -/
theorem cube_contDiff_strictMono_and_not_lipschitzOnWith_invFunOn :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 3) ∧ StrictMono (fun x : ℝ ↦ x ^ 3) ∧
      (fun x : ℝ ↦ x ^ 3) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 ∧
      ∀ K : ℝ≥0, ¬ LipschitzOnWith K
        (Function.invFunOn (fun x : ℝ ↦ x ^ 3) (Set.Icc (-1 : ℝ) 1)) (Set.Icc (-1 : ℝ) 1) := by
  have himg : (fun x : ℝ ↦ x ^ 3) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    have h := (continuous_pow 3).continuousOn.image_Icc_of_monotoneOn (by norm_num : (-1 : ℝ) ≤ 1)
      (strictMono_cube.monotone.monotoneOn _)
    convert h using 2 <;> norm_num
  exact ⟨contDiff_id.pow 3, strictMono_cube, himg, not_lipschitzOnWith_invFunOn_cube⟩

end Witnesses

end Real

end
