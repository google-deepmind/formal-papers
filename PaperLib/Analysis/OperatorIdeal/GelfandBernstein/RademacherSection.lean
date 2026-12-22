/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Rademacher Sections for High-Codimension $\ell_1^N / \ell_\infty^N$ Widths

This module constructs deterministic $\pm 1$ matrices $A \in \{-1, 1\}^{N \times k}$ in the
high-codimension regime $1 \le k \le N / 1000$ whose image embeds $\ell_2^k$ into $\ell_1^N$
with distortion $O(1)$ while keeping all row entries bounded by $\sqrt{k}$, as well as sparse
Rademacher restricted bi-Lipschitz matrices $A \in \{-1, 1\}^{m \times N}$ on all $s$-sparse
vectors. This finite-sum probabilistic construction supplies the sharp $q = \infty$ upper bound in
the Gluskin–Kashin–Vybíral finite-dimensional Gelfand-width theorem and the $0 < p \le 1$ upper
bound in the Foucart–Pajor–Rauhut–Ullrich theorem without requiring measure-theoretic product
spaces.

## Main results

* `PaperLib.NormedSpace.exists_rademacher_section_l1_linfty`: for $1 \le k$ and $1000 k \le N$,
  there exists $A: \mathrm{Fin}\,N \to \mathrm{Fin}\,k \to \mathbb{R}$ such that for every
  $a \in \mathbb{R}^k$,
  1. $\max_i |(A a)_i| \le \sqrt{k} \|a\|_2$, and
  2. $\frac{1}{80} N \|a\|_2 \le \sum_i |(A a)_i|$.
* `PaperLib.NormedSpace.exists_rademacher_sparse_embedding`: for $1 \le m$, $1 \le s \le N$ with
  $\binom{N}{s} 641^s e^{-m/25} < 1/2$, there exists $A: \mathrm{Fin}\,m \to \mathrm{Fin}\,N \to
  \mathbb{R}$ satisfying $\frac{1}{80}\sqrt{m}\|z\|_2 \le \|A z\|_2 \le 4\sqrt{m}\|z\|_2$ for
  every $s$-sparse vector $z \in \mathbb{R}^N$.

*:
  * `exists_rademacher_section_l1_linfty`.
  * `exists_rademacher_sparse_embedding`.

## References

* E. D. Gluskin, *Norms of random matrices and widths of finite-dimensional sets* (1983),
  Mat. Sb. (N.S.) 120(162), no. 2, 180–189 / Math. USSR-Sb. 48 (1984), no. 1, 173–182,
  Theorem 1, doi:10.1070/SM1984v048n01ABEH002667.
* J. Vybíral, *Widths of embeddings in function spaces* (2008), J. Complexity 24(4), 545–570,
  Lemma 4.7, doi:10.1016/j.jco.2008.01.002.
* S. Foucart, A. Pajor, H. Rauhut, and T. Ullrich, *The Gelfand widths of $\ell_p$-balls for
  $0 < p \le 1$* (2010), J. Complexity 26(6), 629–640, Theorem 1.1,
  doi:10.1016/j.jco.2010.04.004.
-/

public section

noncomputable section

open scoped BigOperators NNReal
open MeasureTheory Metric Set

namespace PaperLib.NormedSpace

/-! ### 1. Elementary Rademacher Inequalities -/

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

private lemma sum_rademacherSign_exp (x : ℝ) :
    (1 / 2 : ℝ) * ∑ b : Bool, Real.exp (rademacherSign b * x) = Real.cosh x := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [rademacherSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  ring

private lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [Real.cosh_neg, neg_sq] using hnonneg (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    let h : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1
      ring
    have hmono : MonotoneOn h (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          have ht0 : 0 < t := ht
          rw [(hderiv t).deriv]
          have hsinh_nn : 0 ≤ Real.sinh t := by
            rw [Real.sinh_eq]
            have h1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
            linarith
          exact mul_nonneg ht0.le hsinh_nn)
    intro t ht
    have h0t : h 0 ≤ h t := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [h, zero_mul, Real.sinh_zero, sub_self] at h0t
    linarith
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2) / 2) * Real.cosh t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-(t ^ 2) / 2) * (Real.sinh t - t * Real.cosh t)) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (h1.neg.div_const 2) using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2) / 2))
        (Real.exp (-(t ^ 2) / 2) * (-t)) t := hpow.exp
    convert hexp.mul (Real.hasDerivAt_cosh t) using 1
    ring
  have hanti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hg_deriv t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hsinh_le t ht0.le)))
  have hgy : g y ≤ g 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
  simp only [g, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, Real.cosh_zero,
    mul_one] at hgy
  have hmul := mul_le_mul_of_nonneg_left hgy (Real.exp_pos (y ^ 2 / 2)).le
  calc Real.cosh y
      = Real.exp (y ^ 2 / 2) * (Real.exp (-(y ^ 2) / 2) * Real.cosh y) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : y ^ 2 / 2 + -(y ^ 2) / 2 = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
    _ ≤ Real.exp (y ^ 2 / 2) * 1 := hmul
    _ = Real.exp (y ^ 2 / 2) := mul_one _

private def radInner {k : ℕ} (v : Fin k → ℝ) (σ : Fin k → Bool) : ℝ :=
  ∑ j : Fin k, rademacherSign (σ j) * v j

private lemma avg_exp_radInner {k : ℕ} (v : Fin k → ℝ) (t : ℝ) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (t * radInner v σ) =
      ∏ j : Fin k, Real.cosh (t * v j) := by
  have hexp : ∀ σ : Fin k → Bool,
      Real.exp (t * radInner v σ) = ∏ j : Fin k, Real.exp (rademacherSign (σ j) * (t * v j)) := by
    intro σ
    rw [radInner, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun j b ↦ Real.exp (rademacherSign b * (t * v j)))]
  have hhalf : (1 / (2 : ℝ) ^ k) = ∏ _j : Fin k, (1 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  rw [hhalf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ sum_rademacherSign_exp (t * v j)

private lemma avg_exp_radInner_le {k : ℕ} {v : Fin k → ℝ} (hv : ∑ j : Fin k, (v j) ^ 2 = 1)
    (t : ℝ) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (t * radInner v σ) ≤
      Real.exp (t ^ 2 / 2) := by
  rw [avg_exp_radInner]
  calc ∏ j : Fin k, Real.cosh (t * v j)
      ≤ ∏ j : Fin k, Real.exp ((t * v j) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Real.cosh_pos _).le)
          (fun j _ ↦ cosh_le_exp_sq_div_two (t * v j))
    _ = Real.exp (∑ j : Fin k, (t * v j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 / 2) := by
        congr 1
        have hsum : ∑ j : Fin k, (t * v j) ^ 2 / 2 = (t ^ 2 / 2) * ∑ j : Fin k, (v j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum, hv, mul_one]

private lemma integral_exp_neg_sq_add_mul (y : ℝ) :
    ∫ t : ℝ, Real.exp (-t ^ 2 + t * y) = Real.exp (y ^ 2 / 4) * Real.sqrt Real.pi := by
  have hrewrite : ∀ t : ℝ,
      Real.exp (-t ^ 2 + t * y) = Real.exp (y ^ 2 / 4) * Real.exp (-1 * (t - y / 2) ^ 2) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) (y / 2),
    integral_gaussian (1 : ℝ), div_one]

private lemma avg_exp_sq_radInner_le {k : ℕ} {v : Fin k → ℝ} (hv : ∑ j : Fin k, (v j) ^ 2 = 1) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4) ≤ Real.sqrt 2 := by
  have hpt : ∀ t : ℝ,
      (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-t ^ 2 + t * radInner v σ) ≤
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    intro t
    have hmul := mul_le_mul_of_nonneg_left (avg_exp_radInner_le hv t) (Real.exp_pos (-t ^ 2)).le
    have hlhs : Real.exp (-t ^ 2) *
        ((1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (t * radInner v σ)) =
        (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-t ^ 2 + t * radInner v σ) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ (Real.exp_add _ _).symm
    have hrhs : Real.exp (-t ^ 2) * Real.exp (t ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [hlhs, hrhs] at hmul
  have hint_term : ∀ σ : Fin k → Bool,
      Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 + t * radInner v σ)) := by
    intro σ
    have hrewrite : (fun t : ℝ ↦ Real.exp (-t ^ 2 + t * radInner v σ)) =
        fun t : ℝ ↦ Real.exp ((radInner v σ) ^ 2 / 4) *
          Real.exp (-1 * (t - radInner v σ / 2) ^ 2) := by
      ext t
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrewrite]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_right
      (radInner v σ / 2)).const_mul _
  have hint_lhs : Integrable (fun t : ℝ ↦
      (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-t ^ 2 + t * radInner v σ)) :=
    (integrable_finsetSum Finset.univ fun σ _ ↦ hint_term σ).const_mul _
  have hint_rhs : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_term σ] at hint_le
  simp_rw [integral_exp_neg_sq_add_mul] at hint_le
  rw [integral_gaussian (1 / 2 : ℝ), ← Finset.sum_mul] at hint_le
  have hpi : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [div_div_eq_mul_div, div_one, mul_comm, Real.sqrt_mul zero_le_two]
  rw [hpi, ← mul_assoc] at hint_le
  exact le_of_mul_le_mul_right hint_le (Real.sqrt_pos.mpr Real.pi_pos)

/-! ### 2. Second and Fourth Moments and Paley–Zygmund Lower Tail -/

private lemma sum_eq_zero_of_invol_neg {α : Type*} [Fintype α] (φ : α → α)
    (hφ : ∀ x, φ (φ x) = x) (f : α → ℝ) (hf : ∀ x, f (φ x) = -f x) :
    ∑ x : α, f x = 0 := by
  let e : α ≃ α := ⟨φ, φ, hφ, hφ⟩
  have h1 : ∑ x : α, f (e x) = ∑ x : α, f x := Equiv.sum_comp e f
  have h2 : ∑ x : α, f (e x) = -∑ x : α, f x := by
    simp only [e, Equiv.coe_fn_mk, hf, Finset.sum_neg_distrib]
  linarith

private lemma sum_flip_zero {k : ℕ} (i : Fin k) (f : (Fin k → Bool) → ℝ)
    (hf : ∀ σ : Fin k → Bool, f (Function.update σ i (!(σ i))) = -f σ) :
    ∑ σ : Fin k → Bool, f σ = 0 := by
  refine sum_eq_zero_of_invol_neg (fun σ ↦ Function.update σ i (!(σ i))) ?_ f hf
  intro σ
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma avg_sq_radInner {k : ℕ} (v : Fin k → ℝ) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, (radInner v σ) ^ 2 = ∑ j : Fin k, (v j) ^ 2 := by
  have hexp : ∀ σ : Fin k → Bool,
      (radInner v σ) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k,
          rademacherSign (σ i) * rademacherSign (σ j) * (v i * v j) := by
    intro σ
    rw [radInner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  have hswap :
      ∑ σ : Fin k → Bool, ∑ i : Fin k, ∑ j : Fin k,
        rademacherSign (σ i) * rademacherSign (σ j) * (v i * v j) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ σ : Fin k → Bool,
        rademacherSign (σ i) * rademacherSign (σ j) * (v i * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap]
  have hterm : ∀ i j : Fin k,
      ∑ σ : Fin k → Bool, rademacherSign (σ i) * rademacherSign (σ j) * (v i * v j) =
        if i = j then (2 : ℝ) ^ k * (v i) ^ 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have h1 : ∀ σ : Fin k → Bool,
          rademacherSign (σ i) * rademacherSign (σ i) * (v i * v i) = (v i) ^ 2 := by
        intro σ
        rw [← sq, rademacherSign_sq, one_mul, sq]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    · refine sum_flip_zero i _ fun σ ↦ ?_
      simp [Function.update_self, Function.update_of_ne (Ne.symm hij), rademacherSign_not]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hpow]

private lemma sum_four_signs_zero_of_unpaired {k : ℕ} {i₁ i₂ i₃ i₄ : Fin k}
    (h12 : ¬(i₁ = i₂ ∧ i₃ = i₄)) (h13 : ¬(i₁ = i₃ ∧ i₂ = i₄)) (h14 : ¬(i₁ = i₄ ∧ i₂ = i₃)) :
    ∑ σ : Fin k → Bool,
      rademacherSign (σ i₁) * rademacherSign (σ i₂) *
        rademacherSign (σ i₃) * rademacherSign (σ i₄) = 0 := by
  have flip_one : ∀ a : Fin k,
      ((if a = i₁ then 1 else 0) + (if a = i₂ then 1 else 0) +
       (if a = i₃ then 1 else 0) + (if a = i₄ then 1 else 0)) % 2 = 1 →
      ∑ σ : Fin k → Bool,
        rademacherSign (σ i₁) * rademacherSign (σ i₂) *
          rademacherSign (σ i₃) * rademacherSign (σ i₄) = 0 := by
    intro a hodd
    refine sum_flip_zero a _ fun σ ↦ ?_
    have hfactor : ∀ b : Fin k,
        rademacherSign (Function.update σ a (!(σ a)) b) =
          (if a = b then (-1 : ℝ) else 1) * rademacherSign (σ b) := by
      intro b
      by_cases hab : a = b
      · subst hab; simp [rademacherSign_not]
      · simp [hab, Function.update_of_ne (Ne.symm hab)]
    rw [hfactor i₁, hfactor i₂, hfactor i₃, hfactor i₄]
    have hsign : (if a = i₁ then (-1 : ℝ) else 1) * (if a = i₂ then (-1 : ℝ) else 1) *
        (if a = i₃ then (-1 : ℝ) else 1) * (if a = i₄ then (-1 : ℝ) else 1) = -1 := by
      split_ifs at hodd ⊢ <;> norm_num at hodd ⊢
    calc ((if a = i₁ then (-1 : ℝ) else 1) * rademacherSign (σ i₁)) *
          ((if a = i₂ then (-1 : ℝ) else 1) * rademacherSign (σ i₂)) *
          ((if a = i₃ then (-1 : ℝ) else 1) * rademacherSign (σ i₃)) *
          ((if a = i₄ then (-1 : ℝ) else 1) * rademacherSign (σ i₄))
        = ((if a = i₁ then (-1 : ℝ) else 1) * (if a = i₂ then (-1 : ℝ) else 1) *
            (if a = i₃ then (-1 : ℝ) else 1) * (if a = i₄ then (-1 : ℝ) else 1)) *
          (rademacherSign (σ i₁) * rademacherSign (σ i₂) *
            rademacherSign (σ i₃) * rademacherSign (σ i₄)) := by ring
      _ = -(rademacherSign (σ i₁) * rademacherSign (σ i₂) *
            rademacherSign (σ i₃) * rademacherSign (σ i₄)) := by rw [hsign, neg_one_mul]
  by_cases ha : i₁ = i₂
  · have hb : i₃ ≠ i₄ := fun h ↦ h12 ⟨ha, h⟩
    by_cases hc : i₁ = i₃
    · exact flip_one i₄ (by simp [ha, Ne.symm hb, (hc.symm.trans ha).symm])
    · exact flip_one i₃ (by simp [ha, hb, show i₃ ≠ i₂ by rw [← ha]; exact Ne.symm hc])
  · by_cases hb : i₁ = i₃
    · have hc : i₂ ≠ i₄ := fun h ↦ h13 ⟨hb, h⟩
      by_cases hd : i₁ = i₄
      · exact flip_one i₂ (by simp [Ne.symm ha, hc,
          show i₂ ≠ i₃ by rw [← hb]; exact Ne.symm ha])
      · exact flip_one i₂ (by simp [Ne.symm ha, hc,
          show i₂ ≠ i₃ by rw [← hb]; exact Ne.symm ha])
    · by_cases hc : i₁ = i₄
      · have hd : i₂ ≠ i₃ := fun h ↦ h14 ⟨hc, h⟩
        exact flip_one i₂ (by simp [Ne.symm ha, hd,
          show i₂ ≠ i₄ by rw [← hc]; exact Ne.symm ha])
      · exact flip_one i₁ (by simp [ha, hb, hc])

private lemma avg_pow_four_radInner_le {k : ℕ} (v : Fin k → ℝ) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, (radInner v σ) ^ 4 ≤
      3 * (∑ j : Fin k, (v j) ^ 2) ^ 2 := by
  have hexp : ∀ σ : Fin k → Bool,
      (radInner v σ) ^ 4 =
        ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
          (rademacherSign (σ i₁) * rademacherSign (σ i₂) *
            rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
          (v i₁ * v i₂ * v i₃ * v i₄) := by
    intro σ
    have h2 : (radInner v σ) ^ 2 =
        ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          (rademacherSign (σ i₁) * v i₁) * (rademacherSign (σ i₂) * v i₂) := by
      rw [radInner, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.mul_sum ..
    have h4 : (radInner v σ) ^ 4 = (radInner v σ) ^ 2 * (radInner v σ) ^ 2 := by ring
    rw [h4, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
    ring
  simp_rw [hexp]
  have hswap :
      ∑ σ : Fin k → Bool, ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
        (rademacherSign (σ i₁) * rademacherSign (σ i₂) *
          rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
        (v i₁ * v i₂ * v i₃ * v i₄) =
      ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
        (∑ σ : Fin k → Bool,
          rademacherSign (σ i₁) * rademacherSign (σ i₂) *
            rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
        (v i₁ * v i₂ * v i₃ * v i₄) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hterm : ∀ i₁ i₂ i₃ i₄ : Fin k,
      (∑ σ : Fin k → Bool,
        rademacherSign (σ i₁) * rademacherSign (σ i₂) *
          rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
        (v i₁ * v i₂ * v i₃ * v i₄) ≤
      (2 : ℝ) ^ k *
        ((if i₁ = i₂ ∧ i₃ = i₄ then (v i₁) ^ 2 * (v i₃) ^ 2 else 0) +
         (if i₁ = i₃ ∧ i₂ = i₄ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) +
         (if i₁ = i₄ ∧ i₂ = i₃ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0)) := by
    intro i₁ i₂ i₃ i₄
    have hcard : (∑ _σ : Fin k → Bool, (1 : ℝ)) = (2 : ℝ) ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    have hnonneg_ite : ∀ (P : Prop) [Decidable P] (x : ℝ), 0 ≤ x → 0 ≤ if P then x else 0 :=
      fun P _ x hx ↦ by split_ifs <;> [exact hx; exact le_rfl]
    by_cases h12 : i₁ = i₂ ∧ i₃ = i₄
    · rcases h12 with ⟨rfl, rfl⟩
      have hprod : ∀ σ : Fin k → Bool,
          rademacherSign (σ i₁) * rademacherSign (σ i₁) *
            rademacherSign (σ i₃) * rademacherSign (σ i₃) = 1 := fun σ ↦ by
        calc rademacherSign (σ i₁) * rademacherSign (σ i₁) *
              rademacherSign (σ i₃) * rademacherSign (σ i₃)
            = (rademacherSign (σ i₁)) ^ 2 * (rademacherSign (σ i₃)) ^ 2 := by ring
          _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
      simp_rw [hprod]
      rw [hcard]
      have hvv : v i₁ * v i₁ * v i₃ * v i₃ = (v i₁) ^ 2 * (v i₃) ^ 2 := by ring
      rw [hvv]
      simp only [true_and, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha := hnonneg_ite (i₁ = i₃ ∧ i₁ = i₃) ((v i₁) ^ 2 * (v i₁) ^ 2) (by positivity)
      have hb := hnonneg_ite (i₁ = i₃ ∧ i₁ = i₃) ((v i₁) ^ 2 * (v i₁) ^ 2) (by positivity)
      linarith
    · by_cases h13 : i₁ = i₃ ∧ i₂ = i₄
      · rcases h13 with ⟨rfl, rfl⟩
        have hprod : ∀ σ : Fin k → Bool,
            rademacherSign (σ i₁) * rademacherSign (σ i₂) *
              rademacherSign (σ i₁) * rademacherSign (σ i₂) = 1 := fun σ ↦ by
          calc rademacherSign (σ i₁) * rademacherSign (σ i₂) *
                rademacherSign (σ i₁) * rademacherSign (σ i₂)
              = (rademacherSign (σ i₁)) ^ 2 * (rademacherSign (σ i₂)) ^ 2 := by ring
            _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
        simp_rw [hprod]
        rw [hcard]
        have hvv : v i₁ * v i₂ * v i₁ * v i₂ = (v i₁) ^ 2 * (v i₂) ^ 2 := by ring
        rw [hvv]
        simp only [true_and, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha := hnonneg_ite (i₁ = i₂ ∧ i₁ = i₂) ((v i₁) ^ 2 * (v i₁) ^ 2) (by positivity)
        have hb := hnonneg_ite (i₁ = i₂ ∧ i₂ = i₁) ((v i₁) ^ 2 * (v i₂) ^ 2) (by positivity)
        linarith
      · by_cases h14 : i₁ = i₄ ∧ i₂ = i₃
        · rcases h14 with ⟨rfl, rfl⟩
          have hprod : ∀ σ : Fin k → Bool,
              rademacherSign (σ i₁) * rademacherSign (σ i₂) *
                rademacherSign (σ i₂) * rademacherSign (σ i₁) = 1 := fun σ ↦ by
            calc rademacherSign (σ i₁) * rademacherSign (σ i₂) *
                  rademacherSign (σ i₂) * rademacherSign (σ i₁)
                = (rademacherSign (σ i₁)) ^ 2 * (rademacherSign (σ i₂)) ^ 2 := by ring
              _ = 1 := by rw [rademacherSign_sq, rademacherSign_sq, mul_one]
          simp_rw [hprod]
          rw [hcard]
          have hvv : v i₁ * v i₂ * v i₂ * v i₁ = (v i₁) ^ 2 * (v i₂) ^ 2 := by ring
          rw [hvv]
          simp only [true_and, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have ha := hnonneg_ite (i₁ = i₂ ∧ i₂ = i₁) ((v i₁) ^ 2 * (v i₂) ^ 2) (by positivity)
          have hb := hnonneg_ite (i₁ = i₂ ∧ i₂ = i₁) ((v i₁) ^ 2 * (v i₂) ^ 2) (by positivity)
          linarith
        · rw [sum_four_signs_zero_of_unpaired h12 h13 h14, zero_mul]
          refine mul_nonneg (by positivity) ?_
          have ha := hnonneg_ite (i₁ = i₂ ∧ i₃ = i₄) ((v i₁) ^ 2 * (v i₃) ^ 2) (by positivity)
          have hb := hnonneg_ite (i₁ = i₃ ∧ i₂ = i₄) ((v i₁) ^ 2 * (v i₂) ^ 2) (by positivity)
          have hc := hnonneg_ite (i₁ = i₄ ∧ i₂ = i₃) ((v i₁) ^ 2 * (v i₂) ^ 2) (by positivity)
          linarith
  have hsum_le :
      ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
        (∑ σ : Fin k → Bool,
          rademacherSign (σ i₁) * rademacherSign (σ i₂) *
            rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
        (v i₁ * v i₂ * v i₃ * v i₄) ≤
      (2 : ℝ) ^ k * (3 * (∑ j : Fin k, (v j) ^ 2) ^ 2) := by
    calc ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
          (∑ σ : Fin k → Bool,
            rademacherSign (σ i₁) * rademacherSign (σ i₂) *
              rademacherSign (σ i₃) * rademacherSign (σ i₄)) *
          (v i₁ * v i₂ * v i₃ * v i₄)
        ≤ ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
          (2 : ℝ) ^ k *
            ((if i₁ = i₂ ∧ i₃ = i₄ then (v i₁) ^ 2 * (v i₃) ^ 2 else 0) +
             (if i₁ = i₃ ∧ i₂ = i₄ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) +
             (if i₁ = i₄ ∧ i₂ = i₃ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0)) :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦ hterm i₁ i₂ i₃ i₄
      _ = (2 : ℝ) ^ k * (3 * (∑ j : Fin k, (v j) ^ 2) ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        have hs1 : ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
            (if i₁ = i₂ ∧ i₃ = i₄ then (v i₁) ^ 2 * (v i₃) ^ 2 else 0) =
            (∑ j : Fin k, (v j) ^ 2) ^ 2 := by
          have h1 : ∀ i₁ i₂ : Fin k,
              ∑ i₃ : Fin k, ∑ i₄ : Fin k,
                (if i₁ = i₂ ∧ i₃ = i₄ then (v i₁) ^ 2 * (v i₃) ^ 2 else 0) =
              if i₁ = i₂ then (v i₁) ^ 2 * ∑ i₃ : Fin k, (v i₃) ^ 2 else 0 := by
            intro i₁ i₂
            by_cases h12 : i₁ = i₂
            · simp [h12, Finset.mul_sum]
            · simp [h12]
          simp_rw [h1]
          simp [sq, Finset.sum_mul]
        have hs2 : ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
            (if i₁ = i₃ ∧ i₂ = i₄ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) =
            (∑ j : Fin k, (v j) ^ 2) ^ 2 := by
          have h1 : ∀ i₁ i₂ : Fin k,
              ∑ i₃ : Fin k, ∑ i₄ : Fin k,
                (if i₁ = i₃ ∧ i₂ = i₄ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) =
              (v i₁) ^ 2 * (v i₂) ^ 2 := by
            intro i₁ i₂
            simp [ite_and]
          simp_rw [h1]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum ..).symm
        have hs3 : ∑ i₁ : Fin k, ∑ i₂ : Fin k, ∑ i₃ : Fin k, ∑ i₄ : Fin k,
            (if i₁ = i₄ ∧ i₂ = i₃ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) =
            (∑ j : Fin k, (v j) ^ 2) ^ 2 := by
          have h1 : ∀ i₁ i₂ : Fin k,
              ∑ i₃ : Fin k, ∑ i₄ : Fin k,
                (if i₁ = i₄ ∧ i₂ = i₃ then (v i₁) ^ 2 * (v i₂) ^ 2 else 0) =
              (v i₁) ^ 2 * (v i₂) ^ 2 := by
            intro i₁ i₂
            simp [ite_and]
          simp_rw [h1]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum ..).symm
        rw [hs1, hs2, hs3]
        ring
  calc (1 / (2 : ℝ) ^ k) * _
      ≤ (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * (3 * (∑ j : Fin k, (v j) ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 3 * (∑ j : Fin k, (v j) ^ 2) ^ 2 := by
        have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hpow]

private lemma avg_exp_neg_two_abs_radInner_le {k : ℕ} {v : Fin k → ℝ}
    (hv : ∑ j : Fin k, (v j) ^ 2 = 1) :
    (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) ≤
      Real.exp (-(3 / 32 : ℝ)) := by
  let S : Finset (Fin k → Bool) := Finset.univ.filter fun σ ↦ (1 / 2 : ℝ) ≤ |radInner v σ|
  have hcard_nat : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard_univ : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
    rw [hcard_nat]
    push_cast
    rfl
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  -- Paley–Zygmund lower bound on `S.card / 2^k`
  have hS_lower : (3 / 16 : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ k := by
    have hsplit : ∑ σ : Fin k → Bool, (radInner v σ) ^ 2 =
        (∑ σ ∈ S, (radInner v σ) ^ 2) + (∑ σ ∈ Sᶜ, (radInner v σ) ^ 2) :=
      (Finset.sum_add_sum_compl S _).symm
    have hcompl_le : ∑ σ ∈ Sᶜ, (radInner v σ) ^ 2 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
      calc ∑ σ ∈ Sᶜ, (radInner v σ) ^ 2
          ≤ ∑ _σ ∈ Sᶜ, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun σ hσ ↦ ?_
            have hlt : |radInner v σ| < 1 / 2 := by
              simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hσ
              exact hσ
            have hsq : (radInner v σ) ^ 2 = |radInner v σ| ^ 2 := (sq_abs _).symm
            rw [hsq]
            nlinarith [abs_nonneg (radInner v σ)]
        _ = (Sᶜ.card : ℝ) * (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            have hle : Sᶜ.card ≤ 2 ^ k := (Finset.card_le_univ _).trans_eq hcard_nat
            exact_mod_cast hle
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ k := mul_comm _ _
    have hsum_sq : ∑ σ : Fin k → Bool, (radInner v σ) ^ 2 = (2 : ℝ) ^ k := by
      have h := avg_sq_radInner v
      rw [hv] at h
      field_simp [h2k_pos.ne'] at h
      linarith
    have hS_sq : (3 / 4 : ℝ) * (2 : ℝ) ^ k ≤ ∑ σ ∈ S, (radInner v σ) ^ 2 := by
      linarith
    have hcs : (∑ σ ∈ S, (radInner v σ) ^ 2) ^ 2 ≤
        (S.card : ℝ) * ∑ σ ∈ S, (radInner v σ) ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun σ ↦ (radInner v σ) ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      have hpow4 : ∀ σ, ((radInner v σ) ^ 2) ^ 2 = (radInner v σ) ^ 4 := fun σ ↦ by ring
      simp_rw [hpow4] at h
      exact h
    have hfour_sum : ∑ σ ∈ S, (radInner v σ) ^ 4 ≤ 3 * (2 : ℝ) ^ k := by
      have hle_univ : ∑ σ ∈ S, (radInner v σ) ^ 4 ≤ ∑ σ : Fin k → Bool, (radInner v σ) ^ 4 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      have h4 := avg_pow_four_radInner_le v
      rw [hv, one_pow, mul_one] at h4
      have hmul := mul_le_mul_of_nonneg_left h4 h2k_pos.le
      have hcancel : (2 : ℝ) ^ k * ((1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, (radInner v σ) ^ 4) =
          ∑ σ : Fin k → Bool, (radInner v σ) ^ 4 := by
        field_simp [h2k_pos.ne']
      rw [hcancel] at hmul
      linarith
    have hsq_chain : ((3 / 4 : ℝ) * (2 : ℝ) ^ k) ^ 2 ≤ (S.card : ℝ) * (3 * (2 : ℝ) ^ k) :=
      calc ((3 / 4 : ℝ) * (2 : ℝ) ^ k) ^ 2
          ≤ (∑ σ ∈ S, (radInner v σ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hS_sq 2
        _ ≤ (S.card : ℝ) * ∑ σ ∈ S, (radInner v σ) ^ 4 := hcs
        _ ≤ (S.card : ℝ) * (3 * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hfour_sum (Nat.cast_nonneg _)
    rw [le_div_iff₀ h2k_pos]
    have hdiv : (9 / 16 : ℝ) * (2 : ℝ) ^ k ≤ 3 * (S.card : ℝ) := by
      have hrewrite : ((3 / 4 : ℝ) * (2 : ℝ) ^ k) ^ 2 =
          ((9 / 16 : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ k := by ring
      have hrewrite2 : (S.card : ℝ) * (3 * (2 : ℝ) ^ k) =
          (3 * (S.card : ℝ)) * (2 : ℝ) ^ k := by ring
      rw [hrewrite, hrewrite2] at hsq_chain
      exact le_of_mul_le_mul_right hsq_chain h2k_pos
    linarith
  -- Pointwise bound on `exp (-2 * |radInner v σ|)`
  have hsum_split : ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) =
      (∑ σ ∈ S, Real.exp (-2 * |radInner v σ|)) +
        (∑ σ ∈ Sᶜ, Real.exp (-2 * |radInner v σ|)) :=
    (Finset.sum_add_sum_compl S _).symm
  have hS_part : ∑ σ ∈ S, Real.exp (-2 * |radInner v σ|) ≤ (S.card : ℝ) * Real.exp (-1) := by
    calc ∑ σ ∈ S, Real.exp (-2 * |radInner v σ|)
        ≤ ∑ _σ ∈ S, Real.exp (-1) := by
          refine Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr ?_
          have hge : (1 / 2 : ℝ) ≤ |radInner v σ| := (Finset.mem_filter.mp hσ).2
          linarith
      _ = (S.card : ℝ) * Real.exp (-1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSc_part : ∑ σ ∈ Sᶜ, Real.exp (-2 * |radInner v σ|) ≤ (Sᶜ.card : ℝ) := by
    calc ∑ σ ∈ Sᶜ, Real.exp (-2 * |radInner v σ|)
        ≤ ∑ _σ ∈ Sᶜ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_one_iff.mpr ?_
          linarith [abs_nonneg (radInner v σ)]
      _ = (Sᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_compl : (Sᶜ.card : ℝ) = (2 : ℝ) ^ k - (S.card : ℝ) := by
    have hadd : S.card + Sᶜ.card = Fintype.card (Fin k → Bool) := Finset.card_add_card_compl S
    have haddR : (S.card : ℝ) + (Sᶜ.card : ℝ) = (2 : ℝ) ^ k := by
      rw [← hcard_univ]
      exact_mod_cast hadd
    linarith
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two h2
  have hlin : (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) ≤
      1 - (3 / 32 : ℝ) := by
    have h1 : ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) ≤
        (2 : ℝ) ^ k - (S.card : ℝ) * (1 - Real.exp (-1)) := by
      linarith
    have h2 : (S.card : ℝ) * (1 / 2 : ℝ) ≤ (S.card : ℝ) * (1 - Real.exp (-1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h3 : ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) ≤
        (2 : ℝ) ^ k - (S.card : ℝ) / 2 := by
      linarith
    calc (1 / (2 : ℝ) ^ k) * ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|)
        ≤ (1 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k - (S.card : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 - ((S.card : ℝ) / (2 : ℝ) ^ k) / 2 := by
          field_simp [h2k_pos.ne']
      _ ≤ 1 - (3 / 16 : ℝ) / 2 := by linarith
      _ = 1 - 3 / 32 := by norm_num
  exact hlin.trans (by linarith [Real.add_one_le_exp (-(3 / 32 : ℝ))])

/-! ### 3. Product-Space Counting Bounds and Deterministic Net Extraction -/

private lemma bad_upper_card_le {N k : ℕ} {v : Fin k → ℝ} (hv : ∑ j : Fin k, (v j) ^ 2 = 1) :
    ((Finset.univ.filter fun A : Fin N → Fin k → Bool ↦
        4 * (N : ℝ) < ∑ i : Fin N, (radInner v (A i)) ^ 2).card : ℝ) ≤
      (Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 2) := by
  let S := Finset.univ.filter fun A : Fin N → Fin k → Bool ↦
    4 * (N : ℝ) < ∑ i : Fin N, (radInner v (A i)) ^ 2
  have hcard : (Fintype.card (Fin N → Fin k → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hmarkov : (S.card : ℝ) * Real.exp (N : ℝ) ≤
      ∑ A : Fin N → Fin k → Bool, Real.exp ((∑ i : Fin N, (radInner v (A i)) ^ 2) / 4) := by
    calc (S.card : ℝ) * Real.exp (N : ℝ)
        = ∑ _A ∈ S, Real.exp (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ S, Real.exp ((∑ i : Fin N, (radInner v (A i)) ^ 2) / 4) := by
          refine Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_
          have hgt : 4 * (N : ℝ) < ∑ i : Fin N, (radInner v (A i)) ^ 2 :=
            (Finset.mem_filter.mp hA).2
          linarith
      _ ≤ ∑ A : Fin N → Fin k → Bool,
            Real.exp ((∑ i : Fin N, (radInner v (A i)) ^ 2) / 4) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hprod : ∑ A : Fin N → Fin k → Bool,
        Real.exp ((∑ i : Fin N, (radInner v (A i)) ^ 2) / 4) =
      (∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4)) ^ N := by
    have hsplit : ∀ A : Fin N → Fin k → Bool,
        Real.exp ((∑ i : Fin N, (radInner v (A i)) ^ 2) / 4) =
          ∏ i : Fin N, Real.exp ((radInner v (A i)) ^ 2 / 4) := fun A ↦ by
      rw [Finset.sum_div, Real.exp_sum]
    simp_rw [hsplit]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (σ : Fin k → Bool) ↦
      Real.exp ((radInner v σ) ^ 2 / 4)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1row : ∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4) ≤
      (2 : ℝ) ^ k * Real.sqrt 2 := by
    have h := avg_exp_sq_radInner_le hv
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    have hcancel : (2 : ℝ) ^ k * ((1 / (2 : ℝ) ^ k) *
        ∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4)) =
        ∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4) := by
      field_simp [hpos.ne']
    rwa [hcancel] at hmul
  have hsqrt2 : Real.sqrt 2 ≤ Real.exp (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (Real.sqrt 2) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two, ← Real.exp_natCast_mul]
      norm_num
      exact h2
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (1 / 2 : ℝ)]
  have hbound : (S.card : ℝ) * Real.exp (N : ℝ) ≤
      ((2 : ℝ) ^ k) ^ N * Real.exp ((N : ℝ) / 2) := by
    calc (S.card : ℝ) * Real.exp (N : ℝ)
        ≤ (∑ σ : Fin k → Bool, Real.exp ((radInner v σ) ^ 2 / 4)) ^ N := by
          rwa [← hprod]
      _ ≤ ((2 : ℝ) ^ k * Real.sqrt 2) ^ N :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) h1row N
      _ = ((2 : ℝ) ^ k) ^ N * (Real.sqrt 2) ^ N := mul_pow _ _ _
      _ ≤ ((2 : ℝ) ^ k) ^ N * (Real.exp (1 / 2 : ℝ)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt2 N)
            (by positivity)
      _ = ((2 : ℝ) ^ k) ^ N * Real.exp ((N : ℝ) / 2) := by
          rw [← Real.exp_natCast_mul]
          congr 2
          ring
  rw [hcard]
  have hdiv := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(N : ℝ))).le
  calc (S.card : ℝ)
      = (S.card : ℝ) * Real.exp (N : ℝ) * Real.exp (-(N : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ ((2 : ℝ) ^ k) ^ N * Real.exp ((N : ℝ) / 2) * Real.exp (-(N : ℝ)) := hdiv
    _ = ((2 : ℝ) ^ k) ^ N * Real.exp (-(N : ℝ) / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma bad_lower_card_le {N k : ℕ} {v : Fin k → ℝ} (hv : ∑ j : Fin k, (v j) ^ 2 = 1) :
    ((Finset.univ.filter fun A : Fin N → Fin k → Bool ↦
        ∑ i : Fin N, |radInner v (A i)| < (1 / 40 : ℝ) * (N : ℝ)).card : ℝ) ≤
      (Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 25) := by
  let S := Finset.univ.filter fun A : Fin N → Fin k → Bool ↦
    ∑ i : Fin N, |radInner v (A i)| < (1 / 40 : ℝ) * (N : ℝ)
  have hcard : (Fintype.card (Fin N → Fin k → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hmarkov : (S.card : ℝ) * Real.exp (-(N : ℝ) / 20) ≤
      ∑ A : Fin N → Fin k → Bool, Real.exp (-2 * ∑ i : Fin N, |radInner v (A i)|) := by
    calc (S.card : ℝ) * Real.exp (-(N : ℝ) / 20)
        = ∑ _A ∈ S, Real.exp (-(N : ℝ) / 20) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ S, Real.exp (-2 * ∑ i : Fin N, |radInner v (A i)|) := by
          refine Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_
          have hlt : ∑ i : Fin N, |radInner v (A i)| < (1 / 40 : ℝ) * (N : ℝ) :=
            (Finset.mem_filter.mp hA).2
          linarith
      _ ≤ ∑ A : Fin N → Fin k → Bool,
            Real.exp (-2 * ∑ i : Fin N, |radInner v (A i)|) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hprod : ∑ A : Fin N → Fin k → Bool,
        Real.exp (-2 * ∑ i : Fin N, |radInner v (A i)|) =
      (∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|)) ^ N := by
    have hsplit : ∀ A : Fin N → Fin k → Bool,
        Real.exp (-2 * ∑ i : Fin N, |radInner v (A i)|) =
          ∏ i : Fin N, Real.exp (-2 * |radInner v (A i)|) := fun A ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hsplit]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (σ : Fin k → Bool) ↦
      Real.exp (-2 * |radInner v σ|)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1row : ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) ≤
      (2 : ℝ) ^ k * Real.exp (-(3 / 32 : ℝ)) := by
    have h := avg_exp_neg_two_abs_radInner_le hv
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    have hcancel : (2 : ℝ) ^ k * ((1 / (2 : ℝ) ^ k) *
        ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|)) =
        ∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|) := by
      field_simp [hpos.ne']
    rwa [hcancel] at hmul
  have hbound : (S.card : ℝ) * Real.exp (-(N : ℝ) / 20) ≤
      ((2 : ℝ) ^ k) ^ N * Real.exp (-(3 / 32 : ℝ) * (N : ℝ)) := by
    calc (S.card : ℝ) * Real.exp (-(N : ℝ) / 20)
        ≤ (∑ σ : Fin k → Bool, Real.exp (-2 * |radInner v σ|)) ^ N := by
          rwa [← hprod]
      _ ≤ ((2 : ℝ) ^ k * Real.exp (-(3 / 32 : ℝ))) ^ N :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) h1row N
      _ = ((2 : ℝ) ^ k) ^ N * (Real.exp (-(3 / 32 : ℝ))) ^ N := mul_pow _ _ _
      _ = ((2 : ℝ) ^ k) ^ N * Real.exp (-(3 / 32 : ℝ) * (N : ℝ)) := by
          rw [← Real.exp_natCast_mul]
          congr 2
          ring
  rw [hcard]
  have hdiv := mul_le_mul_of_nonneg_right hbound (Real.exp_pos ((N : ℝ) / 20)).le
  calc (S.card : ℝ)
      = (S.card : ℝ) * Real.exp (-(N : ℝ) / 20) * Real.exp ((N : ℝ) / 20) := by
        rw [mul_assoc, ← Real.exp_add]
        have h0 : -(N : ℝ) / 20 + (N : ℝ) / 20 = 0 := by ring
        rw [h0, Real.exp_zero, mul_one]
    _ ≤ ((2 : ℝ) ^ k) ^ N * Real.exp (-(3 / 32 : ℝ) * (N : ℝ)) * Real.exp ((N : ℝ) / 20) := hdiv
    _ = ((2 : ℝ) ^ k) ^ N * Real.exp (-(7 / 160 : ℝ) * (N : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ ((2 : ℝ) ^ k) ^ N * Real.exp (-(N : ℝ) / 25) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith

private lemma opNorm_le_double_of_half_net {k N : ℕ}
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (net : Finset (EuclideanSpace ℝ (Fin k)))
    (hcov : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ∃ v ∈ net, ‖u - v‖ ≤ 1 / 2)
    {B : ℝ} (hB : 0 ≤ B) (hnet : ∀ v ∈ net, ‖T v‖ ≤ B) :
    ‖T‖ ≤ 2 * B := by
  have hle : ‖T‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ := by
    refine T.opNorm_le_bound (by linarith [norm_nonneg T]) fun a ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let u : EuclideanSpace ℝ (Fin k) := ‖a‖⁻¹ • a
      have hu1 : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
      obtain ⟨v, hv, huv⟩ := hcov u hu1
      have hTu : ‖T u‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ := by
        have hdecomp : T u = T v + T (u - v) := by
          rw [← map_add, add_sub_cancel]
        calc ‖T u‖ ≤ ‖T v‖ + ‖T (u - v)‖ := hdecomp ▸ norm_add_le _ _
          _ ≤ B + ‖T‖ * ‖u - v‖ := add_le_add (hnet v hv) (T.le_opNorm (u - v))
          _ ≤ B + ‖T‖ * (1 / 2 : ℝ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left huv (norm_nonneg T))
          _ = B + (1 / 2 : ℝ) * ‖T‖ := by ring
      have ha_eq : a = ‖a‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ ha_pos.ne']
      calc ‖T a‖ = ‖T (‖a‖ • u)‖ := by rw [← ha_eq]
        _ = ‖a‖ * ‖T u‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
        _ ≤ ‖a‖ * (B + (1 / 2 : ℝ) * ‖T‖) := mul_le_mul_of_nonneg_left hTu ha_pos.le
        _ = (B + (1 / 2 : ℝ) * ‖T‖) * ‖a‖ := mul_comm _ _
  linarith

/-- **Rademacher section theorem for $\ell_1^N / \ell_\infty^N$ widths**: for every $1 \le k$ and
$1000 k \le N$, there exists a $\pm 1$ matrix
$A : \mathrm{Fin}\,N \to \mathrm{Fin}\,k \to \mathbb{R}$ such that for every $a \in \mathbb{R}^k$,
1. $\max_i |(A a)_i| \le \sqrt{k} \|a\|_2$, and
2. $\frac{1}{80} N \|a\|_2 \le \sum_i |(A a)_i|$. -/
theorem exists_rademacher_section_l1_linfty {N k : ℕ} (hk1 : 1 ≤ k) (hkN : 1000 * k ≤ N) :
    ∃ A : Fin N → Fin k → ℝ,
      ∀ a : EuclideanSpace ℝ (Fin k),
        (∀ i : Fin N, |∑ j : Fin k, A i j * a j| ≤ Real.sqrt k * ‖a‖) ∧
        (1 / 80 : ℝ) * (N : ℝ) * ‖a‖ ≤ ∑ i : Fin N, |∑ j : Fin k, A i j * a j| := by
  let η₁ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let η₂ : ℝ≥0 := ⟨1 / 320, by norm_num⟩
  have hη₁ : η₁ ≠ 0 := by
    intro h
    have hval : (1 / 2 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at hval
  have hη₂ : η₂ ≠ 0 := by
    intro h
    have hval : (1 / 320 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at hval
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin k)) hη₁
  obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin k)) hη₂
  rw [finrank_euclideanSpace_fin] at hN₁_card hN₂_card
  have hN₁_card' : (N₁.card : ℝ) ≤ (5 : ℝ) ^ k := by
    have heq : (1 + 2 / (η₁ : ℝ)) = 5 := by change 1 + 2 / (1 / 2 : ℝ) = 5; norm_num
    rwa [heq] at hN₁_card
  have hN₂_card' : (N₂.card : ℝ) ≤ (641 : ℝ) ^ k := by
    have heq : (1 + 2 / (η₂ : ℝ)) = 641 := by
      change 1 + 2 / (1 / 320 : ℝ) = 641
      norm_num
    rwa [heq] at hN₂_card
  let bad1 : EuclideanSpace ℝ (Fin k) → Finset (Fin N → Fin k → Bool) := fun v ↦
    Finset.univ.filter fun A ↦ 4 * (N : ℝ) < ∑ i : Fin N, (radInner v.ofLp (A i)) ^ 2
  let bad2 : EuclideanSpace ℝ (Fin k) → Finset (Fin N → Fin k → Bool) := fun v ↦
    Finset.univ.filter fun A ↦ ∑ i : Fin N, |radInner v.ofLp (A i)| < (1 / 40 : ℝ) * (N : ℝ)
  let badAll : Finset (Fin N → Fin k → Bool) := N₁.biUnion bad1 ∪ N₂.biUnion bad2
  have hv_sq : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → ∑ j : Fin k, (v.ofLp j) ^ 2 = 1 := by
    intro v hv
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at h
    exact h.symm
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Fin k → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin N → Fin k → Bool)
  -- Union bound: `badAll.card < Fintype.card (Fin N → Fin k → Bool)`
  have hbad_lt : (badAll.card : ℝ) < (Fintype.card (Fin N → Fin k → Bool) : ℝ) := by
    have h1 : (badAll.card : ℝ) ≤
        ((N₁.biUnion bad1).card : ℝ) + ((N₂.biUnion bad2).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ((N₁.biUnion bad1).card : ℝ) ≤ ∑ v ∈ N₁, ((bad1 v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ((N₂.biUnion bad2).card : ℝ) ≤ ∑ v ∈ N₂, ((bad2 v).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 : ∑ v ∈ N₁, ((bad1 v).card : ℝ) ≤
        (5 : ℝ) ^ k * ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 2)) := by
      calc ∑ v ∈ N₁, ((bad1 v).card : ℝ)
          ≤ ∑ _v ∈ N₁, (Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 2) :=
            Finset.sum_le_sum fun v hv ↦
              bad_upper_card_le (hv_sq v (mem_sphere_zero_iff_norm.mp (hN₁_sub hv)))
        _ = (N₁.card : ℝ) *
              ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 : ℝ) ^ k *
              ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hN₁_card' (by positivity)
    have hsum2 : ∑ v ∈ N₂, ((bad2 v).card : ℝ) ≤
        (641 : ℝ) ^ k * ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 25)) := by
      calc ∑ v ∈ N₂, ((bad2 v).card : ℝ)
          ≤ ∑ _v ∈ N₂, (Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 25) :=
            Finset.sum_le_sum fun v hv ↦
              bad_lower_card_le (hv_sq v (mem_sphere_zero_iff_norm.mp (hN₂_sub hv)))
        _ = (N₂.card : ℝ) *
              ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 25)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (641 : ℝ) ^ k *
              ((Fintype.card (Fin N → Fin k → Bool) : ℝ) * Real.exp (-(N : ℝ) / 25)) :=
            mul_le_mul_of_nonneg_right hN₂_card' (by positivity)
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h5_le : (5 : ℝ) ≤ Real.exp 2 := by
      have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hexp_half 4
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have h641_le : (641 : ℝ) ≤ Real.exp 8 := by
      have hpow : (3 / 2 : ℝ) ^ 16 ≤ (Real.exp (1 / 2 : ℝ)) ^ 16 :=
        pow_le_pow_left₀ (by norm_num) hexp_half 16
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkNR : 1000 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 4 := by
      have h4 : (4 : ℝ) < Real.exp 2 := by linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h4
    have hterm1 : (5 : ℝ) ^ k * Real.exp (-(N : ℝ) / 2) < 1 / 4 := by
      calc (5 : ℝ) ^ k * Real.exp (-(N : ℝ) / 2)
          ≤ (Real.exp 2) ^ k * Real.exp (-(N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5_le k) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * 2 + -(N : ℝ) / 2) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
        _ ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 / 4 := hexp_neg2
    have hterm2 : (641 : ℝ) ^ k * Real.exp (-(N : ℝ) / 25) < 1 / 4 := by
      calc (641 : ℝ) ^ k * Real.exp (-(N : ℝ) / 25)
          ≤ (Real.exp 8) ^ k * Real.exp (-(N : ℝ) / 25) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h641_le k)
              (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * 8 + -(N : ℝ) / 25) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
        _ ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 / 4 := hexp_neg2
    have hcomb : (badAll.card : ℝ) ≤
        (Fintype.card (Fin N → Fin k → Bool) : ℝ) *
          ((5 : ℝ) ^ k * Real.exp (-(N : ℝ) / 2) + (641 : ℝ) ^ k * Real.exp (-(N : ℝ) / 25)) := by
      linarith
    have hlt_half : (5 : ℝ) ^ k * Real.exp (-(N : ℝ) / 2) +
        (641 : ℝ) ^ k * Real.exp (-(N : ℝ) / 25) < 1 := by linarith
    calc (badAll.card : ℝ)
        ≤ (Fintype.card (Fin N → Fin k → Bool) : ℝ) *
            ((5 : ℝ) ^ k * Real.exp (-(N : ℝ) / 2) +
              (641 : ℝ) ^ k * Real.exp (-(N : ℝ) / 25)) := hcomb
      _ < (Fintype.card (Fin N → Fin k → Bool) : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hlt_half hcard_pos
      _ = (Fintype.card (Fin N → Fin k → Bool) : ℝ) := mul_one _
  have hbad_lt_nat : badAll.card < (Finset.univ : Finset (Fin N → Fin k → Bool)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hbad_lt
  obtain ⟨A, -, hA_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  have hA1 : ∀ v ∈ N₁, ∑ i : Fin N, (radInner v.ofLp (A i)) ^ 2 ≤ 4 * (N : ℝ) := by
    intro v hv
    by_contra hlt
    push Not at hlt
    apply hA_good
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv,
      Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlt⟩⟩)
  have hA2 : ∀ v ∈ N₂, (1 / 40 : ℝ) * (N : ℝ) ≤ ∑ i : Fin N, |radInner v.ofLp (A i)| := by
    intro v hv
    by_contra hlt
    push Not at hlt
    apply hA_good
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv,
      Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlt⟩⟩)
  let M : Fin N → Fin k → ℝ := fun i j ↦ rademacherSign (A i j)
  let Tlin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun a ↦ WithLp.toLp 2 (fun i : Fin N ↦ ∑ j : Fin k, M i j * a j)
      map_add' := fun a b ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Tlin.toContinuousLinearMap
  have hT_apply : ∀ (a : EuclideanSpace ℝ (Fin k)) (i : Fin N),
      T a i = ∑ j : Fin k, M i j * a j := fun _ _ ↦ rfl
  have hT_rad : ∀ (a : EuclideanSpace ℝ (Fin k)) (i : Fin N),
      T a i = radInner a.ofLp (A i) := fun _ _ ↦ rfl
  -- Bound `‖T‖ ≤ 4 * √N` via the `1/2`-net `N₁`
  have hT_opNorm : ‖T‖ ≤ 4 * Real.sqrt N := by
    have hcov1 : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ∃ v ∈ N₁, ‖u - v‖ ≤ 1 / 2 := by
      intro u hu
      have hmem := isCover_iff_subset_iUnion_closedBall.mp hN₁_cov
        (mem_sphere_zero_iff_norm.mpr hu)
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hmem
      obtain ⟨v, hv, huv⟩ := hmem
      exact ⟨v, hv, huv⟩
    have hnet1 : ∀ v ∈ N₁, ‖T v‖ ≤ 2 * Real.sqrt N := by
      intro v hv
      have hsq : ‖T v‖ ^ 2 ≤ (2 * Real.sqrt N) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        have h4 : (2 : ℝ) ^ 2 * (N : ℝ) = 4 * (N : ℝ) := by ring
        rw [h4]
        simpa [hT_rad] using hA1 v hv
      nlinarith [norm_nonneg (T v), Real.sqrt_nonneg N]
    have h2 := opNorm_le_double_of_half_net T N₁ hcov1 (by positivity) hnet1
    linarith
  -- Consequent `ℓ_1` upper bound: `∑ i, |T a i| ≤ 4 * N * ‖a‖`
  have hl1_upper : ∀ a : EuclideanSpace ℝ (Fin k),
      ∑ i : Fin N, |T a i| ≤ 4 * (N : ℝ) * ‖a‖ := by
    intro a
    have hcs : (∑ i : Fin N, |T a i|) ^ 2 ≤ (N : ℝ) * ‖T a‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
        (fun i : Fin N ↦ |T a i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      rw [EuclideanSpace.real_norm_sq_eq]
      exact h
    have hnorm : ‖T a‖ ≤ 4 * Real.sqrt N * ‖a‖ :=
      (T.le_opNorm a).trans (mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg a))
    have hsq : (∑ i : Fin N, |T a i|) ^ 2 ≤ (4 * (N : ℝ) * ‖a‖) ^ 2 := by
      calc (∑ i : Fin N, |T a i|) ^ 2
          ≤ (N : ℝ) * ‖T a‖ ^ 2 := hcs
        _ ≤ (N : ℝ) * (4 * Real.sqrt N * ‖a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
              (Nat.cast_nonneg N)
        _ = (4 * (N : ℝ) * ‖a‖) ^ 2 := by
            have hsqN : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
            calc (N : ℝ) * (4 * Real.sqrt N * ‖a‖) ^ 2
                = 16 * (N : ℝ) * (Real.sqrt N) ^ 2 * ‖a‖ ^ 2 := by ring
              _ = 16 * (N : ℝ) * (N : ℝ) * ‖a‖ ^ 2 := by rw [hsqN]
              _ = (4 * (N : ℝ) * ‖a‖) ^ 2 := by ring
    have hlhs_nn : 0 ≤ ∑ i : Fin N, |T a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrhs_nn : 0 ≤ 4 * (N : ℝ) * ‖a‖ := by positivity
    nlinarith
  -- Extract the matrix `M` and prove both bounds for all `a`
  refine ⟨M, fun a ↦ ⟨?_, ?_⟩⟩
  · -- Row-wise `ℓ_∞` bound by Cauchy–Schwarz
    intro i
    have hcs : (∑ j : Fin k, |M i j * a j|) ^ 2 ≤ (k : ℝ) * ‖a‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin k ↦ |M i j|) (fun j : Fin k ↦ |a j|)
      have hlhs : ∀ j : Fin k, |M i j| * |a j| = |M i j * a j| := fun j ↦ (abs_mul _ _).symm
      have hm1 : ∀ j : Fin k, |M i j| ^ 2 = 1 := fun j ↦ by
        simp [M, abs_rademacherSign]
      simp_rw [hlhs, hm1, sq_abs] at h
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← EuclideanSpace.real_norm_sq_eq] at h
      exact h
    have htri : |∑ j : Fin k, M i j * a j| ≤ ∑ j : Fin k, |M i j * a j| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsq : |∑ j : Fin k, M i j * a j| ^ 2 ≤ (Real.sqrt k * ‖a‖) ^ 2 := by
      calc |∑ j : Fin k, M i j * a j| ^ 2
          ≤ (∑ j : Fin k, |M i j * a j|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) htri 2
        _ ≤ (k : ℝ) * ‖a‖ ^ 2 := hcs
        _ = (Real.sqrt k * ‖a‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hprod_nn : 0 ≤ Real.sqrt k * ‖a‖ := mul_nonneg (Real.sqrt_nonneg k) (norm_nonneg a)
    nlinarith [abs_nonneg (∑ j : Fin k, M i j * a j)]
  · -- `ℓ_1` lower bound via the `(1 / 320)`-net `N₂`
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let u : EuclideanSpace ℝ (Fin k) := ‖a‖⁻¹ • a
      have hu1 : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
      have hmem := isCover_iff_subset_iUnion_closedBall.mp hN₂_cov
        (mem_sphere_zero_iff_norm.mpr hu1)
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hmem
      obtain ⟨v, hv, huv⟩ := hmem
      have huv' : ‖u - v‖ ≤ 1 / 320 := huv
      have hsub : ∑ i : Fin N, |T v i| ≤
          (∑ i : Fin N, |T u i|) + ∑ i : Fin N, |T (u - v) i| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdecomp : T v i = T u i - T (u - v) i := by
          have : T (u - v) = T u - T v := map_sub T u v
          have h1 : T (u - v) i = T u i - T v i := by rw [this]; rfl
          linarith
        rw [hdecomp]
        exact abs_sub _ _
      have hv_low : (1 / 40 : ℝ) * (N : ℝ) ≤ ∑ i : Fin N, |T v i| := by
        simpa [hT_rad] using hA2 v hv
      have huv_up : ∑ i : Fin N, |T (u - v) i| ≤ (1 / 80 : ℝ) * (N : ℝ) := by
        calc ∑ i : Fin N, |T (u - v) i|
            ≤ 4 * (N : ℝ) * ‖u - v‖ := hl1_upper (u - v)
          _ ≤ 4 * (N : ℝ) * (1 / 320 : ℝ) :=
              mul_le_mul_of_nonneg_left huv' (by positivity)
          _ = (1 / 80 : ℝ) * (N : ℝ) := by ring
      have hu_low : (1 / 80 : ℝ) * (N : ℝ) ≤ ∑ i : Fin N, |T u i| := by linarith
      have hscale : ∑ i : Fin N, |T u i| = ‖a‖⁻¹ * ∑ i : Fin N, |∑ j : Fin k, M i j * a j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : T u i = ‖a‖⁻¹ * ∑ j : Fin k, M i j * a j := by
          rw [hT_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [u, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
      rw [hscale] at hu_low
      have hmul := mul_le_mul_of_nonneg_right hu_low ha_pos.le
      calc (1 / 80 : ℝ) * (N : ℝ) * ‖a‖
          ≤ ‖a‖⁻¹ * (∑ i : Fin N, |∑ j : Fin k, M i j * a j|) * ‖a‖ := hmul
        _ = ∑ i : Fin N, |∑ j : Fin k, M i j * a j| := by
            rw [mul_right_comm, inv_mul_cancel₀ ha_pos.ne', one_mul]

/-- **Sparse Rademacher restricted bi-Lipschitz matrix**: for integers `1 ≤ m`, `1 ≤ s ≤ N`
satisfying `(N.choose s : ℝ) * 641 ^ s * exp (-(m : ℝ) / 25) < 1 / 2`, there exists a `±1`
matrix `A : Fin m → Fin N → ℝ` such that for every subset `T : Finset (Fin N)` of cardinality
`s` and every vector `z : Fin N → ℝ` supported on `T`,
`(1 / 80) * √m * √(∑ i, (z i)^2) ≤ √(∑ j, (∑ i, A j i * z i)^2) ≤ 4 * √m * √(∑ i, (z i)^2)`. -/
theorem exists_rademacher_sparse_embedding {N m s : ℕ} (hm : 1 ≤ m)
    (hcond : (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25) < 1 / 2) :
    ∃ A : Fin m → Fin N → ℝ,
      ∀ (T : Finset (Fin N)), T.card = s →
        ∀ z : Fin N → ℝ, (∀ i, i ∉ T → z i = 0) →
          (1 / 80 : ℝ) * Real.sqrt m * Real.sqrt (∑ i : Fin N, (z i) ^ 2) ≤
            Real.sqrt (∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ∧
          Real.sqrt (∑ j : Fin m, (∑ i : Fin N, A j i * z i) ^ 2) ≤
            4 * Real.sqrt m * Real.sqrt (∑ i : Fin N, (z i) ^ 2) := by
  let η₁ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let η₂ : ℝ≥0 := ⟨1 / 320, by norm_num⟩
  have hη₁ : η₁ ≠ 0 := by
    intro h
    have hval : (1 / 2 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at hval
  have hη₂ : η₂ ≠ 0 := by
    intro h
    have hval : (1 / 320 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at hval
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin s)) hη₁
  obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin s)) hη₂
  rw [finrank_euclideanSpace_fin] at hN₁_card hN₂_card
  have hN₁_card' : (N₁.card : ℝ) ≤ (5 : ℝ) ^ s := by
    have heq : (1 + 2 / (η₁ : ℝ)) = 5 := by change 1 + 2 / (1 / 2 : ℝ) = 5; norm_num
    rwa [heq] at hN₁_card
  have hN₂_card' : (N₂.card : ℝ) ≤ (641 : ℝ) ^ s := by
    have heq : (1 + 2 / (η₂ : ℝ)) = 641 := by change 1 + 2 / (1 / 320 : ℝ) = 641; norm_num
    rwa [heq] at hN₂_card
  let emb (T : Finset (Fin N)) (hT : T.card = s) (v : EuclideanSpace ℝ (Fin s)) : Fin N → ℝ :=
    fun i ↦ if hi : i ∈ T then v ((T.orderIsoOfFin hT).symm ⟨i, hi⟩) else 0
  have hemb_sq : ∀ (T : Finset (Fin N)) (hT : T.card = s) (v : EuclideanSpace ℝ (Fin s)),
      ∑ i : Fin N, (emb T hT v i) ^ 2 = ‖v‖ ^ 2 := by
    intro T hT v
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [emb, hi])]
    rw [← Finset.sum_coe_sort T (fun i ↦ (emb T hT v i) ^ 2)]
    refine Fintype.sum_equiv (T.orderIsoOfFin hT).toEquiv.symm _ _ fun x ↦ ?_
    simp [emb, x.property]
  have hemb_rad : ∀ (T : Finset (Fin N)) (hT : T.card = s) (v : EuclideanSpace ℝ (Fin s))
      (σ : Fin N → Bool),
      radInner (emb T hT v) σ =
        ∑ r : Fin s, rademacherSign (σ (T.orderIsoOfFin hT r).val) * v r := by
    intro T hT v σ
    dsimp only [radInner]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [emb, hi]),
      ← Finset.sum_coe_sort T (fun i ↦ rademacherSign (σ i) * emb T hT v i)]
    refine Fintype.sum_equiv (T.orderIsoOfFin hT).toEquiv.symm _ _ fun x ↦ ?_
    simp [emb, x.property]
  let P := (Finset.univ : Finset (Fin N)).powersetCard s
  let bad1 : {T : Finset (Fin N) // T.card = s} → Finset (Fin m → Fin N → Bool) := fun T ↦
    N₁.biUnion fun v ↦ Finset.univ.filter fun A ↦
      4 * (m : ℝ) < ∑ j : Fin m, (radInner (emb T.val T.property v) (A j)) ^ 2
  let bad2 : {T : Finset (Fin N) // T.card = s} → Finset (Fin m → Fin N → Bool) := fun T ↦
    N₂.biUnion fun v ↦ Finset.univ.filter fun A ↦
      ∑ j : Fin m, |radInner (emb T.val T.property v) (A j)| < (1 / 40 : ℝ) * (m : ℝ)
  let badAll : Finset (Fin m → Fin N → Bool) :=
    P.attach.biUnion (fun T ↦ bad1 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩) ∪
      P.attach.biUnion (fun T ↦ bad2 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩)
  have hP_card : (P.attach.card : ℝ) = (N.choose s : ℝ) := by
    simp [P, Finset.card_attach, Finset.card_powersetCard, Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → Fin N → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → Fin N → Bool)
  have hbad1_each : ∀ (T : {T : Finset (Fin N) // T.card = s}),
      ((bad1 T).card : ℝ) ≤ (5 : ℝ) ^ s *
        ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2)) := by
    intro T
    have hbi_nat : (bad1 T).card ≤ ∑ v ∈ N₁,
        (Finset.univ.filter fun A : Fin m → Fin N → Bool ↦
          4 * (m : ℝ) < ∑ j : Fin m, (radInner (emb T.val T.property v) (A j)) ^ 2).card :=
      Finset.card_biUnion_le
    have hbi : ((bad1 T).card : ℝ) ≤ ∑ v ∈ N₁,
        ((Finset.univ.filter fun A : Fin m → Fin N → Bool ↦
          4 * (m : ℝ) < ∑ j : Fin m, (radInner (emb T.val T.property v) (A j)) ^ 2).card : ℝ) := by
      exact_mod_cast hbi_nat
    refine hbi.trans ?_
    calc ∑ v ∈ N₁,
          ((Finset.univ.filter fun A : Fin m → Fin N → Bool ↦
            4 * (m : ℝ) < ∑ j : Fin m, (radInner (emb T.val T.property v) (A j)) ^ 2).card : ℝ)
        ≤ ∑ _v ∈ N₁,
            (Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2) := by
          refine Finset.sum_le_sum fun v hv ↦ bad_upper_card_le ?_
          rw [hemb_sq T.val T.property v, mem_sphere_zero_iff_norm.mp (hN₁_sub hv), one_pow]
      _ = (N₁.card : ℝ) *
            ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 : ℝ) ^ s *
            ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hN₁_card' (by positivity)
  have hbad2_each : ∀ (T : {T : Finset (Fin N) // T.card = s}),
      ((bad2 T).card : ℝ) ≤ (641 : ℝ) ^ s *
        ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25)) := by
    intro T
    have hbi : ((bad2 T).card : ℝ) ≤ ∑ v ∈ N₂,
        ((Finset.univ.filter fun A : Fin m → Fin N → Bool ↦
          ∑ j : Fin m, |radInner (emb T.val T.property v) (A j)| < (1 / 40 : ℝ) * (m : ℝ)).card : ℝ)
            := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ?_
    calc ∑ v ∈ N₂,
          ((Finset.univ.filter fun A : Fin m → Fin N → Bool ↦
            ∑ j : Fin m, |radInner (emb T.val T.property v)
              (A j)| < (1 / 40 : ℝ) * (m : ℝ)).card : ℝ)
        ≤ ∑ _v ∈ N₂,
            (Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25) := by
          refine Finset.sum_le_sum fun v hv ↦ bad_lower_card_le ?_
          rw [hemb_sq T.val T.property v, mem_sphere_zero_iff_norm.mp (hN₂_sub hv), one_pow]
      _ = (N₂.card : ℝ) *
            ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (641 : ℝ) ^ s *
            ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25)) :=
          mul_le_mul_of_nonneg_right hN₂_card' (by positivity)
  have hbad_lt : (badAll.card : ℝ) < (Fintype.card (Fin m → Fin N → Bool) : ℝ) := by
    have h1 : (badAll.card : ℝ) ≤
        ((P.attach.biUnion fun T ↦ bad1 ⟨T.val,
          (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) +
        ((P.attach.biUnion fun T ↦ bad2 ⟨T.val,
          (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ((P.attach.biUnion fun T ↦ bad1 ⟨T.val,
      (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) ≤
        ∑ T ∈ P.attach, ((bad1 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ((P.attach.biUnion fun T ↦ bad2 ⟨T.val,
      (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) ≤
        ∑ T ∈ P.attach, ((bad2 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 : ∑ T ∈ P.attach, ((bad1 ⟨T.val,
      (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) ≤
        (N.choose s : ℝ) * ((5 : ℝ) ^ s *
          ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2))) := by
      calc ∑ T ∈ P.attach, ((bad1 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ)
          ≤ ∑ _T ∈ P.attach, (5 : ℝ) ^ s *
              ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2)) :=
            Finset.sum_le_sum fun T _ ↦ hbad1_each _
        _ = (N.choose s : ℝ) * ((5 : ℝ) ^ s *
              ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    have hsum2 : ∑ T ∈ P.attach, ((bad2 ⟨T.val,
      (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ) ≤
        (N.choose s : ℝ) * ((641 : ℝ) ^ s *
          ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25))) := by
      calc ∑ T ∈ P.attach, ((bad2 ⟨T.val, (Finset.mem_powersetCard.mp T.property).2⟩).card : ℝ)
          ≤ ∑ _T ∈ P.attach, (641 : ℝ) ^ s *
              ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25)) :=
            Finset.sum_le_sum fun T _ ↦ hbad2_each _
        _ = (N.choose s : ℝ) * ((641 : ℝ) ^ s *
              ((Fintype.card (Fin m → Fin N → Bool) : ℝ) * Real.exp (-(m : ℝ) / 25))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    have hterm1_le : (N.choose s : ℝ) * (5 : ℝ) ^ s * Real.exp (-(m : ℝ) / 2) ≤
        (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25) := by
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) s) (Nat.cast_nonneg _)
    have hcomb : (badAll.card : ℝ) ≤ (Fintype.card (Fin m → Fin N → Bool) : ℝ) *
        ((N.choose s : ℝ) * (5 : ℝ) ^ s * Real.exp (-(m : ℝ) / 2) +
          (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25)) := by
      linarith
    have hlt1 : (N.choose s : ℝ) * (5 : ℝ) ^ s * Real.exp (-(m : ℝ) / 2) +
        (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25) < 1 := by
      linarith
    calc (badAll.card : ℝ)
        ≤ (Fintype.card (Fin m → Fin N → Bool) : ℝ) *
            ((N.choose s : ℝ) * (5 : ℝ) ^ s * Real.exp (-(m : ℝ) / 2) +
              (N.choose s : ℝ) * (641 : ℝ) ^ s * Real.exp (-(m : ℝ) / 25)) := hcomb
      _ < (Fintype.card (Fin m → Fin N → Bool) : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hlt1 hcard_pos
      _ = (Fintype.card (Fin m → Fin N → Bool) : ℝ) := mul_one _
  have hbad_lt_nat : badAll.card < (Finset.univ : Finset (Fin m → Fin N → Bool)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hbad_lt
  obtain ⟨A, -, hA_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  let M : Fin m → Fin N → ℝ := fun j i ↦ rademacherSign (A j i)
  refine ⟨M, fun T hT z hz ↦ ?_⟩
  have hTP : T ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
  have hA1 : ∀ v ∈ N₁, ∑ j : Fin m, (radInner (emb T hT v) (A j)) ^ 2 ≤ 4 * (m : ℝ) := by
    intro v hv
    by_contra hlt
    push Not at hlt
    apply hA_good
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨T, hTP⟩, Finset.mem_attach _ _, ?_⟩)
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlt⟩⟩
  have hA2 : ∀ v ∈ N₂,
      (1 / 40 : ℝ) * (m : ℝ) ≤ ∑ j : Fin m, |radInner (emb T hT v) (A j)| := by
    intro v hv
    by_contra hlt
    push Not at hlt
    apply hA_good
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨T, hTP⟩, Finset.mem_attach _ _, ?_⟩)
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlt⟩⟩
  let eT := T.orderIsoOfFin hT
  let Llin : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun a ↦ WithLp.toLp 2 (fun j : Fin m ↦ ∑ r : Fin s, M j (eT r).val * a r)
      map_add' := fun a b ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext j; simp [Finset.mul_sum, mul_left_comm] }
  let L : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin m) := Llin.toContinuousLinearMap
  have hL_rad : ∀ (v : EuclideanSpace ℝ (Fin s)) (j : Fin m),
      L v j = radInner (emb T hT v) (A j) := fun v j ↦ (hemb_rad T hT v (A j)).symm
  have hL_opNorm : ‖L‖ ≤ 4 * Real.sqrt m := by
    have hcov1 : ∀ u : EuclideanSpace ℝ (Fin s), ‖u‖ = 1 → ∃ v ∈ N₁, ‖u - v‖ ≤ 1 / 2 := by
      intro u hu
      have hmem := isCover_iff_subset_iUnion_closedBall.mp hN₁_cov
        (mem_sphere_zero_iff_norm.mpr hu)
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hmem
      obtain ⟨v, hv, huv⟩ := hmem
      exact ⟨v, hv, huv⟩
    have hnet1 : ∀ v ∈ N₁, ‖L v‖ ≤ 2 * Real.sqrt m := by
      intro v hv
      have hsq : ‖L v‖ ^ 2 ≤ (2 * Real.sqrt m) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        have h4 : (2 : ℝ) ^ 2 * (m : ℝ) = 4 * (m : ℝ) := by ring
        rw [h4]
        simpa [hL_rad] using hA1 v hv
      nlinarith [norm_nonneg (L v), Real.sqrt_nonneg m]
    have h2 := opNorm_le_double_of_half_net L N₁ hcov1 (by positivity) hnet1
    linarith
  have hl1_upper : ∀ a : EuclideanSpace ℝ (Fin s),
      ∑ j : Fin m, |L a j| ≤ 4 * (m : ℝ) * ‖a‖ := by
    intro a
    have hcs : (∑ j : Fin m, |L a j|) ^ 2 ≤ (m : ℝ) * ‖L a‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun j : Fin m ↦ |L a j|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      rwa [EuclideanSpace.real_norm_sq_eq]
    have hnorm : ‖L a‖ ≤ 4 * Real.sqrt m * ‖a‖ :=
      (L.le_opNorm a).trans (mul_le_mul_of_nonneg_right hL_opNorm (norm_nonneg a))
    have hsq : (∑ j : Fin m, |L a j|) ^ 2 ≤ (4 * (m : ℝ) * ‖a‖) ^ 2 := by
      calc (∑ j : Fin m, |L a j|) ^ 2
          ≤ (m : ℝ) * ‖L a‖ ^ 2 := hcs
        _ ≤ (m : ℝ) * (4 * Real.sqrt m * ‖a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (Nat.cast_nonneg m)
        _ = (4 * (m : ℝ) * ‖a‖) ^ 2 := by
            have hsqm : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
            calc (m : ℝ) * (4 * Real.sqrt m * ‖a‖) ^ 2
                = 16 * (m : ℝ) * (Real.sqrt m) ^ 2 * ‖a‖ ^ 2 := by ring
              _ = 16 * (m : ℝ) * (m : ℝ) * ‖a‖ ^ 2 := by rw [hsqm]
              _ = (4 * (m : ℝ) * ‖a‖) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (L a j),
      show (0 : ℝ) ≤ 4 * (m : ℝ) * ‖a‖ by positivity]
  let a : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun r : Fin s ↦ z (eT r).val)
  have hz_eq : emb T hT a = z := by
    funext i
    by_cases hi : i ∈ T
    · simp only [emb, hi, ↓reduceDIte, a]
      have happly : (eT (eT.symm ⟨i, hi⟩)).val = i :=
        congrArg Subtype.val (eT.apply_symm_apply ⟨i, hi⟩)
      exact congrArg z happly
    · simp [emb, hi, hz i hi]
  have ha_norm : Real.sqrt (∑ i : Fin N, (z i) ^ 2) = ‖a‖ := by
    rw [← hz_eq, hemb_sq T hT a, Real.sqrt_sq (norm_nonneg a)]
  have hLa_norm : Real.sqrt (∑ j : Fin m, (∑ i : Fin N, M j i * z i) ^ 2) = ‖L a‖ := by
    have hcoord : ∀ j : Fin m, ∑ i : Fin N, M j i * z i = L a j := fun j ↦ by
      rw [hL_rad a j, hz_eq]
      rfl
    simp_rw [hcoord, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg (L a))]
  rw [ha_norm, hLa_norm]
  refine ⟨?_, (L.le_opNorm a).trans (mul_le_mul_of_nonneg_right hL_opNorm (norm_nonneg a))⟩
  -- Lower bound via `N₂` and Cauchy–Schwarz
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [ha0]; simp
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    let u : EuclideanSpace ℝ (Fin s) := ‖a‖⁻¹ • a
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
    have hmem := isCover_iff_subset_iUnion_closedBall.mp hN₂_cov (mem_sphere_zero_iff_norm.mpr hu1)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hmem
    obtain ⟨v, hv, huv⟩ := hmem
    have huv' : ‖u - v‖ ≤ 1 / 320 := huv
    have hsub : ∑ j : Fin m, |L v j| ≤
        (∑ j : Fin m, |L u j|) + ∑ j : Fin m, |L (u - v) j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdecomp : L v j = L u j - L (u - v) j := by
        have h1 : L (u - v) j = L u j - L v j := by rw [map_sub]; rfl
        linarith
      rw [hdecomp]
      exact abs_sub _ _
    have hv_low : (1 / 40 : ℝ) * (m : ℝ) ≤ ∑ j : Fin m, |L v j| := by
      simpa [hL_rad] using hA2 v hv
    have huv_up : ∑ j : Fin m, |L (u - v) j| ≤ (1 / 80 : ℝ) * (m : ℝ) := by
      calc ∑ j : Fin m, |L (u - v) j|
          ≤ 4 * (m : ℝ) * ‖u - v‖ := hl1_upper (u - v)
        _ ≤ 4 * (m : ℝ) * (1 / 320 : ℝ) := mul_le_mul_of_nonneg_left huv' (by positivity)
        _ = (1 / 80 : ℝ) * (m : ℝ) := by ring
    have hu_low : (1 / 80 : ℝ) * (m : ℝ) ≤ ∑ j : Fin m, |L u j| := by linarith
    have hl1_a : (1 / 80 : ℝ) * (m : ℝ) * ‖a‖ ≤ ∑ j : Fin m, |L a j| := by
      have hscale : ∑ j : Fin m, |L u j| = ‖a‖⁻¹ * ∑ j : Fin m, |L a j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : L u j = ‖a‖⁻¹ * L a j := by
          change L (‖a‖⁻¹ • a) j = ‖a‖⁻¹ * L a j
          rw [map_smul]; rfl
        rw [h1, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
      rw [hscale] at hu_low
      have hmul := mul_le_mul_of_nonneg_right hu_low ha_pos.le
      calc (1 / 80 : ℝ) * (m : ℝ) * ‖a‖
          ≤ ‖a‖⁻¹ * (∑ j : Fin m, |L a j|) * ‖a‖ := hmul
        _ = ∑ j : Fin m, |L a j| := by
            rw [mul_right_comm, inv_mul_cancel₀ ha_pos.ne', one_mul]
    have hcs : (∑ j : Fin m, |L a j|) ^ 2 ≤ (m : ℝ) * ‖L a‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun j : Fin m ↦ |L a j|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      rwa [EuclideanSpace.real_norm_sq_eq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsq : ((1 / 80 : ℝ) * Real.sqrt m * ‖a‖) ^ 2 ≤ ‖L a‖ ^ 2 := by
      have h1 : ((1 / 80 : ℝ) * (m : ℝ) * ‖a‖) ^ 2 ≤ (m : ℝ) * ‖L a‖ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hl1_a 2).trans hcs
      have h2 : (m : ℝ) * ((1 / 80 : ℝ) * Real.sqrt m * ‖a‖) ^ 2 =
          ((1 / 80 : ℝ) * (m : ℝ) * ‖a‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [← h2] at h1
      exact le_of_mul_le_mul_left h1 hm_pos
    nlinarith [norm_nonneg (L a), show (0 : ℝ) ≤ (1 / 80 : ℝ) * Real.sqrt m * ‖a‖ by positivity]

end PaperLib.NormedSpace
