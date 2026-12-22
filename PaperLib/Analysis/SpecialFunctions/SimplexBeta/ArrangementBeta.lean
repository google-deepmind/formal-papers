/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrangement Master Function and Regularized Chamber Beta Integrals

This module defines the entire reciprocal Gamma function $1 / \Gamma(s)$ (factored onto Mathlib's
`(Complex.Gamma s)⁻¹`), the univalued ray power branches $P_{\alpha, c_-, c_+}$ on
$\mathbb{R} \setminus \{0\}$, the one-dimensional arrangement master function
$\Phi(t) = \prod_{k=0}^{n-1} (t - z_k)^{\alpha_k}$, and the regularized chamber logarithmic Beta
integrals $B^{\mathrm{reg}}_{j, r}$ on the half-space $\mathrm{Re}(\alpha_k) > -1$. It proves
chamber integrability, the Stokes row-sum identity $\sum_{r=0}^{n-1} B^{\mathrm{reg}}_{j, r} = 0$,
the factorization of ray branch constants out of the $(n - 1) \times (n - 1)$ Beta determinant, and
the explicit $n = 2$ Beta-Gamma evaluation.

## Main declarations

* `Complex.reciprocalGamma`, `Complex.mul_reciprocalGamma_add_one`,
  `Complex.differentiable_reciprocalGamma`: the entire reciprocal Gamma function $1 / \Gamma(s)$
  with its global functional equation and global complex differentiability.
* `Complex.rayPowerBranch`, `Complex.arrangementMasterFn`, `Complex.arrangementBetaEntry`,
  `Complex.regArrangementBetaEntry`: ray power branches, master function, unregularized and
  regularized chamber Beta entries, and endpoint evaluations.
* `Complex.intervalIntegrable_arrangementMasterFn`, `Complex.sum_regArrangementBetaEntry_eq_zero`:
  chamber integrability on $[z_j, z_{j+1}]$ for $\mathrm{Re}(\alpha_k) > -1$ and the Stokes
  row-sum identity.
* `Complex.det_regArrangementBetaEntry_eq_branch_mul_ones`: exact factorization of arbitrary ray
  branch constants `cNeg`, `cPos` out of the $(n - 1) \times (n - 1)$ arrangement Beta determinant.
* `Complex.regArrangementBetaEntry_two_zero`, `Complex.regArrangementBetaEntry_two_one`,
  `Complex.det_regArrangementBetaEntry_two`, `Complex.arrangementBetaEntry_two_eq_reg`: explicit
  $n = 2$ Beta-Gamma evaluation and agreement with the unregularized integral for
  $\mathrm{Re}(\alpha_k) > 0$.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace Complex

/-! ### 1. Entire Reciprocal Gamma Function -/

/-- The entire reciprocal Gamma function $1 / \Gamma(s)$ on $\mathbb{C}$, factored onto Mathlib's
`(Complex.Gamma s)⁻¹` (which vanishes at every nonpositive integer $s = -m$, $m \in \mathbb{N}$). -/
@[expose] noncomputable def reciprocalGamma (s : ℂ) : ℂ := (Complex.Gamma s)⁻¹

/-- `Complex.reciprocalGamma` vanishes at every nonpositive integer `-m` (`m : ℕ`). -/
@[simp]
theorem reciprocalGamma_neg_nat (m : ℕ) :
    reciprocalGamma (-(m : ℂ)) = 0 := by
  rw [reciprocalGamma, Gamma_neg_nat_eq_zero, inv_zero]

/-- `Complex.reciprocalGamma` vanishes at `0`. -/
@[simp]
theorem reciprocalGamma_zero :
    reciprocalGamma 0 = 0 := by
  simpa using reciprocalGamma_neg_nat 0

/-- Outside nonpositive integers, `Complex.reciprocalGamma s` equals `(Complex.Gamma s)⁻¹`. -/
theorem reciprocalGamma_of_ne_neg_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    reciprocalGamma s = (Complex.Gamma s)⁻¹ := by
  let _ := hs
  rfl

/-- Because `Complex.Gamma (-m) = 0` in Mathlib, `Complex.reciprocalGamma s` agrees with
`(Complex.Gamma s)⁻¹` at every complex argument `s`. -/
theorem reciprocalGamma_eq_inv_Gamma (s : ℂ) :
    reciprocalGamma s = (Complex.Gamma s)⁻¹ := by
  rfl

/-- Function-level characterization of `Complex.reciprocalGamma`. -/
theorem reciprocalGamma_def :
    reciprocalGamma = fun s : ℂ ↦ (Complex.Gamma s)⁻¹ := by
  rfl

/-- On the right half-plane `0 < s.re`, `Complex.reciprocalGamma s` equals `(Complex.Gamma s)⁻¹`. -/
theorem reciprocalGamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    reciprocalGamma s = (Complex.Gamma s)⁻¹ := by
  let _ := hs
  rfl

/-- `Complex.reciprocalGamma 1` evaluates to `1`. -/
@[simp]
theorem reciprocalGamma_one :
    reciprocalGamma 1 = 1 := by
  rw [reciprocalGamma_eq_inv_Gamma, Gamma_one, inv_one]

/-- Outside nonpositive integers, `Complex.reciprocalGamma s` is nonzero. -/
theorem reciprocalGamma_ne_zero {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    reciprocalGamma s ≠ 0 := by
  rw [reciprocalGamma_eq_inv_Gamma]
  exact inv_ne_zero (Gamma_ne_zero hs)

/-- Outside nonpositive integers, `Complex.Gamma s * Complex.reciprocalGamma s = 1`. -/
theorem Gamma_mul_reciprocalGamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    Complex.Gamma s * reciprocalGamma s = 1 := by
  rw [reciprocalGamma_eq_inv_Gamma]
  exact mul_inv_cancel₀ (Gamma_ne_zero hs)

/-- Global functional equation
$s \cdot \mathrm{reciprocalGamma}(s + 1) = \mathrm{reciprocalGamma}(s)$
valid for every $s \in \mathbb{C}$, including all poles $s = -m$ ($m \in \mathbb{N}$). -/
theorem mul_reciprocalGamma_add_one (s : ℂ) :
    s * reciprocalGamma (s + 1) = reciprocalGamma s := by
  rw [reciprocalGamma_eq_inv_Gamma, reciprocalGamma_eq_inv_Gamma]
  exact (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s).symm

/-- The reciprocal Gamma function `Complex.reciprocalGamma` is complex differentiable on all of
$\mathbb{C}$. -/
theorem differentiable_reciprocalGamma : Differentiable ℂ reciprocalGamma :=
  Complex.differentiable_one_div_Gamma

/-! ### 2. Ray Power Branches, Master Function, and Regularized Chamber Beta Entries -/

/-- Univalued branch of $u \mapsto u^{\alpha}$ on $\mathbb{R} \setminus \{0\}$ with constant branch
factors `cNeg` on $(-\infty, 0)$ and `cPos` on $(0, \infty)$, extended by `0` at `u = 0`. -/
noncomputable def rayPowerBranch (α cNeg cPos : ℂ) (u : ℝ) : ℂ :=
  if u < 0 then cNeg * ((-u : ℝ) : ℂ) ^ α
  else if 0 < u then cPos * ((u : ℝ) : ℂ) ^ α
  else 0

/-- Function-level unfolding of `Complex.rayPowerBranch`. -/
theorem rayPowerBranch_def :
    rayPowerBranch = fun α cNeg cPos u ↦
      if u < 0 then cNeg * ((-u : ℝ) : ℂ) ^ α
      else if 0 < u then cPos * ((u : ℝ) : ℂ) ^ α
      else 0 := by
  rfl

/-- Pointwise unfolding of `Complex.rayPowerBranch`. -/
theorem rayPowerBranch_apply (α cNeg cPos : ℂ) (u : ℝ) :
    rayPowerBranch α cNeg cPos u =
      if u < 0 then cNeg * ((-u : ℝ) : ℂ) ^ α
      else if 0 < u then cPos * ((u : ℝ) : ℂ) ^ α
      else 0 := by
  rfl

/-- `Complex.rayPowerBranch` evaluates to `0` at `u = 0`. -/
@[simp]
theorem rayPowerBranch_zero (α cNeg cPos : ℂ) :
    rayPowerBranch α cNeg cPos 0 = 0 := by
  simp [rayPowerBranch]

/-- On the negative half-line `u < 0`, `Complex.rayPowerBranch` equals `cNeg * (-u) ^ α`. -/
theorem rayPowerBranch_of_neg {u : ℝ} (hu : u < 0) (α cNeg cPos : ℂ) :
    rayPowerBranch α cNeg cPos u = cNeg * ((-u : ℝ) : ℂ) ^ α := by
  rw [rayPowerBranch_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- On the positive half-line `0 < u`, `Complex.rayPowerBranch` equals `cPos * u ^ α`. -/
theorem rayPowerBranch_of_pos {u : ℝ} (hu : 0 < u) (α cNeg cPos : ℂ) :
    rayPowerBranch α cNeg cPos u = cPos * ((u : ℝ) : ℂ) ^ α := by
  rw [rayPowerBranch_apply, ite_eq_right_iff.mpr fun h ↦ absurd (hu.trans h) (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]

/-- For nonzero branch constants `cNeg`, `cPos` and `u ≠ 0`, `Complex.rayPowerBranch` is nonzero. -/
theorem rayPowerBranch_ne_zero {α cNeg cPos : ℂ} {u : ℝ}
    (hcNeg : cNeg ≠ 0) (hcPos : cPos ≠ 0) (hu : u ≠ 0) :
    rayPowerBranch α cNeg cPos u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [rayPowerBranch_of_neg hlt]
    refine mul_ne_zero hcNeg ?_
    have hne : ((-u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (neg_pos.mpr hlt).ne'
    rw [cpow_def_of_ne_zero hne]
    exact exp_ne_zero _
  · rw [rayPowerBranch_of_pos hgt]
    refine mul_ne_zero hcPos ?_
    have hne : ((u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hgt.ne'
    rw [cpow_def_of_ne_zero hne]
    exact exp_ne_zero _

/-- The one-dimensional arrangement master function
$\Phi(t) = \prod_{k=0}^{n-1} (t - z_k)^{\alpha_k}$ with ray branch constants `cNeg` and `cPos`. -/
noncomputable def arrangementMasterFn {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (t : ℝ) : ℂ :=
  ∏ k : Fin n, rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k)

/-- Function-level unfolding of `Complex.arrangementMasterFn`. -/
theorem arrangementMasterFn_def {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ) :
    arrangementMasterFn z α cNeg cPos =
      fun t : ℝ ↦ ∏ k : Fin n, rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k) := by
  rfl

/-- Pointwise unfolding of `Complex.arrangementMasterFn`. -/
theorem arrangementMasterFn_apply {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ) (t : ℝ) :
    arrangementMasterFn z α cNeg cPos t =
      ∏ k : Fin n, rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k) := by
  rfl

/-- Unregularized logarithmic chamber Beta integral
$\alpha_r \int_{z_j}^{z_{j+1}} \Phi(t) / (t - z_r)\,dt$ for chamber $j \in \{0, \dots, n - 2\}$ and
index $r \in \{0, \dots, n - 1\}$. -/
noncomputable def arrangementBetaEntry {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) (r : Fin n) : ℂ :=
  α r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
    arrangementMasterFn z α cNeg cPos t / ((t - z r : ℝ) : ℂ)

/-- Function-level unfolding of `Complex.arrangementBetaEntry`. -/
theorem arrangementBetaEntry_def {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ) :
    arrangementBetaEntry z α cNeg cPos = fun (j : Fin (n - 1)) (r : Fin n) ↦
      α r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
        arrangementMasterFn z α cNeg cPos t / ((t - z r : ℝ) : ℂ) := by
  rfl

/-- Pointwise unfolding of `Complex.arrangementBetaEntry`. -/
theorem arrangementBetaEntry_apply {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) (r : Fin n) :
    arrangementBetaEntry z α cNeg cPos j r =
      α r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
        arrangementMasterFn z α cNeg cPos t / ((t - z r : ℝ) : ℂ) := by
  rfl

/-- Analytically continued chamber Beta entry on the half-space $\mathrm{Re}(\alpha_k) > -1$,
obtained by resolving the endpoint poles at $r = j$ and $r = j + 1$ via integration by parts on
$(z_j, z_{j+1})$. -/
noncomputable def regArrangementBetaEntry {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) (r : Fin n) : ℂ :=
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  if r.val ≠ j.val ∧ r.val ≠ j.val + 1 then
    arrangementBetaEntry z α cNeg cPos j r
  else if r.val = j.val + 1 then
    -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
      ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
        ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))
  else
    (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
      ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
        ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))

/-- Pointwise unfolding of `Complex.regArrangementBetaEntry`. -/
theorem regArrangementBetaEntry_apply {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) (r : Fin n) :
    regArrangementBetaEntry z α cNeg cPos j r =
      let j₀ : Fin n := ⟨j.val, by omega⟩
      let j₁ : Fin n := ⟨j.val + 1, by omega⟩
      if r.val ≠ j.val ∧ r.val ≠ j.val + 1 then
        arrangementBetaEntry z α cNeg cPos j r
      else if r.val = j.val + 1 then
        -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
          ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
            ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
              α k * ∫ t in z j₀..z j₁,
                arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))
      else
        (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
          ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
            ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
              α k * ∫ t in z j₀..z j₁,
                arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) /
                  ((t - z k : ℝ) : ℂ)) := by
  rfl

/-- Away from the chamber endpoints ($r \notin \{j, j + 1\}$), `Complex.regArrangementBetaEntry`
coincides with `Complex.arrangementBetaEntry`. -/
theorem regArrangementBetaEntry_of_ne {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) {r : Fin n} (hr₀ : r.val ≠ j.val) (hr₁ : r.val ≠ j.val + 1) :
    regArrangementBetaEntry z α cNeg cPos j r = arrangementBetaEntry z α cNeg cPos j r := by
  rw [regArrangementBetaEntry_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr₀, hr₁⟩ h

/-- Evaluation of `Complex.regArrangementBetaEntry` at the right chamber endpoint $r = j + 1$. -/
theorem regArrangementBetaEntry_of_eq_succ {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) {r : Fin n} (hr : r.val = j.val + 1) :
    regArrangementBetaEntry z α cNeg cPos j r =
      let j₀ : Fin n := ⟨j.val, by omega⟩;
      let j₁ : Fin n := ⟨j.val + 1, by omega⟩;
      -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
        ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) /
                ((t - z k : ℝ) : ℂ)) := by
  rw [regArrangementBetaEntry_apply]
  change (if r.val ≠ j.val ∧ r.val ≠ j.val + 1 then _ else if r.val = j.val + 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hr h.2, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Evaluation of `Complex.regArrangementBetaEntry` at the left chamber endpoint $r = j$. -/
theorem regArrangementBetaEntry_of_eq {n : ℕ} (z : Fin n → ℝ) (α cNeg cPos : Fin n → ℂ)
    (j : Fin (n - 1)) {r : Fin n} (hr : r.val = j.val) :
    regArrangementBetaEntry z α cNeg cPos j r =
      let j₀ : Fin n := ⟨j.val, by omega⟩;
      let j₁ : Fin n := ⟨j.val + 1, by omega⟩;
      (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
        ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) /
                ((t - z k : ℝ) : ℂ)) := by
  have hr₁ : r.val ≠ j.val + 1 := by omega
  rw [regArrangementBetaEntry_apply]
  change (if r.val ≠ j.val ∧ r.val ≠ j.val + 1 then _ else if r.val = j.val + 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hr h.1, ite_eq_right_iff.mpr fun h ↦ absurd h hr₁]

/-! ### 3. Chamber Integrability, Stokes Row-Sum Identity, and Branch Factorization -/

private lemma continuousOn_finset_prod_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {A : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t : ℝ ↦ ∏ i ∈ s, f i t) A := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using continuousOn_const
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_rayPowerBranch_sub_of_lt {a b z₀ : ℝ} (hab : a ≤ b) (hz : b < z₀)
    (α cNeg cPos : ℂ) :
    ContinuousOn (fun t : ℝ ↦ rayPowerBranch α cNeg cPos (t - z₀)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  have hfun : EqOn (fun t : ℝ ↦ rayPowerBranch α cNeg cPos (t - z₀))
      (fun t : ℝ ↦ cNeg * ((z₀ - t : ℝ) : ℂ) ^ α) (Icc a b) := by
    intro t ht
    have hneg : t - z₀ < 0 := by linarith [ht.2]
    dsimp only
    rw [rayPowerBranch_of_neg hneg, neg_sub]
  refine ContinuousOn.congr ?_ hfun
  refine continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_)
  · exact (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
  · intro t ht
    left
    exact ofReal_re (z₀ - t) ▸ sub_pos.mpr (lt_of_le_of_lt ht.2 hz)

private lemma continuousOn_rayPowerBranch_sub_of_gt {a b z₀ : ℝ} (hab : a ≤ b) (hz : z₀ < a)
    (α cNeg cPos : ℂ) :
    ContinuousOn (fun t : ℝ ↦ rayPowerBranch α cNeg cPos (t - z₀)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  have hfun : EqOn (fun t : ℝ ↦ rayPowerBranch α cNeg cPos (t - z₀))
      (fun t : ℝ ↦ cPos * ((t - z₀ : ℝ) : ℂ) ^ α) (Icc a b) := by
    intro t ht
    have hpos : 0 < t - z₀ := by linarith [ht.1]
    dsimp only
    exact rayPowerBranch_of_pos hpos α cNeg cPos
  refine ContinuousOn.congr ?_ hfun
  refine continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_)
  · exact (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
  · intro t ht
    left
    exact ofReal_re (t - z₀) ▸ sub_pos.mpr (lt_of_lt_of_le hz ht.1)

/-- For any strictly increasing configuration $z_0 < \dots < z_{n-1}$ and exponents with
$\mathrm{Re}(\alpha_k) > -1$, the arrangement master function is interval-integrable on every
bounded chamber $[z_j, z_{j+1}]$. -/
theorem intervalIntegrable_arrangementMasterFn {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {α : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin n → ℂ) (j : Fin (n - 1)) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume (z j₀) (z j₁) := by
  intro j₀ j₁
  have hj₀₁_lt : j₀ < j₁ := by simp [j₀, j₁, Fin.lt_def]
  have hzab : z j₀ < z j₁ := hz hj₀₁_lt
  set m : ℝ := (z j₀ + z j₁) / 2
  have hzm₀ : z j₀ < m := by dsimp [m]; linarith
  have hzm₁ : m < z j₁ := by dsimp [m]; linarith
  have hleft : IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume (z j₀) m := by
    have hsing : IntervalIntegrable
        (fun t : ℝ ↦ cPos j₀ * ((t - z j₀ : ℝ) : ℂ) ^ (α j₀)) volume (z j₀) m := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (α j₀)) volume
          (z j₀ - z j₀) (m - z j₀) :=
        intervalIntegral.intervalIntegrable_cpow' (a := z j₀ - z j₀) (b := m - z j₀) (hα j₀)
      simpa only [sub_add_cancel] using (h0.comp_sub_right (z j₀)).const_mul (cPos j₀)
    have hcont : ContinuousOn
        (fun t : ℝ ↦ ∏ k ∈ Finset.univ.erase j₀, rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k))
        (uIcc (z j₀) m) := by
      refine continuousOn_finset_prod_complex _ fun k hk ↦ ?_
      have hkne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · exact continuousOn_rayPowerBranch_sub_of_gt hzm₀.le (hz hklt) (α k) (cNeg k) (cPos k)
      · have hkj₁ : j₁ ≤ k := by
          simp only [Fin.lt_def, Fin.le_def, j₁, j₀] at hkgt ⊢
          omega
        exact continuousOn_rayPowerBranch_sub_of_lt hzm₀.le
          (lt_of_lt_of_le hzm₁ (hz.monotone hkj₁)) (α k) (cNeg k) (cPos k)
    have hprod := hsing.continuousOn_mul hcont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hzm₀.le] at hprod ⊢
    refine hprod.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    have ht_pos : 0 < t - z j₀ := sub_pos.mpr ht.1
    dsimp only
    rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      rayPowerBranch_of_pos ht_pos, mul_comm]
  have hright : IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume m (z j₁) := by
    have hsing : IntervalIntegrable
        (fun t : ℝ ↦ cNeg j₁ * ((z j₁ - t : ℝ) : ℂ) ^ (α j₁)) volume m (z j₁) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (α j₁)) volume
          (z j₁ - m) (z j₁ - z j₁) :=
        intervalIntegral.intervalIntegrable_cpow' (a := z j₁ - m) (b := z j₁ - z j₁) (hα j₁)
      simpa only [sub_sub_cancel] using (h0.comp_sub_left (z j₁)).const_mul (cNeg j₁)
    have hcont : ContinuousOn
        (fun t : ℝ ↦ ∏ k ∈ Finset.univ.erase j₁, rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k))
        (uIcc m (z j₁)) := by
      refine continuousOn_finset_prod_complex _ fun k hk ↦ ?_
      have hkne : k ≠ j₁ := Finset.ne_of_mem_erase hk
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · have hkj₀ : k ≤ j₀ := by
          simp only [Fin.lt_def, Fin.le_def, j₁, j₀] at hklt ⊢
          omega
        exact continuousOn_rayPowerBranch_sub_of_gt hzm₁.le
          (lt_of_le_of_lt (hz.monotone hkj₀) hzm₀) (α k) (cNeg k) (cPos k)
      · exact continuousOn_rayPowerBranch_sub_of_lt hzm₁.le (hz hkgt) (α k) (cNeg k) (cPos k)
    have hprod := hsing.continuousOn_mul hcont
    have hprod_oo : IntegrableOn
        (fun t : ℝ ↦ (∏ k ∈ Finset.univ.erase j₁,
          rayPowerBranch (α k) (cNeg k) (cPos k) (t - z k)) *
          (cNeg j₁ * ((z j₁ - t : ℝ) : ℂ) ^ (α j₁))) (Ioo m (z j₁)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hzm₁.le).mp hprod
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hzm₁.le]
    refine hprod_oo.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have ht_neg : t - z j₁ < 0 := sub_neg.mpr ht.2
    dsimp only
    rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      rayPowerBranch_of_neg ht_neg, neg_sub, mul_comm]
  exact hleft.trans hright

private lemma continuousOn_inv_sub_of_not_mem {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (j : Fin (n - 1)) {k : Fin n} (hk₀ : k.val ≠ j.val) (hk₁ : k.val ≠ j.val + 1) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    ContinuousOn (fun t : ℝ ↦ (((t - z k : ℝ) : ℂ))⁻¹) (uIcc (z j₀) (z j₁)) := by
  intro j₀ j₁
  have hj₀₁ : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  rw [uIcc_of_le hj₀₁.le]
  refine ContinuousOn.inv₀
      (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn fun t ht ↦ ?_
  rw [ofReal_ne_zero]
  intro hsub
  have htk : t = z k := sub_eq_zero.mp hsub
  rcases lt_or_gt_of_ne (show k ≠ j₀ by simp [Fin.ext_iff, j₀, hk₀]) with hklt | hkgt
  · have hzk : z k < z j₀ := hz hklt
    linarith [ht.1]
  · have hkj₁ : j₁ < k := by
      simp only [Fin.lt_def, j₀, j₁] at hkgt ⊢
      omega
    have hzk : z j₁ < z k := hz hkj₁
    linarith [ht.2]

/-- **Stokes row-sum identity**: for any strictly increasing configuration $z_0 < \dots < z_{n-1}$,
exponents with $\mathrm{Re}(\alpha_k) > -1$, and chamber $j \in \{0, \dots, n - 2\}$, the sum of
the regularized chamber Beta entries across all $n$ indices vanishes:
$\sum_{r=0}^{n-1} B^{\mathrm{reg}}_{j,r} = 0$. -/
theorem sum_regArrangementBetaEntry_eq_zero {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {α : Fin n → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin n → ℂ) (j : Fin (n - 1)) :
    ∑ r : Fin n, regArrangementBetaEntry z α cNeg cPos j r = 0 := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hj₀₁_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hz_lt : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  have hz_ne : ((z j₁ - z j₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hz_lt.ne')
  have hΦ_int : IntervalIntegrable (arrangementMasterFn z α cNeg cPos) volume (z j₀) (z j₁) :=
    intervalIntegrable_arrangementMasterFn hz hα cNeg cPos j
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (Finset.univ.erase j₀) _
      (Finset.mem_erase.mpr ⟨hj₀₁_ne.symm, Finset.mem_univ j₁⟩)]
  rw [regArrangementBetaEntry_of_eq z α cNeg cPos j (r := j₀) rfl,
    regArrangementBetaEntry_of_eq_succ z α cNeg cPos j (r := j₁) rfl]
  have hrest : ∑ r ∈ (Finset.univ.erase j₀).erase j₁, regArrangementBetaEntry z α cNeg cPos j r =
      ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
        α k * ∫ t in z j₀..z j₁,
          arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
    have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
    rw [regArrangementBetaEntry_of_ne z α cNeg cPos j hk₀ hk₁, arrangementBetaEntry_apply]
  rw [hrest]
  have hcancel_const :
      ((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ *
        ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) +
      (-(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
        ((1 + α j₀ + α j₁) * (∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) +
        ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ)) =
      ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
        α k * (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ *
          ((∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) -
            (∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))) +
          ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ)) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum_combine :
        ((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ *
          ((1 + α j₀ + α j₁) * ∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
        (∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          ((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ *
            (α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))) +
        (-(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
          ((1 + α j₀ + α j₁) * ∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t) +
          (∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
              (α k * ∫ t in z j₀..z j₁,
                arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) /
                  ((t - z k : ℝ) : ℂ))) +
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ)) =
        (∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          ((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ *
            (α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))) +
        (∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
            (α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ))) +
        ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ) := by
      ring
    rw [hsum_combine, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  change ((z j₁ - z j₀ : ℝ) : ℂ)⁻¹ * _ + (-(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) * _ + _) = 0
  rw [hcancel_const]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
  have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (((t - z k : ℝ) : ℂ))⁻¹) (uIcc (z j₀) (z j₁)) :=
    continuousOn_inv_sub_of_not_mem hz j hk₀ hk₁
  have hint_sub (c : ℝ) : IntervalIntegrable
      (fun t : ℝ ↦ arrangementMasterFn z α cNeg cPos t * ((t - c : ℝ) : ℂ) /
        ((t - z k : ℝ) : ℂ)) volume (z j₀) (z j₁) := by
    have hg : ContinuousOn (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹)
        (uIcc (z j₀) (z j₁)) :=
      (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul hinv_cont
    have hmul := hΦ_int.continuousOn_mul hg
    refine hmul.congr fun t _ ↦ ?_
    change ((t - c : ℝ) : ℂ) * (((t - z k : ℝ) : ℂ))⁻¹ * arrangementMasterFn z α cNeg cPos t = _
    ring
  rw [← intervalIntegral.integral_sub (hint_sub (z j₁)) (hint_sub (z j₀))]
  have hpt : (∫ t in z j₀..z j₁,
      arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) -
        arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) =
      -((z j₁ - z j₀ : ℝ) : ℂ) * ∫ t in z j₀..z j₁,
        arrangementMasterFn z α cNeg cPos t / ((t - z k : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    push_cast
    ring
  rw [hpt]
  field_simp [hz_ne]
  ring

private lemma arrangementMasterFn_eqOn_Ioo_branch {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (α cNeg cPos : Fin n → ℂ) (j : Fin (n - 1)) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    let C : ℂ := ∏ k : Fin n, if k.val ≤ j.val then cPos k else cNeg k
    ∀ t ∈ Ioo (z j₀) (z j₁),
      arrangementMasterFn z α cNeg cPos t = C * arrangementMasterFn z α 1 1 t := by
  intro j₀ j₁ C t ht
  rw [arrangementMasterFn_apply, arrangementMasterFn_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hle : k.val ≤ j.val
  · have hpos : 0 < t - z k := by
      have hzk : z k ≤ z j₀ := hz.monotone (Fin.le_def.mpr hle)
      linarith [ht.1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, rayPowerBranch_of_pos hpos,
      rayPowerBranch_of_pos hpos]
    simp
  · have hneg : t - z k < 0 := by
      have hjk : j₁ ≤ k := Fin.le_def.mpr (by dsimp [j₁]; omega)
      have hzk : z j₁ ≤ z k := hz.monotone hjk
      linarith [ht.2]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, rayPowerBranch_of_neg hneg,
      rayPowerBranch_of_neg hneg]
    simp

private lemma regArrangementBetaEntry_eq_rowConst_mul {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (α cNeg cPos : Fin n → ℂ) (j : Fin (n - 1)) (r : Fin n) :
    regArrangementBetaEntry z α cNeg cPos j r =
      (∏ k : Fin n, if k.val ≤ j.val then cPos k else cNeg k) *
        regArrangementBetaEntry z α 1 1 j r := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  let C : ℂ := ∏ k : Fin n, if k.val ≤ j.val then cPos k else cNeg k
  have hzab : z j₀ ≤ z j₁ := (hz (by simp [j₀, j₁, Fin.lt_def])).le
  have hΦ : ∀ t ∈ Ioo (z j₀) (z j₁),
      arrangementMasterFn z α cNeg cPos t = C * arrangementMasterFn z α 1 1 t :=
    arrangementMasterFn_eqOn_Ioo_branch hz α cNeg cPos j
  have hint_plain :
      ∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t =
        C * ∫ t in z j₀..z j₁, arrangementMasterFn z α 1 1 t := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hzab hΦ, intervalIntegral.integral_const_mul]
  have hint_div (c : ℝ) (k : Fin n) :
      ∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t * ((t - c : ℝ) : ℂ) /
          ((t - z k : ℝ) : ℂ) =
        C * ∫ t in z j₀..z j₁, arrangementMasterFn z α 1 1 t * ((t - c : ℝ) : ℂ) /
          ((t - z k : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hzab fun t ht ↦ ?_
    rw [hΦ t ht]
    ring
  by_cases hr : r.val ≠ j.val ∧ r.val ≠ j.val + 1
  · rw [regArrangementBetaEntry_of_ne z α cNeg cPos j hr.1 hr.2,
      regArrangementBetaEntry_of_ne z α 1 1 j hr.1 hr.2,
      arrangementBetaEntry_apply, arrangementBetaEntry_apply]
    have hdiv_r :
        ∫ t in z j₀..z j₁, arrangementMasterFn z α cNeg cPos t / ((t - z r : ℝ) : ℂ) =
          C * ∫ t in z j₀..z j₁, arrangementMasterFn z α 1 1 t / ((t - z r : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le hzab fun t ht ↦ ?_
      rw [hΦ t ht]
      ring
    change α r * _ = C * (α r * _)
    rw [hdiv_r]
    ring
  · by_cases hr₁ : r.val = j.val + 1
    · rw [regArrangementBetaEntry_of_eq_succ z α cNeg cPos j hr₁,
        regArrangementBetaEntry_of_eq_succ z α 1 1 j hr₁]
      dsimp only
      rw [hint_plain]
      have hsum : ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) =
          C * ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α 1 1 t * ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hint_div (z j₀) k]
        ring
      rw [hsum]
      ring
    · have hr₀ : r.val = j.val := by tauto
      rw [regArrangementBetaEntry_of_eq z α cNeg cPos j hr₀,
        regArrangementBetaEntry_of_eq z α 1 1 j hr₀]
      dsimp only
      rw [hint_plain]
      have hsum : ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
          α k * ∫ t in z j₀..z j₁,
            arrangementMasterFn z α cNeg cPos t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) =
          C * ∑ k ∈ (Finset.univ.erase j₀).erase j₁,
            α k * ∫ t in z j₀..z j₁,
              arrangementMasterFn z α 1 1 t * ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hint_div (z j₁) k]
        ring
      rw [hsum]
      ring

private lemma prod_rowConst_eq (n : ℕ) (cNeg cPos : Fin n → ℂ) :
    (∏ j : Fin (n - 1), ∏ k : Fin n, if k.val ≤ j.val then cPos k else cNeg k) =
      ∏ k : Fin n, cPos k ^ (n - 1 - k.val) * cNeg k ^ k.val := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsplit : (∏ j : Fin (n - 1), if k.val ≤ j.val then cPos k else cNeg k) =
      (∏ _j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ k.val ≤ j.val), cPos k) *
        (∏ _j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ ¬ k.val ≤ j.val), cNeg k) := by
    rw [Finset.prod_ite]
  rw [hsplit, Finset.prod_const, Finset.prod_const]
  congr 1
  · congr 1
    simpa using Finset.card_bij
      (fun (j : Fin (n - 1)) (hj : j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ k.val ≤ j.val)) ↦
        (⟨j.val - k.val, by have hmem := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - 1 - k.val)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        simp only [Fin.mk.injEq] at h
        ext; omega)
      (fun t _ ↦ ⟨⟨k.val + t.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by ext; dsimp; omega⟩)
  · congr 1
    rcases n with _ | m
    · exact k.elim0
    · simpa using Finset.card_bij
        (fun (j : Fin m) (hj : j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ k.val ≤ j.val)) ↦
          (⟨j.val, by have hmem := (Finset.mem_filter.mp hj).2; omega⟩ : Fin k.val))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; ext; exact h)
        (fun t _ ↦ ⟨⟨t.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; rfl⟩)

private lemma prod_rayPowerBranch_eq_const_mul {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (α cNeg cPos : Fin n → ℂ) :
    (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
        rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)) =
      (∏ k : Fin n, cPos k ^ (n - 1 - k.val) * cNeg k ^ k.val) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) 1 1 (z j - z l) := by
  have hfactor : ∀ j : Fin n, ∀ l ∈ Finset.univ.erase j,
      rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) =
        (if l.val ≤ j.val then cPos l else cNeg l) * rayPowerBranch (α l) 1 1 (z j - z l) := by
    intro j l hl
    have hne : l ≠ j := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : l.val ≤ j.val := hlt.le
      have hpos : 0 < z j - z l := sub_pos.mpr (hz hlt)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, rayPowerBranch_of_pos hpos,
        rayPowerBranch_of_pos hpos]
      simp
    · have hnle : ¬ l.val ≤ j.val := not_le.mpr hgt
      have hneg : z j - z l < 0 := sub_neg.mpr (hz hgt)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle, rayPowerBranch_of_neg hneg,
        rayPowerBranch_of_neg hneg]
      simp
  have hsplit : (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
      rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)) =
      (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, if l.val ≤ j.val then cPos l else cNeg l) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, rayPowerBranch (α l) 1 1 (z j - z l) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l hl ↦ hfactor j l hl
  rw [hsplit]
  congr 1
  have hswap : (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, if l.val ≤ j.val then cPos l else cNeg l) =
      ∏ l : Fin n, ∏ _j ∈ Finset.univ.erase l, if l.val ≤ _j.val then cPos l else cNeg l := by
    have hdiag (j : Fin n) : (∏ l ∈ Finset.univ.erase j, if l.val ≤ j.val then cPos l else cNeg l) =
        ∏ l : Fin n, if l = j then 1 else if l.val ≤ j.val then cPos l else cNeg l := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, mul_one]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
    have hdiag' (l : Fin n) :
        (∏ j ∈ Finset.univ.erase l, if l.val ≤ j.val then cPos l else cNeg l) =
          ∏ j : Fin n, if l = j then 1 else if l.val ≤ j.val then cPos l else cNeg l := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ l), ite_eq_left rfl, mul_one]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    simp_rw [hdiag, hdiag']
    exact Finset.prod_comm
  rw [hswap]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hsplit_l : (∏ j ∈ Finset.univ.erase l, if l.val ≤ j.val then cPos l else cNeg l) =
      (∏ _j ∈ (Finset.univ.erase l).filter (fun j : Fin n ↦ l.val ≤ j.val), cPos l) *
        (∏ _j ∈ (Finset.univ.erase l).filter (fun j : Fin n ↦ ¬ l.val ≤ j.val), cNeg l) := by
    rw [Finset.prod_ite]
  rw [hsplit_l, Finset.prod_const, Finset.prod_const]
  congr 1
  · congr 1
    simpa using Finset.card_bij
      (fun (j : Fin n) (hj : j ∈ (Finset.univ.erase l).filter (fun j : Fin n ↦ l.val ≤ j.val)) ↦
        (⟨j.val - (l.val + 1), by
          have hmem := Finset.mem_filter.mp hj
          have hne : j ≠ l := Finset.ne_of_mem_erase hmem.1
          have hle := hmem.2
          have hval : j.val ≠ l.val := fun h ↦ hne (Fin.ext h)
          omega⟩ : Fin (n - 1 - l.val)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := Finset.mem_filter.mp hj₁
        have h2 := Finset.mem_filter.mp hj₂
        have hne1 : j₁.val ≠ l.val := fun e ↦ (Finset.ne_of_mem_erase h1.1) (Fin.ext e)
        have hne2 : j₂.val ≠ l.val := fun e ↦ (Finset.ne_of_mem_erase h2.1) (Fin.ext e)
        have hle1 := h1.2
        have hle2 := h2.2
        simp only [Fin.mk.injEq] at h
        ext; omega)
      (fun t _ ↦ ⟨⟨l.val + 1 + t.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, by dsimp; omega⟩,
        by ext; dsimp; omega⟩)
  · congr 1
    simpa using Finset.card_bij
      (fun (j : Fin n) (hj : j ∈ (Finset.univ.erase l).filter (fun j : Fin n ↦ ¬ l.val ≤ j.val)) ↦
        (⟨j.val, by have hmem := (Finset.mem_filter.mp hj).2; omega⟩ : Fin l.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; ext; exact h)
      (fun t _ ↦ ⟨⟨t.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, by dsimp; omega⟩,
        by ext; rfl⟩)

/-- **Branch-constant factorization**: for strictly increasing $z_0 < \dots < z_{n-1}$,
arbitrary branch factors $c_-, c_+ : \mathrm{Fin}\,n \to \mathbb{C}$ factor identically out of both
the regularized Beta determinant and the pairwise ray-power product, reducing Varchenko's
determinant identity to $c_- = c_+ = 1$. -/
theorem det_regArrangementBetaEntry_eq_branch_mul_ones {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (α cNeg cPos : Fin n → ℂ) :
    ((Matrix.of fun j l : Fin (n - 1) ↦
        regArrangementBetaEntry z α cNeg cPos j ⟨l.val, by omega⟩).det =
      (∏ k : Fin n, cPos k ^ (n - 1 - k.val) * cNeg k ^ k.val) *
        (Matrix.of fun j l : Fin (n - 1) ↦
          regArrangementBetaEntry z α 1 1 j ⟨l.val, by omega⟩).det) ∧
    ((∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
        rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)) =
      (∏ k : Fin n, cPos k ^ (n - 1 - k.val) * cNeg k ^ k.val) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) 1 1 (z j - z l)) := by
  refine ⟨?_, prod_rayPowerBranch_eq_const_mul hz α cNeg cPos⟩
  let rowC : Fin (n - 1) → ℂ := fun j ↦ ∏ k : Fin n, if k.val ≤ j.val then cPos k else cNeg k
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
    Matrix.of fun j l ↦ regArrangementBetaEntry z α 1 1 j ⟨l.val, by omega⟩
  have hmat : (Matrix.of fun j l : Fin (n - 1) ↦
      regArrangementBetaEntry z α cNeg cPos j ⟨l.val, by omega⟩) = Matrix.diagonal rowC * M := by
    ext j l
    simp only [Matrix.of_apply, Matrix.diagonal_mul, M, rowC]
    exact regArrangementBetaEntry_eq_rowConst_mul hz α cNeg cPos j ⟨l.val, by omega⟩
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  simp only [rowC, prod_rowConst_eq]
  rfl

/-! ### 4. Explicit $n = 2$ Base Case -/

private lemma integral_arrangementMasterFn_two {z : Fin 2 → ℝ} (hz : StrictMono z)
    {α : Fin 2 → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin 2 → ℂ) :
    ∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t =
      cPos 0 * cNeg 1 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0 + α 1 + 1) *
        Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
        reciprocalGamma (α 0 + α 1 + 2) := by
  have hz01 : z 0 < z 1 := hz (by decide)
  have ha_pos : 0 < z 1 - z 0 := sub_pos.mpr hz01
  have hcongr : ∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t =
      ∫ t in z 0..z 1, (cPos 0 * cNeg 1) *
        (((t - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - t : ℝ) : ℂ) ^ (α 1)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hz01.le fun t ht ↦ ?_
    have ht0 : 0 < t - z 0 := sub_pos.mpr ht.1
    have ht1 : t - z 1 < 0 := sub_neg.mpr ht.2
    rw [arrangementMasterFn_apply, Fin.prod_univ_two, rayPowerBranch_of_pos ht0,
      rayPowerBranch_of_neg ht1, neg_sub]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hshift : (∫ t in z 0..z 1,
      ((t - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - t : ℝ) : ℂ) ^ (α 1)) =
      ∫ x in (0 : ℝ)..(z 1 - z 0),
        (x : ℂ) ^ ((α 0 + 1) - 1) * (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ ((α 1 + 1) - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ (x : ℂ) ^ ((α 0 + 1) - 1) *
        (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ ((α 1 + 1) - 1)) (z 0) (a := z 0) (b := z 1)
    rw [sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  have hre0 : 0 < (α 0 + 1).re := by simp only [add_re, one_re]; linarith [hα 0]
  have hre1 : 0 < (α 1 + 1).re := by simp only [add_re, one_re]; linarith [hα 1]
  rw [hshift, betaIntegral_scaled (α 0 + 1) (α 1 + 1) ha_pos,
    betaIntegral_eq_Gamma_mul_div (α 0 + 1) (α 1 + 1) hre0 hre1,
    show α 0 + 1 + (α 1 + 1) - 1 = α 0 + α 1 + 1 by ring,
    show α 0 + 1 + (α 1 + 1) = α 0 + α 1 + 2 by ring,
    div_eq_mul_inv, ← reciprocalGamma_eq_inv_Gamma]
  ring

/-- Explicit Beta-Gamma evaluation of `Complex.regArrangementBetaEntry` at $n = 2$, $r = 0$ for
$z_0 < z_1$ and $\mathrm{Re}(\alpha_k) > -1$. -/
theorem regArrangementBetaEntry_two_zero {z : Fin 2 → ℝ} (hz : StrictMono z)
    {α : Fin 2 → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin 2 → ℂ) :
    regArrangementBetaEntry z α cNeg cPos 0 0 =
      Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
        reciprocalGamma (α 0 + α 1 + 1) *
        rayPowerBranch (α 0) (cNeg 0) (cPos 0) (z 1 - z 0) *
        rayPowerBranch (α 1) (cNeg 1) (cPos 1) (z 0 - z 1) := by
  have hz01 : z 0 < z 1 := hz (by decide)
  have ha_pos : 0 < z 1 - z 0 := sub_pos.mpr hz01
  have ha_neg : z 0 - z 1 < 0 := sub_neg.mpr hz01
  have ha_ne : ((z 1 - z 0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha_pos.ne'
  have herase : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [regArrangementBetaEntry_of_eq z α cNeg cPos 0 (r := 0) rfl]
  change (((z 1 - z 0 : ℝ) : ℂ)⁻¹) *
      ((1 + α 0 + α 1) * (∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t) +
        ∑ k ∈ ((Finset.univ : Finset (Fin 2)).erase 0).erase 1,
          α k * ∫ t in z 0..z 1,
            arrangementMasterFn z α cNeg cPos t * ((t - z 1 : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ)) = _
  rw [herase, Finset.sum_empty, add_zero, integral_arrangementMasterFn_two hz hα cNeg cPos]
  have hpow : ((z 1 - z 0 : ℝ) : ℂ)⁻¹ * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0 + α 1 + 1) =
      ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1) := by
    rw [show α 0 + α 1 + 1 = 1 + (α 0 + α 1) by ring, cpow_add _ _ ha_ne, cpow_one,
      inv_mul_cancel_left₀ ha_ne, cpow_add _ _ ha_ne]
  have hrec : (α 0 + α 1 + 1) * reciprocalGamma (α 0 + α 1 + 2) =
      reciprocalGamma (α 0 + α 1 + 1) := by
    rw [show α 0 + α 1 + 2 = (α 0 + α 1 + 1) + 1 by ring]
    exact mul_reciprocalGamma_add_one (α 0 + α 1 + 1)
  rw [rayPowerBranch_of_pos ha_pos, rayPowerBranch_of_neg ha_neg, neg_sub]
  calc
    ((z 1 - z 0 : ℝ) : ℂ)⁻¹ *
        ((1 + α 0 + α 1) * (cPos 0 * cNeg 1 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0 + α 1 + 1) *
          Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
          reciprocalGamma (α 0 + α 1 + 2)))
      = Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
          ((α 0 + α 1 + 1) * reciprocalGamma (α 0 + α 1 + 2)) *
          (cPos 0 * cNeg 1 * (((z 1 - z 0 : ℝ) : ℂ)⁻¹ *
            ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0 + α 1 + 1))) := by ring
    _ = Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
          reciprocalGamma (α 0 + α 1 + 1) *
          (cPos 0 * cNeg 1 * (((z 1 - z 0 : ℝ) : ℂ) ^ (α 0) *
            ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1))) := by rw [hrec, hpow]
    _ = _ := by ring

/-- At $n = 2$, the second regularized chamber Beta entry satisfies
$B^{\mathrm{reg}}_{0, 1} = -B^{\mathrm{reg}}_{0, 0}$. -/
theorem regArrangementBetaEntry_two_one {z : Fin 2 → ℝ} (hz : StrictMono z)
    {α : Fin 2 → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin 2 → ℂ) :
    regArrangementBetaEntry z α cNeg cPos 0 1 =
      -regArrangementBetaEntry z α cNeg cPos 0 0 := by
  have hsum := sum_regArrangementBetaEntry_eq_zero hz hα cNeg cPos 0
  rw [Fin.sum_univ_two] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- **Base case $n = 2$ of Varchenko's arrangement Beta-integral determinant formula**, proved
unconditionally under standard Lean axioms for any $z_0 < z_1$ and $\mathrm{Re}(\alpha_k) > -1$. -/
theorem det_regArrangementBetaEntry_two {z : Fin 2 → ℝ} (hz : StrictMono z)
    {α : Fin 2 → ℂ} (hα : ∀ k, -1 < (α k).re) (cNeg cPos : Fin 2 → ℂ) :
    (Matrix.of fun j l : Fin 1 ↦ regArrangementBetaEntry z α cNeg cPos j l.castSucc).det =
      (∏ k : Fin 2, Complex.Gamma (α k + 1)) *
        reciprocalGamma ((∑ k : Fin 2, α k) + 1) *
        ∏ j : Fin 2, ∏ l ∈ Finset.univ.erase j,
          rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  rw [Matrix.det_unique]
  simp only [Matrix.of_apply, Fin.default_eq_zero, Fin.castSucc_zero, Fin.prod_univ_two,
    Fin.sum_univ_two]
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton,
    regArrangementBetaEntry_two_zero hz hα cNeg cPos]
  ring

/-- When $\mathrm{Re}(\alpha_k) > 0$ for $k \in \{0, 1\}$, the unregularized chamber Beta integral
`Complex.arrangementBetaEntry` at $n = 2$ coincides with `Complex.regArrangementBetaEntry`. -/
theorem arrangementBetaEntry_two_eq_reg {z : Fin 2 → ℝ} (hz : StrictMono z)
    {α : Fin 2 → ℂ} (hα : ∀ k, 0 < (α k).re) (cNeg cPos : Fin 2 → ℂ) (r : Fin 2) :
    arrangementBetaEntry z α cNeg cPos 0 r = regArrangementBetaEntry z α cNeg cPos 0 r := by
  have hz01 : z 0 < z 1 := hz (by decide)
  have ha_pos : 0 < z 1 - z 0 := sub_pos.mpr hz01
  have ha_neg : z 0 - z 1 < 0 := sub_neg.mpr hz01
  have ha_ne : ((z 1 - z 0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha_pos.ne'
  have hα' : ∀ k, -1 < (α k).re := fun k ↦ by linarith [hα k]
  have hα0_ne : α 0 ≠ 0 := fun h ↦ by simp [h] at hα
  have hα1_ne : α 1 ≠ 0 := fun h ↦ by simp [h] at hα
  rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
  · rw [arrangementBetaEntry_apply, regArrangementBetaEntry_two_zero hz hα' cNeg cPos]
    change α 0 * (∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t / ((t - z 0 : ℝ) : ℂ)) = _
    have hcongr : (∫ t in z 0..z 1,
        arrangementMasterFn z α cNeg cPos t / ((t - z 0 : ℝ) : ℂ)) =
        ∫ t in z 0..z 1, (cPos 0 * cNeg 1) *
          (((t - z 0 : ℝ) : ℂ) ^ (α 0 - 1) * ((z 1 - t : ℝ) : ℂ) ^ (α 1)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hz01.le fun t ht ↦ ?_
      have ht0 : 0 < t - z 0 := sub_pos.mpr ht.1
      have ht1 : t - z 1 < 0 := sub_neg.mpr ht.2
      have ht0_ne : ((t - z 0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
      rw [arrangementMasterFn_apply, Fin.prod_univ_two, rayPowerBranch_of_pos ht0,
        rayPowerBranch_of_neg ht1, neg_sub, cpow_sub _ _ ht0_ne, cpow_one]
      field_simp [ht0_ne]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hshift : (∫ t in z 0..z 1,
        ((t - z 0 : ℝ) : ℂ) ^ (α 0 - 1) * ((z 1 - t : ℝ) : ℂ) ^ (α 1)) =
        ∫ x in (0 : ℝ)..(z 1 - z 0),
          (x : ℂ) ^ (α 0 - 1) * (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ ((α 1 + 1) - 1) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun x : ℝ ↦ (x : ℂ) ^ (α 0 - 1) *
          (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ ((α 1 + 1) - 1)) (z 0) (a := z 0) (b := z 1)
      rw [sub_self] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp
    have hre1 : 0 < (α 1 + 1).re := by simp only [add_re, one_re]; linarith [hα 1]
    rw [hshift, betaIntegral_scaled (α 0) (α 1 + 1) ha_pos,
      betaIntegral_eq_Gamma_mul_div (α 0) (α 1 + 1) (hα 0) hre1,
      show α 0 + (α 1 + 1) - 1 = α 0 + α 1 by ring,
      show α 0 + (α 1 + 1) = α 0 + α 1 + 1 by ring,
      div_eq_mul_inv, ← reciprocalGamma_eq_inv_Gamma, cpow_add _ _ ha_ne,
      rayPowerBranch_of_pos ha_pos, rayPowerBranch_of_neg ha_neg, neg_sub]
    calc
      α 0 * (cPos 0 * cNeg 1 * ((((z 1 - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1)) *
          (Complex.Gamma (α 0) * Complex.Gamma (α 1 + 1) * reciprocalGamma (α 0 + α 1 + 1))))
        = (α 0 * Complex.Gamma (α 0)) * Complex.Gamma (α 1 + 1) *
            reciprocalGamma (α 0 + α 1 + 1) *
            (cPos 0 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0)) *
            (cNeg 1 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1)) := by ring
      _ = _ := by rw [← Gamma_add_one (α 0) hα0_ne]
  · rw [arrangementBetaEntry_apply, regArrangementBetaEntry_two_one hz hα' cNeg cPos,
      regArrangementBetaEntry_two_zero hz hα' cNeg cPos]
    change α 1 * (∫ t in z 0..z 1, arrangementMasterFn z α cNeg cPos t / ((t - z 1 : ℝ) : ℂ)) = _
    have hcongr : (∫ t in z 0..z 1,
        arrangementMasterFn z α cNeg cPos t / ((t - z 1 : ℝ) : ℂ)) =
        ∫ t in z 0..z 1, -(cPos 0 * cNeg 1) *
          (((t - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - t : ℝ) : ℂ) ^ (α 1 - 1)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hz01.le fun t ht ↦ ?_
      have ht0 : 0 < t - z 0 := sub_pos.mpr ht.1
      have ht1 : t - z 1 < 0 := sub_neg.mpr ht.2
      have h1t_pos : 0 < z 1 - t := sub_pos.mpr ht.2
      have h1t_ne : ((z 1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1t_pos.ne'
      have ht1_eq : ((t - z 1 : ℝ) : ℂ) = -((z 1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [arrangementMasterFn_apply, Fin.prod_univ_two, rayPowerBranch_of_pos ht0,
        rayPowerBranch_of_neg ht1, neg_sub, ht1_eq, cpow_sub _ _ h1t_ne, cpow_one]
      field_simp [h1t_ne]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hshift : (∫ t in z 0..z 1,
        ((t - z 0 : ℝ) : ℂ) ^ (α 0) * ((z 1 - t : ℝ) : ℂ) ^ (α 1 - 1)) =
        ∫ x in (0 : ℝ)..(z 1 - z 0),
          (x : ℂ) ^ ((α 0 + 1) - 1) * (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ (α 1 - 1) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun x : ℝ ↦ (x : ℂ) ^ ((α 0 + 1) - 1) *
          (((z 1 - z 0 : ℝ) : ℂ) - (x : ℂ)) ^ (α 1 - 1)) (z 0) (a := z 0) (b := z 1)
      rw [sub_self] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp
    have hre0 : 0 < (α 0 + 1).re := by simp only [add_re, one_re]; linarith [hα 0]
    rw [hshift, betaIntegral_scaled (α 0 + 1) (α 1) ha_pos,
      betaIntegral_eq_Gamma_mul_div (α 0 + 1) (α 1) hre0 (hα 1),
      show α 0 + 1 + α 1 - 1 = α 0 + α 1 by ring,
      show α 0 + 1 + α 1 = α 0 + α 1 + 1 by ring,
      div_eq_mul_inv, ← reciprocalGamma_eq_inv_Gamma, cpow_add _ _ ha_ne,
      rayPowerBranch_of_pos ha_pos, rayPowerBranch_of_neg ha_neg, neg_sub]
    calc
      α 1 * (-(cPos 0 * cNeg 1) * ((((z 1 - z 0 : ℝ) : ℂ) ^ (α 0) *
          ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1)) *
          (Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1) * reciprocalGamma (α 0 + α 1 + 1))))
        = -(Complex.Gamma (α 0 + 1) * (α 1 * Complex.Gamma (α 1)) *
            reciprocalGamma (α 0 + α 1 + 1) *
            (cPos 0 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 0)) *
            (cNeg 1 * ((z 1 - z 0 : ℝ) : ℂ) ^ (α 1))) := by ring
      _ = _ := by rw [← Gamma_add_one (α 1) hα1_ne]

end Complex
end
