/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Diagonal Partial Derivatives and Smoothness of Generalized Bajraktarević Means

This module establishes the first- and second-order diagonal partial derivative formulas and
higher-order `C^ℓ` smoothness on `I ^ n` for generalized Bajraktarević means
`PaperLib.Real.bajraktarevicMean I f p` on a nonempty open real interval `I`:

1. **First-order diagonal slice derivative
   (`PaperLib.Real.hasDerivAt_bajraktarevicMean_slice`)**:
   along any coordinate slice `t ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i t)`
   at `y ∈ I`, assuming only continuity of `p i` on `I` and positivity of all weights `p k`,
   the derivative at `y` equals `p i y / ∑ k, p k y`.
2. **Pure second-order diagonal slice derivative
   (`PaperLib.Real.hasDerivAt_deriv_bajraktarevicMean_slice`)**:
   when `p i` is `C^1` on `I` and `deriv f` is differentiable at `y ∈ I`, the first slice
   derivative `t ↦ deriv (fun s ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)) t`
   is differentiable at `y` with derivative
   `2 * deriv (p i) y * ((∑ k, p k y) - p i y) / (∑ k, p k y) ^ 2 +
   p i y * ((∑ k, p k y) - p i y) / (∑ k, p k y) ^ 2 * (deriv (deriv f) y / deriv f y)`.
3. **Mixed second-order diagonal slice derivative
   (`PaperLib.Real.hasDerivAt_mixed_bajraktarevicMean_slice`)**:
   for distinct coordinates `i ≠ j` with `p i` and `p j` differentiable on `I` and `deriv f`
   differentiable at `y ∈ I`, the mixed slice derivative
   `s ↦ deriv (fun t ↦ bajraktarevicMean I f p
   (Function.update (Function.update (fun _ ↦ y) i s) j t)) y` is differentiable at `y` with
   derivative
   `-(deriv (p i) y * p j y + p i y * deriv (p j) y) / (∑ k, p k y) ^ 2 -
   (p i y * p j y) / (∑ k, p k y) ^ 2 * (deriv (deriv f) y / deriv f y)`.
4. **`C^ℓ` regularity on `I ^ n` (`PaperLib.Real.contDiffOn_bajraktarevicMean`)**:
   for `1 ≤ ℓ`, if `f` and every `p k` are `C^ℓ` on `I`, `deriv f` is nonvanishing on `I`, and
   `0 < n`, then `bajraktarevicMean I f p` is `C^ℓ` on `Set.pi Set.univ fun _ : Fin n ↦ I`.
5. **Twice Fréchet differentiability along the diagonal and Hessian entries**:
   `PaperLib.Real.twiceFDerivAt_bajraktarevicMean_diag` proves that when `f` is differentiable on
   `I` with `deriv f` nonvanishing and differentiable on `I` and each `p k` is `C^1` on `I`,
   `bajraktarevicMean I f p` is differentiable on a neighborhood of `(y, …, y)` and
   `fderiv ℝ (bajraktarevicMean I f p)` is Fréchet differentiable at `(y, …, y)`;
   `PaperLib.Real.fderiv_bajraktarevicMean_diag_single`,
   `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single_self`,
   `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single_of_ne`, and
   `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single` evaluate the first- and second-order
   coordinate Fréchet derivatives at `(y, …, y)` on standard basis vectors `Pi.single i 1`.

## Main results

* `PaperLib.Real.hasDerivAt_bajraktarevicMean_slice`
* `PaperLib.Real.hasDerivAt_deriv_bajraktarevicMean_slice`
* `PaperLib.Real.hasDerivAt_mixed_bajraktarevicMean_slice`
* `PaperLib.Real.contDiffOn_bajraktarevicMean`
* `PaperLib.Real.twiceFDerivAt_bajraktarevicMean_diag`
* `PaperLib.Real.fderiv_bajraktarevicMean_diag_single`
* `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single_self`
* `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single_of_ne`
* `PaperLib.Real.fderiv_two_bajraktarevicMean_diag_single`

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Mathematics and Its Applications 560,
  Springer, Dordrecht, 2003, DOI: `10.1007/978-94-017-0399-4`.
* Z. Páles, A. Zakaria, *On the local and global comparison of generalized Bajraktarević means*,
  Journal of Mathematical Analysis and Applications (2017), DOI: `10.1016/j.jmaa.2017.05.073`.
* Z. Páles, A. Zakaria, *On the Equality of Bajraktarević Means to Quasi-Arithmetic Means*,
  Results in Mathematics (2019), DOI: `10.1007/s00025-019-1141-5`.
* Richárd Grünwald, Zsolt Páles, *Local and global comparison of nonsymmetric generalized
  Bajraktarevi\'c means*, arXiv:2112.11871 (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Function Real Set
open scoped Topology

namespace PaperLib.Real

/-! ### Private Calculus and Sum Helpers -/

private lemma continuousAt_mul_hasFDerivAt_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E → ℝ} {B' : E →L[ℝ] ℝ} {x₀ : E}
    (hA : ContinuousAt A x₀) (hB : HasFDerivAt B B' x₀) (hB0 : B x₀ = 0) :
    HasFDerivAt (fun x ↦ A x * B x) (A x₀ • B') x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  have hA_O : A =O[𝓝 x₀] (fun _ : E ↦ (1 : ℝ)) := hA.tendsto.isBigO_one ℝ
  have h1 : (fun x ↦ A x * (B x - B x₀ - B' (x - x₀))) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
    simpa only [one_mul] using hA_O.mul_isLittleO hB.isLittleO.norm_right
  have hA_o : (fun x ↦ A x - A x₀) =o[𝓝 x₀] (fun _ : E ↦ (1 : ℝ)) := by
    rw [isLittleO_iff]
    intro c hc
    have hball : ∀ᶠ x in 𝓝 x₀, |A x - A x₀| < c := by
      simpa [Real.dist_eq] using hA.tendsto.eventually (Metric.ball_mem_nhds (A x₀) hc)
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using hball.mono fun _ hx ↦ hx.le
  have hB'_O : (fun x ↦ B' (x - x₀)) =O[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
    refine IsBigO.of_bound ‖B'‖ (Eventually.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_norm] using B'.le_opNorm (x - x₀)
  have h2 : (fun x ↦ (A x - A x₀) * B' (x - x₀)) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
    simpa only [one_mul] using hA_o.mul_isBigO hB'_O
  refine ((h1.add h2).congr_left fun x ↦ ?_).of_norm_right
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hB0, mul_zero, sub_zero]
  ring

private lemma continuousAt_mul_hasDerivAt_of_eq_zero {A B : ℝ → ℝ} {B' x₀ : ℝ}
    (hA : ContinuousAt A x₀) (hB : HasDerivAt B B' x₀) (hB0 : B x₀ = 0) :
    HasDerivAt (fun x ↦ A x * B x) (A x₀ * B') x₀ := by
  simpa [smul_eq_mul] using
    (continuousAt_mul_hasFDerivAt_of_eq_zero hA hB.hasFDerivAt hB0).hasDerivAt

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ) : Fin n → ℝ) y := by
  have h : (ContinuousLinearMap.pi
      (Pi.single i (ContinuousLinearMap.id ℝ ℝ) :
        ∀ j : Fin n, (fun _ : Fin n ↦ ℝ →L[ℝ] ℝ) j)) (1 : ℝ) =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext k
    simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs <;> simp
  exact h ▸ (hasFDerivAt_update x (i := i) y).hasDerivAt

private lemma sum_update_eq {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ k : Fin n, g k (Function.update x i t k) =
      g i t + ((∑ k : Fin n, g k (x k)) - g i (x i)) := by
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun k ↦ g k (Function.update x i t k)) (Finset.mem_univ i)).symm
  have h2 := (Finset.add_sum_erase Finset.univ
    (fun k ↦ g k (x k)) (Finset.mem_univ i)).symm
  have herase : ∑ k ∈ Finset.univ.erase i, g k (Function.update x i t k) =
      ∑ k ∈ Finset.univ.erase i, g k (x k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, Function.update_self, herase]
  linarith

private lemma sub_self_nonneg_of_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (i : Fin n) :
    0 ≤ (∑ k : Fin n, w k) - w i := by
  have h := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).symm
  have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, w k :=
    Finset.sum_nonneg fun k _ ↦ (hw k).le
  linarith

private lemma bajraktarevicMean_update_eq {I : Set ℝ} (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    bajraktarevicMean I f p (Function.update x i t) =
      intervalInv I f
        ((p i t * f t + ((∑ k : Fin n, p k (x k) * f (x k)) - p i (x i) * f (x i))) /
          (p i t + ((∑ k : Fin n, p k (x k)) - p i (x i)))) := by
  rw [bajraktarevicMean_apply,
    sum_update_eq (fun k z ↦ p k z * f z) x i t,
    sum_update_eq p x i t]

private lemma update_mem_of_mem {I : Set ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, x k ∈ I)
    (i : Fin n) {t : ℝ} (ht : t ∈ I) :
    ∀ k, Function.update x i t k ∈ I := by
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simpa using ht
  · simpa [Function.update_of_ne hki] using hx k

private lemma hasDerivAt_bajraktarevicMean_update {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    {x : Fin n → ℝ} (hx : ∀ k, x k ∈ I)
    (j : Fin n) (hp_j : DifferentiableAt ℝ (p j) (x j)) :
    HasDerivAt (fun t ↦ bajraktarevicMean I f p (Function.update x j t))
      ((deriv (p j) (x j) * (f (x j) - f (bajraktarevicMean I f p x)) +
        p j (x j) * deriv f (x j)) /
        ((∑ k : Fin n, p k (x k)) * deriv f (bajraktarevicMean I f p x))) (x j) := by
  set S : ℝ := ∑ k : Fin n, p k (x k)
  set C : ℝ := S - p j (x j)
  set N : ℝ := (∑ k : Fin n, p k (x k) * f (x k)) - p j (x j) * f (x j)
  set M : ℝ := bajraktarevicMean I f p x
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ hp_pos k (x k) (hx k)) ⟨j, Finset.mem_univ j⟩
  have hM_mem : M ∈ I :=
    bajraktarevicMean_mem hI hf.continuousOn hx (fun k ↦ (hp_pos k (x k) (hx k)).le) hS_pos
  have hfM : f M = (∑ k : Fin n, p k (x k) * f (x k)) / S :=
    apply_bajraktarevicMean hI hf.continuousOn hx (fun k ↦ (hp_pos k (x k) (hx k)).le) hS_pos
  have hN_eq : p j (x j) * f (x j) + N = S * f M := by
    have h1 : p j (x j) * f (x j) + N = ∑ k : Fin n, p k (x k) * f (x k) := by ring
    rw [h1, hfM, mul_div_cancel₀ _ hS_pos.ne']
  have hS_eq : p j (x j) + C = S := by ring
  let h : ℝ → ℝ := fun t ↦ (p j t * f t + N) / (p j t + C)
  have hf_at : HasDerivAt f (deriv f (x j)) (x j) :=
    (hf.differentiableAt (hI.isOpen.mem_nhds (hx j))).hasDerivAt
  have hh_deriv : HasDerivAt h
      (((deriv (p j) (x j) * f (x j) + p j (x j) * deriv f (x j)) * (p j (x j) + C) -
        (p j (x j) * f (x j) + N) * deriv (p j) (x j)) / (p j (x j) + C) ^ 2) (x j) :=
    ((hp_j.hasDerivAt.fun_mul hf_at).add_const N).div (hp_j.hasDerivAt.add_const C)
      (by simpa [hS_eq] using hS_pos.ne')
  have hh_val : h (x j) = f M := by
    simp only [h, hN_eq, hS_eq, mul_div_cancel_left₀ _ hS_pos.ne']
  have hh_alg : ((deriv (p j) (x j) * f (x j) + p j (x j) * deriv f (x j)) * (p j (x j) + C) -
      (p j (x j) * f (x j) + N) * deriv (p j) (x j)) / (p j (x j) + C) ^ 2 =
      (deriv (p j) (x j) * (f (x j) - f M) + p j (x j) * deriv f (x j)) / S := by
    rw [hN_eq, hS_eq]
    field_simp [hS_pos.ne']
    ring
  have hinv_at : HasDerivAt (intervalInv I f) (deriv f M)⁻¹ (h (x j)) := by
    simpa only [hh_val] using hasDerivAt_intervalInv hI hf hf' hM_mem
  have hcomp : HasDerivAt (fun t ↦ intervalInv I f (h t))
      ((deriv f M)⁻¹ *
        ((deriv (p j) (x j) * (f (x j) - f M) + p j (x j) * deriv f (x j)) / S)) (x j) :=
    hinv_at.comp (x j) (hh_alg ▸ hh_deriv)
  have hfun : (fun t ↦ intervalInv I f (h t)) =
      fun t ↦ bajraktarevicMean I f p (Function.update x j t) := by
    ext t
    exact (bajraktarevicMean_update_eq f p x j t).symm
  rw [hfun] at hcomp
  have hfinal : (deriv f M)⁻¹ *
      ((deriv (p j) (x j) * (f (x j) - f M) + p j (x j) * deriv f (x j)) / S) =
      (deriv (p j) (x j) * (f (x j) - f M) + p j (x j) * deriv f (x j)) / (S * deriv f M) := by
    field_simp [hS_pos.ne', hf' M hM_mem]
  exact hfinal ▸ hcomp

private lemma contDiffOn_one_of_differentiableAt_deriv {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) :
    ContDiffOn ℝ 1 f I := by
  have hcont : ContinuousOn (deriv f) I :=
    fun x hx ↦ (hf'' x hx).continuousAt.continuousWithinAt
  exact (contDiffOn_succ_iff_deriv_of_isOpen hI.isOpen (n := 0)).mpr
    ⟨hf, by simp, contDiffOn_zero.mpr hcont⟩

/-! ### 1. Diagonal Slice Derivatives -/

/-- **First-order diagonal partial derivative of a generalized Bajraktarević mean**:
along any coordinate slice `t ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i t)`
through a diagonal point `(y, …, y)` with `y ∈ I`, assuming `f` is differentiable with
nonvanishing derivative on `I`, all weights `p k` are strictly positive on `I`, and `p i` is
continuous on `I`, the slice has derivative `p i y / ∑ k, p k y` at `y`. -/
theorem hasDerivAt_bajraktarevicMean_slice {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (i : Fin n) (hp_cont : ContinuousOn (p i) I) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun t ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i t))
      (p i y / ∑ k : Fin n, p k y) y := by
  set S0 : ℝ := ∑ k : Fin n, p k y
  set C : ℝ := S0 - p i y
  have hS0_pos : 0 < S0 := Finset.sum_pos (fun k _ ↦ hp_pos k y hy) ⟨i, Finset.mem_univ i⟩
  have hC_nonneg : 0 ≤ C := sub_self_nonneg_of_pos (fun k ↦ hp_pos k y hy) i
  have hS0_eq : p i y + C = S0 := by ring
  let h : ℝ → ℝ := fun t ↦ (p i t * f t + C * f y) / (p i t + C)
  let g : ℝ → ℝ := fun t ↦ f y + (p i t / (p i t + C)) * (f t - f y)
  have hp_at : ContinuousAt (p i) y := hp_cont.continuousAt (hI.isOpen.mem_nhds hy)
  have hratio : ContinuousAt (fun t ↦ p i t / (p i t + C)) y :=
    hp_at.div (hp_at.add continuousAt_const) (by simpa [hS0_eq] using hS0_pos.ne')
  have hf_at : HasDerivAt f (deriv f y) y :=
    (hf.differentiableAt (hI.isOpen.mem_nhds hy)).hasDerivAt
  have hg_deriv : HasDerivAt g ((p i y / (p i y + C)) * deriv f y) y :=
    (continuousAt_mul_hasDerivAt_of_eq_zero hratio (hf_at.sub_const (f y))
      (sub_self (f y))).const_add (f y)
  have hev : h =ᶠ[𝓝 y] g := by
    refine eventually_of_mem (hI.isOpen.mem_nhds hy) fun t ht ↦ ?_
    have hden : p i t + C ≠ 0 := (add_pos_of_pos_of_nonneg (hp_pos i t ht) hC_nonneg).ne'
    simp only [g, h]
    field_simp
    ring
  have hh_deriv : HasDerivAt h ((p i y / S0) * deriv f y) y := by
    simpa only [hS0_eq] using hg_deriv.congr_of_eventuallyEq hev
  have hy_eq : h y = f y := by
    have hden : p i y + C ≠ 0 := by simpa [hS0_eq] using hS0_pos.ne'
    simp only [h]
    field_simp
  have hinv_at : HasDerivAt (intervalInv I f) (deriv f y)⁻¹ (h y) := by
    simpa only [hy_eq] using hasDerivAt_intervalInv hI hf hf' hy
  have hcomp : HasDerivAt (fun t ↦ intervalInv I f (h t))
      ((deriv f y)⁻¹ * ((p i y / S0) * deriv f y)) y :=
    hinv_at.comp y hh_deriv
  have hfun : (fun t ↦ intervalInv I f (h t)) =
      fun t ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i t) := by
    ext t
    have hsum : (∑ k : Fin n, p k y * f y) - p i y * f y = C * f y := by
      rw [← Finset.sum_mul]
      ring
    rw [bajraktarevicMean_update_eq, hsum]
  rw [hfun] at hcomp
  have hfinal : (deriv f y)⁻¹ * ((p i y / S0) * deriv f y) = p i y / S0 := by
    field_simp [hf' y hy]
  exact hfinal ▸ hcomp

/-- **Pure second-order diagonal partial derivative of a generalized Bajraktarević mean**:
along the `i`-th coordinate slice through `(y, …, y)` (`y ∈ I`), if `f` is differentiable with
nonvanishing derivative on `I`, `deriv f` is differentiable at `y`, all weights `p k` are strictly
positive on `I`, and `p i` is `C^1` on `I`, then `t ↦ deriv (fun s ↦ bajraktarevicMean I f p
(Function.update (fun _ ↦ y) i s)) t` is differentiable at `y` with the Grünwald–Páles pure
second-order diagonal derivative. -/
theorem hasDerivAt_deriv_bajraktarevicMean_slice {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {y : ℝ} (hy : y ∈ I) (hf'' : DifferentiableAt ℝ (deriv f) y)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (i : Fin n) (hp_c1 : ContDiffOn ℝ 1 (p i) I) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)) t)
      (2 * deriv (p i) y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 +
        p i y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 *
          (deriv (deriv f) y / deriv f y)) y := by
  set S0 : ℝ := ∑ k : Fin n, p k y
  set C : ℝ := S0 - p i y
  have hS0_pos : 0 < S0 := Finset.sum_pos (fun k _ ↦ hp_pos k y hy) ⟨i, Finset.mem_univ i⟩
  have hC_nonneg : 0 ≤ C := sub_self_nonneg_of_pos (fun k ↦ hp_pos k y hy) i
  have hS0_eq : p i y + C = S0 := by ring
  let Mslice : ℝ → ℝ := fun s ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)
  let h : ℝ → ℝ := fun s ↦ (p i s * f s + C * f y) / (p i s + C)
  let h' : ℝ → ℝ := fun t ↦
    (deriv (p i) t * C * (f t - f y) + p i t * deriv f t * (p i t + C)) / (p i t + C) ^ 2
  have hsum_num : (∑ k : Fin n, p k y * f y) - p i y * f y = C * f y := by
    rw [← Finset.sum_mul]
    ring
  have hfun_slice : (fun s ↦ intervalInv I f (h s)) = Mslice := by
    ext s
    change intervalInv I f (h s) = bajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)
    rw [bajraktarevicMean_update_eq (I := I), hsum_num]
  have hM_deriv_eq : ∀ t ∈ I, deriv Mslice t = h' t / deriv f (Mslice t) := by
    intro t ht
    have hp_t : DifferentiableAt ℝ (p i) t :=
      (hp_c1.contDiffAt (hI.isOpen.mem_nhds ht)).differentiableAt one_ne_zero
    have hf_t : DifferentiableAt ℝ f t :=
      (hf.differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt.differentiableAt
    have hden_pos : 0 < p i t + C := add_pos_of_pos_of_nonneg (hp_pos i t ht) hC_nonneg
    have hh_t : HasDerivAt h (h' t) t := by
      have hq := ((hp_t.hasDerivAt.fun_mul hf_t.hasDerivAt).add_const (C * f y)).div
        (hp_t.hasDerivAt.add_const C) hden_pos.ne'
      have halg : ((deriv (p i) t * f t + p i t * deriv f t) * (p i t + C) -
          (p i t * f t + C * f y) * deriv (p i) t) / (p i t + C) ^ 2 = h' t := by
        simp only [h']
        ring
      exact halg ▸ hq
    have hx_mem : ∀ k, Function.update (fun _ : Fin n ↦ y) i t k ∈ I :=
      update_mem_of_mem (fun _ ↦ hy) i ht
    have hsum_pos : 0 < ∑ k : Fin n, p k (Function.update (fun _ : Fin n ↦ y) i t k) := by
      rw [sum_update_eq]
      exact hden_pos
    have hM_mem : Mslice t ∈ I :=
      bajraktarevicMean_mem hI hf.continuousOn hx_mem
        (fun k ↦ (hp_pos k _ (hx_mem k)).le) hsum_pos
    have hfM : f (Mslice t) = h t := by
      have happ := apply_bajraktarevicMean hI hf.continuousOn hx_mem
        (fun k ↦ (hp_pos k _ (hx_mem k)).le) hsum_pos
      change f (Mslice t) = _ at happ
      rw [sum_update_eq (fun k z ↦ p k z * f z), sum_update_eq p, hsum_num] at happ
      exact happ
    have hinv_at : HasDerivAt (intervalInv I f) (deriv f (Mslice t))⁻¹ (h t) := by
      simpa only [hfM] using hasDerivAt_intervalInv hI hf hf' hM_mem
    have hcomp : HasDerivAt (fun s ↦ intervalInv I f (h s))
        ((deriv f (Mslice t))⁻¹ * h' t) t :=
      hinv_at.comp t hh_t
    rw [hfun_slice] at hcomp
    rw [hcomp.deriv, inv_mul_eq_div]
  have hf_inj : Set.InjOn f I :=
    injOn_of_strictMono_or_strictAnti (IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf hf')
  have hM_y : Mslice y = y := by
    simp only [Mslice, Function.update_eq_self]
    exact bajraktarevicMean_diag hf_inj p hy hS0_pos.ne'
  have hM_deriv : HasDerivAt Mslice (p i y / S0) y :=
    hasDerivAt_bajraktarevicMean_slice hI hf hf' hp_pos i hp_c1.continuousOn hy
  have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) y) (Mslice y) := by
    simpa only [hM_y] using hf''.hasDerivAt
  have hden_deriv : HasDerivAt (fun t ↦ deriv f (Mslice t))
      (deriv (deriv f) y * (p i y / S0)) y :=
    hf'_at.comp y hM_deriv
  have hp'_cont : ContinuousAt (deriv (p i)) y :=
    (hp_c1.continuousOn_deriv_of_isOpen hI.isOpen le_rfl).continuousAt (hI.isOpen.mem_nhds hy)
  have hf_y : HasDerivAt f (deriv f y) y :=
    (hf.differentiableAt (hI.isOpen.mem_nhds hy)).hasDerivAt
  have hterm1 : HasDerivAt (fun t ↦ deriv (p i) t * C * (f t - f y))
      (deriv (p i) y * C * deriv f y) y :=
    continuousAt_mul_hasDerivAt_of_eq_zero (hp'_cont.mul continuousAt_const)
      (hf_y.sub_const (f y)) (sub_self (f y))
  have hp_y : HasDerivAt (p i) (deriv (p i) y) y :=
    ((hp_c1.contDiffAt (hI.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
  have hpC_y : HasDerivAt (fun t ↦ p i t + C) (deriv (p i) y) y := hp_y.add_const C
  have hterm2 : HasDerivAt (fun t ↦ p i t * deriv f t * (p i t + C))
      ((deriv (p i) y * deriv f y + p i y * deriv (deriv f) y) * (p i y + C) +
        p i y * deriv f y * deriv (p i) y) y :=
    (hp_y.fun_mul hf''.hasDerivAt).fun_mul hpC_y
  have hnum_deriv := hterm1.add hterm2
  have hden2_deriv : HasDerivAt (fun t ↦ (p i t + C) ^ 2)
      (deriv (p i) y * (p i y + C) + (p i y + C) * deriv (p i) y) y := by
    simpa only [sq] using hpC_y.fun_mul hpC_y
  have hh'_deriv := hnum_deriv.div hden2_deriv
    (pow_ne_zero 2 (by simpa [hS0_eq] using hS0_pos.ne'))
  have hquot_deriv := hh'_deriv.div hden_deriv (by simpa [hM_y] using hf' y hy)
  have hev : deriv Mslice =ᶠ[𝓝 y] fun t ↦ h' t / deriv f (Mslice t) :=
    eventually_of_mem (hI.isOpen.mem_nhds hy) hM_deriv_eq
  have hfinal_eq :
      ((((deriv (p i) y * C * deriv f y +
          ((deriv (p i) y * deriv f y + p i y * deriv (deriv f) y) * (p i y + C) +
            p i y * deriv f y * deriv (p i) y)) * (p i y + C) ^ 2 -
          (deriv (p i) y * C * (f y - f y) + p i y * deriv f y * (p i y + C)) *
            (deriv (p i) y * (p i y + C) + (p i y + C) * deriv (p i) y)) /
          ((p i y + C) ^ 2) ^ 2) * deriv f (Mslice y) -
        ((deriv (p i) y * C * (f y - f y) + p i y * deriv f y * (p i y + C)) / (p i y + C) ^ 2) *
          (deriv (deriv f) y * (p i y / S0))) / (deriv f (Mslice y)) ^ 2 =
      2 * deriv (p i) y * (S0 - p i y) / S0 ^ 2 +
        p i y * (S0 - p i y) / S0 ^ 2 * (deriv (deriv f) y / deriv f y) := by
    rw [hM_y]
    have hpiC : p i y + C = S0 := hS0_eq
    have hCdef : C = S0 - p i y := rfl
    rw [hpiC, hCdef]
    field_simp [hS0_pos.ne', hf' y hy]
    ring
  exact hfinal_eq ▸ hquot_deriv.congr_of_eventuallyEq hev

/-- **Mixed second-order diagonal partial derivative of a generalized Bajraktarević mean**:
for distinct coordinates `i ≠ j` and `y ∈ I`, if `f` is differentiable with nonvanishing derivative
on `I`, `deriv f` is differentiable at `y`, all weights `p k` are strictly positive on `I`, and
`p i`, `p j` are differentiable on `I`, then `s ↦ deriv (fun t ↦ bajraktarevicMean I f p
(Function.update (Function.update (fun _ ↦ y) i s) j t)) y` is differentiable at `y` with the
Grünwald–Páles mixed second-order diagonal derivative. -/
theorem hasDerivAt_mixed_bajraktarevicMean_slice {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {y : ℝ} (hy : y ∈ I) (hf'' : DifferentiableAt ℝ (deriv f) y)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    {i j : Fin n} (hij : i ≠ j)
    (hp_i : DifferentiableOn ℝ (p i) I) (hp_j : DifferentiableOn ℝ (p j) I) :
    HasDerivAt
      (fun s ↦ deriv (fun t ↦ bajraktarevicMean I f p
        (Function.update (Function.update (fun _ ↦ y) i s) j t)) y)
      (-(deriv (p i) y * p j y + p i y * deriv (p j) y) / (∑ k : Fin n, p k y) ^ 2 -
        (p i y * p j y) / (∑ k : Fin n, p k y) ^ 2 * (deriv (deriv f) y / deriv f y)) y := by
  set S0 : ℝ := ∑ k : Fin n, p k y
  set Ci : ℝ := S0 - p i y
  have hS0_pos : 0 < S0 := Finset.sum_pos (fun k _ ↦ hp_pos k y hy) ⟨i, Finset.mem_univ i⟩
  have hS0_eq : p i y + Ci = S0 := by ring
  let g : ℝ → ℝ := fun s ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i s)
  have hg_deriv : HasDerivAt g (p i y / S0) y :=
    hasDerivAt_bajraktarevicMean_slice hI hf hf' hp_pos i hp_i.continuousOn hy
  have hf_inj : Set.InjOn f I :=
    injOn_of_strictMono_or_strictAnti (IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf hf')
  have hg_y : g y = y := by
    simp only [g, Function.update_eq_self]
    exact bajraktarevicMean_diag hf_inj p hy hS0_pos.ne'
  have hpj_y : DifferentiableAt ℝ (p j) y := hp_j.differentiableAt (hI.isOpen.mem_nhds hy)
  have hpi_y : DifferentiableAt ℝ (p i) y := hp_i.differentiableAt (hI.isOpen.mem_nhds hy)
  have hf_y : HasDerivAt f (deriv f y) y :=
    (hf.differentiableAt (hI.isOpen.mem_nhds hy)).hasDerivAt
  have hev : (fun s ↦ deriv (fun t ↦ bajraktarevicMean I f p
      (Function.update (Function.update (fun _ ↦ y) i s) j t)) y) =ᶠ[𝓝 y]
      fun s ↦ (deriv (p j) y * (f y - f (g s)) + p j y * deriv f y) /
        ((p i s + Ci) * deriv f (g s)) := by
    refine eventually_of_mem (hI.isOpen.mem_nhds hy) fun s hs ↦ ?_
    set xs : Fin n → ℝ := Function.update (fun _ ↦ y) i s
    have hxs_mem : ∀ k, xs k ∈ I := update_mem_of_mem (fun _ ↦ hy) i hs
    have hxs_j : xs j = y := Function.update_of_ne hij.symm s (fun _ : Fin n ↦ y)
    have hslice := hasDerivAt_bajraktarevicMean_update hI hf hf' hp_pos hxs_mem j
      (by simpa only [hxs_j] using hpj_y)
    have hsum_xs : ∑ k : Fin n, p k (xs k) = p i s + Ci := by
      simpa only [xs] using sum_update_eq p (fun _ : Fin n ↦ y) i s
    simpa only [hxs_j, hsum_xs, g, xs] using hslice.deriv
  have hf_at_g : HasDerivAt f (deriv f y) (g y) := by
    simpa only [hg_y] using hf_y
  have hfg : HasDerivAt (fun s ↦ f (g s)) (deriv f y * (p i y / S0)) y :=
    hf_at_g.comp y hg_deriv
  have hnum_deriv : HasDerivAt
      (fun s ↦ deriv (p j) y * (f y - f (g s)) + p j y * deriv f y)
      (deriv (p j) y * (-(deriv f y * (p i y / S0)))) y :=
    ((hfg.const_sub (f y)).const_mul (deriv (p j) y)).add_const (p j y * deriv f y)
  have hf'_at_g : HasDerivAt (deriv f) (deriv (deriv f) y) (g y) := by
    simpa only [hg_y] using hf''.hasDerivAt
  have hf'g_deriv : HasDerivAt (fun s ↦ deriv f (g s))
      (deriv (deriv f) y * (p i y / S0)) y :=
    hf'_at_g.comp y hg_deriv
  have hden_deriv : HasDerivAt (fun s ↦ (p i s + Ci) * deriv f (g s))
      (deriv (p i) y * deriv f (g y) + (p i y + Ci) * (deriv (deriv f) y * (p i y / S0))) y :=
    (hpi_y.hasDerivAt.add_const Ci).fun_mul hf'g_deriv
  have hden_ne : (p i y + Ci) * deriv f (g y) ≠ 0 := by
    rw [hS0_eq, hg_y]
    exact mul_ne_zero hS0_pos.ne' (hf' y hy)
  have hquot := hnum_deriv.div hden_deriv hden_ne
  have hfinal_eq :
      (deriv (p j) y * (-(deriv f y * (p i y / S0))) * ((p i y + Ci) * deriv f (g y)) -
        (deriv (p j) y * (f y - f (g y)) + p j y * deriv f y) *
          (deriv (p i) y * deriv f (g y) + (p i y + Ci) * (deriv (deriv f) y * (p i y / S0)))) /
        ((p i y + Ci) * deriv f (g y)) ^ 2 =
      -(deriv (p i) y * p j y + p i y * deriv (p j) y) / S0 ^ 2 -
        (p i y * p j y) / S0 ^ 2 * (deriv (deriv f) y / deriv f y) := by
    rw [hg_y, hS0_eq]
    field_simp [hS0_pos.ne', hf' y hy]
    ring
  exact hfinal_eq ▸ hquot.congr_of_eventuallyEq hev

/-! ### 2. Higher Smoothness and Twice Fréchet Differentiability -/

/-- **`C^ℓ` regularity of generalized Bajraktarević means on `I ^ n`**:
if `I` is a nonempty open interval, `1 ≤ ℓ`, `0 < n`, `f` is `C^ℓ` on `I` with nonvanishing
derivative on `I`, and every weight `p k` is strictly positive and `C^ℓ` on `I`, then
`bajraktarevicMean I f p` is `C^ℓ` on `Set.pi Set.univ fun _ : Fin n ↦ I`. -/
theorem contDiffOn_bajraktarevicMean {I : Set ℝ} (hI : IsOpenInterval I)
    {ℓ : WithTop ℕ∞} (hℓ : 1 ≤ ℓ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ℓ f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x) (hp_c : ∀ k, ContDiffOn ℝ ℓ (p k) I) :
    ContDiffOn ℝ ℓ (bajraktarevicMean I f p) (Set.pi Set.univ fun _ : Fin n ↦ I) := by
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ I
  have hpk : ∀ k : Fin n, ContDiffOn ℝ ℓ (fun x : Fin n → ℝ ↦ p k (x k)) U := fun k ↦
    (hp_c k).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contDiffOn
      fun _ hx ↦ hx k (Set.mem_univ k)
  have hfk : ∀ k : Fin n, ContDiffOn ℝ ℓ (fun x : Fin n → ℝ ↦ f (x k)) U := fun k ↦
    hf.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contDiffOn
      fun _ hx ↦ hx k (Set.mem_univ k)
  have hnum : ContDiffOn ℝ ℓ (fun x : Fin n → ℝ ↦ ∑ k : Fin n, p k (x k) * f (x k)) U :=
    ContDiffOn.sum fun k _ ↦ (hpk k).mul (hfk k)
  have hden : ContDiffOn ℝ ℓ (fun x : Fin n → ℝ ↦ ∑ k : Fin n, p k (x k)) U :=
    ContDiffOn.sum fun k _ ↦ hpk k
  have hden_pos : ∀ x ∈ U, 0 < ∑ k : Fin n, p k (x k) := fun x hx ↦
    Finset.sum_pos (fun k _ ↦ hp_pos k (x k) (hx k (Set.mem_univ k)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hq : ContDiffOn ℝ ℓ
      (fun x : Fin n → ℝ ↦ (∑ k : Fin n, p k (x k) * f (x k)) / ∑ k : Fin n, p k (x k)) U :=
    hnum.div hden fun x hx ↦ (hden_pos x hx).ne'
  have hmaps : Set.MapsTo
      (fun x : Fin n → ℝ ↦ (∑ k : Fin n, p k (x k) * f (x k)) / ∑ k : Fin n, p k (x k))
      U (f '' I) := fun x hx ↦
    weightedAvg_mem_image hI hf.continuousOn (fun k ↦ hx k (Set.mem_univ k))
      (fun k ↦ (hp_pos k (x k) (hx k (Set.mem_univ k))).le) (hden_pos x hx)
  exact ((contDiffOn_intervalInv hI hℓ hf hf').comp hq hmaps).congr fun _ _ ↦ rfl

private lemma fderiv_bajraktarevicMean_eq_of_mem {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_diff : ∀ k, DifferentiableOn ℝ (p k) I) {x : Fin n → ℝ} (hx : ∀ k, x k ∈ I) :
    fderiv ℝ (bajraktarevicMean I f p) x =
      ∑ k : Fin n,
        ((deriv (p k) (x k) * (f (x k) - f (bajraktarevicMean I f p x)) +
          p k (x k) * deriv f (x k)) /
          ((∑ m : Fin n, p m (x m)) * deriv f (bajraktarevicMean I f p x))) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
  set S : ℝ := ∑ m : Fin n, p m (x m)
  set N : ℝ := ∑ m : Fin n, p m (x m) * f (x m)
  set M : ℝ := bajraktarevicMean I f p x
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun m _ ↦ hp_pos m (x m) (hx m)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hM_mem : M ∈ I :=
    bajraktarevicMean_mem hI hf.continuousOn hx (fun m ↦ (hp_pos m (x m) (hx m)).le) hS_pos
  have hfM : f M = N / S :=
    apply_bajraktarevicMean hI hf.continuousOn hx (fun m ↦ (hp_pos m (x m) (hx m)).le) hS_pos
  have hN_eq : N = S * f M := by
    rw [hfM, mul_div_cancel₀ _ hS_pos.ne']
  have hS_fderiv : HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ m : Fin n, p m (z m))
      (∑ m : Fin n, deriv (p m) (x m) •
        (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    exact ((hp_diff m).differentiableAt (hI.isOpen.mem_nhds (hx m))).hasDerivAt.comp_hasFDerivAt
      x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) m x)
  have hN_fderiv : HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ m : Fin n, p m (z m) * f (z m))
      (∑ m : Fin n, (deriv (p m) (x m) * f (x m) + p m (x m) * deriv f (x m)) •
        (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hpm := ((hp_diff m).differentiableAt (hI.isOpen.mem_nhds (hx m))).hasDerivAt
    have hfm := (hf.differentiableAt (hI.isOpen.mem_nhds (hx m))).hasDerivAt
    exact (hpm.fun_mul hfm).comp_hasFDerivAt
      x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) m x)
  have hSinv_fderiv : HasFDerivAt (fun z : Fin n → ℝ ↦ (∑ m : Fin n, p m (z m))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp
        (∑ m : Fin n, deriv (p m) (x m) •
          (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ))) x :=
    (hasFDerivAt_inv hS_pos.ne').comp x hS_fderiv
  have hQ_fderiv : HasFDerivAt
      (fun z : Fin n → ℝ ↦ (∑ m : Fin n, p m (z m) * f (z m)) / ∑ m : Fin n, p m (z m))
      (N • ((ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp
          (∑ m : Fin n, deriv (p m) (x m) •
            (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ))) +
        S⁻¹ • (∑ m : Fin n, (deriv (p m) (x m) * f (x m) + p m (x m) * deriv f (x m)) •
          (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    simpa only [div_eq_mul_inv] using hN_fderiv.fun_mul hSinv_fderiv
  have hinv_at : HasDerivAt (intervalInv I f) (deriv f M)⁻¹ (N / S) := by
    simpa only [hfM] using hasDerivAt_intervalInv hI hf hf' hM_mem
  have hcomp : HasFDerivAt (bajraktarevicMean I f p)
      ((deriv f M)⁻¹ •
        (N • ((ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp
            (∑ m : Fin n, deriv (p m) (x m) •
              (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ))) +
          S⁻¹ • (∑ m : Fin n, (deriv (p m) (x m) * f (x m) + p m (x m) * deriv f (x m)) •
            (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)))) x :=
    hinv_at.comp_hasFDerivAt x hQ_fderiv
  rw [hcomp.fderiv]
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum1 : N * ((∑ k : Fin n, deriv (p k) (x k) * v k) * -(S ^ 2)⁻¹) =
      ∑ k : Fin n, (-(N * deriv (p k) (x k)) / S ^ 2) * v k := by
    have h1 : (∑ k : Fin n, deriv (p k) (x k) * v k) * -(S ^ 2)⁻¹ =
        ∑ k : Fin n, (deriv (p k) (x k) * v k) * -(S ^ 2)⁻¹ :=
      Finset.sum_mul _ _ _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum2 : (S⁻¹ * ∑ k : Fin n,
      (deriv (p k) (x k) * f (x k) + p k (x k) * deriv f (x k)) * v k) =
      ∑ k : Fin n, ((deriv (p k) (x k) * f (x k) + p k (x k) * deriv f (x k)) / S) * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hN_eq]
  field_simp [hS_pos.ne', hf' M hM_mem]
  ring

/-- **Pointwise twice Fréchet differentiability along the diagonal**:
if `I` is a nonempty open interval, `0 < n`, `f` is differentiable on `I` with `deriv f`
nonvanishing and differentiable on `I`, and every weight `p k` is strictly positive and `C^1` on
`I`, then `bajraktarevicMean I f p` is Fréchet differentiable on a neighborhood of `(y, …, y)`
and its Fréchet derivative `fderiv ℝ (bajraktarevicMean I f p)` is Fréchet differentiable at
`(y, …, y)` for every `y ∈ I`. -/
theorem twiceFDerivAt_bajraktarevicMean_diag {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) {n : ℕ} (hn : 0 < n)
    {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I) :
    (∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ (bajraktarevicMean I f p) x) ∧
      DifferentiableAt ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ : Fin n ↦ y) := by
  let yVec : Fin n → ℝ := fun _ ↦ y
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ I
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ hI.isOpen
  have hy_mem : yVec ∈ U := fun _ _ ↦ hy
  have hU_nhds : U ∈ 𝓝 yVec := hU_open.mem_nhds hy_mem
  have hf_c1 : ContDiffOn ℝ 1 f I := contDiffOn_one_of_differentiableAt_deriv hI hf hf''
  have hM_c1 : ContDiffOn ℝ 1 (bajraktarevicMean I f p) U :=
    contDiffOn_bajraktarevicMean hI le_rfl hf_c1 hf' hn hp_pos hp_c1
  have hM_diff_U : ∀ x ∈ U, DifferentiableAt ℝ (bajraktarevicMean I f p) x := fun x hx ↦
    (hM_c1.contDiffAt (hU_open.mem_nhds hx)).differentiableAt one_ne_zero
  refine ⟨eventually_of_mem hU_nhds hM_diff_U, ?_⟩
  let M : (Fin n → ℝ) → ℝ := bajraktarevicMean I f p
  let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ m : Fin n, p m (x m)
  let Φ : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦
    (deriv (p k) (x k) / (S x * deriv f (M x))) * (f (x k) - f (M x)) +
      (p k (x k) * deriv f (x k)) / (S x * deriv f (M x))
  have hp_diff : ∀ k, DifferentiableOn ℝ (p k) I :=
    fun k ↦ (hp_c1 k).differentiableOn one_ne_zero
  have hev : fderiv ℝ M =ᶠ[𝓝 yVec]
      fun x ↦ ∑ k : Fin n, Φ k x • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
    refine eventually_of_mem hU_nhds fun x hx ↦ ?_
    rw [fderiv_bajraktarevicMean_eq_of_mem hI hf hf' hn hp_pos hp_diff
      (fun k ↦ hx k (Set.mem_univ k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [Φ, S, M]
    ring
  have hM_diff_y : DifferentiableAt ℝ M yVec := hM_diff_U yVec hy_mem
  have hS0_pos : 0 < S yVec :=
    Finset.sum_pos (fun m _ ↦ hp_pos m y hy) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hf_inj : Set.InjOn f I :=
    injOn_of_strictMono_or_strictAnti (IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf hf')
  have hM_y : M yVec = y := bajraktarevicMean_diag hf_inj p hy hS0_pos.ne'
  have hS_diff_y : DifferentiableAt ℝ S yVec := by
    refine DifferentiableAt.fun_sum fun m _ ↦ ?_
    exact ((hp_diff m).differentiableAt (hI.isOpen.mem_nhds hy)).comp yVec
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) m yVec).differentiableAt
  have hf'_diff_M : DifferentiableAt ℝ (deriv f) (M yVec) := by
    simpa only [hM_y] using hf'' y hy
  have hf'M_diff_y : DifferentiableAt ℝ (fun x ↦ deriv f (M x)) yVec :=
    hf'_diff_M.comp yVec hM_diff_y
  have hden_diff_y : DifferentiableAt ℝ (fun x ↦ S x * deriv f (M x)) yVec :=
    hS_diff_y.mul hf'M_diff_y
  have hden_ne_y : S yVec * deriv f (M yVec) ≠ 0 := by
    rw [hM_y]
    exact mul_ne_zero hS0_pos.ne' (hf' y hy)
  have hΦ_diff : ∀ k : Fin n, DifferentiableAt ℝ (Φ k) yVec := by
    intro k
    have hp'k_y : ContinuousAt (deriv (p k)) y :=
      (hp_c1 k).continuousOn_deriv_of_isOpen hI.isOpen le_rfl |>.continuousAt
        (hI.isOpen.mem_nhds hy)
    have hcoord_cont : Continuous (fun x : Fin n → ℝ ↦ x k) := continuous_apply k
    have hp'k_cont : ContinuousAt (fun x : Fin n → ℝ ↦ deriv (p k) (x k)) yVec :=
      ContinuousAt.comp (g := deriv (p k)) (f := fun x : Fin n → ℝ ↦ x k)
        hp'k_y hcoord_cont.continuousAt
    have hAk_cont : ContinuousAt (fun x ↦ deriv (p k) (x k) / (S x * deriv f (M x))) yVec :=
      hp'k_cont.div hden_diff_y.continuousAt hden_ne_y
    have hfk_diff : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ f (x k)) yVec :=
      (hf.differentiableAt (hI.isOpen.mem_nhds hy)).comp yVec
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) k yVec).differentiableAt
    have hf_diff_M : DifferentiableAt ℝ f (M yVec) := by
      simpa only [hM_y] using hf.differentiableAt (hI.isOpen.mem_nhds hy)
    have hfM_diff : DifferentiableAt ℝ (fun x ↦ f (M x)) yVec :=
      hf_diff_M.comp yVec hM_diff_y
    have hBk_diff : DifferentiableAt ℝ (fun x ↦ f (x k) - f (M x)) yVec :=
      hfk_diff.sub hfM_diff
    have hBk_zero : (fun x : Fin n → ℝ ↦ f (x k) - f (M x)) yVec = 0 := by
      simp only [yVec, hM_y, sub_self]
    have hterm1 : DifferentiableAt ℝ
        (fun x ↦ (deriv (p k) (x k) / (S x * deriv f (M x))) * (f (x k) - f (M x))) yVec :=
      (continuousAt_mul_hasFDerivAt_of_eq_zero hAk_cont hBk_diff.hasFDerivAt
        hBk_zero).differentiableAt
    have hpk_diff : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ p k (x k)) yVec :=
      ((hp_diff k).differentiableAt (hI.isOpen.mem_nhds hy)).comp yVec
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) k yVec).differentiableAt
    have hf'k_diff : DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ deriv f (x k)) yVec :=
      DifferentiableAt.comp (g := deriv f) (f := fun x : Fin n → ℝ ↦ x k) yVec
        (hf'' y hy) (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) k yVec).differentiableAt
    have hden_inv_diff : DifferentiableAt ℝ (fun x ↦ (S x * deriv f (M x))⁻¹) yVec :=
      ((hasFDerivAt_inv hden_ne_y).comp yVec hden_diff_y.hasFDerivAt).differentiableAt
    have hterm2 : DifferentiableAt ℝ
        (fun x ↦ (p k (x k) * deriv f (x k)) / (S x * deriv f (M x))) yVec := by
      simpa only [div_eq_mul_inv] using (hpk_diff.fun_mul hf'k_diff).fun_mul hden_inv_diff
    exact hterm1.add hterm2
  have hsum_diff : DifferentiableAt ℝ
      (fun x ↦ ∑ k : Fin n, Φ k x • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) yVec :=
    DifferentiableAt.fun_sum fun k _ ↦
      (hΦ_diff k).smul_const (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)
  exact hsum_diff.congr_of_eventuallyEq hev

/-- **First-order diagonal coordinate derivative via Fréchet derivative**:
at any diagonal point `(y, …, y)` (`y ∈ I`), when `f` and every `p k` are `C^1` on `I`,
`deriv f` is nonvanishing on `I`, and all weights `p k` are strictly positive on `I`,
`fderiv ℝ (bajraktarevicMean I f p) (fun _ ↦ y) (Pi.single i 1) = p i y / ∑ k, p k y`. -/
theorem fderiv_bajraktarevicMean_diag_single {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I) (i : Fin n) :
    fderiv ℝ (bajraktarevicMean I f p) (fun _ : Fin n ↦ y) (Pi.single i 1) =
      p i y / ∑ k : Fin n, p k y := by
  let yVec : Fin n → ℝ := fun _ ↦ y
  let U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ I
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ hI.isOpen
  have hM_c1 : ContDiffOn ℝ 1 (bajraktarevicMean I f p) U :=
    contDiffOn_bajraktarevicMean hI le_rfl hf hf' (Fin.pos i) hp_pos hp_c1
  have hM_diff : DifferentiableAt ℝ (bajraktarevicMean I f p) yVec :=
    (hM_c1.contDiffAt (hU_open.mem_nhds fun _ _ ↦ hy)).differentiableAt one_ne_zero
  have hM_at : HasFDerivAt (bajraktarevicMean I f p)
      (fderiv ℝ (bajraktarevicMean I f p) yVec) (Function.update yVec i y) := by
    rw [Function.update_eq_self]
    exact hM_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ bajraktarevicMean I f p (Function.update yVec i t))
      (fderiv ℝ (bajraktarevicMean I f p) yVec (Pi.single i (1 : ℝ))) y :=
    hM_at.comp_hasDerivAt y (hasDerivAt_update yVec i y)
  have hslice := hasDerivAt_bajraktarevicMean_slice hI (hf.differentiableOn one_ne_zero) hf'
    hp_pos i (hp_c1 i).continuousOn hy
  exact hcomp.unique hslice

private lemma hasDerivAt_fderiv_bajraktarevicMean_update {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) {n : ℕ}
    {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I) (i j : Fin n) :
    HasDerivAt
      (fun s ↦ fderiv ℝ (bajraktarevicMean I f p)
        (Function.update (fun _ : Fin n ↦ y) i s) (Pi.single j 1))
      (fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ : Fin n ↦ y)
        (Pi.single i 1) (Pi.single j 1)) y := by
  let yVec : Fin n → ℝ := fun _ ↦ y
  have h2 : DifferentiableAt ℝ (fderiv ℝ (bajraktarevicMean I f p)) yVec :=
    (twiceFDerivAt_bajraktarevicMean_diag hI hf hf' hf'' (Fin.pos i) hp_pos hp_c1 hy).2
  let L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
  have heval : HasFDerivAt
      (fun x ↦ fderiv ℝ (bajraktarevicMean I f p) x (Pi.single j (1 : ℝ)))
      (L.comp (fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) yVec))
      (Function.update yVec i y) := by
    rw [Function.update_eq_self]
    exact L.hasFDerivAt.comp yVec h2.hasFDerivAt
  have hcomp : HasDerivAt
      (fun s ↦ fderiv ℝ (bajraktarevicMean I f p)
        (Function.update yVec i s) (Pi.single j (1 : ℝ)))
      ((L.comp (fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) yVec))
        (Pi.single i (1 : ℝ))) y :=
    heval.comp_hasDerivAt y (hasDerivAt_update yVec i y)
  simpa [L, yVec] using hcomp

/-- **Pure second-order diagonal coordinate derivative via Fréchet derivative**:
at any diagonal point `(y, …, y)` (`y ∈ I`), evaluates
`fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ ↦ y) (Pi.single i 1) (Pi.single i 1)`. -/
theorem fderiv_two_bajraktarevicMean_diag_single_self {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) {n : ℕ}
    {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I) (i : Fin n) :
    fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ : Fin n ↦ y)
      (Pi.single i 1) (Pi.single i 1) =
      2 * deriv (p i) y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 +
        p i y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 *
          (deriv (deriv f) y / deriv f y) := by
  let yVec : Fin n → ℝ := fun _ ↦ y
  have h1 : ∀ᶠ x in 𝓝 yVec, DifferentiableAt ℝ (bajraktarevicMean I f p) x :=
    (twiceFDerivAt_bajraktarevicMean_diag hI hf hf' hf'' (Fin.pos i) hp_pos hp_c1 hy).1
  have h1_upd : ∀ᶠ x in 𝓝 (Function.update yVec i y),
      DifferentiableAt ℝ (bajraktarevicMean I f p) x := by
    rw [Function.update_eq_self]
    exact h1
  have hs_diff : ∀ᶠ s in 𝓝 y, DifferentiableAt ℝ (bajraktarevicMean I f p)
      (Function.update yVec i s) :=
    (hasDerivAt_update yVec i y).continuousAt.eventually h1_upd
  have hev : (fun s ↦ fderiv ℝ (bajraktarevicMean I f p)
      (Function.update (fun _ : Fin n ↦ y) i s) (Pi.single i 1)) =ᶠ[𝓝 y]
      fun s ↦ deriv (fun t ↦ bajraktarevicMean I f p (Function.update (fun _ ↦ y) i t)) s := by
    filter_upwards [hs_diff] with s hs
    have hs_at : HasFDerivAt (bajraktarevicMean I f p)
        (fderiv ℝ (bajraktarevicMean I f p) (Function.update yVec i s))
        (Function.update (Function.update yVec i s) i s) := by
      rw [Function.update_idem]
      exact hs.hasFDerivAt
    have hcomp : HasDerivAt
        (fun t ↦ bajraktarevicMean I f p (Function.update (Function.update yVec i s) i t))
        (fderiv ℝ (bajraktarevicMean I f p) (Function.update yVec i s) (Pi.single i 1)) s :=
      hs_at.comp_hasDerivAt s (hasDerivAt_update (Function.update yVec i s) i s)
    have hfun : (fun t ↦ bajraktarevicMean I f p (Function.update (Function.update yVec i s) i t)) =
        fun t ↦ bajraktarevicMean I f p (Function.update yVec i t) := by
      ext t
      rw [Function.update_idem]
    rw [hfun] at hcomp
    exact hcomp.deriv.symm
  have hd1 :=
    (hasDerivAt_fderiv_bajraktarevicMean_update hI hf hf' hf'' hp_pos hp_c1 hy i
      i).congr_of_eventuallyEq hev.symm
  have hd2 := hasDerivAt_deriv_bajraktarevicMean_slice hI hf hf' hy (hf'' y hy) hp_pos i (hp_c1 i)
  exact hd1.unique hd2

/-- **Off-diagonal second-order diagonal coordinate derivative via Fréchet derivative**:
for distinct indices `i ≠ j` and `y ∈ I`, evaluates
`fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ ↦ y) (Pi.single i 1) (Pi.single j 1)`. -/
theorem fderiv_two_bajraktarevicMean_diag_single_of_ne {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) {n : ℕ}
    {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I)
    {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ : Fin n ↦ y)
      (Pi.single i 1) (Pi.single j 1) =
      -(deriv (p i) y * p j y + p i y * deriv (p j) y) / (∑ k : Fin n, p k y) ^ 2 -
        (p i y * p j y) / (∑ k : Fin n, p k y) ^ 2 * (deriv (deriv f) y / deriv f y) := by
  let yVec : Fin n → ℝ := fun _ ↦ y
  have h1 : ∀ᶠ x in 𝓝 yVec, DifferentiableAt ℝ (bajraktarevicMean I f p) x :=
    (twiceFDerivAt_bajraktarevicMean_diag hI hf hf' hf'' (Fin.pos i) hp_pos hp_c1 hy).1
  have h1_upd : ∀ᶠ x in 𝓝 (Function.update yVec i y),
      DifferentiableAt ℝ (bajraktarevicMean I f p) x := by
    rw [Function.update_eq_self]
    exact h1
  have hs_diff : ∀ᶠ s in 𝓝 y, DifferentiableAt ℝ (bajraktarevicMean I f p)
      (Function.update yVec i s) :=
    (hasDerivAt_update yVec i y).continuousAt.eventually h1_upd
  have hev : (fun s ↦ fderiv ℝ (bajraktarevicMean I f p)
      (Function.update (fun _ : Fin n ↦ y) i s) (Pi.single j 1)) =ᶠ[𝓝 y]
      fun s ↦ deriv (fun t ↦ bajraktarevicMean I f p
        (Function.update (Function.update (fun _ ↦ y) i s) j t)) y := by
    filter_upwards [hs_diff] with s hs
    have hxj : Function.update yVec i s j = y := Function.update_of_ne hij.symm s yVec
    have hs_at : HasFDerivAt (bajraktarevicMean I f p)
        (fderiv ℝ (bajraktarevicMean I f p) (Function.update yVec i s))
        (Function.update (Function.update yVec i s) j y) := by
      rw [← hxj, Function.update_eq_self]
      exact hs.hasFDerivAt
    have hcomp : HasDerivAt
        (fun t ↦ bajraktarevicMean I f p (Function.update (Function.update yVec i s) j t))
        (fderiv ℝ (bajraktarevicMean I f p) (Function.update yVec i s) (Pi.single j 1)) y :=
      hs_at.comp_hasDerivAt y (hasDerivAt_update (Function.update yVec i s) j y)
    exact hcomp.deriv.symm
  have hd1 :=
    (hasDerivAt_fderiv_bajraktarevicMean_update hI hf hf' hf'' hp_pos hp_c1 hy i
      j).congr_of_eventuallyEq hev.symm
  have hd2 := hasDerivAt_mixed_bajraktarevicMean_slice hI hf hf' hy (hf'' y hy) hp_pos hij
    ((hp_c1 i).differentiableOn one_ne_zero) ((hp_c1 j).differentiableOn one_ne_zero)
  exact hd1.unique hd2

/-- **Second-order diagonal coordinate derivative via Fréchet derivative**:
at any diagonal point `(y, …, y)` (`y ∈ I`), gives both the diagonal (`i = j`) and
off-diagonal (`i ≠ j`) formulas for
`fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ ↦ y) (Pi.single i 1) (Pi.single j 1)`. -/
theorem fderiv_two_bajraktarevicMean_diag_single {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hf'' : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x) {n : ℕ}
    {p : Fin n → ℝ → ℝ} (hp_pos : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp_c1 : ∀ k, ContDiffOn ℝ 1 (p k) I) {y : ℝ} (hy : y ∈ I) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ (bajraktarevicMean I f p)) (fun _ : Fin n ↦ y)
      (Pi.single i 1) (Pi.single j 1) =
      if i = j then
        2 * deriv (p i) y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 +
          p i y * ((∑ k : Fin n, p k y) - p i y) / (∑ k : Fin n, p k y) ^ 2 *
            (deriv (deriv f) y / deriv f y)
      else
        -(deriv (p i) y * p j y + p i y * deriv (p j) y) / (∑ k : Fin n, p k y) ^ 2 -
          (p i y * p j y) / (∑ k : Fin n, p k y) ^ 2 * (deriv (deriv f) y / deriv f y) := by
  split_ifs with hij
  · subst hij
    exact fderiv_two_bajraktarevicMean_diag_single_self hI hf hf' hf'' hp_pos hp_c1 hy i
  · exact fderiv_two_bajraktarevicMean_diag_single_of_ne hI hf hf' hf'' hp_pos hp_c1 hy hij

end PaperLib.Real
