module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Insert

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Flux-Form Advection-Diffusion Operator and Outer Multiscale Expansion

This module develops the flux-form discrete advection-diffusion difference operator
`fluxAdvDiffOp` and the two-scale outer asymptotic expansion `outerMultiscaleAnsatz` on `ℝ`:

1. **Flux-form discrete advection-diffusion operator (`fluxAdvDiffOp`)**: defines
   `ε⁻¹ * (kPlus (s - ε) * uPrev (s - ε) - kPlus s * uCurr s) +`
   `ε⁻¹ * (kMinus (s + ε) * uNext (s + ε) - kMinus s * uCurr s) - beta s * uCurr s`
   together with its `@[simp, grind =]` zero-step, linearity, and constant-coefficient API.
2. **Two-scale outer asymptotic ansatz (`outerMultiscaleAnsatz`)**: defines
   `ε * u y + ε ^ 2 * u₁ m y` with its `@[simp, grind =]` linearity API.
3. **Outer multiscale remainder estimates and linear-rate witness**: proves
   `fluxAdvDiffOp_outer_remainder_le` (`O(ε²)` unscaled remainder) and
   `inv_mul_fluxAdvDiffOp_outer_remainder_le` (`O(ε)` rescaled remainder), isolating the
   leading-order short-scale difference stencil, the macroscale conservative advection derivative
   `∂_s((kMinus - kPlus) * u)`, and the linear sink `-beta * u`, together with the non-vacuous
   quadratic-profile linear-rate witness `outerMultiscale_linearRates_witness`.

## Main declarations

* `NumericalAnalysis.fluxAdvDiffOp`, `NumericalAnalysis.fluxAdvDiffOp_def`,
  `NumericalAnalysis.fluxAdvDiffOp_zero_step`, `NumericalAnalysis.fluxAdvDiffOp_zero`,
  `NumericalAnalysis.fluxAdvDiffOp_neg`, `NumericalAnalysis.fluxAdvDiffOp_add`,
  `NumericalAnalysis.fluxAdvDiffOp_sub`, `NumericalAnalysis.fluxAdvDiffOp_const_mul`,
  `NumericalAnalysis.fluxAdvDiffOp_const_coeff`.
* `NumericalAnalysis.outerMultiscaleAnsatz`, `NumericalAnalysis.outerMultiscaleAnsatz_def`,
  `NumericalAnalysis.outerMultiscaleAnsatz_zero_step`,
  `NumericalAnalysis.outerMultiscaleAnsatz_zero`,
  `NumericalAnalysis.outerMultiscaleAnsatz_neg`, `NumericalAnalysis.outerMultiscaleAnsatz_add`,
  `NumericalAnalysis.outerMultiscaleAnsatz_const_mul`.
* `NumericalAnalysis.fluxAdvDiffOp_outer_remainder_le`,
  `NumericalAnalysis.inv_mul_fluxAdvDiffOp_outer_remainder_le`,
  `NumericalAnalysis.outerMultiscale_linearRates_witness`.

## References

* Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi, *A multiscale
  discrete-to-continuum framework for structured population models*, arXiv:2603.15217 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

noncomputable section

/-- Flux-form discrete advection-diffusion operator with step size `ε`, forward transition rate
`kPlus`, backward transition rate `kMinus`, removal rate `beta`, and neighbor profiles
`(uPrev, uCurr, uNext)` evaluated around `s`:
`ε⁻¹ * (kPlus (s - ε) * uPrev (s - ε) - kPlus s * uCurr s) +`
`ε⁻¹ * (kMinus (s + ε) * uNext (s + ε) - kMinus s * uCurr s) - beta s * uCurr s`. -/
@[expose] def fluxAdvDiffOp (kPlus kMinus beta : ℝ → ℝ) (uPrev uCurr uNext : ℝ → ℝ)
    (ε s : ℝ) : ℝ :=
  ε⁻¹ * (kPlus (s - ε) * uPrev (s - ε) - kPlus s * uCurr s) +
    ε⁻¹ * (kMinus (s + ε) * uNext (s + ε) - kMinus s * uCurr s) - beta s * uCurr s

/-- Definitional expansion of `fluxAdvDiffOp`. -/
theorem fluxAdvDiffOp_def (kPlus kMinus beta : ℝ → ℝ) (uPrev uCurr uNext : ℝ → ℝ)
    (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta uPrev uCurr uNext ε s =
      ε⁻¹ * (kPlus (s - ε) * uPrev (s - ε) - kPlus s * uCurr s) +
        ε⁻¹ * (kMinus (s + ε) * uNext (s + ε) - kMinus s * uCurr s) - beta s * uCurr s := by rfl

/-- Evaluation of `fluxAdvDiffOp` at zero step size `ε = 0`. -/
@[simp, grind =] theorem fluxAdvDiffOp_zero_step (kPlus kMinus beta : ℝ → ℝ)
    (uPrev uCurr uNext : ℝ → ℝ) (s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta uPrev uCurr uNext 0 s = -(beta s * uCurr s) := by
  simp [fluxAdvDiffOp_def]

/-- `fluxAdvDiffOp` vanishes on zero neighbor profiles. -/
@[simp, grind =] theorem fluxAdvDiffOp_zero (kPlus kMinus beta : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta 0 0 0 ε s = 0 := by simp [fluxAdvDiffOp_def]

/-- `fluxAdvDiffOp` commutes with negation of neighbor profiles. -/
@[simp, grind =] theorem fluxAdvDiffOp_neg (kPlus kMinus beta : ℝ → ℝ)
    (uPrev uCurr uNext : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta (-uPrev) (-uCurr) (-uNext) ε s =
      -fluxAdvDiffOp kPlus kMinus beta uPrev uCurr uNext ε s := by
  simp only [fluxAdvDiffOp_def, Pi.neg_apply]; ring

/-- `fluxAdvDiffOp` is additive in neighbor profiles. -/
@[simp, grind =] theorem fluxAdvDiffOp_add (kPlus kMinus beta : ℝ → ℝ)
    (uPrev₁ uCurr₁ uNext₁ uPrev₂ uCurr₂ uNext₂ : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta (uPrev₁ + uPrev₂) (uCurr₁ + uCurr₂) (uNext₁ + uNext₂) ε s =
      fluxAdvDiffOp kPlus kMinus beta uPrev₁ uCurr₁ uNext₁ ε s +
        fluxAdvDiffOp kPlus kMinus beta uPrev₂ uCurr₂ uNext₂ ε s := by
  simp only [fluxAdvDiffOp_def, Pi.add_apply]; ring

/-- `fluxAdvDiffOp` preserves differences of neighbor profiles. -/
@[simp, grind =] theorem fluxAdvDiffOp_sub (kPlus kMinus beta : ℝ → ℝ)
    (uPrev₁ uCurr₁ uNext₁ uPrev₂ uCurr₂ uNext₂ : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta (uPrev₁ - uPrev₂) (uCurr₁ - uCurr₂) (uNext₁ - uNext₂) ε s =
      fluxAdvDiffOp kPlus kMinus beta uPrev₁ uCurr₁ uNext₁ ε s -
        fluxAdvDiffOp kPlus kMinus beta uPrev₂ uCurr₂ uNext₂ ε s := by
  simp only [fluxAdvDiffOp_def, Pi.sub_apply]; ring

/-- `fluxAdvDiffOp` commutes with scalar multiplication of neighbor profiles. -/
theorem fluxAdvDiffOp_const_mul (c : ℝ) (kPlus kMinus beta : ℝ → ℝ)
    (uPrev uCurr uNext : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp kPlus kMinus beta (fun x ↦ c * uPrev x) (fun x ↦ c * uCurr x)
        (fun x ↦ c * uNext x) ε s =
      c * fluxAdvDiffOp kPlus kMinus beta uPrev uCurr uNext ε s := by
  simp only [fluxAdvDiffOp_def]; ring

/-- Constant-coefficient specialization of `fluxAdvDiffOp`. -/
theorem fluxAdvDiffOp_const_coeff (kp km b : ℝ)
    (uPrev uCurr uNext : ℝ → ℝ) (ε s : ℝ) :
    fluxAdvDiffOp (fun _ ↦ kp) (fun _ ↦ km) (fun _ ↦ b) uPrev uCurr uNext ε s =
      ε⁻¹ * (kp * uPrev (s - ε) - kp * uCurr s) +
        ε⁻¹ * (km * uNext (s + ε) - km * uCurr s) - b * uCurr s := by rfl

/-- Two-scale outer asymptotic ansatz `ε * u y + ε ^ 2 * u₁ m y` at discrete index `m : ℤ`,
small parameter `ε`, and continuum coordinate `y`. -/
@[expose] def outerMultiscaleAnsatz (u : ℝ → ℝ) (u₁ : ℤ → ℝ → ℝ) (m : ℤ) (ε y : ℝ) : ℝ :=
  ε * u y + ε ^ 2 * u₁ m y

/-- Definitional expansion of `outerMultiscaleAnsatz`. -/
theorem outerMultiscaleAnsatz_def (u : ℝ → ℝ) (u₁ : ℤ → ℝ → ℝ) (m : ℤ) (ε y : ℝ) :
    outerMultiscaleAnsatz u u₁ m ε y = ε * u y + ε ^ 2 * u₁ m y := by rfl

/-- Evaluation of `outerMultiscaleAnsatz` at `ε = 0`. -/
@[simp, grind =] theorem outerMultiscaleAnsatz_zero_step (u : ℝ → ℝ) (u₁ : ℤ → ℝ → ℝ)
    (m : ℤ) (y : ℝ) : outerMultiscaleAnsatz u u₁ m 0 y = 0 := by simp [outerMultiscaleAnsatz_def]

/-- `outerMultiscaleAnsatz` vanishes when both profiles are zero. -/
@[simp, grind =] theorem outerMultiscaleAnsatz_zero (m : ℤ) (ε y : ℝ) :
    outerMultiscaleAnsatz 0 0 m ε y = 0 := by simp [outerMultiscaleAnsatz_def]

/-- `outerMultiscaleAnsatz` commutes with negation. -/
@[simp, grind =] theorem outerMultiscaleAnsatz_neg (u : ℝ → ℝ) (u₁ : ℤ → ℝ → ℝ) (m : ℤ) (ε y : ℝ) :
    outerMultiscaleAnsatz (-u) (-u₁) m ε y = -outerMultiscaleAnsatz u u₁ m ε y := by
  simp only [outerMultiscaleAnsatz_def, Pi.neg_apply]; ring

/-- `outerMultiscaleAnsatz` is additive in `(u, u₁)`. -/
@[simp, grind =] theorem outerMultiscaleAnsatz_add (u v : ℝ → ℝ) (u₁ v₁ : ℤ → ℝ → ℝ)
    (m : ℤ) (ε y : ℝ) : outerMultiscaleAnsatz (u + v) (u₁ + v₁) m ε y =
      outerMultiscaleAnsatz u u₁ m ε y + outerMultiscaleAnsatz v v₁ m ε y := by
  simp only [outerMultiscaleAnsatz_def, Pi.add_apply]; ring

/-- `outerMultiscaleAnsatz` commutes with scalar multiplication. -/
theorem outerMultiscaleAnsatz_const_mul (c : ℝ) (u : ℝ → ℝ) (u₁ : ℤ → ℝ → ℝ)
    (m : ℤ) (ε y : ℝ) : outerMultiscaleAnsatz (fun x ↦ c * u x) (fun k x ↦ c * u₁ k x) m ε y =
      c * outerMultiscaleAnsatz u u₁ m ε y := by
  simp only [outerMultiscaleAnsatz_def]; ring

private lemma deriv_mul_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : ℝ) :
    deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x :=
  ((hf.differentiable one_ne_zero x).hasDerivAt.mul
    (hg.differentiable one_ne_zero x).hasDerivAt).deriv

private lemma deriv2_mul_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv^[2] (fun y ↦ f y * g y) x =
      deriv^[2] f x * g x + 2 * deriv f x * deriv g x + f x * deriv^[2] g x := by
  have h1 : deriv (fun y ↦ f y * g y) = deriv f * g + f * deriv g :=
    funext (deriv_mul_of_contDiff hf.of_succ hg.of_succ)
  have hdf : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hdg : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hd1 := ((hdf.differentiable one_ne_zero x).hasDerivAt.mul
    (hg.of_succ.differentiable one_ne_zero x).hasDerivAt).add
    ((hf.of_succ.differentiable one_ne_zero x).hasDerivAt.mul
      (hdg.differentiable one_ne_zero x).hasDerivAt)
  change deriv (deriv (fun y ↦ f y * g y)) x = _
  rw [h1, hd1.deriv]
  change deriv^[2] f x * g x + deriv f x * deriv g x +
    (deriv f x * deriv g x + f x * deriv^[2] g x) = _
  ring

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  calc |a + b + c + d + e| ≤ |a + b + c + d| + |e| := abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |e| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| + |e| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| := by gcongr; exact abs_add_le _ _

private lemma abs_deriv_mul_le {f g : ℝ → ℝ} {x M : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hM : 0 ≤ M)
    (hf_bd : ∀ j ≤ 1, |deriv^[j] f x| ≤ M) (hg_bd : ∀ j ≤ 1, |deriv^[j] g x| ≤ M) :
    |deriv (fun y ↦ f y * g y) x| ≤ 2 * M ^ 2 := by
  rw [deriv_mul_of_contDiff hf hg x]
  have hf0 : |f x| ≤ M := by simpa using hf_bd 0 (by norm_num)
  have hf1 : |deriv f x| ≤ M := by simpa using hf_bd 1 (by norm_num)
  have hg0 : |g x| ≤ M := by simpa using hg_bd 0 (by norm_num)
  have hg1 : |deriv g x| ≤ M := by simpa using hg_bd 1 (by norm_num)
  calc |deriv f x * g x + f x * deriv g x|
      ≤ |deriv f x| * |g x| + |f x| * |deriv g x| := by
        simpa [abs_mul] using abs_add_le (deriv f x * g x) (f x * deriv g x)
    _ ≤ M * M + M * M := by gcongr
    _ = 2 * M ^ 2 := by ring

private lemma abs_deriv2_mul_le {f g : ℝ → ℝ} {x M : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hM : 0 ≤ M)
    (hf_bd : ∀ j ≤ 2, |deriv^[j] f x| ≤ M) (hg_bd : ∀ j ≤ 2, |deriv^[j] g x| ≤ M) :
    |deriv^[2] (fun y ↦ f y * g y) x| ≤ 4 * M ^ 2 := by
  rw [deriv2_mul_of_contDiff hf hg x]
  have hf0 : |f x| ≤ M := by simpa using hf_bd 0 (by norm_num)
  have hf1 : |deriv f x| ≤ M := by simpa using hf_bd 1 (by norm_num)
  have hf2 : |deriv^[2] f x| ≤ M := hf_bd 2 (by norm_num)
  have hg0 : |g x| ≤ M := by simpa using hg_bd 0 (by norm_num)
  have hg1 : |deriv g x| ≤ M := by simpa using hg_bd 1 (by norm_num)
  have hg2 : |deriv^[2] g x| ≤ M := hg_bd 2 (by norm_num)
  calc |deriv^[2] f x * g x + 2 * deriv f x * deriv g x + f x * deriv^[2] g x|
      ≤ |deriv^[2] f x * g x + 2 * deriv f x * deriv g x| + |f x * deriv^[2] g x| :=
        abs_add_le _ _
    _ ≤ (|deriv^[2] f x * g x| + |2 * deriv f x * deriv g x|) + |f x * deriv^[2] g x| := by
        gcongr; exact abs_add_le _ _
    _ = |deriv^[2] f x| * |g x| + 2 * |deriv f x| * |deriv g x| + |f x| * |deriv^[2] g x| := by
        simp [abs_mul]
    _ ≤ M * M + 2 * M * M + M * M := by gcongr
    _ = 4 * M ^ 2 := by ring

/-- Outer two-scale expansion remainder bound for `fluxAdvDiffOp`: evaluating `fluxAdvDiffOp` on
`outerMultiscaleAnsatz u u₁ m ε` for `m ∈ {n - 1, n, n + 1}` matches
`ε * ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s + kPlus s * u₁ (n - 1) s) +`
`deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s)`
up to `9 * M ^ 2 * ε ^ 2` for all `0 < ε ≤ r`. -/
theorem fluxAdvDiffOp_outer_remainder_le
    {kPlus kMinus beta u : ℝ → ℝ} {u₁ : ℤ → ℝ → ℝ}
    {n : ℤ} {s r M ε : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hε₀ : 0 < ε) (hεr : ε ≤ r)
    (hkPlus : ContDiff ℝ 2 kPlus)
    (hkPlus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] kPlus y| ≤ M)
    (hkMinus : ContDiff ℝ 2 kMinus)
    (hkMinus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] kMinus y| ≤ M)
    (hu : ContDiff ℝ 2 u)
    (hu_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] u y| ≤ M)
    (hu₁ : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ), ContDiff ℝ 1 (u₁ m))
    (hu₁_bd : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ),
      ∀ j ≤ 1, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (u₁ m) y| ≤ M)
    (hbeta : |beta s| ≤ M) :
    |fluxAdvDiffOp kPlus kMinus beta
        (outerMultiscaleAnsatz u u₁ (n - 1) ε)
        (outerMultiscaleAnsatz u u₁ n ε)
        (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
      ε * ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
          kPlus s * u₁ (n - 1) s) +
        deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s)| ≤
      9 * M ^ 2 * ε ^ 2 := by
  have hε_ne : ε ≠ 0 := hε₀.ne'
  have hFPlus_bd : ∀ y ∈ Set.Icc (s - r) (s + r),
      |deriv^[2] (fun z ↦ kPlus z * u z) y| ≤ 4 * M ^ 2 := fun y hy ↦
    abs_deriv2_mul_le hkPlus hu hM (fun j hj ↦ hkPlus_bd j hj y hy) (fun j hj ↦ hu_bd j hj y hy)
  have hFMinus_bd : ∀ y ∈ Set.Icc (s - r) (s + r),
      |deriv^[2] (fun z ↦ kMinus z * u z) y| ≤ 4 * M ^ 2 := fun y hy ↦
    abs_deriv2_mul_le hkMinus hu hM (fun j hj ↦ hkMinus_bd j hj y hy) (fun j hj ↦ hu_bd j hj y hy)
  have hT1 := abs_sub_taylor_order_one_le (hkPlus.mul hu) hFPlus_bd hr.le
    (h := -ε) (by rwa [abs_neg, abs_of_pos hε₀])
  have hT2 := abs_sub_taylor_order_one_le (hkMinus.mul hu) hFMinus_bd hr.le
    (h := ε) (by rwa [abs_of_pos hε₀])
  rw [← sub_eq_add_neg, neg_sq] at hT1
  have hm_prev : n - 1 ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hm_curr : n ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hm_next : n + 1 ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hGPlus_bd : ∀ y ∈ Set.Icc (s - r) (s + r),
      |deriv (fun z ↦ kPlus z * u₁ (n - 1) z) y| ≤ 2 * M ^ 2 := fun y hy ↦
    abs_deriv_mul_le hkPlus.of_succ (hu₁ (n - 1) hm_prev) hM
      (fun j hj ↦ hkPlus_bd j (by omega) y hy) (fun j hj ↦ hu₁_bd (n - 1) hm_prev j hj y hy)
  have hGMinus_bd : ∀ y ∈ Set.Icc (s - r) (s + r),
      |deriv (fun z ↦ kMinus z * u₁ (n + 1) z) y| ≤ 2 * M ^ 2 := fun y hy ↦
    abs_deriv_mul_le hkMinus.of_succ (hu₁ (n + 1) hm_next) hM
      (fun j hj ↦ hkMinus_bd j (by omega) y hy) (fun j hj ↦ hu₁_bd (n + 1) hm_next j hj y hy)
  have hT3 := abs_sub_taylor_order_zero_le (hkPlus.of_succ.mul (hu₁ (n - 1) hm_prev)) hGPlus_bd
    hr.le (h := -ε) (by rwa [abs_neg, abs_of_pos hε₀])
  have hT4 := abs_sub_taylor_order_zero_le (hkMinus.of_succ.mul (hu₁ (n + 1) hm_next)) hGMinus_bd
    hr.le (h := ε) (by rwa [abs_of_pos hε₀])
  rw [← sub_eq_add_neg, abs_neg, abs_of_pos hε₀] at hT3
  rw [abs_of_pos hε₀] at hT4
  have hs_mem : s ∈ Set.Icc (s - r) (s + r) := ⟨by linarith, by linarith⟩
  have hu₁n_bd : |u₁ n s| ≤ M := by simpa using hu₁_bd n hm_curr 0 (by norm_num) s hs_mem
  have hT5 : |beta s * u₁ n s| ≤ M ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (beta s), abs_nonneg (u₁ n s)]
  have hderiv_sub :
      deriv (fun y ↦ (kMinus y - kPlus y) * u y) s =
        deriv (fun y ↦ kMinus y * u y) s - deriv (fun y ↦ kPlus y * u y) s := by
    have hfun : (fun y ↦ (kMinus y - kPlus y) * u y) =
        fun y ↦ kMinus y * u y - kPlus y * u y := by ext y; ring
    rw [hfun]
    exact deriv_sub ((hkMinus.mul hu).differentiable (by norm_num) s)
      ((hkPlus.mul hu).differentiable (by norm_num) s)
  have hsplit :
      fluxAdvDiffOp kPlus kMinus beta
          (outerMultiscaleAnsatz u u₁ (n - 1) ε)
          (outerMultiscaleAnsatz u u₁ n ε)
          (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
        ε * ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
            kPlus s * u₁ (n - 1) s) +
          deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s) =
        (kPlus (s - ε) * u (s - ε) - (kPlus s * u s + (-ε) * deriv (fun y ↦ kPlus y * u y) s)) +
        (kMinus (s + ε) * u (s + ε) - (kMinus s * u s + ε * deriv (fun y ↦ kMinus y * u y) s)) +
        ε * (kPlus (s - ε) * u₁ (n - 1) (s - ε) - kPlus s * u₁ (n - 1) s) +
        ε * (kMinus (s + ε) * u₁ (n + 1) (s + ε) - kMinus s * u₁ (n + 1) s) -
        ε ^ 2 * (beta s * u₁ n s) := by
    rw [fluxAdvDiffOp_def, hderiv_sub]
    simp only [outerMultiscaleAnsatz_def]
    field_simp; ring
  have htri5 : ∀ p q r₁ s₁ t : ℝ, |p + q + r₁ + s₁ - t| ≤ |p| + |q| + |r₁| + |s₁| + |t| := by
    intro p q r₁ s₁ t
    have h5 := abs_add5_le p q r₁ s₁ 0
    simp only [add_zero, abs_zero] at h5
    linarith [abs_sub (p + q + r₁ + s₁) t, h5]
  rw [hsplit]
  refine (htri5 _ _ _ _ _).trans ?_
  simp only [abs_mul, abs_of_pos hε₀, abs_of_pos (sq_pos_of_pos hε₀)]
  calc |kPlus (s - ε) * u (s - ε) - (kPlus s * u s + (-ε) * deriv (fun y ↦ kPlus y * u y) s)| +
          |kMinus (s + ε) * u (s + ε) - (kMinus s * u s + ε * deriv (fun y ↦ kMinus y * u y) s)| +
          ε * |kPlus (s - ε) * u₁ (n - 1) (s - ε) - kPlus s * u₁ (n - 1) s| +
          ε * |kMinus (s + ε) * u₁ (n + 1) (s + ε) - kMinus s * u₁ (n + 1) s| +
          ε ^ 2 * (|beta s| * |u₁ n s|)
      ≤ 4 * M ^ 2 * ε ^ 2 / 2 + 4 * M ^ 2 * ε ^ 2 / 2 +
          ε * (2 * M ^ 2 * ε) + ε * (2 * M ^ 2 * ε) + ε ^ 2 * (M * M) := by gcongr
    _ = 9 * M ^ 2 * ε ^ 2 := by ring

/-- Rescaled `O(ε)` outer two-scale expansion remainder bound for `ε⁻¹ * fluxAdvDiffOp`. -/
theorem inv_mul_fluxAdvDiffOp_outer_remainder_le
    {kPlus kMinus beta u : ℝ → ℝ} {u₁ : ℤ → ℝ → ℝ}
    {n : ℤ} {s r M ε : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hε₀ : 0 < ε) (hεr : ε ≤ r)
    (hkPlus : ContDiff ℝ 2 kPlus)
    (hkPlus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] kPlus y| ≤ M)
    (hkMinus : ContDiff ℝ 2 kMinus)
    (hkMinus_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] kMinus y| ≤ M)
    (hu : ContDiff ℝ 2 u)
    (hu_bd : ∀ j ≤ 2, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] u y| ≤ M)
    (hu₁ : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ), ContDiff ℝ 1 (u₁ m))
    (hu₁_bd : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ),
      ∀ j ≤ 1, ∀ y ∈ Set.Icc (s - r) (s + r), |deriv^[j] (u₁ m) y| ≤ M)
    (hbeta : |beta s| ≤ M) :
    |ε⁻¹ * fluxAdvDiffOp kPlus kMinus beta
        (outerMultiscaleAnsatz u u₁ (n - 1) ε)
        (outerMultiscaleAnsatz u u₁ n ε)
        (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
      ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
          kPlus s * u₁ (n - 1) s) +
        deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s)| ≤
      9 * M ^ 2 * ε := by
  have hmain := fluxAdvDiffOp_outer_remainder_le hM hr hε₀ hεr hkPlus hkPlus_bd
    hkMinus hkMinus_bd hu hu_bd hu₁ hu₁_bd hbeta
  have hε_ne : ε ≠ 0 := hε₀.ne'
  have heq :
      ε⁻¹ * fluxAdvDiffOp kPlus kMinus beta
          (outerMultiscaleAnsatz u u₁ (n - 1) ε)
          (outerMultiscaleAnsatz u u₁ n ε)
          (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
        ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
            kPlus s * u₁ (n - 1) s) +
          deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s) =
        (fluxAdvDiffOp kPlus kMinus beta
            (outerMultiscaleAnsatz u u₁ (n - 1) ε)
            (outerMultiscaleAnsatz u u₁ n ε)
            (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
          ε * ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
              kPlus s * u₁ (n - 1) s) +
            deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s)) / ε := by
    field_simp
  rw [heq, abs_div, abs_of_pos hε₀]
  calc
    |fluxAdvDiffOp kPlus kMinus beta
        (outerMultiscaleAnsatz u u₁ (n - 1) ε)
        (outerMultiscaleAnsatz u u₁ n ε)
        (outerMultiscaleAnsatz u u₁ (n + 1) ε) ε s -
      ε * ((kMinus s * u₁ (n + 1) s - (kPlus s + kMinus s) * u₁ n s +
          kPlus s * u₁ (n - 1) s) +
        deriv (fun y ↦ (kMinus y - kPlus y) * u y) s - beta s * u s)| / ε
      ≤ (9 * M ^ 2 * ε ^ 2) / ε := div_le_div_of_nonneg_right hmain hε₀.le
    _ = 9 * M ^ 2 * ε := by field_simp

private lemma iteratedDeriv_const_succ (m : ℕ) (c z : ℝ) :
    deriv^[m + 1] (fun _ : ℝ ↦ c) z = 0 := by
  induction m generalizing z with
  | zero => exact deriv_const z c
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show deriv^[k + 1] (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext ih, deriv_const]

private lemma abs_iteratedDeriv_affine_le (n : ℕ) (f : ℝ → ℝ) (a b u v M : ℝ)
    (hf : f = fun z ↦ a + b * z)
    (h0 : ∀ y ∈ Set.Icc u v, |a + b * y| ≤ M) (h1 : |b| ≤ M) (hM : 0 ≤ M) :
    ∀ j ≤ n, ∀ y ∈ Set.Icc u v, |deriv^[j] f y| ≤ M := by
  subst hf
  have hd : deriv (fun z : ℝ ↦ a + b * z) = fun _ ↦ b := by ext z; simp
  intro j _ y hy
  match j with
  | 0 => exact h0 y hy
  | 1 => simpa [hd] using h1
  | m + 2 =>
    rw [show m + 2 = (m + 1) + 1 from rfl, Function.iterate_add_apply, Function.iterate_one, hd,
      iteratedDeriv_const_succ, abs_zero]
    exact hM

private lemma abs_iteratedDeriv_const_le (n : ℕ) (c M : ℝ) (hc : |c| ≤ M) (hM : 0 ≤ M) :
    ∀ j ≤ n, ∀ y : ℝ, |deriv^[j] (fun _ : ℝ ↦ c) y| ≤ M := by
  intro j _ y
  match j with
  | 0 => exact hc
  | k + 1 => rw [iteratedDeriv_const_succ, abs_zero]; exact hM

private lemma abs_iteratedDeriv_sq_add_le (n : ℕ) (f : ℝ → ℝ) (c u v M : ℝ)
    (hf : f = fun z ↦ z ^ 2 + c) (h0 : ∀ y ∈ Set.Icc u v, |y ^ 2 + c| ≤ M)
    (h1 : ∀ y ∈ Set.Icc u v, |2 * y| ≤ M) (h2 : 2 ≤ M) :
    ∀ j ≤ n, ∀ y ∈ Set.Icc u v, |deriv^[j] f y| ≤ M := by
  subst hf
  have hd : deriv (fun z : ℝ ↦ z ^ 2 + c) = fun z ↦ 2 * z := by ext z; simp
  have hd2 : deriv^[2] (fun z : ℝ ↦ z ^ 2 + c) = fun _ ↦ 2 := by
    ext z; change deriv (deriv (fun w : ℝ ↦ w ^ 2 + c)) z = 2; rw [hd]; simp
  intro j _ y hy
  match j with
  | 0 => exact h0 y hy
  | 1 => simpa [hd] using h1 y hy
  | 2 => rw [hd2, abs_of_pos (by norm_num)]; exact h2
  | p + 3 =>
    rw [show p + 3 = (p + 1) + 2 from rfl, Function.iterate_add_apply, hd2,
      iteratedDeriv_const_succ, abs_zero]
    exact (by norm_num : (0 : ℝ) ≤ 2).trans h2

/-- Non-vacuous outer multiscale benchmark witness on linear transition rates
`kPlus y = 1 - y`, `kMinus y = y / 2`, constant removal `beta y = 1`, quadratic leading profile
`u y = y ^ 2`, and zero first-order corrector `u₁ = 0` at `s = 1 / 2`: for `0 < ε ≤ 1 / 2`,
the rescaled operator differs from `deriv (fun y ↦ (y / 2 - (1 - y)) * y ^ 2) (1 / 2) - 1 / 4`
by at most `36 * ε`. -/
theorem outerMultiscale_linearRates_witness {ε : ℝ} (hε₀ : 0 < ε) (hεr : ε ≤ 1 / 2) :
    |ε⁻¹ * fluxAdvDiffOp (fun y ↦ 1 - y) (fun y ↦ y / 2) (fun _ ↦ 1)
        (outerMultiscaleAnsatz (fun y ↦ y ^ 2) 0 0 ε)
        (outerMultiscaleAnsatz (fun y ↦ y ^ 2) 0 1 ε)
        (outerMultiscaleAnsatz (fun y ↦ y ^ 2) 0 2 ε) ε (1 / 2) -
      (deriv (fun y : ℝ ↦ (y / 2 - (1 - y)) * y ^ 2) (1 / 2) - 1 * (1 / 2 : ℝ) ^ 2)| ≤
      36 * ε := by
  have hu_bd := abs_iteratedDeriv_sq_add_le 2 (fun z : ℝ ↦ z ^ 2) 0 0 1 2
    (by ext z; ring) (fun y hy ↦ by rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2])
    (fun y hy ↦ by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]) le_rfl
  have hsub : Set.Icc ((1 / 2 : ℝ) - 1 / 2) (1 / 2 + 1 / 2) = Set.Icc (0 : ℝ) 1 := by
    congr 1 <;> ring
  have hkP_bd := abs_iteratedDeriv_affine_le 2 (fun z : ℝ ↦ 1 - z) 1 (-1) 0 1 2 (by ext z; ring)
    (fun y hy ↦ by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]) (by norm_num) (by norm_num)
  have hkM_bd := abs_iteratedDeriv_affine_le 2 (fun z : ℝ ↦ z / 2) 0 (1 / 2) 0 1 2 (by ext z; ring)
    (fun y hy ↦ by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]) (by norm_num) (by norm_num)
  have hmain := inv_mul_fluxAdvDiffOp_outer_remainder_le
    (kPlus := fun y ↦ 1 - y) (kMinus := fun y ↦ y / 2) (beta := fun _ ↦ 1)
    (u := fun y ↦ y ^ 2) (u₁ := 0) (n := (1 : ℤ))
    (s := 1 / 2) (r := 1 / 2) (M := 2) (by norm_num) (by norm_num) hε₀ hεr
    (contDiff_const.sub contDiff_id) (fun j hj y hy ↦ hkP_bd j hj y (hsub ▸ hy))
    (contDiff_id.div_const 2) (fun j hj y hy ↦ hkM_bd j hj y (hsub ▸ hy))
    (contDiff_id.pow 2) (fun j hj y hy ↦ hu_bd j hj y (hsub ▸ hy)) (fun _ _ ↦ contDiff_const)
    (fun _ _ j hj y _ ↦ abs_iteratedDeriv_const_le 1 0 2 (by norm_num) (by norm_num) j hj y)
    (by norm_num)
  simpa [show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl,
    (by norm_num : 9 * (2 : ℝ) ^ 2 * ε = 36 * ε)] using hmain

end

end NumericalAnalysis
