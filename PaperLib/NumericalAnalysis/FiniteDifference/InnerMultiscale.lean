module

public import PaperLib.NumericalAnalysis.FiniteDifference.OuterMultiscale
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Insert

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Moving-Frame Inner Multiscale Expansions for Flux-Form Difference Operators

This module develops the moving-frame three-term inner multiscale ansatz `innerMultiscaleAnsatz`
on `ℝ` and proves quantitative `O(√ε)` remainder bounds for `fluxAdvDiffOp`:

1. **Moving-frame inner multiscale ansatz (`innerMultiscaleAnsatz`)**: defines
   `W ((y - x₀) / √ε) + √ε * WHalf ((y - x₀) / √ε) + ε * w₁ m ((y - x₀) / √ε)` together with
   its `@[simp, grind =]` evaluation and linearity API.
2. **Moving-frame inner diffusive remainder estimates**: proves `fluxAdvDiffOp_inner_remainder_le`
   (`O(√ε)` accuracy in the inner coordinate `ξ = (s - x₀) / √ε` along a frame moving at speed
   `v`), together with the distinguished stagnation-point reduction
   `fluxAdvDiffOp_stagnation_inner_remainder_le` (`kMinus x₀ = kPlus x₀`, `v = 0`, recovering the
   stationary Fokker–Planck operator) and moving-wavefront reduction
   `fluxAdvDiffOp_wavefront_inner_remainder_le` (`v = kPlus x₀ - kMinus x₀`).
3. **Non-vacuous linear-rate benchmark witness**: `innerMultiscale_linearRates_witness` verifies
   the moving-frame remainder bound on affine rates `kPlus y = 1 - y`, `kMinus y = y / 2`,
   quadratic inner profile `W z = z ^ 2 + 1`, linear corrector `WHalf z = z`, and index-dependent
   short-scale corrector `w₁ m z = (m : ℝ) / 2`.

## Main declarations

* `NumericalAnalysis.innerMultiscaleAnsatz`, `NumericalAnalysis.innerMultiscaleAnsatz_def`,
  `NumericalAnalysis.innerMultiscaleAnsatz_zero`, `NumericalAnalysis.innerMultiscaleAnsatz_self`,
  `NumericalAnalysis.innerMultiscaleAnsatz_neg`, `NumericalAnalysis.innerMultiscaleAnsatz_add`.
* `NumericalAnalysis.fluxAdvDiffOp_inner_remainder_le`,
  `NumericalAnalysis.fluxAdvDiffOp_stagnation_inner_remainder_le`,
  `NumericalAnalysis.fluxAdvDiffOp_wavefront_inner_remainder_le`,
  `NumericalAnalysis.innerMultiscale_linearRates_witness`.

## References

* Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi, *A multiscale
  discrete-to-continuum framework for structured population models*, arXiv:2603.15217 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

noncomputable section

/-- Moving-frame three-term inner multiscale ansatz around `x₀` with inner scale `δ = √ε`:
`W ((y - x₀) / δ) + δ * WHalf ((y - x₀) / δ) + ε * w₁ m ((y - x₀) / δ)`. -/
@[expose] def innerMultiscaleAnsatz (W WHalf : ℝ → ℝ) (w₁ : ℤ → ℝ → ℝ)
    (x₀ ε : ℝ) (m : ℤ) (y : ℝ) : ℝ :=
  W ((y - x₀) / Real.sqrt ε) + Real.sqrt ε * WHalf ((y - x₀) / Real.sqrt ε) +
    ε * w₁ m ((y - x₀) / Real.sqrt ε)

/-- Definitional expansion of `innerMultiscaleAnsatz`. -/
theorem innerMultiscaleAnsatz_def (W WHalf : ℝ → ℝ) (w₁ : ℤ → ℝ → ℝ)
    (x₀ ε : ℝ) (m : ℤ) (y : ℝ) : innerMultiscaleAnsatz W WHalf w₁ x₀ ε m y =
      W ((y - x₀) / Real.sqrt ε) + Real.sqrt ε * WHalf ((y - x₀) / Real.sqrt ε) +
        ε * w₁ m ((y - x₀) / Real.sqrt ε) := by rfl

/-- `innerMultiscaleAnsatz` vanishes when all three profile components are zero. -/
@[simp, grind =] theorem innerMultiscaleAnsatz_zero (x₀ ε : ℝ) (m : ℤ) (y : ℝ) :
    innerMultiscaleAnsatz 0 0 0 x₀ ε m y = 0 := by simp [innerMultiscaleAnsatz_def]

/-- Evaluation of `innerMultiscaleAnsatz` at the center `y = x₀`. -/
@[simp, grind =] theorem innerMultiscaleAnsatz_self (W WHalf : ℝ → ℝ) (w₁ : ℤ → ℝ → ℝ)
    (x₀ ε : ℝ) (m : ℤ) : innerMultiscaleAnsatz W WHalf w₁ x₀ ε m x₀ =
      W 0 + Real.sqrt ε * WHalf 0 + ε * w₁ m 0 := by simp [innerMultiscaleAnsatz_def]

/-- `innerMultiscaleAnsatz` commutes with negation. -/
@[simp, grind =] theorem innerMultiscaleAnsatz_neg (W WHalf : ℝ → ℝ) (w₁ : ℤ → ℝ → ℝ)
    (x₀ ε : ℝ) (m : ℤ) (y : ℝ) : innerMultiscaleAnsatz (-W) (-WHalf) (-w₁) x₀ ε m y =
      -innerMultiscaleAnsatz W WHalf w₁ x₀ ε m y := by
  simp only [innerMultiscaleAnsatz_def, Pi.neg_apply]; ring

/-- `innerMultiscaleAnsatz` is additive in `(W, WHalf, w₁)`. -/
@[simp, grind =] theorem innerMultiscaleAnsatz_add (W₁ W₂ WH₁ WH₂ : ℝ → ℝ) (u₁ u₂ : ℤ → ℝ → ℝ)
    (x₀ ε : ℝ) (m : ℤ) (y : ℝ) : innerMultiscaleAnsatz (W₁ + W₂) (WH₁ + WH₂) (u₁ + u₂) x₀ ε m y =
      innerMultiscaleAnsatz W₁ WH₁ u₁ x₀ ε m y + innerMultiscaleAnsatz W₂ WH₂ u₂ x₀ ε m y := by
  simp only [innerMultiscaleAnsatz_def, Pi.add_apply]; ring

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

private lemma deriv3_mul_of_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : ℝ) :
    deriv^[3] (fun y ↦ f y * g y) x =
      deriv^[3] f x * g x + 3 * deriv^[2] f x * deriv g x +
        3 * deriv f x * deriv^[2] g x + f x * deriv^[3] g x := by
  have h2 : deriv^[2] (fun y ↦ f y * g y) =
      deriv^[2] f * g + (fun y ↦ 2 * deriv f y) * deriv g + f * deriv^[2] g :=
    funext (deriv2_mul_of_contDiff hf.of_succ hg.of_succ)
  have hdf : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2
  have hdg : ContDiff ℝ 2 (deriv g) := ((contDiff_succ_iff_deriv (n := 2)).mp hg).2.2
  have hd2f : ContDiff ℝ 1 (deriv^[2] f) := ((contDiff_succ_iff_deriv (n := 1)).mp hdf).2.2
  have hd2g : ContDiff ℝ 1 (deriv^[2] g) := ((contDiff_succ_iff_deriv (n := 1)).mp hdg).2.2
  have hd :=
    (((hd2f.differentiable one_ne_zero x).hasDerivAt.mul
      (hg.of_succ.of_succ.differentiable one_ne_zero x).hasDerivAt).add
      (((hdf.of_succ.differentiable one_ne_zero x).hasDerivAt.const_mul 2).mul
        (hdg.of_succ.differentiable one_ne_zero x).hasDerivAt)).add
      ((hf.of_succ.of_succ.differentiable one_ne_zero x).hasDerivAt.mul
        (hd2g.differentiable one_ne_zero x).hasDerivAt)
  change deriv (deriv^[2] (fun y ↦ f y * g y)) x = _
  rw [h2, hd.deriv]
  change (deriv^[3] f x * g x + deriv^[2] f x * deriv g x +
    (2 * deriv^[2] f x * deriv g x + 2 * deriv f x * deriv^[2] g x)) +
    (deriv f x * deriv^[2] g x + f x * deriv^[3] g x) = _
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

private lemma abs_deriv3_mul_le {f g : ℝ → ℝ} {x M : ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (hM : 0 ≤ M)
    (hf_bd : ∀ j ≤ 3, |deriv^[j] f x| ≤ M) (hg_bd : ∀ j ≤ 3, |deriv^[j] g x| ≤ M) :
    |deriv^[3] (fun y ↦ f y * g y) x| ≤ 8 * M ^ 2 := by
  rw [deriv3_mul_of_contDiff hf hg x]
  have hf0 : |f x| ≤ M := by simpa using hf_bd 0 (by norm_num)
  have hf1 : |deriv f x| ≤ M := by simpa using hf_bd 1 (by norm_num)
  have hf2 : |deriv^[2] f x| ≤ M := hf_bd 2 (by norm_num)
  have hf3 : |deriv^[3] f x| ≤ M := hf_bd 3 (by norm_num)
  have hg0 : |g x| ≤ M := by simpa using hg_bd 0 (by norm_num)
  have hg1 : |deriv g x| ≤ M := by simpa using hg_bd 1 (by norm_num)
  have hg2 : |deriv^[2] g x| ≤ M := hg_bd 2 (by norm_num)
  have hg3 : |deriv^[3] g x| ≤ M := hg_bd 3 (by norm_num)
  calc |deriv^[3] f x * g x + 3 * deriv^[2] f x * deriv g x +
          3 * deriv f x * deriv^[2] g x + f x * deriv^[3] g x|
      ≤ |deriv^[3] f x * g x + 3 * deriv^[2] f x * deriv g x +
          3 * deriv f x * deriv^[2] g x| + |f x * deriv^[3] g x| := abs_add_le _ _
    _ ≤ (|deriv^[3] f x * g x + 3 * deriv^[2] f x * deriv g x| +
          |3 * deriv f x * deriv^[2] g x|) + |f x * deriv^[3] g x| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((|deriv^[3] f x * g x| + |3 * deriv^[2] f x * deriv g x|) +
          |3 * deriv f x * deriv^[2] g x|) + |f x * deriv^[3] g x| := by
        gcongr; exact abs_add_le _ _
    _ = |deriv^[3] f x| * |g x| + 3 * |deriv^[2] f x| * |deriv g x| +
          3 * |deriv f x| * |deriv^[2] g x| + |f x| * |deriv^[3] g x| := by
        simp [abs_mul]
    _ ≤ M * M + 3 * M * M + 3 * M * M + M * M := by gcongr
    _ = 8 * M ^ 2 := by ring

private lemma contDiff_comp_affine {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (x₀ δ : ℝ) :
    ContDiff ℝ n (fun z ↦ f (x₀ + δ * z)) :=
  hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma deriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x₀ δ z : ℝ) :
    deriv (fun y ↦ f (x₀ + δ * y)) z = δ * deriv f (x₀ + δ * z) := by
  have haff : HasDerivAt (fun y : ℝ ↦ x₀ + δ * y) (0 + δ * 1) z :=
    (hasDerivAt_const z x₀).add ((hasDerivAt_id z).const_mul δ)
  rw [zero_add, mul_one] at haff
  simpa [Function.comp_def, mul_comm] using
    ((hf.differentiable one_ne_zero (x₀ + δ * z)).hasDerivAt.comp z haff).deriv

private lemma deriv2_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x₀ δ z : ℝ) :
    deriv^[2] (fun y ↦ f (x₀ + δ * y)) z = δ ^ 2 * deriv^[2] f (x₀ + δ * z) := by
  have h1 : deriv (fun y ↦ f (x₀ + δ * y)) = fun y ↦ δ * deriv f (x₀ + δ * y) :=
    funext (deriv_comp_affine hf.of_succ x₀ δ)
  have hdf : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  change deriv (deriv (fun y ↦ f (x₀ + δ * y))) z = _
  rw [h1, deriv_const_mul _ ((contDiff_comp_affine hdf x₀ δ).differentiable one_ne_zero z),
    deriv_comp_affine hdf x₀ δ z]
  change δ * (δ * deriv^[2] f (x₀ + δ * z)) = _; ring

private lemma deriv3_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x₀ δ z : ℝ) :
    deriv^[3] (fun y ↦ f (x₀ + δ * y)) z = δ ^ 3 * deriv^[3] f (x₀ + δ * z) := by
  have h2 : deriv^[2] (fun y ↦ f (x₀ + δ * y)) =
      fun y ↦ δ ^ 2 * deriv^[2] f (x₀ + δ * y) :=
    funext (deriv2_comp_affine hf.of_succ x₀ δ)
  have hdf : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2
  have hd2f : ContDiff ℝ 1 (deriv^[2] f) := ((contDiff_succ_iff_deriv (n := 1)).mp hdf).2.2
  change deriv (deriv^[2] (fun y ↦ f (x₀ + δ * y))) z = _
  rw [h2, deriv_const_mul _ ((contDiff_comp_affine hd2f x₀ δ).differentiable one_ne_zero z),
    deriv_comp_affine hd2f x₀ δ z]
  change δ ^ 2 * (δ * deriv^[3] f (x₀ + δ * z)) = _; ring

private lemma abs_deriv_comp_affine_le {f : ℝ → ℝ} {x₀ δ ξ R M : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hf_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] f y| ≤ M)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hR : δ * (|ξ| + 1) ≤ R)
    {z : ℝ} (hz : z ∈ Set.Icc (ξ - 1) (ξ + 1)) :
    ∀ j ≤ 3, |deriv^[j] (fun y ↦ f (x₀ + δ * y)) z| ≤ M := by
  have hz_abs : |z| ≤ |ξ| + 1 := by
    have h1 : |z - ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    calc |z| = |(z - ξ) + ξ| := by ring_nf
      _ ≤ |z - ξ| + |ξ| := abs_add_le _ _
      _ ≤ |ξ| + 1 := by linarith
  have hy_mem : x₀ + δ * z ∈ Set.Icc (x₀ - R) (x₀ + R) := by
    have hstep : |δ * z| ≤ R := by
      rw [abs_mul, abs_of_nonneg hδ₀]
      exact (mul_le_mul_of_nonneg_left hz_abs hδ₀).trans hR
    exact ⟨by linarith [(abs_le.mp hstep).1], by linarith [(abs_le.mp hstep).2]⟩
  intro j hj
  match j with
  | 0 => simpa using hf_bd 0 (by norm_num) (x₀ + δ * z) hy_mem
  | 1 =>
    rw [Function.iterate_one, deriv_comp_affine hf.of_succ.of_succ x₀ δ z,
      abs_mul, abs_of_nonneg hδ₀]
    have hbd1 := hf_bd 1 (by norm_num) (x₀ + δ * z) hy_mem
    rw [Function.iterate_one] at hbd1
    nlinarith [abs_nonneg (deriv f (x₀ + δ * z))]
  | 2 =>
    rw [deriv2_comp_affine hf.of_succ x₀ δ z, abs_mul, abs_of_nonneg (sq_nonneg δ)]
    have hbd2 := hf_bd 2 (by norm_num) (x₀ + δ * z) hy_mem
    have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ₀ hδ₁
    nlinarith [abs_nonneg (deriv^[2] f (x₀ + δ * z))]
  | 3 =>
    rw [deriv3_comp_affine hf x₀ δ z, abs_mul, abs_of_nonneg (pow_nonneg hδ₀ 3)]
    have hbd3 := hf_bd 3 (by norm_num) (x₀ + δ * z) hy_mem
    have hδcube : δ ^ 3 ≤ 1 := pow_le_one₀ hδ₀ hδ₁
    nlinarith [abs_nonneg (deriv^[3] f (x₀ + δ * z))]
  | _ + 4 => omega

private lemma innerFluxSide_approx
    {k W WHalf wNeighbor wCurr : ℝ → ℝ} {x₀ ξ R M δ σ : ℝ}
    (hM : 0 ≤ M) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : δ * (|ξ| + 1) ≤ R) (hσ : |σ| = 1)
    (hk : ContDiff ℝ 3 k)
    (hk_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] k y| ≤ M)
    (hW : ContDiff ℝ 3 W)
    (hW_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] W z| ≤ M)
    (hWHalf : ContDiff ℝ 2 WHalf)
    (hWHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] WHalf z| ≤ M)
    (hwN : ContDiff ℝ 1 wNeighbor)
    (hwN_bd : ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] wNeighbor z| ≤ M)
    (hwC_bd : |wCurr ξ| ≤ M) :
    |k (x₀ + δ * (ξ + σ * δ)) *
        (W (ξ + σ * δ) + δ * WHalf (ξ + σ * δ) + δ ^ 2 * wNeighbor (ξ + σ * δ)) -
      k (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * wCurr ξ) -
      (σ * δ * (k x₀ * deriv W ξ) +
        δ ^ 2 * ((k x₀ / 2) * deriv^[2] W ξ + σ * k x₀ * deriv WHalf ξ +
          σ * deriv k x₀ * (ξ * deriv W ξ + W ξ) + k x₀ * (wNeighbor ξ - wCurr ξ)))| ≤
      M ^ 2 * (8 + 5 * |ξ| + 2 * ξ ^ 2) * δ ^ 3 := by
  let kS : ℝ → ℝ := fun z ↦ k (x₀ + δ * z)
  have hkS3 : ContDiff ℝ 3 kS := contDiff_comp_affine hk x₀ δ
  have hkS_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] kS z| ≤ M :=
    fun j hj z hz ↦ abs_deriv_comp_affine_le hk hk_bd hδ₀.le hδ₁ hR hz j hj
  have hF_bd : ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1),
      |deriv^[3] (fun y ↦ kS y * W y) z| ≤ 8 * M ^ 2 := fun z hz ↦
    abs_deriv3_mul_le hkS3 hW hM (fun j hj ↦ hkS_bd j hj z hz) (fun j hj ↦ hW_bd j hj z hz)
  have hG_bd : ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1),
      |deriv^[2] (fun y ↦ kS y * WHalf y) z| ≤ 4 * M ^ 2 := fun z hz ↦
    abs_deriv2_mul_le hkS3.of_succ hWHalf hM
      (fun j hj ↦ hkS_bd j (by omega) z hz) (fun j hj ↦ hWHalf_bd j hj z hz)
  have hH_bd : ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1),
      |deriv (fun y ↦ kS y * wNeighbor y) z| ≤ 2 * M ^ 2 := fun z hz ↦
    abs_deriv_mul_le hkS3.of_succ.of_succ hwN hM
      (fun j hj ↦ hkS_bd j (by omega) z hz) (fun j hj ↦ hwN_bd j hj z hz)
  have hstep1 : |σ * δ| ≤ 1 := by rw [abs_mul, hσ, one_mul, abs_of_pos hδ₀]; exact hδ₁
  have hstep_abs : |σ * δ| = δ := by rw [abs_mul, hσ, one_mul, abs_of_pos hδ₀]
  have hT_F := abs_sub_taylor_order_two_le (hkS3.mul hW) hF_bd zero_le_one hstep1
  have hT_G := abs_sub_taylor_order_one_le (hkS3.of_succ.mul hWHalf) hG_bd zero_le_one hstep1
  have hT_H :=
    abs_sub_taylor_order_zero_le (hkS3.of_succ.of_succ.mul hwN) hH_bd zero_le_one hstep1
  rw [hstep_abs] at hT_F hT_H
  have hstep_sq : (σ * δ) ^ 2 = δ ^ 2 := by rw [mul_pow, ← sq_abs, hσ, one_pow, one_mul]
  rw [hstep_sq] at hT_F hT_G
  have hR_nonneg : 0 ≤ R := le_trans (mul_nonneg hδ₀.le (by linarith [abs_nonneg ξ])) hR
  have hk_step_R : |δ * ξ| ≤ R := by
    rw [abs_mul, abs_of_pos hδ₀]
    exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ξ]) hδ₀.le).trans hR
  have hk_taylor1 := abs_sub_taylor_order_one_le hk.of_succ
    (fun y hy ↦ hk_bd 2 (by norm_num) y hy) hR_nonneg hk_step_R
  have hk_taylor0 := abs_sub_taylor_order_zero_le hk.of_succ.of_succ
    (fun y hy ↦ hk_bd 1 (by norm_num) y hy) hR_nonneg hk_step_R
  have hdf : ContDiff ℝ 2 (deriv k) := ((contDiff_succ_iff_deriv (n := 2)).mp hk).2.2
  have hdk_taylor0 := abs_sub_taylor_order_zero_le hdf.of_succ
    (fun y hy ↦ by simpa using hk_bd 2 (by norm_num) y hy) hR_nonneg hk_step_R
  rw [abs_mul, abs_of_pos hδ₀] at hk_taylor0 hdk_taylor0
  have hy_mem : x₀ + δ * ξ ∈ Set.Icc (x₀ - R) (x₀ + R) :=
    ⟨by linarith [(abs_le.mp hk_step_R).1], by linarith [(abs_le.mp hk_step_R).2]⟩
  have h_dk2_bound : |deriv^[2] k (x₀ + δ * ξ)| ≤ M := hk_bd 2 (by norm_num) _ hy_mem
  have h_dk1_bound : |deriv k (x₀ + δ * ξ)| ≤ M := by
    simpa using hk_bd 1 (by norm_num) _ hy_mem
  have hξ_mem : ξ ∈ Set.Icc (ξ - 1) (ξ + 1) := ⟨by linarith, by linarith⟩
  have hW0 : |W ξ| ≤ M := by simpa using hW_bd 0 (by norm_num) ξ hξ_mem
  have hW1 : |deriv W ξ| ≤ M := by simpa using hW_bd 1 (by norm_num) ξ hξ_mem
  have hW2 : |deriv^[2] W ξ| ≤ M := hW_bd 2 (by norm_num) ξ hξ_mem
  have hWH0 : |WHalf ξ| ≤ M := by simpa using hWHalf_bd 0 (by norm_num) ξ hξ_mem
  have hWH1 : |deriv WHalf ξ| ≤ M := by simpa using hWHalf_bd 1 (by norm_num) ξ hξ_mem
  have hwN0 : |wNeighbor ξ| ≤ M := by simpa using hwN_bd 0 (by norm_num) ξ hξ_mem
  have hdF : deriv (fun y ↦ kS y * W y) ξ =
      δ * deriv k (x₀ + δ * ξ) * W ξ + k (x₀ + δ * ξ) * deriv W ξ := by
    rw [deriv_mul_of_contDiff hkS3.of_succ.of_succ hW.of_succ.of_succ ξ,
      deriv_comp_affine hk.of_succ.of_succ x₀ δ ξ]
  have hd2F : deriv^[2] (fun y ↦ kS y * W y) ξ =
      δ ^ 2 * deriv^[2] k (x₀ + δ * ξ) * W ξ + 2 * δ * deriv k (x₀ + δ * ξ) * deriv W ξ +
        k (x₀ + δ * ξ) * deriv^[2] W ξ := by
    rw [deriv2_mul_of_contDiff hkS3.of_succ hW.of_succ ξ,
      deriv_comp_affine hk.of_succ.of_succ x₀ δ ξ, deriv2_comp_affine hk.of_succ x₀ δ ξ]
    dsimp only [kS]; ring
  have hdG : deriv (fun y ↦ kS y * WHalf y) ξ =
      δ * deriv k (x₀ + δ * ξ) * WHalf ξ + k (x₀ + δ * ξ) * deriv WHalf ξ := by
    rw [deriv_mul_of_contDiff hkS3.of_succ.of_succ hWHalf.of_succ ξ,
      deriv_comp_affine hk.of_succ.of_succ x₀ δ ξ]
  obtain ⟨remF, hremF⟩ : ∃ remF : ℝ, remF = kS (ξ + σ * δ) * W (ξ + σ * δ) -
      (kS ξ * W ξ + σ * δ * deriv (fun y ↦ kS y * W y) ξ +
        δ ^ 2 / 2 * deriv^[2] (fun y ↦ kS y * W y) ξ) := ⟨_, rfl⟩
  obtain ⟨remG, hremG⟩ : ∃ remG : ℝ, remG = kS (ξ + σ * δ) * WHalf (ξ + σ * δ) -
      (kS ξ * WHalf ξ + σ * δ * deriv (fun y ↦ kS y * WHalf y) ξ) := ⟨_, rfl⟩
  obtain ⟨remH, hremH⟩ : ∃ remH : ℝ,
      remH = kS (ξ + σ * δ) * wNeighbor (ξ + σ * δ) - kS ξ * wNeighbor ξ := ⟨_, rfl⟩
  obtain ⟨remk1, hremk1⟩ : ∃ remk1 : ℝ,
      remk1 = k (x₀ + δ * ξ) - (k x₀ + δ * ξ * deriv k x₀) := ⟨_, rfl⟩
  obtain ⟨remk0, hremk0⟩ : ∃ remk0 : ℝ, remk0 = k (x₀ + δ * ξ) - k x₀ := ⟨_, rfl⟩
  obtain ⟨remdk0, hremdk0⟩ : ∃ remdk0 : ℝ,
      remdk0 = deriv k (x₀ + δ * ξ) - deriv k x₀ := ⟨_, rfl⟩
  rw [← hremF] at hT_F; rw [← hremG] at hT_G; rw [← hremH] at hT_H
  rw [← hremk1] at hk_taylor1; rw [← hremk0] at hk_taylor0; rw [← hremdk0] at hdk_taylor0
  have hσ_sq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hdecomp :
      k (x₀ + δ * (ξ + σ * δ)) *
          (W (ξ + σ * δ) + δ * WHalf (ξ + σ * δ) + δ ^ 2 * wNeighbor (ξ + σ * δ)) -
        k (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * wCurr ξ) -
        (σ * δ * (k x₀ * deriv W ξ) +
          δ ^ 2 * ((k x₀ / 2) * deriv^[2] W ξ + σ * k x₀ * deriv WHalf ξ +
            σ * deriv k x₀ * (ξ * deriv W ξ + W ξ) + k x₀ * (wNeighbor ξ - wCurr ξ))) =
        (remF + δ * remG + δ ^ 2 * remH + σ * δ * remk1 * deriv W ξ + σ * δ ^ 2 * remdk0 * W ξ) +
          ((δ ^ 4 / 2 * deriv^[2] k (x₀ + δ * ξ) * W ξ +
            δ ^ 3 * deriv k (x₀ + δ * ξ) * deriv W ξ + δ ^ 2 / 2 * remk0 * deriv^[2] W ξ) +
          (σ * δ ^ 3 * deriv k (x₀ + δ * ξ) * WHalf ξ +
            σ * δ ^ 2 * remk0 * deriv WHalf ξ + δ ^ 2 * remk0 * (wNeighbor ξ - wCurr ξ))) := by
    rw [hremF, hremG, hremH, hremk1, hremk0, hremdk0, hdF, hd2F, hdG]
    dsimp only [kS]; ring_nf
  have hδ4_le : δ ^ 4 ≤ δ ^ 3 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hδ₁ (pow_nonneg hδ₀.le 3)
  have hb1 : |remF| ≤ 4 / 3 * M ^ 2 * δ ^ 3 := by linarith
  have hb2 : |δ * remG| ≤ 2 * M ^ 2 * δ ^ 3 := by
    rw [abs_mul, abs_of_pos hδ₀]
    exact (mul_le_mul_of_nonneg_left hT_G hδ₀.le).trans (by ring_nf; rfl)
  have hb3 : |δ ^ 2 * remH| ≤ 2 * M ^ 2 * δ ^ 3 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hδ₀)]
    exact (mul_le_mul_of_nonneg_left hT_H (sq_nonneg δ)).trans (by ring_nf; rfl)
  have hb4 : |σ * δ * remk1 * deriv W ξ| ≤ 1 / 2 * M ^ 2 * ξ ^ 2 * δ ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hδ₀]
    calc δ * |remk1| * |deriv W ξ| ≤ δ * (M * (δ * ξ) ^ 2 / 2) * M := by gcongr
      _ = 1 / 2 * M ^ 2 * ξ ^ 2 * δ ^ 3 := by ring
  have hb5 : |σ * δ ^ 2 * remdk0 * W ξ| ≤ M ^ 2 * |ξ| * δ ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (sq_pos_of_pos hδ₀)]
    calc δ ^ 2 * |remdk0| * |W ξ| ≤ δ ^ 2 * (M * (δ * |ξ|)) * M := by gcongr
      _ = M ^ 2 * |ξ| * δ ^ 3 := by ring
  have htri3 : ∀ p q r₁ : ℝ, |p + q + r₁| ≤ |p| + |q| + |r₁| := fun p q r₁ ↦ by
    calc |p + q + r₁| ≤ |p + q| + |r₁| := abs_add_le _ _
      _ ≤ |p| + |q| + |r₁| := by gcongr; exact abs_add_le _ _
  have hb6 : |δ ^ 4 / 2 * deriv^[2] k (x₀ + δ * ξ) * W ξ +
      δ ^ 3 * deriv k (x₀ + δ * ξ) * deriv W ξ + δ ^ 2 / 2 * remk0 * deriv^[2] W ξ| ≤
      (3 / 2 + 1 / 2 * |ξ|) * M ^ 2 * δ ^ 3 := by
    have h1 : |δ ^ 4 / 2 * deriv^[2] k (x₀ + δ * ξ) * W ξ| ≤ 1 / 2 * M ^ 2 * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      calc δ ^ 4 / 2 * |deriv^[2] k (x₀ + δ * ξ)| * |W ξ| ≤ δ ^ 4 / 2 * M * M := by gcongr
        _ ≤ δ ^ 3 / 2 * M * M := by gcongr
        _ = 1 / 2 * M ^ 2 * δ ^ 3 := by ring
    have h2 : |δ ^ 3 * deriv k (x₀ + δ * ξ) * deriv W ξ| ≤ M ^ 2 * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hδ₀ 3)]
      calc δ ^ 3 * |deriv k (x₀ + δ * ξ)| * |deriv W ξ| ≤ δ ^ 3 * M * M := by gcongr
        _ = M ^ 2 * δ ^ 3 := by ring
    have h3 : |δ ^ 2 / 2 * remk0 * deriv^[2] W ξ| ≤ 1 / 2 * M ^ 2 * |ξ| * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      calc δ ^ 2 / 2 * |remk0| * |deriv^[2] W ξ| ≤ δ ^ 2 / 2 * (M * (δ * |ξ|)) * M := by gcongr
        _ = 1 / 2 * M ^ 2 * |ξ| * δ ^ 3 := by ring
    exact (htri3 _ _ _).trans (by linarith)
  have hb7 : |σ * δ ^ 3 * deriv k (x₀ + δ * ξ) * WHalf ξ +
      σ * δ ^ 2 * remk0 * deriv WHalf ξ + δ ^ 2 * remk0 * (wNeighbor ξ - wCurr ξ)| ≤
      (1 + 3 * |ξ|) * M ^ 2 * δ ^ 3 := by
    have h1 : |σ * δ ^ 3 * deriv k (x₀ + δ * ξ) * WHalf ξ| ≤ M ^ 2 * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (pow_pos hδ₀ 3)]
      calc δ ^ 3 * |deriv k (x₀ + δ * ξ)| * |WHalf ξ| ≤ δ ^ 3 * M * M := by gcongr
        _ = M ^ 2 * δ ^ 3 := by ring
    have h2 : |σ * δ ^ 2 * remk0 * deriv WHalf ξ| ≤ M ^ 2 * |ξ| * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (sq_pos_of_pos hδ₀)]
      calc δ ^ 2 * |remk0| * |deriv WHalf ξ| ≤ δ ^ 2 * (M * (δ * |ξ|)) * M := by gcongr
        _ = M ^ 2 * |ξ| * δ ^ 3 := by ring
    have h3 : |δ ^ 2 * remk0 * (wNeighbor ξ - wCurr ξ)| ≤ 2 * M ^ 2 * |ξ| * δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hδ₀)]
      have hwn : |wNeighbor ξ - wCurr ξ| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      calc δ ^ 2 * |remk0| * |wNeighbor ξ - wCurr ξ|
          ≤ δ ^ 2 * (M * (δ * |ξ|)) * (2 * M) := by gcongr
        _ = 2 * M ^ 2 * |ξ| * δ ^ 3 := by ring
    exact (htri3 _ _ _).trans (by linarith)
  have hpoly : 4 / 3 * M ^ 2 * δ ^ 3 + 2 * M ^ 2 * δ ^ 3 + 2 * M ^ 2 * δ ^ 3 +
      1 / 2 * M ^ 2 * ξ ^ 2 * δ ^ 3 + M ^ 2 * |ξ| * δ ^ 3 +
      ((3 / 2 + 1 / 2 * |ξ|) * M ^ 2 * δ ^ 3 + (1 + 3 * |ξ|) * M ^ 2 * δ ^ 3) ≤
      M ^ 2 * (8 + 5 * |ξ| + 2 * ξ ^ 2) * δ ^ 3 := by
    have hxi1 : 0 ≤ M ^ 2 * |ξ| * δ ^ 3 := by positivity
    have hxi2 : 0 ≤ M ^ 2 * ξ ^ 2 * δ ^ 3 := by positivity
    have hmd : 0 ≤ M ^ 2 * δ ^ 3 := by positivity
    linarith
  rw [hdecomp]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add5_le _ _ _ _ _)
    ((abs_add_le _ _).trans (add_le_add hb6 hb7)))).trans (by linarith)

/-- Moving-frame inner diffusive expansion remainder bound for `fluxAdvDiffOp`: in the inner
coordinate `ξ = (s - x₀) / δ` with `δ = √ε` (`0 < ε ≤ 1`), adding the moving-frame advective
term `(v / δ) * (deriv W ξ + δ * deriv WHalf ξ)` to `fluxAdvDiffOp` applied to
`innerMultiscaleAnsatz W WHalf w₁ x₀ ε` matches
`((kMinus x₀ - kPlus x₀ + v) / δ) * deriv W ξ +`
`((kMinus x₀ - kPlus x₀ + v) * deriv WHalf ξ + (kPlus x₀ + kMinus x₀) / 2 * deriv^[2] W ξ +`
`(deriv kMinus x₀ - deriv kPlus x₀) * (ξ * deriv W ξ + W ξ) - beta x₀ * W ξ +`
`(kMinus x₀ * w₁ (n + 1) ξ - (kPlus x₀ + kMinus x₀) * w₁ n ξ + kPlus x₀ * w₁ (n - 1) ξ))`
up to `M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * δ`. -/
theorem fluxAdvDiffOp_inner_remainder_le
    {kPlus kMinus beta W WHalf : ℝ → ℝ} {w₁ : ℤ → ℝ → ℝ}
    {n : ℤ} {x₀ v ξ R M ε : ℝ}
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : Real.sqrt ε * (|ξ| + 1) ≤ R)
    (hkPlus : ContDiff ℝ 3 kPlus)
    (hkPlus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kPlus y| ≤ M)
    (hkMinus : ContDiff ℝ 3 kMinus)
    (hkMinus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kMinus y| ≤ M)
    (hbeta : ContDiff ℝ 1 beta)
    (hbeta_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] beta y| ≤ M)
    (hW : ContDiff ℝ 3 W)
    (hW_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] W z| ≤ M)
    (hWHalf : ContDiff ℝ 2 WHalf)
    (hWHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] WHalf z| ≤ M)
    (hw₁ : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ), ContDiff ℝ 1 (w₁ m))
    (hw₁_bd : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ),
      ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (w₁ m) z| ≤ M) :
    let δ := Real.sqrt ε
    |fluxAdvDiffOp kPlus kMinus beta
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n - 1))
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε n)
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n + 1)) ε (x₀ + δ * ξ) +
      (v / δ) * (deriv W ξ + δ * deriv WHalf ξ) -
      (((kMinus x₀ - kPlus x₀ + v) / δ) * deriv W ξ +
        ((kMinus x₀ - kPlus x₀ + v) * deriv WHalf ξ +
          (kPlus x₀ + kMinus x₀) / 2 * deriv^[2] W ξ +
          (deriv kMinus x₀ - deriv kPlus x₀) * (ξ * deriv W ξ + W ξ) -
          beta x₀ * W ξ +
          (kMinus x₀ * w₁ (n + 1) ξ - (kPlus x₀ + kMinus x₀) * w₁ n ξ +
            kPlus x₀ * w₁ (n - 1) ξ)))| ≤
      M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * δ := by
  intro δ
  have hδ₀ : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ₁ : δ ≤ 1 := Real.sqrt_le_one.mpr hε₁
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε₀.le
  have hδ_ne : δ ≠ 0 := hδ₀.ne'
  have hm_prev : n - 1 ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hm_curr : n ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hm_next : n + 1 ∈ ({n - 1, n, n + 1} : Finset ℤ) := by simp
  have hξ_mem : ξ ∈ Set.Icc (ξ - 1) (ξ + 1) := ⟨by linarith, by linarith⟩
  have hw_curr_bd : |w₁ n ξ| ≤ M := by simpa using hw₁_bd n hm_curr 0 (by norm_num) ξ hξ_mem
  have hW0 : |W ξ| ≤ M := by simpa using hW_bd 0 (by norm_num) ξ hξ_mem
  have hWH0 : |WHalf ξ| ≤ M := by simpa using hWHalf_bd 0 (by norm_num) ξ hξ_mem
  have hSidePlus := innerFluxSide_approx hM hδ₀ hδ₁ hR (σ := -1) (by norm_num) hkPlus hkPlus_bd
    hW hW_bd hWHalf hWHalf_bd (hw₁ (n - 1) hm_prev) (hw₁_bd (n - 1) hm_prev) hw_curr_bd
  have hSideMinus := innerFluxSide_approx hM hδ₀ hδ₁ hR (σ := 1) (by norm_num) hkMinus hkMinus_bd
    hW hW_bd hWHalf hWHalf_bd (hw₁ (n + 1) hm_next) (hw₁_bd (n + 1) hm_next) hw_curr_bd
  have hR_nonneg : 0 ≤ R := le_trans (mul_nonneg hδ₀.le (by linarith [abs_nonneg ξ])) hR
  have hbeta_step : |δ * ξ| ≤ R := by
    rw [abs_mul, abs_of_pos hδ₀]
    exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ξ]) hδ₀.le).trans hR
  have hbeta_taylor := abs_sub_taylor_order_zero_le hbeta
    (fun y hy ↦ by simpa using hbeta_bd 1 (by norm_num) y hy) hR_nonneg hbeta_step
  rw [abs_mul, abs_of_pos hδ₀] at hbeta_taylor
  have hbeta_val : |beta (x₀ + δ * ξ)| ≤ M := by
    simpa using hbeta_bd 0 (by norm_num) (x₀ + δ * ξ)
      ⟨by linarith [(abs_le.mp hbeta_step).1], by linarith [(abs_le.mp hbeta_step).2]⟩
  have hbeta_err : |beta (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * w₁ n ξ) - beta x₀ * W ξ| ≤
      M ^ 2 * (2 + |ξ|) * δ := by
    have hwh_w1 : |WHalf ξ + δ * w₁ n ξ| ≤ 2 * M := by
      calc |WHalf ξ + δ * w₁ n ξ| ≤ |WHalf ξ| + δ * |w₁ n ξ| := by
            simpa [abs_mul, abs_of_pos hδ₀] using abs_add_le (WHalf ξ) (δ * w₁ n ξ)
        _ ≤ M + 1 * M := by gcongr
        _ = 2 * M := by ring
    rw [show beta (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * w₁ n ξ) - beta x₀ * W ξ =
        (beta (x₀ + δ * ξ) - beta x₀) * W ξ +
          δ * beta (x₀ + δ * ξ) * (WHalf ξ + δ * w₁ n ξ) by ring]
    calc |(beta (x₀ + δ * ξ) - beta x₀) * W ξ + δ * beta (x₀ + δ * ξ) * (WHalf ξ + δ * w₁ n ξ)|
        ≤ |beta (x₀ + δ * ξ) - beta x₀| * |W ξ| +
            δ * |beta (x₀ + δ * ξ)| * |WHalf ξ + δ * w₁ n ξ| := by
          simpa [abs_mul, abs_of_pos hδ₀] using
            abs_add_le ((beta (x₀ + δ * ξ) - beta x₀) * W ξ)
              (δ * beta (x₀ + δ * ξ) * (WHalf ξ + δ * w₁ n ξ))
      _ ≤ (M * (δ * |ξ|)) * M + δ * M * (2 * M) := by gcongr
      _ = M ^ 2 * (2 + |ξ|) * δ := by ring
  have hcoord_prev : ((x₀ + δ * ξ - ε) - x₀) / δ = ξ + (-1) * δ := by
    rw [← hδ_sq]; field_simp; ring
  have hcoord_curr : ((x₀ + δ * ξ) - x₀) / δ = ξ := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδ_ne]
  have hcoord_next : ((x₀ + δ * ξ + ε) - x₀) / δ = ξ + 1 * δ := by
    rw [← hδ_sq]; field_simp; ring
  have harg_prev : x₀ + δ * ξ - ε = x₀ + δ * (ξ + (-1) * δ) := by rw [← hδ_sq]; ring
  have harg_next : x₀ + δ * ξ + ε = x₀ + δ * (ξ + 1 * δ) := by rw [← hδ_sq]; ring
  obtain ⟨EPlus, hEPlus⟩ : ∃ EPlus : ℝ, EPlus =
      kPlus (x₀ + δ * (ξ + (-1) * δ)) *
          (W (ξ + (-1) * δ) + δ * WHalf (ξ + (-1) * δ) + δ ^ 2 * w₁ (n - 1) (ξ + (-1) * δ)) -
        kPlus (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * w₁ n ξ) -
        ((-1) * δ * (kPlus x₀ * deriv W ξ) +
          δ ^ 2 * ((kPlus x₀ / 2) * deriv^[2] W ξ + (-1) * kPlus x₀ * deriv WHalf ξ +
            (-1) * deriv kPlus x₀ * (ξ * deriv W ξ + W ξ) +
            kPlus x₀ * (w₁ (n - 1) ξ - w₁ n ξ))) := ⟨_, rfl⟩
  obtain ⟨EMinus, hEMinus⟩ : ∃ EMinus : ℝ, EMinus =
      kMinus (x₀ + δ * (ξ + 1 * δ)) *
          (W (ξ + 1 * δ) + δ * WHalf (ξ + 1 * δ) + δ ^ 2 * w₁ (n + 1) (ξ + 1 * δ)) -
        kMinus (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * w₁ n ξ) -
        (1 * δ * (kMinus x₀ * deriv W ξ) +
          δ ^ 2 * ((kMinus x₀ / 2) * deriv^[2] W ξ + 1 * kMinus x₀ * deriv WHalf ξ +
            1 * deriv kMinus x₀ * (ξ * deriv W ξ + W ξ) +
            kMinus x₀ * (w₁ (n + 1) ξ - w₁ n ξ))) := ⟨_, rfl⟩
  obtain ⟨EBeta, hEBeta⟩ : ∃ EBeta : ℝ,
      EBeta = beta (x₀ + δ * ξ) * (W ξ + δ * WHalf ξ + δ ^ 2 * w₁ n ξ) - beta x₀ * W ξ := ⟨_, rfl⟩
  rw [← hEPlus] at hSidePlus; rw [← hEMinus] at hSideMinus; rw [← hEBeta] at hbeta_err
  have hfull_eq : fluxAdvDiffOp kPlus kMinus beta
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n - 1))
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε n)
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n + 1)) ε (x₀ + δ * ξ) +
      (v / δ) * (deriv W ξ + δ * deriv WHalf ξ) -
      (((kMinus x₀ - kPlus x₀ + v) / δ) * deriv W ξ +
        ((kMinus x₀ - kPlus x₀ + v) * deriv WHalf ξ +
          (kPlus x₀ + kMinus x₀) / 2 * deriv^[2] W ξ +
          (deriv kMinus x₀ - deriv kPlus x₀) * (ξ * deriv W ξ + W ξ) - beta x₀ * W ξ +
          (kMinus x₀ * w₁ (n + 1) ξ - (kPlus x₀ + kMinus x₀) * w₁ n ξ +
            kPlus x₀ * w₁ (n - 1) ξ))) = (δ ^ 2)⁻¹ * (EPlus + EMinus) - EBeta := by
    have hsqrt_eq : Real.sqrt ε = δ := rfl
    rw [fluxAdvDiffOp_def]; simp only [innerMultiscaleAnsatz_def]
    rw [hsqrt_eq, hcoord_prev, hcoord_curr, hcoord_next, harg_prev, harg_next,
      ← hδ_sq, hEPlus, hEMinus, hEBeta]
    field_simp; ring
  rw [hfull_eq]
  have hdiv_sq : |(δ ^ 2)⁻¹ * (EPlus + EMinus)| ≤ 2 * (M ^ 2 * (8 + 5 * |ξ| + 2 * ξ ^ 2)) * δ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hδ₀))]
    have hsumE : |EPlus + EMinus| ≤ 2 * (M ^ 2 * (8 + 5 * |ξ| + 2 * ξ ^ 2)) * δ ^ 3 :=
      (abs_add_le EPlus EMinus).trans (by linarith [hSidePlus, hSideMinus])
    exact (mul_le_mul_of_nonneg_left hsumE (inv_nonneg.mpr (sq_nonneg δ))).trans_eq
      (by field_simp)
  exact ((abs_sub _ _).trans (add_le_add hdiv_sq hbeta_err)).trans_eq (by ring)

/-- Distinguished stagnation-point reduction of `fluxAdvDiffOp_inner_remainder_le`: when
`kMinus x₀ = kPlus x₀`, `v = 0`, and `w₁` is independent of the discrete index `n`, the
`O(1/δ)`, `WHalf`, and `w₁` terms vanish identically, leaving the stationary Fokker–Planck
operator up to `M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * √ε`. -/
theorem fluxAdvDiffOp_stagnation_inner_remainder_le
    {kPlus kMinus beta W WHalf : ℝ → ℝ} {w₁ : ℤ → ℝ → ℝ} {n : ℤ} {x₀ ξ R M ε : ℝ}
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hR : Real.sqrt ε * (|ξ| + 1) ≤ R)
    (hstag : kMinus x₀ = kPlus x₀) (hw₁_per : w₁ (n - 1) = w₁ n ∧ w₁ (n + 1) = w₁ n)
    (hkPlus : ContDiff ℝ 3 kPlus)
    (hkPlus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kPlus y| ≤ M)
    (hkMinus : ContDiff ℝ 3 kMinus)
    (hkMinus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kMinus y| ≤ M)
    (hbeta : ContDiff ℝ 1 beta)
    (hbeta_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] beta y| ≤ M)
    (hW : ContDiff ℝ 3 W) (hW_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] W z| ≤ M)
    (hWHalf : ContDiff ℝ 2 WHalf)
    (hWHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] WHalf z| ≤ M)
    (hw₁ : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ), ContDiff ℝ 1 (w₁ m))
    (hw₁_bd : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ),
      ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (w₁ m) z| ≤ M) :
    let δ := Real.sqrt ε
    |fluxAdvDiffOp kPlus kMinus beta
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n - 1))
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε n)
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n + 1)) ε (x₀ + δ * ξ) -
      (kPlus x₀ * deriv^[2] W ξ +
        (deriv kMinus x₀ - deriv kPlus x₀) * (ξ * deriv W ξ + W ξ) -
        beta x₀ * W ξ)| ≤ M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * δ := by
  have hmain := fluxAdvDiffOp_inner_remainder_le (v := 0) hM hε₀ hε₁ hR hkPlus hkPlus_bd
    hkMinus hkMinus_bd hbeta hbeta_bd hW hW_bd hWHalf hWHalf_bd hw₁ hw₁_bd
  have hcancel : kPlus x₀ * w₁ n ξ - (kPlus x₀ + kPlus x₀) * w₁ n ξ + kPlus x₀ * w₁ n ξ = 0 := by
    ring
  simpa [hstag, hw₁_per.1, hw₁_per.2, hcancel, (by ring : (kPlus x₀ + kPlus x₀) / 2 = kPlus x₀)]
    using hmain

/-- Moving-wavefront reduction of `fluxAdvDiffOp_inner_remainder_le`: along a characteristic
wavefront moving at speed `v = kPlus x₀ - kMinus x₀` with `n`-independent `w₁`, the `O(1/δ)`,
`WHalf`, and `w₁` terms cancel identically up to `M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * √ε`. -/
theorem fluxAdvDiffOp_wavefront_inner_remainder_le
    {kPlus kMinus beta W WHalf : ℝ → ℝ} {w₁ : ℤ → ℝ → ℝ} {n : ℤ} {x₀ ξ R M ε : ℝ}
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hR : Real.sqrt ε * (|ξ| + 1) ≤ R)
    (hw₁_per : w₁ (n - 1) = w₁ n ∧ w₁ (n + 1) = w₁ n)
    (hkPlus : ContDiff ℝ 3 kPlus)
    (hkPlus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kPlus y| ≤ M)
    (hkMinus : ContDiff ℝ 3 kMinus)
    (hkMinus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] kMinus y| ≤ M)
    (hbeta : ContDiff ℝ 1 beta)
    (hbeta_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (x₀ - R) (x₀ + R), |deriv^[j] beta y| ≤ M)
    (hW : ContDiff ℝ 3 W) (hW_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] W z| ≤ M)
    (hWHalf : ContDiff ℝ 2 WHalf)
    (hWHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] WHalf z| ≤ M)
    (hw₁ : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ), ContDiff ℝ 1 (w₁ m))
    (hw₁_bd : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℤ),
      ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (w₁ m) z| ≤ M) :
    let δ := Real.sqrt ε
    let v := kPlus x₀ - kMinus x₀
    |fluxAdvDiffOp kPlus kMinus beta
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n - 1))
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε n)
        (innerMultiscaleAnsatz W WHalf w₁ x₀ ε (n + 1)) ε (x₀ + δ * ξ) +
      (v / δ) * (deriv W ξ + δ * deriv WHalf ξ) -
      ((kPlus x₀ + kMinus x₀) / 2 * deriv^[2] W ξ +
        (deriv kMinus x₀ - deriv kPlus x₀) * (ξ * deriv W ξ + W ξ) - beta x₀ * W ξ)| ≤
      M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * δ := by
  have hmain := fluxAdvDiffOp_inner_remainder_le (v := kPlus x₀ - kMinus x₀)
    hM hε₀ hε₁ hR hkPlus hkPlus_bd hkMinus hkMinus_bd hbeta hbeta_bd
    hW hW_bd hWHalf hWHalf_bd hw₁ hw₁_bd
  have hcancel : kMinus x₀ * w₁ n ξ - (kPlus x₀ + kMinus x₀) * w₁ n ξ + kPlus x₀ * w₁ n ξ = 0 := by
    ring
  simpa [hw₁_per.1, hw₁_per.2, hcancel] using hmain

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

/-- Non-vacuous moving-frame inner multiscale benchmark witness on linear transition rates
`kPlus y = 1 - y`, `kMinus y = y / 2`, constant removal `beta y = 1`, non-constant quadratic
inner profile `W z = z ^ 2 + 1`, non-constant linear corrector `WHalf z = z`, and `m`-dependent
short-scale corrector `w₁ m z = (m : ℝ) / 2` evaluated at `x₀ = 2 / 3`, `ξ = 1 / 2`, and
`v = 1 / 4`: for `0 < ε ≤ 4 / 81`, the inner remainder is bounded by `392 * √ε`. -/
theorem innerMultiscale_linearRates_witness {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 4 / 81) :
    let δ := Real.sqrt ε
    let W : ℝ → ℝ := fun z ↦ z ^ 2 + 1
    let WHalf : ℝ → ℝ := fun z ↦ z
    let w₁ : ℤ → ℝ → ℝ := fun m _ ↦ (m : ℝ) / 2
    |fluxAdvDiffOp (fun y ↦ 1 - y) (fun y ↦ y / 2) (fun _ ↦ 1)
        (innerMultiscaleAnsatz W WHalf w₁ (2 / 3) ε (-1))
        (innerMultiscaleAnsatz W WHalf w₁ (2 / 3) ε 0)
        (innerMultiscaleAnsatz W WHalf w₁ (2 / 3) ε 1) ε (2 / 3 + δ * (1 / 2)) +
      ((1 / 4) / δ) * (deriv W (1 / 2) + δ * deriv WHalf (1 / 2)) -
      (((1 / 3 - 1 / 3 + 1 / 4) / δ) * deriv W (1 / 2) +
        ((1 / 3 - 1 / 3 + 1 / 4) * deriv WHalf (1 / 2) +
          (1 / 3 + 1 / 3) / 2 * deriv^[2] W (1 / 2) +
          (deriv (fun y : ℝ ↦ y / 2) (2 / 3) - deriv (fun y : ℝ ↦ 1 - y) (2 / 3)) *
            ((1 / 2) * deriv W (1 / 2) + W (1 / 2)) -
          1 * W (1 / 2) +
          ((1 / 3) * w₁ 1 (1 / 2) - (1 / 3 + 1 / 3) * w₁ 0 (1 / 2) +
            (1 / 3) * w₁ (-1) (1 / 2))))| ≤
      392 * δ := by
  intro δ W WHalf w₁
  let kP : ℝ → ℝ := fun z ↦ 1 - z; let kM : ℝ → ℝ := fun z ↦ z / 2
  have hkP_cd : ContDiff ℝ 3 kP := contDiff_const.sub contDiff_id
  have hkM_cd : ContDiff ℝ 3 kM := contDiff_id.div_const 2
  have hW_cd : ContDiff ℝ 3 W := (contDiff_id.pow 2).add contDiff_const
  have hWH_cd : ContDiff ℝ 2 WHalf := contDiff_id
  have hW_bd := abs_iteratedDeriv_sq_add_le 3 W 1 (-1 / 2) (3 / 2) 4
    rfl (fun z hz ↦ by rw [abs_le]; constructor <;> nlinarith [hz.1, hz.2])
    (fun z hz ↦ by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]) (by norm_num)
  have hR : Real.sqrt ε * (|(1 / 2 : ℝ)| + 1) ≤ 1 / 3 := by
    have hsq : Real.sqrt ε ≤ 2 / 9 := by
      rw [show (4 / 81 : ℝ) = (2 / 9) ^ 2 by norm_num] at hε₁
      exact (Real.sqrt_le_sqrt hε₁).trans_eq (Real.sqrt_sq (by norm_num))
    rw [show |(1 / 2 : ℝ)| + 1 = 3 / 2 by norm_num]; linarith
  have hsub_x : ∀ y ∈ Set.Icc ((2 / 3 : ℝ) - 1 / 3) ((2 / 3 : ℝ) + 1 / 3),
      y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub_z : Set.Icc ((1 / 2 : ℝ) - 1) (1 / 2 + 1) = Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
    congr 1 <;> ring
  have hkP_bd := abs_iteratedDeriv_affine_le 3 kP 1 (-1) 0 1 4 (by ext z; ring)
    (fun y hy ↦ by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]) (by norm_num) (by norm_num)
  have hkM_bd := abs_iteratedDeriv_affine_le 3 kM 0 (1 / 2) 0 1 4 (by ext z; ring)
    (fun y hy ↦ by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]) (by norm_num) (by norm_num)
  have hWH_bd := abs_iteratedDeriv_affine_le 2 WHalf 0 1 (-1 / 2) (3 / 2) 4 (by ext z; simp [WHalf])
    (fun w hw ↦ by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]) (by norm_num) (by norm_num)
  have hmain := fluxAdvDiffOp_inner_remainder_le
    (kPlus := kP) (kMinus := kM) (beta := fun _ ↦ 1) (W := W) (WHalf := WHalf) (w₁ := w₁)
    (n := (0 : ℤ)) (x₀ := 2 / 3) (v := 1 / 4) (ξ := 1 / 2) (R := 1 / 3) (M := 4)
    (by norm_num) hε₀ (by linarith) hR hkP_cd (fun j hj y hy ↦ hkP_bd j hj y (hsub_x y hy))
    hkM_cd (fun j hj y hy ↦ hkM_bd j hj y (hsub_x y hy)) (contDiff_const (c := (1 : ℝ)))
    (fun j hj y _ ↦ abs_iteratedDeriv_const_le 1 1 4 (by norm_num) (by norm_num) j hj y)
    hW_cd (fun j hj z hz ↦ hW_bd j hj z (hsub_z ▸ hz)) hWH_cd
    (fun j hj z hz ↦ hWH_bd j hj z (hsub_z ▸ hz))
    (fun m _ ↦ contDiff_const (c := (m : ℝ) / 2))
    (fun m hm j hj z _ ↦ by
      have hm_bd : |(m : ℝ) / 2| ≤ 4 := by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · norm_num
        · rcases Finset.mem_insert.mp hm' with rfl | hm''
          · norm_num
          · obtain rfl := Finset.mem_singleton.mp hm''; norm_num
      exact abs_iteratedDeriv_const_le 1 ((m : ℝ) / 2) 4 hm_bd (by norm_num) j hj z)
  have hC_val : (4 : ℝ) ^ 2 * (18 + 11 * |(1 / 2 : ℝ)| + 4 * (1 / 2) ^ 2) = 392 := by norm_num
  dsimp only at hmain ⊢; rw [hC_val] at hmain
  change |fluxAdvDiffOp kP kM (fun _ ↦ 1) _ _ _ _ _ + _ -
    (_ + (_ + _ + (deriv kM (2 / 3) - deriv kP (2 / 3)) * _ - _ + _))| ≤ 392 * Real.sqrt ε
  simpa [show deriv kM (2 / 3) = 1 / 2 by simp [kM], show deriv kP (2 / 3) = -1 by simp [kP],
    show kP (2 / 3) = 1 / 3 by norm_num [kP], show kM (2 / 3) = 1 / 3 by norm_num [kM],
    show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) + 1 = 1 by rfl] using hmain

end

end NumericalAnalysis
