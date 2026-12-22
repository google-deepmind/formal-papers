module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Milman's Spherical Lipschitz Concentration and Spectrum Theorem

This module proves **Milman's spherical Lipschitz concentration (spectrum) theorem** on Euclidean
spheres under standard Lean axioms. Given a real-valued `τ`-Lipschitz function on the unit sphere
`S^{N - 1} ⊂ ℝ^N` (`N ≥ 2`, `τ > 0`) and an accuracy parameter `0 < ε < τ / 2`, there exist a
linear subspace `F ≤ EuclideanSpace ℝ (Fin N)` of dimension `n` and a level `λ₀ : ℝ` on which `f`
oscillates by at most `ε` across `F ∩ S^{N - 1}` whenever
`n ≤ C * N * ε ^ 2 / (|Real.log (ε / τ)| * τ ^ 2)` for an explicit universal constant `C > 0`.

The proof transfers concentration from standard Gaussian space via the `1`-homogeneous radial
extension:

1. **Radial Lipschitz extension**: Shifting `f` by its value at the first standard basis vector
   gives `|f₁ u| ≤ 2 * τ` on `S^{N - 1}`, and its `1`-homogeneous extension
   `g x = ‖x‖ * f₁ (‖x‖⁻¹ • x)` is globally `(4 * τ)`-Lipschitz on `ℝ^N`.
2. **Gaussian norm expectation and Lipschitz tails**: Pushing `stdGaussian` forward along
   `x ↦ ‖x‖ ^ 2` to `chiSquaredMeasure N` (`N ≥ 2`) and applying a Chernoff small-ball bound yields
   `∫ x, ‖x‖ ∂stdGaussian ≥ (4 / 25) * √N`. Combining Gaussian Lipschitz concentration for `g` and
   `x ↦ ‖x‖` controls `|f₁ (‖x‖⁻¹ • x) - μ₀|` outside an exponentially small bad set.
3. **Random Gaussian subspace and sphere-net propagation**: Sampling `n` independent standard
   Gaussian vectors and taking a union bound over an `(ε / (32 * τ))`-net of `S^{n - 1}` produces an
   injective linear operator whose range `F` has dimension `n` and satisfies `|f x - λ₀| ≤ ε` on
   `F ∩ S^{N - 1}`.
4. **Kirszbraun–McShane sphere variant, connected `n = 1` base case, and `N = 1` sharpness**:
   Extending intrinsic Lipschitz maps `S^{N - 1} → ℝ` via `LipschitzOnWith.extend_real` yields the
   subtype formulation; for `N ≥ 2` and `n = 1`, connectedness of `S^{N - 1}` gives an exact level
   set (`ε = 0`) for any continuous function, whereas for `N = 1` (`S⁰ = {-1, 1}`) no
   `1`-dimensional subspace concentrates `x ↦ τ * x 0` within any `ε < τ`.

## Main declarations

* `EuclideanSpace.milmanSphereSpectrumConst`, `EuclideanSpace.milmanSphereSpectrumConst_def`,
  `EuclideanSpace.milmanSphereSpectrumConst_pos`: explicit positive universal constant
  `1 / 1000000` in the spherical Lipschitz concentration dimension bound.
* `EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitzOn_sphere`: Milman's spherical Lipschitz
  concentration theorem for `LipschitzOnWith τ f (Metric.sphere 0 1)`.
* `EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitz_sphere`: Milman's spherical Lipschitz
  concentration theorem for intrinsic `LipschitzWith τ f` on `Metric.sphere 0 1`.
* `EuclideanSpace.exists_subspace_finrank_one_eq_of_continuousOn_sphere`: exact `1`-dimensional
  antipodal level-set base case on `S^{N - 1}` for `N ≥ 2`.
* `EuclideanSpace.exists_lipschitzOn_sphere_fin_one_not_concentrated`: `N = 1` disconnected-sphere
  sharpness obstruction for `1`-dimensional concentration whenever `ε < τ`.

## Source correspondence

* Literature: Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, Vol. 1,
  AMS Colloquium Publications 48, 2000; V. D. Milman, *Funkcional. Anal. i Priložen.* 5 (1971),
  28–37.

## References

* Matias Raja, *Covering $B_X$ by finitely many convex sets*, arXiv:2406.17373 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace EuclideanSpace

/-! ### Universal constant for Milman's spherical spectrum bound -/

/-- Universal positive constant `1 / 1000000` governing the subspace dimension bound in Milman's
spherical Lipschitz concentration theorem. -/
def milmanSphereSpectrumConst : ℝ := 1 / 1000000

/-- Definitional value of `EuclideanSpace.milmanSphereSpectrumConst`. -/
theorem milmanSphereSpectrumConst_def : milmanSphereSpectrumConst = 1 / 1000000 := by rfl

/-- `EuclideanSpace.milmanSphereSpectrumConst` is strictly positive. -/
theorem milmanSphereSpectrumConst_pos : 0 < milmanSphereSpectrumConst := by
  rw [milmanSphereSpectrumConst_def]
  norm_num

/-! ### Base case (`n = 1`, `N ≥ 2`) and sharpness obstruction (`N = 1`) -/

section BaseAndSharpness

/-- **One-dimensional antipodal base case (`n = 1`, `N ≥ 2`).** Every real-valued function
continuous on the Euclidean unit sphere `S^{N - 1}` (`N ≥ 2`) is constant on `F ∩ S^{N - 1}` for
some `1`-dimensional subspace `F ≤ EuclideanSpace ℝ (Fin N)`. -/
theorem exists_subspace_finrank_one_eq_of_continuousOn_sphere
    {N : ℕ} (hN : 2 ≤ N) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c₀ : ℝ),
      Module.finrank ℝ F = 1 ∧
        ∀ x ∈ F, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → f x = c₀ := by
  let e₀ : EuclideanSpace ℝ (Fin N) := single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin N) := single ⟨1, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply]
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀_norm,
        he₁_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        horth, mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ θ)]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun θ ↦ mem_sphere_zero_iff_norm.mpr (hγ_norm θ)
  have hγ_neg_mem : ∀ θ : ℝ, -γ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun θ ↦ mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hγ_norm])
  have hγ_cont : Continuous γ := by fun_prop
  let h : ℝ → ℝ := fun θ ↦ f (γ θ) - f (-γ θ)
  have hh_cont : ContinuousOn h (Icc 0 π) :=
    (hf.comp hγ_cont.continuousOn fun θ _ ↦ hγ_mem θ).sub
      (hf.comp hγ_cont.neg.continuousOn fun θ _ ↦ hγ_neg_mem θ)
  have hγ_zero : γ 0 = e₀ := by simp [γ]
  have hγ_pi : γ π = -e₀ := by simp [γ]
  have hh_pi : h π = -h 0 := by
    simp [h, hγ_zero, hγ_pi]
  have hzero_mem : (0 : ℝ) ∈ h '' Icc 0 π := by
    rcases le_total (h 0) 0 with hh0 | hh0
    · exact intermediate_value_Icc pi_pos.le hh_cont ⟨hh0, by linarith⟩
    · exact intermediate_value_Icc' pi_pos.le hh_cont ⟨by linarith, hh0⟩
  rcases hzero_mem with ⟨θ₀, -, hθ₀⟩
  have hf_eq : f (γ θ₀) = f (-γ θ₀) := sub_eq_zero.mp hθ₀
  set u := γ θ₀
  have hu_ne : u ≠ 0 := by
    intro hu0
    have := hγ_norm θ₀
    simp [u, hu0] at this
  refine ⟨Submodule.span ℝ {u}, f u, finrank_span_singleton hu_ne, fun x hxF hxS ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hxF
  rcases hxF with ⟨c, rfl⟩
  have hc_abs : |c| = 1 := by
    have hx_norm : ‖c • u‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
    rw [norm_smul, Real.norm_eq_abs, hγ_norm θ₀, mul_one] at hx_norm
    exact hx_norm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
  · simp
  · simpa [u] using hf_eq.symm

/-- **One-dimensional ambient sharpness obstruction (`N = 1`, `n = 1`).** In ambient dimension
`N = 1`, where `S⁰ = {-1, 1}` is disconnected, for every `τ : ℝ≥0` and every `ε < τ` (in particular
for `0 < τ` and `0 < ε < τ / 2`), the `τ`-Lipschitz linear functional `x ↦ τ * x 0` admits no
`1`-dimensional subspace `F ≤ EuclideanSpace ℝ (Fin 1)` and `c₀ : ℝ` satisfying `|f x - c₀| ≤ ε` on
`F ∩ S⁰`. -/
theorem exists_lipschitzOn_sphere_fin_one_not_concentrated
    {τ : ℝ≥0} {ε : ℝ} (hετ : ε < (τ : ℝ)) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      LipschitzOnWith τ f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
        ¬ ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) (c₀ : ℝ),
          Module.finrank ℝ F = 1 ∧
            ∀ x ∈ F, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → |f x - c₀| ≤ ε := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (τ : ℝ) * x 0
  have hf_lip : LipschitzWith τ f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg τ.coe_nonneg]
      gcongr
      have hxy : |x 0 - y 0| = ‖x - y‖ := by
        simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      rw [dist_eq_norm, hxy]
  refine ⟨f, hf_lip.lipschitzOnWith, ?_⟩
  rintro ⟨F, c₀, hF_dim, hF_conc⟩
  have hF_top : F = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hF_dim, finrank_euclideanSpace_fin])
  let e₀ : EuclideanSpace ℝ (Fin 1) := single 0 1
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [e₀]
  have hne₀_mem : -e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [e₀]
  have hpos := hF_conc e₀ (by rw [hF_top]; trivial) he₀_mem
  have hneg := hF_conc (-e₀) (by rw [hF_top]; trivial) hne₀_mem
  have hfe₀ : f e₀ = (τ : ℝ) := by simp [f, e₀]
  have hfne₀ : f (-e₀) = -(τ : ℝ) := by simp [f, e₀]
  rw [hfe₀] at hpos
  rw [hfne₀] at hneg
  have htri : 2 * (τ : ℝ) ≤ |(τ : ℝ) - c₀| + |-(τ : ℝ) - c₀| := by
    calc 2 * (τ : ℝ)
        = |2 * (τ : ℝ)| := (abs_of_nonneg (by positivity)).symm
      _ = |((τ : ℝ) - c₀) + (c₀ - -(τ : ℝ))| := by ring_nf
      _ ≤ |(τ : ℝ) - c₀| + |c₀ - -(τ : ℝ)| := abs_add_le _ _
      _ = |(τ : ℝ) - c₀| + |-(τ : ℝ) - c₀| := by rw [abs_sub_comm c₀]
  linarith

end BaseAndSharpness

/-! ### Radial Lipschitz extension, chi-squared lower tail, and Gaussian concentration -/

section GaussianHelpers

/-- Radial-projection Lipschitz inequality: for nonzero vectors `x, y` in a real normed space,
`‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖`. -/
private lemma norm_mul_norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx_eq : ‖x‖ • (‖x‖⁻¹ • x) = x := by simp [smul_smul, mul_inv_cancel₀ hxn.ne']
  have hy_eq : ‖y‖ • (‖y‖⁻¹ • y) = y := by simp [smul_smul, mul_inv_cancel₀ hyn.ne']
  have hv_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
  have hdecomp : ‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) =
      (x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y) := by
    rw [smul_sub, hx_eq, sub_smul, hy_eq]
    abel
  calc ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      = ‖‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := by rw [hdecomp]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, abs_sub_comm]
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add_right (abs_norm_sub_norm_le x y) _
    _ = 2 * ‖x - y‖ := by ring

/-- The `1`-homogeneous radial extension `x ↦ ‖x‖ * f₁ (‖x‖⁻¹ • x)` of a function `f₁ : E → ℝ`. -/
private def radialExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₁ : E → ℝ) (x : E) : ℝ :=
  ‖x‖ * f₁ (‖x‖⁻¹ • x)

/-- If `f₁` is `τ`-Lipschitz on the unit sphere and bounded in absolute value by `2 * τ` there,
then `radialExt f₁` satisfies `|radialExt f₁ x| ≤ 2 * τ * ‖x‖` and is globally `(4 * τ)`-Lipschitz
on `E`. -/
private lemma radialExt_abs_le_and_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₁ : E → ℝ} {τ : ℝ≥0}
    (hf₁ : LipschitzOnWith τ f₁ (Metric.sphere (0 : E) 1))
    (hbdd : ∀ u ∈ Metric.sphere (0 : E) 1, |f₁ u| ≤ 2 * (τ : ℝ)) :
    (∀ x : E, |radialExt f₁ x| ≤ 2 * (τ : ℝ) * ‖x‖) ∧
      LipschitzWith (4 * τ) (radialExt f₁) := by
  have habs : ∀ x : E, |radialExt f₁ x| ≤ 2 * (τ : ℝ) * ‖x‖ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [radialExt]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
      calc |radialExt f₁ x| = ‖x‖ * |f₁ (‖x‖⁻¹ • x)| := by
            rw [radialExt, abs_mul, abs_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * (2 * (τ : ℝ)) := mul_le_mul_of_nonneg_left (hbdd _ hu) (norm_nonneg x)
        _ = 2 * (τ : ℝ) * ‖x‖ := by ring
  refine ⟨habs, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  rcases eq_or_ne x 0 with rfl | hx
  · calc |radialExt f₁ 0 - radialExt f₁ y|
        = |radialExt f₁ y| := by simp [radialExt]
      _ ≤ 2 * (τ : ℝ) * ‖y‖ := habs y
      _ ≤ 4 * (τ : ℝ) * ‖(0 : E) - y‖ := by
        rw [zero_sub, norm_neg]
        nlinarith [τ.coe_nonneg, norm_nonneg y]
  rcases eq_or_ne y 0 with rfl | hy
  · calc |radialExt f₁ x - radialExt f₁ 0|
        = |radialExt f₁ x| := by simp [radialExt]
      _ ≤ 2 * (τ : ℝ) * ‖x‖ := habs x
      _ ≤ 4 * (τ : ℝ) * ‖x - 0‖ := by
        rw [sub_zero]
        nlinarith [τ.coe_nonneg, norm_nonneg x]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u := ‖x‖⁻¹ • x
  set v := ‖y‖⁻¹ • y
  have hu : u ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
  have hv : v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']
  have hsplit : radialExt f₁ x - radialExt f₁ y = ‖x‖ * (f₁ u - f₁ v) + (‖x‖ - ‖y‖) * f₁ v := by
    simp only [radialExt, u, v]
    ring
  have hterm1 : |‖x‖ * (f₁ u - f₁ v)| ≤ 2 * (τ : ℝ) * ‖x - y‖ := by
    have hfu : |f₁ u - f₁ v| ≤ (τ : ℝ) * ‖u - v‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf₁.dist_le_mul u hu v hv
    calc |‖x‖ * (f₁ u - f₁ v)| = ‖x‖ * |f₁ u - f₁ v| := by
          rw [abs_mul, abs_of_nonneg hxn.le]
      _ ≤ ‖x‖ * ((τ : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hfu hxn.le
      _ = (τ : ℝ) * (‖x‖ * ‖u - v‖) := by ring
      _ ≤ (τ : ℝ) * (2 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_norm_inv_smul_sub_le hx hy) τ.coe_nonneg
      _ = 2 * (τ : ℝ) * ‖x - y‖ := by ring
  have hterm2 : |(‖x‖ - ‖y‖) * f₁ v| ≤ 2 * (τ : ℝ) * ‖x - y‖ := by
    calc |(‖x‖ - ‖y‖) * f₁ v| = |‖x‖ - ‖y‖| * |f₁ v| := abs_mul _ _
      _ ≤ ‖x - y‖ * (2 * (τ : ℝ)) :=
        mul_le_mul (abs_norm_sub_norm_le x y) (hbdd v hv) (abs_nonneg _) (norm_nonneg _)
      _ = 2 * (τ : ℝ) * ‖x - y‖ := by ring
  calc |radialExt f₁ x - radialExt f₁ y|
      ≤ |‖x‖ * (f₁ u - f₁ v)| + |(‖x‖ - ‖y‖) * f₁ v| := hsplit ▸ abs_add_le _ _
    _ ≤ 2 * (τ : ℝ) * ‖x - y‖ + 2 * (τ : ℝ) * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = 4 * (τ : ℝ) * ‖x - y‖ := by ring

/-- Small-ball Chernoff bound `(chiSquaredMeasure N).real {y | y ≤ N / 4} ≤ 17 / 25` for `N ≥ 2`.
-/
private lemma chiSquared_lower_tail_quarter {N : ℕ} (hN : 2 ≤ N) :
    (chiSquaredMeasure N).real {y : ℝ | y ≤ (1 / 4) * (N : ℝ)} ≤ 17 / 25 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  let _ : IsProbabilityMeasure (chiSquaredMeasure N) :=
    isProbabilityMeasure_chiSquaredMeasure hN_pos.le
  have hint : Integrable (fun y : ℝ ↦ Real.exp ((-2 : ℝ) * y)) (chiSquaredMeasure N) := by
    have hmem : (-2 : ℝ) ∈ integrableExpSet id (chiSquaredMeasure N) := by
      rw [integrableExpSet_id_chiSquaredMeasure hN_pos, Set.mem_Iio]
      norm_num
    simpa [integrableExpSet] using hmem
  have hchernoff := measure_le_le_exp_mul_mgf (μ := chiSquaredMeasure N) (X := id)
    (t := (-2 : ℝ)) ((1 / 4) * (N : ℝ)) (by norm_num) hint
  have hmgf_le : mgf id (chiSquaredMeasure N) (-2 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by
    rw [mgf_id_chiSquaredMeasure hN_pos.le (by norm_num),
      show (1 : ℝ) - 2 * (-2 : ℝ) = 5 by norm_num]
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num : (4 : ℝ) ≤ 5)
      (by linarith)).trans_eq ?_
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℕ) : ℝ) * -((N : ℝ) / 2) = -(N : ℝ) by norm_num; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
  have hexp_eq : Real.exp (-(-2 : ℝ) * ((1 / 4) * (N : ℝ))) = Real.exp (1 / 2) ^ N := by
    rw [show -(-2 : ℝ) * ((1 / 4) * (N : ℝ)) = (N : ℝ) * (1 / 2 : ℝ) by ring, exp_natCast_mul]
  have hbase_sq : (Real.exp (1 / 2) / 2) ^ 2 ≤ 17 / 25 := by
    have hsq : (Real.exp (1 / 2) / 2) ^ 2 = Real.exp 1 / 4 := by
      rw [div_pow, ← exp_natCast_mul]
      norm_num
    linarith [Real.exp_one_lt_d9]
  have hbase_le_one : Real.exp (1 / 2) / 2 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : 1 < (Real.exp (1 / 2) / 2) ^ 2 := one_lt_pow₀ hgt (by norm_num)
    linarith
  calc (chiSquaredMeasure N).real {y : ℝ | y ≤ (1 / 4) * (N : ℝ)}
      ≤ Real.exp (-(-2 : ℝ) * ((1 / 4) * (N : ℝ))) *
          mgf id (chiSquaredMeasure N) (-2 : ℝ) := hchernoff
    _ ≤ Real.exp (1 / 2) ^ N * (1 / 2 : ℝ) ^ N := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left hmgf_le (pow_nonneg (Real.exp_pos _).le _)
    _ = (Real.exp (1 / 2) / 2) ^ N := by rw [← mul_pow]; ring_nf
    _ ≤ (Real.exp (1 / 2) / 2) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) hbase_le_one hN
    _ ≤ 17 / 25 := hbase_sq

/-- The norm `x ↦ ‖x‖` on any seminormed additive commutative group is `1`-Lipschitz. -/
private lemma lipschitzWith_one_norm {E : Type*} [SeminormedAddCommGroup E] :
    LipschitzWith 1 (fun x : E ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_norm_sub_norm_le x y

/-- Lower bound `(4 / 25) * √N ≤ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin N))` for `N ≥ 2`. -/
private lemma four_div_twenty_five_mul_sqrt_le_integral_norm_stdGaussian
    {N : ℕ} (hN : 2 ≤ N) :
    (4 / 25 : ℝ) * Real.sqrt N ≤
      ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin N)) := by
  let E := EuclideanSpace ℝ (Fin N)
  set A : Set E := {x : E | (1 / 2 : ℝ) * Real.sqrt N ≤ ‖x‖}
  have hA_meas : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet
  have hmap : (stdGaussian E).map (fun x : E ↦ ‖x‖ ^ 2) = chiSquaredMeasure N := by
    have h := stdGaussian_map_norm_sq E
    rwa [show Module.finrank ℝ E = N from finrank_euclideanSpace_fin] at h
  have hcompl_sub : Aᶜ ⊆ (fun x : E ↦ ‖x‖ ^ 2) ⁻¹' {y : ℝ | y ≤ (1 / 4) * (N : ℝ)} := by
    intro x hx
    simp only [A, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    calc ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt N) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg N]) hx.le
      _ = (1 / 4) * (N : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          ring
  have hmeas_rhs : MeasurableSet {y : ℝ | y ≤ (1 / 4) * (N : ℝ)} :=
    isClosed_Iic.measurableSet
  have hcompl_le : (stdGaussian E).real Aᶜ ≤ 17 / 25 := by
    calc (stdGaussian E).real Aᶜ
        ≤ (stdGaussian E).real ((fun x : E ↦ ‖x‖ ^ 2) ⁻¹' {y : ℝ | y ≤ (1 / 4) * (N : ℝ)}) :=
          measureReal_mono hcompl_sub
      _ = (chiSquaredMeasure N).real {y : ℝ | y ≤ (1 / 4) * (N : ℝ)} := by
          rw [← hmap, Measure.real, Measure.real,
            Measure.map_apply (by fun_prop) hmeas_rhs]
      _ ≤ 17 / 25 := chiSquared_lower_tail_quarter hN
  have hA_ge : (8 / 25 : ℝ) ≤ (stdGaussian E).real A := by
    have hsum : (stdGaussian E).real A + (stdGaussian E).real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hA_meas, probReal_univ]
    linarith
  have hint_norm : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
    lipschitzWith_one_norm.integrable_stdGaussian
  calc (4 / 25 : ℝ) * Real.sqrt N
      = (8 / 25 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt N) := by ring
    _ ≤ (stdGaussian E).real A * ((1 / 2 : ℝ) * Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hA_ge (by positivity)
    _ = ∫ _ in A, (1 / 2 : ℝ) * Real.sqrt N ∂stdGaussian E := by simp [smul_eq_mul]
    _ ≤ ∫ x in A, ‖x‖ ∂stdGaussian E :=
        setIntegral_mono_on (integrable_const _) hint_norm.integrableOn hA_meas fun x hx ↦ hx
    _ ≤ ∫ x : E, ‖x‖ ∂stdGaussian E :=
        setIntegral_le_integral hint_norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Pushforward of `stdGaussian` along a coisometry between finite-dimensional real inner product
spaces is again `stdGaussian`. -/
private lemma map_coisometry_stdGaussian {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

/-- Combined Gaussian tail bound for the norm deviation and radial-extension deviation on
`EuclideanSpace ℝ (Fin N)` (`N ≥ 2`), together with the deterministic consequence outside the bad
set. -/
private lemma stdGaussian_bad_event_bound
    {N : ℕ} (hN : 2 ≤ N) {f₁ : EuclideanSpace ℝ (Fin N) → ℝ}
    {τ : ℝ≥0} (hτ : 0 < τ)
    (hf₁ : LipschitzOnWith τ f₁ (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hbdd : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |f₁ u| ≤ 2 * (τ : ℝ))
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2) :
    let E := EuclideanSpace ℝ (Fin N)
    let M := ∫ x : E, ‖x‖ ∂stdGaussian E
    let g := radialExt f₁
    let I := ∫ x : E, g x ∂stdGaussian E
    let B : Set E :=
      {x : E | ε / (8 * (τ : ℝ)) * M ≤ |‖x‖ - M|} ∪ {x : E | (ε / 4) * M ≤ |g x - I|}
    MeasurableSet B ∧
      (stdGaussian E).real B ≤
        4 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) ∧
      ∀ x : E, x ∉ B → |‖x‖ - M| < (1 / 6) * M ∧ |f₁ (‖x‖⁻¹ • x) - I / M| ≤ (2 / 3) * ε := by
  intro E M g I B
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hM_ge : (4 / 25 : ℝ) * Real.sqrt N ≤ M :=
    four_div_twenty_five_mul_sqrt_le_integral_norm_stdGaussian hN
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (by positivity) hM_ge
  have hM_sq : (16 / 625 : ℝ) * (N : ℝ) ≤ M ^ 2 := by
    calc (16 / 625 : ℝ) * (N : ℝ)
        = ((4 / 25 : ℝ) * Real.sqrt N) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          ring
      _ ≤ M ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg N]) hM_ge
  obtain ⟨hg_abs, hg_lip⟩ := radialExt_abs_le_and_lipschitzWith hf₁ hbdd
  have hpi_sq : π ^ 2 ≤ 10 := by
    have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
    nlinarith [Real.pi_pos]
  set B₁ : Set E := {x : E | ε / (8 * (τ : ℝ)) * M ≤ |‖x‖ - M|}
  set B₂ : Set E := {x : E | (ε / 4) * M ≤ |g x - I|}
  have hB₁_meas : MeasurableSet B₁ :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hB₂_meas : MeasurableSet B₂ :=
    (isClosed_le continuous_const
      ((hg_lip.continuous.sub continuous_const).abs)).measurableSet
  have hnorm_lip : LipschitzWith 1 (fun x : E ↦ ‖x‖) := lipschitzWith_one_norm
  have hB₁_prob : (stdGaussian E).real B₁ ≤
      2 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by
    have htail := measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
      hnorm_lip one_pos (t := ε / (8 * (τ : ℝ)) * M) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [NNReal.coe_one, one_pow, mul_one]
    have hnum : (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 ≤
        2 * (ε / (8 * (τ : ℝ)) * M) ^ 2 / π ^ 2 := by
      calc (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2
          = (1 / 50000 : ℝ) * ((N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by ring
        _ ≤ (1 / 12500 : ℝ) * ((N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by
            have hNε : 0 ≤ (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 := by positivity
            linarith
        _ = 2 * (ε ^ 2 / (64 * (τ : ℝ) ^ 2) * ((16 / 625 : ℝ) * (N : ℝ))) / 10 := by ring
        _ ≤ 2 * (ε ^ 2 / (64 * (τ : ℝ) ^ 2) * M ^ 2) / 10 := by gcongr
        _ = 2 * (ε / (8 * (τ : ℝ)) * M) ^ 2 / 10 := by ring
        _ ≤ 2 * (ε / (8 * (τ : ℝ)) * M) ^ 2 / π ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpi_sq
    have hneg : -2 * (ε / (8 * (τ : ℝ)) * M) ^ 2 / π ^ 2 =
        -(2 * (ε / (8 * (τ : ℝ)) * M) ^ 2 / π ^ 2) := by ring
    have hneg2 : -(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 =
        -((1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by ring
    linarith
  have hB₂_prob : (stdGaussian E).real B₂ ≤
      2 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by
    have h4τ_pos : (0 : ℝ≥0) < 4 * τ := mul_pos (by norm_num) hτ
    have htail := measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
      hg_lip h4τ_pos (t := (ε / 4) * M) (by positivity)
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [NNReal.coe_mul, NNReal.coe_ofNat]
    have hnum : (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 ≤
        2 * ((ε / 4) * M) ^ 2 / (π ^ 2 * (4 * (τ : ℝ)) ^ 2) := by
      have hden_le : π ^ 2 * (4 * (τ : ℝ)) ^ 2 ≤ 160 * (τ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (τ : ℝ)]
      calc (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2
          = 2 * ((ε ^ 2 / 16) * ((16 / 625 : ℝ) * (N : ℝ))) / (160 * (τ : ℝ) ^ 2) := by
            field_simp [hτ_pos.ne']
            ring
        _ ≤ 2 * ((ε ^ 2 / 16) * M ^ 2) / (160 * (τ : ℝ) ^ 2) := by gcongr
        _ = 2 * ((ε / 4) * M) ^ 2 / (160 * (τ : ℝ) ^ 2) := by ring
        _ ≤ 2 * ((ε / 4) * M) ^ 2 / (π ^ 2 * (4 * (τ : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hneg : -2 * ((ε / 4) * M) ^ 2 / (π ^ 2 * (4 * (τ : ℝ)) ^ 2) =
        -(2 * ((ε / 4) * M) ^ 2 / (π ^ 2 * (4 * (τ : ℝ)) ^ 2)) := by ring
    have hneg2 : -(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 =
        -((1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by ring
    linarith
  have hB_prob : (stdGaussian E).real B ≤
      4 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by
    calc (stdGaussian E).real (B₁ ∪ B₂)
        ≤ (stdGaussian E).real B₁ + (stdGaussian E).real B₂ := measureReal_union_le B₁ B₂
      _ ≤ 2 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) +
            2 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) :=
          add_le_add hB₁_prob hB₂_prob
      _ = 4 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by ring
  have hμ_abs : |I / M| ≤ 2 * (τ : ℝ) := by
    have hI_abs : |I| ≤ 2 * (τ : ℝ) * M := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ x : E, g x ∂stdGaussian E‖
          ≤ ∫ x : E, ‖g x‖ ∂stdGaussian E := norm_integral_le_integral_norm _
        _ ≤ ∫ x : E, 2 * (τ : ℝ) * ‖x‖ ∂stdGaussian E :=
          integral_mono hg_lip.integrable_stdGaussian.norm
            ((hnorm_lip.integrable_stdGaussian).const_mul _)
            fun x ↦ by simpa [Real.norm_eq_abs] using hg_abs x
        _ = 2 * (τ : ℝ) * M := integral_const_mul _ _
    rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    exact hI_abs
  refine ⟨hB₁_meas.union hB₂_meas, hB_prob, fun x hxB ↦ ?_⟩
  dsimp only [B] at hxB
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hxB
  obtain ⟨hx1, hx2⟩ := hxB
  have ht1_lt : ε / (8 * (τ : ℝ)) < 1 / 16 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hx_norm_dev : |‖x‖ - M| < (1 / 16) * M :=
    hx1.trans (mul_lt_mul_of_pos_right ht1_lt hM_pos)
  have hx_norm_ge : (3 / 4 : ℝ) * M ≤ ‖x‖ := by
    linarith [(abs_sub_lt_iff.mp hx_norm_dev).2]
  have hxn_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx_norm_ge
  refine ⟨hx_norm_dev.trans (by linarith), ?_⟩
  have hid : ‖x‖ * (f₁ (‖x‖⁻¹ • x) - I / M) = (g x - I) + (M - ‖x‖) * (I / M) := by
    have hI_eq : M * (I / M) = I := mul_div_cancel₀ I hM_pos.ne'
    dsimp [g, radialExt]
    linear_combination -hI_eq
  have hprod_le : ‖x‖ * |f₁ (‖x‖⁻¹ • x) - I / M| ≤ (ε / 2) * M := by
    calc ‖x‖ * |f₁ (‖x‖⁻¹ • x) - I / M|
        = |‖x‖ * (f₁ (‖x‖⁻¹ • x) - I / M)| := by rw [abs_mul, abs_of_pos hxn_pos]
      _ = |(g x - I) + (M - ‖x‖) * (I / M)| := by rw [hid]
      _ ≤ |g x - I| + |M - ‖x‖| * |I / M| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ (ε / 4) * M + (ε / (8 * (τ : ℝ)) * M) * (2 * (τ : ℝ)) := by
          rw [abs_sub_comm M ‖x‖]
          exact add_le_add hx2.le
            (mul_le_mul hx1.le hμ_abs (abs_nonneg _) (by positivity))
      _ = (ε / 2) * M := by
          field_simp [hτ_pos.ne']
          ring
  calc |f₁ (‖x‖⁻¹ • x) - I / M|
      ≤ ((ε / 2) * M) / ‖x‖ := (le_div_iff₀' hxn_pos).mpr hprod_le
    _ ≤ ((ε / 2) * M) / ((3 / 4 : ℝ) * M) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hx_norm_ge
    _ = (2 / 3) * ε := by
        field_simp [hM_pos.ne']
        ring

/-- Exponential-entropy arithmetic showing that under the dimension bound
`n ≤ milmanSphereSpectrumConst * N * ε ^ 2 / (|log (ε / τ)| * τ ^ 2)` with `n ≥ 1`, the sphere-net
union bound is strictly less than `1`. -/
private lemma sphere_net_union_bound_lt_one
    {N n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) {τ : ℝ≥0} (hτ : 0 < τ)
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2)
    (hn : (n : ℝ) ≤ milmanSphereSpectrumConst * (N : ℝ) * ε ^ 2 /
      (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2)) :
    (1 + 2 / (ε / (32 * (τ : ℝ)))) ^ n *
      (4 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2)) < 1 := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  set r : ℝ := (τ : ℝ) / ε
  have hr_gt_two : 2 < r := by
    dsimp [r]
    rw [lt_div_iff₀ hε₀]
    linarith
  have hr_pos : 0 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have habs_log : |Real.log (ε / (τ : ℝ))| = Real.log r := by
    have hinv : ε / (τ : ℝ) = r⁻¹ := by dsimp [r]; rw [inv_div]
    rw [hinv, Real.log_inv, abs_neg, abs_of_pos hlog_r_pos]
  rw [habs_log, milmanSphereSpectrumConst_def] at hn
  set Q : ℝ := (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2
  have hQ_pos : 0 < Q := by positivity
  have hn_mul : 10 * (n : ℝ) * Real.log r ≤ (1 / 100000 : ℝ) * Q := by
    have hden_pos : 0 < Real.log r * (τ : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos] at hn
    dsimp [Q]
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hτ_pos)]
    linarith
  have hcover_base : 1 + 2 / (ε / (32 * (τ : ℝ))) = 1 + 64 * r := by
    dsimp [r]
    field_simp [hε₀.ne', hτ_pos.ne']
    ring
  have h164_lt : 1 + 64 * r < r ^ (8 : ℕ) := by
    have hr7 : (128 : ℝ) < r ^ (7 : ℕ) := by
      calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
        _ < r ^ (7 : ℕ) := pow_lt_pow_left₀ hr_gt_two (by norm_num) (by norm_num)
    have hpow8 : r ^ (8 : ℕ) = r ^ (7 : ℕ) * r := by ring
    nlinarith
  have hlog_cover : Real.log (1 + 64 * r) < 8 * Real.log r := by
    calc Real.log (1 + 64 * r)
        < Real.log (r ^ (8 : ℕ)) := Real.log_lt_log (by positivity) h164_lt
      _ = 8 * Real.log r := by rw [Real.log_pow]; norm_num
  have hlog_four : Real.log 4 < 2 * Real.log r := by
    have h4 : (4 : ℝ) < r ^ (2 : ℕ) := by nlinarith
    calc Real.log 4 < Real.log (r ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) h4
      _ = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hexp_sum_lt :
      Real.log 4 + (n : ℝ) * Real.log (1 + 64 * r) -
        (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 < 0 := by
    have hQ_eq : (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2 = (1 / 50000 : ℝ) * Q := by
      dsimp [Q]; ring
    have h1 : (n : ℝ) * Real.log (1 + 64 * r) < 8 * (n : ℝ) * Real.log r := by
      have := mul_lt_mul_of_pos_left hlog_cover (by positivity : (0 : ℝ) < n)
      linarith
    have h2 : Real.log 4 < 2 * (n : ℝ) * Real.log r := by
      nlinarith
    linarith
  rw [hcover_base]
  have hprod_eq :
      (1 + 64 * r) ^ n * (4 * Real.exp (-(1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2)) =
        Real.exp (Real.log 4 + (n : ℝ) * Real.log (1 + 64 * r) -
          (1 / 50000 : ℝ) * (N : ℝ) * ε ^ 2 / (τ : ℝ) ^ 2) := by
    have hpow_exp : (1 + 64 * r) ^ n = Real.exp ((n : ℝ) * Real.log (1 + 64 * r)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    have h4_exp : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    conv_lhs => rw [hpow_exp, h4_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hprod_eq, Real.exp_lt_one_iff]
  exact hexp_sum_lt

/-- Union-bound extraction of an `n`-tuple `G` of vectors in `E` whose unit-norm linear
combinations avoid a measurable bad set `B` along a finite subset `𝒩` of `S^{n - 1}`. -/
private lemma exists_gaussian_tuple_not_mem_bad {N n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin N))} (hB_meas : MeasurableSet B)
    {p : ℝ} (hB_prob : (stdGaussian (EuclideanSpace ℝ (Fin N))).real B ≤ p)
    {𝒩 : Finset (EuclideanSpace ℝ (Fin n))}
    (h𝒩_sub : (𝒩 : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hcard : (𝒩.card : ℝ) * p < 1) :
    ∃ G : Fin n → EuclideanSpace ℝ (Fin N),
      ∀ a ∈ 𝒩, (∑ j : Fin n, a j • G j) ∉ B := by
  let E := EuclideanSpace ℝ (Fin N)
  let K := EuclideanSpace ℝ (Fin n)
  let W := PiLp 2 (fun _ : Fin n ↦ E)
  let Φ : K → W →L[ℝ] E := fun a ↦ ∑ j : Fin n, a j • PiLp.proj 2 (fun _ : Fin n ↦ E) j
  have hΦ_apply : ∀ (a : K) (G : W), Φ a G = ∑ j : Fin n, a j • G j := fun a G ↦ by
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]; rfl
  have hΦ_adj : ∀ a : K, ‖a‖ = 1 → ∀ x : E, ‖(Φ a).adjoint x‖ = ‖x‖ := fun a ha x ↦ by
    have hadj_eq : (Φ a).adjoint x = WithLp.toLp 2 (fun j : Fin n ↦ a j • x) := by
      apply ext_inner_left ℝ; intro G
      rw [ContinuousLinearMap.adjoint_inner_right, hΦ_apply, sum_inner, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul,
      ← EuclideanSpace.real_norm_sq_eq, ha, one_pow, one_mul]
  let badW : K → Set W := fun a ↦ (Φ a) ⁻¹' B
  have hbadW_prob : ∀ a ∈ 𝒩, (stdGaussian W).real (badW a) ≤ p := fun a ha𝒩 ↦ by
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (h𝒩_sub ha𝒩)
    have hmap := map_coisometry_stdGaussian (Φ a) (hΦ_adj a ha1)
    have hreal : (stdGaussian W).real (badW a) = (stdGaussian E).real B := by
      rw [← hmap, Measure.real, Measure.real, Measure.map_apply (Φ a).measurable hB_meas]
    exact hreal ▸ hB_prob
  have hunion_lt : (stdGaussian W).real (⋃ a ∈ 𝒩, badW a) < 1 := by
    calc (stdGaussian W).real (⋃ a ∈ 𝒩, badW a)
        ≤ ∑ a ∈ 𝒩, (stdGaussian W).real (badW a) := measureReal_biUnion_finset_le 𝒩 badW
      _ ≤ ∑ _a ∈ 𝒩, p := Finset.sum_le_sum hbadW_prob
      _ = (𝒩.card : ℝ) * p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := hcard
  have hcompl_ne : ((Set.univ : Set W) \ ⋃ a ∈ 𝒩, badW a).Nonempty := by
    by_contra hempty
    have hsub_univ : (Set.univ : Set W) ⊆ ⋃ a ∈ 𝒩, badW a := fun G hG ↦ by
      by_contra hG'; exact hempty ⟨G, hG, hG'⟩
    have h1 : (1 : ℝ) ≤ (stdGaussian W).real (⋃ a ∈ 𝒩, badW a) := by
      rw [← probReal_univ (μ := stdGaussian W)]
      exact measureReal_mono hsub_univ (measure_ne_top _ _)
    linarith
  obtain ⟨G, -, hG_good⟩ := hcompl_ne
  simp only [mem_iUnion, not_exists] at hG_good
  exact ⟨fun j ↦ G j, fun a ha𝒩 ↦ by simpa [badW, hΦ_apply] using hG_good a ha𝒩⟩

end GaussianHelpers

/-! ### Milman's spherical Lipschitz concentration theorems -/

/-- **Milman's spherical Lipschitz concentration (spectrum) theorem** for ambient functions
`τ`-Lipschitz on the Euclidean unit sphere `S^{N - 1}` (`N ≥ 2`). -/
theorem exists_subspace_abs_sub_le_of_lipschitzOn_sphere
    {N : ℕ} (hN : 2 ≤ N) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {τ : ℝ≥0} (hτ : 0 < τ)
    (hf : LipschitzOnWith τ f (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1))
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2)
    {n : ℕ} (hn : (n : ℝ) ≤ milmanSphereSpectrumConst * (N : ℝ) * ε ^ 2 /
      (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2)) :
    ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c₀ : ℝ),
      Module.finrank ℝ F = n ∧
        ∀ x ∈ F, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → |f x - c₀| ≤ ε := by
  let E := EuclideanSpace ℝ (Fin N)
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨⊥, 0, finrank_bot ℝ E, fun x hxF hxS ↦ ?_⟩
    rw [Submodule.mem_bot] at hxF; subst hxF; simp at hxS
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  let e₀ : E := single ⟨0, by omega⟩ 1
  have he₀ : e₀ ∈ Metric.sphere (0 : E) 1 := by simp [E, e₀]
  let f₁ : E → ℝ := fun x ↦ f x - f e₀
  have hf₁_lip : LipschitzOnWith τ f₁ (Metric.sphere (0 : E) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [f₁, Real.dist_eq] using hf.dist_le_mul x hx y hy
  have hf₁_bdd : ∀ u ∈ Metric.sphere (0 : E) 1, |f₁ u| ≤ 2 * (τ : ℝ) := fun u hu ↦ by
    have hdist : |f₁ u - f₁ e₀| ≤ (τ : ℝ) * ‖u - e₀‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf₁_lip.dist_le_mul u hu e₀ he₀
    rw [show f₁ e₀ = 0 from sub_self _, sub_zero] at hdist
    calc |f₁ u| ≤ (τ : ℝ) * ‖u - e₀‖ := hdist
      _ ≤ (τ : ℝ) * (‖u‖ + ‖e₀‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le u e₀) τ.coe_nonneg
      _ = 2 * (τ : ℝ) := by
        rw [mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp he₀]; ring
  set M := ∫ x : E, ‖x‖ ∂stdGaussian E
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (by positivity) (four_div_twenty_five_mul_sqrt_le_integral_norm_stdGaussian hN)
  set I := ∫ x : E, radialExt f₁ x ∂stdGaussian E
  set μ₀ := I / M
  obtain ⟨hB_meas, hB_prob, hB_good⟩ :=
    stdGaussian_bad_event_bound hN hτ hf₁_lip hf₁_bdd hε₀ hετ
  set ηr : ℝ := ε / (32 * (τ : ℝ))
  have hηr_pos : 0 < ηr := by positivity
  let η : ℝ≥0 := ⟨ηr, hηr_pos.le⟩
  let K := EuclideanSpace ℝ (Fin n)
  obtain ⟨𝒩, h𝒩_sub, h𝒩_cov, h𝒩_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := K) (NNReal.coe_ne_zero.mp hηr_pos.ne' : η ≠ 0)
  rw [finrank_euclideanSpace_fin] at h𝒩_card
  obtain ⟨G, hG_good⟩ := exists_gaussian_tuple_not_mem_bad hB_meas hB_prob h𝒩_sub
    ((mul_le_mul_of_nonneg_right h𝒩_card (by positivity)).trans_lt
      (sphere_net_union_bound_lt_one hN hn1 hτ hε₀ hετ hn))
  let Φ : K → E := fun a ↦ ∑ j : Fin n, a j • G j
  let T : K →L[ℝ] E := M⁻¹ • ∑ j : Fin n, (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).smulRight (G j)
  have hT_apply : ∀ a : K, T a = M⁻¹ • Φ a := fun a ↦ by simp [T, Φ]; rfl
  have hηr_lt_sixth : ηr < 1 / 6 := by dsimp [ηr]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hnear : ∀ w : K, ‖w‖ = 1 → ∃ a ∈ (𝒩 : Set K), ‖w - a‖ < 1 / 6 := fun w hw ↦ by
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp h𝒩_cov (mem_sphere_zero_iff_norm.mpr hw)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨a, ha𝒩, hwa⟩ := hw_cov
    exact ⟨a, ha𝒩, (show ‖w - a‖ ≤ ηr from hwa).trans_lt hηr_lt_sixth⟩
  have hnet_norm : ∀ a ∈ (𝒩 : Set K),
      1 - (1 / 6 : ℝ) < ‖T a‖ ∧ ‖T a‖ < 1 + (1 / 6 : ℝ) := fun a ha𝒩 ↦ by
    have ha_good := abs_sub_lt_iff.mp (hB_good (Φ a) (hG_good a ha𝒩)).1
    rw [hT_apply a, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
    exact ⟨(lt_inv_mul_iff₀ hM_pos).mpr (by linarith [ha_good.2]),
      (inv_mul_lt_iff₀ hM_pos).mpr (by linarith [ha_good.1])⟩
  have hT_bounds := T.norm_apply_bounds_of_net hnear
    (fun a ha ↦ (hnet_norm a ha).1) (fun a ha ↦ (hnet_norm a ha).2) le_rfl
  have hT_low : ∀ v : K, (1 / 2 : ℝ) * ‖v‖ ≤ ‖T v‖ := fun v ↦
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg v)).trans (hT_bounds.1 v)
  have hT_up : ∀ v : K, ‖T v‖ ≤ 2 * ‖v‖ := fun v ↦
    (hT_bounds.2 v).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg v))
  have hT_inj : Function.Injective T.toLinearMap := fun u v huv ↦ by
    have hle := hT_low (u - v)
    rw [show T (u - v) = 0 by simpa [map_sub, sub_eq_zero] using huv, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (u - v)]))
  let F : Submodule ℝ E := LinearMap.range T.toLinearMap
  have hF_dim : Module.finrank ℝ F = n := by
    rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin]
  refine ⟨F, μ₀ + f e₀, hF_dim, fun x hxF hxS ↦ ?_⟩
  rcases hxF with ⟨b, rfl⟩
  have hx_norm : ‖T b‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hx_norm
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  set w : K := ‖b‖⁻¹ • b
  have hw1 : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbn), inv_mul_cancel₀ hbn.ne']
  have hw_cov := isCover_iff_subset_iUnion_closedBall.mp h𝒩_cov (mem_sphere_zero_iff_norm.mpr hw1)
  simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
  obtain ⟨a, ha𝒩, hwa⟩ := hw_cov
  have hwa' : ‖w - a‖ ≤ ηr := hwa
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (h𝒩_sub ha𝒩)
  have hTw_ge : (1 / 2 : ℝ) ≤ ‖T w‖ := by simpa [hw1] using hT_low w
  have hTa_ge : (1 / 2 : ℝ) ≤ ‖T a‖ := by simpa [ha1] using hT_low a
  have hTw_ne : T w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hTw_ge; norm_num at hTw_ge
  have hTa_ne : T a ≠ 0 := fun h ↦ by rw [h, norm_zero] at hTa_ge; norm_num at hTa_ge
  have hTw_unit : ‖T w‖⁻¹ • T w = T b := by
    have hTw : T w = ‖b‖⁻¹ • T b := map_smul T ‖b‖⁻¹ b
    have hTw_norm : ‖T w‖ = ‖b‖⁻¹ := by
      rw [hTw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbn), hx_norm, mul_one]
    rw [hTw_norm, hTw, inv_inv, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul]
  have hTa_unit : ‖T a‖⁻¹ • T a = ‖Φ a‖⁻¹ • Φ a := by
    have hΦ_ne : Φ a ≠ 0 := fun h0 ↦ hTa_ne (by simp [hT_apply a, h0])
    have hΦ_pos : 0 < ‖Φ a‖ := norm_pos_iff.mpr hΦ_ne
    rw [hT_apply a, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
      mul_inv, inv_inv, smul_smul]
    congr 1; field_simp [hM_pos.ne', hΦ_pos.ne']
  set u_a : E := ‖Φ a‖⁻¹ • Φ a
  have hu_a_mem : u_a ∈ Metric.sphere (0 : E) 1 := by
    rw [← hTa_unit, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hTa_ge)),
      inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) hTa_ge).ne']
  have hdist_unit : ‖T b - u_a‖ ≤ ε / (4 * (τ : ℝ)) := by
    have hstep1 : (1 / 2 : ℝ) * ‖T b - u_a‖ ≤ 2 * ‖T w - T a‖ := by
      calc (1 / 2 : ℝ) * ‖T b - u_a‖
          ≤ ‖T w‖ * ‖T b - u_a‖ := mul_le_mul_of_nonneg_right hTw_ge (norm_nonneg _)
        _ = ‖T w‖ * ‖‖T w‖⁻¹ • T w - ‖T a‖⁻¹ • T a‖ := by rw [hTw_unit, hTa_unit]
        _ ≤ 2 * ‖T w - T a‖ := norm_mul_norm_inv_smul_sub_le hTw_ne hTa_ne
    have hstep2 : ‖T w - T a‖ ≤ 2 * ηr := by
      calc ‖T w - T a‖ = ‖T (w - a)‖ := by rw [map_sub]
        _ ≤ 2 * ‖w - a‖ := hT_up (w - a)
        _ ≤ 2 * ηr := mul_le_mul_of_nonneg_left hwa' (by norm_num)
    have hη_eq : 8 * ηr = ε / (4 * (τ : ℝ)) := by dsimp [ηr]; field_simp [hτ_pos.ne']; ring
    linarith
  have hf₁_lip_step : |f₁ (T b) - f₁ u_a| ≤ ε / 4 := by
    calc |f₁ (T b) - f₁ u_a|
        ≤ (τ : ℝ) * ‖T b - u_a‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hf₁_lip.dist_le_mul (T b) hxS u_a hu_a_mem
      _ ≤ (τ : ℝ) * (ε / (4 * (τ : ℝ))) := mul_le_mul_of_nonneg_left hdist_unit τ.coe_nonneg
      _ = ε / 4 := by field_simp [hτ_pos.ne']
  have hf₁_net_step : |f₁ u_a - μ₀| ≤ (2 / 3) * ε := (hB_good (Φ a) (hG_good a ha𝒩)).2
  calc |f (T b) - (μ₀ + f e₀)|
      = |(f₁ (T b) - f₁ u_a) + (f₁ u_a - μ₀)| := by dsimp [f₁]; ring_nf
    _ ≤ |f₁ (T b) - f₁ u_a| + |f₁ u_a - μ₀| := abs_add_le _ _
    _ ≤ ε / 4 + (2 / 3) * ε := add_le_add hf₁_lip_step hf₁_net_step
    _ ≤ ε := by linarith

/-- **Milman's spherical Lipschitz concentration (spectrum) theorem** for intrinsic `τ`-Lipschitz
functions `f : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ` (`N ≥ 2`), deduced from
`exists_subspace_abs_sub_le_of_lipschitzOn_sphere` via Kirszbraun–McShane Lipschitz extension. -/
theorem exists_subspace_abs_sub_le_of_lipschitz_sphere
    {N : ℕ} (hN : 2 ≤ N)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    {τ : ℝ≥0} (hτ : 0 < τ) (hf : LipschitzWith τ f)
    {ε : ℝ} (hε₀ : 0 < ε) (hετ : ε < (τ : ℝ) / 2)
    {n : ℕ} (hn : (n : ℝ) ≤ milmanSphereSpectrumConst * (N : ℝ) * ε ^ 2 /
      (|Real.log (ε / (τ : ℝ))| * (τ : ℝ) ^ 2)) :
    ∃ (F : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (c₀ : ℝ),
      Module.finrank ℝ F = n ∧
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, x.val ∈ F → |f x - c₀| ≤ ε := by
  classical
  let s := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else 0
  have hf₀ : LipschitzOnWith τ f₀ s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simp only [f₀, hx, hy, ↓reduceDIte]
      exact hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg_lip, hg_eq⟩ := hf₀.extend_real
  obtain ⟨F, c₀, hF_dim, hF_conc⟩ :=
    exists_subspace_abs_sub_le_of_lipschitzOn_sphere hN hτ hg_lip.lipschitzOnWith hε₀ hετ hn
  refine ⟨F, c₀, hF_dim, fun x hxF ↦ ?_⟩
  have hgx : g x.val = f x := by
    have hx_mem : x.val ∈ s := x.property
    have h := hg_eq hx_mem
    simp only [f₀, hx_mem, ↓reduceDIte, Subtype.coe_eta] at h
    exact h.symm
  rw [← hgx]
  exact hF_conc x.val hxF x.property

end EuclideanSpace

end
