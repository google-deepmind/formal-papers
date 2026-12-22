/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Convex Hölder Interpolation Bounds for $L^p$ Seminorms

This module establishes the finite-exponent and $L^\infty$-endpoint power forms of the log-convexity
(convex Hölder) interpolation inequalities for `MeasureTheory.eLpNorm` and `MeasureTheory.eLpNorm'`
across intermediate real exponents $0 < l < s < m$, building on upstream
`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` and `MeasureTheory.MemLp.of_le_of_le` from
`TauCeti.MeasureTheory.Function.Lp.IntermediateExponent`.

## Main declarations

* `PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow`: for $0 < l < s < m$,
  `(eLpNorm f (.ofReal s) μ) ^ s ≤ (eLpNorm f (.ofReal l) μ) ^ (l * (m - s) / (m - l)) *
  (eLpNorm f (.ofReal m) μ) ^ (m * (s - l) / (m - l))`.
* `PaperLib.MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_lt`: the $(1 / s)$-power
  norm form of `PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow`.
* `PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_top_rpow`: the $m = \infty$
  endpoint
  `(eLpNorm f (.ofReal s) μ) ^ s ≤ (eLpNorm f (.ofReal l) μ) ^ l * (eLpNorm f ⊤ μ) ^ (s - l)`.
* `PaperLib.MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_top_rpow`: the $(1 / s)$-power norm
  form of `PaperLib.MeasureTheory.eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_top_rpow`.
* `PaperLib.MeasureTheory.eLpNorm'_rpow_le_eLpNorm'_rpow_mul_eLpNorm'_rpow`: the real-valued
  `eLpNorm'` interpolation inequality for functions in $L^l(\mu) \cap L^m(\mu)$.
* `PaperLib.MeasureTheory.MemLp.of_eLpNorm_le_of_le`: membership in $L^s(\mu)$ from membership in
  $L^l(\mu)$ and $L^m(\mu)$ for real exponents $0 < l \le s \le m$.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, `doi:10.1007/978-0-387-70914-7`.
* L. Grafakos, *Classical Fourier Analysis*, Springer, New York, 2014,
  `doi:10.1007/978-1-4939-1194-3`.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer-Verlag, Berlin, 1961,
  `doi:10.1007/978-3-642-64971-4`.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*,
  Springer, Cham, 2018, `doi:10.1007/978-3-319-78337-6`.
* Hariprasad M, *Convex Holder bound and its applications*, arXiv:2511.21765 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open _root_.MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section Interpolation

variable {α : Type*} {E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {f : α → E}

/-- **Convex Hölder interpolation inequality ($L^p$ log-convexity)** for finite exponents
$0 < l < s < m$:
\[
  (\|f\|_{L^s(\mu)})^s \le
    (\|f\|_{L^l(\mu)})^{l \frac{m - s}{m - l}} \,
    (\|f\|_{L^m(\mu)})^{m \frac{s - l}{m - l}}.
\]
-/
theorem eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m) :
    eLpNorm f (ENNReal.ofReal s) μ ^ s ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ (l * (m - s) / (m - l)) *
        eLpNorm f (ENNReal.ofReal m) μ ^ (m * (s - l) / (m - l)) := by
  have hs : 0 < s := hl.trans hls
  have hm : 0 < m := hs.trans hsm
  have hml : 0 < m - l := sub_pos.mpr (hls.trans hsm)
  set θ : ℝ := m * (s - l) / (s * (m - l))
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ_eq : 1 - θ = l * (m - s) / (s * (m - l)) := by
    dsimp [θ]
    field_simp [hs.ne', hml.ne']
    ring
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ_eq]; positivity
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, sub_nonneg.mp h1θ0⟩
  have hp : (ENNReal.ofReal s)⁻¹ =
      ENNReal.ofReal (1 - θ) * (ENNReal.ofReal l)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal m)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos hl,
      ← ENNReal.ofReal_inv_of_pos hm, ← ENNReal.ofReal_mul h1θ0, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (mul_nonneg h1θ0 (inv_nonneg.mpr hl.le))
        (mul_nonneg hθ0 (inv_nonneg.mpr hm.le))]
    congr 1
    rw [h1θ_eq]
    dsimp [θ]
    field_simp [hl.ne', hs.ne', hm.ne', hml.ne']
    ring
  have hnorm := ENNReal.rpow_le_rpow
    (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) hθ hp) hs.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h1θ_eq]
    at hnorm
  convert hnorm using 3
  · field_simp [hs.ne', hml.ne']
  · dsimp [θ]; field_simp [hs.ne', hml.ne']

/-- **Convex Hölder interpolation inequality ($L^p$ log-convexity)** in direct seminorm form for
finite exponents $0 < l < s < m$:
\[
  \|f\|_{L^s(\mu)} \le
    (\|f\|_{L^l(\mu)})^{\frac{l(m - s)}{s(m - l)}} \,
    (\|f\|_{L^m(\mu)})^{\frac{m(s - l)}{s(m - l)}}.
\]
-/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_lt
    {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m) :
    eLpNorm f (ENNReal.ofReal s) μ ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ (l * (m - s) / (s * (m - l))) *
        eLpNorm f (ENNReal.ofReal m) μ ^ (m * (s - l) / (s * (m - l))) := by
  have hs : 0 < s := hl.trans hls
  have hml : 0 < m - l := sub_pos.mpr (hls.trans hsm)
  have h1 := ENNReal.rpow_le_rpow
    (eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) hl hls hsm)
    (inv_nonneg.mpr hs.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
  convert h1 using 3 <;> field_simp [hs.ne', hml.ne']

/-- **Convex Hölder interpolation inequality at $m = \infty$** in direct seminorm form:
for $0 < l < s$,
\[
  \|f\|_{L^s(\mu)} \le (\|f\|_{L^l(\mu)})^{l / s} \, (\|f\|_{L^\infty(\mu)})^{(s - l) / s}.
\]
-/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_top_rpow
    {l s : ℝ} (hl : 0 < l) (hls : l < s) :
    eLpNorm f (ENNReal.ofReal s) μ ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ (l / s) * eLpNorm f ⊤ μ ^ ((s - l) / s) := by
  have hs : 0 < s := hl.trans hls
  set θ : ℝ := (s - l) / s
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ_eq : 1 - θ = l / s := by dsimp [θ]; field_simp [hs.ne']; ring
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ_eq]; positivity
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, sub_nonneg.mp h1θ0⟩
  have hp : (ENNReal.ofReal s)⁻¹ =
      ENNReal.ofReal (1 - θ) * (ENNReal.ofReal l)⁻¹ + ENNReal.ofReal θ * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, ← ENNReal.ofReal_inv_of_pos hs,
      ← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul h1θ0, h1θ_eq]
    congr 1
    field_simp [hl.ne', hs.ne']
  simpa only [h1θ_eq, θ] using
    eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) hθ hp

/-- **Convex Hölder interpolation inequality at the $m = \infty$ endpoint**: for $0 < l < s$,
\[
  (\|f\|_{L^s(\mu)})^s \le (\|f\|_{L^l(\mu)})^l \, (\|f\|_{L^\infty(\mu)})^{s - l}.
\]
-/
theorem eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_top_rpow
    {l s : ℝ} (hl : 0 < l) (hls : l < s) :
    eLpNorm f (ENNReal.ofReal s) μ ^ s ≤
      eLpNorm f (ENNReal.ofReal l) μ ^ l * eLpNorm f ⊤ μ ^ (s - l) := by
  have hs : 0 < s := hl.trans hls
  have h1 := ENNReal.rpow_le_rpow
    (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_top_rpow (f := f) (μ := μ) hl hls) hs.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    div_mul_cancel₀ l hs.ne', div_mul_cancel₀ (s - l) hs.ne'] at h1

/-- **Real-valued convex Hölder interpolation inequality** for `eLpNorm'` when `f` is
`AEStronglyMeasurable` with finite `eLpNorm` at exponents $l$ and $m$ ($0 < l < s < m$). -/
theorem eLpNorm'_rpow_le_eLpNorm'_rpow_mul_eLpNorm'_rpow
    (hf : AEStronglyMeasurable f μ) {l s m : ℝ} (hl : 0 < l) (hls : l < s) (hsm : s < m)
    (hl_top : eLpNorm f (ENNReal.ofReal l) μ ≠ ⊤)
    (hm_top : eLpNorm f (ENNReal.ofReal m) μ ≠ ⊤) :
    (eLpNorm' f s μ).toReal ^ s ≤
      (eLpNorm' f l μ).toReal ^ (l * (m - s) / (m - l)) *
        (eLpNorm' f m μ).toReal ^ (m * (s - l) / (m - l)) := by
  have hs : 0 < s := hl.trans hls
  have hm : 0 < m := hs.trans hsm
  have h_enn := eLpNorm_rpow_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ) hl hls hsm
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal hm.le] at h_enn
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hl).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hl.le] at hl_top
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hm.le] at hm_top
  have h_exp₁ : 0 ≤ l * (m - s) / (m - l) :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hsm.le)) (sub_nonneg.mpr (hls.trans hsm).le)
  have h_exp₂ : 0 ≤ m * (s - l) / (m - l) :=
    div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hls.le)) (sub_nonneg.mpr (hls.trans hsm).le)
  have h_rhs_ne_top :
      eLpNorm' f l μ ^ (l * (m - s) / (m - l)) * eLpNorm' f m μ ^ (m * (s - l) / (m - l)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h_exp₁ hl_top)
      (ENNReal.rpow_ne_top_of_nonneg h_exp₂ hm_top)
  have h_toReal := ENNReal.toReal_mono h_rhs_ne_top h_enn
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    at h_toReal
  exact h_toReal

/-- **Membership interpolation for `MemLp`**: if $0 < l \le s \le m$ and
$f \in L^l(\mu) \cap L^m(\mu)$, then $f \in L^s(\mu)$. -/
theorem MemLp.of_eLpNorm_le_of_le {l s m : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsm : s ≤ m)
    (hfl : MemLp f (ENNReal.ofReal l) μ) (hfm : MemLp f (ENNReal.ofReal m) μ) :
    MemLp f (ENNReal.ofReal s) μ :=
  hfl.of_le_of_le hfm (ENNReal.ofReal_pos.mpr hl).ne' (ENNReal.ofReal_le_ofReal hls)
    (ENNReal.ofReal_le_ofReal hsm)

end Interpolation

end PaperLib.MeasureTheory

end
