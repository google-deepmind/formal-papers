module

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic

import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Clamped
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.HermiteBasis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Hall--Meyer (1976) $5 / 384$ Uniform $C^4$ Error Bound for Clamped Cubic Splines

Delegates to `PaperLib.CubicSpline` (`HermiteBasis` and `Clamped`): single-panel cubic Hermite
Cauchy/Rolle remainder and `(1 / 384) * M₄ * h ^ 4` bound, left and right Peano/Taylor integral
residual bounds for nodal slopes, `O(h^3)` nodal slope error control via the strictly diagonally
dominant tridiagonal system, and the Hall--Meyer `(5 / 384) * M₄ * h ^ 4` uniform $C^4$ error
bound.

## Main declarations

* `NumericalAnalysis.exists_sub_hermiteCubicPanel_eq`,
  `NumericalAnalysis.abs_sub_hermiteCubicPanel_le`,
  `NumericalAnalysis.abs_hermite_right_residual_le`,
  `NumericalAnalysis.abs_hermite_left_residual_le`,
  `NumericalAnalysis.abs_deriv_sub_splineSlopes_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSpline_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSplineFn_le`,
  `NumericalAnalysis.abs_sub_clampedCubicSplineFn_le_of_contDiff`

## References

* J. S. C. Prentice, *Determining the Rolle function in Hermite interpolatory approximation by
  solving an appropriate differential equation*, arXiv:2303.04882 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Set
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Hall--Meyer (1976) Uniform $C^4$ Error Bound -/

section HallMeyer

private lemma derivWithin_Icc_eq_deriv {f : ℝ → ℝ} {U : Set ℝ} {a b z : ℝ} (hab : a < b)
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U) (hz : z ∈ Icc a b) :
    derivWithin f (Icc a b) z = deriv f z :=
  ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt
    (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab z hz)

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} {a b z : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    {k : ℕ} (hk : k ≤ 4) (hz : z ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) z = iteratedDeriv k f z :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.contDiffAt (hU.mem_nhds (hsub hz))).of_le (mod_cast hk)) hz

private lemma hermitePoly_eq_hermiteCubicPanelPoly {a b : ℝ} (hab : a ≠ b) (fa fb da db : ℝ) :
    PaperLib.CubicSpline.hermitePoly a b fa fb da db =
      hermiteCubicPanelPoly a b fa fb da db :=
  eq_hermiteCubicPanelPoly_of_natDegree_le_three hab
    (PaperLib.CubicSpline.natDegree_hermitePoly_le a b fa fb da db)
    (PaperLib.CubicSpline.eval_hermitePoly_left a b fa fb da db)
    (PaperLib.CubicSpline.eval_hermitePoly_right hab fa fb da db)
    (PaperLib.CubicSpline.eval_derivative_hermitePoly_left a b fa fb da db)
    (PaperLib.CubicSpline.eval_derivative_hermitePoly_right hab fa fb da db)

private lemma isClampedCubicSplineOn_clampedSpline {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) :
    IsClampedCubicSplineOn x y df₀ dfN (_root_.CubicSpline.clampedSpline x y df₀ dfN) := by
  have hcd := _root_.CubicSpline.contDiff_two_clampedSpline hx y df₀ dfN
  refine ⟨hcd.contDiffOn, ?_, _root_.CubicSpline.clampedSpline_apply_knot hx y df₀ dfN, ?_, ?_⟩
  · intro k
    refine ⟨PaperLib.CubicSpline.panelHermitePoly x y
        (_root_.CubicSpline.splineDerivs x y df₀ dfN) k, ?_, fun t ht ↦ ?_⟩
    · rw [PaperLib.CubicSpline.panelHermitePoly_def]
      exact PaperLib.CubicSpline.natDegree_hermitePoly_le ..
    · exact _root_.CubicSpline.clampedSpline_eq_eval_panelHermitePoly hx y df₀ dfN k ht
  · have h0 := (hcd.differentiable (by norm_num) (x 0)).hasDerivAt
    rw [_root_.CubicSpline.deriv_clampedSpline_zero hx y df₀ dfN] at h0
    exact h0.hasDerivWithinAt
  · have hN := (hcd.differentiable (by norm_num) (x (Fin.last (m + 1)))).hasDerivAt
    rw [_root_.CubicSpline.deriv_clampedSpline_last hx y df₀ dfN] at hN
    exact hN.hasDerivWithinAt

private lemma eqOn_clampedSpline_clampedCubicSpline {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) :
    EqOn (_root_.CubicSpline.clampedSpline x y df₀ dfN) (clampedCubicSpline x y df₀ dfN)
      (Icc (x 0) (x (Fin.last (m + 1)))) :=
  eqOn_of_isClampedCubicSplineOn (by omega : 1 ≤ m + 1) hx
    (isClampedCubicSplineOn_clampedSpline hx y df₀ dfN)

private lemma extendSlopes_splineSlopes_eq_splineDerivs {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) (k : Fin (m + 2)) :
    extendSlopes df₀ dfN (splineSlopes x y df₀ dfN) k =
      _root_.CubicSpline.splineDerivs x y df₀ dfN k := by
  let I := Icc (x 0) (x (Fin.last (m + 1)))
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hx0N
  have hkI : x k ∈ I := ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
  have heq := eqOn_clampedSpline_clampedCubicSpline hx y df₀ dfN
  have h1 : HasDerivWithinAt (_root_.CubicSpline.clampedSpline x y df₀ dfN)
      (_root_.CubicSpline.splineDerivs x y df₀ dfN k) I (x k) := by
    have hd := ((_root_.CubicSpline.contDiff_two_clampedSpline hx y df₀ dfN).differentiable
      (by norm_num) (x k)).hasDerivAt
    rw [_root_.CubicSpline.deriv_clampedSpline_apply_knot hx y df₀ dfN k] at hd
    exact hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt (clampedCubicSpline x y df₀ dfN)
      (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN) k) I (x k) := by
    rw [clampedCubicSpline_def]
    exact (hasDerivAt_piecewiseCubicHermite_node (by omega : 1 ≤ m + 1) hx y _
      k).hasDerivWithinAt
  exact (h2.derivWithin (huniq (x k) hkI)).symm.trans
    ((derivWithin_congr heq (heq hkI)).symm.trans (h1.derivWithin (huniq (x k) hkI)))

/-- Exact Cauchy/Rolle remainder for single-panel cubic Hermite interpolation: for `t ∈ (a, b)`,
`f t - H t = f⁽⁴⁾(ξ) / 24 * (t - a)² * (b - t)²` for some `ξ ∈ (a, b)`. -/
theorem exists_sub_hermiteCubicPanel_eq {f : ℝ → ℝ} {U : Set ℝ} {a b t : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (ht : t ∈ Ioo a b) :
    ∃ ξ ∈ Ioo a b,
      f t - hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b) t =
        iteratedDeriv 4 f ξ / 24 * (t - a) ^ 2 * (b - t) ^ 2 := by
  obtain ⟨ξ, hξ, heq⟩ :=
    PaperLib.CubicSpline.exists_hermitePoly_error_eq hab (hf.mono hsub) ht
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    hermitePoly_eq_hermiteCubicPanelPoly hab.ne, ← hermiteCubicPanel_def,
    iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl
      (Ioo_subset_Icc_self hξ)] at heq
  exact ⟨ξ, hξ, heq⟩

/-- Sharp single-panel cubic Hermite error bound `(1 / 384) * M₄ * (b - a) ^ 4`. -/
theorem abs_sub_hermiteCubicPanel_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - hermiteCubicPanel a b (f a) (f b) (deriv f a) (deriv f b) t| ≤
      (1 / 384 : ℝ) * M₄ * (b - a) ^ 4 := by
  have hM₄' : ∀ z ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl hz]
    exact hM₄ z hz
  have h := PaperLib.CubicSpline.abs_sub_eval_hermitePoly_le_max hab (hf.mono hsub) hM₄' ht
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    hermitePoly_eq_hermiteCubicPanelPoly hab.ne, ← hermiteCubicPanel_def] at h
  exact h.trans_eq (by ring)

/-- Right-panel Taylor integral residual bound on `[a, b]`:
`|3 * (f b - f a) / (b - a) - 2 * f'(a) - f'(b) - (b - a) / 2 * f''(a)| ≤ M₄ / 24 * (b - a)^3`. -/
theorem abs_hermite_right_residual_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - 2 * deriv f a - deriv f b -
        (b - a) / 2 * iteratedDeriv 2 f a| ≤ M₄ / 24 * (b - a) ^ 3 := by
  have hM₄' : ∀ z ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl hz]
    exact hM₄ z hz
  have h := _root_.CubicSpline.abs_panel_peano_right_le le_rfl hab le_rfl (hf.mono hsub) hM₄'
  dsimp only at h
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf (by omega)
      (left_mem_Icc.mpr hab.le)] at h
  simpa [mul_div_assoc', sub_right_comm] using h

/-- Left-panel Taylor integral residual bound on `[a, b]`:
`|3 * (f b - f a) / (b - a) - f'(a) - 2 * f'(b) + (b - a) / 2 * f''(b)| ≤ M₄ / 24 * (b - a)^3`. -/
theorem abs_hermite_left_residual_le {f : ℝ → ℝ} {U : Set ℝ} {a b M₄ : ℝ}
    (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc a b, |iteratedDeriv 4 f z| ≤ M₄) :
    |3 * (f b - f a) / (b - a) - deriv f a - 2 * deriv f b +
        (b - a) / 2 * iteratedDeriv 2 f b| ≤ M₄ / 24 * (b - a) ^ 3 := by
  have hM₄' : ∀ z ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf le_rfl hz]
    exact hM₄ z hz
  have h := _root_.CubicSpline.abs_panel_peano_left_le le_rfl hab le_rfl (hf.mono hsub) hM₄'
  dsimp only at h
  rw [derivWithin_Icc_eq_deriv hab hU hsub hf (left_mem_Icc.mpr hab.le),
    derivWithin_Icc_eq_deriv hab hU hsub hf (right_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_eq_iteratedDeriv hab hU hsub hf (by omega)
      (right_mem_Icc.mpr hab.le)] at h
  simpa [mul_div_assoc'] using h

/-- Uniform `O(h^3)` nodal slope error bound for clamped cubic spline interpolation:
`|f'(x k) - s'(x k)| ≤ M₄ / 24 * h ^ 3` at every node `k : Fin (N + 1)`. -/
theorem abs_deriv_sub_splineSlopes_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h) (k : Fin (N + 1)) :
    |deriv f (x k) - extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last N)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))) k| ≤
      M₄ / 24 * h ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have hM₄_nn : 0 ≤ M₄ :=
    (abs_nonneg _).trans (hM₄ (x 0) (left_mem_Icc.mpr hx0N.le))
  have hL : ∀ z ∈ Icc (x 0) (x (Fin.last (m + 1))),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last (m + 1)))) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx0N hU hsub hf le_rfl hz]
    exact hM₄ z hz
  have hbd := _root_.CubicSpline.abs_splineDerivs_sub_derivWithin_le hx (hf.mono hsub) hL k
  have hkI : ∀ j : Fin (m + 2), x j ∈ Icc (x 0) (x (Fin.last (m + 1))) := fun j ↦
    ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
  dsimp only at hbd
  rw [derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI 0),
    derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI (Fin.last (m + 1))),
    derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI k),
    ← extendSlopes_splineSlopes_eq_splineDerivs hx (fun j ↦ f (x j)) (deriv f (x 0))
      (deriv f (x (Fin.last (m + 1)))) k,
    abs_sub_comm] at hbd
  have hmax : _root_.CubicSpline.maxSplineStep x ≤ h :=
    _root_.CubicSpline.maxSplineStep_le_iff.mpr fun j ↦ by
      rw [_root_.CubicSpline.splineStep_def]; exact hh j
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (_root_.CubicSpline.maxSplineStep_nonneg hx) hmax 3)
    (div_nonneg hM₄_nn (by norm_num)))

/-- **Hall--Meyer (1976) $5 / 384$ uniform $C^4$ error bound**: any `s` satisfying
`IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s` approximates `f`
uniformly on `[x 0, x (Fin.last N)]` with error at most `(5 / 384) * M₄ * h ^ 4`. -/
theorem abs_sub_clampedCubicSpline_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f s : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    (hs : IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) s)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - s t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have hM₄_nn : 0 ≤ M₄ :=
    (abs_nonneg _).trans (hM₄ (x 0) (left_mem_Icc.mpr hx0N.le))
  have hL : ∀ z ∈ Icc (x 0) (x (Fin.last (m + 1))),
      |iteratedDerivWithin 4 f (Icc (x 0) (x (Fin.last (m + 1)))) z| ≤ M₄ := fun z hz ↦ by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx0N hU hsub hf le_rfl hz]
    exact hM₄ z hz
  have hbd := _root_.CubicSpline.abs_clampedSpline_sub_le_hallMeyer hx (hf.mono hsub) hL ht
  have hkI : ∀ j : Fin (m + 2), x j ∈ Icc (x 0) (x (Fin.last (m + 1))) := fun j ↦
    ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
  dsimp only at hbd
  rw [derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI 0),
    derivWithin_Icc_eq_deriv hx0N hU hsub hf (hkI (Fin.last (m + 1)))] at hbd
  have hs_eq : s t = _root_.CubicSpline.clampedSpline x (fun j ↦ f (x j))
      (deriv f (x 0)) (deriv f (x (Fin.last (m + 1)))) t :=
    (eqOn_of_isClampedCubicSplineOn hN hx hs ht).trans
      ((eqOn_clampedSpline_clampedCubicSpline hx (f ∘ x) (deriv f (x 0))
        (deriv f (x (Fin.last (m + 1)))) ht).symm)
  have hmax : _root_.CubicSpline.maxSplineStep x ≤ h :=
    _root_.CubicSpline.maxSplineStep_le_iff.mpr fun j ↦ by
      rw [_root_.CubicSpline.splineStep_def]; exact hh j
  rw [hs_eq, abs_sub_comm]
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (_root_.CubicSpline.maxSplineStep_nonneg hx) hmax 4)
    (by positivity))

/-- Hall--Meyer $5 / 384$ uniform $C^4$ error bound specialized to `clampedCubicSplineFn x f`. -/
theorem abs_sub_clampedCubicSplineFn_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {U : Set ℝ} {M₄ h : ℝ}
    (hU : IsOpen U) (hsub : Icc (x 0) (x (Fin.last N)) ⊆ U) (hf : ContDiffOn ℝ 4 f U)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - clampedCubicSplineFn x f t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 :=
  abs_sub_clampedCubicSpline_le hN hx hU hsub hf hM₄ hh
    (by rw [clampedCubicSplineFn_def]; exact isClampedCubicSplineOn_clampedCubicSpline hN hx _ _ _)
    ht

/-- Hall--Meyer $5 / 384$ uniform $C^4$ error bound for globally `C^4` functions. -/
theorem abs_sub_clampedCubicSplineFn_le_of_contDiff {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} {M₄ h : ℝ} (hf : ContDiff ℝ 4 f)
    (hM₄ : ∀ z ∈ Icc (x 0) (x (Fin.last N)), |iteratedDeriv 4 f z| ≤ M₄)
    (hh : ∀ i : Fin N, x i.succ - x i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    |f t - clampedCubicSplineFn x f t| ≤ (5 / 384 : ℝ) * M₄ * h ^ 4 :=
  abs_sub_clampedCubicSplineFn_le hN hx isOpen_univ (subset_univ _) hf.contDiffOn hM₄ hh ht

end HallMeyer

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem clampedCubicSplineFn_onePanel_quartic_witness :
    let x : Fin 2 → ℝ := fun k ↦ (k : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      (∀ z ∈ Icc (x 0) (x (Fin.last 1)), |iteratedDeriv 4 f z| ≤ 24) ∧
      clampedCubicSplineFn x f (1 / 2) = 0 ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| = 1 / 16 ∧
      (1 / 16 : ℝ) = (1 / 384 : ℝ) * 24 * 1 ^ 4 ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ≤ (5 / 384 : ℝ) * 24 * 1 ^ 4 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hM : ∀ z ∈ Icc (x 0) (x (Fin.last 1)), |iteratedDeriv 4 f z| ≤ 24 := fun z _ ↦ by
    rw [show f = (· ^ 4) from rfl, iteratedDeriv_pow]; norm_num
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd1 : deriv f (x (Fin.last 1)) = 4 := by simp [f, x]
  have hs : clampedCubicSplineFn x f (1 / 2) = 0 := by
    rw [clampedCubicSplineFn_def, clampedCubicSpline_def,
      piecewiseCubicHermite_eq_panel (le_refl 1) hx _ _ (0 : Fin 1) (by simp [x]; norm_num)]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, extendSlopes_zero,
      show (1 : Fin 2) = Fin.last 1 from rfl, extendSlopes_last (le_refl 1), hd0, hd1,
      hermiteCubicPanel_def, hermiteCubicPanelPoly_def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Function.comp_apply, f, x]
    norm_num
  refine ⟨hx, hM, hs, ?_, by norm_num, ?_⟩ <;> [norm_num [f, hs]; norm_num [f, hs]]

private theorem clampedCubicSplineFn_twoPanel_cubic_witness :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    StrictMono x ∧
      EqOn (clampedCubicSplineFn x (fun t ↦ t ^ 3)) (fun t ↦ t ^ 3) (Icc 0 2) := by
  intro x
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hdeg : (Polynomial.X ^ 3 : ℝ[X]).natDegree ≤ 3 := by simp
  refine ⟨hx, fun t ht ↦ ?_⟩
  have h := clampedCubicSplineFn_eqOn_of_natDegree_le_three (by omega : 1 ≤ 2) hx hdeg
    (by simpa [x] using ht)
  simpa using h

private theorem clampedCubicSplineFn_twoPanel_quartic_witness :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      IsClampedCubicSplineOn x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (clampedCubicSplineFn x f) ∧
      0 < |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ∧
      |f (1 / 2) - clampedCubicSplineFn x f (1 / 2)| ≤ (5 / 384 : ℝ) * 24 * 1 ^ 4 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd2 : deriv f (x (Fin.last 2)) = 32 := by
    have h := (hasDerivAt_pow 4 (x (Fin.last 2))).deriv
    simp [f, x] at h ⊢; linarith
  have hsol : splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) = fun _ ↦ 4 := by
    refine (eq_splineSlopes_of_splineSlopeOperator_eq hx ?_).symm
    ext j; fin_cases j
    rw [splineSlopeOperator_apply, splineSlopeRHS_apply, hd0, hd2]
    simp [splineSlopeMu_def, splineSlopeLambda_def, extendSlopes_def, f, x]
    norm_num
  have hs : clampedCubicSplineFn x f (1 / 2) = 0 := by
    rw [clampedCubicSplineFn_def, clampedCubicSpline_def,
      piecewiseCubicHermite_eq_panel (by omega : 1 ≤ 2) hx _ _ (0 : Fin 2)
        (by simp [x]; norm_num)]
    have h0 : extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))) (0 : Fin 2).castSucc =
        0 := by simp [hd0]
    have h1 : extendSlopes (deriv f (x 0)) (deriv f (x (Fin.last 2)))
        (splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2)))) (0 : Fin 2).succ =
        4 := by
      have hsuc : (0 : Fin 2).succ = ⟨(0 : Fin 1).val + 1, by omega⟩ := Fin.ext rfl
      rw [hsuc, extendSlopes_interior, hsol]
    rw [h0, h1]
    simp [hermiteCubicPanel_def, hermiteCubicPanelPoly_def, f, x]
    norm_num
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [clampedCubicSplineFn_def]
    exact isClampedCubicSplineOn_clampedCubicSpline (by omega : 1 ≤ 2) hx _ _ _
  · norm_num [f, hs]
  · norm_num [f, hs]

private theorem clampedCubicSplineFn_twoPanel_asymmetric_witness :
    let x : Fin 3 → ℝ := fun k ↦ if k.val = 0 then 0 else if k.val = 1 then 1 else 3
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    StrictMono x ∧
      splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) 0 = 3 ∧
      |deriv f (x 1) -
        splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) 0| = 1 ∧
      (1 : ℝ) ≤ 24 / 24 * 2 ^ 3 := by
  intro x f
  have hx : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def, x]
  have hd0 : deriv f (x 0) = 0 := by simp [f, x]
  have hd1 : deriv f (x 1) = 4 := by simp [f, x]
  have hd2 : deriv f (x (Fin.last 2)) = 108 := by
    have h := (hasDerivAt_pow 4 (x (Fin.last 2))).deriv
    simp [f, x] at h ⊢; linarith
  have hsol : splineSlopes x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last 2))) = fun _ ↦ 3 := by
    refine (eq_splineSlopes_of_splineSlopeOperator_eq hx ?_).symm
    ext j; fin_cases j
    rw [splineSlopeOperator_apply, splineSlopeRHS_apply, hd0, hd2]
    simp [splineSlopeMu_def, splineSlopeLambda_def, extendSlopes_def, f, x]
    norm_num
  refine ⟨hx, by rw [hsol], ?_, by norm_num⟩
  rw [hd1, hsol]
  norm_num

end Witnesses

end NumericalAnalysis

