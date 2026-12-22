module

public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline.Interpolant
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First and Second Derivative Operators and Global $C^2(\mathbb{R})$ Regularity

Higher-order differentiability and global $C^2(\mathbb{R})$ regularity of
`NumericalAnalysis.naturalCubicSpline` on $[a, b]$ ($a < b$, $n \in \mathbb{N}$), proved under
standard Lean axioms:

1. **Derivative operators** (`splineCellDeriv`, `splineCellSecondDeriv`, `naturalCubicSplineDeriv`,
   `naturalCubicSplineSecondDeriv`): piecewise quadratic and affine $\mathbb{R}$-linear operators
   with constant/zero exterior extensions and knot continuity from `splineMoments_tridiag`.
2. **Global $C^2(\mathbb{R})$ regularity** (`hasDerivAt_naturalCubicSpline`,
   `hasDerivAt_naturalCubicSplineDeriv`, `contDiff_naturalCubicSpline`): two-sided differentiability
   across all knots, `ContDiff ℝ 2`, and affine derivative identities.
3. **Witnesses and $C^3$ sharpness** (`naturalCubicSplineDeriv_witness_fin3_bump`,
   `not_differentiableAt_naturalCubicSplineSecondDeriv_witness`): `n = 1` bump derivatives on
   `[0, 2]` and non-differentiability of `naturalCubicSplineSecondDeriv` at knot `1`.

## Main declarations

* `NumericalAnalysis.splineCellDeriv`, `NumericalAnalysis.splineCellSecondDeriv`,
  `NumericalAnalysis.naturalCubicSplineDeriv`, `NumericalAnalysis.naturalCubicSplineSecondDeriv`,
  `NumericalAnalysis.naturalCubicSplineSecondDeriv_node`.
* `NumericalAnalysis.hasDerivAt_naturalCubicSpline`, `NumericalAnalysis.deriv_naturalCubicSpline`,
  `NumericalAnalysis.hasDerivAt_naturalCubicSplineDeriv`,
  `NumericalAnalysis.deriv_naturalCubicSplineDeriv`,
  `NumericalAnalysis.continuous_naturalCubicSplineDeriv`,
  `NumericalAnalysis.continuous_naturalCubicSplineSecondDeriv`,
  `NumericalAnalysis.contDiff_naturalCubicSpline`.
* `NumericalAnalysis.naturalCubicSplineDeriv_affine`,
  `NumericalAnalysis.naturalCubicSplineSecondDeriv_affine`,
  `NumericalAnalysis.naturalCubicSplineDeriv_witness_fin3_bump`,
  `NumericalAnalysis.not_differentiableAt_naturalCubicSplineSecondDeriv_witness`.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### 1. First and Second Derivative Spline Operators -/

section DerivativeOperators

/-- Cell-wise quadratic first derivative of `NumericalAnalysis.splineCellPoly` on cell `r`. -/
noncomputable def splineCellDeriv (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t :=
    -(splineMoments a b n y r.castSucc) * (equidistantNode a b n r.succ - t) ^ 2 /
        (2 * equidistantStep a b n) +
      splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) ^ 2 /
        (2 * equidistantStep a b n) +
      (y r.succ - y r.castSucc) / equidistantStep a b n -
      equidistantStep a b n / 6 *
        (splineMoments a b n y r.succ - splineMoments a b n y r.castSucc)
  map_add' _ _ := by ext; simp only [map_add, Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineCellDeriv`. -/
theorem splineCellDeriv_def (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) :
    splineCellDeriv a b n r y = fun t ↦
      -(splineMoments a b n y r.castSucc) * (equidistantNode a b n r.succ - t) ^ 2 /
          (2 * equidistantStep a b n) +
        splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) ^ 2 /
          (2 * equidistantStep a b n) +
        (y r.succ - y r.castSucc) / equidistantStep a b n -
        equidistantStep a b n / 6 *
          (splineMoments a b n y r.succ - splineMoments a b n y r.castSucc) := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.splineCellDeriv`. -/
@[simp, grind =]
theorem splineCellDeriv_apply (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) (t : ℝ) :
    splineCellDeriv a b n r y t =
      -(splineMoments a b n y r.castSucc) * (equidistantNode a b n r.succ - t) ^ 2 /
          (2 * equidistantStep a b n) +
        splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) ^ 2 /
          (2 * equidistantStep a b n) +
        (y r.succ - y r.castSucc) / equidistantStep a b n -
        equidistantStep a b n / 6 *
          (splineMoments a b n y r.succ - splineMoments a b n y r.castSucc) := by rfl

/-- Cell-wise affine second derivative of `NumericalAnalysis.splineCellPoly` on cell `r`. -/
noncomputable def splineCellSecondDeriv (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t :=
    splineMoments a b n y r.castSucc * (equidistantNode a b n r.succ - t) /
        equidistantStep a b n +
      splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) /
        equidistantStep a b n
  map_add' _ _ := by ext; simp only [map_add, Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineCellSecondDeriv`. -/
theorem splineCellSecondDeriv_def (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) :
    splineCellSecondDeriv a b n r y = fun t ↦
      splineMoments a b n y r.castSucc * (equidistantNode a b n r.succ - t) /
          equidistantStep a b n +
        splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) /
          equidistantStep a b n := by rfl

/-- Pointwise evaluation of `NumericalAnalysis.splineCellSecondDeriv`. -/
@[simp, grind =]
theorem splineCellSecondDeriv_apply (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ)
    (t : ℝ) :
    splineCellSecondDeriv a b n r y t =
      splineMoments a b n y r.castSucc * (equidistantNode a b n r.succ - t) /
          equidistantStep a b n +
        splineMoments a b n y r.succ * (t - equidistantNode a b n r.castSucc) /
          equidistantStep a b n := by rfl

private lemma splineCellDeriv_left_eq_slope {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) : splineCellDeriv a b n 0 y a = splineLeftSlope a b n y := by
  have hne := equidistantStep_ne_zero hab n
  have hsub := equidistantNode_sub_castSucc a b n 0
  rw [Fin.castSucc_zero, equidistantNode_zero] at hsub
  rw [splineCellDeriv_apply, splineLeftSlope_def, Fin.castSucc_zero, equidistantNode_zero,
    show equidistantNode a b n (0 : Fin (n + 1)).succ - a = equidistantStep a b n from hsub,
    sub_self]; field_simp; ring

private lemma splineCellDeriv_right_eq_slope {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) :
    splineCellDeriv a b n (Fin.last n) y b = splineRightSlope a b n y := by
  have hne := equidistantStep_ne_zero hab n
  have hsub := equidistantNode_sub_castSucc a b n (Fin.last n)
  rw [Fin.succ_last, equidistantNode_last] at hsub
  rw [splineCellDeriv_apply, splineRightSlope_def, Fin.succ_last, equidistantNode_last,
    sub_self, hsub]; field_simp; ring

private lemma splineCellDeriv_interior_knot {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) (i : Fin n) :
    splineCellDeriv a b n i.castSucc y (equidistantNode a b n i.castSucc.succ) =
      splineCellDeriv a b n i.succ y (equidistantNode a b n i.succ.castSucc) := by
  have hne := equidistantStep_ne_zero hab n
  have hL := equidistantNode_sub_castSucc a b n i.castSucc
  have hR := equidistantNode_sub_castSucc a b n i.succ
  have hknot : i.succ.castSucc = i.castSucc.succ := Fin.castSucc_succ i
  rw [splineCellDeriv_apply, splineCellDeriv_apply, sub_self, hL, sub_self, ← hknot, hR, hknot]
  have hmul : equidistantStep a b n ^ 2 *
      (splineMoments a b n y i.castSucc.castSucc + 4 * splineMoments a b n y i.castSucc.succ +
        splineMoments a b n y i.succ.succ) =
      6 * (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ) := by
    rw [splineMoments_tridiag a b n y i]; field_simp
  field_simp; linarith

private lemma splineCellSecondDeriv_left_endpoint {a b : ℝ} (hab : a < b) (n : ℕ)
    (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) :
    splineCellSecondDeriv a b n r y (equidistantNode a b n r.castSucc) =
      splineMoments a b n y r.castSucc := by
  have hne := equidistantStep_ne_zero hab n
  rw [splineCellSecondDeriv_apply, equidistantNode_sub_castSucc, sub_self]; field_simp; ring

private lemma splineCellSecondDeriv_right_endpoint {a b : ℝ} (hab : a < b) (n : ℕ)
    (r : Fin (n + 1)) (y : Fin (n + 2) → ℝ) :
    splineCellSecondDeriv a b n r y (equidistantNode a b n r.succ) =
      splineMoments a b n y r.succ := by
  have hne := equidistantStep_ne_zero hab n
  rw [splineCellSecondDeriv_apply, equidistantNode_sub_castSucc, sub_self]; field_simp; ring

/-- First derivative operator `y ↦ 𝒮ₙ'(y)` of `NumericalAnalysis.naturalCubicSpline`. -/
noncomputable def naturalCubicSplineDeriv (a b : ℝ) (n : ℕ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t := if t < a then splineLeftSlope a b n y
    else if b < t then splineRightSlope a b n y
    else splineCellDeriv a b n (equidistantCell a b n t) y t
  map_add' _ _ := by
    ext t; by_cases h1 : t < a <;> by_cases h2 : b < t <;>
      simp only [Pi.add_apply, map_add, h1, h2, ↓reduceIte]
  map_smul' _ _ := by
    ext t; by_cases h1 : t < a <;> by_cases h2 : b < t <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, h1, h2, ↓reduceIte]

/-- Definitional expansion of `NumericalAnalysis.naturalCubicSplineDeriv`. -/
theorem naturalCubicSplineDeriv_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) (t : ℝ) :
    naturalCubicSplineDeriv a b n y t = if t < a then splineLeftSlope a b n y
      else if b < t then splineRightSlope a b n y
      else splineCellDeriv a b n (equidistantCell a b n t) y t := by rfl

/-- Left exterior formula for `NumericalAnalysis.naturalCubicSplineDeriv` on `(-∞, a)`. -/
theorem naturalCubicSplineDeriv_of_lt_left {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ) {t : ℝ}
    (ht : t < a) : naturalCubicSplineDeriv a b n y t = splineLeftSlope a b n y := by
  simp only [naturalCubicSplineDeriv_def, ht, ↓reduceIte]

/-- Right exterior formula for `NumericalAnalysis.naturalCubicSplineDeriv` on `(b, ∞)` (`a ≤ b`). -/
theorem naturalCubicSplineDeriv_of_gt_right {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : b < t) :
    naturalCubicSplineDeriv a b n y t = splineRightSlope a b n y := by
  simp only [naturalCubicSplineDeriv_def, not_lt.mpr (hab.trans ht.le), ht, ↓reduceIte]

/-- Interior `[a, b]` cell formula for `NumericalAnalysis.naturalCubicSplineDeriv`. -/
theorem naturalCubicSplineDeriv_of_mem_Icc {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    naturalCubicSplineDeriv a b n y t = splineCellDeriv a b n (equidistantCell a b n t) y t := by
  simp only [naturalCubicSplineDeriv_def, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]

private lemma activeCellBranch_eq_of_mem_Icc_cell {a b : ℝ} (hab : a < b) {n : ℕ}
    {f : ℝ → ℝ} {fC : Fin (n + 1) → ℝ → ℝ}
    (hIcc : ∀ {t}, t ∈ Set.Icc a b → f t = fC (equidistantCell a b n t) t)
    (hknot : ∀ i : Fin n, fC i.castSucc (equidistantNode a b n i.castSucc.succ) =
      fC i.succ (equidistantNode a b n i.succ.castSucc))
    (r : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)) :
    f t = fC r t := by
  rw [hIcc ⟨(equidistantNode_mem_Icc hab.le n r.castSucc).1.trans ht.1,
    ht.2.trans (equidistantNode_mem_Icc hab.le n r.succ).2⟩]
  rcases ht.2.eq_or_lt with rfl | hlt
  · by_cases hr : (r : ℕ) < n
    · let i : Fin n := ⟨r.val, hr⟩
      have hcast : i.castSucc = r := Fin.ext rfl
      have hico : equidistantNode a b n r.succ ∈
          Set.Ico (equidistantNode a b n i.succ.castSucc)
            (equidistantNode a b n i.succ.succ) := by
        rw [Fin.castSucc_succ, hcast]; exact ⟨le_rfl, equidistantNode_castSucc_lt_succ hab n i.succ⟩
      rw [equidistantCell_of_mem_Ico hab n i.succ hico, ← hcast, ← Fin.castSucc_succ, ← hknot i]
      simp only [Fin.castSucc_succ]
    · have hrlast : r = Fin.last n := by ext; simp only [Fin.val_last]; omega
      subst hrlast; rw [Fin.succ_last, equidistantNode_last, equidistantCell_right_endpoint hab n]
  · rw [equidistantCell_of_mem_Ico hab n r ⟨ht.1, hlt⟩]

/-- Cell-wise quadratic formula for `NumericalAnalysis.naturalCubicSplineDeriv` on closed cells. -/
theorem naturalCubicSplineDeriv_of_mem_Icc_cell {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) (r : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)) :
    naturalCubicSplineDeriv a b n y t = splineCellDeriv a b n r y t :=
  activeCellBranch_eq_of_mem_Icc_cell (f := naturalCubicSplineDeriv a b n y)
    (fC := fun r ↦ splineCellDeriv a b n r y) hab
    (fun h ↦ naturalCubicSplineDeriv_of_mem_Icc y h) (splineCellDeriv_interior_knot hab y) r ht

/-- Left closed-ray formula for `NumericalAnalysis.naturalCubicSplineDeriv` on `(-∞, a]`. -/
theorem naturalCubicSplineDeriv_of_le_left {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : t ≤ a) :
    naturalCubicSplineDeriv a b n y t = splineLeftSlope a b n y := by
  rcases ht.eq_or_lt with hta | hlt
  · have hmem : a ∈ Set.Icc (equidistantNode a b n (0 : Fin (n + 1)).castSucc)
        (equidistantNode a b n (0 : Fin (n + 1)).succ) := by
      rw [Fin.castSucc_zero, equidistantNode_zero]
      exact ⟨le_rfl, (equidistantNode_zero a b n ▸ equidistantNode_castSucc_lt_succ hab n 0).le⟩
    rw [hta, naturalCubicSplineDeriv_of_mem_Icc_cell hab y 0 hmem,
      splineCellDeriv_left_eq_slope hab n y]
  · exact naturalCubicSplineDeriv_of_lt_left y hlt

/-- Right closed-ray formula for `NumericalAnalysis.naturalCubicSplineDeriv` on `[b, ∞)`. -/
theorem naturalCubicSplineDeriv_of_ge_right {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : b ≤ t) :
    naturalCubicSplineDeriv a b n y t = splineRightSlope a b n y := by
  rcases ht.eq_or_lt with hbt | hlt
  · have hmem : b ∈ Set.Icc (equidistantNode a b n (Fin.last n).castSucc)
        (equidistantNode a b n (Fin.last n).succ) := by
      rw [Fin.succ_last, equidistantNode_last]
      exact ⟨(equidistantNode_last a b n ▸
        equidistantNode_castSucc_lt_succ hab n (Fin.last n)).le, le_rfl⟩
    rw [← hbt, naturalCubicSplineDeriv_of_mem_Icc_cell hab y (Fin.last n) hmem,
      splineCellDeriv_right_eq_slope hab n y]
  · exact naturalCubicSplineDeriv_of_gt_right hab.le y hlt

/-- Second derivative operator `y ↦ 𝒮ₙ''(y)` of `NumericalAnalysis.naturalCubicSpline`. -/
noncomputable def naturalCubicSplineSecondDeriv (a b : ℝ) (n : ℕ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun y t := if t < a then 0 else if b < t then 0
    else splineCellSecondDeriv a b n (equidistantCell a b n t) y t
  map_add' _ _ := by
    ext t; by_cases h1 : t < a <;> by_cases h2 : b < t <;>
      simp only [Pi.add_apply, map_add, h1, h2, ↓reduceIte, add_zero]
  map_smul' _ _ := by
    ext t; by_cases h1 : t < a <;> by_cases h2 : b < t <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, h1, h2, ↓reduceIte,
        mul_zero]

/-- Definitional expansion of `NumericalAnalysis.naturalCubicSplineSecondDeriv`. -/
theorem naturalCubicSplineSecondDeriv_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) (t : ℝ) :
    naturalCubicSplineSecondDeriv a b n y t = if t < a then 0 else if b < t then 0
      else splineCellSecondDeriv a b n (equidistantCell a b n t) y t := by rfl

/-- Left exterior vanishing of `NumericalAnalysis.naturalCubicSplineSecondDeriv` on `(-∞, a)`. -/
@[simp, grind =]
theorem naturalCubicSplineSecondDeriv_of_lt_left {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t < a) : naturalCubicSplineSecondDeriv a b n y t = 0 := by
  simp only [naturalCubicSplineSecondDeriv_def, ht, ↓reduceIte]

/-- Right exterior vanishing of `NumericalAnalysis.naturalCubicSplineSecondDeriv` on `(b, ∞)`. -/
@[simp, grind =]
theorem naturalCubicSplineSecondDeriv_of_gt_right {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : b < t) :
    naturalCubicSplineSecondDeriv a b n y t = 0 := by
  simp only [naturalCubicSplineSecondDeriv_def, not_lt.mpr (hab.trans ht.le), ht, ↓reduceIte]

/-- Interior `[a, b]` cell formula for `NumericalAnalysis.naturalCubicSplineSecondDeriv`. -/
theorem naturalCubicSplineSecondDeriv_of_mem_Icc {a b : ℝ} {n : ℕ} (y : Fin (n + 2) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    naturalCubicSplineSecondDeriv a b n y t =
      splineCellSecondDeriv a b n (equidistantCell a b n t) y t := by
  simp only [naturalCubicSplineSecondDeriv_def, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]

/-- Cell-wise affine formula for `NumericalAnalysis.naturalCubicSplineSecondDeriv` on closed
cells. -/
theorem naturalCubicSplineSecondDeriv_of_mem_Icc_cell {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) (r : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)) :
    naturalCubicSplineSecondDeriv a b n y t = splineCellSecondDeriv a b n r y t :=
  activeCellBranch_eq_of_mem_Icc_cell (f := naturalCubicSplineSecondDeriv a b n y)
    (fC := fun r ↦ splineCellSecondDeriv a b n r y) hab
    (fun h ↦ naturalCubicSplineSecondDeriv_of_mem_Icc y h)
    (fun i ↦ by
      rw [splineCellSecondDeriv_right_endpoint hab n i.castSucc,
        splineCellSecondDeriv_left_endpoint hab n i.succ, Fin.castSucc_succ]) r ht

/-- Nodal evaluation of `NumericalAnalysis.naturalCubicSplineSecondDeriv` recovers the moments. -/
@[simp, grind =]
theorem naturalCubicSplineSecondDeriv_node {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) (r : Fin (n + 2)) :
    naturalCubicSplineSecondDeriv a b n y (equidistantNode a b n r) = splineMoments a b n y r := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · rw [← Fin.succ_last]
    have hmem : equidistantNode a b n (Fin.last n).succ ∈ Set.Icc
        (equidistantNode a b n (Fin.last n).castSucc) (equidistantNode a b n (Fin.last n).succ) :=
      ⟨(equidistantNode_castSucc_lt_succ hab n (Fin.last n)).le, le_rfl⟩
    rw [naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab y (Fin.last n) hmem,
      splineCellSecondDeriv_right_endpoint hab n (Fin.last n)]
  · have hmem : equidistantNode a b n i.castSucc ∈
        Set.Icc (equidistantNode a b n i.castSucc) (equidistantNode a b n i.succ) :=
      ⟨le_rfl, (equidistantNode_castSucc_lt_succ hab n i).le⟩
    rw [naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab y i hmem,
      splineCellSecondDeriv_left_endpoint hab n i]

/-- Left closed-ray vanishing of `NumericalAnalysis.naturalCubicSplineSecondDeriv` on `(-∞, a]`. -/
theorem naturalCubicSplineSecondDeriv_of_le_left {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : t ≤ a) :
    naturalCubicSplineSecondDeriv a b n y t = 0 := by
  rcases ht.eq_or_lt with hta | hlt
  · simpa [hta] using naturalCubicSplineSecondDeriv_node hab n y 0
  · exact naturalCubicSplineSecondDeriv_of_lt_left y hlt

/-- Right closed-ray vanishing of `NumericalAnalysis.naturalCubicSplineSecondDeriv` on `[b, ∞)`. -/
theorem naturalCubicSplineSecondDeriv_of_ge_right {a b : ℝ} (hab : a < b) {n : ℕ}
    (y : Fin (n + 2) → ℝ) {t : ℝ} (ht : b ≤ t) :
    naturalCubicSplineSecondDeriv a b n y t = 0 := by
  rcases ht.eq_or_lt with hbt | hlt
  · simpa [← hbt] using naturalCubicSplineSecondDeriv_node hab n y (Fin.last (n + 1))
  · exact naturalCubicSplineSecondDeriv_of_gt_right hab.le y hlt

end DerivativeOperators

/-! ### 2. Global $C^2(\mathbb{R})$ Regularity -/

section Regularity

private lemma hasDerivAt_splineCellPoly {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1))
    (y : Fin (n + 2) → ℝ) (t : ℝ) :
    HasDerivAt (splineCellPoly a b n r y) (splineCellDeriv a b n r y t) t := by
  have hne := equidistantStep_ne_zero hab n
  let M := splineMoments a b n y; let h := equidistantStep a b n
  let θL := equidistantNode a b n r.castSucc; let θR := equidistantNode a b n r.succ
  have hd1 :=
    ((((hasDerivAt_id' t).const_sub θR).pow 3).const_mul (M r.castSucc)).div_const (6 * h)
  have hd2 := ((((hasDerivAt_id' t).sub_const θL).pow 3).const_mul (M r.succ)).div_const (6 * h)
  have hd3 := (((hasDerivAt_id' t).const_sub θR).const_mul
    (y r.castSucc - M r.castSucc * h ^ 2 / 6)).div_const h
  have hd4 := (((hasDerivAt_id' t).sub_const θL).const_mul
    (y r.succ - M r.succ * h ^ 2 / 6)).div_const h
  refine (((((hd1.add hd2).add hd3).add hd4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_)
  · simp only [Pi.add_apply, Pi.pow_apply, splineCellPoly_apply]; rfl
  · dsimp only [M, h, θL, θR]; rw [splineCellDeriv_apply]; field_simp; ring

private lemma hasDerivAt_splineCellDeriv {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1))
    (y : Fin (n + 2) → ℝ) (t : ℝ) :
    HasDerivAt (splineCellDeriv a b n r y) (splineCellSecondDeriv a b n r y t) t := by
  have hne := equidistantStep_ne_zero hab n
  let M := splineMoments a b n y; let h := equidistantStep a b n
  let θL := equidistantNode a b n r.castSucc; let θR := equidistantNode a b n r.succ
  have hd1 :=
    ((((hasDerivAt_id' t).const_sub θR).pow 2).const_mul (-M r.castSucc)).div_const (2 * h)
  have hd2 := ((((hasDerivAt_id' t).sub_const θL).pow 2).const_mul (M r.succ)).div_const (2 * h)
  have hd3 := hasDerivAt_const t
    ((y r.succ - y r.castSucc) / h - h / 6 * (M r.succ - M r.castSucc))
  refine ((((hd1.add hd2).add hd3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_)
  · simp only [Pi.add_apply, Pi.pow_apply, splineCellDeriv_apply]; ring
  · dsimp only [M, h, θL, θR]; rw [splineCellSecondDeriv_apply]; field_simp; ring

private lemma hasDerivAt_interior_knot {a b : ℝ} (hab : a < b) (n : ℕ)
    {f f' : ℝ → ℝ} {fC fC' : Fin (n + 1) → ℝ → ℝ}
    (hfC : ∀ r t, t ∈ Set.Icc (equidistantNode a b n r.castSucc)
        (equidistantNode a b n r.succ) → f t = fC r t)
    (hdC : ∀ r t, HasDerivAt (fC r) (fC' r t) t)
    (hC' : ∀ r t, t ∈ Set.Icc (equidistantNode a b n r.castSucc)
        (equidistantNode a b n r.succ) → f' t = fC' r t)
    (i : Fin n) {t : ℝ} (ht_eq : t = equidistantNode a b n i.castSucc.succ) :
    HasDerivAt f (f' t) t := by
  have hlt_L : equidistantNode a b n i.castSucc.castSucc < t := by
    rw [ht_eq]; exact equidistantNode_castSucc_lt_succ hab n i.castSucc
  have hlt_R : t < equidistantNode a b n i.succ.succ := by
    rw [ht_eq, ← Fin.castSucc_succ]; exact equidistantNode_castSucc_lt_succ hab n i.succ
  have hmem_L : t ∈ Set.Icc (equidistantNode a b n i.castSucc.castSucc)
      (equidistantNode a b n i.castSucc.succ) := ⟨hlt_L.le, ht_eq.le⟩
  have hmem_R : t ∈ Set.Icc (equidistantNode a b n i.succ.castSucc)
      (equidistantNode a b n i.succ.succ) := by
    rw [Fin.castSucc_succ]; exact ⟨ht_eq.ge, hlt_R.le⟩
  have hleft : HasDerivWithinAt f (f' t) (Set.Iic t) t := by
    rw [hC' i.castSucc t hmem_L]
    refine (hdC i.castSucc t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hfC i.castSucc t hmem_L)
    filter_upwards [Icc_mem_nhdsLE hlt_L] with x hx; exact hfC i.castSucc x ⟨hx.1, ht_eq ▸ hx.2⟩
  have hright : HasDerivWithinAt f (f' t) (Set.Ici t) t := by
    rw [hC' i.succ t hmem_R]
    refine (hdC i.succ t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hfC i.succ t hmem_R)
    filter_upwards [Icc_mem_nhdsGE hlt_R] with x hx
    exact hfC i.succ x ⟨by rw [Fin.castSucc_succ, ← ht_eq]; exact hx.1, hx.2⟩
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union hright

private lemma hasDerivAt_piecewise_grid {a b : ℝ} (hab : a < b) (n : ℕ)
    {f f' fL fR fL' fR' : ℝ → ℝ} {fC fC' : Fin (n + 1) → ℝ → ℝ}
    (hfL : ∀ t ≤ a, f t = fL t) (hfR : ∀ t ≥ b, f t = fR t)
    (hfC : ∀ r t, t ∈ Set.Icc (equidistantNode a b n r.castSucc)
        (equidistantNode a b n r.succ) → f t = fC r t)
    (hdL : ∀ t, HasDerivAt fL (fL' t) t) (hdR : ∀ t, HasDerivAt fR (fR' t) t)
    (hdC : ∀ r t, HasDerivAt (fC r) (fC' r t) t)
    (hL' : ∀ t ≤ a, f' t = fL' t) (hR' : ∀ t ≥ b, f' t = fR' t)
    (hC' : ∀ r t, t ∈ Set.Icc (equidistantNode a b n r.castSucc)
        (equidistantNode a b n r.succ) → f' t = fC' r t)
    (t : ℝ) : HasDerivAt f (f' t) t := by
  by_cases hta : t < a
  · rw [hL' t hta.le]; refine (hdL t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hta] with x hx; exact hfL x (le_of_lt hx)
  · by_cases hbt : b < t
    · rw [hR' t hbt.le]; refine (hdR t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hbt] with x hx; exact hfR x (le_of_lt hx)
    · push Not at hta hbt
      rcases hta.eq_or_lt with hat_eq | hat
      · have hleft : HasDerivWithinAt f (f' t) (Set.Iic t) t := by
          rw [hL' t hat_eq.ge]
          exact (hdL t).hasDerivWithinAt.congr (fun x hx ↦ hfL x (hx.trans hat_eq.ge))
            (hfL t hat_eq.ge)
        have hright : HasDerivWithinAt f (f' t) (Set.Ici t) t := by
          have h0_lt : a < equidistantNode a b n (0 : Fin (n + 1)).succ := by
            simpa only [Fin.castSucc_zero, equidistantNode_zero] using
              equidistantNode_castSucc_lt_succ hab n 0
          have h0_lt' : t < equidistantNode a b n (0 : Fin (n + 1)).succ := by
            rw [← hat_eq]; exact h0_lt
          have hmem : t ∈ Set.Icc (equidistantNode a b n (0 : Fin (n + 1)).castSucc)
              (equidistantNode a b n (0 : Fin (n + 1)).succ) := by
            rw [Fin.castSucc_zero, equidistantNode_zero, ← hat_eq]; exact ⟨le_rfl, h0_lt.le⟩
          rw [hC' 0 t hmem]
          refine (hdC 0 t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hfC 0 t hmem)
          filter_upwards [Icc_mem_nhdsGE h0_lt'] with x hx
          exact hfC 0 x ⟨by rw [Fin.castSucc_zero, equidistantNode_zero, hat_eq]; exact hx.1, hx.2⟩
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union hright
      · rcases hbt.eq_or_lt with htb_eq | htb
        · have hleft : HasDerivWithinAt f (f' t) (Set.Iic t) t := by
            have hn_lt : equidistantNode a b n (Fin.last n).castSucc < b := by
              simpa only [Fin.succ_last, equidistantNode_last] using
                equidistantNode_castSucc_lt_succ hab n (Fin.last n)
            have hn_lt' : equidistantNode a b n (Fin.last n).castSucc < t := by
              rw [htb_eq]; exact hn_lt
            have hmem : t ∈ Set.Icc (equidistantNode a b n (Fin.last n).castSucc)
                (equidistantNode a b n (Fin.last n).succ) :=
              ⟨hn_lt'.le, by rw [Fin.succ_last, equidistantNode_last, htb_eq]⟩
            rw [hC' (Fin.last n) t hmem]
            refine (hdC (Fin.last n) t).hasDerivWithinAt.congr_of_eventuallyEq ?_
              (hfC (Fin.last n) t hmem)
            filter_upwards [Icc_mem_nhdsLE hn_lt'] with x hx
            exact hfC (Fin.last n) x
              ⟨hx.1, by rw [Fin.succ_last, equidistantNode_last, ← htb_eq]; exact hx.2⟩
          have hright : HasDerivWithinAt f (f' t) (Set.Ici t) t := by
            rw [hR' t htb_eq.ge]
            exact (hdR t).hasDerivWithinAt.congr (fun x hx ↦ hfR x (htb_eq.ge.trans hx))
              (hfR t htb_eq.ge)
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union hright
        · let r := equidistantCell a b n t
          have hcell : t ∈ Set.Icc (equidistantNode a b n r.castSucc)
              (equidistantNode a b n r.succ) := mem_Icc_equidistantCell hab n ⟨hat.le, htb.le⟩
          rcases hcell.1.eq_or_lt with htl | htl
          · have hr0 : (r : ℕ) ≠ 0 := by
              intro h0; have hr_eq : r = 0 := Fin.ext h0
              rw [hr_eq, Fin.castSucc_zero, equidistantNode_zero] at htl; exact hat.ne htl
            let i : Fin n := ⟨r.val - 1, by omega⟩
            have hi_succ : i.castSucc.succ = r.castSucc := by
              ext; simp only [Fin.val_succ, Fin.val_castSucc, i]; omega
            exact hasDerivAt_interior_knot hab n hfC hdC hC' i (htl.symm.trans (by rw [hi_succ]))
          · rcases hcell.2.eq_or_lt with htr | htr
            · have hrn : (r : ℕ) < n := by
                by_contra hge
                have hrlast : r = Fin.last n := by ext; simp only [Fin.val_last]; omega
                rw [hrlast, Fin.succ_last, equidistantNode_last] at htr; exact htb.ne htr
              exact hasDerivAt_interior_knot hab n hfC hdC hC' ⟨r.val, hrn⟩ htr
            · rw [hC' r t hcell]; refine (hdC r t).congr_of_eventuallyEq ?_
              filter_upwards [Ioo_mem_nhds htl htr] with x hx; exact hfC r x ⟨hx.1.le, hx.2.le⟩

/-- **Global $C^1(\mathbb{R})$ differentiability**: for `a < b`, `naturalCubicSpline a b n y`
has derivative `naturalCubicSplineDeriv a b n y t` at every `t : ℝ`. -/
theorem hasDerivAt_naturalCubicSpline {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ)
    (t : ℝ) :
    HasDerivAt (naturalCubicSpline a b n y) (naturalCubicSplineDeriv a b n y t) t :=
  hasDerivAt_piecewise_grid hab n
    (fL := fun x ↦ y 0 + splineLeftSlope a b n y * (x - a))
    (fR := fun x ↦ y (Fin.last (n + 1)) + splineRightSlope a b n y * (x - b))
    (fL' := fun _ ↦ splineLeftSlope a b n y) (fR' := fun _ ↦ splineRightSlope a b n y)
    (fC := fun r ↦ splineCellPoly a b n r y) (fC' := fun r ↦ splineCellDeriv a b n r y)
    (fun _ hx ↦ naturalCubicSpline_of_le_left hab y hx)
    (fun _ hx ↦ naturalCubicSpline_of_ge_right hab y hx)
    (fun r _ hx ↦ naturalCubicSpline_of_mem_Icc_cell hab y r hx)
    (fun x ↦ by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (splineLeftSlope a b n y)).const_add
        (y 0))
    (fun x ↦ by
      simpa using (((hasDerivAt_id x).sub_const b).const_mul (splineRightSlope a b n y)).const_add
        (y (Fin.last (n + 1))))
    (fun r x ↦ hasDerivAt_splineCellPoly hab n r y x)
    (fun _ hx ↦ naturalCubicSplineDeriv_of_le_left hab y hx)
    (fun _ hx ↦ naturalCubicSplineDeriv_of_ge_right hab y hx)
    (fun r _ hx ↦ naturalCubicSplineDeriv_of_mem_Icc_cell hab y r hx) t

/-- Global differentiability of `NumericalAnalysis.naturalCubicSpline a b n y` on `ℝ`. -/
theorem differentiable_naturalCubicSpline {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    Differentiable ℝ (naturalCubicSpline a b n y) :=
  fun t ↦ (hasDerivAt_naturalCubicSpline hab n y t).differentiableAt

/-- Pointwise derivative of `naturalCubicSpline` equals `naturalCubicSplineDeriv`. -/
@[simp, grind =]
theorem deriv_naturalCubicSpline {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) (t : ℝ) :
    deriv (naturalCubicSpline a b n y) t = naturalCubicSplineDeriv a b n y t :=
  (hasDerivAt_naturalCubicSpline hab n y t).deriv

/-- **Global second differentiability**: for `a < b`, `naturalCubicSplineDeriv a b n y` has
derivative `naturalCubicSplineSecondDeriv a b n y t` at every `t : ℝ`. -/
theorem hasDerivAt_naturalCubicSplineDeriv {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) (t : ℝ) :
    HasDerivAt (naturalCubicSplineDeriv a b n y) (naturalCubicSplineSecondDeriv a b n y t) t :=
  hasDerivAt_piecewise_grid hab n
    (fL := fun _ ↦ splineLeftSlope a b n y) (fR := fun _ ↦ splineRightSlope a b n y)
    (fL' := fun _ ↦ 0) (fR' := fun _ ↦ 0)
    (fC := fun r ↦ splineCellDeriv a b n r y) (fC' := fun r ↦ splineCellSecondDeriv a b n r y)
    (fun _ hx ↦ naturalCubicSplineDeriv_of_le_left hab y hx)
    (fun _ hx ↦ naturalCubicSplineDeriv_of_ge_right hab y hx)
    (fun r _ hx ↦ naturalCubicSplineDeriv_of_mem_Icc_cell hab y r hx)
    (fun x ↦ hasDerivAt_const x _) (fun x ↦ hasDerivAt_const x _)
    (fun r x ↦ hasDerivAt_splineCellDeriv hab n r y x)
    (fun _ hx ↦ naturalCubicSplineSecondDeriv_of_le_left hab y hx)
    (fun _ hx ↦ naturalCubicSplineSecondDeriv_of_ge_right hab y hx)
    (fun r _ hx ↦ naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab y r hx) t

/-- Global differentiability of `NumericalAnalysis.naturalCubicSplineDeriv a b n y` on `ℝ`. -/
theorem differentiable_naturalCubicSplineDeriv {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) : Differentiable ℝ (naturalCubicSplineDeriv a b n y) :=
  fun t ↦ (hasDerivAt_naturalCubicSplineDeriv hab n y t).differentiableAt

/-- Pointwise derivative of `naturalCubicSplineDeriv` equals `naturalCubicSplineSecondDeriv`. -/
@[simp, grind =]
theorem deriv_naturalCubicSplineDeriv {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ)
    (t : ℝ) : deriv (naturalCubicSplineDeriv a b n y) t = naturalCubicSplineSecondDeriv a b n y t :=
  (hasDerivAt_naturalCubicSplineDeriv hab n y t).deriv

/-- Global continuity of `NumericalAnalysis.naturalCubicSplineDeriv a b n y` on `ℝ`. -/
theorem continuous_naturalCubicSplineDeriv {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    Continuous (naturalCubicSplineDeriv a b n y) :=
  (differentiable_naturalCubicSplineDeriv hab n y).continuous

/-- Global continuity of `NumericalAnalysis.naturalCubicSplineSecondDeriv a b n y` on `ℝ`. -/
theorem continuous_naturalCubicSplineSecondDeriv {a b : ℝ} (hab : a < b) (n : ℕ)
    (y : Fin (n + 2) → ℝ) : Continuous (naturalCubicSplineSecondDeriv a b n y) := by
  let S : Option (Option (Fin (n + 1))) → Set ℝ := fun
    | none => Set.Iic a
    | some none => Set.Ici b
    | some (some r) => Set.Icc (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)
  have hclosed : ∀ idx, IsClosed (S idx) := fun
    | none => isClosed_Iic | some none => isClosed_Ici | some (some _) => isClosed_Icc
  have hcov : ⋃ idx, S idx = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hta : t ≤ a; · exact ⟨none, hta⟩
    by_cases hbt : b ≤ t; · exact ⟨some none, hbt⟩
    push Not at hta hbt
    exact ⟨some (some (equidistantCell a b n t)), mem_Icc_equidistantCell hab n ⟨hta.le, hbt.le⟩⟩
  have hcont : ∀ idx, ContinuousOn (naturalCubicSplineSecondDeriv a b n y) (S idx) := by
    rintro (_ | _ | r)
    · exact (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ))).continuousOn.congr
        fun _ ht ↦ naturalCubicSplineSecondDeriv_of_le_left hab y ht
    · exact (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ))).continuousOn.congr
        fun _ ht ↦ naturalCubicSplineSecondDeriv_of_ge_right hab y ht
    · refine (Continuous.continuousOn (f := splineCellSecondDeriv a b n r y) ?_).congr
        fun _ ht ↦ naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab y r ht
      simp only [splineCellSecondDeriv_def]
      exact ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _).add
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
  exact (locallyFinite_of_finite S).continuous hcov hclosed hcont

open scoped ContDiff in
/-- **Global $C^2(\mathbb{R})$ regularity**: `naturalCubicSpline a b n y` is `ContDiff ℝ 2` on
`ℝ` whenever `a < b`. -/
theorem contDiff_naturalCubicSpline {a b : ℝ} (hab : a < b) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    ContDiff ℝ 2 (naturalCubicSpline a b n y) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_naturalCubicSpline hab n y, fun h ↦ False.elim (by cases h), ?_⟩
  rw [funext (deriv_naturalCubicSpline hab n y), contDiff_one_iff_deriv]
  refine ⟨differentiable_naturalCubicSplineDeriv hab n y, ?_⟩
  simpa [funext (deriv_naturalCubicSplineDeriv hab n y)] using
    continuous_naturalCubicSplineSecondDeriv hab n y

/-- First derivative of the natural cubic spline interpolant of affine data equals `c₁` on `ℝ`. -/
theorem naturalCubicSplineDeriv_affine {a b : ℝ} (hab : a < b) (n : ℕ) (c₀ c₁ t : ℝ) :
    naturalCubicSplineDeriv a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) t = c₁ := by
  rw [← deriv_naturalCubicSpline hab n _ t, funext (naturalCubicSpline_affine hab n c₀ c₁)]; simp

/-- Second derivative of the natural cubic spline interpolant of affine data vanishes on `ℝ`. -/
theorem naturalCubicSplineSecondDeriv_affine {a b : ℝ} (hab : a < b) (n : ℕ) (c₀ c₁ t : ℝ) :
    naturalCubicSplineSecondDeriv a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) t = 0 := by
  rw [← deriv_naturalCubicSplineDeriv hab n _ t,
    funext (naturalCubicSplineDeriv_affine hab n c₀ c₁), deriv_const]

end Regularity

/-! ### 3. Calculus Witnesses and $C^3$ Sharpness -/

section CalculusWitnesses

/-- Exact first- and second-derivative evaluations of the `n = 1` natural cubic spline bump
`![0, 1, 0]` on `[0, 2]`. -/
theorem naturalCubicSplineDeriv_witness_fin3_bump :
    naturalCubicSplineDeriv 0 2 1 ![0, 1, 0] 0 = 3 / 2 ∧
      naturalCubicSplineDeriv 0 2 1 ![0, 1, 0] 1 = 0 ∧
      deriv (naturalCubicSpline 0 2 1 ![0, 1, 0]) 1 = 0 ∧
      naturalCubicSplineSecondDeriv 0 2 1 ![0, 1, 0] 1 = -3 ∧
      deriv (naturalCubicSplineDeriv 0 2 1 ![0, 1, 0]) 1 = -3 := by
  have hhab : (0 : ℝ) < 2 := by norm_num
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hn0 := equidistantNode_zero 0 2 1; have hs : (0 : Fin 2).succ = 1 := rfl
  have hn1 : equidistantNode 0 2 1 1 = 1 := by rw [equidistantNode_def, hstep]; norm_num
  have hM := splineMoments_witness_fin3_bump.1
  have hcell : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      naturalCubicSplineDeriv 0 2 1 ![0, 1, 0] t = splineCellDeriv 0 2 1 0 ![0, 1, 0] t :=
    fun _ ht ↦ naturalCubicSplineDeriv_of_mem_Icc_cell hhab ![0, 1, 0] 0
      (by rwa [Fin.castSucc_zero, hn0, hs, hn1])
  have hd0 : naturalCubicSplineDeriv 0 2 1 ![0, 1, 0] 0 = 3 / 2 := by
    rw [hcell 0 (by norm_num), splineCellDeriv_apply, hM, hstep, Fin.castSucc_zero, hn0, hs, hn1]
    norm_num
  have hd1 : naturalCubicSplineDeriv 0 2 1 ![0, 1, 0] 1 = 0 := by
    rw [hcell 1 (by norm_num), splineCellDeriv_apply, hM, hstep, Fin.castSucc_zero, hn0, hs, hn1]
    norm_num
  have hdd1 : naturalCubicSplineSecondDeriv 0 2 1 ![0, 1, 0] 1 = -3 := by
    simpa [hn1, hM] using naturalCubicSplineSecondDeriv_node hhab 1 ![0, 1, 0] 1
  exact ⟨hd0, hd1, by rw [deriv_naturalCubicSpline hhab, hd1], hdd1,
    by rw [deriv_naturalCubicSplineDeriv hhab, hdd1]⟩

/-- Sharpness witness for $C^2(\mathbb{R})$ regularity: on `[0, 2]` with `n = 1` and bump data
`![0, 1, 0]`, `naturalCubicSplineSecondDeriv` has left slope `-3` and right slope `+3` at `1`,
hence is not differentiable at `1`. -/
theorem not_differentiableAt_naturalCubicSplineSecondDeriv_witness :
    ¬ DifferentiableAt ℝ (naturalCubicSplineSecondDeriv 0 2 1 ![0, 1, 0]) 1 := by
  have hab : (0 : ℝ) < 2 := by norm_num
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hn0 := equidistantNode_zero 0 2 1
  have hn1 : equidistantNode 0 2 1 1 = 1 := by rw [equidistantNode_def, hstep]; norm_num
  have hn2 : equidistantNode 0 2 1 2 = 2 := equidistantNode_last 0 2 1
  have hs0 : (0 : Fin 2).succ = 1 := rfl; have hs1 : (1 : Fin 2).succ = 2 := rfl
  have hc1 : (1 : Fin 2).castSucc = 1 := rfl
  have hM := splineMoments_witness_fin3_bump.1
  have h1 := naturalCubicSplineDeriv_witness_fin3_bump.2.2.2.1
  have hleft : HasDerivWithinAt (naturalCubicSplineSecondDeriv 0 2 1 ![0, 1, 0]) (-3)
      (Set.Iic 1) 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ -3 * x) (-3) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-3 : ℝ)
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [h1]; norm_num)
    filter_upwards [Icc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with x hx
    rw [naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab ![0, 1, 0] 0
      (by rwa [Fin.castSucc_zero, hn0, hs0, hn1]), splineCellSecondDeriv_apply, hM, hstep,
      Fin.castSucc_zero, hn0, hs0, hn1]; norm_num
  have hright : HasDerivWithinAt (naturalCubicSplineSecondDeriv 0 2 1 ![0, 1, 0]) 3
      (Set.Ici 1) 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ 3 * x - 6) 3 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (3 : ℝ)).sub_const 6
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [h1]; norm_num)
    filter_upwards [Icc_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with x hx
    rw [naturalCubicSplineSecondDeriv_of_mem_Icc_cell hab ![0, 1, 0] 1
      (by rwa [hc1, hn1, hs1, hn2]), splineCellSecondDeriv_apply, hM, hstep, hc1, hn1, hs1, hn2]
    norm_num; ring
  intro hdiff; have hd := hdiff.hasDerivAt
  have ha := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic 1))
  have hb := (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
  linarith

end CalculusWitnesses

end NumericalAnalysis
