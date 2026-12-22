/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error

/-!
# Discrete $\ell^\infty$ Grid Norm and Relative $\ell^\infty$ Error

Foundational API for the discrete $\ell^\infty$ (uniform / Chebyshev) grid norm `lInfGridNorm` and
the relative discrete $\ell^\infty$ approximation error `relativeLInfError` on finite index sets
`{ι : Type*} [Fintype ι]`, including canonical identifications with the Mathlib sup norm on
`ι → ℝ` and `PiLp ⊤ (fun _ : ι ↦ ℝ)`, equivalence with `l2GridNorm` and `rootMeanSquareError`,
comparison bounds with `relativeL2Error`, and concrete `Fin 2` non-vacuity and sharpness
witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `NumericalAnalysis.lInfGridNorm`: discrete $\ell^\infty$ (uniform / Chebyshev) grid norm
  $\max_{i \in \iota} |u(i)|$ on a finite index set (with empty-grid convention $0$).
* `NumericalAnalysis.relativeLInfError`: relative discrete $\ell^\infty$ approximation error
  $\|u - \hat{u}\|_{\ell^\infty} / \|u\|_{\ell^\infty}$ (totalized to $0$ when $u = 0$).

## Main results

* `NumericalAnalysis.lInfGridNorm_eq_norm`, `NumericalAnalysis.lInfGridNorm_eq_norm_piLp`,
  `NumericalAnalysis.lInfGridNorm_eq_ciSup`, `NumericalAnalysis.lInfGridNorm_eq_sup'_abs`,
  `NumericalAnalysis.exists_abs_eq_lInfGridNorm`: canonical identifications with the product sup
  norm, `PiLp ⊤`, conditional supremum, and attainment on nonempty finite grids.
* `NumericalAnalysis.lInfGridNorm_nonneg`, `NumericalAnalysis.lInfGridNorm_zero`,
  `NumericalAnalysis.lInfGridNorm_neg`, `NumericalAnalysis.lInfGridNorm_sub_comm`,
  `NumericalAnalysis.lInfGridNorm_smul`, `NumericalAnalysis.lInfGridNorm_const`,
  `NumericalAnalysis.lInfGridNorm_le_iff`, `NumericalAnalysis.lInfGridNorm_eq_zero_iff`,
  `NumericalAnalysis.lInfGridNorm_pos_iff`, `NumericalAnalysis.lInfGridNorm_add_le`,
  `NumericalAnalysis.abs_lInfGridNorm_sub_le`: norm axioms and upper-bound characterizations.
* `NumericalAnalysis.lInfGridNorm_le_l2GridNorm`,
  `NumericalAnalysis.l2GridNorm_le_sqrt_card_mul_lInfGridNorm`,
  `NumericalAnalysis.rootMeanSquareError_le_lInfGridNorm`: bridges to discrete $\ell^2$ and RMSE.
* `NumericalAnalysis.relativeLInfError_eq_zero_iff`, `NumericalAnalysis.relativeLInfError_pos_iff`,
  `NumericalAnalysis.relativeLInfError_smul`, `NumericalAnalysis.relativeLInfError_eq_sup'_div`,
  `NumericalAnalysis.lInfGridNorm_sub_eq_relativeLInfError_mul`,
  `NumericalAnalysis.relativeLInfError_le_iff`, `NumericalAnalysis.relativeLInfError_triangle_le`,
  `NumericalAnalysis.abs_lInfGridNorm_sub_div_le_relativeLInfError`,
  `NumericalAnalysis.rootMeanSquareError_le_relativeLInfError_mul`: definiteness, scale
  invariance, exact recovery, error splitting, and norm stability for `relativeLInfError`.
* `NumericalAnalysis.relativeLInfError_le_sqrt_card_mul_relativeL2Error`,
  `NumericalAnalysis.relativeL2Error_le_sqrt_card_mul_relativeLInfError`: sharp $\sqrt{|\iota|}$
  comparison bounds between relative $\ell^\infty$ and relative $\ell^2$ errors, together with
  `Fin 2` non-vacuity, guard-necessity, and sharpness witnesses.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, Society for Industrial and Applied Mathematics
  (SIAM), Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`, ISBN 978-0-89871-629-0.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, 1997, `doi:10.1137/1.9780898719574`,
  ISBN 978-0-89871-361-9.
* Michele Bucelli, Francesco Regazzoni, Luca Dede', Alfio Quarteroni, *Robust radial basis
  function interpolation based on geodesic distance for the numerical coupling of multiphysics
  problems*, arXiv:2403.03665 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped NNReal

section LInfGridNorm

variable {ι : Type*} [Fintype ι]

/-- Discrete $\ell^\infty$ (uniform / Chebyshev) grid norm `max_i |u i|` of a real-valued
profile `u` on a finite index set `ι` (with standard empty-grid convention `0`). -/
@[expose] noncomputable def lInfGridNorm (u : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ)

/-- Definitional expansion of `NumericalAnalysis.lInfGridNorm`. -/
theorem lInfGridNorm_def (u : ι → ℝ) :
    lInfGridNorm u = ((Finset.univ.sup fun i ↦ ‖u i‖₊ : ℝ≥0) : ℝ) := rfl

/-- Identification of `NumericalAnalysis.lInfGridNorm` with the canonical Mathlib sup norm on
the finite function space `ι → ℝ`. -/
theorem lInfGridNorm_eq_norm (u : ι → ℝ) : lInfGridNorm u = ‖u‖ :=
  (Pi.norm_def u).symm

/-- Identification of `NumericalAnalysis.lInfGridNorm` with the `PiLp ⊤` norm of
`WithLp.toLp ⊤ u`. -/
theorem lInfGridNorm_eq_norm_piLp (u : ι → ℝ) :
    lInfGridNorm u = ‖(WithLp.toLp ⊤ u : PiLp ⊤ (fun _ : ι ↦ ℝ))‖ := by
  rw [lInfGridNorm_eq_norm, PiLp.norm_toLp]

/-- Identification of `NumericalAnalysis.lInfGridNorm` with the conditional supremum
`⨆ i, |u i|` over `ι` (taking the standard default `0` when `ι` is empty). -/
theorem lInfGridNorm_eq_ciSup (u : ι → ℝ) :
    lInfGridNorm u = ⨆ i : ι, |u i| := by
  rw [lInfGridNorm_eq_norm_piLp, PiLp.norm_eq_ciSup]
  exact iSup_congr fun i ↦ by rw [PiLp.toLp_apply, Real.norm_eq_abs]

/-- On a nonempty finite grid, `NumericalAnalysis.lInfGridNorm` equals `Finset.univ.sup'` of
`fun i ↦ |u i|`. -/
theorem lInfGridNorm_eq_sup'_abs [Nonempty ι] (u : ι → ℝ) :
    lInfGridNorm u = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i| := by
  rw [lInfGridNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : (↑(Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖u i‖₊) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (NNReal.toReal ∘ fun i ↦ ‖u i‖₊) :=
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal fun _ _ ↦ rfl
  simpa [Function.comp_def, Real.norm_eq_abs] using hcoe

/-- The discrete $\ell^\infty$ grid norm is always nonnegative. -/
theorem lInfGridNorm_nonneg (u : ι → ℝ) : 0 ≤ lInfGridNorm u := by
  rw [lInfGridNorm_eq_norm]
  exact norm_nonneg u

/-- The discrete $\ell^\infty$ norm of the zero grid profile vanishes. -/
@[simp, grind =]
theorem lInfGridNorm_zero : lInfGridNorm (0 : ι → ℝ) = 0 := by
  rw [lInfGridNorm_eq_norm, norm_zero]

/-- Sign invariance of the discrete $\ell^\infty$ grid norm. -/
@[simp, grind =]
theorem lInfGridNorm_neg (u : ι → ℝ) : lInfGridNorm (-u) = lInfGridNorm u := by
  rw [lInfGridNorm_eq_norm, lInfGridNorm_eq_norm, norm_neg]

/-- Symmetry of the discrete $\ell^\infty$ distance `lInfGridNorm (u - v)`. -/
theorem lInfGridNorm_sub_comm (u v : ι → ℝ) : lInfGridNorm (u - v) = lInfGridNorm (v - u) := by
  rw [lInfGridNorm_eq_norm, lInfGridNorm_eq_norm, norm_sub_rev]

/-- Positive homogeneity of `NumericalAnalysis.lInfGridNorm` under scalar multiplication. -/
@[simp, grind =]
theorem lInfGridNorm_smul (c : ℝ) (u : ι → ℝ) :
    lInfGridNorm (c • u) = |c| * lInfGridNorm u := by
  rw [lInfGridNorm_eq_norm, lInfGridNorm_eq_norm, norm_smul, Real.norm_eq_abs]

/-- Pointwise scalar-multiplication form of `lInfGridNorm_smul`. -/
theorem lInfGridNorm_const_mul (c : ℝ) (u : ι → ℝ) :
    lInfGridNorm (fun i ↦ c * u i) = |c| * lInfGridNorm u :=
  lInfGridNorm_smul c u

/-- On a nonempty finite grid, the $\ell^\infty$ norm of a constant profile equals `|c|`. -/
@[simp]
theorem lInfGridNorm_const [Nonempty ι] (c : ℝ) :
    lInfGridNorm (fun _ : ι ↦ c) = |c| := by
  rw [lInfGridNorm_eq_norm, pi_norm_const, Real.norm_eq_abs]

/-- Every pointwise magnitude `|u i|` is bounded above by `lInfGridNorm u`. -/
theorem abs_apply_le_lInfGridNorm (u : ι → ℝ) (i : ι) : |u i| ≤ lInfGridNorm u := by
  rw [lInfGridNorm_eq_norm, ← Real.norm_eq_abs]
  exact norm_le_pi_norm u i

/-- Upper-bound characterization of `lInfGridNorm u ≤ r` for `0 ≤ r`. -/
theorem lInfGridNorm_le_iff {u : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    lInfGridNorm u ≤ r ↔ ∀ i, |u i| ≤ r := by
  simp_rw [lInfGridNorm_eq_norm, ← Real.norm_eq_abs]
  exact pi_norm_le_iff_of_nonneg hr

/-- Upper-bound characterization of `lInfGridNorm u ≤ r` on a nonempty grid without assuming
`0 ≤ r`. -/
theorem lInfGridNorm_le_iff_of_nonempty [Nonempty ι] {u : ι → ℝ} {r : ℝ} :
    lInfGridNorm u ≤ r ↔ ∀ i, |u i| ≤ r := by
  simp_rw [lInfGridNorm_eq_norm, ← Real.norm_eq_abs]
  exact pi_norm_le_iff_of_nonempty u

/-- Attainment of the discrete $\ell^\infty$ grid norm at an extremal grid index on a nonempty
finite grid. -/
theorem exists_abs_eq_lInfGridNorm [Nonempty ι] (u : ι → ℝ) :
    ∃ i : ι, |u i| = lInfGridNorm u := by
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm u
  dsimp only at hi
  exact ⟨i, by rw [lInfGridNorm_eq_norm, ← hi, Real.norm_eq_abs]⟩

/-- Definiteness of `NumericalAnalysis.lInfGridNorm`. -/
theorem lInfGridNorm_eq_zero_iff (u : ι → ℝ) : lInfGridNorm u = 0 ↔ u = 0 := by
  rw [lInfGridNorm_eq_norm, norm_eq_zero]

/-- Strict positivity of `NumericalAnalysis.lInfGridNorm` holds iff `u ≠ 0`. -/
theorem lInfGridNorm_pos_iff (u : ι → ℝ) : 0 < lInfGridNorm u ↔ u ≠ 0 := by
  rw [lInfGridNorm_eq_norm, norm_pos_iff]

/-- Triangle inequality for `NumericalAnalysis.lInfGridNorm`. -/
theorem lInfGridNorm_add_le (u v : ι → ℝ) :
    lInfGridNorm (u + v) ≤ lInfGridNorm u + lInfGridNorm v := by
  rw [lInfGridNorm_eq_norm, lInfGridNorm_eq_norm, lInfGridNorm_eq_norm]
  exact norm_add_le u v

/-- Reverse triangle inequality for `NumericalAnalysis.lInfGridNorm`. -/
theorem abs_lInfGridNorm_sub_le (u v : ι → ℝ) :
    |lInfGridNorm u - lInfGridNorm v| ≤ lInfGridNorm (u - v) := by
  rw [lInfGridNorm_eq_norm, lInfGridNorm_eq_norm, lInfGridNorm_eq_norm]
  exact abs_norm_sub_norm_le u v

/-- The discrete $\ell^\infty$ norm never exceeds the discrete $\ell^2$ norm. -/
theorem lInfGridNorm_le_l2GridNorm (u : ι → ℝ) : lInfGridNorm u ≤ l2GridNorm u := by
  rw [lInfGridNorm_le_iff (l2GridNorm_nonneg u)]
  intro i
  rw [← Real.sqrt_sq_eq_abs, l2GridNorm_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j ↦ u j ^ 2) (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))

/-- Inverse finite-dimensional $\ell^2$–$\ell^\infty$ bound:
`l2GridNorm u ≤ √|ι| * lInfGridNorm u`. -/
theorem l2GridNorm_le_sqrt_card_mul_lInfGridNorm (u : ι → ℝ) :
    l2GridNorm u ≤ Real.sqrt (Fintype.card ι : ℝ) * lInfGridNorm u := by
  have hsum : ∑ i : ι, u i ^ 2 ≤ (Fintype.card ι : ℝ) * lInfGridNorm u ^ 2 := by
    calc ∑ i : ι, u i ^ 2
        ≤ ∑ _i : ι, lInfGridNorm u ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lInfGridNorm u i) 2
      _ = (Fintype.card ι : ℝ) * lInfGridNorm u ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [l2GridNorm_def, ← Real.sqrt_sq (lInfGridNorm_nonneg u), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsum

/-- Uniform ($\ell^\infty$) upper bound for `rootMeanSquareError`: `RMSE(uHat, u)` never exceeds
`lInfGridNorm (u - uHat)`. -/
theorem rootMeanSquareError_le_lInfGridNorm (uHat u : ι → ℝ) :
    rootMeanSquareError uHat u ≤ lInfGridNorm (u - uHat) := by
  refine rootMeanSquareError_le_of_forall_abs_sub_le (lInfGridNorm_nonneg (u - uHat)) fun i ↦ ?_
  rw [abs_sub_comm]
  exact abs_apply_le_lInfGridNorm (u - uHat) i

end LInfGridNorm

section RelativeLInfError

variable {ι : Type*} [Fintype ι]

/-- Relative discrete $\ell^\infty$ approximation error `lInfGridNorm (u - uHat) / lInfGridNorm u`
of an approximation `uHat` against a reference profile `u` on a finite grid. Genuine relative
scaling requires `u ≠ 0`; when `u = 0`, real division totalizes to `0`. -/
@[expose] noncomputable def relativeLInfError (u uHat : ι → ℝ) : ℝ :=
  lInfGridNorm (u - uHat) / lInfGridNorm u

/-- Definitional expansion of `NumericalAnalysis.relativeLInfError`. -/
theorem relativeLInfError_def (u uHat : ι → ℝ) :
    relativeLInfError u uHat = lInfGridNorm (u - uHat) / lInfGridNorm u := rfl

/-- The relative discrete $\ell^\infty$ error is always nonnegative. -/
theorem relativeLInfError_nonneg (u uHat : ι → ℝ) : 0 ≤ relativeLInfError u uHat :=
  div_nonneg (lInfGridNorm_nonneg (u - uHat)) (lInfGridNorm_nonneg u)

/-- Reflexivity: the relative discrete $\ell^\infty$ error of a profile against itself vanishes. -/
@[simp, grind =]
theorem relativeLInfError_self (u : ι → ℝ) : relativeLInfError u u = 0 := by
  rw [relativeLInfError_def, sub_self, lInfGridNorm_zero, zero_div]

/-- Degenerate totalized-division behavior: when `u = 0`, `relativeLInfError 0 uHat = 0` for every
`uHat`. -/
@[simp, grind =]
theorem relativeLInfError_zero_left (uHat : ι → ℝ) :
    relativeLInfError (0 : ι → ℝ) uHat = 0 := by
  rw [relativeLInfError_def, lInfGridNorm_zero, div_zero]

/-- On a nonzero reference profile (`u ≠ 0`), `relativeLInfError u uHat = 0` iff `uHat = u`. -/
theorem relativeLInfError_eq_zero_iff {u uHat : ι → ℝ} (hu : u ≠ 0) :
    relativeLInfError u uHat = 0 ↔ uHat = u := by
  have hpos : lInfGridNorm u ≠ 0 := (lInfGridNorm_pos_iff u).mpr hu |>.ne'
  rw [relativeLInfError_def, div_eq_zero_iff]
  simp only [hpos, or_false, lInfGridNorm_eq_zero_iff, sub_eq_zero]
  exact eq_comm

/-- On a nonzero reference profile (`u ≠ 0`), `0 < relativeLInfError u uHat` iff `uHat ≠ u`. -/
theorem relativeLInfError_pos_iff {u uHat : ι → ℝ} (hu : u ≠ 0) :
    0 < relativeLInfError u uHat ↔ uHat ≠ u := by
  have hpos : 0 < lInfGridNorm u := (lInfGridNorm_pos_iff u).mpr hu
  rw [relativeLInfError_def, div_pos_iff_of_pos_right hpos, lInfGridNorm_pos_iff, sub_ne_zero]
  exact ne_comm

/-- Scale invariance of `relativeLInfError` under any nonzero scalar factor `c ≠ 0`. -/
theorem relativeLInfError_smul {c : ℝ} (hc : c ≠ 0) (u uHat : ι → ℝ) :
    relativeLInfError (c • u) (c • uHat) = relativeLInfError u uHat := by
  rw [relativeLInfError_def, ← smul_sub, lInfGridNorm_smul, lInfGridNorm_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relativeLInfError_def]

/-- Pointwise scalar-multiplication form of `relativeLInfError_smul`. -/
theorem relativeLInfError_const_mul {c : ℝ} (hc : c ≠ 0) (u uHat : ι → ℝ) :
    relativeLInfError (fun i ↦ c * u i) (fun i ↦ c * uHat i) = relativeLInfError u uHat :=
  relativeLInfError_smul hc u uHat

/-- Direct max-ratio formula for `relativeLInfError` on a nonempty finite grid. -/
theorem relativeLInfError_eq_sup'_div [Nonempty ι] (u uHat : ι → ℝ) :
    relativeLInfError u uHat =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i - uHat i|) /
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i|) := by
  rw [relativeLInfError_def, lInfGridNorm_eq_sup'_abs (u - uHat), lInfGridNorm_eq_sup'_abs u]
  rfl

/-- Exact $\ell^\infty$-error recovery from `relativeLInfError` when `u ≠ 0`. -/
theorem lInfGridNorm_sub_eq_relativeLInfError_mul {u uHat : ι → ℝ} (hu : u ≠ 0) :
    lInfGridNorm (u - uHat) = relativeLInfError u uHat * lInfGridNorm u := by
  have hne : lInfGridNorm u ≠ 0 := (lInfGridNorm_pos_iff u).mpr hu |>.ne'
  rw [relativeLInfError_def, div_mul_cancel₀ _ hne]

/-- Pointwise absolute-error bound `|u i - uHat i| ≤ relativeLInfError u uHat * lInfGridNorm u`
when `u ≠ 0`. -/
theorem abs_sub_le_relativeLInfError_mul {u uHat : ι → ℝ} (hu : u ≠ 0) (i : ι) :
    |u i - uHat i| ≤ relativeLInfError u uHat * lInfGridNorm u := by
  rw [← lInfGridNorm_sub_eq_relativeLInfError_mul hu]
  exact abs_apply_le_lInfGridNorm (u - uHat) i

/-- Pointwise characterization of `relativeLInfError u uHat ≤ r` for `u ≠ 0` and `0 ≤ r`. -/
theorem relativeLInfError_le_iff {u uHat : ι → ℝ} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    relativeLInfError u uHat ≤ r ↔ ∀ i, |u i - uHat i| ≤ r * lInfGridNorm u := by
  have hpos : 0 < lInfGridNorm u := (lInfGridNorm_pos_iff u).mpr hu
  rw [relativeLInfError_def, div_le_iff₀ hpos, lInfGridNorm_le_iff (mul_nonneg hr hpos.le)]
  rfl

/-- Triangle-splitting bound for `relativeLInfError` through an intermediate profile `v` (holding
unconditionally, including `0 ≤ 0` when `u = 0` under totalized division). -/
theorem relativeLInfError_triangle_le (u v w : ι → ℝ) :
    relativeLInfError u w ≤
      relativeLInfError u v + lInfGridNorm (v - w) / lInfGridNorm u := by
  have htri : lInfGridNorm (u - w) ≤ lInfGridNorm (u - v) + lInfGridNorm (v - w) := by
    have hsplit : u - w = (u - v) + (v - w) := by abel
    rw [hsplit]
    exact lInfGridNorm_add_le (u - v) (v - w)
  rw [relativeLInfError_def, relativeLInfError_def, ← add_div]
  exact div_le_div_of_nonneg_right htri (lInfGridNorm_nonneg u)

/-- Relative $\ell^\infty$-norm stability: the relative distortion of `lInfGridNorm` never exceeds
`relativeLInfError u uHat`. -/
theorem abs_lInfGridNorm_sub_div_le_relativeLInfError (u uHat : ι → ℝ) :
    |lInfGridNorm uHat - lInfGridNorm u| / lInfGridNorm u ≤ relativeLInfError u uHat := by
  have hle : |lInfGridNorm uHat - lInfGridNorm u| ≤ lInfGridNorm (u - uHat) := by
    rw [lInfGridNorm_sub_comm]
    exact abs_lInfGridNorm_sub_le uHat u
  exact div_le_div_of_nonneg_right hle (lInfGridNorm_nonneg u)

/-- RMSE control by `relativeLInfError u uHat * lInfGridNorm u` when `u ≠ 0`. -/
theorem rootMeanSquareError_le_relativeLInfError_mul {u : ι → ℝ} (hu : u ≠ 0) (uHat : ι → ℝ) :
    rootMeanSquareError uHat u ≤ relativeLInfError u uHat * lInfGridNorm u := by
  rw [← lInfGridNorm_sub_eq_relativeLInfError_mul hu]
  exact rootMeanSquareError_le_lInfGridNorm uHat u

/-- Comparison bound: `relativeLInfError u uHat ≤ √|ι| * relativeL2Error u uHat` on any finite
grid (including `u = 0` via totalized division). -/
theorem relativeLInfError_le_sqrt_card_mul_relativeL2Error (u uHat : ι → ℝ) :
    relativeLInfError u uHat ≤ Real.sqrt (Fintype.card ι : ℝ) * relativeL2Error u uHat := by
  by_cases hu : u = 0
  · subst hu
    rw [relativeLInfError_zero_left, relativeL2Error_zero_left, mul_zero]
  · have hpos_inf : 0 < lInfGridNorm u := (lInfGridNorm_pos_iff u).mpr hu
    have hpos_l2 : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
    rw [relativeLInfError_def, relativeL2Error_def, mul_div_assoc',
      div_le_div_iff₀ hpos_inf hpos_l2]
    calc lInfGridNorm (u - uHat) * l2GridNorm u
        ≤ l2GridNorm (u - uHat) * (Real.sqrt (Fintype.card ι : ℝ) * lInfGridNorm u) :=
          mul_le_mul (lInfGridNorm_le_l2GridNorm (u - uHat))
            (l2GridNorm_le_sqrt_card_mul_lInfGridNorm u) (l2GridNorm_nonneg u)
            (l2GridNorm_nonneg (u - uHat))
      _ = Real.sqrt (Fintype.card ι : ℝ) * l2GridNorm (u - uHat) * lInfGridNorm u := by ring

/-- Comparison bound: `relativeL2Error u uHat ≤ √|ι| * relativeLInfError u uHat` on any finite
grid (including `u = 0` via totalized division). -/
theorem relativeL2Error_le_sqrt_card_mul_relativeLInfError (u uHat : ι → ℝ) :
    relativeL2Error u uHat ≤ Real.sqrt (Fintype.card ι : ℝ) * relativeLInfError u uHat := by
  by_cases hu : u = 0
  · subst hu
    rw [relativeL2Error_zero_left, relativeLInfError_zero_left, mul_zero]
  · have hpos_l2 : 0 < l2GridNorm u := (l2GridNorm_pos_iff u).mpr hu
    have hpos_inf : 0 < lInfGridNorm u := (lInfGridNorm_pos_iff u).mpr hu
    rw [relativeL2Error_def, relativeLInfError_def, mul_div_assoc',
      div_le_div_iff₀ hpos_l2 hpos_inf]
    calc l2GridNorm (u - uHat) * lInfGridNorm u
        ≤ (Real.sqrt (Fintype.card ι : ℝ) * lInfGridNorm (u - uHat)) * l2GridNorm u :=
          mul_le_mul (l2GridNorm_le_sqrt_card_mul_lInfGridNorm (u - uHat))
            (lInfGridNorm_le_l2GridNorm u) (lInfGridNorm_nonneg u)
            (mul_nonneg (Real.sqrt_nonneg _) (lInfGridNorm_nonneg (u - uHat)))
      _ = Real.sqrt (Fintype.card ι : ℝ) * lInfGridNorm (u - uHat) * l2GridNorm u := by ring

end RelativeLInfError

section Witnesses

private def finTwoLInfRef : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2

private def finTwoLInfApprox : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1

private def finTwoUnitZero : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

private def finTwoOnes : Fin 2 → ℝ := fun _ ↦ 1

private lemma finTwo_ne_zero {u : Fin 2 → ℝ} (i : Fin 2) (h : u i ≠ 0) : u ≠ 0 :=
  fun h0 ↦ h (by simpa using congrFun h0 i)

private lemma lInfGridNorm_finTwo_eq_max (u : Fin 2 → ℝ) :
    lInfGridNorm u = max |u 0| |u 1| := by
  refine le_antisymm ?_ (max_le (abs_apply_le_lInfGridNorm u 0) (abs_apply_le_lInfGridNorm u 1))
  rw [lInfGridNorm_le_iff (le_max_of_le_left (abs_nonneg _)), Fin.forall_fin_two]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- Non-vacuity and exact-evaluation witness on `Fin 2`: a nonzero reference profile `u ≠ 0` and
approximation `uHat` with `lInfGridNorm u = 2`, `lInfGridNorm (u - uHat) = 1`, and
`relativeLInfError u uHat = 1 / 2 > 0`. -/
theorem relativeLInfError_finTwo_pos_witness :
    ∃ u uHat : Fin 2 → ℝ,
      u ≠ 0 ∧
      lInfGridNorm u = 2 ∧
      lInfGridNorm (u - uHat) = 1 ∧
      relativeLInfError u uHat = 1 / 2 ∧
      0 < relativeLInfError u uHat := by
  have hu : finTwoLInfRef ≠ 0 := finTwo_ne_zero 1 (by norm_num [finTwoLInfRef])
  have hnorm_u : lInfGridNorm finTwoLInfRef = 2 := by
    rw [lInfGridNorm_finTwo_eq_max]
    norm_num [finTwoLInfRef]
  have hnorm_diff : lInfGridNorm (finTwoLInfRef - finTwoLInfApprox) = 1 := by
    rw [lInfGridNorm_finTwo_eq_max]
    norm_num [finTwoLInfRef, finTwoLInfApprox]
  refine ⟨finTwoLInfRef, finTwoLInfApprox, hu, hnorm_u, hnorm_diff, ?_, ?_⟩
  · rw [relativeLInfError_def, hnorm_diff, hnorm_u]
  · rw [relativeLInfError_def, hnorm_diff, hnorm_u]; norm_num

/-- Degenerate zero-reference sharpness witness on `Fin 2`: when `u = 0` and `uHat ≠ 0`,
`0 < lInfGridNorm (u - uHat)` yet `relativeLInfError u uHat = 0` under totalized division,
showing the necessity of the `u ≠ 0` guard in definiteness and recovery lemmas. -/
theorem relativeLInfError_finTwo_zero_ref_witness :
    ∃ uHat : Fin 2 → ℝ,
      uHat ≠ 0 ∧
      0 < lInfGridNorm ((0 : Fin 2 → ℝ) - uHat) ∧
      relativeLInfError (0 : Fin 2 → ℝ) uHat = 0 := by
  have hne : finTwoLInfApprox ≠ 0 := finTwo_ne_zero 1 (by norm_num [finTwoLInfApprox])
  refine ⟨finTwoLInfApprox, hne, ?_, relativeLInfError_zero_left finTwoLInfApprox⟩
  rw [zero_sub, lInfGridNorm_neg]
  exact (lInfGridNorm_pos_iff finTwoLInfApprox).mpr hne

/-- Sharpness witnesses on `Fin 2` saturating both `√|ι|` comparison bounds between
`relativeLInfError` and `relativeL2Error`: `(u₁, uHat₁) = ((1, 0), (0, 1))` attains
`relativeL2Error u₁ uHat₁ = √2 * relativeLInfError u₁ uHat₁`, and
`(u₂, uHat₂) = ((1, 1), (0, 1))` attains
`relativeLInfError u₂ uHat₂ = √2 * relativeL2Error u₂ uHat₂`. -/
theorem relativeLInfError_finTwo_sharp_witness :
    (∃ u₁ uHat₁ : Fin 2 → ℝ,
      u₁ ≠ 0 ∧
      0 < relativeLInfError u₁ uHat₁ ∧
      relativeL2Error u₁ uHat₁ =
        Real.sqrt (Fintype.card (Fin 2) : ℝ) * relativeLInfError u₁ uHat₁) ∧
    (∃ u₂ uHat₂ : Fin 2 → ℝ,
      u₂ ≠ 0 ∧
      0 < relativeL2Error u₂ uHat₂ ∧
      relativeLInfError u₂ uHat₂ =
        Real.sqrt (Fintype.card (Fin 2) : ℝ) * relativeL2Error u₂ uHat₂) := by
  have hu1 : finTwoUnitZero ≠ 0 := finTwo_ne_zero 0 (by norm_num [finTwoUnitZero])
  have hu2 : finTwoOnes ≠ 0 := finTwo_ne_zero 0 (by norm_num [finTwoOnes])
  have h1_inf : relativeLInfError finTwoUnitZero finTwoLInfApprox = 1 := by
    rw [relativeLInfError_def, lInfGridNorm_finTwo_eq_max, lInfGridNorm_finTwo_eq_max]
    norm_num [finTwoUnitZero, finTwoLInfApprox]
  have h1_l2 : relativeL2Error finTwoUnitZero finTwoLInfApprox = Real.sqrt 2 := by
    rw [relativeL2Error_def, l2GridNorm_def, l2GridNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [finTwoUnitZero, finTwoLInfApprox]
  have h2_inf : relativeLInfError finTwoOnes finTwoLInfApprox = 1 := by
    rw [relativeLInfError_def, lInfGridNorm_finTwo_eq_max, lInfGridNorm_finTwo_eq_max]
    norm_num [finTwoOnes, finTwoLInfApprox]
  have h2_l2 : relativeL2Error finTwoOnes finTwoLInfApprox = 1 / Real.sqrt 2 := by
    rw [relativeL2Error_def, l2GridNorm_def, l2GridNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [finTwoOnes, finTwoLInfApprox]
  refine ⟨⟨finTwoUnitZero, finTwoLInfApprox, hu1, by rw [h1_inf]; norm_num, ?_⟩,
    ⟨finTwoOnes, finTwoLInfApprox, hu2, by rw [h2_l2]; positivity, ?_⟩⟩
  · rw [h1_l2, h1_inf, Fintype.card_fin, Nat.cast_ofNat, mul_one]
  · rw [h2_inf, h2_l2, Fintype.card_fin, Nat.cast_ofNat, mul_one_div_cancel (by positivity)]

end Witnesses

end NumericalAnalysis
