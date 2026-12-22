module

public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Basic

import Mathlib.Tactic.Positivity

/-!
# One-Dimensional Inner-Product Ordinary, Data, and Total Least Squares

Hilbert-space variational theory for one-dimensional linear approximations $s \approx \alpha y$
in an arbitrary real inner product space $E$ (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`),
proved under standard Lean axioms:

1. **One-dimensional TLS objective, closed-form step, and Rayleigh bounds**:
   `PaperLib.InnerProductSpace.tlsRatio`, `PaperLib.InnerProductSpace.tlsStep`,
   `PaperLib.InnerProductSpace.tlsMinVal`, and `PaperLib.InnerProductSpace.tlsMaxVal` with
   complete `@[simp]` and scaling APIs.
2. **Exact algebraic excess-square identity and strict uniqueness**: for every $s, y \in E$ with
   $\langle s, y \rangle \ne 0$, the exact factorization
   `‖α • y - s‖^2 - tlsMinVal s y * (α^2 + 1) = (‖y‖^2 - tlsMinVal s y) * (α - tlsStep s y)^2`,
   proving `IsLeast` and strict uniqueness of `tlsStep s y` over all of $\mathbb{R}$, without
   finite-dimensionality assumptions.
3. **Inverse quasi-Newton TLS duality & 1D OLS/DLS reductions**: reciprocal invariance
   `tlsRatio s y α = tlsRatio y s α⁻¹`, `tlsStep y s = (tlsStep s y)⁻¹`, exact 1D OLS and DLS
   unique-minimizer characterizations bridged to `InnerProductSpace.bb2Stepsize` and
   `InnerProductSpace.bb1Stepsize`, and a direct bridge to the one-column matrix TLS problem from
   `PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Basic`.
4. **Orthogonal boundary and `Fin 2` witnesses**: attainment at `0` when $\langle s, y \rangle = 0$
   and $\|s\| \le \|y\|$, unattained infimum witness when $\|y\| < \|s\|$, and a strict minimizer
   witness on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

- `PaperLib.InnerProductSpace.tlsRatio`, `PaperLib.InnerProductSpace.tlsStep`,
  `PaperLib.InnerProductSpace.tlsMinVal`, `PaperLib.InnerProductSpace.tlsMaxVal`.

## Main results

- `PaperLib.InnerProductSpace.tlsMinVal_nonneg`,
  `PaperLib.InnerProductSpace.tlsMinVal_lt_norm_sq_of_inner_ne_zero`,
  `PaperLib.InnerProductSpace.norm_sq_sub_tlsMinVal_mul_eq`,
  `PaperLib.InnerProductSpace.tlsRatio_tlsStep_eq_tlsMinVal`,
  `PaperLib.InnerProductSpace.isLeast_tlsRatio_tlsStep`,
  `PaperLib.InnerProductSpace.tlsRatio_le_tlsRatio_tlsStep_iff`,
  `PaperLib.InnerProductSpace.tlsRatio_tlsStep_lt`.
- `PaperLib.InnerProductSpace.tlsRatio_inv`, `PaperLib.InnerProductSpace.tlsStep_mul_symm`,
  `PaperLib.InnerProductSpace.tlsStep_symm_inv`,
  `PaperLib.InnerProductSpace.isLeast_olsRatio_bb2Stepsize`,
  `PaperLib.InnerProductSpace.olsRatio_le_iff`,
  `PaperLib.InnerProductSpace.isLeast_dlsRatio_bb1Stepsize`,
  `PaperLib.InnerProductSpace.dlsRatio_le_iff`.
- `PaperLib.Matrix.sInf_tls_replicateCol_finOne_eq_tlsMinVal`,
  `PaperLib.InnerProductSpace.isLeast_tlsRatio_zero_of_inner_eq_zero_of_le`,
  `PaperLib.InnerProductSpace.exists_tlsRatio_strict_min_finTwo`,
  `PaperLib.InnerProductSpace.exists_not_attained_tlsRatio_of_inner_eq_zero`.

## Source correspondence

- Companion exposition:

 and.

## References

- G. H. Golub and C. F. Van Loan, "An Analysis of the Total Least Squares Problem", *SIAM J. Numer.
  Anal.* 17(6) (1980), 883–893 (`doi:10.1137/0717073`).
- I. Markovsky and S. Van Huffel, "Overview of total least-squares methods", *Signal Processing*
  87(10) (2007), 2283–2302 (`doi:10.1016/j.sigpro.2007.04.004`).
- S. Van Huffel and J. Vandewalle, *The Total Least Squares Problem: Computational Aspects and
  Analysis*, Frontiers in Applied Mathematics 9, SIAM, 1991 (`doi:10.1137/1.9781611971002`).
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (`doi:10.56021/9781421407944`).
* Shiru Li, Yong Xia, *A new Barzilai-Borwein steplength from the viewpoint of total least
  squares*, arXiv:2107.06687 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped _root_.InnerProductSpace _root_.Matrix.Norms.Frobenius

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-dimensional total least-squares objective
`q(α) = ‖α • y - s‖^2 / (α^2 + 1)`. -/
@[expose]
noncomputable def tlsRatio (s y : E) (α : ℝ) : ℝ :=
  ‖α • y - s‖ ^ 2 / (α ^ 2 + 1)

/-- Definitional expansion of `PaperLib.InnerProductSpace.tlsRatio`. -/
theorem tlsRatio_def (s y : E) (α : ℝ) :
    tlsRatio s y α = ‖α • y - s‖ ^ 2 / (α ^ 2 + 1) := rfl

@[simp, grind =]
theorem tlsRatio_zero_param (s y : E) : tlsRatio s y 0 = ‖s‖ ^ 2 := by
  simp [tlsRatio_def]

@[simp, grind =]
theorem tlsRatio_zero_left (y : E) (α : ℝ) :
    tlsRatio (0 : E) y α = α ^ 2 * ‖y‖ ^ 2 / (α ^ 2 + 1) := by
  simp [tlsRatio_def, norm_smul, mul_pow]

@[simp, grind =]
theorem tlsRatio_zero_right (s : E) (α : ℝ) :
    tlsRatio s (0 : E) α = ‖s‖ ^ 2 / (α ^ 2 + 1) := by
  simp [tlsRatio_def]

/-- Nonnegativity of `PaperLib.InnerProductSpace.tlsRatio`. -/
theorem tlsRatio_nonneg (s y : E) (α : ℝ) : 0 ≤ tlsRatio s y α := by
  unfold tlsRatio
  positivity

/-- Reciprocal symmetry of `PaperLib.InnerProductSpace.tlsRatio`: for `α ≠ 0`,
`tlsRatio s y α = tlsRatio y s α⁻¹`. -/
theorem tlsRatio_inv (s y : E) {α : ℝ} (hα : α ≠ 0) :
    tlsRatio s y α = tlsRatio y s α⁻¹ := by
  rw [tlsRatio_def, tlsRatio_def]
  have hvec : α⁻¹ • s - y = (-α⁻¹) • (α • y - s) := by
    rw [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    abel
  rw [hvec, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hα]
  ring

/-- Closed-form one-dimensional TLS step:
`(‖s‖² - ‖y‖² + √((‖y‖² - ‖s‖²)² + 4 ⟪s, y⟫²)) / (2 ⟪s, y⟫)`. -/
@[expose]
noncomputable def tlsStep (s y : E) : ℝ :=
  (⟪s, s⟫_ℝ - ⟪y, y⟫_ℝ + Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) /
    (2 * ⟪s, y⟫_ℝ)

/-- Definitional expansion of `PaperLib.InnerProductSpace.tlsStep`. -/
theorem tlsStep_def (s y : E) :
    tlsStep s y =
      (⟪s, s⟫_ℝ - ⟪y, y⟫_ℝ + Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) /
        (2 * ⟪s, y⟫_ℝ) := rfl

@[simp, grind =]
theorem tlsStep_zero_left (y : E) : tlsStep (0 : E) y = 0 := by
  simp [tlsStep_def]

@[simp, grind =]
theorem tlsStep_zero_right (s : E) : tlsStep s (0 : E) = 0 := by
  simp [tlsStep_def]

/-- For any nonzero vector `s`, `tlsStep s s = 1`. -/
@[simp, grind =]
theorem tlsStep_self {s : E} (hs : s ≠ 0) : tlsStep s s = 1 := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  rw [tlsStep_def, sub_self, zero_add, zero_pow two_ne_zero, zero_add]
  have h4 : Real.sqrt (4 * ⟪s, s⟫_ℝ ^ 2) = 2 * ⟪s, s⟫_ℝ := by
    rw [show 4 * ⟪s, s⟫_ℝ ^ 2 = (2 * ⟪s, s⟫_ℝ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [h4, div_self (by linarith)]

/-- Smaller eigenvalue of the `2 × 2` Gram matrix `[⟪y,y⟫, ⟪s,y⟫; ⟪s,y⟫, ⟪s,s⟫]`. -/
@[expose]
noncomputable def tlsMinVal (s y : E) : ℝ :=
  (⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ - Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) / 2

/-- Definitional expansion of `PaperLib.InnerProductSpace.tlsMinVal`. -/
theorem tlsMinVal_def (s y : E) :
    tlsMinVal s y =
      (⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ - Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) / 2 := rfl

/-- Larger eigenvalue of the `2 × 2` Gram matrix `[⟪y,y⟫, ⟪s,y⟫; ⟪s,y⟫, ⟪s,s⟫]`. -/
@[expose]
noncomputable def tlsMaxVal (s y : E) : ℝ :=
  (⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ + Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) / 2

/-- Definitional expansion of `PaperLib.InnerProductSpace.tlsMaxVal`. -/
theorem tlsMaxVal_def (s y : E) :
    tlsMaxVal s y =
      (⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ + Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2)) / 2 := rfl

@[simp, grind =]
theorem tlsMinVal_zero_left (y : E) : tlsMinVal (0 : E) y = 0 := by
  simp [tlsMinVal_def]

@[simp, grind =]
theorem tlsMinVal_zero_right (s : E) : tlsMinVal s (0 : E) = 0 := by
  simp [tlsMinVal_def]

@[simp, grind =]
theorem tlsMaxVal_zero_left (y : E) : tlsMaxVal (0 : E) y = ‖y‖ ^ 2 := by
  rw [tlsMaxVal_def]
  simp

@[simp, grind =]
theorem tlsMaxVal_zero_right (s : E) : tlsMaxVal s (0 : E) = ‖s‖ ^ 2 := by
  rw [tlsMaxVal_def]
  simp

end Defs

section Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of `PaperLib.InnerProductSpace.tlsMinVal`. -/
theorem tlsMinVal_nonneg (s y : E) : 0 ≤ tlsMinVal s y := by
  rw [tlsMinVal_def]
  have hcs : ⟪s, y⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪y, y⟫_ℝ := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm s y) 2
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq s, ← real_inner_self_eq_norm_sq y] at h1
    exact h1
  have hsum_nn : 0 ≤ ⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ :=
    add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  have hdisc_le : (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2 ≤ (⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ) ^ 2 := by
    nlinarith
  have hsqrt_le : Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) ≤ ⟪y, y⟫_ℝ + ⟪s, s⟫_ℝ :=
    (Real.sqrt_le_iff).mpr ⟨hsum_nn, hdisc_le⟩
  linarith

/-- Upper bound `tlsMinVal s y ≤ min ‖y‖^2 ‖s‖^2`. -/
theorem tlsMinVal_le_min_norm_sq (s y : E) :
    tlsMinVal s y ≤ min (‖y‖ ^ 2) (‖s‖ ^ 2) := by
  rw [tlsMinVal_def, ← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq s]
  have hdisc : |⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ| ≤
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ⟪s, y⟫_ℝ])
  have h1 : ⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ ≤
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) := (le_abs_self _).trans hdisc
  have h2 : -(⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ≤
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) := (neg_le_abs _).trans hdisc
  exact le_min (by linarith) (by linarith)

/-- Trace identity `tlsMinVal s y + tlsMaxVal s y = ‖y‖^2 + ‖s‖^2`. -/
theorem tlsMinVal_add_tlsMaxVal (s y : E) :
    tlsMinVal s y + tlsMaxVal s y = ‖y‖ ^ 2 + ‖s‖ ^ 2 := by
  rw [tlsMinVal_def, tlsMaxVal_def, ← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq s]
  ring

/-- Determinant identity `tlsMinVal s y * tlsMaxVal s y = ‖y‖^2 * ‖s‖^2 - ⟪s, y⟫^2`. -/
theorem tlsMinVal_mul_tlsMaxVal (s y : E) :
    tlsMinVal s y * tlsMaxVal s y = ‖y‖ ^ 2 * ‖s‖ ^ 2 - ⟪s, y⟫_ℝ ^ 2 := by
  rw [tlsMinVal_def, tlsMaxVal_def, ← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq s]
  have hsq :
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) ^ 2 =
        (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Whenever `⟪s, y⟫_ℝ ≠ 0`, `tlsMinVal s y < ‖y‖^2` strictly. -/
theorem tlsMinVal_lt_norm_sq_of_inner_ne_zero {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    tlsMinVal s y < ‖y‖ ^ 2 := by
  rw [tlsMinVal_def, ← real_inner_self_eq_norm_sq y]
  have hc2 : 0 < 4 * ⟪s, y⟫_ℝ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hc)
  have hlt : (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 < (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2 := by
    linarith
  have hsqrt_gt : |⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ| <
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith [neg_le_abs (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ)]

/-- **Exact quadratic excess identity for 1D TLS**: whenever `⟪s, y⟫_ℝ ≠ 0`,
`‖α • y - s‖^2 - tlsMinVal s y * (α^2 + 1) = (‖y‖^2 - tlsMinVal s y) * (α - tlsStep s y)^2`
for every `α : ℝ`. -/
theorem norm_sq_sub_tlsMinVal_mul_eq {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) (α : ℝ) :
    ‖α • y - s‖ ^ 2 - tlsMinVal s y * (α ^ 2 + 1) =
      (‖y‖ ^ 2 - tlsMinVal s y) * (α - tlsStep s y) ^ 2 := by
  set a : ℝ := ‖y‖ ^ 2
  set b : ℝ := ‖s‖ ^ 2
  set c : ℝ := ⟪s, y⟫_ℝ
  set D : ℝ := Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)
  have ha : ⟪y, y⟫_ℝ = a := real_inner_self_eq_norm_sq y
  have hb : ⟪s, s⟫_ℝ = b := real_inner_self_eq_norm_sq s
  have hD_sq : D ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  have hnorm_expand : ‖α • y - s‖ ^ 2 = a * α ^ 2 - 2 * c * α + b := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm s y]
    simp only [a, b, c]
    ring
  have hlam : tlsMinVal s y = (a + b - D) / 2 := by
    rw [tlsMinVal_def, ha, hb]
  have hstep : tlsStep s y = (b - a + D) / (2 * c) := by
    rw [tlsStep_def, ha, hb]
  have h1 : (a - tlsMinVal s y) * tlsStep s y = c := by
    rw [hlam, hstep]
    field_simp [hc]
    nlinarith [hD_sq]
  have h2 : (a - tlsMinVal s y) * tlsStep s y ^ 2 = b - tlsMinVal s y := by
    calc (a - tlsMinVal s y) * tlsStep s y ^ 2
        = ((a - tlsMinVal s y) * tlsStep s y) * tlsStep s y := by ring
      _ = c * tlsStep s y := by rw [h1]
      _ = b - tlsMinVal s y := by
          rw [hstep, hlam]
          field_simp [hc]
          ring
  rw [hnorm_expand]
  calc a * α ^ 2 - 2 * c * α + b - tlsMinVal s y * (α ^ 2 + 1)
      = (a - tlsMinVal s y) * α ^ 2 - 2 * c * α + (b - tlsMinVal s y) := by ring
    _ = (a - tlsMinVal s y) * α ^ 2 - 2 * ((a - tlsMinVal s y) * tlsStep s y) * α +
          (a - tlsMinVal s y) * tlsStep s y ^ 2 := by rw [h1, h2]
    _ = (a - tlsMinVal s y) * (α - tlsStep s y) ^ 2 := by ring

/-- At `α = tlsStep s y`, `tlsRatio s y (tlsStep s y) = tlsMinVal s y` whenever `⟪s, y⟫_ℝ ≠ 0`. -/
theorem tlsRatio_tlsStep_eq_tlsMinVal {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    tlsRatio s y (tlsStep s y) = tlsMinVal s y := by
  have hden : (tlsStep s y) ^ 2 + 1 ≠ 0 := by positivity
  have hid := norm_sq_sub_tlsMinVal_mul_eq hc (tlsStep s y)
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hid
  rw [tlsRatio_def, hid, mul_div_cancel_right₀ _ hden]

/-- Exact excess formula for `tlsRatio`: whenever `⟪s, y⟫_ℝ ≠ 0`,
`tlsRatio s y α - tlsMinVal s y = ((‖y‖^2 - tlsMinVal s y) / (α^2 + 1)) * (α - tlsStep s y)^2`. -/
theorem tlsRatio_sub_tlsMinVal_eq {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) (α : ℝ) :
    tlsRatio s y α - tlsMinVal s y =
      ((‖y‖ ^ 2 - tlsMinVal s y) / (α ^ 2 + 1)) * (α - tlsStep s y) ^ 2 := by
  have hden : α ^ 2 + 1 ≠ 0 := by positivity
  have hid := norm_sq_sub_tlsMinVal_mul_eq hc α
  rw [tlsRatio_def]
  field_simp [hden]
  linarith

/-- Whenever `⟪s, y⟫_ℝ ≠ 0`, `tlsStep s y` attains the global minimum of `tlsRatio s y` over `ℝ`. -/
theorem isLeast_tlsRatio_tlsStep {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    IsLeast (Set.range (tlsRatio s y)) (tlsRatio s y (tlsStep s y)) := by
  refine ⟨⟨tlsStep s y, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  rw [tlsRatio_tlsStep_eq_tlsMinVal hc]
  have hgap : 0 < ‖y‖ ^ 2 - tlsMinVal s y := sub_pos.mpr (tlsMinVal_lt_norm_sq_of_inner_ne_zero hc)
  have hdiff := tlsRatio_sub_tlsMinVal_eq hc α
  have hnn : 0 ≤ ((‖y‖ ^ 2 - tlsMinVal s y) / (α ^ 2 + 1)) * (α - tlsStep s y) ^ 2 := by
    positivity
  linarith

/-- Strict uniqueness characterization of the 1D TLS minimizer: whenever `⟪s, y⟫_ℝ ≠ 0`,
`tlsRatio s y α ≤ tlsRatio s y (tlsStep s y) ↔ α = tlsStep s y`. -/
theorem tlsRatio_le_tlsRatio_tlsStep_iff {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) (α : ℝ) :
    tlsRatio s y α ≤ tlsRatio s y (tlsStep s y) ↔ α = tlsStep s y := by
  constructor
  · intro hle
    have hge := (isLeast_tlsRatio_tlsStep hc).2 ⟨α, rfl⟩
    have heq : tlsRatio s y α = tlsMinVal s y :=
      (le_antisymm hle hge).trans (tlsRatio_tlsStep_eq_tlsMinVal hc)
    have hdiff := tlsRatio_sub_tlsMinVal_eq hc α
    rw [heq, sub_self, eq_comm, mul_eq_zero] at hdiff
    have hgap : 0 < ‖y‖ ^ 2 - tlsMinVal s y :=
      sub_pos.mpr (tlsMinVal_lt_norm_sq_of_inner_ne_zero hc)
    have hcoef : (‖y‖ ^ 2 - tlsMinVal s y) / (α ^ 2 + 1) ≠ 0 := by positivity
    rcases hdiff with h0 | hsq
    · exact False.elim (hcoef h0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact le_rfl

/-- Strict inequality: for `⟪s, y⟫_ℝ ≠ 0` and `α ≠ tlsStep s y`,
`tlsRatio s y (tlsStep s y) < tlsRatio s y α`. -/
theorem tlsRatio_tlsStep_lt {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) {α : ℝ} (hα : α ≠ tlsStep s y) :
    tlsRatio s y (tlsStep s y) < tlsRatio s y α :=
  lt_of_not_ge fun h ↦ hα ((tlsRatio_le_tlsRatio_tlsStep_iff hc α).mp h)

/-- Reciprocal product identity `tlsStep s y * tlsStep y s = 1` whenever `⟪s, y⟫_ℝ ≠ 0`. -/
theorem tlsStep_mul_symm {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    tlsStep s y * tlsStep y s = 1 := by
  have hcy : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm s y
  rw [tlsStep_def, tlsStep_def, hcy]
  have hsq :
      Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) ^ 2 =
        (⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsym_sqrt :
      Real.sqrt ((⟪s, s⟫_ℝ - ⟪y, y⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) =
        Real.sqrt ((⟪y, y⟫_ℝ - ⟪s, s⟫_ℝ) ^ 2 + 4 * ⟪s, y⟫_ℝ ^ 2) := by
    congr 1; ring
  rw [hsym_sqrt]
  field_simp [hc]
  nlinarith [hsq]

/-- Nonvanishing of `tlsStep s y` when `⟪s, y⟫_ℝ ≠ 0`. -/
theorem tlsStep_ne_zero {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) : tlsStep s y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (tlsStep_mul_symm hc)

/-- **Inverse quasi-Newton TLS duality**: whenever `⟪s, y⟫_ℝ ≠ 0`,
`tlsStep y s = (tlsStep s y)⁻¹`. -/
theorem tlsStep_symm_inv {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    tlsStep y s = (tlsStep s y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (tlsStep_mul_symm hc)

/-- Reciprocal form of inverse quasi-Newton TLS duality: `(tlsStep y s)⁻¹ = tlsStep s y`. -/
theorem inv_tlsStep_symm {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    (tlsStep y s)⁻¹ = tlsStep s y :=
  (eq_inv_of_mul_eq_one_left (tlsStep_mul_symm hc)).symm

/-- Exact quadratic decomposition for 1D ordinary least squares `α ↦ ‖s - α • y‖^2`. -/
theorem norm_sq_sub_smul_eq (s : E) {y : E} (hy : y ≠ 0) (α : ℝ) :
    ‖s - α • y‖ ^ 2 =
      ‖y‖ ^ 2 * (α - bb2Stepsize s y) ^ 2 + (‖s‖ ^ 2 - ⟪s, y⟫_ℝ ^ 2 / ‖y‖ ^ 2) := by
  have hy2 : ‖y‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hy)).ne'
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    bb2Stepsize_def, real_inner_self_eq_norm_sq]
  field_simp [hy2]
  ring

/-- **1D OLS unique minimizer**: whenever `y ≠ 0`, `bb2Stepsize s y = ⟪s, y⟫ / ⟪y, y⟫` attains the
global minimum of `α ↦ ‖s - α • y‖^2`. -/
theorem isLeast_olsRatio_bb2Stepsize (s : E) {y : E} (hy : y ≠ 0) :
    IsLeast (Set.range fun α : ℝ ↦ ‖s - α • y‖ ^ 2) (‖s - bb2Stepsize s y • y‖ ^ 2) := by
  refine ⟨⟨bb2Stepsize s y, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [norm_sq_sub_smul_eq s hy α, norm_sq_sub_smul_eq s hy (bb2Stepsize s y), sub_self,
    zero_pow two_ne_zero, mul_zero, zero_add]
  exact le_add_of_nonneg_left (by positivity)

/-- Strict uniqueness of the 1D OLS minimizer `bb2Stepsize s y` when `y ≠ 0`. -/
theorem olsRatio_le_iff (s : E) {y : E} (hy : y ≠ 0) (α : ℝ) :
    ‖s - α • y‖ ^ 2 ≤ ‖s - bb2Stepsize s y • y‖ ^ 2 ↔ α = bb2Stepsize s y := by
  constructor
  · intro hle
    rw [norm_sq_sub_smul_eq s hy α, norm_sq_sub_smul_eq s hy (bb2Stepsize s y), sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add] at hle
    have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    have hsq0 : (α - bb2Stepsize s y) ^ 2 ≤ 0 := by nlinarith
    have hsq : (α - bb2Stepsize s y) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    exact le_rfl

/-- Reduction of 1D DLS `‖s - α • y‖^2 / α^2` (`α ≠ 0`) to inverse OLS `‖α⁻¹ • s - y‖^2`. -/
theorem dlsRatio_eq_inv_ols (s y : E) {α : ℝ} (hα : α ≠ 0) :
    ‖s - α • y‖ ^ 2 / α ^ 2 = ‖y - α⁻¹ • s‖ ^ 2 := by
  have hvec : y - α⁻¹ • s = (-α⁻¹) • (s - α • y) := by
    rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hα, neg_smul, neg_one_smul]
    abel
  rw [hvec, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hα]

/-- **1D DLS unique minimizer**: whenever `⟪s, y⟫_ℝ ≠ 0`, `bb1Stepsize s y = ⟪s, s⟫ / ⟪s, y⟫`
attains the minimum of `‖s - α • y‖^2 / α^2` over `α ≠ 0`. -/
theorem isLeast_dlsRatio_bb1Stepsize {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    IsLeast {v : ℝ | ∃ α : ℝ, α ≠ 0 ∧ v = ‖s - α • y‖ ^ 2 / α ^ 2}
      (‖s - bb1Stepsize s y • y‖ ^ 2 / (bb1Stepsize s y) ^ 2) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ hc (by rw [h0, inner_zero_left])
  have hss_pos : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs_ne
  have hbb1_ne : bb1Stepsize s y ≠ 0 := by
    rw [bb1Stepsize_def]
    exact div_ne_zero hss_pos.ne' hc
  have hinv_eq : (bb1Stepsize s y)⁻¹ = bb2Stepsize y s := by
    rw [bb1Stepsize_def, bb2Stepsize_def, inv_div, real_inner_comm]
  refine ⟨⟨bb1Stepsize s y, hbb1_ne, rfl⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  rw [dlsRatio_eq_inv_ols s y hbb1_ne, dlsRatio_eq_inv_ols s y hα, hinv_eq]
  exact (isLeast_olsRatio_bb2Stepsize y hs_ne).2 ⟨α⁻¹, rfl⟩

/-- Strict uniqueness of the 1D DLS minimizer `bb1Stepsize s y` over `α ≠ 0`. -/
theorem dlsRatio_le_iff {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) {α : ℝ} (hα : α ≠ 0) :
    ‖s - α • y‖ ^ 2 / α ^ 2 ≤ ‖s - bb1Stepsize s y • y‖ ^ 2 / (bb1Stepsize s y) ^ 2 ↔
      α = bb1Stepsize s y := by
  have hs_ne : s ≠ 0 := fun h0 ↦ hc (by rw [h0, inner_zero_left])
  have hss_pos : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs_ne
  have hbb1_ne : bb1Stepsize s y ≠ 0 := by
    rw [bb1Stepsize_def]
    exact div_ne_zero hss_pos.ne' hc
  have hinv_eq : (bb1Stepsize s y)⁻¹ = bb2Stepsize y s := by
    rw [bb1Stepsize_def, bb2Stepsize_def, inv_div, real_inner_comm]
  constructor
  · intro hle
    rw [dlsRatio_eq_inv_ols s y hα, dlsRatio_eq_inv_ols s y hbb1_ne, hinv_eq] at hle
    have hα_inv := (olsRatio_le_iff y hs_ne α⁻¹).mp hle
    rw [← hinv_eq] at hα_inv
    exact inv_injective hα_inv
  · rintro rfl
    exact le_rfl

/-- Reciprocal relation between inverse 1D OLS (`bb2Stepsize y s`) and `bb1Stepsize s y`
when `⟪s, y⟫_ℝ ≠ 0`. -/
theorem inv_bb2Stepsize_symm_eq_bb1Stepsize {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    (bb2Stepsize y s)⁻¹ = bb1Stepsize s y := by
  have hs_ne : s ≠ 0 := fun h0 ↦ hc (by rw [h0, inner_zero_left])
  have hss_ne : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs_ne).ne'
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [bb1Stepsize_def, bb2Stepsize_def, real_inner_comm s y]
  field_simp [hss_ne, hc]

/-- Reciprocal relation between inverse 1D DLS (`bb1Stepsize y s`) and `bb2Stepsize s y`
when `⟪s, y⟫_ℝ ≠ 0`. -/
theorem inv_bb1Stepsize_symm_eq_bb2Stepsize {s y : E} (hc : ⟪s, y⟫_ℝ ≠ 0) :
    (bb1Stepsize y s)⁻¹ = bb2Stepsize s y := by
  have hy_ne : y ≠ 0 := fun h0 ↦ hc (by rw [h0, inner_zero_right])
  have hyy_ne : ⟪y, y⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hy_ne).ne'
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [bb2Stepsize_def, bb1Stepsize_def, real_inner_comm s y]
  field_simp [hyy_ne, hc]

end Optimality

section BoundaryAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `⟪s, y⟫_ℝ = 0`, `tlsRatio s y α = (α^2 * ‖y‖^2 + ‖s‖^2) / (α^2 + 1)`. -/
theorem tlsRatio_of_inner_eq_zero {s y : E} (hc : ⟪s, y⟫_ℝ = 0) (α : ℝ) :
    tlsRatio s y α = (α ^ 2 * ‖y‖ ^ 2 + ‖s‖ ^ 2) / (α ^ 2 + 1) := by
  rw [tlsRatio_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_comm s y, hc]
  ring

/-- When `⟪s, y⟫_ℝ = 0` and `‖s‖ ≤ ‖y‖`, `α = 0` attains the global minimum `‖s‖^2` of
`tlsRatio s y`. -/
theorem isLeast_tlsRatio_zero_of_inner_eq_zero_of_le {s y : E} (hc : ⟪s, y⟫_ℝ = 0)
    (hle : ‖s‖ ≤ ‖y‖) :
    IsLeast (Set.range (tlsRatio s y)) (tlsRatio s y 0) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  rw [tlsRatio_zero_param, tlsRatio_of_inner_eq_zero hc α]
  have hden : 0 < α ^ 2 + 1 := by positivity
  rw [le_div_iff₀ hden]
  have hsq : ‖s‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [sq_nonneg α]

/-- Concrete `Fin 2` witness realizing a strict unique 1D TLS minimum at `1 + √2`:
for `s = (2, 1)` and `y = (1, 0)`, `⟪s, y⟫ = 2`, `tlsStep s y = 1 + √2`, and
`tlsMinVal s y = 3 - 2√2`. -/
theorem exists_tlsRatio_strict_min_finTwo :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ⟪s, y⟫_ℝ = 2 ∧ tlsStep s y = 1 + Real.sqrt 2 ∧ tlsMinVal s y = 3 - 2 * Real.sqrt 2 ∧
      IsLeast (Set.range (tlsRatio s y)) (tlsRatio s y (tlsStep s y)) ∧
      ∀ α : ℝ, α ≠ tlsStep s y → tlsRatio s y (tlsStep s y) < tlsRatio s y α := by
  intro s y
  have hsy : ⟪s, y⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [s, y]
  have hss : ⟪s, s⟫_ℝ = 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [s]; norm_num
  have hyy : ⟪y, y⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [y]
  have hc : ⟪s, y⟫_ℝ ≠ 0 := by rw [hsy]; norm_num
  have hsqrt32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hstep : tlsStep s y = 1 + Real.sqrt 2 := by
    rw [tlsStep_def, hss, hyy, hsy]
    norm_num
    rw [hsqrt32]
    ring
  have hmin : tlsMinVal s y = 3 - 2 * Real.sqrt 2 := by
    rw [tlsMinVal_def, hss, hyy, hsy]
    norm_num
    rw [hsqrt32]
    ring
  exact ⟨hsy, hstep, hmin, isLeast_tlsRatio_tlsStep hc, fun α hα ↦ tlsRatio_tlsStep_lt hc hα⟩

/-- Sharpness witness for the orthogonal case `⟪s, y⟫ = 0` when `‖y‖ < ‖s‖`:
for `s = (2, 0)` and `y = (0, 1)`, `⟪s, y⟫ = 0`, `sInf (Set.range (tlsRatio s y)) = 1 = ‖y‖^2`,
and no `α : ℝ` attains the infimum. -/
theorem exists_not_attained_tlsRatio_of_inner_eq_zero :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ⟪s, y⟫_ℝ = 0 ∧ ‖y‖ < ‖s‖ ∧
      sInf (Set.range (tlsRatio s y)) = 1 ∧
      ∀ α : ℝ, 1 < tlsRatio s y α := by
  intro s y
  have hsy : ⟪s, y⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [s, y]
  have hs2 : ‖s‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [s]; norm_num
  have hy2 : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y]
  have hlt_norm : ‖y‖ < ‖s‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hy2, hs2]; norm_num)
  have hgt (α : ℝ) : 1 < tlsRatio s y α := by
    rw [tlsRatio_of_inner_eq_zero hsy α, hy2, hs2, lt_div_iff₀ (by positivity)]
    linarith
  have hsInf : sInf (Set.range (tlsRatio s y)) = 1 := by
    refine le_antisymm ?_
      (le_csInf ⟨tlsRatio s y 0, 0, rfl⟩ fun _ hv ↦ by obtain ⟨α, rfl⟩ := hv; exact (hgt α).le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (3 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
    have hmem : tlsRatio s y (n : ℝ) ∈ Set.range (tlsRatio s y) := ⟨(n : ℝ), rfl⟩
    refine (csInf_le ⟨0, fun _ hv ↦ by
        obtain ⟨α, rfl⟩ := hv; exact tlsRatio_nonneg s y α⟩ hmem).trans ?_
    rw [tlsRatio_of_inner_eq_zero hsy (n : ℝ), hy2, hs2]
    have h3 : 3 / ((n : ℝ) ^ 2 + 1) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      have hn1 : 1 ≤ (n : ℝ) := by
        have hpos : (0 : ℝ) < (n : ℝ) := (div_pos (by norm_num) hε).trans hn
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [(div_lt_iff₀ hε).mp hn]
    have heq : ((n : ℝ) ^ 2 * 1 + 4) / ((n : ℝ) ^ 2 + 1) = 1 + 3 / ((n : ℝ) ^ 2 + 1) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  exact ⟨hsy, hlt_norm, hsInf, hgt⟩

end BoundaryAndWitnesses

end PaperLib.InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-- **Bridge between one-column matrix TLS and 1D Hilbert-space `tlsMinVal`**:
for `y s : EuclideanSpace ℝ m` with `⟪s, y⟫_ℝ ≠ 0`, the global matrix TLS infimum for
`Matrix.replicateCol (Fin 1) y.ofLp` and `s` equals `PaperLib.InnerProductSpace.tlsMinVal s y` and
is strictly attained at `α = PaperLib.InnerProductSpace.tlsStep s y`. -/
theorem sInf_tls_replicateCol_finOne_eq_tlsMinVal {m : Type*} [Fintype m]
    (y s : EuclideanSpace ℝ m) (hc : ⟪s, y⟫_ℝ ≠ 0) :
    sInf {v : ℝ | ∃ (E : Matrix m (Fin 1) ℝ) (r : EuclideanSpace ℝ m)
          (x : EuclideanSpace ℝ (Fin 1)),
        (Matrix.replicateCol (Fin 1) y.ofLp + E).toEuclideanLin x = s + r ∧
          v = (open scoped _root_.Matrix.Norms.Frobenius in ‖E‖ ^ 2) + ‖r‖ ^ 2} =
      PaperLib.InnerProductSpace.tlsMinVal s y := by
  rw [sInf_tls_replicateCol_finOne]
  have hleast := PaperLib.InnerProductSpace.isLeast_tlsRatio_tlsStep hc
  rw [PaperLib.InnerProductSpace.tlsRatio_tlsStep_eq_tlsMinVal hc] at hleast
  exact hleast.csInf_eq

end PaperLib.Matrix
