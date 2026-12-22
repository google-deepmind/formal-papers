module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Symplectic Transfer Matrices and Unimodular Spectral Regimes

This module develops canonical $\mathrm{SL}(2, R)$ spectral regime characterizations and the
algebraic structure of two-by-two symplectic second-order difference transfer matrices
$T(t) = \begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix}$ and their signed companions
$T_-(t) = \begin{pmatrix} 0 & 1 \\ -1 & t \end{pmatrix}$.

Building on `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo` and
`TauCeti.LinearAlgebra.Matrix.Trace.FinTwo`, we provide dot-notation abbreviations
`Matrix.SpecialLinearGroup.IsParabolic`, `Matrix.SpecialLinearGroup.IsElliptic`, and
`Matrix.SpecialLinearGroup.IsHyperbolic` delegating definitionally to `Matrix.IsParabolic`,
`Matrix.IsElliptic`, and `Matrix.IsHyperbolic` (so scalar matrices $\pm I_2$ are sharply separated
from parabolic elements at the $|\mathrm{tr}\,M| = 2$ threshold), prove real-eigenvalue
diagonalizability of hyperbolic elements in $\mathrm{GL}(2, \mathbb{R})$, and establish the
parity-transpose reversal trace symmetry of ordered symplectic transfer matrix products.

## Main declarations

- `Matrix.trace_conj_generalLinearGroup`, `Matrix.det_conj_generalLinearGroup`,
  `Matrix.SpecialLinearGroup.det_sub_smul_one_fin_two`, `Matrix.SpecialLinearGroup.conjRightGL`:
  general $\mathrm{GL}(\iota, R)$ conjugation trace/determinant invariance and $\mathrm{SL}(2, R)$
  characteristic pencil and conjugation API.
- `Matrix.SpecialLinearGroup.IsParabolic`, `Matrix.SpecialLinearGroup.IsElliptic`,
  `Matrix.SpecialLinearGroup.IsHyperbolic`, `Matrix.SpecialLinearGroup.not_isParabolic_one`,
  `Matrix.SpecialLinearGroup.not_isParabolic_neg_one`, `Matrix.SpecialLinearGroup.isElliptic_iff`,
  `Matrix.SpecialLinearGroup.isHyperbolic_iff`,
  `Matrix.SpecialLinearGroup.abs_trace_eq_two_iff_isParabolic_or_eq_one_or_eq_neg_one`,
  `Matrix.SpecialLinearGroup.isParabolic_iff_abs_trace_eq_two_and_ne`,
  `Matrix.SpecialLinearGroup.isElliptic_or_isParabolic_or_eq_one_or_eq_neg_one_or_isHyperbolic`:
  canonical spectral regimes on $\mathrm{SL}(2, R)$, trace characterizations, scalar separation at
  $|\mathrm{tr}\,M| = 2$, and exhaustive five-way classification.
- `Matrix.SpecialLinearGroup.isHyperbolic_iff_exists_real_root`,
  `Matrix.SpecialLinearGroup.IsHyperbolic.exists_gl2_conj_diagonal`:
  real-eigenvalue characterization and $\mathrm{GL}(2, \mathbb{R})$ diagonalization of hyperbolic
  matrices in $\mathrm{SL}(2, \mathbb{R})$.
- `Matrix.symplecticTransfer`, `Matrix.symplecticTransferNeg`, `Matrix.symplecticTransferProd`,
  `Matrix.symplecticTransferNegProd`, `Matrix.symplecticTransferSL`,
  `Matrix.symplecticTransferSL_inj`, `Matrix.symplecticTransferNegSL`, `Matrix.parityDiag`,
  `Matrix.trace_list_reverse_symplecticTransfer`, `Matrix.trace_symplecticTransferProd_rev`,
  `Matrix.isElliptic_symplecticTransferSL_iff`, `Matrix.isParabolic_symplecticTransferSL_iff`,
  `Matrix.isHyperbolic_symplecticTransferSL_iff`:
  canonical symplectic transfer matrices, ordered products, parity-transpose reversal trace
  symmetry, and spectral regime characterizations.

## References

* Lucas Dunckley, Bryn Davies, *Hierarchical Band Gaps in Complex Periodic Systems*,
  arXiv:2401.06689 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. General $\mathrm{GL}(\iota, R)$ Conjugation and $\mathrm{SL}(2, R)$ Spectral Regimes -/

section Conjugation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Conjugating any square matrix $A$ by $P \in \mathrm{GL}(\iota, R)$ preserves its trace:
$\mathrm{tr}(P^{-1} A P) = \mathrm{tr}(A)$. -/
theorem trace_conj_generalLinearGroup (P : GeneralLinearGroup ι R) (A : Matrix ι ι R) :
    ((P⁻¹ : Matrix ι ι R) * A * (P : Matrix ι ι R)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, ← Matrix.coe_units_inv, P.mul_inv, Matrix.one_mul]

/-- Conjugating any square matrix $A$ by $P \in \mathrm{GL}(\iota, R)$ preserves its determinant:
$\det(P^{-1} A P) = \det(A)$. -/
theorem det_conj_generalLinearGroup (P : GeneralLinearGroup ι R) (A : Matrix ι ι R) :
    ((P⁻¹ : Matrix ι ι R) * A * (P : Matrix ι ι R)).det = A.det := by
  rw [det_mul, det_mul, mul_right_comm _ A.det, ← det_mul, ← Matrix.coe_units_inv, P.inv_mul,
    det_one, one_mul]

end Conjugation

namespace SpecialLinearGroup

section CommRing

variable {R : Type*} [CommRing R]

/-- Characteristic quadratic identity for $M \in \mathrm{SL}(2, R)$:
$\det(M - \mu I_2) = \mu^2 - (\mathrm{tr}\,M)\mu + 1$. -/
theorem det_sub_smul_one_fin_two (M : SpecialLinearGroup (Fin 2) R) (μ : R) :
    ((M : Matrix (Fin 2) (Fin 2) R) - μ • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      μ ^ 2 - (M : Matrix (Fin 2) (Fin 2) R).trace * μ + 1 := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two (M : Matrix (Fin 2) (Fin 2) R) 1 μ
  rw [one_smul, M.det_coe] at h
  linear_combination h

/-- Right conjugation of $M \in \mathrm{SL}(2, R)$ by $P \in \mathrm{GL}(2, R)$, sending $M$ to
$P^{-1} M P \in \mathrm{SL}(2, R)$. -/
noncomputable def conjRightGL (P : GeneralLinearGroup (Fin 2) R)
    (M : SpecialLinearGroup (Fin 2) R) : SpecialLinearGroup (Fin 2) R :=
  ⟨(P⁻¹ : Matrix (Fin 2) (Fin 2) R) * (M : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R), (det_conj_generalLinearGroup P M).trans M.det_coe⟩

lemma conjRightGL_def (P : GeneralLinearGroup (Fin 2) R) (M : SpecialLinearGroup (Fin 2) R) :
    M.conjRightGL P = ⟨(P⁻¹ : Matrix (Fin 2) (Fin 2) R) * (M : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R), (det_conj_generalLinearGroup P M).trans M.det_coe⟩ := by rfl

@[simp, grind =] lemma coe_conjRightGL (P : GeneralLinearGroup (Fin 2) R)
    (M : SpecialLinearGroup (Fin 2) R) :
    ((M.conjRightGL P : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (P⁻¹ : Matrix (Fin 2) (Fin 2) R) * (M : Matrix (Fin 2) (Fin 2) R) *
        (P : Matrix (Fin 2) (Fin 2) R) := by rfl

/-- An element $M \in \mathrm{SL}(2, R)$ is *parabolic* if its underlying matrix is parabolic in
the sense of `Matrix.IsParabolic` (non-scalar with zero discriminant). -/
abbrev IsParabolic (M : SpecialLinearGroup (Fin 2) R) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) R).IsParabolic

/-- The identity matrix $I_2 \in \mathrm{SL}(2, R)$ is scalar and hence not parabolic. -/
theorem not_isParabolic_one : ¬(1 : SpecialLinearGroup (Fin 2) R).IsParabolic := fun h ↦
  h.1 ⟨1, by simp⟩

/-- The negative identity matrix $-I_2 \in \mathrm{SL}(2, R)$ is scalar and hence not parabolic. -/
theorem not_isParabolic_neg_one : ¬(-1 : SpecialLinearGroup (Fin 2) R).IsParabolic := fun h ↦
  h.1 ⟨-1, by rw [map_neg, map_one, coe_neg, coe_one]⟩

/-- Every parabolic element of $\mathrm{SL}(2, R)$ is distinct from $I_2$. -/
theorem IsParabolic.ne_one {M : SpecialLinearGroup (Fin 2) R} (h : M.IsParabolic) : M ≠ 1 :=
  fun h1 ↦ not_isParabolic_one (h1 ▸ h)

/-- Every parabolic element of $\mathrm{SL}(2, R)$ is distinct from $-I_2$. -/
theorem IsParabolic.ne_neg_one {M : SpecialLinearGroup (Fin 2) R} (h : M.IsParabolic) :
    M ≠ -1 :=
  fun h1 ↦ not_isParabolic_neg_one (h1 ▸ h)

private lemma discr_inv_fin_two (M : SpecialLinearGroup (Fin 2) R) :
    ((M⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).discr =
      (M : Matrix (Fin 2) (Fin 2) R).discr := by
  rw [discr_fin_two, discr_fin_two, trace_inv_fin_two, M⁻¹.det_coe, M.det_coe]

private lemma discr_transpose_fin_two (M : SpecialLinearGroup (Fin 2) R) :
    (M.transpose : Matrix (Fin 2) (Fin 2) R).discr = (M : Matrix (Fin 2) (Fin 2) R).discr := by
  rw [discr_fin_two, discr_fin_two, coe_transpose, trace_transpose, det_transpose]

private lemma isParabolic_inv_imp {M : SpecialLinearGroup (Fin 2) R} (h : M.IsParabolic) :
    M⁻¹.IsParabolic := by
  refine ⟨?_, (discr_inv_fin_two M).trans h.2⟩
  rintro ⟨r, hr⟩
  apply h.1
  refine ⟨r, ?_⟩
  have hadj : adjugate ((M⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (M : Matrix (Fin 2) (Fin 2) R) := by
    rw [← coe_inv, inv_inv]
  rw [← hadj, ← hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Inversion invariance of `IsParabolic` on $\mathrm{SL}(2, R)$. -/
theorem isParabolic_inv (M : SpecialLinearGroup (Fin 2) R) :
    M⁻¹.IsParabolic ↔ M.IsParabolic :=
  ⟨fun h ↦ inv_inv M ▸ isParabolic_inv_imp h, isParabolic_inv_imp⟩

/-- Transpose invariance of `IsParabolic` on $\mathrm{SL}(2, R)$. -/
theorem isParabolic_transpose (M : SpecialLinearGroup (Fin 2) R) :
    M.transpose.IsParabolic ↔ M.IsParabolic := by
  have hsc : (M.transpose : Matrix (Fin 2) (Fin 2) R) ∈ Set.range (scalar (Fin 2)) ↔
      (M : Matrix (Fin 2) (Fin 2) R) ∈ Set.range (scalar (Fin 2)) := by
    constructor <;> rintro ⟨r, hr⟩ <;> refine ⟨r, ?_⟩
    · have ht := congrArg Matrix.transpose hr
      simpa [coe_transpose] using ht
    · rw [coe_transpose, ← hr]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [IsParabolic, Matrix.IsParabolic, hsc, discr_transpose_fin_two]

/-- $\mathrm{GL}(2, R)$ right-conjugation invariance of `IsParabolic`. -/
theorem isParabolic_conjRightGL (P : GeneralLinearGroup (Fin 2) R)
    (M : SpecialLinearGroup (Fin 2) R) :
    (M.conjRightGL P).IsParabolic ↔ M.IsParabolic :=
  Matrix.isParabolic_conj'_iff P

end CommRing

section Preorder

variable {R : Type*} [CommRing R] [Preorder R]

/-- An element $M \in \mathrm{SL}(2, R)$ is *elliptic* if its underlying matrix has negative
discriminant (`Matrix.IsElliptic`). -/
abbrev IsElliptic (M : SpecialLinearGroup (Fin 2) R) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) R).IsElliptic

/-- An element $M \in \mathrm{SL}(2, R)$ is *hyperbolic* if its underlying matrix has positive
discriminant (`Matrix.IsHyperbolic`). -/
abbrev IsHyperbolic (M : SpecialLinearGroup (Fin 2) R) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) R).IsHyperbolic

/-- Inversion invariance of `IsElliptic` on $\mathrm{SL}(2, R)$. -/
theorem isElliptic_inv (M : SpecialLinearGroup (Fin 2) R) :
    M⁻¹.IsElliptic ↔ M.IsElliptic := by
  simp only [IsElliptic, Matrix.IsElliptic, discr_inv_fin_two]

/-- Inversion invariance of `IsHyperbolic` on $\mathrm{SL}(2, R)$. -/
theorem isHyperbolic_inv (M : SpecialLinearGroup (Fin 2) R) :
    M⁻¹.IsHyperbolic ↔ M.IsHyperbolic := by
  simp only [IsHyperbolic, Matrix.IsHyperbolic, discr_inv_fin_two]

/-- Transpose invariance of `IsElliptic` on $\mathrm{SL}(2, R)$. -/
theorem isElliptic_transpose (M : SpecialLinearGroup (Fin 2) R) :
    M.transpose.IsElliptic ↔ M.IsElliptic := by
  simp only [IsElliptic, Matrix.IsElliptic, discr_transpose_fin_two]

/-- Transpose invariance of `IsHyperbolic` on $\mathrm{SL}(2, R)$. -/
theorem isHyperbolic_transpose (M : SpecialLinearGroup (Fin 2) R) :
    M.transpose.IsHyperbolic ↔ M.IsHyperbolic := by
  simp only [IsHyperbolic, Matrix.IsHyperbolic, discr_transpose_fin_two]

/-- $\mathrm{GL}(2, R)$ right-conjugation invariance of `IsElliptic`. -/
theorem isElliptic_conjRightGL (P : GeneralLinearGroup (Fin 2) R)
    (M : SpecialLinearGroup (Fin 2) R) :
    (M.conjRightGL P).IsElliptic ↔ M.IsElliptic :=
  Matrix.isElliptic_conj'_iff P

/-- $\mathrm{GL}(2, R)$ right-conjugation invariance of `IsHyperbolic`. -/
theorem isHyperbolic_conjRightGL (P : GeneralLinearGroup (Fin 2) R)
    (M : SpecialLinearGroup (Fin 2) R) :
    (M.conjRightGL P).IsHyperbolic ↔ M.IsHyperbolic :=
  Matrix.isHyperbolic_conj'_iff P

end Preorder

section StrictOrdered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Trace characterization of elliptic elements in $\mathrm{SL}(2, R)$:
$M$ is elliptic if and only if $|\mathrm{tr}\,M| < 2$. -/
theorem isElliptic_iff (M : SpecialLinearGroup (Fin 2) R) :
    M.IsElliptic ↔ |(M : Matrix (Fin 2) (Fin 2) R).trace| < 2 :=
  Matrix.isElliptic_iff_abs_trace_lt_two M.det_coe

/-- Trace characterization of hyperbolic elements in $\mathrm{SL}(2, R)$:
$M$ is hyperbolic if and only if $2 < |\mathrm{tr}\,M|$. -/
theorem isHyperbolic_iff (M : SpecialLinearGroup (Fin 2) R) :
    M.IsHyperbolic ↔ 2 < |(M : Matrix (Fin 2) (Fin 2) R).trace| :=
  Matrix.isHyperbolic_iff_two_lt_abs_trace M.det_coe

private lemma discr_eq_zero_iff_abs_trace_eq_two (M : SpecialLinearGroup (Fin 2) R) :
    (M : Matrix (Fin 2) (Fin 2) R).discr = 0 ↔ |(M : Matrix (Fin 2) (Fin 2) R).trace| = 2 := by
  rw [discr_fin_two, M.det_coe, mul_one, sub_eq_zero, show (4 : R) = 2 ^ 2 by norm_num,
    ← sq_abs ((M : Matrix (Fin 2) (Fin 2) R).trace)]
  exact sq_eq_sq₀ (abs_nonneg _) zero_le_two

/-- Decomposition of the boundary locus $|\mathrm{tr}\,M| = 2$ in $\mathrm{SL}(2, R)$ into
parabolic matrices and the two central scalar matrices $\pm I_2$. -/
theorem abs_trace_eq_two_iff_isParabolic_or_eq_one_or_eq_neg_one
    (M : SpecialLinearGroup (Fin 2) R) :
    |(M : Matrix (Fin 2) (Fin 2) R).trace| = 2 ↔ M.IsParabolic ∨ M = 1 ∨ M = -1 := by
  rw [← discr_eq_zero_iff_abs_trace_eq_two]
  constructor
  · intro hdiscr
    by_cases hsc : (M : Matrix (Fin 2) (Fin 2) R) ∈ Set.range (scalar (Fin 2))
    · obtain ⟨r, hr⟩ := hsc
      have hdet := M.det_coe
      rw [← hr, scalar_apply, det_diagonal, Fin.prod_univ_two] at hdet
      rcases mul_self_eq_one_iff.mp hdet with rfl | rfl
      · exact Or.inr (Or.inl (Subtype.ext (by rw [← hr, map_one, coe_one])))
      · exact Or.inr (Or.inr (Subtype.ext (by rw [← hr, map_neg, map_one, coe_neg, coe_one])))
    · exact Or.inl ⟨hsc, hdiscr⟩
  · rintro (hpar | rfl | rfl)
    · exact hpar.2
    · rw [discr_fin_two, coe_one, trace_one, det_one]; norm_num
    · rw [discr_fin_two, (-1 : SpecialLinearGroup (Fin 2) R).det_coe, coe_neg, coe_one, trace_neg,
        trace_one]
      norm_num

/-- Trace characterization of parabolic elements in $\mathrm{SL}(2, R)$: $M$ is parabolic if and
only if $|\mathrm{tr}\,M| = 2$ and $M \notin \{I_2, -I_2\}$. -/
theorem isParabolic_iff_abs_trace_eq_two_and_ne (M : SpecialLinearGroup (Fin 2) R) :
    M.IsParabolic ↔ |(M : Matrix (Fin 2) (Fin 2) R).trace| = 2 ∧ M ≠ 1 ∧ M ≠ -1 := by
  constructor
  · intro h
    exact ⟨(abs_trace_eq_two_iff_isParabolic_or_eq_one_or_eq_neg_one M).mpr (Or.inl h),
      h.ne_one, h.ne_neg_one⟩
  · rintro ⟨htr, h1, hn1⟩
    rcases (abs_trace_eq_two_iff_isParabolic_or_eq_one_or_eq_neg_one M).mp htr with
      hpar | rfl | rfl
    · exact hpar
    · exact absurd rfl h1
    · exact absurd rfl hn1

/-- Exhaustive five-way classification of elements of $\mathrm{SL}(2, R)$ over any strict linearly
ordered commutative ring: every matrix is elliptic, parabolic, $I_2$, $-I_2$, or hyperbolic. -/
theorem isElliptic_or_isParabolic_or_eq_one_or_eq_neg_one_or_isHyperbolic
    (M : SpecialLinearGroup (Fin 2) R) :
    M.IsElliptic ∨ M.IsParabolic ∨ M = 1 ∨ M = -1 ∨ M.IsHyperbolic := by
  rcases lt_trichotomy |(M : Matrix (Fin 2) (Fin 2) R).trace| 2 with hlt | heq | hgt
  · exact Or.inl ((isElliptic_iff M).mpr hlt)
  · rcases (abs_trace_eq_two_iff_isParabolic_or_eq_one_or_eq_neg_one M).mp heq with
      hpar | h1 | hn1
    · exact Or.inr (Or.inl hpar)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hn1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((isHyperbolic_iff M).mpr hgt))))

/-- An elliptic element of $\mathrm{SL}(2, R)$ is not parabolic. -/
theorem IsElliptic.not_isParabolic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsElliptic) :
    ¬M.IsParabolic := fun hp ↦ (ne_of_lt ((isElliptic_iff M).mp h))
  ((isParabolic_iff_abs_trace_eq_two_and_ne M).mp hp).1

/-- An elliptic element of $\mathrm{SL}(2, R)$ is not hyperbolic. -/
theorem IsElliptic.not_isHyperbolic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsElliptic) :
    ¬M.IsHyperbolic := fun hh ↦ not_lt_of_gt ((isElliptic_iff M).mp h) ((isHyperbolic_iff M).mp hh)

/-- A parabolic element of $\mathrm{SL}(2, R)$ is not elliptic. -/
theorem IsParabolic.not_isElliptic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsParabolic) :
    ¬M.IsElliptic := fun he ↦ he.not_isParabolic h

/-- A parabolic element of $\mathrm{SL}(2, R)$ is not hyperbolic. -/
theorem IsParabolic.not_isHyperbolic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsParabolic) :
    ¬M.IsHyperbolic := fun hh ↦ (ne_of_gt ((isHyperbolic_iff M).mp hh))
  ((isParabolic_iff_abs_trace_eq_two_and_ne M).mp h).1

/-- A hyperbolic element of $\mathrm{SL}(2, R)$ is not elliptic. -/
theorem IsHyperbolic.not_isElliptic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsHyperbolic) :
    ¬M.IsElliptic := fun he ↦ he.not_isHyperbolic h

/-- A hyperbolic element of $\mathrm{SL}(2, R)$ is not parabolic. -/
theorem IsHyperbolic.not_isParabolic {M : SpecialLinearGroup (Fin 2) R} (h : M.IsHyperbolic) :
    ¬M.IsParabolic := fun hp ↦ hp.not_isHyperbolic h

end StrictOrdered

/-! ### 2. Real-Eigenvalue Characterization and Diagonalizability in $\mathrm{SL}(2, \mathbb{R})$ -/

/-- Real-eigenvalue characterization of hyperbolicity: $M \in \mathrm{SL}(2, \mathbb{R})$ is
hyperbolic if and only if $\det(M - \mu I_2) = 0$ for some $\mu \in \mathbb{R}$ with
$1 < |\mu|$. -/
theorem isHyperbolic_iff_exists_real_root (M : SpecialLinearGroup (Fin 2) ℝ) :
    M.IsHyperbolic ↔
      ∃ μ : ℝ, 1 < |μ| ∧ ((M : Matrix (Fin 2) (Fin 2) ℝ) - μ • 1).det = 0 := by
  rw [isHyperbolic_iff]
  set tr : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ).trace
  constructor
  · intro htr
    have hsq : 4 < tr ^ 2 := by
      have h2 : (2 : ℝ) ^ 2 < |tr| ^ 2 := sq_lt_sq.mpr (by simpa using htr)
      nlinarith [sq_abs tr]
    set s : ℝ := Real.sqrt (tr ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = tr ^ 2 - 4 := Real.sq_sqrt (by linarith)
    by_cases hsign : 0 ≤ tr
    · have htr2 : 2 < tr := by rwa [abs_of_nonneg hsign] at htr
      refine ⟨(tr + s) / 2, ?_, ?_⟩
      · exact (by linarith : 1 < (tr + s) / 2).trans_le (le_abs_self _)
      · rw [det_sub_smul_one_fin_two]
        change ((tr + s) / 2) ^ 2 - tr * ((tr + s) / 2) + 1 = 0
        linear_combination hs_sq / 4
    · push Not at hsign
      have htr2 : tr < -2 := by have := abs_of_neg hsign; linarith
      refine ⟨(tr - s) / 2, ?_, ?_⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [det_sub_smul_one_fin_two]
        change ((tr - s) / 2) ^ 2 - tr * ((tr - s) / 2) + 1 = 0
        linear_combination hs_sq / 4
  · rintro ⟨μ, hμ, hroot⟩
    rw [det_sub_smul_one_fin_two] at hroot
    have hprod : tr * μ = μ ^ 2 + 1 := by linarith
    have habs : |tr| * |μ| = |μ| ^ 2 + 1 := by
      calc |tr| * |μ| = |tr * μ| := (abs_mul tr μ).symm
        _ = |μ ^ 2 + 1| := by rw [hprod]
        _ = μ ^ 2 + 1 := abs_of_pos (by positivity)
        _ = |μ| ^ 2 + 1 := by rw [sq_abs]
    have hgap : 0 < (|μ| - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith

private noncomputable def gl2OfDetNeZero (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) :
    GeneralLinearGroup (Fin 2) ℝ :=
  ⟨P, P.det⁻¹ • adjugate P,
    by rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hP, one_smul],
    by rw [smul_mul_assoc, adjugate_mul, smul_smul, inv_mul_cancel₀ hP, one_smul]⟩

private lemma conj_gl2OfDetNeZero_eq {P M D : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0)
    (hcomm : M * P = P * D) :
    ((gl2OfDetNeZero P hP)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * M *
        (gl2OfDetNeZero P hP : Matrix (Fin 2) (Fin 2) ℝ) = D := by
  let g := gl2OfDetNeZero P hP
  change (g : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * M * (g : Matrix (Fin 2) (Fin 2) ℝ) = D
  have hcomm' : M * (g : Matrix (Fin 2) (Fin 2) ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) * D := hcomm
  rw [Matrix.mul_assoc, hcomm', ← Matrix.mul_assoc, ← Matrix.coe_units_inv, g.inv_mul,
    Matrix.one_mul]

/-- Every hyperbolic $M \in \mathrm{SL}(2, \mathbb{R})$ is conjugate in $\mathrm{GL}(2, \mathbb{R})$
to $\mathrm{diag}(\alpha, \alpha^{-1})$ for a real eigenvalue $\alpha \in \mathbb{R}$ satisfying
$1 < |\alpha|$ (so $\alpha \ne 0$ and $\alpha \ne \pm 1$). -/
theorem IsHyperbolic.exists_gl2_conj_diagonal {M : SpecialLinearGroup (Fin 2) ℝ}
    (hM : M.IsHyperbolic) :
    ∃ (α : ℝ) (P : GeneralLinearGroup (Fin 2) ℝ),
      1 < |α| ∧
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) *
            (P : Matrix (Fin 2) (Fin 2) ℝ) =
          diagonal ![α, α⁻¹] := by
  obtain ⟨α, hα, hroot⟩ := (isHyperbolic_iff_exists_real_root M).mp hM
  have hα0 : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα; linarith
  have hα_sq_ne : α ^ 2 ≠ 1 := by
    intro hsq
    have h1 : |α| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
    nlinarith [abs_nonneg α]
  have hα_sub_inv : α - α⁻¹ ≠ 0 := by
    intro hsub; apply hα_sq_ne
    have h1 : α * (α - α⁻¹) = 0 := by rw [hsub, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hα0] at h1; linarith
  rw [det_sub_smul_one_fin_two, trace_fin_two] at hroot
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← det_fin_two]; exact M.det_coe
  have hroot_inv : (α⁻¹) ^ 2 - (M 0 0 + M 1 1) * α⁻¹ + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hα0)
    calc α ^ 2 * ((α⁻¹) ^ 2 - (M 0 0 + M 1 1) * α⁻¹ + 1)
        = (α * α⁻¹) ^ 2 - (M 0 0 + M 1 1) * α * (α * α⁻¹) + α ^ 2 := by ring
      _ = α ^ 2 - (M 0 0 + M 1 1) * α + 1 := by rw [mul_inv_cancel₀ hα0]; ring
      _ = α ^ 2 * 0 := by rw [hroot, mul_zero]
  by_cases hb : M 0 1 ≠ 0
  · let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M 0 1, M 0 1], ![α - M 0 0, α⁻¹ - M 0 0]]
    have hP₀ : P₀.det ≠ 0 := by
      rw [det_fin_two_of]
      have heq : M 0 1 * (α⁻¹ - M 0 0) - M 0 1 * (α - M 0 0) = -(M 0 1 * (α - α⁻¹)) := by ring
      rw [heq, neg_ne_zero]; exact mul_ne_zero hb hα_sub_inv
    refine ⟨α, gl2OfDetNeZero P₀ hP₀, hα, conj_gl2OfDetNeZero_eq hP₀ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination -hdet - hroot
    · linear_combination -hdet - hroot_inv
  · push Not at hb
    have had : M 0 0 * M 1 1 = 1 := by linear_combination hdet + hb * M 1 0
    have hfac : (α - M 0 0) * (α - M 1 1) = 0 := by linear_combination hroot + had
    rcases mul_eq_zero.mp hfac with ha | hd
    · have ha_eq : M 0 0 = α := by linarith
      have hd_eq : M 1 1 = α⁻¹ := eq_inv_of_mul_eq_one_right (ha_eq ▸ had)
      let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![α - α⁻¹, 0], ![M 1 0, 1]]
      have hP₁ : P₁.det ≠ 0 := by rw [det_fin_two_of]; simpa using hα_sub_inv
      refine ⟨α, gl2OfDetNeZero P₁ hP₁, hα, conj_gl2OfDetNeZero_eq hP₁ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P₁, Matrix.mul_apply, Fin.sum_univ_two, ha_eq, hb, hd_eq] <;> ring
    · have hd_eq : M 1 1 = α := by linarith
      have ha_eq : M 0 0 = α⁻¹ := eq_inv_of_mul_eq_one_left (hd_eq ▸ had)
      let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, α⁻¹ - α], ![1, M 1 0]]
      have hP₂ : P₂.det ≠ 0 := by rw [det_fin_two_of]; simpa [sub_eq_zero] using hα_sub_inv
      refine ⟨α, gl2OfDetNeZero P₂ hP₂, hα, conj_gl2OfDetNeZero_eq hP₂ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P₂, Matrix.mul_apply, Fin.sum_univ_two, ha_eq, hb, hd_eq] <;> ring

end SpecialLinearGroup

/-! ### 3. Symplectic Transfer Matrices, Ordered Products, and Reversal Symmetry -/

section Ring

variable {R : Type*} [Ring R]

/-- The one-step symplectic transfer matrix
$T(t) = \begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix}$. -/
def symplecticTransfer (t : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![1, t]]

lemma symplecticTransfer_def (t : R) :
    symplecticTransfer t = Matrix.of ![![0, -1], ![1, t]] := by rfl

@[simp, grind =] lemma symplecticTransfer_apply_zero_zero (t : R) :
    symplecticTransfer t 0 0 = 0 := by rfl

@[simp, grind =] lemma symplecticTransfer_apply_zero_one (t : R) :
    symplecticTransfer t 0 1 = -1 := by rfl

@[simp, grind =] lemma symplecticTransfer_apply_one_zero (t : R) :
    symplecticTransfer t 1 0 = 1 := by rfl

@[simp, grind =] lemma symplecticTransfer_apply_one_one (t : R) :
    symplecticTransfer t 1 1 = t := by rfl

/-- The trace of `symplecticTransfer t` is `t`. -/
@[simp, grind =] theorem trace_symplecticTransfer (t : R) : (symplecticTransfer t).trace = t := by
  simp [trace_fin_two]

/-- The signed symplectic transfer matrix
$T_-(t) = \begin{pmatrix} 0 & 1 \\ -1 & t \end{pmatrix}$. -/
def symplecticTransferNeg (t : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![-1, t]]

lemma symplecticTransferNeg_def (t : R) :
    symplecticTransferNeg t = Matrix.of ![![0, 1], ![-1, t]] := by rfl

@[simp, grind =] lemma symplecticTransferNeg_apply_zero_zero (t : R) :
    symplecticTransferNeg t 0 0 = 0 := by rfl

@[simp, grind =] lemma symplecticTransferNeg_apply_zero_one (t : R) :
    symplecticTransferNeg t 0 1 = 1 := by rfl

@[simp, grind =] lemma symplecticTransferNeg_apply_one_zero (t : R) :
    symplecticTransferNeg t 1 0 = -1 := by rfl

@[simp, grind =] lemma symplecticTransferNeg_apply_one_one (t : R) :
    symplecticTransferNeg t 1 1 = t := by rfl

/-- The trace of `symplecticTransferNeg t` is `t`. -/
@[simp, grind =] theorem trace_symplecticTransferNeg (t : R) :
    (symplecticTransferNeg t).trace = t := by simp [trace_fin_two]

/-- Sign relation $T_-(t) = -T(-t)$ between `symplecticTransferNeg` and `symplecticTransfer`. -/
theorem symplecticTransferNeg_eq_neg_symplecticTransfer_neg (t : R) :
    symplecticTransferNeg t = -symplecticTransfer (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Ordered $n$-step product $\prod_{i=0}^{n-1} T(t_i)$ of symplectic transfer matrices. -/
def symplecticTransferProd {n : ℕ} (t : Fin n → R) : Matrix (Fin 2) (Fin 2) R :=
  (List.ofFn (fun i ↦ symplecticTransfer (t i))).prod

lemma symplecticTransferProd_def {n : ℕ} (t : Fin n → R) :
    symplecticTransferProd t = (List.ofFn (fun i ↦ symplecticTransfer (t i))).prod := by rfl

/-- Ordered $n$-step product $\prod_{i=0}^{n-1} T_-(t_i)$ of signed symplectic transfer matrices. -/
def symplecticTransferNegProd {n : ℕ} (t : Fin n → R) : Matrix (Fin 2) (Fin 2) R :=
  (List.ofFn (fun i ↦ symplecticTransferNeg (t i))).prod

lemma symplecticTransferNegProd_def {n : ℕ} (t : Fin n → R) :
    symplecticTransferNegProd t = (List.ofFn (fun i ↦ symplecticTransferNeg (t i))).prod := by rfl

/-- The empty symplectic transfer product ($n = 0$) is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem symplecticTransferProd_zero (t : Fin 0 → R) :
    symplecticTransferProd t = 1 := by simp [symplecticTransferProd]

/-- A single-factor symplectic transfer product ($n = 1$) equals `symplecticTransfer (t 0)`. -/
@[simp, grind =] theorem symplecticTransferProd_one (t : Fin 1 → R) :
    symplecticTransferProd t = symplecticTransfer (t 0) := by simp [symplecticTransferProd]

/-- Head factorization $\Pi_0^n = T(t_0) \cdot \Pi_1^n$ of `symplecticTransferProd`. -/
theorem symplecticTransferProd_cons {n : ℕ} (t : Fin (n + 1) → R) :
    symplecticTransferProd t =
      symplecticTransfer (t 0) * symplecticTransferProd (fun i : Fin n ↦ t i.succ) := by
  simp [symplecticTransferProd, List.ofFn_succ]

/-- Tail factorization $\Pi_0^n = \Pi_0^{n-1} \cdot T(t_n)$ of `symplecticTransferProd`. -/
theorem symplecticTransferProd_snoc {n : ℕ} (t : Fin (n + 1) → R) :
    symplecticTransferProd t =
      symplecticTransferProd (fun i : Fin n ↦ t i.castSucc) *
        symplecticTransfer (t (Fin.last n)) := by
  rw [symplecticTransferProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, ← symplecticTransferProd_def]

/-- Constant-parameter symplectic transfer product equals the $n$-th matrix power $T(c)^n$. -/
@[simp] theorem symplecticTransferProd_const (n : ℕ) (c : R) :
    symplecticTransferProd (fun _ : Fin n ↦ c) = symplecticTransfer c ^ n := by
  simp [symplecticTransferProd]

private lemma mul_neg_one_pow_smul (A B : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    A * ((-1 : R) ^ n • B) = (-1 : R) ^ n • (A * B) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_neg_one, neg_smul, neg_smul, Matrix.mul_neg, ih]

/-- Signed product relation $\prod_{i=0}^{n-1} T_-(t_i) = (-1)^n \prod_{i=0}^{n-1} T(-t_i)$. -/
theorem symplecticTransferNegProd_eq {n : ℕ} (t : Fin n → R) :
    symplecticTransferNegProd t = (-1 : R) ^ n • symplecticTransferProd (fun i ↦ -t i) := by
  induction n with
  | zero => simp [symplecticTransferNegProd]
  | succ k ih =>
    rw [symplecticTransferNegProd_def, List.ofFn_succ, List.prod_cons,
      ← symplecticTransferNegProd_def, ih, symplecticTransferProd_cons,
      symplecticTransferNeg_eq_neg_symplecticTransfer_neg, Matrix.neg_mul,
      mul_neg_one_pow_smul, pow_succ, mul_neg_one, neg_smul]

/-- The $2 \times 2$ diagonal parity involution $J = \mathrm{diag}(1, -1)$. -/
def parityDiag : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, -1]]

lemma parityDiag_def : (parityDiag : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![0, -1]] :=
  by rfl

@[simp, grind =] lemma parityDiag_apply_zero_zero :
    (parityDiag : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by rfl

@[simp, grind =] lemma parityDiag_apply_zero_one :
    (parityDiag : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rfl

@[simp, grind =] lemma parityDiag_apply_one_zero :
    (parityDiag : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl

@[simp, grind =] lemma parityDiag_apply_one_one :
    (parityDiag : Matrix (Fin 2) (Fin 2) R) 1 1 = -1 := by rfl

/-- Involutive property $J^2 = I_2$ of `parityDiag`. -/
@[simp, grind =] theorem parityDiag_mul_parityDiag :
    (parityDiag : Matrix (Fin 2) (Fin 2) R) * parityDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Parity-transpose symmetry $J T(t)^{\mathsf{T}} J = T(t)$ of `symplecticTransfer`. -/
theorem parityDiag_mul_transpose_symplecticTransfer (t : R) :
    parityDiag * (symplecticTransfer t).transpose * parityDiag = symplecticTransfer t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Ring

section CommRingTransfer

variable {R : Type*} [CommRing R]

/-- Every symplectic transfer matrix $T(t)$ has determinant $1$. -/
@[simp, grind =] theorem det_symplecticTransfer (t : R) : (symplecticTransfer t).det = 1 := by
  simp [symplecticTransfer, det_fin_two_of]

/-- Every signed symplectic transfer matrix $T_-(t)$ has determinant $1$. -/
@[simp, grind =] theorem det_symplecticTransferNeg (t : R) : (symplecticTransferNeg t).det = 1 := by
  simp [symplecticTransferNeg, det_fin_two_of]

/-- Every $n$-step symplectic transfer product has determinant $1$. -/
@[simp, grind =] theorem det_symplecticTransferProd {n : ℕ} (t : Fin n → R) :
    (symplecticTransferProd t).det = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [symplecticTransferProd_cons, det_mul, det_symplecticTransfer, one_mul, ih]

/-- Every $n$-step signed symplectic transfer product has determinant $1$. -/
@[simp, grind =] theorem det_symplecticTransferNegProd {n : ℕ} (t : Fin n → R) :
    (symplecticTransferNegProd t).det = 1 := by
  rw [symplecticTransferNegProd_eq, det_smul, Fintype.card_fin, det_symplecticTransferProd,
    mul_one, ← pow_mul, mul_comm, pow_mul]
  simp

/-- Bundled symplectic transfer matrix $T(t) \in \mathrm{SL}(2, R)$. -/
def symplecticTransferSL (t : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨symplecticTransfer t, det_symplecticTransfer t⟩

lemma symplecticTransferSL_def (t : R) :
    symplecticTransferSL t = ⟨symplecticTransfer t, det_symplecticTransfer t⟩ := by rfl

@[simp, grind =] lemma coe_symplecticTransferSL (t : R) :
    ((symplecticTransferSL t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      symplecticTransfer t := by rfl

/-- Injectivity of `symplecticTransferSL`: $T(s) = T(t)$ in $\mathrm{SL}(2, R)$ iff $s = t$. -/
@[simp, grind =] theorem symplecticTransferSL_inj {s t : R} :
    symplecticTransferSL s = symplecticTransferSL t ↔ s = t := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h11 : (symplecticTransferSL s : Matrix (Fin 2) (Fin 2) R) 1 1 =
      (symplecticTransferSL t : Matrix (Fin 2) (Fin 2) R) 1 1 := by rw [heq]
  simpa only [coe_symplecticTransferSL, symplecticTransfer_apply_one_one] using h11

/-- Bundled signed symplectic transfer matrix $T_-(t) \in \mathrm{SL}(2, R)$. -/
def symplecticTransferNegSL (t : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨symplecticTransferNeg t, det_symplecticTransferNeg t⟩

lemma symplecticTransferNegSL_def (t : R) :
    symplecticTransferNegSL t = ⟨symplecticTransferNeg t, det_symplecticTransferNeg t⟩ := by rfl

@[simp, grind =] lemma coe_symplecticTransferNegSL (t : R) :
    ((symplecticTransferNegSL t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      symplecticTransferNeg t := by rfl

/-- Coercion of an ordered list product of `symplecticTransferSL` elements equals
`symplecticTransferProd`. -/
@[simp] theorem coe_prod_ofFn_symplecticTransferSL {n : ℕ} (t : Fin n → R) :
    (((List.ofFn (fun i ↦ symplecticTransferSL (t i))).prod : SpecialLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) =
      symplecticTransferProd t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, SpecialLinearGroup.coe_mul, coe_symplecticTransferSL,
      symplecticTransferProd_cons, ih]

private lemma parityDiag_conj_transpose_list_prod (l : List R) :
    parityDiag * ((l.map symplecticTransfer).prod).transpose * parityDiag =
      (l.reverse.map symplecticTransfer).prod := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, transpose_mul, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    calc parityDiag * (((xs.map symplecticTransfer).prod)ᵀ * (symplecticTransfer a)ᵀ) * parityDiag
        = parityDiag * ((xs.map symplecticTransfer).prod)ᵀ * (parityDiag * parityDiag) *
            (symplecticTransfer a)ᵀ * parityDiag := by
          rw [parityDiag_mul_parityDiag, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (parityDiag * ((xs.map symplecticTransfer).prod)ᵀ * parityDiag) *
            (parityDiag * (symplecticTransfer a)ᵀ * parityDiag) := by
          simp only [Matrix.mul_assoc]
      _ = (xs.reverse.map symplecticTransfer).prod * symplecticTransfer a := by
          rw [ih, parityDiag_mul_transpose_symplecticTransfer]

/-- Reversing a list of parameters preserves the trace of the corresponding symplectic transfer
matrix product. -/
theorem trace_list_reverse_symplecticTransfer (l : List R) :
    ((l.reverse.map symplecticTransfer).prod).trace = ((l.map symplecticTransfer).prod).trace := by
  rw [← parityDiag_conj_transpose_list_prod, Matrix.trace_mul_cycle, parityDiag_mul_parityDiag,
    Matrix.one_mul, trace_transpose]

private lemma ofFn_rev_eq_reverse {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i : Fin n ↦ f i.rev) = (List.ofFn f).reverse := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Fin.rev_zero, List.ofFn_succ', List.concat_eq_append,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    simpa [Fin.rev_succ] using ih (fun i : Fin k ↦ f i.castSucc)

private lemma ofFn_symplecticTransfer {S : Type*} [Ring S] {n : ℕ} (u : Fin n → S) :
    List.ofFn (fun i ↦ symplecticTransfer (u i)) = (List.ofFn u).map symplecticTransfer :=
  (List.map_ofFn (f := u) (g := symplecticTransfer)).symm

/-- Reversing the parameter tuple via `Fin.rev` preserves the trace of `symplecticTransferProd`. -/
theorem trace_symplecticTransferProd_rev {n : ℕ} (t : Fin n → R) :
    (symplecticTransferProd (fun i ↦ t i.rev)).trace = (symplecticTransferProd t).trace := by
  rw [symplecticTransferProd_def, symplecticTransferProd_def, ofFn_symplecticTransfer,
    ofFn_symplecticTransfer, ofFn_rev_eq_reverse, trace_list_reverse_symplecticTransfer]

end CommRingTransfer

section StrictOrderedTransfer

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `symplecticTransferSL t` is elliptic if and only if $|t| < 2$. -/
theorem isElliptic_symplecticTransferSL_iff (t : R) :
    (symplecticTransferSL t).IsElliptic ↔ |t| < 2 := by
  rw [SpecialLinearGroup.isElliptic_iff, coe_symplecticTransferSL, trace_symplecticTransfer]

/-- `symplecticTransferSL t` is parabolic if and only if $|t| = 2$ (because its $(1, 0)$ entry is
$1 \ne 0$, excluding $\pm I_2$). -/
theorem isParabolic_symplecticTransferSL_iff (t : R) :
    (symplecticTransferSL t).IsParabolic ↔ |t| = 2 := by
  rw [SpecialLinearGroup.isParabolic_iff_abs_trace_eq_two_and_ne, coe_symplecticTransferSL,
    trace_symplecticTransfer]
  refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_, ?_⟩⟩
  · intro h1
    have h10 : (symplecticTransferSL t : Matrix (Fin 2) (Fin 2) R) 1 0 =
        ((1 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by rw [h1]
    simp at h10
  · intro hn1
    have h10 : (symplecticTransferSL t : Matrix (Fin 2) (Fin 2) R) 1 0 =
        ((-1 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by rw [hn1]
    simp at h10

/-- `symplecticTransferSL t` is hyperbolic if and only if $2 < |t|$. -/
theorem isHyperbolic_symplecticTransferSL_iff (t : R) :
    (symplecticTransferSL t).IsHyperbolic ↔ 2 < |t| := by
  rw [SpecialLinearGroup.isHyperbolic_iff, coe_symplecticTransferSL, trace_symplecticTransfer]

end StrictOrderedTransfer

end Matrix
