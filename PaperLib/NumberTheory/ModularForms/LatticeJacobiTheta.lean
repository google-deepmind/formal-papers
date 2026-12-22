module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.ModularForms.SlashActions

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.RealModel
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Multivariable Lattice Jacobi Theta Functions and Raising Operators

This module develops multivariable Jacobi theta functions associated to positive-definite
symmetric even integer Gram matrices, the Böcherer–Kohnen Jacobi slash action, and the
Bringmann–Raum–Richter weight-raising operator.

## Main declarations

- `ModularForm.IsEvenPosDefGram`, `ModularForm.gramBilin`, `ModularForm.gramQuad`,
  `ModularForm.gramMulVec`: even positive-definite integer Gram matrices and their complexified
  bilinear, quadratic, and matrix-vector operations.
- `ModularForm.latticeJacobiThetaTerm`, `ModularForm.latticeJacobiTheta`,
  `ModularForm.latticeJacobiThetaPartial`: multivariable lattice Jacobi theta series and its
  coordinate partial derivative series.
- `ModularForm.jacobiSlash`, `ModularForm.jacobiRaisingOp`,
  `ModularForm.im_div_denom_div_im_smul`: Böcherer–Kohnen Jacobi slash operator,
  Bringmann–Raum–Richter weight-raising operator, and non-holomorphic imaginary-part cocycle
  identity.

## References

* Claudia Alfes-Neumann, Jens Funke, Michael Mertens, Eugenia Rosu, *On Jacobi--Weierstrass mock
  modular forms*, arXiv:2303.01445 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter Function Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Even Positive-Definite Integer Gram Matrices and Complex Bilinear Forms -/

/-- A square integer matrix `G` of size `g` is an even positive-definite Gram matrix if it is
symmetric, positive-definite over `ℝ`, and has even diagonal entries. -/
def IsEvenPosDefGram {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, Even (G i i)

theorem isEvenPosDefGram_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) :
    IsEvenPosDefGram G = (G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, Even (G i i)) :=
  (rfl)

@[simp, grind =]
theorem isEvenPosDefGram_iff {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} :
    IsEvenPosDefGram G ↔ G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, Even (G i i) :=
  Iff.rfl

theorem IsEvenPosDefGram.isSymm {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : IsEvenPosDefGram G) : G.IsSymm := hG.1

theorem IsEvenPosDefGram.posDef {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : IsEvenPosDefGram G) : (G.map (Int.cast : ℤ → ℝ)).PosDef := hG.2.1

theorem IsEvenPosDefGram.even_diag {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : IsEvenPosDefGram G) (i : Fin g) : Even (G i i) := hG.2.2 i

/-- The `1 × 1` matrix `[2]` is an even positive-definite Gram matrix. -/
theorem isEvenPosDefGram_fin_one_two :
    IsEvenPosDefGram (Matrix.of ![![(2 : ℤ)]]) :=
  ⟨by ext i j; fin_cases i; fin_cases j; rfl,
   by rw [Matrix.posDef_fin_one_iff]; simp,
   fun i ↦ by fin_cases i; exact even_two⟩

/-- Twice the `2 × 2` identity matrix is an even positive-definite Gram matrix. -/
theorem isEvenPosDefGram_two_smul_one_fin_two :
    IsEvenPosDefGram ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine ⟨isSymm_one.smul 2, ?_, fun i ↦ by simp⟩
  rw [show (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) by
    ext i j; rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> [subst hij; skip] <;>
      simp [Matrix.one_apply_ne, Matrix.diagonal_apply_ne, *]]
  exact Matrix.PosDef.diagonal fun _ ↦ two_pos

/-- Positive witness: there exists an even positive-definite `2 × 2` integer Gram matrix. -/
theorem exists_isEvenPosDefGram_fin_two :
    ∃ G : Matrix (Fin 2) (Fin 2) ℤ, IsEvenPosDefGram G :=
  ⟨(2 : ℤ) • 1, isEvenPosDefGram_two_smul_one_fin_two⟩

/-- Negative witness: the `1 × 1` matrix `[1]` is symmetric and positive-definite, but not even. -/
theorem not_isEvenPosDefGram_fin_one_one :
    ¬ IsEvenPosDefGram (Matrix.of ![![(1 : ℤ)]]) :=
  fun h ↦ by have hev := h.even_diag 0; simp at hev

/-- Negative witness: the `1 × 1` matrix `[-2]` is symmetric and even, but not positive-definite. -/
theorem not_isEvenPosDefGram_fin_one_neg_two :
    ¬ IsEvenPosDefGram (Matrix.of ![![(-2 : ℤ)]]) :=
  fun h ↦ by have hpd := h.posDef; rw [Matrix.posDef_fin_one_iff] at hpd; norm_num at hpd

/-- Negative witness on `2 × 2` matrices: there exists a `2 × 2` integer matrix that is not an
even positive-definite Gram matrix. -/
theorem exists_not_isEvenPosDefGram_fin_two :
    ∃ G : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsEvenPosDefGram G :=
  ⟨1, fun h ↦ by have hev := h.even_diag 0; simp at hev⟩

/-- The complexified bilinear form `v^t G w = ∑ i, ∑ j, v i * G i j * w j` associated to an
integer matrix `G`. -/
def gramBilin {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) : ℂ :=
  ∑ i, ∑ j, v i * (G i j : ℂ) * w j

theorem gramBilin_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) :
    gramBilin G v w = ∑ i, ∑ j, v i * (G i j : ℂ) * w j := (rfl)

/-- The complexified half-norm quadratic form `(v^t G v) / 2` associated to `G`. -/
def gramQuad {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) : ℂ :=
  gramBilin G v v / 2

theorem gramQuad_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    gramQuad G v = gramBilin G v v / 2 := (rfl)

/-- The complexified matrix-vector product `(G.map Int.cast).mulVec v` associated to `G`. -/
def gramMulVec {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) : Fin g → ℂ :=
  (G.map (Int.cast : ℤ → ℂ)).mulVec v

theorem gramMulVec_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    gramMulVec G v = (G.map (Int.cast : ℤ → ℂ)).mulVec v := (rfl)

@[simp, grind =]
theorem gramMulVec_apply {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) (i : Fin g) :
    gramMulVec G v i = ∑ j, (G i j : ℂ) * v j := by
  simp [gramMulVec, mulVec, dotProduct]

@[simp]
theorem gramMulVec_zero {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) : gramMulVec G 0 = 0 := by
  ext i; simp

@[simp]
theorem gramMulVec_add {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) :
    gramMulVec G (v + w) = gramMulVec G v + gramMulVec G w := by simp [gramMulVec, mulVec_add]

@[simp]
theorem gramMulVec_sub {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) :
    gramMulVec G (v - w) = gramMulVec G v - gramMulVec G w := by simp [gramMulVec, mulVec_sub]

@[simp]
theorem gramMulVec_neg {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    gramMulVec G (-v) = -gramMulVec G v := by simp [gramMulVec, mulVec_neg]

@[simp]
theorem gramMulVec_smul {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (c : ℂ) (v : Fin g → ℂ) :
    gramMulVec G (c • v) = c • gramMulVec G v := by simp [gramMulVec, mulVec_smul]

/-- Applying `gramMulVec G` to the scaled standard basis vector `Pi.single j c` extracts column `j`
scaled by `c`. -/
theorem gramMulVec_single {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) (c : ℂ) (i : Fin g) :
    gramMulVec G (Pi.single j c) i = (G i j : ℂ) * c := by
  rw [gramMulVec_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem gramBilin_eq_dotProduct_gramMulVec {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ)
    (v w : Fin g → ℂ) :
    gramBilin G v w = v ⬝ᵥ gramMulVec G w := by
  simp [gramBilin, dotProduct, Finset.mul_sum, mul_assoc]

@[simp]
theorem gramBilin_zero_left {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℂ) :
    gramBilin G 0 w = 0 := by simp [gramBilin]

@[simp]
theorem gramBilin_zero_right {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    gramBilin G v 0 = 0 := by simp [gramBilin]

@[simp]
theorem gramBilin_add_left {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (u v w : Fin g → ℂ) :
    gramBilin G (u + v) w = gramBilin G u w + gramBilin G v w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, add_dotProduct]

@[simp]
theorem gramBilin_add_right {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (u v w : Fin g → ℂ) :
    gramBilin G u (v + w) = gramBilin G u v + gramBilin G u w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, dotProduct_add]

@[simp]
theorem gramBilin_sub_left {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (u v w : Fin g → ℂ) :
    gramBilin G (u - v) w = gramBilin G u w - gramBilin G v w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, sub_dotProduct]

@[simp]
theorem gramBilin_sub_right {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (u v w : Fin g → ℂ) :
    gramBilin G u (v - w) = gramBilin G u v - gramBilin G u w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, dotProduct_sub]

@[simp]
theorem gramBilin_neg_left {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) :
    gramBilin G (-v) w = -gramBilin G v w := by simp [gramBilin_eq_dotProduct_gramMulVec]

@[simp]
theorem gramBilin_neg_right {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℂ) :
    gramBilin G v (-w) = -gramBilin G v w := by simp [gramBilin_eq_dotProduct_gramMulVec]

@[simp]
theorem gramBilin_smul_left {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (c : ℂ) (v w : Fin g → ℂ) :
    gramBilin G (c • v) w = c * gramBilin G v w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, smul_dotProduct]

@[simp]
theorem gramBilin_smul_right {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (c : ℂ) (v w : Fin g → ℂ) :
    gramBilin G v (c • w) = c * gramBilin G v w := by
  simp [gramBilin_eq_dotProduct_gramMulVec, dotProduct_smul]

/-- Symmetry of `gramBilin` for symmetric `G`. -/
theorem gramBilin_comm {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (v w : Fin g → ℂ) :
    gramBilin G v w = gramBilin G w v := by
  rw [gramBilin, gramBilin, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hG.apply j i]; ring

@[simp]
theorem two_mul_gramQuad {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    2 * gramQuad G v = gramBilin G v v := by rw [gramQuad]; ring

@[simp]
theorem gramQuad_zero {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) : gramQuad G 0 = 0 := by
  simp [gramQuad]

@[simp]
theorem gramQuad_neg {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℂ) :
    gramQuad G (-v) = gramQuad G v := by simp [gramQuad]

@[simp]
theorem gramQuad_smul {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (c : ℂ) (v : Fin g → ℂ) :
    gramQuad G (c • v) = c ^ 2 * gramQuad G v := by
  rw [gramQuad, gramQuad, gramBilin_smul_left, gramBilin_smul_right]; ring

/-- Quadratic expansion `gramQuad G (v + w) = gramQuad G v + gramBilin G v w + gramQuad G w`
when `G` is symmetric. -/
theorem gramQuad_add {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (v w : Fin g → ℂ) :
    gramQuad G (v + w) = gramQuad G v + gramBilin G v w + gramQuad G w := by
  rw [gramQuad, gramQuad, gramQuad, gramBilin_add_left, gramBilin_add_right, gramBilin_add_right,
    gramBilin_comm hG w v]; ring

/-- Coordinate derivative of `gramQuad`: differentiating `w ↦ gramQuad G (Function.update z j w)`
at `z j` yields `gramMulVec G z j` when `G` is symmetric. -/
theorem hasDerivAt_gramQuad_update {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (z : Fin g → ℂ) (j : Fin g) :
    HasDerivAt (fun w ↦ gramQuad G (Function.update z j w)) (gramMulVec G z j) (z j) := by
  set z₀ : Fin g → ℂ := Function.update z j 0
  set eⱼ : Fin g → ℂ := Pi.single j 1
  have hupd : ∀ w : ℂ, Function.update z j w = z₀ + w • eⱼ := fun w ↦ by
    ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [z₀, eⱼ, *]
  have hz : z = z₀ + z j • eⱼ := by simpa using hupd (z j)
  have hbilin_ej : ∀ v : Fin g → ℂ, gramBilin G v eⱼ = gramMulVec G v j := fun v ↦ by
    rw [gramBilin_comm hG, gramBilin_eq_dotProduct_gramMulVec]; simp [eⱼ]
  have hej : gramMulVec G eⱼ j = (G j j : ℂ) := by simpa [eⱼ] using gramMulVec_single G j 1 j
  have hquad_ej : gramQuad G eⱼ = (G j j : ℂ) / 2 := by rw [gramQuad, hbilin_ej, hej]
  rw [show (fun w ↦ gramQuad G (Function.update z j w)) =
      fun w ↦ gramQuad G z₀ + w * gramMulVec G z₀ j + w ^ 2 * ((G j j : ℂ) / 2) by
    ext w; rw [hupd w, gramQuad_add hG, gramBilin_smul_right, gramQuad_smul, hbilin_ej, hquad_ej]]
  have hd1 : HasDerivAt (fun w : ℂ ↦ gramQuad G z₀ + w * gramMulVec G z₀ j)
      (gramMulVec G z₀ j) (z j) := by
    simpa using (hasDerivAt_id (z j)).mul_const (gramMulVec G z₀ j) |>.const_add (gramQuad G z₀)
  have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((G j j : ℂ) / 2)) (z j * (G j j : ℂ)) (z j) := by
    convert (show HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z j) (z j) by
      simpa using hasDerivAt_pow 2 (z j)).mul_const ((G j j : ℂ) / 2) using 1
    ring
  convert hd1.add hd2 using 1
  conv_lhs => rw [hz]
  rw [gramMulVec_add, gramMulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hej]

/-- For an even positive-definite Gram matrix `G`, the integer quadratic value
`∑ i, ∑ j, l i * G i j * l j` is even for every integer vector `l : Fin g → ℤ`. -/
theorem gramBilin_int_even {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : IsEvenPosDefGram G)
    (l : Fin g → ℤ) :
    Even (∑ i, ∑ j, l i * G i j * l j) := by
  have hsymm : ∀ i j, l i * G i j * l j = l j * G j i * l i := fun i j ↦ by
    rw [hG.isSymm.apply i j]; ring
  have hrow : ∀ i : Fin g, (∑ j : Fin g, l i * G i j * l j) =
      l i * G i i * l i + (∑ j ∈ Finset.univ.filter (· < i), l i * G i j * l j) +
        (∑ j ∈ Finset.univ.filter (i < ·), l i * G i j * l j) := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = i),
      Finset.filter_eq', ite_eq_left (Finset.mem_univ i), Finset.sum_singleton,
      show Finset.univ.filter (fun j ↦ ¬ j = i) =
        Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union];
          exact ne_iff_lt_or_gt,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), add_assoc]
  have hswap : (∑ i : Fin g, ∑ j ∈ Finset.univ.filter (i < ·), l i * G i j * l j) =
      ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (· < i), l i * G i j * l j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [exact hsymm i j; rfl]
  rw [show (∑ i : Fin g, ∑ j : Fin g, l i * G i j * l j) =
      (∑ i : Fin g, l i * G i i * l i) +
        2 * ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (· < i), l i * G i j * l j by
    simp_rw [hrow, Finset.sum_add_distrib]; rw [hswap]; ring]
  refine Even.add (Finset.even_sum _ fun i _ ↦ ?_) (even_two_mul _)
  obtain ⟨k, hk⟩ := hG.even_diag i
  exact ⟨l i * k * l i, by rw [hk]; ring⟩

/-! ### 2. Multivariable Lattice Jacobi Theta Function -/

/-- Summand `exp(π i (l^t G l) τ + 2 π i (l^t G z))` of the multivariable lattice Jacobi theta
series associated to `G`. -/
def latticeJacobiThetaTerm {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (l : Fin g → ℤ) (τ : ℍ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) * τ +
    2 * π * I * gramBilin G (fun i ↦ (l i : ℂ)) z)

theorem latticeJacobiThetaTerm_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (l : Fin g → ℤ) (τ : ℍ)
    (z : Fin g → ℂ) :
    latticeJacobiThetaTerm G l τ z =
      cexp (π * I * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) * τ +
        2 * π * I * gramBilin G (fun i ↦ (l i : ℂ)) z) := (rfl)

@[simp]
theorem latticeJacobiThetaTerm_zero {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (τ : ℍ)
    (z : Fin g → ℂ) :
    latticeJacobiThetaTerm G 0 τ z = 1 := by
  rw [latticeJacobiThetaTerm, show (fun i : Fin g ↦ ((0 : Fin g → ℤ) i : ℂ)) = 0 by ext; simp]
  simp

/-- Multivariable lattice Jacobi theta function
`θ_G(τ, z) = ∑_{l ∈ ℤ^g} exp(π i (l^t G l) τ + 2 π i (l^t G z))`. -/
def latticeJacobiTheta {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (τ : ℍ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ z

theorem latticeJacobiTheta_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (τ : ℍ) (z : Fin g → ℂ) :
    latticeJacobiTheta G τ z = ∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ z := (rfl)

/-- Series for the `j`-th complex coordinate derivative `∂/∂z_j θ_G(τ, z)`. -/
def latticeJacobiThetaPartial {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) (τ : ℍ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, 2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j *
    latticeJacobiThetaTerm G l τ z

theorem latticeJacobiThetaPartial_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) (τ : ℍ)
    (z : Fin g → ℂ) :
    latticeJacobiThetaPartial G j τ z =
      ∑' l : Fin g → ℤ, 2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j *
        latticeJacobiThetaTerm G l τ z := (rfl)

/-- Every real positive-definite matrix satisfies a uniform quadratic lower bound
`c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x` with `c > 0`. -/
private lemma exists_pos_quadratic_lower_bound {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) :
    ∃ c > 0, ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x ↦ by simp⟩
  · have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    set hH := hA.isHermitian
    set ev := hH.eigenvalues
    set U := hH.eigenvectorUnitary
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    refine ⟨ev i₀, hA.eigenvalues_pos i₀, fun x ↦ ?_⟩
    set y : Fin g → ℝ := (star (U : Matrix (Fin g) (Fin g) ℝ)).mulVec x
    have hy_norm : ∑ i, y i ^ 2 = ∑ i, x i ^ 2 := by
      have hUU : (U : Matrix (Fin g) (Fin g) ℝ) * (U : Matrix (Fin g) (Fin g) ℝ)ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      have h1 : y ⬝ᵥ y = x ⬝ᵥ x := by
        change ((U : Matrix (Fin g) (Fin g) ℝ)ᵀ *ᵥ x) ⬝ᵥ
          ((U : Matrix (Fin g) (Fin g) ℝ)ᵀ *ᵥ x) = x ⬝ᵥ x
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1
    have hA_eq : A = (U : Matrix (Fin g) (Fin g) ℝ) * Matrix.diagonal ev *
        star (U : Matrix (Fin g) (Fin g) ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply, ev, U] using hH.spectral_theorem
    have hquad : x ⬝ᵥ A *ᵥ x = ∑ i, ev i * y i ^ 2 := by
      rw [show A *ᵥ x = (U : Matrix (Fin g) (Fin g) ℝ) *ᵥ (Matrix.diagonal ev *ᵥ y) by
        rw [congrArg (· *ᵥ x) hA_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, Matrix.star_eq_conjTranspose, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hquad, ← hy_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)

/-- Summability over `Fin g → ℤ` of a product of 1D summable nonnegative functions. -/
private lemma summable_prod_pi_int_of_nonneg :
    ∀ {g : ℕ} {d : Fin g → ℤ → ℝ}, (∀ i n, 0 ≤ d i n) → (∀ i, Summable (d i)) →
      Summable (fun l : Fin g → ℤ ↦ ∏ i, d i (l i))
  | 0, _, _, _ => Summable.of_finite
  | g + 1, d, hnn, hsum => by
    have ih := summable_prod_pi_int_of_nonneg (g := g) (d := fun i : Fin g ↦ d i.succ)
      (fun i n ↦ hnn i.succ n) (fun i ↦ hsum i.succ)
    have hprod : Summable (fun p : ℤ × (Fin g → ℤ) ↦ d 0 p.1 * ∏ i : Fin g, d i.succ (p.2 i)) :=
      summable_prod_of_nonneg
        (fun ⟨n, l⟩ ↦ mul_nonneg (hnn 0 n) (Finset.prod_nonneg fun i _ ↦ hnn i.succ (l i))) |>.mpr
        ⟨fun n ↦ ih.mul_left (d 0 n), by simp_rw [tsum_mul_left]; exact (hsum 0).mul_right _⟩
    exact (((Fin.consEquiv (fun _ : Fin (g + 1) ↦ ℤ)).symm.summable_iff.mpr hprod).congr fun l ↦ by
      simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail])

/-- A 1D Gaussian with linear growth in the exponent and polynomial prefactor is summable
over `ℤ`. -/
private lemma summable_int_pow_mul_exp_neg_quad {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    Summable (fun n : ℤ ↦ |(n : ℝ)| ^ k * Real.exp (-a * (n : ℝ) ^ 2 + b * |(n : ℝ)|)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (b / (2 * π)) (div_pos ha Real.pi_pos) k).congr
    fun n ↦ ?_
  rw [Int.cast_abs]; apply congrArg (|(n : ℝ)| ^ k * Real.exp ·)
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Norm of `latticeJacobiThetaTerm`. -/
private lemma norm_latticeJacobiThetaTerm_eq {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (l : Fin g → ℤ)
    (τ : ℍ) (z : Fin g → ℂ) :
    ‖latticeJacobiThetaTerm G l τ z‖ =
      Real.exp (-π * τ.im * ((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ
          (fun i ↦ (l i : ℝ))) -
        2 * π * ∑ i, ∑ j, (l i : ℝ) * (G i j : ℝ) * (z j).im) := by
  have hq : gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) =
      (((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (l i : ℝ)) : ℝ) : ℂ) := by
    simp [gramBilin, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [latticeJacobiThetaTerm, Complex.norm_exp, hq]; congr 1
  have hre1 : (π * I * (((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ
      (fun i ↦ (l i : ℝ)) : ℝ) : ℂ) * (τ : ℂ)).re =
      -π * τ.im * ((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (l i : ℝ))) := by
    rw [show π * I * (((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ
        (fun i ↦ (l i : ℝ)) : ℝ) : ℂ) * (τ : ℂ) =
        ((π * ((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ
          (fun i ↦ (l i : ℝ)))) : ℝ) * (τ : ℂ) * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]; ring
  have hre2 : (2 * π * I * gramBilin G (fun i ↦ (l i : ℂ)) z).re =
      -2 * π * ∑ i, ∑ j, (l i : ℝ) * (G i j : ℝ) * (z j).im := by
    rw [gramBilin, show 2 * π * I * ∑ i, ∑ j, (l i : ℂ) * (G i j : ℂ) * z j =
        ∑ i, ∑ j, ((2 * π * (l i : ℝ) * (G i j : ℝ) : ℝ) : ℂ) * z j * I by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring]
    simp only [Complex.re_sum, Complex.mul_I_re, Complex.im_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Complex.add_re, hre1, hre2]; ring

/-- Uniform majorant for `latticeJacobiThetaTerm` and polynomial prefactors on sets of bounded
`|Im z_j|` and `Im τ ≥ T > 0`. -/
private lemma exists_summable_majorant_theta {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) {T : ℝ} (hT : 0 < T) (S : ℝ) (hS : 0 ≤ S) (k : ℕ) :
    ∃ u : (Fin g → ℤ) → ℝ, Summable u ∧
      ∀ (l : Fin g → ℤ) (τ : ℍ) (z : Fin g → ℂ),
        T ≤ τ.im → (∀ i, |(z i).im| ≤ S) →
          (∑ i, |(l i : ℝ)|) ^ k * ‖latticeJacobiThetaTerm G l τ z‖ ≤ u l := by
  obtain ⟨c, hc, hquad⟩ := exists_pos_quadratic_lower_bound hG
  set B : ℝ := 2 * π * S * ∑ i : Fin g, ∑ j : Fin g, |(G i j : ℝ)|
  set a : ℝ := π * T * c
  have ha : 0 < a := by positivity
  have h1_le : ∀ (l : Fin g → ℤ) (s : Finset (Fin g)),
      (1 : ℝ) ≤ ∏ i ∈ s, (1 + |(l i : ℝ)|) := fun l s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj iht => rw [Finset.prod_insert hj]; nlinarith [abs_nonneg (l j : ℝ)]
  have hpoly : ∀ l : Fin g → ℤ, (∑ i, |(l i : ℝ)|) ^ k ≤ ∏ i, (1 + |(l i : ℝ)|) ^ k := fun l ↦ by
    have hbase : ∀ s : Finset (Fin g), ∑ i ∈ s, |(l i : ℝ)| ≤ ∏ i ∈ s, (1 + |(l i : ℝ)|) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i₀ s hi₀ ih =>
        rw [Finset.sum_insert hi₀, Finset.prod_insert hi₀]
        nlinarith [h1_le l s, abs_nonneg (l i₀ : ℝ)]
    rw [Finset.prod_pow Finset.univ k (fun i ↦ 1 + |(l i : ℝ)|)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hbase Finset.univ) k
  let d₀ : ℤ → ℝ := fun n ↦ (1 + |(n : ℝ)|) ^ k * Real.exp (-a * (n : ℝ) ^ 2 + B * |(n : ℝ)|)
  have hd₀_sum : Summable d₀ := by
    rw [show d₀ = fun n : ℤ ↦ ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℝ) * (|(n : ℝ)| ^ m * Real.exp (-a * (n : ℝ) ^ 2 + B * |(n : ℝ)|)) by
      ext n; simp only [d₀]; rw [add_comm 1 |(n : ℝ)|, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one]; ring]
    exact summable_sum fun m _ ↦ (summable_int_pow_mul_exp_neg_quad ha B m).mul_left _
  refine ⟨fun l ↦ ∏ i, d₀ (l i),
    summable_prod_pi_int_of_nonneg (fun _ _ ↦ by positivity) (fun _ ↦ hd₀_sum), ?_⟩
  intro l τ z hτ hz
  have hlin : -2 * π * ∑ i, ∑ j, (l i : ℝ) * (G i j : ℝ) * (z j).im ≤ B * ∑ i, |(l i : ℝ)| := by
    have hsum_le : -(∑ i : Fin g, ∑ j : Fin g, (l i : ℝ) * (G i j : ℝ) * (z j).im) ≤
        ∑ i : Fin g, ∑ j : Fin g, |(l i : ℝ)| * |(G i j : ℝ)| * S := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have habs : -((l i : ℝ) * (G i j : ℝ) * (z j).im) ≤
          |(l i : ℝ) * (G i j : ℝ) * (z j).im| := neg_le_abs _
      rw [abs_mul, abs_mul] at habs
      exact habs.trans (mul_le_mul_of_nonneg_left (hz j) (by positivity))
    have h1 : -2 * π * ∑ i, ∑ j, (l i : ℝ) * (G i j : ℝ) * (z j).im ≤
        2 * π * ∑ i, ∑ j, |(l i : ℝ)| * |(G i j : ℝ)| * S := by
      linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * (π : ℝ))]
    refine h1.trans ?_
    have hM : ∀ i : Fin g, ∑ j : Fin g, |(G i j : ℝ)| ≤ ∑ i' : Fin g, ∑ j : Fin g, |(G i' j : ℝ)| :=
      fun i ↦ Finset.single_le_sum (f := fun i' : Fin g ↦ ∑ j : Fin g, |(G i' j : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc
      2 * π * ∑ i, ∑ j, |(l i : ℝ)| * |(G i j : ℝ)| * S
        = 2 * π * S * ∑ i, |(l i : ℝ)| * ∑ j, |(G i j : ℝ)| := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * π * S * ∑ i, |(l i : ℝ)| * (∑ i', ∑ j, |(G i' j : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _))
            (by positivity)
      _ = B * ∑ i, |(l i : ℝ)| := by simp only [B, ← Finset.sum_mul]; ring
  have hq_le : -π * τ.im * ((fun i ↦ (l i : ℝ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℝ)) *ᵥ
      (fun i ↦ (l i : ℝ))) ≤ -a * ∑ i, (l i : ℝ) ^ 2 := by
    have hτ_le := mul_le_mul (mul_le_mul_of_nonneg_left hτ Real.pi_pos.le)
      (hquad (fun i ↦ (l i : ℝ))) (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg Real.pi_pos.le τ.im_pos.le)
    linarith [show a * ∑ i, (l i : ℝ) ^ 2 = π * T * (c * ∑ i, (l i : ℝ) ^ 2) by simp [a]; ring]
  have hnorm : ‖latticeJacobiThetaTerm G l τ z‖ ≤
      Real.exp (∑ i, (-a * (l i : ℝ) ^ 2 + B * |(l i : ℝ)|)) := by
    rw [norm_latticeJacobiThetaTerm_eq, Real.exp_le_exp, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  dsimp only [d₀]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  exact mul_le_mul (hpoly l) hnorm (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)

/-- Absolute convergence of `latticeJacobiThetaTerm` for positive-definite `G`. -/
theorem summable_latticeJacobiThetaTerm {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) (z : Fin g → ℂ) :
    Summable (fun l : Fin g → ℤ ↦ latticeJacobiThetaTerm G l τ z) := by
  set S : ℝ := ∑ i : Fin g, |(z i).im|
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_theta hG τ.im_pos S
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 0
  exact hu.of_norm_bounded fun l ↦ by
    simpa using hle l τ z le_rfl fun i ↦ Finset.single_le_sum (f := fun k : Fin g ↦ |(z k).im|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Norm bound for the linear functional `∑ j, (2 π i (G l)_j) • proj j`. -/
private lemma norm_thetaFDerivMap_le {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (l : Fin g → ℤ) :
    ‖∑ j : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j)‖ ≤
      (2 * π * ∑ j : Fin g, (1 + ∑ i : Fin g, |(G j i : ℝ)|)) * ∑ i, |(l i : ℝ)| := by
  have hstep : ∑ j : Fin g, ‖(2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j)‖ ≤
      ∑ j : Fin g, 2 * π * ((1 + ∑ i : Fin g, |(G j i : ℝ)|) * ∑ i, |(l i : ℝ)|) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, norm_mul, show ‖(2 * π * I : ℂ)‖ = 2 * π by simp]
    have hp : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [one_mul] using norm_le_pi_norm x j
    have hmv : ‖gramMulVec G (fun i ↦ (l i : ℂ)) j‖ ≤
        (1 + ∑ i : Fin g, |(G j i : ℝ)|) * ∑ i, |(l i : ℝ)| := by
      rw [gramMulVec_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      linarith [Finset.single_le_sum (f := fun i' : Fin g ↦ |(G j i' : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (by simpa using mul_le_mul_of_nonneg_left hmv (by positivity))
  exact (norm_sum_le _ _).trans (hstep.trans_eq
    (by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring))

/-- Joint Fréchet derivative of `z ↦ latticeJacobiTheta G τ z` on `Fin g → ℂ` for positive-definite
`G`. -/
private lemma hasFDerivAt_latticeJacobiTheta {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) (z : Fin g → ℂ) :
    HasFDerivAt (latticeJacobiTheta G τ)
      (∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ z •
        ∑ j : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j)) z := by
  have hsymm : G.IsSymm := by ext a b; simpa using hG.isHermitian.apply a b
  let U : Set (Fin g → ℂ) := {w : Fin g → ℂ | ∀ i, |(w i).im| < |(z i).im| + 1}
  have hUo : IsOpen U := by
    rw [show U = ⋂ i : Fin g, {w : Fin g → ℂ | |(w i).im| < |(z i).im| + 1} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((_root_.continuous_abs.comp Complex.continuous_im).comp (continuous_apply i))
        continuous_const
  have hUp : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab i ↦ ?_
    simp only [U, Set.mem_ofPred_eq] at hx hy ⊢
    rw [show ((a • x + b • y) i).im = a * (x i).im + b * (y i).im by
      simp [Complex.add_im, Complex.real_smul, Complex.mul_im]]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy i
    · linarith [mul_lt_mul_of_pos_left (hx i) ha', mul_le_mul_of_nonneg_left (hy i).le hb,
        show a * (|(z i).im| + 1) + b * (|(z i).im| + 1) = |(z i).im| + 1 by
          linear_combination (|(z i).im| + 1) * hab]
  have hzU : z ∈ U := fun i ↦ by linarith
  let L_map : (Fin g → ℤ) → (Fin g → ℂ) →L[ℂ] ℂ := fun l ↦
    ∑ j : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j)
  let f' : (Fin g → ℤ) → (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ :=
    fun l w ↦ latticeJacobiThetaTerm G l τ w • L_map l
  have hf : ∀ l : Fin g → ℤ, ∀ w ∈ U, HasFDerivAt (latticeJacobiThetaTerm G l τ) (f' l w) w := by
    intro l w _
    set c₀ : ℂ := π * I * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) * τ
    have hexp_eq : latticeJacobiThetaTerm G l τ = fun u : Fin g → ℂ ↦
        cexp (c₀ + ∑ j : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) * u j) := by
      ext u; simp only [latticeJacobiThetaTerm, c₀]; congr 2
      rw [gramBilin_comm hsymm, gramBilin_eq_dotProduct_gramMulVec]
      simp [dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    have hsum : HasFDerivAt
        (fun u : Fin g → ℂ ↦ ∑ j : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j) * u j)
        (L_map l) w := HasFDerivAt.fun_sum fun j _ ↦ by
      simpa [smul_apply, smul_eq_mul] using
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) j).hasFDerivAt).const_mul
          (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) j)
    have hc := (hsum.const_add c₀).cexp
    rw [← congrFun hexp_eq w, ← hexp_eq] at hc
    exact hc
  set S_big : ℝ := ∑ i : Fin g, (|(z i).im| + 1)
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_theta hG τ.im_pos S_big
    (Finset.sum_nonneg fun _ _ ↦ by positivity) 1
  set C : ℝ := 2 * π * ∑ j : Fin g, (1 + ∑ i : Fin g, |(G j i : ℝ)|)
  have hbound : ∀ l : Fin g → ℤ, ∀ w ∈ U, ‖f' l w‖ ≤ C * u l := by
    intro l w hw
    have hwS : ∀ i : Fin g, |(w i).im| ≤ S_big := fun i ↦
      (hw i).le.trans (Finset.single_le_sum (f := fun k : Fin g ↦ |(z k).im| + 1)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
    rw [norm_smul, mul_comm]
    calc
      ‖L_map l‖ * ‖latticeJacobiThetaTerm G l τ w‖
        ≤ (C * ∑ i, |(l i : ℝ)|) * ‖latticeJacobiThetaTerm G l τ w‖ :=
          mul_le_mul_of_nonneg_right (norm_thetaFDerivMap_le G l) (norm_nonneg _)
      _ = C * ((∑ i, |(l i : ℝ)|) ^ 1 * ‖latticeJacobiThetaTerm G l τ w‖) := by ring
      _ ≤ C * u l := mul_le_mul_of_nonneg_left (hle l τ w le_rfl hwS) (by positivity)
  rw [show latticeJacobiTheta G τ = fun y ↦ ∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ y
    from rfl]
  exact hasFDerivAt_tsum_of_isPreconnected (hu.mul_left C) hUo hUp hf hbound hzU
    (summable_latticeJacobiThetaTerm hG τ z) hzU

/-- Joint Fréchet differentiability (holomorphy) of `z ↦ latticeJacobiTheta G τ z` on `Fin g → ℂ`
for positive-definite `G`. -/
theorem differentiable_latticeJacobiTheta {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    Differentiable ℂ (latticeJacobiTheta G τ) :=
  fun z ↦ (hasFDerivAt_latticeJacobiTheta hG τ z).differentiableAt

/-- Coordinate derivative of `latticeJacobiTheta`: differentiating with respect to `z j` yields
`latticeJacobiThetaPartial G j τ z` for any positive-definite `G`. -/
theorem hasDerivAt_latticeJacobiTheta_update {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) (z : Fin g → ℂ) (j : Fin g) :
    HasDerivAt (fun w ↦ latticeJacobiTheta G τ (Function.update z j w))
      (latticeJacobiThetaPartial G j τ z) (z j) := by
  have hupd : HasDerivAt (Function.update z j) (Pi.single j 1) (z j) :=
    hasDerivAt_pi.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij
        rw [show (fun x ↦ Function.update z i x i) = id by ext; simp]
        simpa using hasDerivAt_id (z i)
      · rw [show (fun x ↦ Function.update z j x i) = fun _ ↦ z i by ext; simp [hij]]
        simpa [Pi.single_eq_of_ne hij] using hasDerivAt_const (z j) (z i)
  have hfderiv : HasFDerivAt (latticeJacobiTheta G τ)
      (∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ z •
        ∑ k : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) k) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k))
      (Function.update z j (z j)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_latticeJacobiTheta hG τ z
  have hcomp : HasDerivAt (fun w ↦ latticeJacobiTheta G τ (Function.update z j w))
      ((∑' l : Fin g → ℤ, latticeJacobiThetaTerm G l τ z •
        ∑ k : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) k) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k)) (Pi.single j 1))
      (z j) := hfderiv.comp_hasDerivAt (z j) hupd
  convert hcomp using 1
  have hsum_f' : Summable (fun l : Fin g → ℤ ↦ latticeJacobiThetaTerm G l τ z •
      ∑ k : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) k) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k)) := by
    set S_big : ℝ := ∑ i : Fin g, (|(z i).im| + 1)
    obtain ⟨u, hu, hle⟩ := exists_summable_majorant_theta hG τ.im_pos S_big
      (Finset.sum_nonneg fun _ _ ↦ by positivity) 1
    set C : ℝ := 2 * π * ∑ k : Fin g, (1 + ∑ i : Fin g, |(G k i : ℝ)|)
    refine (hu.mul_left C).of_norm_bounded fun l ↦ ?_
    have hzS : ∀ i : Fin g, |(z i).im| ≤ S_big := fun i ↦
      (lt_add_one |(z i).im|).le.trans (Finset.single_le_sum (f := fun k : Fin g ↦ |(z k).im| + 1)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
    rw [norm_smul, mul_comm]
    calc
      ‖∑ k : Fin g, (2 * π * I * gramMulVec G (fun i ↦ (l i : ℂ)) k) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k)‖ *
          ‖latticeJacobiThetaTerm G l τ z‖
        ≤ (C * ∑ i, |(l i : ℝ)|) * ‖latticeJacobiThetaTerm G l τ z‖ :=
          mul_le_mul_of_nonneg_right (norm_thetaFDerivMap_le G l) (norm_nonneg _)
      _ = C * ((∑ i, |(l i : ℝ)|) ^ 1 * ‖latticeJacobiThetaTerm G l τ z‖) := by ring
      _ ≤ C * u l := mul_le_mul_of_nonneg_left (hle l τ z le_rfl hzS) (by positivity)
  have heval := (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).map_tsum hsum_f'
  simp only [ContinuousLinearMap.apply_apply] at heval
  rw [heval, latticeJacobiThetaPartial]
  refine tsum_congr fun l ↦ ?_
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Single-coordinate holomorphy of `latticeJacobiTheta` for positive-definite `G`. -/
theorem differentiable_latticeJacobiTheta_update {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) (z : Fin g → ℂ) (j : Fin g) :
    Differentiable ℂ (fun w ↦ latticeJacobiTheta G τ (Function.update z j w)) :=
  fun w ↦ by
    simpa [Function.update_self, Function.update_idem] using
      (hasDerivAt_latticeJacobiTheta_update hG τ (Function.update z j w) j).differentiableAt

/-- Elliptic lattice transformation of `latticeJacobiTheta`: shifting `z` by `m τ + n`
multiplies `θ_G(τ, z)` by `exp(-π i τ (m^t G m)) * exp(-2 π i (z^t G m))`. -/
theorem latticeJacobiTheta_add_lattice {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : G.IsSymm) (τ : ℍ) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    latticeJacobiTheta G τ (fun i ↦ z i + m i * (τ : ℂ) + n i) =
      cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (m i : ℂ)) (fun i ↦ (m i : ℂ))) *
        cexp (-2 * π * I * gramBilin G z (fun i ↦ (m i : ℂ))) *
        latticeJacobiTheta G τ z := by
  set mC : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nC : Fin g → ℂ := fun i ↦ (n i : ℂ)
  set factor : ℂ := cexp (-π * I * (τ : ℂ) * gramBilin G mC mC) *
    cexp (-2 * π * I * gramBilin G z mC)
  have hterm : ∀ l : Fin g → ℤ,
      latticeJacobiThetaTerm G l τ (fun i ↦ z i + m i * (τ : ℂ) + n i) =
        factor * latticeJacobiThetaTerm G (l + m) τ z := by
    intro l
    set lC : Fin g → ℂ := fun i ↦ (l i : ℂ)
    have hlm : (fun i : Fin g ↦ ((l + m) i : ℂ)) = lC + mC := by ext i; simp [lC, mC]
    have hz_shift : (fun i : Fin g ↦ z i + m i * (τ : ℂ) + n i) = z + (τ : ℂ) • mC + nC := by
      ext i; simp [mC, nC, mul_comm]
    have hint : cexp (2 * π * I * gramBilin G lC nC) = 1 := by
      have hval : gramBilin G lC nC = ((∑ i, ∑ j, l i * G i j * n j : ℤ) : ℂ) := by
        simp [gramBilin, lC, nC]
      rw [hval, show 2 * π * I * ((∑ i, ∑ j, l i * G i j * n j : ℤ) : ℂ) =
        ((∑ i, ∑ j, l i * G i j * n j : ℤ) : ℂ) * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [latticeJacobiThetaTerm, latticeJacobiThetaTerm, hlm, hz_shift]
    simp only [factor, ← Complex.exp_add]
    have hexp_split :
        π * I * gramBilin G lC lC * (τ : ℂ) +
            2 * π * I * gramBilin G lC (z + (τ : ℂ) • mC + nC) =
          ((-π * I * (τ : ℂ) * gramBilin G mC mC + -2 * π * I * gramBilin G z mC) +
            (π * I * gramBilin G (lC + mC) (lC + mC) * (τ : ℂ) +
              2 * π * I * gramBilin G (lC + mC) z)) +
            2 * π * I * gramBilin G lC nC := by
      simp only [gramBilin_add_left, gramBilin_add_right, gramBilin_smul_right,
        gramBilin_comm hG mC lC, gramBilin_comm hG z mC]
      ring
    rw [hexp_split, Complex.exp_add, hint, mul_one]
  rw [latticeJacobiTheta, tsum_congr hterm, tsum_mul_left, latticeJacobiTheta]
  congr 1
  exact (Equiv.addRight m).tsum_eq (fun l ↦ latticeJacobiThetaTerm G l τ z)

/-- Modular `T`-invariance (`τ ↦ τ + 1`) of `latticeJacobiTheta` for any even positive-definite
Gram matrix `G`. -/
theorem latticeJacobiTheta_T_smul {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : IsEvenPosDefGram G) (τ : ℍ) (z : Fin g → ℂ) :
    latticeJacobiTheta G (ModularGroup.T • τ) z = latticeJacobiTheta G τ z := by
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  rw [latticeJacobiTheta, latticeJacobiTheta]
  refine tsum_congr fun l ↦ ?_
  rw [latticeJacobiThetaTerm, latticeJacobiThetaTerm, hT]
  obtain ⟨k, hk⟩ := gramBilin_int_even hG l
  have hq : gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) = 2 * (k : ℂ) := by
    rw [show gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) =
      ((∑ i, ∑ j, l i * G i j * l j : ℤ) : ℂ) by simp [gramBilin], hk]; push_cast; ring
  rw [show π * I * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) * ((τ : ℂ) + 1) +
        2 * π * I * gramBilin G (fun i ↦ (l i : ℂ)) z =
      (π * I * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) * (τ : ℂ) +
        2 * π * I * gramBilin G (fun i ↦ (l i : ℂ)) z) + (k : ℂ) * (2 * π * I) by
    linear_combination π * I * hq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Coordinatewise identity principle for entire functions on `Fin g → ℂ`: two entire functions
agreeing on `Fin g → ℝ` agree everywhere on `Fin g → ℂ`. -/
private lemma eq_of_real_eq_pi_fin {g : ℕ} {F₁ F₂ : (Fin g → ℂ) → ℂ}
    (h₁ : Differentiable ℂ F₁) (h₂ : Differentiable ℂ F₂)
    (hR : ∀ u : Fin g → ℝ, F₁ (fun i ↦ (u i : ℂ)) = F₂ (fun i ↦ (u i : ℂ))) :
    F₁ = F₂ := by
  let P : ℕ → Prop := fun m ↦ ∀ u : Fin g → ℂ,
    (∀ i : Fin g, m ≤ i.val → (u i).im = 0) → F₁ u = F₂ u
  have hP0 : P 0 := fun u hu ↦ by
    rw [show u = fun i ↦ ((u i).re : ℂ) from funext fun i ↦ Complex.ext rfl (hu i (Nat.zero_le _))]
    exact hR (fun i ↦ (u i).re)
  have hPstep : ∀ m, m < g → P m → P (m + 1) := by
    intro m hm ih u hu
    let j : Fin g := ⟨m, hm⟩
    have hupd_diff : ∀ w : ℂ, DifferentiableAt ℂ (Function.update u j) w := fun w ↦
      differentiableAt_pi.mpr fun i ↦ by
        by_cases hij : i = j <;> [subst hij; skip] <;>
          simp [Function.update_self, Function.update_of_ne, *]
    have hreal : ∀ t : ℝ, F₁ (Function.update u j (t : ℂ)) = F₂ (Function.update u j (t : ℂ)) :=
      fun t ↦ ih _ fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simpa [Function.update_of_ne hij] using hu i
            (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h ↦ hij (Fin.ext h.symm))))
    have hfun := Differentiable.eq_of_ofReal_eq
      (fun w ↦ h₁.differentiableAt.comp w (hupd_diff w))
      (fun w ↦ h₂.differentiableAt.comp w (hupd_diff w)) hreal
    simpa using congrFun hfun (u j)
  have hPg : ∀ m ≤ g, P m := fun m hm ↦ by
    induction m with
    | zero => exact hP0
    | succ m ihm => exact hPstep m (Nat.lt_of_succ_le hm) (ihm (Nat.le_of_succ_le hm))
  ext u
  exact hPg g le_rfl u fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)

/-- Unimodular `S`-transformation (`τ ↦ -1/τ`, `z ↦ z/τ`) of `latticeJacobiTheta` on real-rescaled
arguments `z = u τ` with `u : Fin g → ℝ`, proved via Poisson summation on `M.RealModelSpace`. -/
private lemma latticeJacobiTheta_S_smul_of_real {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG_symm : G.IsSymm) (hG_pos : (G.map (Int.cast : ℤ → ℝ)).PosDef) (hG_det : G.det = 1)
    (τ : ℍ) (u : Fin g → ℝ) :
    latticeJacobiTheta G (ModularGroup.S • τ) (fun i ↦ (u i : ℂ)) =
      ((τ : ℂ) / I) ^ ((g : ℂ) / 2) *
        cexp (π * I * (τ : ℂ) * gramBilin G (fun i ↦ (u i : ℂ)) (fun i ↦ (u i : ℂ))) *
        latticeJacobiTheta G τ (fun i ↦ (u i : ℂ) * (τ : ℂ)) := by
  open scoped FourierTransform RealInnerProductSpace in
  let M := TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin g)) G hG_symm
  have hM : M.IsPosDef := by
    rw [M.isPosDef_iff_posDef_map_gramMatrix (K := ℝ)
      (TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin g)) G hG_symm)]
    simpa [M, TauCeti.IntegralLattice.gramMatrix_ofGramMatrix] using hG_pos
  have hM_unimod : M.IsUnimodular := by
    rw [M.isUnimodular_iff_isUnit_determinant]; simp [M, hG_det]
  let E := M.RealModelSpace hM
  borelize E
  let L : Submodule ℤ E := M.realModel hM
  have hL_unimod : ZLattice.IsUnimodular L := (M.isUnimodular_realModel_iff hM).mpr hM_unimod
  have hfinrank : Module.finrank ℝ E = g := by
    rw [TauCeti.IntegralLattice.RealModelSpace.finrank_eq, M.finrank_carrier,
      Module.finrank_fin_fun]
  let bE : Fin g → E := fun i ↦ M.realModelMap hM (Pi.basisFun ℚ (Fin g) i)
  have hbE_inner : ∀ i j : Fin g, ⟪bE i, bE j⟫ = (G i j : ℝ) := fun i j ↦ by
    dsimp only [bE]; rw [M.inner_realModelMap hM]; dsimp only [M]
    rw [TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_basisFun]; simp
  let vecE : (Fin g → ℝ) → E := fun v ↦ ∑ i, v i • bE i
  have hvecE_add : ∀ v w : Fin g → ℝ, vecE (v + w) = vecE v + vecE w := fun v w ↦ by
    simp [vecE, add_smul, Finset.sum_add_distrib]
  have hvecE_inner : ∀ v w : Fin g → ℝ,
      ⟪vecE v, vecE w⟫ = ∑ i, ∑ j, v i * (G i j : ℝ) * w j := fun v w ↦ by
    simp only [vecE, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hbE_inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hG_symm.apply j i]; ring
  let eZ : (Fin g → ℤ) ≃ₗ[ℤ] L :=
    (TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv G hG_symm).trans (M.realModelCarrierEquiv hM)
  have heZ_coe : ∀ l : Fin g → ℤ, ((eZ.toEquiv l : L) : E) = vecE (fun i ↦ (l i : ℝ)) := fun l ↦ by
    simp only [eZ, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply]
    rw [M.coe_realModelCarrierEquiv hM]; dsimp only [M]
    rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
      show (fun j : Fin g ↦ (l j : ℚ)) = ∑ i : Fin g, l i • Pi.basisFun ℚ (Fin g) i by
        ext j; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  have hg_eq : ∀ x : E, (SchwartzMap.gaussian hb : E → ℂ) x =
      cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ) := fun x ↦ by
    rw [SchwartzMap.gaussian_apply]; push_cast; ring_nf
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; ring
  have hF : ∀ y : E, 𝓕 (SchwartzMap.gaussian hb : E → ℂ) y =
      ((τ : ℂ) / I) ^ (-(g : ℂ) / 2) * cexp (π * I * (‖y‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)) :=
    fun y ↦ by
      rw [funext hg_eq, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul τ.im_pos, hfinrank, hS_coe]
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier (SchwartzMap.gaussian hb) L (vecE u)
  rw [hL_unimod.covolume_eq_one, Complex.ofReal_one, inv_one, one_mul, hL_unimod.dual_eq] at hps
  have hlhs : (∑' x : L, (SchwartzMap.gaussian hb : E → ℂ) (vecE u + x)) =
      cexp (π * I * (τ : ℂ) * gramBilin G (fun i ↦ (u i : ℂ)) (fun i ↦ (u i : ℂ))) *
        latticeJacobiTheta G τ (fun i ↦ (u i : ℂ) * (τ : ℂ)) := by
    rw [← eZ.toEquiv.tsum_eq, latticeJacobiTheta, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [hg_eq, heZ_coe l, ← hvecE_add, ← real_inner_self_eq_norm_sq, hvecE_inner,
      latticeJacobiThetaTerm, ← Complex.exp_add]
    congr 1
    have h1 : ((∑ i : Fin g, ∑ j : Fin g, ((u + fun k ↦ (l k : ℝ)) i) * (G i j : ℝ) *
        ((u + fun k ↦ (l k : ℝ)) j) : ℝ) : ℂ) =
        gramBilin G ((fun i ↦ (u i : ℂ)) + (fun i ↦ (l i : ℂ)))
          ((fun i ↦ (u i : ℂ)) + (fun i ↦ (l i : ℂ))) := by simp [gramBilin]
    have h3 : gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (u i : ℂ) * (τ : ℂ)) =
        (τ : ℂ) * gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (u i : ℂ)) := by
      rw [show (fun i : Fin g ↦ (u i : ℂ) * (τ : ℂ)) = (τ : ℂ) • fun i ↦ (u i : ℂ) by
        ext i; simp [mul_comm], gramBilin_smul_right]
    rw [h1, gramBilin_add_left, gramBilin_add_right, gramBilin_add_right,
      gramBilin_comm hG_symm (fun i ↦ (u i : ℂ)) (fun i ↦ (l i : ℂ)), h3]
    ring
  have hrhs : (∑' m : L, 𝓕 (SchwartzMap.gaussian hb : E → ℂ) m *
        cexp (2 * π * I * ⟪vecE u, (m : E)⟫)) =
      ((τ : ℂ) / I) ^ (-(g : ℂ) / 2) *
        latticeJacobiTheta G (ModularGroup.S • τ) (fun i ↦ (u i : ℂ)) := by
    rw [← eZ.toEquiv.tsum_eq, latticeJacobiTheta, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [hF, heZ_coe l, ← real_inner_self_eq_norm_sq, hvecE_inner, hvecE_inner,
      latticeJacobiThetaTerm,
      show ((∑ i : Fin g, ∑ j : Fin g, (l i : ℝ) * (G i j : ℝ) * (l j : ℝ) : ℝ) : ℂ) =
        gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (l i : ℂ)) by simp [gramBilin],
      show ((∑ i : Fin g, ∑ j : Fin g, u i * (G i j : ℝ) * (l j : ℝ) : ℝ) : ℂ) =
        gramBilin G (fun i ↦ (l i : ℂ)) (fun i ↦ (u i : ℂ)) by
          rw [gramBilin_comm hG_symm]; simp [gramBilin],
      mul_assoc, ← Complex.exp_add]
  rw [hlhs, hrhs] at hps
  have hpow_mul : ((τ : ℂ) / I) ^ ((g : ℂ) / 2) * ((τ : ℂ) / I) ^ (-(g : ℂ) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ (div_ne_zero τ.ne_zero Complex.I_ne_zero)]
    ring_nf; exact Complex.cpow_zero _
  linear_combination ((τ : ℂ) / I) ^ ((g : ℂ) / 2) * hps.symm -
    latticeJacobiTheta G (ModularGroup.S • τ) (fun i ↦ (u i : ℂ)) * hpow_mul

/-- Modular `S`-transformation (`τ ↦ -1/τ`, `z ↦ z/τ`) of `latticeJacobiTheta` for any positive-
definite symmetric unimodular (`G.det = 1`) integer Gram matrix `G`. -/
theorem latticeJacobiTheta_S_smul {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG_symm : G.IsSymm) (hG_pos : (G.map (Int.cast : ℤ → ℝ)).PosDef) (hG_det : G.det = 1)
    (τ : ℍ) (z : Fin g → ℂ) :
    latticeJacobiTheta G (ModularGroup.S • τ) (fun i ↦ z i / (τ : ℂ)) =
      ((τ : ℂ) / I) ^ ((g : ℂ) / 2) * cexp (2 * π * I * gramQuad G z / (τ : ℂ)) *
        latticeJacobiTheta G τ z := by
  let F₁ : (Fin g → ℂ) → ℂ := fun u ↦ latticeJacobiTheta G (ModularGroup.S • τ) u
  let F₂ : (Fin g → ℂ) → ℂ := fun u ↦
    ((τ : ℂ) / I) ^ ((g : ℂ) / 2) * cexp (π * I * (τ : ℂ) * gramBilin G u u) *
      latticeJacobiTheta G τ (fun i ↦ u i * (τ : ℂ))
  have hquad_diff : Differentiable ℂ (fun u : Fin g → ℂ ↦ gramBilin G u u) :=
    Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      ((differentiable_apply i).mul_const (G i j : ℂ)).mul (differentiable_apply j)
  have hF₂ : Differentiable ℂ F₂ :=
    (((hquad_diff.const_mul (π * I * (τ : ℂ))).cexp).const_mul
      (((τ : ℂ) / I) ^ ((g : ℂ) / 2))).mul
      ((differentiable_latticeJacobiTheta hG_pos τ).comp
        (differentiable_pi.mpr fun i ↦ (differentiable_apply i).mul_const (τ : ℂ)))
  have hu := congrFun (eq_of_real_eq_pi_fin
    (differentiable_latticeJacobiTheta hG_pos (ModularGroup.S • τ)) hF₂
    (latticeJacobiTheta_S_smul_of_real hG_symm hG_pos hG_det τ)) (fun i ↦ z i / (τ : ℂ))
  dsimp only [F₁, F₂] at hu
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hbilin_div : gramBilin G (fun i ↦ z i / (τ : ℂ)) (fun i ↦ z i / (τ : ℂ)) =
      (2 * gramQuad G z) / (τ : ℂ) ^ 2 := by
    rw [show (fun i : Fin g ↦ z i / (τ : ℂ)) = ((τ : ℂ)⁻¹) • z by ext i; simp [div_eq_inv_mul],
      gramBilin_smul_left, gramBilin_smul_right, ← two_mul_gramQuad]
    field_simp [hτ_ne]
  rw [show (fun i : Fin g ↦ z i / (τ : ℂ) * (τ : ℂ)) = z from
    funext fun i ↦ div_mul_cancel₀ (z i) hτ_ne, hbilin_div] at hu
  rw [hu]; congr 2; congr 1; field_simp [hτ_ne]

/-! ### 3. Böcherer–Kohnen Jacobi Slash Operator and Bringmann–Raum–Richter Raising Operator -/

/-- Böcherer–Kohnen Jacobi slash operator of half-integral weight `k = k2 / 2` (encoded via a
choose-branch multiplier `φ : ℍ → ℂ` raised to `-k2`) and complex index `mIdx`, associated to an
integer Gram matrix `G`. -/
def jacobiSlash {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (k2 : ℤ) (mIdx : ℂ) (γ : SL(2, ℤ))
    (φ : ℍ → ℂ) (mVec nVec : Fin g → ℤ) (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ)
    (z : Fin g → ℂ) : ℂ :=
  f (γ • τ) (fun i ↦ (z i + mVec i * (τ : ℂ) + nVec i) / UpperHalfPlane.denom γ τ) *
    (φ τ) ^ (-k2) *
    cexp (2 * π * I * mIdx *
      (-(γ 1 0 : ℂ) * (2 * gramQuad G (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i)) /
          UpperHalfPlane.denom γ τ +
        gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
        2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z))

theorem jacobiSlash_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (k2 : ℤ) (mIdx : ℂ) (γ : SL(2, ℤ))
    (φ : ℍ → ℂ) (mVec nVec : Fin g → ℤ) (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ)
    (z : Fin g → ℂ) :
    jacobiSlash G k2 mIdx γ φ mVec nVec f τ z =
      f (γ • τ) (fun i ↦ (z i + mVec i * (τ : ℂ) + nVec i) / UpperHalfPlane.denom γ τ) *
        (φ τ) ^ (-k2) *
        cexp (2 * π * I * mIdx *
          (-(γ 1 0 : ℂ) * (2 * gramQuad G (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i)) /
              UpperHalfPlane.denom γ τ +
            gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
            2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z)) := (rfl)

@[simp]
theorem jacobiSlash_one_zero_zero {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (k2 : ℤ) (mIdx : ℂ)
    (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ) (z : Fin g → ℂ) :
    jacobiSlash G k2 mIdx 1 (fun _ ↦ 1) 0 0 f τ z = f τ z := by
  rw [jacobiSlash, show (fun i : Fin g ↦ ((0 : Fin g → ℤ) i : ℂ)) = 0 by ext; simp,
    show (fun i : Fin g ↦ (z i + ((0 : Fin g → ℤ) i : ℂ) * (τ : ℂ) +
      ((0 : Fin g → ℤ) i : ℂ)) / UpperHalfPlane.denom (1 : SL(2, ℤ)) τ) = z by ext; simp,
    show ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 by simp]
  simp

/-- Pure elliptic specialization (`γ = 1`, `φ = 1`) of `jacobiSlash`. -/
theorem jacobiSlash_one {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (k2 : ℤ) (mIdx : ℂ)
    (mVec nVec : Fin g → ℤ) (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ) (z : Fin g → ℂ) :
    jacobiSlash G k2 mIdx 1 (fun _ ↦ 1) mVec nVec f τ z =
      f τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) *
        cexp (2 * π * I * mIdx *
          (gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
            2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z)) := by
  rw [jacobiSlash, show ((1 : SL(2, ℤ)) 1 0 : ℂ) = 0 by simp]; simp

/-- Pure modular specialization (`mVec = 0`, `nVec = 0`) of `jacobiSlash`. -/
theorem jacobiSlash_zero_zero {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (k2 : ℤ) (mIdx : ℂ)
    (γ : SL(2, ℤ)) (φ : ℍ → ℂ) (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ) (z : Fin g → ℂ) :
    jacobiSlash G k2 mIdx γ φ 0 0 f τ z =
      f (γ • τ) (fun i ↦ z i / UpperHalfPlane.denom γ τ) * (φ τ) ^ (-k2) *
        cexp (2 * π * I * mIdx * (-(γ 1 0 : ℂ) * (2 * gramQuad G z) /
          UpperHalfPlane.denom γ τ)) := by
  rw [jacobiSlash, show (fun i : Fin g ↦ ((0 : Fin g → ℤ) i : ℂ)) = 0 by ext; simp,
    show (fun i : Fin g ↦ z i + ((0 : Fin g → ℤ) i : ℂ) * (τ : ℂ) +
      ((0 : Fin g → ℤ) i : ℂ)) = z by ext; simp,
    show (fun i : Fin g ↦ (z i + ((0 : Fin g → ℤ) i : ℂ) * (τ : ℂ) +
      ((0 : Fin g → ℤ) i : ℂ)) / UpperHalfPlane.denom γ τ) =
      fun i ↦ z i / UpperHalfPlane.denom γ τ by ext; simp]
  simp

/-- Bringmann–Raum–Richter weight-raising operator
`Y_{+, z_j}^G f(τ, z) = ∂_{z_j} f(τ, z) + 2 π i Im((G z)_j) / Im(τ) · f(τ, z)`. -/
def jacobiRaisingOp {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (j : Fin g)
    (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ) (z : Fin g → ℂ) : ℂ :=
  deriv (fun w ↦ f τ (Function.update z j w)) (z j) +
    2 * π * I * ((gramMulVec G z j).im : ℂ) / (τ.im : ℂ) * f τ z

theorem jacobiRaisingOp_def {g : ℕ} (G : Matrix (Fin g) (Fin g) ℤ) (j : Fin g)
    (f : ℍ → (Fin g → ℂ) → ℂ) (τ : ℍ) (z : Fin g → ℂ) :
    jacobiRaisingOp G j f τ z =
      deriv (fun w ↦ f τ (Function.update z j w)) (z j) +
        2 * π * I * ((gramMulVec G z j).im : ℂ) / (τ.im : ℂ) * f τ z := (rfl)

/-- Evaluation of `jacobiRaisingOp` on `latticeJacobiTheta` in terms of
`latticeJacobiThetaPartial`. -/
theorem jacobiRaisingOp_latticeJacobiTheta {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (j : Fin g) (τ : ℍ) (z : Fin g → ℂ) :
    jacobiRaisingOp G j (latticeJacobiTheta G) τ z =
      latticeJacobiThetaPartial G j τ z +
        2 * π * I * ((gramMulVec G z j).im : ℂ) / (τ.im : ℂ) * latticeJacobiTheta G τ z := by
  rw [jacobiRaisingOp, (hasDerivAt_latticeJacobiTheta_update hG τ z j).deriv]

/-- Non-holomorphic imaginary-part cocycle identity underlying `jacobiRaisingOp` equivariance:
`Im(w / (c τ + d)) / Im(γ • τ) = (c τ + d) (Im w / Im τ) - c w`. -/
theorem im_div_denom_div_im_smul (γ : SL(2, ℤ)) (τ : ℍ) (w : ℂ) :
    ((w / UpperHalfPlane.denom γ τ).im : ℂ) / ((γ • τ).im : ℂ) =
      UpperHalfPlane.denom γ τ * ((w.im : ℂ) / (τ.im : ℂ)) - (γ 1 0 : ℂ) * w := by
  set d : ℂ := UpperHalfPlane.denom γ τ
  have hd_eq : d = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := ModularGroup.denom_apply γ τ
  have hnsq_ne : (Complex.normSq d : ℂ) ≠ 0 := by
    exact_mod_cast UpperHalfPlane.normSq_denom_ne_zero γ τ.im_ne_zero
  have him_ne : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_ne_zero
  have hd_re : d.re = (γ 1 0 : ℝ) * τ.re + (γ 1 1 : ℝ) := by
    rw [hd_eq]; simp [UpperHalfPlane.coe_re]
  have hd_im : d.im = (γ 1 0 : ℝ) * τ.im := by rw [hd_eq]; simp [UpperHalfPlane.coe_im]
  rw [show ((γ • τ).im : ℂ) = (τ.im : ℂ) / (Complex.normSq d : ℂ) by
      rw [ModularGroup.im_smul_eq_div_normSq]; push_cast; rfl,
    show ((w / d).im : ℂ) = ((w.im * d.re - w.re * d.im : ℝ) : ℂ) / (Complex.normSq d : ℂ) by
      rw [Complex.div_im]; push_cast; ring]
  field_simp [hnsq_ne, him_ne]
  rw [hd_re, hd_im, hd_eq]
  apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] <;> ring

/-- Elliptic lattice transformation of `jacobiRaisingOp G j f` from elliptic transformation of `f`
at index `1 / 2`: `jacobiRaisingOp G j f` satisfies the exact same elliptic transformation law. -/
theorem jacobiRaisingOp_add_lattice {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (j : Fin g) {f : ℍ → (Fin g → ℂ) → ℂ} {τ : ℍ} (hf : Differentiable ℂ (f τ))
    {mVec nVec : Fin g → ℤ}
    (hell : ∀ u : Fin g → ℂ,
      f τ (fun i ↦ u i + mVec i * (τ : ℂ) + nVec i) =
        cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ))) *
          cexp (-2 * π * I * gramBilin G u (fun i ↦ (mVec i : ℂ))) * f τ u)
    (z : Fin g → ℂ) :
    jacobiRaisingOp G j f τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) =
      cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ))) *
        cexp (-2 * π * I * gramBilin G z (fun i ↦ (mVec i : ℂ))) *
        jacobiRaisingOp G j f τ z := by
  set mC : Fin g → ℂ := fun i ↦ (mVec i : ℂ)
  set nC : Fin g → ℂ := fun i ↦ (nVec i : ℂ)
  set z' : Fin g → ℂ := fun i ↦ z i + mVec i * (τ : ℂ) + nVec i
  set C₀ : ℂ := cexp (-π * I * (τ : ℂ) * gramBilin G mC mC)
  set E_z : ℂ := cexp (-2 * π * I * gramBilin G z mC)
  have hupd_diff : ∀ (u : Fin g → ℂ) (w : ℂ), DifferentiableAt ℂ (Function.update u j) w :=
    fun u w ↦ differentiableAt_pi.mpr fun i ↦ by
      by_cases hij : i = j <;> [subst hij; skip] <;>
        simp [Function.update_self, Function.update_of_ne, *]
  have hf_deriv : HasDerivAt (fun w ↦ f τ (Function.update z j w))
      (deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) :=
    (hf.differentiableAt.comp (z j) (hupd_diff z (z j))).hasDerivAt
  have hshift_upd : ∀ w : ℂ, Function.update z' j (w + mVec j * (τ : ℂ) + nVec j) =
      fun i ↦ Function.update z j w i + mVec i * (τ : ℂ) + nVec i := by
    intro w; ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [z', *]
  have hbilin_upd : HasDerivAt (fun w ↦ -2 * π * I * gramBilin G (Function.update z j w) mC)
      (-2 * π * I * gramMulVec G mC j) (z j) := by
    set z₀ : Fin g → ℂ := Function.update z j 0
    set eⱼ : Fin g → ℂ := Pi.single j 1
    have hupd : ∀ w : ℂ, Function.update z j w = z₀ + w • eⱼ := by
      intro w; ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [z₀, eⱼ, *]
    have hej : gramBilin G eⱼ mC = gramMulVec G mC j := by
      rw [gramBilin_eq_dotProduct_gramMulVec]; simp [eⱼ]
    have hfun : (fun w ↦ -2 * π * I * gramBilin G (Function.update z j w) mC) =
        fun w ↦ -2 * π * I * (gramBilin G z₀ mC + w * gramMulVec G mC j) := by
      ext w; rw [hupd w, gramBilin_add_left, gramBilin_smul_left, hej]
    rw [hfun]
    simpa using (((hasDerivAt_id (z j)).mul_const (gramMulVec G mC j)).const_add
      (gramBilin G z₀ mC)).const_mul (-2 * π * I)
  have hexp_deriv : HasDerivAt (fun w ↦ cexp (-2 * π * I * gramBilin G (Function.update z j w) mC))
      (E_z * (-2 * π * I * gramMulVec G mC j)) (z j) := by
    simpa [E_z, Function.update_eq_self] using hbilin_upd.cexp
  have hrhs_deriv : HasDerivAt
      (fun w ↦ C₀ * cexp (-2 * π * I * gramBilin G (Function.update z j w) mC) *
        f τ (Function.update z j w))
      (C₀ * E_z * (-2 * π * I * gramMulVec G mC j) * f τ z +
        C₀ * E_z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) := by
    convert (hexp_deriv.const_mul C₀).mul hf_deriv using 1
    simp only [Function.update_eq_self]; ring
  have hlhs_comp : HasDerivAt
      (fun w ↦ f τ (Function.update z' j (w + mVec j * (τ : ℂ) + nVec j)))
      (C₀ * E_z * (-2 * π * I * gramMulVec G mC j) * f τ z +
        C₀ * E_z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) :=
    hrhs_deriv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      dsimp only; rw [hshift_upd w, hell (Function.update z j w)])
  have hderiv_z' : deriv (fun u ↦ f τ (Function.update z' j u)) (z' j) =
      C₀ * E_z * (-2 * π * I * gramMulVec G mC j) * f τ z +
        C₀ * E_z * deriv (fun w ↦ f τ (Function.update z j w)) (z j) := by
    set s : ℂ := mVec j * (τ : ℂ) + nVec j
    have htrans : HasDerivAt (fun u : ℂ ↦ u - s) 1 (z' j) := by
      simpa using (hasDerivAt_id (z' j)).sub_const s
    have hpt : z' j - s = z j := by simp [z', s, add_assoc]
    have hlhs_s : HasDerivAt (fun w ↦ f τ (Function.update z' j (w + s)))
        (C₀ * E_z * (-2 * π * I * gramMulVec G mC j) * f τ z +
          C₀ * E_z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z' j - s) := by
      rw [hpt]; simpa [s, add_assoc] using hlhs_comp
    have hcomp : HasDerivAt (fun u ↦ f τ (Function.update z' j u))
        ((C₀ * E_z * (-2 * π * I * gramMulVec G mC j) * f τ z +
          C₀ * E_z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) * 1) (z' j) :=
      (hlhs_s.comp (z' j) htrans).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp only [Function.comp_def]; rw [sub_add_cancel])
    rw [hcomp.deriv, mul_one]
  have him_shift : ((gramMulVec G z' j).im : ℂ) / (τ.im : ℂ) =
      ((gramMulVec G z j).im : ℂ) / (τ.im : ℂ) + gramMulVec G mC j := by
    have hz'_eq : z' = z + (τ : ℂ) • mC + nC := by ext i; simp [z', mC, nC, mul_comm]
    have hmv_eq : gramMulVec G z' j =
        gramMulVec G z j + (τ : ℂ) * ∑ k, (G j k : ℂ) * (mVec k : ℂ) +
          ∑ k, (G j k : ℂ) * (nVec k : ℂ) := by
      rw [hz'_eq, gramMulVec_add, gramMulVec_add, gramMulVec_smul]
      simp [gramMulVec_apply, mC, nC]
    have hn_im : (∑ k : Fin g, (G j k : ℂ) * (nVec k : ℂ)).im = 0 := by
      rw [show (∑ k : Fin g, (G j k : ℂ) * (nVec k : ℂ)) =
        ((∑ k : Fin g, (G j k : ℝ) * (nVec k : ℝ) : ℝ) : ℂ) by simp, Complex.ofReal_im]
    have hm_im : ((τ : ℂ) * ∑ k : Fin g, (G j k : ℂ) * (mVec k : ℂ)).im =
        τ.im * ∑ k : Fin g, (G j k : ℝ) * (mVec k : ℝ) := by
      rw [show (∑ k : Fin g, (G j k : ℂ) * (mVec k : ℂ)) =
        ((∑ k : Fin g, (G j k : ℝ) * (mVec k : ℝ) : ℝ) : ℂ) by simp,
        mul_comm, Complex.im_ofReal_mul, UpperHalfPlane.coe_im, mul_comm]
    have hmv_im : (gramMulVec G z' j).im =
        (gramMulVec G z j).im + τ.im * ∑ k : Fin g, (G j k : ℝ) * (mVec k : ℝ) := by
      rw [hmv_eq, Complex.add_im, Complex.add_im, hm_im, hn_im, add_zero]
    have hmC_eq : gramMulVec G mC j = ((∑ k : Fin g, (G j k : ℝ) * (mVec k : ℝ) : ℝ) : ℂ) := by
      simp [gramMulVec_apply, mC]
    have him_ne : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_ne_zero
    rw [hmv_im, hmC_eq]; push_cast; field_simp [him_ne]
  rw [jacobiRaisingOp, jacobiRaisingOp, hderiv_z', hell z]
  rw [show 2 * π * I * ((gramMulVec G z' j).im : ℂ) / (τ.im : ℂ) =
    2 * π * I * (((gramMulVec G z' j).im : ℂ) / (τ.im : ℂ)) by ring, him_shift]
  ring

/-- Modular transformation of `jacobiRaisingOp G j f` from modular transformation of `f` at index
`1 / 2`: the weight increases by `1` (`k2 ↦ k2 + 2`) whenever `(φ τ) ^ 2 = denom γ τ`. -/
theorem jacobiRaisingOp_modular_transform {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (k2 : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ) (j : Fin g) {f : ℍ → (Fin g → ℂ) → ℂ} {τ : ℍ}
    (hφ : φ τ ^ 2 = UpperHalfPlane.denom γ τ) (hf : Differentiable ℂ (f τ))
    (hmod : ∀ u : Fin g → ℂ,
      f (γ • τ) (fun i ↦ u i / UpperHalfPlane.denom γ τ) =
        φ τ ^ k2 * cexp (2 * π * I * (1 / 2 : ℂ) *
          ((γ 1 0 : ℂ) * (2 * gramQuad G u) / UpperHalfPlane.denom γ τ)) * f τ u)
    (z : Fin g → ℂ) :
    jacobiRaisingOp G j f (γ • τ) (fun i ↦ z i / UpperHalfPlane.denom γ τ) =
      φ τ ^ (k2 + 2) * cexp (2 * π * I * (1 / 2 : ℂ) *
        ((γ 1 0 : ℂ) * (2 * gramQuad G z) / UpperHalfPlane.denom γ τ)) *
        jacobiRaisingOp G j f τ z := by
  set d : ℂ := UpperHalfPlane.denom γ τ
  have hd_ne : d ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hφ_ne : φ τ ≠ 0 := fun h0 ↦ hd_ne (by rw [← hφ, h0, zero_pow two_ne_zero])
  set E_mod : (Fin g → ℂ) → ℂ := fun u ↦
    cexp (2 * π * I * (1 / 2 : ℂ) * ((γ 1 0 : ℂ) * (2 * gramQuad G u) / d))
  have hE_simp : ∀ u : Fin g → ℂ, E_mod u = cexp (2 * π * I * (γ 1 0 : ℂ) * gramQuad G u / d) :=
    fun u ↦ congrArg cexp (by ring)
  have hf_deriv : HasDerivAt (fun w ↦ f τ (Function.update z j w))
      (deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) :=
    (hf.differentiableAt.comp (z j) (differentiableAt_pi.mpr fun i ↦ by
      by_cases hij : i = j <;> [subst hij; skip] <;>
        simp [Function.update_self, Function.update_of_ne, *])).hasDerivAt
  have hE_deriv : HasDerivAt (fun w ↦ E_mod (Function.update z j w))
      (E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d)) (z j) := by
    have hq := ((hasDerivAt_gramQuad_update hG z j).const_mul (2 * π * I * (γ 1 0 : ℂ))).div_const d
    rw [show (fun w ↦ E_mod (Function.update z j w)) =
      fun w ↦ cexp (2 * π * I * (γ 1 0 : ℂ) * gramQuad G (Function.update z j w) / d) from
      funext fun _ ↦ hE_simp _]
    simpa [hE_simp z, Function.update_eq_self] using hq.cexp
  have hrhs_deriv : HasDerivAt
      (fun w ↦ φ τ ^ k2 * E_mod (Function.update z j w) * f τ (Function.update z j w))
      (φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) * f τ z +
        φ τ ^ k2 * E_mod z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) := by
    convert (hE_deriv.const_mul (φ τ ^ k2)).mul hf_deriv using 1
    simp only [Function.update_eq_self]; ring
  set z_div : Fin g → ℂ := fun i ↦ z i / d
  have hupd_div : ∀ w : ℂ, Function.update z_div j (w / d) =
      fun i ↦ Function.update z j w i / d := by
    intro w; ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [z_div, *]
  have hlhs_comp : HasDerivAt (fun w ↦ f (γ • τ) (Function.update z_div j (w / d)))
      (φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) * f τ z +
        φ τ ^ k2 * E_mod z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) (z j) :=
    hrhs_deriv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      dsimp only; rw [hupd_div w, hmod (Function.update z j w)])
  have hderiv_zdiv : deriv (fun u ↦ f (γ • τ) (Function.update z_div j u)) (z_div j) =
      d * (φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) * f τ z +
        φ τ ^ k2 * E_mod z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) := by
    have hmul_d : HasDerivAt (fun u : ℂ ↦ u * d) d (z_div j) := by
      simpa using (hasDerivAt_id (z_div j)).mul_const d
    have hlhs_at : HasDerivAt (fun w ↦ f (γ • τ) (Function.update z_div j (w / d)))
        (φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) * f τ z +
          φ τ ^ k2 * E_mod z * deriv (fun w ↦ f τ (Function.update z j w)) (z j))
        (z_div j * d) := by
      rw [show z_div j * d = z j from div_mul_cancel₀ (z j) hd_ne]
      exact hlhs_comp
    have hcongr : HasDerivAt (fun u ↦ f (γ • τ) (Function.update z_div j u))
        ((φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) * f τ z +
          φ τ ^ k2 * E_mod z * deriv (fun w ↦ f τ (Function.update z j w)) (z j)) * d)
        (z_div j) :=
      (hlhs_at.comp (z_div j) hmul_d).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [Function.comp_def]; rw [mul_div_cancel_right₀ _ hd_ne])
    rw [hcongr.deriv]; ring
  have hmv_div : gramMulVec G z_div j = gramMulVec G z j / d := by
    rw [show z_div = d⁻¹ • z by ext i; simp [z_div, div_eq_inv_mul], gramMulVec_smul]
    simp [div_eq_inv_mul]
  have hpow_add : φ τ ^ (k2 + 2) = d * φ τ ^ k2 := by
    rw [zpow_add₀ hφ_ne, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hφ, mul_comm]
  rw [jacobiRaisingOp, jacobiRaisingOp, hderiv_zdiv, hmv_div, hmod z, hpow_add]
  rw [show 2 * π * I * ((gramMulVec G z j / d).im : ℂ) / ((γ • τ).im : ℂ) =
    2 * π * I * (((gramMulVec G z j / d).im : ℂ) / ((γ • τ).im : ℂ)) by ring,
    im_div_denom_div_im_smul γ τ (gramMulVec G z j)]
  have hd_cancel : d * (φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j / d) *
      f τ z) =
      φ τ ^ k2 * E_mod z * (2 * π * I * (γ 1 0 : ℂ) * gramMulVec G z j) * f τ z := by
    field_simp [hd_ne]
  linear_combination hd_cancel

/-- Full Jacobi-group equivariance of `jacobiRaisingOp G j f`: if `f` is invariant under
`jacobiSlash` at index `1 / 2` for both `(1, mVec, nVec)` and `(γ, 0, 0)`, then
`jacobiRaisingOp G j f` is invariant under `jacobiSlash G (k2 + 2) (1 / 2) γ φ mVec nVec`. -/
theorem jacobiRaisingOp_jacobiSlash {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (k2 : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ) (mVec nVec : Fin g → ℤ) (j : Fin g)
    {f : ℍ → (Fin g → ℂ) → ℂ} {τ : ℍ}
    (hφ : φ τ ^ 2 = UpperHalfPlane.denom γ τ) (hf : Differentiable ℂ (f τ))
    (hmod_slash : ∀ u : Fin g → ℂ, jacobiSlash G k2 (1 / 2) γ φ 0 0 f τ u = f τ u)
    (hell_slash : ∀ u : Fin g → ℂ, jacobiSlash G k2 (1 / 2) 1 (fun _ ↦ 1) mVec nVec f τ u = f τ u)
    (z : Fin g → ℂ) :
    jacobiSlash G (k2 + 2) (1 / 2) γ φ mVec nVec (jacobiRaisingOp G j f) τ z =
      jacobiRaisingOp G j f τ z := by
  set d : ℂ := UpperHalfPlane.denom γ τ
  have hd_ne : d ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hφ_ne : φ τ ≠ 0 := fun h0 ↦ hd_ne (by rw [← hφ, h0, zero_pow two_ne_zero])
  have hmod : ∀ u : Fin g → ℂ,
      f (γ • τ) (fun i ↦ u i / d) =
        φ τ ^ k2 * cexp (2 * π * I * (1 / 2 : ℂ) *
          ((γ 1 0 : ℂ) * (2 * gramQuad G u) / d)) * f τ u := by
    intro u
    have hs := hmod_slash u; rw [jacobiSlash_zero_zero] at hs
    have hpow : φ τ ^ k2 * φ τ ^ (-k2) = 1 := by
      rw [← zpow_add₀ hφ_ne, add_neg_cancel, zpow_zero]
    have hexp_inv : cexp (2 * π * I * (1 / 2 : ℂ) * ((γ 1 0 : ℂ) * (2 * gramQuad G u) / d)) *
        cexp (2 * π * I * (1 / 2 : ℂ) * (-(γ 1 0 : ℂ) * (2 * gramQuad G u) / d)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    linear_combination (φ τ ^ k2 * cexp (2 * π * I * (1 / 2 : ℂ) *
      ((γ 1 0 : ℂ) * (2 * gramQuad G u) / d))) * hs -
      f (γ • τ) (fun i ↦ u i / d) * hexp_inv -
      f (γ • τ) (fun i ↦ u i / d) * cexp (2 * π * I * (1 / 2 : ℂ) *
        ((γ 1 0 : ℂ) * (2 * gramQuad G u) / d)) *
        cexp (2 * π * I * (1 / 2 : ℂ) * (-(γ 1 0 : ℂ) * (2 * gramQuad G u) / d)) * hpow
  have hell : ∀ u : Fin g → ℂ,
      f τ (fun i ↦ u i + mVec i * (τ : ℂ) + nVec i) =
        cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ))) *
          cexp (-2 * π * I * gramBilin G u (fun i ↦ (mVec i : ℂ))) * f τ u := by
    intro u
    have hs := hell_slash u; rw [jacobiSlash_one] at hs
    set mC : Fin g → ℂ := fun i ↦ (mVec i : ℂ)
    have hexp_inv : (cexp (-π * I * (τ : ℂ) * gramBilin G mC mC) *
        cexp (-2 * π * I * gramBilin G u mC)) *
        cexp (2 * π * I * (1 / 2 : ℂ) *
          (gramBilin G mC mC * (τ : ℂ) + 2 * gramBilin G mC u)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      convert Complex.exp_zero; rw [gramBilin_comm hG mC u]; ring
    linear_combination (cexp (-π * I * (τ : ℂ) * gramBilin G mC mC) *
      cexp (-2 * π * I * gramBilin G u mC)) * hs -
      f τ (fun i ↦ u i + mVec i * (τ : ℂ) + nVec i) * hexp_inv
  set z' : Fin g → ℂ := fun i ↦ z i + mVec i * (τ : ℂ) + nVec i
  have hm_step := jacobiRaisingOp_modular_transform hG k2 γ φ j hφ hf hmod z'
  have he_step := jacobiRaisingOp_add_lattice j hf hell z
  rw [jacobiSlash, show (fun i : Fin g ↦ (z i + mVec i * (τ : ℂ) + nVec i) / d) =
    fun i ↦ z' i / d by rfl, hm_step, he_step]
  set mC : Fin g → ℂ := fun i ↦ (mVec i : ℂ)
  have hpow_cancel : φ τ ^ (k2 + 2) * φ τ ^ (-(k2 + 2)) = 1 := by
    rw [← zpow_add₀ hφ_ne, add_neg_cancel, zpow_zero]
  have hexp_cancel : cexp (2 * π * I * (1 / 2 : ℂ) * ((γ 1 0 : ℂ) * (2 * gramQuad G z') / d)) *
      cexp (-π * I * (τ : ℂ) * gramBilin G mC mC) *
      cexp (-2 * π * I * gramBilin G z mC) *
      cexp (2 * π * I * (1 / 2 : ℂ) *
        (-(γ 1 0 : ℂ) * (2 * gramQuad G z') / d +
          gramBilin G mC mC * (τ : ℂ) + 2 * gramBilin G mC z)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero; rw [gramBilin_comm hG mC z]; ring
  linear_combination jacobiRaisingOp G j f τ z * hexp_cancel +
    jacobiRaisingOp G j f τ z * (cexp (2 * π * I * (1 / 2 : ℂ) *
      ((γ 1 0 : ℂ) * (2 * gramQuad G z') / d)) *
      cexp (-π * I * (τ : ℂ) * gramBilin G mC mC) *
      cexp (-2 * π * I * gramBilin G z mC) *
      cexp (2 * π * I * (1 / 2 : ℂ) *
        (-(γ 1 0 : ℂ) * (2 * gramQuad G z') / d +
          gramBilin G mC mC * (τ : ℂ) + 2 * gramBilin G mC z))) * hpow_cancel

/-- Exact `Λ_τ^g`-periodicity of the logarithmic raising ratio
`jacobiRaisingOp G j f τ z / f τ z` wherever `f τ z ≠ 0`. -/
theorem jacobiRaisingOp_div_add_lattice {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (j : Fin g) {f : ℍ → (Fin g → ℂ) → ℂ} {τ : ℍ} (hf : Differentiable ℂ (f τ))
    {mVec nVec : Fin g → ℤ}
    (hell : ∀ u : Fin g → ℂ,
      f τ (fun i ↦ u i + mVec i * (τ : ℂ) + nVec i) =
        cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ))) *
          cexp (-2 * π * I * gramBilin G u (fun i ↦ (mVec i : ℂ))) * f τ u)
    {z : Fin g → ℂ} (hfz : f τ z ≠ 0) :
    jacobiRaisingOp G j f τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) /
        f τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) =
      jacobiRaisingOp G j f τ z / f τ z := by
  have hfz' : f τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) ≠ 0 := by
    rw [hell z]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hfz
  rw [div_eq_div_iff hfz' hfz, jacobiRaisingOp_add_lattice j hf hell z, hell z]
  ring

/-- Weight-`1` (`k2 = 2`), index-`0` Jacobi-slash invariance of the ratio
`fun τ z ↦ jacobiRaisingOp G j f τ z / f τ z` wherever `f τ z ≠ 0`. -/
theorem jacobiRaisingOp_div_jacobiSlash {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ} (hG : G.IsSymm)
    (k2 : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ) (mVec nVec : Fin g → ℤ) (j : Fin g)
    {f : ℍ → (Fin g → ℂ) → ℂ} {τ : ℍ}
    (hφ : φ τ ^ 2 = UpperHalfPlane.denom γ τ) (hf : Differentiable ℂ (f τ))
    (hmod_slash : ∀ u : Fin g → ℂ, jacobiSlash G k2 (1 / 2) γ φ 0 0 f τ u = f τ u)
    (hell_slash : ∀ u : Fin g → ℂ, jacobiSlash G k2 (1 / 2) 1 (fun _ ↦ 1) mVec nVec f τ u = f τ u)
    {z : Fin g → ℂ} (hfz : f τ z ≠ 0) :
    jacobiSlash G 2 0 γ φ mVec nVec (fun τ' z' ↦ jacobiRaisingOp G j f τ' z' / f τ' z') τ z =
      jacobiRaisingOp G j f τ z / f τ z := by
  set d : ℂ := UpperHalfPlane.denom γ τ
  have hd_ne : d ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hφ_ne : φ τ ≠ 0 := fun h0 ↦ hd_ne (by rw [← hφ, h0, zero_pow two_ne_zero])
  have hraise := jacobiRaisingOp_jacobiSlash hG k2 γ φ mVec nVec j hφ hf hmod_slash hell_slash z
  set z' : Fin g → ℂ := fun i ↦ z i + mVec i * (τ : ℂ) + nVec i
  have hf_slash : jacobiSlash G k2 (1 / 2) γ φ mVec nVec f τ z = f τ z := by
    have hm := hmod_slash z'; rw [jacobiSlash_zero_zero] at hm
    have he := hell_slash z; rw [jacobiSlash_one] at he
    rw [jacobiSlash, show (fun i : Fin g ↦ (z i + mVec i * (τ : ℂ) + nVec i) / d) =
      fun i ↦ z' i / d by rfl]
    set E_m : ℂ := cexp (2 * π * I * (1 / 2 : ℂ) * (-(γ 1 0 : ℂ) * (2 * gramQuad G z') / d))
    set E_e : ℂ := cexp (2 * π * I * (1 / 2 : ℂ) *
      (gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
        2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z))
    rw [show cexp (2 * π * I * (1 / 2 : ℂ) *
      (-(γ 1 0 : ℂ) * (2 * gramQuad G z') / d +
        gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
        2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z)) = E_m * E_e by
      simp only [E_m, E_e, ← Complex.exp_add]; congr 1; ring]
    linear_combination E_e * hm + he
  rw [jacobiSlash_def] at hraise hf_slash ⊢
  set E_tot : ℂ := cexp (2 * π * I * (1 / 2 : ℂ) *
    (-(γ 1 0 : ℂ) * (2 * gramQuad G z') / d +
      gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
      2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z))
  set R_val : ℂ := jacobiRaisingOp G j f (γ • τ) (fun i ↦ (z i + mVec i * (τ : ℂ) + nVec i) / d)
  set F_val : ℂ := f (γ • τ) (fun i ↦ (z i + mVec i * (τ : ℂ) + nVec i) / d)
  rw [show cexp (2 * π * I * 0 *
    (-(γ 1 0 : ℂ) * (2 * gramQuad G (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i)) / d +
      gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ)) * (τ : ℂ) +
      2 * gramBilin G (fun i ↦ (mVec i : ℂ)) z)) = 1 by simp, mul_one]
  have hE_ne : E_tot ≠ 0 := Complex.exp_ne_zero _
  have hF_ne : F_val ≠ 0 := fun h0 ↦ hfz (by rw [← hf_slash, h0, zero_mul, zero_mul])
  rw [show φ τ ^ (-(k2 + 2)) = φ τ ^ (-k2) * φ τ ^ (-2 : ℤ) by rw [neg_add, zpow_add₀ hφ_ne]]
    at hraise
  rw [← hraise, ← hf_slash]
  have hk_ne : φ τ ^ (-k2) ≠ 0 := zpow_ne_zero (-k2) hφ_ne
  field_simp [hF_ne, hk_ne, hE_ne]

/-- Elliptic lattice transformation of `jacobiRaisingOp G j (latticeJacobiTheta G)`. -/
theorem jacobiRaisingOp_latticeJacobiTheta_add_lattice {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (j : Fin g) (τ : ℍ) (z : Fin g → ℂ)
    (mVec nVec : Fin g → ℤ) :
    jacobiRaisingOp G j (latticeJacobiTheta G) τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) =
      cexp (-π * I * (τ : ℂ) * gramBilin G (fun i ↦ (mVec i : ℂ)) (fun i ↦ (mVec i : ℂ))) *
        cexp (-2 * π * I * gramBilin G z (fun i ↦ (mVec i : ℂ))) *
        jacobiRaisingOp G j (latticeJacobiTheta G) τ z := by
  have hsymm : G.IsSymm := by ext a b; simpa using hG.isHermitian.apply a b
  exact jacobiRaisingOp_add_lattice j (differentiable_latticeJacobiTheta hG τ)
    (fun u ↦ latticeJacobiTheta_add_lattice hsymm τ u mVec nVec) z

/-- Exact `Λ_τ^g`-periodicity of
`jacobiRaisingOp G j (latticeJacobiTheta G) τ z / latticeJacobiTheta G τ z` wherever
`latticeJacobiTheta G τ z ≠ 0`. -/
theorem jacobiRaisingOp_div_latticeJacobiTheta_add_lattice {g : ℕ} {G : Matrix (Fin g) (Fin g) ℤ}
    (hG : (G.map (Int.cast : ℤ → ℝ)).PosDef) (j : Fin g) (τ : ℍ) {z : Fin g → ℂ}
    (hθ : latticeJacobiTheta G τ z ≠ 0) (mVec nVec : Fin g → ℤ) :
    jacobiRaisingOp G j (latticeJacobiTheta G) τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) /
        latticeJacobiTheta G τ (fun i ↦ z i + mVec i * (τ : ℂ) + nVec i) =
      jacobiRaisingOp G j (latticeJacobiTheta G) τ z / latticeJacobiTheta G τ z := by
  have hsymm : G.IsSymm := by ext a b; simpa using hG.isHermitian.apply a b
  exact jacobiRaisingOp_div_add_lattice j (differentiable_latticeJacobiTheta hG τ)
    (fun u ↦ latticeJacobiTheta_add_lattice hsymm τ u mVec nVec) hθ

end ModularForm
