module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.GradedWeilForm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.Tactic.LinearCombination

/-!
# Rank-4 Symplectic Monodromy, GGK Normal Forms, and Arithmetic Stabilizer Invariants

Symplectic linear algebra, non-Jordan nilpotent classification in `sp(4, K)`,
Green–Griffiths–Kerr (GGK) monodromy normal forms, exponentials, Deligne's monodromy weight
filtration, and arithmetic `G_ℤ(W)`/`U_ℤ(W)` conjugation invariants for rank-`4` weight-`3`
Calabi–Yau threefold degenerations.

## Main declarations

- `cyBasisVec`, `cyWeightFiltration`, `cyWeightFiltration_def`, `cySymplecticMatrix`,
  `cySymplecticForm`, `isWeightOrthogonal_cySymplecticForm`: standard GGK symplectic basis,
  weight filtration, and alternating form.
- `IsSymplecticMatrix`, `symplecticInv`, `IsInSymplecticLieAlgebra`, `IsMUM`,
  `sq_eq_zero_of_cube_eq_zero_of_isInSymplecticLieAlgebra`,
  `nilpotent_symplectic_four_way_classification`: symplectic group, Lie algebra, and non-Jordan
  four-way nilpotent classification in `sp(4, K)`.
- `normMonodromyLog`, `scaledNormMonodromyExp`, `normMonodromyExp`,
  `isMonodromyWeightFiltration_normMonodromyLog`, `ggk_polarization_sign_identities`,
  `IsIntegralGGKTuple`, `gradedSignMatrix`, `PreservesCyWeightFiltration`, `IsInGGKGroup`,
  `IsInGGKUnipotent`, `existsUnique_factorization_of_isInGGKGroup`,
  `existsUnique_of_isInGGKUnipotent`, `ggk_conjugation_invariants_unipotent`,
  `ggk_conjugation_invariants_full`, `erratum_gradedSignMatrix_changes_e_mod`: GGK normal forms,
  unique sign–unipotent factorization, and conjugation invariants.
-/

@[expose] public section

open Matrix

namespace AlgebraicGeometry

private theorem mem_span_triple_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c x : M} : x ∈ Submodule.span R ({a, b, c} : Set M) ↔
      ∃ c0 c1 c2 : R, c0 • a + c1 • b + c2 • c = x := by
  rw [Submodule.mem_span_insert]
  exact ⟨fun ⟨c0, _, hy, h⟩ ↦ let ⟨c1, c2, hy'⟩ := Submodule.mem_span_pair.mp hy
      ⟨c0, c1, c2, by subst h; subst hy'; abel⟩,
    fun ⟨c0, c1, c2, h⟩ ↦
      ⟨c0, c1 • b + c2 • c, Submodule.mem_span_pair.mpr ⟨c1, c2, rfl⟩, by subst h; abel⟩⟩

/-! ### 1. Standard GGK Symplectic Basis, Weight Filtration, and Symplectic Form -/
section SymplecticBasis

/-- The GGK symplectic basis vector `e_p` on `Fin 4 → R`, ordered as `(e_3, e_2, e_1, e_0)`. -/
def cyBasisVec (R : Type*) [Zero R] [One R] (p : Fin 4) : Fin 4 → R :=
  Pi.single (Fin.rev p) (1 : R)

/-- Coordinate evaluation of `cyBasisVec R p`. -/
@[simp] theorem cyBasisVec_apply (R : Type*) [Zero R] [One R] (p i : Fin 4) :
    cyBasisVec R p i = if i = Fin.rev p then 1 else 0 := by simp [cyBasisVec, Pi.single_apply]

/-- The GGK weight filtration `W_k` on `Fin 4 → R` centered at weight `3`. -/
def cyWeightFiltration (R : Type*) [CommRing R] (k : ℤ) : Submodule R (Fin 4 → R) :=
  if k < 0 then ⊥
  else if k < 2 then Submodule.span R {cyBasisVec R 0}
  else if k < 4 then Submodule.span R {cyBasisVec R 0, cyBasisVec R 1}
  else if k < 6 then Submodule.span R {cyBasisVec R 0, cyBasisVec R 1, cyBasisVec R 2}
  else ⊤

/-- Explicit piecewise definition of `cyWeightFiltration R k`. -/
theorem cyWeightFiltration_def (R : Type*) [CommRing R] (k : ℤ) :
    cyWeightFiltration R k =
      if k < 0 then ⊥
      else if k < 2 then Submodule.span R {cyBasisVec R 0}
      else if k < 4 then Submodule.span R {cyBasisVec R 0, cyBasisVec R 1}
      else if k < 6 then Submodule.span R {cyBasisVec R 0, cyBasisVec R 1, cyBasisVec R 2}
      else ⊤ := rfl

/-- Coordinate characterization of `cyWeightFiltration R k` on `Fin 4 → R`. -/
theorem mem_cyWeightFiltration_iff {R : Type*} [CommRing R] (k : ℤ) (v : Fin 4 → R) :
    v ∈ cyWeightFiltration R k ↔ (k < 0 → v = 0) ∧ (k < 2 → v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
      (k < 4 → v 0 = 0 ∧ v 1 = 0) ∧ (k < 6 → v 0 = 0) := by
  rw [cyWeightFiltration_def]; split_ifs with h0 h2 h4 h6
  · simp only [Submodule.mem_bot, h0, show k < 2 by omega, show k < 4 by omega,
      show k < 6 by omega, true_implies]
    exact ⟨fun hv ↦ ⟨hv, by simp [hv], by simp [hv], by simp [hv]⟩, fun h ↦ h.1⟩
  · simp only [h0, false_implies, true_and, h2, show k < 4 by omega, show k < 6 by omega,
      true_implies, Submodule.mem_span_singleton]
    exact ⟨by rintro ⟨c, rfl⟩; simp,
      fun ⟨⟨h0, h1, h2⟩, _, _⟩ ↦ ⟨v 3, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩⟩
  · simp only [h0, h2, false_implies, true_and, h4, show k < 6 by omega, true_implies,
      Submodule.mem_span_pair]
    exact ⟨by rintro ⟨c0, c1, rfl⟩; simp,
      fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨v 3, v 2, by ext i; fin_cases i <;> simp [h0, h1]⟩⟩
  · simp only [h0, h2, h4, false_implies, true_and, h6, true_implies, mem_span_triple_iff]
    exact ⟨by rintro ⟨c0, c1, c2, rfl⟩; simp,
      fun h0 ↦ ⟨v 3, v 2, v 1, by ext i; fin_cases i <;> simp [h0]⟩⟩
  · simp [h0, h2, h4, h6]

/-- `cyWeightFiltration R` is monotone in the weight index `k : ℤ`. -/
theorem cyWeightFiltration_mono (R : Type*) [CommRing R] : Monotone (cyWeightFiltration R) := by
  intro j k hjk v hv; rw [mem_cyWeightFiltration_iff] at hv ⊢
  exact ⟨fun _ ↦ hv.1 (by omega), fun _ ↦ hv.2.1 (by omega),
    fun _ ↦ hv.2.2.1 (by omega), fun _ ↦ hv.2.2.2 (by omega)⟩

/-- `cyWeightFiltration R k` vanishes for `k < 0`. -/
@[simp] theorem cyWeightFiltration_of_lt_zero (R : Type*) [CommRing R] {k : ℤ} (hk : k < 0) :
    cyWeightFiltration R k = ⊥ := by simp [cyWeightFiltration, hk]

/-- `cyWeightFiltration R k` is the whole module for `6 ≤ k`. -/
@[simp] theorem cyWeightFiltration_of_six_le (R : Type*) [CommRing R] {k : ℤ} (hk : 6 ≤ k) :
    cyWeightFiltration R k = ⊤ := by
  simp [cyWeightFiltration, show ¬ k < 0 by omega, show ¬ k < 2 by omega,
    show ¬ k < 4 by omega, show ¬ k < 6 by omega]

/-- The standard anti-diagonal rank-`4` symplectic Gram matrix (`⟨e_3, e_0⟩ = ⟨e_2, e_1⟩ = 1`). -/
def cySymplecticMatrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦
    match i.val, j.val with | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => -1 | _, _ => 0

/-- Explicit matrix-entry formula for `cySymplecticMatrix R`. -/
theorem cySymplecticMatrix_def (R : Type*) [Ring R] :
    cySymplecticMatrix R = Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => -1 | _, _ => 0 := rfl

/-- `cySymplecticMatrix R` is skew-symmetric: `Jᵀ = -J`. -/
@[simp] theorem cySymplecticMatrix_transpose (R : Type*) [Ring R] :
    (cySymplecticMatrix R)ᵀ = -cySymplecticMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cySymplecticMatrix]

/-- `cySymplecticMatrix R` satisfies `J * J = -1`. -/
@[simp] theorem cySymplecticMatrix_sq (R : Type*) [Ring R] :
    cySymplecticMatrix R * cySymplecticMatrix R = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix]

/-- Mapping entries of `cySymplecticMatrix R` along a ring homomorphism `f : R →+* S`. -/
@[simp] theorem map_cySymplecticMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (cySymplecticMatrix R).map f = cySymplecticMatrix S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cySymplecticMatrix]

/-- `cySymplecticMatrix R` has determinant `1`. -/
@[simp] theorem cySymplecticMatrix_det (R : Type*) [CommRing R] :
    (cySymplecticMatrix R).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [cySymplecticMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring

/-- The standard rank-`4` GGK symplectic bilinear form on `Fin 4 → R`. -/
def cySymplecticForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin 4 → R) :=
  Matrix.toBilin' (cySymplecticMatrix R)

/-- Explicit coordinate pairing formula for `cySymplecticForm R`. -/
@[simp] theorem cySymplecticForm_apply {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    cySymplecticForm R u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [cySymplecticForm, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec,
    Fin.sum_univ_four, cySymplecticMatrix]; ring

/-- Pairing `cySymplecticForm R (cyBasisVec R 3) (cyBasisVec R 0) = 1`. -/
theorem cySymplecticForm_basisVec_three_zero (R : Type*) [CommRing R] :
    cySymplecticForm R (cyBasisVec R 3) (cyBasisVec R 0) = 1 := by simp

/-- Pairing `cySymplecticForm R (cyBasisVec R 2) (cyBasisVec R 1) = 1`. -/
theorem cySymplecticForm_basisVec_two_one (R : Type*) [CommRing R] :
    cySymplecticForm R (cyBasisVec R 2) (cyBasisVec R 1) = 1 := by simp

/-- `cySymplecticForm R` is alternating. -/
theorem isAlt_cySymplecticForm (R : Type*) [CommRing R] : (cySymplecticForm R).IsAlt :=
  fun _ ↦ by simp; ring

/-- `cySymplecticForm R` is skew-symmetric. -/
theorem cySymplecticForm_skew {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    cySymplecticForm R v u = -cySymplecticForm R u v := by simp; ring

/-- `cySymplecticForm R` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_cySymplecticForm (R : Type*) [CommRing R] :
    (cySymplecticForm R).Nondegenerate := by
  have hsep : (cySymplecticForm R).SeparatingLeft := fun u hu ↦ by
    ext i; fin_cases i
    · simpa using hu (cyBasisVec R 0)
    · simpa using hu (cyBasisVec R 1)
    · simpa [neg_eq_zero] using hu (cyBasisVec R 2)
    · simpa [neg_eq_zero] using hu (cyBasisVec R 3)
  exact ⟨hsep, fun u hu ↦
    hsep u fun v ↦ by rw [← neg_eq_zero, ← cySymplecticForm_skew]; exact hu v⟩

/-- `cyWeightFiltration R k` is isotropic for `cySymplecticForm R` whenever `k < 4`. -/
theorem cySymplecticForm_eq_zero_on_W_lt_four {R : Type*} [CommRing R] {k : ℤ} (hk : k < 4)
    {u v : Fin 4 → R} (hu : u ∈ cyWeightFiltration R k) (hv : v ∈ cyWeightFiltration R k) :
    cySymplecticForm R u v = 0 := by
  rw [mem_cyWeightFiltration_iff] at hu hv
  rcases hu.2.2.1 hk with ⟨hu0, hu1⟩; rcases hv.2.2.1 hk with ⟨hv0, hv1⟩; simp [hu0, hu1, hv0, hv1]

/-- `cyWeightFiltration R 4` (`W_4 = W_5`) is non-isotropic over any nontrivial ring `R`. -/
theorem exists_mem_W_four_cySymplecticForm_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ u ∈ cyWeightFiltration R 4, ∃ v ∈ cyWeightFiltration R 4, cySymplecticForm R u v ≠ 0 :=
  ⟨cyBasisVec R 2, (mem_cyWeightFiltration_iff _ _).mpr (by simp),
    cyBasisVec R 1, (mem_cyWeightFiltration_iff _ _).mpr (by simp), by simp⟩

/-- Weight orthogonality of `cySymplecticForm R` with respect to `cyWeightFiltration R`. -/
theorem isWeightOrthogonal_cySymplecticForm (R : Type*) [CommRing R] :
    (cySymplecticForm R).IsWeightOrthogonal (cyWeightFiltration R) 3 := by
  rw [LinearMap.BilinForm.isWeightOrthogonal_iff]; intro k l hkl u hu v hv
  rw [mem_cyWeightFiltration_iff] at hu hv
  by_cases hk0 : k < 0; · simp [hu.1 hk0]
  by_cases hl0 : l < 0; · simp [hv.1 hl0]
  by_cases hk2 : k < 2
  · rcases hu.2.1 hk2 with ⟨h0, h1, h2⟩; simp [h0, h1, h2, hv.2.2.2 (by omega)]
  by_cases hk4 : k < 4
  · rcases hu.2.2.1 hk4 with ⟨hu0, hu1⟩; rcases hv.2.2.1 (by omega) with ⟨hv0, hv1⟩
    simp [hu0, hu1, hv0, hv1]
  · rcases hv.2.1 (by omega) with ⟨hv0, hv1, hv2⟩; simp [hu.2.2.2 (by omega), hv0, hv1, hv2]

end SymplecticBasis

/-! ### 2. Symplectic Group, Lie Algebra, and Non-Jordan Nilpotent Classification -/
section SymplecticGroupLie

/-- Predicate asserting `Mᵀ * J * M = J` for `J = cySymplecticMatrix R`. -/
def IsSymplecticMatrix (R : Type*) [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  Mᵀ * cySymplecticMatrix R * M = cySymplecticMatrix R

/-- Matrix-equation characterization of `IsSymplecticMatrix R M`. -/
@[simp] theorem isSymplecticMatrix_iff {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsSymplecticMatrix R M ↔ Mᵀ * cySymplecticMatrix R * M = cySymplecticMatrix R := Iff.rfl

/-- `IsSymplecticMatrix R M` iff `Matrix.toLin' M` is an isometry of `cySymplecticForm R`. -/
theorem isSymplecticMatrix_iff_isIsometry {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsSymplecticMatrix R M ↔
      TauCeti.BilinForm.IsIsometry (cySymplecticForm R) (Matrix.toLin' M) := by
  rw [isSymplecticMatrix_iff, cySymplecticForm,
    TauCeti.BilinForm.isIsometry_iff_toMatrix (Pi.basisFun R (Fin 4)),
    LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

/-- The identity matrix is symplectic. -/
theorem isSymplecticMatrix_one (R : Type*) [CommRing R] :
    IsSymplecticMatrix R (1 : Matrix (Fin 4) (Fin 4) R) := by simp [IsSymplecticMatrix]

/-- The product of two symplectic matrices is symplectic. -/
theorem IsSymplecticMatrix.mul {R : Type*} [CommRing R] {M₁ M₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : IsSymplecticMatrix R M₁) (h₂ : IsSymplecticMatrix R M₂) :
    IsSymplecticMatrix R (M₁ * M₂) := by
  rw [isSymplecticMatrix_iff, Matrix.transpose_mul]
  calc M₂ᵀ * M₁ᵀ * cySymplecticMatrix R * (M₁ * M₂)
      = M₂ᵀ * (M₁ᵀ * cySymplecticMatrix R * M₁) * M₂ := by simp only [Matrix.mul_assoc]
    _ = cySymplecticMatrix R := by rw [h₁, h₂]

/-- Explicit symplectic inverse `-J * Mᵀ * J` of a symplectic matrix `M`. -/
def symplecticInv {R : Type*} [Ring R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  -cySymplecticMatrix R * Mᵀ * cySymplecticMatrix R

/-- Explicit formula `symplecticInv M = -J * Mᵀ * J`. -/
theorem symplecticInv_def {R : Type*} [Ring R] (M : Matrix (Fin 4) (Fin 4) R) :
    symplecticInv M = -cySymplecticMatrix R * Mᵀ * cySymplecticMatrix R := rfl

/-- Left-inverse identity `symplecticInv M * M = 1` for a symplectic matrix `M`. -/
theorem IsSymplecticMatrix.symplecticInv_mul {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} (hM : IsSymplecticMatrix R M) : symplecticInv M * M = 1 := by
  rw [symplecticInv, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, cySymplecticMatrix_sq, neg_neg]

/-- Right-inverse identity `M * symplecticInv M = 1` for a symplectic matrix `M`. -/
theorem IsSymplecticMatrix.mul_symplecticInv {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} (hM : IsSymplecticMatrix R M) : M * symplecticInv M = 1 :=
  _root_.mul_eq_one_comm.mp hM.symplecticInv_mul

/-- The symplectic inverse of a symplectic matrix is symplectic. -/
theorem IsSymplecticMatrix.isSymplecticMatrix_symplecticInv {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} (hM : IsSymplecticMatrix R M) :
    IsSymplecticMatrix R (symplecticInv M) := by
  have hmul : M * (-cySymplecticMatrix R * Mᵀ * cySymplecticMatrix R) = 1 := hM.mul_symplecticInv
  rw [isSymplecticMatrix_iff]
  calc (symplecticInv M)ᵀ * cySymplecticMatrix R * symplecticInv M
      = cySymplecticMatrix R * (M * (-cySymplecticMatrix R * Mᵀ * cySymplecticMatrix R)) := by
          simp only [symplecticInv, Matrix.transpose_mul, Matrix.transpose_neg,
            Matrix.transpose_transpose, cySymplecticMatrix_transpose, neg_neg, Matrix.neg_mul,
            Matrix.mul_neg, Matrix.mul_assoc, cySymplecticMatrix_sq, Matrix.mul_one]
    _ = cySymplecticMatrix R := by rw [hmul, Matrix.mul_one]

/-- Predicate asserting `Nᵀ * J + J * N = 0` (`N ∈ sp(4, R)`). -/
def IsInSymplecticLieAlgebra (R : Type*) [CommRing R] (N : Matrix (Fin 4) (Fin 4) R) : Prop :=
  Nᵀ * cySymplecticMatrix R + cySymplecticMatrix R * N = 0

/-- Matrix-equation characterization of `IsInSymplecticLieAlgebra R N`. -/
@[simp] theorem isInSymplecticLieAlgebra_iff {R : Type*} [CommRing R]
    (N : Matrix (Fin 4) (Fin 4) R) :
    IsInSymplecticLieAlgebra R N ↔
      Nᵀ * cySymplecticMatrix R + cySymplecticMatrix R * N = 0 := Iff.rfl

/-- `IsInSymplecticLieAlgebra R N` iff `Matrix.toLin' N` is an infinitesimal isometry of
`cySymplecticForm R`. -/
theorem isInSymplecticLieAlgebra_iff_isInfinitesimalIsometry {R : Type*} [CommRing R]
    (N : Matrix (Fin 4) (Fin 4) R) :
    IsInSymplecticLieAlgebra R N ↔
      (cySymplecticForm R).IsInfinitesimalIsometry (Matrix.toLin' N) := by
  rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
  have heval : ∀ u v : Fin 4 → R,
      cySymplecticForm R (Matrix.toLin' N u) v + cySymplecticForm R u (Matrix.toLin' N v) =
        dotProduct u ((Nᵀ * cySymplecticMatrix R + cySymplecticMatrix R * N) *ᵥ v) := fun u v ↦ by
    rw [cySymplecticForm, Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec]
  refine ⟨fun hN u v ↦ by rw [heval, hN, Matrix.zero_mulVec, dotProduct_zero], fun hN ↦ ?_⟩
  ext i j; have hij := hN (Pi.single i 1) (Pi.single j 1)
  rw [heval, Matrix.mulVec_single_one] at hij; simpa [dotProduct_single] using hij

/-- The zero matrix lies in `sp(4, R)`. -/
theorem isInSymplecticLieAlgebra_zero (R : Type*) [CommRing R] :
    IsInSymplecticLieAlgebra R (0 : Matrix (Fin 4) (Fin 4) R) := by simp [IsInSymplecticLieAlgebra]

/-- `sp(4, R)` is closed under addition. -/
theorem IsInSymplecticLieAlgebra.add {R : Type*} [CommRing R] {N₁ N₂ : Matrix (Fin 4) (Fin 4) R}
    (h₁ : IsInSymplecticLieAlgebra R N₁) (h₂ : IsInSymplecticLieAlgebra R N₂) :
    IsInSymplecticLieAlgebra R (N₁ + N₂) := by
  rw [isInSymplecticLieAlgebra_iff, Matrix.transpose_add, add_mul, mul_add,
    add_add_add_comm, h₁, h₂, add_zero]

/-- `sp(4, R)` is closed under scalar multiplication. -/
theorem IsInSymplecticLieAlgebra.smul {R : Type*} [CommRing R] (c : R)
    {N : Matrix (Fin 4) (Fin 4) R} (hN : IsInSymplecticLieAlgebra R N) :
    IsInSymplecticLieAlgebra R (c • N) := by
  rw [isInSymplecticLieAlgebra_iff, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_add, hN, smul_zero]

/-- Adjoint conjugation by a symplectic matrix preserves `sp(4, R)`. -/
theorem IsInSymplecticLieAlgebra.conj {R : Type*} [CommRing R] {A N : Matrix (Fin 4) (Fin 4) R}
    (hA : IsSymplecticMatrix R A) (hN : IsInSymplecticLieAlgebra R N) :
    IsInSymplecticLieAlgebra R (A * N * symplecticInv A) := by
  have h1 : Aᵀ * cySymplecticMatrix R = cySymplecticMatrix R * symplecticInv A := by
    rw [← Matrix.mul_one (Aᵀ * cySymplecticMatrix R), ← hA.mul_symplecticInv, ← Matrix.mul_assoc,
      hA]
  have h2 : cySymplecticMatrix R * A = (symplecticInv A)ᵀ * cySymplecticMatrix R := by
    rw [← Matrix.mul_one ((symplecticInv A)ᵀ * cySymplecticMatrix R), ← hA.symplecticInv_mul,
      ← Matrix.mul_assoc, hA.isSymplecticMatrix_symplecticInv]
  rw [isInSymplecticLieAlgebra_iff]
  calc (A * N * symplecticInv A)ᵀ * cySymplecticMatrix R +
        cySymplecticMatrix R * (A * N * symplecticInv A)
      = (symplecticInv A)ᵀ * (Nᵀ * (Aᵀ * cySymplecticMatrix R)) +
          (cySymplecticMatrix R * A) * (N * symplecticInv A) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (symplecticInv A)ᵀ * (Nᵀ * cySymplecticMatrix R + cySymplecticMatrix R * N) *
          symplecticInv A := by
          rw [h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]

/-- Over a field `K` with `2 ≠ 0`, every `M ∈ sp(4, K)` with `M ^ 3 = 0` satisfies `M ^ 2 = 0`
(proved directly via the alternating form `B(M² x, y)`, without Jordan normal form). -/
theorem sq_eq_zero_of_cube_eq_zero_of_isInSymplecticLieAlgebra {K : Type*} [Field K]
    [NeZero (2 : K)] {M : Matrix (Fin 4) (Fin 4) K}
    (hM : IsInSymplecticLieAlgebra K M) (h3 : M ^ 3 = 0) : M ^ 2 = 0 := by
  by_contra h2; set f := M.mulVecLin; set B := cySymplecticForm K
  have hinf : B.IsInfinitesimalIsometry f :=
    (isInSymplecticLieAlgebra_iff_isInfinitesimalIsometry M).mp hM
  have hf3 : f ^ 3 = 0 := by rw [← Matrix.mulVecLin_pow, h3, Matrix.mulVecLin_zero]
  have hf2 : f ^ 2 ≠ 0 := fun h ↦
    h2 (Matrix.mulVecLin_injective (by rw [Matrix.mulVecLin_pow, h, Matrix.mulVecLin_zero]))
  have hB2_skew : ∀ x y, B ((f ^ 2) x) y = -B ((f ^ 2) y) x := fun x y ↦ by
    rw [hinf.apply_pow_left 2 x y, neg_one_sq, one_mul, cySymplecticForm_skew]
  have hB2_self : ∀ x, B ((f ^ 2) x) x = 0 := fun x ↦
    (mul_eq_zero.mp (show (2 : K) * B ((f ^ 2) x) x = 0 by linear_combination hB2_skew x x))
      |>.resolve_left (NeZero.ne (2 : K))
  have hrank_pos : 0 < Module.finrank K (LinearMap.range (f ^ 2)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (by rwa [ne_eq, LinearMap.range_eq_bot]))
  have hrank_ne_one : Module.finrank K (LinearMap.range (f ^ 2)) ≠ 1 := fun h1 ↦ by
    obtain ⟨v, hv⟩ : ∃ v, (f ^ 2) v ≠ 0 := by
      by_contra hall; push Not at hall; exact hf2 (LinearMap.ext hall)
    have hspan : LinearMap.range (f ^ 2) = K ∙ (f ^ 2) v := (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self _ v))
      (by rw [finrank_span_singleton hv, h1])).symm
    refine hv ((nondegenerate_cySymplecticForm K).1 _ fun y ↦ ?_)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ LinearMap.mem_range_self _ y)
    have hvy0 : B ((f ^ 2) v) (y - c • v) = 0 := by
      rw [hB2_skew, map_sub, map_smul, hc, sub_self, map_zero, LinearMap.zero_apply, neg_zero]
    rw [show B ((f ^ 2) v) y = B ((f ^ 2) v) (y - c • v) + c * B ((f ^ 2) v) v by
      rw [map_sub, map_smul, smul_eq_mul]; ring, hvy0, hB2_self, mul_zero, add_zero]
  have hrange_le : LinearMap.range (f ^ 2) ≤ LinearMap.range f :=
    fun _ ⟨x, hx⟩ ↦ ⟨f x, by rw [← hx, sq, mul_apply_eq_comp]⟩
  have hle1 := Submodule.finrank_mono hrange_le
  have hle2 := Submodule.finrank_mono (show LinearMap.range f ≤ LinearMap.ker (f ^ 2) from
    fun _ ⟨x, hx⟩ ↦ by
      rw [LinearMap.mem_ker, ← hx, ← mul_apply_eq_comp, ← pow_succ, hf3, LinearMap.zero_apply])
  have hdim : Module.finrank K (LinearMap.range (f ^ 2)) +
      Module.finrank K (LinearMap.ker (f ^ 2)) = 4 := by
    have h := LinearMap.finrank_range_add_finrank_ker (f ^ 2); rwa [Module.finrank_fin_fun] at h
  have hrange_eq := Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
  have hrange3 : LinearMap.range (f ^ 3) = LinearMap.range (f ^ 2) := by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp, hrange_eq,
      ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← sq, hrange_eq]
  rw [hf3, LinearMap.range_zero] at hrange3; exact hf2 (LinearMap.range_eq_bot.mp hrange3.symm)

/-- Maximally unipotent monodromy logarithm (`MUM`) in `sp(4, R)`. -/
def IsMUM {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  IsInSymplecticLieAlgebra R M ∧ M ^ 3 ≠ 0 ∧ M ^ 4 = 0

/-- Characterization of `IsMUM M` as `M ∈ sp(4, R)`, `M ^ 3 ≠ 0`, and `M ^ 4 = 0`. -/
@[grind =] theorem isMUM_iff {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    IsMUM M ↔ IsInSymplecticLieAlgebra R M ∧ M ^ 3 ≠ 0 ∧ M ^ 4 = 0 := Iff.rfl

/-- **Four-way classification of nilpotent elements in `sp(4, K)`** over any field `K` with
`2 ≠ 0`: `0`, square-zero of rank `1`, square-zero of rank `2`, or `IsMUM`. -/
theorem nilpotent_symplectic_four_way_classification {K : Type*} [Field K] [NeZero (2 : K)]
    {M : Matrix (Fin 4) (Fin 4) K} (hM : IsInSymplecticLieAlgebra K M) (h4 : M ^ 4 = 0) :
    M = 0 ∨ (M ^ 2 = 0 ∧ Module.finrank K (LinearMap.range (Matrix.toLin' M)) = 1) ∨
      (M ^ 2 = 0 ∧ Module.finrank K (LinearMap.range (Matrix.toLin' M)) = 2) ∨ IsMUM M := by
  by_cases h3 : M ^ 3 = 0
  · have h2 := sq_eq_zero_of_cube_eq_zero_of_isInSymplecticLieAlgebra hM h3
    set f := Matrix.toLin' M
    have hf2 : f ^ 2 = 0 := by
      dsimp only [f]; rw [Matrix.toLin'_apply', ← Matrix.mulVecLin_pow, h2, Matrix.mulVecLin_zero]
    have hmono := Submodule.finrank_mono (show LinearMap.range f ≤ LinearMap.ker f from
      fun _ ⟨x, hx⟩ ↦ by
        rw [LinearMap.mem_ker, ← hx, ← mul_apply_eq_comp, ← sq, hf2, LinearMap.zero_apply])
    have hdim : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) = 4 := by
      have h := LinearMap.finrank_range_add_finrank_ker f; rwa [Module.finrank_fin_fun] at h
    by_cases hr0 : Module.finrank K (LinearMap.range f) = 0
    · left; exact Matrix.toLin'.injective
        (by rw [map_zero]; exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0))
    · by_cases hr1 : Module.finrank K (LinearMap.range f) = 1
      · exact Or.inr (Or.inl ⟨h2, hr1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hM, h3, h4⟩))

end SymplecticGroupLie

/-! ### 3. GGK Normalized Monodromy, Exponentials, Integrality, `G_ℤ(W)`, and Invariants -/
section GGKNormalForm

/-- The GGK normalized strictly lower-triangular monodromy logarithm `N(a, b, e, f) ∈ sp(4, R)`. -/
def normMonodromyLog {R : Type*} [Ring R] (a b e f : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 1, 0 => a | 2, 0 => e | 2, 1 => b | 3, 0 => f | 3, 1 => e | 3, 2 => -a | _, _ => 0

/-- Explicit matrix-entry formula for `normMonodromyLog a b e f`. -/
theorem normMonodromyLog_def {R : Type*} [Ring R] (a b e f : R) :
    normMonodromyLog a b e f = Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
      | 1, 0 => a | 2, 0 => e | 2, 1 => b | 3, 0 => f | 3, 1 => e | 3, 2 => -a | _, _ => 0 := rfl

/-- Mapping entries of `normMonodromyLog` along a ring homomorphism `φ : R →+* S`. -/
@[simp] theorem map_normMonodromyLog {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (a b e f : R) :
    (normMonodromyLog a b e f).map φ = normMonodromyLog (φ a) (φ b) (φ e) (φ f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [normMonodromyLog]

/-- Every `normMonodromyLog a b e f` lies in `sp(4, R)`. -/
theorem isInSymplecticLieAlgebra_normMonodromyLog {R : Type*} [CommRing R] (a b e f : R) :
    IsInSymplecticLieAlgebra R (normMonodromyLog a b e f) := by
  rw [isInSymplecticLieAlgebra_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, normMonodromyLog, cySymplecticMatrix, Function.swap]

/-- Uniqueness of the GGK normal form among strictly lower-triangular matrices in `sp(4, R)`. -/
theorem eq_normMonodromyLog_of_strictlyLowerTriangular {R : Type*} [CommRing R]
    {N : Matrix (Fin 4) (Fin 4) R} (hN : IsInSymplecticLieAlgebra R N)
    (hlt : ∀ i j : Fin 4, i ≤ j → N i j = 0) :
    N = normMonodromyLog (N 1 0) (N 2 1) (N 2 0) (N 3 0) := by
  have h02 : N 3 2 + N 1 0 = 0 := by
    have h := congrFun (congrFun hN 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix] at h; linear_combination h
  have h01 : N 3 1 - N 2 0 = 0 := by
    have h := congrFun (congrFun hN 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix] at h; linear_combination h
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [normMonodromyLog]
  all_goals first | exact hlt _ _ (by decide) | rfl |
    (change N 3 1 = N 2 0; linear_combination h01) | (change N 3 2 = -N 1 0; linear_combination h02)

/-- Explicit matrix-entry formula for `normMonodromyLog a b e f ^ 2`. -/
theorem normMonodromyLog_sq {R : Type*} [CommRing R] (a b e f : R) :
    normMonodromyLog a b e f ^ 2 = Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with | 2, 0 => a * b | 3, 1 => -(a * b) | _, _ => 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, normMonodromyLog] <;> ring

/-- Explicit matrix-entry formula for `normMonodromyLog a b e f ^ 3`. -/
theorem normMonodromyLog_cube {R : Type*} [CommRing R] (a b e f : R) :
    normMonodromyLog a b e f ^ 3 = Matrix.of fun i j : Fin 4 ↦
      match i.val, j.val with | 3, 0 => -(a ^ 2 * b) | _, _ => 0 := by
  rw [pow_succ, normMonodromyLog_sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, normMonodromyLog]; ring

/-- Every `normMonodromyLog a b e f` has vanishing fourth power. -/
@[simp] theorem normMonodromyLog_pow_four {R : Type*} [CommRing R] (a b e f : R) :
    normMonodromyLog a b e f ^ 4 = 0 := by
  rw [pow_succ, normMonodromyLog_cube]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, normMonodromyLog]

/-- Over an integral domain `R`, `normMonodromyLog a b e f` is MUM iff `a ≠ 0 ∧ b ≠ 0`. -/
theorem isMUM_normMonodromyLog_iff {R : Type*} [CommRing R] [IsDomain R] (a b e f : R) :
    IsMUM (normMonodromyLog a b e f) ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [isMUM_iff]
  refine ⟨fun ⟨_, h3, _⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦
    ⟨isInSymplecticLieAlgebra_normMonodromyLog a b e f, fun h0 ↦ by
      have h30 := congrFun (congrFun h0 3) 0; rw [normMonodromyLog_cube] at h30
      simp at h30; exact h30.elim ha hb, normMonodromyLog_pow_four a b e f⟩⟩
  have hne : -(a ^ 2 * b) ≠ 0 := fun h0 ↦ h3 <| by
    rw [normMonodromyLog_cube]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0]
  rwa [neg_ne_zero, mul_ne_zero_iff, pow_ne_zero_iff (by norm_num)] at hne

/-- Scaled exponential `exp(z • N(a, b, e, f))` over any commutative `ℚ`-algebra `R`. -/
def scaledNormMonodromyExp {R : Type*} [CommRing R] [Algebra ℚ R] (z a b e f : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => z * a | 1, 1 => 1
    | 2, 0 => z * e + (algebraMap ℚ R (1 / 2)) * (z ^ 2 * a * b) | 2, 1 => z * b | 2, 2 => 1
    | 3, 0 => z * f - (algebraMap ℚ R (1 / 6)) * (z ^ 3 * a ^ 2 * b)
    | 3, 1 => z * e - (algebraMap ℚ R (1 / 2)) * (z ^ 2 * a * b)
    | 3, 2 => -(z * a) | 3, 3 => 1 | _, _ => 0

/-- Explicit matrix-entry formula for `scaledNormMonodromyExp z a b e f`. -/
theorem scaledNormMonodromyExp_def {R : Type*} [CommRing R] [Algebra ℚ R] (z a b e f : R) :
    scaledNormMonodromyExp z a b e f = Matrix.of fun i j : Fin 4 ↦ match i.val, j.val with
      | 0, 0 => 1 | 1, 0 => z * a | 1, 1 => 1
      | 2, 0 => z * e + (algebraMap ℚ R (1 / 2)) * (z ^ 2 * a * b) | 2, 1 => z * b | 2, 2 => 1
      | 3, 0 => z * f - (algebraMap ℚ R (1 / 6)) * (z ^ 3 * a ^ 2 * b)
      | 3, 1 => z * e - (algebraMap ℚ R (1 / 2)) * (z ^ 2 * a * b)
      | 3, 2 => -(z * a) | 3, 3 => 1 | _, _ => 0 := rfl

/-- Unscaled exponential `exp(N(a, b, e, f))` over any commutative `ℚ`-algebra `R`. -/
def normMonodromyExp {R : Type*} [CommRing R] [Algebra ℚ R] (a b e f : R) :
    Matrix (Fin 4) (Fin 4) R := scaledNormMonodromyExp 1 a b e f

/-- Definitional identity `normMonodromyExp a b e f = scaledNormMonodromyExp 1 a b e f`. -/
theorem normMonodromyExp_def {R : Type*} [CommRing R] [Algebra ℚ R] (a b e f : R) :
    normMonodromyExp a b e f = scaledNormMonodromyExp 1 a b e f := rfl

/-- Evaluating `scaledNormMonodromyExp` at `z = 0` gives the identity matrix. -/
@[simp] theorem scaledNormMonodromyExp_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a b e f : R) :
    scaledNormMonodromyExp (0 : R) a b e f = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scaledNormMonodromyExp]

/-- Evaluating `scaledNormMonodromyExp` at `z = 1` gives `normMonodromyExp`. -/
@[simp] theorem scaledNormMonodromyExp_one {R : Type*} [CommRing R] [Algebra ℚ R] (a b e f : R) :
    scaledNormMonodromyExp (1 : R) a b e f = normMonodromyExp a b e f := rfl

/-- `scaledNormMonodromyExp z a b e f` equals `IsNilpotent.exp (z • normMonodromyLog a b e f)`. -/
theorem scaledNormMonodromyExp_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R] (z a b e f : R) :
    scaledNormMonodromyExp z a b e f = IsNilpotent.exp (z • normMonodromyLog a b e f) := by
  rw [IsNilpotent.exp_eq_sum (show (z • normMonodromyLog a b e f) ^ 4 = 0 by
    rw [smul_pow, normMonodromyLog_pow_four, smul_zero])]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, one_smul, pow_zero, pow_one, smul_pow, normMonodromyLog_sq, normMonodromyLog_cube,
    show ((3 : ℕ).factorial : ℚ) = 6 by norm_num [Nat.factorial],
    show (2 : ℚ)⁻¹ = 1 / 2 by norm_num, show (6 : ℚ)⁻¹ = 1 / 6 by norm_num]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [scaledNormMonodromyExp, normMonodromyLog, Algebra.smul_def] <;> ring

/-- Linear-map compatibility of `scaledNormMonodromyExp` with `IsNilpotent.exp`. -/
theorem toLin'_scaledNormMonodromyExp_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (z a b e f : R) :
    Matrix.toLin' (scaledNormMonodromyExp z a b e f) =
      IsNilpotent.exp (z • Matrix.toLin' (normMonodromyLog a b e f)) := by
  rw [scaledNormMonodromyExp_eq_exp,
    IsNilpotent.exp_eq_sum (show (z • normMonodromyLog a b e f) ^ 4 = 0 by
      rw [smul_pow, normMonodromyLog_pow_four, smul_zero]),
    IsNilpotent.exp_eq_sum (show (z • Matrix.toLin' (normMonodromyLog a b e f)) ^ 4 = 0 by
      rw [smul_pow, Matrix.toLin'_apply', ← Matrix.mulVecLin_pow, normMonodromyLog_pow_four,
        Matrix.mulVecLin_zero, smul_zero]),
    map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← algebraMap_smul R ((k.factorial : ℚ)⁻¹), map_smul, algebraMap_smul,
      Matrix.toLin'_apply', Matrix.mulVecLin_pow, ← Matrix.toLin'_apply', map_smul]

/-- One-parameter group law for `scaledNormMonodromyExp`. -/
theorem scaledNormMonodromyExp_add {R : Type*} [CommRing R] [Algebra ℚ R] (z₁ z₂ a b e f : R) :
    scaledNormMonodromyExp (z₁ + z₂) a b e f =
      scaledNormMonodromyExp z₁ a b e f * scaledNormMonodromyExp z₂ a b e f := by
  rw [scaledNormMonodromyExp_eq_exp, scaledNormMonodromyExp_eq_exp, scaledNormMonodromyExp_eq_exp,
    add_smul]
  exact IsNilpotent.exp_add_of_commute (by simp [Commute, SemiconjBy, smul_smul, mul_comm])
    ⟨4, by rw [smul_pow, normMonodromyLog_pow_four, smul_zero]⟩
    ⟨4, by rw [smul_pow, normMonodromyLog_pow_four, smul_zero]⟩

/-- Every `scaledNormMonodromyExp z a b e f` is symplectic. -/
theorem isSymplecticMatrix_scaledNormMonodromyExp {R : Type*} [CommRing R] [Algebra ℚ R]
    (z a b e f : R) : IsSymplecticMatrix R (scaledNormMonodromyExp z a b e f) := by
  have hcomm : (scaledNormMonodromyExp z a b e f)ᵀ * cySymplecticMatrix R =
      cySymplecticMatrix R * scaledNormMonodromyExp (-z) a b e f := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, scaledNormMonodromyExp, cySymplecticMatrix,
        Function.swap] <;>
      ring
  rw [isSymplecticMatrix_iff, hcomm, Matrix.mul_assoc, ← scaledNormMonodromyExp_add,
    neg_add_cancel, scaledNormMonodromyExp_zero, Matrix.mul_one]

/-- Every `normMonodromyExp a b e f` is symplectic. -/
theorem isSymplecticMatrix_normMonodromyExp {R : Type*} [CommRing R] [Algebra ℚ R] (a b e f : R) :
    IsSymplecticMatrix R (normMonodromyExp a b e f) := isSymplecticMatrix_scaledNormMonodromyExp ..

/-- The symplectic inverse of `scaledNormMonodromyExp z a b e f` negates the parameter `z`. -/
theorem symplecticInv_scaledNormMonodromyExp {R : Type*} [CommRing R] [Algebra ℚ R]
    (z a b e f : R) :
    symplecticInv (scaledNormMonodromyExp z a b e f) = scaledNormMonodromyExp (-z) a b e f := by
  have hmul : scaledNormMonodromyExp z a b e f * scaledNormMonodromyExp (-z) a b e f = 1 := by
    rw [← scaledNormMonodromyExp_add, add_neg_cancel, scaledNormMonodromyExp_zero]
  rw [← Matrix.mul_one (symplecticInv _), ← hmul, ← Matrix.mul_assoc,
    (isSymplecticMatrix_scaledNormMonodromyExp z a b e f).symplecticInv_mul, Matrix.one_mul]

/-- When `a ≠ 0` and `b ≠ 0` over a field `K`, `cyWeightFiltration K` is Deligne's monodromy weight
filtration of `normMonodromyLog a b e f` centered at weight `3`. -/
theorem isMonodromyWeightFiltration_normMonodromyLog {K : Type*} [Field K] {a b e f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearMap.IsMonodromyWeightFiltration (Matrix.toLin' (normMonodromyLog a b e f)) 3
      (cyWeightFiltration K) := by
  set N := Matrix.toLin' (normMonodromyLog a b e f)
  have hmap : ∀ k : ℤ, ∀ x ∈ cyWeightFiltration K k, N x ∈ cyWeightFiltration K (k - 2) := by
    intro k x hx; rw [mem_cyWeightFiltration_iff] at hx ⊢
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_,
      fun _ ↦ by simp [N, Matrix.mulVec, dotProduct, normMonodromyLog]⟩
    · rcases hx.2.1 (by omega) with ⟨h0, h1, h2⟩; ext i; fin_cases i <;>
        simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normMonodromyLog, h0, h1, h2]
    · rcases hx.2.2.1 (by omega) with ⟨h0, h1⟩; refine ⟨?_, ?_, ?_⟩ <;>
        simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normMonodromyLog, h0, h1]
    · have h0 := hx.2.2.2 (by omega); refine ⟨?_, ?_⟩ <;>
        simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normMonodromyLog, h0]
  refine ⟨cyWeightFiltration_mono K, ⟨6, cyWeightFiltration_of_six_le K le_rfl⟩,
    ⟨-1, cyWeightFiltration_of_lt_zero K (by omega)⟩, hmap, fun r ↦ ?_⟩
  rw [LinearMap.bijective_monodromyGradedMap_iff]
  have hN1 : ∀ x, (N ^ 1) x = normMonodromyLog a b e f *ᵥ x := fun _ ↦ by rw [pow_one]; rfl
  have hN3 : ∀ x, (N ^ 3) x = (normMonodromyLog a b e f ^ 3) *ᵥ x := fun _ ↦ by
    dsimp only [N]; rw [Matrix.toLin'_apply', ← Matrix.mulVecLin_pow]; rfl
  match r with
  | 0 => exact ⟨fun _ _ hNx ↦ by simpa using hNx, fun y hy ↦ ⟨y, hy, by simp⟩⟩
  | 1 =>
      refine ⟨fun x hx hNx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [mem_cyWeightFiltration_iff] at hx hNx ⊢
        have hx0 := hx.2.2.2 (by omega); have hNx2 := (hNx.2.1 (by omega)).2.2; rw [hN1] at hNx2
        have hbx : b * x 1 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, normMonodromyLog, hx0] using hNx2
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega,
          fun _ ↦ ⟨hx0, (mul_eq_zero.mp hbx).resolve_left hb⟩, fun _ ↦ hx0⟩
      · rw [mem_cyWeightFiltration_iff] at hy; rcases hy.2.2.1 (by omega) with ⟨hy0, hy1⟩
        refine ⟨(b⁻¹ * y 2) • cyBasisVec K 2, (mem_cyWeightFiltration_iff _ _).mpr (by simp), ?_⟩
        rw [mem_cyWeightFiltration_iff]
        have hc : ((N ^ 1) ((b⁻¹ * y 2) • cyBasisVec K 2) - y) 0 = 0 ∧
            ((N ^ 1) ((b⁻¹ * y 2) • cyBasisVec K 2) - y) 1 = 0 ∧
            ((N ^ 1) ((b⁻¹ * y 2) • cyBasisVec K 2) - y) 2 = 0 := by
          refine ⟨by rw [Pi.sub_apply, hN1]; simp [Matrix.mulVec, dotProduct, normMonodromyLog,
              hy0], by rw [Pi.sub_apply, hN1]; simp [Matrix.mulVec, dotProduct, normMonodromyLog,
              hy1], by rw [Pi.sub_apply, hN1]; simp [Matrix.mulVec, dotProduct,
              normMonodromyLog, mul_inv_cancel_left₀ hb]⟩
        exact ⟨fun _ ↦ by omega, fun _ ↦ hc, fun _ ↦ ⟨hc.1, hc.2.1⟩, fun _ ↦ hc.1⟩
  | 2 =>
      refine ⟨fun x hx _ ↦ by rw [mem_cyWeightFiltration_iff] at hx ⊢; exact ⟨fun _ ↦ by omega,
          fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ hx.2.2.2 (by omega)⟩,
        fun y hy ↦ by
          rw [mem_cyWeightFiltration_iff] at hy; rcases hy.2.1 (by omega) with ⟨h0, h1, h2⟩
          exact ⟨0, zero_mem _, (mem_cyWeightFiltration_iff _ _).mpr ⟨fun _ ↦ by omega,
            fun _ ↦ ⟨by simp [h0], by simp [h1], by simp [h2]⟩,
            fun _ ↦ ⟨by simp [h0], by simp [h1]⟩, fun _ ↦ by simp [h0]⟩⟩⟩
  | 3 =>
      refine ⟨fun x _ hNx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [mem_cyWeightFiltration_iff] at hNx ⊢
        have h30 : -(a ^ 2 * b) * x 0 = 0 := by
          have h := congrFun (hNx.1 (by omega)) 3; rw [hN3, normMonodromyLog_cube] at h
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦
          (mul_eq_zero.mp h30).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) hb))⟩
      · rw [mem_cyWeightFiltration_iff] at hy; rcases hy.2.1 (by omega) with ⟨h0, h1, h2⟩
        have hdiff0 : (N ^ 3) (((-(a ^ 2 * b))⁻¹ * y 3) • cyBasisVec K 3) - y = 0 := by
          ext i; rw [Pi.sub_apply, hN3, normMonodromyLog_cube]; fin_cases i
          · simp [Matrix.mulVec, dotProduct, h0]
          · simp [Matrix.mulVec, dotProduct, h1]
          · simp [Matrix.mulVec, dotProduct, h2]
          · simp [Matrix.mulVec, dotProduct]; field_simp [ha, hb]; ring
        exact ⟨((-(a ^ 2 * b))⁻¹ * y 3) • cyBasisVec K 3, by simp, by rw [hdiff0]; exact zero_mem _⟩
  | r + 4 =>
      refine ⟨fun _ _ _ ↦ by
        rw [cyWeightFiltration_of_six_le K (k := (3 : ℤ) + ↑(r + 4) - 1) (by push_cast; omega)]
        exact Submodule.mem_top, fun y hy ↦ by
        rw [cyWeightFiltration_of_lt_zero K (k := (3 : ℤ) - ↑(r + 4)) (by push_cast; omega),
          Submodule.mem_bot] at hy; exact ⟨0, zero_mem _, by simp [hy]⟩⟩

/-- Identification of `LinearMap.monodromyWeightFiltration` of `normMonodromyLog a b e f` with
`cyWeightFiltration K` whenever `a ≠ 0` and `b ≠ 0`. -/
theorem monodromyWeightFiltration_normMonodromyLog {K : Type*} [Field K] {a b e f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hN : IsNilpotent (Matrix.toLin' (normMonodromyLog a b e f)))
    (k : ℤ) :
    LinearMap.monodromyWeightFiltration (Matrix.toLin' (normMonodromyLog a b e f)) hN 3 k =
      cyWeightFiltration K k :=
  (congrFun ((isMonodromyWeightFiltration_normMonodromyLog (e := e) (f := f) ha hb)
    |>.eq_monodromyWeightFiltration hN) k).symm

/-- Limiting-MHS polarization sign identities:
`i ^ 6 * ⟨e_3, N ^ 3 e_3⟩ = a ^ 2 * b` and `i ^ 4 * ⟨e_2, N e_2⟩ = b`. -/
theorem ggk_polarization_sign_identities (a b e f : ℂ) :
    Complex.I ^ 6 * cySymplecticForm ℂ (cyBasisVec ℂ 3)
        ((normMonodromyLog a b e f ^ 3) *ᵥ cyBasisVec ℂ 3) = a ^ 2 * b ∧
      Complex.I ^ 4 * cySymplecticForm ℂ (cyBasisVec ℂ 2)
        (normMonodromyLog a b e f *ᵥ cyBasisVec ℂ 2) = b := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring]; norm_num
  exact ⟨by rw [hI6, normMonodromyLog_cube]; simp [Matrix.mulVec, dotProduct],
    by rw [hI4]; simp [Matrix.mulVec, dotProduct, normMonodromyLog]⟩

/-- Integrality condition for a rational GGK tuple `(a, b, e, f)`. -/
def IsIntegralGGKTuple (a b e f : ℚ) : Prop :=
  (∃ m : ℤ, (m : ℚ) = a) ∧ (∃ m : ℤ, (m : ℚ) = b) ∧ (∃ m : ℤ, (m : ℚ) = e + a * b / 2) ∧
  (∃ m : ℤ, (m : ℚ) = e - a * b / 2) ∧ (∃ m : ℤ, (m : ℚ) = f - a ^ 2 * b / 6)

/-- `IsIntegralGGKTuple a b e f` iff every entry of `normMonodromyExp a b e f` is an integer. -/
theorem isIntegralGGKTuple_iff_entries_int (a b e f : ℚ) :
    IsIntegralGGKTuple a b e f ↔
      ∀ i j : Fin 4, ∃ m : ℤ, (m : ℚ) = normMonodromyExp a b e f i j := by
  have h3 : (3 : Fin 4).val = 3 := rfl
  refine ⟨fun ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, ⟨mep, hmep⟩, ⟨mem, hmem⟩, ⟨mf, hmf⟩⟩ i j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [normMonodromyExp, scaledNormMonodromyExp,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.isValue, Fin.reduceFinMk,
      one_mul, one_pow, Algebra.algebraMap_self, RingHom.id_apply]
    all_goals
      first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨ma, hma⟩ | exact ⟨mb, hmb⟩
      | exact ⟨mep, by linarith⟩ | exact ⟨mem, by linarith⟩ | exact ⟨mf, by linarith⟩
      | exact ⟨-ma, by push_cast; linarith⟩
  · obtain ⟨ma, hma⟩ := h 1 0; obtain ⟨mb, hmb⟩ := h 2 1
    obtain ⟨mep, hmep⟩ := h 2 0; obtain ⟨mem, hmem⟩ := h 3 1; obtain ⟨mf, hmf⟩ := h 3 0
    simp only [normMonodromyExp, scaledNormMonodromyExp, Matrix.of_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3, one_mul, one_pow, Algebra.algebraMap_self,
      RingHom.id_apply] at hma hmb hmep hmem hmf
    exact ⟨⟨ma, hma⟩, ⟨mb, hmb⟩, ⟨mep, by linarith⟩, ⟨mem, by linarith⟩, ⟨mf, by linarith⟩⟩

/-- Diagonal sign matrix `diag(s3, s2, s2, s3)` acting on the GGK graded pieces. -/
def gradedSignMatrix {R : Type*} [Zero R] (s3 s2 : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal fun i : Fin 4 ↦ match i.val with | 0 => s3 | 1 => s2 | 2 => s2 | _ => s3

/-- Explicit diagonal-matrix formula for `gradedSignMatrix s3 s2`. -/
theorem gradedSignMatrix_def {R : Type*} [Zero R] (s3 s2 : R) :
    gradedSignMatrix s3 s2 =
      Matrix.diagonal fun i : Fin 4 ↦ match i.val with | 0 => s3 | 1 => s2 | 2 => s2 | _ => s3 :=
          rfl

/-- `gradedSignMatrix s3 s2` is symplectic whenever `s3 ^ 2 = 1` and `s2 ^ 2 = 1`. -/
theorem isSymplecticMatrix_gradedSignMatrix {R : Type*} [CommRing R] {s3 s2 : R}
    (hs3 : s3 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) : IsSymplecticMatrix R (gradedSignMatrix s3 s2) := by
  have hs3' : s3 * s3 = 1 := by rwa [← sq]
  have hs2' : s2 * s2 = 1 := by rwa [← sq]
  rw [isSymplecticMatrix_iff, gradedSignMatrix, Matrix.diagonal_transpose]
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [cySymplecticMatrix, hs3', hs2']

/-- Predicate asserting that `Matrix.toLin' A` preserves every step of `cyWeightFiltration R`. -/
def PreservesCyWeightFiltration (R : Type*) [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∀ k : ℤ, (cyWeightFiltration R k).map (Matrix.toLin' A) ≤ cyWeightFiltration R k

/-- `Matrix.toLin' A` preserves `cyWeightFiltration R` iff `A` is lower-triangular. -/
theorem preservesCyWeightFiltration_iff_lowerTriangular {R : Type*} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) :
    PreservesCyWeightFiltration R A ↔ ∀ i j : Fin 4, i < j → A i j = 0 := by
  refine ⟨fun hA i j hij ↦ ?_, fun hlt k _ ⟨x, hx, hxr⟩ ↦ ?_⟩
  · have hmem : ∀ p : Fin 4, cyBasisVec R p ∈ cyWeightFiltration R (2 * (p.val : ℤ)) := fun p ↦
      (mem_cyWeightFiltration_iff _ _).mpr (by fin_cases p <;> simp)
    have himage := (mem_cyWeightFiltration_iff _ _).mp
      (hA (2 * ((Fin.rev j).val : ℤ)) ⟨cyBasisVec R (Fin.rev j), hmem (Fin.rev j), rfl⟩)
    have hcol : Matrix.toLin' A (cyBasisVec R (Fin.rev j)) i = A i j := by
      change (A *ᵥ Pi.single (Fin.rev (Fin.rev j)) 1) i = A i j
      rw [Fin.rev_rev, Matrix.mulVec_single_one]; rfl
    rw [← hcol]; fin_cases i <;> fin_cases j <;> simp_all
  · subst hxr; rw [SetLike.mem_coe, mem_cyWeightFiltration_iff] at hx
    rw [mem_cyWeightFiltration_iff]
    refine ⟨fun hk ↦ by simp [hx.1 hk], fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rcases hx.2.1 hk with ⟨h0, h1, h2⟩; refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1, h2,
          hlt 0 3 (by decide), hlt 1 3 (by decide), hlt 2 3 (by decide)]
    · rcases hx.2.2.1 hk with ⟨h0, h1⟩; refine ⟨?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1,
          hlt 0 2 (by decide), hlt 0 3 (by decide), hlt 1 2 (by decide), hlt 1 3 (by decide)]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx.2.2.2 hk,
        hlt 0 1 (by decide), hlt 0 2 (by decide), hlt 0 3 (by decide)]

/-- The weight-preserving symplectic group `G_R(W)`. -/
def IsInGGKGroup (R : Type*) [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Prop :=
  IsSymplecticMatrix R A ∧ PreservesCyWeightFiltration R A

/-- The lower-unitriangular subgroup `U_R(W) ≤ G_R(W)`. -/
def IsInGGKUnipotent (R : Type*) [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Prop :=
  IsInGGKGroup R A ∧ ∀ i : Fin 4, A i i = 1

/-- `gradedSignMatrix s3 s2` lies in `G_R(W)` whenever `s3 ^ 2 = 1` and `s2 ^ 2 = 1`. -/
theorem isInGGKGroup_gradedSignMatrix {R : Type*} [CommRing R] {s3 s2 : R}
    (hs3 : s3 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) : IsInGGKGroup R (gradedSignMatrix s3 s2) :=
  ⟨isSymplecticMatrix_gradedSignMatrix hs3 hs2,
    (preservesCyWeightFiltration_iff_lowerTriangular _).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [gradedSignMatrix]⟩

/-- `gradedSignMatrix s3 s2` is its own symplectic inverse when `s3 ^ 2 = 1` and `s2 ^ 2 = 1`. -/
theorem symplecticInv_gradedSignMatrix {R : Type*} [CommRing R] {s3 s2 : R}
    (hs3 : s3 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    symplecticInv (gradedSignMatrix s3 s2) = gradedSignMatrix s3 s2 := by
  have hsq : gradedSignMatrix s3 s2 * gradedSignMatrix s3 s2 = 1 := by
    rw [gradedSignMatrix, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← sq, hs3, hs2]
  rw [← Matrix.mul_one (symplecticInv _), ← hsq, ← Matrix.mul_assoc,
    (isSymplecticMatrix_gradedSignMatrix hs3 hs2).symplecticInv_mul, Matrix.one_mul]

/-- Every `A ∈ G_ℤ(W)` factors uniquely over `ℚ` as
`gradedSignMatrix s3 s2 * normMonodromyExp p q r s` with `s3, s2 ∈ {1, -1}` and
`IsIntegralGGKTuple p q r s`. -/
theorem existsUnique_factorization_of_isInGGKGroup {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsInGGKGroup ℤ A) :
    ∃! d : (ℤ × ℤ) × (ℚ × ℚ × ℚ × ℚ),
      (d.1.1 = 1 ∨ d.1.1 = -1) ∧ (d.1.2 = 1 ∨ d.1.2 = -1) ∧
      IsIntegralGGKTuple d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 ∧
      A.map (Int.castRingHom ℚ) = gradedSignMatrix (d.1.1 : ℚ) (d.1.2 : ℚ) *
        normMonodromyExp d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 := by
  have hlt := (preservesCyWeightFiltration_iff_lowerTriangular A).mp hA.2
  have hentry := fun i j ↦ congrFun (congrFun hA.1 i) j
  have h03 : A 0 0 * A 3 3 = 1 := by
    have h := hentry 0 3; simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix,
      hlt 0 3 (by decide), hlt 1 3 (by decide), hlt 2 3 (by decide)] at h; linarith
  have h12 : A 1 1 * A 2 2 = 1 := by
    have h := hentry 1 2; simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix,
      hlt 0 1 (by decide), hlt 0 2 (by decide), hlt 1 2 (by decide)] at h; linarith
  have hs3 : A 0 0 = 1 ∨ A 0 0 = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h03).imp And.left And.left
  have hs2 : A 1 1 = 1 ∨ A 1 1 = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h12).imp And.left And.left
  have hs3_eq : A 3 3 = A 0 0 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h03 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hs2_eq : A 2 2 = A 1 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h12 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have h02 : A 0 0 * A 3 2 + A 1 0 * A 2 2 = 0 := by
    have h := hentry 0 2; simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix,
      hlt 0 2 (by decide), hlt 1 2 (by decide)] at h; linarith
  have h01 : A 0 0 * A 3 1 + A 1 0 * A 2 1 - A 2 0 * A 1 1 = 0 := by
    have h := hentry 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, cySymplecticMatrix, hlt 0 1 (by decide)] at h
    linarith
  let s3 := A 0 0; let s2 := A 1 1
  let p : ℚ := ((s2 * A 1 0 : ℤ) : ℚ); let q : ℚ := ((s2 * A 2 1 : ℤ) : ℚ)
  let r : ℚ := ((s2 * A 2 0 : ℤ) : ℚ) - p * q / 2
  let s : ℚ := ((s3 * A 3 0 : ℤ) : ℚ) + p ^ 2 * q / 6
  have hs3q : (s3 : ℚ) ^ 2 = 1 := by rcases hs3 with h | h <;> simp [s3, h]
  have hs2q : (s2 : ℚ) ^ 2 = 1 := by rcases hs2 with h | h <;> simp [s2, h]
  have h02q : (s3 : ℚ) * (A 3 2 : ℚ) = -p := by
    have h : (s3 : ℚ) * (A 3 2 : ℚ) + (A 1 0 : ℚ) * (s2 : ℚ) = 0 := by
      exact_mod_cast (show s3 * A 3 2 + A 1 0 * s2 = 0 by simpa [s3, s2, hs2_eq] using h02)
    dsimp only [p]; push_cast; linarith
  have h01q : (s3 : ℚ) * (A 3 1 : ℚ) = r - 2⁻¹ * (p * q) := by
    have h : (s3 : ℚ) * (A 3 1 : ℚ) + (A 1 0 : ℚ) * (A 2 1 : ℚ) - (A 2 0 : ℚ) * (s2 : ℚ) = 0 := by
      exact_mod_cast (show s3 * A 3 1 + A 1 0 * A 2 1 - A 2 0 * s2 = 0 by simpa [s3, s2] using h01)
    dsimp only [p, q, r]; push_cast; linear_combination h + (A 1 0 : ℚ) * (A 2 1 : ℚ) * hs2q
  have hB : gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * A.map (Int.castRingHom ℚ) =
      normMonodromyExp p q r s := by
    have hs3m : (s3 : ℚ) * (s3 : ℚ) = 1 := by rwa [← sq]
    have hs2m : (s2 : ℚ) * (s2 : ℚ) = 1 := by rwa [← sq]
    ext i j; rw [gradedSignMatrix, Matrix.diagonal_mul, Matrix.map_apply, Int.coe_castRingHom]
    fin_cases i <;> fin_cases j <;>
      simp [normMonodromyExp, scaledNormMonodromyExp, hlt 0 1 (by decide), hlt 0 2 (by decide),
        hlt 0 3 (by decide), hlt 1 2 (by decide), hlt 1 3 (by decide), hlt 2 3 (by decide),
        hs3_eq, hs2_eq, h01q, h02q, hs3m, hs2m, s3, s2, p, q, r, s] <;> ring
  have hgs_sq : gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * gradedSignMatrix (s3 : ℚ) (s2 : ℚ) = 1 := by
    have h2 := (isSymplecticMatrix_gradedSignMatrix hs3q hs2q).symplecticInv_mul
    rwa [symplecticInv_gradedSignMatrix hs3q hs2q] at h2
  have hfact : A.map (Int.castRingHom ℚ) =
      gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * normMonodromyExp p q r s := by
    rw [← hB, ← Matrix.mul_assoc, hgs_sq, Matrix.one_mul]
  have hint : IsIntegralGGKTuple p q r s :=
    (isIntegralGGKTuple_iff_entries_int p q r s).mpr fun i j ↦ by
      rw [← hB, gradedSignMatrix, Matrix.diagonal_mul, Matrix.map_apply, Int.coe_castRingHom]
      fin_cases i
      · exact ⟨s3 * A 0 j, by simp⟩
      · exact ⟨s2 * A 1 j, by simp⟩
      · exact ⟨s2 * A 2 j, by simp⟩
      · exact ⟨s3 * A 3 j, by simp⟩
  refine ⟨((s3, s2), (p, q, r, s)), ⟨hs3, hs2, hint, hfact⟩, ?_⟩
  rintro ⟨⟨s3', s2'⟩, ⟨p', q', r', s'⟩⟩ ⟨_, _, _, hfact'⟩
  have hent := fun i j ↦ by
    simpa [gradedSignMatrix, Matrix.diagonal_mul] using
      congrFun (congrFun (hfact'.symm.trans hfact) i) j
  have hs3_u : s3' = s3 := by exact_mod_cast (show (s3' : ℚ) = (s3 : ℚ) by
    simpa [normMonodromyExp, scaledNormMonodromyExp] using hent 0 0)
  have hs2_u : s2' = s2 := by exact_mod_cast (show (s2' : ℚ) = (s2 : ℚ) by
    simpa [normMonodromyExp, scaledNormMonodromyExp] using hent 1 1)
  subst hs3_u; subst hs2_u
  have hs3_ne : (s3 : ℚ) ≠ 0 := by rcases hs3 with h | h <;> simp [s3, h]
  have hs2_ne : (s2 : ℚ) ≠ 0 := by rcases hs2 with h | h <;> simp [s2, h]
  have hp_u : p' = p := mul_left_cancel₀ hs2_ne
    (by simpa [normMonodromyExp, scaledNormMonodromyExp] using hent 1 0)
  have hq_u : q' = q := mul_left_cancel₀ hs2_ne
    (by simpa [normMonodromyExp, scaledNormMonodromyExp] using hent 2 1)
  have hr_u : r' = r := by
    have h := mul_left_cancel₀ hs2_ne
      (by simpa [normMonodromyExp, scaledNormMonodromyExp, hp_u, hq_u] using hent 2 0); linarith
  have hs_u : s' = s := by
    have h := mul_left_cancel₀ hs3_ne
      (by simpa [normMonodromyExp, scaledNormMonodromyExp, hp_u, hq_u] using hent 3 0); linarith
  simp [hp_u, hq_u, hr_u, hs_u]

/-- Every `A ∈ U_ℤ(W)` equals `normMonodromyExp p q r s` for a unique integral GGK tuple. -/
theorem existsUnique_of_isInGGKUnipotent {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsInGGKUnipotent ℤ A) :
    ∃! d : ℚ × ℚ × ℚ × ℚ, IsIntegralGGKTuple d.1 d.2.1 d.2.2.1 d.2.2.2 ∧
      A.map (Int.castRingHom ℚ) = normMonodromyExp d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  obtain ⟨⟨⟨s3, s2⟩, d⟩, ⟨_, _, hint, hfact⟩, huniq⟩ :=
    existsUnique_factorization_of_isInGGKGroup hA.1
  dsimp only at hint hfact
  have hs3 : s3 = 1 := by exact_mod_cast (show (s3 : ℚ) = 1 by
    simpa [gradedSignMatrix, Matrix.diagonal_mul, normMonodromyExp, scaledNormMonodromyExp,
      hA.2 0] using (congrFun (congrFun hfact 0) 0).symm)
  have hs2 : s2 = 1 := by exact_mod_cast (show (s2 : ℚ) = 1 by
    simpa [gradedSignMatrix, Matrix.diagonal_mul, normMonodromyExp, scaledNormMonodromyExp,
      hA.2 1] using (congrFun (congrFun hfact 1) 1).symm)
  have hgs1 : gradedSignMatrix (1 : ℚ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradedSignMatrix]
  rw [hs3, hs2, Int.cast_one, hgs1, Matrix.one_mul] at hfact
  exact ⟨d, ⟨hint, hfact⟩, fun d' ⟨hint', hfact'⟩ ↦ congrArg Prod.snd
    (huniq ((1, 1), d') ⟨Or.inl rfl, Or.inl rfl, hint', by simpa [hgs1] using hfact'⟩)⟩

/-- Adjoint conjugation of `normMonodromyLog a b e f` by `normMonodromyExp p q r s`. -/
theorem normMonodromyExp_conj_normMonodromyLog {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b e f p q r s : R) :
    normMonodromyExp p q r s * normMonodromyLog a b e f *
        symplecticInv (normMonodromyExp p q r s) =
      normMonodromyLog a b (e - b * p + a * q)
        (f - 2 * e * p + b * p ^ 2 - a * p * q + 2 * a * r) := by
  have hcomm : normMonodromyExp p q r s * normMonodromyLog a b e f =
      normMonodromyLog a b (e - b * p + a * q)
        (f - 2 * e * p + b * p ^ 2 - a * p * q + 2 * a * r) * normMonodromyExp p q r s := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, normMonodromyExp, scaledNormMonodromyExp,
        normMonodromyLog] <;> ring
  rw [hcomm, Matrix.mul_assoc, (isSymplecticMatrix_normMonodromyExp p q r s).mul_symplecticInv,
    Matrix.mul_one]

/-- Adjoint conjugation of `normMonodromyLog a b e f` by `gradedSignMatrix s3 s2`. -/
theorem gradedSignMatrix_conj_normMonodromyLog {R : Type*} [CommRing R]
    {s3 s2 : R} (hs3 : s3 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (a b e f : R) :
    gradedSignMatrix s3 s2 * normMonodromyLog a b e f * gradedSignMatrix s3 s2 =
      normMonodromyLog (s3 * s2 * a) b (s3 * s2 * e) f := by
  have h1 : ∀ x, s3 * x * s3 = x := fun x ↦ by linear_combination x * hs3
  have h2 : ∀ x, s2 * x * s2 = x := fun x ↦ by linear_combination x * hs2
  ext i j; rw [gradedSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [normMonodromyLog, h1, h2] <;> ring

/-- **Unipotent conjugation invariants (`U_ℤ(W)`)**. -/
theorem ggk_conjugation_invariants_unipotent {a₀ b₀ p₀ q₀ : ℤ} {e f : ℚ}
    (hN : IsIntegralGGKTuple (a₀ : ℚ) (b₀ : ℚ) e f) :
    let e' : ℚ := e - (b₀ : ℚ) * (p₀ : ℚ) + (a₀ : ℚ) * (q₀ : ℚ)
    let m : ℕ := Int.gcd a₀ b₀
    (2 ∣ a₀ * b₀ →
      ∃ eZ eZ' : ℤ, (eZ : ℚ) = e ∧ (eZ' : ℚ) = e' ∧ (eZ' : ZMod m) = (eZ : ZMod m)) ∧
    (¬ 2 ∣ a₀ * b₀ → ∃ e2Z e2Z' : ℤ, (e2Z : ℚ) = 2 * e ∧ (e2Z' : ℚ) = 2 * e' ∧
      (e2Z' : ZMod (2 * m)) = (e2Z : ZMod (2 * m))) := by
  intro e' m; obtain ⟨-, -, ⟨mep, hmep⟩, ⟨mem, hmem⟩, -⟩ := hN
  have hdvd : (m : ℤ) ∣ (a₀ * q₀ - b₀ * p₀) := dvd_sub
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left a₀ b₀) q₀)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right a₀ b₀) p₀)
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have hkq : (a₀ : ℚ) * (b₀ : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
    exact ⟨mep - k, mep - k + (a₀ * q₀ - b₀ * p₀), by push_cast; linarith, by push_cast; linarith,
      by rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd, add_zero]⟩
  · have hdvd2 : ((2 * m : ℕ) : ℤ) ∣ 2 * (a₀ * q₀ - b₀ * p₀) := by
      push_cast; exact mul_dvd_mul_left 2 hdvd
    exact ⟨mep + mem, mep + mem + 2 * (a₀ * q₀ - b₀ * p₀), by push_cast; linarith,
      by push_cast; linarith,
      by rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2, add_zero]⟩

/-- **Full `G_ℤ(W)` conjugation invariants (repaired for sign-flip erratum)**. -/
theorem ggk_conjugation_invariants_full {A : Matrix (Fin 4) (Fin 4) ℤ} (hA : IsInGGKGroup ℤ A)
    {a₀ b₀ : ℤ} {e f : ℚ} (hN : IsIntegralGGKTuple (a₀ : ℚ) (b₀ : ℚ) e f) :
    let m : ℕ := Int.gcd a₀ b₀
    ∃ (ε : ℤ) (e' f' : ℚ), (ε = 1 ∨ ε = -1) ∧
      A.map (Int.castRingHom ℚ) * normMonodromyLog (a₀ : ℚ) (b₀ : ℚ) e f *
          symplecticInv (A.map (Int.castRingHom ℚ)) =
        normMonodromyLog ((ε * a₀ : ℤ) : ℚ) (b₀ : ℚ) e' f' ∧
      (2 ∣ a₀ * b₀ → ∃ eZ eZ' : ℤ, (eZ : ℚ) = e ∧ (eZ' : ℚ) = e' ∧
        (eZ' : ZMod m) = (ε : ZMod m) * (eZ : ZMod m)) ∧
      (¬ 2 ∣ a₀ * b₀ → ∃ e2Z e2Z' : ℤ, (e2Z : ℚ) = 2 * e ∧ (e2Z' : ℚ) = 2 * e' ∧
        (e2Z' : ZMod (2 * m)) = (ε : ZMod (2 * m)) * (e2Z : ZMod (2 * m))) := by
  intro m; obtain ⟨⟨⟨s3, s2⟩, ⟨p, q, r, s⟩⟩, ⟨hs3, hs2, hintA, hfact⟩, -⟩ :=
    existsUnique_factorization_of_isInGGKGroup hA
  dsimp only at hs3 hs2 hintA hfact; obtain ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, -, -, -⟩ := hintA
  have hs3_sq : (s3 : ℚ) ^ 2 = 1 := by rcases hs3 with rfl | rfl <;> norm_num
  have hs2_sq : (s2 : ℚ) ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have hε : s3 * s2 = 1 ∨ s3 * s2 = -1 := by
    rcases hs3 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
  have hinv : symplecticInv (A.map (Int.castRingHom ℚ)) =
      symplecticInv (normMonodromyExp p q r s) * gradedSignMatrix (s3 : ℚ) (s2 : ℚ) := by
    have hsympA : IsSymplecticMatrix ℚ (A.map (Int.castRingHom ℚ)) := hfact ▸
      (isSymplecticMatrix_gradedSignMatrix hs3_sq hs2_sq).mul
        (isSymplecticMatrix_normMonodromyExp p q r s)
    have hgs_sq : gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * gradedSignMatrix (s3 : ℚ) (s2 : ℚ) = 1 := by
      have h2 := (isSymplecticMatrix_gradedSignMatrix hs3_sq hs2_sq).symplecticInv_mul
      rwa [symplecticInv_gradedSignMatrix hs3_sq hs2_sq] at h2
    have hmul : A.map (Int.castRingHom ℚ) *
        (symplecticInv (normMonodromyExp p q r s) * gradedSignMatrix (s3 : ℚ) (s2 : ℚ)) = 1 := by
      rw [hfact, Matrix.mul_assoc, ← Matrix.mul_assoc (normMonodromyExp p q r s),
        (isSymplecticMatrix_normMonodromyExp p q r s).mul_symplecticInv, Matrix.one_mul, hgs_sq]
    rw [← Matrix.mul_one (symplecticInv _), ← hmul, ← Matrix.mul_assoc, hsympA.symplecticInv_mul,
      Matrix.one_mul]
  let e1 : ℚ := e - (b₀ : ℚ) * p + (a₀ : ℚ) * q
  let f1 : ℚ := f - 2 * e * p + (b₀ : ℚ) * p ^ 2 - (a₀ : ℚ) * p * q + 2 * (a₀ : ℚ) * r
  have hconj : A.map (Int.castRingHom ℚ) * normMonodromyLog (a₀ : ℚ) (b₀ : ℚ) e f *
      symplecticInv (A.map (Int.castRingHom ℚ)) =
      normMonodromyLog (((s3 * s2) * a₀ : ℤ) : ℚ) (b₀ : ℚ) ((s3 * s2 : ℤ) * e1) f1 := by
    rw [hinv, hfact, show gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * normMonodromyExp p q r s *
        normMonodromyLog (a₀ : ℚ) (b₀ : ℚ) e f *
        (symplecticInv (normMonodromyExp p q r s) * gradedSignMatrix (s3 : ℚ) (s2 : ℚ)) =
      gradedSignMatrix (s3 : ℚ) (s2 : ℚ) * (normMonodromyExp p q r s *
        normMonodromyLog (a₀ : ℚ) (b₀ : ℚ) e f * symplecticInv (normMonodromyExp p q r s)) *
        gradedSignMatrix (s3 : ℚ) (s2 : ℚ) by simp only [Matrix.mul_assoc],
      normMonodromyExp_conj_normMonodromyLog, gradedSignMatrix_conj_normMonodromyLog hs3_sq hs2_sq]
    push_cast; rfl
  have hunip := ggk_conjugation_invariants_unipotent (p₀ := p₀) (q₀ := q₀) hN
  refine ⟨s3 * s2, (s3 * s2 : ℤ) * e1, f1, hε, hconj, fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · obtain ⟨eZ, eZ1, heZ, heZ1, hmod⟩ := hunip.1 heven
    exact ⟨eZ, (s3 * s2) * eZ1, heZ, by rw [Int.cast_mul, heZ1]; dsimp [e1]; rw [hp₀, hq₀],
      by rw [Int.cast_mul, hmod]⟩
  · obtain ⟨e2Z, e2Z1, he2Z, he2Z1, hmod⟩ := hunip.2 hodd
    exact ⟨e2Z, (s3 * s2) * e2Z1, he2Z,
      by rw [Int.cast_mul, he2Z1]; dsimp [e1]; rw [hp₀, hq₀]; ring, by rw [Int.cast_mul, hmod]⟩

/-- **Sign-flip counterexample (Erratum 1)**: `gradedSignMatrix 1 (-1) ∈ G_ℤ(W)` conjugates
`N(3, 6, 1, 9)` to `N(-3, 6, -1, 9)`, sending `[e] = 1` to `[-e] = 2 ≠ 1` in `ZMod 3`. -/
theorem erratum_gradedSignMatrix_changes_e_mod :
    IsInGGKGroup ℤ (gradedSignMatrix (1 : ℤ) (-1)) ∧ IsIntegralGGKTuple 3 6 1 9 ∧
    IsMUM (normMonodromyLog (3 : ℚ) 6 1 9) ∧
    (gradedSignMatrix (1 : ℚ) (-1)) * normMonodromyLog (3 : ℚ) 6 1 9 *
        symplecticInv (gradedSignMatrix (1 : ℚ) (-1)) = normMonodromyLog (-3 : ℚ) 6 (-1) 9 ∧
    ((-1 : ℤ) : ZMod (Int.gcd 3 6)) ≠ ((1 : ℤ) : ZMod (Int.gcd 3 6)) := by
  refine ⟨isInGGKGroup_gradedSignMatrix (by norm_num) (by norm_num),
    ⟨⟨3, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨-8, by norm_num⟩, ⟨0, by norm_num⟩⟩,
    (isMUM_normMonodromyLog_iff _ _ _ _).mpr (by norm_num), ?_, by decide⟩
  rw [symplecticInv_gradedSignMatrix (by norm_num) (by norm_num),
    gradedSignMatrix_conj_normMonodromyLog (by norm_num) (by norm_num)]; norm_num

end GGKNormalForm
end AlgebraicGeometry
