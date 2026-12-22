module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Strong Linearizations and the First Frobenius Companion Pencil

This module develops unimodular polynomial matrix equivalences, linearizations, and strong
linearizations of grade-$d$ matrix polynomials ($d \ge 1$):

1. **Unimodularity and padded diagonal form**: `MatrixPolynomial.IsUnimodular`, its unit-constant
   determinant characterization over a field `MatrixPolynomial.isUnimodular_iff_exists_unit_C`, and
   `MatrixPolynomial.diagPad`.
2. **Linearizations and strong linearizations**: `MatrixPolynomial.IsLinearization` and
   `MatrixPolynomial.IsStrongLinearization`, together with invariance under strict equivalence
   (`MatrixPolynomial.IsLinearization.of_strictEquiv`,
   `MatrixPolynomial.IsStrongLinearization.of_strictEquiv`), scaling
   (`MatrixPolynomial.IsLinearization.scale`, `MatrixPolynomial.IsStrongLinearization.scale`), and
   reversal (`MatrixPolynomial.IsStrongLinearization.rev`).
3. **First Frobenius companion pencil**: `MatrixPolynomial.frobeniusCompanionX`,
   `MatrixPolynomial.frobeniusCompanionY`, the strong linearization theorem over arbitrary
   commutative rings (`MatrixPolynomial.isStrongLinearization_frobeniusCompanion`), and the exact
   eigenvector characterization (`MatrixPolynomial.frobeniusCompanion_mulVec_eq_zero_iff`).

## Main declarations

- `MatrixPolynomial.IsUnimodular`, `MatrixPolynomial.isUnimodular_iff_exists_unit_C`,
  `MatrixPolynomial.diagPad`, `MatrixPolynomial.IsLinearization`,
  `MatrixPolynomial.IsStrongLinearization`, `MatrixPolynomial.IsLinearization.of_strictEquiv`,
  `MatrixPolynomial.IsStrongLinearization.of_strictEquiv`,
  `MatrixPolynomial.IsLinearization.scale`, `MatrixPolynomial.IsStrongLinearization.scale`,
  `MatrixPolynomial.IsStrongLinearization.rev`.
- `MatrixPolynomial.frobeniusCompanionX`, `MatrixPolynomial.frobeniusCompanionY`,
  `MatrixPolynomial.isStrongLinearization_frobeniusCompanion`,
  `MatrixPolynomial.frobeniusCompanion_mulVec_eq_zero_iff`.

## References

* Javier Pérez, *Scaled Companion Linearizations for Coefficientwise Backward Stability*,
  arXiv:2610.20285 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Matrix

namespace MatrixPolynomial

section LinearizationDefs
variable {R : Type*} [CommRing R]

/-- A square polynomial matrix `U : Matrix m m R[X]` is unimodular if its determinant is a unit
in `R[X]`. -/
def IsUnimodular {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m R[X]) : Prop :=
  IsUnit U.det

/-- Definitional expansion of `MatrixPolynomial.IsUnimodular`. -/
theorem isUnimodular_def {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m R[X]) :
    IsUnimodular U ↔ IsUnit U.det := Iff.rfl

/-- Unimodularity is equivalent to being a unit in the matrix ring `Matrix m m R[X]`. -/
@[simp] theorem isUnimodular_iff_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m R[X]) :
    IsUnimodular U ↔ IsUnit U :=
  (Matrix.isUnit_iff_isUnit_det U).symm

/-- The identity polynomial matrix is unimodular. -/
theorem isUnimodular_one {m : Type*} [Fintype m] [DecidableEq m] :
    IsUnimodular (1 : Matrix m m R[X]) := by
  simp [IsUnimodular]

/-- Products of unimodular polynomial matrices are unimodular. -/
theorem IsUnimodular.mul {m : Type*} [Fintype m] [DecidableEq m] {U V : Matrix m m R[X]}
    (hU : IsUnimodular U) (hV : IsUnimodular V) : IsUnimodular (U * V) := by
  rw [IsUnimodular, Matrix.det_mul]; exact IsUnit.mul hU hV

/-- Constant invertible matrices embedded into `Matrix m m R[X]` are unimodular. -/
theorem isUnimodular_map_C {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m R}
    (hA : IsUnit A) : IsUnimodular (A.map Polynomial.C) := by
  rw [IsUnimodular]
  have hdet : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det (Polynomial.C : R →+* R[X]) A).symm
  rw [hdet]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).map Polynomial.C

/-- Over a field `K`, a polynomial matrix `U` is unimodular if and only if `U.det` is a nonzero
constant polynomial `Polynomial.C (c : K)` for some `c : Kˣ`. -/
theorem isUnimodular_iff_exists_unit_C {K : Type*} [Field K] {m : Type*} [Fintype m]
    [DecidableEq m] (U : Matrix m m K[X]) :
    IsUnimodular U ↔ ∃ c : Kˣ, U.det = Polynomial.C (c : K) := by
  rw [IsUnimodular, Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, hEq⟩
    obtain ⟨c, rfl⟩ := hr
    exact ⟨c, hEq.symm⟩
  · rintro ⟨c, hEq⟩
    exact ⟨c, c.isUnit, hEq.symm⟩

/-- Block-diagonal padded polynomial matrix $\mathrm{diag}(P(\lambda), I_n, \dots, I_n)$ of size
$dn \times dn$ (for $d \ge 1$). -/
noncomputable def diagPad {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) R[X] :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
    (Matrix.diagonal fun a : Fin d ↦ if a = ⟨0, hd⟩ then toPolyMatrix P else 1)

/-- Definitional expansion of `MatrixPolynomial.diagPad`. -/
theorem diagPad_def {d n : ℕ} (hd : 1 ≤ d) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    diagPad hd P =
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
        (Matrix.diagonal fun a : Fin d ↦ if a = ⟨0, hd⟩ then toPolyMatrix P else 1) := rfl

/-- Evaluating `diagPad` block `(0, 0)` recovers `toPolyMatrix P`. -/
@[simp] theorem diagPad_apply_zero_block {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    diagPad hd P (⟨0, hd⟩, i) (⟨0, hd⟩, j) = toPolyMatrix P i j := by
  simp [diagPad_def]

/-- A $dn \times dn$ pencil $L(\lambda) = \lambda X + Y$ is a linearization of a grade-$d$ matrix
polynomial $P$ ($d \ge 1$) if there exist unimodular polynomial matrices $U, V$ with
$U(\lambda) L(\lambda) V(\lambda) = \mathrm{diag}(P(\lambda), I_{(d-1)n})$. -/
def IsLinearization {d n : ℕ} (hd : 1 ≤ d) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R) : Prop :=
  ∃ U V : Matrix (Fin d × Fin n) (Fin d × Fin n) R[X],
    IsUnimodular U ∧ IsUnimodular V ∧ U * pencilToPolyMatrix X Y * V = diagPad hd P

/-- Definitional expansion of `MatrixPolynomial.IsLinearization`. -/
theorem isLinearization_def {d n : ℕ} (hd : 1 ≤ d) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R) :
    IsLinearization hd P X Y ↔
      ∃ U V : Matrix (Fin d × Fin n) (Fin d × Fin n) R[X],
        IsUnimodular U ∧ IsUnimodular V ∧ U * pencilToPolyMatrix X Y * V = diagPad hd P := Iff.rfl

/-- A linearization $L(\lambda) = \lambda X + Y$ of $P$ is strong if the reversed pencil
$\mathrm{rev}_1 L(\lambda) = \lambda Y + X$ is also a linearization of $\mathrm{rev}_d P$. -/
def IsStrongLinearization {d n : ℕ} (hd : 1 ≤ d) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R) : Prop :=
  IsLinearization hd P X Y ∧ IsLinearization hd (rev P) Y X

/-- Definitional expansion of `MatrixPolynomial.IsStrongLinearization`. -/
theorem isStrongLinearization_def {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R) :
    IsStrongLinearization hd P X Y ↔
      IsLinearization hd P X Y ∧ IsLinearization hd (rev P) Y X := Iff.rfl

/-- Strict equivalence preserves linearizations: if `A` and `B` are invertible constant matrices and
`(X, Y)` linearizes `P`, then `(A * X * B, A * Y * B)` linearizes `P`. -/
theorem IsLinearization.of_strictEquiv {d n : ℕ} {hd : 1 ≤ d}
    {P : Fin (d + 1) → Matrix (Fin n) (Fin n) R}
    {X Y A B : Matrix (Fin d × Fin n) (Fin d × Fin n) R}
    (hL : IsLinearization hd P X Y) (hA : IsUnit A) (hB : IsUnit B) :
    IsLinearization hd P (A * X * B) (A * Y * B) := by
  obtain ⟨U, V, hU, hV, hEq⟩ := hL
  obtain ⟨uA, rfl⟩ := hA
  obtain ⟨uB, rfl⟩ := hB
  let A0 : Matrix (Fin d × Fin n) (Fin d × Fin n) R := uA.val
  let B0 : Matrix (Fin d × Fin n) (Fin d × Fin n) R := uB.val
  let Ai : Matrix (Fin d × Fin n) (Fin d × Fin n) R := uA.inv
  let Bi : Matrix (Fin d × Fin n) (Fin d × Fin n) R := uB.inv
  refine ⟨U * Ai.map Polynomial.C, Bi.map Polynomial.C * V,
    hU.mul (isUnimodular_map_C uA⁻¹.isUnit), (isUnimodular_map_C uB⁻¹.isUnit).mul hV, ?_⟩
  have hpen : pencilToPolyMatrix (A0 * X * B0) (A0 * Y * B0) =
      A0.map Polynomial.C * pencilToPolyMatrix X Y * B0.map Polynomial.C := by
    simp only [pencilToPolyMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have hmul : ∀ M N : Matrix (Fin d × Fin n) (Fin d × Fin n) R,
        (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := fun M N ↦ by
      simp only [← RingHom.mapMatrix_apply, map_mul]
    simp only [hmul]
  have hAi : Ai.map Polynomial.C * A0.map Polynomial.C = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
    have hmul : Ai * A0 = 1 := uA.inv_val
    rw [hmul, map_one]
  have hBi : B0.map Polynomial.C * Bi.map Polynomial.C = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
    have hmul : B0 * Bi = 1 := uB.val_inv
    rw [hmul, map_one]
  have hmid : Ai.map Polynomial.C * pencilToPolyMatrix (A0 * X * B0) (A0 * Y * B0) *
      Bi.map Polynomial.C = pencilToPolyMatrix X Y := by
    calc
      Ai.map Polynomial.C * pencilToPolyMatrix (A0 * X * B0) (A0 * Y * B0) *
          Bi.map Polynomial.C
          = (Ai.map Polynomial.C * A0.map Polynomial.C) * pencilToPolyMatrix X Y *
              (B0.map Polynomial.C * Bi.map Polynomial.C) := by
            rw [hpen]; simp only [Matrix.mul_assoc]
      _ = pencilToPolyMatrix X Y := by rw [hAi, hBi, Matrix.one_mul, Matrix.mul_one]
  calc
    U * Ai.map Polynomial.C * pencilToPolyMatrix (A0 * X * B0) (A0 * Y * B0) *
        (Bi.map Polynomial.C * V)
        = U * (Ai.map Polynomial.C * pencilToPolyMatrix (A0 * X * B0) (A0 * Y * B0) *
            Bi.map Polynomial.C) * V := by simp only [Matrix.mul_assoc]
    _ = U * pencilToPolyMatrix X Y * V := by rw [hmid]
    _ = diagPad hd P := hEq

/-- Strict equivalence preserves strong linearizations. -/
theorem IsStrongLinearization.of_strictEquiv {d n : ℕ} {hd : 1 ≤ d}
    {P : Fin (d + 1) → Matrix (Fin n) (Fin n) R}
    {X Y A B : Matrix (Fin d × Fin n) (Fin d × Fin n) R}
    (hL : IsStrongLinearization hd P X Y) (hA : IsUnit A) (hB : IsUnit B) :
    IsStrongLinearization hd P (A * X * B) (A * Y * B) :=
  ⟨hL.1.of_strictEquiv hA hB, hL.2.of_strictEquiv hA hB⟩

/-- Reversal preserves strong linearizations: if `(X, Y)` strongly linearizes `P`, then `(Y, X)`
strongly linearizes `rev P`. -/
theorem IsStrongLinearization.rev {d n : ℕ} {hd : 1 ≤ d}
    {P : Fin (d + 1) → Matrix (Fin n) (Fin n) R}
    {X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R}
    (hL : IsStrongLinearization hd P X Y) :
    IsStrongLinearization hd (MatrixPolynomial.rev P) Y X :=
  ⟨hL.2, by simpa [rev_rev] using hL.1⟩

private noncomputable def polySubstHom (γ : R) : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C γ * Polynomial.X)

private lemma polySubstHom_C (γ c : R) : polySubstHom γ (Polynomial.C c) = Polynomial.C c := by
  simp [polySubstHom]

private lemma polySubstHom_X (γ : R) :
    polySubstHom γ Polynomial.X = Polynomial.C γ * Polynomial.X := by
  simp [polySubstHom]

private lemma map_polySubstHom_toPolyMatrix {d n : ℕ} (γ : R)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    (toPolyMatrix P).map (polySubstHom γ) = toPolyMatrix (scale 1 γ P) := by
  apply Matrix.ext; intro i j
  simp only [toPolyMatrix_def, scale_apply, one_mul, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, polySubstHom_X, polySubstHom_C]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← map_pow]; ring

/-- Scaling preserves linearizations: for units `δ, κ` and any scalar `γ` in `R`, if `(X, Y)`
linearizes `P`, then `((κ * γ) • X, κ • Y)` linearizes `scale δ γ P`. -/
theorem IsLinearization.scale {d n : ℕ} {hd : 1 ≤ d}
    {P : Fin (d + 1) → Matrix (Fin n) (Fin n) R}
    {X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R}
    {δ γ κ : R} (hL : IsLinearization hd P X Y)
    (hδ : IsUnit δ) (hκ : IsUnit κ) :
    IsLinearization hd (MatrixPolynomial.scale δ γ P) ((κ * γ) • X) (κ • Y) := by
  obtain ⟨U, V, hU, hV, hEq⟩ := hL
  obtain ⟨uδ, rfl⟩ := hδ
  obtain ⟨uκ, rfl⟩ := hκ
  let Dblk : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R) :=
    Matrix.diagonal fun a : Fin d ↦
      if a = ⟨0, hd⟩ then (uδ.val * uκ.inv) • (1 : Matrix (Fin n) (Fin n) R)
      else uκ.inv • (1 : Matrix (Fin n) (Fin n) R)
  let DinvBlk : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R) :=
    Matrix.diagonal fun a : Fin d ↦
      if a = ⟨0, hd⟩ then (uδ.inv * uκ.val) • (1 : Matrix (Fin n) (Fin n) R)
      else uκ.val • (1 : Matrix (Fin n) (Fin n) R)
  let D : Matrix (Fin d × Fin n) (Fin d × Fin n) R :=
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R Dblk
  let Dinv : Matrix (Fin d × Fin n) (Fin d × Fin n) R :=
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R DinvBlk
  have hD_mul_inv : D * Dinv = 1 := by
    change Matrix.compRingEquiv (Fin d) (Fin n) R Dblk *
      Matrix.compRingEquiv (Fin d) (Fin n) R DinvBlk = 1
    rw [← map_mul, ← map_one (Matrix.compRingEquiv (Fin d) (Fin n) R)]
    congr 1
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext; intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = ⟨0, hd⟩
      · simp only [ha, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have h1 : uδ.inv * uκ.val * (uδ.val * uκ.inv) = 1 := by
          calc
            uδ.inv * uκ.val * (uδ.val * uκ.inv) = (uδ.inv * uδ.val) * (uκ.val * uκ.inv) := by ring
            _ = 1 := by rw [uδ.inv_val, uκ.val_inv, one_mul]
        rw [h1, one_smul]
      · simp only [ha, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul, uκ.val_inv, one_smul]
    · simp [hab]
  have hD_inv_mul : Dinv * D = 1 := by
    change Matrix.compRingEquiv (Fin d) (Fin n) R DinvBlk *
      Matrix.compRingEquiv (Fin d) (Fin n) R Dblk = 1
    rw [← map_mul, ← map_one (Matrix.compRingEquiv (Fin d) (Fin n) R)]
    congr 1
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.ext; intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = ⟨0, hd⟩
      · simp only [ha, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have h1 : uδ.val * uκ.inv * (uδ.inv * uκ.val) = 1 := by
          calc
            uδ.val * uκ.inv * (uδ.inv * uκ.val) = (uδ.val * uδ.inv) * (uκ.inv * uκ.val) := by ring
            _ = 1 := by rw [uδ.val_inv, uκ.inv_val, one_mul]
        rw [h1, one_smul]
      · simp only [ha, ↓reduceIte, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul, uκ.inv_val, one_smul]
    · simp [hab]
  have hD_unit : IsUnit D := ⟨⟨D, Dinv, hD_mul_inv, hD_inv_mul⟩, rfl⟩
  let U' : Matrix (Fin d × Fin n) (Fin d × Fin n) R[X] :=
    D.map Polynomial.C * U.map (polySubstHom γ)
  let V' : Matrix (Fin d × Fin n) (Fin d × Fin n) R[X] :=
    V.map (polySubstHom γ)
  have hU'_uni : IsUnimodular U' := by
    refine (isUnimodular_map_C hD_unit).mul ?_
    rw [IsUnimodular, show (U.map (polySubstHom γ)).det = polySubstHom γ U.det from
      (RingHom.map_det (polySubstHom γ) U).symm]
    exact hU.map (polySubstHom γ)
  have hV'_uni : IsUnimodular V' := by
    rw [IsUnimodular, show (V.map (polySubstHom γ)).det = polySubstHom γ V.det from
      (RingHom.map_det (polySubstHom γ) V).symm]
    exact hV.map (polySubstHom γ)
  refine ⟨U', V', hU'_uni, hV'_uni, ?_⟩
  have hpen_sub : (pencilToPolyMatrix X Y).map (polySubstHom γ) =
      pencilToPolyMatrix (γ • X) Y := by
    apply Matrix.ext; intro p q
    simp only [pencilToPolyMatrix_def, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, polySubstHom_X, polySubstHom_C]
    ring
  have hpen_scale : pencilToPolyMatrix ((uκ.val * γ) • X) (uκ.val • Y) =
      Polynomial.C uκ.val • pencilToPolyMatrix (γ • X) Y := by
    apply Matrix.ext; intro p q
    simp only [pencilToPolyMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul]
    ring
  have hsubst_eq :
      U.map (polySubstHom γ) * pencilToPolyMatrix (γ • X) Y * V.map (polySubstHom γ) =
        (diagPad hd P).map (polySubstHom γ) := by
    rw [← hpen_sub]
    have hmul1 : (U * pencilToPolyMatrix X Y * V).map (polySubstHom γ) =
        U.map (polySubstHom γ) * (pencilToPolyMatrix X Y).map (polySubstHom γ) *
          V.map (polySubstHom γ) := by
      simp only [← RingHom.mapMatrix_apply, map_mul]
    rw [← hmul1, hEq]
  have hD_mul : D.map Polynomial.C * (Polynomial.C uκ.val • (diagPad hd P).map (polySubstHom γ)) =
      diagPad hd (MatrixPolynomial.scale uδ.val γ P) := by
    apply Matrix.ext; intro ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, diagPad_def,
      Matrix.comp_apply, D, Dblk, Matrix.diagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        by_cases ha : a = ⟨0, hd⟩
        · simp only [ha, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            have hsub := congr_fun (congr_fun (map_polySubstHom_toPolyMatrix γ P) i) j
            simp only [Matrix.map_apply] at hsub
            rw [hsub]
            simp only [toPolyMatrix_def, MatrixPolynomial.scale_apply, one_mul, Matrix.sum_apply,
              Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hκ1 : Polynomial.C uκ.inv * Polynomial.C uκ.val = 1 := by
              rw [← map_mul, uκ.inv_val, map_one]
            calc
              Polynomial.C (uδ.val * uκ.inv) *
                  (Polynomial.C uκ.val *
                    ((Polynomial.X : R[X]) ^ k.val * Polynomial.C (γ ^ k.val * P k i j)))
                  = Polynomial.C uδ.val * (Polynomial.C uκ.inv * Polynomial.C uκ.val) *
                      ((Polynomial.X : R[X]) ^ k.val * Polynomial.C (γ ^ k.val * P k i j)) := by
                    rw [map_mul]; ring
              _ = (Polynomial.X : R[X]) ^ k.val * Polynomial.C (uδ.val * γ ^ k.val * P k i j) := by
                rw [hκ1, mul_one, map_mul, map_mul, map_mul]; ring
          · intro l _ hli; simp [hli.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · simp only [ha, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, map_one, mul_one]
              rw [← map_mul, uκ.inv_val, map_one]
            · simp [hij]
          · intro l _ hli; simp [hli.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · simp only [hab, ↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp
    · intro c _ hca
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hca.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  calc
    U' * pencilToPolyMatrix ((uκ.val * γ) • X) (uκ.val • Y) * V'
        = D.map Polynomial.C *
            (Polynomial.C uκ.val •
              (U.map (polySubstHom γ) * pencilToPolyMatrix (γ • X) Y *
                V.map (polySubstHom γ))) := by
          simp only [U', V', hpen_scale, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = D.map Polynomial.C * (Polynomial.C uκ.val • (diagPad hd P).map (polySubstHom γ)) := by
          rw [hsubst_eq]
    _ = diagPad hd (MatrixPolynomial.scale uδ.val γ P) := hD_mul

/-- Scaling preserves strong linearizations. -/
theorem IsStrongLinearization.scale {d n : ℕ} {hd : 1 ≤ d}
    {P : Fin (d + 1) → Matrix (Fin n) (Fin n) R}
    {X Y : Matrix (Fin d × Fin n) (Fin d × Fin n) R}
    {δ γ κ : R} (hL : IsStrongLinearization hd P X Y)
    (hδ : IsUnit δ) (hγ : IsUnit γ) (hκ : IsUnit κ) :
    IsStrongLinearization hd (MatrixPolynomial.scale δ γ P) ((κ * γ) • X) (κ • Y) := by
  refine ⟨hL.1.scale hδ hκ, ?_⟩
  obtain ⟨uγ, rfl⟩ := hγ
  have hrev_scale :
      MatrixPolynomial.rev (MatrixPolynomial.scale δ uγ.val P) =
        MatrixPolynomial.scale (δ * uγ.val ^ d) uγ.inv (MatrixPolynomial.rev P) := by
    funext k
    simp only [MatrixPolynomial.rev_apply, MatrixPolynomial.scale_apply, Fin.val_rev]
    have hk : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hsub : d + 1 - (k.val + 1) = d - k.val := by omega
    rw [hsub]
    have hpow : uγ.val ^ (d - k.val) = uγ.val ^ d * uγ.inv ^ k.val := by
      calc
        uγ.val ^ (d - k.val)
            = uγ.val ^ (d - k.val) * (uγ.val ^ k.val * uγ.inv ^ k.val) := by
              rw [← mul_pow, uγ.val_inv, one_pow, mul_one]
        _ = uγ.val ^ (d - k.val + k.val) * uγ.inv ^ k.val := by rw [pow_add]; ring
        _ = uγ.val ^ d * uγ.inv ^ k.val := by rw [Nat.sub_add_cancel hk]
    rw [hpow, mul_assoc]
  have hY : κ • Y = ((κ * uγ.val) * uγ.inv) • Y := by
    rw [mul_assoc, uγ.val_inv, mul_one]
  rw [hrev_scale, hY]
  exact hL.2.scale (hδ.mul (uγ.isUnit.pow d)) (hκ.mul uγ.isUnit)

/-! ### First Frobenius companion pencil -/

/-- Leading block matrix $X$ of the first Frobenius companion pencil $C_P(\lambda) = \lambda X + Y$:
block $(0, 0)$ is $P_d$, diagonal blocks $(a, a)$ for $a \ge 1$ are $I_n$, and all other blocks are
zero. -/
def frobeniusCompanionX {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) R :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R
    (Matrix.diagonal fun a : Fin d ↦ if a.val = 0 then P (Fin.last d) else 1)

/-- Definitional expansion of `MatrixPolynomial.frobeniusCompanionX`. -/
theorem frobeniusCompanionX_def {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    frobeniusCompanionX P =
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R
        (Matrix.diagonal fun a : Fin d ↦ if a.val = 0 then P (Fin.last d) else 1) := rfl

/-- Constant block matrix $Y$ of the first Frobenius companion pencil
$C_P(\lambda) = \lambda X + Y$: block $(0, b)$ is $P_{d - 1 - b}$, subdiagonal blocks
$(b + 1, b)$ are $-I_n$, and other blocks are zero. -/
def frobeniusCompanionY {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) R :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R
    (Matrix.of fun a b : Fin d ↦
      if a.val = 0 then P ⟨d - 1 - b.val, by omega⟩
      else if a.val = b.val + 1 then -1
      else 0)

/-- Definitional expansion of `MatrixPolynomial.frobeniusCompanionY`. -/
theorem frobeniusCompanionY_def {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    frobeniusCompanionY P =
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R
        (Matrix.of fun a b : Fin d ↦
          if a.val = 0 then P ⟨d - 1 - b.val, by omega⟩
          else if a.val = b.val + 1 then -1
          else 0) := rfl

private noncomputable def frobHorner {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (a : Fin d) :
    Matrix (Fin n) (Fin n) R[X] :=
  ∑ j ∈ Finset.range (a.val + 1),
    (Polynomial.X : R[X]) ^ (a.val - j) • (P ⟨d - j, by omega⟩).map Polynomial.C

private lemma frobHorner_zero {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (h0 : 0 < d) :
    frobHorner P ⟨0, h0⟩ = (P (Fin.last d)).map Polynomial.C := by
  simp [frobHorner, Fin.last]

private lemma frobHorner_step {d n : ℕ} (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R)
    (a b : Fin d) (hab : a.val = b.val + 1) :
    frobHorner P a =
      (Polynomial.X : R[X]) • frobHorner P b + (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C := by
  rw [frobHorner, frobHorner, hab, Finset.sum_range_succ]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < b.val + 1 := Finset.mem_range.mp hm
    have hexp : b.val + 1 - m = (b.val - m) + 1 := by omega
    rw [hexp, pow_succ', smul_smul]
  · have h2 : d - (b.val + 1) = d - 1 - b.val := by omega
    simp [h2]

private lemma frobHorner_last_mul_X_add_P0 {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    (Polynomial.X : R[X]) • frobHorner P ⟨d - 1, by omega⟩ +
      (P ⟨0, by omega⟩).map Polynomial.C = toPolyMatrix P := by
  apply Matrix.ext; intro i j
  simp only [frobHorner, toPolyMatrix_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1]
  have hsum :
      (∑ k : Fin (d + 1), (Polynomial.X : R[X]) ^ k.val * Polynomial.C (P k i j)) =
        (∑ m ∈ Finset.range d,
          (Polynomial.X : R[X]) *
            ((Polynomial.X : R[X]) ^ (d - 1 - m) * Polynomial.C (P ⟨d - m, by omega⟩ i j))) +
        Polynomial.C (P ⟨0, by omega⟩ i j) := by
    rw [Fin.sum_univ_succAbove _ (0 : Fin (d + 1)), add_comm]
    congr 1
    · refine Finset.sum_bij (fun k _ ↦ d - 1 - k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (by omega)
      · intro k₁ _ k₂ _ h; ext; omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨⟨d - 1 - m, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        have hklt : k.val < d := k.isLt
        have hsub1 : d - 1 - (d - 1 - k.val) = k.val := by omega
        have hsub2 : d - (d - 1 - k.val) = k.val + 1 := by omega
        have hfin : (⟨d - (d - 1 - k.val), by omega⟩ : Fin (d + 1)) = k.succ := by
          ext; simp [hsub2]
        simp only [Fin.succAbove_zero, Fin.val_succ, hsub1, hfin, pow_succ']
        ring
    · simp
  rw [hsum]

private noncomputable def frobRevHorner {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (a : Fin d) :
    Matrix (Fin n) (Fin n) R[X] :=
  ∑ j ∈ Finset.range (d - a.val),
    if h : j < d + 1 then
      (Polynomial.X : R[X]) ^ (d - 1 - a.val - j) • (P ⟨j, h⟩).map Polynomial.C
    else 0

private lemma frobRevHorner_last {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    frobRevHorner P ⟨d - 1, by omega⟩ = (P ⟨0, by omega⟩).map Polynomial.C := by
  have h1 : d - (d - 1) = 1 := by omega
  simp [frobRevHorner, h1]

private lemma frobRevHorner_step {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (a b : Fin d) (hab : a.val = b.val + 1) :
    frobRevHorner P b =
      (Polynomial.X : R[X]) • frobRevHorner P a +
        (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C := by
  have hlen : d - b.val = (d - a.val) + 1 := by omega
  rw [frobRevHorner, frobRevHorner, hlen, Finset.sum_range_succ]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < d - a.val := Finset.mem_range.mp hm
    have hm_lt : m < d + 1 := by omega
    have hexp : d - 1 - b.val - m = (d - 1 - a.val - m) + 1 := by omega
    simp only [hm_lt, ↓reduceDIte]
    rw [hexp, pow_succ', smul_smul]
  · have h2 : d - a.val = d - 1 - b.val := by omega
    have hlt : d - 1 - b.val < d + 1 := by omega
    rw [h2]
    simp only [hlt, ↓reduceDIte, Nat.sub_self, pow_zero, one_smul]

private lemma frobRevHorner_zero_mul_X_add {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    (Polynomial.X : R[X]) • frobRevHorner P ⟨0, by omega⟩ +
      (P (Fin.last d)).map Polynomial.C = toPolyMatrix (rev P) := by
  apply Matrix.ext; intro i j
  simp only [frobRevHorner, toPolyMatrix_def, rev_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum, Nat.sub_zero]
  have hsum :
      (∑ k : Fin (d + 1), (Polynomial.X : R[X]) ^ k.val * Polynomial.C (P k.rev i j)) =
        (∑ m ∈ Finset.range d,
          (Polynomial.X : R[X]) *
            (if h : m < d + 1 then
              (Polynomial.X : R[X]) ^ (d - 1 - m) • (P ⟨m, h⟩).map Polynomial.C
             else 0) i j) +
        Polynomial.C (P (Fin.last d) i j) := by
    rw [Fin.sum_univ_succAbove _ (0 : Fin (d + 1)), add_comm]
    congr 1
    · refine Finset.sum_bij (fun k _ ↦ d - 1 - k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (by omega)
      · intro k₁ _ k₂ _ h; ext; omega
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        refine ⟨⟨d - 1 - m, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        have hklt : k.val < d := k.isLt
        have hlt : d - 1 - k.val < d + 1 := by omega
        have hsub : d - 1 - (d - 1 - k.val) = k.val := by omega
        have hrev : (k.succ).rev = ⟨d - 1 - k.val, hlt⟩ := by
          ext; simp [Fin.val_rev]; omega
        simp only [Fin.succAbove_zero, Fin.val_succ, hlt, ↓reduceDIte, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, hsub, hrev, pow_succ']
        ring
    · have hrev0 : (0 : Fin (d + 1)).rev = Fin.last d := by ext; simp [Fin.last]
      simp [hrev0]
  rw [hsum]

private lemma isUnimodular_comp_unit_triangular {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]))
    (hlower_or_upper :
      (∀ a b : Fin d, b < a → M a b = 0) ∨ (∀ a b : Fin d, a < b → M a b = 0))
    (hdiag : ∀ a : Fin d, M a a = 1 ∨ M a a = -1) :
    IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] M) := by
  set A := Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] M
  have hdiag_unit (a : Fin d) : IsUnit (M a a).det := by
    rcases hdiag a with h | h
    · rw [h, Matrix.det_one]; exact isUnit_one
    · rw [h, Matrix.det_neg, Matrix.det_one]
      exact (isUnit_one.neg.pow (Fintype.card (Fin n))).mul isUnit_one
  have hblock (α : Type) [LinearOrder α] [Fintype α] [DecidableEq α]
      (e : Fin d ≃ α) (hA : Matrix.BlockTriangular A (fun p ↦ e p.1)) :
      IsUnimodular A := by
    rw [IsUnimodular, hA.det_fintype]
    refine Finset.prod_induction _ (fun x : R[X] ↦ IsUnit x)
      (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k _ ↦ ?_
    let a : Fin d := e.symm k
    let e_sub : {p : Fin d × Fin n // e p.1 = k} ≃ Fin n :=
      { toFun := fun p ↦ p.val.2
        invFun := fun i ↦ ⟨(a, i), e.apply_symm_apply k⟩
        left_inv := fun ⟨⟨b, i⟩, hb⟩ ↦ by
          apply Subtype.ext
          apply Prod.ext
          · exact (e.injective (hb.trans (e.apply_symm_apply k).symm)).symm
          · rfl
        right_inv := fun _ ↦ rfl }
    have hsub : A.toSquareBlock (fun p ↦ e p.1) k = (M a a).submatrix e_sub e_sub := by
      ext ⟨⟨b₁, i₁⟩, hb₁⟩ ⟨⟨b₂, i₂⟩, hb₂⟩
      have h1 : b₁ = a := e.injective (hb₁.trans (e.apply_symm_apply k).symm)
      have h2 : b₂ = a := e.injective (hb₂.trans (e.apply_symm_apply k).symm)
      subst h1; subst h2; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdiag_unit a
  rcases hlower_or_upper with hupper | hlower
  · exact hblock (Fin d) (Equiv.refl (Fin d)) fun ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ hlt ↦ by
      simp [A, hupper a₁ a₂ hlt]
  · exact hblock (Fin d)ᵒᵈ OrderDual.toDual fun ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ hlt ↦ by
      simp [A, hlower a₁ a₂ (OrderDual.toDual_lt_toDual.mp hlt)]

private lemma isUnimodular_comp_perm {d n : ℕ} (σ : Equiv.Perm (Fin d)) :
    IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
      (Matrix.of fun a b : Fin d ↦ if σ b = a then (1 : Matrix (Fin n) (Fin n) R[X]) else 0)) := by
  let τ : Equiv.Perm (Fin d × Fin n) := σ.prodCongr (Equiv.refl (Fin n))
  have hEq :
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
        (Matrix.of fun a b : Fin d ↦ if σ b = a then (1 : Matrix (Fin n) (Fin n) R[X]) else 0) =
        (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) R[X]).submatrix τ.symm id := by
    apply Matrix.ext; intro ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.comp_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      τ, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm]
    by_cases h : σ b = a
    · have h' : σ.symm a = b := (Equiv.symm_apply_eq σ).mpr h.symm
      by_cases hij : i = j
      · subst hij; simp [h, h']
      · simp [h, h', hij]
    · have h' : σ.symm a ≠ b := fun he ↦ h ((Equiv.symm_apply_eq σ).mp he).symm
      simp [h, h']
  rw [IsUnimodular, hEq, Matrix.det_permute, Matrix.det_one, mul_one]
  exact ((Equiv.Perm.sign τ.symm).isUnit.map (Int.castRingHom R[X]))

private lemma sum_eq_add_two {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b : α) (f : α → M) (hab : a ≠ b)
    (hother : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : α, f c = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α))]
  · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton]
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hother c hc.1 hc.2

private lemma isLinearization_frobeniusCompanion {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    IsLinearization hd P (frobeniusCompanionX P) (frobeniusCompanionY P) := by
  let S : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if a.val = 0 ∧ b.val = 0 then 1
      else if a.val = 0 then frobHorner P b
      else if a = b then 1
      else 0
  let V0 : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if b.val = d - 1 then
        (Polynomial.X : R[X]) ^ (d - 1 - a.val) • (1 : Matrix (Fin n) (Fin n) R[X])
      else if a.val ≤ b.val then
        -((Polynomial.X : R[X]) ^ (b.val - a.val) • (1 : Matrix (Fin n) (Fin n) R[X]))
      else 0
  let σ : Equiv.Perm (Fin d) :=
    { toFun := fun b ↦ if h : b.val = 0 then ⟨d - 1, by omega⟩ else ⟨b.val - 1, by omega⟩
      invFun := fun a ↦ if h : a.val = d - 1 then ⟨0, by omega⟩ else ⟨a.val + 1, by omega⟩
      left_inv := fun b ↦ by
        by_cases h : b.val = 0
        · simp only [h, ↓reduceDIte]; ext; simp [h]
        · have h2 : b.val - 1 ≠ d - 1 := by omega
          simp only [h, ↓reduceDIte, h2]; ext; simp; omega
      right_inv := fun a ↦ by
        by_cases h : a.val = d - 1
        · simp only [h, ↓reduceDIte]; ext; simp [h]
        · have h2 : a.val + 1 ≠ 0 := by omega
          simp only [h, ↓reduceDIte, h2]; ext; simp }
  let Pcol : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦ if σ b = a then 1 else 0
  let Cblk : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if a.val = 0 ∧ b.val = 0 then
        (Polynomial.X : R[X]) • (P (Fin.last d)).map Polynomial.C +
          (P ⟨d - 1, by omega⟩).map Polynomial.C
      else if a.val = 0 then (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C
      else if a = b then (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])
      else if a.val = b.val + 1 then -1
      else 0
  have hCblk :
      pencilToPolyMatrix (frobeniusCompanionX P) (frobeniusCompanionY P) =
        Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] Cblk := by
    apply Matrix.ext; intro ⟨a, i⟩ ⟨b, j⟩
    simp only [pencilToPolyMatrix_def, frobeniusCompanionX_def, frobeniusCompanionY_def, Cblk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.comp_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
        subst hab
        simp [ha0]
      · have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
        simp [ha0, hb0, hab]
    · by_cases hab : a = b
      · subst hab
        simp only [ha0, ↓reduceIte, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      · by_cases hstep : a.val = b.val + 1
        · simp only [hab, hstep, ↓reduceIte]
          by_cases hij : i = j <;> simp [hij]
        · simp [ha0, hab, hstep]
  have hU_uni : IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] S) :=
    isUnimodular_comp_unit_triangular S (Or.inl fun a b hlt ↦ by
      have ha0 : a.val ≠ 0 := by omega
      have hne : a ≠ b := ne_of_gt hlt
      simp [S, ha0, hne]) fun a ↦ by
      by_cases ha : a.val = 0 <;> simp [S, ha]
  have hV0_uni : IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] V0) :=
    isUnimodular_comp_unit_triangular V0 (Or.inl fun a b hlt ↦ by
      have hb_ne : b.val ≠ d - 1 := by omega
      have hnotle : ¬ a ≤ b := not_le.mpr hlt
      simp [V0, hb_ne, hnotle]) fun a ↦ by
      by_cases ha : a.val = d - 1
      · left; simp [V0, ha]
      · right; simp [V0, ha]
  have hPcol_uni : IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] Pcol) :=
    isUnimodular_comp_perm σ
  refine ⟨Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] S,
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] (V0 * Pcol),
    hU_uni, by
      change IsUnimodular (Matrix.compRingEquiv (Fin d) (Fin n) R[X] (V0 * Pcol))
      rw [map_mul]
      exact hV0_uni.mul hPcol_uni, ?_⟩
  rw [hCblk]
  change Matrix.compRingEquiv (Fin d) (Fin n) R[X] S *
    Matrix.compRingEquiv (Fin d) (Fin n) R[X] Cblk *
    Matrix.compRingEquiv (Fin d) (Fin n) R[X] (V0 * Pcol) = diagPad hd P
  rw [← map_mul, ← map_mul]
  change Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] (S * Cblk * (V0 * Pcol)) =
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
      (Matrix.diagonal fun a : Fin d ↦ if a = ⟨0, hd⟩ then toPolyMatrix P else 1)
  congr 1
  have hSC : S * Cblk = Matrix.of fun a b : Fin d ↦
      if a.val = 0 ∧ b.val = d - 1 then toPolyMatrix P
      else if a.val = 0 then 0
      else Cblk a b := by
    apply Matrix.ext; intro a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases ha0 : a.val = 0
    · by_cases hbd : b.val = d - 1
      · simp only [ha0, hbd, and_self, ↓reduceIte]
        by_cases hb0 : b.val = 0
        · have hd1 : d = 1 := by omega
          rw [Finset.sum_eq_single b]
          · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
            subst hab
            have hS0 : S a a = 1 := by simp [S, ha0]
            have hC0 : Cblk a a =
                (Polynomial.X : R[X]) • (P (Fin.last d)).map Polynomial.C +
                  (P ⟨d - 1, by omega⟩).map Polynomial.C := by simp [Cblk, ha0]
            rw [hS0, Matrix.one_mul, hC0]
            have hlast := frobHorner_last_mul_X_add_P0 hd P
            have hf0 : frobHorner P ⟨d - 1, by omega⟩ = (P (Fin.last d)).map Polynomial.C := by
              have h0 : (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by ext; dsimp; omega
              rw [h0]; exact frobHorner_zero P (by omega)
            have hp0 : (⟨d - 1, by omega⟩ : Fin (d + 1)) = ⟨0, by omega⟩ := by ext; dsimp; omega
            rw [← hlast, hf0, hp0]
          · intro k _ hkb; exact False.elim (hkb (Fin.ext (by omega)))
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        · let zeroFin : Fin d := ⟨0, by omega⟩
          have hb_ne0 : zeroFin ≠ b := fun h ↦
            hb0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
          rw [sum_eq_add_two zeroFin b _ hb_ne0 (fun k hk0 hkb ↦ by
            have hk_val0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [zeroFin, h]))
            have hk_step : k.val ≠ b.val + 1 := by omega
            have hCk : Cblk k b = 0 := by simp [Cblk, hk_val0, hkb, hk_step]
            simp [hCk])]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hC0 : Cblk zeroFin b = (P ⟨0, by omega⟩).map Polynomial.C := by
            have hsub : d - 1 - b.val = 0 := by omega
            simp [Cblk, zeroFin, hb0, hsub]
          have hSb : S a b = frobHorner P b := by simp [S, ha0, hb0]
          have hCb : Cblk b b = (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
            simp [Cblk, hb0]
          have hbd_eq : b = ⟨d - 1, by omega⟩ := Fin.ext hbd
          rw [hS0, Matrix.one_mul, hC0, hSb, hCb, Matrix.mul_smul, Matrix.mul_one, hbd_eq,
            add_comm]
          exact frobHorner_last_mul_X_add_P0 hd P
      · simp only [ha0, hbd, and_false, ↓reduceIte]
        let b1 : Fin d := ⟨b.val + 1, by omega⟩
        have hb1_ne0 : b1.val ≠ 0 := by simp [b1]
        by_cases hb0 : b.val = 0
        · let zeroFin : Fin d := ⟨0, by omega⟩
          have h0_ne : zeroFin ≠ b1 := fun h ↦
            hb1_ne0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
          rw [sum_eq_add_two zeroFin b1 _ h0_ne (fun k hk0 hkb1 ↦ by
            have hk_val0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [zeroFin, h]))
            have hkb : k ≠ b := fun h ↦ hk_val0 (h ▸ hb0)
            have hk_step : k.val ≠ b.val + 1 := fun h ↦ hkb1 (Fin.ext (by simp [b1, h]))
            have hCk : Cblk k b = 0 := by simp [Cblk, hk_val0, hkb, hk_step]
            simp [hCk])]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hC0 : Cblk zeroFin b =
              (Polynomial.X : R[X]) • (P (Fin.last d)).map Polynomial.C +
                (P ⟨d - 1, by omega⟩).map Polynomial.C := by simp [Cblk, zeroFin, hb0]
          have hSb1 : S a b1 = frobHorner P b1 := by simp [S, ha0, hb1_ne0]
          have hCb1 : Cblk b1 b = -1 := by
            have hne : b1 ≠ b := fun h ↦ by have := congr_arg Fin.val h; simp [b1] at this
            simp [Cblk, hne, b1]
          have hstep := frobHorner_step P b1 zeroFin (by simp [b1, zeroFin, hb0])
          rw [frobHorner_zero P (by omega)] at hstep
          have hsub0 : d - 1 - zeroFin.val = d - 1 := by simp [zeroFin]
          simp only [hsub0] at hstep
          rw [hS0, Matrix.one_mul, hC0, hSb1, hCb1, Matrix.mul_neg, Matrix.mul_one, hstep,
            add_neg_cancel]
        · let zeroFin : Fin d := ⟨0, by omega⟩
          have h0_ne_b : zeroFin ≠ b := fun h ↦
            hb0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
          have h0_ne_b1 : zeroFin ≠ b1 := fun h ↦
            hb1_ne0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
          have hb_ne_b1 : b ≠ b1 := fun h ↦ by
            have := congr_arg Fin.val h; simp [b1] at this
          have hsum3 :
              ∑ k : Fin d, S a k * Cblk k b =
                S a zeroFin * Cblk zeroFin b + S a b * Cblk b b + S a b1 * Cblk b1 b := by
            have hsub_s : ({zeroFin, b, b1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub_s]
            · rw [Finset.sum_insert (by simp [h0_ne_b, h0_ne_b1]),
                Finset.sum_insert (by simp [hb_ne_b1]), Finset.sum_singleton, add_assoc]
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have hk_val0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext (by simp [zeroFin, h]))
              have hk_step : k.val ≠ b.val + 1 := fun h ↦ hk.2.2 (Fin.ext (by simp [b1, h]))
              have hCk : Cblk k b = 0 := by simp [Cblk, hk_val0, hk.2.1, hk_step]
              simp [hCk]
          rw [hsum3]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hC0 : Cblk zeroFin b = (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C := by
            simp [Cblk, zeroFin, hb0]
          have hSb : S a b = frobHorner P b := by simp [S, ha0, hb0]
          have hCb : Cblk b b = (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
            simp [Cblk, hb0]
          have hSb1 : S a b1 = frobHorner P b1 := by simp [S, ha0, hb1_ne0]
          have hCb1 : Cblk b1 b = -1 := by simp [Cblk, hb_ne_b1.symm, b1]
          have hstep := frobHorner_step P b1 b (by simp [b1])
          rw [hS0, Matrix.one_mul, hC0, hSb, hCb, Matrix.mul_smul, Matrix.mul_one, hSb1, hCb1,
            Matrix.mul_neg, Matrix.mul_one, hstep, add_comm ((P _).map Polynomial.C),
            add_neg_cancel]
    · rw [Finset.sum_eq_single a]
      · have hSa : S a a = 1 := by simp [S, ha0]
        rw [hSa, Matrix.one_mul]; simp [ha0]
      · intro k _ hka
        have hSk : S a k = 0 := by simp [S, ha0, hka.symm]
        simp [hSk]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hSCV0 : (S * Cblk) * V0 = Matrix.of fun a b : Fin d ↦
      if a.val = 0 ∧ b.val = d - 1 then toPolyMatrix P
      else if a.val = b.val + 1 then 1
      else 0 := by
    rw [hSC]
    apply Matrix.ext; intro a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases ha0 : a.val = 0
    · let lastFin : Fin d := ⟨d - 1, by omega⟩
      rw [Finset.sum_eq_single lastFin]
      · by_cases hbd : b.val = d - 1
        · have hV : V0 lastFin b = 1 := by simp [V0, hbd, lastFin]
          simp [ha0, hbd, lastFin, hV]
        · have hnotle : ¬ lastFin.val ≤ b.val := by simp [lastFin]; omega
          have hV : V0 lastFin b = 0 := by
            simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hnotle]
          simp [ha0, hbd, hV]
      · intro k _ hkl
        have hk_ne : k.val ≠ d - 1 := fun h ↦ hkl (Fin.ext (by simp [lastFin, h]))
        simp [ha0, hk_ne]
      · intro hl; exact False.elim (hl (Finset.mem_univ lastFin))
    · simp only [ha0, false_and, ↓reduceIte]
      let a' : Fin d := ⟨a.val - 1, by omega⟩
      have ha_step : a.val = a'.val + 1 := by simp [a']; omega
      have ha_ne_a' : a ≠ a' := fun h ↦ by have := congr_arg Fin.val h; simp [a'] at this; omega
      rw [sum_eq_add_two a a' _ ha_ne_a' (fun k hka hka' ↦ by
        have hk_step : a.val ≠ k.val + 1 := fun hs ↦ hka' (Fin.ext (by simp [a']; omega))
        have hCk : Cblk a k = 0 := by simp [Cblk, ha0, hka.symm, hk_step]
        simp [hCk])]
      have hCa : Cblk a a = (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
        simp [Cblk, ha0]
      have hCa' : Cblk a a' = -1 := by simp [Cblk, ha_ne_a', ha_step]
      rw [hCa, hCa', Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul]
      by_cases hbd : b.val = d - 1
      · have hnotstep : ¬ a.val = b.val + 1 := by omega
        have hVa : V0 a b =
            (Polynomial.X : R[X]) ^ (d - 1 - a.val) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
          simp [V0, hbd]
        have hVa' : V0 a' b =
            (Polynomial.X : R[X]) ^ (d - 1 - a'.val) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
          simp [V0, hbd]
        have hexp : d - 1 - a'.val = (d - 1 - a.val) + 1 := by simp [a']; omega
        rw [hVa, hVa', smul_smul, hexp, pow_succ', add_neg_cancel]
        simp [hnotstep]
      · by_cases hstep : a.val = b.val + 1
        · have hnotle_a : ¬ a.val ≤ b.val := by omega
          have hle_a' : a'.val ≤ b.val := by simp [a']; omega
          have hsub0 : b.val - a'.val = 0 := by simp [a']; omega
          have hVa : V0 a b = 0 := by
            simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hnotle_a]
          have hVa' : V0 a' b = -1 := by
            simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hle_a', hsub0, pow_zero, one_smul]
          rw [hVa, hVa', smul_zero, zero_add, neg_neg]
          simp [hstep]
        · by_cases hle : a.val ≤ b.val
          · have hle_a' : a'.val ≤ b.val := by simp [a']; omega
            have hVa : V0 a b =
                -((Polynomial.X : R[X]) ^ (b.val - a.val) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
              simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hle]
            have hVa' : V0 a' b =
                -((Polynomial.X : R[X]) ^ (b.val -
                    a'.val) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
              simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hle_a']
            have hexp : b.val - a'.val = (b.val - a.val) + 1 := by simp [a']; omega
            rw [hVa, hVa', smul_neg, smul_smul, hexp, pow_succ', neg_neg, neg_add_cancel]
            simp [hstep]
          · have hnotle_a' : ¬ a'.val ≤ b.val := by simp [a']; omega
            have hVa : V0 a b = 0 := by
              simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hle]
            have hVa' : V0 a' b = 0 := by
              simp only [V0, Matrix.of_apply, hbd, ↓reduceIte, hnotle_a']
            rw [hVa, hVa', smul_zero, neg_zero, add_zero]
            simp [hstep]
  rw [← Matrix.mul_assoc, hSCV0]
  apply Matrix.ext; intro a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (σ b)]
  · have hP1 : Pcol (σ b) b = 1 := by simp [Pcol]
    rw [hP1, Matrix.mul_one]
    by_cases hb0 : b.val = 0
    · have hσb : (σ b).val = d - 1 := by simp [σ, hb0]
      have hb_eq : b = ⟨0, hd⟩ := Fin.ext hb0
      by_cases hab : a = b
      · subst hab
        simp only [hb0, hσb, and_self, ↓reduceIte, ← hb_eq]
      · have ha0 : a.val ≠ 0 := fun h ↦ hab (Fin.ext (h.trans hb0.symm))
        have hnotstep : ¬ a.val = (σ b).val + 1 := by omega
        simp [hab, ha0, hnotstep]
    · have hσb : (σ b).val = b.val - 1 := by simp [σ, hb0]
      have hσb_ne : (σ b).val ≠ d - 1 := by omega
      have hb_ne : b ≠ ⟨0, hd⟩ := fun h ↦ hb0 (congr_arg Fin.val h)
      by_cases hab : a = b
      · subst hab
        have hstep : a.val = (σ a).val + 1 := by omega
        simp [hstep, hb_ne]
      · have hnotstep : ¬ a.val = (σ b).val + 1 := fun h ↦ hab (Fin.ext (by omega))
        simp [hab, hσb_ne, hnotstep]
  · intro k _ hkb
    have hPcol : Pcol k b = 0 := by simp [Pcol, hkb.symm]
    rw [hPcol, Matrix.mul_zero]
  · intro hσb; exact False.elim (hσb (Finset.mem_univ (σ b)))

private lemma isLinearization_rev_frobeniusCompanion {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    IsLinearization hd (rev P) (frobeniusCompanionY P) (frobeniusCompanionX P) := by
  let S : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if a.val = 0 ∧ b.val = 0 then 1
      else if a.val = 0 then -((Polynomial.X : R[X]) • frobRevHorner P b)
      else if a = b then 1
      else 0
  let V0 : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if b.val = 0 then
        (Polynomial.X : R[X]) ^ a.val • (1 : Matrix (Fin n) (Fin n) R[X])
      else if b.val ≤ a.val then
        (Polynomial.X : R[X]) ^ (a.val - b.val) • (1 : Matrix (Fin n) (Fin n) R[X])
      else 0
  let Rblk : Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) R[X]) :=
    Matrix.of fun a b ↦
      if a.val = 0 ∧ b.val = 0 then
        (Polynomial.X : R[X]) • (P ⟨d - 1, by omega⟩).map Polynomial.C +
          (P (Fin.last d)).map Polynomial.C
      else if a.val = 0 then (Polynomial.X : R[X]) • (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C
      else if a = b then 1
      else if a.val = b.val + 1 then -((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]))
      else 0
  have hRblk :
      pencilToPolyMatrix (frobeniusCompanionY P) (frobeniusCompanionX P) =
        Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] Rblk := by
    apply Matrix.ext; intro ⟨a, i⟩ ⟨b, j⟩
    simp only [pencilToPolyMatrix_def, frobeniusCompanionX_def, frobeniusCompanionY_def, Rblk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.comp_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
        subst hab
        simp [ha0]
      · have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
        simp [ha0, hb0, hab]
    · by_cases hab : a = b
      · subst hab
        have hnotstep : ¬ a.val = a.val + 1 := by omega
        simp only [ha0, hnotstep, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · by_cases hstep : a.val = b.val + 1
        · simp only [hab, hstep, ↓reduceIte]
          by_cases hij : i = j <;> simp [hij]
        · simp [ha0, hab, hstep]
  have hU_uni : IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] S) :=
    isUnimodular_comp_unit_triangular S (Or.inl fun a b hlt ↦ by
      have ha0 : a.val ≠ 0 := by omega
      have hne : a ≠ b := ne_of_gt hlt
      simp [S, ha0, hne]) fun a ↦ by
      by_cases ha : a.val = 0 <;> simp [S, ha]
  have hV0_uni : IsUnimodular (Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] V0) :=
    isUnimodular_comp_unit_triangular V0 (Or.inr fun a b hlt ↦ by
      have hb0 : b.val ≠ 0 := by omega
      have hnotle : ¬ b ≤ a := not_le.mpr hlt
      simp [V0, hb0, hnotle]) fun a ↦ by
      by_cases ha : a.val = 0
      · left; simp [V0, ha]
      · left; simp [V0, ha]
  refine ⟨Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] S,
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] V0, hU_uni, hV0_uni, ?_⟩
  rw [hRblk]
  change Matrix.compRingEquiv (Fin d) (Fin n) R[X] S *
    Matrix.compRingEquiv (Fin d) (Fin n) R[X] Rblk *
    Matrix.compRingEquiv (Fin d) (Fin n) R[X] V0 = diagPad hd (rev P)
  rw [← map_mul, ← map_mul]
  change Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X] (S * Rblk * V0) =
    Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) R[X]
      (Matrix.diagonal fun a : Fin d ↦ if a = ⟨0, hd⟩ then toPolyMatrix (rev P) else 1)
  congr 1
  have hSR : S * Rblk = Matrix.of fun a b : Fin d ↦
      if a.val = 0 ∧ b.val = 0 then toPolyMatrix (rev P)
      else if a.val = 0 then 0
      else Rblk a b := by
    apply Matrix.ext; intro a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · simp only [ha0, hb0, and_self, ↓reduceIte]
        by_cases hbd : b.val = d - 1
        · rw [Finset.sum_eq_single b]
          · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
            subst hab
            have hS0 : S a a = 1 := by simp [S, ha0]
            have hR0 : Rblk a a =
                (Polynomial.X : R[X]) • (P ⟨d - 1, by omega⟩).map Polynomial.C +
                  (P (Fin.last d)).map Polynomial.C := by simp [Rblk, ha0]
            rw [hS0, Matrix.one_mul, hR0]
            have hlast := frobRevHorner_zero_mul_X_add hd P
            have hf0 : frobRevHorner P ⟨0, by omega⟩ = (P ⟨d - 1, by omega⟩).map Polynomial.C := by
              have h0 : (⟨0, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
              have hp0 : (⟨0, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
              rw [h0, frobRevHorner_last hd P, hp0]
            rw [← hlast, hf0]
          · intro k _ hkb; exact False.elim (hkb (Fin.ext (by omega)))
          · intro hb; exact False.elim (hb (Finset.mem_univ b))
        · let zeroFin : Fin d := ⟨0, by omega⟩
          let oneFin : Fin d := ⟨1, by omega⟩
          have h0_ne_1 : zeroFin ≠ oneFin := fun h ↦ by
            have := congr_arg Fin.val h; simp [zeroFin, oneFin] at this
          rw [sum_eq_add_two zeroFin oneFin _ h0_ne_1 (fun k hk0 hk1 ↦ by
            have hk_val0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [zeroFin, h]))
            have hkb : k ≠ b := fun h ↦ hk_val0 (h ▸ hb0)
            have hk_step : k.val ≠ b.val + 1 := fun h ↦ hk1 (Fin.ext (by simp [oneFin]; omega))
            have hRk : Rblk k b = 0 := by simp [Rblk, hk_val0, hkb, hk_step]
            simp [hRk])]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hR0 : Rblk zeroFin b =
              (Polynomial.X : R[X]) • (P ⟨d - 1, by omega⟩).map Polynomial.C +
                (P (Fin.last d)).map Polynomial.C := by simp [Rblk, zeroFin, hb0]
          have hS1 : S a oneFin = -((Polynomial.X : R[X]) • frobRevHorner P oneFin) := by
            simp [S, ha0, oneFin]
          have hR1 : Rblk oneFin b =
              -((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
            have h1_ne : oneFin ≠ b := fun h ↦ by
              have := congr_arg Fin.val h; simp [oneFin] at this; omega
            simp [Rblk, oneFin, h1_ne, hb0]
          have hstep := frobRevHorner_step P oneFin zeroFin (by simp [oneFin, zeroFin])
          have hsub0 : d - 1 - zeroFin.val = d - 1 := by simp [zeroFin]
          simp only [hsub0] at hstep
          rw [hS0, Matrix.one_mul, hR0, hS1, hR1, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, ← frobRevHorner_zero_mul_X_add hd P,
            hstep, smul_add]
          abel
      · simp only [ha0, hb0, and_false, ↓reduceIte]
        let zeroFin : Fin d := ⟨0, by omega⟩
        have h0_ne_b : zeroFin ≠ b := fun h ↦
          hb0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
        by_cases hbd : b.val = d - 1
        · rw [sum_eq_add_two zeroFin b _ h0_ne_b (fun k hk0 hkb ↦ by
            have hk_val0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [zeroFin, h]))
            have hk_step : k.val ≠ b.val + 1 := by omega
            have hRk : Rblk k b = 0 := by simp [Rblk, hk_val0, hkb, hk_step]
            simp [hRk])]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hR0 : Rblk zeroFin b =
              (Polynomial.X : R[X]) • (P ⟨0, by omega⟩).map Polynomial.C := by
            have hsub : d - 1 - b.val = 0 := by omega
            simp [Rblk, zeroFin, hb0, hsub]
          have hSb : S a b = -((Polynomial.X : R[X]) • frobRevHorner P b) := by
            simp [S, ha0, hb0]
          have hRb : Rblk b b = 1 := by simp [Rblk, hb0]
          have hb_last : b = ⟨d - 1, by omega⟩ := Fin.ext hbd
          rw [hS0, Matrix.one_mul, hR0, hSb, hRb, Matrix.mul_one, hb_last,
            frobRevHorner_last hd P, add_neg_cancel]
        · let b1 : Fin d := ⟨b.val + 1, by omega⟩
          have hb1_ne0 : b1.val ≠ 0 := by simp [b1]
          have h0_ne_b1 : zeroFin ≠ b1 := fun h ↦
            hb1_ne0 (by simpa [zeroFin] using congr_arg Fin.val h.symm)
          have hb_ne_b1 : b ≠ b1 := fun h ↦ by
            have := congr_arg Fin.val h; simp [b1] at this
          have hsum3 :
              ∑ k : Fin d, S a k * Rblk k b =
                S a zeroFin * Rblk zeroFin b + S a b * Rblk b b + S a b1 * Rblk b1 b := by
            have hsub_s : ({zeroFin, b, b1} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub_s]
            · rw [Finset.sum_insert (by simp [h0_ne_b, h0_ne_b1]),
                Finset.sum_insert (by simp [hb_ne_b1]), Finset.sum_singleton, add_assoc]
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have hk_val0 : k.val ≠ 0 := fun h ↦ hk.1 (Fin.ext (by simp [zeroFin, h]))
              have hk_step : k.val ≠ b.val + 1 := fun h ↦ hk.2.2 (Fin.ext (by simp [b1, h]))
              have hRk : Rblk k b = 0 := by simp [Rblk, hk_val0, hk.2.1, hk_step]
              simp [hRk]
          rw [hsum3]
          have hS0 : S a zeroFin = 1 := by simp [S, ha0, zeroFin]
          have hR0 : Rblk zeroFin b =
              (Polynomial.X : R[X]) • (P ⟨d - 1 - b.val, by omega⟩).map Polynomial.C := by
            simp [Rblk, zeroFin, hb0]
          have hSb : S a b = -((Polynomial.X : R[X]) • frobRevHorner P b) := by
            simp [S, ha0, hb0]
          have hRb : Rblk b b = 1 := by simp [Rblk, hb0]
          have hSb1 : S a b1 = -((Polynomial.X : R[X]) • frobRevHorner P b1) := by
            simp [S, ha0, hb1_ne0]
          have hRb1 : Rblk b1 b =
              -((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
            simp [Rblk, hb_ne_b1.symm, b1]
          have hstep := frobRevHorner_step P b1 b (by simp [b1])
          rw [hS0, Matrix.one_mul, hR0, hSb, hRb, Matrix.mul_one, hSb1, hRb1, Matrix.neg_mul,
            Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hstep,
            smul_add, neg_add]
          abel
    · rw [Finset.sum_eq_single a]
      · have hSa : S a a = 1 := by simp [S, ha0]
        rw [hSa, Matrix.one_mul]; simp [ha0]
      · intro k _ hka
        have hSk : S a k = 0 := by simp [S, ha0, hka.symm]
        simp [hSk]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [hSR]
  apply Matrix.ext; intro a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases ha0 : a.val = 0
  · let zeroFin : Fin d := ⟨0, by omega⟩
    rw [Finset.sum_eq_single zeroFin]
    · by_cases hb0 : b.val = 0
      · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
        have hb_eq : b = ⟨0, hd⟩ := Fin.ext hb0
        have hV : V0 zeroFin b = 1 := by simp [V0, hb0, zeroFin]
        rw [hV, Matrix.mul_one]
        simp only [zeroFin, and_self, ↓reduceIte, hab, hb_eq]
      · have hab : a ≠ b := fun h ↦ hb0 (h ▸ ha0)
        have hnotle : ¬ b.val ≤ zeroFin.val := by simp [zeroFin]; omega
        have hV : V0 zeroFin b = 0 := by
          simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hnotle]
        simp [ha0, hab, hV]
    · intro k _ hk0
      have hk_val0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext (by simp [zeroFin, h]))
      simp [ha0, hk_val0]
    · intro h0; exact False.elim (h0 (Finset.mem_univ zeroFin))
  · let a' : Fin d := ⟨a.val - 1, by omega⟩
    have ha_step : a.val = a'.val + 1 := by simp [a']; omega
    have ha_ne_a' : a ≠ a' := fun h ↦ by have := congr_arg Fin.val h; simp [a'] at this; omega
    rw [sum_eq_add_two a a' _ ha_ne_a' (fun k hka hka' ↦ by
      have hk_step : a.val ≠ k.val + 1 := fun hs ↦ hka' (Fin.ext (by simp [a']; omega))
      have hRk : Rblk a k = 0 := by simp [Rblk, ha0, hka.symm, hk_step]
      simp [ha0, hRk])]
    have hRa : Rblk a a = 1 := by simp [Rblk, ha0]
    have hRa' : Rblk a a' = -((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) := by
      simp [Rblk, ha_ne_a', ha_step]
    simp only [ha0, false_and, ↓reduceIte, hRa, hRa', Matrix.one_mul, Matrix.neg_mul,
      Matrix.smul_mul]
    by_cases hb0 : b.val = 0
    · have hab : a ≠ b := fun h ↦ ha0 (h ▸ hb0)
      have hVa : V0 a b = (Polynomial.X : R[X]) ^ a.val • (1 : Matrix (Fin n) (Fin n) R[X]) := by
        simp [V0, hb0]
      have hVa' : V0 a' b = (Polynomial.X : R[X]) ^ a'.val • (1 : Matrix (Fin n) (Fin n) R[X]) := by
        simp [V0, hb0]
      rw [hVa, hVa', smul_smul, ← pow_succ', ← ha_step, add_neg_cancel]
      simp [hab]
    · by_cases hab : a = b
      · subst hab
        have ha_ne : a ≠ ⟨0, hd⟩ := fun h ↦ ha0 (congr_arg Fin.val h)
        have hnotle_a' : ¬ a.val ≤ a'.val := by simp [a']; omega
        have hVa : V0 a a = 1 := by
          simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, le_rfl, Nat.sub_self, pow_zero,
            one_smul]
        have hVa' : V0 a' a = 0 := by
          simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hnotle_a']
        rw [hVa, hVa', smul_zero, neg_zero, add_zero]
        simp [ha_ne]
      · by_cases hle : b.val ≤ a.val
        · have hle_a' : b.val ≤ a'.val := by simp [a']; omega
          have hVa : V0 a b =
              (Polynomial.X : R[X]) ^ (a.val - b.val) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
            simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hle]
          have hVa' : V0 a' b =
              (Polynomial.X : R[X]) ^ (a'.val - b.val) • (1 : Matrix (Fin n) (Fin n) R[X]) := by
            simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hle_a']
          have hexp : a.val - b.val = (a'.val - b.val) + 1 := by simp [a']; omega
          rw [hVa, hVa', smul_smul, hexp, pow_succ', add_neg_cancel]
          simp [hab]
        · have hnotle_a' : ¬ b.val ≤ a'.val := by simp [a']; omega
          have hVa : V0 a b = 0 := by
            simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hle]
          have hVa' : V0 a' b = 0 := by
            simp only [V0, Matrix.of_apply, hb0, ↓reduceIte, hnotle_a']
          rw [hVa, hVa', smul_zero, neg_zero, add_zero]
          simp [hab]

/-- **Strong linearization theorem for the first Frobenius companion pencil**: for every grade
$d \ge 1$ and every matrix polynomial $P$ over a commutative ring $R$, the first Frobenius
companion pencil $(\mathrm{frobeniusCompanionX}\, P, \mathrm{frobeniusCompanionY}\, P)$ is a
strong linearization of $P$. -/
theorem isStrongLinearization_frobeniusCompanion {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) :
    IsStrongLinearization hd P (frobeniusCompanionX P) (frobeniusCompanionY P) :=
  ⟨isLinearization_frobeniusCompanion hd P, isLinearization_rev_frobeniusCompanion hd P⟩

/-- **Exact eigenvector characterization of the first Frobenius companion pencil**: for $d \ge 1$
and any $z \in R$, a block vector $v : \mathrm{Fin}\, d \times \mathrm{Fin}\, n \to R$ lies in
$\ker C_P(z)$ if and only if each block $a$ satisfies
$v(a, \cdot) = z^{d - 1 - a} \cdot v(d - 1, \cdot)$ and the bottom block satisfies
$P(z)\, v(d - 1, \cdot) = 0$. -/
theorem frobeniusCompanion_mulVec_eq_zero_iff {d n : ℕ} (hd : 1 ≤ d)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) R) (z : R) (v : Fin d × Fin n → R) :
    pencilEval (frobeniusCompanionX P) (frobeniusCompanionY P) z *ᵥ v = 0 ↔
      (∀ (a : Fin d) (i : Fin n), v (a, i) = z ^ (d - 1 - a.val) * v (⟨d - 1, by omega⟩, i)) ∧
        eval P z *ᵥ (fun i ↦ v (⟨d - 1, by omega⟩, i)) = 0 := by
  have hrow_ge (a : Fin d) (ha0 : a.val ≠ 0) (i : Fin n) :
      (pencilEval (frobeniusCompanionX P) (frobeniusCompanionY P) z *ᵥ v) (a, i) =
        z * v (a, i) - v (⟨a.val - 1, by omega⟩, i) := by
    let a' : Fin d := ⟨a.val - 1, by omega⟩
    have ha_step : a.val = a'.val + 1 := by simp [a']; omega
    have ha_ne_a' : a ≠ a' := fun h ↦ by have := congr_arg Fin.val h; simp [a'] at this; omega
    simp only [pencilEval_def, frobeniusCompanionX_def, frobeniusCompanionY_def, Matrix.mulVec,
      dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.comp_apply, Matrix.diagonal_apply,
      Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [sum_eq_add_two a a' _ ha_ne_a' (fun b hba hba' ↦ by
      have hnotstep : a.val ≠ b.val + 1 := fun hs ↦ hba' (Fin.ext (by simp [a']; omega))
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ha0, hba.symm, hnotstep])]
    have h1 : ∑ j : Fin n,
        (z * (if a = a then (if a.val = 0 then P (Fin.last d) else 1) else 0) i j +
          (if a.val = 0 then P ⟨d - 1 - a.val, by omega⟩
           else if a.val = a.val + 1 then -1 else 0) i j) * v (a, j) = z * v (a, i) := by
      have hnot : ¬ a.val = a.val + 1 := by omega
      simp only [↓reduceIte, ha0, hnot, Matrix.zero_apply, add_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have h2 : ∑ j : Fin n,
        (z * (if a = a' then (if a.val = 0 then P (Fin.last d) else 1) else 0) i j +
          (if a.val = 0 then P ⟨d - 1 - a'.val, by omega⟩
           else if a.val = a'.val + 1 then -1 else 0) i j) * v (a', j) = -v (a', i) := by
      simp only [ha_ne_a', ↓reduceIte, ha_step, Matrix.zero_apply, mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [h1, h2, sub_eq_add_neg]
  have hrow_zero (i : Fin n) :
      (pencilEval (frobeniusCompanionX P) (frobeniusCompanionY P) z *ᵥ v) (⟨0, by omega⟩, i) =
        ∑ j : Fin n, z * P (Fin.last d) i j * v (⟨0, by omega⟩, j) +
          ∑ b : Fin d, ∑ j : Fin n, P ⟨d - 1 - b.val, by omega⟩ i j * v (b, j) := by
    simp only [pencilEval_def, frobeniusCompanionX_def, frobeniusCompanionY_def, Matrix.mulVec,
      dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.comp_apply, Matrix.diagonal_apply,
      Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, ↓reduceIte]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
    · simp only [↓reduceIte]
    · intro b _ hb0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hb0.symm]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hrow_zero_of_chain
      (hchain : ∀ (a : Fin d) (i : Fin n),
        v (a, i) = z ^ (d - 1 - a.val) * v (⟨d - 1, by omega⟩, i)) (i : Fin n) :
      (pencilEval (frobeniusCompanionX P) (frobeniusCompanionY P) z *ᵥ v) (⟨0, by omega⟩, i) =
        (eval P z *ᵥ (fun j ↦ v (⟨d - 1, by omega⟩, j))) i := by
    rw [hrow_zero i]
    have hterm1 :
        ∑ j : Fin n, z * P (Fin.last d) i j * v (⟨0, by omega⟩, j) =
          ∑ j : Fin n, z * P (Fin.last d) i j *
            (z ^ (d - 1 - 0) * v (⟨d - 1, by omega⟩, j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hchain ⟨0, by omega⟩ j]
    have hterm2 :
        ∑ b : Fin d, ∑ j : Fin n, P ⟨d - 1 - b.val, by omega⟩ i j * v (b, j) =
          ∑ b : Fin d, ∑ j : Fin n, P ⟨d - 1 - b.val, by omega⟩ i j *
            (z ^ (d - 1 - b.val) * v (⟨d - 1, by omega⟩, j)) :=
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hchain b j]
    rw [hterm1, hterm2]
    simp only [eval_def, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin n))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    rw [add_comm (∑ i_1 : Fin d, _)]
    congr 1
    · have hsub0 : d - 1 - 0 = d - 1 := by omega
      rw [hsub0, ← mul_assoc, mul_right_comm z (P (Fin.last d) i j), ← pow_succ',
        show d - 1 + 1 = d by omega]
      simp [Fin.last]
    · refine Finset.sum_bij (fun (b : Fin d) _ ↦ (⟨d - 1 - b.val, by omega⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun b₁ _ b₂ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; simp at this; omega))
        (fun k _ ↦ ⟨⟨d - 1 - k.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
        fun b _ ↦ ?_
      have hfin : (⟨d - 1 - b.val, by omega⟩ : Fin (d + 1)) =
          (⟨d - 1 - b.val, by omega⟩ : Fin d).castSucc := by ext; rfl
      rw [hfin]; simp only [Fin.val_castSucc]; ring
  constructor
  · intro hv
    have hstep (a : Fin d) (ha0 : a.val ≠ 0) (i : Fin n) :
        v (⟨a.val - 1, by omega⟩, i) = z * v (a, i) := by
      have h0 := congr_fun hv (a, i)
      rw [hrow_ge a ha0 i, Pi.zero_apply, sub_eq_zero] at h0
      exact h0.symm
    have hchain_aux : ∀ (m : ℕ) (hm : m < d) (i : Fin n),
        v (⟨d - 1 - m, by omega⟩, i) = z ^ m * v (⟨d - 1, by omega⟩, i) := by
      intro m
      induction m with
      | zero => intro _ i; simp
      | succ m ih =>
        intro hm i
        have hlt : d - 1 - m < d := by omega
        have hne0 : (⟨d - 1 - m, hlt⟩ : Fin d).val ≠ 0 := by simp; omega
        have hs := hstep ⟨d - 1 - m, hlt⟩ hne0 i
        have hsub : (⟨(⟨d - 1 - m, hlt⟩ : Fin d).val - 1, by omega⟩ : Fin d) =
            ⟨d - 1 - (m + 1), by omega⟩ := by ext; simp; omega
        rw [hsub] at hs
        rw [hs, ih (by omega) i, pow_succ', mul_assoc]
    have hchain (a : Fin d) (i : Fin n) :
        v (a, i) = z ^ (d - 1 - a.val) * v (⟨d - 1, by omega⟩, i) := by
      have h := hchain_aux (d - 1 - a.val) (by omega) i
      have ha_eq : (⟨d - 1 - (d - 1 - a.val), by omega⟩ : Fin d) = a := by ext; simp; omega
      rwa [ha_eq] at h
    refine ⟨hchain, ?_⟩
    ext i
    have h0 := congr_fun hv (⟨0, by omega⟩, i)
    rw [hrow_zero_of_chain hchain i] at h0
    exact h0
  · rintro ⟨hchain, hP⟩
    ext ⟨a, i⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha_eq, hrow_zero_of_chain hchain i]
      exact congr_fun hP i
    · rw [hrow_ge a ha0 i, hchain a i, hchain ⟨a.val - 1, by omega⟩ i]
      have hexp : d - 1 - (a.val - 1) = (d - 1 - a.val) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc, sub_self]; rfl

end LinearizationDefs

end MatrixPolynomial
