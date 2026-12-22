module

public import PaperLib.NumberTheory.Modular.FreeProduct
public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Tactic.FinCases

/-!
# Presentation, Semidirect Structure, and Cusp Stabilizer of $\mathrm{PGL}_2(\mathbb{Z})$

This module develops the canonical generators, finite presentation, universal mapping property,
rational projective-line action, and cusp stabilizer at $\infty$ for $\mathrm{PGL}_2(\mathbb{Z})$:

1. **Canonical generators and determinant character**: `ModularGroup.pglS`, `ModularGroup.pglT`,
   `ModularGroup.pglN`, `ModularGroup.pglJ`, and `ModularGroup.pglDet : PGL(2, ℤ) →* ℤˣ`, together
   with the exact index-`2` decomposition `g = toPGL γ * (if b then pglN else 1)` and conjugation
   automorphism `ModularGroup.conjDiagPSL : PSL(2, ℤ) →* PSL(2, ℤ)`.
2. **Presentation and universal property**: `ModularGroup.pgl2zLift`,
   `ModularGroup.existsUnique_monoidHom_pgl2z`, `ModularGroup.PGLGen`, `ModularGroup.pglRelators`,
   and `ModularGroup.pgl2zPresentedGroupEquiv` establishing
   $\langle R, S, N \mid S^2 = (R S)^3 = N^2 = (N R)^2 = (N S)^2 = 1 \rangle \simeq
   \mathrm{PGL}_2(\mathbb{Z})$, together with generation by `pglT` and `pglJ`.
3. **Rational projective-line action and cusp stabilizers**: base-change homomorphisms
   `ModularGroup.psl2zToPSL2` and `ModularGroup.pgl2zToPGL2`, transitivity of
   $\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{P}^1(\mathbb{Q})$, and exact characterizations of the
   stabilizers of $\infty \in \mathbb{P}^1(\mathbb{Q})$ in $\mathrm{PSL}_2(\mathbb{Z})$ and
   $\mathrm{PGL}_2(\mathbb{Z})$.

## Main declarations

* `ModularGroup.pglS`, `ModularGroup.pglT`, `ModularGroup.pglN`, `ModularGroup.pglJ`,
  `ModularGroup.reflNegGL`, `ModularGroup.pglDet`, `ModularGroup.conjDiagSL`,
  `ModularGroup.conjDiagPSL`.
* `ModularGroup.pgl2zLift`, `ModularGroup.pgl2zLift_pglT`, `ModularGroup.pgl2zLift_pglS`,
  `ModularGroup.pgl2zLift_pglN`, `ModularGroup.existsUnique_monoidHom_pgl2z`.
* `ModularGroup.PGLGen`, `ModularGroup.pglRelators`, `ModularGroup.pgl2zPresentedGroupEquiv`,
  `ModularGroup.closure_pglT_pglS_pglN`, `ModularGroup.closure_pglT_pglJ`.
* `ModularGroup.psl2zToPSL2`, `ModularGroup.pgl2zToPGL2`,
  `ModularGroup.exists_psl2z_smul_infty_eq`, `ModularGroup.mem_stabilizer_psl2z_infty_iff`,
  `ModularGroup.mem_stabilizer_pgl2z_infty_iff`.

## References

* Perrine Jouteur, *Symmetries of the q-deformed real projective line*, arXiv:2503.02122 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped MatrixGroups

namespace ModularGroup

open TauCeti.ModularGroup

/-! ### 1. Canonical Generators, Determinant Character, and Index-2 Decomposition -/

section GeneratorsAndDet

/-- Projective class of the modular inversion `S` in `PGL(2, ℤ)`. -/
def pglS : PGL(2, ℤ) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL (S : PSL(2, ℤ))

/-- Definitional unfolding of `ModularGroup.pglS`. -/
theorem pglS_def : pglS = Matrix.ProjectiveSpecialLinearGroup.toPGL (S : PSL(2, ℤ)) := by rfl

/-- Projective class of the modular translation `T` in `PGL(2, ℤ)`. -/
def pglT : PGL(2, ℤ) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL (T : PSL(2, ℤ))

/-- Definitional unfolding of `ModularGroup.pglT`. -/
theorem pglT_def : pglT = Matrix.ProjectiveSpecialLinearGroup.toPGL (T : PSL(2, ℤ)) := by rfl

/-- The reflection matrix `diag(-1, 1)` in `GL(2, ℤ)`, acting as `z ↦ -z`. -/
def reflNegGL : GL (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => (-1 : ℤ) | 1, 1 => 1 | _, _ => 0
  inv := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => (-1 : ℤ) | 1, 1 => 1 | _, _ => 0
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise evaluation of `ModularGroup.reflNegGL`. -/
@[simp, grind =]
theorem reflNegGL_apply (i j : Fin 2) :
    reflNegGL.val i j = match i, j with | 0, 0 => (-1 : ℤ) | 1, 1 => 1 | _, _ => 0 := by rfl

/-- The reflection matrix `reflNegGL` has determinant `-1`. -/
@[simp]
theorem det_reflNegGL : reflNegGL.det = -1 := by
  ext; rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp

/-- Projective reflection `N = [diag(-1, 1)] = [diag(1, -1)]` in `PGL(2, ℤ)`. -/
def pglN : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk diagOneNegOneGL

/-- Definitional unfolding of `ModularGroup.pglN`. -/
theorem pglN_def : pglN = Matrix.ProjGenLinGroup.mk diagOneNegOneGL := by rfl

/-- `ModularGroup.reflNegGL` and `ModularGroup.diagOneNegOneGL` represent the same element `pglN` in
`PGL(2, ℤ)`. -/
@[simp]
theorem mk_reflNegGL : Matrix.ProjGenLinGroup.mk reflNegGL = pglN := by
  rw [pglN_def, eq_comm, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨-1, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.coe_scalar]

/-- Projective involution `J = N * S = [!![0, 1; 1, 0]]` in `PGL(2, ℤ)` acting as `z ↦ 1/z`. -/
def pglJ : PGL(2, ℤ) := pglN * pglS

/-- Definitional unfolding of `ModularGroup.pglJ`. -/
theorem pglJ_def : pglJ = pglN * pglS := by rfl

private lemma diagOneNegOneGL_sq : diagOneNegOneGL ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagOneNegOneGL_mul_T_sq :
    (diagOneNegOneGL * Matrix.SpecialLinearGroup.toGL T) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]

private lemma diagOneNegOneGL_mul_S_sq :
    (diagOneNegOneGL * Matrix.SpecialLinearGroup.toGL S) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

/-- In `PGL(2, ℤ)`, the generator `pglS` satisfies `pglS ^ 2 = 1`. -/
@[simp]
theorem pglS_sq : pglS ^ 2 = 1 := by
  rw [pglS_def, ← map_pow, coe_S_sq, map_one]

/-- In `PGL(2, ℤ)`, `pglS⁻¹ = pglS`. -/
@[simp]
theorem pglS_inv : pglS⁻¹ = pglS :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, pglS_sq])

/-- In `PGL(2, ℤ)`, `(pglT * pglS) ^ 3 = 1`. -/
@[simp]
theorem pglT_mul_pglS_pow_three : (pglT * pglS) ^ 3 = 1 := by
  rw [pglT_def, pglS_def, ← map_mul, ← map_pow, coe_T_mul_coe_S_pow_three, map_one]

/-- In `PGL(2, ℤ)`, `pglN ^ 2 = 1`. -/
@[simp]
theorem pglN_sq : pglN ^ 2 = 1 := by
  rw [pglN_def, ← map_pow, diagOneNegOneGL_sq, map_one]

/-- In `PGL(2, ℤ)`, `pglN⁻¹ = pglN`. -/
@[simp]
theorem pglN_inv : pglN⁻¹ = pglN :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, pglN_sq])

/-- In `PGL(2, ℤ)`, `(pglN * pglT) ^ 2 = 1`. -/
@[simp]
theorem pglN_mul_pglT_sq : (pglN * pglT) ^ 2 = 1 := by
  rw [pglN_def, pglT_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ← map_pow,
    diagOneNegOneGL_mul_T_sq, map_one]

/-- In `PGL(2, ℤ)`, `(pglN * pglS) ^ 2 = 1`, i.e., `pglJ ^ 2 = 1`. -/
@[simp]
theorem pglN_mul_pglS_sq : (pglN * pglS) ^ 2 = 1 := by
  rw [pglN_def, pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ← map_pow,
    diagOneNegOneGL_mul_S_sq, map_one]

/-- Well-defined determinant homomorphism `PGL(2, ℤ) →* ℤˣ` sending `[A]` to `det A` (since
scalar matrices in `GL(2, ℤ)` have determinant `(±1)^2 = 1`). -/
def pglDet : PGL(2, ℤ) →* ℤˣ :=
  Matrix.ProjGenLinGroup.lift Matrix.GeneralLinearGroup.det <| by
    ext u
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, GeneralLinearGroup.val_det_apply,
      GeneralLinearGroup.coe_scalar, Matrix.det_fin_two, Matrix.scalar_apply]
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Evaluation of `ModularGroup.pglDet` on a matrix class. -/
@[simp, grind =]
theorem pglDet_mk (g : GL (Fin 2) ℤ) : pglDet (Matrix.ProjGenLinGroup.mk g) = g.det := by rfl

/-- Every element coming from `PSL(2, ℤ)` has determinant `1` under `ModularGroup.pglDet`. -/
@[simp, grind =]
theorem pglDet_toPGL (γ : PSL(2, ℤ)) :
    pglDet (Matrix.ProjectiveSpecialLinearGroup.toPGL γ) = 1 := by
  induction γ using QuotientGroup.induction_on with | H A =>
  rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, pglDet_mk, Units.ext_iff,
    GeneralLinearGroup.val_det_apply, Units.val_one]
  exact A.property

/-- The reflection `pglN` has determinant `-1`. -/
@[simp, grind =]
theorem pglDet_pglN : pglDet pglN = -1 := by
  simp [pglN_def]

/-- `pglN` is not in the image of `PSL(2, ℤ) →* PGL(2, ℤ)`, witness of nontriviality of the sign.
-/
theorem pglN_ne_one : pglN ≠ 1 := by
  intro h
  have hd := congrArg pglDet h
  simp at hd

/-- The kernel of `ModularGroup.pglDet` is precisely the image of `PSL(2, ℤ) →* PGL(2, ℤ)`. -/
theorem toPGL_range_eq_ker_pglDet :
    MonoidHom.range (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℤ) →* PGL(2, ℤ)) =
      pglDet.ker := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    simp [MonoidHom.mem_ker]
  · intro g hg
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [MonoidHom.mem_ker, pglDet_mk, Units.ext_iff, GeneralLinearGroup.val_det_apply,
      Units.val_one] at hg
    let A : SL(2, ℤ) := ⟨g.val, hg⟩
    refine ⟨(A : PSL(2, ℤ)), ?_⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
    congr 1
    ext
    rfl

/-- Every element `g : PGL(2, ℤ)` decomposes as `toPGL γ * (if b then pglN else 1)` with
`b = decide (pglDet g = -1)`. -/
theorem exists_eq_toPGL_mul_pglN (g : PGL(2, ℤ)) :
    ∃ γ : PSL(2, ℤ), g = Matrix.ProjectiveSpecialLinearGroup.toPGL γ *
      (if pglDet g = -1 then pglN else 1) := by
  rcases Int.units_eq_one_or (pglDet g) with hd | hd
  · have hmem : g ∈ MonoidHom.range
        (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℤ) →* PGL(2, ℤ)) := by
      rw [toPGL_range_eq_ker_pglDet, MonoidHom.mem_ker, hd]
    obtain ⟨γ, hγ⟩ := hmem
    refine ⟨γ, ?_⟩
    have hne : pglDet g ≠ -1 := by rw [hd]; decide
    simp [hne, hγ]
  · have hmem : g * pglN ∈ MonoidHom.range
        (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℤ) →* PGL(2, ℤ)) := by
      rw [toPGL_range_eq_ker_pglDet, MonoidHom.mem_ker, map_mul, hd, pglDet_pglN]
      simp
    obtain ⟨γ, hγ⟩ := hmem
    refine ⟨γ, ?_⟩
    simp only [hd, ↓reduceIte]
    calc
      g = (g * pglN) * pglN := by rw [mul_assoc, ← sq, pglN_sq, mul_one]
      _ = Matrix.ProjectiveSpecialLinearGroup.toPGL γ * pglN := by rw [hγ]

/-- Conjugation by `diagOneNegOneGL` as a group endomorphism of `SL(2, ℤ)`. -/
def conjDiagSL : SL(2, ℤ) →* SL(2, ℤ) where
  toFun A := ⟨diagOneNegOneGL.val * A.val * diagOneNegOneGL.val, by
    rw [Matrix.det_mul, Matrix.det_mul, A.property, mul_one, ← GeneralLinearGroup.val_det_apply,
      det_diagOneNegOneGL]
    norm_num⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_mul' A B := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    have hsq : diagOneNegOneGL.val * diagOneNegOneGL.val = 1 := by
      simpa only [sq, Units.val_mul, Units.val_one] using congrArg Units.val diagOneNegOneGL_sq
    change (diagOneNegOneGL.val * (A.val * B.val) * diagOneNegOneGL.val) i j =
      ((diagOneNegOneGL.val * A.val * diagOneNegOneGL.val) *
        (diagOneNegOneGL.val * B.val * diagOneNegOneGL.val)) i j
    rw [show diagOneNegOneGL.val * (A.val * B.val) * diagOneNegOneGL.val =
        (diagOneNegOneGL.val * A.val * diagOneNegOneGL.val) *
          (diagOneNegOneGL.val * B.val * diagOneNegOneGL.val) by
      calc
        diagOneNegOneGL.val * (A.val * B.val) * diagOneNegOneGL.val
            = diagOneNegOneGL.val * A.val * (diagOneNegOneGL.val * diagOneNegOneGL.val) * B.val *
                diagOneNegOneGL.val := by simp only [Matrix.mul_assoc, hsq, Matrix.mul_one]
        _ = (diagOneNegOneGL.val * A.val * diagOneNegOneGL.val) *
              (diagOneNegOneGL.val * B.val * diagOneNegOneGL.val) := by
                  simp only [Matrix.mul_assoc]]

@[simp, grind =]
theorem conjDiagSL_coe (A : SL(2, ℤ)) :
    (conjDiagSL A : Matrix (Fin 2) (Fin 2) ℤ) =
      diagOneNegOneGL.val * A.val * diagOneNegOneGL.val := by rfl

@[simp]
theorem conjDiagSL_neg_one : conjDiagSL (-1 : SL(2, ℤ)) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem conjDiagSL_S : conjDiagSL S = -S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]

@[simp]
theorem conjDiagSL_T : conjDiagSL T = T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]

/-- Conjugation by `pglN` descended to `PSL(2, ℤ) →* PSL(2, ℤ)`. -/
def conjDiagPSL : PSL(2, ℤ) →* PSL(2, ℤ) :=
  QuotientGroup.map _ _ conjDiagSL <| by
    intro A hA
    change conjDiagSL A ∈ Subgroup.center SL(2, ℤ)
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hA ⊢
    rcases hA with rfl | rfl
    · exact Or.inl (map_one conjDiagSL)
    · exact Or.inr conjDiagSL_neg_one

@[simp]
theorem conjDiagPSL_coe_S : conjDiagPSL (S : PSL(2, ℤ)) = S := by
  have hmk : conjDiagPSL (S : PSL(2, ℤ)) = ((conjDiagSL S : SL(2, ℤ)) : PSL(2, ℤ)) := rfl
  rw [hmk, conjDiagSL_S, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact Or.inr (by simp)

@[simp]
theorem conjDiagPSL_coe_T : conjDiagPSL (T : PSL(2, ℤ)) = (T : PSL(2, ℤ))⁻¹ := by
  have hmk : conjDiagPSL (T : PSL(2, ℤ)) = ((conjDiagSL T : SL(2, ℤ)) : PSL(2, ℤ)) := rfl
  rw [hmk, conjDiagSL_T]
  rfl

@[simp]
theorem conjDiagPSL_coe_T_mul_coe_S :
    conjDiagPSL ((T : PSL(2, ℤ)) * S) = (T : PSL(2, ℤ))⁻¹ * S := by
  rw [map_mul, conjDiagPSL_coe_T, conjDiagPSL_coe_S]

/-- Conjugation by `pglN` in `PGL(2, ℤ)` matches `conjDiagPSL`. -/
@[simp]
theorem pglN_mul_toPGL_mul_pglN (γ : PSL(2, ℤ)) :
    pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL γ * pglN =
      Matrix.ProjectiveSpecialLinearGroup.toPGL (conjDiagPSL γ) := by
  induction γ using QuotientGroup.induction_on with | H A =>
  change pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL (A : PSL(2, ℤ)) * pglN =
    Matrix.ProjectiveSpecialLinearGroup.toPGL ((conjDiagSL A : SL(2, ℤ)) : PSL(2, ℤ))
  rw [pglN_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ← map_mul]
  congr 1
  ext i j
  simp [Matrix.SpecialLinearGroup.toGL, conjDiagSL_coe, Matrix.mul_apply, Fin.sum_univ_two]

/-- Commutation law `pglN * toPGL γ = toPGL (conjDiagPSL γ) * pglN` in `PGL(2, ℤ)`. -/
theorem pglN_mul_toPGL (γ : PSL(2, ℤ)) :
    pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL γ =
      Matrix.ProjectiveSpecialLinearGroup.toPGL (conjDiagPSL γ) * pglN := by
  calc
    pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL γ
        = (pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL γ * pglN) * pglN := by
          simp only [mul_assoc, ← sq, pglN_sq, mul_one]
    _ = Matrix.ProjectiveSpecialLinearGroup.toPGL (conjDiagPSL γ) * pglN := by
          rw [pglN_mul_toPGL_mul_pglN]

end GeneratorsAndDet

/-! ### 2. Universal Property and Presentation of `PGL(2, ℤ)` -/

section Presentation

/-- Canonical `PSL(2, ℤ)` factor in the index-`2` decomposition
`g = toPGL γ * (if pglDet g = -1 then pglN else 1)`. -/
noncomputable def pglPSLPart (g : PGL(2, ℤ)) : PSL(2, ℤ) :=
  Classical.choose (exists_eq_toPGL_mul_pglN g)

theorem pglPSLPart_spec (g : PGL(2, ℤ)) :
    g = Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g) *
      (if pglDet g = -1 then pglN else 1) :=
  Classical.choose_spec (exists_eq_toPGL_mul_pglN g)

/-- Uniqueness of the `(γ, b)` decomposition in `PGL(2, ℤ)`. -/
theorem eq_pglPSLPart_of_eq {g : PGL(2, ℤ)} {γ : PSL(2, ℤ)} {b : Bool}
    (hb : (b : Bool) = decide (pglDet g = -1))
    (h : g = Matrix.ProjectiveSpecialLinearGroup.toPGL γ * (if b then pglN else 1)) :
    γ = pglPSLPart g := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have h1 : Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g) *
      (if pglDet g = -1 then pglN else 1) =
      Matrix.ProjectiveSpecialLinearGroup.toPGL γ * (if b then pglN else 1) :=
    (pglPSLPart_spec g).symm.trans h
  rcases b with _ | _
  · have hnd : pglDet g ≠ -1 := by simpa using hb.symm
    simpa [hnd] using h1.symm
  · have hd : pglDet g = -1 := by simpa using hb.symm
    rw [ite_eq_left hd] at h1
    simp only [↓reduceIte] at h1
    calc
      Matrix.ProjectiveSpecialLinearGroup.toPGL γ
          = (Matrix.ProjectiveSpecialLinearGroup.toPGL γ * pglN) * pglN := by
            rw [mul_assoc, ← sq, pglN_sq, mul_one]
      _ = (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g) * pglN) * pglN := by
            rw [h1]
      _ = Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g) := by
            rw [mul_assoc, ← sq, pglN_sq, mul_one]

private lemma inv_of_cube_eq_one {G : Type*} [Monoid G] {r s : G} (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) : r * (s * (r * s) ^ 2) = 1 ∧ (s * (r * s) ^ 2) * r = 1 := by
  have h1 : r * (s * (r * s) ^ 2) = 1 := by
    calc
      r * (s * (r * s) ^ 2) = (r * s) * (r * s) ^ 2 := by simp only [mul_assoc]
      _ = (r * s) ^ 3 := by rw [← pow_succ']
      _ = 1 := hrs
  have h2 : (s * (r * s) ^ 2) * r = 1 := by
    calc
      s * (r * s) ^ 2 * r = s * ((r * s) * (r * s) * r) := by simp only [sq, mul_assoc]
      _ = s * ((r * s) * (r * s) * (r * s) * s) := by
        simp only [mul_assoc, ← sq, hs, mul_one]
      _ = s * ((r * s) ^ 3 * s) := by simp only [pow_three, mul_assoc]
      _ = s * (1 * s) := by rw [hrs]
      _ = 1 := by rw [one_mul, ← sq, hs]
  exact ⟨h1, h2⟩

private def conj_hom_of_invol {G : Type*} [Monoid G] (n : G) (hn : n ^ 2 = 1) : G →* G where
  toFun x := n * x * n
  map_one' := by rw [mul_one, ← sq, hn]
  map_mul' x y := by
    calc
      n * (x * y) * n = n * x * (n * n) * y * n := by simp only [mul_assoc, ← sq, hn, mul_one]
      _ = (n * x * n) * (n * y * n) := by simp only [mul_assoc]

private lemma psl2zLift_conj_eq {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1)
    (γ : PSL(2, ℤ)) :
    n * psl2zLift s (r * s) hs hrs γ = psl2zLift s (r * s) hs hrs (conjDiagPSL γ) * n := by
  let φ : PSL(2, ℤ) →* G := psl2zLift s (r * s) hs hrs
  have hns_conj : n * s * n = s := by
    calc
      n * s * n = (n * s * n) * (s * s) := by rw [← sq, hs, mul_one]
      _ = (n * s) ^ 2 * s := by simp only [sq, mul_assoc]
      _ = s := by rw [hns, one_mul]
  have hnr_inv : n * r * n = s * (r * s) ^ 2 := by
    have ⟨hleft, _⟩ := inv_of_cube_eq_one hs hrs
    have hnr_eq : (n * r * n) * r = 1 := by
      calc
        n * r * n * r = (n * r) ^ 2 := by simp only [sq, mul_assoc]
        _ = 1 := hnr
    calc
      n * r * n = (n * r * n) * (r * (s * (r * s) ^ 2)) := by rw [hleft, mul_one]
      _ = (n * r * n * r) * (s * (r * s) ^ 2) := by simp only [mul_assoc]
      _ = s * (r * s) ^ 2 := by rw [hnr_eq, one_mul]
  have hTinv : (T : PSL(2, ℤ))⁻¹ * S = (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) ^ 2 * S := by
    have hT : (T : PSL(2, ℤ))⁻¹ = (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) ^ 2 :=
      inv_eq_of_mul_eq_one_right (inv_of_cube_eq_one coe_S_sq coe_T_mul_coe_S_pow_three).1
    rw [hT]
  have hconj : ∀ x : PSL(2, ℤ), n * φ x * n = φ (conjDiagPSL x) := by
    have hS : n * φ S * n = φ (conjDiagPSL S) := by
      simpa only [conjDiagPSL_coe_S, φ, psl2zLift_coe_S] using hns_conj
    have hTS : n * φ ((T : PSL(2, ℤ)) * S) * n = φ (conjDiagPSL ((T : PSL(2, ℤ)) * S)) := by
      have hφTS : psl2zLift s (r * s) hs hrs ((T : PSL(2, ℤ)) * S) = r * s :=
        psl2zLift_coe_T_mul_coe_S s (r * s) hs hrs
      have hφS : psl2zLift s (r * s) hs hrs S = s := psl2zLift_coe_S s (r * s) hs hrs
      have hrhs : φ (conjDiagPSL ((T : PSL(2, ℤ)) * S)) = s * (r * s) ^ 2 * s := by
        rw [conjDiagPSL_coe_T_mul_coe_S, hTinv, map_mul, map_mul, map_pow]
        change (psl2zLift s (r * s) hs hrs S) *
            ((psl2zLift s (r * s) hs hrs ((T : PSL(2, ℤ)) * S)) ^ 2) *
            (psl2zLift s (r * s) hs hrs S) = s * (r * s) ^ 2 * s
        rw [hφS, hφTS]
      have hlhs : n * φ ((T : PSL(2, ℤ)) * S) * n = s * (r * s) ^ 2 * s := by
        change n * psl2zLift s (r * s) hs hrs ((T : PSL(2, ℤ)) * S) * n = s * (r * s) ^ 2 * s
        rw [hφTS]
        calc
          n * (r * s) * n = (n * r * n) * (n * s * n) := by
            calc
              n * (r * s) * n = n * r * 1 * s * n := by simp only [mul_one, mul_assoc]
              _ = n * r * (n * n) * s * n := by rw [← sq, hn]
              _ = (n * r * n) * (n * s * n) := by simp only [mul_assoc]
          _ = s * (r * s) ^ 2 * s := by rw [hnr_inv, hns_conj]
      exact hlhs.trans hrhs.symm
    let ψ₁ : PSL(2, ℤ) →* G := (conj_hom_of_invol n hn).comp φ
    let ψ₂ : PSL(2, ℤ) →* G := φ.comp conjDiagPSL
    intro x
    have hx : x ∈ Subgroup.closure {(S : PSL(2, ℤ)), (T : PSL(2, ℤ)) * S} := by
      rw [closure_coe_S_coe_T_mul_coe_S]; trivial
    change ψ₁ x = ψ₂ x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact hS
      · exact hTS
    | one => simp
    | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha =>
      have h1 : ψ₁ a * ψ₁ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h2 : ψ₂ a⁻¹ * ψ₁ a = 1 := by rw [ha, ← map_mul, inv_mul_cancel, map_one]
      calc
        ψ₁ a⁻¹ = (ψ₂ a⁻¹ * ψ₁ a) * ψ₁ a⁻¹ := by rw [h2, one_mul]
        _ = ψ₂ a⁻¹ * (ψ₁ a * ψ₁ a⁻¹) := by simp only [mul_assoc]
        _ = ψ₂ a⁻¹ := by rw [h1, mul_one]
  calc
    n * φ γ = (n * φ γ * n) * n := by simp only [mul_assoc, ← sq, hn, mul_one]
    _ = φ (conjDiagPSL γ) * n := by rw [hconj γ]

private lemma pglPSLPart_mul (g₁ g₂ : PGL(2, ℤ)) :
    pglPSLPart (g₁ * g₂) =
      pglPSLPart g₁ * (if pglDet g₁ = -1 then conjDiagPSL (pglPSLPart g₂) else pglPSLPart g₂) := by
  symm
  refine eq_pglPSLPart_of_eq (b := decide (pglDet (g₁ * g₂) = -1)) rfl ?_
  have hdet_eq : (if decide (pglDet (g₁ * g₂) = -1) = true then pglN else 1) =
      (if pglDet g₁ = -1 then pglN else 1) * (if pglDet g₂ = -1 then pglN else 1) := by
    rcases Int.units_eq_one_or (pglDet g₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (pglDet g₂) with h2 | h2 <;>
      simp [map_mul, h1, h2, ← sq, pglN_sq]
  rw [hdet_eq]
  have hg₁ := pglPSLPart_spec g₁
  have hg₂ := pglPSLPart_spec g₂
  by_cases h1 : pglDet g₁ = -1
  · rw [ite_eq_left h1, map_mul]
    rw [ite_eq_left h1] at hg₁
    calc
      g₁ * g₂ = (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) * pglN) *
          (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₂) *
            if pglDet g₂ = -1 then pglN else 1) := by nth_rw 1 [hg₁, hg₂]
      _ = Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) *
            (pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₂)) *
            (if pglDet g₂ = -1 then pglN else 1) := by simp only [mul_assoc]
      _ = (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) *
            Matrix.ProjectiveSpecialLinearGroup.toPGL (conjDiagPSL (pglPSLPart g₂))) *
            (pglN * (if pglDet g₂ = -1 then pglN else 1)) := by
          rw [pglN_mul_toPGL]; simp only [mul_assoc]
      _ = (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) *
            Matrix.ProjectiveSpecialLinearGroup.toPGL (conjDiagPSL (pglPSLPart g₂))) *
            ((if pglDet g₁ = -1 then pglN else 1) *
              (if pglDet g₂ = -1 then pglN else 1)) := by rw [ite_eq_left h1]
  · rw [ite_eq_right h1, map_mul]
    rw [ite_eq_right h1, mul_one] at hg₁
    calc
      g₁ * g₂ = Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) *
          (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₂) *
            if pglDet g₂ = -1 then pglN else 1) := by nth_rw 1 [hg₁, hg₂]
      _ = (Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₁) *
            Matrix.ProjectiveSpecialLinearGroup.toPGL (pglPSLPart g₂)) *
            ((if pglDet g₁ = -1 then pglN else 1) *
              (if pglDet g₂ = -1 then pglN else 1)) := by
          rw [ite_eq_right h1, one_mul, mul_assoc]

/-- Universal lift `PGL(2, ℤ) →* G` sending `pglT ↦ r`, `pglS ↦ s`, and `pglN ↦ n` for any
elements `r, s, n` of a monoid `G` satisfying the Coxeter-modular relations
`s^2 = (r s)^3 = n^2 = (n r)^2 = (n s)^2 = 1`. -/
noncomputable def pgl2zLift {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1) :
    PGL(2, ℤ) →* G where
  toFun g :=
    psl2zLift s (r * s) hs hrs (pglPSLPart g) * (if pglDet g = -1 then n else 1)
  map_one' := by
    have hone : (1 : PSL(2, ℤ)) = pglPSLPart 1 :=
      eq_pglPSLPart_of_eq (b := false) (by simp) (by simp)
    have hnd : pglDet (1 : PGL(2, ℤ)) ≠ -1 := by rw [map_one]; decide
    rw [← hone, map_one, ite_eq_right hnd, mul_one]
  map_mul' g₁ g₂ := by
    let φ := psl2zLift s (r * s) hs hrs
    have hdet_eq : (if pglDet (g₁ * g₂) = -1 then n else 1) =
        (if pglDet g₁ = -1 then n else 1) * (if pglDet g₂ = -1 then n else 1) := by
      rcases Int.units_eq_one_or (pglDet g₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (pglDet g₂) with h2 | h2 <;>
        simp [map_mul, h1, h2, ← sq, hn]
    rw [pglPSLPart_mul, hdet_eq]
    by_cases h1 : pglDet g₁ = -1
    · rw [ite_eq_left h1, map_mul]
      change (φ (pglPSLPart g₁) * φ (conjDiagPSL (pglPSLPart g₂))) *
          ((if pglDet g₁ = -1 then n else 1) * (if pglDet g₂ = -1 then n else 1)) =
        (φ (pglPSLPart g₁) * (if pglDet g₁ = -1 then n else 1)) *
          (φ (pglPSLPart g₂) * (if pglDet g₂ = -1 then n else 1))
      rw [ite_eq_left h1]
      calc
        (φ (pglPSLPart g₁) * φ (conjDiagPSL (pglPSLPart g₂))) *
            (n * if pglDet g₂ = -1 then n else 1)
            = φ (pglPSLPart g₁) * (φ (conjDiagPSL (pglPSLPart g₂)) * n) *
                (if pglDet g₂ = -1 then n else 1) := by simp only [mul_assoc]
        _ = φ (pglPSLPart g₁) * (n * φ (pglPSLPart g₂)) *
              (if pglDet g₂ = -1 then n else 1) := by
            rw [← psl2zLift_conj_eq r s n hs hrs hn hnr hns]
        _ = (φ (pglPSLPart g₁) * n) * (φ (pglPSLPart g₂) *
              if pglDet g₂ = -1 then n else 1) := by simp only [mul_assoc]
    · rw [ite_eq_right h1, map_mul]
      change (psl2zLift s (r * s) hs hrs (pglPSLPart g₁) *
          psl2zLift s (r * s) hs hrs (pglPSLPart g₂)) *
          ((if pglDet g₁ = -1 then n else 1) * (if pglDet g₂ = -1 then n else 1)) =
        (psl2zLift s (r * s) hs hrs (pglPSLPart g₁) * (if pglDet g₁ = -1 then n else 1)) *
          (psl2zLift s (r * s) hs hrs (pglPSLPart g₂) * (if pglDet g₂ = -1 then n else 1))
      rw [ite_eq_right h1, one_mul, mul_one, mul_assoc]

/-- Evaluation of `ModularGroup.pgl2zLift` on `pglS`. -/
@[simp, grind =]
theorem pgl2zLift_pglS {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1) :
    pgl2zLift r s n hs hrs hn hnr hns pglS = s := by
  have hp : (S : PSL(2, ℤ)) = pglPSLPart pglS :=
    eq_pglPSLPart_of_eq (b := false) (by simp [pglS_def]) (by simp [pglS_def])
  dsimp [pgl2zLift]
  have hd : pglDet pglS ≠ -1 := by rw [pglS_def, pglDet_toPGL]; decide
  rw [← hp, ite_eq_right hd, mul_one, psl2zLift_coe_S]

/-- Evaluation of `ModularGroup.pgl2zLift` on `pglT`. -/
@[simp, grind =]
theorem pgl2zLift_pglT {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1) :
    pgl2zLift r s n hs hrs hn hnr hns pglT = r := by
  have hp : (T : PSL(2, ℤ)) = pglPSLPart pglT :=
    eq_pglPSLPart_of_eq (b := false) (by simp [pglT_def]) (by simp [pglT_def])
  dsimp [pgl2zLift]
  have hd : pglDet pglT ≠ -1 := by rw [pglT_def, pglDet_toPGL]; decide
  rw [← hp, ite_eq_right hd, mul_one]
  have hT : (T : PSL(2, ℤ)) = ((T : PSL(2, ℤ)) * S) * S := by simp
  rw [hT, map_mul, psl2zLift_coe_T_mul_coe_S, psl2zLift_coe_S, mul_assoc, ← sq, hs, mul_one]

/-- Evaluation of `ModularGroup.pgl2zLift` on `pglN`. -/
@[simp, grind =]
theorem pgl2zLift_pglN {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1) :
    pgl2zLift r s n hs hrs hn hnr hns pglN = n := by
  have hp : (1 : PSL(2, ℤ)) = pglPSLPart pglN :=
    eq_pglPSLPart_of_eq (b := true) (by simp) (by simp)
  dsimp [pgl2zLift]
  rw [← hp, map_one, one_mul]

/-- The triple `{pglT, pglS, pglN}` generates `PGL(2, ℤ)`. -/
theorem closure_pglT_pglS_pglN : Subgroup.closure {pglT, pglS, pglN} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hpsl : ∀ γ : PSL(2, ℤ),
      Matrix.ProjectiveSpecialLinearGroup.toPGL γ ∈ Subgroup.closure {pglT, pglS, pglN} := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {(S : PSL(2, ℤ)), (T : PSL(2, ℤ)) * S} := by
      rw [closure_coe_S_coe_T_mul_coe_S]; trivial
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (by simp [pglS_def])
      · rw [map_mul]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp [pglT_def]))
          (Subgroup.subset_closure (by simp [pglS_def]))
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
  rw [pglPSLPart_spec g]
  split_ifs
  · exact Subgroup.mul_mem _ (hpsl _) (Subgroup.subset_closure (by simp))
  · simpa only [mul_one] using hpsl (pglPSLPart g)

/-- The pair `{pglT, pglJ}` generates `PGL(2, ℤ)`. -/
theorem closure_pglT_pglJ : Subgroup.closure {pglT, pglJ} = ⊤ := by
  rw [eq_top_iff, ← closure_pglT_pglS_pglN, Subgroup.closure_le]
  have hT : pglT ∈ Subgroup.closure {pglT, pglJ} := Subgroup.subset_closure (by simp)
  have hJ : pglJ ∈ Subgroup.closure {pglT, pglJ} := Subgroup.subset_closure (by simp)
  have hTN : pglT * pglN = pglN * pglT⁻¹ := by
    calc
      pglT * pglN = (pglN * pglN) * pglT * pglN := by rw [← sq, pglN_sq, one_mul]
      _ = pglN * (pglN * pglT * pglN) := by simp only [mul_assoc]
      _ = pglN * pglT⁻¹ := by
        congr 1; rw [eq_inv_iff_mul_eq_one]
        simpa [sq, mul_assoc] using pglN_mul_pglT_sq
  have hSN : pglN * (pglS * pglN) = pglS := by
    calc
      pglN * (pglS * pglN) = (pglN * pglS * pglN) * (pglS * pglS) := by
        rw [← sq, pglS_sq, mul_one, mul_assoc]
      _ = (pglN * pglS) ^ 2 * pglS := by simp only [sq, mul_assoc]
      _ = pglS := by rw [pglN_mul_pglS_sq, one_mul]
  have hS_eq : pglT⁻¹ * pglJ * pglT * pglJ * pglT⁻¹ = pglS := by
    have hJS : pglJ = pglN * pglS := pglJ_def
    have hSTinv : pglS * pglT⁻¹ = (pglT * pglS)⁻¹ := by
      rw [_root_.mul_inv_rev, pglS_inv]
    calc
      pglT⁻¹ * pglJ * pglT * pglJ * pglT⁻¹
          = pglT⁻¹ * (pglN * pglS) * pglT * (pglN * pglS) * pglT⁻¹ := by rw [hJS]
      _ = pglT⁻¹ * pglN * pglS * (pglT * pglN) * pglS * pglT⁻¹ := by simp only [mul_assoc]
      _ = pglT⁻¹ * pglN * pglS * (pglN * pglT⁻¹) * pglS * pglT⁻¹ := by rw [hTN]
      _ = pglT⁻¹ * (pglN * (pglS * pglN)) * (pglT⁻¹ * pglS * pglT⁻¹) := by
          simp only [mul_assoc]
      _ = pglT⁻¹ * pglS * (pglT⁻¹ * pglS * pglT⁻¹) := by rw [hSN]
      _ = pglT⁻¹ * ((pglS * pglT⁻¹) * (pglS * pglT⁻¹)) := by simp only [mul_assoc]
      _ = pglT⁻¹ * ((pglT * pglS)⁻¹ * (pglT * pglS)⁻¹) := by rw [hSTinv]
      _ = pglT⁻¹ * ((pglT * pglS) ^ 2)⁻¹ := by rw [← _root_.mul_inv_rev, sq]
      _ = pglT⁻¹ * (pglT * pglS) := by
          rw [show ((pglT * pglS) ^ 2)⁻¹ = pglT * pglS from by
            rw [inv_eq_iff_mul_eq_one, ← pow_succ, pglT_mul_pglS_pow_three]]
      _ = pglS := by simp only [← mul_assoc, inv_mul_cancel, one_mul]
  have hS : pglS ∈ Subgroup.closure {pglT, pglJ} := by
    rw [← hS_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hT) hJ) hT) hJ) (Subgroup.inv_mem _ hT)
  have hN : pglN ∈ Subgroup.closure {pglT, pglJ} := by
    have hNJ : pglJ * pglS = pglN := by
      rw [pglJ_def, mul_assoc, ← sq, pglS_sq, mul_one]
    rw [← hNJ]
    exact Subgroup.mul_mem _ hJ hS
  rintro x (rfl | rfl | rfl) <;> assumption

/-- Universal property of `PGL(2, ℤ)` on `(R, S, N)`: for any monoid `G` and elements `r, s, n : G`
with `s^2 = (r s)^3 = n^2 = (n r)^2 = (n s)^2 = 1`, there exists a unique monoid homomorphism
`φ : PGL(2, ℤ) →* G` sending `pglT ↦ r`, `pglS ↦ s`, `pglN ↦ n`. -/
theorem existsUnique_monoidHom_pgl2z {G : Type*} [Monoid G] (r s n : G) (hs : s ^ 2 = 1)
    (hrs : (r * s) ^ 3 = 1) (hn : n ^ 2 = 1) (hnr : (n * r) ^ 2 = 1) (hns : (n * s) ^ 2 = 1) :
    ∃! φ : PGL(2, ℤ) →* G, φ pglT = r ∧ φ pglS = s ∧ φ pglN = n := by
  refine ⟨pgl2zLift r s n hs hrs hn hnr hns,
    ⟨pgl2zLift_pglT r s n hs hrs hn hnr hns,
     pgl2zLift_pglS r s n hs hrs hn hnr hns,
     pgl2zLift_pglN r s n hs hrs hn hnr hns⟩,
    fun φ ⟨hT, hS, hN⟩ ↦ ?_⟩
  ext g
  have hg : g ∈ Subgroup.closure {pglT, pglS, pglN} := by
    rw [closure_pglT_pglS_pglN]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · rw [hT, pgl2zLift_pglT]
    · rw [hS, pgl2zLift_pglS]
    · rw [hN, pgl2zLift_pglN]
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    have hmul : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hmul' : pgl2zLift r s n hs hrs hn hnr hns x⁻¹ * φ x = 1 := by
      rw [hx, ← map_mul, inv_mul_cancel, map_one]
    calc
      φ x⁻¹ = 1 * φ x⁻¹ := (one_mul _).symm
      _ = (pgl2zLift r s n hs hrs hn hnr hns x⁻¹ * φ x) * φ x⁻¹ := by rw [hmul']
      _ = pgl2zLift r s n hs hrs hn hnr hns x⁻¹ * (φ x * φ x⁻¹) := by simp only [mul_assoc]
      _ = pgl2zLift r s n hs hrs hn hnr hns x⁻¹ := by rw [hmul, mul_one]

/-- Generator labels `R`, `S`, `N` for the Coxeter-modular presentation of `PGL(2, ℤ)`. -/
inductive PGLGen : Type
  | R : PGLGen
  | S : PGLGen
  | N : PGLGen
  deriving DecidableEq

/-- Relator set `{S^2, (R S)^3, N^2, (N R)^2, (N S)^2}` for `PGL(2, ℤ)`. -/
def pglRelators : Set (FreeGroup PGLGen) :=
  { FreeGroup.of PGLGen.S ^ 2,
    (FreeGroup.of PGLGen.R * FreeGroup.of PGLGen.S) ^ 3,
    FreeGroup.of PGLGen.N ^ 2,
    (FreeGroup.of PGLGen.N * FreeGroup.of PGLGen.R) ^ 2,
    (FreeGroup.of PGLGen.N * FreeGroup.of PGLGen.S) ^ 2 }

/-- Generator map sending `PGLGen` symbols to `pglT`, `pglS`, `pglN`. -/
def pglGenToPGL : PGLGen → PGL(2, ℤ)
  | .R => pglT
  | .S => pglS
  | .N => pglN

/-- Forward projection from the finitely presented group
`⟨R, S, N | S^2 = (R S)^3 = N^2 = (N R)^2 = (N S)^2 = 1⟩` to `PGL(2, ℤ)`. -/
noncomputable def pglPresentedToPGL : PresentedGroup pglRelators →* PGL(2, ℤ) :=
  PresentedGroup.toGroup (f := pglGenToPGL) fun r hr ↦ by
    simp only [pglRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [pglGenToPGL]

theorem presented_S_sq :
    (PresentedGroup.of PGLGen.S : PresentedGroup pglRelators) ^ 2 = 1 :=
  PresentedGroup.one_of_mem (by simp [pglRelators])

theorem presented_RS_cube :
    ((PresentedGroup.of PGLGen.R : PresentedGroup pglRelators) *
      PresentedGroup.of PGLGen.S) ^ 3 = 1 :=
  PresentedGroup.one_of_mem (by simp [pglRelators])

theorem presented_N_sq :
    (PresentedGroup.of PGLGen.N : PresentedGroup pglRelators) ^ 2 = 1 :=
  PresentedGroup.one_of_mem (by simp [pglRelators])

theorem presented_NR_sq :
    ((PresentedGroup.of PGLGen.N : PresentedGroup pglRelators) *
      PresentedGroup.of PGLGen.R) ^ 2 = 1 :=
  PresentedGroup.one_of_mem (by simp [pglRelators])

theorem presented_NS_sq :
    ((PresentedGroup.of PGLGen.N : PresentedGroup pglRelators) *
      PresentedGroup.of PGLGen.S) ^ 2 = 1 :=
  PresentedGroup.one_of_mem (by simp [pglRelators])

/-- Inverse homomorphism from `PGL(2, ℤ)` to `PresentedGroup pglRelators`. -/
noncomputable def pglToPresented : PGL(2, ℤ) →* PresentedGroup pglRelators :=
  pgl2zLift (PresentedGroup.of PGLGen.R) (PresentedGroup.of PGLGen.S)
    (PresentedGroup.of PGLGen.N)
    presented_S_sq presented_RS_cube presented_N_sq presented_NR_sq presented_NS_sq

/-- Group isomorphism
`⟨R, S, N | S^2 = (R S)^3 = N^2 = (N R)^2 = (N S)^2 = 1⟩ ≃* PGL(2, ℤ)`. -/
noncomputable def pgl2zPresentedGroupEquiv : PresentedGroup pglRelators ≃* PGL(2, ℤ) :=
  MonoidHom.toMulEquiv pglPresentedToPGL pglToPresented
    (by
      ext x
      cases x <;>
        simp [pglPresentedToPGL, pglToPresented, pglGenToPGL])
    (by
      refine (existsUnique_monoidHom_pgl2z pglT pglS pglN pglS_sq
        pglT_mul_pglS_pow_three pglN_sq pglN_mul_pglT_sq pglN_mul_pglS_sq).unique
        ⟨by simp [pglToPresented, pglPresentedToPGL, pglGenToPGL],
         by simp [pglToPresented, pglPresentedToPGL, pglGenToPGL],
         by simp [pglToPresented, pglPresentedToPGL, pglGenToPGL]⟩
        ⟨rfl, rfl, rfl⟩)

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_of_R :
    pgl2zPresentedGroupEquiv (PresentedGroup.of PGLGen.R) = pglT := by
  simp [pgl2zPresentedGroupEquiv, pglPresentedToPGL, pglGenToPGL]

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_of_S :
    pgl2zPresentedGroupEquiv (PresentedGroup.of PGLGen.S) = pglS := by
  simp [pgl2zPresentedGroupEquiv, pglPresentedToPGL, pglGenToPGL]

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_of_N :
    pgl2zPresentedGroupEquiv (PresentedGroup.of PGLGen.N) = pglN := by
  simp [pgl2zPresentedGroupEquiv, pglPresentedToPGL, pglGenToPGL]

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_symm_pglT :
    pgl2zPresentedGroupEquiv.symm pglT = PresentedGroup.of PGLGen.R :=
  pgl2zPresentedGroupEquiv.symm_apply_eq.mpr pgl2zPresentedGroupEquiv_of_R.symm

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_symm_pglS :
    pgl2zPresentedGroupEquiv.symm pglS = PresentedGroup.of PGLGen.S :=
  pgl2zPresentedGroupEquiv.symm_apply_eq.mpr pgl2zPresentedGroupEquiv_of_S.symm

@[simp, grind =]
theorem pgl2zPresentedGroupEquiv_symm_pglN :
    pgl2zPresentedGroupEquiv.symm pglN = PresentedGroup.of PGLGen.N :=
  pgl2zPresentedGroupEquiv.symm_apply_eq.mpr pgl2zPresentedGroupEquiv_of_N.symm

end Presentation

/-! ### 3. Base-Change Action on $\mathbb{P}^1(\mathbb{Q})$ and Cusp Stabilizer at $\infty$ -/

section CuspStabilizer

open scoped OnePoint

/-- Canonical homomorphism `PSL(2, ℤ) →* PSL(2, R)` induced by `ℤ →+* R`. -/
def psl2zToPSL2 (R : Type*) [CommRing R] : PSL(2, ℤ) →* PSL(2, R) :=
  QuotientGroup.map _ _ (Matrix.SpecialLinearGroup.map (Int.castRingHom R)) <| by
    intro A hA
    change Matrix.SpecialLinearGroup.map (Int.castRingHom R) A ∈ Subgroup.center SL(2, R)
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hA
    rcases hA with rfl | rfl
    · rw [map_one]
      exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro X
      have hneg : Matrix.SpecialLinearGroup.map (Int.castRingHom R) (-1 : SL(2, ℤ)) = -1 := by
        ext i j; simp
      rw [hneg]
      simp

@[simp, grind =]
theorem psl2zToPSL2_mk {R : Type*} [CommRing R] (A : SL(2, ℤ)) :
    psl2zToPSL2 R (A : PSL(2, ℤ)) =
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom R) A : SL(2, R)) : PSL(2, R)) := by
  rfl

/-- Canonical homomorphism `PGL(2, ℤ) →* PGL(2, R)` induced by `ℤ →+* R`. -/
def pgl2zToPGL2 (R : Type*) [CommRing R] : PGL(2, ℤ) →* PGL(2, R) :=
  Matrix.ProjGenLinGroup.map (Int.castRingHom R)

@[simp, grind =]
theorem pgl2zToPGL2_mk {R : Type*} [CommRing R] (g : GL (Fin 2) ℤ) :
    pgl2zToPGL2 R (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom R) g) := by rfl

/-- `psl2zToPSL2` and `pgl2zToPGL2` commute with `toPGL`. -/
@[simp]
theorem toPGL_psl2zToPSL2 {R : Type*} [CommRing R] (γ : PSL(2, ℤ)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2 R γ) =
      pgl2zToPGL2 R (Matrix.ProjectiveSpecialLinearGroup.toPGL γ) := by
  induction γ using QuotientGroup.induction_on with | H A =>
  simp only [psl2zToPSL2_mk, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, pgl2zToPGL2_mk]
  congr 1; ext; simp [Matrix.SpecialLinearGroup.toGL]

/-- Compatibility of `psl2zToPSL2 ℚ` and `pgl2zToPGL2 ℚ` acting on `OnePoint ℚ`. -/
@[simp]
theorem pgl2zToPGL2_toPGL_smul (γ : PSL(2, ℤ)) (x : OnePoint ℚ) :
    pgl2zToPGL2 ℚ (Matrix.ProjectiveSpecialLinearGroup.toPGL γ) • x =
      psl2zToPSL2 ℚ γ • x := by
  rw [← toPGL_psl2zToPSL2, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]

/-- `pglN` fixes `∞ : OnePoint ℚ`. -/
@[simp]
theorem pgl2zToPGL2_pglN_smul_infty :
    pgl2zToPGL2 ℚ pglN • (∞ : OnePoint ℚ) = ∞ := by
  rw [pglN_def, pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]
  simp [diagOneNegOneGL_apply]

/-- `pglN` acts on `ℚ ⊆ OnePoint ℚ` as negation `x ↦ -x`. -/
@[simp]
theorem pgl2zToPGL2_pglN_smul_coe (x : ℚ) :
    pgl2zToPGL2 ℚ pglN • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [pglN_def, pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [diagOneNegOneGL_apply, div_neg]

/-- `pglJ` sends `∞` to `0`. -/
@[simp]
theorem pgl2zToPGL2_pglJ_smul_infty :
    pgl2zToPGL2 ℚ pglJ • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [pglJ_def, pglS_def, map_mul, mul_smul, pgl2zToPGL2_toPGL_smul, psl2zToPSL2_mk,
    OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp [ModularGroup.coe_S, Matrix.SpecialLinearGroup.toGL]

/-- `pglJ` sends `0` to `∞`. -/
@[simp]
theorem pgl2zToPGL2_pglJ_smul_zero :
    pgl2zToPGL2 ℚ pglJ • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  calc
    pgl2zToPGL2 ℚ pglJ • ((0 : ℚ) : OnePoint ℚ)
        = pgl2zToPGL2 ℚ pglJ • (pgl2zToPGL2 ℚ pglJ • (∞ : OnePoint ℚ)) := by
          rw [pgl2zToPGL2_pglJ_smul_infty]
    _ = (pgl2zToPGL2 ℚ pglJ * pgl2zToPGL2 ℚ pglJ) • (∞ : OnePoint ℚ) := by
          rw [mul_smul]
    _ = pgl2zToPGL2 ℚ (pglJ ^ 2) • (∞ : OnePoint ℚ) := by rw [← map_mul, ← sq]
    _ = ∞ := by rw [pglJ_def, pglN_mul_pglS_sq, map_one, one_smul]

/-- `pglJ` acts on nonzero rationals `x ≠ 0` by `x ↦ x⁻¹`. -/
theorem pgl2zToPGL2_pglJ_smul_coe {x : ℚ} (hx : x ≠ 0) :
    pgl2zToPGL2 ℚ pglJ • (x : OnePoint ℚ) = ((x⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [pglJ_def, pglS_def, pglN_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul,
    pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [hx, ModularGroup.coe_S, Matrix.SpecialLinearGroup.toGL, Matrix.mul_apply,
    Fin.sum_univ_two, diagOneNegOneGL_apply, div_eq_inv_mul]

/-- `pglT` fixes `∞ : OnePoint ℚ`. -/
@[simp]
theorem pgl2zToPGL2_pglT_smul_infty :
    pgl2zToPGL2 ℚ pglT • (∞ : OnePoint ℚ) = ∞ := by
  rw [pglT_def, pgl2zToPGL2_toPGL_smul, psl2zToPSL2_mk,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
  simp [ModularGroup.coe_T]

/-- `pglT ^ k` acts on `x : ℚ` as translation `x + k`. -/
theorem psl2zToPSL2_T_zpow_smul_coe (k : ℤ) (x : ℚ) :
    psl2zToPSL2 ℚ ((T : PSL(2, ℤ)) ^ k) • (x : OnePoint ℚ) = ((x + k : ℚ) : OnePoint ℚ) := by
  rw [← QuotientGroup.mk_zpow, psl2zToPSL2_mk, OnePoint.pslMk_smul,
    OnePoint.smul_some_eq_ite]
  have hk_coe : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) (T ^ k) :
      Matrix (Fin 2) (Fin 2) ℚ) = !![1, (k : ℚ); 0, 1] := by
    have hTk : ((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] :=
      ModularGroup.coe_T_zpow k
    ext i j
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom]
    change (((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = !![1, (k : ℚ); 0, 1] i j
    rw [hTk]
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hk_coe]
  simp

/-- `PSL(2, ℤ)` acts transitively on `OnePoint ℚ` (in particular every `x : OnePoint ℚ` lies in
the orbit of `∞`). -/
theorem exists_psl2z_smul_infty_eq (x : OnePoint ℚ) :
    ∃ M : PSL(2, ℤ), psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = x := by
  cases x with
  | infty => exact ⟨1, by simp⟩
  | coe r =>
    let b : ℤ := -(Int.gcdB r.num r.den)
    let d : ℤ := Int.gcdA r.num r.den
    have hdet : r.num * d - b * (r.den : ℤ) = 1 := by
      have hg := Int.gcd_eq_gcd_ab r.num r.den
      rw [show (r.num.gcd r.den : ℤ) = 1 from by exact_mod_cast r.reduced] at hg
      dsimp [b, d]
      linarith
    let A : SL(2, ℤ) :=
      ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => r.num
        | 0, 1 => b
        | 1, 0 => (r.den : ℤ)
        | 1, 1 => d, by rw [Matrix.det_fin_two]; exact hdet⟩
    refine ⟨A, ?_⟩
    rw [psl2zToPSL2_mk, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
    refine ⟨by simp [A, r.den_nz], ?_⟩
    have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    simp only [A, Matrix.of_apply]
    calc
      (r.num : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := (div_mul_cancel₀ _ hden0).symm
      _ = (r : ℚ) * (r.den : ℚ) := by
        congr 1
        exact Rat.num_div_den r

/-- The stabilizer of `∞ : OnePoint ℚ` in `PSL(2, ℤ)` is the cyclic subgroup generated by `T`. -/
theorem mem_stabilizer_psl2z_infty_iff (M : PSL(2, ℤ)) :
    psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = ∞ ↔
      ∃ k : ℤ, M = (T : PSL(2, ℤ)) ^ k := by
  constructor
  · intro hM
    induction M using QuotientGroup.induction_on with | H A =>
    rw [psl2zToPSL2_mk, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hM
    have h10 : A 1 0 = 0 := by simpa using hM
    have hdet : A 0 0 * A 1 1 = 1 := by
      have h := A.property
      rw [Matrix.det_fin_two, h10] at h
      linarith
    have hdiag : (A 0 0 = 1 ∧ A 1 1 = 1) ∨ (A 0 0 = -1 ∧ A 1 1 = -1) := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
    rcases hdiag with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨A 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      refine Or.inl ?_
      rw [inv_mul_eq_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h0, h1, h10]
    · refine ⟨-A 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq,
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      refine Or.inr ?_
      rw [inv_mul_eq_iff_eq_mul, mul_neg_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h0, h1, h10]
  · rintro ⟨k, rfl⟩
    have hTk : ((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] :=
      ModularGroup.coe_T_zpow k
    rw [← QuotientGroup.mk_zpow, psl2zToPSL2_mk,
      Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom]
    change (((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ) = 0
    simp [hTk]

/-- The stabilizer of `∞ : OnePoint ℚ` in `PGL(2, ℤ)` is generated by `pglT` and `pglN`. -/
theorem mem_stabilizer_pgl2z_infty_iff (M : PGL(2, ℤ)) :
    pgl2zToPGL2 ℚ M • (∞ : OnePoint ℚ) = ∞ ↔
      ∃ (k : ℤ) (b : Bool), M = pglT ^ k * (if b then pglN else 1) := by
  constructor
  · intro hM
    rw [pglPSLPart_spec M] at hM
    split_ifs at hM with hd
    · rw [map_mul, mul_smul, pgl2zToPGL2_pglN_smul_infty, pgl2zToPGL2_toPGL_smul,
        mem_stabilizer_psl2z_infty_iff] at hM
      obtain ⟨k, hk⟩ := hM
      refine ⟨k, true, ?_⟩
      rw [pglPSLPart_spec M, ite_eq_left hd, hk, pglT_def, map_zpow]; rfl
    · rw [mul_one, pgl2zToPGL2_toPGL_smul, mem_stabilizer_psl2z_infty_iff] at hM
      obtain ⟨k, hk⟩ := hM
      refine ⟨k, false, ?_⟩
      rw [pglPSLPart_spec M, ite_eq_right hd, hk, pglT_def, map_zpow]; rfl
  · rintro ⟨k, b, rfl⟩
    have hk : pgl2zToPGL2 ℚ (pglT ^ k) • (∞ : OnePoint ℚ) = ∞ := by
      rw [pglT_def, ← map_zpow, pgl2zToPGL2_toPGL_smul, mem_stabilizer_psl2z_infty_iff]
      exact ⟨k, rfl⟩
    rw [map_mul, mul_smul]
    rcases b with _ | _
    · simpa using hk
    · simpa [pgl2zToPGL2_pglN_smul_infty] using hk

/-- Non-vacuity negative witness: `pglS` moves `∞` to `0 ≠ ∞`. -/
theorem pgl2zToPGL2_pglS_smul_infty_ne :
    pgl2zToPGL2 ℚ pglS • (∞ : OnePoint ℚ) ≠ ∞ := by
  rw [pglS_def, pgl2zToPGL2_toPGL_smul, psl2zToPSL2_mk, ne_eq,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
  simp [ModularGroup.coe_S]

end CuspStabilizer

end ModularGroup
