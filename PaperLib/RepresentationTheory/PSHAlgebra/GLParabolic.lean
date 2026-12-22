module

public import TauCeti.RepresentationTheory.Tensor.External
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.CategoryTheory.Simple.Classes
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Restriction
public import TauCeti.RepresentationTheory.Invariants

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.CharacterTable.SimpleModuleCount
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor

/-!
# Parabolic Subgroups, Levi Decompositions, and Harish-Chandra Adjointness for $\mathrm{GL}_n$

Standard two-block parabolic subgroups $P_{a,b} \le \mathrm{GL}_{a+b}(R)$, unipotent radicals
$U_{a,b}$, Levi embeddings and projections
$\mathrm{GL}_a(R) \times \mathrm{GL}_b(R) \leftrightarrows P_{a,b}$, left half-identity parabolic
subgroups $P_{a,b}^{\mathrm{left}}$, finite-ring cardinalities, outer tensor classification on
`TauCeti.SimpleClasses`, and Harish-Chandra parabolic induction, restriction, and adjointness on
`FDRep` under standard Lean axioms.

## Main declarations

- `RepresentationTheory.PSHAlgebra.glCast`, `RepresentationTheory.PSHAlgebra.reindexGL`,
  `RepresentationTheory.PSHAlgebra.glPerm`, `RepresentationTheory.PSHAlgebra.glTranspose`,
  `RepresentationTheory.PSHAlgebra.upperBlockGL`: dimension casts, reindexing, permutation
  matrices, transposition, and block upper-triangular constructors on
  `Matrix.GeneralLinearGroup`.
- `RepresentationTheory.PSHAlgebra.glParabolic`,
  `RepresentationTheory.PSHAlgebra.glUnipotentRadical`,
  `RepresentationTheory.PSHAlgebra.glLeviInl`, `RepresentationTheory.PSHAlgebra.glLeviProj`,
  `RepresentationTheory.PSHAlgebra.glUnipotentEquiv`,
  `RepresentationTheory.PSHAlgebra.glLeviUnipotentEquiv`,
  `RepresentationTheory.PSHAlgebra.glLeftParabolic`,
  `RepresentationTheory.PSHAlgebra.glLeftLeviInl`,
  `RepresentationTheory.PSHAlgebra.glLeftLeviProj`,
  `RepresentationTheory.PSHAlgebra.glLeftParabolicEquiv`: standard two-block parabolic subgroups,
  unipotent radicals, Levi embeddings and projections, semidirect decompositions, and left
  half-identity parabolic subgroups.
- `RepresentationTheory.PSHAlgebra.card_glUnipotentRadical`,
  `RepresentationTheory.PSHAlgebra.card_glParabolic`: cardinalities of $U_{a,b}$ and $P_{a,b}$ over
  a finite commutative ring.
- `RepresentationTheory.PSHAlgebra.outerTensor`,
  `RepresentationTheory.PSHAlgebra.outerTensorSimpleEquiv`,
  `RepresentationTheory.PSHAlgebra.glParabolicInd`,
  `RepresentationTheory.PSHAlgebra.glParabolicRes`,
  `RepresentationTheory.PSHAlgebra.glParabolicHomEquiv`,
  `RepresentationTheory.PSHAlgebra.finrank_hom_glParabolicInd`: outer tensor products, irreducible
  product classification on `TauCeti.SimpleClasses`, Harish-Chandra parabolic induction and
  restriction, and Harish-Chandra adjointness.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix

universe u v

/-! ### Dimension casts, block upper-triangular matrices, permutations, and transpose -/

section MatrixInfrastructure

private lemma block_decompose {R : Type u} {a b : ℕ} (M : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M =
      Matrix.fromBlocks
        (M.submatrix (Fin.castAdd b) (Fin.castAdd b))
        (M.submatrix (Fin.castAdd b) (Fin.natAdd a))
        (M.submatrix (Fin.natAdd a) (Fin.castAdd b))
        (M.submatrix (Fin.natAdd a) (Fin.natAdd a)) := by
  ext (i | i) (j | j) <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply]

variable {R : Type u} [CommRing R]

/-- Dimension-cast group isomorphism `GL (Fin n) R ≃* GL (Fin m) R` along `h : n = m`. -/
def glCast {n m : ℕ} (h : n = m) :
    Matrix.GeneralLinearGroup (Fin n) R ≃* Matrix.GeneralLinearGroup (Fin m) R := by
  subst h; exact MulEquiv.refl _

@[simp, grind =]
lemma glCast_rfl {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R) : glCast rfl g = g := rfl

@[simp, grind =]
lemma glCast_symm {n m : ℕ} (h : n = m) :
    (glCast (R := R) h).symm = glCast h.symm := by subst h; rfl

@[simp, grind =]
lemma glCast_glCast {n m k : ℕ} (h₁ : n = m) (h₂ : m = k)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glCast h₂ (glCast h₁ g) = glCast (h₁.trans h₂) g := by subst h₁; subst h₂; rfl

lemma glCast_apply_coe {n m : ℕ} (h : n = m) (g : Matrix.GeneralLinearGroup (Fin n) R)
    (i j : Fin m) :
    (glCast h g).val i j = g.val (Fin.cast h.symm i) (Fin.cast h.symm j) := by subst h; rfl

/-- Group isomorphism `GL m R ≃* GL n R` induced by a bijection `e : m ≃ n`. -/
def reindexGL {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) : Matrix.GeneralLinearGroup m R ≃* Matrix.GeneralLinearGroup n R :=
  Matrix.GeneralLinearGroup.reindex R e

@[simp, grind =]
lemma reindexGL_apply_coe {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (g : Matrix.GeneralLinearGroup m R) :
    (reindexGL e g).val = Matrix.reindex e e g.val := rfl

variable (R) in
/-- Permutation matrix in `GL n R` sending basis vector `j` to `σ j`. -/
def glPerm {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : Matrix.GeneralLinearGroup n R where
  val := σ⁻¹.permMatrix R
  inv := σ.permMatrix R
  val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

lemma glPerm_coe_apply {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) :
    (glPerm R σ).val i j = if σ⁻¹ i = j then 1 else 0 := by
  simp [glPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

@[simp]
lemma glPerm_inv {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (glPerm R σ)⁻¹ = glPerm R σ⁻¹ := by
  apply Units.ext; simp [glPerm]

lemma glPerm_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (v : n → R) :
    (glPerm R σ).val *ᵥ v = fun i ↦ v (σ.symm i) := by
  change σ⁻¹.permMatrix R *ᵥ v = _
  rw [Matrix.permMatrix_mulVec]; rfl

lemma glPerm_conj_coe {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (g : Matrix.GeneralLinearGroup n R) :
    (glPerm R σ * g * (glPerm R σ)⁻¹).val = Matrix.reindex σ σ g.val := by
  ext i j
  rw [glPerm_inv, Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((glPerm R σ).val * g.val * (glPerm R σ⁻¹).val) i j = _
  simp only [Matrix.mul_apply, glPerm_coe_apply, Equiv.Perm.inv_def, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h.symm) hk
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using congrArg σ.symm h) hk
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Matrix transpose on `Matrix.GeneralLinearGroup n R`. -/
def glTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n R) : Matrix.GeneralLinearGroup n R :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv n g).unop

@[simp, grind =]
lemma glTranspose_coe {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n R) : (glTranspose g).val = g.valᵀ :=
  Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv n g

@[simp, grind =]
lemma glTranspose_glTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n R) : glTranspose (glTranspose g) = g :=
  Units.ext (Matrix.transpose_transpose g.val)

@[simp, grind =]
lemma glTranspose_one {n : Type*} [Fintype n] [DecidableEq n] :
    glTranspose (1 : Matrix.GeneralLinearGroup n R) = 1 :=
  Units.ext Matrix.transpose_one

lemma glTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (g h : Matrix.GeneralLinearGroup n R) :
    glTranspose (g * h) = glTranspose h * glTranspose g :=
  Units.ext (Matrix.transpose_mul g.val h.val)

lemma glTranspose_inv {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n R) : glTranspose g⁻¹ = (glTranspose g)⁻¹ := by
  apply mul_left_cancel (a := glTranspose g)
  rw [← glTranspose_mul, inv_mul_cancel, glTranspose_one, mul_inv_cancel]

lemma glCast_glTranspose {n m : ℕ} (h : n = m) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose (glCast h g) = glCast h (glTranspose g) := by subst h; rfl

private lemma nonsingInvUnit_coe {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (h : IsUnit M.det) : (Matrix.nonsingInvUnit M h).val = M := rfl

/-- Both diagonal blocks of an invertible block upper-triangular matrix have unit determinant. -/
lemma upperBlock_isUnit_diag {a b : ℕ} (g : Matrix.GeneralLinearGroup (Fin (a + b)) R)
    (hg : ∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) :
    IsUnit (g.val.submatrix (Fin.castAdd b) (Fin.castAdd b)).det ∧
      IsUnit (g.val.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
  have h0 : g.val.submatrix (Fin.natAdd a) (Fin.castAdd b) = 0 := by ext i j; exact hg i j
  have hdet : g.val.det =
      (g.val.submatrix (Fin.castAdd b) (Fin.castAdd b)).det *
        (g.val.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm g.val, block_decompose, h0,
      Matrix.det_fromBlocks_zero₂₁]
  exact IsUnit.mul_iff.mp (hdet ▸ (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)

/-- Block upper-triangular matrix in `GL (Fin (a + b)) R` with diagonal blocks `uA`, `uD` and
upper-right block `X`. -/
def upperBlockGL {a b : ℕ} (uA : Matrix.GeneralLinearGroup (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (uD : Matrix.GeneralLinearGroup (Fin b) R) :
    Matrix.GeneralLinearGroup (Fin (a + b)) R :=
  reindexGL finSumFinEquiv
    { val := Matrix.fromBlocks uA.val X 0 uD.val
      inv := Matrix.fromBlocks uA.inv (-(uA.inv * X * uD.inv)) 0 uD.inv
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_neg, neg_zero, zero_add,
          ← Matrix.mul_assoc]
        rw [uA.val_inv, uD.val_inv, Matrix.one_mul, neg_add_cancel, Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.neg_mul, zero_add,
          Matrix.mul_assoc]
        rw [uA.inv_val, uD.inv_val, Matrix.mul_one, add_neg_cancel, Matrix.fromBlocks_one] }

@[simp, grind =]
lemma upperBlockGL_coe_ul {a b : ℕ} (uA : Matrix.GeneralLinearGroup (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (uD : Matrix.GeneralLinearGroup (Fin b) R) (i j : Fin a) :
    (upperBlockGL uA X uD).val (Fin.castAdd b i) (Fin.castAdd b j) = uA.val i j := by
  simp [upperBlockGL, Matrix.reindex_apply]

@[simp, grind =]
lemma upperBlockGL_coe_ur {a b : ℕ} (uA : Matrix.GeneralLinearGroup (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (uD : Matrix.GeneralLinearGroup (Fin b) R)
    (i : Fin a) (j : Fin b) :
    (upperBlockGL uA X uD).val (Fin.castAdd b i) (Fin.natAdd a j) = X i j := by
  simp [upperBlockGL, Matrix.reindex_apply]

@[simp, grind =]
lemma upperBlockGL_coe_ll {a b : ℕ} (uA : Matrix.GeneralLinearGroup (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (uD : Matrix.GeneralLinearGroup (Fin b) R)
    (i : Fin b) (j : Fin a) :
    (upperBlockGL uA X uD).val (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [upperBlockGL, Matrix.reindex_apply]

@[simp, grind =]
lemma upperBlockGL_coe_lr {a b : ℕ} (uA : Matrix.GeneralLinearGroup (Fin a) R)
    (X : Matrix (Fin a) (Fin b) R) (uD : Matrix.GeneralLinearGroup (Fin b) R) (i j : Fin b) :
    (upperBlockGL uA X uD).val (Fin.natAdd a i) (Fin.natAdd a j) = uD.val i j := by
  simp [upperBlockGL, Matrix.reindex_apply]

lemma upperBlockGL_mul {a b : ℕ}
    (uA₁ uA₂ : Matrix.GeneralLinearGroup (Fin a) R) (X₁ X₂ : Matrix (Fin a) (Fin b) R)
    (uD₁ uD₂ : Matrix.GeneralLinearGroup (Fin b) R) :
    upperBlockGL uA₁ X₁ uD₁ * upperBlockGL uA₂ X₂ uD₂ =
      upperBlockGL (uA₁ * uA₂) (uA₁.val * X₂ + X₁ * uD₂.val) (uD₁ * uD₂) := by
  apply Units.ext
  change (reindexGL finSumFinEquiv _ * reindexGL finSumFinEquiv _).val =
    (reindexGL finSumFinEquiv _).val
  rw [← map_mul]
  refine congrArg (fun u ↦ (reindexGL (R := R) finSumFinEquiv u).val) (Units.ext ?_)
  change Matrix.fromBlocks uA₁.val X₁ 0 uD₁.val * Matrix.fromBlocks uA₂.val X₂ 0 uD₂.val =
    Matrix.fromBlocks (uA₁.val * uA₂.val) (uA₁.val * X₂ + X₁ * uD₂.val) 0 (uD₁.val * uD₂.val)
  rw [Matrix.fromBlocks_multiply]; simp

lemma upperBlockGL_one {a b : ℕ} :
    upperBlockGL (1 : Matrix.GeneralLinearGroup (Fin a) R) 0
      (1 : Matrix.GeneralLinearGroup (Fin b) R) = 1 := by
  apply Units.ext; ext i j
  obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [Matrix.one_apply, Fin.ext_iff] <;> omega

end MatrixInfrastructure

/-! ### Two-block parabolic subgroups, unipotent radicals, Levi projections, and half-identity -/

section ParabolicSubgroups

variable (R : Type u) [CommRing R]

/-- Standard two-block parabolic subgroup $P_{a,b} \le \mathrm{GL}_{a+b}(R)$ of invertible
matrices whose lower-left $b \times a$ block vanishes. -/
def glParabolic (a b : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b)) R) where
  carrier := {g | ∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0}
  one_mem' i j := by
    change (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) (Fin.natAdd a i) (Fin.castAdd b j) = 0
    rw [Matrix.one_apply_ne]; intro h; have := congrArg Fin.val h; simp at this; omega
  mul_mem' {g h} hg hh i j := by
    have hg' : ∀ (r : Fin b) (c : Fin a), g.val (Fin.natAdd a r) (Fin.castAdd b c) = 0 := hg
    have hh' : ∀ (r : Fin b) (c : Fin a), h.val (Fin.natAdd a r) (Fin.castAdd b c) = 0 := hh
    change (g.val * h.val) (Fin.natAdd a i) (Fin.castAdd b j) = 0
    rw [Matrix.mul_apply, ← Fintype.sum_equiv finSumFinEquiv
      (fun k ↦ g.val (Fin.natAdd a i) (finSumFinEquiv k) *
        h.val (finSumFinEquiv k) (Fin.castAdd b j)) _ fun _ ↦ rfl, Fintype.sum_sum_type]
    simp [hg', hh']
  inv_mem' {g} hg := by
    have hg' : ∀ (r : Fin b) (c : Fin a), g.val (Fin.natAdd a r) (Fin.castAdd b c) = 0 := hg
    rcases upperBlock_isUnit_diag g hg with ⟨hA, hD⟩
    let uA : Matrix.GeneralLinearGroup (Fin a) R := Matrix.nonsingInvUnit _ hA
    let uD : Matrix.GeneralLinearGroup (Fin b) R := Matrix.nonsingInvUnit _ hD
    let X : Matrix (Fin a) (Fin b) R := g.val.submatrix (Fin.castAdd b) (Fin.natAdd a)
    have hge : g = upperBlockGL uA X uD := by
      apply Units.ext; ext i j
      obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;>
        simp [uA, uD, X, hg', nonsingInvUnit_coe]
    have hinv : g⁻¹ = upperBlockGL uA⁻¹ (-(uA⁻¹.val * X * uD⁻¹.val)) uD⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [hge, upperBlockGL_mul, mul_inv_cancel, mul_inv_cancel, Matrix.mul_neg,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      change upperBlockGL 1 (-((uA.val * uA.inv) * X * uD.inv) + X * uD.inv) 1 = 1
      rw [uA.val_inv, Matrix.one_mul, neg_add_cancel, upperBlockGL_one]
    rw [hinv]; exact fun i j ↦ upperBlockGL_coe_ll _ _ _ i j

variable {R} in
@[simp, grind =]
lemma mem_glParabolic_iff {a b : ℕ} {g : Matrix.GeneralLinearGroup (Fin (a + b)) R} :
    g ∈ glParabolic R a b ↔
      ∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0 := Iff.rfl

private lemma eq_upperBlockGL_of_unipotent {a b : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin (a + b)) R}
    (h1 : ∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0)
    (h2 : ∀ i j : Fin a, g.val (Fin.castAdd b i) (Fin.castAdd b j) =
      (1 : Matrix (Fin a) (Fin a) R) i j)
    (h3 : ∀ i j : Fin b, g.val (Fin.natAdd a i) (Fin.natAdd a j) =
      (1 : Matrix (Fin b) (Fin b) R) i j) :
    g = upperBlockGL 1 (g.val.submatrix (Fin.castAdd b) (Fin.natAdd a)) 1 := by
  apply Units.ext; ext i j
  obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h1, h2, h3]

/-- Unipotent radical $U_{a,b} \le P_{a,b} \le \mathrm{GL}_{a+b}(R)$ of block upper-triangular
matrices with identity diagonal blocks $I_a$ and $I_b$. -/
def glUnipotentRadical (a b : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b)) R) where
  carrier := {g |
    (∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) ∧
    (∀ i j : Fin a, g.val (Fin.castAdd b i) (Fin.castAdd b j) =
      (1 : Matrix (Fin a) (Fin a) R) i j) ∧
    (∀ i j : Fin b, g.val (Fin.natAdd a i) (Fin.natAdd a j) =
      (1 : Matrix (Fin b) (Fin b) R) i j)}
  one_mem' := ⟨(glParabolic R a b).one_mem,
    fun i j ↦ by change (1 : Matrix _ _ R) _ _ = _; simp [Matrix.one_apply],
    fun i j ↦ by change (1 : Matrix _ _ R) _ _ = _; simp [Matrix.one_apply]⟩
  mul_mem' {g h} hg hh := by
    rw [eq_upperBlockGL_of_unipotent R hg.1 hg.2.1 hg.2.2,
      eq_upperBlockGL_of_unipotent R hh.1 hh.2.1 hh.2.2, upperBlockGL_mul, one_mul, one_mul]
    exact ⟨fun i j ↦ upperBlockGL_coe_ll _ _ _ i j, fun i j ↦ upperBlockGL_coe_ul _ _ _ i j,
      fun i j ↦ upperBlockGL_coe_lr _ _ _ i j⟩
  inv_mem' {g} hg := by
    let X : Matrix (Fin a) (Fin b) R := g.val.submatrix (Fin.castAdd b) (Fin.natAdd a)
    have hinv : g⁻¹ = upperBlockGL 1 (-X) 1 := by
      apply inv_eq_of_mul_eq_one_right
      rw [eq_upperBlockGL_of_unipotent R hg.1 hg.2.1 hg.2.2, upperBlockGL_mul, one_mul, one_mul]
      change upperBlockGL 1 (1 * -X + X * 1) 1 = 1
      rw [Matrix.one_mul, Matrix.mul_one, neg_add_cancel, upperBlockGL_one]
    rw [hinv]
    exact ⟨fun i j ↦ upperBlockGL_coe_ll _ _ _ i j, fun i j ↦ upperBlockGL_coe_ul _ _ _ i j,
      fun i j ↦ upperBlockGL_coe_lr _ _ _ i j⟩

variable {R} in
@[simp, grind =]
lemma mem_glUnipotentRadical_iff {a b : ℕ} {g : Matrix.GeneralLinearGroup (Fin (a + b)) R} :
    g ∈ glUnipotentRadical R a b ↔
      (∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) ∧
      (∀ i j : Fin a, g.val (Fin.castAdd b i) (Fin.castAdd b j) =
        (1 : Matrix (Fin a) (Fin a) R) i j) ∧
      (∀ i j : Fin b, g.val (Fin.natAdd a i) (Fin.natAdd a j) =
        (1 : Matrix (Fin b) (Fin b) R) i j) := Iff.rfl

lemma glUnipotentRadical_le_glParabolic (a b : ℕ) :
    glUnipotentRadical R a b ≤ glParabolic R a b := fun _ hg ↦ hg.1

/-- Canonical bijection `Matrix (Fin a) (Fin b) R ≃ glUnipotentRadical R a b` sending `X` to the
block unitriangular matrix with upper-right block `X`. -/
def glUnipotentEquiv (a b : ℕ) :
    Matrix (Fin a) (Fin b) R ≃ glUnipotentRadical R a b where
  toFun X := ⟨upperBlockGL 1 X 1,
    fun i j ↦ upperBlockGL_coe_ll _ _ _ i j, fun i j ↦ upperBlockGL_coe_ul _ _ _ i j,
    fun i j ↦ upperBlockGL_coe_lr _ _ _ i j⟩
  invFun u := u.val.val.submatrix (Fin.castAdd b) (Fin.natAdd a)
  left_inv X := by ext i j; exact upperBlockGL_coe_ur 1 X 1 i j
  right_inv u := Subtype.ext <| Units.ext <| by
    ext i j
    obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;>
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, u.property.1, u.property.2.1,
        u.property.2.2]

/-- Block-diagonal Levi embedding $\iota_{a,b} : \mathrm{GL}_a(R) \times \mathrm{GL}_b(R)
\to P_{a,b}$. -/
def glLeviInl (a b : ℕ) :
    Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R →*
      glParabolic R a b where
  toFun p := ⟨upperBlockGL p.1 0 p.2, fun i j ↦ upperBlockGL_coe_ll p.1 0 p.2 i j⟩
  map_one' := Subtype.ext upperBlockGL_one
  map_mul' p q := Subtype.ext <| by
    change upperBlockGL (p.1 * q.1) 0 (p.2 * q.2) =
      upperBlockGL p.1 0 p.2 * upperBlockGL q.1 0 q.2
    rw [upperBlockGL_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]

variable {R} in
@[simp, grind =]
lemma coe_glLeviInl_apply {a b : ℕ}
    (p : Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R) :
    (glLeviInl R a b p : Matrix.GeneralLinearGroup (Fin (a + b)) R) = upperBlockGL p.1 0 p.2 :=
  rfl

lemma glLeviInl_injective (a b : ℕ) : Function.Injective (glLeviInl R a b) := by
  rintro ⟨A₁, D₁⟩ ⟨A₂, D₂⟩ h
  have hval := congrArg Subtype.val h
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j
    simpa [glLeviInl] using
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin (a + b)) R ↦
        g.val (Fin.castAdd b i) (Fin.castAdd b j)) hval
  · ext i j
    simpa [glLeviInl] using
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin (a + b)) R ↦
        g.val (Fin.natAdd a i) (Fin.natAdd a j)) hval

/-- Levi projection $\pi_{a,b} : P_{a,b} \to \mathrm{GL}_a(R) \times \mathrm{GL}_b(R)$ extracting
the invertible diagonal blocks. -/
noncomputable def glLeviProj (a b : ℕ) :
    glParabolic R a b →*
      Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R where
  toFun g :=
    (Matrix.nonsingInvUnit _ (upperBlock_isUnit_diag g.val g.property).1,
     Matrix.nonsingInvUnit _ (upperBlock_isUnit_diag g.val g.property).2)
  map_one' := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · ext i j
      change (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) (Fin.castAdd b i) (Fin.castAdd b j) =
        (1 : Matrix (Fin a) (Fin a) R) i j
      simp [Matrix.one_apply]
    · ext i j
      change (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) (Fin.natAdd a i) (Fin.natAdd a j) =
        (1 : Matrix (Fin b) (Fin b) R) i j
      simp [Matrix.one_apply]
  map_mul' g h := by
    have hg : ∀ (r : Fin b) (c : Fin a), g.val.val (Fin.natAdd a r) (Fin.castAdd b c) = 0 :=
      g.property
    have hh : ∀ (r : Fin b) (c : Fin a), h.val.val (Fin.natAdd a r) (Fin.castAdd b c) = 0 :=
      h.property
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · ext i j
      change (g.val.val * h.val.val) (Fin.castAdd b i) (Fin.castAdd b j) =
        (g.val.val.submatrix (Fin.castAdd b) (Fin.castAdd b) *
          h.val.val.submatrix (Fin.castAdd b) (Fin.castAdd b)) i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_equiv finSumFinEquiv
        (fun k ↦ g.val.val (Fin.castAdd b i) (finSumFinEquiv k) *
          h.val.val (finSumFinEquiv k) (Fin.castAdd b j)) _ fun _ ↦ rfl, Fintype.sum_sum_type]
      simp [hh]
    · ext i j
      change (g.val.val * h.val.val) (Fin.natAdd a i) (Fin.natAdd a j) =
        (g.val.val.submatrix (Fin.natAdd a) (Fin.natAdd a) *
          h.val.val.submatrix (Fin.natAdd a) (Fin.natAdd a)) i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_equiv finSumFinEquiv
        (fun k ↦ g.val.val (Fin.natAdd a i) (finSumFinEquiv k) *
          h.val.val (finSumFinEquiv k) (Fin.natAdd a j)) _ fun _ ↦ rfl, Fintype.sum_sum_type]
      simp [hg]

variable {R} in
@[simp, grind =]
lemma glLeviProj_fst_coe {a b : ℕ} (g : glParabolic R a b) (i j : Fin a) :
    ((glLeviProj R a b g).1).val i j = g.val.val (Fin.castAdd b i) (Fin.castAdd b j) := rfl

variable {R} in
@[simp, grind =]
lemma glLeviProj_snd_coe {a b : ℕ} (g : glParabolic R a b) (i j : Fin b) :
    ((glLeviProj R a b g).2).val i j = g.val.val (Fin.natAdd a i) (Fin.natAdd a j) := rfl

/-- `glLeviProj` splits `glLeviInl`. -/
@[simp, grind =]
lemma glLeviProj_glLeviInl (a b : ℕ)
    (p : Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R) :
    glLeviProj R a b (glLeviInl R a b p) = p :=
  Prod.ext (Units.ext <| by ext i j; exact upperBlockGL_coe_ul p.1 0 p.2 i j)
    (Units.ext <| by ext i j; exact upperBlockGL_coe_lr p.1 0 p.2 i j)

/-- The Levi projection $\pi_{a,b}$ is surjective. -/
theorem glLeviProj_surjective (a b : ℕ) : Function.Surjective (glLeviProj R a b) :=
  fun p ↦ ⟨glLeviInl R a b p, glLeviProj_glLeviInl R a b p⟩

variable {R} in
lemma mem_ker_glLeviProj_iff {a b : ℕ} (g : glParabolic R a b) :
    g ∈ (glLeviProj R a b).ker ↔ g.val ∈ glUnipotentRadical R a b := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun hg ↦ ⟨g.property,
      fun i j ↦ congrFun (congrFun (congrArg (fun p ↦ p.1.val) hg) i) j,
      fun i j ↦ congrFun (congrFun (congrArg (fun p ↦ p.2.val) hg) i) j⟩,
    fun hg ↦ Prod.ext (Units.ext <| by ext i j; exact hg.2.1 i j)
      (Units.ext <| by ext i j; exact hg.2.2 i j)⟩

/-- The kernel of the Levi projection $\pi_{a,b}$ is the unipotent radical $U_{a,b}$ inside
$P_{a,b}$. -/
theorem ker_glLeviProj (a b : ℕ) :
    (glLeviProj R a b).ker = (glUnipotentRadical R a b).subgroupOf (glParabolic R a b) := by
  ext g; exact mem_ker_glLeviProj_iff g

/-- Normal-subgroup instance on `(glUnipotentRadical R a b).subgroupOf (glParabolic R a b)`. -/
instance instNormalGlUnipotentRadicalSubgroupOf (a b : ℕ) :
    ((glUnipotentRadical R a b).subgroupOf (glParabolic R a b)).Normal := by
  rw [← ker_glLeviProj R a b]; infer_instance

lemma glParabolic_conj_unipotent {a b : ℕ}
    (p : glParabolic R a b) (u : glUnipotentRadical R a b) :
    p.val * u.val * p.val⁻¹ ∈ glUnipotentRadical R a b := by
  let u' : glParabolic R a b := ⟨u.val, glUnipotentRadical_le_glParabolic R a b u.property⟩
  have hu' : u' ∈ (glLeviProj R a b).ker := (mem_ker_glLeviProj_iff u').mpr u.property
  exact (mem_ker_glLeviProj_iff (p * u' * p⁻¹)).mp <| by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hu', mul_one,
      mul_inv_cancel]

/-- Semidirect-product bijection $(\mathrm{GL}_a(R) \times \mathrm{GL}_b(R)) \times U_{a,b}
\simeq P_{a,b}$ sending $(l, u)$ to $\iota_{a,b}(l) u$. -/
noncomputable def glLeviUnipotentEquiv (a b : ℕ) :
    (Matrix.GeneralLinearGroup (Fin a) R × Matrix.GeneralLinearGroup (Fin b) R) ×
      glUnipotentRadical R a b ≃ glParabolic R a b where
  toFun p := glLeviInl R a b p.1 * ⟨p.2.val, glUnipotentRadical_le_glParabolic R a b p.2.property⟩
  invFun g := (glLeviProj R a b g,
    ⟨((glLeviInl R a b (glLeviProj R a b g))⁻¹ * g).val,
      (mem_ker_glLeviProj_iff ((glLeviInl R a b (glLeviProj R a b g))⁻¹ * g)).mp <| by
        rw [MonoidHom.mem_ker, map_mul, map_inv, glLeviProj_glLeviInl, inv_mul_cancel]⟩)
  left_inv p := by
    let u : glParabolic R a b := ⟨p.2.val, glUnipotentRadical_le_glParabolic R a b p.2.property⟩
    have hproj : glLeviProj R a b (glLeviInl R a b p.1 * u) = p.1 := by
      rw [map_mul, glLeviProj_glLeviInl,
        MonoidHom.mem_ker.mp ((mem_ker_glLeviProj_iff u).mpr p.2.property), mul_one]
    exact Prod.ext hproj (Subtype.ext <| by
      change ((glLeviInl R a b (glLeviProj R a b (glLeviInl R a b p.1 * u)))⁻¹ *
        (glLeviInl R a b p.1 * u)).val = p.2.val
      rw [hproj, inv_mul_cancel_left])
  right_inv g := Subtype.ext <| by
    change (glLeviInl R a b (glLeviProj R a b g) *
      ((glLeviInl R a b (glLeviProj R a b g))⁻¹ * g)).val = g.val
    rw [mul_inv_cancel_left]

/-- Left half-identity subgroup $P_{a,b}^{\mathrm{left}} \le \mathrm{GL}_{a+b}(R)$ of block
upper-triangular matrices whose lower-right $b \times b$ block is $I_b$. -/
def glLeftParabolic (a b : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (a + b)) R) where
  carrier := {g |
    (∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) ∧
    (∀ i j : Fin b, g.val (Fin.natAdd a i) (Fin.natAdd a j) =
      (1 : Matrix (Fin b) (Fin b) R) i j)}
  one_mem' := ⟨(glParabolic R a b).one_mem,
    fun i j ↦ by change (1 : Matrix _ _ R) _ _ = _; simp [Matrix.one_apply]⟩
  mul_mem' {g h} hg hh := ⟨(glParabolic R a b).mul_mem hg.1 hh.1, fun i j ↦ by
    have hmul := (glLeviProj R a b).map_mul ⟨g, hg.1⟩ ⟨h, hh.1⟩
    have h1 : (glLeviProj R a b ⟨g, hg.1⟩).2 = 1 := Units.ext (by ext r c; exact hg.2 r c)
    have h2 : (glLeviProj R a b ⟨h, hh.1⟩).2 = 1 := Units.ext (by ext r c; exact hh.2 r c)
    have h2mul : (glLeviProj R a b (⟨g, hg.1⟩ * ⟨h, hh.1⟩)).2 = 1 := by
      rw [hmul, Prod.snd_mul, h1, h2, mul_one]
    exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin b) R ↦ u.val i j) h2mul⟩
  inv_mem' {g} hg := ⟨(glParabolic R a b).inv_mem hg.1, fun i j ↦ by
    have hinv := (glLeviProj R a b).map_inv ⟨g, hg.1⟩
    have h1 : (glLeviProj R a b ⟨g, hg.1⟩).2 = 1 := Units.ext (by ext r c; exact hg.2 r c)
    have h2inv : (glLeviProj R a b (⟨g, hg.1⟩⁻¹)).2 = 1 := by
      rw [hinv, Prod.snd_inv, h1, inv_one]
    exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin b) R ↦ u.val i j) h2inv⟩

variable {R} in
@[simp, grind =]
lemma mem_glLeftParabolic_iff {a b : ℕ} {g : Matrix.GeneralLinearGroup (Fin (a + b)) R} :
    g ∈ glLeftParabolic R a b ↔
      (∀ (i : Fin b) (j : Fin a), g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) ∧
      (∀ i j : Fin b, g.val (Fin.natAdd a i) (Fin.natAdd a j) =
        (1 : Matrix (Fin b) (Fin b) R) i j) := Iff.rfl

lemma glLeftParabolic_le_glParabolic (a b : ℕ) :
    glLeftParabolic R a b ≤ glParabolic R a b := fun _ hg ↦ hg.1

lemma glUnipotentRadical_le_glLeftParabolic (a b : ℕ) :
    glUnipotentRadical R a b ≤ glLeftParabolic R a b := fun _ hg ↦ ⟨hg.1, hg.2.2⟩

/-- Left Levi embedding $\mathrm{GL}_a(R) \to P_{a,b}^{\mathrm{left}}$ sending $A$ to
$\mathrm{diag}(A, I_b)$. -/
def glLeftLeviInl (a b : ℕ) :
    Matrix.GeneralLinearGroup (Fin a) R →* glLeftParabolic R a b where
  toFun A := ⟨upperBlockGL A 0 1,
    fun i j ↦ upperBlockGL_coe_ll A 0 1 i j,
    fun i j ↦ upperBlockGL_coe_lr A 0 1 i j⟩
  map_one' := Subtype.ext upperBlockGL_one
  map_mul' A₁ A₂ := Subtype.ext <| by
    change upperBlockGL (A₁ * A₂) 0 1 = upperBlockGL A₁ 0 1 * upperBlockGL A₂ 0 1
    rw [upperBlockGL_mul, one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Left Levi projection $P_{a,b}^{\mathrm{left}} \to \mathrm{GL}_a(R)$ extracting the upper-left
$a \times a$ invertible block. -/
noncomputable def glLeftLeviProj (a b : ℕ) :
    glLeftParabolic R a b →* Matrix.GeneralLinearGroup (Fin a) R :=
  (MonoidHom.fst _ _).comp
    ((glLeviProj R a b).comp (Subgroup.inclusion (glLeftParabolic_le_glParabolic R a b)))

@[simp, grind =]
lemma glLeftLeviProj_glLeftLeviInl (a b : ℕ) (A : Matrix.GeneralLinearGroup (Fin a) R) :
    glLeftLeviProj R a b (glLeftLeviInl R a b A) = A := by
  change (glLeviProj R a b (glLeviInl R a b (A, 1))).1 = A
  rw [glLeviProj_glLeviInl]

/-- Surjectivity of the left Levi projection $P_{a,b}^{\mathrm{left}} \to \mathrm{GL}_a(R)$. -/
theorem glLeftLeviProj_surjective (a b : ℕ) : Function.Surjective (glLeftLeviProj R a b) :=
  fun A ↦ ⟨glLeftLeviInl R a b A, glLeftLeviProj_glLeftLeviInl R a b A⟩

/-- The kernel of the left Levi projection $P_{a,b}^{\mathrm{left}} \to \mathrm{GL}_a(R)$ is the
unipotent radical $U_{a,b}$ inside $P_{a,b}^{\mathrm{left}}$. -/
theorem ker_glLeftLeviProj (a b : ℕ) :
    (glLeftLeviProj R a b).ker =
      (glUnipotentRadical R a b).subgroupOf (glLeftParabolic R a b) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  exact ⟨fun hg ↦ ⟨g.property.1, fun i j ↦
      congrArg (fun u : Matrix.GeneralLinearGroup (Fin a) R ↦ u.val i j) hg, g.property.2⟩,
    fun hg ↦ Units.ext (by ext i j; exact hg.2.1 i j)⟩

/-- Normal-subgroup instance on `(glUnipotentRadical R a b).subgroupOf (glLeftParabolic R a b)`. -/
instance instNormalGlUnipotentRadicalSubgroupOfLeft (a b : ℕ) :
    ((glUnipotentRadical R a b).subgroupOf (glLeftParabolic R a b)).Normal := by
  rw [← ker_glLeftLeviProj R a b]; infer_instance

/-- Semidirect-product bijection $\mathrm{GL}_a(R) \times U_{a,b} \simeq
P_{a,b}^{\mathrm{left}}$. -/
noncomputable def glLeftParabolicEquiv (a b : ℕ) :
    Matrix.GeneralLinearGroup (Fin a) R × glUnipotentRadical R a b ≃ glLeftParabolic R a b where
  toFun p := glLeftLeviInl R a b p.1 * ⟨p.2.val,
    glUnipotentRadical_le_glLeftParabolic R a b p.2.property⟩
  invFun g := (glLeftLeviProj R a b g,
    ⟨((glLeftLeviInl R a b (glLeftLeviProj R a b g))⁻¹ * g).val, by
      have hm : (glLeftLeviInl R a b (glLeftLeviProj R a b g))⁻¹ * g ∈
          (glLeftLeviProj R a b).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, glLeftLeviProj_glLeftLeviInl, inv_mul_cancel]
      rwa [ker_glLeftLeviProj R a b, Subgroup.mem_subgroupOf] at hm⟩)
  left_inv p := by
    let u : glLeftParabolic R a b :=
      ⟨p.2.val, glUnipotentRadical_le_glLeftParabolic R a b p.2.property⟩
    have hu : u ∈ (glLeftLeviProj R a b).ker := by
      rw [ker_glLeftLeviProj R a b, Subgroup.mem_subgroupOf]; exact p.2.property
    have hproj : glLeftLeviProj R a b (glLeftLeviInl R a b p.1 * u) = p.1 := by
      rw [map_mul, glLeftLeviProj_glLeftLeviInl, MonoidHom.mem_ker.mp hu, mul_one]
    exact Prod.ext hproj (Subtype.ext <| by
      change ((glLeftLeviInl R a b (glLeftLeviProj R a b (glLeftLeviInl R a b p.1 * u)))⁻¹ *
        (glLeftLeviInl R a b p.1 * u)).val = p.2.val
      rw [hproj, inv_mul_cancel_left])
  right_inv g := Subtype.ext <| by
    change (glLeftLeviInl R a b (glLeftLeviProj R a b g) *
      ((glLeftLeviInl R a b (glLeftLeviProj R a b g))⁻¹ * g)).val = g.val
    rw [mul_inv_cancel_left]

end ParabolicSubgroups

section Cardinalities

variable (Fq : Type u) [CommRing Fq] [Fintype Fq]

/-- The unipotent radical $U_{a,b}$ over a finite commutative ring `Fq` has cardinality
$|Fq|^{ab}$. -/
theorem card_glUnipotentRadical (a b : ℕ) :
    Nat.card (glUnipotentRadical Fq a b) = (Fintype.card Fq) ^ (a * b) := by
  rw [← Nat.card_congr (glUnipotentEquiv Fq a b), Nat.card_eq_fintype_card]
  change Fintype.card (Fin a → Fin b → Fq) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The two-block parabolic subgroup $P_{a,b}$ has cardinality
$|Fq|^{ab} \cdot |\mathrm{GL}_a(Fq)| \cdot |\mathrm{GL}_b(Fq)|$. -/
theorem card_glParabolic (a b : ℕ) :
    Nat.card (glParabolic Fq a b) =
      (Fintype.card Fq) ^ (a * b) *
        Nat.card (Matrix.GeneralLinearGroup (Fin a) Fq) *
        Nat.card (Matrix.GeneralLinearGroup (Fin b) Fq) := by
  rw [← Nat.card_congr (glLeviUnipotentEquiv Fq a b), Nat.card_prod, Nat.card_prod,
    card_glUnipotentRadical]
  ring

end Cardinalities

/-! ### Outer tensor classification, Harish-Chandra functors, and adjointness -/

section HarishChandraFunctors

/-- Outer tensor product $V_1 \boxtimes V_2 \in \mathrm{FDRep}_K(G_1 \times G_2)$ of two
finite-dimensional representations. -/
noncomputable abbrev outerTensor {K : Type v} {G₁ G₂ : Type*} [CommRing K]
    [Monoid G₁] [Monoid G₂] (V₁ : FDRep K G₁) (V₂ : FDRep K G₂) : FDRep K (G₁ × G₂) :=
  FDRep.of (Representation.externalTensor V₁.ρ V₂.ρ)

/-- Finiteness of the set `TauCeti.SimpleClasses (FDRep K G)` of isomorphism classes of simple
representations of a finite group `G` over a field `K` of characteristic zero. -/
lemma finite_simpleClasses_fdRep (K : Type v) (G : Type*) [Field K] [CharZero K]
    [Group G] [Finite G] : Finite (TauCeti.SimpleClasses (FDRep K G)) := by
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : Finite (TauCeti.SimpleFDRepClasses K G) :=
    Finite.of_injective _ TauCeti.SimpleFDRepClasses.toSimpleSubmoduleClasses_injective
  let toSimple : TauCeti.SimpleFDRepClasses K G → TauCeti.SimpleClasses (FDRep K G) :=
    TauCeti.SimpleFDRepClasses.lift (fun X ↦ TauCeti.SimpleClasses.classOf X)
      fun X Y _ _ h ↦ (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso X Y).mpr h
  exact Finite.of_surjective toSimple fun S ↦
    ⟨TauCeti.SimpleFDRepClasses.mk S.repr, by
      dsimp only [toSimple]
      rw [TauCeti.SimpleFDRepClasses.lift_mk, TauCeti.SimpleClasses.classOf_repr]⟩

/-- Simplicity of the monoidal unit `𝟙_ (FDRep K G)`. -/
lemma simple_tensorUnit_fdRep (K : Type v) (G : Type*) [Field K] [Monoid G] :
    Simple (𝟙_ (FDRep K G)) := by
  rw [FDRep.simple_iff_isIrreducible]
  change (Representation.trivial K G K).IsIrreducible
  exact Representation.isIrreducible_trivial_self

/-- Simplicity of the outer tensor product of two simple representations over an algebraically
closed field. -/
lemma simple_outerTensor {K : Type v} {G₁ G₂ : Type*} [Field K] [IsAlgClosed K]
    [Group G₁] [Group G₂] (V₁ : FDRep K G₁) (V₂ : FDRep K G₂) [Simple V₁] [Simple V₂] :
    Simple (outerTensor V₁ V₂) := by
  rw [FDRep.simple_iff_isIrreducible]
  exact Representation.isIrreducible_externalTensor V₁.ρ V₂.ρ
    (FDRep.isIrreducible_of_simple V₁) (FDRep.isIrreducible_of_simple V₂)

lemma outerTensorSimple_bijective (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] :
    Function.Bijective
      (fun p : TauCeti.SimpleClasses (FDRep K G₁) × TauCeti.SimpleClasses (FDRep K G₂) ↦
        @TauCeti.SimpleClasses.classOf _ _ _ (outerTensor p.1.repr p.2.repr)
          (simple_outerTensor p.1.repr p.2.repr)) := by
  let _ : Invertible (Nat.card G₁ : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G₂ : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  constructor
  · rintro ⟨ω₁, ω₂⟩ ⟨τ₁, τ₂⟩ heq
    let _ := simple_outerTensor ω₁.repr ω₂.repr
    let _ := simple_outerTensor τ₁.repr τ₂.repr
    have hiso := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp heq
    have heqv := TauCeti.nonempty_fdRepIso_iff.mp hiso
    have := FDRep.isIrreducible_of_simple ω₁.repr
    have := FDRep.isIrreducible_of_simple ω₂.repr
    have := FDRep.isIrreducible_of_simple τ₁.repr
    have := FDRep.isIrreducible_of_simple τ₂.repr
    obtain ⟨h1, h2⟩ := (Representation.nonempty_equiv_externalTensor_iff
      ω₁.repr.ρ ω₂.repr.ρ τ₁.repr.ρ τ₂.repr.ρ).mp heqv
    exact Prod.ext
      ((TauCeti.SimpleClasses.eq_iff_nonempty_iso _ _).mpr (TauCeti.nonempty_fdRepIso_iff.mpr h1))
      ((TauCeti.SimpleClasses.eq_iff_nonempty_iso _ _).mpr (TauCeti.nonempty_fdRepIso_iff.mpr h2))
  · intro S
    obtain ⟨V, W, hV, hW, ⟨i⟩, -⟩ := FDRep.externalTensor_classification S.repr
    let _ := hV; let _ := hW
    let _ := simple_outerTensor (TauCeti.SimpleClasses.classOf V).repr
      (TauCeti.SimpleClasses.classOf W).repr
    refine ⟨(TauCeti.SimpleClasses.classOf V, TauCeti.SimpleClasses.classOf W), ?_⟩
    dsimp only
    rw [← TauCeti.SimpleClasses.classOf_repr S, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    have eV := TauCeti.SimpleClasses.classOfReprIso V
    have eW := TauCeti.SimpleClasses.classOfReprIso W
    obtain ⟨fV⟩ := TauCeti.nonempty_fdRepIso_iff.mp ⟨eV⟩
    obtain ⟨fW⟩ := TauCeti.nonempty_fdRepIso_iff.mp ⟨eW⟩
    obtain ⟨hext⟩ := TauCeti.nonempty_fdRepIso_iff.mpr
      (⟨fV.externalTensor fW⟩ : Nonempty (Representation.Equiv
        (outerTensor (TauCeti.SimpleClasses.classOf V).repr
          (TauCeti.SimpleClasses.classOf W).repr).ρ (outerTensor V W).ρ))
    exact ⟨hext ≪≫ i.symm⟩

/-- Canonical bijection $\mathrm{Irr}_K(G_1) \times \mathrm{Irr}_K(G_2) \xrightarrow{\sim}
\mathrm{Irr}_K(G_1 \times G_2)$ induced by `outerTensor` over an algebraically closed field of
characteristic zero. -/
noncomputable def outerTensorSimpleEquiv (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]
    (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] :
    TauCeti.SimpleClasses (FDRep K G₁) × TauCeti.SimpleClasses (FDRep K G₂) ≃
      TauCeti.SimpleClasses (FDRep K (G₁ × G₂)) :=
  Equiv.ofBijective _ (outerTensorSimple_bijective K G₁ G₂)

@[simp]
lemma outerTensorSimpleEquiv_apply {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (p : TauCeti.SimpleClasses (FDRep K G₁) × TauCeti.SimpleClasses (FDRep K G₂)) :
    outerTensorSimpleEquiv K G₁ G₂ p =
      @TauCeti.SimpleClasses.classOf _ _ _ (outerTensor p.1.repr p.2.repr)
        (simple_outerTensor p.1.repr p.2.repr) := rfl

lemma outerTensorSimpleEquiv_repr_iso {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (p : TauCeti.SimpleClasses (FDRep K G₁) × TauCeti.SimpleClasses (FDRep K G₂)) :
    Nonempty ((outerTensorSimpleEquiv K G₁ G₂ p).repr ≅ outerTensor p.1.repr p.2.repr) := by
  let _ := simple_outerTensor p.1.repr p.2.repr
  rw [outerTensorSimpleEquiv_apply]
  exact ⟨TauCeti.SimpleClasses.classOfReprIso (outerTensor p.1.repr p.2.repr)⟩

/-- Harish-Chandra parabolic induction $R_{a,b}^{a+b}(V_1 \boxtimes V_2) \in
\mathrm{FDRep}_K(\mathrm{GL}_{a+b}(\mathbb{F}_q))$ obtained by inflating $V_1 \boxtimes V_2$
along $\pi_{a,b}$ to $P_{a,b}$ and inducing to $\mathrm{GL}_{a+b}(\mathbb{F}_q)$. -/
noncomputable def glParabolicInd (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) :
    FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq) :=
  TauCeti.indFDRep (S := glParabolic Fq a b)
    ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj (outerTensor V₁ V₂))

/-- Definitional unfolding of `glParabolicInd` as inflation along `glLeviProj` followed by
subgroup induction from `glParabolic`. -/
theorem glParabolicInd_def (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)) :
    glParabolicInd Fq V₁ V₂ =
      TauCeti.indFDRep (S := glParabolic Fq a b)
        ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj (outerTensor V₁ V₂)) :=
  rfl

/-- Harish-Chandra parabolic restriction ${}^*R_{a,b}^{a+b}(W) = W^{U_{a,b}} \in
\mathrm{FDRep}_K(\mathrm{GL}_a(\mathbb{F}_q) \times \mathrm{GL}_b(\mathbb{F}_q))$, equipped with
the residual Levi action via $\iota_{a,b}$. -/
noncomputable def glParabolicRes (Fq : Type u) [CommRing Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)) :
    FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq × Matrix.GeneralLinearGroup (Fin b) Fq) :=
  let U : Subgroup (glParabolic Fq a b) :=
    (glUnipotentRadical Fq a b).subgroupOf (glParabolic Fq a b)
  let W_P : FDRep K (glParabolic Fq a b) := Subgroup.resFDRep (glParabolic Fq a b) W
  FDRep.of ((Representation.toInvariants W_P.ρ U).comp (glLeviInl Fq a b))

lemma glParabolicRes_carrier_eq (Fq : Type u) [CommRing Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)) :
    (glParabolicRes Fq W : Type v) =
      ↥(Representation.invariants
        ((Subgroup.resFDRep (glParabolic Fq a b) W).ρ.comp
          ((glUnipotentRadical Fq a b).subgroupOf (glParabolic Fq a b)).subtype)) :=
  rfl

lemma glParabolicRes_invariants_eq (Fq : Type u) [CommRing Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)) :
    Representation.invariants
      ((Subgroup.resFDRep (glParabolic Fq a b) W).ρ.comp
        ((glUnipotentRadical Fq a b).subgroupOf (glParabolic Fq a b)).subtype) =
    Representation.invariants (W.ρ.comp (glUnipotentRadical Fq a b).subtype) := by
  ext w
  simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype]
  exact ⟨fun h u ↦ h ⟨⟨u.val, glUnipotentRadical_le_glParabolic Fq a b u.property⟩, u.property⟩,
    fun h u ↦ h ⟨u.val.val, u.property⟩⟩

/-- **Harish-Chandra adjointness**: canonical $K$-linear isomorphism
$\mathrm{Hom}_{\mathrm{GL}_{a+b}(\mathbb{F}_q)}(R_{a,b}^{a+b}(V_1 \boxtimes V_2), W) \simeq_K
\mathrm{Hom}_{\mathrm{GL}_a(\mathbb{F}_q) \times \mathrm{GL}_b(\mathbb{F}_q)}(V_1 \boxtimes V_2,
W^{U_{a,b}})$. -/
noncomputable def glParabolicHomEquiv (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)) :
    (glParabolicInd Fq V₁ V₂ ⟶ W) ≃ₗ[K] (outerTensor V₁ V₂ ⟶ glParabolicRes Fq W) := by
  let L := outerTensor V₁ V₂
  let P := glParabolic Fq a b
  let U := (glUnipotentRadical Fq a b).subgroupOf P
  let W_P := Subgroup.resFDRep P W
  let eFrob : (glParabolicInd Fq V₁ V₂ ⟶ W) ≃ₗ[K]
      ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj L ⟶ W_P) :=
    FDRep.indResFDRepHomEquiv _ W
  let toRes : ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj L ⟶ W_P) ≃ₗ[K]
      (L ⟶ glParabolicRes Fq W) :=
    { toFun := fun f ↦
        { hom := FGModuleCat.ofHom <| f.hom.hom.hom.codRestrict
            (Representation.invariants (W_P.ρ.comp U.subtype)) fun x ↦ by
              rw [Representation.mem_invariants]
              intro u
              have hc := LinearMap.congr_fun (FDRep.hom_hom_hom_comm f u.val) x
              have hu_ker : u.val ∈ (glLeviProj Fq a b).ker := by
                rw [ker_glLeviProj Fq a b]; exact u.property
              have htriv :
                  FDRep.ρ ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj L) u.val x = x := by
                change L.ρ (glLeviProj Fq a b u.val) x = x
                rw [MonoidHom.mem_ker.mp hu_ker, map_one]; rfl
              rw [LinearMap.comp_apply, LinearMap.comp_apply, htriv] at hc
              exact hc.symm
          comm := fun l ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
            have hc := LinearMap.congr_fun (FDRep.hom_hom_hom_comm f (glLeviInl Fq a b l)) x
            have hsec : FDRep.ρ ((Action.res (FGModuleCat K) (glLeviProj Fq a b)).obj L)
                (glLeviInl Fq a b l) x = L.ρ l x := by
              change L.ρ (glLeviProj Fq a b (glLeviInl Fq a b l)) x = L.ρ l x
              rw [glLeviProj_glLeviInl]
            change f.hom.hom.hom (L.ρ l x) = W_P.ρ (glLeviInl Fq a b l) (f.hom.hom.hom x)
            rw [← hsec]; exact hc }
      invFun := fun g ↦
        { hom := FGModuleCat.ofHom <|
            (Representation.invariants (W_P.ρ.comp U.subtype)).subtype.comp g.hom.hom.hom
          comm := fun p ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            let l := glLeviProj Fq a b p
            let u : P := (glLeviInl Fq a b l)⁻¹ * p
            have hu : u ∈ U := by
              change u ∈ (glUnipotentRadical Fq a b).subgroupOf (glParabolic Fq a b)
              rw [← ker_glLeviProj Fq a b, MonoidHom.mem_ker, map_mul, map_inv,
                glLeviProj_glLeviInl, inv_mul_cancel]
            have hp : p = glLeviInl Fq a b l * u := by simp [u]
            have hc := congrArg Subtype.val (LinearMap.congr_fun (FDRep.hom_hom_hom_comm g l) x)
            change (g.hom.hom.hom (L.ρ l x)).val =
              W_P.ρ (glLeviInl Fq a b l) (g.hom.hom.hom x).val at hc
            have hinv : W_P.ρ u (g.hom.hom.hom x).val = (g.hom.hom.hom x).val :=
              (g.hom.hom.hom x).property ⟨u, hu⟩
            change (g.hom.hom.hom (L.ρ l x)).val = W_P.ρ p (g.hom.hom.hom x).val
            rw [hc, hp, map_mul, mul_apply_eq_comp, hinv] }
      left_inv := fun f ↦ Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      right_inv := fun g ↦ Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        Subtype.ext rfl
      map_add' := fun _ _ ↦ Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        Subtype.ext rfl
      map_smul' := fun _ _ ↦ Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        Subtype.ext rfl }
  exact eFrob.trans toRes

/-- Dimension equality between morphism spaces under Harish-Chandra adjointness. -/
theorem finrank_hom_glParabolicInd (Fq : Type u) [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] {a b : ℕ}
    (V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq))
    (V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq))
    (W : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)) :
    Module.finrank K (glParabolicInd Fq V₁ V₂ ⟶ W) =
      Module.finrank K (outerTensor V₁ V₂ ⟶ glParabolicRes Fq W) :=
  (glParabolicHomEquiv Fq V₁ V₂ W).finrank_eq

end HarishChandraFunctors

end RepresentationTheory.PSHAlgebra
