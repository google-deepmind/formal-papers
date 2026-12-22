module

public import PaperLib.Geometry.Diffeomorphism.Basic
public import PaperLib.Geometry.ToricArrangement.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Coordinate Permutations, Unimodular Monomial Maps, and Translations of Toric Arrangements

This module develops the three Lie-group transformation families on the ambient complex algebraic
torus `(Fin n → ℂ)ˣ` that carry toric arrangements to toric arrangements and restrict via
`Diffeomorph.restrictOpens` to global `C^r` diffeomorphisms between open complement submanifolds
over any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]` and any regularity `r : ℕ∞ω`
(simultaneously covering real smooth diffeomorphisms at `𝕜 = ℝ, r = ∞` and complex analytic
biholomorphisms at `𝕜 = ℂ, r = ω`):

1. **Coordinate permutations**: `ToricArrangement.reindexCols` permutes columns of `A.matrix` along
   `σ : Equiv.Perm (Fin n)` while `ToricArrangement.torusPermDiffeomorph` permutes coordinates on
   `(Fin n → ℂ)ˣ` and restricts to `ToricArrangement.complementReindexColsDiffeomorph`.
2. **Unimodular monomial coordinate changes**: `ToricArrangement.torusMonomialMap` evaluates the
   rows of an integer matrix `M : Matrix (Fin n) (Fin n) ℤ`, satisfying functoriality and character
   pullback along `Matrix.vecMul`. For `U : Matrix.GeneralLinearGroup (Fin n) ℤ`,
   `ToricArrangement.torusMonomialDiffeomorph` (`z ↦ torusMonomialMap (↑U⁻¹) z`) carries `A` to
   `A.mulRightGL U` and restricts to `ToricArrangement.complementMulRightGLDiffeomorph`. For
   `m ≤ n`, `ToricArrangement.blockDiagGL` embeds `GL_m(ℤ)` into `GL_n(ℤ)` as $\mathrm{diag}(H, I)$.
3. **Torus translations, single-coordinate rescaling, and complex roots**:
   `ToricArrangement.torusTranslateDiffeomorph` (`t ↦ t * g⁻¹`) shifts parameters to
   `A.translate g` and restricts to `ToricArrangement.complementTranslateDiffeomorph`.
   `ToricArrangement.coordScale` rescales a single coordinate `j₀ : Fin n` by `γ : ℂˣ`, while
   `ToricArrangement.exists_unit_zpow_eq` and `ToricArrangement.exists_ne_unit_zpow_eq` establish
   existence of $d$-th roots in `ℂˣ` for $d \neq 0$ and non-uniqueness when $|d| \ge 2$.

## Main declarations

- `ToricArrangement.reindexCols`, `ToricArrangement.torusPermDiffeomorph`,
  `ToricArrangement.complementReindexColsDiffeomorph`: column reindexing and coordinate-permutation
  diffeomorphisms on `(Fin n → ℂ)ˣ` and `A.complement`.
- `ToricArrangement.torusMonomialMap`, `ToricArrangement.evalCharacter_torusMonomialMap`,
  `ToricArrangement.torusMonomialMap_mul`, `ToricArrangement.contMDiff_torusMonomialMap`,
  `ToricArrangement.torusMonomialDiffeomorph`, `ToricArrangement.mulRightGL`,
  `ToricArrangement.complementMulRightGLDiffeomorph`, `ToricArrangement.blockDiagGL`: monomial maps,
  unimodular coordinate-change diffeomorphisms, right `GL_n(ℤ)` action, and block-diagonal
  `GL_m(ℤ) → GL_n(ℤ)` embedding with entrywise matrix formulas.
- `ToricArrangement.translate`, `ToricArrangement.torusTranslateDiffeomorph`,
  `ToricArrangement.complementTranslateDiffeomorph`, `ToricArrangement.coordScale`,
  `ToricArrangement.evalCharacter_coordScale`, `ToricArrangement.exists_unit_zpow_eq`,
  `ToricArrangement.exists_ne_unit_zpow_eq`: torus translations, single-coordinate rescalings, and
  existence / non-uniqueness of complex integer-power roots in `ℂˣ`.

## References

* Elia Saini, *Centering toric arrangements of maximal rank*, arXiv:2209.03044 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ToricArrangement

/-! ### 1. Coordinate Permutations and Column Reindexing -/

section CoordinatePermutation

/-- Reindex the columns of the exponent matrix of `A : ToricArrangement m n` along a coordinate
permutation `σ : Equiv.Perm (Fin n)`, leaving `A.param` unchanged. -/
def reindexCols {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n)) :
    ToricArrangement m n where
  matrix := A.matrix.submatrix id σ
  param := A.param

/-- Explicit constructor unfolding of `ToricArrangement.reindexCols`. -/
theorem reindexCols_def {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n)) :
    A.reindexCols σ = ⟨A.matrix.submatrix id σ, A.param⟩ := rfl

@[simp] theorem reindexCols_matrix {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n)) :
    (A.reindexCols σ).matrix = A.matrix.submatrix id σ := rfl

/-- Entrywise formula `(A.reindexCols σ).matrix i j = A.matrix i (σ j)`. -/
theorem reindexCols_matrix_apply {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n))
    (i : Fin m) (j : Fin n) : (A.reindexCols σ).matrix i j = A.matrix i (σ j) := rfl

@[simp] theorem reindexCols_param {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n)) :
    (A.reindexCols σ).param = A.param := rfl

@[simp] theorem reindexCols_refl {m n : ℕ} (A : ToricArrangement m n) :
    A.reindexCols (Equiv.refl (Fin n)) = A := by ext <;> rfl

/-- Iterated column reindexing satisfies `(A.reindexCols σ₁).reindexCols σ₂ =
A.reindexCols (σ₂.trans σ₁)`. -/
theorem reindexCols_trans {m n : ℕ} (A : ToricArrangement m n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (A.reindexCols σ₁).reindexCols σ₂ = A.reindexCols (σ₂.trans σ₁) := by ext <;> rfl

/-- Column reindexing preserves the centeredness predicate. -/
theorem isCentered_reindexCols_iff {m n : ℕ} {A : ToricArrangement m n}
    {σ : Equiv.Perm (Fin n)} : (A.reindexCols σ).IsCentered ↔ A.IsCentered := by
  simp only [isCentered_iff, reindexCols_param]

/-- Column reindexing preserves centeredness. -/
theorem IsCentered.reindexCols {m n : ℕ} {A : ToricArrangement m n} (hA : A.IsCentered)
    (σ : Equiv.Perm (Fin n)) : (A.reindexCols σ).IsCentered :=
  isCentered_reindexCols_iff.mpr hA

/-- Column reindexing preserves the complexification predicate. -/
theorem isComplexified_reindexCols_iff {m n : ℕ} {A : ToricArrangement m n}
    {σ : Equiv.Perm (Fin n)} : (A.reindexCols σ).IsComplexified ↔ A.IsComplexified := by
  simp only [isComplexified_iff, reindexCols_param]

/-- Column reindexing preserves complexification. -/
theorem IsComplexified.reindexCols {m n : ℕ} {A : ToricArrangement m n} (hA : A.IsComplexified)
    (σ : Equiv.Perm (Fin n)) : (A.reindexCols σ).IsComplexified :=
  isComplexified_reindexCols_iff.mpr hA

private def torusPermMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : (Fin n → ℂ)ˣ) : (Fin n → ℂ)ˣ :=
  MulEquiv.piUnits.symm fun j ↦ MulEquiv.piUnits z (σ j)

private theorem contMDiff_torusPermMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {r : ℕ∞ω} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContMDiff 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, Fin n → ℂ) r (torusPermMap σ) := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  exact contMDiff_pi_module_iff.mpr fun j ↦
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ ℂ) (σ j)).contMDiff.comp
      Units.contMDiff_val

/-- Coordinate-permutation `C^r` diffeomorphism of `(Fin n → ℂ)ˣ` over `𝕜` sending `z` to the
point with `j`-th coordinate `z (σ j)`, with inverse induced by `σ.symm`. -/
def torusPermDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℂ)ˣ ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (Fin n → ℂ)ˣ where
  toFun z := MulEquiv.piUnits.symm fun j ↦ MulEquiv.piUnits z (σ j)
  invFun w := MulEquiv.piUnits.symm fun j ↦ MulEquiv.piUnits w (σ.symm j)
  left_inv z := by apply MulEquiv.piUnits.injective; ext j; simp
  right_inv w := by apply MulEquiv.piUnits.injective; ext j; simp
  contMDiff_toFun := by exact contMDiff_torusPermMap σ
  contMDiff_invFun := by exact contMDiff_torusPermMap σ.symm

/-- Explicit evaluation characterization of `ToricArrangement.torusPermDiffeomorph`. -/
theorem torusPermDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : (Fin n → ℂ)ˣ) :
    torusPermDiffeomorph 𝕜 r σ z =
      MulEquiv.piUnits.symm fun j ↦ MulEquiv.piUnits z (σ j) := rfl

@[simp] theorem mulEquiv_piUnits_torusPermDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : (Fin n → ℂ)ˣ)
    (j : Fin n) :
    MulEquiv.piUnits (torusPermDiffeomorph 𝕜 r σ z) j = MulEquiv.piUnits z (σ j) := by
  simp [torusPermDiffeomorph_def]

@[simp, grind =] theorem coe_torusPermDiffeomorph_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : (Fin n → ℂ)ˣ)
    (j : Fin n) :
    ((torusPermDiffeomorph 𝕜 r σ z : (Fin n → ℂ)ˣ) : Fin n → ℂ) j = (z : Fin n → ℂ) (σ j) := rfl

@[simp] theorem torusPermDiffeomorph_symm (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (torusPermDiffeomorph 𝕜 r σ).symm = torusPermDiffeomorph 𝕜 r σ.symm := rfl

@[simp] theorem torusPermDiffeomorph_refl (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} :
    torusPermDiffeomorph 𝕜 r (Equiv.refl (Fin n)) =
      Diffeomorph.refl 𝓘(𝕜, Fin n → ℂ) (Fin n → ℂ)ˣ r := by ext z j; rfl

/-- Reindexing both the exponent row and the torus coordinates by `σ` leaves `evalCharacter`
invariant: `evalCharacter (row ∘ σ) (torusPermDiffeomorph 𝕜 r σ z) = evalCharacter row z`. -/
@[simp]
theorem evalCharacter_comp_torusPermDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (row : Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    (z : (Fin n → ℂ)ˣ) :
    evalCharacter (row ∘ σ) (torusPermDiffeomorph 𝕜 r σ z) = evalCharacter row z := by
  rw [evalCharacter_def, evalCharacter_def]
  simp only [Function.comp_apply, mulEquiv_piUnits_torusPermDiffeomorph]
  exact Equiv.prod_comp σ (fun k ↦ MulEquiv.piUnits z k ^ row k)

/-- `torusPermDiffeomorph 𝕜 r σ` maps `A.subtorus i` bijectively onto
`(A.reindexCols σ).subtorus i`. -/
theorem image_subtorus_torusPermDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    torusPermDiffeomorph 𝕜 r σ '' A.subtorus i = (A.reindexCols σ).subtorus i := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_subtorus_iff] at hz ⊢
    change evalCharacter (A.matrix i ∘ σ) (torusPermDiffeomorph 𝕜 r σ z) = A.param i
    rw [evalCharacter_comp_torusPermDiffeomorph, hz]
  · intro hw
    refine ⟨(torusPermDiffeomorph 𝕜 r σ).symm w, ?_,
      (torusPermDiffeomorph 𝕜 r σ).apply_symm_apply w⟩
    rw [mem_subtorus_iff] at hw ⊢
    have h := evalCharacter_comp_torusPermDiffeomorph 𝕜 r (A.matrix i) σ
      ((torusPermDiffeomorph 𝕜 r σ).symm w)
    rw [(torusPermDiffeomorph 𝕜 r σ).apply_symm_apply w] at h
    exact h.symm.trans hw

/-- `torusPermDiffeomorph 𝕜 r σ` maps `(A.complement : Set (Fin n → ℂ)ˣ)` onto
`((A.reindexCols σ).complement : Set (Fin n → ℂ)ˣ)`. -/
theorem image_complement_torusPermDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (σ : Equiv.Perm (Fin n)) :
    torusPermDiffeomorph 𝕜 r σ '' (A.complement : Set (Fin n → ℂ)ˣ) =
      ((A.reindexCols σ).complement : Set (Fin n → ℂ)ˣ) := by
  ext w
  simp only [SetLike.mem_coe, mem_image, mem_complement_iff, reindexCols_param]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    change evalCharacter (A.matrix i ∘ σ) (torusPermDiffeomorph 𝕜 r σ z) ≠ A.param i
    rw [evalCharacter_comp_torusPermDiffeomorph]
    exact hz i
  · intro hw
    refine ⟨(torusPermDiffeomorph 𝕜 r σ).symm w, fun i ↦ ?_,
      (torusPermDiffeomorph 𝕜 r σ).apply_symm_apply w⟩
    have h := evalCharacter_comp_torusPermDiffeomorph 𝕜 r (A.matrix i) σ
      ((torusPermDiffeomorph 𝕜 r σ).symm w)
    rw [(torusPermDiffeomorph 𝕜 r σ).apply_symm_apply w] at h
    rw [← h]
    exact hw i

/-- Restriction of `torusPermDiffeomorph 𝕜 r σ` to a global `C^r` diffeomorphism over `𝕜` between
the complement manifolds `A.complement` and `(A.reindexCols σ).complement`. -/
def complementReindexColsDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n) (σ : Equiv.Perm (Fin n)) :
    A.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (A.reindexCols σ).complement :=
  (torusPermDiffeomorph 𝕜 r σ).restrictOpens A.complement (A.reindexCols σ).complement
    (image_complement_torusPermDiffeomorph 𝕜 r A σ)

/-- Explicit unfolding of `ToricArrangement.complementReindexColsDiffeomorph`. -/
theorem complementReindexColsDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (σ : Equiv.Perm (Fin n)) :
    complementReindexColsDiffeomorph 𝕜 r A σ =
      (torusPermDiffeomorph 𝕜 r σ).restrictOpens A.complement (A.reindexCols σ).complement
        (image_complement_torusPermDiffeomorph 𝕜 r A σ) := rfl

@[simp, grind =] theorem coe_complementReindexColsDiffeomorph_apply (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (σ : Equiv.Perm (Fin n)) (z : A.complement) :
    (complementReindexColsDiffeomorph 𝕜 r A σ z : (Fin n → ℂ)ˣ) =
      torusPermDiffeomorph 𝕜 r σ z.val := rfl

@[simp] theorem coe_complementReindexColsDiffeomorph_symm_apply (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (σ : Equiv.Perm (Fin n)) (w : (A.reindexCols σ).complement) :
    ((complementReindexColsDiffeomorph 𝕜 r A σ).symm w : (Fin n → ℂ)ˣ) =
      torusPermDiffeomorph 𝕜 r σ.symm w.val := rfl

end CoordinatePermutation

/-! ### 2. Monomial Endomorphisms, Unimodular Coordinate Changes, and Block-Diagonal `GL_n(ℤ)` -/

section MonomialUnimodular

private theorem prod_zpow_const {ι : Type*} (s : Finset ι) (u : ℂˣ) (f : ι → ℤ) :
    (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

/-- The **monomial torus endomorphism** `(Fin n → ℂ)ˣ → (Fin n → ℂ)ˣ` associated to an integer
matrix `M : Matrix (Fin n) (Fin n) ℤ`, whose `i`-th coordinate in `ℂˣ` is
`evalCharacter (M i) z`. -/
def torusMonomialMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (z : (Fin n → ℂ)ˣ) : (Fin n → ℂ)ˣ :=
  MulEquiv.piUnits.symm fun i ↦ evalCharacter (M i) z

/-- Explicit unfolding of `ToricArrangement.torusMonomialMap`. -/
theorem torusMonomialMap_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (z : (Fin n → ℂ)ˣ) :
    torusMonomialMap M z = MulEquiv.piUnits.symm fun i ↦ evalCharacter (M i) z := rfl

@[simp] theorem mulEquiv_piUnits_torusMonomialMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (z : (Fin n → ℂ)ˣ) (i : Fin n) :
    MulEquiv.piUnits (torusMonomialMap M z) i = evalCharacter (M i) z := by
  simp [torusMonomialMap_def]

@[simp, grind =] theorem coe_torusMonomialMap_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (z : (Fin n → ℂ)ˣ) (i : Fin n) :
    (torusMonomialMap M z : Fin n → ℂ) i = ∏ j : Fin n, (z : Fin n → ℂ) j ^ M i j := by
  change ((MulEquiv.piUnits (torusMonomialMap M z) i : ℂˣ) : ℂ) = _
  rw [mulEquiv_piUnits_torusMonomialMap, coe_evalCharacter]

/-- On the identity matrix `1 : Matrix (Fin n) (Fin n) ℤ`, `torusMonomialMap 1` is the identity map
on `(Fin n → ℂ)ˣ`. -/
@[simp] theorem torusMonomialMap_one {n : ℕ} (z : (Fin n → ℂ)ˣ) :
    torusMonomialMap (1 : Matrix (Fin n) (Fin n) ℤ) z = z := by
  apply MulEquiv.piUnits.injective
  ext i
  rw [mulEquiv_piUnits_torusMonomialMap, evalCharacter_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.one_apply_ne' hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Character pullback along a monomial map**: evaluating `row` at `torusMonomialMap M t` equals
evaluating `Matrix.vecMul row M` at `t`. -/
theorem evalCharacter_torusMonomialMap {n : ℕ} (row : Fin n → ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) (t : (Fin n → ℂ)ˣ) :
    evalCharacter row (torusMonomialMap M t) = evalCharacter (Matrix.vecMul row M) t := by
  rw [evalCharacter_def, evalCharacter_def]
  simp only [mulEquiv_piUnits_torusMonomialMap, evalCharacter_def]
  have hstep : (∏ i : Fin n, (∏ j : Fin n, MulEquiv.piUnits t j ^ M i j) ^ row i) =
      ∏ i : Fin n, ∏ j : Fin n, MulEquiv.piUnits t j ^ (row i * M i j) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
  rw [hstep, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ prod_zpow_const _ _ _

/-- **Covariant functoriality of `torusMonomialMap`**:
`torusMonomialMap (M₁ * M₂) z = torusMonomialMap M₁ (torusMonomialMap M₂ z)`. -/
theorem torusMonomialMap_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℤ) (z : (Fin n → ℂ)ˣ) :
    torusMonomialMap (M₁ * M₂) z = torusMonomialMap M₁ (torusMonomialMap M₂ z) := by
  apply MulEquiv.piUnits.injective
  ext i
  rw [mulEquiv_piUnits_torusMonomialMap, mulEquiv_piUnits_torusMonomialMap,
    evalCharacter_torusMonomialMap]
  rfl

/-- Over any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]` and any regularity `r : ℕ∞ω`,
`torusMonomialMap M : (Fin n → ℂ)ˣ → (Fin n → ℂ)ˣ` is `C^r`. -/
theorem contMDiff_torusMonomialMap {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {r : ℕ∞ω} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ContMDiff 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, Fin n → ℂ) r (torusMonomialMap M) := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  refine contMDiff_pi_module_iff.mpr fun i ↦ ?_
  change ContMDiff 𝓘(𝕜, Fin n → ℂ) 𝓘(𝕜, ℂ) r
    (fun z : (Fin n → ℂ)ˣ ↦ ((MulEquiv.piUnits (torusMonomialMap M z) i : ℂˣ) : ℂ))
  simpa only [mulEquiv_piUnits_torusMonomialMap] using contMDiff_coe_evalCharacter (M i)

/-- Unimodular monomial `C^r` diffeomorphism of `(Fin n → ℂ)ˣ` over `𝕜` associated to
`U : Matrix.GeneralLinearGroup (Fin n) ℤ`, with forward map `torusMonomialMap (↑U⁻¹)` and inverse
`torusMonomialMap (↑U)`. -/
def torusMonomialDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → ℂ)ˣ ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (Fin n → ℂ)ˣ where
  toFun := torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  invFun := torusMonomialMap (U : Matrix (Fin n) (Fin n) ℤ)
  left_inv z := by rw [← torusMonomialMap_mul, U.mul_inv, torusMonomialMap_one]
  right_inv t := by rw [← torusMonomialMap_mul, U.inv_mul, torusMonomialMap_one]
  contMDiff_toFun := contMDiff_torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  contMDiff_invFun := contMDiff_torusMonomialMap (U : Matrix (Fin n) (Fin n) ℤ)

/-- Explicit evaluation unfolding of `ToricArrangement.torusMonomialDiffeomorph`. -/
theorem torusMonomialDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : (Fin n → ℂ)ˣ) :
    torusMonomialDiffeomorph 𝕜 r U z =
      torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) z := rfl

@[simp, grind =] theorem torusMonomialDiffeomorph_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (z : (Fin n → ℂ)ˣ) :
    torusMonomialDiffeomorph 𝕜 r U z =
      torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) z := rfl

@[simp] theorem torusMonomialDiffeomorph_symm (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (torusMonomialDiffeomorph 𝕜 r U).symm = torusMonomialDiffeomorph 𝕜 r U⁻¹ := by
  refine Diffeomorph.ext fun t ↦ ?_
  change torusMonomialMap (U : Matrix (Fin n) (Fin n) ℤ) t = _
  simp

/-- Evaluating `(torusMonomialDiffeomorph 𝕜 r U).symm` at `t` gives `torusMonomialMap (↑U) t`. -/
theorem torusMonomialDiffeomorph_symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (t : (Fin n → ℂ)ˣ) :
    (torusMonomialDiffeomorph 𝕜 r U).symm t =
      torusMonomialMap (U : Matrix (Fin n) (Fin n) ℤ) t := rfl

/-- Right-multiply the exponent matrix of `A : ToricArrangement m n` by a unimodular integer matrix
`U : Matrix.GeneralLinearGroup (Fin n) ℤ`, leaving `A.param` unchanged. -/
def mulRightGL {m n : ℕ} (A : ToricArrangement m n) (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ToricArrangement m n where
  matrix := A.matrix * (U : Matrix (Fin n) (Fin n) ℤ)
  param := A.param

/-- Explicit constructor unfolding of `ToricArrangement.mulRightGL`. -/
theorem mulRightGL_def {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    A.mulRightGL U = ⟨A.matrix * (U : Matrix (Fin n) (Fin n) ℤ), A.param⟩ := rfl

@[simp] theorem mulRightGL_matrix {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A.mulRightGL U).matrix = A.matrix * (U : Matrix (Fin n) (Fin n) ℤ) := rfl

@[simp] theorem mulRightGL_param {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A.mulRightGL U).param = A.param := rfl

@[simp] theorem mulRightGL_one {m n : ℕ} (A : ToricArrangement m n) : A.mulRightGL 1 = A := by
  ext <;> simp

/-- Right multiplication by `GL_n(ℤ)` is associative:
`(A.mulRightGL U₁).mulRightGL U₂ = A.mulRightGL (U₁ * U₂)`. -/
theorem mulRightGL_mul {m n : ℕ} (A : ToricArrangement m n)
    (U₁ U₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A.mulRightGL U₁).mulRightGL U₂ = A.mulRightGL (U₁ * U₂) := by
  apply ToricArrangement.ext
  · simp [Matrix.mul_assoc]
  · rfl

/-- Right multiplication by `U : GL_n(ℤ)` preserves the centeredness predicate. -/
theorem isCentered_mulRightGL_iff {m n : ℕ} {A : ToricArrangement m n}
    {U : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    (A.mulRightGL U).IsCentered ↔ A.IsCentered := by
  simp only [isCentered_iff, mulRightGL_param]

/-- Right multiplication by `U : GL_n(ℤ)` preserves centeredness. -/
theorem IsCentered.mulRightGL {m n : ℕ} {A : ToricArrangement m n} (hA : A.IsCentered)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) : (A.mulRightGL U).IsCentered :=
  isCentered_mulRightGL_iff.mpr hA

/-- Right multiplication by `U : GL_n(ℤ)` preserves the complexification predicate. -/
theorem isComplexified_mulRightGL_iff {m n : ℕ} {A : ToricArrangement m n}
    {U : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    (A.mulRightGL U).IsComplexified ↔ A.IsComplexified := by
  simp only [isComplexified_iff, mulRightGL_param]

/-- Right multiplication by `U : GL_n(ℤ)` preserves complexification. -/
theorem IsComplexified.mulRightGL {m n : ℕ} {A : ToricArrangement m n} (hA : A.IsComplexified)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) : (A.mulRightGL U).IsComplexified :=
  isComplexified_mulRightGL_iff.mpr hA

private theorem evalCharacter_mulRightGL_row {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (i : Fin m) (z : (Fin n → ℂ)ˣ) :
    evalCharacter ((A.mulRightGL U).matrix i)
        (torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) z) =
      evalCharacter (A.matrix i) z := by
  have hrow : (A.mulRightGL U).matrix i =
      Matrix.vecMul (A.matrix i) (U : Matrix (Fin n) (Fin n) ℤ) := rfl
  rw [hrow, ← evalCharacter_torusMonomialMap, ← torusMonomialMap_mul, U.mul_inv,
    torusMonomialMap_one]

/-- `torusMonomialDiffeomorph 𝕜 r U` maps `A.subtorus i` bijectively onto
`(A.mulRightGL U).subtorus i`. -/
theorem image_subtorus_torusMonomialDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (i : Fin m) :
    torusMonomialDiffeomorph 𝕜 r U '' A.subtorus i = (A.mulRightGL U).subtorus i := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_subtorus_iff] at hz ⊢
    rw [torusMonomialDiffeomorph_apply, evalCharacter_mulRightGL_row, mulRightGL_param, hz]
  · intro ht
    refine ⟨(torusMonomialDiffeomorph 𝕜 r U).symm t, ?_,
      (torusMonomialDiffeomorph 𝕜 r U).apply_symm_apply t⟩
    rw [mem_subtorus_iff] at ht ⊢
    have h := evalCharacter_mulRightGL_row A U i ((torusMonomialDiffeomorph 𝕜 r U).symm t)
    rw [← torusMonomialDiffeomorph_apply 𝕜 r U,
      (torusMonomialDiffeomorph 𝕜 r U).apply_symm_apply t] at h
    exact h.symm.trans ht

/-- `torusMonomialDiffeomorph 𝕜 r U` maps `(A.complement : Set (Fin n → ℂ)ˣ)` onto
`((A.mulRightGL U).complement : Set (Fin n → ℂ)ˣ)`. -/
theorem image_complement_torusMonomialDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    torusMonomialDiffeomorph 𝕜 r U '' (A.complement : Set (Fin n → ℂ)ˣ) =
      ((A.mulRightGL U).complement : Set (Fin n → ℂ)ˣ) := by
  ext t
  simp only [SetLike.mem_coe, mem_image, mem_complement_iff, mulRightGL_param]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [torusMonomialDiffeomorph_apply, evalCharacter_mulRightGL_row]
    exact hz i
  · intro ht
    refine ⟨(torusMonomialDiffeomorph 𝕜 r U).symm t, fun i ↦ ?_,
      (torusMonomialDiffeomorph 𝕜 r U).apply_symm_apply t⟩
    have h := evalCharacter_mulRightGL_row A U i ((torusMonomialDiffeomorph 𝕜 r U).symm t)
    rw [← torusMonomialDiffeomorph_apply 𝕜 r U,
      (torusMonomialDiffeomorph 𝕜 r U).apply_symm_apply t] at h
    rw [← h]
    exact ht i

/-- Restriction of `torusMonomialDiffeomorph 𝕜 r U` to a global `C^r` diffeomorphism over `𝕜`
between the complement manifolds `A.complement` and `(A.mulRightGL U).complement`. -/
def complementMulRightGLDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    A.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (A.mulRightGL U).complement :=
  (torusMonomialDiffeomorph 𝕜 r U).restrictOpens A.complement (A.mulRightGL U).complement
    (image_complement_torusMonomialDiffeomorph 𝕜 r A U)

/-- Explicit unfolding of `ToricArrangement.complementMulRightGLDiffeomorph`. -/
theorem complementMulRightGLDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    complementMulRightGLDiffeomorph 𝕜 r A U =
      (torusMonomialDiffeomorph 𝕜 r U).restrictOpens A.complement (A.mulRightGL U).complement
        (image_complement_torusMonomialDiffeomorph 𝕜 r A U) := rfl

@[simp, grind =]
theorem coe_complementMulRightGLDiffeomorph_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (z : A.complement) :
    (complementMulRightGLDiffeomorph 𝕜 r A U z : (Fin n → ℂ)ˣ) =
      torusMonomialMap (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) z.val := rfl

/-- Evaluating `(complementMulRightGLDiffeomorph 𝕜 r A U).symm` at `t` agrees with
`torusMonomialMap (↑U) t.1` in `(Fin n → ℂ)ˣ`. -/
theorem coe_complementMulRightGLDiffeomorph_symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (U : Matrix.GeneralLinearGroup (Fin n) ℤ) (t : (A.mulRightGL U).complement) :
    ((complementMulRightGLDiffeomorph 𝕜 r A U).symm t : (Fin n → ℂ)ˣ) =
      torusMonomialMap (U : Matrix (Fin n) (Fin n) ℤ) t.val := rfl

/-! #### Block-Diagonal Embedding `GL_m(ℤ) → GL_n(ℤ)` for `m ≤ n` -/

private def blockDiagMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if i = j then 1 else 0

private theorem blockDiagMatrix_one {m n : ℕ} :
    blockDiagMatrix (1 : Matrix (Fin m) (Fin m) ℤ) = (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  simp only [blockDiagMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · simp [hi, hj, Fin.ext_iff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

private theorem sum_lt_eq_sum_fin {m n : ℕ} (hmn : m ≤ n) (f : Fin n → ℤ)
    (hf : ∀ k : Fin n, ¬ (k : ℕ) < m → f k = 0) :
    (∑ k : Fin n, f k) = ∑ l : Fin m, f (Fin.castLE hmn l) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ (k : ℕ) < m)]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < m), f k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hf k (Finset.mem_filter.mp hk).2
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (l : Fin m) _ ↦ Fin.castLE hmn l)
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private theorem blockDiagMatrix_mul {m n : ℕ} (hmn : m ≤ n)
    (M₁ M₂ : Matrix (Fin m) (Fin m) ℤ) :
    blockDiagMatrix (M₁ * M₂) =
      (blockDiagMatrix M₁ : Matrix (Fin n) (Fin n) ℤ) * blockDiagMatrix M₂ := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · simp only [blockDiagMatrix, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
      symm
      rw [sum_lt_eq_sum_fin hmn]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp
      · intro k hk
        simp [hk]
    · simp only [blockDiagMatrix, Matrix.of_apply, hi, hj, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : (k : ℕ) < m <;> simp [hk]
  · simp only [blockDiagMatrix, Matrix.of_apply, hi, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))

/-- Block-diagonal embedding $\mathrm{diag}(H, I_{n-m}) \in \mathrm{GL}_n(\mathbb{Z})$ of a
unimodular matrix `H : Matrix.GeneralLinearGroup (Fin m) ℤ` for `m ≤ n`, acting as `H` on indices
`< m` and as the identity matrix on indices `≥ m`. -/
def blockDiagGL {m n : ℕ} (hmn : m ≤ n) (H : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ where
  val := Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then (H : Matrix (Fin m) (Fin m) ℤ) ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if i = j then 1 else 0
  inv := Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then (↑H⁻¹ : Matrix (Fin m) (Fin m) ℤ) ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if i = j then 1 else 0
  val_inv := by
    change blockDiagMatrix (H : Matrix (Fin m) (Fin m) ℤ) *
      blockDiagMatrix (↑H⁻¹ : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [← blockDiagMatrix_mul hmn, H.mul_inv, blockDiagMatrix_one]
  inv_val := by
    change blockDiagMatrix (↑H⁻¹ : Matrix (Fin m) (Fin m) ℤ) *
      blockDiagMatrix (H : Matrix (Fin m) (Fin m) ℤ) = 1
    rw [← blockDiagMatrix_mul hmn, H.inv_mul, blockDiagMatrix_one]

/-- Explicit entrywise formula for `ToricArrangement.blockDiagGL`. -/
theorem blockDiagGL_def {m n : ℕ} (hmn : m ≤ n) (H : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (i j : Fin n) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then (H : Matrix (Fin m) (Fin m) ℤ) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if i = j then 1 else 0 := rfl

/-- Entrywise characterization of `(blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ)`. -/
theorem coe_blockDiagGL_apply {m n : ℕ} (hmn : m ≤ n) (H : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (i j : Fin n) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) i j =
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then (H : Matrix (Fin m) (Fin m) ℤ) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if i = j then 1 else 0 := rfl

@[simp]
theorem coe_blockDiagGL_castLE_castLE {m n : ℕ} (hmn : m ≤ n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) (i j : Fin m) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hmn i) (Fin.castLE hmn j) =
      (H : Matrix (Fin m) (Fin m) ℤ) i j := by
  simp only [coe_blockDiagGL_apply, Fin.val_castLE, i.isLt, j.isLt, ↓reduceDIte]

/-- On upper-left indices `(i : ℕ) < m` and `(j : ℕ) < m`, `blockDiagGL hmn H` agrees with `H`. -/
theorem coe_blockDiagGL_of_lt {m n : ℕ} (hmn : m ≤ n) (H : Matrix.GeneralLinearGroup (Fin m) ℤ)
    {i j : Fin n} (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) i j =
      (H : Matrix (Fin m) (Fin m) ℤ) ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [coe_blockDiagGL_apply, hi, hj, ↓reduceDIte]

/-- On upper-right off-diagonal block indices `(i : ℕ) < m` and `m ≤ (j : ℕ)`, `blockDiagGL hmn H`
vanishes. -/
theorem coe_blockDiagGL_of_lt_of_le {m n : ℕ} (hmn : m ≤ n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) {i j : Fin n} (hi : (i : ℕ) < m)
    (hj : m ≤ (j : ℕ)) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) i j = 0 := by
  have hnj : ¬ (j : ℕ) < m := not_lt.mpr hj
  simp only [coe_blockDiagGL_apply, hi, hnj, ↓reduceDIte]

/-- On rows `m ≤ (i : ℕ)`, `blockDiagGL hmn H` coincides with the identity matrix. -/
theorem coe_blockDiagGL_of_le {m n : ℕ} (hmn : m ≤ n) (H : Matrix.GeneralLinearGroup (Fin m) ℤ)
    {i j : Fin n} (hi : m ≤ (i : ℕ)) :
    (blockDiagGL hmn H : Matrix (Fin n) (Fin n) ℤ) i j = if i = j then 1 else 0 := by
  have hni : ¬ (i : ℕ) < m := not_lt.mpr hi
  simp only [coe_blockDiagGL_apply, hni, ↓reduceDIte]

@[simp] theorem blockDiagGL_one {m n : ℕ} (hmn : m ≤ n) : blockDiagGL hmn 1 = 1 :=
  Units.ext blockDiagMatrix_one

/-- `blockDiagGL hmn` preserves matrix multiplication in `GL_m(ℤ)`. -/
theorem blockDiagGL_mul {m n : ℕ} (hmn : m ≤ n)
    (H₁ H₂ : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    blockDiagGL hmn (H₁ * H₂) = blockDiagGL hmn H₁ * blockDiagGL hmn H₂ :=
  Units.ext (blockDiagMatrix_mul hmn (H₁ : Matrix (Fin m) (Fin m) ℤ)
    (H₂ : Matrix (Fin m) (Fin m) ℤ))

@[simp] theorem blockDiagGL_inv {m n : ℕ} (hmn : m ≤ n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    (blockDiagGL hmn H)⁻¹ = blockDiagGL hmn H⁻¹ :=
  Units.ext rfl

/-- **Entrywise characterization of `(A.mulRightGL (blockDiagGL hmn H)).matrix`**: the first `m`
columns multiply the leading $m \times m$ submatrix `A.matrix.submatrix id (Fin.castLE hmn)` by
`H`, while columns `m ≤ (j : ℕ)` remain unchanged as `A.matrix i j`. -/
theorem mulRightGL_blockDiagGL_matrix_apply {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) (i : Fin m) (j : Fin n) :
    (A.mulRightGL (blockDiagGL hmn H)).matrix i j =
      if hj : (j : ℕ) < m then
        ((A.matrix.submatrix id (Fin.castLE hmn)) * (H : Matrix (Fin m) (Fin m) ℤ)) i ⟨j, hj⟩
      else
        A.matrix i j := by
  rw [mulRightGL_matrix, Matrix.mul_apply]
  by_cases hj : (j : ℕ) < m
  · simp only [hj, ↓reduceDIte, Matrix.mul_apply]
    rw [sum_lt_eq_sum_fin hmn]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : ((Fin.castLE hmn k : Fin n) : ℕ) < m := k.isLt
      rw [coe_blockDiagGL_of_lt hmn H hk hj]
      rfl
    · intro k hk
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [coe_blockDiagGL_of_le hmn H (not_lt.mp hk)]
      simp [hkj]
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single j]
    · rw [coe_blockDiagGL_of_le hmn H (not_lt.mp hj)]
      simp
    · intro k _ hkj
      by_cases hk : (k : ℕ) < m
      · rw [coe_blockDiagGL_of_lt_of_le hmn H hk (not_lt.mp hj), mul_zero]
      · rw [coe_blockDiagGL_of_le hmn H (not_lt.mp hk)]
        simp [hkj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))

/-- On the first `m` columns `Fin.castLE hmn l`, `(A.mulRightGL (blockDiagGL hmn H)).matrix`
evaluates to the `(i, l)` entry of `A.matrix.submatrix id (Fin.castLE hmn) * H`. -/
@[simp]
theorem mulRightGL_blockDiagGL_matrix_castLE {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) (i l : Fin m) :
    (A.mulRightGL (blockDiagGL hmn H)).matrix i (Fin.castLE hmn l) =
      ((A.matrix.submatrix id (Fin.castLE hmn)) * (H : Matrix (Fin m) (Fin m) ℤ)) i l := by
  simp only [mulRightGL_blockDiagGL_matrix_apply, Fin.val_castLE, l.isLt, ↓reduceDIte]

/-- For `(j : ℕ) < m`, column `j` of `(A.mulRightGL (blockDiagGL hmn H)).matrix` equals column
`⟨j, hj⟩` of `A.matrix.submatrix id (Fin.castLE hmn) * H`. -/
theorem mulRightGL_blockDiagGL_matrix_of_lt {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) (i : Fin m) {j : Fin n} (hj : (j : ℕ) < m) :
    (A.mulRightGL (blockDiagGL hmn H)).matrix i j =
      ((A.matrix.submatrix id (Fin.castLE hmn)) * (H : Matrix (Fin m) (Fin m) ℤ)) i ⟨j, hj⟩ := by
  simp only [mulRightGL_blockDiagGL_matrix_apply, hj, ↓reduceDIte]

/-- For `m ≤ (j : ℕ)`, column `j` of `(A.mulRightGL (blockDiagGL hmn H)).matrix` equals
`A.matrix i j`. -/
theorem mulRightGL_blockDiagGL_matrix_of_le {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) (i : Fin m) {j : Fin n} (hj : m ≤ (j : ℕ)) :
    (A.mulRightGL (blockDiagGL hmn H)).matrix i j = A.matrix i j := by
  have hnj : ¬ (j : ℕ) < m := not_lt.mpr hj
  simp only [mulRightGL_blockDiagGL_matrix_apply, hnj, ↓reduceDIte]

/-- Leading $m \times m$ submatrix identity for `A.mulRightGL (blockDiagGL hmn H)`. -/
theorem mulRightGL_blockDiagGL_submatrix_castLE {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (H : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    ((A.mulRightGL (blockDiagGL hmn H)).matrix).submatrix id (Fin.castLE hmn) =
      A.matrix.submatrix id (Fin.castLE hmn) * (H : Matrix (Fin m) (Fin m) ℤ) := by
  ext i l
  exact mulRightGL_blockDiagGL_matrix_castLE hmn A H i l

end MonomialUnimodular

/-! ### 3. Torus Translations, Coordinate Rescalings, and Complex Integer-Power Roots -/

section TranslationAndRoots

/-- Translate a toric arrangement `A : ToricArrangement m n` by `g : (Fin n → ℂ)ˣ`, keeping
`A.matrix` fixed and scaling `A.param i` by `(evalCharacter (A.matrix i) g)⁻¹`. -/
def translate {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ) : ToricArrangement m n where
  matrix := A.matrix
  param i := A.param i * (evalCharacter (A.matrix i) g)⁻¹

/-- Explicit constructor unfolding of `ToricArrangement.translate`. -/
theorem translate_def {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ) :
    A.translate g = ⟨A.matrix, fun i ↦ A.param i * (evalCharacter (A.matrix i) g)⁻¹⟩ := rfl

@[simp] theorem translate_matrix {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ) :
    (A.translate g).matrix = A.matrix := rfl

@[simp] theorem translate_param {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ)
    (i : Fin m) :
    (A.translate g).param i = A.param i * (evalCharacter (A.matrix i) g)⁻¹ := rfl

@[simp] theorem translate_one {m n : ℕ} (A : ToricArrangement m n) : A.translate 1 = A :=
  ToricArrangement.ext rfl (funext fun _ ↦ by simp)

/-- Iterated torus translation satisfies `(A.translate g₁).translate g₂ = A.translate (g₁ * g₂)`. -/
theorem translate_mul {m n : ℕ} (A : ToricArrangement m n) (g₁ g₂ : (Fin n → ℂ)ˣ) :
    (A.translate g₁).translate g₂ = A.translate (g₁ * g₂) := by
  refine ToricArrangement.ext rfl (funext fun i ↦ ?_)
  simp only [translate_matrix, translate_param, evalCharacter_mul, mul_inv, mul_assoc]

/-- Multiplicative translation `C^r` diffeomorphism `t ↦ t * g⁻¹` on `(Fin n → ℂ)ˣ` over `𝕜`, with
inverse `s ↦ s * g`. -/
def torusTranslateDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (g : (Fin n → ℂ)ˣ) :
    (Fin n → ℂ)ˣ ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (Fin n → ℂ)ˣ where
  toFun t := t * g⁻¹
  invFun s := s * g
  left_inv t := inv_mul_cancel_right t g
  right_inv s := mul_inv_cancel_right s g
  contMDiff_toFun := contMDiff_id.mul contMDiff_const
  contMDiff_invFun := contMDiff_id.mul contMDiff_const

/-- Explicit evaluation unfolding of `ToricArrangement.torusTranslateDiffeomorph`. -/
theorem torusTranslateDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {n : ℕ} (g t : (Fin n → ℂ)ˣ) :
    torusTranslateDiffeomorph 𝕜 r g t = t * g⁻¹ := rfl

@[simp, grind =] theorem torusTranslateDiffeomorph_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (g t : (Fin n → ℂ)ˣ) :
    torusTranslateDiffeomorph 𝕜 r g t = t * g⁻¹ := rfl

@[simp] theorem torusTranslateDiffeomorph_symm (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {n : ℕ} (g : (Fin n → ℂ)ˣ) :
    (torusTranslateDiffeomorph 𝕜 r g).symm = torusTranslateDiffeomorph 𝕜 r g⁻¹ := by
  refine Diffeomorph.ext fun s ↦ ?_
  change s * g = _
  simp

/-- `torusTranslateDiffeomorph 𝕜 r g` maps `A.subtorus i` bijectively onto
`(A.translate g).subtorus i`. -/
theorem image_subtorus_torusTranslateDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (g : (Fin n → ℂ)ˣ) (i : Fin m) :
    torusTranslateDiffeomorph 𝕜 r g '' A.subtorus i = (A.translate g).subtorus i := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [mem_subtorus_iff] at ht ⊢; simp [ht]
  · intro hs
    refine ⟨s * g, ?_, mul_inv_cancel_right s g⟩
    rw [mem_subtorus_iff] at hs ⊢
    simp only [translate_matrix, translate_param] at hs
    rw [evalCharacter_mul, hs, inv_mul_cancel_right]

/-- `torusTranslateDiffeomorph 𝕜 r g` maps `(A.complement : Set (Fin n → ℂ)ˣ)` onto
`((A.translate g).complement : Set (Fin n → ℂ)ˣ)`. -/
theorem image_complement_torusTranslateDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (g : (Fin n → ℂ)ˣ) :
    torusTranslateDiffeomorph 𝕜 r g '' (A.complement : Set (Fin n → ℂ)ˣ) =
      ((A.translate g).complement : Set (Fin n → ℂ)ˣ) := by
  ext s
  simp only [SetLike.mem_coe, mem_image, mem_complement_iff, translate_matrix, translate_param]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    simp only [torusTranslateDiffeomorph_apply, evalCharacter_mul, evalCharacter_inv]
    exact fun h ↦ ht i (mul_right_cancel h)
  · intro hs
    refine ⟨s * g, fun i h ↦ hs i ?_, mul_inv_cancel_right s g⟩
    rw [evalCharacter_mul] at h
    rw [← h, mul_inv_cancel_right]

/-- Restriction of `torusTranslateDiffeomorph 𝕜 r g` to a global `C^r` diffeomorphism over `𝕜`
between the complement manifolds `A.complement` and `(A.translate g).complement`. -/
def complementTranslateDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ) :
    A.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ (A.translate g).complement :=
  (torusTranslateDiffeomorph 𝕜 r g).restrictOpens A.complement (A.translate g).complement
    (image_complement_torusTranslateDiffeomorph 𝕜 r A g)

/-- Explicit unfolding of `ToricArrangement.complementTranslateDiffeomorph`. -/
theorem complementTranslateDiffeomorph_def (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ) :
    complementTranslateDiffeomorph 𝕜 r A g =
      (torusTranslateDiffeomorph 𝕜 r g).restrictOpens A.complement (A.translate g).complement
        (image_complement_torusTranslateDiffeomorph 𝕜 r A g) := rfl

@[simp, grind =] theorem coe_complementTranslateDiffeomorph_apply (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n)
    (g : (Fin n → ℂ)ˣ) (t : A.complement) :
    (complementTranslateDiffeomorph 𝕜 r A g t : (Fin n → ℂ)ˣ) = t.val * g⁻¹ := rfl

/-- Evaluating `(complementTranslateDiffeomorph 𝕜 r A g).symm` at `s` gives `s.1 * g` in
`(Fin n → ℂ)ˣ`. -/
theorem coe_complementTranslateDiffeomorph_symm_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (A : ToricArrangement m n) (g : (Fin n → ℂ)ˣ)
    (s : (A.translate g).complement) :
    ((complementTranslateDiffeomorph 𝕜 r A g).symm s : (Fin n → ℂ)ˣ) = s.val * g := rfl

/-- Single-coordinate rescaling element in `(Fin n → ℂ)ˣ` equal to `γ` at coordinate `j₀` and `1`
at every coordinate `j ≠ j₀`. -/
def coordScale {n : ℕ} (j₀ : Fin n) (γ : ℂˣ) : (Fin n → ℂ)ˣ :=
  MulEquiv.piUnits.symm (Function.update (1 : Fin n → ℂˣ) j₀ γ)

/-- Explicit unfolding of `ToricArrangement.coordScale`. -/
theorem coordScale_def {n : ℕ} (j₀ : Fin n) (γ : ℂˣ) :
    coordScale j₀ γ = MulEquiv.piUnits.symm (Function.update (1 : Fin n → ℂˣ) j₀ γ) := rfl

@[simp] theorem mulEquiv_piUnits_coordScale {n : ℕ} (j₀ : Fin n) (γ : ℂˣ) :
    MulEquiv.piUnits (coordScale j₀ γ) = Function.update (1 : Fin n → ℂˣ) j₀ γ :=
  MulEquiv.piUnits.apply_symm_apply _

@[simp] theorem coe_coordScale_same {n : ℕ} (j₀ : Fin n) (γ : ℂˣ) :
    (coordScale j₀ γ : Fin n → ℂ) j₀ = (γ : ℂ) := by
  change ((MulEquiv.piUnits (coordScale j₀ γ) j₀ : ℂˣ) : ℂ) = (γ : ℂ); simp

/-- At any coordinate `j ≠ j₀`, `(coordScale j₀ γ : Fin n → ℂ) j = 1`. -/
theorem coe_coordScale_of_ne {n : ℕ} {j j₀ : Fin n} {γ : ℂˣ} (hj : j ≠ j₀) :
    (coordScale j₀ γ : Fin n → ℂ) j = 1 := by
  change ((MulEquiv.piUnits (coordScale j₀ γ) j : ℂˣ) : ℂ) = 1; simp [hj]

@[simp] theorem coordScale_one {n : ℕ} (j₀ : Fin n) : coordScale j₀ 1 = 1 := by
  apply MulEquiv.piUnits.injective; simp

/-- Single-coordinate rescaling is multiplicative in `γ : ℂˣ`. -/
theorem coordScale_mul {n : ℕ} (j₀ : Fin n) (γ₁ γ₂ : ℂˣ) :
    coordScale j₀ (γ₁ * γ₂) = coordScale j₀ γ₁ * coordScale j₀ γ₂ := by
  apply MulEquiv.piUnits.injective; ext j; by_cases hj : j = j₀ <;> simp [hj]

@[simp] theorem coordScale_inv {n : ℕ} (j₀ : Fin n) (γ : ℂˣ) :
    (coordScale j₀ γ)⁻¹ = coordScale j₀ γ⁻¹ := by
  apply mul_left_cancel (a := coordScale j₀ γ)
  rw [mul_inv_cancel, ← coordScale_mul, mul_inv_cancel, coordScale_one]

/-- Evaluating any character `row : Fin n → ℤ` at `coordScale j₀ γ` yields `γ ^ row j₀`. -/
@[simp] theorem evalCharacter_coordScale {n : ℕ} (row : Fin n → ℤ) (j₀ : Fin n) (γ : ℂˣ) :
    evalCharacter row (coordScale j₀ γ) = γ ^ row j₀ := by
  rw [evalCharacter_def, mulEquiv_piUnits_coordScale, Finset.prod_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

/-- Injectivity characterization `coordScale j₀ γ₁ = coordScale j₀ γ₂ ↔ γ₁ = γ₂`. -/
@[simp] theorem coordScale_eq_iff {n : ℕ} (j₀ : Fin n) (γ₁ γ₂ : ℂˣ) :
    coordScale j₀ γ₁ = coordScale j₀ γ₂ ↔ γ₁ = γ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa using congrArg (fun u ↦ MulEquiv.piUnits u j₀) h

/-- Translating `A` by `coordScale j₀ γ` multiplies `A.param i` by `(γ ^ A.matrix i j₀)⁻¹`. -/
theorem translate_coordScale_param {m n : ℕ} (A : ToricArrangement m n) (j₀ : Fin n) (γ : ℂˣ)
    (i : Fin m) :
    (A.translate (coordScale j₀ γ)).param i = A.param i * (γ ^ A.matrix i j₀)⁻¹ := by
  rw [translate_param, evalCharacter_coordScale]

/-- For every nonzero integer `d ≠ 0` and every `α : ℂˣ`, there exists `γ : ℂˣ` satisfying
`γ ^ d = α`. -/
theorem exists_unit_zpow_eq {d : ℤ} (hd : d ≠ 0) (α : ℂˣ) : ∃ γ : ℂˣ, γ ^ d = α := by
  obtain ⟨k, rfl | rfl⟩ := d.eq_nat_or_neg
  · have hk : 0 < k := by omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (α : ℂ) hk
    have hz0 : z ≠ 0 := fun h ↦ α.ne_zero (by rw [← hz, h, zero_pow hk.ne'])
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    simpa using hz
  · have hk : 0 < k := by omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (α : ℂ) hk
    have hz0 : z ≠ 0 := fun h ↦ α.ne_zero (by rw [← hz, h, zero_pow hk.ne'])
    refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
    rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
    exact Units.ext (by simpa using hz)

private theorem circleExp_two_pi_div_ne_one {k : ℕ} (hk : 2 ≤ k) :
    Circle.exp (2 * Real.pi / (k : ℝ)) ≠ 1 := by
  by_cases hk2 : k = 2
  · subst hk2
    push_cast
    have hdiv : (2 * Real.pi / (2 : ℝ)) = Real.pi := by ring
    rw [hdiv]
    exact Circle.exp_pi_ne_one
  · have hk3 : 3 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hθ_pos : 0 < 2 * Real.pi / (k : ℝ) := by positivity
    have hθ_lt_pi : 2 * Real.pi / (k : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hk_pos]
      have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith [Real.pi_pos]
    intro h1
    have him : (Circle.exp (2 * Real.pi / (k : ℝ)) : ℂ).im = (1 : ℂ).im :=
      congrArg Complex.im (congrArg Subtype.val h1)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
      Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne' him

/-- Whenever `2 ≤ d.natAbs`, every `α : ℂˣ` admits at least two distinct integer-power roots
`γ₁ ≠ γ₂` in `ℂˣ` with `γ₁ ^ d = α` and `γ₂ ^ d = α`. -/
theorem exists_ne_unit_zpow_eq {d : ℤ} (hd : 2 ≤ d.natAbs) (α : ℂˣ) :
    ∃ γ₁ γ₂ : ℂˣ, γ₁ ≠ γ₂ ∧ γ₁ ^ d = α ∧ γ₂ ^ d = α := by
  have hd0 : d ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  obtain ⟨γ₁, hγ₁⟩ := exists_unit_zpow_eq hd0 α
  let ζc : Circle := Circle.exp (2 * Real.pi / (d.natAbs : ℝ))
  let ζ : ℂˣ := Circle.toUnits ζc
  have hζ_ne : ζ ≠ 1 := by
    intro h
    apply circleExp_two_pi_div_ne_one hd
    apply Circle.ext
    simpa [ζ, ζc] using congrArg Units.val h
  have hζc_pow : ζc ^ d.natAbs = 1 := by
    apply Circle.ext
    have hk0 : (d.natAbs : ℝ) ≠ 0 := by positivity
    rw [← Circle.exp_natCast_mul]
    have hmul : (d.natAbs : ℝ) * (2 * Real.pi / (d.natAbs : ℝ)) = 2 * Real.pi :=
      mul_div_cancel₀ _ hk0
    rw [hmul, Circle.coe_exp, Circle.coe_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have hζ_pow : ζ ^ d.natAbs = 1 := by
    rw [← map_pow, hζc_pow, map_one]
  have hζ_zpow : ζ ^ d = 1 := by
    rcases Int.natAbs_eq d with h | h
    · rw [h, zpow_natCast, hζ_pow]
    · rw [h, zpow_neg, zpow_natCast, hζ_pow, inv_one]
  refine ⟨γ₁, γ₁ * ζ, ?_, hγ₁, ?_⟩
  · intro heq
    exact hζ_ne (mul_left_cancel (heq.symm.trans (mul_one γ₁).symm))
  · rw [mul_zpow, hγ₁, hζ_zpow, mul_one]

end TranslationAndRoots

end ToricArrangement

end
