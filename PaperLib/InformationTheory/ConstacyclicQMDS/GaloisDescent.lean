module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.RowOperations

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Galois Conjugation of Linear Codes and Descent of Homogeneous Linear Systems

This module develops coordinatewise Galois conjugation of linear codes, the Hermitian–Euclidean dual
correspondence for involutive field automorphisms, and Galois descent of homogeneous linear systems
`A *ᵥ x = 0` over quadratic Galois extensions `(E, σ)`:

1. **Coordinatewise `σ`-conjugation (`TauCeti.wordMap`, `TauCeti.codeMap`)**:
   maps `C : LinearCode E ι` along `σ : E ≃+* E`, preserving `Module.finrank`, `hammingNorm`,
   `Set.hammingMinDist`, and `TauCeti.IsMDS`.
2. **Hermitian–Euclidean bridge (`TauCeti.galoisDual_eq_euclideanDual_codeMap`,
   `TauCeti.le_galoisDual_iff_codeMap_le_euclideanDual`)**:
   for involutive `σ : E ≃+* E`, identifies `σ.galoisDual C` with
   `Submodule.euclideanDual (codeMap σ C)` and `codeMap σ (Submodule.euclideanDual C)`, proves MDS
   preservation for proper nonzero codes, and derives `2 * Module.finrank E C ≤ Fintype.card ι` for
   `σ`-Hermitian self-orthogonal codes.
3. **Row equivalence and Galois descent of homogeneous kernels (`Matrix.RowEquivalent`,
   `Matrix.rowEquivalent_iff_range_vecMulLinear_eq`,
   `Matrix.rowEquivalent_iff_ker_mulVecLin_eq`,
   `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_of_ker_ne_bot`,
   `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_iff`,
   `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_iff_rowEquivalent`)**:
   characterizes Mathlib's `A.RowEquivalent B` over a field by equality of row spaces and right
   kernels `LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin`, descends any nontrivial
   `σ`-stable right kernel to a nonzero vector over the fixed subfield
   `(σ : E →+* E).eqLocusField (RingHom.id E)`, and proves the three-way equivalence between fixed-
   field solvability, `σ`-stability of `ker A.mulVecLin`, and row equivalence
   `(A.map σ).RowEquivalent A` whenever `Module.finrank E (LinearMap.ker A.mulVecLin) = 1`.

## Main declarations

- `TauCeti.wordMap`, `TauCeti.codeMap`: coordinatewise `σ`-action on words and linear codes.
- `TauCeti.finrank_codeMap`, `TauCeti.hammingMinDist_codeMap`, `TauCeti.isMDS_codeMap_iff`:
  dimension, minimum Hamming distance, and MDS invariance under `codeMap`.
- `TauCeti.galoisDual_eq_euclideanDual_codeMap`, `TauCeti.galoisDual_eq_codeMap_euclideanDual`,
  `TauCeti.le_galoisDual_iff_codeMap_le_euclideanDual`, `TauCeti.isMDS_galoisDual_iff`,
  `TauCeti.two_mul_finrank_le_card_of_le_galoisDual`: Hermitian–Euclidean duality bridge, MDS
  duality, and the `2 k ≤ n` dimension bound.
- `Matrix.rowEquivalent_iff_range_vecMulLinear_eq`, `Matrix.rowEquivalent_iff_ker_mulVecLin_eq`,
  `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_of_ker_ne_bot`,
  `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_iff`,
  `Matrix.exists_ne_zero_mulVec_eq_zero_fixedField_iff_rowEquivalent`: row equivalence and Galois
  descent of homogeneous linear systems.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

section CodeMap

variable {R E ι : Type*}

/-- Coordinatewise application of a ring automorphism `σ : R ≃+* R` to a word `x : ι → R`. -/
def wordMap [Semiring R] (σ : R ≃+* R) (x : ι → R) : ι → R :=
  fun i ↦ σ (x i)

/-- Definitional expansion of `TauCeti.wordMap`. -/
theorem wordMap_def [Semiring R] (σ : R ≃+* R) (x : ι → R) :
    wordMap σ x = fun i ↦ σ (x i) :=
  rfl

/-- Coordinate evaluation of `TauCeti.wordMap`. -/
@[simp, grind =]
theorem wordMap_apply [Semiring R] (σ : R ≃+* R) (x : ι → R) (i : ι) :
    wordMap σ x i = σ (x i) :=
  rfl

/-- `TauCeti.wordMap` maps the zero word to `0`. -/
@[simp]
theorem wordMap_zero [Semiring R] (σ : R ≃+* R) :
    wordMap σ (0 : ι → R) = 0 := by
  ext i; simp

/-- `TauCeti.wordMap` distributes over word addition. -/
@[simp]
theorem wordMap_add [Semiring R] (σ : R ≃+* R) (x y : ι → R) :
    wordMap σ (x + y) = wordMap σ x + wordMap σ y := by
  ext i; simp

/-- `TauCeti.wordMap` is `σ`-semilinear with respect to scalar multiplication. -/
@[simp]
theorem wordMap_smul [Semiring R] (σ : R ≃+* R) (c : R) (x : ι → R) :
    wordMap σ (c • x) = σ c • wordMap σ x := by
  ext i; simp

/-- Composing `wordMap σ.symm` and `wordMap σ` yields the identity. -/
@[simp]
theorem wordMap_symm_wordMap [Semiring R] (σ : R ≃+* R) (x : ι → R) :
    wordMap σ.symm (wordMap σ x) = x := by
  ext i; simp

/-- Composing `wordMap σ` and `wordMap σ.symm` yields the identity. -/
@[simp]
theorem wordMap_wordMap_symm [Semiring R] (σ : R ≃+* R) (x : ι → R) :
    wordMap σ (wordMap σ.symm x) = x := by
  ext i; simp

/-- For an involutive automorphism `σ`, applying `wordMap σ` twice is the identity. -/
theorem wordMap_involutive [Semiring R] {σ : R ≃+* R} (hσ : Function.Involutive σ) :
    Function.Involutive (wordMap σ : (ι → R) → (ι → R)) := fun x ↦ by
  ext i; exact hσ (x i)

/-- Coordinatewise `σ`-conjugate `C^σ` of a linear code `C : Submodule R (ι → R)`. -/
def codeMap [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) : Submodule R (ι → R) where
  carrier := {y : ι → R | wordMap σ.symm y ∈ C}
  add_mem' {y z} hy hz := by
    change wordMap σ.symm (y + z) ∈ C
    rw [wordMap_add]
    exact C.add_mem hy hz
  zero_mem' := by
    change wordMap σ.symm 0 ∈ C
    rw [wordMap_zero]
    exact C.zero_mem
  smul_mem' c {y} hy := by
    change wordMap σ.symm (c • y) ∈ C
    rw [wordMap_smul]
    exact C.smul_mem (σ.symm c) hy

/-- Preimage membership characterization `y ∈ codeMap σ C ↔ wordMap σ.symm y ∈ C`. -/
@[simp, grind =]
theorem mem_codeMap_iff_symm [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) (y : ι → R) :
    y ∈ codeMap σ C ↔ wordMap σ.symm y ∈ C :=
  Iff.rfl

/-- Image membership characterization `y ∈ codeMap σ C ↔ ∃ x ∈ C, wordMap σ x = y`. -/
theorem mem_codeMap [Semiring R] {σ : R ≃+* R} {C : Submodule R (ι → R)} {y : ι → R} :
    y ∈ codeMap σ C ↔ ∃ x ∈ C, wordMap σ x = y :=
  ⟨fun hy ↦ ⟨wordMap σ.symm y, hy, wordMap_wordMap_symm σ y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx⟩

/-- Underlying set of `codeMap σ C` is `wordMap σ '' C`. -/
theorem coe_codeMap [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    (codeMap σ C : Set (ι → R)) = wordMap σ '' (C : Set (ι → R)) := by
  ext y
  exact mem_codeMap

/-- `codeMap σ ⊥ = ⊥`. -/
@[simp]
theorem codeMap_bot [Semiring R] (σ : R ≃+* R) :
    codeMap σ (⊥ : Submodule R (ι → R)) = ⊥ := by
  ext y
  rw [mem_codeMap_iff_symm, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using congrArg (wordMap σ) h, fun h ↦ by simp [h]⟩

/-- `codeMap σ ⊤ = ⊤`. -/
@[simp]
theorem codeMap_top [Semiring R] (σ : R ≃+* R) :
    codeMap σ (⊤ : Submodule R (ι → R)) = ⊤ := by
  ext y; simp

/-- `codeMap` is monotone with respect to code inclusion. -/
theorem codeMap_mono [Semiring R] (σ : R ≃+* R) {C₁ C₂ : Submodule R (ι → R)} (h : C₁ ≤ C₂) :
    codeMap σ C₁ ≤ codeMap σ C₂ :=
  fun _ hy ↦ h hy

/-- `codeMap σ.symm (codeMap σ C) = C`. -/
@[simp]
theorem codeMap_symm_codeMap [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    codeMap σ.symm (codeMap σ C) = C := by
  ext x; simp

/-- `codeMap σ (codeMap σ.symm C) = C`. -/
@[simp]
theorem codeMap_codeMap_symm [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    codeMap σ (codeMap σ.symm C) = C := by
  ext x; simp

/-- For involutive `σ`, `codeMap σ (codeMap σ C) = C`. -/
theorem codeMap_codeMap_of_involutive [Semiring R] {σ : R ≃+* R} (hσ : Function.Involutive σ)
    (C : Submodule R (ι → R)) :
    codeMap σ (codeMap σ C) = C := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  simpa [hsymm] using codeMap_symm_codeMap σ C

/-- `codeMap σ C = ⊥ ↔ C = ⊥`. -/
@[simp]
theorem codeMap_eq_bot_iff [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    codeMap σ C = ⊥ ↔ C = ⊥ :=
  ⟨fun h ↦ by simpa [h] using (codeMap_symm_codeMap σ C).symm, fun h ↦ by simp [h]⟩

/-- `codeMap σ C = ⊤ ↔ C = ⊤`. -/
@[simp]
theorem codeMap_eq_top_iff [Semiring R] (σ : R ≃+* R) (C : Submodule R (ι → R)) :
    codeMap σ C = ⊤ ↔ C = ⊤ :=
  ⟨fun h ↦ by simpa [h] using (codeMap_symm_codeMap σ C).symm, fun h ↦ by simp [h]⟩

/-- `codeMap σ` preserves `Module.finrank` over any field `E`. -/
@[simp]
theorem finrank_codeMap [Field E] (σ : E ≃+* E) (C : LinearCode E ι) :
    Module.finrank E (codeMap σ C) = Module.finrank E C := by
  let b := Module.Basis.ofVectorSpace E C
  let v : Module.Basis.ofVectorSpaceIndex E C → codeMap σ C := fun j ↦
    ⟨wordMap σ (b j : ι → E), by simp [(b j).property]⟩
  have hli : LinearIndependent E v := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hval : ∑ i ∈ s, g i • wordMap σ (b i : ι → E) = 0 := by
      simpa [v] using congrArg Subtype.val hsum
    have hpre : ∑ i ∈ s, σ.symm (g i) • (b i : ι → E) = 0 := by
      have h1 := congrArg (wordMap σ.symm) hval
      rw [wordMap_zero] at h1
      have hmap : wordMap σ.symm (∑ i ∈ s, g i • wordMap σ (b i : ι → E)) =
          ∑ i ∈ s, σ.symm (g i) • (b i : ι → E) := by
        ext k
        simp [wordMap_apply, map_sum]
      rwa [hmap] at h1
    have hsub : ∑ i ∈ s, σ.symm (g i) • b i = 0 := Subtype.ext (by simpa using hpre)
    have h0 := linearIndependent_iff'.mp b.linearIndependent s (fun i ↦ σ.symm (g i)) hsub j hj
    exact σ.symm.injective (by simpa using h0)
  have hsp : ⊤ ≤ Submodule.span E (Set.range v) := by
    rintro ⟨y, hy⟩ _
    let u : C := ⟨wordMap σ.symm y, hy⟩
    have hu_sum : (u : ι → E) = ∑ j ∈ (b.repr u).support, (b.repr u j) • (b j : ι → E) := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        congrArg Subtype.val (b.linearCombination_repr u).symm
    have hy_eq : (⟨y, hy⟩ : codeMap σ C) =
        ∑ j ∈ (b.repr u).support, σ (b.repr u j) • v j := by
      ext k
      have hk := congrFun (congrArg (wordMap σ) hu_sum) k
      simpa [u, v, wordMap_apply, map_sum] using hk
    rw [hy_eq]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b' := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_nat_card_basis b', Module.finrank_eq_nat_card_basis b]

/-- `wordMap σ` preserves pairwise Hamming distance. -/
@[simp]
theorem hammingDist_wordMap [Semiring R] [DecidableEq R] [Fintype ι] (σ : R ≃+* R)
    (x y : ι → R) :
    hammingDist (wordMap σ x) (wordMap σ y) = hammingDist x y := by
  simp only [hammingDist, wordMap_apply, ne_eq, σ.injective.eq_iff]

/-- `wordMap σ` preserves Hamming weight (`hammingNorm`). -/
@[simp]
theorem hammingNorm_wordMap [Semiring R] [DecidableEq R] [Fintype ι] (σ : R ≃+* R) (x : ι → R) :
    hammingNorm (wordMap σ x) = hammingNorm x := by
  rw [← hammingDist_zero_right, ← wordMap_zero σ, hammingDist_wordMap, hammingDist_zero_right]

/-- `codeMap σ` preserves the minimum Hamming distance `Set.hammingMinDist`. -/
@[simp]
theorem hammingMinDist_codeMap [Semiring R] [DecidableEq R] [Fintype ι] (σ : R ≃+* R)
    (C : Submodule R (ι → R)) :
    Set.hammingMinDist (codeMap σ C : Set (ι → R)) = Set.hammingMinDist (C : Set (ι → R)) := by
  rw [Set.hammingMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x', hx', y', hy', hne', rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_codeMap.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_codeMap.mp hy'
    exact ⟨x, hx, y, hy, fun hxy ↦ hne' (congrArg (wordMap σ) hxy),
      (hammingDist_wordMap σ x y).symm⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    refine ⟨wordMap σ x, mem_codeMap.mpr ⟨x, hx, rfl⟩, wordMap σ y,
      mem_codeMap.mpr ⟨y, hy, rfl⟩, fun h ↦ hne ?_, hammingDist_wordMap σ x y⟩
    simpa using congrArg (wordMap σ.symm) h

/-- `codeMap σ` preserves the Maximum Distance Separable (`TauCeti.IsMDS`) property. -/
@[simp]
theorem isMDS_codeMap_iff [Field E] [DecidableEq E] [Fintype ι] (σ : E ≃+* E)
    (C : LinearCode E ι) :
    IsMDS (codeMap σ C) ↔ IsMDS C := by
  simp only [isMDS_def, ne_eq, codeMap_eq_bot_iff, finrank_codeMap, hammingMinDist_codeMap]

end CodeMap

section HermitianEuclideanBridge

variable {E ι : Type*} [Field E] [Fintype ι]

/-- For any `σ : E ≃+* E`, `σ.galoisDual C` equals `Submodule.euclideanDual (codeMap σ.symm C)`. -/
theorem galoisDual_eq_euclideanDual_codeMap_symm (σ : E ≃+* E) (C : LinearCode E ι) :
    σ.galoisDual C = Submodule.euclideanDual (codeMap σ.symm C) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_euclideanDual]
  constructor
  · intro hy z hz
    obtain ⟨x, hx, rfl⟩ := mem_codeMap.mp hz
    have h0 := hy x hx
    have hsum : σ (wordMap σ.symm x ⬝ᵥ y) = ∑ i, x i * σ (y i) := by
      simp only [dotProduct, wordMap_apply, map_sum, map_mul, RingEquiv.apply_symm_apply]
    exact σ.injective (by rw [hsum, h0, map_zero])
  · intro hy x hx
    have hz : wordMap σ.symm x ∈ codeMap σ.symm C := mem_codeMap.mpr ⟨x, hx, rfl⟩
    have h0 := hy (wordMap σ.symm x) hz
    have hsum : ∑ i, x i * σ (y i) = σ (wordMap σ.symm x ⬝ᵥ y) := by
      simp only [dotProduct, wordMap_apply, map_sum, map_mul, RingEquiv.apply_symm_apply]
    rw [hsum, h0, map_zero]

/-- **Hermitian–Euclidean dual identity**: for an involutive automorphism `σ : E ≃+* E`, the
Hermitian dual `σ.galoisDual C` equals the Euclidean dual `Submodule.euclideanDual (codeMap σ C)`.
-/
theorem galoisDual_eq_euclideanDual_codeMap {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (C : LinearCode E ι) :
    σ.galoisDual C = Submodule.euclideanDual (codeMap σ C) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  simpa [hsymm] using galoisDual_eq_euclideanDual_codeMap_symm σ C

/-- Symmetric form `σ.galoisDual C = codeMap σ (Submodule.euclideanDual C)` for involutive `σ`. -/
theorem galoisDual_eq_codeMap_euclideanDual {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (C : LinearCode E ι) :
    σ.galoisDual C = codeMap σ (Submodule.euclideanDual C) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  ext y
  rw [RingEquiv.mem_galoisDual, mem_codeMap_iff_symm, hsymm, Submodule.mem_euclideanDual]
  rfl

/-- **Hermitian self-orthogonality criterion**: for involutive `σ : E ≃+* E`, a linear code `C` is
`σ`-Hermitian self-orthogonal (`C ≤ σ.galoisDual C`) if and only if `codeMap σ C` is contained in
the Euclidean dual `Submodule.euclideanDual C`. -/
theorem le_galoisDual_iff_codeMap_le_euclideanDual {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (C : LinearCode E ι) :
    C ≤ σ.galoisDual C ↔ codeMap σ C ≤ Submodule.euclideanDual C := by
  rw [galoisDual_eq_codeMap_euclideanDual hσ]
  exact ⟨fun h ↦ by simpa [codeMap_codeMap_of_involutive hσ] using codeMap_mono σ h,
    fun h ↦ by simpa [codeMap_codeMap_of_involutive hσ] using codeMap_mono σ h⟩

/-- For involutive `σ` and any proper nonzero code `C` (`C ≠ ⊥`, `C ≠ ⊤`), `σ.galoisDual C` is MDS
if and only if `C` is MDS. -/
theorem isMDS_galoisDual_iff [DecidableEq E] {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {C : LinearCode E ι} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    IsMDS (σ.galoisDual C) ↔ IsMDS C := by
  rw [galoisDual_eq_euclideanDual_codeMap hσ]
  have hbot' : codeMap σ C ≠ ⊥ := (codeMap_eq_bot_iff σ C).not.mpr hbot
  have htop' : codeMap σ C ≠ ⊤ := (codeMap_eq_top_iff σ C).not.mpr htop
  rw [← isMDS_iff_isMDS_euclideanDual hbot' htop', isMDS_codeMap_iff]

/-- Every `σ`-Hermitian self-orthogonal linear code `C ≤ σ.galoisDual C` satisfies
`2 * Module.finrank E C ≤ Fintype.card ι`. -/
theorem two_mul_finrank_le_card_of_le_galoisDual {σ : E ≃+* E} {C : LinearCode E ι}
    (h : C ≤ σ.galoisDual C) :
    2 * Module.finrank E C ≤ Fintype.card ι := by
  have hle : Module.finrank E C ≤ Module.finrank E (σ.galoisDual C) := Submodule.finrank_mono h
  have hsum := RingEquiv.finrank_add_finrank_galoisDual σ C
  omega

end HermitianEuclideanBridge

end TauCeti

namespace Matrix

section RowEquivalence

/-- Left multiplication by a unit `U : Matrix ρ ρ R` (`IsUnit U`) produces a row-equivalent matrix.
-/
theorem rowEquivalent_mul_left_of_isUnit {R ρ ι : Type*} [CommRing R] [Fintype ρ] [DecidableEq ρ]
    {U : Matrix ρ ρ R} (hU : IsUnit U) (A : Matrix ρ ι R) :
    (U * A).RowEquivalent A :=
  RowEquivalent.symm ⟨hU.unit, rfl⟩

/-- Permuting rows along an equivalence `e : ρ ≃ ρ` produces a row-equivalent matrix. -/
theorem rowEquivalent_submatrix_rows_equiv {R ρ ι : Type*} [CommRing R] [Fintype ρ] [DecidableEq ρ]
    (e : ρ ≃ ρ) (A : Matrix ρ ι R) :
    (A.submatrix e id).RowEquivalent A := by
  let P : Matrix ρ ρ R := Matrix.of fun r s ↦ if e r = s then 1 else 0
  let Q : Matrix ρ ρ R := Matrix.of fun r s ↦ if e.symm r = s then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j; simp [P, Q, Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  have hQP : Q * P = 1 := by
    ext i j; simp [P, Q, Matrix.mul_apply, Matrix.one_apply, ← Equiv.eq_symm_apply]
  have hPA : P * A = A.submatrix e id := by
    ext i j; simp [P, Matrix.mul_apply]
  exact RowEquivalent.symm ⟨⟨P, Q, hPQ, hQP⟩, hPA⟩

/-- **Row equivalence ↔ identical row space**: over a field, two matrices are row equivalent
(`Matrix.RowEquivalent`, i.e., in the same left `GL ρ E`-orbit) if and only if they have the same
row space `LinearMap.range A.vecMulLinear`. -/
theorem rowEquivalent_iff_range_vecMulLinear_eq {E ρ ι : Type*} [Field E] [Fintype ρ]
    [DecidableEq ρ] (A B : Matrix ρ ι E) :
    A.RowEquivalent B ↔ LinearMap.range A.vecMulLinear = LinearMap.range B.vecMulLinear := by
  constructor
  · rintro ⟨g, rfl⟩
    change LinearMap.range A.vecMulLinear = LinearMap.range ((g : Matrix ρ ρ E) * A).vecMulLinear
    have h := Matrix.generatedBy_mul_eq_of_isUnit (g : Matrix ρ ρ E) A g.isUnit
    simpa only [Matrix.generatedBy_def] using h.symm
  · intro h
    let f := A.vecMulLinear
    let g := B.vecMulLinear
    obtain ⟨Cf, hCf⟩ := Submodule.exists_isCompl (LinearMap.ker f)
    obtain ⟨Cg, hCg⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    let ef : Cf ≃ₗ[E] LinearMap.range f :=
      (Submodule.quotientEquivOfIsCompl _ _ hCf).symm.trans f.quotKerEquivRange
    let eg : Cg ≃ₗ[E] LinearMap.range g :=
      (Submodule.quotientEquivOfIsCompl _ _ hCg).symm.trans g.quotKerEquivRange
    have hker_dim : Module.finrank E (LinearMap.ker g) = Module.finrank E (LinearMap.ker f) := by
      have hf := LinearMap.finrank_range_add_finrank_ker f
      have hg := LinearMap.finrank_range_add_finrank_ker g
      have hrange : LinearMap.range f = LinearMap.range g := h
      rw [hrange] at hf
      omega
    let ek : LinearMap.ker g ≃ₗ[E] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hker_dim
    let ec : Cg ≃ₗ[E] Cf := eg.trans ((LinearEquiv.ofEq _ _ h.symm).trans ef.symm)
    let e : (ρ → E) ≃ₗ[E] (ρ → E) :=
      (Submodule.prodEquivOfIsCompl _ _ hCg).symm.trans
        ((ek.prodCongr ec).trans (Submodule.prodEquivOfIsCompl _ _ hCf))
    have hec : ∀ y : Cg, f (ec y : ρ → E) = g (y : ρ → E) := by
      intro y
      have h1 : (ef (ec y) : ι → E) = (eg y : ι → E) := by
        simp [ec]
      simpa [ef, eg] using h1
    have he : ∀ v : ρ → E, f (e v) = g v := by
      intro v
      obtain ⟨⟨k, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hCg).surjective v
      have hk_ker : g (k : ρ → E) = 0 := k.property
      have hek_ker : f (ek k : ρ → E) = 0 := (ek k).property
      simp [e, map_add, hk_ker, hek_ker, hec]
    let U : Matrix ρ ρ E := (LinearMap.toMatrix' e.toLinearMap)ᵀ
    let V : Matrix ρ ρ E := (LinearMap.toMatrix' e.symm.toLinearMap)ᵀ
    have hUV : U * V = 1 := by
      rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id, Matrix.transpose_one]
    have hVU : V * U = 1 := by
      rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id, Matrix.transpose_one]
    have hUA : U * A = B := by
      ext r c
      have hrow : Pi.single r (1 : E) ᵥ* (U * A) = Pi.single r (1 : E) ᵥ* B := by
        rw [← Matrix.vecMul_vecMul]
        have hvU : Pi.single r (1 : E) ᵥ* U = e (Pi.single r (1 : E)) := by
          dsimp only [U]
          rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
          rfl
        rw [hvU]
        exact he (Pi.single r 1)
      have hrc := congrFun hrow c
      simpa [Matrix.single_vecMul] using hrc
    exact ⟨⟨U, V, hUV, hVU⟩, hUA⟩

end RowEquivalence

section RowKernelDuality

variable {E ρ ι : Type*} [Field E] [Fintype ρ] [Fintype ι]

/-- Right kernel of `A.mulVecLin` is the Euclidean dual of the row space `range A.vecMulLinear`. -/
theorem ker_mulVecLin_eq_euclideanDual_range (A : Matrix ρ ι E) :
    LinearMap.ker A.mulVecLin = Submodule.euclideanDual (LinearMap.range A.vecMulLinear) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_euclideanDual]
  constructor
  · intro hx y hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
    rw [vecMulLinear_apply, ← dotProduct_mulVec]
    rw [mulVecLin_apply] at hx
    rw [hx, dotProduct_zero]
  · intro hx
    ext r
    classical
    have hrow : A.vecMulLinear (Pi.single r 1) ∈ LinearMap.range A.vecMulLinear :=
      LinearMap.mem_range_self _ _
    have h0 := hx _ hrow
    rw [vecMulLinear_apply, single_vecMul, one_smul] at h0
    exact h0

/-- **Row equivalence ↔ identical right solution space**: `A` and `B` are row equivalent if and only
if `LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin`. -/
theorem rowEquivalent_iff_ker_mulVecLin_eq [DecidableEq ρ] (A B : Matrix ρ ι E) :
    A.RowEquivalent B ↔ LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
  rw [rowEquivalent_iff_range_vecMulLinear_eq, ker_mulVecLin_eq_euclideanDual_range,
    ker_mulVecLin_eq_euclideanDual_range]
  exact ⟨fun h ↦ congrArg Submodule.euclideanDual h, fun h ↦ by
    have h2 := congrArg Submodule.euclideanDual h
    simpa only [Submodule.euclideanDual_euclideanDual] using h2⟩

end RowKernelDuality

section KernelDescent

variable {E ρ ι : Type*} [Field E] [Fintype ι]

/-- Entrywise `σ`-conjugation of `A` conjugates its right kernel via `TauCeti.codeMap σ`. -/
theorem ker_map_mulVecLin {σ : E ≃+* E} (hσ : Function.Involutive σ) (A : Matrix ρ ι E) :
    LinearMap.ker (A.map σ).mulVecLin = TauCeti.codeMap σ (LinearMap.ker A.mulVecLin) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  ext x
  rw [LinearMap.mem_ker, TauCeti.mem_codeMap_iff_symm, hsymm, LinearMap.mem_ker]
  simp only [mulVecLin_apply, funext_iff, Pi.zero_apply, mulVec, dotProduct, map_apply,
    TauCeti.wordMap_apply]
  refine forall_congr' fun r ↦ ?_
  have heq : ∑ i, σ (A r i) * x i = σ (∑ i, A r i * σ (x i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hσ (x i)]
  rw [heq, map_eq_zero_iff σ σ.injective]

/-- **Galois descent of nontrivial `σ`-stable right kernels**: if `σ : E ≃+* E` is a nontrivial
involution (`σ ≠ RingHom.id`), `LinearMap.ker A.mulVecLin ≠ ⊥`, and `ker A.mulVecLin` is stable
under `TauCeti.wordMap σ`, then `A *ᵥ b = 0` admits a nonzero solution `b` with all coordinates in
the fixed subfield `(σ : E →+* E).eqLocusField (RingHom.id E)`. -/
theorem exists_ne_zero_mulVec_eq_zero_fixedField_of_ker_ne_bot {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (hne : (σ : E →+* E) ≠ RingHom.id E) {A : Matrix ρ ι E}
    (hker : LinearMap.ker A.mulVecLin ≠ ⊥)
    (hstab : ∀ c : ι → E, A *ᵥ c = 0 → A *ᵥ TauCeti.wordMap σ c = 0) :
    ∃ b : ι → (σ : E →+* E).eqLocusField (RingHom.id E),
      b ≠ 0 ∧ A *ᵥ (fun i ↦ (b i : E)) = 0 := by
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, mulVecLin_apply] at hc_mem
  obtain ⟨α, hα⟩ := RingHom.exists_notMem_eqLocusField hne
  have hσα_ne : σ α ≠ α := by
    rwa [RingHom.mem_eqLocusField, RingHom.id_apply, RingHom.coe_coe] at hα
  let w₁ : ι → (σ : E →+* E).eqLocusField (RingHom.id E) := fun i ↦
    ⟨c i + σ (c i), by
      rw [RingHom.mem_eqLocusField, RingHom.coe_coe, RingHom.id_apply, map_add,
        hσ (c i), add_comm]⟩
  let w₂ : ι → (σ : E →+* E).eqLocusField (RingHom.id E) := fun i ↦
    ⟨α * c i + σ α * σ (c i), by
      rw [RingHom.mem_eqLocusField, RingHom.coe_coe, RingHom.id_apply, map_add,
        map_mul, map_mul, hσ α, hσ (c i), add_comm]⟩
  have hcw₁ : A *ᵥ (fun i ↦ (w₁ i : E)) = 0 := by
    have h1 : (fun i ↦ (w₁ i : E)) = c + TauCeti.wordMap σ c := rfl
    rw [h1, mulVec_add, hc_mem, hstab c hc_mem, add_zero]
  have hcw₂ : A *ᵥ (fun i ↦ (w₂ i : E)) = 0 := by
    have h2 : (fun i ↦ (w₂ i : E)) = α • c + σ α • TauCeti.wordMap σ c := rfl
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, hc_mem, hstab c hc_mem, smul_zero, smul_zero,
      add_zero]
  by_cases hw₁ : w₁ ≠ 0
  · exact ⟨w₁, hw₁, hcw₁⟩
  · push Not at hw₁
    refine ⟨w₂, fun hw₂ ↦ hc_ne ?_, hcw₂⟩
    ext i
    have h1 : c i + σ (c i) = 0 := by simpa [w₁] using congrArg Subtype.val (congrFun hw₁ i)
    have h2 : α * c i + σ α * σ (c i) = 0 := by
      simpa [w₂] using congrArg Subtype.val (congrFun hw₂ i)
    have hdiff : (σ α - α) * c i = 0 := by linear_combination σ α * h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hσα_ne)

/-- **One-dimensional kernel Galois descent equivalence**: when
`Module.finrank E (LinearMap.ker A.mulVecLin) = 1`, `A *ᵥ x = 0` has a nonzero solution over the
fixed subfield of `σ` if and only if `A *ᵥ c = 0` implies `A *ᵥ (wordMap σ c) = 0`. -/
theorem exists_ne_zero_mulVec_eq_zero_fixedField_iff {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (hne : (σ : E →+* E) ≠ RingHom.id E) {A : Matrix ρ ι E}
    (hdim : Module.finrank E (LinearMap.ker A.mulVecLin) = 1) :
    (∃ b : ι → (σ : E →+* E).eqLocusField (RingHom.id E),
      b ≠ 0 ∧ A *ᵥ (fun i ↦ (b i : E)) = 0) ↔
      (∀ c : ι → E, A *ᵥ c = 0 → A *ᵥ TauCeti.wordMap σ c = 0) := by
  constructor
  · rintro ⟨b, hb_ne, hb_ker⟩
    let bE : ι → E := fun i ↦ (b i : E)
    have hbE_ne : bE ≠ 0 := fun h0 ↦ hb_ne (funext fun i ↦ Subtype.ext (congrFun h0 i))
    have hbE_mem : bE ∈ LinearMap.ker A.mulVecLin := by
      rwa [LinearMap.mem_ker, mulVecLin_apply]
    have hspan_le : Submodule.span E {bE} ≤ LinearMap.ker A.mulVecLin := by
      rwa [Submodule.span_singleton_le_iff_mem]
    have hspan_eq : Submodule.span E {bE} = LinearMap.ker A.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hbE_ne, hdim])
    intro c hc
    have hc_mem : c ∈ Submodule.span E {bE} := by
      rw [hspan_eq, LinearMap.mem_ker, mulVecLin_apply]
      exact hc
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hc_mem
    have hfix : TauCeti.wordMap σ bE = bE := funext fun i ↦ (b i).property
    rw [TauCeti.wordMap_smul, hfix, mulVec_smul, hb_ker, smul_zero]
  · intro hstab
    have hne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      exact zero_ne_one hdim
    exact exists_ne_zero_mulVec_eq_zero_fixedField_of_ker_ne_bot hσ hne hne_bot hstab

/-- **Row-equivalence Galois descent theorem**: when
`Module.finrank E (LinearMap.ker A.mulVecLin) = 1`, `A *ᵥ x = 0` has a nonzero solution over the
fixed subfield of `σ` if and only if `(A.map σ).RowEquivalent A`. -/
theorem exists_ne_zero_mulVec_eq_zero_fixedField_iff_rowEquivalent [Fintype ρ] [DecidableEq ρ]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) (hne : (σ : E →+* E) ≠ RingHom.id E)
    {A : Matrix ρ ι E} (hdim : Module.finrank E (LinearMap.ker A.mulVecLin) = 1) :
    (∃ b : ι → (σ : E →+* E).eqLocusField (RingHom.id E),
      b ≠ 0 ∧ A *ᵥ (fun i ↦ (b i : E)) = 0) ↔
      (A.map σ).RowEquivalent A := by
  rw [exists_ne_zero_mulVec_eq_zero_fixedField_iff hσ hne hdim,
    rowEquivalent_iff_ker_mulVecLin_eq, ker_map_mulVecLin hσ]
  constructor
  · intro hstab
    have hle : TauCeti.codeMap σ (LinearMap.ker A.mulVecLin) ≤ LinearMap.ker A.mulVecLin := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := TauCeti.mem_codeMap.mp hy
      rw [LinearMap.mem_ker, mulVecLin_apply] at hc ⊢
      exact hstab c hc
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [TauCeti.finrank_codeMap])
  · intro heq c hc
    have hy : TauCeti.wordMap σ c ∈ TauCeti.codeMap σ (LinearMap.ker A.mulVecLin) :=
      TauCeti.mem_codeMap.mpr ⟨c, by rwa [LinearMap.mem_ker, mulVecLin_apply], rfl⟩
    rw [heq, LinearMap.mem_ker, mulVecLin_apply] at hy
    exact hy

/-- Rank–nullity criterion: if `A : Matrix ρ ι E` has `Fintype.card ρ + 1 = Fintype.card ι` and full
row rank `A.rank = Fintype.card ρ`, then `Module.finrank E (LinearMap.ker A.mulVecLin) = 1`. -/
theorem finrank_ker_mulVecLin_eq_one_of_rank_eq [Fintype ρ] {A : Matrix ρ ι E}
    (hcard : Fintype.card ρ + 1 = Fintype.card ι) (hrank : A.rank = Fintype.card ρ) :
    Module.finrank E (LinearMap.ker A.mulVecLin) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h
  omega

end KernelDescent

end Matrix
