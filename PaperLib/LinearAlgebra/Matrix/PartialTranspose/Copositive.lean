module

public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Block Amplifications, Copositive and Completely PPT Maps, Choi's Criterion, and Trace Shifts

This module develops the theory of block amplifications (`PaperLib.Matrix.blockAmp` and
`PaperLib.Matrix.blockAmpCopositive`), `k`-positive, completely positive, `k`-copositive, completely
copositive, and completely PPT linear maps between matrix spaces, Choi's positive semidefiniteness
criterion (`PaperLib.Matrix.choiMatrix` and `PaperLib.Matrix.transposedChoiMatrix`), Hermitian
row-diagonal dominance positive semidefiniteness
(`PaperLib.Matrix.posSemidef_of_isHermitian_of_rowDiagDom`), and trace-shift maps
(`PaperLib.Matrix.traceShiftAdd` and `PaperLib.Matrix.traceShiftSub`), all proved under standard
Lean axioms.

## Main definitions

* `PaperLib.Matrix.blockAmp`, `PaperLib.Matrix.blockAmpCopositive`: `m`-fold block amplification
  `(id ⊗ Φ)(A)` and transposed block amplification `(id ⊗ Φ)(A^τ)` for maps
  `Φ : Matrix n n R → Matrix k k S`.
* `PaperLib.Matrix.IsKPositive`, `PaperLib.Matrix.IsCompletelyPos`,
  `PaperLib.Matrix.IsKCopositive`, `PaperLib.Matrix.IsCompletelyCopositive`,
  `PaperLib.Matrix.IsCompletelyPPT`: `m`-positivity, complete positivity (named `IsCompletelyPos`
  on general rectangular maps `Matrix n n R → Matrix k k S` to avoid collision with
  `Matrix.IsCompletelyPositive` on `Module.End ℂ (Matrix n n ℂ)`), `m`-copositivity, complete
  copositivity, and complete PPT predicates.
* `PaperLib.Matrix.choiMatrix`, `PaperLib.Matrix.transposedChoiMatrix`: Choi matrix and transposed
  Choi matrix of a map `Φ : Matrix n n R → Matrix k k S`.
* `PaperLib.Matrix.traceShiftAdd`, `PaperLib.Matrix.traceShiftSub`: trace-shift linear maps
  `X ↦ X + trace X • 1` and `X ↦ trace X • 1 - X`.

## Main results

* `PaperLib.Matrix.isCompletelyPos_iff_choiMatrix_posSemidef`,
  `PaperLib.Matrix.isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef`,
  `PaperLib.Matrix.isCompletelyCopositive_iff_isKCopositive_self`,
  `PaperLib.Matrix.isCompletelyPPT_iff_choiMatrix_isPPT`: Choi's theorem characterizing complete
  positivity, complete copositivity, and complete PPT via positive semidefiniteness of the Choi
  and transposed Choi matrices.
* `PaperLib.Matrix.posSemidef_of_isHermitian_of_rowDiagDom`,
  `PaperLib.Matrix.isCompletelyPPT_traceShiftAdd`,
  `PaperLib.Matrix.isCompletelyCopositive_traceShiftSub`,
  `PaperLib.Matrix.isKPositive_one_traceShiftSub`: Hermitian row-diagonal dominance criterion and
  the result that `X ↦ X + trace X • 1` is completely PPT while `X ↦ trace X • 1 - X` is
  `1`-positive and completely copositive.
* `PaperLib.Matrix.isCompletelyPos_linearMapId`,
  `PaperLib.Matrix.not_isKCopositive_linearMapId_finTwo`,
  `PaperLib.Matrix.isCompletelyCopositive_transposeLinearMap`,
  `PaperLib.Matrix.not_isKPositive_transposeLinearMap_finTwo`,
  `PaperLib.Matrix.not_isKPositive_traceShiftSub_finTwo`: concrete `Fin 2` separation witnesses
  distinguishing positive, completely positive, completely copositive, and completely PPT maps.

## References

* M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra Appl. **10**
  (1975), 285–290. DOI: `10.1016/0024-3795(75)90075-0`.
* M. Horodecki, P. Horodecki, and R. Horodecki, *Separability of mixed states: necessary and
  sufficient conditions*, Phys. Lett. A **223** (1996), 1–8. DOI: `10.1016/s0375-9601(96)00706-2`.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2003.
  DOI: `10.1017/cbo9780511546631`.
* E. Størmer, *Positive Linear Maps of Operator Algebras*, Springer, 2012.
  DOI: `10.1007/978-3-642-34369-8`.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007.
  DOI: `10.1515/9781400827787`.
* Yongtao Li, Weijun Liu, Yang Huang, *A new matrix inequality involving partial traces*,
  arXiv:2002.09649 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Block amplifications (`blockAmp`, `blockAmpCopositive`) -/

section BlockAmp

variable {n k l R S T : Type*}

/-- The `m`-fold block amplification `(id_{M_m} ⊗ Φ)(A)` of a map
`Φ : Matrix n n R → Matrix k k S` applied entrywise to each `n × n` block of
`A : Matrix (m × n) (m × n) R`. -/
def blockAmp (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) : Matrix (m × k) (m × k) S :=
  _root_.Matrix.of fun p q ↦ Φ (fun r s ↦ A (p.1, r) (q.1, s)) p.2 q.2

/-- The transposed `m`-fold block amplification `(id_{M_m} ⊗ Φ)(A^τ)` of a map
`Φ : Matrix n n R → Matrix k k S` applied to the left partial transpose of
`A : Matrix (m × n) (m × n) R`. -/
def blockAmpCopositive (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) : Matrix (m × k) (m × k) S :=
  blockAmp Φ m (partialTransposeLeft A)

/-- Definitional expansion of `PaperLib.Matrix.blockAmp`. -/
theorem blockAmp_def (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) :
    blockAmp Φ m A = _root_.Matrix.of fun p q ↦ Φ (fun r s ↦ A (p.1, r) (q.1, s)) p.2 q.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockAmp`. -/
@[simp, grind =] theorem blockAmp_apply (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) (p q : m × k) :
    blockAmp Φ m A p q = Φ (fun r s ↦ A (p.1, r) (q.1, s)) p.2 q.2 := by rfl

/-- Definitional expansion of `PaperLib.Matrix.blockAmpCopositive`. -/
theorem blockAmpCopositive_def (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive Φ m A = blockAmp Φ m (partialTransposeLeft A) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockAmpCopositive`. -/
@[simp, grind =] theorem blockAmpCopositive_apply (Φ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) (p q : m × k) :
    blockAmpCopositive Φ m A p q = Φ (fun r s ↦ A (q.1, r) (p.1, s)) p.2 q.2 := by
  simp [blockAmpCopositive, blockAmp_apply, partialTransposeLeft_apply]

/-- `PaperLib.Matrix.blockAmpCopositive` equals the left partial transpose of
`PaperLib.Matrix.blockAmp`. -/
theorem blockAmpCopositive_eq_partialTransposeLeft_blockAmp
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive Φ m A = partialTransposeLeft (blockAmp Φ m A) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp [blockAmpCopositive_apply, blockAmp_apply, partialTransposeLeft_apply]

/-- Block amplification of the identity map acts as the identity on bipartite matrices. -/
@[simp, grind =] theorem blockAmp_id (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmp (id : Matrix n n R → Matrix n n R) m A = A := by
  ext ⟨i, r⟩ ⟨j, s⟩; rfl

/-- Block amplification of the zero map is the zero matrix. -/
@[simp, grind =] theorem blockAmp_zero [Zero S] (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmp (0 : Matrix n n R → Matrix k k S) m A = 0 := by rfl

/-- Block amplification is additive in the map `Φ`. -/
@[simp, grind =] theorem blockAmp_add [Add S] (Φ Ψ : Matrix n n R → Matrix k k S) (m : Type*)
    (A : Matrix (m × n) (m × n) R) :
    blockAmp (Φ + Ψ) m A = blockAmp Φ m A + blockAmp Ψ m A := by rfl

/-- Block amplification commutes with scalar multiplication of the map `Φ`. -/
@[simp, grind =] theorem blockAmp_smul {α : Type*} [SMul α S] (c : α)
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmp (c • Φ) m A = c • blockAmp Φ m A := by rfl

/-- Block amplification is functorial with respect to function composition. -/
theorem blockAmp_comp (Ψ : Matrix k k S → Matrix l l T) (Φ : Matrix n n R → Matrix k k S)
    (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmp (Ψ ∘ Φ) m A = blockAmp Ψ m (blockAmp Φ m A) := by rfl

/-- Transposed block amplification of the zero map is the zero matrix. -/
@[simp, grind =] theorem blockAmpCopositive_zero [Zero S] (m : Type*)
    (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive (0 : Matrix n n R → Matrix k k S) m A = 0 := by rfl

/-- Transposed block amplification is additive in the map `Φ`. -/
@[simp, grind =] theorem blockAmpCopositive_add [Add S]
    (Φ Ψ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive (Φ + Ψ) m A =
      blockAmpCopositive Φ m A + blockAmpCopositive Ψ m A := by rfl

/-- Transposed block amplification commutes with scalar multiplication of the map `Φ`. -/
@[simp, grind =] theorem blockAmpCopositive_smul {α : Type*} [SMul α S] (c : α)
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive (c • Φ) m A = c • blockAmpCopositive Φ m A := by rfl

/-- Transposed block amplification factors a composite `Ψ ∘ Φ` as `blockAmp Ψ m` applied to
`blockAmpCopositive Φ m A`. -/
theorem blockAmpCopositive_comp (Ψ : Matrix k k S → Matrix l l T)
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive (Ψ ∘ Φ) m A = blockAmp Ψ m (blockAmpCopositive Φ m A) := by rfl

/-- Transposed block amplification also factors a composite `Ψ ∘ Φ` as
`blockAmpCopositive Ψ m` applied to `blockAmp Φ m A`. -/
theorem blockAmpCopositive_comp_right (Ψ : Matrix k k S → Matrix l l T)
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive (Ψ ∘ Φ) m A = blockAmpCopositive Ψ m (blockAmp Φ m A) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [blockAmpCopositive_apply, blockAmp_apply]
  rfl

/-- Block amplification commutes with reindexing the auxiliary index type `m` along `e : m' ≃ m`. -/
theorem blockAmp_submatrix_equiv (Φ : Matrix n n R → Matrix k k S) {m m' : Type*} (e : m' ≃ m)
    (A : Matrix (m × n) (m × n) R) :
    blockAmp Φ m'
        (A.submatrix (Equiv.prodCongr e (Equiv.refl n)) (Equiv.prodCongr e (Equiv.refl n))) =
      (blockAmp Φ m A).submatrix
        (Equiv.prodCongr e (Equiv.refl k)) (Equiv.prodCongr e (Equiv.refl k)) := by
  ext ⟨i, u⟩ ⟨j, v⟩; rfl

/-- Transposed block amplification commutes with reindexing the auxiliary index type `m` along
`e : m' ≃ m`. -/
theorem blockAmpCopositive_submatrix_equiv (Φ : Matrix n n R → Matrix k k S) {m m' : Type*}
    (e : m' ≃ m) (A : Matrix (m × n) (m × n) R) :
    blockAmpCopositive Φ m'
        (A.submatrix (Equiv.prodCongr e (Equiv.refl n)) (Equiv.prodCongr e (Equiv.refl n))) =
      (blockAmpCopositive Φ m A).submatrix
        (Equiv.prodCongr e (Equiv.refl k)) (Equiv.prodCongr e (Equiv.refl k)) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp [blockAmpCopositive_apply]

end BlockAmp

/-! ### 2. Positivity, copositivity, and complete PPT predicates -/

section PositivityPredicates

section Ring

variable {n k l R S T : Type*}
  [Ring R] [PartialOrder R] [StarRing R]
  [Ring S] [PartialOrder S] [StarRing S]
  [Ring T] [PartialOrder T] [StarRing T]

/-- A map `Φ : Matrix n n R → Matrix k k S` is **`m`-positive** (`PaperLib.Matrix.IsKPositive Φ m`)
if its `m`-fold block amplification `blockAmp Φ m` preserves positive semidefiniteness. -/
def IsKPositive (Φ : Matrix n n R → Matrix k k S) (m : Type*) : Prop :=
  ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmp Φ m A).PosSemidef

/-- A map `Φ : Matrix n n R → Matrix k k S` is **completely positive**
(`PaperLib.Matrix.IsCompletelyPos Φ`) if it is `(Fin d)`-positive for every `d : ℕ`. -/
def IsCompletelyPos (Φ : Matrix n n R → Matrix k k S) : Prop :=
  ∀ d : ℕ, IsKPositive Φ (Fin d)

/-- A map `Φ : Matrix n n R → Matrix k k S` is **`m`-copositive**
(`PaperLib.Matrix.IsKCopositive Φ m`) if its transposed `m`-fold block amplification
`blockAmpCopositive Φ m` preserves positive semidefiniteness. -/
def IsKCopositive (Φ : Matrix n n R → Matrix k k S) (m : Type*) : Prop :=
  ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmpCopositive Φ m A).PosSemidef

/-- A map `Φ : Matrix n n R → Matrix k k S` is **completely copositive**
(`PaperLib.Matrix.IsCompletelyCopositive Φ`) if it is `(Fin d)`-copositive for every `d : ℕ`. -/
def IsCompletelyCopositive (Φ : Matrix n n R → Matrix k k S) : Prop :=
  ∀ d : ℕ, IsKCopositive Φ (Fin d)

/-- A map `Φ : Matrix n n R → Matrix k k S` is **completely PPT**
(`PaperLib.Matrix.IsCompletelyPPT Φ`) if it is both completely positive and completely
copositive. -/
def IsCompletelyPPT (Φ : Matrix n n R → Matrix k k S) : Prop :=
  IsCompletelyPos Φ ∧ IsCompletelyCopositive Φ

/-- Definitional expansion of `PaperLib.Matrix.IsKPositive`. -/
theorem isKPositive_def (Φ : Matrix n n R → Matrix k k S) (m : Type*) :
    IsKPositive Φ m ↔ ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmp Φ m A).PosSemidef :=
  by rfl

/-- Characterization of `PaperLib.Matrix.IsKPositive`. -/
@[grind =] theorem isKPositive_iff {Φ : Matrix n n R → Matrix k k S} {m : Type*} :
    IsKPositive Φ m ↔ ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmp Φ m A).PosSemidef :=
  by rfl

/-- Definitional expansion of `PaperLib.Matrix.IsCompletelyPos`. -/
theorem isCompletelyPos_def (Φ : Matrix n n R → Matrix k k S) :
    IsCompletelyPos Φ ↔ ∀ d : ℕ, IsKPositive Φ (Fin d) := by rfl

/-- Characterization of `PaperLib.Matrix.IsCompletelyPos`. -/
@[grind =] theorem isCompletelyPos_iff {Φ : Matrix n n R → Matrix k k S} :
    IsCompletelyPos Φ ↔ ∀ d : ℕ, IsKPositive Φ (Fin d) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.IsKCopositive`. -/
theorem isKCopositive_def (Φ : Matrix n n R → Matrix k k S) (m : Type*) :
    IsKCopositive Φ m ↔
      ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmpCopositive Φ m A).PosSemidef := by rfl

/-- Characterization of `PaperLib.Matrix.IsKCopositive`. -/
@[grind =] theorem isKCopositive_iff {Φ : Matrix n n R → Matrix k k S} {m : Type*} :
    IsKCopositive Φ m ↔
      ∀ A : Matrix (m × n) (m × n) R, A.PosSemidef → (blockAmpCopositive Φ m A).PosSemidef := by rfl

/-- Definitional expansion of `PaperLib.Matrix.IsCompletelyCopositive`. -/
theorem isCompletelyCopositive_def (Φ : Matrix n n R → Matrix k k S) :
    IsCompletelyCopositive Φ ↔ ∀ d : ℕ, IsKCopositive Φ (Fin d) := by rfl

/-- Characterization of `PaperLib.Matrix.IsCompletelyCopositive`. -/
@[grind =] theorem isCompletelyCopositive_iff {Φ : Matrix n n R → Matrix k k S} :
    IsCompletelyCopositive Φ ↔ ∀ d : ℕ, IsKCopositive Φ (Fin d) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.IsCompletelyPPT`. -/
theorem isCompletelyPPT_def (Φ : Matrix n n R → Matrix k k S) :
    IsCompletelyPPT Φ ↔ IsCompletelyPos Φ ∧ IsCompletelyCopositive Φ := by rfl

/-- Characterization of `PaperLib.Matrix.IsCompletelyPPT`. -/
@[grind =] theorem isCompletelyPPT_iff {Φ : Matrix n n R → Matrix k k S} :
    IsCompletelyPPT Φ ↔ IsCompletelyPos Φ ∧ IsCompletelyCopositive Φ := by rfl

/-- `PaperLib.Matrix.IsKPositive` is invariant under bijections `e : m' ≃ m` of the auxiliary
index set. -/
theorem IsKPositive.of_equiv {Φ : Matrix n n R → Matrix k k S} {m m' : Type*} (e : m' ≃ m)
    (h : IsKPositive Φ m) : IsKPositive Φ m' := by
  intro B hB
  let eₙ : m' × n ≃ m × n := Equiv.prodCongr e (Equiv.refl n)
  let eₖ : m' × k ≃ m × k := Equiv.prodCongr e (Equiv.refl k)
  have hB' : (B.submatrix eₙ.symm eₙ.symm).PosSemidef :=
    (posSemidef_submatrix_equiv eₙ.symm).mpr hB
  have hamp := h (B.submatrix eₙ.symm eₙ.symm) hB'
  have hsub := (posSemidef_submatrix_equiv eₖ).mpr hamp
  have heq : (blockAmp Φ m (B.submatrix eₙ.symm eₙ.symm)).submatrix eₖ eₖ = blockAmp Φ m' B := by
    rw [← blockAmp_submatrix_equiv]
    congr 1
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [eₙ]
  rwa [heq] at hsub

/-- `PaperLib.Matrix.IsKCopositive` is invariant under bijections `e : m' ≃ m` of the auxiliary
index set. -/
theorem IsKCopositive.of_equiv {Φ : Matrix n n R → Matrix k k S} {m m' : Type*} (e : m' ≃ m)
    (h : IsKCopositive Φ m) : IsKCopositive Φ m' := by
  intro B hB
  let eₙ : m' × n ≃ m × n := Equiv.prodCongr e (Equiv.refl n)
  let eₖ : m' × k ≃ m × k := Equiv.prodCongr e (Equiv.refl k)
  have hB' : (B.submatrix eₙ.symm eₙ.symm).PosSemidef :=
    (posSemidef_submatrix_equiv eₙ.symm).mpr hB
  have hamp := h (B.submatrix eₙ.symm eₙ.symm) hB'
  have hsub := (posSemidef_submatrix_equiv eₖ).mpr hamp
  have heq : (blockAmpCopositive Φ m (B.submatrix eₙ.symm eₙ.symm)).submatrix eₖ eₖ =
      blockAmpCopositive Φ m' B := by
    rw [← blockAmpCopositive_submatrix_equiv]
    congr 1
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [eₙ]
  rwa [heq] at hsub

/-- A completely positive map is `m`-positive for every finite index type `m`. -/
theorem IsCompletelyPos.isKPositive {Φ : Matrix n n R → Matrix k k S} (h : IsCompletelyPos Φ)
    (m : Type*) [Finite m] : IsKPositive Φ m := by
  have := Fintype.ofFinite m
  exact (h (Fintype.card m)).of_equiv (Fintype.equivFin m)

/-- A completely copositive map is `m`-copositive for every finite index type `m`. -/
theorem IsCompletelyCopositive.isKCopositive {Φ : Matrix n n R → Matrix k k S}
    (h : IsCompletelyCopositive Φ) (m : Type*) [Finite m] : IsKCopositive Φ m := by
  have := Fintype.ofFinite m
  exact (h (Fintype.card m)).of_equiv (Fintype.equivFin m)

/-- A `(Fin 1)`-positive map preserves positive semidefiniteness (`1`-positivity). -/
theorem IsKPositive.posSemidef_of_finOne {Φ : Matrix n n R → Matrix k k S}
    (h : IsKPositive Φ (Fin 1)) {X : Matrix n n R} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  let A : Matrix (Fin 1 × n) (Fin 1 × n) R := X.submatrix Prod.snd Prod.snd
  have hA : A.PosSemidef := hX.submatrix Prod.snd
  have hsub := (h A hA).submatrix (fun r : k ↦ ((0 : Fin 1), r))
  have heq : (blockAmp Φ (Fin 1) A).submatrix (fun r : k ↦ ((0 : Fin 1), r))
      (fun r : k ↦ ((0 : Fin 1), r)) = Φ X := by
    ext r s; rfl
  rwa [heq] at hsub

/-- A completely positive map preserves positive semidefiniteness. -/
theorem IsCompletelyPos.posSemidef {Φ : Matrix n n R → Matrix k k S} (h : IsCompletelyPos Φ)
    {X : Matrix n n R} (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  (h 1).posSemidef_of_finOne hX

/-- A `(Fin 1)`-copositive map preserves positive semidefiniteness. -/
theorem IsKCopositive.posSemidef_of_finOne {Φ : Matrix n n R → Matrix k k S}
    (h : IsKCopositive Φ (Fin 1)) {X : Matrix n n R} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  let A : Matrix (Fin 1 × n) (Fin 1 × n) R := X.submatrix Prod.snd Prod.snd
  have hA : A.PosSemidef := hX.submatrix Prod.snd
  have hsub := (h A hA).submatrix (fun r : k ↦ ((0 : Fin 1), r))
  have heq : (blockAmpCopositive Φ (Fin 1) A).submatrix (fun r : k ↦ ((0 : Fin 1), r))
      (fun r : k ↦ ((0 : Fin 1), r)) = Φ X := by
    ext r s; simp [blockAmpCopositive_apply, A]
  rwa [heq] at hsub

/-- A completely copositive map preserves positive semidefiniteness. -/
theorem IsCompletelyCopositive.posSemidef {Φ : Matrix n n R → Matrix k k S}
    (h : IsCompletelyCopositive Φ) {X : Matrix n n R} (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  (h 1).posSemidef_of_finOne hX

/-- A completely PPT map preserves positive semidefiniteness. -/
theorem IsCompletelyPPT.posSemidef {Φ : Matrix n n R → Matrix k k S} (h : IsCompletelyPPT Φ)
    {X : Matrix n n R} (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  h.1.posSemidef hX

/-- The zero map is `m`-positive. -/
theorem isKPositive_zero (m : Type*) : IsKPositive (0 : Matrix n n R → Matrix k k S) m :=
  fun _ _ ↦ by simpa only [blockAmp_zero] using _root_.Matrix.PosSemidef.zero

/-- The zero map is completely positive. -/
theorem isCompletelyPos_zero : IsCompletelyPos (0 : Matrix n n R → Matrix k k S) :=
  fun d ↦ isKPositive_zero (Fin d)

/-- The zero map is `m`-copositive. -/
theorem isKCopositive_zero (m : Type*) : IsKCopositive (0 : Matrix n n R → Matrix k k S) m :=
  fun _ _ ↦ by simpa only [blockAmpCopositive_zero] using _root_.Matrix.PosSemidef.zero

/-- The zero map is completely copositive. -/
theorem isCompletelyCopositive_zero : IsCompletelyCopositive (0 : Matrix n n R → Matrix k k S) :=
  fun d ↦ isKCopositive_zero (Fin d)

/-- The zero map is completely PPT. -/
theorem isCompletelyPPT_zero : IsCompletelyPPT (0 : Matrix n n R → Matrix k k S) :=
  ⟨isCompletelyPos_zero, isCompletelyCopositive_zero⟩

/-- The sum of two `m`-positive maps is `m`-positive. -/
theorem IsKPositive.add [AddLeftMono S] {Φ Ψ : Matrix n n R → Matrix k k S} {m : Type*}
    (hΦ : IsKPositive Φ m) (hΨ : IsKPositive Ψ m) : IsKPositive (Φ + Ψ) m :=
  fun A hA ↦ by simpa only [blockAmp_add] using (hΦ A hA).add (hΨ A hA)

/-- The sum of two completely positive maps is completely positive. -/
theorem IsCompletelyPos.add [AddLeftMono S] {Φ Ψ : Matrix n n R → Matrix k k S}
    (hΦ : IsCompletelyPos Φ) (hΨ : IsCompletelyPos Ψ) : IsCompletelyPos (Φ + Ψ) :=
  fun d ↦ (hΦ d).add (hΨ d)

/-- Scaling an `m`-positive map by a nonnegative scalar preserves `m`-positivity. -/
theorem IsKPositive.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α S] [StarModule α S] [PosSMulMono α S]
    {Φ : Matrix n n R → Matrix k k S} {m : Type*} (hΦ : IsKPositive Φ m) {c : α} (hc : 0 ≤ c) :
    IsKPositive (c • Φ) m :=
  fun A hA ↦ by simpa only [blockAmp_smul] using (hΦ A hA).smul hc

/-- Scaling a completely positive map by a nonnegative scalar preserves complete positivity. -/
theorem IsCompletelyPos.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α S] [StarModule α S] [PosSMulMono α S]
    {Φ : Matrix n n R → Matrix k k S} (hΦ : IsCompletelyPos Φ) {c : α} (hc : 0 ≤ c) :
    IsCompletelyPos (c • Φ) :=
  fun d ↦ (hΦ d).smul hc

/-- The composition of two `m`-positive maps is `m`-positive. -/
theorem IsKPositive.comp {Ψ : Matrix k k S → Matrix l l T} {Φ : Matrix n n R → Matrix k k S}
    {m : Type*} (hΨ : IsKPositive Ψ m) (hΦ : IsKPositive Φ m) : IsKPositive (Ψ ∘ Φ) m :=
  fun A hA ↦ by rw [blockAmp_comp]; exact hΨ _ (hΦ A hA)

/-- The composition of two completely positive maps is completely positive. -/
theorem IsCompletelyPos.comp {Ψ : Matrix k k S → Matrix l l T} {Φ : Matrix n n R → Matrix k k S}
    (hΨ : IsCompletelyPos Ψ) (hΦ : IsCompletelyPos Φ) : IsCompletelyPos (Ψ ∘ Φ) :=
  fun d ↦ (hΨ d).comp (hΦ d)

/-- The sum of two `m`-copositive maps is `m`-copositive. -/
theorem IsKCopositive.add [AddLeftMono S] {Φ Ψ : Matrix n n R → Matrix k k S} {m : Type*}
    (hΦ : IsKCopositive Φ m) (hΨ : IsKCopositive Ψ m) : IsKCopositive (Φ + Ψ) m :=
  fun A hA ↦ by simpa only [blockAmpCopositive_add] using (hΦ A hA).add (hΨ A hA)

/-- The sum of two completely copositive maps is completely copositive. -/
theorem IsCompletelyCopositive.add [AddLeftMono S] {Φ Ψ : Matrix n n R → Matrix k k S}
    (hΦ : IsCompletelyCopositive Φ) (hΨ : IsCompletelyCopositive Ψ) :
    IsCompletelyCopositive (Φ + Ψ) :=
  fun d ↦ (hΦ d).add (hΨ d)

/-- Scaling an `m`-copositive map by a nonnegative scalar preserves `m`-copositivity. -/
theorem IsKCopositive.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α S] [StarModule α S] [PosSMulMono α S]
    {Φ : Matrix n n R → Matrix k k S} {m : Type*} (hΦ : IsKCopositive Φ m) {c : α} (hc : 0 ≤ c) :
    IsKCopositive (c • Φ) m :=
  fun A hA ↦ by simpa only [blockAmpCopositive_smul] using (hΦ A hA).smul hc

/-- Scaling a completely copositive map by a nonnegative scalar preserves complete copositivity. -/
theorem IsCompletelyCopositive.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α S] [StarModule α S] [PosSMulMono α S]
    {Φ : Matrix n n R → Matrix k k S} (hΦ : IsCompletelyCopositive Φ) {c : α} (hc : 0 ≤ c) :
    IsCompletelyCopositive (c • Φ) :=
  fun d ↦ (hΦ d).smul hc

/-- Postcomposing an `m`-copositive map with an `m`-positive map yields an `m`-copositive map. -/
theorem IsKPositive.comp_isKCopositive {Ψ : Matrix k k S → Matrix l l T}
    {Φ : Matrix n n R → Matrix k k S} {m : Type*}
    (hΨ : IsKPositive Ψ m) (hΦ : IsKCopositive Φ m) : IsKCopositive (Ψ ∘ Φ) m :=
  fun A hA ↦ by rw [blockAmpCopositive_comp]; exact hΨ _ (hΦ A hA)

/-- Postcomposing an `m`-positive map with an `m`-copositive map yields an `m`-copositive map. -/
theorem IsKCopositive.comp_isKPositive {Ψ : Matrix k k S → Matrix l l T}
    {Φ : Matrix n n R → Matrix k k S} {m : Type*}
    (hΨ : IsKCopositive Ψ m) (hΦ : IsKPositive Φ m) : IsKCopositive (Ψ ∘ Φ) m :=
  fun A hA ↦ by rw [blockAmpCopositive_comp_right]; exact hΨ _ (hΦ A hA)

/-- Postcomposing a completely copositive map with a completely positive map is completely
copositive. -/
theorem IsCompletelyPos.comp_isCompletelyCopositive {Ψ : Matrix k k S → Matrix l l T}
    {Φ : Matrix n n R → Matrix k k S} (hΨ : IsCompletelyPos Ψ) (hΦ : IsCompletelyCopositive Φ) :
    IsCompletelyCopositive (Ψ ∘ Φ) :=
  fun d ↦ (hΨ d).comp_isKCopositive (hΦ d)

/-- Postcomposing a completely positive map with a completely copositive map is completely
copositive. -/
theorem IsCompletelyCopositive.comp_isCompletelyPos {Ψ : Matrix k k S → Matrix l l T}
    {Φ : Matrix n n R → Matrix k k S} (hΨ : IsCompletelyCopositive Ψ) (hΦ : IsCompletelyPos Φ) :
    IsCompletelyCopositive (Ψ ∘ Φ) :=
  fun d ↦ (hΨ d).comp_isKPositive (hΦ d)

/-- The sum of two completely PPT maps is completely PPT. -/
theorem IsCompletelyPPT.add [AddLeftMono S] {Φ Ψ : Matrix n n R → Matrix k k S}
    (hΦ : IsCompletelyPPT Φ) (hΨ : IsCompletelyPPT Ψ) : IsCompletelyPPT (Φ + Ψ) :=
  ⟨hΦ.1.add hΨ.1, hΦ.2.add hΨ.2⟩

/-- Scaling a completely PPT map by a nonnegative scalar preserves complete PPT. -/
theorem IsCompletelyPPT.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α S] [StarModule α S] [PosSMulMono α S]
    {Φ : Matrix n n R → Matrix k k S} (hΦ : IsCompletelyPPT Φ) {c : α} (hc : 0 ≤ c) :
    IsCompletelyPPT (c • Φ) :=
  ⟨hΦ.1.smul hc, hΦ.2.smul hc⟩

/-- The composition of two completely PPT maps is completely PPT. -/
theorem IsCompletelyPPT.comp {Ψ : Matrix k k S → Matrix l l T} {Φ : Matrix n n R → Matrix k k S}
    (hΨ : IsCompletelyPPT Ψ) (hΦ : IsCompletelyPPT Φ) : IsCompletelyPPT (Ψ ∘ Φ) :=
  ⟨hΨ.1.comp hΦ.1, hΨ.1.comp_isCompletelyCopositive hΦ.2⟩

end Ring

section TransposeBridge

/-- Over a commutative partially ordered `*`-ring domain `R`, a map `Φ` is `m`-copositive if and
only if precomposing `Φ` with matrix transposition (`X ↦ Φ Xᵀ`) is `m`-positive. -/
theorem isKCopositive_iff_isKPositive_precomp_transpose {n k R S : Type*}
    [CommRing R] [PartialOrder R] [StarRing R]
    [Ring S] [PartialOrder S] [StarRing S]
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) :
    IsKCopositive Φ m ↔ IsKPositive (fun X : Matrix n n R ↦ Φ Xᵀ) m := by
  have hpre : ∀ A : Matrix (m × n) (m × n) R,
      blockAmp (fun X : Matrix n n R ↦ Φ Xᵀ) m A = blockAmp Φ m (partialTransposeRight A) := by
    intro A; ext ⟨i, u⟩ ⟨j, v⟩
    simp only [blockAmp_apply, partialTransposeRight_apply]
    rfl
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · rw [hpre, ← partialTransposeLeft_transpose]
    exact h Aᵀ (posSemidef_transpose_iff.mpr hA)
  · have hA' := h Aᵀ (posSemidef_transpose_iff.mpr hA)
    rw [hpre, partialTransposeRight_transpose] at hA'
    exact hA'

/-- Over a commutative partially ordered `*`-ring domain `R`, `Φ` is completely copositive if and
only if `X ↦ Φ Xᵀ` is completely positive. -/
theorem isCompletelyCopositive_iff_isCompletelyPos_precomp_transpose {n k R S : Type*}
    [CommRing R] [PartialOrder R] [StarRing R]
    [Ring S] [PartialOrder S] [StarRing S]
    (Φ : Matrix n n R → Matrix k k S) :
    IsCompletelyCopositive Φ ↔ IsCompletelyPos (fun X : Matrix n n R ↦ Φ Xᵀ) :=
  forall_congr' fun d ↦ isKCopositive_iff_isKPositive_precomp_transpose Φ (Fin d)

/-- Over a commutative partially ordered `*`-ring codomain `S`, a map `Φ` is `m`-copositive if and
only if postcomposing `Φ` with matrix transposition (`X ↦ (Φ X)ᵀ`) is `m`-positive. -/
theorem isKCopositive_iff_isKPositive_postcomp_transpose {n k R S : Type*}
    [Ring R] [PartialOrder R] [StarRing R]
    [CommRing S] [PartialOrder S] [StarRing S]
    (Φ : Matrix n n R → Matrix k k S) (m : Type*) :
    IsKCopositive Φ m ↔ IsKPositive (fun X : Matrix n n R ↦ (Φ X)ᵀ) m := by
  have hpost : ∀ A : Matrix (m × n) (m × n) R,
      blockAmp (fun X : Matrix n n R ↦ (Φ X)ᵀ) m A = partialTransposeRight (blockAmp Φ m A) := by
    intro A; ext ⟨i, u⟩ ⟨j, v⟩; simp [blockAmp_apply, partialTransposeRight_apply]
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · rw [hpost, posSemidef_partialTransposeRight_iff,
      ← blockAmpCopositive_eq_partialTransposeLeft_blockAmp]
    exact h A hA
  · rw [blockAmpCopositive_eq_partialTransposeLeft_blockAmp, ← posSemidef_partialTransposeRight_iff,
      ← hpost]
    exact h A hA

/-- Over a commutative partially ordered `*`-ring codomain `S`, `Φ` is completely copositive if and
only if `X ↦ (Φ X)ᵀ` is completely positive. -/
theorem isCompletelyCopositive_iff_isCompletelyPos_postcomp_transpose {n k R S : Type*}
    [Ring R] [PartialOrder R] [StarRing R]
    [CommRing S] [PartialOrder S] [StarRing S]
    (Φ : Matrix n n R → Matrix k k S) :
    IsCompletelyCopositive Φ ↔ IsCompletelyPos (fun X : Matrix n n R ↦ (Φ X)ᵀ) :=
  forall_congr' fun d ↦ isKCopositive_iff_isKPositive_postcomp_transpose Φ (Fin d)

end TransposeBridge

end PositivityPredicates

/-! ### 3. Choi and transposed Choi matrices and Choi's criterion -/

section ChoiCriterion

section Defs

variable {n k R S : Type*} [MulZeroOneClass R] [DecidableEq n]

/-- The **Choi matrix** `J(Φ) = (id_{M_n} ⊗ Φ)(Ω_n) ∈ M_{n × k}(S)` of a map
`Φ : Matrix n n R → Matrix k k S`, obtained by applying `blockAmp Φ n` to the unnormalized
maximally entangled matrix `vecMulVec v v` (`v (i, j) = if i = j then 1 else 0`). -/
def choiMatrix (Φ : Matrix n n R → Matrix k k S) : Matrix (n × k) (n × k) S :=
  blockAmp Φ n
    (vecMulVec (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)
      (fun p : n × n ↦ if p.1 = p.2 then 1 else 0))

/-- The **transposed Choi matrix** `J(Φ)^τ = (id_{M_n} ⊗ Φ)(Ω_n^τ) ∈ M_{n × k}(S)` of a map
`Φ : Matrix n n R → Matrix k k S`. -/
def transposedChoiMatrix (Φ : Matrix n n R → Matrix k k S) : Matrix (n × k) (n × k) S :=
  blockAmpCopositive Φ n
    (vecMulVec (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)
      (fun p : n × n ↦ if p.1 = p.2 then 1 else 0))

/-- Definitional expansion of `PaperLib.Matrix.choiMatrix`. -/
theorem choiMatrix_def (Φ : Matrix n n R → Matrix k k S) :
    choiMatrix Φ = blockAmp Φ n
      (vecMulVec (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)
        (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)) := by rfl

/-- Definitional expansion of `PaperLib.Matrix.transposedChoiMatrix`. -/
theorem transposedChoiMatrix_def (Φ : Matrix n n R → Matrix k k S) :
    transposedChoiMatrix Φ = blockAmpCopositive Φ n
      (vecMulVec (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)
        (fun p : n × n ↦ if p.1 = p.2 then 1 else 0)) := by rfl

/-- The transposed Choi matrix equals the left partial transpose of the Choi matrix. -/
theorem transposedChoiMatrix_eq_partialTransposeLeft_choiMatrix
    (Φ : Matrix n n R → Matrix k k S) :
    transposedChoiMatrix Φ = partialTransposeLeft (choiMatrix Φ) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp [transposedChoiMatrix_def, choiMatrix_def, blockAmpCopositive_apply, blockAmp_apply,
    partialTransposeLeft_apply]

/-- Entrywise evaluation of `PaperLib.Matrix.choiMatrix` in terms of matrix units `Matrix.single`.
-/
@[simp, grind =] theorem choiMatrix_apply (Φ : Matrix n n R → Matrix k k S) (p q : n × k) :
    choiMatrix Φ p q = Φ (single p.1 q.1 1) p.2 q.2 := by
  simp only [choiMatrix, blockAmp_apply]
  congr 1
  ext r s
  simp only [vecMulVec_apply, single]
  by_cases hpr : p.1 = r <;> by_cases hqs : q.1 = s <;> simp [hpr, hqs]

/-- Entrywise evaluation of `PaperLib.Matrix.transposedChoiMatrix` in terms of matrix units
`Matrix.single`. -/
@[simp, grind =] theorem transposedChoiMatrix_apply
    (Φ : Matrix n n R → Matrix k k S) (p q : n × k) :
    transposedChoiMatrix Φ p q = Φ (single q.1 p.1 1) p.2 q.2 := by
  simp only [transposedChoiMatrix, blockAmpCopositive_apply]
  congr 1
  ext r s
  simp only [vecMulVec_apply, single]
  by_cases hqr : q.1 = r <;> by_cases hps : p.1 = s <;> simp [hqr, hps]

end Defs

section RCLike

variable {𝕜 n k : Type*} [RCLike 𝕜] [Finite n] [DecidableEq n] [Finite k]

omit [Finite n] in
private lemma posSemidef_maxEntangled :
    (vecMulVec (fun p : n × n ↦ if p.1 = p.2 then (1 : 𝕜) else 0)
      (fun p : n × n ↦ if p.1 = p.2 then (1 : 𝕜) else 0)).PosSemidef := by
  let v : n × n → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  have hv : star v = v := by ext p; simp [v, apply_ite star]
  have heq : vecMulVec (fun p : n × n ↦ if p.1 = p.2 then (1 : 𝕜) else 0)
      (fun p : n × n ↦ if p.1 = p.2 then (1 : 𝕜) else 0) = vecMulVec v (star v) := by
    rw [hv]
  rw [heq]
  exact posSemidef_vecMulVec_self_star v

private lemma posSemidef_blockAmp_rankOne_of_choi {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜}
    (hC : (choiMatrix Φ).PosSemidef) (d : ℕ) (w : Fin d × n → 𝕜) :
    (blockAmp Φ (Fin d) (vecMulVec w (star w))).PosSemidef := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite k
  classical
  let W : Matrix (Fin d × k) (n × k) 𝕜 :=
    _root_.Matrix.of fun p q ↦ if p.2 = q.2 then w (p.1, q.1) else 0
  have heq : blockAmp Φ (Fin d) (vecMulVec w (star w)) = W * choiMatrix Φ * Wᴴ := by
    ext ⟨a, u⟩ ⟨b, v⟩
    have hblock : (fun r s : n ↦ (vecMulVec w (star w)) (a, r) (b, s)) =
        ∑ i : n, ∑ j : n, (w (a, i) * star (w (b, j))) • single i j (1 : 𝕜) := by
      ext r s
      simp only [vecMulVec_apply, Pi.star_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply,
        smul_eq_mul, single, _root_.Matrix.of_apply]
      rw [Finset.sum_eq_single (f := fun i : n ↦
          ∑ j : n, (w (a, i) * star (w (b, j))) * if i = r ∧ j = s then 1 else 0) r]
      · rw [Finset.sum_eq_single (f := fun j : n ↦
            (w (a, r) * star (w (b, j))) * if r = r ∧ j = s then 1 else 0) s]
        · simp
        · intro j _ hjs; simp [hjs]
        · intro h; exact False.elim (h (Finset.mem_univ s))
      · intro i _ hir; simp [hir]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    have hmul : (W * choiMatrix Φ * Wᴴ) (a, u) (b, v) =
        ∑ i : n, ∑ j : n, w (a, i) * star (w (b, j)) * choiMatrix Φ (i, u) (j, v) := by
      simp only [_root_.Matrix.mul_apply, conjTranspose_apply, W, _root_.Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single v _ (fun h ↦ False.elim (h (Finset.mem_univ v)))]
      · simp only [↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single u _ (fun h ↦ False.elim (h (Finset.mem_univ u)))]
        · simp only [↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · intro u' _ hu'; simp [Ne.symm hu']
      · intro v' _ hv'; simp [Ne.symm hv']
    rw [hmul, blockAmp_apply, hblock, map_sum, _root_.Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, _root_.Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul, choiMatrix_apply]
  rw [heq]
  exact hC.mul_mul_conjTranspose_same W

/-- **Choi's theorem for completely positive maps**: a `𝕜`-linear map
`Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜` is completely positive if and only if its Choi matrix
`choiMatrix Φ` is positive semidefinite. -/
theorem isCompletelyPos_iff_choiMatrix_posSemidef (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜) :
    IsCompletelyPos Φ ↔ (choiMatrix Φ).PosSemidef := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite k
  refine ⟨fun h ↦ h.isKPositive n _ posSemidef_maxEntangled, fun hC d A hA ↦ ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d × n) (Fin d × n) 𝕜, A = star B * B := by
    classical
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let D : Matrix (Fin d × n) (Fin d × n) 𝕜 := Bᴴ
  have hAD : A = ∑ α : Fin d × n, vecMulVec (fun p ↦ D p α) (star fun p ↦ D p α) := by
    rw [hB, star_eq_conjTranspose]
    ext p q
    simp [D, _root_.Matrix.mul_apply, _root_.Matrix.sum_apply, vecMulVec_apply]
  have hamp : blockAmp Φ (Fin d) A =
      ∑ α : Fin d × n, blockAmp Φ (Fin d) (vecMulVec (fun p ↦ D p α) (star fun p ↦ D p α)) := by
    rw [hAD]
    ext ⟨a, u⟩ ⟨b, v⟩
    let E : Fin d × n → Matrix n n 𝕜 := fun α ↦
      _root_.Matrix.of fun r s ↦ (vecMulVec (fun p ↦ D p α) (star fun p ↦ D p α)) (a, r) (b, s)
    have hsub : (fun r s : n ↦
        (∑ α : Fin d × n, vecMulVec (fun p ↦ D p α) (star fun p ↦ D p α)) (a, r) (b, s)) =
        ∑ α : Fin d × n, E α := by
      ext r s; simp [E, _root_.Matrix.sum_apply]
    rw [blockAmp_apply, _root_.Matrix.sum_apply]
    dsimp only
    rw [hsub, map_sum, _root_.Matrix.sum_apply]
    rfl
  rw [hamp]
  exact posSemidef_sum _ fun α _ ↦ posSemidef_blockAmp_rankOne_of_choi hC d (fun p ↦ D p α)

/-- **Choi's theorem for completely copositive maps**: a `𝕜`-linear map
`Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜` is completely copositive if and only if its transposed Choi
matrix `transposedChoiMatrix Φ` is positive semidefinite. -/
theorem isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜) :
    IsCompletelyCopositive Φ ↔ (transposedChoiMatrix Φ).PosSemidef := by
  let TΦ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜 :=
    (_root_.Matrix.transposeLinearEquiv k k 𝕜 𝕜).toLinearMap ∘ₗ Φ
  have hchoi : choiMatrix TΦ = partialTransposeRight (choiMatrix Φ) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp [TΦ, choiMatrix_apply, partialTransposeRight_apply]
  rw [isCompletelyCopositive_iff_isCompletelyPos_postcomp_transpose]
  change IsCompletelyPos TΦ ↔ (transposedChoiMatrix Φ).PosSemidef
  rw [isCompletelyPos_iff_choiMatrix_posSemidef, hchoi, posSemidef_partialTransposeRight_iff,
    ← transposedChoiMatrix_eq_partialTransposeLeft_choiMatrix]

/-- A `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜` is completely PPT if and only if its
Choi matrix `choiMatrix Φ` has positive partial transpose (`PaperLib.Matrix.IsPPT`). -/
theorem isCompletelyPPT_iff_choiMatrix_isPPT (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜) :
    IsCompletelyPPT Φ ↔ IsPPT (choiMatrix Φ) := by
  rw [isCompletelyPPT_iff, isCompletelyPos_iff_choiMatrix_posSemidef,
    isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef,
    transposedChoiMatrix_eq_partialTransposeLeft_choiMatrix, isPPT_iff]

end RCLike

/-- A `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜` is completely copositive if and only if
it is `n`-copositive. -/
theorem isCompletelyCopositive_iff_isKCopositive_self {𝕜 n k : Type*} [RCLike 𝕜]
    [Finite n] [Finite k] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix k k 𝕜) :
    IsCompletelyCopositive Φ ↔ IsKCopositive Φ n := by
  classical
  refine ⟨fun h ↦ h.isKCopositive n, fun h ↦ ?_⟩
  rw [isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef]
  exact h _ posSemidef_maxEntangled

end ChoiCriterion

/-! ### 4. Hermitian row-diagonal dominance and Lin's trace-shift theorem -/

section TraceShift

/-- **Hermitian row-diagonal dominance criterion**: a Hermitian matrix `M : Matrix N N 𝕜` over
`ℝ` or `ℂ` whose diagonal entries satisfy `∑ q ≠ p, ‖M p q‖ ≤ RCLike.re (M p p)` (with
nonnegative diagonal real parts) is positive semidefinite. -/
theorem posSemidef_of_isHermitian_of_rowDiagDom {𝕜 N : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]
    {M : Matrix N N 𝕜} (hM : M.IsHermitian)
    (hdiag : ∀ p : N, 0 ≤ RCLike.re (M p p))
    (hdom : ∀ p : N, ∑ q ∈ Finset.univ.erase p, ‖M p q‖ ≤ RCLike.re (M p p)) :
    M.PosSemidef := by
  refine hM.posSemidef_of_isRowDiagDominant hdiag fun p ↦ ?_
  rw [offDiagRowSum_def]
  refine (hdom p).trans ?_
  calc
    RCLike.re (M p p) ≤ |RCLike.re (M p p)| := le_abs_self _
    _ = ‖RCLike.re (M p p)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖M p p‖ := RCLike.norm_re_le_norm (M p p)

/-- The additive trace-shift linear map `X ↦ X + X.trace • 1` on `Matrix n n 𝕜`. -/
def traceShiftAdd (𝕜 n : Type*) [Semiring 𝕜] [Fintype n] [DecidableEq n] :
    Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := X + X.trace • 1
  map_add' X Y := by simp [trace_add, add_smul]; abel
  map_smul' c X := by simp [trace_smul, smul_add, mul_smul]

/-- The subtractive trace-shift linear map `X ↦ X.trace • 1 - X` on `Matrix n n 𝕜`. -/
def traceShiftSub (𝕜 n : Type*) [Ring 𝕜] [Fintype n] [DecidableEq n] :
    Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := X.trace • 1 - X
  map_add' X Y := by simp [trace_add, add_smul]; abel
  map_smul' c X := by simp [trace_smul, smul_sub, mul_smul]

/-- Definitional expansion of `PaperLib.Matrix.traceShiftAdd`. -/
theorem traceShiftAdd_def (𝕜 n : Type*) [Semiring 𝕜] [Fintype n] [DecidableEq n] :
    ⇑(traceShiftAdd 𝕜 n) = fun X : Matrix n n 𝕜 ↦ X + X.trace • 1 := by rfl

/-- Evaluation of `PaperLib.Matrix.traceShiftAdd` on a matrix `X`. -/
@[simp, grind =] theorem traceShiftAdd_apply {𝕜 n : Type*} [Semiring 𝕜] [Fintype n] [DecidableEq n]
    (X : Matrix n n 𝕜) :
    traceShiftAdd 𝕜 n X = X + X.trace • 1 := by rfl

/-- Definitional expansion of `PaperLib.Matrix.traceShiftSub`. -/
theorem traceShiftSub_def (𝕜 n : Type*) [Ring 𝕜] [Fintype n] [DecidableEq n] :
    ⇑(traceShiftSub 𝕜 n) = fun X : Matrix n n 𝕜 ↦ X.trace • 1 - X := by rfl

/-- Evaluation of `PaperLib.Matrix.traceShiftSub` on a matrix `X`. -/
@[simp, grind =] theorem traceShiftSub_apply {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    (X : Matrix n n 𝕜) :
    traceShiftSub 𝕜 n X = X.trace • 1 - X := by rfl

/-- Block amplification identity for `PaperLib.Matrix.traceShiftAdd`:
`blockAmp (traceShiftAdd 𝕜 n) m A = A + A.partialTraceRight ⊗ₖ 1`. -/
theorem blockAmp_traceShiftAdd {𝕜 m n : Type*} [Semiring 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix (m × n) (m × n) 𝕜) :
    blockAmp (traceShiftAdd 𝕜 n) m A = A + A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [blockAmp_apply]
  change (fun r s ↦ A (i, r) (j, s)) u v +
      (_root_.Matrix.of fun r s ↦ A (i, r) (j, s)).trace • (1 : Matrix n n 𝕜) u v = _
  simp [trace, partialTraceRight_apply]

/-- Block amplification identity for `PaperLib.Matrix.traceShiftSub`:
`blockAmp (traceShiftSub 𝕜 n) m A = A.partialTraceRight ⊗ₖ 1 - A`. -/
theorem blockAmp_traceShiftSub {𝕜 m n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix (m × n) (m × n) 𝕜) :
    blockAmp (traceShiftSub 𝕜 n) m A = A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) - A := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [blockAmp_apply]
  change (_root_.Matrix.of fun r s ↦ A (i, r) (j, s)).trace • (1 : Matrix n n 𝕜) u v -
      (fun r s ↦ A (i, r) (j, s)) u v = _
  simp [trace, partialTraceRight_apply]

/-- Transposed block amplification identity for `PaperLib.Matrix.traceShiftAdd`:
`blockAmpCopositive (traceShiftAdd 𝕜 n) m A =
(partialTransposeLeft A).partialTraceRight ⊗ₖ 1 + partialTransposeLeft A`. -/
theorem blockAmpCopositive_traceShiftAdd {𝕜 m n : Type*} [Semiring 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix (m × n) (m × n) 𝕜) :
    blockAmpCopositive (traceShiftAdd 𝕜 n) m A =
      (partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
        partialTransposeLeft A := by
  rw [blockAmpCopositive_def, blockAmp_traceShiftAdd, add_comm]

/-- Transposed block amplification identity for `PaperLib.Matrix.traceShiftSub`:
`blockAmpCopositive (traceShiftSub 𝕜 n) m A =
(partialTransposeLeft A).partialTraceRight ⊗ₖ 1 - partialTransposeLeft A`. -/
theorem blockAmpCopositive_traceShiftSub {𝕜 m n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix (m × n) (m × n) 𝕜) :
    blockAmpCopositive (traceShiftSub 𝕜 n) m A =
      (partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) -
        partialTransposeLeft A := by
  rw [blockAmpCopositive_def, blockAmp_traceShiftSub]

section RCLike

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma trace_single_one_eq_ite (a b : n) :
    (single a b (1 : 𝕜)).trace = if a = b then (1 : 𝕜) else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp [trace, single, h, Ne.symm h]

private lemma transposedChoiMatrix_traceShiftAdd_apply (p q : n × n) :
    transposedChoiMatrix (traceShiftAdd 𝕜 n) p q =
      (if q.1 = p.2 ∧ p.1 = q.2 then (1 : 𝕜) else 0) +
        if q.1 = p.1 ∧ p.2 = q.2 then 1 else 0 := by
  simp only [transposedChoiMatrix_apply, traceShiftAdd_apply, _root_.Matrix.add_apply,
    _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    trace_single_one_eq_ite]
  have hsingle : single q.1 p.1 (1 : 𝕜) p.2 q.2 =
      if q.1 = p.2 ∧ p.1 = q.2 then (1 : 𝕜) else 0 := by
    by_cases h1 : q.1 = p.2 <;> by_cases h2 : p.1 = q.2 <;> simp [single, h1, h2]
  rw [hsingle]
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

private lemma transposedChoiMatrix_traceShiftSub_apply (p q : n × n) :
    transposedChoiMatrix (traceShiftSub 𝕜 n) p q =
      (if q.1 = p.1 ∧ p.2 = q.2 then (1 : 𝕜) else 0) -
        if q.1 = p.2 ∧ p.1 = q.2 then 1 else 0 := by
  simp only [transposedChoiMatrix_apply, traceShiftSub_apply, _root_.Matrix.sub_apply,
    _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    trace_single_one_eq_ite]
  have hsingle : single q.1 p.1 (1 : 𝕜) p.2 q.2 =
      if q.1 = p.2 ∧ p.1 = q.2 then (1 : 𝕜) else 0 := by
    by_cases h1 : q.1 = p.2 <;> by_cases h2 : p.1 = q.2 <;> simp [single, h1, h2]
  rw [hsingle]
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- The transposed Choi matrix of `PaperLib.Matrix.traceShiftAdd 𝕜 n` is Hermitian and row
diagonally dominant, hence positive semidefinite. -/
theorem posSemidef_transposedChoiMatrix_traceShiftAdd :
    (transposedChoiMatrix (traceShiftAdd 𝕜 n)).PosSemidef := by
  refine posSemidef_of_isHermitian_of_rowDiagDom ?_ (fun p ↦ ?_) (fun p ↦ ?_)
  · ext p q
    simp only [conjTranspose_apply, transposedChoiMatrix_traceShiftAdd_apply, star_add,
      apply_ite star, star_one, star_zero]
    by_cases h1 : p.1 = q.2 <;> by_cases h2 : q.1 = p.2 <;>
      by_cases h3 : p.1 = q.1 <;> by_cases h4 : p.2 = q.2 <;> simp_all [eq_comm]
  · rw [transposedChoiMatrix_traceShiftAdd_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  · have hsum : ∑ q ∈ Finset.univ.erase p, ‖transposedChoiMatrix (traceShiftAdd 𝕜 n) p q‖ =
        if p.1 = p.2 then 0 else 1 := by
      have hterm : ∀ q ∈ Finset.univ.erase p,
          ‖transposedChoiMatrix (traceShiftAdd 𝕜 n) p q‖ = if q = p.swap then 1 else 0 := by
        intro q hq
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hnot : ¬ (q.1 = p.1 ∧ p.2 = q.2) := by
          rintro ⟨h1, h2⟩
          exact hqp (Prod.ext h1 h2.symm)
        rw [transposedChoiMatrix_traceShiftAdd_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), add_zero]
        by_cases hswap : q = p.swap
        · subst hswap; simp
        · have hnot2 : ¬ (q.1 = p.2 ∧ p.1 = q.2) := by
            rintro ⟨h1, h2⟩
            exact hswap (Prod.ext h1 h2.symm)
          simp [hswap, hnot2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hp : p.1 = p.2
      · have hnotmem : p.swap ∉ Finset.univ.erase p := by simp [Prod.ext_iff, hp]
        simp [hp, hnotmem]
      · have hmem : p.swap ∈ Finset.univ.erase p := by simp [Prod.ext_iff, hp]
        simp [hp, hmem]
    rw [hsum, transposedChoiMatrix_traceShiftAdd_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]

/-- The transposed Choi matrix of `PaperLib.Matrix.traceShiftSub 𝕜 n` is Hermitian and row
diagonally dominant, hence positive semidefinite. -/
theorem posSemidef_transposedChoiMatrix_traceShiftSub :
    (transposedChoiMatrix (traceShiftSub 𝕜 n)).PosSemidef := by
  refine posSemidef_of_isHermitian_of_rowDiagDom ?_ (fun p ↦ ?_) (fun p ↦ ?_)
  · ext p q
    simp only [conjTranspose_apply, transposedChoiMatrix_traceShiftSub_apply, star_sub,
      apply_ite star, star_one, star_zero]
    by_cases h1 : p.1 = q.2 <;> by_cases h2 : q.1 = p.2 <;>
      by_cases h3 : p.1 = q.1 <;> by_cases h4 : p.2 = q.2 <;> simp_all [eq_comm]
  · rw [transposedChoiMatrix_traceShiftSub_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  · have hsum : ∑ q ∈ Finset.univ.erase p, ‖transposedChoiMatrix (traceShiftSub 𝕜 n) p q‖ =
        if p.1 = p.2 then 0 else 1 := by
      have hterm : ∀ q ∈ Finset.univ.erase p,
          ‖transposedChoiMatrix (traceShiftSub 𝕜 n) p q‖ = if q = p.swap then 1 else 0 := by
        intro q hq
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hnot : ¬ (q.1 = p.1 ∧ p.2 = q.2) := by
          rintro ⟨h1, h2⟩
          exact hqp (Prod.ext h1 h2.symm)
        rw [transposedChoiMatrix_traceShiftSub_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), zero_sub, norm_neg]
        by_cases hswap : q = p.swap
        · subst hswap; simp
        · have hnot2 : ¬ (q.1 = p.2 ∧ p.1 = q.2) := by
            rintro ⟨h1, h2⟩
            exact hswap (Prod.ext h1 h2.symm)
          simp [hswap, hnot2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hp : p.1 = p.2
      · have hnotmem : p.swap ∉ Finset.univ.erase p := by simp [Prod.ext_iff, hp]
        simp [hp, hnotmem]
      · have hmem : p.swap ∈ Finset.univ.erase p := by simp [Prod.ext_iff, hp]
        simp [hp, hmem]
    rw [hsum, transposedChoiMatrix_traceShiftSub_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]

/-- **Lin's trace-shift theorem (additive branch)**: over `ℝ` or `ℂ`, the linear map
`X ↦ X + X.trace • 1` is completely PPT. -/
theorem isCompletelyPPT_traceShiftAdd : IsCompletelyPPT (traceShiftAdd 𝕜 n) := by
  refine ⟨fun d A hA ↦ ?_, ?_⟩
  · rw [blockAmp_traceShiftAdd]
    exact hA.add (hA.partialTraceRight.kronecker (_root_.Matrix.PosSemidef.one (n := n) (R := 𝕜)))
  · rw [isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef]
    exact posSemidef_transposedChoiMatrix_traceShiftAdd

/-- **Lin's trace-shift theorem (subtractive branch)**: over `ℝ` or `ℂ`, the linear map
`X ↦ X.trace • 1 - X` is completely copositive. -/
theorem isCompletelyCopositive_traceShiftSub : IsCompletelyCopositive (traceShiftSub 𝕜 n) :=
  (isCompletelyCopositive_iff_transposedChoiMatrix_posSemidef _).mpr
    posSemidef_transposedChoiMatrix_traceShiftSub

/-- Over `ℝ` or `ℂ`, the subtractive trace-shift map `X ↦ X.trace • 1 - X` is `(Fin 1)`-positive
(`1`-positive). -/
theorem isKPositive_one_traceShiftSub : IsKPositive (traceShiftSub 𝕜 n) (Fin 1) := by
  intro A hA
  rw [blockAmp_traceShiftSub]
  have heq : A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) =
      A.trace • (1 : Matrix (Fin 1 × n) (Fin 1 × n) 𝕜) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases i
    fin_cases j
    simp [partialTraceRight_apply, trace, Fintype.sum_prod_type, _root_.Matrix.one_apply]
  rw [heq]
  exact PosSemidef.trace_smul_one_sub hA

end RCLike

end TraceShift

/-! ### 5. Concrete `Fin 2` separation witnesses -/

section Witnesses

/-- The identity linear map on `Matrix n n R` is completely positive over any partially ordered
`*`-ring `R`. -/
theorem isCompletelyPos_linearMapId {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] :
    IsCompletelyPos (LinearMap.id : Matrix n n R →ₗ[R] Matrix n n R) :=
  fun d A hA ↦ by simpa only [LinearMap.id_coe, blockAmp_id] using hA

/-- Over `ℝ` or `ℂ`, the identity map on `Matrix (Fin 2) (Fin 2) 𝕜` is **not**
`(Fin 2)`-copositive, witnessed by `PaperLib.Matrix.maxEntangledFinTwo 𝕜`. -/
theorem not_isKCopositive_linearMapId_finTwo {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsKCopositive (LinearMap.id : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜)
      (Fin 2) := by
  intro h
  have hamp := h (maxEntangledFinTwo 𝕜) posSemidef_maxEntangledFinTwo
  rw [blockAmpCopositive_eq_partialTransposeLeft_blockAmp, LinearMap.id_coe, blockAmp_id] at hamp
  exact not_posSemidef_partialTransposeLeft_maxEntangledFinTwo hamp

/-- Over any commutative partially ordered `*`-ring `R`, the matrix transposition linear map
is completely copositive. -/
theorem isCompletelyCopositive_transposeLinearMap {n R : Type*}
    [CommRing R] [PartialOrder R] [StarRing R] :
    IsCompletelyCopositive (_root_.Matrix.transposeLinearEquiv n n R R).toLinearMap := by
  rw [isCompletelyCopositive_iff_isCompletelyPos_postcomp_transpose]
  have hfun : (fun X : Matrix n n R ↦
      ((_root_.Matrix.transposeLinearEquiv n n R R).toLinearMap X)ᵀ) =
      (LinearMap.id : Matrix n n R →ₗ[R] Matrix n n R) := by
    ext X i j; rfl
  rw [hfun]
  exact isCompletelyPos_linearMapId

/-- Over `ℝ` or `ℂ`, the matrix transposition linear map on `Matrix (Fin 2) (Fin 2) 𝕜` is
**not** `(Fin 2)`-positive. -/
theorem not_isKPositive_transposeLinearMap_finTwo {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsKPositive (_root_.Matrix.transposeLinearEquiv (Fin 2) (Fin 2) 𝕜 𝕜).toLinearMap
      (Fin 2) := by
  intro h
  apply not_isKCopositive_linearMapId_finTwo (𝕜 := 𝕜)
  rw [isKCopositive_iff_isKPositive_postcomp_transpose]
  have hfun : (fun X : Matrix (Fin 2) (Fin 2) 𝕜 ↦
      ((LinearMap.id : Matrix (Fin 2) (Fin 2) 𝕜 →ₗ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜) X)ᵀ) =
      (_root_.Matrix.transposeLinearEquiv (Fin 2) (Fin 2) 𝕜 𝕜).toLinearMap := by
    ext X i j; rfl
  rw [hfun]
  exact h

/-- Over `ℝ` or `ℂ`, the subtractive trace-shift map `PaperLib.Matrix.traceShiftSub 𝕜 (Fin 2)` is
`1`-positive and completely copositive, yet **not** `(Fin 2)`-positive (witnessing that
copositivity and `1`-positivity do not imply `2`-positivity). -/
theorem not_isKPositive_traceShiftSub_finTwo {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsKPositive (traceShiftSub 𝕜 (Fin 2)) (Fin 2) := by
  intro h
  have hamp := h (maxEntangledFinTwo 𝕜) posSemidef_maxEntangledFinTwo
  have heq : (maxEntangledFinTwo 𝕜).partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) -
      maxEntangledFinTwo 𝕜 =
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ (maxEntangledFinTwo 𝕜).partialTraceLeft -
        maxEntangledFinTwo 𝕜 := by
    rw [partialTraceRight_maxEntangledFinTwo, partialTraceLeft_maxEntangledFinTwo]
  rw [blockAmp_traceShiftSub, heq] at hamp
  exact not_posSemidef_one_kronecker_partialTraceLeft_sub_maxEntangledFinTwo hamp

end Witnesses

end PaperLib.Matrix
