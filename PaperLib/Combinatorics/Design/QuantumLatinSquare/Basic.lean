module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Quantum Latin Squares: Foundations

Foundational theory of quantum Latin squares (QLSs) of order `n`, their orthonormal-basis
characterizations, elementary symmetries (transposition, row/column permutation reindexing, and
unitary/isometric transformations), global phase equivalence on complex vector spaces, and QLS
cardinality (number of distinct entries up to global phase).

## Main definitions

- `PaperLib.IsQuantumLatinSquare`: unbundled predicate on
  `Fin n → Fin n → EuclideanSpace ℂ (Fin n)` requiring every row and column to be an orthonormal
  spanning family.
- `PaperLib.IsQuantumLatinSquare.rowOrthonormalBasis`,
  `PaperLib.IsQuantumLatinSquare.colOrthonormalBasis`: orthonormal bases extracted from rows and
  columns.
- `PaperLib.QuantumLatinSquare`, `PaperLib.QuantumLatinSquare.ofOrthonormal`: bundled quantum
  Latin squares of order `n`.
- `PaperLib.QuantumLatinSquare.transpose`, `PaperLib.QuantumLatinSquare.reindex`,
  `PaperLib.QuantumLatinSquare.mapIsometry`, `PaperLib.QuantumLatinSquare.classicalShift`:
  symmetry operations and the classical cyclic-shift construction.
- `PaperLib.PhaseEquiv`, `PaperLib.phaseSetoid`: global phase equivalence relation and setoid on
  `ℂ`-acted spaces.
- `PaperLib.QuantumLatinSquare.phaseClasses`, `PaperLib.QuantumLatinSquare.card`: global-phase
  equivalence classes and cardinality of a quantum Latin square.

## Main results

- `PaperLib.orthonormal_span_eq_top`, `PaperLib.isQuantumLatinSquare_iff_orthonormal`,
  `PaperLib.isQuantumLatinSquare_iff_exists_orthonormalBasis`: reduction of the QLS condition to
  row and column orthonormality and `OrthonormalBasis` existence.
- `PaperLib.IsQuantumLatinSquare.row_inner_eq_ite`,
  `PaperLib.IsQuantumLatinSquare.col_inner_eq_ite`, `PaperLib.IsQuantumLatinSquare.norm_eq_one`:
  Kronecker-delta inner-product identities and unit-norm entries.
- `PaperLib.QuantumLatinSquare.le_card`, `PaperLib.QuantumLatinSquare.card_le_sq`,
  `PaperLib.QuantumLatinSquare.card_transpose`, `PaperLib.QuantumLatinSquare.card_reindex`,
  `PaperLib.QuantumLatinSquare.card_mapIsometry`,
  `PaperLib.QuantumLatinSquare.card_classicalShift`: cardinality bounds (`n ≤ card ≤ n * n`),
  symmetry invariances, and exact evaluation on the classical cyclic shift.
- `PaperLib.QuantumLatinSquare.nontrivial_of_two_le`, `PaperLib.not_isQuantumLatinSquare_const`:
  nontriviality for `2 ≤ n` and separation witness.

## References

- B. Musto and J. Vicary, *Quantum Latin squares and unitary error bases*,
  Quantum Inf. Comput. 16 (2016), no. 15–16, 1318–1332, doi:10.26421/qic16.15-16-4.
- B. Musto, *Constructing mutually unbiased bases from quantum Latin squares*,
  Electron. Proc. Theor. Comput. Sci. 236 (2017), 108–126, doi:10.4204/eptcs.236.8.
- D. Goyeneche, Z. Raissi, S. Di Martino, and K. Życzkowski,
  *Entanglement and quantum combinatorial designs*,
  Phys. Rev. A 97 (2018), 062326, doi:10.1103/physreva.97.062326.
- J. Dénes and A. D. Keedwell, *Latin Squares and their Applications*, 2nd ed.,
  Academic Press, 2015, doi:10.1016/c2014-0-03412-0.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, doi:10.1017/cbo9781139020411.
* Zhipeng Xu, *Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17*,
  arXiv:2605.15540 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Unbundled quantum Latin squares and orthonormal-basis characterizations -/

section Unbundled

/-- A square array `Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)` is a quantum Latin square when
every row `Φ i` and every column `fun i ↦ Φ i j` is an orthonormal family spanning
`EuclideanSpace ℂ (Fin n)`. -/
def IsQuantumLatinSquare {n : ℕ} (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)) : Prop :=
  (∀ i, Orthonormal ℂ (Φ i) ∧ Submodule.span ℂ (Set.range (Φ i)) = ⊤) ∧
    (∀ j, Orthonormal ℂ (fun i ↦ Φ i j) ∧ Submodule.span ℂ (Set.range (fun i ↦ Φ i j)) = ⊤)

/-- Definitional characterization of `IsQuantumLatinSquare` in terms of row and column
orthonormality and spanning. -/
lemma isQuantumLatinSquare_iff {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)} :
    IsQuantumLatinSquare Φ ↔
      (∀ i, Orthonormal ℂ (Φ i) ∧ Submodule.span ℂ (Set.range (Φ i)) = ⊤) ∧
        (∀ j, Orthonormal ℂ (fun i ↦ Φ i j) ∧
          Submodule.span ℂ (Set.range (fun i ↦ Φ i j)) = ⊤) :=
  Iff.rfl

/-- Any orthonormal family of `n` vectors in `EuclideanSpace ℂ (Fin n)` spans the whole space. -/
theorem orthonormal_span_eq_top {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : Orthonormal ℂ v) : Submodule.span ℂ (Set.range v) = ⊤ :=
  hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)

/-- An `n × n` array in `EuclideanSpace ℂ (Fin n)` is a quantum Latin square if and only if
every row and every column is an orthonormal family. -/
theorem isQuantumLatinSquare_iff_orthonormal {n : ℕ}
    {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)} :
    IsQuantumLatinSquare Φ ↔
      (∀ i, Orthonormal ℂ (Φ i)) ∧ ∀ j, Orthonormal ℂ (fun i ↦ Φ i j) := by
  refine ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, fun j ↦ (h.2 j).1⟩, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · exact ⟨h.1 i, orthonormal_span_eq_top (h.1 i)⟩
  · exact ⟨h.2 j, orthonormal_span_eq_top (h.2 j)⟩

/-- Construct `IsQuantumLatinSquare Φ` from row and column orthonormality alone. -/
theorem isQuantumLatinSquare_of_orthonormal {n : ℕ}
    {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) :
    IsQuantumLatinSquare Φ :=
  isQuantumLatinSquare_iff_orthonormal.mpr ⟨hrow, hcol⟩

namespace IsQuantumLatinSquare

/-- Every row of a quantum Latin square is an orthonormal family. -/
theorem row_orthonormal {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i : Fin n) : Orthonormal ℂ (Φ i) :=
  (hΦ.1 i).1

/-- Every column of a quantum Latin square is an orthonormal family. -/
theorem col_orthonormal {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (j : Fin n) : Orthonormal ℂ (fun i ↦ Φ i j) :=
  (hΦ.2 j).1

/-- Every row of a quantum Latin square spans `EuclideanSpace ℂ (Fin n)`. -/
theorem row_span_eq_top {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i : Fin n) : Submodule.span ℂ (Set.range (Φ i)) = ⊤ :=
  (hΦ.1 i).2

/-- Every column of a quantum Latin square spans `EuclideanSpace ℂ (Fin n)`. -/
theorem col_span_eq_top {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (j : Fin n) :
    Submodule.span ℂ (Set.range (fun i ↦ Φ i j)) = ⊤ :=
  (hΦ.2 j).2

/-- Every entry of a quantum Latin square has unit norm. -/
theorem norm_eq_one {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i j : Fin n) : ‖Φ i j‖ = 1 :=
  (hΦ.row_orthonormal i).norm_eq_one j

/-- In row `i` of a quantum Latin square, the inner product of entries `j₁` and `j₂` equals the
Kronecker delta `if j₁ = j₂ then 1 else 0`. -/
theorem row_inner_eq_ite {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i j₁ j₂ : Fin n) :
    inner ℂ (Φ i j₁) (Φ i j₂) = if j₁ = j₂ then 1 else 0 :=
  orthonormal_iff_ite.mp (hΦ.row_orthonormal i) j₁ j₂

/-- In column `j` of a quantum Latin square, the inner product of entries `i₁` and `i₂` equals the
Kronecker delta `if i₁ = i₂ then 1 else 0`. -/
theorem col_inner_eq_ite {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (j i₁ i₂ : Fin n) :
    inner ℂ (Φ i₁ j) (Φ i₂ j) = if i₁ = i₂ then 1 else 0 :=
  orthonormal_iff_ite.mp (hΦ.col_orthonormal j) i₁ i₂

/-- The `i`-th row of a quantum Latin square packaged as an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def rowOrthonormalBasis {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.mk (hΦ.row_orthonormal i) (hΦ.row_span_eq_top i).ge

/-- Coercion of `hΦ.rowOrthonormalBasis i` agrees with row `i` of `Φ`. -/
@[simp]
lemma coe_rowOrthonormalBasis {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (i : Fin n) :
    ⇑(hΦ.rowOrthonormalBasis i) = Φ i :=
  OrthonormalBasis.coe_mk (hΦ.row_orthonormal i) (hΦ.row_span_eq_top i).ge

/-- The `j`-th column of a quantum Latin square packaged as an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def colOrthonormalBasis {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (j : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.mk (hΦ.col_orthonormal j) (hΦ.col_span_eq_top j).ge

/-- Coercion of `hΦ.colOrthonormalBasis j` agrees with column `j` of `Φ`. -/
@[simp]
lemma coe_colOrthonormalBasis {n : ℕ} {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)}
    (hΦ : IsQuantumLatinSquare Φ) (j : Fin n) :
    ⇑(hΦ.colOrthonormalBasis j) = fun i ↦ Φ i j :=
  OrthonormalBasis.coe_mk (hΦ.col_orthonormal j) (hΦ.col_span_eq_top j).ge

end IsQuantumLatinSquare

/-- An `n × n` array `Φ` in `EuclideanSpace ℂ (Fin n)` is a quantum Latin square if and only if
every row and every column is the underlying family of an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
theorem isQuantumLatinSquare_iff_exists_orthonormalBasis {n : ℕ}
    {Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n)} :
    IsQuantumLatinSquare Φ ↔
      (∀ i, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)), ⇑b = Φ i) ∧
        (∀ j, ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
          ⇑b = fun i ↦ Φ i j) := by
  refine ⟨fun hΦ ↦ ⟨fun i ↦ ⟨hΦ.rowOrthonormalBasis i, hΦ.coe_rowOrthonormalBasis i⟩,
      fun j ↦ ⟨hΦ.colOrthonormalBasis j, hΦ.coe_colOrthonormalBasis j⟩⟩,
    fun ⟨hrow, hcol⟩ ↦ isQuantumLatinSquare_of_orthonormal (fun i ↦ ?_) (fun j ↦ ?_)⟩
  · obtain ⟨b, hb⟩ := hrow i
    rw [← hb]
    exact b.orthonormal
  · obtain ⟨b, hb⟩ := hcol j
    rw [← hb]
    exact b.orthonormal

end Unbundled

/-! ### Bundled quantum Latin squares and symmetry operations -/

/-- A bundled quantum Latin square of order `n`: an `n × n` array of vectors in
`EuclideanSpace ℂ (Fin n)` whose rows and columns form orthonormal bases. -/
structure QuantumLatinSquare (n : ℕ) where
  /-- The underlying `n × n` array of state vectors. -/
  toFun : Fin n → Fin n → EuclideanSpace ℂ (Fin n)
  /-- Every row is an orthonormal family spanning `EuclideanSpace ℂ (Fin n)`. -/
  row_orthonormalBasis' :
    ∀ i, Orthonormal ℂ (toFun i) ∧ Submodule.span ℂ (Set.range (toFun i)) = ⊤
  /-- Every column is an orthonormal family spanning `EuclideanSpace ℂ (Fin n)`. -/
  col_orthonormalBasis' :
    ∀ j, Orthonormal ℂ (fun i ↦ toFun i j) ∧
      Submodule.span ℂ (Set.range (fun i ↦ toFun i j)) = ⊤

namespace QuantumLatinSquare

/-- Coercion of a bundled `QuantumLatinSquare n` to its underlying array. -/
instance instCoeFun {n : ℕ} :
    CoeFun (QuantumLatinSquare n) (fun _ ↦ Fin n → Fin n → EuclideanSpace ℂ (Fin n)) :=
  ⟨QuantumLatinSquare.toFun⟩

/-- Two quantum Latin squares are equal if and only if they agree entrywise. -/
@[ext]
lemma ext {n : ℕ} {Φ₁ Φ₂ : QuantumLatinSquare n} (h : ∀ i j, Φ₁ i j = Φ₂ i j) : Φ₁ = Φ₂ := by
  cases Φ₁
  cases Φ₂
  congr
  funext i j
  exact h i j

/-- Evaluating a bundled `QuantumLatinSquare n` built from `f` at `(i, j)` returns `f i j`. -/
@[simp]
lemma mk_apply {n : ℕ} (f : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (f i) ∧ Submodule.span ℂ (Set.range (f i)) = ⊤)
    (hcol : ∀ j, Orthonormal ℂ (fun i ↦ f i j) ∧
      Submodule.span ℂ (Set.range (fun i ↦ f i j)) = ⊤)
    (i j : Fin n) :
    (⟨f, hrow, hcol⟩ : QuantumLatinSquare n) i j = f i j :=
  rfl

/-- Construct a bundled `QuantumLatinSquare n` from an `n × n` array whose rows and columns are
orthonormal families. -/
def ofOrthonormal {n : ℕ} (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) :
    QuantumLatinSquare n :=
  ⟨Φ, fun i ↦ ⟨hrow i, orthonormal_span_eq_top (hrow i)⟩,
    fun j ↦ ⟨hcol j, orthonormal_span_eq_top (hcol j)⟩⟩

/-- Evaluating `QuantumLatinSquare.ofOrthonormal Φ hrow hcol` at `(i, j)` returns `Φ i j`. -/
@[simp]
lemma ofOrthonormal_apply {n : ℕ} (Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n))
    (hrow : ∀ i, Orthonormal ℂ (Φ i)) (hcol : ∀ j, Orthonormal ℂ (fun i ↦ Φ i j))
    (i j : Fin n) :
    ofOrthonormal Φ hrow hcol i j = Φ i j := by
  rfl

/-- The underlying array of a bundled `QuantumLatinSquare n` satisfies `IsQuantumLatinSquare`. -/
theorem isQuantumLatinSquare {n : ℕ} (Φ : QuantumLatinSquare n) : IsQuantumLatinSquare Φ :=
  ⟨Φ.row_orthonormalBasis', Φ.col_orthonormalBasis'⟩

/-- Every entry of a quantum Latin square has unit norm. -/
theorem norm_eq_one {n : ℕ} (Φ : QuantumLatinSquare n) (i j : Fin n) : ‖Φ i j‖ = 1 :=
  Φ.isQuantumLatinSquare.norm_eq_one i j

/-- The `i`-th row of a quantum Latin square as an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def rowOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (i : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  Φ.isQuantumLatinSquare.rowOrthonormalBasis i

/-- Coercion of `Φ.rowOrthonormalBasis i` agrees with row `i` of `Φ`. -/
@[simp]
lemma coe_rowOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (i : Fin n) :
    ⇑(Φ.rowOrthonormalBasis i) = Φ i :=
  Φ.isQuantumLatinSquare.coe_rowOrthonormalBasis i

/-- The `j`-th column of a quantum Latin square as an orthonormal basis of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def colOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (j : Fin n) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  Φ.isQuantumLatinSquare.colOrthonormalBasis j

/-- Coercion of `Φ.colOrthonormalBasis j` agrees with column `j` of `Φ`. -/
@[simp]
lemma coe_colOrthonormalBasis {n : ℕ} (Φ : QuantumLatinSquare n) (j : Fin n) :
    ⇑(Φ.colOrthonormalBasis j) = fun i ↦ Φ i j :=
  Φ.isQuantumLatinSquare.coe_colOrthonormalBasis j

/-- The transpose `Φᵀ` of a quantum Latin square `Φ`, exchanging rows and columns. -/
def transpose {n : ℕ} (Φ : QuantumLatinSquare n) : QuantumLatinSquare n :=
  ⟨fun i j ↦ Φ j i, Φ.col_orthonormalBasis', Φ.row_orthonormalBasis'⟩

/-- Evaluating `Φ.transpose` at `(i, j)` returns `Φ j i`. -/
@[simp]
lemma transpose_apply {n : ℕ} (Φ : QuantumLatinSquare n) (i j : Fin n) :
    Φ.transpose i j = Φ j i := by
  rfl

/-- Transposing a quantum Latin square twice returns the original quantum Latin square. -/
@[simp]
lemma transpose_transpose {n : ℕ} (Φ : QuantumLatinSquare n) :
    Φ.transpose.transpose = Φ := by
  rfl

/-- Reindex the rows and columns of a quantum Latin square `Φ` along permutations
`σ, τ : Equiv.Perm (Fin n)`. -/
def reindex {n : ℕ} (Φ : QuantumLatinSquare n) (σ τ : Equiv.Perm (Fin n)) :
    QuantumLatinSquare n :=
  ofOrthonormal (fun i j ↦ Φ (σ i) (τ j))
    (fun i ↦ (Φ.isQuantumLatinSquare.row_orthonormal (σ i)).comp τ τ.injective)
    (fun j ↦ (Φ.isQuantumLatinSquare.col_orthonormal (τ j)).comp σ σ.injective)

/-- Evaluating `Φ.reindex σ τ` at `(i, j)` returns `Φ (σ i) (τ j)`. -/
@[simp]
lemma reindex_apply {n : ℕ} (Φ : QuantumLatinSquare n) (σ τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    Φ.reindex σ τ i j = Φ (σ i) (τ j) := by
  rfl

/-- Apply a unitary transformation (linear isometric equivalence) `U` entrywise to a quantum
Latin square `Φ`. -/
def mapIsometry {n : ℕ} (Φ : QuantumLatinSquare n)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    QuantumLatinSquare n :=
  ofOrthonormal (fun i j ↦ U (Φ i j))
    (fun i ↦ (Φ.isQuantumLatinSquare.row_orthonormal i).comp_linearIsometryEquiv U)
    (fun j ↦ (Φ.isQuantumLatinSquare.col_orthonormal j).comp_linearIsometryEquiv U)

/-- Evaluating `Φ.mapIsometry U` at `(i, j)` returns `U (Φ i j)`. -/
@[simp]
lemma mapIsometry_apply {n : ℕ} (Φ : QuantumLatinSquare n)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    Φ.mapIsometry U i j = U (Φ i j) := by
  rfl

/-- The classical cyclic-shift quantum Latin square of order `n`, with `(i, j)`-entry equal to
the computational basis vector `e_{i + j}`. -/
noncomputable def classicalShift (n : ℕ) : QuantumLatinSquare n :=
  ofOrthonormal (fun i j : Fin n ↦ EuclideanSpace.single (i + j) (1 : ℂ))
    (fun i ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
      (fun j ↦ i + j) (add_right_injective i))
    (fun j ↦ (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).comp
      (fun i ↦ i + j) (add_left_injective j))

/-- Evaluating `QuantumLatinSquare.classicalShift n` at `(i, j)` returns `e_{i + j}`. -/
@[simp]
lemma classicalShift_apply (n : ℕ) (i j : Fin n) :
    classicalShift n i j = EuclideanSpace.single (i + j) (1 : ℂ) := by
  rfl

/-- Canonical `Inhabited` instance on `QuantumLatinSquare n` given by `classicalShift n`. -/
noncomputable instance instInhabited (n : ℕ) : Inhabited (QuantumLatinSquare n) :=
  ⟨classicalShift n⟩

end QuantumLatinSquare

/-! ### Global phase equivalence and quantum Latin square cardinality -/

section PhaseEquivalence

/-- Two vectors `u` and `v` in a `ℂ`-acted space `E` are globally phase-equivalent when
`u = exp (i θ) • v` for some real phase angle `θ : ℝ`. -/
def PhaseEquiv {E : Type*} [SMul ℂ E] (u v : E) : Prop :=
  ∃ θ : ℝ, u = Complex.exp ((θ : ℂ) * Complex.I) • v

/-- Definitional unfolding of `PhaseEquiv`. -/
lemma phaseEquiv_iff {E : Type*} [SMul ℂ E] {u v : E} :
    PhaseEquiv u v ↔ ∃ θ : ℝ, u = Complex.exp ((θ : ℂ) * Complex.I) • v :=
  Iff.rfl

/-- Global phase equivalence is reflexive. -/
@[refl]
lemma phaseEquiv_refl {E : Type*} [MulAction ℂ E] (u : E) : PhaseEquiv u u :=
  ⟨0, by simp⟩

/-- Global phase equivalence is symmetric. -/
@[symm]
lemma phaseEquiv_symm {E : Type*} [MulAction ℂ E] {u v : E} (h : PhaseEquiv u v) :
    PhaseEquiv v u := by
  obtain ⟨θ, rfl⟩ := h
  refine ⟨-θ, ?_⟩
  rw [Complex.ofReal_neg, neg_mul, ← mul_smul, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_smul]

/-- Global phase equivalence is transitive. -/
@[trans]
lemma phaseEquiv_trans {E : Type*} [MulAction ℂ E] {u v w : E}
    (h₁ : PhaseEquiv u v) (h₂ : PhaseEquiv v w) : PhaseEquiv u w := by
  obtain ⟨θ₁, rfl⟩ := h₁
  obtain ⟨θ₂, rfl⟩ := h₂
  refine ⟨θ₁ + θ₂, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_smul]

/-- Global phase equivalence is an equivalence relation on `E`. -/
lemma phaseEquiv_equivalence (E : Type*) [MulAction ℂ E] :
    Equivalence (PhaseEquiv (E := E)) :=
  ⟨phaseEquiv_refl, phaseEquiv_symm, phaseEquiv_trans⟩

/-- The setoid of global phase equivalence on a `ℂ`-action space `E`. -/
@[expose] def phaseSetoid (E : Type*) [MulAction ℂ E] : Setoid E where
  r := PhaseEquiv
  iseqv := phaseEquiv_equivalence E

private lemma phaseEquiv_mapLinearEquiv {E E' : Type*} [AddCommMonoid E] [Module ℂ E]
    [AddCommMonoid E'] [Module ℂ E'] (f : E ≃ₗ[ℂ] E') {u v : E} :
    PhaseEquiv (f u) (f v) ↔ PhaseEquiv u v := by
  refine ⟨fun ⟨θ, h⟩ ↦ ⟨θ, f.injective ?_⟩, fun ⟨θ, h⟩ ↦ ⟨θ, ?_⟩⟩
  · rw [map_smul, h]
  · rw [h, map_smul]

end PhaseEquivalence

namespace QuantumLatinSquare

/-- The finite set of global-phase equivalence classes of entries of a quantum Latin square `Φ`. -/
noncomputable def phaseClasses {n : ℕ} (Φ : QuantumLatinSquare n) :
    Finset (Quotient (phaseSetoid (EuclideanSpace ℂ (Fin n)))) := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n)).image
    fun p ↦ Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n))) (Φ p.1 p.2)

/-- Membership in `Φ.phaseClasses` holds if and only if `q` is the global-phase class of some
entry `Φ i j`. -/
lemma mem_phaseClasses_iff {n : ℕ} (Φ : QuantumLatinSquare n)
    (q : Quotient (phaseSetoid (EuclideanSpace ℂ (Fin n)))) :
    q ∈ Φ.phaseClasses ↔
      ∃ i j : Fin n, Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n))) (Φ i j) = q := by
  classical
  simp [phaseClasses, Prod.exists]

/-- The cardinality of a quantum Latin square `Φ`, i.e., the number of distinct entries up to
global phase. -/
noncomputable def card {n : ℕ} (Φ : QuantumLatinSquare n) : ℕ :=
  Φ.phaseClasses.card

/-- Definitional unfolding of `QuantumLatinSquare.card`. -/
lemma card_def {n : ℕ} (Φ : QuantumLatinSquare n) :
    Φ.card = Φ.phaseClasses.card := by
  rfl

/-- Every quantum Latin square of order `n` has at most `n * n` distinct phase classes. -/
theorem card_le_sq {n : ℕ} (Φ : QuantumLatinSquare n) : Φ.card ≤ n * n := by
  classical
  rw [card_def, phaseClasses]
  exact Finset.card_image_le.trans_eq (by simp)

/-- Every quantum Latin square of order `n` has at least `n` distinct phase classes. -/
theorem le_card {n : ℕ} (Φ : QuantumLatinSquare n) : n ≤ Φ.card := by
  classical
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    let qmk := Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin (k + 1))))
    have hinj : Function.Injective (fun j : Fin (k + 1) ↦ qmk (Φ 0 j)) := by
      intro j₁ j₂ hj
      obtain ⟨θ, hθ⟩ := Quotient.eq.mp hj
      by_contra hne
      have h0 : inner ℂ (Φ 0 j₁) (Φ 0 j₂) = 0 := by
        simpa [hne] using Φ.isQuantumLatinSquare.row_inner_eq_ite 0 j₁ j₂
      have h1 : inner ℂ (Φ 0 j₂) (Φ 0 j₂) = 1 := by
        simpa using Φ.isQuantumLatinSquare.row_inner_eq_ite 0 j₂ j₂
      rw [hθ, inner_smul_left, h1, mul_one, starRingEnd_apply, star_eq_iff_star_eq,
        star_zero] at h0
      exact Complex.exp_ne_zero _ h0.symm
    have hsub : (Finset.univ : Finset (Fin (k + 1))).image (fun j ↦ qmk (Φ 0 j)) ⊆
        Φ.phaseClasses := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact (Φ.mem_phaseClasses_iff _).mpr ⟨0, j, rfl⟩
    calc
      k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin (k + 1)).symm
      _ = ((Finset.univ : Finset (Fin (k + 1))).image (fun j ↦ qmk (Φ 0 j))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Φ.phaseClasses.card := Finset.card_le_card hsub
      _ = Φ.card := rfl

/-- Transposition preserves the cardinality of a quantum Latin square. -/
theorem card_transpose {n : ℕ} (Φ : QuantumLatinSquare n) :
    Φ.transpose.card = Φ.card := by
  rw [card_def, card_def]
  congr 1
  ext q
  simp only [mem_phaseClasses_iff, transpose_apply]
  exact exists_comm

/-- Row and column permutation reindexing preserves the cardinality of a quantum Latin square. -/
theorem card_reindex {n : ℕ} (Φ : QuantumLatinSquare n) (σ τ : Equiv.Perm (Fin n)) :
    (Φ.reindex σ τ).card = Φ.card := by
  rw [card_def, card_def]
  congr 1
  ext q
  simp only [mem_phaseClasses_iff, reindex_apply]
  refine ⟨fun ⟨i, j, h⟩ ↦ ⟨σ i, τ j, h⟩, fun ⟨i, j, h⟩ ↦ ⟨σ.symm i, τ.symm j, ?_⟩⟩
  simpa using h

/-- Applying a unitary transformation preserves the cardinality of a quantum Latin square. -/
theorem card_mapIsometry {n : ℕ} (Φ : QuantumLatinSquare n)
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (Φ.mapIsometry U).card = Φ.card := by
  classical
  rw [card_def, card_def]
  let S := phaseSetoid (EuclideanSpace ℂ (Fin n))
  let mapQ : Quotient S → Quotient S :=
    Quotient.map' U fun _ _ h ↦ (phaseEquiv_mapLinearEquiv U.toLinearEquiv).mpr h
  have hinj : Function.Injective mapQ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h u =>
      induction q₂ using Quotient.inductionOn with
      | h v =>
        exact Quotient.sound ((phaseEquiv_mapLinearEquiv U.toLinearEquiv).mp (Quotient.eq.mp hq))
  have himg : (Φ.mapIsometry U).phaseClasses = Φ.phaseClasses.image mapQ := by
    ext q
    rw [mem_phaseClasses_iff, Finset.mem_image]
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨Quotient.mk S (Φ i j), (Φ.mem_phaseClasses_iff _).mpr ⟨i, j, rfl⟩, rfl⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨i, j, rfl⟩ := (Φ.mem_phaseClasses_iff q').mp hq'
      exact ⟨i, j, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hinj]

/-- The classical cyclic-shift quantum Latin square of order `n` has cardinality `n`. -/
theorem card_classicalShift (n : ℕ) : (classicalShift n).card = n := by
  classical
  refine le_antisymm ?_ (le_card _)
  let qmk := Quotient.mk (phaseSetoid (EuclideanSpace ℂ (Fin n)))
  have hsub : (classicalShift n).phaseClasses ⊆
      (Finset.univ : Finset (Fin n)).image (fun k ↦ qmk (EuclideanSpace.single k (1 : ℂ))) := by
    intro q hq
    obtain ⟨i, j, rfl⟩ := ((classicalShift n).mem_phaseClasses_iff q).mp hq
    exact Finset.mem_image.mpr ⟨i + j, Finset.mem_univ _, rfl⟩
  calc
    (classicalShift n).card = (classicalShift n).phaseClasses.card := rfl
    _ ≤ ((Finset.univ : Finset (Fin n)).image
        (fun k ↦ qmk (EuclideanSpace.single k (1 : ℂ)))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n

/-- For `2 ≤ n`, the type `QuantumLatinSquare n` has at least two distinct elements. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (QuantumLatinSquare n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨⟨classicalShift (k + 2), (classicalShift (k + 2)).reindex (Equiv.swap 0 1) 1,
    fun h ↦ ?_⟩⟩
  have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin (k + 2)) ↦ v 0)
    (congrFun (congrFun (congrArg toFun h) 0) 0)
  simp at h00

end QuantumLatinSquare

/-! ### Separation witnesses -/

section Witnesses

/-- The constant array on `Fin 2` sending every entry to the first basis vector is not a quantum
Latin square. -/
theorem not_isQuantumLatinSquare_const :
    ¬ IsQuantumLatinSquare (fun (_ _ : Fin 2) ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  intro h
  have h01 := h.row_inner_eq_ite 0 0 1
  simp at h01

end Witnesses

end PaperLib
