module

public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Stabilized Topological $K_1$-Group, Homotopy Invariance, and Matrix Vanishing

For a unital complex $C^*$-algebra $A$, this module constructs the canonical stabilized topological
$K_1$-group $K_1(A) = \varinjlim_n \mathcal{U}(\mathrm{M}_n(A)) / \mathcal{U}_0(\mathrm{M}_n(A))$
(`CStarAlgebra.K1Group A`) directly over `CStarMatrix` and `Subgroup.pathComponentOne`, equips it
with its abelian group structure via Whitehead's lemma (`Unitary.mk_diagTwo_mul_one_comm`), proves
homotopy invariance of both $K_1$ and ordered $K_0$ (`StarProjection.OrderedK0`), establishes
invariance under unital homotopy equivalences, and computes $K_1(\mathbb{C}) = 0$,
$K_1(\mathrm{M}_k(\mathbb{C})) = 0$, $K_1(A \times B) \simeq_+ K_1(A) \times K_1(B)$, and
$K_1(A_c) = 0$ for every multi-matrix $C^*$-algebra $A_c$.

## Main declarations

- `CStarAlgebra.MatrixUnitary`, `CStarAlgebra.blockDiagUnitary`, `CStarAlgebra.padOne`,
  `CStarAlgebra.StablyHomotopic`, `CStarAlgebra.matrixUnitarySetoid`, `CStarAlgebra.K1Group`,
  `CStarAlgebra.k1OfUnitary`, `CStarAlgebra.k1OfLevelOne`, `CStarAlgebra.K1Group.instAddCommGroup`.
- `CStarAlgebra.matrixMapStarAlgHom`, `CStarAlgebra.mapMatrixUnitary`, `CStarAlgebra.K1Group.map`,
  `CStarAlgebra.K1Group.congr`, `CStarAlgebra.K1Group.map_eq_of_homotopy`,
  `CStarAlgebra.HomotopicStarAlgHom`, `CStarAlgebra.HomotopicNonUnitalStarAlgHom`,
  `StarProjection.ProjectionMonoid.map_eq_of_homotopy`,
  `StarProjection.OrderedK0.map_eq_of_homotopy`, `CStarAlgebra.IsUnitalHomotopyEquiv`.
- `CStarAlgebra.unitary_mem_pathComponentOne_cstarMatrix_complex`,
  `CStarAlgebra.K1Group.subsingleton_complex`, `CStarAlgebra.K1Group.subsingleton_cstarMatrix`,
  `CStarAlgebra.K1Group.prodAddEquiv`, `CStarAlgebra.K1Group.subsingleton_multiMatrixCStar`.
- `CStarAlgebra.swapProdStarAlgHom`, `CStarAlgebra.not_homotopicStarAlgHom_id_swapProd`,
  `CStarAlgebra.not_isUnitalHomotopyEquiv_fst_complexProd`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Dimension-Indexed Matrix Unitaries, Block Sums, and Identity Padding -/

section MatrixUnitaryAlgebraic

/-- A dimension-indexed unitary matrix $(n, u)$ over a unital $C^*$-algebra $A$. -/
structure MatrixUnitary (A : Type*) [CStarAlgebra A] where
  /-- Matrix dimension $n \in \mathbb{N}$ of the unitary matrix. -/
  size : ℕ
  /-- Underlying unitary matrix $u \in \mathcal{U}(\mathrm{M}_n(A))$. -/
  val : unitary (CStarMatrix (Fin size) (Fin size) A)

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Extensionality criterion for dimension-indexed matrix unitaries. -/
lemma MatrixUnitary.ext_iff {U V : MatrixUnitary A} :
    U = V ↔ ∃ hsize : U.size = V.size, ∀ i j : Fin U.size,
      (U.val : CStarMatrix (Fin U.size) (Fin U.size) A) i j =
        (V.val : CStarMatrix (Fin V.size) (Fin V.size) A) (i.cast hsize) (j.cast hsize) := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hsize, hval⟩ ↦ ?_⟩
  rcases U with ⟨m, u⟩; rcases V with ⟨n, v⟩
  dsimp only at hsize hval; subst hsize; congr 1; exact Subtype.ext (CStarMatrix.ext hval)

/-- Embed $u \in \mathcal{U}(A)$ as a $1 \times 1$ unitary matrix in $\mathcal{U}(\mathrm{M}_1(A))$.
-/
def ofLevelOneUnitary (u : unitary A) : unitary (CStarMatrix (Fin 1) (Fin 1) A) :=
  ⟨CStarMatrix.ofMatrix (fun _ _ ↦ (u : A)), by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ext fun i j ↦ ?_, CStarMatrix.ext fun i j ↦ ?_⟩ <;>
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, CStarMatrix.mul_apply,
        CStarMatrix.one_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        CStarMatrix.star_apply, ↓reduceIte]
      first | exact u.property.1 | exact u.property.2⟩

/-- Entry formula for the $1 \times 1$ unitary matrix `ofLevelOneUnitary u`. -/
@[simp, grind =] lemma coe_ofLevelOneUnitary_apply (u : unitary A) (i j : Fin 1) :
    (ofLevelOneUnitary u : CStarMatrix (Fin 1) (Fin 1) A) i j = (u : A) := rfl

/-- Block-diagonal direct sum $u \oplus v \in \mathcal{U}(\mathrm{M}_{m+n}(A))$. -/
def blockDiagUnitary {m n : ℕ} (u : unitary (CStarMatrix (Fin m) (Fin m) A))
    (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    unitary (CStarMatrix (Fin (m + n)) (Fin (m + n)) A) :=
  ⟨CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm (u : CStarMatrix (Fin m) (Fin m) A))
        (CStarMatrix.ofMatrix.symm (v : CStarMatrix (Fin n) (Fin n) A))), by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩ <;>
    · apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
      change _ = (1 : Matrix (Fin (m + n)) (Fin (m + n)) A)
      rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul,
        ← CStarMatrix.ofMatrix_symm_star, ← CStarMatrix.ofMatrix_symm_star,
        ← CStarMatrix.ofMatrix_symm_mul, ← CStarMatrix.ofMatrix_symm_mul]
      first | rw [u.property.1, v.property.1]; exact Matrix.finBlockDiag_one_one
            | rw [u.property.2, v.property.2]; exact Matrix.finBlockDiag_one_one⟩

/-- Upper-left block entry of `blockDiagUnitary u v`. -/
@[simp, grind =] lemma blockDiagUnitary_castAdd_castAdd {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (i j : Fin m) : (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) A)
      (Fin.castAdd n i) (Fin.castAdd n j) = (u : CStarMatrix (Fin m) (Fin m) A) i j :=
  Matrix.finBlockDiag_castAdd_castAdd _ _ i j
/-- Upper-right off-diagonal block entry of `blockDiagUnitary u v` vanishes. -/
@[simp, grind =] lemma blockDiagUnitary_castAdd_natAdd {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (i : Fin m) (j : Fin n) : (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) A)
      (Fin.castAdd n i) (Fin.natAdd m j) = 0 := Matrix.finBlockDiag_castAdd_natAdd _ _ i j
/-- Lower-left off-diagonal block entry of `blockDiagUnitary u v` vanishes. -/
@[simp, grind =] lemma blockDiagUnitary_natAdd_castAdd {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (i : Fin n) (j : Fin m) : (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) A)
      (Fin.natAdd m i) (Fin.castAdd n j) = 0 := Matrix.finBlockDiag_natAdd_castAdd _ _ i j
/-- Lower-right block entry of `blockDiagUnitary u v`. -/
@[simp, grind =] lemma blockDiagUnitary_natAdd_natAdd {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A))
    (i j : Fin n) : (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) A)
      (Fin.natAdd m i) (Fin.natAdd m j) = (v : CStarMatrix (Fin n) (Fin n) A) i j :=
  Matrix.finBlockDiag_natAdd_natAdd _ _ i j
/-- Block-diagonal direct sum of identity unitaries is the identity unitary. -/
@[simp, grind =] lemma blockDiagUnitary_one_one (m n : ℕ) :
    blockDiagUnitary (1 : unitary (CStarMatrix (Fin m) (Fin m) A))
      (1 : unitary (CStarMatrix (Fin n) (Fin n) A)) = 1 :=
  Subtype.ext (CStarMatrix.ofMatrix.symm.injective Matrix.finBlockDiag_one_one)
/-- Multiplicativity of block-diagonal direct sums of unitary matrices. -/
@[simp, grind =] lemma blockDiagUnitary_mul {m n : ℕ}
    (u₁ u₂ : unitary (CStarMatrix (Fin m) (Fin m) A))
    (v₁ v₂ : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    blockDiagUnitary (u₁ * u₂) (v₁ * v₂) = blockDiagUnitary u₁ v₁ * blockDiagUnitary u₂ v₂ :=
  Subtype.ext (CStarMatrix.ofMatrix.symm.injective (Matrix.finBlockDiag_mul _ _ _ _).symm)
/-- Inversion of a block-diagonal direct sum of unitary matrices. -/
@[simp, grind =] lemma blockDiagUnitary_inv {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    blockDiagUnitary u⁻¹ v⁻¹ = (blockDiagUnitary u v)⁻¹ := by
  rw [← Unitary.star_eq_inv, ← Unitary.star_eq_inv, ← Unitary.star_eq_inv]
  exact Subtype.ext
    (CStarMatrix.ofMatrix.symm.injective (Matrix.conjTranspose_finBlockDiag _ _).symm)

/-- Reindexing unitary matrices along an index equivalence `e : Fin m ≃ Fin n`. -/
def reindexUnitary {m n : ℕ} (e : Fin m ≃ Fin n) :
    unitary (CStarMatrix (Fin m) (Fin m) A) →* unitary (CStarMatrix (Fin n) (Fin n) A) :=
  (Unitary.map (StarMonoidHom.ofClass (CStarMatrix.reindexₐ ℂ A e).toStarAlgHom)).toMonoidHom

/-- Entry formula for a reindexed unitary matrix `reindexUnitary e u`. -/
@[simp, grind =] lemma coe_reindexUnitary_apply {m n : ℕ} (e : Fin m ≃ Fin n)
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (i j : Fin n) :
    (reindexUnitary e u : CStarMatrix (Fin n) (Fin n) A) i j =
      (u : CStarMatrix (Fin m) (Fin m) A) (e.symm i) (e.symm j) := rfl

/-- Identity padding `padOne h u` placing $u \in \mathcal{U}(\mathrm{M}_m(A))$ in the upper-left
$m \times m$ block and $1$ on the remaining $N - m$ diagonal entries ($m \le N$). -/
def padOne {m N : ℕ} (h : m ≤ N) (u : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    unitary (CStarMatrix (Fin N) (Fin N) A) :=
  reindexUnitary (finCongr (Nat.add_sub_of_le h))
    (blockDiagUnitary u (1 : unitary (CStarMatrix (Fin (N - m)) (Fin (N - m)) A)))

/-- Entry formula for the identity-padded unitary matrix `padOne h u`. -/
lemma coe_padOne_apply {m N : ℕ} (h : m ≤ N) (u : unitary (CStarMatrix (Fin m) (Fin m) A))
    (i j : Fin N) :
    (padOne h u : CStarMatrix (Fin N) (Fin N) A) i j =
      if hi : i.val < m then
        if hj : j.val < m then (u : CStarMatrix (Fin m) (Fin m) A) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0 := by
  have hlt (k : Fin N) (hk : k.val < m) :
      (finCongr (Nat.add_sub_of_le h)).symm k = Fin.castAdd (N - m) ⟨k.val, hk⟩ := Fin.ext rfl
  have hge (k : Fin N) (hk : ¬ k.val < m) :
      (finCongr (Nat.add_sub_of_le h)).symm k =
        Fin.natAdd m ⟨k.val - m, Nat.sub_lt_sub_right (Nat.le_of_not_lt hk) k.isLt⟩ :=
    Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)).symm
  rw [padOne, coe_reindexUnitary_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · rw [hlt i hi, hlt j hj, blockDiagUnitary_castAdd_castAdd]; simp [hi, hj]
  · rw [hlt i hi, hge j hj, blockDiagUnitary_castAdd_natAdd]; simp [hi, hj]
  · have hij : i ≠ j := fun hEq ↦ hi (hEq ▸ hj)
    rw [hge i hi, hlt j hj, blockDiagUnitary_natAdd_castAdd]; simp [hi, hij]
  · rw [hge i hi, hge j hj, blockDiagUnitary_natAdd_natAdd]; simp only [hi, ↓reduceDIte]
    change (1 : CStarMatrix (Fin (N - m)) (Fin (N - m)) A) _ _ = _; rw [CStarMatrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - m, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩ : Fin (N - m)) ≠
          ⟨j.val - m, Nat.sub_lt_sub_right (Nat.le_of_not_lt hj) j.isLt⟩ := fun heq ↦ hij <|
        Fin.ext <| by have := congrArg Fin.val heq; dsimp only at this; omega
      simp [hij, hne]

/-- Identity padding preserves the identity unitary matrix. -/
@[simp, grind =] lemma padOne_one {m N : ℕ} (h : m ≤ N) :
    padOne h (1 : unitary (CStarMatrix (Fin m) (Fin m) A)) = 1 := by
  rw [padOne, blockDiagUnitary_one_one, map_one]
/-- Identity padding is multiplicative on unitary matrices. -/
@[simp, grind =] lemma padOne_mul {m N : ℕ} (h : m ≤ N)
    (u v : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    padOne h (u * v) = padOne h u * padOne h v := by
  rw [padOne, padOne, padOne, ← map_mul, ← blockDiagUnitary_mul, mul_one]
/-- Identity padding commutes with unitary inversion. -/
@[simp, grind =] lemma padOne_inv {m N : ℕ} (h : m ≤ N)
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) : padOne h u⁻¹ = (padOne h u)⁻¹ := by
  rw [padOne, padOne, ← map_inv, ← blockDiagUnitary_inv, inv_one]
/-- Identity padding by the same size is the identity map. -/
@[simp, grind =] lemma padOne_refl {m : ℕ} (u : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    padOne (le_refl m) u = u :=
  Subtype.ext <| CStarMatrix.ext fun i j ↦ by simp [coe_padOne_apply, i.isLt, j.isLt]

/-- Composition of two identity paddings equals a single identity padding. -/
@[simp, grind =] lemma padOne_trans {m k N : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ N)
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    padOne h₂ (padOne h₁ u) = padOne (h₁.trans h₂) u := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp [coe_padOne_apply, hi, hj, lt_of_lt_of_le hi h₁, lt_of_lt_of_le hj h₁]
  · have hik : i.val < k := lt_of_lt_of_le hi h₁
    by_cases hjk : j.val < k <;> simp [coe_padOne_apply, hi, hj, hik, hjk]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hjk : j.val < k := lt_of_lt_of_le hj h₁
    by_cases hik : i.val < k
    · have hne : (⟨i.val, hik⟩ : Fin k) ≠ ⟨j.val, hjk⟩ :=
        fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      simp [coe_padOne_apply, hi, hik, hjk, hij, hne]
    · simp [coe_padOne_apply, hi, hik, hij]
  · by_cases hik : i.val < k <;> by_cases hjk : j.val < k
    · have hEq : (⟨i.val, hik⟩ : Fin k) = ⟨j.val, hjk⟩ ↔ i = j := by simp [Fin.ext_iff]
      simp [coe_padOne_apply, hi, hik, hjk, hEq]
    · have hij : i ≠ j := fun h ↦ hjk (h ▸ hik); simp [coe_padOne_apply, hi, hik, hjk, hij]
    · have hij : i ≠ j := fun h ↦ hik (h ▸ hjk); simp [coe_padOne_apply, hi, hik, hij]
    · simp [coe_padOne_apply, hi, hik]

private lemma padOne_add_right_eq_blockDiag {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    padOne (Nat.le_add_right m n) u =
      blockDiagUnitary u (1 : unitary (CStarMatrix (Fin n) (Fin n) A)) := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_); rw [coe_padOne_apply]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simp [i₁.isLt, j₁.isLt]
  · simp [i₁.isLt]
  · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · simp only [Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right m _), ↓reduceDIte,
      blockDiagUnitary_natAdd_natAdd]
    change (if Fin.natAdd m i₂ = Fin.natAdd m j₂ then (1 : A) else 0) =
      (1 : CStarMatrix (Fin n) (Fin n) A) i₂ j₂
    rw [CStarMatrix.one_apply]; simp [Fin.ext_iff]

/-- Entrywise unital $*$-algebra homomorphism $\mathrm{M}_n(\varphi)$ induced by $\varphi$. -/
def matrixMapStarAlgHom (n : ℕ) (φ : A →⋆ₐ[ℂ] B) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B where
  toFun M := M.map φ
  map_one' := by
    ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.one_apply]
    by_cases h : i = j <;> simp [h]
  map_mul' M N := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.algebraMap_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; exact φ.commutes c
    · simp [h]
  map_star' M := by ext i j; simp [CStarMatrix.star_apply, map_star]

/-- Entry formula for the induced matrix $*$-algebra homomorphism `matrixMapStarAlgHom n φ`. -/
@[simp, grind =] lemma matrixMapStarAlgHom_apply (n : ℕ) (φ : A →⋆ₐ[ℂ] B)
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    matrixMapStarAlgHom n φ M i j = φ (M i j) := rfl

/-- Entrywise unitary group homomorphism $\mathcal{U}(\mathrm{M}_n(A)) \to
\mathcal{U}(\mathrm{M}_n(B))$. -/
def mapMatrixUnitary (n : ℕ) (φ : A →⋆ₐ[ℂ] B) :
    unitary (CStarMatrix (Fin n) (Fin n) A) →* unitary (CStarMatrix (Fin n) (Fin n) B) :=
  (Unitary.map (StarMonoidHom.ofClass (matrixMapStarAlgHom n φ))).toMonoidHom

/-- Entry formula for the induced unitary matrix map `mapMatrixUnitary n φ`. -/
@[simp, grind =] lemma coe_mapMatrixUnitary_apply (n : ℕ) (φ : A →⋆ₐ[ℂ] B)
    (u : unitary (CStarMatrix (Fin n) (Fin n) A)) (i j : Fin n) :
    (mapMatrixUnitary n φ u : CStarMatrix (Fin n) (Fin n) B) i j =
      φ ((u : CStarMatrix (Fin n) (Fin n) A) i j) := rfl

/-- Entrywise mapping of unitary matrices commutes with identity padding. -/
lemma mapMatrixUnitary_padOne {m N : ℕ} (h : m ≤ N) (φ : A →⋆ₐ[ℂ] B)
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    mapMatrixUnitary N φ (padOne h u) = padOne h (mapMatrixUnitary m φ u) :=
  Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    simp only [coe_mapMatrixUnitary_apply, coe_padOne_apply]; split_ifs <;> simp

end MatrixUnitaryAlgebraic

/-! ### Stable Homotopy Equivalence and the $K_1$-Group -/

section K1GroupContinuity
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma continuous_unitary_entry {T : Type*} [TopologicalSpace T]
    {X : Type*} [CStarAlgebra X] {n : ℕ}
    {f : T → unitary (CStarMatrix (Fin n) (Fin n) X)} (hf : Continuous f) (i j : Fin n) :
    Continuous fun t ↦ (f t : CStarMatrix (Fin n) (Fin n) X) i j :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (CStarMatrix.ofMatrixL.symm.continuous.comp (continuous_subtypeVal.comp hf)))

private lemma continuous_to_unitary {T : Type*} [TopologicalSpace T]
    {X : Type*} [CStarAlgebra X] {n : ℕ}
    {f : T → unitary (CStarMatrix (Fin n) (Fin n) X)}
    (h : ∀ i j : Fin n, Continuous fun t ↦ (f t : CStarMatrix (Fin n) (Fin n) X) i j) :
    Continuous f :=
  continuous_induced_rng.mpr (CStarMatrix.ofMatrixL.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j))

/-- Continuity of identity padding `padOne h`. -/
theorem continuous_padOne {m N : ℕ} (h : m ≤ N) : Continuous (padOne (A := A) h) :=
  continuous_to_unitary fun i j ↦ by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simpa [coe_padOne_apply, hi, hj] using
        continuous_unitary_entry continuous_id ⟨i.val, hi⟩ ⟨j.val, hj⟩
    all_goals simpa [coe_padOne_apply, hi, hj] using continuous_const

/-- Continuity of block-diagonal direct sum `(u, v) ↦ u ⊕ v`. -/
theorem continuous_blockDiagUnitary (m n : ℕ) :
    Continuous (fun p : unitary (CStarMatrix (Fin m) (Fin m) A) ×
        unitary (CStarMatrix (Fin n) (Fin n) A) ↦ blockDiagUnitary p.1 p.2) :=
  continuous_to_unitary fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases
        (fun j₁ ↦ by simpa using continuous_unitary_entry continuous_fst i₁ j₁)
        (fun j₂ ↦ by simpa using continuous_const) j)
      (fun i₂ ↦ Fin.addCases
        (fun j₁ ↦ by simpa using continuous_const)
        (fun j₂ ↦ by simpa using continuous_unitary_entry continuous_snd i₂ j₂) j) i

/-- Continuity of the entrywise unitary matrix map `mapMatrixUnitary n φ`. -/
theorem continuous_mapMatrixUnitary (n : ℕ) (φ : A →⋆ₐ[ℂ] B) :
    Continuous (mapMatrixUnitary n φ) :=
  continuous_to_unitary fun i j ↦
    (map_continuous φ).comp (continuous_unitary_entry continuous_id i j)

end K1GroupContinuity

section K1GroupCore
variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Identity padding preserves membership in the identity path component $\mathcal{U}_0$. -/
theorem padOne_mem_pathComponentOne {m N : ℕ} (h : m ≤ N)
    {u : unitary (CStarMatrix (Fin m) (Fin m) A)}
    (hu : u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin m) (Fin m) A))) :
    padOne h u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin N) (Fin N) A)) := by
  change Joined 1 (padOne h u); rw [← padOne_one (A := A) h]
  exact Joined.map hu (continuous_padOne h)

private def twoByTwoIdx (m : ℕ) : Fin 2 × Fin m ≃ Fin (m + m) where
  toFun p := if p.1 = 0 then ⟨p.2.val, by omega⟩ else ⟨m + p.2.val, by omega⟩
  invFun k := if hk : k.val < m then (0, ⟨k.val, hk⟩) else (1, ⟨k.val - m, by omega⟩)
  left_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> simp [i.isLt, show ¬ (m + i.val < m) by omega]
  right_inv k := by apply Fin.ext; by_cases hk : k.val < m <;> [simp [hk]; (simp [hk]; omega)]

private def twoByTwoBlockEquiv (m : ℕ) :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (m + m)) (Fin (m + m)) A :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ A (twoByTwoIdx m))

private lemma twoByTwoBlockEquiv_diagTwo {m : ℕ}
    (u v : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    Unitary.mapStarAlgHom (twoByTwoBlockEquiv (A := A) m).toStarAlgHom (Unitary.diagTwo u v) =
      blockDiagUnitary u v := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
  change (Unitary.diagTwo u v : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin m) (Fin m) A))
      ((twoByTwoIdx m).symm i).1 ((twoByTwoIdx m).symm j).1
      ((twoByTwoIdx m).symm i).2 ((twoByTwoIdx m).symm j).2 = _
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · rw [show i = Fin.castAdd m ⟨i.val, hi⟩ from Fin.ext rfl,
      show j = Fin.castAdd m ⟨j.val, hj⟩ from Fin.ext rfl, blockDiagUnitary_castAdd_castAdd]
    simp [twoByTwoIdx, hi, hj, Unitary.diagTwo_apply_zero_zero]
  · rw [show i = Fin.castAdd m ⟨i.val, hi⟩ from Fin.ext rfl,
      show j = Fin.natAdd m ⟨j.val - m, by omega⟩ from Fin.ext (by simp; omega),
      blockDiagUnitary_castAdd_natAdd]
    simp [twoByTwoIdx, hi, Unitary.diagTwo_apply_zero_one]
  · rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ from Fin.ext (by simp; omega),
      show j = Fin.castAdd m ⟨j.val, hj⟩ from Fin.ext rfl, blockDiagUnitary_natAdd_castAdd]
    simp [twoByTwoIdx, hj, Unitary.diagTwo_apply_one_zero]
  · rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ from Fin.ext (by simp; omega),
      show j = Fin.natAdd m ⟨j.val - m, by omega⟩ from Fin.ext (by simp; omega),
      blockDiagUnitary_natAdd_natAdd]
    simp [twoByTwoIdx, Unitary.diagTwo_apply_one_one]

private lemma blockDiagUnitary_mul_one_comm_mem_pathComponentOne {m : ℕ}
    (u v : unitary (CStarMatrix (Fin m) (Fin m) A)) :
    blockDiagUnitary (u * v) 1 * (blockDiagUnitary (v * u) 1)⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin (m + m)) (Fin (m + m)) A)) := by
  have hmk := QuotientGroup.eq.mp (Unitary.mk_diagTwo_mul_one_comm u v)
  have hinv : Unitary.diagTwo (u * v) 1 * (Unitary.diagTwo (v * u) 1)⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2)
        (CStarMatrix (Fin m) (Fin m) A))) := by
    have h1 := Subgroup.inv_mem _ hmk
    rw [show ((Unitary.diagTwo (u * v) 1)⁻¹ * Unitary.diagTwo (v * u) 1)⁻¹ =
      (Unitary.diagTwo (v * u) 1)⁻¹ * Unitary.diagTwo (u * v) 1 by group] at h1
    simpa [mul_assoc] using (Subgroup.Normal.pathComponentOne _).conj_mem _ h1
      (Unitary.diagTwo (u * v) 1)
  have hmap := Unitary.mapStarAlgHom_mem_pathComponentOne
    (twoByTwoBlockEquiv (A := A) m).toStarAlgHom hinv
  rwa [map_mul, map_inv, twoByTwoBlockEquiv_diagTwo, twoByTwoBlockEquiv_diagTwo] at hmap

/-- Stable homotopy relation on dimension-indexed matrix unitaries. -/
def StablyHomotopic (U V : MatrixUnitary A) : Prop :=
  ∃ (N : ℕ) (hm : U.size ≤ N) (hn : V.size ≤ N),
    padOne hm U.val * (padOne hn V.val)⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin N) (Fin N) A))

/-- Definitional unfolding of `StablyHomotopic`. -/
lemma stablyHomotopic_def (U V : MatrixUnitary A) :
    StablyHomotopic U V =
      ∃ (N : ℕ) (hm : U.size ≤ N) (hn : V.size ≤ N),
        padOne hm U.val * (padOne hn V.val)⁻¹ ∈
          Subgroup.pathComponentOne (unitary (CStarMatrix (Fin N) (Fin N) A)) := rfl

/-- Characterization of `StablyHomotopic` via stabilized path-component membership. -/
@[grind =] lemma stablyHomotopic_iff (U V : MatrixUnitary A) :
    StablyHomotopic U V ↔
      ∃ (N : ℕ) (hm : U.size ≤ N) (hn : V.size ≤ N),
        padOne hm U.val * (padOne hn V.val)⁻¹ ∈
          Subgroup.pathComponentOne (unitary (CStarMatrix (Fin N) (Fin N) A)) := Iff.rfl

/-- Reflexivity of stable homotopy on matrix unitaries. -/
theorem StablyHomotopic.refl (U : MatrixUnitary A) : StablyHomotopic U U :=
  ⟨U.size, le_refl _, le_refl _, by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩
/-- Symmetry of stable homotopy on matrix unitaries. -/
theorem StablyHomotopic.symm {U V : MatrixUnitary A} (h : StablyHomotopic U V) :
    StablyHomotopic V U := by
  rcases h with ⟨N, hm, hn, hmem⟩
  exact ⟨N, hn, hm, by simpa [mul_inv_rev] using Subgroup.inv_mem _ hmem⟩
/-- Transitivity of stable homotopy on matrix unitaries. -/
theorem StablyHomotopic.trans {U V W : MatrixUnitary A}
    (h₁ : StablyHomotopic U V) (h₂ : StablyHomotopic V W) : StablyHomotopic U W := by
  rcases h₁ with ⟨N₁, hm₁, hn₁, hmem₁⟩; rcases h₂ with ⟨N₂, hn₂, hp₂, hmem₂⟩
  have hp1 := padOne_mem_pathComponentOne (le_max_left N₁ N₂) hmem₁
  have hp2 := padOne_mem_pathComponentOne (le_max_right N₁ N₂) hmem₂
  rw [padOne_mul, padOne_inv, padOne_trans, padOne_trans] at hp1 hp2
  exact ⟨max N₁ N₂, hm₁.trans (le_max_left N₁ N₂), hp₂.trans (le_max_right N₁ N₂),
    by simpa [mul_assoc] using Subgroup.mul_mem _ hp1 hp2⟩

/-- Congruence of stabilized unitary multiplication with respect to `StablyHomotopic`. -/
lemma stablyHomotopic_mul_congr {U₁ U₂ V₁ V₂ : MatrixUnitary A}
    (hU : StablyHomotopic U₁ U₂) (hV : StablyHomotopic V₁ V₂) :
    StablyHomotopic
      ⟨max U₁.size V₁.size,
        padOne (le_max_left _ _) U₁.val * padOne (le_max_right _ _) V₁.val⟩
      ⟨max U₂.size V₂.size,
        padOne (le_max_left _ _) U₂.val * padOne (le_max_right _ _) V₂.val⟩ := by
  rcases hU with ⟨M, hm₁, hm₂, hUm⟩; rcases hV with ⟨N, hn₁, hn₂, hVn⟩
  have hUL := padOne_mem_pathComponentOne (le_max_left M N) hUm
  have hVL := padOne_mem_pathComponentOne (le_max_right M N) hVn
  rw [padOne_mul, padOne_inv, padOne_trans, padOne_trans] at hUL hVL
  refine ⟨max M N, max_le (hm₁.trans (le_max_left M N)) (hn₁.trans (le_max_right M N)),
    max_le (hm₂.trans (le_max_left M N)) (hn₂.trans (le_max_right M N)), ?_⟩
  rw [padOne_mul, padOne_mul, padOne_trans, padOne_trans, padOne_trans, padOne_trans]
  let u₁ := padOne (hm₁.trans (le_max_left M N)) U₁.val
  let u₂ := padOne (hm₂.trans (le_max_left M N)) U₂.val
  let v₁ := padOne (hn₁.trans (le_max_right M N)) V₁.val
  let v₂ := padOne (hn₂.trans (le_max_right M N)) V₂.val
  rw [show (u₁ * v₁) * (u₂ * v₂)⁻¹ = (u₁ * u₂⁻¹) * (u₂ * (v₁ * v₂⁻¹) * u₂⁻¹) by group]
  exact Subgroup.mul_mem _ hUL ((Subgroup.Normal.pathComponentOne _).conj_mem _ hVL u₂)

/-- Congruence of unitary inversion with respect to `StablyHomotopic`. -/
lemma stablyHomotopic_inv_congr {U V : MatrixUnitary A} (h : StablyHomotopic U V) :
    StablyHomotopic ⟨U.size, U.val⁻¹⟩ ⟨V.size, V.val⁻¹⟩ := by
  rcases h with ⟨N, hm, hn, hmem⟩
  refine ⟨N, hm, hn, ?_⟩; rw [padOne_inv, padOne_inv, inv_inv]
  simpa [mul_inv_rev, mul_assoc] using
    (Subgroup.Normal.pathComponentOne _).conj_mem _ (Subgroup.inv_mem _ hmem) (padOne hm U.val)⁻¹

variable (A) in
/-- Setoid of dimension-indexed matrix unitaries modulo stable homotopy. -/
def matrixUnitarySetoid : Setoid (MatrixUnitary A) where
  r := StablyHomotopic
  iseqv := ⟨StablyHomotopic.refl, StablyHomotopic.symm, StablyHomotopic.trans⟩

variable (A) in
/-- The stabilized topological $K_1$-group $K_1(A)$ of a unital complex $C^*$-algebra $A$. -/
def K1Group : Type _ := Quotient (matrixUnitarySetoid A)

/-- Definitional unfolding of `K1Group A` as a quotient by `matrixUnitarySetoid A`. -/
lemma k1Group_def : K1Group A = Quotient (matrixUnitarySetoid A) := rfl

/-- Canonical $K_1$-class $[u]_1 \in K_1(A)$ of $u \in \mathcal{U}(\mathrm{M}_n(A))$. -/
def k1OfUnitary {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) A)) : K1Group A :=
  Quotient.mk (matrixUnitarySetoid A) ⟨n, u⟩

/-- Level-$1$ $K_1$-class $[u]_1 \in K_1(A)$ of $u \in \mathcal{U}(A)$. -/
def k1OfLevelOne (u : unitary A) : K1Group A := k1OfUnitary (ofLevelOneUnitary u)

/-- Two matrix unitaries have equal $K_1$-classes iff they are stably homotopic. -/
lemma k1OfUnitary_eq_k1OfUnitary_iff {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary u = k1OfUnitary v ↔ StablyHomotopic ⟨m, u⟩ ⟨n, v⟩ := Quotient.eq

/-- Induction principle on `K1Group A` reducing goals to representatives `k1OfUnitary u`. -/
@[elab_as_elim] lemma K1Group.ind {motive : K1Group A → Prop}
    (h : ∀ {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) A)), motive (k1OfUnitary u))
    (x : K1Group A) : motive x := Quotient.inductionOn x fun ⟨_, u⟩ ↦ h u

/-- Zero element of `K1Group A`, represented by the $0 \times 0$ identity unitary. -/
instance K1Group.instZero : Zero (K1Group A) :=
  ⟨k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) A))⟩
/-- Addition on `K1Group A`, induced by padded multiplication of matrix unitaries. -/
instance K1Group.instAdd : Add (K1Group A) :=
  ⟨Quotient.lift₂
    (fun U V : MatrixUnitary A ↦
      k1OfUnitary (padOne (le_max_left U.size V.size) U.val *
        padOne (le_max_right U.size V.size) V.val))
    (fun _ _ _ _ hU hV ↦ Quotient.sound (stablyHomotopic_mul_congr hU hV))⟩
/-- Negation on `K1Group A`, induced by inversion of matrix unitaries. -/
instance K1Group.instNeg : Neg (K1Group A) :=
  ⟨Quotient.lift (fun U : MatrixUnitary A ↦ k1OfUnitary U.val⁻¹)
    (fun _ _ h ↦ Quotient.sound (stablyHomotopic_inv_congr h))⟩

/-- Additive commutative group structure on `K1Group A`. -/
instance K1Group.instAddCommGroup : AddCommGroup (K1Group A) where
  zero_add x := Quotient.inductionOn x fun ⟨n, u⟩ ↦ Quotient.sound <|
    ⟨max 0 n, le_refl _, le_max_right 0 n, by
      rw [padOne_refl, padOne_one, one_mul, mul_inv_cancel]; exact Subgroup.one_mem _⟩
  add_zero x := Quotient.inductionOn x fun ⟨n, u⟩ ↦ Quotient.sound <|
    ⟨max n 0, le_refl _, le_max_left n 0, by
      rw [padOne_refl, padOne_one, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _⟩
  add_assoc x y z := Quotient.inductionOn₃ x y z fun ⟨m, u⟩ ⟨n, v⟩ ⟨r, w⟩ ↦ Quotient.sound <| by
    let N := max (max m n) r
    refine ⟨N, le_refl N, by dsimp only; omega, ?_⟩
    simp only [padOne_mul, padOne_trans]
    have h1 : padOne (m := m) (N := N) (by omega) u * padOne (m := n) (N := N) (by omega) v *
        padOne (m := r) (N := N) (by omega) w *
        (padOne (m := m) (N := N) (by omega) u *
          (padOne (m := n) (N := N) (by omega) v *
            padOne (m := r) (N := N) (by omega) w))⁻¹ = 1 := by group
    rw [h1]; exact Subgroup.one_mem _
  add_comm x y := Quotient.inductionOn₂ x y fun ⟨m, u⟩ ⟨n, v⟩ ↦ Quotient.sound <| by
    let N := max m n
    let u' := padOne (le_max_left m n) u; let v' := padOne (le_max_right m n) v
    refine ⟨N + N, Nat.le_add_right N N, (le_of_eq (max_comm n m)).trans (Nat.le_add_right N N), ?_⟩
    rw [padOne_add_right_eq_blockDiag, padOne_mul, padOne_trans, padOne_trans,
      ← padOne_trans (le_max_right m n) (Nat.le_add_right N N) v,
      ← padOne_trans (le_max_left m n) (Nat.le_add_right N N) u,
      ← padOne_mul, padOne_add_right_eq_blockDiag]
    exact blockDiagUnitary_mul_one_comm_mem_pathComponentOne u' v'
  neg_add_cancel x := Quotient.inductionOn x fun ⟨m, u⟩ ↦ Quotient.sound <|
    ⟨m, le_of_eq (max_self m), Nat.zero_le m, by
      rw [padOne_mul, padOne_trans, padOne_trans, padOne_refl, padOne_refl, padOne_one, inv_one,
        mul_one, inv_mul_cancel]; exact Subgroup.one_mem _⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The $n \times n$ identity unitary matrix represents $0 \in K_1(A)$. -/
@[simp, grind =] lemma k1OfUnitary_one (n : ℕ) :
    k1OfUnitary (1 : unitary (CStarMatrix (Fin n) (Fin n) A)) = 0 :=
  Quotient.sound ⟨n, le_refl n, Nat.zero_le n, by
    rw [padOne_one, padOne_one, inv_one, mul_one]; exact Subgroup.one_mem _⟩
/-- The level-$1$ identity unitary represents $0 \in K_1(A)$. -/
@[simp, grind =] lemma k1OfLevelOne_one : k1OfLevelOne (1 : unitary A) = 0 := by
  have h : ofLevelOneUnitary (1 : unitary A) = 1 := Subtype.ext <| CStarMatrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [k1OfLevelOne, h, k1OfUnitary_one]
/-- Identity padding does not change the $K_1$-class of a matrix unitary. -/
@[simp, grind =] lemma k1OfUnitary_padOne {m N : ℕ} (h : m ≤ N)
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) : k1OfUnitary (padOne h u) = k1OfUnitary u :=
  Quotient.sound ⟨N, le_refl N, h, by rw [padOne_refl, mul_inv_cancel]; exact Subgroup.one_mem _⟩
/-- Unitary inversion negates the $K_1$-class: $[u^{-1}]_1 = -[u]_1$. -/
@[simp, grind =] lemma k1OfUnitary_inv {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary u⁻¹ = -k1OfUnitary u := rfl
/-- Taking the adjoint of a matrix unitary negates its $K_1$-class: $[u^*]_1 = -[u]_1$. -/
@[simp, grind =] lemma k1OfUnitary_star {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary (star u) = -k1OfUnitary u := by rw [Unitary.star_eq_inv, k1OfUnitary_inv]

/-- Multiplicativity of the $K_1$ class at fixed matrix size: $[u v]_1 = [u]_1 + [v]_1$. -/
@[simp, grind =] theorem k1OfUnitary_mul {n : ℕ}
    (u v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary (u * v) = k1OfUnitary u + k1OfUnitary v := by
  symm; refine Quotient.sound ⟨n, le_of_eq (max_self n), le_refl n, ?_⟩
  rw [padOne_mul, padOne_trans, padOne_trans, padOne_refl, padOne_refl, padOne_refl, mul_inv_cancel]
  exact Subgroup.one_mem _

/-- Permutation reindexing preserves $K_1$ classes via unitary conjugation in $\mathrm{M}_n(A)$. -/
lemma k1OfUnitary_reindex {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary (reindexUnitary σ u) = k1OfUnitary u := by
  let P : unitary (CStarMatrix (Fin n) (Fin n) A) :=
    ⟨CStarMatrix.ofMatrix (fun i j ↦ if i = σ j then (1 : A) else 0), by
      rw [Unitary.mem_iff]
      refine ⟨CStarMatrix.ext fun i j ↦ ?_, CStarMatrix.ext fun i j ↦ ?_⟩
      · change (∑ k, star (if k = σ i then (1 : A) else 0) * (if k = σ j then (1 : A) else 0)) =
          (1 : CStarMatrix (Fin n) (Fin n) A) i j
        rw [Finset.sum_eq_single (σ i)]
        · simp only [↓reduceIte, star_one, one_mul, CStarMatrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, σ.injective.ne hij]
        · intro k _ hki; rw [ite_eq_right_iff.mpr fun h ↦ (hki h).elim, star_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · change (∑ k, (if i = σ k then (1 : A) else 0) * star (if j = σ k then (1 : A) else 0)) =
          (1 : CStarMatrix (Fin n) (Fin n) A) i j
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, CStarMatrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · intro k _ hki
          rw [ite_eq_right_iff.mpr fun h ↦ (hki (by rw [h, Equiv.symm_apply_apply])).elim,
            zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
  have hconj : reindexUnitary σ u = P * u * P⁻¹ := by
    refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_); rw [coe_reindexUnitary_apply]
    change _ = ∑ b, (∑ a, (if i = σ a then (1 : A) else 0) *
      (u : CStarMatrix (Fin n) (Fin n) A) a b) * star (if j = σ b then (1 : A) else 0)
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro a _ ha
        rw [ite_eq_right_iff.mpr fun h ↦ (ha (by rw [h, Equiv.symm_apply_apply])).elim, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      rw [ite_eq_right_iff.mpr fun h ↦ (hb (by rw [h, Equiv.symm_apply_apply])).elim,
        star_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hconj, k1OfUnitary_mul, k1OfUnitary_mul, k1OfUnitary_inv, add_comm, ← add_assoc,
    neg_add_cancel, zero_add]

/-- Additivity of $K_1$ under block-diagonal direct sums: $[u \oplus v]_1 = [u]_1 + [v]_1$. -/
@[simp, grind =] theorem k1OfUnitary_blockDiag {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) A)) (v : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    k1OfUnitary (blockDiagUnitary u v) = k1OfUnitary u + k1OfUnitary v := by
  have hfac : blockDiagUnitary u v = blockDiagUnitary u 1 * blockDiagUnitary 1 v := by
    rw [← blockDiagUnitary_mul, mul_one, one_mul]
  rw [hfac, k1OfUnitary_mul, ← padOne_add_right_eq_blockDiag, k1OfUnitary_padOne]
  let σ : Equiv.Perm (Fin (m + n)) :=
    { toFun := fun k ↦ if hk : k.val < m then ⟨n + k.val, by omega⟩ else ⟨k.val - m, by omega⟩
      invFun := fun k ↦ if hk : k.val < n then ⟨m + k.val, by omega⟩ else ⟨k.val - n, by omega⟩
      left_inv := fun k ↦ by
        apply Fin.ext; by_cases hk : k.val < m
        · simp [hk, show ¬ (n + k.val < n) by omega]
        · simp [hk, show k.val - m < n by omega]; omega
      right_inv := fun k ↦ by
        apply Fin.ext; by_cases hk : k.val < n
        · simp [hk, show ¬ (m + k.val < m) by omega]
        · simp [hk, show k.val - n < m by omega]; omega }
  have hright : reindexUnitary σ
      (blockDiagUnitary (1 : unitary (CStarMatrix (Fin m) (Fin m) A)) v) =
      padOne (Nat.le_add_left n m) v := by
    refine Subtype.ext (CStarMatrix.ext fun x y ↦ ?_)
    rw [coe_reindexUnitary_apply, coe_padOne_apply]
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · rw [show σ.symm x = Fin.natAdd m ⟨x.val, hx⟩ from Fin.ext (by simp [σ, hx]),
        show σ.symm y = Fin.natAdd m ⟨y.val, hy⟩ from Fin.ext (by simp [σ, hy]),
        blockDiagUnitary_natAdd_natAdd]; simp [hx, hy]
    · rw [show σ.symm x = Fin.natAdd m ⟨x.val, hx⟩ from Fin.ext (by simp [σ, hx]),
        show σ.symm y = Fin.castAdd n ⟨y.val - n, by omega⟩ from Fin.ext (by simp [σ, hy]),
        blockDiagUnitary_natAdd_castAdd]; simp [hx, hy]
    · have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      rw [show σ.symm x = Fin.castAdd n ⟨x.val - n, by omega⟩ from Fin.ext (by simp [σ, hx]),
        show σ.symm y = Fin.natAdd m ⟨y.val, hy⟩ from Fin.ext (by simp [σ, hy]),
        blockDiagUnitary_castAdd_natAdd]; simp [hx, hne]
    · rw [show σ.symm x = Fin.castAdd n ⟨x.val - n, by omega⟩ from Fin.ext (by simp [σ, hx]),
        show σ.symm y = Fin.castAdd n ⟨y.val - n, by omega⟩ from Fin.ext (by simp [σ, hy]),
        blockDiagUnitary_castAdd_castAdd]; simp only [hx, ↓reduceDIte]
      change (1 : CStarMatrix (Fin m) (Fin m) A) _ _ = if x = y then 1 else 0
      rw [CStarMatrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (⟨x.val - n, by omega⟩ : Fin m) ≠ ⟨y.val - n, by omega⟩ := fun h ↦ hxy <|
          Fin.ext <| by have := congrArg Fin.val h; dsimp only at this; omega
        simp [hxy, hne]
  rw [← k1OfUnitary_reindex σ, hright, k1OfUnitary_padOne]

/-- Multiplicativity of level-$1$ $K_1$-classes: $[u v]_1 = [u]_1 + [v]_1$. -/
@[simp, grind =] lemma k1OfLevelOne_mul (u v : unitary A) :
    k1OfLevelOne (u * v) = k1OfLevelOne u + k1OfLevelOne v := by
  have h : ofLevelOneUnitary (u * v) = ofLevelOneUnitary u * ofLevelOneUnitary v :=
    Subtype.ext <| CStarMatrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [CStarMatrix.mul_apply]
  rw [k1OfLevelOne, k1OfLevelOne, k1OfLevelOne, h, k1OfUnitary_mul]

/-- Inversion of a level-$1$ unitary negates its $K_1$-class: $[u^{-1}]_1 = -[u]_1$. -/
@[simp, grind =] lemma k1OfLevelOne_inv (u : unitary A) : k1OfLevelOne u⁻¹ = -k1OfLevelOne u := by
  have h : ofLevelOneUnitary u⁻¹ = (ofLevelOneUnitary u)⁻¹ :=
    Subtype.ext <| CStarMatrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
        ← Unitary.star_eq_inv, ← Unitary.star_eq_inv]
      simp [CStarMatrix.star_apply]
  rw [k1OfLevelOne, k1OfLevelOne, h, k1OfUnitary_inv]

/-- Any matrix unitary in $\mathcal{U}_0(\mathrm{M}_n(A))$ represents $0 \in K_1(A)$. -/
theorem k1OfUnitary_eq_zero_of_mem_pathComponentOne {n : ℕ}
    {u : unitary (CStarMatrix (Fin n) (Fin n) A)}
    (hu : u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) A))) :
    k1OfUnitary u = 0 :=
  Quotient.sound ⟨n, le_refl n, Nat.zero_le n, by simpa [padOne_refl, padOne_one] using hu⟩

/-! ### Functoriality and Homotopy Invariance of $K_1$ -/

/-- Entrywise mapping preserves membership in the identity path component $\mathcal{U}_0$. -/
lemma mapMatrixUnitary_mem_pathComponentOne (n : ℕ) (φ : A →⋆ₐ[ℂ] B)
    {u : unitary (CStarMatrix (Fin n) (Fin n) A)}
    (hu : u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) A))) :
    mapMatrixUnitary n φ u ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) B)) := by
  change Joined 1 (mapMatrixUnitary n φ u); rw [← map_one (mapMatrixUnitary n φ)]
  exact Joined.map hu (continuous_mapMatrixUnitary n φ)

namespace K1Group

/-- Functorial group homomorphism $K_1(\varphi) : K_1(A) \to_+ K_1(B)$. -/
def map (φ : A →⋆ₐ[ℂ] B) : K1Group A →+ K1Group B where
  toFun := Quotient.lift
    (fun U : MatrixUnitary A ↦ k1OfUnitary (mapMatrixUnitary U.size φ U.val))
    (fun _ _ ⟨N, hm, hn, hmem⟩ ↦ Quotient.sound ⟨N, hm, hn, by
      have h := mapMatrixUnitary_mem_pathComponentOne N φ hmem
      rwa [map_mul, map_inv, mapMatrixUnitary_padOne, mapMatrixUnitary_padOne] at h⟩)
  map_zero' := by
    change k1OfUnitary (mapMatrixUnitary 0 φ 1) = 0; rw [map_one, k1OfUnitary_one]
  map_add' x y := Quotient.inductionOn₂ x y fun ⟨m, u⟩ ⟨n, v⟩ ↦ by
    change k1OfUnitary (mapMatrixUnitary (max m n) φ
        (padOne (le_max_left m n) u * padOne (le_max_right m n) v)) =
      k1OfUnitary (mapMatrixUnitary m φ u) + k1OfUnitary (mapMatrixUnitary n φ v)
    rw [map_mul, mapMatrixUnitary_padOne, mapMatrixUnitary_padOne, k1OfUnitary_mul,
      k1OfUnitary_padOne, k1OfUnitary_padOne]

/-- Action of `K1Group.map φ` on a matrix unitary class `[u]_1`. -/
@[simp, grind =] lemma map_k1OfUnitary (φ : A →⋆ₐ[ℂ] B) {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) A)) :
    map φ (k1OfUnitary u) = k1OfUnitary (mapMatrixUnitary n φ u) := rfl
/-- Action of `K1Group.map φ` on a level-$1$ unitary class `k1OfLevelOne u`. -/
@[simp, grind =] lemma map_k1OfLevelOne (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    map φ (k1OfLevelOne u) = k1OfLevelOne (Unitary.mapStarAlgHom φ u) := by
  rw [k1OfLevelOne, k1OfLevelOne, map_k1OfUnitary]
  exact congrArg k1OfUnitary (Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl))
/-- Functoriality on identities: $K_1(\mathrm{id}_A) = \mathrm{id}_{K_1(A)}$. -/
@[simp, grind =] theorem map_id : map (StarAlgHom.id ℂ A) = AddMonoidHom.id (K1Group A) :=
  AddMonoidHom.ext <| K1Group.ind fun _ ↦
    congrArg k1OfUnitary (Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl))
/-- Functoriality on compositions: $K_1(\psi \circ \varphi) = K_1(\psi) \circ K_1(\varphi)$. -/
@[simp, grind =] theorem map_comp (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  AddMonoidHom.ext <| K1Group.ind fun _ ↦
    congrArg k1OfUnitary (Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl))

/-- Additive group isomorphism $K_1(A) \simeq_+ K_1(B)$ induced by $e : A \simeq_{\star a} B$. -/
def congr (e : A ≃⋆ₐ[ℂ] B) : K1Group A ≃+ K1Group B where
  toFun := map e.toStarAlgHom
  invFun := map e.symm.toStarAlgHom
  left_inv x := by
    have h := DFunLike.congr_fun (map_comp e.symm.toStarAlgHom e.toStarAlgHom) x
    rw [show e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A by ext; simp, map_id] at h
    exact h.symm
  right_inv y := by
    have h := DFunLike.congr_fun (map_comp e.toStarAlgHom e.symm.toStarAlgHom) y
    rw [show e.toStarAlgHom.comp e.symm.toStarAlgHom = StarAlgHom.id ℂ B by ext; simp, map_id] at h
    exact h.symm
  map_add' := (map e.toStarAlgHom).map_add'

/-- Underlying function formula for `K1Group.congr e`. -/
@[simp, grind =] lemma congr_apply (e : A ≃⋆ₐ[ℂ] B) (x : K1Group A) :
    congr e x = map e.toStarAlgHom x := rfl
/-- Inverse function formula for `(K1Group.congr e).symm`. -/
@[simp, grind =] lemma congr_symm_apply (e : A ≃⋆ₐ[ℂ] B) (y : K1Group B) :
    (congr e).symm y = map e.symm.toStarAlgHom y := rfl
/-- Coercion of `K1Group.congr e` to an `AddMonoidHom` equals `K1Group.map e.toStarAlgHom`. -/
@[simp] lemma congr_toAddMonoidHom (e : A ≃⋆ₐ[ℂ] B) :
    (congr e : K1Group A →+ K1Group B) = map e.toStarAlgHom := rfl
/-- The $K_1$-isomorphism induced by the identity $*$-isomorphism is the identity. -/
@[simp] lemma congr_refl :
    congr (StarAlgEquiv.refl (R := ℂ) (A := A)) = AddEquiv.refl (K1Group A) :=
  AddEquiv.ext fun x ↦ DFunLike.congr_fun map_id x
/-- `K1Group.congr` commutes with inversion of $*$-algebra isomorphisms. -/
@[simp] lemma congr_symm (e : A ≃⋆ₐ[ℂ] B) : congr e.symm = (congr e).symm := rfl
/-- `K1Group.congr` preserves composition of $*$-algebra isomorphisms. -/
@[simp] lemma congr_trans (e₁ : A ≃⋆ₐ[ℂ] B) (e₂ : B ≃⋆ₐ[ℂ] C) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  AddEquiv.ext fun x ↦ DFunLike.congr_fun (map_comp e₂.toStarAlgHom e₁.toStarAlgHom) x

/-- **Homotopy invariance of $K_1$**: pointwise norm-continuous paths induce identical $K_1$ maps.
-/
theorem map_eq_of_homotopy {φ : unitInterval → (A →⋆ₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ φ t a) : map (φ 0) = map (φ 1) := by
  refine AddMonoidHom.ext (K1Group.ind fun {n} u ↦ ?_)
  rw [map_k1OfUnitary, map_k1OfUnitary]
  have hcomp := Unitary.componentGroupMap_eq_of_homotopy
    (φ := fun t ↦ matrixMapStarAlgHom n (φ t))
    (fun M ↦ CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hcont (M i j)))
  have hmk := DFunLike.congr_fun hcomp (QuotientGroup.mk u)
  rw [Unitary.componentGroupMap_mk, Unitary.componentGroupMap_mk, QuotientGroup.eq] at hmk
  have h01 : (mapMatrixUnitary n (φ 0) u)⁻¹ * mapMatrixUnitary n (φ 1) u ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) B)) := hmk
  have hmem : mapMatrixUnitary n (φ 0) u * (mapMatrixUnitary n (φ 1) u)⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) B)) := by
    have h1 := Subgroup.inv_mem _ h01
    rw [show ((mapMatrixUnitary n (φ 0) u)⁻¹ * mapMatrixUnitary n (φ 1) u)⁻¹ =
      (mapMatrixUnitary n (φ 1) u)⁻¹ * mapMatrixUnitary n (φ 0) u by group] at h1
    simpa [mul_assoc] using (Subgroup.Normal.pathComponentOne _).conj_mem _ h1
      (mapMatrixUnitary n (φ 0) u)
  exact Quotient.sound ⟨n, le_refl n, le_refl n, by rwa [padOne_refl, padOne_refl]⟩

end K1Group
end K1GroupCore

/-! ### Homotopy of $*$-Homomorphisms and Unital Homotopy Equivalence -/

private def glueInterval {α : Type*} (f₁ f₂ : unitInterval → α) (t : unitInterval) : α :=
  if _ : (t : ℝ) ≤
      1 / 2 then f₁ ⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩
  else f₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
private lemma glueInterval_zero {α : Type*} (f₁ f₂ : unitInterval → α) :
    glueInterval f₁ f₂ 0 = f₁ 0 := by
  dsimp only [glueInterval]; split_ifs with h
  · congr 1; ext; norm_num
  · exfalso; exact h (by norm_num)
private lemma glueInterval_one {α : Type*} (f₁ f₂ : unitInterval → α) :
    glueInterval f₁ f₂ 1 = f₂ 1 := by
  dsimp only [glueInterval]; split_ifs with h
  · exfalso; norm_num at h
  · congr 1; ext; norm_num
private lemma continuous_glueInterval {X : Type*} [TopologicalSpace X]
    {f₁ f₂ : unitInterval → X} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hmid : f₁ 1 = f₂ 0) :
    Continuous (glueInterval f₁ f₂) := by
  let p₁ : Path (f₁ 0) (f₁ 1) := ⟨⟨f₁, h₁⟩, rfl, rfl⟩
  let p₂ : Path (f₁ 1) (f₂ 1) := ⟨⟨f₂, h₂⟩, hmid.symm, rfl⟩
  have heq : glueInterval f₁ f₂ = ⇑(p₁.trans p₂) := funext fun t ↦ by
    rw [Path.trans_apply]; dsimp only [glueInterval, p₁, p₂]; split_ifs <;> rfl
  rw [heq]; exact (p₁.trans p₂).continuous

section HomotopyDefs
variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- Pointwise norm-continuous homotopy between unital $*$-homomorphisms $A \to^{\star}_1 B$. -/
def HomotopicStarAlgHom (φ₀ φ₁ : A →⋆ₐ[ℂ] B) : Prop :=
  ∃ H : unitInterval → (A →⋆ₐ[ℂ] B), (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁
/-- Definitional unfolding of `HomotopicStarAlgHom`. -/
lemma homotopicStarAlgHom_def (φ₀ φ₁ : A →⋆ₐ[ℂ] B) :
    HomotopicStarAlgHom φ₀ φ₁ =
      ∃ H : unitInterval → (A →⋆ₐ[ℂ] B),
        (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁ := rfl
/-- Characterization of `HomotopicStarAlgHom` as a pointwise continuous path. -/
@[grind =] lemma homotopicStarAlgHom_iff (φ₀ φ₁ : A →⋆ₐ[ℂ] B) :
    HomotopicStarAlgHom φ₀ φ₁ ↔
      ∃ H : unitInterval → (A →⋆ₐ[ℂ] B),
        (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁ := Iff.rfl

/-- Reflexivity of homotopy between unital $*$-homomorphisms. -/
theorem HomotopicStarAlgHom.refl (φ : A →⋆ₐ[ℂ] B) : HomotopicStarAlgHom φ φ :=
  ⟨fun _ ↦ φ, fun _ ↦ continuous_const, rfl, rfl⟩
/-- Symmetry of homotopy between unital $*$-homomorphisms. -/
theorem HomotopicStarAlgHom.symm {φ₀ φ₁ : A →⋆ₐ[ℂ] B} (h : HomotopicStarAlgHom φ₀ φ₁) :
    HomotopicStarAlgHom φ₁ φ₀ := by
  rcases h with ⟨H, hc, h0, h1⟩
  exact ⟨fun t ↦ H (unitInterval.symm t), fun a ↦ (hc a).comp unitInterval.continuous_symm,
    by simpa using h1, by simpa using h0⟩
/-- Transitivity of homotopy between unital $*$-homomorphisms. -/
theorem HomotopicStarAlgHom.trans {φ₀ φ₁ φ₂ : A →⋆ₐ[ℂ] B}
    (h₁ : HomotopicStarAlgHom φ₀ φ₁) (h₂ : HomotopicStarAlgHom φ₁ φ₂) :
    HomotopicStarAlgHom φ₀ φ₂ := by
  rcases h₁ with ⟨H₁, hc₁, h10, h11⟩; rcases h₂ with ⟨H₂, hc₂, h20, h21⟩
  refine ⟨glueInterval H₁ H₂, fun a ↦ ?_, by rw [glueInterval_zero, h10],
    by rw [glueInterval_one, h21]⟩
  have heq : (fun t ↦ glueInterval H₁ H₂ t a) = glueInterval (fun t ↦ H₁ t a) (fun t ↦ H₂ t a) :=
    funext fun t ↦ by dsimp only [glueInterval]; split_ifs <;> rfl
  rw [heq]; exact continuous_glueInterval (hc₁ a) (hc₂ a) (by rw [h11, h20])
/-- Post-composition preserves homotopy of unital $*$-homomorphisms. -/
theorem HomotopicStarAlgHom.comp_left {φ₀ φ₁ : A →⋆ₐ[ℂ] B} (ψ : B →⋆ₐ[ℂ] C)
    (h : HomotopicStarAlgHom φ₀ φ₁) : HomotopicStarAlgHom (ψ.comp φ₀) (ψ.comp φ₁) := by
  rcases h with ⟨H, hc, rfl, rfl⟩
  exact ⟨fun t ↦ ψ.comp (H t), fun a ↦ (map_continuous ψ).comp (hc a), rfl, rfl⟩
/-- Pre-composition preserves homotopy of unital $*$-homomorphisms. -/
theorem HomotopicStarAlgHom.comp_right {ψ₀ ψ₁ : B →⋆ₐ[ℂ] C} (φ : A →⋆ₐ[ℂ] B)
    (h : HomotopicStarAlgHom ψ₀ ψ₁) : HomotopicStarAlgHom (ψ₀.comp φ) (ψ₁.comp φ) := by
  rcases h with ⟨G, hc, rfl, rfl⟩; exact ⟨fun t ↦ (G t).comp φ, fun a ↦ hc (φ a), rfl, rfl⟩
/-- Composition of homotopic unital $*$-homomorphisms is homotopic. -/
theorem HomotopicStarAlgHom.comp {ψ₀ ψ₁ : B →⋆ₐ[ℂ] C} {φ₀ φ₁ : A →⋆ₐ[ℂ] B}
    (hψ : HomotopicStarAlgHom ψ₀ ψ₁) (hφ : HomotopicStarAlgHom φ₀ φ₁) :
    HomotopicStarAlgHom (ψ₀.comp φ₀) (ψ₁.comp φ₁) := (hφ.comp_left ψ₀).trans (hψ.comp_right φ₁)

/-- A unital $*$-homomorphism $f : A \to^{\star}_1 B$ admitting a homotopy inverse $g$. -/
def IsUnitalHomotopyEquiv (f : A →⋆ₐ[ℂ] B) : Prop :=
  ∃ g : B →⋆ₐ[ℂ] A,
    HomotopicStarAlgHom (g.comp f) (StarAlgHom.id ℂ A) ∧
    HomotopicStarAlgHom (f.comp g) (StarAlgHom.id ℂ B)
/-- Definitional unfolding of `IsUnitalHomotopyEquiv`. -/
lemma isUnitalHomotopyEquiv_def (f : A →⋆ₐ[ℂ] B) :
    IsUnitalHomotopyEquiv f =
      ∃ g : B →⋆ₐ[ℂ] A,
        HomotopicStarAlgHom (g.comp f) (StarAlgHom.id ℂ A) ∧
        HomotopicStarAlgHom (f.comp g) (StarAlgHom.id ℂ B) := rfl
/-- Characterization of `IsUnitalHomotopyEquiv` via existence of a homotopy inverse. -/
@[grind =] lemma isUnitalHomotopyEquiv_iff (f : A →⋆ₐ[ℂ] B) :
    IsUnitalHomotopyEquiv f ↔
      ∃ g : B →⋆ₐ[ℂ] A,
        HomotopicStarAlgHom (g.comp f) (StarAlgHom.id ℂ A) ∧
        HomotopicStarAlgHom (f.comp g) (StarAlgHom.id ℂ B) := Iff.rfl

variable (A) in
/-- The identity $*$-homomorphism is a unital homotopy equivalence. -/
theorem IsUnitalHomotopyEquiv.refl :
    IsUnitalHomotopyEquiv (StarAlgHom.id ℂ A) := ⟨StarAlgHom.id ℂ A, .refl _, .refl _⟩
/-- Every unital $*$-algebra isomorphism is a unital homotopy equivalence. -/
theorem IsUnitalHomotopyEquiv.ofStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsUnitalHomotopyEquiv e.toStarAlgHom := by
  refine ⟨e.symm.toStarAlgHom, ?_, ?_⟩
  · rw [show e.symm.toStarAlgHom.comp e.toStarAlgHom = StarAlgHom.id ℂ A by ext; simp]
    exact .refl _
  · rw [show e.toStarAlgHom.comp e.symm.toStarAlgHom = StarAlgHom.id ℂ B by ext; simp]
    exact .refl _
/-- Composition of unital homotopy equivalences is a unital homotopy equivalence. -/
theorem IsUnitalHomotopyEquiv.trans {f : A →⋆ₐ[ℂ] B} {g : B →⋆ₐ[ℂ] C}
    (hf : IsUnitalHomotopyEquiv f) (hg : IsUnitalHomotopyEquiv g) :
    IsUnitalHomotopyEquiv (g.comp f) := by
  rcases hf with ⟨f', hff', hf'f⟩; rcases hg with ⟨g', hgg', hg'g⟩
  refine ⟨f'.comp g', ?_, ?_⟩
  · have h1 : (f'.comp g').comp (g.comp f) = f'.comp ((g'.comp g).comp f) := by ext; rfl
    have h2 : f'.comp ((StarAlgHom.id ℂ B).comp f) = f'.comp f := by ext; rfl
    rw [h1]; exact ((hgg'.comp_right f).comp_left f').trans (h2 ▸ hff')
  · have h1 : (g.comp f).comp (f'.comp g') = g.comp ((f.comp f').comp g') := by ext; rfl
    have h2 : g.comp ((StarAlgHom.id ℂ B).comp g') = g.comp g' := by ext; rfl
    rw [h1]; exact ((hf'f.comp_right g').comp_left g).trans (h2 ▸ hg'g)

end HomotopyDefs

section HomotopyK1
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Homotopic unital $*$-homomorphisms induce identical maps on $K_1$. -/
theorem K1Group.map_eq_of_homotopicStarAlgHom {φ₀ φ₁ : A →⋆ₐ[ℂ] B}
    (h : HomotopicStarAlgHom φ₀ φ₁) : K1Group.map φ₀ = K1Group.map φ₁ := by
  rcases h with ⟨_, hcont, rfl, rfl⟩; exact K1Group.map_eq_of_homotopy hcont

/-- Every unital homotopy equivalence induces a group isomorphism on $K_1$. -/
theorem IsUnitalHomotopyEquiv.k1Map_bijective {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    Function.Bijective (K1Group.map f) := by
  rcases hf with ⟨g, hgf, hfg⟩
  have h1 : (K1Group.map g).comp (K1Group.map f) = AddMonoidHom.id (K1Group A) := by
    rw [← K1Group.map_comp, K1Group.map_eq_of_homotopicStarAlgHom hgf, K1Group.map_id]
  have h2 : (K1Group.map f).comp (K1Group.map g) = AddMonoidHom.id (K1Group B) := by
    rw [← K1Group.map_comp, K1Group.map_eq_of_homotopicStarAlgHom hfg, K1Group.map_id]
  exact ⟨Function.LeftInverse.injective (g := K1Group.map g) (DFunLike.congr_fun h1),
    Function.RightInverse.surjective (g := K1Group.map g) (DFunLike.congr_fun h2)⟩

/-- Additive group isomorphism $K_1(A) \simeq_+ K_1(B)$ induced by a unital homotopy equivalence. -/
def IsUnitalHomotopyEquiv.k1Equiv {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    K1Group A ≃+ K1Group B :=
  AddEquiv.ofBijective (K1Group.map f) hf.k1Map_bijective
/-- Underlying function formula for `IsUnitalHomotopyEquiv.k1Equiv`. -/
@[simp, grind =] lemma IsUnitalHomotopyEquiv.k1Equiv_apply {f : A →⋆ₐ[ℂ] B}
    (hf : IsUnitalHomotopyEquiv f) (x : K1Group A) : hf.k1Equiv x = K1Group.map f x := rfl

end HomotopyK1

section NonUnitalHomotopy
variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Pointwise norm-continuous homotopy between non-unital $*$-homomorphisms $A \to^{\star} B$. -/
def HomotopicNonUnitalStarAlgHom (φ₀ φ₁ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∃ H : unitInterval → (A →⋆ₙₐ[ℂ] B), (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁
/-- Definitional unfolding of `HomotopicNonUnitalStarAlgHom`. -/
lemma homotopicNonUnitalStarAlgHom_def (φ₀ φ₁ : A →⋆ₙₐ[ℂ] B) :
    HomotopicNonUnitalStarAlgHom φ₀ φ₁ =
      ∃ H : unitInterval → (A →⋆ₙₐ[ℂ] B),
        (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁ := rfl
/-- Characterization of `HomotopicNonUnitalStarAlgHom` as a pointwise continuous path. -/
@[grind =] lemma homotopicNonUnitalStarAlgHom_iff (φ₀ φ₁ : A →⋆ₙₐ[ℂ] B) :
    HomotopicNonUnitalStarAlgHom φ₀ φ₁ ↔
      ∃ H : unitInterval → (A →⋆ₙₐ[ℂ] B),
        (∀ a : A, Continuous fun t ↦ H t a) ∧ H 0 = φ₀ ∧ H 1 = φ₁ := Iff.rfl

/-- Reflexivity of homotopy between non-unital $*$-homomorphisms. -/
theorem HomotopicNonUnitalStarAlgHom.refl (φ : A →⋆ₙₐ[ℂ] B) :
    HomotopicNonUnitalStarAlgHom φ φ := ⟨fun _ ↦ φ, fun _ ↦ continuous_const, rfl, rfl⟩
/-- Symmetry of homotopy between non-unital $*$-homomorphisms. -/
theorem HomotopicNonUnitalStarAlgHom.symm {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) : HomotopicNonUnitalStarAlgHom φ₁ φ₀ := by
  rcases h with ⟨H, hc, h0, h1⟩
  exact ⟨fun t ↦ H (unitInterval.symm t), fun a ↦ (hc a).comp unitInterval.continuous_symm,
    by simpa using h1, by simpa using h0⟩
/-- Transitivity of homotopy between non-unital $*$-homomorphisms. -/
theorem HomotopicNonUnitalStarAlgHom.trans {φ₀ φ₁ φ₂ : A →⋆ₙₐ[ℂ] B}
    (h₁ : HomotopicNonUnitalStarAlgHom φ₀ φ₁) (h₂ : HomotopicNonUnitalStarAlgHom φ₁ φ₂) :
    HomotopicNonUnitalStarAlgHom φ₀ φ₂ := by
  rcases h₁ with ⟨H₁, hc₁, h10, h11⟩; rcases h₂ with ⟨H₂, hc₂, h20, h21⟩
  refine ⟨glueInterval H₁ H₂, fun a ↦ ?_, by rw [glueInterval_zero, h10],
    by rw [glueInterval_one, h21]⟩
  have heq : (fun t ↦ glueInterval H₁ H₂ t a) = glueInterval (fun t ↦ H₁ t a) (fun t ↦ H₂ t a) :=
    funext fun t ↦ by dsimp only [glueInterval]; split_ifs <;> rfl
  rw [heq]; exact continuous_glueInterval (hc₁ a) (hc₂ a) (by rw [h11, h20])
/-- Post-composition preserves homotopy of non-unital $*$-homomorphisms. -/
theorem HomotopicNonUnitalStarAlgHom.comp_left {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B} (ψ : B →⋆ₙₐ[ℂ] C)
    (h : HomotopicNonUnitalStarAlgHom φ₀ φ₁) :
    HomotopicNonUnitalStarAlgHom (ψ.comp φ₀) (ψ.comp φ₁) := by
  rcases h with ⟨H, hc, rfl, rfl⟩
  exact ⟨fun t ↦ ψ.comp (H t), fun a ↦ (map_continuous ψ).comp (hc a), rfl, rfl⟩
/-- Pre-composition preserves homotopy of non-unital $*$-homomorphisms. -/
theorem HomotopicNonUnitalStarAlgHom.comp_right {ψ₀ ψ₁ : B →⋆ₙₐ[ℂ] C} (φ : A →⋆ₙₐ[ℂ] B)
    (h : HomotopicNonUnitalStarAlgHom ψ₀ ψ₁) :
    HomotopicNonUnitalStarAlgHom (ψ₀.comp φ) (ψ₁.comp φ) := by
  rcases h with ⟨G, hc, rfl, rfl⟩; exact ⟨fun t ↦ (G t).comp φ, fun a ↦ hc (φ a), rfl, rfl⟩
/-- Composition of homotopic non-unital $*$-homomorphisms is homotopic. -/
theorem HomotopicNonUnitalStarAlgHom.comp {ψ₀ ψ₁ : B →⋆ₙₐ[ℂ] C} {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}
    (hψ : HomotopicNonUnitalStarAlgHom ψ₀ ψ₁) (hφ : HomotopicNonUnitalStarAlgHom φ₀ φ₁) :
    HomotopicNonUnitalStarAlgHom (ψ₀.comp φ₀) (ψ₁.comp φ₁) :=
  (hφ.comp_left ψ₀).trans (hψ.comp_right φ₁)

end NonUnitalHomotopy
end CStarAlgebra

/-! ### Homotopy Invariance of $\mathcal{V}(A)$ and Ordered $K_0(A)$ -/

namespace StarProjection

section K0Homotopy
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- **Homotopy invariance of $\mathcal{V}(-)$**: pointwise norm-continuous paths induce identical
monoid maps on stabilized projection monoids. -/
theorem ProjectionMonoid.map_eq_of_homotopy {φ : unitInterval → (A →⋆ₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ φ t a) :
    ProjectionMonoid.map (φ 0) = ProjectionMonoid.map (φ 1) := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  refine AddMonoidHom.ext (ProjectionMonoid.ind fun P ↦ ?_)
  rw [ProjectionMonoid.map_mk, ProjectionMonoid.map_mk]
  change ProjectionMonoid.ofProj (P.proj.map (φ 0)) _ =
    ProjectionMonoid.ofProj (P.proj.map (φ 1)) _
  refine ProjectionMonoid.ofProj_eq_of_murrayVonNeumannEquiv ?_
  let n := P.size
  let q : unitInterval → CStarMatrix (Fin n) (Fin n) B :=
    fun t ↦ CStarMatrix.ofMatrix (P.proj.map (φ t))
  have hq_mat (t : unitInterval) : IsStarProjection (CStarMatrix.ofMatrix.symm (q t)) :=
    MatrixProjection.isStarProjection_map_matrix (φ t) P.isStarProjection
  have hq_proj (t : unitInterval) : IsStarProjection (q t) :=
    (hq_mat t).map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := B))
  have hq_uc : UniformContinuous q := CompactSpace.uniformContinuous_of_continuous
    (CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hcont (P.proj i j)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hq_uc 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  let pt : ∀ m : ℕ, m ≤ k + 1 → unitInterval := fun m hm ↦
    ⟨(m : ℝ) / ((k : ℝ) + 1),
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩⟩
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ k + 1),
      MurrayVonNeumannEquiv (CStarMatrix.ofMatrix.symm (q (pt m (Nat.le_of_succ_le hm))))
        (CStarMatrix.ofMatrix.symm (q (pt (m + 1) hm))) := fun m hm ↦ by
    have hdist : dist (pt m (Nat.le_of_succ_le hm)) (pt (m + 1) hm) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, show ((m : ℝ) / ((k : ℝ) + 1)) -
        (((m + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hk
    have hnorm : ‖q (pt m (Nat.le_of_succ_le hm)) - q (pt (m + 1) hm)‖ < 1 := by
      simpa [dist_eq_norm] using hδ hdist
    let u := (hq_proj (pt m (Nat.le_of_succ_le hm))).closeProjUnitary
      (hq_proj (pt (m + 1) hm)) hnorm
    have hconj := (hq_proj (pt m (Nat.le_of_succ_le hm))).closeProjUnitary_conj
      (hq_proj (pt (m + 1) hm)) hnorm
    let qm : CStarMatrix (Fin n) (Fin n) B := q (pt m (Nat.le_of_succ_le hm))
    let um : CStarMatrix (Fin n) (Fin n) B := u
    have hqm_sa : star qm = qm := (hq_proj _).isSelfAdjoint.star_eq
    have hqm_id : qm * qm = qm := (hq_proj _).isIdempotentElem.eq
    refine ⟨CStarMatrix.ofMatrix.symm (um * qm), ?_, ?_⟩
    · change CStarMatrix.ofMatrix.symm (star (um * qm) * (um * qm)) = CStarMatrix.ofMatrix.symm qm
      congr 1; rw [star_mul, hqm_sa, mul_assoc, ← mul_assoc (star um),
        Unitary.coe_star_mul_self, one_mul, hqm_id]
    · change CStarMatrix.ofMatrix.symm ((um * qm) * star (um * qm)) =
        CStarMatrix.ofMatrix.symm (q (pt (m + 1) hm))
      congr 1; rw [star_mul, hqm_sa, ← mul_assoc (um * qm), mul_assoc um qm qm, hqm_id, hconj]
  have hind : ∀ (m : ℕ) (hm : m ≤ k + 1),
      MurrayVonNeumannEquiv (CStarMatrix.ofMatrix.symm (q (pt 0 (Nat.zero_le _))))
        (CStarMatrix.ofMatrix.symm (q (pt m hm))) := by
    intro m; induction m with
    | zero => intro _; exact murrayVonNeumannEquiv_refl (hq_mat _)
    | succ m ih =>
      intro hm
      exact MurrayVonNeumannEquiv.trans (hq_mat _) (hq_mat _) (hq_mat _)
        (ih (Nat.le_of_succ_le hm)) (hstep m hm)
  have hpt0 : pt 0 (Nat.zero_le _) = 0 := by ext; simp [pt]
  have hpt1 : pt (k + 1) (le_refl _) = 1 := by
    ext; simp only [pt, Set.Icc.coe_one, Nat.cast_add, Nat.cast_one]; exact div_self (by positivity)
  have hfinal := hind (k + 1) (le_refl _); rwa [hpt0, hpt1] at hfinal

/-- **Homotopy invariance of ordered $K_0$**: pointwise norm-continuous paths induce identical $K_0$
maps. -/
theorem OrderedK0.map_eq_of_homotopy {φ : unitInterval → (A →⋆ₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ φ t a) :
    OrderedK0.map (φ 0) = OrderedK0.map (φ 1) :=
  OrderedK0.hom_ext fun _ ↦ by
    rw [OrderedK0.map_toOrderedK0, OrderedK0.map_toOrderedK0,
      ProjectionMonoid.map_eq_of_homotopy hcont]

/-- Homotopic unital $*$-homomorphisms induce identical maps on ordered $K_0$. -/
theorem OrderedK0.map_eq_of_homotopicStarAlgHom {φ₀ φ₁ : A →⋆ₐ[ℂ] B}
    (h : CStarAlgebra.HomotopicStarAlgHom φ₀ φ₁) : OrderedK0.map φ₀ = OrderedK0.map φ₁ := by
  rcases h with ⟨_, hcont, rfl, rfl⟩; exact OrderedK0.map_eq_of_homotopy hcont

end K0Homotopy
end StarProjection

namespace CStarAlgebra

section HomotopyEquivK0
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma orderedK0_map_comp_starAlgHom {C : Type*} [CStarAlgebra C]
    (g : B →⋆ₐ[ℂ] C) (f : A →⋆ₐ[ℂ] B) :
    StarProjection.OrderedK0.map (g.comp f) =
      (StarProjection.OrderedK0.map g).comp (StarProjection.OrderedK0.map f) := by
  have hg : StarProjection.OrderedK0.map g =
      StarProjection.OrderedK0.map (NonUnitalStarRingHom.ofClass g) :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  have hf : StarProjection.OrderedK0.map f =
      StarProjection.OrderedK0.map (NonUnitalStarRingHom.ofClass f) :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  rw [hg, hf, ← StarProjection.OrderedK0.map_comp]
  exact StarProjection.OrderedK0.map_congr fun _ ↦ rfl

variable (A) in
private lemma orderedK0_map_id_starAlgHom :
    StarProjection.OrderedK0.map (StarAlgHom.id ℂ A) =
      AddMonoidHom.id (StarProjection.OrderedK0 A) :=
  (StarProjection.OrderedK0.map_congr (ψ := NonUnitalStarRingHom.id A) fun _ ↦ rfl).trans
    StarProjection.OrderedK0.map_id

/-- Every unital homotopy equivalence induces a group isomorphism on $K_0$. -/
theorem IsUnitalHomotopyEquiv.k0Map_bijective {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    Function.Bijective (StarProjection.OrderedK0.map f) := by
  rcases hf with ⟨g, hgf, hfg⟩
  have h1 : (StarProjection.OrderedK0.map g).comp (StarProjection.OrderedK0.map f) =
      AddMonoidHom.id _ := by
    rw [← orderedK0_map_comp_starAlgHom, StarProjection.OrderedK0.map_eq_of_homotopicStarAlgHom hgf,
      orderedK0_map_id_starAlgHom]
  have h2 : (StarProjection.OrderedK0.map f).comp (StarProjection.OrderedK0.map g) =
      AddMonoidHom.id _ := by
    rw [← orderedK0_map_comp_starAlgHom, StarProjection.OrderedK0.map_eq_of_homotopicStarAlgHom hfg,
      orderedK0_map_id_starAlgHom]
  exact ⟨Function.LeftInverse.injective (g := StarProjection.OrderedK0.map g)
      (DFunLike.congr_fun h1),
    Function.RightInverse.surjective (g := StarProjection.OrderedK0.map g)
      (DFunLike.congr_fun h2)⟩

/-- Additive group isomorphism $K_0(A) \simeq_+ K_0(B)$ induced by a unital homotopy equivalence. -/
def IsUnitalHomotopyEquiv.k0Equiv {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    StarProjection.OrderedK0 A ≃+ StarProjection.OrderedK0 B :=
  AddEquiv.ofBijective (StarProjection.OrderedK0.map f) hf.k0Map_bijective

/-- Underlying function formula for `IsUnitalHomotopyEquiv.k0Equiv`. -/
@[simp, grind =] lemma IsUnitalHomotopyEquiv.k0Equiv_apply {f : A →⋆ₐ[ℂ] B}
    (hf : IsUnitalHomotopyEquiv f) (x : StarProjection.OrderedK0 A) :
    hf.k0Equiv x = StarProjection.OrderedK0.map f x := rfl

/-- The $K_0$-isomorphism induced by a unital homotopy equivalence preserves the unit class. -/
theorem IsUnitalHomotopyEquiv.k0Equiv_k0Unit {f : A →⋆ₐ[ℂ] B}
    (hf : IsUnitalHomotopyEquiv f) :
    hf.k0Equiv (StarProjection.k0Unit A) = StarProjection.k0Unit B :=
  StarProjection.OrderedK0.map_k0Unit f

/-- Every unital homotopy equivalence preserves and reflects the positive cone $K_0(-)_+$. -/
theorem IsUnitalHomotopyEquiv.k0Map_mem_positiveCone_iff {f : A →⋆ₐ[ℂ] B}
    (hf : IsUnitalHomotopyEquiv f) (x : StarProjection.OrderedK0 A) :
    StarProjection.OrderedK0.map f x ∈ StarProjection.positiveCone B ↔
      x ∈ StarProjection.positiveCone A := by
  refine ⟨fun hx ↦ ?_, StarProjection.OrderedK0.map_mem_positiveCone f⟩
  rcases hf with ⟨g, hgf, _⟩
  have hgx := StarProjection.OrderedK0.map_mem_positiveCone g hx
  have hid : StarProjection.OrderedK0.map g (StarProjection.OrderedK0.map f x) = x := by
    rw [← AddMonoidHom.comp_apply, ← orderedK0_map_comp_starAlgHom,
      StarProjection.OrderedK0.map_eq_of_homotopicStarAlgHom hgf, orderedK0_map_id_starAlgHom,
      AddMonoidHom.id_apply]
  rwa [hid] at hgx

end HomotopyEquivK0

/-! ### Exact $K_1$-Computations: $\mathbb{C}$, Matrices, Products, and Multi-Matrix Algebras -/

section ExactComputations

/-- Every complex unitary matrix $u \in \mathcal{U}(\mathrm{M}_n(\mathbb{C}))$ lies in
$\mathcal{U}_0(\mathrm{M}_n(\mathbb{C}))$. -/
theorem unitary_mem_pathComponentOne_cstarMatrix_complex (n : ℕ)
    (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)) :
    u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) ℂ)) := by
  have hspec_fin : (spectrum ℂ (u : CStarMatrix (Fin n) (Fin n) ℂ)).Finite := by
    let M : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm (u : _)
    refine (Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero).subset fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    by_contra hdet; apply hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)).map
      CStarMatrix.ofMatrixRingEquiv
  let f : ℝ → ℂ := fun θ ↦ -Complex.exp (Complex.I * (θ : ℂ))
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    intro a ha b hb hab
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (neg_inj.mp hab)
    have hreal : a = b + (k : ℝ) * (2 * Real.pi) := by
      have hIm := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hIm; linarith
    have hk0 : k = 0 := by
      by_contra hkne; rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [ha.1, hb.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [ha.2, hb.1, Real.pi_pos]
    rw [hk0] at hreal; simpa using hreal
  obtain ⟨z, ⟨θ, _, rfl⟩, hz_not⟩ :=
    (((Set.Ioo_infinite (by positivity : (0 : ℝ) < 2 * Real.pi)).image hinj).sdiff
      hspec_fin).nonempty
  let α : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
  let β : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hαβ : α * β = 1 := by simp [α, β, ← Complex.exp_add]
  have hβα : β * α = 1 := by rw [mul_comm, hαβ]
  let w : unitary (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨α • (u : _), by
    rw [Unitary.mem_iff, star_smul, show star α = β by simp [α, β, ← Complex.exp_conj],
      smul_mul_smul_comm, smul_mul_smul_comm]
    simp [hαβ, hβα]⟩
  have hnot_neg_one : (-1 : ℂ) ∉ spectrum ℂ (w : CStarMatrix (Fin n) (Fin n) ℂ) := by
    intro hmem; apply hz_not; rw [spectrum.mem_iff] at hmem ⊢; intro hunit; apply hmem
    have hfactor : algebraMap ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (-1) - (w : _) =
        algebraMap ℂ (CStarMatrix (Fin n) (Fin n) ℂ) α *
          (algebraMap ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (f θ) - (u : _)) := by
      rw [mul_sub, ← map_mul, ← Algebra.smul_def,
        show α * f θ = -1 by change α * (-β) = -1; rw [mul_neg, hαβ]]
    rw [hfactor]; exact ((isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)).map _).mul hunit
  have hw_mem : w ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) ℂ)) := by
    rw [← expUnitary_argSelfAdjoint ((Unitary.norm_sub_one_lt_two_iff w.property).mpr hnot_neg_one)]
    exact selfAdjoint.joined_one_expUnitary _
  let sPath : unitInterval → unitary (CStarMatrix (Fin n) (Fin n) ℂ) := fun t ↦
    ⟨Complex.exp (Complex.I * ((t : ℝ) * θ : ℝ)) • (1 : CStarMatrix (Fin n) (Fin n) ℂ), by
      rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, mul_one,
        show star (Complex.exp (Complex.I * ((t : ℝ) * θ : ℝ))) =
          Complex.exp (-(Complex.I * ((t : ℝ) * θ : ℝ))) by simp [← Complex.exp_conj],
        ← Complex.exp_add, ← Complex.exp_add]; simp⟩
  have hs_mem : sPath 1 ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) ℂ)) :=
    ⟨{ toFun := sPath
       continuous_toFun := continuous_to_unitary fun _ _ ↦
         ((Complex.continuous_exp.comp (continuous_const.mul
           (Complex.continuous_ofReal.comp (continuous_subtypeVal.mul continuous_const)))).smul
           continuous_const)
       source' := by apply Subtype.ext; simp [sPath]
       target' := rfl }⟩
  have hu_eq : u = sPath 1 * w := by
    apply Subtype.ext
    change (u : CStarMatrix (Fin n) (Fin n) ℂ) =
      (Complex.exp (Complex.I * (((1 : unitInterval) : ℝ) * θ : ℝ)) • 1) * (α • (u : _))
    rw [Set.Icc.coe_one, one_mul, smul_mul_smul_comm, one_mul, hβα, one_smul]
  rw [hu_eq]; exact Subgroup.mul_mem _ hs_mem hw_mem

/-- $K_1(\mathbb{C}) = 0$: `K1Group ℂ` is a subsingleton. -/
theorem K1Group.subsingleton_complex : Subsingleton (K1Group ℂ) :=
  ⟨fun x y ↦ by
    have hz : ∀ z : K1Group ℂ, z = 0 := K1Group.ind fun {n} u ↦
      k1OfUnitary_eq_zero_of_mem_pathComponentOne
        (unitary_mem_pathComponentOne_cstarMatrix_complex n u)
    rw [hz x, hz y]⟩

private def flattenMatrixEquiv (n k : ℕ) :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n * k)) (Fin (n * k)) ℂ :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv)

/-- Every unitary matrix over $\mathrm{M}_k(\mathbb{C})$ lies in $\mathcal{U}_0$. -/
theorem unitary_mem_pathComponentOne_cstarMatrix_cstarMatrix (n k : ℕ)
    (u : unitary (CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ))) :
    u ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ))) := by
  let e := flattenMatrixEquiv n k
  have hback := Unitary.mapStarAlgHom_mem_pathComponentOne e.symm.toStarAlgHom
    (unitary_mem_pathComponentOne_cstarMatrix_complex (n * k)
      (Unitary.mapStarAlgHom e.toStarAlgHom u))
  have hid : Unitary.mapStarAlgHom e.symm.toStarAlgHom
      (Unitary.mapStarAlgHom e.toStarAlgHom u) = u := Subtype.ext (e.symm_apply_apply (u : _))
  rwa [hid] at hback

/-- $K_1(\mathrm{M}_k(\mathbb{C})) = 0$ for every $k \in \mathbb{N}$. -/
theorem K1Group.subsingleton_cstarMatrix (k : ℕ) :
    Subsingleton (K1Group (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  ⟨fun x y ↦ by
    have hz : ∀ z : K1Group (CStarMatrix (Fin k) (Fin k) ℂ), z = 0 := K1Group.ind fun {n} u ↦
      k1OfUnitary_eq_zero_of_mem_pathComponentOne
        (unitary_mem_pathComponentOne_cstarMatrix_cstarMatrix n k u)
    rw [hz x, hz y]⟩

section ProdSplitting
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private def prodMatrixUnitary {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) A))
    (v : unitary (CStarMatrix (Fin n) (Fin n) B)) :
    unitary (CStarMatrix (Fin n) (Fin n) (A × B)) :=
  ⟨CStarMatrix.ofMatrix (fun i j ↦
      ((u : CStarMatrix (Fin n) (Fin n) A) i j, (v : CStarMatrix (Fin n) (Fin n) B) i j)), by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_, CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_⟩ <;>
    · first
        | (rw [CStarMatrix.mul_apply, Prod.fst_sum];
           first | (have h := congrFun (congrFun u.property.1 i) j; rw [CStarMatrix.mul_apply] at h;
                    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl)
                 | (have h := congrFun (congrFun u.property.2 i) j; rw [CStarMatrix.mul_apply] at h;
                    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl))
        | (rw [CStarMatrix.mul_apply, Prod.snd_sum];
           first | (have h := congrFun (congrFun v.property.1 i) j; rw [CStarMatrix.mul_apply] at h;
                    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl)
                 | (have h := congrFun (congrFun v.property.2 i) j; rw [CStarMatrix.mul_apply] at h;
                    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl))⟩

/-- The canonical projection homomorphism $K_1(A \times B) \to_+ K_1(A) \times K_1(B)$ is
bijective. -/
theorem k1Group_prodMap_bijective :
    Function.Bijective
      ((K1Group.map (StarAlgHom.fst ℂ A B)).prod (K1Group.map (StarAlgHom.snd ℂ A B))) := by
  let fwd := (K1Group.map (StarAlgHom.fst ℂ A B)).prod (K1Group.map (StarAlgHom.snd ℂ A B))
  refine ⟨(injective_iff_map_eq_zero fwd).mpr fun x hx ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · refine K1Group.ind (fun {n} w hw ↦ ?_) x hx
    have hfst : StablyHomotopic ⟨n, mapMatrixUnitary n (StarAlgHom.fst ℂ A B) w⟩ ⟨0, 1⟩ :=
      (k1OfUnitary_eq_k1OfUnitary_iff _ _).mp (congrArg Prod.fst hw)
    have hsnd : StablyHomotopic ⟨n, mapMatrixUnitary n (StarAlgHom.snd ℂ A B) w⟩ ⟨0, 1⟩ :=
      (k1OfUnitary_eq_k1OfUnitary_iff _ _).mp (congrArg Prod.snd hw)
    rcases hfst with ⟨M, hm, _, hUm⟩; rcases hsnd with ⟨N, hn, _, hVn⟩
    simp only [padOne_one, inv_one, mul_one] at hUm hVn
    have hUL := padOne_mem_pathComponentOne (le_max_left M N) hUm
    have hVL := padOne_mem_pathComponentOne (le_max_right M N) hVn
    rw [padOne_trans] at hUL hVL; rcases hUL with ⟨γ₁⟩; rcases hVL with ⟨γ₂⟩
    have hnL : n ≤ max M N := hm.trans (le_max_left M N)
    refine Quotient.sound ⟨max M N, hnL, Nat.zero_le _, ?_⟩
    simp only [padOne_one, inv_one, mul_one]
    refine ⟨{
      toFun := fun t ↦ prodMatrixUnitary (γ₁ t) (γ₂ t)
      continuous_toFun := continuous_to_unitary fun i j ↦
        (continuous_unitary_entry γ₁.continuous i j).prodMk
          (continuous_unitary_entry γ₂.continuous i j)
      source' := Subtype.ext <| CStarMatrix.ext fun i j ↦ Prod.ext
        (by change (γ₁ 0 : CStarMatrix _ _ A) i j = ((1 : CStarMatrix _ _ (A × B)) i j).1
            rw [γ₁.source, Submonoid.coe_one, CStarMatrix.one_apply, CStarMatrix.one_apply]
            split_ifs <;> rfl)
        (by change (γ₂ 0 : CStarMatrix _ _ B) i j = ((1 : CStarMatrix _ _ (A × B)) i j).2
            rw [γ₂.source, Submonoid.coe_one, CStarMatrix.one_apply, CStarMatrix.one_apply]
            split_ifs <;> rfl)
      target' := Subtype.ext <| CStarMatrix.ext fun i j ↦ Prod.ext
        (by change (γ₁ 1 : CStarMatrix _ _ A) i j = ((padOne hnL w : CStarMatrix _ _ (A × B)) i j).1
            rw [γ₁.target, coe_padOne_apply, coe_padOne_apply]; split_ifs <;> rfl)
        (by change (γ₂ 1 : CStarMatrix _ _ B) i j = ((padOne hnL w : CStarMatrix _ _ (A × B)) i j).2
            rw [γ₂.target, coe_padOne_apply, coe_padOne_apply]; split_ifs <;> rfl) }⟩
  · refine K1Group.ind (fun {m} u ↦ K1Group.ind (fun {n} v ↦ ?_) y) x
    refine ⟨k1OfUnitary (prodMatrixUnitary (padOne (le_max_left m n) u)
      (padOne (le_max_right m n) v)), Prod.ext ?_ ?_⟩
    · exact (congrArg k1OfUnitary (Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl))).trans
        (k1OfUnitary_padOne (le_max_left m n) u)
    · exact (congrArg k1OfUnitary (Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl))).trans
        (k1OfUnitary_padOne (le_max_right m n) v)

/-- Canonical binary product splitting $K_1(A \times B) \simeq_+ K_1(A) \times K_1(B)$. -/
def K1Group.prodAddEquiv : K1Group (A × B) ≃+ K1Group A × K1Group B :=
  AddEquiv.ofBijective
    ((K1Group.map (StarAlgHom.fst ℂ A B)).prod (K1Group.map (StarAlgHom.snd ℂ A B)))
    k1Group_prodMap_bijective

/-- Evaluation formula for the binary product splitting `K1Group.prodAddEquiv`. -/
@[simp, grind =] lemma K1Group.prodAddEquiv_apply (x : K1Group (A × B)) :
    K1Group.prodAddEquiv x =
      (K1Group.map (StarAlgHom.fst ℂ A B) x, K1Group.map (StarAlgHom.snd ℂ A B) x) := rfl

end ProdSplitting

/-- $K_1(A_c) = 0$ for every multi-matrix $C^*$-algebra
$A_c = \prod_j \mathrm{M}_{c_j}(\mathbb{C})$. -/
theorem K1Group.subsingleton_multiMatrixCStar {m : ℕ} (c : Fin m → ℕ) :
    Subsingleton (K1Group (CStarMatrix.MultiMatrixCStar c)) :=
  ⟨fun x y ↦ by
    have hz : ∀ z : K1Group (CStarMatrix.MultiMatrixCStar c), z = 0 := K1Group.ind fun {n} u ↦
      k1OfUnitary_eq_zero_of_mem_pathComponentOne <| by
        have hcoord : ∀ j : Fin m,
            Joined (1 : unitary (CStarMatrix (Fin n) (Fin n)
                (CStarMatrix (Fin (c j)) (Fin (c j)) ℂ)))
              (mapMatrixUnitary n
                { toFun := fun f : CStarMatrix.MultiMatrixCStar c ↦ f j
                  map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
                  map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
                u) := fun j ↦ unitary_mem_pathComponentOne_cstarMatrix_cstarMatrix n (c j) _
        let γ := fun j ↦ (hcoord j).some
        refine ⟨{
          toFun := fun t ↦ ⟨CStarMatrix.ofMatrix (fun a b j ↦
              (γ j t : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin (c j)) (Fin (c j)) ℂ)) a b), by
            rw [Unitary.mem_iff]
            refine ⟨CStarMatrix.ext fun a b ↦ funext fun j ↦ ?_,
              CStarMatrix.ext fun a b ↦ funext fun j ↦ ?_⟩ <;>
            · rw [CStarMatrix.mul_apply, Finset.sum_apply]
              first
                | (have h := congrFun (congrFun
                    (γ j t).property.1 a) b; rw [CStarMatrix.mul_apply] at h;
                   refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                   rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl)
                | (have h := congrFun (congrFun
                    (γ j t).property.2 a) b; rw [CStarMatrix.mul_apply] at h;
                   refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_);
                   rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl)⟩
          continuous_toFun := continuous_to_unitary fun a b ↦
            continuous_pi fun j ↦ continuous_unitary_entry (γ j).continuous a b
          source' := Subtype.ext <| CStarMatrix.ext fun a b ↦ funext fun j ↦ by
            change (γ j 0 : CStarMatrix (Fin n) (Fin n) _) a b =
              (1 : CStarMatrix (Fin n) (Fin n) (CStarMatrix.MultiMatrixCStar c)) a b j
            rw [(γ j).source, Submonoid.coe_one, CStarMatrix.one_apply, CStarMatrix.one_apply]
            split_ifs <;> rfl
          target' := Subtype.ext <| CStarMatrix.ext fun a b ↦ funext fun j ↦
            congrFun (congrFun (congrArg Subtype.val (γ j).target) a) b }⟩
    rw [hz x, hz y]⟩

end ExactComputations

/-! ### `[Nontrivial]` Separation Witnesses for Homotopy and Homotopy Equivalence -/

section Witnesses

/-- Coordinate swap $*$-automorphism $(x, y) \mapsto (y, x)$ on $\mathbb{C} \times \mathbb{C}$. -/
def swapProdStarAlgHom : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ × ℂ) where
  toFun p := (p.2, p.1)
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := rfl; map_star' _ := rfl

/-- Evaluation formula for the coordinate swap $*$-automorphism `swapProdStarAlgHom`. -/
@[simp, grind =] lemma swapProdStarAlgHom_apply (p : ℂ × ℂ) :
    swapProdStarAlgHom p = (p.2, p.1) := rfl

/-- Positive witness: $\mathrm{id}_{\mathbb{C} \times \mathbb{C}}$ is homotopic to itself. -/
theorem homotopicStarAlgHom_id_complexProd :
    HomotopicStarAlgHom (StarAlgHom.id ℂ (ℂ × ℂ)) (StarAlgHom.id ℂ (ℂ × ℂ)) :=
  HomotopicStarAlgHom.refl _

/-- Negative witness on $\mathbb{C} \times \mathbb{C}$: identity and coordinate swap are not
homotopic because they act differently on $K_0(\mathbb{C} \times \mathbb{C})$. -/
theorem not_homotopicStarAlgHom_id_swapProd :
    ¬ HomotopicStarAlgHom (StarAlgHom.id ℂ (ℂ × ℂ)) swapProdStarAlgHom := by
  intro hhom
  have hk0 := StarProjection.OrderedK0.map_eq_of_homotopicStarAlgHom hhom
  have hp : IsStarProjection ((1 : ℂ), (0 : ℂ)) := ⟨by simp [IsIdempotentElem], by ext <;> simp⟩
  have hval := DFunLike.congr_fun hk0 (StarProjection.k0OfLevelOne ((1 : ℂ), (0 : ℂ)) hp)
  rw [StarProjection.OrderedK0.map_k0OfLevelOne, StarProjection.OrderedK0.map_k0OfLevelOne] at hval
  have hfst := congrArg (StarProjection.OrderedK0.map
    (StarProjection.ProjectionMonoid.fstStarRingHom (A := ℂ) (B := ℂ))) hval
  rw [StarProjection.OrderedK0.map_k0OfLevelOne, StarProjection.OrderedK0.map_k0OfLevelOne] at hfst
  have h1 : StarProjection.k0Unit ℂ = 0 := by
    rw [StarProjection.k0Unit_eq_k0OfLevelOne_one]
    simpa [swapProdStarAlgHom_apply, StarProjection.k0OfLevelOne_zero] using hfst
  exact StarProjection.k0Unit_ne_zero_of_isStablyFinite StarProjection.isStablyFinite_complex h1

/-- Positive witness: $\mathrm{id}_{\mathbb{C} \times \mathbb{C}}$ is a unital homotopy
equivalence. -/
theorem isUnitalHomotopyEquiv_id_complexProd :
    IsUnitalHomotopyEquiv (StarAlgHom.id ℂ (ℂ × ℂ)) := IsUnitalHomotopyEquiv.refl (ℂ × ℂ)

/-- Negative witness: the first projection $\mathbb{C} \times \mathbb{C} \to \mathbb{C}$ is not a
unital homotopy equivalence because it is not injective on $K_0$. -/
theorem not_isUnitalHomotopyEquiv_fst_complexProd :
    ¬ IsUnitalHomotopyEquiv (StarAlgHom.fst ℂ ℂ ℂ) := by
  intro hf
  have hinj := (IsUnitalHomotopyEquiv.k0Map_bijective hf).1
  have hq : IsStarProjection ((0 : ℂ), (1 : ℂ)) := ⟨by simp [IsIdempotentElem], by ext <;> simp⟩
  have hmap0 : StarProjection.OrderedK0.map (StarAlgHom.fst ℂ ℂ ℂ)
      (StarProjection.k0OfLevelOne ((0 : ℂ), (1 : ℂ)) hq) =
      StarProjection.OrderedK0.map (StarAlgHom.fst ℂ ℂ ℂ) 0 := by
    rw [StarProjection.OrderedK0.map_k0OfLevelOne, map_zero]; exact StarProjection.k0OfLevelOne_zero
  have hsnd := congrArg (StarProjection.OrderedK0.map
    (StarProjection.ProjectionMonoid.sndStarRingHom (A := ℂ) (B := ℂ))) (hinj hmap0)
  rw [StarProjection.OrderedK0.map_k0OfLevelOne, map_zero] at hsnd
  have h1 : StarProjection.k0Unit ℂ = 0 := by
    rw [StarProjection.k0Unit_eq_k0OfLevelOne_one]; simpa using hsnd
  exact StarProjection.k0Unit_ne_zero_of_isStablyFinite StarProjection.isStablyFinite_complex h1

end Witnesses

end CStarAlgebra
