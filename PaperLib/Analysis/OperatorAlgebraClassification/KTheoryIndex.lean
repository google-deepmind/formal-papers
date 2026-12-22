module

public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixStability
import PaperLib.Analysis.CStarAlgebra.UnitaryComponent

/-!
# Half-Exactness and the $K$-Theory Index Map

For any short exact sequence $0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$ of (possibly
non-unital) complex $C^*$-algebras ($j$ injective, $q$ surjective, $\ker q = \mathrm{range}\,j$),
this module proves half-exactness of `NonUnitalK0` and `NonUnitalK1` and constructs the canonical
connecting index homomorphism
$$\partial_1 : K_1(Q) \to_+ K_0(I)$$
together with its naturality and exactness infrastructure for the six-term sequence
$$K_1(I) \xrightarrow{j_*} K_1(E) \xrightarrow{q_*} K_1(Q) \xrightarrow{\partial_1}
  K_0(I) \xrightarrow{j_*} K_0(E) \xrightarrow{q_*} K_0(Q).$$

## Main declarations

- `CStarAlgebra.splitTwoEquiv`, `CStarAlgebra.blockTwoEquiv`,
  `CStarAlgebra.exists_lift_blockDiag_inv`, `CStarAlgebra.matrixToUnitary`,
  `CStarAlgebra.unitaryToMatrix`, `CStarAlgebra.blockProj`, `CStarAlgebra.interleaveEquiv`:
  block-matrix equivalences, unitary lifting of $\mathrm{diag}(u, u^{-1})$, and projection helpers.
- `CStarAlgebra.NonUnitalK0.halfExact`, `CStarAlgebra.NonUnitalK1.halfExact`: half-exactness of
  $K_0$ and $K_1$ on short exact sequences of complex $C^*$-algebras.
- `CStarAlgebra.exists_indexProj_of_lift`, `CStarAlgebra.indexElemOfProj`,
  `CStarAlgebra.indexUnitary`, `CStarAlgebra.NonUnitalK1.indexMapFun`,
  `CStarAlgebra.NonUnitalK1.indexMap`: construction and well-definedness of the connecting index
  homomorphism $\partial_1 : K_1(Q) \to_+ K_0(I)$.
- `CStarAlgebra.NonUnitalK1.indexMap_k1OfUnitary`, `CStarAlgebra.NonUnitalK1.indexMap_natural`:
  evaluation on matrix unitaries and naturality of $\partial_1$ under morphisms of short exact
  sequences.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Unitary Lifting and Block Matrix Helpers -/

section IndexHelpers

/-- Surjectivity of `Unitization.starMap q` when `q` is surjective. -/
lemma unitization_starMap_surjective {E Q : Type*} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra Q] {q : E →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q) :
    Function.Surjective (Unitization.starMap q) := by
  intro y
  obtain ⟨e, he⟩ := hq y.snd
  refine ⟨Unitization.inl y.fst + Unitization.inr e, ?_⟩
  rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, he]
  exact (Unitization.inl_fst_add_inr_snd_eq y)

/-- Surjectivity of `matrixMapStarAlgHom n φ` when `φ` is surjective. -/
lemma matrixMapStarAlgHom_surjective {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂]
    (n : ℕ) {φ : D₁ →⋆ₐ[ℂ] D₂} (hφ : Function.Surjective φ) :
    Function.Surjective (matrixMapStarAlgHom n φ) := by
  intro Y
  choose X hX using fun i j ↦ hφ (Y i j)
  exact ⟨CStarMatrix.ofMatrix (Matrix.of X), CStarMatrix.ext hX⟩

/-- Splitting equivalence `Fin (n + n) ≃ Fin 2 × Fin n`. -/
def splitTwoEquiv (n : ℕ) : Fin (n + n) ≃ Fin 2 × Fin n where
  toFun i := if h : i.val < n then (0, ⟨i.val, h⟩) else (1, ⟨i.val - n, by omega⟩)
  invFun p := if p.1 = 0 then Fin.castAdd n p.2 else Fin.natAdd n p.2
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < n
    · simp [h]
    · simp [h]; omega
  right_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> simp [i.isLt]

/-- `splitTwoEquiv n` sends the first block `Fin.castAdd n i` to `(0, i)`. -/
@[simp] lemma splitTwoEquiv_castAdd (n : ℕ) (i : Fin n) :
    splitTwoEquiv n (Fin.castAdd n i) = (0, i) := by
  simp [splitTwoEquiv, i.isLt]

/-- `splitTwoEquiv n` sends the second block `Fin.natAdd n i` to `(1, i)`. -/
lemma splitTwoEquiv_natAdd (n : ℕ) (i : Fin n) :
    splitTwoEquiv n (Fin.natAdd n i) = (1, i) := by
  simp [splitTwoEquiv]

/-- Unital $*$-isomorphism $M_2(M_n(D)) \simeq^{\star}_1 M_{n + n}(D)$ sending
`Unitary.diagTwo u v` to `blockDiagUnitary u v`. -/
def blockTwoEquiv (n : ℕ) (D : Type*) [CStarAlgebra D] :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) D) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n + n)) (Fin (n + n)) D where
  toFun X := CStarMatrix.ofMatrix <| Matrix.of fun a b ↦
    X (splitTwoEquiv n a).1 (splitTwoEquiv n b).1 (splitTwoEquiv n a).2 (splitTwoEquiv n b).2
  invFun Y := CStarMatrix.ofMatrix <| Matrix.of fun r s ↦
    CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
      Y ((splitTwoEquiv n).symm (r, i)) ((splitTwoEquiv n).symm (s, j))
  left_inv X := CStarMatrix.ext fun r s ↦ CStarMatrix.ext fun i j ↦ by simp
  right_inv Y := CStarMatrix.ext fun a b ↦ by simp
  map_add' X Y := CStarMatrix.ext fun a b ↦ rfl
  map_smul' c X := CStarMatrix.ext fun a b ↦ rfl
  map_star' X := CStarMatrix.ext fun a b ↦ by
    simp [CStarMatrix.star_apply]
  map_mul' X Y := CStarMatrix.ext fun a b ↦ by
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    rw [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.add_apply,
      CStarMatrix.mul_apply, CStarMatrix.mul_apply]
    have hsum := (splitTwoEquiv n).sum_comp (fun p : Fin 2 × Fin n ↦
      X (splitTwoEquiv n a).1 p.1 (splitTwoEquiv n a).2 p.2 *
        Y p.1 (splitTwoEquiv n b).1 p.2 (splitTwoEquiv n b).2)
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Entrywise formula for the $2 \times 2$ block isomorphism `blockTwoEquiv n D`. -/
lemma blockTwoEquiv_apply {n : ℕ} {D : Type*} [CStarAlgebra D]
    (X : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) D)) (a b : Fin (n + n)) :
    blockTwoEquiv n D X a b =
      X (splitTwoEquiv n a).1 (splitTwoEquiv n b).1 (splitTwoEquiv n a).2 (splitTwoEquiv n b).2 :=
  rfl

/-- `blockTwoEquiv` sends `Unitary.diagTwo u v` to `blockDiagUnitary u v`. -/
lemma mapStarAlgHom_blockTwoEquiv_diagTwo {n : ℕ} {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D]
    (u v : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    Unitary.mapStarAlgHom (blockTwoEquiv n D).toStarAlgHom (Unitary.diagTwo u v) =
      blockDiagUnitary u v := by
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  rw [Unitary.coe_mapStarAlgHom, StarAlgEquiv.toStarAlgHom_apply, blockTwoEquiv_apply,
    Unitary.coe_diagTwo]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · rw [splitTwoEquiv_castAdd, splitTwoEquiv_castAdd, blockDiagUnitary_castAdd_castAdd]; rfl
  · rw [splitTwoEquiv_castAdd, splitTwoEquiv_natAdd, blockDiagUnitary_castAdd_natAdd]; rfl
  · rw [splitTwoEquiv_natAdd, splitTwoEquiv_castAdd, blockDiagUnitary_natAdd_castAdd]; rfl
  · rw [splitTwoEquiv_natAdd, splitTwoEquiv_natAdd, blockDiagUnitary_natAdd_natAdd]; rfl

/-- Whitehead's lemma in `blockDiagUnitary` form: `blockDiagUnitary u u⁻¹` lies in $\mathcal{U}_0$.
-/
lemma blockDiagUnitary_inv_mem_pathComponentOne {n : ℕ} {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (u : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    blockDiagUnitary u u⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) D)) := by
  have h := Unitary.mapStarAlgHom_mem_pathComponentOne (blockTwoEquiv n D).toStarAlgHom
    (Unitary.diagTwo_star_mem_pathComponentOne u)
  rwa [Unitary.star_eq_inv, mapStarAlgHom_blockTwoEquiv_diagTwo] at h

/-- Lifting `blockDiagUnitary u u⁻¹` along a surjective quotient $q : E \to Q$. -/
lemma exists_lift_blockDiag_inv {E Q : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {q : E →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q) {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) :
    ∃ W : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E)),
      mapMatrixUnitary (n + n) (Unitization.starMap q) W = blockDiagUnitary u u⁻¹ := by
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨W, _, hW⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
    (matrixMapStarAlgHom_surjective (n + n) (unitization_starMap_surjective hq))
    (blockDiagUnitary_inv_mem_pathComponentOne u)
  exact ⟨W, hW⟩

/-- Convert a unitary `Matrix` into a `unitary (CStarMatrix ...)`. -/
def matrixToUnitary {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) D) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    unitary (CStarMatrix (Fin n) (Fin n) D) :=
  ⟨CStarMatrix.ofMatrix W, by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ext fun i j ↦ ?_, CStarMatrix.ext fun i j ↦ ?_⟩
    · exact congrFun (congrFun h1 i) j
    · exact congrFun (congrFun h2 i) j⟩

/-- Extract the underlying `Matrix` of a `unitary (CStarMatrix ...)`. -/
def unitaryToMatrix {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : unitary (CStarMatrix (Fin n) (Fin n) D)) : Matrix (Fin n) (Fin n) D :=
  CStarMatrix.ofMatrix.symm (W : CStarMatrix (Fin n) (Fin n) D)

/-- `unitaryToMatrix` is left inverse to `matrixToUnitary`. -/
lemma unitaryToMatrix_matrixToUnitary {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) D) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    unitaryToMatrix (matrixToUnitary W h1 h2) = W := rfl

/-- Entrywise coercion of `matrixToUnitary W h1 h2`. -/
lemma coe_matrixToUnitary_apply {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) D) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (i j : Fin n) :
    (matrixToUnitary W h1 h2 : CStarMatrix (Fin n) (Fin n) D) i j = W i j := rfl

/-- Conjugate transpose distributes over `Matrix.finBlockDiag`. -/
lemma finBlockDiag_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R] {m n : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) R) (A₂ : Matrix (Fin n) (Fin n) R) :
    (Matrix.finBlockDiag A₁ A₂)ᴴ = Matrix.finBlockDiag A₁ᴴ A₂ᴴ := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.conjTranspose_apply, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_castAdd, Matrix.conjTranspose_apply]
  · rw [Matrix.conjTranspose_apply, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_castAdd_natAdd, star_zero]
  · rw [Matrix.conjTranspose_apply, Matrix.finBlockDiag_castAdd_natAdd,
      Matrix.finBlockDiag_natAdd_castAdd, star_zero]
  · rw [Matrix.conjTranspose_apply, Matrix.finBlockDiag_natAdd_natAdd,
      Matrix.finBlockDiag_natAdd_natAdd, Matrix.conjTranspose_apply]

/-- Matrix multiplication acts blockwise on `Matrix.finBlockDiag`. -/
lemma finBlockDiag_mul {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (A₁ B₁ : Matrix (Fin m) (Fin m) R) (A₂ B₂ : Matrix (Fin n) (Fin n) R) :
    Matrix.finBlockDiag A₁ A₂ * Matrix.finBlockDiag B₁ B₂ =
      Matrix.finBlockDiag (A₁ * B₁) (A₂ * B₂) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simp [Matrix.mul_apply, Fin.sum_univ_add]
  · simp [Matrix.mul_apply, Fin.sum_univ_add]
  · simp [Matrix.mul_apply, Fin.sum_univ_add]
  · simp [Matrix.mul_apply, Fin.sum_univ_add]

/-- Left unitary identity $W^* W = 1$ for `unitaryToMatrix W`. -/
lemma unitaryToMatrix_conjTranspose_mul {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    (unitaryToMatrix W)ᴴ * unitaryToMatrix W = 1 :=
  Matrix.ext fun i j ↦ congrFun (congrFun W.property.1 i) j

/-- Right unitary identity $W W^* = 1$ for `unitaryToMatrix W`. -/
lemma unitaryToMatrix_mul_conjTranspose {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    unitaryToMatrix W * (unitaryToMatrix W)ᴴ = 1 :=
  Matrix.ext fun i j ↦ congrFun (congrFun W.property.2 i) j

/-- `unitaryToMatrix` intertwines `mapMatrixUnitary n φ` with `Matrix.map · φ`. -/
lemma unitaryToMatrix_map {D₁ D₂ : Type*} [CStarAlgebra D₁] [CStarAlgebra D₂] {n : ℕ}
    (φ : D₁ →⋆ₐ[ℂ] D₂) (W : unitary (CStarMatrix (Fin n) (Fin n) D₁)) :
    (unitaryToMatrix W).map φ = unitaryToMatrix (mapMatrixUnitary n φ W) :=
  Matrix.ext fun _ _ ↦ rfl

/-- `unitaryToMatrix` sends unitary inverse to conjugate transpose. -/
lemma unitaryToMatrix_inv {D : Type*} [CStarAlgebra D] {n : ℕ}
    (W : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    unitaryToMatrix W⁻¹ = (unitaryToMatrix W)ᴴ :=
  Matrix.ext fun _ _ ↦ rfl

/-- `unitaryToMatrix` is multiplicative on matrix unitaries. -/
lemma unitaryToMatrix_mul {D : Type*} [CStarAlgebra D] {n : ℕ}
    (U V : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    unitaryToMatrix (U * V) = unitaryToMatrix U * unitaryToMatrix V :=
  Matrix.ext fun _ _ ↦ rfl

/-- `unitaryToMatrix` sends the identity unitary to the identity matrix. -/
lemma unitaryToMatrix_one {D : Type*} [CStarAlgebra D] (n : ℕ) :
    unitaryToMatrix (1 : unitary (CStarMatrix (Fin n) (Fin n) D)) = 1 :=
  Matrix.ext fun _ _ ↦ rfl

/-- `unitaryToMatrix` converts `blockDiagUnitary` to `Matrix.finBlockDiag`. -/
lemma unitaryToMatrix_blockDiag {D : Type*} [CStarAlgebra D] {m n : ℕ}
    (u : unitary (CStarMatrix (Fin m) (Fin m) D))
    (v : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    unitaryToMatrix (blockDiagUnitary u v) =
      Matrix.finBlockDiag (unitaryToMatrix u) (unitaryToMatrix v) := by
  refine Matrix.ext fun a b ↦ ?_
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · change (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) D) _ _ = _
    rw [blockDiagUnitary_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]; rfl
  · change (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) D) _ _ = _
    rw [blockDiagUnitary_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]
  · change (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) D) _ _ = _
    rw [blockDiagUnitary_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
  · change (blockDiagUnitary u v : CStarMatrix (Fin (m + n)) (Fin (m + n)) D) _ _ = _
    rw [blockDiagUnitary_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]; rfl

/-- Reindexing a star projection preserves `IsStarProjection`. -/
lemma isStarProjection_reindex {D : Type*} [CStarAlgebra D] {m n : ℕ}
    (e : Fin m ≃ Fin n) {P : Matrix (Fin m) (Fin m) D} (hP : IsStarProjection P) :
    IsStarProjection (Matrix.reindex e e P) := by
  refine ⟨?_, ?_⟩
  · change Matrix.reindex e e P * Matrix.reindex e e P = Matrix.reindex e e P
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hP.isIdempotentElem.eq]
  · change star (Matrix.reindex e e P) = Matrix.reindex e e P
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      ← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]

/-- Reindexing a star projection preserves its `OrderedK0` class. -/
lemma k0OfProj_reindex {D : Type*} [CStarAlgebra D] {m n : ℕ}
    (e : Fin m ≃ Fin n) (P : Matrix (Fin m) (Fin m) D) (hP : IsStarProjection P) :
    StarProjection.k0OfProj (Matrix.reindex e e P) (isStarProjection_reindex e hP) =
      StarProjection.k0OfProj P hP := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn
  refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ?_
  let U : Matrix (Fin m) (Fin m) D := Matrix.of fun i j ↦ if e.symm i = j then (1 : D) else 0
  have hU1 : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e a)]
    · by_cases hab : a = b
      · subst hab; simp [U]
      · simp [U, hab]
    · intro x _ hx
      have hne : e.symm x ≠ a := fun h ↦ hx (by rw [← h, Equiv.apply_symm_apply])
      simp [U, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPct : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
  refine ⟨P * Uᴴ, ?_, ?_⟩
  · change (P * Uᴴ)ᴴ * (P * Uᴴ) = Matrix.reindex e e P
    calc (P * Uᴴ)ᴴ * (P * Uᴴ) = U * (Pᴴ * P) * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hPct, hP.isIdempotentElem.eq]
      _ = Matrix.reindex e e P := by
          ext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
            · simp [U]
            · intro a _ ha; simp [U, ha.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b _ hb; simp [U, hb.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
  · change (P * Uᴴ) * (P * Uᴴ)ᴴ = P
    calc (P * Uᴴ) * (P * Uᴴ)ᴴ = P * (Uᴴ * U) * Pᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = P := by rw [hU1, Matrix.mul_one, hPct, hP.isIdempotentElem.eq]

/-- Block diagonal of two star projections maps to the sum of their `OrderedK0` classes. -/
lemma k0OfProj_finBlockDiag {D : Type*} [CStarAlgebra D] {m n : ℕ}
    (P : Matrix (Fin m) (Fin m) D) (hP : IsStarProjection P)
    (Q : Matrix (Fin n) (Fin n) D) (hQ : IsStarProjection Q) :
    StarProjection.k0OfProj (Matrix.finBlockDiag P Q)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP hQ) =
      StarProjection.k0OfProj P hP + StarProjection.k0OfProj Q hQ := by
  change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
    ((StarProjection.MatrixProjection.mk P hP).blockSum
      (StarProjection.MatrixProjection.mk Q hQ))) = _
  rw [StarProjection.ProjectionMonoid.mk_blockSum, map_add]; rfl

/-- Standard $2n \times 2n$ diagonal projection $\mathrm{diag}(1_n, 0_n)$ over `Unitization ℂ A`. -/
def blockProj (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A) :=
  Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A))
    (0 : Matrix (Fin n) (Fin n) (Unitization ℂ A))

/-- Definitional unfolding of `blockProj n A` as `Matrix.finBlockDiag 1 0`. -/
lemma blockProj_def (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    blockProj n A = Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) (Unitization ℂ A))
      (0 : Matrix (Fin n) (Fin n) (Unitization ℂ A)) := rfl

/-- `blockProj n A` is a star projection. -/
lemma isStarProjection_blockProj (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    IsStarProjection (blockProj n A) :=
  StarProjection.MatrixProjection.isStarProjection_finBlockDiag (.one _) (.zero _)

/-- `Unitization.starMap f` maps `blockProj n A` entrywise to `blockProj n B`. -/
lemma blockProj_map_starMap {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (n : ℕ) :
    (blockProj n A).map (Unitization.starMap f) = blockProj n B := by
  refine Matrix.ext fun a b ↦ ?_
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · rw [Matrix.map_apply, blockProj_def, blockProj_def, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_castAdd]
    simp only [Matrix.one_apply]; split_ifs <;> simp
  · rw [Matrix.map_apply, blockProj_def, blockProj_def, Matrix.finBlockDiag_castAdd_natAdd,
      Matrix.finBlockDiag_castAdd_natAdd, map_zero]
  · rw [Matrix.map_apply, blockProj_def, blockProj_def, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_natAdd_castAdd, map_zero]
  · rw [Matrix.map_apply, blockProj_def, blockProj_def, Matrix.finBlockDiag_natAdd_natAdd,
      Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply, Matrix.zero_apply, map_zero]

/-- Every entry of `blockProj n A` lies in the scalar copy `Unitization.inl ℂ`. -/
lemma blockProj_apply_eq_inl_fst (n : ℕ) (A : Type*) [NonUnitalCStarAlgebra A]
    (a b : Fin (n + n)) :
    blockProj n A a b = Unitization.inl (blockProj n A a b).fst := by
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · rw [blockProj_def, Matrix.finBlockDiag_castAdd_castAdd]
    simp only [Matrix.one_apply]; split_ifs <;> simp [Unitization.inl_one]
  · rw [blockProj_def, Matrix.finBlockDiag_castAdd_natAdd]; simp
  · rw [blockProj_def, Matrix.finBlockDiag_natAdd_castAdd]; simp
  · rw [blockProj_def, Matrix.finBlockDiag_natAdd_natAdd]; simp

/-- Interleaving equivalence `Fin ((m + m) + (n + n)) ≃ Fin ((m + n) + (m + n))` grouping the
first blocks `(m, n)` together and the second blocks `(m, n)` together. -/
def interleaveEquiv (m n : ℕ) : Fin ((m + m) + (n + n)) ≃ Fin ((m + n) + (m + n)) where
  toFun := Fin.addCases
    (Fin.addCases (fun i ↦ Fin.castAdd (m + n) (Fin.castAdd n i))
      (fun i ↦ Fin.natAdd (m + n) (Fin.castAdd n i)))
    (Fin.addCases (fun j ↦ Fin.castAdd (m + n) (Fin.natAdd m j))
      (fun j ↦ Fin.natAdd (m + n) (Fin.natAdd m j)))
  invFun := Fin.addCases
    (Fin.addCases (fun i ↦ Fin.castAdd (n + n) (Fin.castAdd m i))
      (fun j ↦ Fin.natAdd (m + m) (Fin.castAdd n j)))
    (Fin.addCases (fun i ↦ Fin.castAdd (n + n) (Fin.natAdd m i))
      (fun j ↦ Fin.natAdd (m + m) (Fin.natAdd n j)))
  left_inv x := by
    refine Fin.addCases (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_))
      (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)) x <;>
    simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv x := by
    refine Fin.addCases (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
      (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)) x <;>
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- Inverse of `interleaveEquiv m n` on the first $(m)$ sub-block of the first block. -/
@[simp] lemma interleaveEquiv_symm_castAdd_castAdd (m n : ℕ) (i : Fin m) :
    (interleaveEquiv m n).symm (Fin.castAdd (m + n) (Fin.castAdd n i)) =
      Fin.castAdd (n + n) (Fin.castAdd m i) := by
  exact (interleaveEquiv m n).symm_apply_eq.mpr (by
    dsimp only [interleaveEquiv, Equiv.coe_fn_mk]
    simp only [Fin.addCases_left])

/-- Inverse of `interleaveEquiv m n` on the second $(n)$ sub-block of the first block. -/
@[simp] lemma interleaveEquiv_symm_castAdd_natAdd (m n : ℕ) (j : Fin n) :
    (interleaveEquiv m n).symm (Fin.castAdd (m + n) (Fin.natAdd m j)) =
      Fin.natAdd (m + m) (Fin.castAdd n j) := by
  exact (interleaveEquiv m n).symm_apply_eq.mpr (by
    dsimp only [interleaveEquiv, Equiv.coe_fn_mk]
    simp only [Fin.addCases_left, Fin.addCases_right])

/-- Inverse of `interleaveEquiv m n` on the first $(m)$ sub-block of the second block. -/
lemma interleaveEquiv_symm_natAdd_castAdd (m n : ℕ) (i : Fin m) :
    (interleaveEquiv m n).symm (Fin.natAdd (m + n) (Fin.castAdd n i)) =
      Fin.castAdd (n + n) (Fin.natAdd m i) := by
  exact (interleaveEquiv m n).symm_apply_eq.mpr (by
    dsimp only [interleaveEquiv, Equiv.coe_fn_mk]
    simp only [Fin.addCases_left, Fin.addCases_right])

/-- Inverse of `interleaveEquiv m n` on the second $(n)$ sub-block of the second block. -/
lemma interleaveEquiv_symm_natAdd_natAdd (m n : ℕ) (j : Fin n) :
    (interleaveEquiv m n).symm (Fin.natAdd (m + n) (Fin.natAdd m j)) =
      Fin.natAdd (m + m) (Fin.natAdd n j) := by
  exact (interleaveEquiv m n).symm_apply_eq.mpr (by
    dsimp only [interleaveEquiv, Equiv.coe_fn_mk]
    simp only [Fin.addCases_right])

/-- Under `interleaveEquiv m n`, `finBlockDiag (blockProj m A) (blockProj n A)` becomes
`blockProj (m + n) A`. -/
lemma reindex_interleaveEquiv_blockProj {A : Type*} [NonUnitalCStarAlgebra A] (m n : ℕ) :
    Matrix.reindex (interleaveEquiv m n) (interleaveEquiv m n)
      (Matrix.finBlockDiag (blockProj m A) (blockProj n A)) = blockProj (m + n) A := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases
    (Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_))
    (Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_)) a <;>
  refine Fin.addCases
    (Fin.addCases (fun k₁ ↦ ?_) (fun l₁ ↦ ?_))
    (Fin.addCases (fun k₂ ↦ ?_) (fun l₂ ↦ ?_)) b <;>
  simp only [interleaveEquiv_symm_castAdd_castAdd, interleaveEquiv_symm_castAdd_natAdd,
    interleaveEquiv_symm_natAdd_castAdd, interleaveEquiv_symm_natAdd_natAdd, blockProj_def,
    Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_natAdd,
    Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply,
    Matrix.one_apply]
  · simp only [Fin.castAdd_inj]
  · simp [Fin.ext_iff, Nat.ne_of_lt (lt_of_lt_of_le i₁.isLt (Nat.le_add_right m l₁.val))]
  · simp [Fin.ext_iff, Nat.ne_of_gt (lt_of_lt_of_le k₁.isLt (Nat.le_add_right m j₁.val))]
  · simp only [Fin.natAdd_inj]

/-- Under `interleaveEquiv m n`,
`blockDiagUnitary (blockDiagUnitary u₁ u₂) (blockDiagUnitary v₁ v₂)`
becomes `blockDiagUnitary (blockDiagUnitary u₁ v₁) (blockDiagUnitary u₂ v₂)`. -/
lemma reindexUnitary_interleaveEquiv_blockDiag {D : Type*} [CStarAlgebra D] {m n : ℕ}
    (u₁ u₂ : unitary (CStarMatrix (Fin m) (Fin m) D))
    (v₁ v₂ : unitary (CStarMatrix (Fin n) (Fin n) D)) :
    reindexUnitary (interleaveEquiv m n)
      (blockDiagUnitary (blockDiagUnitary u₁ u₂) (blockDiagUnitary v₁ v₂)) =
      blockDiagUnitary (blockDiagUnitary u₁ v₁) (blockDiagUnitary u₂ v₂) := by
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  rw [coe_reindexUnitary_apply]
  refine Fin.addCases
    (Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_))
    (Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_)) a <;>
  refine Fin.addCases
    (Fin.addCases (fun k₁ ↦ ?_) (fun l₁ ↦ ?_))
    (Fin.addCases (fun k₂ ↦ ?_) (fun l₂ ↦ ?_)) b <;>
  simp only [interleaveEquiv_symm_castAdd_castAdd, interleaveEquiv_symm_castAdd_natAdd,
    interleaveEquiv_symm_natAdd_castAdd, interleaveEquiv_symm_natAdd_natAdd,
    blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
    blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]

end IndexHelpers

/-! ### Half-Exactness of `NonUnitalK0` and `NonUnitalK1` -/

section HalfExactness

variable {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra Q]

/-- **Half-exactness of `NonUnitalK0`**: for any short exact sequence
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$, $\ker q_* = \mathrm{range}\, j_*$. -/
theorem NonUnitalK0.halfExact {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (y : NonUnitalK0 E) :
    NonUnitalK0.map q y = 0 ↔ y ∈ Set.range (NonUnitalK0.map j) := by
  constructor
  · intro hqy
    obtain ⟨N, r, hrN, P, hP, hPfst, hy⟩ := NonUnitalK0.exists_standard_rep y
    let srE : Matrix (Fin N) (Fin N) (Unitization ℂ E) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ E))
    let srI : Matrix (Fin N) (Fin N) (Unitization ℂ I) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ I))
    let srQ : Matrix (Fin N) (Fin N) (Unitization ℂ Q) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ Q))
    have hsrE : IsStarProjection srE :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ E)) (isStarProjection_scalarProjComplex N r)
    have hsrI : IsStarProjection srI :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ I)) (isStarProjection_scalarProjComplex N r)
    have hsrQ : IsStarProjection srQ :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ Q)) (isStarProjection_scalarProjComplex N r)
    have hsr_j : srI.map (Unitization.starMap j) = srE :=
      Matrix.ext fun _ _ ↦ by
        simp [srI, srE, StarAlgHom.ofId_apply, Unitization.algebraMap_eq_inl]
    have hsr_q : srE.map (Unitization.starMap q) = srQ :=
      Matrix.ext fun _ _ ↦ by
        simp [srE, srQ, StarAlgHom.ofId_apply, Unitization.algebraMap_eq_inl]
    have hq_eq : StarProjection.k0OfProj (P.map (Unitization.starMap q))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) =
        StarProjection.k0OfProj srQ hsrQ := by
      have hval : (NonUnitalK0.map q y).val = 0 := congrArg Subtype.val hqy
      change StarProjection.OrderedK0.map (Unitization.starMap q) y.val = 0 at hval
      rw [hy, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at hval
      have hsr_eq : StarProjection.k0OfProj (srE.map (Unitization.starMap q))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsrE) =
          StarProjection.k0OfProj srQ hsrQ := by simp only [hsr_q]
      rw [hsr_eq] at hval
      exact sub_eq_zero.mp hval
    obtain ⟨m, hmvN⟩ := orderedK0_eq_implies_padOne_mvN
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) hsrQ hq_eq
    let PE1 := Matrix.finBlockDiag P (1 : Matrix (Fin m) (Fin m) (Unitization ℂ E))
    let SI1 := Matrix.finBlockDiag srI (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I))
    let SE1 := Matrix.finBlockDiag srE (1 : Matrix (Fin m) (Fin m) (Unitization ℂ E))
    let SQ1 := Matrix.finBlockDiag srQ (1 : Matrix (Fin m) (Fin m) (Unitization ℂ Q))
    have hPE1 : IsStarProjection PE1 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.one _)
    have hSI1 : IsStarProjection SI1 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrI (.one _)
    have hSE1 : IsStarProjection SE1 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrE (.one _)
    have hSQ1 : IsStarProjection SQ1 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrQ (.one _)
    have hPE1_q : PE1.map (Unitization.starMap q) =
        Matrix.finBlockDiag (P.map (Unitization.starMap q)) 1 := by
      rw [show PE1 = Matrix.finBlockDiag P 1 from rfl, Matrix.map_finBlockDiag, matrix_map_one]
    obtain ⟨WQ, hWQ1, hWQ2, hWQconj⟩ := mvN_to_twoByTwo_unitary
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) (.one _))
      hSQ1 hmvN
    let uQ := matrixToUnitary WQ hWQ1 hWQ2
    obtain ⟨Z, hZq⟩ := exists_lift_blockDiag_inv hq uQ
    let ZM := unitaryToMatrix Z
    have hZ1 : ZMᴴ * ZM = 1 := unitaryToMatrix_conjTranspose_mul Z
    have hZ_q : ZM.map (Unitization.starMap q) = Matrix.finBlockDiag WQ WQᴴ := by
      rw [unitaryToMatrix_map, hZq, unitaryToMatrix_blockDiag, unitaryToMatrix_inv]
      rfl
    let PE2 := Matrix.finBlockDiag PE1
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E))
    let SI2 := Matrix.finBlockDiag SI1
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I))
    let SE2 := Matrix.finBlockDiag SE1
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E))
    let SQ2 := Matrix.finBlockDiag SQ1
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ Q))
    let PE3 := Matrix.finBlockDiag PE2
      (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ E))
    let SI3 := Matrix.finBlockDiag SI2
      (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ I))
    let SE3 := Matrix.finBlockDiag SE2
      (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ E))
    let SQ3 := Matrix.finBlockDiag SQ2
      (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ Q))
    have hPE2 : IsStarProjection PE2 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPE1 (.zero _)
    have hPE3 : IsStarProjection PE3 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPE2 (.zero _)
    have hSI2 : IsStarProjection SI2 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSI1 (.zero _)
    have hSI3 : IsStarProjection SI3 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSI2 (.zero _)
    have hSE2 : IsStarProjection SE2 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSE1 (.zero _)
    have hSE3 : IsStarProjection SE3 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSE2 (.zero _)
    let P' := ZM * PE3 * ZMᴴ
    have hP' : IsStarProjection P' := isStarProjection_unitary_conj hZ1 hPE3
    have hP'_q : P'.map (Unitization.starMap q) = SQ3 := by
      have hz1 : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E)).map
          (Unitization.starMap q) = 0 := Matrix.ext fun _ _ ↦ by simp
      have hz2 : (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
          (Unitization ℂ E)).map (Unitization.starMap q) = 0 := Matrix.ext fun _ _ ↦ by simp
      rw [show P' = ZM * PE3 * ZMᴴ from rfl, matrix_map_mul, matrix_map_mul,
        matrix_map_conjTranspose, hZ_q]
      have hPE3q : PE3.map (Unitization.starMap q) =
          Matrix.finBlockDiag (Matrix.finBlockDiag
            (Matrix.finBlockDiag (P.map (Unitization.starMap q)) 1) 0) 0 := by
        rw [show PE3 = Matrix.finBlockDiag PE2 0 from rfl, Matrix.map_finBlockDiag, hz2,
          show PE2 = Matrix.finBlockDiag PE1 0 from rfl, Matrix.map_finBlockDiag, hz1, hPE1_q]
      rw [hPE3q, finBlockDiag_conjTranspose, finBlockDiag_mul, finBlockDiag_mul, Matrix.mul_zero,
        Matrix.zero_mul, hWQconj]
    have hSQ3_inl : ∀ a b, SQ3 a b = Unitization.inl (SQ3 a b).fst := fun a b ↦ by
      refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
        (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
      · rw [show SQ3 = Matrix.finBlockDiag SQ2 0 from rfl, Matrix.finBlockDiag_castAdd_castAdd]
        refine Fin.addCases (fun c₁ ↦ Fin.addCases (fun d₁ ↦ ?_) (fun d₂ ↦ ?_) b₁)
          (fun c₂ ↦ Fin.addCases (fun d₁ ↦ ?_) (fun d₂ ↦ ?_) b₁) a₁
        · rw [show SQ2 = Matrix.finBlockDiag SQ1 0 from rfl, Matrix.finBlockDiag_castAdd_castAdd]
          refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d₁)
            (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d₁) c₁
          · rw [show SQ1 = Matrix.finBlockDiag srQ 1 from rfl, Matrix.finBlockDiag_castAdd_castAdd]
            simp [srQ, StarAlgHom.ofId_apply, Unitization.algebraMap_eq_inl]
          · rw [show SQ1 = Matrix.finBlockDiag srQ 1 from rfl, Matrix.finBlockDiag_castAdd_natAdd]
            simp
          · rw [show SQ1 = Matrix.finBlockDiag srQ 1 from rfl, Matrix.finBlockDiag_natAdd_castAdd]
            simp
          · rw [show SQ1 = Matrix.finBlockDiag srQ 1 from rfl, Matrix.finBlockDiag_natAdd_natAdd]
            simp only [Matrix.one_apply]; split_ifs <;> simp [Unitization.inl_one]
        · rw [show SQ2 = Matrix.finBlockDiag SQ1 0 from rfl, Matrix.finBlockDiag_castAdd_natAdd]
          simp
        · rw [show SQ2 = Matrix.finBlockDiag SQ1 0 from rfl, Matrix.finBlockDiag_natAdd_castAdd]
          simp
        · rw [show SQ2 = Matrix.finBlockDiag SQ1 0 from rfl, Matrix.finBlockDiag_natAdd_natAdd]
          simp
      · rw [show SQ3 = Matrix.finBlockDiag SQ2 0 from rfl, Matrix.finBlockDiag_castAdd_natAdd]
        simp
      · rw [show SQ3 = Matrix.finBlockDiag SQ2 0 from rfl, Matrix.finBlockDiag_natAdd_castAdd]
        simp
      · rw [show SQ3 = Matrix.finBlockDiag SQ2 0 from rfl, Matrix.finBlockDiag_natAdd_natAdd]
        simp
    have hP'_lift : ∀ a b, ∃ z : Unitization ℂ I, Unitization.starMap j z = P' a b := fun a b ↦ by
      apply (starMap_exact_iff hexact (P' a b)).mp
      have h := congrFun (congrFun hP'_q a) b
      rw [Matrix.map_apply] at h
      rw [← unitization_starMap_fst q (P' a b), h]
      exact hSQ3_inl a b
    choose PI_raw hPI_eq using hP'_lift
    let PI := Matrix.of PI_raw
    have hPI_map : PI.map (Unitization.starMap j) = P' := Matrix.ext hPI_eq
    have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
    have hmat_inj : Function.Injective (Matrix.map · (Unitization.starMap j) :
        Matrix (Fin (((N + m) + (N + m)) + ((N + m) + (N + m))))
          (Fin (((N + m) + (N + m)) + ((N + m) + (N + m)))) (Unitization ℂ I) → _) :=
      fun X Y hXY ↦ Matrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
    have hPI : IsStarProjection PI := by
      refine ⟨hmat_inj ?_, hmat_inj ?_⟩
      · change (PI * PI).map (Unitization.starMap j) = PI.map (Unitization.starMap j)
        rw [matrix_map_mul, hPI_map, hP'.isIdempotentElem.eq]
      · change (star PI).map (Unitization.starMap j) = PI.map (Unitization.starMap j)
        rw [Matrix.star_eq_conjTranspose, matrix_map_conjTranspose, hPI_map,
          ← Matrix.star_eq_conjTranspose, hP'.isSelfAdjoint.star_eq]
    have hSI3_j : SI3.map (Unitization.starMap j) = SE3 := by
      have hz1 : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I)).map
          (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
      have hz2 : (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
          (Unitization ℂ I)).map (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
      rw [show SI3 = Matrix.finBlockDiag SI2 0 from rfl, Matrix.map_finBlockDiag, hz2,
        show SI2 = Matrix.finBlockDiag SI1 0 from rfl, Matrix.map_finBlockDiag, hz1,
        show SI1 = Matrix.finBlockDiag srI 1 from rfl, Matrix.map_finBlockDiag, hsr_j,
        matrix_map_one]
    have hSE3_q : SE3.map (Unitization.starMap q) = SQ3 := by
      have hz1 : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E)).map
          (Unitization.starMap q) = 0 := Matrix.ext fun _ _ ↦ by simp
      have hz2 : (0 : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
          (Unitization ℂ E)).map (Unitization.starMap q) = 0 := Matrix.ext fun _ _ ↦ by simp
      rw [show SE3 = Matrix.finBlockDiag SE2 0 from rfl, Matrix.map_finBlockDiag, hz2,
        show SE2 = Matrix.finBlockDiag SE1 0 from rfl, Matrix.map_finBlockDiag, hz1,
        show SE1 = Matrix.finBlockDiag srE 1 from rfl, Matrix.map_finBlockDiag, hsr_q,
        matrix_map_one]
    have hPI_fst : PI.map (Unitization.fstStarAlgHom ℂ I) =
        SI3.map (Unitization.fstStarAlgHom ℂ I) := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.map_apply, Unitization.fstStarAlgHom_apply]
      rw [← unitization_starMap_fst j (PI a b), ← unitization_starMap_fst q,
        ← unitization_starMap_fst j (SI3 a b), ← unitization_starMap_fst q]
      have h1 := congrFun (congrFun hPI_map a) b
      have h2 := congrFun (congrFun hP'_q a) b
      have h3 := congrFun (congrFun hSI3_j a) b
      have h4 := congrFun (congrFun hSE3_q a) b
      simp only [Matrix.map_apply] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    have hker : StarProjection.OrderedK0.map (Unitization.fstStarAlgHom ℂ I)
        (StarProjection.k0OfProj PI hPI - StarProjection.k0OfProj SI3 hSI3) = 0 := by
      rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
      simp only [hPI_fst, sub_self]
    refine ⟨⟨StarProjection.k0OfProj PI hPI - StarProjection.k0OfProj SI3 hSI3, hker⟩, ?_⟩
    apply Subtype.ext
    change StarProjection.OrderedK0.map (Unitization.starMap j)
      (StarProjection.k0OfProj PI hPI - StarProjection.k0OfProj SI3 hSI3) = y.val
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj, hy]
    have heq1 : StarProjection.k0OfProj (PI.map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hPI) =
        StarProjection.k0OfProj PE3 hPE3 := by
      have h1 : StarProjection.k0OfProj (PI.map (Unitization.starMap j))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hPI) =
          StarProjection.k0OfProj P' hP' := by simp only [hPI_map]
      rw [h1]
      exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv (mvN_of_unitary_conj hZ1 hPE3)
    have heq2 : StarProjection.k0OfProj (SI3.map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hSI3) =
        StarProjection.k0OfProj SE3 hSE3 := by simp only [hSI3_j]
    rw [heq1, heq2]
    rw [k0OfProj_finBlockDiag_zero PE2 hPE2, k0OfProj_finBlockDiag_zero PE1 hPE1,
      k0OfProj_finBlockDiag_one P hP, k0OfProj_finBlockDiag_zero SE2 hSE2,
      k0OfProj_finBlockDiag_zero SE1 hSE1, k0OfProj_finBlockDiag_one srE hsrE]
    abel
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp]
    have h0 : q.comp j = 0 := by ext a; exact (hexact (j a)).mpr ⟨a, rfl⟩
    rw [h0]
    apply Subtype.ext
    change StarProjection.OrderedK0.map (Unitization.starMap (0 : I →⋆ₙₐ[ℂ] Q)) x.val = 0
    rw [starMap_zero_eq]
    have hcomp := orderedK0_map_comp_eq (StarAlgHom.ofId ℂ (Unitization ℂ Q))
      (Unitization.fstStarAlgHom ℂ I)
      ((StarAlgHom.ofId ℂ (Unitization ℂ Q)).comp (Unitization.fstStarAlgHom ℂ I)) (fun _ ↦ rfl)
    rw [← DFunLike.congr_fun hcomp x.val, AddMonoidHom.comp_apply, x.val_mem, map_zero]

/-- **Half-exactness of `NonUnitalK1`**: for any short exact sequence
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$, $\ker q_* = \mathrm{range}\, j_*$. -/
theorem NonUnitalK1.halfExact {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (y : NonUnitalK1 E) :
    NonUnitalK1.map q y = 0 ↔ y ∈ Set.range (NonUnitalK1.map j) := by
  let _ : PartialOrder (Unitization ℂ I) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ I) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  constructor
  · intro hqy
    obtain ⟨n, u, _, rfl⟩ := NonUnitalK1.exists_unitary_fst_eq_one y
    change K1Group.map (Unitization.starMap q) (k1OfUnitary u) = 0 at hqy
    rw [K1Group.map_k1OfUnitary,
      show (0 : K1Group (Unitization ℂ Q)) =
        k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) (Unitization ℂ Q))) from rfl,
      k1OfUnitary_eq_k1OfUnitary_iff] at hqy
    rcases hqy with ⟨N, hn, _, hmem⟩
    rw [padOne_one, inv_one, mul_one, ← mapMatrixUnitary_padOne] at hmem
    let uN := padOne hn u
    obtain ⟨v, hv_mem, hvq⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
      (matrixMapStarAlgHom_surjective N (unitization_starMap_surjective hq)) hmem
    change mapMatrixUnitary N (Unitization.starMap q) v = _ at hvq
    let w := v⁻¹ * uN
    have hwq : mapMatrixUnitary N (Unitization.starMap q) w = 1 := by
      rw [map_mul, map_inv, hvq, inv_mul_cancel]
    have hw_lift : ∀ a b, ∃ z : Unitization ℂ I,
        Unitization.starMap j z = (w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b := by
      intro a b
      apply (starMap_exact_iff hexact _).mp
      have h := congrFun (congrFun (congrArg Subtype.val hwq) a) b
      have hfst : ((w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b).fst =
          (Unitization.starMap q ((w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b)).fst :=
        (unitization_starMap_fst q _).symm
      rw [coe_mapMatrixUnitary_apply, OneMemClass.coe_one, CStarMatrix.one_apply] at h
      rw [hfst, h]; split_ifs <;> simp [Unitization.inl_one]
    choose wI hwI using hw_lift
    have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
    let uI : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)) :=
      ⟨CStarMatrix.ofMatrix (Matrix.of wI), by
        have hmap : matrixMapStarAlgHom N (Unitization.starMap j)
            (CStarMatrix.ofMatrix (Matrix.of wI)) = (w : _) := CStarMatrix.ext hwI
        have hm_inj : Function.Injective (matrixMapStarAlgHom N (Unitization.starMap j)) :=
          fun X Y hXY ↦ CStarMatrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
        rw [Unitary.mem_iff]
        refine ⟨hm_inj ?_, hm_inj ?_⟩
        · rw [map_mul, map_star, map_one, hmap, w.property.1]
        · rw [map_mul, map_star, map_one, hmap, w.property.2]⟩
    refine ⟨k1OfUnitary uI, ?_⟩
    change k1OfUnitary (mapMatrixUnitary N (Unitization.starMap j) uI) = k1OfUnitary u
    have hmap : mapMatrixUnitary N (Unitization.starMap j) uI = w :=
      Subtype.ext (CStarMatrix.ext hwI)
    rw [hmap, show w = v⁻¹ * uN from rfl, k1OfUnitary_mul, k1OfUnitary_inv,
      k1OfUnitary_eq_zero_of_mem_pathComponentOne hv_mem, neg_zero, zero_add,
      show uN = padOne hn u from rfl, k1OfUnitary_padOne]
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp]
    have h0 : q.comp j = 0 := by ext a; exact (hexact (j a)).mpr ⟨a, rfl⟩
    rw [h0]
    let x' : K1Group (Unitization ℂ I) := x
    change K1Group.map (Unitization.starMap (0 : I →⋆ₙₐ[ℂ] Q)) x' = 0
    rw [starMap_zero_eq, K1Group.map_comp, AddMonoidHom.comp_apply,
      NonUnitalK1.k1Group_complex_eq_zero (K1Group.map (Unitization.fstStarAlgHom ℂ I) x'),
      map_zero]

end HalfExactness

/-! ### The Connecting Index Map $\partial_1 : K_1(Q) \to_+ K_0(I)$ -/

section IndexMap

variable {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra Q]

/-- Given any unitary $W \in \mathcal{U}(M_{2n}(E^{+1}))$ lifting $\mathrm{diag}(u, u^{-1})$,
$W \cdot \mathrm{diag}(1_n, 0_n) \cdot W^*$ pulls back uniquely to a projection $P_I \in
M_{2n}(I^{+1})$ with the same scalar part as $\mathrm{diag}(1_n, 0_n)$. -/
lemma exists_indexProj_of_lift {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))}
    {W : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))}
    (hW : mapMatrixUnitary (n + n) (Unitization.starMap q) W = blockDiagUnitary u u⁻¹) :
    ∃ P : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I),
      IsStarProjection P ∧
      P.map (Unitization.starMap j) =
        unitaryToMatrix W * blockProj n E * (unitaryToMatrix W)ᴴ ∧
      P.map (Unitization.fstStarAlgHom ℂ I) =
        (blockProj n I).map (Unitization.fstStarAlgHom ℂ I) := by
  let WM := unitaryToMatrix W
  have hW1 : WMᴴ * WM = 1 := unitaryToMatrix_conjTranspose_mul W
  let PE := WM * blockProj n E * WMᴴ
  have hPE : IsStarProjection PE :=
    isStarProjection_unitary_conj hW1 (isStarProjection_blockProj n E)
  have hPE_q : PE.map (Unitization.starMap q) = blockProj n Q := by
    rw [show PE = WM * blockProj n E * WMᴴ from rfl, matrix_map_mul, matrix_map_mul,
      matrix_map_conjTranspose, unitaryToMatrix_map, hW, blockProj_map_starMap,
      unitaryToMatrix_blockDiag, unitaryToMatrix_inv]
    rw [blockProj_def, finBlockDiag_conjTranspose, finBlockDiag_mul, finBlockDiag_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, unitaryToMatrix_mul_conjTranspose]
  have hlift : ∀ a b, ∃ z : Unitization ℂ I, Unitization.starMap j z = PE a b := fun a b ↦ by
    apply (starMap_exact_iff hexact (PE a b)).mp
    have h := congrFun (congrFun hPE_q a) b
    rw [Matrix.map_apply] at h
    rw [← unitization_starMap_fst q (PE a b), h]
    exact blockProj_apply_eq_inl_fst n Q a b
  choose PRaw hP_eq using hlift
  let P := Matrix.of PRaw
  have hP_map : P.map (Unitization.starMap j) = PE := Matrix.ext hP_eq
  have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hmat_inj : Function.Injective (Matrix.map · (Unitization.starMap j) :
      Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I) → _) :=
    fun X Y hXY ↦ Matrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
  have hP : IsStarProjection P := by
    refine ⟨hmat_inj ?_, hmat_inj ?_⟩
    · change (P * P).map (Unitization.starMap j) = P.map (Unitization.starMap j)
      rw [matrix_map_mul, hP_map, hPE.isIdempotentElem.eq]
    · change (star P).map (Unitization.starMap j) = P.map (Unitization.starMap j)
      rw [Matrix.star_eq_conjTranspose, matrix_map_conjTranspose, hP_map,
        ← Matrix.star_eq_conjTranspose, hPE.isSelfAdjoint.star_eq]
  have hPfst : P.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I) := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.map_apply, Unitization.fstStarAlgHom_apply]
    rw [← unitization_starMap_fst j (P a b), ← unitization_starMap_fst q,
      ← unitization_starMap_fst j (blockProj n I a b), ← unitization_starMap_fst q]
    have h1 := congrFun (congrFun hP_map a) b
    have h2 := congrFun (congrFun hPE_q a) b
    have h3 := congrFun (congrFun (blockProj_map_starMap j n) a) b
    have h4 := congrFun (congrFun (blockProj_map_starMap q n) a) b
    simp only [Matrix.map_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  exact ⟨P, hP, hP_map, hPfst⟩

/-- The `NonUnitalK0 I` element determined by a projection pullback `P` of `W * blockProj * Wᴴ`. -/
def indexElemOfProj (n : ℕ) (P : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I))
    (hP : IsStarProjection P)
    (hPfst : P.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I)) :
    NonUnitalK0 I :=
  ⟨StarProjection.k0OfProj P hP -
      StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I), by
    rw [AddMonoidHom.mem_ker, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj]
    simp only [hPfst, sub_self]⟩

/-- Underlying `OrderedK0` class of `indexElemOfProj n P hP hPfst`. -/
lemma indexElemOfProj_val (n : ℕ) (P : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I))
    (hP : IsStarProjection P)
    (hPfst : P.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I)) :
    (indexElemOfProj n P hP hPfst).val =
      StarProjection.k0OfProj P hP -
        StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I) := rfl

/-- Any two lifts $W_1, W_2$ of $\mathrm{diag}(u, u^{-1})$ produce the same class in
`NonUnitalK0 I`. -/
lemma indexElemOfProj_eq_of_lift {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))}
    {W₁ W₂ : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))}
    (hW₁ : mapMatrixUnitary (n + n) (Unitization.starMap q) W₁ = blockDiagUnitary u u⁻¹)
    (hW₂ : mapMatrixUnitary (n + n) (Unitization.starMap q) W₂ = blockDiagUnitary u u⁻¹)
    {P₁ P₂ : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I)}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁_map : P₁.map (Unitization.starMap j) =
      unitaryToMatrix W₁ * blockProj n E * (unitaryToMatrix W₁)ᴴ)
    (hP₂_map : P₂.map (Unitization.starMap j) =
      unitaryToMatrix W₂ * blockProj n E * (unitaryToMatrix W₂)ᴴ)
    (hP₁_fst : P₁.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I))
    (hP₂_fst : P₂.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I)) :
    indexElemOfProj n P₁ hP₁ hP₁_fst = indexElemOfProj n P₂ hP₂ hP₂_fst := by
  let V := W₂ * W₁⁻¹
  have hVq : mapMatrixUnitary (n + n) (Unitization.starMap q) V = 1 := by
    rw [map_mul, map_inv, hW₁, hW₂, mul_inv_cancel]
  have hV_lift : ∀ a b, ∃ z : Unitization ℂ I,
      Unitization.starMap j z = unitaryToMatrix V a b := fun a b ↦ by
    apply (starMap_exact_iff hexact _).mp
    have h := congrFun (congrFun (congrArg Subtype.val hVq) a) b
    rw [coe_mapMatrixUnitary_apply, OneMemClass.coe_one, CStarMatrix.one_apply] at h
    rw [← unitization_starMap_fst q (unitaryToMatrix V a b)]
    change Unitization.starMap q ((V : CStarMatrix (Fin (n + n)) (Fin (n + n))
        (Unitization ℂ E)) a b) =
      Unitization.inl (Unitization.starMap q ((V : CStarMatrix (Fin (n + n)) (Fin (n + n))
        (Unitization ℂ E)) a b)).fst
    rw [h]; split_ifs <;> simp [Unitization.inl_one]
  choose VIRaw hVI_eq using hV_lift
  let VI := Matrix.of VIRaw
  have hVI_map : VI.map (Unitization.starMap j) = unitaryToMatrix V := Matrix.ext hVI_eq
  have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hmat_inj : Function.Injective (Matrix.map · (Unitization.starMap j) :
      Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I) → _) :=
    fun X Y hXY ↦ Matrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
  have hVI1 : VIᴴ * VI = 1 := by
    apply hmat_inj; dsimp only
    rw [matrix_map_mul, matrix_map_conjTranspose, hVI_map, matrix_map_one,
      unitaryToMatrix_conjTranspose_mul]
  have hVI_conj : VI * P₁ * VIᴴ = P₂ := by
    apply hmat_inj; dsimp only
    rw [matrix_map_mul, matrix_map_mul, matrix_map_conjTranspose, hVI_map, hP₁_map, hP₂_map]
    let M₁ := unitaryToMatrix W₁
    let M₂ := unitaryToMatrix W₂
    have hVM : unitaryToMatrix V = M₂ * M₁ᴴ := by
      rw [show V = W₂ * W₁⁻¹ from rfl, unitaryToMatrix_mul, unitaryToMatrix_inv]
    have hM1 : M₁ᴴ * M₁ = 1 := unitaryToMatrix_conjTranspose_mul W₁
    rw [hVM]
    calc M₂ * M₁ᴴ * (M₁ * blockProj n E * M₁ᴴ) * (M₂ * M₁ᴴ)ᴴ
        = M₂ * (M₁ᴴ * M₁) * blockProj n E * (M₁ᴴ * M₁) * M₂ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = M₂ * blockProj n E * M₂ᴴ := by rw [hM1, Matrix.mul_one, Matrix.mul_one]
  apply NonUnitalK0.ext
  rw [indexElemOfProj_val, indexElemOfProj_val]
  have hmv : StarProjection.k0OfProj (VI * P₁ * VIᴴ) (isStarProjection_unitary_conj hVI1 hP₁) =
      StarProjection.k0OfProj P₁ hP₁ :=
    StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv (mvN_of_unitary_conj hVI1 hP₁)
  have hcast : ∀ {X Y : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I)}
      (hX : IsStarProjection X) (hY : IsStarProjection Y),
      X = Y → StarProjection.k0OfProj X hX = StarProjection.k0OfProj Y hY := by
    rintro _ _ _ _ rfl; rfl
  rw [← hmv, hcast (isStarProjection_unitary_conj hVI1 hP₁) hP₂ hVI_conj]

/-- Canonical index image of a single unitary $u \in \mathcal{U}(M_n(Q^{+1}))$. -/
noncomputable def indexUnitary {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) :
    NonUnitalK0 I :=
  let hW := Classical.choose_spec (exists_lift_blockDiag_inv hq u)
  let hP := Classical.choose_spec (exists_indexProj_of_lift hj hexact hW)
  indexElemOfProj n _ hP.1 hP.2.2

/-- Characterization of `indexUnitary` using ANY unitary lift $W$ and projection pullback $P$. -/
lemma indexUnitary_eq_of_lift {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))}
    {W : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))}
    (hW : mapMatrixUnitary (n + n) (Unitization.starMap q) W = blockDiagUnitary u u⁻¹)
    {P : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I)}
    (hP : IsStarProjection P)
    (hP_map : P.map (Unitization.starMap j) =
      unitaryToMatrix W * blockProj n E * (unitaryToMatrix W)ᴴ)
    (hP_fst : P.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I)) :
    indexUnitary hj hq hexact u = indexElemOfProj n P hP hP_fst := by
  rw [indexUnitary]
  exact indexElemOfProj_eq_of_lift hj hexact
    (Classical.choose_spec (exists_lift_blockDiag_inv hq u)) hW
    (Classical.choose_spec (exists_indexProj_of_lift hj hexact
      (Classical.choose_spec (exists_lift_blockDiag_inv hq u)))).1 hP
    (Classical.choose_spec (exists_indexProj_of_lift hj hexact
      (Classical.choose_spec (exists_lift_blockDiag_inv hq u)))).2.1 hP_map
    (Classical.choose_spec (exists_indexProj_of_lift hj hexact
      (Classical.choose_spec (exists_lift_blockDiag_inv hq u)))).2.2 hP_fst

/-- `indexUnitary` vanishes on the identity matrix $1_n$. -/
lemma indexUnitary_one {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (n : ℕ) :
    indexUnitary hj hq hexact
      (1 : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) = 0 := by
  have hW : mapMatrixUnitary (n + n) (Unitization.starMap q)
      (1 : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))) =
      blockDiagUnitary (1 : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) 1⁻¹ := by
    rw [map_one, inv_one, blockDiagUnitary_one_one]
  have hP_map : (blockProj n I).map (Unitization.starMap j) =
      unitaryToMatrix (1 : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))) *
        blockProj n E *
      (unitaryToMatrix
        (1 : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ E))))ᴴ := by
    rw [unitaryToMatrix_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      blockProj_map_starMap]
  rw [indexUnitary_eq_of_lift hj hq hexact hW (isStarProjection_blockProj n I) hP_map rfl]
  apply Subtype.ext; exact sub_self _

/-- `indexUnitary` is invariant under multiplying by a unitary in $\mathcal{U}_0$. -/
lemma indexUnitary_eq_of_mul_inv_mem_pathComponentOne {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} {u v : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))}
    (hmem :
      let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
      u * v⁻¹ ∈
        Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q)))) :
    indexUnitary hj hq hexact u = indexUnitary hj hq hexact v := by
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  let z := v⁻¹ * u
  have hz_mem : z ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) := by
    have hconj : v⁻¹ * (u * v⁻¹) * v = z := by simp [z, mul_assoc]
    rw [← hconj]
    rcases hmem with ⟨γ⟩
    exact ⟨{ toFun := fun t ↦ v⁻¹ * γ t * v
             continuous_toFun := (continuous_const.mul γ.continuous).mul continuous_const
             source' := by simp [γ.source]
             target' := by simp [γ.target] }⟩
  have hz'_mem : v * z⁻¹ * v⁻¹ ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) := by
    rcases (Subgroup.inv_mem _ hz_mem) with ⟨γ⟩
    exact ⟨{ toFun := fun t ↦ v * γ t * v⁻¹
             continuous_toFun := (continuous_const.mul γ.continuous).mul continuous_const
             source' := by simp [γ.source]
             target' := by simp [γ.target] }⟩
  obtain ⟨Z₁, _, hZ₁⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
    (matrixMapStarAlgHom_surjective n (unitization_starMap_surjective hq)) hz_mem
  obtain ⟨Z₂, _, hZ₂⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
    (matrixMapStarAlgHom_surjective n (unitization_starMap_surjective hq)) hz'_mem
  obtain ⟨Wv, hWv⟩ := exists_lift_blockDiag_inv hq v
  obtain ⟨Pv, hPv, hPv_map, hPv_fst⟩ := exists_indexProj_of_lift hj hexact hWv
  let Wu := Wv * blockDiagUnitary Z₁ Z₂
  have hWu : mapMatrixUnitary (n + n) (Unitization.starMap q) Wu = blockDiagUnitary u u⁻¹ := by
    rw [map_mul, hWv]
    have hbdq : mapMatrixUnitary (n + n) (Unitization.starMap q) (blockDiagUnitary Z₁ Z₂) =
        blockDiagUnitary z (v * z⁻¹ * v⁻¹) := by
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      rw [coe_mapMatrixUnitary_apply]
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
      · rw [blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_castAdd, ← hZ₁]; rfl
      · rw [blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_castAdd_natAdd, map_zero]
      · rw [blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_castAdd, map_zero]
      · rw [blockDiagUnitary_natAdd_natAdd, blockDiagUnitary_natAdd_natAdd, ← hZ₂]; rfl
    rw [hbdq, ← blockDiagUnitary_mul]
    congr 1
    · dsimp only [z]; group
    · dsimp only [z]; group
  have hcomm : unitaryToMatrix (blockDiagUnitary Z₁ Z₂) * blockProj n E *
      (unitaryToMatrix (blockDiagUnitary Z₁ Z₂))ᴴ = blockProj n E := by
    rw [unitaryToMatrix_blockDiag, blockProj_def, finBlockDiag_conjTranspose, finBlockDiag_mul,
      finBlockDiag_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      unitaryToMatrix_mul_conjTranspose]
  have hPu_map : Pv.map (Unitization.starMap j) =
      unitaryToMatrix Wu * blockProj n E * (unitaryToMatrix Wu)ᴴ := by
    rw [hPv_map, show unitaryToMatrix Wu =
      unitaryToMatrix Wv * unitaryToMatrix (blockDiagUnitary Z₁ Z₂) from unitaryToMatrix_mul _ _]
    calc unitaryToMatrix Wv * blockProj n E * (unitaryToMatrix Wv)ᴴ
        = unitaryToMatrix Wv * (unitaryToMatrix (blockDiagUnitary Z₁ Z₂) * blockProj n E *
            (unitaryToMatrix (blockDiagUnitary Z₁ Z₂))ᴴ) * (unitaryToMatrix Wv)ᴴ := by rw [hcomm]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [indexUnitary_eq_of_lift hj hq hexact hWu hPv hPu_map hPv_fst,
    indexUnitary_eq_of_lift hj hq hexact hWv hPv hPv_map hPv_fst]

private lemma reindex_blockProj_sumCongr (A : Type*) [NonUnitalCStarAlgebra A]
    {m n : ℕ} (e : Fin m ≃ Fin n) :
    let e2 : Fin (m + m) ≃ Fin (n + n) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr e e).trans finSumFinEquiv)
    Matrix.reindex e2 e2 (blockProj m A) = blockProj n A := by
  intro e2
  have he2_cast (i : Fin n) : e2.symm (Fin.castAdd n i) = Fin.castAdd m (e.symm i) := by
    have h1 : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    rw [show e2.symm (Fin.castAdd n i) =
      finSumFinEquiv ((Equiv.sumCongr e.symm e.symm) (finSumFinEquiv.symm (Fin.castAdd n i)))
      from rfl, h1]
    rfl
  have he2_nat (i : Fin n) : e2.symm (Fin.natAdd n i) = Fin.natAdd m (e.symm i) := by
    have h1 : finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    rw [show e2.symm (Fin.natAdd n i) =
      finSumFinEquiv ((Equiv.sumCongr e.symm e.symm) (finSumFinEquiv.symm (Fin.natAdd n i)))
      from rfl, h1]
    rfl
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · rw [he2_cast, he2_cast, blockProj_def, blockProj_def, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_castAdd]
    simp [Matrix.one_apply]
  · rw [he2_cast, he2_nat, blockProj_def, blockProj_def, Matrix.finBlockDiag_castAdd_natAdd,
      Matrix.finBlockDiag_castAdd_natAdd]
  · rw [he2_nat, he2_cast, blockProj_def, blockProj_def, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_natAdd_castAdd]
  · rw [he2_nat, he2_nat, blockProj_def, blockProj_def, Matrix.finBlockDiag_natAdd_natAdd,
      Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply, Matrix.zero_apply]

/-- `indexUnitary` is invariant under reindexing a unitary by an equivalence `Fin m ≃ Fin n`. -/
lemma indexUnitary_reindex {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {m n : ℕ} (e : Fin m ≃ Fin n) (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ Q))) :
    indexUnitary hj hq hexact (reindexUnitary e u) = indexUnitary hj hq hexact u := by
  let e2 : Fin (m + m) ≃ Fin (n + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e e).trans finSumFinEquiv)
  have he2_cast (i : Fin n) : e2.symm (Fin.castAdd n i) = Fin.castAdd m (e.symm i) := by
    have h1 : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    rw [show e2.symm (Fin.castAdd n i) =
      finSumFinEquiv ((Equiv.sumCongr e.symm e.symm) (finSumFinEquiv.symm (Fin.castAdd n i)))
      from rfl, h1]
    rfl
  have he2_nat (i : Fin n) : e2.symm (Fin.natAdd n i) = Fin.natAdd m (e.symm i) := by
    have h1 : finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    rw [show e2.symm (Fin.natAdd n i) =
      finSumFinEquiv ((Equiv.sumCongr e.symm e.symm) (finSumFinEquiv.symm (Fin.natAdd n i)))
      from rfl, h1]
    rfl
  obtain ⟨Wu, hWu⟩ := exists_lift_blockDiag_inv hq u
  obtain ⟨Pu, hPu, hPu_map, hPu_fst⟩ := exists_indexProj_of_lift hj hexact hWu
  let Wv := reindexUnitary e2 Wu
  have hWv : mapMatrixUnitary (n + n) (Unitization.starMap q) Wv =
      blockDiagUnitary (reindexUnitary e u) (reindexUnitary e u)⁻¹ := by
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    rw [coe_mapMatrixUnitary_apply, coe_reindexUnitary_apply]
    have hqentry := congrFun (congrFun (congrArg Subtype.val hWu) (e2.symm a)) (e2.symm b)
    rw [coe_mapMatrixUnitary_apply] at hqentry
    rw [hqentry]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
    · rw [he2_cast, he2_cast, blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_castAdd,
        coe_reindexUnitary_apply]
    · rw [he2_cast, he2_nat, blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_castAdd_natAdd]
    · rw [he2_nat, he2_cast, blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_castAdd]
    · rw [he2_nat, he2_nat, blockDiagUnitary_natAdd_natAdd, blockDiagUnitary_natAdd_natAdd]
      change (star (u : CStarMatrix (Fin m) (Fin m) (Unitization ℂ Q))) (e.symm i₂) (e.symm j₂) =
        (star ((reindexUnitary e u : unitary _) :
          CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) i₂ j₂
      rw [CStarMatrix.star_apply, CStarMatrix.star_apply, coe_reindexUnitary_apply]
  let Pv := Matrix.reindex e2 e2 Pu
  have hPv : IsStarProjection Pv := isStarProjection_reindex e2 hPu
  have hbp_e2_E : Matrix.reindex e2 e2 (blockProj m E) = blockProj n E :=
    reindex_blockProj_sumCongr E e
  have hbp_e2_I : Matrix.reindex e2 e2 (blockProj m I) = blockProj n I :=
    reindex_blockProj_sumCongr I e
  have hPv_map : Pv.map (Unitization.starMap j) =
      unitaryToMatrix Wv * blockProj n E * (unitaryToMatrix Wv)ᴴ := by
    have hre_map : Pv.map (Unitization.starMap j) =
        Matrix.reindex e2 e2 (Pu.map (Unitization.starMap j)) := Matrix.ext fun _ _ ↦ rfl
    have hWv_mat : unitaryToMatrix Wv = Matrix.reindex e2 e2 (unitaryToMatrix Wu) :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hre_map, hPu_map, hWv_mat, ← hbp_e2_E, Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hPv_fst : Pv.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj n I).map (Unitization.fstStarAlgHom ℂ I) := by
    rw [← hbp_e2_I]
    refine Matrix.ext fun a b ↦ ?_
    exact congrFun (congrFun hPu_fst (e2.symm a)) (e2.symm b)
  rw [indexUnitary_eq_of_lift hj hq hexact hWv hPv hPv_map hPv_fst,
    indexUnitary_eq_of_lift hj hq hexact hWu hPu hPu_map hPu_fst]
  apply NonUnitalK0.ext
  rw [indexElemOfProj_val, indexElemOfProj_val]
  have h1 : StarProjection.k0OfProj Pv hPv = StarProjection.k0OfProj Pu hPu :=
    k0OfProj_reindex e2 Pu hPu
  have h2 : StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I) =
      StarProjection.k0OfProj (blockProj m I) (isStarProjection_blockProj m I) := by
    have h := k0OfProj_reindex e2 (blockProj m I) (isStarProjection_blockProj m I)
    simpa only [hbp_e2_I] using h
  rw [h1, h2]

/-- `indexUnitary` is additive with respect to `blockDiagUnitary`. -/
lemma indexUnitary_blockDiag {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {m n : ℕ} (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ Q)))
    (v : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) :
    indexUnitary hj hq hexact (blockDiagUnitary u v) =
      indexUnitary hj hq hexact u + indexUnitary hj hq hexact v := by
  obtain ⟨Wu, hWu⟩ := exists_lift_blockDiag_inv hq u
  obtain ⟨Pu, hPu, hPu_map, hPu_fst⟩ := exists_indexProj_of_lift hj hexact hWu
  obtain ⟨Wv, hWv⟩ := exists_lift_blockDiag_inv hq v
  obtain ⟨Pv, hPv, hPv_map, hPv_fst⟩ := exists_indexProj_of_lift hj hexact hWv
  let e := interleaveEquiv m n
  let W := reindexUnitary e (blockDiagUnitary Wu Wv)
  have hW : mapMatrixUnitary ((m + n) + (m + n)) (Unitization.starMap q) W =
      blockDiagUnitary (blockDiagUnitary u v) (blockDiagUnitary u v)⁻¹ := by
    rw [← blockDiagUnitary_inv, ← reindexUnitary_interleaveEquiv_blockDiag]
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    rw [coe_mapMatrixUnitary_apply, coe_reindexUnitary_apply, coe_reindexUnitary_apply]
    have hbdq : mapMatrixUnitary ((m + m) + (n + n)) (Unitization.starMap q)
        (blockDiagUnitary Wu Wv) =
        blockDiagUnitary (blockDiagUnitary u u⁻¹) (blockDiagUnitary v v⁻¹) := by
      refine Subtype.ext (CStarMatrix.ext fun c d ↦ ?_)
      rw [coe_mapMatrixUnitary_apply]
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d) c
      · rw [blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_castAdd, ← hWu]; rfl
      · rw [blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_castAdd_natAdd, map_zero]
      · rw [blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_castAdd, map_zero]
      · rw [blockDiagUnitary_natAdd_natAdd, blockDiagUnitary_natAdd_natAdd, ← hWv]; rfl
    have h := congrFun (congrFun (congrArg Subtype.val hbdq) (e.symm a)) (e.symm b)
    rwa [coe_mapMatrixUnitary_apply] at h
  let P := Matrix.reindex e e (Matrix.finBlockDiag Pu Pv)
  have hP : IsStarProjection P := isStarProjection_reindex e
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPu hPv)
  have hP_map : P.map (Unitization.starMap j) =
      unitaryToMatrix W * blockProj (m + n) E * (unitaryToMatrix W)ᴴ := by
    have hWmat : unitaryToMatrix W =
        Matrix.reindex e e (Matrix.finBlockDiag (unitaryToMatrix Wu) (unitaryToMatrix Wv)) := by
      refine Matrix.ext fun a b ↦ ?_
      exact congrFun (congrFun (unitaryToMatrix_blockDiag Wu Wv) (e.symm a)) (e.symm b)
    have hPm : P.map (Unitization.starMap j) =
        Matrix.reindex e e (Matrix.finBlockDiag (Pu.map (Unitization.starMap j))
          (Pv.map (Unitization.starMap j))) := by
      rw [show P = Matrix.reindex e e (Matrix.finBlockDiag Pu Pv) from rfl,
        ← Matrix.map_finBlockDiag]
      exact Matrix.ext fun _ _ ↦ rfl
    rw [hPm, hPu_map, hPv_map, hWmat, ← reindex_interleaveEquiv_blockProj m n,
      Matrix.conjTranspose_reindex]
    dsimp only [e]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    congr 1
    rw [finBlockDiag_conjTranspose, finBlockDiag_mul, finBlockDiag_mul]
  have hP_fst : P.map (Unitization.fstStarAlgHom ℂ I) =
      (blockProj (m + n) I).map (Unitization.fstStarAlgHom ℂ I) := by
    rw [← reindex_interleaveEquiv_blockProj m n]
    refine Matrix.ext fun a b ↦ ?_
    simp only [P, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Unitization.fstStarAlgHom_apply]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (e.symm b))
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (e.symm b)) (e.symm a)
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
      have h := congrFun (congrFun hPu_fst i₁) j₁
      simpa only [Matrix.map_apply, Unitization.fstStarAlgHom_apply] using h
    · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]
    · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
    · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]
      have h := congrFun (congrFun hPv_fst i₂) j₂
      simpa only [Matrix.map_apply, Unitization.fstStarAlgHom_apply] using h
  rw [indexUnitary_eq_of_lift hj hq hexact hW hP hP_map hP_fst,
    indexUnitary_eq_of_lift hj hq hexact hWu hPu hPu_map hPu_fst,
    indexUnitary_eq_of_lift hj hq hexact hWv hPv hPv_map hPv_fst]
  apply NonUnitalK0.ext
  rw [indexElemOfProj_val, NonUnitalK0.val_add, indexElemOfProj_val, indexElemOfProj_val]
  have h1 : StarProjection.k0OfProj P hP =
      StarProjection.k0OfProj Pu hPu + StarProjection.k0OfProj Pv hPv :=
    (k0OfProj_reindex e (Matrix.finBlockDiag Pu Pv) _).trans (k0OfProj_finBlockDiag Pu hPu Pv hPv)
  have h2 : StarProjection.k0OfProj (blockProj (m + n) I) (isStarProjection_blockProj (m + n) I) =
      StarProjection.k0OfProj (blockProj m I) (isStarProjection_blockProj m I) +
        StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I) := by
    have h := (k0OfProj_reindex e (Matrix.finBlockDiag (blockProj m I) (blockProj n I))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (isStarProjection_blockProj m I) (isStarProjection_blockProj n I))).trans
      (k0OfProj_finBlockDiag (blockProj m I) (isStarProjection_blockProj m I)
        (blockProj n I) (isStarProjection_blockProj n I))
    dsimp only [e] at h
    simpa only [reindex_interleaveEquiv_blockProj] using h
  rw [h1, h2]; abel

/-- `indexUnitary` is invariant under `padOne`. -/
lemma indexUnitary_padOne {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {m n : ℕ} (hmn : m ≤ n) (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ Q))) :
    indexUnitary hj hq hexact (padOne hmn u) = indexUnitary hj hq hexact u := by
  have hpad : padOne hmn u = reindexUnitary (finCongr (Nat.add_sub_of_le hmn))
      (blockDiagUnitary u (1 : unitary (CStarMatrix (Fin (n - m)) (Fin (n - m))
        (Unitization ℂ Q)))) := by
    refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
    rw [coe_padOne_apply, coe_reindexUnitary_apply]
    by_cases hi : i.val < m <;> by_cases hj' : j.val < m
    · have hi' : (finCongr (Nat.add_sub_of_le hmn)).symm i = Fin.castAdd (n - m) ⟨i.val, hi⟩ :=
        Fin.ext rfl
      have hj'' : (finCongr (Nat.add_sub_of_le hmn)).symm j = Fin.castAdd (n - m) ⟨j.val, hj'⟩ :=
        Fin.ext rfl
      rw [hi', hj'', blockDiagUnitary_castAdd_castAdd]; simp [hi, hj']
    · have hi' : (finCongr (Nat.add_sub_of_le hmn)).symm i = Fin.castAdd (n - m) ⟨i.val, hi⟩ :=
        Fin.ext rfl
      have hj'' : (finCongr (Nat.add_sub_of_le hmn)).symm j =
          Fin.natAdd m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', hj'', blockDiagUnitary_castAdd_natAdd]; simp [hi, hj']
    · have hi' : (finCongr (Nat.add_sub_of_le hmn)).symm i =
          Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
      have hj'' : (finCongr (Nat.add_sub_of_le hmn)).symm j = Fin.castAdd (n - m) ⟨j.val, hj'⟩ :=
        Fin.ext rfl
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj')
      rw [hi', hj'', blockDiagUnitary_natAdd_castAdd]; simp [hi, hij]
    · have hi' : (finCongr (Nat.add_sub_of_le hmn)).symm i =
          Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
      have hj'' : (finCongr (Nat.add_sub_of_le hmn)).symm j =
          Fin.natAdd m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi', hj'', blockDiagUnitary_natAdd_natAdd]
      simp only [hi, ↓reduceDIte, OneMemClass.coe_one, CStarMatrix.one_apply]
      have hiff : (⟨i.val - m, by omega⟩ : Fin (n - m)) = ⟨j.val - m, by omega⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; subst h; rfl
      simp [hiff]
  rw [hpad, indexUnitary_reindex, indexUnitary_blockDiag, indexUnitary_one, add_zero]

/-- Underlying function of `NonUnitalK1.indexMap`. -/
noncomputable def NonUnitalK1.indexMapFun {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    NonUnitalK1 Q → NonUnitalK0 I :=
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  Quotient.lift (fun U : MatrixUnitary (Unitization ℂ Q) ↦ indexUnitary hj hq hexact U.val)
    (fun U V ⟨N, hm, hn, hmem⟩ ↦ by
      rw [← indexUnitary_padOne hj hq hexact hm U.val,
        ← indexUnitary_padOne hj hq hexact hn V.val]
      exact indexUnitary_eq_of_mul_inv_mem_pathComponentOne hj hq hexact hmem)

/-- The canonical connecting index homomorphism $\partial_1 : K_1(Q) \to_+ K_0(I)$ of a short exact
sequence $0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$. -/
noncomputable def NonUnitalK1.indexMap {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    NonUnitalK1 Q →+ NonUnitalK0 I where
  toFun := NonUnitalK1.indexMapFun hj hq hexact
  map_zero' := indexUnitary_one hj hq hexact 0
  map_add' x y :=
    let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
    K1Group.ind (fun {m} u ↦ K1Group.ind (fun {n} v ↦ by
      change NonUnitalK1.indexMapFun hj hq hexact (k1OfUnitary u + k1OfUnitary v) =
        indexUnitary hj hq hexact u + indexUnitary hj hq hexact v
      rw [← k1OfUnitary_blockDiag]
      exact indexUnitary_blockDiag hj hq hexact u v) y) x

/-- Evaluation of `NonUnitalK1.indexMap` on the $K_1$-class of a matrix unitary. -/
@[simp] lemma NonUnitalK1.indexMap_k1OfUnitary {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ Q))) :
    let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
    NonUnitalK1.indexMap hj hq hexact (k1OfUnitary u) = indexUnitary hj hq hexact u := rfl

/-- **Naturality of the connecting index map** $\partial_1$ with respect to morphisms of short exact
sequences. -/
theorem NonUnitalK1.indexMap_natural {I₁ E₁ Q₁ I₂ E₂ Q₂ : Type*}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra E₂] [NonUnitalCStarAlgebra Q₂]
    {j₁ : I₁ →⋆ₙₐ[ℂ] E₁} {q₁ : E₁ →⋆ₙₐ[ℂ] Q₁}
    (hj₁ : Function.Injective j₁) (hq₁ : Function.Surjective q₁)
    (hexact₁ : ∀ e, q₁ e = 0 ↔ e ∈ Set.range j₁)
    {j₂ : I₂ →⋆ₙₐ[ℂ] E₂} {q₂ : E₂ →⋆ₙₐ[ℂ] Q₂}
    (hj₂ : Function.Injective j₂) (hq₂ : Function.Surjective q₂)
    (hexact₂ : ∀ e, q₂ e = 0 ↔ e ∈ Set.range j₂)
    (fI : I₁ →⋆ₙₐ[ℂ] I₂) (fE : E₁ →⋆ₙₐ[ℂ] E₂) (fQ : Q₁ →⋆ₙₐ[ℂ] Q₂)
    (hcomm₁ : ∀ a, fE (j₁ a) = j₂ (fI a)) (hcomm₂ : ∀ e, fQ (q₁ e) = q₂ (fE e))
    (x : NonUnitalK1 Q₁) :
    NonUnitalK0.map fI (NonUnitalK1.indexMap hj₁ hq₁ hexact₁ x) =
      NonUnitalK1.indexMap hj₂ hq₂ hexact₂ (NonUnitalK1.map fQ x) := by
  let _ : PartialOrder (Unitization ℂ Q₁) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q₁) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q₂) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q₂) := CStarAlgebra.spectralOrderedRing _
  refine K1Group.ind (fun {n} u ↦ ?_) x
  change NonUnitalK0.map fI (NonUnitalK1.indexMap hj₁ hq₁ hexact₁ (k1OfUnitary u)) =
    NonUnitalK1.indexMap hj₂ hq₂ hexact₂ (K1Group.map (Unitization.starMap fQ) (k1OfUnitary u))
  rw [K1Group.map_k1OfUnitary, NonUnitalK1.indexMap_k1OfUnitary, NonUnitalK1.indexMap_k1OfUnitary]
  obtain ⟨W₁, hW₁⟩ := exists_lift_blockDiag_inv hq₁ u
  obtain ⟨P₁, hP₁, hP₁_map, hP₁_fst⟩ := exists_indexProj_of_lift hj₁ hexact₁ hW₁
  let W₂ := mapMatrixUnitary (n + n) (Unitization.starMap fE) W₁
  have hcomm₂_u : (Unitization.starMap q₂).comp (Unitization.starMap fE) =
      (Unitization.starMap fQ).comp (Unitization.starMap q₁) := by
    refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun e ↦ ?_)
    change Unitization.starMap q₂ (Unitization.starMap fE (Unitization.inr e)) =
      Unitization.starMap fQ (Unitization.starMap q₁ (Unitization.inr e))
    simp [hcomm₂]
  have hcomm₁_u : (Unitization.starMap j₂).comp (Unitization.starMap fI) =
      (Unitization.starMap fE).comp (Unitization.starMap j₁) := by
    refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
    change Unitization.starMap j₂ (Unitization.starMap fI (Unitization.inr a)) =
      Unitization.starMap fE (Unitization.starMap j₁ (Unitization.inr a))
    simp [hcomm₁]
  have hW₂ : mapMatrixUnitary (n + n) (Unitization.starMap q₂) W₂ =
      blockDiagUnitary (mapMatrixUnitary n (Unitization.starMap fQ) u)
        (mapMatrixUnitary n (Unitization.starMap fQ) u)⁻¹ := by
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    rw [coe_mapMatrixUnitary_apply, coe_mapMatrixUnitary_apply]
    have hqeq : Unitization.starMap q₂ (Unitization.starMap fE ((W₁ : CStarMatrix _ _ _) a b)) =
        Unitization.starMap fQ (Unitization.starMap q₁ ((W₁ : CStarMatrix _ _ _) a b)) :=
      DFunLike.congr_fun hcomm₂_u _
    have h1 := congrFun (congrFun (congrArg Subtype.val hW₁) a) b
    rw [coe_mapMatrixUnitary_apply] at h1
    rw [hqeq, h1]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
    · rw [blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_castAdd]; rfl
    · rw [blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_castAdd_natAdd, map_zero]
    · rw [blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_castAdd, map_zero]
    · rw [blockDiagUnitary_natAdd_natAdd, blockDiagUnitary_natAdd_natAdd, ← map_inv]; rfl
  let P₂ := P₁.map (Unitization.starMap fI)
  have hP₂ : IsStarProjection P₂ :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP₁
  have hP₂_map : P₂.map (Unitization.starMap j₂) =
      unitaryToMatrix W₂ * blockProj n E₂ * (unitaryToMatrix W₂)ᴴ := by
    have hlhs : P₂.map (Unitization.starMap j₂) =
        (P₁.map (Unitization.starMap j₁)).map (Unitization.starMap fE) :=
      Matrix.ext fun a b ↦ DFunLike.congr_fun hcomm₁_u (P₁ a b)
    rw [hlhs, hP₁_map, matrix_map_mul, matrix_map_mul, matrix_map_conjTranspose,
      blockProj_map_starMap, unitaryToMatrix_map]
  have hP₂_fst : P₂.map (Unitization.fstStarAlgHom ℂ I₂) =
      (blockProj n I₂).map (Unitization.fstStarAlgHom ℂ I₂) := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [P₂, Matrix.map_apply, Unitization.fstStarAlgHom_apply]
    rw [unitization_starMap_fst, ← blockProj_map_starMap fI n]
    have h := congrFun (congrFun hP₁_fst a) b
    simp only [Matrix.map_apply, Unitization.fstStarAlgHom_apply] at h ⊢
    rw [h, unitization_starMap_fst]
  rw [indexUnitary_eq_of_lift hj₁ hq₁ hexact₁ hW₁ hP₁ hP₁_map hP₁_fst,
    indexUnitary_eq_of_lift hj₂ hq₂ hexact₂ hW₂ hP₂ hP₂_map hP₂_fst]
  apply Subtype.ext
  change StarProjection.OrderedK0.map (Unitization.starMap fI)
      (StarProjection.k0OfProj P₁ hP₁ -
        StarProjection.k0OfProj (blockProj n I₁) (isStarProjection_blockProj n I₁)) =
    StarProjection.k0OfProj P₂ hP₂ -
      StarProjection.k0OfProj (blockProj n I₂) (isStarProjection_blockProj n I₂)
  rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
  congr 1
  simp only [blockProj_map_starMap]


end IndexMap

end CStarAlgebra
