module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Association Schemes, Relation Partitions, and Intersection Numbers

Foundational combinatorial and matrix-theoretic framework of finite association schemes:
$\{0, 1\}$-valued relation adjacency matrices, matrix and relational formulations of general,
commutative, and symmetric association schemes, their equivalence and reindexing invariance,
intersection numbers $p_{ij}^k \in \mathbb{N}$, transpose involution $i \mapsto i'$, valencies
$k_i \in \mathbb{N}$, orthogonality and reciprocity, `SimpleGraph` realizations, and witnesses.

## Main declarations

* `AssociationScheme.allOnes`, `AssociationScheme.IsZeroOneMatrix`,
  `AssociationScheme.relAdjMatrix`, `AssociationScheme.matrixRel`,
  `AssociationScheme.relAdjMatrixEquiv`: $J_X$, $\{0, 1\}$-matrices, and the relation-matrix
  bijection.
* `IsRelAssociationScheme`, `IsCommRelAssociationScheme`, `IsSymmRelAssociationScheme`,
  `IsAssociationScheme`, `IsCommAssociationScheme`, `IsSymmAssociationScheme`: relational and
  matrix association schemes, equivalence, and pointed reindexing invariance.
* `AssociationScheme.intersectionNumber`, `AssociationScheme.valency`,
  `IsAssociationScheme.transposeIndex`, `IsAssociationScheme.toSimpleGraph`: $p_{ij}^k$, $k_i$,
  transpose involution $i \mapsto i'$, and regular `SimpleGraph` realizations.
* `AssociationScheme.completeSchemeAdj`, `AssociationScheme.cycleFourSchemeAdj`,
  `AssociationScheme.directedThreeCycleAdj`: concrete symmetric and non-symmetric commutative
  witnesses.

## References

* Takuya Ikuta, Akihiro Munemasa, *Complex Hadamard matrices attached to even orthogonal schemes
  of class 4*, arXiv:1612.00926 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ZeroOneMatricesAndRelations
open scoped Matrix
namespace AssociationScheme

/-- The square all-ones matrix $J_X \in \mathrm{Mat}_{X \times X}(R)$ with every entry $1$. -/
def allOnes (X R : Type*) [One R] : Matrix X X R := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `AssociationScheme.allOnes`. -/
lemma allOnes_def (X R : Type*) [One R] : allOnes X R = Matrix.of fun _ _ ↦ 1 := rfl

/-- Every entry of `AssociationScheme.allOnes X R` equals `1`. -/
@[simp, grind =] lemma allOnes_apply (X R : Type*) [One R] (x y : X) : allOnes X R x y = 1 := rfl

/-- `AssociationScheme.allOnes` is invariant under transpose. -/
@[simp] lemma transpose_allOnes (X R : Type*) [One R] : (allOnes X R)ᵀ = allOnes X R := by ext; rfl

/-- `AssociationScheme.allOnes` is invariant under conjugate transpose over a `StarRing`. -/
@[simp] lemma conjTranspose_allOnes (X R : Type*) [Semiring R] [StarRing R] :
    (allOnes X R)ᴴ = allOnes X R := by ext; simp [allOnes]

section ZeroOne
variable {m n X R : Type*}
/-- A matrix $M$ is a $\{0, 1\}$-matrix if every entry equals $0$ or $1$. -/
def IsZeroOneMatrix [Zero R] [One R] (M : Matrix m n R) : Prop := ∀ x y, M x y = 0 ∨ M x y = 1

/-- Definitional unfolding of `AssociationScheme.IsZeroOneMatrix`. -/
lemma isZeroOneMatrix_def [Zero R] [One R] (M : Matrix m n R) :
    IsZeroOneMatrix M = (∀ x y, M x y = 0 ∨ M x y = 1) := rfl

/-- Entrywise characterization of `AssociationScheme.IsZeroOneMatrix`. -/
@[simp, grind =] lemma isZeroOneMatrix_iff [Zero R] [One R] {M : Matrix m n R} :
    IsZeroOneMatrix M ↔ ∀ x y, M x y = 0 ∨ M x y = 1 := Iff.rfl

/-- The zero matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.zero [Zero R] [One R] : IsZeroOneMatrix (0 : Matrix m n R) :=
  fun _ _ ↦ Or.inl rfl

/-- The all-ones matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.allOnes (X R : Type*) [Zero R] [One R] : IsZeroOneMatrix (allOnes X R) :=
  fun _ _ ↦ Or.inr rfl

/-- The identity matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.one [Zero R] [One R] [DecidableEq X] : IsZeroOneMatrix (1 : Matrix X X R) :=
  fun x y ↦ if h : x = y then h ▸ Or.inr (Matrix.one_apply_eq x) else Or.inl (Matrix.one_apply_ne h)

/-- The transpose of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.transpose [Zero R] [One R] {M : Matrix m n R} (hM : IsZeroOneMatrix M) :
    IsZeroOneMatrix Mᵀ := fun x y ↦ hM y x

/-- For any $\{0, 1\}$-matrix over a `StarRing`, conjugate transpose agrees with transpose. -/
lemma IsZeroOneMatrix.conjTranspose_eq_transpose [Semiring R] [StarRing R] {M : Matrix m n R}
    (hM : IsZeroOneMatrix M) : Mᴴ = Mᵀ := by
  ext x y; rcases hM y x with h0 | h1 <;> simp [Matrix.conjTranspose_apply, *]

/-- Every entry of a $\{0, 1\}$-matrix is idempotent under multiplication. -/
lemma IsZeroOneMatrix.mul_self_entry [MulZeroOneClass R] {M : Matrix m n R}
    (hM : IsZeroOneMatrix M) (x : m) (y : n) : M x y * M x y = M x y := by
  rcases hM x y with h0 | h1 <;> simp [*]
end ZeroOne

/-- On $\mathrm{Fin}\,2$, $I_2$ over $\mathbb{C}$ is a nonzero non-all-ones $\{0, 1\}$-matrix. -/
lemma exists_isZeroOneMatrix : ∃ (X : Type) (_ : Nontrivial X) (M : Matrix X X ℂ),
    M ≠ 0 ∧ M ≠ allOnes X ℂ ∧ IsZeroOneMatrix M :=
  ⟨Fin 2, inferInstance, 1, fun h ↦ by simpa using congr_fun (congr_fun h 0) 0,
    fun h ↦ by simpa using congr_fun (congr_fun h 0) 1, IsZeroOneMatrix.one⟩

/-- On $\mathrm{Fin}\,2$, the scalar matrix $2 I_2$ over $\mathbb{C}$ is not a $\{0, 1\}$-matrix. -/
lemma exists_not_isZeroOneMatrix :
    ∃ (X : Type) (_ : Nontrivial X) (M : Matrix X X ℂ), ¬ IsZeroOneMatrix M :=
  ⟨Fin 2, inferInstance, (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    fun h ↦ by cases h 0 0 <;> norm_num at *⟩

/-- Every nonzero $\{0, 1\}$-matrix over $\mathbb{C}$ has at least one entry equal to $1$. -/
lemma exists_apply_eq_one_of_ne_zero {X : Type*} {M : Matrix X X ℂ}
    (hzo : IsZeroOneMatrix M) (hne : M ≠ 0) : ∃ x y, M x y = 1 := by
  by_contra! hall; exact hne (Matrix.ext fun x y ↦ (hzo x y).resolve_right (hall x y))

/-- For a family of $\{0, 1\}$-matrices summing to $J_X$, each position $(x, y)$ has entry `1`
in a unique matrix `A i`. -/
lemma existsUnique_apply_eq_one_of_sum_allOnes {X I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X ℂ) (x y : X) :
    ∃! i, A i x y = 1 := by
  classical
  let s : Finset I := Finset.univ.filter fun i ↦ A i x y = 1
  have hval : ∀ i : I, A i x y = ((if i ∈ s then 1 else 0 : ℕ) : ℂ) := fun i ↦ by
    rcases hzo i x y with h0 | h1 <;> simp [s, *]
  have h1 : ((s.card : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    calc ((s.card : ℕ) : ℂ) = ∑ i : I, A i x y := by simp [hval]
      _ = ((1 : ℕ) : ℂ) := by simpa [Matrix.sum_apply] using congr_fun (congr_fun hsum x) y
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp (Nat.cast_injective h1)
  have hmem : ∀ j, A j x y = 1 ↔ j = i₁ := fun j ↦ by simpa [s] using Finset.ext_iff.mp hi₁ j
  exact ⟨i₁, (hmem i₁).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

/-- In a $\{0, 1\}$-partition summing to $J_X$, `A i x y = 1` forces `A j x y = 0` for `j ≠ i`. -/
lemma apply_eq_zero_of_ne_of_sum_allOnes {X I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X ℂ) {i j : I} {x y : X}
    (hi : A i x y = 1) (hne : j ≠ i) : A j x y = 0 := by
  obtain ⟨k, _, hk⟩ := existsUnique_apply_eq_one_of_sum_allOnes hzo hsum x y
  exact (hzo j x y).resolve_right fun h1 ↦ hne ((hk j h1).trans (hk i hi).symm)

private lemma sum_smul_apply_of_apply_eq_one {X I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X ℂ)
    (c : I → ℂ) {k : I} {x y : X} (hk : A k x y = 1) : (∑ m, c m • A m) x y = c k := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [hk]
  · exact fun m _ hmk ↦ by simp [apply_eq_zero_of_ne_of_sum_allOnes hzo hsum hk hmk]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

/-- Nonzero $\{0, 1\}$-matrices summing to $J_X$ are $\mathbb{C}$-linearly independent. -/
lemma linearIndependent_of_sum_allOnes {X I : Type*} [Fintype I] {A : I → Matrix X X ℂ}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0) (hsum : ∑ i, A i = allOnes X ℂ) :
    LinearIndependent ℂ A := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero (hzo i) (hne i)
  have heval := congr_fun (congr_fun hc x) y
  rwa [sum_smul_apply_of_apply_eq_one hzo hsum c hxy, Matrix.zero_apply] at heval

/-- The $(x, y)$-entry of the product of two $\{0, 1\}$-matrices counts intermediate witnesses
$z \in X$ with $M_{x, z} = 1 = N_{z, y}$. -/
lemma mul_apply_eq_card_filter {X : Type*} [Fintype X] {M N : Matrix X X ℂ}
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (x y : X) :
    (M * N) x y = ((Finset.univ.filter fun z : X ↦ M x z = 1 ∧ N z y = 1).card : ℂ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ z : X, M x z * N z y = if M x z = 1 ∧ N z y = 1 then 1 else 0 := fun z ↦ by
    rcases hM x z with hm0 | hm1 <;> rcases hN z y with hn0 | hn1 <;> simp [*]
  simp_rw [hterm]; simp

variable (R : Type*) in
/-- The $\{0, 1\}$-valued adjacency matrix $A(r) \in \mathrm{Mat}_{X \times X}(R)$ of $r$. -/
noncomputable def relAdjMatrix {X : Type*} [Zero R] [One R] (r : Set (X × X)) : Matrix X X R :=
  Matrix.of fun x y ↦ @ite R ((x, y) ∈ r) (Classical.propDecidable _) 1 0

section RelAdj
variable {X R : Type*}
/-- Definitional unfolding of `AssociationScheme.relAdjMatrix`. -/
lemma relAdjMatrix_def (R : Type*) [Zero R] [One R] (r : Set (X × X)) : relAdjMatrix R r =
    Matrix.of fun x y ↦ @ite R ((x, y) ∈ r) (Classical.propDecidable _) 1 0 := rfl

/-- Entrywise evaluation of `AssociationScheme.relAdjMatrix`. -/
lemma relAdjMatrix_apply [Zero R] [One R] (r : Set (X × X)) (x y : X) :
    relAdjMatrix R r x y = @ite R ((x, y) ∈ r) (Classical.propDecidable _) 1 0 := rfl

/-- The `(x, y)`-entry of `relAdjMatrix R r` is `1` when `(x, y) ∈ r`. -/
@[simp] lemma relAdjMatrix_apply_of_mem [Zero R] [One R] {r : Set (X × X)} {x y : X}
    (h : (x, y) ∈ r) : relAdjMatrix R r x y = 1 := by simp [relAdjMatrix_apply, h]

/-- The `(x, y)`-entry of `relAdjMatrix R r` is `0` when `(x, y) ∉ r`. -/
@[simp] lemma relAdjMatrix_apply_of_notMem [Zero R] [One R] {r : Set (X × X)} {x y : X}
    (h : (x, y) ∉ r) : relAdjMatrix R r x y = 0 := by simp [relAdjMatrix_apply, h]

/-- Every `AssociationScheme.relAdjMatrix R r` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_relAdjMatrix [Zero R] [One R] (r : Set (X × X)) :
    IsZeroOneMatrix (relAdjMatrix R r) := fun x y ↦ by
  by_cases h : (x, y) ∈ r
  · exact Or.inr (relAdjMatrix_apply_of_mem h)
  · exact Or.inl (relAdjMatrix_apply_of_notMem h)

/-- Transposing `relAdjMatrix R r` swaps the relation `r` via `Prod.swap ⁻¹' r`. -/
@[simp] lemma transpose_relAdjMatrix [Zero R] [One R] (r : Set (X × X)) :
    (relAdjMatrix R r)ᵀ = relAdjMatrix R (Prod.swap ⁻¹' r) := rfl

/-- The binary relation $\{(x, y) \in X \times X \mid M_{x, y} = 1\}$ of $1$-entries of $M$. -/
def matrixRel [One R] (M : Matrix X X R) : Set (X × X) := {p : X × X | M p.1 p.2 = 1}

/-- Definitional unfolding of `AssociationScheme.matrixRel`. -/
lemma matrixRel_def [One R] (M : Matrix X X R) : matrixRel M = {p : X × X | M p.1 p.2 = 1} := rfl

/-- Membership characterization of `AssociationScheme.matrixRel`. -/
@[simp, grind =] lemma mem_matrixRel_iff [One R] {M : Matrix X X R} {x y : X} :
    (x, y) ∈ matrixRel M ↔ M x y = 1 := Iff.rfl

/-- Extracting the relation of `relAdjMatrix R r` recovers `r` whenever `(1 : R) ≠ 0`. -/
@[simp] lemma matrixRel_relAdjMatrix [Zero R] [One R] [NeZero (1 : R)] (r : Set (X × X)) :
    matrixRel (relAdjMatrix R r) = r := by
  ext ⟨x, y⟩; by_cases h : (x, y) ∈ r <;> simp [h, (NeZero.ne (1 : R)).symm]

/-- Recovering a $\{0, 1\}$-matrix from its `1`-entry relation `matrixRel M`. -/
lemma IsZeroOneMatrix.relAdjMatrix_matrixRel [Zero R] [One R] {M : Matrix X X R}
    (hM : IsZeroOneMatrix M) : relAdjMatrix R (matrixRel M) = M := Matrix.ext fun x y ↦ by
  rcases hM x y with h0 | h1
  · by_cases h10 : (0 : R) = 1 <;> simp [h0, h10]
  · simp [h1]
end RelAdj

/-- Canonical bijection between relations on $X$ and $\{0, 1\}$-matrices over $R$ ($0 \ne 1$). -/
noncomputable def relAdjMatrixEquiv (X R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    Set (X × X) ≃ {M : Matrix X X R // IsZeroOneMatrix M} :=
  ⟨fun r ↦ ⟨relAdjMatrix R r, isZeroOneMatrix_relAdjMatrix r⟩, fun M ↦ matrixRel M.val,
    matrixRel_relAdjMatrix, fun M ↦ Subtype.ext M.property.relAdjMatrix_matrixRel⟩

/-- Definitional unfolding of `AssociationScheme.relAdjMatrixEquiv`. -/
lemma relAdjMatrixEquiv_def (X R : Type*) [Zero R] [One R] [NeZero (1 : R)] :
    relAdjMatrixEquiv X R = ⟨fun r ↦ ⟨relAdjMatrix R r, isZeroOneMatrix_relAdjMatrix r⟩,
      fun M ↦ matrixRel M.val, matrixRel_relAdjMatrix,
      fun M ↦ Subtype.ext M.property.relAdjMatrix_matrixRel⟩ := rfl

/-- Underlying matrix coercion of `AssociationScheme.relAdjMatrixEquiv`. -/
@[simp, grind =] lemma relAdjMatrixEquiv_apply_coe (X R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    (r : Set (X × X)) : (relAdjMatrixEquiv X R r : Matrix X X R) = relAdjMatrix R r := rfl

/-- Inverse evaluation of `AssociationScheme.relAdjMatrixEquiv` equals `matrixRel`. -/
@[simp, grind =] lemma relAdjMatrixEquiv_symm_apply (X R : Type*) [Zero R] [One R] [NeZero (1 : R)]
    (M : {M : Matrix X X R // IsZeroOneMatrix M}) :
    (relAdjMatrixEquiv X R).symm M = matrixRel M.val := rfl

private lemma relAdjMatrix_ne_zero {X : Type*} {r : Set (X × X)} (hr : r.Nonempty) :
    relAdjMatrix ℂ r ≠ 0 := fun h0 ↦ by
  obtain ⟨⟨x, y⟩, hxy⟩ := hr
  exact one_ne_zero ((relAdjMatrix_apply_of_mem hxy).symm.trans (congr_fun (congr_fun h0 x) y))

private lemma relAdjMatrix_eq_one_of_eq_diag {X : Type*} [DecidableEq X] {r : Set (X × X)}
    (hr : r = {p : X × X | p.1 = p.2}) : relAdjMatrix ℂ r = 1 :=
  Matrix.ext fun x y ↦ by by_cases hxy : x = y <;> simp [hr, hxy, Matrix.one_apply]

private lemma sum_relAdjMatrix_eq_allOnes {X I : Type*} [Fintype I] {R : I → Set (X × X)}
    (hpart : ∀ x y, ∃! i, (x, y) ∈ R i) : ∑ i, relAdjMatrix ℂ (R i) = allOnes X ℂ :=
  Matrix.ext fun x y ↦ by
    obtain ⟨k, hk, huniq⟩ := hpart x y
    rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single k]
    · exact relAdjMatrix_apply_of_mem hk
    · exact fun m _ hmk ↦ relAdjMatrix_apply_of_notMem fun hm ↦ hmk (huniq m hm)
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

private lemma card_toFinset_toFinite_eq_natCard {α : Type*} [Finite α] (s : Set α) :
    (Set.toFinite s).toFinset.card = Nat.card s := by
  cases nonempty_fintype α; classical
  rw [Set.Finite.toFinset_eq_toFinset, Set.toFinset_card, Fintype.card_eq_nat_card]

private lemma relAdjMatrix_mul_apply_eq_card {X : Type*} [Fintype X]
    (r s : Set (X × X)) (x y : X) :
    (relAdjMatrix ℂ r * relAdjMatrix ℂ s) x y =
      ((Set.toFinite {z : X | (x, z) ∈ r ∧ (z, y) ∈ s}).toFinset.card : ℂ) := by
  classical
  rw [mul_apply_eq_card_filter (isZeroOneMatrix_relAdjMatrix r) (isZeroOneMatrix_relAdjMatrix s),
    card_toFinset_toFinite_eq_natCard, ← Fintype.card_eq_nat_card]
  exact congr_arg Nat.cast (Fintype.card_of_subtype _ fun z ↦ by
    simp [← mem_matrixRel_iff, matrixRel_relAdjMatrix]).symm
end AssociationScheme
end ZeroOneMatricesAndRelations

section RelationSchemePredicates
variable {X I : Type*} [Finite X]

/-- Binary-relation partition formulation of an association scheme on a finite set $X$. -/
def IsRelAssociationScheme (i₀ : I) (R : I → Set (X × X)) : Prop :=
  (∀ i, (R i).Nonempty) ∧ (∀ x y, ∃! i, (x, y) ∈ R i) ∧ R i₀ = {p : X × X | p.1 = p.2} ∧
  (∀ i, ∃ i', Prod.swap ⁻¹' (R i) = R i') ∧
  (∀ i j k, ∃ p : ℕ, ∀ x y, (x, y) ∈ R k →
    (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card = p)

/-- Unfolding characterization of `IsRelAssociationScheme`. -/
@[simp, grind =] lemma isRelAssociationScheme_iff {i₀ : I} {R : I → Set (X × X)} :
    IsRelAssociationScheme i₀ R ↔ (∀ i, (R i).Nonempty) ∧ (∀ x y, ∃! i, (x, y) ∈ R i) ∧
      R i₀ = {p : X × X | p.1 = p.2} ∧ (∀ i, ∃ i', Prod.swap ⁻¹' (R i) = R i') ∧
      (∀ i j k, ∃ p : ℕ, ∀ x y, (x, y) ∈ R k →
        (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card = p) := Iff.rfl

/-- Commutative binary-relation association scheme on a finite vertex set $X$. -/
def IsCommRelAssociationScheme (i₀ : I) (R : I → Set (X × X)) : Prop :=
  IsRelAssociationScheme i₀ R ∧
  ∀ i j x y, (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card =
    (Set.toFinite {z : X | (x, z) ∈ R j ∧ (z, y) ∈ R i}).toFinset.card

/-- Unfolding characterization of `IsCommRelAssociationScheme`. -/
@[simp, grind =] lemma isCommRelAssociationScheme_iff {i₀ : I} {R : I → Set (X × X)} :
    IsCommRelAssociationScheme i₀ R ↔ IsRelAssociationScheme i₀ R ∧
      ∀ i j x y, (Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card =
        (Set.toFinite {z : X | (x, z) ∈ R j ∧ (z, y) ∈ R i}).toFinset.card := Iff.rfl

/-- Symmetric binary-relation association scheme on a finite vertex set $X$. -/
def IsSymmRelAssociationScheme (i₀ : I) (R : I → Set (X × X)) : Prop :=
  IsRelAssociationScheme i₀ R ∧ ∀ i, Prod.swap ⁻¹' (R i) = R i

/-- Unfolding characterization of `IsSymmRelAssociationScheme`. -/
@[simp, grind =] lemma isSymmRelAssociationScheme_iff {i₀ : I} {R : I → Set (X × X)} :
    IsSymmRelAssociationScheme i₀ R ↔
      IsRelAssociationScheme i₀ R ∧ ∀ i, Prod.swap ⁻¹' (R i) = R i := Iff.rfl
end RelationSchemePredicates

section SchemeDefinitionsAndEquivalence
open scoped Matrix
open AssociationScheme
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]

/-- Matrix association scheme on $X$ ($A_{i_0} = I_X$, $\sum_i A_i = J_X$, product-closed). -/
def IsAssociationScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧ A i₀ = 1 ∧ ∑ i, A i = allOnes X ℂ ∧
  (∀ i, ∃ i', (A i)ᵀ = A i') ∧ (∀ i j, ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k)

/-- Unfolding characterization of `IsAssociationScheme`. -/
@[simp, grind =] lemma isAssociationScheme_iff {i₀ : I} {A : I → Matrix X X ℂ} :
    IsAssociationScheme i₀ A ↔ (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧ A i₀ = 1 ∧
      ∑ i, A i = allOnes X ℂ ∧ (∀ i, ∃ i', (A i)ᵀ = A i') ∧
      (∀ i j, ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k) := Iff.rfl

/-- A finite association scheme $(A_i)_{i \in I}$ is *commutative* if $A_i A_j = A_j A_i$. -/
def IsCommAssociationScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  IsAssociationScheme i₀ A ∧ ∀ i j, A i * A j = A j * A i

/-- Unfolding characterization of `IsCommAssociationScheme`. -/
@[simp, grind =] lemma isCommAssociationScheme_iff {i₀ : I} {A : I → Matrix X X ℂ} :
    IsCommAssociationScheme i₀ A ↔
      IsAssociationScheme i₀ A ∧ ∀ i j, A i * A j = A j * A i := Iff.rfl

/-- A finite association scheme $(A_i)_{i \in I}$ is *symmetric* if every $A_i$ is symmetric. -/
def IsSymmAssociationScheme (i₀ : I) (A : I → Matrix X X ℂ) : Prop :=
  IsAssociationScheme i₀ A ∧ ∀ i, (A i).IsSymm

/-- Unfolding characterization of `IsSymmAssociationScheme`. -/
@[simp, grind =] lemma isSymmAssociationScheme_iff {i₀ : I} {A : I → Matrix X X ℂ} :
    IsSymmAssociationScheme i₀ A ↔ IsAssociationScheme i₀ A ∧ ∀ i, (A i).IsSymm := Iff.rfl

section Projections
variable {i₀ : I} {A : I → Matrix X X ℂ}
/-- Every adjacency matrix $A_i$ in an association scheme is a $\{0, 1\}$-matrix. -/
lemma IsAssociationScheme.isZeroOneMatrix (hA : IsAssociationScheme i₀ A) (i : I) :
    IsZeroOneMatrix (A i) := hA.1 i

/-- Every adjacency matrix $A_i$ in an association scheme is nonzero. -/
lemma IsAssociationScheme.ne_zero (hA : IsAssociationScheme i₀ A) (i : I) : A i ≠ 0 := hA.2.1 i

/-- The distinguished diagonal matrix $A_{i_0}$ equals the identity matrix $1$. -/
lemma IsAssociationScheme.apply_i₀ (hA : IsAssociationScheme i₀ A) : A i₀ = 1 := hA.2.2.1

/-- The adjacency matrices of an association scheme sum to the all-ones matrix $J_X$. -/
lemma IsAssociationScheme.sum_eq_allOnes (hA : IsAssociationScheme i₀ A) :
    ∑ i, A i = allOnes X ℂ := hA.2.2.2.1

/-- The transpose of each adjacency matrix $A_i$ is another adjacency matrix $A_{i'}$. -/
lemma IsAssociationScheme.exists_transpose (hA : IsAssociationScheme i₀ A) (i : I) :
    ∃ i', (A i)ᵀ = A i' := hA.2.2.2.2.1 i

/-- The product $A_i A_j$ of two adjacency matrices lies in the linear span of $(A_k)_{k \in I}$. -/
lemma IsAssociationScheme.exists_mul_eq_sum (hA : IsAssociationScheme i₀ A) (i j : I) :
    ∃ p : I → ℂ, A i * A j = ∑ k, p k • A k := hA.2.2.2.2.2 i j

/-- The vertex set $X$ of any association scheme is nonempty. -/
lemma IsAssociationScheme.nonempty_vertex (hA : IsAssociationScheme i₀ A) : Nonempty X := by
  by_contra! hemp; exact hA.ne_zero i₀ (Matrix.ext fun x ↦ hemp.elim x)

/-- Underlying association scheme of a commutative association scheme. -/
lemma IsCommAssociationScheme.isAssociationScheme (hA : IsCommAssociationScheme i₀ A) :
    IsAssociationScheme i₀ A := hA.1

/-- Adjacency matrices of a commutative association scheme pairwise commute. -/
lemma IsCommAssociationScheme.mul_comm (hA : IsCommAssociationScheme i₀ A) (i j : I) :
    A i * A j = A j * A i := hA.2 i j

/-- Underlying association scheme of a symmetric association scheme. -/
lemma IsSymmAssociationScheme.isAssociationScheme (hA : IsSymmAssociationScheme i₀ A) :
    IsAssociationScheme i₀ A := hA.1

/-- Every adjacency matrix of a symmetric association scheme is symmetric. -/
lemma IsSymmAssociationScheme.isSymm (hA : IsSymmAssociationScheme i₀ A) (i : I) :
    (A i).IsSymm := hA.2 i

/-- The adjacency matrices of an association scheme are $\mathbb{C}$-linearly independent. -/
lemma IsAssociationScheme.linearIndependent (hA : IsAssociationScheme i₀ A) :
    LinearIndependent ℂ A :=
  linearIndependent_of_sum_allOnes hA.isZeroOneMatrix hA.ne_zero hA.sum_eq_allOnes

/-- The indexing map $i \mapsto A_i$ of an association scheme is injective. -/
lemma IsAssociationScheme.injective (hA : IsAssociationScheme i₀ A) : Function.Injective A :=
  hA.linearIndependent.injective

/-- For every $(x, y) \in X \times X$, there exists a unique $i \in I$ with $A_i(x, y) = 1$. -/
lemma IsAssociationScheme.existsUnique_apply_eq_one (hA : IsAssociationScheme i₀ A) (x y : X) :
    ∃! i, A i x y = 1 :=
  existsUnique_apply_eq_one_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes x y

/-- Entrywise (Hadamard/Schur) orthogonality $A_i \circ A_j = \delta_{i, j} A_i$. -/
lemma IsAssociationScheme.hadamard_eq [DecidableEq I] (hA : IsAssociationScheme i₀ A) (i j : I) :
    Matrix.hadamard (A i) (A j) = if i = j then A i else 0 := Matrix.ext fun x y ↦ by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.hadamard_apply] using (hA.isZeroOneMatrix i).mul_self_entry x y
  · simp only [hij, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    rcases hA.isZeroOneMatrix i x y with h0 | h1
    · simp [h0]
    · simp [AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
        hA.sum_eq_allOnes h1 (Ne.symm hij)]
end Projections

/-- Equivalence between `IsAssociationScheme` and `IsRelAssociationScheme` via `relAdjMatrix`. -/
theorem isAssociationScheme_relAdjMatrix_iff {i₀ : I} {R : I → Set (X × X)} :
    IsAssociationScheme i₀ (fun i ↦ relAdjMatrix ℂ (R i)) ↔ IsRelAssociationScheme i₀ R := by
  refine ⟨fun hA ↦ ⟨fun i ↦ ?_, fun x y ↦ ?_, ?_, fun i ↦ ?_, fun i j k ↦ ?_⟩,
    fun ⟨hne, hpart, hi₀, hconv, hint⟩ ↦
      ⟨fun i ↦ isZeroOneMatrix_relAdjMatrix (R i),
        fun i ↦ AssociationScheme.relAdjMatrix_ne_zero (hne i),
        AssociationScheme.relAdjMatrix_eq_one_of_eq_diag hi₀,
        AssociationScheme.sum_relAdjMatrix_eq_allOnes hpart,
        fun i ↦ let ⟨i', hi'⟩ := hconv i; ⟨i', by rw [transpose_relAdjMatrix, hi']⟩,
        fun i j ↦ ?_⟩⟩
  · obtain ⟨x, y, hxy⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
      (hA.isZeroOneMatrix i) (hA.ne_zero i)
    have hmem : (x, y) ∈ matrixRel (relAdjMatrix ℂ (R i)) := hxy
    rw [matrixRel_relAdjMatrix] at hmem; exact ⟨(x, y), hmem⟩
  · simpa [← mem_matrixRel_iff, matrixRel_relAdjMatrix] using hA.existsUnique_apply_eq_one x y
  · ext ⟨x, y⟩
    simpa [Matrix.one_apply] using congr_arg (fun M ↦ (x, y) ∈ matrixRel M) hA.apply_i₀
  · obtain ⟨i', hi'⟩ := hA.exists_transpose i
    rw [transpose_relAdjMatrix] at hi'; exact ⟨i', by simpa using congr_arg matrixRel hi'⟩
  · obtain ⟨p, hp⟩ := hA.exists_mul_eq_sum i j
    obtain ⟨x₀, y₀, hxy₀⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
      (hA.isZeroOneMatrix k) (hA.ne_zero k)
    have hmem₀ : (x₀, y₀) ∈ R k := by simpa [← mem_matrixRel_iff] using hxy₀
    have heval : ∀ x y, (x, y) ∈ R k →
        ((Set.toFinite {z : X | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset.card : ℂ) = p k :=
      fun x y hmem ↦ by
        have hlhs := congr_fun (congr_fun hp x) y
        rwa [AssociationScheme.relAdjMatrix_mul_apply_eq_card,
          AssociationScheme.sum_smul_apply_of_apply_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes p
            (relAdjMatrix_apply_of_mem hmem)] at hlhs
    exact ⟨_, fun x y hmem ↦ Nat.cast_injective ((heval x y hmem).trans (heval x₀ y₀ hmem₀).symm)⟩
  · refine ⟨fun k ↦ Nat.cast (Classical.choose (hint i j k)), Matrix.ext fun x y ↦ ?_⟩
    obtain ⟨k, hk, huniq⟩ := hpart x y
    rw [AssociationScheme.relAdjMatrix_mul_apply_eq_card, Matrix.sum_apply, Finset.sum_eq_single k]
    · simp [relAdjMatrix_apply_of_mem hk, Classical.choose_spec (hint i j k) x y hk]
    · exact fun m _ hmk ↦ by simp [relAdjMatrix_apply_of_notMem fun hm ↦ hmk (huniq m hm)]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

/-- Every matrix association scheme induces a relational scheme via `matrixRel`. -/
theorem IsAssociationScheme.isRelAssociationScheme_matrixRel {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) : IsRelAssociationScheme i₀ (fun i ↦ matrixRel (A i)) := by
  rw [← isAssociationScheme_relAdjMatrix_iff]
  convert hA using 1; ext i x y; rw [(hA.isZeroOneMatrix i).relAdjMatrix_matrixRel]

/-- Relational equivalence for `IsCommAssociationScheme` via `relAdjMatrix`. -/
theorem isCommAssociationScheme_relAdjMatrix_iff {i₀ : I} {R : I → Set (X × X)} :
    IsCommAssociationScheme i₀ (fun i ↦ relAdjMatrix ℂ (R i)) ↔
      IsCommRelAssociationScheme i₀ R := by
  rw [isCommAssociationScheme_iff, isCommRelAssociationScheme_iff,
    isAssociationScheme_relAdjMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcomm i j x y ↦ ?_, fun hcomm i j ↦ Matrix.ext fun x y ↦ ?_⟩
  · have hxy := congr_fun (congr_fun (hcomm i j) x) y
    rwa [relAdjMatrix_mul_apply_eq_card, relAdjMatrix_mul_apply_eq_card, Nat.cast_inj] at hxy
  · simp [relAdjMatrix_mul_apply_eq_card, hcomm i j x y]

/-- Relational equivalence for `IsSymmAssociationScheme` via `relAdjMatrix`. -/
theorem isSymmAssociationScheme_relAdjMatrix_iff {i₀ : I} {R : I → Set (X × X)} :
    IsSymmAssociationScheme i₀ (fun i ↦ relAdjMatrix ℂ (R i)) ↔
      IsSymmRelAssociationScheme i₀ R := by
  rw [isSymmAssociationScheme_iff, isSymmRelAssociationScheme_iff,
    isAssociationScheme_relAdjMatrix_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Matrix.IsSymm, transpose_relAdjMatrix]
  exact ⟨fun h ↦ by simpa using congr_arg matrixRel h, fun h ↦ by rw [h]⟩

/-- Reindexing invariance of `IsAssociationScheme` along a pointed equivalence $e : J \simeq I$. -/
theorem IsAssociationScheme.reindex {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsAssociationScheme i₀ A) {j₀ : J} (e : J ≃ I) (he : e j₀ = i₀) :
    IsAssociationScheme j₀ (A ∘ e) :=
  ⟨fun j ↦ hA.isZeroOneMatrix (e j), fun j ↦ hA.ne_zero (e j),
    by simp [Function.comp_apply, he, hA.apply_i₀],
    by simpa [Function.comp_apply] using (Equiv.sum_comp e A).trans hA.sum_eq_allOnes,
    fun j ↦ let ⟨i', hi'⟩ := hA.exists_transpose (e j)
      ⟨e.symm i', by simp [Function.comp_apply, hi']⟩,
    fun j₁ j₂ ↦ let ⟨p, hp⟩ := hA.exists_mul_eq_sum (e j₁) (e j₂)
      ⟨p ∘ e, by simpa [Function.comp_apply] using hp.trans (Equiv.sum_comp e _).symm⟩⟩

/-- Reindexing invariance of `IsCommAssociationScheme` along a pointed equivalence. -/
theorem IsCommAssociationScheme.reindex {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsCommAssociationScheme i₀ A) {j₀ : J} (e : J ≃ I) (he : e j₀ = i₀) :
    IsCommAssociationScheme j₀ (A ∘ e) :=
  ⟨hA.1.reindex e he, fun j₁ j₂ ↦ hA.mul_comm (e j₁) (e j₂)⟩

/-- Reindexing invariance of `IsSymmAssociationScheme` along a pointed equivalence. -/
theorem IsSymmAssociationScheme.reindex {i₀ : I} {A : I → Matrix X X ℂ}
    (hA : IsSymmAssociationScheme i₀ A) {j₀ : J} (e : J ≃ I) (he : e j₀ = i₀) :
    IsSymmAssociationScheme j₀ (A ∘ e) :=
  ⟨hA.1.reindex e he, fun j ↦ hA.isSymm (e j)⟩
end SchemeDefinitionsAndEquivalence

section IntersectionNumbersAndValencies
open scoped Matrix
open AssociationScheme
namespace AssociationScheme

/-- Canonical intersection number $p_{ij}^k \in \mathbb{N}$ of a matrix family $A$. -/
noncomputable def intersectionNumber {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i j k : I) : ℕ :=
  @dite _ (∃ p : X × X, A k p.1 p.2 = 1) (Classical.propDecidable _)
    (fun h ↦ (@Finset.filter X (fun z ↦ A i h.choose.1 z = 1 ∧ A j z h.choose.2 = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card) (fun _ ↦ 0)

/-- Definitional unfolding of `AssociationScheme.intersectionNumber`. -/
lemma intersectionNumber_def {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (i j k : I) :
    intersectionNumber A i j k = @dite _ (∃ p : X × X, A k p.1 p.2 = 1) (Classical.propDecidable _)
      (fun h ↦ (@Finset.filter X (fun z ↦ A i h.choose.1 z = 1 ∧ A j z h.choose.2 = 1)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card) (fun _ ↦ 0) := rfl

/-- Canonical valency $k_i \in \mathbb{N}$ of the $i$-th relation matrix $A_i$. -/
noncomputable def valency {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (i : I) : ℕ :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun h ↦ (@Finset.filter X (fun y ↦ A i (Classical.choice h) y = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card) (fun _ ↦ 0)

/-- Definitional unfolding of `AssociationScheme.valency`. -/
lemma valency_def {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (i : I) :
    valency A i = @dite _ (Nonempty X) (Classical.propDecidable _)
      (fun h ↦ (@Finset.filter X (fun y ↦ A i (Classical.choice h) y = 1)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card) (fun _ ↦ 0) := rfl

private lemma self_eq_sum_ite {X I : Type*} [Fintype I] [DecidableEq I]
    (B : I → Matrix X X ℂ) (j : I) :
    B j = ∑ m, ((if j = m then 1 else 0 : ℕ) : ℂ) • B m := by
  rw [Finset.sum_eq_single j]
  · simp
  · exact fun m _ hmj ↦ by simp [Ne.symm hmj]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ j))
end AssociationScheme

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsAssociationScheme
/-- The unique transpose index $i' \in I$ satisfying $(A_i)^{\mathsf{T}} = A_{i'}$. -/
noncomputable def transposeIndex (hA : IsAssociationScheme i₀ A) (i : I) : I :=
  Classical.choose (hA.exists_transpose i)

/-- Definitional unfolding of `IsAssociationScheme.transposeIndex`. -/
lemma transposeIndex_def (hA : IsAssociationScheme i₀ A) (i : I) :
    hA.transposeIndex i = Classical.choose (hA.exists_transpose i) := rfl

/-- Defining identity $(A_i)^{\mathsf{T}} = A_{i'}$ for `IsAssociationScheme.transposeIndex`. -/
lemma transpose_eq (hA : IsAssociationScheme i₀ A) (i : I) : (A i)ᵀ = A (hA.transposeIndex i) :=
  Classical.choose_spec (hA.exists_transpose i)

/-- Since $A_i$ has $\{0, 1\}$-entries, its conjugate transpose equals $A_{i'}$. -/
lemma conjTranspose_eq (hA : IsAssociationScheme i₀ A) (i : I) : (A i)ᴴ = A (hA.transposeIndex i) :=
  ((hA.isZeroOneMatrix i).conjTranspose_eq_transpose).trans (hA.transpose_eq i)

/-- The transpose index map $i \mapsto i'$ is an involution on $I$. -/
@[simp] lemma transposeIndex_involutive (hA : IsAssociationScheme i₀ A) (i : I) :
    hA.transposeIndex (hA.transposeIndex i) = i :=
  hA.injective (by rw [← hA.transpose_eq, ← hA.transpose_eq, Matrix.transpose_transpose])

/-- The diagonal index $i_0$ is fixed by `IsAssociationScheme.transposeIndex`. -/
@[simp] lemma transposeIndex_i₀ (hA : IsAssociationScheme i₀ A) : hA.transposeIndex i₀ = i₀ :=
  hA.injective (by rw [← hA.transpose_eq, hA.apply_i₀, Matrix.transpose_one])

/-- Any symmetric adjacency matrix $A_i$ has $i' = i$. -/
lemma transposeIndex_eq_self_of_isSymm (hA : IsAssociationScheme i₀ A) {i : I}
    (hsym : (A i).IsSymm) : hA.transposeIndex i = i :=
  hA.injective ((hA.transpose_eq i).symm.trans hsym)

/-- Structure constant uniqueness: $A_i A_j = \sum_k p_k A_k$ forces $p_k = p_{ij}^k$. -/
lemma eq_intersectionNumber_of_mul_eq_sum (hA : IsAssociationScheme i₀ A) {i j : I} {p : I → ℂ}
    (hp : A i * A j = ∑ k, p k • A k) (k : I) : p k = (intersectionNumber A i j k : ℂ) := by
  have hex : ∃ q : X × X, A k q.1 q.2 = 1 :=
    let ⟨x, y, h⟩ := exists_apply_eq_one_of_ne_zero (hA.isZeroOneMatrix k) (hA.ne_zero k)
    ⟨(x, y), h⟩
  have hlhs := congr_fun (congr_fun hp hex.choose.1) hex.choose.2
  rw [mul_apply_eq_card_filter (hA.isZeroOneMatrix i) (hA.isZeroOneMatrix j),
    sum_smul_apply_of_apply_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes p hex.choose_spec] at hlhs
  rw [← hlhs, intersectionNumber_def]; simp only [hex, ↓reduceDIte]; congr 2; ext z; simp

/-- Adjacency matrix multiplication law $A_i A_j = \sum_{k \in I} p_{ij}^k A_k$. -/
lemma mul_eq_sum_intersectionNumber (hA : IsAssociationScheme i₀ A) (i j : I) :
    A i * A j = ∑ k, (intersectionNumber A i j k : ℂ) • A k :=
  let ⟨p, hp⟩ := hA.exists_mul_eq_sum i j
  hp.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hA.eq_intersectionNumber_of_mul_eq_sum hp k])

/-- For $A_k(x, y) = 1$, the number of $z \in X$ with $A_i(x, z) = 1 = A_j(z, y)$ is $p_{ij}^k$. -/
lemma card_filter_eq_intersectionNumber (hA : IsAssociationScheme i₀ A) {i j k : I} {x y : X}
    (hk : A k x y = 1) [DecidablePred fun z : X ↦ A i x z = 1 ∧ A j z y = 1] :
    (Finset.univ.filter fun z : X ↦ A i x z = 1 ∧ A j z y = 1).card =
      intersectionNumber A i j k := by
  have hmul := congr_fun (congr_fun (hA.mul_eq_sum_intersectionNumber i j) x) y
  rw [mul_apply_eq_card_filter (hA.isZeroOneMatrix i) (hA.isZeroOneMatrix j),
    sum_smul_apply_of_apply_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes _ hk] at hmul
  convert Nat.cast_injective hmul
end IsAssociationScheme

/-- Characterization of `IsCommAssociationScheme` via symmetric intersection numbers. -/
theorem isCommAssociationScheme_iff_exists_symm_intersection :
    IsCommAssociationScheme i₀ A ↔ (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧ A i₀ = 1 ∧
      ∑ i, A i = allOnes X ℂ ∧ (∀ i, ∃ i', (A i)ᵀ = A i') ∧ ∃ p : I → I → I → ℂ,
        (∀ i j, A i * A j = ∑ k, p i j k • A k) ∧ (∀ i j k, p i j k = p j i k) :=
  ⟨fun hcomm ↦ ⟨hcomm.1.isZeroOneMatrix, hcomm.1.ne_zero, hcomm.1.apply_i₀,
    hcomm.1.sum_eq_allOnes, hcomm.1.exists_transpose, fun i j k ↦ (intersectionNumber A i j k : ℂ),
    hcomm.1.mul_eq_sum_intersectionNumber, fun i j k ↦
      (hcomm.1.eq_intersectionNumber_of_mul_eq_sum
        ((hcomm.mul_comm i j).trans (hcomm.1.mul_eq_sum_intersectionNumber j i)) k).symm⟩,
    fun ⟨hzo, hne, hi₀, hsum, htr, p, hmul, hsym⟩ ↦
      ⟨⟨hzo, hne, hi₀, hsum, htr, fun i j ↦ ⟨p i j, hmul i j⟩⟩, fun i j ↦ (hmul i j).trans
        ((Finset.sum_congr rfl fun k _ ↦ by rw [hsym i j k]).trans (hmul j i).symm)⟩⟩

/-- Symmetry $p_{ij}^k = p_{ji}^k$ of intersection numbers in a commutative association scheme. -/
lemma IsCommAssociationScheme.intersectionNumber_comm (hcomm : IsCommAssociationScheme i₀ A)
    (i j k : I) : intersectionNumber A i j k = intersectionNumber A j i k :=
  Nat.cast_injective (hcomm.1.eq_intersectionNumber_of_mul_eq_sum
    ((hcomm.mul_comm i j).trans (hcomm.1.mul_eq_sum_intersectionNumber j i)) k).symm

/-- Every symmetric association scheme is commutative. -/
lemma IsSymmAssociationScheme.isCommAssociationScheme (hsym : IsSymmAssociationScheme i₀ A) :
    IsCommAssociationScheme i₀ A := by
  refine ⟨hsym.isAssociationScheme, fun i j ↦ ?_⟩
  calc A i * A j = ∑ k, (intersectionNumber A i j k : ℂ) • (A k)ᵀ := by
        rw [hsym.1.mul_eq_sum_intersectionNumber]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [(hsym.isSymm k).eq]
    _ = (A i * A j)ᵀ := by
        rw [hsym.1.mul_eq_sum_intersectionNumber, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (Matrix.transpose_smul _ _).symm
    _ = A j * A i := by rw [Matrix.transpose_mul, (hsym.isSymm j).eq, (hsym.isSymm i).eq]

namespace IsAssociationScheme
/-- Left identity law for intersection numbers: $p_{i_0, j}^k = \delta_{j, k}$. -/
lemma intersectionNumber_i₀_left [DecidableEq I] (hA : IsAssociationScheme i₀ A) (j k : I) :
    intersectionNumber A i₀ j k = if j = k then 1 else 0 := by
  have h := (congr_arg (· * A j) hA.apply_i₀).trans
    ((one_mul _).trans (AssociationScheme.self_eq_sum_ite A j))
  exact Nat.cast_injective (hA.eq_intersectionNumber_of_mul_eq_sum h k).symm

/-- Right identity law for intersection numbers: $p_{i, i_0}^k = \delta_{i, k}$. -/
lemma intersectionNumber_i₀_right [DecidableEq I] (hA : IsAssociationScheme i₀ A) (i k : I) :
    intersectionNumber A i i₀ k = if i = k then 1 else 0 := by
  have h := (congr_arg (A i * ·) hA.apply_i₀).trans
    ((mul_one _).trans (AssociationScheme.self_eq_sum_ite A i))
  exact Nat.cast_injective (hA.eq_intersectionNumber_of_mul_eq_sum h k).symm

/-- Diagonal entries of $A_k$ equal `1` if $k = i_0$ and `0` otherwise. -/
lemma diag_apply_eq (hA : IsAssociationScheme i₀ A) (k : I) (x : X) :
    A k x x = @ite ℂ (k = i₀) (Classical.propDecidable _) 1 0 := by
  have hi₀x : A i₀ x x = 1 := by rw [hA.apply_i₀, Matrix.one_apply_eq]
  by_cases hk : k = i₀
  · subst hk; simp [hi₀x]
  · simp [hk, AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
      hA.sum_eq_allOnes hi₀x hk]

private lemma card_row_eq_intersectionNumber (hA : IsAssociationScheme i₀ A) (i : I) (x : X)
    [DecidablePred fun y : X ↦ A i x y = 1] :
    (Finset.univ.filter fun y : X ↦ A i x y = 1).card =
      intersectionNumber A i (hA.transposeIndex i) i₀ := by
  have hi₀x : A i₀ x x = 1 := by rw [hA.apply_i₀, Matrix.one_apply_eq]
  rw [← hA.card_filter_eq_intersectionNumber hi₀x]
  congr 1; ext y; simp [← hA.transpose_eq, Matrix.transpose_apply]

/-- Valency expressed as the diagonal intersection number $k_i = p_{i, i'}^{i_0}$. -/
lemma valency_eq_intersectionNumber (hA : IsAssociationScheme i₀ A) (i : I) :
    valency A i = intersectionNumber A i (hA.transposeIndex i) i₀ := by
  have hne := hA.nonempty_vertex
  rw [valency_def]; simp only [hne, ↓reduceDIte]
  exact hA.card_row_eq_intersectionNumber i (Classical.choice hne)

/-- Every row of $A_i$ has exactly $k_i$ entries equal to $1$. -/
lemma card_row_eq_valency (hA : IsAssociationScheme i₀ A) (i : I) (x : X)
    [DecidablePred fun y : X ↦ A i x y = 1] :
    (Finset.univ.filter fun y : X ↦ A i x y = 1).card = valency A i := by
  rw [hA.card_row_eq_intersectionNumber, hA.valency_eq_intersectionNumber]

/-- Diagonal intersection-number law: $p_{ij}^{i_0} = \delta_{j, i'} k_i$. -/
lemma intersectionNumber_i₀_upper [DecidableEq I] (hA : IsAssociationScheme i₀ A) (i j : I) :
    intersectionNumber A i j i₀ = if j = hA.transposeIndex i then valency A i else 0 := by
  classical
  obtain ⟨x⟩ := hA.nonempty_vertex
  have hi₀x : A i₀ x x = 1 := by rw [hA.apply_i₀, Matrix.one_apply_eq]
  rw [← hA.card_filter_eq_intersectionNumber hi₀x]
  by_cases hj : j = hA.transposeIndex i
  · subst hj; simp only [↓reduceIte, ← hA.card_row_eq_valency i x]
    congr 1; ext z; simp [← hA.transpose_eq, Matrix.transpose_apply]
  · simp only [hj, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_imp_iff, not_and]
    intro z hiz hjz
    have htr : A (hA.transposeIndex i) z x = 1 := by
      rw [← hA.transpose_eq, Matrix.transpose_apply, hiz]
    exact one_ne_zero (hjz.symm.trans (AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes
      hA.isZeroOneMatrix hA.sum_eq_allOnes htr hj))

/-- The diagonal relation $A_{i_0} = I_X$ has valency $k_{i_0} = 1$. -/
lemma valency_i₀ (hA : IsAssociationScheme i₀ A) : valency A i₀ = 1 := by
  classical simp [hA.valency_eq_intersectionNumber, hA.intersectionNumber_i₀_left]

/-- Every relation of an association scheme has positive valency $k_i > 0$. -/
lemma valency_pos (hA : IsAssociationScheme i₀ A) (i : I) : 0 < valency A i := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero (hA.isZeroOneMatrix i) (hA.ne_zero i)
  exact hA.card_row_eq_valency i x ▸
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩

/-- Constant row-sum identity $A_i \mathbf{1} = k_i \mathbf{1}$. -/
lemma mulVec_ones (hA : IsAssociationScheme i₀ A) (i : I) :
    A i *ᵥ (fun _ ↦ 1) = fun _ ↦ (valency A i : ℂ) := by
  classical
  ext x; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ y : X, A i x y * 1 = if A i x y = 1 then 1 else 0 := fun y ↦ by
    rcases hA.isZeroOneMatrix i x y with h0 | h1 <;> simp [*]
  simp_rw [hterm, ← hA.card_row_eq_valency i x]; simp

private lemma sum_entries_eq_card_mul_valency (hA : IsAssociationScheme i₀ A) (i : I) :
    (∑ x : X, ∑ y : X, A i x y) = (Fintype.card X * valency A i : ℂ) := by
  have hrow : ∀ x : X, (∑ y : X, A i x y) = (valency A i : ℂ) := fun x ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (hA.mulVec_ones i) x
  simp [hrow]

/-- Valency invariance under transposition: $k_{i'} = k_i$. -/
@[simp] lemma valency_transposeIndex (hA : IsAssociationScheme i₀ A) (i : I) :
    valency A (hA.transposeIndex i) = valency A i := by
  have hcard : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hA.nonempty_vertex
  have heq : (Fintype.card X * valency A (hA.transposeIndex i) : ℂ) =
      (Fintype.card X * valency A i : ℂ) := by
    rw [← hA.sum_entries_eq_card_mul_valency, ← hA.sum_entries_eq_card_mul_valency]
    simp_rw [← hA.transpose_eq, Matrix.transpose_apply]; exact Finset.sum_comm
  exact Nat.eq_of_mul_eq_mul_left hcard (by exact_mod_cast heq)

/-- Constant column-sum identity $(A_i)^{\mathsf{T}} \mathbf{1} = k_i \mathbf{1}$. -/
lemma transpose_mulVec_ones (hA : IsAssociationScheme i₀ A) (i : I) :
    (A i)ᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ (valency A i : ℂ) := by
  rw [hA.transpose_eq, hA.mulVec_ones, hA.valency_transposeIndex]

/-- Trace formula for adjacency matrices: $\mathrm{tr}(A_k) = \delta_{k, i_0} |X|$. -/
lemma trace_eq (hA : IsAssociationScheme i₀ A) (k : I) :
    (A k).trace = @ite ℂ (k = i₀) (Classical.propDecidable _) (Fintype.card X : ℂ) 0 := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, hA.diag_apply_eq]
  by_cases hk : k = i₀ <;> simp [hk]

/-- Trace orthogonality of adjacency matrices: $\mathrm{tr}(A_i^* A_j) = \delta_{i, j} |X| k_i$. -/
lemma trace_conjTranspose_mul [DecidableEq I] (hA : IsAssociationScheme i₀ A) (i j : I) :
    ((A i)ᴴ * A j).trace = if i = j then (Fintype.card X * valency A i : ℂ) else 0 := by
  rw [hA.conjTranspose_eq, hA.mul_eq_sum_intersectionNumber, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, hA.trace_eq]
  rw [Finset.sum_eq_single i₀]
  · by_cases hij : i = j
    · subst hij; simp [hA.intersectionNumber_i₀_upper, mul_comm]
    · simp [hij, Ne.symm hij, hA.intersectionNumber_i₀_upper]
  · exact fun k _ hki ↦ by simp [hki]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ i₀))

/-- Right multiplication of an adjacency matrix $A_i$ by $J_X$ scales $J_X$ by $k_i$. -/
lemma mul_allOnes (hA : IsAssociationScheme i₀ A) (i : I) :
    A i * allOnes X ℂ = (valency A i : ℂ) • allOnes X ℂ :=
  Matrix.ext fun x _ ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hA.mulVec_ones i) x

/-- Left multiplication of an adjacency matrix $A_i$ by $J_X$ scales $J_X$ by $k_i$. -/
lemma allOnes_mul (hA : IsAssociationScheme i₀ A) (i : I) :
    allOnes X ℂ * A i = (valency A i : ℂ) • allOnes X ℂ := by
  simpa [Matrix.transpose_mul, Matrix.transpose_smul, ← hA.transpose_eq,
    hA.valency_transposeIndex] using
      congr_arg Matrix.transpose (hA.mul_allOnes (hA.transposeIndex i))

/-- Partition of vertex count by valencies: $\sum_{i \in I} k_i = |X|$. -/
lemma sum_valency (hA : IsAssociationScheme i₀ A) : ∑ i : I, valency A i = Fintype.card X := by
  obtain ⟨x⟩ := hA.nonempty_vertex
  apply Nat.cast_injective (R := ℂ)
  have h := congr_fun (congr_arg (· *ᵥ fun _ : X ↦ (1 : ℂ)) hA.sum_eq_allOnes) x
  rw [Matrix.sum_mulVec, Finset.sum_apply,
    Finset.sum_congr rfl fun i _ ↦ by rw [hA.mulVec_ones]] at h
  simpa [Matrix.mulVec, dotProduct] using h

/-- Row-sum identity for intersection numbers: $\sum_{j \in I} p_{ij}^k = k_i$. -/
lemma sum_intersectionNumber_right (hA : IsAssociationScheme i₀ A) (i k : I) :
    ∑ j : I, intersectionNumber A i j k = valency A i := by
  obtain ⟨x, y, hkx⟩ := exists_apply_eq_one_of_ne_zero (hA.isZeroOneMatrix k) (hA.ne_zero k)
  have h : (A i * allOnes X ℂ) x y = (valency A i : ℂ) := by simp [hA.mul_allOnes]
  rw [← hA.sum_eq_allOnes, Matrix.mul_sum, Matrix.sum_apply] at h
  simp_rw [hA.mul_eq_sum_intersectionNumber,
    sum_smul_apply_of_apply_eq_one hA.isZeroOneMatrix hA.sum_eq_allOnes _ hkx] at h
  exact_mod_cast h

private lemma eq_of_trace_mul_eq (hA : IsAssociationScheme i₀ A) {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    (h : ((A k₁)ᴴ * (A i₁ * A j₁)).trace = ((A k₂)ᴴ * (A i₂ * A j₂)).trace) :
    valency A k₁ * intersectionNumber A i₁ j₁ k₁ =
      valency A k₂ * intersectionNumber A i₂ j₂ k₂ := by
  classical
  have eval (a b c : I) : ((A c)ᴴ * (A a * A b)).trace =
      (Fintype.card X : ℂ) * (valency A c * intersectionNumber A a b c) := by
    rw [hA.mul_eq_sum_intersectionNumber a b, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, hA.trace_conjTranspose_mul]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]; ring
    · exact fun m _ hmc ↦ by simp [Ne.symm hmc]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ c))
  rw [eval, eval] at h
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr hA.nonempty_vertex)
    (by exact_mod_cast h)

/-- First reciprocity law for intersection numbers: $k_k p_{ij}^k = k_i p_{k, j'}^i$. -/
lemma valency_mul_intersectionNumber_left (hA : IsAssociationScheme i₀ A) (i j k : I) :
    valency A k * intersectionNumber A i j k =
      valency A i * intersectionNumber A k (hA.transposeIndex j) i :=
  hA.eq_of_trace_mul_eq <| by
    rw [← Matrix.trace_transpose ((A i)ᴴ * (A k * A (hA.transposeIndex j)))]
    simp only [hA.conjTranspose_eq, Matrix.transpose_mul, hA.transpose_eq,
      hA.transposeIndex_involutive]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Second reciprocity law for intersection numbers: $k_k p_{ij}^k = k_j p_{i', k}^j$. -/
lemma valency_mul_intersectionNumber_right (hA : IsAssociationScheme i₀ A) (i j k : I) :
    valency A k * intersectionNumber A i j k =
      valency A j * intersectionNumber A (hA.transposeIndex i) k j :=
  hA.eq_of_trace_mul_eq <| by
    rw [← Matrix.trace_transpose ((A j)ᴴ * (A (hA.transposeIndex i) * A k))]
    simp only [hA.conjTranspose_eq, Matrix.transpose_mul, hA.transpose_eq,
      hA.transposeIndex_involutive, Matrix.mul_assoc]

/-- Every symmetric non-diagonal relation $A_i$ ($i \ne i_0$) defines a loopless `SimpleGraph`. -/
def toSimpleGraph (hA : IsAssociationScheme i₀ A) {i : I} (hi : i ≠ i₀) (hsym : (A i).IsSymm) :
    SimpleGraph X where
  Adj x y := A i x y = 1
  symm := ⟨fun x y hxy ↦ (hsym.apply x y).trans hxy⟩
  loopless := ⟨fun x hxx ↦
    one_ne_zero (hxx.symm.trans (by simpa [hi] using hA.diag_apply_eq i x))⟩

/-- Definitional unfolding of `IsAssociationScheme.toSimpleGraph`. -/
lemma toSimpleGraph_def (hA : IsAssociationScheme i₀ A) {i : I} (hi : i ≠ i₀)
    (hsym : (A i).IsSymm) : hA.toSimpleGraph hi hsym = ⟨fun x y ↦ A i x y = 1,
      ⟨fun x y hxy ↦ (hsym.apply x y).trans hxy⟩,
      ⟨fun x hxx ↦ one_ne_zero (hxx.symm.trans (by simpa [hi] using hA.diag_apply_eq i x))⟩⟩ := rfl

/-- Adjacency characterization of `IsAssociationScheme.toSimpleGraph`. -/
@[simp, grind =] lemma toSimpleGraph_adj (hA : IsAssociationScheme i₀ A) {i : I} (hi : i ≠ i₀)
    (hsym : (A i).IsSymm) (x y : X) : (hA.toSimpleGraph hi hsym).Adj x y ↔ A i x y = 1 := Iff.rfl

/-- The complex adjacency matrix of `IsAssociationScheme.toSimpleGraph` equals $A_i$. -/
@[simp] lemma adjMatrix_toSimpleGraph (hA : IsAssociationScheme i₀ A) {i : I} (hi : i ≠ i₀)
    (hsym : (A i).IsSymm) [DecidableRel (hA.toSimpleGraph hi hsym).Adj] :
    (hA.toSimpleGraph hi hsym).adjMatrix ℂ = A i := by
  ext x y; rcases hA.isZeroOneMatrix i x y with h0 | h1 <;> simp [*]

/-- The simple graph of any symmetric non-diagonal relation $A_i$ is regular of degree $k_i$. -/
lemma isRegularOfDegree_toSimpleGraph (hA : IsAssociationScheme i₀ A) {i : I} (hi : i ≠ i₀)
    (hsym : (A i).IsSymm) [DecidableRel (hA.toSimpleGraph hi hsym).Adj] :
    (hA.toSimpleGraph hi hsym).IsRegularOfDegree (valency A i) := fun x ↦ by
  rw [SimpleGraph.degree, ← hA.card_row_eq_valency i x]
  congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
end IsAssociationScheme
end IntersectionNumbersAndValencies

section SchemeWitnesses
open scoped Matrix
open AssociationScheme
namespace AssociationScheme

/-- The $1$-class complete-graph scheme on $X$, with $A_0 = I_X$ and $A_1 = J_X - I_X$. -/
def completeSchemeAdj (X : Type*) [DecidableEq X] (i : Fin 2) : Matrix X X ℂ :=
  if i = 0 then 1 else allOnes X ℂ - 1

/-- Definitional unfolding of `AssociationScheme.completeSchemeAdj`. -/
lemma completeSchemeAdj_def (X : Type*) [DecidableEq X] (i : Fin 2) :
    completeSchemeAdj X i = if i = 0 then 1 else allOnes X ℂ - 1 := rfl

/-- The diagonal matrix of the complete-graph scheme is `1`. -/
@[simp, grind =] lemma completeSchemeAdj_zero (X : Type*) [DecidableEq X] :
    completeSchemeAdj X 0 = 1 := rfl

/-- The non-diagonal matrix of the complete-graph scheme is `allOnes X ℂ - 1`. -/
@[simp, grind =] lemma completeSchemeAdj_one (X : Type*) [DecidableEq X] :
    completeSchemeAdj X 1 = allOnes X ℂ - 1 := rfl

/-- On any finite nontrivial type $X$, `completeSchemeAdj X` is a symmetric association scheme. -/
theorem isSymmAssociationScheme_completeSchemeAdj (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] : IsSymmAssociationScheme (0 : Fin 2) (completeSchemeAdj X) := by
  have hsym : ∀ i : Fin 2, (completeSchemeAdj X i).IsSymm := fun i ↦ by
    fin_cases i
    · exact Matrix.isSymm_one
    · rw [Matrix.IsSymm, Fin.mk_one, completeSchemeAdj_one]; simp [Matrix.transpose_sub]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, rfl, by ext; simp [Fin.sum_univ_two],
    fun i ↦ ⟨i, hsym i⟩, fun i j ↦ ?_⟩, hsym⟩
  · fin_cases i
    · exact IsZeroOneMatrix.one
    · exact fun x y ↦ if hxy : x = y then hxy ▸ Or.inl (by simp)
        else Or.inr (by simp [Matrix.one_apply_ne hxy])
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    fin_cases i <;> intro h0
    · simpa using congr_fun (congr_fun h0 x) x
    · simpa [Matrix.one_apply_ne hxy] using congr_fun (congr_fun h0 x) y
  · fin_cases i <;> fin_cases j
    · exact ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
    · exact ⟨![0, 1], by simp [Fin.sum_univ_two]⟩
    · exact ⟨![0, 1], by simp [Fin.sum_univ_two]⟩
    · refine ⟨![(Fintype.card X : ℂ) - 1, (Fintype.card X : ℂ) - 2], Matrix.ext fun x y ↦ ?_⟩
      have hm : (allOnes X ℂ * allOnes X ℂ) x y = Fintype.card X := by simp [Matrix.mul_apply]
      simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue, completeSchemeAdj_zero,
        completeSchemeAdj_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_mul,
        Matrix.mul_sub, mul_one, one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        hm, allOnes_apply, smul_eq_mul]; ring

private lemma card_class_pair {X I : Type*} [Fintype X] [DecidableEq I] (c : X → X → I)
    (x y : X) (i j : I) :
    (Set.toFinite {z : X | (x, z) ∈ {p : X × X | c p.1 p.2 = i} ∧
      (z, y) ∈ {p : X × X | c p.1 p.2 = j}}).toFinset.card =
      (Finset.univ.filter fun z : X ↦ c x z = i ∧ c z y = j).card := by
  rw [card_toFinset_toFinite_eq_natCard, ← Fintype.card_eq_nat_card]
  exact Fintype.card_of_subtype (Finset.univ.filter fun z : X ↦ c x z = i ∧ c z y = j)
    fun z ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z))

private lemma isRelAssociationScheme_of_class {X I : Type*} [Fintype X] [DecidableEq I]
    {i₀ : I} {c : X → X → I} (hne : ∀ i, ∃ p : X × X, c p.1 p.2 = i)
    (hdiag : ∀ x y, c x y = i₀ ↔ x = y) (hconv : ∀ i, ∃ i', ∀ x y, c y x = i ↔ c x y = i')
    (hint : ∀ i j k, ∃ p : ℕ, ∀ x y, c x y = k →
      (Finset.univ.filter fun z ↦ c x z = i ∧ c z y = j).card = p) :
    IsRelAssociationScheme i₀ (fun i ↦ {p : X × X | c p.1 p.2 = i}) :=
  ⟨hne, fun x y ↦ ⟨c x y, rfl, fun _ hj ↦ hj.symm⟩, Set.ext fun ⟨x, y⟩ ↦ hdiag x y,
    fun i ↦ let ⟨i', hi'⟩ := hconv i; ⟨i', Set.ext fun ⟨x, y⟩ ↦ hi' x y⟩,
    fun i j k ↦ let ⟨p, hp⟩ := hint i j k
      ⟨p, fun x y hxy ↦ (card_class_pair c x y i j).trans (hp x y hxy)⟩⟩

/-- Hamming distance class in $\mathrm{Fin}\,3$ on $\mathrm{Bool} \times \mathrm{Bool}$. -/
def cycleFourClass (x y : Bool × Bool) : Fin 3 :=
  if x = y then 0 else if x.1 ≠ y.1 ∧ x.2 ≠ y.2 then 2 else 1

/-- Adjacency matrices of the $2$-class symmetric Hamming scheme $H(2, 2)$ on $\mathrm{Bool}^2$. -/
noncomputable def cycleFourSchemeAdj (i : Fin 3) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  relAdjMatrix ℂ {p : (Bool × Bool) × (Bool × Bool) | cycleFourClass p.1 p.2 = i}

/-- Definitional unfolding of `AssociationScheme.cycleFourSchemeAdj`. -/
lemma cycleFourSchemeAdj_def (i : Fin 3) :
    cycleFourSchemeAdj i =
      relAdjMatrix ℂ {p : (Bool × Bool) × (Bool × Bool) | cycleFourClass p.1 p.2 = i} := rfl

/-- The $2$-class Hamming scheme `cycleFourSchemeAdj` on $\mathrm{Bool}^2$ is symmetric. -/
theorem isSymmAssociationScheme_cycleFourSchemeAdj :
    IsSymmAssociationScheme (0 : Fin 3) cycleFourSchemeAdj := by
  rw [funext cycleFourSchemeAdj_def, isSymmAssociationScheme_relAdjMatrix_iff]
  have hsym_c : ∀ x y : Bool × Bool, cycleFourClass y x = cycleFourClass x y := by decide
  have hex : ∀ m n r : Fin 3, ∃ p : Fin 5, ∀ x y : Bool × Bool, cycleFourClass x y = r →
      (Finset.univ.filter fun z : Bool × Bool ↦
        cycleFourClass x z = m ∧ cycleFourClass z y = n).card = p.val := by decide
  exact ⟨isRelAssociationScheme_of_class (by decide) (by decide)
    (fun i ↦ ⟨i, fun x y ↦ Iff.of_eq (congr_arg (· = i) (hsym_c x y))⟩)
    (fun i j k ↦ let ⟨p, hp⟩ := hex i j k; ⟨p.val, hp⟩),
    fun i ↦ Set.ext fun ⟨x, y⟩ ↦ Iff.of_eq (congr_arg (· = i) (hsym_c x y))⟩

/-- Directed difference class in $\mathrm{Fin}\,3$ on $\mathbb{Z}/3\mathbb{Z}$. -/
def directedThreeCycleClass (x y : ZMod 3) : Fin 3 := ⟨(y - x).val, (y - x).val_lt⟩

/-- Adjacency matrices of the directed $3$-cycle translation scheme on $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def directedThreeCycleAdj (i : Fin 3) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  relAdjMatrix ℂ {p : ZMod 3 × ZMod 3 | directedThreeCycleClass p.1 p.2 = i}

/-- Definitional unfolding of `AssociationScheme.directedThreeCycleAdj`. -/
lemma directedThreeCycleAdj_def (i : Fin 3) :
    directedThreeCycleAdj i =
      relAdjMatrix ℂ {p : ZMod 3 × ZMod 3 | directedThreeCycleClass p.1 p.2 = i} := rfl

/-- The directed $3$-cycle scheme on $\mathbb{Z}/3\mathbb{Z}$ is commutative. -/
theorem isCommAssociationScheme_directedThreeCycleAdj :
    IsCommAssociationScheme (0 : Fin 3) directedThreeCycleAdj := by
  rw [funext directedThreeCycleAdj_def, isCommAssociationScheme_relAdjMatrix_iff]
  have hex : ∀ m n r : Fin 3, ∃ p : Fin 4, ∀ x y : ZMod 3, directedThreeCycleClass x y = r →
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleClass x z = m ∧ directedThreeCycleClass z y = n).card = p.val := by
    decide
  refine ⟨isRelAssociationScheme_of_class (fun i ↦ ⟨(0, i.val), by fin_cases i <;> decide⟩)
    (by decide) (by decide) (fun i j k ↦ let ⟨p, hp⟩ := hex i j k; ⟨p.val, hp⟩), fun i j x y ↦ ?_⟩
  rw [card_class_pair directedThreeCycleClass, card_class_pair directedThreeCycleClass]
  exact (by decide : ∀ (m n : Fin 3) (a b : ZMod 3),
    (Finset.univ.filter fun z ↦
      directedThreeCycleClass a z = m ∧ directedThreeCycleClass z b = n).card =
    (Finset.univ.filter fun z ↦
      directedThreeCycleClass a z = n ∧ directedThreeCycleClass z b = m).card) i j x y

/-- The directed $3$-cycle scheme on $\mathbb{Z}/3\mathbb{Z}$ is not symmetric. -/
theorem not_isSymmAssociationScheme_directedThreeCycleAdj :
    ¬ IsSymmAssociationScheme (0 : Fin 3) directedThreeCycleAdj := fun hsym ↦ by
  have h01 := (hsym.isSymm 1).apply 0 1
  have h1 : directedThreeCycleAdj 1 0 1 = 1 := relAdjMatrix_apply_of_mem (by decide)
  have h0 : directedThreeCycleAdj 1 1 0 = 0 := relAdjMatrix_apply_of_notMem (by decide)
  exact one_ne_zero (h1.symm.trans (h01.symm.trans h0))

/-- Joint positive witness: finite nontrivial types $X$ and $I$ carrying a symmetric scheme. -/
theorem exists_isSymmAssociationScheme :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (i₀ : I) (A : I → Matrix X X ℂ),
      IsSymmAssociationScheme i₀ A :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, Fin 3, inferInstance, inferInstance,
    0, cycleFourSchemeAdj, isSymmAssociationScheme_cycleFourSchemeAdj⟩

private def nonSchemeThreeClass (x y : Fin 3) : Fin 3 :=
  if x = y then 0 else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 else 2

private lemma nonSchemeThree_props :
    let R : Fin 3 → Set (Fin 3 × Fin 3) := fun i ↦ {p | nonSchemeThreeClass p.1 p.2 = i}
    (∀ i, (R i).Nonempty) ∧ (∀ x y, ∃! i, (x, y) ∈ R i) ∧
    R 0 = {p | p.1 = p.2} ∧ (∀ i, Prod.swap ⁻¹' (R i) = R i) ∧
    ¬ IsRelAssociationScheme 0 R := by
  have hsym_c : ∀ x y : Fin 3, nonSchemeThreeClass y x = nonSchemeThreeClass x y := by decide
  have hdiag : ∀ x y : Fin 3, nonSchemeThreeClass x y = 0 ↔ x = y := by decide
  refine ⟨fun i ↦ ⟨(0, i), by fin_cases i <;> decide⟩,
    fun x y ↦ ⟨nonSchemeThreeClass x y, rfl, fun _ hj ↦ hj.symm⟩,
    Set.ext fun ⟨x, y⟩ ↦ hdiag x y,
    fun i ↦ Set.ext fun ⟨x, y⟩ ↦ Iff.of_eq (congr_arg (· = i) (hsym_c x y)), fun hrel ↦ ?_⟩
  obtain ⟨p, hp⟩ := hrel.2.2.2.2 1 1 0
  have h0 := (card_class_pair nonSchemeThreeClass 0 0 1 1).symm.trans (hp 0 0 (by decide))
  have h2 := (card_class_pair nonSchemeThreeClass 2 2 1 1).symm.trans (hp 2 2 (by decide))
  exact absurd (h0.trans h2.symm) (by decide)

/-- Symmetric partition on $\mathrm{Fin}\,3$ ($R_0 = \Delta$) failing `IsRelAssociationScheme`. -/
theorem exists_not_isRelAssociationScheme :
    ∃ (X : Type) (_ : Finite X) (_ : Nontrivial X) (I : Type) (_ : Nontrivial I) (i₀ : I)
      (R : I → Set (X × X)), (∀ i, (R i).Nonempty) ∧ (∀ x y, ∃! i, (x, y) ∈ R i) ∧
      R i₀ = {p | p.1 = p.2} ∧ (∀ i, Prod.swap ⁻¹' (R i) = R i) ∧
      ¬ IsRelAssociationScheme i₀ R :=
  ⟨Fin 3, inferInstance, inferInstance, Fin 3, inferInstance, 0, _, nonSchemeThree_props⟩

/-- Negative witness for `IsAssociationScheme` on $\mathrm{Fin}\,3$ with index $\mathrm{Fin}\,3$. -/
theorem exists_not_isAssociationScheme :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (I : Type) (_ : Fintype I) (_ : Nontrivial I) (i₀ : I) (A : I → Matrix X X ℂ),
      (∀ i, IsZeroOneMatrix (A i)) ∧ (∀ i, A i ≠ 0) ∧ A i₀ = 1 ∧
      ∑ i, A i = allOnes X ℂ ∧ (∀ i, (A i).IsSymm) ∧ ¬ IsAssociationScheme i₀ A := by
  obtain ⟨hne, hpart, hdiag, hsym, hnot⟩ := nonSchemeThree_props
  exact ⟨Fin 3, inferInstance, inferInstance, inferInstance, Fin 3, inferInstance, inferInstance,
    0, fun i ↦ relAdjMatrix ℂ {p | nonSchemeThreeClass p.1 p.2 = i},
    fun i ↦ isZeroOneMatrix_relAdjMatrix _, fun i ↦ relAdjMatrix_ne_zero (hne i),
    relAdjMatrix_eq_one_of_eq_diag hdiag, sum_relAdjMatrix_eq_allOnes hpart,
    fun i ↦ by rw [Matrix.IsSymm, transpose_relAdjMatrix, hsym i],
    mt isAssociationScheme_relAdjMatrix_iff.mp hnot⟩
end AssociationScheme
end SchemeWitnesses
