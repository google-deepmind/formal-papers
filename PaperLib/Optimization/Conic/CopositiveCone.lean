module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Copositive Matrices, Completely Positive Matrices, and Cone Duality

This module extends `Matrix.IsCopositive` from
`PaperLib.Optimization.Conic.StandardQuadratic.Basic` with cone, principal-submatrix,
nonnegative-congruence, and closedness properties, introduces the symmetric copositive matrix
predicate `Matrix.IsSymmCopositive`, and develops the copositive proper cone
`ProperCone.copositiveCone n` and completely positive proper cone
`ProperCone.completelyPositiveCone n` inside the real Frobenius symmetric matrix Hilbert space
`Matrix.SymmFrobenius n`:

1. **Copositive and symmetric copositive matrices**: cone, submatrix, diagonal, nonnegative
   congruence, positive-semidefinite inclusion, and topological closedness lemmas for
   `Matrix.IsCopositive` and `Matrix.IsSymmCopositive`.
2. **Copositive proper cone**: `ProperCone.copositiveCone n`, inclusion
   `ProperCone.psdCone_le_copositiveCone`, membership of entrywise nonnegative symmetric matrices,
   solidity, salience, and regularity (`ProperCone.isRegular_copositiveCone`).
3. **Completely positive proper cone**: `ProperCone.completelyPositiveCone n`, defined directly as
   finite sums of rank-one outer products `outerSelf v` with coordinatewise nonnegative `v`,
   together with its Carathéodory–compactness closedness proof.
4. **Copositive–completely positive cone duality**: exact Frobenius inner duality
   `ProperCone.innerDual_completelyPositiveCone` and `ProperCone.innerDual_copositiveCone`,
   inclusion `ProperCone.completelyPositiveCone_le_psdCone`, and salience, solidity, and
   regularity of `ProperCone.completelyPositiveCone n`.
5. **Concrete `Fin 2` witnesses**: strictness witnesses separating the positive semidefinite cone
   from both the symmetric copositive cone and the completely positive cone on `Fin 2`.

## Main declarations

- `Matrix.IsCopositive.dotProduct_mulVec_nonneg`, `Matrix.IsCopositive.zero`,
  `Matrix.IsCopositive.add`, `Matrix.IsCopositive.smul`, `Matrix.PosSemidef.isCopositive`,
  `Matrix.IsCopositive.submatrix`, `Matrix.IsCopositive.diag_nonneg`,
  `Matrix.IsCopositive.congruence_of_nonneg`, `Matrix.isClosed_setOf_isCopositive`.
- `Matrix.IsSymmCopositive`, `Matrix.isSymmCopositive_def`, `Matrix.isSymmCopositive_iff`,
  `Matrix.PosSemidef.isSymmCopositive`, `Matrix.isSymmCopositive_of_entrywise_nonneg`,
  `Matrix.IsSymmCopositive.submatrix`, `Matrix.IsSymmCopositive.diag_nonneg`,
  `Matrix.IsSymmCopositive.congruence_of_nonneg`, `Matrix.isClosed_setOf_isSymmCopositive`.
- `ProperCone.copositiveCone`, `ProperCone.copositiveCone_def`, `ProperCone.mem_copositiveCone_iff`,
  `ProperCone.mem_copositiveCone_iff_isSymmCopositive`, `ProperCone.psdCone_le_copositiveCone`,
  `ProperCone.mem_copositiveCone_of_nonneg_entries`, `ProperCone.isSolid_copositiveCone`,
  `ProperCone.isSalient_copositiveCone`, `ProperCone.isRegular_copositiveCone`.
- `ProperCone.isClosed_sum_outerSelf_nonneg`, `ProperCone.completelyPositiveCone`,
  `ProperCone.completelyPositiveCone_def`,
  `ProperCone.mem_completelyPositiveCone_iff_exists_sum_outerSelf`,
  `ProperCone.outerSelf_mem_completelyPositiveCone`,
  `ProperCone.entrywise_nonneg_of_mem_completelyPositiveCone`,
  `ProperCone.completelyPositiveCone_le_psdCone`.
- `ProperCone.innerDual_completelyPositiveCone`, `ProperCone.innerDual_copositiveCone`,
  `ProperCone.isSalient_completelyPositiveCone`, `ProperCone.isSolid_completelyPositiveCone`,
  `ProperCone.isRegular_completelyPositiveCone`.
- `Matrix.exists_isSymmCopositive_not_posSemidef_fin_two`,
  `ProperCone.exists_posSemidef_not_mem_completelyPositiveCone_fin_two`.

## References

* Soobin Choi, Valentina Cepeda, Andres Gomez, Shaoning Han, *Rank-one convexification for
  quadratic optimization problems with step function penalties*, arXiv:2504.16330 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Copositive and symmetric copositive real matrices -/

section Copositive
variable {n : Type*} [Fintype n]

/-- Nonnegativity of the quadratic form `v ⬝ᵥ (A *ᵥ v)` of a copositive matrix `A` on any
entrywise nonnegative vector `v`. -/
theorem IsCopositive.dotProduct_mulVec_nonneg {A : Matrix n n ℝ} (hA : A.IsCopositive)
    {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ dotProduct v (A *ᵥ v) :=
  hA v hv

/-- The zero matrix is copositive. -/
theorem IsCopositive.zero : (0 : Matrix n n ℝ).IsCopositive :=
  fun _ _ ↦ by simp

/-- The sum of two copositive matrices is copositive. -/
theorem IsCopositive.add {A B : Matrix n n ℝ} (hA : A.IsCopositive) (hB : B.IsCopositive) :
    (A + B).IsCopositive := fun v hv ↦ by
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA v hv) (hB v hv)

/-- A nonnegative real scalar multiple of a copositive matrix is copositive. -/
theorem IsCopositive.smul {A : Matrix n n ℝ} (hA : A.IsCopositive) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsCopositive := fun v hv ↦ by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA v hv)

/-- Every real positive semidefinite matrix is copositive. -/
theorem PosSemidef.isCopositive {A : Matrix n n ℝ} (hA : A.PosSemidef) : A.IsCopositive :=
  fun v _ ↦ by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v

/-- Pulling back a copositive matrix along any index map `f : m → n` via `A.submatrix f f` yields a
copositive matrix. -/
theorem IsCopositive.submatrix {m : Type*} [Fintype m] {A : Matrix n n ℝ} (hA : A.IsCopositive)
    (f : m → n) : (A.submatrix f f).IsCopositive := by
  classical
  intro v hv
  let w : n → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), v i
  have hw : ∀ j, 0 ≤ w j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hv i
  have hmul : ∀ j, (A *ᵥ w) j = ∑ l : m, A j (f l) * v l := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, w]
    calc ∑ k : n, A j k * ∑ l ∈ Finset.univ.filter (fun l ↦ f l = k), v l
      _ = ∑ k : n, ∑ l ∈ Finset.univ.filter (fun l ↦ f l = k), A j k * v l :=
          Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k : n, ∑ l ∈ Finset.univ.filter (fun l ↦ f l = k), A j (f l) * v l := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
          rw [(Finset.mem_filter.mp hl).2]
      _ = ∑ l : m, A j (f l) * v l :=
          Finset.sum_fiberwise_of_maps_to (fun l _ ↦ Finset.mem_univ (f l)) _
  have hquad : dotProduct v (A.submatrix f f *ᵥ v) = dotProduct w (A *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    calc ∑ i : m, v i * ∑ l : m, A (f i) (f l) * v l
      _ = ∑ i : m, v i * (A *ᵥ w) (f i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hmul (f i)]
      _ = ∑ j : n, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), v i * (A *ᵥ w) (f i) :=
          (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (f i)) _).symm
      _ = ∑ j : n, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), v i * (A *ᵥ w) j := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ j : n, w j * (A *ᵥ w) j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hquad]
  exact hA w hw

/-- Every copositive matrix has nonnegative diagonal entries. -/
theorem IsCopositive.diag_nonneg {A : Matrix n n ℝ} (hA : A.IsCopositive) (i : n) :
    0 ≤ A i i := by
  classical
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hA (Pi.single i 1) fun j ↦ by rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- Congruence `Bᵀ * A * B` of a copositive matrix `A` by any entrywise nonnegative matrix `B` is
copositive. -/
theorem IsCopositive.congruence_of_nonneg {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsCopositive) {B : Matrix n m ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    (Bᵀ * A * B).IsCopositive := fun v hv ↦ by
  have hBv : ∀ i, 0 ≤ (B *ᵥ v) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hv j)
  have hquad : dotProduct v ((Bᵀ * A * B) *ᵥ v) = dotProduct (B *ᵥ v) (A *ᵥ (B *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  exact hA (B *ᵥ v) hBv

/-- The set `{A : Matrix n n ℝ | A.IsCopositive}` of copositive matrices is closed in
`Matrix n n ℝ`. -/
theorem isClosed_setOf_isCopositive :
    IsClosed {A : Matrix n n ℝ | A.IsCopositive} := by
  have heq : {A : Matrix n n ℝ | A.IsCopositive} =
      ⋂ (v : n → ℝ) (_ : ∀ i, 0 ≤ v i), {A : Matrix n n ℝ | 0 ≤ dotProduct v (A *ᵥ v)} := by
    ext A; simp [PaperLib.Matrix.isCopositive_iff]
  rw [heq]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  have hcont : Continuous fun A : Matrix n n ℝ ↦ ∑ i : n, v i * ∑ j : n, A i j * v j := by fun_prop
  exact hcont

/-- A real `n × n` matrix `A` is *symmetric copositive* ($A \in \mathcal{C}_+^n$) if it is
symmetric (`A.IsSymm`) and copositive (`A.IsCopositive`). -/
def IsSymmCopositive (A : Matrix n n ℝ) : Prop :=
  A.IsSymm ∧ A.IsCopositive

/-- Definitional equality for `Matrix.IsSymmCopositive`. -/
lemma isSymmCopositive_def (A : Matrix n n ℝ) :
    A.IsSymmCopositive = (A.IsSymm ∧ A.IsCopositive) := rfl

@[simp, grind =] lemma isSymmCopositive_iff {A : Matrix n n ℝ} :
    A.IsSymmCopositive ↔ A.IsSymm ∧ A.IsCopositive := .rfl

/-- Every symmetric copositive matrix is symmetric. -/
theorem IsSymmCopositive.isSymm {A : Matrix n n ℝ} (hA : A.IsSymmCopositive) : A.IsSymm := hA.1

/-- Every symmetric copositive matrix is copositive. -/
theorem IsSymmCopositive.isCopositive {A : Matrix n n ℝ} (hA : A.IsSymmCopositive) :
    A.IsCopositive := hA.2

/-- Nonnegativity of `v ⬝ᵥ (A *ᵥ v)` for a symmetric copositive matrix `A` on `v ≥ 0`. -/
theorem IsSymmCopositive.dotProduct_mulVec_nonneg {A : Matrix n n ℝ} (hA : A.IsSymmCopositive)
    {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ dotProduct v (A *ᵥ v) :=
  hA.2.dotProduct_mulVec_nonneg hv

/-- The zero matrix is symmetric copositive. -/
theorem IsSymmCopositive.zero : (0 : Matrix n n ℝ).IsSymmCopositive :=
  ⟨Matrix.isSymm_zero, IsCopositive.zero⟩

/-- The sum of two symmetric copositive matrices is symmetric copositive. -/
theorem IsSymmCopositive.add {A B : Matrix n n ℝ} (hA : A.IsSymmCopositive)
    (hB : B.IsSymmCopositive) : (A + B).IsSymmCopositive :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

/-- A nonnegative scalar multiple of a symmetric copositive matrix is symmetric copositive. -/
theorem IsSymmCopositive.smul {A : Matrix n n ℝ} (hA : A.IsSymmCopositive) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsSymmCopositive :=
  ⟨hA.1.smul c, hA.2.smul hc⟩

/-- Every real positive semidefinite matrix is symmetric copositive. -/
theorem PosSemidef.isSymmCopositive {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.IsSymmCopositive :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, hA.isCopositive⟩

/-- Every symmetric matrix with entrywise nonnegative entries is symmetric copositive. -/
theorem isSymmCopositive_of_entrywise_nonneg {A : Matrix n n ℝ} (hAsym : A.IsSymm)
    (hAnn : ∀ i j, 0 ≤ A i j) : A.IsSymmCopositive :=
  ⟨hAsym, PaperLib.Matrix.isCopositive_of_nonneg_entries hAnn⟩

/-- Pulling back a symmetric copositive matrix along `f : m → n` via `A.submatrix f f` yields a
symmetric copositive matrix. -/
theorem IsSymmCopositive.submatrix {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSymmCopositive) (f : m → n) : (A.submatrix f f).IsSymmCopositive :=
  ⟨hA.1.submatrix f, hA.2.submatrix f⟩

/-- Every symmetric copositive matrix has nonnegative diagonal entries. -/
theorem IsSymmCopositive.diag_nonneg {A : Matrix n n ℝ} (hA : A.IsSymmCopositive) (i : n) :
    0 ≤ A i i := hA.2.diag_nonneg i

/-- Congruence `Bᵀ * A * B` of a symmetric copositive matrix `A` by any entrywise nonnegative
matrix `B` is symmetric copositive. -/
theorem IsSymmCopositive.congruence_of_nonneg {m : Type*} [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsSymmCopositive) {B : Matrix n m ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    (Bᵀ * A * B).IsSymmCopositive := by
  refine ⟨?_, hA.2.congruence_of_nonneg hB⟩
  change (Bᵀ * A * B)ᵀ = Bᵀ * A * B
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1.eq,
    Matrix.mul_assoc]

/-- The set `{A : Matrix n n ℝ | A.IsSymmCopositive}` of symmetric copositive matrices is closed in
`Matrix n n ℝ`. -/
theorem isClosed_setOf_isSymmCopositive :
    IsClosed {A : Matrix n n ℝ | A.IsSymmCopositive} := by
  have hsymm : IsClosed {A : Matrix n n ℝ | A.IsSymm} := by
    have heq : {A : Matrix n n ℝ | A.IsSymm} =
        ⋂ i : n, ⋂ j : n, {A : Matrix n n ℝ | A j i = A i j} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm]
      exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  simpa only [IsSymmCopositive, Set.ofPred_and] using hsymm.inter isClosed_setOf_isCopositive

end Copositive

end Matrix

/-! ### Copositive and completely positive proper cones -/

namespace ProperCone

section CopositiveCone

/-- The copositive proper cone $\mathcal{C}_n = \{X \in \mathbb{S}^n : X \text{ copositive}\}$ in
`Matrix.SymmFrobenius n`. -/
noncomputable def copositiveCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | X.toMatrix.IsCopositive}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢
    exact hX.add hY
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact Matrix.IsCopositive.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change ((c : ℝ) • X).toMatrix.IsCopositive
    rw [map_smul]
    exact hX.smul c.val_nonneg
  isClosed' :=
    Matrix.isClosed_setOf_isCopositive.preimage Matrix.SymmFrobenius.continuous_toMatrix

/-- Definitional carrier equality for `ProperCone.copositiveCone n`. -/
lemma copositiveCone_def (n : Type*) [Fintype n] :
    (copositiveCone n : Set (Matrix.SymmFrobenius n)) = {X | X.toMatrix.IsCopositive} := rfl

section CopositiveConeProps
variable {n : Type*} [Fintype n]

/-- Membership in `ProperCone.copositiveCone n` means copositivity of `X.toMatrix`. -/
@[simp, grind =] lemma mem_copositiveCone_iff {X : Matrix.SymmFrobenius n} :
    X ∈ copositiveCone n ↔ X.toMatrix.IsCopositive := .rfl

/-- Membership in `ProperCone.copositiveCone n` is equivalent to `X.toMatrix.IsSymmCopositive`. -/
theorem mem_copositiveCone_iff_isSymmCopositive {X : Matrix.SymmFrobenius n} :
    X ∈ copositiveCone n ↔ X.toMatrix.IsSymmCopositive :=
  ⟨fun h ↦ ⟨X.isSymm_toMatrix, h⟩, And.right⟩

/-- Every symmetric matrix with entrywise nonnegative entries lies in
`ProperCone.copositiveCone n`. -/
theorem mem_copositiveCone_of_nonneg_entries {X : Matrix.SymmFrobenius n}
    (hX : ∀ i j, 0 ≤ X.toMatrix i j) : X ∈ copositiveCone n :=
  PaperLib.Matrix.isCopositive_of_nonneg_entries hX

end CopositiveConeProps

section CopositiveConeExplicit
variable (n : Type*) [Fintype n]

/-- The positive semidefinite cone is contained in the copositive cone. -/
theorem psdCone_le_copositiveCone : psdCone n ≤ copositiveCone n :=
  fun _ hX ↦ (mem_psdCone_iff.mp hX).isCopositive

/-- `ProperCone.copositiveCone n` is solid (has nonempty topological interior). -/
theorem isSolid_copositiveCone : (copositiveCone n).IsSolid :=
  (isSolid_psdCone n).mono (psdCone_le_copositiveCone n)

/-- `ProperCone.copositiveCone n` is salient (pointed). -/
theorem isSalient_copositiveCone : (copositiveCone n).IsSalient := by
  classical
  intro X hX hnegX
  have hdiag : ∀ i : n, X.toMatrix i i = 0 := fun i ↦ by
    let e : n → ℝ := Pi.single i 1
    have he : ∀ k, 0 ≤ e k := fun k ↦ by
      rcases eq_or_ne k i with rfl | hne
      · simp [e]
      · simp [e, hne]
    have h1 : 0 ≤ dotProduct e (X.toMatrix.mulVec e) := hX.dotProduct_mulVec_nonneg he
    have h2 : 0 ≤ dotProduct e ((-X).toMatrix.mulVec e) := hnegX.dotProduct_mulVec_nonneg he
    have hval : dotProduct e (X.toMatrix.mulVec e) = X.toMatrix i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hval_neg : dotProduct e ((-X).toMatrix.mulVec e) = -X.toMatrix i i := by
      rw [map_neg, Matrix.neg_mulVec, dotProduct_neg, hval]
    linarith
  ext i j
  rw [map_zero, Matrix.zero_apply]
  rcases eq_or_ne i j with rfl | hij
  · exact hdiag i
  · let e : n → ℝ := Pi.single i 1 + Pi.single j 1
    have he : ∀ k, 0 ≤ e k := fun k ↦ by
      simp only [e, Pi.add_apply]
      refine add_nonneg ?_ ?_
      · rcases eq_or_ne k i with rfl | hne
        · simp
        · simp [hne]
      · rcases eq_or_ne k j with rfl | hne
        · simp
        · simp [hne]
    have h1 : 0 ≤ dotProduct e (X.toMatrix.mulVec e) := hX.dotProduct_mulVec_nonneg he
    have h2 : 0 ≤ dotProduct e ((-X).toMatrix.mulVec e) := hnegX.dotProduct_mulVec_nonneg he
    have hval : dotProduct e (X.toMatrix.mulVec e) = 2 * X.toMatrix i j := by
      have hmul : ∀ k, (X.toMatrix.mulVec e) k = X.toMatrix k i + X.toMatrix k j := fun k ↦ by
        simp only [e, Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      simp only [dotProduct, hmul, e, Pi.add_apply]
      rw [Finset.sum_congr rfl fun k _ ↦ add_mul _ _ _, Finset.sum_add_distrib]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hdiag i, hdiag j, zero_add, add_zero,
        X.toMatrix_apply_comm j i, two_mul]
    have hval_neg : dotProduct e ((-X).toMatrix.mulVec e) = -(2 * X.toMatrix i j) := by
      rw [map_neg, Matrix.neg_mulVec, dotProduct_neg, hval]
    linarith

/-- `ProperCone.copositiveCone n` is regular (both salient and solid). -/
theorem isRegular_copositiveCone : (copositiveCone n).IsRegular :=
  ⟨isSalient_copositiveCone n, isSolid_copositiveCone n⟩

end CopositiveConeExplicit

end CopositiveCone

/-! ### Completely positive proper cone and closedness -/

section CompletelyPositiveAux
variable {n : Type*}

private lemma zero_mem_cpCarrier :
    (0 : Matrix.SymmFrobenius n) ∈ {X | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)} :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

private lemma add_mem_cpCarrier {X Y : Matrix.SymmFrobenius n}
    (hX : ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j))
    (hY : ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ Y = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)) :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ X + Y = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j) := by
  obtain ⟨k₁, v₁, hv₁, rfl⟩ := hX; obtain ⟨k₂, v₂, hv₂, rfl⟩ := hY
  refine ⟨k₁ + k₂, Fin.append v₁ v₂, fun j i ↦ Fin.addCases
    (fun a ↦ by simpa only [Fin.append_left] using hv₁ a i)
    (fun b ↦ by simpa only [Fin.append_right] using hv₂ b i) j, ?_⟩
  rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by rw [Fin.append_left]
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [Fin.append_right]

private lemma smul_mem_cpCarrier {c : ℝ} (hc : 0 ≤ c) {X : Matrix.SymmFrobenius n}
    (hX : ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)) :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ c • X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j) := by
  obtain ⟨k, v, hv, rfl⟩ := hX
  refine ⟨k, fun j ↦ Real.sqrt c • v j, fun j i ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.sqrt_nonneg c) (hv j i)
  · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt hc]

end CompletelyPositiveAux

section CompletelyPositiveTopAux
variable {n : Type*} [Fintype n]

private lemma trace_toMatrix_outerSelf (v : EuclideanSpace ℝ n) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs,
    sq]

private lemma continuous_outerSelf :
    Continuous (Matrix.SymmFrobenius.outerSelf (n := n)) := by
  rw [continuous_iff_continuousAt]; intro v; rw [Metric.continuousAt_iff]; intro ε hε
  have hlip : ∀ w : EuclideanSpace ℝ n,
      ‖Matrix.SymmFrobenius.outerSelf w - Matrix.SymmFrobenius.outerSelf v‖ ≤
        (‖w‖ + ‖v‖) * ‖w - v‖ := fun w ↦ by
    have hexact : ‖Matrix.SymmFrobenius.outerSelf w - Matrix.SymmFrobenius.outerSelf v‖ ^ 2 =
        ‖w‖ ^ 4 + ‖v‖ ^ 4 - 2 * (inner ℝ w v) ^ 2 := by
      rw [norm_sub_sq_real, Matrix.SymmFrobenius.norm_outerSelf,
        Matrix.SymmFrobenius.norm_outerSelf, Matrix.SymmFrobenius.inner_outerSelf_left]
      have hdot : w.ofLp ⬝ᵥ (Matrix.SymmFrobenius.outerSelf v).toMatrix.mulVec w.ofLp =
          (inner ℝ w v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        calc ∑ i : n, w.ofLp i * ∑ j : n, v.ofLp i * v.ofLp j * w.ofLp j
          _ = ∑ i : n, (w.ofLp i * v.ofLp i) * ∑ j : n, w.ofLp j * v.ofLp j :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ i : n, w.ofLp i * v.ofLp i) * (∑ j : n, w.ofLp j * v.ofLp j) :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ i : n, v.ofLp i * w.ofLp i) ^ 2 := by
              rw [sq]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hdot]; ring
    have hsq : ‖Matrix.SymmFrobenius.outerSelf w - Matrix.SymmFrobenius.outerSelf v‖ ^ 2 ≤
        ((‖w‖ + ‖v‖) * ‖w - v‖) ^ 2 := by
      rw [hexact]
      have hle1 : inner ℝ w v ≤ ‖w‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm w v)
      have hfac : ((‖w‖ + ‖v‖) * ‖w - v‖) ^ 2 - (‖w‖ ^ 4 + ‖v‖ ^ 4 - 2 * (inner ℝ w v) ^ 2) =
          2 * (‖w‖ * ‖v‖ - inner ℝ w v) *
            ((‖w‖ - ‖v‖) ^ 2 + 3 * ‖w‖ * ‖v‖ - inner ℝ w v) := by
        rw [mul_pow, norm_sub_sq_real w v]; ring
      have hnn : 0 ≤ 2 * (‖w‖ * ‖v‖ - inner ℝ w v) *
          ((‖w‖ - ‖v‖) ^ 2 + 3 * ‖w‖ * ‖v‖ - inner ℝ w v) :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hle1))
          (by linarith [sq_nonneg (‖w‖ - ‖v‖), mul_nonneg (norm_nonneg w) (norm_nonneg v)])
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg (norm_nonneg w) (norm_nonneg v))
      (norm_nonneg _))).mp hsq
  have hden : 0 < 2 * ‖v‖ + 2 := by linarith [norm_nonneg v]
  refine ⟨min 1 (ε / (2 * ‖v‖ + 2)), lt_min zero_lt_one (div_pos hε hden), fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hw1 : ‖w - v‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : ‖w - v‖ < ε / (2 * ‖v‖ + 2) := lt_of_lt_of_le hw (min_le_right _ _)
  have hnormw : ‖w‖ ≤ ‖v‖ + 1 := by
    calc ‖w‖ = ‖(w - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by linarith
  calc ‖Matrix.SymmFrobenius.outerSelf w - Matrix.SymmFrobenius.outerSelf v‖
    _ ≤ (‖w‖ + ‖v‖) * ‖w - v‖ := hlip w
    _ ≤ (2 * ‖v‖ + 2) * ‖w - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (2 * ‖v‖ + 2) * (ε / (2 * ‖v‖ + 2)) := mul_lt_mul_of_pos_left hw2 hden
    _ = ε := mul_div_cancel₀ ε hden.ne'

private lemma cpCarrier_eq_cone_convexHull
    (hK : (convexHull ℝ (Matrix.SymmFrobenius.outerSelf ''
      {v : EuclideanSpace ℝ n | (∀ i, 0 ≤ v.ofLp i) ∧ ‖v‖ = 1})).Nonempty) :
    {X : Matrix.SymmFrobenius n | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
        (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)} =
      {X | ∃ (c : ℝ) (Y : Matrix.SymmFrobenius n), 0 ≤ c ∧
        Y ∈ convexHull ℝ (Matrix.SymmFrobenius.outerSelf ''
          {v : EuclideanSpace ℝ n | (∀ i, 0 ≤ v.ofLp i) ∧ ‖v‖ = 1}) ∧ X = c • Y} := by
  classical
  let U : Set (EuclideanSpace ℝ n) := {v | (∀ i, 0 ≤ v.ofLp i) ∧ ‖v‖ = 1}
  let S : Set (Matrix.SymmFrobenius n) := Matrix.SymmFrobenius.outerSelf '' U
  let K : Set (Matrix.SymmFrobenius n) := convexHull ℝ S
  ext X; constructor
  · rintro ⟨k, v, hv, rfl⟩
    set s : Finset (Fin k) := Finset.univ.filter (fun j ↦ v j ≠ 0)
    by_cases hs : s = ∅
    · obtain ⟨Y₀, hY₀⟩ := hK; refine ⟨0, Y₀, le_rfl, hY₀, ?_⟩
      rw [zero_smul]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : v j = 0 := by
        by_contra hne'; exact Finset.notMem_empty j (hs ▸ Finset.mem_filter.mpr ⟨by simp, hne'⟩)
      rw [hj0, Matrix.SymmFrobenius.outerSelf_zero]
    · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hs
      let c : ℝ := ∑ j ∈ s, ‖v j‖ ^ 2
      have hc_pos : 0 < c := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, hj₀, sq_pos_of_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hj₀).2)⟩
      let w : s → ℝ := fun j ↦ ‖v j.val‖ ^ 2 / c
      let z : s → Matrix.SymmFrobenius n :=
        fun j ↦ Matrix.SymmFrobenius.outerSelf (‖v j.val‖⁻¹ • v j.val)
      have hw0 : ∀ j : s, 0 ≤ w j := fun j ↦ div_nonneg (sq_nonneg _) hc_pos.le
      have hw1 : ∑ j : s, w j = 1 := by
        calc ∑ j : s, w j = ∑ j ∈ s.attach, ‖v j.val‖ ^ 2 / c := rfl
          _ = ∑ j ∈ s, ‖v j‖ ^ 2 / c := Finset.sum_attach s (fun j ↦ ‖v j‖ ^ 2 / c)
          _ = (∑ j ∈ s, ‖v j‖ ^ 2) / c := (Finset.sum_div s (fun j ↦ ‖v j‖ ^ 2) c).symm
          _ = 1 := div_self hc_pos.ne'
      have hz : ∀ j : s, z j ∈ S := fun j ↦ by
        have hnorm_pos : 0 < ‖v j.val‖ := norm_pos_iff.mpr (Finset.mem_filter.mp j.property).2
        refine ⟨‖v j.val‖⁻¹ • v j.val, ⟨fun i ↦ ?_, ?_⟩, rfl⟩
        · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hv j.val i)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
      refine ⟨c, ∑ j : s, w j • z j, hc_pos.le,
        mem_convexHull_of_exists_fintype w z hw0 hw1 hz rfl, ?_⟩
      have hsum_s : ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j) =
          ∑ j ∈ s, Matrix.SymmFrobenius.outerSelf (v j) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_).symm
        have hj0 : v j = 0 := by
          by_contra hne'; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩)
        rw [hj0, Matrix.SymmFrobenius.outerSelf_zero]
      rw [hsum_s]
      calc ∑ j ∈ s, Matrix.SymmFrobenius.outerSelf (v j)
        _ = ∑ j ∈ s, c • ((‖v j‖ ^ 2 / c) • Matrix.SymmFrobenius.outerSelf (‖v j‖⁻¹ • v j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hnorm_ne : ‖v j‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp hj).2
            rw [Matrix.SymmFrobenius.outerSelf_smul, smul_smul, smul_smul]
            have hcoeff : c * (‖v j‖ ^ 2 / c) * (‖v j‖⁻¹) ^ 2 = 1 := by
              field_simp [hc_pos.ne', hnorm_ne]
            rw [hcoeff, one_smul]
        _ = ∑ j ∈ s.attach, c • (w j • z j) :=
            (Finset.sum_attach s (fun j ↦ c • ((‖v j‖ ^ 2 / c) •
              Matrix.SymmFrobenius.outerSelf (‖v j‖⁻¹ • v j)))).symm
        _ = c • ∑ j : s, w j • z j :=
            (Finset.smul_sum (s := s.attach) (f := fun j ↦ w j • z j) (r := c)).symm
  · rintro ⟨c, Y, hc, hY, rfl⟩
    obtain ⟨ι, _, w, z, hw0, _, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hY
    have hchoose : ∀ a : ι, ∃ u : EuclideanSpace ℝ n,
        (∀ i, 0 ≤ u.ofLp i) ∧ z a = Matrix.SymmFrobenius.outerSelf u := fun a ↦ by
      obtain ⟨u, hu, hzu⟩ := hz a; exact ⟨u, hu.1, hzu.symm⟩
    choose u hu hzu using hchoose
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, fun j ↦ Real.sqrt (c * w (e j)) • u (e j), fun j i ↦ ?_, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.sqrt_nonneg _) (hu (e j) i)
    · rw [Finset.smul_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (mul_nonneg hc (hw0 (e j))),
        smul_smul, hzu (e j)]

end CompletelyPositiveTopAux

section CompletelyPositiveCone

/-- Topological closedness of the conic hull of nonnegative symmetric rank-one outer products
`outerSelf (v j)` in `Matrix.SymmFrobenius n`. -/
theorem isClosed_sum_outerSelf_nonneg (n : Type*) [Fintype n] :
    IsClosed {X : Matrix.SymmFrobenius n | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
      (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)} := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    let U : Set (EuclideanSpace ℝ n) := {v | (∀ i, 0 ≤ v.ofLp i) ∧ ‖v‖ = 1}
    let S : Set (Matrix.SymmFrobenius n) := Matrix.SymmFrobenius.outerSelf '' U
    let K : Set (Matrix.SymmFrobenius n) := convexHull ℝ S
    have hU_closed : IsClosed U := by
      have hnn : IsClosed {v : EuclideanSpace ℝ n | ∀ i, 0 ≤ v.ofLp i} := by
        rw [show {v : EuclideanSpace ℝ n | ∀ i, 0 ≤ v.ofLp i} =
          ⋂ i : n, {v : EuclideanSpace ℝ n | 0 ≤ v.ofLp i} by ext v; simp]
        exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
      simpa only [U, Set.ofPred_and] using
        hnn.inter (isClosed_eq continuous_norm continuous_const)
    have hK_compact : IsCompact K :=
      (((isCompact_sphere (0 : EuclideanSpace ℝ n) 1).of_isClosed_subset hU_closed fun v hv ↦ by
        rw [mem_sphere_zero_iff_norm]; exact hv.2).image continuous_outerSelf).convexHull
    have hK_nonempty : K.Nonempty := by
      let u₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
      have hu₀ : u₀ ∈ U := ⟨fun i ↦ by rcases eq_or_ne i i₀ with rfl | h <;> simp [u₀, *],
        by simp [u₀]⟩
      exact ⟨Matrix.SymmFrobenius.outerSelf u₀, subset_convexHull ℝ S ⟨u₀, hu₀, rfl⟩⟩
    have hK_trace : ∀ Y ∈ K, Y.toMatrix.trace = 1 := fun Y hY ↦
      convexHull_min (t := {Z : Matrix.SymmFrobenius n | Z.toMatrix.trace = 1})
        (by rintro _ ⟨u, hu, rfl⟩
            simp only [Set.mem_ofPred_eq, trace_toMatrix_outerSelf, hu.2, one_pow])
        (fun Z₁ hZ₁ Z₂ hZ₂ a b _ _ hab ↦ by
          simp only [Set.mem_ofPred_eq, map_add, map_smul, Matrix.trace_add, Matrix.trace_smul,
            smul_eq_mul] at hZ₁ hZ₂ ⊢
          rw [hZ₁, hZ₂, mul_one, mul_one, hab]) hY
    rw [cpCarrier_eq_cone_convexHull hK_nonempty, ← isSeqClosed_iff_isClosed]
    intro x X hx hlim; choose c Y hc hY hxY using hx
    have htr_cont : Continuous fun Z : Matrix.SymmFrobenius n ↦ Z.toMatrix.trace :=
      LinearMap.continuous_of_finiteDimensional
        ((Matrix.traceLinearMap n ℝ ℝ).comp Matrix.SymmFrobenius.toMatrix)
    have hc_eq : ∀ m, c m = (x m).toMatrix.trace := fun m ↦ by
      rw [hxY m, map_smul, Matrix.trace_smul, smul_eq_mul, hK_trace (Y m) (hY m), mul_one]
    have hc_lim : Filter.Tendsto c Filter.atTop (nhds X.toMatrix.trace) := by
      simpa only [Function.comp_def, ← hc_eq] using (htr_cont.tendsto X).comp hlim
    obtain ⟨Y₀, hY₀, φ, hφ_mono, hY_lim⟩ := hK_compact.tendsto_subseq hY
    have hprod_lim : Filter.Tendsto (fun m ↦ c (φ m) • Y (φ m)) Filter.atTop
        (nhds (X.toMatrix.trace • Y₀)) := (hc_lim.comp hφ_mono.tendsto_atTop).smul hY_lim
    have hx_sub : Filter.Tendsto (fun m ↦ c (φ m) • Y (φ m)) Filter.atTop (nhds X) := by
      simpa only [Function.comp_def, hxY] using hlim.comp hφ_mono.tendsto_atTop
    exact ⟨X.toMatrix.trace, Y₀, ge_of_tendsto' hc_lim hc, hY₀,
      tendsto_nhds_unique hx_sub hprod_lim⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hsub : {X : Matrix.SymmFrobenius n | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
        (∀ j i, 0 ≤ (v j).ofLp i) ∧ X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)} =
          Set.univ := by
      ext X; simp only [Set.mem_univ, iff_true]
      rw [Subsingleton.elim X 0]; exact zero_mem_cpCarrier
    rw [hsub]; exact isClosed_univ

/-- The completely positive proper cone
$\mathcal{CP}_n = \left\{\sum_{j=1}^k v_j v_j^\top : v_j \in \mathbb{R}_+^n\right\}$ in
`Matrix.SymmFrobenius n`. -/
noncomputable def completelyPositiveCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
    (∀ j i, 0 ≤ (v j).ofLp i) ∧
      X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)}
  add_mem' hX hY := by exact add_mem_cpCarrier hX hY
  zero_mem' := by exact zero_mem_cpCarrier
  smul_mem' c _ hX := by exact smul_mem_cpCarrier c.val_nonneg hX
  isClosed' := isClosed_sum_outerSelf_nonneg n

/-- Definitional carrier equality for `ProperCone.completelyPositiveCone n`. -/
lemma completelyPositiveCone_def (n : Type*) [Fintype n] :
    (completelyPositiveCone n : Set (Matrix.SymmFrobenius n)) =
      {X | ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
        (∀ j i, 0 ≤ (v j).ofLp i) ∧
          X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j)} := rfl

section CompletelyPositiveProps
variable {n : Type*} [Fintype n]

/-- Membership in `ProperCone.completelyPositiveCone n` means `X` is a finite sum of rank-one outer
products `outerSelf (v j)` of coordinatewise nonnegative vectors `v j : EuclideanSpace ℝ n`. -/
@[simp, grind =] lemma mem_completelyPositiveCone_iff_exists_sum_outerSelf
    {X : Matrix.SymmFrobenius n} :
    X ∈ completelyPositiveCone n ↔
      ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ n),
        (∀ j i, 0 ≤ (v j).ofLp i) ∧
          X = ∑ j : Fin k, Matrix.SymmFrobenius.outerSelf (v j) := .rfl

/-- Every rank-one symmetric outer product `outerSelf v` of a coordinatewise nonnegative vector `v`
belongs to `ProperCone.completelyPositiveCone n`. -/
theorem outerSelf_mem_completelyPositiveCone {v : EuclideanSpace ℝ n}
    (hv : ∀ i, 0 ≤ v.ofLp i) :
    Matrix.SymmFrobenius.outerSelf v ∈ completelyPositiveCone n :=
  ⟨1, fun _ ↦ v, fun _ i ↦ hv i, by simp⟩

/-- Every matrix in `ProperCone.completelyPositiveCone n` has nonnegative entries. -/
theorem entrywise_nonneg_of_mem_completelyPositiveCone {X : Matrix.SymmFrobenius n}
    (hX : X ∈ completelyPositiveCone n) (i j : n) :
    0 ≤ X.toMatrix i j := by
  obtain ⟨k, v, hv, rfl⟩ := mem_completelyPositiveCone_iff_exists_sum_outerSelf.mp hX
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  exact mul_nonneg (hv r i) (hv r j)

end CompletelyPositiveProps

section CompletelyPositiveDuality
variable (n : Type*) [Fintype n]

/-- Every completely positive matrix is positive semidefinite:
`ProperCone.completelyPositiveCone n ≤ ProperCone.psdCone n`. -/
theorem completelyPositiveCone_le_psdCone :
    completelyPositiveCone n ≤ psdCone n := by
  rintro X ⟨k, v, _, rfl⟩
  exact sum_mem fun j _ ↦ outerSelf_mem_psdCone (v j)

/-- **Copositive–completely positive duality**: the inner dual of
`ProperCone.completelyPositiveCone n` in `Matrix.SymmFrobenius n` is
`ProperCone.copositiveCone n`. -/
@[simp] theorem innerDual_completelyPositiveCone :
    ProperCone.innerDual (completelyPositiveCone n : Set (Matrix.SymmFrobenius n)) =
      copositiveCone n := by
  ext A
  rw [mem_innerDual, mem_copositiveCone_iff]
  refine ⟨fun h v hv ↦ ?_, fun hA X hX ↦ ?_⟩
  · let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hu : u ∈ {w : EuclideanSpace ℝ n | ∀ i, 0 ≤ w.ofLp i} := hv
    have h0 : 0 ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf u) A :=
      h (outerSelf_mem_completelyPositiveCone hu)
    rwa [Matrix.SymmFrobenius.inner_outerSelf_left, WithLp.ofLp_toLp] at h0
  · obtain ⟨k, v, hv, rfl⟩ := hX
    rw [sum_inner]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [Matrix.SymmFrobenius.inner_outerSelf_left]
    exact hA.dotProduct_mulVec_nonneg (hv j)

/-- **Completely positive–copositive duality**: the inner dual of `ProperCone.copositiveCone n` in
`Matrix.SymmFrobenius n` is `ProperCone.completelyPositiveCone n`. -/
@[simp] theorem innerDual_copositiveCone :
    ProperCone.innerDual (copositiveCone n : Set (Matrix.SymmFrobenius n)) =
      completelyPositiveCone n := by
  rw [← innerDual_completelyPositiveCone n, innerDual_innerDual]

/-- `ProperCone.completelyPositiveCone n` is salient (pointed). -/
theorem isSalient_completelyPositiveCone : (completelyPositiveCone n).IsSalient := by
  rw [← innerDual_copositiveCone n, isSalient_innerDual_iff_isSolid]
  exact isSolid_copositiveCone n

/-- `ProperCone.completelyPositiveCone n` is solid (has nonempty topological interior). -/
theorem isSolid_completelyPositiveCone : (completelyPositiveCone n).IsSolid := by
  rw [← innerDual_copositiveCone n, isSolid_innerDual_iff_isSalient]
  exact isSalient_copositiveCone n

/-- `ProperCone.completelyPositiveCone n` is regular (both salient and solid). -/
theorem isRegular_completelyPositiveCone : (completelyPositiveCone n).IsRegular :=
  ⟨isSalient_completelyPositiveCone n, isSolid_completelyPositiveCone n⟩

end CompletelyPositiveDuality

end CompletelyPositiveCone

end ProperCone

/-! ### Concrete `Fin 2` separation witnesses -/

namespace Matrix

/-- Concrete `2 × 2` witness: the off-diagonal matrix with `0` on the diagonal and `1` off the
diagonal is symmetric copositive (`IsSymmCopositive`) but not positive semidefinite. -/
theorem exists_isSymmCopositive_not_posSemidef_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymmCopositive ∧ ¬ A.PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨A, isSymmCopositive_of_entrywise_nonneg hsym hnn, fun hpsd ↦ ?_⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have h0 := hpsd.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (A *ᵥ v) = -2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, v, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  linarith

end Matrix

namespace ProperCone

/-- Concrete `2 × 2` witness: `outerSelf ![1, -1]` is positive semidefinite (in `psdCone (Fin 2)`)
but does not lie in `ProperCone.completelyPositiveCone (Fin 2)`. -/
theorem exists_posSemidef_not_mem_completelyPositiveCone_fin_two :
    ∃ X : Matrix.SymmFrobenius (Fin 2),
      X ∈ psdCone (Fin 2) ∧ X ∉ completelyPositiveCone (Fin 2) := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf v
  refine ⟨X, outerSelf_mem_psdCone v, fun hcp ↦ ?_⟩
  have h01_neg : X.toMatrix 0 1 = -1 := by
    simp only [X, v, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  linarith [entrywise_nonneg_of_mem_completelyPositiveCone hcp 0 1]

end ProperCone
