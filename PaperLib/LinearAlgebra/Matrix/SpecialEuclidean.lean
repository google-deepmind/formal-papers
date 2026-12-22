module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# The Special Euclidean Matrix Group and Homogeneous Twist Algebra

Homogeneous block-matrix realization of the special Euclidean group $\mathrm{SE}(n, R)$ and its
infinitesimal twist matrices $\mathfrak{se}(n, R)$ over an arbitrary commutative ring $R$ and
finite index type $n$, together with the canonical semidirect product isomorphism
$R^n \rtimes \mathrm{SO}(n, R) \simeq \mathrm{SE}(n, R)$, group conjugation and adjoint formulas,
three-dimensional hat-map ($\mathrm{SO}(3, R)$) specializations, and two-dimensional planar
rotation ($\mathrm{SO}(2, R)$ and $\mathrm{SO}(2, \mathbb{R})$) specializations.

## Main declarations

- **Homogeneous group and twist matrices**: `Matrix.seMatrix`, `Matrix.seTranslation`,
  `Matrix.seLieMatrix`, `Matrix.seMatrix_one`, `Matrix.seMatrix_mul`, `Matrix.det_seMatrix`,
  `Matrix.seMatrix_injective`, `Matrix.seLieMatrix_injective`,
  `Matrix.seMatrix_mul_transpose_of_mem_orthogonalGroup`,
  `Matrix.transpose_mul_seMatrix_of_mem_orthogonalGroup`,
  `Matrix.seMatrix_mul_transpose_of_mem_specialOrthogonalGroup`,
  `Matrix.transpose_mul_seMatrix_of_mem_specialOrthogonalGroup`.
- **Special Euclidean group and semidirect product**: `Matrix.specialEuclideanGroup`,
  `Matrix.mem_specialEuclideanGroup_iff`, `Matrix.instGroupSpecialEuclideanGroup`,
  `Matrix.specialOrthogonalMulAut`, `Matrix.specialEuclideanEquivSemidirectProduct`.
- **Conjugation, adjoint action, and Lie commutator**:
  `Matrix.seMatrix_mul_seMatrix_mul_transpose`, `Matrix.seMatrix_mul_seLieMatrix_mul_transpose`,
  `Matrix.seLieMatrix_commutator`.
- **Dimension-3 cross-product specialization**:
  `Matrix.seMatrix_conj_seLieMatrix_crossProductMatrix`,
  `Matrix.seLieMatrix_crossProductMatrix_commutator`.
- **Dimension-2 planar rotation specialization**: `Matrix.so2GenMatrix`,
  `Matrix.mul_comm_of_mem_specialOrthogonalGroup_fin_two`,
  `Matrix.conj_eq_self_of_mem_specialOrthogonalGroup_fin_two`,
  `Matrix.seMatrix_conj_seLieMatrix_so2GenMatrix`, `Matrix.so2RotMatrix`,
  `Matrix.so2RotMatrix_mem_specialOrthogonalGroup`, `Matrix.so2RotMatrix_add`,
  `Matrix.so2RotMatrix_comm`.
- **Witnesses**: `Matrix.exists_ne_one_specialEuclideanGroup_fin_two`,
  `Matrix.exists_ne_one_specialEuclideanGroup_fin_three`,
  `Matrix.exists_mul_comm_ne_specialEuclideanGroup_fin_two`,
  `Matrix.exists_not_mem_specialEuclideanGroup_fin_two`.

## References

* Vakhtang Putkaradze, *Latent Lie-Poisson Neural Networks (LLPNNs): Discovering the motion of
  Lie-Poisson systems through observable data and latent dynamics*, arXiv:2607.28939 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix

/-! ### Homogeneous transformation and twist matrices -/

section HomogeneousBlocks

variable {n R : Type*}

section BasicDefs

variable [Zero R] [One R]

/-- Homogeneous $(n + 1) \times (n + 1)$ affine transformation matrix
$\begin{pmatrix} A & x \\ 0 & 1 \end{pmatrix}$ indexed by `n ⊕ Unit`. -/
def seMatrix (A : Matrix n n R) (x : n → R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit x) 0 1

theorem seMatrix_def (A : Matrix n n R) (x : n → R) :
    seMatrix A x = Matrix.fromBlocks A (Matrix.replicateCol Unit x) 0 1 := by rfl

@[simp, grind =] theorem seMatrix_inl_inl (A : Matrix n n R) (x : n → R) (i j : n) :
    seMatrix A x (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp, grind =] theorem seMatrix_inl_inr (A : Matrix n n R) (x : n → R) (i : n) (u : Unit) :
    seMatrix A x (Sum.inl i) (Sum.inr u) = x i := by rfl

@[simp, grind =] theorem seMatrix_inr_inl (A : Matrix n n R) (x : n → R) (u : Unit) (j : n) :
    seMatrix A x (Sum.inr u) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem seMatrix_inr_inr (A : Matrix n n R) (x : n → R) (u v : Unit) :
    seMatrix A x (Sum.inr u) (Sum.inr v) = 1 := by rfl

@[simp] theorem toBlocks₁₁_seMatrix (A : Matrix n n R) (x : n → R) :
    (seMatrix A x).toBlocks₁₁ = A := by rfl

@[simp] theorem toBlocks₁₂_seMatrix (A : Matrix n n R) (x : n → R) :
    (seMatrix A x).toBlocks₁₂ = Matrix.replicateCol Unit x := by rfl

@[simp] theorem toBlocks₂₁_seMatrix (A : Matrix n n R) (x : n → R) :
    (seMatrix A x).toBlocks₂₁ = 0 := by rfl

@[simp] theorem toBlocks₂₂_seMatrix (A : Matrix n n R) (x : n → R) :
    (seMatrix A x).toBlocks₂₂ = 1 := by rfl

end BasicDefs

/-- Translation column extracted from a homogeneous matrix indexed by `n ⊕ Unit`. -/
def seTranslation (M : Matrix (n ⊕ Unit) (n ⊕ Unit) R) : n → R :=
  fun i ↦ M (Sum.inl i) (Sum.inr ())

theorem seTranslation_def (M : Matrix (n ⊕ Unit) (n ⊕ Unit) R) :
    seTranslation M = fun i ↦ M (Sum.inl i) (Sum.inr ()) := by rfl

@[simp, grind =] theorem seTranslation_apply (M : Matrix (n ⊕ Unit) (n ⊕ Unit) R) (i : n) :
    seTranslation M i = M (Sum.inl i) (Sum.inr ()) := by rfl

section SeTranslationBasic

variable [Zero R] [One R]

@[simp] theorem seTranslation_seMatrix (A : Matrix n n R) (x : n → R) :
    seTranslation (seMatrix A x) = x := by
  ext i
  simp

/-- Injectivity of `Matrix.seMatrix` in both the linear block and translation vector. -/
theorem seMatrix_injective :
    Function.Injective2 (seMatrix : Matrix n n R → (n → R) → Matrix (n ⊕ Unit) (n ⊕ Unit) R) := by
  intro A₁ A₂ x₁ x₂ h
  have hA : A₁ = A₂ := by simpa using congrArg toBlocks₁₁ h
  have hx : x₁ = x₂ := by simpa using congrArg seTranslation h
  exact ⟨hA, hx⟩

@[simp] theorem seMatrix_eq_iff {A₁ A₂ : Matrix n n R} {x₁ x₂ : n → R} :
    seMatrix A₁ x₁ = seMatrix A₂ x₂ ↔ A₁ = A₂ ∧ x₁ = x₂ :=
  ⟨fun h ↦ seMatrix_injective h, fun ⟨hA, hx⟩ ↦ hA ▸ hx ▸ rfl⟩

end SeTranslationBasic

section LieDefs

variable [Zero R]

/-- Homogeneous $(n + 1) \times (n + 1)$ infinitesimal twist matrix
$\begin{pmatrix} \Omega & v \\ 0 & 0 \end{pmatrix}$ indexed by `n ⊕ Unit`. -/
def seLieMatrix (Ω : Matrix n n R) (v : n → R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  Matrix.fromBlocks Ω (Matrix.replicateCol Unit v) 0 0

theorem seLieMatrix_def (Ω : Matrix n n R) (v : n → R) :
    seLieMatrix Ω v = Matrix.fromBlocks Ω (Matrix.replicateCol Unit v) 0 0 := by rfl

@[simp, grind =] theorem seLieMatrix_inl_inl (Ω : Matrix n n R) (v : n → R) (i j : n) :
    seLieMatrix Ω v (Sum.inl i) (Sum.inl j) = Ω i j := by rfl

@[simp, grind =] theorem seLieMatrix_inl_inr (Ω : Matrix n n R) (v : n → R) (i : n) (u : Unit) :
    seLieMatrix Ω v (Sum.inl i) (Sum.inr u) = v i := by rfl

@[simp, grind =] theorem seLieMatrix_inr_inl (Ω : Matrix n n R) (v : n → R) (u : Unit) (j : n) :
    seLieMatrix Ω v (Sum.inr u) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem seLieMatrix_inr_inr (Ω : Matrix n n R) (v : n → R) (u w : Unit) :
    seLieMatrix Ω v (Sum.inr u) (Sum.inr w) = 0 := by rfl

@[simp] theorem toBlocks₁₁_seLieMatrix (Ω : Matrix n n R) (v : n → R) :
    (seLieMatrix Ω v).toBlocks₁₁ = Ω := by rfl

@[simp] theorem toBlocks₁₂_seLieMatrix (Ω : Matrix n n R) (v : n → R) :
    (seLieMatrix Ω v).toBlocks₁₂ = Matrix.replicateCol Unit v := by rfl

@[simp] theorem toBlocks₂₁_seLieMatrix (Ω : Matrix n n R) (v : n → R) :
    (seLieMatrix Ω v).toBlocks₂₁ = 0 := by rfl

@[simp] theorem toBlocks₂₂_seLieMatrix (Ω : Matrix n n R) (v : n → R) :
    (seLieMatrix Ω v).toBlocks₂₂ = 0 := by rfl

/-- Injectivity of `Matrix.seLieMatrix` in both the angular block and linear velocity vector. -/
theorem seLieMatrix_injective :
    Function.Injective2
      (seLieMatrix : Matrix n n R → (n → R) → Matrix (n ⊕ Unit) (n ⊕ Unit) R) := by
  intro Ω₁ Ω₂ v₁ v₂ h
  have hΩ : Ω₁ = Ω₂ := by simpa using congrArg toBlocks₁₁ h
  refine ⟨hΩ, funext fun i ↦ ?_⟩
  simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inr ())

@[simp] theorem seLieMatrix_eq_iff {Ω₁ Ω₂ : Matrix n n R} {v₁ v₂ : n → R} :
    seLieMatrix Ω₁ v₁ = seLieMatrix Ω₂ v₂ ↔ Ω₁ = Ω₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ seLieMatrix_injective h, fun ⟨hΩ, hv⟩ ↦ hΩ ▸ hv ▸ rfl⟩

@[simp] theorem seLieMatrix_zero : seLieMatrix (0 : Matrix n n R) 0 = 0 := by
  rw [seLieMatrix_def, replicateCol_zero, fromBlocks_zero]

end LieDefs

section SemiringAlgebra

/-- Additivity of `Matrix.seLieMatrix` over any additive monoid. -/
theorem seLieMatrix_add {S : Type*} [AddZeroClass S] (Ω₁ Ω₂ : Matrix n n S) (v₁ v₂ : n → S) :
    seLieMatrix (Ω₁ + Ω₂) (v₁ + v₂) = seLieMatrix Ω₁ v₁ + seLieMatrix Ω₂ v₂ := by
  ext (i | u) (j | w) <;> simp

/-- Negation of `Matrix.seLieMatrix` over any additive group. -/
theorem seLieMatrix_neg {S : Type*} [AddGroup S] (Ω : Matrix n n S) (v : n → S) :
    seLieMatrix (-Ω) (-v) = -seLieMatrix Ω v := by
  ext (i | u) (j | w) <;> simp

/-- Subtraction of `Matrix.seLieMatrix` over any additive group. -/
theorem seLieMatrix_sub {S : Type*} [AddGroup S] (Ω₁ Ω₂ : Matrix n n S) (v₁ v₂ : n → S) :
    seLieMatrix (Ω₁ - Ω₂) (v₁ - v₂) = seLieMatrix Ω₁ v₁ - seLieMatrix Ω₂ v₂ := by
  ext (i | u) (j | w) <;> simp

/-- Scalar multiplication of `Matrix.seLieMatrix`. -/
theorem seLieMatrix_smul {S M : Type*} [Zero M] [SMulZeroClass S M]
    (c : S) (Ω : Matrix n n M) (v : n → M) :
    seLieMatrix (c • Ω) (c • v) = c • seLieMatrix Ω v := by
  ext (i | u) (j | w) <;> simp

/-- Identity homogeneous matrix: `seMatrix 1 0 = 1`. -/
@[simp] theorem seMatrix_one [DecidableEq n] [Zero R] [One R] :
    seMatrix (1 : Matrix n n R) 0 = 1 := by
  rw [seMatrix_def, replicateCol_zero, fromBlocks_one]

/-- Semidirect block multiplication law for homogeneous matrices:
`seMatrix A x * seMatrix B y = seMatrix (A * B) (A *ᵥ y + x)`. -/
@[simp] theorem seMatrix_mul [Fintype n] [Semiring R] (A B : Matrix n n R) (x y : n → R) :
    seMatrix A x * seMatrix B y = seMatrix (A * B) (A *ᵥ y + x) := by
  rw [seMatrix_def, seMatrix_def, seMatrix_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.zero_mul, ← replicateCol_mulVec,
    zero_mulVec, replicateCol_zero, zero_add, replicateCol_add]

/-- Action of `seMatrix A x` on a homogeneous point `Sum.elim p (fun _ ↦ 1)` produces the
affine image `Sum.elim (A *ᵥ p + x) (fun _ ↦ 1)`. -/
theorem seMatrix_mulVec_inl_one [Fintype n] [Semiring R] (A : Matrix n n R) (x p : n → R) :
    seMatrix A x *ᵥ Sum.elim p (fun _ : Unit ↦ (1 : R)) =
      Sum.elim (A *ᵥ p + x) (fun _ : Unit ↦ (1 : R)) := by
  rw [seMatrix_def, fromBlocks_mulVec]
  congr 1
  · ext i; simp [mulVec, dotProduct]
  · ext u; simp

/-- Determinant of a homogeneous matrix equals the determinant of its linear block. -/
@[simp] theorem det_seMatrix [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (x : n → R) :
    (seMatrix A x).det = A.det := by
  rw [seMatrix_def, det_fromBlocks_zero₂₁, det_one, mul_one]

end SemiringAlgebra

end HomogeneousBlocks

/-! ### Orthogonal inverses and the special Euclidean matrix group -/

section SpecialEuclideanGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

private lemma mul_transpose_eq_one_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) : A * Aᵀ = 1 :=
  (mem_orthogonalGroup_iff (A := A)).mp hA

private lemma transpose_mul_eq_one_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) : Aᵀ * A = 1 :=
  (mem_orthogonalGroup_iff' (A := A)).mp hA

/-- Right inverse identity for `seMatrix A x` when `A ∈ Matrix.orthogonalGroup n R`. -/
theorem seMatrix_mul_transpose_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) (x : n → R) :
    seMatrix A x * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) = 1 := by
  have hAAt := mul_transpose_eq_one_of_mem_orthogonalGroup hA
  rw [seMatrix_mul, hAAt, mulVec_neg, mulVec_mulVec, hAAt, one_mulVec, neg_add_cancel,
    seMatrix_one]

/-- Left inverse identity for `seMatrix A x` when `A ∈ Matrix.orthogonalGroup n R`. -/
theorem transpose_mul_seMatrix_of_mem_orthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.orthogonalGroup n R) (x : n → R) :
    seMatrix Aᵀ (-(Aᵀ *ᵥ x)) * seMatrix A x = 1 := by
  have hAtA := transpose_mul_eq_one_of_mem_orthogonalGroup hA
  rw [seMatrix_mul, hAtA, add_neg_cancel, seMatrix_one]

/-- Right inverse identity for `seMatrix A x` when `A ∈ Matrix.specialOrthogonalGroup n R`. -/
theorem seMatrix_mul_transpose_of_mem_specialOrthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.specialOrthogonalGroup n R) (x : n → R) :
    seMatrix A x * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) = 1 :=
  seMatrix_mul_transpose_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hA).1 x

/-- Left inverse identity for `seMatrix A x` when `A ∈ Matrix.specialOrthogonalGroup n R`. -/
theorem transpose_mul_seMatrix_of_mem_specialOrthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.specialOrthogonalGroup n R) (x : n → R) :
    seMatrix Aᵀ (-(Aᵀ *ᵥ x)) * seMatrix A x = 1 :=
  transpose_mul_seMatrix_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hA).1 x

private lemma transpose_mem_specialOrthogonalGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.specialOrthogonalGroup n R) :
    Aᵀ ∈ Matrix.specialOrthogonalGroup n R := by
  rcases mem_specialOrthogonalGroup_iff.mp hA with ⟨horth, hdet⟩
  refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, by rw [det_transpose, hdet]⟩
  rw [mem_orthogonalGroup_iff (A := Aᵀ), transpose_transpose]
  exact transpose_mul_eq_one_of_mem_orthogonalGroup horth

variable (n R) in
/-- The special Euclidean group $\mathrm{SE}(n, R)$, realized as the submonoid of homogeneous
$(n + 1) \times (n + 1)$ matrices of the form `seMatrix A x` with
`A ∈ Matrix.specialOrthogonalGroup n R` and `x : n → R`, equipped with its canonical `Group`
structure (parallel to `Matrix.specialOrthogonalGroup`). -/
def specialEuclideanGroup : Submonoid (Matrix (n ⊕ Unit) (n ⊕ Unit) R) where
  carrier := { M | ∃ A ∈ Matrix.specialOrthogonalGroup n R, ∃ x : n → R, M = seMatrix A x }
  one_mem' := ⟨1, Submonoid.one_mem _, 0, seMatrix_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨A, hA, x, rfl⟩ ⟨B, hB, y, rfl⟩
    exact ⟨A * B, Submonoid.mul_mem _ hA hB, A *ᵥ y + x, seMatrix_mul A B x y⟩

@[simp, grind =] theorem mem_specialEuclideanGroup_iff {M : Matrix (n ⊕ Unit) (n ⊕ Unit) R} :
    M ∈ specialEuclideanGroup n R ↔
      ∃ A ∈ Matrix.specialOrthogonalGroup n R, ∃ x : n → R, M = seMatrix A x := by rfl

/-- `seMatrix A x` belongs to `specialEuclideanGroup n R` whenever
`A ∈ specialOrthogonalGroup n R`. -/
theorem seMatrix_mem_specialEuclideanGroup {A : Matrix n n R}
    (hA : A ∈ Matrix.specialOrthogonalGroup n R) (x : n → R) :
    seMatrix A x ∈ specialEuclideanGroup n R :=
  ⟨A, hA, x, rfl⟩

/-- The top-left `n × n` block of any element of `specialEuclideanGroup n R` lies in
`specialOrthogonalGroup n R`. -/
theorem toBlocks₁₁_mem_specialOrthogonalGroup {M : Matrix (n ⊕ Unit) (n ⊕ Unit) R}
    (hM : M ∈ specialEuclideanGroup n R) :
    M.toBlocks₁₁ ∈ Matrix.specialOrthogonalGroup n R := by
  rcases mem_specialEuclideanGroup_iff.mp hM with ⟨A, hA, x, rfl⟩
  simpa using hA

/-- Canonical decomposition `M = seMatrix M.toBlocks₁₁ (seTranslation M)` for every
`M ∈ specialEuclideanGroup n R`. -/
theorem eq_seMatrix_of_mem_specialEuclideanGroup {M : Matrix (n ⊕ Unit) (n ⊕ Unit) R}
    (hM : M ∈ specialEuclideanGroup n R) :
    M = seMatrix M.toBlocks₁₁ (seTranslation M) := by
  rcases mem_specialEuclideanGroup_iff.mp hM with ⟨A, _, x, rfl⟩
  simp

/-- Every matrix in `specialEuclideanGroup n R` has determinant `1`. -/
theorem det_eq_one_of_mem_specialEuclideanGroup {M : Matrix (n ⊕ Unit) (n ⊕ Unit) R}
    (hM : M ∈ specialEuclideanGroup n R) : M.det = 1 := by
  rcases mem_specialEuclideanGroup_iff.mp hM with ⟨A, hA, x, rfl⟩
  rw [det_seMatrix, (mem_specialOrthogonalGroup_iff.mp hA).2]

/-- Explicit block-inverse operation on `Matrix.specialEuclideanGroup n R`. -/
instance instInvSpecialEuclideanGroup : Inv (specialEuclideanGroup n R) where
  inv g :=
    ⟨seMatrix (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁ᵀ
        (-((g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁ᵀ *ᵥ
          seTranslation (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R))),
      by
        exact seMatrix_mem_specialEuclideanGroup (transpose_mem_specialOrthogonalGroup
          (toBlocks₁₁_mem_specialOrthogonalGroup g.property)) _⟩

@[simp] theorem inv_specialEuclideanGroup_coe (g : specialEuclideanGroup n R) :
    ((g⁻¹ : specialEuclideanGroup n R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R) =
      seMatrix (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁ᵀ
        (-((g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁ᵀ *ᵥ
          seTranslation (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R))) := by rfl

/-- Group structure on `Matrix.specialEuclideanGroup n R`. -/
instance instGroupSpecialEuclideanGroup : Group (specialEuclideanGroup n R) where
  inv_mul_cancel g := by
    apply Subtype.ext
    change ((g⁻¹ : specialEuclideanGroup n R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R) *
      (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R) = 1
    rw [inv_specialEuclideanGroup_coe]
    conv_lhs => enter [2]; rw [eq_seMatrix_of_mem_specialEuclideanGroup g.property]
    exact transpose_mul_seMatrix_of_mem_specialOrthogonalGroup
      (toBlocks₁₁_mem_specialOrthogonalGroup g.property) _

/-! ### Semidirect product isomorphism $R^n \rtimes \mathrm{SO}(n, R) \simeq \mathrm{SE}(n, R)$ -/

variable (n R) in
/-- Action of `Matrix.specialOrthogonalGroup n R` by multiplicative automorphisms on the
translation group `Multiplicative (n → R)` via matrix-vector multiplication `x ↦ A *ᵥ x`. -/
def specialOrthogonalMulAut :
    Matrix.specialOrthogonalGroup n R →* MulAut (Multiplicative (n → R)) where
  toFun A :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((A : Matrix n n R) *ᵥ Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((A : Matrix n n R)ᵀ *ᵥ Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        dsimp only
        have hAtA := transpose_mul_eq_one_of_mem_orthogonalGroup
          (mem_specialOrthogonalGroup_iff.mp A.property).1
        rw [toAdd_ofAdd, mulVec_mulVec, hAtA, one_mulVec, ofAdd_toAdd]
      right_inv := fun x ↦ by
        dsimp only
        have hAAt := mul_transpose_eq_one_of_mem_orthogonalGroup
          (mem_specialOrthogonalGroup_iff.mp A.property).1
        rw [toAdd_ofAdd, mulVec_mulVec, hAAt, one_mulVec, ofAdd_toAdd]
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, mulVec_add, ofAdd_add] }
  map_one' := by
    ext x
    simp
  map_mul' A B := by
    ext x
    simp [mulVec_mulVec]

@[simp] theorem specialOrthogonalMulAut_apply (A : Matrix.specialOrthogonalGroup n R)
    (x : Multiplicative (n → R)) :
    specialOrthogonalMulAut n R A x =
      Multiplicative.ofAdd ((A : Matrix n n R) *ᵥ Multiplicative.toAdd x) := by rfl

@[simp] theorem specialOrthogonalMulAut_symm_apply (A : Matrix.specialOrthogonalGroup n R)
    (x : Multiplicative (n → R)) :
    (specialOrthogonalMulAut n R A).symm x =
      Multiplicative.ofAdd ((A : Matrix n n R)ᵀ *ᵥ Multiplicative.toAdd x) := by rfl

variable (n R) in
/-- Canonical group isomorphism between the semidirect product
`Multiplicative (n → R) ⋊[specialOrthogonalMulAut n R] Matrix.specialOrthogonalGroup n R`
and the homogeneous matrix group `Matrix.specialEuclideanGroup n R`. -/
def specialEuclideanEquivSemidirectProduct :
    Multiplicative (n → R) ⋊[specialOrthogonalMulAut n R] Matrix.specialOrthogonalGroup n R ≃*
      specialEuclideanGroup n R where
  toFun p := ⟨seMatrix (p.right : Matrix n n R) (Multiplicative.toAdd p.left),
    seMatrix_mem_specialEuclideanGroup p.right.property _⟩
  invFun g :=
    ⟨Multiplicative.ofAdd (seTranslation (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R)),
      ⟨(g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁,
        toBlocks₁₁_mem_specialOrthogonalGroup g.property⟩⟩
  left_inv p := by
    ext <;> simp
  right_inv g := by
    apply Subtype.ext
    exact (eq_seMatrix_of_mem_specialEuclideanGroup g.property).symm
  map_mul' p q := by
    apply Subtype.ext
    change seMatrix ((p * q).right : Matrix n n R) (Multiplicative.toAdd (p * q).left) =
      seMatrix (p.right : Matrix n n R) (Multiplicative.toAdd p.left) *
        seMatrix (q.right : Matrix n n R) (Multiplicative.toAdd q.left)
    simp only [SemidirectProduct.mul_right, Submonoid.coe_mul, SemidirectProduct.mul_left,
      specialOrthogonalMulAut_apply, toAdd_mul, toAdd_ofAdd, seMatrix_mul, add_comm]

@[simp] theorem specialEuclideanEquivSemidirectProduct_apply
    (p : Multiplicative (n → R) ⋊[specialOrthogonalMulAut n R]
      Matrix.specialOrthogonalGroup n R) :
    ((specialEuclideanEquivSemidirectProduct n R p : specialEuclideanGroup n R) :
        Matrix (n ⊕ Unit) (n ⊕ Unit) R) =
      seMatrix (p.right : Matrix n n R) (Multiplicative.toAdd p.left) := by rfl

@[simp] theorem specialEuclideanEquivSemidirectProduct_symm_left
    (g : specialEuclideanGroup n R) :
    ((specialEuclideanEquivSemidirectProduct n R).symm g).left =
      Multiplicative.ofAdd (seTranslation (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R)) := by rfl

@[simp] theorem specialEuclideanEquivSemidirectProduct_symm_right
    (g : specialEuclideanGroup n R) :
    (((specialEuclideanEquivSemidirectProduct n R).symm g).right : Matrix n n R) =
      (g : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toBlocks₁₁ := by rfl

end SpecialEuclideanGroup

/-! ### Conjugation, adjoint action on twists, and Lie commutator -/

section ConjugationAndLieBracket

section DecidableGroupConj

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Homogeneous group conjugation formula: multiplying `seMatrix B y` on the left by `seMatrix A x`
and on the right by `seMatrix Aᵀ (-(Aᵀ *ᵥ x))` yields linear block `A * B * Aᵀ` and translation
`A *ᵥ y + (1 - A * B * Aᵀ) *ᵥ x`. -/
theorem seMatrix_mul_seMatrix_mul_transpose (A B : Matrix n n R) (x y : n → R) :
    seMatrix A x * seMatrix B y * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) =
      seMatrix (A * B * Aᵀ) (A *ᵥ y + (1 - A * B * Aᵀ) *ᵥ x) := by
  rw [seMatrix_mul, seMatrix_mul]
  congr 1
  ext i
  simp only [mulVec_neg, mulVec_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply,
    Pi.sub_apply, Matrix.mul_assoc]
  ring

end DecidableGroupConj

section TwistAdjointAndCommutator

variable {n : Type*} [Fintype n] {R : Type*} [CommRing R]

/-- Adjoint action of a homogeneous transformation `seMatrix A x` on a twist matrix
`seLieMatrix Ω v`: linear block `A * Ω * Aᵀ` and velocity `A *ᵥ v - (A * Ω * Aᵀ) *ᵥ x`. -/
theorem seMatrix_mul_seLieMatrix_mul_transpose (A Ω : Matrix n n R) (x v : n → R) :
    seMatrix A x * seLieMatrix Ω v * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) =
      seLieMatrix (A * Ω * Aᵀ) (A *ᵥ v - (A * Ω * Aᵀ) *ᵥ x) := by
  rw [seMatrix_def, seLieMatrix_def, seMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, ← replicateCol_mulVec,
    zero_mulVec, replicateCol_zero]
  ext (i | u) (j | w)
  · simp
  · simp only [fromBlocks_apply₁₂, Matrix.add_apply, replicateCol_apply, mulVec_neg,
      mulVec_mulVec, seLieMatrix_inl_inr, Pi.sub_apply, Pi.neg_apply, Matrix.mul_assoc]
    ring
  · simp
  · simp

/-- Matrix commutator of two homogeneous twist matrices in $\mathfrak{se}(n, R)$:
`[seLieMatrix Ω₁ v₁, seLieMatrix Ω₂ v₂] = seLieMatrix [Ω₁, Ω₂] (Ω₁ *ᵥ v₂ - Ω₂ *ᵥ v₁)`. -/
theorem seLieMatrix_commutator (Ω₁ Ω₂ : Matrix n n R) (v₁ v₂ : n → R) :
    seLieMatrix Ω₁ v₁ * seLieMatrix Ω₂ v₂ - seLieMatrix Ω₂ v₂ * seLieMatrix Ω₁ v₁ =
      seLieMatrix (Ω₁ * Ω₂ - Ω₂ * Ω₁) (Ω₁ *ᵥ v₂ - Ω₂ *ᵥ v₁) := by
  rw [seLieMatrix_def, seLieMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, ← replicateCol_mulVec]
  ext (i | u) (j | w) <;> simp

end TwistAdjointAndCommutator

end ConjugationAndLieBracket

/-! ### Dimension-3 hat-map ($\mathrm{SO}(3, R)$ and $\mathrm{SE}(3, R)$) specialization -/

section DimensionThree

variable {R : Type*} [CommRing R]

/-- Three-dimensional $\mathrm{SE}(3, R)$ adjoint formula for twist matrices built from
`TauCeti.crossProductMatrix`: for `A ∈ specialOrthogonalGroup (Fin 3) R`,
conjugating `(ω̂, v)` by `(A, x)` yields `((A ω)^, A v + x ⨯₃ (A ω))`. -/
theorem seMatrix_conj_seLieMatrix_crossProductMatrix {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) R) (x ω v : Fin 3 → R) :
    seMatrix A x * seLieMatrix (TauCeti.crossProductMatrix R ω) v * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) =
      seLieMatrix (TauCeti.crossProductMatrix R (A *ᵥ ω)) (A *ᵥ v + x ⨯₃ (A *ᵥ ω)) := by
  rw [seMatrix_mul_seLieMatrix_mul_transpose,
    TauCeti.mul_crossProductMatrix_mul_transpose hA,
    TauCeti.crossProductMatrix_mulVec, ← cross_anticomm x (A *ᵥ ω), sub_neg_eq_add]

/-- Three-dimensional $\mathfrak{se}(3, R)$ Lie commutator in axial-vector twist coordinates:
`[(ω₁^, v₁), (ω₂^, v₂)] = ((ω₁ ⨯₃ ω₂)^, ω₁ ⨯₃ v₂ + v₁ ⨯₃ ω₂)`. -/
theorem seLieMatrix_crossProductMatrix_commutator (ω₁ v₁ ω₂ v₂ : Fin 3 → R) :
    seLieMatrix (TauCeti.crossProductMatrix R ω₁) v₁ *
        seLieMatrix (TauCeti.crossProductMatrix R ω₂) v₂ -
      seLieMatrix (TauCeti.crossProductMatrix R ω₂) v₂ *
        seLieMatrix (TauCeti.crossProductMatrix R ω₁) v₁ =
      seLieMatrix (TauCeti.crossProductMatrix R (ω₁ ⨯₃ ω₂)) (ω₁ ⨯₃ v₂ + v₁ ⨯₃ ω₂) := by
  rw [seLieMatrix_commutator, ← TauCeti.crossProductMatrix_cross,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
    ← cross_anticomm v₁ ω₂, sub_neg_eq_add]

end DimensionThree

/-! ### Dimension-2 planar generator and rotation matrices -/

section DimensionTwo

/-- Standard $2 \times 2$ planar infinitesimal rotation generator
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ over any ring `R`. -/
def so2GenMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

theorem so2GenMatrix_def (R : Type*) [Ring R] :
    so2GenMatrix R =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

@[simp, grind =] theorem so2GenMatrix_zero_zero {R : Type*} [Ring R] :
    so2GenMatrix R 0 0 = 0 := by simp [so2GenMatrix]

@[simp, grind =] theorem so2GenMatrix_zero_one {R : Type*} [Ring R] :
    so2GenMatrix R 0 1 = -1 := by simp [so2GenMatrix]

@[simp, grind =] theorem so2GenMatrix_one_zero {R : Type*} [Ring R] :
    so2GenMatrix R 1 0 = 1 := by simp [so2GenMatrix]

@[simp, grind =] theorem so2GenMatrix_one_one {R : Type*} [Ring R] :
    so2GenMatrix R 1 1 = 0 := by simp [so2GenMatrix]

/-- Skew-symmetry of `Matrix.so2GenMatrix R`. -/
@[simp] theorem transpose_so2GenMatrix (R : Type*) [Ring R] :
    (so2GenMatrix R)ᵀ = -so2GenMatrix R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Complex-structure identity `(so2GenMatrix R) ^ 2 = -1`. -/
@[simp] theorem so2GenMatrix_sq (R : Type*) [Ring R] :
    so2GenMatrix R ^ 2 = -1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any commutative ring `R`, `so2GenMatrix R` belongs to `specialOrthogonalGroup (Fin 2) R`
(representing a quarter-turn rotation). -/
theorem so2GenMatrix_mem_specialOrthogonalGroup (R : Type*) [CommRing R] :
    so2GenMatrix R ∈ Matrix.specialOrthogonalGroup (Fin 2) R := by
  rw [mem_specialOrthogonalGroup_fin_two_iff]
  simp

/-- Commutativity of `Matrix.specialOrthogonalGroup (Fin 2) R` over any commutative ring `R`. -/
theorem mul_comm_of_mem_specialOrthogonalGroup_fin_two {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) R)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 2) R) :
    A * B = B * A := by
  rcases mem_specialOrthogonalGroup_fin_two_iff.mp hA with ⟨hA11, hA01, _⟩
  rcases mem_specialOrthogonalGroup_fin_two_iff.mp hB with ⟨hB11, hB01, _⟩
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.isValue, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hA01, ← hA11,
    hB01, ← hB11]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Triviality of conjugation in `Matrix.specialOrthogonalGroup (Fin 2) R`:
`A * B * Aᵀ = B` for all `A, B ∈ specialOrthogonalGroup (Fin 2) R`. -/
theorem conj_eq_self_of_mem_specialOrthogonalGroup_fin_two {R : Type*} [CommRing R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) R)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 2) R) :
    A * B * Aᵀ = B := by
  have hAAt : A * Aᵀ = 1 :=
    mul_transpose_eq_one_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hA).1
  rw [mul_comm_of_mem_specialOrthogonalGroup_fin_two hA hB, Matrix.mul_assoc, hAAt,
    Matrix.mul_one]

/-- Planar $\mathrm{SE}(2, R)$ adjoint action on twist `seLieMatrix (ω • so2GenMatrix R) v` for
`A ∈ specialOrthogonalGroup (Fin 2) R`. -/
theorem seMatrix_conj_seLieMatrix_so2GenMatrix {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) R)
    (x v : Fin 2 → R) (ω : R) :
    seMatrix A x * seLieMatrix (ω • so2GenMatrix R) v * seMatrix Aᵀ (-(Aᵀ *ᵥ x)) =
      seLieMatrix (ω • so2GenMatrix R) (A *ᵥ v - (ω • so2GenMatrix R) *ᵥ x) := by
  have hconj : A * (ω • so2GenMatrix R) * Aᵀ = ω • so2GenMatrix R := by
    rw [Matrix.mul_smul, Matrix.smul_mul,
      conj_eq_self_of_mem_specialOrthogonalGroup_fin_two hA
        (so2GenMatrix_mem_specialOrthogonalGroup R)]
  rw [seMatrix_mul_seLieMatrix_mul_transpose, hconj]

/-- Planar rotation matrix
$\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$ in
`Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def so2RotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else Real.cos θ

theorem so2RotMatrix_def (θ : ℝ) :
    so2RotMatrix θ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then Real.cos θ
      else if i = 0 ∧ j = 1 then -Real.sin θ
      else if i = 1 ∧ j = 0 then Real.sin θ
      else Real.cos θ := by
  rfl

@[simp, grind =] theorem so2RotMatrix_zero_zero (θ : ℝ) :
    so2RotMatrix θ 0 0 = Real.cos θ := by simp [so2RotMatrix]

@[simp, grind =] theorem so2RotMatrix_zero_one (θ : ℝ) :
    so2RotMatrix θ 0 1 = -Real.sin θ := by simp [so2RotMatrix]

@[simp, grind =] theorem so2RotMatrix_one_zero (θ : ℝ) :
    so2RotMatrix θ 1 0 = Real.sin θ := by simp [so2RotMatrix]

@[simp, grind =] theorem so2RotMatrix_one_one (θ : ℝ) :
    so2RotMatrix θ 1 1 = Real.cos θ := by simp [so2RotMatrix]

/-- Basis expansion `so2RotMatrix θ = cos θ • 1 + sin θ • so2GenMatrix ℝ`. -/
theorem so2RotMatrix_eq_cos_smul_one_add_sin_smul_so2GenMatrix (θ : ℝ) :
    so2RotMatrix θ =
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • so2GenMatrix ℝ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem so2RotMatrix_zero : so2RotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transpose of a planar rotation matrix negates the rotation angle. -/
@[simp] theorem transpose_so2RotMatrix (θ : ℝ) :
    (so2RotMatrix θ)ᵀ = so2RotMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every planar rotation matrix `so2RotMatrix θ` belongs to
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem so2RotMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    so2RotMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [so2RotMatrix_zero_zero, so2RotMatrix_zero_one, neg_sq]
  exact Real.cos_sq_add_sin_sq θ

/-- Angle-addition homomorphism law
`so2RotMatrix (θ₁ + θ₂) = so2RotMatrix θ₁ * so2RotMatrix θ₂`. -/
theorem so2RotMatrix_add (θ₁ θ₂ : ℝ) :
    so2RotMatrix (θ₁ + θ₂) = so2RotMatrix θ₁ * so2RotMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, so2RotMatrix_zero_zero,
      so2RotMatrix_zero_one, so2RotMatrix_one_zero, so2RotMatrix_one_one, Matrix.mul_apply,
      Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- Commutativity of planar rotation matrices:
`so2RotMatrix θ₁ * so2RotMatrix θ₂ = so2RotMatrix θ₂ * so2RotMatrix θ₁`. -/
theorem so2RotMatrix_comm (θ₁ θ₂ : ℝ) :
    so2RotMatrix θ₁ * so2RotMatrix θ₂ = so2RotMatrix θ₂ * so2RotMatrix θ₁ := by
  rw [← so2RotMatrix_add, add_comm, so2RotMatrix_add]

end DimensionTwo

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- `Matrix.specialEuclideanGroup (Fin 2) ℝ` contains a non-identity rigid motion. -/
theorem exists_ne_one_specialEuclideanGroup_fin_two :
    ∃ g : specialEuclideanGroup (Fin 2) ℝ, g ≠ 1 := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  refine ⟨⟨seMatrix (so2GenMatrix ℝ) e₀,
    seMatrix_mem_specialEuclideanGroup (so2GenMatrix_mem_specialOrthogonalGroup ℝ) e₀⟩, ?_⟩
  intro h
  have hval : seMatrix (so2GenMatrix ℝ) e₀ = 1 := congrArg Subtype.val h
  have htr : e₀ = 0 := by simpa [← seMatrix_one] using congrArg seTranslation hval
  have h10 : (1 : ℝ) = 0 := by simpa [e₀] using congrFun htr 0
  exact one_ne_zero h10

/-- `Matrix.specialEuclideanGroup (Fin 3) ℝ` contains a non-identity 3D rigid motion. -/
theorem exists_ne_one_specialEuclideanGroup_fin_three :
    ∃ g : specialEuclideanGroup (Fin 3) ℝ, g ≠ 1 := by
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  refine ⟨⟨seMatrix 1 e₀,
    seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) e₀⟩, ?_⟩
  intro h
  have hval : seMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) e₀ = 1 := congrArg Subtype.val h
  have htr : e₀ = 0 := by simpa [← seMatrix_one] using congrArg seTranslation hval
  have h10 : (1 : ℝ) = 0 := by simpa [e₀] using congrFun htr 0
  exact one_ne_zero h10

/-- `Matrix.specialEuclideanGroup (Fin 2) ℝ` is non-abelian: quarter-turn rotation and non-zero
translation do not commute. -/
theorem exists_mul_comm_ne_specialEuclideanGroup_fin_two :
    ∃ g h : specialEuclideanGroup (Fin 2) ℝ, g * h ≠ h * g := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let g : specialEuclideanGroup (Fin 2) ℝ :=
    ⟨seMatrix (so2GenMatrix ℝ) 0,
      seMatrix_mem_specialEuclideanGroup (so2GenMatrix_mem_specialOrthogonalGroup ℝ) 0⟩
  let h : specialEuclideanGroup (Fin 2) ℝ :=
    ⟨seMatrix 1 e₀,
      seMatrix_mem_specialEuclideanGroup (Submonoid.one_mem _) e₀⟩
  refine ⟨g, h, fun heq ↦ ?_⟩
  have hmat : (g : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) * h =
      (h : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ) * g :=
    congrArg Subtype.val heq
  simp only [g, h, seMatrix_mul] at hmat
  have htr := (seMatrix_eq_iff.mp hmat).2
  have h0 := congrFun htr 0
  simp [e₀] at h0

/-- The zero $3 \times 3$ homogeneous matrix does not belong to
`Matrix.specialEuclideanGroup (Fin 2) ℝ`. -/
theorem exists_not_mem_specialEuclideanGroup_fin_two :
    ∃ M : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ,
      M ∉ specialEuclideanGroup (Fin 2) ℝ := by
  refine ⟨0, fun hM ↦ ?_⟩
  have hdet := det_eq_one_of_mem_specialEuclideanGroup hM
  simp at hdet

end Witnesses

end Matrix
