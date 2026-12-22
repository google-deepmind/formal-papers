module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.MMatrix

/-!
# Algebraic Positivity of Real Square Matrices

This module develops entrywise positivity, algebraic positivity for real square matrices, the
Horn–Johnson simple-eigenvalue inner-product criterion over `ℂ` and `ℝ`, the Kirkland–Qiao–Zhan
spectral characterization of algebraically positive matrices, the nonzero support digraph bridge to
block irreducibility, and concrete `Fin 2` witnesses:

1. **Entrywise positivity (`Matrix.IsEntrywisePos`)**: strict positivity `∀ i j, 0 < A i j` for
   rectangular matrices, closure under transposition, equivalence reindexing, addition, positive
   scalar multiplication, and rank-one outer products `vecMulVec u v`.
2. **Algebraic positivity (`Matrix.IsAlgebraicallyPositive`)**: existence of a real polynomial `f`
   such that `Polynomial.aeval A f` is entrywise positive, with closure and invariance under
   entrywise positivity, transposition, simultaneous equivalence reindexing, permutation-matrix
   conjugation, negation, scalar-identity shifts, and nonzero scalar multiplication.
3. **Horn–Johnson simple-eigenvalue criterion**: when the geometric multiplicity of an eigenvalue
   `μ` of `A.toLin'` equals `1`, algebraic multiplicity `A.charpoly.rootMultiplicity μ = 1` holds
   if and only if paired left and right `μ`-eigenvectors have nonzero pairing (over `ℂ` and `ℝ`).
4. **Kirkland–Qiao–Zhan characterization**: on a nonempty finite index type, a real square matrix
   `A` is algebraically positive if and only if `A` has a simple real eigenvalue `μ` admitting
   entrywise strictly positive right and left eigenvectors.
5. **Nonzero support digraph and block-irreducibility bridge**: the nonzero support digraph
   `Matrix.nonzeroDigraph` (`A i j ≠ 0`), its strong-connectivity equivalence with
   `Matrix.IsBlockIrreducible` on nonempty finite index types, and the necessity of block
   irreducibility (and strong connectivity of `A.nonzeroDigraph`) for algebraic positivity.
6. **Concrete `Fin 2` witnesses**: an algebraically positive matrix with negative off-diagonal
   entries, a reducible non-algebraically-positive nonnegative matrix, and a Jordan-block sharpness
   witness for the Horn–Johnson non-orthogonality condition.

## Main declarations

* `Matrix.IsEntrywisePos`, `Matrix.isEntrywisePos_def`, `Matrix.isEntrywisePos_iff`,
  `Matrix.IsEntrywisePos.apply`, `Matrix.IsEntrywisePos.nonneg`, `Matrix.IsEntrywisePos.transpose`,
  `Matrix.isEntrywisePos_transpose_iff`, `Matrix.IsEntrywisePos.submatrix_equiv`,
  `Matrix.isEntrywisePos_submatrix_equiv_iff`, `Matrix.IsEntrywisePos.add`,
  `Matrix.IsEntrywisePos.smul_pos`, `Matrix.vecMulVec_isEntrywisePos`.
* `Matrix.IsAlgebraicallyPositive`, `Matrix.isAlgebraicallyPositive_def`,
  `Matrix.isAlgebraicallyPositive_iff`, `Matrix.IsAlgebraicallyPositive.of_isEntrywisePos`,
  `Matrix.IsAlgebraicallyPositive.transpose`, `Matrix.isAlgebraicallyPositive_transpose_iff`,
  `Matrix.IsAlgebraicallyPositive.submatrix_equiv`,
  `Matrix.isAlgebraicallyPositive_submatrix_equiv_iff`, `Matrix.IsAlgebraicallyPositive.perm_conj`,
  `Matrix.isAlgebraicallyPositive_perm_conj_iff`,
  `Matrix.IsAlgebraicallyPositive.transpose_perm_conj`, `Matrix.IsAlgebraicallyPositive.neg`,
  `Matrix.isAlgebraicallyPositive_neg_iff`, `Matrix.IsAlgebraicallyPositive.add_smul_one`,
  `Matrix.isAlgebraicallyPositive_add_smul_one_iff`, `Matrix.IsAlgebraicallyPositive.smul`,
  `Matrix.isAlgebraicallyPositive_smul_iff`, `Matrix.IsAlgebraicallyPositive.smul_pos`.
* `Matrix.charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero_field`,
  `Matrix.charpoly_rootMultiplicity_eq_one_iff_dotProduct_star_ne_zero`,
  `Matrix.charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero`.
* `Matrix.isAlgebraicallyPositive_iff_exists_simple_eigenvalue_pos_eigenvectors`.
* `Matrix.nonzeroDigraph`, `Matrix.nonzeroDigraph_def`, `Matrix.nonzeroDigraph_adj`,
  `Matrix.nonzeroDigraph_transpose`, `Matrix.nonzeroDigraph_zero`,
  `Matrix.isStronglyConnected_nonzeroDigraph_iff_isBlockIrreducible`,
  `Matrix.IsAlgebraicallyPositive.isBlockIrreducible`,
  `Matrix.IsAlgebraicallyPositive.isStronglyConnected_nonzeroDigraph`.
* `Matrix.exists_isAlgebraicallyPositive_neg_offDiag_twoByTwo`,
  `Matrix.exists_isBlockReducible_not_isAlgebraicallyPositive_twoByTwo`,
  `Matrix.exists_finrank_eigenspace_eq_one_dotProduct_zero_twoByTwo`.

## References

* Sunil Das, *Sign patterns that allow algebraic positivity*, arXiv:2112.00442 (2021) (source
  licensed under CC BY 4.0).
-/

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Entrywise Positivity -/

section EntrywisePos

section Basic

variable {m n p q R : Type*} [LT R] [Zero R]

/-- A matrix `A : Matrix m n R` is **entrywise positive** if every entry satisfies `0 < A i j`. -/
@[expose] public def IsEntrywisePos (A : Matrix m n R) : Prop :=
  ∀ i j, 0 < A i j

/-- Definitional expansion of `Matrix.IsEntrywisePos`. -/
public theorem isEntrywisePos_def (A : Matrix m n R) :
    A.IsEntrywisePos ↔ ∀ i j, 0 < A i j :=
  Iff.rfl

/-- `A.IsEntrywisePos` holds if and only if every entry of `A` is strictly positive. -/
public theorem isEntrywisePos_iff {A : Matrix m n R} :
    A.IsEntrywisePos ↔ ∀ i j, 0 < A i j :=
  Iff.rfl

/-- Extract the strict entrywise inequality `0 < A i j` from `A.IsEntrywisePos`. -/
public theorem IsEntrywisePos.apply {A : Matrix m n R} (hA : A.IsEntrywisePos) (i : m) (j : n) :
    0 < A i j :=
  hA i j

/-- Transposition preserves entrywise positivity. -/
public theorem IsEntrywisePos.transpose {A : Matrix m n R} (hA : A.IsEntrywisePos) :
    Aᵀ.IsEntrywisePos :=
  fun i j ↦ hA j i

/-- Entrywise positivity is invariant under transposition. -/
@[simp]
public theorem isEntrywisePos_transpose_iff {A : Matrix m n R} :
    Aᵀ.IsEntrywisePos ↔ A.IsEntrywisePos :=
  ⟨fun h i j ↦ h j i, IsEntrywisePos.transpose⟩

/-- Reindexing rows and columns along equivalences preserves entrywise positivity. -/
public theorem IsEntrywisePos.submatrix_equiv {A : Matrix m n R} (hA : A.IsEntrywisePos)
    (e₁ : p ≃ m) (e₂ : q ≃ n) : (A.submatrix e₁ e₂).IsEntrywisePos :=
  fun i j ↦ hA (e₁ i) (e₂ j)

/-- Reindexing rows and columns along equivalences preserves and reflects entrywise positivity. -/
public theorem isEntrywisePos_submatrix_equiv_iff {A : Matrix m n R} (e₁ : p ≃ m) (e₂ : q ≃ n) :
    (A.submatrix e₁ e₂).IsEntrywisePos ↔ A.IsEntrywisePos :=
  ⟨fun h i j ↦ by simpa using h (e₁.symm i) (e₂.symm j), fun h ↦ h.submatrix_equiv e₁ e₂⟩

end Basic

section Preorder

variable {m n R : Type*} [Preorder R] [Zero R]

/-- Every entrywise positive matrix is entrywise nonnegative. -/
public theorem IsEntrywisePos.nonneg {A : Matrix m n R} (hA : A.IsEntrywisePos) :
    A.IsEntrywiseNonneg :=
  fun i j ↦ (hA i j).le

end Preorder

section AlgebraicClosure

/-- Sum of two entrywise positive matrices is entrywise positive. -/
public theorem IsEntrywisePos.add {m n R : Type*} [AddZeroClass R] [Preorder R]
    [AddLeftStrictMono R] {A B : Matrix m n R}
    (hA : A.IsEntrywisePos) (hB : B.IsEntrywisePos) : (A + B).IsEntrywisePos :=
  fun i j ↦ add_pos (hA i j) (hB i j)

/-- Positive scalar multiple of an entrywise positive matrix is entrywise positive. -/
public theorem IsEntrywisePos.smul_pos {m n S R : Type*} [Zero S] [Preorder S] [Zero R]
    [Preorder R] [SMulWithZero S R] [PosSMulStrictMono S R] {c : S} {A : Matrix m n R}
    (hc : 0 < c) (hA : A.IsEntrywisePos) : (c • A).IsEntrywisePos :=
  fun i j ↦ _root_.smul_pos hc (hA i j)

/-- The outer product `vecMulVec u v` of entrywise positive vectors is entrywise positive. -/
public theorem vecMulVec_isEntrywisePos {m n R : Type*} [MulZeroClass R] [Preorder R]
    [PosMulStrictMono R] {u : m → R} {v : n → R}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) : (vecMulVec u v).IsEntrywisePos :=
  fun i j ↦ mul_pos (hu i) (hv j)

end AlgebraicClosure

end EntrywisePos

/-! ### 2. Algebraic Positivity -/

section AlgebraicallyPositive

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A : Matrix n n ℝ` is **algebraically positive** if there exists a real
polynomial `f : ℝ[X]` such that `Polynomial.aeval A f` is entrywise positive. -/
def IsAlgebraicallyPositive (A : Matrix n n ℝ) : Prop :=
  ∃ f : ℝ[X], (Polynomial.aeval A f).IsEntrywisePos

/-- Definitional expansion of `Matrix.IsAlgebraicallyPositive`. -/
theorem isAlgebraicallyPositive_def (A : Matrix n n ℝ) :
    A.IsAlgebraicallyPositive ↔ ∃ f : ℝ[X], (Polynomial.aeval A f).IsEntrywisePos :=
  Iff.rfl

/-- `A.IsAlgebraicallyPositive` holds iff `Polynomial.aeval A f` is entrywise positive for some
real polynomial `f`. -/
@[simp, grind =]
theorem isAlgebraicallyPositive_iff {A : Matrix n n ℝ} :
    A.IsAlgebraicallyPositive ↔ ∃ f : ℝ[X], (Polynomial.aeval A f).IsEntrywisePos :=
  Iff.rfl

/-- Every entrywise positive real square matrix is algebraically positive. -/
theorem IsAlgebraicallyPositive.of_isEntrywisePos {A : Matrix n n ℝ} (hA : A.IsEntrywisePos) :
    A.IsAlgebraicallyPositive :=
  ⟨Polynomial.X, by simpa using hA⟩

private lemma aeval_transpose (A : Matrix n n ℝ) (f : ℝ[X]) :
    Polynomial.aeval Aᵀ f = (Polynomial.aeval A f)ᵀ := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, transpose_add, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, transpose_smul, transpose_pow]

/-- Transposition preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.transpose {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive) :
    Aᵀ.IsAlgebraicallyPositive := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, by rw [aeval_transpose]; exact hf.transpose⟩

/-- Algebraic positivity is invariant under transposition. -/
@[simp high]
theorem isAlgebraicallyPositive_transpose_iff {A : Matrix n n ℝ} :
    Aᵀ.IsAlgebraicallyPositive ↔ A.IsAlgebraicallyPositive :=
  ⟨fun h ↦ by simpa using h.transpose, IsAlgebraicallyPositive.transpose⟩

private lemma aeval_submatrix_equiv [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (e : m ≃ n)
    (f : ℝ[X]) : Polynomial.aeval (A.submatrix e e) f = (Polynomial.aeval A f).submatrix e e := by
  let φ : Matrix n n ℝ →ₐ[ℝ] Matrix m m ℝ :=
    { toFun := fun M ↦ M.submatrix e e
      map_one' := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      map_mul' := fun M N ↦ by
        ext i j
        simp only [Matrix.mul_apply, submatrix_apply]
        exact (Equiv.sum_comp e fun l ↦ M (e i) l * N l (e j)).symm
      map_zero' := by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp
      commutes' := fun r ↦ by
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, submatrix_smul]
        by_cases hij : i = j <;> simp [hij] }
  exact Polynomial.aeval_algHom_apply φ A f

/-- Simultaneous reindexing along an equivalence preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.submatrix_equiv [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.IsAlgebraicallyPositive) (e : m ≃ n) :
    (A.submatrix e e).IsAlgebraicallyPositive := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, by rw [aeval_submatrix_equiv]; exact hf.submatrix_equiv e e⟩

/-- Simultaneous reindexing along an equivalence preserves and reflects algebraic positivity. -/
theorem isAlgebraicallyPositive_submatrix_equiv_iff [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (e : m ≃ n) :
    (A.submatrix e e).IsAlgebraicallyPositive ↔ A.IsAlgebraicallyPositive :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

private lemma permMatrix_mul_mul_transpose_permMatrix (A : Matrix n n ℝ) (σ : Equiv.Perm n) :
    σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, submatrix_apply]
  rw [Finset.sum_eq_single (σ j)
    (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (σ i)
    (fun l _ hl ↦ by simp [hl.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Permutation similarity `P * A * Pᵀ` preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.perm_conj {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive)
    (σ : Equiv.Perm n) : (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).IsAlgebraicallyPositive := by
  rw [permMatrix_mul_mul_transpose_permMatrix]
  exact hA.submatrix_equiv σ

/-- Permutation similarity `P * A * Pᵀ` preserves and reflects algebraic positivity. -/
theorem isAlgebraicallyPositive_perm_conj_iff (A : Matrix n n ℝ) (σ : Equiv.Perm n) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).IsAlgebraicallyPositive ↔
      A.IsAlgebraicallyPositive := by
  rw [permMatrix_mul_mul_transpose_permMatrix]
  exact isAlgebraicallyPositive_submatrix_equiv_iff σ

/-- Permutation similarity `Pᵀ * A * P` preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.transpose_perm_conj {A : Matrix n n ℝ}
    (hA : A.IsAlgebraicallyPositive) (σ : Equiv.Perm n) :
    ((σ.permMatrix ℝ)ᵀ * A * σ.permMatrix ℝ).IsAlgebraicallyPositive := by
  simpa only [Matrix.transpose_permMatrix, inv_inv] using hA.perm_conj σ⁻¹

/-- Negation preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.neg {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive) :
    (-A).IsAlgebraicallyPositive := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨f.comp (-Polynomial.X), ?_⟩
  simpa [Polynomial.aeval_comp] using hf

/-- Negation preserves and reflects algebraic positivity. -/
@[simp high]
theorem isAlgebraicallyPositive_neg_iff {A : Matrix n n ℝ} :
    (-A).IsAlgebraicallyPositive ↔ A.IsAlgebraicallyPositive :=
  ⟨fun h ↦ by simpa using h.neg, IsAlgebraicallyPositive.neg⟩

/-- Shifting by any scalar multiple of the identity preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.add_smul_one {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive)
    (c : ℝ) : (A + c • (1 : Matrix n n ℝ)).IsAlgebraicallyPositive := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨f.comp (Polynomial.X - Polynomial.C c), ?_⟩
  simpa [Polynomial.aeval_comp, Algebra.algebraMap_eq_smul_one] using hf

/-- Shifting by any scalar multiple of the identity preserves and reflects algebraic positivity. -/
theorem isAlgebraicallyPositive_add_smul_one_iff (A : Matrix n n ℝ) (c : ℝ) :
    (A + c • (1 : Matrix n n ℝ)).IsAlgebraicallyPositive ↔ A.IsAlgebraicallyPositive :=
  ⟨fun h ↦ by simpa [add_assoc, ← add_smul] using h.add_smul_one (-c), fun h ↦ h.add_smul_one c⟩

/-- Positive scalar multiplication preserves algebraic positivity. -/
theorem IsAlgebraicallyPositive.smul_pos {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive)
    {c : ℝ} (hc : 0 < c) : (c • A).IsAlgebraicallyPositive := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨f.comp (Polynomial.C c⁻¹ * Polynomial.X), ?_⟩
  have harg : Polynomial.aeval (c • A) (Polynomial.C c⁻¹ * Polynomial.X) = A := by
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, hc.ne']
  rwa [Polynomial.aeval_comp, harg]

end AlgebraicallyPositive

/-! ### 3. Horn–Johnson Simple Eigenvalue Criterion -/

section HornJohnson

private lemma charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero_field
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {A : Matrix n n K}
    {u v : n → K} {μ : K} (hu : u ≠ 0) (hv : v ≠ 0) (hAu : A *ᵥ u = μ • u)
    (hvA : v ᵥ* A = μ • v) (hfin : Module.finrank K (Module.End.eigenspace A.toLin' μ) = 1) :
    A.charpoly.rootMultiplicity μ = 1 ↔ v ⬝ᵥ u ≠ 0 := by
  let T : Module.End K (n → K) := A.toLin' - μ • 1
  have hT_apply (x : n → K) : T x = A *ᵥ x - μ • x := rfl
  have hker_eq : LinearMap.ker T = Module.End.eigenspace A.toLin' μ :=
    (Module.End.eigenspace_def).symm
  have hu_mem : u ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, hT_apply, hAu, sub_self]
  have hker_span : LinearMap.ker T = K ∙ u := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem u (LinearMap.ker T)).mpr hu_mem) ?_).symm
    rw [finrank_span_singleton hu, hker_eq, hfin]
  have hv_orth (x : n → K) : v ⬝ᵥ T x = 0 := by
    rw [hT_apply, dotProduct_sub, dotProduct_mulVec, hvA, dotProduct_smul, smul_dotProduct,
      sub_self]
  constructor
  · intro hmult hvu
    let φ : (n → K) →ₗ[K] K :=
      { toFun := fun x ↦ v ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add v x y
        map_smul' := fun c x ↦ dotProduct_smul c v x }
    have hrange_le : LinearMap.range T ≤ LinearMap.ker φ := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hv_orth x)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hrange_φ : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨(y * (v i₀)⁻¹) • Pi.single i₀ 1, ?_⟩
      change v ⬝ᵥ ((y * (v i₀)⁻¹) • Pi.single i₀ (1 : K)) = y
      rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hi₀,
        mul_one]
    have hfin_range_φ : Module.finrank K (LinearMap.range φ) = 1 := by
      rw [hrange_φ, finrank_top, Module.finrank_self]
    have hnull_T := LinearMap.finrank_range_add_finrank_ker T
    have hnull_φ := LinearMap.finrank_range_add_finrank_ker φ
    have hfin_ker_T : Module.finrank K (LinearMap.ker T) = 1 := by rw [hker_eq, hfin]
    have hfin_eq : Module.finrank K (LinearMap.range T) = Module.finrank K (LinearMap.ker φ) := by
      omega
    have hrange_eq : LinearMap.range T = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hrange_le hfin_eq
    have hu_ker_φ : u ∈ LinearMap.ker φ := LinearMap.mem_ker.mpr hvu
    rw [← hrange_eq] at hu_ker_φ
    obtain ⟨z, hz⟩ := hu_ker_φ
    have hz_max : z ∈ Module.End.maxGenEigenspace A.toLin' μ := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      change (T ^ 2) z = 0
      rw [pow_two, _root_.mul_apply_eq_comp, hz, ← LinearMap.mem_ker]
      exact hu_mem
    have hz_not_eig : z ∉ Module.End.eigenspace A.toLin' μ := by
      rw [← hker_eq, LinearMap.mem_ker, hz]
      exact hu
    have hlt : Module.End.eigenspace A.toLin' μ < Module.End.maxGenEigenspace A.toLin' μ :=
      lt_of_le_of_ne (Module.End.eigenspace_le_maxGenEigenspace) fun heq ↦
        hz_not_eig (heq ▸ hz_max)
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hfin, LinearMap.finrank_maxGenEigenspace_eq, Matrix.toLin'_apply',
      Matrix.charpoly_mulVecLin, hmult] at hfin_lt
    exact lt_irrefl 1 hfin_lt
  · intro hvu
    have hgen (k : ℕ) (x : n → K) (hx : (T ^ k) x = 0) : T x = 0 := by
      induction k generalizing x with
      | zero =>
        rw [pow_zero, _root_.one_apply_eq_self] at hx
        rw [hx, map_zero]
      | succ k ih =>
        rw [pow_succ, _root_.mul_apply_eq_comp] at hx
        have hTx : T (T x) = 0 := ih (T x) hx
        have hmem : T x ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTx
        rw [hker_span, Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hdot : c * (v ⬝ᵥ u) = 0 := by
          calc c * (v ⬝ᵥ u) = v ⬝ᵥ (c • u) := by rw [dotProduct_smul, smul_eq_mul]
            _ = v ⬝ᵥ T x := by rw [hc]
            _ = 0 := hv_orth x
        have hc0 : c = 0 := (mul_eq_zero.mp hdot).resolve_right hvu
        rw [← hc, hc0, zero_smul]
    have hmax_eq : Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ := by
      refine le_antisymm (fun x hx ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.toLin' μ x).mp hx
      rw [← hker_eq, LinearMap.mem_ker]
      exact hgen k x hk
    rw [← Matrix.charpoly_mulVecLin, ← Matrix.toLin'_apply',
      ← LinearMap.finrank_maxGenEigenspace_eq, hmax_eq, hfin]

/-- **Horn–Johnson simple eigenvalue criterion over `ℂ`**: if an eigenvalue `μ` of
`A : Matrix n n ℂ` has geometric multiplicity `1`, with nonzero right eigenvector `x` and left
eigenvector `star y`, then `μ` is a simple root of `A.charpoly` iff `(star y) ⬝ᵥ x ≠ 0`. -/
theorem charpoly_rootMultiplicity_eq_one_iff_dotProduct_star_ne_zero
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {x y : n → ℂ} {μ : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hAx : A *ᵥ x = μ • x) (hyA : (star y) ᵥ* A = μ • star y)
    (hfin : Module.finrank ℂ (Module.End.eigenspace A.toLin' μ) = 1) :
    A.charpoly.rootMultiplicity μ = 1 ↔ (star y) ⬝ᵥ x ≠ 0 :=
  charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero_field hx
    (fun h ↦ hy (by simpa using congrArg star h)) hAx hyA hfin

/-- **Horn–Johnson simple eigenvalue criterion over `ℝ`**: if a real eigenvalue `μ` of
`A : Matrix n n ℝ` has geometric multiplicity `1`, with nonzero right eigenvector `u` and left
eigenvector `v`, then `μ` is a simple root of `A.charpoly` if and only if `v ⬝ᵥ u ≠ 0`. -/
theorem charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {u v : n → ℝ} {μ : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hAu : A *ᵥ u = μ • u) (hvA : v ᵥ* A = μ • v)
    (hfin : Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) = 1) :
    A.charpoly.rootMultiplicity μ = 1 ↔ v ⬝ᵥ u ≠ 0 :=
  charpoly_rootMultiplicity_eq_one_iff_dotProduct_ne_zero_field hu hv hAu hvA hfin

end HornJohnson

/-! ### 4. Kirkland–Qiao–Zhan Characterization -/

section KirklandQiaoZhan

private lemma aeval_mulVec_eq_eval_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {u : n → R} {μ : R} (hAu : A *ᵥ u = μ • u) (f : R[X]) :
    Polynomial.aeval A f *ᵥ u = f.eval μ • u := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mulVec, Polynomial.eval_monomial, pow_mulVec_eq_pow_smul hAu, smul_smul]

private lemma vecMul_aeval_eq_eval_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {v : n → R} {μ : R} (hvA : v ᵥ* A = μ • v) (f : R[X]) :
    v ᵥ* Polynomial.aeval A f = f.eval μ • v := by
  have htr : Polynomial.aeval Aᵀ f = (Polynomial.aeval A f)ᵀ := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, transpose_add, hp, hq]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, transpose_smul, transpose_pow]
  have hAT : Aᵀ *ᵥ v = μ • v := by rwa [mulVec_transpose]
  have hres := aeval_mulVec_eq_eval_smul hAT f
  rwa [htr, mulVec_transpose] at hres

private lemma isIrreducible_of_isEntrywisePos {n : Type*}
    {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) : B.IsIrreducible := by
  let _ : Quiver n := B.toQuiver
  refine ⟨fun i j ↦ (hB i j).le, fun i j ↦ ?_⟩
  exact ⟨@Quiver.Hom.toPath n B.toQuiver i j (PLift.up (hB i j)), by
    rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩

private lemma exists_simple_eigenvalue_pos_eigenvectors_of_aeval_pos
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix n n ℝ}
    (f : ℝ[X]) (hBf : Polynomial.aeval A f = B) (hB : ∀ i j, 0 < B i j) :
    ∃ (μ : ℝ) (u v : n → ℝ),
      A.charpoly.rootMultiplicity μ = 1 ∧
        (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ A *ᵥ u = μ • u ∧ v ᵥ* A = μ • v := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hB_irr : B.IsIrreducible := isIrreducible_of_isEntrywisePos hB
  obtain ⟨r, -, u, hu, hBu⟩ := exists_mulVec_eq_smul_of_pos hB
  have hBT : ∀ i j, 0 < Bᵀ i j := fun i j ↦ hB j i
  obtain ⟨s, -, v, hv, hvB_tr⟩ := exists_mulVec_eq_smul_of_pos hBT
  rw [mulVec_transpose] at hvB_tr
  have hvu_pos : 0 < v ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hu i)) Finset.univ_nonempty
  have hsr : s = r := by
    have h := dotProduct_mulVec v B u
    rw [hvB_tr, hBu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact mul_right_cancel₀ hvu_pos.ne' h.symm
  have hvB : v ᵥ* B = r • v := hsr ▸ hvB_tr
  have hAB : A * B = B * A := by
    have hcomm := congrArg (Polynomial.aeval A) (mul_comm (Polynomial.X : ℝ[X]) f)
    simpa [map_mul, hBf] using hcomm
  have hBAu : B *ᵥ (A *ᵥ u) = r • (A *ᵥ u) := by
    calc B *ᵥ (A *ᵥ u) = (B * A) *ᵥ u := by rw [mulVec_mulVec]
      _ = (A * B) *ᵥ u := by rw [hAB]
      _ = A *ᵥ (B *ᵥ u) := by rw [← mulVec_mulVec]
      _ = r • (A *ᵥ u) := by rw [hBu, mulVec_smul]
  obtain ⟨μ, hAu⟩ := exists_eq_smul_of_mulVec_eq_smul hB hu hBu hBAu
  have hvB_T : Bᵀ *ᵥ v = r • v := by rwa [mulVec_transpose]
  have hBTv : Bᵀ *ᵥ (Aᵀ *ᵥ v) = r • (Aᵀ *ᵥ v) := by
    calc Bᵀ *ᵥ (Aᵀ *ᵥ v) = (Bᵀ * Aᵀ) *ᵥ v := by rw [mulVec_mulVec]
      _ = (A * B)ᵀ *ᵥ v := by rw [← transpose_mul]
      _ = (B * A)ᵀ *ᵥ v := by rw [hAB]
      _ = (Aᵀ * Bᵀ) *ᵥ v := by rw [transpose_mul]
      _ = Aᵀ *ᵥ (Bᵀ *ᵥ v) := by rw [← mulVec_mulVec]
      _ = r • (Aᵀ *ᵥ v) := by rw [hvB_T, mulVec_smul]
  obtain ⟨μ', hAv_T⟩ := exists_eq_smul_of_mulVec_eq_smul hBT hv hvB_T hBTv
  have hvA' : v ᵥ* A = μ' • v := by rwa [← mulVec_transpose]
  have hμμ' : μ' = μ := by
    have h := dotProduct_mulVec v A u
    rw [hvA', hAu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact mul_right_cancel₀ hvu_pos.ne' h.symm
  have hvA : v ᵥ* A = μ • v := hμμ' ▸ hvA'
  have hfeval : f.eval μ = r := by
    have h1 : B *ᵥ u = f.eval μ • u := hBf ▸ aeval_mulVec_eq_eval_smul hAu f
    rw [hBu] at h1
    have h1i := congrFun h1 i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1i
    exact (mul_right_cancel₀ (hu i₀).ne' h1i).symm
  have hsub_dvd : (Polynomial.X - Polynomial.C μ) ∣ (f - Polynomial.C r) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hfeval, sub_self]
  obtain ⟨g, hg⟩ := hsub_dvd
  have hle_max : Module.End.maxGenEigenspace A.toLin' μ ≤
      Module.End.maxGenEigenspace B.toLin' r := by
    have haeval_B : Polynomial.aeval A.toLin' f = B.toLin' := by
      rw [← hBf]
      exact Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' A f
    have hfac : B.toLin' - r • (1 : Module.End ℝ (n → ℝ)) =
        Polynomial.aeval A.toLin' g * (A.toLin' - μ • 1) := by
      have h1 : B.toLin' - r • (1 : Module.End ℝ (n → ℝ)) =
          Polynomial.aeval A.toLin' (f - Polynomial.C r) := by
        rw [map_sub, haeval_B, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [h1, hg, mul_comm, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
    have hcomm_op : Commute (Polynomial.aeval A.toLin' g) (A.toLin' - μ • 1) := by
      have hlin : A.toLin' - μ • (1 : Module.End ℝ (n → ℝ)) =
          Polynomial.aeval A.toLin' (Polynomial.X - Polynomial.C μ) := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hlin]
      exact Commute.map (mul_comm g (Polynomial.X - Polynomial.C μ)) (Polynomial.aeval A.toLin')
    intro w hw
    rw [Module.End.mem_maxGenEigenspace] at hw ⊢
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, ?_⟩
    rw [hfac, hcomm_op.mul_pow, _root_.mul_apply_eq_comp, hk, map_zero]
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hu i₀).ne'⟩
  have hu_max : u ∈ Module.End.maxGenEigenspace A.toLin' μ :=
    Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (by simpa using hAu))
  have hge_one : 1 ≤ Module.finrank ℝ (Module.End.maxGenEigenspace A.toLin' μ) := by
    have hsp : ℝ ∙ u ≤ Module.End.maxGenEigenspace A.toLin' μ :=
      (Submodule.span_singleton_le_iff_mem u _).mpr hu_max
    simpa [finrank_span_singleton hu_ne] using Submodule.finrank_mono hsp
  have hB_mult : B.charpoly.rootMultiplicity r = 1 :=
    hB_irr.rootMultiplicity_charpoly_eq_one hu hBu
  have hle_one : Module.finrank ℝ (Module.End.maxGenEigenspace A.toLin' μ) ≤ 1 :=
    calc Module.finrank ℝ (Module.End.maxGenEigenspace A.toLin' μ)
        ≤ Module.finrank ℝ (Module.End.maxGenEigenspace B.toLin' r) :=
          Submodule.finrank_mono hle_max
      _ = B.charpoly.rootMultiplicity r := by
          rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.toLin'_apply',
            Matrix.charpoly_mulVecLin]
      _ = 1 := hB_mult
  have hmult : A.charpoly.rootMultiplicity μ = 1 := by
    rw [← Matrix.charpoly_mulVecLin, ← Matrix.toLin'_apply',
      ← LinearMap.finrank_maxGenEigenspace_eq]
    omega
  exact ⟨μ, u, v, hmult, hu, hv, hAu, hvA⟩

/-- **Kirkland–Qiao–Zhan characterization of algebraic positivity**: on a nonempty finite index
type, a real square matrix `A` is algebraically positive if and only if `A` admits a simple real
eigenvalue `μ` with entrywise strictly positive right and left eigenvectors. -/
theorem isAlgebraicallyPositive_iff_exists_simple_eigenvalue_pos_eigenvectors
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} :
    A.IsAlgebraicallyPositive ↔
      ∃ (μ : ℝ) (u v : n → ℝ),
        A.charpoly.rootMultiplicity μ = 1 ∧
          (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ A *ᵥ u = μ • u ∧ v ᵥ* A = μ • v := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  constructor
  · rintro ⟨f, hf⟩
    exact exists_simple_eigenvalue_pos_eigenvectors_of_aeval_pos f rfl hf.apply
  · rintro ⟨μ, u, v, hmult, hu, hv, hAu, hvA⟩
    have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hu i₀).ne'⟩
    have hvu_pos : 0 < v ⬝ᵥ u :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hu i)) Finset.univ_nonempty
    have hu_eig : u ∈ Module.End.eigenspace A.toLin' μ :=
      Module.End.mem_eigenspace_iff.mpr (by simpa using hAu)
    have hfin_ge : 1 ≤ Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) := by
      have hsp : ℝ ∙ u ≤ Module.End.eigenspace A.toLin' μ :=
        (Submodule.span_singleton_le_iff_mem u _).mpr hu_eig
      simpa [finrank_span_singleton hu_ne] using Submodule.finrank_mono hsp
    have hfin_le : Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) ≤ 1 := by
      have h := LinearMap.finrank_eigenspace_le A.toLin' μ
      rwa [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin, hmult] at h
    have hfin_eig : Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) = 1 := by omega
    have heig_span : Module.End.eigenspace A.toLin' μ = ℝ ∙ u := by
      refine (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem u _).mpr hu_eig) ?_).symm
      rw [finrank_span_singleton hu_ne, hfin_eig]
    have hroot : Polynomial.IsRoot A.charpoly μ := by
      rw [← Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero, hmult]
      exact Nat.one_pos
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq_ne_zero : q ≠ 0 := fun h0 ↦ by
      have hcp0 := A.charpoly_monic.ne_zero
      rw [hq, h0, mul_zero] at hcp0
      exact hcp0 rfl
    have hq_eval : q.eval μ ≠ 0 := by
      intro h0
      have hpos : 0 < q.rootMultiplicity μ :=
        (Polynomial.rootMultiplicity_pos hq_ne_zero).mpr h0
      have hmul := Polynomial.rootMultiplicity_mul (x := μ) (hq ▸ A.charpoly_monic.ne_zero)
      rw [← hq, Polynomial.rootMultiplicity_X_sub_C_self, hmult] at hmul
      omega
    set Q : Matrix n n ℝ := Polynomial.aeval A q
    have hAQ : (A - μ • (1 : Matrix n n ℝ)) * Q = 0 := by
      have hfac : Polynomial.aeval A (Polynomial.X - Polynomial.C μ) =
          A - μ • (1 : Matrix n n ℝ) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [← hfac, ← map_mul, ← hq, Matrix.aeval_self_charpoly]
    have hcol (j : n) : ∃ α : ℝ, ∀ i : n, Q i j = α * u i := by
      have hmem : Q *ᵥ Pi.single j (1 : ℝ) ∈ Module.End.eigenspace A.toLin' μ := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', mulVecLin_apply]
        have hzero : (A - μ • (1 : Matrix n n ℝ)) *ᵥ (Q *ᵥ Pi.single j (1 : ℝ)) = 0 := by
          rw [mulVec_mulVec, hAQ, zero_mulVec]
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero
        exact hzero
      rw [heig_span, Submodule.mem_span_singleton] at hmem
      obtain ⟨α, hα⟩ := hmem
      refine ⟨α, fun i ↦ ?_⟩
      have hi := congrFun hα i
      simpa [mulVec_single_one] using hi.symm
    choose α hα using hcol
    have hvQ : v ᵥ* Q = q.eval μ • v := vecMul_aeval_eq_eval_smul hvA q
    have hα_eq (j : n) : α j = q.eval μ * v j / (v ⬝ᵥ u) := by
      have hj := congrFun hvQ j
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
      have hsum : ∑ i, v i * Q i j = α j * (v ⬝ᵥ u) := by
        calc ∑ i, v i * Q i j = ∑ i, α j * (v i * u i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hα j i]; ring
          _ = α j * (v ⬝ᵥ u) := by rw [← Finset.mul_sum]; rfl
      rw [hsum] at hj
      exact (eq_div_iff hvu_pos.ne').mpr hj
    refine ⟨Polynomial.C (q.eval μ) * q, fun i j ↦ ?_⟩
    have haeval_f : Polynomial.aeval A (Polynomial.C (q.eval μ) * q) = q.eval μ • Q := by
      simp [Q, Algebra.algebraMap_eq_smul_one]
    rw [haeval_f, Matrix.smul_apply, smul_eq_mul, hα j i, hα_eq j]
    have hsq : 0 < (q.eval μ) ^ 2 := sq_pos_of_ne_zero hq_eval
    have hentry : q.eval μ * (q.eval μ * v j / (v ⬝ᵥ u) * u i) =
        ((q.eval μ) ^ 2 / (v ⬝ᵥ u)) * (u i * v j) := by ring
    rw [hentry]
    exact mul_pos (div_pos hsq hvu_pos) (mul_pos (hu i) (hv j))

end KirklandQiaoZhan

/-! ### 5. Nonzero Support Digraph and Block Irreducibility -/

section NonzeroDigraph

section Defs

variable {ι R : Type*} [Zero R]

/-- The **nonzero support digraph** of a square matrix `A : Matrix ι ι R`, with an arc `i → j`
whenever `A i j ≠ 0`. -/
def nonzeroDigraph (A : Matrix ι ι R) : Digraph ι where
  Adj i j := A i j ≠ 0

/-- Definitional expansion of `Matrix.nonzeroDigraph`. -/
lemma nonzeroDigraph_def (A : Matrix ι ι R) :
    A.nonzeroDigraph = ⟨fun i j ↦ A i j ≠ 0⟩ :=
  rfl

/-- Adjacency in `A.nonzeroDigraph` is nonvanishing of the corresponding entry `A i j ≠ 0`. -/
@[simp, grind =]
theorem nonzeroDigraph_adj (A : Matrix ι ι R) (i j : ι) :
    A.nonzeroDigraph.Adj i j ↔ A i j ≠ 0 :=
  Iff.rfl

/-- The nonzero support digraph of `Aᵀ` is the converse of `A.nonzeroDigraph`. -/
@[simp]
theorem nonzeroDigraph_transpose (A : Matrix ι ι R) :
    Aᵀ.nonzeroDigraph = A.nonzeroDigraph.reverse :=
  rfl

/-- The nonzero support digraph of the zero matrix is `⊥`. -/
@[simp]
theorem nonzeroDigraph_zero : (0 : Matrix ι ι R).nonzeroDigraph = ⊥ := by
  ext; simp

end Defs

/-- On a nonempty finite index type, strong connectivity of `A.nonzeroDigraph` is equivalent to
block irreducibility `A.IsBlockIrreducible`. -/
theorem isStronglyConnected_nonzeroDigraph_iff_isBlockIrreducible
    {ι R : Type*} [Fintype ι] [Nonempty ι] [Zero R] (A : Matrix ι ι R) :
    A.nonzeroDigraph.IsStronglyConnected ↔ A.IsBlockIrreducible := by
  classical
  constructor
  · intro hsc
    rw [isBlockIrreducible_iff]
    refine ⟨‹Nonempty ι›, fun ⟨s, hs_ne, hs_nu, hzero⟩ ↦ ?_⟩
    let S : Set ι := (s : Set ι)ᶜ
    have hS_ne : S.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro h
      apply hs_nu
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hxS : x ∈ S := hx
      rw [h] at hxS
      exact hxS
    have hS_nu : S ≠ Set.univ := by
      intro h
      obtain ⟨j, hj⟩ := hs_ne
      have hjS : j ∈ S := h ▸ Set.mem_univ j
      exact hjS hj
    obtain ⟨u, hu, v, hv, hadj⟩ := hsc.exists_adj_mem_notMem hS_ne hS_nu
    have hv_s : v ∈ s := by simpa [S] using hv
    exact (nonzeroDigraph_adj A u v).mp hadj (hzero u hu v hv_s)
  · intro hirr
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    intro i j
    let t : Finset ι := Finset.univ.filter fun k ↦ Relation.ReflTransGen A.nonzeroDigraph.Adj i k
    let s : Finset ι := tᶜ
    have hi_t : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ i, .refl⟩
    have hs_nu : s ≠ Finset.univ := fun h ↦ by
      have : i ∈ s := h ▸ Finset.mem_univ i
      simp [s, hi_t] at this
    by_contra hnot
    have hj_s : j ∈ s := by simp [s, t, hnot]
    obtain ⟨u, hu, v, hv, huv⟩ :=
      hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ ⟨j, hj_s⟩ hs_nu
    have hu_t : u ∈ t := by simpa [s] using hu
    have hv_not_t : v ∉ t := by simpa [s] using hv
    have hreach_u : Relation.ReflTransGen A.nonzeroDigraph.Adj i u := (Finset.mem_filter.mp hu_t).2
    have hreach_v : Relation.ReflTransGen A.nonzeroDigraph.Adj i v :=
      hreach_u.tail ((nonzeroDigraph_adj A u v).mpr huv)
    exact hv_not_t (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hreach_v⟩)

private lemma pow_apply_eq_zero_of_block_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] {A : Matrix n n R} {s : Finset n} (hzero : ∀ i ∉ s, ∀ j ∈ s, A i j = 0) :
    ∀ k : ℕ, ∀ i ∉ s, ∀ j ∈ s, (A ^ k) i j = 0
  | 0, i, hi, j, hj => by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hij]
  | k + 1, i, hi, j, hj => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l ∈ s
    · rw [pow_apply_eq_zero_of_block_zero hzero k i hi l hl, zero_mul]
    · rw [hzero l hl j hj, mul_zero]

private lemma aeval_apply_eq_zero_of_block_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {s : Finset n} (hzero : ∀ i ∉ s, ∀ j ∈ s, A i j = 0)
    (f : ℝ[X]) {i j : n} (hi : i ∉ s) (hj : j ∈ s) :
    (Polynomial.aeval A f) i j = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, hp, hq, add_zero]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_apply, smul_eq_mul,
      pow_apply_eq_zero_of_block_zero hzero k i hi j hj, mul_zero]

/-- **Block irreducibility of algebraically positive matrices**: every algebraically positive
real matrix on a nonempty finite index type is block-irreducible. -/
theorem IsAlgebraicallyPositive.isBlockIrreducible {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive) :
    A.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff]
  refine ⟨‹Nonempty n›, fun ⟨s, ⟨j₀, hj₀⟩, hs_nu, hzero⟩ ↦ ?_⟩
  have hex_i : ∃ i₀ : n, i₀ ∉ s := by
    by_contra hall
    push Not at hall
    exact hs_nu (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨f, hf⟩ := hA
  have hpos := hf.apply i₀ j₀
  rw [aeval_apply_eq_zero_of_block_zero hzero f hi₀ hj₀] at hpos
  exact lt_irrefl 0 hpos

/-- Every algebraically positive real matrix on a nonempty finite index type has strongly
connected nonzero support digraph. -/
theorem IsAlgebraicallyPositive.isStronglyConnected_nonzeroDigraph {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsAlgebraicallyPositive) :
    A.nonzeroDigraph.IsStronglyConnected :=
  (isStronglyConnected_nonzeroDigraph_iff_isBlockIrreducible A).mpr hA.isBlockIrreducible

end NonzeroDigraph

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![2, -1], ![-1, 2]]` has strictly
negative off-diagonal entries (hence is neither entrywise positive nor entrywise nonnegative),
yet is algebraically positive via `f = 3 - X` (hence block-irreducible with strongly connected
nonzero support digraph). -/
theorem exists_isAlgebraicallyPositive_neg_offDiag_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsAlgebraicallyPositive ∧ (∀ i j, i ≠ j → A i j < 0) ∧
        ¬ A.IsEntrywisePos ∧ ¬ A.IsEntrywiseNonneg ∧
          A.IsBlockIrreducible ∧ A.nonzeroDigraph.IsStronglyConnected := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hpos : (Polynomial.aeval A (Polynomial.C (3 : ℝ) - Polynomial.X)).IsEntrywisePos := by
    rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hAP : A.IsAlgebraicallyPositive := ⟨Polynomial.C (3 : ℝ) - Polynomial.X, hpos⟩
  have hoff : ∀ i j : Fin 2, i ≠ j → A i j < 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [A]
    · norm_num [A]
    · exact absurd rfl hij
  have hnot_nn : ¬ A.IsEntrywiseNonneg := fun h ↦ by
    have h01 : (0 : ℝ) ≤ -1 := by simpa [A] using h.apply 0 1
    linarith
  have hnot_pos : ¬ A.IsEntrywisePos := fun h ↦ hnot_nn h.nonneg
  exact ⟨A, hAP, hoff, hnot_pos, hnot_nn, hAP.isBlockIrreducible,
    hAP.isStronglyConnected_nonzeroDigraph⟩

/-- Reducible witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![1, 1], ![0, 2]]` is entrywise
nonnegative and block-reducible (witnessed by `{0}`), hence fails to be block-irreducible,
algebraically positive, or strongly connected in `nonzeroDigraph`. -/
theorem exists_isBlockReducible_not_isAlgebraicallyPositive_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsEntrywiseNonneg ∧ B.IsBlockReducible ∧ ¬ B.IsBlockIrreducible ∧
        ¬ B.IsAlgebraicallyPositive ∧ ¬ B.nonzeroDigraph.IsStronglyConnected := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 2]]
  have hnn : B.IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hred : B.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, by decide, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [B]
  have hnot_birr : ¬ B.IsBlockIrreducible := fun h ↦ h.not_isBlockReducible hred
  have hnot_AP : ¬ B.IsAlgebraicallyPositive := fun h ↦ hnot_birr h.isBlockIrreducible
  have hnot_sc : ¬ B.nonzeroDigraph.IsStronglyConnected := by
    rw [isStronglyConnected_nonzeroDigraph_iff_isBlockIrreducible]
    exact hnot_birr
  exact ⟨B, hnn, hred, hnot_birr, hnot_AP, hnot_sc⟩

/-- Sharpness witness for the Horn–Johnson criterion on `Matrix (Fin 2) (Fin 2) ℝ`: for the Jordan
block `J = ![![2, 1], ![0, 2]]` at `μ = 2`, the nonzero eigenvectors `u = ![1, 0]` and `v = ![0, 1]`
satisfy `J *ᵥ u = 2 • u`, `v ᵥ* J = 2 • v`, and `finrank ℝ (eigenspace J.toLin' 2) = 1`, yet
`v ⬝ᵥ u = 0` and `J.charpoly.rootMultiplicity 2 ≠ 1` (in fact `= 2`). -/
theorem exists_finrank_eigenspace_eq_one_dotProduct_zero_twoByTwo :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (μ : ℝ),
      u ≠ 0 ∧ v ≠ 0 ∧ J *ᵥ u = μ • u ∧ v ᵥ* J = μ • v ∧
        Module.finrank ℝ (Module.End.eigenspace J.toLin' μ) = 1 ∧
          v ⬝ᵥ u = 0 ∧ J.charpoly.rootMultiplicity μ ≠ 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 2]]
  let u : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let v : Fin 2 → ℝ := ![(0 : ℝ), 1]
  have hu : u ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [u] at this
  have hv : v ≠ 0 := fun h ↦ by
    have := congrFun h 1
    simp [v] at this
  have hJu : J *ᵥ u = (2 : ℝ) • u := by
    ext i
    fin_cases i <;> simp [J, u, mulVec, dotProduct, Fin.sum_univ_two]
  have hvJ : v ᵥ* J = (2 : ℝ) • v := by
    ext j
    fin_cases j <;> simp [J, v, vecMul, dotProduct, Fin.sum_univ_two]
  have hvu : v ⬝ᵥ u = 0 := by
    simp [u, v, dotProduct, Fin.sum_univ_two]
  have heig_span : Module.End.eigenspace J.toLin' (2 : ℝ) = ℝ ∙ u := by
    refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem u _).mpr
      (Module.End.mem_eigenspace_iff.mpr (by simpa using hJu)))
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', mulVecLin_apply] at hx
    have hx0 := congrFun hx 0
    simp [J, mulVec, dotProduct, Fin.sum_univ_two] at hx0
    have hx1 : x 1 = 0 := by linarith
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [u, hx1]
  have hfin : Module.finrank ℝ (Module.End.eigenspace J.toLin' (2 : ℝ)) = 1 := by
    rw [heig_span, finrank_span_singleton hu]
  have hchar : J.charpoly = (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    have htr : J.trace = 4 := by simp [J, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : J.det = 4 := by rw [Matrix.det_fin_two]; norm_num [J]
    rw [htr, hdet]
    simp only [map_ofNat]
    ring
  have hmult_eq : J.charpoly.rootMultiplicity (2 : ℝ) = 2 := by
    rw [hchar, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hmult_ne : J.charpoly.rootMultiplicity (2 : ℝ) ≠ 1 := by omega
  exact ⟨J, u, v, 2, hu, hv, hJu, hvJ, hfin, hvu, hmult_ne⟩

end Witnesses

end Matrix
