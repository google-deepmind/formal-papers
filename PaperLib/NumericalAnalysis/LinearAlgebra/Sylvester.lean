module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Additive Sylvester Operators, Accretive Algebra, and Dissipative Solvability

This module builds on `PaperLib.LinearAlgebra.Matrix.Kronecker` and
`PaperLib.Analysis.Matrix.NumericalRange` to develop the Fredholm theory of the additive
Sylvester operator $X \mapsto L X + X R^\top$ and unique solvability under accretivity hypotheses:

1. **Additive Sylvester linear operator**: `Matrix.sylvesterAddLinearMap` sending
   $X \mapsto L X + X R^\top$, its bridge to `Matrix.sylvesterMap`, its column-stacking
   vectorization identity via `Matrix.kroneckerSum`, and a 5-way Fredholm `List.TFAE` over any
   field $K$.
2. **Algebraic and Kronecker API for accretive matrices**: reusing the canonical
   `Matrix.IsAccretive` and `Matrix.IsStrictlyAccretive` predicates from
   `PaperLib.Analysis.Matrix.NumericalRange`, we provide real dot-product characterizations,
   cone/transposition/sum closure, implicit time-stepping shift bridges ($I - c A$ and $I + c A$),
   `Matrix.PosDef`/`Matrix.PosSemidef` bridges, injectivity and unique linear-system solvability,
   and Kronecker product and Kronecker sum preservation.
3. **Frobenius energy identity and accretive Sylvester solvability**: the Frobenius energy
   decomposition for $X \mapsto L X + X R^\top$, injectivity/bijectivity/unique solvability and
   bundled linear equivalences when one factor is strictly accretive and the other is accretive,
   symmetric `PosDef`/`PosSemidef` corollaries, and the implicit Euler / BDF dissipative Sylvester
   corollary.
4. **Concrete `[Nontrivial]` witnesses on `Fin 2`**: explicit positive unique-solvability witness
   with closed-form solution $X = \frac{1}{3} F$ for $L = 2 I$, $R = I$, and negative sharpness
   witnesses for $L = I$, $R = -I$.

## Main declarations

* `Matrix.sylvesterAddLinearMap`, `Matrix.sylvesterAddLinearMap_def`,
  `Matrix.sylvesterAddLinearMap_apply`, `Matrix.sylvesterAddLinearMap_eq_sylvesterMap`,
  `Matrix.vec_sylvesterAddLinearMap`, `Matrix.conj_vecLinearEquiv_sylvesterAddLinearMap`,
  `Matrix.sylvesterAddLinearMap_bijective_tfae`: additive Sylvester operator, Kronecker-sum
  vectorization, and 5-way Fredholm equivalence over fields.
* `Matrix.isAccretive_real_iff_dotProduct`, `Matrix.isStrictlyAccretive_real_iff_dotProduct`,
  `Matrix.isAccretive_zero`, `Matrix.isAccretive_one`, `Matrix.isStrictlyAccretive_one`,
  `Matrix.IsAccretive.add`, `Matrix.IsAccretive.smul`,
  `Matrix.IsStrictlyAccretive.add_isAccretive`, `Matrix.IsAccretive.add_isStrictlyAccretive`,
  `Matrix.IsStrictlyAccretive.smul`, `Matrix.IsAccretive.transpose`,
  `Matrix.IsStrictlyAccretive.transpose`, `Matrix.IsAccretive.sum`,
  `Matrix.isStrictlyAccretive_one_sub_smul`, `Matrix.isStrictlyAccretive_one_add_smul`,
  `Matrix.PosDef.isStrictlyAccretive`, `Matrix.PosSemidef.isAccretive`,
  `Matrix.IsStrictlyAccretive.mulVec_injective`, `Matrix.IsStrictlyAccretive.existsUnique_mulVec`,
  `Matrix.isAccretive_kronecker_one`, `Matrix.isAccretive_one_kronecker`,
  `Matrix.isStrictlyAccretive_kronecker_one`, `Matrix.isStrictlyAccretive_one_kronecker`,
  `Matrix.isStrictlyAccretive_kroneckerSum_of_left`,
  `Matrix.isStrictlyAccretive_kroneckerSum_of_right`: algebraic, `PosDef`, invertibility, and
  Kronecker calculus for accretive matrices.
* `Matrix.sum_mul_sylvesterAddLinearMap`,
  `Matrix.sylvesterAddLinearMap_injective_of_isStrictlyAccretive_left`,
  `Matrix.sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_left`,
  `Matrix.existsUnique_sylvesterAdd_of_isStrictlyAccretive_left`,
  `Matrix.sylvesterAddLinearMap_injective_of_isStrictlyAccretive_right`,
  `Matrix.sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_right`,
  `Matrix.existsUnique_sylvesterAdd_of_isStrictlyAccretive_right`,
  `Matrix.sylvesterAddEquivOfIsStrictlyAccretiveLeft`,
  `Matrix.sylvesterAddEquivOfIsStrictlyAccretiveRight`,
  `Matrix.existsUnique_sylvesterAdd_of_posDef_left`,
  `Matrix.existsUnique_sylvesterAdd_of_posDef_right`,
  `Matrix.existsUnique_sylvesterAdd_one_sub_smul`: Frobenius energy identity and accretive,
  positive-definite, and implicit dissipative Sylvester solvability.
* `Matrix.existsUnique_sylvesterAdd_two_one_fin_two`,
  `Matrix.not_injective_sylvesterAddLinearMap_one_neg_one_fin_two`,
  `Matrix.not_isAccretive_neg_one_fin_two`,
  `Matrix.exists_sylvesterAdd_fin_two_witnesses`: positive and negative witnesses on `Fin 2`.

## References

* Behzad Ghahremani, Hessam Babaee, *Implicit Tensor-Train Cross Integration of High-Dimensional
  Nonlinear PDEs via Fiber-Dependency Elimination*, arXiv:2607.23814 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Additive Sylvester linear operator and Fredholm equivalence -/

section SylvesterAddSemiring

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- The additive Sylvester linear operator `X ↦ L * X + X * R_matᵀ` on `Matrix m n R` over a
commutative semiring `R`. -/
def sylvesterAddLinearMap (L : Matrix m m R) (R_mat : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R L + mulRightLinearMap m R R_matᵀ

/-- Definitional expansion of `Matrix.sylvesterAddLinearMap`. -/
theorem sylvesterAddLinearMap_def (L : Matrix m m R) (R_mat : Matrix n n R) :
    sylvesterAddLinearMap L R_mat = mulLeftLinearMap n R L + mulRightLinearMap m R R_matᵀ := by
  rfl

/-- Applying `Matrix.sylvesterAddLinearMap L R_mat` to `X` yields `L * X + X * R_matᵀ`. -/
@[simp, grind =]
theorem sylvesterAddLinearMap_apply (L : Matrix m m R) (R_mat : Matrix n n R)
    (X : Matrix m n R) :
    sylvesterAddLinearMap L R_mat X = L * X + X * R_matᵀ := by
  simp [sylvesterAddLinearMap_def]

/-- Vectorization identity for `Matrix.sylvesterAddLinearMap`: column-stacking
`L * X + X * R_matᵀ` equals multiplication by `kroneckerSum R_mat L`. -/
theorem vec_sylvesterAddLinearMap [DecidableEq m] [DecidableEq n]
    (L : Matrix m m R) (R_mat : Matrix n n R) (X : Matrix m n R) :
    (sylvesterAddLinearMap L R_mat X).vec = kroneckerSum R_mat L *ᵥ X.vec := by
  rw [sylvesterAddLinearMap_apply]
  exact vec_add_mul_transpose_eq_kroneckerSum_mulVec L R_mat X

/-- Conjugating `Matrix.sylvesterAddLinearMap L R_mat` by `Matrix.vecLinearEquiv R m n` yields
`mulVecLin (kroneckerSum R_mat L)`. -/
theorem conj_vecLinearEquiv_sylvesterAddLinearMap [DecidableEq m] [DecidableEq n]
    (L : Matrix m m R) (R_mat : Matrix n n R) :
    (vecLinearEquiv (m := m) (n := n) R).conj (sylvesterAddLinearMap L R_mat) =
      (kroneckerSum R_mat L).mulVecLin := by
  apply LinearMap.ext; intro v
  rw [LinearEquiv.conj_apply_apply, vecLinearEquiv_apply, vec_sylvesterAddLinearMap,
    mulVecLin_apply, vec_vecLinearEquiv_symm]

end SylvesterAddSemiring

section SylvesterAddCommRing

variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- Bridge between `Matrix.sylvesterAddLinearMap` and `Matrix.sylvesterMap` over a commutative ring:
`sylvesterAddLinearMap L R_mat = sylvesterMap L (-R_matᵀ)`. -/
theorem sylvesterAddLinearMap_eq_sylvesterMap (L : Matrix m m R) (R_mat : Matrix n n R) :
    sylvesterAddLinearMap L R_mat = sylvesterMap L (-R_matᵀ) := by
  ext X i j
  simp [sub_eq_add_neg]

end SylvesterAddCommRing

section SylvesterAddFredholm

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- Five-way Fredholm equivalence for `Matrix.sylvesterAddLinearMap L R_mat` over any field `K`,
relating bijectivity, injectivity, surjectivity, trivial kernel, and invertibility of
`(kroneckerSum R_mat L).det`. -/
theorem sylvesterAddLinearMap_bijective_tfae [DecidableEq m] [DecidableEq n]
    (L : Matrix m m K) (R_mat : Matrix n n K) :
    List.TFAE
      [Function.Bijective (sylvesterAddLinearMap L R_mat),
       Function.Injective (sylvesterAddLinearMap L R_mat),
       Function.Surjective (sylvesterAddLinearMap L R_mat),
       ∀ X : Matrix m n K, L * X + X * R_matᵀ = 0 → X = 0,
       IsUnit (kroneckerSum R_mat L).det] := by
  let e : Matrix m n K ≃ₗ[K] (n × m → K) := vecLinearEquiv K
  have hconj : e.conj (sylvesterAddLinearMap L R_mat) = (kroneckerSum R_mat L).mulVecLin :=
    conj_vecLinearEquiv_sylvesterAddLinearMap L R_mat
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 2 → 3 := fun h ↦ LinearMap.injective_iff_surjective.mp h
  tfae_have 3 → 1 := fun h ↦ ⟨LinearMap.injective_iff_surjective.mpr h, h⟩
  tfae_have 2 ↔ 4 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    simp [LinearMap.mem_ker]
  tfae_have 2 ↔ 5 := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← hconj]
    constructor
    · intro hinj u v huv
      have h' : sylvesterAddLinearMap L R_mat (e.symm u) =
          sylvesterAddLinearMap L R_mat (e.symm v) :=
        e.injective (by simpa [LinearEquiv.conj_apply_apply] using huv)
      exact e.symm.injective (hinj h')
    · intro hinj X Y hXY
      have h' : e.conj (sylvesterAddLinearMap L R_mat) (e X) =
          e.conj (sylvesterAddLinearMap L R_mat) (e Y) := by
        simp [LinearEquiv.conj_apply_apply, hXY]
      exact e.injective (hinj h')
  tfae_finish

end SylvesterAddFredholm

/-! ### 2. Real accretive and strictly accretive matrix calculus -/

section AccretiveCalculus

variable {m n : Type*} [Fintype m]

private lemma dotProduct_transpose_mulVec_self (A : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma dotProduct_kronecker_one_mulVec [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (w : m × n → ℝ) :
    w ⬝ᵥ ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ w) =
      ∑ j : n, (fun i : m ↦ w (i, j)) ⬝ᵥ (A *ᵥ fun i : m ↦ w (i, j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

variable [DecidableEq m]

/-- Real dot-product characterization: `Matrix.IsAccretive A` holds iff `0 ≤ v ⬝ᵥ A *ᵥ v`
for all `v : m → ℝ`. -/
theorem isAccretive_real_iff_dotProduct {A : Matrix m m ℝ} :
    A.IsAccretive ↔ ∀ v : m → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  simpa using (isAccretive_iff_dotProduct (A := A))

/-- Over `ℝ`, `Matrix.IsStrictlyAccretive A` holds iff `0 < v ⬝ᵥ A *ᵥ v` for all nonzero
`v : m → ℝ`. -/
theorem isStrictlyAccretive_real_iff_dotProduct {A : Matrix m m ℝ} :
    A.IsStrictlyAccretive ↔ ∀ v : m → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v) := by
  simpa using (isStrictlyAccretive_iff_dotProduct (A := A))

/-- The zero matrix is accretive over any `RCLike` scalar field. -/
theorem isAccretive_zero {𝕜 : Type*} [RCLike 𝕜] : (0 : Matrix m m 𝕜).IsAccretive := by
  rw [isAccretive_iff_dotProduct]
  intro v; simp

/-- The identity matrix is accretive over any `RCLike` scalar field. -/
theorem isAccretive_one {𝕜 : Type*} [RCLike 𝕜] : (1 : Matrix m m 𝕜).IsAccretive := by
  rw [isAccretive_iff_dotProduct]
  intro v
  rw [one_mulVec, dotProduct, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]

/-- The identity matrix is strictly accretive over any `RCLike` scalar field. -/
theorem isStrictlyAccretive_one {𝕜 : Type*} [RCLike 𝕜] :
    (1 : Matrix m m 𝕜).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff]
  intro x hx
  rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
  simpa using sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- The sum of two accretive matrices is accretive. -/
theorem IsAccretive.add {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix m m 𝕜}
    (hA : A.IsAccretive) (hB : B.IsAccretive) : (A + B).IsAccretive := by
  rw [isAccretive_iff_dotProduct] at hA hB ⊢
  intro v
  rw [add_mulVec, dotProduct_add, map_add]
  exact add_nonneg (hA v) (hB v)

/-- A nonnegative real scalar multiple of an accretive real matrix is accretive. -/
theorem IsAccretive.smul {A : Matrix m m ℝ} (hA : A.IsAccretive) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsAccretive := by
  rw [isAccretive_real_iff_dotProduct] at hA ⊢
  intro v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hA v)

/-- The sum of a strictly accretive matrix and an accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.add_isAccretive {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix m m 𝕜}
    (hA : A.IsStrictlyAccretive) (hB : B.IsAccretive) : (A + B).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_dotProduct] at hA ⊢
  rw [isAccretive_iff_dotProduct] at hB
  intro v hv
  rw [add_mulVec, dotProduct_add, map_add]
  exact add_pos_of_pos_of_nonneg (hA v hv) (hB v)

/-- The sum of an accretive matrix and a strictly accretive matrix is strictly accretive. -/
theorem IsAccretive.add_isStrictlyAccretive {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix m m 𝕜}
    (hA : A.IsAccretive) (hB : B.IsStrictlyAccretive) : (A + B).IsStrictlyAccretive :=
  add_comm A B ▸ hB.add_isAccretive hA

/-- A positive real scalar multiple of a strictly accretive real matrix is strictly accretive. -/
theorem IsStrictlyAccretive.smul {A : Matrix m m ℝ} (hA : A.IsStrictlyAccretive) {c : ℝ}
    (hc : 0 < c) : (c • A).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct] at hA ⊢
  intro v hv
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hA v hv)

/-- The transpose of a real accretive matrix is accretive. -/
theorem IsAccretive.transpose {A : Matrix m m ℝ} (hA : A.IsAccretive) : Aᵀ.IsAccretive := by
  rw [isAccretive_real_iff_dotProduct] at hA ⊢
  intro v
  rw [dotProduct_transpose_mulVec_self]
  exact hA v

/-- The transpose of a real strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.transpose {A : Matrix m m ℝ} (hA : A.IsStrictlyAccretive) :
    Aᵀ.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct] at hA ⊢
  intro v hv
  rw [dotProduct_transpose_mulVec_self]
  exact hA v hv

/-- A finite sum of accretive matrices is accretive. -/
theorem IsAccretive.sum {𝕜 ι : Type*} [RCLike 𝕜] {s : Finset ι} {A : ι → Matrix m m 𝕜}
    (hA : ∀ i ∈ s, (A i).IsAccretive) : (∑ i ∈ s, A i).IsAccretive := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Implicit time-stepping shift bridge: if `0 ≤ c` and `-A` is accretive, then `1 - c • A` is
strictly accretive. -/
theorem isStrictlyAccretive_one_sub_smul {A : Matrix m m ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : (-A).IsAccretive) : (1 - c • A).IsStrictlyAccretive := by
  have heq : (1 : Matrix m m ℝ) - c • A = 1 + c • (-A) := by
    rw [smul_neg, sub_eq_add_neg]
  rw [heq]
  exact isStrictlyAccretive_one.add_isAccretive (hA.smul hc)

/-- Implicit time-stepping shift bridge: if `0 ≤ c` and `A` is accretive, then `1 + c • A` is
strictly accretive. -/
theorem isStrictlyAccretive_one_add_smul {A : Matrix m m ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : A.IsAccretive) : (1 + c • A).IsStrictlyAccretive :=
  isStrictlyAccretive_one.add_isAccretive (hA.smul hc)

/-- Every real positive-definite matrix is strictly accretive. -/
theorem PosDef.isStrictlyAccretive {A : Matrix m m ℝ} (hA : A.PosDef) :
    A.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct]
  intro v hv
  simpa using hA.dotProduct_mulVec_pos hv

/-- Every real positive-semidefinite matrix is accretive. -/
theorem PosSemidef.isAccretive {A : Matrix m m ℝ} (hA : A.PosSemidef) : A.IsAccretive := by
  rw [isAccretive_real_iff_dotProduct]
  intro v
  simpa using hA.dotProduct_mulVec_nonneg v

/-- Matrix-vector multiplication by a strictly accretive matrix is injective. -/
theorem IsStrictlyAccretive.mulVec_injective {𝕜 : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsStrictlyAccretive) : Function.Injective A.mulVec :=
  mulVec_injective_iff_isUnit.mpr hA.isUnit

/-- Every strictly accretive matrix defines a uniquely solvable linear system `A *ᵥ x = b`. -/
theorem IsStrictlyAccretive.existsUnique_mulVec {𝕜 : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsStrictlyAccretive) (b : m → 𝕜) : ∃! x : m → 𝕜, A *ᵥ x = b :=
  Function.Bijective.existsUnique
    ⟨hA.mulVec_injective, mulVec_surjective_iff_isUnit.mpr hA.isUnit⟩ b

/-- If `A : Matrix m m ℝ` is accretive, then `A ⊗ₖ 1` is accretive on `m × n`. -/
theorem isAccretive_kronecker_one [Fintype n] [DecidableEq n] {A : Matrix m m ℝ}
    (hA : A.IsAccretive) : (A ⊗ₖ (1 : Matrix n n ℝ)).IsAccretive := by
  rw [isAccretive_real_iff_dotProduct] at hA ⊢
  intro w
  rw [dotProduct_kronecker_one_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ hA (fun i ↦ w (i, j))

/-- If `B : Matrix n n ℝ` is accretive, then `1 ⊗ₖ B` is accretive on `m × n`. -/
theorem isAccretive_one_kronecker [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsAccretive) : ((1 : Matrix m m ℝ) ⊗ₖ B).IsAccretive := by
  rw [isAccretive_real_iff_dotProduct] at hB ⊢
  intro w
  rw [dotProduct_one_kronecker_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ hB (fun j ↦ w (i, j))

/-- If `A : Matrix m m ℝ` is strictly accretive, then `A ⊗ₖ 1` is strictly accretive
on `m × n`. -/
theorem isStrictlyAccretive_kronecker_one [Fintype n] [DecidableEq n] {A : Matrix m m ℝ}
    (hA : A.IsStrictlyAccretive) : (A ⊗ₖ (1 : Matrix n n ℝ)).IsStrictlyAccretive := by
  have hA_acc := isAccretive_real_iff_dotProduct.mp hA.isAccretive
  rw [isStrictlyAccretive_real_iff_dotProduct] at hA ⊢
  intro w hw
  rw [dotProduct_kronecker_one_mulVec]
  have ⟨⟨i₀, j₀⟩, hij₀⟩ : ∃ p : m × n, w p ≠ 0 := Function.ne_iff.mp hw
  have hcol_ne : (fun i : m ↦ w (i, j₀)) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
  exact Finset.sum_pos' (fun j _ ↦ hA_acc (fun i ↦ w (i, j)))
    ⟨j₀, Finset.mem_univ j₀, hA _ hcol_ne⟩

/-- If `B : Matrix n n ℝ` is strictly accretive, then `1 ⊗ₖ B` is strictly accretive
on `m × n`. -/
theorem isStrictlyAccretive_one_kronecker [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsStrictlyAccretive) : ((1 : Matrix m m ℝ) ⊗ₖ B).IsStrictlyAccretive := by
  have hB_acc := isAccretive_real_iff_dotProduct.mp hB.isAccretive
  rw [isStrictlyAccretive_real_iff_dotProduct] at hB ⊢
  intro w hw
  rw [dotProduct_one_kronecker_mulVec]
  have ⟨⟨i₀, j₀⟩, hij₀⟩ : ∃ p : m × n, w p ≠ 0 := Function.ne_iff.mp hw
  have hrow_ne : (fun j : n ↦ w (i₀, j)) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
  exact Finset.sum_pos' (fun i _ ↦ hB_acc (fun j ↦ w (i, j)))
    ⟨i₀, Finset.mem_univ i₀, hB _ hrow_ne⟩

/-- If `A` is strictly accretive and `B` is accretive over `ℝ`, then `kroneckerSum A B` is
strictly accretive. -/
theorem isStrictlyAccretive_kroneckerSum_of_left [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsAccretive) :
    (kroneckerSum A B).IsStrictlyAccretive := by
  rw [kroneckerSum_def]
  exact (isStrictlyAccretive_kronecker_one hA).add_isAccretive (isAccretive_one_kronecker hB)

/-- If `A` is accretive and `B` is strictly accretive over `ℝ`, then `kroneckerSum A B` is
strictly accretive. -/
theorem isStrictlyAccretive_kroneckerSum_of_right [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsAccretive) (hB : B.IsStrictlyAccretive) :
    (kroneckerSum A B).IsStrictlyAccretive := by
  rw [kroneckerSum_def]
  exact (isAccretive_kronecker_one hA).add_isStrictlyAccretive
    (isStrictlyAccretive_one_kronecker hB)

end AccretiveCalculus

/-! ### 3. Frobenius energy identity and accretive Sylvester unique solvability -/

section AccretiveSylvester

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Frobenius energy identity** for the additive Sylvester operator `X ↦ L * X + X * R_matᵀ`:
the entrywise inner product `∑ i, ∑ j, X i j * (L * X + X * R_matᵀ) i j` splits as the sum of
columnwise `L`-energies plus rowwise `R_mat`-energies. -/
theorem sum_mul_sylvesterAddLinearMap {R : Type*} [CommSemiring R]
    (L : Matrix m m R) (R_mat : Matrix n n R) (X : Matrix m n R) :
    ∑ i : m, ∑ j : n, X i j * (L * X + X * R_matᵀ) i j =
      (∑ j : n, (fun i : m ↦ X i j) ⬝ᵥ (L *ᵥ fun i : m ↦ X i j)) +
        (∑ i : m, (fun j : n ↦ X i j) ⬝ᵥ (R_mat *ᵥ fun j : n ↦ X i j)) := by
  have hsplit :
      ∑ i : m, ∑ j : n, X i j * (L * X + X * R_matᵀ) i j =
        (∑ i : m, ∑ j : n, X i j * (L * X) i j) +
          (∑ i : m, ∑ j : n, X i j * (X * R_matᵀ) i j) := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct, mulVec, Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

section DecidableAccretive

variable [DecidableEq m] [DecidableEq n]

/-- If `L` is strictly accretive and `R_mat` is accretive over `ℝ`, then
`sylvesterAddLinearMap L R_mat` is injective. -/
theorem sylvesterAddLinearMap_injective_of_isStrictlyAccretive_left
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) :
    Function.Injective (sylvesterAddLinearMap L R_mat) := by
  refine ((sylvesterAddLinearMap_bijective_tfae L R_mat).out 2 4).mpr fun X hX ↦ ?_
  by_contra hX0
  have ⟨i₀, j₀, hij₀⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX0 (Matrix.ext hall)
  have hcol_ne : (fun i : m ↦ X i j₀) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
  have hL_pos : 0 < ∑ j : n, (fun i : m ↦ X i j) ⬝ᵥ (L *ᵥ fun i : m ↦ X i j) :=
    Finset.sum_pos'
      (fun j _ ↦ isAccretive_real_iff_dotProduct.mp hL.isAccretive _)
      ⟨j₀, Finset.mem_univ j₀, isStrictlyAccretive_real_iff_dotProduct.mp hL _ hcol_ne⟩
  have hR_nonneg : 0 ≤ ∑ i : m, (fun j : n ↦ X i j) ⬝ᵥ (R_mat *ᵥ fun j : n ↦ X i j) :=
    Finset.sum_nonneg fun i _ ↦ isAccretive_real_iff_dotProduct.mp hR _
  have henergy := sum_mul_sylvesterAddLinearMap L R_mat X
  rw [hX] at henergy
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at henergy
  linarith

/-- If `L` is strictly accretive and `R_mat` is accretive over `ℝ`, then
`sylvesterAddLinearMap L R_mat` is bijective. -/
theorem sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_left
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) :
    Function.Bijective (sylvesterAddLinearMap L R_mat) :=
  ((sylvesterAddLinearMap_bijective_tfae L R_mat).out 1 2).mpr
    (sylvesterAddLinearMap_injective_of_isStrictlyAccretive_left hL hR)

/-- Unique solvability of `L * X + X * R_matᵀ = F` when `L` is strictly accretive and `R_mat` is
accretive over `ℝ`. -/
theorem existsUnique_sylvesterAdd_of_isStrictlyAccretive_left
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) (F : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, L * X + X * R_matᵀ = F := by
  simpa only [← sylvesterAddLinearMap_apply] using
    (sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_left hL hR).existsUnique F

/-- If `L` is accretive and `R_mat` is strictly accretive over `ℝ`, then
`sylvesterAddLinearMap L R_mat` is injective. -/
theorem sylvesterAddLinearMap_injective_of_isStrictlyAccretive_right
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) :
    Function.Injective (sylvesterAddLinearMap L R_mat) := by
  refine ((sylvesterAddLinearMap_bijective_tfae L R_mat).out 2 4).mpr fun X hX ↦ ?_
  by_contra hX0
  have ⟨i₀, j₀, hij₀⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX0 (Matrix.ext hall)
  have hrow_ne : (fun j : n ↦ X i₀ j) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
  have hL_nonneg : 0 ≤ ∑ j : n, (fun i : m ↦ X i j) ⬝ᵥ (L *ᵥ fun i : m ↦ X i j) :=
    Finset.sum_nonneg fun j _ ↦ isAccretive_real_iff_dotProduct.mp hL _
  have hR_pos : 0 < ∑ i : m, (fun j : n ↦ X i j) ⬝ᵥ (R_mat *ᵥ fun j : n ↦ X i j) :=
    Finset.sum_pos'
      (fun i _ ↦ isAccretive_real_iff_dotProduct.mp hR.isAccretive _)
      ⟨i₀, Finset.mem_univ i₀, isStrictlyAccretive_real_iff_dotProduct.mp hR _ hrow_ne⟩
  have henergy := sum_mul_sylvesterAddLinearMap L R_mat X
  rw [hX] at henergy
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at henergy
  linarith

/-- If `L` is accretive and `R_mat` is strictly accretive over `ℝ`, then
`sylvesterAddLinearMap L R_mat` is bijective. -/
theorem sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_right
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) :
    Function.Bijective (sylvesterAddLinearMap L R_mat) :=
  ((sylvesterAddLinearMap_bijective_tfae L R_mat).out 1 2).mpr
    (sylvesterAddLinearMap_injective_of_isStrictlyAccretive_right hL hR)

/-- Unique solvability of `L * X + X * R_matᵀ = F` when `L` is accretive and `R_mat` is strictly
accretive over `ℝ`. -/
theorem existsUnique_sylvesterAdd_of_isStrictlyAccretive_right
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) (F : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, L * X + X * R_matᵀ = F := by
  simpa only [← sylvesterAddLinearMap_apply] using
    (sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_right hL hR).existsUnique F

/-- Bundled `ℝ`-linear equivalence for `X ↦ L * X + X * R_matᵀ` when `L` is strictly accretive
and `R_mat` is accretive. -/
noncomputable def sylvesterAddEquivOfIsStrictlyAccretiveLeft
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) :
    Matrix m n ℝ ≃ₗ[ℝ] Matrix m n ℝ :=
  LinearEquiv.ofBijective (sylvesterAddLinearMap L R_mat)
    (sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_left hL hR)

/-- Definitional expansion of the underlying linear map of
`Matrix.sylvesterAddEquivOfIsStrictlyAccretiveLeft`. -/
theorem sylvesterAddEquivOfIsStrictlyAccretiveLeft_def
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) :
    (sylvesterAddEquivOfIsStrictlyAccretiveLeft hL hR).toLinearMap =
      sylvesterAddLinearMap L R_mat := by rfl

/-- Evaluation of `Matrix.sylvesterAddEquivOfIsStrictlyAccretiveLeft` sends `X` to
`L * X + X * R_matᵀ`. -/
@[simp, grind =]
theorem sylvesterAddEquivOfIsStrictlyAccretiveLeft_apply
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsStrictlyAccretive) (hR : R_mat.IsAccretive) (X : Matrix m n ℝ) :
    sylvesterAddEquivOfIsStrictlyAccretiveLeft hL hR X = L * X + X * R_matᵀ :=
  sylvesterAddLinearMap_apply L R_mat X

/-- Bundled `ℝ`-linear equivalence for `X ↦ L * X + X * R_matᵀ` when `L` is accretive and
`R_mat` is strictly accretive. -/
noncomputable def sylvesterAddEquivOfIsStrictlyAccretiveRight
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) :
    Matrix m n ℝ ≃ₗ[ℝ] Matrix m n ℝ :=
  LinearEquiv.ofBijective (sylvesterAddLinearMap L R_mat)
    (sylvesterAddLinearMap_bijective_of_isStrictlyAccretive_right hL hR)

/-- Definitional expansion of the underlying linear map of
`Matrix.sylvesterAddEquivOfIsStrictlyAccretiveRight`. -/
theorem sylvesterAddEquivOfIsStrictlyAccretiveRight_def
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) :
    (sylvesterAddEquivOfIsStrictlyAccretiveRight hL hR).toLinearMap =
      sylvesterAddLinearMap L R_mat := by rfl

/-- Evaluation of `Matrix.sylvesterAddEquivOfIsStrictlyAccretiveRight` sends `X` to
`L * X + X * R_matᵀ`. -/
@[simp, grind =]
theorem sylvesterAddEquivOfIsStrictlyAccretiveRight_apply
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.IsAccretive) (hR : R_mat.IsStrictlyAccretive) (X : Matrix m n ℝ) :
    sylvesterAddEquivOfIsStrictlyAccretiveRight hL hR X = L * X + X * R_matᵀ :=
  sylvesterAddLinearMap_apply L R_mat X

/-- Implicit Euler / BDF dissipative Sylvester corollary: if `0 ≤ c` and both `-A_L` and `-A_R`
are accretive over `ℝ`, then for every `F : Matrix m n ℝ` there is a unique `X` solving
`(1 - c • A_L) * X + X * (-(c • A_R))ᵀ = F`. -/
theorem existsUnique_sylvesterAdd_one_sub_smul
    {A_L : Matrix m m ℝ} {A_R : Matrix n n ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hL : (-A_L).IsAccretive) (hR : (-A_R).IsAccretive) (F : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, (1 - c • A_L) * X + X * (-(c • A_R))ᵀ = F := by
  have hR' : (-(c • A_R)).IsAccretive := by
    simpa [smul_neg] using hR.smul hc
  exact existsUnique_sylvesterAdd_of_isStrictlyAccretive_left
    (isStrictlyAccretive_one_sub_smul hc hL) hR' F

end DecidableAccretive

/-- Symmetric positive-definite corollary: if `L` is positive definite and `R_mat` is positive
semidefinite over `ℝ`, then `L * X + X * R_matᵀ = F` has a unique solution. -/
theorem existsUnique_sylvesterAdd_of_posDef_left
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.PosDef) (hR : R_mat.PosSemidef) (F : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, L * X + X * R_matᵀ = F := by
  classical
  exact existsUnique_sylvesterAdd_of_isStrictlyAccretive_left
    hL.isStrictlyAccretive hR.isAccretive F

/-- Symmetric positive-definite corollary: if `L` is positive semidefinite and `R_mat` is positive
definite over `ℝ`, then `L * X + X * R_matᵀ = F` has a unique solution. -/
theorem existsUnique_sylvesterAdd_of_posDef_right
    {L : Matrix m m ℝ} {R_mat : Matrix n n ℝ}
    (hL : L.PosSemidef) (hR : R_mat.PosDef) (F : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, L * X + X * R_matᵀ = F := by
  classical
  exact existsUnique_sylvesterAdd_of_isStrictlyAccretive_right
    hL.isAccretive hR.isStrictlyAccretive F

end AccretiveSylvester

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: for `L = (2 : ℝ) • 1` and `R_mat = 1`, the additive Sylvester
equation `L * X + X * R_matᵀ = F` has the unique solution `X = (1 / 3 : ℝ) • F`. -/
theorem existsUnique_sylvesterAdd_two_one_fin_two (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃! X : Matrix (Fin 2) (Fin 2) ℝ,
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * X +
        X * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = F) ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 / 3 : ℝ) • F) +
        ((1 / 3 : ℝ) • F) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = F := by
  have hL : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsStrictlyAccretive :=
    (isStrictlyAccretive_one_fin_two (𝕜 := ℝ)).smul zero_lt_two
  have hR : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsAccretive :=
    (isStrictlyAccretive_one_fin_two (𝕜 := ℝ)).isAccretive
  refine ⟨existsUnique_sylvesterAdd_of_isStrictlyAccretive_left hL hR F, ?_⟩
  ext i j
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Negative injectivity witness on `Fin 2`: `sylvesterAddLinearMap 1 (-1)` is not injective,
since `(1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0` lies in its kernel. -/
theorem not_injective_sylvesterAddLinearMap_one_neg_one_fin_two :
    ¬ Function.Injective
      (sylvesterAddLinearMap
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hinj
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := hinj (by simp)
  have hval : (1 : ℝ) = 0 := by simpa using congr_fun₂ h10 (0 : Fin 2) (0 : Fin 2)
  exact one_ne_zero hval

/-- Negative accretivity witness on `Fin 2`: `(-1 : Matrix (Fin 2) (Fin 2) ℝ)` is not
accretive. -/
theorem not_isAccretive_neg_one_fin_two :
    ¬ (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsAccretive := by
  rw [isAccretive_real_iff_dotProduct]
  intro h
  have hv := h (Pi.single 0 1)
  simp [dotProduct] at hv
  linarith

/-- Combined positive and negative non-vacuity and sharpness witnesses for accretive additive
Sylvester solvability on the nontrivial carrier `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_sylvesterAdd_fin_two_witnesses :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∃ L R_mat : Matrix (Fin 2) (Fin 2) ℝ,
        L.IsStrictlyAccretive ∧ R_mat.IsAccretive ∧
          ∀ F : Matrix (Fin 2) (Fin 2) ℝ, ∃! X, L * X + X * R_matᵀ = F) ∧
      (∃ L R_mat : Matrix (Fin 2) (Fin 2) ℝ,
        L.IsStrictlyAccretive ∧ ¬ R_mat.IsAccretive ∧
          ¬ Function.Injective (sylvesterAddLinearMap L R_mat)) := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦
      zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsStrictlyAccretive :=
    isStrictlyAccretive_one_fin_two (𝕜 := ℝ)
  exact ⟨hnt,
    ⟨(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1, h1.smul zero_lt_two, h1.isAccretive,
      fun F ↦ (existsUnique_sylvesterAdd_two_one_fin_two F).1⟩,
    ⟨1, -1, h1, not_isAccretive_neg_one_fin_two,
      not_injective_sylvesterAddLinearMap_one_neg_one_fin_two⟩⟩

end Witnesses

end Matrix
