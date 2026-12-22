module

public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Frobenius-Orthonormal Matrix Patterns, Kronecker Synthesis, and Lateral-Slice Isometries

This module develops the Frobenius Hilbert geometry of multi-mode Kronecker operators
`Matrix.modeKronOp`, Frobenius-orthonormal matrix pattern families `Matrix.IsFrobOrthonormal` and
normalized disjoint-support indicator patterns `Matrix.normIndicator`, pattern-indexed Kronecker
synthesis `Matrix.patternKronSum` and scalar combinations `Matrix.patternScalarSum`, orthogonal
least-squares contraction recovery via `Matrix.kroneckerRightContract`, and coordinate-tensor
lateral-slice isometry bridges at order `3` and general multilevel order `L + 2`.

## Main declarations

* `Matrix.frobenius_inner_modeKronOp`, `Matrix.frobenius_norm_sq_modeKronOp`,
  `Matrix.frobenius_norm_modeKronOp`: Frobenius inner product and norm multiplicativity of
  `Matrix.modeKronOp` across arbitrary finite mode index sets.
* `Matrix.IsFrobOrthonormal`, `Matrix.IsFrobOrthonormal.modeKronOp`, `Matrix.normIndicator`,
  `Matrix.frobenius_norm_normIndicator`, `Matrix.frobenius_inner_normIndicator_of_disjoint`,
  `Matrix.isFrobOrthonormal_normIndicator`, `Matrix.kroneckerRightContract_normIndicator_of_const`:
  Frobenius-orthonormal matrix families, multilevel Kronecker lifting, normalized support-indicator
  matrices, and block-average right Kronecker contraction.
* `Matrix.patternKronSum`, `Matrix.patternScalarSum`,
  `Matrix.one_kronecker_mul_patternKronSum_mul_one_kronecker`, `Matrix.patternKronSum_sum_smul`,
  `Matrix.frobenius_inner_patternKronSum_left`,
  `Matrix.IsFrobOrthonormal.frobenius_inner_patternKronSum`,
  `Matrix.IsFrobOrthonormal.frobenius_norm_patternKronSum`,
  `Matrix.IsFrobOrthonormal.kroneckerRightContract_patternKronSum`,
  `Matrix.IsFrobOrthonormal.frobenius_norm_sq_sub_patternKronSum`,
  `Matrix.IsFrobOrthonormal.frobenius_norm_sub_eq_of_eq_patternKronSum`: algebraic calculus,
  Frobenius inner-product and norm isometries, exact coefficient extraction, and Pythagorean
  least-squares residual decomposition for pattern-indexed Kronecker sums.
* `Matrix.sliceTensor3`, `Matrix.lateralSlice3`, `Matrix.sum_frobenius_norm_sq_lateralSlice3`,
  `Matrix.IsFrobOrthonormal.frobenius_norm_patternKronSum_lateralSlice3`, `Matrix.multiSliceDims`,
  `Matrix.multiSliceTensor`, `Matrix.multiLateralSlice`,
  `Matrix.sum_frobenius_norm_sq_multiLateralSlice`,
  `Matrix.IsFrobOrthonormal.frobenius_norm_patternKronSum_multiLateralSlice`: order-`3` and
  multilevel order-`(L + 2)` lateral-slice bijections and Frobenius norm bridges between
  `Matrix.patternKronSum` and `Matrix.frobeniusNorm`.
* `Matrix.exists_isFrobOrthonormal_normIndicator_fin_two`,
  `Matrix.exists_not_isFrobOrthonormal_fin_two`,
  `Matrix.exists_unit_norm_not_isFrobOrthonormal_fin_two`: concrete `2 × 2` positive and negative
  witnesses.

## References

* Misha E. Kilmer, Arvind K. Saibaba, *Structured Matrix Approximations via Tensor
  Decompositions*, arXiv:2105.01170 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Frobenius geometry of `Matrix.modeKronOp` -/

section ModeKronFrobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω Θ : ι → Type*}
  [∀ k, Fintype (Ω k)] [∀ k, Fintype (Θ k)]

/-- Multiplicativity of the real Frobenius inner product across `Matrix.modeKronOp`:
`⟪modeKronOp A, modeKronOp B⟫_ℝ = ∏ k, ⟪A k, B k⟫_ℝ`. -/
theorem frobenius_inner_modeKronOp (A B : (k : ι) → Matrix (Ω k) (Θ k) ℝ) :
    ⟪modeKronOp A, modeKronOp B⟫_ℝ = ∏ k : ι, ⟪A k, B k⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hmul :
      (∑ i : (k : ι) → Ω k, ∑ j : (k : ι) → Θ k, modeKronOp A i j * modeKronOp B i j) =
        ∑ i : (k : ι) → Ω k, ∑ j : (k : ι) → Θ k,
          ∏ k : ι, A k (i k) (j k) * B k (i k) (j k) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [modeKronOp_apply, modeKronOp_apply, ← Finset.prod_mul_distrib]
  rw [hmul]
  calc
    (∑ i : (k : ι) → Ω k, ∑ j : (k : ι) → Θ k, ∏ k : ι, A k (i k) (j k) * B k (i k) (j k))
      = ∑ i : (k : ι) → Ω k, ∏ k : ι, ∑ j_k : Θ k, A k (i k) j_k * B k (i k) j_k :=
        Finset.sum_congr rfl fun i _ ↦
          (Fintype.prod_sum fun k j_k ↦ A k (i k) j_k * B k (i k) j_k).symm
    _ = ∏ k : ι, ∑ i_k : Ω k, ∑ j_k : Θ k, A k i_k j_k * B k i_k j_k :=
        (Fintype.prod_sum fun k i_k ↦ ∑ j_k : Θ k, A k i_k j_k * B k i_k j_k).symm
    _ = ∏ k : ι, ⟪A k, B k⟫_ℝ :=
        Finset.prod_congr rfl fun k _ ↦ (frobenius_real_inner_eq_sum_mul (A k) (B k)).symm

/-- Multiplicativity of the squared Frobenius norm across `Matrix.modeKronOp`. -/
@[grind =] theorem frobenius_norm_sq_modeKronOp (A : (k : ι) → Matrix (Ω k) (Θ k) ℝ) :
    ‖modeKronOp A‖ ^ 2 = ∏ k : ι, ‖A k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_modeKronOp]
  exact Finset.prod_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq (A k)

/-- Multiplicativity of the Frobenius norm across `Matrix.modeKronOp`. -/
@[simp, grind =] theorem frobenius_norm_modeKronOp (A : (k : ι) → Matrix (Ω k) (Θ k) ℝ) :
    ‖modeKronOp A‖ = ∏ k : ι, ‖A k‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun k _ ↦ norm_nonneg (A k))).mp <| by
    rw [frobenius_norm_sq_modeKronOp, Finset.prod_pow]

end ModeKronFrobenius

/-! ### 2. Frobenius-orthonormal matrix patterns and normalized disjoint-support indicators -/

section FrobOrthonormal

section Defs
variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- A `κ`-indexed family of real `ι₁ × ι₂` matrices is Frobenius-orthonormal if every matrix has
unit Frobenius norm and distinct indices are orthogonal with respect to the Frobenius inner
product. -/
def IsFrobOrthonormal (E : κ → Matrix ι₁ ι₂ ℝ) : Prop :=
  (∀ k, ‖E k‖ = 1) ∧ Pairwise fun j k ↦ ⟪E j, E k⟫_ℝ = 0

/-- Definitional expansion of `Matrix.IsFrobOrthonormal`. -/
theorem isFrobOrthonormal_def (E : κ → Matrix ι₁ ι₂ ℝ) :
    IsFrobOrthonormal E = ((∀ k, ‖E k‖ = 1) ∧ Pairwise fun j k ↦ ⟪E j, E k⟫_ℝ = 0) := rfl

/-- Characterization of `Matrix.IsFrobOrthonormal` by unit norms and pairwise orthogonality. -/
@[simp, grind =] theorem isFrobOrthonormal_iff {E : κ → Matrix ι₁ ι₂ ℝ} :
    IsFrobOrthonormal E ↔ (∀ k, ‖E k‖ = 1) ∧ Pairwise fun j k ↦ ⟪E j, E k⟫_ℝ = 0 := Iff.rfl

/-- Every member of a Frobenius-orthonormal matrix family has Frobenius norm `1`. -/
theorem IsFrobOrthonormal.norm_eq_one {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    (k : κ) : ‖E k‖ = 1 := hE.1 k

/-- Every member of a Frobenius-orthonormal matrix family has squared Frobenius norm `1`. -/
theorem IsFrobOrthonormal.norm_sq_eq_one {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    (k : κ) : ‖E k‖ ^ 2 = 1 := by rw [hE.norm_eq_one k, one_pow]

/-- Every member of a Frobenius-orthonormal matrix family has unit self Frobenius inner product. -/
theorem IsFrobOrthonormal.inner_self_eq_one {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    (k : κ) : ⟪E k, E k⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hE.norm_sq_eq_one k]

/-- Distinct members of a Frobenius-orthonormal matrix family have zero Frobenius inner product. -/
theorem IsFrobOrthonormal.inner_eq_zero {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    {j k : κ} (hjk : j ≠ k) : ⟪E j, E k⟫_ℝ = 0 := hE.2 hjk

/-- Kronecker-delta formula for pairwise Frobenius inner products of `Matrix.IsFrobOrthonormal`. -/
theorem IsFrobOrthonormal.inner_eq_ite [DecidableEq κ] {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (j k : κ) : ⟪E j, E k⟫_ℝ = if j = k then 1 else 0 := by
  split_ifs with hjk; · subst hjk; exact hE.inner_self_eq_one j
  · exact hE.inner_eq_zero hjk

/-- Distinct members of a Frobenius-orthonormal family satisfy `((E j)ᵀ * E k).trace = 0`. -/
theorem IsFrobOrthonormal.trace_transpose_mul_eq_zero {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) {j k : κ} (hjk : j ≠ k) : ((E j)ᵀ * E k).trace = 0 := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← frobenius_inner_eq_trace_conjTranspose_mul,
    hE.inner_eq_zero hjk]

/-- Precomposing a Frobenius-orthonormal family with an equivalence preserves orthonormality. -/
theorem IsFrobOrthonormal.comp_equiv {κ' : Type*} {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (e : κ' ≃ κ) : IsFrobOrthonormal (fun k' ↦ E (e k')) :=
  ⟨fun k' ↦ hE.norm_eq_one (e k'), fun _ _ hne ↦ hE.inner_eq_zero (e.injective.ne hne)⟩

end Defs

/-- Multilevel Kronecker lifting of Frobenius-orthonormal families: if `E t` is
Frobenius-orthonormal for every mode `t : α`, then the product-indexed family
`idx ↦ modeKronOp (fun t ↦ E t (idx t))` is Frobenius-orthonormal. -/
theorem IsFrobOrthonormal.modeKronOp {α : Type*} [Fintype α] [DecidableEq α] {κ ι₁ ι₂ : α → Type*}
    [∀ t, Fintype (ι₁ t)] [∀ t, Fintype (ι₂ t)]
    {E : (t : α) → κ t → Matrix (ι₁ t) (ι₂ t) ℝ} (hE : ∀ t : α, IsFrobOrthonormal (E t)) :
    IsFrobOrthonormal (fun idx : (t : α) → κ t ↦ Matrix.modeKronOp (fun t ↦ E t (idx t))) := by
  refine ⟨fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_⟩
  · rw [frobenius_norm_modeKronOp]
    exact Finset.prod_eq_one fun t _ ↦ (hE t).norm_eq_one (idx t)
  · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
    rw [frobenius_inner_modeKronOp]
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) ((hE t₀).inner_eq_zero ht₀)

section NormIndicator

private lemma sum_univ_ite_mem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (g : α → ℝ) :
    (∑ a : α, if a ∈ S then g a else 0) = ∑ a ∈ S, g a := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun _ _ ha ↦ ite_eq_right ha)]
  exact Finset.sum_congr rfl fun _ ha ↦ ite_eq_left ha

/-- Normalized support-indicator matrix of a finite index set `S : Finset (ι₁ × ι₂)`, taking value
`(Real.sqrt (S.card : ℝ))⁻¹` on `S` and `0` outside `S` (and equal to `0` when `S = ∅`). -/
noncomputable def normIndicator {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Finset (ι₁ × ι₂)) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0

/-- Definitional expansion of `Matrix.normIndicator`. -/
theorem normIndicator_def {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Finset (ι₁ × ι₂)) :
    normIndicator S =
      Matrix.of fun i j ↦ if (i, j) ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0 := rfl

/-- Entrywise evaluation of `Matrix.normIndicator`. -/
@[simp, grind =] theorem normIndicator_apply {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Finset (ι₁ × ι₂)) (i : ι₁) (j : ι₂) :
    normIndicator S i j = if (i, j) ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0 := rfl

/-- The normalized support-indicator matrix of `∅` is `0`. -/
@[simp, grind =] theorem normIndicator_empty {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    normIndicator (∅ : Finset (ι₁ × ι₂)) = 0 := by ext i j; simp

/-- Scaling `Matrix.normIndicator S` by `√|S|` recovers the `{0, 1}` indicator of `S` (valid for
all `S`, including `S = ∅`). -/
theorem smul_sqrt_card_normIndicator_apply {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S : Finset (ι₁ × ι₂)) (i : ι₁) (j : ι₂) :
    (Real.sqrt (S.card : ℝ) • normIndicator S) i j = if (i, j) ∈ S then 1 else 0 := by
  simp only [Matrix.smul_apply, normIndicator_apply, smul_eq_mul]
  split_ifs with hij
  · have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(i, j), hij⟩)
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)
  · exact mul_zero _

section FintypeIndicator
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Every nonempty finite support `S` defines a unit-Frobenius-norm indicator matrix
`‖normIndicator S‖ = 1`. -/
theorem frobenius_norm_normIndicator {S : Finset (ι₁ × ι₂)} (hS : S.Nonempty) :
    ‖normIndicator S‖ = 1 := by
  have hsq : ‖normIndicator S‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      ← Fintype.sum_prod_type (f := fun p : ι₁ × ι₂ ↦ normIndicator S p.1 p.2 *
        normIndicator S p.1 p.2)]
    have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hite :
        (∑ p : ι₁ × ι₂, normIndicator S p.1 p.2 * normIndicator S p.1 p.2) =
          ∑ p : ι₁ × ι₂, if p ∈ S then (S.card : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        by_cases hp : p ∈ S
        · simp only [normIndicator_apply, hp, ↓reduceIte, ← mul_inv,
            Real.mul_self_sqrt hpos.le]
        · simp [hp]
    rw [hite, sum_univ_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (normIndicator S)])

/-- Normalized indicator matrices of disjoint index sets are Frobenius-orthogonal. -/
theorem frobenius_inner_normIndicator_of_disjoint {S₁ S₂ : Finset (ι₁ × ι₂)}
    (hdisj : Disjoint S₁ S₂) : ⟪normIndicator S₁, normIndicator S₂⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h₁ : (i, j) ∈ S₁
  · simp [h₁, Finset.disjoint_left.mp hdisj h₁]
  · simp [h₁]

/-- Nonempty pairwise-disjoint finsets generate a Frobenius-orthonormal `normIndicator` family. -/
theorem isFrobOrthonormal_normIndicator {κ : Type*} {S : κ → Finset (ι₁ × ι₂)}
    (hne : ∀ k, (S k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint S)) :
    IsFrobOrthonormal (fun k ↦ normIndicator (S k)) :=
  ⟨fun k ↦ frobenius_norm_normIndicator (hne k),
    fun _ _ hjk ↦ frobenius_inner_normIndicator_of_disjoint (hdisj hjk)⟩

/-- Right Kronecker contraction against `Matrix.normIndicator S` of a block matrix `A` whose
`(p.1, ·) × (p.2, ·)` subblocks equal `B` for all `p ∈ S` evaluates to `√|S| • B`. -/
theorem kroneckerRightContract_normIndicator_of_const {μ₁ μ₂ : Type*} (S : Finset (ι₁ × ι₂))
    {A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ} {B : Matrix μ₁ μ₂ ℝ}
    (hA : ∀ p ∈ S, ∀ u v, A (p.1, u) (p.2, v) = B u v) :
    kroneckerRightContract (normIndicator S) A = Real.sqrt (S.card : ℝ) • B := by
  ext u v
  simp only [kroneckerRightContract_apply, normIndicator_apply, star_trivial,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_prod_type (f := fun p : ι₁ × ι₂ ↦
    (if p ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0) * A (p.1, u) (p.2, v))]
  have hite :
      (∑ p : ι₁ × ι₂, (if p ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0) * A (p.1, u) (p.2, v)) =
        ∑ p : ι₁ × ι₂, if p ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ * A (p.1, u) (p.2, v) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hconst : (∑ p ∈ S, (Real.sqrt (S.card : ℝ))⁻¹ * A (p.1, u) (p.2, v)) =
      ∑ _ ∈ S, (Real.sqrt (S.card : ℝ))⁻¹ * B u v :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hA p hp u v]
  rw [hite, sum_univ_ite_mem, hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    calc (S.card : ℝ) * (Real.sqrt (S.card : ℝ))⁻¹
        = Real.sqrt (S.card : ℝ) * (Real.sqrt (S.card : ℝ) * (Real.sqrt (S.card : ℝ))⁻¹) := by
          rw [← mul_assoc, Real.mul_self_sqrt hpos.le]
      _ = Real.sqrt (S.card : ℝ) := by
          rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), mul_one]

end FintypeIndicator
end NormIndicator
end FrobOrthonormal

/-! ### 3. Pattern-indexed Kronecker synthesis, scalar combinations, and Frobenius isometry -/

section PatternKronAlgebra

section CommSemiring
variable {κ ι₁ ι₂ μ₁ μ₂ R : Type*} [CommSemiring R] [Fintype κ]

/-- Pattern-indexed Kronecker synthesis `∑ k : κ, E k ⊗ₖ B k` combining structural pattern
matrices `E k` with coefficient blocks `B k`. -/
def patternKronSum (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) :
    Matrix (ι₁ × μ₁) (ι₂ × μ₂) R :=
  ∑ k : κ, E k ⊗ₖ B k

/-- Definitional expansion of `Matrix.patternKronSum`. -/
theorem patternKronSum_def (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) :
    patternKronSum E B = ∑ k : κ, E k ⊗ₖ B k := rfl

/-- Entrywise evaluation of `Matrix.patternKronSum`. -/
@[simp, grind =] theorem patternKronSum_apply (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R)
    (iu : ι₁ × μ₁) (jv : ι₂ × μ₂) :
    patternKronSum E B iu jv = ∑ k : κ, E k iu.1 jv.1 * B k iu.2 jv.2 := by
  simp [patternKronSum_def, Matrix.sum_apply]

/-- `Matrix.patternKronSum E` maps the zero block family `0` to `0`. -/
@[simp, grind =] theorem patternKronSum_zero (E : κ → Matrix ι₁ ι₂ R) :
    patternKronSum E (0 : κ → Matrix μ₁ μ₂ R) = 0 := by ext iu jv; simp

/-- `Matrix.patternKronSum` with the zero pattern family `0` is `0`. -/
@[simp, grind =] theorem patternKronSum_zero_left (B : κ → Matrix μ₁ μ₂ R) :
    patternKronSum (0 : κ → Matrix ι₁ ι₂ R) B = 0 := by ext iu jv; simp

/-- `Matrix.patternKronSum E` is additive in the coefficient family `B`. -/
theorem patternKronSum_add (E : κ → Matrix ι₁ ι₂ R) (B₁ B₂ : κ → Matrix μ₁ μ₂ R) :
    patternKronSum E (B₁ + B₂) = patternKronSum E B₁ + patternKronSum E B₂ := by
  ext iu jv; simp [mul_add, Finset.sum_add_distrib]

/-- `Matrix.patternKronSum E` commutes with scalar multiplication in the coefficient family `B`. -/
theorem patternKronSum_smul (E : κ → Matrix ι₁ ι₂ R) (c : R) (B : κ → Matrix μ₁ μ₂ R) :
    patternKronSum E (c • B) = c • patternKronSum E B := by
  ext iu jv
  simp only [patternKronSum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Transpose distributes across `Matrix.patternKronSum`. -/
@[simp, grind =] theorem patternKronSum_transpose (E : κ → Matrix ι₁ ι₂ R)
    (B : κ → Matrix μ₁ μ₂ R) :
    (patternKronSum E B)ᵀ = patternKronSum (fun k ↦ (E k)ᵀ) (fun k ↦ (B k)ᵀ) := by
  ext jv iu; simp

/-- Left block-diagonal Kronecker multiplication `(1 ⊗ₖ X) * patternKronSum E B` acts termwise on
the coefficient blocks `B k`. -/
theorem one_kronecker_mul_patternKronSum {ν₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype μ₁]
    (X : Matrix ν₁ μ₁ R) (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) :
    ((1 : Matrix ι₁ ι₁ R) ⊗ₖ X) * patternKronSum E B = patternKronSum E (fun k ↦ X * B k) := by
  rw [patternKronSum_def, Matrix.mul_sum, patternKronSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Right block-diagonal Kronecker multiplication `patternKronSum E B * (1 ⊗ₖ Z)` acts termwise on
the coefficient blocks `B k`. -/
theorem patternKronSum_mul_one_kronecker {ν₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Fintype μ₂]
    (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) (Z : Matrix μ₂ ν₂ R) :
    patternKronSum E B * ((1 : Matrix ι₂ ι₂ R) ⊗ₖ Z) = patternKronSum E (fun k ↦ B k * Z) := by
  rw [patternKronSum_def, Matrix.sum_mul, patternKronSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Two-sided block-diagonal Kronecker multiplication
`(1 ⊗ₖ X) * patternKronSum E B * (1 ⊗ₖ Z) = patternKronSum E (fun k ↦ X * B k * Z)`. -/
theorem one_kronecker_mul_patternKronSum_mul_one_kronecker {ν₁ ν₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype μ₁] [Fintype μ₂]
    (X : Matrix ν₁ μ₁ R) (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) (Z : Matrix μ₂ ν₂ R) :
    ((1 : Matrix ι₁ ι₁ R) ⊗ₖ X) * patternKronSum E B * ((1 : Matrix ι₂ ι₂ R) ⊗ₖ Z) =
      patternKronSum E (fun k ↦ X * B k * Z) := by
  rw [one_kronecker_mul_patternKronSum, patternKronSum_mul_one_kronecker]

/-- Scalar linear combination `∑ k : κ, v k • E k` of a `κ`-indexed matrix pattern family. -/
def patternScalarSum (E : κ → Matrix ι₁ ι₂ R) (v : κ → R) : Matrix ι₁ ι₂ R :=
  ∑ k : κ, v k • E k

/-- Definitional expansion of `Matrix.patternScalarSum`. -/
theorem patternScalarSum_def (E : κ → Matrix ι₁ ι₂ R) (v : κ → R) :
    patternScalarSum E v = ∑ k : κ, v k • E k := rfl

/-- Entrywise evaluation of `Matrix.patternScalarSum`. -/
@[simp, grind =] theorem patternScalarSum_apply (E : κ → Matrix ι₁ ι₂ R) (v : κ → R)
    (i : ι₁) (j : ι₂) :
    patternScalarSum E v i j = ∑ k : κ, v k * E k i j := by
  simp [patternScalarSum_def, Matrix.sum_apply]

/-- `Matrix.patternScalarSum E` maps the zero weight vector `0` to `0`. -/
@[simp, grind =] theorem patternScalarSum_zero (E : κ → Matrix ι₁ ι₂ R) :
    patternScalarSum E (0 : κ → R) = 0 := by ext i j; simp

/-- `Matrix.patternScalarSum` of the zero pattern family `0` is `0`. -/
@[simp, grind =] theorem patternScalarSum_zero_left (v : κ → R) :
    patternScalarSum (0 : κ → Matrix ι₁ ι₂ R) v = 0 := by ext i j; simp

/-- `Matrix.patternScalarSum E` is additive in the scalar weight vector `v`. -/
theorem patternScalarSum_add (E : κ → Matrix ι₁ ι₂ R) (v₁ v₂ : κ → R) :
    patternScalarSum E (v₁ + v₂) = patternScalarSum E v₁ + patternScalarSum E v₂ := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]

/-- `Matrix.patternScalarSum E` commutes with scalar multiplication in the weight vector `v`. -/
theorem patternScalarSum_smul (E : κ → Matrix ι₁ ι₂ R) (c : R) (v : κ → R) :
    patternScalarSum E (c • v) = c • patternScalarSum E v := by
  ext i j
  simp only [patternScalarSum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Transpose distributes across `Matrix.patternScalarSum`. -/
@[simp, grind =] theorem patternScalarSum_transpose (E : κ → Matrix ι₁ ι₂ R) (v : κ → R) :
    (patternScalarSum E v)ᵀ = patternScalarSum (fun k ↦ (E k)ᵀ) v := by
  ext j i; simp

/-- Any `Matrix.patternScalarSum` of symmetric matrices is symmetric. -/
theorem IsSymm.patternScalarSum {ι : Type*} {E : κ → Matrix ι ι R}
    (hE : ∀ k, (E k).IsSymm) (v : κ → R) :
    (Matrix.patternScalarSum E v).IsSymm := by
  rw [IsSymm, patternScalarSum_transpose]
  exact congr_arg (fun F ↦ Matrix.patternScalarSum F v) (funext fun k ↦ (hE k).eq)

/-- Change-of-basis reorganization for `Matrix.patternKronSum`: expanding each block `B k` as
`∑ j : ρ, V k j • D j` regroups the Kronecker sum into
`∑ j : ρ, patternScalarSum E (fun k ↦ V k j) ⊗ₖ D j`. -/
theorem patternKronSum_sum_smul {ρ : Type*} [Fintype ρ] (E : κ → Matrix ι₁ ι₂ R)
    (V : Matrix κ ρ R) (D : ρ → Matrix μ₁ μ₂ R) :
    patternKronSum E (fun k ↦ ∑ j : ρ, V k j • D j) =
      ∑ j : ρ, patternScalarSum E (fun k ↦ V k j) ⊗ₖ D j := by
  ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
  simp only [patternKronSum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kronecker_apply, patternScalarSum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Multiplicativity of trace pairings across Kronecker products:
`((E₁ ⊗ₖ B₁)ᵀ * (E₂ ⊗ₖ B₂)).trace = (E₁ᵀ * E₂).trace * (B₁ᵀ * B₂).trace`. -/
theorem trace_transpose_kronecker_mul [Fintype ι₁] [Fintype ι₂] [Fintype μ₁] [Fintype μ₂]
    (E₁ E₂ : Matrix ι₁ ι₂ R) (B₁ B₂ : Matrix μ₁ μ₂ R) :
    ((E₁ ⊗ₖ B₁)ᵀ * (E₂ ⊗ₖ B₂)).trace = (E₁ᵀ * E₂).trace * (B₁ᵀ * B₂).trace := by
  have htr : (E₁ ⊗ₖ B₁)ᵀ = E₁ᵀ ⊗ₖ B₁ᵀ := by ext ⟨i₂, u₂⟩ ⟨i₁, u₁⟩; rfl
  rw [htr, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Trace orthogonality transfers to Kronecker products: if `(E₁ᵀ * E₂).trace = 0`, then
`((E₁ ⊗ₖ B₁)ᵀ * (E₂ ⊗ₖ B₂)).trace = 0`. -/
theorem trace_transpose_kronecker_mul_eq_zero [Fintype ι₁] [Fintype ι₂] [Fintype μ₁] [Fintype μ₂]
    {E₁ E₂ : Matrix ι₁ ι₂ R} (hE : (E₁ᵀ * E₂).trace = 0) (B₁ B₂ : Matrix μ₁ μ₂ R) :
    ((E₁ ⊗ₖ B₁)ᵀ * (E₂ ⊗ₖ B₂)).trace = 0 := by
  rw [trace_transpose_kronecker_mul, hE, zero_mul]

end CommSemiring

section CommRing
variable {κ ι₁ ι₂ μ₁ μ₂ R : Type*} [CommRing R] [Fintype κ]

/-- `Matrix.patternKronSum E` commutes with negation in the coefficient family `B`. -/
@[simp, grind =] theorem patternKronSum_neg (E : κ → Matrix ι₁ ι₂ R) (B : κ → Matrix μ₁ μ₂ R) :
    patternKronSum E (-B) = -patternKronSum E B := by ext iu jv; simp [Finset.sum_neg_distrib]

/-- `Matrix.patternKronSum E` commutes with subtraction in the coefficient family `B`. -/
theorem patternKronSum_sub (E : κ → Matrix ι₁ ι₂ R) (B₁ B₂ : κ → Matrix μ₁ μ₂ R) :
    patternKronSum E (B₁ - B₂) = patternKronSum E B₁ - patternKronSum E B₂ := by
  rw [sub_eq_add_neg, patternKronSum_add, patternKronSum_neg, sub_eq_add_neg]

/-- `Matrix.patternScalarSum E` commutes with negation in the scalar weight vector `v`. -/
@[simp, grind =] theorem patternScalarSum_neg (E : κ → Matrix ι₁ ι₂ R) (v : κ → R) :
    patternScalarSum E (-v) = -patternScalarSum E v := by ext i j; simp [Finset.sum_neg_distrib]

/-- `Matrix.patternScalarSum E` commutes with subtraction in the scalar weight vector `v`. -/
theorem patternScalarSum_sub (E : κ → Matrix ι₁ ι₂ R) (v₁ v₂ : κ → R) :
    patternScalarSum E (v₁ - v₂) = patternScalarSum E v₁ - patternScalarSum E v₂ := by
  rw [sub_eq_add_neg, patternScalarSum_add, patternScalarSum_neg, sub_eq_add_neg]

end CommRing

end PatternKronAlgebra

section PatternKronFrobenius

/-- Exact block recovery via `Matrix.kroneckerRightContract`: when `E` is Frobenius-orthonormal,
contracting `patternKronSum E B` against `E k` recovers `B k`. -/
theorem IsFrobOrthonormal.kroneckerRightContract_patternKronSum
    {κ ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂]
    {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E) (B : κ → Matrix μ₁ μ₂ ℝ) (k : κ) :
    kroneckerRightContract (E k) (patternKronSum E B) = B k := by
  classical
  have hsum :
      kroneckerRightContract (E k) (patternKronSum E B) =
        ∑ j : κ, kroneckerRightContract (E k) (E j ⊗ₖ B j) := by
    ext u v
    rw [Matrix.sum_apply u v Finset.univ (fun j ↦ kroneckerRightContract (E k) (E j ⊗ₖ B j))]
    simp only [kroneckerRightContract_apply, patternKronSum_apply, kronecker_apply, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsum]
  simp_rw [kroneckerRightContract_kronecker_eq_inner_smul]
  rw [Finset.sum_eq_single k]
  · rw [hE.inner_self_eq_one k, one_smul]
  · intro j _ hjk
    rw [hE.inner_eq_zero (Ne.symm hjk), zero_smul]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))

section FiniteBlocks
variable {κ ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂] [Fintype μ₁] [Fintype μ₂]

/-- Adjointness of `Matrix.patternKronSum` and family-wise `Matrix.kroneckerRightContract` in the
real Frobenius inner product. -/
theorem frobenius_inner_patternKronSum_left (E : κ → Matrix ι₁ ι₂ ℝ) (B : κ → Matrix μ₁ μ₂ ℝ)
    (A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ) :
    ⟪patternKronSum E B, A⟫_ℝ = ∑ k : κ, ⟪B k, kroneckerRightContract (E k) A⟫_ℝ := by
  rw [patternKronSum_def, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ frobenius_inner_kronecker_right (E k) (B k) A

/-- Frobenius orthogonality of patterns transfers to Kronecker products:
`⟪E₁, E₂⟫_ℝ = 0 → ⟪E₁ ⊗ₖ B₁, E₂ ⊗ₖ B₂⟫_ℝ = 0`. -/
theorem frobenius_inner_kronecker_eq_zero_of_ortho {E₁ E₂ : Matrix ι₁ ι₂ ℝ}
    (hE : ⟪E₁, E₂⟫_ℝ = 0) (B₁ B₂ : Matrix μ₁ μ₂ ℝ) : ⟪E₁ ⊗ₖ B₁, E₂ ⊗ₖ B₂⟫_ℝ = 0 := by
  rw [frobenius_inner_kronecker_kronecker, hE, zero_mul]

/-- Frobenius inner-product isometry of `Matrix.patternKronSum` for Frobenius-orthonormal patterns:
`⟪patternKronSum E B₁, patternKronSum E B₂⟫_ℝ = ∑ k, ⟪B₁ k, B₂ k⟫_ℝ`. -/
theorem IsFrobOrthonormal.frobenius_inner_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (B₁ B₂ : κ → Matrix μ₁ μ₂ ℝ) :
    ⟪patternKronSum E B₁, patternKronSum E B₂⟫_ℝ = ∑ k : κ, ⟪B₁ k, B₂ k⟫_ℝ := by
  rw [frobenius_inner_patternKronSum_left]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hE.kroneckerRightContract_patternKronSum]

/-- Squared Frobenius norm Parseval identity for `Matrix.patternKronSum`. -/
@[grind =] theorem IsFrobOrthonormal.frobenius_norm_sq_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (B : κ → Matrix μ₁ μ₂ ℝ) :
    ‖patternKronSum E B‖ ^ 2 = ∑ k : κ, ‖B k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hE.frobenius_inner_patternKronSum]
  exact Finset.sum_congr rfl fun k _ ↦ real_inner_self_eq_norm_sq (B k)

/-- Frobenius norm Parseval identity for `Matrix.patternKronSum`. -/
theorem IsFrobOrthonormal.frobenius_norm_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (B : κ → Matrix μ₁ μ₂ ℝ) :
    ‖patternKronSum E B‖ = Real.sqrt (∑ k : κ, ‖B k‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), hE.frobenius_norm_sq_patternKronSum]

/-- Orthogonality of the least-squares Kronecker-pattern projection residual against the pattern
subspace. -/
theorem IsFrobOrthonormal.frobenius_inner_sub_patternKronSum_eq_zero {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ) (C : κ → Matrix μ₁ μ₂ ℝ) :
    ⟪A - patternKronSum E (fun k ↦ kroneckerRightContract (E k) A), patternKronSum E C⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_sub_right, frobenius_inner_patternKronSum_left,
    hE.frobenius_inner_patternKronSum, sub_self]

/-- Pythagorean least-squares decomposition of `‖A - patternKronSum E B‖ ^ 2` into the orthogonal
projection residual plus `∑ k, ‖kroneckerRightContract (E k) A - B k‖ ^ 2`. -/
theorem IsFrobOrthonormal.frobenius_norm_sq_sub_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ) (B : κ → Matrix μ₁ μ₂ ℝ) :
    ‖A - patternKronSum E B‖ ^ 2 =
      ‖A - patternKronSum E (fun k ↦ kroneckerRightContract (E k) A)‖ ^ 2 +
        ∑ k : κ, ‖kroneckerRightContract (E k) A - B k‖ ^ 2 := by
  let Bhat : κ → Matrix μ₁ μ₂ ℝ := fun k ↦ kroneckerRightContract (E k) A
  have hsplit :
      A - patternKronSum E B = (A - patternKronSum E Bhat) + patternKronSum E (Bhat - B) := by
    rw [patternKronSum_sub]; abel
  rw [hsplit, norm_add_sq_real, hE.frobenius_inner_sub_patternKronSum_eq_zero A (Bhat - B),
    mul_zero, add_zero, hE.frobenius_norm_sq_patternKronSum]; rfl

/-- Exact squared Frobenius distance between `A = patternKronSum E B₀` and `patternKronSum E B`. -/
theorem IsFrobOrthonormal.frobenius_norm_sq_sub_eq_of_eq_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ} {B₀ : κ → Matrix μ₁ μ₂ ℝ}
    (hA : A = patternKronSum E B₀) (B : κ → Matrix μ₁ μ₂ ℝ) :
    ‖A - patternKronSum E B‖ ^ 2 = ∑ k : κ, ‖B₀ k - B k‖ ^ 2 := by
  rw [hA, ← patternKronSum_sub, hE.frobenius_norm_sq_patternKronSum]; rfl

/-- Exact Frobenius distance between `A = patternKronSum E B₀` and `patternKronSum E B`. -/
theorem IsFrobOrthonormal.frobenius_norm_sub_eq_of_eq_patternKronSum {E : κ → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (ι₁ × μ₁) (ι₂ × μ₂) ℝ} {B₀ : κ → Matrix μ₁ μ₂ ℝ}
    (hA : A = patternKronSum E B₀) (B : κ → Matrix μ₁ μ₂ ℝ) :
    ‖A - patternKronSum E B‖ = Real.sqrt (∑ k : κ, ‖B₀ k - B k‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), hE.frobenius_norm_sq_sub_eq_of_eq_patternKronSum hA]

end FiniteBlocks
end PatternKronFrobenius

/-! ### 4. Coordinate-tensor lateral-slice bridges (order `3` and general order `L + 2`) -/

section OrderThreeSlices

section Basic
variable {m p n : ℕ} {R : Type*}

/-- Assemble a `Fin p`-indexed family of `m × n` matrices into an order-`3` coordinate tensor of
shape `![m, p, n]` whose `k`-th lateral slice (`θ 1 = k`) is `B k`. -/
def sliceTensor3 (B : Fin p → Matrix (Fin m) (Fin n) R) :
    ((d : Fin 3) → Fin (![m, p, n] d)) → R :=
  fun θ ↦ B (θ 1) (θ 0) (θ 2)

/-- Definitional expansion of `Matrix.sliceTensor3`. -/
theorem sliceTensor3_def (B : Fin p → Matrix (Fin m) (Fin n) R) :
    sliceTensor3 B = fun θ ↦ B (θ 1) (θ 0) (θ 2) := rfl

/-- Coordinate evaluation of `Matrix.sliceTensor3`. -/
@[simp, grind =] theorem sliceTensor3_apply (B : Fin p → Matrix (Fin m) (Fin n) R)
    (θ : (d : Fin 3) → Fin (![m, p, n] d)) : sliceTensor3 B θ = B (θ 1) (θ 0) (θ 2) := rfl

/-- Extract the `k`-th `m × n` lateral slice (`d = 1` fixed to `k`) of an order-`3` coordinate
tensor of shape `![m, p, n]`. -/
def lateralSlice3 (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) (k : Fin p) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => k | ⟨2, _⟩ => j)

/-- Definitional expansion of `Matrix.lateralSlice3`. -/
theorem lateralSlice3_def (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) (k : Fin p) :
    lateralSlice3 X k =
      Matrix.of fun i j ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => k | ⟨2, _⟩ => j) :=
  rfl

/-- Entrywise evaluation of `Matrix.lateralSlice3`. -/
@[simp, grind =] theorem lateralSlice3_apply (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    lateralSlice3 X k i j =
      X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => k | ⟨2, _⟩ => j) := rfl

/-- Extracting lateral slices from `Matrix.sliceTensor3 B` recovers `B`. -/
@[simp, grind =] theorem lateralSlice3_sliceTensor3 (B : Fin p → Matrix (Fin m) (Fin n) R) :
    lateralSlice3 (sliceTensor3 B) = B := by ext k i j; rfl

/-- Reassembling the lateral slices of `X` via `Matrix.sliceTensor3` recovers `X`. -/
@[simp, grind =] theorem sliceTensor3_lateralSlice3
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : sliceTensor3 (lateralSlice3 X) = X := by
  ext θ
  change X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => θ 2) = X θ
  exact congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)

/-- `Matrix.sliceTensor3` maps `0` to `0`. -/
@[simp, grind =] theorem sliceTensor3_zero [Zero R] :
    sliceTensor3 (0 : Fin p → Matrix (Fin m) (Fin n) R) = 0 := rfl

/-- `Matrix.sliceTensor3` preserves addition. -/
theorem sliceTensor3_add [Add R] (B₁ B₂ : Fin p → Matrix (Fin m) (Fin n) R) :
    sliceTensor3 (B₁ + B₂) = sliceTensor3 B₁ + sliceTensor3 B₂ := rfl

/-- `Matrix.sliceTensor3` preserves subtraction. -/
theorem sliceTensor3_sub [Sub R] (B₁ B₂ : Fin p → Matrix (Fin m) (Fin n) R) :
    sliceTensor3 (B₁ - B₂) = sliceTensor3 B₁ - sliceTensor3 B₂ := rfl

/-- `Matrix.sliceTensor3` commutes with scalar actions. -/
theorem sliceTensor3_smul {S : Type*} [SMul S R] (c : S) (B : Fin p → Matrix (Fin m) (Fin n) R) :
    sliceTensor3 (c • B) = c • sliceTensor3 B := rfl

/-- `Matrix.lateralSlice3` maps `0` to `0`. -/
@[simp, grind =] theorem lateralSlice3_zero [Zero R] :
    lateralSlice3 (0 : ((d : Fin 3) → Fin (![m, p, n] d)) → R) = 0 := by ext k i j; rfl

/-- `Matrix.lateralSlice3` preserves addition. -/
theorem lateralSlice3_add [Add R] (X₁ X₂ : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    lateralSlice3 (X₁ + X₂) = lateralSlice3 X₁ + lateralSlice3 X₂ := by ext k i j; rfl

/-- `Matrix.lateralSlice3` preserves subtraction. -/
theorem lateralSlice3_sub [Sub R] (X₁ X₂ : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    lateralSlice3 (X₁ - X₂) = lateralSlice3 X₁ - lateralSlice3 X₂ := by ext k i j; rfl

/-- `Matrix.lateralSlice3` commutes with scalar actions. -/
theorem lateralSlice3_smul {S : Type*} [SMul S R] (c : S)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    lateralSlice3 (c • X) = c • lateralSlice3 X := by ext k i j; rfl

end Basic

section Frobenius
variable {m p n : ℕ}

private def slice3IndexEquiv (m p n : ℕ) :
    ((d : Fin 3) → Fin (![m, p, n] d)) ≃ Fin p × Fin m × Fin n where
  toFun θ := (θ 1, θ 0, θ 2)
  invFun x d := match d with | ⟨0, _⟩ => x.2.1 | ⟨1, _⟩ => x.1 | ⟨2, _⟩ => x.2.2
  left_inv θ := funext fun d ↦ by fin_cases d <;> rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Squared Frobenius norm of `Matrix.sliceTensor3 B`. -/
theorem sq_frobeniusNorm_sliceTensor3 (B : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (sliceTensor3 B) ^ 2 = ∑ k : Fin p, ‖B k‖ ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_def]
  simp_rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine (Fintype.sum_equiv (slice3IndexEquiv m p n) _
    (fun x ↦ B x.1 x.2.1 x.2.2 * B x.1 x.2.1 x.2.2) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Frobenius norm of `Matrix.sliceTensor3 B`. -/
theorem frobeniusNorm_sliceTensor3 (B : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (sliceTensor3 B) = Real.sqrt (∑ k : Fin p, ‖B k‖ ^ 2) := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), sq_frobeniusNorm_sliceTensor3]

/-- Sum of squared Frobenius norms across all `Fin p` lateral slices of `X`. -/
theorem sum_frobenius_norm_sq_lateralSlice3 (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    (∑ k : Fin p, ‖lateralSlice3 X k‖ ^ 2) = frobeniusNorm X ^ 2 := by
  rw [← sq_frobeniusNorm_sliceTensor3, sliceTensor3_lateralSlice3]

/-- Squared Frobenius norm isometry for `patternKronSum E (lateralSlice3 X)`. -/
theorem IsFrobOrthonormal.frobenius_norm_sq_patternKronSum_lateralSlice3 {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {E : Fin p → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖patternKronSum E (lateralSlice3 X)‖ ^ 2 = frobeniusNorm X ^ 2 := by
  rw [hE.frobenius_norm_sq_patternKronSum, sum_frobenius_norm_sq_lateralSlice3]

/-- Frobenius norm isometry for `patternKronSum E (lateralSlice3 X)`. -/
theorem IsFrobOrthonormal.frobenius_norm_patternKronSum_lateralSlice3 {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {E : Fin p → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖patternKronSum E (lateralSlice3 X)‖ = frobeniusNorm X := by
  rw [hE.frobenius_norm_patternKronSum, sum_frobenius_norm_sq_lateralSlice3,
    Real.sqrt_sq (frobeniusNorm_nonneg X)]

end Frobenius
end OrderThreeSlices

section MultiLevelSlices

section Dims

/-- Dimension profile `(m, p 0, …, p (L - 1), n)` on `Fin (L + 2)` placing row dimension `m` in
mode `0`, `L` pattern dimensions `p t` in modes `1, …, L`, and column dimension `n` in mode
`L + 1`. -/
def multiSliceDims (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) : Fin (L + 2) → ℕ :=
  Fin.cons m (Fin.snoc p n)

/-- Definitional expansion of `Matrix.multiSliceDims`. -/
theorem multiSliceDims_def (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) :
    multiSliceDims m p n = Fin.cons m (Fin.snoc p n) := rfl

/-- Mode-`0` evaluation of `Matrix.multiSliceDims`. -/
@[simp, grind =] theorem multiSliceDims_zero (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) :
    multiSliceDims m p n 0 = m := rfl

/-- Middle-mode evaluation of `Matrix.multiSliceDims` at `t.castSucc.succ`. -/
@[simp, grind =] theorem multiSliceDims_succ_castSucc (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ)
    (t : Fin L) : multiSliceDims m p n t.castSucc.succ = p t := by simp [multiSliceDims]

/-- Final-mode evaluation of `Matrix.multiSliceDims` at `Fin.last (L + 1)`. -/
@[simp, grind =] theorem multiSliceDims_last (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) :
    multiSliceDims m p n (Fin.last (L + 1)) = n := by simp [multiSliceDims]

end Dims

section Basic
variable {L m n : ℕ} {p : Fin L → ℕ} {R : Type*}

/-- Assemble a multi-index family `B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R` of
`m × n` matrices into an order-`(L + 2)` coordinate tensor of shape `multiSliceDims m p n`. -/
def multiSliceTensor (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R :=
  fun θ ↦ B (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ))
    (Fin.cast (multiSliceDims_zero m p n) (θ 0))
    (Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1))))

/-- Definitional expansion of `Matrix.multiSliceTensor`. -/
theorem multiSliceTensor_def (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    multiSliceTensor B = fun θ ↦
      B (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ))
        (Fin.cast (multiSliceDims_zero m p n) (θ 0))
        (Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1)))) := rfl

/-- Coordinate evaluation of `Matrix.multiSliceTensor`. -/
@[simp, grind =] theorem multiSliceTensor_apply
    (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R)
    (θ : (d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) :
    multiSliceTensor B θ =
      B (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ))
        (Fin.cast (multiSliceDims_zero m p n) (θ 0))
        (Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1)))) := rfl

/-- Extract the `m × n` lateral slice of an order-`(L + 2)` coordinate tensor `X` at the
`L`-level pattern multi-index `idx : (t : Fin L) → Fin (p t)`. -/
def multiLateralSlice (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R)
    (idx : (t : Fin L) → Fin (p t)) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ X (Fin.cons (α := fun d ↦ Fin (multiSliceDims m p n d))
    (Fin.cast (multiSliceDims_zero m p n).symm i)
    (Fin.snoc (α := fun s : Fin (L + 1) ↦ Fin (multiSliceDims m p n s.succ))
      (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t).symm (idx t))
      (Fin.cast (multiSliceDims_last m p n).symm j)))

/-- Definitional expansion of `Matrix.multiLateralSlice`. -/
theorem multiLateralSlice_def (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R)
    (idx : (t : Fin L) → Fin (p t)) :
    multiLateralSlice X idx = Matrix.of fun i j ↦
      X (Fin.cons (α := fun d ↦ Fin (multiSliceDims m p n d))
        (Fin.cast (multiSliceDims_zero m p n).symm i)
        (Fin.snoc (α := fun s : Fin (L + 1) ↦ Fin (multiSliceDims m p n s.succ))
          (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t).symm (idx t))
          (Fin.cast (multiSliceDims_last m p n).symm j))) := rfl

/-- Entrywise evaluation of `Matrix.multiLateralSlice`. -/
@[simp, grind =] theorem multiLateralSlice_apply
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R)
    (idx : (t : Fin L) → Fin (p t)) (i : Fin m) (j : Fin n) :
    multiLateralSlice X idx i j =
      X (Fin.cons (α := fun d ↦ Fin (multiSliceDims m p n d))
        (Fin.cast (multiSliceDims_zero m p n).symm i)
        (Fin.snoc (α := fun s : Fin (L + 1) ↦ Fin (multiSliceDims m p n s.succ))
          (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t).symm (idx t))
          (Fin.cast (multiSliceDims_last m p n).symm j))) := rfl

private def multiSliceIndexEquiv (m : ℕ) {L : ℕ} (p : Fin L → ℕ) (n : ℕ) :
    ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) ≃
      ((t : Fin L) → Fin (p t)) × Fin m × Fin n where
  toFun θ := (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t) (θ t.castSucc.succ),
    Fin.cast (multiSliceDims_zero m p n) (θ 0),
    Fin.cast (multiSliceDims_last m p n) (θ (Fin.last (L + 1))))
  invFun x := Fin.cons (α := fun d ↦ Fin (multiSliceDims m p n d))
    (Fin.cast (multiSliceDims_zero m p n).symm x.2.1)
    (Fin.snoc (α := fun s : Fin (L + 1) ↦ Fin (multiSliceDims m p n s.succ))
      (fun t ↦ Fin.cast (multiSliceDims_succ_castSucc m p n t).symm (x.1 t))
      (Fin.cast (multiSliceDims_last m p n).symm x.2.2))
  left_inv θ := by
    dsimp only; funext d; refine Fin.cases ?_ (fun s ↦ ?_) d
    · rw [Fin.cons_zero, Fin.cast_cast, Fin.cast_eq_self]
    · rw [Fin.cons_succ]; refine Fin.lastCases ?_ (fun t ↦ ?_) s
      · rw [Fin.snoc_last]; apply Fin.ext; simp
      · rw [Fin.snoc_castSucc, Fin.cast_cast, Fin.cast_eq_self]
  right_inv := fun ⟨idx, i, j⟩ ↦ by
    refine Prod.ext (funext fun t ↦ ?_) (Prod.ext ?_ ?_)
    · dsimp only; rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.cast_cast, Fin.cast_eq_self]
    · dsimp only; rw [Fin.cons_zero, Fin.cast_cast, Fin.cast_eq_self]
    · dsimp only; rw [Fin.cons_last, Fin.snoc_last, Fin.cast_cast, Fin.cast_eq_self]

/-- Extracting multilevel lateral slices from `Matrix.multiSliceTensor B` recovers `B`. -/
@[simp, grind =] theorem multiLateralSlice_multiSliceTensor
    (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    multiLateralSlice (multiSliceTensor B) = B := by
  ext idx i j
  exact congr_arg (fun x : ((t : Fin L) → Fin (p t)) × Fin m × Fin n ↦ B x.1 x.2.1 x.2.2)
    ((multiSliceIndexEquiv m p n).right_inv (idx, i, j))

/-- Reassembling the multilevel lateral slices of `X` via `Matrix.multiSliceTensor` recovers `X`.
-/
@[simp, grind =] theorem multiSliceTensor_multiLateralSlice
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiSliceTensor (multiLateralSlice X) = X := by
  ext θ; exact congr_arg X ((multiSliceIndexEquiv m p n).left_inv θ)

/-- `Matrix.multiSliceTensor` maps `0` to `0`. -/
@[simp, grind =] theorem multiSliceTensor_zero [Zero R] :
    multiSliceTensor (0 : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) = 0 := rfl

/-- `Matrix.multiSliceTensor` preserves addition. -/
theorem multiSliceTensor_add [Add R]
    (B₁ B₂ : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    multiSliceTensor (B₁ + B₂) = multiSliceTensor B₁ + multiSliceTensor B₂ := rfl

/-- `Matrix.multiSliceTensor` preserves subtraction. -/
theorem multiSliceTensor_sub [Sub R]
    (B₁ B₂ : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    multiSliceTensor (B₁ - B₂) = multiSliceTensor B₁ - multiSliceTensor B₂ := rfl

/-- `Matrix.multiSliceTensor` commutes with scalar actions. -/
theorem multiSliceTensor_smul {S : Type*} [SMul S R] (c : S)
    (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) R) :
    multiSliceTensor (c • B) = c • multiSliceTensor B := rfl

/-- `Matrix.multiLateralSlice` maps `0` to `0`. -/
@[simp, grind =] theorem multiLateralSlice_zero [Zero R] :
    multiLateralSlice (0 : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) = 0 := by
  ext idx i j; rfl

/-- `Matrix.multiLateralSlice` preserves addition. -/
theorem multiLateralSlice_add [Add R]
    (X₁ X₂ : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiLateralSlice (X₁ + X₂) = multiLateralSlice X₁ + multiLateralSlice X₂ := by ext idx i j; rfl

/-- `Matrix.multiLateralSlice` preserves subtraction. -/
theorem multiLateralSlice_sub [Sub R]
    (X₁ X₂ : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiLateralSlice (X₁ - X₂) = multiLateralSlice X₁ - multiLateralSlice X₂ := by ext idx i j; rfl

/-- `Matrix.multiLateralSlice` commutes with scalar actions. -/
theorem multiLateralSlice_smul {S : Type*} [SMul S R] (c : S)
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → R) :
    multiLateralSlice (c • X) = c • multiLateralSlice X := by ext idx i j; rfl

end Basic

section Frobenius
variable {L m n : ℕ} {p : Fin L → ℕ}

/-- Squared Frobenius norm of `Matrix.multiSliceTensor B`. -/
theorem sq_frobeniusNorm_multiSliceTensor
    (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (multiSliceTensor B) ^ 2 = ∑ idx : (t : Fin L) → Fin (p t), ‖B idx‖ ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_def]
  simp_rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine (Fintype.sum_equiv (multiSliceIndexEquiv m p n) _
    (fun x ↦ B x.1 x.2.1 x.2.2 * B x.1 x.2.1 x.2.2) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Frobenius norm of `Matrix.multiSliceTensor B`. -/
theorem frobeniusNorm_multiSliceTensor
    (B : ((t : Fin L) → Fin (p t)) → Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (multiSliceTensor B) = Real.sqrt (∑ idx : (t : Fin L) → Fin (p t), ‖B idx‖ ^ 2) :=
  by rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), sq_frobeniusNorm_multiSliceTensor]

/-- Sum of squared Frobenius norms across all `L`-level lateral slices of `X`. -/
theorem sum_frobenius_norm_sq_multiLateralSlice
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    (∑ idx : (t : Fin L) → Fin (p t), ‖multiLateralSlice X idx‖ ^ 2) = frobeniusNorm X ^ 2 := by
  rw [← sq_frobeniusNorm_multiSliceTensor, multiSliceTensor_multiLateralSlice]

/-- Squared Frobenius norm isometry for `patternKronSum E (multiLateralSlice X)`. -/
theorem IsFrobOrthonormal.frobenius_norm_sq_patternKronSum_multiLateralSlice {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {E : ((t : Fin L) → Fin (p t)) → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖patternKronSum E (multiLateralSlice X)‖ ^ 2 = frobeniusNorm X ^ 2 := by
  rw [hE.frobenius_norm_sq_patternKronSum, sum_frobenius_norm_sq_multiLateralSlice]

/-- Frobenius norm isometry for `patternKronSum E (multiLateralSlice X)`. -/
theorem IsFrobOrthonormal.frobenius_norm_patternKronSum_multiLateralSlice {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {E : ((t : Fin L) → Fin (p t)) → Matrix ι₁ ι₂ ℝ}
    (hE : IsFrobOrthonormal E) (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖patternKronSum E (multiLateralSlice X)‖ = frobeniusNorm X := by
  rw [hE.frobenius_norm_patternKronSum, sum_frobenius_norm_sq_multiLateralSlice,
    Real.sqrt_sq (frobeniusNorm_nonneg X)]

/-- Multilevel Kronecker-pattern Frobenius norm isometry across `L` levels. -/
theorem frobenius_norm_patternKronSum_modeKronOp_multiLateralSlice {ι₁ ι₂ : Fin L → Type*}
    [∀ t, Fintype (ι₁ t)] [∀ t, Fintype (ι₂ t)]
    {E : (t : Fin L) → Fin (p t) → Matrix (ι₁ t) (ι₂ t) ℝ}
    (hE : ∀ t : Fin L, IsFrobOrthonormal (E t))
    (X : ((d : Fin (L + 2)) → Fin (multiSliceDims m p n d)) → ℝ) :
    ‖patternKronSum (fun idx ↦ modeKronOp (fun t ↦ E t (idx t))) (multiLateralSlice X)‖ =
      frobeniusNorm X :=
  (IsFrobOrthonormal.modeKronOp hE).frobenius_norm_patternKronSum_multiLateralSlice X

end Frobenius
end MultiLevelSlices

/-! ### 5. Concrete `2 × 2` positive and negative witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`: the normalized diagonal indicator on
`{(0, 0), (1, 1)}` and off-diagonal indicator on `{(0, 1), (1, 0)}` form a Frobenius-orthonormal
family whose `Matrix.patternKronSum` with identity blocks is nonzero. -/
theorem exists_isFrobOrthonormal_normIndicator_fin_two :
    ∃ E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      IsFrobOrthonormal E ∧ patternKronSum E (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
  let S : Fin 2 → Finset (Fin 2 × Fin 2) :=
    fun k ↦ if k = 0 then {(0, 0), (1, 1)} else {(0, 1), (1, 0)}
  have hne : ∀ k : Fin 2, (S k).Nonempty := fun k ↦ by fin_cases k <;> simp [S]
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [Function.onFun, S] at hjk ⊢
  refine ⟨fun k ↦ normIndicator (S k), isFrobOrthonormal_normIndicator hne hdisj, fun hzero ↦ ?_⟩
  have h00 := congr_fun (congr_fun hzero ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (0 : Fin 2))
  simp only [patternKronSum_apply, Fin.sum_univ_two, Fin.isValue, normIndicator_apply, S,
    ↓reduceIte, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at h00
  have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
  simp only [h10, ↓reduceIte] at h00
  have hmem0 : ((0 : Fin 2), (0 : Fin 2)) ∈ ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by decide
  have hmem1 : ((0 : Fin 2), (0 : Fin 2)) ∉ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by decide
  have hcard : ({((0 : Fin 2), (0 : Fin 2)), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 2 := by decide
  rw [ite_eq_left hmem0, ite_eq_right hmem1, add_zero, hcard] at h00
  exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) h00

/-- Negative witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`: the zero family fails
`Matrix.IsFrobOrthonormal`. -/
theorem exists_not_isFrobOrthonormal_fin_two :
    ∃ E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, ¬ IsFrobOrthonormal E :=
  ⟨0, fun hE ↦ by have h0 := hE.norm_eq_one 0; simp at h0⟩

/-- Sharpness witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`: repeating the unit-norm indicator
`normIndicator {(0, 0)}` gives a family in which every matrix has unit Frobenius norm yet
`Matrix.IsFrobOrthonormal` fails because distinct indices are not orthogonal. -/
theorem exists_unit_norm_not_isFrobOrthonormal_fin_two :
    ∃ E : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k, ‖E k‖ = 1) ∧ ¬ IsFrobOrthonormal E := by
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := normIndicator {(0, 0)}
  have hnorm : ‖E₀‖ = 1 := frobenius_norm_normIndicator (Finset.singleton_nonempty _)
  refine ⟨fun _ ↦ E₀, fun _ ↦ hnorm, fun hE ↦ ?_⟩
  have h01 : ⟪E₀, E₀⟫_ℝ = 0 := hE.inner_eq_zero (j := (0 : Fin 2)) (k := (1 : Fin 2)) (by decide)
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow] at h01
  exact one_ne_zero h01

end Witnesses
end Matrix
