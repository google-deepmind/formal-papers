/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Conjugate-Equivariant Subspaces, Conjugate-Permutation-Invariant Matrices, and Diagonal Similarity

Real subspaces of `ι → ℂ` fixed by the conjugate-permutation involution `v ↦ star ∘ v ∘ σ`,
conjugate-permutation-invariant matrices preserving these subspaces, unconditional and full-space
eigenvalue reality, negative diagonal similarity transformations, scaled equivariant subspaces with
real unconjugated bilinear pairings, and symmetric-matrix `dotProduct` orthogonality over integral
domains.

## Main declarations

* **Conjugate-equivariant subspaces**: `Matrix.conjInvolutionSubmodule`,
  `Matrix.conjInvolutionDecomp`, `Matrix.existsUnique_mem_conjInvolutionSubmodule_add_I_smul`,
  `Matrix.isCompl_conjInvolutionSubmodule_map_I_smul`, `Matrix.finrank_conjInvolutionSubmodule`.
* **Conjugate-permutation-invariant matrices and eigenvalue reality**:
  `Matrix.IsConjPermInvariant`, `Matrix.isConjPermInvariant_iff_forall_mulVec_mem`,
  `Matrix.star_eigenvalue_eq_self_of_mem_conjInvolutionSubmodule`,
  `Matrix.eigenvalue_im_eq_zero_of_mem_conjInvolutionSubmodule`,
  `Matrix.IsHermitian.star_eigenvalue_eq_self`, `Matrix.IsHermitian.eigenvalue_im_eq_zero`.
* **Symmetric `dotProduct` orthogonality, diagonal similarity, and scaled subspaces**:
  `Matrix.IsSymm.mulVec_dotProduct`, `Matrix.IsSymm.dotProduct_eq_zero_of_mulVec_eq_smul`,
  `Matrix.negDiagConj`, `Matrix.negDiagConj_eq_neg_diagonal_inv_mul`,
  `Matrix.negDiagConj_mulVec_eq_smul_iff`, `Matrix.isSymm_negDiagConj_iff`,
  `Matrix.eigenvalue_im_eq_zero_of_isSymm_negDiagConj`, `Matrix.diagScaleMap`,
  `Matrix.scaledConjInvolutionSubmodule`, `Matrix.scaledConjInvolutionSubmodule_eq_map_inv`,
  `Matrix.scaledConjInvolutionEquiv`, `Matrix.finrank_scaledConjInvolutionSubmodule`,
  `Matrix.negDiagConj_mulVec_mem_scaledConjInvolutionSubmodule`,
  `Matrix.star_dotProduct_eq_self_of_mem_scaledConjInvolutionSubmodule`,
  `Matrix.im_dotProduct_eq_zero_of_mem_scaledConjInvolutionSubmodule`.
* **Sharpness counterexamples and witnesses**:
  `Matrix.exists_isConjPermInvariant_eigenvector_im_ne_zero`,
  `Matrix.conjInvolutionSubmodule_swap_fin_two_witness`,
  `Matrix.isConjPermInvariant_swap_fin_two_witness`,
  `Matrix.scaledConjInvolutionSubmodule_fin_two_witness`,
  `Matrix.exists_mem_scaledConjInvolutionSubmodule_dotProduct_im_ne_zero`,
  `Matrix.negDiagConj_symmetrization_fin_two_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Conjugate-Equivariant Real Subspaces -/

section ConjInvolutionSubmodule

variable {ι : Type*}

/-- The real subspace `{v : ι → ℂ | ∀ i, star (v i) = v (σ i)}` equivariant under complex
conjugation and an index bijection `σ : ι ≃ ι`. -/
def conjInvolutionSubmodule (σ : ι ≃ ι) : Submodule ℝ (ι → ℂ) where
  carrier := {v : ι → ℂ | ∀ i, star (v i) = v (σ i)}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun hu hv i ↦ by simp [hu i, hv i]
  smul_mem' := fun r v hv i ↦ by simp [Complex.real_smul, hv i]

theorem conjInvolutionSubmodule_def (σ : ι ≃ ι) :
    (conjInvolutionSubmodule σ : Set (ι → ℂ)) = {v : ι → ℂ | ∀ i, star (v i) = v (σ i)} := rfl

@[simp, grind =]
theorem mem_conjInvolutionSubmodule_iff {σ : ι ≃ ι} {v : ι → ℂ} :
    v ∈ conjInvolutionSubmodule σ ↔ ∀ i, star (v i) = v (σ i) := Iff.rfl

theorem conjInvolutionSubmodule_coe_star {σ : ι ≃ ι} (v : conjInvolutionSubmodule σ) (i : ι) :
    star ((v : ι → ℂ) i) = (v : ι → ℂ) (σ i) := v.property i

theorem conjInvolutionSubmodule_coe_starRingEnd {σ : ι ≃ ι} (v : conjInvolutionSubmodule σ)
    (i : ι) : starRingEnd ℂ ((v : ι → ℂ) i) = (v : ι → ℂ) (σ i) := v.property i

theorem conjInvolutionSubmodule_apply_eq_star {σ : ι ≃ ι} (hσ : Function.Involutive σ)
    {v : ι → ℂ} (hv : v ∈ conjInvolutionSubmodule σ) (i : ι) : v i = star (v (σ i)) := by
  rw [hv (σ i), hσ i]

/-- Any component at a fixed point `σ i = i` of a vector in `conjInvolutionSubmodule σ` is real. -/
theorem im_eq_zero_of_mem_conjInvolutionSubmodule_of_fixed {σ : ι ≃ ι} {v : ι → ℂ}
    (hv : v ∈ conjInvolutionSubmodule σ) {i : ι} (hi : σ i = i) : (v i).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def, hi] using hv i)

theorem mem_conjInvolutionSubmodule_refl_iff {v : ι → ℂ} :
    v ∈ conjInvolutionSubmodule (Equiv.refl ι) ↔ ∀ i, (v i).im = 0 := by
  simp [Complex.star_def, Complex.conj_eq_iff_im]

/-- For an involution `σ`, `conjInvolutionSubmodule σ` is a real form of `ι → ℂ`: the explicit
`ℝ`-linear isomorphism `(u, w) ↦ u + I • w` has explicit inverse
`v ↦ ((v + star ∘ v ∘ σ) / 2, (v - star ∘ v ∘ σ) / (2 * I))`. -/
noncomputable def conjInvolutionDecomp {σ : ι ≃ ι} (hσ : Function.Involutive σ) :
    (conjInvolutionSubmodule σ × conjInvolutionSubmodule σ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun p := (p.1 : ι → ℂ) + Complex.I • (p.2 : ι → ℂ)
  map_add' p q := by ext i; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring
  map_smul' r p := by ext i; simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
    Pi.add_apply, Pi.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]; ring
  invFun v :=
    (⟨fun i ↦ (v i + star (v (σ i))) / 2, fun i ↦ by simp [hσ i, add_comm]⟩,
     ⟨fun i ↦ (v i - star (v (σ i))) / (2 * Complex.I), fun i ↦ by
        have h1 : star ((v i - star (v (σ i))) / (2 * Complex.I)) =
            (star (v i) - v (σ i)) / (-(2 * Complex.I)) := by simp [Complex.star_def]
        dsimp only
        rw [h1, hσ i, div_neg, ← neg_div, neg_sub]⟩)
  left_inv p := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hstar : ∀ i, star ((p.1 : ι → ℂ) (σ i) + Complex.I * (p.2 : ι → ℂ) (σ i)) =
        (p.1 : ι → ℂ) i - Complex.I * (p.2 : ι → ℂ) i := fun i ↦ by
      simp [Complex.star_def, p.1.property (σ i), p.2.property (σ i), hσ i, sub_eq_add_neg]
    ext i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstar i]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstar i]; field_simp [h2I]; ring
  right_inv v := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h2I]; ring

@[simp]
theorem conjInvolutionDecomp_apply {σ : ι ≃ ι} (hσ : Function.Involutive σ)
    (p : conjInvolutionSubmodule σ × conjInvolutionSubmodule σ) :
    conjInvolutionDecomp hσ p = (p.1 : ι → ℂ) + Complex.I • (p.2 : ι → ℂ) := rfl

@[simp]
theorem conjInvolutionDecomp_symm_apply_fst {σ : ι ≃ ι} (hσ : Function.Involutive σ) (v : ι → ℂ)
    (i : ι) : (((conjInvolutionDecomp hσ).symm v).1 : ι → ℂ) i = (v i + star (v (σ i))) / 2 := rfl

@[simp]
theorem conjInvolutionDecomp_symm_apply_snd {σ : ι ≃ ι} (hσ : Function.Involutive σ) (v : ι → ℂ)
    (i : ι) :
    (((conjInvolutionDecomp hσ).symm v).2 : ι → ℂ) i = (v i - star (v (σ i))) / (2 * Complex.I) :=
  rfl

/-- Every vector `v : ι → ℂ` decomposes uniquely as `u + I • w` with
`u, w ∈ conjInvolutionSubmodule σ` whenever `σ` is an involution. -/
theorem existsUnique_mem_conjInvolutionSubmodule_add_I_smul {σ : ι ≃ ι}
    (hσ : Function.Involutive σ) (v : ι → ℂ) :
    ∃! p : (ι → ℂ) × (ι → ℂ),
      p.1 ∈ conjInvolutionSubmodule σ ∧ p.2 ∈ conjInvolutionSubmodule σ ∧
        v = p.1 + Complex.I • p.2 := by
  let q := (conjInvolutionDecomp hσ).symm v
  refine ⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property,
    ((conjInvolutionDecomp hσ).apply_symm_apply v).symm⟩, ?_⟩
  rintro ⟨u, w⟩ ⟨hu, hw, hvw⟩
  have hEq : conjInvolutionDecomp hσ (⟨u, hu⟩, ⟨w, hw⟩) = conjInvolutionDecomp hσ q := by
    rw [conjInvolutionDecomp_apply, ← hvw, (conjInvolutionDecomp hσ).apply_symm_apply v]
  have hInj := (conjInvolutionDecomp hσ).injective hEq
  exact Prod.ext (congrArg (fun x ↦ (x.1 : ι → ℂ)) hInj) (congrArg (fun x ↦ (x.2 : ι → ℂ)) hInj)

/-- For an involution `σ`, `conjInvolutionSubmodule σ` and its image under multiplication by `I`
are complementary real subspaces of `ι → ℂ`. -/
theorem isCompl_conjInvolutionSubmodule_map_I_smul {σ : ι ≃ ι} (hσ : Function.Involutive σ) :
    IsCompl (conjInvolutionSubmodule σ)
      ((conjInvolutionSubmodule σ).map (DistribSMul.toLinearMap ℝ (ι → ℂ) Complex.I)) := by
  refine ⟨Submodule.disjoint_def.mpr fun v hv hIv ↦ ?_,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ ?_⟩
  · rcases Submodule.mem_map.mp hIv with ⟨w, hw, rfl⟩
    have hEq : conjInvolutionDecomp hσ (⟨Complex.I • w, hv⟩, 0) =
        conjInvolutionDecomp hσ (0, ⟨w, hw⟩) := by simp
    simpa using congrArg (fun x ↦ (x.1 : ι → ℂ)) ((conjInvolutionDecomp hσ).injective hEq)
  · rcases (existsUnique_mem_conjInvolutionSubmodule_add_I_smul hσ v).exists with
      ⟨⟨u, w⟩, hu, hw, rfl⟩
    exact Submodule.add_mem_sup hu (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)

/-- For a finite index set `ι` and an involution `σ : ι ≃ ι`, the real dimension of
`conjInvolutionSubmodule σ` equals `Fintype.card ι`. -/
theorem finrank_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι} (hσ : Function.Involutive σ) :
    Module.finrank ℝ (conjInvolutionSubmodule σ) = Fintype.card ι := by
  have hEq : Module.finrank ℝ (conjInvolutionSubmodule σ × conjInvolutionSubmodule σ) =
      Module.finrank ℝ (ι → ℂ) := (conjInvolutionDecomp hσ).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex] at hEq
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hEq
  omega

end ConjInvolutionSubmodule

/-! ### 2. Conjugate-Permutation-Invariant Matrices and Eigenvalue Reality -/

section ConjPermInvariant

variable {ι α : Type*}

/-- A square matrix `A` over a star type is conjugate-permutation-invariant with respect to
`σ : ι ≃ ι` if `star (A i j) = A (σ i) (σ j)` for all `i, j`. -/
def IsConjPermInvariant [Star α] (σ : ι ≃ ι) (A : Matrix ι ι α) : Prop :=
  ∀ i j, star (A i j) = A (σ i) (σ j)

theorem isConjPermInvariant_def [Star α] (σ : ι ≃ ι) (A : Matrix ι ι α) :
    IsConjPermInvariant σ A ↔ ∀ i j, star (A i j) = A (σ i) (σ j) := Iff.rfl

@[simp, grind =]
theorem isConjPermInvariant_iff [Star α] {σ : ι ≃ ι} {A : Matrix ι ι α} :
    IsConjPermInvariant σ A ↔ ∀ i j, star (A i j) = A (σ i) (σ j) := Iff.rfl

theorem isConjPermInvariant_zero [AddMonoid α] [StarAddMonoid α] (σ : ι ≃ ι) :
    IsConjPermInvariant σ (0 : Matrix ι ι α) := fun _ _ ↦ by simp

theorem isConjPermInvariant_one [DecidableEq ι] [Semiring α] [StarRing α] (σ : ι ≃ ι) :
    IsConjPermInvariant σ (1 : Matrix ι ι α) := fun i j ↦ by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun heq ↦ h (σ.injective heq))]

theorem IsConjPermInvariant.add [AddMonoid α] [StarAddMonoid α] {σ : ι ≃ ι} {A B : Matrix ι ι α}
    (hA : IsConjPermInvariant σ A) (hB : IsConjPermInvariant σ B) :
    IsConjPermInvariant σ (A + B) := fun i j ↦ by simp [hA i j, hB i j]

theorem IsConjPermInvariant.neg [AddGroup α] [StarAddMonoid α] {σ : ι ≃ ι} {A : Matrix ι ι α}
    (hA : IsConjPermInvariant σ A) : IsConjPermInvariant σ (-A) := fun i j ↦ by simp [hA i j]

theorem IsConjPermInvariant.sub [AddGroup α] [StarAddMonoid α] {σ : ι ≃ ι} {A B : Matrix ι ι α}
    (hA : IsConjPermInvariant σ A) (hB : IsConjPermInvariant σ B) :
    IsConjPermInvariant σ (A - B) := fun i j ↦ by simp [hA i j, hB i j]

theorem IsConjPermInvariant.transpose [Star α] {σ : ι ≃ ι} {A : Matrix ι ι α}
    (hA : IsConjPermInvariant σ A) : IsConjPermInvariant σ Aᵀ := fun i j ↦ hA j i

theorem IsConjPermInvariant.conjTranspose [InvolutiveStar α] {σ : ι ≃ ι} {A : Matrix ι ι α}
    (hA : IsConjPermInvariant σ A) : IsConjPermInvariant σ Aᴴ := fun i j ↦ by
  simp [Matrix.conjTranspose_apply, ← hA j i]

theorem IsConjPermInvariant.mul [Fintype ι] [CommSemiring α] [StarRing α] {σ : ι ≃ ι}
    {A B : Matrix ι ι α} (hA : IsConjPermInvariant σ A) (hB : IsConjPermInvariant σ B) :
    IsConjPermInvariant σ (A * B) := fun i j ↦ by
  simp only [Matrix.mul_apply, star_sum, star_mul']
  calc
    ∑ k, star (A i k) * star (B k j) = ∑ k, A (σ i) (σ k) * B (σ k) (σ j) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hA i k, hB k j]
    _ = ∑ k, A (σ i) k * B k (σ j) := Equiv.sum_comp σ (fun k ↦ A (σ i) k * B k (σ j))

theorem IsConjPermInvariant.smul_real {σ : ι ≃ ι} {A : Matrix ι ι ℂ}
    (hA : IsConjPermInvariant σ A) (r : ℝ) : IsConjPermInvariant σ (r • A) := fun i j ↦ by
  simp [Complex.real_smul, hA i j]

theorem isConjPermInvariant_refl_iff {A : Matrix ι ι ℂ} :
    IsConjPermInvariant (Equiv.refl ι) A ↔ ∀ i j, (A i j).im = 0 := by
  simp [Complex.star_def, Complex.conj_eq_iff_im]

/-- A conjugate-permutation-invariant complex matrix preserves `conjInvolutionSubmodule σ`. -/
theorem IsConjPermInvariant.mulVec_mem_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {v : ι → ℂ}
    (hv : v ∈ conjInvolutionSubmodule σ) : A *ᵥ v ∈ conjInvolutionSubmodule σ := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
  calc
    ∑ j, star (A i j) * star (v j) = ∑ j, A (σ i) (σ j) * v (σ j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hA i j, hv j]
    _ = ∑ j, A (σ i) j * v j := Equiv.sum_comp σ (fun j ↦ A (σ i) j * v j)

/-- For a finite index set `ι` and an involution `σ : ι ≃ ι`, a complex matrix `A` is
conjugate-permutation-invariant if and only if it leaves `conjInvolutionSubmodule σ` invariant. -/
theorem isConjPermInvariant_iff_forall_mulVec_mem [Fintype ι] {σ : ι ≃ ι}
    (hσ : Function.Involutive σ) {A : Matrix ι ι ℂ} :
    IsConjPermInvariant σ A ↔
      ∀ v ∈ conjInvolutionSubmodule σ, A *ᵥ v ∈ conjInvolutionSubmodule σ := by
  classical
  refine ⟨fun hA _ hv ↦ hA.mulVec_mem_conjInvolutionSubmodule hv, fun hInv i j ↦ ?_⟩
  let v₁ : ι → ℂ := Pi.single j (1 : ℂ) + Pi.single (σ j) (1 : ℂ)
  let v₂ : ι → ℂ := Pi.single j Complex.I + Pi.single (σ j) (-Complex.I)
  have hkj : ∀ k, (σ k = j) ↔ (k = σ j) := fun k ↦
    ⟨fun h ↦ by rw [← h, hσ k], fun h ↦ by rw [h, hσ j]⟩
  have hv₁ : v₁ ∈ conjInvolutionSubmodule σ := fun k ↦ by
    dsimp only [v₁, Pi.add_apply]
    simp only [Pi.single_apply, star_add, hkj k, σ.injective.eq_iff]
    split_ifs <;> simp
  have hv₂ : v₂ ∈ conjInvolutionSubmodule σ := fun k ↦ by
    dsimp only [v₂, Pi.add_apply]
    simp only [Pi.single_apply, star_add, hkj k, σ.injective.eq_iff]
    split_ifs <;> simp [Complex.star_def, add_comm]
  have heq₁ : star (A i j) + star (A i (σ j)) = A (σ i) j + A (σ i) (σ j) := by
    have h := hInv v₁ hv₁ i
    simpa [v₁, Matrix.mulVec_add, Matrix.mulVec_single, Matrix.col_apply] using h
  have heq₂ : star (A i j) - star (A i (σ j)) = A (σ i) (σ j) - A (σ i) j := by
    have h := congrArg (· * Complex.I) (hInv v₂ hv₂ i)
    simp only [v₂, Matrix.mulVec_add, Matrix.mulVec_single, Matrix.col_apply, Pi.add_apply,
      Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      star_add, star_mul', star_neg, Complex.star_def, Complex.conj_I] at h
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      star (A i j) - star (A i (σ j))
          = (star (A i j) * -Complex.I + star (A i (σ j)) * Complex.I) * Complex.I := by
              rw [add_mul, mul_assoc, mul_assoc, neg_mul, hI2]; ring
      _ = (A (σ i) j * Complex.I + A (σ i) (σ j) * -Complex.I) * Complex.I := by
            simpa [Complex.star_def] using h
      _ = A (σ i) (σ j) - A (σ i) j := by
            rw [add_mul, mul_assoc, mul_assoc, neg_mul, hI2]; ring
  have h2 : (2 : ℂ) * star (A i j) = (2 : ℂ) * A (σ i) (σ j) := by
    calc
      (2 : ℂ) * star (A i j)
          = (star (A i j) + star (A i (σ j))) + (star (A i j) - star (A i (σ j))) := by ring
      _ = (A (σ i) j + A (σ i) (σ j)) + (A (σ i) (σ j) - A (σ i) j) := by rw [heq₁, heq₂]
      _ = (2 : ℂ) * A (σ i) (σ j) := by ring
  exact mul_left_cancel₀ two_ne_zero h2

/-- Unconditional eigenvalue reality on `conjInvolutionSubmodule σ \ {0}`: if `A` is
conjugate-permutation-invariant for `σ : ι ≃ ι` (without requiring any fixed point of `σ`), every
eigenvalue admitting a nonzero eigenvector in `conjInvolutionSubmodule σ` is self-conjugate. -/
theorem star_eigenvalue_eq_self_of_mem_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {v : ι → ℂ} {α : ℂ}
    (hv_mem : v ∈ conjInvolutionSubmodule σ) (hv_ne : v ≠ 0) (heig : A *ᵥ v = α • v) :
    star α = α := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
  have hAv := hA.mulVec_mem_conjInvolutionSubmodule hv_mem i
  rw [heig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', hv_mem i] at hAv
  exact mul_right_cancel₀ (hv_mem i ▸ star_ne_zero.mpr hi) hAv

/-- Unconditional imaginary-part vanishing of eigenvalues admitting a nonzero eigenvector in
`conjInvolutionSubmodule σ`. -/
theorem eigenvalue_im_eq_zero_of_mem_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {v : ι → ℂ} {α : ℂ}
    (hv_mem : v ∈ conjInvolutionSubmodule σ) (hv_ne : v ≠ 0) (heig : A *ᵥ v = α • v) :
    α.im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Complex.star_def] using
      star_eigenvalue_eq_self_of_mem_conjInvolutionSubmodule hA hv_mem hv_ne heig

private lemma star_dotProduct_self_ne_zero [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  intro hzero
  have hre : (star v ⬝ᵥ v).re = 0 := congrArg Complex.re hzero
  have hsum : (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
    change Complex.reAddGroupHom (∑ i, star (v i) * v i) = ∑ i, Complex.normSq (v i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.star_def, Complex.normSq_apply]
  rw [hsum] at hre
  exact ne_of_gt (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩) hre

/-- Every eigenvalue of a complex Hermitian matrix is self-conjugate. -/
theorem IsHermitian.star_eigenvalue_eq_self [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {v : ι → ℂ} {α : ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = α • v) : star α = α := by
  have hself : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (A *ᵥ v)) = star (A *ᵥ v) ⬝ᵥ v := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Aᴴ *ᵥ v) := (Matrix.dotProduct_mulVec (star v) Aᴴ v).symm
      _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hA.eq]
  have hnorm_real : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    simp [dotProduct, star_sum, star_mul', mul_comm]
  rw [heig, dotProduct_smul, smul_eq_mul, star_mul', hnorm_real] at hself
  exact mul_right_cancel₀ (star_dotProduct_self_ne_zero hv) hself

/-- Every eigenvalue of a complex Hermitian matrix has zero imaginary part. -/
theorem IsHermitian.eigenvalue_im_eq_zero [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {v : ι → ℂ} {α : ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = α • v) : α.im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Complex.star_def] using hA.star_eigenvalue_eq_self hv heig

end ConjPermInvariant

/-! ### 3. Symmetric `dotProduct` Orthogonality, Diagonal Similarity, and Scaled Subspaces -/

section SymmDotProduct

variable {ι R : Type*}

/-- A symmetric matrix over a commutative semiring is self-adjoint with respect to the unconjugated
`dotProduct` bilinear form: `(A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w)`. -/
theorem IsSymm.mulVec_dotProduct [Fintype ι] [CommSemiring R] {A : Matrix ι ι R} (hA : A.IsSymm)
    (v w : ι → R) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_comm, hA.dotProduct_mulVec_comm]

/-- Eigenvectors of a symmetric matrix over an integral domain corresponding to distinct
eigenvalues are orthogonal with respect to the unconjugated `dotProduct` bilinear form. -/
theorem IsSymm.dotProduct_eq_zero_of_mulVec_eq_smul [CommRing R] [IsDomain R] [Fintype ι]
    {A : Matrix ι ι R} (hA : A.IsSymm) {v w : ι → R} {α β : R}
    (hv : A *ᵥ v = α • v) (hw : A *ᵥ w = β • w) (hαβ : α ≠ β) : v ⬝ᵥ w = 0 := by
  have h : (α - β) * (v ⬝ᵥ w) = 0 := by
    have h1 : (A *ᵥ v) ⬝ᵥ w = α * (v ⬝ᵥ w) := by rw [hv, smul_dotProduct, smul_eq_mul]
    have h2 : v ⬝ᵥ (A *ᵥ w) = β * (v ⬝ᵥ w) := by rw [hw, dotProduct_smul, smul_eq_mul]
    rw [sub_mul, h1.symm.trans ((hA.mulVec_dotProduct v w).trans h2), sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hαβ)

end SymmDotProduct

section NegDiagConj

variable {ι K : Type*} [Field K]

/-- Negative diagonal similarity conjugation of `A : Matrix ι ι K` by `d : ι → K`, with entries
`-(d i)⁻¹ * A i j * d j`, i.e., `-(diagonal d⁻¹ * A * diagonal d)`. -/
def negDiagConj (A : Matrix ι ι K) (d : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j ↦ -(d i)⁻¹ * A i j * d j

theorem negDiagConj_def (A : Matrix ι ι K) (d : ι → K) :
    negDiagConj A d = Matrix.of fun i j ↦ -(d i)⁻¹ * A i j * d j := rfl

@[simp, grind =]
theorem negDiagConj_apply (A : Matrix ι ι K) (d : ι → K) (i j : ι) :
    negDiagConj A d i j = -(d i)⁻¹ * A i j * d j := rfl

/-- Matrix-product expression for `negDiagConj A d`. -/
theorem negDiagConj_eq_neg_diagonal_inv_mul [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (d : ι → K) :
    negDiagConj A d = -(diagonal (fun i ↦ (d i)⁻¹) * A * diagonal d) := by
  ext i j
  simp [negDiagConj_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Action of `negDiagConj A d` on a diagonally rescaled vector `i ↦ (d i)⁻¹ * v i`. -/
theorem negDiagConj_mulVec [Fintype ι] {A : Matrix ι ι K} {d : ι → K} (hd : ∀ i, d i ≠ 0)
    (v : ι → K) :
    negDiagConj A d *ᵥ (fun i ↦ (d i)⁻¹ * v i) = fun i ↦ -(d i)⁻¹ * (A *ᵥ v) i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, negDiagConj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    -(d i)⁻¹ * A i j * d j * ((d j)⁻¹ * v j)
        = -(d i)⁻¹ * (A i j * (d j * (d j)⁻¹) * v j) := by ring
    _ = -(d i)⁻¹ * (A i j * v j) := by rw [mul_inv_cancel₀ (hd j), mul_one]

/-- Exact eigenpair correspondence under negative diagonal similarity: `v` is a `(-α)`-eigenvector
of `A` if and only if `i ↦ (d i)⁻¹ * v i` is an `α`-eigenvector of `negDiagConj A d`. -/
theorem negDiagConj_mulVec_eq_smul_iff [Fintype ι] {A : Matrix ι ι K} {d : ι → K}
    (hd : ∀ i, d i ≠ 0) {v : ι → K} {α : K} :
    A *ᵥ v = (-α) • v ↔
      negDiagConj A d *ᵥ (fun i ↦ (d i)⁻¹ * v i) = α • (fun i ↦ (d i)⁻¹ * v i) := by
  rw [negDiagConj_mulVec hd]
  constructor
  · intro h; ext i; have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi]; ring
  · intro h; ext i; have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (hd i)))
    calc -(d i)⁻¹ * (A *ᵥ v) i = α * ((d i)⁻¹ * v i) := hi
      _ = -(d i)⁻¹ * (-α * v i) := by ring

/-- Dual eigenpair correspondence for `negDiagConj A d` acting directly on `w`. -/
theorem negDiagConj_mulVec_eq_smul_iff_mul [Fintype ι] {A : Matrix ι ι K} {d : ι → K}
    (hd : ∀ i, d i ≠ 0) {w : ι → K} {α : K} :
    A *ᵥ (fun i ↦ d i * w i) = (-α) • (fun i ↦ d i * w i) ↔ negDiagConj A d *ᵥ w = α • w := by
  have hw : (fun i ↦ (d i)⁻¹ * (d i * w i)) = w := by ext i; rw [inv_mul_cancel_left₀ (hd i)]
  simpa [hw] using negDiagConj_mulVec_eq_smul_iff (A := A) hd (v := fun i ↦ d i * w i) (α := α)

/-- Characterization of symmetry of `negDiagConj A d` for nonvanishing `d`. -/
theorem isSymm_negDiagConj_iff {A : Matrix ι ι K} {d : ι → K} (hd : ∀ i, d i ≠ 0) :
    (negDiagConj A d).IsSymm ↔ ∀ i j, d i ^ 2 * A j i = d j ^ 2 * A i j := by
  rw [Matrix.IsSymm.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [negDiagConj_apply]
  have hdi : d i ≠ 0 := hd i
  have hdj : d j ≠ 0 := hd j
  constructor
  · intro h
    have hmul := congrArg (· * -(d i * d j)) h
    field_simp [hdi, hdj] at hmul
    rw [mul_comm (d i ^ 2)]
    exact hmul
  · intro h
    field_simp [hdi, hdj]
    rw [neg_inj, mul_comm (A j i), h, mul_comm (d j ^ 2)]

end NegDiagConj

section ComplexNegDiagConjAndScaled

variable {ι : Type*}

/-- A real matrix whose negative diagonal conjugation by a real vector is symmetric is Hermitian
after conjugation. -/
theorem isHermitian_negDiagConj_of_isSymm {A : Matrix ι ι ℂ} {d : ι → ℂ}
    (hd_real : ∀ i, (d i).im = 0) (hA_real : ∀ i j, (A i j).im = 0)
    (hsym : (negDiagConj A d).IsSymm) : (negDiagConj A d).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  rw [hsym.apply i j]
  have hdi : star (d i) = d i := by
    simpa [Complex.star_def] using Complex.conj_eq_iff_im.mpr (hd_real i)
  have hdj : star (d j) = d j := by
    simpa [Complex.star_def] using Complex.conj_eq_iff_im.mpr (hd_real j)
  have hAij : star (A i j) = A i j := by
    simpa [Complex.star_def] using Complex.conj_eq_iff_im.mpr (hA_real i j)
  simp only [negDiagConj_apply, star_mul', star_neg, star_inv₀, hdi, hdj, hAij]

/-- Full-space eigenvalue reality via real diagonal symmetrization: if `A` has real entries and
`negDiagConj A d` is symmetric for a nonvanishing real scaling vector `d`, then every eigenvalue of
`A` over `ι → ℂ` has zero imaginary part. -/
theorem eigenvalue_im_eq_zero_of_isSymm_negDiagConj [Fintype ι] {A : Matrix ι ι ℂ} {d : ι → ℂ}
    (hd : ∀ i, (d i).im = 0 ∧ d i ≠ 0) (hA_real : ∀ i j, (A i j).im = 0)
    (hsym : (negDiagConj A d).IsSymm) {v : ι → ℂ} {α : ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = α • v) :
    α.im = 0 := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).2
  have hH : (negDiagConj A d).IsHermitian :=
    isHermitian_negDiagConj_of_isSymm (fun i ↦ (hd i).1) hA_real hsym
  let w : ι → ℂ := fun i ↦ (d i)⁻¹ * v i
  have hw_ne : w ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨i, mul_ne_zero (inv_ne_zero (hd_ne i)) hi⟩
  have hw_eig : negDiagConj A d *ᵥ w = (-α) • w :=
    (negDiagConj_mulVec_eq_smul_iff hd_ne).mp (by simpa using heig)
  simpa using hH.eigenvalue_im_eq_zero hw_ne hw_eig

/-- Coordinatewise diagonal multiplication by `d : ι → ℂ` as an `ℝ`-linear endomorphism of
`ι → ℂ`. -/
def diagScaleMap (d : ι → ℂ) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun v i := d i * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r v := by ext i; simp [Complex.real_smul]; ring

theorem diagScaleMap_def (d : ι → ℂ) (v : ι → ℂ) (i : ι) :
    diagScaleMap d v i = d i * v i := rfl

@[simp, grind =]
theorem diagScaleMap_apply (d : ι → ℂ) (v : ι → ℂ) (i : ι) :
    diagScaleMap d v i = d i * v i := rfl

/-- The diagonally scaled conjugate-equivariant real subspace
`{v : ι → ℂ | (fun i ↦ d i * v i) ∈ conjInvolutionSubmodule σ}`. -/
def scaledConjInvolutionSubmodule (σ : ι ≃ ι) (d : ι → ℂ) : Submodule ℝ (ι → ℂ) where
  carrier := {v : ι → ℂ | (fun i ↦ d i * v i) ∈ conjInvolutionSubmodule σ}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun hu hv i ↦ by simp only [Pi.add_apply, mul_add, star_add]; rw [hu i, hv i]
  smul_mem' := fun r v hv i ↦ by
    simp only [Pi.smul_apply, Complex.real_smul]
    calc
      star (d i * ((r : ℂ) * v i)) = (r : ℂ) * star (d i * v i) := by
        simp [mul_left_comm, mul_comm]
      _ = (r : ℂ) * (d (σ i) * v (σ i)) := by rw [hv i]
      _ = d (σ i) * ((r : ℂ) * v (σ i)) := by ring

theorem scaledConjInvolutionSubmodule_def (σ : ι ≃ ι) (d : ι → ℂ) :
    (scaledConjInvolutionSubmodule σ d : Set (ι → ℂ)) =
      {v : ι → ℂ | (fun i ↦ d i * v i) ∈ conjInvolutionSubmodule σ} := rfl

@[simp, grind =]
theorem mem_scaledConjInvolutionSubmodule_iff {σ : ι ≃ ι} {d : ι → ℂ} {v : ι → ℂ} :
    v ∈ scaledConjInvolutionSubmodule σ d ↔
      (fun i ↦ d i * v i) ∈ conjInvolutionSubmodule σ := Iff.rfl

theorem mem_scaledConjInvolutionSubmodule_iff_forall {σ : ι ≃ ι} {d : ι → ℂ} {v : ι → ℂ} :
    v ∈ scaledConjInvolutionSubmodule σ d ↔
      ∀ i, star (d i * v i) = d (σ i) * v (σ i) := Iff.rfl

/-- For nonvanishing `d`, `scaledConjInvolutionSubmodule σ d` is the image of
`conjInvolutionSubmodule σ` under coordinatewise multiplication by `d⁻¹`. -/
theorem scaledConjInvolutionSubmodule_eq_map_inv {σ : ι ≃ ι} {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    scaledConjInvolutionSubmodule σ d =
      (conjInvolutionSubmodule σ).map (diagScaleMap fun i ↦ (d i)⁻¹) := by
  ext v
  simp only [mem_scaledConjInvolutionSubmodule_iff, Submodule.mem_map]
  constructor
  · intro hv; exact ⟨fun i ↦ d i * v i, hv, by ext i; simp [inv_mul_cancel_left₀ (hd i)]⟩
  · rintro ⟨u, hu, rfl⟩
    have hEq : (fun i ↦ d i * diagScaleMap (fun i ↦ (d i)⁻¹) u i) = u := by
      ext i; simp [mul_inv_cancel_left₀ (hd i)]
    rwa [hEq]

/-- Explicit `ℝ`-linear isomorphism between `conjInvolutionSubmodule σ` and
`scaledConjInvolutionSubmodule σ d` for a nonvanishing scaling vector `d`. -/
noncomputable def scaledConjInvolutionEquiv {σ : ι ≃ ι} {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    conjInvolutionSubmodule σ ≃ₗ[ℝ] scaledConjInvolutionSubmodule σ d where
  toFun u := ⟨fun i ↦ (d i)⁻¹ * (u : ι → ℂ) i, by
    rw [mem_scaledConjInvolutionSubmodule_iff]
    have hEq : (fun i ↦ d i * ((d i)⁻¹ * (u : ι → ℂ) i)) = u := by
      ext i; rw [mul_inv_cancel_left₀ (hd i)]
    rw [hEq]; exact u.property⟩
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r u := by ext i; simp [Complex.real_smul]; ring
  invFun v := ⟨fun i ↦ d i * (v : ι → ℂ) i, v.property⟩
  left_inv u := by ext i; simp [mul_inv_cancel_left₀ (hd i)]
  right_inv v := by ext i; simp [inv_mul_cancel_left₀ (hd i)]

@[simp]
theorem scaledConjInvolutionEquiv_apply {σ : ι ≃ ι} {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    (u : conjInvolutionSubmodule σ) (i : ι) :
    (scaledConjInvolutionEquiv (σ := σ) hd u : ι → ℂ) i = (d i)⁻¹ * (u : ι → ℂ) i := rfl

@[simp]
theorem scaledConjInvolutionEquiv_symm_apply {σ : ι ≃ ι} {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    (v : scaledConjInvolutionSubmodule σ d) (i : ι) :
    ((scaledConjInvolutionEquiv (σ := σ) hd).symm v : ι → ℂ) i = d i * (v : ι → ℂ) i := rfl

/-- For a finite index set `ι`, an involution `σ`, and a nonvanishing scaling vector `d`, the real
dimension of `scaledConjInvolutionSubmodule σ d` equals `Fintype.card ι`. -/
theorem finrank_scaledConjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι} (hσ : Function.Involutive σ)
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    Module.finrank ℝ (scaledConjInvolutionSubmodule σ d) = Fintype.card ι := by
  rw [← (scaledConjInvolutionEquiv (σ := σ) hd).finrank_eq, finrank_conjInvolutionSubmodule hσ]

/-- If `A` is conjugate-permutation-invariant for `σ` and `d` is nonvanishing, then
`negDiagConj A d` leaves `scaledConjInvolutionSubmodule σ d` invariant. -/
theorem negDiagConj_mulVec_mem_scaledConjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    {v : ι → ℂ} (hv : v ∈ scaledConjInvolutionSubmodule σ d) :
    negDiagConj A d *ᵥ v ∈ scaledConjInvolutionSubmodule σ d := by
  let u : ι → ℂ := fun i ↦ d i * v i
  have hv_eq : v = fun i ↦ (d i)⁻¹ * u i := by ext i; simp [u, inv_mul_cancel_left₀ (hd i)]
  rw [mem_scaledConjInvolutionSubmodule_iff, hv_eq, negDiagConj_mulVec hd]
  have hEq : (fun i ↦ d i * (-(d i)⁻¹ * (A *ᵥ u) i)) = -(A *ᵥ u) := by
    ext i
    calc d i * (-(d i)⁻¹ * (A *ᵥ u) i) = -(d i * (d i)⁻¹) * (A *ᵥ u) i := by ring
      _ = -(A *ᵥ u) i := by rw [mul_inv_cancel₀ (hd i), neg_one_mul]
  rw [hEq]
  exact Submodule.neg_mem _ (hA.mulVec_mem_conjInvolutionSubmodule hv)

/-- Eigenvalues of `negDiagConj A d` admitting a nonzero eigenvector in
`scaledConjInvolutionSubmodule σ d` have zero imaginary part. -/
theorem eigenvalue_im_eq_zero_of_mem_scaledConjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {A : Matrix ι ι ℂ} (hA : IsConjPermInvariant σ A) {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    {v : ι → ℂ} {α : ℂ} (hv_mem : v ∈ scaledConjInvolutionSubmodule σ d) (hv_ne : v ≠ 0)
    (heig : negDiagConj A d *ᵥ v = α • v) : α.im = 0 := by
  let u : ι → ℂ := fun i ↦ d i * v i
  have hu_ne : u ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨i, mul_ne_zero (hd i) hi⟩
  have hu_eig : A *ᵥ u = (-α) • u := (negDiagConj_mulVec_eq_smul_iff_mul hd).mpr heig
  simpa using eigenvalue_im_eq_zero_of_mem_conjInvolutionSubmodule hA hv_mem hu_ne hu_eig

/-- Reality of the unconjugated bilinear pairing `dotProduct` on `scaledConjInvolutionSubmodule σ d`
when `d` is nonvanishing and its squares satisfy `star (d i ^ 2) = d (σ i) ^ 2`. -/
theorem star_dotProduct_eq_self_of_mem_scaledConjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) (hd2 : ∀ i, star (d i ^ 2) = d (σ i) ^ 2)
    {v w : ι → ℂ} (hv : v ∈ scaledConjInvolutionSubmodule σ d)
    (hw : w ∈ scaledConjInvolutionSubmodule σ d) : star (v ⬝ᵥ w) = v ⬝ᵥ w := by
  have hterm : ∀ i, star (v i * w i) = v (σ i) * w (σ i) := fun i ↦ by
    have hmul : d (σ i) ^ 2 * star (v i * w i) = d (σ i) ^ 2 * (v (σ i) * w (σ i)) := by
      calc
        d (σ i) ^ 2 * star (v i * w i) = star (d i ^ 2) * star (v i * w i) := by rw [hd2 i]
        _ = star (d i ^ 2 * (v i * w i)) := (star_mul' _ _).symm
        _ = star ((d i * v i) * (d i * w i)) := by congr 1; ring
        _ = star (d i * v i) * star (d i * w i) := star_mul' _ _
        _ = (d (σ i) * v (σ i)) * (d (σ i) * w (σ i)) := by rw [hv i, hw i]
        _ = d (σ i) ^ 2 * (v (σ i) * w (σ i)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (hd (σ i))) hmul
  simp only [dotProduct, star_sum]
  calc
    ∑ i, star (v i * w i) = ∑ i, v (σ i) * w (σ i) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ i, v i * w i := Equiv.sum_comp σ (fun i ↦ v i * w i)

/-- Imaginary part of the unconjugated `dotProduct` vanishes on `scaledConjInvolutionSubmodule σ d`
when `d` is nonvanishing and `star (d i ^ 2) = d (σ i) ^ 2`. -/
theorem im_dotProduct_eq_zero_of_mem_scaledConjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) (hd2 : ∀ i, star (d i ^ 2) = d (σ i) ^ 2)
    {v w : ι → ℂ} (hv : v ∈ scaledConjInvolutionSubmodule σ d)
    (hw : w ∈ scaledConjInvolutionSubmodule σ d) : (v ⬝ᵥ w).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Complex.star_def] using
      star_dotProduct_eq_self_of_mem_scaledConjInvolutionSubmodule hd hd2 hv hw

/-- The unconjugated `dotProduct` of two vectors in `conjInvolutionSubmodule σ` is
self-conjugate. -/
theorem star_dotProduct_eq_self_of_mem_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {v w : ι → ℂ} (hv : v ∈ conjInvolutionSubmodule σ) (hw : w ∈ conjInvolutionSubmodule σ) :
    star (v ⬝ᵥ w) = v ⬝ᵥ w :=
  star_dotProduct_eq_self_of_mem_scaledConjInvolutionSubmodule (σ := σ) (d := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (fun _ ↦ by simp)
    (by simpa [mem_scaledConjInvolutionSubmodule_iff] using hv)
    (by simpa [mem_scaledConjInvolutionSubmodule_iff] using hw)

/-- The unconjugated `dotProduct` of two vectors in `conjInvolutionSubmodule σ` has zero imaginary
part. -/
theorem im_dotProduct_eq_zero_of_mem_conjInvolutionSubmodule [Fintype ι] {σ : ι ≃ ι}
    {v w : ι → ℂ} (hv : v ∈ conjInvolutionSubmodule σ) (hw : w ∈ conjInvolutionSubmodule σ) :
    (v ⬝ᵥ w).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    simpa [Complex.star_def] using star_dotProduct_eq_self_of_mem_conjInvolutionSubmodule hv hw

end ComplexNegDiagConjAndScaled

/-! ### 4. Sharpness Counterexamples and Low-Dimensional Witnesses -/

section Witnesses

/-- Sharpness counterexample for eigenvalue reality outside `conjInvolutionSubmodule`: the real
skew-symmetric `2 × 2` matrix `[[0, 2], [-2, 0]]` is conjugate-permutation-invariant for
`Equiv.refl (Fin 2)` yet has the nonzero eigenvector `![1, I]` with purely imaginary eigenvalue
`2 * I`. -/
theorem exists_isConjPermInvariant_eigenvector_im_ne_zero :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (α : ℂ),
      IsConjPermInvariant (Equiv.refl (Fin 2)) A ∧
      v ≠ 0 ∧
      v ∉ conjInvolutionSubmodule (Equiv.refl (Fin 2)) ∧
      A *ᵥ v = α • v ∧
      α.im ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (2 : ℂ) else if i = 1 ∧ j = 0 then (-2 : ℂ) else 0
  let v : Fin 2 → ℂ := ![1, Complex.I]
  refine ⟨A, v, 2 * Complex.I, ?_, ?_, ?_, ?_, by simp⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro hv; have h0 := congrFun hv 0; simp [v] at h0
  · intro hv; have him := congrArg Complex.im (hv 1); simp [v, Complex.star_def] at him
    norm_num at him
  · ext i
    fin_cases i
    · simp [A, v, Matrix.mulVec, dotProduct]
    · simp only [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      norm_num
      rw [mul_assoc, Complex.I_mul_I]
      norm_num

/-- Positive and negative witnesses on `Fin 2` for `conjInvolutionSubmodule` under the fixed-point-
free swap involution `Equiv.swap 0 1`. -/
theorem conjInvolutionSubmodule_swap_fin_two_witness :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    (![Complex.I, -Complex.I] : Fin 2 → ℂ) ∈ conjInvolutionSubmodule σ ∧
    (![Complex.I, Complex.I] : Fin 2 → ℂ) ∉ conjInvolutionSubmodule σ := by
  intro σ
  refine ⟨fun i ↦ by fin_cases i <;> simp [σ, Complex.star_def], fun h ↦ ?_⟩
  have him := congrArg Complex.im (h 0)
  simp [σ, Complex.star_def] at him
  norm_num at him

/-- Positive and negative witnesses on `Fin 2` for `IsConjPermInvariant` under `Equiv.swap 0 1`. -/
theorem isConjPermInvariant_swap_fin_two_witness :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    IsConjPermInvariant σ
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then Complex.I else -Complex.I) else 1) ∧
    ¬ IsConjPermInvariant σ
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then Complex.I else 0) := by
  intro σ
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [σ, Complex.star_def], fun h ↦ ?_⟩
  have h00 := h 0 0
  simp [σ, Complex.star_def] at h00

/-- Positive and negative witnesses on `Fin 2` for `scaledConjInvolutionSubmodule` with non-real
scaling `d = ![1 + I, 1 - I]` satisfying `star (d i ^ 2) = d (σ i) ^ 2` under `Equiv.swap 0 1`. -/
theorem scaledConjInvolutionSubmodule_fin_two_witness :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    let d : Fin 2 → ℂ := ![1 + Complex.I, 1 - Complex.I]
    (∀ i, d i ≠ 0) ∧
    (∀ i, star (d i ^ 2) = d (σ i) ^ 2) ∧
    (![1, 1] : Fin 2 → ℂ) ∈ scaledConjInvolutionSubmodule σ d ∧
    (![1, -1] : Fin 2 → ℂ) ∉ scaledConjInvolutionSubmodule σ d := by
  intro σ d
  refine ⟨fun i ↦ by fin_cases i <;> intro h <;> have hre := congrArg Complex.re h <;>
      simp [d] at hre,
    fun i ↦ by fin_cases i <;> simp [σ, d, Complex.star_def, sq, sub_eq_add_neg],
    fun i ↦ by fin_cases i <;> simp [σ, d, Complex.star_def, sub_eq_add_neg],
    fun h ↦ ?_⟩
  have hre := congrArg Complex.re (h 0)
  simp [σ, d, Complex.star_def] at hre
  norm_num at hre

/-- Sharpness counterexample for `dotProduct` reality on `scaledConjInvolutionSubmodule`: dropping
`star (d i ^ 2) = d (σ i) ^ 2` allows a vector `v ∈ scaledConjInvolutionSubmodule σ d` with
`(v ⬝ᵥ v).im ≠ 0`. -/
theorem exists_mem_scaledConjInvolutionSubmodule_dotProduct_im_ne_zero :
    ∃ (d v : Fin 2 → ℂ),
      (∀ i, d i ≠ 0) ∧
      v ∈ scaledConjInvolutionSubmodule (Equiv.refl (Fin 2)) d ∧
      (v ⬝ᵥ v).im ≠ 0 := by
  let d : Fin 2 → ℂ := ![1 + Complex.I, 1]
  let v : Fin 2 → ℂ := ![(1 + Complex.I)⁻¹, 0]
  have hd0 : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  refine ⟨d, v, ?_, fun i ↦ ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hd0
    · simp [d]
  · fin_cases i
    · simp [d, v, mul_inv_cancel₀ hd0]
    · simp [d, v]
  · have hdot : v ⬝ᵥ v = -(Complex.I / 2) := by
      have hsq : (1 + Complex.I : ℂ) * (1 + Complex.I) = 2 * Complex.I := by
        calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
          _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      rw [← mul_inv, hsq]
      field_simp [h2I]
      rw [Complex.I_sq]
      ring
    rw [hdot]
    simp

/-- Concrete `2 × 2` witness illustrating diagonal symmetrization of a nonsymmetric real matrix
and unconjugated `dotProduct` orthogonality of eigenvectors for distinct eigenvalues. -/
theorem negDiagConj_symmetrization_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then (4 : ℂ) else 0
    let d : Fin 2 → ℂ := ![1, 2]
    ¬ A.IsSymm ∧
    (negDiagConj A d).IsSymm ∧
    (negDiagConj A d) *ᵥ (![1, 1] : Fin 2 → ℂ) = (-2 : ℂ) • ![1, 1] ∧
    (negDiagConj A d) *ᵥ (![1, -1] : Fin 2 → ℂ) = (2 : ℂ) • ![1, -1] ∧
    (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, -1] = 0 := by
  intro A d
  have hsym : (negDiagConj A d).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, d, negDiagConj_apply] <;> norm_num
  have hv₁ : (negDiagConj A d) *ᵥ (![1, 1] : Fin 2 → ℂ) = (-2 : ℂ) • ![1, 1] := by
    ext i
    fin_cases i
    · simp [A, d, negDiagConj_apply, Matrix.mulVec, dotProduct]
    · simp [A, d, negDiagConj_apply, Matrix.mulVec, dotProduct]; norm_num
  have hv₂ : (negDiagConj A d) *ᵥ (![1, -1] : Fin 2 → ℂ) = (2 : ℂ) • ![1, -1] := by
    ext i
    fin_cases i
    · simp [A, d, negDiagConj_apply, Matrix.mulVec, dotProduct]
    · simp [A, d, negDiagConj_apply, Matrix.mulVec, dotProduct]; norm_num
  refine ⟨fun hA ↦ by have h01 := hA.apply 0 1; simp [A] at h01, hsym, hv₁, hv₂,
    hsym.dotProduct_eq_zero_of_mulVec_eq_smul hv₁ hv₂ (by norm_num)⟩

end Witnesses

end Matrix
