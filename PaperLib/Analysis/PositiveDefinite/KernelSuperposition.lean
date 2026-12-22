module

public import PaperLib.Analysis.PositiveDefinite.KernelTensorPower

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure

/-!
# Schur Monotonicity, Kernel Superpositions, and Restriction Inclusions

Reusable scalar- and operator-valued kernel superposition, Loewner monotonicity, tensor contraction,
and restriction inclusion infrastructure on top of `PaperLib.Analysis.PositiveDefinite.Aronszajn`
and `PaperLib.Analysis.PositiveDefinite.KernelTensorPower`:

1. **Hadamard / Schur Loewner monotonicity**: monotonicity of the Hadamard product in the left,
   right, and simultaneous Loewner arguments (`Matrix.PosSemidef.hadamard_mono_left`,
   `Matrix.PosSemidef.hadamard_mono_right`, `Matrix.PosSemidef.hadamard_mono`), pointwise
   function-kernel forms (`RKHS.posSemidef_mul_sub_mul`), and finite-product Loewner comparison
   `RKHS.posSemidef_schur_finset_prod_sub_finset_prod`.
2. **Nonnegative kernel superpositions**: diagonal Cauchy--Schwarz norm bound
   `RKHS.norm_apply_le_re_diag_add`, diagonal summability transfer
   `RKHS.summable_smul_of_summable_re_diag`, weighted kernel sums `RKHS.kernelSum`,
   cone closure `RKHS.posSemidef_kernelSum`, and termwise Loewner monotonicity
   `RKHS.posSemidef_kernelSum_sub_kernelSum`.
3. **Scalar-kernel operator bridge and Aronszajn scalar inclusion**: linearity and positive
   semidefiniteness equivalence for `TauCeti.positiveDefiniteKernelOperator`, scalar-kernel
   identification `RKHS.kernel_eq_positiveDefiniteKernelOperator`, Aronszajn bounded and
   closed-graph scalar inclusion theorems, `1 + K` kernel closure, and unguarded unit-ball
   `sSup` inclusion helpers (`RKHS.opNorm_inclusion_le_of_forall_coe_eq`,
   `RKHS.posSemidef_smul_one_add_sub_of_subset`).
4. **Tensor-product norm contraction**: operator-norm bounds `RKHS.opNorm_tensorProdMapCLM_le` and
   `RKHS.opNorm_finTensorProdMapCLM_le`, contractive evaluation-preserving tensor inclusions
   `RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd`, and scalar tensor Loewner monotonicity
   `RKHS.posSemidef_tensorProd_sub_tensorProd`.
5. **Restriction operators and general restriction inclusions**: quotient contractions
   `RKHS.pullbackQuotCLM` and `RKHS.restrictCLM`, membership and variational norm formulas for
   `RKHS.RestrictSpace`, and bounded and closed-graph restriction inclusion theorems for arbitrary
   subsets `S: Set X` (`RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef`,
   `RKHS.forall_exists_coe_eq_on_iff_exists_posSemidef`).
6. **Positive and negative witnesses** on `Fin 2` and `ℕ`.

## Main declarations

* `Matrix.PosSemidef.hadamard_mono_left`, `Matrix.PosSemidef.hadamard_mono_right`,
  `Matrix.PosSemidef.hadamard_mono`, `Matrix.PosSemidef.hadamard_mono_of_nonneg`,
  `RKHS.posSemidef_mul_sub_mul_left`, `RKHS.posSemidef_mul_sub_mul_right`,
  `RKHS.posSemidef_mul_sub_mul`, `RKHS.posSemidef_schur_finset_prod_sub_finset_prod`.
* `RKHS.norm_apply_le_re_diag_add`, `RKHS.summable_mul_norm_of_summable_re_diag`,
  `RKHS.summable_smul_of_summable_re_diag`, `RKHS.kernelSum`, `RKHS.kernelSum_def`,
  `RKHS.kernelSum_apply`, `RKHS.kernelSum_sub`, `RKHS.kernelSum_add`,
  `RKHS.kernelSum_smul`, `RKHS.posSemidef_kernelSum`,
  `RKHS.posSemidef_kernelSum_of_summable_re_diag`,
  `RKHS.posSemidef_kernelSum_sub_kernelSum`,
  `RKHS.posSemidef_kernelSum_sub_kernelSum_of_summable_re_diag`.
* `RKHS.positiveDefiniteKernelOperator_add`, `RKHS.positiveDefiniteKernelOperator_sub`,
  `RKHS.positiveDefiniteKernelOperator_smul`, `RKHS.positiveDefiniteKernelOperator_real_smul`,
  `RKHS.positiveDefiniteKernelOperator_const_one`,
  `RKHS.posSemidef_positiveDefiniteKernelOperator_iff`,
  `RKHS.posSemidef_sub_iff_positiveDefiniteKernelOperator_sub`,
  `RKHS.posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub`,
  `RKHS.posSemidef_real_smul_sub_iff_positiveDefiniteKernelOperator_real_smul_sub`,
  `RKHS.kernel_eq_positiveDefiniteKernelOperator`,
  `RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar`,
  `RKHS.exists_clm_coe_eq_and_norm_le_one_iff_posSemidef_scalar`,
  `RKHS.forall_exists_coe_eq_iff_exists_posSemidef_scalar`, `RKHS.posSemidef_const_one_add`,
  `RKHS.opNorm_inclusion_eq_sSup`, `RKHS.opNorm_inclusion_le_of_forall_coe_eq`,
  `RKHS.opNorm_inclusion_le_of_unitBall_le`, `RKHS.posSemidef_smul_sub_of_subset`,
  `RKHS.posSemidef_smul_one_add_sub_of_subset`.
* `RKHS.opNorm_tensorProdMapCLM_le`, `RKHS.opNorm_finTensorProdMapCLM_le`,
  `RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd`,
  `RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd_scalar`,
  `RKHS.exists_clm_coe_eq_and_norm_le_one_finTensorProd`,
  `RKHS.posSemidef_tensorProd_sub_tensorProd`.
* `RKHS.pullbackQuotCLM`, `RKHS.pullbackQuotCLM_def`, `RKHS.pullbackQuotCLM_apply`,
  `RKHS.norm_pullbackQuotCLM_apply_le`, `RKHS.opNorm_pullbackQuotCLM_le_one`,
  `RKHS.restrictCLM`, `RKHS.restrictCLM_def`, `RKHS.restrictCLM_apply`,
  `RKHS.norm_restrictCLM_apply_le`, `RKHS.opNorm_restrictCLM_le_one`,
  `RKHS.exists_coe_eq_pullbackSpace_iff`, `RKHS.exists_coe_eq_restrictSpace_iff`,
  `RKHS.norm_pullbackSpace_eq_sInf`, `RKHS.norm_restrictSpace_eq_sInf`,
  `RKHS.clm_coe_eq_comp_unique`, `RKHS.clm_coe_eq_on_unique`,
  `RKHS.exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef`,
  `RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef`,
  `RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef_scalar`,
  `RKHS.forall_exists_coe_eq_on_iff_exists_posSemidef`,
  `RKHS.forall_exists_coe_eq_on_iff_exists_posSemidef_scalar`.
* `RKHS.kernelSuperposition_finTwo_witnesses`, `RKHS.kernelSuperposition_negative_witnesses`.

*
:
  - `Matrix.PosSemidef.hadamard_mono_left`,
    `Matrix.PosSemidef.hadamard_mono_right`, `Matrix.PosSemidef.hadamard_mono`,
    `Matrix.PosSemidef.hadamard_mono_of_nonneg`, `RKHS.posSemidef_mul_sub_mul`,
    `RKHS.posSemidef_schur_finset_prod_sub_finset_prod`.
  - `RKHS.norm_apply_le_re_diag_add`,
    `RKHS.summable_smul_of_summable_re_diag`, `RKHS.kernelSum`,
    `RKHS.posSemidef_kernelSum`, `RKHS.posSemidef_kernelSum_of_summable_re_diag`,
    `RKHS.posSemidef_kernelSum_sub_kernelSum`,
    `RKHS.posSemidef_kernelSum_sub_kernelSum_of_summable_re_diag`.
  - `RKHS.positiveDefiniteKernelOperator_add`,
    `RKHS.positiveDefiniteKernelOperator_sub`, `RKHS.positiveDefiniteKernelOperator_smul`,
    `RKHS.positiveDefiniteKernelOperator_real_smul`,
    `RKHS.positiveDefiniteKernelOperator_const_one`,
    `RKHS.posSemidef_positiveDefiniteKernelOperator_iff`,
    `RKHS.kernel_eq_positiveDefiniteKernelOperator`,
    `RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar`,
    `RKHS.exists_clm_coe_eq_and_norm_le_one_iff_posSemidef_scalar`,
    `RKHS.forall_exists_coe_eq_iff_exists_posSemidef_scalar`, `RKHS.posSemidef_const_one_add`,
    `RKHS.opNorm_inclusion_le_of_forall_coe_eq`, `RKHS.posSemidef_smul_one_add_sub_of_subset`.
  - `RKHS.opNorm_tensorProdMapCLM_le`,
    `RKHS.opNorm_finTensorProdMapCLM_le`, `RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd`,
    `RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd_scalar`,
    `RKHS.exists_clm_coe_eq_and_norm_le_one_finTensorProd`,
    `RKHS.posSemidef_tensorProd_sub_tensorProd`.
  - `RKHS.pullbackQuotCLM`, `RKHS.restrictCLM`,
    `RKHS.opNorm_pullbackQuotCLM_le_one`, `RKHS.opNorm_restrictCLM_le_one`,
    `RKHS.exists_coe_eq_restrictSpace_iff`, `RKHS.norm_restrictSpace_eq_sInf`,
    `RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef`,
    `RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef_scalar`,
    `RKHS.forall_exists_coe_eq_on_iff_exists_posSemidef`,
    `RKHS.forall_exists_coe_eq_on_iff_exists_posSemidef_scalar`.
  -
    `RKHS.kernelSuperposition_finTwo_witnesses`, `RKHS.kernelSuperposition_negative_witnesses`.

## References

* Michael Gnewuch, Peter Kritzer, Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces
  with General Weights*, arXiv:2604.27160 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Matrix Submodule UniformSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace TensorProduct Topology

/-! ### 1. Hadamard / Schur Loewner Monotonicity -/

namespace Matrix.PosSemidef

section HadamardMono

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Left Loewner monotonicity of the Hadamard product: if `B - A` and `C` are positive
semidefinite, then `B ⊙ C - A ⊙ C` is positive semidefinite. -/
theorem hadamard_mono_left {A B C : Matrix ι ι 𝕜}
    (hAB : (B - A).PosSemidef) (hC : C.PosSemidef) :
    (B ⊙ C - A ⊙ C).PosSemidef := by
  have heq : B ⊙ C - A ⊙ C = (B - A) ⊙ C := by
    ext i j
    simp [Matrix.sub_apply, Matrix.hadamard_apply, sub_mul]
  rw [heq]
  exact hAB.hadamard hC

/-- Right Loewner monotonicity of the Hadamard product: if `A` and `C - B` are positive
semidefinite, then `A ⊙ C - A ⊙ B` is positive semidefinite. -/
theorem hadamard_mono_right {A B C : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    (A ⊙ C - A ⊙ B).PosSemidef := by
  have heq : A ⊙ C - A ⊙ B = A ⊙ (C - B) := by
    ext i j
    simp [Matrix.sub_apply, Matrix.hadamard_apply, mul_sub]
  rw [heq]
  exact hA.hadamard hBC

/-- Simultaneous Loewner monotonicity of the Hadamard product: if `A₁`, `B₁ - A₁`, `B₂`, and
`B₂ - A₂` are positive semidefinite, then `B₁ ⊙ B₂ - A₁ ⊙ A₂` is positive semidefinite. -/
theorem hadamard_mono {A₁ B₁ A₂ B₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.PosSemidef) (h₁ : (B₁ - A₁).PosSemidef)
    (hB₂ : B₂.PosSemidef) (h₂ : (B₂ - A₂).PosSemidef) :
    (B₁ ⊙ B₂ - A₁ ⊙ A₂).PosSemidef := by
  have heq : B₁ ⊙ B₂ - A₁ ⊙ A₂ = (B₁ ⊙ B₂ - A₁ ⊙ B₂) + (A₁ ⊙ B₂ - A₁ ⊙ A₂) := by
    abel
  rw [heq]
  exact (hadamard_mono_left h₁ hB₂).add (hadamard_mono_right hA₁ h₂)

/-- Simultaneous Loewner monotonicity of the Hadamard product under `0 ≤ A₁ ≤ B₁` and
`0 ≤ A₂ ≤ B₂`. -/
theorem hadamard_mono_of_nonneg {A₁ B₁ A₂ B₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.PosSemidef) (h₁ : (B₁ - A₁).PosSemidef)
    (hA₂ : A₂.PosSemidef) (h₂ : (B₂ - A₂).PosSemidef) :
    (B₁ ⊙ B₂ - A₁ ⊙ A₂).PosSemidef := by
  have hB₂ : B₂.PosSemidef := add_sub_cancel A₂ B₂ ▸ hA₂.add h₂
  exact hA₁.hadamard_mono h₁ hB₂ h₂

end HadamardMono

end Matrix.PosSemidef

namespace RKHS

section PointwiseHadamardMono

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- Left pointwise Schur monotonicity for scalar kernels: if `B - A` and `C` are positive
semidefinite, then `(x, y) ↦ B x y * C x y - A x y * C x y` is positive semidefinite. -/
theorem posSemidef_mul_sub_mul_left {A B C : X → X → 𝕜}
    (hAB : Matrix.PosSemidef (B - A)) (hC : Matrix.PosSemidef C) :
    Matrix.PosSemidef fun x y ↦ B x y * C x y - A x y * C x y := by
  have heq : (Matrix.of B ⊙ Matrix.of C - Matrix.of A ⊙ Matrix.of C : Matrix X X 𝕜) =
      fun x y ↦ B x y * C x y - A x y * C x y := by
    apply Matrix.ext
    intro x y
    rw [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  exact heq ▸ Matrix.PosSemidef.hadamard_mono_left hAB hC

/-- Right pointwise Schur monotonicity for scalar kernels: if `A` and `C - B` are positive
semidefinite, then `(x, y) ↦ A x y * C x y - A x y * B x y` is positive semidefinite. -/
theorem posSemidef_mul_sub_mul_right {A B C : X → X → 𝕜}
    (hA : Matrix.PosSemidef A) (hBC : Matrix.PosSemidef (C - B)) :
    Matrix.PosSemidef fun x y ↦ A x y * C x y - A x y * B x y := by
  have heq : (Matrix.of A ⊙ Matrix.of C - Matrix.of A ⊙ Matrix.of B : Matrix X X 𝕜) =
      fun x y ↦ A x y * C x y - A x y * B x y := by
    apply Matrix.ext
    intro x y
    rw [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  exact heq ▸ Matrix.PosSemidef.hadamard_mono_right hA hBC

/-- Simultaneous pointwise Schur monotonicity for scalar kernels: if `A₁`, `B₁ - A₁`, `B₂`, and
`B₂ - A₂` are positive semidefinite, then `(x, y) ↦ B₁ x y * B₂ x y - A₁ x y * A₂ x y` is
positive semidefinite. -/
theorem posSemidef_mul_sub_mul {A₁ B₁ A₂ B₂ : X → X → 𝕜}
    (hA₁ : Matrix.PosSemidef A₁) (h₁ : Matrix.PosSemidef (B₁ - A₁))
    (hB₂ : Matrix.PosSemidef B₂) (h₂ : Matrix.PosSemidef (B₂ - A₂)) :
    Matrix.PosSemidef fun x y ↦ B₁ x y * B₂ x y - A₁ x y * A₂ x y := by
  have heq : (Matrix.of B₁ ⊙ Matrix.of B₂ - Matrix.of A₁ ⊙ Matrix.of A₂ : Matrix X X 𝕜) =
      fun x y ↦ B₁ x y * B₂ x y - A₁ x y * A₂ x y := by
    apply Matrix.ext
    intro x y
    rw [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  exact heq ▸ Matrix.PosSemidef.hadamard_mono hA₁ h₁ hB₂ h₂

/-- Simultaneous pointwise Schur monotonicity for scalar kernels under `0 ≤ A₁ ≤ B₁` and
`0 ≤ A₂ ≤ B₂`. -/
theorem posSemidef_mul_sub_mul_of_nonneg {A₁ B₁ A₂ B₂ : X → X → 𝕜}
    (hA₁ : Matrix.PosSemidef A₁) (h₁ : Matrix.PosSemidef (B₁ - A₁))
    (hA₂ : Matrix.PosSemidef A₂) (h₂ : Matrix.PosSemidef (B₂ - A₂)) :
    Matrix.PosSemidef fun x y ↦ B₁ x y * B₂ x y - A₁ x y * A₂ x y :=
  posSemidef_mul_sub_mul hA₁ h₁ (add_sub_cancel A₂ B₂ ▸ hA₂.add h₂) h₂

/-- Finite-product Schur Loewner monotonicity: if `A i` and `B i - A i` are positive semidefinite
for every `i ∈ s`, then `(x, y) ↦ ∏ i ∈ s, B i x y - ∏ i ∈ s, A i x y` is positive
semidefinite. -/
theorem posSemidef_schur_finset_prod_sub_finset_prod {ι : Type*} (s : Finset ι)
    {A B : ι → X → X → 𝕜}
    (hAB : ∀ i ∈ s, Matrix.PosSemidef (A i) ∧ Matrix.PosSemidef (B i - A i)) :
    Matrix.PosSemidef fun x y ↦ ∏ i ∈ s, B i x y - ∏ i ∈ s, A i x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun x y : X ↦ ∏ i ∈ (∅ : Finset ι), B i x y - ∏ i ∈ (∅ : Finset ι), A i x y) =
        (0 : Matrix X X 𝕜) := by
      ext x y
      simp
    exact heq ▸ (Matrix.PosSemidef.zero (n := X) (R := 𝕜))
  | @insert j t hjt ih =>
    have hABt : ∀ i ∈ t, Matrix.PosSemidef (A i) ∧ Matrix.PosSemidef (B i - A i) :=
      fun i hi ↦ hAB i (Finset.mem_insert_of_mem hi)
    have hBj : Matrix.PosSemidef (B j) :=
      add_sub_cancel (A j) (B j) ▸
        (hAB j (Finset.mem_insert_self j t)).1.add (hAB j (Finset.mem_insert_self j t)).2
    have hprodB : Matrix.PosSemidef fun x y ↦ ∏ i ∈ t, B i x y :=
      TauCeti.posSemidef_schur_finset_prod fun i hi ↦
        add_sub_cancel (A i) (B i) ▸ (hABt i hi).1.add (hABt i hi).2
    have hstep := posSemidef_mul_sub_mul (hAB j (Finset.mem_insert_self j t)).1
      (hAB j (Finset.mem_insert_self j t)).2 hprodB (ih hABt)
    simp_rw [Finset.prod_insert hjt]
    exact hstep

end PointwiseHadamardMono

/-! ### 2. Nonnegative Kernel Superpositions -/

section KernelSuperposition

variable {ι X 𝕜 : Type*} [RCLike 𝕜]

/-- Diagonal arithmetic-geometric Cauchy--Schwarz bound for positive-semidefinite scalar kernels:
`2 * ‖K x y‖ ≤ RCLike.re (K x x) + RCLike.re (K y y)`. -/
theorem norm_apply_le_re_diag_add {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) (x y : X) :
    2 * ‖K x y‖ ≤ RCLike.re (K x x) + RCLike.re (K y y) := by
  have hx : 0 ≤ RCLike.re (K x x) :=
    (RCLike.nonneg_iff.mp (by simpa using hK.diag_nonneg (i := x))).1
  have hy : 0 ≤ RCLike.re (K y y) :=
    (RCLike.nonneg_iff.mp (by simpa using hK.diag_nonneg (i := y))).1
  refine le_of_sq_le_sq ?_ (add_nonneg hx hy)
  have hcs : ‖K x y‖ ^ 2 ≤ RCLike.re (K x x) * RCLike.re (K y y) := by
    rw [← RCLike.normSq_eq_def']
    exact hK.normSq_le x y
  nlinarith [sq_nonneg (RCLike.re (K x x) - RCLike.re (K y y))]

/-- Under `w i ≥ 0`, `Matrix.PosSemidef (K i)`, and diagonal real-part summability
`∀ x, Summable (fun i ↦ w i * RCLike.re (K i x x))`, the weighted norms `w i * ‖K i x y‖` are
summable for all `x, y`. -/
theorem summable_mul_norm_of_summable_re_diag {w : ι → ℝ} {K : ι → X → X → 𝕜}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, Matrix.PosSemidef (K i))
    (hdiag : ∀ x, Summable fun i ↦ w i * RCLike.re (K i x x)) (x y : X) :
    Summable fun i ↦ w i * ‖K i x y‖ := by
  have hdom :
      Summable fun i ↦ (2⁻¹ : ℝ) * (w i * RCLike.re (K i x x) + w i * RCLike.re (K i y y)) :=
    ((hdiag x).add (hdiag y)).mul_left (2⁻¹ : ℝ)
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw i) (norm_nonneg _)) (fun i ↦ ?_) hdom
  have hle := norm_apply_le_re_diag_add (hK i) x y
  have hmul : w i * (2 * ‖K i x y‖) ≤ w i * (RCLike.re (K i x x) + RCLike.re (K i y y)) :=
    mul_le_mul_of_nonneg_left hle (hw i)
  linarith

/-- Under `w i ≥ 0`, `Matrix.PosSemidef (K i)`, and diagonal real-part summability
`∀ x, Summable (fun i ↦ w i * RCLike.re (K i x x))`, both `(w i : 𝕜) * K i x y` and
`w i * ‖K i x y‖` are summable for all `x, y`. -/
theorem summable_smul_of_summable_re_diag {w : ι → ℝ} {K : ι → X → X → 𝕜}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, Matrix.PosSemidef (K i))
    (hdiag : ∀ x, Summable fun i ↦ w i * RCLike.re (K i x x)) :
    (∀ x y, Summable fun i ↦ (w i : 𝕜) * K i x y) ∧
      ∀ x y, Summable fun i ↦ w i * ‖K i x y‖ := by
  have hnorm := summable_mul_norm_of_summable_re_diag hw hK hdiag
  refine ⟨fun x y ↦ Summable.of_norm ?_, hnorm⟩
  have heq : (fun i ↦ ‖(w i : 𝕜) * K i x y‖) = fun i ↦ w i * ‖K i x y‖ := by
    ext i
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw i)]
  rw [heq]
  exact hnorm x y

/-- Weighted kernel superposition `(x, y) ↦ ∑' i, (w i : 𝕜) * K i x y`. -/
noncomputable def kernelSum (w : ι → ℝ) (K : ι → X → X → 𝕜) (x y : X) : 𝕜 :=
  ∑' i, (w i : 𝕜) * K i x y

/-- Unfolding formula for `RKHS.kernelSum`. -/
theorem kernelSum_def (w : ι → ℝ) (K : ι → X → X → 𝕜) :
    kernelSum w K = fun x y ↦ ∑' i, (w i : 𝕜) * K i x y := by rfl

/-- Evaluation formula for `RKHS.kernelSum`. -/
@[simp, grind =]
theorem kernelSum_apply (w : ι → ℝ) (K : ι → X → X → 𝕜) (x y : X) :
    kernelSum w K x y = ∑' i, (w i : 𝕜) * K i x y := by rfl

/-- Difference of two summable kernel superpositions equals the superposition of the termwise
differences. -/
theorem kernelSum_sub {w : ι → ℝ} {K₁ K₂ : ι → X → X → 𝕜}
    (hsum₁ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₁ i x y)
    (hsum₂ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₂ i x y) :
    kernelSum w K₂ - kernelSum w K₁ = kernelSum w (fun i ↦ K₂ i - K₁ i) := by
  ext x y
  simp only [Pi.sub_apply, kernelSum_apply, mul_sub]
  exact ((hsum₂ x y).tsum_sub (hsum₁ x y)).symm

/-- Sum of two summable kernel superpositions equals the superposition of the termwise sums. -/
theorem kernelSum_add {w : ι → ℝ} {K₁ K₂ : ι → X → X → 𝕜}
    (hsum₁ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₁ i x y)
    (hsum₂ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₂ i x y) :
    kernelSum w K₁ + kernelSum w K₂ = kernelSum w (fun i ↦ K₁ i + K₂ i) := by
  ext x y
  simp only [Pi.add_apply, kernelSum_apply, mul_add]
  exact ((hsum₁ x y).tsum_add (hsum₂ x y)).symm

/-- Scalar homogeneity of `RKHS.kernelSum` in the weight function. -/
theorem kernelSum_smul {c : ℝ} {w : ι → ℝ} {K : ι → X → X → 𝕜} :
    kernelSum (fun i ↦ c * w i) K = (c : 𝕜) • kernelSum w K := by
  ext x y
  simp only [kernelSum_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul, mul_assoc,
    tsum_mul_left]

/-- Nonnegative kernel superpositions preserve positive semidefiniteness whenever the entrywise
series converge. -/
theorem posSemidef_kernelSum {w : ι → ℝ} {K : ι → X → X → 𝕜}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, Matrix.PosSemidef (K i))
    (hsum : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K i x y) :
    Matrix.PosSemidef (kernelSum w K) := by
  refine Matrix.PosSemidef.of_forall_tendsto (l := atTop)
    (K := fun s : Finset ι ↦ ∑ i ∈ s, (w i : 𝕜) • K i)
    (fun s ↦ Matrix.posSemidef_sum s fun i _ ↦
      (hK i).smul (RCLike.ofReal_nonneg.mpr (hw i)))
    fun x y ↦ ?_
  have heq : (fun s : Finset ι ↦ (∑ i ∈ s, (w i : 𝕜) • K i) x y) =
      fun s : Finset ι ↦ ∑ i ∈ s, (w i : 𝕜) * K i x y := by
    ext s
    simp [Finset.sum_apply, RCLike.real_smul_eq_coe_mul]
  rw [heq, kernelSum_apply]
  exact (hsum x y).hasSum

/-- Nonnegative kernel superpositions preserve positive semidefiniteness under diagonal real-part
summability `∀ x, Summable (fun i ↦ w i * RCLike.re (K i x x))`. -/
theorem posSemidef_kernelSum_of_summable_re_diag {w : ι → ℝ} {K : ι → X → X → 𝕜}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, Matrix.PosSemidef (K i))
    (hdiag : ∀ x, Summable fun i ↦ w i * RCLike.re (K i x x)) :
    Matrix.PosSemidef (kernelSum w K) :=
  posSemidef_kernelSum hw hK (summable_smul_of_summable_re_diag hw hK hdiag).1

/-- Termwise Loewner monotonicity for `kernelSum`: if `0 ≤ w i`, `(K₂ i - K₁ i).PosSemidef` for
all `i`, and both superpositions are entrywise summable, then
`(kernelSum w K₂ - kernelSum w K₁).PosSemidef`. -/
theorem posSemidef_kernelSum_sub_kernelSum {w : ι → ℝ} {K₁ K₂ : ι → X → X → 𝕜}
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i, Matrix.PosSemidef (K₂ i - K₁ i))
    (hsum₁ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₁ i x y)
    (hsum₂ : ∀ x y, Summable fun i ↦ (w i : 𝕜) * K₂ i x y) :
    Matrix.PosSemidef (kernelSum w K₂ - kernelSum w K₁) := by
  rw [kernelSum_sub hsum₁ hsum₂]
  refine posSemidef_kernelSum hw hK fun x y ↦ ?_
  have heq : (fun i ↦ (w i : 𝕜) * (K₂ i - K₁ i) x y) =
      fun i ↦ (w i : 𝕜) * K₂ i x y - (w i : 𝕜) * K₁ i x y := by
    ext i
    simp [mul_sub]
  rw [heq]
  exact (hsum₂ x y).sub (hsum₁ x y)

/-- Termwise Loewner monotonicity for `kernelSum` under diagonal summability of the dominating
family `K₂`: if `0 ≤ w i`, `(K₁ i).PosSemidef`, `(K₂ i - K₁ i).PosSemidef`, and
`∀ x, Summable (fun i ↦ w i * RCLike.re (K₂ i x x))`, then
`(kernelSum w K₂ - kernelSum w K₁).PosSemidef`. -/
theorem posSemidef_kernelSum_sub_kernelSum_of_summable_re_diag {w : ι → ℝ}
    {K₁ K₂ : ι → X → X → 𝕜} (hw : ∀ i, 0 ≤ w i)
    (hK₁ : ∀ i, Matrix.PosSemidef (K₁ i)) (hK : ∀ i, Matrix.PosSemidef (K₂ i - K₁ i))
    (hdiag₂ : ∀ x, Summable fun i ↦ w i * RCLike.re (K₂ i x x)) :
    Matrix.PosSemidef (kernelSum w K₂ - kernelSum w K₁) := by
  have hK₂ : ∀ i, Matrix.PosSemidef (K₂ i) := fun i ↦ by
    have heq : K₂ i = K₁ i + (K₂ i - K₁ i) := by abel
    exact heq ▸ (hK₁ i).add (hK i)
  have hdiag₁ : ∀ x, Summable fun i ↦ w i * RCLike.re (K₁ i x x) := fun x ↦ by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hdiag₂ x)
    · exact mul_nonneg (hw i)
        (RCLike.nonneg_iff.mp (by simpa using (hK₁ i).diag_nonneg (i := x))).1
    · refine mul_le_mul_of_nonneg_left ?_ (hw i)
      have hdiff : 0 ≤ RCLike.re ((K₂ i - K₁ i) x x) :=
        (RCLike.nonneg_iff.mp (by simpa using (hK i).diag_nonneg (i := x))).1
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_nonneg] at hdiff
      exact hdiff
  exact posSemidef_kernelSum_sub_kernelSum hw hK
    (summable_smul_of_summable_re_diag hw hK₁ hdiag₁).1
    (summable_smul_of_summable_re_diag hw hK₂ hdiag₂).1

end KernelSuperposition

/-! ### 3. Scalar-Kernel Operator Bridge and Aronszajn Scalar Inclusion -/

section ScalarOperatorBridge

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- Additivity of `TauCeti.positiveDefiniteKernelOperator`. -/
@[scoped simp]
theorem positiveDefiniteKernelOperator_add (K₁ K₂ : X → X → 𝕜) :
    TauCeti.positiveDefiniteKernelOperator (K₁ + K₂) =
      TauCeti.positiveDefiniteKernelOperator K₁ + TauCeti.positiveDefiniteKernelOperator K₂ :=
  Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply, add_mul]

/-- Subtraction of `TauCeti.positiveDefiniteKernelOperator`. -/
@[scoped simp]
theorem positiveDefiniteKernelOperator_sub (K₁ K₂ : X → X → 𝕜) :
    TauCeti.positiveDefiniteKernelOperator (K₁ - K₂) =
      TauCeti.positiveDefiniteKernelOperator K₁ - TauCeti.positiveDefiniteKernelOperator K₂ :=
  Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply, sub_mul]

/-- Scalar homogeneity of `TauCeti.positiveDefiniteKernelOperator` over `𝕜`. -/
@[scoped simp]
theorem positiveDefiniteKernelOperator_smul (c : 𝕜) (K : X → X → 𝕜) :
    TauCeti.positiveDefiniteKernelOperator (c • K) =
      c • TauCeti.positiveDefiniteKernelOperator K :=
  Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply, mul_assoc]

/-- Real-scalar homogeneity of `TauCeti.positiveDefiniteKernelOperator`. -/
@[scoped simp]
theorem positiveDefiniteKernelOperator_real_smul (c : ℝ) (K : X → X → 𝕜) :
    TauCeti.positiveDefiniteKernelOperator (c • K) =
      c • TauCeti.positiveDefiniteKernelOperator K :=
  Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply, RCLike.real_smul_eq_coe_mul, mul_assoc]

/-- Action of `TauCeti.positiveDefiniteKernelOperator` on the constant-one kernel. -/
@[scoped simp]
theorem positiveDefiniteKernelOperator_const_one :
    TauCeti.positiveDefiniteKernelOperator (fun _ _ : X ↦ (1 : 𝕜)) =
      Matrix.of fun _ _ : X ↦ ContinuousLinearMap.id 𝕜 𝕜 :=
  Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply]

/-- Equivalence between operator-valued positive semidefiniteness of
`TauCeti.positiveDefiniteKernelOperator K` and scalar positive semidefiniteness of `K`. -/
@[scoped simp]
theorem posSemidef_positiveDefiniteKernelOperator_iff (K : X → X → 𝕜) :
    (TauCeti.positiveDefiniteKernelOperator K).PosSemidef ↔ Matrix.PosSemidef K := by
  refine ⟨fun h ↦ ?_, TauCeti.posSemidef_positiveDefiniteKernelOperator⟩
  have hsymm (a b : X) : star (K a b) = K b a := by
    have hadj : (TauCeti.positiveDefiniteKernelOperator K b a).adjoint =
        TauCeti.positiveDefiniteKernelOperator K a b := h.isHermitian.apply a b
    have hin : ⟪TauCeti.positiveDefiniteKernelOperator K a b 1, (1 : 𝕜)⟫_𝕜 =
        ⟪(1 : 𝕜), TauCeti.positiveDefiniteKernelOperator K b a 1⟫_𝕜 := by
      rw [← hadj, ContinuousLinearMap.adjoint_inner_left]
    rw [TauCeti.positiveDefiniteKernelOperator_apply, TauCeti.positiveDefiniteKernelOperator_apply,
      mul_one, mul_one, RCLike.inner_apply, RCLike.inner_apply, map_one, one_mul, mul_one] at hin
    simpa only [RCLike.star_def] using hin
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ hsymm b a, fun f ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  have hre := h.re_sum_kernel' f
  have hterm (a b : X) (xa xb : 𝕜) :
      ⟪TauCeti.positiveDefiniteKernelOperator K b a xa, xb⟫_𝕜 = star xa * K a b * xb := by
    rw [TauCeti.positiveDefiniteKernelOperator_apply, RCLike.inner_apply', map_mul,
      RCLike.star_def, show starRingEnd 𝕜 (K b a) = K a b from hsymm b a]
    ring
  simp_rw [hterm] at hre
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.of_apply] using hre
  · let S : 𝕜 := f.sum fun a xa ↦ f.sum fun b xb ↦ star xa * Matrix.of K a b * xb
    have hconj : conj S = S := by
      simp only [S, Finsupp.sum, map_sum, map_mul, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.star_def, starRingEnd_self_apply,
        show starRingEnd 𝕜 (K a b) = K b a from hsymm a b]
      ring
    exact RCLike.conj_eq_iff_im.mp hconj

/-- Difference Loewner comparison bridge between scalar kernels and
`TauCeti.positiveDefiniteKernelOperator`. -/
theorem posSemidef_sub_iff_positiveDefiniteKernelOperator_sub (K₁ K₂ : X → X → 𝕜) :
    Matrix.PosSemidef (K₂ - K₁) ↔
      (TauCeti.positiveDefiniteKernelOperator K₂ -
        TauCeti.positiveDefiniteKernelOperator K₁).PosSemidef := by
  rw [← positiveDefiniteKernelOperator_sub, posSemidef_positiveDefiniteKernelOperator_iff]

/-- Scaled difference Loewner comparison bridge between scalar kernels and
`TauCeti.positiveDefiniteKernelOperator` over `𝕜`. -/
theorem posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub
    (c : 𝕜) (K₁ K₂ : X → X → 𝕜) :
    Matrix.PosSemidef (c • K₂ - K₁) ↔
      (c • TauCeti.positiveDefiniteKernelOperator K₂ -
        TauCeti.positiveDefiniteKernelOperator K₁).PosSemidef := by
  rw [← positiveDefiniteKernelOperator_smul, ← positiveDefiniteKernelOperator_sub,
    posSemidef_positiveDefiniteKernelOperator_iff]

/-- Real-scaled difference Loewner comparison bridge between scalar kernels and
`TauCeti.positiveDefiniteKernelOperator`. -/
theorem posSemidef_real_smul_sub_iff_positiveDefiniteKernelOperator_real_smul_sub
    (c : ℝ) (K₁ K₂ : X → X → 𝕜) :
    Matrix.PosSemidef (c • K₂ - K₁) ↔
      (c • TauCeti.positiveDefiniteKernelOperator K₂ -
        TauCeti.positiveDefiniteKernelOperator K₁).PosSemidef := by
  rw [← positiveDefiniteKernelOperator_real_smul, ← positiveDefiniteKernelOperator_sub,
    posSemidef_positiveDefiniteKernelOperator_iff]

end ScalarOperatorBridge

section ScalarInclusion

variable {𝕜 X H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X 𝕜]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ X 𝕜]

/-- Any scalar RKHS `H` with `kernel H x y 1 = K x y` has reproducing kernel equal to
`TauCeti.positiveDefiniteKernelOperator K`. -/
theorem kernel_eq_positiveDefiniteKernelOperator {K : X → X → 𝕜}
    (h : ∀ x y, kernel H x y 1 = K x y) :
    kernel H = TauCeti.positiveDefiniteKernelOperator K :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
    rw [TauCeti.positiveDefiniteKernelOperator_apply, ← h x y]
    calc kernel H x y z = kernel H x y (z • 1) := by rw [smul_eq_mul, mul_one]
      _ = z • kernel H x y 1 := map_smul (kernel H x y) z 1
      _ = kernel H x y 1 * z := by rw [smul_eq_mul, mul_comm]

/-- **Aronszajn bounded scalar inclusion**: for `c ≥ 0`, there exists a continuous linear map
`T : H₁ →L[𝕜] H₂` preserving evaluation with `‖T‖ ≤ c` if and only if
`Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - K₁)`. -/
theorem exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar {K₁ K₂ : X → X → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) (hK₂ : ∀ x y, kernel H₂ x y 1 = K₂ x y)
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ c) ↔
      Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - K₁) := by
  rw [exists_clm_coe_eq_and_norm_le_iff_posSemidef hc,
    kernel_eq_positiveDefiniteKernelOperator hK₁, kernel_eq_positiveDefiniteKernelOperator hK₂,
    ← posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub]

/-- **Contractive Aronszajn scalar inclusion**: there exists a contractive evaluation-preserving
linear map `T : H₁ →L[𝕜] H₂` (`‖T‖ ≤ 1`) if and only if `Matrix.PosSemidef (K₂ - K₁)`. -/
theorem exists_clm_coe_eq_and_norm_le_one_iff_posSemidef_scalar {K₁ K₂ : X → X → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) (hK₂ : ∀ x y, kernel H₂ x y 1 = K₂ x y) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1) ↔
      Matrix.PosSemidef (K₂ - K₁) := by
  simpa only [RCLike.ofReal_one, one_pow, one_smul] using
    exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar hK₁ hK₂ zero_le_one

/-- **Aronszajn closed-graph scalar inclusion**: every function in `H₁` belongs to `H₂` if and
only if there exists `c ≥ 0` such that `Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - K₁)`. -/
theorem forall_exists_coe_eq_iff_exists_posSemidef_scalar {K₁ K₂ : X → X → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) (hK₂ : ∀ x y, kernel H₂ x y 1 = K₂ x y) :
    (∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) ↔
      ∃ c : ℝ, 0 ≤ c ∧ Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - K₁) := by
  rw [forall_exists_coe_eq_iff_exists_posSemidef,
    kernel_eq_positiveDefiniteKernelOperator hK₁, kernel_eq_positiveDefiniteKernelOperator hK₂]
  simp_rw [← posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub]

/-- Adding the constant-one kernel preserves positive semidefiniteness. -/
theorem posSemidef_const_one_add {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ 1 + K x y :=
  (TauCeti.posSemidef_const_one (R := 𝕜) (α := X)).add hK

private lemma norm_inv_smul_le_one' {𝕜' E : Type*} [RCLike 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜' E] {f : E} (hf : f ≠ 0) :
    ‖((‖f‖⁻¹ : ℝ) : 𝕜') • f‖ ≤ 1 := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- When every `f₁ : H₁` is represented in `H₂`, the unit-ball inclusion norm set
`{r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖}` is nonempty and bounded above,
and equals the operator norm `‖T‖` of the inclusion map `T : H₁ →L[𝕜] H₂`. -/
theorem opNorm_inclusion_eq_sSup {T : H₁ →L[𝕜] H₂} (hT : ∀ f₁ x, T f₁ x = f₁ x) :
    ‖T‖ = sSup {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖} := by
  let S : Set ℝ := {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖}
  have hne : S.Nonempty := ⟨0, 0, 0, by simp, by simp, by simp⟩
  have hbdd : BddAbove S := ⟨‖T‖, by
    rintro r ⟨f₁, f₂, hf₁, hcoe, rfl⟩
    have hf₂ : f₂ = T f₁ := RKHS.ext fun x ↦ (congrFun hcoe x).trans (hT f₁ x).symm
    rw [hf₂]
    exact (T.le_opNorm f₁).trans (mul_le_of_le_one_right (norm_nonneg T) hf₁)⟩
  have hsSup_nonneg : 0 ≤ sSup S := le_csSup hbdd ⟨0, 0, by simp, by simp, by simp⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine T.opNorm_le_bound hsSup_nonneg fun f₁ ↦ ?_
    by_cases hf₁ : f₁ = 0
    · simp [hf₁]
    have hpos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁
    let u : H₁ := ((‖f₁‖⁻¹ : ℝ) : 𝕜) • f₁
    have hle : ‖T u‖ ≤ sSup S :=
      le_csSup hbdd ⟨u, T u, norm_inv_smul_le_one' hf₁, funext (hT u), rfl⟩
    have hTu : T u = ((‖f₁‖⁻¹ : ℝ) : 𝕜) • T f₁ := T.map_smul _ f₁
    rw [hTu, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hle
    exact ((inv_mul_le_iff₀ hpos).mp hle).trans_eq (mul_comm _ _)
  · rintro r ⟨f₁, f₂, hf₁, hcoe, rfl⟩
    have hf₂ : f₂ = T f₁ := RKHS.ext fun x ↦ (congrFun hcoe x).trans (hT f₁ x).symm
    rw [hf₂]
    exact (T.le_opNorm f₁).trans (mul_le_of_le_one_right (norm_nonneg T) hf₁)

/-- Closed-graph unit-ball inclusion bound without `sSup` junk values: if
`∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁` and the unit-ball inclusion `sSup` is at most `C`, then the
unique evaluation-preserving inclusion operator `T : H₁ →L[𝕜] H₂` satisfies `‖T‖ ≤ C` (and hence
`0 ≤ C`). -/
theorem opNorm_inclusion_le_of_forall_coe_eq
    (hinc : ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) {C : ℝ}
    (hC : sSup {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖} ≤ C) :
    ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ C := by
  obtain ⟨c, hc, hpsd⟩ := forall_exists_coe_eq_iff_exists_posSemidef.mp hinc
  obtain ⟨T, hT_coe, _⟩ := (exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
  refine ⟨T, hT_coe, ?_⟩
  rwa [opNorm_inclusion_eq_sSup hT_coe]

/-- Explicit unit-ball inclusion bound without `sSup`: if `C ≥ 0` and every `f₁ : H₁` with
`‖f₁‖ ≤ 1` admits `f₂ : H₂` with `⇑f₂ = ⇑f₁` and `‖f₂‖ ≤ C`, then there exists
`T : H₁ →L[𝕜] H₂` preserving evaluation with `‖T‖ ≤ C`. -/
theorem opNorm_inclusion_le_of_unitBall_le {C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ f₁ : H₁, ‖f₁‖ ≤ 1 → ∃ f₂ : H₂, ⇑f₂ = ⇑f₁ ∧ ‖f₂‖ ≤ C) :
    ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ C := by
  have hinc : ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁ := fun f₁ ↦ by
    by_cases hf₁ : f₁ = 0
    · subst hf₁; exact ⟨0, by simp⟩
    have hpos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁
    obtain ⟨f₂, hf₂, _⟩ := hball _ (norm_inv_smul_le_one' (𝕜' := 𝕜) hf₁)
    refine ⟨(‖f₁‖ : 𝕜) • f₂, funext fun x ↦ ?_⟩
    have hux := congrFun hf₂ x
    simp only [coe_smul, Pi.smul_apply, smul_eq_mul] at hux ⊢
    rw [hux, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne', RCLike.ofReal_one,
      one_mul]
  obtain ⟨c, hc, hpsd⟩ := forall_exists_coe_eq_iff_exists_posSemidef.mp hinc
  obtain ⟨T, hT_coe, _⟩ := (exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).mpr hpsd
  refine ⟨T, hT_coe, T.opNorm_le_bound hC fun f₁ ↦ ?_⟩
  by_cases hf₁ : f₁ = 0
  · simp [hf₁]
  have hpos : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁
  let u : H₁ := ((‖f₁‖⁻¹ : ℝ) : 𝕜) • f₁
  obtain ⟨f₂, hf₂, hf₂_norm⟩ := hball u (norm_inv_smul_le_one' (𝕜' := 𝕜) hf₁)
  have hTu : T u = f₂ := RKHS.ext fun x ↦ (hT_coe u x).trans (congrFun hf₂ x).symm
  rw [← hTu, T.map_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hf₂_norm
  exact ((inv_mul_le_iff₀ hpos).mp hf₂_norm).trans_eq (mul_comm _ _)

/-- Loewner domination from function-space subset inclusion into an RKHS with kernel `K₂`:
if `H₁ ⊆ H₂` as functions and the unit-ball inclusion `sSup` is at most `C`, then
`Matrix.PosSemidef ((C : 𝕜) ^ 2 • K₂ - K₁)`. -/
theorem posSemidef_smul_sub_of_subset {K₁ K₂ : X → X → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y)
    (hK₂ : ∀ x y, kernel H₂ x y 1 = K₂ x y)
    (hinc : ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) {C : ℝ}
    (hC : sSup {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖} ≤ C) :
    Matrix.PosSemidef ((C : 𝕜) ^ 2 • K₂ - K₁) := by
  obtain ⟨T, hT_coe, hT_norm⟩ := opNorm_inclusion_le_of_forall_coe_eq hinc hC
  have hC0 : 0 ≤ C := (norm_nonneg T).trans hT_norm
  exact (exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar hK₁ hK₂ hC0).mp ⟨T, hT_coe, hT_norm⟩

/-- Loewner domination from function-space subset inclusion into an RKHS with shifted kernel
`1 + K'`: if `H₁ ⊆ H₂` as functions and the unit-ball inclusion `sSup` is at most `C`, then
`Matrix.PosSemidef ((C : 𝕜) ^ 2 • (fun x y ↦ 1 + K' x y) - K₁)`. -/
theorem posSemidef_smul_one_add_sub_of_subset {K₁ K' : X → X → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y)
    (hK₂ : ∀ x y, kernel H₂ x y 1 = 1 + K' x y)
    (hinc : ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) {C : ℝ}
    (hC : sSup {r : ℝ | ∃ (f₁ : H₁) (f₂ : H₂), ‖f₁‖ ≤ 1 ∧ ⇑f₂ = ⇑f₁ ∧ r = ‖f₂‖} ≤ C) :
    Matrix.PosSemidef ((C : 𝕜) ^ 2 • (fun x y ↦ 1 + K' x y) - K₁) :=
  posSemidef_smul_sub_of_subset hK₁ hK₂ hinc hC

end ScalarInclusion

/-! ### 4. Tensor-Product Norm Contraction -/

section TensorContraction

variable {𝕜 X₁ X₂ : Type*} [RCLike 𝕜]

private lemma tensorProdSpaceEquivCompletion_comp_tensorProdMapCLM
    {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ X₂ 𝕜]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁'] [RKHS 𝕜 H₁' X₁ 𝕜]
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂'] [RKHS 𝕜 H₂' X₂ 𝕜]
    (J₁ : H₁ →L[𝕜] H₁') (J₂ : H₂ →L[𝕜] H₂') (Ψ : TensorProdSpace H₁ H₂) :
    tensorProdSpaceEquivCompletion H₁' H₂' (tensorProdMapCLM J₁ J₂ Ψ) =
      (TensorProduct.mapL J₁ J₂).completion (tensorProdSpaceEquivCompletion H₁ H₂ Ψ) := by
  rw [← (tensorProdSpaceEquivCompletion H₁ H₂).symm_apply_apply Ψ]
  set z := tensorProdSpaceEquivCompletion H₁ H₂ Ψ
  rw [(tensorProdSpaceEquivCompletion H₁ H₂).apply_symm_apply z]
  have hcont₁ : Continuous fun w : Completion (H₁ ⊗[𝕜] H₂) ↦
      tensorProdSpaceEquivCompletion H₁' H₂'
        (tensorProdMapCLM J₁ J₂ ((tensorProdSpaceEquivCompletion H₁ H₂).symm w)) :=
    (tensorProdSpaceEquivCompletion H₁' H₂').continuous.comp
      ((tensorProdMapCLM J₁ J₂).continuous.comp
        (tensorProdSpaceEquivCompletion H₁ H₂).symm.continuous)
  have hcont₂ : Continuous fun w : Completion (H₁ ⊗[𝕜] H₂) ↦
      (TensorProduct.mapL J₁ J₂).completion w :=
    (TensorProduct.mapL J₁ J₂).completion.continuous
  refine Completion.induction_on z (isClosed_eq hcont₁ hcont₂) fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [tensorProdSpaceEquivCompletion_symm_apply, ← pureTensor_def, tensorProdMapCLM_pureTensor,
      pureTensor_def, tensorProdSpaceEquivCompletion_mk, ContinuousLinearMap.completion_apply_coe,
      TensorProduct.mapL_tmul]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [Completion.coe_add, map_add] at ht₁ ht₂ ⊢
    rw [ht₁, ht₂]

/-- **Binary tensor-product operator norm bound**: `‖tensorProdMapCLM J₁ J₂‖ ≤ ‖J₁‖ * ‖J₂‖`. -/
theorem opNorm_tensorProdMapCLM_le
    {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ X₂ 𝕜]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁'] [RKHS 𝕜 H₁' X₁ 𝕜]
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂'] [RKHS 𝕜 H₂' X₂ 𝕜]
    (J₁ : H₁ →L[𝕜] H₁') (J₂ : H₂ →L[𝕜] H₂') :
    ‖tensorProdMapCLM J₁ J₂‖ ≤ ‖J₁‖ * ‖J₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J₁) (norm_nonneg J₂))
    fun Ψ ↦ ?_
  have hcomp : ∀ w : Completion (H₁ ⊗[𝕜] H₂),
      ‖(TensorProduct.mapL J₁ J₂).completion w‖ ≤ (‖J₁‖ * ‖J₂‖) * ‖w‖ := by
    intro w
    refine Completion.induction_on w
      (isClosed_le (TensorProduct.mapL J₁ J₂).completion.continuous.norm
        (continuous_const.mul continuous_norm)) fun t ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact ((TensorProduct.mapL J₁ J₂).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le J₁ J₂) (norm_nonneg t))
  calc ‖tensorProdMapCLM J₁ J₂ Ψ‖
      = ‖tensorProdSpaceEquivCompletion H₁' H₂' (tensorProdMapCLM J₁ J₂ Ψ)‖ :=
          ((tensorProdSpaceEquivCompletion H₁' H₂').norm_map _).symm
    _ = ‖(TensorProduct.mapL J₁ J₂).completion (tensorProdSpaceEquivCompletion H₁ H₂ Ψ)‖ := by
          rw [tensorProdSpaceEquivCompletion_comp_tensorProdMapCLM]
    _ ≤ (‖J₁‖ * ‖J₂‖) * ‖tensorProdSpaceEquivCompletion H₁ H₂ Ψ‖ := hcomp _
    _ = (‖J₁‖ * ‖J₂‖) * ‖Ψ‖ := by rw [(tensorProdSpaceEquivCompletion H₁ H₂).norm_map]

/-- **Contractive binary tensor inclusion**: if `kernel H₁' - kernel H₁` and
`kernel H₂' - kernel H₂` are positive semidefinite, then `TensorProdSpace H₁ H₂` embeds
contractively into `TensorProdSpace H₁' H₂'` while preserving pointwise evaluation. -/
theorem exists_clm_coe_eq_and_norm_le_one_tensorProd
    {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ X₂ 𝕜]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁'] [RKHS 𝕜 H₁' X₁ 𝕜]
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂'] [RKHS 𝕜 H₂' X₂ 𝕜]
    (h₁ : (kernel H₁' - kernel H₁).PosSemidef)
    (h₂ : (kernel H₂' - kernel H₂).PosSemidef) :
    ∃ T : TensorProdSpace H₁ H₂ →L[𝕜] TensorProdSpace H₁' H₂',
      (∀ Ψ p, T Ψ p = Ψ p) ∧ ‖T‖ ≤ 1 := by
  have h₁' : (((1 : ℝ) : 𝕜) ^ 2 • kernel H₁' - kernel H₁).PosSemidef := by
    rw [RCLike.ofReal_one, one_pow, one_smul]
    exact h₁
  have h₂' : (((1 : ℝ) : 𝕜) ^ 2 • kernel H₂' - kernel H₂).PosSemidef := by
    rw [RCLike.ofReal_one, one_pow, one_smul]
    exact h₂
  obtain ⟨J₁, hJ₁_coe, hJ₁_norm⟩ :=
    (exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := H₁) (H₂ := H₁') zero_le_one).mpr h₁'
  obtain ⟨J₂, hJ₂_coe, hJ₂_norm⟩ :=
    (exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := H₂) (H₂ := H₂') zero_le_one).mpr h₂'
  let T : TensorProdSpace H₁ H₂ →L[𝕜] TensorProdSpace H₁' H₂' := tensorProdMapCLM J₁ J₂
  refine ⟨T, fun Ψ p ↦ tensorProdMapCLM_coe_eq hJ₁_coe hJ₂_coe Ψ p, ?_⟩
  calc ‖T‖ ≤ ‖J₁‖ * ‖J₂‖ := opNorm_tensorProdMapCLM_le J₁ J₂
    _ ≤ 1 * 1 := mul_le_mul hJ₁_norm hJ₂_norm (norm_nonneg J₂) zero_le_one
    _ = 1 := one_mul 1

/-- **Scalar contractive binary tensor inclusion**: if `H₁, H₁'` have scalar kernels `M₁, M₁'`
with `Matrix.PosSemidef (M₁' - M₁)` and `H₂, H₂'` have scalar kernels `M₂, M₂'` with
`Matrix.PosSemidef (M₂' - M₂)`, then `TensorProdSpace H₁ H₂` embeds contractively into
`TensorProdSpace H₁' H₂'` preserving pointwise evaluation. -/
theorem exists_clm_coe_eq_and_norm_le_one_tensorProd_scalar
    {H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ X₂ 𝕜]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁'] [RKHS 𝕜 H₁' X₁ 𝕜]
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂'] [RKHS 𝕜 H₂' X₂ 𝕜]
    {M₁ M₁' : X₁ → X₁ → 𝕜} {M₂ M₂' : X₂ → X₂ → 𝕜}
    (hM₁ : ∀ x y, kernel H₁ x y 1 = M₁ x y) (hM₁' : ∀ x y, kernel H₁' x y 1 = M₁' x y)
    (hM₂ : ∀ x y, kernel H₂ x y 1 = M₂ x y) (hM₂' : ∀ x y, kernel H₂' x y 1 = M₂' x y)
    (h₁ : Matrix.PosSemidef (M₁' - M₁)) (h₂ : Matrix.PosSemidef (M₂' - M₂)) :
    ∃ T : TensorProdSpace H₁ H₂ →L[𝕜] TensorProdSpace H₁' H₂',
      (∀ Ψ p, T Ψ p = Ψ p) ∧ ‖T‖ ≤ 1 := by
  have h₁' : (kernel H₁' - kernel H₁).PosSemidef := by
    rw [kernel_eq_positiveDefiniteKernelOperator hM₁, kernel_eq_positiveDefiniteKernelOperator hM₁',
      ← posSemidef_sub_iff_positiveDefiniteKernelOperator_sub]
    exact h₁
  have h₂' : (kernel H₂' - kernel H₂).PosSemidef := by
    rw [kernel_eq_positiveDefiniteKernelOperator hM₂, kernel_eq_positiveDefiniteKernelOperator hM₂',
      ← posSemidef_sub_iff_positiveDefiniteKernelOperator_sub]
    exact h₂
  exact exists_clm_coe_eq_and_norm_le_one_tensorProd h₁' h₂'

/-- Scalar tensor-product kernel Loewner monotonicity: if `M₁`, `M₁' - M₁`, `M₂'`, and `M₂' - M₂`
are positive semidefinite, then the tensor-product kernel difference
`((x₁, x₂), (y₁, y₂)) ↦ M₁' x₁ y₁ * M₂' x₂ y₂ - M₁ x₁ y₁ * M₂ x₂ y₂` is positive
semidefinite. -/
theorem posSemidef_tensorProd_sub_tensorProd
    {M₁ M₁' : X₁ → X₁ → 𝕜} {M₂ M₂' : X₂ → X₂ → 𝕜}
    (hM₁ : Matrix.PosSemidef M₁) (h₁ : Matrix.PosSemidef (M₁' - M₁))
    (hM₂' : Matrix.PosSemidef M₂') (h₂ : Matrix.PosSemidef (M₂' - M₂)) :
    Matrix.PosSemidef
      fun p q : X₁ × X₂ ↦ M₁' p.1 q.1 * M₂' p.2 q.2 - M₁ p.1 q.1 * M₂ p.2 q.2 := by
  have heq₁ : (Matrix.submatrix (Matrix.of (M₁' - M₁)) Prod.fst Prod.fst :
      Matrix (X₁ × X₂) (X₁ × X₂) 𝕜) =
      ((fun p q : X₁ × X₂ ↦ M₁' p.1 q.1) - fun p q ↦ M₁ p.1 q.1) := rfl
  have heq₂ : (Matrix.submatrix (Matrix.of (M₂' - M₂)) Prod.snd Prod.snd :
      Matrix (X₁ × X₂) (X₁ × X₂) 𝕜) =
      ((fun p q : X₁ × X₂ ↦ M₂' p.2 q.2) - fun p q ↦ M₂ p.2 q.2) := rfl
  exact posSemidef_mul_sub_mul
    (hM₁.submatrix Prod.fst) (heq₁ ▸ h₁.submatrix (Prod.fst : X₁ × X₂ → X₁))
    (hM₂'.submatrix Prod.snd) (heq₂ ▸ h₂.submatrix (Prod.snd : X₁ × X₂ → X₂))

end TensorContraction

section FinTensorContraction

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Iterated tensor-product operator norm bound**: for evaluation-preserving bounded operators
`J i : H i →L[𝕜] H' i`, `‖finTensorProdMapCLM J‖ ≤ ∏ i, ‖J i‖`. -/
theorem opNorm_finTensorProdMapCLM_le
    {d : ℕ} {X : Fin d → Type*} {H H' : Fin d → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
    [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
    [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜]
    {J : ∀ i, H i →L[𝕜] H' i} (hJ : ∀ i f x, J i f x = f x) :
    ‖finTensorProdMapCLM (𝕜 := 𝕜) J‖ ≤ ∏ i, ‖J i‖ := by
  let K : ∀ i, X i → X i → 𝕜 := fun i x y ↦ kernel (H i) x y 1
  let K' : ∀ i, X i → X i → 𝕜 := fun i x y ↦ kernel (H' i) x y 1
  have hK_psd : ∀ i, Matrix.PosSemidef (K i) := fun i ↦
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H i) fun _ _ ↦ rfl).1
  have hdom : ∀ i, Matrix.PosSemidef ((‖J i‖ : 𝕜) ^ 2 • K' i - K i) := fun i ↦
    (exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar (H₁ := H i) (H₂ := H' i)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (norm_nonneg (J i))).mp ⟨J i, hJ i, le_rfl⟩
  let A : Fin d → (∀ i, X i) → (∀ i, X i) → 𝕜 := fun i x y ↦ K i (x i) (y i)
  let B : Fin d → (∀ i, X i) → (∀ i, X i) → 𝕜 := fun i x y ↦ (‖J i‖ : 𝕜) ^ 2 * K' i (x i) (y i)
  have hAB : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Matrix.PosSemidef (A i) ∧ Matrix.PosSemidef (B i - A i) := fun i _ ↦ by
    refine ⟨(hK_psd i).submatrix fun x : ∀ j, X j ↦ x i, ?_⟩
    have heq_sub : B i - A i =
        Matrix.submatrix (Matrix.of ((‖J i‖ : 𝕜) ^ 2 • K' i - K i))
          (fun x : ∀ j, X j ↦ x i) (fun x : ∀ j, X j ↦ x i) := rfl
    rw [heq_sub]
    exact (hdom i).submatrix fun x : ∀ j, X j ↦ x i
  have hprod := posSemidef_schur_finset_prod_sub_finset_prod (Finset.univ : Finset (Fin d))
    hAB
  have heq : (fun x y : ∀ i, X i ↦ ∏ i, B i x y - ∏ i, A i x y) =
      ((∏ i, ‖J i‖ : ℝ) : 𝕜) ^ 2 •
        (fun x y : ∀ i, X i ↦ kernel (FinTensorProdSpace X H') x y 1) -
        fun x y : ∀ i, X i ↦ kernel (FinTensorProdSpace X H) x y 1 := by
    ext x y
    simp only [B, A, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kernel_finTensorProdSpace]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, RCLike.ofReal_prod]
  rw [heq] at hprod
  have hnonneg : 0 ≤ ∏ i, ‖J i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (J i)
  obtain ⟨T, hT_coe, hT_norm⟩ :=
    (exists_clm_coe_eq_and_norm_le_iff_posSemidef_scalar
      (H₁ := FinTensorProdSpace X H) (H₂ := FinTensorProdSpace X H')
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hnonneg).mpr hprod
  have huniq : finTensorProdMapCLM (𝕜 := 𝕜) J = T :=
    clm_coe_eq_unique (finTensorProdMapCLM_coe_eq hJ) hT_coe
  rwa [huniq]

/-- **Contractive iterated tensor inclusion**: if `(kernel (H' i) - kernel (H i)).PosSemidef` for
every `i : Fin d`, then `FinTensorProdSpace X H` embeds contractively into
`FinTensorProdSpace X H'` preserving pointwise evaluation. -/
theorem exists_clm_coe_eq_and_norm_le_one_finTensorProd
    {d : ℕ} {X : Fin d → Type*} {H H' : Fin d → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
    [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
    [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜]
    (h : ∀ i, (kernel (H' i) - kernel (H i)).PosSemidef) :
    ∃ T : FinTensorProdSpace (𝕜 := 𝕜) X H →L[𝕜] FinTensorProdSpace (𝕜 := 𝕜) X H',
      (∀ Ψ x, T Ψ x = Ψ x) ∧ ‖T‖ ≤ 1 := by
  have hJ_exists : ∀ i : Fin d,
      ∃ J : H i →L[𝕜] H' i, (∀ f x, J f x = f x) ∧ ‖J‖ ≤ 1 := fun i ↦ by
    have hi : (((1 : ℝ) : 𝕜) ^ 2 • kernel (H' i) - kernel (H i)).PosSemidef := by
      rw [RCLike.ofReal_one, one_pow, one_smul]
      exact h i
    exact (exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := H i) (H₂ := H' i)
      zero_le_one).mpr hi
  choose J hJ_coe hJ_norm using hJ_exists
  refine ⟨finTensorProdMapCLM (𝕜 := 𝕜) J, finTensorProdMapCLM_coe_eq hJ_coe, ?_⟩
  calc ‖finTensorProdMapCLM (𝕜 := 𝕜) J‖ ≤ ∏ i, ‖J i‖ := opNorm_finTensorProdMapCLM_le hJ_coe
    _ ≤ ∏ _i : Fin d, (1 : ℝ) := by gcongr with i; exact hJ_norm i
    _ = 1 := by simp

end FinTensorContraction

/-! ### 5. Restriction Operator and General Restriction Inclusion -/

section RestrictionOperator

variable {𝕜 X Y V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V]

/-- Canonical quotient contraction `H →L[𝕜] PullbackSpace H φ` sending `f ↦ [f]`. -/
def pullbackQuotCLM (φ : Y → X) : H →L[𝕜] PullbackSpace H φ :=
  (pullbackKer H φ).mkQL

/-- Unfolding formula for `RKHS.pullbackQuotCLM`. -/
theorem pullbackQuotCLM_def (φ : Y → X) :
    pullbackQuotCLM H φ = (pullbackKer H φ).mkQL := by rfl

/-- Quotient-class equality for `RKHS.pullbackQuotCLM`. -/
theorem pullbackQuotCLM_eq_mk (φ : Y → X) (f : H) :
    pullbackQuotCLM H φ f = Submodule.Quotient.mk f := by rfl

/-- Canonical restriction operator `H →L[𝕜] RestrictSpace H S` sending `f ↦ [f]`. -/
def restrictCLM (S : Set X) : H →L[𝕜] RestrictSpace H S :=
  pullbackQuotCLM H (Subtype.val : S → X)

/-- Unfolding formula for `RKHS.restrictCLM`. -/
theorem restrictCLM_def (S : Set X) :
    restrictCLM H S = pullbackQuotCLM H (Subtype.val : S → X) := by rfl

/-- Quotient-class equality for `RKHS.restrictCLM`. -/
theorem restrictCLM_eq_mk (S : Set X) (f : H) :
    restrictCLM H S f = Submodule.Quotient.mk f := by rfl

variable {H}

/-- Pointwise norm bound `‖pullbackQuotCLM H φ f‖ ≤ ‖f‖`. -/
theorem norm_pullbackQuotCLM_apply_le (φ : Y → X) (f : H) :
    ‖pullbackQuotCLM H φ f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le _ _

/-- Operator norm bound `‖pullbackQuotCLM H φ‖ ≤ 1`. -/
theorem opNorm_pullbackQuotCLM_le_one (φ : Y → X) :
    ‖pullbackQuotCLM H φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_pullbackQuotCLM_apply_le φ f

/-- Pointwise norm bound `‖restrictCLM H S f‖ ≤ ‖f‖`. -/
theorem norm_restrictCLM_apply_le (S : Set X) (f : H) :
    ‖restrictCLM H S f‖ ≤ ‖f‖ :=
  norm_pullbackQuotCLM_apply_le (Subtype.val : S → X) f

/-- Operator norm bound `‖restrictCLM H S‖ ≤ 1`. -/
theorem opNorm_restrictCLM_le_one (S : Set X) :
    ‖restrictCLM H S‖ ≤ 1 :=
  opNorm_pullbackQuotCLM_le_one (H := H) (Subtype.val : S → X)

variable [CompleteSpace H]

/-- Evaluating `pullbackQuotCLM H φ f` at `y : Y` returns `f (φ y)`. -/
@[simp, grind =]
theorem pullbackQuotCLM_apply (φ : Y → X) (f : H) (y : Y) :
    pullbackQuotCLM H φ f y = f (φ y) := by
  rw [pullbackQuotCLM_eq_mk, pullbackSpace_mk_apply]

/-- Evaluating `restrictCLM H S f` at `x : S` returns `f x`. -/
@[simp, grind =]
theorem restrictCLM_apply (S : Set X) (f : H) (x : S) :
    restrictCLM H S f x = f x := by
  rw [restrictCLM_def, pullbackQuotCLM_apply]

/-- A function `g : Y → V` belongs to `PullbackSpace H φ` if and only if `g = h ∘ φ` for some
`h : H`. -/
theorem exists_coe_eq_pullbackSpace_iff {φ : Y → X} {g : Y → V} :
    (∃ f : PullbackSpace H φ, ⇑f = g) ↔ ∃ h : H, ∀ y : Y, g y = h (φ y) := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective (pullbackKer H φ) f
    exact ⟨h, fun y ↦ pullbackSpace_mk_apply φ h y⟩
  · rintro ⟨h, hg⟩
    exact ⟨Submodule.Quotient.mk h, funext fun y ↦ (pullbackSpace_mk_apply φ h y).trans (hg y).symm⟩

/-- A function `g : S → V` belongs to `RestrictSpace H S` if and only if `g` is the restriction
of some `h : H` to `S`. -/
theorem exists_coe_eq_restrictSpace_iff {S : Set X} {g : S → V} :
    (∃ f : RestrictSpace H S, ⇑f = g) ↔ ∃ h : H, ∀ x : S, g x = h x :=
  exists_coe_eq_pullbackSpace_iff

/-- **Variational norm formula for `PullbackSpace`**: `‖f‖` is the infimum of `‖h‖` over all
`h : H` agreeing with `f` along `φ`. -/
theorem norm_pullbackSpace_eq_sInf (φ : Y → X) (f : PullbackSpace H φ) :
    ‖f‖ = sInf {r : ℝ | ∃ h : H, (∀ y : Y, f y = h (φ y)) ∧ r = ‖h‖} := by
  have hcoe : ∀ h : H, ⇑(Submodule.Quotient.mk h : PullbackSpace H φ) = pullbackCLM H φ h :=
    fun h ↦ funext fun y ↦ (pullbackSpace_mk_apply φ h y).trans (pullbackCLM_apply φ h y).symm
  simpa only [pullbackCLM_apply] using
    quotient_norm_eq_sInf (T := pullbackCLM H φ) (pullbackKer_def H φ) hcoe f

/-- **Variational norm formula for `RestrictSpace`**: `‖f‖` is the infimum of `‖h‖` over all
extensions `h : H` agreeing with `f` on `S`. -/
theorem norm_restrictSpace_eq_sInf (S : Set X) (f : RestrictSpace H S) :
    ‖f‖ = sInf {r : ℝ | ∃ h : H, (∀ x : S, f x = h x) ∧ r = ‖h‖} :=
  norm_pullbackSpace_eq_sInf (Subtype.val : S → X) f

end RestrictionOperator

section RestrictionInclusion

variable {𝕜 X Y V H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X V]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace V] [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Uniqueness of continuous linear maps `H₁ →L[𝕜] H₂` preserving function values along `φ`. -/
theorem clm_coe_eq_comp_unique [RKHS 𝕜 H₂ Y V] (φ : Y → X) {T₁ T₂ : H₁ →L[𝕜] H₂}
    (h₁ : ∀ f₁ y, T₁ f₁ y = f₁ (φ y)) (h₂ : ∀ f₁ y, T₂ f₁ y = f₁ (φ y)) :
    T₁ = T₂ := by
  ext f₁ y
  rw [h₁, h₂]

omit [CompleteSpace V] [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Uniqueness of continuous linear maps `H₁ →L[𝕜] H₂` preserving function values on `S`. -/
theorem clm_coe_eq_on_unique {S : Set X} [RKHS 𝕜 H₂ S V] {T₁ T₂ : H₁ →L[𝕜] H₂}
    (h₁ : ∀ f₁ (x : S), T₁ f₁ x = f₁ x) (h₂ : ∀ f₁ (x : S), T₂ f₁ x = f₁ x) :
    T₁ = T₂ :=
  clm_coe_eq_comp_unique (Subtype.val : S → X) h₁ h₂

/-- **Aronszajn bounded pullback inclusion**: for `c ≥ 0`, there exists `T : H₁ →L[𝕜] H₂`
satisfying `T f₁ y = f₁ (φ y)` and `‖T‖ ≤ c` if and only if
`((c : 𝕜) ^ 2 • kernel H₂ - (kernel H₁).submatrix φ φ).PosSemidef`. -/
theorem exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef [RKHS 𝕜 H₂ Y V] (φ : Y → X)
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ y, T f₁ y = f₁ (φ y)) ∧ ‖T‖ ≤ c) ↔
      ((c : 𝕜) ^ 2 • kernel H₂ - (kernel H₁).submatrix φ φ).PosSemidef := by
  have hker : kernel (PullbackSpace H₁ φ) = (kernel H₁).submatrix φ φ := by
    apply Matrix.ext
    intro y₁ y₂
    exact kernel_pullbackSpace (H := H₁) φ y₁ y₂
  rw [← hker, ← exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := PullbackSpace H₁ φ)
    (H₂ := H₂) hc]
  constructor
  · rintro ⟨T, hT_coe, hT_norm⟩
    have hker_le : pullbackKer H₁ φ ≤ T.ker := fun f₁ hf₁ ↦ by
      rw [LinearMap.mem_ker]
      refine RKHS.ext fun y ↦ ?_
      have hTy := hT_coe f₁ y
      rw [mem_pullbackKer_iff.mp hf₁ y] at hTy
      simpa using hTy
    let T' : PullbackSpace H₁ φ →L[𝕜] H₂ := (pullbackKer H₁ φ).liftQL T hker_le
    refine ⟨T', fun q y ↦ ?_, ContinuousLinearMap.opNorm_le_bound _ hc fun q ↦ ?_⟩
    · obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective (pullbackKer H₁ φ) q
      change T f₁ y = _
      rw [hT_coe f₁ y, pullbackSpace_mk_apply]
    · obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective (pullbackKer H₁ φ) q
      let p : H₁ := (pullbackKer H₁ φ)ᗮ.starProjection f₁
      have hmk : (Submodule.Quotient.mk f₁ : PullbackSpace H₁ φ) = Submodule.Quotient.mk p := by
        rw [Submodule.Quotient.eq]
        have hmem := (pullbackKer H₁ φ)ᗮ.sub_starProjection_mem_orthogonal f₁
        rwa [Submodule.orthogonal_orthogonal] at hmem
      have hT'_eq : T' (Submodule.Quotient.mk f₁) = T p := by
        rw [hmk]
        rfl
      rw [hT'_eq, norm_mk_pullbackSpace_eq_norm_starProjection]
      exact (T.le_opNorm p).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg p))
  · rintro ⟨T', hT'_coe, hT'_norm⟩
    refine ⟨T'.comp (pullbackQuotCLM H₁ φ), fun f₁ y ↦ ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, hT'_coe, pullbackQuotCLM_apply]
    · calc ‖T'.comp (pullbackQuotCLM H₁ φ)‖
          ≤ ‖T'‖ * ‖pullbackQuotCLM H₁ φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ c * 1 := mul_le_mul hT'_norm (opNorm_pullbackQuotCLM_le_one φ)
            (norm_nonneg _) hc
        _ = c := mul_one c

/-- **Aronszajn bounded restriction inclusion**: for `S : Set X`, `H₁` on `X`, `H₂` on `S`, and
`c ≥ 0`, there exists `T : H₁ →L[𝕜] H₂` preserving values on `S` with `‖T‖ ≤ c` if and only if
`((c : 𝕜) ^ 2 • kernel H₂ - (kernel H₁).submatrix Subtype.val Subtype.val).PosSemidef`. -/
theorem exists_clm_coe_eq_on_and_norm_le_iff_posSemidef {S : Set X} [RKHS 𝕜 H₂ S V]
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ (x : S), T f₁ x = f₁ x) ∧ ‖T‖ ≤ c) ↔
      ((c : 𝕜) ^ 2 • kernel H₂ -
        (kernel H₁).submatrix (Subtype.val : S → X) Subtype.val).PosSemidef :=
  exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef (Subtype.val : S → X) hc

/-- **Aronszajn closed-graph restriction inclusion**: every function in `H₁` restricts to an
element of `H₂` on `S` if and only if there exists `c ≥ 0` such that
`((c : 𝕜) ^ 2 • kernel H₂ - (kernel H₁).submatrix Subtype.val Subtype.val).PosSemidef`. -/
theorem forall_exists_coe_eq_on_iff_exists_posSemidef {S : Set X} [RKHS 𝕜 H₂ S V] :
    (∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ((c : 𝕜) ^ 2 • kernel H₂ -
        (kernel H₁).submatrix (Subtype.val : S → X) Subtype.val).PosSemidef := by
  have hker : kernel (RestrictSpace H₁ S) =
      (kernel H₁).submatrix (Subtype.val : S → X) Subtype.val := by
    apply Matrix.ext
    intro x₁ x₂
    exact kernel_pullbackSpace (H := H₁) (Subtype.val : S → X) x₁ x₂
  have heqv : (∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x) ↔
      ∀ q : RestrictSpace H₁ S, ∃ f₂ : H₂, ⇑f₂ = ⇑q := by
    constructor
    · intro h q
      obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨f₂, hf₂⟩ := h f₁
      exact ⟨f₂, funext fun x ↦ (hf₂ x).trans (pullbackSpace_mk_apply _ f₁ x).symm⟩
    · intro h f₁
      obtain ⟨f₂, hf₂⟩ := h (restrictCLM H₁ S f₁)
      exact ⟨f₂, fun x ↦ (congrFun hf₂ x).trans (restrictCLM_apply S f₁ x)⟩
  rw [heqv, forall_exists_coe_eq_iff_exists_posSemidef, hker]

end RestrictionInclusion

section ScalarRestrictionInclusion

variable {𝕜 X H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X 𝕜]
  {S : Set X}
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ S 𝕜]

private lemma submatrix_kernel_eq_positiveDefiniteKernelOperator
    {K₁ : X → X → 𝕜} (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) :
    (kernel H₁).submatrix (Subtype.val : S → X) Subtype.val =
      TauCeti.positiveDefiniteKernelOperator fun x y : S ↦ K₁ x y := by
  rw [kernel_eq_positiveDefiniteKernelOperator hK₁]
  exact Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [TauCeti.positiveDefiniteKernelOperator_apply]

/-- **Scalar Aronszajn bounded restriction inclusion**: for scalar RKHSs `H₁` on `X` and `H₂` on
`S` with kernels `K₁` and `K₂`, and `c ≥ 0`, there exists `T : H₁ →L[𝕜] H₂` preserving values on
`S` with `‖T‖ ≤ c` if and only if `Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - fun x y : S ↦ K₁ x y)`. -/
theorem exists_clm_coe_eq_on_and_norm_le_iff_posSemidef_scalar
    {K₁ : X → X → 𝕜} {K₂ : S → S → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) (hK₂ : ∀ x y : S, kernel H₂ x y 1 = K₂ x y)
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : H₁ →L[𝕜] H₂, (∀ f₁ (x : S), T f₁ x = f₁ x) ∧ ‖T‖ ≤ c) ↔
      Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - fun x y : S ↦ K₁ x y) := by
  rw [exists_clm_coe_eq_on_and_norm_le_iff_posSemidef hc,
    submatrix_kernel_eq_positiveDefiniteKernelOperator hK₁,
    kernel_eq_positiveDefiniteKernelOperator hK₂,
    ← posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub]

/-- **Scalar Aronszajn closed-graph restriction inclusion**: every element of `H₁` restricts to an
element of `H₂` on `S` if and only if there exists `c ≥ 0` with
`Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - fun x y : S ↦ K₁ x y)`. -/
theorem forall_exists_coe_eq_on_iff_exists_posSemidef_scalar
    {K₁ : X → X → 𝕜} {K₂ : S → S → 𝕜}
    (hK₁ : ∀ x y, kernel H₁ x y 1 = K₁ x y) (hK₂ : ∀ x y : S, kernel H₂ x y 1 = K₂ x y) :
    (∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x) ↔
      ∃ c : ℝ, 0 ≤ c ∧ Matrix.PosSemidef ((c : 𝕜) ^ 2 • K₂ - fun x y : S ↦ K₁ x y) := by
  rw [forall_exists_coe_eq_on_iff_exists_posSemidef,
    submatrix_kernel_eq_positiveDefiniteKernelOperator hK₁,
    kernel_eq_positiveDefiniteKernelOperator hK₂]
  simp_rw [← posSemidef_smul_sub_iff_positiveDefiniteKernelOperator_smul_sub]

end ScalarRestrictionInclusion

/-! ### 6. Positive and Negative Witnesses on `Fin 2` and `ℕ` -/

section Witnesses

private lemma kernel_finTwoIdSpace (x y : Fin 2) :
    kernel FinTwoIdSpace x y 1 = if x = y then (1 : ℝ) else 0 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_finTwo_id⟩
  rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private lemma kernel_restrict_finTwoConstSpace (S : Set (Fin 2)) (x y : S) :
    kernel (RestrictSpace FinTwoConstSpace S) x y 1 = (1 : ℝ) := by
  have hpsd_const : Matrix.PosSemidef (fun _ _ : Fin 2 ↦ (1 : ℝ)) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : Fin 2 ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul]
  rw [kernel_pullbackSpace]
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun _ _ : Fin 2 ↦ (1 : ℝ))).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd_const⟩
  rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private lemma not_posSemidef_smul_const_sub_id_univ_finTwo (c : ℝ) :
    ¬ Matrix.PosSemidef
      ((c ^ 2) • (fun _ _ : (Set.univ : Set (Fin 2)) ↦ (1 : ℝ)) -
        fun x y : (Set.univ : Set (Fin 2)) ↦
          if (x : Fin 2) = (y : Fin 2) then (1 : ℝ) else 0) := by
  intro hpsd
  have hsum := (TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mp hpsd).2
    (ι := Fin 2) (fun i ↦ ⟨i, trivial⟩) ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, ↓reduceIte] at hsum
  norm_num at hsum
  linarith

/-- Nontrivial positive witnesses on `Fin 2` and `ℕ` for `RKHS.kernelSum`, Hadamard Loewner
monotonicity, and `RKHS.restrictCLM`:
1. Geometric-weight kernel superposition over `ℕ` yields a PSD kernel `K_const + K_id` on `Fin 2`.
2. Hadamard Loewner monotonicity of `K_const ≤ 2 • K_id` yields `(4 • K_id - K_const).PosSemidef`.
3. Restricting `FinTwoIdSpace` to `S = {0}` via `restrictCLM` has operator norm `≤ 1`, drops the
   norm of `kerFun FinTwoIdSpace 1 1` strictly (`0 < 1`), and admits a bounded restriction inclusion
   from `FinTwoIdSpace` into `RestrictSpace FinTwoConstSpace S`. -/
theorem kernelSuperposition_finTwo_witnesses :
    let K_const : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let K_id : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
    let K_seq : ℕ → Fin 2 → Fin 2 → ℝ := fun n ↦ if n = 0 then K_const else K_id
    Matrix.PosSemidef (kernelSum w K_seq) ∧
      Matrix.PosSemidef (4 • K_id - K_const) ∧
      (‖restrictCLM FinTwoIdSpace ({(0 : Fin 2)} : Set (Fin 2))‖ ≤ 1 ∧
        ‖restrictCLM FinTwoIdSpace ({(0 : Fin 2)} : Set (Fin 2))
          (kerFun FinTwoIdSpace 1 1)‖ = 0 ∧
        0 < ‖kerFun FinTwoIdSpace 1 1‖) ∧
      (∀ f₁ : FinTwoIdSpace,
        ∃ f₂ : RestrictSpace FinTwoConstSpace ({(0 : Fin 2)} : Set (Fin 2)),
          ∀ x : ({(0 : Fin 2)} : Set (Fin 2)), f₂ x = f₁ x) := by
  intro K_const K_id w K_seq
  have hpsd_const : Matrix.PosSemidef K_const :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : Fin 2 ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul]
  have hpsd_id : Matrix.PosSemidef K_id := posSemidef_finTwo_id
  have hdom : Matrix.PosSemidef (2 • K_id - K_const) := by
    have heq : (2 • Matrix.of K_id - Matrix.of K_const : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.vecMulVec ![(1 : ℝ), -1] (star ![(1 : ℝ), -1]) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [K_id, K_const, two_smul, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hvec : (Matrix.vecMulVec ![(1 : ℝ), -1] (star ![(1 : ℝ), -1])).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star _
    have heq' : (2 • Matrix.of K_id - Matrix.of K_const : Matrix (Fin 2) (Fin 2) ℝ) =
        2 • K_id - K_const := rfl
    exact heq' ▸ heq ▸ hvec
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine posSemidef_kernelSum_of_summable_re_diag
      (fun n ↦ by positivity)
      (fun n ↦ by dsimp [K_seq]; split_ifs <;> assumption)
      fun x ↦ ?_
    have hre (n : ℕ) : RCLike.re (K_seq n x x) = 1 := by
      dsimp [K_seq]
      split_ifs <;> simp [K_const, K_id]
    simp_rw [hre, mul_one]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · have hhad := posSemidef_mul_sub_mul_of_nonneg
      hpsd_const hdom hpsd_const hdom
    have heq : (fun i j : Fin 2 ↦ (2 • K_id) i j * (2 • K_id) i j - K_const i j * K_const i j) =
        4 • K_id - K_const := by
      ext i j
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      fin_cases i <;> fin_cases j <;> simp [K_id, K_const] <;> norm_num
    exact heq ▸ hhad
  · refine ⟨opNorm_restrictCLM_le_one _, ?_, ?_⟩
    · have hker_mem : kerFun FinTwoIdSpace 1 1 ∈
          pullbackKer FinTwoIdSpace (Subtype.val : ({(0 : Fin 2)} : Set (Fin 2)) → Fin 2) := by
        rw [mem_pullbackKer_iff]
        rintro ⟨x, hx⟩
        have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
        subst hx0
        change kerFun FinTwoIdSpace 1 1 0 = 0
        rw [kerFun_apply, kernel_finTwoIdSpace]
        simp
      have hzero : restrictCLM FinTwoIdSpace ({(0 : Fin 2)} : Set (Fin 2))
          (kerFun FinTwoIdSpace 1 1) = 0 := by
        rw [restrictCLM_eq_mk, Submodule.Quotient.mk_eq_zero]
        exact hker_mem
      rw [hzero, norm_zero]
    · have hsq : ‖kerFun FinTwoIdSpace 1 1‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℝ), kerFun_inner, kerFun_apply, kernel_finTwoIdSpace]
        simp
      have hne : ‖kerFun FinTwoIdSpace 1 1‖ ≠ 0 := by
        intro hz
        rw [hz, zero_pow two_ne_zero] at hsq
        norm_num at hsq
      exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  · intro f₁
    let S : Set (Fin 2) := {(0 : Fin 2)}
    refine ((forall_exists_coe_eq_on_iff_exists_posSemidef_scalar
      kernel_finTwoIdSpace (kernel_restrict_finTwoConstSpace S)).mpr ⟨1, zero_le_one, ?_⟩) f₁
    have heq : (0 : Matrix S S ℝ) =
        (((1 : ℝ) : ℝ) ^ 2 • (fun _ _ : S ↦ (1 : ℝ)) - fun x y : S ↦ K_id x y) := by
      apply Matrix.ext
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      have hy0 : y = 0 := Set.mem_singleton_iff.mp hy
      subst hx0 hy0
      simp [K_id]
    exact heq ▸ Matrix.PosSemidef.zero

/-- Negative witnesses for non-summability of `kernelSum` on `ℕ` and failure of restriction
inclusion on `Fin 2`:
1. With unit weights `w = 1` and constant-one PSD kernels on `ℕ`, diagonal real-part summability
   fails at every point.
2. On `S = Set.univ : Set (Fin 2)`, restricting `FinTwoIdSpace` into
   `RestrictSpace FinTwoConstSpace Set.univ` fails, and
   `Matrix.PosSemidef ((c : ℝ) ^ 2 • K_const - K_id)` fails for all `c ≥ 0`. -/
theorem kernelSuperposition_negative_witnesses :
    (∀ _ : Fin 2, ¬ Summable fun _ : ℕ ↦ (1 : ℝ) * RCLike.re ((1 : ℝ))) ∧
      ¬ (∀ f₁ : FinTwoIdSpace,
        ∃ f₂ : RestrictSpace FinTwoConstSpace (Set.univ : Set (Fin 2)),
          ∀ x : (Set.univ : Set (Fin 2)), f₂ x = f₁ x) ∧
      ∀ c : ℝ, 0 ≤ c →
        ¬ Matrix.PosSemidef
          ((c ^ 2) • (fun _ _ : (Set.univ : Set (Fin 2)) ↦ (1 : ℝ)) -
            fun x y : (Set.univ : Set (Fin 2)) ↦
              if (x : Fin 2) = (y : Fin 2) then (1 : ℝ) else 0) := by
  refine ⟨fun _ hsum ↦ ?_, fun hinc ↦ ?_,
    fun c _ ↦ not_posSemidef_smul_const_sub_id_univ_finTwo c⟩
  · simp only [RCLike.re_to_real, mul_one] at hsum
    exact (inferInstance : Infinite ℕ).not_finite (Finite.of_summable_const zero_lt_one hsum)
  · obtain ⟨c, _, hpsd⟩ := (forall_exists_coe_eq_on_iff_exists_posSemidef_scalar
      kernel_finTwoIdSpace (kernel_restrict_finTwoConstSpace Set.univ)).mp hinc
    exact not_posSemidef_smul_const_sub_id_univ_finTwo c hpsd

end Witnesses

end RKHS
