/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Analysis.PositiveDefinite.Aronszajn

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Vector-Valued RKHS Multipliers, Rescaling, Maximum Modulus, and Zero-Vanishing Kernels

Foundational reproducing-kernel Hilbert space multiplier theory (`namespace RKHS`) for complete
Nevanlinna–Pick interpolation, built on Mathlib's `RKHS`, TauCeti's
`Matrix.PosSemidef.KolmogorovSpace`, and PaperLib's Aronszajn and Drury–Arveson infrastructure:

1. **Scalar positive-semidefinite helpers**: Loewner diagonal comparison and the `2 × 2` complex
   Hermitian characterization.
2. **Vector-valued RKHS of a scalar kernel**: `RKHS.scalarOpKernel k F` realizing `k ⊗ I_F` and its
   positive semidefiniteness `RKHS.posSemidef_scalarOpKernel`.
3. **Multiplier defect kernel, contractive multipliers, Closed Graph Theorem, and matrix
   specialization**: `RKHS.multiplierDefectKernel`, `RKHS.IsContractiveMultiplier`, the three-way
   characterization `RKHS.isContractiveMultiplier_tfae` (and norm-`c` form
   `RKHS.exists_multCLM_norm_le_tfae`), uniqueness and adjoint identities, the Closed Graph Theorem
   `RKHS.exists_multCLM_of_forall_mem`, and the `N × N` block-matrix equivalence
   `RKHS.matrixMultiplierDefect` / `RKHS.posSemidef_matrixMultiplierDefect_iff`.
4. **Rescaling invariance**: `RKHS.rescaleKernel`, `RKHS.posSemidef_rescaleKernel`, and isometric
   invariance of multiplier defect kernels and norms under non-vanishing rescalings.
5. **Maximum Modulus Principle**: constancy of scalar-valued contractive multipliers attaining
   norm `1` on a non-vanishing kernel, and the dichotomy `‖B z w‖ < 1` everywhere or `B ≡ 1`.
6. **Zero-vanishing subspace kernels and Schur complements**: `RKHS.zeroSubmodule`,
   `RKHS.zeroKernel`, `RKHS.schurKernel`, the singleton compression identity
   `RKHS.kernel_zeroSubmodule_singleton` / `RKHS.zeroKernel_singleton`,
   `RKHS.posSemidef_schurKernel`, and point insertion `RKHS.zeroKernel_insert`.
7. **Non-vacuity and sharpness witnesses** on `Fin 2` and `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `RKHS.posSemidef_sub_diag_le`, `RKHS.posSemidef_finTwo_complex_iff`.
* `RKHS.scalarOpKernel`, `RKHS.posSemidef_scalarOpKernel`,
  `RKHS.scalarOpKernel_self_eq_positiveDefiniteKernelOperator`,
  `RKHS.posSemidef_positiveDefiniteKernelOperator_iff`.
* `RKHS.multiplierDefectKernel`, `RKHS.IsContractiveMultiplier`, `RKHS.multCLM_unique`,
  `RKHS.adjoint_multCLM_kerFun`, `RKHS.adjoint_multCLM_eq`, `RKHS.exists_multCLM_norm_le_tfae`,
  `RKHS.isContractiveMultiplier_tfae`, `RKHS.exists_multCLM_of_forall_mem`,
  `RKHS.matrixMultiplierDefect`, `RKHS.posSemidef_matrixMultiplierDefect_iff`.
* `RKHS.rescaleKernel`, `RKHS.posSemidef_rescaleKernel`,
  `RKHS.posSemidef_multiplierDefectKernel_rescaleKernel_iff`,
  `RKHS.posSemidef_multiplierDefectKernel_rescaleKernel_smul_iff`,
  `RKHS.exists_multCLM_norm_le_rescaleKernel_iff`.
* `RKHS.eq_const_of_posSemidef_multiplierDefectKernel_of_norm_eq_one`,
  `RKHS.norm_lt_one_or_eq_one_of_posSemidef_one_sub_mul`.
* `RKHS.zeroSubmodule`, `RKHS.isClosed_zeroSubmodule`, `RKHS.completeSpace_zeroSubmodule`,
  `RKHS.zeroKernel`, `RKHS.posSemidef_zeroKernel`, `RKHS.zeroKernel_eq_zero_left`,
  `RKHS.zeroKernel_eq_zero_right`, `RKHS.schurKernel`, `RKHS.kernel_zeroSubmodule_singleton`,
  `RKHS.zeroKernel_singleton`, `RKHS.posSemidef_schurKernel`, `RKHS.zeroKernel_insert`.
* `RKHS.multipliers_finTwo_witnesses`, `RKHS.multipliers_unitDisk_witnesses`.

## References

* Scott McCullough, Georgios Tsikalas, *The complete Pick property for pairs of kernels and
  Shimorin's factorization*, arXiv:2405.16319 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Matrix Submodule
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

namespace RKHS

/-! ### 1. Scalar Positive-Semidefinite Kernel Helpers -/

section ScalarPosSemidefHelpers

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- If `A - B` is positive semidefinite for scalar kernels `A, B : Matrix X X 𝕜`, then
`RCLike.re (B x x) ≤ RCLike.re (A x x)` for every `x : X`. -/
theorem posSemidef_sub_diag_le {A B : Matrix X X 𝕜} (h : (A - B).PosSemidef) (x : X) :
    RCLike.re (B x x) ≤ RCLike.re (A x x) := by
  have hre : 0 ≤ RCLike.re ((A - B) x x) := (RCLike.nonneg_iff.mp (h.diag_nonneg (i := x))).1
  rw [Matrix.sub_apply, map_sub, sub_nonneg] at hre
  exact hre

/-- A `2 × 2` complex Hermitian matrix `A` is positive semidefinite if and only if its two diagonal
real parts are nonnegative and `‖A 0 1‖ ^ 2 ≤ (A 0 0).re * (A 1 1).re`. -/
theorem posSemidef_finTwo_complex_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔
      0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ ‖A 0 1‖ ^ 2 ≤ (A 0 0).re * (A 1 1).re := by
  constructor
  · intro h
    refine ⟨(RCLike.nonneg_iff.mp (h.diag_nonneg (i := 0))).1,
      (RCLike.nonneg_iff.mp (h.diag_nonneg (i := 1))).1, ?_⟩
    simpa [RCLike.normSq_eq_def'] using h.normSq_le 0 1
  · rintro ⟨ha, hd, hdet⟩
    have h00_im : (A 0 0).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hA.apply 0 0)
    have h11_im : (A 1 1).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hA.apply 1 1)
    have h10 : A 1 0 = conj (A 0 1) := by
      simpa [RCLike.star_def] using (hA.apply 1 0).symm
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
    · have hre : RCLike.re (star x ⬝ᵥ A *ᵥ x) =
          (A 0 0).re * ‖x 0‖ ^ 2 + 2 * (conj (x 0) * A 0 1 * x 1).re +
            (A 1 1).re * ‖x 1‖ ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10, h00_im, h11_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hre]
      have hcs : -(‖x 0‖ * ‖A 0 1‖ * ‖x 1‖) ≤ (conj (x 0) * A 0 1 * x 1).re := by
        simpa [norm_mul, RCLike.norm_conj] using
          neg_le_of_abs_le (Complex.abs_re_le_norm (conj (x 0) * A 0 1 * x 1))
      by_cases ha0 : (A 0 0).re = 0
      · have hb0 : ‖A 0 1‖ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by simpa [ha0] using hdet) (sq_nonneg _))
        have hre0 : (conj (x 0) * A 0 1 * x 1).re = 0 := by simp [norm_eq_zero.mp hb0]
        rw [ha0, hre0]
        nlinarith [sq_nonneg ‖x 1‖]
      · have ha_pos : 0 < (A 0 0).re := lt_of_le_of_ne ha (Ne.symm ha0)
        have hmul : 0 ≤ (A 0 0).re * ((A 0 0).re * ‖x 0‖ ^ 2 -
            2 * (‖x 0‖ * ‖A 0 1‖ * ‖x 1‖) + (A 1 1).re * ‖x 1‖ ^ 2) := by
          nlinarith [sq_nonneg ((A 0 0).re * ‖x 0‖ - ‖A 0 1‖ * ‖x 1‖),
            mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg ‖x 1‖)]
        linarith [nonneg_of_mul_nonneg_right hmul ha_pos]
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10, h00_im, h11_im]
      ring

end ScalarPosSemidefHelpers

/-! ### 2. Vector-Valued RKHS of a Scalar Kernel -/

section ScalarOpKernel

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- The operator-valued kernel `k ⊗ I_F` on a Hilbert space `F` associated with a scalar kernel
`k : X → X → 𝕜`, sending `(x, y)` to `k x y • id_F`. -/
def scalarOpKernel (k : X → X → 𝕜) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    Matrix X X (F →L[𝕜] F) :=
  Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id 𝕜 F

/-- Unfolding formula for `RKHS.scalarOpKernel`. -/
theorem scalarOpKernel_def (k : X → X → 𝕜) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] :
    scalarOpKernel k F = Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id 𝕜 F := by rfl

/-- Applying `RKHS.scalarOpKernel k F x y` to `v : F` multiplies `v` by `k x y`. -/
@[simp, grind =]
theorem scalarOpKernel_apply (k : X → X → 𝕜) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (x y : X) (v : F) :
    scalarOpKernel k F x y v = k x y • v := by rfl

/-- On the scalar Hilbert space `𝕜`, `scalarOpKernel k 𝕜` agrees with
`TauCeti.positiveDefiniteKernelOperator k`. -/
theorem scalarOpKernel_self_eq_positiveDefiniteKernelOperator (k : X → X → 𝕜) :
    scalarOpKernel k 𝕜 = TauCeti.positiveDefiniteKernelOperator k := by
  ext x y
  simp [TauCeti.positiveDefiniteKernelOperator_apply]

/-- For a scalar kernel `k`, `TauCeti.positiveDefiniteKernelOperator k` is positive semidefinite
if and only if `k` is positive semidefinite. -/
theorem posSemidef_positiveDefiniteKernelOperator_iff' {k : X → X → 𝕜} :
    (TauCeti.positiveDefiniteKernelOperator k).PosSemidef ↔ Matrix.PosSemidef k := by
  refine ⟨fun h ↦ ?_, TauCeti.posSemidef_positiveDefiniteKernelOperator⟩
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef := ⟨h⟩
  exact (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (H := OfKernel (TauCeti.positiveDefiniteKernelOperator k))
    (fun x y ↦ by rw [OfKernel.kernel_ofKernel]; simp)).1

/-- The vector-valued kernel `scalarOpKernel k F` associated with a positive-semidefinite scalar
kernel `k` is positive semidefinite on every complete Hilbert space `F`. In particular,
`RKHS.OfKernel (scalarOpKernel k F)` realizes `H_k ⊗ F`. -/
theorem posSemidef_scalarOpKernel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) :
    (scalarOpKernel k F).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    have hsymm : starRingEnd 𝕜 (k y x) = k x y := by
      simpa [RCLike.star_def] using hk.isHermitian.apply x y
    change ((k y x • ContinuousLinearMap.id 𝕜 F).adjoint) v = k x y • v
    rw [map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := 𝕜)) (k y x) (ContinuousLinearMap.id 𝕜 F),
      ContinuousLinearMap.adjoint_id, hsymm]
    rfl
  · let S : Finset X := vv.support
    let A : Matrix S S 𝕜 := Matrix.of fun x y ↦ k x.val y.val
    let B : Matrix S S 𝕜 := Matrix.gram 𝕜 fun x : S ↦ vv x.val
    have hAB : (A ⊙ B).PosSemidef :=
      (hk.submatrix Subtype.val).hadamard (Matrix.posSemidef_gram 𝕜 fun x : S ↦ vv x.val)
    have hquad : 0 ≤ RCLike.re (star (fun _ : S ↦ (1 : 𝕜)) ⬝ᵥ (A ⊙ B) *ᵥ fun _ : S ↦ (1 : 𝕜)) :=
      hAB.re_dotProduct_nonneg _
    have heq :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪scalarOpKernel k F x' x w, w'⟫_𝕜) =
          star (fun _ : S ↦ (1 : 𝕜)) ⬝ᵥ (A ⊙ B) *ᵥ fun _ : S ↦ (1 : 𝕜) := by
      have hsymm (x x' : X) : conj (k x' x) = k x x' := by
        simpa [RCLike.star_def] using hk.isHermitian.apply x x'
      simp only [scalarOpKernel_apply, inner_smul_left, hsymm, Finsupp.sum, dotProduct,
        Matrix.mulVec, Pi.star_apply, star_one, one_mul, mul_one, Matrix.hadamard_apply,
        Matrix.of_apply, Matrix.gram_apply, A, B, S]
      symm
      rw [Finset.sum_coe_sort (s := S) (f := fun x ↦ ∑ i : S, k x i.val * ⟪vv x, vv i.val⟫_𝕜)]
      exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_coe_sort (s := S) (f := fun y ↦ k x y * ⟪vv x, vv y⟫_𝕜)
    rw [heq]
    exact hquad

end ScalarOpKernel

/-! ### 3. Multiplier Defect Kernel, Contractive Multipliers, and Closed Graph Theorem -/

section Multipliers

variable {𝕜 X E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The operator-valued multiplier defect kernel associated with scalar kernels `k, ℓ : X → X → 𝕜`
and `Φ : X → (E →L[𝕜] F)`: `(z, w) ↦ ℓ z w • id_F - k z w • (Φ z ∘L (Φ w).adjoint)`. -/
def multiplierDefectKernel [CompleteSpace E] [CompleteSpace F] (k ℓ : X → X → 𝕜)
    (Φ : X → (E →L[𝕜] F)) : Matrix X X (F →L[𝕜] F) :=
  Matrix.of fun z w ↦ ℓ z w • ContinuousLinearMap.id 𝕜 F - k z w • (Φ z ∘L (Φ w).adjoint)

/-- Unfolding formula for `RKHS.multiplierDefectKernel`. -/
theorem multiplierDefectKernel_def [CompleteSpace E] [CompleteSpace F] (k ℓ : X → X → 𝕜)
    (Φ : X → (E →L[𝕜] F)) :
    multiplierDefectKernel k ℓ Φ =
      Matrix.of fun z w ↦ ℓ z w • ContinuousLinearMap.id 𝕜 F - k z w • (Φ z ∘L (Φ w).adjoint) :=
  by rfl

/-- Applying `RKHS.multiplierDefectKernel k ℓ Φ z w` to `v : F`. -/
@[simp, grind =]
theorem multiplierDefectKernel_apply [CompleteSpace E] [CompleteSpace F] (k ℓ : X → X → 𝕜)
    (Φ : X → (E →L[𝕜] F)) (z w : X) (v : F) :
    multiplierDefectKernel k ℓ Φ z w v = ℓ z w • v - k z w • Φ z ((Φ w).adjoint v) := by rfl

/-- `Φ : X → (E →L[𝕜] F)` is a contractive multiplier from an RKHS `Hk` to an RKHS `Hℓ` if there
exists a continuous linear contraction `M : Hk →L[𝕜] Hℓ` acting as pointwise multiplication by
`Φ`. -/
def IsContractiveMultiplier (Hk Hℓ : Type*)
    [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [RKHS 𝕜 Hk X E]
    [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [RKHS 𝕜 Hℓ X F]
    (Φ : X → (E →L[𝕜] F)) : Prop :=
  ∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ 1 ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x)

/-- Definitional characterization of `RKHS.IsContractiveMultiplier`. -/
@[grind =]
theorem isContractiveMultiplier_iff {Hk Hℓ : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [RKHS 𝕜 Hk X E]
    [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [RKHS 𝕜 Hℓ X F]
    {Φ : X → (E →L[𝕜] F)} :
    IsContractiveMultiplier Hk Hℓ Φ ↔
      ∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ 1 ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x) :=
  Iff.rfl

/-- A continuous linear multiplier operator `Hk →L[𝕜] Hℓ` implementing pointwise multiplication by
`Φ` is uniquely determined by `Φ`. -/
theorem multCLM_unique {Hk Hℓ : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [RKHS 𝕜 Hk X E]
    [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [RKHS 𝕜 Hℓ X F]
    {Φ : X → (E →L[𝕜] F)} {M₁ M₂ : Hk →L[𝕜] Hℓ}
    (h₁ : ∀ (f : Hk) (x : X), M₁ f x = Φ x (f x))
    (h₂ : ∀ (f : Hk) (x : X), M₂ f x = Φ x (f x)) :
    M₁ = M₂ := by
  ext f x; rw [h₁, h₂]

/-- **Closed Graph Theorem for RKHS multipliers**: if pointwise multiplication by `Φ` maps every
function in a complete RKHS `Hk` into a complete RKHS `Hℓ`, then it defines a continuous linear
operator `M : Hk →L[𝕜] Hℓ`. -/
theorem exists_multCLM_of_forall_mem {Hk Hℓ : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [CompleteSpace Hk] [RKHS 𝕜 Hk X E]
    [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [CompleteSpace Hℓ] [RKHS 𝕜 Hℓ X F]
    {Φ : X → (E →L[𝕜] F)} (hmem : ∀ f : Hk, ∃ g : Hℓ, ∀ x : X, g x = Φ x (f x)) :
    ∃ M : Hk →L[𝕜] Hℓ, ∀ (f : Hk) (x : X), M f x = Φ x (f x) := by
  choose L hL using hmem
  let L_lin : Hk →ₗ[𝕜] Hℓ :=
    { toFun := L
      map_add' := fun f g ↦ RKHS.ext fun x ↦ by simp [hL]
      map_smul' := fun r f ↦ RKHS.ext fun x ↦ by simp [hL] }
  have hclosed : IsClosed (L_lin.graph : Set (Hk × Hℓ)) := by
    have hgraph : (L_lin.graph : Set (Hk × Hℓ)) =
        ⋂ x : X, {p : Hk × Hℓ | eval Hℓ x p.2 = Φ x (eval Hk x p.1)} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, L_lin, LinearMap.coe_mk,
        AddHom.coe_mk, Set.mem_iInter, Set.mem_ofPred_eq, eval_apply]
      exact ⟨fun h x ↦ by rw [h, hL f x], fun h ↦ RKHS.ext fun x ↦ (h x).trans (hL f x).symm⟩
    rw [hgraph]
    exact isClosed_iInter fun x ↦ isClosed_eq ((eval Hℓ x).continuous.comp continuous_snd)
      ((Φ x).continuous.comp ((eval Hk x).continuous.comp continuous_fst))
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hclosed, fun f x ↦ hL f x⟩

section CompleteMultipliers

variable [CompleteSpace E] [CompleteSpace F]
variable {Hk Hℓ : Type*}
  [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [CompleteSpace Hk] [RKHS 𝕜 Hk X E]
  [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [CompleteSpace Hℓ] [RKHS 𝕜 Hℓ X F]

/-- The adjoint of a multiplier operator `M : Hk →L[𝕜] Hℓ` with symbol `Φ` maps kernel functions
via `M.adjoint (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v)`. -/
theorem adjoint_multCLM_kerFun {Φ : X → (E →L[𝕜] F)} {M : Hk →L[𝕜] Hℓ}
    (hM : ∀ (f : Hk) (x : X), M f x = Φ x (f x)) (w : X) (v : F) :
    M.adjoint (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, kerFun_inner, kerFun_inner, hM,
    ContinuousLinearMap.adjoint_inner_left]

private lemma denseRange_lsum_kerFun :
    DenseRange (Finsupp.lsum 𝕜 fun w : X ↦ (kerFun Hℓ w).toLinearMap) := by
  let L : (X →₀ F) →ₗ[𝕜] Hℓ := Finsupp.lsum 𝕜 fun w ↦ (kerFun Hℓ w).toLinearMap
  change Dense (L.range : Set Hℓ)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hsub : Submodule.span 𝕜 {kerFun Hℓ w v | (w : X) (v : F)} ≤ L.range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, v, rfl⟩
    exact ⟨Finsupp.single w v, by simp [L]⟩
  exact top_unique ((kerFun_dense Hℓ).symm ▸ Submodule.topologicalClosure_mono hsub)

/-- Any continuous linear map `T : Hℓ →L[𝕜] Hk` sending `kerFun Hℓ w v` to
`kerFun Hk w ((Φ w).adjoint v)` coincides with `M.adjoint` for every multiplier `M` with symbol
`Φ`. -/
theorem adjoint_multCLM_eq {Φ : X → (E →L[𝕜] F)} {M : Hk →L[𝕜] Hℓ} {T : Hℓ →L[𝕜] Hk}
    (hM : ∀ (f : Hk) (x : X), M f x = Φ x (f x))
    (hT : ∀ (w : X) (v : F), T (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v)) :
    M.adjoint = T := by
  have hdense : Dense (Submodule.span 𝕜 {kerFun Hℓ w v | (w : X) (v : F)} : Set Hℓ) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (kerFun_dense Hℓ)
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨w, v, rfl⟩
  rw [adjoint_multCLM_kerFun hM, hT]

private lemma isHermitian_multiplierDefectKernel_of_kernels {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (c : ℝ) (Φ : X → (E →L[𝕜] F)) :
    (multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ).IsHermitian := by
  refine Matrix.ext fun z w ↦ ?_
  have hℓ_adj : (ℓ w z • ContinuousLinearMap.id 𝕜 F).adjoint =
      ℓ z w • ContinuousLinearMap.id 𝕜 F := by
    have h := (isHermitian_kernel Hℓ).apply z w
    rw [hℓ, scalarOpKernel_def, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint] at h
    exact h
  have hk_adj : (k w z • ContinuousLinearMap.id 𝕜 E).adjoint =
      k z w • ContinuousLinearMap.id 𝕜 E := by
    have h := (isHermitian_kernel Hk).apply z w
    rw [hk, scalarOpKernel_def, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint] at h
    exact h
  have hterm1 : (((c : 𝕜) ^ 2 * ℓ w z) • ContinuousLinearMap.id 𝕜 F).adjoint =
      ((c : 𝕜) ^ 2 * ℓ z w) • ContinuousLinearMap.id 𝕜 F := by
    rw [mul_smul, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := 𝕜)), ← RCLike.ofReal_pow,
      RCLike.conj_ofReal, RCLike.ofReal_pow, hℓ_adj, ← mul_smul]
  have hterm2_eq (a b : X) :
      k a b • (Φ a ∘L (Φ b).adjoint) =
        Φ a ∘L ((k a b • ContinuousLinearMap.id 𝕜 E) ∘L (Φ b).adjoint) := by ext u; simp
  have hterm2 : (k w z • (Φ w ∘L (Φ z).adjoint)).adjoint = k z w • (Φ z ∘L (Φ w).adjoint) := by
    rw [hterm2_eq w z, hterm2_eq z w, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hk_adj,
      ContinuousLinearMap.comp_assoc]
  rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, multiplierDefectKernel_def,
    Matrix.of_apply, Matrix.of_apply, map_sub, hterm1, hterm2]

private lemma re_finsuppSum_multiplierDefectKernel {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (c : ℝ) (Φ : X → (E →L[𝕜] F)) (vv : X →₀ F) :
    RCLike.re (vv.sum fun w v ↦ vv.sum fun z u ↦
        ⟪multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ z w v, u⟫_𝕜) =
      (c * ‖vv.sum fun w v ↦ kerFun Hℓ w v‖) ^ 2 -
        ‖vv.sum fun w v ↦ kerFun Hk w ((Φ w).adjoint v)‖ ^ 2 := by
  have hnormℓ : ‖vv.sum fun w v ↦ kerFun Hℓ w v‖ ^ 2 =
      RCLike.re (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪ℓ z w • v, u⟫_𝕜) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), Finsupp.sum_inner]
    congr 1
    refine Finsupp.sum_congr fun w v ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun z u ↦ ?_
    rw [← kernel_inner, hℓ, scalarOpKernel_apply]
  have hnormk : ‖vv.sum fun w v ↦ kerFun Hk w ((Φ w).adjoint v)‖ ^ 2 =
      RCLike.re (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪k z w • Φ z ((Φ w).adjoint v), u⟫_𝕜) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), Finsupp.sum_inner]
    congr 1
    refine Finsupp.sum_congr fun w v ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun z u ↦ ?_
    rw [← kernel_inner, hk, scalarOpKernel_apply, ContinuousLinearMap.adjoint_inner_right, map_smul]
  have hentry (w z : X) (v u : F) :
      ⟪multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ z w v, u⟫_𝕜 =
        (c : 𝕜) ^ 2 * ⟪ℓ z w • v, u⟫_𝕜 - ⟪k z w • Φ z ((Φ w).adjoint v), u⟫_𝕜 := by
    rw [multiplierDefectKernel_apply, inner_sub_left, mul_smul, inner_smul_left,
      ← RCLike.ofReal_pow, RCLike.conj_ofReal, RCLike.ofReal_pow]
  have hsum :
      (vv.sum fun w v ↦ vv.sum fun z u ↦
        ⟪multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ z w v, u⟫_𝕜) =
      (c : 𝕜) ^ 2 * (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪ℓ z w • v, u⟫_𝕜) -
        (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪k z w • Φ z ((Φ w).adjoint v), u⟫_𝕜) := by
    simp_rw [hentry, Finsupp.sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, map_sub, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, ← hnormℓ, ← hnormk, mul_pow]

/-- **Norm-`c` multiplier characterization**: for `c ≥ 0` and vector-valued RKHSs `Hk`, `Hℓ` with
kernels `scalarOpKernel k E` and `scalarOpKernel ℓ F`, existence of a multiplier `M : Hk →L[𝕜] Hℓ`
with symbol `Φ` and `‖M‖ ≤ c`, positive semidefiniteness of `c² ℓ • I_F - k Φ Φ*`, and existence
of an adjoint operator `T : Hℓ →L[𝕜] Hk` with `‖T‖ ≤ c` acting on kernel functions by
`kerFun Hℓ w v ↦ kerFun Hk w ((Φ w).adjoint v)` are equivalent. -/
theorem exists_multCLM_norm_le_tfae {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (Φ : X → (E →L[𝕜] F)) {c : ℝ} (hc : 0 ≤ c) :
    List.TFAE [
      ∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ c ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x),
      (multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ).PosSemidef,
      ∃ T : Hℓ →L[𝕜] Hk, ‖T‖ ≤ c ∧
        ∀ (w : X) (v : F), T (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v)] := by
  tfae_have 1 → 3 := fun ⟨M, hM_norm, hM_eq⟩ ↦
    ⟨M.adjoint, by rwa [ContinuousLinearMap.adjoint.norm_map], adjoint_multCLM_kerFun hM_eq⟩
  tfae_have 3 → 2 := fun ⟨T, hT_norm, hT_ker⟩ ↦ by
    rw [posSemidef_iff_re_sum_kernel']
    refine ⟨isHermitian_multiplierDefectKernel_of_kernels hk hℓ c Φ, fun vv ↦ ?_⟩
    rw [re_finsuppSum_multiplierDefectKernel hk hℓ c Φ vv, sub_nonneg]
    have hmap : T (vv.sum fun w v ↦ kerFun Hℓ w v) =
        vv.sum fun w v ↦ kerFun Hk w ((Φ w).adjoint v) := by
      simp [map_finsuppSum, hT_ker]
    have hle : ‖vv.sum fun w v ↦ kerFun Hk w ((Φ w).adjoint v)‖ ≤
        c * ‖vv.sum fun w v ↦ kerFun Hℓ w v‖ := by
      rw [← hmap]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  tfae_have 2 → 1 := fun hpsd ↦ by
    let Eℓ : (X →₀ F) →ₗ[𝕜] Hℓ := Finsupp.lsum 𝕜 fun w ↦ (kerFun Hℓ w).toLinearMap
    let Ek : (X →₀ F) →ₗ[𝕜] Hk :=
      Finsupp.lsum 𝕜 fun w ↦ (kerFun Hk w ∘L (Φ w).adjoint).toLinearMap
    have hdense : DenseRange Eℓ := denseRange_lsum_kerFun
    have hbound (vv : X →₀ F) : ‖Ek vv‖ ≤ c * ‖Eℓ vv‖ := by
      have hre := hpsd.re_sum_kernel' vv
      rw [re_finsuppSum_multiplierDefectKernel hk hℓ c Φ vv, sub_nonneg] at hre
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hre
    let T : Hℓ →L[𝕜] Hk := Ek.extendOfNorm Eℓ
    have hT_norm : ‖T‖ ≤ c := LinearMap.opNorm_extendOfNorm_le hdense hc hbound
    have hT_ker (w : X) (v : F) : T (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v) := by
      simpa [T, Ek, Eℓ] using LinearMap.extendOfNorm_eq hdense ⟨c, hbound⟩ (Finsupp.single w v)
    refine ⟨T.adjoint, by rwa [ContinuousLinearMap.adjoint.norm_map], fun f x ↦ ?_⟩
    refine ext_inner_left 𝕜 fun v ↦ ?_
    rw [← kerFun_inner, ContinuousLinearMap.adjoint_inner_right, hT_ker, kerFun_inner,
      ContinuousLinearMap.adjoint_inner_left]
  tfae_finish

/-- **Contractive multiplier characterization**: for vector-valued RKHSs `Hk`, `Hℓ` with kernels
`scalarOpKernel k E` and `scalarOpKernel ℓ F`, the following are equivalent:
1. `Φ` is a contractive multiplier (`∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ 1 ∧ ∀ f x, M f x = Φ x (f x)`),
2. `multiplierDefectKernel k ℓ Φ` is positive semidefinite,
3. there exists a contraction `T : Hℓ →L[𝕜] Hk` sending `kerFun Hℓ w v` to
   `kerFun Hk w ((Φ w).adjoint v)`. -/
theorem isContractiveMultiplier_tfae {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (Φ : X → (E →L[𝕜] F)) :
    List.TFAE [
      IsContractiveMultiplier Hk Hℓ Φ,
      (multiplierDefectKernel k ℓ Φ).PosSemidef,
      ∃ T : Hℓ →L[𝕜] Hk, ‖T‖ ≤ 1 ∧
        ∀ (w : X) (v : F), T (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v)] := by
  have h := exists_multCLM_norm_le_tfae hk hℓ Φ zero_le_one
  have heq : multiplierDefectKernel k (fun z w ↦ ((1 : ℝ) : 𝕜) ^ 2 * ℓ z w) Φ =
      multiplierDefectKernel k ℓ Φ := by ext z w v; simp
  rwa [heq] at h

/-- `Φ` is a contractive multiplier from `Hk` to `Hℓ` if and only if
`multiplierDefectKernel k ℓ Φ` is positive semidefinite. -/
theorem isContractiveMultiplier_iff_posSemidef {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (Φ : X → (E →L[𝕜] F)) :
    IsContractiveMultiplier Hk Hℓ Φ ↔ (multiplierDefectKernel k ℓ Φ).PosSemidef :=
  (isContractiveMultiplier_tfae hk hℓ Φ).out 1 2

/-- `Φ` is a contractive multiplier from `Hk` to `Hℓ` if and only if there is a contraction
`T : Hℓ →L[𝕜] Hk` mapping `kerFun Hℓ w v` to `kerFun Hk w ((Φ w).adjoint v)`. -/
theorem isContractiveMultiplier_iff_exists_adjoint {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (Φ : X → (E →L[𝕜] F)) :
    IsContractiveMultiplier Hk Hℓ Φ ↔
      ∃ T : Hℓ →L[𝕜] Hk, ‖T‖ ≤ 1 ∧
        ∀ (w : X) (v : F), T (kerFun Hℓ w v) = kerFun Hk w ((Φ w).adjoint v) :=
  (isContractiveMultiplier_tfae hk hℓ Φ).out 1 3

end CompleteMultipliers

end Multipliers

section MatrixMultiplierDefect

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- Block-matrix multiplier defect kernel associated with scalar kernels `k, ℓ : X → X → 𝕜` and
an `N × N` matrix-valued map `Φ : X → Matrix (Fin N) (Fin N) 𝕜`. -/
def matrixMultiplierDefect (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) : Matrix (X × Fin N) (X × Fin N) 𝕜 :=
  Matrix.of fun za wb ↦
    ℓ za.1 wb.1 * (1 : Matrix (Fin N) (Fin N) 𝕜) za.2 wb.2 -
      k za.1 wb.1 * (Φ za.1 * (Φ wb.1)ᴴ) za.2 wb.2

/-- Unfolding formula for `RKHS.matrixMultiplierDefect`. -/
theorem matrixMultiplierDefect_def (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) :
    matrixMultiplierDefect k ℓ Φ =
      Matrix.of fun za wb ↦
        ℓ za.1 wb.1 * (1 : Matrix (Fin N) (Fin N) 𝕜) za.2 wb.2 -
          k za.1 wb.1 * (Φ za.1 * (Φ wb.1)ᴴ) za.2 wb.2 := by rfl

/-- Entry formula for `RKHS.matrixMultiplierDefect`. -/
@[simp, grind =]
theorem matrixMultiplierDefect_apply (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) (z w : X) (a b : Fin N) :
    matrixMultiplierDefect k ℓ Φ (z, a) (w, b) =
      ℓ z w * (1 : Matrix (Fin N) (Fin N) 𝕜) a b - k z w * (Φ z * (Φ w)ᴴ) a b := by rfl

private lemma adjoint_toEuclideanLin_clm {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) :
    A.toEuclideanLin.toContinuousLinearMap.adjoint =
      Aᴴ.toEuclideanLin.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u, A.toEuclideanLin v⟫_𝕜 = ⟪Aᴴ.toEuclideanLin u, v⟫_𝕜
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma multiplierDefectKernel_toEuclideanLin_eq (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) (z w : X) :
    multiplierDefectKernel k ℓ (fun x ↦ (Φ x).toEuclideanLin.toContinuousLinearMap) z w =
      (Matrix.of fun a b : Fin N ↦
        matrixMultiplierDefect k ℓ Φ (z, a) (w, b)).toEuclideanLin.toContinuousLinearMap := by
  ext v a
  rw [multiplierDefectKernel_apply, adjoint_toEuclideanLin_clm]
  simp only [LinearMap.coe_toContinuousLinearMap', Pi.sub_apply, Pi.smul_apply,
    Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.of_apply, matrixMultiplierDefect_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  congr 1
  · simp [ite_mul]
  · rw [smul_eq_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma isHermitian_matrixMultiplierDefect_iff (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) :
    (matrixMultiplierDefect k ℓ Φ).IsHermitian ↔
      (multiplierDefectKernel k ℓ
        (fun x ↦ (Φ x).toEuclideanLin.toContinuousLinearMap)).IsHermitian := by
  constructor
  · intro hH
    refine Matrix.ext fun z w ↦ ?_
    rw [Matrix.conjTranspose_apply, multiplierDefectKernel_toEuclideanLin_eq,
      multiplierDefectKernel_toEuclideanLin_eq, ContinuousLinearMap.star_eq_adjoint,
      adjoint_toEuclideanLin_clm]
    congr 2
    ext a b
    simpa [Matrix.conjTranspose_apply] using hH.apply (z, a) (w, b)
  · intro hH
    refine Matrix.ext fun ⟨z, a⟩ ⟨w, b⟩ ↦ ?_
    have hzw := hH.apply z w
    rw [multiplierDefectKernel_toEuclideanLin_eq, multiplierDefectKernel_toEuclideanLin_eq,
      ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanLin_clm] at hzw
    have hlin :
        (Matrix.of fun i j : Fin N ↦ matrixMultiplierDefect k ℓ Φ (w, i) (z, j))ᴴ.toEuclideanLin =
          (Matrix.of fun i j : Fin N ↦ matrixMultiplierDefect k ℓ Φ (z, i) (w, j)).toEuclideanLin :=
      LinearMap.ext fun v ↦ congrArg (fun T : _ →L[𝕜] _ ↦ T v) hzw
    simpa [Matrix.conjTranspose_apply] using congrFun₂ (Matrix.toEuclideanLin.injective hlin) a b

private lemma sum_matrixMultiplierDefect_eq_inner (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) (hH : (matrixMultiplierDefect k ℓ Φ).IsHermitian)
    (S : Finset X) (c : (X × Fin N) →₀ 𝕜) (vv : X →₀ EuclideanSpace 𝕜 (Fin N))
    (hcS : c.support ⊆ S ×ˢ Finset.univ) (hvvS : vv.support ⊆ S)
    (hmatch : ∀ x a, (vv x).ofLp a = c (x, a)) :
    (c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * matrixMultiplierDefect k ℓ Φ p q * cq) =
      vv.sum fun w u ↦ vv.sum fun z u' ↦
        ⟪multiplierDefectKernel k ℓ
          (fun x ↦ (Φ x).toEuclideanLin.toContinuousLinearMap) z w u, u'⟫_𝕜 := by
  have hL :
      (c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * matrixMultiplierDefect k ℓ Φ p q * cq) =
        ∑ w ∈ S, ∑ z ∈ S, ∑ b : Fin N, ∑ a : Fin N,
          star (c (w, b)) * matrixMultiplierDefect k ℓ Φ (w, b) (z, a) * c (z, a) := by
    rw [Finsupp.sum_of_support_subset c hcS _ (fun _ _ ↦ by simp)]
    calc ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin N)),
            c.sum (fun q cq ↦ star (c p) * matrixMultiplierDefect k ℓ Φ p q * cq)
        = ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin N)),
            ∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin N)),
              star (c p) * matrixMultiplierDefect k ℓ Φ p q * c q :=
          Finset.sum_congr rfl fun p _ ↦
            Finsupp.sum_of_support_subset c hcS _ (fun _ _ ↦ by simp)
      _ = ∑ w ∈ S, ∑ z ∈ S, ∑ b : Fin N, ∑ a : Fin N,
            star (c (w, b)) * matrixMultiplierDefect k ℓ Φ (w, b) (z, a) * c (z, a) := by
          simp_rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
  have hR :
      (vv.sum fun w u ↦ vv.sum fun z u' ↦
          ⟪multiplierDefectKernel k ℓ
            (fun x ↦ (Φ x).toEuclideanLin.toContinuousLinearMap) z w u, u'⟫_𝕜) =
        ∑ w ∈ S, ∑ z ∈ S,
          ⟪multiplierDefectKernel k ℓ
            (fun x ↦ (Φ x).toEuclideanLin.toContinuousLinearMap) z w (vv w), vv z⟫_𝕜 := by
    rw [Finsupp.sum_of_support_subset vv hvvS _ (fun _ _ ↦ by simp)]
    exact Finset.sum_congr rfl fun w _ ↦
      Finsupp.sum_of_support_subset vv hvvS _ (fun _ _ ↦ by simp)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [multiplierDefectKernel_toEuclideanLin_eq, PiLp.inner_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.inner_apply', Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hconj : starRingEnd 𝕜 (matrixMultiplierDefect k ℓ Φ (z, a) (w, b)) =
      matrixMultiplierDefect k ℓ Φ (w, b) (z, a) := by
    simpa [RCLike.star_def] using hH.apply (w, b) (z, a)
  rw [Matrix.of_apply, map_mul, hconj, hmatch w b, hmatch z a, RCLike.star_def]
  ring

/-- **Finite-dimensional matrix multiplier specialization**: the block scalar matrix
`matrixMultiplierDefect k ℓ Φ : Matrix (X × Fin N) (X × Fin N) 𝕜` is positive semidefinite if and
only if the operator-valued kernel
`multiplierDefectKernel k ℓ (fun z ↦ (Φ z).toEuclideanLin.toContinuousLinearMap)` on
`EuclideanSpace 𝕜 (Fin N)` is positive semidefinite. -/
theorem posSemidef_matrixMultiplierDefect_iff (k ℓ : X → X → 𝕜) {N : ℕ}
    (Φ : X → Matrix (Fin N) (Fin N) 𝕜) :
    (matrixMultiplierDefect k ℓ Φ).PosSemidef ↔
      (multiplierDefectKernel k ℓ
        (fun z ↦ (Φ z).toEuclideanLin.toContinuousLinearMap)).PosSemidef := by
  classical
  rw [posSemidef_iff_re_sum_kernel']
  constructor
  · intro hD
    have hH := hD.isHermitian
    refine ⟨(isHermitian_matrixMultiplierDefect_iff k ℓ Φ).mp hH, fun vv ↦ ?_⟩
    let c : (X × Fin N) →₀ 𝕜 :=
      Finsupp.onFinset (vv.support ×ˢ Finset.univ) (fun p ↦ (vv p.1).ofLp p.2) fun p hp ↦
        Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr fun hv ↦ hp (by simp [hv]),
          Finset.mem_univ _⟩
    rw [← sum_matrixMultiplierDefect_eq_inner k ℓ Φ hH vv.support c vv
      Finsupp.support_onFinset_subset subset_rfl (fun _ _ ↦ rfl)]
    exact (RCLike.nonneg_iff.mp (hD.2 c)).1
  · rintro ⟨hK_herm, hK_pos⟩
    have hH : (matrixMultiplierDefect k ℓ Φ).IsHermitian :=
      (isHermitian_matrixMultiplierDefect_iff k ℓ Φ).mpr hK_herm
    refine ⟨hH, fun c ↦ ?_⟩
    let S : Finset X := c.support.image Prod.fst
    let vv : X →₀ EuclideanSpace 𝕜 (Fin N) :=
      Finsupp.onFinset S (fun x ↦ WithLp.toLp 2 fun a : Fin N ↦ c (x, a)) fun x hx ↦ by
        have hex : ∃ a : Fin N, c (x, a) ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (by ext a; exact hall a)
        obtain ⟨a, ha⟩ := hex
        exact Finset.mem_image.mpr ⟨(x, a), Finsupp.mem_support_iff.mpr ha, rfl⟩
    have hcS : c.support ⊆ S ×ˢ Finset.univ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
    have hre : 0 ≤ RCLike.re
        (c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * matrixMultiplierDefect k ℓ Φ p q * cq) := by
      rw [sum_matrixMultiplierDefect_eq_inner k ℓ Φ hH S c vv hcS Finsupp.support_onFinset_subset
        (fun _ _ ↦ rfl)]
      exact hK_pos vv
    have hstar :
        starRingEnd 𝕜
            (c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * matrixMultiplierDefect k ℓ Φ p q * cq) =
          c.sum fun p cp ↦ c.sum fun q cq ↦ star cp * matrixMultiplierDefect k ℓ Φ p q * cq := by
      simp only [map_finsuppSum, map_mul, RCLike.star_def, starRingEnd_self_apply]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun q _ ↦ Finsupp.sum_congr fun p _ ↦ ?_
      have hqp : starRingEnd 𝕜 (matrixMultiplierDefect k ℓ Φ p q) =
          matrixMultiplierDefect k ℓ Φ q p := by
        simpa [RCLike.star_def] using hH.apply q p
      rw [hqp]
      ring
    exact RCLike.nonneg_iff.mpr ⟨hre, RCLike.conj_eq_iff_im.mp hstar⟩

end MatrixMultiplierDefect

/-! ### 4. Rescaling Invariance -/

section Rescaling

variable {𝕜 X E F : Type*} [RCLike 𝕜]

/-- The diagonal rescaling `(z, w) ↦ δ z * conj (δ w) * k z w` of a scalar kernel `k : X → X → 𝕜`
by a weight function `δ : X → 𝕜`. -/
def rescaleKernel (δ : X → 𝕜) (k : X → X → 𝕜) (z w : X) : 𝕜 :=
  δ z * starRingEnd 𝕜 (δ w) * k z w

/-- Unfolding formula for `RKHS.rescaleKernel`. -/
theorem rescaleKernel_def (δ : X → 𝕜) (k : X → X → 𝕜) (z w : X) :
    rescaleKernel δ k z w = δ z * starRingEnd 𝕜 (δ w) * k z w := by rfl

/-- Evaluation formula for `RKHS.rescaleKernel`. -/
@[simp, grind =]
theorem rescaleKernel_apply (δ : X → 𝕜) (k : X → X → 𝕜) (z w : X) :
    rescaleKernel δ k z w = δ z * starRingEnd 𝕜 (δ w) * k z w := by rfl

/-- Rescaling a positive-semidefinite scalar kernel by any function `δ : X → 𝕜` preserves positive
semidefiniteness. -/
theorem posSemidef_rescaleKernel (δ : X → 𝕜) {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) :
    Matrix.PosSemidef (rescaleKernel δ k) := by
  have heq : Matrix.vecMulVec δ (star δ) ⊙ k = rescaleKernel δ k := by
    ext z w
    change δ z * star (δ w) * k z w = δ z * starRingEnd 𝕜 (δ w) * k z w
    rw [RCLike.star_def]
  exact heq ▸ (Matrix.posSemidef_vecMulVec_self_star δ).hadamard hk

private lemma posSemidef_opKernel_rescale [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (δ : X → 𝕜) {K : Matrix X X (F →L[𝕜] F)} (hK : K.PosSemidef) :
    (Matrix.of fun z w ↦ (δ z * starRingEnd 𝕜 (δ w)) • K z w).PosSemidef := by
  classical
  rw [posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · refine Matrix.ext fun z w ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := 𝕜)),
      map_mul, starRingEnd_self_apply, mul_comm,
      show (K w z).adjoint = K z w from hK.isHermitian.apply z w]
  · let vv' : X →₀ F :=
      Finsupp.onFinset vv.support (fun x ↦ conj (δ x) • vv x) fun x hx ↦
        Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0])
    have hsub : vv'.support ⊆ vv.support := Finsupp.support_onFinset_subset
    have hsum :
        (vv.sum fun w v ↦ vv.sum fun z u ↦
            ⟪(Matrix.of fun z w ↦ (δ z * starRingEnd 𝕜 (δ w)) • K z w) z w v, u⟫_𝕜) =
          vv'.sum fun w v ↦ vv'.sum fun z u ↦ ⟪K z w v, u⟫_𝕜 := by
      rw [Finsupp.sum_of_support_subset vv' hsub _ (fun _ _ ↦ by simp)]
      change ∑ w ∈ vv.support, ∑ z ∈ vv.support,
          ⟪(δ z * conj (δ w)) • K z w (vv w), vv z⟫_𝕜 =
        ∑ w ∈ vv.support, vv'.sum fun z u ↦ ⟪K z w (vv' w), u⟫_𝕜
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finsupp.sum_of_support_subset vv' hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change ⟪(δ z * conj (δ w)) • K z w (vv w), vv z⟫_𝕜 =
        ⟪K z w (conj (δ w) • vv w), conj (δ z) • vv z⟫_𝕜
      rw [map_smul, inner_smul_left, inner_smul_left, inner_smul_right, map_mul,
        starRingEnd_self_apply]
      ring
    rw [hsum]
    exact hK.re_sum_kernel' vv'

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Rescaling both `k` and `ℓ` by `δ : X → 𝕜` preserves positive semidefiniteness of the multiplier
defect kernel `multiplierDefectKernel k ℓ Φ`. -/
theorem posSemidef_multiplierDefectKernel_rescaleKernel (δ : X → 𝕜) {k ℓ : X → X → 𝕜}
    {Φ : X → (E →L[𝕜] F)} (h : (multiplierDefectKernel k ℓ Φ).PosSemidef) :
    (multiplierDefectKernel (rescaleKernel δ k) (rescaleKernel δ ℓ) Φ).PosSemidef := by
  have heq :
      multiplierDefectKernel (rescaleKernel δ k) (rescaleKernel δ ℓ) Φ =
        Matrix.of fun z w ↦ (δ z * starRingEnd 𝕜 (δ w)) • multiplierDefectKernel k ℓ Φ z w := by
    ext z w v; simp [smul_sub, smul_smul]
  rw [heq]
  exact posSemidef_opKernel_rescale δ h

/-- **Rescaling invariance**: when `δ : X → 𝕜` never vanishes, rescaling both `k` and `ℓ` by `δ`
preserves and reflects positive semidefiniteness of `multiplierDefectKernel k ℓ Φ`. -/
theorem posSemidef_multiplierDefectKernel_rescaleKernel_iff {δ : X → 𝕜} (hδ : ∀ x, δ x ≠ 0)
    (k ℓ : X → X → 𝕜) (Φ : X → (E →L[𝕜] F)) :
    (multiplierDefectKernel (rescaleKernel δ k) (rescaleKernel δ ℓ) Φ).PosSemidef ↔
      (multiplierDefectKernel k ℓ Φ).PosSemidef := by
  refine ⟨fun h ↦ ?_, posSemidef_multiplierDefectKernel_rescaleKernel δ⟩
  have hinv := posSemidef_multiplierDefectKernel_rescaleKernel (fun x ↦ (δ x)⁻¹) h
  have hcancel (m : X → X → 𝕜) : rescaleKernel (fun x ↦ (δ x)⁻¹) (rescaleKernel δ m) = m := by
    ext z w
    simp only [rescaleKernel_apply, map_inv₀]
    have hz : (δ z)⁻¹ * δ z = 1 := inv_mul_cancel₀ (hδ z)
    have hstar_ne : starRingEnd 𝕜 (δ w) ≠ 0 := by
      simpa [RCLike.star_def] using star_ne_zero.mpr (hδ w)
    have hw : (starRingEnd 𝕜 (δ w))⁻¹ * starRingEnd 𝕜 (δ w) = 1 := inv_mul_cancel₀ hstar_ne
    calc (δ z)⁻¹ * (starRingEnd 𝕜 (δ w))⁻¹ * (δ z * starRingEnd 𝕜 (δ w) * m z w)
        = ((δ z)⁻¹ * δ z) * ((starRingEnd 𝕜 (δ w))⁻¹ * starRingEnd 𝕜 (δ w)) * m z w := by ring
      _ = m z w := by rw [hz, hw, one_mul, one_mul]
  rwa [hcancel k, hcancel ℓ] at hinv

/-- Rescaling invariance at every norm level `c : ℝ`: a nowhere-vanishing rescaling `δ` preserves
and reflects `c² ℓ • I_F - k Φ Φ* ⪰ 0`. -/
theorem posSemidef_multiplierDefectKernel_rescaleKernel_smul_iff {δ : X → 𝕜} (hδ : ∀ x, δ x ≠ 0)
    (k ℓ : X → X → 𝕜) (Φ : X → (E →L[𝕜] F)) (c : ℝ) :
    (multiplierDefectKernel (rescaleKernel δ k)
        (fun z w ↦ (c : 𝕜) ^ 2 * rescaleKernel δ ℓ z w) Φ).PosSemidef ↔
      (multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ).PosSemidef := by
  have heq : (fun z w ↦ (c : 𝕜) ^ 2 * rescaleKernel δ ℓ z w) =
      rescaleKernel δ (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) := by
    ext z w; simp only [rescaleKernel_apply]; ring
  rw [heq]
  exact posSemidef_multiplierDefectKernel_rescaleKernel_iff hδ k _ Φ

/-- **Isometric rescaling invariance of multipliers**: if `δ : X → 𝕜` never vanishes, then
rescaling `k` and `ℓ` by `δ` preserves multipliers `Φ` together with every operator norm bound
`‖M‖ ≤ c` (`c ≥ 0`). -/
theorem exists_multCLM_norm_le_rescaleKernel_iff
    {Hk Hℓ Hk' Hℓ' : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace 𝕜 Hk] [CompleteSpace Hk] [RKHS 𝕜 Hk X E]
    [NormedAddCommGroup Hℓ] [InnerProductSpace 𝕜 Hℓ] [CompleteSpace Hℓ] [RKHS 𝕜 Hℓ X F]
    [NormedAddCommGroup Hk'] [InnerProductSpace 𝕜 Hk'] [CompleteSpace Hk'] [RKHS 𝕜 Hk' X E]
    [NormedAddCommGroup Hℓ'] [InnerProductSpace 𝕜 Hℓ'] [CompleteSpace Hℓ'] [RKHS 𝕜 Hℓ' X F]
    {δ : X → 𝕜} (hδ : ∀ x, δ x ≠ 0) {k ℓ : X → X → 𝕜}
    (hk : kernel Hk = scalarOpKernel k E) (hℓ : kernel Hℓ = scalarOpKernel ℓ F)
    (hk' : kernel Hk' = scalarOpKernel (rescaleKernel δ k) E)
    (hℓ' : kernel Hℓ' = scalarOpKernel (rescaleKernel δ ℓ) F)
    (Φ : X → (E →L[𝕜] F)) {c : ℝ} (hc : 0 ≤ c) :
    (∃ M : Hk' →L[𝕜] Hℓ', ‖M‖ ≤ c ∧ ∀ (f : Hk') (x : X), M f x = Φ x (f x)) ↔
      (∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ c ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x)) := by
  have h1 :
      (∃ M : Hk' →L[𝕜] Hℓ', ‖M‖ ≤ c ∧ ∀ (f : Hk') (x : X), M f x = Φ x (f x)) ↔
        (multiplierDefectKernel (rescaleKernel δ k)
          (fun z w ↦ (c : 𝕜) ^ 2 * rescaleKernel δ ℓ z w) Φ).PosSemidef :=
    (exists_multCLM_norm_le_tfae hk' hℓ' Φ hc).out 1 2
  have h2 :
      (∃ M : Hk →L[𝕜] Hℓ, ‖M‖ ≤ c ∧ ∀ (f : Hk) (x : X), M f x = Φ x (f x)) ↔
        (multiplierDefectKernel k (fun z w ↦ (c : 𝕜) ^ 2 * ℓ z w) Φ).PosSemidef :=
    (exists_multCLM_norm_le_tfae hk hℓ Φ hc).out 1 2
  rw [h1, h2]
  exact posSemidef_multiplierDefectKernel_rescaleKernel_smul_iff hδ k ℓ Φ c

end Rescaling

/-! ### 5. Maximum Modulus Principle for Multipliers -/

section MaximumModulus

variable {𝕜 X E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma adjoint_one_eq_toDual_symm (φ : E →L[𝕜] 𝕜) :
    φ.adjoint (1 : 𝕜) = (InnerProductSpace.toDual 𝕜 E).symm φ := by
  refine ext_inner_right 𝕜 fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, InnerProductSpace.toDual_symm_apply,
    RCLike.inner_apply, map_one, mul_one]

private lemma posSemidef_re_diag_pos_of_ne_zero {k : X → X → 𝕜} (hk : Matrix.PosSemidef k)
    {z : X} (hz : k z z ≠ 0) : 0 < RCLike.re (k z z) := by
  have hd := RCLike.nonneg_iff.mp (hk.diag_nonneg (i := z))
  refine lt_of_le_of_ne hd.1 fun h0 ↦ hz ?_
  exact RCLike.ext (by simpa using h0.symm) (by simpa using hd.2)

/-- **Maximum Modulus Principle for contractive multipliers**: if `k` is a positive-semidefinite
scalar kernel with `k z w ≠ 0` everywhere, `Φ : X → (E →L[𝕜] 𝕜)` satisfies
`(multiplierDefectKernel k k Φ).PosSemidef`, and `‖Φ z₀‖ = 1` at some point `z₀ : X`, then `Φ` is
constant (`Φ w = Φ z₀` for all `w : X`). -/
theorem eq_const_of_posSemidef_multiplierDefectKernel_of_norm_eq_one
    {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (hk_ne : ∀ z w, k z w ≠ 0)
    {Φ : X → (E →L[𝕜] 𝕜)} (hΦ : (multiplierDefectKernel k k Φ).PosSemidef)
    {z₀ : X} (hz₀ : ‖Φ z₀‖ = 1) (w : X) :
    Φ w = Φ z₀ := by
  let v : X → E := fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (Φ z)
  have hv_adj (z : X) : (Φ z).adjoint (1 : 𝕜) = v z := adjoint_one_eq_toDual_symm (Φ z)
  have hv_norm (z : X) : ‖v z‖ = ‖Φ z‖ := (InnerProductSpace.toDual 𝕜 E).symm.norm_map (Φ z)
  let S : X → X → 𝕜 := fun z w ↦ k z w * (1 - ⟪v z, v w⟫_𝕜)
  have hDop : multiplierDefectKernel k k Φ = TauCeti.positiveDefiniteKernelOperator S := by
    ext z u
    rw [multiplierDefectKernel_apply, TauCeti.positiveDefiniteKernelOperator_apply, hv_adj,
      ← InnerProductSpace.toDual_symm_apply]
    simp only [S, smul_eq_mul, mul_one]
    ring
  have hS : Matrix.PosSemidef S :=
    posSemidef_positiveDefiniteKernelOperator_iff'.mp (hDop ▸ hΦ)
  have hSz₀ : S z₀ z₀ = 0 := by
    simp only [S, inner_self_eq_norm_sq_to_K, hv_norm z₀, hz₀, one_pow, RCLike.ofReal_one,
      sub_self, mul_zero]
  have hinner_one : ⟪v z₀, v w⟫_𝕜 = 1 := by
    have hmul : k z₀ w * (1 - ⟪v z₀, v w⟫_𝕜) = 0 :=
      hS.eq_zero_of_apply_self_eq_zero_left hSz₀
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hk_ne z₀ w))).symm
  have hvw_norm : ‖v w‖ ^ 2 ≤ 1 := by
    have hkw_pos : 0 < RCLike.re (k w w) := posSemidef_re_diag_pos_of_ne_zero hk (hk_ne w w)
    have hSw_re : 0 ≤ RCLike.re (S w w) := (RCLike.nonneg_iff.mp (hS.diag_nonneg (i := w))).1
    have hSw_eval : RCLike.re (S w w) = RCLike.re (k w w) * (1 - ‖v w‖ ^ 2) := by
      have h1 : S w w = k w w * (((1 - ‖v w‖ ^ 2 : ℝ) : 𝕜)) := by
        simp only [S, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h1, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]
    rw [hSw_eval] at hSw_re
    linarith [nonneg_of_mul_nonneg_right hSw_re hkw_pos]
  have hdiff_sq : ‖v w - v z₀‖ ^ 2 = 0 := by
    have hre_inner : RCLike.re ⟪v w, v z₀⟫_𝕜 = 1 := by
      rw [← inner_conj_symm, hinner_one, map_one, RCLike.one_re]
    exact le_antisymm
      (by rw [norm_sub_sq (𝕜 := 𝕜), hre_inner, hv_norm z₀, hz₀]; linarith) (sq_nonneg _)
  exact (InnerProductSpace.toDual 𝕜 E).symm.injective
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)))

/-- **Dichotomy for scalar kernels dominated by `k`**: if `k` and `B` are positive-semidefinite
scalar kernels with `k z w ≠ 0` everywhere and `(1 - B) ⊙ k` is positive semidefinite, then either
`‖B z w‖ < 1` for all `z, w : X`, or `B z w = 1` for all `z, w : X`. -/
theorem norm_lt_one_or_eq_one_of_posSemidef_one_sub_mul
    {k B : X → X → 𝕜} (hk : Matrix.PosSemidef k) (hk_ne : ∀ z w, k z w ≠ 0)
    (hB : Matrix.PosSemidef B) (h1B : Matrix.PosSemidef fun z w ↦ (1 - B z w) * k z w) :
    (∀ z w, ‖B z w‖ < 1) ∨ (∀ z w, B z w = 1) := by
  let E := hB.KolmogorovSpace
  let φ : X → E := hB.kolmogorovFeature
  let Φ : X → (E →L[𝕜] 𝕜) := fun z ↦ InnerProductSpace.toDual 𝕜 E (φ z)
  have hΦ_adj (z : X) : (Φ z).adjoint (1 : 𝕜) = φ z := by
    rw [adjoint_one_eq_toDual_symm]
    exact (InnerProductSpace.toDual 𝕜 E).symm_apply_apply (φ z)
  have hΦ_norm (z : X) : ‖Φ z‖ = ‖φ z‖ := (InnerProductSpace.toDual 𝕜 E).norm_map (φ z)
  have hdef_eq :
      multiplierDefectKernel k k Φ =
        TauCeti.positiveDefiniteKernelOperator (fun z w ↦ (1 - B z w) * k z w) := by
    ext z w
    rw [multiplierDefectKernel_apply, TauCeti.positiveDefiniteKernelOperator_apply, hΦ_adj]
    change k z w • (1 : 𝕜) - k z w • ⟪φ z, φ w⟫_𝕜 = (1 - B z w) * k z w * 1
    rw [Matrix.PosSemidef.inner_kolmogorovFeature]
    simp only [smul_eq_mul, mul_one]
    ring
  have hΦ_psd : (multiplierDefectKernel k k Φ).PosSemidef :=
    hdef_eq ▸ TauCeti.posSemidef_positiveDefiniteKernelOperator h1B
  have hφ_le (z : X) : ‖φ z‖ ≤ 1 := by
    have hkz_pos : 0 < RCLike.re (k z z) := posSemidef_re_diag_pos_of_ne_zero hk (hk_ne z z)
    have h1B_re : 0 ≤ RCLike.re ((1 - B z z) * k z z) :=
      (RCLike.nonneg_iff.mp (h1B.diag_nonneg (i := z))).1
    have hB_im : RCLike.im (B z z) = 0 := (RCLike.nonneg_iff.mp (hB.diag_nonneg (i := z))).2
    have hkz_im : RCLike.im (k z z) = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := z))).2
    have heval : RCLike.re ((1 - B z z) * k z z) = (1 - ‖φ z‖ ^ 2) * RCLike.re (k z z) := by
      rw [RCLike.mul_re, map_sub, RCLike.one_re, map_sub, RCLike.one_im, hB_im, sub_zero,
        hkz_im, mul_zero, sub_zero, ← Matrix.PosSemidef.norm_kolmogorovFeature_sq hB z]
    rw [heval] at h1B_re
    have hsq : ‖φ z‖ ^ 2 ≤ 1 := by linarith [nonneg_of_mul_nonneg_left h1B_re hkz_pos]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  by_cases hex : ∃ z₀ : X, ‖φ z₀‖ = 1
  · right
    obtain ⟨z₀, hz₀⟩ := hex
    have hconst : ∀ w : X, Φ w = Φ z₀ :=
      eq_const_of_posSemidef_multiplierDefectKernel_of_norm_eq_one hk hk_ne hΦ_psd
        (by rw [hΦ_norm, hz₀])
    intro z w
    have hφz : φ z = φ z₀ := (InnerProductSpace.toDual 𝕜 E).injective (hconst z)
    have hφw : φ w = φ z₀ := (InnerProductSpace.toDual 𝕜 E).injective (hconst w)
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hB]
    change ⟪φ z, φ w⟫_𝕜 = 1
    rw [hφz, hφw, inner_self_eq_norm_sq_to_K, hz₀, RCLike.ofReal_one, one_pow]
  · left
    push Not at hex
    intro z w
    have hlt_z : ‖φ z‖ < 1 := lt_of_le_of_ne (hφ_le z) (hex z)
    have hlt_w : ‖φ w‖ < 1 := lt_of_le_of_ne (hφ_le w) (hex w)
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hB]
    exact (norm_inner_le_norm (φ z) (φ w)).trans_lt
      (by nlinarith [norm_nonneg (φ z), norm_nonneg (φ w)])

end MaximumModulus

/-! ### 6. Zero-Vanishing Subspace Reproducing Kernels and Schur Complements -/

section ZeroSubmoduleDef

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V]

/-- The subspace of functions in an RKHS `H` vanishing on a subset `Y : Set X`. -/
def zeroSubmodule (Y : Set X) : Submodule 𝕜 H where
  carrier := {f : H | ∀ y ∈ Y, f y = 0}
  zero_mem' := by simp
  add_mem' := fun hf hg y hy ↦ by simp [hf y hy, hg y hy]
  smul_mem' := fun c _ hf y hy ↦ by simp [hf y hy]

variable {H} in
/-- Membership characterization for `RKHS.zeroSubmodule`. -/
@[simp, grind =]
theorem mem_zeroSubmodule_iff {Y : Set X} {f : H} :
    f ∈ zeroSubmodule H Y ↔ ∀ y ∈ Y, f y = 0 := Iff.rfl

/-- `zeroSubmodule H Y` coincides with `pullbackKer H (Subtype.val : Y → X)`. -/
theorem zeroSubmodule_eq_pullbackKer (Y : Set X) :
    zeroSubmodule H Y = pullbackKer H (Subtype.val : Y → X) := by
  ext f; simp only [mem_zeroSubmodule_iff, mem_pullbackKer_iff, Subtype.forall]

/-- The zero-vanishing subspace `zeroSubmodule H Y` is closed in `H`. -/
theorem isClosed_zeroSubmodule (Y : Set X) : IsClosed (zeroSubmodule H Y : Set H) := by
  have hset : (zeroSubmodule H Y : Set H) = ⋂ y ∈ Y, {f : H | eval H y f = 0} := by ext f; simp
  rw [hset]
  exact isClosed_biInter fun y _ ↦ isClosed_eq (eval H y).continuous continuous_const

/-- Typeclass instance witnessing that `zeroSubmodule H Y` is closed in `H`. -/
instance instIsClosedZeroSubmodule (Y : Set X) : IsClosed (zeroSubmodule H Y : Set H) :=
  isClosed_zeroSubmodule H Y

/-- When `H` is complete, `zeroSubmodule H Y` is complete (and inherits `RKHS`). -/
theorem completeSpace_zeroSubmodule [CompleteSpace H] (Y : Set X) :
    CompleteSpace (zeroSubmodule H Y) :=
  (isClosed_zeroSubmodule H Y).completeSpace_coe

/-- Typeclass instance witnessing that `zeroSubmodule H Y` is complete when `H` is complete. -/
instance instCompleteSpaceZeroSubmodule [CompleteSpace H] (Y : Set X) :
    CompleteSpace (zeroSubmodule H Y) :=
  completeSpace_zeroSubmodule H Y

end ZeroSubmoduleDef

section ZeroKernelAndSchur

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- The reproducing kernel `k^Y` of `zeroSubmodule hk.KolmogorovSpace Y` for a positive-semidefinite
scalar kernel `k`. -/
def zeroKernel (k : X → X → 𝕜) (hk : Matrix.PosSemidef k) (Y : Set X) (z w : X) : 𝕜 :=
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  RKHS.kernel (zeroSubmodule hk.KolmogorovSpace Y) z w 1

/-- Unfolding formula for `RKHS.zeroKernel`. -/
theorem zeroKernel_def (k : X → X → 𝕜) (hk : Matrix.PosSemidef k) (Y : Set X) (z w : X) :
    zeroKernel k hk Y z w =
      let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
      RKHS.kernel (zeroSubmodule hk.KolmogorovSpace Y) z w 1 := by rfl

private lemma zeroKernel_eq_kernel {k : X → X → 𝕜} (hk : Matrix.PosSemidef k)
    [Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef] (Y : Set X) (z w : X) :
    zeroKernel k hk Y z w = RKHS.kernel (zeroSubmodule hk.KolmogorovSpace Y) z w 1 := by rfl

/-- The zero-vanishing reproducing kernel `zeroKernel k hk Y` is positive semidefinite. -/
theorem posSemidef_zeroKernel {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (Y : Set X) :
    Matrix.PosSemidef (zeroKernel k hk Y) := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  exact (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (H := zeroSubmodule hk.KolmogorovSpace Y) (fun z w ↦ (zeroKernel_eq_kernel hk Y z w).symm)).1

/-- `zeroKernel k hk Y` vanishes whenever its first argument lies in `Y`. -/
theorem zeroKernel_eq_zero_left {k : X → X → 𝕜} (hk : Matrix.PosSemidef k)
    {Y : Set X} {y : X} (hy : y ∈ Y) (w : X) :
    zeroKernel k hk Y y w = 0 := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  rw [zeroKernel_eq_kernel, ← kerFun_apply]
  exact (kerFun (zeroSubmodule hk.KolmogorovSpace Y) w 1).property y hy

/-- `zeroKernel k hk Y` vanishes whenever its second argument lies in `Y`. -/
theorem zeroKernel_eq_zero_right {k : X → X → 𝕜} (hk : Matrix.PosSemidef k)
    {Y : Set X} (z : X) {y : X} (hy : y ∈ Y) :
    zeroKernel k hk Y z y = 0 := by
  have hsymm : starRingEnd 𝕜 (zeroKernel k hk Y y z) = zeroKernel k hk Y z y := by
    simpa [RCLike.star_def] using (posSemidef_zeroKernel hk Y).isHermitian.apply z y
  rw [← hsymm, zeroKernel_eq_zero_left hk hy z, map_zero]

/-- The one-point Schur-complement kernel `k^{z₀}(w, v) = k(w, v) - k(w, z₀) k(z₀, v) / k(z₀, z₀)`
associated with a scalar kernel `k : X → X → 𝕜` and basepoint `z₀ : X`. -/
def schurKernel (k : X → X → 𝕜) (z₀ : X) (w v : X) : 𝕜 :=
  k w v - k w z₀ * k z₀ v / k z₀ z₀

/-- Unfolding formula for `RKHS.schurKernel`. -/
theorem schurKernel_def (k : X → X → 𝕜) (z₀ w v : X) :
    schurKernel k z₀ w v = k w v - k w z₀ * k z₀ v / k z₀ z₀ := by rfl

/-- Evaluation formula for `RKHS.schurKernel`. -/
@[simp, grind =]
theorem schurKernel_apply (k : X → X → 𝕜) (z₀ w v : X) :
    schurKernel k z₀ w v = k w v - k w z₀ * k z₀ v / k z₀ z₀ := by rfl

/-- **One-point compression lemma**: for any complete scalar RKHS `H` with kernel
`TauCeti.positiveDefiniteKernelOperator k` and any point `z₀ : X` with `k z₀ z₀ ≠ 0`, the
reproducing kernel of `zeroSubmodule H {z₀}` equals `schurKernel k z₀`. -/
theorem kernel_zeroSubmodule_singleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H X 𝕜] {k : X → X → 𝕜}
    (hH : kernel H = TauCeti.positiveDefiniteKernelOperator k) {z₀ : X} (hz₀ : k z₀ z₀ ≠ 0)
    (w v : X) :
    kernel (zeroSubmodule H {z₀}) w v 1 = schurKernel k z₀ w v := by
  have hk_entry (a b : X) : kernel H a b 1 = k a b := by
    rw [hH, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]
  let p : H := kerFun H v 1 - (k z₀ v / k z₀ z₀) • kerFun H z₀ 1
  have hp_mem : p ∈ zeroSubmodule H {z₀} := by
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp only [p, coe_sub, coe_smul, Pi.sub_apply, Pi.smul_apply, kerFun_apply, hk_entry,
      smul_eq_mul, div_mul_cancel₀ _ hz₀, sub_self]
  have hker_eq : kerFun (zeroSubmodule H {z₀}) v 1 = ⟨p, hp_mem⟩ := by
    refine ext_inner_right 𝕜 fun f ↦ ?_
    have hf0 : (f : H) z₀ = 0 := f.property z₀ (Set.mem_singleton z₀)
    change ⟪kerFun (zeroSubmodule H {z₀}) v 1, f⟫_𝕜 = ⟪p, (f : H)⟫_𝕜
    rw [kerFun_inner, inner_sub_left, inner_smul_left, kerFun_inner, kerFun_inner, hf0,
      inner_zero_right, mul_zero, sub_zero]
    rfl
  rw [← kerFun_apply, hker_eq]
  change p w = schurKernel k z₀ w v
  simp only [p, coe_sub, coe_smul, Pi.sub_apply, Pi.smul_apply, kerFun_apply, hk_entry,
    schurKernel_apply, smul_eq_mul]
  ring

/-- For a positive-semidefinite scalar kernel `k` with `k z₀ z₀ ≠ 0`, `zeroKernel k hk {z₀}` equals
the one-point Schur complement `schurKernel k z₀`. -/
theorem zeroKernel_singleton {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) {z₀ : X}
    (hz₀ : k z₀ z₀ ≠ 0) :
    zeroKernel k hk {z₀} = schurKernel k z₀ := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  ext w v
  rw [zeroKernel_eq_kernel]
  exact kernel_zeroSubmodule_singleton (H := hk.KolmogorovSpace) OfKernel.kernel_ofKernel hz₀ w v

/-- The one-point Schur complement `schurKernel k z₀` of a positive-semidefinite scalar kernel `k`
at any point `z₀` with `k z₀ z₀ ≠ 0` is positive semidefinite. -/
theorem posSemidef_schurKernel {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) {z₀ : X}
    (hz₀ : k z₀ z₀ ≠ 0) :
    Matrix.PosSemidef (schurKernel k z₀) :=
  zeroKernel_singleton hk hz₀ ▸ posSemidef_zeroKernel hk {z₀}

/-- Inserting a point `z` at which `zeroKernel k hk Y z z ≠ 0` into `Y` applies the one-point
Schur complement to `zeroKernel k hk Y`. -/
theorem zeroKernel_insert_of_ne_zero {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (Y : Set X)
    {z : X} (hz : zeroKernel k hk Y z z ≠ 0) :
    zeroKernel k hk (insert z Y) = schurKernel (zeroKernel k hk Y) z := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  let H := hk.KolmogorovSpace
  let HY := zeroSubmodule H Y
  have hHY_ker : kernel HY = TauCeti.positiveDefiniteKernelOperator (zeroKernel k hk Y) := by
    ext a b
    rw [TauCeti.positiveDefiniteKernelOperator_apply, mul_one, zeroKernel_eq_kernel]
  let e : zeroSubmodule HY {z} ≃ₗᵢ[𝕜] zeroSubmodule H (insert z Y) :=
    { toFun := fun f ↦ ⟨f.val.val, fun y hy ↦ by
        rcases Set.mem_insert_iff.mp hy with rfl | hyY
        · exact f.property _ (Set.mem_singleton _)
        · exact f.val.property y hyY⟩
      invFun := fun g ↦ ⟨⟨g.val, fun y hyY ↦ g.property y
          (Set.mem_insert_of_mem z hyY)⟩, fun y hy ↦ by
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact g.property _ (Set.mem_insert _ Y)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hker_eq : kernel (zeroSubmodule HY {z}) = kernel (zeroSubmodule H (insert z Y)) :=
    (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (H₁ := zeroSubmodule HY {z})
      (H₂ := zeroSubmodule H (insert z Y))).mp ⟨e, fun _ _ ↦ rfl⟩
  ext w v
  rw [zeroKernel_eq_kernel, ← hker_eq]
  exact kernel_zeroSubmodule_singleton hHY_ker hz w v

/-- Inserting a point `z` at which `zeroKernel k hk Y z z = 0` leaves `zeroKernel k hk Y`
unchanged, because every function vanishing on `Y` already vanishes at `z`. -/
theorem zeroKernel_insert_of_eq_zero {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (Y : Set X)
    {z : X} (hz : zeroKernel k hk Y z z = 0) :
    zeroKernel k hk (insert z Y) = zeroKernel k hk Y := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  let H := hk.KolmogorovSpace
  let HY := zeroSubmodule H Y
  have hker_zero : kerFun HY z 1 = 0 := by
    have hsq : ‖kerFun HY z 1‖ ^ 2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← kernel_inner HY z z 1 1, ← zeroKernel_eq_kernel hk Y,
        hz, inner_zero_left, map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hsub : zeroSubmodule H (insert z Y) = HY := by
    ext f
    simp only [mem_zeroSubmodule_iff, Set.mem_insert_iff, HY]
    refine ⟨fun hf y hy ↦ hf y (Or.inr hy), fun hf y hy ↦ ?_⟩
    rcases hy with hyz | hyY
    · rw [hyz]
      have hinner : ⟪kerFun HY z 1, (⟨f, hf⟩ : HY)⟫_𝕜 = 0 := by
        rw [hker_zero, inner_zero_left]
      rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one] at hinner
      exact hinner
    · exact hf y hyY
  have hker_eq : kernel (zeroSubmodule H (insert z Y)) = kernel HY :=
    (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (H₁ := zeroSubmodule H (insert z Y))
      (H₂ := HY)).mp ⟨LinearIsometryEquiv.ofEq _ _ hsub, fun _ _ ↦ rfl⟩
  ext w v
  rw [zeroKernel_eq_kernel, zeroKernel_eq_kernel, hker_eq]

/-- Point-insertion formula for `zeroKernel`: inserting `z` into `Y` either leaves
`zeroKernel k hk Y` unchanged (when `zeroKernel k hk Y z z = 0`) or takes its one-point Schur
complement at `z`. -/
theorem zeroKernel_insert {k : X → X → 𝕜} (hk : Matrix.PosSemidef k) (Y : Set X) (z : X) :
    zeroKernel k hk (insert z Y) =
      if zeroKernel k hk Y z z = 0 then zeroKernel k hk Y
      else schurKernel (zeroKernel k hk Y) z := by
  by_cases hz : zeroKernel k hk Y z z = 0
  · simp [hz, zeroKernel_insert_of_eq_zero hk Y hz]
  · simp [hz, zeroKernel_insert_of_ne_zero hk Y hz]

end ZeroKernelAndSchur

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma posSemidef_finTwo_twoOne :
    Matrix.PosSemidef fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1 := by
  have heq : (fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [heq]
  exact Matrix.PosSemidef.one.add TauCeti.posSemidef_const_one

/-- Combined positive and negative witnesses on `Fin 2` over `ℂ` for `k₂ = [[2, 1], [1, 2]]`:
1. `Φ_pos = ![1/2, -1/2] • id` is a non-constant contractive multiplier of `H_{k₂}`,
2. `Φ_neg = ![1, 0] • id` satisfies `‖Φ_neg i‖ ≤ 1` with `‖Φ_neg 0‖ = 1` yet fails to be a
   contractive multiplier (sharpness of the defect criterion and Maximum Modulus Principle),
3. `zeroKernel k₂ hk₂ {0} = schurKernel k₂ 0` and takes the value `3 / 2` at `(1, 1)`. -/
theorem multipliers_finTwo_witnesses :
    let k₂ : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = j then 2 else 1
    let Φ_pos : Fin 2 → (ℂ →L[ℂ] ℂ) :=
      fun i ↦ (![(1 / 2 : ℂ), -(1 / 2 : ℂ)] i) • ContinuousLinearMap.id ℂ ℂ
    let Φ_neg : Fin 2 → (ℂ →L[ℂ] ℂ) :=
      fun i ↦ (![(1 : ℂ), 0] i) • ContinuousLinearMap.id ℂ ℂ
    ∃ hk₂ : Matrix.PosSemidef k₂,
      let : Fact (scalarOpKernel k₂ ℂ).PosSemidef := ⟨posSemidef_scalarOpKernel hk₂⟩
      (multiplierDefectKernel k₂ k₂ Φ_pos).PosSemidef ∧
        IsContractiveMultiplier (OfKernel (scalarOpKernel k₂ ℂ))
          (OfKernel (scalarOpKernel k₂ ℂ)) Φ_pos ∧
        ¬ (multiplierDefectKernel k₂ k₂ Φ_neg).PosSemidef ∧
        ¬ IsContractiveMultiplier (OfKernel (scalarOpKernel k₂ ℂ))
            (OfKernel (scalarOpKernel k₂ ℂ)) Φ_neg ∧
        zeroKernel k₂ hk₂ {0} = schurKernel k₂ 0 ∧
        zeroKernel k₂ hk₂ {0} 1 1 = 3 / 2 := by
  intro k₂ Φ_pos Φ_neg
  have hk₂ : Matrix.PosSemidef k₂ := posSemidef_finTwo_twoOne
  let : Fact (scalarOpKernel k₂ ℂ).PosSemidef := ⟨posSemidef_scalarOpKernel hk₂⟩
  have hk₂_ne : ∀ z w : Fin 2, k₂ z w ≠ 0 := by
    intro z w; fin_cases z <;> fin_cases w <;> simp [k₂]
  have hpos_def : (multiplierDefectKernel k₂ k₂ Φ_pos).PosSemidef := by
    let D : Fin 2 → Fin 2 → ℂ := fun i j ↦
      k₂ i j * (1 - ![(1 / 2 : ℂ), -(1 / 2 : ℂ)] i * conj (![(1 / 2 : ℂ), -(1 / 2 : ℂ)] j))
    have hD_op : multiplierDefectKernel k₂ k₂ Φ_pos = TauCeti.positiveDefiniteKernelOperator D := by
      ext i j
      rw [multiplierDefectKernel_apply, TauCeti.positiveDefiniteKernelOperator_apply]
      have hadj : (Φ_pos j).adjoint (1 : ℂ) = conj (![(1 / 2 : ℂ), -(1 / 2 : ℂ)] j) := by
        simp [Φ_pos, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)),
          ContinuousLinearMap.adjoint_id]
      rw [hadj]
      simp only [Φ_pos, D, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      ring
    have hD_herm : (Matrix.of D).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, k₂, map_ofNat]
    have hD_psd : Matrix.PosSemidef D := by
      rw [show D = Matrix.of D from rfl, posSemidef_finTwo_complex_iff hD_herm]
      refine ⟨by simp [D, k₂]; norm_num, by simp [D, k₂]; norm_num, ?_⟩
      have h01 : D 0 1 = ((5 / 4 : ℝ) : ℂ) := by simp [D, k₂, map_ofNat]; norm_num
      have h00 : (D 0 0).re = 3 / 2 := by simp [D, k₂]; norm_num
      have h11 : (D 1 1).re = 3 / 2 := by simp [D, k₂]; norm_num
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, h01, h00, h11, Complex.norm_real]
      norm_num
    exact hD_op ▸ TauCeti.posSemidef_positiveDefiniteKernelOperator hD_psd
  have hpos_mult :
      IsContractiveMultiplier (OfKernel (scalarOpKernel k₂ ℂ))
        (OfKernel (scalarOpKernel k₂ ℂ)) Φ_pos :=
    (isContractiveMultiplier_iff_posSemidef OfKernel.kernel_ofKernel
      OfKernel.kernel_ofKernel Φ_pos).mpr hpos_def
  have hneg_def : ¬ (multiplierDefectKernel k₂ k₂ Φ_neg).PosSemidef := by
    intro hpsd
    have hconst := eq_const_of_posSemidef_multiplierDefectKernel_of_norm_eq_one hk₂ hk₂_ne
      hpsd (z₀ := 0) (by simp [Φ_neg]) 1
    have hval := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hconst
    simp [Φ_neg] at hval
  have hneg_mult :
      ¬ IsContractiveMultiplier (OfKernel (scalarOpKernel k₂ ℂ))
          (OfKernel (scalarOpKernel k₂ ℂ)) Φ_neg := fun h ↦
    hneg_def ((isContractiveMultiplier_iff_posSemidef OfKernel.kernel_ofKernel
      OfKernel.kernel_ofKernel Φ_neg).mp h)
  have hzero_eq : zeroKernel k₂ hk₂ {0} = schurKernel k₂ 0 := zeroKernel_singleton hk₂ (hk₂_ne 0 0)
  have hzero_val : zeroKernel k₂ hk₂ {0} 1 1 = 3 / 2 := by
    rw [hzero_eq, schurKernel_apply]; simp [k₂]; norm_num
  exact ⟨hk₂, hpos_def, hpos_mult, hneg_def, hneg_mult, hzero_eq, hzero_val⟩

/-- Combined positive and negative witnesses on `Metric.ball (0 : ℂ) 1` with the holomorphic Szegő
kernel `k(z, w) = (1 - z * conj w)⁻¹`:
1. the coordinate shift `z ↦ z • id_ℂ` is a non-constant contractive multiplier of `H_k` (and
   remains contractive after rescaling by `δ(z) = 1 - z / 2`),
2. `zeroKernel k hk {0} = schurKernel k 0 = rescaleKernel Subtype.val k` (recovering `z H²(𝔻)`),
3. `z ↦ (if z = 0 then 1 else 0) • id_ℂ` has pointwise norm `≤ 1` and norm `1` at `0`, yet fails
   to be a contractive multiplier of `H_k`. -/
theorem multipliers_unitDisk_witnesses :
    let 𝔻 := Metric.ball (0 : ℂ) 1
    let k : 𝔻 → 𝔻 → ℂ := fun z w ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹
    let Φ_shift : 𝔻 → (ℂ →L[ℂ] ℂ) := fun z ↦ (z : ℂ) • ContinuousLinearMap.id ℂ ℂ
    let Φ_bad : 𝔻 → (ℂ →L[ℂ] ℂ) :=
      fun z ↦ (if (z : ℂ) = 0 then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ ℂ
    let δ : 𝔻 → ℂ := fun z ↦ 1 - (z : ℂ) / 2
    let z₀ : 𝔻 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ hk : Matrix.PosSemidef k,
      let : Fact (scalarOpKernel k ℂ).PosSemidef := ⟨posSemidef_scalarOpKernel hk⟩
      (multiplierDefectKernel k k Φ_shift).PosSemidef ∧
        IsContractiveMultiplier (OfKernel (scalarOpKernel k ℂ))
          (OfKernel (scalarOpKernel k ℂ)) Φ_shift ∧
        (multiplierDefectKernel (rescaleKernel δ k) (rescaleKernel δ k) Φ_shift).PosSemidef ∧
        zeroKernel k hk {z₀} = schurKernel k z₀ ∧
        schurKernel k z₀ = rescaleKernel (fun z : 𝔻 ↦ (z : ℂ)) k ∧
        ¬ (multiplierDefectKernel k k Φ_bad).PosSemidef ∧
        ¬ IsContractiveMultiplier (OfKernel (scalarOpKernel k ℂ))
            (OfKernel (scalarOpKernel k ℂ)) Φ_bad := by
  intro 𝔻 k Φ_shift Φ_bad δ z₀
  have hk_conj : k = fun z w : 𝔻 ↦ conj (TauCeti.druryArvesonKernel ℂ z w) := by
    ext z w
    simp only [k, TauCeti.druryArvesonKernel_def, map_inv₀, map_sub, map_one, RCLike.inner_apply',
      map_mul, starRingEnd_self_apply]
  have hk : Matrix.PosSemidef k :=
    hk_conj ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := ℂ)).conj
  have hdenom_ne (z w : 𝔻) : 1 - (z : ℂ) * conj (w : ℂ) ≠ 0 := by
    have h1 := TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ z w
    have heq : 1 - (z : ℂ) * conj (w : ℂ) = conj (1 - ⟪(z : ℂ), (w : ℂ)⟫_ℂ) := by
      simp only [map_sub, map_one, RCLike.inner_apply', map_mul, starRingEnd_self_apply]
    rw [heq]
    simpa [RCLike.star_def] using star_ne_zero.mpr h1
  have hk_ne (z w : 𝔻) : k z w ≠ 0 := inv_ne_zero (hdenom_ne z w)
  let : Fact (scalarOpKernel k ℂ).PosSemidef := ⟨posSemidef_scalarOpKernel hk⟩
  have hshift_eq :
      multiplierDefectKernel k k Φ_shift = scalarOpKernel (fun _ _ : 𝔻 ↦ (1 : ℂ)) ℂ := by
    ext z w
    rw [multiplierDefectKernel_apply, scalarOpKernel_apply]
    have hadj : (Φ_shift w).adjoint (1 : ℂ) = conj (w : ℂ) := by
      simp [Φ_shift, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)),
        ContinuousLinearMap.adjoint_id]
    rw [hadj]
    simp only [Φ_shift, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    have hmul : k z w * (1 - (z : ℂ) * conj (w : ℂ)) = 1 := inv_mul_cancel₀ (hdenom_ne z w)
    calc k z w - k z w * ((z : ℂ) * conj (w : ℂ))
        = k z w * (1 - (z : ℂ) * conj (w : ℂ)) := by ring
      _ = 1 := hmul
  have hshift_def : (multiplierDefectKernel k k Φ_shift).PosSemidef :=
    hshift_eq ▸ posSemidef_scalarOpKernel TauCeti.posSemidef_const_one
  have hshift_mult :
      IsContractiveMultiplier (OfKernel (scalarOpKernel k ℂ))
        (OfKernel (scalarOpKernel k ℂ)) Φ_shift :=
    (isContractiveMultiplier_iff_posSemidef OfKernel.kernel_ofKernel
      OfKernel.kernel_ofKernel Φ_shift).mpr hshift_def
  have hδ_ne (z : 𝔻) : δ z ≠ 0 := by
    intro h0
    have hz_eq : (z : ℂ) = 2 := by
      have : (z : ℂ) / 2 = 1 := (sub_eq_zero.mp h0).symm
      linear_combination 2 * this
    have hlt : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.property
    rw [hz_eq] at hlt
    norm_num at hlt
  have hshift_resc :
      (multiplierDefectKernel (rescaleKernel δ k) (rescaleKernel δ k) Φ_shift).PosSemidef :=
    (posSemidef_multiplierDefectKernel_rescaleKernel_iff hδ_ne k k Φ_shift).mpr hshift_def
  have hzero_eq : zeroKernel k hk {z₀} = schurKernel k z₀ :=
    zeroKernel_singleton hk (hk_ne z₀ z₀)
  have hschur_eq : schurKernel k z₀ = rescaleKernel (fun z : 𝔻 ↦ (z : ℂ)) k := by
    ext z w
    simp only [schurKernel_apply, rescaleKernel_apply, k, z₀, mul_zero, zero_mul, sub_zero,
      inv_one, mul_one, div_one, map_zero]
    have hne := hdenom_ne z w
    field_simp [hne]
    ring
  have hbad_def : ¬ (multiplierDefectKernel k k Φ_bad).PosSemidef := by
    intro hpsd
    let z₁ : 𝔻 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
    have hconst := eq_const_of_posSemidef_multiplierDefectKernel_of_norm_eq_one hk hk_ne
      hpsd (z₀ := z₀) (by simp [Φ_bad, z₀]) z₁
    have hval := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hconst
    simp [Φ_bad, z₀, z₁] at hval
  have hbad_mult :
      ¬ IsContractiveMultiplier (OfKernel (scalarOpKernel k ℂ))
          (OfKernel (scalarOpKernel k ℂ)) Φ_bad := fun h ↦
    hbad_def ((isContractiveMultiplier_iff_posSemidef OfKernel.kernel_ofKernel
      OfKernel.kernel_ofKernel Φ_bad).mp h)
  exact ⟨hk, hshift_def, hshift_mult, hshift_resc, hzero_eq, hschur_eq, hbad_def, hbad_mult⟩

end Witnesses

end RKHS
