module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Hyperinterpolation

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Theory of Weak Marcinkiewicz–Zygmund Constants

Develops the spectral and operator-theoretic foundations of weak $L^2(\mu)$ Marcinkiewicz–Zygmund
(MZ) inequalities for finite cubature rules $(w, x)$ relative to finite $L^2(\mu)$-orthonormal
families $\Phi = \{\phi_j\}_{j \in \iota}$:

1. **$L^2(\mu)$-orthonormality and weak MZ predicates (`Quadrature`)**:
   `Quadrature.IsL2Orthonormal`, `Quadrature.HasWeakMZBounds`, `Quadrature.HasWeakMZRelError`,
   `Quadrature.mzErrorMatrix`, `Quadrature.mzLowerConst`, `Quadrature.mzUpperConst`, and
   `Quadrature.mzRelConst`.
2. **Spectral & operator-norm characterization**: exact quadratic-form expansions for linear
   combinations in $\mathrm{span}_{\mathbb{R}}(\Phi)$, optimal weak MZ equivalence
   $A \le A^*(\Phi)$ and $B^*(\Phi) \le B$, unit-$L^2(\mu)$ eigenvector attainment, equality
   $\eta^*(\Phi) = \|I - G_\Phi\|_2$, positive definiteness and $\ell^2$ condition-number
   identity $\mathrm{cond}_2(G_\Phi) = B^*(\Phi) / A^*(\Phi)$, and nested-subspace monotonicity
   along index embeddings $\sigma : \iota' \hookrightarrow \iota$.
3. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` `Fin 2` witnesses with positive
   definiteness (`A^* = 1/2, B^* = 3/2, η^* = 1/2`) and rank-one degeneration (`A^* = 0, η^* = 1`).

## Main declarations

* `Quadrature.IsL2Orthonormal`, `Quadrature.HasWeakMZBounds`, `Quadrature.HasWeakMZRelError`,
  `Quadrature.mzErrorMatrix`, `Quadrature.mzLowerConst`, `Quadrature.mzUpperConst`,
  `Quadrature.mzRelConst`.
* `Quadrature.integral_sq_sum_smul`, `Quadrature.quadInner_sum_smul_self`,
  `Quadrature.integral_sq_sub_quadInner_sum_smul`,
  `Quadrature.hasWeakMZBounds_span_iff`, `Quadrature.hasWeakMZRelError_span_iff`,
  `Quadrature.mzRelConst_eq_l2_opNorm_mzErrorMatrix`,
  `Quadrature.exists_unit_quadInner_eq_mzLowerConst`,
  `Quadrature.exists_unit_quadInner_eq_mzUpperConst`,
  `Quadrature.exists_unit_abs_integral_sub_quadInner_eq_mzRelConst`,
  `Quadrature.posDef_massMatrix_iff_mzLowerConst_pos`,
  `Quadrature.l2CondNumber_massMatrix_eq_div`.
* `Quadrature.mzLowerConst_le_comp_embedding`, `Quadrature.mzUpperConst_comp_embedding_le`,
  `Quadrature.mzRelConst_comp_embedding_le`.
* `Quadrature.weakMZ_finTwo_asymmetric_witness`,
  `Quadrature.weakMZ_finTwo_degenerate_counterexample`.

## References

* Congpei An, Alvise Sommariva, Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
  constants in polynomial approximation by orthogonal bases*, arXiv:2601.04708 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace Quadrature

/-! ### 1. `L²(μ)`-Orthonormal Families and Weak Marcinkiewicz–Zygmund Predicates -/

section OrthonormalL2

variable {α ι : Type*} [MeasurableSpace α]

/-- A family `Φ : ι → α → ℝ` is $L^2(\mu)$-orthonormal if every pairwise product `Φ i * Φ j` is
`μ`-integrable, every `Φ i` has unit $L^2(\mu)$ norm, and distinct elements are orthogonal. -/
@[expose] def IsL2Orthonormal (μ : Measure α) (Φ : ι → α → ℝ) : Prop :=
  (∀ i j : ι, Integrable (fun a ↦ Φ i a * Φ j a) μ) ∧
    (∀ i : ι, ∫ a, Φ i a * Φ i a ∂μ = 1) ∧
    Pairwise fun i j ↦ ∫ a, Φ i a * Φ j a ∂μ = 0

theorem isL2Orthonormal_def (μ : Measure α) (Φ : ι → α → ℝ) :
    IsL2Orthonormal μ Φ =
      ((∀ i j : ι, Integrable (fun a ↦ Φ i a * Φ j a) μ) ∧
        (∀ i : ι, ∫ a, Φ i a * Φ i a ∂μ = 1) ∧
        Pairwise fun i j ↦ ∫ a, Φ i a * Φ j a ∂μ = 0) := rfl

theorem isL2Orthonormal_iff {μ : Measure α} {Φ : ι → α → ℝ} :
    IsL2Orthonormal μ Φ ↔
      (∀ i j : ι, Integrable (fun a ↦ Φ i a * Φ j a) μ) ∧
        (∀ i : ι, ∫ a, Φ i a * Φ i a ∂μ = 1) ∧
        Pairwise fun i j ↦ ∫ a, Φ i a * Φ j a ∂μ = 0 := Iff.rfl

/-- Kronecker-delta characterization of `Quadrature.IsL2Orthonormal`. -/
theorem isL2Orthonormal_iff_ite [DecidableEq ι] {μ : Measure α} {Φ : ι → α → ℝ} :
    IsL2Orthonormal μ Φ ↔
      (∀ i j : ι, Integrable (fun a ↦ Φ i a * Φ j a) μ) ∧
        ∀ i j : ι, ∫ a, Φ i a * Φ j a ∂μ = if i = j then 1 else 0 := by
  rw [isL2Orthonormal_iff]
  refine ⟨fun ⟨hint, hself, horth⟩ ↦ ⟨hint, fun i j ↦ ?_⟩,
    fun ⟨hint, hite⟩ ↦ ⟨hint, fun i ↦ by simpa using hite i i,
      fun i j hij ↦ by simpa [hij] using hite i j⟩⟩
  split_ifs with hij
  · rw [hij, hself j]
  · exact horth hij

/-- Constructor for `Quadrature.IsL2Orthonormal` from Kronecker-delta integral relations. -/
theorem IsL2Orthonormal.of_ite [DecidableEq ι] {μ : Measure α} {Φ : ι → α → ℝ}
    (hint : ∀ i j : ι, Integrable (fun a ↦ Φ i a * Φ j a) μ)
    (horth : ∀ i j : ι, ∫ a, Φ i a * Φ j a ∂μ = if i = j then 1 else 0) :
    IsL2Orthonormal μ Φ :=
  isL2Orthonormal_iff_ite.mpr ⟨hint, horth⟩

/-- Under `IsL2Orthonormal μ Φ`, every pairwise product `Φ i * Φ j` is `μ`-integrable. -/
theorem IsL2Orthonormal.integrable_mul {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (i j : ι) : Integrable (fun a ↦ Φ i a * Φ j a) μ :=
  hΦ.1 i j

/-- Under `IsL2Orthonormal μ Φ`, every `(Φ i) ^ 2` is `μ`-integrable. -/
theorem IsL2Orthonormal.integrable_sq {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (i : ι) : Integrable (fun a ↦ Φ i a ^ 2) μ := by
  simpa [sq] using hΦ.integrable_mul i i

/-- Under `IsL2Orthonormal μ Φ`, `∫ a, Φ i a * Φ i a ∂μ = 1`. -/
theorem IsL2Orthonormal.integral_self {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (i : ι) : ∫ a, Φ i a * Φ i a ∂μ = 1 :=
  hΦ.2.1 i

/-- Under `IsL2Orthonormal μ Φ`, `∫ a, Φ i a ^ 2 ∂μ = 1`. -/
theorem IsL2Orthonormal.integral_sq_self {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (i : ι) : ∫ a, Φ i a ^ 2 ∂μ = 1 := by
  simpa [sq] using hΦ.integral_self i

/-- Under `IsL2Orthonormal μ Φ`, distinct basis elements satisfy `∫ a, Φ i a * Φ j a ∂μ = 0`. -/
theorem IsL2Orthonormal.integral_ne {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) {i j : ι} (hij : i ≠ j) : ∫ a, Φ i a * Φ j a ∂μ = 0 :=
  hΦ.2.2 hij

/-- Kronecker-delta evaluation for `IsL2Orthonormal μ Φ`. -/
theorem IsL2Orthonormal.integral_mul_eq_ite [DecidableEq ι] {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (i j : ι) :
    ∫ a, Φ i a * Φ j a ∂μ = if i = j then 1 else 0 :=
  (isL2Orthonormal_iff_ite.mp hΦ).2 i j

/-- Precomposition with an injective index map preserves `Quadrature.IsL2Orthonormal`. -/
theorem IsL2Orthonormal.comp_injective {ι' : Type*} {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) {σ : ι' → ι} (hσ : Function.Injective σ) :
    IsL2Orthonormal μ (Φ ∘ σ) :=
  ⟨fun i j ↦ hΦ.integrable_mul (σ i) (σ j), fun i ↦ hΦ.integral_self (σ i),
    fun _ _ hij ↦ hΦ.integral_ne (hσ.ne hij)⟩

/-- Exact quadrature on `Submodule.span ℝ (Set.range Φ)` transfers `L²(μ)`-orthonormality to
`Quadrature.IsQuadOrthonormal`. -/
theorem IsL2Orthonormal.isQuadOrthonormal {κ : Type*} [Fintype κ] {w : κ → ℝ} {x : κ → α}
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ)
    (hexact : IsQuadratureExactOn w x μ (Submodule.span ℝ (Set.range Φ))) :
    IsQuadOrthonormal w x Φ :=
  hexact.isQuadOrthonormal (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
    hΦ.integral_self hΦ.2.2

end OrthonormalL2

section WeakMZPredicates

variable {α κ : Type*} [Fintype κ] [MeasurableSpace α]

/-- A cubature rule `(w, x)` satisfies the weak $L^2(\mu)$ Marcinkiewicz–Zygmund (MZ) inequality
with constants `(A, B)` on a subspace `V` if every `p ∈ V` has `μ`-integrable square and
`A * ∫ p^2 dμ ≤ quadInner w x p p ≤ B * ∫ p^2 dμ`. -/
@[expose] def HasWeakMZBounds (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (V : Submodule ℝ (α → ℝ)) (A B : ℝ) : Prop :=
  ∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
    A * (∫ a, p a ^ 2 ∂μ) ≤ quadInner w x p p ∧
    quadInner w x p p ≤ B * (∫ a, p a ^ 2 ∂μ)

theorem hasWeakMZBounds_def (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (V : Submodule ℝ (α → ℝ)) (A B : ℝ) :
    HasWeakMZBounds w x μ V A B =
      (∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
        A * (∫ a, p a ^ 2 ∂μ) ≤ quadInner w x p p ∧
        quadInner w x p p ≤ B * (∫ a, p a ^ 2 ∂μ)) := rfl

theorem hasWeakMZBounds_iff {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} :
    HasWeakMZBounds w x μ V A B ↔
      ∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
        A * (∫ a, p a ^ 2 ∂μ) ≤ quadInner w x p p ∧
        quadInner w x p p ≤ B * (∫ a, p a ^ 2 ∂μ) := Iff.rfl

/-- Under `HasWeakMZBounds`, `p ^ 2` is `μ`-integrable for every `p ∈ V`. -/
theorem HasWeakMZBounds.integrable_sq {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} (h : HasWeakMZBounds w x μ V A B)
    {p : α → ℝ} (hp : p ∈ V) : Integrable (fun a ↦ p a ^ 2) μ :=
  (h p hp).1

/-- Lower weak MZ bound for `p ∈ V`. -/
theorem HasWeakMZBounds.lower_le {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} (h : HasWeakMZBounds w x μ V A B)
    {p : α → ℝ} (hp : p ∈ V) : A * (∫ a, p a ^ 2 ∂μ) ≤ quadInner w x p p :=
  (h p hp).2.1

/-- Upper weak MZ bound for `p ∈ V`. -/
theorem HasWeakMZBounds.le_upper {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} (h : HasWeakMZBounds w x μ V A B)
    {p : α → ℝ} (hp : p ∈ V) : quadInner w x p p ≤ B * (∫ a, p a ^ 2 ∂μ) :=
  (h p hp).2.2

/-- Restricting `HasWeakMZBounds` to a smaller subspace `W ≤ V`. -/
theorem HasWeakMZBounds.mono_subspace {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {W V : Submodule ℝ (α → ℝ)} {A B : ℝ} (h : HasWeakMZBounds w x μ V A B) (hWV : W ≤ V) :
    HasWeakMZBounds w x μ W A B :=
  fun p hp ↦ h p (hWV hp)

/-- Widening weak MZ constants from `(A, B)` to `(A', B')` with `A' ≤ A` and `B ≤ B'`. -/
theorem HasWeakMZBounds.mono_bounds {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B A' B' : ℝ} (h : HasWeakMZBounds w x μ V A B)
    (hA : A' ≤ A) (hB : B ≤ B') : HasWeakMZBounds w x μ V A' B' := fun p hp ↦ by
  have hint := h.integrable_sq hp
  have hnonneg : 0 ≤ ∫ a, p a ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hint, (mul_le_mul_of_nonneg_right hA hnonneg).trans (h.lower_le hp),
    (h.le_upper hp).trans (mul_le_mul_of_nonneg_right hB hnonneg)⟩

/-- A cubature rule `(w, x)` satisfies the weak MZ relative quadrature error bound with constant
`η` on `V` if every `p ∈ V` has `μ`-integrable square and
`|quadInner w x p p - ∫ p^2 dμ| ≤ η * ∫ p^2 dμ`. -/
@[expose] def HasWeakMZRelError (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (V : Submodule ℝ (α → ℝ)) (η : ℝ) : Prop :=
  ∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
    |quadInner w x p p - ∫ a, p a ^ 2 ∂μ| ≤ η * (∫ a, p a ^ 2 ∂μ)

theorem hasWeakMZRelError_def (w : κ → ℝ) (x : κ → α) (μ : Measure α)
    (V : Submodule ℝ (α → ℝ)) (η : ℝ) :
    HasWeakMZRelError w x μ V η =
      (∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
        |quadInner w x p p - ∫ a, p a ^ 2 ∂μ| ≤ η * (∫ a, p a ^ 2 ∂μ)) := rfl

theorem hasWeakMZRelError_iff {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {η : ℝ} :
    HasWeakMZRelError w x μ V η ↔
      ∀ p ∈ V, Integrable (fun a ↦ p a ^ 2) μ ∧
        |quadInner w x p p - ∫ a, p a ^ 2 ∂μ| ≤ η * (∫ a, p a ^ 2 ∂μ) := Iff.rfl

/-- Under `HasWeakMZRelError`, `p ^ 2` is `μ`-integrable for every `p ∈ V`. -/
theorem HasWeakMZRelError.integrable_sq {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {η : ℝ} (h : HasWeakMZRelError w x μ V η)
    {p : α → ℝ} (hp : p ∈ V) : Integrable (fun a ↦ p a ^ 2) μ :=
  (h p hp).1

/-- Relative quadrature error bound for `p ∈ V`. -/
theorem HasWeakMZRelError.abs_sub_le {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {η : ℝ} (h : HasWeakMZRelError w x μ V η)
    {p : α → ℝ} (hp : p ∈ V) :
    |quadInner w x p p - ∫ a, p a ^ 2 ∂μ| ≤ η * (∫ a, p a ^ 2 ∂μ) :=
  (h p hp).2

/-- Weak MZ relative error bound with `η` implies two-sided weak MZ bounds `(1 - η, 1 + η)`. -/
theorem HasWeakMZRelError.hasWeakMZBounds {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {η : ℝ} (h : HasWeakMZRelError w x μ V η) :
    HasWeakMZBounds w x μ V (1 - η) (1 + η) := fun p hp ↦ by
  refine ⟨h.integrable_sq hp, ?_, ?_⟩
  · have := (abs_le.mp (h.abs_sub_le hp)).1; linarith
  · have := (abs_le.mp (h.abs_sub_le hp)).2; linarith

/-- Restricting `HasWeakMZRelError` to a smaller subspace `W ≤ V`. -/
theorem HasWeakMZRelError.mono_subspace {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {W V : Submodule ℝ (α → ℝ)} {η : ℝ} (h : HasWeakMZRelError w x μ V η) (hWV : W ≤ V) :
    HasWeakMZRelError w x μ W η :=
  fun p hp ↦ h p (hWV hp)

/-- Increasing `η ≤ η'` preserves `HasWeakMZRelError`. -/
theorem HasWeakMZRelError.mono_eta {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {η η' : ℝ} (h : HasWeakMZRelError w x μ V η) (hη : η ≤ η') :
    HasWeakMZRelError w x μ V η' := fun p hp ↦ by
  refine ⟨h.integrable_sq hp, (h.abs_sub_le hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hη (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Two-sided weak MZ bounds `(A, B)` imply `HasWeakMZRelError` with `max |1 - A| |1 - B|`. -/
theorem HasWeakMZBounds.hasWeakMZRelError {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {V : Submodule ℝ (α → ℝ)} {A B : ℝ} (h : HasWeakMZBounds w x μ V A B) :
    HasWeakMZRelError w x μ V (max |1 - A| |1 - B|) := fun p hp ↦ by
  refine ⟨h.integrable_sq hp, ?_⟩
  set I := ∫ a, p a ^ 2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hlo : (A - 1) * I ≤ quadInner w x p p - I := by linarith [h.lower_le hp]
  have hhi : quadInner w x p p - I ≤ (B - 1) * I := by linarith [h.le_upper hp]
  have hmA : -max |1 - A| |1 - B| ≤ A - 1 := by
    linarith [(abs_le.mp (le_max_left |1 - A| |1 - B|)).2]
  have hmB : B - 1 ≤ max |1 - A| |1 - B| := by
    linarith [(abs_le.mp (le_max_right |1 - A| |1 - B|)).1]
  refine abs_le.mpr ⟨?_, hhi.trans (mul_le_mul_of_nonneg_right hmB hI)⟩
  have hm := mul_le_mul_of_nonneg_right hmA hI
  rw [neg_mul] at hm
  exact hm.trans hlo

end WeakMZPredicates

/-! ### 2. Gram Error Matrix and Spectral Weak MZ Constants -/

section SpectralDefs

variable {α κ ι : Type*} [Fintype κ]

/-- The Galerkin mass matrix `massMatrix w x Φ` is always Hermitian (symmetric over `ℝ`). -/
theorem massMatrix_isHermitian (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (massMatrix w x Φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact massMatrix_isSymm w x Φ

variable [DecidableEq ι]

/-- Cubature Gram error matrix `E_Φ = 1 - massMatrix w x Φ`. -/
@[expose] def mzErrorMatrix (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : Matrix ι ι ℝ :=
  1 - massMatrix w x Φ

theorem mzErrorMatrix_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzErrorMatrix w x Φ = 1 - massMatrix w x Φ := rfl

@[simp, grind =]
theorem mzErrorMatrix_apply (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (i j : ι) :
    mzErrorMatrix w x Φ i j = (if i = j then 1 else 0) - quadInner w x (Φ j) (Φ i) := by
  rw [mzErrorMatrix_def, Matrix.sub_apply, Matrix.one_apply, massMatrix_apply]

/-- Symmetry of the cubature Gram error matrix `mzErrorMatrix w x Φ`. -/
theorem mzErrorMatrix_isSymm (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (mzErrorMatrix w x Φ).IsSymm := by
  rw [mzErrorMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one]
  exact congrArg (1 - ·) (massMatrix_isSymm w x Φ)

/-- The cubature Gram error matrix `mzErrorMatrix w x Φ` is Hermitian. -/
theorem mzErrorMatrix_isHermitian (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (mzErrorMatrix w x Φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact mzErrorMatrix_isSymm w x Φ

/-- `mzErrorMatrix w x Φ = 0` if and only if `Φ` is quadrature-orthonormal. -/
theorem mzErrorMatrix_eq_zero_iff_isQuadOrthonormal (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzErrorMatrix w x Φ = 0 ↔ IsQuadOrthonormal w x Φ := by
  rw [mzErrorMatrix_def, sub_eq_zero, eq_comm, massMatrix_eq_one_iff_isQuadOrthonormal]

variable [Fintype ι] [Nonempty ι]

/-- Optimal spectral lower weak MZ constant `A*(Φ) = λ_min(massMatrix w x Φ)`. -/
@[expose] noncomputable def mzLowerConst (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : ℝ :=
  (massMatrix_isHermitian w x Φ).eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem mzLowerConst_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzLowerConst w x Φ = (massMatrix_isHermitian w x Φ).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- Optimal spectral upper weak MZ constant `B*(Φ) = λ_max(massMatrix w x Φ)`. -/
@[expose] noncomputable def mzUpperConst (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : ℝ :=
  (massMatrix_isHermitian w x Φ).eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem mzUpperConst_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzUpperConst w x Φ = (massMatrix_isHermitian w x Φ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- Optimal spectral weak MZ relative error constant `η*(Φ) = max |1 - A*(Φ)| |1 - B*(Φ)|`. -/
@[expose] noncomputable def mzRelConst (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) : ℝ :=
  max |1 - mzLowerConst w x Φ| |1 - mzUpperConst w x Φ|

theorem mzRelConst_def (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzRelConst w x Φ = max |1 - mzLowerConst w x Φ| |1 - mzUpperConst w x Φ| := rfl

/-- Nonnegativity of `mzRelConst w x Φ`. -/
theorem mzRelConst_nonneg (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    0 ≤ mzRelConst w x Φ :=
  le_max_of_le_left (abs_nonneg _)

/-- Ordering `mzLowerConst w x Φ ≤ mzUpperConst w x Φ`. -/
theorem mzLowerConst_le_mzUpperConst (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzLowerConst w x Φ ≤ mzUpperConst w x Φ := by
  rw [mzLowerConst_def, mzUpperConst_def]
  exact (massMatrix_isHermitian w x Φ).eigenvalues₀_antitone (Fin.zero_le _)

/-- Under nonnegative quadrature weights, `0 ≤ mzLowerConst w x Φ`. -/
theorem mzLowerConst_nonneg {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α) (Φ : ι → α → ℝ) :
    0 ≤ mzLowerConst w x Φ := by
  rw [mzLowerConst_def]
  exact Matrix.PosSemidef.eigenvalues₀_nonneg (massMatrix_posSemidef hw x Φ) _

/-- Under nonnegative quadrature weights, `0 ≤ mzUpperConst w x Φ`. -/
theorem mzUpperConst_nonneg {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (x : κ → α) (Φ : ι → α → ℝ) :
    0 ≤ mzUpperConst w x Φ :=
  (mzLowerConst_nonneg hw x Φ).trans (mzLowerConst_le_mzUpperConst w x Φ)

end SpectralDefs

/-! ### 3. Eigenvalue and Operator-Norm Characterization (`prop:mz-spectral-eigenvalue`) -/

section SpectralChar

private lemma eigenvalues₀_last_isLeast {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsLeast (spectrum ℝ B)
      (hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hB.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB]
    exact hB.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := (e.symm i).isLt; omega)

private lemma eigenvalues₀_zero_isGreatest {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsGreatest (spectrum ℝ B) (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hB.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB]
    exact hB.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (c : EuclideanSpace ℝ ι) :
    c.ofLp ⬝ᵥ c.ofLp = ‖c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (c j)).symm

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    ⟪c, B.toEuclideanLin c⟫_ℝ = c.ofLp ⬝ᵥ (B *ᵥ c.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, _root_.dotProduct_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

section QuadraticIdentities

variable {α κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Discrete quadratic form identity:
`quadInner w x (∑ j, c j • Φ j) (∑ j, c j • Φ j) = c ⬝ᵥ (massMatrix w x Φ *ᵥ c)`. -/
theorem quadInner_sum_smul_self (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (c : ι → ℝ) :
    quadInner w x (fun a ↦ ∑ j : ι, c j * Φ j a) (fun a ↦ ∑ j : ι, c j * Φ j a) =
      c ⬝ᵥ (massMatrix w x Φ *ᵥ c) := by
  have hfun : (fun a ↦ ∑ j : ι, c j * Φ j a) = ∑ j : ι, c j • Φ j := by
    ext a; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun, quadInner_sum_left, dotProduct]
  simp_rw [quadInner_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [quadInner_smul_left, quadInner_smul_right, massMatrix_apply, quadInner_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_coeffs_of_mem_span (Φ : ι → α → ℝ) {p : α → ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range Φ)) :
    ∃ c : EuclideanSpace ℝ ι, p = fun a ↦ ∑ j : ι, c j * Φ j a := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, rfl⟩ := hp
  refine ⟨WithLp.toLp 2 c, ?_⟩
  ext a; simp [Finset.sum_apply, smul_eq_mul]

private lemma mem_span_sum_smul (Φ : ι → α → ℝ) (c : ι → ℝ) :
    (fun a ↦ ∑ j : ι, c j * Φ j a) ∈ Submodule.span ℝ (Set.range Φ) := by
  have hfun : (fun a ↦ ∑ j : ι, c j * Φ j a) = ∑ j : ι, c j • Φ j := by
    ext a; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

section MeasurableQuadratic

variable [MeasurableSpace α]

/-- For an $L^2(\mu)$-orthonormal family `Φ`, the square of any finite linear combination
`∑ j, c j * Φ j a` is `μ`-integrable. -/
theorem integrable_sq_sum_smul {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (c : ι → ℝ) :
    Integrable (fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2) μ := by
  have hexp : (fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2) =
      fun a ↦ ∑ j : ι, ∑ k : ι, (c j * c k) * (Φ j a * Φ k a) := by
    ext a
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hf (j : ι) : Integrable (fun a ↦ ∑ k : ι, (c j * c k) * (Φ j a * Φ k a)) μ := by
    rw [show (fun a ↦ ∑ k : ι, (c j * c k) * (Φ j a * Φ k a)) =
        ∑ k : ι, fun a ↦ (c j * c k) * (Φ j a * Φ k a) from by ext a; simp]
    exact integrable_finsetSum' Finset.univ fun k _ ↦ (hΦ.integrable_mul j k).const_mul (c j * c k)
  rw [hexp]
  rw [show (fun a ↦ ∑ j : ι, ∑ k : ι, (c j * c k) * (Φ j a * Φ k a)) =
      ∑ j : ι, fun a ↦ ∑ k : ι, (c j * c k) * (Φ j a * Φ k a) from by ext a; simp]
  exact integrable_finsetSum' Finset.univ fun j _ ↦ hf j

/-- For an $L^2(\mu)$-orthonormal family `Φ` and `p = ∑ j, c j * Φ j`,
`∫ a, p a ^ 2 ∂μ = c ⬝ᵥ c`. -/
theorem integral_sq_sum_smul {μ : Measure α} {Φ : ι → α → ℝ}
    (hΦ : IsL2Orthonormal μ Φ) (c : ι → ℝ) :
    ∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ = c ⬝ᵥ c := by
  classical
  have hexp : (fun a ↦ (∑ j : ι, c j * Φ j a) ^ 2) =
      fun a ↦ ∑ j : ι, ∑ k : ι, (c j * c k) * (Φ j a * Φ k a) := by
    ext a
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hfk (j k : ι) : Integrable (fun a ↦ (c j * c k) * (Φ j a * Φ k a)) μ :=
    (hΦ.integrable_mul j k).const_mul (c j * c k)
  have hfj (j : ι) : Integrable (fun a ↦ ∑ k : ι, (c j * c k) * (Φ j a * Φ k a)) μ := by
    rw [show (fun a ↦ ∑ k : ι, (c j * c k) * (Φ j a * Φ k a)) =
        ∑ k : ι, fun a ↦ (c j * c k) * (Φ j a * Φ k a) from by ext a; simp]
    exact integrable_finsetSum' Finset.univ fun k _ ↦ hfk j k
  rw [hexp]
  calc ∫ a, ∑ j : ι, ∑ k : ι, (c j * c k) * (Φ j a * Φ k a) ∂μ
      = ∑ j : ι, ∫ a, ∑ k : ι, (c j * c k) * (Φ j a * Φ k a) ∂μ :=
          integral_finsetSum Finset.univ fun j _ ↦ hfj j
    _ = ∑ j : ι, ∑ k : ι, (c j * c k) * ∫ a, Φ j a * Φ k a ∂μ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun k _ ↦ hfk j k]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = ∑ j : ι, ∑ k : ι, (c j * c k) * (if j = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hΦ.integral_mul_eq_ite j k]
    _ = c ⬝ᵥ c := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp

/-- Quadrature error quadratic-form identity:
`∫ a, (∑ j, c j * Φ j a) ^ 2 ∂μ - quadInner w x p_c p_c = c ⬝ᵥ (mzErrorMatrix w x Φ *ᵥ c)`. -/
theorem integral_sq_sub_quadInner_sum_smul [DecidableEq ι] {μ : Measure α} (w : κ → ℝ)
    (x : κ → α) {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) (c : ι → ℝ) :
    (∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ) -
        quadInner w x (fun a ↦ ∑ j : ι, c j * Φ j a) (fun a ↦ ∑ j : ι, c j * Φ j a) =
      c ⬝ᵥ (mzErrorMatrix w x Φ *ᵥ c) := by
  rw [integral_sq_sum_smul hΦ c, quadInner_sum_smul_self, mzErrorMatrix_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, _root_.dotProduct_sub]

end MeasurableQuadratic

end QuadraticIdentities

section RayleighCharacterization

variable {α κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Eigenvalue characterization of optimal weak MZ constants**:
`(w, x)` satisfies the weak MZ bounds `(A, B)` on `Submodule.span ℝ (Set.range Φ)` if and only if
`A ≤ mzLowerConst w x Φ` and `mzUpperConst w x Φ ≤ B`. -/
theorem hasWeakMZBounds_span_iff [MeasurableSpace α] {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) {A B : ℝ} :
    HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ)) A B ↔
      A ≤ mzLowerConst w x Φ ∧ mzUpperConst w x Φ ≤ B := by
  let hG := massMatrix_isHermitian w x Φ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let iMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let iMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  constructor
  · intro hMZ
    have htest (k : Fin (Fintype.card ι)) :
        A ≤ hG.eigenvalues₀ k ∧ hG.eigenvalues₀ k ≤ B := by
      let u := b k
      have hu_norm : ‖u‖ = 1 := b.orthonormal.1 k
      let p : α → ℝ := fun a ↦ ∑ j : ι, u j * Φ j a
      have hp_mem : p ∈ Submodule.span ℝ (Set.range Φ) := mem_span_sum_smul Φ u.ofLp
      have hp_int : ∫ a, p a ^ 2 ∂μ = 1 := by
        rw [integral_sq_sum_smul hΦ u.ofLp, dotProduct_self_eq_norm_sq, hu_norm, one_pow]
      have heig : (massMatrix w x Φ).toEuclideanLin u = hG.eigenvalues₀ k • u := by
        simp [Matrix.IsHermitian.eigenvalues₀, u, b]
      have hquad : quadInner w x p p = hG.eigenvalues₀ k := by
        rw [quadInner_sum_smul_self, ← inner_toEuclideanLin_eq_dotProduct, heig,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have hlo := hMZ.lower_le hp_mem
      have hhi := hMZ.le_upper hp_mem
      rw [hp_int, mul_one, hquad] at hlo hhi
      exact ⟨hlo, hhi⟩
    exact ⟨(htest iMin).1, (htest iMax).2⟩
  · rintro ⟨hA, hB⟩ p hp
    obtain ⟨c, rfl⟩ := exists_coeffs_of_mem_span Φ hp
    refine ⟨integrable_sq_sum_smul hΦ c.ofLp, ?_, ?_⟩
    · have hray := hG.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin c
      rw [← mzLowerConst_def, ← dotProduct_self_eq_norm_sq c, ← integral_sq_sum_smul hΦ c.ofLp,
        inner_toEuclideanLin_eq_dotProduct, ← quadInner_sum_smul_self] at hray
      exact (mul_le_mul_of_nonneg_right hA (integral_nonneg fun _ ↦ sq_nonneg _)).trans hray
    · have hray := hG.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq c
      rw [← mzUpperConst_def, ← dotProduct_self_eq_norm_sq c, ← integral_sq_sum_smul hΦ c.ofLp,
        inner_toEuclideanLin_eq_dotProduct, ← quadInner_sum_smul_self] at hray
      exact hray.trans (mul_le_mul_of_nonneg_right hB (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Unit-$L^2(\mu)$ attainment of `mzLowerConst w x Φ` by a unit eigenvector of `massMatrix`. -/
theorem exists_unit_quadInner_eq_mzLowerConst [MeasurableSpace α] (w : κ → ℝ) (x : κ → α)
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) :
    ∃ c : EuclideanSpace ℝ ι, ‖c‖ = 1 ∧
      (massMatrix w x Φ).toEuclideanLin c = mzLowerConst w x Φ • c ∧
      (fun a ↦ ∑ j : ι, c j * Φ j a) ∈ Submodule.span ℝ (Set.range Φ) ∧
      (∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ = 1) ∧
      quadInner w x (fun a ↦ ∑ j : ι, c j * Φ j a) (fun a ↦ ∑ j : ι, c j * Φ j a) =
        mzLowerConst w x Φ := by
  let hG := massMatrix_isHermitian w x Φ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let iMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u := b iMin
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 iMin
  have hu_eig : (massMatrix w x Φ).toEuclideanLin u = mzLowerConst w x Φ • u := by
    simp [Matrix.IsHermitian.eigenvalues₀, mzLowerConst_def, u, b, iMin]
  refine ⟨u, hu_norm, hu_eig, mem_span_sum_smul Φ u.ofLp, ?_, ?_⟩
  · rw [integral_sq_sum_smul hΦ u.ofLp, dotProduct_self_eq_norm_sq, hu_norm, one_pow]
  · rw [quadInner_sum_smul_self, ← inner_toEuclideanLin_eq_dotProduct, hu_eig,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]

/-- Unit-$L^2(\mu)$ attainment of `mzUpperConst w x Φ` by a unit eigenvector of `massMatrix`. -/
theorem exists_unit_quadInner_eq_mzUpperConst [MeasurableSpace α] (w : κ → ℝ) (x : κ → α)
    {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) :
    ∃ c : EuclideanSpace ℝ ι, ‖c‖ = 1 ∧
      (massMatrix w x Φ).toEuclideanLin c = mzUpperConst w x Φ • c ∧
      (fun a ↦ ∑ j : ι, c j * Φ j a) ∈ Submodule.span ℝ (Set.range Φ) ∧
      (∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ = 1) ∧
      quadInner w x (fun a ↦ ∑ j : ι, c j * Φ j a) (fun a ↦ ∑ j : ι, c j * Φ j a) =
        mzUpperConst w x Φ := by
  let hG := massMatrix_isHermitian w x Φ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let iMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let u := b iMax
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 iMax
  have hu_eig : (massMatrix w x Φ).toEuclideanLin u = mzUpperConst w x Φ • u := by
    simp [Matrix.IsHermitian.eigenvalues₀, mzUpperConst_def, u, b, iMax]
  refine ⟨u, hu_norm, hu_eig, mem_span_sum_smul Φ u.ofLp, ?_, ?_⟩
  · rw [integral_sq_sum_smul hΦ u.ofLp, dotProduct_self_eq_norm_sq, hu_norm, one_pow]
  · rw [quadInner_sum_smul_self, ← inner_toEuclideanLin_eq_dotProduct, hu_eig,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]

/-- **Spectral characterization of `HasWeakMZRelError`**: `(w, x)` satisfies the weak MZ relative
error bound with constant `η` on `Submodule.span ℝ (Set.range Φ)` if and only if
`mzRelConst w x Φ ≤ η`. -/
theorem hasWeakMZRelError_span_iff [MeasurableSpace α] {w : κ → ℝ} {x : κ → α} {μ : Measure α}
    {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) {η : ℝ} :
    HasWeakMZRelError w x μ (Submodule.span ℝ (Set.range Φ)) η ↔ mzRelConst w x Φ ≤ η := by
  constructor
  · intro hrel
    have hlow : |1 - mzLowerConst w x Φ| ≤ η := by
      obtain ⟨c, _, _, hp_mem, hp_int, hquad⟩ :=
        exists_unit_quadInner_eq_mzLowerConst w x hΦ
      have h := hrel.abs_sub_le hp_mem
      rw [hp_int, hquad, mul_one, abs_sub_comm] at h
      exact h
    have hup : |1 - mzUpperConst w x Φ| ≤ η := by
      obtain ⟨c, _, _, hp_mem, hp_int, hquad⟩ :=
        exists_unit_quadInner_eq_mzUpperConst w x hΦ
      have h := hrel.abs_sub_le hp_mem
      rw [hp_int, hquad, mul_one, abs_sub_comm] at h
      exact h
    rw [mzRelConst_def]
    exact max_le hlow hup
  · intro hη
    have hMZ : HasWeakMZBounds w x μ (Submodule.span ℝ (Set.range Φ))
        (mzLowerConst w x Φ) (mzUpperConst w x Φ) :=
      (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
    have hrel := hMZ.hasWeakMZRelError
    rw [← mzRelConst_def] at hrel
    exact hrel.mono_eta hη

/-- **Euclidean operator-norm identity**: `mzRelConst w x Φ = ‖mzErrorMatrix w x Φ‖` (in the
Euclidean $\ell^2 \to \ell^2$ operator norm `Matrix.Norms.L2Operator`). -/
theorem mzRelConst_eq_l2_opNorm_mzErrorMatrix (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzRelConst w x Φ = ‖mzErrorMatrix w x Φ‖ := by
  let hG := massMatrix_isHermitian w x Φ
  let U := hG.eigenvectorUnitary
  let d : ι → ℝ := fun i ↦ 1 - hG.eigenvalues i
  have hE_eq : mzErrorMatrix w x Φ =
      (U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ) := by
    have hone : (1 : Matrix ι ι ℝ) =
        (U : Matrix ι ι ℝ) * Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) *
          star (U : Matrix ι ι ℝ) := by
      rw [Matrix.diagonal_one, Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self U]
    have hG_spec : massMatrix w x Φ =
        (U : Matrix ι ι ℝ) * Matrix.diagonal hG.eigenvalues * star (U : Matrix ι ι ℝ) := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hG.spectral_theorem
    rw [mzErrorMatrix_def, hone, hG_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [d, hij]
  have hnormE : ‖mzErrorMatrix w x Φ‖ = ‖d‖ := by
    rw [hE_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rw [hnormE, mzRelConst_def, mzLowerConst_def, mzUpperConst_def]
  have hmin : IsLeast (spectrum ℝ (massMatrix w x Φ))
      (hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
    eigenvalues₀_last_isLeast hG
  have hmax : IsGreatest (spectrum ℝ (massMatrix w x Φ))
      (hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
    eigenvalues₀_zero_isGreatest hG
  have hrange := hG.spectrum_real_eq_range_eigenvalues
  obtain ⟨i_min, hi_min⟩ := hrange ▸ hmin.1
  obtain ⟨i_max, hi_max⟩ := hrange ▸ hmax.1
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · rw [← hi_min]
      simpa [d, Real.norm_eq_abs] using norm_le_pi_norm d i_min
    · rw [← hi_max]
      simpa [d, Real.norm_eq_abs] using norm_le_pi_norm d i_max
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_
    have hmem : hG.eigenvalues i ∈ spectrum ℝ (massMatrix w x Φ) :=
      hG.eigenvalues_mem_spectrum_real i
    have hlo : hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hG.eigenvalues i := hmin.2 hmem
    have hhi : hG.eigenvalues i ≤ hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := hmax.2 hmem
    rw [Real.norm_eq_abs]
    dsimp only [d]
    let lMin := hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let lMax := hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    have hA : -max |1 - lMin| |1 - lMax| ≤ 1 - lMin ∧ 1 - lMin ≤ max |1 - lMin| |1 - lMax| :=
      abs_le.mp (le_max_left |1 - lMin| |1 - lMax|)
    have hB : -max |1 - lMin| |1 - lMax| ≤ 1 - lMax ∧ 1 - lMax ≤ max |1 - lMin| |1 - lMax| :=
      abs_le.mp (le_max_right |1 - lMin| |1 - lMax|)
    exact abs_le.mpr ⟨by linarith [hB.1, hhi], by linarith [hA.2, hlo]⟩

/-- Worst-case unit-$L^2(\mu)$ attainment of `mzRelConst w x Φ` by a unit eigenvector of
`mzErrorMatrix w x Φ`. -/
theorem exists_unit_abs_integral_sub_quadInner_eq_mzRelConst [MeasurableSpace α]
    (w : κ → ℝ) (x : κ → α) {μ : Measure α} {Φ : ι → α → ℝ} (hΦ : IsL2Orthonormal μ Φ) :
    ∃ (c : EuclideanSpace ℝ ι) (μ_eig : ℝ), ‖c‖ = 1 ∧
      |μ_eig| = mzRelConst w x Φ ∧
      (mzErrorMatrix w x Φ).toEuclideanLin c = μ_eig • c ∧
      (fun a ↦ ∑ j : ι, c j * Φ j a) ∈ Submodule.span ℝ (Set.range Φ) ∧
      (∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ = 1) ∧
      |∫ a, (∑ j : ι, c j * Φ j a) ^ 2 ∂μ -
          quadInner w x (fun a ↦ ∑ j : ι, c j * Φ j a) (fun a ↦ ∑ j : ι, c j * Φ j a)| =
        mzRelConst w x Φ := by
  by_cases hle : |1 - mzLowerConst w x Φ| ≤ |1 - mzUpperConst w x Φ|
  · obtain ⟨c, hc_norm, hc_eig, hp_mem, hp_int, hquad⟩ :=
      exists_unit_quadInner_eq_mzUpperConst w x hΦ
    have hrel : mzRelConst w x Φ = |1 - mzUpperConst w x Φ| :=
      by rw [mzRelConst_def, max_eq_right hle]
    have hE_eig : (mzErrorMatrix w x Φ).toEuclideanLin c = (1 - mzUpperConst w x Φ) • c := by
      apply WithLp.ofLp_injective 2
      have hG_mv : (massMatrix w x Φ) *ᵥ c.ofLp = mzUpperConst w x Φ • c.ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hc_eig
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        mzErrorMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, hG_mv, sub_smul, one_smul]
    refine ⟨c, 1 - mzUpperConst w x Φ, hc_norm, hrel.symm, hE_eig, hp_mem, hp_int, ?_⟩
    rw [hp_int, hquad, hrel]
  · have hlt : |1 - mzUpperConst w x Φ| < |1 - mzLowerConst w x Φ| := lt_of_not_ge hle
    obtain ⟨c, hc_norm, hc_eig, hp_mem, hp_int, hquad⟩ :=
      exists_unit_quadInner_eq_mzLowerConst w x hΦ
    have hrel : mzRelConst w x Φ = |1 - mzLowerConst w x Φ| :=
      by rw [mzRelConst_def, max_eq_left hlt.le]
    have hE_eig : (mzErrorMatrix w x Φ).toEuclideanLin c = (1 - mzLowerConst w x Φ) • c := by
      apply WithLp.ofLp_injective 2
      have hG_mv : (massMatrix w x Φ) *ᵥ c.ofLp = mzLowerConst w x Φ • c.ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hc_eig
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        mzErrorMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, hG_mv, sub_smul, one_smul]
    refine ⟨c, 1 - mzLowerConst w x Φ, hc_norm, hrel.symm, hE_eig, hp_mem, hp_int, ?_⟩
    rw [hp_int, hquad, hrel]

/-- Positive definiteness of `massMatrix w x Φ` is equivalent to `0 < mzLowerConst w x Φ`. -/
theorem posDef_massMatrix_iff_mzLowerConst_pos (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    (massMatrix w x Φ).PosDef ↔ 0 < mzLowerConst w x Φ := by
  let hG := massMatrix_isHermitian w x Φ
  have hmin := eigenvalues₀_last_isLeast hG
  rw [← mzLowerConst_def] at hmin
  refine ⟨fun hpd ↦ ?_, fun hpos ↦ hG.posDef_of_eigenvalues₀_last_pos hpos⟩
  obtain ⟨i, hi⟩ := hG.spectrum_real_eq_range_eigenvalues ▸ hmin.1
  rw [← hi]
  exact hpd.eigenvalues_pos i

/-- Exact `l2CondNumber` formula for `massMatrix w x Φ` when `0 < mzLowerConst w x Φ`:
`(massMatrix w x Φ).l2CondNumber = mzUpperConst w x Φ / mzLowerConst w x Φ`. -/
theorem l2CondNumber_massMatrix_eq_div (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ)
    (hpos : 0 < mzLowerConst w x Φ) :
    (massMatrix w x Φ).l2CondNumber = mzUpperConst w x Φ / mzLowerConst w x Φ := by
  let hG := massMatrix_isHermitian w x Φ
  have hpd := (posDef_massMatrix_iff_mzLowerConst_pos w x Φ).mpr hpos
  exact hpd.l2CondNumber_eq_div_of_isLeast_isGreatest
    (eigenvalues₀_last_isLeast hG) (eigenvalues₀_zero_isGreatest hG)

/-- Under `IsQuadOrthonormal w x Φ`, `mzLowerConst w x Φ = 1`. -/
theorem mzLowerConst_eq_one_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ : IsQuadOrthonormal w x Φ) : mzLowerConst w x Φ = 1 := by
  have hG1 : massMatrix w x Φ = 1 := (massMatrix_eq_one_iff_isQuadOrthonormal w x Φ).mpr hΦ
  let hG := massMatrix_isHermitian w x Φ
  have hmin := eigenvalues₀_last_isLeast hG
  have hspec : spectrum ℝ (massMatrix w x Φ) = {1} := by rw [hG1]; simp
  rw [hspec] at hmin
  simpa [mzLowerConst_def] using hmin.1

/-- Under `IsQuadOrthonormal w x Φ`, `mzUpperConst w x Φ = 1`. -/
theorem mzUpperConst_eq_one_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ : IsQuadOrthonormal w x Φ) : mzUpperConst w x Φ = 1 := by
  have hG1 : massMatrix w x Φ = 1 := (massMatrix_eq_one_iff_isQuadOrthonormal w x Φ).mpr hΦ
  let hG := massMatrix_isHermitian w x Φ
  have hmax := eigenvalues₀_zero_isGreatest hG
  have hspec : spectrum ℝ (massMatrix w x Φ) = {1} := by rw [hG1]; simp
  rw [hspec] at hmax
  simpa [mzUpperConst_def] using hmax.1

/-- Under `IsQuadOrthonormal w x Φ`, `mzRelConst w x Φ = 0`. -/
theorem mzRelConst_eq_zero_of_isQuadOrthonormal {w : κ → ℝ} {x : κ → α} {Φ : ι → α → ℝ}
    (hΦ : IsQuadOrthonormal w x Φ) : mzRelConst w x Φ = 0 := by
  rw [mzRelConst_def, mzLowerConst_eq_one_of_isQuadOrthonormal hΦ,
    mzUpperConst_eq_one_of_isQuadOrthonormal hΦ]
  simp

/-- `mzRelConst w x Φ = 0` characterizes `IsQuadOrthonormal w x Φ` (i.e., `massMatrix = 1`). -/
theorem mzRelConst_eq_zero_iff (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) :
    mzRelConst w x Φ = 0 ↔ IsQuadOrthonormal w x Φ := by
  rw [mzRelConst_eq_l2_opNorm_mzErrorMatrix, norm_eq_zero,
    mzErrorMatrix_eq_zero_iff_isQuadOrthonormal]

omit [Nonempty ι] in
/-- Zero-extension Rayleigh helper along an injection `σ : ι' → ι`. -/
private lemma extendZero_rayleigh {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) {σ : ι' → ι} (hσ : Function.Injective σ)
    (d : EuclideanSpace ℝ ι') :
    let c : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 (fun i : ι ↦ ∑ r : ι', if σ r = i then d r else 0)
    ‖c‖ = ‖d‖ ∧ ⟪c, (massMatrix w x Φ).toEuclideanLin c⟫_ℝ =
      ⟪d, (massMatrix w x (Φ ∘ σ)).toEuclideanLin d⟫_ℝ := by
  classical
  let f : ι → ℝ := fun i ↦ ∑ r : ι', if σ r = i then d r else 0
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 f
  have hc_apply (i : ι) : c i = ∑ r : ι', if σ r = i then d r else 0 := rfl
  have hc_sum : (fun a ↦ ∑ j : ι, c j * Φ j a) = fun a ↦ ∑ r : ι', d r * (Φ ∘ σ) r a := by
    ext a
    calc ∑ j : ι, c j * Φ j a
        = ∑ j : ι, (∑ r : ι', if σ r = j then d r * Φ j a else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hc_apply j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      _ = ∑ r : ι', ∑ j : ι, (if σ r = j then d r * Φ j a else 0) := Finset.sum_comm
      _ = ∑ r : ι', d r * (Φ ∘ σ) r a := by
            refine Finset.sum_congr rfl fun r _ ↦ by simp
  have hnorm_sq : ‖c‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hc_at (r : ι') : c (σ r) = d r := by
      rw [hc_apply]
      simp [hσ.eq_iff]
    have hzero (j : ι) (hj : j ∉ Finset.image σ Finset.univ) : c j = 0 := by
      rw [hc_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hr ↦ ?_
      exact False.elim (hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image σ Finset.univ))]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hσ h)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hc_at r]
    · intro j _ hj
      simp [hzero j hj]
  have hnorm : ‖c‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  have hinner : ⟪c, (massMatrix w x Φ).toEuclideanLin c⟫_ℝ =
      ⟪d, (massMatrix w x (Φ ∘ σ)).toEuclideanLin d⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      ← quadInner_sum_smul_self, ← quadInner_sum_smul_self, hc_sum]
  exact ⟨hnorm, hinner⟩

/-- **Subspace-restriction monotonicity of `mzLowerConst`**: along any injection
`σ : ι' ↪ ι` from a nonempty finite index type, `mzLowerConst w x Φ ≤ mzLowerConst w x (Φ ∘ σ)`. -/
theorem mzLowerConst_le_comp_embedding {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (σ : ι' ↪ ι) :
    mzLowerConst w x Φ ≤ mzLowerConst w x (Φ ∘ σ) := by
  let hG' := massMatrix_isHermitian w x (Φ ∘ σ)
  have hT' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG'
  let d := hT'.eigenvectorBasis finrank_euclideanSpace ⟨Fintype.card ι' - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hd_norm : ‖d‖ = 1 := (hT'.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 _
  have hd_eig : (massMatrix w x (Φ ∘ σ)).toEuclideanLin d = mzLowerConst w x (Φ ∘ σ) • d := by
    simp [Matrix.IsHermitian.eigenvalues₀, mzLowerConst_def, d]
  obtain ⟨hc_norm, hinner⟩ := extendZero_rayleigh w x Φ σ.injective d
  set c := WithLp.toLp 2 (fun i : ι ↦ ∑ r : ι', if σ r = i then d r else 0)
  have hray :=
    (massMatrix_isHermitian w x Φ).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin c
  rw [← mzLowerConst_def, hc_norm, hd_norm, one_pow, mul_one, hinner, hd_eig,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm, one_pow, mul_one] at hray
  exact hray

/-- **Subspace-restriction monotonicity of `mzUpperConst`**: along any injection
`σ : ι' ↪ ι` from a nonempty finite index type, `mzUpperConst w x (Φ ∘ σ) ≤ mzUpperConst w x Φ`. -/
theorem mzUpperConst_comp_embedding_le {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (σ : ι' ↪ ι) :
    mzUpperConst w x (Φ ∘ σ) ≤ mzUpperConst w x Φ := by
  let hG' := massMatrix_isHermitian w x (Φ ∘ σ)
  have hT' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG'
  let d := hT'.eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have hd_norm : ‖d‖ = 1 := (hT'.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 _
  have hd_eig : (massMatrix w x (Φ ∘ σ)).toEuclideanLin d = mzUpperConst w x (Φ ∘ σ) • d := by
    simp [Matrix.IsHermitian.eigenvalues₀, mzUpperConst_def, d]
  obtain ⟨hc_norm, hinner⟩ := extendZero_rayleigh w x Φ σ.injective d
  set c := WithLp.toLp 2 (fun i : ι ↦ ∑ r : ι', if σ r = i then d r else 0)
  have hray :=
    (massMatrix_isHermitian w x Φ).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq c
  rw [← mzUpperConst_def, hc_norm, hd_norm, one_pow, mul_one, hinner, hd_eig,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hd_norm, one_pow, mul_one] at hray
  exact hray

/-- **Subspace-restriction monotonicity of `mzRelConst`**: along any injection
`σ : ι' ↪ ι` from a nonempty finite index type, `mzRelConst w x (Φ ∘ σ) ≤ mzRelConst w x Φ`. -/
theorem mzRelConst_comp_embedding_le {ι' : Type*} [Fintype ι'] [DecidableEq ι'] [Nonempty ι']
    (w : κ → ℝ) (x : κ → α) (Φ : ι → α → ℝ) (σ : ι' ↪ ι) :
    mzRelConst w x (Φ ∘ σ) ≤ mzRelConst w x Φ := by
  rw [mzRelConst_def, mzRelConst_def]
  have hlo := mzLowerConst_le_comp_embedding w x Φ σ
  have hhi := mzUpperConst_comp_embedding_le w x Φ σ
  have hord := mzLowerConst_le_mzUpperConst w x (Φ ∘ σ)
  have hA := abs_le.mp (le_max_left |1 - mzLowerConst w x Φ| |1 - mzUpperConst w x Φ|)
  have hB := abs_le.mp (le_max_right |1 - mzLowerConst w x Φ| |1 - mzUpperConst w x Φ|)
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [hB.1]
  · linarith [hA.2]
  · linarith [hB.1]
  · linarith [hA.2]

end RayleighCharacterization

end SpectralChar

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private noncomputable def finTwoUniformMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))

private lemma finTwoUniformMeasure_isFinite : IsFiniteMeasure finTwoUniformMeasure :=
  ⟨by simp [finTwoUniformMeasure, ENNReal.mul_lt_top]⟩

private def finTwoBasis (k a : Fin 2) : ℝ :=
  if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)

private lemma finTwoBasis_isL2Orthonormal : IsL2Orthonormal finTwoUniformMeasure finTwoBasis := by
  have : IsFiniteMeasure finTwoUniformMeasure := finTwoUniformMeasure_isFinite
  refine IsL2Orthonormal.of_ite (fun i j ↦ ?_) (fun i j ↦ ?_)
  · exact Integrable.of_finite
  · rw [finTwoUniformMeasure, integral_smul_measure, integral_count, smul_eq_mul]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    fin_cases i <;> fin_cases j <;> simp [finTwoBasis, Fin.sum_univ_two]; norm_num

private lemma integral_sq_finTwo_unit_sum (c₀ c₁ : ℝ) (hc : c₀ ^ 2 + c₁ ^ 2 = 1) :
    ∫ a : Fin 2, (c₀ * finTwoBasis 0 a + c₁ * finTwoBasis 1 a) ^ 2 ∂finTwoUniformMeasure = 1 := by
  have hint := integral_sq_sum_smul finTwoBasis_isL2Orthonormal ![c₀, c₁]
  have hsum_fn (a : Fin 2) :
      (∑ j : Fin 2, ![c₀, c₁] j * finTwoBasis j a) =
        c₀ * finTwoBasis 0 a + c₁ * finTwoBasis 1 a := by
    simp [Fin.sum_univ_two]
  simp_rw [hsum_fn] at hint
  rw [hint, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [sq c₀, sq c₁]

/-- **Positive `[Nontrivial]` `Fin 2` witness**: asymmetric weights `(1/4, 3/4)` against
`1/2 * count` and `{1, (-1)^a}` satisfy `0 < mzLowerConst = 1/2`, `mzUpperConst = 3/2`,
`mzRelConst = 1/2 < 1`, `HasWeakMZBounds (1/2) (3/2)`, and `HasWeakMZRelError (1/2)`. -/
theorem weakMZ_finTwo_asymmetric_witness :
    let w : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 / 4 else 3 / 4
    let μ := (1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))
    let Φ : Fin 2 → Fin 2 → ℝ := fun k a ↦ if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)
    IsL2Orthonormal μ Φ ∧
      mzLowerConst w id Φ = 1 / 2 ∧
      mzUpperConst w id Φ = 3 / 2 ∧
      mzRelConst w id Φ = 1 / 2 ∧
      (massMatrix w id Φ).PosDef ∧
      HasWeakMZBounds w id μ (Submodule.span ℝ (Set.range Φ)) (1 / 2) (3 / 2) ∧
      HasWeakMZRelError w id μ (Submodule.span ℝ (Set.range Φ)) (1 / 2) := by
  dsimp only
  have : IsFiniteMeasure finTwoUniformMeasure := finTwoUniformMeasure_isFinite
  set w : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 / 4 else 3 / 4
  have hΦ : IsL2Orthonormal finTwoUniformMeasure finTwoBasis := finTwoBasis_isL2Orthonormal
  have hMZ_bounds : HasWeakMZBounds w id finTwoUniformMeasure
      (Submodule.span ℝ (Set.range finTwoBasis)) (1 / 2) (3 / 2) := by
    intro p _
    have hint : Integrable (fun a ↦ p a ^ 2) finTwoUniformMeasure := Integrable.of_finite
    have hI : ∫ a, p a ^ 2 ∂finTwoUniformMeasure = (p 0 ^ 2 + p 1 ^ 2) / 2 := by
      rw [finTwoUniformMeasure, integral_smul_measure, integral_count, smul_eq_mul]
      simp [Fin.sum_univ_two]; ring
    have hQ : quadInner w id p p = p 0 ^ 2 / 4 + 3 * p 1 ^ 2 / 4 := by
      simp [w, quadInner_apply, Fin.sum_univ_two]; ring
    rw [hI, hQ]
    refine ⟨hint, ?_, ?_⟩
    · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    · nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  obtain ⟨hle_low, hup_le⟩ := (hasWeakMZBounds_span_iff hΦ).mp hMZ_bounds
  let s : ℝ := 1 / Real.sqrt 2
  have hs_sq : s ^ 2 + s ^ 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [s]; rw [div_pow, one_pow, h2]; norm_num
  have hp0 : (fun a : Fin 2 ↦ s * finTwoBasis 0 a + s * finTwoBasis 1 a) ∈
      Submodule.span ℝ (Set.range finTwoBasis) := by
    simpa [Fin.sum_univ_two] using mem_span_sum_smul finTwoBasis ![s, s]
  have hp_low :
      quadInner w id (fun a ↦ s * finTwoBasis 0 a + s * finTwoBasis 1 a)
        (fun a ↦ s * finTwoBasis 0 a + s * finTwoBasis 1 a) = 1 / 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, one_pow, h2]
    simp only [quadInner_apply, finTwoBasis, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, id_eq, w]
    norm_num
    linarith [sq s]
  have hp_low_int :
      ∫ a : Fin 2, (s * finTwoBasis 0 a + s * finTwoBasis 1 a) ^ 2 ∂finTwoUniformMeasure = 1 :=
    integral_sq_finTwo_unit_sum s s hs_sq
  have hp_up :
      quadInner w id (fun a ↦ s * finTwoBasis 0 a + (-s) * finTwoBasis 1 a)
        (fun a ↦ s * finTwoBasis 0 a + (-s) * finTwoBasis 1 a) = 3 / 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [div_pow, one_pow, h2]
    simp only [quadInner_apply, finTwoBasis, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, id_eq, w]
    norm_num
    linarith [sq s]
  have hp_up_mem : (fun a ↦ s * finTwoBasis 0 a + (-s) * finTwoBasis 1 a) ∈
      Submodule.span ℝ (Set.range finTwoBasis) := by
    simpa [Fin.sum_univ_two] using mem_span_sum_smul finTwoBasis ![s, -s]
  have hp_up_int :
      ∫ a : Fin 2, (s * finTwoBasis 0 a + (-s) * finTwoBasis 1 a) ^ 2 ∂finTwoUniformMeasure = 1 :=
    integral_sq_finTwo_unit_sum s (-s) (by simpa using hs_sq)
  have hMZ_opt : HasWeakMZBounds w id finTwoUniformMeasure
      (Submodule.span ℝ (Set.range finTwoBasis)) (mzLowerConst w id finTwoBasis)
      (mzUpperConst w id finTwoBasis) := (hasWeakMZBounds_span_iff hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hlow_eq : mzLowerConst w id finTwoBasis = 1 / 2 := by
    have h1 := hMZ_opt.lower_le hp0
    rw [hp_low_int, hp_low, mul_one] at h1
    exact le_antisymm h1 hle_low
  have hup_eq : mzUpperConst w id finTwoBasis = 3 / 2 := by
    have h1 := hMZ_opt.le_upper hp_up_mem
    rw [hp_up_int, hp_up, mul_one] at h1
    exact le_antisymm hup_le h1
  have hrel_eq : mzRelConst w id finTwoBasis = 1 / 2 := by
    rw [mzRelConst_def, hlow_eq, hup_eq]; norm_num
  have hpd : (massMatrix w id finTwoBasis).PosDef :=
    (posDef_massMatrix_iff_mzLowerConst_pos w id finTwoBasis).mpr (by rw [hlow_eq]; norm_num)
  have hrel_pred : HasWeakMZRelError w id finTwoUniformMeasure
      (Submodule.span ℝ (Set.range finTwoBasis)) (1 / 2) :=
    (hasWeakMZRelError_span_iff hΦ).mpr (by rw [hrel_eq])
  exact ⟨hΦ, hlow_eq, hup_eq, hrel_eq, hpd, hMZ_bounds, hrel_pred⟩

/-- **Negative `[Nontrivial]` `Fin 2` witness**: the rank-one weight `(1, 0)` vanishes on
`a ↦ if a = 0 then 0 else √2` of unit $L^2$ norm, giving `mzLowerConst = 0`, `¬ PosDef`,
`mzRelConst = 1`, and failure of `HasWeakMZRelError` for `1 / 2`. -/
theorem weakMZ_finTwo_degenerate_counterexample :
    let w : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 else 0
    let μ := (1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))
    let Φ : Fin 2 → Fin 2 → ℝ := fun k a ↦ if k = 0 then 1 else (-1 : ℝ) ^ (a : ℕ)
    mzLowerConst w id Φ = 0 ∧
      ¬ (massMatrix w id Φ).PosDef ∧
      1 ≤ mzRelConst w id Φ ∧
      ¬ HasWeakMZRelError w id μ (Submodule.span ℝ (Set.range Φ)) (1 / 2) := by
  dsimp only
  set w : Fin 2 → ℝ := fun l ↦ if l = 0 then 1 else 0
  have hΦ : IsL2Orthonormal finTwoUniformMeasure finTwoBasis := finTwoBasis_isL2Orthonormal
  have hw_nn : ∀ l : Fin 2, 0 ≤ w l := fun l ↦ by fin_cases l <;> simp [w]
  let s : ℝ := 1 / Real.sqrt 2
  have hs_sq : s ^ 2 + (-s) ^ 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [s]; rw [neg_sq, div_pow, one_pow, h2]; norm_num
  let p : Fin 2 → ℝ := fun a ↦ s * finTwoBasis 0 a + (-s) * finTwoBasis 1 a
  have hp_mem : p ∈ Submodule.span ℝ (Set.range finTwoBasis) := by
    simpa [p, Fin.sum_univ_two] using mem_span_sum_smul finTwoBasis ![s, -s]
  have hp_int : ∫ a, p a ^ 2 ∂finTwoUniformMeasure = 1 :=
    integral_sq_finTwo_unit_sum s (-s) hs_sq
  have hp_quad : quadInner w id p p = 0 := by
    simp [p, w, quadInner_apply, finTwoBasis]
  have hMZ := (hasWeakMZBounds_span_iff hΦ).mpr
    (⟨le_rfl, le_rfl⟩ : mzLowerConst w id finTwoBasis ≤ mzLowerConst w id finTwoBasis ∧
      mzUpperConst w id finTwoBasis ≤ mzUpperConst w id finTwoBasis)
  have hlow0 : mzLowerConst w id finTwoBasis = 0 := by
    have hle := hMZ.lower_le hp_mem
    rw [hp_int, hp_quad, mul_one] at hle
    exact le_antisymm hle (mzLowerConst_nonneg hw_nn id finTwoBasis)
  have hrel_ge : 1 ≤ mzRelConst w id finTwoBasis := by
    rw [mzRelConst_def, hlow0]
    exact le_max_of_le_left (by norm_num)
  have hnot_pd : ¬ (massMatrix w id finTwoBasis).PosDef := by
    rw [posDef_massMatrix_iff_mzLowerConst_pos, hlow0]; exact lt_irrefl 0
  have hnot_rel : ¬ HasWeakMZRelError w id finTwoUniformMeasure
      (Submodule.span ℝ (Set.range finTwoBasis)) (1 / 2) := by
    rw [hasWeakMZRelError_span_iff hΦ]; linarith
  exact ⟨hlow0, hnot_pd, hrel_ge, hnot_rel⟩

end Witnesses

end Quadrature

end
