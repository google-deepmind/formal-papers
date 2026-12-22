module

public import PaperLib.Analysis.Matrix.Isotropic.Defs
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDomain
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDeriv
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Vector and Matrix Monotonicity for Isotropic Matrix Functions

Birkhoff and Daleckii–Krein monotonicity equivalences for permutation-equivariant tuple maps
and real symmetric matrix functions on `Matrix.SymmFrobenius`:

1. **Vector and matrix monotonicity**: `Matrix.IsVectorMonotoneOn`,
   `Matrix.IsStrictlyVectorMonotoneOn`, `Matrix.IsMatrixMonotoneOn`,
   `Matrix.IsStrictlyMatrixMonotoneOn`, `Matrix.isMatrixMonotoneOn_spectralLift_iff`,
   `Matrix.isStrictlyMatrixMonotoneOn_spectralLift_iff`,
   `Matrix.IsStrictlyVectorMonotoneOn.pair_order_of_permEquivariant`,
   `Matrix.IsStrictlyMatrixMonotoneOn.eigDiag_pair_order`,
   `Matrix.IsStrictlyMatrixMonotoneOn.eigDiag_pair_order_of_specialOrthogonal`.
2. **Strong monotonicity and strong-to-strict**: `Matrix.IsStronglyVectorMonotoneOn`,
   `Matrix.IsStronglyMatrixMonotoneOn`, `Matrix.isPointwisePosDef_spectralLiftDerivCLM_iff`,
   `Matrix.strictlyMonotoneOn_of_hasFDerivAt_pos`,
   `Matrix.IsStronglyVectorMonotoneOn.isStrictlyVectorMonotoneOn`,
   `Matrix.IsStronglyMatrixMonotoneOn.pos_inner_sub`,
   `Matrix.IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn`,
   `Matrix.IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn_spectralLift`,
   `Matrix.isStronglyMatrixMonotoneOn_spectralLiftSymm_iff`.
3. **Witnesses**: `Matrix.fin_three_strongly_monotone_witness` and
   `Matrix.fin_three_strict_not_strongly_monotone_counterexample`.

## Main declarations

- `Matrix.IsVectorMonotoneOn`, `Matrix.IsStrictlyVectorMonotoneOn`,
  `Matrix.IsMatrixMonotoneOn`, `Matrix.IsStrictlyMatrixMonotoneOn`
- `Matrix.isMatrixMonotoneOn_spectralLift_iff`,
  `Matrix.isStrictlyMatrixMonotoneOn_spectralLift_iff`,
  `Matrix.IsStrictlyVectorMonotoneOn.pair_order_of_permEquivariant`,
  `Matrix.IsStrictlyMatrixMonotoneOn.eigDiag_pair_order`,
  `Matrix.IsStrictlyMatrixMonotoneOn.eigDiag_pair_order_of_specialOrthogonal`
- `Matrix.IsStronglyVectorMonotoneOn`, `Matrix.IsStronglyMatrixMonotoneOn`,
  `Matrix.isPointwisePosDef_spectralLiftDerivCLM_iff`,
  `Matrix.strictlyMonotoneOn_of_hasFDerivAt_pos`,
  `Matrix.IsStronglyVectorMonotoneOn.isStrictlyVectorMonotoneOn`,
  `Matrix.IsStronglyMatrixMonotoneOn.pos_inner_sub`,
  `Matrix.IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn`,
  `Matrix.IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn_spectralLift`,
  `Matrix.isStronglyMatrixMonotoneOn_spectralLiftSymm_iff`
- `Matrix.fin_three_strongly_monotone_witness`,
  `Matrix.fin_three_strict_not_strongly_monotone_counterexample`

## References

* Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel
  Ghiba, et al., *A constitutive condition for idealized isotropic Cauchy elasticity involving
  the logarithmic strain*, arXiv:2409.01811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Matrix

section Helpers

private lemma unitary_mul_transpose' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma unitary_transpose_conj_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) (D : Matrix ι ι ℝ) :
    Uᵀ * (U * D * Uᵀ) * U = D := by
  calc Uᵀ * (U * D * Uᵀ) * U = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [unitary_transpose_mul' hU, Matrix.one_mul, Matrix.mul_one]

private lemma unitary_conj_transpose_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) (D : Matrix ι ι ℝ) :
    U * (Uᵀ * D * U) * Uᵀ = D := by
  calc U * (Uᵀ * D * U) * Uᵀ = (U * Uᵀ) * D * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [unitary_mul_transpose' hU, Matrix.one_mul, Matrix.mul_one]

private lemma spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : let hH := isHermitian_iff_isSymm.mpr hA
    A = (hH.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (isHermitian_iff_isSymm.mpr hA).spectral_theorem

private lemma spectrum_diagonal_subset' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {S : Set ℝ} (hd : ∀ i, d i ∈ S) : spectrum ℝ (diagonal d) ⊆ S := by
  intro x hx; rw [_root_.spectrum_diagonal] at hx; rcases hx with ⟨i, rfl⟩; exact hd i

private lemma open_pi_univ {ι : Type*} [Finite ι] {S : Set ℝ} (hS : IsOpen S) :
    IsOpen {x : ι → ℝ | ∀ i, x i ∈ S} := by
  rw [show {x : ι → ℝ | ∀ i, x i ∈ S} = Set.univ.pi fun _ ↦ S by ext; simp]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ hS

private lemma comp_swap_eq {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {i j : ι} (h : d i = d j) :
    d ∘ Equiv.swap i j = d := funext fun k ↦ by
  simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

private def permReindexCLE {ι κ : Type*} (e : ι ≃ κ) : (κ → ℝ) ≃L[ℝ] (ι → ℝ) where
  toFun x := x ∘ e
  invFun y := y ∘ e.symm
  left_inv x := funext fun _ ↦ congrArg x (e.apply_symm_apply _)
  right_inv y := funext fun _ ↦ congrArg y (e.symm_apply_apply _)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (e i)
  continuous_invFun := continuous_pi fun j ↦ continuous_apply (e.symm j)

private lemma permCLE_fderiv {ι : Type*} [Finite ι] {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S) {d : ι → ℝ} (hd : ∀ k, d k ∈ S)
    (hf_diff : DifferentiableAt ℝ f d) (σ : Equiv.Perm ι) (v : ι → ℝ) :
    fderiv ℝ f (d ∘ σ) (v ∘ σ) = fderiv ℝ f d v ∘ σ := by
  let : Fintype ι := Fintype.ofFinite ι; let Pσ := permReindexCLE σ
  have heq : (f ∘ Pσ) =ᶠ[𝓝 d] (Pσ ∘ f) :=
    Filter.eventuallyEq_of_mem ((open_pi_univ hS).mem_nhds hd) fun x hx ↦ hf_eq σ x hx
  have hf_σ := heq.hasFDerivAt_iff.mpr (Pσ.toContinuousLinearMap.hasFDerivAt.comp d
    hf_diff.hasFDerivAt)
  have h1 := heq.symm.differentiableAt_iff.mp (Pσ.differentiableAt.comp d hf_diff)
  have h2 : f = (f ∘ Pσ) ∘ Pσ.symm := funext fun x ↦ by
    change f x = f (Pσ (Pσ.symm x)); rw [Pσ.apply_symm_apply]
  have hd_symm : Pσ.symm (d ∘ σ) = d := funext fun i ↦ congrArg d (σ.apply_symm_apply i)
  have hdiff_σ : DifferentiableAt ℝ f (Pσ d) := by
    rw [h2]; exact (hd_symm ▸ h1).comp (d ∘ σ) Pσ.symm.differentiableAt
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ L v)
    ((hdiff_σ.hasFDerivAt.comp d Pσ.toContinuousLinearMap.hasFDerivAt).unique hf_σ)

private lemma fderiv_swap_anti {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)}
    {S : Set ℝ} (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S) {d : ι → ℝ} (hd : ∀ k, d k ∈ S)
    (hf_diff : DifferentiableAt ℝ f d) {i j : ι} (hdij : d i = d j) :
    let v : ι → ℝ := Pi.single i 1 - Pi.single j 1
    fderiv ℝ f d v j = -fderiv ℝ f d v i ∧ ∀ k, k ≠ i → k ≠ j → fderiv ℝ f d v k = 0 := by
  intro v; by_cases hij : i = j
  · subst hij; simp [v]
  · let σ := Equiv.swap i j
    have hvσ : v ∘ σ = -v := funext fun k ↦ by
      simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, v, σ, Equiv.swap_apply_def,
        Pi.single_apply]; split_ifs <;> simp_all
    have heq := permCLE_fderiv hS hf_eq hd hf_diff σ v
    rw [comp_swap_eq hdij, hvσ, map_neg] at heq
    exact ⟨by have hi := congrFun heq i; simp [σ] at hi; linarith, fun k hki hkj ↦ by
      have hk := congrFun heq k; simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj] at hk; linarith⟩

private lemma sum_ite_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (c : ℝ) :
    (∑ i : ι, ∑ j : ι, if i = a ∧ j = b then c else 0) = c := by
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

end Helpers

/-! ### 1. Vector and Matrix Monotonicity -/

section MonotonicityDefs

/-- Monotonicity of `f : (ι → ℝ) → (ι → ℝ)` on `S`: `0 ≤ ∑ i, (f x i - f y i) * (x i - y i)`. -/
def IsVectorMonotoneOn {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (S : Set ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → 0 ≤ ∑ i, (f x i - f y i) * (x i - y i)

theorem isVectorMonotoneOn_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (S : Set ℝ) :
    IsVectorMonotoneOn f S = (∀ ⦃x y : ι → ℝ⦄,
      (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → 0 ≤ ∑ i, (f x i - f y i) * (x i - y i)) := rfl

@[simp, grind =] theorem isVectorMonotoneOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} : IsVectorMonotoneOn f S ↔ ∀ ⦃x y : ι → ℝ⦄,
      (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → 0 ≤ ∑ i, (f x i - f y i) * (x i - y i) := Iff.rfl

theorem IsVectorMonotoneOn.mono {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {S T : Set ℝ}
    (hST : S ⊆ T) (hf : IsVectorMonotoneOn f T) : IsVectorMonotoneOn f S :=
  fun _ _ hx hy ↦ hf (fun i ↦ hST (hx i)) (fun i ↦ hST (hy i))

/-- Strict monotonicity of `f : (ι → ℝ) → (ι → ℝ)` on `S`. -/
def IsStrictlyVectorMonotoneOn {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (S : Set ℝ) : Prop := ∀ ⦃x y : ι → ℝ⦄, (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → x ≠ y →
  0 < ∑ i, (f x i - f y i) * (x i - y i)

theorem isStrictlyVectorMonotoneOn_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (S : Set ℝ) : IsStrictlyVectorMonotoneOn f S = (∀ ⦃x y : ι → ℝ⦄, (∀ i, x i ∈ S) →
      (∀ i, y i ∈ S) → x ≠ y → 0 < ∑ i, (f x i - f y i) * (x i - y i)) := rfl

@[simp, grind =] theorem isStrictlyVectorMonotoneOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} : IsStrictlyVectorMonotoneOn f S ↔ ∀ ⦃x y : ι → ℝ⦄,
      (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → x ≠ y →
        0 < ∑ i, (f x i - f y i) * (x i - y i) := Iff.rfl

theorem IsStrictlyVectorMonotoneOn.mono {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    {S T : Set ℝ} (hST : S ⊆ T) (hf : IsStrictlyVectorMonotoneOn f T) :
    IsStrictlyVectorMonotoneOn f S :=
  fun _ _ hx hy hxy ↦ hf (fun i ↦ hST (hx i)) (fun i ↦ hST (hy i)) hxy

theorem IsStrictlyVectorMonotoneOn.isVectorMonotoneOn {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf : IsStrictlyVectorMonotoneOn f S) :
    IsVectorMonotoneOn f S := fun x y hx hy ↦ by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hf hx hy hxy).le

/-- Monotonicity of `Φ : Matrix ι ι ℝ → Matrix ι ι ℝ` on symmetric matrices with spectrum in `S`.
-/
def IsMatrixMonotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
    0 ≤ ((Φ A - Φ B)ᵀ * (A - B)).trace

theorem isMatrixMonotoneOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : IsMatrixMonotoneOn Φ S =
      (∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        0 ≤ ((Φ A - Φ B)ᵀ * (A - B)).trace) := rfl

@[simp, grind =] theorem isMatrixMonotoneOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} : IsMatrixMonotoneOn Φ S ↔
      ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        0 ≤ ((Φ A - Φ B)ᵀ * (A - B)).trace := Iff.rfl

theorem IsMatrixMonotoneOn.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hΦ : IsMatrixMonotoneOn Φ T) : IsMatrixMonotoneOn Φ S :=
  fun _ _ hA hB hsA hsB ↦ hΦ hA hB (hsA.trans hST) (hsB.trans hST)

open scoped Matrix.Norms.Frobenius in
theorem isMatrixMonotoneOn_iff_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} : IsMatrixMonotoneOn Φ S ↔
      ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        0 ≤ ⟪Φ A - Φ B, A - B⟫_ℝ := by
  simp only [isMatrixMonotoneOn_iff, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Strict monotonicity of `Φ : Matrix ι ι ℝ → Matrix ι ι ℝ` on symmetric matrices with
spectrum in `S`. -/
def IsStrictlyMatrixMonotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : Prop :=
  ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
    A ≠ B → 0 < ((Φ A - Φ B)ᵀ * (A - B)).trace

theorem isStrictlyMatrixMonotoneOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : IsStrictlyMatrixMonotoneOn Φ S =
      (∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        A ≠ B → 0 < ((Φ A - Φ B)ᵀ * (A - B)).trace) := rfl

@[simp, grind =] theorem isStrictlyMatrixMonotoneOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} : IsStrictlyMatrixMonotoneOn Φ S ↔
      ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        A ≠ B → 0 < ((Φ A - Φ B)ᵀ * (A - B)).trace := Iff.rfl

theorem IsStrictlyMatrixMonotoneOn.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hΦ : IsStrictlyMatrixMonotoneOn Φ T) : IsStrictlyMatrixMonotoneOn Φ S :=
  fun _ _ hA hB hsA hsB hne ↦ hΦ hA hB (hsA.trans hST) (hsB.trans hST) hne

theorem IsStrictlyMatrixMonotoneOn.isMatrixMonotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ : IsStrictlyMatrixMonotoneOn Φ S) :
    IsMatrixMonotoneOn Φ S := fun A B hA hB hsA hsB ↦ by
  by_cases hAB : A = B
  · subst hAB; simp
  · exact (hΦ hA hB hsA hsB hAB).le

open scoped Matrix.Norms.Frobenius in
theorem isStrictlyMatrixMonotoneOn_iff_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} : IsStrictlyMatrixMonotoneOn Φ S ↔
      ∀ ⦃A B : Matrix ι ι ℝ⦄, A.IsSymm → B.IsSymm → spectrum ℝ A ⊆ S → spectrum ℝ B ⊆ S →
        A ≠ B → 0 < ⟪Φ A - Φ B, A - B⟫_ℝ := by
  simp only [isStrictlyMatrixMonotoneOn_iff, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end MonotonicityDefs

section BirkhoffMonotonicity

private lemma trace_diagonal_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℝ) (a b : ι → ℝ) :
    ((U * diagonal a * Uᵀ) * (V * diagonal b * Vᵀ)).trace =
      ∑ i, ∑ j, ((Uᵀ * V) i j) ^ 2 * (a i * b j) := by
  let W := Uᵀ * V
  have htr : ((U * diagonal a * Uᵀ) * (V * diagonal b * Vᵀ)).trace =
      (diagonal a * W * diagonal b * Wᵀ).trace := by
    rw [show (U * diagonal a * Uᵀ) * (V * diagonal b * Vᵀ) =
        U * (diagonal a * W * diagonal b * Vᵀ) by simp only [W, Matrix.mul_assoc],
      trace_mul_comm, Matrix.mul_assoc _ Vᵀ U, show Vᵀ * U = Wᵀ by simp [W, transpose_mul]]
  rw [htr]; simp only [trace, diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply,
    mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change a i * W i j * b j * W i j = W i j ^ 2 * (a i * b j); ring

private lemma spectralLift_pairing_birkhoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf : IsPermEquivariantOn f S)
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hsA : spectrum ℝ A ⊆ S) (hsB : spectrum ℝ B ⊆ S) :
    let hHA := isHermitian_iff_isSymm.mpr hA; let hHB := isHermitian_iff_isSymm.mpr hB
    let W := (hHA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hHB.eigenvectorUnitary : Matrix ι ι ℝ)
    ∃ w : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ w σ) ∧
      (∀ i j, ∑ σ : Equiv.Perm ι, w σ * σ.permMatrix ℝ i j = W i j ^ 2) ∧
      ((spectralLift f A - spectralLift f B)ᵀ * (A - B)).trace =
        ∑ σ : Equiv.Perm ι, w σ * ∑ i, (f hHA.eigenvalues i - f (hHB.eigenvalues ∘ σ) i) *
          (hHA.eigenvalues i - (hHB.eigenvalues ∘ σ) i) := by
  intro hHA hHB W
  let U : Matrix ι ι ℝ := hHA.eigenvectorUnitary; let V : Matrix ι ι ℝ := hHB.eigenvectorUnitary
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ W i j ^ 2
  have hU := hHA.eigenvectorUnitary.property; have hV := hHB.eigenvectorUnitary.property
  have hW : W ∈ unitaryGroup ι ℝ :=
    Submonoid.mul_mem _ (transpose_mem_unitaryGroup_iff.mpr hU) hV
  have hM : M ∈ doublyStochastic ℝ ι := by
    rw [mem_doublyStochastic_iff_sum]; refine ⟨fun _ _ ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [M, Matrix.of_apply, Matrix.mul_apply, transpose_apply, one_apply_eq, ← sq] using
        congrFun (congrFun (unitary_mul_transpose' hW) i) i
    · simpa only [M, Matrix.of_apply, Matrix.mul_apply, transpose_apply, one_apply_eq, ← sq] using
        congrFun (congrFun (unitary_transpose_mul' hW) j) j
  obtain ⟨w, hw0, _, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hMij : ∀ i j, M i j = ∑ σ : Equiv.Perm ι, w σ * σ.permMatrix ℝ i j := fun i j ↦ by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using
      (congrFun (congrFun hsum i) j).symm
  have hA_eq := spectral_decomp hA; have hB_eq := spectral_decomp hB
  have hΦA := spectralLift_eq_orthogonal_conj hf hU hA_eq
    fun i ↦ hsA (hHA.eigenvalues_mem_spectrum_real i)
  have hΦB := spectralLift_eq_orthogonal_conj hf hV hB_eq
    fun i ↦ hsB (hHB.eigenvalues_mem_spectrum_real i)
  have htr_same : ∀ {Q : Matrix ι ι ℝ} (_hQ : Q ∈ unitaryGroup ι ℝ) (a b : ι → ℝ),
      ((Q * diagonal a * Qᵀ) * (Q * diagonal b * Qᵀ)).trace = ∑ i, a i * b i := fun hQ a b ↦ by
    rw [trace_diagonal_conj_mul, unitary_transpose_mul' hQ]; simp [Matrix.one_apply]
  have hAA : (spectralLift f A * A).trace =
      ∑ i, ∑ j, M i j * (f hHA.eigenvalues i * hHA.eigenvalues i) := by
    rw [congrArg₂ (· * ·) hΦA hA_eq, htr_same hU]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hM i, one_mul]
  have hBB : (spectralLift f B * B).trace =
      ∑ i, ∑ j, M i j * (f hHB.eigenvalues j * hHB.eigenvalues j) := by
    rw [congrArg₂ (· * ·) hΦB hB_eq, htr_same hV, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hM j, one_mul]
  have hAB : (spectralLift f A * B).trace =
      ∑ i, ∑ j, M i j * (f hHA.eigenvalues i * hHB.eigenvalues j) := by
    rw [congrArg₂ (· * ·) hΦA hB_eq, trace_diagonal_conj_mul]; rfl
  have hBA : (spectralLift f B * A).trace =
      ∑ i, ∑ j, M i j * (f hHB.eigenvalues j * hHA.eigenvalues i) := by
    rw [congrArg₂ (· * ·) hΦB hA_eq, trace_diagonal_conj_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Vᵀ * U) j i = W i j by simp [W, U, V, Matrix.mul_apply, mul_comm]]; rfl
  have htr : ((spectralLift f A - spectralLift f B)ᵀ * (A - B)).trace =
      ∑ i, ∑ j, M i j * ((f hHA.eigenvalues i - f hHB.eigenvalues j) *
        (hHA.eigenvalues i - hHB.eigenvalues j)) := by
    rw [transpose_sub, (isSymm_spectralLift f A).eq, (isSymm_spectralLift f B).eq, sub_mul,
      mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, hAA, hBB, hAB, hBA]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨w, hw0, fun i j ↦ (hMij i j).symm, ?_⟩; rw [htr]
  have hswap : ∀ i : ι, (∑ j : ι, M i j * ((f hHA.eigenvalues i - f hHB.eigenvalues j) *
      (hHA.eigenvalues i - hHB.eigenvalues j))) = ∑ σ : Equiv.Perm ι, w σ * ∑ j : ι,
      σ.permMatrix ℝ i j * ((f hHA.eigenvalues i - f hHB.eigenvalues j) *
        (hHA.eigenvalues i - hHB.eigenvalues j)) := fun i ↦ by
    simp_rw [hMij i, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp_rw [mul_assoc, Finset.mul_sum]
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hperm : ∀ j : ι, σ.permMatrix ℝ i j = if σ i = j then (1 : ℝ) else 0 := fun j ↦ by
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  simp only [hperm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hf σ hHB.eigenvalues fun j ↦ hsB (hHB.eigenvalues_mem_spectrum_real j)]; rfl

/-- **Birkhoff characterization of matrix monotonicity**: `spectralLift f` is matrix monotone on
`S` iff `f` is vector monotone on `S`. -/
theorem isMatrixMonotoneOn_spectralLift_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf : IsPermEquivariantOn f S) :
    IsMatrixMonotoneOn (spectralLift f) S ↔ IsVectorMonotoneOn f S := by
  refine ⟨fun hmat x y hx hy ↦ ?_, fun hvec A B hA hB hsA hsB ↦ ?_⟩
  · have htr := hmat (isSymm_diagonal x) (isSymm_diagonal y)
      (spectrum_diagonal_subset' hx) (spectrum_diagonal_subset' hy)
    rw [spectralLift_diagonal hf hx, spectralLift_diagonal hf hy] at htr
    simpa only [diagonal_sub, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal] using htr
  · obtain ⟨w, hw0, _, htr⟩ := spectralLift_pairing_birkhoff hf hA hB hsA hsB
    rw [htr]; exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hw0 σ) (hvec
      (fun i ↦ hsA ((isHermitian_iff_isSymm.mpr hA).eigenvalues_mem_spectrum_real i))
      (fun i ↦ hsB ((isHermitian_iff_isSymm.mpr hB).eigenvalues_mem_spectrum_real (σ i))))

/-- **Birkhoff characterization of strict matrix monotonicity**: `spectralLift f` is strictly
matrix monotone on `S` iff `f` is strictly vector monotone on `S`. -/
theorem isStrictlyMatrixMonotoneOn_spectralLift_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf : IsPermEquivariantOn f S) :
    IsStrictlyMatrixMonotoneOn (spectralLift f) S ↔ IsStrictlyVectorMonotoneOn f S := by
  refine ⟨fun hmat x y hx hy hxy ↦ ?_, fun hvec A B hA hB hsA hsB hAB ↦ ?_⟩
  · have htr := hmat (isSymm_diagonal x) (isSymm_diagonal y)
      (spectrum_diagonal_subset' hx) (spectrum_diagonal_subset' hy)
      (fun h ↦ hxy (funext (diagonal_eq_diagonal_iff.mp h)))
    rw [spectralLift_diagonal hf hx, spectralLift_diagonal hf hy] at htr
    simpa only [diagonal_sub, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal] using htr
  · obtain ⟨w, hw0, hM, htr⟩ := spectralLift_pairing_birkhoff hf hA hB hsA hsB; rw [htr]
    let hHA := isHermitian_iff_isSymm.mpr hA; let hHB := isHermitian_iff_isSymm.mpr hB
    let lam := hHA.eigenvalues; let mu := hHB.eigenvalues
    let U : Matrix ι ι ℝ := hHA.eigenvectorUnitary; let V : Matrix ι ι ℝ := hHB.eigenvectorUnitary
    let W := Uᵀ * V
    have hterm0 : ∀ σ : Equiv.Perm ι, 0 ≤ w σ * ∑ i,
        (f lam i - f (mu ∘ σ) i) * (lam i - (mu ∘ σ) i) := fun σ ↦ mul_nonneg (hw0 σ)
      (hvec.isVectorMonotoneOn (fun i ↦ hsA (hHA.eigenvalues_mem_spectrum_real i))
        (fun i ↦ hsB (hHB.eigenvalues_mem_spectrum_real (σ i))))
    refine lt_of_le_of_ne (Finset.sum_nonneg fun σ _ ↦ hterm0 σ) fun hzero ↦ hAB ?_
    have heq0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ hterm0 σ).mp hzero.symm
    have hlam_perm : ∀ σ : Equiv.Perm ι, w σ ≠ 0 → lam = mu ∘ σ := fun σ hσ ↦ by
      have hm := (mul_eq_zero.mp (heq0 σ (Finset.mem_univ σ))).resolve_left hσ
      by_contra hne
      exact (hvec (fun i ↦ hsA (hHA.eigenvalues_mem_spectrum_real i))
        (fun i ↦ hsB (hHB.eigenvalues_mem_spectrum_real (σ i))) hne).ne' hm
    have hcomm : diagonal lam * W = W * diagonal mu := by
      ext i j; simp only [diagonal_mul, mul_diagonal]
      by_cases hWij : W i j = 0
      · simp [hWij]
      · have hsq_pos : 0 < W i j ^ 2 := sq_pos_of_ne_zero hWij; rw [← hM i j] at hsq_pos
        have hex : ∃ σ ∈ Finset.univ, w σ * σ.permMatrix ℝ i j ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero hall] at hsq_pos; exact lt_irrefl 0 hsq_pos
        obtain ⟨σ, _, hσ⟩ := hex
        have hij : σ i = j := by
          by_contra hne; exact right_ne_zero_of_mul hσ
            (by simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne])
        have hlam_ij : lam i = mu j := by
          have := congrFun (hlam_perm σ (left_ne_zero_of_mul hσ)) i; simpa [hij] using this
        rw [hlam_ij, mul_comm]
    calc A = U * diagonal lam * Uᵀ := spectral_decomp hA
      _ = U * (diagonal lam * W) * Vᵀ := by
            rw [← Matrix.mul_one (Uᵀ), ← unitary_mul_transpose' hHB.eigenvectorUnitary.property]
            simp only [W, V, Matrix.mul_assoc]
      _ = U * (W * diagonal mu) * Vᵀ := by rw [hcomm]
      _ = B := by
            simp only [W, Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᵀ,
              unitary_mul_transpose' hHA.eigenvectorUnitary.property, Matrix.one_mul,
              ← Matrix.mul_assoc]
            exact (spectral_decomp hB).symm

/-- Pairwise coordinate ordering for strictly vector monotone permutation-equivariant maps. -/
theorem IsStrictlyVectorMonotoneOn.pair_order_of_permEquivariant {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf_mono : IsStrictlyVectorMonotoneOn f S)
    (hf_eq : IsPermEquivariantOn f S) {x : ι → ℝ} (hx : ∀ k, x k ∈ S) {i j : ι}
    (hxy : x i ≠ x j) : 0 < (f x i - f x j) * (x i - x j) := by
  classical
  let σ := Equiv.swap i j; have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
  have hpos := hf_mono (y := x ∘ σ) hx (fun k ↦ hx (σ k)) fun h ↦
    hxy (by simpa [σ] using congrFun h i)
  rw [hf_eq σ x hx] at hpos
  have hsum : ∑ k : ι, (f x k - (f x ∘ σ) k) * (x k - (x ∘ σ) k) =
      2 * ((f x i - f x j) * (x i - x j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (f x k - (f x ∘ σ) k) * (x k - (x ∘ σ) k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hkj := Finset.ne_of_mem_erase hk
      have hki := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
      simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [hrest, add_zero]; simp only [Function.comp_apply, σ, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; ring
  rw [hsum] at hpos; linarith

private lemma eigDiag_pair_order_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ_mono : IsStrictlyMatrixMonotoneOn Φ S)
    (hperm : IsPermEquivariantOn (eigDiag Φ) S)
    (hrep : ∀ ⦃A : Matrix ι ι ℝ⦄, A.IsSymm → spectrum ℝ A ⊆ S → Φ A = spectralLift (eigDiag Φ) A)
    {d : ι → ℝ} (hd : ∀ k, d k ∈ S) {i j : ι} (hdij : d i ≠ d j) :
    0 < (eigDiag Φ d i - eigDiag Φ d j) * (d i - d j) :=
  ((isStrictlyMatrixMonotoneOn_spectralLift_iff hperm).mp fun _ _ hA hB hsA hsB hAB ↦ by
    rw [← hrep hA hsA, ← hrep hB hsB]; exact hΦ_mono hA hB hsA hsB hAB
  ).pair_order_of_permEquivariant hperm hd hdij

/-- Pairwise eigenvalue ordering for strictly matrix monotone orthogonally equivariant maps. -/
theorem IsStrictlyMatrixMonotoneOn.eigDiag_pair_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ_mono : IsStrictlyMatrixMonotoneOn Φ S)
    (hΦ_eq : IsOrthogonalEquivariantOn Φ S) {d : ι → ℝ} (hd : ∀ k, d k ∈ S) {i j : ι}
    (hdij : d i ≠ d j) : 0 < (eigDiag Φ d i - eigDiag Φ d j) * (d i - d j) :=
  eigDiag_pair_order_aux hΦ_mono (isPermEquivariantOn_eigDiag_of_orthogonal hΦ_eq)
    (fun _ hA hsA ↦ eq_spectralLift_of_isOrthogonalEquivariantOn hΦ_eq hA hsA) hd hdij

/-- Pairwise eigenvalue ordering for strictly matrix monotone `SO(ι)`-equivariant maps when
`3 ≤ Fintype.card ι`. -/
theorem IsStrictlyMatrixMonotoneOn.eigDiag_pair_order_of_specialOrthogonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι)
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ_mono : IsStrictlyMatrixMonotoneOn Φ S)
    (hΦ_eq : IsSpecialOrthogonalEquivariantOn Φ S) {d : ι → ℝ} (hd : ∀ k, d k ∈ S) {i j : ι}
    (hdij : d i ≠ d j) : 0 < (eigDiag Φ d i - eigDiag Φ d j) * (d i - d j) :=
  eigDiag_pair_order_aux hΦ_mono (isPermEquivariantOn_eigDiag_of_specialOrthogonal hΦ_eq)
    (fun _ hA hsA ↦ eq_spectralLift_of_isSpecialOrthogonalEquivariantOn hcard hΦ_eq hA hsA)
    hd hdij

end BirkhoffMonotonicity

/-! ### 2. Strong Monotonicity Equivalence and Strong-to-Strict Implication -/

section StrongMonotonicity

/-- Strong vector monotonicity of `f : (ι → ℝ) → (ι → ℝ)` on `S`. -/
def IsStronglyVectorMonotoneOn {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (S : Set ℝ) : Prop :=
  (∀ x : ι → ℝ, (∀ i, x i ∈ S) → DifferentiableAt ℝ f x) ∧
    ∀ x : ι → ℝ, (∀ i, x i ∈ S) → ∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, fderiv ℝ f x v i * v i

theorem isStronglyVectorMonotoneOn_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (S : Set ℝ) : IsStronglyVectorMonotoneOn f S =
      ((∀ x : ι → ℝ, (∀ i, x i ∈ S) → DifferentiableAt ℝ f x) ∧
        ∀ x : ι → ℝ, (∀ i, x i ∈ S) → ∀ v : ι → ℝ, v ≠ 0 →
          0 < ∑ i, fderiv ℝ f x v i * v i) := rfl

@[simp, grind =] theorem isStronglyVectorMonotoneOn_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} : IsStronglyVectorMonotoneOn f S ↔
      (∀ x : ι → ℝ, (∀ i, x i ∈ S) → DifferentiableAt ℝ f x) ∧
        ∀ x : ι → ℝ, (∀ i, x i ∈ S) → ∀ v : ι → ℝ, v ≠ 0 →
          0 < ∑ i, fderiv ℝ f x v i * v i := Iff.rfl

theorem IsStronglyVectorMonotoneOn.mono {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    {S T : Set ℝ} (hST : S ⊆ T) (hf : IsStronglyVectorMonotoneOn f T) :
    IsStronglyVectorMonotoneOn f S :=
  ⟨fun x hx ↦ hf.1 x fun i ↦ hST (hx i), fun x hx v hv ↦ hf.2 x (fun i ↦ hST (hx i)) v hv⟩

/-- Strong matrix monotonicity of `Φ : SymmFrobenius ι → SymmFrobenius ι` on `S`. -/
def IsStronglyMatrixMonotoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : SymmFrobenius ι → SymmFrobenius ι) (S : Set ℝ) : Prop :=
  (∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ Φ A) ∧
    ∀ A ∈ spectralDomain ι S, ∀ H : SymmFrobenius ι, H ≠ 0 → 0 < ⟪fderiv ℝ Φ A H, H⟫_ℝ

theorem isStronglyMatrixMonotoneOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : SymmFrobenius ι → SymmFrobenius ι) (S : Set ℝ) : IsStronglyMatrixMonotoneOn Φ S =
      ((∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ Φ A) ∧
        ∀ A ∈ spectralDomain ι S, ∀ H : SymmFrobenius ι, H ≠ 0 →
          0 < ⟪fderiv ℝ Φ A H, H⟫_ℝ) := rfl

@[simp, grind =] theorem isStronglyMatrixMonotoneOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : SymmFrobenius ι → SymmFrobenius ι} {S : Set ℝ} : IsStronglyMatrixMonotoneOn Φ S ↔
      (∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ Φ A) ∧
        ∀ A ∈ spectralDomain ι S, ∀ H : SymmFrobenius ι, H ≠ 0 →
          0 < ⟪fderiv ℝ Φ A H, H⟫_ℝ := Iff.rfl

theorem IsStronglyMatrixMonotoneOn.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : SymmFrobenius ι → SymmFrobenius ι} {S T : Set ℝ} (hST : S ⊆ T)
    (hΦ : IsStronglyMatrixMonotoneOn Φ T) : IsStronglyMatrixMonotoneOn Φ S :=
  ⟨fun A hA ↦ hΦ.1 A (fun _ hx ↦ hST (hA hx)),
    fun A hA H hH ↦ hΦ.2 A (fun _ hx ↦ hST (hA hx)) H hH⟩

/-- **Pointwise positive-definiteness of the Daleckii–Krein derivative**. -/
theorem isPointwisePosDef_spectralLiftDerivCLM_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S)
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) {d : ι → ℝ} (hd : ∀ k, d k ∈ S)
    (hf_diff : DifferentiableAt ℝ f d) :
    (∀ H : SymmFrobenius ι, H ≠ 0 → 0 < ⟪spectralLiftDerivCLM f U d H, H⟫_ℝ) ↔
      (∀ v : ι → ℝ, v ≠ 0 → 0 < ∑ i, fderiv ℝ f d v i * v i) ∧
        ∀ i j, i ≠ j → 0 < spectralDividedDiff f d i j := by
  refine ⟨fun hpos ↦ ⟨fun v hv ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hv_pos, hdiff_pos⟩ H hH ↦ ?_⟩
  · let H := SymmFrobenius.ofIsSymm (U * diagonal v * Uᵀ) ((isSymm_diagonal v).conjOrthogonal U)
    have hM : Uᵀ * H.toMatrix * U = diagonal v := unitary_transpose_conj_cancel hU (diagonal v)
    have hH : H ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      have hm : diagonal v = 0 := by rw [← hM, h0]; simp
      simpa using congrFun (congrFun hm i) i)
    have hin := hpos H hH
    rw [inner_spectralLiftDerivCLM f U d H, hM] at hin
    have hoff : ∑ i, ∑ j, (if i = j then 0 else
        spectralDividedDiff f d i j * (diagonal v i j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        split_ifs with hab <;> simp [hab]
    simpa [hoff] using hin
  · let H := SymmFrobenius.ofIsSymm (U * (SymmFrobenius.symmSingle i j).toMatrix * Uᵀ)
      ((SymmFrobenius.symmSingle i j).isSymm_toMatrix.conjOrthogonal U)
    have hM : Uᵀ * H.toMatrix * U = (SymmFrobenius.symmSingle i j).toMatrix :=
      unitary_transpose_conj_cancel hU _
    have hH : H ≠ 0 := fun h0 ↦ SymmFrobenius.symmSingle_ne_zero i j
      (SymmFrobenius.toMatrix_injective (by rw [← hM, h0]; simp))
    have hin := hpos H hH; rw [inner_spectralLiftDerivCLM f U d H, hM] at hin
    have hdiag0 : (fun r ↦ (SymmFrobenius.symmSingle i j).toMatrix r r) = 0 := by
      ext r; by_cases hri : r = i <;> simp [SymmFrobenius.toMatrix_symmSingle_apply, hri, hij]
    have hterm : ∀ a b : ι, (if a = b then (0 : ℝ) else spectralDividedDiff f d a b *
        ((SymmFrobenius.symmSingle i j).toMatrix a b) ^ 2) =
        (if a = i ∧ b = j then spectralDividedDiff f d i j else 0) +
        (if a = j ∧ b = i then spectralDividedDiff f d j i else 0) := fun a b ↦ by
      rw [SymmFrobenius.toMatrix_symmSingle_apply]
      by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> by_cases haj : a = j <;>
          simp [hai, haj, hij, hij.symm]
      · by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩; simp [hij.symm]
          · simp [hab, h1, h2]
    have hsum_off : ∑ a, ∑ b, (if a = b then (0 : ℝ) else spectralDividedDiff f d a b *
        ((SymmFrobenius.symmSingle i j).toMatrix a b) ^ 2) = 2 * spectralDividedDiff f d i j := by
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_pair,
        spectralDividedDiff_symm hS hf_eq hd hf_diff j i]; ring
    rw [hdiag0, map_zero, hsum_off] at hin
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hin; linarith
  · rw [inner_spectralLiftDerivCLM f U d H]; let M := Uᵀ * H.toMatrix * U
    have hM_ne : M ≠ 0 := fun h0 ↦ hH (SymmFrobenius.toMatrix_injective (by
      rw [← unitary_conj_transpose_cancel hU H.toMatrix, show Uᵀ * H.toMatrix * U = M from rfl,
        h0]; simp))
    have hdiag_nonneg : 0 ≤ ∑ i, fderiv ℝ f d (fun r ↦ M r r) i * M i i := by
      by_cases hmd : (fun r ↦ M r r) = 0
      · rw [hmd]; simp
      · exact (hv_pos _ hmd).le
    have hterm_nonneg : ∀ i j : ι, 0 ≤ if i = j then (0 : ℝ) else
        spectralDividedDiff f d i j * (M i j) ^ 2 := fun i j ↦ by
      split_ifs with hij
      · exact le_rfl
      · exact mul_nonneg (hdiff_pos i j hij).le (sq_nonneg _)
    by_cases hmd : (fun r ↦ M r r) = 0
    · obtain ⟨i₀, j₀, hij₀, hMij₀⟩ : ∃ i j : ι, i ≠ j ∧ M i j ≠ 0 := by
        by_contra hall; push Not at hall; apply hM_ne; ext i j
        by_cases hij : i = j <;> [exact hij ▸ congrFun hmd i; exact hall i j hij]
      have hterm_pos : 0 < spectralDividedDiff f d i₀ j₀ * (M i₀ j₀) ^ 2 :=
        mul_pos (hdiff_pos i₀ j₀ hij₀) (sq_pos_of_ne_zero hMij₀)
      have hle_row : spectralDividedDiff f d i₀ j₀ * (M i₀ j₀) ^ 2 ≤
          ∑ j, if i₀ = j then (0 : ℝ) else spectralDividedDiff f d i₀ j * (M i₀ j) ^ 2 := by
        simpa [hij₀] using Finset.single_le_sum
          (f := fun j ↦ if i₀ = j then (0 : ℝ) else spectralDividedDiff f d i₀ j * (M i₀ j) ^ 2)
          (fun j _ ↦ hterm_nonneg i₀ j) (Finset.mem_univ j₀)
      have hle_all : (∑ j, if i₀ = j then (0 : ℝ) else
          spectralDividedDiff f d i₀ j * (M i₀ j) ^ 2) ≤
          ∑ i, ∑ j, if i = j then (0 : ℝ) else spectralDividedDiff f d i j * (M i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun i ↦ ∑ j, if i = j then (0 : ℝ) else spectralDividedDiff f d i j * (M i j) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j) (Finset.mem_univ i₀)
      exact add_pos_of_nonneg_of_pos hdiag_nonneg (hterm_pos.trans_le (hle_row.trans hle_all))
    · exact add_pos_of_pos_of_nonneg (hv_pos _ hmd)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j)

/-- **General mean-value monotonicity on convex sets**: if `U` is convex in a real inner product
space `E`, `Φ : E → E` is differentiable on `U`, and `⟪fderiv ℝ Φ x h, h⟫_ℝ > 0` for all `x ∈ U`
and `h ≠ 0`, then `0 < ⟪Φ x - Φ y, x - y⟫_ℝ` for distinct `x, y ∈ U`. -/
theorem strictlyMonotoneOn_of_hasFDerivAt_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Set E} (hU_conv : Convex ℝ U)
    {Φ : E → E} (hΦ_diff : ∀ x ∈ U, DifferentiableAt ℝ Φ x)
    (hΦ_pos : ∀ x ∈ U, ∀ h : E, h ≠ 0 → 0 < ⟪fderiv ℝ Φ x h, h⟫_ℝ) :
    ∀ ⦃x y : E⦄, x ∈ U → y ∈ U → x ≠ y → 0 < ⟪Φ x - Φ y, x - y⟫_ℝ := by
  intro x y hx hy hxy; let h := x - y; have hh : h ≠ 0 := sub_ne_zero.mpr hxy
  let φ : ℝ → ℝ := fun t ↦ ⟪Φ (y + t • h), h⟫_ℝ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y + t • h ∈ U := fun t ht ↦ by
    rw [show y + t • h = (1 - t) • y + t • x by simp only [h, smul_sub, sub_smul, one_smul]; abel]
    exact hU_conv hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪fderiv ℝ Φ (y + t • h) h, h⟫_ℝ) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • h) h t := by
      simpa using (hasDerivAt_const t y).fun_add ((hasDerivAt_id t).smul_const h)
    simpa only [φ, Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt t
        ((hΦ_diff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hline)
  have hmono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hΦ_pos _ (hseg t (interior_subset ht)) h hh)
  have hlt := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_lt_one
  simp only [φ, zero_smul, add_zero, one_smul, show y + h = x by simp [h]] at hlt
  simpa only [inner_sub_left, sub_pos] using hlt

/-- Every strongly vector monotone map on a convex set `S ⊆ ℝ` is strictly vector monotone on
`S`. -/
theorem IsStronglyVectorMonotoneOn.isStrictlyVectorMonotoneOn {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS_conv : Convex ℝ S)
    (hf : IsStronglyVectorMonotoneOn f S) : IsStrictlyVectorMonotoneOn f S := by
  intro x y hx hy hxy
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let U : Set (EuclideanSpace ℝ ι) := {u | ∀ i, u.ofLp i ∈ S}
  have hU_conv : Convex ℝ U := fun u hu v hv a b ha hb hab i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hS_conv (hu i) (hv i) ha hb hab
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun u ↦ e.symm (f (e u))
  have hF_diff : ∀ u ∈ U, DifferentiableAt ℝ F u := fun u hu ↦
    e.symm.differentiableAt.comp _ ((hf.1 (e u) hu).comp u e.differentiableAt)
  have hF_pos : ∀ u ∈ U, ∀ h : EuclideanSpace ℝ ι, h ≠ 0 → 0 < ⟪fderiv ℝ F u h, h⟫_ℝ :=
    fun u hu h hh ↦ by
      have hcomp := e.symm.hasFDerivAt.comp u ((hf.1 (e u) hu).hasFDerivAt.comp u e.hasFDerivAt)
      change 0 < ⟪fderiv ℝ (⇑e.symm ∘ f ∘ ⇑e) u h, h⟫_ℝ
      rw [hcomp.fderiv]
      change 0 < ⟪e.symm (fderiv ℝ f (e u) (e h)), h⟫_ℝ
      have hin : ⟪e.symm (fderiv ℝ f (e u) (e h)), h⟫_ℝ =
          ∑ i, fderiv ℝ f (e u) (e h) i * (e h) i := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [e, RCLike.inner_apply, mul_comm]
      rw [hin]; exact hf.2 (e u) hu (e h) fun h0 ↦ hh (e.injective (h0.trans e.map_zero.symm))
  have hmono := strictlyMonotoneOn_of_hasFDerivAt_pos hU_conv hF_diff hF_pos
    (x := e.symm x) (y := e.symm y) hx hy (fun h0 ↦ hxy (e.symm.injective h0))
  have hres : ⟪F (e.symm x) - F (e.symm y), e.symm x - e.symm y⟫_ℝ =
      ∑ i, (f x i - f y i) * (x i - y i) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F, ContinuousLinearEquiv.apply_symm_apply]
    change (x i - y i) * (f x i - f y i) = _; ring
  rw [← hres]; exact hmono

/-- Inner-product strict monotonicity for strongly monotone maps on `Matrix.SymmFrobenius ι`. -/
theorem IsStronglyMatrixMonotoneOn.pos_inner_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : SymmFrobenius ι → SymmFrobenius ι} {S : Set ℝ}
    (hS_conv : Convex ℝ S) (hΦ : IsStronglyMatrixMonotoneOn Φ S)
    {A B : SymmFrobenius ι} (hA : A ∈ spectralDomain ι S) (hB : B ∈ spectralDomain ι S)
    (hAB : A ≠ B) : 0 < ⟪Φ A - Φ B, A - B⟫_ℝ := by
  exact strictlyMonotoneOn_of_hasFDerivAt_pos (E := SymmFrobenius ι) (U := spectralDomain ι S)
    (convex_spectralDomain hS_conv) hΦ.1 hΦ.2 hA hB hAB

/-- Every strongly matrix monotone lift of a symmetry-preserving matrix map `Φ_mat` on a convex
set `S` is strictly matrix monotone on `S`. -/
theorem IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Φ_symm : SymmFrobenius ι → SymmFrobenius ι}
    {Φ_mat : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hS_conv : Convex ℝ S) (hΦ : IsStronglyMatrixMonotoneOn Φ_symm S)
    (hcompat : ∀ A ∈ spectralDomain ι S, (Φ_symm A).toMatrix = Φ_mat A.toMatrix) :
    IsStrictlyMatrixMonotoneOn Φ_mat S := by
  intro A B hA hB hsA hsB hAB
  let As := SymmFrobenius.ofIsSymm A hA; let Bs := SymmFrobenius.ofIsSymm B hB
  have hAs : As ∈ spectralDomain ι S := hsA; have hBs : Bs ∈ spectralDomain ι S := hsB
  have hin := hΦ.pos_inner_sub hS_conv hAs hBs
    (fun h ↦ hAB (congrArg SymmFrobenius.toMatrix h))
  have hFA := hcompat As hAs; have hFB := hcompat Bs hBs
  have hsymm_mat : (Φ_mat A - Φ_mat B).IsSymm := by
    rw [show A = As.toMatrix from rfl, show B = Bs.toMatrix from rfl, ← hFA, ← hFB, ← map_sub]
    exact (Φ_symm As - Φ_symm Bs).isSymm_toMatrix
  rw [SymmFrobenius.inner_eq_trace_mul, map_sub, map_sub, hFA, hFB,
    SymmFrobenius.toMatrix_ofIsSymm, SymmFrobenius.toMatrix_ofIsSymm] at hin
  rwa [hsymm_mat.eq]

/-- A strongly matrix monotone `Matrix.spectralLiftSymm f` induces a strictly matrix monotone
`Matrix.spectralLift f`. -/
theorem IsStronglyMatrixMonotoneOn.isStrictlyMatrixMonotoneOn_spectralLift {ι : Type*}
    [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hS_conv : Convex ℝ S)
    (hf : IsStronglyMatrixMonotoneOn (spectralLiftSymm f) S) :
    IsStrictlyMatrixMonotoneOn (spectralLift f) S :=
  hf.isStrictlyMatrixMonotoneOn hS_conv fun _ _ ↦ rfl

/-- **Strong monotonicity equivalence for isotropic matrix functions**: for `S ⊆ ℝ` open and
convex and `f : (ι → ℝ) → (ι → ℝ)` permutation-equivariant and $C^1$ on `S^ι`,
`Matrix.spectralLiftSymm f` is strongly matrix monotone on `S` iff `f` is strongly vector
monotone on `S`. -/
theorem isStronglyMatrixMonotoneOn_spectralLiftSymm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hf_equiv : IsPermEquivariantOn f S) (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S}) :
    IsStronglyMatrixMonotoneOn (spectralLiftSymm f) S ↔ IsStronglyVectorMonotoneOn f S := by
  have hf_diff : ∀ x : ι → ℝ, (∀ i, x i ∈ S) → DifferentiableAt ℝ f x := fun x hx ↦
    (hf_c1.differentiableOn (by simp) x hx).differentiableAt ((open_pi_univ hS_open).mem_nhds hx)
  refine ⟨fun hmat ↦ ⟨hf_diff, fun x hx v hv ↦ ?_⟩,
      fun hvec ↦ ⟨fun A hA ↦ ?_, fun A hA H hH ↦ ?_⟩⟩
  · let D := SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x)
    have hD_eq : D.toMatrix = (1 : Matrix ι ι ℝ) * diagonal x * (1 : Matrix ι ι ℝ)ᵀ := by
      simp [D]
    have hfd := fderiv_spectralLiftSymm hS_open hS_conv hf_equiv hf_c1
      (OneMemClass.one_mem _) hD_eq hx
    have hpos : ∀ H : SymmFrobenius ι, H ≠ 0 →
        0 < ⟪spectralLiftDerivCLM f 1 x H, H⟫_ℝ := fun H hH ↦ by
      rw [← hfd]; exact hmat.2 D (spectrum_diagonal_subset' hx) H hH
    exact ((isPointwisePosDef_spectralLiftDerivCLM_iff hS_open hf_equiv
      (OneMemClass.one_mem _) hx (hf_diff x hx)).mp hpos).1 v hv
  · exact (hasFDerivAt_spectralLiftSymm hS_open hS_conv hf_equiv hf_c1
      A.isHermitian_toMatrix.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix)
      (mem_spectralDomain_iff_eigenvalues.mp hA)).differentiableAt
  · let hA' := A.isHermitian_toMatrix; let d := hA'.eigenvalues
    have hd : ∀ i, d i ∈ S := mem_spectralDomain_iff_eigenvalues.mp hA
    rw [fderiv_spectralLiftSymm hS_open hS_conv hf_equiv hf_c1 hA'.eigenvectorUnitary.property
      (spectral_decomp A.isSymm_toMatrix) hd]
    refine (isPointwisePosDef_spectralLiftDerivCLM_iff hS_open hf_equiv
      hA'.eigenvectorUnitary.property hd (hf_diff d hd)).mpr ⟨hvec.2 d hd, fun i j hij ↦ ?_⟩ H hH
    by_cases hdij : d i = d j
    · let v : ι → ℝ := Pi.single i 1 - Pi.single j 1
      have hv_pos := hvec.2 d hd v fun h0 ↦ by have hi := congrFun h0 i; simp [v, hij] at hi
      obtain ⟨hfd_j, _⟩ := fderiv_swap_anti hS_open hf_equiv hd (hf_diff d hd) hdij
      have hsum : ∑ k : ι, fderiv ℝ f d v k * v k = fderiv ℝ f d v i - fderiv ℝ f d v j := by
        simp only [v, Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, hfd_j, show fderiv ℝ f d v i - -fderiv ℝ f d v i =
        2 * spectralDividedDiff f d i j by
          rw [spectralDividedDiff_of_eq f hdij]; simp only [v, map_sub, Pi.sub_apply]; ring]
        at hv_pos
      linarith
    · have hpair :=
        (hvec.isStrictlyVectorMonotoneOn hS_conv).pair_order_of_permEquivariant
          hf_equiv hd hdij
      rw [spectralDividedDiff_of_ne f hdij, show (f d i - f d j) / (d i - d j) =
        ((f d i - f d j) * (d i - d j)) / (d i - d j) ^ 2 by field_simp [sub_ne_zero.mpr hdij]]
      exact div_pos hpair (sq_pos_of_ne_zero (sub_ne_zero.mpr hdij))

end StrongMonotonicity

/-! ### 3. Non-Vacuity and Sharpness Witnesses (`Fin 3`) -/

section Witnesses

/-- Non-vacuity witness on `Fin 3`: `f x i = (x i)^3 + x i + ∑ j, x j` is
permutation-equivariant and $C^1$, strongly vector monotone on `ℝ`, and its spectral lift is
both strongly and strictly matrix monotone on `ℝ`. -/
theorem fin_three_strongly_monotone_witness :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ x i ^ 3 + x i + ∑ j : Fin 3, x j
    IsPermEquivariantOn f Set.univ ∧ IsStronglyVectorMonotoneOn f Set.univ ∧
      IsStronglyMatrixMonotoneOn (spectralLiftSymm f) Set.univ ∧
      IsStrictlyMatrixMonotoneOn (spectralLift f) Set.univ ∧
      spectralLift f (diagonal ![1, 2, 0]) ≠ diagonal ![1, 2, 0] := by
  intro f
  have hf_eq : IsPermEquivariantOn f Set.univ := fun σ x _ ↦ by
    ext i; simp only [f, Function.comp_apply, Fintype.sum_equiv σ _ (fun j ↦ x j) fun _ ↦ rfl]
  have hf_deriv : ∀ x : Fin 3 → ℝ,
      HasFDerivAt f (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (3 * x i ^ 2 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i +
          ∑ j : Fin 3, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x := by
    intro x; refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x i ^ 2 + 1) (x i) := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_two] using
        (hasDerivAt_pow 3 (x i)).fun_add (hasDerivAt_id' (x i))
    have hcomp1 :
        HasFDerivAt (fun y : Fin 3 → ℝ ↦ y i ^ 3 + y i)
          ((3 * x i ^ 2 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) x := by
      change HasFDerivAt ((fun t : ℝ ↦ t ^ 3 + t) ∘
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)) _ x
      refine (h1.comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt).congr_fderiv ?_
      ext h; simp [smul_eq_mul, mul_comm]
    have hsum : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ∑ j : Fin 3, y j)
        (∑ j : Fin 3, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    exact hcomp1.fun_add hsum
  have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun i ↦
    (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).pow 3).add
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i)).add
      (ContDiff.sum fun j _ ↦ contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j)
  have hf_strong : IsStronglyVectorMonotoneOn f Set.univ := by
    refine ⟨fun x _ ↦ (hf_deriv x).differentiableAt, fun x _ v hv ↦ ?_⟩
    rw [(hf_deriv x).fderiv]
    have hsum_eq :
        ∑ i : Fin 3,
          (ContinuousLinearMap.pi (fun k : Fin 3 ↦
            (3 * x k ^ 2 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k +
              ∑ j : Fin 3, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) v i) *
            v i =
          (∑ i : Fin 3, (3 * x i ^ 2 + 1) * v i ^ 2) + (∑ i : Fin 3, v i) ^ 2 := by
      simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hsum_eq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact add_pos_of_pos_of_nonneg ((mul_pos (by positivity) (sq_pos_of_ne_zero hi₀)).trans_le
      (Finset.single_le_sum (f := fun i : Fin 3 ↦ (3 * x i ^ 2 + 1) * v i ^ 2)
        (fun i _ ↦ by positivity) (Finset.mem_univ i₀))) (sq_nonneg _)
  have hm_strong := (isStronglyMatrixMonotoneOn_spectralLiftSymm_iff isOpen_univ convex_univ hf_eq
    hf_cd.contDiffOn).mpr hf_strong
  refine ⟨hf_eq, hf_strong, hm_strong,
    hm_strong.isStrictlyMatrixMonotoneOn_spectralLift convex_univ, ?_⟩
  rw [spectralLift_diagonal hf_eq fun _ ↦ Set.mem_univ _]
  intro h; have h00 := congrFun (congrFun h 0) 0
  simp [f, Fin.sum_univ_three] at h00; norm_num at h00

/-- Sharpness counterexample on `Fin 3`: `f x i = (x i)^3` is strictly matrix monotone on `ℝ`
via `spectralLift`, yet not strongly vector monotone since its differential vanishes at `0`. -/
theorem fin_three_strict_not_strongly_monotone_counterexample :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ x i ^ 3
    IsPermEquivariantOn f Set.univ ∧ IsStrictlyVectorMonotoneOn f Set.univ ∧
      IsStrictlyMatrixMonotoneOn (spectralLift f) Set.univ ∧
      ¬ IsStronglyVectorMonotoneOn f Set.univ := by
  intro f
  have hf_eq : IsPermEquivariantOn f Set.univ := fun _ _ _ ↦ by ext i; rfl
  have hf_strict : IsStrictlyVectorMonotoneOn f Set.univ := by
    intro x y _ _ hxy
    have hterm : ∀ i : Fin 3, (f x i - f y i) * (x i - y i) =
        (1 / 2 : ℝ) * (x i - y i) ^ 2 * ((x i + y i) ^ 2 + x i ^ 2 + y i ^ 2) :=
      fun i ↦ by simp only [f]; ring
    simp_rw [hterm]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    have hsum : 0 < (x i₀ + y i₀) ^ 2 + x i₀ ^ 2 + y i₀ ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x i₀ = 0 := sq_eq_zero_iff.mp <| by
        nlinarith [sq_nonneg (x i₀ + y i₀), sq_nonneg (x i₀), sq_nonneg (y i₀)]
      have hy0 : y i₀ = 0 := sq_eq_zero_iff.mp <| by
        nlinarith [sq_nonneg (x i₀ + y i₀), sq_nonneg (x i₀), sq_nonneg (y i₀)]
      exact hi₀ (hx0.trans hy0.symm)
    have hpos_i₀ : 0 < (1 / 2 : ℝ) * (x i₀ - y i₀) ^ 2 *
        ((x i₀ + y i₀) ^ 2 + x i₀ ^ 2 + y i₀ ^ 2) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))) hsum
    exact hpos_i₀.trans_le (Finset.single_le_sum (f := fun i : Fin 3 ↦
      (1 / 2 : ℝ) * (x i - y i) ^ 2 * ((x i + y i) ^ 2 + x i ^ 2 + y i ^ 2))
      (fun i _ ↦ by positivity) (Finset.mem_univ i₀))
  refine ⟨hf_eq, hf_strict, (isStrictlyMatrixMonotoneOn_spectralLift_iff hf_eq).mpr hf_strict,
    fun hstrong ↦ ?_⟩
  have hf0 : HasFDerivAt f
      (ContinuousLinearMap.pi fun _ : Fin 3 ↦ (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) 0 := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    refine (h1.comp_hasFDerivAt 0
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt).congr_fderiv ?_
    ext; simp
  have hpos := hstrong.2 0 (fun _ ↦ Set.mem_univ _) (fun _ ↦ 1) (fun h ↦ by
    have := congrFun h 0; norm_num at this)
  rw [hf0.fderiv] at hpos; simp at hpos

end Witnesses

end Matrix
