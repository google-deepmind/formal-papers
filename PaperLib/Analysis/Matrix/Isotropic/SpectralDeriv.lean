module

public import PaperLib.Analysis.Matrix.Isotropic.Defs
public import PaperLib.Analysis.Matrix.Isotropic.SpectralDomain
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Matrix.Isotropic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Calculus.ContDiff.Star

/-!
# Daleckii–Krein Fréchet Derivative and C¹ Regularity of Spectral Lifts

Fréchet differentiability, the exact Daleckii–Krein directional derivative formula, and
$C^1$ regularity on `Matrix.spectralDomain ι S` for `Matrix.spectralLiftSymm f` whenever `f` is
permutation-equivariant and $C^1$ on `S^ι` for an open convex set `S ⊆ ℝ`:

1. **Spectral divided differences and derivative operator**: `Matrix.spectralDividedDiff`,
   `Matrix.spectralDividedDiff_symm`, `Matrix.spectralLiftDerivCLM`,
   `Matrix.toMatrix_spectralLiftDerivCLM`, and `Matrix.inner_spectralLiftDerivCLM`.
2. **Daleckii–Krein Fréchet derivative and $C^1$ regularity**:
   `Matrix.hasFDerivAt_spectralLiftSymm`, `Matrix.fderiv_spectralLiftSymm`, and
   `Matrix.contDiffOn_spectralLiftSymm`, proved via $S_n$-equivariant multivariate Bernstein $C^1$
   approximation, the fundamental theorem of $S_n$-equivariant polynomials, Givens rotations, and
   uniform convergence of derivatives.

## Main declarations

- `Matrix.spectralDividedDiff`, `Matrix.spectralDividedDiff_def`,
  `Matrix.spectralDividedDiff_of_ne`, `Matrix.spectralDividedDiff_of_eq`,
  `Matrix.spectralDividedDiff_self`, `Matrix.spectralDividedDiff_symm`
- `Matrix.spectralLiftDerivCLM`, `Matrix.toMatrix_spectralLiftDerivCLM`,
  `Matrix.inner_spectralLiftDerivCLM`
- `Matrix.hasFDerivAt_spectralLiftSymm`, `Matrix.fderiv_spectralLiftSymm`,
  `Matrix.contDiffOn_spectralLiftSymm`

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

private lemma spectrum_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    spectrum ℝ (Q * A * Qᵀ) = spectrum ℝ A := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨Q, hQ⟩) (a := A)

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

private lemma diagonal_add' {ι : Type*} [DecidableEq ι] (u v : ι → ℝ) :
    diagonal (u + v) = diagonal u + diagonal v := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma diagonal_smul' {ι : Type*} [DecidableEq ι] (r : ℝ) (v : ι → ℝ) :
    diagonal (r • v) = r • diagonal v := by
  ext i j; by_cases hij : i = j <;> simp [hij]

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

private noncomputable def piToSymmFrob (ι : Type*) [Fintype ι] :
    (ι → ι → ℝ) →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ SymmFrobenius.ofIsSymm
        ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) (by
          ext i j; simp [Function.swap]; ring)
      map_add' := fun M N ↦ by ext i j; simp [Function.swap]; ring
      map_smul' := fun r M ↦ by ext i j; simp [Function.swap]; ring }

private lemma piToSymmFrob_toMatrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    piToSymmFrob ι (fun i j ↦ A i j) = SymmFrobenius.ofIsSymm A hA := by
  ext i j
  change ((1 / 2 : ℝ) • (Matrix.of (fun i j ↦ A i j) +
    (Matrix.of (fun i j ↦ A i j))ᵀ)) i j = A i j
  simp [hA.apply j i]; ring

end Helpers

/-! ### 1. Spectral Divided Differences and Daleckii–Krein Operator -/

section DividedDiffAndDerivCLM

/-- Spectral divided difference `f^{[1]}(d)_{ij}` for the Daleckii–Krein derivative formula. -/
noncomputable def spectralDividedDiff {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (i j : ι) : ℝ :=
  if d i = d j then fderiv ℝ f d (Pi.single i 1) i - fderiv ℝ f d (Pi.single j 1) i
  else (f d i - f d j) / (d i - d j)

theorem spectralDividedDiff_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (i j : ι) : spectralDividedDiff f d i j =
      if d i = d j then fderiv ℝ f d (Pi.single i 1) i - fderiv ℝ f d (Pi.single j 1) i
      else (f d i - f d j) / (d i - d j) := rfl

theorem spectralDividedDiff_of_ne {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) {d : ι → ℝ} {i j : ι} (h : d i ≠ d j) :
    spectralDividedDiff f d i j = (f d i - f d j) / (d i - d j) := by
  simp [spectralDividedDiff_def, h]

theorem spectralDividedDiff_of_eq {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) {d : ι → ℝ} {i j : ι} (h : d i = d j) :
    spectralDividedDiff f d i j =
      fderiv ℝ f d (Pi.single i 1) i - fderiv ℝ f d (Pi.single j 1) i := by
  simp [spectralDividedDiff_def, h]

@[simp] theorem spectralDividedDiff_self {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (i : ι) : spectralDividedDiff f d i i = 0 := by
  simp [spectralDividedDiff_def]

/-- Symmetry `spectralDividedDiff f d i j = spectralDividedDiff f d j i` for equivariant maps. -/
theorem spectralDividedDiff_symm {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S)
    {d : ι → ℝ} (hd : ∀ k, d k ∈ S) (hf_diff : DifferentiableAt ℝ f d) (i j : ι) :
    spectralDividedDiff f d i j = spectralDividedDiff f d j i := by
  by_cases hij : d i = d j
  · rw [spectralDividedDiff_of_eq f hij, spectralDividedDiff_of_eq f hij.symm]
    let σ := Equiv.swap i j
    have hp (a b : ι) : (Pi.single a (1 : ℝ)) ∘ Equiv.swap a b = Pi.single b 1 :=
      funext fun k ↦ by
        simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def]; split_ifs <;>
          simp_all
    have h1 : fderiv ℝ f d (Pi.single i (1 : ℝ)) i = fderiv ℝ f d (Pi.single j 1) j := by
      have heq := congrFun (permCLE_fderiv hS hf_eq hd hf_diff σ (Pi.single j 1)) i
      rw [comp_swap_eq hij, show (Pi.single j (1 : ℝ)) ∘ σ = Pi.single i 1 by
        simpa [Equiv.swap_comm] using hp j i] at heq; simpa [σ] using heq
    have h2 : fderiv ℝ f d (Pi.single j (1 : ℝ)) i = fderiv ℝ f d (Pi.single i 1) j := by
      have heq := congrFun (permCLE_fderiv hS hf_eq hd hf_diff σ (Pi.single i 1)) i
      rw [comp_swap_eq hij, hp i j] at heq; simpa [σ] using heq
    rw [h1, h2]
  · rw [spectralDividedDiff_of_ne f hij, spectralDividedDiff_of_ne f (Ne.symm hij),
      ← neg_sub (f d j), ← neg_sub (d j), neg_div_neg_eq]

private noncomputable def spectralLiftDerivRaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (U : Matrix ι ι ℝ) (d : ι → ℝ) (H : SymmFrobenius ι) :
    Matrix ι ι ℝ :=
  let M := Uᵀ * H.toMatrix * U
  U * (diagonal (fderiv ℝ f d (Matrix.diag M)) +
    Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j) * Uᵀ

/-- Daleckii–Krein Fréchet derivative candidate `SymmFrobenius ι →L[ℝ] SymmFrobenius ι` for
`Matrix.spectralLiftSymm f` at `U * diagonal d * Uᵀ`, symmetrized into `SymmFrobenius ι`. -/
noncomputable def spectralLiftDerivCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (U : Matrix ι ι ℝ) (d : ι → ℝ) :
    SymmFrobenius ι →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        let M := Uᵀ * H.toMatrix * U
        let L := U * (diagonal (fderiv ℝ f d (Matrix.diag M)) +
          Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j) * Uᵀ
        SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (L + Lᵀ))
          (by ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring)
      map_add' := fun H₁ H₂ ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_add, Matrix.mul_add, Matrix.add_mul,
          transpose_add]
        have hdiag : diagonal (fderiv ℝ f d (Matrix.diag (Uᵀ * H₁.toMatrix * U +
            Uᵀ * H₂.toMatrix * U))) = diagonal (fderiv ℝ f d (Matrix.diag (Uᵀ * H₁.toMatrix * U))) +
            diagonal (fderiv ℝ f d (Matrix.diag (Uᵀ * H₂.toMatrix * U))) := by
          rw [show Matrix.diag (Uᵀ * H₁.toMatrix * U + Uᵀ * H₂.toMatrix * U) =
              Matrix.diag (Uᵀ * H₁.toMatrix * U) + Matrix.diag (Uᵀ * H₂.toMatrix * U) from rfl,
            map_add, diagonal_add']
        have hoff : (Matrix.of fun i j ↦ spectralDividedDiff f d i j *
            (Uᵀ * H₁.toMatrix * U + Uᵀ * H₂.toMatrix * U) i j) =
            (Matrix.of fun i j ↦ spectralDividedDiff f d i j * (Uᵀ * H₁.toMatrix * U) i j) +
            (Matrix.of fun i j ↦ spectralDividedDiff f d i j * (Uᵀ * H₂.toMatrix * U) i j) := by
          ext i j; simp [mul_add]
        rw [hdiag, hoff]
        simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, Matrix.mul_assoc]
        ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
      map_smul' := fun r H ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_smul, RingHom.id_apply, Matrix.mul_smul,
          Matrix.smul_mul]
        have hdiag : diagonal (fderiv ℝ f d (Matrix.diag (r • (Uᵀ * H.toMatrix * U)))) =
            r • diagonal (fderiv ℝ f d (Matrix.diag (Uᵀ * H.toMatrix * U))) := by
          rw [show Matrix.diag (r • (Uᵀ * H.toMatrix * U)) = r • Matrix.diag (Uᵀ * H.toMatrix * U)
            from rfl, map_smul, diagonal_smul']
        have hoff : (Matrix.of fun i j ↦ spectralDividedDiff f d i j *
            (r • (Uᵀ * H.toMatrix * U)) i j) =
            r • (Matrix.of fun i j ↦ spectralDividedDiff f d i j * (Uᵀ * H.toMatrix * U) i j) := by
          ext i j; simp [smul_eq_mul]; ring
        rw [hdiag, hoff, ← smul_add, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
        ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring) }

private lemma toMatrix_spectralLiftDerivCLM_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (U : Matrix ι ι ℝ) (d : ι → ℝ) (H : SymmFrobenius ι) :
    (spectralLiftDerivCLM f U d H).toMatrix =
      (1 / 2 : ℝ) • (spectralLiftDerivRaw f U d H + (spectralLiftDerivRaw f U d H)ᵀ) := rfl

/-- Explicit matrix formula for `Matrix.spectralLiftDerivCLM` for permutation-equivariant `f`. -/
theorem toMatrix_spectralLiftDerivCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S)
    {d : ι → ℝ} (hd : ∀ k, d k ∈ S) (hf_diff : DifferentiableAt ℝ f d)
    (U : Matrix ι ι ℝ) (H : SymmFrobenius ι) :
    let M := Uᵀ * H.toMatrix * U
    (spectralLiftDerivCLM f U d H).toMatrix =
      U * (diagonal (fderiv ℝ f d (Matrix.diag M)) +
        Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j) * Uᵀ := by
  intro M
  have hO : (Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j)ᵀ =
      Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j := by
    ext i j; simp only [transpose_apply, Matrix.of_apply]
    have hMji : M j i = M i j := congrFun (congrFun (H.isSymm_toMatrix.conjOrthogonal Uᵀ).eq i) j
    rw [spectralDividedDiff_symm hS hf_eq hd hf_diff j i, hMji]
  have hsymm : (spectralLiftDerivRaw f U d H).IsSymm := by
    dsimp only [spectralLiftDerivRaw]; rw [IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, transpose_add, diagonal_transpose, hO]
    dsimp only [M]; simp only [Matrix.mul_assoc]
  rw [toMatrix_spectralLiftDerivCLM_symm, hsymm.eq, ← two_smul ℝ, smul_smul]; norm_num; rfl

/-- Exact quadratic-form formula for `Matrix.spectralLiftDerivCLM`. -/
theorem inner_spectralLiftDerivCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (U : Matrix ι ι ℝ)
    (d : ι → ℝ) (H : SymmFrobenius ι) :
    let M := Uᵀ * H.toMatrix * U
    ⟪spectralLiftDerivCLM f U d H, H⟫_ℝ =
      (∑ i, fderiv ℝ f d (fun r ↦ M r r) i * M i i) +
        ∑ i, ∑ j, if i = j then 0 else spectralDividedDiff f d i j * (M i j) ^ 2 := by
  intro M
  have htr : ⟪spectralLiftDerivCLM f U d H, H⟫_ℝ =
      (spectralLiftDerivRaw f U d H * H.toMatrix).trace := by
    rw [SymmFrobenius.inner_eq_trace_mul, toMatrix_spectralLiftDerivCLM_symm,
      Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add]
    have ht : ((spectralLiftDerivRaw f U d H)ᵀ * H.toMatrix).trace =
        (spectralLiftDerivRaw f U d H * H.toMatrix).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, H.transpose_toMatrix,
        trace_mul_comm]
    rw [ht, smul_eq_mul]; ring
  rw [htr, spectralLiftDerivRaw]
  let X := diagonal (fderiv ℝ f d (Matrix.diag M)) +
    Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j
  have hcyc : (U * X * Uᵀ * H.toMatrix).trace = (X * M).trace := by
    calc (U * X * Uᵀ * H.toMatrix).trace
        = (U * (X * (Uᵀ * H.toMatrix))).trace := by simp only [Matrix.mul_assoc]
      _ = (X * (Uᵀ * H.toMatrix) * U).trace := trace_mul_comm _ _
      _ = (X * M).trace := by simp only [M, Matrix.mul_assoc]
  change (U * X * Uᵀ * H.toMatrix).trace = _
  rw [hcyc, add_mul, trace_add]; congr 1
  · simp [trace, diag_apply, Matrix.mul_apply, diagonal_apply]; rfl
  · have hMs : ∀ i j, M j i = M i j := fun i j ↦
      congrFun (congrFun (H.isSymm_toMatrix.conjOrthogonal Uᵀ).eq i) j
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hMs i j, sq, mul_assoc]

end DividedDiffAndDerivCLM

/-! ### 2. Polynomial Smoothness, Givens Rotations, and Fréchet Differentiation -/

section PolySmoothAndGivens

private noncomputable def symmConjCLM {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) :
    SymmFrobenius ι →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ SymmFrobenius.ofIsSymm (U * H.toMatrix * Uᵀ)
        (H.isSymm_toMatrix.conjOrthogonal U)
      map_add' := fun _ _ ↦ by ext i j; simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by ext i j; simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }

@[simp] private lemma toMatrix_symmConjCLM {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ)
    (H : SymmFrobenius ι) : (symmConjCLM U H).toMatrix = U * H.toMatrix * Uᵀ := rfl

private noncomputable def diagConjCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ SymmFrobenius.ofIsSymm (Q * diagonal v * Qᵀ)
        ((isSymm_diagonal v).conjOrthogonal Q)
      map_add' := fun u v ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_add]
        rw [diagonal_add', Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r v ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_smul, RingHom.id_apply]
        rw [diagonal_smul', Matrix.mul_smul, Matrix.smul_mul]) }

@[simp] private lemma toMatrix_diagConjCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (v : ι → ℝ) : (diagConjCLM Q v).toMatrix = Q * diagonal v * Qᵀ := rfl

private lemma hasFDerivAt_spectralLiftSymm_conj_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS : IsOpen S) (hf_eq : IsPermEquivariantOn f S)
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) {d : ι → ℝ} (hd : ∀ k, d k ∈ S)
    (hdiag : HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f 1 d)
      (SymmFrobenius.ofIsSymm (diagonal d) (isSymm_diagonal d))) :
    HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f U d)
      (SymmFrobenius.ofIsSymm (U * diagonal d * Uᵀ)
        ((isSymm_diagonal d).conjOrthogonal U)) := by
  let A := SymmFrobenius.ofIsSymm (U * diagonal d * Uᵀ) ((isSymm_diagonal d).conjOrthogonal U)
  let D := SymmFrobenius.ofIsSymm (diagonal d) (isSymm_diagonal d)
  have hUT : Uᵀ ∈ unitaryGroup ι ℝ := transpose_mem_unitaryGroup_iff.mpr hU
  have hA_mem : A ∈ spectralDomain ι S := by
    rw [mem_spectralDomain, SymmFrobenius.toMatrix_ofIsSymm, spectrum_conj_orthogonal hU]
    exact spectrum_diagonal_subset' hd
  have hconj_eq : spectralLiftSymm f =ᶠ[𝓝 A]
      fun X ↦ symmConjCLM U (spectralLiftSymm f (symmConjCLM Uᵀ X)) := by
    refine Filter.eventuallyEq_of_mem ((isOpen_spectralDomain hS).mem_nhds hA_mem) fun X hX ↦ ?_
    ext i j
    have hspecX' : spectrum ℝ (symmConjCLM Uᵀ X).toMatrix ⊆ S := by
      simpa only [toMatrix_symmConjCLM, transpose_transpose] using
        (spectrum_conj_orthogonal hUT).symm ▸ hX
    have hlift := spectralLift_conj_orthogonal hf_eq hU (symmConjCLM Uᵀ X).isSymm_toMatrix hspecX'
    have hXX : U * (symmConjCLM Uᵀ X).toMatrix * Uᵀ = X.toMatrix := by
      simpa [toMatrix_symmConjCLM] using unitary_conj_transpose_cancel hU X.toMatrix
    rw [hXX] at hlift; simpa [toMatrix_symmConjCLM] using congrFun (congrFun hlift i) j
  have hUT_A : symmConjCLM Uᵀ A = D := by
    ext i j; simpa [A, D, toMatrix_symmConjCLM] using
      congrFun (congrFun (unitary_transpose_conj_cancel hU (diagonal d)) i) j
  have hdiag' : HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f 1 d)
      (symmConjCLM Uᵀ A) := by rwa [hUT_A]
  have hcomp := (symmConjCLM U).hasFDerivAt.comp A (hdiag'.comp A (symmConjCLM Uᵀ).hasFDerivAt)
  refine (hconj_eq.hasFDerivAt_iff.mpr hcomp).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro H; apply SymmFrobenius.toMatrix_injective
  simp only [ContinuousLinearMap.comp_apply, toMatrix_symmConjCLM,
    toMatrix_spectralLiftDerivCLM_symm]
  have hrawU : spectralLiftDerivRaw f U d H =
      U * spectralLiftDerivRaw f 1 d (symmConjCLM Uᵀ H) * Uᵀ := by
    simp only [spectralLiftDerivRaw, toMatrix_symmConjCLM, transpose_one, one_mul, mul_one,
      transpose_transpose, Matrix.mul_assoc]
  rw [hrawU, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; noncomm_ring

section FrobPolyBridge

open scoped Matrix.Norms.Frobenius

private lemma contDiff_spectralLiftSymm_of_mvPolynomial {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℝ)
    (hp : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), MvPolynomial.rename σ (p i) = p (σ i)) :
    ContDiff ℝ ⊤ (spectralLiftSymm (fun x i ↦ MvPolynomial.eval x (p i))) := by
  obtain ⟨q, hq⟩ := exists_coeff_esymm_of_permEquivariant hp
  let toSA : SymmFrobenius (Fin n) →ₗᵢ[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun A ↦ ⟨A.toMatrix, selfAdjoint.mem_iff.mpr
        (isHermitian_iff_isSelfAdjoint.mp A.isHermitian_toMatrix)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun A ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        change ‖A.toMatrix‖ ^ 2 = ‖A‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          SymmFrobenius.norm_sq_eq_sum_sq]; simp only [sq]) }
  let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpoly : ContDiff ℝ ⊤ (fun A : SymmFrobenius (Fin n) ↦ fun i j ↦
      (∑ k : Fin n, (MvPolynomial.eval (fun r : Fin n ↦
        eigenEsymm A.toMatrix A.isHermitian_toMatrix ((r : ℕ) + 1)) (q k)) •
          (A.toMatrix ^ (k : ℕ))) i j) :=
    e.contDiff.comp ((contDiff_eval_esymm_matrixPow_frobenius q).comp toSA.contDiff)
  have heq : (piToSymmFrob (Fin n) ∘ fun A : SymmFrobenius (Fin n) ↦ fun i j ↦
      (∑ k : Fin n, (MvPolynomial.eval (fun r : Fin n ↦
        eigenEsymm A.toMatrix A.isHermitian_toMatrix ((r : ℕ) + 1)) (q k)) •
          (A.toMatrix ^ (k : ℕ))) i j) =
      spectralLiftSymm (fun x i ↦ MvPolynomial.eval x (p i)) := by
    funext A
    have hsum_symm : (∑ k : Fin n, (MvPolynomial.eval (fun r : Fin n ↦
        eigenEsymm A.toMatrix A.isHermitian_toMatrix ((r : ℕ) + 1)) (q k)) •
          (A.toMatrix ^ (k : ℕ))).IsSymm := by
      rw [IsSymm, transpose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [transpose_smul, transpose_pow, A.transpose_toMatrix]
    rw [Function.comp_apply, piToSymmFrob_toMatrix _ hsum_symm]; ext i j
    rw [SymmFrobenius.toMatrix_ofIsSymm, toMatrix_spectralLiftSymm,
      spectralLift_eq_orthogonal_conj (f := fun x i ↦ MvPolynomial.eval x (p i)) (S := Set.univ)
        (fun σ x _ ↦ by ext r; simp [← MvPolynomial.eval_rename, hp σ r])
        A.isHermitian_toMatrix.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix)
        fun _ ↦ Set.mem_univ _]
    let hA := A.isHermitian_toMatrix; let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let d := hA.eigenvalues
    have heval_esymm : ∀ r : Fin n, eigenEsymm A.toMatrix hA ((r : ℕ) + 1) =
        MvPolynomial.eval d (MvPolynomial.esymm (Fin n) ℝ ((r : ℕ) + 1)) := fun r ↦ by
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
        eigenEsymm_def]
    have hdiag : diagonal (fun r ↦ MvPolynomial.eval d (p r)) =
        ∑ k : Fin n, (MvPolynomial.eval (fun r : Fin n ↦
          eigenEsymm A.toMatrix hA ((r : ℕ) + 1)) (q k)) • (diagonal d ^ (k : ℕ)) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp only [diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          diagonal_pow]
        rw [hq a, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_pow, MvPolynomial.eval_X]; congr 1
        rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          MvPolynomial.aeval_eq_eval]
        exact congrArg (fun x ↦ MvPolynomial.eval x (q k)) (funext fun r ↦ (heval_esymm r).symm)
      · simp [hab, diagonal_pow, Matrix.sum_apply, Matrix.smul_apply]
    have hconj : U * diagonal (fun r ↦ MvPolynomial.eval d (p r)) * Uᵀ =
        ∑ k : Fin n, (MvPolynomial.eval (fun r : Fin n ↦
          eigenEsymm A.toMatrix hA ((r : ℕ) + 1)) (q k)) • (A.toMatrix ^ (k : ℕ)) := by
      rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      have hA_eq : A.toMatrix = U * diagonal d * Uᵀ := spectral_decomp A.isSymm_toMatrix
      induction (k : ℕ) with
      | zero =>
        rw [pow_zero, pow_zero, Matrix.mul_one,
          unitary_mul_transpose' hA.eigenvectorUnitary.property]
      | succ m ih =>
        calc U * diagonal d ^ (m + 1) * Uᵀ
            = U * (diagonal d ^ m * diagonal d) * Uᵀ := by rw [pow_succ]
          _ = U * (diagonal d ^ m * (1 * diagonal d)) * Uᵀ := by rw [Matrix.one_mul]
          _ = U * (diagonal d ^ m * ((Uᵀ * U) * diagonal d)) * Uᵀ := by
              rw [unitary_transpose_mul' hA.eigenvectorUnitary.property]
          _ = (U * diagonal d ^ m * Uᵀ) * (U * diagonal d * Uᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = A.toMatrix ^ (m + 1) := by rw [ih, ← hA_eq, pow_succ]
    rw [hconj]
  rw [← heq]; exact (piToSymmFrob (Fin n)).contDiff.comp hpoly

end FrobPolyBridge

private lemma sum_ite_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (c : ℝ) :
    (∑ i : ι, ∑ j : ι, if i = a ∧ j = b then c else 0) = c := by
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

private lemma symmFrobenius_span_symmSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SymmFrobenius ι) :
    H = (∑ i : ι, H.toMatrix i i • SymmFrobenius.symmSingle i i) +
      (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι,
        if i = j then 0 else H.toMatrix i j • SymmFrobenius.symmSingle i j := by
  ext a b; simp only [map_add, map_smul, map_sum, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  have hdiag : (∑ i : ι, H.toMatrix i i * (SymmFrobenius.symmSingle i i).toMatrix a b) =
      if a = b then H.toMatrix a a else 0 := by
    simp_rw [SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab; simp [Finset.sum_ite_eq']
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by by_cases hia : i = a <;> simp [hia, hab]
  have hoff : (∑ i : ι, ∑ j : ι, (if i = j then (0 : SymmFrobenius ι) else
      H.toMatrix i j • SymmFrobenius.symmSingle i j).toMatrix a b) =
      if a = b then 0 else 2 * H.toMatrix a b := by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, map_smul, Matrix.smul_apply, smul_eq_mul,
          SymmFrobenius.toMatrix_symmSingle_apply]
        have h0 : ¬(a = i ∧ a = j) ∧ ¬(a = j ∧ a = i) :=
          ⟨fun h ↦ hij (h.1.symm.trans h.2), fun h ↦ hij (h.2.symm.trans h.1)⟩
        simp [h0.1, h0.2]
    · simp only [hab, ↓reduceIte]
      have hm : ∀ i j : ι, (if i = j then (0 : SymmFrobenius ι) else
          H.toMatrix i j • SymmFrobenius.symmSingle i j).toMatrix a b =
          (if i = a ∧ j = b then H.toMatrix a b else 0) +
          (if i = b ∧ j = a then H.toMatrix a b else 0) := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          have h1 : ¬(i = a ∧ i = b) := fun h ↦ hab (h.1.symm.trans h.2)
          have h2 : ¬(i = b ∧ i = a) := fun h ↦ hab (h.2.symm.trans h.1)
          simp [h1, h2]
        · simp only [hij, ↓reduceIte, map_smul, Matrix.smul_apply, smul_eq_mul,
            SymmFrobenius.toMatrix_symmSingle_apply]
          by_cases h1 : i = a ∧ j = b
          · simp [h1.1, h1.2, hab, Ne.symm hab]
          · by_cases h2 : i = b ∧ j = a
            · simp [h2.1, h2.2, hab, Ne.symm hab, H.toMatrix_apply_comm]
            · have h1' : ¬(a = i ∧ b = j) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
              have h2' : ¬(a = j ∧ b = i) := fun h ↦ h2 ⟨h.2.symm, h.1.symm⟩
              simp [h1, h2, h1', h2']
      simp_rw [hm, Finset.sum_add_distrib, sum_ite_pair]; ring
  rw [hdiag, hoff]; by_cases hab : a = b <;> simp [hab]

private noncomputable def givensP {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ :=
  Matrix.single i i 1 + Matrix.single j j 1

private noncomputable def givensJ {ι : Type*} [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ :=
  Matrix.single j i 1 - Matrix.single i j 1

private noncomputable def givensRot {ι : Type*} [DecidableEq ι] (i j : ι) (θ : ℝ) :
    Matrix ι ι ℝ := 1 + (Real.cos θ - 1) • givensP i j + Real.sin θ • givensJ i j

private lemma single_mul_diag' {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (d : ι → ℝ) :
    Matrix.single i j (1 : ℝ) * diagonal d = d j • Matrix.single i j 1 := by
  ext r c; simp only [Matrix.mul_apply, Matrix.single_apply, diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx]) (by simp)]
  by_cases h : i = r ∧ j = c <;> simp [h]

private lemma diag_mul_single' {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (d : ι → ℝ) :
    diagonal d * Matrix.single i j (1 : ℝ) = d i • Matrix.single i j 1 := by
  ext r c; simp only [Matrix.mul_apply, Matrix.single_apply, diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
  by_cases h : i = r ∧ j = c <;> simp [h]

private lemma givensP_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    givensP i j * givensP i j = givensP i j := by
  simp [givensP, add_mul, mul_add, hij, hij.symm]

private lemma givensJ_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    givensJ i j * givensJ i j = -givensP i j := by
  simp [givensJ, givensP, sub_mul, mul_sub, hij, hij.symm]; abel

private lemma givensP_mul_J {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    givensP i j * givensJ i j = givensJ i j := by
  simp [givensP, givensJ, add_mul, mul_sub, hij, hij.symm]

private lemma givensJ_mul_P {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    givensJ i j * givensP i j = givensJ i j := by
  simp [givensP, givensJ, mul_add, sub_mul, hij, hij.symm]; abel

private lemma givensRot_transpose {ι : Type*} [DecidableEq ι] (i j : ι) (θ : ℝ) :
    (givensRot i j θ)ᵀ = 1 + (Real.cos θ - 1) • givensP i j - Real.sin θ • givensJ i j := by
  have hP : (givensP i j)ᵀ = givensP i j := by
    simp [givensP, transpose_add, Matrix.transpose_single]
  have hJ : (givensJ i j)ᵀ = -givensJ i j := by
    simp [givensJ, transpose_sub, Matrix.transpose_single]
  simp [givensRot, transpose_add, transpose_smul, hP, hJ]; abel

private lemma givensRot_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (θ : ℝ) : givensRot i j θ ∈ unitaryGroup ι ℝ := by
  rw [mem_unitaryGroup_iff]
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  change givensRot i j θ * (givensRot i j θ)ᵀ = 1
  rw [givensRot_transpose]; dsimp only [givensRot]
  let c := Real.cos θ - 1; let s := Real.sin θ
  have hcs : c + c + c * c + s * s = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  calc (1 + c • givensP i j + s • givensJ i j) * (1 + c • givensP i j - s • givensJ i j)
      = 1 + (c + c + c * c + s * s) • givensP i j := by
          simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, Matrix.smul_mul,
            Matrix.mul_smul, givensP_mul_self hij, givensJ_mul_self hij, givensP_mul_J hij,
            givensJ_mul_P hij, smul_neg, smul_smul]; module
    _ = 1 := by rw [hcs, zero_smul, add_zero]

private lemma givensJ_comm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (d : ι → ℝ) : givensJ i j * diagonal d - diagonal d * givensJ i j =
      (d i - d j) • (Matrix.single i j 1 + Matrix.single j i 1) := by
  simp only [givensJ, sub_mul, mul_sub, single_mul_diag', diag_mul_single', smul_add, sub_smul]
  abel

private lemma givensRot_conj_diagonal_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (d : ι → ℝ) :
    HasDerivAt (fun θ ↦ SymmFrobenius.ofIsSymm
      (givensRot i j θ * diagonal d * (givensRot i j θ)ᵀ)
      ((isSymm_diagonal d).conjOrthogonal (givensRot i j θ)))
      ((d i - d j) • SymmFrobenius.symmSingle i j) 0 := by
  let D := diagonal d; let P := givensP i j; let J := givensJ i j
  let c : ℝ → ℝ := fun θ ↦ Real.cos θ - 1; let s : ℝ → ℝ := Real.sin
  let g : Matrix ι ι ℝ → (ι → ι → ℝ) := fun M r c' ↦ M r c'
  have hexp : (fun θ ↦ SymmFrobenius.ofIsSymm
      (givensRot i j θ * D * (givensRot i j θ)ᵀ)
      ((isSymm_diagonal d).conjOrthogonal (givensRot i j θ))) =
      fun θ ↦ piToSymmFrob ι (g D + c θ • g (P * D + D * P) + s θ • g (J * D - D * J) +
        (c θ * c θ) • g (P * D * P) + (c θ * s θ) • g (J * D * P - P * D * J) -
        (s θ * s θ) • g (J * D * J)) := by
    funext θ
    rw [← piToSymmFrob_toMatrix _ ((isSymm_diagonal d).conjOrthogonal (givensRot i j θ))]
    congr 1; ext r c'
    have hm : givensRot i j θ * D * (givensRot i j θ)ᵀ =
        D + c θ • (P * D + D * P) + s θ • (J * D - D * J) + (c θ * c θ) • (P * D * P) +
        (c θ * s θ) • (J * D * P - P * D * J) - (s θ * s θ) • (J * D * J) := by
      rw [givensRot_transpose]; dsimp only [givensRot]
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_sub, smul_smul]; module
    exact congrFun (congrFun hm r) c'
  rw [hexp]
  have hc : HasDerivAt c 0 0 := by simpa [c] using (Real.hasDerivAt_cos 0).sub_const 1
  have hs : HasDerivAt s 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hd_pi := (((((hasDerivAt_const (0 : ℝ) (g D)).add
    (hc.smul_const (g (P * D + D * P)))).add (hs.smul_const (g (J * D - D * J)))).add
    ((by simpa [c] using hc.fun_mul hc : HasDerivAt (fun θ ↦ c θ * c θ) 0 0).smul_const
      (g (P * D * P)))).add
    ((by simpa [c, s] using hc.fun_mul hs : HasDerivAt (fun θ ↦ c θ * s θ) 0 0).smul_const
      (g (J * D * P - P * D * J)))).sub
    ((by simpa [s] using hs.fun_mul hs : HasDerivAt (fun θ ↦ s θ * s θ) 0 0).smul_const
      (g (J * D * J)))
  refine ((piToSymmFrob ι).hasFDerivAt.comp_hasDerivAt 0 hd_pi).congr_deriv ?_
  simp only [zero_smul, zero_add, add_zero, sub_zero, one_smul]
  have hJD : (J * D - D * J).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_mul, transpose_mul, (isSymm_diagonal d).eq,
      show Jᵀ = -J by simp [J, givensJ, transpose_sub, Matrix.transpose_single]]; simp; abel
  rw [piToSymmFrob_toMatrix _ hJD]; ext r c'
  simp only [map_smul, SymmFrobenius.toMatrix_ofIsSymm,
    SymmFrobenius.toMatrix_symmSingle_of_ne hij]
  exact congrFun (congrFun (givensJ_comm_diagonal i j d) r) c'

private lemma givensRot_pi_four_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    let Q := givensRot i j (Real.pi / 4)
    Q * (Matrix.single i i 1 - Matrix.single j j 1) * Qᵀ =
      (SymmFrobenius.symmSingle i j).toMatrix ∧
      ∀ d : ι → ℝ, d i = d j → Q * diagonal d * Qᵀ = diagonal d := by
  intro Q
  let E := Matrix.single i i (1 : ℝ) - Matrix.single j j 1
  let S := (SymmFrobenius.symmSingle i j).toMatrix
  have hS : S = Matrix.single i j 1 + Matrix.single j i 1 :=
    SymmFrobenius.toMatrix_symmSingle_of_ne hij
  have hPE : givensP i j * E = E := by simp [givensP, E, add_mul, mul_sub, hij, hij.symm]
  have hEP : E * givensP i j = E := by simp [givensP, E, mul_add, sub_mul, hij, hij.symm]; abel
  have hJE : givensJ i j * E = S := by
    rw [hS]; simp [givensJ, E, sub_mul, mul_sub, hij, hij.symm, add_comm]
  have hEJ : E * givensJ i j = -S := by
    rw [hS]; simp [givensJ, E, mul_sub, sub_mul, hij, hij.symm]; abel
  have hSP : S * givensP i j = S := by
    rw [hS]; simp [givensP, mul_add, add_mul, hij, hij.symm, add_comm]
  have hSJ : S * givensJ i j = E := by
    rw [hS]; simp [givensJ, E, add_mul, mul_sub, hij, hij.symm]
  let c := Real.cos (Real.pi / 4); let s := Real.sin (Real.pi / 4)
  have hcs : c = s := Real.cos_pi_div_four.trans Real.sin_pi_div_four.symm
  have hcs2 : 2 * c * s = 1 := by
    rw [← hcs]; change 2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) = 1
    rw [Real.cos_pi_div_four]; ring_nf; norm_num
  refine ⟨?_, fun d hd ↦ ?_⟩
  · change (1 + (c - 1) • givensP i j + s • givensJ i j) * E * Qᵀ = S
    rw [givensRot_transpose]
    have hexp : (1 + (c - 1) • givensP i j + s • givensJ i j) * E *
        (1 + (c - 1) • givensP i j - s • givensJ i j) =
        (c ^ 2 - s ^ 2) • E + (2 * c * s) • S := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hPE, hEP, hJE, hEJ, hSP, hSJ, smul_neg, smul_smul]; module
    rw [hexp, hcs2, one_smul, hcs, sub_self, zero_smul, zero_add]
  · have hcomm : Q * diagonal d = diagonal d * Q := by
      have hPd : givensP i j * diagonal d = diagonal d * givensP i j := by
        simp [givensP, add_mul, mul_add, single_mul_diag', diag_mul_single']
      have hJd : givensJ i j * diagonal d = diagonal d * givensJ i j := by
        have h := givensJ_comm_diagonal i j d
        rw [hd, sub_self, zero_smul, sub_eq_zero] at h; exact h
      simp only [Q, givensRot, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hPd, hJd]
    rw [hcomm, Matrix.mul_assoc,
      unitary_mul_transpose' (givensRot_mem_unitaryGroup hij _), Matrix.mul_one]

private lemma contDiff_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (contDiff_const : ContDiff ℝ ⊤ fun _ : Fin n → ℝ ↦ r)
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a j ha =>
    simpa only [map_mul, MvPolynomial.eval_X] using ha.mul (contDiff_apply ℝ (fun _ ↦ ℝ) j)

private lemma toMatrix_spectralLiftDerivCLM_symmSingle_of_ne {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS : IsOpen S)
    (hf_eq : IsPermEquivariantOn f S) {d : ι → ℝ} (hd : ∀ k, d k ∈ S)
    (hf_diff : DifferentiableAt ℝ f d) {i j : ι} (hij : i ≠ j) :
    (spectralLiftDerivCLM f 1 d (SymmFrobenius.symmSingle i j)).toMatrix =
      spectralDividedDiff f d i j • (SymmFrobenius.symmSingle i j).toMatrix := by
  rw [toMatrix_spectralLiftDerivCLM hS hf_eq hd hf_diff]
  have hM_diag : (SymmFrobenius.symmSingle i j).toMatrix.diag = 0 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [Matrix.diag, SymmFrobenius.toMatrix_symmSingle_apply, hki, hkj, hij, hij.symm]
  simp only [transpose_one, one_mul, mul_one, hM_diag, map_zero]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, SymmFrobenius.toMatrix_symmSingle_apply,
    Matrix.add_apply, Matrix.of_apply]
  have hdiag0 : diagonal (0 : ι → ℝ) a b = 0 := by simp
  rw [hdiag0, zero_add]
  by_cases h1 : a = i ∧ b = j
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2 : a = j ∧ b = i
    · rcases h2 with ⟨rfl, rfl⟩; simp [spectralDividedDiff_symm hS hf_eq hd hf_diff b a]
    · simp [h1, h2]

private lemma hasFDerivAt_spectralLiftSymm_of_mvPolynomial {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℝ)
    (hp : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), MvPolynomial.rename σ (p i) = p (σ i))
    {A : SymmFrobenius (Fin n)} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℝ) (hA : A.toMatrix = U * diagonal d * Uᵀ) :
    HasFDerivAt (spectralLiftSymm (fun x i ↦ MvPolynomial.eval x (p i)))
      (spectralLiftDerivCLM (fun x i ↦ MvPolynomial.eval x (p i)) U d) A := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ MvPolynomial.eval x (p i)
  have hf_eq : IsPermEquivariantOn f Set.univ := fun σ x _ ↦ by
    ext r; simp [f, ← MvPolynomial.eval_rename, hp σ r]
  have hcd : ContDiff ℝ ⊤ (spectralLiftSymm f) := contDiff_spectralLiftSymm_of_mvPolynomial p hp
  have hf_diff : DifferentiableAt ℝ f d :=
    ((contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (p i)).differentiable
      (by simp)).differentiableAt
  have hA' : A = SymmFrobenius.ofIsSymm (U * diagonal d * Uᵀ)
      ((isSymm_diagonal d).conjOrthogonal U) := SymmFrobenius.toMatrix_injective hA
  rw [hA']; refine hasFDerivAt_spectralLiftSymm_conj_of_diag isOpen_univ hf_eq hU
    (fun _ ↦ Set.mem_univ _) ?_
  let D := SymmFrobenius.ofIsSymm (diagonal d) (isSymm_diagonal d)
  have hD_diff : DifferentiableAt ℝ (spectralLiftSymm f) D :=
    (hcd.differentiable (by simp)).differentiableAt
  refine hD_diff.hasFDerivAt.congr_fderiv ?_
  have hgen : ∀ i j : Fin n, fderiv ℝ (spectralLiftSymm f) D (SymmFrobenius.symmSingle i j) =
      spectralLiftDerivCLM f 1 d (SymmFrobenius.symmSingle i j) := fun i j ↦ by
    have hline_deriv : ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q ∈ unitaryGroup (Fin n) ℝ →
        ∀ (v : Fin n → ℝ), Q * diagonal d * Qᵀ = diagonal d →
        Q * diagonal v * Qᵀ = (SymmFrobenius.symmSingle i j).toMatrix →
        fderiv ℝ (spectralLiftSymm f) D (SymmFrobenius.symmSingle i j) =
          diagConjCLM Q (fderiv ℝ f d v) := fun Q hQ v hQd hQv ↦ by
      let γ : ℝ → SymmFrobenius (Fin n) := fun t ↦ D + t • SymmFrobenius.symmSingle i j
      have hγ : HasDerivAt γ (SymmFrobenius.symmSingle i j) 0 := by
        simpa [γ] using (hasDerivAt_const (0 : ℝ) D).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (SymmFrobenius.symmSingle i j))
      have hD_at : HasFDerivAt (spectralLiftSymm f) (fderiv ℝ (spectralLiftSymm f) D) (γ 0) := by
        rw [show γ 0 = D by simp [γ]]; exact hD_diff.hasFDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ d + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) d).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hf_at : HasFDerivAt f (fderiv ℝ f d) (d + (0 : ℝ) • v) := by
        simpa using hf_diff.hasFDerivAt
      have hR := (diagConjCLM Q).hasFDerivAt.comp_hasDerivAt 0 (hf_at.comp_hasDerivAt 0 hlin)
      have heq_fn : spectralLiftSymm f ∘ γ = fun t ↦ diagConjCLM Q (f (d + t • v)) := by
        ext t r c
        have hγ_t : (γ t).toMatrix = Q * diagonal (d + t • v) * Qᵀ := by
          simp only [γ, map_add, map_smul, D, SymmFrobenius.toMatrix_ofIsSymm]
          rw [diagonal_add', diagonal_smul', Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, hQd, hQv]
        simp only [Function.comp_apply, toMatrix_spectralLiftSymm, toMatrix_diagConjCLM,
          spectralLift_eq_orthogonal_conj hf_eq hQ hγ_t (fun _ ↦ Set.mem_univ _)]
      have hL := hD_at.comp_hasDerivAt 0 hγ
      rw [heq_fn] at hL; exact hL.unique hR
    by_cases hij : i = j
    · subst hij
      have hdiag1 : ∀ k : Fin n, diagonal (Pi.single k (1 : ℝ)) = Matrix.single k k 1 := fun k ↦ by
        ext a b
        simp only [diagonal_apply, Matrix.single_apply, Pi.single_apply]
        by_cases ha : a = k <;> by_cases hb : b = k
        · simp [ha, hb]
        · simp [ha, Ne.symm hb]
        · simp [ha, hb, Ne.symm ha]
        · simp [ha, Ne.symm ha]
      rw [hline_deriv 1 (OneMemClass.one_mem _) (Pi.single i 1) (by simp) (by
        simp [SymmFrobenius.toMatrix_symmSingle_self, hdiag1 i])]
      ext a b
      rw [toMatrix_spectralLiftDerivCLM isOpen_univ hf_eq (fun _ ↦ Set.mem_univ _) hf_diff]
      have hds : (SymmFrobenius.symmSingle i i).toMatrix.diag = Pi.single i 1 := by
        ext k; simp [Matrix.diag, SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply,
          Pi.single_apply, eq_comm]
      simp only [toMatrix_diagConjCLM, transpose_one, one_mul, mul_one]
      rw [hds]
      simp only [Matrix.add_apply, diagonal_apply, Matrix.of_apply,
        SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hai : a = i
        · rw [hai] at hab; simp [hai, hab]
        · simp [Ne.symm hai]
    · by_cases hdij : d i = d j
      · let Q := givensRot i j (Real.pi / 4)
        obtain ⟨hQE, hQd⟩ := givensRot_pi_four_conj hij
        let e_ij : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
        have hdiag1 : ∀ k : Fin n,
            diagonal (Pi.single k (1 : ℝ)) = Matrix.single k k 1 := fun k ↦ by
          ext a b
          simp only [diagonal_apply, Matrix.single_apply, Pi.single_apply]
          by_cases ha : a = k <;> by_cases hb : b = k
          · simp [ha, hb]
          · simp [ha, Ne.symm hb]
          · simp [ha, hb, Ne.symm ha]
          · simp [ha, Ne.symm ha]
        have hdiag_e : diagonal e_ij = Matrix.single i i 1 - Matrix.single j j 1 := by
          have hsub : diagonal e_ij =
              diagonal (Pi.single i (1 : ℝ)) - diagonal (Pi.single j 1) := by
            ext r c; by_cases hrc : r = c <;> simp [e_ij, hrc]
          rw [hsub, hdiag1 i, hdiag1 j]
        rw [hline_deriv Q (givensRot_mem_unitaryGroup hij _) e_ij (hQd d hdij) (hdiag_e ▸ hQE)]
        obtain ⟨hv_j, hv_k⟩ :=
          fderiv_swap_anti isOpen_univ hf_eq (fun _ ↦ Set.mem_univ _) hf_diff hdij
        let v := fderiv ℝ f d e_ij
        have hv_eq : v = v i • e_ij := by
          ext k; by_cases hki : k = i
          · rw [hki]; simp [e_ij, hij]
          · by_cases hkj : k = j
            · rw [hkj]
              simp only [e_ij, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
                Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same]
              dsimp only [v, e_ij]; rw [hv_j]; ring
            · dsimp only [v, e_ij]; rw [hv_k k hki hkj]
              simp [hki, hkj]
        apply SymmFrobenius.toMatrix_injective
        rw [toMatrix_spectralLiftDerivCLM_symmSingle_of_ne isOpen_univ hf_eq
          (fun _ ↦ Set.mem_univ _) hf_diff hij]; change (diagConjCLM Q v).toMatrix = _
        rw [toMatrix_diagConjCLM, hv_eq, diagonal_smul', Matrix.mul_smul, Matrix.smul_mul,
          hdiag_e, hQE, spectralDividedDiff_of_eq f hdij]
        congr 1; simp [v, e_ij, map_sub]
      · let γ : ℝ → SymmFrobenius (Fin n) := fun θ ↦ SymmFrobenius.ofIsSymm
          (givensRot i j θ * diagonal d * (givensRot i j θ)ᵀ)
          ((isSymm_diagonal d).conjOrthogonal (givensRot i j θ))
        have hγ0 : γ 0 = D := by ext a b; simp [γ, D, givensRot, SymmFrobenius.toMatrix_ofIsSymm]
        have hD_at : HasFDerivAt (spectralLiftSymm f) (fderiv ℝ (spectralLiftSymm f) D) (γ 0) :=
          by rw [hγ0]; exact hD_diff.hasFDerivAt
        have hL_comp : HasDerivAt (spectralLiftSymm f ∘ γ)
            ((d i - d j) • fderiv ℝ (spectralLiftSymm f) D (SymmFrobenius.symmSingle i j)) 0 := by
          simpa only [map_smul] using hD_at.comp_hasDerivAt 0
            (givensRot_conj_diagonal_hasDerivAt hij d)
        have hfd_conj : ∀ θ : ℝ, spectralLiftSymm f (γ θ) = SymmFrobenius.ofIsSymm
            (givensRot i j θ * diagonal (f d) * (givensRot i j θ)ᵀ)
            ((isSymm_diagonal (f d)).conjOrthogonal (givensRot i j θ)) := fun θ ↦ by
          ext a b; simp only [γ, toMatrix_spectralLiftSymm, SymmFrobenius.toMatrix_ofIsSymm]
          exact congrFun (congrFun (spectralLift_eq_orthogonal_conj hf_eq
            (givensRot_mem_unitaryGroup hij θ) rfl (fun _ ↦ Set.mem_univ _)) a) b
        have hR_comp : HasDerivAt (spectralLiftSymm f ∘ γ)
            ((f d i - f d j) • SymmFrobenius.symmSingle i j) 0 := by
          simp_rw [Function.comp_def, hfd_conj]
          exact givensRot_conj_diagonal_hasDerivAt hij (f d)
        have hne : d i - d j ≠ 0 := sub_ne_zero.mpr hdij
        have hlin_eq : fderiv ℝ (spectralLiftSymm f) D (SymmFrobenius.symmSingle i j) =
            spectralDividedDiff f d i j • SymmFrobenius.symmSingle i j := by
          rw [← inv_smul_smul₀ hne (fderiv ℝ (spectralLiftSymm f) D _), hL_comp.unique hR_comp,
            smul_smul, ← div_eq_inv_mul, spectralDividedDiff_of_ne f hdij]
        apply SymmFrobenius.toMatrix_injective
        rw [hlin_eq, map_smul, toMatrix_spectralLiftDerivCLM_symmSingle_of_ne isOpen_univ hf_eq
          (fun _ ↦ Set.mem_univ _) hf_diff hij]
  ext H a b
  conv_lhs => rw [symmFrobenius_span_symmSingle H]
  conv_rhs => rw [symmFrobenius_span_symmSingle H]
  simp only [map_add, map_sum, map_smul, apply_ite, map_zero, hgen]

end PolySmoothAndGivens

/-! ### 3. Bernstein Approximation Transfer and Arbitrary-Index Regularity -/

section FinAndTransfer

private lemma IsPermEquivariantOn.sub {ι : Type*} {f g : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) (hg : IsPermEquivariantOn g S) :
    IsPermEquivariantOn (f - g) S := fun σ x hx ↦ by
  ext i; simp [Pi.sub_apply, hf σ x hx, hg σ x hx]

private lemma spectralDividedDiff_bound_on_box {n : ℕ} {a b : ℝ} {S : Set ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hsub : boxIcc n a b ⊆ {x | ∀ k, x k ∈ S})
    (hg_eq : IsPermEquivariantOn g S) (hg_diff : ∀ x, (∀ k, x k ∈ S) → DifferentiableAt ℝ g x)
    {M : ℝ} (hM : ∀ x ∈ boxIcc n a b, ‖fderiv ℝ g x‖ ≤ M)
    {d : Fin n → ℝ} (hd : d ∈ boxIcc n a b) (i j : Fin n) :
    |spectralDividedDiff g d i j| ≤ 2 * M := by
  have hdS : ∀ k, d k ∈ S := hsub hd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM d hd)
  by_cases hij : d i = d j
  · rw [spectralDividedDiff_of_eq g hij]
    have hcomp : ∀ k : Fin n, |fderiv ℝ g d (Pi.single k 1) i| ≤ M := fun k ↦ by
      have h1 : |fderiv ℝ g d (Pi.single k 1) i| ≤ ‖fderiv ℝ g d (Pi.single k 1)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ g d (Pi.single k 1)) i
      exact h1.trans (((fderiv ℝ g d).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Pi.norm_single, norm_one])).trans (hM d hd)))
    exact (abs_sub _ _).trans ((add_le_add (hcomp i) (hcomp j)).trans (two_mul M).symm.le)
  · rw [spectralDividedDiff_of_ne g hij, abs_div]
    let σ := Equiv.swap i j; let d' := d ∘ σ
    have hd' : d' ∈ boxIcc n a b := mem_boxIcc.mpr fun k ↦ mem_boxIcc.mp hd (σ k)
    have hgd' : g d' i = g d j := by rw [show d' = d ∘ σ from rfl, hg_eq σ d hdS]; simp [σ]
    have hmvt : ‖g d - g d'‖ ≤ M * ‖d - d'‖ :=
      (convex_boxIcc n a b).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ hg_diff x (hsub hx)) hM hd' hd
    have hnorm_d : ‖d - d'‖ ≤ |d i - d j| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      fun k ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        simp only [d', σ, Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all [abs_sub_comm]
    have hnum : |g d i - g d j| ≤ M * |d i - d j| := by
      rw [← hgd']
      have hi : |(g d - g d') i| ≤ ‖g d - g d'‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (g d - g d') i
      exact hi.trans (hmvt.trans (mul_le_mul_of_nonneg_left hnorm_d hM0))
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hij))).mpr
      (hnum.trans (by linarith [mul_nonneg hM0 (abs_nonneg (d i - d j))]))

section FrobNormConj

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq' {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]

private lemma frobenius_norm_conj_unitary_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    ‖U * M * Uᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hn : ∀ X : Matrix ι ι ℝ, ‖X‖ ^ 2 = (Xᵀ * X).trace := fun X ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  rw [hn, hn, show (U * M * Uᵀ)ᵀ * (U * M * Uᵀ) = U * (Mᵀ * M) * Uᵀ by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
        unitary_transpose_mul' hU, one_mul],
    trace_mul_cycle, unitary_transpose_mul' hU, one_mul]

private lemma symmFrob_toMatrix_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SymmFrobenius ι) : ‖H.toMatrix‖ = ‖H‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [frobenius_norm_sq', SymmFrobenius.norm_sq_eq_sum_sq])

private lemma opNorm_spectralLiftDerivCLM_le {n : ℕ} {a b : ℝ} {S : Set ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hsub : boxIcc n a b ⊆ {x | ∀ k, x k ∈ S})
    (hg_eq : IsPermEquivariantOn g S) (hg_diff : ∀ x, (∀ k, x k ∈ S) → DifferentiableAt ℝ g x)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ boxIcc n a b, ‖fderiv ℝ g x‖ ≤ M)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ unitaryGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : d ∈ boxIcc n a b) :
    ‖spectralLiftDerivCLM g U d‖ ≤ ((n : ℝ) + 2) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
  let K := Uᵀ * H.toMatrix * U
  have hK_norm : ‖K‖ = ‖H‖ :=
    (frobenius_norm_conj_unitary_real (transpose_mem_unitaryGroup_iff.mpr hU) H.toMatrix).trans
      (symmFrob_toMatrix_norm H)
  have hdiag_norm : ‖Matrix.diag K‖ ≤ ‖H‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg H)).mpr
    fun i ↦ (by simpa [Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm K i i : |K i i| ≤ ‖K‖).trans hK_norm.le
  let Dmat := diagonal (fderiv ℝ g d (Matrix.diag K))
  let Omat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ spectralDividedDiff g d i j * K i j
  have hD_norm : ‖Dmat‖ ≤ (n : ℝ) * M * ‖H‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hfn : ‖Dmat‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ g d (Matrix.diag K) i) ^ 2 := by
      rw [Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]; simp [sq_abs]
    have hpt : ∀ i : Fin n, (fderiv ℝ g d (Matrix.diag K) i) ^ 2 ≤ (M * ‖H‖) ^ 2 := fun i ↦
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg hM0 (norm_nonneg H))]
        have hpi : |fderiv ℝ g d (Matrix.diag K) i| ≤ ‖fderiv ℝ g d (Matrix.diag K)‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ g d (Matrix.diag K)) i
        exact hpi.trans (((fderiv ℝ g d).le_opNorm _).trans
          (mul_le_mul (hM d hd) hdiag_norm (norm_nonneg _) hM0)))
    calc ‖Dmat‖ ^ 2 = ∑ i : Fin n, (fderiv ℝ g d (Matrix.diag K) i) ^ 2 := hfn
      _ ≤ ∑ _i : Fin n, (M * ‖H‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (n : ℝ) * (M * ‖H‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (M * ‖H‖) ^ 2 := by gcongr; norm_cast; exact Nat.le_self_pow two_ne_zero n
      _ = ((n : ℝ) * M * ‖H‖) ^ 2 := by ring
  have hO_norm : ‖Omat‖ ≤ 2 * M * ‖H‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq' Omat]
    calc ∑ i : Fin n, ∑ j : Fin n, (spectralDividedDiff g d i j * K i j) ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n, (2 * M) ^ 2 * K i j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
              simpa [abs_of_nonneg (by positivity : 0 ≤ 2 * M)] using
                spectralDividedDiff_bound_on_box hsub hg_eq hg_diff hM hd i j)) (sq_nonneg _)
      _ = (2 * M) ^ 2 * ‖K‖ ^ 2 := by simp_rw [← Finset.mul_sum]; rw [← frobenius_norm_sq' K]
      _ = (2 * M * ‖H‖) ^ 2 := by rw [hK_norm]; ring
  have hL_norm : ‖spectralLiftDerivRaw g U d H‖ ≤ ((n : ℝ) + 2) * M * ‖H‖ := by
    rw [spectralLiftDerivRaw, frobenius_norm_conj_unitary_real hU]
    exact (norm_add_le Dmat Omat).trans (by linarith)
  have hsymm_norm : ‖spectralLiftDerivCLM g U d H‖ ≤ ‖spectralLiftDerivRaw g U d H‖ := by
    rw [← symmFrob_toMatrix_norm (spectralLiftDerivCLM g U d H),
      toMatrix_spectralLiftDerivCLM_symm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖spectralLiftDerivRaw g U d H + (spectralLiftDerivRaw g U d H)ᵀ‖
        ≤ (1 / 2 : ℝ) * (‖spectralLiftDerivRaw g U d H‖ + ‖(spectralLiftDerivRaw g U d H)ᵀ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖spectralLiftDerivRaw g U d H‖ := by rw [Matrix.frobenius_norm_transpose]; ring
  exact hsymm_norm.trans hL_norm

end FrobNormConj

private lemma spectralLiftDerivCLM_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} (U : Matrix ι ι ℝ) {d : ι → ℝ}
    (hf : DifferentiableAt ℝ f d) (hg : DifferentiableAt ℝ g d) :
    spectralLiftDerivCLM (f - g) U d =
      spectralLiftDerivCLM f U d - spectralLiftDerivCLM g U d := by
  ext H r c
  have hfd : fderiv ℝ (f - g) d = fderiv ℝ f d - fderiv ℝ g d := fderiv_sub hf hg
  have hdiv : ∀ i j, spectralDividedDiff (f - g) d i j =
      spectralDividedDiff f d i j - spectralDividedDiff g d i j := fun i j ↦ by
    by_cases hij : d i = d j
    · simp only [spectralDividedDiff, hij, ↓reduceIte, hfd, sub_apply, Pi.sub_apply]; ring
    · simp only [spectralDividedDiff, hij, ↓reduceIte, Pi.sub_apply]; ring
  have hraw : spectralLiftDerivRaw (f - g) U d H =
      spectralLiftDerivRaw f U d H - spectralLiftDerivRaw g U d H := by
    dsimp only [spectralLiftDerivRaw]; set M := Uᵀ * H.toMatrix * U
    have hd : diagonal (fderiv ℝ (f - g) d (Matrix.diag M)) =
        diagonal (fderiv ℝ f d (Matrix.diag M)) - diagonal (fderiv ℝ g d (Matrix.diag M)) := by
      ext a b; by_cases hab : a = b <;> simp [hab, hfd]
    have ho : (Matrix.of fun a b ↦ spectralDividedDiff (f - g) d a b * M a b) =
        (Matrix.of fun a b ↦ spectralDividedDiff f d a b * M a b) -
        (Matrix.of fun a b ↦ spectralDividedDiff g d a b * M a b) := by
      ext a b; simp [hdiv, sub_mul]
    rw [hd, ho]; noncomm_ring
  rw [toMatrix_spectralLiftDerivCLM_symm, sub_apply, map_sub, Matrix.sub_apply,
    toMatrix_spectralLiftDerivCLM_symm, toMatrix_spectralLiftDerivCLM_symm, hraw, transpose_sub]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma spectral_box_cover_of_open_convex {n : ℕ} (hn : 0 < n) {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) {A : SymmFrobenius (Fin n)}
    (hA : A ∈ spectralDomain (Fin n) S) :
    ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ S ∧ A ∈ spectralDomain (Fin n) (Set.Ioo a b) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let d := A.isHermitian_toMatrix.eigenvalues
  have hd : ∀ i, d i ∈ S := mem_spectralDomain_iff_eigenvalues.mp hA
  let α := Finset.univ.inf' hne d; let β := Finset.univ.sup' hne d
  obtain ⟨iα, _, hiα⟩ := Finset.exists_mem_eq_inf' hne d
  obtain ⟨iβ, _, hiβ⟩ := Finset.exists_mem_eq_sup' hne d
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.isOpen_iff.mp hS_open α (by rw [show α = d iα from hiα]; exact hd iα)
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.isOpen_iff.mp hS_open β (by rw [show β = d iβ from hiβ]; exact hd iβ)
  let a := α - r₁ / 2; let b := β + r₂ / 2
  have ha_lt : a < α := sub_lt_self _ (half_pos hr₁)
  have hb_gt : β < b := lt_add_of_pos_right _ (half_pos hr₂)
  have ha_mem : a ∈ S := hball₁ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, show a - α = -(r₁ / 2) by ring, abs_neg, abs_of_pos (half_pos hr₁)]
    exact half_lt_self hr₁))
  have hb_mem : b ∈ S := hball₂ (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, show b - β = r₂ / 2 by ring, abs_of_pos (half_pos hr₂)]
    exact half_lt_self hr₂))
  have hαβ : α ≤ β := (Finset.inf'_le d (Finset.mem_univ ⟨0, hn⟩)).trans
    (Finset.le_sup' d (Finset.mem_univ ⟨0, hn⟩))
  refine ⟨a, b, ha_lt.trans (hαβ.trans_lt hb_gt), hS_conv.ordConnected.out ha_mem hb_mem, ?_⟩
  rw [mem_spectralDomain_iff_eigenvalues]; intro i
  exact ⟨ha_lt.trans_le (Finset.inf'_le d (Finset.mem_univ i)),
    (Finset.le_sup' d (Finset.mem_univ i)).trans_lt hb_gt⟩

private lemma hasFDerivAt_and_contOn_fin {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hf_eq : IsPermEquivariantOn f S)
    (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S}) :
    (∀ {A : SymmFrobenius (Fin n)} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ},
      U ∈ unitaryGroup (Fin n) ℝ → A.toMatrix = U * diagonal d * Uᵀ → (∀ i, d i ∈ S) →
      HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f U d) A) ∧
    ContinuousOn (fderiv ℝ (spectralLiftSymm f)) (spectralDomain (Fin n) S) := by
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (SymmFrobenius (Fin 0)) := ⟨fun A B ↦ by ext i; exact Fin.elim0 i⟩
    refine ⟨fun {A U d} _ _ _ ↦ ?_, continuousOn_of_forall_continuousAt fun _ _ ↦
      continuous_of_discreteTopology.continuousAt⟩
    rw [Subsingleton.elim (spectralLiftDerivCLM f U d) (fderiv ℝ (spectralLiftSymm f) A)]
    exact (differentiable_of_subsingleton (𝕜 := ℝ) (f := spectralLiftSymm f) A).hasFDerivAt
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hbox_deriv : ∀ A₀ ∈ spectralDomain (Fin n) S,
        ∃ Ω : Set (SymmFrobenius (Fin n)), IsOpen Ω ∧ A₀ ∈ Ω ∧ Ω ⊆ spectralDomain (Fin n) S ∧
          ∀ (U₀ : Matrix (Fin n) (Fin n) ℝ) (d₀ : Fin n → ℝ),
            U₀ ∈ unitaryGroup (Fin n) ℝ → A₀.toMatrix = U₀ * diagonal d₀ * U₀ᵀ →
            (∀ i, d₀ i ∈ S) →
            HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f U₀ d₀) A₀ ∧
            ContinuousAt (fderiv ℝ (spectralLiftSymm f)) A₀ := by
      intro A₀ hA₀
      obtain ⟨a, b, hab, hIcc_sub, hA₀_oo⟩ :=
        spectral_box_cover_of_open_convex hn_pos hS_open hS_conv hA₀
      let Ω := spectralDomain (Fin n) (Set.Ioo a b)
      have hΩ_open : IsOpen Ω := isOpen_spectralDomain isOpen_Ioo
      have hΩ_sub : Ω ⊆ spectralDomain (Fin n) S :=
        fun X hX ↦ (mem_spectralDomain.mp hX).trans (Set.Ioo_subset_Icc_self.trans hIcc_sub)
      have hbox_sub : boxIcc n a b ⊆ {x : Fin n → ℝ | ∀ i, x i ∈ S} :=
        fun x hx i ↦ hIcc_sub (mem_boxIcc.mp hx i)
      have hU_open := open_pi_univ (ι := Fin n) hS_open
      have hf_diff : ∀ x, (∀ i, x i ∈ S) → DifferentiableAt ℝ f x := fun x hx ↦
        (hf_c1.differentiableOn (by simp) x hx).differentiableAt (hU_open.mem_nhds hx)
      let p : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun m ↦ mvBernsteinBox n (m + 1) a b f
      have hp_poly : ∀ m : ℕ, ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
          (∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), MvPolynomial.rename σ (P i) = P (σ i)) ∧
          p m = fun x i ↦ MvPolynomial.eval x (P i) := fun m ↦
        ⟨mvBernsteinBoxPoly n (m + 1) a b f,
          rename_mvBernsteinBoxPoly hab.le
            fun σ x hx ↦ hf_eq σ x fun j ↦ hIcc_sub (hx j),
          funext fun x ↦ funext fun i ↦ (eval_mvBernsteinBoxPoly n (m + 1) a b f x i).symm⟩
      have hp_eq : ∀ m : ℕ, IsPermEquivariantOn (p m) Set.univ := fun m σ x _ ↦
        mvBernsteinBox_perm_equivariant hab.le
          (fun σ' x' hx' ↦ hf_eq σ' x' fun j ↦ hIcc_sub (hx' j)) σ x
      have hp_diff : ∀ m x, DifferentiableAt ℝ (p m) x := fun m x ↦
        ((contDiff_mvBernsteinBox n (m + 1) a b f).differentiable (by simp)).differentiableAt
      have hp_cd : ∀ m : ℕ, ContDiff ℝ ⊤ (spectralLiftSymm (p m)) := fun m ↦ by
        obtain ⟨P, hP, hp_P⟩ := hp_poly m; rw [hp_P]
        exact contDiff_spectralLiftSymm_of_mvPolynomial P hP
      have hderiv_pm : ∀ (m : ℕ) (X : SymmFrobenius (Fin n)) (U : Matrix (Fin n) (Fin n) ℝ)
          (d : Fin n → ℝ), U ∈ unitaryGroup (Fin n) ℝ → X.toMatrix = U * diagonal d * Uᵀ →
          HasFDerivAt (spectralLiftSymm (p m)) (spectralLiftDerivCLM (p m) U d) X := by
        intro m X U d hU hX; obtain ⟨P, hP, hp_P⟩ := hp_poly m; rw [hp_P]
        exact hasFDerivAt_spectralLiftSymm_of_mvPolynomial P hP hU hX
      have htend_f : ∀ X ∈ Ω, Tendsto (fun m ↦ spectralLiftSymm (p m) X) atTop
          (𝓝 (spectralLiftSymm f X)) := fun X hX ↦ by
        let hX' := X.isHermitian_toMatrix
        let L := diagConjCLM (hX'.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
        have hd_box : hX'.eigenvalues ∈ boxIcc n a b :=
          mem_boxIcc.mpr fun i ↦
            Set.Ioo_subset_Icc_self (mem_spectralDomain_iff_eigenvalues.mp hX i)
        have hcomp := (L.continuous.tendsto (f hX'.eigenvalues)).comp
          (((tendstoUniformlyOn_mvBernsteinBox hab hbox_sub hf_c1).tendsto_at hd_box).comp
            (tendsto_add_atTop_nat 1))
        have hval : L (f hX'.eigenvalues) = spectralLiftSymm f X := by
          ext r c; simp only [L, toMatrix_diagConjCLM, toMatrix_spectralLiftSymm]
          exact congrFun (congrFun (spectralLift_eq_orthogonal_conj hf_eq
            hX'.eigenvectorUnitary.property (spectral_decomp X.isSymm_toMatrix)
            fun i ↦ hIcc_sub (mem_boxIcc.mp hd_box i)).symm r) c
        rw [hval] at hcomp; refine hcomp.congr' (Eventually.of_forall fun m ↦ ?_)
        ext r c; simp only [Function.comp_apply, L, toMatrix_diagConjCLM,
          toMatrix_spectralLiftSymm]
        exact congrFun (congrFun (spectralLift_eq_orthogonal_conj (hp_eq m)
          hX'.eigenvectorUnitary.property (spectral_decomp X.isSymm_toMatrix)
          fun _ ↦ Set.mem_univ _).symm r) c
      have hfd_unif : TendstoUniformlyOn (fun m x ↦ fderiv ℝ (p m) x)
          (fderiv ℝ f) atTop (boxIcc n a b) := fun u hu ↦
        (tendsto_add_atTop_nat 1).eventually
          (tendstoUniformlyOn_fderiv_mvBernsteinBox hab hU_open hbox_sub hf_c1 u hu)
      have hbound : ∀ {m : ℕ} {δ : ℝ} {X : SymmFrobenius (Fin n)} {U : Matrix (Fin n) (Fin n) ℝ}
          {d : Fin n → ℝ}, 0 ≤ δ → U ∈ unitaryGroup (Fin n) ℝ →
          X.toMatrix = U * diagonal d * Uᵀ → d ∈ boxIcc n a b →
          (∀ x ∈ boxIcc n a b, dist (fderiv ℝ (p m) x) (fderiv ℝ f x) < δ) →
          dist (fderiv ℝ (spectralLiftSymm (p m)) X) (spectralLiftDerivCLM f U d) ≤
            ((n : ℝ) + 2) * δ := fun {m δ X U d} hδ hU hX hd_box hm ↦ by
        have hM : ∀ x ∈ boxIcc n a b, ‖fderiv ℝ (p m - f) x‖ ≤ δ := fun x hx ↦ by
          rw [fderiv_sub (hp_diff m x) (hf_diff x (hbox_sub hx)), ← dist_eq_norm]
          exact (hm x hx).le
        rw [dist_eq_norm, (hderiv_pm m X U d hU hX).fderiv,
          ← spectralLiftDerivCLM_sub U (hp_diff m d) (hf_diff d (hbox_sub hd_box))]
        exact opNorm_spectralLiftDerivCLM_le hbox_sub
          (((hp_eq m).mono (Set.subset_univ S)).sub hf_eq)
          (fun x hx ↦ (hp_diff m x).sub (hf_diff x hx)) hδ hM hU hd_box
      have hclose : ∀ {X : SymmFrobenius (Fin n)} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ},
          U ∈ unitaryGroup (Fin n) ℝ → X.toMatrix = U * diagonal d * Uᵀ → d ∈ boxIcc n a b →
          Tendsto (fun m ↦ fderiv ℝ (spectralLiftSymm (p m)) X) atTop
            (𝓝 (spectralLiftDerivCLM f U d)) := fun {X U d} hU hX hd_box ↦ by
        rw [Metric.tendsto_atTop]; intro ε hε
        let δ := ε / (2 * ((n : ℝ) + 2)); have hδ : 0 < δ := by positivity
        obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hfd_unif δ hδ).exists_forall_of_atTop
        refine ⟨N, fun m hm ↦ (hbound hδ.le hU hX hd_box fun x hx ↦ ?_).trans_lt ?_⟩
        · rw [dist_comm]; exact hN m hm x hx
        · have hδ_eq : ((n : ℝ) + 2) * δ = ε / 2 := by dsimp [δ]; field_simp
          rw [hδ_eq]; exact half_lt_self hε
      have htend_deriv : TendstoUniformlyOn (fun m X ↦ fderiv ℝ (spectralLiftSymm (p m)) X)
          (fun X ↦ spectralLiftDerivCLM f X.isHermitian_toMatrix.eigenvectorUnitary
            X.isHermitian_toMatrix.eigenvalues) atTop Ω := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        let δ := ε / (2 * ((n : ℝ) + 2)); have hδ : 0 < δ := by positivity
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfd_unif δ hδ] with m hm X hX
        let hX' := X.isHermitian_toMatrix
        have hd_box : hX'.eigenvalues ∈ boxIcc n a b :=
          mem_boxIcc.mpr fun i ↦
            Set.Ioo_subset_Icc_self (mem_spectralDomain_iff_eigenvalues.mp hX i)
        rw [dist_comm]
        refine (hbound hδ.le hX'.eigenvectorUnitary.property (spectral_decomp X.isSymm_toMatrix)
          hd_box fun x hx ↦ ?_).trans_lt ?_
        · rw [dist_comm]; exact hm x hx
        · have hδ_eq : ((n : ℝ) + 2) * δ = ε / 2 := by dsimp [δ]; field_simp
          rw [hδ_eq]; exact half_lt_self hε
      have hfd_all : ∀ X ∈ Ω, HasFDerivAt (spectralLiftSymm f)
          (spectralLiftDerivCLM f X.isHermitian_toMatrix.eigenvectorUnitary
            X.isHermitian_toMatrix.eigenvalues) X := fun X hX ↦
        hasFDerivAt_of_tendstoUniformlyOn (f := fun m ↦ spectralLiftSymm (p m))
          hΩ_open htend_deriv
          (fun m Y _ ↦ (((hp_cd m).differentiable (by simp)) Y).hasFDerivAt) htend_f hX
      have hcont_Ω : ContinuousOn (fderiv ℝ (spectralLiftSymm f)) Ω :=
        (htend_deriv.continuousOn (Eventually.of_forall fun m ↦
          (((hp_cd m).continuous_fderiv (by simp)).continuousOn : ContinuousOn _ Ω)).frequently
          ).congr fun X hX ↦ (hfd_all X hX).fderiv
      refine ⟨Ω, hΩ_open, hA₀_oo, hΩ_sub, fun U₀ d₀ hU₀ hA₀_eq _ ↦ ?_⟩
      have hd₀_box : d₀ ∈ boxIcc n a b := mem_boxIcc.mpr fun i ↦ by
        have hi : d₀ i ∈ spectrum ℝ A₀.toMatrix := by
          rw [hA₀_eq, spectrum_conj_orthogonal hU₀, _root_.spectrum_diagonal]; exact ⟨i, rfl⟩
        exact Set.Ioo_subset_Icc_self (mem_spectralDomain.mp hA₀_oo hi)
      have hlim_eq : fderiv ℝ (spectralLiftSymm f) A₀ = spectralLiftDerivCLM f U₀ d₀ := by
        have ht_lim := htend_deriv.tendsto_at hA₀_oo
        rw [← (hfd_all A₀ hA₀_oo).fderiv] at ht_lim
        exact tendsto_nhds_unique ht_lim (hclose hU₀ hA₀_eq hd₀_box)
      exact ⟨(hfd_all A₀ hA₀_oo).congr_fderiv ((hfd_all A₀ hA₀_oo).fderiv.symm.trans hlim_eq),
        hcont_Ω.continuousAt (hΩ_open.mem_nhds hA₀_oo)⟩
    refine ⟨fun {A U d} hU hA hd ↦ ?_, fun A hA ↦ ?_⟩
    · have hA_mem : A ∈ spectralDomain (Fin n) S := by
        rw [mem_spectralDomain, hA, spectrum_conj_orthogonal hU]
        exact spectrum_diagonal_subset' hd
      exact ((hbox_deriv A hA_mem).choose_spec.2.2.2 _ _ hU hA hd).1
    · exact ((hbox_deriv A hA).choose_spec.2.2.2 _ A.isHermitian_toMatrix.eigenvalues
        A.isHermitian_toMatrix.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix)
        (mem_spectralDomain_iff_eigenvalues.mp hA)).2.continuousWithinAt

private noncomputable def reindexSymm {ι : Type*} {n : ℕ} [Fintype ι] (e : ι ≃ Fin n) :
    SymmFrobenius ι ≃L[ℝ] SymmFrobenius (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ SymmFrobenius.ofIsSymm (A.toMatrix.reindex e e)
        (by ext i j; simp [A.toMatrix_apply_comm])
      invFun := fun B ↦ SymmFrobenius.ofIsSymm (B.toMatrix.reindex e.symm e.symm)
        (by ext i j; simp [B.toMatrix_apply_comm])
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun B ↦ by ext i j; simp }

@[simp] private lemma toMatrix_reindexSymm {ι : Type*} {n : ℕ} [Fintype ι] (e : ι ≃ Fin n)
    (A : SymmFrobenius ι) : (reindexSymm e A).toMatrix = A.toMatrix.reindex e e := rfl

@[simp] private lemma toMatrix_reindexSymm_symm {ι : Type*} {n : ℕ} [Fintype ι] (e : ι ≃ Fin n)
    (B : SymmFrobenius (Fin n)) :
    ((reindexSymm e).symm B).toMatrix = B.toMatrix.reindex e.symm e.symm := rfl

private lemma reindex_mem_unitaryGroup {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) :
    U.reindex e e ∈ unitaryGroup (Fin n) ℝ := by
  rw [mem_unitaryGroup_iff]
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  calc (U.reindex e e) * (U.reindex e e)ᵀ = (U.reindex e e) * (Uᵀ.reindex e e) := by ext i j; simp
    _ = (U * Uᵀ).reindex e e := ((Matrix.reindexRingEquiv ℝ e).map_mul U Uᵀ).symm
    _ = 1 := by rw [unitary_mul_transpose' hU]; exact (Matrix.reindexRingEquiv ℝ e).map_one

private lemma reindex_conj_diagonal {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) {A : SymmFrobenius ι} {U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : A.toMatrix = U * diagonal d * Uᵀ) :
    (reindexSymm e A).toMatrix = (U.reindex e e) * diagonal (d ∘ e.symm) * (U.reindex e e)ᵀ := by
  ext r c
  have h1 := congrFun (congrFun hA (e.symm r)) (e.symm c)
  change A.toMatrix (e.symm r) (e.symm c) = _; rw [h1]
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, Function.comp_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]
  refine congrArg (· * _) (Finset.sum_congr rfl fun l' _ ↦ ?_); simp [e.symm.injective.eq_iff]

private lemma isPermEquivariantOn_reindex {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf : IsPermEquivariantOn f S) :
    IsPermEquivariantOn (fun x ↦ f (x ∘ e) ∘ e.symm) S := fun σ x hx ↦ by
  let τ : Equiv.Perm ι := (e.trans σ).trans e.symm
  have hxτ : (x ∘ σ) ∘ e = (x ∘ e) ∘ τ := by ext i; simp [τ]
  ext j; simp only [Function.comp_apply, hxτ, hf τ (x ∘ e) fun i ↦ hx (e i), τ]; simp

private lemma contDiffOn_reindex_fin {ι : Type*} {n : ℕ} [Fintype ι] (e : ι ≃ Fin n)
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S}) :
    ContDiffOn ℝ 1 (fun x : Fin n → ℝ ↦ f (x ∘ e) ∘ e.symm) {x : Fin n → ℝ | ∀ j, x j ∈ S} :=
  (permReindexCLE e).symm.contDiff.comp_contDiffOn
    (hf_c1.comp (permReindexCLE e).contDiff.contDiffOn fun _ hx ↦
      show ∀ i, permReindexCLE e _ i ∈ S from fun i ↦ hx (e i))

private lemma reindex_spectralLiftSymm_eq {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hf_eq : IsPermEquivariantOn f S)
    {X : SymmFrobenius ι} (hX : X ∈ spectralDomain ι S) :
    (reindexSymm e).symm (spectralLiftSymm (fun x ↦ f (x ∘ e) ∘ e.symm) (reindexSymm e X)) =
      spectralLiftSymm f X := by
  let f_fin : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ f (x ∘ e) ∘ e.symm
  let hX' := X.isHermitian_toMatrix; let dX := hX'.eigenvalues
  have hdX : ∀ k, dX k ∈ S := fun k ↦ mem_spectralDomain_iff_eigenvalues.mp hX k
  have hspec_fin := spectralLift_eq_orthogonal_conj (isPermEquivariantOn_reindex e hf_eq)
    (reindex_mem_unitaryGroup e hX'.eigenvectorUnitary.property)
    (reindex_conj_diagonal e (spectral_decomp X.isSymm_toMatrix))
    fun k ↦ by simpa using hdX (e.symm k)
  have hspec_X := spectralLift_eq_orthogonal_conj hf_eq hX'.eigenvectorUnitary.property
    (spectral_decomp X.isSymm_toMatrix) hdX
  have hd_eq : (hX'.eigenvalues ∘ e.symm) ∘ e = hX'.eigenvalues :=
    funext fun a ↦ congrArg hX'.eigenvalues (e.symm_apply_apply a)
  ext i j
  simp only [toMatrix_reindexSymm_symm, toMatrix_spectralLiftSymm, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  change (spectralLift f_fin (reindexSymm e X).toMatrix) (e i) (e j) =
    (spectralLift f X.toMatrix) i j
  rw [hspec_fin, hspec_X]
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, Function.comp_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]; simp only [e.symm_apply_apply]
  refine congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ ?_)
  simp only [e.injective.eq_iff, hd_eq]

/-- **Daleckii–Krein Fréchet derivative of `Matrix.spectralLiftSymm`**: if `S ⊆ ℝ` is open and
convex, `f` is permutation-equivariant and $C^1$ on `S^ι`, and `A.toMatrix = U * diagonal d * Uᵀ`
with `U ∈ unitaryGroup ι ℝ` and `∀ i, d i ∈ S`, then `spectralLiftSymm f` has Fréchet derivative
`spectralLiftDerivCLM f U d` at `A`. -/
theorem hasFDerivAt_spectralLiftSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hf_equiv : IsPermEquivariantOn f S) (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S})
    {A : SymmFrobenius ι} {U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hU : U ∈ unitaryGroup ι ℝ) (hA : A.toMatrix = U * diagonal d * Uᵀ) (hd : ∀ i, d i ∈ S) :
    HasFDerivAt (spectralLiftSymm f) (spectralLiftDerivCLM f U d) A := by
  let n := Fintype.card ι; let e : ι ≃ Fin n := Fintype.equivFin ι
  let permE := permReindexCLE e
  let f_fin : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ f (x ∘ e) ∘ e.symm
  have hf_fin_eq := isPermEquivariantOn_reindex e hf_equiv
  have hf_fin_c1 := contDiffOn_reindex_fin e hf_c1
  let R := reindexSymm e
  have hA_mem : A ∈ spectralDomain ι S := by
    rw [mem_spectralDomain, hA, spectrum_conj_orthogonal hU]
    exact spectrum_diagonal_subset' hd
  have hconj : spectralLiftSymm f =ᶠ[𝓝 A] fun X ↦ R.symm (spectralLiftSymm f_fin (R X)) :=
    Filter.eventuallyEq_of_mem ((isOpen_spectralDomain hS_open).mem_nhds hA_mem) fun X hX ↦
      (reindex_spectralLiftSymm_eq e hf_equiv hX).symm
  have hfin := (hasFDerivAt_and_contOn_fin hS_open hS_conv hf_fin_eq hf_fin_c1).1
    (reindex_mem_unitaryGroup e hU) (reindex_conj_diagonal e hA)
    fun k ↦ by simpa using hd (e.symm k)
  refine (hconj.hasFDerivAt_iff.mpr
    (R.symm.hasFDerivAt.comp A (hfin.comp A R.hasFDerivAt))).congr_fderiv ?_
  have hf_diff : DifferentiableAt ℝ f d :=
    (hf_c1.differentiableOn (by simp) d hd).differentiableAt ((open_pi_univ hS_open).mem_nhds hd)
  have hf_fin_diff : DifferentiableAt ℝ f_fin (d ∘ e.symm) :=
    (hf_fin_c1.differentiableOn (by simp) _ fun k ↦ hd (e.symm k)).differentiableAt
      ((open_pi_univ hS_open).mem_nhds fun k ↦ hd (e.symm k))
  have hfd_fin : ∀ v : Fin n → ℝ,
      fderiv ℝ f_fin (d ∘ e.symm) v = fderiv ℝ f d (v ∘ e) ∘ e.symm := fun v ↦ by
    have hd_eq : permE (d ∘ e.symm) = d := funext fun i ↦ congrArg d (e.symm_apply_apply i)
    have hf_at : HasFDerivAt f (fderiv ℝ f d) (permE (d ∘ e.symm)) := by
      rw [hd_eq]; exact hf_diff.hasFDerivAt
    have hc : HasFDerivAt f_fin
        (permE.symm.toContinuousLinearMap.comp
          ((fderiv ℝ f d).comp permE.toContinuousLinearMap)) (d ∘ e.symm) :=
      permE.symm.hasFDerivAt.comp _ (hf_at.comp _ permE.hasFDerivAt)
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ L v)
      (hc.unique hf_fin_diff.hasFDerivAt).symm
  have hdiv_fin : ∀ i j : ι,
      spectralDividedDiff f_fin (d ∘ e.symm) (e i) (e j) = spectralDividedDiff f d i j :=
    fun i j ↦ by
      by_cases hij : d i = d j
      · have hij' : (d ∘ e.symm) (e i) = (d ∘ e.symm) (e j) := by simp [hij]
        rw [spectralDividedDiff_of_eq _ hij', spectralDividedDiff_of_eq _ hij, hfd_fin, hfd_fin]
        have hp : ∀ a : ι, (Pi.single (e a) (1 : ℝ)) ∘ e = Pi.single a 1 := fun a ↦ by
          ext k; simp [Pi.single_apply, e.injective.eq_iff]
        simp [hp i, hp j]
      · have hij' : (d ∘ e.symm) (e i) ≠ (d ∘ e.symm) (e j) := by simp [hij]
        rw [spectralDividedDiff_of_ne _ hij', spectralDividedDiff_of_ne _ hij]
        simp [f_fin, Function.comp_def]
  ext H r c
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  let M := Uᵀ * H.toMatrix * U; let M' := (U.reindex e e)ᵀ * (R H).toMatrix * (U.reindex e e)
  have h1 := toMatrix_spectralLiftDerivCLM (f := f_fin) (d := d ∘ e.symm) hS_open hf_fin_eq
    (fun k ↦ hd (e.symm k)) hf_fin_diff (U.reindex e e) (R H)
  have h2 := toMatrix_spectralLiftDerivCLM hS_open hf_equiv hd hf_diff U H
  have hM' : ∀ a b : ι, M' (e a) (e b) = M a b := fun a b ↦ by
    simp only [M', M, Matrix.mul_apply, transpose_apply, R, toMatrix_reindexSymm,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]; simp
  have hfd_M : ∀ k : ι, fderiv ℝ f_fin (d ∘ e.symm) (Matrix.diag M') (e k) =
      fderiv ℝ f d (Matrix.diag M) k := fun k ↦ by
    rw [hfd_fin, Function.comp_apply, show Matrix.diag M' ∘ e = Matrix.diag M from
      funext fun i ↦ hM' i i, e.symm_apply_apply]
  change (R.symm (spectralLiftDerivCLM f_fin (U.reindex e e) (d ∘ e.symm) (R H))).toMatrix r c =
    (spectralLiftDerivCLM f U d H).toMatrix r c
  rw [toMatrix_reindexSymm_symm, h1, h2]
  let X := diagonal (fderiv ℝ f d (Matrix.diag M)) +
    Matrix.of fun i j ↦ spectralDividedDiff f d i j * M i j
  have hX_re : (diagonal (fderiv ℝ f_fin (d ∘ e.symm) (Matrix.diag M')) +
      Matrix.of fun i j ↦ spectralDividedDiff f_fin (d ∘ e.symm) i j * M' i j) =
      X.reindex e e := by
    ext x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    by_cases hij : i = j
    · subst hij; simp [X, hfd_M, hM']
    · simp [X, hij, e.injective.eq_iff, hdiv_fin, hM']
  have hUT_re : (U.reindex e e)ᵀ = Uᵀ.reindex e e := by ext x y; rfl
  have hconj_re : (U.reindex e e) * X.reindex e e * (U.reindex e e)ᵀ =
      (U * X * Uᵀ).reindex e e := by
    rw [hUT_re]
    change Matrix.reindexRingEquiv ℝ e U * Matrix.reindexRingEquiv ℝ e X *
        Matrix.reindexRingEquiv ℝ e Uᵀ = Matrix.reindexRingEquiv ℝ e (U * X * Uᵀ)
    rw [← map_mul, ← map_mul]
  rw [hX_re, hconj_re, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, e.symm.apply_symm_apply, e.symm.apply_symm_apply]

/-- Fréchet derivative formula for `Matrix.spectralLiftSymm` at `A = U * diagonal d * Uᵀ`. -/
theorem fderiv_spectralLiftSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hf_equiv : IsPermEquivariantOn f S) (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S})
    {A : SymmFrobenius ι} {U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hU : U ∈ unitaryGroup ι ℝ) (hA : A.toMatrix = U * diagonal d * Uᵀ) (hd : ∀ i, d i ∈ S) :
    fderiv ℝ (spectralLiftSymm f) A = spectralLiftDerivCLM f U d :=
  (hasFDerivAt_spectralLiftSymm hS_open hS_conv hf_equiv hf_c1 hU hA hd).fderiv

/-- **$C^1$ regularity of `Matrix.spectralLiftSymm`**: if `S ⊆ ℝ` is open and convex and
`f : (ι → ℝ) → (ι → ℝ)` is permutation-equivariant and $C^1$ on `S^ι`, then
`Matrix.spectralLiftSymm f` is $C^1$ on `Matrix.spectralDomain ι S`. -/
theorem contDiffOn_spectralLiftSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hf_equiv : IsPermEquivariantOn f S) (hf_c1 : ContDiffOn ℝ 1 f {x | ∀ i, x i ∈ S}) :
    ContDiffOn ℝ 1 (spectralLiftSymm f) (spectralDomain ι S) := by
  have hdom_open : IsOpen (spectralDomain ι S) := isOpen_spectralDomain hS_open
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hdom_open]
  refine ⟨fun A hA ↦ (hasFDerivAt_spectralLiftSymm hS_open hS_conv hf_equiv hf_c1
    A.isHermitian_toMatrix.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix)
    (mem_spectralDomain_iff_eigenvalues.mp hA)).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  let n := Fintype.card ι; let e : ι ≃ Fin n := Fintype.equivFin ι
  let f_fin : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ f (x ∘ e) ∘ e.symm
  have hf_fin_eq := isPermEquivariantOn_reindex e hf_equiv
  have hf_fin_c1 := contDiffOn_reindex_fin e hf_c1
  let R := reindexSymm e
  have hcont_fin := (hasFDerivAt_and_contOn_fin hS_open hS_conv hf_fin_eq hf_fin_c1).2
  have hR_dom : ∀ A ∈ spectralDomain ι S, R A ∈ spectralDomain (Fin n) S := fun A hA ↦ by
    rw [mem_spectralDomain]; intro x hx
    rw [reindex_conj_diagonal e (spectral_decomp A.isSymm_toMatrix), spectrum_conj_orthogonal
      (reindex_mem_unitaryGroup e A.isHermitian_toMatrix.eigenvectorUnitary.property),
      _root_.spectrum_diagonal] at hx
    rcases hx with ⟨k, rfl⟩; exact mem_spectralDomain_iff_eigenvalues.mp hA (e.symm k)
  let postCLM : (SymmFrobenius (Fin n) →L[ℝ] SymmFrobenius (Fin n)) →L[ℝ]
      (SymmFrobenius ι →L[ℝ] SymmFrobenius ι) :=
    ((ContinuousLinearMap.compL ℝ (SymmFrobenius ι) (SymmFrobenius (Fin n))
      (SymmFrobenius ι)).flip R.toContinuousLinearMap).comp
      (ContinuousLinearMap.compL ℝ (SymmFrobenius (Fin n)) (SymmFrobenius (Fin n))
        (SymmFrobenius ι) R.symm.toContinuousLinearMap)
  refine (postCLM.continuous.comp_continuousOn
    (hcont_fin.comp R.continuous.continuousOn hR_dom)).congr fun A hA ↦ ?_
  have hconj : spectralLiftSymm f =ᶠ[𝓝 A] fun X ↦ R.symm (spectralLiftSymm f_fin (R X)) :=
    Filter.eventuallyEq_of_mem (hdom_open.mem_nhds hA) fun X hX ↦
      (reindex_spectralLiftSymm_eq e hf_equiv hX).symm
  have hdiff_RA : DifferentiableAt ℝ (spectralLiftSymm f_fin) (R A) :=
    ((hasFDerivAt_and_contOn_fin hS_open hS_conv hf_fin_eq hf_fin_c1).1
      (R A).isHermitian_toMatrix.eigenvectorUnitary.property
      (spectral_decomp (R A).isSymm_toMatrix)
      (mem_spectralDomain_iff_eigenvalues.mp (hR_dom A hA))).differentiableAt
  rw [(hconj.hasFDerivAt_iff.mpr (R.symm.hasFDerivAt.comp A
    (hdiff_RA.hasFDerivAt.comp A R.hasFDerivAt))).fderiv]
  ext H; simp [postCLM, ContinuousLinearMap.compL_apply, f_fin]

end FinAndTransfer

end Matrix
