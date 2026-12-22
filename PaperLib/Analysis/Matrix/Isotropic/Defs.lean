module

public import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Isotropic Matrix Functions, Spectral Lifts, and Rivlin–Ericksen Representation

Foundations of isotropic scalar and tensor-valued functions of real symmetric matrices:

1. **Permutation and orthogonal symmetry predicates**: `Matrix.IsPermInvariantOn`,
   `Matrix.IsPermEquivariantOn`, `Matrix.IsOrthogonalInvariantOn`,
   `Matrix.IsSpecialOrthogonalInvariantOn`, `Matrix.IsOrthogonalEquivariantOn`,
   `Matrix.IsSpecialOrthogonalEquivariantOn`, and `Matrix.IsPermEquivariantOn.apply_eq_of_eq`.
2. **Basis-independent spectral lift**: `Matrix.spectralLift`, symmetry, basis-independence
   (`Matrix.spectralLift_eq_orthogonal_conj`), orthogonal equivariance, commutation, algebraic
   laws, and agreement with `cfc`.
3. **Coaxiality and representation theorems**: coaxiality under `O(ι)` and `SO(ι)` (`dim ≥ 3`),
   spectral-lift representation, and 3D Rivlin–Ericksen representation via `Matrix.eigenEsymm`.
4. **Logarithmic strain and operator symmetrization helpers**:
   `Matrix.PosDef.cfc_log_eq_two_smul_cfc_log_sqrt` and `ContinuousLinearMap.symPart`.
5. **Non-vacuity and separation witnesses**: nontrivial `SO(3)`-equivariant quadratic map and a
   `Fin 2` `SO(2)`-equivariant counterexample whose value on a diagonal matrix is nondiagonal.

## Main declarations

- `Matrix.IsPermInvariantOn`, `Matrix.IsPermEquivariantOn`,
  `Matrix.IsPermEquivariantOn.apply_eq_of_eq`, `Matrix.IsOrthogonalInvariantOn`,
  `Matrix.IsSpecialOrthogonalInvariantOn`, `Matrix.IsOrthogonalEquivariantOn`,
  `Matrix.IsSpecialOrthogonalEquivariantOn`
- `Matrix.spectralLift`, `Matrix.isSymm_spectralLift`, `Matrix.spectralLift_mem_selfAdjoint`,
  `Matrix.spectralLift_eq_orthogonal_conj`, `Matrix.spectralLift_diagonal`,
  `Matrix.spectralLift_conj_orthogonal`, `Matrix.isOrthogonalEquivariantOn_spectralLift`,
  `Matrix.spectralLift_commute`, `Matrix.spectralLift_add`, `Matrix.spectralLift_smul`,
  `Matrix.spectralLift_id_eq`, `Matrix.spectralLift_cfc_eq`, `Matrix.spectralLift_cfc_eq_on`
- `Matrix.isDiagonal_of_isOrthogonalEquivariantOn`,
  `Matrix.isDiagonal_of_isSpecialOrthogonalEquivariantOn`, `Matrix.eigDiag`,
  `Matrix.isPermEquivariantOn_eigDiag_of_orthogonal`,
  `Matrix.isPermEquivariantOn_eigDiag_of_specialOrthogonal`,
  `Matrix.eq_spectralLift_of_isOrthogonalEquivariantOn`,
  `Matrix.eq_spectralLift_of_isSpecialOrthogonalEquivariantOn`,
  `Matrix.rivlinEricksen_exists_of_isSpecialOrthogonalEquivariantOn`,
  `Matrix.rivlinEricksen_exists_of_isOrthogonalEquivariantOn`
- `Matrix.PosDef.cfc_log_eq_two_smul_cfc_log_sqrt`,
  `Matrix.PosDef.half_smul_cfc_log_eq_cfc_log_sqrt`
- `ContinuousLinearMap.symPart`, `ContinuousLinearMap.isSelfAdjoint_symPart`,
  `ContinuousLinearMap.inner_symPart_self`, `ContinuousLinearMap.forall_inner_pos_symPart_iff`
- `Matrix.isOrthogonalEquivariantOn_sq_add_trace_smul`,
  `Matrix.exists_nontrivial_isSpecialOrthogonalEquivariantOn_fin_three`,
  `Matrix.not_isDiagonal_of_isSpecialOrthogonalEquivariantOn_fin_two`

## Source correspondence

Reusable finite-dimensional matrix analysis and continuum-mechanics foundation module.

## References

* Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel
  Ghiba, et al., *A constitutive condition for idealized isotropic Cauchy elasticity involving
  the logarithmic strain*, arXiv:2409.01811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Permutation and Orthogonal Symmetry Predicates -/

section PermPredicates

/-- Scalar permutation invariance on `S`: `w (x ∘ σ) = w x` whenever `∀ i, x i ∈ S`. -/
def IsPermInvariantOn {ι : Type*} (w : (ι → ℝ) → ℝ) (S : Set ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, ∀ x : ι → ℝ, (∀ i, x i ∈ S) → w (x ∘ σ) = w x

theorem isPermInvariantOn_def {ι : Type*} (w : (ι → ℝ) → ℝ) (S : Set ℝ) : IsPermInvariantOn w S =
    (∀ σ : Equiv.Perm ι, ∀ x : ι → ℝ, (∀ i, x i ∈ S) → w (x ∘ σ) = w x) := rfl

@[simp, grind =] theorem isPermInvariantOn_iff {ι : Type*} {w : (ι → ℝ) → ℝ} {S : Set ℝ} :
    IsPermInvariantOn w S ↔ ∀ σ : Equiv.Perm ι, ∀ x, (∀ i, x i ∈ S) → w (x ∘ σ) = w x := Iff.rfl

/-- Domain monotonicity for `Matrix.IsPermInvariantOn`. -/
theorem IsPermInvariantOn.mono {ι : Type*} {w : (ι → ℝ) → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hw : IsPermInvariantOn w T) : IsPermInvariantOn w S := fun σ x hx ↦ hw σ x fun i ↦ hST (hx i)

/-- Tuple permutation equivariance on `S`: `f (x ∘ σ) = f x ∘ σ` whenever `∀ i, x i ∈ S`. -/
def IsPermEquivariantOn {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (S : Set ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, ∀ x : ι → ℝ, (∀ i, x i ∈ S) → f (x ∘ σ) = f x ∘ σ

theorem isPermEquivariantOn_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (S : Set ℝ) :
    IsPermEquivariantOn f S =
      (∀ σ : Equiv.Perm ι, ∀ x : ι → ℝ, (∀ i, x i ∈ S) → f (x ∘ σ) = f x ∘ σ) := rfl

@[simp, grind =] theorem isPermEquivariantOn_iff {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ} :
    IsPermEquivariantOn f S ↔ ∀ σ : Equiv.Perm ι, ∀ x, (∀ i, x i ∈ S) → f (x ∘ σ) = f x ∘ σ :=
  Iff.rfl

/-- Domain monotonicity for `Matrix.IsPermEquivariantOn`. -/
theorem IsPermEquivariantOn.mono {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)} {S T : Set ℝ} (hST : S ⊆ T)
    (hf : IsPermEquivariantOn f T) : IsPermEquivariantOn f S :=
  fun σ x hx ↦ hf σ x fun i ↦ hST (hx i)

/-- Indistinguishability of repeated coordinates: if `f` is permutation-equivariant on `S`,
`∀ k, x k ∈ S`, and `x i = x j`, then `f x i = f x j`. -/
theorem IsPermEquivariantOn.apply_eq_of_eq {ι : Type*} {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) {x : ι → ℝ} (hx : ∀ k, x k ∈ S) {i j : ι} (hij : x i = x j) :
    f x i = f x j := by
  classical
  let σ : Equiv.Perm ι := Equiv.swap i j
  have hcomp : x ∘ σ = x := by
    ext k; rcases eq_or_ne k i with rfl | hki
    · simpa [σ] using hij.symm
    · rcases eq_or_ne k j with rfl | hkj
      · simpa [σ] using hij
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have heq := congrFun (hf σ x hx) i; rw [hcomp] at heq; simpa [σ] using heq

end PermPredicates

section OrthogonalPredicates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonal invariance on `S`: `W (Q * A * Qᵀ) = W A` for `Q ∈ orthogonalGroup ι ℝ`,
symmetric `A`, and `spectrum ℝ A ⊆ S`. -/
def IsOrthogonalInvariantOn (W : Matrix ι ι ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
    A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A

theorem isOrthogonalInvariantOn_def (W : Matrix ι ι ℝ → ℝ) (S : Set ℝ) :
    IsOrthogonalInvariantOn W S = (∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
      A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A) := rfl

@[simp, grind =] theorem isOrthogonalInvariantOn_iff {W : Matrix ι ι ℝ → ℝ} {S : Set ℝ} :
    IsOrthogonalInvariantOn W S ↔ ∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
      A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A := Iff.rfl

/-- Domain monotonicity for `Matrix.IsOrthogonalInvariantOn`. -/
theorem IsOrthogonalInvariantOn.mono {W : Matrix ι ι ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hW : IsOrthogonalInvariantOn W T) : IsOrthogonalInvariantOn W S :=
  fun Q hQ A hA hspec ↦ hW Q hQ A hA (hspec.trans hST)

/-- Special-orthogonal invariance on `S`: `W (Q * A * Qᵀ) = W A` for
`Q ∈ specialOrthogonalGroup ι ℝ`, symmetric `A`, and `spectrum ℝ A ⊆ S`. -/
def IsSpecialOrthogonalInvariantOn (W : Matrix ι ι ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
    A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A

theorem isSpecialOrthogonalInvariantOn_def (W : Matrix ι ι ℝ → ℝ) (S : Set ℝ) :
    IsSpecialOrthogonalInvariantOn W S = (∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ,
      ∀ A : Matrix ι ι ℝ, A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A) := rfl

@[simp, grind =] theorem isSpecialOrthogonalInvariantOn_iff {W : Matrix ι ι ℝ → ℝ}
    {S : Set ℝ} : IsSpecialOrthogonalInvariantOn W S ↔ ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ,
      ∀ A : Matrix ι ι ℝ, A.IsSymm → spectrum ℝ A ⊆ S → W (Q * A * Qᵀ) = W A := Iff.rfl

/-- Domain monotonicity for `Matrix.IsSpecialOrthogonalInvariantOn`. -/
theorem IsSpecialOrthogonalInvariantOn.mono {W : Matrix ι ι ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hW : IsSpecialOrthogonalInvariantOn W T) : IsSpecialOrthogonalInvariantOn W S :=
  fun Q hQ A hA hspec ↦ hW Q hQ A hA (hspec.trans hST)

/-- Orthogonal invariance implies special-orthogonal invariance. -/
theorem IsOrthogonalInvariantOn.isSpecialOrthogonalInvariantOn {W : Matrix ι ι ℝ → ℝ}
    {S : Set ℝ} (hW : IsOrthogonalInvariantOn W S) : IsSpecialOrthogonalInvariantOn W S :=
  fun Q hQ A hA hspec ↦ hW Q (Matrix.specialUnitaryGroup_le_unitaryGroup hQ) A hA hspec

/-- Orthogonal equivariance on `S`: `Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ` for
`Q ∈ orthogonalGroup ι ℝ`, symmetric `A`, and `spectrum ℝ A ⊆ S`. -/
def IsOrthogonalEquivariantOn (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : Prop :=
  ∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
    A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ

theorem isOrthogonalEquivariantOn_def (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) :
    IsOrthogonalEquivariantOn Φ S = (∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
      A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ) := rfl

@[simp, grind =] theorem isOrthogonalEquivariantOn_iff {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ}
    {S : Set ℝ} : IsOrthogonalEquivariantOn Φ S ↔ ∀ Q ∈ Matrix.orthogonalGroup ι ℝ,
      ∀ A : Matrix ι ι ℝ, A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ := Iff.rfl

/-- Domain monotonicity for `Matrix.IsOrthogonalEquivariantOn`. -/
theorem IsOrthogonalEquivariantOn.mono {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S T : Set ℝ}
    (hST : S ⊆ T) (hΦ : IsOrthogonalEquivariantOn Φ T) : IsOrthogonalEquivariantOn Φ S :=
  fun Q hQ A hA hspec ↦ hΦ Q hQ A hA (hspec.trans hST)

/-- Special-orthogonal equivariance on `S`: `Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ` for
`Q ∈ specialOrthogonalGroup ι ℝ`, symmetric `A`, and `spectrum ℝ A ⊆ S`. -/
def IsSpecialOrthogonalEquivariantOn (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) : Prop :=
  ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
    A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ

theorem isSpecialOrthogonalEquivariantOn_def (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (S : Set ℝ) :
    IsSpecialOrthogonalEquivariantOn Φ S = (∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ,
      ∀ A : Matrix ι ι ℝ, A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ) := rfl

@[simp, grind =] theorem isSpecialOrthogonalEquivariantOn_iff
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} : IsSpecialOrthogonalEquivariantOn Φ S ↔
      ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ A : Matrix ι ι ℝ,
        A.IsSymm → spectrum ℝ A ⊆ S → Φ (Q * A * Qᵀ) = Q * Φ A * Qᵀ := Iff.rfl

/-- Domain monotonicity for `Matrix.IsSpecialOrthogonalEquivariantOn`. -/
theorem IsSpecialOrthogonalEquivariantOn.mono {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S T : Set ℝ}
    (hST : S ⊆ T) (hΦ : IsSpecialOrthogonalEquivariantOn Φ T) :
    IsSpecialOrthogonalEquivariantOn Φ S := fun Q hQ A hA hspec ↦ hΦ Q hQ A hA (hspec.trans hST)

/-- Orthogonal equivariance implies special-orthogonal equivariance. -/
theorem IsOrthogonalEquivariantOn.isSpecialOrthogonalEquivariantOn
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ : IsOrthogonalEquivariantOn Φ S) :
    IsSpecialOrthogonalEquivariantOn Φ S :=
  fun Q hQ A hA hspec ↦ hΦ Q (Matrix.specialUnitaryGroup_le_unitaryGroup hQ) A hA hspec

end OrthogonalPredicates

/-! ### Private Orthogonal Conjugation and Spectral Helpers -/

section Helpers

private lemma isSymm_orthogonal_conj {ι : Type*} [Fintype ι] {Q D : Matrix ι ι ℝ}
    (hD : D.IsSymm) : (Q * D * Qᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hD.eq, Matrix.mul_assoc]

private lemma exists_perm_of_prod_X_sub_C_eq {ι : Type*} [Fintype ι] {d₁ d₂ : ι → ℝ}
    (hprod : (∏ i : ι, (X - C (d₁ i))) = ∏ i : ι, (X - C (d₂ i))) :
    ∃ σ : Equiv.Perm ι, d₂ = d₁ ∘ σ := by
  classical
  have hmk (d : ι → ℝ) : (∏ i : ι, (X - C (d i))).roots = Multiset.map d Finset.univ.val := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots : Multiset.map d₁ Finset.univ.val = Multiset.map d₂ Finset.univ.val := by
    rw [← hmk d₁, ← hmk d₂, hprod]
  have hcard : ∀ t : ℝ, Fintype.card {i : ι // d₂ i = t} = Fintype.card {i : ι // d₁ i = t} :=
    fun t ↦ by
      have hc := congrArg (Multiset.count t) hroots; simp only [Multiset.count_map] at hc
      have hcnt (g : ι → ℝ) : (Finset.univ.val.filter (fun i ↦ t = g i)).card =
          Fintype.card {i : ι // g i = t} := by
        rw [Fintype.card_subtype]; change (Finset.univ.val.filter (fun i ↦ t = g i)).card =
          (Finset.univ.filter (fun i ↦ g i = t)).card; congr 1; ext i; simp [eq_comm]
      rw [← hcnt d₁, ← hcnt d₂, hc]
  let e : (t : ℝ) → {i : ι // d₂ i = t} ≃ {i : ι // d₁ i = t} :=
    fun t ↦ Fintype.equivOfCardEq (hcard t)
  refine ⟨(Equiv.sigmaFiberEquiv d₂).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d₁)), ?_⟩
  ext i; simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact ((e (d₂ i)) ⟨i, rfl⟩).property.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unitary_mul_transpose_self {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_self {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma spectral_eq_orthogonal_conj {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    let hH := isHermitian_iff_isSymm.mpr hA
    A = (hH.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (isHermitian_iff_isSymm.mpr hA).spectral_theorem

private lemma orthogonal_conj_diagonal_pow {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ)
    (d : ι → ℝ) (m : ℕ) : (Q * diagonal d * Qᵀ) ^ m = Q * diagonal (fun i ↦ d i ^ m) * Qᵀ := by
  induction m with
  | zero => simp [unitary_mul_transpose_self hQ]
  | succ m ih =>
    rw [pow_succ, ih]
    calc Q * diagonal (fun i ↦ d i ^ m) * Qᵀ * (Q * diagonal d * Qᵀ)
        = Q * (diagonal (fun i ↦ d i ^ m) * diagonal d) * Qᵀ := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,
              unitary_transpose_mul_self hQ, Matrix.one_mul]
      _ = Q * diagonal (fun i ↦ d i ^ (m + 1)) * Qᵀ := by
            rw [diagonal_mul_diagonal]; simp only [← pow_succ]

private lemma aeval_orthogonal_conj_diagonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ)
    (d : ι → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Q * diagonal d * Qᵀ) p = Q * diagonal (fun i ↦ p.eval (d i)) * Qᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial n c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      orthogonal_conj_diagonal_pow hQ d n, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, eval_monomial]

private lemma signFlipDiag_mem_orthogonalGroup (s : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    diagonal s ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; by_cases hij : i = j
  · subst hij; rcases hs i with h | h <;> simp [h]
  · simp [hij]

private lemma signFlipDiag_conj_diagonal (s d : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    diagonal s * diagonal d * (diagonal s)ᵀ = diagonal d := by
  rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; rcases hs i with h | h <;> simp [h]

private lemma det_signFlipSingle (k : ι) :
    (diagonal (fun r : ι ↦ if r = k then (-1 : ℝ) else 1)).det = -1 := by
  rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  rw [Finset.prod_eq_one fun x hx ↦ by simp [Finset.ne_of_mem_erase hx], mul_one]

private lemma transpose_mem_specialOrthogonalGroup {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup ι ℝ) : Qᵀ ∈ Matrix.specialOrthogonalGroup ι ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨transpose_mem_unitaryGroup_iff.mpr hQ.1,
    by rw [det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2⟩

private lemma spectrum_diagonal_subset {d : ι → ℝ} {S : Set ℝ} (hd : ∀ i, d i ∈ S) :
    spectrum ℝ (diagonal d) ⊆ S := by
  intro x hx; rw [_root_.spectrum_diagonal] at hx; rcases hx with ⟨i, rfl⟩; exact hd i

end Helpers

/-! ### 2. Basis-Independent Spectral Lift -/

section SpectralLift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Basis-independent spectral lift of `f : (ι → ℝ) → (ι → ℝ)` to real matrices, defined on
symmetric matrices as `U * diagonal (f d) * Uᵀ` in any eigenbasis `(U, d)` of `A` (and `0` if
`¬ A.IsSymm`). Independent of eigenbasis choice whenever `IsPermEquivariantOn f S` and
`spectrum ℝ A ⊆ S`. -/
noncomputable def spectralLift (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if hA : A.IsSymm then
    let hH := isHermitian_iff_isSymm.mpr hA
    (hH.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (f hH.eigenvalues) *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
  else 0

theorem spectralLift_def (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    spectralLift f A = if hA : A.IsSymm then
      let hH := isHermitian_iff_isSymm.mpr hA
      (hH.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (f hH.eigenvalues) *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
    else 0 := rfl

@[simp] theorem spectralLift_of_not_isSymm (f : (ι → ℝ) → (ι → ℝ)) {A : Matrix ι ι ℝ}
    (hA : ¬ A.IsSymm) : spectralLift f A = 0 := by simp only [spectralLift_def, hA, ↓reduceDIte]

private lemma spectralLift_eq_of_isSymm (f : (ι → ℝ) → (ι → ℝ)) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    spectralLift f A = ((isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (f (isHermitian_iff_isSymm.mpr hA).eigenvalues) *
      ((isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simp only [spectralLift_def, hA, ↓reduceDIte]

/-- Every value of `Matrix.spectralLift` is symmetric. -/
theorem isSymm_spectralLift (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    (spectralLift f A).IsSymm := by
  by_cases hA : A.IsSymm
  · rw [spectralLift_eq_of_isSymm f hA]; exact isSymm_orthogonal_conj (isSymm_diagonal _)
  · simp [hA]

/-- Every value of `Matrix.spectralLift` belongs to `selfAdjoint (Matrix ι ι ℝ)`. -/
theorem spectralLift_mem_selfAdjoint (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    spectralLift f A ∈ selfAdjoint (Matrix ι ι ℝ) :=
  isHermitian_iff_isSelfAdjoint.mp (isHermitian_iff_isSymm.mpr (isSymm_spectralLift f A))

/-- **Basis-independence of `Matrix.spectralLift`.** If `IsPermEquivariantOn f S`,
`Q ∈ unitaryGroup ι ℝ`, `A = Q * diagonal d * Qᵀ`, and `∀ i, d i ∈ S`, then
`spectralLift f A = Q * diagonal (f d) * Qᵀ`. -/
theorem spectralLift_eq_orthogonal_conj {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) {A Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hQ : Q ∈ unitaryGroup ι ℝ) (hA : A = Q * diagonal d * Qᵀ) (hd : ∀ i, d i ∈ S) :
    spectralLift f A = Q * diagonal (f d) * Qᵀ := by
  have hSymm : A.IsSymm := hA ▸ isSymm_orthogonal_conj (isSymm_diagonal d)
  rw [spectralLift_eq_of_isSymm f hSymm]
  let hH := isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary; let μ : ι → ℝ := hH.eigenvalues
  have hchar : (∏ i : ι, (X - C (d i))) = ∏ i : ι, (X - C (μ i)) := by
    have h1 : A.charpoly = (diagonal d).charpoly := by
      rw [hA, charpoly_mul_comm, ← Matrix.mul_assoc, unitary_transpose_mul_self hQ, Matrix.one_mul]
    rw [← charpoly_diagonal d, ← h1]; exact hH.charpoly_eq
  obtain ⟨σ, hμ⟩ := exists_perm_of_prod_X_sub_C_eq hchar
  have hfμ : f μ = f d ∘ σ := by rw [hμ]; exact hf σ d hd
  let g : ℝ → ℝ := fun t ↦ if ht : ∃ i : ι, d i = t then f d ht.choose else 0
  have hg : ∀ i : ι, g (d i) = f d i := fun i ↦ by
    have hex : ∃ k : ι, d k = d i := ⟨i, rfl⟩
    simp only [g, hex, ↓reduceDIte]; exact hf.apply_eq_of_eq hd hex.choose_spec
  let p : ℝ[X] := Lagrange.interpolate (Finset.univ.image d) id g
  have hp_d : ∀ i : ι, p.eval (d i) = f d i := fun i ↦ by
    simpa only [id_eq] using (Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
      (Finset.mem_image_of_mem d (Finset.mem_univ i))).trans (hg i)
  have hp_μ : ∀ i : ι, p.eval (μ i) = f μ i := fun i ↦ by
    rw [hfμ, Function.comp_apply, ← hp_d (σ i), hμ, Function.comp_apply]
  have h1 : Polynomial.aeval A p = U * diagonal (f μ) * Uᵀ := by
    conv_lhs => rw [spectral_eq_orthogonal_conj hSymm]
    rw [aeval_orthogonal_conj_diagonal hH.eigenvectorUnitary.property μ p]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hp_μ]
  have h2 : Polynomial.aeval A p = Q * diagonal (f d) * Qᵀ := by
    conv_lhs => rw [hA]; rw [aeval_orthogonal_conj_diagonal hQ d p]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hp_d]
  exact h1.symm.trans h2

/-- Evaluating `Matrix.spectralLift` on a diagonal matrix with spectrum in `S`. -/
theorem spectralLift_diagonal {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) {d : ι → ℝ} (hd : ∀ i, d i ∈ S) :
    spectralLift f (diagonal d) = diagonal (f d) := by
  simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
    spectralLift_eq_orthogonal_conj hf (OneMemClass.one_mem _) (by simp) hd

/-- Orthogonal equivariance of `Matrix.spectralLift` under conjugation by
`Q ∈ Matrix.orthogonalGroup ι ℝ`. -/
theorem spectralLift_conj_orthogonal {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) {Q A : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hA : A.IsSymm) (hspec : spectrum ℝ A ⊆ S) :
    spectralLift f (Q * A * Qᵀ) = Q * spectralLift f A * Qᵀ := by
  let hH := isHermitian_iff_isSymm.mpr hA; let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hQAQT : Q * A * Qᵀ = (Q * U) * diagonal hH.eigenvalues * (Q * U)ᵀ := by
    conv_lhs => rw [spectral_eq_orthogonal_conj hA]
    rw [transpose_mul]; simp only [Matrix.mul_assoc]; rfl
  have hd : ∀ i, hH.eigenvalues i ∈ S := fun i ↦ hspec (hH.eigenvalues_mem_spectrum_real i)
  rw [spectralLift_eq_orthogonal_conj hf (Submonoid.mul_mem _ hQ hH.eigenvectorUnitary.property)
    hQAQT hd, spectralLift_eq_of_isSymm f hA, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A permutation-equivariant tuple map on `S` lifts to an orthogonally equivariant matrix map
on `S`. -/
theorem isOrthogonalEquivariantOn_spectralLift {f : (ι → ℝ) → (ι → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) : IsOrthogonalEquivariantOn (spectralLift f) S :=
  fun _ hQ _ hA hspec ↦ spectralLift_conj_orthogonal hf hQ hA hspec

/-- `Matrix.spectralLift f A` commutes with `A`. -/
theorem spectralLift_commute (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    spectralLift f A * A = A * spectralLift f A := by
  by_cases hA : A.IsSymm
  · let hH := isHermitian_iff_isSymm.mpr hA; let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hAU : A = U * diagonal hH.eigenvalues * Uᵀ := spectral_eq_orthogonal_conj hA
    have hUTU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary.property
    rw [spectralLift_eq_of_isSymm f hA]; conv_lhs => rhs; rw [hAU]
    conv_rhs => lhs; rw [hAU]
    calc U * diagonal (f hH.eigenvalues) * Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ)
        = U * (diagonal (f hH.eigenvalues) * diagonal hH.eigenvalues) * Uᵀ := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul]
      _ = U * (diagonal hH.eigenvalues * diagonal (f hH.eigenvalues)) * Uᵀ := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal, show
              (fun i ↦ f hH.eigenvalues i * hH.eigenvalues i) =
                fun i ↦ hH.eigenvalues i * f hH.eigenvalues i from funext fun i ↦ mul_comm _ _]
      _ = U * diagonal hH.eigenvalues * Uᵀ * (U * diagonal (f hH.eigenvalues) * Uᵀ) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul]
  · simp [hA]

/-- Pointwise addition of tuple maps is preserved by `Matrix.spectralLift`. -/
theorem spectralLift_add (f g : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    spectralLift (f + g) A = spectralLift f A + spectralLift g A := by
  by_cases hA : A.IsSymm
  · simp only [spectralLift_eq_of_isSymm _ hA]
    rw [show diagonal ((f + g) _) = diagonal (f _) + diagonal (g _) from
      (diagonal_add _ _).symm, Matrix.mul_add, Matrix.add_mul]
  · simp [hA]

/-- Scalar multiplication of tuple maps is preserved by `Matrix.spectralLift`. -/
theorem spectralLift_smul (c : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) :
    spectralLift (c • f) A = c • spectralLift f A := by
  by_cases hA : A.IsSymm
  · simp only [spectralLift_eq_of_isSymm _ hA, Pi.smul_apply, diagonal_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  · simp [hA]

/-- Lifting the identity tuple map recovers every real symmetric matrix. -/
theorem spectralLift_id_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) : spectralLift id A = A := by
  rw [spectralLift_eq_of_isSymm id hA]; exact (spectral_eq_orthogonal_conj hA).symm

/-- Local-domain variant of `Matrix.spectralLift_cfc_eq` when `f x i = g (x i)` holds on `S`. -/
theorem spectralLift_cfc_eq_on {f : (ι → ℝ) → (ι → ℝ)} {g : ℝ → ℝ} {S : Set ℝ}
    (hfg : ∀ x : ι → ℝ, (∀ j, x j ∈ S) → ∀ i, f x i = g (x i))
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hspec : spectrum ℝ A ⊆ S) :
    spectralLift f A = cfc g A := by
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [spectralLift_eq_of_isSymm f hA, hH.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hd : ∀ j, hH.eigenvalues j ∈ S := fun j ↦ hspec (hH.eigenvalues_mem_spectrum_real j)
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hfg _ hd]

/-- When `f` acts entrywise via `g : ℝ → ℝ`, `Matrix.spectralLift f A = cfc g A`. -/
theorem spectralLift_cfc_eq {f : (ι → ℝ) → (ι → ℝ)} {g : ℝ → ℝ}
    (hfg : ∀ x i, f x i = g (x i)) (A : Matrix ι ι ℝ) : spectralLift f A = cfc g A := by
  by_cases hA : A.IsSymm
  · exact spectralLift_cfc_eq_on (fun x _ i ↦ hfg x i) hA (Set.subset_univ _)
  · have hns : ¬ IsSelfAdjoint A := fun hs ↦ hA (isHermitian_iff_isSelfAdjoint.mpr hs).isSymm
    rw [spectralLift_of_not_isSymm f hA, cfc_apply_of_not_predicate A hns]

end SpectralLift

/-! ### 3. Coaxiality, Representation Theorems, and 3D Rivlin–Ericksen -/

section EigDiagDef

/-- The eigenvalue response tuple `d ↦ fun i ↦ Φ (diagonal d) i i` extracted from `Φ`. -/
def eigDiag {ι : Type*} [DecidableEq ι] (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (d : ι → ℝ)
    (i : ι) : ℝ := Φ (diagonal d) i i

theorem eigDiag_def {ι : Type*} [DecidableEq ι] (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (d : ι → ℝ) :
    eigDiag Φ d = fun i ↦ Φ (diagonal d) i i := rfl

@[simp, grind =] theorem eigDiag_apply {ι : Type*} [DecidableEq ι]
    (Φ : Matrix ι ι ℝ → Matrix ι ι ℝ) (d : ι → ℝ) (i : ι) :
    eigDiag Φ d i = Φ (diagonal d) i i := rfl

end EigDiagDef

section CoaxialityAndRepresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coaxiality under `O(ι)`-equivariance.** In any finite dimension, an orthogonally equivariant
map sends diagonal matrices with spectrum in `S` to diagonal matrices. -/
theorem isDiagonal_of_isOrthogonalEquivariantOn {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hΦ : IsOrthogonalEquivariantOn Φ S) {d : ι → ℝ} (hd : ∀ i, d i ∈ S)
    {i j : ι} (hij : i ≠ j) : Φ (diagonal d) i j = 0 := by
  let s : ι → ℝ := fun r ↦ if r = i then (-1 : ℝ) else 1
  have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ by dsimp [s]; split_ifs <;> simp
  have heq := hΦ (diagonal s) (signFlipDiag_mem_orthogonalGroup s hs) (diagonal d)
    (isSymm_diagonal d) (spectrum_diagonal_subset hd)
  rw [signFlipDiag_conj_diagonal s d hs] at heq
  have hentry := congrFun (congrFun heq i) j
  simp only [diagonal_transpose, diagonal_mul, mul_diagonal, s, ↓reduceIte, hij.symm] at hentry
  linarith

/-- **Coaxiality under `SO(ι)`-equivariance for `dim ≥ 3`.** If `3 ≤ Fintype.card ι`, every
special-orthogonally equivariant map sends diagonal matrices with spectrum in `S` to diagonal
matrices. -/
theorem isDiagonal_of_isSpecialOrthogonalEquivariantOn
    (hcard : 3 ≤ Fintype.card ι) {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hΦ : IsSpecialOrthogonalEquivariantOn Φ S) {d : ι → ℝ} (hd : ∀ i, d i ∈ S)
    {i j : ι} (hij : i ≠ j) : Φ (diagonal d) i j = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset ι)) (t := Finset.univ)
    (by simpa using lt_of_le_of_lt Finset.card_le_two (by omega : 2 < Fintype.card ι))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases hk with ⟨hki, hkj⟩; have hjk : j ≠ k := Ne.symm hkj
  let s : ι → ℝ := fun r ↦ if r = j ∨ r = k then (-1 : ℝ) else 1
  have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ by dsimp [s]; split_ifs <;> simp
  have hdet : (diagonal s).det = 1 := by
    have hsplit : diagonal s = diagonal (fun r : ι ↦ if r = j then (-1 : ℝ) else 1) *
        diagonal (fun r : ι ↦ if r = k then (-1 : ℝ) else 1) := by
      rw [diagonal_mul_diagonal]; congr 1; ext r
      by_cases hrj : r = j <;> by_cases hrk : r = k <;> simp [s, hrj, hrk, hkj, hjk]
    rw [hsplit, det_mul, det_signFlipSingle j, det_signFlipSingle k]; norm_num
  have heq := hΦ (diagonal s) (Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨signFlipDiag_mem_orthogonalGroup s hs, hdet⟩) (diagonal d) (isSymm_diagonal d)
    (spectrum_diagonal_subset hd)
  rw [signFlipDiag_conj_diagonal s d hs] at heq
  have hentry := congrFun (congrFun heq i) j
  simp only [diagonal_transpose, diagonal_mul, mul_diagonal,
    show s i = 1 by simp [s, hij, Ne.symm hki], show s j = -1 by simp [s]] at hentry
  linarith

private lemma permMatrix_conj_apply (σ : Equiv.Perm ι) (M : Matrix ι ι ℝ) (i j : ι) :
    (σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ) i j = M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, transpose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma permMatrix_conj_diagonal (σ : Equiv.Perm ι) (d : ι → ℝ) :
    σ.permMatrix ℝ * diagonal d * (σ.permMatrix ℝ)ᵀ = diagonal (d ∘ σ) := by
  ext i j; simp only [permMatrix_conj_apply, diagonal_apply, (Equiv.injective σ).eq_iff,
    Function.comp_apply]

private lemma permMatrix_mem_orthogonalGroup (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

private lemma exists_specialOrthogonal_perm_conj (σ : Equiv.Perm ι) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup ι ℝ,
      (∀ d, Q * diagonal d * Qᵀ = diagonal (d ∘ σ)) ∧
      (∀ M : Matrix ι ι ℝ, ∀ i, (Q * M * Qᵀ) i i = M (σ i) (σ i)) := by
  have hP_orth := permMatrix_mem_orthogonalGroup σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · refine ⟨σ.permMatrix ℝ, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨hP_orth, by rw [det_permutation, hsign, Units.val_one, Int.cast_one]⟩,
      permMatrix_conj_diagonal σ, fun M i ↦ permMatrix_conj_apply σ M i i⟩
  · have hne : Nonempty ι := by
      by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
      rw [Subsingleton.elim σ 1, Equiv.Perm.sign_one] at hsign; exact absurd hsign (by decide)
    obtain ⟨k⟩ := hne; let s : ι → ℝ := fun r ↦ if r = k then (-1 : ℝ) else 1
    have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ by dsimp [s]; split_ifs <;> simp
    refine ⟨σ.permMatrix ℝ * diagonal s, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨Submonoid.mul_mem _ hP_orth (signFlipDiag_mem_orthogonalGroup s hs), by
          rw [det_mul, det_permutation, hsign, Units.val_neg, Units.val_one, Int.cast_neg,
            Int.cast_one, det_signFlipSingle k]; norm_num⟩,
      fun d ↦ by
        rw [transpose_mul]; calc σ.permMatrix ℝ * diagonal s * diagonal d * ((diagonal s)ᵀ *
            (σ.permMatrix ℝ)ᵀ) = σ.permMatrix ℝ * (diagonal s * diagonal d * (diagonal s)ᵀ) *
              (σ.permMatrix ℝ)ᵀ := by simp only [Matrix.mul_assoc]
          _ = diagonal (d ∘ σ) := by
              rw [signFlipDiag_conj_diagonal s d hs, permMatrix_conj_diagonal σ d],
      fun M i ↦ by
        rw [transpose_mul, show (σ.permMatrix ℝ * diagonal s * M * ((diagonal s)ᵀ *
            (σ.permMatrix ℝ)ᵀ)) i i = (σ.permMatrix ℝ * (diagonal s * M * (diagonal s)ᵀ) *
              (σ.permMatrix ℝ)ᵀ) i i by simp only [Matrix.mul_assoc], permMatrix_conj_apply]
        simp only [diagonal_transpose, diagonal_mul, mul_diagonal]
        rcases hs (σ i) with h | h <;> simp [h]⟩

/-- Permutation equivariance of `Matrix.eigDiag Φ` for any orthogonally equivariant map `Φ`. -/
theorem isPermEquivariantOn_eigDiag_of_orthogonal
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ : IsOrthogonalEquivariantOn Φ S) :
    IsPermEquivariantOn (eigDiag Φ) S := by
  intro σ d hd; ext i
  have heq := hΦ (σ.permMatrix ℝ) (permMatrix_mem_orthogonalGroup σ) (diagonal d)
    (isSymm_diagonal d) (spectrum_diagonal_subset hd)
  rw [permMatrix_conj_diagonal] at heq
  simp only [eigDiag_apply, Function.comp_apply, heq, permMatrix_conj_apply]

/-- Permutation equivariance of `Matrix.eigDiag Φ` for any special-orthogonally equivariant map
`Φ`. -/
theorem isPermEquivariantOn_eigDiag_of_specialOrthogonal
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hΦ : IsSpecialOrthogonalEquivariantOn Φ S) : IsPermEquivariantOn (eigDiag Φ) S := by
  intro σ d hd; ext i; obtain ⟨Q, hQ, hQd, hQM⟩ := exists_specialOrthogonal_perm_conj σ
  have heq := hΦ Q hQ (diagonal d) (isSymm_diagonal d) (spectrum_diagonal_subset hd)
  rw [hQd d] at heq; simp only [eigDiag_apply, Function.comp_apply, heq, hQM]

/-- **Spectral-lift representation under `O(ι)`-equivariance.** In any finite dimension, every
orthogonally equivariant map on `S` equals `spectralLift (eigDiag Φ)` on symmetric matrices with
`spectrum ℝ A ⊆ S`. -/
theorem eq_spectralLift_of_isOrthogonalEquivariantOn
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ} (hΦ : IsOrthogonalEquivariantOn Φ S)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hspec : spectrum ℝ A ⊆ S) :
    Φ A = spectralLift (eigDiag Φ) A := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary; let d : ι → ℝ := hH.eigenvalues
  have hd : ∀ i, d i ∈ S := fun i ↦ hspec (hH.eigenvalues_mem_spectrum_real i)
  have hdiag : Φ (diagonal d) = diagonal (eigDiag Φ d) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [eigDiag_apply]
    · simp [diagonal_apply_ne _ hij, isDiagonal_of_isOrthogonalEquivariantOn hΦ hd hij]
  conv_lhs => rw [spectral_eq_orthogonal_conj hA]
  rw [hΦ U hH.eigenvectorUnitary.property (diagonal d) (isSymm_diagonal d)
      (spectrum_diagonal_subset hd),
    hdiag, spectralLift_eq_of_isSymm (eigDiag Φ) hA]

/-- **Spectral-lift representation under `SO(ι)`-equivariance for `dim ≥ 3`.** Every
special-orthogonally equivariant map on `S` equals `spectralLift (eigDiag Φ)` on symmetric matrices
with `spectrum ℝ A ⊆ S`. -/
theorem eq_spectralLift_of_isSpecialOrthogonalEquivariantOn
    (hcard : 3 ≤ Fintype.card ι) {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hΦ : IsSpecialOrthogonalEquivariantOn Φ S) {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hspec : spectrum ℝ A ⊆ S) : Φ A = spectralLift (eigDiag Φ) A := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary; let d : ι → ℝ := hH.eigenvalues
  have hAU : A = U * diagonal d * Uᵀ := spectral_eq_orthogonal_conj hA
  have hd : ∀ i, d i ∈ S := fun i ↦ hspec (hH.eigenvalues_mem_spectrum_real i)
  have hdiag : Φ (diagonal d) = diagonal (eigDiag Φ d) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [eigDiag_apply]
    · simp [diagonal_apply_ne _ hij,
        isDiagonal_of_isSpecialOrthogonalEquivariantOn hcard hΦ hd hij]
  have hU_sq : U.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det (unitary_transpose_mul_self hH.eigenvectorUnitary.property)
    rwa [det_mul, det_transpose, det_one, ← sq] at hdet
  rcases sq_eq_one_iff.mp hU_sq with hdet1 | hdet_neg1
  · conv_lhs => rw [hAU]
    rw [hΦ U (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hH.eigenvectorUnitary.property, hdet1⟩)
      (diagonal d) (isSymm_diagonal d) (spectrum_diagonal_subset hd), hdiag,
      spectralLift_eq_of_isSymm (eigDiag Φ) hA]
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let s : ι → ℝ := fun r ↦ if r = k then (-1 : ℝ) else 1
    have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ by dsimp [s]; split_ifs <;> simp
    let Q : Matrix ι ι ℝ := U * diagonal s
    have hQ_SO : Q ∈ Matrix.specialOrthogonalGroup ι ℝ := Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Submonoid.mul_mem _ hH.eigenvectorUnitary.property (signFlipDiag_mem_orthogonalGroup s hs),
        by rw [det_mul, hdet_neg1, det_signFlipSingle k]; norm_num⟩
    have hAQ : A = Q * diagonal d * Qᵀ := by
      rw [hAU, show Q = U * diagonal s from rfl, transpose_mul]
      calc U * diagonal d * Uᵀ = U * (diagonal s * diagonal d * (diagonal s)ᵀ) * Uᵀ := by
              rw [signFlipDiag_conj_diagonal s d hs]
        _ = U * diagonal s * diagonal d * ((diagonal s)ᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hAQ]
    rw [hΦ Q hQ_SO (diagonal d) (isSymm_diagonal d) (spectrum_diagonal_subset hd), hdiag,
      spectralLift_eq_of_isSymm (eigDiag Φ) hA, show Q = U * diagonal s from rfl, transpose_mul]
    calc U * diagonal s * diagonal (eigDiag Φ d) * ((diagonal s)ᵀ * Uᵀ)
        = U * (diagonal s * diagonal (eigDiag Φ d) * (diagonal s)ᵀ) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * diagonal (eigDiag Φ d) * Uᵀ := by
            rw [signFlipDiag_conj_diagonal s (eigDiag Φ d) hs]

/-! #### 3D Rivlin–Ericksen Polynomial Representation -/

private noncomputable def targetCharpolyFin3 (i₁ i₂ i₃ : ℝ) : ℝ[X] :=
  X ^ 3 - C i₁ * X ^ 2 + C i₂ * X - C i₃

private lemma charpoly_fin3_eq_target (A : Matrix (Fin 3) (Fin 3) ℝ) (hH : A.IsHermitian) :
    A.charpoly =
      targetCharpolyFin3 (eigenEsymm A hH 1) (eigenEsymm A hH 2) (eigenEsymm A hH 3) := by
  have hnd : A.charpoly.natDegree = 3 := by simp
  have hc0 : A.charpoly.coeff 0 = -eigenEsymm A hH 3 := by
    simpa [show (-1 : ℝ) ^ 3 = -1 by norm_num] using
      coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm A hH (k := 3) (by decide)
  have hc1 : A.charpoly.coeff 1 = eigenEsymm A hH 2 := by
    simpa using coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm A hH (k := 2) (by decide)
  have hc2 : A.charpoly.coeff 2 = -eigenEsymm A hH 1 := by
    simpa using coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm A hH (k := 1) (by decide)
  have hc3 : A.charpoly.coeff 3 = 1 := by
    simpa [Polynomial.leadingCoeff, hnd] using A.charpoly_monic.leadingCoeff
  ext m; by_cases hm : m < 4
  · interval_cases m <;>
      simp [targetCharpolyFin3, hc0, hc1, hc2, hc3, coeff_X, coeff_C, coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.charpoly.natDegree < m)]
    simp only [targetCharpolyFin3, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C]; split_ifs <;> (try exact False.elim (by omega)); ring

private noncomputable def interpCoeffsFin3 (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (d₀ : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  let p : ℝ[X] := Lagrange.interpolate (Finset.univ.image d₀) id
    (fun t ↦ if ht : ∃ j : Fin 3, d₀ j = t then f d₀ ht.choose else 0)
  (p.coeff 0, p.coeff 1, p.coeff 2)

private lemma interpCoeffsFin3_spec {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {S : Set ℝ}
    (hf : IsPermEquivariantOn f S) {d₀ : Fin 3 → ℝ} (hd₀ : ∀ j, d₀ j ∈ S) (j : Fin 3) :
    f d₀ j = (interpCoeffsFin3 f d₀).1 + (interpCoeffsFin3 f d₀).2.1 * d₀ j +
      (interpCoeffsFin3 f d₀).2.2 * (d₀ j) ^ 2 := by
  let s : Finset ℝ := Finset.univ.image d₀
  let g : ℝ → ℝ := fun t ↦ if ht : ∃ k : Fin 3, d₀ k = t then f d₀ ht.choose else 0
  let p : ℝ[X] := Lagrange.interpolate s id g
  have hp_deg : p.degree < (3 : ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt g (Set.injOn_id (s : Set ℝ)))
      (by exact_mod_cast (Finset.card_image_le.trans_eq (Fintype.card_fin 3)))
  have hp_nd : p.natDegree < 3 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp_deg; exact hp_deg
  have hp_eq : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
    rw [Polynomial.as_sum_range_C_mul_X_pow' p hp_nd]; simp [Finset.sum_range_succ, add_assoc]
  have hexj : ∃ k : Fin 3, d₀ k = d₀ j := ⟨j, rfl⟩
  have hev : p.eval (d₀ j) = g (d₀ j) := by
    simpa only [id_eq] using Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
      (Finset.mem_image_of_mem d₀ (Finset.mem_univ j))
  have hfg : g (d₀ j) = f d₀ j := by
    simp only [g, hexj, ↓reduceDIte]; exact hf.apply_eq_of_eq hd₀ hexj.choose_spec
  change f d₀ j = p.coeff 0 + p.coeff 1 * d₀ j + p.coeff 2 * (d₀ j) ^ 2
  rw [← hfg, ← hev, hp_eq]; simp [eval_add, eval_mul, eval_C, eval_X, eval_pow, add_assoc]

private noncomputable def rivlinCoeffs (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : Set ℝ)
    (i₁ i₂ i₃ : ℝ) : ℝ × ℝ × ℝ := by
  classical
  exact if h : ∃ d : Fin 3 → ℝ, (∀ j, d j ∈ S) ∧
      (diagonal d).charpoly = targetCharpolyFin3 i₁ i₂ i₃ then
    interpCoeffsFin3 f h.choose else (0, 0, 0)

private lemma quad_spectral_combine_fin3 {A U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ unitaryGroup (Fin 3) ℝ) {μ : Fin 3 → ℝ} (hAU : A = U * diagonal μ * Uᵀ)
    (c₀ c₁ c₂ : ℝ) : c₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₁ • A + c₂ • A ^ 2 =
      U * diagonal (fun j ↦ c₀ + c₁ * μ j + c₂ * (μ j) ^ 2) * Uᵀ := by
  have hA2 : A ^ 2 = U * diagonal (fun j ↦ (μ j) ^ 2) * Uᵀ := by
    rw [hAU]; exact orthogonal_conj_diagonal_pow hU μ 2
  have h1U : (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
    rw [show diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one,
      unitary_mul_transpose_self hU]
  calc c₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₁ • A + c₂ • A ^ 2
      = U * (c₀ • diagonal (fun _ ↦ (1 : ℝ))) * Uᵀ + U * (c₁ • diagonal μ) * Uᵀ +
          U * (c₂ • diagonal (fun j ↦ (μ j) ^ 2)) * Uᵀ := by
            nth_rw 1 [hAU]; rw [h1U, hA2]; simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = U * (c₀ • diagonal (fun _ ↦ (1 : ℝ)) + c₁ • diagonal μ +
          c₂ • diagonal (fun j ↦ (μ j) ^ 2)) * Uᵀ := by
            simp only [← Matrix.add_mul, ← Matrix.mul_add]
    _ = U * diagonal (fun j ↦ c₀ + c₁ * μ j + c₂ * (μ j) ^ 2) * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, add_assoc]

/-- **Three-dimensional Rivlin–Ericksen representation theorem.** Every
special-orthogonally equivariant map `Φ` on real `3 × 3` symmetric matrices with spectrum in `S`
admits scalar coefficient functions `γ₀, γ₁, γ₂` of the three principal invariants
`(ι₁, ι₂, ι₃) = (σ₁(A), σ₂(A), σ₃(A))` such that
`Φ A = γ₀ ι₁ ι₂ ι₃ • 1 + γ₁ ι₁ ι₂ ι₃ • A + γ₂ ι₁ ι₂ ι₃ • (A ^ 2)`. -/
theorem rivlinEricksen_exists_of_isSpecialOrthogonalEquivariantOn
    {Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S : Set ℝ}
    (hΦ : IsSpecialOrthogonalEquivariantOn Φ S) :
    ∃ γ₀ γ₁ γ₂ : ℝ → ℝ → ℝ → ℝ,
      ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm), spectrum ℝ A ⊆ S →
        let hH := isHermitian_iff_isSymm.mpr hA
        let ι₁ := eigenEsymm A hH 1; let ι₂ := eigenEsymm A hH 2; let ι₃ := eigenEsymm A hH 3
        Φ A = γ₀ ι₁ ι₂ ι₃ • 1 + γ₁ ι₁ ι₂ ι₃ • A + γ₂ ι₁ ι₂ ι₃ • (A ^ 2) := by
  classical
  let f := eigDiag Φ
  have hf : IsPermEquivariantOn f S := isPermEquivariantOn_eigDiag_of_specialOrthogonal hΦ
  refine ⟨fun i₁ i₂ i₃ ↦ (rivlinCoeffs f S i₁ i₂ i₃).1,
    fun i₁ i₂ i₃ ↦ (rivlinCoeffs f S i₁ i₂ i₃).2.1,
    fun i₁ i₂ i₃ ↦ (rivlinCoeffs f S i₁ i₂ i₃).2.2, fun A hA hspec ↦ ?_⟩
  intro hH ι₁ ι₂ ι₃
  have hΦA : Φ A = spectralLift f A :=
    eq_spectralLift_of_isSpecialOrthogonalEquivariantOn (by decide) hΦ hA hspec
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary; let μ : Fin 3 → ℝ := hH.eigenvalues
  have hchar_μ : (diagonal μ).charpoly = targetCharpolyFin3 ι₁ ι₂ ι₃ := by
    rw [charpoly_diagonal μ]; exact hH.charpoly_eq.symm.trans (charpoly_fin3_eq_target A hH)
  have hex : ∃ d : Fin 3 → ℝ, (∀ j, d j ∈ S) ∧
      (diagonal d).charpoly = targetCharpolyFin3 ι₁ ι₂ ι₃ :=
    ⟨μ, fun j ↦ hspec (hH.eigenvalues_mem_spectrum_real j), hchar_μ⟩
  let d₀ : Fin 3 → ℝ := hex.choose
  have hprod : (∏ j : Fin 3, (X - C (d₀ j))) = ∏ j : Fin 3, (X - C (μ j)) := by
    rw [← charpoly_diagonal d₀, ← charpoly_diagonal μ, hex.choose_spec.2, hchar_μ]
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq hprod
  have hfμ : f μ = f d₀ ∘ σ := by rw [hσ]; exact hf σ d₀ hex.choose_spec.1
  have h_eval : ∀ j : Fin 3, f μ j = (interpCoeffsFin3 f d₀).1 +
      (interpCoeffsFin3 f d₀).2.1 * μ j + (interpCoeffsFin3 f d₀).2.2 * (μ j) ^ 2 := fun j ↦ by
    rw [hfμ, Function.comp_apply, interpCoeffsFin3_spec hf hex.choose_spec.1 (σ j),
      congrFun hσ j]; rfl
  have hcoeffs : rivlinCoeffs f S ι₁ ι₂ ι₃ = interpCoeffsFin3 f d₀ := by
    simp only [rivlinCoeffs, hex, ↓reduceDIte]; rfl
  dsimp only
  rw [hΦA, spectralLift_eq_of_isSymm f hA, hcoeffs, quad_spectral_combine_fin3
    hH.eigenvectorUnitary.property (spectral_eq_orthogonal_conj hA)]
  change U * diagonal (f μ) * Uᵀ = U * diagonal (fun j ↦ (interpCoeffsFin3 f d₀).1 +
    (interpCoeffsFin3 f d₀).2.1 * μ j + (interpCoeffsFin3 f d₀).2.2 * (μ j) ^ 2) * Uᵀ
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, h_eval]

/-- Orthogonal equivariance implies a Rivlin–Ericksen polynomial representation in dimension 3. -/
theorem rivlinEricksen_exists_of_isOrthogonalEquivariantOn
    {Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S : Set ℝ}
    (hΦ : IsOrthogonalEquivariantOn Φ S) :
    ∃ γ₀ γ₁ γ₂ : ℝ → ℝ → ℝ → ℝ,
      ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm), spectrum ℝ A ⊆ S →
        let hH := isHermitian_iff_isSymm.mpr hA
        let ι₁ := eigenEsymm A hH 1; let ι₂ := eigenEsymm A hH 2; let ι₃ := eigenEsymm A hH 3
        Φ A = γ₀ ι₁ ι₂ ι₃ • 1 + γ₁ ι₁ ι₂ ι₃ • A + γ₂ ι₁ ι₂ ι₃ • (A ^ 2) :=
  rivlinEricksen_exists_of_isSpecialOrthogonalEquivariantOn hΦ.isSpecialOrthogonalEquivariantOn

end CoaxialityAndRepresentation

/-! ### 4. Logarithmic Strain Helper -/

section LogarithmicStrain

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- For a positive-definite matrix `B`, `cfc Real.log B = 2 • cfc Real.log (CFC.sqrt B)`. -/
theorem PosDef.cfc_log_eq_two_smul_cfc_log_sqrt {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    cfc Real.log B = 2 • cfc Real.log (CFC.sqrt B) := by
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hsqrt_pos : IsStrictlyPositive (CFC.sqrt B) :=
    (hB.isStrictlyPositive.isUnit_cfcSqrt B).isStrictlyPositive (CFC.sqrt_nonneg B)
  have hsq : (CFC.sqrt B) ^ 2 = B := by rw [sq, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hlog := CFC.log_pow' 2 (CFC.sqrt B) hsqrt_pos; rwa [hsq] at hlog

/-- Half-logarithm form: `(1 / 2 : ℝ) • cfc Real.log B = cfc Real.log (CFC.sqrt B)`. -/
theorem PosDef.half_smul_cfc_log_eq_cfc_log_sqrt {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    (1 / 2 : ℝ) • cfc Real.log B = cfc Real.log (CFC.sqrt B) := by
  rw [hB.cfc_log_eq_two_smul_cfc_log_sqrt, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; norm_num

end LogarithmicStrain

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete polynomial isotropic map `A ↦ A ^ 2 + A.trace • A` is orthogonally equivariant on
`Set.univ` in any finite dimension. -/
theorem isOrthogonalEquivariantOn_sq_add_trace_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsOrthogonalEquivariantOn (fun A : Matrix ι ι ℝ ↦ A ^ 2 + A.trace • A) Set.univ := by
  intro Q hQ A _ _
  have hQTQ : Qᵀ * Q = 1 := unitary_transpose_mul_self hQ
  have hsq : (Q * A * Qᵀ) ^ 2 = Q * A ^ 2 * Qᵀ := by
    rw [sq, sq]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQTQ, Matrix.one_mul]
  have htr : (Q * A * Qᵀ).trace = A.trace := by rw [trace_mul_cycle, hQTQ, Matrix.one_mul]
  change (Q * A * Qᵀ) ^ 2 + (Q * A * Qᵀ).trace • (Q * A * Qᵀ) = Q * (A ^ 2 + A.trace • A) * Qᵀ
  rw [hsq, htr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Non-vacuity witness on `Fin 3`: `A ↦ A ^ 2 + A.trace • A` is `SO(3)`-equivariant, preserves
symmetry, and is nontrivial (nonzero, non-identity, and non-scalar at `diagonal ![1, 2, 0]`). -/
theorem exists_nontrivial_isSpecialOrthogonalEquivariantOn_fin_three :
    ∃ Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      IsSpecialOrthogonalEquivariantOn Φ Set.univ ∧ (∀ A, A.IsSymm → (Φ A).IsSymm) ∧
      Φ (diagonal ![1, 2, 0]) ≠ 0 ∧ Φ (diagonal ![1, 2, 0]) ≠ diagonal ![1, 2, 0] ∧
      ¬ ∃ c : ℝ, Φ (diagonal ![1, 2, 0]) = c • 1 := by
  let Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun A ↦ A ^ 2 + A.trace • A
  refine ⟨Φ, isOrthogonalEquivariantOn_sq_add_trace_smul.isSpecialOrthogonalEquivariantOn,
    fun A hA ↦ (hA.pow 2).add (hA.smul A.trace), ?_, ?_, ?_⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0
    simp [Φ, sq, trace, Fin.sum_univ_three] at h00; norm_num at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0
    simp [Φ, sq, trace, Fin.sum_univ_three] at h00; norm_num at h00
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0; have h22 := congrFun (congrFun hc 2) 2
    simp [Φ, sq, trace, Fin.sum_univ_three] at h00 h22; linarith

private lemma finTwo_stabilizer_preserves_witness {Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hconj : R * diagonal ![1, 0] * Rᵀ = Q * diagonal ![1, 0] * Qᵀ)
    (M₀ : Matrix (Fin 2) (Fin 2) ℝ) : R * M₀ * Rᵀ = Q * M₀ * Qᵀ := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Qᵀ * R
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hQ.1
  have hK_mem : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Submonoid.mul_mem _ (transpose_mem_specialOrthogonalGroup hQ) hR
  have hQK : Q * K = R := by
    rw [show K = Qᵀ * R from rfl, ← Matrix.mul_assoc, unitary_mul_transpose_self hQ_orth,
      Matrix.one_mul]
  have hK_conj : K * diagonal ![1, 0] * Kᵀ = diagonal ![1, 0] := by
    calc K * diagonal ![1, 0] * Kᵀ = Qᵀ * (R * diagonal ![1, 0] * Rᵀ) * Q := by
            simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = diagonal ![1, 0] := by
            rw [hconj]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,
              unitary_transpose_mul_self hQ_orth, Matrix.one_mul, Matrix.mul_one]
  have hK_entries := (Matrix.mem_specialOrthogonalGroup_fin_two_iff).mp hK_mem
  have h11 := congrFun (congrFun hK_conj 1) 1
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte, zero_ne_one, mul_zero,
    add_zero, mul_one, zero_mul] at h11
  have hb0 : K 0 1 = 0 := sq_eq_zero_iff.mp (by
    have : K 1 0 = -K 0 1 := by linarith [hK_entries.2.1]
    rw [this] at h11; linarith)
  have hK_scalar : K = K 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hb0, show K 1 0 = -K 0 1 by linarith [hK_entries.2.1], hK_entries.1]
  have ha_sq : K 0 0 ^ 2 = 1 := by
    have := hK_entries.2.2; rw [hb0, zero_pow two_ne_zero, add_zero] at this; exact this
  have hKM : K * M₀ * Kᵀ = M₀ := by
    rw [hK_scalar, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, ha_sq, one_smul]
  rw [← hQK, transpose_mul]
  calc Q * K * M₀ * (Kᵀ * Qᵀ) = Q * (K * M₀ * Kᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * M₀ * Qᵀ := by rw [hKM]

/-- **Dimension sharpness counterexample (`Fin 2`).** In dimension `2`, there exists a
symmetry-preserving `SO(2)`-equivariant matrix map on `Set.univ` that fails to send the diagonal
matrix `diagonal ![1, 0]` to a diagonal matrix. -/
theorem not_isDiagonal_of_isSpecialOrthogonalEquivariantOn_fin_two :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      IsSpecialOrthogonalEquivariantOn Φ Set.univ ∧ (∀ A, A.IsSymm → (Φ A).IsSymm) ∧
      Φ (diagonal d) 0 1 ≠ 0 := by
  classical
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  have hM₀_symm : M₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A ↦
    if h : ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, A = Q * A₀ * Qᵀ then
      h.choose * M₀ * h.chooseᵀ else A
  refine ⟨Φ, ![1, 0], ?_, ?_, ?_⟩
  · intro P hP A _ _
    have hP_orth : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hP.1
    by_cases hA : ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, A = Q * A₀ * Qᵀ
    · have hPA : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, P * A * Pᵀ = R * A₀ * Rᵀ := by
        obtain ⟨Q, hQ, rfl⟩ := hA
        refine ⟨P * Q, Submonoid.mul_mem _ hP hQ, ?_⟩
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      have hconj_eq : hPA.choose * A₀ * hPA.chooseᵀ =
          (P * hA.choose) * A₀ * (P * hA.choose)ᵀ := by
        have hA_eq := hA.choose_spec.2
        conv_lhs => rw [← hPA.choose_spec.2, hA_eq]
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
      have hstab := finTwo_stabilizer_preserves_witness
        (Submonoid.mul_mem _ hP hA.choose_spec.1) hPA.choose_spec.1 hconj_eq M₀
      simp only [Φ, hPA, hA, ↓reduceDIte, hstab, transpose_mul]; simp only [Matrix.mul_assoc]
    · have hPA : ¬ ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, P * A * Pᵀ = R * A₀ * Rᵀ := by
        rintro ⟨R, hR, hRA⟩; apply hA
        refine ⟨Pᵀ * R, Submonoid.mul_mem _ (transpose_mem_specialOrthogonalGroup hP) hR, ?_⟩
        calc A = Pᵀ * (P * A * Pᵀ) * P := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P,
                  unitary_transpose_mul_self hP_orth, Matrix.one_mul, Matrix.mul_one]
          _ = (Pᵀ * R) * A₀ * (Pᵀ * R)ᵀ := by
                rw [hRA, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      simp only [Φ, hPA, hA, ↓reduceDIte]
  · intro A hA; by_cases h : ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, A = Q * A₀ * Qᵀ
    · simp only [Φ, h, ↓reduceDIte]; exact isSymm_orthogonal_conj hM₀_symm
    · simp only [Φ, h, ↓reduceDIte]; exact hA
  · have hA₀ : ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, A₀ = Q * A₀ * Qᵀ :=
      ⟨1, OneMemClass.one_mem _, by simp⟩
    have hconj : hA₀.choose * A₀ * hA₀.chooseᵀ = 1 * A₀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
      simp [← hA₀.choose_spec.2]
    have hstab := finTwo_stabilizer_preserves_witness (OneMemClass.one_mem _) hA₀.choose_spec.1
      hconj M₀
    have hΦA₀ : Φ A₀ = M₀ := by
      simp only [Φ, hA₀, ↓reduceDIte, hstab, transpose_one, Matrix.one_mul, Matrix.mul_one]
    change Φ A₀ 0 1 ≠ 0; rw [hΦA₀]; norm_num [M₀]

end Witnesses

end Matrix

/-! ### 6. Continuous Linear Map Symmetrization -/

namespace ContinuousLinearMap

section SymPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Symmetric (self-adjoint) part `(1 / 2 : ℝ) • (T + T†)` of a continuous linear endomorphism
`T : E →L[ℝ] E` on a finite-dimensional real inner product space. -/
noncomputable def symPart (T : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (T + ContinuousLinearMap.adjoint T)

theorem symPart_def (T : E →L[ℝ] E) :
    symPart T = (1 / 2 : ℝ) • (T + ContinuousLinearMap.adjoint T) := rfl

@[simp, grind =] theorem symPart_apply (T : E →L[ℝ] E) (x : E) :
    symPart T x = (1 / 2 : ℝ) • (T x + ContinuousLinearMap.adjoint T x) := rfl

@[simp, grind =] theorem symPart_zero : symPart (0 : E →L[ℝ] E) = 0 := by simp [symPart_def]

theorem symPart_add (T₁ T₂ : E →L[ℝ] E) : symPart (T₁ + T₂) = symPart T₁ + symPart T₂ := by
  simp only [symPart_def, map_add]; module

theorem symPart_smul (c : ℝ) (T : E →L[ℝ] E) : symPart (c • T) = c • symPart T := by
  simp only [symPart_def, map_smul, smul_add, smul_comm c (1 / 2 : ℝ)]

/-- `ContinuousLinearMap.symPart T` is self-adjoint (`(symPart T)† = symPart T`). -/
theorem isSelfAdjoint_symPart (T : E →L[ℝ] E) : IsSelfAdjoint (symPart T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', symPart_def, map_smul, map_add,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- Quadratic-form preservation: `⟪symPart T x, x⟫_ℝ = ⟪T x, x⟫_ℝ` for all `x : E`. -/
theorem inner_symPart_self (T : E →L[ℝ] E) (x : E) : ⟪symPart T x, x⟫_ℝ = ⟪T x, x⟫_ℝ := by
  rw [symPart_apply, inner_smul_left, inner_add_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm x (T x)]; ring

/-- Positivity of `x ↦ ⟪symPart T x, x⟫_ℝ` on nonzero vectors is equivalent to positivity of
`x ↦ ⟪T x, x⟫_ℝ`. -/
theorem forall_inner_pos_symPart_iff (T : E →L[ℝ] E) :
    (∀ x ≠ 0, 0 < ⟪symPart T x, x⟫_ℝ) ↔ (∀ x ≠ 0, 0 < ⟪T x, x⟫_ℝ) := by
  simp_rw [inner_symPart_self]

end SymPart

end ContinuousLinearMap
