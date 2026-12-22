module

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Eigenspace Projectors and the Matrix Pinching Conditional Expectation

For a square matrix $A \in \mathbb{K}^{d \times d}$ over an `RCLike` scalar field $\mathbb{K}$ on a
finite index type $d$, this module develops the spectral eigenspace projectors
$P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ via the real continuous functional calculus and the associated
spectral pinching operator
$$E_A(B) = \sum_{\mu \in \mathbb{R}} P_A(\mu) B P_A(\mu).$$

When $A$ is Hermitian, the family $\{P_A(\mu)\}_{\mu \in \mathrm{spec}_{\mathbb{R}}(A)}$ forms an
orthogonal resolution of the identity by self-adjoint idempotents projecting onto the Euclidean
eigenspaces of $A$, and $E_A$ is the trace-preserving Umegaki conditional expectation onto the
commutant $\{A\}'$: it is unital, idempotent, star-preserving, positive (preserving both positive
semidefiniteness and positive definiteness), a $\{A\}'$-bimodule map, Hilbert–Schmidt orthogonal to
$\{A\}'$, equivariant under unitary conjugation and real-to-$\mathbb{K}$ scalar extension, and
block-diagonalizes in any eigenbasis of $A$. Concrete $2 \times 2$ and $3 \times 3$ witnesses
demonstrate off-diagonal elimination on positive definite matrices and the jump discontinuity of
$A \mapsto E_A(B)$ at eigenvalue coalescence.

## Main declarations

- `PaperLib.Matrix.eigenspaceProj`, `PaperLib.Matrix.eigenspaceProj_def`,
  `PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum`,
  `PaperLib.Matrix.isStarProjection_eigenspaceProj`,
  `PaperLib.Matrix.isHermitian_eigenspaceProj`,
  `PaperLib.Matrix.eigenspaceProj_conjTranspose`, `PaperLib.Matrix.eigenspaceProj_mul_self`,
  `PaperLib.Matrix.posSemidef_eigenspaceProj`,
  `PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne`,
  `PaperLib.Matrix.commute_eigenspaceProj_of_commute`.
- `PaperLib.Matrix.IsHermitian.mul_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_mul`,
  `PaperLib.Matrix.IsHermitian.commute_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum`,
  `PaperLib.Matrix.IsHermitian.finsum_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_unitary_conj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_map_ofReal`,
  `PaperLib.Matrix.eigenspaceProj_diagonal`.
- `PaperLib.Matrix.pinch`, `PaperLib.Matrix.pinch_def`,
  `PaperLib.Matrix.pinch_eq_sum_of_subset_spectrum`,
  `PaperLib.Matrix.pinchLinearMap`, `PaperLib.Matrix.conjTranspose_pinch`,
  `PaperLib.Matrix.pinch_pinch`, `PaperLib.Matrix.eigenspaceProj_mul_pinch`,
  `PaperLib.Matrix.pinch_mul_eigenspaceProj`.
- `PaperLib.Matrix.IsHermitian.pinch_one_right`, `PaperLib.Matrix.IsHermitian.pinch_self`,
  `PaperLib.Matrix.IsHermitian.commute_pinch`,
  `PaperLib.Matrix.IsHermitian.pinch_eq_self_iff_commute`,
  `PaperLib.Matrix.pinch_mul_of_commute_left`, `PaperLib.Matrix.pinch_mul_of_commute_right`,
  `PaperLib.Matrix.IsHermitian.trace_pinch`,
  `PaperLib.Matrix.IsHermitian.trace_mul_sub_pinch_eq_zero_of_commute`,
  `PaperLib.Matrix.isHermitian_pinch`, `PaperLib.Matrix.posSemidef_pinch`,
  `PaperLib.Matrix.IsHermitian.posDef_pinch`, `PaperLib.Matrix.IsHermitian.pinch_map_ofReal`,
  `PaperLib.Matrix.IsHermitian.pinch_unitary_conj`,
  `PaperLib.Matrix.IsHermitian.pinch_star_unitary_conj`.
- `PaperLib.Matrix.pinch_diagonal_apply_of_eq`, `PaperLib.Matrix.pinch_diagonal_apply_of_ne`,
  `PaperLib.Matrix.pinch_diagonal_of_injective`.
- `PaperLib.Matrix.pinching_posDef_offDiag_elimination_fin_two`,
  `PaperLib.Matrix.pinching_eigenvalue_coalescence_jump_fin_three`.

## Source correspondence

- `PaperLib.Matrix.eigenspaceProj`,
  `PaperLib.Matrix.eigenspaceProj_def`, `PaperLib.Matrix.pinch`, `PaperLib.Matrix.pinch_def`,
  `PaperLib.Matrix.pinchLinearMap`, `PaperLib.Matrix.pinchLinearMap_def`,
  `PaperLib.Matrix.pinchLinearMap_apply`.
-
  `PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum`,
  `PaperLib.Matrix.isStarProjection_eigenspaceProj`,
  `PaperLib.Matrix.isHermitian_eigenspaceProj`,
  `PaperLib.Matrix.eigenspaceProj_conjTranspose`, `PaperLib.Matrix.eigenspaceProj_mul_self`,
  `PaperLib.Matrix.posSemidef_eigenspaceProj`,
  `PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne`,
  `PaperLib.Matrix.commute_eigenspaceProj_of_commute`,
  `PaperLib.Matrix.IsHermitian.mul_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_mul`,
  `PaperLib.Matrix.IsHermitian.commute_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum`,
  `PaperLib.Matrix.IsHermitian.finsum_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_unitary_conj`,
  `PaperLib.Matrix.IsHermitian.eigenspaceProj_map_ofReal`,
  `PaperLib.Matrix.eigenspaceProj_diagonal`.
-
  `PaperLib.Matrix.pinch_eq_sum_of_subset_spectrum`, `PaperLib.Matrix.pinch_zero_right`,
  `PaperLib.Matrix.pinch_add`, `PaperLib.Matrix.pinch_sub`, `PaperLib.Matrix.pinch_neg`,
  `PaperLib.Matrix.pinch_smul`, `PaperLib.Matrix.conjTranspose_pinch`,
  `PaperLib.Matrix.IsHermitian.pinch_one_right`, `PaperLib.Matrix.IsHermitian.pinch_self`,
  `PaperLib.Matrix.pinch_pinch`, `PaperLib.Matrix.eigenspaceProj_mul_pinch`,
  `PaperLib.Matrix.pinch_mul_eigenspaceProj`, `PaperLib.Matrix.IsHermitian.commute_pinch`,
  `PaperLib.Matrix.IsHermitian.pinch_eq_self_iff_commute`,
  `PaperLib.Matrix.pinch_mul_of_commute_left`, `PaperLib.Matrix.pinch_mul_of_commute_right`,
  `PaperLib.Matrix.IsHermitian.trace_pinch`,
  `PaperLib.Matrix.IsHermitian.trace_mul_sub_pinch_eq_zero_of_commute`,
  `PaperLib.Matrix.isHermitian_pinch`, `PaperLib.Matrix.posSemidef_pinch`,
  `PaperLib.Matrix.IsHermitian.posDef_pinch`, `PaperLib.Matrix.IsHermitian.pinch_map_ofReal`,
  `PaperLib.Matrix.IsHermitian.pinch_unitary_conj`,
  `PaperLib.Matrix.IsHermitian.pinch_star_unitary_conj`,
  `PaperLib.Matrix.pinch_diagonal_apply_of_eq`, `PaperLib.Matrix.pinch_diagonal_apply_of_ne`,
  `PaperLib.Matrix.pinch_diagonal_of_injective`.
-
  `PaperLib.Matrix.pinching_posDef_offDiag_elimination_fin_two`,
  `PaperLib.Matrix.pinching_eigenvalue_coalescence_jump_fin_three`.

## References

* Trung Hoa Dinh, *On the Failure of the Upper Bound in the Refined BMV Conjecture and a
  Pinching Correction*, arXiv:2605.17782 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Polynomial Topology
open scoped ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

section General

variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-! ### Internal Functional Calculus Helpers -/

private lemma cfc_diagonal_ofReal (a : d → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (RCLike.ofReal ∘ a)) = diagonal (fun i ↦ (f (a i) : 𝕜)) := by
  classical
  set D : Matrix d d 𝕜 := diagonal (RCLike.ofReal ∘ a)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, eq_comm]
  set s : Finset ℝ := Finset.univ.image a ∪ D.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f D = Polynomial.aeval D (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q D hD.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval (P : 𝕜[X]) :
      Polynomial.aeval D P = diagonal (fun i ↦ Polynomial.aeval (a i : 𝕜) P) := by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      ext i j
      by_cases hij : i = j <;> simp [hp₁, hp₂, hij]
    | monomial k c =>
      ext i j
      by_cases hij : i = j <;> simp [D, diagonal_pow, Algebra.algebraMap_eq_smul_one, hij]
  rw [hcfc, haeval]
  congr 1
  ext i
  simp [Polynomial.aeval_map_algebraMap, ← RCLike.algebraMap_eq_ofReal,
    Polynomial.aeval_algebraMap_apply, hq (a i) (by simp [s])]

private lemma cfc_map_ofReal {A : Matrix d d ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (A.map (algebraMap ℝ 𝕜)) = (cfc f A).map (algebraMap ℝ 𝕜) := by
  classical
  set A' : Matrix d d 𝕜 := A.map (algebraMap ℝ 𝕜)
  have hA' : A'.IsHermitian := by
    ext i j
    simpa [A', conjTranspose_apply] using congrArg (algebraMap ℝ 𝕜) (congr_fun₂ hA.eq i j)
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A'.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hcfc' : cfc f A' = Polynomial.aeval A' (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A' hA'.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  let ψ : Matrix d d ℝ →ₐ[ℝ] Matrix d d 𝕜 :=
    { (algebraMap ℝ 𝕜).mapMatrix with
      commutes' := fun r ↦ by
        ext i j
        by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
  rw [hcfc, hcfc', Polynomial.aeval_map_algebraMap]
  exact Polynomial.aeval_algHom_apply ψ A q

/-! ### Spectral Projector onto an Eigenspace -/

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- The spectral projector $P_A(\mu)$ vanishes whenever $\mu$ does not lie in the real spectrum of
$A$. -/
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1

/-- Every spectral projector $P_A(\mu)$ is a star projection (self-adjoint idempotent). -/
theorem isStarProjection_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    IsStarProjection (eigenspaceProj A μ) :=
  TauCeti.isStarProjection_cfc_indicator A {μ}

/-- Every spectral projector $P_A(\mu)$ is Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (isStarProjection_eigenspaceProj A μ).isSelfAdjoint

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- Idempotence $P_A(\mu)^2 = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ :=
  (isStarProjection_eigenspaceProj A μ).isIdempotentElem.eq

/-- Every spectral projector $P_A(\mu)$ is positive semidefinite. -/
theorem posSemidef_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (eigenspaceProj A μ)
  rwa [eigenspaceProj_conjTranspose, eigenspaceProj_mul_self] at h

/-- Spectral projectors at distinct real parameters are mutually orthogonal:
$P_A(\mu) P_A(\nu) = 0$ for $\mu \ne \nu$. -/
theorem eigenspaceProj_mul_eigenspaceProj_of_ne (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

/-- Resolution of the identity $\sum_{\mu \in \mathbb{R}} P_A(\mu) = I_d$ as a finitely supported
sum over $\mathbb{R}$ for a Hermitian matrix $A$. -/
theorem IsHermitian.finsum_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    (∑ᶠ μ : ℝ, eigenspaceProj A μ) = 1 := by
  classical
  rw [finsum_eq_finsetSum_of_support_subset _ (s := A.finite_real_spectrum.toFinset)]
  · exact IsHermitian.sum_eigenspaceProj_of_subset_spectrum hA (by simp)
  · intro μ hμ
    simp only [Function.mem_support, ne_eq] at hμ
    rw [Set.Finite.coe_toFinset]
    by_contra hnot
    exact hμ (eigenspaceProj_eq_zero_of_notMem_spectrum hnot)

/-- For a Hermitian matrix $A$, the Euclidean linear operator of $P_A(\mu)$ is the orthogonal
projection onto the $\mu$-eigenspace of $A$ on `EuclideanSpace 𝕜 d`. -/
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  rw [eigenspaceProj_def, hA.toEuclideanLin_cfc_indicator, Module.End.pointSpectralSubspace_eq_iSup]
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]

/-- Unitary conjugation equivariance $P_{U A U^*}(\mu) = U P_A(\mu) U^*$ of the spectral projector
of a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_unitary_conj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup d 𝕜) (μ : ℝ) :
    eigenspaceProj ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜)) μ =
      (U : Matrix d d 𝕜) * eigenspaceProj A μ * star (U : Matrix d d 𝕜) := by
  have hUAU : ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜)).IsHermitian := by
    simp [IsHermitian, star_eq_conjTranspose, mul_assoc, hA.eq]
  have hinter :
      ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜)) * (U : Matrix d d 𝕜) =
        (U : Matrix d d 𝕜) * A := by
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hcfc := hUAU.cfc_mul_eq_mul_cfc hA hinter (Set.indicator {μ} 1)
  rw [← eigenspaceProj_def, ← eigenspaceProj_def] at hcfc
  have hmul := congr($hcfc * star (U : Matrix d d 𝕜))
  have hUU' : (U : Matrix d d 𝕜) * star (U : Matrix d d 𝕜) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  rwa [mul_assoc, hUU', mul_one] at hmul

/-- Scalar-extension compatibility of `PaperLib.Matrix.eigenspaceProj` along `algebraMap ℝ 𝕜` for a
real symmetric matrix $A$. -/
theorem IsHermitian.eigenspaceProj_map_ofReal {A : Matrix d d ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj (A.map (algebraMap ℝ 𝕜)) μ = (eigenspaceProj A μ).map (algebraMap ℝ 𝕜) :=
  cfc_map_ofReal hA (Set.indicator {μ} 1)

/-- Spectral projector of a real-valued diagonal matrix:
$P_{\mathrm{diag}(a)}(\mu) = \mathrm{diag}(\mathbf{1}_{\{\mu\}} \circ a)$. -/
theorem eigenspaceProj_diagonal (a : d → ℝ) (μ : ℝ) :
    eigenspaceProj (diagonal (RCLike.ofReal ∘ a)) μ =
      diagonal (fun i ↦ ((Set.indicator {μ} (1 : ℝ → ℝ) (a i) : ℝ) : 𝕜)) :=
  cfc_diagonal_ofReal a (Set.indicator {μ} 1)

/-! ### Spectral Pinching Conditional Expectation -/

/-- Spectral pinching $E_A(B) = \sum_{\mu \in \mathbb{R}} P_A(\mu) B P_A(\mu)$ of a matrix $B$
with respect to the eigenspace projectors of $A$. -/
noncomputable def pinch (A B : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  ∑ᶠ μ : ℝ, eigenspaceProj A μ * B * eigenspaceProj A μ

/-- Definitional unfolding of `PaperLib.Matrix.pinch` as a finitely supported sum over
$\mathbb{R}$. -/
theorem pinch_def (A B : Matrix d d 𝕜) :
    pinch A B = ∑ᶠ μ : ℝ, eigenspaceProj A μ * B * eigenspaceProj A μ := by rfl

/-- Finite-sum representation of `PaperLib.Matrix.pinch` over any finite superset
$s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$. -/
theorem pinch_eq_sum_of_subset_spectrum (A B : Matrix d d 𝕜) {s : Finset ℝ}
    (hs : spectrum ℝ A ⊆ ↑s) :
    pinch A B = ∑ μ ∈ s, eigenspaceProj A μ * B * eigenspaceProj A μ := by
  rw [pinch_def, finsum_eq_finsetSum_of_support_subset _ (s := s)]
  intro μ hμ
  simp only [Function.mem_support, ne_eq] at hμ
  by_contra hnot
  have hzero : eigenspaceProj A μ = 0 :=
    eigenspaceProj_eq_zero_of_notMem_spectrum (fun hspec ↦ hnot (hs hspec))
  exact hμ (by simp [hzero])

/-- Pinching sends the zero matrix to zero. -/
@[simp, grind =]
theorem pinch_zero_right (A : Matrix d d 𝕜) : pinch A 0 = 0 := by
  simp [pinch_def]

/-- Additivity $E_A(B + C) = E_A(B) + E_A(C)$ of spectral pinching in its second argument. -/
theorem pinch_add (A B C : Matrix d d 𝕜) : pinch A (B + C) = pinch A B + pinch A C := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A (B + C) (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A C (s := s) (by simp [s]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  noncomm_ring

/-- Negation preservation $E_A(-B) = -E_A(B)$ of spectral pinching. -/
theorem pinch_neg (A B : Matrix d d 𝕜) : pinch A (-B) = -pinch A B := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A (-B) (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp

/-- Subtraction preservation $E_A(B - C) = E_A(B) - E_A(C)$ of spectral pinching. -/
theorem pinch_sub (A B C : Matrix d d 𝕜) : pinch A (B - C) = pinch A B - pinch A C := by
  rw [sub_eq_add_neg, pinch_add, pinch_neg, sub_eq_add_neg]

/-- Scalar homogeneity $E_A(c \cdot B) = c \cdot E_A(B)$ of spectral pinching. -/
theorem pinch_smul (A : Matrix d d 𝕜) (c : 𝕜) (B : Matrix d d 𝕜) :
    pinch A (c • B) = c • pinch A B := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A (c • B) (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp

/-- Spectral pinching $B \mapsto E_A(B)$ bundled as a $\mathbb{K}$-linear endomorphism of
`Matrix d d 𝕜`. -/
noncomputable def pinchLinearMap (A : Matrix d d 𝕜) : Matrix d d 𝕜 →ₗ[𝕜] Matrix d d 𝕜 where
  toFun := pinch A
  map_add' := pinch_add A
  map_smul' := pinch_smul A

/-- Definitional characterization of `PaperLib.Matrix.pinchLinearMap`. -/
theorem pinchLinearMap_def (A : Matrix d d 𝕜) :
    ⇑(pinchLinearMap A) = pinch A := by rfl

/-- Evaluation of `PaperLib.Matrix.pinchLinearMap` on a matrix $B$. -/
@[simp, grind =]
theorem pinchLinearMap_apply (A B : Matrix d d 𝕜) :
    pinchLinearMap A B = pinch A B := by rfl

/-- Star-preservation $(E_A(B))^* = E_A(B^*)$ of spectral pinching. -/
@[simp, grind =]
theorem conjTranspose_pinch (A B : Matrix d d 𝕜) : (pinch A B)ᴴ = pinch A Bᴴ := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A Bᴴ (s := s) (by simp [s]),
    conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [mul_assoc]

/-- Left absorption $P_A(\mu) E_A(B) = P_A(\mu) B P_A(\mu)$ of spectral pinching by an eigenspace
projector. -/
theorem eigenspaceProj_mul_pinch (A B : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * pinch A B = eigenspaceProj A μ * B * eigenspaceProj A μ := by
  classical
  let s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ {μ}
  rw [pinch_eq_sum_of_subset_spectrum A B (s := s)
      (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx)),
    Finset.mul_sum, Finset.sum_eq_single μ]
  · simp [← mul_assoc]
  · intro ν _ hνμ
    rw [← mul_assoc, ← mul_assoc, eigenspaceProj_mul_eigenspaceProj_of_ne A hνμ.symm,
      zero_mul, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_singleton_self μ)))

/-- Right absorption $E_A(B) P_A(\mu) = P_A(\mu) B P_A(\mu)$ of spectral pinching by an eigenspace
projector. -/
theorem pinch_mul_eigenspaceProj (A B : Matrix d d 𝕜) (μ : ℝ) :
    pinch A B * eigenspaceProj A μ = eigenspaceProj A μ * B * eigenspaceProj A μ := by
  classical
  let s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ {μ}
  rw [pinch_eq_sum_of_subset_spectrum A B (s := s)
      (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx)),
    Finset.sum_mul, Finset.sum_eq_single μ]
  · simp [mul_assoc]
  · intro ν _ hνμ
    rw [mul_assoc, eigenspaceProj_mul_eigenspaceProj_of_ne A hνμ, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_singleton_self μ)))

/-- Idempotence $E_A(E_A(B)) = E_A(B)$ of spectral pinching. -/
@[simp, grind =]
theorem pinch_pinch (A B : Matrix d d 𝕜) : pinch A (pinch A B) = pinch A B := by
  classical
  let s := A.finite_real_spectrum.toFinset
  nth_rw 1 [pinch_eq_sum_of_subset_spectrum A (pinch A B) (s := s) (by simp [s])]
  nth_rw 2 [pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s])]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [eigenspaceProj_mul_pinch, mul_assoc, eigenspaceProj_mul_self]

/-- Left $\{A\}'$-bimodule property: if $X$ commutes with $A$, then $E_A(X B) = X E_A(B)$. -/
theorem pinch_mul_of_commute_left {A X : Matrix d d 𝕜} (hX : Commute A X) (B : Matrix d d 𝕜) :
    pinch A (X * B) = X * pinch A B := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A (X * B) (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcomm : eigenspaceProj A μ * X = X * eigenspaceProj A μ :=
    commute_eigenspaceProj_of_commute hX μ
  calc
    eigenspaceProj A μ * (X * B) * eigenspaceProj A μ
      = (eigenspaceProj A μ * X) * B * eigenspaceProj A μ := by simp [mul_assoc]
    _ = X * (eigenspaceProj A μ * B * eigenspaceProj A μ) := by simp [hcomm, mul_assoc]

/-- Right $\{A\}'$-bimodule property: if $Y$ commutes with $A$, then $E_A(B Y) = E_A(B) Y$. -/
theorem pinch_mul_of_commute_right {A Y : Matrix d d 𝕜} (hY : Commute A Y) (B : Matrix d d 𝕜) :
    pinch A (B * Y) = pinch A B * Y := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A (B * Y) (s := s) (by simp [s]),
    pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcomm : Y * eigenspaceProj A μ = eigenspaceProj A μ * Y :=
    (commute_eigenspaceProj_of_commute hY μ).symm
  calc
    eigenspaceProj A μ * (B * Y) * eigenspaceProj A μ
      = eigenspaceProj A μ * B * (Y * eigenspaceProj A μ) := by simp [mul_assoc]
    _ = (eigenspaceProj A μ * B * eigenspaceProj A μ) * Y := by simp [hcomm, mul_assoc]

/-- Spectral pinching preserves Hermiticity: if $B$ is Hermitian, so is $E_A(B)$. -/
theorem isHermitian_pinch (A : Matrix d d 𝕜) {B : Matrix d d 𝕜} (hB : B.IsHermitian) :
    (pinch A B).IsHermitian := by
  rw [IsHermitian, conjTranspose_pinch, hB.eq]

/-- Spectral pinching preserves positive semidefiniteness: if $B \ge 0$, then $E_A(B) \ge 0$. -/
theorem posSemidef_pinch (A : Matrix d d 𝕜) {B : Matrix d d 𝕜} (hB : B.PosSemidef) :
    (pinch A B).PosSemidef := by
  classical
  rw [pinch_eq_sum_of_subset_spectrum A B (s := A.finite_real_spectrum.toFinset) (by simp)]
  refine posSemidef_sum _ fun μ _ ↦ ?_
  have h := hB.conjTranspose_mul_mul_same (eigenspaceProj A μ)
  rwa [eigenspaceProj_conjTranspose] at h

/-- Unitality $E_A(I_d) = I_d$ of spectral pinching with respect to a Hermitian matrix $A$. -/
@[simp, grind =]
theorem IsHermitian.pinch_one_right {A : Matrix d d 𝕜} (hA : A.IsHermitian) : pinch A 1 = 1 := by
  classical
  rw [pinch_eq_sum_of_subset_spectrum A 1 (s := A.finite_real_spectrum.toFinset) (by simp)]
  simp only [mul_one, eigenspaceProj_mul_self]
  exact IsHermitian.sum_eigenspaceProj_of_subset_spectrum hA (by simp)

/-- Self-fixing property $E_A(A) = A$ for a Hermitian matrix $A$. -/
@[simp, grind =]
theorem IsHermitian.pinch_self {A : Matrix d d 𝕜} (hA : A.IsHermitian) : pinch A A = A := by
  simpa only [mul_one, IsHermitian.pinch_one_right hA] using
    pinch_mul_of_commute_left (Commute.refl A) 1

/-- For a Hermitian matrix $A$, every pinched matrix $E_A(B)$ commutes with $A$. -/
theorem IsHermitian.commute_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian) (B : Matrix d d 𝕜) :
    Commute A (pinch A B) := by
  classical
  rw [pinch_eq_sum_of_subset_spectrum A B (s := A.finite_real_spectrum.toFinset) (by simp)]
  refine Commute.sum_right _ _ _ fun μ _ ↦ ?_
  rw [commute_iff_eq]
  calc
    A * (eigenspaceProj A μ * B * eigenspaceProj A μ)
      = (A * eigenspaceProj A μ) * B * eigenspaceProj A μ := by simp [mul_assoc]
    _ = (μ : 𝕜) • (eigenspaceProj A μ * B * eigenspaceProj A μ) := by
        rw [IsHermitian.mul_eigenspaceProj hA, smul_mul_assoc, smul_mul_assoc]
    _ = eigenspaceProj A μ * B * (eigenspaceProj A μ * A) := by
        rw [IsHermitian.eigenspaceProj_mul hA, mul_smul_comm]
    _ = (eigenspaceProj A μ * B * eigenspaceProj A μ) * A := by simp [mul_assoc]

/-- For a Hermitian matrix $A$, a matrix $B$ is fixed by $E_A$ if and only if $A$ and $B$
commute. -/
theorem IsHermitian.pinch_eq_self_iff_commute {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    {B : Matrix d d 𝕜} : pinch A B = B ↔ Commute A B := by
  refine ⟨fun h ↦ h ▸ IsHermitian.commute_pinch hA B, fun hAB ↦ ?_⟩
  simpa only [mul_one, IsHermitian.pinch_one_right hA] using pinch_mul_of_commute_left hAB 1

/-- Trace preservation $\mathrm{tr}(E_A(B)) = \mathrm{tr}(B)$ of spectral pinching for a Hermitian
matrix $A$. -/
@[simp, grind =]
theorem IsHermitian.trace_pinch {A : Matrix d d 𝕜} (hA : A.IsHermitian) (B : Matrix d d 𝕜) :
    (pinch A B).trace = B.trace := by
  classical
  let s := A.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]), trace_sum]
  have hcyc (μ : ℝ) :
      (eigenspaceProj A μ * B * eigenspaceProj A μ).trace =
        (eigenspaceProj A μ * B).trace := by
    rw [trace_mul_cycle, eigenspaceProj_mul_self]
  simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul,
    IsHermitian.sum_eigenspaceProj_of_subset_spectrum hA (s := s) (by simp [s]), one_mul]

/-- Hilbert–Schmidt orthogonality: for a Hermitian matrix $A$ and any matrix $X$ commuting with
$A$, the residual $B - E_A(B)$ satisfies $\mathrm{tr}(X (B - E_A(B))) = 0$. -/
theorem IsHermitian.trace_mul_sub_pinch_eq_zero_of_commute {A X : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hX : Commute A X) (B : Matrix d d 𝕜) :
    (X * (B - pinch A B)).trace = 0 := by
  rw [mul_sub, trace_sub, ← pinch_mul_of_commute_left hX B, IsHermitian.trace_pinch hA, sub_self]

/-- Spectral pinching with respect to a Hermitian matrix $A$ preserves positive definiteness:
if $B > 0$, then $E_A(B) > 0$. -/
theorem IsHermitian.posDef_pinch {A B : Matrix d d 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    (pinch A B).PosDef := by
  classical
  let s := A.finite_real_spectrum.toFinset
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_pinch A hB.isHermitian) fun x hx ↦ ?_
  have hsum_vec : ∑ μ ∈ s, eigenspaceProj A μ *ᵥ x = x := by
    have h1 := congrArg (· *ᵥ x)
      (IsHermitian.sum_eigenspaceProj_of_subset_spectrum hA (s := s) (by simp [s]))
    rwa [one_mulVec, sum_mulVec] at h1
  obtain ⟨μ, hμs, hμx⟩ : ∃ μ ∈ s, eigenspaceProj A μ *ᵥ x ≠ 0 := by
    by_contra! hall
    exact hx (hsum_vec ▸ Finset.sum_eq_zero hall)
  rw [pinch_eq_sum_of_subset_spectrum A B (s := s) (by simp [s]), sum_mulVec, dotProduct_sum]
  have hquad (ν : ℝ) :
      star x ⬝ᵥ ((eigenspaceProj A ν * B * eigenspaceProj A ν) *ᵥ x) =
        star (eigenspaceProj A ν *ᵥ x) ⬝ᵥ (B *ᵥ (eigenspaceProj A ν *ᵥ x)) := by
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      eigenspaceProj_conjTranspose]
  simp_rw [hquad]
  exact Finset.sum_pos' (fun ν _ ↦ hB.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨μ, hμs, hB.dotProduct_mulVec_pos hμx⟩

/-- Scalar-extension compatibility of spectral pinching along `algebraMap ℝ 𝕜` for a real
symmetric matrix $A$. -/
theorem IsHermitian.pinch_map_ofReal {A : Matrix d d ℝ} (hA : A.IsHermitian) (B : Matrix d d ℝ) :
    pinch (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) =
      (pinch A B).map (algebraMap ℝ 𝕜) := by
  classical
  set A' : Matrix d d 𝕜 := A.map (algebraMap ℝ 𝕜)
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A'.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A' _ (s := s)
      (fun x hx ↦ Finset.mem_union_right _ (by simpa using hx)),
    pinch_eq_sum_of_subset_spectrum A B (s := s)
      (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx))]
  change _ =
    (RingHom.mapMatrix (algebraMap ℝ 𝕜)) (∑ μ ∈ s, eigenspaceProj A μ * B * eigenspaceProj A μ)
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, map_mul]
  change _ = (eigenspaceProj A μ).map (algebraMap ℝ 𝕜) * B.map (algebraMap ℝ 𝕜) *
    (eigenspaceProj A μ).map (algebraMap ℝ 𝕜)
  rw [← IsHermitian.eigenspaceProj_map_ofReal hA]

/-- Unitary conjugation equivariance $E_{U A U^*}(U B U^*) = U E_A(B) U^*$ of spectral pinching for
a Hermitian matrix $A$. -/
theorem IsHermitian.pinch_unitary_conj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup d 𝕜) (B : Matrix d d 𝕜) :
    pinch ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜))
        ((U : Matrix d d 𝕜) * B * star (U : Matrix d d 𝕜)) =
      (U : Matrix d d 𝕜) * pinch A B * star (U : Matrix d d 𝕜) := by
  classical
  set U' : Matrix d d 𝕜 := (U : Matrix d d 𝕜)
  set A' : Matrix d d 𝕜 := U' * A * star U'
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A'.finite_real_spectrum.toFinset
  rw [pinch_eq_sum_of_subset_spectrum A' _ (s := s)
      (fun x hx ↦ Finset.mem_union_right _ (by simpa using hx)),
    pinch_eq_sum_of_subset_spectrum A B (s := s)
      (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx)),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hP : eigenspaceProj A' μ = U' * eigenspaceProj A μ * star U' :=
    IsHermitian.eigenspaceProj_unitary_conj hA U μ
  have hUU : star U' * U' = 1 := Unitary.coe_star_mul_self U
  calc
    eigenspaceProj A' μ * (U' * B * star U') * eigenspaceProj A' μ
      = U' * eigenspaceProj A μ * (star U' * U') * B * (star U' * U') *
          eigenspaceProj A μ * star U' := by
        rw [hP]
        simp [mul_assoc]
    _ = U' * (eigenspaceProj A μ * B * eigenspaceProj A μ) * star U' := by
        simp [hUU, mul_assoc]

/-- Star-unitary conjugation equivariance $E_{U^* A U}(U^* B U) = U^* E_A(B) U$ of spectral
pinching for a Hermitian matrix $A$. -/
theorem IsHermitian.pinch_star_unitary_conj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup d 𝕜) (B : Matrix d d 𝕜) :
    pinch (star (U : Matrix d d 𝕜) * A * (U : Matrix d d 𝕜))
        (star (U : Matrix d d 𝕜) * B * (U : Matrix d d 𝕜)) =
      star (U : Matrix d d 𝕜) * pinch A B * (U : Matrix d d 𝕜) := by
  simpa using IsHermitian.pinch_unitary_conj hA (star U) B

/-! ### Diagonal Pinching Formulas -/

private lemma eigenspaceProj_diagonal_sandwich_apply (a : d → ℝ) (B : Matrix d d 𝕜) (μ : ℝ)
    (i j : d) :
    ((eigenspaceProj (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜) μ * B *
        eigenspaceProj (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜) μ) : Matrix d d 𝕜) i j =
      ((Set.indicator {μ} (1 : ℝ → ℝ) (a i) : ℝ) : 𝕜) * B i j *
        ((Set.indicator {μ} (1 : ℝ → ℝ) (a j) : ℝ) : 𝕜) := by
  rw [eigenspaceProj_diagonal, mul_diagonal, diagonal_mul]

/-- Entry formula on equal diagonal blocks: if $a_i = a_j$, then
$(E_{\mathrm{diag}(a)}(B))_{i,j} = B_{i,j}$. -/
theorem pinch_diagonal_apply_of_eq (a : d → ℝ) (B : Matrix d d 𝕜) {i j : d} (h : a i = a j) :
    (pinch (diagonal (RCLike.ofReal ∘ a)) B) i j = B i j := by
  classical
  set s : Finset ℝ :=
    (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜).finite_real_spectrum.toFinset ∪ {a i}
  have hsum := congr_fun₂ (pinch_eq_sum_of_subset_spectrum
    (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜) B
    (s := s) (fun x hx ↦ Finset.mem_union_left _ (by simpa using hx))) i j
  rw [_root_.Matrix.sum_apply] at hsum
  rw [hsum, Finset.sum_eq_single (a i)]
  · rw [eigenspaceProj_diagonal_sandwich_apply a B, ← h]
    simp
  · intro μ _ hμ
    rw [eigenspaceProj_diagonal_sandwich_apply a B, Set.indicator_of_notMem (by simp [hμ.symm])]
    simp
  · intro hnot
    exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_singleton_self (a i))))

/-- Entry vanishing between distinct diagonal blocks: if $a_i \ne a_j$, then
$(E_{\mathrm{diag}(a)}(B))_{i,j} = 0$. -/
theorem pinch_diagonal_apply_of_ne (a : d → ℝ) (B : Matrix d d 𝕜) {i j : d} (h : a i ≠ a j) :
    (pinch (diagonal (RCLike.ofReal ∘ a)) B) i j = 0 := by
  classical
  set s : Finset ℝ :=
    (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜).finite_real_spectrum.toFinset
  have hsum := congr_fun₂ (pinch_eq_sum_of_subset_spectrum
    (diagonal (RCLike.ofReal ∘ a) : Matrix d d 𝕜) B
    (s := s) (by simp [s])) i j
  rw [_root_.Matrix.sum_apply] at hsum
  rw [hsum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [eigenspaceProj_diagonal_sandwich_apply a B]
  by_cases hi : a i = μ
  · have hj : a j ≠ μ := hi ▸ h.symm
    rw [Set.indicator_of_notMem (show a j ∉ {μ} by simp [hj])]
    simp
  · rw [Set.indicator_of_notMem (show a i ∉ {μ} by simp [hi])]
    simp

/-- When the diagonal eigenvalues $a : d \to \mathbb{R}$ are pairwise distinct, pinching against
$\mathrm{diag}(a)$ collapses $B$ to its main diagonal $\mathrm{diag}(B_{i,i})$. -/
theorem pinch_diagonal_of_injective {a : d → ℝ} (ha : Function.Injective a) (B : Matrix d d 𝕜) :
    pinch (diagonal (RCLike.ofReal ∘ a)) B = diagonal B.diag := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [pinch_diagonal_apply_of_eq a B rfl, diagonal_apply_eq, diag_apply]
  · rw [pinch_diagonal_apply_of_ne a B (ha.ne hij), diagonal_apply_ne _ hij]

end General

/-! ### Domain-Authentic Witnesses: Off-Diagonal Elimination and Eigenvalue Coalescence -/

section Witnesses

/-- Concrete $2 \times 2$ real positive definite witness: pinching the non-diagonal positive
definite matrix $B = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ against
$A = \mathrm{diag}(1, 2)$ eliminates the off-diagonal entries to produce $2 I_2$ while preserving
strict positive definiteness. -/
theorem pinching_posDef_offDiag_elimination_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := of fun i j : Fin 2 ↦ if i = j then 2 else 1
    B.PosDef ∧ B 0 1 ≠ 0 ∧ ¬ Commute A B ∧
      pinch A B = diagonal ![2, 2] ∧ (pinch A B) 0 1 = 0 ∧ (pinch A B).PosDef := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ ?_
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hall
      apply hx
      ext i
      fin_cases i <;> simp [hall]
    have hquad : star x ⬝ᵥ (B *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [B, dotProduct, mulVec, Fin.sum_univ_two, of_apply, Pi.star_apply, star_trivial,
        Fin.isValue]
      norm_num
      ring
    rw [hquad]
    rcases hx01 with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hinj : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hpinch : pinch A B = diagonal ![2, 2] := by
    have h1 : A = diagonal (RCLike.ofReal ∘ (![1, 2] : Fin 2 → ℝ)) := rfl
    rw [h1, pinch_diagonal_of_injective hinj B]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hp01 : (pinch A B) 0 1 = 0 := by simp [hpinch]
  have hcomm : ¬ Commute A B := by
    rw [← IsHermitian.pinch_eq_self_iff_commute hA]
    intro heq
    have := congr_fun₂ heq 0 1
    rw [hp01] at this
    exact hB01 this.symm
  exact ⟨hB, hB01, hcomm, hpinch, hp01, IsHermitian.posDef_pinch hA hB⟩

/-- Eigenvalue-coalescence jump witness on $\mathbb{R}^{3 \times 3}$: for the Hermitian pencil
$A_t = \mathrm{diag}(1, 2 t, 0)$ and the fixed symmetric matrix $B$ with $B_{0,1} = 1 \ne 0$, one
has $(E_{A_t}(B))_{0,1} = 0$ for every $t \ne 1/2$, whereas at the coalescence point $t = 1/2$ one
has $(E_{A_{1/2}}(B))_{0,1} = B_{0,1} = 1 \ne 0$, so $t \mapsto E_{A_t}(B)$ is discontinuous at
$t = 1/2$. -/
theorem pinching_eigenvalue_coalescence_jump_fin_three :
    let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ diagonal ![1, 2 * t, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := of fun i j : Fin 3 ↦ if i = j then 2 else 1
    B.IsHermitian ∧ B 0 1 ≠ 0 ∧
      (∀ t : ℝ, t ≠ 1 / 2 → (pinch (A t) B) 0 1 = 0) ∧
      (pinch (A (1 / 2)) B) 0 1 = B 0 1 ∧
      ¬ ContinuousAt (fun t : ℝ ↦ pinch (A t) B) (1 / 2) := by
  intro A B
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hB01 : B 0 1 = 1 := by simp [B]
  have hoff : ∀ t : ℝ, t ≠ 1 / 2 → (pinch (A t) B) 0 1 = 0 := by
    intro t ht
    have hA_eq : A t = diagonal (RCLike.ofReal ∘ (![1, 2 * t, 0] : Fin 3 → ℝ)) := rfl
    rw [hA_eq]
    refine pinch_diagonal_apply_of_ne (![1, 2 * t, 0] : Fin 3 → ℝ) B ?_
    simp only [Fin.isValue, cons_val_zero, cons_val_one]
    intro heq
    apply ht
    linarith
  have hcoal : (pinch (A (1 / 2)) B) 0 1 = B 0 1 := by
    have hA_eq : A (1 / 2) = diagonal (RCLike.ofReal ∘ (![1, 2 * (1 / 2 : ℝ), 0] : Fin 3 → ℝ)) :=
      rfl
    rw [hA_eq]
    refine pinch_diagonal_apply_of_eq (![1, 2 * (1 / 2 : ℝ), 0] : Fin 3 → ℝ) B ?_
    norm_num
  refine ⟨hB_herm, by simp [hB01], hoff, hcoal, fun hcont ↦ ?_⟩
  have hentry : ContinuousAt (fun t : ℝ ↦ (pinch (A t) B) 0 1) (1 / 2) :=
    (continuous_apply (1 : Fin 3)).continuousAt.comp
      ((continuous_apply (0 : Fin 3)).continuousAt.comp hcont)
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 := hentry.tendsto.comp htend
  have hzero_seq : (fun k : ℕ ↦ (pinch (A ((1 / 2 : ℝ) + 1 / ((k : ℝ) + 1))) B) 0 1) =
      fun _ ↦ 0 := by
    ext k
    refine hoff _ ?_
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  rw [Function.comp_def, hzero_seq, hcoal, hB01] at hlim1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1).symm

end Witnesses

end PaperLib.Matrix
