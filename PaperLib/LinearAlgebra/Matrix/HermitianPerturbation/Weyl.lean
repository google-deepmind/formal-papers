module

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weyl's Eigenvalue Perturbation Inequality and Continuity of Hermitian Spectra

This module develops Rayleigh-quotient spectral bounds on ordered eigenspace spans, Weyl's
operator-norm eigenvalue perturbation inequality, continuous dependence of ordered eigenvalues on
Hermitian matrix families over `RCLike` scalar fields (`ℝ` and `ℂ`), and concrete `Fin 2`
real symmetric witnesses, all proved under standard Lean axioms:

1. **Rayleigh-quotient spectral bounds on ordered eigenspace spans**:
   for a Hermitian matrix `A : Matrix n n 𝕜` (`[RCLike 𝕜]`, `[Fintype n]`, `[DecidableEq n]`),
   the top `k + 1` eigenvectors span `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan hA k` of
   dimension `k + 1`, on which `hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜`,
   and the bottom `|n| - k` eigenvectors span `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan hA k`
   of dimension `|n| - k`, on which
   `RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖x‖ ^ 2`.
2. **Weyl's operator-norm perturbation inequality**:
   intersecting `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan hA k` and
   `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan hB k` via
   `PaperLib.Submodule.exists_mem_ne_zero_of_finrank_add_finrank_gt` yields
   `|hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤`
   `‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖`
   (`PaperLib.Matrix.IsHermitian.abs_eigenvalues₀_sub_le`) and its matrix-indexed counterpart
   `|hA.eigenvalues i - hB.eigenvalues i| ≤`
   `‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖`
   (`PaperLib.Matrix.IsHermitian.abs_eigenvalues_sub_le`).
3. **Continuity of ordered eigenvalues**:
   via `LinearMap.continuous_of_finiteDimensional` on `Matrix.toEuclideanLin`, every continuous
   family `A : X → Matrix n n 𝕜` of Hermitian matrices has continuous ordered eigenvalues
   `PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀` and
   `PaperLib.Matrix.IsHermitian.continuous_eigenvalues`.
4. **Internal `Fin 2` real symmetric sanity checks**:
   private `Fin 2` examples verify non-commuting real symmetric perturbations (`A = !![9, 12;`
   `12, -9]`, `B = !![5, 12; 12, -5]`, `2 ≤ 4`) and continuity along linear homotopies.

## Main definitions

- `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan`
- `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan`

## Main results

- `PaperLib.Submodule.exists_mem_ne_zero_of_finrank_add_finrank_gt`
- `PaperLib.Matrix.IsHermitian.re_inner_toEuclideanLin_eq_sum`
- `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan_def`,
  `PaperLib.Matrix.IsHermitian.finrank_upperEigenspaceSpan`,
  `PaperLib.Matrix.IsHermitian.eigenvalues₀_mul_norm_sq_le_re_inner_of_mem_upperEigenspaceSpan`
- `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan_def`,
  `PaperLib.Matrix.IsHermitian.finrank_lowerEigenspaceSpan`,
  `PaperLib.Matrix.IsHermitian.re_inner_le_eigenvalues₀_mul_norm_sq_of_mem_lowerEigenspaceSpan`
- `PaperLib.Matrix.IsHermitian.eigenvalues₀_sub_eigenvalues₀_le`
- `PaperLib.Matrix.IsHermitian.abs_eigenvalues₀_sub_le`
- `PaperLib.Matrix.IsHermitian.abs_eigenvalues_sub_le`
- `PaperLib.Matrix.IsHermitian.continuous_eigenvalues₀`
- `PaperLib.Matrix.IsHermitian.continuous_eigenvalues`

## References

- Hermann Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen (mit einer Anwendung auf die Theorie der Hohlraumstrahlung)*,
  Mathematische Annalen **71** (1912), 441–479, `doi:10.1007/bf01456804`.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
- Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  `doi:10.1007/978-3-642-66282-9`.
* Andy Wathen, *On complex eigenvalues of a real nonsymmetric matrix*, arXiv:2503.18501 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Submodule

open _root_.Submodule

/-- If the dimensions of two submodules `U` and `W` of a finite-dimensional vector space `V` sum
to strictly more than `Module.finrank K V`, then `U ⊓ W` contains a nonzero vector. -/
theorem exists_mem_ne_zero_of_finrank_add_finrank_gt
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {U W : Submodule K V} (h : Module.finrank K V < Module.finrank K U + Module.finrank K W) :
    ∃ x ∈ U ⊓ W, x ≠ 0 := by
  refine _root_.Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ ?_
  have hle := _root_.Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hbot)
  omega

end PaperLib.Submodule

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Rayleigh-Quotient Spectral Bounds on Ordered Eigenspace Spans -/

section RayleighBounds

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma orderedEigenvector_orthonormal
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Orthonormal 𝕜 (fun j : Fin (Fintype.card n) ↦
      (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
        EuclideanSpace 𝕜 n)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  exact hA.eigenvectorBasis.orthonormal.comp e e.injective

private lemma toEuclideanLin_orderedEigenvector
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (j : Fin (Fintype.card n)) :
    A.toEuclideanLin
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j)) =
      (hA.eigenvalues₀ j : 𝕜) •
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
          EuclideanSpace 𝕜 n) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  apply WithLp.ofLp_injective 2
  have hmul := hA.mulVec_eigenvectorBasis (e j)
  have heig : hA.eigenvalues (e j) = hA.eigenvalues₀ j := by
    simp [_root_.Matrix.IsHermitian.eigenvalues, e]
  simpa only [toLpLin_apply, WithLp.ofLp_smul, heig,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hmul

private lemma finrank_span_image_orthonormal
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {u : ι → E} (hu : Orthonormal 𝕜 u) (s : Finset ι) :
    Module.finrank 𝕜 (_root_.Submodule.span 𝕜 (u '' (s : Set ι))) = s.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card
    (hu.linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe s)

private lemma inner_eq_zero_of_mem_span_image_orthonormal
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {u : ι → E} (hu : Orthonormal 𝕜 u) (s : Finset ι) {x : E}
    (hx : x ∈ _root_.Submodule.span 𝕜 (u '' (s : Set ι))) {j : ι} (hj : j ∉ s) :
    ⟪u j, x⟫_𝕜 = 0 := by
  induction hx using _root_.Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact hu.2 (fun hji ↦ hj (hji ▸ hi))
  | zero => exact inner_zero_right _
  | add v w _ _ hv hw => rw [inner_add_right, hv, hw, add_zero]
  | smul c v _ hv => rw [inner_smul_right, hv, mul_zero]

/-- Spectral Rayleigh expansion for a Hermitian matrix `A`: for any `x : EuclideanSpace 𝕜 n`,
`RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜` equals `∑ j, hA.eigenvalues₀ j * ‖⟪u_j, x⟫_𝕜‖ ^ 2`, where
`u_j` are the ordered orthonormal eigenvectors of `A`. -/
theorem IsHermitian.re_inner_toEuclideanLin_eq_sum
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
      ∑ j : Fin (Fintype.card n),
        hA.eigenvalues₀ j *
          ‖⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j),
            x⟫_𝕜‖ ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n := fun j ↦ hA.eigenvectorBasis (e j)
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner x (A.toEuclideanLin x), ← e.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change RCLike.re (⟪x, u j⟫_𝕜 * ⟪u j, A.toEuclideanLin x⟫_𝕜) =
    hA.eigenvalues₀ j * ‖⟪u j, x⟫_𝕜‖ ^ 2
  have hterm : ⟪x, u j⟫_𝕜 * ⟪u j, A.toEuclideanLin x⟫_𝕜 =
      ((hA.eigenvalues₀ j * ‖⟪u j, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← hsymm (u j) x, toEuclideanLin_orderedEigenvector hA j,
      inner_smul_left, RCLike.conj_ofReal, ← mul_assoc,
      mul_comm ⟪x, u j⟫_𝕜 _, mul_assoc,
      ← inner_conj_symm x (u j), RCLike.conj_mul]
    push_cast
    rfl
  rw [hterm, RCLike.ofReal_re]

private lemma norm_sq_and_re_inner_eq_sum_of_mem_span
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card n)))
    {x : EuclideanSpace 𝕜 n}
    (hx : x ∈ _root_.Submodule.span 𝕜
      ((fun j : Fin (Fintype.card n) ↦
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
          EuclideanSpace 𝕜 n)) '' (s : Set (Fin (Fintype.card n))))) :
    ‖x‖ ^ 2 = ∑ j ∈ s,
        ‖⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j),
          x⟫_𝕜‖ ^ 2 ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 =
        ∑ j ∈ s, hA.eigenvalues₀ j *
          ‖⟪hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j),
            x⟫_𝕜‖ ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let u : Fin (Fintype.card n) → EuclideanSpace 𝕜 n := fun j ↦ hA.eigenvectorBasis (e j)
  have hzero : ∀ j ∉ s, ⟪u j, x⟫_𝕜 = 0 := fun j hj ↦
    inner_eq_zero_of_mem_span_image_orthonormal (orderedEigenvector_orthonormal hA) s hx hj
  constructor
  · rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right x, ← e.sum_comp]
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
    change ‖⟪u j, x⟫_𝕜‖ ^ 2 = 0
    simp [hzero j hj]
  · rw [IsHermitian.re_inner_toEuclideanLin_eq_sum hA x]
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
    change hA.eigenvalues₀ j * ‖⟪u j, x⟫_𝕜‖ ^ 2 = 0
    simp [hzero j hj]

/-- The subspace of `EuclideanSpace 𝕜 n` spanned by the first `k + 1` ordered eigenvectors
`u₀, …, u_k` of a Hermitian matrix `A`, corresponding to `λ₀(A) ≥ ⋯ ≥ λ_k(A)`. -/
noncomputable def IsHermitian.upperEigenspaceSpan
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    _root_.Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  _root_.Submodule.span 𝕜
    ((fun j : Fin (Fintype.card n) ↦
      (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
        EuclideanSpace 𝕜 n)) '' Set.Iic k)

/-- Defining formula for `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan`. -/
theorem IsHermitian.upperEigenspaceSpan_def
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    IsHermitian.upperEigenspaceSpan hA k =
      _root_.Submodule.span 𝕜
        ((fun j : Fin (Fintype.card n) ↦
          (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
            EuclideanSpace 𝕜 n)) '' Set.Iic k) := by
  rw [IsHermitian.upperEigenspaceSpan]

/-- The top ordered eigenspace span `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan hA k`
has dimension `k + 1`. -/
@[simp]
theorem IsHermitian.finrank_upperEigenspaceSpan
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    Module.finrank 𝕜 (IsHermitian.upperEigenspaceSpan hA k) = (k : ℕ) + 1 := by
  rw [IsHermitian.upperEigenspaceSpan_def, ← Finset.coe_Iic]
  exact (finrank_span_image_orthonormal
    (orderedEigenvector_orthonormal hA) (Finset.Iic k)).trans (Fin.card_Iic k)

/-- **Lower Rayleigh-quotient spectral bound on the top eigenspace span**: for every vector `x`
in `PaperLib.Matrix.IsHermitian.upperEigenspaceSpan hA k`,
`hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜`. -/
theorem IsHermitian.eigenvalues₀_mul_norm_sq_le_re_inner_of_mem_upperEigenspaceSpan
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {k : Fin (Fintype.card n)}
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ IsHermitian.upperEigenspaceSpan hA k) :
    hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [IsHermitian.upperEigenspaceSpan_def, ← Finset.coe_Iic] at hx
  obtain ⟨hnorm, hquad⟩ := norm_sq_and_re_inner_eq_sum_of_mem_span hA (Finset.Iic k) hx
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp hj)) (sq_nonneg _)

/-- The subspace of `EuclideanSpace 𝕜 n` spanned by the trailing `|n| - k` ordered eigenvectors
`w_k, …, w_{n-1}` of a Hermitian matrix `B`, corresponding to `λ_k(B) ≥ ⋯ ≥ λ_{n-1}(B)`. -/
noncomputable def IsHermitian.lowerEigenspaceSpan
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    _root_.Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  _root_.Submodule.span 𝕜
    ((fun j : Fin (Fintype.card n) ↦
      (hB.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
        EuclideanSpace 𝕜 n)) '' Set.Ici k)

/-- Defining formula for `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan`. -/
theorem IsHermitian.lowerEigenspaceSpan_def
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    IsHermitian.lowerEigenspaceSpan hB k =
      _root_.Submodule.span 𝕜
        ((fun j : Fin (Fintype.card n) ↦
          (hB.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j) :
            EuclideanSpace 𝕜 n)) '' Set.Ici k) := by
  rw [IsHermitian.lowerEigenspaceSpan]

/-- The trailing ordered eigenspace span `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan hB k`
has dimension `|n| - k`. -/
@[simp]
theorem IsHermitian.finrank_lowerEigenspaceSpan
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    Module.finrank 𝕜 (IsHermitian.lowerEigenspaceSpan hB k) = Fintype.card n - (k : ℕ) := by
  rw [IsHermitian.lowerEigenspaceSpan_def, ← Finset.coe_Ici]
  exact (finrank_span_image_orthonormal
    (orderedEigenvector_orthonormal hB) (Finset.Ici k)).trans (Fin.card_Ici k)

/-- **Upper Rayleigh-quotient spectral bound on the trailing eigenspace span**: for every vector `x`
in `PaperLib.Matrix.IsHermitian.lowerEigenspaceSpan hB k`,
`RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 ≤ hB.eigenvalues₀ k * ‖x‖ ^ 2`. -/
theorem IsHermitian.re_inner_le_eigenvalues₀_mul_norm_sq_of_mem_lowerEigenspaceSpan
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) {k : Fin (Fintype.card n)}
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ IsHermitian.lowerEigenspaceSpan hB k) :
    RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 ≤ hB.eigenvalues₀ k * ‖x‖ ^ 2 := by
  rw [IsHermitian.lowerEigenspaceSpan_def, ← Finset.coe_Ici] at hx
  obtain ⟨hnorm, hquad⟩ := norm_sq_and_re_inner_eq_sum_of_mem_span hB (Finset.Ici k) hx
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (hB.eigenvalues₀_antitone (Finset.mem_Ici.mp hj)) (sq_nonneg _)

end RayleighBounds

/-! ### 2. Weyl's Operator-Norm Perturbation Inequality -/

section WeylInequality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- **One-sided Weyl eigenvalue perturbation bound**: for Hermitian matrices `A, B : Matrix n n 𝕜`
and any `k : Fin (Fintype.card n)`,
`hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖`.
-/
theorem IsHermitian.eigenvalues₀_sub_eigenvalues₀_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) <
      Module.finrank 𝕜 (IsHermitian.upperEigenspaceSpan hA k) +
        Module.finrank 𝕜 (IsHermitian.lowerEigenspaceSpan hB k) := by
    rw [finrank_euclideanSpace, IsHermitian.finrank_upperEigenspaceSpan,
      IsHermitian.finrank_lowerEigenspaceSpan]
    omega
  obtain ⟨x, hx, hx0⟩ := PaperLib.Submodule.exists_mem_ne_zero_of_finrank_add_finrank_gt hdim
  obtain ⟨hxU, hxW⟩ := _root_.Submodule.mem_inf.mp hx
  have hlow := IsHermitian.eigenvalues₀_mul_norm_sq_le_re_inner_of_mem_upperEigenspaceSpan hA hxU
  have hupp := IsHermitian.re_inner_le_eigenvalues₀_mul_norm_sq_of_mem_lowerEigenspaceSpan hB hxW
  set T := (toEuclideanLin (A - B)).toContinuousLinearMap
  have hdiff : RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 - RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 =
      RCLike.re ⟪x, T x⟫_𝕜 := by
    have hsub : T x = A.toEuclideanLin x - B.toEuclideanLin x := by
      simp [T, map_sub]
    rw [hsub, inner_sub_right, map_sub]
  have hcs : RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖T‖ * ‖x‖ ^ 2 := by
    calc RCLike.re ⟪x, T x⟫_𝕜
        ≤ ‖⟪x, T x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
      _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  have hmul : (hA.eigenvalues₀ k - hB.eigenvalues₀ k) * ‖x‖ ^ 2 ≤ ‖T‖ * ‖x‖ ^ 2 := by
    linarith
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx0)
  exact le_of_mul_le_mul_right hmul hpos

/-- **Weyl's eigenvalue perturbation inequality** for decreasingly sorted eigenvalues
`Matrix.IsHermitian.eigenvalues₀`: for any Hermitian matrices `A, B : Matrix n n 𝕜` and any index
`k : Fin (Fintype.card n)`,
`|hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖`.
-/
theorem IsHermitian.abs_eigenvalues₀_sub_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  have hAB := IsHermitian.eigenvalues₀_sub_eigenvalues₀_le hA hB k
  have hBA := IsHermitian.eigenvalues₀_sub_eigenvalues₀_le hB hA k
  have hnorm : ‖(toEuclideanLin (B - A)).toContinuousLinearMap‖ =
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
    have hneg : (toEuclideanLin (B - A)).toContinuousLinearMap =
        -(toEuclideanLin (A - B)).toContinuousLinearMap := by
      rw [← neg_sub A B, map_neg, map_neg]
    rw [hneg, norm_neg]
  rw [hnorm] at hBA
  exact abs_sub_le_iff.mpr ⟨hAB, hBA⟩

/-- **Weyl's eigenvalue perturbation inequality** for matrix-indexed eigenvalues
`Matrix.IsHermitian.eigenvalues`: for any Hermitian matrices `A, B : Matrix n n 𝕜` and any index
`i : n`,
`|hA.eigenvalues i - hB.eigenvalues i| ≤ ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖`.
-/
theorem IsHermitian.abs_eigenvalues_sub_le
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : n) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ :=
  IsHermitian.abs_eigenvalues₀_sub_le hA hB
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i)

end WeylInequality

/-! ### 3. Continuity of Ordered Eigenvalues -/

section Continuity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Continuity of decreasingly sorted eigenvalues**: along any continuous family
`A : X → Matrix n n 𝕜` of Hermitian matrices on a topological space `X`, each sorted eigenvalue
function `x ↦ (hA x).eigenvalues₀ k` is continuous. -/
theorem IsHermitian.continuous_eigenvalues₀
    {X : Type*} [TopologicalSpace X] {A : X → Matrix n n 𝕜}
    (hA : ∀ x, (A x).IsHermitian) (hcont : Continuous A)
    (k : Fin (Fintype.card n)) :
    Continuous (fun x ↦ (hA x).eigenvalues₀ k) := by
  let Φ : Matrix n n 𝕜 →ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (toEuclideanLin (𝕜 := 𝕜) (m := n) (n := n)).toLinearMap
  have hΦ : Continuous (fun x ↦ Φ (A x)) :=
    Φ.continuous_of_finiteDimensional.comp hcont
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hU := Metric.continuousAt_iff'.mp (hΦ.continuousAt (x := x₀)) ε hε
  refine hU.mono fun x hx ↦ ?_
  have hweyl := IsHermitian.abs_eigenvalues₀_sub_le (hA x) (hA x₀) k
  have hdist : ‖(toEuclideanLin (A x - A x₀)).toContinuousLinearMap‖ =
      dist (Φ (A x)) (Φ (A x₀)) := by
    rw [dist_eq_norm]
    congr 1
    simp [Φ, map_sub]
  rw [Real.dist_eq]
  linarith

/-- **Continuity of matrix-indexed eigenvalues**: along any continuous family
`A : X → Matrix n n 𝕜` of Hermitian matrices on a topological space `X`, each eigenvalue function
`x ↦ (hA x).eigenvalues i` is continuous. -/
theorem IsHermitian.continuous_eigenvalues
    {X : Type*} [TopologicalSpace X] {A : X → Matrix n n 𝕜}
    (hA : ∀ x, (A x).IsHermitian) (hcont : Continuous A) (i : n) :
    Continuous (fun x ↦ (hA x).eigenvalues i) := by
  simpa only [_root_.Matrix.IsHermitian.eigenvalues] using
    IsHermitian.continuous_eigenvalues₀ hA hcont
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i)

end Continuity

/-! ### 4. Concrete `Fin 2` Real Symmetric Perturbation Witness -/

section Witness

open Polynomial

private lemma eigenvalues₀_fin_two_of_trace_det
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) {a b : ℝ} (hba : b ≤ a)
    (htr : M.trace = a + b) (hdet : M.det = a * b) :
    hM.eigenvalues₀ 0 = a ∧ hM.eigenvalues₀ 1 = b := by
  have hchar : M.charpoly = (X - C a) * (X - C b) := by
    rw [M.charpoly_fin_two, htr, hdet]
    simp only [map_add, map_mul]
    ring
  have hroots : M.charpoly.roots = {a, b} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hpair : ([a, b] : List ℝ).Pairwise (fun x y ↦ decide (x ≥ y) = true) := by
    simp [hba]
  have hmerge : ([a, b] : List ℝ).mergeSort (fun x y ↦ decide (x ≥ y)) = [a, b] :=
    List.mergeSort_of_pairwise hpair
  have hofFn : List.ofFn hM.eigenvalues₀ = [hM.eigenvalues₀ 0, hM.eigenvalues₀ 1] :=
    List.ofFn_eq_map
  have hcoe : ({a, b} : Multiset ℝ) = ↑([a, b] : List ℝ) := rfl
  have hre : (({a, b} : Multiset ℝ).map RCLike.re).sort (· ≥ ·) = [a, b] := by
    have hmap : ({a, b} : Multiset ℝ).map RCLike.re = ↑([a, b] : List ℝ) := by
      rw [hcoe]
      simp [RCLike.re_to_real]
    rw [hmap, Multiset.coe_sort]
    exact hmerge
  rw [hre, hofFn] at hsort
  simp only [List.cons.injEq, and_true] at hsort
  exact ⟨hsort.1.symm, hsort.2.symm⟩

private lemma isHermitian_witnessA : (!![(9 : ℝ), 12; 12, -9]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isHermitian_witnessB : (!![(5 : ℝ), 12; 12, -5]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eigenvalues₀_witnessA :
    isHermitian_witnessA.eigenvalues₀ 0 = 15 ∧ isHermitian_witnessA.eigenvalues₀ 1 = -15 :=
  eigenvalues₀_fin_two_of_trace_det isHermitian_witnessA (by norm_num)
    (by simp [_root_.Matrix.trace, _root_.Matrix.diag])
    (by simp [_root_.Matrix.det_fin_two]; norm_num)

private lemma eigenvalues₀_witnessB :
    isHermitian_witnessB.eigenvalues₀ 0 = 13 ∧ isHermitian_witnessB.eigenvalues₀ 1 = -13 :=
  eigenvalues₀_fin_two_of_trace_det isHermitian_witnessB (by norm_num)
    (by simp [_root_.Matrix.trace, _root_.Matrix.diag])
    (by simp [_root_.Matrix.det_fin_two]; norm_num)

-- Concrete `Fin 2` real symmetric eigenvalue-perturbation sanity check.
private theorem weylPerturbationWitness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![9, 12; 12, -9]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![5, 12; 12, -5]
    ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
      A * B ≠ B * A ∧
      hA.eigenvalues₀ 0 = 15 ∧
      hA.eigenvalues₀ 1 = -15 ∧
      hB.eigenvalues₀ 0 = 13 ∧
      hB.eigenvalues₀ 1 = -13 ∧
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ = 4 ∧
      ∀ k : Fin 2,
        |hA.eigenvalues₀ k - hB.eigenvalues₀ k| = 2 ∧
        |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤
          ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![9, 12; 12, -9]
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![5, 12; 12, -5]
  have hnoncomm : A * B ≠ B * A := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, B, _root_.Matrix.mul_apply] at h01
    norm_num at h01
  obtain ⟨hA0, hA1⟩ := eigenvalues₀_witnessA
  obtain ⟨hB0, hB1⟩ := eigenvalues₀_witnessB
  set T := (toEuclideanLin (A - B)).toContinuousLinearMap
  have hT_le : ‖T‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
      have hTx0 : (T x) 0 = 4 * x 0 := by
        change ((A - B) *ᵥ x.ofLp) 0 = 4 * x.ofLp 0
        rw [mulVec, dotProduct, Fin.sum_univ_two]
        have h00 : (A - B) 0 0 = 4 := by simp [A, B]; norm_num
        have h01 : (A - B) 0 1 = 0 := by simp [A, B]
        rw [h00, h01]
        ring
      have hTx1 : (T x) 1 = -4 * x 1 := by
        change ((A - B) *ᵥ x.ofLp) 1 = -4 * x.ofLp 1
        rw [mulVec, dotProduct, Fin.sum_univ_two]
        have h10 : (A - B) 1 0 = 0 := by simp [A, B]
        have h11 : (A - B) 1 1 = -4 := by simp [A, B]; norm_num
        rw [h10, h11]
        ring
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, hTx0, hTx1]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hT_ge : 4 ≤ ‖T‖ := by
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hTe₀ : ‖T e₀‖ = 4 := by
      have h0 : (T e₀) 0 = 4 := by
        simp [T, A, B, e₀, toEuclideanLin, toLpLin_apply]
        norm_num
      have h1 : (T e₀) 1 = 0 := by
        simp [T, A, B, e₀, toEuclideanLin, toLpLin_apply]
      have hsq : ‖T e₀‖ ^ 2 = 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    simpa [he₀, hTe₀] using T.le_opNorm e₀
  have hT_eq : ‖T‖ = 4 := le_antisymm hT_le hT_ge
  refine ⟨isHermitian_witnessA, isHermitian_witnessB, hnoncomm, hA0, hA1, hB0, hB1, hT_eq,
    fun k ↦ ?_⟩
  refine ⟨?_, IsHermitian.abs_eigenvalues₀_sub_le isHermitian_witnessA isHermitian_witnessB k⟩
  fin_cases k
  · change |isHermitian_witnessA.eigenvalues₀ 0 - isHermitian_witnessB.eigenvalues₀ 0| = 2
    rw [hA0, hB0]
    norm_num
  · change |isHermitian_witnessA.eigenvalues₀ 1 - isHermitian_witnessB.eigenvalues₀ 1| = 2
    rw [hA1, hB1]
    norm_num

-- Concrete `Fin 2` continuous symmetric family sanity check.
private theorem weylContinuousFamilyWitness :
    let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ (1 - t) • !![5, 12; 12, -5] + t • !![9, 12; 12, -9]
    ∃ hC : ∀ t, (C t).IsHermitian,
      (∀ k : Fin 2, Continuous (fun t ↦ (hC t).eigenvalues₀ k)) ∧
      (∀ i : Fin 2, Continuous (fun t ↦ (hC t).eigenvalues i)) ∧
      (hC 0).eigenvalues₀ 0 = 13 ∧
      (hC 0).eigenvalues₀ 1 = -13 ∧
      (hC 1).eigenvalues₀ 0 = 15 ∧
      (hC 1).eigenvalues₀ 1 = -15 := by
  dsimp only
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ (1 - t) • !![(5 : ℝ), 12; 12, -5] + t • !![(9 : ℝ), 12; 12, -9]
  have hC : ∀ t, (C t).IsHermitian := fun t ↦
    (isHermitian_witnessB.smul (IsSelfAdjoint.all (1 - t))).add
      (isHermitian_witnessA.smul (IsSelfAdjoint.all t))
  have hcont : Continuous C :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hC0 : C 0 = !![(5 : ℝ), 12; 12, -5] := by simp [C]
  have hC1 : C 1 = !![(9 : ℝ), 12; 12, -9] := by simp [C]
  have h00 : (hC 0).eigenvalues₀ 0 = 13 := by
    simpa only [hC0] using eigenvalues₀_witnessB.1
  have h01 : (hC 0).eigenvalues₀ 1 = -13 := by
    simpa only [hC0] using eigenvalues₀_witnessB.2
  have h10 : (hC 1).eigenvalues₀ 0 = 15 := by
    simpa only [hC1] using eigenvalues₀_witnessA.1
  have h11 : (hC 1).eigenvalues₀ 1 = -15 := by
    simpa only [hC1] using eigenvalues₀_witnessA.2
  exact ⟨hC, fun k ↦ IsHermitian.continuous_eigenvalues₀ hC hcont k,
    fun i ↦ IsHermitian.continuous_eigenvalues hC hcont i, h00, h01, h10, h11⟩

end Witness

end PaperLib.Matrix
