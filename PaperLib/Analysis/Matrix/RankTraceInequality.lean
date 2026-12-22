module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral Projections and the Hermitian Rank–Trace Eigenvalue Perturbation Inequality

For Hermitian matrices `A : Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module constructs
the canonical spectral projection onto the strictly positive eigenspace (`IsHermitian.posEigenProj`)
and the support projection onto the nonzero eigenspace (`IsHermitian.supportEigenProj`) via sums of
rank-one outer products `vecMulVec (v i) (star (v i))` over the eigenvector orthonormal basis
`hA.eigenvectorBasis`.

These spectral projections yield the **Hermitian Rank–Trace Eigenvalue Perturbation Inequality**
(`Matrix.rank_trace_ineq`): for `P` positive semidefinite with `P.rank ≤ r`, `Q` Hermitian with
positive inertia `hQ.posInertia ≤ b`, and `c ≥ 0`,
`c * RCLike.re P.trace - c ^ 2 / 4 * r + 2 * c * RCLike.re Q.trace - c ^ 2 * b ≤ ‖P + Q‖ ^ 2`
in the Frobenius norm (`open scoped Matrix.Norms.Frobenius`).

## Main declarations

- **Spectral projections**:
  `Matrix.IsHermitian.posEigenProj`, `Matrix.IsHermitian.posEigenProj_def`,
  `Matrix.IsHermitian.supportEigenProj`, `Matrix.IsHermitian.supportEigenProj_def`,
  `Matrix.IsHermitian.isStarProjection_posEigenProj`,
  `Matrix.IsHermitian.isStarProjection_supportEigenProj`,
  `Matrix.IsHermitian.posEigenProj_rank`, `Matrix.IsHermitian.supportEigenProj_rank`,
  `Matrix.IsHermitian.supportEigenProj_mul_self`,
  `Matrix.IsHermitian.mul_supportEigenProj_self`,
  `Matrix.IsHermitian.posSemidef_mul_posEigenProj`,
  `Matrix.IsHermitian.posSemidef_neg_mul_one_sub_posEigenProj`,
  `Matrix.IsHermitian.mul_supportEigenProj_eq_zero_of_mul_eq_zero`.
- **Rank–trace inequality**:
  `Matrix.rank_trace_ineq`, `Matrix.rank_trace_ineq_of_pos`,
  `Matrix.rank_trace_ineq_exact`, `Matrix.rank_trace_ineq_real`.
- **Nontrivial `Fin 2` witnesses**:
  `Matrix.exists_rank_trace_ineq_attainment_fin_two`,
  `Matrix.exists_rank_trace_ineq_strict_separation_fin_two`.

## References

* Madhuparna Das, Soumya Banerjee, *Proof Perplexity: A Probabilistic Approach to Measuring
  non-triviality in Machine Generated Proofs*, arXiv:2610.22612 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Finset InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Spectral Projections via Rank-One Outer Products -/

section SpectralProjections

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The orthogonal projection onto the strictly positive eigenspace of a Hermitian matrix `A`,
defined as the sum of rank-one outer products `vecMulVec vᵢ (star vᵢ)` over eigenvectors with
`0 < hA.eigenvalues i`. -/
noncomputable def IsHermitian.posEigenProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Matrix n n 𝕜 :=
  ∑ i ∈ Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i),
    vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp)

/-- Definitional formula for `Matrix.IsHermitian.posEigenProj`. -/
theorem IsHermitian.posEigenProj_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posEigenProj =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i),
        vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) :=
  rfl

/-- The orthogonal projection onto the support (range) eigenspace of a Hermitian matrix `A`,
defined as the sum of rank-one outer products `vecMulVec vᵢ (star vᵢ)` over eigenvectors with
`hA.eigenvalues i ≠ 0`. -/
noncomputable def IsHermitian.supportEigenProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Matrix n n 𝕜 :=
  ∑ i ∈ Finset.univ.filter (fun i : n ↦ hA.eigenvalues i ≠ 0),
    vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp)

/-- Definitional formula for `Matrix.IsHermitian.supportEigenProj`. -/
theorem IsHermitian.supportEigenProj_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.supportEigenProj =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hA.eigenvalues i ≠ 0),
        vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) :=
  rfl

private lemma isStarProjection_filter_eigenvectorBasis {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (P : n → Prop) [DecidablePred P] :
    IsStarProjection
      (∑ i ∈ Finset.univ.filter P,
        vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp)) := by
  let s := Finset.univ.filter P
  have hsum :
      ∑ i ∈ s, vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) =
        ∑ k : s, vecMulVec (hA.eigenvectorBasis k.val).ofLp (star
            (hA.eigenvectorBasis k.val).ofLp) :=
    (Finset.sum_coe_sort s _).symm
  rw [hsum]
  exact isStarProjection_sum_vecMulVec
    (hA.eigenvectorBasis.orthonormal.comp (fun k : s ↦ k.val) Subtype.val_injective)

private lemma filter_vecMulVec_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (P : n → Prop) [DecidablePred P] :
    ∑ i ∈ Finset.univ.filter P,
        vecMulVec (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if P i then (1 : 𝕜) else 0) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
    vecMulVec_apply, Pi.star_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_filter]

private lemma spectral_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

private lemma unitary_conjTranspose_mul_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma unitary_self_mul_conjTranspose {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n 𝕜) * (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

/-- `hA.posEigenProj` is an orthogonal projection (`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_posEigenProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsStarProjection hA.posEigenProj := by
  rw [posEigenProj_def]
  exact isStarProjection_filter_eigenvectorBasis hA _

/-- `hA.supportEigenProj` is an orthogonal projection (`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_supportEigenProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsStarProjection hA.supportEigenProj := by
  rw [supportEigenProj_def]
  exact isStarProjection_filter_eigenvectorBasis hA _

/-- The rank of `hA.posEigenProj` equals the positive inertia `hA.posInertia`. -/
@[simp, grind =]
theorem IsHermitian.posEigenProj_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posEigenProj.rank = hA.posInertia := by
  have htr_rk := isStarProjection_trace_eq_rank hA.isStarProjection_posEigenProj
  have hdiag : hA.posEigenProj =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ :=
    filter_vecMulVec_eq_conj_diagonal hA _
  have htr : hA.posEigenProj.trace = (hA.posInertia : 𝕜) := by
    rw [hdiag, trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self hA,
      Matrix.one_mul, trace_diagonal, hA.posInertia_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < hA.eigenvalues i <;> simp [hi]
  rw [htr] at htr_rk
  exact Nat.cast_injective htr_rk.symm

/-- The rank of `hA.supportEigenProj` equals `A.rank`. -/
@[simp, grind =]
theorem IsHermitian.supportEigenProj_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.supportEigenProj.rank = A.rank := by
  have htr_rk := isStarProjection_trace_eq_rank hA.isStarProjection_supportEigenProj
  have hdiag : hA.supportEigenProj =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ :=
    filter_vecMulVec_eq_conj_diagonal hA _
  have htr : hA.supportEigenProj.trace = (A.rank : 𝕜) := by
    rw [hdiag, trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self hA,
      Matrix.one_mul, trace_diagonal, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : hA.eigenvalues i ≠ 0 <;> simp [hi]
  rw [htr] at htr_rk
  exact Nat.cast_injective htr_rk.symm

/-- Left multiplication by the support projection fixes a Hermitian matrix:
`hA.supportEigenProj * A = A`. -/
@[simp, grind =]
theorem IsHermitian.supportEigenProj_mul_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.supportEigenProj * A = A := by
  rw [supportEigenProj_def, filter_vecMulVec_eq_conj_diagonal hA]
  conv_lhs => rhs; rw [spectral_eq_conj_diagonal hA]
  have hU := unitary_conjTranspose_mul_self hA
  have hdiag :
      diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) *
        diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) =
        diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) := by
    rw [diagonal_mul_diagonal]
    congr 1; ext i
    by_cases hi : hA.eigenvalues i = 0 <;> simp [hi]
  calc ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
        ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ)
      = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) *
          ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
          diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
          (diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 then (1 : 𝕜) else 0) *
            diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
        simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
    _ = A := by rw [hdiag, ← spectral_eq_conj_diagonal hA]

/-- Right multiplication by the support projection fixes a Hermitian matrix:
`A * hA.supportEigenProj = A`. -/
@[simp, grind =]
theorem IsHermitian.mul_supportEigenProj_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * hA.supportEigenProj = A := by
  have h := congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) (IsHermitian.supportEigenProj_mul_self hA)
  rwa [conjTranspose_mul, hA.isStarProjection_supportEigenProj.isHermitian.eq, hA.eq] at h

/-- Restricting a Hermitian matrix `A` to its strictly positive eigenspace via
`A * hA.posEigenProj` is positive semidefinite. -/
theorem IsHermitian.posSemidef_mul_posEigenProj {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A * hA.posEigenProj).PosSemidef := by
  rw [posEigenProj_def, filter_vecMulVec_eq_conj_diagonal hA]
  have hU := unitary_conjTranspose_mul_self hA
  have hmul :
      A *
        ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if 0 < hA.eigenvalues i then (hA.eigenvalues i : 𝕜) else 0) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    have hdiag :
        diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
          diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0) =
          diagonal (fun i ↦ if 0 < hA.eigenvalues i then (hA.eigenvalues i : 𝕜) else 0) := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : 0 < hA.eigenvalues i <;> simp [hi]
    conv_lhs => lhs; rw [spectral_eq_conj_diagonal hA]
    calc ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
            diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
          ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
            diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ)
        = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
            diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
            ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
            diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
            (diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
              diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : 𝕜) else 0)) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
          simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hdiag]
  rw [hmul]
  refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i ↦ ?_) _
  by_cases hi : 0 < hA.eigenvalues i
  · simp [hi, RCLike.ofReal_nonneg.mpr hi.le]
  · simp [hi]

/-- Negating the restriction of a Hermitian matrix `A` to the complement of its strictly positive
eigenspace gives a positive semidefinite matrix `-(A * (1 - hA.posEigenProj))`. -/
theorem IsHermitian.posSemidef_neg_mul_one_sub_posEigenProj {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    (-(A * (1 - hA.posEigenProj))).PosSemidef := by
  have h1 : (1 : Matrix n n 𝕜) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) * 1 * (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    rw [Matrix.mul_one, unitary_self_mul_conjTranspose hA]
  have hcomp :
      1 - hA.posEigenProj =
        (hA.eigenvectorUnitary : Matrix n n 𝕜) *
          diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1) *
          (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    rw [posEigenProj_def, filter_vecMulVec_eq_conj_diagonal hA]
    conv_lhs => lhs; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : 0 < hA.eigenvalues i <;> simp [hi]
    · simp [hij]
  rw [hcomp]
  have hU := unitary_conjTranspose_mul_self hA
  have hmul :
      -(A *
          ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
            diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ)) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else (-hA.eigenvalues i : 𝕜)) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    have hdiag :
        -(diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
            diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1)) =
          diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else (-hA.eigenvalues i : 𝕜)) := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : 0 < hA.eigenvalues i <;> simp [hi]
      · simp [hij]
    conv_lhs => arg 1; lhs; rw [spectral_eq_conj_diagonal hA]
    calc -(
          ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
              (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
            ((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1) *
              (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ))
        = -((hA.eigenvectorUnitary : Matrix n n 𝕜) *
              diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
              ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜)) *
              diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1) *
              (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
            (-(diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
              diagonal (fun i ↦ if 0 < hA.eigenvalues i then (0 : 𝕜) else 1))) *
            (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
          simp only [hU, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      _ = _ := by rw [hdiag]
  rw [hmul]
  refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i ↦ ?_) _
  by_cases hi : 0 < hA.eigenvalues i
  · simp [hi]
  · have hnn : 0 ≤ -hA.eigenvalues i := neg_nonneg.mpr (not_lt.mp hi)
    simp only [hi, ↓reduceIte, ← RCLike.ofReal_neg]
    exact RCLike.ofReal_nonneg.mpr hnn

/-- If a matrix `E` left-annihilates a Hermitian matrix `A` (`E * A = 0`), then `E` also
left-annihilates its support spectral projection `hA.supportEigenProj`
(`E * hA.supportEigenProj = 0`). -/
theorem IsHermitian.mul_supportEigenProj_eq_zero_of_mul_eq_zero {A E : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hEA : E * A = 0) :
    E * hA.supportEigenProj = 0 := by
  have hcol : ∀ i : n, hA.eigenvalues i ≠ 0 → E *ᵥ (hA.eigenvectorBasis i).ofLp = 0 := by
    intro i hi
    have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
        (hA.eigenvalues i : 𝕜) • (hA.eigenvectorBasis i).ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
    have hmul : E *ᵥ (A *ᵥ (hA.eigenvectorBasis i).ofLp) = 0 := by
      rw [mulVec_mulVec, hEA, zero_mulVec]
    rw [heig, mulVec_smul] at hmul
    have hne : (hA.eigenvalues i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hi
    exact (smul_eq_zero.mp hmul).resolve_left hne
  rw [supportEigenProj_def, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : hA.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [vecMulVec_apply, Pi.star_apply]
  have hrow : ∑ x : n, E a x * (hA.eigenvectorBasis i).ofLp x = 0 :=
    congrFun (hcol i hi') a
  calc ∑ x : n, E a x * ((hA.eigenvectorBasis i).ofLp x * star ((hA.eigenvectorBasis i).ofLp b))
      = (∑ x : n, E a x * (hA.eigenvectorBasis i).ofLp x) *
          star ((hA.eigenvectorBasis i).ofLp b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = 0 := by rw [hrow, zero_mul]

end SpectralProjections

/-! ### 2. Hermitian Rank–Trace Eigenvalue Perturbation Inequality -/

section RankTraceInequality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

omit [DecidableEq n] in
private lemma re_trace_mul_nonneg_of_posSemidef_local {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  let hAH := hA.isHermitian
  let U : Matrix n n 𝕜 := hAH.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hAH.spectral_theorem
  have htr : (A * B).trace =
      (diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * (Uᴴ * B * U)).trace := by
    calc (A * B).trace
        = ((U * diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * Uᴴ) * B).trace := by
            rw [← hspec]
      _ = (U * (diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * (Uᴴ * B))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * (Uᴴ * B)) * U).trace :=
          trace_mul_comm U _
      _ = (diagonal (fun i ↦ (hAH.eigenvalues i : 𝕜)) * (Uᴴ * B * U)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [trace, diag_apply, diagonal_mul, map_sum, RCLike.re_ofReal_mul]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hconj : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  simpa using hconj.re_dotProduct_nonneg (Pi.single i 1)

omit [DecidableEq n] in
private lemma isStarProjection_posSemidef {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have hsq : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [← hsq]
  exact posSemidef_conjTranspose_mul_self P

omit [DecidableEq n] in
private lemma re_trace_mul_isStarProjection_le_local {M P : Matrix n n 𝕜}
    (hM : M.PosSemidef) (hP : IsStarProjection P) :
    RCLike.re (M * P).trace ≤ RCLike.re M.trace := by
  classical
  have hcomp : (1 - P).PosSemidef := isStarProjection_posSemidef hP.one_sub
  have hnonneg : 0 ≤ RCLike.re (M * (1 - P)).trace :=
    re_trace_mul_nonneg_of_posSemidef_local hM hcomp
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, map_sub] at hnonneg
  linarith

/-- **Hermitian Rank–Trace Eigenvalue Perturbation Inequality**: for a positive semidefinite
matrix `P` of rank at most `r`, a Hermitian matrix `Q` of positive inertia at most `b`, and any
scalar `0 ≤ c`,
`c * RCLike.re P.trace - c ^ 2 / 4 * r + 2 * c * RCLike.re Q.trace - c ^ 2 * b ≤ ‖P + Q‖ ^ 2`
in the Frobenius norm (`open scoped Matrix.Norms.Frobenius`). -/
theorem rank_trace_ineq {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {r b : ℕ} (hr : P.rank ≤ r) (hb : hQ.posInertia ≤ b) {c : ℝ} (hc : 0 ≤ c) :
    c * RCLike.re P.trace - c ^ 2 / 4 * (r : ℝ) + 2 * c * RCLike.re Q.trace - c ^ 2 * (b : ℝ) ≤
      ‖P + Q‖ ^ 2 := by
  let E : Matrix n n 𝕜 := hQ.posEigenProj
  have hE : IsStarProjection E := hQ.isStarProjection_posEigenProj
  have hEc : IsStarProjection (1 - E) := hE.one_sub
  have hE_psd : E.PosSemidef := isStarProjection_posSemidef hE
  have hEc_herm : (1 - E).IsHermitian := hEc.isHermitian
  let P' : Matrix n n 𝕜 := (1 - E) * P * (1 - E)
  have hP'_psd : P'.PosSemidef := by
    have hconj := hP.conjTranspose_mul_mul_same (1 - E)
    rwa [hEc_herm.eq] at hconj
  let F : Matrix n n 𝕜 := hP'_psd.isHermitian.supportEigenProj
  have hF : IsStarProjection F := hP'_psd.isHermitian.isStarProjection_supportEigenProj
  have hE_mul_P' : E * P' = 0 := by
    have hE1E : E * (1 - E) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hE.isIdempotentElem.eq, sub_self]
    calc E * P' = (E * (1 - E)) * P * (1 - E) := by simp only [P', Matrix.mul_assoc]
      _ = 0 := by rw [hE1E, Matrix.zero_mul, Matrix.zero_mul]
  have hEF : E * F = 0 := hP'_psd.isHermitian.mul_supportEigenProj_eq_zero_of_mul_eq_zero hE_mul_P'
  have hFE : F * E = 0 := by
    have h := congrArg (fun M : Matrix n n 𝕜 ↦ Mᴴ) hEF
    rw [conjTranspose_mul, hE.isHermitian.eq, hF.isHermitian.eq, conjTranspose_zero] at h
    exact h
  let B : Matrix n n 𝕜 := (c / 2 : ℝ) • F + c • E
  have hF_norm_sq : ‖F‖ ^ 2 = (F.rank : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
      hF.isHermitian.eq, hF.isIdempotentElem.eq, isStarProjection_re_trace_eq_rank hF]
  have hE_norm_sq : ‖E‖ ^ 2 = (E.rank : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
      hE.isHermitian.eq, hE.isIdempotentElem.eq, isStarProjection_re_trace_eq_rank hE]
  have hFE_inner : ⟪F, E⟫_𝕜 = 0 :=
    (frobenius_inner_eq_zero_iff_mul_eq_zero_of_isStarProjection hF hE).mpr hFE
  have hFE_re_inner : RCLike.re ⟪(c / 2 : ℝ) • F, c • E⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hF.isHermitian.eq, hFE, smul_zero, smul_zero, trace_zero,
      map_zero]
  have hB_norm_sq : ‖B‖ ^ 2 = (c ^ 2 / 4) * (F.rank : ℝ) + c ^ 2 * (E.rank : ℝ) := by
    have hc2 : 0 ≤ c / 2 := by positivity
    change ‖(c / 2 : ℝ) • F + c • E‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := 𝕜), hFE_re_inner, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc2, abs_of_nonneg hc, mul_pow, mul_pow,
      hF_norm_sq, hE_norm_sq]
    ring
  have hF_rank_le : (F.rank : ℝ) ≤ r := by
    have h1 : F.rank = P'.rank := hP'_psd.isHermitian.supportEigenProj_rank
    have h2 : P'.rank ≤ P.rank := by
      calc P'.rank = ((1 - E) * P * (1 - E)).rank := rfl
        _ ≤ ((1 - E) * P).rank := rank_mul_le_left _ _
        _ ≤ P.rank := rank_mul_le_right _ _
    exact_mod_cast h1 ▸ h2.trans hr
  have hE_rank_le : (E.rank : ℝ) ≤ b := by
    have h1 : E.rank = hQ.posInertia := hQ.posEigenProj_rank
    exact_mod_cast h1 ▸ hb
  have hB_norm_sq_le : ‖B‖ ^ 2 ≤ c ^ 2 / 4 * (r : ℝ) + c ^ 2 * (b : ℝ) := by
    rw [hB_norm_sq]
    have h1 : c ^ 2 / 4 * (F.rank : ℝ) ≤ c ^ 2 / 4 * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hF_rank_le (by positivity)
    have h2 : c ^ 2 * (E.rank : ℝ) ≤ c ^ 2 * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hE_rank_le (sq_nonneg c)
    linarith
  have hP_mul_F : (P * F).trace = (P * (1 - E)).trace := by
    have h1E_F : (1 - E) * F = F := by
      rw [Matrix.sub_mul, Matrix.one_mul, hEF, sub_zero]
    have hF_1E : F * (1 - E) = F := by
      rw [Matrix.mul_sub, Matrix.mul_one, hFE, sub_zero]
    have hPF : (P * F).trace = (P' * F).trace := by
      calc (P * F).trace = (P * ((1 - E) * F * (1 - E))).trace := by rw [h1E_F, hF_1E]
        _ = (P * ((1 - E) * (F * (1 - E)))).trace := by simp only [Matrix.mul_assoc]
        _ = (((1 - E) * (F * (1 - E))) * P).trace := trace_mul_comm _ _
        _ = (((1 - E) * F) * ((1 - E) * P)).trace := by simp only [Matrix.mul_assoc]
        _ = (F * ((1 - E) * P)).trace := by rw [h1E_F]
        _ = (((1 - E) * P) * F).trace := trace_mul_comm _ _
        _ = (((1 - E) * P) * ((1 - E) * F)).trace := by rw [h1E_F]
        _ = (P' * F).trace := by simp only [P', Matrix.mul_assoc]
    have hP'_mul_F : P' * F = P' := hP'_psd.isHermitian.mul_supportEigenProj_self
    have hP'_tr : P'.trace = (P * (1 - E)).trace := by
      calc P'.trace = (((1 - E) * P) * (1 - E)).trace := rfl
        _ = ((1 - E) * ((1 - E) * P)).trace := trace_mul_comm _ _
        _ = (((1 - E) * (1 - E)) * P).trace := by simp only [Matrix.mul_assoc]
        _ = ((1 - E) * P).trace := by rw [hEc.isIdempotentElem.eq]
        _ = (P * (1 - E)).trace := trace_mul_comm _ _
    rw [hPF, hP'_mul_F, hP'_tr]
  have hPE_nonneg : 0 ≤ RCLike.re (P * E).trace := re_trace_mul_nonneg_of_posSemidef_local hP hE_psd
  have hP_re_bound : c * RCLike.re P.trace ≤
      c * RCLike.re (P * F).trace + 2 * c * RCLike.re (P * E).trace := by
    have hsplit : RCLike.re P.trace = RCLike.re (P * (1 - E)).trace + RCLike.re (P * E).trace := by
      rw [← map_add, ← trace_add, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
    rw [hP_mul_F]
    nlinarith
  let Qpos : Matrix n n 𝕜 := Q * E
  let Qneg : Matrix n n 𝕜 := -(Q * (1 - E))
  have hQpos_psd : Qpos.PosSemidef := hQ.posSemidef_mul_posEigenProj
  have hQneg_psd : Qneg.PosSemidef := hQ.posSemidef_neg_mul_one_sub_posEigenProj
  have hQ_split : Q = Qpos - Qneg := by
    simp only [Qpos, Qneg, sub_neg_eq_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hQE : Q * E = Qpos := rfl
  have hQ_mul_F : Q * F = -(Qneg * F) := by
    have h1E_F : (1 - E) * F = F := by
      rw [Matrix.sub_mul, Matrix.one_mul, hEF, sub_zero]
    calc Q * F = Q * ((1 - E) * F) := by rw [h1E_F]
      _ = (Q * (1 - E)) * F := by rw [Matrix.mul_assoc]
      _ = -(Qneg * F) := by simp [Qneg]
  have hQneg_F_le : RCLike.re (Qneg * F).trace ≤ RCLike.re Qneg.trace :=
    re_trace_mul_isStarProjection_le_local hQneg_psd hF
  have hQpos_nonneg : 0 ≤ RCLike.re Qpos.trace := by
    simpa only [Matrix.mul_one] using
      re_trace_mul_nonneg_of_posSemidef_local hQpos_psd PosSemidef.one
  have hQneg_nonneg : 0 ≤ RCLike.re Qneg.trace := by
    simpa only [Matrix.mul_one] using
      re_trace_mul_nonneg_of_posSemidef_local hQneg_psd PosSemidef.one
  have hQ_re_bound : 2 * c * RCLike.re Q.trace ≤
      c * RCLike.re (Q * F).trace + 2 * c * RCLike.re (Q * E).trace := by
    have hQ_tr : RCLike.re Q.trace = RCLike.re Qpos.trace - RCLike.re Qneg.trace := by
      rw [hQ_split, trace_sub, map_sub]
    have hQF_tr : RCLike.re (Q * F).trace = -RCLike.re (Qneg * F).trace := by
      rw [hQ_mul_F, trace_neg, map_neg]
    rw [hQ_tr, hQE, hQF_tr]
    nlinarith
  have hsq : 0 ≤ ‖(P + Q) - B‖ ^ 2 := sq_nonneg _
  have hPQ_herm : (P + Q).IsHermitian := hP.isHermitian.add hQ
  have hinner :
      RCLike.re ⟪P + Q, B⟫_𝕜 =
        (c / 2) * (RCLike.re (P * F).trace + RCLike.re (Q * F).trace) +
          c * (RCLike.re (P * E).trace + RCLike.re (Q * E).trace) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, hPQ_herm.eq]
    simp only [B, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, trace_add, trace_smul,
      map_add, RCLike.smul_re]
  rw [norm_sub_sq (𝕜 := 𝕜), hinner] at hsq
  linarith

/-- Strict-positivity corollary (`0 < c`) of `Matrix.rank_trace_ineq`. -/
theorem rank_trace_ineq_of_pos {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {r b : ℕ} (hr : P.rank ≤ r) (hb : hQ.posInertia ≤ b) {c : ℝ} (hc : 0 < c) :
    c * RCLike.re P.trace - c ^ 2 / 4 * (r : ℝ) + 2 * c * RCLike.re Q.trace - c ^ 2 * (b : ℝ) ≤
      ‖P + Q‖ ^ 2 :=
  rank_trace_ineq hP hQ hr hb hc.le

/-- Exact-rank and exact-positive-inertia form of `Matrix.rank_trace_ineq`. -/
theorem rank_trace_ineq_exact {P Q : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    c * RCLike.re P.trace - c ^ 2 / 4 * (P.rank : ℝ) + 2 * c * RCLike.re Q.trace -
        c ^ 2 * (hQ.posInertia : ℝ) ≤
      ‖P + Q‖ ^ 2 :=
  rank_trace_ineq hP hQ le_rfl le_rfl hc

/-- Real-matrix specialization of `Matrix.rank_trace_ineq` over `Matrix n n ℝ`. -/
theorem rank_trace_ineq_real {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    {r b : ℕ} (hr : P.rank ≤ r) (hb : hQ.posInertia ≤ b) {c : ℝ} (hc : 0 ≤ c) :
    c * P.trace - c ^ 2 / 4 * (r : ℝ) + 2 * c * Q.trace - c ^ 2 * (b : ℝ) ≤
      ‖P + Q‖ ^ 2 := by
  simpa using rank_trace_ineq hP hQ hr hb hc

end RankTraceInequality

/-! ### 3. Nontrivial `Fin 2` Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Explicit `Fin 2` attainment witness for `Matrix.rank_trace_ineq`:
`P = diag(1/2, 0)`, `Q = diag(0, 1)`, `r = 1`, `b = 1`, and `c = 1` achieve exact equality
`5 / 4 = ‖P + Q‖_F²`. -/
theorem exists_rank_trace_ineq_attainment_fin_two :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.IsHermitian),
      P.PosSemidef ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P.rank = 1 ∧ hQ.posInertia = 1 ∧
        (1 : ℝ) * P.trace - (1 : ℝ) ^ 2 / 4 * (1 : ℝ) +
          2 * (1 : ℝ) * Q.trace - (1 : ℝ) ^ 2 * (1 : ℝ) = ‖P + Q‖ ^ 2 ∧
        ‖P + Q‖ ^ 2 = 5 / 4 := by
  let dP : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  let dQ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal dP
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal dQ
  have hP : P.PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dP]
  have hQ : Q.IsHermitian := isHermitian_diagonal_of_self_adjoint dQ (by ext i; simp)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [P, dP] at h00
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h11 := congrFun (congrFun h0 1) 1
    norm_num [Q, dQ] at h11
  have hrk : P.rank = 1 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    norm_num [dP]
  have hpos : hQ.posInertia = 1 :=
    (IsHermitian.posInertia_diagonal (𝕜 := ℝ) (d := dQ)).trans
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [dQ])
  have hP_tr : P.trace = 1 / 2 := by
    rw [trace_diagonal, Fin.sum_univ_two]; norm_num [dP]
  have hQ_tr : Q.trace = 1 := by
    rw [trace_diagonal, Fin.sum_univ_two]; norm_num [dQ]
  have hnorm_sq : ‖P + Q‖ ^ 2 = 5 / 4 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, P, Q, dP, dQ]
    norm_num
  have heq : (1 : ℝ) * P.trace - (1 : ℝ) ^ 2 / 4 * (1 : ℝ) +
      2 * (1 : ℝ) * Q.trace - (1 : ℝ) ^ 2 * (1 : ℝ) = ‖P + Q‖ ^ 2 := by
    rw [hP_tr, hQ_tr, hnorm_sq]; norm_num
  exact ⟨P, Q, hQ, hP, hP_ne, hQ_ne, hrk, hpos, heq, hnorm_sq⟩

/-- Explicit `Fin 2` strict-separation witness for `Matrix.rank_trace_ineq`:
`P = diag(1, 0)`, `Q = diag(0, 2)`, `r = 1`, `b = 1`, and `c = 1` give a strict gap
`15 / 4 < 5 = ‖P + Q‖_F²` and `hQ.posEigenProj ≠ 0` with `hQ.posEigenProj.rank = 1`. -/
theorem exists_rank_trace_ineq_strict_separation_fin_two :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.IsHermitian),
      P.PosSemidef ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P.rank = 1 ∧ hQ.posInertia = 1 ∧
        hQ.posEigenProj ≠ 0 ∧ hQ.posEigenProj.rank = 1 ∧
        (1 : ℝ) * P.trace - (1 : ℝ) ^ 2 / 4 * (1 : ℝ) +
          2 * (1 : ℝ) * Q.trace - (1 : ℝ) ^ 2 * (1 : ℝ) < ‖P + Q‖ ^ 2 ∧
        ‖P + Q‖ ^ 2 = 5 := by
  let dP : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let dQ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal dP
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal dQ
  have hP : P.PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [dP]
  have hQ : Q.IsHermitian := isHermitian_diagonal_of_self_adjoint dQ (by ext i; simp)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [P, dP] at h00
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have h11 := congrFun (congrFun h0 1) 1
    norm_num [Q, dQ] at h11
  have hrk : P.rank = 1 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    norm_num [dP]
  have hpos : hQ.posInertia = 1 :=
    (IsHermitian.posInertia_diagonal (𝕜 := ℝ) (d := dQ)).trans
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [dQ])
  have hproj_rk : hQ.posEigenProj.rank = 1 := by
    rw [hQ.posEigenProj_rank, hpos]
  have hproj_ne : hQ.posEigenProj ≠ 0 := fun h0 ↦ by
    have hr := congrArg Matrix.rank h0
    rw [hproj_rk, Matrix.rank_zero] at hr
    exact one_ne_zero hr
  have hP_tr : P.trace = 1 := by
    rw [trace_diagonal, Fin.sum_univ_two]; norm_num [dP]
  have hQ_tr : Q.trace = 2 := by
    rw [trace_diagonal, Fin.sum_univ_two]; norm_num [dQ]
  have hnorm_sq : ‖P + Q‖ ^ 2 = 5 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, P, Q, dP, dQ]
    norm_num
  have hlt : (1 : ℝ) * P.trace - (1 : ℝ) ^ 2 / 4 * (1 : ℝ) +
      2 * (1 : ℝ) * Q.trace - (1 : ℝ) ^ 2 * (1 : ℝ) < ‖P + Q‖ ^ 2 := by
    rw [hP_tr, hQ_tr, hnorm_sq]; norm_num
  exact ⟨P, Q, hQ, hP, hP_ne, hQ_ne, hrk, hpos, hproj_ne, hproj_rk, hlt, hnorm_sq⟩

end Witnesses

end Matrix
