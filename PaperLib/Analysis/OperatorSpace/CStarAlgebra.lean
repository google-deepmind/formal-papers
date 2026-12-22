module

public import PaperLib.Analysis.OperatorSpace.Basic
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Canonical Operator Space Structure on C⋆-Algebras and Faithful Representations

Every (possibly non-unital) complex C⋆-algebra $A$ carries a canonical complex operator space
structure whose $(m, n)$ matrix norm is the Hilbert C⋆-module operator norm on
`CStarMatrix (Fin m) (Fin n) A`. Any faithful $\star$-representation $\pi : A \hookrightarrow B(H)$
on a complex Hilbert space $H$ is completely isometric at all rectangular matrix levels, and the
resulting operator space structure agrees identically with the canonical operator space structures
on $\mathbb{C}$, on $B(H)$, and on $\ell^\infty$ products of C⋆-algebras.

## Main declarations

- `CStarMatrix.norm_ofMatrix_fin_one`, `CStarMatrix.norm_ofMatrix_opSMulLeft_le`,
  `CStarMatrix.norm_ofMatrix_opBimodule_le`, `CStarMatrix.norm_ofMatrix_finBlockDiag`: level
  $(1, 1)$ isometry, Ruan's scalar-matrix bimodule bound $(R_1)$, and Ruan's $L^\infty$
  block-diagonal identity $(R_2)$ on `CStarMatrix`.
- `CStarAlgebra.partialOrder_eq_spectralOrder`, `CStarAlgebra.instOperatorSpace`,
  `CStarAlgebra.matrixNorm_apply`: canonical priority-900 complex `OperatorSpace` instance on any
  `[NonUnitalCStarAlgebra A]` and independence of its matrix norms from the
  `[PartialOrder A] [StarOrderedRing A]` instance.
- `CStarAlgebra.matrixNorm_map_representation`,
  `CStarAlgebra.matrixNorm_map_representation_of_isometry`: complete isometry of any faithful (or
  isometric) $\star$-representation $\pi : A \to B(H)$ on a complex Hilbert space $H$ across all
  rectangular matrix levels $(m, n)$.
- `CStarAlgebra.instOperatorSpace_eq_continuousLinearMap`,
  `CStarAlgebra.instOperatorSpace_eq_self`, `CStarAlgebra.instOperatorSpace_prod_eq`,
  `CStarAlgebra.instOperatorSpace_pi_eq`: exact instance equalities identifying
  `CStarAlgebra.instOperatorSpace` with the priority-1000 canonical operator space instances on
  `H →L[ℂ] H`, `ℂ`, `A × B`, and finite Pi types `∀ i, A i`.
- `CStarAlgebra.matrixNorm_fin_two_cstarMatrix_witness`: concrete $2 \times 2$ block separation
  witness on the noncommutative C⋆-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`.

## References

* Narutaka Ozawa, *Embeddings of matrix algebras into uniform Roe algebras and quasi-local
  algebras*, arXiv:2310.03677 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix WithCStarModule

/-! ### Ruan's axioms on `CStarMatrix` over a non-unital C⋆-algebra -/

namespace CStarMatrix

section RuanBimodule
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Level $(1, 1)$ isometric compatibility: the `1 × 1` C⋆-matrix with entry $v \in A$ has norm
$\|v\|_A$. -/
theorem norm_ofMatrix_fin_one (v : A) :
    ‖(ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ v) : CStarMatrix (Fin 1) (Fin 1) A)‖ = ‖v‖ := by
  have heq : (ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ v) : CStarMatrix (Fin 1) (Fin 1) A) =
      toOneByOne (Fin 1) ℂ A v := by
    ext i j
    rfl
  rw [heq]
  exact NonUnitalStarAlgHom.norm_map
    (toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom (toOneByOne (Fin 1) ℂ A).injective v

private lemma l2OpNorm_sq_sub_conjTranspose_mul_nonneg {p m : ℕ} (α : Matrix (Fin p) (Fin m) ℂ) :
    0 ≤ (Matrix.l2OpNorm α ^ 2 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) ℂ) -
      ofMatrix (αᴴ * α) := by
  rw [nonneg_iff_forall_sum_nonneg]
  intro z
  let ζ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 z
  set Tα : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin p) := Matrix.toEuclideanRectCLM α
  have hbound : ‖Tα ζ‖ ^ 2 ≤ Matrix.l2OpNorm α ^ 2 * ‖ζ‖ ^ 2 := by
    have hle : ‖Tα ζ‖ ≤ Matrix.l2OpNorm α * ‖ζ‖ := Tα.le_opNorm ζ
    have hrhs : 0 ≤ Matrix.l2OpNorm α * ‖ζ‖ :=
      mul_nonneg (Matrix.l2OpNorm_nonneg α) (norm_nonneg ζ)
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) hrhs).mpr hle
  have hζ_norm : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin m, star (z i) * z i := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [Complex.ofReal_pow] using (Complex.conj_mul' (z i)).symm
  have hT_norm : ((‖Tα ζ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin m, ∑ j : Fin m, star (z i) * (αᴴ * α) i j * z j := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have h1 : ∀ r : Fin p, (((‖(Tα ζ).ofLp r‖ ^ 2 : ℝ) : ℂ)) =
        star (∑ i : Fin m, α r i * z i) * (∑ j : Fin m, α r j * z j) := fun r ↦ by
      have hr : (Tα ζ).ofLp r = ∑ i : Fin m, α r i * z i := by
        simp [Tα, ζ, Matrix.mulVec, dotProduct]
      rw [hr, Complex.ofReal_pow]
      exact (Complex.conj_mul' _).symm
    simp_rw [h1, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hentry (i j : Fin m) :
      ((Matrix.l2OpNorm α ^ 2 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) ℂ) -
        ofMatrix (αᴴ * α)) i j =
      (if i = j then ((Matrix.l2OpNorm α ^ 2 : ℝ) : ℂ) else 0) - (αᴴ * α) i j := by
    simp [one_apply, Complex.real_smul]
  have hform :
      (∑ i : Fin m, ∑ j : Fin m,
        star (z i) * (((Matrix.l2OpNorm α ^ 2 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) ℂ) -
          ofMatrix (αᴴ * α)) i j) * z j) =
        (((Matrix.l2OpNorm α ^ 2 * ‖ζ‖ ^ 2 - ‖Tα ζ‖ ^ 2 : ℝ)) : ℂ) := by
    simp_rw [hentry, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [Complex.ofReal_sub, ← hT_norm]
    congr 1
    rw [Complex.ofReal_mul, hζ_norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hform, Complex.zero_le_real]
  linarith

/-- Left scalar-matrix action bound $\|\alpha \cdot x\|_{M_{p,n}(A)} \le
\|\alpha\|_{M_{p,m}(\mathbb{C})} \|x\|_{M_{m,n}(A)}$ on `CStarMatrix`. -/
theorem norm_ofMatrix_opSMulLeft_le {p m n : ℕ} (α : Matrix (Fin p) (Fin m) ℂ)
    (x : Matrix (Fin m) (Fin n) A) :
    ‖(ofMatrix (Matrix.opSMulLeft α x) : CStarMatrix (Fin p) (Fin n) A)‖ ≤
      Matrix.l2OpNorm α * ‖(ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ := by
  set M : CStarMatrix (Fin m) (Fin n) A := ofMatrix x
  set L : CStarMatrix (Fin p) (Fin n) A := ofMatrix (Matrix.opSMulLeft α x)
  rw [← norm_rightModCLM L, ← norm_rightModCLM M]
  refine L.rightModCLM.opNorm_le_bound
    (mul_nonneg (Matrix.l2OpNorm_nonneg α) (ContinuousLinearMap.opNorm_nonneg M.rightModCLM))
    fun ξ ↦ ?_
  set η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin m → A) := M.rightModCLM ξ
  have hLξ (r : Fin p) : L.rightModCLM ξ r = ∑ i : Fin m, α r i • η i := by
    simp only [L, M, η, rightModCLM_apply, ofMatrix_apply, Matrix.opSMulLeft_apply,
      Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
    exact Finset.sum_comm
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (l2OpNorm_sq_sub_conjTranspose_mul_nonneg α)
  have hdiff :
      0 ≤ (Matrix.l2OpNorm α ^ 2 : ℝ) • (∑ i : Fin m, star (η i) * η i) -
        ∑ r : Fin p, star (L.rightModCLM ξ r) * (L.rightModCLM ξ r) := by
    have hexp :
        (Matrix.l2OpNorm α ^ 2 : ℝ) • (∑ i : Fin m, star (η i) * η i) -
          ∑ r : Fin p, star (L.rightModCLM ξ r) * (L.rightModCLM ξ r) =
        ∑ k : Fin m, star (∑ j : Fin m, R k j • η j) * (∑ j : Fin m, R k j • η j) := by
      simp_rw [hLξ]
      have hLHS1 :
          (Matrix.l2OpNorm α ^ 2 : ℝ) • (∑ i : Fin m, star (η i) * η i) =
            ∑ i : Fin m, ∑ j : Fin m,
              (((Matrix.l2OpNorm α ^ 2 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) ℂ)) i j) •
                (star (η i) * η j) := by
        rw [← Complex.coe_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hquad {q : ℕ} (B : Fin q → Fin m → ℂ) :
          (∑ k : Fin q, star (∑ i : Fin m, B k i • η i) * (∑ j : Fin m, B k j • η j)) =
            ∑ i : Fin m, ∑ j : Fin m,
              (∑ k : Fin q, star (B k i) * B k j) • (star (η i) * η j) := by
        simp_rw [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_smul]
      rw [hLHS1, hquad α, hquad (fun k j ↦ R k j), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul]
      congr 1
      have hij := congrArg (fun X : CStarMatrix (Fin m) (Fin m) ℂ ↦ X i j) hR
      simpa [sub_apply, mul_apply, star_apply, Matrix.mul_apply] using hij
    rw [hexp]
    exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg _
  have hle := sub_nonneg.mp hdiff
  have hnorm_sq : ‖L.rightModCLM ξ‖ ^ 2 ≤ Matrix.l2OpNorm α ^ 2 * ‖η‖ ^ 2 := by
    rw [CStarModule.norm_sq_eq Aᵐᵒᵖ (x := L.rightModCLM ξ), ← MulOpposite.norm_unop,
      WithCStarModule.unop_pi_inner_mulOpposite,
      CStarModule.norm_sq_eq Aᵐᵒᵖ (x := η), ← MulOpposite.norm_unop,
      WithCStarModule.unop_pi_inner_mulOpposite]
    calc ‖∑ r : Fin p, star (L.rightModCLM ξ r) * L.rightModCLM ξ r‖
        ≤ ‖(Matrix.l2OpNorm α ^ 2 : ℝ) • ∑ i : Fin m, star (η i) * η i‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
            (Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg _)
      _ = Matrix.l2OpNorm α ^ 2 * ‖∑ i : Fin m, star (η i) * η i‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖L.rightModCLM ξ‖ ≤ Matrix.l2OpNorm α * ‖η‖ := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.l2OpNorm_nonneg α) (norm_nonneg η))).mp ?_
    rwa [mul_pow]
  calc ‖L.rightModCLM ξ‖ ≤ Matrix.l2OpNorm α * ‖M.rightModCLM ξ‖ := h1
    _ ≤ Matrix.l2OpNorm α * (‖M.rightModCLM‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (M.rightModCLM.le_opNorm ξ) (Matrix.l2OpNorm_nonneg α)
    _ = Matrix.l2OpNorm α * ‖M.rightModCLM‖ * ‖ξ‖ := by ring

/-- Ruan's scalar-matrix bimodule inequality $(R_1)$ on `CStarMatrix`:
$\|\alpha \cdot x \cdot \beta\|_{M_{p,q}(A)} \le \|\alpha\|_{M_{p,m}(\mathbb{C})}
\|x\|_{M_{m,n}(A)} \|\beta\|_{M_{n,q}(\mathbb{C})}$. -/
theorem norm_ofMatrix_opBimodule_le {p m n q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ)
    (x : Matrix (Fin m) (Fin n) A) (β : Matrix (Fin n) (Fin q) ℂ) :
    ‖(ofMatrix (Matrix.opBimodule α x β) : CStarMatrix (Fin p) (Fin q) A)‖ ≤
      Matrix.l2OpNorm α * ‖(ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ *
        Matrix.l2OpNorm β := by
  set y := Matrix.opSMulLeft α x
  have hconj :
      (ofMatrix (Matrix.opSMulRight y β) : CStarMatrix (Fin p) (Fin q) A).conjTranspose =
        ofMatrix (Matrix.opSMulLeft βᴴ
          (ofMatrix.symm (ofMatrix y : CStarMatrix (Fin p) (Fin n) A).conjTranspose)) := by
    ext j r
    simp [Matrix.opSMulRight_apply, Matrix.opSMulLeft_apply, star_sum]
  calc ‖(ofMatrix (Matrix.opBimodule α x β) : CStarMatrix (Fin p) (Fin q) A)‖
      = ‖(ofMatrix (Matrix.opSMulRight y β) : CStarMatrix (Fin p) (Fin q) A).conjTranspose‖ := by
          rw [norm_conjTranspose, Matrix.opBimodule_def]
    _ ≤ Matrix.l2OpNorm βᴴ *
          ‖(ofMatrix y : CStarMatrix (Fin p) (Fin n) A).conjTranspose‖ := by
          rw [hconj]
          exact norm_ofMatrix_opSMulLeft_le βᴴ _
    _ = Matrix.l2OpNorm β * ‖(ofMatrix y : CStarMatrix (Fin p) (Fin n) A)‖ := by
          rw [Matrix.l2OpNorm_conjTranspose, norm_conjTranspose]
    _ ≤ Matrix.l2OpNorm β *
          (Matrix.l2OpNorm α * ‖(ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖) :=
          mul_le_mul_of_nonneg_left (norm_ofMatrix_opSMulLeft_le α x) (Matrix.l2OpNorm_nonneg β)
    _ = Matrix.l2OpNorm α * ‖(ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ *
          Matrix.l2OpNorm β := by ring

end RuanBimodule

section BlockDiagHom
variable {B : Type*} [NonUnitalCStarAlgebra B]

private def finBlockDiagStarAlgHom {m₁ m₂ : ℕ} :
    CStarMatrix (Fin m₁) (Fin m₁) B × CStarMatrix (Fin m₂) (Fin m₂) B →⋆ₙₐ[ℂ]
      CStarMatrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) B where
  toFun P := ofMatrix (Matrix.finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2))
  map_smul' c P := congrArg ofMatrix
    (Matrix.finBlockDiag_smul c (ofMatrix.symm P.1) (ofMatrix.symm P.2))
  map_zero' := congrArg ofMatrix Matrix.finBlockDiag_zero_zero
  map_add' P Q := congrArg ofMatrix
    (Matrix.finBlockDiag_add (ofMatrix.symm P.1) (ofMatrix.symm Q.1)
      (ofMatrix.symm P.2) (ofMatrix.symm Q.2))
  map_mul' P Q := congrArg ofMatrix
    (Matrix.finBlockDiag_mul (ofMatrix.symm P.1) (ofMatrix.symm P.2)
      (ofMatrix.symm Q.1) (ofMatrix.symm Q.2)).symm
  map_star' P := congrArg ofMatrix
    (Matrix.conjTranspose_finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2)).symm

private lemma finBlockDiagStarAlgHom_apply {m₁ m₂ : ℕ}
    (P : CStarMatrix (Fin m₁) (Fin m₁) B × CStarMatrix (Fin m₂) (Fin m₂) B)
    (i j : Fin (m₁ + m₂)) :
    finBlockDiagStarAlgHom P i j =
      Matrix.finBlockDiag (ofMatrix.symm P.1) (ofMatrix.symm P.2) i j := rfl

private lemma finBlockDiagStarAlgHom_injective {m₁ m₂ : ℕ} :
    Function.Injective (finBlockDiagStarAlgHom (B := B) (m₁ := m₁) (m₂ := m₂)) := by
  intro P Q h
  ext i j
  · have h1 := CStarMatrix.ext_iff.mpr h (Fin.castAdd m₂ i) (Fin.castAdd m₂ j)
    rw [finBlockDiagStarAlgHom_apply, finBlockDiagStarAlgHom_apply] at h1
    simpa using h1
  · have h2 := CStarMatrix.ext_iff.mpr h (Fin.natAdd m₁ i) (Fin.natAdd m₁ j)
    rw [finBlockDiagStarAlgHom_apply, finBlockDiagStarAlgHom_apply] at h2
    simpa using h2

end BlockDiagHom

section RuanBlockDiag
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Ruan's $L^\infty$ block-diagonal identity $(R_2)$ on `CStarMatrix`:
$\|x \oplus y\|_{M_{m_1+m_2, n_1+n_2}(A)} =
\max(\|x\|_{M_{m_1,n_1}(A)}, \|y\|_{M_{m_2,n_2}(A)})$. -/
theorem norm_ofMatrix_finBlockDiag {m₁ m₂ n₁ n₂ : ℕ}
    (x : Matrix (Fin m₁) (Fin n₁) A) (y : Matrix (Fin m₂) (Fin n₂) A) :
    ‖(ofMatrix (Matrix.finBlockDiag x y) : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A)‖ =
      max ‖(ofMatrix x : CStarMatrix (Fin m₁) (Fin n₁) A)‖
        ‖(ofMatrix y : CStarMatrix (Fin m₂) (Fin n₂) A)‖ := by
  set X : CStarMatrix (Fin m₁) (Fin n₁) A := ofMatrix x
  set Y : CStarMatrix (Fin m₂) (Fin n₂) A := ofMatrix y
  set Z : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A := ofMatrix (Matrix.finBlockDiag x y)
  have hZZ : Z * Z.conjTranspose =
      finBlockDiagStarAlgHom (X * X.conjTranspose, Y * Y.conjTranspose) := by
    have hconj : ofMatrix.symm Z.conjTranspose = Matrix.finBlockDiag xᴴ yᴴ :=
      Matrix.conjTranspose_finBlockDiag x y
    exact congrArg ofMatrix (by
      change Matrix.finBlockDiag x y * ofMatrix.symm Z.conjTranspose = _
      rw [hconj, Matrix.finBlockDiag_mul]
      rfl)
  have hsq : ‖Z‖ ^ 2 = (max ‖X‖ ‖Y‖) ^ 2 := by
    calc ‖Z‖ ^ 2 = ‖Z * Z.conjTranspose‖ := (norm_mul_conjTranspose Z).symm
      _ = ‖(X * X.conjTranspose, Y * Y.conjTranspose)‖ := by
          rw [hZZ]
          exact NonUnitalStarAlgHom.norm_map finBlockDiagStarAlgHom
            finBlockDiagStarAlgHom_injective _
      _ = max ‖X * X.conjTranspose‖ ‖Y * Y.conjTranspose‖ := Prod.norm_def _
      _ = max (‖X‖ ^ 2) (‖Y‖ ^ 2) := by rw [norm_mul_conjTranspose, norm_mul_conjTranspose]
      _ = (max ‖X‖ ‖Y‖) ^ 2 := by
          rcases le_total ‖X‖ ‖Y‖ with hle | hle
          · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (norm_nonneg X) hle 2)]
          · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (norm_nonneg Y) hle 2)]
  exact (sq_eq_sq₀ (norm_nonneg Z) (by positivity)).mp hsq

end RuanBlockDiag

end CStarMatrix

/-! ### Canonical `OperatorSpace ℂ A` instance and faithful $\star$-representations -/

namespace CStarAlgebra

private lemma le_iff_exists_star_mul_self {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a b : A) :
    a ≤ b ↔ ∃ c : A, b - a = star c * c :=
  sub_nonneg.symm.trans CStarAlgebra.nonneg_iff_eq_star_mul_self

/-- Any `[PartialOrder A]` making a non-unital C⋆-algebra $A$ a `[StarOrderedRing A]` coincides
with `CStarAlgebra.spectralOrder A`. -/
theorem partialOrder_eq_spectralOrder {A : Type*} [NonUnitalCStarAlgebra A]
    [po : PartialOrder A] [sor : StarOrderedRing A] :
    po = CStarAlgebra.spectralOrder A := by
  let spo : PartialOrder A := CStarAlgebra.spectralOrder A
  have ssor : @StarOrderedRing A _ spo _ := CStarAlgebra.spectralOrderedRing A
  exact PartialOrder.ext fun a b ↦
    (@le_iff_exists_star_mul_self A _ po sor a b).trans
      (@le_iff_exists_star_mul_self A _ spo ssor a b).symm

/-- Canonical complex operator space structure on any (possibly non-unital) C⋆-algebra $A$, with
$(m, n)$ matrix norm given by `CStarMatrix (Fin m) (Fin n) A`. Registered at priority `900` so that
the priority-`1000` canonical instances on `ℂ`, `H₁ →L[ℂ] H₂`, `A × B`, and finite Pi types
`∀ i, A i` remain definitionally primary without typeclass synthesis diamonds. -/
noncomputable instance (priority := 900) instOperatorSpace {A : Type*}
    [NonUnitalCStarAlgebra A] : OperatorSpace ℂ A :=
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  { matrixNorm m n x := ‖(CStarMatrix.ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖
    matrixNorm_one_one := CStarMatrix.norm_ofMatrix_fin_one
    matrixNorm_add_le x y := norm_add_le (CStarMatrix.ofMatrix x) (CStarMatrix.ofMatrix y)
    matrixNorm_smul c x := norm_smul c (CStarMatrix.ofMatrix x)
    ruan_bimodule_le := CStarMatrix.norm_ofMatrix_opBimodule_le
    ruan_blockDiag := CStarMatrix.norm_ofMatrix_finBlockDiag }

/-- For any `[PartialOrder A] [StarOrderedRing A]` on a non-unital C⋆-algebra $A$, the matrix norm
of `CStarAlgebra.instOperatorSpace` equals the norm on `CStarMatrix (Fin m) (Fin n) A`. -/
@[simp]
theorem matrixNorm_apply {A : Type*} [NonUnitalCStarAlgebra A]
    [po : PartialOrder A] [sor : StarOrderedRing A] (m n : ℕ) (x : Matrix (Fin m) (Fin n) A) :
    @OperatorSpace.matrixNorm ℂ A _ _ _ CStarAlgebra.instOperatorSpace m n x =
      ‖(CStarMatrix.ofMatrix x : CStarMatrix (Fin m) (Fin n) A)‖ := by
  have hpo : po = CStarAlgebra.spectralOrder A := partialOrder_eq_spectralOrder
  subst hpo
  rfl

section BlockCLMHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma blockCLM_mul {l m n : ℕ}
    (T : Matrix (Fin l) (Fin m) (H →L[ℂ] H)) (S : Matrix (Fin m) (Fin n) (H →L[ℂ] H)) :
    (ContinuousLinearMap.blockCLM T).comp (ContinuousLinearMap.blockCLM S) =
      ContinuousLinearMap.blockCLM (T * S) := by
  ext ξ i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.blockCLM_apply,
    Matrix.mul_apply, map_sum, sum_apply, mul_apply_eq_comp]
  exact Finset.sum_comm

section Complete
variable [CompleteSpace H]

private lemma adjoint_blockCLM {m n : ℕ} (T : Matrix (Fin m) (Fin n) (H →L[ℂ] H)) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.blockCLM T) =
      ContinuousLinearMap.blockCLM Tᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, Matrix.conjTranspose_apply,
    inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact ContinuousLinearMap.adjoint_inner_left (T i j) (ξ.ofLp j) (η.ofLp i)

private lemma norm_blockCLM_sq {m n : ℕ} (T : Matrix (Fin m) (Fin n) (H →L[ℂ] H)) :
    ‖ContinuousLinearMap.blockCLM T‖ ^ 2 = ‖ContinuousLinearMap.blockCLM (Tᴴ * T)‖ := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.blockCLM T),
    adjoint_blockCLM, blockCLM_mul]

end Complete

end BlockCLMHelpers

section Representation
variable {F A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FunLike F A (H →L[ℂ] H)] [NonUnitalAlgHomClass F ℂ A (H →L[ℂ] H)]
  [StarHomClass F A (H →L[ℂ] H)]

private def blockRepStarAlgHom (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun X := ContinuousLinearMap.blockCLM ((CStarMatrix.ofMatrix.symm X).map π)
  map_smul' c X := by
    have h : ((CStarMatrix.ofMatrix.symm (c • X)).map π) =
        c • ((CStarMatrix.ofMatrix.symm X).map π) := by
      ext i j; simp
    rw [h, ContinuousLinearMap.blockCLM_smul]
    rfl
  map_zero' := by
    ext ξ i
    simp
  map_add' X Y := by
    have h : ((CStarMatrix.ofMatrix.symm (X + Y)).map π) =
        ((CStarMatrix.ofMatrix.symm X).map π) + ((CStarMatrix.ofMatrix.symm Y).map π) := by
      ext i j; simp
    rw [h, ContinuousLinearMap.blockCLM_add]
  map_mul' X Y := by
    have h : ((CStarMatrix.ofMatrix.symm (X * Y)).map π) =
        ((CStarMatrix.ofMatrix.symm X).map π) * ((CStarMatrix.ofMatrix.symm Y).map π) := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [h, ← blockCLM_mul]
    rfl
  map_star' X := by
    have h : ((CStarMatrix.ofMatrix.symm (star X)).map π) =
        ((CStarMatrix.ofMatrix.symm X).map π)ᴴ := by
      ext i j; simp [map_star]
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_blockCLM, h]

private lemma blockRepStarAlgHom_injective {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Function.Injective π) (n : ℕ) :
    Function.Injective (blockRepStarAlgHom π n) := by
  intro X Y h
  ext i j
  apply hπ
  ext v
  have hv := congrArg (fun f ↦ f (PiLp.single 2 j v) i) h
  simpa [blockRepStarAlgHom, PiLp.single_apply, apply_ite] using hv

/-- **Complete isometry of faithful $\star$-representations**: any injective non-unital
$\star$-homomorphism $\pi : A \hookrightarrow B(H)$ from a non-unital C⋆-algebra $A$ into bounded
linear operators on a complex Hilbert space $H$ preserves $(m, n)$ matrix norms for all
$m, n \in \mathbb{N}$. -/
theorem matrixNorm_map_representation (π : F) (hπ : Function.Injective π)
    (m n : ℕ) (M : Matrix (Fin m) (Fin n) A) :
    OperatorSpace.matrixNorm ℂ m n (M.map π) =
      @OperatorSpace.matrixNorm ℂ A _ _ _ CStarAlgebra.instOperatorSpace m n M := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let π' : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := NonUnitalStarAlgHom.ofClass π
  have hM : M.map π = M.map π' := rfl
  rw [hM, ContinuousLinearMap.matrixNorm_apply, matrixNorm_apply]
  refine (sq_eq_sq₀
    (norm_nonneg (ContinuousLinearMap.blockCLM (M.map π')))
    (norm_nonneg (CStarMatrix.ofMatrix M : CStarMatrix (Fin m) (Fin n) A))).mp ?_
  have hmul : (M.map π')ᴴ * (M.map π') = (Mᴴ * M).map π' := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul, map_star]
  have hconj : CStarMatrix.ofMatrix (Mᴴ * M) =
      (CStarMatrix.ofMatrix M : CStarMatrix (Fin m) (Fin n) A).conjTranspose *
        CStarMatrix.ofMatrix M := by
    ext i j
    simp [CStarMatrix.mul_apply, Matrix.mul_apply]
  calc ‖ContinuousLinearMap.blockCLM (M.map π')‖ ^ 2
      = ‖ContinuousLinearMap.blockCLM ((M.map π')ᴴ * (M.map π'))‖ := norm_blockCLM_sq _
    _ = ‖blockRepStarAlgHom π' n (CStarMatrix.ofMatrix (Mᴴ * M))‖ := by
        rw [hmul]; rfl
    _ = ‖CStarMatrix.ofMatrix (Mᴴ * M)‖ :=
        NonUnitalStarAlgHom.norm_map (blockRepStarAlgHom π' n)
          (blockRepStarAlgHom_injective hπ n) _
    _ = ‖(CStarMatrix.ofMatrix M : CStarMatrix (Fin m) (Fin n) A)‖ ^ 2 := by
        rw [hconj, CStarMatrix.norm_conjTranspose_mul]

/-- Any isometric $\star$-representation $\pi : A \hookrightarrow B(H)$ on a complex Hilbert space
$H$ is a complete isometry across all rectangular matrix levels $(m, n)$. -/
theorem matrixNorm_map_representation_of_isometry (π : F) (hπ : Isometry π)
    (m n : ℕ) (M : Matrix (Fin m) (Fin n) A) :
    OperatorSpace.matrixNorm ℂ m n (M.map π) =
      @OperatorSpace.matrixNorm ℂ A _ _ _ CStarAlgebra.instOperatorSpace m n M :=
  matrixNorm_map_representation π hπ.injective m n M

end Representation

/-! ### Instance compatibility with `H →L[ℂ] H`, `ℂ`, `A × B`, and `∀ i, A i` -/

/-- On bounded linear operators `H →L[ℂ] H` over a complex Hilbert space $H$, the C⋆-algebra
operator space structure coincides identically with `ContinuousLinearMap.instOperatorSpace`. -/
theorem instOperatorSpace_eq_continuousLinearMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    CStarAlgebra.instOperatorSpace (A := H →L[ℂ] H) =
      ContinuousLinearMap.instOperatorSpace := by
  ext m n T
  simpa using (matrixNorm_map_representation
    (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) Function.injective_id m n T).symm

/-- On $\mathbb{C}$, the C⋆-algebra operator space structure coincides identically with
`OperatorSpace.instOperatorSpaceSelf ℂ`. -/
theorem instOperatorSpace_eq_self :
    CStarAlgebra.instOperatorSpace (A := ℂ) = OperatorSpace.instOperatorSpaceSelf ℂ := by
  ext m n M
  let π₀ : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun z := z • (1 : ℂ →L[ℂ] ℂ)
      map_smul' c z := by ext; simp
      map_zero' := by ext; simp
      map_add' z₁ z₂ := by ext; simp
      map_mul' z₁ z₂ := by ext; simp [mul_comm]
      map_star' z := by rw [star_smul, star_one] }
  have hπ₀ : Function.Injective π₀ := fun z₁ z₂ h ↦ by
    simpa [π₀] using congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1) h
  rw [← matrixNorm_map_representation π₀ hπ₀ m n M, ContinuousLinearMap.matrixNorm_apply,
    OperatorSpace.matrixNorm_self, Matrix.l2OpNorm_def]
  congr 1
  ext ξ i
  simp [π₀, Matrix.mulVec, dotProduct]

/-- On a binary product $A \times B$ of non-unital C⋆-algebras, `CStarAlgebra.instOperatorSpace`
coincides identically with the $\ell^\infty$ product operator space `Prod.instOperatorSpace`. -/
theorem instOperatorSpace_prod_eq {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    CStarAlgebra.instOperatorSpace (A := A × B) = Prod.instOperatorSpace := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  ext m n M
  rw [Prod.matrixNorm_apply, matrixNorm_apply, matrixNorm_apply,
    matrixNorm_apply]
  let ψ : CStarMatrix (Fin n) (Fin n) (A × B) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin n) (Fin n) A × CStarMatrix (Fin n) (Fin n) B :=
    { toFun X := (X.map Prod.fst, X.map Prod.snd)
      map_smul' c X := by ext <;> rfl
      map_zero' := by ext <;> rfl
      map_add' X Y := by ext <;> rfl
      map_mul' X Y := by
        ext i j <;> simp [CStarMatrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
      map_star' X := by
        ext i j <;> simp [CStarMatrix.star_apply] }
  have hψ_inj : Function.Injective ψ := fun X Y h ↦ by
    ext i j
    · exact CStarMatrix.ext_iff.mpr (congrArg Prod.fst h) i j
    · exact CStarMatrix.ext_iff.mpr (congrArg Prod.snd h) i j
  set X : CStarMatrix (Fin m) (Fin n) (A × B) := CStarMatrix.ofMatrix M
  set X₁ : CStarMatrix (Fin m) (Fin n) A := CStarMatrix.ofMatrix (M.map Prod.fst)
  set X₂ : CStarMatrix (Fin m) (Fin n) B := CStarMatrix.ofMatrix (M.map Prod.snd)
  have hψ_mul : ψ (X.conjTranspose * X) = (X₁.conjTranspose * X₁, X₂.conjTranspose * X₂) := by
    ext i j <;> simp [ψ, X, X₁, X₂, CStarMatrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
  have hsq : ‖X‖ ^ 2 = (max ‖X₁‖ ‖X₂‖) ^ 2 := by
    calc ‖X‖ ^ 2 = ‖X.conjTranspose * X‖ := (CStarMatrix.norm_conjTranspose_mul X).symm
      _ = ‖ψ (X.conjTranspose * X)‖ := (NonUnitalStarAlgHom.norm_map ψ hψ_inj _).symm
      _ = max ‖X₁.conjTranspose * X₁‖ ‖X₂.conjTranspose * X₂‖ := by
          rw [hψ_mul, Prod.norm_def]
      _ = max (‖X₁‖ ^ 2) (‖X₂‖ ^ 2) := by
          rw [CStarMatrix.norm_conjTranspose_mul, CStarMatrix.norm_conjTranspose_mul]
      _ = (max ‖X₁‖ ‖X₂‖) ^ 2 := by
          rcases le_total ‖X₁‖ ‖X₂‖ with hle | hle
          · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (norm_nonneg X₁) hle 2)]
          · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (norm_nonneg X₂) hle 2)]
  exact (sq_eq_sq₀ (norm_nonneg X) (by positivity)).mp hsq

/-- On a finite $\ell^\infty$ product $\prod_{i \in \iota} A_i$ of non-unital C⋆-algebras,
`CStarAlgebra.instOperatorSpace` coincides identically with `Pi.instOperatorSpace`. -/
theorem instOperatorSpace_pi_eq {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NonUnitalCStarAlgebra (A i)] :
    CStarAlgebra.instOperatorSpace (A := ∀ i, A i) = Pi.instOperatorSpace := by
  let _ : ∀ i, PartialOrder (A i) := fun i ↦ CStarAlgebra.spectralOrder (A i)
  have _ : ∀ i, StarOrderedRing (A i) := fun i ↦ CStarAlgebra.spectralOrderedRing (A i)
  ext m n M
  rw [Pi.matrixNorm_apply, matrixNorm_apply]
  let ψ : CStarMatrix (Fin n) (Fin n) (∀ k, A k) →⋆ₙₐ[ℂ]
      ∀ k, CStarMatrix (Fin n) (Fin n) (A k) :=
    { toFun X k := X.map (fun f ↦ f k)
      map_smul' c X := by ext k i j; rfl
      map_zero' := by ext k i j; rfl
      map_add' X Y := by ext k i j; rfl
      map_mul' X Y := by
        ext k i j
        simp [CStarMatrix.mul_apply, Finset.sum_apply]
      map_star' X := by
        ext k i j
        simp [CStarMatrix.star_apply] }
  have hψ_inj : Function.Injective ψ := fun X Y h ↦ by
    ext i j k
    exact CStarMatrix.ext_iff.mpr (congrFun h k) i j
  set X : CStarMatrix (Fin m) (Fin n) (∀ k, A k) := CStarMatrix.ofMatrix M
  set Xk : ∀ k, CStarMatrix (Fin m) (Fin n) (A k) :=
    fun k ↦ CStarMatrix.ofMatrix (M.map fun f ↦ f k)
  have hψ_mul : ψ (X.conjTranspose * X) = fun k ↦ (Xk k).conjTranspose * Xk k := by
    ext k i j
    simp [ψ, X, Xk, CStarMatrix.mul_apply, Finset.sum_apply]
  set r : NNReal := Finset.univ.sup fun k : ι ↦
    OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f k)
  have hsq : ‖X‖ ^ 2 = (r : ℝ) ^ 2 := by
    calc ‖X‖ ^ 2 = ‖X.conjTranspose * X‖ := (CStarMatrix.norm_conjTranspose_mul X).symm
      _ = ‖ψ (X.conjTranspose * X)‖ := (NonUnitalStarAlgHom.norm_map ψ hψ_inj _).symm
      _ = ‖fun k ↦ (Xk k).conjTranspose * Xk k‖ := by rw [hψ_mul]
      _ = NNReal.toReal (Finset.univ.sup fun k : ι ↦ ‖(Xk k).conjTranspose * Xk k‖₊) :=
          Pi.norm_def _
      _ = NNReal.toReal (Finset.univ.sup fun k : ι ↦ ‖Xk k‖₊ ^ 2) := by
          congr 1
          refine Finset.sup_congr rfl fun k _ ↦ NNReal.eq ?_
          change ‖(Xk k).conjTranspose * Xk k‖ = ‖Xk k‖ ^ 2
          exact CStarMatrix.norm_conjTranspose_mul (Xk k)
      _ = (r : ℝ) ^ 2 := by
          change NNReal.toReal _ = NNReal.toReal (r ^ 2)
          congr 1
          have hXk : ∀ k : ι,
              ‖Xk k‖₊ = OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f k) := fun k ↦
            NNReal.eq (matrixNorm_apply m n (M.map fun f ↦ f k)).symm
          simp_rw [hXk]
          refine le_antisymm (Finset.sup_le fun k hk ↦ pow_le_pow_left
            (Finset.le_sup (f := fun j : ι ↦
              OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f j)) hk) 2) ?_
          rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he | hne
          · simp [r, he]
          · obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup Finset.univ hne
              (fun j : ι ↦ OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f j))
            change (Finset.univ.sup fun j : ι ↦
              OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f j)) ^ 2 ≤ _
            rw [hsup]
            exact Finset.le_sup
              (f := fun j : ι ↦ OperatorSpace.nnMatrixNorm ℂ m n (M.map fun f ↦ f j) ^ 2) hk
  exact (sq_eq_sq₀ (norm_nonneg X) r.coe_nonneg).mp hsq

/-! ### Non-vacuity witness on a noncommutative C⋆-algebra -/

/-- Concrete $2 \times 2$ block separation witness on the nontrivial noncommutative C⋆-algebra
$A = M_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`): the block-diagonal identity matrix has
operator-space norm $1$, whereas the $2 \times 2$ all-ones block matrix $\bigl(\begin{smallmatrix}
1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ has operator-space norm $2$, strictly separating the two
matrices despite both having maximum entry norm $1$. -/
theorem matrixNorm_fin_two_cstarMatrix_witness :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let D : Matrix (Fin 2) (Fin 2) A := 1
    let J : Matrix (Fin 2) (Fin 2) A := Matrix.of fun _ _ ↦ 1
    OperatorSpace.matrixNorm ℂ 2 2 D = 1 ∧
      OperatorSpace.matrixNorm ℂ 2 2 J = 2 ∧
      OperatorSpace.matrixNorm ℂ 2 2 D < OperatorSpace.matrixNorm ℂ 2 2 J := by
  intro A D J
  have h1_norm : ‖(1 : A)‖ = 1 := norm_one
  have hD : OperatorSpace.matrixNorm ℂ 2 2 D = 1 := by
    rw [matrixNorm_apply]
    exact norm_one
  have hJ : OperatorSpace.matrixNorm ℂ 2 2 J = 2 := by
    rw [matrixNorm_apply]
    set JM : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix J
    have hJM_mul : JM * JM.conjTranspose = (2 : ℂ) • JM := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [JM, J, CStarMatrix.mul_apply, two_smul]
    have hsq : ‖JM‖ * ‖JM‖ = 2 * ‖JM‖ := by
      calc ‖JM‖ * ‖JM‖ = ‖JM‖ ^ 2 := (sq ‖JM‖).symm
        _ = ‖JM * JM.conjTranspose‖ := (CStarMatrix.norm_mul_conjTranspose JM).symm
        _ = ‖(2 : ℂ) • JM‖ := by rw [hJM_mul]
        _ = 2 * ‖JM‖ := by rw [norm_smul]; norm_num
    have hpos : 0 < ‖JM‖ := by
      have hentry : ‖(1 : A)‖ ≤ ‖JM‖ :=
        CStarMatrix.norm_entry_le_norm (M := JM) (i := 0) (j := 0)
      linarith
    exact mul_right_cancel₀ hpos.ne' hsq
  exact ⟨hD, hJ, by linarith⟩

end CStarAlgebra
