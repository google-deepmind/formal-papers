module

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive

import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Paulsen's Dilation Theorem for Completely Bounded Maps

This module establishes Paulsen's dilation theorem for completely contractive and completely
bounded linear maps from a unital complex C⋆-algebra $A$ into $B(H)$ (`H →L[ℂ] H`) under standard
Lean axioms: every complete contraction $\Psi : A \to B(H)$ admits a complex Hilbert space
$\mathcal{K}$, a unital $\star$-representation $\pi : A \to B(\mathcal{K})$, and two linear
isometries $V_1, V_2 : H \to \mathcal{K}$ such that
$$
  \Psi(a) = V_1^\dagger \pi(a) V_2 \qquad \text{for all } a \in A,
$$
and every completely bounded map $\Psi : A \to B(H)$ satisfies
$\Psi(a) = \|\Psi\|_{\mathrm{cb}}\, V_1^\dagger \pi(a) V_2$.

## Main declarations

- `CStarAlgebra.IsPaulsenDilation`, `CStarAlgebra.isPaulsenDilation_iff`: predicate asserting that
  $(\mathcal{K}, \pi, V_1, V_2)$ is a two-isometry Paulsen dilation of $\Psi : A \to B(H)$.
- `CStarAlgebra.PaulsenDilation`: universe-polymorphic structure bundling a Hilbert space
  $\mathcal{K}$, unital $\star$-representation $\pi : A \to⋆ₐ[ℂ] B(\mathcal{K})$, and isometries
  $V_1, V_2 : H \toL[ℂ] \mathcal{K}$ satisfying $V_1^\dagger \pi(a) V_2 = \Psi(a)$, with
  compression and norm-bound API.
- `ContinuousLinearMap.IsCompleteContraction.exists_paulsenDilation`: existence of a Paulsen
  dilation for every complete contraction $\Psi : A \toL[ℂ] (H \toL[ℂ] H)$ on a nontrivial unital
  C⋆-algebra $A$.
- `CompletelyBoundedMap.exists_paulsenDilation`,
  `CompletelyBoundedMap.exists_paulsenDilation_of_norm_le_one`,
  `CompletelyBoundedMap.exists_paulsenDilation_of_norm_eq_one`: scaled and unit-norm Paulsen
  dilation theorems for `CompletelyBoundedMap ℂ A (H →L[ℂ] H)`.
- `CStarAlgebra.exists_paulsenDilation_not_stinespringDilation_fin_two`: separation witness on
  $M_2(\mathbb{C})$ showing that non-self-adjoint complete contractions admit a two-isometry
  Paulsen dilation while admitting no single-isometry Stinespring dilation.

## References

* Anton Tselishchev, *Rescaling of unconditional Schauder frames in Hilbert spaces and
  completely bounded maps*, arXiv:2508.02802 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

section Defs

universe u v w

variable {A : Type u} {H : Type v} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Predicate asserting that `(K, π, V₁, V₂)` is a **Paulsen dilation** of a linear map
`Ψ : A →ₗ[ℂ] (H →L[ℂ] H)`, i.e., `V₁, V₂ : H →L[ℂ] K` are isometries, `π : A →⋆ₐ[ℂ] (K →L[ℂ] K)`
is a unital `⋆`-representation, and `V₁† ∘ π(a) ∘ V₂ = Ψ(a)` for every `a : A`. -/
def IsPaulsenDilation {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Ψ : A →ₗ[ℂ] (H →L[ℂ] H)) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (V₁ V₂ : H →L[ℂ] K) : Prop :=
  Isometry V₁ ∧ Isometry V₂ ∧ ∀ a : A, V₁.adjoint.comp ((π a).comp V₂) = Ψ a

/-- Pointwise characterization of `CStarAlgebra.IsPaulsenDilation`. -/
@[simp, grind =] theorem isPaulsenDilation_iff {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Ψ : A →ₗ[ℂ] (H →L[ℂ] H)}
    {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {V₁ V₂ : H →L[ℂ] K} :
    IsPaulsenDilation Ψ π V₁ V₂ ↔
      Isometry V₁ ∧ Isometry V₂ ∧ ∀ a : A, V₁.adjoint.comp ((π a).comp V₂) = Ψ a := Iff.rfl

universe w' u' v' in
/-- A bundled **Paulsen dilation** `(K, π, V₁, V₂)` of `Ψ : A →ₗ[ℂ] (H →L[ℂ] H)` consisting of a
complex Hilbert space `Space`, a unital `⋆`-representation `rep : A →⋆ₐ[ℂ] (Space →L[ℂ] Space)`,
and two linear isometries `op₁, op₂ : H →L[ℂ] Space` with `op₁† ∘ rep a ∘ op₂ = Ψ a`. -/
structure PaulsenDilation {A' : Type u'} {H' : Type v'}
    [CStarAlgebra A'] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (Ψ : A' →ₗ[ℂ] (H' →L[ℂ] H')) : Type (max (w' + 1) u' v') where
  /-- Underlying complex Hilbert space $\mathcal{K}$ of the dilation. -/
  Space : Type w'
  /-- Normed additive commutative group on `Space`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Space]
  /-- Complex inner product on `Space`. -/
  [instInnerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness of `Space`. -/
  [instCompleteSpace : CompleteSpace Space]
  /-- Unital $\star$-representation $\pi : A \to B(\mathcal{K})$. -/
  rep : A' →⋆ₐ[ℂ] (Space →L[ℂ] Space)
  /-- First isometric embedding $V_1 : H \to \mathcal{K}$. -/
  op₁ : H' →L[ℂ] Space
  /-- Second isometric embedding $V_2 : H \to \mathcal{K}$. -/
  op₂ : H' →L[ℂ] Space
  /-- Isometric property of $V_1$. -/
  isometry_op₁ : Isometry op₁
  /-- Isometric property of $V_2$. -/
  isometry_op₂ : Isometry op₂
  /-- Compression identity $V_1^\dagger \circ \pi(a) \circ V_2 = \Psi(a)$. -/
  compress_eq : ∀ a : A', op₁.adjoint.comp ((rep a).comp op₂) = Ψ a

attribute [instance] PaulsenDilation.instNormedAddCommGroup
  PaulsenDilation.instInnerProductSpace PaulsenDilation.instCompleteSpace

namespace PaulsenDilation

variable {Ψ : A →ₗ[ℂ] (H →L[ℂ] H)}

/-- Every bundled `PaulsenDilation` satisfies `IsPaulsenDilation`. -/
theorem isPaulsenDilation (D : PaulsenDilation.{w} Ψ) :
    IsPaulsenDilation Ψ D.rep D.op₁ D.op₂ :=
  ⟨D.isometry_op₁, D.isometry_op₂, D.compress_eq⟩

/-- Operator compression identity `D.op₁† ∘ D.rep a ∘ D.op₂ = Ψ a`. -/
@[simp, grind =] theorem op₁_adjoint_comp_rep_comp_op₂ (D : PaulsenDilation.{w} Ψ) (a : A) :
    D.op₁.adjoint.comp ((D.rep a).comp D.op₂) = Ψ a := D.compress_eq a

/-- Pointwise vector compression identity `D.op₁† (D.rep a (D.op₂ ξ)) = Ψ a ξ`. -/
@[simp] theorem op₁_adjoint_apply_rep_op₂ (D : PaulsenDilation.{w} Ψ) (a : A) (ξ : H) :
    D.op₁.adjoint (D.rep a (D.op₂ ξ)) = Ψ a ξ := DFunLike.congr_fun (D.compress_eq a) ξ

/-- Any map admitting a Paulsen dilation is contractive (`‖Ψ a‖ ≤ ‖a‖`). -/
theorem norm_apply_le (D : PaulsenDilation.{w} Ψ) (a : A) : ‖Ψ a‖ ≤ ‖a‖ := by
  have h1 : ‖D.op₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound D.op₁ zero_le_one fun x ↦ by
    rw [D.isometry_op₁.norm_map_of_map_zero (map_zero D.op₁), one_mul]
  have h2 : ‖D.op₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound D.op₂ zero_le_one fun x ↦ by
    rw [D.isometry_op₂.norm_map_of_map_zero (map_zero D.op₂), one_mul]
  rw [← D.compress_eq a]
  calc ‖D.op₁.adjoint.comp ((D.rep a).comp D.op₂)‖
      ≤ ‖D.op₁.adjoint‖ * ‖(D.rep a).comp D.op₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D.op₁‖ * (‖D.rep a‖ * ‖D.op₂‖) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖a‖ * 1) := by
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le D.rep.toNonUnitalStarAlgHom a
    _ = ‖a‖ := by ring

end PaulsenDilation

end Defs

end CStarAlgebra

section Existence

universe u v

private lemma smul_one_eq_smul_one_iff {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (a b : ℂ) : a • (1 : A) = b • (1 : A) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hnorm : ‖a - b‖ * ‖(1 : A)‖ = 0 := by rw [← norm_smul, sub_smul, h, sub_self, norm_zero]
  simpa [norm_one, sub_eq_zero] using hnorm

private lemma cstarMatrix_finTwo_swap_nonneg_iff {k : ℕ} {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin 2) (Fin 2) B)) :
    0 ≤ M ↔ 0 ≤ CStarMatrix.twoByTwo
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 0))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 1))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 0))
      (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 1)) := by
  let N := CStarMatrix.twoByTwo
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 0))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 0 1))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 0))
    (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ M p q 1 1))
  change 0 ≤ M ↔ 0 ≤ N
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff N]
  let e : Fin k × Fin 2 ≃ Fin 2 × Fin k := Equiv.prodComm (Fin k) (Fin 2)
  have hreindex : CStarMatrix.reindexₐ ℂ B e (CStarMatrix.blockNonUnitalStarAlgEquiv M) =
      CStarMatrix.blockNonUnitalStarAlgEquiv N := by
    ext ⟨i, p⟩ ⟨j, q⟩; fin_cases i <;> fin_cases j <;> rfl
  rw [← hreindex, ← map_zero (CStarMatrix.reindexₐ ℂ B e)]
  exact (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.reindexₐ ℂ B e).toNonUnitalStarAlgHom
    (CStarMatrix.reindexₐ ℂ B e).injective).symm

private def diagScalarCStarHom {A : Type*} [CStarAlgebra A] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) A where
  toFun Λ := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Λ p q • (1 : A))
  map_one' := by ext p q; by_cases hpq : p = q <;> simp [CStarMatrix.one_apply, hpq]
  map_mul' Λ₁ Λ₂ := by
    ext p q; simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_mul_smul_comm, mul_one]
  map_zero' := by ext p q; simp
  map_add' Λ₁ Λ₂ := by ext p q; simp [add_smul]
  map_star' Λ := by ext p q; simp [CStarMatrix.star_apply, star_smul]
  commutes' c := by ext p q; by_cases hpq : p = q <;> simp [hpq, Algebra.algebraMap_eq_smul_one]

private lemma diagScalarCStarHom_injective {A : Type*} [CStarAlgebra A] [Nontrivial A] (k : ℕ) :
    Function.Injective (diagScalarCStarHom (A := A) k) := fun Λ₁ Λ₂ h ↦ by
  ext p q; exact (smul_one_eq_smul_one_iff (A := A) _ _).mp
    (congrArg (fun M : CStarMatrix (Fin k) (Fin k) A ↦ M p q) h)

private lemma diagScalarCStarHom_mul_left {A : Type*} [CStarAlgebra A] {k : ℕ}
    (Λ : CStarMatrix (Fin k) (Fin k) ℂ) (X : CStarMatrix (Fin k) (Fin k) A) :
    diagScalarCStarHom k Λ * X = CStarMatrix.ofMatrix
      (Matrix.opSMulLeft (CStarMatrix.ofMatrix.symm Λ) (CStarMatrix.ofMatrix.symm X)) := by
  ext p q; simp [diagScalarCStarHom, CStarMatrix.mul_apply, Matrix.opSMulLeft_apply]

private lemma mul_diagScalarCStarHom_right {A : Type*} [CStarAlgebra A] {k : ℕ}
    (X : CStarMatrix (Fin k) (Fin k) A) (Μ : CStarMatrix (Fin k) (Fin k) ℂ) :
    X * diagScalarCStarHom k Μ = CStarMatrix.ofMatrix
      (Matrix.opSMulRight (CStarMatrix.ofMatrix.symm X) (CStarMatrix.ofMatrix.symm Μ)) := by
  ext p q; simp [diagScalarCStarHom, CStarMatrix.mul_apply, Matrix.opSMulRight_apply]

private lemma conjugate_twoByTwo_diagScalar_nonneg {k : ℕ} {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {P Q Y : CStarMatrix (Fin k) (Fin k) B}
    (h : 0 ≤ CStarMatrix.twoByTwo P Y (star Y) Q)
    {C₁ C₂ : CStarMatrix (Fin k) (Fin k) ℂ} (hC₁ : IsSelfAdjoint C₁) (hC₂ : IsSelfAdjoint C₂) :
    0 ≤ CStarMatrix.twoByTwo
      (diagScalarCStarHom k C₁ * P * diagScalarCStarHom k C₁)
      (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂)
      (star (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂))
      (diagScalarCStarHom k C₂ * Q * diagScalarCStarHom k C₂) := by
  have hc := star_left_conjugate_nonneg h
    (CStarMatrix.twoByTwo (diagScalarCStarHom k C₁) 0 0 (diagScalarCStarHom k C₂))
  have hs₁ : star (diagScalarCStarHom (A := B) k C₁) = diagScalarCStarHom k C₁ := by
    rw [← map_star, hC₁.star_eq]
  have hs₂ : star (diagScalarCStarHom (A := B) k C₂) = diagScalarCStarHom k C₂ := by
    rw [← map_star, hC₂.star_eq]
  have hYs : diagScalarCStarHom (A := B) k C₂ * star Y * diagScalarCStarHom k C₁ =
      star (diagScalarCStarHom k C₁ * Y * diagScalarCStarHom k C₂) := by
    simp only [star_mul, hs₁, hs₂, mul_assoc]
  simpa only [CStarMatrix.star_twoByTwo, hs₁, hs₂, CStarMatrix.twoByTwo_mul, star_zero, zero_mul,
    mul_zero, add_zero, zero_add, hYs] using hc

private lemma paulsen_epsilon_nonneg {k : ℕ} {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : A →L[ℂ] (H →L[ℂ] H)) (hΨ : Ψ.IsCompleteContraction ℂ)
    {Λ Μ : CStarMatrix (Fin k) (Fin k) ℂ} (hΛ : 0 ≤ Λ) (hΜ : 0 ≤ Μ) (X : Matrix (Fin k) (Fin k) A)
    (hM2 : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λ)
      (CStarMatrix.ofMatrix X) (star (CStarMatrix.ofMatrix X))
      (diagScalarCStarHom k Μ)) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k (Λ + (ε : ℂ) • 1))
      (CStarMatrix.ofMatrix (X.map Ψ)) (star (CStarMatrix.ofMatrix (X.map Ψ)))
      (diagScalarCStarHom k (Μ + (ε : ℂ) • 1)) := by
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let Λε := Λ + (ε : ℂ) • 1; let Με := Μ + (ε : ℂ) • 1
  have hε_alg : (ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ) =
      ε • (1 : CStarMatrix (Fin k) (Fin k) ℂ) := by ext p q; simp [Complex.real_smul]
  have hε_sp : IsStrictlyPositive ((ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) :=
    ⟨by rw [hε_alg]; exact smul_nonneg hε.le zero_le_one,
      by rw [hε_alg, ← Algebra.algebraMap_eq_smul_one]; exact (Ne.isUnit hε.ne').map _⟩
  have hΛε_sp : IsStrictlyPositive Λε := IsStrictlyPositive.nonneg_add hΛ hε_sp
  have hΜε_sp : IsStrictlyPositive Με := IsStrictlyPositive.nonneg_add hΜ hε_sp
  let R₁ := Λε ^ (-(1 / 2) : ℝ); let R₂ := Με ^ (-(1 / 2) : ℝ)
  have hR₁_sa : IsSelfAdjoint R₁ := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hR₂_sa : IsSelfAdjoint R₂ := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hR₁_mul : R₁ * Λε * R₁ = 1 := CFC.conjugate_rpow_neg_one_half Λε hΛε_sp
  have hR₂_mul : R₂ * Με * R₂ = 1 := CFC.conjugate_rpow_neg_one_half Με hΜε_sp
  have hM2_eps : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λε)
      (CStarMatrix.ofMatrix X) (star (CStarMatrix.ofMatrix X))
      (diagScalarCStarHom k Με) := by
    simpa [Λε, Με, map_add] using add_nonneg hM2 (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
      ⟨map_nonneg _ hε_sp.nonneg, map_nonneg _ hε_sp.nonneg⟩)
  let Y_A := CStarMatrix.ofMatrix
    (Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) X (CStarMatrix.ofMatrix.symm R₂))
  have hW_conj : 0 ≤ CStarMatrix.twoByTwo 1 Y_A (star Y_A) 1 := by
    have hc := conjugate_twoByTwo_diagScalar_nonneg hM2_eps hR₁_sa hR₂_sa
    have h1_A : diagScalarCStarHom (A := A) k R₁ * diagScalarCStarHom k Λε *
        diagScalarCStarHom k R₁ = 1 := by rw [← map_mul, ← map_mul, hR₁_mul, map_one]
    have h2_A : diagScalarCStarHom (A := A) k R₂ * diagScalarCStarHom k Με *
        diagScalarCStarHom k R₂ = 1 := by rw [← map_mul, ← map_mul, hR₂_mul, map_one]
    have hY_A : diagScalarCStarHom (A := A) k R₁ * CStarMatrix.ofMatrix X *
        diagScalarCStarHom k R₂ = Y_A := by
      rw [diagScalarCStarHom_mul_left, mul_diagScalarCStarHom_right]; rfl
    rwa [h1_A, h2_A, hY_A] at hc
  let Z := Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) X (CStarMatrix.ofMatrix.symm R₂)
  have hZ_norm : OperatorSpace.matrixNorm ℂ k k Z ≤ 1 := by
    rw [CStarAlgebra.cstar_matrixNorm_eq]
    exact (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y_A).mp hW_conj
  let Y_H := CStarMatrix.ofMatrix
    (Matrix.opBimodule (CStarMatrix.ofMatrix.symm R₁) (X.map Ψ) (CStarMatrix.ofMatrix.symm R₂))
  have hYH_two : 0 ≤ CStarMatrix.twoByTwo 1 Y_H (star Y_H) 1 := by
    refine (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one Y_H).mpr ?_
    have hΨZ := ((ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le Ψ).mp hΨ
      k k Z).trans hZ_norm
    rwa [CStarAlgebra.cstar_matrixNorm_eq, Matrix.map_opBimodule Ψ] at hΨZ
  let S₁ := CFC.sqrt Λε; let S₂ := CFC.sqrt Με
  have hS₁_sa : IsSelfAdjoint S₁ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Λε)
  have hS₂_sa : IsSelfAdjoint S₂ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Με)
  have hS₁_mul : S₁ * R₁ = 1 := by
    simp only [S₁, R₁, CFC.sqrt_eq_rpow]
    rw [← CFC.rpow_add hΛε_sp.isUnit]; norm_num; exact CFC.rpow_zero _
  have hS₂_mul : R₂ * S₂ = 1 := by
    simp only [S₂, R₂, CFC.sqrt_eq_rpow]
    rw [← CFC.rpow_add hΜε_sp.isUnit]; norm_num; exact CFC.rpow_zero _
  have hback := conjugate_twoByTwo_diagScalar_nonneg hYH_two hS₁_sa hS₂_sa
  have h1_H : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * 1 * diagScalarCStarHom k S₁ =
      diagScalarCStarHom k Λε := by
    rw [mul_one, ← map_mul, CFC.sqrt_mul_sqrt_self Λε hΛε_sp.nonneg]
  have h2_H : diagScalarCStarHom (A := H →L[ℂ] H) k S₂ * 1 * diagScalarCStarHom k S₂ =
      diagScalarCStarHom k Με := by
    rw [mul_one, ← map_mul, CFC.sqrt_mul_sqrt_self Με hΜε_sp.nonneg]
  have hYH_back : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * Y_H * diagScalarCStarHom k S₂ =
      CStarMatrix.ofMatrix (X.map Ψ) := by
    have hL : diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * diagScalarCStarHom k R₁ = 1 := by
      rw [← map_mul, hS₁_mul, map_one]
    have hR : diagScalarCStarHom (A := H →L[ℂ] H) k R₂ * diagScalarCStarHom k S₂ = 1 := by
      rw [← map_mul, hS₂_mul, map_one]
    have hY_def : Y_H = diagScalarCStarHom (A := H →L[ℂ] H) k R₁ *
        CStarMatrix.ofMatrix (X.map Ψ) * diagScalarCStarHom k R₂ := by
      rw [diagScalarCStarHom_mul_left, mul_diagScalarCStarHom_right]; rfl
    calc diagScalarCStarHom (A := H →L[ℂ] H) k S₁ * Y_H * diagScalarCStarHom k S₂
        = (diagScalarCStarHom k S₁ * diagScalarCStarHom k R₁) * CStarMatrix.ofMatrix (X.map Ψ) *
            (diagScalarCStarHom k R₂ * diagScalarCStarHom k S₂) := by
            rw [hY_def]; simp only [mul_assoc]
      _ = CStarMatrix.ofMatrix (X.map Ψ) := by rw [hL, hR, one_mul, mul_one]
  rwa [h1_H, h2_H, hYH_back] at hback

private def diagTwoStarAlgHom (A : Type*) [CStarAlgebra A] :
    A →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) A where
  toFun a := CStarMatrix.twoByTwo a 0 0 a
  map_one' := by simp [CStarMatrix.twoByTwo_one]
  map_mul' a b := by simp [CStarMatrix.twoByTwo_mul]
  map_zero' := by simp
  map_add' a b := by simp
  map_star' a := by simp [CStarMatrix.star_twoByTwo]
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private def piLpTwoSingleCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (i : Fin 2) : H →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ WithLp.toLp 2 (Pi.single i h)
      map_add' := fun x y ↦ by ext j; by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c x ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    1
    (fun h ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases i <;> simp)

private lemma piLpTwoSingleCLM_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (i : Fin 2) : Isometry (piLpTwoSingleCLM (H := H) i) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun h ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [piLpTwoSingleCLM, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  fin_cases i <;> simp

private def paulsenSystem (A : Type*) [CStarAlgebra A] :
    Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) A) where
  carrier := {M | (∃ l : ℂ, M 0 0 = l • 1) ∧ (∃ r : ℂ, M 1 1 = r • 1)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro M N ⟨⟨l₁, hl₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨l₂, hl₂⟩, ⟨r₂, hr₂⟩⟩
    exact ⟨⟨l₁ + l₂, by simp [hl₁, hl₂, add_smul]⟩, ⟨r₁ + r₂, by simp [hr₁, hr₂, add_smul]⟩⟩
  smul_mem' := by
    rintro c M ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    exact ⟨⟨c * l, by simp [hl, mul_smul]⟩, ⟨c * r, by simp [hr, mul_smul]⟩⟩

private lemma paulsenSystem_isOperatorSystem (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    PaperLib.Submodule.IsOperatorSystem (paulsenSystem A) :=
  ⟨⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩,
    fun M ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ ↦
      ⟨⟨star l, by simp [CStarMatrix.star_apply, hl, star_smul]⟩,
       ⟨star r, by simp [CStarMatrix.star_apply, hr, star_smul]⟩⟩⟩

private lemma exists_paulsen_ucp_extension
    {A : Type u} {H : Type v} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : A →L[ℂ] (H →L[ℂ] H)) (hΨ : Ψ.IsCompleteContraction ℂ) :
    ∃ Φ' : CStarMatrix (Fin 2) (Fin 2) A →CP
        (PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H)),
      Φ' 1 = 1 ∧
      (∀ (h : H), Φ' (CStarMatrix.twoByTwo 0 0 0 1) (piLpTwoSingleCLM 1 h) =
        piLpTwoSingleCLM 1 h) ∧
      (∀ (a : A) (h : H),
        (Φ' (CStarMatrix.twoByTwo 0 a 0 0) (piLpTwoSingleCLM 1 h)) 0 = Ψ a h) := by
  classical
  let S := paulsenSystem A
  let diag0 (M : S) : ℂ := Classical.choose M.property.1
  let diag1 (M : S) : ℂ := Classical.choose M.property.2
  have hdiag0 (M : S) : M.val 0 0 = diag0 M • (1 : A) := Classical.choose_spec M.property.1
  have hdiag1 (M : S) : M.val 1 1 = diag1 M • (1 : A) := Classical.choose_spec M.property.2
  have hsmul1 {a b : ℂ} (hab : a • (1 : A) = b • (1 : A)) : a = b :=
    (smul_one_eq_smul_one_iff a b).mp hab
  let paulsenMap : S →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
    { toFun := fun M ↦ CStarMatrix.twoByTwo
        (diag0 M • (1 : H →L[ℂ] H)) (Ψ (M.val 0 1))
        (star (Ψ (star (M.val 1 0)))) (diag1 M • (1 : H →L[ℂ] H))
      map_add' := fun M N ↦ by
        have hd0 : diag0 (M + N) = diag0 M + diag0 N := hsmul1 <| by
          rw [← hdiag0 (M + N), add_smul, ← hdiag0 M, ← hdiag0 N]; rfl
        have hd1 : diag1 (M + N) = diag1 M + diag1 N := hsmul1 <| by
          rw [← hdiag1 (M + N), add_smul, ← hdiag1 M, ← hdiag1 N]; rfl
        rw [hd0, hd1, show (M + N).val 0 1 = M.val 0 1 + N.val 0 1 from rfl,
          show star ((M + N).val 1 0) = star (M.val 1 0) + star (N.val 1 0) by
            simp [CStarMatrix.add_apply, star_add],
          map_add, map_add, star_add]
        simp [add_smul]
      map_smul' := fun c M ↦ by
        have hd0 : diag0 (c • M) = c * diag0 M := hsmul1 <| by
          rw [← hdiag0 (c • M), mul_smul, ← hdiag0 M]; rfl
        have hd1 : diag1 (c • M) = c * diag1 M := hsmul1 <| by
          rw [← hdiag1 (c • M), mul_smul, ← hdiag1 M]; rfl
        rw [hd0, hd1, show (c • M).val 0 1 = c • M.val 0 1 from rfl,
          show star ((c • M).val 1 0) = star c • star (M.val 1 0) by
            simp [CStarMatrix.smul_apply, star_smul],
          map_smul, map_smul, star_smul, star_star]
        simp [mul_smul] }
  have hpaulsen_cp : PaperLib.Submodule.IsCompletelyPositiveOn S paulsenMap := by
    intro k M hM
    have hM_sa : IsSelfAdjoint (M.map S.subtype) := IsSelfAdjoint.of_nonneg hM
    let Λ : CStarMatrix (Fin k) (Fin k) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ diag0 (M p q))
    let Μ : CStarMatrix (Fin k) (Fin k) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ diag1 (M p q))
    let X : Matrix (Fin k) (Fin k) A := Matrix.of fun p q ↦ (M p q).val 0 1
    have h10_sub (p q : Fin k) : star ((M p q).val 1 0) = (M q p).val 0 1 := by
      simpa [CStarMatrix.star_apply] using congrArg
        (fun N : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin 2) (Fin 2) A) ↦ N q p 0 1)
        hM_sa.star_eq
    have hM2' : 0 ≤ CStarMatrix.twoByTwo (diagScalarCStarHom k Λ)
        (CStarMatrix.ofMatrix X) (star (CStarMatrix.ofMatrix X)) (diagScalarCStarHom k Μ) := by
      rw [show diagScalarCStarHom k Λ =
          CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 0 0) from
          by ext p q; exact (hdiag0 (M p q)).symm,
        show diagScalarCStarHom k Μ =
          CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 1 1) from
          by ext p q; exact (hdiag1 (M p q)).symm,
        show star (CStarMatrix.ofMatrix X) =
          CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).val 1 0) from by
          ext p q; symm
          simpa [CStarMatrix.star_apply, X] using congrArg star (h10_sub p q)]
      exact (cstarMatrix_finTwo_swap_nonneg_iff (M.map S.subtype)).mp hM
    have hscalar_nonneg {Γ : CStarMatrix (Fin k) (Fin k) ℂ}
        (hΓ : 0 ≤ diagScalarCStarHom (A := A) k Γ) : 0 ≤ Γ := by
      rw [← map_zero (diagScalarCStarHom (A := A) k)] at hΓ
      exact (NonUnitalStarAlgHom.map_le_map_iff
        (diagScalarCStarHom (A := A) k).toNonUnitalStarAlgHom
        (diagScalarCStarHom_injective k)).mp hΓ
    have hΛ_nonneg : 0 ≤ Λ := hscalar_nonneg (CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo hM2')
    have hΜ_nonneg : 0 ≤ Μ := hscalar_nonneg (CStarMatrix.nonneg_botRight_of_nonneg_twoByTwo hM2')
    let target := CStarMatrix.twoByTwo (diagScalarCStarHom k Λ) (CStarMatrix.ofMatrix (X.map Ψ))
      (star (CStarMatrix.ofMatrix (X.map Ψ))) (diagScalarCStarHom k Μ)
    have htarget_eq : CStarMatrix.twoByTwo
        (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 0 0))
        (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 0 1))
        (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 1 0))
        (CStarMatrix.ofMatrix (Matrix.of fun p q : Fin k ↦ (M.map paulsenMap) p q 1 1)) =
        target := by
      ext i j p q; fin_cases i <;> fin_cases j <;>
        simp [target, Λ, Μ, X, diagScalarCStarHom, paulsenMap, CStarMatrix.star_apply, h10_sub]
    rw [cstarMatrix_finTwo_swap_nonneg_iff, htarget_eq,
      ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
    intro ξ
    let B := CStarMatrix.blockNonUnitalStarAlgEquiv target
    let z : ℂ := ∑ p : Fin 2 × Fin k, ∑ q : Fin 2 × Fin k, ⟪ξ p, B p q (ξ q)⟫_ℂ
    let r : ℝ := ∑ p : Fin 2 × Fin k, ‖ξ p‖ ^ 2
    have heps (ε : ℝ) (hε : 0 < ε) : 0 ≤ z + (ε : ℂ) * (r : ℂ) := by
      let target_eps := CStarMatrix.twoByTwo
        (diagScalarCStarHom k (Λ + (ε : ℂ) • 1)) (CStarMatrix.ofMatrix (X.map Ψ))
        (star (CStarMatrix.ofMatrix (X.map Ψ))) (diagScalarCStarHom k (Μ + (ε : ℂ) • 1))
      let B_eps := CStarMatrix.blockNonUnitalStarAlgEquiv target_eps
      have hpos' : 0 ≤ ∑ p : Fin 2 × Fin k, ∑ q : Fin 2 × Fin k, ⟪ξ p, B_eps p q (ξ q)⟫_ℂ :=
        (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM B_eps).mp
          ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff target_eps).mpr
            (paulsen_epsilon_nonneg Ψ hΨ hΛ_nonneg hΜ_nonneg X hM2' hε)) ξ
      have hentry (p q : Fin 2 × Fin k) :
          B_eps p q = B p q + (if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0) := by
        rcases p with ⟨i, p⟩; rcases q with ⟨j, q⟩
        change target_eps i j p q = target i j p q +
          (if (i, p) = (j, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
        have h1 : diagScalarCStarHom (A := H →L[ℂ] H) k ((ε : ℂ) • 1) p q =
            if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0 := by
          change ((ε : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) p q • (1 : H →L[ℂ] H) = _
          by_cases hpq : p = q <;> simp [hpq]
        fin_cases i <;> fin_cases j
        · change diagScalarCStarHom k (Λ + (ε : ℂ) • 1) p q = diagScalarCStarHom k Λ p q +
            (if ((0 : Fin 2), p) = (0, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
          rw [map_add, CStarMatrix.add_apply, h1]; simp
        · change CStarMatrix.ofMatrix (X.map Ψ) p q = CStarMatrix.ofMatrix (X.map Ψ) p q +
            (if ((0 : Fin 2), p) = (1, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0); simp
        · change (star (CStarMatrix.ofMatrix (X.map Ψ))) p q =
            (star (CStarMatrix.ofMatrix (X.map Ψ))) p q +
              (if ((1 : Fin 2), p) = (0, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0); simp
        · change diagScalarCStarHom k (Μ + (ε : ℂ) • 1) p q = diagScalarCStarHom k Μ p q +
            (if ((1 : Fin 2), p) = (1, q) then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)
          rw [map_add, CStarMatrix.add_apply, h1]; simp
      have hdiag (p : Fin 2 × Fin k) : (∑ q,
          ⟪ξ p, (B p q + (if p = q then (ε : ℂ) • (1 : H →L[ℂ] H) else 0)) (ξ q)⟫_ℂ) =
          (∑ q, ⟪ξ p, B p q (ξ q)⟫_ℂ) + (ε : ℂ) * (‖ξ p‖ ^ 2 : ℝ) := by
        simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
          (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp [inner_self_eq_norm_sq_to_K]
      simp_rw [hentry, hdiag, Finset.sum_add_distrib, ← Finset.mul_sum] at hpos'
      simpa [z, r, Complex.ofReal_sum] using hpos'
    have hz_im : z.im = 0 := by simpa using (Complex.le_def.mp (heps 1 zero_lt_one)).2.symm
    have hz_re : 0 ≤ z.re := by
      by_contra hlt; have hlt' : z.re < 0 := not_le.mp hlt
      have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hε_pos : 0 < (-z.re) / (2 * (r + 1)) := div_pos (neg_pos.mpr hlt') (by linarith)
      have hre := (Complex.le_def.mp (heps _ hε_pos)).1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at hre
      have : r / (r + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [div_mul_cancel₀ (-z.re) (show (2 * (r + 1) : ℝ) ≠ 0 by linarith)]
    exact Complex.le_def.mpr ⟨hz_re, hz_im.symm⟩
  let e₂ := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin 2)
  let paulsenMap' := e₂.toAlgEquiv.toLinearMap.comp paulsenMap
  have hpaulsen_cp' : PaperLib.Submodule.IsCompletelyPositiveOn S paulsenMap' := fun k M hM ↦ by
    rw [show M.map paulsenMap' = CStarMatrix.mapₙₐ e₂.toNonUnitalStarAlgHom (M.map paulsenMap)
      from by ext p q; rfl]
    exact map_nonneg (CStarMatrix.mapₙₐ e₂.toNonUnitalStarAlgHom) (hpaulsen_cp k M hM)
  obtain ⟨Φ', hΦ'_ext⟩ := PaperLib.Submodule.exists_cp_extension_hilbert S
    (paulsenSystem_isOperatorSystem A) paulsenMap' hpaulsen_cp'
  refine ⟨Φ', ?_, ?_, ?_⟩
  · let oneP : S := ⟨1, (paulsenSystem_isOperatorSystem A).one_mem⟩
    have hd0 : diag0 oneP = 1 := hsmul1 (by simpa [oneP] using (hdiag0 oneP).symm)
    have hd1 : diag1 oneP = 1 := hsmul1 (by simpa [oneP] using (hdiag1 oneP).symm)
    have hpm1 : paulsenMap oneP = 1 := by
      change CStarMatrix.twoByTwo (diag0 oneP • (1 : H →L[ℂ] H)) (Ψ (oneP.val 0 1))
        (star (Ψ (star (oneP.val 1 0)))) (diag1 oneP • (1 : H →L[ℂ] H)) = 1
      have h01 : oneP.val 0 1 = 0 := by simp [oneP]
      have h10 : star (oneP.val 1 0) = 0 := by simp [oneP]
      rw [hd0, hd1, h01, h10, one_smul, map_zero, star_zero, CStarMatrix.twoByTwo_one]
    change Φ' oneP = 1; rw [hΦ'_ext oneP]; change e₂ (paulsenMap oneP) = 1
    rw [hpm1, map_one]
  · intro h
    let E₁ : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 0 0 1
    let E₁P : S := ⟨E₁, ⟨⟨0, by simp [E₁]⟩, ⟨1, by simp [E₁]⟩⟩⟩
    have hd0 : diag0 E₁P = 0 := hsmul1 (by simpa [E₁P, E₁] using (hdiag0 E₁P).symm)
    have hd1 : diag1 E₁P = 1 := hsmul1 (by simpa [E₁P, E₁] using (hdiag1 E₁P).symm)
    have h01 : E₁P.val 0 1 = 0 := by simp [E₁P, E₁]
    have h10 : star (E₁P.val 1 0) = 0 := by simp [E₁P, E₁]
    have hE₁_val : Φ' E₁P = e₂ (CStarMatrix.twoByTwo 0 0 0 1) := by
      rw [hΦ'_ext E₁P]; change e₂ (paulsenMap E₁P) = e₂ (CStarMatrix.twoByTwo 0 0 0 1); congr 1
      change CStarMatrix.twoByTwo (diag0 E₁P • (1 : H →L[ℂ] H)) (Ψ (E₁P.val 0 1))
        (star (Ψ (star (E₁P.val 1 0)))) (diag1 E₁P • (1 : H →L[ℂ] H)) = _
      rw [hd0, hd1, h01, h10, zero_smul, one_smul, map_zero, star_zero]
    change Φ' E₁P (piLpTwoSingleCLM 1 h) = piLpTwoSingleCLM 1 h
    rw [hE₁_val]
    ext i; fin_cases i <;>
      simp [e₂, PaperLib.CStarMatrix.blockCLMStarAlgEquiv_apply, piLpTwoSingleCLM,
        ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]
  · intro a h
    let Xa : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 a 0 0
    let XaP : S := ⟨Xa, ⟨⟨0, by simp [Xa]⟩, ⟨0, by simp [Xa]⟩⟩⟩
    have hd0 : diag0 XaP = 0 := hsmul1 (by simpa [XaP, Xa] using (hdiag0 XaP).symm)
    have hd1 : diag1 XaP = 0 := hsmul1 (by simpa [XaP, Xa] using (hdiag1 XaP).symm)
    have h01 : XaP.val 0 1 = a := by simp [XaP, Xa]
    have h10 : star (XaP.val 1 0) = 0 := by simp [XaP, Xa]
    have hXa_val : Φ' XaP = e₂ (CStarMatrix.twoByTwo 0 (Ψ a) 0 0) := by
      rw [hΦ'_ext XaP]; change e₂ (paulsenMap XaP) = e₂ (CStarMatrix.twoByTwo 0 (Ψ a) 0 0); congr 1
      change CStarMatrix.twoByTwo (diag0 XaP • (1 : H →L[ℂ] H)) (Ψ (XaP.val 0 1))
        (star (Ψ (star (XaP.val 1 0)))) (diag1 XaP • (1 : H →L[ℂ] H)) = _
      rw [hd0, hd1, h01, h10, zero_smul, map_zero, star_zero]
    change (Φ' XaP (piLpTwoSingleCLM 1 h)) 0 = Ψ a h
    rw [hXa_val]
    simp [e₂, PaperLib.CStarMatrix.blockCLMStarAlgEquiv_apply, piLpTwoSingleCLM,
      ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]

/-- **Paulsen's dilation theorem** (complete contraction form): for every nontrivial unital
complex C⋆-algebra $A$ and every complete contraction $\Psi : A \to B(H)$, there exist a complex
Hilbert space $\mathcal{K}$, a unital $\star$-representation $\pi : A \to B(\mathcal{K})$, and
two linear isometries $V_1, V_2 : H \to \mathcal{K}$ such that
$\Psi(a) = V_1^\dagger \pi(a) V_2$ for all $a \in A$. -/
theorem ContinuousLinearMap.IsCompleteContraction.exists_paulsenDilation
    {A : Type u} {H : Type v} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ψ : A →L[ℂ] (H →L[ℂ] H)} (hΨ : Ψ.IsCompleteContraction ℂ) :
    Nonempty (CStarAlgebra.PaulsenDilation.{max u v} Ψ.toLinearMap) := by
  obtain ⟨Φ', hΦ'1, hE₁_ι₁, hXa_corner⟩ := exists_paulsen_ucp_extension Ψ hΨ
  let D := Φ'.stinespringDilation
  have hV_iso : Isometry D.op := (D.isometry_op_iff).mpr hΦ'1
  let ι₀ := piLpTwoSingleCLM (H := H) 0
  let ι₁ := piLpTwoSingleCLM (H := H) 1
  let S₁₂ : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 1 0 0
  let E₁ : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 0 0 1
  have hS₁₂_mul : star S₁₂ * S₁₂ = E₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₁₂, E₁, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul]
  let V₁ : H →L[ℂ] D.Space := D.op.comp ι₀
  let V₂ : H →L[ℂ] D.Space := (D.rep S₁₂).comp (D.op.comp ι₁)
  have hV₂_iso : Isometry V₂ := by
    refine AddMonoidHomClass.isometry_of_norm V₂ fun h ↦ ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    apply Complex.ofReal_injective
    have hadj_mul : (D.rep S₁₂).adjoint (D.rep S₁₂ (D.op (ι₁ h))) =
        D.rep E₁ (D.op (ι₁ h)) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← hS₁₂_mul, map_mul]; rfl
    calc ((‖V₂ h‖ ^ 2 : ℝ) : ℂ) = ⟪V₂ h, V₂ h⟫_ℂ := by simp
      _ = ⟪D.rep S₁₂ (D.op (ι₁ h)), D.rep S₁₂ (D.op (ι₁ h))⟫_ℂ := rfl
      _ = ⟪D.op (ι₁ h), (D.rep S₁₂).adjoint (D.rep S₁₂ (D.op (ι₁ h)))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪D.op (ι₁ h), D.rep E₁ (D.op (ι₁ h))⟫_ℂ := by rw [hadj_mul]
      _ = ⟪ι₁ h, D.op.adjoint (D.rep E₁ (D.op (ι₁ h)))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪ι₁ h, Φ' E₁ (ι₁ h)⟫_ℂ := by
          rw [D.op_adjoint_apply_rep_op]; rfl
      _ = ⟪ι₁ h, ι₁ h⟫_ℂ := by rw [hE₁_ι₁]
      _ = ((‖ι₁ h‖ ^ 2 : ℝ) : ℂ) := by simp
      _ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
          rw [(piLpTwoSingleCLM_isometry (H := H) 1).norm_map_of_map_zero (map_zero ι₁)]
  let π : A →⋆ₐ[ℂ] (D.Space →L[ℂ] D.Space) := D.rep.comp (diagTwoStarAlgHom A)
  refine ⟨{
    Space := D.Space
    rep := π
    op₁ := V₁
    op₂ := V₂
    isometry_op₁ := hV_iso.comp (piLpTwoSingleCLM_isometry (H := H) 0)
    isometry_op₂ := hV₂_iso
    compress_eq := fun a ↦ ?_
  }⟩
  ext h
  refine ext_inner_left ℂ fun g ↦ ?_
  let Xa : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 a 0 0
  have hdiag_S₁₂ : diagTwoStarAlgHom A a * S₁₂ = Xa := by
    simp [diagTwoStarAlgHom, S₁₂, Xa, CStarMatrix.twoByTwo_mul]
  calc ⟪g, (V₁.adjoint.comp ((π a).comp V₂)) h⟫_ℂ
      = ⟪V₁ g, π a (V₂ h)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪D.op (ι₀ g), D.rep (diagTwoStarAlgHom A a * S₁₂) (D.op (ι₁ h))⟫_ℂ := by
        simp [V₁, V₂, π, map_mul]
    _ = ⟪D.op (ι₀ g), D.rep Xa (D.op (ι₁ h))⟫_ℂ := by rw [hdiag_S₁₂]
    _ = ⟪ι₀ g, D.op.adjoint (D.rep Xa (D.op (ι₁ h)))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ι₀ g, Φ' Xa (ι₁ h)⟫_ℂ := by
        rw [D.op_adjoint_apply_rep_op]; rfl
    _ = ⟪g, (Φ' Xa (ι₁ h)) 0⟫_ℂ := by
        simp [ι₀, piLpTwoSingleCLM, PiLp.inner_apply, Fin.sum_univ_two]
    _ = ⟪g, Ψ a h⟫_ℂ := by rw [hXa_corner a h]

/-- **Paulsen's dilation theorem** (unit-ball completely bounded form): every completely bounded
map $\Psi : A \to B(H)$ with $\|\Psi\|_{\mathrm{cb}} \le 1$ on a nontrivial unital C⋆-algebra
$A$ admits a Paulsen dilation $(\mathcal{K}, \pi, V_1, V_2)$. -/
theorem CompletelyBoundedMap.exists_paulsenDilation_of_norm_le_one
    {A : Type u} {H : Type v} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H)) (hΨ : ‖Ψ‖ ≤ 1) :
    Nonempty (CStarAlgebra.PaulsenDilation.{max u v} Ψ.toContinuousLinearMap.toLinearMap) := by
  have hcc : Ψ.toContinuousLinearMap.IsCompleteContraction ℂ :=
    (ContinuousLinearMap.isCompleteContraction_iff _).mpr <| by
      rw [← Ψ.ofReal_norm_eq_ecbNorm]
      exact ENNReal.ofReal_le_one.mpr hΨ
  exact hcc.exists_paulsenDilation

/-- **Paulsen's dilation theorem** (unit-norm form): every completely bounded map
$\Psi : A \to B(H)$ with $\|\Psi\|_{\mathrm{cb}} = 1$ on a nontrivial unital C⋆-algebra $A$ admits
a Paulsen dilation $(\mathcal{K}, \pi, V_1, V_2)$. -/
theorem CompletelyBoundedMap.exists_paulsenDilation_of_norm_eq_one
    {A : Type u} {H : Type v} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H)) (hΨ : ‖Ψ‖ = 1) :
    Nonempty (CStarAlgebra.PaulsenDilation.{max u v} Ψ.toContinuousLinearMap.toLinearMap) :=
  Ψ.exists_paulsenDilation_of_norm_le_one hΨ.le

/-- **Paulsen's dilation theorem** (general scaled form): for every completely bounded map
$\Psi : A \to B(H)$ on a nontrivial unital C⋆-algebra $A$, there exist a complex Hilbert space
$\mathcal{K}$, a unital $\star$-representation $\pi : A \to B(\mathcal{K})$, and linear
isometries $V_1, V_2 : H \to \mathcal{K}$ such that
$\Psi(a) = \|\Psi\|_{\mathrm{cb}}\, V_1^\dagger \pi(a) V_2$ for all $a \in A$. -/
theorem CompletelyBoundedMap.exists_paulsenDilation
    {A : Type u} {H : Type v} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H)) :
    ∃ (K : Type max u v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V₁ V₂ : H →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧
        ∀ a : A, Ψ a = ‖Ψ‖ • (V₁.adjoint.comp ((π a).comp V₂)) := by
  by_cases h0 : ‖Ψ‖ = 0
  · have hΨ0 : Ψ = 0 := norm_eq_zero.mp h0
    obtain ⟨D⟩ := (0 : CompletelyBoundedMap ℂ A (H →L[ℂ] H)).exists_paulsenDilation_of_norm_le_one
      (by simp)
    refine ⟨D.Space, D.instNormedAddCommGroup, D.instInnerProductSpace, D.instCompleteSpace,
      D.rep, D.op₁, D.op₂, D.isometry_op₁, D.isometry_op₂, fun a ↦ ?_⟩
    simp [hΨ0]
  · have hpos : 0 < ‖Ψ‖ := lt_of_le_of_ne (norm_nonneg Ψ) (Ne.symm h0)
    let Ψ₁ : CompletelyBoundedMap ℂ A (H →L[ℂ] H) := (‖Ψ‖⁻¹ : ℂ) • Ψ
    have hΨ₁_norm : ‖Ψ₁‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ h0]
    obtain ⟨D⟩ := Ψ₁.exists_paulsenDilation_of_norm_le_one hΨ₁_norm
    refine ⟨D.Space, D.instNormedAddCommGroup, D.instInnerProductSpace, D.instCompleteSpace,
      D.rep, D.op₁, D.op₂, D.isometry_op₁, D.isometry_op₂, fun a ↦ ?_⟩
    have hcomp : D.op₁.adjoint.comp ((D.rep a).comp D.op₂) =
        (‖Ψ‖⁻¹ : ℂ) • Ψ.toContinuousLinearMap a := D.compress_eq a
    have hscale : (‖Ψ‖ : ℂ) • ((‖Ψ‖⁻¹ : ℂ) • Ψ.toContinuousLinearMap a) = Ψ a := by
      rw [smul_smul, show (‖Ψ‖ : ℂ) * (‖Ψ‖⁻¹ : ℂ) = 1 by exact_mod_cast mul_inv_cancel₀ h0,
        one_smul]
      rfl
    rw [hcomp]
    exact hscale.symm

end Existence

section Witness

/-- Concrete separation witness on $H = \mathbb{C}^2$: the scalar multiple map
$\Psi(z) = z \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is a complete contraction on
$\mathbb{C}$ admitting a two-isometry Paulsen dilation, whereas no single-isometry Stinespring
dilation $V^\dagger \pi(z) V = \Psi(z)$ exists because $\Psi(1)$ is not self-adjoint. -/
theorem CStarAlgebra.exists_paulsenDilation_not_stinespringDilation_fin_two :
    let H := PiLp 2 (fun _ : Fin 2 ↦ ℂ)
    let M : Matrix (Fin 2) (Fin 2) (ℂ →L[ℂ] ℂ) :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then ContinuousLinearMap.id ℂ ℂ else 0
    let S : H →L[ℂ] H := ContinuousLinearMap.blockCLM M
    let Ψ : ℂ →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S
    Ψ.IsCompleteContraction ℂ ∧
      Nonempty (CStarAlgebra.PaulsenDilation.{0} Ψ.toLinearMap) ∧
      IsEmpty (CStarAlgebra.StinespringDilation.{0} Ψ.toLinearMap) := by
  intro H M S Ψ
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound S zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (ContinuousLinearMap.blockCLM M x) 0 = x 1 := by
      rw [ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]
      simp [M]
    have h1 : (ContinuousLinearMap.blockCLM M x) 1 = 0 := by
      rw [ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]
      simp [M]
    change ‖(ContinuousLinearMap.blockCLM M x) 0‖ ^ 2 +
      ‖(ContinuousLinearMap.blockCLM M x) 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
    rw [h0, h1]
    simp
  have hΨ_cc : Ψ.IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
    intro m n X
    let Y : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := Matrix.of fun i j ↦ if i = j then S else 0
    have hmap : X.map Ψ = Matrix.opSMulLeft X Y := by
      ext i j
      simp only [Matrix.map_apply, Ψ, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, Matrix.opSMulLeft_apply, Y, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp only [hk, ↓reduceIte]; ext x; simp)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hY_norm : ‖(CStarMatrix.ofMatrix Y : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))‖ ≤ 1 :=
      (CStarMatrix.norm_ofMatrix_diag_const_le n S).trans hS_norm
    rw [hmap, CStarAlgebra.cstar_matrixNorm_eq m n (Matrix.opSMulLeft X Y)]
    calc ‖(CStarMatrix.ofMatrix (Matrix.opSMulLeft X Y) :
            CStarMatrix (Fin m) (Fin n) (H →L[ℂ] H))‖
        ≤ Matrix.l2OpNorm X *
            ‖(CStarMatrix.ofMatrix Y : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))‖ :=
          CStarMatrix.norm_ofMatrix_opSMulLeft_le X Y
      _ ≤ Matrix.l2OpNorm X * 1 :=
          mul_le_mul_of_nonneg_left hY_norm (Matrix.l2OpNorm_nonneg X)
      _ = Matrix.l2OpNorm X := mul_one _
      _ = OperatorSpace.matrixNorm ℂ m n X := rfl
  refine ⟨hΨ_cc, ContinuousLinearMap.IsCompleteContraction.exists_paulsenDilation hΨ_cc,
    ⟨fun D ↦ ?_⟩⟩
  have hS_sa : S = star S := by
    have h1 := D.map_star_eq (1 : ℂ)
    simpa [Ψ] using h1
  let e₀ : PiLp 2 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 2 (Pi.single 0 (1 : ℂ))
  let e₁ : PiLp 2 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 2 (Pi.single 1 (1 : ℂ))
  have hSe₁ : ContinuousLinearMap.blockCLM M e₁ = e₀ := by
    ext i
    rw [ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [M, e₀, e₁]
  have hSe₀ : ContinuousLinearMap.blockCLM M e₀ = 0 := by
    ext i
    rw [ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [M, e₀]
  have hinner1 : ⟪e₀, S e₁⟫_ℂ = 1 := by
    change ⟪e₀, ContinuousLinearMap.blockCLM M e₁⟫_ℂ = 1
    rw [hSe₁, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hinner0 : ⟪e₀, (star S) e₁⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪ContinuousLinearMap.blockCLM M e₀, e₁⟫_ℂ = 0
    rw [hSe₀, inner_zero_left]
  rw [← hS_sa, hinner1] at hinner0
  exact one_ne_zero hinner0

end Witness
