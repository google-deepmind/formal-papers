/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.DeformationTheory.CotangentCohomology

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic

/-!
# Simple Plane Curve Singularities ($A_k$), Cotangent Spaces, and Singularity Profiles

Commutative-algebraic and numerical theory of standard plane curve singularities of type $A_k$
($y^2 - x^{k+1} = 0$, $k \ge 0$) in $R[x, y]$ and $R\llbracket x, y \rrbracket$: weighted
homogeneity, regularity, Jacobian/Tjurina ideals $(x^k, y)$, explicit `Fin k` monomial bases,
$\mu(A_k) = \tau(A_k) = \dim_K T^1 = k$, unobstructedness $T^2 = 0$, the Milnor--Jung identity
$\mu + r = 2\delta + 1$, finite $A_k$-singularity profiles `d : ℕ →₀ ℕ`, and concrete
`[Nontrivial]` witnesses over $\mathbb{Q}$.

## Main declarations
- `MvPolynomial.aSingularity`, `isWeightedHomogeneous_aSingularity`, `isRegular_aSingularity`,
  `jacobianIdeal_aSingularity`, `tjurinaIdeal_aSingularity_eq_jacobianIdeal`,
  `aSingularityMilnorEquivTjurina`, `aSingularityMilnorBasis`, `aSingularityTjurinaBasis`,
  `milnorNumber_aSingularity`, `tjurinaNumber_aSingularity`,
  `finrank_tjurinaAlgebra_aSingularity`, `aSingularityCotangentT1EquivTjurina`,
  `length_intrinsicCotangentT1_aSingularity`, `finrank_intrinsicCotangentT1_aSingularity`,
  `subsingleton_presentationT2_aSingularity`.
- `MvPowerSeries.aSingularity`, `coe_aSingularity`, `jacobianIdeal_aSingularity`,
  `tjurinaIdeal_aSingularity_eq_jacobianIdeal`, `aSingularityMilnorEquivTjurina`,
  `aSingularityMilnorBasis`, `aSingularityTjurinaBasis`, `milnorNumber_aSingularity`,
  `tjurinaNumber_aSingularity`.
- `RingTheory.aSingularityDelta`, `aSingularityBranches`, `aSingularityEquisingularExcess`,
  `milnor_jung_aSingularity`, `aSingularityDelta_add_equisingularExcess`,
  `aSingularityDelta_eq_self_iff`.
- `RingTheory.IsASingularityProfile`, `aProfileTjurina`, `aProfileDelta`,
  `aProfileEquisingularExcess`, `aProfileCount`, `aProfileOddCount`, `aProfileEvenCount`,
  `aProfileDelta_add_equisingularExcess`, `aProfileDelta_le_aProfileTjurina`,
  `aProfileDelta_eq_aProfileTjurina_iff`, `two_mul_aProfileDelta_eq`,
  `aSingularity_node_witness`, `aSingularity_cusp_witness`, `aSingularity_tacnode_witness`,
  `aSingularity_smooth_witness`, `exists_aSingularityProfile_witnesses`.
-/

public section

open scoped PaperLib.Exal

section SharedPrivateHelpers
private noncomputable def milnorEquivOfJacobianIdealEq {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} {f g : A}
    (h : RingTheory.jacobianIdeal D f = RingTheory.jacobianIdeal D g) :
    RingTheory.MilnorAlgebra D f ≃ₐ[k] RingTheory.MilnorAlgebra D g :=
  AlgEquiv.ofAlgHom
    (RingTheory.liftMilnor D f (RingTheory.mkMilnor D g) fun i ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr (h ▸ RingTheory.derivation_mem_jacobianIdeal D f i))
    (RingTheory.liftMilnor D g (RingTheory.mkMilnor D f) fun i ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr
        (h.symm ▸ RingTheory.derivation_mem_jacobianIdeal D g i))
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun _ ↦ by simp))

private lemma milnorEquivOfJacobianIdealEq_symm_mkMilnor {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} {f g : A}
    (h : RingTheory.jacobianIdeal D f = RingTheory.jacobianIdeal D g) (a : A) :
    (milnorEquivOfJacobianIdealEq h).symm (RingTheory.mkMilnor D g a) =
      RingTheory.mkMilnor D f a := by simp [milnorEquivOfJacobianIdealEq]

private def finEquivBox (k : ℕ) :
    Fin k ≃ (∀ i : Fin 2, Fin ((![k + 1, 2] : Fin 2 → ℕ) i - 1)) where
  toFun j i := match i with | ⟨0, _⟩ => j | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩
  invFun m := m 0
  left_inv _ := rfl
  right_inv m := funext fun i ↦ match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => Fin.ext (Nat.lt_one_iff.mp (m 1).isLt).symm

private lemma finEquivBox_zero (k : ℕ) (j : Fin k) : finEquivBox k j 0 = j := rfl

private lemma finEquivBox_one (k : ℕ) (j : Fin k) : (finEquivBox k j 1 : ℕ) = 0 := rfl

private lemma bpExponents_ne_zero {K : Type*} [Field K] {k : ℕ} (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (i : Fin 2) :
    (((![k + 1, 2] : Fin 2 → ℕ) i : ℕ) : K) ≠ 0 := by
  fin_cases i <;> [exact hk; simpa using h2]

private lemma euler_aSingularity_gen {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {D : Fin 2 → Derivation K A A} {x y f : A} {k : ℕ} (hf : f = y ^ 2 - x ^ (k + 1))
    (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0)
    (hDx : D 0 f = -(algebraMap K A ((k + 1 : ℕ) : K) * x ^ k))
    (hDy : D 1 f = algebraMap K A (2 : K) * y) :
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![algebraMap K A ((k + 1 : ℕ) : K)⁻¹ * x,
        algebraMap K A (2 : K)⁻¹ * y] : Fin 2 → A) i * D i f = 1 * f := by
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hDx, hDy, hf, one_mul]
  have h0 : (algebraMap K A ((k + 1 : ℕ) : K)⁻¹ * x) *
      -(algebraMap K A ((k + 1 : ℕ) : K) * x ^ k) = -(x ^ (k + 1)) := by
    rw [mul_neg, mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hk]; simp [pow_succ']
  have h1 : (algebraMap K A (2 : K)⁻¹ * y) * (algebraMap K A (2 : K) * y) = y ^ 2 := by
    rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul, sq]
  rw [h0, h1, neg_add_eq_sub]

private lemma jacobianIdeal_aSingularity_gen {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {D : Fin 2 → Derivation K A A} {x y f : A} {k : ℕ} (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (hDx : D 0 f = -(algebraMap K A ((k + 1 : ℕ) : K) * x ^ k))
    (hDy : D 1 f = algebraMap K A (2 : K) * y) :
    RingTheory.jacobianIdeal D f = Ideal.span {x ^ k, y} := by
  refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_) (Ideal.span_le.mpr ?_)
  · fin_cases i
    · change D 0 f ∈ _; rw [hDx]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · change D 1 f ∈ _; rw [hDy]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rintro p (hp | hp)
    · rw [hp]; have hm := RingTheory.derivation_mem_jacobianIdeal D f 0; rw [hDx] at hm
      have h := Ideal.mul_mem_left _ (-algebraMap K A ((k + 1 : ℕ) : K)⁻¹) hm
      rwa [neg_mul_neg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul] at h
    · rw [hp]; have hm := RingTheory.derivation_mem_jacobianIdeal D f 1; rw [hDy] at hm
      have h := Ideal.mul_mem_left _ (algebraMap K A (2 : K)⁻¹) hm
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at h

private lemma span_pair_eq_range_aSingularity {A : Type*} [CommRing A] (v : Fin 2 → A) (k : ℕ) :
    Ideal.span ({v 0 ^ k, v 1} : Set A) =
      Ideal.span (Set.range fun i : Fin 2 ↦ v i ^ ((![k + 1, 2] : Fin 2 → ℕ) i - 1)) := by
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun | .inl h => ⟨0, by simp [h]⟩ | .inr h => ⟨1, by simp [h]⟩, ?_⟩
  rintro ⟨i, hi⟩; fin_cases i <;> [left; right] <;> simpa using hi.symm

private lemma length_eq_of_finBasis {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {k : ℕ} (b : Module.Basis (Fin k) K M) : Module.length K M = k := by
  rw [b.repr.length_eq, Module.length_finsupp, Module.length_eq_one, mul_one,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private lemma finrank_eq_of_finBasis {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {k : ℕ} (b : Module.Basis (Fin k) K M) : Module.finrank K M = k := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private lemma finsupp_sum_mono {f : ℕ → ℕ → ℕ} (hfmono : ∀ k, Monotone (f k))
    {d₁ d₂ : ℕ →₀ ℕ} (h : d₁ ≤ d₂) : d₁.sum f ≤ d₂.sum f := by
  dsimp only [Finsupp.sum]
  exact (Finset.sum_le_sum_of_subset (Finsupp.support_mono h)).trans
    (Finset.sum_le_sum fun k _ ↦ hfmono k (h k))
end SharedPrivateHelpers

/-! ### 1. Standard $A_k$ plane curve singularities in `MvPolynomial (Fin 2) R` -/

namespace MvPolynomial
section ASingularityCommRing
variable {R : Type*} [CommRing R]
/-- The standard $A_k$ plane curve singularity polynomial $y^2 - x^{k+1} \in R[x, y]$
(with $x = X_0$ and $y = X_1$). -/
noncomputable def aSingularity (k : ℕ) : MvPolynomial (Fin 2) R := X 1 ^ 2 - X 0 ^ (k + 1)

/-- Definitional unfolding of `MvPolynomial.aSingularity`. -/
theorem aSingularity_def (k : ℕ) :
    (aSingularity k : MvPolynomial (Fin 2) R) = X 1 ^ 2 - X 0 ^ (k + 1) := by rfl

/-- The $x$-partial derivative of `MvPolynomial.aSingularity k` is $-(k + 1) x^k$. -/
@[simp, grind =] theorem pderiv_aSingularity_zero (k : ℕ) :
    pderiv (0 : Fin 2) (aSingularity k : MvPolynomial (Fin 2) R) =
      -(C ((k + 1 : ℕ) : R) * X 0 ^ k) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [aSingularity_def, map_sub, pderiv_pow, pderiv_X_of_ne h10, mul_zero, zero_sub, pderiv_pow,
    pderiv_X_self, mul_one, Nat.add_sub_cancel, C_eq_natCast]

/-- The $y$-partial derivative of `MvPolynomial.aSingularity k` is $2y$. -/
@[simp, grind =] theorem pderiv_aSingularity_one (k : ℕ) :
    pderiv (1 : Fin 2) (aSingularity k : MvPolynomial (Fin 2) R) = C (2 : R) * X 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [aSingularity_def, map_sub, pderiv_pow, pderiv_X_self, mul_one, pderiv_pow,
    pderiv_X_of_ne h01, mul_zero, sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    ← C_eq_natCast, Nat.cast_ofNat]

/-- The $A_k$ polynomial $y^2 - x^{k+1}$ is weighted homogeneous of weights $(2, k + 1)$ and
weighted degree $2(k + 1)$. -/
theorem isWeightedHomogeneous_aSingularity (k : ℕ) :
    (aSingularity k : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, k + 1] (2 * (k + 1)) := by
  rw [aSingularity_def]
  exact IsWeightedHomogeneous.sub
    (by simpa [mul_comm] using (isWeightedHomogeneous_X R ![2, k + 1] 1).pow 2)
    (by simpa [mul_comm] using (isWeightedHomogeneous_X R ![2, k + 1] 0).pow (k + 1))

/-- Over any commutative ring $R$, $y^2 - x^{k+1}$ is a regular element (nonzerodivisor) in
$R[x, y]$. -/
theorem isRegular_aSingularity (k : ℕ) : IsRegular (aSingularity k : MvPolynomial (Fin 2) R) := by
  let e : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 1) R) :=
    (renameEquiv R (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv R 1)
  have he : e (aSingularity k) =
      Polynomial.X ^ 2 - Polynomial.C ((X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ (k + 1)) := by
    rw [aSingularity_def, map_sub, map_pow, map_pow, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      renameEquiv_apply, renameEquiv_apply, rename_X, rename_X, Equiv.swap_apply_right,
      Equiv.swap_apply_left, finSuccEquiv_X_zero,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ, map_pow]
  have hreg : IsRegular (e (aSingularity k)) :=
    he ▸ (Polynomial.monic_X_pow_sub_C _ (by decide)).isRegular
  exact ⟨fun _ _ h ↦ e.injective (hreg.left (by simpa [map_mul] using congrArg e h)),
    fun _ _ h ↦ e.injective (hreg.right (by simpa [map_mul] using congrArg e h))⟩

/-- Over any commutative ring $R$, multiplication by $y^2 - x^{k+1}$ is injective on $R[x, y]$. -/
theorem isSMulRegular_aSingularity (k : ℕ) :
    IsSMulRegular (MvPolynomial (Fin 2) R) (aSingularity k : MvPolynomial (Fin 2) R) :=
  (isRegular_aSingularity k).left

/-- For $A_0$ ($y^2 - x$), the Jacobian ideal is the unit ideal over any commutative ring $R$. -/
theorem jacobianIdeal_aSingularity_zero :
    jacobianIdeal (aSingularity 0 : MvPolynomial (Fin 2) R) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h := RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := R))
    (aSingularity 0) (0 : Fin 2)
  rw [pderiv_aSingularity_zero, pow_zero, mul_one] at h; simpa using Submodule.neg_mem _ h

/-- For $A_0$ ($y^2 - x$), the Tjurina ideal is the unit ideal over any commutative ring $R$. -/
theorem tjurinaIdeal_aSingularity_zero :
    tjurinaIdeal (aSingularity 0 : MvPolynomial (Fin 2) R) = ⊤ :=
  top_le_iff.mp
    (jacobianIdeal_aSingularity_zero.ge.trans (RingTheory.jacobianIdeal_le_tjurinaIdeal _ _))

/-- Canonical $R$-linear isomorphism $T^1((R[x, y]/(y^2 - x^{k+1})) / R) \simeq_R
T_\partial(y^2 - x^{k+1})$. -/
noncomputable def aSingularityCotangentT1EquivTjurina (k : ℕ) :
    Algebra.IntrinsicCotangentT1 R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {(aSingularity k : MvPolynomial (Fin 2) R)}) ≃ₗ[R]
      TjurinaAlgebra (aSingularity k : MvPolynomial (Fin 2) R) :=
  hypersurfaceCotangentT1EquivTjurinaScalars (isRegular_aSingularity k)

/-- Definitional unfolding of `aSingularityCotangentT1EquivTjurina`. -/
theorem aSingularityCotangentT1EquivTjurina_def (k : ℕ) :
    aSingularityCotangentT1EquivTjurina (R := R) k =
      hypersurfaceCotangentT1EquivTjurinaScalars (isRegular_aSingularity k) := by rfl

/-- Evaluation of `aSingularityCotangentT1EquivTjurina` via the hypersurface isomorphism. -/
@[simp, grind =] theorem aSingularityCotangentT1EquivTjurina_apply (k : ℕ)
    (x : Algebra.IntrinsicCotangentT1 R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {(aSingularity k : MvPolynomial (Fin 2) R)})) :
    aSingularityCotangentT1EquivTjurina (R := R) k x =
      hypersurfaceCotangentT1EquivTjurina (isRegular_aSingularity k) x :=
  hypersurfaceCotangentT1EquivTjurinaScalars_apply (isRegular_aSingularity k) x

/-- Evaluation of the inverse of `aSingularityCotangentT1EquivTjurina`. -/
@[simp, grind =] theorem aSingularityCotangentT1EquivTjurina_symm_apply (k : ℕ)
    (z : TjurinaAlgebra (aSingularity k : MvPolynomial (Fin 2) R)) :
    (aSingularityCotangentT1EquivTjurina (R := R) k).symm z =
      (hypersurfaceCotangentT1EquivTjurina (isRegular_aSingularity k)).symm z :=
  hypersurfaceCotangentT1EquivTjurinaScalars_symm_apply (isRegular_aSingularity k) z

/-- **Unobstructedness of $A_k$ hypersurfaces**: for any commutative ring $R$, the intrinsic
presentation-model second cotangent module $T^2_{\pi, \rho}(B_k)$ of
$B_k = R[x, y]/(y^2 - x^{k+1})$ vanishes. -/
theorem subsingleton_presentationT2_aSingularity (k : ℕ) :
    Subsingleton (Algebra.PresentationT2
      (Algebra.spanSingletonPresentation (aSingularity k : MvPolynomial (Fin 2) R))
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {(aSingularity k : MvPolynomial (Fin 2) R)})) :=
  Algebra.subsingleton_presentationT2_span_singleton_of_isSMulRegular
    (isSMulRegular_aSingularity k) _

/-- For smooth $A_0$ ($y^2 - x$), the polynomial Milnor algebra, Tjurina algebra, and intrinsic
first cotangent module all vanish over any commutative ring $R$. -/
theorem subsingleton_aSingularity_zero :
    Subsingleton (MilnorAlgebra (aSingularity 0 : MvPolynomial (Fin 2) R)) ∧
    Subsingleton (TjurinaAlgebra (aSingularity 0 : MvPolynomial (Fin 2) R)) ∧
    Subsingleton (Algebra.IntrinsicCotangentT1 R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {(aSingularity 0 : MvPolynomial (Fin 2) R)})) := by
  have hM : Subsingleton (MilnorAlgebra (aSingularity 0 : MvPolynomial (Fin 2) R)) :=
    ⟨fun x y ↦ by
      obtain ⟨p, rfl⟩ := RingTheory.mkMilnor_surjective _ _ x
      obtain ⟨q, rfl⟩ := RingTheory.mkMilnor_surjective _ _ y
      have h0 (r : MvPolynomial (Fin 2) R) : mkMilnor (aSingularity 0) r = 0 := by
        rw [RingTheory.mkMilnor_eq_zero_iff]
        change r ∈ jacobianIdeal (aSingularity 0 : MvPolynomial (Fin 2) R)
        rw [jacobianIdeal_aSingularity_zero]; trivial
      exact (h0 p).trans (h0 q).symm⟩
  have hT : Subsingleton (TjurinaAlgebra (aSingularity 0 : MvPolynomial (Fin 2) R)) :=
    (RingTheory.milnorToTjurina_surjective _ _).subsingleton
  exact ⟨hM, hT,
    (aSingularityCotangentT1EquivTjurina (R := R) 0).injective.subsingleton⟩
end ASingularityCommRing

section ASingularityField
variable {K : Type*} [Field K]
private lemma aSingularity_euler (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![algebraMap K (MvPolynomial (Fin 2) K) ((k + 1 : ℕ) : K)⁻¹ * X 0,
        algebraMap K _ (2 : K)⁻¹ * X 1] : Fin 2 → MvPolynomial (Fin 2) K) i *
        pderiv i (aSingularity k : MvPolynomial (Fin 2) K) = 1 * aSingularity k :=
  euler_aSingularity_gen (aSingularity_def k) h2 hk
    (by rw [pderiv_aSingularity_zero, algebraMap_eq])
    (by rw [pderiv_aSingularity_one, algebraMap_eq])

/-- If `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`, $J(y^2 - x^{k+1}) = (x^k, y)$ in $K[x, y]$. -/
theorem jacobianIdeal_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    jacobianIdeal (aSingularity k : MvPolynomial (Fin 2) K) = Ideal.span {X 0 ^ k, X 1} :=
  jacobianIdeal_aSingularity_gen h2 hk
    (by rw [pderiv_aSingularity_zero, algebraMap_eq])
    (by rw [pderiv_aSingularity_one, algebraMap_eq])

/-- Euler membership in $K[x, y]$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem aSingularity_mem_jacobianIdeal (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    (aSingularity k : MvPolynomial (Fin 2) K) ∈ jacobianIdeal (aSingularity k) :=
  RingTheory.mem_jacobianIdeal_of_euler isUnit_one (aSingularity_euler k h2 hk)

/-- Tjurina and Jacobian ideals agree in $K[x, y]$ for `(2 : K) ≠ 0`, `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaIdeal_aSingularity_eq_jacobianIdeal (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaIdeal (aSingularity k : MvPolynomial (Fin 2) K) = jacobianIdeal (aSingularity k) :=
  RingTheory.tjurinaIdeal_eq_jacobianIdeal_of_euler isUnit_one (aSingularity_euler k h2 hk)

/-- Tjurina ideal is $(x^k, y)$ in $K[x, y]$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaIdeal_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaIdeal (aSingularity k : MvPolynomial (Fin 2) K) = Ideal.span {X 0 ^ k, X 1} := by
  rw [tjurinaIdeal_aSingularity_eq_jacobianIdeal k h2 hk, jacobianIdeal_aSingularity k h2 hk]

/-- Over $K$ with `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`,
$M_{\mathrm{poly}}(y^2 - x^{k+1}) \simeq_K T_{\mathrm{poly}}(y^2 - x^{k+1})$. -/
noncomputable def aSingularityMilnorEquivTjurina (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    MilnorAlgebra (aSingularity k : MvPolynomial (Fin 2) K) ≃ₐ[K]
      TjurinaAlgebra (aSingularity k : MvPolynomial (Fin 2) K) :=
  RingTheory.milnorEquivTjurinaOfEuler isUnit_one (aSingularity_euler k h2 hk)

/-- Forward action equals `milnorToTjurina` when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorEquivTjurina_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (x : MilnorAlgebra (aSingularity k : MvPolynomial (Fin 2) K)) :
    aSingularityMilnorEquivTjurina k h2 hk x = milnorToTjurina (aSingularity k) x :=
  RingTheory.milnorEquivTjurinaOfEuler_apply isUnit_one (aSingularity_euler k h2 hk) x

/-- Inverse action on `mkTjurina` when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorEquivTjurina_symm_mkTjurina (k : ℕ)
    (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) (p : MvPolynomial (Fin 2) K) :
    (aSingularityMilnorEquivTjurina k h2 hk).symm (mkTjurina (aSingularity k) p) =
      mkMilnor (aSingularity k) p :=
  RingTheory.milnorEquivTjurinaOfEuler_symm_mkTjurina isUnit_one (aSingularity_euler k h2 hk) p

private lemma jacobianIdeal_aSingularity_eq_brieskornPham (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    jacobianIdeal (aSingularity k : MvPolynomial (Fin 2) K) =
      jacobianIdeal (brieskornPham ![k + 1, 2] : MvPolynomial (Fin 2) K) := by
  rw [jacobianIdeal_aSingularity k h2 hk, jacobianIdeal_brieskornPham (bpExponents_ne_zero h2 hk)]
  exact span_pair_eq_range_aSingularity X k

/-- Explicit monomial basis $\{[x^i] : i < k\}$ of $M_{\mathrm{poly}}(A_k)$
when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
noncomputable def aSingularityMilnorBasis (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.Basis (Fin k) K (MilnorAlgebra (aSingularity k : MvPolynomial (Fin 2) K)) :=
  ((brieskornPhamMilnorBasis ![k + 1, 2] (bpExponents_ne_zero h2 hk)).map
    (milnorEquivOfJacobianIdealEq
      (jacobianIdeal_aSingularity_eq_brieskornPham (K := K) k h2 hk)).symm.toLinearEquiv).reindex
    (finEquivBox k).symm

/-- Polynomial Milnor basis at $i$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorBasis_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (i : Fin k) :
    aSingularityMilnorBasis k h2 hk i =
      mkMilnor (aSingularity k : MvPolynomial (Fin 2) K) (X 0 ^ (i : ℕ)) := by
  dsimp only [aSingularityMilnorBasis]
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    brieskornPhamMilnorBasis_apply, AlgEquiv.toLinearEquiv_apply,
    milnorEquivOfJacobianIdealEq_symm_mkMilnor, Fin.prod_univ_two, finEquivBox_zero,
    finEquivBox_one, pow_zero, mul_one]

/-- Explicit monomial basis $\{[x^i] : i < k\}$ of $T_{\mathrm{poly}}(A_k)$
when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
noncomputable def aSingularityTjurinaBasis (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.Basis (Fin k) K (TjurinaAlgebra (aSingularity k : MvPolynomial (Fin 2) K)) :=
  (aSingularityMilnorBasis k h2 hk).map (aSingularityMilnorEquivTjurina k h2 hk).toLinearEquiv

/-- Polynomial Tjurina basis at $i$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityTjurinaBasis_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (i : Fin k) :
    aSingularityTjurinaBasis k h2 hk i =
      mkTjurina (aSingularity k : MvPolynomial (Fin 2) K) (X 0 ^ (i : ℕ)) :=
  by simp [aSingularityTjurinaBasis]

/-- $\mu_{\mathrm{poly}}(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem milnorNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    milnorNumber (aSingularity k : MvPolynomial (Fin 2) K) = k :=
  by rw [milnorNumber_def]; exact length_eq_of_finBasis (aSingularityMilnorBasis k h2 hk)

/-- $\tau_{\mathrm{poly}}(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaNumber (aSingularity k : MvPolynomial (Fin 2) K) = k := by
  change RingTheory.tjurinaNumber _ _ = _
  rw [RingTheory.tjurinaNumber_def]; exact length_eq_of_finBasis (aSingularityTjurinaBasis k h2 hk)

/-- Finite polynomial Milnor number of $A_k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem hasFiniteMilnorNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    HasFiniteMilnorNumber (aSingularity k : MvPolynomial (Fin 2) K) :=
  by rw [hasFiniteMilnorNumber_def, milnorNumber_aSingularity k h2 hk]; exact ENat.natCast_lt_top k

/-- $\dim_K M_{\mathrm{poly}}(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem finrank_milnorAlgebra_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.finrank K (MilnorAlgebra (aSingularity k : MvPolynomial (Fin 2) K)) = k :=
  finrank_eq_of_finBasis (aSingularityMilnorBasis k h2 hk)

/-- $\dim_K T_{\mathrm{poly}}(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem finrank_tjurinaAlgebra_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.finrank K (TjurinaAlgebra (aSingularity k : MvPolynomial (Fin 2) K)) = k :=
  finrank_eq_of_finBasis (aSingularityTjurinaBasis k h2 hk)

/-- $\mathrm{length}_K T^1(B_k / K) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem length_intrinsicCotangentT1_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.length K (Algebra.IntrinsicCotangentT1 K
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {(aSingularity k : MvPolynomial (Fin 2) K)})) = k := by
  rw [length_intrinsicCotangentT1_hypersurface (isRegular_aSingularity k),
    tjurinaNumber_aSingularity k h2 hk]

/-- $\dim_K T^1(B_k / K) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem finrank_intrinsicCotangentT1_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.finrank K (Algebra.IntrinsicCotangentT1 K
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {(aSingularity k : MvPolynomial (Fin 2) K)})) = k := by
  rw [(aSingularityCotangentT1EquivTjurina (R := K) k).finrank_eq,
    finrank_tjurinaAlgebra_aSingularity k h2 hk]
end ASingularityField
end MvPolynomial

/-! ### 2. Formal power series $A_k$ singularities in `MvPowerSeries (Fin 2) R` -/

namespace MvPowerSeries
section ASingularityCommRing
variable {R : Type*} [CommRing R]
/-- The standard $A_k$ power series $y^2 - x^{k+1} \in R\llbracket x, y \rrbracket$. -/
noncomputable def aSingularity (k : ℕ) : MvPowerSeries (Fin 2) R := X 1 ^ 2 - X 0 ^ (k + 1)

/-- Definitional unfolding of `MvPowerSeries.aSingularity`. -/
theorem aSingularity_def (k : ℕ) :
    (aSingularity k : MvPowerSeries (Fin 2) R) = X 1 ^ 2 - X 0 ^ (k + 1) := by rfl

/-- Coercion of the polynomial `MvPolynomial.aSingularity k` to `MvPowerSeries (Fin 2) R`. -/
@[simp, norm_cast] theorem coe_aSingularity (k : ℕ) :
    ((MvPolynomial.aSingularity k : MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) =
      aSingularity k := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.aSingularity k) = aSingularity k
  rw [MvPolynomial.aSingularity_def, aSingularity_def, map_sub, map_pow, map_pow]; simp

/-- The $x$-partial derivative of `MvPowerSeries.aSingularity k` is $-(k + 1) x^k$. -/
@[simp, grind =] theorem pderiv_aSingularity_zero (k : ℕ) :
    pderiv (0 : Fin 2) (aSingularity k : MvPowerSeries (Fin 2) R) =
      -(C ((k + 1 : ℕ) : R) * X 0 ^ k) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [aSingularity_def, map_sub, pderiv_pow, pderiv_X_of_ne h10, mul_zero, zero_sub, pderiv_pow,
    pderiv_X_self, mul_one, Nat.add_sub_cancel, map_natCast]

/-- The $y$-partial derivative of `MvPowerSeries.aSingularity k` is $2y$. -/
@[simp, grind =] theorem pderiv_aSingularity_one (k : ℕ) :
    pderiv (1 : Fin 2) (aSingularity k : MvPowerSeries (Fin 2) R) = C (2 : R) * X 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [aSingularity_def, map_sub, pderiv_pow, pderiv_X_self, mul_one, pderiv_pow,
    pderiv_X_of_ne h01, mul_zero, sub_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    ← map_natCast C 2, Nat.cast_ofNat]
end ASingularityCommRing

section ASingularityField
variable {K : Type*} [Field K]
private lemma aSingularity_euler (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![algebraMap K (MvPowerSeries (Fin 2) K) ((k + 1 : ℕ) : K)⁻¹ * X 0,
        algebraMap K (MvPowerSeries (Fin 2) K) (2 : K)⁻¹ * X 1] :
        Fin 2 → MvPowerSeries (Fin 2) K) i *
        pderiv i (aSingularity k : MvPowerSeries (Fin 2) K) = 1 * aSingularity k :=
  euler_aSingularity_gen (aSingularity_def k) h2 hk
    (by rw [pderiv_aSingularity_zero, algebraMap_apply]; simp)
    (by rw [pderiv_aSingularity_one, algebraMap_apply]; simp)

/-- Formal Jacobian ideal $J(A_k) = (x^k, y)$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem jacobianIdeal_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    jacobianIdeal (aSingularity k : MvPowerSeries (Fin 2) K) = Ideal.span {X 0 ^ k, X 1} :=
  jacobianIdeal_aSingularity_gen h2 hk
    (by rw [pderiv_aSingularity_zero, algebraMap_apply]; simp)
    (by rw [pderiv_aSingularity_one, algebraMap_apply]; simp)

/-- Formal Euler membership when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem aSingularity_mem_jacobianIdeal (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    (aSingularity k : MvPowerSeries (Fin 2) K) ∈ jacobianIdeal (aSingularity k) :=
  RingTheory.mem_jacobianIdeal_of_euler isUnit_one (aSingularity_euler k h2 hk)

/-- Formal Tjurina and Jacobian ideals agree if `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaIdeal_aSingularity_eq_jacobianIdeal (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaIdeal (aSingularity k : MvPowerSeries (Fin 2) K) = jacobianIdeal (aSingularity k) :=
  RingTheory.tjurinaIdeal_eq_jacobianIdeal_of_euler isUnit_one (aSingularity_euler k h2 hk)

/-- Formal Tjurina ideal is $(x^k, y)$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaIdeal_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaIdeal (aSingularity k : MvPowerSeries (Fin 2) K) = Ideal.span {X 0 ^ k, X 1} := by
  rw [tjurinaIdeal_aSingularity_eq_jacobianIdeal k h2 hk, jacobianIdeal_aSingularity k h2 hk]

/-- Formal $M(A_k) \simeq_K T(A_k)$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
noncomputable def aSingularityMilnorEquivTjurina (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    MilnorAlgebra (aSingularity k : MvPowerSeries (Fin 2) K) ≃ₐ[K]
      TjurinaAlgebra (aSingularity k : MvPowerSeries (Fin 2) K) :=
  RingTheory.milnorEquivTjurinaOfEuler isUnit_one (aSingularity_euler k h2 hk)

/-- Forward action equals `milnorToTjurina` when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorEquivTjurina_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0)
    (x : MilnorAlgebra (aSingularity k : MvPowerSeries (Fin 2) K)) :
    aSingularityMilnorEquivTjurina k h2 hk x = milnorToTjurina (aSingularity k) x :=
  RingTheory.milnorEquivTjurinaOfEuler_apply isUnit_one (aSingularity_euler k h2 hk) x

/-- Inverse action on `mkTjurina` when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorEquivTjurina_symm_mkTjurina (k : ℕ)
    (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) (φ : MvPowerSeries (Fin 2) K) :
    (aSingularityMilnorEquivTjurina k h2 hk).symm (mkTjurina (aSingularity k) φ) =
      mkMilnor (aSingularity k) φ :=
  RingTheory.milnorEquivTjurinaOfEuler_symm_mkTjurina isUnit_one (aSingularity_euler k h2 hk) φ

private lemma jacobianIdeal_aSingularity_eq_brieskornPham (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    jacobianIdeal (aSingularity k : MvPowerSeries (Fin 2) K) =
      jacobianIdeal (brieskornPham ![k + 1, 2] : MvPowerSeries (Fin 2) K) := by
  rw [jacobianIdeal_aSingularity k h2 hk, jacobianIdeal_brieskornPham (bpExponents_ne_zero h2 hk)]
  exact span_pair_eq_range_aSingularity X k

/-- Monomial basis $\{[x^i] : i < k\}$ of $M(A_k)$ for `(2 : K) ≠ 0`, `((k + 1 : ℕ) : K) ≠ 0`. -/
noncomputable def aSingularityMilnorBasis (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.Basis (Fin k) K (MilnorAlgebra (aSingularity k : MvPowerSeries (Fin 2) K)) :=
  ((brieskornPhamMilnorBasis ![k + 1, 2] (bpExponents_ne_zero h2 hk)).map
    (milnorEquivOfJacobianIdealEq
      (jacobianIdeal_aSingularity_eq_brieskornPham (K := K) k h2 hk)).symm.toLinearEquiv).reindex
    (finEquivBox k).symm

/-- Formal Milnor basis at $i$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityMilnorBasis_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (i : Fin k) :
    aSingularityMilnorBasis k h2 hk i =
      mkMilnor (aSingularity k : MvPowerSeries (Fin 2) K) (X 0 ^ (i : ℕ)) := by
  dsimp only [aSingularityMilnorBasis]
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    brieskornPhamMilnorBasis_apply, AlgEquiv.toLinearEquiv_apply,
    milnorEquivOfJacobianIdealEq_symm_mkMilnor, Fin.prod_univ_two, finEquivBox_zero,
    finEquivBox_one, pow_zero, mul_one]

/-- Monomial basis $\{[x^i] : i < k\}$ of $T(A_k)$ for `(2 : K) ≠ 0`, `((k + 1 : ℕ) : K) ≠ 0`. -/
noncomputable def aSingularityTjurinaBasis (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.Basis (Fin k) K (TjurinaAlgebra (aSingularity k : MvPowerSeries (Fin 2) K)) :=
  (aSingularityMilnorBasis k h2 hk).map (aSingularityMilnorEquivTjurina k h2 hk).toLinearEquiv

/-- Formal Tjurina basis at $i$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
@[simp, grind =] theorem aSingularityTjurinaBasis_apply (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) (i : Fin k) :
    aSingularityTjurinaBasis k h2 hk i =
      mkTjurina (aSingularity k : MvPowerSeries (Fin 2) K) (X 0 ^ (i : ℕ)) :=
  by simp [aSingularityTjurinaBasis]

/-- Formal Milnor number $\mu(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem milnorNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    milnorNumber (aSingularity k : MvPowerSeries (Fin 2) K) = k :=
  by rw [milnorNumber_def]; exact length_eq_of_finBasis (aSingularityMilnorBasis k h2 hk)

/-- Formal Tjurina number $\tau(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem tjurinaNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0) (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    tjurinaNumber (aSingularity k : MvPowerSeries (Fin 2) K) = k := by
  change RingTheory.tjurinaNumber _ _ = _
  rw [RingTheory.tjurinaNumber_def]; exact length_eq_of_finBasis (aSingularityTjurinaBasis k h2 hk)

/-- Finite formal Milnor number of $A_k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem hasFiniteMilnorNumber_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    HasFiniteMilnorNumber (aSingularity k : MvPowerSeries (Fin 2) K) :=
  by rw [hasFiniteMilnorNumber_def, milnorNumber_aSingularity k h2 hk]; exact ENat.natCast_lt_top k

/-- Formal $\dim_K M(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem finrank_milnorAlgebra_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.finrank K (MilnorAlgebra (aSingularity k : MvPowerSeries (Fin 2) K)) = k :=
  finrank_eq_of_finBasis (aSingularityMilnorBasis k h2 hk)

/-- Formal $\dim_K T(A_k) = k$ when `(2 : K) ≠ 0` and `((k + 1 : ℕ) : K) ≠ 0`. -/
theorem finrank_tjurinaAlgebra_aSingularity (k : ℕ) (h2 : (2 : K) ≠ 0)
    (hk : ((k + 1 : ℕ) : K) ≠ 0) :
    Module.finrank K (TjurinaAlgebra (aSingularity k : MvPowerSeries (Fin 2) K)) = k :=
  finrank_eq_of_finBasis (aSingularityTjurinaBasis k h2 hk)
end ASingularityField
end MvPowerSeries

/-! ### 3. Numerical invariants of $A_k$-singularities and finite $A_k$-singularity profiles -/

namespace RingTheory
section ASingularityInvariants
/-- The delta invariant $\delta(A_k) = \lfloor (k + 1) / 2 \rfloor$ of an $A_k$ singularity. -/
def aSingularityDelta (k : ℕ) : ℕ := (k + 1) / 2

/-- Definitional unfolding of `aSingularityDelta`. -/
theorem aSingularityDelta_def (k : ℕ) : aSingularityDelta k = (k + 1) / 2 := by rfl

/-- The analytic branch count $r(A_k)$ ($1$ if $k$ is even, $2$ if $k$ is odd). -/
def aSingularityBranches (k : ℕ) : ℕ := if Even k then 1 else 2

/-- Definitional unfolding of `aSingularityBranches`. -/
theorem aSingularityBranches_def (k : ℕ) :
    aSingularityBranches k = if Even k then 1 else 2 := by rfl

/-- The equisingular excess $\tau(A_k) - \delta(A_k) = \lfloor k / 2 \rfloor$ of $A_k$. -/
def aSingularityEquisingularExcess (k : ℕ) : ℕ := k / 2

/-- Definitional unfolding of `aSingularityEquisingularExcess`. -/
theorem aSingularityEquisingularExcess_def (k : ℕ) :
    aSingularityEquisingularExcess k = k / 2 := by rfl

/-- Smooth points ($A_0$) have delta invariant $0$. -/
@[simp, grind =] theorem aSingularityDelta_zero : aSingularityDelta 0 = 0 := by rfl

/-- Ordinary nodes ($A_1$) have delta invariant $1$. -/
@[simp, grind =] theorem aSingularityDelta_one : aSingularityDelta 1 = 1 := by rfl

/-- Ordinary cusps ($A_2$) have delta invariant $1$. -/
@[simp, grind =] theorem aSingularityDelta_two : aSingularityDelta 2 = 1 := by rfl

/-- Simple tacnodes ($A_3$) have delta invariant $2$. -/
@[simp, grind =] theorem aSingularityDelta_three : aSingularityDelta 3 = 2 := by rfl

/-- Even-index singularities $A_{2m}$ have delta invariant $m$. -/
theorem aSingularityDelta_two_mul (m : ℕ) : aSingularityDelta (2 * m) = m :=
  by rw [aSingularityDelta_def]; omega

/-- Odd-index singularities $A_{2m + 1}$ have delta invariant $m + 1$. -/
theorem aSingularityDelta_two_mul_add_one (m : ℕ) : aSingularityDelta (2 * m + 1) = m + 1 :=
  by rw [aSingularityDelta_def]; omega

/-- For $A_{2m - 1}$ ($m \ge 1$), $\delta(A_{2m - 1}) = m$. -/
theorem aSingularityDelta_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    aSingularityDelta (2 * m - 1) = m := by rw [aSingularityDelta_def]; omega

/-- Smooth points ($A_0$) have $1$ analytic branch. -/
@[simp, grind =] theorem aSingularityBranches_zero : aSingularityBranches 0 = 1 := by
  rw [aSingularityBranches_def]; simp

/-- Ordinary nodes ($A_1$) have $2$ analytic branches. -/
@[simp, grind =] theorem aSingularityBranches_one : aSingularityBranches 1 = 2 := by
  rw [aSingularityBranches_def]; simp

/-- Ordinary cusps ($A_2$) are unibranch ($r = 1$). -/
@[simp, grind =] theorem aSingularityBranches_two : aSingularityBranches 2 = 1 := by
  rw [aSingularityBranches_def]; simp

/-- Simple tacnodes ($A_3$) have $2$ analytic branches. -/
@[simp, grind =] theorem aSingularityBranches_three : aSingularityBranches 3 = 2 := by
  rw [aSingularityBranches_def]; decide

/-- For even $k$, $A_k$ is unibranch ($r(A_k) = 1$). -/
theorem aSingularityBranches_of_even {k : ℕ} (hk : Even k) : aSingularityBranches k = 1 :=
  by rw [aSingularityBranches_def]; simp [hk]

/-- For odd $k$, $A_k$ has $2$ analytic branches ($r(A_k) = 2$). -/
theorem aSingularityBranches_of_odd {k : ℕ} (hk : Odd k) : aSingularityBranches k = 2 :=
  by rw [aSingularityBranches_def]; simp [Nat.not_even_iff_odd.mpr hk]

/-- Even-index singularities $A_{2m}$ have $1$ analytic branch. -/
theorem aSingularityBranches_two_mul (m : ℕ) : aSingularityBranches (2 * m) = 1 :=
  aSingularityBranches_of_even ⟨m, by omega⟩

/-- Odd-index singularities $A_{2m + 1}$ have $2$ analytic branches. -/
theorem aSingularityBranches_two_mul_add_one (m : ℕ) : aSingularityBranches (2 * m + 1) = 2 :=
  aSingularityBranches_of_odd ⟨m, rfl⟩

/-- For $A_{2m - 1}$ ($m \ge 1$), the analytic branch count is $r(A_{2m - 1}) = 2$. -/
theorem aSingularityBranches_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    aSingularityBranches (2 * m - 1) = 2 := aSingularityBranches_of_odd ⟨m - 1, by omega⟩

/-- Smooth points ($A_0$) have equisingular excess $0$. -/
@[simp, grind =] theorem aSingularityEquisingularExcess_zero :
    aSingularityEquisingularExcess 0 = 0 := by rfl

/-- Ordinary nodes ($A_1$) have equisingular excess $0$. -/
@[simp, grind =] theorem aSingularityEquisingularExcess_one :
    aSingularityEquisingularExcess 1 = 0 := by rfl

/-- Ordinary cusps ($A_2$) have equisingular excess $1$. -/
@[simp, grind =] theorem aSingularityEquisingularExcess_two :
    aSingularityEquisingularExcess 2 = 1 := by rfl

/-- Simple tacnodes ($A_3$) have equisingular excess $1$. -/
@[simp, grind =] theorem aSingularityEquisingularExcess_three :
    aSingularityEquisingularExcess 3 = 1 := by rfl

/-- Even-index singularities $A_{2m}$ have equisingular excess $m$. -/
theorem aSingularityEquisingularExcess_two_mul (m : ℕ) :
    aSingularityEquisingularExcess (2 * m) = m := by rw [aSingularityEquisingularExcess_def]; omega

/-- Odd-index singularities $A_{2m + 1}$ have equisingular excess $m$. -/
theorem aSingularityEquisingularExcess_two_mul_add_one (m : ℕ) :
    aSingularityEquisingularExcess (2 * m + 1) = m :=
  by rw [aSingularityEquisingularExcess_def]; omega

/-- For $A_{2m - 1}$ ($m \ge 1$), the equisingular excess is $m - 1$. -/
theorem aSingularityEquisingularExcess_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    aSingularityEquisingularExcess (2 * m - 1) = m - 1 :=
  by rw [aSingularityEquisingularExcess_def]; omega

/-- **Milnor--Jung identity for $A_k$-singularities**: $\mu(A_k) + r(A_k) = 2\delta(A_k) + 1$. -/
theorem milnor_jung_aSingularity (k : ℕ) :
    k + aSingularityBranches k = 2 * aSingularityDelta k + 1 := by
  rw [aSingularityDelta_def, aSingularityBranches_def]
  rcases Nat.even_or_odd k with hk | hk
  · simp only [hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk; omega
  · simp only [Nat.not_even_iff_odd.mpr hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk; omega

/-- Additive decomposition $\delta(A_k) + e(A_k) = k$ of the Milnor/Tjurina number of $A_k$. -/
theorem aSingularityDelta_add_equisingularExcess (k : ℕ) :
    aSingularityDelta k + aSingularityEquisingularExcess k = k := by
  rw [aSingularityDelta_def, aSingularityEquisingularExcess_def]; omega

/-- Parity identity $2\delta(A_k) = k + \mathbf{1}_{k\text{ odd}}$. -/
theorem two_mul_aSingularityDelta (k : ℕ) :
    2 * aSingularityDelta k = k + if Odd k then 1 else 0 := by
  rw [aSingularityDelta_def]
  rcases Nat.even_or_odd k with hk | hk
  · simp only [Nat.not_odd_iff_even.mpr hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk; omega
  · simp only [hk, ↓reduceIte]; obtain ⟨m, rfl⟩ := hk; omega

/-- For every $k \in \mathbb{N}$, $\delta(A_k) \le k$. -/
theorem aSingularityDelta_le (k : ℕ) : aSingularityDelta k ≤ k := by
  rw [aSingularityDelta_def]; omega

/-- Equality $\delta(A_k) = k$ holds precisely for smooth points ($k = 0$) and nodes ($k = 1$). -/
theorem aSingularityDelta_eq_self_iff (k : ℕ) : aSingularityDelta k = k ↔ k = 0 ∨ k = 1 :=
  by rw [aSingularityDelta_def]; omega

/-- The equisingular excess $\lfloor k / 2 \rfloor$ vanishes iff $k \in \{0, 1\}$. -/
theorem aSingularityEquisingularExcess_eq_zero_iff (k : ℕ) :
    aSingularityEquisingularExcess k = 0 ↔ k = 0 ∨ k = 1 :=
  by rw [aSingularityEquisingularExcess_def]; omega

/-- Positivity characterization $\delta(A_k) > 0 \iff k \ge 1$. -/
theorem aSingularityDelta_pos_iff (k : ℕ) : 0 < aSingularityDelta k ↔ 1 ≤ k :=
  by rw [aSingularityDelta_def]; omega

/-- `aSingularityDelta` is monotone in $k$. -/
theorem aSingularityDelta_mono : Monotone aSingularityDelta :=
  fun _ _ h ↦ by rw [aSingularityDelta_def, aSingularityDelta_def]; omega

/-- `aSingularityEquisingularExcess` is monotone in $k$. -/
theorem aSingularityEquisingularExcess_mono : Monotone aSingularityEquisingularExcess :=
  fun _ _ h ↦ by
    rw [aSingularityEquisingularExcess_def, aSingularityEquisingularExcess_def]; omega
end ASingularityInvariants

section ASingularityProfiles
/-- Predicate characterizing a finite $A_k$-singularity profile `d : ℕ →₀ ℕ` (`d 0 = 0`). -/
def IsASingularityProfile (d : ℕ →₀ ℕ) : Prop := d 0 = 0

/-- Definitional unfolding of `IsASingularityProfile`. -/
theorem isASingularityProfile_def (d : ℕ →₀ ℕ) :
    IsASingularityProfile d ↔ d 0 = 0 := by rfl

/-- Characterization of `IsASingularityProfile d` as `d 0 = 0`. -/
@[simp, grind =] theorem isASingularityProfile_iff (d : ℕ →₀ ℕ) :
    IsASingularityProfile d ↔ d 0 = 0 := Iff.rfl

/-- The empty profile `0 : ℕ →₀ ℕ` is a valid $A_k$-singularity profile. -/
theorem isASingularityProfile_zero : IsASingularityProfile 0 := by simp

/-- Sums of $A_k$-singularity profiles are $A_k$-singularity profiles. -/
theorem IsASingularityProfile.add {d₁ d₂ : ℕ →₀ ℕ} (h₁ : IsASingularityProfile d₁)
    (h₂ : IsASingularityProfile d₂) : IsASingularityProfile (d₁ + d₂) := by
  rw [isASingularityProfile_iff] at h₁ h₂ ⊢; simp [h₁, h₂]

/-- Sub-profiles of an $A_k$-singularity profile are $A_k$-singularity profiles. -/
theorem IsASingularityProfile.of_le {d₁ d₂ : ℕ →₀ ℕ} (hle : d₁ ≤ d₂)
    (h₂ : IsASingularityProfile d₂) : IsASingularityProfile d₁ :=
  Nat.eq_zero_of_le_zero ((hle 0).trans_eq h₂)

/-- A singleton `Finsupp.single k c` is an $A_k$-singularity profile iff $k \ne 0$ or $c = 0$. -/
theorem isASingularityProfile_single_iff (k c : ℕ) :
    IsASingularityProfile (Finsupp.single k c) ↔ k ≠ 0 ∨ c = 0 := by
  rw [isASingularityProfile_iff, Finsupp.single_apply]; by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- Every index in the support of an $A_k$-singularity profile satisfies $k \ge 1$. -/
theorem IsASingularityProfile.pos_of_mem_support {d : ℕ →₀ ℕ} (hd : IsASingularityProfile d)
    {k : ℕ} (hk : k ∈ d.support) : 1 ≤ k := by
  have hne : k ≠ 0 := by rintro rfl; exact Finsupp.mem_support_iff.mp hk hd
  omega

/-- Total Tjurina (equivalently Milnor) number $\tau(d) = \sum_k k \cdot d(k)$. -/
def aProfileTjurina (d : ℕ →₀ ℕ) : ℕ := d.sum fun k c ↦ k * c

/-- Definitional unfolding of `aProfileTjurina`. -/
theorem aProfileTjurina_def (d : ℕ →₀ ℕ) :
    aProfileTjurina d = d.sum fun k c ↦ k * c := by rfl

/-- Total delta invariant $\delta(d) = \sum_k \delta(A_k) \cdot d(k)$. -/
def aProfileDelta (d : ℕ →₀ ℕ) : ℕ := d.sum fun k c ↦ aSingularityDelta k * c

/-- Definitional unfolding of `aProfileDelta`. -/
theorem aProfileDelta_def (d : ℕ →₀ ℕ) :
    aProfileDelta d = d.sum fun k c ↦ aSingularityDelta k * c := by rfl

/-- Total equisingular excess $e(d) = \sum_k e(A_k) \cdot d(k)$. -/
def aProfileEquisingularExcess (d : ℕ →₀ ℕ) : ℕ :=
  d.sum fun k c ↦ aSingularityEquisingularExcess k * c

/-- Definitional unfolding of `aProfileEquisingularExcess`. -/
theorem aProfileEquisingularExcess_def (d : ℕ →₀ ℕ) :
    aProfileEquisingularExcess d = d.sum fun k c ↦ aSingularityEquisingularExcess k * c := by rfl

/-- Total number of singularities $N(d) = \sum_k d(k)$. -/
def aProfileCount (d : ℕ →₀ ℕ) : ℕ := d.sum fun _ c ↦ c

/-- Definitional unfolding of `aProfileCount`. -/
theorem aProfileCount_def (d : ℕ →₀ ℕ) : aProfileCount d = d.sum fun _ c ↦ c := by rfl

/-- Number of odd-index ($2$-branch) $A_k$-singularities $N_{\mathrm{odd}}(d)$. -/
def aProfileOddCount (d : ℕ →₀ ℕ) : ℕ := d.sum fun k c ↦ if Odd k then c else 0

/-- Definitional unfolding of `aProfileOddCount`. -/
theorem aProfileOddCount_def (d : ℕ →₀ ℕ) :
    aProfileOddCount d = d.sum fun k c ↦ if Odd k then c else 0 := by rfl

/-- Number of even-index (unibranch) $A_k$-singularities $N_{\mathrm{even}}(d)$. -/
def aProfileEvenCount (d : ℕ →₀ ℕ) : ℕ := d.sum fun k c ↦ if Even k then c else 0

/-- Definitional unfolding of `aProfileEvenCount`. -/
theorem aProfileEvenCount_def (d : ℕ →₀ ℕ) :
    aProfileEvenCount d = d.sum fun k c ↦ if Even k then c else 0 := by rfl

/-- Total Tjurina number of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileTjurina_zero : aProfileTjurina 0 = 0 := Finsupp.sum_zero_index

/-- Total delta invariant of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileDelta_zero : aProfileDelta 0 = 0 := Finsupp.sum_zero_index

/-- Total equisingular excess of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileEquisingularExcess_zero : aProfileEquisingularExcess 0 = 0 :=
  Finsupp.sum_zero_index

/-- Total singularity count of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileCount_zero : aProfileCount 0 = 0 := Finsupp.sum_zero_index

/-- Odd-index singularity count of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileOddCount_zero : aProfileOddCount 0 = 0 := Finsupp.sum_zero_index

/-- Even-index singularity count of the empty profile is $0$. -/
@[simp, grind =] theorem aProfileEvenCount_zero : aProfileEvenCount 0 = 0 := Finsupp.sum_zero_index

/-- Total Tjurina number of a singleton profile `Finsupp.single k c` is $k \cdot c$. -/
@[simp, grind =] theorem aProfileTjurina_single (k c : ℕ) :
    aProfileTjurina (Finsupp.single k c) = k * c :=
  by rw [aProfileTjurina_def, Finsupp.sum_single_index (mul_zero k)]

/-- Total delta invariant of a singleton profile `Finsupp.single k c`. -/
@[simp, grind =] theorem aProfileDelta_single (k c : ℕ) :
    aProfileDelta (Finsupp.single k c) = aSingularityDelta k * c :=
  by rw [aProfileDelta_def, Finsupp.sum_single_index (mul_zero _)]

/-- Total equisingular excess of a singleton profile `Finsupp.single k c`. -/
@[simp, grind =] theorem aProfileEquisingularExcess_single (k c : ℕ) :
    aProfileEquisingularExcess (Finsupp.single k c) = aSingularityEquisingularExcess k * c :=
  by rw [aProfileEquisingularExcess_def, Finsupp.sum_single_index (mul_zero _)]

/-- Total singularity count of a singleton profile `Finsupp.single k c` is $c$. -/
@[simp, grind =] theorem aProfileCount_single (k c : ℕ) :
    aProfileCount (Finsupp.single k c) = c := by
  rw [aProfileCount_def, Finsupp.sum_single_index rfl]

/-- Odd-index singularity count of a singleton profile `Finsupp.single k c`. -/
@[simp, grind =] theorem aProfileOddCount_single (k c : ℕ) :
    aProfileOddCount (Finsupp.single k c) = if Odd k then c else 0 :=
  by rw [aProfileOddCount_def, Finsupp.sum_single_index (by split_ifs <;> rfl)]

/-- Even-index singularity count of a singleton profile `Finsupp.single k c`. -/
@[simp, grind =] theorem aProfileEvenCount_single (k c : ℕ) :
    aProfileEvenCount (Finsupp.single k c) = if Even k then c else 0 :=
  by rw [aProfileEvenCount_def, Finsupp.sum_single_index (by split_ifs <;> rfl)]

/-- Additivity of `aProfileTjurina` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileTjurina_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileTjurina (d₁ + d₂) = aProfileTjurina d₁ + aProfileTjurina d₂ :=
  Finsupp.sum_add_index' (fun k ↦ mul_zero k) (fun k c₁ c₂ ↦ mul_add k c₁ c₂)

/-- Additivity of `aProfileDelta` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileDelta_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileDelta (d₁ + d₂) = aProfileDelta d₁ + aProfileDelta d₂ :=
  Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ c₁ c₂ ↦ mul_add _ c₁ c₂)

/-- Additivity of `aProfileEquisingularExcess` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileEquisingularExcess_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileEquisingularExcess (d₁ + d₂) =
      aProfileEquisingularExcess d₁ + aProfileEquisingularExcess d₂ :=
  Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ c₁ c₂ ↦ mul_add _ c₁ c₂)

/-- Additivity of `aProfileCount` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileCount_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileCount (d₁ + d₂) = aProfileCount d₁ + aProfileCount d₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Additivity of `aProfileOddCount` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileOddCount_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileOddCount (d₁ + d₂) = aProfileOddCount d₁ + aProfileOddCount d₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> simp)

/-- Additivity of `aProfileEvenCount` on `ℕ →₀ ℕ`. -/
@[simp, grind =] theorem aProfileEvenCount_add (d₁ d₂ : ℕ →₀ ℕ) :
    aProfileEvenCount (d₁ + d₂) = aProfileEvenCount d₁ + aProfileEvenCount d₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> simp)

/-- `aProfileTjurina` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileTjurina_mono : Monotone aProfileTjurina := fun _ _ h ↦
  finsupp_sum_mono (fun k _ _ hab ↦ Nat.mul_le_mul_left k hab) h

/-- `aProfileDelta` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileDelta_mono : Monotone aProfileDelta := fun _ _ h ↦
  finsupp_sum_mono (fun k _ _ hab ↦ Nat.mul_le_mul_left (aSingularityDelta k) hab) h

/-- `aProfileEquisingularExcess` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileEquisingularExcess_mono : Monotone aProfileEquisingularExcess := fun _ _ h ↦
  finsupp_sum_mono (fun k _ _ hab ↦ Nat.mul_le_mul_left (aSingularityEquisingularExcess k) hab) h

/-- `aProfileCount` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileCount_mono : Monotone aProfileCount := fun _ _ h ↦
  finsupp_sum_mono (fun _ _ _ hab ↦ hab) h

/-- `aProfileOddCount` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileOddCount_mono : Monotone aProfileOddCount := fun _ _ h ↦
  finsupp_sum_mono (fun _ _ _ hab ↦ by split_ifs <;> [exact hab; exact le_rfl]) h

/-- `aProfileEvenCount` is monotone on `ℕ →₀ ℕ`. -/
theorem aProfileEvenCount_mono : Monotone aProfileEvenCount := fun _ _ h ↦
  finsupp_sum_mono (fun _ _ _ hab ↦ by split_ifs <;> [exact hab; exact le_rfl]) h

/-- Partition of total singularity count: $N_{\mathrm{odd}}(d) + N_{\mathrm{even}}(d) = N(d)$. -/
theorem aProfileOddCount_add_evenCount (d : ℕ →₀ ℕ) :
    aProfileOddCount d + aProfileEvenCount d = aProfileCount d := by
  rw [aProfileOddCount_def, aProfileEvenCount_def, aProfileCount_def, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk <;>
    simp [hk, Nat.not_odd_iff_even, Nat.not_even_iff_odd]

/-- **Additive Tjurina--delta--excess identity**: $\delta(d) + e(d) = \tau(d)$. -/
theorem aProfileDelta_add_equisingularExcess (d : ℕ →₀ ℕ) :
    aProfileDelta d + aProfileEquisingularExcess d = aProfileTjurina d := by
  rw [aProfileDelta_def, aProfileEquisingularExcess_def, aProfileTjurina_def, Finsupp.sum,
    Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, aSingularityDelta_add_equisingularExcess]

/-- Total delta invariant never exceeds total Tjurina number: $\delta(d) \le \tau(d)$. -/
theorem aProfileDelta_le_aProfileTjurina (d : ℕ →₀ ℕ) :
    aProfileDelta d ≤ aProfileTjurina d := by
  rw [← aProfileDelta_add_equisingularExcess d]; exact Nat.le_add_right _ _

/-- **Parity identity for $A_k$-profiles**: $2\delta(d) = \tau(d) + N_{\mathrm{odd}}(d)$. -/
theorem two_mul_aProfileDelta_eq (d : ℕ →₀ ℕ) :
    2 * aProfileDelta d = aProfileTjurina d + aProfileOddCount d := by
  rw [aProfileDelta_def, aProfileTjurina_def, aProfileOddCount_def, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, two_mul_aSingularityDelta, add_mul]; split_ifs <;> simp

/-- For an $A_k$-singularity profile ($d(0) = 0$), $N(d) \le \delta(d)$. -/
theorem aProfileCount_le_aProfileDelta {d : ℕ →₀ ℕ} (hd : IsASingularityProfile d) :
    aProfileCount d ≤ aProfileDelta d := by
  rw [aProfileCount_def, aProfileDelta_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simpa [one_mul] using Nat.mul_le_mul_right (d k)
    ((aSingularityDelta_pos_iff k).mpr (hd.pos_of_mem_support hk))

/-- For an $A_k$-singularity profile ($d(0) = 0$), $N(d) \le \tau(d)$. -/
theorem aProfileCount_le_aProfileTjurina {d : ℕ →₀ ℕ} (hd : IsASingularityProfile d) :
    aProfileCount d ≤ aProfileTjurina d :=
  (aProfileCount_le_aProfileDelta hd).trans (aProfileDelta_le_aProfileTjurina d)

/-- Unconditional vanishing criterion: $e(d) = 0 \iff \forall k \in \mathrm{supp}(d),
k \in \{0, 1\}$. -/
theorem aProfileEquisingularExcess_eq_zero_iff_uncond (d : ℕ →₀ ℕ) :
    aProfileEquisingularExcess d = 0 ↔ ∀ k ∈ d.support, k = 0 ∨ k = 1 := by
  rw [aProfileEquisingularExcess_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine forall₂_congr fun k hk ↦ ?_
  rw [mul_eq_zero, or_iff_left (Finsupp.mem_support_iff.mp hk),
    aSingularityEquisingularExcess_eq_zero_iff]

/-- **Nodal rigidity (excess form)**: for an $A_k$-singularity profile ($d(0) = 0$), $e(d) = 0$
iff every singularity is a node ($A_1$). -/
theorem aProfileEquisingularExcess_eq_zero_iff {d : ℕ →₀ ℕ} (hd : IsASingularityProfile d) :
    aProfileEquisingularExcess d = 0 ↔ ∀ k ∈ d.support, k = 1 := by
  rw [aProfileEquisingularExcess_eq_zero_iff_uncond]
  refine forall₂_congr fun k hk ↦ ?_
  have hpos : 1 ≤ k := hd.pos_of_mem_support hk; omega

/-- **Nodal rigidity ($\delta = \tau$ form)**: for an $A_k$-singularity profile ($d(0) = 0$),
$\delta(d) = \tau(d)$ iff $d$ is purely nodal ($\forall k \in \mathrm{supp}(d),\; k = 1$). -/
theorem aProfileDelta_eq_aProfileTjurina_iff {d : ℕ →₀ ℕ} (hd : IsASingularityProfile d) :
    aProfileDelta d = aProfileTjurina d ↔ ∀ k ∈ d.support, k = 1 := by
  rw [← aProfileEquisingularExcess_eq_zero_iff hd]
  have h := aProfileDelta_add_equisingularExcess d; omega
end ASingularityProfiles

/-! ### 4. Concrete `[Nontrivial]` witnesses over $\mathbb{Q}$ -/

section ConcreteWitnesses
private lemma nontrivial_aSingularity_rat (k : ℕ) (hk : 0 < k) :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.aSingularity k
    let B := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}
    Nontrivial (MvPolynomial.MilnorAlgebra f) ∧ Nontrivial (MvPolynomial.TjurinaAlgebra f) ∧
    Nontrivial (Algebra.IntrinsicCotangentT1 ℚ B) ∧
    MvPolynomial.milnorNumber f = k ∧ MvPolynomial.tjurinaNumber f = k ∧
    MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = k ∧
    MvPowerSeries.tjurinaNumber (f : MvPowerSeries (Fin 2) ℚ) = k ∧
    Module.finrank ℚ (Algebra.IntrinsicCotangentT1 ℚ B) = k := by
  intro f B
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hμ := MvPolynomial.milnorNumber_aSingularity (K := ℚ) k h2 hk0
  have hτ := MvPolynomial.tjurinaNumber_aSingularity (K := ℚ) k h2 hk0
  have hpos : (0 : ℕ∞) < k := Nat.cast_pos.mpr hk
  have hM : Nontrivial (MvPolynomial.MilnorAlgebra f) := (Module.length_pos_iff (R := ℚ)).mp
    (by rw [← MvPolynomial.milnorNumber_def, hμ]; exact hpos)
  have hT : Nontrivial (MvPolynomial.TjurinaAlgebra f) := (Module.length_pos_iff (R := ℚ)).mp
    (by rw [← tjurinaNumber_def]; change 0 < MvPolynomial.tjurinaNumber f; rw [hτ]; exact hpos)
  refine ⟨hM, hT, (MvPolynomial.aSingularityCotangentT1EquivTjurina (R := ℚ) k)
      |>.symm.injective.nontrivial, hμ, hτ, ?_, ?_,
    MvPolynomial.finrank_intrinsicCotangentT1_aSingularity k h2 hk0⟩
  · rw [MvPowerSeries.coe_aSingularity]; exact MvPowerSeries.milnorNumber_aSingularity k h2 hk0
  · rw [MvPowerSeries.coe_aSingularity]; exact MvPowerSeries.tjurinaNumber_aSingularity k h2 hk0

/-- Concrete `[Nontrivial]` witness over $\mathbb{Q}$ for the $A_1$ node $y^2 - x^2$:
$\mu = \tau = \dim_{\mathbb{Q}} T^1 = 1$, $\delta(A_1) = 1$, and $r(A_1) = 2$. -/
theorem aSingularity_node_witness :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.aSingularity 1
    let B := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}
    Nontrivial (MvPolynomial.MilnorAlgebra f) ∧ Nontrivial (MvPolynomial.TjurinaAlgebra f) ∧
    Nontrivial (Algebra.IntrinsicCotangentT1 ℚ B) ∧
    MvPolynomial.milnorNumber f = 1 ∧ MvPolynomial.tjurinaNumber f = 1 ∧
    MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = 1 ∧
    MvPowerSeries.tjurinaNumber (f : MvPowerSeries (Fin 2) ℚ) = 1 ∧
    Module.finrank ℚ (Algebra.IntrinsicCotangentT1 ℚ B) = 1 ∧
    aSingularityDelta 1 = 1 ∧ aSingularityBranches 1 = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := nontrivial_aSingularity_rat 1 (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aSingularityDelta_one, aSingularityBranches_one⟩

/-- Concrete `[Nontrivial]` witness over $\mathbb{Q}$ for the $A_2$ cusp $y^2 - x^3$:
$\mu = \tau = \dim_{\mathbb{Q}} T^1 = 2$, $\delta(A_2) = 1$, and $r(A_2) = 1$. -/
theorem aSingularity_cusp_witness :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.aSingularity 2
    let B := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}
    Nontrivial (MvPolynomial.MilnorAlgebra f) ∧ Nontrivial (MvPolynomial.TjurinaAlgebra f) ∧
    Nontrivial (Algebra.IntrinsicCotangentT1 ℚ B) ∧
    MvPolynomial.milnorNumber f = 2 ∧ MvPolynomial.tjurinaNumber f = 2 ∧
    MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = 2 ∧
    MvPowerSeries.tjurinaNumber (f : MvPowerSeries (Fin 2) ℚ) = 2 ∧
    Module.finrank ℚ (Algebra.IntrinsicCotangentT1 ℚ B) = 2 ∧
    aSingularityDelta 2 = 1 ∧ aSingularityBranches 2 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := nontrivial_aSingularity_rat 2 (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aSingularityDelta_two, aSingularityBranches_two⟩

/-- Concrete `[Nontrivial]` witness over $\mathbb{Q}$ for the $A_3$ simple tacnode $y^2 - x^4$:
$\mu = \tau = \dim_{\mathbb{Q}} T^1 = 3$, $\delta(A_3) = 2$, and $r(A_3) = 2$. -/
theorem aSingularity_tacnode_witness :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.aSingularity 3
    let B := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}
    Nontrivial (MvPolynomial.MilnorAlgebra f) ∧ Nontrivial (MvPolynomial.TjurinaAlgebra f) ∧
    Nontrivial (Algebra.IntrinsicCotangentT1 ℚ B) ∧
    MvPolynomial.milnorNumber f = 3 ∧ MvPolynomial.tjurinaNumber f = 3 ∧
    MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = 3 ∧
    MvPowerSeries.tjurinaNumber (f : MvPowerSeries (Fin 2) ℚ) = 3 ∧
    Module.finrank ℚ (Algebra.IntrinsicCotangentT1 ℚ B) = 3 ∧
    aSingularityDelta 3 = 2 ∧ aSingularityBranches 3 = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := nontrivial_aSingularity_rat 3 (by decide)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aSingularityDelta_three, aSingularityBranches_three⟩

/-- Concrete negative (smooth) witness over $\mathbb{Q}$ for $A_0$ ($y^2 - x$):
$\mu = \tau = 0$ and `Subsingleton` Milnor, Tjurina, and intrinsic $T^1$ spaces. -/
theorem aSingularity_smooth_witness :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.aSingularity 0
    let B := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}
    Subsingleton (MvPolynomial.MilnorAlgebra f) ∧ Subsingleton (MvPolynomial.TjurinaAlgebra f) ∧
    Subsingleton (Algebra.IntrinsicCotangentT1 ℚ B) ∧
    MvPolynomial.milnorNumber f = 0 ∧ MvPolynomial.tjurinaNumber f = 0 ∧
    MvPowerSeries.milnorNumber (f : MvPowerSeries (Fin 2) ℚ) = 0 ∧
    MvPowerSeries.tjurinaNumber (f : MvPowerSeries (Fin 2) ℚ) = 0 := by
  intro f B
  have ⟨h2, h1⟩ : (2 : ℚ) ≠ 0 ∧ ((0 + 1 : ℕ) : ℚ) ≠ 0 := by norm_num
  obtain ⟨hM, hT, hT1⟩ := MvPolynomial.subsingleton_aSingularity_zero (R := ℚ)
  exact ⟨hM, hT, hT1, MvPolynomial.milnorNumber_aSingularity 0 h2 h1,
    MvPolynomial.tjurinaNumber_aSingularity 0 h2 h1,
    by rw [MvPowerSeries.coe_aSingularity]; exact MvPowerSeries.milnorNumber_aSingularity 0 h2 h1,
    by rw [MvPowerSeries.coe_aSingularity]
       exact MvPowerSeries.tjurinaNumber_aSingularity 0 h2 h1⟩

/-- Non-vacuity and non-tautology witnesses for `RingTheory.IsASingularityProfile`:
$2 A_1 + A_2$ satisfies `IsASingularityProfile` with $\tau = 4$, $\delta = 3$, $e = 1$, $N = 3$,
$N_{\mathrm{odd}} = 2$, $N_{\mathrm{even}} = 1$, while $A_0$ (`Finsupp.single 0 1`) fails it. -/
theorem exists_aSingularityProfile_witnesses :
    (∃ d : ℕ →₀ ℕ, IsASingularityProfile d ∧
      aProfileTjurina d = 4 ∧ aProfileDelta d = 3 ∧ aProfileEquisingularExcess d = 1 ∧
      aProfileCount d = 3 ∧ aProfileOddCount d = 2 ∧ aProfileEvenCount d = 1) ∧
    (∃ d : ℕ →₀ ℕ, ¬ IsASingularityProfile d) := by
  refine ⟨⟨Finsupp.single 1 2 + Finsupp.single 2 1, by simp, by simp, by simp, by simp, by simp,
    by simp [show Odd (1 : ℕ) from ⟨0, rfl⟩, show ¬ Odd (2 : ℕ) from by decide],
    by simp [show ¬ Even (1 : ℕ) from by decide, show Even (2 : ℕ) from ⟨1, rfl⟩]⟩,
    ⟨Finsupp.single 0 1, by simp⟩⟩
end ConcreteWitnesses
end RingTheory
