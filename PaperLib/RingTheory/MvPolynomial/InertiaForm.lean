module

public import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.FieldTheory.IsAlgClosed.Projective
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Hurwitz–van der Waerden Inertia Forms and Multivariate Resultants

This module develops the Hurwitz–Macaulay–van der Waerden theory of inertia forms for generic
systems of homogeneous multivariate polynomials over `ℤ`, proves primality of the inertia form
ideal and van der Waerden's resultant system vanishing theorem over algebraically closed fields,
establishes principality in the equidimensional case `r = n` to construct the universal
multivariate resultant over `ℤ`, and deduces the affine/infinity vanishing criterion for
inhomogeneous systems via `MvPolynomial.projHomogenize`.

References: B. L. van der Waerden, *Modern Algebra*, Vol. II, §§81–82; F. S. Macaulay, *The
Algebraic Theory of Modular Systems* (1916); J.-P. Jouanolou, *Adv. Math.* 90 (1991), 117–263;
D. A. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Ch. 3.

## Main declarations

- `MvPolynomial.GenericHomogeneousIdx`, `MvPolynomial.genericHomogeneousPoly`,
  `MvPolynomial.IsInertiaForm`, `MvPolynomial.isInertiaForm_iff_forall_var`,
  `MvPolynomial.inertiaFormIdeal`, `MvPolynomial.isPrime_inertiaFormIdeal`.
- `MvPolynomial.specializeHomogeneousCoeff`, `MvPolynomial.comp_specializeHomogeneousCoeff`,
  `MvPolynomial.map_specializeHomogeneousCoeff_genericHomogeneousPoly`,
  `MvPolynomial.forall_specialize_inertiaForm_eq_zero_iff`.
- `MvPolynomial.inertiaFormIdeal_ne_bot`, `MvPolynomial.exists_ne_zero_span_eq_inertiaFormIdeal`,
  `MvPolynomial.isPrincipal_inertiaFormIdeal`, `MvPolynomial.genericMultivariateResultant`,
  `MvPolynomial.homogeneousResultant`, `MvPolynomial.homogeneousResultant_eq_zero_iff`.
- `MvPolynomial.aeval_cons_zero_projHomogenize`,
  `MvPolynomial.affineMultivariateResultant`,
  `MvPolynomial.affineMultivariateResultant_eq_zero_iff`,
  `MvPolynomial.affineMultivariateResultant_linear_fin_one_eq_or_neg`,
  `MvPolynomial.affineMultivariateResultant_linear_parallel_eq_zero`,
  `MvPolynomial.affineMultivariateResultant_linear_intersecting_ne_zero`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace MvPolynomial

open scoped Matrix

/-! ### 1. Generic Homogeneous Systems and Inertia Forms -/

/-- Scoped finite-type instance on exponent vectors of prescribed degree `m`. -/
noncomputable scoped instance instFintypeFinsuppDegreeEq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : ℕ) : Fintype {α : σ →₀ ℕ // α.degree = m} :=
  Fintype.ofEquiv ((Finset.univ : Finset σ).finsuppAntidiag m)
    (Equiv.subtypeEquivRight fun α ↦ by simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])

/-- Index type for the generic coefficients `a_{k, α}` of `r` homogeneous polynomials in `n`
variables of prescribed degrees `d : Fin r → ℕ`. -/
abbrev GenericHomogeneousIdx {r : ℕ} (n : ℕ) (d : Fin r → ℕ) : Type :=
  Σ k : Fin r, {α : Fin n →₀ ℕ // α.degree = d k}

/-- The `k`-th generic homogeneous polynomial `∑_{α.degree = d k} a_{k, α} X^α` in `n` variables
over `MvPolynomial (GenericHomogeneousIdx n d) ℤ`. -/
noncomputable def genericHomogeneousPoly {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (k : Fin r) :
    MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ) :=
  ∑ α : {α : Fin n →₀ ℕ // α.degree = d k}, C (X ⟨k, α⟩) * monomial α.val 1

theorem genericHomogeneousPoly_def {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (k : Fin r) :
    genericHomogeneousPoly n d k =
      ∑ α : {α : Fin n →₀ ℕ // α.degree = d k}, C (X ⟨k, α⟩) * monomial α.val 1 := by
  rw [genericHomogeneousPoly]

/-- Every generic form `genericHomogeneousPoly n d k` is homogeneous of degree `d k`. -/
theorem isHomogeneous_genericHomogeneousPoly {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (k : Fin r) :
    (genericHomogeneousPoly n d k).IsHomogeneous (d k) := by
  rw [genericHomogeneousPoly_def]; refine IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
  rw [C_mul_monomial, mul_one]; exact isHomogeneous_monomial _
      (Finsupp.degree_apply α.val ▸ α.property)

/-- A polynomial `T` in the generic coefficients is an *inertia form* for degrees `d` if
`X i ^ τ * C T` lies in `Ideal.span (Set.range (genericHomogeneousPoly n d))` for some `i, τ`. -/
def IsInertiaForm {r n : ℕ} (d : Fin r → ℕ)
    (T : MvPolynomial (GenericHomogeneousIdx n d) ℤ) : Prop :=
  ∃ (i : Fin n) (τ : ℕ), X i ^ τ * C T ∈ Ideal.span (Set.range (genericHomogeneousPoly n d))

@[simp]
theorem isInertiaForm_iff {r n : ℕ} (d : Fin r → ℕ)
    (T : MvPolynomial (GenericHomogeneousIdx n d) ℤ) :
    IsInertiaForm d T ↔ ∃ (i : Fin n) (τ : ℕ),
      X i ^ τ * C T ∈ Ideal.span (Set.range (genericHomogeneousPoly n d)) := by
  rw [IsInertiaForm]

private abbrev CoeffOther {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (i : Fin n) : Type :=
  {idx : GenericHomogeneousIdx n d // idx.2.val ≠ Finsupp.single i (d idx.1)}

private abbrev VarOther (n : ℕ) (i : Fin n) : Type := {j : Fin n // j ≠ i}

private abbrev SpecVar {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (i : Fin n) : Type :=
  CoeffOther n d i ⊕ VarOther n i

private noncomputable abbrev pureIdx {r n : ℕ} (d : Fin r → ℕ) (i : Fin n) (k : Fin r) :
    GenericHomogeneousIdx n d := ⟨k, ⟨Finsupp.single i (d k), by simp⟩⟩

private noncomputable def ψCoeffVal (R : Type*) [CommRing R] {r n : ℕ} (d : Fin r → ℕ)
    (i : Fin n) (idx : GenericHomogeneousIdx n d) : MvPolynomial (SpecVar n d i) R :=
  if h : idx.2.val = Finsupp.single i (d idx.1) then
    - ∑ α : {α : Fin n →₀ ℕ // α.degree = d idx.1},
        if hα : α.val = Finsupp.single i (d idx.1) then 0
        else X (Sum.inl ⟨⟨idx.1, α⟩, hα⟩) * ∏ j : VarOther n i, X (Sum.inr j) ^ (α.val j.val)
  else X (Sum.inl ⟨idx, h⟩)

private noncomputable def ψCoeff (R : Type*) [CommRing R] {r n : ℕ} (d : Fin r → ℕ) (i : Fin n) :
    MvPolynomial (GenericHomogeneousIdx n d) R →ₐ[R] MvPolynomial (SpecVar n d i) R :=
  aeval (ψCoeffVal R d i)

private noncomputable def ψFull {r n : ℕ} (d : Fin r → ℕ) (i : Fin n) :
    MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ) →+*
      MvPolynomial (SpecVar n d i) ℤ :=
  eval₂Hom (ψCoeff ℤ d i).toRingHom fun j ↦ if hj : j = i then 1 else X (Sum.inr ⟨j, hj⟩)

private lemma prod_fin_eq_prod_varOther {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n)
    (g : Fin n → M) (hi : g i = 1) : (∏ j : Fin n, g j) = ∏ j : VarOther n i, g j.val := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hi, mul_one]
  exact Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) fun _ _ ↦ rfl

private lemma ψFull_monomial_one {r n : ℕ} (d : Fin r → ℕ) (i : Fin n) (α : Fin n →₀ ℕ) :
    ψFull d i (monomial α 1) = ∏ j : VarOther n i, X (Sum.inr j) ^ (α j.val) := by
  rw [ψFull, eval₂Hom_monomial, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    prod_fin_eq_prod_varOther i _ (by simp)]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [j.property]

private lemma ψFull_genericHomogeneousPoly {r n : ℕ} (d : Fin r → ℕ) (i : Fin n) (k : Fin r) :
    ψFull d i (genericHomogeneousPoly n d k) = 0 := by
  rw [genericHomogeneousPoly_def, map_sum]
  let α₀ : {α : Fin n →₀ ℕ // α.degree = d k} := ⟨Finsupp.single i (d k), by simp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀), map_mul, ψFull_monomial_one,
    Finset.prod_eq_one fun j _ ↦ by rw [Finsupp.single_eq_of_ne j.property, pow_zero], mul_one,
    ψFull, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψCoeff, aeval_X]
  simp only [ψCoeffVal, α₀, ↓reduceDIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
  simp only [α₀, ↓reduceDIte, zero_add]
  refine neg_add_eq_zero.mpr (Finset.sum_congr rfl fun α hα ↦ ?_)
  have hne : α.val ≠ Finsupp.single i (d k) := fun h ↦ Finset.ne_of_mem_erase hα (Subtype.ext h)
  have hC : ψFull d i (C (X ⟨k, α⟩)) = X (Sum.inl ⟨⟨k, α⟩, hne⟩) := by
    rw [ψFull, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψCoeff, aeval_X]
    simp only [ψCoeffVal, hne, ↓reduceDIte]
  have hM := ψFull_monomial_one d i α.val
  rw [show (if h : α.val = Finsupp.single i (d k) then (0 : MvPolynomial (SpecVar n d i) ℤ)
      else X (Sum.inl ⟨⟨k, α⟩, h⟩) * ∏ j : VarOther n i, X (Sum.inr j) ^ (α.val j.val)) =
      X (Sum.inl ⟨⟨k, α⟩, hne⟩) * ∏ j : VarOther n i, X (Sum.inr j) ^ (α.val j.val) by
    split_ifs with h <;> [exact absurd h hne; rfl], ← hC, ← hM, ← map_mul]; rfl

private lemma ψFull_eq_zero_of_mem_span {r n : ℕ} {d : Fin r → ℕ} (i : Fin n)
    {P : MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ)}
    (hP : P ∈ Ideal.span (Set.range (genericHomogeneousPoly n d))) : ψFull d i P = 0 :=
  RingHom.mem_ker.mp <| Ideal.span_le.mpr
    (by rintro _ ⟨k, rfl⟩; exact ψFull_genericHomogeneousPoly d i k) hP

private lemma exists_pow_mul_mem_iff_ψCoeff_eq_zero {r n : ℕ} (d : Fin r → ℕ) (i : Fin n)
    (T : MvPolynomial (GenericHomogeneousIdx n d) ℤ) :
    (∃ τ : ℕ, X i ^ τ * C T ∈ Ideal.span (Set.range (genericHomogeneousPoly n d))) ↔
      ψCoeff ℤ d i T = 0 := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ by simpa [ψFull] using ψFull_eq_zero_of_mem_span i hτ, fun hT ↦ ?_⟩
  let S := MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ)
  let IF : Ideal S := Ideal.span (Set.range (genericHomogeneousPoly n d))
  let Li := Localization.Away (X i : S); let J : Ideal Li := Ideal.map (algebraMap S Li) IF
  let π : Li →+* (Li ⧸ J) := Ideal.Quotient.mk J
  let uInv : Li := IsLocalization.Away.invSelf (X i : S)
  have hu : π (algebraMap S Li (X i)) * π uInv = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  let Φ : MvPolynomial (SpecVar n d i) ℤ →+* (Li ⧸ J) :=
    eval₂Hom (Int.castRingHom (Li ⧸ J)) fun v ↦ Sum.casesOn v
      (fun c ↦ π (algebraMap S Li (C (X c.val)))) (fun j ↦ π (algebraMap S Li (X j.val)) * π uInv)
  have hmon : ∀ (m : ℕ) (α : Fin n →₀ ℕ), α.degree = m →
      π (algebraMap S Li (monomial α 1)) * (π uInv) ^ m =
        ∏ j : VarOther n i, (π (algebraMap S Li (X j.val)) * π uInv) ^ (α j.val) :=
            fun m α hdeg ↦ by
    have hm : m = ∑ j : Fin n, α j := by rw [← hdeg, Finsupp.degree_eq_sum]
    have h1 : monomial α (1 : MvPolynomial (GenericHomogeneousIdx n d) ℤ) =
        ∏ j : Fin n, (X j : S) ^ (α j) := by
      rw [monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [h1, hm, map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp_rw [map_pow, ← mul_pow]; exact prod_fin_eq_prod_varOther i _ (by rw [hu, one_pow])
  have hcomp : Φ.comp (ψCoeff ℤ d i).toRingHom = π.comp ((algebraMap S Li).comp C) := by
    refine ringHom_ext' (RingHom.ext_int _ _) fun idx ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψCoeff, aeval_X,
      ψCoeffVal]
    by_cases h : idx.2.val = Finsupp.single i (d idx.1)
    · simp only [h, ↓reduceDIte, map_neg, map_sum]
      rcases idx with ⟨k, α_idx⟩; dsimp only at h
      let α₀ : {α : Fin n →₀ ℕ // α.degree = d k} := ⟨Finsupp.single i (d k), by simp⟩
      have hαeq : α_idx = α₀ := Subtype.ext h; subst hαeq
      have hmul0 : π (algebraMap S Li (genericHomogeneousPoly n d k)) * (π uInv) ^ (d k) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self k))), zero_mul]
      rw [genericHomogeneousPoly_def, map_sum, map_sum, Finset.sum_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)] at hmul0
      have h0term : π (algebraMap S Li (C (X ⟨k, α₀⟩) * monomial α₀.val 1)) * (π uInv) ^ (d k) =
          π (algebraMap S Li (C (X ⟨k, α₀⟩))) := by
        rw [map_mul, map_mul, mul_assoc, hmon (d k) α₀.val α₀.property,
          Finset.prod_eq_one fun j _ ↦ by rw [Finsupp.single_eq_of_ne j.property, pow_zero],
              mul_one]
      rw [h0term] at hmul0
      rw [(neg_eq_of_add_eq_zero_left hmul0).symm, neg_inj,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
      simp only [α₀, ↓reduceDIte, map_zero, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hne : a.val ≠ Finsupp.single i (d k) :=
        fun he ↦ Finset.ne_of_mem_erase ha (Subtype.ext he)
      simp only [hne, ↓reduceDIte, Φ, map_mul, map_prod, map_pow, eval₂Hom_X']
      rw [mul_assoc, hmon (d k) a.val a.property]
    · simp [h, Φ]
  have hmemJ : algebraMap S Li (C T) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hT' := RingHom.congr_fun hcomp T
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hT, map_zero] at hT'
    exact hT'.symm
  obtain ⟨⟨y, ⟨_, τ, rfl⟩⟩, hy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (X i : S)) Li).mp hmemJ
  dsimp only at hy; rw [← map_mul] at hy
  obtain ⟨⟨_, τ', rfl⟩, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (X i : S)) Li).mp hy
  refine ⟨τ' + τ, ?_⟩
  have hmul : (X i : S) ^ (τ' + τ) * C T = (X i : S) ^ τ' * y.val :=
    (by rw [pow_add]; ring : (X i : S) ^ (τ' + τ) * C T = (X i : S) ^ τ' * (C T * (X i : S) ^ τ))
      |>.trans hc
  exact hmul ▸ IF.mul_mem_left _ y.property

private lemma ψCoeff_eq_zero_of_ψCoeff_eq_zero {r n : ℕ} {d : Fin r → ℕ} {i j : Fin n}
    {T : MvPolynomial (GenericHomogeneousIdx n d) ℤ} (h : ψCoeff ℤ d i T = 0) :
    ψCoeff ℤ d j T = 0 := by
  by_cases hij : i = j
  · subst hij; exact h
  · obtain ⟨τ, hτ⟩ := (exists_pow_mul_mem_iff_ψCoeff_eq_zero d i T).mpr h
    have h0 := ψFull_eq_zero_of_mem_span j hτ
    rw [map_mul, map_pow, ψFull, eval₂Hom_X', eval₂Hom_C] at h0
    simp only [hij, ↓reduceDIte] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero τ (X_ne_zero _))

/-- **Independence of the eliminated variable**: when `0 < n`, `T` is an inertia form if and only
if *every* variable `X i` has a power multiplying `C T` into the generic homogeneous ideal. -/
theorem isInertiaForm_iff_forall_var {r n : ℕ} {d : Fin r → ℕ} (hn : 0 < n)
    {T : MvPolynomial (GenericHomogeneousIdx n d) ℤ} :
    IsInertiaForm d T ↔ ∀ i : Fin n, ∃ τ : ℕ,
      X i ^ τ * C T ∈ Ideal.span (Set.range (genericHomogeneousPoly n d)) :=
  ⟨fun ⟨i, τ, hτ⟩ j ↦ (exists_pow_mul_mem_iff_ψCoeff_eq_zero d j T).mpr
    (ψCoeff_eq_zero_of_ψCoeff_eq_zero ((exists_pow_mul_mem_iff_ψCoeff_eq_zero d i T).mp ⟨τ, hτ⟩)),
   fun h ↦ ⟨⟨0, hn⟩, h ⟨0, hn⟩⟩⟩

/-- The **inertia form ideal** of `r` generic homogeneous polynomials of degrees `d` in `n > 0`
variables, consisting of all integer polynomials `T` satisfying `IsInertiaForm d T`. -/
noncomputable def inertiaFormIdeal {r : ℕ} (n : ℕ) (d : Fin r → ℕ) (hn : 0 < n) :
    Ideal (MvPolynomial (GenericHomogeneousIdx n d) ℤ) :=
  RingHom.ker (ψCoeff ℤ d ⟨0, hn⟩).toRingHom

@[simp]
theorem mem_inertiaFormIdeal_iff {r n : ℕ} {d : Fin r → ℕ} (hn : 0 < n)
    {T : MvPolynomial (GenericHomogeneousIdx n d) ℤ} :
    T ∈ inertiaFormIdeal n d hn ↔ IsInertiaForm d T := by
  rw [inertiaFormIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    isInertiaForm_iff_forall_var hn]
  exact ⟨fun h i ↦ (exists_pow_mul_mem_iff_ψCoeff_eq_zero d i T).mpr
    (ψCoeff_eq_zero_of_ψCoeff_eq_zero h),
    fun h ↦ (exists_pow_mul_mem_iff_ψCoeff_eq_zero d ⟨0, hn⟩ T).mp (h ⟨0, hn⟩)⟩

/-- **Primality of the inertia form ideal** (Hurwitz–van der Waerden): for any `n > 0` and degrees
`d : Fin r → ℕ`, `inertiaFormIdeal n d hn` is a prime ideal of
`MvPolynomial (GenericHomogeneousIdx n d) ℤ`. -/
theorem isPrime_inertiaFormIdeal {r n : ℕ} (d : Fin r → ℕ) (hn : 0 < n) :
    (inertiaFormIdeal n d hn).IsPrime := RingHom.ker_isPrime _

/-! ### 2. Coefficient Specialization and van der Waerden's Resultant System Theorem -/

/-- Ring homomorphism specializing each generic coefficient indeterminate `X ⟨k, α⟩` to the
`α`-coefficient `(F k).coeff α.1` of a given family `F : Fin r → MvPolynomial (Fin n) R`. -/
noncomputable def specializeHomogeneousCoeff {R : Type*} [CommRing R] {r n : ℕ}
    (d : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) R) :
    MvPolynomial (GenericHomogeneousIdx n d) ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) fun idx ↦ (F idx.1).coeff idx.2.val

theorem specializeHomogeneousCoeff_def {R : Type*} [CommRing R] {r n : ℕ}
    (d : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) R) :
    specializeHomogeneousCoeff d F =
      eval₂Hom (Int.castRingHom R) fun idx ↦ (F idx.1).coeff idx.2.val := by
  rw [specializeHomogeneousCoeff]

@[simp]
theorem specializeHomogeneousCoeff_X {R : Type*} [CommRing R] {r n : ℕ}
    (d : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) R) (idx : GenericHomogeneousIdx n d) :
    specializeHomogeneousCoeff d F (X idx) = (F idx.1).coeff idx.2.val := by
  rw [specializeHomogeneousCoeff_def, eval₂Hom_X']

/-- Naturality of `specializeHomogeneousCoeff` under ring homomorphisms `φ : R →+* S`. -/
theorem comp_specializeHomogeneousCoeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r n : ℕ} (d : Fin r → ℕ) (F : Fin r → MvPolynomial (Fin n) R) :
    φ.comp (specializeHomogeneousCoeff d F) =
      specializeHomogeneousCoeff d (fun k ↦ map φ (F k)) :=
  ringHom_ext' (RingHom.ext_int _ _) fun idx ↦ by simp [coeff_map]

private lemma as_sum_of_isHomogeneous {R : Type*} [CommRing R] {n m : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous m) :
    p = ∑ β : {β : Fin n →₀ ℕ // β.degree = m}, C (p.coeff β.val) * monomial β.val 1 := by
  ext s; rw [coeff_sum]
  by_cases hs : s.degree = m
  · rw [Finset.sum_eq_single ⟨s, hs⟩ (fun β _ hne ↦ by
      have : s ≠ β.val := fun h ↦ hne (Subtype.ext h.symm); simp [this])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · have h0 : p.coeff s = 0 := by
      by_contra hc
      exact hs ((Finsupp.degree_apply s).trans
        (hp.degree_eq_sum_deg_support (mem_support_iff.mpr hc)).symm)
    rw [h0]
    exact (Finset.sum_eq_zero fun β _ ↦ by
      have : s ≠ β.val := fun h ↦ hs (h.symm ▸ β.property); simp [this]).symm

/-- Mapping `genericHomogeneousPoly n d k` along `specializeHomogeneousCoeff d F` recovers `F k`
whenever `F k` is homogeneous of degree `d k`. -/
theorem map_specializeHomogeneousCoeff_genericHomogeneousPoly {R : Type*} [CommRing R]
    {r n : ℕ} {d : Fin r → ℕ} {F : Fin r → MvPolynomial (Fin n) R} {k : Fin r}
    (hF : (F k).IsHomogeneous (d k)) :
    map (specializeHomogeneousCoeff d F) (genericHomogeneousPoly n d k) = F k := by
  conv_rhs => rw [as_sum_of_isHomogeneous hF]
  simp [genericHomogeneousPoly_def]

private lemma exists_submatrix_det_ne_zero_of_mul_eq_one {R α β : Type*} [CommRing R]
    [Nontrivial R] [Fintype α] [DecidableEq α] [Fintype β]
    (M : Matrix α β R) (W : Matrix β α R) (hMW : M * W = 1) :
    ∃ ι : α → β, (M.submatrix id ι).det ≠ 0 := by
  by_contra! hzero
  have h1 : (M * W)ᵀ.det = 1 := by rw [hMW, Matrix.transpose_one, Matrix.det_one]
  have hrow : (M * W)ᵀ = fun i ↦ ∑ c : β, W c i • fun j ↦ M j c := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hexp : Matrix.detRowAlternating (M * W)ᵀ =
      ∑ ι : α → β, (∏ i : α, W (ι i) i) * Matrix.detRowAlternating (fun i j ↦ M j (ι i)) := by
    rw [hrow]
    simpa [MultilinearMap.map_smul_univ] using
      (Matrix.detRowAlternating (R := R) (n := α)).toMultilinearMap.map_sum
        (fun i c ↦ W c i • fun j ↦ M j c)
  have h0 : (M * W)ᵀ.det = 0 := by
    change Matrix.detRowAlternating (M * W)ᵀ = 0; rw [hexp]
    refine Finset.sum_eq_zero fun ι _ ↦ ?_
    change _ * (M.submatrix id ι)ᵀ.det = 0
    rw [Matrix.det_transpose, hzero ι, mul_zero]
  exact one_ne_zero (h1.symm.trans h0)

/-- **Van der Waerden's Resultant System Vanishing Theorem**: for an algebraically closed
extension `L / K`, `n > 0`, and homogeneous forms `F : Fin r → MvPolynomial (Fin n) K` of degrees
`d k`, every inertia form vanishes on the coefficients of `F` if and only if `F` admits a common
nonzero zero in `Fin n → L`. -/
theorem forall_specialize_inertiaForm_eq_zero_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] {r n : ℕ} {d : Fin r → ℕ} (hn : 0 < n)
    {F : Fin r → MvPolynomial (Fin n) K} (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    (∀ T ∈ inertiaFormIdeal n d hn, specializeHomogeneousCoeff d F T = 0) ↔
      ∃ x : Fin n → L, x ≠ 0 ∧ ∀ k, aeval x (F k) = 0 := by
  constructor
  · contrapose!
    intro hno
    have hzl : zeroLocus L (Ideal.span (Set.range F)) ⊆ {0} := fun x hx ↦
      Set.mem_singleton_iff.mpr <| by
        by_contra hx0; obtain ⟨k, hk⟩ := hno x hx0
        exact hk (hx (F k) (Ideal.subset_span ⟨k, rfl⟩))
    obtain ⟨N, hN⟩ :=
      ((projective_nullstellensatz_tfae (K := L) (Ideal.span (Set.range F))).out 1 6).mp hzl
    let τ : ℕ := max N (Finset.univ.sup d) + 1
    have hτN : τ ≥ N := Nat.le_succ_of_le (le_max_left _ _)
    have hdτ : ∀ k : Fin r, d k ≤ τ := fun k ↦
      Nat.le_succ_of_le ((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _))
    let RowIdx := {β : Fin n →₀ ℕ // β.degree = τ}
    let ColIdx := Σ k : Fin r, {γ : Fin n →₀ ℕ // γ.degree = τ - d k}
    let Pgen : ColIdx → MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ) :=
      fun c ↦ monomial c.2.val 1 * genericHomogeneousPoly n d c.1
    have hPgen_hom : ∀ c : ColIdx, (Pgen c).IsHomogeneous τ := fun c ↦ by
      have hm : (monomial c.2.val (1 : MvPolynomial (GenericHomogeneousIdx n d) ℤ)).IsHomogeneous
          (τ - d c.1) := isHomogeneous_monomial _ (Finsupp.degree_apply c.2.val ▸ c.2.property)
      simpa [Pgen, Nat.sub_add_cancel (hdτ c.1)] using
        hm.mul (isHomogeneous_genericHomogeneousPoly n d c.1)
    let Mgen : Matrix RowIdx ColIdx (MvPolynomial (GenericHomogeneousIdx n d) ℤ) :=
      fun β c ↦ (Pgen c).coeff β.val
    let φ := specializeHomogeneousCoeff d F
    have hMK_entry : ∀ (β : RowIdx) (c : ColIdx),
        (Mgen.map φ) β c = (monomial c.2.val (1 : K) * F c.1).coeff β.val := fun β c ↦ by
      change φ ((Pgen c).coeff β.val) = _; rw [← coeff_map, map_mul, map_monomial, map_one,
        map_specializeHomogeneousCoeff_genericHomogeneousPoly (hF c.1)]
    have hexW : ∀ β : RowIdx, ∃ w : ColIdx → K, ∀ β' : RowIdx,
        ∑ c : ColIdx, (Mgen.map φ) β' c * w c = if β' = β then 1 else 0 := fun β ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp
        (hN τ hτN (monomial β.val (1 : K))
          (isHomogeneous_monomial _ (Finsupp.degree_apply β.val ▸ β.property)))
      have hcomp := congrArg (homogeneousComponent τ) hq
      rw [homogeneousComponent_eq_self
          (isHomogeneous_monomial _ (Finsupp.degree_apply β.val ▸ β.property)), map_sum] at hcomp
      refine ⟨fun c ↦ (homogeneousComponent (τ - d c.1) (q c.1)).coeff c.2.val, fun β' ↦ ?_⟩
      have hcoeff := congrArg (fun p ↦ p.coeff β'.val) hcomp.symm
      rw [coeff_monomial] at hcoeff
      have hite : (if β'.val = β.val then (1 : K) else 0) = if β' = β then 1 else 0 := by
        by_cases h : β' = β
        · subst h; simp
        · have hne : β'.val ≠ β.val := fun he ↦ h (Subtype.ext he); simp [h, hne]
      dsimp only [ColIdx]; rw [Fintype.sum_sigma, ← hite, hcoeff, coeff_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hMK_entry]
      rw [(hF k).homogeneousComponent_mul_right (q k) τ]; simp only [hdτ k, ↓reduceIte]
      rw [as_sum_of_isHomogeneous (homogeneousComponent_isHomogeneous (τ - d k) (q k)),
        Finset.sum_mul, coeff_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← as_sum_of_isHomogeneous (homogeneousComponent_isHomogeneous (τ - d k) (q k))]
      rw [mul_assoc, coeff_C_mul, mul_comm]
    choose w hw using hexW
    let W : Matrix ColIdx RowIdx K := Matrix.of fun c β ↦ w β c
    have hMW : Mgen.map φ * W = 1 := by
      ext β' β; simpa [Matrix.mul_apply, Matrix.one_apply, W] using hw β β'
    obtain ⟨ι, hdet⟩ := exists_submatrix_det_ne_zero_of_mul_eq_one (Mgen.map φ) W hMW
    let Msub := Mgen.submatrix id ι
    refine ⟨Msub.det, (mem_inertiaFormIdeal_iff hn).mpr ⟨⟨0, hn⟩, τ, ?_⟩,
      by rwa [RingHom.map_det]⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let β₀ : RowIdx := ⟨Finsupp.single i₀ τ, by simp⟩
    have hcol : ∀ b : RowIdx, (∑ β : RowIdx, C (Msub β b) * monomial β.val 1) = Pgen (ι b) :=
      fun b ↦ (as_sum_of_isHomogeneous (hPgen_hom (ι b))).symm
    have hmem_sum : (∑ b : RowIdx, Pgen (ι b) * C (Msub.adjugate b β₀)) ∈
        Ideal.span (Set.range (genericHomogeneousPoly n d)) :=
      Ideal.sum_mem _ fun b _ ↦ Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(ι b).1, rfl⟩))
    have hcalc : (∑ b : RowIdx, Pgen (ι b) * C (Msub.adjugate b β₀)) = X i₀ ^ τ * C Msub.det := by
      simp_rw [← hcol, Finset.sum_mul]; rw [Finset.sum_comm]
      have hinner : ∀ β : RowIdx,
          (∑ b : RowIdx, C (Msub β b) * monomial β.val 1 * C (Msub.adjugate b β₀)) =
            C ((Msub * Msub.adjugate) β β₀) * monomial β.val 1 := fun β ↦ by
        simp_rw [mul_right_comm (C (Msub β _)) (monomial β.val 1), ← C.map_mul, ← Finset.sum_mul,
          ← map_sum]
        rfl
      simp_rw [hinner, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_boole]
      rw [Finset.sum_eq_single β₀ (fun β _ hne ↦ by simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]
      change C Msub.det * monomial (Finsupp.single i₀ τ) 1 = X i₀ ^ τ * C Msub.det
      rw [X_pow_eq_monomial, mul_comm]
    exact hcalc ▸ hmem_sum
  · rintro ⟨x, hx0, hxF⟩ T hT
    obtain ⟨i, hxi⟩ : ∃ i : Fin n, x i ≠ 0 := by
      by_contra! hall; exact hx0 (_root_.funext hall)
    obtain ⟨τ, hτ⟩ := (isInertiaForm_iff_forall_var hn).mp
      ((mem_inertiaFormIdeal_iff hn).mp hT) i
    let φ := specializeHomogeneousCoeff d F
    let ev : MvPolynomial (Fin n) (MvPolynomial (GenericHomogeneousIdx n d) ℤ) →+* L :=
      (aeval x).toRingHom.comp (map φ)
    have hev0 : ev (X i ^ τ * C T) = 0 := by
      rw [← RingHom.mem_ker]
      refine Ideal.span_le.mpr (by
        rintro _ ⟨k, rfl⟩
        change aeval x (map φ (genericHomogeneousPoly n d k)) = 0
        rw [map_specializeHomogeneousCoeff_genericHomogeneousPoly (hF k), hxF k]) hτ
    have hev_lhs : ev (X i ^ τ * C T) = x i ^ τ * algebraMap K L (φ T) := by
      change aeval x (map φ (X i ^ τ * C T)) = _; simp
    rw [hev_lhs, mul_eq_zero] at hev0
    exact (RingHom.injective (algebraMap K L))
      ((hev0.resolve_left (pow_ne_zero τ hxi)).trans (map_zero _).symm)

/-! ### 3. Equidimensional Case `r = n` and the Generic Multivariate Resultant -/

/-- In the equidimensional case `r = n` (`n > 0`), the inertia form ideal is nonzero. -/
theorem inertiaFormIdeal_ne_bot {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    inertiaFormIdeal n d hn ≠ ⊥ := by
  intro hbot
  let F : Fin n → MvPolynomial (Fin n) ℚ := fun k ↦ (X k : MvPolynomial (Fin n) ℚ) ^ d k
  have hF : ∀ k, (F k).IsHomogeneous (d k) := fun k ↦ isHomogeneous_X_pow k (d k)
  obtain ⟨x, hx0, hx⟩ :=
    (forall_specialize_inertiaForm_eq_zero_iff (L := AlgebraicClosure ℚ) hn hF).mp fun T hT ↦ by
      rw [hbot, Ideal.mem_bot] at hT; simp [hT]
  by_cases hd0 : ∃ k, d k = 0
  · obtain ⟨k, hk0⟩ := hd0; have := hx k; simp [F, hk0] at this
  · push Not at hd0
    exact hx0 (_root_.funext fun (m : Fin n) ↦ eq_zero_of_pow_eq_zero (by simpa [F] using hx m))

private lemma eq_zero_of_C_mem_inertiaFormIdeal {r n : ℕ} {d : Fin r → ℕ} (hn : 0 < n) {c : ℤ}
    (hc : C c ∈ inertiaFormIdeal n d hn) : c = 0 := by
  rwa [inertiaFormIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψCoeff,
    aeval_C, Algebra.algebraMap_eq_smul_one, zsmul_one, Int.cast_eq_zero] at hc

private lemma mem_inertiaFormIdeal_iff_mem_ker_rat {r n : ℕ} {d : Fin r → ℕ} (hn : 0 < n)
    (T : MvPolynomial (GenericHomogeneousIdx n d) ℤ) :
    T ∈ inertiaFormIdeal n d hn ↔
      map (algebraMap ℤ ℚ) T ∈ RingHom.ker (ψCoeff ℚ d ⟨0, hn⟩).toRingHom := by
  have hcomp : (map (algebraMap ℤ ℚ)).comp (ψCoeff ℤ d ⟨0, hn⟩).toRingHom =
      (ψCoeff ℚ d ⟨0, hn⟩).toRingHom.comp (map (algebraMap ℤ ℚ)) := by
    refine ringHom_ext' (RingHom.ext_int _ _) fun idx ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, ψCoeff,
      aeval_X, ψCoeffVal]
    by_cases h : idx.2.val = Finsupp.single ⟨0, hn⟩ (d idx.1)
    · simp only [h, ↓reduceDIte, map_neg, map_sum, neg_inj]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hα : α.val = Finsupp.single ⟨0, hn⟩ (d idx.1) <;> simp [hα]
    · simp [h]
  have hmap := RingHom.congr_fun hcomp T
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
  simp only [inertiaFormIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hmap]
  exact ⟨fun h ↦ by rw [h, map_zero],
    fun h ↦ map_injective _ (algebraMap ℤ ℚ).injective_int (h.trans (map_zero _).symm)⟩

private noncomputable def jacGen {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    SpecVar n d ⟨0, hn⟩ → MvPolynomial (SpecVar n d ⟨0, hn⟩) ℚ
  | Sum.inl c => X (Sum.inl c)
  | Sum.inr k => ψCoeff ℚ d ⟨0, hn⟩ (X (pureIdx d ⟨0, hn⟩ k.val))

private lemma jacGen_inl {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (c : CoeffOther n d ⟨0, hn⟩) :
    jacGen hn d (Sum.inl c) = X (Sum.inl c) := rfl

private noncomputable def jacMatrix {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    Matrix (VarOther n ⟨0, hn⟩) (VarOther n ⟨0, hn⟩) (MvPolynomial (SpecVar n d ⟨0, hn⟩) ℚ) :=
  Matrix.of fun k j ↦ pderiv (Sum.inr j) (jacGen hn d (Sum.inr k))

private lemma det_jacMatrix_ne_zero {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ k, 0 < d k) :
    (jacMatrix hn d).det ≠ 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let αMix : VarOther n i₀ → Fin n →₀ ℕ :=
    fun k ↦ Finsupp.single i₀ (d k.val - 1) + Finsupp.single k.val 1
  have hαdeg : ∀ k : VarOther n i₀, (αMix k).degree = d k.val := fun k ↦ by
    have := hd k.val; simp only [αMix, map_add, Finsupp.degree_single]; omega
  have hαne : ∀ k : VarOther n i₀, αMix k ≠ Finsupp.single i₀ (d k.val) := fun k h ↦ by
    have := congrArg (fun f : Fin n →₀ ℕ ↦ f k.val) h
    rw [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne k.property, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne k.property] at this
    omega
  let cMix : VarOther n i₀ → CoeffOther n d i₀ := fun k ↦ ⟨⟨k.val, ⟨αMix k, hαdeg k⟩⟩, hαne k⟩
  let pt : SpecVar n d i₀ → ℚ := fun v ↦
    Sum.casesOn v (fun c ↦ if c ∈ Set.range cMix then -1 else 0) (fun _ ↦ 0)
  have heval_entry : ∀ k j : VarOther n i₀,
      eval pt (jacMatrix hn d k j) = if k = j then 1 else 0 := fun k j ↦ by
    change eval pt (pderiv (Sum.inr j) (ψCoeff ℚ d i₀ (X (pureIdx d i₀ k.val)))) = _
    rw [ψCoeff, aeval_X]; simp only [ψCoeffVal, pureIdx, ↓reduceDIte, map_neg, map_sum]
    rw [Finset.sum_eq_single ⟨αMix k, hαdeg k⟩]
    · simp only [hαne k, ↓reduceDIte]
      have hprod : (∏ m : VarOther n i₀,
          (X (Sum.inr m) : MvPolynomial (SpecVar n d i₀) ℚ) ^ (αMix k m.val)) = X (Sum.inr k) := by
        rw [Finset.prod_eq_single k (fun m _ hmk ↦ by
          have hmk' : m.val ≠ k.val := fun h ↦ hmk (Subtype.ext h)
          rw [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne m.property,
            Finsupp.single_eq_of_ne hmk', zero_add, pow_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne k.property, Finsupp.single_eq_same,
          zero_add, pow_one]
      rw [hprod]
      have hmem : (⟨⟨k.val, ⟨αMix k, hαdeg k⟩⟩, hαne k⟩ : CoeffOther n d i₀) ∈ Set.range cMix :=
        ⟨k, rfl⟩
      have hp0 : (pderiv (Sum.inr j))
          (X (Sum.inl ⟨⟨k.val, ⟨αMix k, hαdeg k⟩⟩, hαne k⟩) :
            MvPolynomial (SpecVar n d i₀) ℚ) = 0 := by
        rw [pderiv_X, Pi.single_eq_of_ne (by simp)]
      have hpt : eval pt (X (Sum.inl ⟨⟨k.val, ⟨αMix k, hαdeg k⟩⟩, hαne k⟩) :
          MvPolynomial (SpecVar n d i₀) ℚ) = -1 := by
        rw [eval_X]; change (if _ ∈ Set.range cMix then -1 else 0) = -1; simp [hmem]
      rw [Derivation.leibniz, hp0, smul_zero, add_zero, smul_eq_mul, pderiv_X, Pi.single_apply,
        map_mul, hpt]
      by_cases hkj : k = j <;> simp [hkj]
    · intro α _ hne
      by_cases hα : α.val = Finsupp.single i₀ (d k.val)
      · simp [hα]
      · simp only [hα, ↓reduceDIte]
        have hnotmem : (⟨⟨k.val, α⟩, hα⟩ : CoeffOther n d i₀) ∉ Set.range cMix := by
          rintro ⟨k', hk'⟩
          have hk_eq : k' = k := Subtype.ext (congrArg (fun c : CoeffOther n d i₀ ↦ c.val.1) hk')
          subst hk_eq
          exact hne (by simpa [cMix] using hk'.symm)
        have hp0 : (pderiv (Sum.inr j))
            (X (Sum.inl ⟨⟨k.val, α⟩, hα⟩) : MvPolynomial (SpecVar n d i₀) ℚ) = 0 := by
          rw [pderiv_X, Pi.single_eq_of_ne (by simp)]
        have hpt0 : eval pt (X (Sum.inl ⟨⟨k.val, α⟩, hα⟩) : MvPolynomial (SpecVar n d i₀) ℚ) =
            0 := by
          rw [eval_X]; change (if _ ∈ Set.range cMix then -1 else 0) = 0; simp [hnotmem]
        rw [Derivation.leibniz, hp0, smul_zero, add_zero, smul_eq_mul, map_mul, hpt0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmap : (eval pt).mapMatrix (jacMatrix hn d) = 1 := by
    ext k j; simpa [Matrix.one_apply] using heval_entry k j
  intro hdet0
  have h1 : ((eval pt).mapMatrix (jacMatrix hn d)).det = 1 := by rw [hmap, Matrix.det_one]
  have h0 : ((eval pt).mapMatrix (jacMatrix hn d)).det = 0 := by
    rw [← RingHom.map_det, hdet0, map_zero]
  exact one_ne_zero (h1.symm.trans h0)

private lemma injective_aeval_jacGen {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ k, 0 < d k) :
    Function.Injective (aeval (R := ℚ) (jacGen hn d)) := by
  rw [injective_iff_map_eq_zero]
  intro P₀ hP₀; by_contra hne0
  let Pred : ℕ → Prop := fun m ↦
    ∃ P : MvPolynomial (SpecVar n d ⟨0, hn⟩) ℚ, P ≠ 0 ∧ P.totalDegree = m ∧
      aeval (jacGen hn d) P = 0
  have hex : ∃ m, Pred m := ⟨P₀.totalDegree, P₀, hne0, rfl, hP₀⟩
  classical
  obtain ⟨P, hPne, hPdeg, hPev⟩ := Nat.find_spec hex
  have hm0_pos : 0 < Nat.find hex := by
    by_contra hm0
    have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hPne (by rw [hPC, hc, map_zero])
    rw [hPC, aeval_C] at hPev
    exact hc0 ((algebraMap ℚ _).injective (hPev.trans (map_zero _).symm))
  obtain ⟨s, hs_mem, hs_deg⟩ : ∃ s ∈ P.support, s.degree = Nat.find hex := by
    obtain ⟨s, hs_mem, hsup⟩ :=
      Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hPne) fun t ↦ t.sum fun _ e ↦ e
    exact ⟨s, hs_mem, by change s.sum (fun _ e ↦ e) = _; rw [← hsup, ← totalDegree, hPdeg]⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : SpecVar n d ⟨0, hn⟩, 0 < s u₀ := by
    by_contra! hall0
    have : s.degree = 0 := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_eq_zero fun u _ ↦ Nat.eq_zero_of_le_zero (hall0 u)
    omega
  have hpdu₀_ne : pderiv u₀ P ≠ 0 := fun hp0 ↦ by
    let s' : SpecVar n d ⟨0, hn⟩ →₀ ℕ := s - Finsupp.single u₀ 1
    have hext : (pderiv u₀ P).coeff s' = 0 := by rw [hp0]; rfl
    have hadd : s' + Finsupp.single u₀ 1 = s := by
      ext v; by_cases hv : v = u₀
      · subst hv; simp [s']; omega
      · simp [s', Finsupp.single_eq_of_ne hv]
    rw [coeff_pderiv, hadd] at hext
    exact mul_ne_zero (mem_support_iff.mp hs_mem) (Nat.cast_add_one_ne_zero (s' u₀)) hext
  have hevu₀_ne : aeval (jacGen hn d) (pderiv u₀ P) ≠ 0 := fun hQev ↦
    Nat.find_min hex (by have := totalDegree_pderiv_le u₀ P; omega) ⟨_, hpdu₀_ne, rfl, hQev⟩
  let vec : VarOther n ⟨0, hn⟩ → MvPolynomial (SpecVar n d ⟨0, hn⟩) ℚ :=
    fun k ↦ aeval (jacGen hn d) (pderiv (Sum.inr k) P)
  have hJvec : (jacMatrix hn d)ᵀ.mulVec vec = 0 := by
    refine _root_.funext fun j ↦ ?_
    have hchain := congrArg (pderiv (Sum.inr j)) hPev
    rw [pderiv_aeval, map_zero, Fintype.sum_sum_type] at hchain
    have hinl : (∑ c : CoeffOther n d ⟨0, hn⟩, aeval (jacGen hn d) (pderiv (Sum.inl c) P) *
        pderiv (Sum.inr j) (jacGen hn d (Sum.inl c))) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [jacGen_inl]; simp [pderiv_X]
    rw [hinl, zero_add] at hchain
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacMatrix, Matrix.of_apply,
      vec, Pi.zero_apply]
    rw [Finset.sum_congr rfl (fun x _ ↦ mul_comm _ _), hchain]
  have hvec0 : ∀ k : VarOther n ⟨0, hn⟩, vec k = 0 := fun k ↦ by
    have hadj := congrArg (jacMatrix hn d)ᵀ.adjugate.mulVec hJvec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    exact (mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj k)
      ).resolve_left (det_jacMatrix_ne_zero hn hd)
  rcases u₀ with c₀ | k₀
  · have hchain := congrArg (pderiv (Sum.inl c₀)) hPev
    rw [pderiv_aeval, map_zero, Fintype.sum_sum_type] at hchain
    have hinr : (∑ k : VarOther n ⟨0, hn⟩, aeval (jacGen hn d) (pderiv (Sum.inr k) P) *
        pderiv (Sum.inl c₀) (jacGen hn d (Sum.inr k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [show aeval _ _ = vec k from rfl, hvec0 k, zero_mul]
    rw [hinr, add_zero, Finset.sum_eq_single c₀ (fun c _ hne ↦ by
      have hne' : (Sum.inl c : SpecVar n d ⟨0, hn⟩) ≠ Sum.inl c₀ := fun h ↦ hne (Sum.inl.inj h)
      rw [jacGen_inl]; simp [pderiv_X, Pi.single_eq_of_ne hne'])
      (fun h ↦ (h (Finset.mem_univ _)).elim), jacGen_inl] at hchain
    exact hevu₀_ne (by simpa [pderiv_X] using hchain)
  · exact hevu₀_ne (hvec0 k₀)

private lemma card_genericHomogeneousIdx_eq_succ {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    Fintype.card (GenericHomogeneousIdx n d) = Fintype.card (SpecVar n d ⟨0, hn⟩) + 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let eA : GenericHomogeneousIdx n d ≃ CoeffOther n d i₀ ⊕ Fin n :=
    { toFun := fun idx ↦ if h : idx.2.val = Finsupp.single i₀ (d idx.1) then Sum.inr idx.1
        else Sum.inl ⟨idx, h⟩
      invFun := Sum.elim Subtype.val (pureIdx d i₀)
      left_inv := fun ⟨k, α⟩ ↦ by
        by_cases h : α.val = Finsupp.single i₀ (d k)
        · simp only [h, ↓reduceDIte]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext h.symm))
        · simp [h]
      right_inv := fun x ↦ by
        rcases x with c | k
        · simp only [Sum.elim_inl, c.property, ↓reduceDIte]
        · simp only [Sum.elim_inr, pureIdx, ↓reduceDIte] }
  let eFin : Fin n ≃ Option (VarOther n i₀) :=
    { toFun := fun j ↦ if hj : j = i₀ then none else some ⟨j, hj⟩
      invFun := fun o ↦ o.elim i₀ Subtype.val
      left_inv := fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨j, hj⟩
        · simp
        · simp [hj] }
  rw [Fintype.card_congr eA, Fintype.card_sum, Fintype.card_congr eFin, Fintype.card_option,
    Fintype.card_sum, add_assoc]

private lemma height_ker_ψCoeff_rat_le_one {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (hd : ∀ k, 0 < d k) :
    (RingHom.ker (ψCoeff ℚ d ⟨0, hn⟩).toRingHom).height ≤ 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let PQ : Ideal (MvPolynomial (GenericHomogeneousIdx n d) ℚ) :=
    RingHom.ker (ψCoeff ℚ d i₀).toRingHom
  have : PQ.IsPrime := RingHom.ker_isPrime _
  let Qring := MvPolynomial (GenericHomogeneousIdx n d) ℚ ⧸ PQ
  let embed : SpecVar n d i₀ → GenericHomogeneousIdx n d
    | Sum.inl c => c.val
    | Sum.inr k => pureIdx d i₀ k.val
  let gQ : SpecVar n d i₀ → Qring := fun u ↦ Ideal.Quotient.mk PQ (X (embed u))
  let liftHom : Qring →ₐ[ℚ] MvPolynomial (SpecVar n d i₀) ℚ :=
    Ideal.Quotient.liftₐ PQ (ψCoeff ℚ d i₀) fun _ h ↦ h
  have hcomp_alg : liftHom.comp (aeval gQ) = aeval (jacGen hn d) := algHom_ext fun u ↦ by
    simp only [AlgHom.comp_apply, aeval_X, gQ]
    change ψCoeff ℚ d i₀ (X (embed u)) = jacGen hn d u
    rcases u with c | k
    · rw [ψCoeff, aeval_X]; simp only [embed, jacGen, ψCoeffVal, c.property, ↓reduceDIte]
    · rfl
  have hinjQ : Function.Injective (aeval (R := ℚ) gQ) := fun p q hpq ↦
    injective_aeval_jacGen hn hd (by simpa [← hcomp_alg] using congrArg liftHom hpq)
  have htr := trdeg_le_of_injective (aeval gQ) hinjQ
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype] at htr
  have hnat : Fintype.card (SpecVar n d i₀) ≤ (Algebra.trdeg ℚ Qring).toNat := by
    simpa using Cardinal.toNat_le_toNat htr (trdeg_lt_aleph0_of_finiteType (R := ℚ) (S := Qring))
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℚ PQ
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, card_genericHomogeneousIdx_eq_succ hn d,
    TauCeti.ringKrullDim_eq_toNat_trdeg ℚ Qring] at hsum
  change PQ.height ≤ 1
  cases hht : PQ.height with
  | top =>
    rw [hht] at hsum
    have hbot2 : (↑(⊤ : ℕ∞) : WithBot ℕ∞) + ↑(Algebra.trdeg ℚ Qring).toNat = ⊤ := rfl
    rw [hbot2] at hsum
    exact False.elim (ENat.top_ne_natCast _ (WithBot.coe_injective hsum))
  | coe ht_nat =>
    have hnat_eq : ht_nat + (Algebra.trdeg ℚ Qring).toNat =
        Fintype.card (SpecVar n d i₀) + 1 := by
      rw [hht] at hsum; exact_mod_cast hsum
    exact_mod_cast (by omega : ht_nat ≤ 1)

private lemma exists_int_mul_eq_map_int {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ (m : ℕ), m ≠ 0 ∧ ∃ P₀ : MvPolynomial σ ℤ,
      C (m : ℚ) * P = map (algebraMap ℤ ℚ) P₀ := by
  classical
  let m : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  refine ⟨m, Finset.prod_ne_zero_iff.mpr fun s _ ↦ (P.coeff s).den_nz,
    ∑ s ∈ P.support, monomial s ((P.coeff s).num * ↑(m / (P.coeff s).den)), ?_⟩
  ext s; rw [coeff_C_mul, coeff_map, coeff_sum]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts.symm])
      (fun h ↦ (h hs).elim), coeff_monomial]
    simp only [↓reduceIte]
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun t ↦ (P.coeff t).den) hs
    have hm_eq : m = (P.coeff s).den * q := hq
    rw [Nat.div_eq_of_eq_mul_right (P.coeff s).pos hm_eq, hm_eq]; push_cast
    calc ((P.coeff s).den : ℚ) * q * P.coeff s = q * (P.coeff s * (P.coeff s).den) := by ring
      _ = q * (P.coeff s).num := by rw [Rat.mul_den_eq_num]
      _ = (P.coeff s).num * q := mul_comm _ _
  · have hPs0 : P.coeff s = 0 := Classical.not_not.mp (mt mem_support_iff.mpr hs)
    rw [hPs0, mul_zero, Finset.sum_eq_zero fun t ht ↦ by
      simp [coeff_monomial, (ne_of_mem_of_not_mem ht hs).symm], map_zero]

/-- **Principality of the equidimensional inertia form ideal**: for `n > 0` and positive degrees
`d : Fin n → ℕ`, there exists a nonzero polynomial `R` over `ℤ` generating
`inertiaFormIdeal n d hn`. -/
theorem exists_ne_zero_span_eq_inertiaFormIdeal {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (hd : ∀ k, 0 < d k) :
    ∃ R : MvPolynomial (GenericHomogeneousIdx n d) ℤ,
      R ≠ 0 ∧ inertiaFormIdeal n d hn = Ideal.span {R} := by
  let A := GenericHomogeneousIdx n d
  let I := inertiaFormIdeal n d hn
  have hI_prime : I.IsPrime := isPrime_inertiaFormIdeal d hn
  obtain ⟨y, hyI, hy0⟩ : ∃ y ∈ I, y ≠ 0 := by
    by_contra! hall; exact inertiaFormIdeal_ne_bot hn d ((Submodule.eq_bot_iff _).mpr hall)
  obtain ⟨f, hf_prime, ⟨u, hu⟩⟩ := UniqueFactorizationMonoid.exists_prime_factors y hy0
  have hprod_mem : f.prod ∈ I := by
    rw [← hu] at hyI; simpa using I.mul_mem_right (↑u⁻¹ : MvPolynomial A ℤ) hyI
  obtain ⟨R, hRf, hRI⟩ := (hI_prime.multiset_prod_mem_iff_exists_mem f).mp hprod_mem
  have hR_prime : Prime R := hf_prime R hRf
  refine ⟨R, hR_prime.ne_zero,
    le_antisymm (fun T hTI ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hRI))⟩
  let φ : MvPolynomial A ℤ →+* MvPolynomial A ℚ := map (algebraMap ℤ ℚ)
  have hφ_inj : Function.Injective φ := map_injective _ (algebraMap ℤ ℚ).injective_int
  let PQ : Ideal (MvPolynomial A ℚ) := RingHom.ker (ψCoeff ℚ d ⟨0, hn⟩).toRingHom
  have hPQ_prime : PQ.IsPrime := RingHom.ker_isPrime _
  have hφR_mem : φ R ∈ PQ := (mem_inertiaFormIdeal_iff_mem_ker_rat hn R).mp hRI
  have hφR_ne : φ R ≠ 0 := fun h ↦ hR_prime.ne_zero (hφ_inj (h.trans (map_zero _).symm))
  have hPQ_ht1 : PQ.height = 1 := by
    refine le_antisymm (height_ker_ψCoeff_rat_le_one hn hd) ?_
    have hbot_lt : (⊥ : Ideal (MvPolynomial A ℚ)) < PQ :=
      bot_lt_iff_ne_bot.mpr fun h ↦ hφR_ne (Ideal.mem_bot.mp (h ▸ hφR_mem))
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
  obtain ⟨g, hg_prime, hg_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (φ R) hφR_ne
  have hg_mem : g.prod ∈ PQ := by
    obtain ⟨ug, hug⟩ := hg_assoc; rw [← hug] at hφR_mem
    simpa using PQ.mul_mem_right (↑ug⁻¹ : MvPolynomial A ℚ) hφR_mem
  obtain ⟨Q, hQg, hQPQ⟩ := (hPQ_prime.multiset_prod_mem_iff_exists_mem g).mp hg_mem
  have hQ_prime : Prime Q := hg_prime Q hQg
  have hPQ_span : PQ = Ideal.span {Q} :=
    Ideal.eq_span_singleton_of_height_eq_one hPQ_ht1 hQPQ hQ_prime
  obtain ⟨H, hQH⟩ : Q ∣ φ R := (Multiset.dvd_prod hQg).trans hg_assoc.dvd
  obtain ⟨mQ, hmQ, Q₀, hQ₀⟩ := exists_int_mul_eq_map_int Q
  obtain ⟨mH, hmH, H₀, hH₀⟩ := exists_int_mul_eq_map_int H
  have hC_nat : ∀ k : ℕ, φ (C (k : ℤ)) = C (k : ℚ) := fun k ↦ by simp [φ]
  have hInt_eq : C ((mQ * mH : ℕ) : ℤ) * R = Q₀ * H₀ := hφ_inj <| by
    rw [map_mul, map_mul, hC_nat, Nat.cast_mul, C.map_mul, ← hQ₀, ← hH₀]
    change C (mQ : ℚ) * C (mH : ℚ) * φ R = (C (mQ : ℚ) * Q) * (C (mH : ℚ) * H)
    rw [hQH]; ring
  have hR_not_dvd_H₀ : ¬ R ∣ H₀ := by
    rintro ⟨W, rfl⟩
    have hc : C ((mQ * mH : ℕ) : ℤ) = Q₀ * W :=
      mul_right_cancel₀ hR_prime.ne_zero (hInt_eq.trans (by ring))
    have hφc : C (mQ : ℚ) * C (mH : ℚ) = (C (mQ : ℚ) * Q) * φ W := by
      have h1 := congrArg φ hc
      rwa [hC_nat, Nat.cast_mul, C.map_mul, map_mul, ← hQ₀] at h1
    exact hQ_prime.not_isUnit <| isUnit_of_dvd_unit
      ⟨C (mQ : ℚ) * φ W, by rw [Nat.cast_mul, C.map_mul, hφc]; ring⟩
      ((IsUnit.mk0 ((mQ * mH : ℕ) : ℚ) (by positivity)).map C)
  obtain ⟨U, hQ₀U⟩ := (hR_prime.dvd_or_dvd ⟨_, hInt_eq.symm.trans (mul_comm _ _)⟩).resolve_right
    hR_not_dvd_H₀
  have hφT_mem : φ T ∈ PQ := (mem_inertiaFormIdeal_iff_mem_ker_rat hn T).mp hTI
  rw [hPQ_span] at hφT_mem
  obtain ⟨G, hTG⟩ := Ideal.mem_span_singleton.mp hφT_mem
  obtain ⟨mG, hmG, G₀, hG₀⟩ := exists_int_mul_eq_map_int G
  have hT_eq : C ((mQ * mG : ℕ) : ℤ) * T = R * (U * G₀) := hφ_inj <| by
    rw [map_mul, map_mul, map_mul, hC_nat, Nat.cast_mul, C.map_mul]
    have hφQ₀ : C (mQ : ℚ) * Q = φ R * φ U := by rw [hQ₀, hQ₀U, map_mul]
    calc C (mQ : ℚ) * C (mG : ℚ) * φ T = (C (mQ : ℚ) * Q) * (C (mG : ℚ) * G) := by rw [hTG]; ring
      _ = φ R * (φ U * φ G₀) := by rw [hφQ₀, hG₀]; ring
  have hrel : IsRelPrime R (C ((mQ * mG : ℕ) : ℤ)) := fun u ⟨v, hv_eq⟩ ⟨w, hw⟩ ↦ by
    rcases hR_prime.irreducible.isUnit_or_isUnit hv_eq with hu | hv
    · exact hu
    · have hu_mem : u ∈ I := by
        have hRI' : u * v ∈ I := by rw [← hv_eq]; exact hRI
        simpa [mul_assoc] using I.mul_mem_right (↑hv.unit⁻¹ : MvPolynomial A ℤ) hRI'
      have hm0 := eq_zero_of_C_mem_inertiaFormIdeal hn (hw ▸ I.mul_mem_right w hu_mem)
      have := mul_ne_zero hmQ hmG; omega
  exact Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left ⟨U * G₀, hT_eq⟩)

/-- The equidimensional inertia form ideal (`r = n > 0`, `∀ k, 0 < d k`) is principal. -/
theorem isPrincipal_inertiaFormIdeal {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (hd : ∀ k, 0 < d k) : (inertiaFormIdeal n d hn).IsPrincipal :=
  let ⟨R, _, hR⟩ := exists_ne_zero_span_eq_inertiaFormIdeal hn hd
  ⟨R, hR.trans Ideal.submodule_span_eq⟩

/-- The **generic multivariate resultant** over `ℤ` for `n > 0` homogeneous forms in `n` variables
of positive degrees `d : Fin n → ℕ`, defined as a nonzero generator of `inertiaFormIdeal n d hn`
(unique up to sign `±1` in `MvPolynomial (GenericHomogeneousIdx n d) ℤ`). -/
noncomputable def genericMultivariateResultant {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) : MvPolynomial (GenericHomogeneousIdx n d) ℤ :=
  (exists_ne_zero_span_eq_inertiaFormIdeal hn hd).choose

/-- The generic multivariate resultant is nonzero. -/
theorem genericMultivariateResultant_ne_zero {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) : genericMultivariateResultant hn d hd ≠ 0 := by
  rw [genericMultivariateResultant]
  exact (exists_ne_zero_span_eq_inertiaFormIdeal hn hd).choose_spec.1

/-- The generic multivariate resultant generates `inertiaFormIdeal n d hn`. -/
theorem span_genericMultivariateResultant {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) :
    Ideal.span {genericMultivariateResultant hn d hd} = inertiaFormIdeal n d hn := by
  rw [genericMultivariateResultant]
  exact (exists_ne_zero_span_eq_inertiaFormIdeal hn hd).choose_spec.2.symm

/-- The generic multivariate resultant belongs to `inertiaFormIdeal n d hn`. -/
theorem genericMultivariateResultant_mem_inertiaFormIdeal {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) :
    genericMultivariateResultant hn d hd ∈ inertiaFormIdeal n d hn :=
  span_genericMultivariateResultant hn d hd ▸ Ideal.mem_span_singleton_self _

/-- Uniqueness up to sign `±1` of generators of `inertiaFormIdeal n d hn` in
`MvPolynomial (GenericHomogeneousIdx n d) ℤ`. -/
theorem associated_genericMultivariateResultant_iff {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ k, 0 < d k) {R' : MvPolynomial (GenericHomogeneousIdx n d) ℤ} :
    Associated R' (genericMultivariateResultant hn d hd) ↔
      R' = genericMultivariateResultant hn d hd ∨
        R' = -genericMultivariateResultant hn d hd := by
  refine ⟨?_, fun h ↦ h.elim (fun hr ↦ hr ▸ Associated.refl _)
    (fun hr ↦ hr ▸ ⟨-1, by simp⟩)⟩
  rintro ⟨u, hu⟩
  let v : MvPolynomial (GenericHomogeneousIdx n d) ℤ := ↑u⁻¹
  have huv : (u : MvPolynomial (GenericHomogeneousIdx n d) ℤ) * v = 1 := Units.mul_inv u
  have hR' : R' = genericMultivariateResultant hn d hd * v := by
    rw [← hu, mul_assoc, huv, mul_one]
  have hdeg :
      (u : MvPolynomial (GenericHomogeneousIdx n d) ℤ).totalDegree + v.totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, huv, totalDegree_one]
  have hvC : v = C (v.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hunit : IsUnit (v.coeff 0) := isUnit_of_dvd_one ⟨constantCoeff ↑u, by
    have hc := congrArg constantCoeff huv
    rw [map_mul, map_one, hvC, constantCoeff_C, mul_comm] at hc; exact hc.symm⟩
  rcases Int.isUnit_iff.mp hunit with hc1 | hcm1
  · left; rw [hR', hvC, hc1, map_one, mul_one]
  · right; rw [hR', hvC, hcm1, map_neg, map_one, mul_neg, mul_one]

/-- Specialization of the generic multivariate resultant to a family
`F : Fin n → MvPolynomial (Fin n) R` of homogeneous polynomials of degrees `d`. -/
noncomputable def homogeneousResultant {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (hd : ∀ k, 0 < d k) (F : Fin n → MvPolynomial (Fin n) R) : R :=
  specializeHomogeneousCoeff d F (genericMultivariateResultant hn d hd)

theorem homogeneousResultant_def {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (d : Fin n → ℕ) (hd : ∀ k, 0 < d k) (F : Fin n → MvPolynomial (Fin n) R) :
    homogeneousResultant hn d hd F =
      specializeHomogeneousCoeff d F (genericMultivariateResultant hn d hd) := by
  rw [homogeneousResultant]

/-- Base-change naturality of `homogeneousResultant` along any ring homomorphism `φ : R →+* S`. -/
theorem map_homogeneousResultant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) (hd : ∀ k, 0 < d k)
    (F : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant hn d hd F) =
      homogeneousResultant hn d hd (fun k ↦ map φ (F k)) := by
  rw [homogeneousResultant_def, homogeneousResultant_def, ← RingHom.comp_apply,
    comp_specializeHomogeneousCoeff]

/-- **Macaulay's Homogeneous Resultant Vanishing Theorem**: for an algebraically closed extension
`L / K`, `n > 0`, positive degrees `d : Fin n → ℕ`, and homogeneous forms `F k` of degrees `d k`,
`homogeneousResultant hn d hd F = 0` if and only if `F` admits a common nonzero zero in
`Fin n → L`. -/
theorem homogeneousResultant_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ k, 0 < d k)
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ k, (F k).IsHomogeneous (d k)) :
    homogeneousResultant hn d hd F = 0 ↔
      ∃ x : Fin n → L, x ≠ 0 ∧ ∀ k, aeval x (F k) = 0 := by
  rw [← forall_specialize_inertiaForm_eq_zero_iff (L := L) hn hF]
  refine ⟨fun h0 T hT ↦ ?_,
    fun hall ↦ hall _ (genericMultivariateResultant_mem_inertiaFormIdeal hn d hd)⟩
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp (span_genericMultivariateResultant hn d hd ▸ hT)
  rw [homogeneousResultant_def] at h0; rw [map_mul, h0, zero_mul]

/-! ### 4. Homogeneous Components and the Affine/Infinity Multivariate Resultant -/

/-- Evaluating `projHomogenize m d f` on the hyperplane at infinity `Fin.cons 0 x` evaluates the
formal degree-`d` homogeneous component `homogeneousComponent d f` at `x`. -/
theorem aeval_cons_zero_projHomogenize {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {m : ℕ} (d : ℕ) (f : MvPolynomial (Fin m) R) (x : Fin m → S) :
    aeval (Fin.cons (0 : S) x) (projHomogenize m d f) = aeval x (homogeneousComponent d f) := by
  rw [projHomogenize_def, map_sum, Finset.sum_eq_single d]
  · rw [Nat.sub_self, pow_zero, mul_one, ← rename_homogeneousComponent, aeval_rename]
    rfl
  · intro j hj hjd; simp [zero_pow (by have := Finset.mem_range.mp hj; omega : d - j ≠ 0)]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- Scalar evaluation version of `aeval_cons_zero_projHomogenize`. -/
theorem eval_cons_zero_projHomogenize {R : Type*} [CommSemiring R] {m : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin m) R) (x : Fin m → R) :
    eval (Fin.cons (0 : R) x) (projHomogenize m d f) = eval x (homogeneousComponent d f) :=
  aeval_cons_zero_projHomogenize d f x

private lemma map_projHomogenize {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (m d : ℕ) (p : MvPolynomial (Fin m) R) :
    map φ (projHomogenize m d p) = projHomogenize m d (map φ p) := by
  rw [projHomogenize_def, projHomogenize_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul, map_pow, map_X, map_homogeneousComponent, map_rename]

private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ le_totalDegree ?_
  rw [mem_support_iff, coeff_map] at hs
  exact mem_support_iff.mpr fun h ↦ hs (by rw [h, map_zero])

/-- The **affine multivariate resultant** of `m + 1` inhomogeneous polynomials `f k` in `m`
variables of formal positive degrees `d k`, defined via `projHomogenize m (d k) (f k)`. -/
noncomputable def affineMultivariateResultant {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin (m + 1) → ℕ) (hd : ∀ k, 0 < d k) (f : Fin (m + 1) → MvPolynomial (Fin m) R) : R :=
  homogeneousResultant (Nat.succ_pos m) d hd fun k ↦ projHomogenize m (d k) (f k)

theorem affineMultivariateResultant_def {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin (m + 1) → ℕ) (hd : ∀ k, 0 < d k) (f : Fin (m + 1) → MvPolynomial (Fin m) R) :
    affineMultivariateResultant d hd f =
      homogeneousResultant (Nat.succ_pos m) d hd fun k ↦ projHomogenize m (d k) (f k) := by
  rw [affineMultivariateResultant]

/-- Base-change naturality of `affineMultivariateResultant` along a ring homomorphism
`φ : R →+* S`. -/
theorem map_affineMultivariateResultant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : ∀ k, 0 < d k)
    (f : Fin (m + 1) → MvPolynomial (Fin m) R) :
    φ (affineMultivariateResultant d hd f) =
      affineMultivariateResultant d hd fun k ↦ map φ (f k) := by
  rw [affineMultivariateResultant_def, affineMultivariateResultant_def, map_homogeneousResultant]
  congr 1; exact _root_.funext fun k ↦ map_projHomogenize φ m (d k) (f k)

/-- **Affine/Infinity Multivariate Resultant Vanishing Theorem**: for an algebraically closed
extension `L / K` and `m + 1` polynomials `f k` in `m` variables of total degrees `≤ d k`
(`d k > 0`), `affineMultivariateResultant d hd f = 0` if and only if either the formal degree-`d k`
homogeneous components `homogeneousComponent (d k) (f k)` share a nonzero zero in `Fin m → L` or
the polynomials `f k` share an affine zero in `Fin m → L`. -/
theorem affineMultivariateResultant_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {m : ℕ} {d : Fin (m + 1) → ℕ} (hd : ∀ k, 0 < d k)
    {f : Fin (m + 1) → MvPolynomial (Fin m) K} (hf : ∀ k, (f k).totalDegree ≤ d k) :
    affineMultivariateResultant d hd f = 0 ↔
      (∃ x : Fin m → L, x ≠ 0 ∧ ∀ k, aeval x (homogeneousComponent (d k) (f k)) = 0) ∨
        (∃ x : Fin m → L, ∀ k, aeval x (f k) = 0) := by
  rw [affineMultivariateResultant_def,
    homogeneousResultant_eq_zero_iff (L := L) (Nat.succ_pos m) hd
      (fun k ↦ isHomogeneous_projHomogenize m (d k) (f k))]
  constructor
  · rintro ⟨z, hz0, hz⟩
    by_cases hz_inf : z 0 = 0
    · left
      let x : Fin m → L := fun i ↦ z i.succ
      have hzx : z = Fin.cons 0 x := by ext j; exact Fin.cases hz_inf (fun _ ↦ rfl) j
      refine ⟨x, fun hx ↦ hz0 (by rw [hzx, hx]; ext j; exact Fin.cases rfl (fun _ ↦ rfl) j),
        fun k ↦ ?_⟩
      have hzk := hz k; rwa [hzx, aeval_cons_zero_projHomogenize] at hzk
    · right
      refine ⟨fun i ↦ z i.succ / z 0, fun k ↦ ?_⟩
      have hmap_deg := (totalDegree_map_le (algebraMap K L) (f k)).trans (hf k)
      have hzk := hz k
      rw [aeval_def, ← eval_map, map_projHomogenize,
        eval_projHomogenize_of_ne_zero hmap_deg hz_inf, eval_map, ← aeval_def] at hzk
      exact (mul_eq_zero.mp hzk).resolve_left (pow_ne_zero (d k) hz_inf)
  · rintro (⟨x, hx0, hlead⟩ | ⟨x, haff⟩)
    · refine ⟨Fin.cons 0 x, fun h ↦ hx0 (_root_.funext fun (i : Fin m) ↦ congrFun h i.succ),
        fun k ↦ by rw [aeval_cons_zero_projHomogenize]; exact hlead k⟩
    · refine ⟨Fin.cons 1 x, fun h ↦ one_ne_zero (congrFun h 0), fun k ↦ ?_⟩
      have hmap_deg := (totalDegree_map_le (algebraMap K L) (f k)).trans (hf k)
      rw [aeval_def, ← eval_map, map_projHomogenize, eval_projHomogenize_cons_one hmap_deg,
        eval_map, ← aeval_def]
      exact haff k

/-! ### 5. Concrete `2 × 2` Linear Resultant Formula and Witnesses -/

private noncomputable abbrev linIdx (k i : Fin 2) : GenericHomogeneousIdx 2 ![1, 1] :=
  ⟨k, ⟨Finsupp.single i 1, by fin_cases k <;> simp⟩⟩

private noncomputable def detLinGeneric : MvPolynomial (GenericHomogeneousIdx 2 ![1, 1]) ℤ :=
  X (linIdx 0 1) * X (linIdx 1 0) - X (linIdx 0 0) * X (linIdx 1 1)

private lemma coeff_linear_fin_two {R : Type*} [CommRing R] (a b : R) (i : Fin 2) :
    (C a * (X 0 : MvPolynomial (Fin 2) R) + C b * X 1).coeff (Finsupp.single i 1) =
      if i = 0 then a else b := by
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun f ↦ f 0) h
  change AddMonoidAlgebra.coeff _ (Finsupp.single i 1) = _
  rw [AddMonoidAlgebra.coeff_add]
  change (C a * (X 0 : MvPolynomial (Fin 2) R)).coeff (Finsupp.single i 1) +
    (C b * (X 1 : MvPolynomial (Fin 2) R)).coeff (Finsupp.single i 1) = _
  rw [coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  fin_cases i <;> simp [h01, h01.symm]

private lemma eq_linIdx_of_mem {k : Fin 2}
    (α : {α : Fin 2 →₀ ℕ // α.degree = (![1, 1] : _ → ℕ) k}) :
    (⟨k, α⟩ : GenericHomogeneousIdx 2 ![1, 1]) = linIdx k 0 ∨
      (⟨k, α⟩ : GenericHomogeneousIdx 2 ![1, 1]) = linIdx k 1 := by
  have hsum : α.val 0 + α.val 1 = 1 := by
    fin_cases k <;> simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using α.property
  rcases (by omega : α.val 0 = 1 ∧ α.val 1 = 0 ∨ α.val 0 = 0 ∧ α.val 1 = 1) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)); ext j; fin_cases j <;> simp [h0, h1]
  · right; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)); ext j; fin_cases j <;> simp [h0, h1]

private lemma genericHomogeneousPoly_fin_two_one (k : Fin 2) :
    genericHomogeneousPoly 2 ![1, 1] k =
      C (X (linIdx k 0)) * X 0 + C (X (linIdx k 1)) * X 1 := by
  have heq : (Finset.univ : Finset {α : Fin 2 →₀ ℕ // α.degree = (![1, 1] : Fin 2 → ℕ) k}) =
      {⟨Finsupp.single 0 1, by fin_cases k <;> simp⟩,
        ⟨Finsupp.single 1 1, by fin_cases k <;> simp⟩} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases eq_linIdx_of_mem α with h | h <;> [left; right] <;>
      exact eq_of_heq (Sigma.ext_iff.mp h).2
  rw [genericHomogeneousPoly_def, heq, Finset.sum_pair]
  · dsimp only; rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, pow_one, pow_one]
  · intro h; have := congrArg (fun x : {α : Fin 2 →₀ ℕ // _} ↦ x.val 0) h; simp at this

private lemma detLinGeneric_mem_inertiaFormIdeal :
    detLinGeneric ∈ inertiaFormIdeal 2 ![1, 1] (by decide) := by
  rw [mem_inertiaFormIdeal_iff]; refine ⟨1, 1, ?_⟩
  have hid : (X 1 : MvPolynomial (Fin 2) (MvPolynomial (GenericHomogeneousIdx 2 ![1, 1]) ℤ)) ^ 1 *
      C detLinGeneric =
      C (X (linIdx 1 0)) * genericHomogeneousPoly 2 ![1, 1] 0 -
        C (X (linIdx 0 0)) * genericHomogeneousPoly 2 ![1, 1] 1 := by
    rw [genericHomogeneousPoly_fin_two_one 0, genericHomogeneousPoly_fin_two_one 1]
    simp only [detLinGeneric, map_sub, map_mul]; ring
  rw [hid]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(0 : Fin 2), rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(1 : Fin 2), rfl⟩))

private lemma genericMultivariateResultant_fin_two_one_eq_or_neg :
    let R := genericMultivariateResultant (by decide) ![1, 1] (by decide)
    R = detLinGeneric ∨ R = -detLinGeneric := by
  intro R
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp
    (span_genericMultivariateResultant (by decide) ![1, 1] (by decide) ▸
      detLinGeneric_mem_inertiaFormIdeal)
  change detLinGeneric = R * Q at hQ
  have hR0 : R ≠ 0 := genericMultivariateResultant_ne_zero (by decide) ![1, 1] (by decide)
  have hne01 : linIdx 0 0 ≠ linIdx 0 1 := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val 0) h; simp at this
  have hne01' : linIdx 0 0 ≠ linIdx 1 0 := fun h ↦ by
    have := congrArg Sigma.fst h; simp at this
  have hne11 : linIdx 1 1 ≠ linIdx 0 1 := fun h ↦ by
    have := congrArg Sigma.fst h; simp at this
  have hne11' : linIdx 1 1 ≠ linIdx 1 0 := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val 0) h; simp at this
  let π₂ : MvPolynomial (GenericHomogeneousIdx 2 ![1, 1]) ℤ →+* Polynomial ℤ :=
    eval₂Hom Polynomial.C fun idx ↦
      if idx = linIdx 0 1 ∨ idx = linIdx 1 0 then Polynomial.X else 1
  have hπ_det : π₂ detLinGeneric = Polynomial.X ^ 2 - 1 := by
    simp only [π₂, detLinGeneric, map_sub, map_mul, eval₂Hom_X', true_or, or_true, ↓reduceIte,
      hne01, hne01', hne11, hne11', or_self]; ring
  have hπ_deg : ∀ P : MvPolynomial (GenericHomogeneousIdx 2 ![1, 1]) ℤ,
      (π₂ P).natDegree ≤ P.totalDegree := fun P ↦ by
    classical
    conv_lhs => rw [P.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    dsimp only [π₂]; rw [eval₂Hom_monomial]
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun idx _ ↦ ?_).trans (le_totalDegree hs)
    by_cases hidx : idx = linIdx 0 1 ∨ idx = linIdx 1 0 <;> simp [hidx]
  have hroot : ∀ s : ℤ, s = 1 ∨ s = -1 → Polynomial.eval s (π₂ R) = 0 := fun s hs ↦ by
    let F : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      ![C 1 * X 0 + C (s : ℚ) * X 1, C (s : ℚ) * X 0 + C 1 * X 1]
    have hCX : ∀ (a : ℚ) (j : Fin 2), (C a * (X j : MvPolynomial (Fin 2) ℚ)).IsHomogeneous 1 :=
      fun a j ↦ by simpa using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X ℚ j)
    have hFh : ∀ k, (F k).IsHomogeneous ((![1, 1] : Fin 2 → ℕ) k) := fun k ↦ by
      fin_cases k <;> exact (hCX _ 0).add (hCX _ 1)
    have hFx : ∃ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 ∧ ∀ k, aeval x (F k) = 0 := by
      refine ⟨![-(s : AlgebraicClosure ℚ), 1], fun h ↦ one_ne_zero (congrFun h 1), fun k ↦ ?_⟩
      have hsq : (s : AlgebraicClosure ℚ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      fin_cases k
      · simp [F]
      · simp [F]; linear_combination -hsq
    have hsp0 : specializeHomogeneousCoeff ![1, 1] F R = 0 :=
      (forall_specialize_inertiaForm_eq_zero_iff (L := AlgebraicClosure ℚ) (by decide) hFh).mpr
        hFx R (genericMultivariateResultant_mem_inertiaFormIdeal (by decide) ![1, 1] (by decide))
    have hhom_eq : (Int.castRingHom ℚ).comp ((Polynomial.evalRingHom s).comp π₂) =
        specializeHomogeneousCoeff ![1, 1] F := by
      refine ringHom_ext' (RingHom.ext_int _ _) fun ⟨k, α⟩ ↦ ?_
      have hF0 : F 0 = C 1 * X 0 + C (s : ℚ) * X 1 := rfl
      have hF1 : F 1 = C (s : ℚ) * X 0 + C 1 * X 1 := rfl
      rcases eq_linIdx_of_mem α with h | h <;> rw [h] <;> fin_cases k
      · rw [RingHom.comp_apply, RingHom.comp_apply, specializeHomogeneousCoeff_X]
        dsimp only [π₂]; rw [eval₂Hom_X']; split_ifs with hite
        · exfalso; rcases hite with h' | h' <;> [exact hne01 h'; exact hne01' h']
        · simpa [hF0] using (coeff_linear_fin_two (1 : ℚ) s 0).symm
      · rw [RingHom.comp_apply, RingHom.comp_apply, specializeHomogeneousCoeff_X]
        dsimp only [π₂]; rw [eval₂Hom_X']; split_ifs with hite
        · simpa [hF1] using (coeff_linear_fin_two (s : ℚ) 1 0).symm
        · exfalso; exact hite (Or.inr rfl)
      · rw [RingHom.comp_apply, RingHom.comp_apply, specializeHomogeneousCoeff_X]
        dsimp only [π₂]; rw [eval₂Hom_X']; split_ifs with hite
        · simpa [hF0] using (coeff_linear_fin_two (1 : ℚ) s 1).symm
        · exfalso; exact hite (Or.inl rfl)
      · rw [RingHom.comp_apply, RingHom.comp_apply, specializeHomogeneousCoeff_X]
        dsimp only [π₂]; rw [eval₂Hom_X']; split_ifs with hite
        · exfalso; rcases hite with h' | h' <;> [exact hne11 h'; exact hne11' h']
        · simpa [hF1] using (coeff_linear_fin_two (s : ℚ) 1 1).symm
    exact Int.cast_injective ((RingHom.congr_fun hhom_eq R).trans hsp0)
  obtain ⟨S₁, hS₁⟩ := Polynomial.dvd_iff_isRoot.mpr (hroot 1 (Or.inl rfl))
  have hπR_ne0 : π₂ R ≠ 0 := fun h0 ↦ by
    have hmul := hπ_det.symm.trans (congrArg π₂ hQ)
    rw [map_mul, h0, zero_mul] at hmul; simpa using congrArg (Polynomial.eval 0) hmul
  have hS₁_ne0 : S₁ ≠ 0 := fun h ↦ hπR_ne0 (by rw [hS₁, h, mul_zero])
  obtain ⟨S₂, hS₂⟩ := Polynomial.dvd_iff_isRoot.mpr <| by
    have hr := hroot (-1) (Or.inr rfl)
    rw [hS₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
    have hneg : ((-1 : ℤ) - 1) = -2 := by decide
    rw [hneg] at hr; exact (mul_eq_zero.mp hr).resolve_left (by decide)
  have hS₂_ne0 : S₂ ≠ 0 := fun h ↦ hS₁_ne0 (by rw [hS₂, h, mul_zero])
  have hR_deg2 : 2 ≤ R.totalDegree := by
    refine le_trans ?_ (hπ_deg R)
    have hprod_eq : π₂ R = (Polynomial.X ^ 2 - 1) * S₂ := by
      rw [hS₁, hS₂]
      change (Polynomial.X - 1) * ((Polynomial.X - Polynomial.C (-1)) * S₂) = _
      simp only [map_neg, map_one]; ring
    have hX2_ne0 : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
      simpa using congrArg (Polynomial.eval 0) h
    have hX2_deg : (Polynomial.X ^ 2 - 1 : Polynomial ℤ).natDegree = 2 := by compute_degree!
    rw [hprod_eq, Polynomial.natDegree_mul hX2_ne0 hS₂_ne0, hX2_deg]; omega
  have hdet_deg : detLinGeneric.totalDegree ≤ 2 := by
    rw [detLinGeneric]
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  have hQ0 : Q ≠ 0 := fun h ↦ by
    simpa [h, hπ_det] using congrArg (Polynomial.eval 0 ∘ π₂) hQ
  rw [hQ, totalDegree_mul_of_isDomain hR0 hQ0] at hdet_deg
  have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [hQC] at hQ
  let pt : GenericHomogeneousIdx 2 ![1, 1] → ℤ :=
    fun idx ↦ if idx = linIdx 0 1 ∨ idx = linIdx 1 0 then 1 else 0
  have hev := congrArg (eval pt) hQ
  have hpt_det : eval pt detLinGeneric = 1 := by simp [pt, detLinGeneric, hne01, hne01']
  rw [hpt_det, map_mul, eval_C] at hev
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨eval pt R, by rw [hev, mul_comm]⟩) with hc1 | hcm1
  · left; rw [hQ, hc1, map_one, mul_one]
  · right
    have : detLinGeneric = -R := by rw [hQ, hcm1, map_neg, map_one, mul_neg, mul_one]
    rw [this, neg_neg]

/-- **Explicit `2 × 2` linear resultant formula**: for any commutative ring `R` and linear
polynomials `a₀ X₀ + b₀`, `a₁ X₀ + b₁` in one variable, their degree-`![1, 1]`
`affineMultivariateResultant` equals `a₀ * b₁ - b₀ * a₁` up to sign `±1`. -/
theorem affineMultivariateResultant_linear_fin_one_eq_or_neg {R : Type*} [CommRing R]
    (a₀ b₀ a₁ b₁ : R) (hd : ∀ k : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) k) :
    affineMultivariateResultant ![1, 1] hd ![C a₀ * X 0 + C b₀, C a₁ * X 0 + C b₁] =
        a₀ * b₁ - b₀ * a₁ ∨
      affineMultivariateResultant ![1, 1] hd ![C a₀ * X 0 + C b₀, C a₁ * X 0 + C b₁] =
        -(a₀ * b₁ - b₀ * a₁) := by
  let G : Fin 2 → MvPolynomial (Fin 2) R :=
    fun k ↦ projHomogenize 1 ((![1, 1] : Fin 2 → ℕ) k)
      ((![C a₀ * X 0 + C b₀, C a₁ * X 0 + C b₁] : Fin 2 → MvPolynomial (Fin 1) R) k)
  have hG : ∀ a b : R, projHomogenize 1 1 (C a * (X 0 : MvPolynomial (Fin 1) R) + C b) =
      C b * X 0 + C a * X 1 := fun a b ↦ by
    rw [projHomogenize_add, ← smul_eq_C_mul, projHomogenize_smul, projHomogenize_X (le_refl 1) 0,
      projHomogenize_C]
    simp [smul_eq_C_mul, add_comm]
  have hspec : specializeHomogeneousCoeff ![1, 1] G detLinGeneric = a₀ * b₁ - b₀ * a₁ := by
    rw [detLinGeneric, map_sub, map_mul, map_mul, specializeHomogeneousCoeff_X,
      specializeHomogeneousCoeff_X, specializeHomogeneousCoeff_X, specializeHomogeneousCoeff_X]
    dsimp only [linIdx]; rw [show G 0 = _ from hG a₀ b₀, show G 1 = _ from hG a₁ b₁]
    rw [coeff_linear_fin_two, coeff_linear_fin_two, coeff_linear_fin_two, coeff_linear_fin_two]
    simp
  rw [affineMultivariateResultant_def, homogeneousResultant_def]
  change specializeHomogeneousCoeff ![1, 1] G
    (genericMultivariateResultant (by decide) ![1, 1] (by decide)) = _ ∨ _
  rcases genericMultivariateResultant_fin_two_one_eq_or_neg with hpos | hneg
  · left; rw [hpos, hspec]
  · right; rw [hneg, map_neg, hspec]

/-- **Root-at-infinity witness**: viewing the nonzero constants `1` and `2` over `ℚ` as formal
degree-`1` polynomials (`d = ![1, 1]`), their `affineMultivariateResultant` vanishes (their
formal leading forms `0, 0` share the root `![1]` at infinity `[0 : 1]`) despite having no affine
root over any field extension `L / ℚ`. -/
theorem affineMultivariateResultant_linear_parallel_eq_zero {L : Type*} [Field L] [Algebra ℚ L] :
    let f : Fin 2 → MvPolynomial (Fin 1) ℚ := ![1, C 2]
    affineMultivariateResultant ![1, 1] (by decide) f = 0 ∧
      ¬ ∃ x : Fin 1 → L, ∀ k, aeval x (f k) = 0 := by
  intro f
  have hf_eq : f = ![C 0 * X 0 + C 1, C 0 * X 0 + C 2] := by
    ext k : 1; fin_cases k <;> simp [f]
  refine ⟨?_, ?_⟩
  · change affineMultivariateResultant ![1, 1] (by decide) f = 0; rw [hf_eq]
    rcases affineMultivariateResultant_linear_fin_one_eq_or_neg (0 : ℚ) 1 0 2 (by decide)
      with h | h <;> linarith
  · rintro ⟨x, hx⟩
    have h0 := congrArg (fun p ↦ aeval x p) (show f 0 = (1 : MvPolynomial (Fin 1) ℚ) from rfl)
    rw [hx 0, map_one] at h0; exact one_ne_zero h0.symm

/-- **Nonvanishing linear resultant witness**: for `f = ![X₀, 1]` over `ℤ` (formal degrees
`![1, 1]`), `affineMultivariateResultant ![1, 1] _ f` is `±1` and hence nonzero. -/
theorem affineMultivariateResultant_linear_intersecting_ne_zero :
    let res :=
      affineMultivariateResultant ![1, 1] (by decide) ![(X 0 : MvPolynomial (Fin 1) ℤ), 1]
    (res = 1 ∨ res = -1) ∧ res ≠ 0 := by
  intro res
  have hf : (![(X 0 : MvPolynomial (Fin 1) ℤ), 1] : Fin 2 → MvPolynomial (Fin 1) ℤ) =
      ![C 1 * X 0 + C 0, C 0 * X 0 + C 1] := by ext k : 1; fin_cases k <;> simp
  have hor : res = 1 ∨ res = -1 := by
    change affineMultivariateResultant ![1, 1] (by decide) ![X 0, 1] = 1 ∨ _; rw [hf]
    rcases affineMultivariateResultant_linear_fin_one_eq_or_neg (1 : ℤ) 0 0 1 (by decide)
      with h | h
    · left; simpa using h
    · right; simpa using h
  exact ⟨hor, by rcases hor with h | h <;> omega⟩

end MvPolynomial
