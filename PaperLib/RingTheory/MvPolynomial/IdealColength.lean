/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.RingTheory.Groebner.ZeroDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ideal Colength, Standard-Monomial Bases, and the Product-Colength Inequality

For an ideal `I : Ideal (MvPolynomial σ F)` over a field `F`, its colength
`MvPolynomial.idealColength` is the `F`-vector space dimension
`Module.finrank F (MvPolynomial σ F ⧸ I)`, and `MvPolynomial.IsFiniteColength` asserts
that `MvPolynomial σ F ⧸ I` is finite-dimensional over `F`.

Using standard-monomial bases and initial ideals, colength is preserved when passing to any
initial ideal `m.initialIdeal I`, and finite colength is closed under ideal multiplication in
finitely many variables. For ideals `H, K` of finite colength in `MvPolynomial (Fin m) F`
(`1 ≤ m`), the product-colength inequality asserts
`idealColength F (Fin m) (H * K) ^ (1 / (m : ℝ)) ≤`
`  idealColength F (Fin m) H ^ (1 / (m : ℝ)) + idealColength F (Fin m) K ^ (1 / (m : ℝ))`,
proved under standard Lean axioms via reduction to monomial ideals, staircase volumes, radial
simplex integration, and Minkowski's inequality in `L^m`.

## Main definitions

- `MvPolynomial.IsFiniteColength`: predicate that `MvPolynomial σ F ⧸ I` is
  finite-dimensional over `F`.
- `MvPolynomial.idealColength`: the `F`-vector space dimension
  `Module.finrank F (MvPolynomial σ F ⧸ I)`.
- `MvPolynomial.standardMonomialBasis`: the standard-monomial `F`-basis of
  `MvPolynomial σ F ⧸ I` associated with a monomial order `m`.

## Main results

- `MvPolynomial.isMonomialIdeal_initialIdeal`: `m.initialIdeal I` is a monomial ideal.
- `MvPolynomial.isFiniteColength_initialIdeal_iff`,
  `MvPolynomial.idealColength_initialIdeal_eq`: preservation of finite colength and
  colength under initial ideals.
- `MvPolynomial.isFiniteColength_mul`: closure of finite colength under ideal products.
- `MvPolynomial.idealColength_mul_rpow_le`: the product-colength inequality.

## References

- David A. Cox, John Little, and Donal O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate
  Texts in Mathematics, Springer, 2007, doi:10.1007/978-0-387-35651-8.
- David A. Cox, John Little, and Donal O'Shea, *Using Algebraic Geometry*, Graduate Texts in
  Mathematics 185, Springer, 2005, doi:10.1007/b138611.
- David Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics 150, Springer, 1995,
  doi:10.1007/978-1-4612-5350-1.
* Caihua Luo, Xu Song, Yilin Zeng, *Linear bound for commuting matrix algebra II*,
  arXiv:2611.11550 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped MonomialOrder

namespace MvPolynomial

/-! ### 1. Finite colength and colength basics -/

section ColengthBasics

variable (F σ : Type*) [Field F]

/-- An ideal `I : Ideal (MvPolynomial σ F)` has *finite colength* if `MvPolynomial σ F ⧸ I` is
finite-dimensional over `F`. -/
@[expose]
def IsFiniteColength (I : Ideal (MvPolynomial σ F)) : Prop :=
  FiniteDimensional F (MvPolynomial σ F ⧸ I)

/-- Definitional equality unfolding `IsFiniteColength`. -/
theorem isFiniteColength_def (I : Ideal (MvPolynomial σ F)) :
    IsFiniteColength F σ I = FiniteDimensional F (MvPolynomial σ F ⧸ I) := by
  rfl

/-- Characterization of `IsFiniteColength` as finite dimensionality of the quotient over `F`. -/
theorem isFiniteColength_iff (I : Ideal (MvPolynomial σ F)) :
    IsFiniteColength F σ I ↔ FiniteDimensional F (MvPolynomial σ F ⧸ I) := by
  rfl

/-- The *colength* of an ideal `I : Ideal (MvPolynomial σ F)` is the `F`-dimension of the quotient
`MvPolynomial σ F ⧸ I`. -/
@[expose]
noncomputable def idealColength (I : Ideal (MvPolynomial σ F)) : ℕ :=
  Module.finrank F (MvPolynomial σ F ⧸ I)

/-- Definitional formula for `idealColength` as `Module.finrank` of the quotient. -/
theorem idealColength_def (I : Ideal (MvPolynomial σ F)) :
    idealColength F σ I = Module.finrank F (MvPolynomial σ F ⧸ I) := by
  rfl

variable {F σ}

/-- The unit ideal `⊤` has finite colength. -/
@[simp]
theorem isFiniteColength_top : IsFiniteColength F σ (⊤ : Ideal (MvPolynomial σ F)) := by
  rw [isFiniteColength_iff]
  infer_instance

/-- The unit ideal `⊤` has colength `0`. -/
@[simp]
theorem idealColength_top : idealColength F σ (⊤ : Ideal (MvPolynomial σ F)) = 0 := by
  rw [idealColength_def]
  exact Module.finrank_zero_of_subsingleton

/-- Finite colength is upward-closed under ideal inclusion. -/
theorem isFiniteColength_of_le {I J : Ideal (MvPolynomial σ F)} (hIJ : I ≤ J)
    (hI : IsFiniteColength F σ I) : IsFiniteColength F σ J := by
  rw [isFiniteColength_iff] at hI ⊢
  let f : (MvPolynomial σ F ⧸ I) →ₗ[F] (MvPolynomial σ F ⧸ J) :=
    (Ideal.Quotient.factorₐ F hIJ).toLinearMap
  refine Module.Finite.of_surjective f fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x, rfl⟩

/-- Ideal colength is antitone under inclusion when the smaller ideal has finite colength. -/
theorem idealColength_le_of_le {I J : Ideal (MvPolynomial σ F)} (hI : IsFiniteColength F σ I)
    (hIJ : I ≤ J) : idealColength F σ J ≤ idealColength F σ I := by
  rw [idealColength_def, idealColength_def]
  rw [isFiniteColength_iff] at hI
  let f : (MvPolynomial σ F ⧸ I) →ₗ[F] (MvPolynomial σ F ⧸ J) :=
    (Ideal.Quotient.factorₐ F hIJ).toLinearMap
  refine f.finrank_le_finrank_of_surjective fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x, rfl⟩

/-- A finite-colength ideal has colength `0` if and only if it is the unit ideal `⊤`. -/
theorem idealColength_eq_zero_iff {I : Ideal (MvPolynomial σ F)} (hI : IsFiniteColength F σ I) :
    idealColength F σ I = 0 ↔ I = ⊤ := by
  rw [idealColength_def]
  rw [isFiniteColength_iff] at hI
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact Module.finrank_zero_of_subsingleton⟩
  have hsub : Subsingleton (MvPolynomial σ F ⧸ I) :=
    Module.finrank_zero_iff.mp h
  rw [Ideal.eq_top_iff_one]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)

end ColengthBasics

/-! ### 2. Standard-monomial basis and initial-ideal colength preservation -/

section InitialIdeal

variable {σ F : Type*} [Field F]

/-- Over a field `F`, the initial ideal `m.initialIdeal I` is a monomial ideal. -/
theorem isMonomialIdeal_initialIdeal (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    IsMonomialIdeal (m.initialIdeal I) :=
  isMonomialIdeal_iff.mpr fun _ hp α hα ↦
    (MonomialOrder.mem_initialIdeal_iff_forall_monomial.mp hp) α hα

/-- The standard-monomial `F`-basis of `MvPolynomial σ F ⧸ I` associated with a monomial order
`m`. -/
noncomputable def standardMonomialBasis (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    Module.Basis (m.standardMonomials I) F (MvPolynomial σ F ⧸ I) :=
  (m.isGroebnerBasis_self I).basisQuotient fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg

/-- Definitional unfolding of `standardMonomialBasis`. -/
theorem standardMonomialBasis_def (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    standardMonomialBasis m I =
      (m.isGroebnerBasis_self I).basisQuotient fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg := by
  rfl

/-- Evaluation of `standardMonomialBasis m I` at a standard exponent `c`. -/
@[simp]
theorem standardMonomialBasis_apply (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F))
    (c : m.standardMonomials I) :
    standardMonomialBasis m I c = Ideal.Quotient.mk I (monomial (c : σ →₀ ℕ) 1) := by
  rw [standardMonomialBasis_def]
  exact (m.isGroebnerBasis_self I).basisQuotient_apply _ c

/-- An ideal has finite colength if and only if its set of standard monomials with respect to `m`
is finite. -/
theorem isFiniteColength_iff_finite_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    IsFiniteColength F σ I ↔ (m.standardMonomials I).Finite := by
  rw [isFiniteColength_iff]
  exact MonomialOrder.moduleFinite_quotient_iff_finite_standardMonomials m I

/-- The colength of `I` equals the cardinality `(m.standardMonomials I).ncard`. -/
theorem idealColength_eq_ncard_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    idealColength F σ I = (m.standardMonomials I).ncard := by
  rw [idealColength_def]
  exact MonomialOrder.finrank_quotient_eq_ncard_standardMonomials m I

/-- Passing to an initial ideal `m.initialIdeal I` preserves finite colength. -/
@[simp]
theorem isFiniteColength_initialIdeal_iff (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    IsFiniteColength F σ (m.initialIdeal I) ↔ IsFiniteColength F σ I := by
  rw [isFiniteColength_iff_finite_standardMonomials m,
    isFiniteColength_iff_finite_standardMonomials m,
    MonomialOrder.standardMonomials_initialIdeal]

/-- Passing to an initial ideal `m.initialIdeal I` preserves ideal colength. -/
@[simp]
theorem idealColength_initialIdeal_eq (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ F)) :
    idealColength F σ (m.initialIdeal I) = idealColength F σ I := by
  rw [idealColength_eq_ncard_standardMonomials m, idealColength_eq_ncard_standardMonomials m,
    MonomialOrder.standardMonomials_initialIdeal]

/-- Over a commutative semiring without zero divisors, the product of initial ideals is contained
in the initial ideal of the product. -/
theorem initialIdeal_mul_le {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    (m : MonomialOrder σ) (H K : Ideal (MvPolynomial σ R)) :
    m.initialIdeal H * m.initialIdeal K ≤ m.initialIdeal (H * K) := by
  rw [MonomialOrder.initialIdeal_def, MonomialOrder.initialIdeal_def, Ideal.span_mul_span,
    Ideal.span_le]
  rintro _ ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
  dsimp only
  rw [← m.leadingTerm_mul]
  exact MonomialOrder.leadingTerm_mem_initialIdeal (Ideal.mul_mem_mul hh hk)

private lemma mem_standardMonomials_iff_notMem_monomialUpperSet (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ F)} (hI : IsMonomialIdeal I) {α : σ →₀ ℕ} :
    α ∈ m.standardMonomials I ↔ α ∉ (monomialUpperSet I : Set (σ →₀ ℕ)) := by
  rw [MonomialOrder.mem_standardMonomials_iff_monomial_notMem_initialIdeal,
    SetLike.mem_coe, mem_monomialUpperSet_iff]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hfI, hf0, hfa⟩ := MonomialOrder.monomial_mem_initialIdeal_iff.1 h
    exact monomial_one_mem_of_le hfa (hI.mem_iff.1 hfI _ (m.degree_mem_support hf0))
  · classical
    exact MonomialOrder.monomial_mem_initialIdeal_iff.2
      ⟨monomial α 1, h, monomial_eq_zero.not.2 one_ne_zero, by
        rw [m.degree_monomial (d := α) (1 : F),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 one_ne_zero)]⟩

/-- For a monomial ideal `I`, the standard monomials of `I` with respect to any monomial order `m`
are precisely the complement of `monomialUpperSet I`. -/
theorem standardMonomials_eq_compl_monomialUpperSet (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ F)} (hI : IsMonomialIdeal I) :
    m.standardMonomials I = (monomialUpperSet I : Set (σ →₀ ℕ))ᶜ := by
  ext α
  exact mem_standardMonomials_iff_notMem_monomialUpperSet m hI

private noncomputable def monomialBasisQuotient {I : Ideal (MvPolynomial σ F)}
    (hI : IsMonomialIdeal I) :
    Module.Basis ↥((monomialUpperSet I : Set (σ →₀ ℕ))ᶜ) F
      (MvPolynomial σ F ⧸ I) := by
  classical
  let U : Set (σ →₀ ℕ) := (monomialUpperSet I : Set (σ →₀ ℕ))ᶜ
  let e : restrictSupport F U ≃ₗ[F] MvPolynomial σ F ⧸ I := by
    refine LinearEquiv.ofBijective
      ((Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ (restrictSupport F U).subtype) ⟨?_, ?_⟩
    · intro p q hpq
      apply Subtype.ext
      have hsub : (p : MvPolynomial σ F) - q ∈ I := Ideal.Quotient.eq.1 hpq
      refine sub_eq_zero.1 (by_contra fun hne ↦ ?_)
      obtain ⟨α, hα⟩ := support_nonempty.2 hne
      have hαU : α ∈ U := by
        rcases Finset.mem_union.1 (support_sub σ _ _ hα) with hpα | hqα
        · exact (mem_restrictSupport_iff F).1 p.property hpα
        · exact (mem_restrictSupport_iff F).1 q.property hqα
      exact hαU (mem_monomialUpperSet_iff.2 (hI.mem_iff.1 hsub α hα))
    · intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      let r : MvPolynomial σ F := ∑ α ∈ f.support with α ∈ U, monomial α (f.coeff α)
      have hr : r ∈ restrictSupport F U := by
        rw [mem_restrictSupport_iff]
        intro α hα
        obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.1 (support_sum hα)
        rw [Finset.mem_singleton.1 (support_monomial_subset hαβ)]
        exact (Finset.mem_filter.1 hβ).2
      refine ⟨⟨r, hr⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
      rw [hI.mem_iff]
      intro α hα
      by_cases hαU : α ∈ U
      · exfalso
        have hrc : r.coeff α = f.coeff α := by
          simp only [r, coeff_sum, coeff_monomial, Finset.sum_ite_eq, Finset.mem_filter]
          split_ifs with h
          · rfl
          · exact (notMem_support_iff.1 fun haf ↦ h ⟨haf, hαU⟩).symm
        exact mem_support_iff.1 hα (by simp [hrc])
      · exact Set.notMem_compl_iff.1 hαU
  exact (basisRestrictSupport F U).map e

/-- A monomial ideal `I` has finite colength if and only if the complement of `monomialUpperSet I`
is finite. -/
theorem isFiniteColength_iff_finite_compl_monomialUpperSet
    {I : Ideal (MvPolynomial σ F)} (hI : IsMonomialIdeal I) :
    IsFiniteColength F σ I ↔ ((monomialUpperSet I : Set (σ →₀ ℕ))ᶜ).Finite := by
  let b := monomialBasisQuotient hI
  rw [isFiniteColength_iff]
  refine ⟨fun _ ↦ ?_, fun hfin ↦ ?_⟩
  · have : Finite ↥((monomialUpperSet I : Set (σ →₀ ℕ))ᶜ) :=
      (FiniteDimensional.fintypeBasisIndex b).finite
    exact Set.toFinite _
  · have : Finite ↥((monomialUpperSet I : Set (σ →₀ ℕ))ᶜ) := hfin.to_subtype
    exact Module.Finite.of_basis b

/-- For a monomial ideal `I`, `idealColength F σ I` equals the cardinality of the complement of
`monomialUpperSet I`. -/
theorem idealColength_eq_ncard_compl_monomialUpperSet
    {I : Ideal (MvPolynomial σ F)} (hI : IsMonomialIdeal I) :
    idealColength F σ I = ((monomialUpperSet I : Set (σ →₀ ℕ))ᶜ).ncard := by
  let b := monomialBasisQuotient hI
  rw [idealColength_def, Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]

end InitialIdeal

/-! ### 3. Closure of finite colength under ideal products -/

section ProductFinite

/-- If `H, K : Ideal (MvPolynomial σ F)` have finite colength in finitely many variables, then
so does `H * K`. -/
theorem isFiniteColength_mul {F σ : Type*} [Field F] [Finite σ]
    {H K : Ideal (MvPolynomial σ F)}
    (hH : IsFiniteColength F σ H) (hK : IsFiniteColength F σ K) :
    IsFiniteColength F σ (H * K) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let inst : LinearOrder σ :=
    LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let wf : WellFoundedGT σ := @Finite.to_wellFoundedGT σ ‹Finite σ› inst.toPreorder
  let m : MonomialOrder σ := @MonomialOrder.lex σ inst wf
  have hH_fin : (m.standardMonomials H).Finite :=
    (isFiniteColength_iff_finite_standardMonomials m H).1 hH
  have hK_fin : (m.standardMonomials K).Finite :=
    (isFiniteColength_iff_finite_standardMonomials m K).1 hK
  have hpow : ∀ i : σ, ∃ d : ℕ,
      monomial (Finsupp.single i d) (1 : F) ∈ m.initialIdeal (H * K) := by
    intro i
    obtain ⟨a, ha⟩ :=
      MonomialOrder.exists_monomial_single_mem_initialIdeal_of_finite_standardMonomials hH_fin i
    obtain ⟨b, hb⟩ :=
      MonomialOrder.exists_monomial_single_mem_initialIdeal_of_finite_standardMonomials hK_fin i
    refine ⟨a + b, initialIdeal_mul_le m H K ?_⟩
    rw [Finsupp.single_add]
    have hmul : monomial (Finsupp.single i a + Finsupp.single i b) (1 : F) =
        monomial (Finsupp.single i a) 1 * monomial (Finsupp.single i b) 1 := by
      rw [monomial_mul_monomial, mul_one]
    rw [hmul]
    exact Ideal.mul_mem_mul ha hb
  choose d hd using hpow
  rw [isFiniteColength_iff_finite_standardMonomials m]
  exact (MonomialOrder.finite_and_ncard_standardMonomials_le_prod hd).1

end ProductFinite

/-! ### 4. The product-colength inequality -/

section ProductColengthInequality

open MeasureTheory
open scoped ENNReal

private def unitCube (m : ℕ) (α : Fin m → ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (α i : ℝ) ((α i : ℝ) + 1)

private lemma measurableSet_unitCube (m : ℕ) (α : Fin m → ℕ) :
    MeasurableSet (unitCube m α) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_unitCube (m : ℕ) (α : Fin m → ℕ) :
    volume (unitCube m α) = 1 := by
  rw [unitCube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private lemma pairwise_disjoint_unitCube (m : ℕ) :
    Pairwise (fun α β ↦ Disjoint (unitCube m α) (unitCube m β)) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro x hxα hxβ
  apply hne
  ext i
  have h1 := hxα i (Set.mem_univ i)
  have h2 := hxβ i (Set.mem_univ i)
  have hf1 : ⌊x i⌋₊ = α i := Nat.floor_eq_iff (by linarith [h1.1]) |>.2 ⟨h1.1, h1.2⟩
  have hf2 : ⌊x i⌋₊ = β i := Nat.floor_eq_iff (by linarith [h2.1]) |>.2 ⟨h2.1, h2.2⟩
  exact hf1.symm.trans hf2

private def stdExpSet {F : Type*} [Field F] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) F)) : Set (Fin m → ℕ) :=
  {α | Finsupp.equivFunOnFinite.symm α ∉ (monomialUpperSet I : Set (Fin m →₀ ℕ))}

private def staircaseSet {F : Type*} [Field F] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) F)) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (fun i ↦ ⌊x i⌋₊) ∈ stdExpSet I}

private lemma staircaseSet_eq_biUnion {F : Type*} [Field F] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) F)) :
    staircaseSet I = ⋃ α ∈ stdExpSet I, unitCube m α := by
  ext x
  simp only [staircaseSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx0, hxS⟩
    refine ⟨fun i ↦ ⌊x i⌋₊, hxS, fun i _ ↦ ?_⟩
    exact ⟨Nat.floor_le (hx0 i), Nat.lt_floor_add_one (x i)⟩
  · rintro ⟨α, hα, hxα⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i ↦
      le_trans (Nat.cast_nonneg (α i)) (hxα i (Set.mem_univ i)).1
    have hfl : (fun i ↦ ⌊x i⌋₊) = α := by
      ext i
      have hi := hxα i (Set.mem_univ i)
      exact Nat.floor_eq_iff (hx0 i) |>.2 ⟨hi.1, hi.2⟩
    exact ⟨hx0, hfl ▸ hα⟩

private lemma finite_stdExpSet {F : Type*} [Field F] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) F)} (hI_mon : IsMonomialIdeal I)
    (hI_fin : IsFiniteColength F (Fin m) I) :
    (stdExpSet I).Finite := by
  have hfin : ((monomialUpperSet I : Set (Fin m →₀ ℕ))ᶜ).Finite :=
    (isFiniteColength_iff_finite_compl_monomialUpperSet hI_mon).1 hI_fin
  have hinj :
      Function.Injective (Finsupp.equivFunOnFinite.symm : (Fin m → ℕ) → Fin m →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm.injective
  exact hfin.preimage hinj.injOn

private lemma volume_staircaseSet {F : Type*} [Field F] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) F)} (hI_mon : IsMonomialIdeal I)
    (hI_fin : IsFiniteColength F (Fin m) I) :
    volume (staircaseSet I) = (idealColength F (Fin m) I : ℝ≥0∞) := by
  have hfin := finite_stdExpSet hI_mon hI_fin
  let S := hfin.toFinset
  have hS_eq : (S : Set (Fin m → ℕ)) = stdExpSet I := hfin.coe_toFinset
  rw [staircaseSet_eq_biUnion, ← hS_eq]
  have hdisj : (S : Set (Fin m → ℕ)).PairwiseDisjoint (unitCube m) :=
    fun α _ β _ hne ↦ pairwise_disjoint_unitCube m hne
  rw [Finset.set_biUnion_coe,
    measure_biUnion_finset hdisj (fun α _ ↦ measurableSet_unitCube m α)]
  have hsum : ∑ α ∈ S, volume (unitCube m α) = (S.card : ℝ≥0∞) := by
    simp [volume_unitCube]
  have hcard : S.card = idealColength F (Fin m) I := by
    rw [idealColength_eq_ncard_compl_monomialUpperSet hI_mon, ← Set.ncard_coe_finset, hS_eq]
    have hbij : stdExpSet I =
        Finsupp.equivFunOnFinite '' ((monomialUpperSet I : Set (Fin m →₀ ℕ))ᶜ) := by
      ext α
      constructor
      · intro hα; exact ⟨Finsupp.equivFunOnFinite.symm α, hα, by simp⟩
      · rintro ⟨β, hβ, rfl⟩
        rw [stdExpSet, Set.mem_ofPred_eq, Finsupp.equivFunOnFinite.symm_apply_apply]
        exact hβ
    rw [hbij, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.injective]
  rw [hsum, hcard]

private lemma zero_mem_stdExpSet {F : Type*} [Field F] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) F)} (hne : I ≠ ⊤) :
    (0 : Fin m → ℕ) ∈ stdExpSet I := by
  have hz : Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 := by ext i; simp
  rw [stdExpSet, Set.mem_ofPred_eq, hz, SetLike.mem_coe, mem_monomialUpperSet_iff, ← one_def]
  exact fun h1 ↦ hne ((Ideal.eq_top_iff_one I).2 h1)

private lemma nonempty_stdExpFinset {F : Type*} [Field F] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) F)} (hI_mon : IsMonomialIdeal I)
    (hI_fin : IsFiniteColength F (Fin m) I) (hne : I ≠ ⊤) :
    (finite_stdExpSet hI_mon hI_fin).toFinset.Nonempty :=
  ⟨0, (finite_stdExpSet hI_mon hI_fin).mem_toFinset.2 (zero_mem_stdExpSet hne)⟩

private noncomputable def radialBound {F : Type*} [Field F] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) F))
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) (u : Fin (d + 1) → ℝ) : ℝ :=
  (finite_stdExpSet hI_mon hI_fin).toFinset.sup'
    (nonempty_stdExpFinset hI_mon hI_fin hne)
    fun α ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ((α i : ℝ) + 1) / u i

private lemma radialBound_pos {F : Type*} [Field F] {d : ℕ}
    {I : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) {u : Fin (d + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    0 < radialBound I hI_mon hI_fin hne u := by
  have h0S : (0 : Fin (d + 1) → ℕ) ∈ (finite_stdExpSet hI_mon hI_fin).toFinset :=
    (finite_stdExpSet hI_mon hI_fin).mem_toFinset.2 (zero_mem_stdExpSet hne)
  have hlt : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin (d + 1) ↦ (((0 : Fin (d + 1) → ℕ) i : ℝ) + 1) / u i := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (by positivity) (hu i)
  exact lt_of_lt_of_le hlt (Finset.le_sup'
    (fun α ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ((α i : ℝ) + 1) / u i) h0S)

private lemma smul_mem_staircaseSet_iff {F : Type*} [Field F] {d : ℕ}
    {I : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) {u : Fin (d + 1) → ℝ} (hu : ∀ i, 0 < u i) {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ staircaseSet I ↔ t < radialBound I hI_mon hI_fin hne u := by
  unfold radialBound
  rw [Finset.lt_sup'_iff]
  simp only [Finset.lt_inf'_iff, Set.Finite.mem_toFinset, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨_, hfl⟩
    refine ⟨fun i ↦ ⌊t * u i⌋₊, hfl, fun i ↦ ?_⟩
    rw [lt_div_iff₀ (hu i)]
    exact Nat.lt_floor_add_one (t * u i)
  · rintro ⟨α, hα, hlt⟩
    refine ⟨fun i ↦ mul_nonneg ht (hu i).le, ?_⟩
    have hle : (fun i ↦ ⌊t * u i⌋₊) ≤ α := fun i ↦ by
      have hi := (lt_div_iff₀ (hu i)).1 (hlt i)
      have hfloor_lt : ⌊t * u i⌋₊ < α i + 1 := by
        rwa [Nat.floor_lt (mul_nonneg ht (hu i).le), Nat.cast_add, Nat.cast_one]
      exact Nat.lt_succ_iff.1 hfloor_lt
    intro hmem
    have hle_fs : Finsupp.equivFunOnFinite.symm (fun i ↦ ⌊t * u i⌋₊) ≤
        Finsupp.equivFunOnFinite.symm α := fun i ↦ hle i
    exact hα ((monomialUpperSet I).upper hle_fs hmem)

private lemma continuousOn_finset_sup' {α β : Type*} [TopologicalSpace α]
    {s : Set α} {t : Finset β} (ht : t.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ t, ContinuousOn (f b) s) :
    ContinuousOn (fun x ↦ t.sup' ht (fun b ↦ f b x)) s := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hb ht ih =>
    have hcons : (Finset.cons b t hb).Nonempty := ⟨b, Finset.mem_cons_self b t⟩
    have heq : (fun x ↦ (Finset.cons b t hb).sup' hcons (fun i ↦ f i x)) =
        fun x ↦ max (f b x) (t.sup' ht (fun i ↦ f i x)) := by
      ext x; rw [Finset.sup'_cons]
    rw [heq]
    exact (hf b (Finset.mem_cons_self b t)).sup
      (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private lemma continuousOn_finset_inf' {α β : Type*} [TopologicalSpace α]
    {s : Set α} {t : Finset β} (ht : t.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ t, ContinuousOn (f b) s) :
    ContinuousOn (fun x ↦ t.inf' ht (fun b ↦ f b x)) s := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hb ht ih =>
    have hcons : (Finset.cons b t hb).Nonempty := ⟨b, Finset.mem_cons_self b t⟩
    have heq : (fun x ↦ (Finset.cons b t hb).inf' hcons (fun i ↦ f i x)) =
        fun x ↦ min (f b x) (t.inf' ht (fun i ↦ f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact (hf b (Finset.mem_cons_self b t)).inf
      (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α]
    {t : Finset β} (ht : t.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ t, Measurable (f b)) :
    Measurable (fun x ↦ t.sup' ht (fun b ↦ f b x)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hb ht ih =>
    have hcons : (Finset.cons b t hb).Nonempty := ⟨b, Finset.mem_cons_self b t⟩
    have heq : (fun x ↦ (Finset.cons b t hb).sup' hcons (fun i ↦ f i x)) =
        fun x ↦ max (f b x) (t.sup' ht (fun i ↦ f i x)) := by
      ext x; rw [Finset.sup'_cons]
    rw [heq]
    exact (hf b (Finset.mem_cons_self b t)).max
      (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private lemma measurable_finset_inf' {α β : Type*} [MeasurableSpace α]
    {t : Finset β} (ht : t.Nonempty) (f : β → α → ℝ)
    (hf : ∀ b ∈ t, Measurable (f b)) :
    Measurable (fun x ↦ t.inf' ht (fun b ↦ f b x)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hb ht ih =>
    have hcons : (Finset.cons b t hb).Nonempty := ⟨b, Finset.mem_cons_self b t⟩
    have heq : (fun x ↦ (Finset.cons b t hb).inf' hcons (fun i ↦ f i x)) =
        fun x ↦ min (f b x) (t.inf' ht (fun i ↦ f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact (hf b (Finset.mem_cons_self b t)).min
      (ih fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))

private lemma continuousOn_radialBound {F : Type*} [Field F] {d : ℕ}
    {I : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) :
    ContinuousOn (radialBound I hI_mon hI_fin hne) {u : Fin (d + 1) → ℝ | ∀ i, 0 < u i} := by
  unfold radialBound
  refine continuousOn_finset_sup' _ _ fun α _ ↦ continuousOn_finset_inf' _ _ fun i _ ↦ ?_
  exact continuousOn_const.div (continuous_apply i).continuousOn fun u hu ↦ (hu i).ne'

private lemma radialBound_mul_le {F : Type*} [Field F] {d : ℕ}
    {H K : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hH_mon : IsMonomialIdeal H) (hK_mon : IsMonomialIdeal K)
    (hH_fin : IsFiniteColength F (Fin (d + 1)) H)
    (hK_fin : IsFiniteColength F (Fin (d + 1)) K)
    (hH_ne : H ≠ ⊤) (hK_ne : K ≠ ⊤)
    (hHK_fin : IsFiniteColength F (Fin (d + 1)) (H * K))
    (hHK_ne : H * K ≠ ⊤)
    {u : Fin (d + 1) → ℝ} (hu : ∀ i, 0 < u i) :
    radialBound (H * K) (hH_mon.mul hK_mon) hHK_fin hHK_ne u ≤
      radialBound H hH_mon hH_fin hH_ne u + radialBound K hK_mon hK_fin hK_ne u := by
  by_contra! hlt
  set t₁ := radialBound H hH_mon hH_fin hH_ne u
  set t₂ := radialBound K hK_mon hK_fin hK_ne u
  have ht₁ : 0 ≤ t₁ := (radialBound_pos hH_mon hH_fin hH_ne hu).le
  have ht₂ : 0 ≤ t₂ := (radialBound_pos hK_mon hK_fin hK_ne hu).le
  have h1_not : ¬ (t₁ • u ∈ staircaseSet H) := by
    rw [smul_mem_staircaseSet_iff hH_mon hH_fin hH_ne hu ht₁]
    exact lt_irrefl _
  have h2_not : ¬ (t₂ • u ∈ staircaseSet K) := by
    rw [smul_mem_staircaseSet_iff hK_mon hK_fin hK_ne hu ht₂]
    exact lt_irrefl _
  have h1_mem :
      Finsupp.equivFunOnFinite.symm (fun i ↦ ⌊t₁ * u i⌋₊) ∈ monomialUpperSet H := by
    by_contra hnot
    exact h1_not ⟨fun i ↦ mul_nonneg ht₁ (hu i).le, hnot⟩
  have h2_mem :
      Finsupp.equivFunOnFinite.symm (fun i ↦ ⌊t₂ * u i⌋₊) ∈ monomialUpperSet K := by
    by_contra hnot
    exact h2_not ⟨fun i ↦ mul_nonneg ht₂ (hu i).le, hnot⟩
  have hsum_mem : (t₁ + t₂) • u ∈ staircaseSet (H * K) :=
    (smul_mem_staircaseSet_iff (hH_mon.mul hK_mon) hHK_fin hHK_ne hu (add_nonneg ht₁ ht₂)).2 hlt
  have hmul_mem : Finsupp.equivFunOnFinite.symm (fun i ↦ ⌊(t₁ + t₂) * u i⌋₊) ∈
      monomialUpperSet (H * K) := by
    refine (hH_mon.mem_monomialUpperSet_mul_iff hK_mon).2 ⟨_, h1_mem, _, h2_mem, fun i ↦ ?_⟩
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [add_mul]
    refine Nat.le_floor ?_
    push_cast
    exact add_le_add (Nat.floor_le (mul_nonneg ht₁ (hu i).le))
      (Nat.floor_le (mul_nonneg ht₂ (hu i).le))
  exact hsum_mem.2 hmul_mem

private def openSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {θ | (∀ j, 0 < θ j) ∧ ∑ j, θ j < 1}

private def simplexDir {d : ℕ} (θ : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc θ (1 - ∑ j, θ j)

private def simplexMap {d : ℕ} (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  x (Fin.last d) • simplexDir (fun j : Fin d ↦ x j.castSucc)

private def simplexCyl (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | (fun j : Fin d ↦ x j.castSucc) ∈ openSimplex d ∧ 0 < x (Fin.last d)}

private def posOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ i, 0 < x i}

private lemma isOpen_posOrthant (m : ℕ) : IsOpen (posOrthant m) := by
  have heq : posOrthant m = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi (0 : ℝ) := by
    ext x; simp [posOrthant]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

private lemma isOpen_openSimplex (d : ℕ) : IsOpen (openSimplex d) := by
  have heq : openSimplex d =
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioi (0 : ℝ)) ∩
        {θ : Fin d → ℝ | ∑ j, θ j < 1} := by
    ext θ; simp [openSimplex]
  rw [heq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).inter
    (isOpen_lt (by fun_prop) continuous_const)

private lemma measurableSet_openSimplex (d : ℕ) : MeasurableSet (openSimplex d) :=
  (isOpen_openSimplex d).measurableSet

private lemma simplexDir_pos {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ openSimplex d) :
    ∀ i, 0 < simplexDir θ i := by
  intro i
  induction i using Fin.lastCases with
  | cast j => simpa [simplexDir] using hθ.1 j
  | last => simpa [simplexDir] using sub_pos.2 hθ.2

private lemma sum_simplexDir {d : ℕ} (θ : Fin d → ℝ) :
    ∑ i, simplexDir θ i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [simplexDir]

private lemma sum_simplexMap {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ∑ i, simplexMap x i = x (Fin.last d) := by
  simp only [simplexMap, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_simplexDir, mul_one]

private lemma simplexMap_injOn (d : ℕ) : Set.InjOn simplexMap (simplexCyl d) := by
  intro x hx y _hy hxy
  have ht : x (Fin.last d) = y (Fin.last d) := by
    rw [← sum_simplexMap x, ← sum_simplexMap y, hxy]
  have htpos : 0 < x (Fin.last d) := hx.2
  ext i
  induction i using Fin.lastCases with
  | cast j =>
    have hj := congrFun hxy j.castSucc
    simp only [simplexMap, Pi.smul_apply, smul_eq_mul, simplexDir, Fin.snoc_castSucc] at hj
    rw [← ht] at hj
    exact mul_left_cancel₀ htpos.ne' hj
  | last => exact ht

private lemma simplexMap_mem_posOrthant {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ simplexCyl d) :
    simplexMap x ∈ posOrthant (d + 1) := fun i ↦
  mul_pos hx.2 (simplexDir_pos hx.1 i)

private lemma exists_simplexCyl_of_mem_posOrthant {d : ℕ} {y : Fin (d + 1) → ℝ}
    (hy : y ∈ posOrthant (d + 1)) :
    ∃ x ∈ simplexCyl d, simplexMap x = y := by
  let t := ∑ i, y i
  have ht : 0 < t := Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  let θ : Fin d → ℝ := fun j ↦ y j.castSucc / t
  have hθ : θ ∈ openSimplex d := by
    refine ⟨fun j ↦ div_pos (hy j.castSucc) ht, ?_⟩
    rw [← Finset.sum_div, div_lt_one ht]
    have hsplit : t = (∑ j : Fin d, y j.castSucc) + y (Fin.last d) := Fin.sum_univ_castSucc y
    linarith [hy (Fin.last d)]
  let x : Fin (d + 1) → ℝ := Fin.snoc θ t
  refine ⟨x, ⟨by simpa [x] using hθ, by simp [x, ht]⟩, ?_⟩
  ext i
  induction i using Fin.lastCases with
  | cast j =>
    simp [x, simplexMap, simplexDir, θ, mul_div_cancel₀ _ ht.ne']
  | last =>
    have hsplit : t = (∑ j : Fin d, y j.castSucc) + y (Fin.last d) := Fin.sum_univ_castSucc y
    have hsumθ : 1 - ∑ j : Fin d, θ j = y (Fin.last d) / t := by
      rw [← Finset.sum_div, one_sub_div ht.ne', hsplit, add_sub_cancel_left]
    simp [x, simplexMap, simplexDir, hsumθ, mul_div_cancel₀ _ ht.ne']

private noncomputable def simplexDeriv {d : ℕ} (x : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Fin.snoc
        (fun j : Fin d ↦ x (Fin.last d) * v j.castSucc + x j.castSucc * v (Fin.last d))
        (x (Fin.last d) * (- ∑ j : Fin d, v j.castSucc) +
          (1 - ∑ j : Fin d, x j.castSucc) * v (Fin.last d))
      map_add' := fun u v ↦ by
        ext i; induction i using Fin.lastCases with
        | cast j => simp; ring
        | last => simp [Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ by
        ext i; induction i using Fin.lastCases with
        | cast j => simp; ring
        | last => simp [← Finset.mul_sum]; ring }

private lemma hasFDerivAt_simplexMap {d : ℕ} (x : Fin (d + 1) → ℝ) :
    HasFDerivAt simplexMap (simplexDeriv x) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  let proj : Fin (d + 1) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) k
  induction i using Fin.lastCases with
  | cast j =>
    have hfun : (fun z : Fin (d + 1) → ℝ ↦ simplexMap z j.castSucc) =
        fun z ↦ z (Fin.last d) * z j.castSucc := by
      ext z; simp [simplexMap, simplexDir]
    rw [hfun]
    have hd := ((proj (Fin.last d)).hasFDerivAt (x := x)).mul
      ((proj j.castSucc).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v
    simp [proj, simplexDeriv, mul_comm, add_comm]
  | last =>
    have hfun : (fun z : Fin (d + 1) → ℝ ↦ simplexMap z (Fin.last d)) =
        fun z ↦ z (Fin.last d) * (1 - ∑ j : Fin d, z j.castSucc) := by
      ext z; simp [simplexMap, simplexDir]
    rw [hfun]
    have hsum : HasFDerivAt (fun z : Fin (d + 1) → ℝ ↦ 1 - ∑ j : Fin d, z j.castSucc)
        (- ∑ j : Fin d, proj j.castSucc) x := by
      have hs := HasFDerivAt.fun_sum fun (j : Fin d) (_ : j ∈ Finset.univ) ↦
        (proj j.castSucc).hasFDerivAt (x := x)
      simpa [proj] using (hasFDerivAt_const (1 : ℝ) x).fun_sub hs
    have hd := ((proj (Fin.last d)).hasFDerivAt (x := x)).mul hsum
    refine hd.congr_fderiv ?_
    ext v
    simp [proj, simplexDeriv, mul_comm]

private lemma det_simplexDeriv {d : ℕ} (x : Fin (d + 1) → ℝ) :
    (simplexDeriv x).det = (x (Fin.last d)) ^ d := by
  let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun w ↦ Fin.snoc (fun j : Fin d ↦ w j.castSucc) (∑ i, w i)
      map_add' := fun u v ↦ by
        ext i; induction i using Fin.lastCases with
        | cast j => simp
        | last => simp [Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext i; induction i using Fin.lastCases with
        | cast j => simp
        | last => simp [← Finset.mul_sum] }
  let B := Pi.basisFun ℝ (Fin (d + 1))
  have hL_tri : (LinearMap.toMatrix B B L).IsLowerTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    change (L (B j)) i = 0
    induction i using Fin.lastCases with
    | cast k =>
      have hk : k.castSucc ≠ j := ne_of_lt hij
      simp [L, B, Pi.basisFun_apply, Pi.single_apply, hk]
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
  have hL_det : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix B,
      Matrix.det_of_isLowerTriangular (LinearMap.toMatrix B B L) hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
    change (L (B i)) i = 1
    induction i using Fin.lastCases with
    | cast k => simp [L, B]
    | last => simp [L, B]
  have hcomp : L.comp (simplexDeriv x : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) =
      { toFun := fun v ↦ Fin.snoc
          (fun j : Fin d ↦ x (Fin.last d) * v j.castSucc + x j.castSucc * v (Fin.last d))
          (v (Fin.last d))
        map_add' := fun u v ↦ by
          ext i; induction i using Fin.lastCases with
          | cast j => simp; ring
          | last => simp
        map_smul' := fun c v ↦ by
          ext i; induction i using Fin.lastCases with
          | cast j => simp; ring
          | last => simp } := by
    ext v i
    induction i using Fin.lastCases with
    | cast j => simp [L, simplexDeriv]
    | last =>
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, L]
      rw [Fin.sum_univ_castSucc]
      simp only [ContinuousLinearMap.coe_coe, simplexDeriv, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
  let M : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    L.comp (simplexDeriv x : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ))
  have hM_def :
      M = L.comp (simplexDeriv x : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) := rfl
  have hM_tri : (LinearMap.toMatrix B B M).IsUpperTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    change (M (B j)) i = 0
    rw [hM_def, hcomp]
    induction i using Fin.lastCases with
    | cast k =>
      induction j using Fin.lastCases with
      | cast l =>
        have hkl : k ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hij
        simp [B, hkl]
      | last => exact absurd hij (not_lt_of_ge (Fin.castSucc_lt_last k).le)
    | last =>
      have hj : j < Fin.last d := hij
      simp [B, hj.ne]
  have hM_det : LinearMap.det M = (x (Fin.last d)) ^ d := by
    rw [← LinearMap.det_toMatrix B, Matrix.det_of_isUpperTriangular hM_tri]
    rw [Fin.prod_univ_castSucc]
    have hprod : ∏ j : Fin d, (LinearMap.toMatrix B B M) j.castSucc j.castSucc =
        (x (Fin.last d)) ^ d := by
      have hterm : ∀ j : Fin d, (LinearMap.toMatrix B B M) j.castSucc j.castSucc =
          x (Fin.last d) := fun j ↦ by
        rw [LinearMap.toMatrix_apply]
        change (M (B j.castSucc)) j.castSucc = _
        rw [hM_def, hcomp]
        simp [B, (Fin.castSucc_lt_last j).ne]
      simp [hterm]
    have hlast : (LinearMap.toMatrix B B M) (Fin.last d) (Fin.last d) = 1 := by
      rw [LinearMap.toMatrix_apply]
      change (M (B (Fin.last d))) (Fin.last d) = _
      rw [hM_def, hcomp]
      simp [B]
    rw [hprod, hlast, mul_one]
  have hmul_det : LinearMap.det M = LinearMap.det L * (simplexDeriv x).det := by
    rw [hM_def, LinearMap.det_comp]
  rw [hL_det, one_mul] at hmul_det
  exact hmul_det.symm.trans hM_det

private lemma volume_staircaseSet_eq_lintegral {F : Type*} [Field F] {d : ℕ}
    {I : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) :
    (idealColength F (Fin (d + 1)) I : ℝ≥0∞) =
      ENNReal.ofReal (1 / (d + 1 : ℝ)) *
        ∫⁻ θ in openSimplex d,
          ENNReal.ofReal
            ((radialBound I hI_mon hI_fin hne (simplexDir θ)) ^ (d + 1)) ∂volume := by
  classical
  let r : (Fin d → ℝ) → ℝ := fun θ ↦ radialBound I hI_mon hI_fin hne (simplexDir θ)
  let S_set : Set (Fin (d + 1) → ℝ) :=
    {x ∈ simplexCyl d | x (Fin.last d) < r (fun j : Fin d ↦ x j.castSucc)}
  -- Step 1: Measurability of the radial subgraph `S_set` in the simplex cylinder.
  have hS_meas : MeasurableSet S_set := by
    have hr_cont : ContinuousOn r (openSimplex d) := by
      refine (continuousOn_radialBound hI_mon hI_fin hne).comp ?_
        (fun θ hθ ↦ simplexDir_pos hθ)
      refine continuous_pi (fun i ↦ ?_) |>.continuousOn
      induction i using Fin.lastCases with
      | cast j => simpa [simplexDir] using continuous_apply j
      | last =>
        simpa [simplexDir] using
          (by fun_prop : Continuous fun θ : Fin d → ℝ ↦ 1 - ∑ j, θ j)
    have hproj_cont : Continuous (fun x : Fin (d + 1) → ℝ ↦ fun j : Fin d ↦ x j.castSucc) :=
      continuous_pi fun j ↦ continuous_apply j.castSucc
    let U := {x : Fin (d + 1) → ℝ | (fun j : Fin d ↦ x j.castSucc) ∈ openSimplex d}
    have hU_open : IsOpen U := (isOpen_openSimplex d).preimage hproj_cont
    have hcomp_cont : ContinuousOn (fun x : Fin (d + 1) → ℝ ↦
        r (fun j : Fin d ↦ x j.castSucc) - x (Fin.last d)) U :=
      (hr_cont.comp hproj_cont.continuousOn (fun _ hx ↦ hx)).sub
        (continuous_apply (Fin.last d)).continuousOn
    have hpos_open : IsOpen {x ∈ U | 0 < r (fun j : Fin d ↦ x j.castSucc) - x (Fin.last d)} :=
      hcomp_cont.isOpen_inter_preimage hU_open isOpen_Ioi
    have heq : S_set =
        {x ∈ U | 0 < r (fun j : Fin d ↦ x j.castSucc) - x (Fin.last d)} ∩
          {x | 0 < x (Fin.last d)} := by
      ext x
      simp only [S_set, U, simplexCyl, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_pos]
      tauto
    rw [heq]
    have hlast_open : IsOpen {x : Fin (d + 1) → ℝ | 0 < x (Fin.last d)} :=
      isOpen_lt continuous_const (continuous_apply (Fin.last d))
    exact (hpos_open.inter hlast_open).measurableSet
  -- Step 2: Identify the image of `S_set` under `simplexMap` with `staircaseSet I ∩ posOrthant`,
  -- whose complement in `staircaseSet I` lies in finitely many coordinate hyperplanes of measure 0.
  have himg : simplexMap '' S_set = staircaseSet I ∩ posOrthant (d + 1) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx_cyl, hx_lt⟩, rfl⟩
      refine ⟨?_, simplexMap_mem_posOrthant hx_cyl⟩
      exact (smul_mem_staircaseSet_iff hI_mon hI_fin hne
        (simplexDir_pos hx_cyl.1) hx_cyl.2.le).2 hx_lt
    · rintro ⟨hy_stair, hy_pos⟩
      obtain ⟨x, hx_cyl, rfl⟩ := exists_simplexCyl_of_mem_posOrthant hy_pos
      refine ⟨x, ⟨hx_cyl, ?_⟩, rfl⟩
      exact (smul_mem_staircaseSet_iff hI_mon hI_fin hne
        (simplexDir_pos hx_cyl.1) hx_cyl.2.le).1 hy_stair
  have hvol_eq : volume (staircaseSet I) = volume (staircaseSet I ∩ posOrthant (d + 1)) := by
    have hsplit : volume (staircaseSet I) =
        volume (staircaseSet I ∩ posOrthant (d + 1)) +
          volume (staircaseSet I \ posOrthant (d + 1)) :=
      (measure_inter_add_sdiff (staircaseSet I) (isOpen_posOrthant (d + 1)).measurableSet).symm
    have hzero : volume (staircaseSet I \ posOrthant (d + 1)) = 0 := by
      have hsub : staircaseSet I \ posOrthant (d + 1) ⊆
          ⋃ i : Fin (d + 1), (LinearMap.ker (LinearMap.proj i :
            (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) : Set (Fin (d + 1) → ℝ)) := by
        intro x ⟨hx_stair, hx_not⟩
        simp only [posOrthant, Set.mem_ofPred_eq, not_forall, not_lt] at hx_not
        obtain ⟨i, hi⟩ := hx_not
        rw [Set.mem_iUnion]
        exact ⟨i, le_antisymm hi (hx_stair.1 i)⟩
      refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
      refine Measure.addHaar_submodule volume _ ?_
      intro htop
      have hmem : (Pi.single i (1 : ℝ)) ∈ (⊤ : Submodule ℝ (Fin (d + 1) → ℝ)) := trivial
      rw [← htop] at hmem
      simp at hmem
    rw [hsplit, hzero, add_zero]
  -- Step 3: Change variables via `simplexMap` (`|det D(simplexMap)| = t ^ d`) and split off `t`.
  rw [← volume_staircaseSet hI_mon hI_fin, hvol_eq, ← himg, ← setLIntegral_one]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
    (fun x _ ↦ (hasFDerivAt_simplexMap x).hasFDerivWithinAt)
    ((simplexMap_injOn d).mono (Set.sep_subset _ _))]
  simp_rw [mul_one, det_simplexDeriv]
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have he_symm_mp : MeasurePreserving e.symm (volume.prod volume) volume := he_mp.symm
  rw [← lintegral_indicator hS_meas]
  have hcomp_eq : ∫⁻ x : Fin (d + 1) → ℝ,
      S_set.indicator (fun z ↦ ENNReal.ofReal |(z (Fin.last d)) ^ d|) x ∂volume =
      ∫⁻ p : ℝ × (Fin d → ℝ),
        (e.symm ⁻¹' S_set).indicator
          (fun p ↦ ENNReal.ofReal |p.1 ^ d|) p ∂(volume.prod volume) := by
    rw [← he_symm_mp.lintegral_comp_emb e.symm.measurableEmbedding]
    congr 1; ext p
    simp only [Set.indicator_apply, Set.mem_preimage, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  rw [hcomp_eq, lintegral_prod_symm]
  swap
  · refine Measurable.aemeasurable ?_
    refine Measurable.indicator (by fun_prop) (hS_meas.preimage e.symm.measurable)
  -- Step 4: Evaluate the inner `t`-integral over `(0, r θ)` via Tonelli's theorem.
  have htheta_eq : ∀ θ : Fin d → ℝ,
      (∫⁻ t : ℝ, (e.symm ⁻¹' S_set).indicator
        (fun p : ℝ × (Fin d → ℝ) ↦ ENNReal.ofReal |p.1 ^ d|) (t, θ) ∂volume) =
      (openSimplex d).indicator (fun θ ↦ ENNReal.ofReal (1 / (d + 1 : ℝ)) *
        ENNReal.ofReal ((r θ) ^ (d + 1))) θ := by
    intro θ
    by_cases hθ : θ ∈ openSimplex d
    · rw [Set.indicator_of_mem hθ]
      have hset : {t : ℝ | e.symm (t, θ) ∈ S_set} = Set.Ioo 0 (r θ) := by
        ext t
        simp [S_set, simplexCyl, e, MeasurableEquiv.piFinSuccAbove_symm_apply, hθ, and_assoc]
      have hind : (fun t : ℝ ↦ (e.symm ⁻¹' S_set).indicator
          (fun p : ℝ × (Fin d → ℝ) ↦ ENNReal.ofReal |p.1 ^ d|) (t, θ)) =
          (Set.Ioo 0 (r θ)).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ d)) := by
        ext t
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [Set.mem_preimage]
        by_cases ht : t ∈ Set.Ioo 0 (r θ)
        · have ht_mem : e.symm (t, θ) ∈ S_set := by
            rw [← Set.mem_ofPred_eq (p := fun t ↦ e.symm (t, θ) ∈ S_set), hset]; exact ht
          simp [ht, ht_mem, abs_of_nonneg (pow_nonneg ht.1.le d)]
        · have ht_not : e.symm (t, θ) ∉ S_set := by
            rw [← Set.mem_ofPred_eq (p := fun t ↦ e.symm (t, θ) ∈ S_set), hset]; exact ht
          simp [ht, ht_not]
      rw [hind, lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal]
      · have hr0 : 0 ≤ r θ := (radialBound_pos hI_mon hI_fin hne (simplexDir_pos hθ)).le
        rw [← intervalIntegral.integral_of_le hr0, integral_pow, zero_pow
          (Nat.succ_ne_zero d), sub_zero,
          show r θ ^ (d + 1) / ((d : ℝ) + 1) = (1 / ((d : ℝ) + 1)) * r θ ^ (d + 1) by ring,
          ENNReal.ofReal_mul (by positivity)]
      · exact continuous_pow d |>.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact pow_nonneg ht.1.le d
    · rw [Set.indicator_of_notMem hθ]
      refine lintegral_eq_zero_iff' ?_ |>.2 (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (Measurable.indicator (by fun_prop)
          (hS_meas.preimage e.symm.measurable)).comp measurable_prodMk_right |>.aemeasurable
      · have ht_not : e.symm (t, θ) ∉ S_set := by
          simp [S_set, simplexCyl, e, MeasurableEquiv.piFinSuccAbove_symm_apply, hθ]
        simp [ht_not]
  simp_rw [htheta_eq]
  have hr_meas : Measurable (fun θ ↦ ENNReal.ofReal ((r θ) ^ (d + 1))) := by
    have hr_m : Measurable r := by
      unfold r radialBound
      refine measurable_finset_sup' _ _ fun α _ ↦ measurable_finset_inf' _ _ fun i _ ↦ ?_
      refine Measurable.div measurable_const ?_
      induction i using Fin.lastCases with
      | cast j => simpa [simplexDir] using measurable_pi_apply j
      | last =>
        simpa [simplexDir] using
          (by fun_prop : Measurable fun θ : Fin d → ℝ ↦ 1 - ∑ j, θ j)
    exact (hr_m.pow_const (d + 1)).ennreal_ofReal
  rw [lintegral_indicator (measurableSet_openSimplex d),
    lintegral_const_mul _ hr_meas]

private lemma radialBound_aestronglyMeasurable {F : Type*} [Field F] {d : ℕ}
    {I : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hI_mon : IsMonomialIdeal I) (hI_fin : IsFiniteColength F (Fin (d + 1)) I)
    (hne : I ≠ ⊤) :
    AEStronglyMeasurable (fun θ ↦ radialBound I hI_mon hI_fin hne (simplexDir θ))
      (volume.restrict (openSimplex d)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_openSimplex d)
  refine (continuousOn_radialBound hI_mon hI_fin hne).comp ?_ (fun θ hθ ↦ simplexDir_pos hθ)
  refine continuous_pi (fun i ↦ ?_) |>.continuousOn
  induction i using Fin.lastCases with
  | cast j => simpa [simplexDir] using continuous_apply j
  | last =>
    simpa [simplexDir] using (by fun_prop : Continuous fun θ : Fin d → ℝ ↦ 1 - ∑ j, θ j)

private lemma idealColength_monomial_mul_rpow_le {F : Type*} [Field F] {d : ℕ}
    {H K : Ideal (MvPolynomial (Fin (d + 1)) F)}
    (hH_mon : IsMonomialIdeal H) (hK_mon : IsMonomialIdeal K)
    (hH_fin : IsFiniteColength F (Fin (d + 1)) H)
    (hK_fin : IsFiniteColength F (Fin (d + 1)) K) :
    (idealColength F (Fin (d + 1)) (H * K) : ℝ) ^ (1 / (d + 1 : ℝ)) ≤
      (idealColength F (Fin (d + 1)) H : ℝ) ^ (1 / (d + 1 : ℝ)) +
        (idealColength F (Fin (d + 1)) K : ℝ) ^ (1 / (d + 1 : ℝ)) := by
  by_cases hH_top : H = ⊤
  · subst hH_top
    rw [Ideal.top_mul, idealColength_top, Nat.cast_zero, Real.zero_rpow (by positivity), zero_add]
  by_cases hK_top : K = ⊤
  · subst hK_top
    rw [Ideal.mul_top, idealColength_top, Nat.cast_zero, Real.zero_rpow (by positivity), add_zero]
  by_cases hHK_top : H * K = ⊤
  · rw [hHK_top, idealColength_top, Nat.cast_zero, Real.zero_rpow (by positivity)]
    positivity
  have hHK_fin := isFiniteColength_mul hH_fin hK_fin
  have hHK_mon := hH_mon.mul hK_mon
  let μ := volume.restrict (openSimplex d)
  let rH : (Fin d → ℝ) → ℝ := fun θ ↦ radialBound H hH_mon hH_fin hH_top (simplexDir θ)
  let rK : (Fin d → ℝ) → ℝ := fun θ ↦ radialBound K hK_mon hK_fin hK_top (simplexDir θ)
  let rHK : (Fin d → ℝ) → ℝ := fun θ ↦
    radialBound (H * K) hHK_mon hHK_fin hHK_top (simplexDir θ)
  have hr_eq : ∀ (I : Ideal (MvPolynomial (Fin (d + 1)) F)) (hI_mon : IsMonomialIdeal I)
      (hI_fin : IsFiniteColength F (Fin (d + 1)) I) (hne : I ≠ ⊤),
      (idealColength F (Fin (d + 1)) I : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) =
        (ENNReal.ofReal (1 / (d + 1 : ℝ))) ^ (1 / (d + 1 : ℝ)) *
          eLpNorm' (fun θ ↦ radialBound I hI_mon hI_fin hne (simplexDir θ))
            (d + 1 : ℝ) μ := by
    intro I hI_mon hI_fin hne
    rw [volume_staircaseSet_eq_lintegral hI_mon hI_fin hne,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), eLpNorm'_eq_lintegral_eNorm]
    congr 2
    refine setLIntegral_congr_fun (measurableSet_openSimplex d) (fun θ hθ ↦ ?_)
    have hr0 : 0 ≤ radialBound I hI_mon hI_fin hne (simplexDir θ) :=
      (radialBound_pos hI_mon hI_fin hne (simplexDir_pos hθ)).le
    rw [Real.eNorm_of_nonneg hr0, ENNReal.ofReal_rpow_of_nonneg hr0 (by positivity),
      show (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) from by norm_cast, Real.rpow_natCast]
  have hle_eLp : eLpNorm' rHK (d + 1 : ℝ) μ ≤
      eLpNorm' rH (d + 1 : ℝ) μ + eLpNorm' rK (d + 1 : ℝ) μ := by
    have hmono : eLpNorm' rHK (d + 1 : ℝ) μ ≤ eLpNorm' (rH + rK) (d + 1 : ℝ) μ := by
      refine eLpNorm'_mono_ae (by positivity) ?_
      filter_upwards [ae_restrict_mem (measurableSet_openSimplex d)] with θ hθ
      have hpos := simplexDir_pos hθ
      have hrHK0 : 0 ≤ rHK θ := (radialBound_pos hHK_mon hHK_fin hHK_top hpos).le
      have hrH0 : 0 ≤ rH θ := (radialBound_pos hH_mon hH_fin hH_top hpos).le
      have hrK0 : 0 ≤ rK θ := (radialBound_pos hK_mon hK_fin hK_top hpos).le
      rw [Real.norm_of_nonneg hrHK0, Pi.add_apply, Real.norm_of_nonneg (add_nonneg hrH0 hrK0)]
      exact radialBound_mul_le hH_mon hK_mon hH_fin hK_fin hH_top hK_top hHK_fin hHK_top hpos
    refine hmono.trans (eLpNorm'_add_le ?_ ?_ (by linarith))
    · exact radialBound_aestronglyMeasurable hH_mon hH_fin hH_top
    · exact radialBound_aestronglyMeasurable hK_mon hK_fin hK_top
  have hle_enn : (idealColength F (Fin (d + 1)) (H * K) : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) ≤
      (idealColength F (Fin (d + 1)) H : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) +
        (idealColength F (Fin (d + 1)) K : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) := by
    rw [hr_eq (H * K) hHK_mon hHK_fin hHK_top, hr_eq H hH_mon hH_fin hH_top,
      hr_eq K hK_mon hK_fin hK_top, ← mul_add]
    gcongr
  have htoReal (n : ℕ) :
      ((n : ℝ≥0∞) ^ (1 / (d + 1 : ℝ))).toReal = (n : ℝ) ^ (1 / (d + 1 : ℝ)) := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast]
  have hrhs_ne_top :
      (idealColength F (Fin (d + 1)) H : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) +
        (idealColength F (Fin (d + 1)) K : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;>
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  calc (idealColength F (Fin (d + 1)) (H * K) : ℝ) ^ (1 / (d + 1 : ℝ))
      = ((idealColength F (Fin (d + 1)) (H * K) : ℝ≥0∞) ^ (1 / (d + 1 : ℝ))).toReal :=
          (htoReal _).symm
    _ ≤ ((idealColength F (Fin (d + 1)) H : ℝ≥0∞) ^ (1 / (d + 1 : ℝ)) +
          (idealColength F (Fin (d + 1)) K : ℝ≥0∞) ^ (1 / (d + 1 : ℝ))).toReal :=
          ENNReal.toReal_mono hrhs_ne_top hle_enn
    _ = (idealColength F (Fin (d + 1)) H : ℝ) ^ (1 / (d + 1 : ℝ)) +
          (idealColength F (Fin (d + 1)) K : ℝ) ^ (1 / (d + 1 : ℝ)) := by
          rw [ENNReal.toReal_add
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _))
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)),
            htoReal, htoReal]

/-- **Product-colength inequality**: for `1 ≤ m` and ideals `H, K` of finite colength in
`MvPolynomial (Fin m) F`,
`idealColength F (Fin m) (H * K) ^ (1 / m) ≤`
`  idealColength F (Fin m) H ^ (1 / m) + idealColength F (Fin m) K ^ (1 / m)`. -/
theorem idealColength_mul_rpow_le {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {H K : Ideal (MvPolynomial (Fin m) F)}
    (hH : IsFiniteColength F (Fin m) H) (hK : IsFiniteColength F (Fin m) K) :
    (idealColength F (Fin m) (H * K) : ℝ) ^ (1 / (m : ℝ)) ≤
      (idealColength F (Fin m) H : ℝ) ^ (1 / (m : ℝ)) +
        (idealColength F (Fin m) K : ℝ) ^ (1 / (m : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm)
  let mo : MonomialOrder (Fin (d + 1)) := MonomialOrder.degLex
  have hH₀_mon : IsMonomialIdeal (mo.initialIdeal H) := isMonomialIdeal_initialIdeal mo H
  have hK₀_mon : IsMonomialIdeal (mo.initialIdeal K) := isMonomialIdeal_initialIdeal mo K
  have hH₀_fin : IsFiniteColength F (Fin (d + 1)) (mo.initialIdeal H) :=
    (isFiniteColength_initialIdeal_iff mo H).2 hH
  have hK₀_fin : IsFiniteColength F (Fin (d + 1)) (mo.initialIdeal K) :=
    (isFiniteColength_initialIdeal_iff mo K).2 hK
  have hprod_fin : IsFiniteColength F (Fin (d + 1)) (mo.initialIdeal H * mo.initialIdeal K) :=
    isFiniteColength_mul hH₀_fin hK₀_fin
  have hcol_le : idealColength F (Fin (d + 1)) (H * K) ≤
      idealColength F (Fin (d + 1)) (mo.initialIdeal H * mo.initialIdeal K) := by
    rw [← idealColength_initialIdeal_eq mo (H * K)]
    exact idealColength_le_of_le hprod_fin (initialIdeal_mul_le mo H K)
  have hrpow_le : (idealColength F (Fin (d + 1)) (H * K) : ℝ) ^ (1 / (d + 1 : ℝ)) ≤
      (idealColength F (Fin (d + 1)) (mo.initialIdeal H * mo.initialIdeal K) : ℝ) ^
        (1 / (d + 1 : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hcol_le) (by positivity)
  have hmono_ineq := idealColength_monomial_mul_rpow_le hH₀_mon hK₀_mon hH₀_fin hK₀_fin
  rw [idealColength_initialIdeal_eq mo H, idealColength_initialIdeal_eq mo K] at hmono_ineq
  simpa [Nat.cast_add, Nat.cast_one] using hrpow_le.trans hmono_ineq

end ProductColengthInequality

/- Non-degenerate intended-domain witness: `(X 0 ^ 2, X 1) ⊆ ℚ[X_0, X_1]` is proper and has
finite colength, so the product-colength inequality applies to `I * I`. -/
example :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℚ),
      I ≠ ⊤ ∧ IsFiniteColength ℚ (Fin 2) I ∧
        (idealColength ℚ (Fin 2) (I * I) : ℝ) ^ (1 / (2 : ℝ)) ≤
          (idealColength ℚ (Fin 2) I : ℝ) ^ (1 / (2 : ℝ)) +
            (idealColength ℚ (Fin 2) I : ℝ) ^ (1 / (2 : ℝ)) := by
  classical
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X (0 : Fin 2) ^ 2, X (1 : Fin 2)}
  have hne : I ≠ ⊤ := by
    intro htop
    have hI_le : I ≤ RingHom.ker (eval (0 : Fin 2 → ℚ)) := by
      rw [Ideal.span_le]
      rintro p (rfl | rfl) <;> simp
    have h1 : eval (0 : Fin 2 → ℚ) 1 = 0 := hI_le (htop ▸ Submodule.mem_top)
    simp at h1
  have hfin : IsFiniteColength ℚ (Fin 2) I := by
    let m : MonomialOrder (Fin 2) := MonomialOrder.degLex
    rw [isFiniteColength_iff_finite_standardMonomials m]
    let d : Fin 2 → ℕ := ![2, 1]
    have hd : ∀ i : Fin 2, monomial (Finsupp.single i (d i)) (1 : ℚ) ∈ m.initialIdeal I := by
      intro i
      fin_cases i
      · change monomial (Finsupp.single 0 (d 0)) (1 : ℚ) ∈ m.initialIdeal I
        have hx : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 (d 0)) 1 := by
          simp [d, X_pow_eq_monomial]
        rw [← hx]
        have hlt : m.leadingTerm (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 := by
          rw [hx, m.leadingTerm_monomial]
        rw [← hlt]
        exact MonomialOrder.leadingTerm_mem_initialIdeal (Ideal.subset_span (by simp))
      · change monomial (Finsupp.single 1 (d 1)) (1 : ℚ) ∈ m.initialIdeal I
        have hx : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 1 (d 1)) 1 := by
          simp [d, X]
        rw [← hx]
        have hlt : m.leadingTerm (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = X 1 := by
          rw [hx, m.leadingTerm_monomial]
        rw [← hlt]
        exact MonomialOrder.leadingTerm_mem_initialIdeal (Ideal.subset_span (by simp))
    exact (MonomialOrder.finite_and_ncard_standardMonomials_le_prod hd).1
  exact ⟨I, hne, hfin, idealColength_mul_rpow_le (by norm_num) hfin hfin⟩

end MvPolynomial
