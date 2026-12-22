module

public import PaperLib.RingTheory.Depth.Exact
public import PaperLib.RingTheory.Depth.Grade
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Submodule.Independent

import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Multigraded Modules, Stanley Decompositions, and Stanley Depth

Foundational definitions and structural lemmas for $\mathbb{Z}^\sigma$-graded (multigraded) modules
over $S = K[x_i : i \in \sigma]$, Stanley spaces $m K[Z]$, Stanley decompositions
$\mathcal{D} : M = \bigoplus_{i=1}^r m_i K[Z_i]$, Stanley depth $\mathrm{sdepth}(M)$, graded depth
$\mathrm{depth}(M)$, Stanley's conjecture $\mathrm{sdepth}(M) \ge \mathrm{depth}(M)$, and induced
multigradings on homogeneous submodules, quotients, shifts, and binary products.

## Main declarations

- `MvPolynomial.natToIntMultigrade`, `MvPolynomial.multigradeWeight`,
  `MvPolynomial.multigradedPiece`: canonical $\mathbb{Z}^\sigma$-grading on `MvPolynomial σ K`,
  equivalence between $\mathbb{Z}^\sigma$-homogeneous ideals and monomial ideals, and coordinate
  characterization of monomial prime ideals.
- `MvPolynomial.submoduleMultigradedPiece`, `MvPolynomial.quotientMultigradedPiece`,
  `MvPolynomial.shiftMultigradedPiece`, `MvPolynomial.prodMultigradedPiece`: induced
  $\mathbb{Z}^\sigma$-gradings on homogeneous submodules, quotients, shifts, and binary products.
- `MvPolynomial.stanleyEval`, `MvPolynomial.stanleySubspace`, `MvPolynomial.IsStanleyGenerator`,
  `MvPolynomial.IsStanleyDecomposition`, `MvPolynomial.decompStanleyDepth`,
  `MvPolynomial.stanleyDepth`: Stanley spaces, Stanley decompositions, and Stanley depth in `ℕ∞`.
- `MvPolynomial.mem_coordVarIdeal_univ_iff_coeff_zero`,
  `MvPolynomial.instIsMaximalCoordVarIdealUniv`, `MvPolynomial.isMaximal_coordVarIdeal_univ`,
  `MvPolynomial.mvPolyGradedDepth`, `MvPolynomial.mvPolyGradedDepth_eq_localDepth`,
  `MvPolynomial.SatisfiesStanleyConjecture`: maximality of the homogeneous maximal ideal
  `coordVarIdeal K Set.univ`, graded depth, agreement with local depth at
  `coordVarIdeal K Set.univ`, and Stanley's conjecture.
- `MvPolynomial.exists_isStanleyGenerator_and_not`: `[Nontrivial]` positive and negative witness
  over `ℚ[X₀, X₁]`.
-/

@[expose] public section

open DirectSum CategoryTheory
open scoped Pointwise

namespace MvPolynomial

/-! ### 1. Canonical $\mathbb{Z}^\sigma$-grading on `MvPolynomial σ K` -/

section Multigrading

variable {K σ : Type*}

/-- Canonical additive monoid embedding `(σ →₀ ℕ) →+ (σ →₀ ℤ)` casting each exponent to `ℤ`. -/
noncomputable def natToIntMultigrade : (σ →₀ ℕ) →+ (σ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- Definitional unfolding of `MvPolynomial.natToIntMultigrade`. -/
lemma natToIntMultigrade_def :
    (natToIntMultigrade (σ := σ)) = Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) := rfl

@[simp, grind =]
theorem natToIntMultigrade_apply (α : σ →₀ ℕ) (i : σ) :
    natToIntMultigrade α i = (α i : ℤ) := by
  simp [natToIntMultigrade_def]

@[simp, grind =]
theorem natToIntMultigrade_single (i : σ) (n : ℕ) :
    natToIntMultigrade (Finsupp.single i n) = Finsupp.single i (n : ℤ) := by
  classical
  ext j
  simp [Finsupp.single_apply]

/-- `natToIntMultigrade` is injective. -/
theorem natToIntMultigrade_injective :
    Function.Injective (natToIntMultigrade (σ := σ)) := by
  intro α β h
  ext i
  have hi := congrArg (fun f : σ →₀ ℤ ↦ f i) h
  simpa using hi

@[simp, grind =]
theorem natToIntMultigrade_inj {α β : σ →₀ ℕ} :
    natToIntMultigrade α = natToIntMultigrade β ↔ α = β :=
  natToIntMultigrade_injective.eq_iff

@[simp, grind =]
theorem natToIntMultigrade_eq_zero_iff {α : σ →₀ ℕ} :
    natToIntMultigrade α = 0 ↔ α = 0 := by
  rw [← map_zero natToIntMultigrade, natToIntMultigrade_inj]

/-- Nonnegativity characterization of the range of `natToIntMultigrade`. -/
theorem mem_range_natToIntMultigrade_iff {a : σ →₀ ℤ} :
    a ∈ Set.range (natToIntMultigrade (σ := σ)) ↔ ∀ i : σ, 0 ≤ a i := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨α, rfl⟩ i
    simp
  · refine ⟨Finsupp.mapRange Int.toNat rfl a, ?_⟩
    ext i
    simp [Int.toNat_of_nonneg (ha i)]

/-- Multigrade weight function assigning `Finsupp.single i 1 : σ →₀ ℤ` to variable `i : σ`. -/
noncomputable def multigradeWeight (σ : Type*) : σ → (σ →₀ ℤ) :=
  fun i ↦ Finsupp.single i 1

/-- Definitional unfolding of `MvPolynomial.multigradeWeight`. -/
lemma multigradeWeight_def (σ : Type*) :
    multigradeWeight σ = fun i ↦ Finsupp.single i 1 := rfl

@[simp, grind =]
theorem multigradeWeight_apply (i : σ) :
    multigradeWeight σ i = Finsupp.single i 1 := rfl

@[simp, grind =]
theorem weight_multigradeWeight (α : σ →₀ ℕ) :
    Finsupp.weight (multigradeWeight σ) α = natToIntMultigrade α := by
  classical
  ext i
  rw [Finsupp.weight_apply, natToIntMultigrade_apply, Finsupp.sum]
  have hsum : (∑ x ∈ α.support, α x • multigradeWeight σ x) i =
      ∑ x ∈ α.support, (α x • multigradeWeight σ x) i := by
    simp
  rw [hsum]
  by_cases hi : i ∈ α.support
  · rw [Finset.sum_eq_single i]
    · rw [multigradeWeight_apply, Finsupp.smul_single, nsmul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    · intro j _ hji
      rw [multigradeWeight_apply, Finsupp.smul_single, Finsupp.single_eq_of_ne hji.symm]
    · intro hnot
      exact absurd hi hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : α i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0]
    · intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [multigradeWeight_apply, Finsupp.smul_single, Finsupp.single_eq_of_ne hji.symm]

variable (K σ) [CommSemiring K]

/-- Homogeneous piece of multidegree `a : σ →₀ ℤ` in `MvPolynomial σ K`. -/
noncomputable def multigradedPiece : (σ →₀ ℤ) → Submodule K (MvPolynomial σ K) :=
  weightedHomogeneousSubmodule K (multigradeWeight σ)

/-- Definitional unfolding of `MvPolynomial.multigradedPiece`. -/
lemma multigradedPiece_def :
    multigradedPiece K σ = weightedHomogeneousSubmodule K (multigradeWeight σ) := rfl

variable {K σ}

@[simp, grind =]
theorem mem_multigradedPiece_iff {a : σ →₀ ℤ} {p : MvPolynomial σ K} :
    p ∈ multigradedPiece K σ a ↔
      ∀ ⦃α : σ →₀ ℕ⦄, p.coeff α ≠ 0 → natToIntMultigrade α = a := by
  simp [multigradedPiece_def, IsWeightedHomogeneous]

/-- Every monomial `monomial α c` lies in `multigradedPiece K σ (natToIntMultigrade α)`. -/
theorem monomial_mem_multigradedPiece (α : σ →₀ ℕ) (c : K) :
    monomial α c ∈ multigradedPiece K σ (natToIntMultigrade α) := by
  rw [multigradedPiece_def, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial (multigradeWeight σ) α c (weight_multigradeWeight α)

/-- Every variable `X i` lies in `multigradedPiece K σ (Finsupp.single i 1)`. -/
theorem X_mem_multigradedPiece (i : σ) :
    (X i : MvPolynomial σ K) ∈ multigradedPiece K σ (Finsupp.single i 1) := by
  simpa [X] using monomial_mem_multigradedPiece (Finsupp.single i 1) (1 : K)

/-- Every element of `multigradedPiece K σ (natToIntMultigrade α)` is `monomial α (p.coeff α)`. -/
theorem eq_monomial_of_mem_multigradedPiece {α : σ →₀ ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ multigradedPiece K σ (natToIntMultigrade α)) :
    p = monomial α (p.coeff α) := by
  rw [multigradedPiece_def, mem_weightedHomogeneousSubmodule] at hp
  exact hp.eq_monomial_of_unique_weight fun d hd ↦
    natToIntMultigrade_injective (by simpa using hd)

/-- `multigradedPiece K σ a` vanishes whenever `a` has a negative coordinate. -/
theorem eq_zero_of_mem_multigradedPiece_of_neg {a : σ →₀ ℤ} {p : MvPolynomial σ K}
    (hp : p ∈ multigradedPiece K σ a) {i : σ} (hi : a i < 0) : p = 0 := by
  rw [multigradedPiece_def, mem_weightedHomogeneousSubmodule] at hp
  refine hp.eq_zero_of_no_monomials fun d hd ↦ ?_
  rw [weight_multigradeWeight] at hd
  have hdi : (d i : ℤ) = a i := by simpa using congrArg (fun f : σ →₀ ℤ ↦ f i) hd
  omega

/-- `SetLike.GradedMonoid` instance on `multigradedPiece K σ`. -/
noncomputable instance instGradedMonoidMultigradedPiece :
    SetLike.GradedMonoid (multigradedPiece K σ) := by
  rw [multigradedPiece_def]
  exact WeightedHomogeneousSubmodule.gradedMonoid

/-- `DirectSum.Decomposition` instance on `multigradedPiece K σ`. -/
noncomputable instance instDecompositionMultigradedPiece [DecidableEq (σ →₀ ℤ)] :
    DirectSum.Decomposition (multigradedPiece K σ) := by
  rw [multigradedPiece_def]
  exact weightedDecomposition K (multigradeWeight σ)

/-- `GradedAlgebra` instance on `multigradedPiece K σ`. -/
noncomputable instance instGradedAlgebraMultigradedPiece [DecidableEq (σ →₀ ℤ)] :
    GradedAlgebra (multigradedPiece K σ) where
  toDecomposition := instDecompositionMultigradedPiece
  toGradedMonoid := instGradedMonoidMultigradedPiece

/-- Homogeneous component of `p : MvPolynomial σ K` at degree `a : σ →₀ ℤ`. -/
theorem decompose_multigradedPiece_apply [DecidableEq (σ →₀ ℤ)]
    (p : MvPolynomial σ K) (a : σ →₀ ℤ) :
    (DirectSum.decompose (multigradedPiece K σ) p a : MvPolynomial σ K) =
      weightedHomogeneousComponent (multigradeWeight σ) a p := by
  change ((weightedDecomposition K (multigradeWeight σ)).decompose' p a : MvPolynomial σ K) = _
  exact weightedDecomposition.decompose'_apply K (multigradeWeight σ) p a

/-- Homogeneous component of `p : MvPolynomial σ K` at multidegree `α : σ →₀ ℕ`. -/
theorem decompose_multigradedPiece_natToIntMultigrade [DecidableEq (σ →₀ ℤ)]
    (p : MvPolynomial σ K) (α : σ →₀ ℕ) :
    (DirectSum.decompose (multigradedPiece K σ) p (natToIntMultigrade α) : MvPolynomial σ K) =
      monomial α (p.coeff α) := by
  classical
  rw [decompose_multigradedPiece_apply]
  ext β
  rw [coeff_weightedHomogeneousComponent, weight_multigradeWeight, coeff_monomial]
  by_cases h : β = α
  · subst h; simp
  · simp [h]

/-- Every monomial ideal is homogeneous for `multigradedPiece K σ`. -/
theorem IsMonomialIdeal.isHomogeneous_multigradedPiece [DecidableEq (σ →₀ ℤ)]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    I.IsHomogeneous (multigradedPiece K σ) := by
  intro a p hp
  rw [decompose_multigradedPiece_apply]
  by_cases ha : ∃ α : σ →₀ ℕ, natToIntMultigrade α = a
  · rcases ha with ⟨α, rfl⟩
    rw [← decompose_multigradedPiece_apply, decompose_multigradedPiece_natToIntMultigrade]
    by_cases hc : p.coeff α = 0
    · simp [hc]
    · have hmon : monomial α (p.coeff α) = C (p.coeff α) * monomial α 1 := by
        rw [C_mul_monomial, mul_one]
      rw [hmon]
      exact I.mul_mem_left (C (p.coeff α))
        (isMonomialIdeal_iff.mp hI hp α (mem_support_iff.mpr hc))
  · push Not at ha
    have hmem := weightedHomogeneousComponent_mem (multigradeWeight σ) p a
    have hzero : weightedHomogeneousComponent (multigradeWeight σ) a p = 0 := by
      refine IsWeightedHomogeneous.eq_zero_of_no_monomials hmem fun d hd ↦ ?_
      rw [weight_multigradeWeight] at hd
      exact ha d hd
    rw [hzero]
    exact I.zero_mem

/-- Over a field `F`, an ideal of `MvPolynomial σ F` is monomial iff it is homogeneous with respect
to `multigradedPiece F σ`. -/
theorem isMonomialIdeal_iff_isHomogeneous_multigradedPiece {F : Type*} [Field F]
    [DecidableEq (σ →₀ ℤ)] {I : Ideal (MvPolynomial σ F)} :
    IsMonomialIdeal I ↔ I.IsHomogeneous (multigradedPiece F σ) := by
  refine ⟨IsMonomialIdeal.isHomogeneous_multigradedPiece, fun hhom ↦ ?_⟩
  rw [isMonomialIdeal_iff]
  intro p hp α hα
  have hc : p.coeff α ≠ 0 := mem_support_iff.mp hα
  have hcomp : monomial α (p.coeff α) ∈ I := by
    rw [← decompose_multigradedPiece_natToIntMultigrade]
    exact hhom (natToIntMultigrade α) hp
  have hmul := I.mul_mem_left (C (p.coeff α)⁻¹) hcomp
  rwa [C_mul_monomial, inv_mul_cancel₀ hc] at hmul

/-- Over `[CommRing R] [IsDomain R]`, an ideal of `MvPolynomial σ R` is a monomial prime ideal iff
it equals `coordVarIdeal R A` for some variable subset `A : Set σ`. -/
theorem isMonomialIdeal_and_isPrime_iff_exists_coordVarIdeal {R : Type*} [CommRing R] [IsDomain R]
    {P : Ideal (MvPolynomial σ R)} :
    (IsMonomialIdeal P ∧ P.IsPrime) ↔ ∃ A : Set σ, P = coordVarIdeal R A := by
  refine ⟨fun ⟨hmon, hprime⟩ ↦ ?_, ?_⟩
  · let A : Set σ := {i : σ | (X i : MvPolynomial σ R) ∈ P}
    refine ⟨A, le_antisymm ?_ ?_⟩
    · conv_lhs => rw [hmon.eq_span_monomial]
      rw [Ideal.span_le]
      rintro _ ⟨α, hα : monomial α (1 : R) ∈ P, rfl⟩
      dsimp only
      by_cases hα0 : α = 0
      · subst hα0
        exfalso
        exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using hα) isUnit_one)
      · have hprod : monomial α (1 : R) = ∏ j ∈ α.support, (X j : MvPolynomial σ R) ^ α j := by
          simp [prod_X_pow_eq_monomial]
        rw [hprod] at hα
        obtain ⟨j, hj_supp, hjP⟩ := hprime.prod_mem_iff.mp hα
        have hjX : (X j : MvPolynomial σ R) ∈ P := hprime.mem_of_pow_mem (α j) hjP
        have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_supp)
        obtain ⟨c, hc⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj_pos)
        have hq : monomial α (1 : R) = (X j : MvPolynomial σ R) * monomial c 1 := by
          rw [X, monomial_mul_monomial, one_mul, ← hc]
        rw [hq, coordVarIdeal_def]
        exact Ideal.mul_mem_right (monomial c 1) _ (Ideal.subset_span ⟨j, hjX, rfl⟩)
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, hi : (X i : MvPolynomial σ R) ∈ P, rfl⟩
      exact hi
  · rintro ⟨A, rfl⟩
    exact ⟨isMonomialIdeal_coordVarIdeal R A, isPrime_coordVarIdeal R A⟩

end Multigrading

/-! ### 2. Induced $\mathbb{Z}^\sigma$-gradings on submodules, quotients, shifts, and products -/

section SubmoduleAndQuotientMultigradings

variable {K σ M : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]

/-- Induced homogeneous pieces on a submodule `U : Submodule (MvPolynomial σ K) M`. -/
noncomputable def submoduleMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) : (σ →₀ ℤ) → Submodule K U :=
  fun a ↦ (ℳ a).comap (U.subtype.restrictScalars K)

/-- Definitional unfolding of `MvPolynomial.submoduleMultigradedPiece`. -/
lemma submoduleMultigradedPiece_def (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) :
    submoduleMultigradedPiece ℳ U = fun a ↦ (ℳ a).comap (U.subtype.restrictScalars K) := rfl

@[simp, grind =]
theorem submoduleMultigradedPiece_apply (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (a : σ →₀ ℤ) :
    submoduleMultigradedPiece ℳ U a = (ℳ a).comap (U.subtype.restrictScalars K) := rfl

/-- Membership in `submoduleMultigradedPiece ℳ U a` reduces to membership in `ℳ a`. -/
@[grind =]
theorem mem_submoduleMultigradedPiece_iff {ℳ : (σ →₀ ℤ) → Submodule K M}
    {U : Submodule (MvPolynomial σ K) M} {a : σ →₀ ℤ} {u : U} :
    u ∈ submoduleMultigradedPiece ℳ U a ↔ (u : M) ∈ ℳ a := Iff.rfl

/-- Induced graded scalar multiplication on a submodule `U ≤ M`. -/
instance instGradedSMulSubmoduleMultigradedPiece {ℳ : (σ →₀ ℤ) → Submodule K M}
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ] (U : Submodule (MvPolynomial σ K) M) :
    SetLike.GradedSMul (multigradedPiece K σ) (submoduleMultigradedPiece ℳ U) where
  smul_mem a b f u hf hu := by
    rw [mem_submoduleMultigradedPiece_iff, Submodule.coe_smul]
    exact SetLike.GradedSMul.smul_mem hf hu

/-- Induced `DirectSum.Decomposition` on a homogeneous submodule `U`. -/
@[instance_reducible]
noncomputable def submoduleDecomposition [DecidableEq (σ →₀ ℤ)]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {U : Submodule (MvPolynomial σ K) M} (hU : U.IsHomogeneous ℳ) :
    DirectSum.Decomposition (submoduleMultigradedPiece ℳ U) :=
  TauCeti.DirectSum.Decomposition.restrict ℳ (submoduleMultigradedPiece ℳ U)
    (U.subtype.restrictScalars K) Subtype.val_injective (fun _ _ ↦ Iff.rfl)
    fun a x ↦ ⟨⟨_, hU a x.property⟩, rfl⟩

/-- Induced homogeneous pieces on a quotient `M ⧸ U`. -/
noncomputable def quotientMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) : (σ →₀ ℤ) → Submodule K (M ⧸ U) :=
  fun a ↦ (ℳ a).map (U.mkQ.restrictScalars K)

/-- Definitional unfolding of `MvPolynomial.quotientMultigradedPiece`. -/
lemma quotientMultigradedPiece_def (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) :
    quotientMultigradedPiece ℳ U = fun a ↦ (ℳ a).map (U.mkQ.restrictScalars K) := rfl

@[simp, grind =]
theorem quotientMultigradedPiece_apply (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (a : σ →₀ ℤ) :
    quotientMultigradedPiece ℳ U a = (ℳ a).map (U.mkQ.restrictScalars K) := rfl

/-- Membership in `quotientMultigradedPiece ℳ U a` via homogeneous representatives in `ℳ a`. -/
@[grind =]
theorem mem_quotientMultigradedPiece_iff {ℳ : (σ →₀ ℤ) → Submodule K M}
    {U : Submodule (MvPolynomial σ K) M} {a : σ →₀ ℤ} {y : M ⧸ U} :
    y ∈ quotientMultigradedPiece ℳ U a ↔
      ∃ x ∈ ℳ a, (Submodule.Quotient.mk x : M ⧸ U) = y := by
  simp

/-- Quotient projection maps homogeneous elements of degree `a` into the quotient piece. -/
theorem mk_mem_quotientMultigradedPiece {ℳ : (σ →₀ ℤ) → Submodule K M}
    (U : Submodule (MvPolynomial σ K) M) {a : σ →₀ ℤ} {x : M} (hx : x ∈ ℳ a) :
    (Submodule.Quotient.mk x : M ⧸ U) ∈ quotientMultigradedPiece ℳ U a :=
  ⟨x, hx, rfl⟩

/-- Induced graded scalar multiplication on a quotient module `M ⧸ U`. -/
instance instGradedSMulQuotientMultigradedPiece {ℳ : (σ →₀ ℤ) → Submodule K M}
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ] (U : Submodule (MvPolynomial σ K) M) :
    SetLike.GradedSMul (multigradedPiece K σ) (quotientMultigradedPiece ℳ U) where
  smul_mem a b f y hf := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨f • x, SetLike.GradedSMul.smul_mem hf hx, rfl⟩

/-- Induced `DirectSum.Decomposition` on `M ⧸ U` for a homogeneous submodule `U`. -/
@[instance_reducible]
noncomputable def quotientDecomposition [DecidableEq (σ →₀ ℤ)]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {U : Submodule (MvPolynomial σ K) M} (hU : U.IsHomogeneous ℳ) :
    DirectSum.Decomposition (quotientMultigradedPiece ℳ U) := by
  let _ : DirectSum.Decomposition (submoduleMultigradedPiece ℳ U) := submoduleDecomposition hU
  have hsub : DirectSum.IsInternal (submoduleMultigradedPiece ℳ U) :=
    DirectSum.Decomposition.isInternal (submoduleMultigradedPiece ℳ U)
  have hspan := congrArg (Submodule.map (U.subtype.restrictScalars K))
    hsub.submodule_iSup_eq_top
  simp only [Submodule.map_iSup, submoduleMultigradedPiece_apply, Submodule.map_comap_eq,
    Submodule.map_top, LinearMap.range_restrictScalars, Submodule.range_subtype] at hspan
  have hker : LinearMap.ker (U.mkQ.restrictScalars K) ⊓ (⨆ a, ℳ a) ≤
      ⨆ a, LinearMap.ker (U.mkQ.restrictScalars K) ⊓ ℳ a := by
    simpa only [LinearMap.ker_restrictScalars, Submodule.ker_mkQ, inf_comm] using
      inf_le_left.trans_eq hspan.symm
  have hind : iSupIndep (quotientMultigradedPiece ℳ U) :=
    iSupIndep.map_of_ker_inf_iSup_le (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep
      (U.mkQ.restrictScalars K) hker
  have htop : iSup (quotientMultigradedPiece ℳ U) = ⊤ := by
    change (⨆ a, (ℳ a).map (U.mkQ.restrictScalars K)) = ⊤
    rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_restrictScalars, Submodule.range_mkQ,
      Submodule.restrictScalars_top]
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop).chooseDecomposition

end SubmoduleAndQuotientMultigradings

section ShiftMultigrading

variable {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- Degree-shifted homogeneous pieces `M(-d)_a = M_{a - d}` for `d : σ →₀ ℤ`. -/
noncomputable def shiftMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M) (d : σ →₀ ℤ) :
    (σ →₀ ℤ) → Submodule K M :=
  fun a ↦ ℳ (a - d)

/-- Definitional unfolding of `MvPolynomial.shiftMultigradedPiece`. -/
lemma shiftMultigradedPiece_def (ℳ : (σ →₀ ℤ) → Submodule K M) (d : σ →₀ ℤ) :
    shiftMultigradedPiece ℳ d = fun a ↦ ℳ (a - d) := rfl

@[simp, grind =]
theorem shiftMultigradedPiece_apply (ℳ : (σ →₀ ℤ) → Submodule K M) (d a : σ →₀ ℤ) :
    shiftMultigradedPiece ℳ d a = ℳ (a - d) := rfl

@[simp, grind =]
theorem mem_shiftMultigradedPiece_iff {ℳ : (σ →₀ ℤ) → Submodule K M} {d a : σ →₀ ℤ} {x : M} :
    x ∈ shiftMultigradedPiece ℳ d a ↔ x ∈ ℳ (a - d) := Iff.rfl

/-- Induced graded scalar multiplication on `shiftMultigradedPiece ℳ d`. -/
instance instGradedSMulShiftMultigradedPiece [Module (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [SetLike.GradedSMul (multigradedPiece K σ) ℳ] (d : σ →₀ ℤ) :
    SetLike.GradedSMul (multigradedPiece K σ) (shiftMultigradedPiece ℳ d) where
  smul_mem a b f x hf hx := by
    rw [mem_shiftMultigradedPiece_iff, vadd_eq_add, add_sub_assoc]
    exact SetLike.GradedSMul.smul_mem hf hx

end ShiftMultigrading

section ProdMultigrading

variable {K σ M₁ M₂ : Type*} [CommRing K]
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]

/-- Componentwise homogeneous pieces on the binary product `M₁ × M₂`. -/
def prodMultigradedPiece (ℳ₁ : (σ →₀ ℤ) → Submodule K M₁)
    (ℳ₂ : (σ →₀ ℤ) → Submodule K M₂) : (σ →₀ ℤ) → Submodule K (M₁ × M₂) :=
  fun a ↦ (ℳ₁ a).prod (ℳ₂ a)

/-- Definitional unfolding of `MvPolynomial.prodMultigradedPiece`. -/
lemma prodMultigradedPiece_def (ℳ₁ : (σ →₀ ℤ) → Submodule K M₁)
    (ℳ₂ : (σ →₀ ℤ) → Submodule K M₂) :
    prodMultigradedPiece ℳ₁ ℳ₂ = fun a ↦ (ℳ₁ a).prod (ℳ₂ a) := rfl

@[simp, grind =]
theorem prodMultigradedPiece_apply (ℳ₁ : (σ →₀ ℤ) → Submodule K M₁)
    (ℳ₂ : (σ →₀ ℤ) → Submodule K M₂) (a : σ →₀ ℤ) :
    prodMultigradedPiece ℳ₁ ℳ₂ a = (ℳ₁ a).prod (ℳ₂ a) := rfl

/-- Membership in `prodMultigradedPiece ℳ₁ ℳ₂ a` holds componentwise. -/
@[grind =]
theorem mem_prodMultigradedPiece_iff {ℳ₁ : (σ →₀ ℤ) → Submodule K M₁}
    {ℳ₂ : (σ →₀ ℤ) → Submodule K M₂} {a : σ →₀ ℤ} {x : M₁ × M₂} :
    x ∈ prodMultigradedPiece ℳ₁ ℳ₂ a ↔ x.1 ∈ ℳ₁ a ∧ x.2 ∈ ℳ₂ a := Iff.rfl

/-- Induced graded scalar multiplication on a product of multigraded modules. -/
instance instGradedSMulProdMultigradedPiece [Module (MvPolynomial σ K) M₁]
    [Module (MvPolynomial σ K) M₂]
    {ℳ₁ : (σ →₀ ℤ) → Submodule K M₁} {ℳ₂ : (σ →₀ ℤ) → Submodule K M₂}
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ₁]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ₂] :
    SetLike.GradedSMul (multigradedPiece K σ) (prodMultigradedPiece ℳ₁ ℳ₂) where
  smul_mem _ _ _ _ hf hx :=
    ⟨SetLike.GradedSMul.smul_mem hf hx.1, SetLike.GradedSMul.smul_mem hf hx.2⟩

/-- Induced `DirectSum.Decomposition` on `prodMultigradedPiece ℳ₁ ℳ₂`. -/
@[instance_reducible]
noncomputable def prodDecomposition [DecidableEq (σ →₀ ℤ)]
    (ℳ₁ : (σ →₀ ℤ) → Submodule K M₁) [DirectSum.Decomposition ℳ₁]
    (ℳ₂ : (σ →₀ ℤ) → Submodule K M₂) [DirectSum.Decomposition ℳ₂] :
    DirectSum.Decomposition (prodMultigradedPiece ℳ₁ ℳ₂) := by
  have hint : DirectSum.IsInternal (prodMultigradedPiece ℳ₁ ℳ₂) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv hv0 i hi
      have hv1 : ∑ j ∈ s, (v j).1 = 0 := by
        simpa using (map_sum (LinearMap.fst K M₁ M₂) v s).symm.trans (by simp [hv0])
      have hv2 : ∑ j ∈ s, (v j).2 = 0 := by
        simpa using (map_sum (LinearMap.snd K M₁ M₂) v s).symm.trans (by simp [hv0])
      have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ℳ₁).mp
        (DirectSum.Decomposition.isInternal ℳ₁).submodule_iSupIndep s (fun j ↦ (v j).1)
        (fun j hj ↦ (hv j hj).1) hv1 i hi
      have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ℳ₂).mp
        (DirectSum.Decomposition.isInternal ℳ₂).submodule_iSupIndep s (fun j ↦ (v j).2)
        (fun j hj ↦ (hv j hj).2) hv2 i hi
      exact Prod.ext h1 h2
    · rw [eq_top_iff]
      rintro ⟨x₁, x₂⟩ -
      have hx₁ : x₁ ∈ ⨆ a, ℳ₁ a := by
        rw [(DirectSum.Decomposition.isInternal ℳ₁).submodule_iSup_eq_top]; trivial
      have hx₂ : x₂ ∈ ⨆ a, ℳ₂ a := by
        rw [(DirectSum.Decomposition.isInternal ℳ₂).submodule_iSup_eq_top]; trivial
      have h1 : (x₁, (0 : M₂)) ∈ iSup (prodMultigradedPiece ℳ₁ ℳ₂) := by
        obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ℳ₁ x₁).mp hx₁
        have hmap : (c.sum fun a y ↦ y, (0 : M₂)) = ∑ a ∈ c.support, (c a, (0 : M₂)) := by
          ext <;> simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum]
        rw [hmap]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.mem_iSup_of_mem a ⟨hc a, (ℳ₂ a).zero_mem⟩
      have h2 : ((0 : M₁), x₂) ∈ iSup (prodMultigradedPiece ℳ₁ ℳ₂) := by
        obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ℳ₂ x₂).mp hx₂
        have hmap : ((0 : M₁), c.sum fun a y ↦ y) = ∑ a ∈ c.support, ((0 : M₁), c a) := by
          ext <;> simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum]
        rw [hmap]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.mem_iSup_of_mem a ⟨(ℳ₁ a).zero_mem, hc a⟩
      simpa using Submodule.add_mem (iSup (prodMultigradedPiece ℳ₁ ℳ₂)) h1 h2
  exact hint.chooseDecomposition

end ProdMultigrading

/-! ### 3. Stanley spaces, Stanley decompositions, Stanley depth, and Stanley's conjecture -/

section StanleyDefs

variable {K σ M : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]

variable (K) in
/-- Evaluation `K`-linear map `K[Z] →ₗ[K] M` sending `f : MvPolynomial ↥Z K` to
`(rename Subtype.val f) • m`. -/
noncomputable def stanleyEval (m : M) (Z : Finset σ) : MvPolynomial ↥Z K →ₗ[K] M where
  toFun f := (rename (Subtype.val : ↥Z → σ) f) • m
  map_add' f g := by rw [map_add, add_smul]
  map_smul' c f := by rw [RingHom.id_apply, map_smul, smul_assoc]

/-- Definitional unfolding of `MvPolynomial.stanleyEval`. -/
lemma stanleyEval_def (m : M) (Z : Finset σ) :
    stanleyEval K m Z =
      { toFun := fun f ↦ (rename (Subtype.val : ↥Z → σ) f) • m
        map_add' := fun f g ↦ by rw [map_add, add_smul]
        map_smul' := fun c f ↦ by rw [RingHom.id_apply, map_smul, smul_assoc] } := rfl

@[simp, grind =]
theorem stanleyEval_apply (m : M) (Z : Finset σ) (f : MvPolynomial ↥Z K) :
    stanleyEval K m Z f = (rename (Subtype.val : ↥Z → σ) f) • m := rfl

/-- Evaluating `stanleyEval K m Z` at `1` returns the generator `m`. -/
@[grind =]
theorem stanleyEval_one (m : M) (Z : Finset σ) :
    stanleyEval K m Z 1 = m := by
  simp [stanleyEval_apply]

/-- Evaluating `stanleyEval K m Z` at a constant polynomial `C c` scales `m` by `c`. -/
@[grind =]
theorem stanleyEval_C (m : M) (Z : Finset σ) (c : K) :
    stanleyEval K m Z (C c) = c • m := by
  rw [stanleyEval_apply, rename_C, ← algebraMap_eq, algebraMap_smul]

/-- Evaluation of `stanleyEval K m Z` on a monomial `monomial β c` in `Z`. -/
theorem stanleyEval_monomial (m : M) (Z : Finset σ) (β : ↥Z →₀ ℕ) (c : K) :
    stanleyEval K m Z (monomial β c) =
      c • (monomial (β.mapDomain (Subtype.val : ↥Z → σ)) (1 : K) • m) := by
  have hmon : monomial (β.mapDomain (Subtype.val : ↥Z → σ)) c =
      C c * monomial (β.mapDomain (Subtype.val : ↥Z → σ)) (1 : K) := by
    rw [C_mul_monomial, mul_one]
  rw [stanleyEval_apply, rename_monomial, hmon, ← algebraMap_eq, mul_smul, algebraMap_smul]

variable (K) in
/-- The `K`-subspace $m K[Z] \subseteq M$ generated by `{v • m | v ∈ Mon(K[Z])}`, realized as the
range of `stanleyEval K m Z`. -/
noncomputable def stanleySubspace (m : M) (Z : Finset σ) : Submodule K M :=
  LinearMap.range (stanleyEval K m Z)

/-- Definitional unfolding of `MvPolynomial.stanleySubspace`. -/
lemma stanleySubspace_def (m : M) (Z : Finset σ) :
    stanleySubspace K m Z = LinearMap.range (stanleyEval K m Z) := rfl

@[simp, grind =]
theorem mem_stanleySubspace_iff {m : M} {Z : Finset σ} {x : M} :
    x ∈ stanleySubspace K m Z ↔ ∃ f : MvPolynomial ↥Z K, (rename Subtype.val f) • m = x :=
  Iff.rfl

/-- Every generator `m` belongs to its Stanley subspace `stanleySubspace K m Z`. -/
theorem self_mem_stanleySubspace (m : M) (Z : Finset σ) :
    m ∈ stanleySubspace K m Z :=
  ⟨1, by simp⟩

private lemma mapDomain_restrict_subtype {Z : Finset σ} {α : σ →₀ ℕ}
    (hα : (α.support : Set σ) ⊆ (Z : Set σ)) :
    ∃ β : ↥Z →₀ ℕ, β.mapDomain (Subtype.val : ↥Z → σ) = α := by
  classical
  let β : ↥Z →₀ ℕ :=
    { toFun := fun j ↦ α j.val
      support := Z.attach.filter fun j ↦ α j.val ≠ 0
      mem_support_toFun := fun j ↦ by simp }
  refine ⟨β, ?_⟩
  ext i
  by_cases hi : i ∈ Z
  · let ji : ↥Z := ⟨i, hi⟩
    have hval := Finsupp.mapDomain_apply_of_injective Subtype.val_injective β ji
    simpa [β, ji] using hval
  · rw [Finsupp.mapDomain_of_notMem_range]
    · symm
      by_contra hne
      exact hi (hα (Finsupp.mem_support_iff.mpr hne))
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact hi hj

/-- Action of a monomial supported in `Z` keeps `m` inside `stanleySubspace K m Z`. -/
theorem monomial_smul_mem_stanleySubspace {m : M} {Z : Finset σ} {α : σ →₀ ℕ}
    (hα : (α.support : Set σ) ⊆ (Z : Set σ)) (c : K) :
    monomial α c • m ∈ stanleySubspace K m Z := by
  obtain ⟨β, hβ⟩ := mapDomain_restrict_subtype hα
  refine ⟨monomial β c, ?_⟩
  rw [stanleyEval_apply, rename_monomial, hβ]

/-- `stanleySubspace K m Z` equals the `K`-span of `{monomial α 1 • m | α.support ⊆ Z}`. -/
theorem stanleySubspace_eq_span_monomial (m : M) (Z : Finset σ) :
    stanleySubspace K m Z =
      Submodule.span K
        {x : M | ∃ α : σ →₀ ℕ, (α.support : Set σ) ⊆ (Z : Set σ) ∧
          x = monomial α (1 : K) • m} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on' with
    | monomial β c =>
      rw [stanleyEval_monomial]
      refine Submodule.smul_mem _ c (Submodule.subset_span ⟨β.mapDomain Subtype.val, ?_, rfl⟩)
      intro i hi
      by_contra hiZ
      have hnot : i ∉ Set.range (Subtype.val : ↥Z → σ) := by
        rintro ⟨⟨j, hj⟩, rfl⟩; exact hiZ hj
      exact Finsupp.mem_support_iff.mp hi (Finsupp.mapDomain_of_notMem_range β i hnot)
    | add p q hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
  · rw [Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    exact monomial_smul_mem_stanleySubspace hα 1

/-- When `Z = Finset.univ`, `stanleySubspace K m Finset.univ` is the cyclic `S`-submodule `S ∙ m`
restricted to `K`. -/
theorem stanleySubspace_univ [Fintype σ] (m : M) :
    stanleySubspace K m (Finset.univ : Finset σ) =
      (Submodule.span (MvPolynomial σ K) {m}).restrictScalars K := by
  ext x
  rw [mem_stanleySubspace_iff, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨rename Subtype.val f, hf⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  let e : ↥(Finset.univ : Finset σ) ≃ σ :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨rename e.symm g, ?_⟩
  have hcomp : (Subtype.val : ↥(Finset.univ : Finset σ) → σ) ∘ e.symm = id := rfl
  rwa [rename_rename, hcomp, rename_id]

/-- Predicate that $m K[Z] \subseteq M$ is a Stanley space of dimension $|Z|$: `m` is
$\mathbb{Z}^\sigma$-homogeneous in `ℳ` and `stanleyEval K m Z` is injective (equivalently $m \ne 0$
and $m K[Z]$ is a free $K[Z]$-module). -/
def IsStanleyGenerator (ℳ : (σ →₀ ℤ) → Submodule K M) (m : M) (Z : Finset σ) : Prop :=
  (∃ a : σ →₀ ℤ, m ∈ ℳ a) ∧ Function.Injective (stanleyEval K m Z)

@[simp, grind =]
theorem isStanleyGenerator_iff {ℳ : (σ →₀ ℤ) → Submodule K M} {m : M} {Z : Finset σ} :
    IsStanleyGenerator ℳ m Z ↔
      (∃ a : σ →₀ ℤ, m ∈ ℳ a) ∧ Function.Injective (stanleyEval K m Z) := Iff.rfl

/-- Over a nontrivial coefficient ring, every Stanley generator is nonzero. -/
theorem IsStanleyGenerator.ne_zero [Nontrivial K] {ℳ : (σ →₀ ℤ) → Submodule K M} {m : M}
    {Z : Finset σ} (hm : IsStanleyGenerator ℳ m Z) : m ≠ 0 := by
  intro h0
  have h10 : stanleyEval K m Z 1 = stanleyEval K m Z 0 := by
    rw [stanleyEval_one, map_zero, h0]
  exact one_ne_zero (hm.2 h10)

/-- Any variable `X k` annihilating `m` lies outside every Stanley generator set `Z`. -/
theorem IsStanleyGenerator.notMem_of_smul_eq_zero [Nontrivial K] {ℳ : (σ →₀ ℤ) → Submodule K M}
    {m : M} {Z : Finset σ} (hm : IsStanleyGenerator ℳ m Z) {k : σ}
    (hk0 : (X k : MvPolynomial σ K) • m = 0) : k ∉ Z := by
  classical
  intro hkZ
  let jk : ↥Z := ⟨k, hkZ⟩
  have hX : stanleyEval K m Z (X jk) = stanleyEval K m Z 0 := by
    rw [stanleyEval_apply, rename_X, hk0, map_zero]
  have hc := congrArg (fun p : MvPolynomial ↥Z K ↦ p.coeff (Finsupp.single jk 1)) (hm.2 hX)
  rw [X, coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, _root_.zero_apply] at hc
  exact one_ne_zero hc

/-- Homogeneous `K`-linear projection `M →ₗ[K] M` onto multidegree `b : σ →₀ ℤ`. -/
noncomputable def multigradeProj {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    [DecidableEq (σ →₀ ℤ)] (ℳ : (σ →₀ ℤ) → Submodule R N) [DirectSum.Decomposition ℳ]
    (b : σ →₀ ℤ) : N →ₗ[R] N where
  toFun x := (DirectSum.decompose ℳ x b : N)
  map_add' x y := by simp
  map_smul' c x := by
    change ((DirectSum.decomposeLinearEquiv ℳ (c • x)) b : N) =
      c • ((DirectSum.decomposeLinearEquiv ℳ x) b : N)
    rw [map_smul]
    rfl

/-- Definitional unfolding of `MvPolynomial.multigradeProj`. -/
lemma multigradeProj_def {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    [DecidableEq (σ →₀ ℤ)] (ℳ : (σ →₀ ℤ) → Submodule R N) [DirectSum.Decomposition ℳ]
    (b : σ →₀ ℤ) (x : N) :
    multigradeProj ℳ b x = (DirectSum.decompose ℳ x b : N) := rfl

@[simp, grind =]
theorem multigradeProj_of_mem_same {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    [DecidableEq (σ →₀ ℤ)] (ℳ : (σ →₀ ℤ) → Submodule R N) [DirectSum.Decomposition ℳ]
    {b : σ →₀ ℤ} {x : N} (hx : x ∈ ℳ b) :
    multigradeProj ℳ b x = x :=
  DirectSum.decompose_of_mem_same ℳ hx

/-- Homogeneous projection of a degree-`b` element vanishes at every degree `a ≠ b`. -/
theorem multigradeProj_of_mem_ne {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    [DecidableEq (σ →₀ ℤ)] (ℳ : (σ →₀ ℤ) → Submodule R N) [DirectSum.Decomposition ℳ]
    {a b : σ →₀ ℤ} {x : N} (hx : x ∈ ℳ a) (hab : a ≠ b) :
    multigradeProj ℳ b x = 0 :=
  DirectSum.decompose_of_mem_ne ℳ hx hab

/-- Over a field `F`, for a homogeneous element `m ∈ ℳ a`, `stanleyEval F m Z` is injective iff
every monomial supported on `Z` acts nontrivially on `m`. -/
theorem stanleyEval_injective_iff_forall_monomial_ne_zero {F : Type*} [Field F]
    [DecidableEq (σ →₀ ℤ)] {N : Type*} [AddCommGroup N] [Module F N]
    [Module (MvPolynomial σ F) N] [IsScalarTower F (MvPolynomial σ F) N]
    {ℳ : (σ →₀ ℤ) → Submodule F N} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece F σ) ℳ] {a : σ →₀ ℤ} {m : N} (hm : m ∈ ℳ a)
    (Z : Finset σ) :
    Function.Injective (stanleyEval F m Z) ↔
      ∀ α : σ →₀ ℕ, (α.support : Set σ) ⊆ (Z : Set σ) →
        monomial α (1 : F) • m ≠ 0 := by
  refine ⟨fun hinj α hα h0 ↦ ?_, fun hmon ↦ ?_⟩
  · classical
    obtain ⟨β, hβmap⟩ := mapDomain_restrict_subtype hα
    have hev : stanleyEval F m Z (monomial β 1) = stanleyEval F m Z 0 := by
      rw [stanleyEval_monomial, hβmap, h0, smul_zero, map_zero]
    have hβ := hinj hev
    have hc := congrArg (fun p : MvPolynomial ↥Z F ↦ p.coeff β) hβ
    rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, _root_.zero_apply] at hc
    exact one_ne_zero hc
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    by_contra hf0
    obtain ⟨β, hβ⟩ := exists_coeff_ne_zero hf0
    have hsum : ∑ γ ∈ f.support,
        f.coeff γ • (monomial (γ.mapDomain (Subtype.val : ↥Z → σ)) (1 : F) • m) = 0 := by
      have hfeq : f = ∑ γ ∈ f.support, monomial γ (f.coeff γ) :=
        (support_sum_monomial_coeff f).symm
      rw [hfeq, map_sum] at hf
      simpa only [stanleyEval_monomial] using hf
    let g : (↥Z →₀ ℕ) → (σ →₀ ℤ) := fun γ ↦
      natToIntMultigrade (γ.mapDomain (Subtype.val : ↥Z → σ)) + a
    have hg_inj : Function.Injective g := by
      intro γ₁ γ₂ hγ
      exact Finsupp.mapDomain_injective Subtype.val_injective
        (natToIntMultigrade_injective (add_right_cancel hγ))
    have hmem : ∀ γ ∈ f.support,
        f.coeff γ • (monomial (γ.mapDomain Subtype.val) (1 : F) • m) ∈ ℳ (g γ) := by
      intro γ _
      refine Submodule.smul_mem _ _ ?_
      change _ ∈ ℳ (natToIntMultigrade (γ.mapDomain Subtype.val) +ᵥ a)
      exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece _ _) hm
    have hproj : multigradeProj ℳ (g β) 0 =
        multigradeProj ℳ (g β) (∑ γ ∈ f.support,
          f.coeff γ • (monomial (γ.mapDomain Subtype.val) (1 : F) • m)) := by
      rw [hsum]
    rw [map_zero, map_sum] at hproj
    have hproj' := hproj.symm
    rw [Finset.sum_eq_single β] at hproj'
    · rw [multigradeProj_of_mem_same ℳ (hmem β (mem_support_iff.mpr hβ))] at hproj'
      have hsupp : ((β.mapDomain (Subtype.val : ↥Z → σ)).support : Set σ) ⊆ (Z : Set σ) := by
        intro i hi
        by_contra hiZ
        have hnot : i ∉ Set.range (Subtype.val : ↥Z → σ) := by
          rintro ⟨⟨j, hj⟩, rfl⟩; exact hiZ hj
        exact Finsupp.mem_support_iff.mp hi (Finsupp.mapDomain_of_notMem_range β i hnot)
      exact hmon _ hsupp ((smul_eq_zero.mp hproj').resolve_left hβ)
    · intro γ hγ hγβ
      exact multigradeProj_of_mem_ne ℳ (hmem γ hγ) (fun heq ↦ hγβ (hg_inj heq))
    · intro hnot
      exact absurd (mem_support_iff.mpr hβ) hnot

/-- Predicate that $\mathcal{D} = (m_i, Z_i)_{i < r}$ is a Stanley decomposition
$M = \bigoplus_{i=1}^r m_i K[Z_i]$ of the $\mathbb{Z}^\sigma$-graded module `(M, ℳ)`. -/
def IsStanleyDecomposition (ℳ : (σ →₀ ℤ) → Submodule K M) {r : ℕ}
    (m : Fin r → M) (Z : Fin r → Finset σ) : Prop :=
  (∀ i : Fin r, IsStanleyGenerator ℳ (m i) (Z i)) ∧
    DirectSum.IsInternal (fun i : Fin r ↦ stanleySubspace K (m i) (Z i))

@[simp, grind =]
theorem isStanleyDecomposition_iff {ℳ : (σ →₀ ℤ) → Submodule K M} {r : ℕ}
    {m : Fin r → M} {Z : Fin r → Finset σ} :
    IsStanleyDecomposition ℳ m Z ↔
      (∀ i : Fin r, IsStanleyGenerator ℳ (m i) (Z i)) ∧
        DirectSum.IsInternal (fun i : Fin r ↦ stanleySubspace K (m i) (Z i)) := Iff.rfl

/-- Stanley depth $\mathrm{sdepth}(\mathcal{D}) = \min_{i < r} |Z_i| \in \mathbb{N}^\infty$ of an
indexed family of variable subsets `Z : Fin r → Finset σ` (`⊤` when `r = 0`). -/
noncomputable def decompStanleyDepth {r : ℕ} (Z : Fin r → Finset σ) : ℕ∞ :=
  ⨅ i : Fin r, ((Z i).card : ℕ∞)

/-- Definitional unfolding of `MvPolynomial.decompStanleyDepth`. -/
lemma decompStanleyDepth_def {r : ℕ} (Z : Fin r → Finset σ) :
    decompStanleyDepth Z = ⨅ i : Fin r, ((Z i).card : ℕ∞) := rfl

@[simp, grind =]
theorem decompStanleyDepth_zero (Z : Fin 0 → Finset σ) :
    decompStanleyDepth Z = ⊤ := by
  simp [decompStanleyDepth_def]

@[simp, grind =]
theorem decompStanleyDepth_singleton (Z : Fin 1 → Finset σ) :
    decompStanleyDepth Z = ((Z 0).card : ℕ∞) := by
  rw [decompStanleyDepth_def, ciInf_unique]
  rfl

/-- Lower-bound characterization of `decompStanleyDepth Z` across all summands. -/
theorem le_decompStanleyDepth_iff {r : ℕ} {Z : Fin r → Finset σ} {d : ℕ∞} :
    d ≤ decompStanleyDepth Z ↔ ∀ i : Fin r, d ≤ ((Z i).card : ℕ∞) :=
  le_iInf_iff

/-- Stanley depth $\mathrm{sdepth}(M) = \sup_{\mathcal{D}} \mathrm{sdepth}(\mathcal{D}) \in
\mathbb{N}^\infty$ of a $\mathbb{Z}^\sigma$-graded $S$-module `(M, ℳ)`. -/
noncomputable def stanleyDepth (ℳ : (σ →₀ ℤ) → Submodule K M) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ),
    IsStanleyDecomposition ℳ m Z ∧ d = decompStanleyDepth Z}

/-- Definitional unfolding of `MvPolynomial.stanleyDepth`. -/
lemma stanleyDepth_def (ℳ : (σ →₀ ℤ) → Submodule K M) :
    stanleyDepth ℳ = sSup {d : ℕ∞ | ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ),
      IsStanleyDecomposition ℳ m Z ∧ d = decompStanleyDepth Z} := rfl

/-- Every Stanley decomposition bounds `stanleyDepth ℳ` from below by its depth. -/
theorem decompStanleyDepth_le_stanleyDepth {ℳ : (σ →₀ ℤ) → Submodule K M} {r : ℕ}
    {m : Fin r → M} {Z : Fin r → Finset σ} (hD : IsStanleyDecomposition ℳ m Z) :
    decompStanleyDepth Z ≤ stanleyDepth ℳ :=
  le_sSup ⟨r, m, Z, hD, rfl⟩

/-- Stanley depth is invariant under shifting the multigrading by any `d : σ →₀ ℤ`. -/
@[simp, grind =]
theorem stanleyDepth_shiftMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M) (d : σ →₀ ℤ) :
    stanleyDepth (shiftMultigradedPiece ℳ d) = stanleyDepth ℳ := by
  have hgen : ∀ (m : M) (Z : Finset σ),
      IsStanleyGenerator (shiftMultigradedPiece ℳ d) m Z ↔ IsStanleyGenerator ℳ m Z := by
    intro m Z
    refine and_congr_left' ⟨fun ⟨a, ha⟩ ↦ ⟨a - d, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a + d, ?_⟩⟩
    simpa [shiftMultigradedPiece_apply] using ha
  simp only [stanleyDepth_def, IsStanleyDecomposition, hgen]

private lemma stanleyDepth_le_of_linearEquiv {N : Type*} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial σ K) N] [IsScalarTower K (MvPolynomial σ K) N]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {𝒩 : (σ →₀ ℤ) → Submodule K N}
    (f : M ≃ₗ[MvPolynomial σ K] N) (hf : ∀ a x, x ∈ ℳ a → f x ∈ 𝒩 a) :
    stanleyDepth ℳ ≤ stanleyDepth 𝒩 := by
  let fK : M ≃ₗ[K] N :=
    { f.toAddEquiv with
      map_smul' := fun c x ↦ by
        change f (c • x) = c • f x
        rw [← algebraMap_smul (MvPolynomial σ K), f.map_smul, algebraMap_smul] }
  refine sSup_le ?_
  rintro _ ⟨r, m, Z, ⟨hgen, hint⟩, rfl⟩
  refine decompStanleyDepth_le_stanleyDepth (m := fun i ↦ f (m i)) ⟨fun i ↦ ?_, ?_⟩
  · refine ⟨let ⟨a, ha⟩ := (hgen i).1; ⟨a, hf a (m i) ha⟩, ?_⟩
    intro p q hpq
    apply (hgen i).2
    apply f.injective
    simpa [stanleyEval_apply] using hpq
  · have hmap : (fun i : Fin r ↦ stanleySubspace K (f (m i)) (Z i)) =
        fun i : Fin r ↦ (stanleySubspace K (m i) (Z i)).map fK.toLinearMap := by
      funext i
      ext y
      simp only [mem_stanleySubspace_iff, Submodule.mem_map]
      refine ⟨fun ⟨p, hp⟩ ↦ ⟨rename Subtype.val p • m i, ⟨p, rfl⟩, ?_⟩, ?_⟩
      · simpa [fK] using hp
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, by simp [fK]⟩
    rw [hmap]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · exact iSupIndep.map_of_ker_inf_iSup_le hint.submodule_iSupIndep fK.toLinearMap (by simp)
    · change (⨆ i, (stanleySubspace K (m i) (Z i)).map fK.toLinearMap) = ⊤
      rw [← Submodule.map_iSup, hint.submodule_iSup_eq_top, Submodule.map_top,
        LinearEquiv.range]

/-- Stanley depth is invariant under degree-preserving `S`-linear equivalences. -/
theorem stanleyDepth_congr {N : Type*} [AddCommGroup N] [Module K N]
    [Module (MvPolynomial σ K) N] [IsScalarTower K (MvPolynomial σ K) N]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {𝒩 : (σ →₀ ℤ) → Submodule K N}
    (e : M ≃ₗ[MvPolynomial σ K] N) (he : ∀ a x, x ∈ ℳ a ↔ e x ∈ 𝒩 a) :
    stanleyDepth ℳ = stanleyDepth 𝒩 :=
  le_antisymm (stanleyDepth_le_of_linearEquiv e fun a x hx ↦ (he a x).mp hx)
    (stanleyDepth_le_of_linearEquiv e.symm fun a y hy ↦ (he a (e.symm y)).mpr (by simpa using hy))

end StanleyDefs

section GradedDepthAndConjecture

universe u v w

/-- A polynomial belongs to `coordVarIdeal K Set.univ` if and only if its constant term vanishes. -/
theorem mem_coordVarIdeal_univ_iff_coeff_zero {K σ : Type*} [CommRing K]
    {f : MvPolynomial σ K} :
    f ∈ coordVarIdeal K (Set.univ : Set σ) ↔ f.coeff 0 = 0 := by
  rw [coordVarIdeal_univ, ← ker_constantCoeff, RingHom.mem_ker, constantCoeff_eq]

/-- Over a field `K`, the homogeneous maximal ideal `coordVarIdeal K Set.univ` is maximal. -/
instance instIsMaximalCoordVarIdealUniv (K σ : Type*) [Field K] :
    (coordVarIdeal K (Set.univ : Set σ)).IsMaximal := by
  rw [coordVarIdeal_univ]
  exact isMaximal_idealOfVars σ K

/-- Named theorem alias for `MvPolynomial.instIsMaximalCoordVarIdealUniv`. -/
theorem isMaximal_coordVarIdeal_univ (K σ : Type*) [Field K] :
    (coordVarIdeal K (Set.univ : Set σ)).IsMaximal :=
  instIsMaximalCoordVarIdealUniv K σ

/-- Graded depth $\mathrm{depth}(M) = \mathrm{grade}(\mathfrak{m}, M) \in \mathbb{N}^\infty$ of an
`MvPolynomial σ K`-module `M` with respect to the homogeneous maximal ideal
`coordVarIdeal K Set.univ`. -/
noncomputable def mvPolyGradedDepth (K : Type u) (σ : Type v) (M : Type w) [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module (MvPolynomial σ K) M] : ℕ∞ :=
  (coordVarIdeal K (Set.univ : Set σ)).depth (ModuleCat.of (MvPolynomial σ K) M)

/-- Definitional unfolding of `MvPolynomial.mvPolyGradedDepth`. -/
lemma mvPolyGradedDepth_def (K : Type u) (σ : Type v) (M : Type w) [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module (MvPolynomial σ K) M] :
    mvPolyGradedDepth K σ M =
      (coordVarIdeal K (Set.univ : Set σ)).depth (ModuleCat.of (MvPolynomial σ K) M) := rfl

@[simp, grind =]
theorem mvPolyGradedDepth_of_subsingleton (K : Type u) (σ : Type v) (M : Type w) [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [Subsingleton M] :
    mvPolyGradedDepth K σ M = ⊤ :=
  Ideal.depth_eq_top_of_subsingleton _ (ModuleCat.of (MvPolynomial σ K) M)

/-- Invariance of `mvPolyGradedDepth K σ` under `MvPolynomial σ K`-linear equivalence. -/
theorem mvPolyGradedDepth_congr {K : Type u} {σ : Type v} {M N : Type w} [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [AddCommGroup N] [Module (MvPolynomial σ K) N] (e : M ≃ₗ[MvPolynomial σ K] N) :
    mvPolyGradedDepth K σ M = mvPolyGradedDepth K σ N :=
  Ideal.depth_eq_of_linearEquiv _ e

/-- Over `MvPolynomial σ K` (`[Field K] [Finite σ]`), `mvPolyGradedDepth K σ M` agrees with the
local depth of `LocalizedModule 𝔪.primeCompl M` over `Localization.AtPrime 𝔪`. -/
theorem mvPolyGradedDepth_eq_localDepth {K : Type u} {σ : Type v} {M : Type w} [Field K]
    [Finite σ] [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] :
    mvPolyGradedDepth K σ M =
      IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime (coordVarIdeal K (Set.univ : Set σ)))
          (LocalizedModule (coordVarIdeal K (Set.univ : Set σ)).primeCompl M)) := by
  let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  have hmax : 𝔪.IsMaximal := isMaximal_coordVarIdeal_univ K σ
  rw [mvPolyGradedDepth_def, Ideal.depth_eq_iInf_prime]
  let p₀ : PrimeSpectrum (MvPolynomial σ K) := ⟨𝔪, hmax.isPrime⟩
  refine le_antisymm (iInf₂_le p₀ le_rfl) (le_iInf₂ fun p hp ↦ ?_)
  have hp_eq : p = p₀ := PrimeSpectrum.ext (hmax.eq_of_le p.isPrime.ne_top hp).symm
  subst hp_eq
  exact le_rfl

/-- Stanley's conjecture $\mathrm{sdepth}(M) \ge \mathrm{depth}(M)$ for a $\mathbb{Z}^\sigma$-graded
`MvPolynomial σ K`-module `(M, ℳ)`. -/
def SatisfiesStanleyConjecture {K : Type u} {σ : Type v} {M : Type w} [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module K M]
    [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    (ℳ : (σ →₀ ℤ) → Submodule K M) : Prop :=
  mvPolyGradedDepth K σ M ≤ stanleyDepth ℳ

@[simp, grind =]
theorem satisfiesStanleyConjecture_iff {K : Type u} {σ : Type v} {M : Type w} [CommRing K]
    [Small.{w} (MvPolynomial σ K)] [AddCommGroup M] [Module K M]
    [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} :
    SatisfiesStanleyConjecture ℳ ↔ mvPolyGradedDepth K σ M ≤ stanleyDepth ℳ := Iff.rfl

end GradedDepthAndConjecture

/-! ### 4. Nontrivial positive and negative Stanley generator witnesses -/

/-- Over `ℚ[X₀, X₁]`, `(1, Finset.univ)` is a Stanley generator while `(0, Finset.univ)` is not. -/
theorem exists_isStanleyGenerator_and_not :
    (∃ m : MvPolynomial (Fin 2) ℚ,
      IsStanleyGenerator (multigradedPiece ℚ (Fin 2)) m Finset.univ) ∧
    (∃ m : MvPolynomial (Fin 2) ℚ,
      ¬ IsStanleyGenerator (multigradedPiece ℚ (Fin 2)) m Finset.univ) := by
  refine ⟨⟨1, ⟨0, by simpa using monomial_mem_multigradedPiece (0 : Fin 2 →₀ ℕ) (1 : ℚ)⟩, ?_⟩,
    ⟨0, fun h ↦ h.ne_zero rfl⟩⟩
  intro f g hfg
  simp only [stanleyEval_apply, smul_eq_mul, mul_one] at hfg
  exact rename_injective _ Subtype.val_injective hfg

end MvPolynomial
