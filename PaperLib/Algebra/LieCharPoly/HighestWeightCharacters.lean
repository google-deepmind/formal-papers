module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.Multiplicity
public import TauCeti.Algebra.Lie.Weights.FormalCharacter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Invariant
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator

import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Lie.HighestWeight.AbsoluteIrreducibility
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Freudenthal
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Separation
import TauCeti.Algebra.Lie.HighestWeight.Trivial
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.Weights.Casimir
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.InvariantForm
import TauCeti.Algebra.Lie.Weights.Projection
import TauCeti.Algebra.Lie.Weights.Reflection
import TauCeti.Algebra.Lie.Weights.Trace
import TauCeti.Data.Finset.Basic
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.IntegralDetermination

/-!
# Split-Field Highest-Weight Decomposition and Weyl Character Formula

This module generalizes highest-weight module decomposition, Weyl invariance of formal characters,
and the Weyl character and denominator formulas from algebraically closed characteristic-zero fields
to arbitrary characteristic-zero fields equipped with a splitting Cartan subalgebra
`[IsTriangularizable K H L]`.

## Main declarations

* `LieModule.exists_isHighestWeightVector_of_isTriangularizable`,
  `LieModule.exists_isDominantIntegral_lieModuleEquiv_irreducibleQuotient_of_split`,
  `LieModule.nonempty_lieModuleEquiv_directSum_irreducibleQuotient_of_isTriangularizable`,
  `LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv_directSum_irreducibleQuotient`:
  complete reducibility and unique irreducible highest-weight decomposition over any split
  characteristic-zero field.
* `LieModule.splitIrreducibleFormalCharacter`,
  `LieModule.formalCharacter_eq_finsum_isotypicMultiplicity_smul_of_isTriangularizable`:
  character decomposition of finite-dimensional modules into split irreducible characters.
* `LieModule.finrank_weightSpace_sub_apply_coroot_smul_of_isTriangularizable`,
  `LieModule.finrank_weightSpace_weylGroup_smul_of_isTriangularizable`,
  `LieModule.isWeylInvariant_formalCharacter_of_isTriangularizable`,
  `LieModule.isDotAlternating_formalCharacter_mul_weylDenominator_of_isTriangularizable`:
  Weyl invariance of weight multiplicities and formal characters over a splitting Cartan subalgebra.
* `LieModule.formalCharacter_mul_weylDenominator_eq_weylNumerator_of_isTriangularizable`,
  `LieModule.weylDenominator_eq_weylNumerator_zero_of_isTriangularizable`:
  the Weyl character and denominator formulas over a splitting Cartan subalgebra.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

open scoped BigOperators DirectSum

namespace LieModule

open Finset LieAlgebra TauCeti Module

section SplitHighestWeight

universe u v w w₁

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section ExistenceAndDecomposition

variable (b : (IsKilling.rootSystem H).Base)
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

/-- Every nontrivial finite-dimensional `L`-module over a characteristic-zero field with a
splitting Cartan subalgebra `H` carries a highest weight vector for any base `b`. -/
theorem exists_isHighestWeightVector_of_isTriangularizable [Nontrivial M] :
    ∃ (lam : Dual K H) (v : M), IsHighestWeightVector b lam v := by
  classical
  have hmax : ∃ χ : Weight K H M, ∀ i ∈ posRoots (IsKilling.rootSystem H) b,
      genWeightSpace M ((i : H → K) + (χ : H → K)) = ⊥ := by
    by_contra hcon; push Not at hcon; choose r hrpos hrne using hcon
    let nxt : Weight K H M → Weight K H M := fun χ ↦ ⟨(r χ : H → K) + (χ : H → K), hrne χ⟩
    obtain ⟨χ₀⟩ := nonempty_weight K H M
    have telescope : ∀ p q : ℕ, p ≤ q → ((nxt^[q] χ₀ : Weight K H M) : H → K) =
        (∑ i ∈ Finset.Ico p q, ((r (nxt^[i] χ₀) : H → K))) +
          ((nxt^[p] χ₀ : Weight K H M) : H → K) := fun p q hpq ↦ by
      induction q, hpq using Nat.le_induction with
      | base => simp
      | succ q hq ih =>
        rw [Function.iterate_succ_apply', Finset.sum_Ico_succ_top hq]
        change (r (nxt^[q] χ₀) : H → K) + ((nxt^[q] χ₀ : Weight K H M) : H → K) = _
        rw [ih]; abel
    have key : ∀ p q : ℕ, p < q → nxt^[p] χ₀ ≠ nxt^[q] χ₀ := fun p q hpq hEq ↦ by
      have hsum : (∑ i ∈ Finset.Ico p q, ((r (nxt^[i] χ₀) : H → K))) = 0 := by
        have h := telescope p q hpq.le; rw [← hEq] at h; exact add_eq_right.mp h.symm
      refine sum_root_ne_zero_of_mem_posRoots (IsKilling.rootSystem H) b
        (Finset.nonempty_Ico.mpr hpq) (fun i _ ↦ hrpos (nxt^[i] χ₀)) (LinearMap.ext fun x ↦ ?_)
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      exact (Finset.sum_apply x _ _).symm.trans (congrFun hsum x)
    obtain ⟨p, q, hpq, hEq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ nxt^[k] χ₀
    rcases hpq.lt_or_gt with h | h <;> [exact key p q h hEq; exact key q p h hEq.symm]
  obtain ⟨χ, hχ⟩ := hmax; obtain ⟨v, hv, hv0⟩ := χ.exists_ne_zero
  refine ⟨(χ : Dual K H), v, isHighestWeightVector_of_forall_rootSpace hv0
    (mem_genWeightSpace_iff_forall_lie_eq_smul.mp (by simpa using hv)) fun i hi x hx ↦ ?_⟩
  have hmem : ⁅x, v⁆ ∈ genWeightSpace M ((i : H → K) + ((χ : Dual K H) : H → K)) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace hx (by simpa using hv)
  rw [show ((χ : Dual K H) : H → K) = (χ : H → K) from by ext; simp, hχ i hi] at hmem
  exact (LieSubmodule.mem_bot ⁅x, v⁆).mp hmem

/-- Every finite-dimensional irreducible `L`-module over a characteristic-zero field with a
splitting Cartan subalgebra is isomorphic to `irreducibleQuotient b lam` for a dominant integral
weight `lam`. -/
theorem exists_isDominantIntegral_lieModuleEquiv_irreducibleQuotient_of_split
    [LieModule.IsIrreducible K L M] :
    ∃ lam : Dual K H, IsDominantIntegral b lam ∧
      Nonempty (M ≃ₗ⁅K,L⁆ irreducibleQuotient b lam) := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible (R := K) (L := L) (M := M)
  obtain ⟨lam, v, hv⟩ := exists_isHighestWeightVector_of_isTriangularizable (M := M) b
  exact ⟨lam, hv.isDominantIntegral, nonempty_lieModuleEquiv_of_isHighestWeightVector hv
    (isHighestWeightVector_irreducibleQuotientGenerator b lam)⟩

/-- Over a splitting Cartan subalgebra, `Hom_L(L(lam), S)` has dimension `1` when `L(lam) ≃ S`,
for any dominant integral `lam` and finite-dimensional irreducible `S`. -/
theorem finrank_lieModuleHom_irreducibleQuotient_eq_one {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {S : Type w₁} [AddCommGroup S] [Module K S]
    [LieRingModule L S] [LieModule K L S]
    (he : Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ S)) :
    finrank K (irreducibleQuotient b lam →ₗ⁅K,L⁆ S) = 1 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  obtain ⟨e⟩ := he; rw [← e.congrRight.finrank_eq]
  have hhw := isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hgen := lieSpan_irreducibleQuotientGenerator_eq_top b lam
  let φ : K ≃ₗ[K] (irreducibleQuotient b lam →ₗ⁅K,L⁆ irreducibleQuotient b lam) :=
    { toFun := fun c ↦ c • LieModuleHom.id
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun r a ↦ smul_assoc r a _
      invFun := fun f ↦ (hhw.existsUnique_endomorphism_eq_smul hgen f).choose
      left_inv := fun c ↦ ((hhw.existsUnique_endomorphism_eq_smul hgen
        (c • LieModuleHom.id)).choose_spec.2 c rfl).symm
      right_inv := fun f ↦ ((hhw.existsUnique_endomorphism_eq_smul hgen f).choose_spec.1).symm }
  rw [← φ.finrank_eq, Module.finrank_self]

/-- Over a splitting Cartan subalgebra, `Hom_L(L(lam), S)` has dimension `0` when `L(lam)` is not
equivalent to `S`. -/
theorem finrank_lieModuleHom_irreducibleQuotient_eq_zero {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) {S : Type w₁} [AddCommGroup S] [Module K S]
    [LieRingModule L S] [LieModule K L S] [LieModule.IsIrreducible K L S]
    (he : ¬ Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ S)) :
    finrank K (irreducibleQuotient b lam →ₗ⁅K,L⁆ S) = 0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have _ : Subsingleton (irreducibleQuotient b lam →ₗ⁅K,L⁆ S) :=
    TauCeti.LieModule.subsingleton_lieModuleHom_of_isEmpty_lieModuleEquiv (not_nonempty_iff.mp he)
  exact Module.finrank_zero_of_subsingleton

omit [FiniteDimensional K M] in
/-- Over a splitting Cartan subalgebra, `isotypicMultiplicity K L M (irreducibleQuotient b lam)`
counts the summands equivalent to `irreducibleQuotient b lam` in any internal decomposition of `M`
into irreducibles. -/
theorem isotypicMultiplicity_irreducibleQuotient_eq_ncard_of_isInternal
    {lam : Dual K H} (hlam : IsDominantIntegral b lam)
    {ι : Type w₁} [DecidableEq ι] [Finite ι] (N : ι → LieSubmodule K L M)
    (h : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)
    (hirr : ∀ i, LieModule.IsIrreducible K L (N i)) :
    LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) =
      {i | Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ N i)}.ncard := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hfin : ∀ i, FiniteDimensional K (irreducibleQuotient b lam →ₗ⁅K,L⁆ N i) := fun i ↦
    have _ := hirr i; TauCeti.LieModule.finite_lieModuleHom_of_isIrreducible
  rw [LieModule.isotypicMultiplicity_def,
    TauCeti.LieModule.finrank_lieModuleHom_eq_sum_of_isInternal _ N h hfin]
  have hsum : ∀ i : ι, finrank K (irreducibleQuotient b lam →ₗ⁅K,L⁆ N i) =
      if Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ N i) then 1 else 0 := fun i ↦ by
    have _ := hirr i
    by_cases he : Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ N i)
    · rw [finrank_lieModuleHom_irreducibleQuotient_eq_one b hlam he]; simp [he]
    · rw [finrank_lieModuleHom_irreducibleQuotient_eq_zero b hlam he]; simp [he]
  rw [Finset.sum_congr rfl fun i _ ↦ hsum i, Finset.sum_boole,
    Set.ncard_eq_toFinset_card' {i | Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ N i)}]
  simp

omit [FiniteDimensional K M] in
/-- Summands labelled by `lam` in a decomposition of `M` into irreducibles are counted by
`isotypicMultiplicity K L M (irreducibleQuotient b lam)`. -/
theorem natCard_eq_isotypicMultiplicity_irreducibleQuotient_of_isTriangularizable
    {ι : Type w₁} [Finite ι] [DecidableEq ι] (N : ι → LieSubmodule K L M)
    (h : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)
    (hirr : ∀ i, LieModule.IsIrreducible K L (N i)) (c : ι → Dual K H)
    (hc : ∀ i, Nonempty ((N i : Type w) ≃ₗ⁅K,L⁆ irreducibleQuotient b (c i)))
    {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    Nat.card {i // c i = lam} =
      LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hset : {i | Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ (N i : Type w))} =
      {i | c i = lam} := by
    ext i; constructor
    · rintro ⟨e⟩
      exact ((nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
        (isHighestWeightVector_irreducibleQuotientGenerator b lam)
        (isHighestWeightVector_irreducibleQuotientGenerator b (c i))).mp
          ⟨e.trans (hc i).some⟩).symm
    · exact fun hi ↦ ⟨(hi ▸ (hc i).some).symm⟩
  rw [isotypicMultiplicity_irreducibleQuotient_eq_ncard_of_isInternal b hlam N h hirr, hset,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

/-- Every finite-dimensional module over a Killing Lie algebra with a splitting Cartan subalgebra
decomposes as an explicit direct sum of irreducible highest-weight modules `L(lam)` indexed by
dominant integral weights with multiplicities `isotypicMultiplicity K L M (L(lam))`. -/
theorem nonempty_lieModuleEquiv_directSum_irreducibleQuotient_of_isTriangularizable :
    Nonempty (M ≃ₗ⁅K,L⁆
      ⨁ q : (Σ lam : {l : Dual K H // IsDominantIntegral b l},
          Fin (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val))),
        irreducibleQuotient b q.1.val) := by
  classical
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible_of_isKilling K L M
  choose c hcdom hcequiv using fun i ↦
    have _ := hirr i
    exists_isDominantIntegral_lieModuleEquiv_irreducibleQuotient_of_split
      (M := (N i : Type w)) b
  refine DirectSum.nonempty_lieModuleEquiv_sigma_of_isInternal
    (S := fun s : {l : Dual K H // IsDominantIntegral b l} ↦ irreducibleQuotient b s.val)
    (m := fun s ↦ LieModule.isotypicMultiplicity K L M (irreducibleQuotient b s.val))
    N hint (fun i ↦ ⟨c i, hcdom i⟩) hcequiv fun s ↦ ?_
  have hiff : ∀ i, ((⟨c i, hcdom i⟩ : {l : Dual K H // IsDominantIntegral b l}) = s) ↔
      c i = (s : Dual K H) := fun _ ↦ Subtype.ext_iff
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact natCard_eq_isotypicMultiplicity_irreducibleQuotient_of_isTriangularizable
    b N hint hirr c hcequiv s.property

omit [FiniteDimensional K M] in
/-- Uniqueness of multiplicities in any direct-sum decomposition into `irreducibleQuotient b lam`
summands over a finitely supported multiplicity function. -/
theorem isotypicMultiplicity_eq_of_lieModuleEquiv_directSum_irreducibleQuotient
    (c : {l : Dual K H // IsDominantIntegral b l} → ℕ) (hc : Function.HasFiniteSupport c)
    (e : M ≃ₗ⁅K,L⁆ ⨁ q : (Σ lam : {l : Dual K H // IsDominantIntegral b l}, Fin (c lam)),
      irreducibleQuotient b q.1.val)
    (lam : {l : Dual K H // IsDominantIntegral b l}) :
    LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) = c lam := by
  classical
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  have _ : Fintype (Σ mu : {l : Dual K H // IsDominantIntegral b l}, Fin (c mu)) :=
    @Fintype.ofFinite _ <| by
      have hfinS : Finite (Function.support c) := (hc : (Function.support c).Finite).to_subtype
      exact Finite.of_injective (fun q : (Σ mu : {l : Dual K H // IsDominantIntegral b l},
          Fin (c mu)) ↦ (⟨⟨q.1, Fin.pos q.2 |>.ne'⟩, q.2⟩ :
            Σ mu : Function.support c, Fin (c mu.val))) <| by
        rintro ⟨mu₁, j₁⟩ ⟨mu₂, j₂⟩ h; cases h; rfl
  rw [LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv e,
    LieModule.isotypicMultiplicity_directSum]
  · have hterm : ∀ q : (Σ mu : {l : Dual K H // IsDominantIntegral b l}, Fin (c mu)),
        LieModule.isotypicMultiplicity K L (irreducibleQuotient b q.1.val)
          (irreducibleQuotient b lam.val) = if q.1 = lam then 1 else 0 := fun q ↦ by
      have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral q.1.property
      rw [LieModule.isotypicMultiplicity_def]
      by_cases hq : q.1 = lam
      · subst hq
        rw [finrank_lieModuleHom_irreducibleQuotient_eq_one b q.1.property
          ⟨LieModuleEquiv.refl⟩]; simp
      · have hno : ¬ Nonempty (irreducibleQuotient b lam.val ≃ₗ⁅K,L⁆ irreducibleQuotient b q.1.val)
        :=
          fun hne ↦ hq <| Subtype.ext ((nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
            (isHighestWeightVector_irreducibleQuotientGenerator b lam.val)
            (isHighestWeightVector_irreducibleQuotientGenerator b q.1.val)).mp hne).symm
        rw [finrank_lieModuleHom_irreducibleQuotient_eq_zero b lam.property hno]; simp [hq]
    have hsub : (Finset.univ : Finset (Σ mu : {l : Dual K H // IsDominantIntegral b l},
        Fin (c mu))) = hc.toFinset.sigma fun _ ↦ Finset.univ := by
      ext ⟨mu, j⟩; simp [hc.mem_toFinset, (Fin.pos j).ne']
    have hconst (x : {l : Dual K H // IsDominantIntegral b l}) :
        (∑ _ : Fin (c x), (if x = lam then 1 else 0)) = if x = lam then c x else 0 := by simp
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, hsub, Finset.sum_sigma]
    simp_rw [hconst]; simp only [Finset.sum_ite_eq', hc.mem_toFinset]
    split_ifs with h <;> [rfl; exact (not_not.mp h).symm]
  · intro q; have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral q.1.property
    exact TauCeti.LieModule.finite_lieModuleHom_of_isIrreducible

end ExistenceAndDecomposition

section SplitCharacter

variable (b : (IsKilling.rootSystem H).Base)

/-- The formal character of `irreducibleQuotient b lam` for a dominant integral weight `lam`,
without requiring `K` to be algebraically closed. -/
@[expose] noncomputable def splitIrreducibleFormalCharacter
    (lam : {l : Dual K H // IsDominantIntegral b l}) : AddMonoidAlgebra ℤ (Dual K H) :=
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  formalCharacter K H (irreducibleQuotient b lam.val)

@[simp]
theorem splitIrreducibleFormalCharacter_def
    (lam : {l : Dual K H // IsDominantIntegral b l})
    [FiniteDimensional K (irreducibleQuotient b lam.val)] :
    splitIrreducibleFormalCharacter b lam = formalCharacter K H (irreducibleQuotient b lam.val) :=
      rfl

@[simp]
theorem splitIrreducibleFormalCharacter_ne_zero
    (lam : {l : Dual K H // IsDominantIntegral b l}) :
    splitIrreducibleFormalCharacter b lam ≠ 0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  have _ := LieModule.nontrivial_of_isIrreducible (R := K) (L := L)
    (M := irreducibleQuotient b lam.val)
  rw [splitIrreducibleFormalCharacter_def, Ne, formalCharacter_eq_zero_iff, Module.finrank_zero_iff]
  exact not_subsingleton _

variable {b}

/-- Any irreducible `L(lam)` occurring with nonzero multiplicity in `M` has `lam` as a weight of
`M`, without requiring `K` to be algebraically closed. -/
theorem genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero'
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {lam : Dual K H} (h : LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam) ≠ 0) :
    genWeightSpace M (lam : H → K) ≠ ⊥ := by
  have hsub : ¬ Subsingleton (irreducibleQuotient b lam →ₗ⁅K,L⁆ M) := fun hsub ↦
    h (by rw [LieModule.isotypicMultiplicity_def]; exact finrank_zero_of_subsingleton)
  obtain ⟨f, hf⟩ : ∃ f : irreducibleQuotient b lam →ₗ⁅K,L⁆ M, f ≠ 0 := by
    rw [not_subsingleton_iff_nontrivial] at hsub; exact exists_ne 0
  have hfv : f (irreducibleQuotientGenerator b lam) ≠ 0 := fun h0 ↦ by
    have htop : f.ker = ⊤ := top_unique <| by
      rw [← lieSpan_irreducibleQuotientGenerator_eq_top b lam, LieSubmodule.lieSpan_le]
      exact Set.singleton_subset_iff.mpr h0
    exact hf (LieModuleHom.ext fun x ↦ (htop ▸ LieSubmodule.mem_top x : x ∈ f.ker))
  exact ((isHighestWeightVector_irreducibleQuotientGenerator b lam).map f hfv).genWeightSpace_ne_bot

private theorem finite_support_isotypicMultiplicity_smul {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    (b : (IsKilling.rootSystem H).Base)
    (f : {l : Dual K H // IsDominantIntegral b l} → AddMonoidAlgebra ℤ (Dual K H)) :
    Function.HasFiniteSupport fun lam : {l : Dual K H // IsDominantIntegral b l} ↦
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) • f lam := by
  refine ((formalCharacter K H M).coeff.support : Set (Dual K H)).toFinite.preimage
    Subtype.val_injective.injOn |>.subset fun lam hlam ↦ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff, Ne,
    formalCharacter_coeff_eq_zero_iff]
  exact genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero' (b := b)
    (M := M) fun h0 ↦ hlam (by simp [h0])

variable (b) in
/-- Over a splitting Cartan subalgebra, the formal character of any finite-dimensional module `M`
equals the multiplicity-weighted sum of the irreducible characters `L(lam)` over dominant
integral weights. -/
theorem formalCharacter_eq_finsum_isotypicMultiplicity_smul_of_isTriangularizable
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    formalCharacter K H M =
      ∑ᶠ lam : {l : Dual K H // IsDominantIntegral b l},
        (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
          splitIrreducibleFormalCharacter b lam := by
  classical
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible_of_isKilling K L M
  choose c hcdom hcequiv using fun i ↦
    have _ := hirr i
    exists_isDominantIntegral_lieModuleEquiv_irreducibleQuotient_of_split (M := (N i : Type w)) b
  let d : Fin k → {l : Dual K H // IsDominantIntegral b l} := fun i ↦ ⟨c i, hcdom i⟩
  have hcard : ∀ lam : {l : Dual K H // IsDominantIntegral b l},
      (Finset.univ.filter fun i ↦ d i = lam).card =
        LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) := fun lam ↦ by
    rw [← natCard_eq_isotypicMultiplicity_irreducibleQuotient_of_isTriangularizable
        b N hint hirr c hcequiv lam.property, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext i; simp [d, Subtype.ext_iff]
  have hchar : ∀ i, formalCharacter K H (N i : Type w) =
      splitIrreducibleFormalCharacter b (d i) := fun i ↦ by
    have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (hcdom i)
    rw [splitIrreducibleFormalCharacter_def]
    exact formalCharacter_congr ((hcequiv i).some.restrictLie H)
  have hsupp : (Function.support fun lam : {l : Dual K H // IsDominantIntegral b l} ↦
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
        splitIrreducibleFormalCharacter b lam) ⊆ (Finset.univ.image d : Finset _) := by
    intro lam hlam; by_contra hmem; refine hlam ?_
    have : (Finset.univ.filter fun i ↦ d i = lam).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi ↦ hmem <|
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
          (Finset.mem_filter.mp hi).2⟩))
    simp only [← hcard lam, this, Nat.cast_zero, zero_smul]
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp, formalCharacter_eq_sum_of_isInternal hint]
  simp only [hchar]; rw [Finset.sum_comp (fun lam ↦ splitIrreducibleFormalCharacter b lam) d]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [← Nat.cast_smul_eq_nsmul ℤ, hcard lam]

end SplitCharacter

section SplitWeylInvariance

variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

private theorem finrank_weightSpace_eq_finrank_eigenspace_restrict' {α : Weight K H L} {χ : H → K}
    {p q n : ℤ} (hα : α.IsNonZero) (hn : χ (IsKilling.coroot α) = (n : K)) {N : Submodule K M}
    (hN : N = (genWeightSpaceChain M (⇑α) χ p q).toSubmodule)
    (hA : ∀ v ∈ N, toEnd K H M (IsKilling.coroot α) v ∈ N) {j : ℤ} (hj : j ∈ Set.Ioo p q) :
    finrank K (weightSpace M (j • ⇑α + χ)) =
      finrank K (Module.End.eigenspace
        ((toEnd K H M (IsKilling.coroot α)).restrict hA) ((2 * j + n : ℤ) : K)) := by
  subst hN
  set A : Module.End K M := toEnd K H M (IsKilling.coroot α)
  let g : ℤ → K := fun i ↦ ((2 * i + n : ℤ) : K)
  have hval : ∀ i : ℤ, (i • ⇑α + χ) (IsKilling.coroot α) = g i := fun i ↦ by
    simp [g, IsKilling.root_apply_coroot hα, hn, zsmul_eq_mul, mul_comm]
  have hginj : Function.Injective g := fun i i' hii' ↦ by
    have : 2 * i + n = 2 * i' + n := Int.cast_injective hii'; omega
  have hWle : ∀ i : ℤ, (weightSpace M (i • ⇑α + χ)).toSubmodule ≤ A.eigenspace (g i) :=
    fun i m hm ↦ by rw [Module.End.mem_eigenspace_iff, ← hval i]; exact (mem_weightSpace _ m).1 hm _
  have hNsup : (genWeightSpaceChain M (⇑α) χ p q).toSubmodule =
      ⨆ i ∈ Set.Ioo p q, (weightSpace M (i • ⇑α + χ)).toSubmodule := by
    rw [genWeightSpaceChain_def]
    simp only [genWeightSpace_eq_weightSpace, LieSubmodule.iSup_toSubmodule]
  rw [← Submodule.finrank_map_subtype_eq (genWeightSpaceChain M (⇑α) χ p q).toSubmodule,
    ← Submodule.inf_genEigenspace A _ hA, hNsup,
    A.biSup_inf_genEigenspace_eq_of_mem (n := 1) (s := Set.Ioo p q)
      (fun i ↦ (weightSpace M (i • ⇑α + χ)).toSubmodule) g (fun i _ ↦ hWle i) hj
      fun i _ hij hcon ↦ hij (hginj hcon), LieSubmodule.finrank_toSubmodule]

private theorem finrank_weightSpace_neg_sub_zsmul_add' {α : Weight K H L} {χ : H → K} {n : ℤ}
    (hn : χ (IsKilling.coroot α) = (n : K)) (k : ℤ) :
    finrank K (weightSpace M ((-k - n) • ⇑α + χ)) = finrank K (weightSpace M (k • ⇑α + χ)) := by
  by_cases hα : α.IsNonZero
  swap
  · have hz : (⇑α : H → K) = 0 := Weight.IsZero.eq (not_not.1 hα)
    rw [show ((-k - n) • ⇑α + χ) = k • ⇑α + χ by rw [hz, smul_zero, smul_zero]]
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hh : h = (IsKilling.coroot α : L) := ht.h_eq_coroot hα he hf
  set B : ℤ := (k.natAbs : ℤ) + (n.natAbs : ℤ) + 1
  have hcut : ∀ {β : H → K}, β ≠ 0 → ∃ j : ℤ, B < j ∧ genWeightSpace M (j • β + χ) = ⊥ :=
    fun {β} hβ ↦ by
      obtain ⟨j, hj, hj'⟩ := ((Filter.eventually_gt_atTop B.toNat).and
        (eventually_genWeightSpace_smul_add_eq_bot M β χ hβ)).exists
      exact ⟨(j : ℤ), lt_of_le_of_lt (Int.self_le_toNat B) (by exact_mod_cast hj),
        by rwa [natCast_zsmul]⟩
  obtain ⟨q, hqb, hq⟩ := hcut hα; obtain ⟨r, hrb, hr⟩ := hcut (neg_ne_zero.2 hα)
  have hp : genWeightSpace M ((-r) • ⇑α + χ) = ⊥ := by rwa [neg_smul, ← smul_neg]
  set p : ℤ := -r
  let N' : LieSubmodule K (ht.toLieSubalgebra K) M :=
    ht.lieSubmoduleOfStable (genWeightSpaceChain M (⇑α) χ p q).toSubmodule
      (fun _ hm ↦ lie_mem_genWeightSpaceChain_of_genWeightSpace_eq_bot_right M (⇑α) χ p q hq he hm)
      (fun _ hm ↦ lie_mem_genWeightSpaceChain_of_genWeightSpace_eq_bot_left M (⇑α) χ p q hp hf hm)
  have hN'S : N'.toSubmodule = (genWeightSpaceChain M (⇑α) χ p q).toSubmodule :=
    ht.lieSubmoduleOfStable_toSubmodule _ _ _
  have hA : ∀ v ∈ N'.toSubmodule, toEnd K H M (IsKilling.coroot α) v ∈ N'.toSubmodule := by
    rw [hN'S]; exact fun v hv ↦ (genWeightSpaceChain M (⇑α) χ p q).lie_mem hv
  have hsym : ∀ c : K,
      finrank K (Module.End.eigenspace ((toEnd K H M (IsKilling.coroot α)).restrict hA) c) =
      finrank K (Module.End.eigenspace ((toEnd K H M (IsKilling.coroot α)).restrict hA) (-c)) := by
    intro c
    rw [← ht.toEnd_h_eq_restrict N' hh hA]
    exact finrank_eigenspace_toEnd_neg (M := N') ht.isSl2Triple_restrict c
  have heigen : ((2 * (-k - n) + n : ℤ) : K) = -((2 * k + n : ℤ) : K) := by push_cast; ring
  rw [finrank_weightSpace_eq_finrank_eigenspace_restrict' hα hn hN'S hA ⟨by omega, by omega⟩,
    finrank_weightSpace_eq_finrank_eigenspace_restrict' hα hn hN'S hA ⟨by omega, by omega⟩,
    heigen, ← hsym]

private theorem weightSpace_eq_bot_of_forall_apply_coroot_ne_intCast' (α : Weight K H L)
    {ψ : H → K} (hψ : ∀ z : ℤ, ψ (IsKilling.coroot α) ≠ (z : K)) : weightSpace M ψ = ⊥ :=
  eq_bot_iff.2 <| (weightSpace_le_genWeightSpace M ψ).trans <|
    (genWeightSpace_le_genWeightSpaceOf M (IsKilling.coroot α) ψ).trans_eq
      (genWeightSpaceOf_coroot_eq_bot_of_forall_ne_intCast hψ)

/-- Reflection in a root preserves weight multiplicities over any splitting Cartan subalgebra,
without requiring `K` to be algebraically closed. -/
theorem finrank_weightSpace_sub_apply_coroot_smul_of_isTriangularizable
    (α : Weight K H L) (χ : H → K) :
    finrank K (weightSpace M (χ - χ (IsKilling.coroot α) • ⇑α)) = finrank K (weightSpace M χ) := by
  by_cases hα : α.IsNonZero
  swap
  · have hz : (⇑α : H → K) = 0 := Weight.IsZero.eq (not_not.1 hα)
    rw [show χ - χ (IsKilling.coroot α) • ⇑α = χ by rw [hz, smul_zero, sub_zero]]
  by_cases hint : ∃ n : ℤ, χ (IsKilling.coroot α) = (n : K)
  · obtain ⟨n, hn⟩ := hint
    have hkey := finrank_weightSpace_neg_sub_zsmul_add' (M := M) hn 0; rw [hn]
    have h₁ : ((0 : ℤ) • ⇑α + χ) = χ := by simp
    have h₂ : ((-0 - n) • ⇑α + χ) = χ - (n : K) • ⇑α := by rw [Int.cast_smul_eq_zsmul K]; module
    rwa [h₁, h₂] at hkey
  · push Not at hint
    have hrefl : (χ - χ (IsKilling.coroot α) • ⇑α) (IsKilling.coroot α) =
        -χ (IsKilling.coroot α) := by
      simp only [Pi.sub_apply, Pi.smul_apply, IsKilling.root_apply_coroot hα, smul_eq_mul]; ring
    have hint' : ∀ z : ℤ, (χ - χ (IsKilling.coroot α) • ⇑α) (IsKilling.coroot α) ≠ (z : K) :=
      fun z hz ↦ hint (-z) (by rw [hrefl, neg_eq_iff_eq_neg] at hz; rw [hz, Int.cast_neg])
    rw [weightSpace_eq_bot_of_forall_apply_coroot_ne_intCast' α hint,
      weightSpace_eq_bot_of_forall_apply_coroot_ne_intCast' α hint']

private theorem finrank_weightSpace_weylGroup_smul_of_mem' {w : (IsKilling.rootSystem H).Aut}
    (hw : w ∈ (IsKilling.rootSystem H).weylGroup) (χ : Dual K H) :
    finrank K (weightSpace M ⇑(w • χ)) = finrank K (weightSpace M ⇑χ) := by
  induction hw using RootPairing.weylGroup.induction generalizing χ with
  | mem i => rw [RootPairing.Equiv.reflection_smul, coe_rootSystem_reflection_apply]
             exact finrank_weightSpace_sub_apply_coroot_smul_of_isTriangularizable _ _
  | one => rw [one_smul]
  | mul x y _ _ ihx ihy => rw [mul_smul, ihx, ihy]

/-- Weight multiplicities of a finite-dimensional module over a Killing Lie algebra are invariant
under the Weyl group of any splitting Cartan subalgebra, without requiring `K` to be algebraically
closed. -/
theorem finrank_weightSpace_weylGroup_smul_of_isTriangularizable
    (w : (IsKilling.rootSystem H).weylGroup) (χ : Dual K H) :
    finrank K (weightSpace M ⇑(w • χ)) = finrank K (weightSpace M ⇑χ) :=
  finrank_weightSpace_weylGroup_smul_of_mem' w.property χ

/-- Over a splitting Cartan subalgebra, `formalCharacter K H M` is Weyl-invariant. -/
theorem isWeylInvariant_formalCharacter_of_isTriangularizable :
    IsWeylInvariant (IsKilling.rootSystem H) (formalCharacter K H M) :=
  (isWeylInvariant_iff _ _).mpr fun w χ ↦ by
    rw [formalCharacter_coeff, formalCharacter_coeff, genWeightSpace_eq_weightSpace,
      genWeightSpace_eq_weightSpace, finrank_weightSpace_weylGroup_smul_of_isTriangularizable]

/-- Over a splitting Cartan subalgebra, `ch(M) * Δ` is dot-alternating for any finite-dimensional
module `M`. -/
theorem isDotAlternating_formalCharacter_mul_weylDenominator_of_isTriangularizable
    (b : (IsKilling.rootSystem H).Base) :
    IsDotAlternating (IsKilling.rootSystem H) b
      (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b) :=
  (isWeylInvariant_formalCharacter_of_isTriangularizable (M := M)).mul_isDotAlternating
    (isDotAlternating_weylDenominator (IsKilling.rootSystem H) b)

end SplitWeylInvariance

section SplitWeylCharacterFormula

variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

omit [IsTriangularizable K H L] in
private theorem sum_weightString_erase_eq_range' (mu beta : Dual K H) (hb : beta ≠ 0) {K₀ : ℕ}
    (hK : ∀ j : ℕ, K₀ ≤ j → genWeightSpace M ((mu + j • beta : Dual K H) : H → K) = ⊥) :
    ∑ j ∈ (weightString M hb mu).erase 0,
        (finrank K (genWeightSpace M ((mu + j • beta : Dual K H) : H → K)) : K) *
          invForm (mu + j • beta) beta =
      ∑ j ∈ (Finset.range (K₀ + 1)).erase 0,
        (finrank K (genWeightSpace M ((mu + j • beta : Dual K H) : H → K)) : K) *
          invForm (mu + j • beta) beta := by
  classical
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hjs hj ↦ ?_)
  · rw [Finset.mem_erase] at hj ⊢; refine ⟨hj.1, Finset.mem_range.mpr ?_⟩
    by_contra hle; exact (mem_weightString_iff hb mu).mp hj.2 (hK j (by omega))
  · have hbot' : genWeightSpace M ((mu + j • beta : Dual K H) : H → K) = ⊥ := by
      by_contra hne; exact hj (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hjs).1, (mem_weightString_iff hb mu).mpr hne⟩)
    rw [LieSubmodule.finrank_eq_zero_of_eq_bot hbot', Nat.cast_zero, zero_mul]

private theorem sum_weightString_neg_eq_add' (mu : Dual K H) {alpha : Weight K H L}
    (halpha : alpha.IsNonZero) :
    ∑ j ∈ (weightString M (neg_ne_zero.mpr (Weight.coe_toLinear_ne_zero_iff.mpr halpha))
        mu).erase 0,
      (finrank K (genWeightSpace M ((mu + j • (-(alpha : Dual K H)) : Dual K H) : H → K)) : K) *
        invForm (mu + j • (-(alpha : Dual K H))) (-(alpha : Dual K H)) =
    (∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr halpha) mu).erase 0,
      (finrank K (genWeightSpace M ((mu + j • (alpha : Dual K H) : Dual K H) : H → K)) : K) *
        invForm (mu + j • (alpha : Dual K H)) (alpha : Dual K H)) +
      (finrank K (genWeightSpace M (mu : H → K)) : K) * invForm mu (alpha : Dual K H) := by
  classical
  let st : ℤ → K := fun i ↦
    (finrank K (genWeightSpace M ((mu + i • (alpha : Dual K H) : Dual K H) : H → K)) : K) *
      invForm (mu + i • (alpha : Dual K H)) (alpha : Dual K H)
  have halphaD : (alpha : Dual K H) ≠ 0 := Weight.coe_toLinear_ne_zero_iff.mpr halpha
  obtain ⟨N, hN⟩ := exists_genWeightSpace_add_zsmul_eq_bot_of_le_natAbs (M := M) halphaD mu
  by_cases hint : ∃ n : ℤ, mu (IsKilling.coroot alpha) = (n : K)
  case neg =>
    have hbot : ∀ i : ℤ, genWeightSpace M ((mu + i • (alpha : Dual K H) : Dual K H) :
        H → K) = ⊥ := fun i ↦ by
      by_contra hne
      obtain ⟨m, hm⟩ := exists_int_apply_coroot
        (⟨((mu + i • (alpha : Dual K H) : Dual K H) : H → K), hne⟩ : Weight K H M) alpha
      have happ : ((mu + i • (alpha : Dual K H) : Dual K H) : H → K) (IsKilling.coroot alpha) =
          mu (IsKilling.coroot alpha) + (i : K) * 2 := by
        rw [← Int.cast_smul_eq_zsmul K i (alpha : Dual K H)]
        simp [IsKilling.root_apply_coroot halpha]
      exact hint ⟨m - 2 * i, by push_cast; linear_combination (hm : _ = (m : K)) - happ⟩
    rw [(weightString_eq_empty_iff halphaD mu).mpr fun j ↦ by
          have h := hbot (j : ℤ); rwa [natCast_zsmul] at h,
        (weightString_eq_empty_iff (neg_ne_zero.mpr halphaD) mu).mpr fun j ↦ by
          simpa only [neg_zsmul, natCast_zsmul, smul_neg] using hbot (-(j : ℤ)),
        LieSubmodule.finrank_eq_zero_of_eq_bot (by simpa using hbot 0)]
    simp
  case pos =>
    obtain ⟨n, hn⟩ := hint
    have hst_add (i : ℤ) : st i + st (-i - n) = 0 := by
      have hdim : (finrank K (genWeightSpace M ((mu + (-i - n) • (alpha : Dual K H) : Dual K H) :
            H → K)) : K) =
          (finrank K (genWeightSpace M ((mu + i • (alpha : Dual K H) : Dual K H) :
            H → K)) : K) := by
        have hkey := finrank_weightSpace_neg_sub_zsmul_add' (M := M) (α := alpha)
          (χ := (mu : H → K)) hn i
        rw [LinearMap.coe_add, LinearMap.coe_add, LinearMap.coe_smul, LinearMap.coe_smul,
          Weight.coe_coe, add_comm ⇑mu, add_comm ⇑mu, genWeightSpace_eq_weightSpace,
          genWeightSpace_eq_weightSpace]
        exact_mod_cast hkey
      have hcor := invForm_coroot_weight (H := H) mu alpha; rw [hn] at hcor
      have hid (j : ℤ) : invForm (mu + j • (alpha : Dual K H)) (alpha : Dual K H) =
          invForm mu (alpha : Dual K H) + (j : K) * invForm (alpha : Dual K H)
            (alpha : Dual K H) := by
        rw [← Int.cast_smul_eq_zsmul K j (alpha : Dual K H), map_add, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hform : invForm (mu + i • (alpha : Dual K H)) (alpha : Dual K H) +
          invForm (mu + (-i - n) • (alpha : Dual K H)) (alpha : Dual K H) = 0 := by
        rw [hid, hid]; push_cast; linear_combination -hcor
      simp only [st]; rw [hdim, ← mul_add, hform, mul_zero]
    have hsub : Finset.Icc (-(N : ℤ)) N ⊆ Finset.Icc (-n - ((N : ℤ) + |n|)) ((N : ℤ) + |n|) :=
      fun i hi ↦ Finset.mem_Icc.mpr <| by
        rw [Finset.mem_Icc] at hi; rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hIcc : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, st i = 0 := by
      rw [Finset.sum_subset hsub fun i _ hnot ↦ by
        have hfar : N ≤ i.natAbs := by by_contra hlt; exact hnot (Finset.mem_Icc.mpr (by omega))
        dsimp only [st]
        rw [LieSubmodule.finrank_eq_zero_of_eq_bot (hN i hfar), Nat.cast_zero, zero_mul]]
      exact Finset.sum_involution (fun i _ ↦ -i - n) (fun i _ ↦ hst_add i)
        (fun i _ hne heq ↦ hne <| by
          have h := hst_add i; rw [heq, ← two_mul] at h
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero)
        (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega)) (fun _ _ ↦ by ring)
    have hterm_pos (j : ℕ) : st (j : ℤ) =
        (finrank K (genWeightSpace M ((mu + j • (alpha : Dual K H) : Dual K H) : H → K)) : K) *
          invForm (mu + j • (alpha : Dual K H)) (alpha : Dual K H) := by
      dsimp only [st]; rw [natCast_zsmul]
    have hP : ∑ j ∈ Finset.range (N + 1), st (j : ℤ) =
        (∑ j ∈ (weightString M halphaD mu).erase 0,
          (finrank K (genWeightSpace M ((mu + j • (alpha : Dual K H) : Dual K H) : H → K)) : K) *
            invForm (mu + j • (alpha : Dual K H)) (alpha : Dual K H)) + st 0 := by
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_pos j,
        sum_weightString_erase_eq_range' mu (alpha : Dual K H) halphaD (K₀ := N) fun j hj ↦ by
          have h := hN (j : ℤ) (by omega); rwa [natCast_zsmul] at h,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos N)), Nat.succ_eq_add_one,
        add_comm]
      congr 1; dsimp only [st]; rw [zero_smul, zero_zsmul, add_zero]
    have hN' : ∑ j ∈ Finset.range (N + 1), st (-(j : ℤ)) =
        st 0 - ∑ j ∈ (weightString M (neg_ne_zero.mpr halphaD) mu).erase 0,
          (finrank K (genWeightSpace M ((mu + j • (-(alpha : Dual K H)) : Dual K H) :
            H → K)) : K) * invForm (mu + j • (-(alpha : Dual K H))) (-(alpha : Dual K H)) := by
      have hterm (j : ℕ) : st (-(j : ℤ)) = -((finrank K (genWeightSpace M
            ((mu + j • (-(alpha : Dual K H)) : Dual K H) : H → K)) : K) *
          invForm (mu + j • (-(alpha : Dual K H))) (-(alpha : Dual K H))) := by
        have hsmul : (-(j : ℤ)) • (alpha : Dual K H) = j • (-(alpha : Dual K H)) := by
          rw [neg_zsmul, natCast_zsmul, smul_neg]
        dsimp only [st]; rw [hsmul, map_neg, mul_neg, neg_neg]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib,
        sum_weightString_erase_eq_range' mu (-(alpha : Dual K H)) (neg_ne_zero.mpr halphaD)
          (K₀ := N) fun j hj ↦ by
            simpa only [neg_zsmul, natCast_zsmul, smul_neg] using hN (-(j : ℤ)) (by omega),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos N)), Nat.succ_eq_add_one]
      have h0 : -((finrank K (genWeightSpace M ((mu + 0 • (-(alpha : Dual K H)) : Dual K H) :
            H → K)) : K) * invForm (mu + 0 • (-(alpha : Dual K H))) (-(alpha : Dual K H))) =
          st 0 := by
        dsimp only [st]; rw [zero_smul, zero_zsmul, add_zero, map_neg, mul_neg, neg_neg]
      rw [neg_add, h0]; ring
    have hsplit := sum_Icc_eq_add_sum_range st N N
    rw [hIcc, hP, hN', zero_add] at hsplit
    rw [show st 0 = (finrank K (genWeightSpace M (mu : H → K)) : K) *
      invForm mu (alpha : Dual K H) from by dsimp only [st]; rw [zero_zsmul, add_zero]] at hsplit
    linear_combination hsplit

private theorem freudenthal_multiplicity_formula' {b : (IsKilling.rootSystem H).Base}
    {lam : Dual K H} {v : M} (hv : IsHighestWeightVector b lam v)
    (hgen : LieSubmodule.lieSpan K L {v} = ⊤) (mu : Dual K H) :
    (invForm (lam + weylVector (IsKilling.rootSystem H) b)
          (lam + weylVector (IsKilling.rootSystem H) b) -
        invForm (mu + weylVector (IsKilling.rootSystem H) b)
          (mu + weylVector (IsKilling.rootSystem H) b)) *
        (finrank K (genWeightSpace M (mu : H → K)) : K) = 2 * freudenthalRHS M b mu := by
  classical
  rw [freudenthalRHS_def]
  have hop : casimirGenWeightSpaceEnd M (mu : H → K) =
      casimirScalar b lam • (LinearMap.id : Module.End K (genWeightSpace M (mu : H → K))) := by
    ext m; rw [coe_casimirGenWeightSpaceEnd_apply,
      casimir_smul_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen]; simp
  have htrace : LinearMap.trace K _ (casimirGenWeightSpaceEnd M (mu : H → K)) =
      casimirScalar b lam * (finrank K (genWeightSpace M (mu : H → K)) : K) := by
    rw [hop, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hsum := htrace.symm.trans (trace_casimirGenWeightSpaceEnd M mu)
  simp only [nsmul_eq_mul] at hsum
  have hpair : ∀ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root i))
          mu).erase 0, (finrank K (genWeightSpace M ((mu + j • ((i : Weight K H L) : Dual K H) :
            Dual K H) : H → K)) : K) * invForm (mu + j • ((i : Weight K H L) : Dual K H))
            ((i : Weight K H L) : Dual K H)) +
      (∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root (-i)))
          mu).erase 0, (finrank K (genWeightSpace M ((mu + j • (((-i : H.root) : Weight K H L) :
            Dual K H) : Dual K H) : H → K)) : K) * invForm (mu + j • (((-i : H.root) :
            Weight K H L) : Dual K H)) (((-i : H.root) : Weight K H L) : Dual K H)) =
      2 * (∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root i))
          mu).erase 0, (finrank K (genWeightSpace M ((mu + j • ((i : Weight K H L) : Dual K H) :
            Dual K H) : H → K)) : K) * invForm (mu + j • ((i : Weight K H L) : Dual K H))
            ((i : Weight K H L) : Dual K H)) +
      (finrank K (genWeightSpace M (mu : H → K)) : K) *
        invForm mu ((i : Weight K H L) : Dual K H) := fun i _ ↦ by
    have hs := sum_weightString_neg_eq_add' (M := M) mu (H.isNonZero_coe_root i)
    have heq : (∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr
            (H.isNonZero_coe_root (-i))) mu).erase 0, (finrank K (genWeightSpace M ((mu + j •
            (((-i : H.root) : Weight K H L) : Dual K H) : Dual K H) : H → K)) : K) * invForm
            (mu + j • (((-i : H.root) : Weight K H L) : Dual K H))
            (((-i : H.root) : Weight K H L) : Dual K H)) =
        (∑ j ∈ (weightString M (neg_ne_zero.mpr (Weight.coe_toLinear_ne_zero_iff.mpr
            (H.isNonZero_coe_root i))) mu).erase 0, (finrank K (genWeightSpace M ((mu + j •
            (-((i : Weight K H L) : Dual K H)) : Dual K H) : H → K)) : K) * invForm (mu + j •
            (-((i : Weight K H L) : Dual K H))) (-((i : Weight K H L) : Dual K H))) := by congr 2
    rw [heq]; linear_combination hs
  rw [sum_root_eq_sum_posRootsFinset (H := H) b, Finset.sum_congr rfl fun i hi ↦ hpair i hi,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfoot : ∑ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (finrank K (genWeightSpace M (mu : H → K)) : K) *
        invForm mu ((i : Weight K H L) : Dual K H) =
      (finrank K (genWeightSpace M (mu : H → K)) : K) * (casimirScalar b mu - invForm mu mu) := by
    rw [casimirScalar_eq_add_sum, add_sub_cancel_left, Finset.mul_sum]
    simp only [IsKilling.rootSystem_root_apply]
  rw [hfoot] at hsum; simp only [casimirScalar_def] at hsum; linear_combination hsum

private theorem sum_powerset_neg_one_pow_mul_casimirScalar_mul_eq_zero'
    (b : (IsKilling.rootSystem H).Base) (g : Dual K H → K) :
    ∑ T ∈ (posRootsFinset (IsKilling.rootSystem H) b).powerset, (-1 : K) ^ T.card *
      (casimirScalar b (-∑ i ∈ T, ((i : Weight K H L) : Dual K H)) *
        g (∑ i ∈ T, ((i : Weight K H L) : Dual K H))) = 0 := by
  classical
  set P := posRootsFinset (IsKilling.rootSystem H) b
  let σ : Finset H.root → Dual K H := fun T ↦ ∑ i ∈ T, ((i : Weight K H L) : Dual K H)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T ↦ -σ T)
    (t := P.powerset.image fun T ↦ -σ T) fun T hT ↦ Finset.mem_image_of_mem _ hT]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hfib : ∀ T ∈ P.powerset.filter (fun T ↦ -σ T = x),
      (-1 : K) ^ T.card * (casimirScalar b (-σ T) * g (σ T)) =
        casimirScalar b x * g (-x) * (-1 : K) ^ T.card := fun T hT ↦ by
    simp only [← (Finset.mem_filter.mp hT).2, neg_neg]; ring
  have hcoeff : (((weylDenominator (IsKilling.rootSystem H) b).coeff x : ℤ) : K) =
      ∑ T ∈ P.powerset.filter (fun T ↦ -σ T = x), (-1 : K) ^ T.card := by
    rw [weylDenominator_eq_sum_powerset, AddMonoidAlgebra.coeff_sum, sum_apply,
      Finset.sum_filter]; push_cast
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      IsKilling.rootSystem_root_apply, σ]
    rw [eq_comm (a := x)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ← hcoeff]
  by_cases hx : (weylDenominator (IsKilling.rootSystem H) b).coeff x = 0
  · simp [hx]
  · simp [casimirScalar_eq_zero_of_coeff_weylDenominator_ne_zero b hx]

private theorem exists_intCast_eq_coroot'_of_sub_mem_posRootCone'
    {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
    (hv : IsHighestWeightVector b lam v) {chi : Dual K H}
    (hchi : lam - chi ∈ posRootCone (IsKilling.rootSystem H) b)
    {i : H.root} (hi : i ∈ b.support) :
    ∃ z : ℤ, (IsKilling.rootSystem H).coroot' i chi = (z : K) := by
  obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hv.isDominantIntegral i hi
  obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone (IsKilling.rootSystem H) b hchi i
  rw [map_sub, rootSystem_coroot'_apply, rootSystem_coroot'_apply, hn] at hm
  refine ⟨(n : ℤ) - m, ?_⟩; rw [rootSystem_coroot'_apply]; push_cast; linear_combination -hm

/-- **The Weyl character formula over a splitting Cartan subalgebra**: for a finite-dimensional
module `M` generated by a highest weight vector of weight `lam`,
`ch(M) * Δ = N(lam)`, without requiring `K` to be algebraically closed. -/
theorem formalCharacter_mul_weylDenominator_eq_weylNumerator_of_isTriangularizable
    {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
    (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)
    [Fintype (IsKilling.rootSystem H).weylGroup] :
    formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b =
      weylNumerator (IsKilling.rootSystem H) b lam := by
  classical
  have hsub : ∀ {chi : Dual K H}, (formalCharacter K H M).coeff chi ≠ 0 →
      lam - chi ∈ posRootCone (IsKilling.rootSystem H) b := fun hchi ↦
    sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hgen ((not_congr formalCharacter_coeff_eq_zero_iff).mp hchi)
  have hchar_lam : (formalCharacter K H M).coeff lam = 1 := by
    rw [formalCharacter_coeff, ← LieSubmodule.finrank_toSubmodule,
      genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen,
      finrank_span_singleton hv.ne_zero, Nat.cast_one]
  have hcone_prod : ∀ {chi : Dual K H},
      (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff chi ≠ 0 →
      lam - chi ∈ posRootCone (IsKilling.rootSystem H) b := fun {chi} hchi ↦ by
    by_contra hcone; refine hchi ?_; rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun chi1 h1 ↦ Finset.sum_eq_zero fun chi2 h2 ↦
      ite_eq_right fun hsum ↦ hcone ?_
    rw [show lam - chi = (lam - chi1) + -chi2 by rw [← hsum]; abel]
    exact add_mem (hsub (Finsupp.mem_support_iff.mp h1))
      (neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero _ b (Finsupp.mem_support_iff.mp h2))
  have hlam_prod :
      (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff lam = 1 := by
    have houter : ∀ chi1 : Dual K H, (formalCharacter K H M).coeff chi1 ≠ 0 → chi1 ≠ lam →
        ((weylDenominator (IsKilling.rootSystem H) b).coeff.sum fun chi2 r2 ↦
          if chi1 + chi2 = lam then (formalCharacter K H M).coeff chi1 * r2 else 0) = 0 :=
      fun chi1 h1 hne ↦ Finset.sum_eq_zero fun chi2 h2 ↦ ite_eq_right fun hsum ↦ hne <|
        (sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone (IsKilling.rootSystem H) b
          (hsub h1) (neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero _ b
            (Finsupp.mem_support_iff.mp h2)) (by rw [← hsum]; abel))).symm
    have hinner : ∀ chi2 : Dual K H, (weylDenominator (IsKilling.rootSystem H) b).coeff chi2 ≠ 0 →
        chi2 ≠ 0 → (if lam + chi2 = lam then (formalCharacter K H M).coeff lam *
          (weylDenominator (IsKilling.rootSystem H) b).coeff chi2 else 0) = 0 :=
      fun chi2 _ hne ↦ ite_eq_right fun hsum ↦ hne (by rwa [add_eq_left] at hsum)
    rw [AddMonoidAlgebra.coeff_mul,
      Finsupp.sum_eq_single lam houter (fun h ↦ by simp [hchar_lam] at h),
      Finsupp.sum_eq_single 0 hinner (fun _ ↦ by rw [mul_zero, ite_self]),
      add_zero, ite_eq_left rfl, hchar_lam, coeff_weylDenominator_zero, one_mul]
  have hcasimir : ∀ {chi : Dual K H},
      (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff chi ≠ 0 →
      casimirScalar b chi = casimirScalar b lam := by
    intro chi hchi; set P := posRootsFinset (IsKilling.rootSystem H) b
    let m : Dual K H → K := fun nu ↦ (finrank K (genWeightSpace M (nu : H → K)) : K)
    let σ : Finset H.root → Dual K H := fun T ↦ ∑ i ∈ T, ((i : Weight K H L) : Dual K H)
    let str : H.root → Dual K H → K := fun i mu ↦
      ∑ j ∈ (weightString M (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root i))
          mu).erase 0, m (mu + j • ((i : Weight K H L) : Dual K H)) *
          invForm (mu + j • ((i : Weight K H L) : Dual K H)) ((i : Weight K H L) : Dual K H)
    let F : H.root → Finset H.root → K := fun i T ↦
      invForm (chi + σ T) ((i : Weight K H L) : Dual K H) * m (chi + σ T)
    have hA : ∀ T : Finset H.root, (casimirScalar b lam - casimirScalar b chi) * m (chi + σ T) =
          2 * (∑ i ∈ P, str i (chi + σ T) + ∑ i ∈ T, F i T) -
            casimirScalar b (-σ T) * m (chi + σ T) := fun T ↦ by
      have hfreud := freudenthal_multiplicity_formula' hv hgen (chi + σ T)
      rw [freudenthalRHS_def] at hfreud
      have htrans := casimirScalar_add_sub_casimirScalar (base := b) chi (σ T)
      have hsum : invForm (chi + σ T) (σ T) =
          ∑ i ∈ T, invForm (chi + σ T) ((i : Weight K H L) : Dual K H) := map_sum _ _ _
      rw [← Finset.sum_mul, ← hsum]; simp only [casimirScalar_def] at htrans ⊢
      linear_combination hfreud + m (chi + σ T) * htrans
    have hB : ∑ T ∈ P.powerset, (-1 : K) ^ T.card *
        (∑ i ∈ P, str i (chi + σ T) + ∑ i ∈ T, F i T) = 0 :=
      Finset.sum_powerset_neg_one_pow_mul_eq_zero P (fun i T ↦ str i (chi + σ T)) F
        fun i _ t ht ↦ by
          have hit : i ∉ t := fun h ↦ Finset.notMem_erase i P (Finset.mem_powerset.mp ht h)
          have hσ : chi + σ (insert i t) = chi + σ t + ((i : Weight K H L) : Dual K H) := by
            simp only [σ, Finset.sum_insert hit]; abel
          simp only [F, str, m]; rw [hσ, sum_weightString_erase_zero_eq_add_sum_erase_zero]; ring
    have hint_cast : (((formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff
        chi : ℤ) : K) = ∑ T ∈ P.powerset, (-1 : K) ^ T.card * m (chi + σ T) := by
      rw [weylDenominator_eq_sum_powerset, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
        sum_apply]; simp only [IsKilling.rootSystem_root_apply]; push_cast
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_mul_single_apply, formalCharacter_coeff, neg_neg]; push_cast; ring
    have hkey : (casimirScalar b lam - casimirScalar b chi) *
        (((formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff chi : ℤ) :
          K) = 0 := by
      rw [hint_cast, Finset.mul_sum]
      have h2 : ∀ T ∈ P.powerset, (casimirScalar b lam - casimirScalar b chi) *
          ((-1 : K) ^ T.card * m (chi + σ T)) =
          2 * ((-1 : K) ^ T.card * (∑ i ∈ P, str i (chi + σ T) + ∑ i ∈ T, F i T)) -
            (-1 : K) ^ T.card * (casimirScalar b (-σ T) * m (chi + σ T)) := fun T _ ↦ by
        rw [mul_left_comm, hA T]; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hB, mul_zero,
        zero_sub, neg_eq_zero]
      exact sum_powerset_neg_one_pow_mul_casimirScalar_mul_eq_zero' b fun nu ↦ m (chi + nu)
    rcases mul_eq_zero.mp hkey with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (Int.cast_eq_zero.mp h) hchi
  have hlam' := isDominantIntegral_iff_forall_coroot'.mp hv.isDominantIntegral
  refine IsDotAlternating.eq_of_forall_coeff_dominantIntegral_eq
    (isDotAlternating_formalCharacter_mul_weylDenominator_of_isTriangularizable b)
    (isDotAlternating_weylNumerator (IsKilling.rootSystem H) b lam)
    (fun _ h ↦ hcone_prod h) (fun _ h ↦ sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero hlam' h)
    (fun _ hchi _ hi ↦ exists_intCast_eq_coroot'_of_sub_mem_posRootCone' hv (hcone_prod hchi) hi)
    (fun _ hchi _ hi ↦ exists_intCast_eq_coroot'_of_sub_mem_posRootCone' hv
      (sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero hlam' hchi) hi) fun nu hnu ↦ ?_
  have hnu' := isDominantIntegral_iff_forall_coroot'.mpr hnu
  rcases eq_or_ne nu lam with rfl | hne
  · rw [hlam_prod, coeff_weylNumerator_self_of_dominantIntegral hlam']
  · have hzero : (formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b).coeff nu =
        0 := by
      by_contra h
      exact hnu'.casimirScalar_ne_casimirScalar_of_isDominantIntegral_of_sub_mem_posRootCone_of_ne
        (hcone_prod h) hne (hcasimir h).symm
    rw [hzero, coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne hlam' hnu hne]

/-- **The Weyl denominator identity over a splitting Cartan subalgebra**, without assuming `K` to
be algebraically closed: `Δ = N(0)`. -/
theorem weylDenominator_eq_weylNumerator_zero_of_isTriangularizable
    (b : (IsKilling.rootSystem H).Base) [Fintype (IsKilling.rootSystem H).weylGroup] :
    weylDenominator (IsKilling.rootSystem H) b =
      weylNumerator (IsKilling.rootSystem H) b (0 : Dual K H) := by
  classical
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    (isDominantIntegral_zero (b := b))
  have hw := isHighestWeightVector_irreducibleQuotientGenerator b (0 : Dual K H)
  have hgen := lieSpan_irreducibleQuotientGenerator_eq_top b (0 : Dual K H)
  have h0 := formalCharacter_mul_weylDenominator_eq_weylNumerator_of_isTriangularizable hw hgen
  have htriv := isTrivial_of_isHighestWeightVector_weight_zero_of_lieSpan_eq_top hw hgen
  have hch : formalCharacter K H (irreducibleQuotient b (0 : Dual K H)) = 1 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun χ ↦ ?_)
    rw [formalCharacter_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have htrivH : LieModule.IsTrivial H (irreducibleQuotient b (0 : Dual K H)) :=
      ⟨fun x m ↦ by simpa using htriv.trivial (x : L) m⟩
    by_cases hχ : χ = 0
    · subst hχ
      have hws : genWeightSpace (irreducibleQuotient b (0 : Dual K H)) (0 : H → K) = ⊤ := by
        rw [genWeightSpace_eq_weightSpace, eq_top_iff]; intro m _; rw [mem_weightSpace]
        intro x; simp [htrivH.trivial]
      rw [show (⇑(0 : Dual K H) : H → K) = 0 from rfl, hws, ← LieSubmodule.finrank_toSubmodule,
        LieSubmodule.top_toSubmodule, finrank_top, finrank_irreducibleQuotient_zero,
        Nat.cast_one]; simp
    · have hws : genWeightSpace (irreducibleQuotient b (0 : Dual K H)) (χ : H → K) = ⊥ := by
        rw [genWeightSpace_eq_weightSpace, eq_bot_iff]; intro m hm; rw [mem_weightSpace] at hm
        obtain ⟨x, hx⟩ : ∃ x : H, χ x ≠ 0 := by by_contra! hall; exact hχ (LinearMap.ext hall)
        have h0' := hm x; rw [htrivH.trivial] at h0'
        exact (LieSubmodule.mem_bot m).mpr ((smul_eq_zero.mp h0'.symm).resolve_left hx)
      rw [hws, LieSubmodule.finrank_bot, Nat.cast_zero, ite_eq_right]
      intro h; exact absurd h hχ
  simpa [hch] using h0

end SplitWeylCharacterFormula

end SplitHighestWeight

end LieModule
