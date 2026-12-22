module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.SpecialLinear.Character
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Algebra.Lie.Basis.Root
import TauCeti.Algebra.Lie.SpecialLinear.Root.Brackets
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

/-!
# The Killing Root System of `sl (Fin (r + 1)) K`

Identifies the Killing root system
`LieAlgebra.IsKilling.rootSystem (specialLinearDiagonalCartan r K)`
of the native special linear Lie algebra `sl (Fin (r + 1)) K` over any field `K` of characteristic
zero with the Bourbaki-numbered root system of type $A_r$.

Specifically:
* The off-diagonal index pairs `TypeAIndex r = {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}`
  biject onto the Killing roots `(specialLinearDiagonalCartan r K).root` via
  `p = (i, j) ↦ ε_i - ε_j` (`specialLinearRootEquivPairs`), with coroot `E_{i,i} - E_{j,j}`
  (`coroot_specialLinearRootEquivPairs`).
* The adjacent pairs `(k.castSucc, k.succ)` (`k : Fin r`) form a base
  `specialLinearKillingBase r K` whose Cartan matrix is `CartanMatrix.A r`, whose
  positive roots are `{p | p.1.1 < p.1.2}` (`isPos_specialLinearRootEquivPairs_iff`), and
  whose highest root for `1 ≤ r` is `(0, Fin.last r)`, corresponding to `ε_0 - ε_r`
  (`root_highestRoot_specialLinearKillingBase`).
* `specialLinearKillingRootEquiv` exhibits an explicit base-preserving isomorphism of root
  pairings between `(DynkinType.A r).rootSystemBaseChange (DynkinType.valid_A.mpr hr) K` and
  `LieAlgebra.IsKilling.rootSystem (specialLinearDiagonalCartan r K)` for any rational field `K`
  (including `ℚ` and `ℂ`), transporting `Fintype` on the Weyl group, the Weyl alternation set,
  and Kostant's $q$-partition and $q$-weight multiplicity functions to `sl (Fin (r + 1)) K`.

## Main definitions

* `LieAlgebra.SpecialLinear.instIsTriangularizableSpecialLinearDiagonalCartan`: triangularizability
  of `specialLinearDiagonalCartan r K` acting on `sl (Fin (r + 1)) K`.
* `LieAlgebra.SpecialLinear.specialLinearRootEquivPairs`: explicit equivalence between off-diagonal
  index pairs and Killing roots of `specialLinearDiagonalCartan r K`.
* `LieAlgebra.SpecialLinear.specialLinearKillingBase`: the Bourbaki simple-root base of
  `sl (Fin (r + 1)) K`.
* `LieAlgebra.SpecialLinear.specialLinearSimpleRoot`: the `k`-th simple root
  `α_k = ε_k - ε_{k+1}`.
* `LieAlgebra.SpecialLinear.specialLinearSimpleRootNat` and
  `LieAlgebra.SpecialLinear.specialLinearRootSubset`: `1`-based simple roots
  and subset sums `α_I = ∑_{k ∈ I} α_k` in `Dual K (specialLinearDiagonalCartan r K)`.
* `LieAlgebra.SpecialLinear.specialLinearKillingRootEquiv`: base-preserving `RootPairing.Equiv` from
  `(DynkinType.A r).rootSystemBaseChange (DynkinType.valid_A.mpr hr) K` to
  `LieAlgebra.IsKilling.rootSystem (specialLinearDiagonalCartan r K)`.

## Main results

* `LieAlgebra.SpecialLinear.coroot_specialLinearRootEquivPairs`: the coroot of `ε_i - ε_j` is
  `E_{i,i} - E_{j,j}`.
* `LieAlgebra.SpecialLinear.isPos_specialLinearRootEquivPairs_iff`: positive roots are `ε_i - ε_j`
  with `i < j`.
* `LieAlgebra.SpecialLinear.instNonemptyRootSpecialLinearDiagonalCartan`,
  `LieAlgebra.SpecialLinear.root_highestRoot_specialLinearKillingBase`: for positive rank `r`, the
  Killing root set is nonempty and the highest root is `ε_0 - ε_r`.
* `LieAlgebra.SpecialLinear.specialLinearKillingRootEquiv_simpleIndex`:
  `specialLinearKillingRootEquiv` sends the `k`-th Bourbaki simple root of `A_r` to
  `ε_k - ε_{k+1}`.

## References

* Matt McClinton, *On the $q$-multiplicity of sums of distinct simple roots of
  $\mathfrak{sl}_{r+1}(\mathbb{C})$*, arXiv:2603.20053 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra.SpecialLinear

open TauCeti LieAlgebra LieModule Module RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

section KillingSetup

variable (r : ℕ) (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
/-- Every difference of two diagonal matrix units belongs to `specialLinearDiagonalCartan r K`. -/
theorem singleSubSingle_mem_specialLinearDiagonalCartan
    (i j : Fin (r + 1)) (a : K) :
    singleSubSingle i j a ∈ specialLinearDiagonalCartan r K :=
  (mem_specialLinearDiagonalCartan_iff r K _).mpr
    ((mem_specialLinearDiagonal_iff r K _).mp
      (singleSubSingle_mem_specialLinearDiagonal r K i j a))

/-- Over any field of characteristic zero, `specialLinearDiagonalCartan r K` is triangularizable on
`sl (Fin (r + 1)) K`, witnessed by the root basis `specialLinearRootBasis r K`. -/
scoped instance instIsTriangularizableSpecialLinearDiagonalCartan :
    IsTriangularizable K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K) := by
  refine ⟨fun x ↦ top_unique ?_⟩
  rw [← (specialLinearRootBasis r K).span_eq, Submodule.span_le]
  rintro v ⟨p, rfl⟩
  refine Submodule.mem_iSup_of_mem (specialLinearRootBasisWeight p x) ?_
  exact genWeightSpace_le_genWeightSpaceOf (sl (Fin (r + 1)) K) x
    ⇑(specialLinearRootBasisWeight p) ((mem_genWeightSpace _ _ _).mpr fun y ↦ ⟨1, by
      rw [pow_one]
      change ((toEnd K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K)) y -
        (specialLinearRootBasisWeight p y) • (1 : Module.End K (sl (Fin (r + 1)) K)))
        (specialLinearRootBasis r K p) = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply]
      exact sub_eq_zero.mpr (lie_specialLinearDiagonalCartan_specialLinearRootBasis y p)⟩)

/-- The difference `ε_i - ε_j` (`i ≠ j`) is nonzero on `specialLinearDiagonalCartan r K` in
characteristic zero. -/
private lemma epsilon_sub_epsilon_ne_zero (i j : Fin (r + 1)) (hij : i ≠ j) :
    specialLinearEpsilon r K i - specialLinearEpsilon r K j ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0
    ⟨singleSubSingle i j 1, singleSubSingle_mem_specialLinearDiagonalCartan r K i j 1⟩
  simp only [LinearMap.sub_apply, specialLinearEpsilon_apply, val_singleSubSingle,
    Matrix.sub_apply, Matrix.single_apply, LinearMap.zero_apply] at heval
  simp [hij, Ne.symm hij] at heval

/-- The off-diagonal signed matrix unit `E_{i,j}` is a root vector of weight `ε_i - ε_j`. -/
private lemma specialLinearSignedRoot_mem_rootSpace (i j : Fin (r + 1)) (hij : i ≠ j) :
    specialLinearSignedRoot r K i j hij ∈
      rootSpace (specialLinearDiagonalCartan r K)
        ⇑(specialLinearEpsilon r K i - specialLinearEpsilon r K j) := by
  rw [rootSpace, mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  simpa [one_smul] using sub_eq_zero.mpr
    (lie_specialLinearDiagonalCartan_specialLinearRootBasis x (.inr ⟨(i, j), hij⟩))

private lemma specialLinearSignedRoot_ne_zero (i j : Fin (r + 1)) (hij : i ≠ j) :
    specialLinearSignedRoot r K i j hij ≠ 0 := by
  intro h0
  have hentry := congrArg (fun X : sl (Fin (r + 1)) K ↦ X.val i j) h0
  simp only [specialLinearSignedRoot_val, Matrix.single_apply, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at hentry
  have hentry' : specialLinearRootSign r K i j = 0 := by simpa using hentry
  have h1 := specialLinearRootSign_mul_self r K i j
  rw [hentry', zero_mul] at h1
  exact zero_ne_one h1

private noncomputable def pairWeight
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    Weight K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K) :=
  ⟨⇑(specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2), fun hbot ↦ by
    have hmem := specialLinearSignedRoot_mem_rootSpace r K p.val.1 p.val.2 p.property
    rw [rootSpace] at hmem
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact specialLinearSignedRoot_ne_zero r K p.val.1 p.val.2 p.property hmem⟩

private lemma pairWeight_isNonZero
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (pairWeight r K p).IsNonZero := by
  intro h0
  apply epsilon_sub_epsilon_ne_zero r K p.val.1 p.val.2 p.property
  ext x
  exact congrFun h0 x

/-- Every Killing root of `specialLinearDiagonalCartan r K` has the form `ε_i - ε_j` for a unique
pair `i ≠ j`. -/
private lemma existsUnique_pair_of_root (α : (specialLinearDiagonalCartan r K).root) :
    ∃! p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2},
      ((α : Weight K (specialLinearDiagonalCartan r K) (sl (Fin (r + 1)) K)) :
          specialLinearDiagonalCartan r K → K) =
        ⇑(specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2) := by
  let H := specialLinearDiagonalCartan r K
  let L := sl (Fin (r + 1)) K
  obtain ⟨v, hv_mem, hv_ne⟩ := (α : Weight K H L).exists_ne_zero
  have hne0 : (α : Weight K H L).IsNonZero := LieSubalgebra.isNonZero_coe_root α
  have hnot_all : ¬ ∀ p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2},
      ((α : Weight K H L) : H → K) ≠
        ⇑(specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2) := by
    intro hne
    let S : Set (H → K) := Set.range (fun p ↦ ⇑(specialLinearRootBasisWeight (A := K) p))
    have hnot_mem : ((α : Weight K H L) : H → K) ∉ S := by
      rintro ⟨p, hp⟩
      rcases p with k | p
      · apply hne0
        funext x
        simpa [specialLinearRootBasisWeight_inl] using congrFun hp.symm x
      · exact hne p (by simpa [specialLinearRootBasisWeight_inr] using hp.symm)
    have hdisj : Disjoint (genWeightSpace L ((α : Weight K H L) : H → K))
        (⨆ χ ∈ S, genWeightSpace L χ) :=
      (iSupIndep_genWeightSpace K H L).disjoint_biSup hnot_mem
    have htop : (⨆ χ ∈ S, genWeightSpace L χ) = ⊤ := by
      rw [eq_top_iff]
      have hspan : ((⊤ : LieSubmodule K H L) : Submodule K L) = ⊤ := rfl
      change (⊤ : Submodule K L) ≤
        ((⨆ χ ∈ S, genWeightSpace L χ : LieSubmodule K H L) : Submodule K L)
      rw [← (specialLinearRootBasis r K).span_eq, Submodule.span_le]
      rintro x ⟨p, rfl⟩
      refine LieSubmodule.mem_iSup_of_mem (specialLinearRootBasisWeight p) ?_
      refine LieSubmodule.mem_iSup_of_mem ⟨p, rfl⟩ ?_
      exact (mem_genWeightSpace _ _ _).mpr fun h ↦ ⟨1, by
        rw [pow_one]
        change ((toEnd K H L) h - (specialLinearRootBasisWeight p h) • (1 : Module.End K L))
          (specialLinearRootBasis r K p) = 0
        rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply]
        exact sub_eq_zero.mpr (lie_specialLinearDiagonalCartan_specialLinearRootBasis h p)⟩
    rw [htop, disjoint_top] at hdisj
    have hv_bot : v ∈ (⊥ : LieSubmodule K H L) := hdisj ▸ hv_mem
    exact hv_ne ((LieSubmodule.mem_bot (R := K) (L := H) (M := L) v).mp hv_bot)
  push Not at hnot_all
  obtain ⟨p, hp⟩ := hnot_all
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have heq : specialLinearEpsilon r K q.val.1 - specialLinearEpsilon r K q.val.2 =
      specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2 :=
    DFunLike.coe_injective (hq.symm.trans hp)
  have hval (a b : Fin (r + 1)) :
      (specialLinearEpsilon r K a - specialLinearEpsilon r K b)
        ⟨singleSubSingle p.val.1 p.val.2 1,
          singleSubSingle_mem_specialLinearDiagonalCartan r K p.val.1 p.val.2 1⟩ =
      ((if a = p.val.1 then (1 : K) else 0) - (if a = p.val.2 then 1 else 0)) -
        ((if b = p.val.1 then 1 else 0) - (if b = p.val.2 then 1 else 0)) := by
    simp only [LinearMap.sub_apply, specialLinearEpsilon_apply, val_singleSubSingle,
      Matrix.sub_apply, Matrix.single_apply, and_self]
    simp only [eq_comm (a := p.val.1), eq_comm (a := p.val.2)]
  have h1 := (hval q.val.1 q.val.2).symm.trans
    ((DFunLike.congr_fun heq
      ⟨singleSubSingle p.val.1 p.val.2 1,
        singleSubSingle_mem_specialLinearDiagonalCartan r K p.val.1 p.val.2 1⟩).trans
      (hval p.val.1 p.val.2))
  simp only [↓reduceIte, p.property, Ne.symm p.property, sub_zero, zero_sub, sub_neg_eq_add] at h1
  have h11 : q.val.1 = p.val.1 := by
    by_contra hq1
    by_cases h12 : q.val.1 = p.val.2 <;> by_cases h21 : q.val.2 = p.val.1 <;>
      by_cases h22 : q.val.2 = p.val.2 <;>
      simp [hq1, h12, h21, h22, p.property, Ne.symm p.property] at h1 <;> norm_num at h1
  have h12 : q.val.2 = p.val.2 := by
    by_contra hq2
    have h21 : q.val.2 ≠ p.val.1 := fun h ↦ q.property (h11.trans h.symm)
    simp [h11, hq2, h21, p.property] at h1
  exact Subtype.ext (Prod.ext h11 h12)

/-- **Explicit bijection from off-diagonal matrix index pairs to Killing roots of
`specialLinearDiagonalCartan r K`**, sending `p = (i, j)` to `ε_i - ε_j`. -/
noncomputable def specialLinearRootEquivPairs :
    {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2} ≃
      (specialLinearDiagonalCartan r K).root where
  toFun p := ⟨pairWeight r K p, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, pairWeight_isNonZero r K p⟩⟩
  invFun α := (existsUnique_pair_of_root r K α).choose
  left_inv p := ((existsUnique_pair_of_root r K _).choose_spec.2 p rfl).symm
  right_inv α := Subtype.ext (Weight.ext (fun x ↦
    congrFun (existsUnique_pair_of_root r K α).choose_spec.1.symm x))

@[simp]
theorem coe_specialLinearRootEquivPairs_apply
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    ((specialLinearRootEquivPairs r K p : (specialLinearDiagonalCartan r K).root) :
        Dual K (specialLinearDiagonalCartan r K)) =
      specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2 := by
  rw [specialLinearRootEquivPairs]
  ext x
  rfl

/-- **The coroot of `ε_i - ε_j` in `sl (Fin (r + 1)) K` is `E_{i,i} - E_{j,j}`.** -/
theorem coroot_specialLinearRootEquivPairs
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot
        (specialLinearRootEquivPairs r K p) =
      ⟨singleSubSingle p.val.1 p.val.2 1,
        singleSubSingle_mem_specialLinearDiagonalCartan r K p.val.1 p.val.2 1⟩ := by
  let H := specialLinearDiagonalCartan r K
  let α : H.root := specialLinearRootEquivPairs r K p
  let wα : Weight K H (sl (Fin (r + 1)) K) := α.val
  let h : H := ⟨singleSubSingle p.val.1 p.val.2 1,
    singleSubSingle_mem_specialLinearDiagonalCartan r K p.val.1 p.val.2 1⟩
  have hmem : h ∈ LieAlgebra.corootSpace wα := by
    have hx := specialLinearSignedRoot_mem_rootSpace r K p.val.1 p.val.2 p.property
    have hy : specialLinearSignedRoot r K p.val.2 p.val.1 p.property.symm ∈
        LieAlgebra.rootSpace H (-⇑wα) := by
      have hneg : (-⇑wα : H → K) =
          ⇑(specialLinearEpsilon r K p.val.2 - specialLinearEpsilon r K p.val.1) := by
        ext z
        simp [wα, α, specialLinearRootEquivPairs, pairWeight, sub_eq_add_neg, add_comm]
      rw [hneg]
      exact specialLinearSignedRoot_mem_rootSpace r K p.val.2 p.val.1 p.property.symm
    let s : K :=
      specialLinearRootSign r K p.val.1 p.val.2 * specialLinearRootSign r K p.val.2 p.val.1
    have hs : s * s = 1 := by
      simp only [s]
      rw [mul_mul_mul_comm, specialLinearRootSign_mul_self, specialLinearRootSign_mul_self,
        one_mul]
    have hbr : ⁅s • specialLinearSignedRoot r K p.val.1 p.val.2 p.property,
        specialLinearSignedRoot r K p.val.2 p.val.1 p.property.symm⁆ =
          (h : sl (Fin (r + 1)) K) := by
      rw [smul_lie, lie_specialLinearSignedRoot_reverse]
      change s • (s • singleSubSingle p.val.1 p.val.2 (1 : K)) =
        singleSubSingle p.val.1 p.val.2 (1 : K)
      rw [← mul_smul, hs, one_smul]
    rw [LieAlgebra.mem_corootSpace]
    exact Submodule.subset_span
      ⟨_, (LieAlgebra.rootSpace H ⇑wα).smul_mem s hx, _, hy, hbr⟩
  have hh2 : wα h = 2 := by
    change ((α : H.root) : Dual K H) h = 2
    rw [coe_specialLinearRootEquivPairs_apply]
    change (specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2) h = 2
    rw [LinearMap.sub_apply, specialLinearEpsilon_apply, specialLinearEpsilon_apply]
    change (singleSubSingle p.val.1 p.val.2 (1 : K)).val p.val.1 p.val.1 -
      (singleSubSingle p.val.1 p.val.2 (1 : K)).val p.val.2 p.val.2 = 2
    rw [val_singleSubSingle]
    simp [p.property, Ne.symm p.property]
    norm_num
  exact (IsKilling.eq_coroot_of_mem_corootSpace_of_two wα hmem hh2).symm

/-- Root--coroot pairing on `specialLinearRootEquivPairs` in `sl (Fin (r + 1)) K`. -/
theorem pairing_specialLinearRootEquivPairs
    (p q : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairing
        (specialLinearRootEquivPairs r K p) (specialLinearRootEquivPairs r K q) =
      ((if p.val.1 = q.val.1 then (1 : K) else 0) - (if p.val.1 = q.val.2 then 1 else 0)) -
        ((if p.val.2 = q.val.1 then 1 else 0) - (if p.val.2 = q.val.2 then 1 else 0)) := by
  rw [IsKilling.rootSystem_pairing_apply,
    ← IsKilling.rootSystem_coroot_apply (H := specialLinearDiagonalCartan r K),
    coroot_specialLinearRootEquivPairs]
  have h1 := DFunLike.congr_fun (coe_specialLinearRootEquivPairs_apply r K p)
    ⟨singleSubSingle q.val.1 q.val.2 1,
      singleSubSingle_mem_specialLinearDiagonalCartan r K q.val.1 q.val.2 1⟩
  change ((specialLinearRootEquivPairs r K p : (specialLinearDiagonalCartan r K).root) :
      Dual K (specialLinearDiagonalCartan r K))
    ⟨singleSubSingle q.val.1 q.val.2 1,
      singleSubSingle_mem_specialLinearDiagonalCartan r K q.val.1 q.val.2 1⟩ = _
  rw [h1, LinearMap.sub_apply, specialLinearEpsilon_apply, specialLinearEpsilon_apply]
  change ((singleSubSingle q.val.1 q.val.2 (1 : K)).val p.val.1 p.val.1 -
      (singleSubSingle q.val.1 q.val.2 (1 : K)).val p.val.2 p.val.2) = _
  rw [val_singleSubSingle]
  simp only [Matrix.sub_apply, Matrix.single_apply, and_self]
  simp only [eq_comm (a := q.val.1), eq_comm (a := q.val.2)]

/-- Simple root pair `(k, k + 1)` in `Fin (r + 1)`. -/
def specialLinearSimplePair (k : Fin r) : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2} :=
  ⟨(k.castSucc, k.succ), (Fin.castSucc_lt_succ (i := k)).ne⟩

/-- The `k`-th simple root index in `IsKilling.rootSystem (specialLinearDiagonalCartan r K)`. -/
noncomputable def specialLinearSimpleIndex (k : Fin r) :
    (specialLinearDiagonalCartan r K).root :=
  specialLinearRootEquivPairs r K (specialLinearSimplePair r k)

theorem specialLinearSimpleIndex_injective :
    Function.Injective (specialLinearSimpleIndex r K) := by
  intro k m hkm
  have h := (specialLinearRootEquivPairs r K).injective hkm
  exact Fin.castSucc_injective r (congrArg (fun x ↦ x.val.1) h)

private lemma sum_Ico_sub {M : Type*} [AddCommGroup M]
    (f : Fin (r + 1) → M) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) :
    (∑ k ∈ Finset.Ico a b, if hk : k < r then
      f ⟨k, Nat.lt_succ_of_lt hk⟩ - f ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0) =
    f ⟨a, by omega⟩ - f ⟨b, Nat.lt_succ_of_le hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih (Nat.le_of_succ_le hb),
      dite_eq_left (Nat.lt_of_succ_le hb)]
    abel

private lemma specialLinearSimpleRoot_linearIndependent :
    LinearIndependent K (fun k : Fin r ↦
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearSimpleIndex r K k)) := by
  let d : Fin r → Fin (r + 1) → K := fun m i ↦
    ((r : K) - (m : ℕ)) - (if (m : ℕ) < (i : ℕ) then (r : K) + 1 else 0)
  have hd_trace : ∀ m : Fin r, ∑ i : Fin (r + 1), d m i = 0 := by
    intro m
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun i : Fin (r + 1) ↦ (m : ℕ) < (i : ℕ)).card =
        r - (m : ℕ) := by
      rw [← Nat.card_Ioc (m : ℕ) r]
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.lt_succ_iff.mp i.isLt⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, Nat.lt_succ_of_le (Finset.mem_Ioc.mp ha).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioc.mp ha).1⟩, rfl⟩)
    change ((r + 1 : ℕ) : K) * (r : K) - ((r + 1 : ℕ) : K) * ((m : ℕ) : K) -
        (((Finset.univ.filter fun i : Fin (r + 1) ↦ (m : ℕ) < (i : ℕ)).card : ℕ) : K) *
          ((r : K) + 1) = 0
    rw [hcard, Nat.cast_sub m.isLt.le]
    push_cast
    ring
  let H : Fin r → specialLinearDiagonalCartan r K := fun m ↦
    ∑ i : Fin (r + 1), d m i • ⟨singleSubSingle i ⟨r, Nat.lt_succ_self r⟩ 1,
      singleSubSingle_mem_specialLinearDiagonalCartan r K i ⟨r, Nat.lt_succ_self r⟩ 1⟩
  have heps : ∀ m : Fin r, ∀ j : Fin (r + 1),
      specialLinearEpsilon r K j (H m) = d m j := by
    intro m j
    simp only [H, map_sum, map_smul, smul_eq_mul, specialLinearEpsilon_apply,
      val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, and_self, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have h2 : (∑ x : Fin (r + 1), if ⟨r, Nat.lt_succ_self r⟩ = j then d m x else 0) = 0 := by
      by_cases hrj : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = j <;> simp [hrj, hd_trace m]
    rw [h2, sub_zero]
  have hpair : ∀ k m : Fin r,
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearSimpleIndex r K k) (H m) =
        if k = m then (r : K) + 1 else 0 := by
    intro k m
    rw [IsKilling.rootSystem_root_apply, specialLinearSimpleIndex,
      coe_specialLinearRootEquivPairs_apply, specialLinearSimplePair,
      LinearMap.sub_apply, heps m k.castSucc, heps m k.succ]
    simp only [d, Fin.val_castSucc, Fin.val_succ]
    by_cases hkm : k = m
    · subst hkm
      have h1 : ¬ ((k : ℕ) < (k : ℕ)) := lt_irrefl _
      have h2 : (k : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_self _
      simp [h2]
    · by_cases hlt : (m : ℕ) < (k : ℕ)
      · have hlt' : (m : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt hlt
        simp [hkm, hlt, hlt']
      · have hle1 : ¬ ((m : ℕ) < (k : ℕ)) := hlt
        have hle2 : ¬ ((m : ℕ) < (k : ℕ) + 1) := fun h ↦ by omega
        simp [hkm, hle1, hle2]
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have heval := DFunLike.congr_fun hc (H m)
  simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.zero_apply, hpair, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at heval
  exact (mul_eq_zero.mp heval).resolve_right (Nat.cast_add_one_ne_zero r)

private lemma linearIndepOn_specialLinearSimpleIndex :
    LinearIndepOn K
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
      (Finset.univ.map ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩ :
        Set (specialLinearDiagonalCartan r K).root) := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hsum
  have hl' : ∀ x : (specialLinearDiagonalCartan r K).root,
      x ∉ Finset.univ.map
        ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩ →
      l x = 0 := fun x hx ↦
    Finsupp.notMem_support_iff.mp (fun hx' ↦ hx (hl hx'))
  have hsum' :
      (∑ k : Fin r, l (specialLinearSimpleIndex r K k) •
        (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
          (specialLinearSimpleIndex r K k)) = 0 := by
    have hmap : l.sum (fun α a ↦ a •
        (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root α) =
        ∑ k ∈ Finset.univ.map ⟨specialLinearSimpleIndex r K,
          specialLinearSimpleIndex_injective r K⟩,
          l k • (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root k := by
      refine Finset.sum_subset (fun x hx ↦ hl (by simpa using hx)) fun x _ hx ↦ ?_
      change l x • (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root x = 0
      rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
    rw [← hsum, Finsupp.linearCombination_apply, hmap, Finset.sum_map]
    rfl
  have hind := Fintype.linearIndependent_iff.mp
    (specialLinearSimpleRoot_linearIndependent r K)
    (fun k ↦ l (specialLinearSimpleIndex r K k)) hsum'
  ext x
  by_cases hx : x ∈ Finset.univ.map
      ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    exact hind k
  · exact hl' x hx

private lemma pairwise_pairingIn_le_zero_specialLinearSimpleIndex :
    Set.Pairwise
      ((Finset.univ.map ⟨specialLinearSimpleIndex r K,
          specialLinearSimpleIndex_injective r K⟩ :
        Finset (specialLinearDiagonalCartan r K).root) :
        Set (specialLinearDiagonalCartan r K).root)
      fun α β ↦ (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ α β ≤ 0 := by
  intro α hα β hβ hne
  rw [Finset.mem_coe, Finset.mem_map] at hα hβ
  obtain ⟨k, _, rfl⟩ := hα
  obtain ⟨m, _, rfl⟩ := hβ
  have hkm : k ≠ m := fun h ↦ hne (congrArg (specialLinearSimpleIndex r K) h)
  have h11 : k.castSucc ≠ m.castSucc := fun h ↦ hkm (Fin.castSucc_injective r h)
  have h22 : k.succ ≠ m.succ := fun h ↦ hkm (Fin.succ_injective r h)
  have hpK :
      (algebraMap ℤ K) ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ
        (specialLinearSimpleIndex r K k) (specialLinearSimpleIndex r K m)) =
      (algebraMap ℤ K)
        (if k.castSucc = m.succ ∨ k.succ = m.castSucc then (-1 : ℤ) else (0 : ℤ)) := by
    rw [RootPairing.algebraMap_pairingIn, specialLinearSimpleIndex, specialLinearSimpleIndex,
      pairing_specialLinearRootEquivPairs]
    simp only [specialLinearSimplePair, h11, h22, ↓reduceIte, sub_zero, zero_sub]
    by_cases h1 : k.castSucc = m.succ
    · have h2 : k.succ ≠ m.castSucc := fun h ↦ by
        have h1' : (k : ℕ) = (m : ℕ) + 1 := Fin.ext_iff.mp h1
        have h2' : (k : ℕ) + 1 = (m : ℕ) := Fin.ext_iff.mp h
        omega
      simp [h1, h2]
    · by_cases h2 : k.succ = m.castSucc
      · simp [h1, h2]
      · simp [h1, h2]
  have hpZ :
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ
        (specialLinearSimpleIndex r K k) (specialLinearSimpleIndex r K m) =
      if k.castSucc = m.succ ∨ k.succ = m.castSucc then -1 else 0 :=
    FaithfulSMul.algebraMap_injective ℤ K hpK
  change (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ
    (specialLinearSimpleIndex r K k) (specialLinearSimpleIndex r K m) ≤ 0
  rw [hpZ]
  split_ifs <;> omega

private lemma coroot_mem_span_specialLinearSimpleIndex
    (α : (specialLinearDiagonalCartan r K).root) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot α ∈
      Submodule.span ℤ ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).coroot ''
        (Finset.univ.map
          ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩)) := by
  let P := IsKilling.rootSystem (specialLinearDiagonalCartan r K)
  let s := Finset.univ.map ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩
  obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs r K).surjective α
  let g : Fin (r + 1) → specialLinearDiagonalCartan r K := fun i ↦
    ⟨singleSubSingle i ⟨0, Nat.succ_pos r⟩ 1,
      singleSubSingle_mem_specialLinearDiagonalCartan r K i ⟨0, Nat.succ_pos r⟩ 1⟩
  have hg_sub : ∀ i j : Fin (r + 1),
      g i - g j = ⟨singleSubSingle i j 1,
        singleSubSingle_mem_specialLinearDiagonalCartan r K i j 1⟩ := by
    intro i j
    apply Subtype.ext
    ext a b
    simp [g, val_singleSubSingle]
  change P.coroot (specialLinearRootEquivPairs r K p) ∈ Submodule.span ℤ (P.coroot '' s)
  rw [coroot_specialLinearRootEquivPairs]
  rcases lt_trichotomy p.val.1 p.val.2 with hlt | heq | hgt
  · rw [← hg_sub p.val.1 p.val.2,
      ← sum_Ico_sub r g (le_of_lt hlt) (Nat.lt_succ_iff.mp p.val.2.isLt)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hk
    · refine Submodule.subset_span ⟨specialLinearSimpleIndex r K ⟨k, hk⟩,
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [specialLinearSimpleIndex, coroot_specialLinearRootEquivPairs, ← hg_sub]
      simp [specialLinearSimplePair]
    · exact Submodule.zero_mem _
  · exact absurd heq p.property
  · have hneg :
        (⟨singleSubSingle p.val.1 p.val.2 1,
          singleSubSingle_mem_specialLinearDiagonalCartan r K p.val.1 p.val.2 1⟩ :
            specialLinearDiagonalCartan r K) = -(g p.val.2 - g p.val.1) := by
      rw [hg_sub]
      apply Subtype.ext
      ext a b
      simp [val_singleSubSingle]
    rw [hneg, ← sum_Ico_sub r g (le_of_lt hgt) (Nat.lt_succ_iff.mp p.val.1.isLt)]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    split_ifs with hk
    · refine Submodule.subset_span ⟨specialLinearSimpleIndex r K ⟨k, hk⟩,
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [specialLinearSimpleIndex, coroot_specialLinearRootEquivPairs, ← hg_sub]
      simp [specialLinearSimplePair]
    · exact Submodule.zero_mem _

private lemma root_mem_span_specialLinearSimpleIndex
    (α : (specialLinearDiagonalCartan r K).root) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root α ∈
      Submodule.span ℤ ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root ''
        (Finset.univ.map
          ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩)) := by
  let P := IsKilling.rootSystem (specialLinearDiagonalCartan r K)
  let s := Finset.univ.map ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩
  obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs r K).surjective α
  change P.root (specialLinearRootEquivPairs r K p) ∈ Submodule.span ℤ (P.root '' s)
  rw [IsKilling.rootSystem_root_apply, coe_specialLinearRootEquivPairs_apply]
  rcases lt_trichotomy p.val.1 p.val.2 with hlt | heq | hgt
  · rw [← sum_Ico_sub r (specialLinearEpsilon r K) (le_of_lt hlt)
      (Nat.lt_succ_iff.mp p.val.2.isLt)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hk
    · refine Submodule.subset_span ⟨specialLinearSimpleIndex r K ⟨k, hk⟩,
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [IsKilling.rootSystem_root_apply, specialLinearSimpleIndex,
        coe_specialLinearRootEquivPairs_apply]
      simp [specialLinearSimplePair]
    · exact Submodule.zero_mem _
  · exact absurd heq p.property
  · have hneg :
        specialLinearEpsilon r K p.val.1 - specialLinearEpsilon r K p.val.2 =
          -(specialLinearEpsilon r K p.val.2 - specialLinearEpsilon r K p.val.1) := by abel
    rw [hneg, ← sum_Ico_sub r (specialLinearEpsilon r K) (le_of_lt hgt)
      (Nat.lt_succ_iff.mp p.val.1.isLt)]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    split_ifs with hk
    · refine Submodule.subset_span ⟨specialLinearSimpleIndex r K ⟨k, hk⟩,
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [IsKilling.rootSystem_root_apply, specialLinearSimpleIndex,
        coe_specialLinearRootEquivPairs_apply]
      simp [specialLinearSimplePair]
    · exact Submodule.zero_mem _

/-- **The Bourbaki simple-root base of `IsKilling.rootSystem (specialLinearDiagonalCartan r K)`**,
with simple roots `α_k = ε_k - ε_{k+1}` for `k : Fin r`. -/
noncomputable def specialLinearKillingBase :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).Base :=
  RootPairing.Base.mkOfPairwiseLEZero
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K))
    (s := Finset.univ.map ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩)
    (linearIndepOn_specialLinearSimpleIndex r K)
    (pairwise_pairingIn_le_zero_specialLinearSimpleIndex r K)
    (coroot_mem_span_specialLinearSimpleIndex r K)
    (root_mem_span_specialLinearSimpleIndex r K)

@[simp]
theorem support_specialLinearKillingBase :
    (specialLinearKillingBase r K).support =
      Finset.univ.map ⟨specialLinearSimpleIndex r K, specialLinearSimpleIndex_injective r K⟩ := by
  rw [specialLinearKillingBase, RootPairing.Base.mkOfPairwiseLEZero_support]

/-- **The `k`-th simple root `α_k = ε_k - ε_{k+1}` of `sl (Fin (r + 1)) K`.** -/
noncomputable def specialLinearSimpleRoot (k : Fin r) :
    Dual K (specialLinearDiagonalCartan r K) :=
  (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
    (specialLinearSimpleIndex r K k)

@[simp]
theorem specialLinearSimpleRoot_eq (k : Fin r) :
    specialLinearSimpleRoot r K k =
      specialLinearEpsilon r K k.castSucc - specialLinearEpsilon r K k.succ := by
  rw [specialLinearSimpleRoot]
  rfl

/-- `1`-based simple roots `α_1, ..., α_r` of `sl (Fin (r + 1)) K` as elements of
`Dual K (specialLinearDiagonalCartan r K)` (extended by `0` outside `[1, r]`). -/
noncomputable def specialLinearSimpleRootNat (k : ℕ) :
    Dual K (specialLinearDiagonalCartan r K) :=
  if hk : 1 ≤ k ∧ k ≤ r then specialLinearSimpleRoot r K ⟨k - 1, by omega⟩ else 0

@[simp]
theorem specialLinearSimpleRootNat_of_mem {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    specialLinearSimpleRootNat r K k = specialLinearSimpleRoot r K ⟨k - 1, by omega⟩ :=
  dite_eq_left ⟨hk1, hkr⟩

@[simp]
theorem specialLinearSimpleRootNat_of_notMem {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ r)) :
    specialLinearSimpleRootNat r K k = 0 :=
  dite_eq_right hk

/-- Weight `α_I = ∑_{k ∈ I} α_k` associated to a `1`-based index set `I ⊆ [1, r]`. -/
noncomputable def specialLinearRootSubset (I : Finset ℕ) :
    Dual K (specialLinearDiagonalCartan r K) :=
  ∑ k ∈ I, specialLinearSimpleRootNat r K k

theorem specialLinearRootSubset_def (I : Finset ℕ) :
    specialLinearRootSubset r K I = ∑ k ∈ I, specialLinearSimpleRootNat r K k := by
  rw [specialLinearRootSubset]

@[simp]
theorem specialLinearRootSubset_empty :
    specialLinearRootSubset r K ∅ = 0 := by
  simp [specialLinearRootSubset]

@[simp]
theorem specialLinearRootSubset_singleton {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    specialLinearRootSubset r K {k} = specialLinearSimpleRoot r K ⟨k - 1, by omega⟩ := by
  simp [specialLinearRootSubset, hk1, hkr]

theorem specialLinearRootSubset_union {I J : Finset ℕ} (hdisj : Disjoint I J) :
    specialLinearRootSubset r K (I ∪ J) =
      specialLinearRootSubset r K I + specialLinearRootSubset r K J := by
  simp [specialLinearRootSubset, Finset.sum_union hdisj]

theorem specialLinearRootSubset_sdiff {I J : Finset ℕ} (hIJ : I ⊆ J) :
    specialLinearRootSubset r K (J \ I) =
      specialLinearRootSubset r K J - specialLinearRootSubset r K I := by
  rw [specialLinearRootSubset_def, specialLinearRootSubset_def, specialLinearRootSubset_def,
    ← Finset.sum_sdiff hIJ, add_sub_cancel_right]

/-- For `1 ≤ a ≤ b ≤ r`, the interval root `α_{a,b} = ∑_{k=a}^b α_k` equals the positive Killing
root `ε_{a-1} - ε_b`. -/
theorem specialLinearRootSubset_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    specialLinearRootSubset r K (Finset.Icc a b) =
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootEquivPairs r K
          ⟨(⟨a - 1, by omega⟩, ⟨b, by omega⟩), by simp [Fin.ext_iff]; omega⟩) := by
  rw [specialLinearRootSubset_def, IsKilling.rootSystem_root_apply,
    coe_specialLinearRootEquivPairs_apply,
    ← sum_Ico_sub r (specialLinearEpsilon r K) (by omega) hb]
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega)
    (fun m hm ↦ ?_)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Ico] at hm
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, hm.2⟩, by omega⟩
  · rw [Finset.mem_Icc] at hk
    have hkr : k ≤ r := hk.2.trans hb
    rw [specialLinearSimpleRootNat_of_mem r K (by omega) hkr, specialLinearSimpleRoot_eq,
      dite_eq_left (by omega)]
    rfl

private theorem height_specialLinearRootEquivPairs_lt
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) (hlt : p.val.1 < p.val.2) :
    (specialLinearKillingBase r K).height (specialLinearRootEquivPairs r K p) =
      (p.val.2 : ℤ) - (p.val.1 : ℤ) := by
  classical
  let a : ℕ := (p.val.1 : ℕ) + 1
  let b : ℕ := (p.val.2 : ℕ)
  have ha1 : 1 ≤ a := Nat.succ_pos _
  have hab : a ≤ b := hlt
  have hbr : b ≤ r := Nat.lt_succ_iff.mp p.val.2.isLt
  have hp_eq : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
      (specialLinearRootEquivPairs r K p) =
      specialLinearRootSubset r K (Finset.Icc a b) := by
    simpa [a, b] using (specialLinearRootSubset_Icc r K ha1 hab hbr).symm
  let f : (specialLinearDiagonalCartan r K).root → ℤ := fun γ ↦
    if ∃ k : Fin r, γ = specialLinearSimpleIndex r K k ∧ (k : ℕ) + 1 ∈ Finset.Icc a b
    then 1 else 0
  have hf_eq : ∀ k : Fin r, f (specialLinearSimpleIndex r K k) =
      if (k : ℕ) + 1 ∈ Finset.Icc a b then (1 : ℤ) else 0 := by
    intro k
    dsimp only [f]
    split_ifs with h1 h2 h2
    · rfl
    · obtain ⟨k', hk', hk'ab⟩ := h1
      obtain rfl := specialLinearSimpleIndex_injective r K hk'
      exact absurd hk'ab h2
    · exact absurd ⟨k, rfl, h2⟩ h1
    · rfl
  have hp_sum : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
      (specialLinearRootEquivPairs r K p) =
      ∑ γ ∈ (specialLinearKillingBase r K).support,
        f γ • (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root γ := by
    rw [hp_eq, support_specialLinearKillingBase, Finset.sum_map, specialLinearRootSubset_def]
    have hsmul : ∀ k : Fin r,
        f (specialLinearSimpleIndex r K k) •
          (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
            (specialLinearSimpleIndex r K k) =
        if (k : ℕ) + 1 ∈ Finset.Icc a b then
          (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
            (specialLinearSimpleIndex r K k)
        else 0 := by
      intro k
      rw [hf_eq]
      split_ifs <;> simp
    calc
      (∑ k ∈ Finset.Icc a b, specialLinearSimpleRootNat r K k)
        = ∑ k : Fin r, if (k : ℕ) + 1 ∈ Finset.Icc a b then
            (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
              (specialLinearSimpleIndex r K k) else 0 := by
            rw [← Finset.sum_filter]
            symm
            refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1)
              (fun k hk ↦ (Finset.mem_filter.mp hk).2)
              (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
              (fun m hm ↦ ?_)
              (fun k hk ↦ ?_)
            · rw [Finset.mem_Icc] at hm
              exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_Icc.mpr
                  ⟨by change a ≤ m - 1 + 1; omega, by change m - 1 + 1 ≤ b; omega⟩⟩,
                by change m - 1 + 1 = m; omega⟩
            · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).2
              rw [specialLinearSimpleRootNat_of_mem r K (by omega) (by omega),
                specialLinearSimpleRoot_eq, IsKilling.rootSystem_root_apply,
                specialLinearSimpleIndex, coe_specialLinearRootEquivPairs_apply]
              rfl
      _ = ∑ k : Fin r, f (specialLinearSimpleIndex r K k) •
            (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
              (specialLinearSimpleIndex r K k) :=
            Finset.sum_congr rfl fun k _ ↦ (hsmul k).symm
  rw [RootPairing.Base.height_eq_sum hp_sum, support_specialLinearKillingBase, Finset.sum_map]
  have hcard : (Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card =
      b + 1 - a := by
    rw [← Nat.card_Icc a b]
    refine Finset.card_bij (fun k _ ↦ (k : ℕ) + 1)
      (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ ?_)
    have hm1 : a ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ b := (Finset.mem_Icc.mp hm).2
    have hm_lt : m - 1 < r := by omega
    refine ⟨⟨m - 1, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_⟩ <;> dsimp <;> omega
  have hsum_eq :
      (∑ k : Fin r, f (specialLinearSimpleIndex r K k)) =
      ((Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card : ℤ) := by
    calc
      (∑ k : Fin r, f (specialLinearSimpleIndex r K k))
        = ∑ k : Fin r, if (k : ℕ) + 1 ∈ Finset.Icc a b then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun k _ ↦ hf_eq k
      _ = ((Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card : ℤ) := by
            simp [Finset.sum_boole]
  change (∑ k : Fin r, f (specialLinearSimpleIndex r K k)) = (p.val.2 : ℤ) - (p.val.1 : ℤ)
  rw [hsum_eq, hcard]
  omega

theorem height_specialLinearRootEquivPairs
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (specialLinearKillingBase r K).height (specialLinearRootEquivPairs r K p) =
      (p.val.2 : ℤ) - (p.val.1 : ℤ) := by
  classical
  rcases lt_trichotomy p.val.1 p.val.2 with hlt | heq | hgt
  · exact height_specialLinearRootEquivPairs_lt r K p hlt
  · exact absurd heq p.property
  · let q : {q : Fin (r + 1) × Fin (r + 1) // q.1 ≠ q.2} := ⟨(p.val.2, p.val.1), p.property.symm⟩
    have hq_root : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootEquivPairs r K p) =
        -((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
          (specialLinearRootEquivPairs r K q)) := by
      simp only [IsKilling.rootSystem_root_apply, coe_specialLinearRootEquivPairs_apply, q]
      abel
    let a : ℕ := (q.val.1 : ℕ) + 1
    let b : ℕ := (q.val.2 : ℕ)
    have ha1 : 1 ≤ a := Nat.succ_pos _
    have hab : a ≤ b := hgt
    have hbr : b ≤ r := Nat.lt_succ_iff.mp q.val.2.isLt
    have hq_eq : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootEquivPairs r K q) =
        specialLinearRootSubset r K (Finset.Icc a b) := by
      simpa [a, b] using (specialLinearRootSubset_Icc r K ha1 hab hbr).symm
    let f : (specialLinearDiagonalCartan r K).root → ℤ := fun γ ↦
      if ∃ k : Fin r, γ = specialLinearSimpleIndex r K k ∧ (k : ℕ) + 1 ∈ Finset.Icc a b
      then -1 else 0
    have hf_eq : ∀ k : Fin r, f (specialLinearSimpleIndex r K k) =
        if (k : ℕ) + 1 ∈ Finset.Icc a b then (-1 : ℤ) else 0 := by
      intro k
      dsimp only [f]
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨k', hk', hk'ab⟩ := h1
        obtain rfl := specialLinearSimpleIndex_injective r K hk'
        exact absurd hk'ab h2
      · exact absurd ⟨k, rfl, h2⟩ h1
      · rfl
    have hp_sum : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearRootEquivPairs r K p) =
        ∑ γ ∈ (specialLinearKillingBase r K).support,
          f γ • (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root γ := by
      rw [hq_root, hq_eq, support_specialLinearKillingBase, Finset.sum_map,
        specialLinearRootSubset_def]
      have hsmul : ∀ k : Fin r,
          f (specialLinearSimpleIndex r K k) •
            (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
              (specialLinearSimpleIndex r K k) =
          if (k : ℕ) + 1 ∈ Finset.Icc a b then
            -((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
              (specialLinearSimpleIndex r K k))
          else 0 := by
        intro k
        rw [hf_eq]
        split_ifs <;> simp
      calc
        -(∑ k ∈ Finset.Icc a b, specialLinearSimpleRootNat r K k)
          = ∑ k : Fin r, if (k : ℕ) + 1 ∈ Finset.Icc a b then
              -((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
                (specialLinearSimpleIndex r K k)) else 0 := by
              rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
              symm
              refine Finset.sum_bij (fun k _ ↦ (k : ℕ) + 1)
                (fun k hk ↦ (Finset.mem_filter.mp hk).2)
                (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
                (fun m hm ↦ ?_)
                (fun k hk ↦ ?_)
              · rw [Finset.mem_Icc] at hm
                exact ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_Icc.mpr ⟨by change a ≤ m - 1 + 1; omega,
                    by change m - 1 + 1 ≤ b; omega⟩⟩, by change m - 1 + 1 = m; omega⟩
              · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).2
                rw [specialLinearSimpleRootNat_of_mem r K (by omega) (by omega),
                  specialLinearSimpleRoot_eq, IsKilling.rootSystem_root_apply,
                  specialLinearSimpleIndex, coe_specialLinearRootEquivPairs_apply]
                rfl
        _ = ∑ k : Fin r, f (specialLinearSimpleIndex r K k) •
              (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
                (specialLinearSimpleIndex r K k) :=
              Finset.sum_congr rfl fun k _ ↦ (hsmul k).symm
    rw [RootPairing.Base.height_eq_sum hp_sum, support_specialLinearKillingBase, Finset.sum_map]
    have hcard : (Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card =
        b + 1 - a := by
      rw [← Nat.card_Icc a b]
      refine Finset.card_bij (fun k _ ↦ (k : ℕ) + 1)
        (fun k hk ↦ (Finset.mem_filter.mp hk).2)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ ?_)
      have hm1 : a ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ b := (Finset.mem_Icc.mp hm).2
      have hm_lt : m - 1 < r := by omega
      refine ⟨⟨m - 1, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_⟩ <;> dsimp <;> omega
    have hsum_eq :
        (∑ k : Fin r, f (specialLinearSimpleIndex r K k)) =
        -((Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card : ℤ) := by
      calc
        (∑ k : Fin r, f (specialLinearSimpleIndex r K k))
          = ∑ k : Fin r, if (k : ℕ) + 1 ∈ Finset.Icc a b then (-1 : ℤ) else 0 :=
              Finset.sum_congr rfl fun k _ ↦ hf_eq k
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b), (-1 : ℤ) := by
              rw [Finset.sum_filter]
        _ = -((Finset.univ.filter fun k : Fin r ↦ (k : ℕ) + 1 ∈ Finset.Icc a b).card : ℤ) := by
              simp
    change (∑ k : Fin r, f (specialLinearSimpleIndex r K k)) = (p.val.2 : ℤ) - (p.val.1 : ℤ)
    rw [hsum_eq, hcard]
    have hab' : a ≤ b := hab
    have ha_eq : (a : ℤ) = (p.val.2 : ℤ) + 1 := rfl
    have hb_eq : (b : ℤ) = (p.val.1 : ℤ) := rfl
    omega

/-- A Killing root `ε_i - ε_j` is positive relative to `specialLinearKillingBase r K`
iff `i < j`. -/
@[simp]
theorem isPos_specialLinearRootEquivPairs_iff
    (p : {p : Fin (r + 1) × Fin (r + 1) // p.1 ≠ p.2}) :
    (specialLinearKillingBase r K).IsPos (specialLinearRootEquivPairs r K p) ↔
      p.val.1 < p.val.2 := by
  rw [RootPairing.Base.isPos_iff, height_specialLinearRootEquivPairs]
  exact ⟨fun h ↦ Fin.lt_def.mpr (by omega), fun h ↦ by have := Fin.lt_def.mp h; omega⟩

end KillingSetup

section BaseChangeEquiv

variable (r : ℕ) (hr : 1 ≤ r) (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]

private noncomputable def supportEquivSpecialLinear :
    ((DynkinType.A r).baseChangeBase (DynkinType.valid_A.mpr hr) K).support ≃
      (specialLinearKillingBase r K).support :=
  (supportEquivRootPairingBaseChangeBase K ((DynkinType.A r).rationalRootSystem
      (DynkinType.valid_A.mpr hr))
    ((DynkinType.A r).toLinearMap_rationalRootSystem (DynkinType.valid_A.mpr hr))
    ((DynkinType.A r).rationalBase (DynkinType.valid_A.mpr hr))).trans
    (((DynkinType.A r).simpleSupportEquiv (DynkinType.valid_A.mpr hr)).symm.trans
      (Equiv.ofBijective
        (fun k : Fin r ↦ ⟨specialLinearSimpleIndex r K k, by
          rw [support_specialLinearKillingBase]
          exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
        ⟨fun k m h ↦ specialLinearSimpleIndex_injective r K (Subtype.ext_iff.mp h),
         fun ⟨β, hβ⟩ ↦ by
           rw [support_specialLinearKillingBase, Finset.mem_map] at hβ
           obtain ⟨k, _, rfl⟩ := hβ
           exact ⟨k, rfl⟩⟩))

omit [CharZero K] [Algebra ℚ K] in
private lemma cartanMatrix_A_eq_nat (k m : Fin r) :
    (((if k.castSucc = m.castSucc then (1 : K) else 0) -
        (if k.castSucc = m.succ then 1 else 0)) -
      ((if k.succ = m.castSucc then 1 else 0) -
        (if k.succ = m.succ then 1 else 0))) =
    ((CartanMatrix.A r k m : ℤ) : K) := by
  have hcc : k.castSucc = m.castSucc ↔ (k : ℕ) = (m : ℕ) :=
    Fin.ext_iff.trans (by simp)
  have hss : k.succ = m.succ ↔ (k : ℕ) = (m : ℕ) :=
    Fin.ext_iff.trans (by simp)
  have hcs : k.castSucc = m.succ ↔ (k : ℕ) = (m : ℕ) + 1 :=
    Fin.ext_iff.trans (by simp)
  have hsc : k.succ = m.castSucc ↔ (k : ℕ) + 1 = (m : ℕ) :=
    Fin.ext_iff.trans (by simp)
  have hkm : k = m ↔ (k : ℕ) = (m : ℕ) := Fin.ext_iff
  simp only [CartanMatrix.A, Matrix.of_apply, hcc, hss, hcs, hsc, hkm]
  set a : ℕ := (k : ℕ)
  set b : ℕ := (m : ℕ)
  split_ifs <;> try omega
  all_goals norm_num

private theorem cartanMatrix_eq_supportEquivSpecialLinear
    (i j : ((DynkinType.A r).baseChangeBase (DynkinType.valid_A.mpr hr) K).support) :
    (specialLinearKillingBase r K).cartanMatrix
        (supportEquivSpecialLinear r hr K i) (supportEquivSpecialLinear r hr K j) =
      ((DynkinType.A r).baseChangeBase (DynkinType.valid_A.mpr hr) K).cartanMatrix i j := by
  let ht := DynkinType.valid_A.mpr hr
  let eRat := (DynkinType.A r).simpleSupportEquiv ht
  let k : Fin r := eRat.symm (supportEquivRootPairingBaseChangeBase K
    ((DynkinType.A r).rationalRootSystem ht)
    ((DynkinType.A r).toLinearMap_rationalRootSystem ht)
    ((DynkinType.A r).rationalBase ht) i)
  let m : Fin r := eRat.symm (supportEquivRootPairingBaseChangeBase K
    ((DynkinType.A r).rationalRootSystem ht)
    ((DynkinType.A r).toLinearMap_rationalRootSystem ht)
    ((DynkinType.A r).rationalBase ht) j)
  have hsupp_i : (supportEquivSpecialLinear r hr K i : (specialLinearDiagonalCartan r K).root) =
      specialLinearSimpleIndex r K k := rfl
  have hsupp_j : (supportEquivSpecialLinear r hr K j : (specialLinearDiagonalCartan r K).root) =
      specialLinearSimpleIndex r K m := rfl
  change (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ
      ((supportEquivSpecialLinear r hr K i : (specialLinearDiagonalCartan r K).root))
      ((supportEquivSpecialLinear r hr K j : (specialLinearDiagonalCartan r K).root)) =
    ((DynkinType.A r).rootSystemBaseChange ht K).pairingIn ℤ
      (i : Fin (DynkinType.A r).numRoots) (j : Fin (DynkinType.A r).numRoots)
  rw [hsupp_i, hsupp_j]
  have hLHS :
      (algebraMap ℤ K ((IsKilling.rootSystem (specialLinearDiagonalCartan r K)).pairingIn ℤ
        (specialLinearSimpleIndex r K k) (specialLinearSimpleIndex r K m))) =
      ((CartanMatrix.A r k m : ℤ) : K) := by
    rw [RootPairing.algebraMap_pairingIn, specialLinearSimpleIndex, specialLinearSimpleIndex,
      pairing_specialLinearRootEquivPairs]
    exact cartanMatrix_A_eq_nat r K k m
  have hRHS :
      (((DynkinType.A r).rootSystemBaseChange ht K).pairingIn ℤ
        (i : Fin (DynkinType.A r).numRoots) (j : Fin (DynkinType.A r).numRoots) : K) =
      ((CartanMatrix.A r k m : ℤ) : K) := by
    have hi_coe : (i : Fin (DynkinType.A r).numRoots) =
        (eRat k : Fin (DynkinType.A r).numRoots) := by
      have h : eRat k = supportEquivRootPairingBaseChangeBase K
          ((DynkinType.A r).rationalRootSystem ht)
          ((DynkinType.A r).toLinearMap_rationalRootSystem ht)
          ((DynkinType.A r).rationalBase ht) i :=
        eRat.apply_symm_apply _
      exact (coe_supportEquivRootPairingBaseChangeBase K _ _ _ i).symm.trans
        (congrArg Subtype.val h.symm)
    have hj_coe : (j : Fin (DynkinType.A r).numRoots) =
        (eRat m : Fin (DynkinType.A r).numRoots) := by
      have h : eRat m = supportEquivRootPairingBaseChangeBase K
          ((DynkinType.A r).rationalRootSystem ht)
          ((DynkinType.A r).toLinearMap_rationalRootSystem ht)
          ((DynkinType.A r).rationalBase ht) j :=
        eRat.apply_symm_apply _
      exact (coe_supportEquivRootPairingBaseChangeBase K _ _ _ j).symm.trans
        (congrArg Subtype.val h.symm)
    rw [hi_coe, hj_coe]
    have hrat := (DynkinType.A r).cartanMatrix_rationalBase ht k m
    rw [DynkinType.cartanMatrix_A] at hrat
    have hrat' : ((DynkinType.A r).rationalRootSystem ht).pairingIn ℤ
        (eRat k : Fin (DynkinType.A r).numRoots) (eRat m : Fin (DynkinType.A r).numRoots) =
        CartanMatrix.A r k m := by
      simpa only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
        eRat] using hrat
    rw [pairingIn_rootPairingBaseChange, hrat']
  exact Int.cast_injective ((by simpa using hLHS : (((IsKilling.rootSystem
    (specialLinearDiagonalCartan r K)).pairingIn ℤ (specialLinearSimpleIndex r K k)
      (specialLinearSimpleIndex r K m) : ℤ) : K) = ((CartanMatrix.A r k m : ℤ) : K)).trans
    hRHS.symm)

/-- **Base-preserving equivalence of root pairings** between the type-$A_r$ scalar-extended root
system `(DynkinType.A r).rootSystemBaseChange (DynkinType.valid_A.mpr hr) K` and the Killing root
system `LieAlgebra.IsKilling.rootSystem (specialLinearDiagonalCartan r K)` of `sl (Fin (r + 1)) K`.
-/
noncomputable def specialLinearKillingRootEquiv :
    ((DynkinType.A r).rootSystemBaseChange (DynkinType.valid_A.mpr hr) K).Equiv
      (IsKilling.rootSystem (specialLinearDiagonalCartan r K)) :=
  ((DynkinType.A r).baseChangeBase (DynkinType.valid_A.mpr hr) K).equivOfCartanMatrixEq
    (specialLinearKillingBase r K)
    (supportEquivSpecialLinear r hr K)
    (cartanMatrix_eq_supportEquivSpecialLinear r hr K)

@[simp]
theorem map_specialLinearKillingRootEquiv :
    ((DynkinType.A r).baseChangeBase (DynkinType.valid_A.mpr hr) K).map
        (specialLinearKillingRootEquiv r hr K) =
      specialLinearKillingBase r K :=
  map_equivOfCartanMatrixEq _ _ _ _

/-- `specialLinearKillingRootEquiv` maps the `k`-th Bourbaki simple root index of `A_r` to the
`k`-th simple root index `ε_k - ε_{k+1}` of `specialLinearDiagonalCartan r K`. -/
theorem specialLinearKillingRootEquiv_simpleIndex (k : Fin r) :
    (specialLinearKillingRootEquiv r hr K).indexEquiv
        (DynkinType.typeASimpleIndex r k) =
      specialLinearSimpleIndex r K k := by
  let ht := DynkinType.valid_A.mpr hr
  let i : ((DynkinType.A r).baseChangeBase ht K).support :=
    ((DynkinType.A r).supportBaseChangeEquiv ht K).symm
      ((DynkinType.A r).simpleSupportEquiv ht k)
  have hi_val : (i : Fin (DynkinType.A r).numRoots) = DynkinType.typeASimpleIndex r k := by
    have h1 : (i : Fin (DynkinType.A r).numRoots) =
        (((DynkinType.A r).simpleSupportEquiv ht k : (DynkinType.A r).rationalBase ht |>.support) :
          Fin (DynkinType.A r).numRoots) :=
      DynkinType.coe_supportBaseChangeEquiv_symm (DynkinType.A r) ht K _
    have h2 : (((DynkinType.A r).simpleSupportEquiv ht k :
          (DynkinType.A r).rationalBase ht |>.support) : Fin (DynkinType.A r).numRoots) =
        (DynkinType.A r).simpleIndex ht k :=
      DynkinType.coe_simpleSupportEquiv (DynkinType.A r) ht k
    have h3 : (DynkinType.A r).simpleIndex ht k = DynkinType.typeASimpleIndex r k := by
      change (DynkinType.A r).simpleIndex ht (Fin.cast rfl k) = DynkinType.typeASimpleIndex r k
      apply Fin.ext
      rw [DynkinType.typeASimpleIndex_val]
      exact DynkinType.val_simpleIndex (DynkinType.A r) ht (Fin.cast rfl k)
    exact h1.trans (h2.trans h3)
  have h := equivOfCartanMatrixEq_indexEquiv_apply
    ((DynkinType.A r).baseChangeBase ht K) (specialLinearKillingBase r K)
    (supportEquivSpecialLinear r hr K)
    (cartanMatrix_eq_supportEquivSpecialLinear r hr K) i
  have hL : (specialLinearKillingRootEquiv r hr K).indexEquiv
      (DynkinType.typeASimpleIndex r k) =
      (specialLinearKillingRootEquiv r hr K).indexEquiv (i : Fin (DynkinType.A r).numRoots) :=
    congrArg (specialLinearKillingRootEquiv r hr K).indexEquiv hi_val.symm
  refine hL.trans (h.trans ?_)
  change (supportEquivSpecialLinear r hr K i : (specialLinearDiagonalCartan r K).root) =
    specialLinearSimpleIndex r K k
  dsimp only [supportEquivSpecialLinear, Equiv.trans_apply, Equiv.ofBijective_apply]
  have hsup : (supportEquivRootPairingBaseChangeBase K ((DynkinType.A r).rationalRootSystem ht)
      ((DynkinType.A r).toLinearMap_rationalRootSystem ht) ((DynkinType.A r).rationalBase ht) i :
        ((DynkinType.A r).rationalBase ht).support) =
      (DynkinType.A r).simpleSupportEquiv ht k := by
    apply Subtype.ext
    rw [coe_supportEquivRootPairingBaseChangeBase, hi_val]
    have hc : (((DynkinType.A r).simpleSupportEquiv ht k :
          ((DynkinType.A r).rationalBase ht).support) : Fin (DynkinType.A r).numRoots) =
        (DynkinType.A r).simpleIndex ht k :=
      DynkinType.coe_simpleSupportEquiv (DynkinType.A r) ht k
    rw [hc]
    apply Fin.ext
    rw [DynkinType.typeASimpleIndex_val]
    exact (DynkinType.val_simpleIndex (DynkinType.A r) ht _).symm
  have hsymm : ((DynkinType.A r).simpleSupportEquiv ht).symm
      (supportEquivRootPairingBaseChangeBase K ((DynkinType.A r).rationalRootSystem ht)
        ((DynkinType.A r).toLinearMap_rationalRootSystem ht)
        ((DynkinType.A r).rationalBase ht) i) = k :=
    ((DynkinType.A r).simpleSupportEquiv ht).symm_apply_eq.mpr hsup
  rw [hsymm]
  rfl

/-- Explicit `Fintype` witness on the Weyl group of
`IsKilling.rootSystem (specialLinearDiagonalCartan r K)`, obtained via type-$A_r$ transport to
`Equiv.Perm (Fin (r + 1))`. -/
@[instance_reducible]
noncomputable def fintypeWeylGroupSpecialLinearKilling :
    Fintype (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).weylGroup :=
  Fintype.ofEquiv (Equiv.Perm (Fin (r + 1)))
    (((DynkinType.typeARationalWeylGroupEquiv r hr).symm.toEquiv.trans
      (weylGroupBaseChangeEquiv K
        ((DynkinType.A r).rationalRootSystem (DynkinType.valid_A.mpr hr))
        ((DynkinType.A r).toLinearMap_rationalRootSystem
          (DynkinType.valid_A.mpr hr))).toEquiv).trans
      (specialLinearKillingRootEquiv r hr K).weylGroupEquiv.toEquiv)

end BaseChangeEquiv

section HighestRoot

variable (r : ℕ) (K : Type*) [Field K] [CharZero K]

/-- Over any field of characteristic zero, the Killing root system of `sl (Fin (r + 1)) K` is
irreducible for `1 ≤ r`. -/
theorem isIrreducible_specialLinearKilling (hr : 1 ≤ r) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).IsIrreducible := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  exact (specialLinearKillingRootEquiv r hr K).isIrreducible

/-- For positive rank `r`, the Killing root set `(specialLinearDiagonalCartan r K).root` is
nonempty. -/
scoped instance instNonemptyRootSpecialLinearDiagonalCartan [NeZero r] :
    Nonempty (specialLinearDiagonalCartan r K).root :=
  ⟨specialLinearRootEquivPairs r K
    ⟨(⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩),
      fun h ↦ NeZero.ne r (Fin.ext_iff.mp h).symm⟩⟩

/-- For positive rank `r`, the highest root of `specialLinearKillingBase r K` is `ε_0 - ε_r`,
whose root vector is `α_{[1, r]} = ∑_{k=1}^r α_k`. -/
theorem root_highestRoot_specialLinearKillingBase [NeZero r] :
    (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root
        (specialLinearKillingBase r K).highestRoot =
      specialLinearRootSubset r K (Finset.Icc 1 r) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt (NeZero.pos r)
  let _ := isIrreducible_specialLinearKilling r K hr
  let θ₀ : (specialLinearDiagonalCartan r K).root :=
    specialLinearRootEquivPairs r K
      ⟨(⟨0, Nat.succ_pos r⟩, ⟨r, Nat.lt_succ_self r⟩), by simp [Fin.ext_iff]; omega⟩
  have hθ₀_root : (IsKilling.rootSystem (specialLinearDiagonalCartan r K)).root θ₀ =
      specialLinearRootSubset r K (Finset.Icc 1 r) := by
    simpa [θ₀] using (specialLinearRootSubset_Icc r K le_rfl hr le_rfl).symm
  have hmax : ∀ β : (specialLinearDiagonalCartan r K).root,
      (specialLinearKillingBase r K).height β ≤ (specialLinearKillingBase r K).height θ₀ := by
    intro β
    obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs r K).surjective β
    rw [height_specialLinearRootEquivPairs, height_specialLinearRootEquivPairs]
    have hp1 : 0 ≤ (p.val.1 : ℕ) := Nat.zero_le _
    have hp2 : (p.val.2 : ℕ) ≤ r := Nat.lt_succ_iff.mp p.val.2.isLt
    change (p.val.2 : ℤ) - (p.val.1 : ℤ) ≤ ((r : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
    omega
  have hθ_eq : (specialLinearKillingBase r K).highestRoot = θ₀ := by
    by_contra hne
    have hlt := (specialLinearKillingBase r K).height_lt_height_highestRoot (Ne.symm hne)
    have hle := hmax (specialLinearKillingBase r K).highestRoot
    omega
  rw [hθ_eq, hθ₀_root]

end HighestRoot

end LieAlgebra.SpecialLinear
