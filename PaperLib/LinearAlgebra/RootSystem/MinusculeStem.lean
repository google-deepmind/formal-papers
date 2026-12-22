module

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.SpinWeight
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.MinusculeWeight
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.MinusculeWeight

import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing

/-!
# Minuscule-Weight Generation of Simply-Laced Weight Lattices and `E₈` Sharpness

For every finite reduced crystallographic irreducible root system `P` over an integral domain `R` of
characteristic zero whose Cartan-Killing type is simply laced and different from `E₈` (that is,
types `Aₙ` (`n ≥ 1`), `Dₙ` (`n ≥ 4`), `E₆`, and `E₇`), the minuscule weights of `P` generate the
entire weight lattice `P.weightLattice` additively: every `λ ∈ P.weightLattice` is a finite sum of
minuscule weights of `P`.

The proof proceeds in three modular steps:

1. **Simple-reflection minuscule criterion and additive span**: on any finite reduced
   crystallographic root pairing with a base `b`, a subset `S ⊆ M` that is stable under the simple
   reflections of `b` and has simple-coroot pairings in `{-1, 0, 1}` consists entirely of minuscule
   weights (by simple-reflection induction on roots, `RootPairing.Base.induction_simple_reflect`).
   Whenever a family of minuscule weights `ℤ`-spans a weight `λ`, negation invariance of minuscule
   weights expresses `λ` as a finite sum `L.sum` of minuscule weights.
2. **Simply connected integral models (`Aₙ`, `Dₙ`, `E₆`, `E₇`)**: on the pinned simply connected
   root data over `ℤ`, the fundamental weights (type `Aₙ`), full spinor weights (type `Dₙ`), and
   `27`- and `56`-element minuscule orbits (types `E₆` and `E₇`) are minuscule and `ℤ`-span
   `Fin t.rank → ℤ`.
3. **Scalar extension and isomorphism transport**: passing to `K = FractionRing R`, the base change
   `P.baseChange K` is isomorphic to the `K`-extension of the pinned datum of its Dynkin type by
   Cartan-Killing rigidity (`TauCeti.nonempty_equiv_of_hasCartanType`), and every weight of
   `P.baseChange K` descends uniquely to `P.weightLattice` because the fundamental weights form an
   `R`-basis of `M`.

Finally, we establish the **sharpness of the `E₈` exclusion**: because `det C(E₈) = 1`, the root
lattice and weight lattice coincide in type `E₈`, so `0` is the unique minuscule weight of any root
system of type `E₈`, and no nonzero weight in `P.weightLattice` is a sum of minuscule weights.

## Main declarations

* `RootPairing.Base.isMinusculeWeight_of_mem_invariant_of_forall_mem_support`: simple-reflection
  invariance plus `{-1, 0, 1}` simple-coroot pairings forces minusculeness on all coroots.
* `RootPairing.exists_list_isMinusculeWeight_sum_eq_of_mem_span`: any element of the `ℤ`-span of a
  set of minuscule weights is a finite list sum of minuscule weights.
* `RootPairing.Equiv.weightEquiv_mem_weightLattice_iff`,
  `RootPairing.Equiv.isMinusculeWeight_weightEquiv_iff`: invariance of weight lattices and minuscule
  weights under root-pairing equivalences.
* `TauCeti.DynkinType.isMinusculeWeight_single_typeA`,
  `TauCeti.DynkinType.isMinusculeWeight_typeDSpinWeight`,
  `TauCeti.DynkinType.isMinusculeWeight_e6MinusculeWeight`,
  `TauCeti.DynkinType.isMinusculeWeight_e7MinusculeWeight`,
  `TauCeti.DynkinType.exists_list_isMinusculeWeight_sum_eq_simplyConnectedRootDatum`: minusculeness
  and additive generation on the simply connected `A`, `D`, `E₆`, `E₇` root data.
* `RootPairing.Base.exists_list_isMinusculeWeight_sum_eq_of_hasCartanType`,
  `RootPairing.Base.exists_list_isMinusculeWeight_sum_eq`: every integral weight of a finite
  reduced crystallographic irreducible simply-laced root system of type `≠ E₈` is a finite sum of
  minuscule weights.
* `RootPairing.Base.rootSpan_eq_weightLattice_of_hasCartanType_E8`,
  `RootPairing.Base.eq_zero_of_isMinusculeWeight_of_hasCartanType_E8`,
  `RootPairing.Base.exists_not_sum_isMinusculeWeight_of_hasCartanType_E8`,
  `RootPairing.Base.exists_not_sum_isMinusculeWeight_of_classifiedDynkinType_E8`,
  `TauCeti.DynkinType.eq_zero_of_isMinusculeWeight_rationalRootSystem_E8`,
  `TauCeti.DynkinType.not_exists_list_isMinusculeWeight_sum_eq_E8`: sharpness of excluding `E₈`.

## Source correspondence

* -> `RootPairing.Base.exists_list_isMinusculeWeight_sum_eq`,
  `RootPairing.Base.exists_list_isMinusculeWeight_sum_eq_of_hasCartanType`,
  `TauCeti.DynkinType.exists_list_isMinusculeWeight_sum_eq_simplyConnectedRootDatum`
* ->
  `RootPairing.Base.eq_zero_of_isMinusculeWeight_of_hasCartanType_E8`,
  `RootPairing.Base.exists_not_sum_isMinusculeWeight_of_hasCartanType_E8`,
  `RootPairing.Base.exists_not_sum_isMinusculeWeight_of_classifiedDynkinType_E8`,
  `TauCeti.DynkinType.eq_zero_of_isMinusculeWeight_rationalRootSystem_E8`,
  `TauCeti.DynkinType.not_exists_list_isMinusculeWeight_sum_eq_E8`

## References

* Cristian Lenart, Satoshi Naito, Daniel Orr, Daisuke Sagaki, *Inverse $K$-Chevalley formulas
  for semi-infinite flag manifolds, II: arbitrary weights in ADE type*, arXiv:2111.00628 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Module Submodule TensorProduct

namespace RootPairing

/-! ### General Criteria, Additive Generation, and Equivalence Transport -/

section AdditiveGeneration

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

private lemma exists_list_isMinusculeWeight_sum_eq_neg {x : M}
    (hx : ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = x) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = -x := by
  obtain ⟨L, hL, rfl⟩ := hx
  refine ⟨L.map (-·), fun ν hν ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hν
    exact ⟨Submodule.neg_mem _ (hL μ hμ).1, (hL μ hμ).2.neg⟩
  · clear hL
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, ih, neg_add, add_comm]

private lemma exists_list_isMinusculeWeight_sum_eq_nsmul {x : M}
    (hx : ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = x)
    (n : ℕ) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = n • x := by
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Lx, hLx, hsumx⟩ := hx
    obtain ⟨Ln, hLn, hsumn⟩ := ih
    refine ⟨Ln ++ Lx, fun ν hν ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hν with h | h
      · exact hLn ν h
      · exact hLx ν h
    · rw [List.sum_append, hsumn, hsumx, succ_nsmul]

/-- If `S ⊆ M` consists of minuscule weights of a root pairing `P`, then every element `lam` in the
`ℤ`-span of `S` can be written as the sum of a finite list of minuscule weights in
`P.weightLattice`. -/
theorem exists_list_isMinusculeWeight_sum_eq_of_mem_span {S : Set M}
    (hS : ∀ x ∈ S, P.IsMinusculeWeight x) {lam : M} (hlam : lam ∈ Submodule.span ℤ S) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = lam := by
  refine Submodule.span_induction (p := fun x _ ↦
      ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = x)
    (fun x hx ↦ ⟨[x], fun ν hν ↦ by
      rw [List.mem_singleton.mp hν]
      exact ⟨(hS x hx).mem_weightLattice, hS x hx⟩, by simp⟩)
    ⟨[], by simp, by simp⟩
    (fun x y _ _ ⟨Lx, hLx, hx⟩ ⟨Ly, hLy, hy⟩ ↦ ⟨Lx ++ Ly, fun ν hν ↦ by
      rcases List.mem_append.mp hν with h | h
      · exact hLx ν h
      · exact hLy ν h, by rw [List.sum_append, hx, hy]⟩)
    (fun c x _ hx ↦ by
      cases c with
      | ofNat n =>
        simpa using P.exists_list_isMinusculeWeight_sum_eq_nsmul hx n
      | negSucc n =>
        simpa [negSucc_zsmul] using
          P.exists_list_isMinusculeWeight_sum_eq_neg
            (P.exists_list_isMinusculeWeight_sum_eq_nsmul hx (n + 1)))
    hlam

end AdditiveGeneration

section SimpleReflectionCriterion

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- **Simple-reflection criterion for minuscule weights**: on a finite reduced crystallographic root
pairing over an integral domain of characteristic zero, if a subset `S ⊆ M` is closed under all
simple reflections of a base `b` and every `x ∈ S` pairs with every simple coroot to an integer of
absolute value at most `1`, then every element of `S` is minuscule. -/
theorem Base.isMinusculeWeight_of_mem_invariant_of_forall_mem_support {S : Set M}
    (hrefl : ∀ j ∈ b.support, ∀ x ∈ S, P.reflection j x ∈ S)
    (hsimple : ∀ x ∈ S, ∀ i ∈ b.support, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' i x = z)
    {x : M} (hx : x ∈ S) : P.IsMinusculeWeight x := by
  rw [isMinusculeWeight_iff]
  intro k
  have hall : ∀ y ∈ S, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' k y = z := by
    refine b.induction_simple_reflect k (p := fun i ↦ ∀ y ∈ S, ∃ z : ℤ, |z| ≤ 1 ∧ P.coroot' i y = z)
      (fun i hi y hy ↦ hsimple y hy i hi) (fun i j hi hj y hy ↦ ?_)
    rw [← P.coroot'_reflection]
    exact hi (P.reflection j y) (hrefl j hj y hy)
  exact hall x hx

end SimpleReflectionCriterion

namespace Equiv

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {P₂ : RootPairing ι₂ R M₂ N₂}

/-- A root-pairing equivalence preserves and reflects membership in the weight lattice. -/
theorem weightEquiv_mem_weightLattice_iff (e : P.Equiv P₂) {x : M} :
    e.weightEquiv x ∈ P₂.weightLattice ↔ x ∈ P.weightLattice := by
  simp only [mem_weightLattice]
  constructor
  · intro h i
    rw [← e.coroot'_weightEquiv i x]
    exact h (e.indexEquiv i)
  · intro h j
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    rw [e.coroot'_weightEquiv]
    exact h i

/-- A root-pairing equivalence preserves and reflects minuscule weights. -/
theorem isMinusculeWeight_weightEquiv_iff (e : P.Equiv P₂) {x : M} :
    P₂.IsMinusculeWeight (e.weightEquiv x) ↔ P.IsMinusculeWeight x := by
  simp only [isMinusculeWeight_iff]
  constructor
  · intro h i
    rw [← e.coroot'_weightEquiv i x]
    exact h (e.indexEquiv i)
  · intro h j
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    rw [e.coroot'_weightEquiv]
    exact h i

end Equiv

end RootPairing

/-! ### Minuscule Weights and Additive Generation on Simply Connected ADE Root Data -/

namespace TauCeti.DynkinType

/-- Every fundamental weight `Pi.single k 1` of the pinned simply connected type-`Aₙ` root datum is
minuscule. -/
theorem isMinusculeWeight_single_typeA (n : ℕ) (k : Fin n) :
    (typeASimplyConnectedRootDatum n).IsMinusculeWeight (Pi.single k 1) := by
  rw [RootPairing.isMinusculeWeight_iff]
  intro i
  refine ⟨(typeASimplyConnectedRootDatum n).coroot i k, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (typeAIndexEquiv n).surjective i
    rw [← hp, coroot_typeAIndexEquiv]
    split_ifs <;> norm_num
  · rw [LinearMap.flip_apply, toLinearMap_typeASimplyConnectedRootDatum, single_dotProduct, one_mul,
      Int.cast_id]

/-- Every spinor weight `typeDSpinWeight s` of the pinned simply connected type-`Dₙ` (`n ≥ 4`) root
datum is minuscule. -/
theorem isMinusculeWeight_typeDSpinWeight {n : ℕ} (hn : 4 ≤ n) (s : Finset (Fin n)) :
    (typeDSimplyConnectedRootDatum n hn).IsMinusculeWeight (typeDSpinWeight s) := by
  refine (typeDSimplyConnectedBase n hn).isMinusculeWeight_of_mem_invariant_of_forall_mem_support
    (S := Set.range (typeDSpinWeight (n := n))) ?_ ?_ ⟨s, rfl⟩
  · rintro j hj _ ⟨u, rfl⟩
    let k : Fin n := ⟨j, (mem_typeDSimplyConnectedBase_support hn).mp hj⟩
    have hj_eq : j = typeDSimpleIndex n hn k := Fin.ext (by simp [k, typeDSimpleIndex_val])
    rw [hj_eq, typeDSimplyConnectedRootDatum_reflection_typeDSpinWeight hn]
    exact ⟨typeDSpinReflection k u, rfl⟩
  · rintro _ ⟨u, rfl⟩ i hi
    let k : Fin n := ⟨i, (mem_typeDSimplyConnectedBase_support hn).mp hi⟩
    have hi_eq : i = typeDSimpleIndex n hn k := Fin.ext (by simp [k, typeDSimpleIndex_val])
    refine ⟨typeDSpinWeight u k, ?_, ?_⟩
    · rcases typeDSpinWeight_apply_eq_neg_one_or_eq_zero_or_eq_one u k with h | h | h <;>
        rw [h] <;> norm_num
    · rw [hi_eq, LinearMap.flip_apply, toLinearMap_typeDSimplyConnectedRootDatum,
        coroot_typeDSimpleIndex hn, dotProduct_single, mul_one, Int.cast_id]

/-- Every weight in the `27`-element table `e6MinusculeWeight` of the pinned simply connected
type-`E₆` root datum is minuscule. -/
theorem isMinusculeWeight_e6MinusculeWeight (a : Fin 27) :
    e6SimplyConnectedRootDatum.IsMinusculeWeight (e6MinusculeWeight a) := by
  refine e6SimplyConnectedBase.isMinusculeWeight_of_mem_invariant_of_forall_mem_support
    (S := Set.range e6MinusculeWeight) ?_ ?_ ⟨a, rfl⟩
  · rintro j hj _ ⟨b, rfl⟩
    let k : Fin 6 := ⟨j, mem_e6SimplyConnectedBase_support.mp hj⟩
    have hj_eq : j = e6SimpleIndex k := Fin.ext (by simp [k])
    rw [hj_eq, e6SimplyConnectedRootDatum_reflection_e6MinusculeWeight]
    exact ⟨e6MinusculeReflection k b, rfl⟩
  · rintro _ ⟨b, rfl⟩ i hi
    let k : Fin 6 := ⟨i, mem_e6SimplyConnectedBase_support.mp hi⟩
    have hi_eq : i = e6SimpleIndex k := Fin.ext (by simp [k])
    refine ⟨e6MinusculeWeight b k, ?_, ?_⟩
    · rcases e6MinusculeWeight_apply_eq_neg_one_or_eq_zero_or_eq_one b k with h | h | h <;>
        rw [h] <;> norm_num
    · rw [hi_eq, LinearMap.flip_apply, e6SimplyConnectedRootDatum_toLinearMap,
        e6SimplyConnectedRootDatum_coroot, coroot_e6SimpleIndex, dotProduct_single, mul_one,
        Int.cast_id]

/-- Every weight in the `56`-element table `e7MinusculeWeight` of the pinned simply connected
type-`E₇` root datum is minuscule. -/
theorem isMinusculeWeight_e7MinusculeWeight (a : Fin 56) :
    e7SimplyConnectedRootDatum.IsMinusculeWeight (e7MinusculeWeight a) := by
  refine e7SimplyConnectedBase.isMinusculeWeight_of_mem_invariant_of_forall_mem_support
    (S := Set.range e7MinusculeWeight) ?_ ?_ ⟨a, rfl⟩
  · rintro j hj _ ⟨b, rfl⟩
    let k : Fin 7 := ⟨j, mem_support_e7SimplyConnectedBase.mp hj⟩
    have hj_eq : j = e7SimpleIndex k := Fin.ext (by simp [k])
    rw [hj_eq, e7SimplyConnectedRootDatum_reflection_e7MinusculeWeight]
    exact ⟨e7MinusculeReflection k b, rfl⟩
  · rintro _ ⟨b, rfl⟩ i hi
    let k : Fin 7 := ⟨i, mem_support_e7SimplyConnectedBase.mp hi⟩
    have hi_eq : i = e7SimpleIndex k := Fin.ext (by simp [k])
    refine ⟨e7MinusculeWeight b k, ?_, ?_⟩
    · rcases e7MinusculeWeight_apply_eq_neg_one_or_eq_zero_or_eq_one b k with h | h | h <;>
        rw [h] <;> norm_num
    · rw [hi_eq, LinearMap.flip_apply, e7SimplyConnectedRootDatum_toLinearMap_apply,
        e7SimplyConnectedRootDatum_coroot, coroot_e7SimpleIndex, dotProduct_single, mul_one,
        Int.cast_id]

/-- For every valid simply-laced Dynkin type `t ≠ E8`, every character `lam : Fin t.rank → ℤ` of
the pinned simply connected root datum `t.simplyConnectedRootDatum ht` is a finite sum of minuscule
weights. -/
theorem exists_list_isMinusculeWeight_sum_eq_simplyConnectedRootDatum
    (t : DynkinType) (ht : t.Valid) (hsl : t.IsSimplyLaced) (hne : t ≠ .E8)
    (lam : Fin t.rank → ℤ) :
    ∃ L : List (Fin t.rank → ℤ),
      (∀ ν ∈ L, ν ∈ (t.simplyConnectedRootDatum ht).weightLattice ∧
        (t.simplyConnectedRootDatum ht).IsMinusculeWeight ν) ∧ L.sum = lam := by
  cases t with
  | A n =>
    change Fin n → ℤ at lam
    rw [simplyConnectedRootDatum_A]
    refine (typeASimplyConnectedRootDatum n).exists_list_isMinusculeWeight_sum_eq_of_mem_span
      (S := Set.range fun k : Fin n ↦ (Pi.single k 1 : Fin n → ℤ))
      (by rintro _ ⟨k, rfl⟩; exact isMinusculeWeight_single_typeA n k) ?_
    have hfn : (fun k : Fin n ↦ (Pi.single k 1 : Fin n → ℤ)) = ⇑(Pi.basisFun ℤ (Fin n)) :=
      funext fun k ↦ (Pi.basisFun_apply ℤ (Fin n) k).symm
    rw [hfn, (Pi.basisFun ℤ (Fin n)).span_eq]
    exact Submodule.mem_top
  | D n =>
    change Fin n → ℤ at lam
    rw [simplyConnectedRootDatum_D]
    refine RootPairing.exists_list_isMinusculeWeight_sum_eq_of_mem_span
      (typeDSimplyConnectedRootDatum n (valid_D.mp ht))
      (S := Set.range (typeDSpinWeight (n := n)))
      (by rintro _ ⟨s, rfl⟩; exact isMinusculeWeight_typeDSpinWeight (valid_D.mp ht) s) ?_
    rw [span_range_typeDSpinWeight_eq_top n]
    exact Submodule.mem_top
  | E6 =>
    change Fin 6 → ℤ at lam
    rw [simplyConnectedRootDatum_E6]
    refine e6SimplyConnectedRootDatum.exists_list_isMinusculeWeight_sum_eq_of_mem_span
      (S := Set.range e6MinusculeWeight)
      (by rintro _ ⟨a, rfl⟩; exact isMinusculeWeight_e6MinusculeWeight a) ?_
    rw [span_range_e6MinusculeWeight_eq_top]
    exact Submodule.mem_top
  | E7 =>
    change Fin 7 → ℤ at lam
    rw [simplyConnectedRootDatum_E7]
    refine e7SimplyConnectedRootDatum.exists_list_isMinusculeWeight_sum_eq_of_mem_span
      (S := Set.range e7MinusculeWeight)
      (by rintro _ ⟨a, rfl⟩; exact isMinusculeWeight_e7MinusculeWeight a) ?_
    rw [span_range_e7MinusculeWeight_eq_top]
    exact Submodule.mem_top
  | E8 => exact absurd rfl hne
  | B n => exact absurd hsl (not_isSimplyLaced_B n)
  | C n => exact absurd hsl (not_isSimplyLaced_C n)
  | F4 => exact absurd hsl not_isSimplyLaced_F4
  | G2 => exact absurd hsl not_isSimplyLaced_G2

end TauCeti.DynkinType

/-! ### Base-Change Transport and the Simply-Laced Stem Theorem -/

namespace RootPairing.Base

section StemTheorem

private theorem isRootSystem_rootPairingBaseChange_simplyConnected
    (K : Type*) [Field K] [CharZero K] (t : TauCeti.DynkinType) (ht : t.Valid) :
    (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
      (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)).IsRootSystem := by
  let Q := TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
    (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)
  let bQ := TauCeti.rootPairingBaseChangeBase K (t.simplyConnectedRootDatum ht)
    (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)
    (t.simplyConnectedBase ht)
  refine ⟨?_, TauCeti.span_range_coroot_rootPairingBaseChange_eq_top K _ _
    (TauCeti.DynkinType.span_coroot_simplyConnectedRootDatum t ht)⟩
  have hli : LinearIndependent K fun i : (bQ.support : Finset _) ↦ Q.root i := bQ.linearIndepOn_root
  have hcard : Fintype.card (bQ.support : Finset _) = Module.finrank K (Fin t.rank → K) := by
    rw [Fintype.card_coe, Module.finrank_fin_fun, TauCeti.support_rootPairingBaseChangeBase]
    exact TauCeti.DynkinType.card_support_simplyConnectedBase t ht
  refine top_le_iff.mp ?_
  rw [← hli.span_eq_top_of_card_eq_finrank' hcard]
  exact Submodule.span_mono (by rintro - ⟨i, rfl⟩; exact Set.mem_range_self (i : Fin t.numRoots))

private theorem hasCartanType_rootPairingBaseChange_simplyConnected
    (K : Type*) [Field K] [CharZero K] (t : TauCeti.DynkinType) (ht : t.Valid) :
    TauCeti.HasCartanType
      (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
        (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht))
      (TauCeti.rootPairingBaseChangeBase K (t.simplyConnectedRootDatum ht)
        (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)
        (t.simplyConnectedBase ht))
      t := by
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff _ _).1
    (TauCeti.DynkinType.hasCartanType_simplyConnectedRootDatum t ht)
  refine (TauCeti.hasCartanType_iff _ _).2
    ⟨(TauCeti.supportEquivRootPairingBaseChangeBase K _ _ _).trans e, fun i j ↦ ?_⟩
  exact (TauCeti.cartanMatrix_rootPairingBaseChangeBase K _ _ _ i j).trans (he _ _)

private theorem exists_list_isMinusculeWeight_sum_eq_baseChange_simplyConnected
    (K : Type*) [Field K] [CharZero K] (t : TauCeti.DynkinType) (ht : t.Valid)
    (hsl : t.IsSimplyLaced) (hne : t ≠ .E8) {lam : Fin t.rank → K}
    (hlam : lam ∈ (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
      (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)).weightLattice) :
    ∃ L : List (Fin t.rank → K),
      (∀ ν ∈ L, ν ∈ (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
          (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply
            t ht)).weightLattice ∧
        (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
          (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply
            t ht)).IsMinusculeWeight ν) ∧
      L.sum = lam := by
  let Q₀ := t.simplyConnectedRootDatum ht
  let hQ₀ := TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht
  let Q := TauCeti.rootPairingBaseChange K Q₀ hQ₀
  have hcoord : ∀ i : Fin t.rank, ∃ z : ℤ, lam i = (z : K) := fun i ↦ by
    obtain ⟨z, hz⟩ := Q.mem_weightLattice.1 hlam (t.simpleIndex ht i)
    refine ⟨z, ?_⟩
    have hcor : Q.coroot' (t.simpleIndex ht i) lam = lam i := by
      rw [LinearMap.flip_apply, TauCeti.toLinearMap_rootPairingBaseChange,
        TauCeti.coroot_rootPairingBaseChange, TauCeti.DynkinType.coroot_simpleIndex]
      have hsingle : Pi.algebraMap (Fin t.rank) ℤ K (Pi.single i 1) = Pi.single i (1 : K) := by
        ext j
        rw [TauCeti.piAlgebraMap_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [hsingle, dotProduct_single, mul_one]
    exact hcor.symm.trans hz
  choose x hx using hcoord
  obtain ⟨L₀, hL₀, hsum₀⟩ :=
    TauCeti.DynkinType.exists_list_isMinusculeWeight_sum_eq_simplyConnectedRootDatum
      t ht hsl hne x
  let j : (Fin t.rank → ℤ) →ₗ[ℤ] (Fin t.rank → K) := Pi.algebraMap (Fin t.rank) ℤ K
  have hj_min : ∀ ν : Fin t.rank → ℤ, Q₀.IsMinusculeWeight ν → Q.IsMinusculeWeight (j ν) := by
    intro ν hν
    rw [isMinusculeWeight_iff]
    intro k
    obtain ⟨z, hz1, hz⟩ := Q₀.isMinusculeWeight_iff.mp hν k
    refine ⟨z, hz1, ?_⟩
    have h1 : Q.coroot' k (j ν) = ((Q₀.coroot' k ν : ℤ) : K) := by
      rw [LinearMap.flip_apply, TauCeti.toLinearMap_rootPairingBaseChange,
        TauCeti.coroot_rootPairingBaseChange, LinearMap.flip_apply, hQ₀]
      simp [j, Pi.algebraMap, dotProduct]
    rw [h1, hz, Int.cast_id]
  refine ⟨L₀.map j, fun ν hν ↦ ?_, ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hν
    have hmin := hj_min μ (hL₀ μ hμ).2
    exact ⟨hmin.mem_weightLattice, hmin⟩
  · have hmap_sum : (L₀.map j).sum = j L₀.sum := (map_list_sum j.toAddMonoidHom L₀).symm
    rw [hmap_sum, hsum₀]
    funext i
    rw [TauCeti.piAlgebraMap_apply, eq_intCast]
    exact (hx i).symm

private noncomputable def baseChangeBase
    {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
    [Module.Flat R S] [Module.Free R N] [Module.Finite R N] (b : P.Base) :
    (P.baseChange S).Base where
  support := b.support
  linearIndepOn_root := by
    change LinearIndependent S fun x : b.support ↦ (P.baseChange S).root x
    simp_rw [P.baseChange_root S]
    exact Module.Flat.linearIndependent_one_tmul (S := S) b.linearIndepOn_root
  linearIndepOn_coroot := by
    change LinearIndependent S fun x : b.support ↦ (P.baseChange S).coroot x
    simp_rw [P.baseChange_coroot S]
    exact Module.Flat.linearIndependent_one_tmul (S := S) b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    have hcomp : ⇑(TensorProduct.mk R S M 1).toAddMonoidHom ∘ ⇑P.root = ⇑(P.baseChange S).root :=
      funext fun j ↦ (P.baseChange_root S j).symm
    have hmap : ∀ {x : M}, x ∈ AddSubmonoid.closure (P.root '' b.support) →
        (1 : S) ⊗ₜ[R] x ∈ AddSubmonoid.closure ((P.baseChange S).root '' b.support) := by
      intro x hx
      have h := AddSubmonoid.mem_map_of_mem (TensorProduct.mk R S M 1).toAddMonoidHom hx
      rw [AddMonoidHom.map_mclosure, ← Set.image_comp, hcomp] at h
      exact h
    rw [P.baseChange_root S i]
    rcases b.root_mem_or_neg_mem i with h | h
    · exact Or.inl (hmap h)
    · exact Or.inr (by simpa [tmul_neg] using hmap h)
  coroot_mem_or_neg_mem i := by
    have hcomp : ⇑(TensorProduct.mk R S N 1).toAddMonoidHom ∘ ⇑P.coroot =
        ⇑(P.baseChange S).coroot := funext fun j ↦ (P.baseChange_coroot S j).symm
    have hmap : ∀ {y : N}, y ∈ AddSubmonoid.closure (P.coroot '' b.support) →
        (1 : S) ⊗ₜ[R] y ∈ AddSubmonoid.closure ((P.baseChange S).coroot '' b.support) := by
      intro y hy
      have h := AddSubmonoid.mem_map_of_mem (TensorProduct.mk R S N 1).toAddMonoidHom hy
      rw [AddMonoidHom.map_mclosure, ← Set.image_comp, hcomp] at h
      exact h
    rw [P.baseChange_coroot S i]
    rcases b.coroot_mem_or_neg_mem i with h | h
    · exact Or.inl (hmap h)
    · exact Or.inr (by simpa [tmul_neg] using hmap h)

private theorem baseChange_coroot'_tmul
    {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
    [Module.Free R N] [Module.Finite R N] (i : ι) (x : M) :
    (P.baseChange S).coroot' i ((1 : S) ⊗ₜ[R] x) = algebraMap R S (P.coroot' i x) := by
  rw [LinearMap.flip_apply, LinearMap.flip_apply, P.baseChange_toLinearMap S,
    P.baseChange_coroot S, LinearMap.baseChangePairing_tmul_tmul, one_mul, one_mul]

private theorem exists_list_isMinusculeWeight_sum_eq_via_field
    {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (K : Type*) [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K] [Module.Flat R K]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid) (hsl : t.IsSimplyLaced) (hne : t ≠ .E8)
    (hcart : TauCeti.HasCartanType P b t) {lam : M} (hlam : lam ∈ P.weightLattice) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = lam := by
  classical
  have : Module.Free R N := Module.Free.of_basis b.flip.toWeightBasis
  have : Module.Finite R N := Module.Finite.of_basis b.flip.toWeightBasis
  have : (P.baseChange K).IsReduced := P.isReduced_baseChange_of_charZero K
  let bK : (P.baseChange K).Base := baseChangeBase K b
  have : (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
      (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)).IsRootSystem :=
    isRootSystem_rootPairingBaseChange_simplyConnected K t ht
  have : (TauCeti.rootPairingBaseChange K (t.simplyConnectedRootDatum ht)
      (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)).IsReduced := by
    have := TauCeti.DynkinType.isReduced_simplyConnectedRootDatum t ht
    exact TauCeti.isReduced_rootPairingBaseChange K _ _
  have hcartK : TauCeti.HasCartanType (P.baseChange K) bK t := by
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp hcart
    refine (TauCeti.hasCartanType_iff bK t).mpr ⟨e, fun i j ↦ ?_⟩
    have hEq : bK.cartanMatrix i j = b.cartanMatrix i j := by
      change (P.baseChange K).pairingIn ℤ (i : ι) (j : ι) = P.pairingIn ℤ (i : ι) (j : ι)
      exact P.baseChange_pairingIn K ℤ i j
    exact hEq.trans (he i j)
  obtain ⟨E⟩ := TauCeti.nonempty_equiv_of_hasCartanType bK
    (TauCeti.rootPairingBaseChangeBase K (t.simplyConnectedRootDatum ht)
      (TauCeti.DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply t ht)
      (t.simplyConnectedBase ht))
    t hcartK (hasCartanType_rootPairingBaseChange_simplyConnected K t ht)
  have hlamK : (1 : K) ⊗ₜ[R] lam ∈ (P.baseChange K).weightLattice := by
    rw [mem_weightLattice]
    intro i
    obtain ⟨z, hz⟩ := P.mem_weightLattice.1 hlam i
    refine ⟨z, ?_⟩
    rw [baseChange_coroot'_tmul, hz, map_intCast]
  obtain ⟨LQ, hLQ, hsumQ⟩ := exists_list_isMinusculeWeight_sum_eq_baseChange_simplyConnected
    K t ht hsl hne (E.weightEquiv_mem_weightLattice_iff.mpr hlamK)
  let LK : List (K ⊗[R] M) := LQ.map E.weightEquiv.symm
  have hLK : ∀ y ∈ LK, y ∈ (P.baseChange K).weightLattice ∧
      (P.baseChange K).IsMinusculeWeight y := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    refine ⟨?_, ?_⟩
    · rw [← E.weightEquiv_mem_weightLattice_iff, LinearEquiv.apply_symm_apply]
      exact (hLQ q hq).1
    · rw [← E.isMinusculeWeight_weightEquiv_iff, LinearEquiv.apply_symm_apply]
      exact (hLQ q hq).2
  have hsumK : LK.sum = (1 : K) ⊗ₜ[R] lam := by
    have hmap : LK.sum = E.weightEquiv.symm LQ.sum :=
      (map_list_sum E.weightEquiv.symm.toAddMonoidHom LQ).symm
    rw [hmap, hsumQ, LinearEquiv.symm_apply_apply]
  have hlift : ∀ y : K ⊗[R] M, (P.baseChange K).IsMinusculeWeight y →
      ∃ x : M, (1 : K) ⊗ₜ[R] x = y ∧ P.IsMinusculeWeight x := by
    intro y hy
    choose c hc using fun i : b.support ↦
      (P.baseChange K).mem_weightLattice.1 hy.mem_weightLattice i
    let x : M := ∑ i : b.support, c i • b.fundamentalWeightBasis i
    have hx_eq : (1 : K) ⊗ₜ[R] x = y := by
      refine bK.fundamentalWeightBasis.ext_elem fun i ↦ ?_
      let i' : b.support := i
      rw [bK.fundamentalWeightBasis_repr, bK.fundamentalWeightBasis_repr, baseChange_coroot'_tmul]
      have hx_cor : P.coroot' i' x = (c i' : R) := by
        simp only [x, map_sum, map_zsmul]
        rw [Finset.sum_eq_single i']
        · have h1 : P.coroot' i' (b.fundamentalWeightBasis i') = 1 := by
            simp [LinearMap.flip_apply]
          rw [h1, zsmul_eq_mul, mul_one]
        · intro j _ hji
          have h0 : P.coroot' i' (b.fundamentalWeightBasis j) = 0 := by
            simp [LinearMap.flip_apply, hji]
          rw [h0, smul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i') hi
      change algebraMap R K (P.coroot' i' x) = (P.baseChange K).coroot' i' y
      rw [hx_cor, map_intCast, ← hc i']
    refine ⟨x, hx_eq, ?_⟩
    rw [isMinusculeWeight_iff]
    intro k
    obtain ⟨z, hz1, hz⟩ := (P.baseChange K).isMinusculeWeight_iff.mp hy k
    refine ⟨z, hz1, FaithfulSMul.algebraMap_injective R K ?_⟩
    rw [← baseChange_coroot'_tmul K k x, hx_eq, hz, map_intCast]
  have hlist : ∀ L' : List (K ⊗[R] M),
      (∀ y ∈ L', (P.baseChange K).IsMinusculeWeight y) →
      ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧
        L.map (fun x : M ↦ (1 : K) ⊗ₜ[R] x) = L' := by
    intro L'
    induction L' with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons y ys ih =>
      intro hys
      obtain ⟨x, hx_eq, hx_min⟩ := hlift y (hys y (List.mem_cons_self ..))
      obtain ⟨xs, hxs, hxs_map⟩ := ih fun z hz ↦ hys z (List.mem_cons_of_mem y hz)
      refine ⟨x :: xs, fun ν hν ↦ ?_, by simp [hx_eq, hxs_map]⟩
      rcases List.mem_cons.mp hν with rfl | hmem
      · exact ⟨hx_min.mem_weightLattice, hx_min⟩
      · exact hxs ν hmem
  obtain ⟨L, hL, hL_map⟩ := hlist LK (fun y hy ↦ (hLK y hy).2)
  refine ⟨L, hL, ?_⟩
  have hinj : Function.Injective (TensorProduct.mk R K M 1) :=
    P.toLinearMap.tensorProduct_mk_injective_of_injective K
      (LinearMap.IsPerfPair.bijective_left _).injective
  apply hinj
  change (1 : K) ⊗ₜ[R] L.sum = (1 : K) ⊗ₜ[R] lam
  rw [← hsumK, ← hL_map]
  exact (map_list_sum (TensorProduct.mk R K M 1).toAddMonoidHom L)

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- **Simply-laced minuscule generation by Cartan type**: for a finite reduced crystallographic root
system `P` over an integral domain `R` of characteristic zero carrying a base `b` of valid
simply-laced Cartan type `t ≠ E8`, every weight `lam ∈ P.weightLattice` is a finite sum of minuscule
weights of `P`. -/
theorem exists_list_isMinusculeWeight_sum_eq_of_hasCartanType (b : P.Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (hsl : t.IsSimplyLaced) (hne : t ≠ .E8)
    (hcart : TauCeti.HasCartanType P b t) {lam : M} (hlam : lam ∈ P.weightLattice) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = lam := by
  have : CharZero (FractionRing R) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := R)
      (FaithfulSMul.algebraMap_injective R (FractionRing R) (by simpa using h))⟩
  exact exists_list_isMinusculeWeight_sum_eq_via_field (FractionRing R) b ht hsl hne hcart hlam

/-- **Simply-laced minuscule-weight generation (`thm:minuscule-stem-ade`)**: for any finite reduced
crystallographic irreducible root system `P` over an integral domain `R` of characteristic zero
with base `b`, if its Cartan-Killing type `TauCeti.classifiedDynkinType b` is simply laced and not
`E₈`, then every weight `lam ∈ P.weightLattice` is a finite sum of minuscule weights of `P`. -/
theorem exists_list_isMinusculeWeight_sum_eq [P.IsIrreducible] (b : P.Base)
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (hne : TauCeti.classifiedDynkinType b ≠ .E8)
    {lam : M} (hlam : lam ∈ P.weightLattice) :
    ∃ L : List M, (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) ∧ L.sum = lam :=
  b.exists_list_isMinusculeWeight_sum_eq_of_hasCartanType
    (TauCeti.valid_classifiedDynkinType b) hsl hne
    (TauCeti.hasCartanType_classifiedDynkinType b) hlam

end StemTheorem

/-! ### Sharpness of Excluding `E₈` -/

section E8Sharpness

variable {ι R M N : Type*} [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic]

/-- For any crystallographic root system over a commutative ring of characteristic zero carrying a
base of Cartan type `E₈`, the root lattice equals the weight lattice (`det C(E₈) = 1`). -/
theorem rootSpan_eq_weightLattice_of_hasCartanType_E8 (b : P.Base)
    (hE8 : TauCeti.HasCartanType P b .E8) :
    P.rootSpan ℤ = P.weightLattice := by
  classical
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b .E8).mp hE8
  let e' : b.support ≃ Fin 8 := e
  have hmat : b.cartanMatrix = (CartanMatrix.E 8).submatrix e' e' := by
    ext i j
    exact (he i j).trans (by rw [TauCeti.DynkinType.cartanMatrix_E8]; rfl)
  have hdet : b.cartanMatrix.det = 1 := by
    rw [hmat, Matrix.det_submatrix_equiv_self, CartanMatrix.E₈_det]
  have hrel : (P.rootSpan ℤ).toAddSubgroup.relIndex P.weightLattice.toAddSubgroup = 1 := by
    rw [b.relIndex_rootSpan_weightLattice, hdet]
    rfl
  have hle : P.weightLattice.toAddSubgroup ≤ (P.rootSpan ℤ).toAddSubgroup :=
    AddSubgroup.relIndex_eq_one.mp hrel
  exact le_antisymm P.rootSpan_le_weightLattice (fun x hx ↦ hle hx)

variable [IsDomain R] [Finite ι]

/-- **Triviality of minuscule weights in type `E₈`**: for any finite crystallographic root system
over an integral domain of characteristic zero carrying a base of Cartan type `E₈`, `0` is the
unique minuscule weight. -/
theorem eq_zero_of_isMinusculeWeight_of_hasCartanType_E8 (b : P.Base)
    (hE8 : TauCeti.HasCartanType P b .E8) {ν : M} (hmin : P.IsMinusculeWeight ν) :
    ν = 0 := by
  have hmem : ν ∈ P.rootSpan ℤ := by
    rw [b.rootSpan_eq_weightLattice_of_hasCartanType_E8 hE8]
    exact hmin.mem_weightLattice
  exact P.eq_zero_of_mem_rootSpan_of_isMinusculeWeight hmem hmin

/-- **Sharpness counterexample for `E₈` by Cartan type**: every finite crystallographic root system
over an integral domain of characteristic zero with a base of Cartan type `E₈` possesses a nonzero
weight `ν ∈ P.weightLattice` that cannot be expressed as a finite sum of minuscule weights. -/
theorem exists_not_sum_isMinusculeWeight_of_hasCartanType_E8 (b : P.Base)
    (hE8 : TauCeti.HasCartanType P b .E8) :
    ∃ ν ∈ P.weightLattice, ν ≠ 0 ∧
      ¬ ∃ L : List M, (∀ μ ∈ L, μ ∈ P.weightLattice ∧ P.IsMinusculeWeight μ) ∧ L.sum = ν := by
  obtain ⟨e, -⟩ := (TauCeti.hasCartanType_iff b .E8).mp hE8
  let i₀ : ι := (e.symm ⟨0, by decide⟩ : b.support)
  refine ⟨P.root i₀, P.root_mem_weightLattice i₀, P.ne_zero i₀, ?_⟩
  rintro ⟨L, hL, hsum⟩
  have hL0 : ∀ μ ∈ L, μ = 0 := fun μ hμ ↦
    b.eq_zero_of_isMinusculeWeight_of_hasCartanType_E8 hE8 (hL μ hμ).2
  have hsum0 : L.sum = 0 := List.sum_eq_zero hL0
  exact P.ne_zero i₀ (hsum.symm.trans hsum0)

/-- **Sharpness counterexample for `E₈` in the classification statement**: when a finite reduced
crystallographic irreducible root system over an integral domain of characteristic zero has
`TauCeti.classifiedDynkinType b = .E8`, its weight lattice contains a nonzero element that is not a
finite sum of minuscule weights. -/
theorem exists_not_sum_isMinusculeWeight_of_classifiedDynkinType_E8
    [P.IsReduced] [P.IsIrreducible] (b : P.Base)
    (hE8 : TauCeti.classifiedDynkinType b = .E8) :
    ∃ ν ∈ P.weightLattice, ν ≠ 0 ∧
      ¬ ∃ L : List M, (∀ μ ∈ L, μ ∈ P.weightLattice ∧ P.IsMinusculeWeight μ) ∧ L.sum = ν :=
  b.exists_not_sum_isMinusculeWeight_of_hasCartanType_E8
    (hE8 ▸ TauCeti.hasCartanType_classifiedDynkinType b)

end E8Sharpness

end RootPairing.Base

/-! ### Domain-Authentic `E₈` Sharpness Witnesses on `Fin 8 → ℚ` -/

namespace TauCeti.DynkinType

/-- In the rational `E₈` root system on `Fin 8 → ℚ`, `0` is the unique minuscule weight. -/
theorem eq_zero_of_isMinusculeWeight_rationalRootSystem_E8
    {ν : Fin 8 → ℚ} (hmin : (E8.rationalRootSystem (by decide)).IsMinusculeWeight ν) :
    ν = 0 :=
  (E8.rationalBase (by decide)).eq_zero_of_isMinusculeWeight_of_hasCartanType_E8
    (hasCartanType_rationalRootSystem E8 (by decide)) hmin

/-- In the rational `E₈` root system on `Fin 8 → ℚ`, the first simple root is a nonzero integral
weight that cannot be written as any finite sum of minuscule weights. -/
theorem not_exists_list_isMinusculeWeight_sum_eq_E8 :
    let P := E8.rationalRootSystem (by decide)
    let ν := P.root (E8.simpleIndex (by decide) ⟨0, by decide⟩)
    ν ∈ P.weightLattice ∧ ν ≠ 0 ∧
      ¬ ∃ L : List (Fin 8 → ℚ),
        (∀ μ ∈ L, μ ∈ P.weightLattice ∧ P.IsMinusculeWeight μ) ∧ L.sum = ν := by
  have ht : E8.Valid := by decide
  let P := E8.rationalRootSystem ht
  let ν := P.root (E8.simpleIndex ht ⟨0, by decide⟩)
  refine ⟨P.root_mem_weightLattice _, P.ne_zero _, ?_⟩
  rintro ⟨L, hL, hsum⟩
  have hsum0 : L.sum = 0 := List.sum_eq_zero fun μ hμ ↦
    eq_zero_of_isMinusculeWeight_rationalRootSystem_E8 (hL μ hμ).2
  exact P.ne_zero _ (hsum.symm.trans hsum0)

end TauCeti.DynkinType
