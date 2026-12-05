module

public import PaperLib.Algebra.Hyperstructure.CosetQuotient
public import PaperLib.Algebra.Hyperstructure.NAry.Operation
public import PaperLib.Algebra.Hyperstructure.NAry.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Equivalence Bridge Between `Hyperstructure.Nary` and `NAry` Operations

This module establishes a complete bidirectional interoperability bridge between the two parallel
$n$-ary hyperoperation and $n$-ary operation formalizations in `PaperLib`:
- **`Hyperstructure.Nary` (`PaperLib.Algebra.Hyperstructure.NAry.Defs` and `.Basic`)**:
  `constWith`, `pairConst`, `NaryHyperop.*`, `NaryMulop.*`, `NaryMulop.iterNmul`,
  `NaryHyperAdd`, and `NaryMul`.
- **`NAry` (`PaperLib.Algebra.Hyperstructure.NAry.Tuple` and `.Operation`)**:
  `NAryTuple.*`, `NAryOp.*`, and `NAryHyperop.*`.

It further develops the Dörnte $n$-ary group product `dornteGroupOp`, Post's coset closure theorem
`postCoset_dornteGroupOp_closed`, Dörnte's $n$-ary coset hypergroup `dornteCosetHyperop` (including
non-normal subgroups and normality collapse), and division-ring unit-coset realizations via
`KrasnerQuotient N`, accompanied by concrete non-degenerate witnesses.

## Main declarations

- **Tuple, splicing, and iteration bridges**: `constWith_zero_eq_single`, `pairConst_eq_pair`,
  `slice_eq_innerSlice`, `splice_eq_outerTuple`, `iterNmul_eq_iter`.
- **Carrier equivalences and lifting bridges**: `naryHyperopEquivNAryOpCarrier`,
  `naryHyperAddEquivFun`, `naryMulEquivFun`, `naryHyperop_equiv_nAryOp_carrier`,
  `hopSet_eq_liftSet`, `nmulSet_eq_liftSet`, `hopSet_eq_liftSet_transport_simp`,
  `liftSet_naryHyperop_eq_hopSet`, `hopAt_eq_liftSlot`, `nmulAt_eq_liftSlot`,
  `nestAt_eq_assocEval`, `hopAt_eq_liftSlot_sliceCompat`.
- **Predicate transport**: `isTotal_iff_nAryHyperop_isTotal`,
  `isComm_iff_nAryHyperop_isComm`, `isAssoc_iff_nAryHyperop_isAssoc`,
  `isQuasihypergroup_iff_isReproductive`, `isScalarNeutral_iff_nAryHyperop_isScalarId`,
  `naryMulop_isAssoc_iff_nAryOp_isAssoc`, `naryMulop_isComm_iff_nAryOp_isComm`,
  `naryMulop_isZero_iff_nAryOp_isZero`, `naryMulop_isOne_iff_nAryOp_isScalarId`,
  `naryMulop_isDistributive_iff_nAryHyperop_isDistributive`,
  `naryHyperop_singleton_isAssoc_iff`, `naryHyperop_singleton_isComm_iff`,
  `isAssoc_isComm_transport_iff`, `naryHyperop_isAssoc_isComm_iff`.
- **Dörnte--Post coset laws and division-ring realizations**: `dornteGroupOp`,
  `dornteCosetHyperop`, `mem_dornteCosetHyperop_iff`, `postCoset_dornteGroupOp_closed`,
  `isNormalUnitSubgroup_of_normal_divisionRing`,
  `krasnerQuotient_divisionRing_dornteGroupOp_isAssoc`, `krasnerCosetMulHyperop`, and witnesses
  `exists_dornteCosetHypergroup_noncomm_perm`, `exists_dornteGroupOp_divisionRing_noncomm`,
  `exists_postTernaryCoset_not_subgroup`.
-/

public section

namespace Algebra.NAryHyperringSiloInterop

open Hyperstructure.Nary

/-! ### Section 1: Tuple, Splicing, and Iteration Bridges -/

section TupleSplicingIteration

/-- `Hyperstructure.Nary.constWith n e 0 x` equals `NAryTuple.single hn x e` for `2 ≤ n`. -/
@[simp, grind =] theorem constWith_zero_eq_single {α : Type*} {n : ℕ} (hn : 2 ≤ n) (e x : α) :
    constWith n e ⟨0, by omega⟩ x = NAryTuple.single hn x e := by
  rw [constWith_def, NAryTuple.single_def]

/-- `Hyperstructure.Nary.pairConst n a b e` equals `NAryTuple.pair hn a b e` for `2 ≤ n`. -/
@[simp, grind =] theorem pairConst_eq_pair {α : Type*} {n : ℕ} (hn : 2 ≤ n) (a b e : α) :
    pairConst n a b e = NAryTuple.pair hn a b e := by
  funext k
  rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1) with h0 | h1 | h2
  · rw [show k = ⟨0, by omega⟩ from Fin.ext h0, pairConst_apply, NAryTuple.pair_zero]; simp
  · rw [show k = ⟨1, by omega⟩ from Fin.ext h1, pairConst_apply, NAryTuple.pair_one]; simp
  · rw [pairConst_apply, NAryTuple.pair_of_two_le hn a b e h2]
    simp [show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega]

/-- Arithmetic index-length identity `n + (n - 1) = 2 * n - 1` whenever `Fin n` is inhabited. -/
lemma fin_n_add_pred_eq {n : ℕ} (k : Fin n) : n + (n - 1) = 2 * n - 1 := by
  have hk := k.isLt; omega

/-- `NaryHyperop.slice n k v` matches `NAryTuple.innerSlice` along `2 * n - 1 = n + (n - 1)`. -/
theorem slice_eq_innerSlice {H : Type*} {n : ℕ} (k : Fin n) (v : Fin (n + (n - 1)) → H) :
    NaryHyperop.slice n k v =
      NAryTuple.innerSlice (v ∘ Fin.cast (fin_n_add_pred_eq k).symm) k := by
  funext t; simp [NaryHyperop.slice_apply, NAryTuple.innerSlice_apply]

/-- Reverse-cast form of `slice_eq_innerSlice` starting from `x : Fin (2 * n - 1) → H`. -/
theorem slice_cast_eq_innerSlice {H : Type*} {n : ℕ} (k : Fin n) (x : Fin (2 * n - 1) → H) :
    NaryHyperop.slice n k (x ∘ Fin.cast (fin_n_add_pred_eq k)) = NAryTuple.innerSlice x k := by
  funext t; simp [NaryHyperop.slice_apply, NAryTuple.innerSlice_apply]

/-- `NaryHyperop.splice n k v y` matches `NAryTuple.outerTuple` along `2 * n - 1 = n + (n - 1)`. -/
theorem splice_eq_outerTuple {H : Type*} {n : ℕ} (k : Fin n) (v : Fin (n + (n - 1)) → H)
    (y : H) :
    NaryHyperop.splice n k v y =
      NAryTuple.outerTuple (v ∘ Fin.cast (fin_n_add_pred_eq k).symm) k y := by
  funext t
  simp only [NaryHyperop.splice_def, NAryTuple.outerTuple_def, Function.comp_apply, Fin.cast_mk]
  by_cases hlt : t.1 < k.1
  · simp [hlt]
  · by_cases heq : t.1 = k.1
    · simp [heq]
    · simp [hlt, heq, show t.1 + (n - 1) = t.1 + n - 1 by omega]

/-- Reverse-cast form of `splice_eq_outerTuple` starting from `x : Fin (2 * n - 1) → H`. -/
theorem splice_cast_eq_outerTuple {H : Type*} {n : ℕ} (k : Fin n) (x : Fin (2 * n - 1) → H)
    (y : H) :
    NaryHyperop.splice n k (x ∘ Fin.cast (fin_n_add_pred_eq k)) y =
      NAryTuple.outerTuple x k y := by
  funext t
  simp only [NaryHyperop.splice_def, NAryTuple.outerTuple_def, Function.comp_apply, Fin.cast_mk]
  by_cases hlt : t.1 < k.1
  · simp [hlt]
  · by_cases heq : t.1 = k.1
    · simp [heq]
    · simp [hlt, heq, show t.1 + (n - 1) = t.1 + n - 1 by omega]

/-- Successor step equation for `NaryMulop.iterNmul`. -/
theorem iterNmul_succ {R : Type*} {n : ℕ} (nop : (Fin n → R) → R) (l : ℕ)
    (x : Fin ((l + 1) * (n - 1) + 1) → R) :
    NaryMulop.iterNmul nop (l + 1) x =
      nop (fun j : Fin n ↦
        if j.1 = 0 then NaryMulop.iterNmul nop l (fun k ↦ x ⟨k.1, by rw [Nat.succ_mul]; omega⟩)
        else x ⟨l * (n - 1) + j.1, by rw [Nat.succ_mul]; omega⟩) := by rfl

/-- Iterated composition `NaryMulop.iterNmul` agrees identically with `NAryOp.iter`. -/
@[simp, grind =] theorem iterNmul_eq_iter {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (l : ℕ) (x : Fin (l * (n - 1) + 1) → R) :
    NaryMulop.iterNmul nop l x = NAryOp.iter nop l x := by
  induction l with
  | zero => rw [NaryMulop.iterNmul_zero, NAryOp.iter_zero]; rfl
  | succ l ih =>
    rw [iterNmul_succ, NAryOp.iter_succ]
    congr 1; funext k; by_cases hk : k.1 = 0 <;> simp [hk, ih]

/-- Singleton embedding of `NAryOp.iter` agrees with `NAryHyperop.iter`. -/
theorem naryHyperop_iter_singleton {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (l : ℕ) (x : Fin (l * (n - 1) + 1) → R) :
    NAryHyperop.iter (fun v ↦ {nop v}) l x = {NAryOp.iter nop l x} := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [NAryHyperop.iter_succ, NAryOp.iter_succ, ih, Set.mem_singleton_iff,
      Set.iUnion_iUnion_eq_left]

end TupleSplicingIteration

/-! ### Section 2: Carrier Equivalences and Lifting Bridges -/

section CarrierAndLiftingBridges

/-- Bidirectional equivalence between singleton-valued $n$-ary hyperoperations and single-valued
$n$-ary operations on a carrier `R`. -/
noncomputable def naryHyperopEquivNAryOpCarrier (R : Type*) (n : ℕ) :
    { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} } ≃
      ((Fin n → R) → R) where
  toFun f x := (f.2 x).choose
  invFun g := ⟨fun x ↦ {g x}, fun x ↦ ⟨g x, rfl⟩⟩
  left_inv f := by apply Subtype.ext; funext x; exact (f.2 x).choose_spec.symm
  right_inv g := by
    funext x
    have hspec : ({g x} : Set R) = {(⟨g x, rfl⟩ : ∃ y : R, ({g x} : Set R) = {y}).choose} :=
      (⟨g x, rfl⟩ : ∃ y : R, ({g x} : Set R) = {y}).choose_spec
    exact (Set.singleton_eq_singleton_iff.mp hspec).symm

/-- Definitional characterization of `naryHyperopEquivNAryOpCarrier` on an input tuple. -/
theorem naryHyperopEquivNAryOpCarrier_def (R : Type*) (n : ℕ)
    (f : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} }) (x : Fin n → R) :
    naryHyperopEquivNAryOpCarrier R n f x = (f.2 x).choose := by rfl

/-- Singleton image characterization for the forward map of `naryHyperopEquivNAryOpCarrier`. -/
@[simp] theorem singleton_naryHyperopEquivNAryOpCarrier {R : Type*} {n : ℕ}
    (f : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} }) (x : Fin n → R) :
    ({naryHyperopEquivNAryOpCarrier R n f x} : Set R) = f.1 x :=
  (f.2 x).choose_spec.symm

/-- Membership characterization for the forward map of `naryHyperopEquivNAryOpCarrier`. -/
@[simp] theorem naryHyperopEquivNAryOpCarrier_eq_iff {R : Type*} {n : ℕ}
    (f : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} })
    (x : Fin n → R) (y : R) :
    naryHyperopEquivNAryOpCarrier R n f x = y ↔ y ∈ f.1 x := by
  rw [eq_comm, ← Set.mem_singleton_iff, singleton_naryHyperopEquivNAryOpCarrier]

/-- Unapplied equality for the inverse map of `naryHyperopEquivNAryOpCarrier`. -/
theorem naryHyperopEquivNAryOpCarrier_symm_coe (R : Type*) (n : ℕ) (g : (Fin n → R) → R) :
    ((naryHyperopEquivNAryOpCarrier R n).symm g).1 = fun x ↦ {g x} := by rfl

/-- Pointwise evaluation of the inverse map of `naryHyperopEquivNAryOpCarrier`. -/
@[simp, grind =] theorem naryHyperopEquivNAryOpCarrier_symm_apply (R : Type*) (n : ℕ)
    (g : (Fin n → R) → R) (x : Fin n → R) :
    ((naryHyperopEquivNAryOpCarrier R n).symm g).1 x = {g x} := by rfl

/-- Equivalence between `NaryHyperAdd H m` typeclass instances and `m`-ary set-valued functions. -/
def naryHyperAddEquivFun (H : Type*) (m : ℕ) :
    NaryHyperAdd H m ≃ ((Fin m → H) → Set H) where
  toFun inst := inst.hadd; invFun f := ⟨f⟩
  left_inv inst := by cases inst; rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `naryHyperAddEquivFun`. -/
@[simp, grind =] theorem naryHyperAddEquivFun_apply (H : Type*) (m : ℕ)
    (inst : NaryHyperAdd H m) (x : Fin m → H) :
    naryHyperAddEquivFun H m inst x = @NaryHyperAdd.hadd H m inst x := by rfl

/-- Pointwise evaluation of `(naryHyperAddEquivFun H m).symm`. -/
@[simp] theorem naryHyperAddEquivFun_symm_apply (H : Type*) (m : ℕ)
    (f : (Fin m → H) → Set H) (x : Fin m → H) :
    @NaryHyperAdd.hadd H m ((naryHyperAddEquivFun H m).symm f) x = f x := by rfl

/-- Equivalence between `NaryMul R n` typeclass instances and `n`-ary single-valued operations. -/
def naryMulEquivFun (R : Type*) (n : ℕ) :
    NaryMul R n ≃ ((Fin n → R) → R) where
  toFun inst := inst.nmul; invFun g := ⟨g⟩
  left_inv inst := by cases inst; rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `naryMulEquivFun`. -/
@[simp, grind =] theorem naryMulEquivFun_apply (R : Type*) (n : ℕ)
    (inst : NaryMul R n) (x : Fin n → R) :
    naryMulEquivFun R n inst x = @NaryMul.nmul R n inst x := by rfl

/-- Pointwise evaluation of `(naryMulEquivFun R n).symm`. -/
@[simp] theorem naryMulEquivFun_symm_apply (R : Type*) (n : ℕ)
    (g : (Fin n → R) → R) (x : Fin n → R) :
    @NaryMul.nmul R n ((naryMulEquivFun R n).symm g) x = g x := by rfl

/-- Setwise hyperoperation lifting coincides: `hopSet = NAryHyperop.liftSet`. -/
@[simp, grind =] theorem hopSet_eq_liftSet {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (A : Fin n → Set H) :
    NaryHyperop.hopSet hop A = NAryHyperop.liftSet hop A := by
  ext z; simp [NaryHyperop.mem_hopSet_iff, NAryHyperop.mem_liftSet_iff]

/-- Setwise operation lifting coincides: `nmulSet = NAryOp.liftSet`. -/
@[simp, grind =] theorem nmulSet_eq_liftSet {R : Type*} {n : ℕ}
    (nop : (Fin n → R) → R) (A : Fin n → Set R) :
    NaryMulop.nmulSet nop A = NAryOp.liftSet nop A := by
  ext z; simp [NaryMulop.mem_nmulSet_iff, NAryOp.mem_liftSet_iff]

/-- Transport of `NAryHyperop.liftSet` along `(naryHyperopEquivNAryOpCarrier).symm` to
`NAryOp.liftSet`. -/
@[simp, grind =] theorem liftSet_naryHyperop_transport_simp {R : Type*} {n : ℕ}
    (g : (Fin n → R) → R) (A : Fin n → Set R) :
    NAryHyperop.liftSet ((naryHyperopEquivNAryOpCarrier R n).symm g).1 A =
      NAryOp.liftSet g A := by
  ext z
  simp only [NAryHyperop.mem_liftSet_iff, naryHyperopEquivNAryOpCarrier_symm_apply,
    Set.mem_singleton_iff, NAryOp.mem_liftSet_iff]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, hzx.symm⟩, fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, hzx.symm⟩⟩

/-- Setwise lifting of the singleton embedding of `g` equals `NAryOp.liftSet g A`. -/
theorem hopSet_eq_liftSet_transport_simp {R : Type*} {n : ℕ}
    (g : (Fin n → R) → R) (A : Fin n → Set R) :
    NaryHyperop.hopSet ((naryHyperopEquivNAryOpCarrier R n).symm g).1 A =
      NAryOp.liftSet g A := by simp

/-- Setwise lifting along `naryHyperopEquivNAryOpCarrier` agrees with `NaryHyperop.hopSet`. -/
theorem liftSet_naryHyperop_eq_hopSet {R : Type*} {n : ℕ}
    (f : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} })
    (A : Fin n → Set R) :
    NAryOp.liftSet (naryHyperopEquivNAryOpCarrier R n f) A = NaryHyperop.hopSet f.1 A := by
  ext z; simp only [NAryOp.mem_liftSet_iff, hopSet_eq_liftSet, NAryHyperop.mem_liftSet_iff]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, (naryHyperopEquivNAryOpCarrier_eq_iff f x z).mp hzx⟩,
    fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, (naryHyperopEquivNAryOpCarrier_eq_iff f x z).mpr hzx⟩⟩

/-- Single-slot hyperoperation lifting coincides: `hopAt = NAryHyperop.liftSlot`. -/
@[simp, grind =] theorem hopAt_eq_liftSlot {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (x : Fin n → H) (i : Fin n) (S : Set H) :
    NaryHyperop.hopAt hop x i S = NAryHyperop.liftSlot hop i x S := by
  ext z; simp [NaryHyperop.mem_hopAt_iff, NAryHyperop.mem_liftSlot_iff]

/-- Single-slot operation lifting coincides: `nmulAt = NAryOp.liftSlot`. -/
@[simp, grind =] theorem nmulAt_eq_liftSlot {R : Type*} {n : ℕ}
    (nop : (Fin n → R) → R) (x : Fin n → R) (i : Fin n) (S : Set R) :
    NaryMulop.nmulAt nop x i S = NAryOp.liftSlot nop i x S := by
  ext z; simp [NaryMulop.mem_nmulAt_iff, NAryOp.mem_liftSlot_iff]

/-- Nested hyperoperation evaluation `NaryHyperop.nestAt` agrees with `NAryHyperop.assocEval`. -/
@[simp, grind =] theorem nestAt_eq_assocEval {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (k : Fin n) (v : Fin (n + (n - 1)) → H) :
    NaryHyperop.nestAt hop k v =
      NAryHyperop.assocEval hop (v ∘ Fin.cast (fin_n_add_pred_eq k).symm) k := by
  ext z; simp only [NaryHyperop.mem_nestAt_iff, NAryHyperop.mem_assocEval_iff,
    slice_eq_innerSlice, splice_eq_outerTuple]

/-- Reverse-cast form of `nestAt_eq_assocEval` for `x : Fin (2 * n - 1) → H`. -/
theorem nestAt_cast_eq_assocEval {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (k : Fin n) (x : Fin (2 * n - 1) → H) :
    NaryHyperop.nestAt hop k (x ∘ Fin.cast (fin_n_add_pred_eq k)) =
      NAryHyperop.assocEval hop x k := by
  ext z; simp only [NaryHyperop.mem_nestAt_iff, NAryHyperop.mem_assocEval_iff,
    slice_cast_eq_innerSlice, splice_cast_eq_outerTuple]

/-- Compatibility linking `NaryHyperop.hopAt` on `splice` and `slice` with `NAryHyperop.liftSlot`
on `outerTuple` and `innerSlice`. -/
theorem hopAt_eq_liftSlot_sliceCompat {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (k : Fin n) (v : Fin (n + (n - 1)) → H) (w : H) :
    NaryHyperop.hopAt hop (NaryHyperop.splice n k v w) k (hop (NaryHyperop.slice n k v)) =
      NAryHyperop.liftSlot hop k
        (NAryTuple.outerTuple (v ∘ Fin.cast (fin_n_add_pred_eq k).symm) k w)
        (hop (NAryTuple.innerSlice (v ∘ Fin.cast (fin_n_add_pred_eq k).symm) k)) := by
  rw [hopAt_eq_liftSlot, splice_eq_outerTuple, slice_eq_innerSlice]

/-- `NAryHyperop.assocEval` written as `NAryHyperop.liftSlot` on `outerTuple` and `innerSlice`. -/
theorem assocEval_eq_liftSlot_outerTuple {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (x : Fin (2 * n - 1) → H) (k : Fin n) (w : H) :
    NAryHyperop.assocEval hop x k =
      NAryHyperop.liftSlot hop k (NAryTuple.outerTuple x k w) (hop (NAryTuple.innerSlice x k)) := by
  ext z; simp [NAryHyperop.mem_assocEval_iff, NAryHyperop.mem_liftSlot_iff,
    NAryTuple.outerTuple_update_self]

end CarrierAndLiftingBridges

/-! ### Section 3: Predicate Transport -/

section PredicateTransport

/-- Equivalence between `NaryHyperop.IsTotal` and `NAryHyperop.IsTotal`. -/
theorem isTotal_iff_nAryHyperop_isTotal {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    NaryHyperop.IsTotal hop ↔ NAryHyperop.IsTotal hop := by
  rw [NaryHyperop.isTotal_iff, NAryHyperop.isTotal_iff]

/-- Equivalence between `NaryHyperop.IsComm` and `NAryHyperop.IsComm`. -/
theorem isComm_iff_nAryHyperop_isComm {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    NaryHyperop.IsComm hop ↔ NAryHyperop.IsComm hop := by
  rw [NaryHyperop.isComm_iff, NAryHyperop.isComm_iff]

/-- Equivalence between `NaryHyperop.IsAssoc` and `NAryHyperop.IsAssoc`. -/
theorem isAssoc_iff_nAryHyperop_isAssoc {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    NaryHyperop.IsAssoc hop ↔ NAryHyperop.IsAssoc hop := by
  rw [NaryHyperop.isAssoc_iff, NAryHyperop.isAssoc_iff]
  refine ⟨fun ha x i j ↦ ?_, fun ha i j v ↦ ?_⟩
  · rw [← nestAt_cast_eq_assocEval hop i x, ← nestAt_cast_eq_assocEval hop j x]
    exact ha i j (x ∘ Fin.cast (fin_n_add_pred_eq i))
  · rw [nestAt_eq_assocEval hop i v, nestAt_eq_assocEval hop j v]
    exact ha (v ∘ Fin.cast (fin_n_add_pred_eq i).symm) i j

/-- Equivalence between `NaryHyperop.IsQuasihypergroup` and `NAryHyperop.IsReproductive`. -/
theorem isQuasihypergroup_iff_isReproductive {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    NaryHyperop.IsQuasihypergroup hop ↔ NAryHyperop.IsReproductive hop := by
  rw [NaryHyperop.isQuasihypergroup_iff, NAryHyperop.isReproductive_iff]
  exact ⟨fun h i a b ↦ h a b i, fun h a b i ↦ h i a b⟩

/-- Equivalence between `NaryHyperop.IsHypergroup` and `NAryHyperop` hypergroup axioms. -/
theorem isHypergroup_iff_nAryHyperop {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    NaryHyperop.IsHypergroup hop ↔
      NAryHyperop.IsTotal hop ∧ NAryHyperop.IsAssoc hop ∧ NAryHyperop.IsReproductive hop := by
  simp only [NaryHyperop.isHypergroup_iff, isTotal_iff_nAryHyperop_isTotal,
    isAssoc_iff_nAryHyperop_isAssoc, isQuasihypergroup_iff_isReproductive]

/-- Equivalence between `NaryHyperop.IsScalarNeutral` and `NAryHyperop.IsScalarId`. -/
theorem isScalarNeutral_iff_nAryHyperop_isScalarId {H : Type*} {n : ℕ}
    (hop : (Fin n → H) → Set H) (e : H) :
    NaryHyperop.IsScalarNeutral hop e ↔ NAryHyperop.IsScalarId hop e := by
  rw [NaryHyperop.isScalarNeutral_iff, NAryHyperop.isScalarId_iff]; rfl

/-- Equivalence between `NaryMulop.IsAssoc` and `NAryOp.IsAssoc`. -/
theorem naryMulop_isAssoc_iff_nAryOp_isAssoc {R : Type*} {n : ℕ} (nop : (Fin n → R) → R) :
    NaryMulop.IsAssoc nop ↔ NAryOp.IsAssoc nop := by
  rw [NAryOp.isAssoc_iff]
  refine ⟨fun ha x i j ↦ ?_, fun ha i j v ↦ ?_⟩
  · simpa only [NaryMulop.nestAt_def, slice_cast_eq_innerSlice, splice_cast_eq_outerTuple] using
      ha i j (x ∘ Fin.cast (fin_n_add_pred_eq i))
  · simpa only [NaryMulop.nestAt_def, slice_eq_innerSlice, splice_eq_outerTuple] using
      ha (v ∘ Fin.cast (fin_n_add_pred_eq i).symm) i j

/-- Equivalence between `NaryMulop.IsComm` and `NAryOp.IsComm`. -/
theorem naryMulop_isComm_iff_nAryOp_isComm {R : Type*} {n : ℕ} (nop : (Fin n → R) → R) :
    NaryMulop.IsComm nop ↔ NAryOp.IsComm nop := by
  rw [NAryOp.isComm_iff]; rfl

/-- Equivalence between `NaryMulop.IsZero` and `NAryOp.IsZero`. -/
theorem naryMulop_isZero_iff_nAryOp_isZero {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (z : R) :
    NaryMulop.IsZero nop z ↔ NAryOp.IsZero nop z := by
  rw [NAryOp.isZero_iff]; exact ⟨fun hz i x ↦ hz x i, fun hz x i ↦ hz i x⟩

/-- Equivalence between `NaryMulop.IsOne` and `NAryOp.IsScalarId`. -/
theorem naryMulop_isOne_iff_nAryOp_isScalarId {R : Type*} {n : ℕ} (nop : (Fin n → R) → R)
    (e : R) :
    NaryMulop.IsOne nop e ↔ NAryOp.IsScalarId nop e := by
  rw [NAryOp.isScalarId_iff]; rfl

/-- Equivalence between `NaryMulop.IsDistributive` and `NAryHyperop.IsDistributive`. -/
theorem naryMulop_isDistributive_iff_nAryHyperop_isDistributive {R : Type*} {m n : ℕ}
    (nop : (Fin n → R) → R) (hop : (Fin m → R) → Set R) :
    NaryMulop.IsDistributive nop hop ↔ NAryHyperop.IsDistributive hop nop := by
  rw [NAryHyperop.isDistributive_iff]; exact ⟨fun hd i a x ↦ hd a i x, fun hd a i x ↦ hd i a x⟩

/-- Associativity of the singleton embedding of `g` in `NaryHyperop` equals `NAryOp.IsAssoc g`. -/
theorem naryHyperop_singleton_isAssoc_iff {R : Type*} {n : ℕ} (g : (Fin n → R) → R) :
    NaryHyperop.IsAssoc ((naryHyperopEquivNAryOpCarrier R n).symm g).1 ↔
      NAryOp.IsAssoc g := by
  rw [isAssoc_iff_nAryHyperop_isAssoc, NAryHyperop.isAssoc_iff, NAryOp.isAssoc_iff]
  constructor
  · intro ha x i j
    have hmem : g (NAryTuple.outerTuple x j (g (NAryTuple.innerSlice x j))) ∈
        NAryHyperop.assocEval ((naryHyperopEquivNAryOpCarrier R n).symm g).1 x j := by
      simp [NAryHyperop.mem_assocEval_iff]
    rw [← ha x i j, NAryHyperop.mem_assocEval_iff] at hmem
    rcases hmem with ⟨y, hy, hzy⟩
    simp only [naryHyperopEquivNAryOpCarrier_symm_apply, Set.mem_singleton_iff] at hy hzy
    subst hy; exact hzy.symm
  · intro ha x i j; ext z
    simp only [NAryHyperop.mem_assocEval_iff, naryHyperopEquivNAryOpCarrier_symm_apply,
      Set.mem_singleton_iff, exists_eq_left]
    rw [ha x i j]

/-- Commutativity of the singleton embedding of `g` in `NaryHyperop` equals `NAryOp.IsComm g`. -/
theorem naryHyperop_singleton_isComm_iff {R : Type*} {n : ℕ} (g : (Fin n → R) → R) :
    NaryHyperop.IsComm ((naryHyperopEquivNAryOpCarrier R n).symm g).1 ↔
      NAryOp.IsComm g := by
  rw [NaryHyperop.isComm_iff, NAryOp.isComm_iff]
  constructor
  · intro hc σ x; have hset := hc σ x
    simp only [naryHyperopEquivNAryOpCarrier_symm_apply, Set.singleton_eq_singleton_iff] at hset
    exact hset
  · intro hc σ x
    simp only [naryHyperopEquivNAryOpCarrier_symm_apply, Set.singleton_eq_singleton_iff]
    exact hc σ x

/-- Transport of joint associativity and commutativity across `naryHyperopEquivNAryOpCarrier`. -/
theorem isAssoc_isComm_transport_iff {R : Type*} {n : ℕ}
    (f : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} }) :
    (NaryHyperop.IsAssoc f.1 ∧ NaryHyperop.IsComm f.1) ↔
      (NAryOp.IsAssoc (naryHyperopEquivNAryOpCarrier R n f) ∧
        NAryOp.IsComm (naryHyperopEquivNAryOpCarrier R n f)) := by
  have hf : f = (naryHyperopEquivNAryOpCarrier R n).symm
      (naryHyperopEquivNAryOpCarrier R n f) :=
    ((naryHyperopEquivNAryOpCarrier R n).symm_apply_apply f).symm
  conv_lhs => rw [hf]
  rw [naryHyperop_singleton_isAssoc_iff, naryHyperop_singleton_isComm_iff]

/-- Equivalence of joint associativity and commutativity between `NaryHyperop` and
`NAryHyperop`. -/
theorem naryHyperop_isAssoc_isComm_iff {H : Type*} {n : ℕ} (hop : (Fin n → H) → Set H) :
    (NaryHyperop.IsAssoc hop ∧ NaryHyperop.IsComm hop) ↔
      (NAryHyperop.IsAssoc hop ∧ NAryHyperop.IsComm hop) := by
  rw [isAssoc_iff_nAryHyperop_isAssoc, isComm_iff_nAryHyperop_isComm]

/-- Singleton-valued $n$-ary hyperoperations correspond bijectively to $n$-ary single-valued
operations while intertwining `hopSet`/`liftSet` and joint associativity and commutativity. -/
theorem naryHyperop_equiv_nAryOp_carrier (R : Type*) (n : ℕ) :
    ∃ e : { f : (Fin n → R) → Set R // ∀ x : Fin n → R, ∃ y : R, f x = {y} } ≃
      ((Fin n → R) → R),
      (∀ f A, NAryOp.liftSet (e f) A = NaryHyperop.hopSet f.1 A) ∧
      (∀ f, (NaryHyperop.IsAssoc f.1 ∧ NaryHyperop.IsComm f.1) ↔
        (NAryOp.IsAssoc (e f) ∧ NAryOp.IsComm (e f))) :=
  ⟨naryHyperopEquivNAryOpCarrier R n, liftSet_naryHyperop_eq_hopSet,
    isAssoc_isComm_transport_iff⟩

end PredicateTransport

/-! ### Section 4: Dörnte $n$-ary Group Operations and Post Coset Closure -/

section DornteGroupAndPostCoset

/-- Dörnte's $n$-ary group product on a monoid `G`: `(x₀, …, x_{n-1}) ↦ x₀ * ⋯ * x_{n-1}`. -/
def dornteGroupOp (G : Type*) [Monoid G] (n : ℕ) (x : Fin n → G) : G :=
  (List.ofFn x).prod

/-- Evaluation of `dornteGroupOp`. -/
@[simp, grind =] theorem dornteGroupOp_apply (G : Type*) [Monoid G] (n : ℕ) (x : Fin n → G) :
    dornteGroupOp G n x = (List.ofFn x).prod := by rfl

/-- Definitional unfolding of `dornteGroupOp`. -/
theorem dornteGroupOp_def (G : Type*) [Monoid G] (n : ℕ) (x : Fin n → G) :
    dornteGroupOp G n x = (List.ofFn x).prod :=
  dornteGroupOp_apply G n x

/-- Evaluation of `dornteGroupOp` on a `Fin.cons` tuple. -/
theorem dornteGroupOp_cons {G : Type*} [Monoid G] (n : ℕ) (a : G) (x : Fin n → G) :
    dornteGroupOp G (n + 1) (Fin.cons a x) = a * dornteGroupOp G n x := by
  rw [dornteGroupOp_apply, List.ofFn_cons, List.prod_cons, dornteGroupOp_apply]

/-- In a commutative monoid, `dornteGroupOp G n x` equals the `Finset` product `∏ i, x i`. -/
theorem dornteGroupOp_eq_finset_prod {G : Type*} [CommMonoid G] (n : ℕ) (x : Fin n → G) :
    dornteGroupOp G n x = ∏ i : Fin n, x i := by
  simp [dornteGroupOp_apply, List.prod_ofFn]

private lemma list_prod_ofFn_eq {M : Type*} [Monoid M] {n : ℕ} {f g : Fin n → M}
    (h : ∀ i, f i = g i) : (List.ofFn f).prod = (List.ofFn g).prod := by
  congr 1; exact congrArg List.ofFn (funext h)

private lemma prod_ofFn_add {M : Type*} [Monoid M] (a b : ℕ) (f : Fin (a + b) → M) :
    (List.ofFn f).prod =
      (List.ofFn (fun i : Fin a ↦ f ⟨i.1, by omega⟩)).prod *
        (List.ofFn (fun j : Fin b ↦ f ⟨a + j.1, by omega⟩)).prod := by
  induction a with
  | zero => simp only [Nat.zero_add, List.ofFn_zero, List.prod_nil, one_mul]; rfl
  | succ a ih =>
    have hfn : (List.ofFn f).prod =
        (List.ofFn (fun k : Fin ((a + b) + 1) ↦ f ⟨k.1, by omega⟩)).prod := by
      congr 1; exact List.ofFn_congr (by omega) f
    rw [hfn, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, mul_assoc]
    congr 1
    have hl : (List.ofFn fun k : Fin (a + b) ↦ f ⟨k.succ.1, by omega⟩).prod =
        (List.ofFn fun k : Fin (a + b) ↦ f ⟨k.1 + 1, by omega⟩).prod :=
      list_prod_ofFn_eq fun _ ↦ rfl
    rw [hl, ih (fun k : Fin (a + b) ↦ f ⟨k.1 + 1, by omega⟩)]
    exact congrArg₂ (· * ·) (list_prod_ofFn_eq fun _ ↦ rfl)
      (list_prod_ofFn_eq fun j ↦ congrArg f (Fin.ext (by simp; omega)))

private lemma prod_ofFn_split {M : Type*} [Monoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    (List.ofFn f).prod =
      (List.ofFn (fun t : Fin i.1 ↦ f ⟨t.1, by omega⟩)).prod * f i *
        (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ f ⟨i.1 + 1 + t.1, by omega⟩)).prod := by
  have hi : i.1 + (1 + (n - 1 - i.1)) = n := by have := i.isLt; omega
  have h0 : (List.ofFn f).prod =
      (List.ofFn (fun t : Fin (i.1 + (1 + (n - 1 - i.1))) ↦ f ⟨t.1, by omega⟩)).prod := by
    congr 1; exact List.ofFn_congr hi.symm f
  rw [h0, prod_ofFn_add i.1 (1 + (n - 1 - i.1)), prod_ofFn_add 1 (n - 1 - i.1),
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (list_prod_ofFn_eq fun _ ↦ rfl) (congrArg f (Fin.ext (by simp))))
    (list_prod_ofFn_eq fun t ↦ congrArg f (Fin.ext (by simp; omega)))

private lemma prod_ofFn_update_last {M : Type*} [Monoid M] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → M) (w : M) :
    (List.ofFn (Function.update v ⟨n - 1, by omega⟩ (v ⟨n - 1, by omega⟩ * w))).prod =
      (List.ofFn v).prod * w := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∀ u : Fin n → M, (List.ofFn u).prod =
      (List.ofFn (fun t : Fin (n - 1) ↦ u ⟨t.1, by omega⟩)).prod * u iLast := by
    intro u
    have h1 : (List.ofFn u).prod =
        (List.ofFn (fun t : Fin ((n - 1) + 1) ↦ u ⟨t.1, by omega⟩)).prod := by
      congr 1; exact List.ofFn_congr (by omega) u
    rw [h1, prod_ofFn_add (n - 1) 1, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    exact congrArg₂ (· * ·) (list_prod_ofFn_eq fun _ ↦ rfl)
      (congrArg u (Fin.ext (by simp [iLast])))
  rw [hsplit, hsplit v]
  have hpref : (List.ofFn (fun t : Fin (n - 1) ↦
      Function.update v iLast (v iLast * w) ⟨t.1, by omega⟩)).prod =
      (List.ofFn (fun t : Fin (n - 1) ↦ v ⟨t.1, by omega⟩)).prod := by
    refine list_prod_ofFn_eq fun t ↦ ?_
    simp [show (⟨t.1, by omega⟩ : Fin n) ≠ iLast from fun h ↦ by
      have := congrArg Fin.val h; simp [iLast] at this; omega]
  rw [hpref, Function.update_self, mul_assoc]

private lemma prod_ofFn_update_solve {G : Type*} [Group G] {n : ℕ} (i : Fin n)
    (a : Fin n → G) (b : G) :
    (List.ofFn (Function.update a i
      ((List.ofFn (fun t : Fin i.1 ↦ a ⟨t.1, by omega⟩)).prod⁻¹ * b *
        (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ a ⟨i.1 + 1 + t.1, by omega⟩)).prod⁻¹))).prod =
      b := by
  let pL : G := (List.ofFn (fun t : Fin i.1 ↦ a ⟨t.1, by omega⟩)).prod
  let pR : G := (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ a ⟨i.1 + 1 + t.1, by omega⟩)).prod
  rw [prod_ofFn_split i]
  have hL : (List.ofFn (fun t : Fin i.1 ↦
      Function.update a i (pL⁻¹ * b * pR⁻¹) ⟨t.1, by omega⟩)).prod = pL := by
    refine list_prod_ofFn_eq fun t ↦ ?_
    simp [show (⟨t.1, by omega⟩ : Fin n) ≠ i from fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega]
  have hR : (List.ofFn (fun t : Fin (n - 1 - i.1) ↦
      Function.update a i (pL⁻¹ * b * pR⁻¹) ⟨i.1 + 1 + t.1, by omega⟩)).prod = pR := by
    refine list_prod_ofFn_eq fun t ↦ ?_
    simp [show (⟨i.1 + 1 + t.1, by omega⟩ : Fin n) ≠ i from fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega]
  change _ * Function.update a i (pL⁻¹ * b * pR⁻¹) i * _ = b
  rw [hL, hR, Function.update_self]
  simp [pL, pR, mul_assoc]

/-- Collapsing an inner length-`n` window inside a `(2n - 1)`-tuple under `dornteGroupOp`
recovers the full `(2n - 1)`-ary list product. -/
theorem dornteGroupOp_outerTuple_innerSlice {G : Type*} [Monoid G] {n : ℕ}
    (x : Fin (2 * n - 1) → G) (i : Fin n) :
    dornteGroupOp G n (NAryTuple.outerTuple x i (dornteGroupOp G n (NAryTuple.innerSlice x i))) =
      (List.ofFn x).prod := by
  simp only [dornteGroupOp_apply]; rw [prod_ofFn_split i]
  have hi : i.1 < n := i.isLt
  have h1 : (List.ofFn (fun t : Fin i.1 ↦ NAryTuple.outerTuple x i
      (List.ofFn (NAryTuple.innerSlice x i)).prod ⟨t.1, by omega⟩)).prod =
      (List.ofFn (fun t : Fin i.1 ↦ x ⟨t.1, by omega⟩)).prod :=
    list_prod_ofFn_eq fun t ↦ NAryTuple.outerTuple_of_lt x i _ t.isLt
  have h2 : NAryTuple.outerTuple x i (List.ofFn (NAryTuple.innerSlice x i)).prod i =
      (List.ofFn (fun t : Fin n ↦ x ⟨i.1 + t.1, by omega⟩)).prod := by
    rw [NAryTuple.outerTuple_self]
    exact list_prod_ofFn_eq fun t ↦ NAryTuple.innerSlice_apply x i t
  have h3 : (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ NAryTuple.outerTuple x i
      (List.ofFn (NAryTuple.innerSlice x i)).prod ⟨i.1 + 1 + t.1, by omega⟩)).prod =
      (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ x ⟨i.1 + n + t.1, by omega⟩)).prod := by
    refine list_prod_ofFn_eq fun t ↦ ?_
    rw [NAryTuple.outerTuple_of_gt x i _ (by simp; omega)]
    exact congrArg x (Fin.ext (by simp; omega))
  rw [h1, h2, h3]
  have htot : i.1 + (n + (n - 1 - i.1)) = 2 * n - 1 := by omega
  have hx : (List.ofFn x).prod =
      (List.ofFn (fun t : Fin (i.1 + (n + (n - 1 - i.1))) ↦ x ⟨t.1, by omega⟩)).prod := by
    congr 1; exact List.ofFn_congr htot.symm x
  rw [hx, prod_ofFn_add i.1 (n + (n - 1 - i.1)), prod_ofFn_add n (n - 1 - i.1), ← mul_assoc]
  exact congrArg₂ (· * ·) rfl (list_prod_ofFn_eq fun t ↦ congrArg x (Fin.ext (by simp; omega)))

private lemma dornte_coset_assocEval_forward {M Q : Type*} [Monoid M] (mk : M → Q)
    {n : ℕ} (i : Fin n) (q : Fin (2 * n - 1) → Q) (u v : Fin n → M)
    (hv : ∀ k, mk (v k) = NAryTuple.innerSlice q i k)
    (hu : ∀ k, mk (u k) = NAryTuple.outerTuple q i (mk (List.ofFn v).prod) k)
    (w : M) (hw_eq : (List.ofFn v).prod * w = u i)
    (hw_mk : mk (v ⟨n - 1, by have := i.isLt; omega⟩ * w) =
      mk (v ⟨n - 1, by have := i.isLt; omega⟩)) :
    ∃ x : Fin (2 * n - 1) → M,
      (∀ t, mk (x t) = q t) ∧ (List.ofFn u).prod = (List.ofFn x).prod := by
  have hn : 1 ≤ n := Fin.pos i
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let v' : Fin n → M := Function.update v iLast (v iLast * w)
  have hv'_prod : (List.ofFn v').prod = u i := by rw [prod_ofFn_update_last hn v w, hw_eq]
  let x : Fin (2 * n - 1) → M := fun t ↦
    if _ : t.1 < i.1 then u ⟨t.1, by omega⟩
    else if _ : t.1 < i.1 + n then v' ⟨t.1 - i.1, by omega⟩
    else u ⟨t.1 - n + 1, by omega⟩
  refine ⟨x, fun t ↦ ?_, ?_⟩
  · by_cases h₁ : t.1 < i.1
    · have hut := hu ⟨t.1, by omega⟩
      rw [NAryTuple.outerTuple_of_lt q i _ h₁] at hut; simpa [x, h₁] using hut
    · by_cases h₂ : t.1 < i.1 + n
      · by_cases hlast : (⟨t.1 - i.1, by omega⟩ : Fin n) = iLast
        · have hiLast : iLast.1 = n - 1 := rfl
          have hval : t.1 - i.1 = n - 1 := by rw [← hiLast]; exact congrArg Fin.val hlast
          have hidx : (⟨i.1 + iLast.1, by omega⟩ : Fin (2 * n - 1)) = t :=
            Fin.ext (by simp [hiLast]; omega)
          have hvt' : mk (v iLast) = q t := by
            rw [← hidx]; simpa [NAryTuple.innerSlice_apply] using hv iLast
          simp only [x, h₁, h₂, ↓reduceDIte, hlast, v', Function.update_self]
          exact hw_mk.trans hvt'
        · have hvt := hv ⟨t.1 - i.1, by omega⟩
          rw [NAryTuple.innerSlice_apply,
            show (⟨i.1 + (t.1 - i.1), by omega⟩ : Fin (2 * n - 1)) = t from
              Fin.ext (by simp; omega)] at hvt
          simpa [x, h₁, h₂, v', hlast] using hvt
      · have hut := hu ⟨t.1 - n + 1, by omega⟩
        rw [NAryTuple.outerTuple_of_gt q i _ (by simp; omega),
          show (⟨t.1 - n + 1 + n - 1, by omega⟩ : Fin (2 * n - 1)) = t from
            Fin.ext (by simp; omega)] at hut
        simpa [x, h₁, h₂] using hut
  · have hinner : NAryTuple.innerSlice x i = v' := by
      funext k
      simp only [NAryTuple.innerSlice_apply, x, show ¬i.1 + k.1 < i.1 by omega,
        show i.1 + k.1 < i.1 + n by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have houter : NAryTuple.outerTuple x i (u i) = u := by
      funext k
      by_cases h₁ : k.1 < i.1
      · simp [NAryTuple.outerTuple_of_lt, h₁, x]
      · by_cases h₂ : k.1 = i.1
        · rw [show k = i from Fin.ext h₂]; simp
        · have hgt : i.1 < k.1 := by omega
          rw [NAryTuple.outerTuple_of_gt _ _ _ hgt]
          simp only [x, show ¬k.1 + n - 1 < i.1 by omega, show ¬k.1 + n - 1 < i.1 + n by omega,
            ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
    have hx_eval := dornteGroupOp_outerTuple_innerSlice x i
    simp only [dornteGroupOp_apply] at hx_eval
    rwa [hinner, hv'_prod, houter] at hx_eval

private lemma dornte_coset_assocEval_backward {M Q : Type*} [Monoid M] (mk : M → Q)
    {n : ℕ} (i : Fin n) (q : Fin (2 * n - 1) → Q) (x : Fin (2 * n - 1) → M)
    (hx : ∀ t, mk (x t) = q t) :
    (∀ k, mk (NAryTuple.innerSlice x i k) = NAryTuple.innerSlice q i k) ∧
      (∀ k, mk (NAryTuple.outerTuple x i (List.ofFn (NAryTuple.innerSlice x i)).prod k) =
        NAryTuple.outerTuple q i (mk (List.ofFn (NAryTuple.innerSlice x i)).prod) k) ∧
      (List.ofFn (NAryTuple.outerTuple x i (List.ofFn (NAryTuple.innerSlice x i)).prod)).prod =
        (List.ofFn x).prod := by
  refine ⟨fun k ↦ by simp [NAryTuple.innerSlice_apply, hx], fun k ↦ ?_,
    dornteGroupOp_outerTuple_innerSlice x i⟩
  by_cases hlt : k.1 < i.1
  · simp [NAryTuple.outerTuple_of_lt, hlt, hx]
  · by_cases heq : k.1 = i.1
    · rw [show k = i from Fin.ext heq]; simp
    · simp [NAryTuple.outerTuple_of_gt, show i.1 < k.1 by omega, hx]

/-- `dornteGroupOp G n` is associative in `NAryOp` for every monoid `G` and arity `n`. -/
theorem dornteGroupOp_isAssoc (G : Type*) [Monoid G] (n : ℕ) :
    NAryOp.IsAssoc (dornteGroupOp G n) := by
  rw [NAryOp.isAssoc_iff]
  intro x i j; rw [dornteGroupOp_outerTuple_innerSlice x i, dornteGroupOp_outerTuple_innerSlice x j]

/-- `dornteGroupOp G n` is associative in `NaryMulop` for every monoid `G` and arity `n`. -/
theorem dornteGroupOp_naryMulop_isAssoc (G : Type*) [Monoid G] (n : ℕ) :
    NaryMulop.IsAssoc (dornteGroupOp G n) :=
  (naryMulop_isAssoc_iff_nAryOp_isAssoc _).mpr (dornteGroupOp_isAssoc G n)

/-- Singleton hyperoperation of `dornteGroupOp G n` is associative in `NaryHyperop`. -/
theorem dornteGroupOp_naryHyperop_isAssoc (G : Type*) [Monoid G] (n : ℕ) :
    NaryHyperop.IsAssoc ((naryHyperopEquivNAryOpCarrier G n).symm (dornteGroupOp G n)).1 :=
  (naryHyperop_singleton_isAssoc_iff (dornteGroupOp G n)).mpr (dornteGroupOp_isAssoc G n)

/-- Singleton hyperoperation of `dornteGroupOp G n` is associative in `NAryHyperop`. -/
theorem dornteGroupOp_nAryHyperop_isAssoc (G : Type*) [Monoid G] (n : ℕ) :
    NAryHyperop.IsAssoc ((naryHyperopEquivNAryOpCarrier G n).symm (dornteGroupOp G n)).1 :=
  (isAssoc_iff_nAryHyperop_isAssoc _).mp (dornteGroupOp_naryHyperop_isAssoc G n)

/-- `dornteGroupOp G n` is commutative in `NAryOp` whenever `G` is a commutative monoid. -/
theorem dornteGroupOp_isComm (G : Type*) [CommMonoid G] (n : ℕ) :
    NAryOp.IsComm (dornteGroupOp G n) := by
  rw [NAryOp.isComm_iff]
  intro σ x; simp only [dornteGroupOp_apply, List.prod_ofFn]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- `dornteGroupOp G n` is commutative in `NaryMulop` whenever `G` is a commutative monoid. -/
theorem dornteGroupOp_naryMulop_isComm (G : Type*) [CommMonoid G] (n : ℕ) :
    NaryMulop.IsComm (dornteGroupOp G n) :=
  (naryMulop_isComm_iff_nAryOp_isComm _).mpr (dornteGroupOp_isComm G n)

/-- Singleton hyperoperation of `dornteGroupOp G n` is commutative in `NaryHyperop`. -/
theorem dornteGroupOp_naryHyperop_isComm (G : Type*) [CommMonoid G] (n : ℕ) :
    NaryHyperop.IsComm ((naryHyperopEquivNAryOpCarrier G n).symm (dornteGroupOp G n)).1 :=
  (naryHyperop_singleton_isComm_iff (dornteGroupOp G n)).mpr (dornteGroupOp_isComm G n)

/-- `1 : G` is a scalar identity for `dornteGroupOp G n`. -/
theorem dornteGroupOp_isScalarId (G : Type*) [Monoid G] (n : ℕ) :
    NAryOp.IsScalarId (dornteGroupOp G n) 1 := by
  rw [NAryOp.isScalarId_iff]; intro i x; simp only [dornteGroupOp_apply]; rw [prod_ofFn_split i]
  have h1 : (List.ofFn (fun t : Fin i.1 ↦
      Function.update (fun _ : Fin n ↦ (1 : G)) i x ⟨t.1, by omega⟩)).prod = 1 := by
    rw [list_prod_ofFn_eq (g := fun _ : Fin i.1 ↦ (1 : G)) (fun t ↦ by
      simp [show (⟨t.1, by omega⟩ : Fin n) ≠ i from fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega]),
      List.ofFn_const, List.prod_replicate, one_pow]
  have h3 : (List.ofFn (fun t : Fin (n - 1 - i.1) ↦
      Function.update (fun _ : Fin n ↦ (1 : G)) i x ⟨i.1 + 1 + t.1, by omega⟩)).prod = 1 := by
    rw [list_prod_ofFn_eq (g := fun _ : Fin (n - 1 - i.1) ↦ (1 : G)) (fun t ↦ by
      simp [show (⟨i.1 + 1 + t.1, by omega⟩ : Fin n) ≠ i from fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega]),
      List.ofFn_const, List.prod_replicate, one_pow]
  rw [h1, Function.update_self, h3, one_mul, mul_one]

/-- Post's coset closure theorem: if `φ : G →* Q` and `a ^ (n - 1) = 1` with `2 ≤ n`, then the
fiber `φ ⁻¹' {a}` is closed under `dornteGroupOp G n`. -/
theorem postCoset_dornteGroupOp_closed {G Q : Type*} [Monoid G] [Monoid Q]
    (φ : G →* Q) {a : Q} {n : ℕ} (hn : 2 ≤ n) (ha : a ^ (n - 1) = 1)
    {x : Fin n → G} (hx : ∀ i : Fin n, φ (x i) = a) :
    φ (dornteGroupOp G n x) = a := by
  rw [dornteGroupOp_apply, φ.map_list_prod, ← List.ofFn_comp']
  have hfx : (fun i : Fin n ↦ φ (x i)) = fun _ : Fin n ↦ a := funext hx
  rw [hfx, List.ofFn_const, List.prod_replicate, ← Nat.sub_add_cancel (by omega : 1 ≤ n),
    pow_succ, ha, one_mul]

/-- Setwise form of Post's coset closure theorem via `NAryOp.liftSet`. -/
theorem postCoset_dornteGroupOp_liftSet_subset {G Q : Type*} [Monoid G] [Monoid Q]
    (φ : G →* Q) {a : Q} {n : ℕ} (hn : 2 ≤ n) (ha : a ^ (n - 1) = 1) :
    NAryOp.liftSet (dornteGroupOp G n) (fun _ ↦ φ ⁻¹' {a}) ⊆ φ ⁻¹' {a} := by
  intro _ hz; rcases NAryOp.mem_liftSet_iff.mp hz with ⟨x, hx, rfl⟩
  exact postCoset_dornteGroupOp_closed φ hn ha hx

/-- Solvability (reproduction) inside a Post coset fiber `φ ⁻¹' {a}` when `G` and `Q` are groups
and `a ^ (n - 1) = 1` with `2 ≤ n`. -/
theorem postCoset_dornteGroupOp_reproductive {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) {a : Q} {n : ℕ} (_hn : 2 ≤ n) (ha : a ^ (n - 1) = 1)
    (i : Fin n) {x : Fin n → G} (hx : ∀ j : Fin n, φ (x j) = a)
    {b : G} (hb : φ b = a) :
    ∃ y : G, φ y = a ∧ dornteGroupOp G n (Function.update x i y) = b := by
  let pL : G := (List.ofFn (fun t : Fin i.1 ↦ x ⟨t.1, by omega⟩)).prod
  let pR : G := (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ x ⟨i.1 + 1 + t.1, by omega⟩)).prod
  refine ⟨pL⁻¹ * b * pR⁻¹, ?_, prod_ofFn_update_solve i x b⟩
  have hpL : φ pL = a ^ i.1 := by
    rw [φ.map_list_prod, ← List.ofFn_comp']
    rw [show (fun t : Fin i.1 ↦ φ (x ⟨t.1, by omega⟩)) = fun _ ↦ a from
      funext fun t ↦ hx ⟨t.1, by omega⟩, List.ofFn_const, List.prod_replicate]
  have hpR : φ pR = a ^ (n - 1 - i.1) := by
    rw [φ.map_list_prod, ← List.ofFn_comp']
    rw [show (fun t : Fin (n - 1 - i.1) ↦ φ (x ⟨i.1 + 1 + t.1, by omega⟩)) = fun _ ↦ a from
      funext fun t ↦ hx ⟨i.1 + 1 + t.1, by omega⟩, List.ofFn_const, List.prod_replicate]
  calc
    φ (pL⁻¹ * b * pR⁻¹) = (φ pL)⁻¹ * φ b * (φ pR)⁻¹ := by simp
    _ = (a ^ i.1)⁻¹ * a * (a ^ (n - 1 - i.1))⁻¹ := by rw [hpL, hb, hpR]
    _ = a * ((a ^ i.1)⁻¹ * (a ^ (n - 1 - i.1))⁻¹) := by
      rw [(Commute.self_pow a i.1).symm.inv_left.eq, mul_assoc]
    _ = a * (a ^ (n - 1 - i.1) * a ^ i.1)⁻¹ := by rw [mul_inv_rev]
    _ = a := by
      rw [← pow_add, show (n - 1 - i.1) + i.1 = n - 1 by have := i.isLt; omega, ha, inv_one,
        mul_one]

/-- Any nonempty Post coset fiber `φ ⁻¹' {a}` with `a ^ (n - 1) = 1` (`2 ≤ n`) forms an
`NaryHyperop.IsSubhypergroup` under the singleton embedding of `dornteGroupOp G n`. -/
theorem postCoset_dornteGroupOp_isSubhypergroup {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) {a : Q} {n : ℕ} (hn : 2 ≤ n) (ha : a ^ (n - 1) = 1)
    (hne : (φ ⁻¹' {a}).Nonempty) :
    NaryHyperop.IsSubhypergroup
      ((naryHyperopEquivNAryOpCarrier G n).symm (dornteGroupOp G n)).1 (φ ⁻¹' {a}) := by
  refine ⟨hne, fun x hx z hz ↦ ?_, fun x hx b hb i ↦ ?_⟩
  · simp only [naryHyperopEquivNAryOpCarrier_symm_apply, Set.mem_singleton_iff] at hz
    subst hz; exact postCoset_dornteGroupOp_closed φ hn ha hx
  · obtain ⟨y, hy, hyb⟩ := postCoset_dornteGroupOp_reproductive φ hn ha i hx hb
    exact ⟨y, hy, by simp [hyb.symm]⟩

end DornteGroupAndPostCoset

/-! ### Section 5: Dörnte Coset Hypergroups and Normality Collapse -/

section DornteCosetHyperop
open scoped Pointwise

/-- Dörnte's $n$-ary coset hyperoperation on `G ⧸ H` induced by an arbitrary subgroup
`H : Subgroup G`. -/
def dornteCosetHyperop {G : Type*} [Group G] (H : Subgroup G) (n : ℕ)
    (q : Fin n → G ⧸ H) : Set (G ⧸ H) :=
  { z | ∃ x : Fin n → G,
    (∀ i, QuotientGroup.mk (x i) = q i) ∧ z = QuotientGroup.mk (List.ofFn x).prod }

/-- Definitional unfolding of `dornteCosetHyperop`. -/
theorem dornteCosetHyperop_def {G : Type*} [Group G] (H : Subgroup G) (n : ℕ)
    (q : Fin n → G ⧸ H) :
    dornteCosetHyperop H n q =
      { z | ∃ x : Fin n → G,
        (∀ i, QuotientGroup.mk (x i) = q i) ∧ z = QuotientGroup.mk (List.ofFn x).prod } := by rfl

/-- Membership characterization for `dornteCosetHyperop`. -/
@[simp] theorem mem_dornteCosetHyperop_iff {G : Type*} [Group G]
    {H : Subgroup G} {n : ℕ} {q : Fin n → G ⧸ H} {z : G ⧸ H} :
    z ∈ dornteCosetHyperop H n q ↔
      ∃ x : Fin n → G,
        (∀ i, QuotientGroup.mk (x i) = q i) ∧ z = QuotientGroup.mk (List.ofFn x).prod :=
  Iff.rfl

private lemma quotientGroup_mk_mul_mem {G : Type*} [Group G] (H : Subgroup G)
    (a : G) {h : G} (hh : h ∈ H) :
    QuotientGroup.mk (a * h) = (QuotientGroup.mk a : G ⧸ H) := by
  symm; rw [QuotientGroup.eq]; simpa [mul_assoc] using hh

/-- Elements lying in the left cosets `(g i) • (H : Set G)` produce a member of
`dornteCosetHyperop H n`. -/
theorem dornteCosetHyperop_mem_of_leftCoset {G : Type*} [Group G]
    (H : Subgroup G) (n : ℕ) (g x : Fin n → G)
    (hx : ∀ i : Fin n, x i ∈ g i • (H : Set G)) :
    QuotientGroup.mk (List.ofFn x).prod ∈
      dornteCosetHyperop H n (fun i ↦ QuotientGroup.mk (g i)) := by
  refine mem_dornteCosetHyperop_iff.mpr ⟨x, fun i ↦ ?_, rfl⟩
  have hi := hx i
  rw [← QuotientGroup.eq_class_eq_leftCoset] at hi
  exact hi

/-- `dornteCosetHyperop H n` is total in `NAryHyperop` for every `H : Subgroup G` and `n`. -/
theorem dornteCosetHyperop_isTotal {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NAryHyperop.IsTotal (dornteCosetHyperop H n) := by
  rw [NAryHyperop.isTotal_iff]; intro q
  have hrep : ∀ i : Fin n, ∃ g : G, QuotientGroup.mk g = q i := fun i ↦ Quotient.exists_rep (q i)
  let x : Fin n → G := fun i ↦ (hrep i).choose
  exact ⟨QuotientGroup.mk (List.ofFn x).prod,
    mem_dornteCosetHyperop_iff.mpr ⟨x, fun i ↦ (hrep i).choose_spec, rfl⟩⟩

/-- `dornteCosetHyperop H n` is total in `NaryHyperop`. -/
theorem dornteCosetHyperop_naryHyperop_isTotal {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NaryHyperop.IsTotal (dornteCosetHyperop H n) :=
  (isTotal_iff_nAryHyperop_isTotal _).mpr (dornteCosetHyperop_isTotal H n)

/-- Nested associativity evaluation of `dornteCosetHyperop H n` reduces symmetrically to
`(2n - 1)`-ary coset representatives. -/
theorem mem_assocEval_dornteCosetHyperop_iff {G : Type*} [Group G]
    (H : Subgroup G) (n : ℕ) (q : Fin (2 * n - 1) → G ⧸ H) (i : Fin n) (z : G ⧸ H) :
    z ∈ NAryHyperop.assocEval (dornteCosetHyperop H n) q i ↔
      ∃ x : Fin (2 * n - 1) → G,
        (∀ t, QuotientGroup.mk (x t) = q t) ∧ z = QuotientGroup.mk (List.ofFn x).prod := by
  rw [NAryHyperop.mem_assocEval_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_dornteCosetHyperop_iff.mp hy with ⟨v, hv, rfl⟩
    rcases mem_dornteCosetHyperop_iff.mp hz with ⟨u, hu, rfl⟩
    have hui : (QuotientGroup.mk (List.ofFn v).prod : G ⧸ H) = QuotientGroup.mk (u i) := by
      have h := hu i; rw [NAryTuple.outerTuple_self] at h; exact h.symm
    rw [QuotientGroup.eq] at hui
    let w : G := (List.ofFn v).prod⁻¹ * u i
    obtain ⟨x, hx, hprod⟩ := dornte_coset_assocEval_forward (QuotientGroup.mk : G → G ⧸ H) i q u v
      hv hu w (by simp [w]) (quotientGroup_mk_mul_mem H _ hui)
    exact ⟨x, hx, congrArg QuotientGroup.mk hprod⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := dornte_coset_assocEval_backward (QuotientGroup.mk : G → G ⧸ H) i q x hx
    exact ⟨QuotientGroup.mk (List.ofFn (NAryTuple.innerSlice x i)).prod,
      mem_dornteCosetHyperop_iff.mpr ⟨_, h1, rfl⟩,
      mem_dornteCosetHyperop_iff.mpr ⟨_, h2, congrArg QuotientGroup.mk h3.symm⟩⟩

/-- `dornteCosetHyperop H n` is associative in `NAryHyperop` for every `H : Subgroup G` and `n`. -/
theorem dornteCosetHyperop_isAssoc {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NAryHyperop.IsAssoc (dornteCosetHyperop H n) := by
  rw [NAryHyperop.isAssoc_iff]; intro q i j; ext z
  rw [mem_assocEval_dornteCosetHyperop_iff H n q i z,
    mem_assocEval_dornteCosetHyperop_iff H n q j z]

/-- `dornteCosetHyperop H n` is associative in `NaryHyperop`. -/
theorem dornteCosetHyperop_naryHyperop_isAssoc {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NaryHyperop.IsAssoc (dornteCosetHyperop H n) :=
  (isAssoc_iff_nAryHyperop_isAssoc _).mpr (dornteCosetHyperop_isAssoc H n)

/-- `dornteCosetHyperop H n` satisfies reproduction (`NAryHyperop.IsReproductive`). -/
theorem dornteCosetHyperop_isReproductive {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NAryHyperop.IsReproductive (dornteCosetHyperop H n) := by
  rw [NAryHyperop.isReproductive_iff]; intro i a b
  have hrep : ∀ j : Fin n, ∃ g : G, QuotientGroup.mk g = a j := fun j ↦ Quotient.exists_rep (a j)
  obtain ⟨b₀, hb₀⟩ := Quotient.exists_rep b
  let a₀ : Fin n → G := fun j ↦ (hrep j).choose
  let x₀ : G := (List.ofFn (fun t : Fin i.1 ↦ a₀ ⟨t.1, by omega⟩)).prod⁻¹ * b₀ *
    (List.ofFn (fun t : Fin (n - 1 - i.1) ↦ a₀ ⟨i.1 + 1 + t.1, by omega⟩)).prod⁻¹
  refine ⟨QuotientGroup.mk x₀, mem_dornteCosetHyperop_iff.mpr ⟨Function.update a₀ i x₀, ?_, ?_⟩⟩
  · intro j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, a₀, (hrep j).choose_spec]
  · rw [prod_ofFn_update_solve i a₀ b₀]; exact hb₀.symm

/-- `dornteCosetHyperop H n` is a quasihypergroup in `NaryHyperop`. -/
theorem dornteCosetHyperop_isQuasihypergroup {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NaryHyperop.IsQuasihypergroup (dornteCosetHyperop H n) :=
  (isQuasihypergroup_iff_isReproductive _).mpr (dornteCosetHyperop_isReproductive H n)

/-- `dornteCosetHyperop H n` forms a full $n$-ary hypergroup (`NaryHyperop.IsHypergroup`). -/
theorem dornteCosetHyperop_isHypergroup {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    NaryHyperop.IsHypergroup (dornteCosetHyperop H n) :=
  ⟨dornteCosetHyperop_naryHyperop_isTotal H n,
    dornteCosetHyperop_naryHyperop_isAssoc H n,
    dornteCosetHyperop_isQuasihypergroup H n⟩

/-- Over a commutative group `G`, `dornteCosetHyperop H n` is commutative in `NAryHyperop`. -/
theorem dornteCosetHyperop_isComm {G : Type*} [CommGroup G] (H : Subgroup G) (n : ℕ) :
    NAryHyperop.IsComm (dornteCosetHyperop H n) := by
  rw [NAryHyperop.isComm_iff]; intro σ q; ext z
  simp only [mem_dornteCosetHyperop_iff, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ σ.symm, fun j ↦ by simpa using hx (σ.symm j), ?_⟩
    congr 1; simp only [List.prod_ofFn]
    exact (Fintype.prod_equiv σ.symm (x ∘ σ.symm) x fun _ ↦ rfl).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ σ, fun j ↦ hx (σ j), ?_⟩
    congr 1; simp only [List.prod_ofFn]
    exact (Fintype.prod_equiv σ (x ∘ σ) x fun _ ↦ rfl).symm

/-- Over a commutative group `G`, `dornteCosetHyperop H n` is commutative in `NaryHyperop`. -/
theorem dornteCosetHyperop_naryHyperop_isComm {G : Type*} [CommGroup G]
    (H : Subgroup G) (n : ℕ) :
    NaryHyperop.IsComm (dornteCosetHyperop H n) :=
  (isComm_iff_nAryHyperop_isComm _).mpr (dornteCosetHyperop_isComm H n)

/-- Normality collapse: when `H : Subgroup G` is normal, `dornteCosetHyperop H n` collapses to
the singleton of `dornteGroupOp (G ⧸ H) n`. -/
theorem dornteCosetHyperop_eq_singleton_of_normal {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (n : ℕ) (q : Fin n → G ⧸ H) :
    dornteCosetHyperop H n q = {dornteGroupOp (G ⧸ H) n q} := by
  ext z; simp only [mem_dornteCosetHyperop_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hprod : (QuotientGroup.mk (List.ofFn x).prod : G ⧸ H) =
        (List.ofFn (fun i ↦ (QuotientGroup.mk (x i) : G ⧸ H))).prod := by
      change QuotientGroup.mk' H (List.ofFn x).prod =
        (List.ofFn (fun i ↦ QuotientGroup.mk' H (x i))).prod
      rw [(QuotientGroup.mk' H).map_list_prod, ← List.ofFn_comp']
    rw [hprod, dornteGroupOp_apply]; congr 2; exact funext hx
  · rintro rfl
    have hrep : ∀ i : Fin n, ∃ g : G, QuotientGroup.mk g = q i := fun i ↦ Quotient.exists_rep (q i)
    refine ⟨fun i ↦ (hrep i).choose, fun i ↦ (hrep i).choose_spec, ?_⟩
    have hprod : (QuotientGroup.mk (List.ofFn fun i ↦ (hrep i).choose).prod : G ⧸ H) =
        (List.ofFn (fun i ↦ (QuotientGroup.mk (hrep i).choose : G ⧸ H))).prod := by
      change QuotientGroup.mk' H (List.ofFn fun i ↦ (hrep i).choose).prod =
        (List.ofFn (fun i ↦ QuotientGroup.mk' H (hrep i).choose)).prod
      rw [(QuotientGroup.mk' H).map_list_prod, ← List.ofFn_comp']
    rw [hprod, dornteGroupOp_apply]; congr 2
    exact funext fun i ↦ ((hrep i).choose_spec).symm

/-- Over a commutative group `G`, `dornteCosetHyperop H n` maps representative products to the
`Finset` quotient product `∏ i, (x i : G ⧸ H)`. -/
theorem dornteCosetHyperop_comm_eq_finset_prod {G : Type*} [CommGroup G]
    (H : Subgroup G) (n : ℕ) (x : Fin n → G) :
    (QuotientGroup.mk (List.ofFn x).prod : G ⧸ H) = ∏ i : Fin n, (x i : G ⧸ H) := by
  rw [List.prod_ofFn, QuotientGroup.mk_prod]

end DornteCosetHyperop

/-! ### Section 6: Division-Ring Unit-Coset Realizations and Non-Degenerate Witnesses -/

section DivisionRingAndWitnesses

/-- Every normal subgroup `N : Subgroup Kˣ` of the unit group of a division ring `K` satisfies
Krasner's bilateral normal-coset condition `IsNormalUnitSubgroup N`. -/
theorem isNormalUnitSubgroup_of_normal_divisionRing {K : Type*} [DivisionRing K]
    (N : Subgroup Kˣ) [hN : N.Normal] : IsNormalUnitSubgroup N where
  coset_comm x {u} hu := by
    by_cases hx : x = 0
    · subst hx; exact ⟨⟨u, hu, by simp⟩, ⟨u, hu, by simp⟩⟩
    · let ux : Kˣ := Units.mk0 x hx
      refine ⟨⟨ux⁻¹ * u * ux, hN.conj_mem' u hu ux, ?_⟩,
        ⟨ux * u * ux⁻¹, hN.conj_mem u hu ux, ?_⟩⟩
      · rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
        change (u : K) * x = x * (x⁻¹ * (u : K) * x)
        rw [mul_assoc x⁻¹ (u : K) x, ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx, one_mul]
      · rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
        change x * (u : K) = (x * (u : K) * x⁻¹) * x
        rw [mul_assoc (x * (u : K)) x⁻¹ x, inv_mul_cancel₀ hx, mul_one]

/-- Over a division ring `K` with `[N.Normal]`, `KrasnerQuotient.mk N` intertwines
`dornteGroupOp K n` with `dornteGroupOp (KrasnerQuotient N) n`. -/
theorem krasnerQuotient_mk_dornteGroupOp {K : Type*} [DivisionRing K]
    (N : Subgroup Kˣ) [N.Normal] (n : ℕ) (x : Fin n → K) :
    let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
    KrasnerQuotient.mk N (dornteGroupOp K n x) =
      dornteGroupOp (KrasnerQuotient N) n (fun i ↦ KrasnerQuotient.mk N (x i)) := by
  let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
  simp only [dornteGroupOp_apply]
  induction n with
  | zero => simp [List.ofFn_zero, KrasnerQuotient.mk_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ← KrasnerQuotient.mk_mul, ih]

/-- For `[DivisionRing K]` and `[N.Normal]`, `dornteGroupOp (KrasnerQuotient N) n` is
associative across `NAryOp`, `NaryMulop`, `NaryHyperop`, and `NAryHyperop`. -/
theorem krasnerQuotient_divisionRing_dornteGroupOp_isAssoc {K : Type*} [DivisionRing K]
    (N : Subgroup Kˣ) [N.Normal] (n : ℕ) :
    let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
    NAryOp.IsAssoc (dornteGroupOp (KrasnerQuotient N) n) ∧
      NaryMulop.IsAssoc (dornteGroupOp (KrasnerQuotient N) n) ∧
      NaryHyperop.IsAssoc
        ((naryHyperopEquivNAryOpCarrier (KrasnerQuotient N) n).symm
          (dornteGroupOp (KrasnerQuotient N) n)).1 ∧
      NAryHyperop.IsAssoc
        ((naryHyperopEquivNAryOpCarrier (KrasnerQuotient N) n).symm
          (dornteGroupOp (KrasnerQuotient N) n)).1 := by
  let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
  exact ⟨dornteGroupOp_isAssoc (KrasnerQuotient N) n,
    dornteGroupOp_naryMulop_isAssoc (KrasnerQuotient N) n,
    dornteGroupOp_naryHyperop_isAssoc (KrasnerQuotient N) n,
    dornteGroupOp_nAryHyperop_isAssoc (KrasnerQuotient N) n⟩

/-- Unconditional $n$-ary multiplicative coset hyperoperation on `KrasnerQuotient N` for an
arbitrary ring `A` and unit subgroup `N : Subgroup Aˣ` (without requiring normality). -/
def krasnerCosetMulHyperop {A : Type*} [Ring A] (N : Subgroup Aˣ) (n : ℕ)
    (q : Fin n → KrasnerQuotient N) : Set (KrasnerQuotient N) :=
  { z | ∃ x : Fin n → A,
    (∀ i, KrasnerQuotient.mk N (x i) = q i) ∧
      z = KrasnerQuotient.mk N (List.ofFn x).prod }

/-- Definitional unfolding of `krasnerCosetMulHyperop`. -/
theorem krasnerCosetMulHyperop_def {A : Type*} [Ring A] (N : Subgroup Aˣ) (n : ℕ)
    (q : Fin n → KrasnerQuotient N) :
    krasnerCosetMulHyperop N n q =
      { z | ∃ x : Fin n → A,
        (∀ i, KrasnerQuotient.mk N (x i) = q i) ∧
          z = KrasnerQuotient.mk N (List.ofFn x).prod } := by rfl

/-- Membership characterization for `krasnerCosetMulHyperop`. -/
@[simp, grind =] theorem mem_krasnerCosetMulHyperop_iff {A : Type*} [Ring A]
    {N : Subgroup Aˣ} {n : ℕ} {q : Fin n → KrasnerQuotient N} {z : KrasnerQuotient N} :
    z ∈ krasnerCosetMulHyperop N n q ↔
      ∃ x : Fin n → A,
        (∀ i, KrasnerQuotient.mk N (x i) = q i) ∧
          z = KrasnerQuotient.mk N (List.ofFn x).prod := Iff.rfl

/-- `krasnerCosetMulHyperop N n` is total in both silos for every ring `A` and `N : Subgroup Aˣ`. -/
theorem krasnerCosetMulHyperop_isTotal {A : Type*} [Ring A] (N : Subgroup Aˣ) (n : ℕ) :
    NAryHyperop.IsTotal (krasnerCosetMulHyperop N n) ∧
      NaryHyperop.IsTotal (krasnerCosetMulHyperop N n) := by
  have ht : NAryHyperop.IsTotal (krasnerCosetMulHyperop N n) := by
    rw [NAryHyperop.isTotal_iff]; intro q
    have hrep : ∀ i : Fin n, ∃ a : A, KrasnerQuotient.mk N a = q i :=
      fun i ↦ KrasnerQuotient.mk_surjective N (q i)
    let x : Fin n → A := fun i ↦ (hrep i).choose
    exact ⟨KrasnerQuotient.mk N (List.ofFn x).prod,
      mem_krasnerCosetMulHyperop_iff.mpr ⟨x, fun i ↦ (hrep i).choose_spec, rfl⟩⟩
  exact ⟨ht, (isTotal_iff_nAryHyperop_isTotal _).mpr ht⟩

private lemma mem_assocEval_krasnerCosetMulHyperop_iff {A : Type*} [Ring A]
    (N : Subgroup Aˣ) (n : ℕ) (q : Fin (2 * n - 1) → KrasnerQuotient N) (i : Fin n)
    (z : KrasnerQuotient N) :
    z ∈ NAryHyperop.assocEval (krasnerCosetMulHyperop N n) q i ↔
      ∃ x : Fin (2 * n - 1) → A,
        (∀ t, KrasnerQuotient.mk N (x t) = q t) ∧
          z = KrasnerQuotient.mk N (List.ofFn x).prod := by
  rw [NAryHyperop.mem_assocEval_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_krasnerCosetMulHyperop_iff.mp hy with ⟨v, hv, rfl⟩
    rcases mem_krasnerCosetMulHyperop_iff.mp hz with ⟨u, hu, rfl⟩
    have hui : KrasnerQuotient.mk N (List.ofFn v).prod = KrasnerQuotient.mk N (u i) := by
      have h := hu i; rw [NAryTuple.outerTuple_self] at h; exact h.symm
    obtain ⟨w, hw, huw⟩ := KrasnerQuotient.mk_eq_mk_iff.mp hui
    obtain ⟨x, hx, hprod⟩ := dornte_coset_assocEval_forward (KrasnerQuotient.mk N) i q u v hv hu
      (w : A) huw.symm (KrasnerQuotient.mk_mul_unit_of_mem hw _)
    exact ⟨x, hx, congrArg (KrasnerQuotient.mk N) hprod⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := dornte_coset_assocEval_backward (KrasnerQuotient.mk N) i q x hx
    exact ⟨KrasnerQuotient.mk N (List.ofFn (NAryTuple.innerSlice x i)).prod,
      mem_krasnerCosetMulHyperop_iff.mpr ⟨_, h1, rfl⟩,
      mem_krasnerCosetMulHyperop_iff.mpr ⟨_, h2, congrArg (KrasnerQuotient.mk N) h3.symm⟩⟩

/-- `krasnerCosetMulHyperop N n` is associative across both `NAryHyperop` and `NaryHyperop`
for every ring `A` and arbitrary unit subgroup `N : Subgroup Aˣ`. -/
theorem krasnerCosetMulHyperop_isAssoc {A : Type*} [Ring A] (N : Subgroup Aˣ) (n : ℕ) :
    NAryHyperop.IsAssoc (krasnerCosetMulHyperop N n) ∧
      NaryHyperop.IsAssoc (krasnerCosetMulHyperop N n) := by
  have ha : NAryHyperop.IsAssoc (krasnerCosetMulHyperop N n) := by
    rw [NAryHyperop.isAssoc_iff]; intro q i j; ext z
    rw [mem_assocEval_krasnerCosetMulHyperop_iff N n q i z,
      mem_assocEval_krasnerCosetMulHyperop_iff N n q j z]
  exact ⟨ha, (isAssoc_iff_nAryHyperop_isAssoc _).mpr ha⟩

/-- Over a division ring `K`, when `N : Subgroup Kˣ` is normal, `krasnerCosetMulHyperop N n`
collapses to the singleton of `dornteGroupOp (KrasnerQuotient N) n`. -/
theorem krasnerCosetMulHyperop_eq_singleton_of_normal {K : Type*} [DivisionRing K]
    (N : Subgroup Kˣ) [N.Normal] (n : ℕ) (q : Fin n → KrasnerQuotient N) :
    let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
    krasnerCosetMulHyperop N n q = {dornteGroupOp (KrasnerQuotient N) n q} := by
  let _ : IsNormalUnitSubgroup N := isNormalUnitSubgroup_of_normal_divisionRing N
  ext z; simp only [mem_krasnerCosetMulHyperop_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← dornteGroupOp_apply K n x, krasnerQuotient_mk_dornteGroupOp N n x]
    congr 1; exact funext hx
  · rintro rfl
    have hrep : ∀ i : Fin n, ∃ a : K, KrasnerQuotient.mk N a = q i :=
      fun i ↦ KrasnerQuotient.mk_surjective N (q i)
    refine ⟨fun i ↦ (hrep i).choose, fun i ↦ (hrep i).choose_spec, ?_⟩
    rw [← dornteGroupOp_apply K n _, krasnerQuotient_mk_dornteGroupOp N n]
    congr 1; exact funext fun i ↦ ((hrep i).choose_spec).symm

/-- On the unit-coset quotient `Kˣ ⧸ N` of a division ring `K`, `dornteCosetHyperop N n` is
an $n$-ary hypergroup across both silos and collapses to `{dornteGroupOp (Kˣ ⧸ N) n q}` when
`[N.Normal]`. -/
theorem krasnerQuotient_divisionRing_unitCoset_isHypergroup {K : Type*} [DivisionRing K]
    (N : Subgroup Kˣ) [N.Normal] (n : ℕ) :
    NaryHyperop.IsHypergroup (dornteCosetHyperop N n) ∧
      NAryHyperop.IsTotal (dornteCosetHyperop N n) ∧
      NAryHyperop.IsAssoc (dornteCosetHyperop N n) ∧
      NAryHyperop.IsReproductive (dornteCosetHyperop N n) ∧
      ∀ q : Fin n → Kˣ ⧸ N, dornteCosetHyperop N n q = {dornteGroupOp (Kˣ ⧸ N) n q} :=
  ⟨dornteCosetHyperop_isHypergroup N n, dornteCosetHyperop_isTotal N n,
    dornteCosetHyperop_isAssoc N n, dornteCosetHyperop_isReproductive N n,
    dornteCosetHyperop_eq_singleton_of_normal N n⟩

/-- Non-degenerate witness: `Equiv.Perm (Fin 3)` modulo the order-2 non-normal subgroup
generated by `Equiv.swap 0 1` yields a genuinely multivalued, non-commutative ternary Dörnte
coset hypergroup across both silos. -/
theorem exists_dornteCosetHypergroup_noncomm_perm :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G),
      ¬ H.Normal ∧
      NaryHyperop.IsHypergroup (dornteCosetHyperop H 3) ∧
      NAryHyperop.IsTotal (dornteCosetHyperop H 3) ∧
      NAryHyperop.IsAssoc (dornteCosetHyperop H 3) ∧
      NAryHyperop.IsReproductive (dornteCosetHyperop H 3) ∧
      ¬ NaryHyperop.IsComm (dornteCosetHyperop H 3) ∧
      ¬ NAryHyperop.IsComm (dornteCosetHyperop H 3) ∧
      ∃ q : Fin 3 → G ⧸ H, (dornteCosetHyperop H 3 q).Nontrivial := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers s
  have hs2 : s ^ 2 = 1 := by ext x; fin_cases x <;> decide
  have hsinv : s⁻¹ = s := by ext x; fin_cases x <;> decide
  have htinv : t⁻¹ = t := by ext x; fin_cases x <;> decide
  have ht_s_t_not_mem : t * s * t⁻¹ ∉ H := by
    rw [Subgroup.mem_zpowers_iff_of_sq_eq_one hs2]
    rintro (h1 | hs)
    · have h0 : (t * s * t⁻¹) 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (· 0) h1
      revert h0; decide
    · have h0 : (t * s * t⁻¹) 0 = s 0 := congrArg (· 0) hs
      revert h0; decide
  have hnot_norm : ¬ H.Normal := fun hN ↦
    ht_s_t_not_mem (hN.conj_mem s (Subgroup.mem_zpowers s) t)
  have hmk_ne : (QuotientGroup.mk (s * t) : Equiv.Perm (Fin 3) ⧸ H) ≠ QuotientGroup.mk t := by
    intro h; rw [QuotientGroup.eq] at h
    exact ht_s_t_not_mem (by simpa [hsinv, htinv, mul_assoc] using h)
  let q : Fin 3 → Equiv.Perm (Fin 3) ⧸ H :=
    ![QuotientGroup.mk 1, QuotientGroup.mk t, QuotientGroup.mk 1]
  have hmem1 : QuotientGroup.mk t ∈ dornteCosetHyperop H 3 q := by
    refine mem_dornteCosetHyperop_iff.mpr ⟨![1, t, 1], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> rfl
    · simp [List.ofFn_succ]
  have hmem2 : QuotientGroup.mk (s * t) ∈ dornteCosetHyperop H 3 q := by
    refine mem_dornteCosetHyperop_iff.mpr ⟨![s, t, 1], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change QuotientGroup.mk s = (QuotientGroup.mk 1 : Equiv.Perm (Fin 3) ⧸ H)
        symm; rw [QuotientGroup.eq, inv_one, one_mul]; exact Subgroup.mem_zpowers s
      · rfl
      · rfl
    · simp [List.ofFn_succ]
  have hnontriv : (dornteCosetHyperop H 3 q).Nontrivial :=
    ⟨QuotientGroup.mk (s * t), hmem2, QuotientGroup.mk t, hmem1, hmk_ne⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hnot_comm_nAry : ¬ NAryHyperop.IsComm (dornteCosetHyperop H 3) := by
    intro hc
    have h2 : QuotientGroup.mk (s * t) ∈ dornteCosetHyperop H 3 (q ∘ σ) := by
      rw [NAryHyperop.isComm_iff.mp hc σ q]; exact hmem2
    rcases mem_dornteCosetHyperop_iff.mp h2 with ⟨x, hx, hzx⟩
    have hx0 : (QuotientGroup.mk (x 0) : Equiv.Perm (Fin 3) ⧸ H) = QuotientGroup.mk t := by
      simpa [q, hσ0] using hx 0
    have hx1 : (QuotientGroup.mk (x 1) : Equiv.Perm (Fin 3) ⧸ H) = QuotientGroup.mk 1 := by
      simpa [q, hσ1] using hx 1
    have hx2 : (QuotientGroup.mk (x 2) : Equiv.Perm (Fin 3) ⧸ H) = QuotientGroup.mk 1 := by
      simpa [q, hσ2] using hx 2
    rw [QuotientGroup.eq] at hx0 hx1 hx2
    have hmemH : t⁻¹ * x 0 * x 1 * x 2 ∈ H :=
      H.mul_mem (H.mul_mem (by simpa using H.inv_mem hx0) (by simpa using hx1)) (by simpa using hx2)
    have hmk_eq : (QuotientGroup.mk (List.ofFn x).prod : Equiv.Perm (Fin 3) ⧸ H) =
        QuotientGroup.mk t := by
      rw [show (List.ofFn x).prod = t * (t⁻¹ * x 0 * x 1 * x 2) by simp [List.ofFn_succ, mul_assoc]]
      exact quotientGroup_mk_mul_mem H t hmemH
    exact hmk_ne (hzx.trans hmk_eq)
  exact ⟨Equiv.Perm (Fin 3), inferInstance, H, hnot_norm,
    dornteCosetHyperop_isHypergroup H 3, dornteCosetHyperop_isTotal H 3,
    dornteCosetHyperop_isAssoc H 3, dornteCosetHyperop_isReproductive H 3,
    fun hc ↦ hnot_comm_nAry ((isComm_iff_nAryHyperop_isComm _).mp hc),
    hnot_comm_nAry, q, hnontriv⟩

/-- Non-degenerate witness: on `(Quaternion ℚ)ˣ`, the ternary Dörnte group operation is
associative across both silos and non-commutative across both silos. -/
theorem exists_dornteGroupOp_divisionRing_noncomm :
    ∃ (K : Type) (_ : DivisionRing K),
      NAryOp.IsAssoc (dornteGroupOp Kˣ 3) ∧
      NaryMulop.IsAssoc (dornteGroupOp Kˣ 3) ∧
      ¬ NAryOp.IsComm (dornteGroupOp Kˣ 3) ∧
      ¬ NaryMulop.IsComm (dornteGroupOp Kˣ 3) := by
  let qi : Quaternion ℚ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩
  let ui : (Quaternion ℚ)ˣ := Units.mk0 qi fun h ↦ by
    have := congrArg QuaternionAlgebra.imI h; norm_num [qi] at this
  let uj : (Quaternion ℚ)ˣ := Units.mk0 qj fun h ↦ by
    have := congrArg QuaternionAlgebra.imJ h; norm_num [qj] at this
  have hnot_comm_nAry : ¬ NAryOp.IsComm (dornteGroupOp (Quaternion ℚ)ˣ 3) := by
    intro hc
    have heq := NAryOp.isComm_iff.mp hc (Equiv.swap 0 1) ![ui, uj, 1]
    have hval := congrArg (fun u : (Quaternion ℚ)ˣ ↦ (u : Quaternion ℚ)) heq
    have hk_ne : (⟨0, 0, 0, 1⟩ : Quaternion ℚ) ≠ ⟨0, 0, 0, -1⟩ := fun h ↦ by
      have := congrArg QuaternionAlgebra.imK h; norm_num at this
    have hlhs : ((dornteGroupOp (Quaternion ℚ)ˣ 3 (![ui, uj, 1] ∘ Equiv.swap 0 1) :
        (Quaternion ℚ)ˣ) : Quaternion ℚ) = ⟨0, 0, 0, -1⟩ := by
      simp [dornteGroupOp_apply, List.ofFn_succ, ui, uj, qi, qj]
    have hrhs : ((dornteGroupOp (Quaternion ℚ)ˣ 3 ![ui, uj, 1] :
        (Quaternion ℚ)ˣ) : Quaternion ℚ) = ⟨0, 0, 0, 1⟩ := by
      simp [dornteGroupOp_apply, List.ofFn_succ, ui, uj, qi, qj]
    rw [hlhs, hrhs] at hval; exact hk_ne hval.symm
  exact ⟨Quaternion ℚ, inferInstance,
    dornteGroupOp_isAssoc (Quaternion ℚ)ˣ 3,
    dornteGroupOp_naryMulop_isAssoc (Quaternion ℚ)ˣ 3,
    hnot_comm_nAry, fun hc ↦ hnot_comm_nAry ((naryMulop_isComm_iff_nAryOp_isComm _).mp hc)⟩

/-- Non-degenerate Post-coset witness: the odd integers in
`Multiplicative ℤ →* Multiplicative (ZMod 2)` are closed under the ternary Dörnte operation
`dornteGroupOp (Multiplicative ℤ) 3` (and satisfy Post's `a ^ (3 - 1) = 1`), yet do not form a
binary subgroup since `1 ∉ φ ⁻¹' {a}`. -/
theorem exists_postTernaryCoset_not_subgroup :
    ∃ (G Q : Type) (_ : Group G) (_ : Group Q) (φ : G →* Q) (a : Q),
      a ^ (3 - 1) = 1 ∧
      (φ ⁻¹' {a}).Nonempty ∧
      NAryOp.liftSet (dornteGroupOp G 3) (fun _ ↦ φ ⁻¹' {a}) ⊆ φ ⁻¹' {a} ∧
      (1 : G) ∉ φ ⁻¹' {a} ∧
      ¬ ∃ H : Subgroup G, (H : Set G) = φ ⁻¹' {a} := by
  let φAdd : ℤ →+ ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  let φ : Multiplicative ℤ →* Multiplicative (ZMod 2) := φAdd.toMultiplicative
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have ha2 : a ^ (3 - 1) = 1 := by
    change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 2)) = Multiplicative.ofAdd 0
    congr 1
  have hne : (φ ⁻¹' {a}).Nonempty := ⟨Multiplicative.ofAdd (1 : ℤ), by simp [φ, φAdd, a]⟩
  have hclosed : NAryOp.liftSet (dornteGroupOp (Multiplicative ℤ) 3) (fun _ ↦ φ ⁻¹' {a}) ⊆
      φ ⁻¹' {a} :=
    postCoset_dornteGroupOp_liftSet_subset φ (by decide) ha2
  have hnot1 : (1 : Multiplicative ℤ) ∉ φ ⁻¹' {a} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, map_one]
    intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h
    revert h01; decide
  have hnot_sub : ¬ ∃ H : Subgroup (Multiplicative ℤ), (H : Set (Multiplicative ℤ)) =
      φ ⁻¹' {a} := by
    rintro ⟨H, hH⟩
    have h1 : (1 : Multiplicative ℤ) ∈ (H : Set (Multiplicative ℤ)) := H.one_mem
    rw [hH] at h1; exact hnot1 h1
  exact ⟨Multiplicative ℤ, Multiplicative (ZMod 2), inferInstance, inferInstance, φ, a,
    ha2, hne, hclosed, hnot1, hnot_sub⟩

end DivisionRingAndWitnesses

end Algebra.NAryHyperringSiloInterop

end
