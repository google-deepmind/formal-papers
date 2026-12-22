module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Grothendieck
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Locally Convex Direct Sums, Product Dual Support, and `1`-Summing `ℓ¹ → ℓ²`

Locally convex direct sums (`LocallyConvex.LCVSDirectSum`), product dual finite-support
factorization, and Grothendieck's `1`-summing inclusion `ℓ¹ → ℓ²` under standard Lean axioms.

## Main declarations

- `LocallyConvex.LCVSDirectSum`, `LocallyConvex.LCVSDirectSum.toDFinsupp`,
  `LocallyConvex.LCVSDirectSum.ofDFinsupp`,
  `LocallyConvex.LCVSDirectSum.support`,
  `LocallyConvex.LCVSDirectSum.toDFinsuppEquiv`,
  `LocallyConvex.LCVSDirectSum.iotaLinear`,
  `LocallyConvex.LCVSDirectSum.projLinear`,
  `LocallyConvex.LCVSDirectSum.liftLinear`,
  `LocallyConvex.LCVSDirectSum.instTopologicalSpace`,
  `LocallyConvex.LCVSDirectSum.iotaCLM`, `LocallyConvex.LCVSDirectSum.projCLM`,
  `LocallyConvex.LCVSDirectSum.liftCLM`,
  `LocallyConvex.LCVSDirectSum.liftCLMEquiv`,
  `LocallyConvex.LCVSDirectSum.instT2Space`,
  `LocallyConvex.LCVSDirectSum.finite_support_of_isVonNBounded`,
  `LocallyConvex.LCVSDirectSum.exists_finset_support_of_isVonNBounded`.
- `Pi.exists_finset_norm_eq_zero_of_clm_seminormed`, `Pi.exists_finset_ker_of_clm_normed`,
  `Pi.exists_finset_support_of_strongDual`, `Pi.exists_finset_support_of_tendsto_weakDual`.
- `lp.ofLECLM`, `lp.lpOneCountEquiv`, `lp.ofLECLM_one_two_summingENorm_le`,
  `lp.ofLECLM_one_two_summingENorm_lt_top`.
- `LocallyConvex.LCVSDirectSum.directSum_nat_real_witness`, `Pi.weakDual_nat_real_witness`,
  `lp.ofLECLM_one_two_real_witness`.

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise

namespace LocallyConvex

private def natPrefixRec {α : Type*} [Zero α] (step : ℕ → (ℕ → α) → α) : ℕ → α :=
  let pref : ℕ → ℕ → α := Nat.rec (fun _ ↦ 0) fun n prev k ↦ if k = n then step n prev else prev k
  fun n ↦ pref (n + 1) n

private lemma natPrefixRec_eq {α : Type*} [Zero α] (step : ℕ → (ℕ → α) → α)
    (hcongr : ∀ (n : ℕ) (f g : ℕ → α), (∀ m < n, f m = g m) → step n f = step n g) (n : ℕ) :
    natPrefixRec step n = step n (natPrefixRec step) := by
  let pref : ℕ → ℕ → α := Nat.rec (fun _ ↦ 0) fun m prev k ↦ if k = m then step m prev else prev k
  have hlt : ∀ {r k : ℕ}, k < r → pref r k = natPrefixRec step k := fun {r k} hkr ↦ by
    induction r with
    | zero => exact absurd hkr (Nat.not_lt_zero k)
    | succ r ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkr with h | rfl
      · change (if k = r then step r (pref r) else pref r k) = _; simp [Nat.ne_of_lt h, ih h]
      · rfl
  have hc : natPrefixRec step n = step n (pref n) := by
    change (if n = n then step n (pref n) else pref n n) = _; simp
  exact hc.trans (hcongr n (pref n) (natPrefixRec step) fun _ hm ↦ hlt hm)

/-! ### Part 1: Locally convex direct sums `LocallyConvex.LCVSDirectSum ι E` -/

/-- The locally convex direct sum $\bigoplus_{i \in \iota} E_i$ of a family of modules `E i`,
wrapping `Π₀ i : ι, E i` with the finest locally convex topology of its coordinate inclusions. -/
@[ext] structure LCVSDirectSum (ι : Type*) (E : ι → Type*) [∀ i, Zero (E i)] where
  /-- The underlying finitely supported dependent function `Π₀ i : ι, E i`. -/
  toDFinsupp : Π₀ i : ι, E i

namespace LCVSDirectSum
section Algebraic
variable {ι : Type*} {E : ι → Type*}

section Zero
variable [∀ i, Zero (E i)]
/-- Wrap `x : Π₀ i : ι, E i` in `LCVSDirectSum ι E`. -/
def ofDFinsupp (x : Π₀ i : ι, E i) : LCVSDirectSum ι E := ⟨x⟩

theorem ofDFinsupp_def (x : Π₀ i : ι, E i) : ofDFinsupp x = ⟨x⟩ := rfl

@[simp, grind =] theorem toDFinsupp_ofDFinsupp (x : Π₀ i : ι, E i) :
    (ofDFinsupp x).toDFinsupp = x := rfl

@[simp, grind =] theorem ofDFinsupp_toDFinsupp (x : LCVSDirectSum ι E) :
    ofDFinsupp x.toDFinsupp = x := rfl

theorem toDFinsupp_injective :
    Function.Injective (toDFinsupp : LCVSDirectSum ι E → (Π₀ i : ι, E i)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Coordinate evaluation `x i : E i` on `LCVSDirectSum ι E`. -/
instance instCoeFun : CoeFun (LCVSDirectSum ι E) (fun _ ↦ Π i : ι, E i) :=
  ⟨fun x ↦ ⇑x.toDFinsupp⟩

@[simp, grind =] theorem ofDFinsupp_apply (x : Π₀ i : ι, E i) (i : ι) : ofDFinsupp x i = x i := rfl

@[simp, grind =] theorem mk_apply (x : Π₀ i : ι, E i) (i : ι) :
    (⟨x⟩ : LCVSDirectSum ι E) i = x i := rfl

/-- Pointwise extensionality for `LCVSDirectSum ι E`. -/
theorem ext_iff_forall {x y : LCVSDirectSum ι E} : x = y ↔ ∀ i, x i = y i :=
  LCVSDirectSum.ext_iff.trans DFinsupp.ext_iff

/-- The finite support `{i | x i ≠ 0}` of `x : LCVSDirectSum ι E`. -/
def support [DecidableEq ι] [∀ i (y : E i), Decidable (y ≠ 0)]
    (x : LCVSDirectSum ι E) : Finset ι := x.toDFinsupp.support

theorem support_def [DecidableEq ι] [∀ i (y : E i), Decidable (y ≠ 0)]
    (x : LCVSDirectSum ι E) : x.support = x.toDFinsupp.support := rfl

@[simp, grind =] theorem mem_support_iff [DecidableEq ι] [∀ i (y : E i), Decidable (y ≠ 0)]
    {x : LCVSDirectSum ι E} {i : ι} : i ∈ x.support ↔ x i ≠ 0 :=
  DFinsupp.mem_support_toFun x.toDFinsupp i

/-- Every element of `LCVSDirectSum ι E` has finite coordinate support. -/
theorem finite_setOf_apply_ne_zero (x : LCVSDirectSum ι E) : {i : ι | x i ≠ 0}.Finite := by
  classical
  exact x.support.finite_toSet.subset fun _ hi ↦ Finset.mem_coe.mpr (mem_support_iff.mpr hi)

/-- Zero element of `LCVSDirectSum ι E`. -/
instance instZero : Zero (LCVSDirectSum ι E) := ⟨⟨0⟩⟩

@[simp, grind =] theorem toDFinsupp_zero : (0 : LCVSDirectSum ι E).toDFinsupp = 0 := rfl

@[simp, grind =] theorem zero_apply (i : ι) : (0 : LCVSDirectSum ι E) i = 0 := rfl

/-- `0` is the default inhabitant of `LCVSDirectSum ι E`. -/
instance instInhabited : Inhabited (LCVSDirectSum ι E) := ⟨0⟩
end Zero

section AddZeroClass
variable [∀ i, AddZeroClass (E i)]
/-- Pointwise addition on `LCVSDirectSum ι E`. -/
instance instAdd : Add (LCVSDirectSum ι E) := ⟨fun x y ↦ ⟨x.toDFinsupp + y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_add (x y : LCVSDirectSum ι E) :
    (x + y).toDFinsupp = x.toDFinsupp + y.toDFinsupp := rfl

@[simp, grind =] theorem add_apply (x y : LCVSDirectSum ι E) (i : ι) :
    (x + y) i = x i + y i := rfl
end AddZeroClass

section SMul
variable {R R₁ R₂ : Type*} [∀ i, Zero (E i)]
/-- Coordinatewise scalar multiplication on `LCVSDirectSum ι E`. -/
instance instSMul [∀ i, SMulZeroClass R (E i)] : SMul R (LCVSDirectSum ι E) :=
  ⟨fun r x ↦ ⟨r • x.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_smul [∀ i, SMulZeroClass R (E i)] (r : R)
    (x : LCVSDirectSum ι E) : (r • x).toDFinsupp = r • x.toDFinsupp := rfl

@[simp, grind =] theorem smul_apply [∀ i, SMulZeroClass R (E i)] (r : R)
    (x : LCVSDirectSum ι E) (i : ι) : (r • x) i = r • x i := rfl

/-- Scalar tower instance on `LCVSDirectSum ι E`. -/
instance instIsScalarTower [SMul R₁ R₂] [∀ i, SMulZeroClass R₁ (E i)]
    [∀ i, SMulZeroClass R₂ (E i)] [∀ i, IsScalarTower R₁ R₂ (E i)] :
    IsScalarTower R₁ R₂ (LCVSDirectSum ι E) :=
  ⟨fun r₁ r₂ x ↦ toDFinsupp_injective (smul_assoc r₁ r₂ x.toDFinsupp)⟩
end SMul

section AddCommMonoid
variable {R : Type*} [∀ i, AddCommMonoid (E i)]
/-- Additive commutative monoid structure on `LCVSDirectSum ι E`. -/
instance instAddCommMonoid : AddCommMonoid (LCVSDirectSum ι E) :=
  fast_instance% toDFinsupp_injective.addCommMonoid toDFinsupp toDFinsupp_zero toDFinsupp_add
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem sum_apply {α : Type*} (s : Finset α)
    (f : α → LCVSDirectSum ι E) (i : ι) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Module structure on `LCVSDirectSum ι E` over any semiring `R`. -/
instance instModule [Semiring R] [∀ i, Module R (E i)] : Module R (LCVSDirectSum ι E) :=
  fast_instance% toDFinsupp_injective.module R
    { toFun := toDFinsupp, map_zero' := toDFinsupp_zero, map_add' := fun _ _ ↦ rfl } toDFinsupp_smul

variable (R) in
/-- Canonical `R`-linear equivalence identifying `LCVSDirectSum ι E` with `Π₀ i, E i`. -/
def toDFinsuppEquiv [Semiring R] [∀ i, Module R (E i)] :
    LCVSDirectSum ι E ≃ₗ[R] (Π₀ i : ι, E i) where
  toFun := toDFinsupp; invFun := ofDFinsupp
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toDFinsuppEquiv_apply [Semiring R] [∀ i, Module R (E i)]
    (x : LCVSDirectSum ι E) : toDFinsuppEquiv R x = x.toDFinsupp := rfl

@[simp, grind =] theorem toDFinsuppEquiv_symm_apply [Semiring R] [∀ i, Module R (E i)]
    (x : Π₀ i : ι, E i) : (toDFinsuppEquiv (ι := ι) (E := E) R).symm x = ofDFinsupp x := rfl

variable (R) in
/-- Algebraic `i`-th coordinate projection `LCVSDirectSum ι E →ₗ[R] E i`. -/
def projLinear [Semiring R] [∀ i, Module R (E i)] (i : ι) :
    LCVSDirectSum ι E →ₗ[R] E i :=
  (DFinsupp.lapply (R := R) (M := E) i).comp (toDFinsuppEquiv R).toLinearMap

@[simp, grind =] theorem projLinear_apply [Semiring R] [∀ i, Module R (E i)] (i : ι)
    (x : LCVSDirectSum ι E) : projLinear R i x = x i := rfl

variable (R) in
/-- Algebraic `i`-th coordinate inclusion `E i →ₗ[R] LCVSDirectSum ι E`. -/
def iotaLinear [Semiring R] [∀ i, Module R (E i)] (i : ι) :
    E i →ₗ[R] LCVSDirectSum ι E :=
  let _ : DecidableEq ι := Classical.decEq ι
  (toDFinsuppEquiv R).symm.toLinearMap.comp (DFinsupp.lsingle (R := R) (M := E) i)

theorem iotaLinear_def [Semiring R] [∀ i, Module R (E i)] [DecidableEq ι] (i : ι) :
    iotaLinear (E := E) R i =
      (toDFinsuppEquiv R).symm.toLinearMap.comp (DFinsupp.lsingle (R := R) (M := E) i) := by
  ext v j
  have h1 : iotaLinear (E := E) R i v j = (@DFinsupp.single ι E _ (Classical.decEq ι) i v) j := rfl
  rw [h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toDFinsuppEquiv_symm_apply,
      ofDFinsupp_apply,
    DFinsupp.lsingle_apply]
  by_cases hj : i = j
  · subst hj; rw [@DFinsupp.single_eq_same ι E _ (Classical.decEq ι), DFinsupp.single_eq_same]
  · rw [@DFinsupp.single_eq_of_ne ι E _ (Classical.decEq ι) i j v (Ne.symm hj),
      DFinsupp.single_eq_of_ne (Ne.symm hj)]

@[simp, grind =] theorem iotaLinear_apply_same [Semiring R] [∀ i, Module R (E i)] (i : ι)
    (v : E i) : iotaLinear (E := E) R i v i = v := by classical rw [iotaLinear_def]; simp

theorem iotaLinear_apply_of_ne [Semiring R] [∀ i, Module R (E i)] {i j : ι} (v : E i)
    (hji : j ≠ i) : iotaLinear (E := E) R i v j = 0 := by
  classical
  rw [iotaLinear_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toDFinsuppEquiv_symm_apply,
    ofDFinsupp_apply, DFinsupp.lsingle_apply]; exact DFinsupp.single_eq_of_ne hji

@[simp] theorem projLinear_comp_iotaLinear_same [Semiring R] [∀ i, Module R (E i)] (i : ι) :
    (projLinear (E := E) R i).comp (iotaLinear (E := E) R i) = LinearMap.id := by
  ext v; exact iotaLinear_apply_same (R := R) i v

theorem iotaLinear_injective [Semiring R] [∀ i, Module R (E i)] (i : ι) :
    Function.Injective (iotaLinear (E := E) R i) :=
  Function.LeftInverse.injective (g := projLinear (E := E) R i) (iotaLinear_apply_same (R := R) i)

/-- `LCVSDirectSum ι E` is nontrivial whenever some summand `E i` is nontrivial. -/
theorem nontrivial_of_nontrivial [Semiring R] [∀ i, Module R (E i)] (i : ι) [Nontrivial (E i)] :
    Nontrivial (LCVSDirectSum ι E) := (iotaLinear_injective (R := R) i).nontrivial

/-- Every `x : LCVSDirectSum ι E` equals `∑ i ∈ s, iotaLinear R i (x i)` on any `Finset`
containing the nonzero coordinates of `x`. -/
theorem sum_iotaLinear_of_subset [Semiring R] [∀ i, Module R (E i)] {s : Finset ι}
    {x : LCVSDirectSum ι E} (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    ∑ i ∈ s, iotaLinear (E := E) R i (x i) = x := by
  refine ext_iff_forall.mpr fun j ↦ ?_; rw [sum_apply]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ iotaLinear_apply_of_ne (x i) hij.symm)
      (fun h ↦ absurd hj h), iotaLinear_apply_same]
  · rw [Finset.sum_eq_zero fun i hi ↦ iotaLinear_apply_of_ne (x i)
      fun h : j = i ↦ hj (h.symm ▸ hi)]
    by_contra hx; exact hj (hs j (Ne.symm hx))

/-- Every `x : LCVSDirectSum ι E` equals the sum over `x.support` of `iotaLinear`. -/
theorem sum_support_iotaLinear [Semiring R] [∀ i, Module R (E i)] [DecidableEq ι]
    [∀ i (y : E i), Decidable (y ≠ 0)] (x : LCVSDirectSum ι E) :
    ∑ i ∈ x.support, iotaLinear (E := E) R i (x i) = x :=
  sum_iotaLinear_of_subset fun _ hi ↦ mem_support_iff.mpr hi

/-- Algebraic coproduct universal map out of `LCVSDirectSum ι E`. -/
def liftLinear {F : Type*} [Semiring R] [∀ i, Module R (E i)] [AddCommMonoid F] [Module R F]
    (f : ∀ i, E i →ₗ[R] F) : LCVSDirectSum ι E →ₗ[R] F :=
  let _ : DecidableEq ι := Classical.decEq ι
  (DirectSum.toModule R ι F f).comp (toDFinsuppEquiv R).toLinearMap

@[simp, grind =] theorem liftLinear_iotaLinear {F : Type*} [Semiring R] [∀ i, Module R (E i)]
    [AddCommMonoid F] [Module R F] (f : ∀ i, E i →ₗ[R] F) (i : ι) (v : E i) :
    liftLinear f (iotaLinear (E := E) R i v) = f i v := by
  let _ : DecidableEq ι := Classical.decEq ι
  change DirectSum.toModule R ι F f
    (toDFinsuppEquiv R ((toDFinsuppEquiv R).symm (DFinsupp.lsingle (R := R) (M := E) i v))) = f i v
  rw [LinearEquiv.apply_symm_apply]; exact DirectSum.toModule_lof R i v

theorem liftLinear_eq_sum {F : Type*} [Semiring R] [∀ i, Module R (E i)] [AddCommMonoid F]
    [Module R F] (f : ∀ i, E i →ₗ[R] F) {s : Finset ι} {x : LCVSDirectSum ι E}
    (hs : ∀ i, x i ≠ 0 → i ∈ s) : liftLinear f x = ∑ i ∈ s, f i (x i) := by
  conv_lhs => rw [← sum_iotaLinear_of_subset (R := R) hs, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ liftLinear_iotaLinear f i (x i)
end AddCommMonoid

section AddCommGroup
variable [∀ i, AddCommGroup (E i)]
/-- Pointwise negation on `LCVSDirectSum ι E`. -/
instance instNeg : Neg (LCVSDirectSum ι E) := ⟨fun x ↦ ⟨-x.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_neg (x : LCVSDirectSum ι E) :
    (-x).toDFinsupp = -x.toDFinsupp := rfl

@[simp, grind =] theorem neg_apply (x : LCVSDirectSum ι E) (i : ι) : (-x) i = -x i := rfl

/-- Pointwise subtraction on `LCVSDirectSum ι E`. -/
instance instSub : Sub (LCVSDirectSum ι E) := ⟨fun x y ↦ ⟨x.toDFinsupp - y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_sub (x y : LCVSDirectSum ι E) :
    (x - y).toDFinsupp = x.toDFinsupp - y.toDFinsupp := rfl

@[simp, grind =] theorem sub_apply (x y : LCVSDirectSum ι E) (i : ι) :
    (x - y) i = x i - y i := rfl

/-- Additive commutative group structure on `LCVSDirectSum ι E`. -/
instance instAddCommGroup : AddCommGroup (LCVSDirectSum ι E) :=
  fast_instance% toDFinsupp_injective.addCommGroup toDFinsupp toDFinsupp_zero toDFinsupp_add
    toDFinsupp_neg toDFinsupp_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end AddCommGroup
end Algebraic

section Topology
variable {ι : Type*} {E : ι → Type*}

section RealBase
variable [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
/-- The locally convex direct sum topology via `TauCeti.finalLocallyConvexTopology`. -/
instance instTopologicalSpace : TopologicalSpace (LCVSDirectSum ι E) :=
  TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i

theorem topologicalSpace_def :
    (instTopologicalSpace : TopologicalSpace (LCVSDirectSum ι E)) =
      TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i := rfl

omit [∀ i, TopologicalSpace (E i)] in
/-- Restricting `iotaLinear 𝕜 i` to `ℝ` agrees identically with `iotaLinear ℝ i`. -/
theorem iotaLinear_restrictScalars_eq {𝕜 : Type*} [RCLike 𝕜] [∀ i, Module 𝕜 (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] (i : ι) :
    (iotaLinear (E := E) 𝕜 i).restrictScalars ℝ = iotaLinear (E := E) ℝ i := by
  ext v j; change iotaLinear (E := E) 𝕜 i v j = iotaLinear (E := E) ℝ i v j
  by_cases hj : j = i
  · subst hj; rw [iotaLinear_apply_same, iotaLinear_apply_same]
  · rw [iotaLinear_apply_of_ne v hj, iotaLinear_apply_of_ne v hj]

/-- `LCVSDirectSum ι E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LCVSDirectSum ι E) :=
  inferInstanceAs <| @IsTopologicalAddGroup (LCVSDirectSum ι E)
    (TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i) _

/-- Scalar multiplication by `ℝ` is jointly continuous on `LCVSDirectSum ι E`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LCVSDirectSum ι E) :=
  inferInstanceAs <| @ContinuousSMul ℝ (LCVSDirectSum ι E) _ _
    (TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i)

/-- `LCVSDirectSum ι E` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (LCVSDirectSum ι E) :=
  inferInstanceAs <| @LocallyConvexSpace ℝ (LCVSDirectSum ι E) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i)

/-- Every canonical coordinate inclusion `iotaLinear ℝ i` is continuous. -/
@[continuity, fun_prop] theorem continuous_iotaLinear_real (i : ι) :
    Continuous (iotaLinear (E := E) ℝ i) :=
  TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ iotaLinear (E := E) ℝ j) i
end RealBase

section RCLikeTopology
variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
/-- `LCVSDirectSum ι E` is locally convex over any `[RCLike 𝕜]`. -/
instance instLocallyConvexSpace : LocallyConvexSpace 𝕜 (LCVSDirectSum ι E) :=
  TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance

/-- Joint continuity of scalar multiplication by `𝕜` on `LCVSDirectSum ι E`. -/
instance instContinuousSMul [∀ i, ContinuousSMul 𝕜 (E i)] :
    ContinuousSMul 𝕜 (LCVSDirectSum ι E) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (fun i ↦ iotaLinear (E := E) ℝ i)
    fun i c x ↦ by
      rw [← iotaLinear_restrictScalars_eq (𝕜 := 𝕜) i]
      exact (iotaLinear (E := E) 𝕜 i).map_smul c x

variable (𝕜) in
/-- Continuous `𝕜`-linear `i`-th coordinate inclusion `E i →L[𝕜] LCVSDirectSum ι E`. -/
def iotaCLM (i : ι) : E i →L[𝕜] LCVSDirectSum ι E where
  toLinearMap := iotaLinear (E := E) 𝕜 i
  cont := by
    change Continuous (iotaLinear (E := E) 𝕜 i : E i → LCVSDirectSum ι E)
    have heq : (iotaLinear (E := E) 𝕜 i : E i → LCVSDirectSum ι E) =
        iotaLinear (E := E) ℝ i := congrArg DFunLike.coe (iotaLinear_restrictScalars_eq (𝕜 := 𝕜) i)
    rw [heq]; exact continuous_iotaLinear_real i

theorem iotaCLM_def (i : ι) : (iotaCLM (E := E) 𝕜 i).toLinearMap = iotaLinear (E := E) 𝕜 i := rfl

@[simp, grind =] theorem iotaCLM_apply_same (i : ι) (v : E i) : iotaCLM (E := E) 𝕜 i v i = v :=
  iotaLinear_apply_same (R := 𝕜) i v

theorem iotaCLM_apply_of_ne {i j : ι} (v : E i) (hji : j ≠ i) :
    iotaCLM (E := E) 𝕜 i v j = 0 := iotaLinear_apply_of_ne (R := 𝕜) v hji

theorem iotaCLM_injective (i : ι) : Function.Injective (iotaCLM (E := E) 𝕜 i) :=
  iotaLinear_injective (R := 𝕜) i

/-- Universal continuity criterion for `𝕜`-linear maps out of `LCVSDirectSum ι E`. -/
theorem continuous_iff_continuous_comp {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (g : LCVSDirectSum ι E →ₗ[𝕜] F) :
    Continuous g ↔ ∀ i, Continuous (g ∘ iotaCLM (E := E) 𝕜 i) := by
  have hfun : (fun i ↦ iotaLinear (E := E) ℝ i) =
      fun i ↦ (iotaLinear (E := E) 𝕜 i).restrictScalars ℝ :=
    funext fun i ↦ (iotaLinear_restrictScalars_eq (𝕜 := 𝕜) i).symm
  change @Continuous (LCVSDirectSum ι E) F
    (TauCeti.finalLocallyConvexTopology fun i ↦ iotaLinear (E := E) ℝ i) _ g ↔ _
  rw [hfun, TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- **Universal Property of `LCVSDirectSum`**: every family `f : ∀ i, E i →L[𝕜] F` glues
uniquely to `liftCLM f : LCVSDirectSum ι E →L[𝕜] F`. -/
def liftCLM {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (f : ∀ i, E i →L[𝕜] F) : LCVSDirectSum ι E →L[𝕜] F where
  toLinearMap := liftLinear fun i ↦ (f i).toLinearMap
  cont := (continuous_iff_continuous_comp (𝕜 := 𝕜) _).mpr fun i ↦ by
    have hcomp : (liftLinear fun j ↦ (f j).toLinearMap) ∘ iotaCLM (E := E) 𝕜 i = f i := by
      ext v; exact liftLinear_iotaLinear (fun j ↦ (f j).toLinearMap) i v
    rw [hcomp]; exact (f i).continuous

theorem liftCLM_def {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (f : ∀ i, E i →L[𝕜] F) : (liftCLM f).toLinearMap = liftLinear fun i ↦ (f i).toLinearMap := rfl

@[simp, grind =] theorem liftCLM_iotaCLM {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (f : ∀ i, E i →L[𝕜] F) (i : ι) (v : E i) :
    liftCLM f (iotaCLM (E := E) 𝕜 i v) = f i v :=
  liftLinear_iotaLinear (fun j ↦ (f j).toLinearMap) i v

@[simp] theorem liftCLM_comp_iotaCLM {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (f : ∀ i, E i →L[𝕜] F) (i : ι) :
    (liftCLM f).comp (iotaCLM (E := E) 𝕜 i) = f i := by ext v; exact liftCLM_iotaCLM f i v

theorem liftCLM_eq_sum {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (f : ∀ i, E i →L[𝕜] F) {s : Finset ι}
    {x : LCVSDirectSum ι E} (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    liftCLM f x = ∑ i ∈ s, f i (x i) := liftLinear_eq_sum (fun i ↦ (f i).toLinearMap) hs

/-- Uniqueness of `liftCLM` via agreement on every `iotaCLM 𝕜 i`. -/
theorem ext_iotaCLM {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {T S : LCVSDirectSum ι E →L[𝕜] F}
    (h : ∀ i, T.comp (iotaCLM (E := E) 𝕜 i) = S.comp (iotaCLM (E := E) 𝕜 i)) : T = S := by
  classical
  ext x; rw [← sum_support_iotaLinear (R := 𝕜) x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (h i) (x i)

theorem liftCLM_unique {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] (f : ∀ i, E i →L[𝕜] F) (T : LCVSDirectSum ι E →L[𝕜] F)
    (hT : ∀ i, T.comp (iotaCLM (E := E) 𝕜 i) = f i) : T = liftCLM f :=
  ext_iotaCLM fun i ↦ (hT i).trans (liftCLM_comp_iotaCLM f i).symm

variable (𝕜 E) in
/-- Linear equivalence `(∀ i, E i →L[𝕜] F) ≃ₗ[𝕜] (LCVSDirectSum ι E →L[𝕜] F)`. -/
def liftCLMEquiv (F : Type*) [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F] :
    (∀ i, E i →L[𝕜] F) ≃ₗ[𝕜] (LCVSDirectSum ι E →L[𝕜] F) :=
  let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  { toFun := liftCLM, invFun := fun T i ↦ T.comp (iotaCLM (E := E) 𝕜 i)
    left_inv := fun f ↦ funext fun i ↦ liftCLM_comp_iotaCLM f i
    right_inv := fun T ↦ (liftCLM_unique _ T fun _ ↦ rfl).symm
    map_add' := fun _ _ ↦ ext_iotaCLM fun _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ ext_iotaCLM fun _ ↦ by ext; simp }

@[simp, grind =] theorem liftCLMEquiv_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] (f : ∀ i, E i →L[𝕜] F) : liftCLMEquiv (E := E) 𝕜 F f =
      (let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜; liftCLM f) := rfl

@[simp, grind =] theorem liftCLMEquiv_symm_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F] (T : LCVSDirectSum ι E →L[𝕜] F)
    (i : ι) : (liftCLMEquiv (E := E) 𝕜 F).symm T i = T.comp (iotaCLM (E := E) 𝕜 i) := rfl

variable (𝕜) in
/-- Continuous `𝕜`-linear `i`-th coordinate projection `LCVSDirectSum ι E →L[𝕜] E i`. -/
def projCLM (i : ι) [IsTopologicalAddGroup (E i)] [ContinuousSMul ℝ (E i)]
    [LocallyConvexSpace ℝ (E i)] : LCVSDirectSum ι E →L[𝕜] E i where
  toLinearMap := projLinear (E := E) 𝕜 i
  cont := (continuous_iff_continuous_comp (𝕜 := 𝕜) (projLinear (E := E) 𝕜 i)).mpr fun j ↦ by
    by_cases hij : i = j
    · subst hij
      have hid : (projLinear (E := E) 𝕜 i ∘ iotaCLM (E := E) 𝕜 i) = id := funext fun v ↦ by simp
      rw [hid]; exact continuous_id
    · have hzero : (projLinear (E := E) 𝕜 i ∘ iotaCLM (E := E) 𝕜 j) = fun _ ↦ 0 :=
        funext fun v ↦ iotaCLM_apply_of_ne (𝕜 := 𝕜) v hij
      rw [hzero]; exact continuous_const

theorem projCLM_def (i : ι) [IsTopologicalAddGroup (E i)] [ContinuousSMul ℝ (E i)]
    [LocallyConvexSpace ℝ (E i)] : (projCLM (E := E) 𝕜 i).toLinearMap = projLinear (E := E) 𝕜 i :=
  rfl

@[simp, grind =] theorem projCLM_apply (i : ι) [IsTopologicalAddGroup (E i)]
    [ContinuousSMul ℝ (E i)] [LocallyConvexSpace ℝ (E i)] (x : LCVSDirectSum ι E) :
    projCLM (E := E) 𝕜 i x = x i := rfl

@[simp] theorem projCLM_comp_iotaCLM_same (i : ι) [IsTopologicalAddGroup (E i)]
    [ContinuousSMul ℝ (E i)] [LocallyConvexSpace ℝ (E i)] :
    (projCLM (E := E) 𝕜 i).comp (iotaCLM (E := E) 𝕜 i) = ContinuousLinearMap.id 𝕜 (E i) := by
  ext v; simp

theorem projCLM_comp_iotaCLM_of_ne {i j : ι} [IsTopologicalAddGroup (E i)]
    [ContinuousSMul ℝ (E i)] [LocallyConvexSpace ℝ (E i)] (hij : i ≠ j) :
    (projCLM (E := E) 𝕜 i).comp (iotaCLM (E := E) 𝕜 j) = 0 := by
  ext v; simp [iotaCLM_apply_of_ne (𝕜 := 𝕜) v hij]

/-- Canonical continuous `𝕜`-linear inclusion from `LCVSDirectSum ι E` into `Π i, E i`. -/
def toPiCLM [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] : LCVSDirectSum ι E →L[𝕜] (Π i, E i) where
  toFun x i := x i; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ (projCLM (E := E) 𝕜 i).continuous

@[simp, grind =] theorem toPiCLM_apply [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
    (x : LCVSDirectSum ι E) (i : ι) : toPiCLM (𝕜 := 𝕜) x i = x i := rfl
end RCLikeTopology

section SeparationAndBoundedness
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, TopologicalSpace (E i)]

/-- When every `E i` is a Hausdorff locally convex real TVS, `LCVSDirectSum ι E` has
`SeparatingDual ℝ`. -/
instance instSeparatingDualReal [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] :
    SeparatingDual ℝ (LCVSDirectSum ι E) where
  exists_ne_zero' x hx := by
    have hex : ∃ i, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (ext_iff_forall.mpr hall)
    obtain ⟨i, hxi⟩ := hex; obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hxi
    exact ⟨φ.comp (projCLM (E := E) ℝ i), by simpa using hφ⟩

/-- When every `E i` is a Hausdorff locally convex real TVS, `LCVSDirectSum ι E` is
`T2Space`. -/
instance instT2Space [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] :
    T2Space (LCVSDirectSum ι E) := SeparatingDual.t2Space (R := ℝ)

/-- **Finite-Support Rigidity of Bounded Sets in Locally Convex Direct Sums**: every von Neumann
bounded subset `K` of `LCVSDirectSum ι E` has `{i : ι | ∃ x ∈ K, x i ≠ 0}.Finite`. -/
theorem finite_support_of_isVonNBounded [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    {𝕜 : Type*} [RCLike 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)]
    {K : Set (LCVSDirectSum ι E)} (hK : IsVonNBounded 𝕜 K) :
    {i : ι | ∃ x ∈ K, x i ≠ 0}.Finite := by
  classical
  have hKR : IsVonNBounded ℝ K := hK.restrict_scalars ℝ
  by_contra hinf
  have hstep : ∀ S : Finset ι, ∃ p : ι × LCVSDirectSum ι E,
      p.1 ∉ S ∧ p.2 ∈ K ∧ p.2 p.1 ≠ 0 := fun S ↦ by
    obtain ⟨i, ⟨x, hxK, hxi⟩, hiS⟩ := ((Set.not_finite.mp hinf).sdiff S.finite_toSet).nonempty
    exact ⟨(i, x), fun h ↦ hiS (Finset.mem_coe.mpr h), hxK, hxi⟩
  let nextPair (S : Finset ι) := Classical.choose (hstep S)
  let accSupp : ℕ → Finset ι := Nat.rec ∅ fun _ S ↦ S ∪ (nextPair S).2.support
  let idx (n : ℕ) := (nextPair (accSupp n)).1
  let xSeq (n : ℕ) := (nextPair (accSupp n)).2
  have hxK (n : ℕ) : xSeq n ∈ K := (Classical.choose_spec (hstep (accSupp n))).2.1
  have hne (n : ℕ) : xSeq n (idx n) ≠ 0 := (Classical.choose_spec (hstep (accSupp n))).2.2
  have hnot_acc (n : ℕ) : idx n ∉ accSupp n := (Classical.choose_spec (hstep (accSupp n))).1
  have hsupp_sub : ∀ {m n : ℕ}, m < n → (xSeq m).support ⊆ accSupp n := fun {m n} hmn ↦ by
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
                   exacts [(ih h).trans Finset.subset_union_left, Finset.subset_union_right]
  have hvanish : ∀ {m n : ℕ}, m < n → xSeq m (idx n) = 0 := fun hmn ↦
    by_contra fun hnz ↦ hnot_acc _ (hsupp_sub hmn (mem_support_iff.mpr hnz))
  have hinj : Function.Injective idx := fun a b hab ↦ by_contra fun hab_ne ↦
    (lt_or_gt_of_ne hab_ne).elim (fun hlt ↦ hne a (hab ▸ hvanish hlt))
      fun hgt ↦ hne b (hab.symm ▸ hvanish hgt)
  choose ψ hψ_one using fun n ↦ SeparatingDual.exists_eq_one (R := ℝ) (hne n)
  let coeff : ℕ → ℝ := natPrefixRec fun n prev ↦
    ((n : ℝ) + 1) - ∑ m ∈ Finset.range n, prev m * ψ m (xSeq n (idx m))
  have hcoeff_eq : ∀ n : ℕ, coeff n = ((n : ℝ) + 1) -
      ∑ m ∈ Finset.range n, coeff m * ψ m (xSeq n (idx m)) :=
    natPrefixRec_eq _ fun n _ _ hfg ↦ congrArg (((n : ℝ) + 1) - ·)
      (Finset.sum_congr rfl fun m hm ↦ by rw [hfg m (Finset.mem_range.mp hm)])
  let f : ∀ i : ι, E i →L[ℝ] ℝ := fun i ↦
    if h : ∃ n : ℕ, idx n = i then coeff (Classical.choose h) •
      (Classical.choose_spec h ▸ ψ (Classical.choose h) : StrongDual ℝ (E i)) else 0
  have hcast_eq : ∀ {k n : ℕ} (hk : idx k = idx n) (_ : k = n),
      (hk ▸ ψ k : StrongDual ℝ (E (idx n))) = ψ n := by rintro k _ hk rfl; rfl
  have hf_idx_apply : ∀ (n : ℕ) (v : E (idx n)), f (idx n) v = coeff n * ψ n v := fun n v ↦ by
    dsimp only [f]; split_ifs with hex
    · have hch : Classical.choose hex = n := hinj (Classical.choose_spec hex)
      change coeff (Classical.choose hex) •
        (Classical.choose_spec hex ▸ ψ (Classical.choose hex) : StrongDual ℝ (E (idx n))) v = _
      rw [hcast_eq (Classical.choose_spec hex) hch, hch, smul_eq_mul]
    · exact absurd ⟨n, rfl⟩ hex
  let Φ : StrongDual ℝ (LCVSDirectSum ι E) := liftCLM f
  have hΦ_eval : ∀ n : ℕ, Φ (xSeq n) = (n : ℝ) + 1 := fun n ↦ by
    let S : Finset ι := (xSeq n).support ∪ (Finset.range (n + 1)).image idx
    have hS : ∀ i, xSeq n i ≠ 0 → i ∈ S :=
      fun i hi ↦ Finset.mem_union_left _ (mem_support_iff.mpr hi)
    rw [show Φ (xSeq n) = liftCLM f (xSeq n) from rfl, liftCLM_eq_sum f hS]
    have houtside : ∀ i ∈ S, i ∉ (Finset.range (n + 1)).image idx → f i (xSeq n i) = 0 := by
      intro i _ hi_not; dsimp only [f]; split_ifs with hex
      · rcases hex with ⟨m, rfl⟩
        rw [hvanish (by_contra fun hle ↦ hi_not (Finset.mem_image_of_mem idx
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))), map_zero]
      · exact rfl
    rw [← Finset.sum_subset Finset.subset_union_right houtside,
      Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    simp_rw [hf_idx_apply]; rw [Finset.sum_range_succ, hψ_one n, mul_one, hcoeff_eq n]; ring
  obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hKR.image Φ)
  obtain ⟨N, hNR⟩ := exists_nat_gt R
  have hle : ‖Φ (xSeq N)‖ ≤ R := hR _ (mem_image_of_mem Φ (hxK N))
  rw [hΦ_eval N, Real.norm_of_nonneg (by positivity)] at hle; linarith

/-- Finset packaging of `finite_support_of_isVonNBounded`. -/
theorem exists_finset_support_of_isVonNBounded [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    {𝕜 : Type*} [RCLike 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)]
    {K : Set (LCVSDirectSum ι E)} (hK : IsVonNBounded 𝕜 K) :
    ∃ S : Finset ι, ∀ x ∈ K, ∀ i ∉ S, x i = 0 := by
  have hfin := finite_support_of_isVonNBounded hK
  exact ⟨hfin.toFinset, fun x hx i hi ↦ by_contra fun hne ↦ hi (hfin.mem_toFinset.mpr ⟨x, hx, hne⟩)⟩
end SeparationAndBoundedness
end Topology
end LCVSDirectSum
end LocallyConvex

/-! ### Part 2: Product dual finite-support factorization -/

namespace Pi

open LocallyConvex

section ProductDualSupport
/-- **Finite-Coordinate Kernel Factorization on Topological Products**: any `T : (Π i, E i) →L[𝕜] F`
into a seminormed `𝕜`-space `F` satisfies `‖T y‖ = 0` outside a finite coordinate set `S`. -/
theorem exists_finset_norm_eq_zero_of_clm_seminormed {ι 𝕜 : Type*} {E : ι → Type*} {F : Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : (Π i, E i) →L[𝕜] F) :
    ∃ S : Finset ι, ∀ y : (Π i, E i), (∀ i ∈ S, y i = 0) → ‖T y‖ = 0 := by
  have hpre : T ⁻¹' Metric.ball (0 : F) 1 ∈ 𝓝 (0 : Π i, E i) :=
    T.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : F) one_pos)
  rw [nhds_pi, Filter.mem_pi] at hpre; obtain ⟨I, hI_fin, U, hU_nhds, hIU⟩ := hpre
  refine ⟨hI_fin.toFinset, fun y hy ↦ by_contra fun hTy ↦ ?_⟩
  have hnorm_pos : 0 < ‖T y‖ := (norm_nonneg (T y)).lt_of_ne' hTy
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ‖T y‖⁻¹
  have hcy_mem : c • y ∈ I.pi U := fun i hi ↦ by
    change c • y i ∈ U i
    rw [hy i (hI_fin.mem_toFinset.mpr hi), smul_zero]; exact mem_of_mem_nhds (hU_nhds i)
  have hlt_one : ‖T (c • y)‖ < 1 := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hIU hcy_mem
  have hgt_one : 1 < ‖T (c • y)‖ := by
    rw [map_smul, norm_smul]; exact (inv_lt_iff_one_lt_mul₀ hnorm_pos).mp hc
  linarith

/-- **Finite-Coordinate Kernel Factorization on Topological Products**: any `T : (Π i, E i) →L[𝕜] F`
into a Hausdorff seminormed `𝕜`-space `F` vanishes on `{y | ∀ i ∈ S, y i = 0}` for some `S`. -/
theorem exists_finset_ker_of_clm_normed {ι 𝕜 : Type*} {E : ι → Type*} {F : Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [T2Space F]
    (T : (Π i, E i) →L[𝕜] F) :
    ∃ S : Finset ι, ∀ y : (Π i, E i), (∀ i ∈ S, y i = 0) → T y = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_norm_eq_zero_of_clm_seminormed T
  refine ⟨S, fun y hy ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨U, V, hUo, _, hTyU, h0V, hdisj⟩ := t2_separation hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo (T y) hTyU
  exact Set.disjoint_left.mp hdisj
    (hrU (by rw [Metric.mem_ball, dist_zero_left, hS y hy]; exact hr)) h0V

/-- Every continuous linear functional `φ : StrongDual 𝕜 (Π i, E i)` vanishes outside a `Finset`. -/
theorem exists_finset_support_of_strongDual {ι 𝕜 : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] (φ : StrongDual 𝕜 (Π i, E i)) :
    ∃ S : Finset ι, ∀ y : (Π i, E i), (∀ i ∈ S, y i = 0) → φ y = 0 :=
  exists_finset_ker_of_clm_normed φ

/-- **Uniform Finite-Support Factorization for Weak-$*$ Null Dual Sequences on Products**: if
`χ : ℕ → StrongDual 𝕜 (Π i, E i)` converges weak-$*$ to `0`, then all `χ n` vanish outside one
common `S : Finset ι`. -/
theorem exists_finset_support_of_tendsto_weakDual {ι 𝕜 : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, TopologicalSpace (E i)] {χ : ℕ → StrongDual 𝕜 (Π i, E i)}
    (hχ : Tendsto (StrongDual.toWeakDual ∘ χ) atTop (𝓝 0)) :
    ∃ S : Finset ι, ∀ (n : ℕ) (y : Π i, E i), (∀ i ∈ S, y i = 0) → χ n y = 0 := by
  classical
  have hpt : ∀ y : (Π i, E i), Tendsto (fun n ↦ χ n y) atTop (𝓝 0) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.mp hχ
  choose S_of hS_of using fun n ↦ exists_finset_support_of_strongDual (χ n)
  let suppSet : Set ι := {i : ι | ∃ (n : ℕ) (v : E i), χ n (Pi.single i v) ≠ 0}
  have hsupp_fin : suppSet.Finite := by
    by_contra hinf
    have hstep : ∀ (N : ℕ) (F : Finset ι),
        ∃ p : ℕ × ι × (Π i, E i), N ≤ p.1 ∧ p.2.1 ∉ F ∧
          (∀ j ≠ p.2.1, p.2.2 j = 0) ∧ χ p.1 p.2.2 ≠ 0 := fun N F ↦ by
      let A : Finset ι := F ∪ (Finset.range N).biUnion S_of
      obtain ⟨i, ⟨n, v, hnv⟩, hiA⟩ := ((Set.not_finite.mp hinf).sdiff A.finite_toSet).nonempty
      have hn_ge : N ≤ n := by_contra fun hlt ↦ hiA (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (not_le.mp hlt), by_contra fun hi_not ↦
          hnv (hS_of n (Pi.single i v) fun j hj ↦
            Pi.single_eq_of_ne (fun h : j = i ↦ hi_not (h ▸ hj)) v)⟩)))
      exact ⟨(n, i, Pi.single i v), hn_ge,
        fun hiF ↦ hiA (Finset.mem_coe.mpr (Finset.mem_union_left _ hiF)),
        fun j hji ↦ Pi.single_eq_of_ne hji v, hnv⟩
    let chooseStep (N : ℕ) (F : Finset ι) := Classical.choose (hstep N F)
    let state : ℕ → ℕ × Finset ι := Nat.rec (0, ∅) fun _ st ↦
      let p := chooseStep st.1 st.2; (p.1 + 1, insert p.2.1 (st.2 ∪ S_of p.1))
    let nSeq (k : ℕ) := (chooseStep (state k).1 (state k).2).1
    let idx (k : ℕ) := (chooseStep (state k).1 (state k).2).2.1
    let zSeq (k : ℕ) := (chooseStep (state k).1 (state k).2).2.2
    have hspec (k : ℕ) := Classical.choose_spec (hstep (state k).1 (state k).2)
    have hidx_not (k : ℕ) : idx k ∉ (state k).2 := (hspec k).2.1
    have hz_other (k : ℕ) : ∀ j ≠ idx k, zSeq k j = 0 := (hspec k).2.2.1
    have hχz_ne (k : ℕ) : χ (nSeq k) (zSeq k) ≠ 0 := (hspec k).2.2.2
    have hstate_snd (k : ℕ) : (state (k + 1)).2 = insert (idx k) ((state k).2 ∪ S_of (nSeq k)) :=
      rfl
    have hn_strict : StrictMono nSeq :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hspec (k + 1)).1
    have hmono_snd : Monotone (fun k ↦ (state k).2) := monotone_nat_of_le_succ fun k ↦ by
      rw [hstate_snd k]; exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have hidx_mem_succ (k : ℕ) : idx k ∈ (state (k + 1)).2 := by
      rw [hstate_snd k]; exact Finset.mem_insert_self _ _
    have hSn_sub_succ (k : ℕ) : S_of (nSeq k) ⊆ (state (k + 1)).2 := by
      rw [hstate_snd k]; exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have hinj : Function.Injective idx := fun a b hab ↦ by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ hidx_not b (hab ▸ hmono_snd (Nat.succ_le_of_lt hlt) (hidx_mem_succ a)))
        fun hgt ↦ hidx_not a (hab.symm ▸ hmono_snd (Nat.succ_le_of_lt hgt) (hidx_mem_succ b))
    let nextScale (k : ℕ) (prev : ℕ → 𝕜) : 𝕜 := Classical.choose (NormedField.exists_lt_norm 𝕜
      ((1 + ‖∑ m ∈ Finset.range k, prev m * χ (nSeq k) (zSeq m)‖) / ‖χ (nSeq k) (zSeq k)‖))
    let scale : ℕ → 𝕜 := natPrefixRec nextScale
    have hscale_gt : ∀ k : ℕ, (1 + ‖∑ m ∈ Finset.range k, scale m * χ (nSeq k) (zSeq m)‖) /
        ‖χ (nSeq k) (zSeq k)‖ < ‖scale k‖ := fun k ↦ by
      have hk := natPrefixRec_eq nextScale (fun r f g hfg ↦ by
        have hsum : ∑ m ∈ Finset.range r, f m * χ (nSeq r) (zSeq m) =
            ∑ m ∈ Finset.range r, g m * χ (nSeq r) (zSeq m) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [hfg m (Finset.mem_range.mp hm)]
        dsimp only [nextScale]; rw [hsum]) k
      change _ < ‖natPrefixRec nextScale k‖; rw [hk]
      exact Classical.choose_spec (NormedField.exists_lt_norm 𝕜 _)
    let y : Π i, E i := fun i ↦
      if h : ∃ k : ℕ, idx k = i then scale (Classical.choose h) • zSeq (Classical.choose h) i else 0
    have hy_decomp : ∀ k : ℕ,
        χ (nSeq k) y = ∑ m ∈ Finset.range (k + 1), scale m * χ (nSeq k) (zSeq m) := fun k ↦ by
      let yTrunc : Π i, E i := ∑ m ∈ Finset.range (k + 1), scale m • zSeq m
      have hdiff_zero : ∀ i ∈ S_of (nSeq k), (y - yTrunc) i = 0 := fun i hi ↦ by
        rw [Pi.sub_apply, sub_eq_zero]
        have hyT : yTrunc i = ∑ m ∈ Finset.range (k + 1), scale m • zSeq m i := by
          simp [yTrunc, Finset.sum_apply]
        rw [hyT]; dsimp only [y]; split_ifs with hex
        · have hr_eq : idx (Classical.choose hex) = i := Classical.choose_spec hex
          have hr_le : Classical.choose hex < k + 1 := by_contra fun hge ↦
            hidx_not (Classical.choose hex)
              (hr_eq.symm ▸ hmono_snd (Nat.succ_le_of_lt (not_lt.mp hge)) (hSn_sub_succ k hi))
          rw [Finset.sum_eq_single (Classical.choose hex)
            (fun m _ hmr ↦ by rw [hz_other m i (hr_eq ▸ fun h ↦ hmr (hinj h.symm)), smul_zero])
            (fun hnot ↦ absurd (Finset.mem_range.mpr hr_le) hnot)]
        · rw [Finset.sum_eq_zero fun m _ ↦ by
            rw [hz_other m i fun him ↦ hex ⟨m, him.symm⟩, smul_zero]]
      have heq_yT : χ (nSeq k) y = χ (nSeq k) yTrunc :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hS_of (nSeq k) (y - yTrunc) hdiff_zero)
      rw [heq_yT]; simp only [yTrunc, map_sum, map_smul, smul_eq_mul]
    have hnorm_ge_one : ∀ k : ℕ, 1 < ‖χ (nSeq k) y‖ := fun k ↦ by
      rw [hy_decomp k, Finset.sum_range_succ]
      set prev := ∑ m ∈ Finset.range k, scale m * χ (nSeq k) (zSeq m)
      set d := χ (nSeq k) (zSeq k)
      have hmul_gt : 1 + ‖prev‖ < ‖scale k * d‖ := by
        rw [norm_mul]; exact (div_lt_iff₀ (norm_pos_iff.mpr (hχz_ne k))).mp (hscale_gt k)
      have hrev := norm_sub_norm_le (scale k * d) (-prev)
      rw [sub_neg_eq_add, norm_neg, add_comm] at hrev; linarith
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ((hpt y).comp hn_strict.tendsto_atTop)) 1 one_pos
    have hlt1 : ‖χ (nSeq K) y‖ < 1 := by simpa [dist_zero_right] using hK K le_rfl
    linarith [hnorm_ge_one K]
  refine ⟨hsupp_fin.toFinset, fun n y hy ↦ ?_⟩
  let yProj : Π i, E i := ∑ i ∈ S_of n, Pi.single i (y i)
  have hdiff : ∀ i ∈ S_of n, (y - yProj) i = 0 := fun i hi ↦ by simp [yProj, Finset.sum_apply, hi]
  have heq : χ n y = χ n yProj := sub_eq_zero.mp (by rw [← map_sub]; exact hS_of n _ hdiff)
  rw [heq, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hiS : i ∈ hsupp_fin.toFinset
  · rw [hy i hiS, Pi.single_zero, map_zero]
  · by_contra hnz; exact hiS (hsupp_fin.mem_toFinset.mpr ⟨n, y i, hnz⟩)
end ProductDualSupport

end Pi

/-! ### Part 3: Grothendieck's `1`-summing inclusion `ℓ¹ → ℓ²` -/

namespace lp
section Inclusion
variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable (𝕜 E) in
/-- The natural contractive continuous `𝕜`-linear inclusion `lp E p →L[𝕜] lp E q` (`1 ≤ p ≤ q`). -/
def ofLECLM (hpq : p ≤ q) : lp E p →L[𝕜] lp E q :=
  (lp.inclusionLinearMap 𝕜 E hpq).mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hpq
      fun _ ↦ le_rfl

theorem ofLECLM_def (hpq : p ≤ q) :
    (ofLECLM 𝕜 E hpq).toLinearMap = lp.inclusionLinearMap 𝕜 E hpq := rfl

@[simp, grind =] theorem coeFn_ofLECLM (hpq : p ≤ q) (x : lp E p) :
    ⇑(ofLECLM 𝕜 E hpq x) = ⇑x := rfl

@[simp, grind =] theorem ofLECLM_apply (hpq : p ≤ q) (x : lp E p) (i : ι) :
    ofLECLM 𝕜 E hpq x i = x i := rfl

@[simp] theorem ofLECLM_single [DecidableEq ι] (hpq : p ≤ q) (i : ι) (v : E i) :
    ofLECLM 𝕜 E hpq (lp.single p i v) = lp.single q i v := by ext; rfl

theorem norm_ofLECLM_le (hpq : p ≤ q) : ‖ofLECLM 𝕜 E hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem ofLECLM_injective (hpq : p ≤ q) : Function.Injective (ofLECLM 𝕜 E hpq) :=
  fun _ _ h ↦ lp.ext <| funext fun i ↦ congrArg (fun z : lp E q ↦ z i) h
end Inclusion

section GrothendieckLpOneTwo
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Every `x : lp (fun _ : ℕ ↦ 𝕜) 1` defines a `MemLp · 1 Measure.count` sequence. -/
theorem memLp_one_count (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    MemLp (fun n : ℕ ↦ x n) 1 (Measure.count : Measure ℕ) :=
  memLp_one_iff_integrable.mpr (integrable_count_iff.mpr (lp.hasSum_norm_one x).summable)

/-- Every `f : Lp 𝕜 1 Measure.count` has coordinate sequence in `ℓ¹(ℕ, 𝕜)`. -/
theorem memℓp_one_of_lp_count (f : Lp 𝕜 1 (Measure.count : Measure ℕ)) :
    Memℓp (fun n : ℕ ↦ f n) 1 :=
  memℓp_gen (by simpa using integrable_count_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp f)))

variable (𝕜) in
/-- Canonical `𝕜`-linear equivalence `lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗ[𝕜] Lp 𝕜 1 Measure.count`. -/
def lpOneCountLinearEquiv : lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗ[𝕜] Lp 𝕜 1 (Measure.count : Measure ℕ) where
  toFun x := (memLp_one_count x).toLp (fun n ↦ x n)
  invFun f := ⟨fun n ↦ f n, memℓp_one_of_lp_count f⟩
  left_inv x := by ext n; exact Measure.ae_count_iff.mp (memLp_one_count x).coeFn_toLp n
  right_inv f := Lp.ext <| Measure.ae_count_iff.mpr fun n ↦
    Measure.ae_count_iff.mp (memLp_one_count ⟨fun k ↦ f k, memℓp_one_of_lp_count f⟩).coeFn_toLp n
  map_add' x y := by
    refine Lp.ext ?_; filter_upwards [(memLp_one_count (x + y)).coeFn_toLp,
      Lp.coeFn_add ((memLp_one_count x).toLp _) ((memLp_one_count y).toLp _),
      (memLp_one_count x).coeFn_toLp, (memLp_one_count y).coeFn_toLp] with n hxy hadd hx hy
    rw [hxy, hadd, Pi.add_apply, hx, hy, FunLike.coe_add, Pi.add_apply]
  map_smul' c x := by
    refine Lp.ext ?_; filter_upwards [(memLp_one_count (c • x)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_one_count x).toLp _), (memLp_one_count x).coeFn_toLp] with n hcx hs hx
    rw [RingHom.id_apply, hcx, hs, Pi.smul_apply, hx, FunLike.coe_smul, Pi.smul_apply]

variable (𝕜) in
/-- Canonical isometric equivalence `lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗᵢ[𝕜] Lp 𝕜 1 Measure.count`. -/
def lpOneCountEquiv : lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗᵢ[𝕜] Lp 𝕜 1 (Measure.count : Measure ℕ) where
  toLinearEquiv := lpOneCountLinearEquiv 𝕜
  norm_map' x := by
    change ‖(memLp_one_count x).toLp (fun n ↦ x n)‖ = ‖x‖
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm (memLp_one_count x).aestronglyMeasurable,
      lintegral_count, (lp.hasSum_enorm_one x).tsum_eq, toReal_eNorm]

@[simp, grind =] theorem lpOneCountEquiv_apply_apply (x : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    (lpOneCountEquiv 𝕜 x : ℕ → 𝕜) n = x n :=
  Measure.ae_count_iff.mp (memLp_one_count x).coeFn_toLp n

@[simp, grind =] theorem lpOneCountEquiv_symm_apply (f : Lp 𝕜 1 (Measure.count : Measure ℕ))
    (n : ℕ) : ((lpOneCountEquiv 𝕜).symm f : ℕ → 𝕜) n = (f : ℕ → 𝕜) n := rfl

/-- Explicit Grothendieck `1`-summing norm bound `π₁(ℓ¹ → ℓ²) ≤ 16` over `[RCLike 𝕜]`. -/
theorem ofLECLM_one_two_summingENorm_le :
    (ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).summingENorm 1 ≤ 16 := by
  let incl := ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change incl.summingENorm 1 ≤ 16
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
    ContinuousLinearMap.summingENorm_le_ofReal_iff (by norm_num)]
  intro n x
  classical
  have hnorm_lhs : ‖WithLp.toLp 1 fun i : Fin n ↦ incl (x i)‖ = ∑ i : Fin n, ‖incl (x i)‖ := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp
  rw [hnorm_lhs]
  let u : Fin n → lp (fun _ : ℕ ↦ 𝕜) 2 := fun i ↦
    if incl (x i) = 0 then 0 else ((‖incl (x i)‖ : 𝕜)⁻¹) • incl (x i)
  have hu_norm : ∀ i : Fin n, ‖u i‖ ≤ 1 := fun i ↦ by
    dsimp only [u]; split_ifs with h0
    · simp
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hu_inner : ∀ i : Fin n, inner 𝕜 (u i) (incl (x i)) = (‖incl (x i)‖ : 𝕜) := fun i ↦ by
    dsimp only [u]; split_ifs with h0
    · simp [h0]
    · rw [inner_smul_left, map_inv₀, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, sq,
        ← mul_assoc, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)), one_mul]
  have hweak_nonneg : 0 ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
    have h1 := TauCeti.norm_eval_le_weakLpNorm (𝕜 := 𝕜) 1 x
      (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 0)
    have hle : ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 0‖ = 1 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_) ?_
      · rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) y 0
      · have h := (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 0).le_opNorm
          (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 0 (1 : 𝕜))
        simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)] using h
    rw [hle, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hbound : ∀ N : ℕ,
      ‖∑ i : Fin n, inner 𝕜 (u i) (incl (∑ j ∈ Finset.range N, lp.single 1 j (x i j)))‖ ≤
        16 * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := fun N ↦ by
    let a : Matrix (Fin n) (Fin N) 𝕜 := fun i j ↦ x i j.val
    let v : Fin N → lp (fun _ : ℕ ↦ 𝕜) 2 := fun j ↦ incl (lp.single 1 j.val (1 : 𝕜))
    have hv_norm : ∀ j : Fin N, ‖v j‖ ≤ 1 := fun j ↦ by
      dsimp only [v]
      rw [ofLECLM_single, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hsum_eq :
        ∑ i : Fin n, inner 𝕜 (u i) (incl (∑ j ∈ Finset.range N, lp.single 1 j (x i j))) =
          ∑ i : Fin n, ∑ j : Fin N, a i j * inner 𝕜 (u i) (v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, inner_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsing : lp.single (E := fun _ : ℕ ↦ 𝕜) 1 j.val (x i j.val) =
          x i j.val • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 j.val (1 : 𝕜) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsing, map_smul, inner_smul_right]
    rw [hsum_eq]
    refine Matrix.norm_sum_sum_mul_inner_le_sixteen_mul a (fun s t hs ht ↦ ?_) hu_norm hv_norm
    let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
      ∑ j : Fin N, t j • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 j.val
    have hφ_apply : ∀ y : lp (fun _ : ℕ ↦ 𝕜) 1, φ y = ∑ j : Fin N, t j * y j.val := fun y ↦ by
      simp [φ, smul_eq_mul]
    have hφ_norm : ‖φ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul, hφ_apply]
      calc ‖∑ j : Fin N, t j * y j.val‖
          ≤ ∑ j : Fin N, ‖t j * y j.val‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, ‖y j.val‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ht j)
        _ = ∑ j ∈ Finset.range N, ‖y j‖ := Fin.sum_univ_eq_sum_range (fun j ↦ ‖y j‖) N
        _ ≤ ‖y‖ := by
            simpa using lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
              y (Finset.range N)
    have hbilin : ∑ i : Fin n, ∑ j : Fin N, a i j * s i * t j = ∑ i : Fin n, s i * φ (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hφ_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; ring
    rw [hbilin]
    calc ‖∑ i : Fin n, s i * φ (x i)‖
        ≤ ∑ i : Fin n, ‖s i * φ (x i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖φ (x i)‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hs i)
      _ = ‖WithLp.toLp 1 fun i : Fin n ↦ φ (x i)‖ := by
          rw [PiLp.norm_eq_sum (by norm_num)]; simp
      _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x * ‖φ‖ := TauCeti.norm_eval_le_weakLpNorm 1 x φ
      _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := mul_le_of_le_one_right hweak_nonneg hφ_norm
  have htend : Tendsto
      (fun N : ℕ ↦
        ‖∑ i : Fin n, inner 𝕜 (u i) (incl (∑ j ∈ Finset.range N, lp.single 1 j (x i j)))‖)
      atTop (𝓝 (∑ i : Fin n, ‖incl (x i)‖)) := by
    have hsum_tend : Tendsto
        (fun N : ℕ ↦
          ∑ i : Fin n, inner 𝕜 (u i) (incl (∑ j ∈ Finset.range N, lp.single 1 j (x i j))))
        atTop (𝓝 (∑ i : Fin n, (‖incl (x i)‖ : 𝕜))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      rw [← hu_inner i]
      have hxN : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, lp.single 1 j (x i j))
          atTop (𝓝 (x i)) := (lp.hasSum_single (p := 1) (by norm_num) (x i)).tendsto_sum_nat
      exact ((continuous_const.inner incl.continuous).tendsto (x i)).comp hxN
    have hnorm_sum : ‖∑ i : Fin n, (‖incl (x i)‖ : 𝕜)‖ = ∑ i : Fin n, ‖incl (x i)‖ := by
      rw [← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    simpa only [hnorm_sum] using hsum_tend.norm
  exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- **Grothendieck's Theorem for `ℓ¹ → ℓ²`**: the natural contractive inclusion
`lp.ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) (1 ≤ 2)` is absolutely `1`-summing (`summingENorm 1 < ⊤`). -/
theorem ofLECLM_one_two_summingENorm_lt_top :
    (ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).summingENorm 1 < ⊤ :=
  ofLECLM_one_two_summingENorm_le.trans_lt (by norm_num)
end GrothendieckLpOneTwo
end lp

/-! ### Part 4: Concrete `[Nontrivial]` positive and negative witnesses -/

namespace LocallyConvex.LCVSDirectSum

/-- Concrete `[Nontrivial]` witness on `LocallyConvex.LCVSDirectSum ℕ (fun _ ↦ ℝ)`:
nontrivial Hausdorff LCS, bounded image of `[-1, 1]` under `iotaCLM ℝ 0`, and unbounded
infinite-support unit sequence `n ↦ iotaCLM ℝ n 1`. -/
theorem directSum_nat_real_witness :
    Nontrivial (LCVSDirectSum ℕ (fun _ : ℕ ↦ ℝ)) ∧
      T2Space (LCVSDirectSum ℕ (fun _ : ℕ ↦ ℝ)) ∧
      IsVonNBounded ℝ (iotaCLM (E := fun _ : ℕ ↦ ℝ) ℝ 0 '' Metric.closedBall (0 : ℝ) 1) ∧
      ¬ IsVonNBounded ℝ (Set.range fun n : ℕ ↦ iotaCLM (E := fun _ : ℕ ↦ ℝ) ℝ n (1 : ℝ)) := by
  refine ⟨nontrivial_of_nontrivial (R := ℝ) 0, inferInstance,
    (NormedSpace.isVonNBounded_closedBall ℝ ℝ 1).image (iotaCLM (E := fun _ : ℕ ↦ ℝ) ℝ 0),
    fun hbdd ↦ ?_⟩
  refine Set.infinite_univ ((finite_support_of_isVonNBounded hbdd).subset ?_)
  exact fun n _ ↦ ⟨_, ⟨n, rfl⟩, by simp⟩

end LocallyConvex.LCVSDirectSum

namespace Pi

/-- Concrete `[Nontrivial]` witness on `StrongDual ℝ (ℕ → ℝ)`: weak-$*$ null `((n + 1)⁻¹) • proj 0`
versus non-null infinite-support shifting projections `n ↦ proj n`. -/
theorem weakDual_nat_real_witness :
    Nontrivial (StrongDual ℝ (ℕ → ℝ)) ∧
      Tendsto (StrongDual.toWeakDual ∘ fun n : ℕ ↦
          (((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0)
        atTop (𝓝 0) ∧
      ¬ Tendsto (StrongDual.toWeakDual ∘ fun n : ℕ ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) n) atTop (𝓝 0) := by
  refine ⟨⟨0, ContinuousLinearMap.proj 0, fun h ↦
    one_ne_zero (DFunLike.congr_fun h.symm (fun _ ↦ (1 : ℝ)))⟩, ?_, fun hshift ↦ ?_⟩
  · rw [WeakDual.tendsto_iff_forall_eval_tendsto]; intro y
    change Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) * y 0) atTop (𝓝 0)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul] using hinv.mul_const (y 0)
  · obtain ⟨S, hS⟩ := exists_finset_support_of_tendsto_weakDual hshift
    let m : ℕ := S.sup id + 1
    have hm : m ∉ S := fun hm ↦ by have hle : m ≤ S.sup id := Finset.le_sup (f := id) hm; omega
    have hz : (Pi.single m (1 : ℝ) : ℕ → ℝ) m = 0 :=
      hS m (Pi.single m 1) fun i hi ↦ Pi.single_eq_of_ne (fun h : i = m ↦ hm (h ▸ hi)) 1
    simp at hz

end Pi

namespace lp

/-- Concrete `[Nontrivial]` witness for `1`-summing operators: `lp.ofLECLM : ℓ¹ → ℓ²` has
`summingENorm 1 < ⊤`, whereas `id : ℓ² → ℓ²` has `summingENorm 1 = ⊤`. -/
theorem ofLECLM_one_two_real_witness :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ofLECLM ℝ (fun _ : ℕ ↦ ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) ≠ 0 ∧
      (ofLECLM ℝ (fun _ : ℕ ↦ ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).summingENorm 1 < ⊤ ∧
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).summingENorm 1 = ⊤ := by
  let incl := ofLECLM ℝ (fun _ : ℕ ↦ ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hincl_ne : incl ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0)
      (DFunLike.congr_fun h (lp.single 1 0 (1 : ℝ)))
    simp [incl] at h0
  refine ⟨⟨0, incl, hincl_ne.symm⟩, hincl_ne, ofLECLM_one_two_summingENorm_lt_top, ?_⟩
  by_contra hne_top
  have hmem := TauCeti.mem_absolutelySummingOperators.mpr (lt_top_iff_ne_top.mpr hne_top)
  have hharm2 : Summable (fun n : ℕ ↦ ‖(((n : ℝ) + 1)⁻¹)‖ ^ (2 : ℝ≥0∞).toReal) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)).congr fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        Nat.cast_add, Nat.cast_one, Real.inv_rpow hpos.le, one_div]
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_gen hharm2⟩
  have hnorm_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    (TauCeti.summable_norm_apply_of_mem_absolutelySummingOperators_one hmem
      (lp.hasSum_single (p := 2) (by norm_num) u).summable).congr fun n ↦ by
        change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1)⁻¹)‖ = 1 / ((n : ℝ) + 1)
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)), one_div]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hnorm_sum))

end lp
end
