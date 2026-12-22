/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.IsWeak
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Instances.Discrete

/-!
# Tychonoff Topology on Direct Sums of Topological Groups and Vector Spaces

For an indexed family $(A_i)_{i \in \iota}$ of topological abelian groups (or real topological
vector spaces), the algebraic direct sum $\bigoplus_{i \in \iota} A_i$ carries the **Tychonoff
direct sum topology**, defined as the subspace topology inherited from the Tychonoff product
$\prod_{i \in \iota} A_i$. Unlike the categorical coproduct topology, the Tychonoff direct sum
topology is never discrete on an infinite family of nontrivial topological groups, coincides with
the weak topology on $\mathbb{R}^{(\iota)}$, and characterizes topological independence in
topological groups via the Kalton map.

All results are proved under standard Lean axioms.

## Main definitions

Inside `namespace PaperLib`:

* `TychonoffDirectSum`, `TychonoffMulDirectSum`: thin structures wrapping the algebraic direct
  sum in additive and multiplicative forms with `DFunLike` coordinate evaluation and `@[ext]`.
* `TychonoffDirectSum.instTopologicalSpace`, `TychonoffDirectSum.instIsTopologicalAddGroup`,
  `TychonoffDirectSum.instContinuousSMul`, `TychonoffMulDirectSum.instTopologicalSpace`,
  `TychonoffMulDirectSum.instIsTopologicalGroup`: Tychonoff product-subspace topologies and
  topological group / vector space instances.
* `TychonoffDirectSum.toPi`, `TychonoffDirectSum.proj`, `TychonoffDirectSum.of`,
  `TychonoffDirectSum.projL`, `TychonoffDirectSum.ofL`,
  `TychonoffDirectSum.finiteContinuousAddEquivPi`,
  `TychonoffDirectSum.finiteContinuousLinearEquivPi`: canonical continuous embeddings, projections,
  and finite product identifications.
* `TychonoffDirectSum.map`, `TychonoffDirectSum.congrLeft`, `TychonoffDirectSum.congrLeftL`:
  functoriality and index reindexing.
* `TychonoffDirectSum.kaltonHom`, `TychonoffMulDirectSum.kaltonHom`: the additive and
  multiplicative Kalton maps $\mathcal{K}_A \colon \bigoplus_{a \in A} \langle a \rangle \to G$.

## Main results

Inside `namespace PaperLib`:

* `TychonoffDirectSum.isEmbedding_toPi`, `TychonoffDirectSum.continuous_iff`,
  `TychonoffDirectSum.nhds_zero_iff`, `TychonoffDirectSum.isEmbedding_of`,
  `TychonoffDirectSum.isClosedEmbedding_of`, `TychonoffDirectSum.isEmbedding_map` (and
  multiplicative counterparts): product embedding, neighborhood basis at the identity, closed
  summand embeddings, and embedding preservation under `map`.
* `TychonoffDirectSum.instT2Space`, `TychonoffDirectSum.t2Space_iff`,
  `TychonoffDirectSum.discreteTopology_iff`,
  `TychonoffDirectSum.not_discreteTopology_of_infinite_nontrivial` (and multiplicative
  counterparts): Hausdorffness and discreteness characterizations.
* `TychonoffDirectSum.instIsWeak_topDualPairing`: $\mathbb{R}^{(\iota)}$ carries its weak
  topology.
* `TychonoffDirectSum.range_kaltonHom`, `TychonoffDirectSum.kaltonHom_unique`,
  `TychonoffDirectSum.isEmbedding_kaltonHom_iff`, `TychonoffMulDirectSum.range_kaltonHom`,
  `TychonoffMulDirectSum.kaltonHom_unique`, `TychonoffMulDirectSum.isEmbedding_kaltonHom_iff`:
  uniqueness, generated-subgroup range, and topological embedding characterization of
  $\mathcal{K}_A$.
* `TychonoffDirectSum.nontrivial_nat_real`, `TychonoffDirectSum.nontrivial_nat_int`,
  `TychonoffDirectSum.not_discreteTopology_nat_real`,
  `TychonoffDirectSum.not_discreteTopology_nat_int`: concrete `[Nontrivial]` witnesses on
  $\mathbb{R}^{(\mathbb{N})}$ and $\mathbb{Z}^{(\mathbb{N})}$.

## Implementation notes

All public declarations live under `namespace PaperLib` inside a plain `public section`, with
targeted `@[expose]` applied only to definitions whose unfolding is part of the public API. All
proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, `doi:10.2991/978-94-91216-35-0`.
* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley,
  1966, `MR0205210`, `Zbl 0301.54001`.
* N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*, Springer-Verlag, Berlin, 1987,
  `doi:10.1007/978-3-642-61715-7`, `ISBN 3-540-13627-4`, `MR0910295`.
* P. J. Higgins, *Coproducts of topological Abelian groups*, Journal of Algebra **44** (1977),
  no. 1, 152–159, `doi:10.1016/0021-8693(77)90169-7`, `Zbl 0398.22001`.
* Jan Spěvák, *Topologically independent sets in topological groups and vector spaces*,
  arXiv:2503.17062 (2025) (source licensed under CC BY 4.0).

## Tags

Tychonoff direct sum, topological abelian group, product subspace topology, weak topology,
Kalton map
-/

public section

universe u v w z

open Filter Function Set Topology
open scoped DirectSum

namespace PaperLib

/-- Thin wrapper around `⨁ i, A i` equipped with the Tychonoff product-subspace topology
inherited from `∀ i, A i`. -/
structure TychonoffDirectSum (ι : Type u) (A : ι → Type v) [∀ i, AddCommMonoid (A i)] where
  /-- The underlying element of the algebraic direct sum `⨁ i, A i`. -/
  val : ⨁ i, A i

namespace TychonoffDirectSum

/-! ### Algebraic Interface (Additive) -/

section AddCommMonoid

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommMonoid (A i)]

instance instAddCommMonoid : AddCommMonoid (TychonoffDirectSum ι A) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  nsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg mk (zero_add x.val)
  add_zero x := congrArg mk (add_zero x.val)
  add_comm x y := congrArg mk (add_comm x.val y.val)
  nsmul_zero x := congrArg mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)

instance instInhabited : Inhabited (TychonoffDirectSum ι A) := ⟨0⟩

instance instDFunLike : DFunLike (TychonoffDirectSum ι A) ι A where
  coe x := ⇑x.val
  coe_injective x y h := by cases x; cases y; exact congrArg mk (DFunLike.coe_injective h)

/-- Extensionality for elements of `TychonoffDirectSum ι A`: two elements with identical
coordinates are equal. -/
@[ext]
theorem ext {x y : TychonoffDirectSum ι A} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp, grind =] theorem zero_apply (i : ι) : (0 : TychonoffDirectSum ι A) i = 0 := rfl

@[simp, grind =] theorem add_apply (x y : TychonoffDirectSum ι A) (i : ι) :
    (x + y) i = x i + y i := rfl

/-- Coordinate evaluation of `ℕ`-scalar multiplication on `TychonoffDirectSum`. -/
@[grind =] theorem nsmul_apply (n : ℕ) (x : TychonoffDirectSum ι A) (i : ι) :
    (n • x) i = n • x i := DFinsupp.smul_apply n x.val i

@[simp]
theorem sum_apply {α : Type*} (s : Finset α) (g : α → TychonoffDirectSum ι A) (i : ι) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical algebraic isomorphism `TychonoffDirectSum ι A ≃+ ⨁ i, A i`. -/
@[expose]
def toDirectSum : TychonoffDirectSum ι A ≃+ (⨁ i, A i) where
  toFun := TychonoffDirectSum.val
  invFun := TychonoffDirectSum.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Canonical algebraic isomorphism `(⨁ i, A i) ≃+ TychonoffDirectSum ι A`. -/
@[expose]
def ofDirectSum : (⨁ i, A i) ≃+ TychonoffDirectSum ι A where
  toFun := TychonoffDirectSum.mk
  invFun := TychonoffDirectSum.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional characterization of `toDirectSum`. -/
theorem toDirectSum_def (x : TychonoffDirectSum ι A) : toDirectSum x = x.val := rfl

/-- Definitional characterization of `ofDirectSum`. -/
theorem ofDirectSum_def (x : ⨁ i, A i) : ofDirectSum x = ⟨x⟩ := rfl

@[simp, grind =] theorem toDirectSum_apply (x : TychonoffDirectSum ι A) (i : ι) :
    toDirectSum x i = x i := rfl

@[simp, grind =] theorem ofDirectSum_apply (x : ⨁ i, A i) (i : ι) :
    ofDirectSum x i = x i := rfl

@[simp, grind =] theorem toDirectSum_ofDirectSum (x : ⨁ i, A i) :
    toDirectSum (ofDirectSum x) = x := rfl

@[simp, grind =] theorem ofDirectSum_toDirectSum (x : TychonoffDirectSum ι A) :
    ofDirectSum (toDirectSum x) = x := rfl

/-- Canonical additive inclusion `A i →+ TychonoffDirectSum ι A` into the `i`-th summand. -/
@[expose]
noncomputable def single (i : ι) : A i →+ TychonoffDirectSum ι A :=
  let _ := Classical.decEq ι
  ofDirectSum.toAddMonoidHom.comp (DirectSum.of A i)

/-- Relation between `single` and `DirectSum.of` under any `[DecidableEq ι]` instance. -/
theorem single_def [DecidableEq ι] (i : ι) (a : A i) :
    single i a = ofDirectSum (DirectSum.of A i a) := by
  ext j
  change (@DirectSum.of ι A _ (Classical.decEq ι) i a) j = (DirectSum.of A i a) j
  by_cases h : j = i
  · subst h; rw [@DirectSum.of_eq_same ι A _ (Classical.decEq ι), DirectSum.of_eq_same]
  · rw [@DirectSum.of_eq_of_ne ι A _ (Classical.decEq ι) i j a h, DirectSum.of_eq_of_ne _ _ _ h]

@[simp, grind =]
theorem single_apply_same (i : ι) (a : A i) : single i a i = a := by
  classical
  rw [single_def, ofDirectSum_apply, DirectSum.of_eq_same]

/-- Coordinate evaluation of `single i a` at any index `j ≠ i` vanishes. -/
theorem single_apply_ne {i j : ι} (h : j ≠ i) (a : A i) : single i a j = 0 := by
  classical
  rw [single_def, ofDirectSum_apply, DirectSum.of_eq_of_ne _ _ _ h]

/-- Coordinate evaluation of `single i a` at an arbitrary index `j`. -/
theorem single_apply [DecidableEq ι] (i j : ι) (a : A i) :
    single i a j = if h : i = j then h ▸ a else 0 := by
  split_ifs with h
  · subst h; simp
  · exact single_apply_ne (Ne.symm h) a

/-- Each summand inclusion `single i` is injective. -/
theorem single_injective (i : ι) : Function.Injective (single (ι := ι) (A := A) i) :=
  fun _ _ h ↦ by simpa using DFunLike.congr_fun h i

@[simp]
theorem toDirectSum_single [DecidableEq ι] (i : ι) (a : A i) :
    toDirectSum (single i a) = DirectSum.of A i a := by
  rw [single_def, toDirectSum_ofDirectSum]

/-- Finite support `{i | x i ≠ 0}` of `x : TychonoffDirectSum ι A`. -/
@[expose]
noncomputable def support [∀ i, DecidableEq (A i)] (x : TychonoffDirectSum ι A) : Finset ι :=
  let _ := Classical.decEq ι
  x.val.support

@[simp]
theorem mem_support_iff [∀ i, DecidableEq (A i)] (x : TychonoffDirectSum ι A) (i : ι) :
    i ∈ x.support ↔ x i ≠ 0 := by
  let _ := Classical.decEq ι
  exact DFinsupp.mem_support_iff

/-- Every element of `TychonoffDirectSum ι A` equals the finite sum of `single i (x i)` over its
support. -/
theorem eq_sum_support [∀ i, DecidableEq (A i)] (x : TychonoffDirectSum ι A) :
    x = ∑ i ∈ x.support, single i (x i) := by
  ext j
  rw [sum_apply]
  by_cases hj : x j = 0
  · rw [hj, Finset.sum_eq_zero]
    intro i hi
    have hij : j ≠ i := fun h ↦ (mem_support_iff x j).mp (h ▸ hi) hj
    exact single_apply_ne hij (x i)
  · have hmem : j ∈ x.support := (mem_support_iff x j).mpr hj
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact single_apply_ne hij.symm (x i)
    · intro hnot
      exact absurd hmem hnot

/-- Principle of additive induction on `TychonoffDirectSum` via `0`, `single`, and `+`. -/
protected theorem induction_on {motive : TychonoffDirectSum ι A → Prop}
    (x : TychonoffDirectSum ι A) (zero : motive 0)
    (single : ∀ (i : ι) (a : A i), motive (single i a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  classical
  have h : motive (ofDirectSum (toDirectSum x)) := by
    induction toDirectSum x using DirectSum.induction_on with
    | zero => exact zero
    | of i a => rw [← single_def]; exact single i a
    | add u v ihu ihv => rw [map_add]; exact add _ _ ihu ihv
  simpa only [ofDirectSum_toDirectSum] using h

/-- Algebraic universal lift `(∀ i, A i →+ B) → (TychonoffDirectSum ι A →+ B)`. -/
@[expose]
noncomputable def liftAddHom {B : Type w} [AddCommMonoid B] (f : ∀ i, A i →+ B) :
    TychonoffDirectSum ι A →+ B :=
  let _ := Classical.decEq ι
  (DirectSum.toAddMonoid f).comp toDirectSum.toAddMonoidHom

/-- Relation between `liftAddHom` and `DirectSum.toAddMonoid` under any `[DecidableEq ι]`. -/
theorem liftAddHom_eq_toAddMonoid {B : Type w} [AddCommMonoid B] [DecidableEq ι]
    (f : ∀ i, A i →+ B) (x : TychonoffDirectSum ι A) :
    liftAddHom f x = DirectSum.toAddMonoid f (toDirectSum x) := by
  induction x using TychonoffDirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | single i a =>
    calc liftAddHom f (single i a)
      _ = @DirectSum.toAddMonoid ι A _ (Classical.decEq ι) B _ f
            (@DirectSum.of ι A _ (Classical.decEq ι) i a) :=
          congrArg (@DirectSum.toAddMonoid ι A _ (Classical.decEq ι) B _ f)
            (@toDirectSum_single ι A _ (Classical.decEq ι) i a)
      _ = f i a := @DirectSum.toAddMonoid_of ι A _ (Classical.decEq ι) B _ f i a
      _ = DirectSum.toAddMonoid f (DirectSum.of A i a) := (DirectSum.toAddMonoid_of f i a).symm
      _ = DirectSum.toAddMonoid f (toDirectSum (single i a)) :=
          congrArg (DirectSum.toAddMonoid f) (toDirectSum_single i a).symm
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

@[simp, grind =]
theorem liftAddHom_single {B : Type w} [AddCommMonoid B] (f : ∀ i, A i →+ B) (i : ι) (a : A i) :
    liftAddHom f (single i a) = f i a := by
  classical
  rw [liftAddHom_eq_toAddMonoid, toDirectSum_single, DirectSum.toAddMonoid_of]

/-- Expansion of `liftAddHom f x` as a finite sum over `x.support`. -/
theorem liftAddHom_eq_sum {B : Type w} [AddCommMonoid B] [∀ i, DecidableEq (A i)]
    (f : ∀ i, A i →+ B) (x : TychonoffDirectSum ι A) :
    liftAddHom f x = ∑ i ∈ x.support, f i (x i) := by
  conv_lhs => rw [eq_sum_support x]
  simp

/-- Coordinate evaluation of the lifted functorial homomorphism
`liftAddHom (fun i ↦ (single i).comp (f i))`. -/
theorem liftAddHom_comp_single_apply {B : ι → Type z} [∀ i, AddCommMonoid (B i)]
    (f : ∀ i, A i →+ B i) (x : TychonoffDirectSum ι A) (j : ι) :
    liftAddHom (fun i ↦ (single i).comp (f i)) x j = f j (x j) := by
  induction x using TychonoffDirectSum.induction_on with
  | zero => simp
  | single i a =>
    by_cases hji : j = i
    · subst hji; simp
    · simp [single_apply_ne hji]
  | add x y ihx ihy => rw [map_add, add_apply, ihx, ihy, add_apply, ← map_add]

/-- Two additive homomorphisms out of `TychonoffDirectSum ι A` agree if they agree on all
summand inclusions `single i`. -/
theorem addHom_ext {B : Type w} [AddCommMonoid B] ⦃φ ψ : TychonoffDirectSum ι A →+ B⦄
    (h : ∀ i a, φ (single i a) = ψ (single i a)) : φ = ψ := by
  ext x
  induction x using TychonoffDirectSum.induction_on with
  | zero => simp
  | single i a => exact h i a
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

end AddCommMonoid

section AddCommGroup

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)]

instance instAddCommGroup : AddCommGroup (TychonoffDirectSum ι A) where
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg mk (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg mk (by rw [Int.negSucc_eq, neg_zsmul]; rfl)
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.val)

@[simp, grind =] theorem neg_apply (x : TychonoffDirectSum ι A) (i : ι) : (-x) i = -x i :=
  DFinsupp.neg_apply x.val i

@[simp, grind =] theorem sub_apply (x y : TychonoffDirectSum ι A) (i : ι) :
    (x - y) i = x i - y i := rfl

/-- Coordinate evaluation of `ℤ`-scalar multiplication on `TychonoffDirectSum`. -/
@[grind =] theorem zsmul_apply (n : ℤ) (x : TychonoffDirectSum ι A) (i : ι) :
    (n • x) i = n • x i := DFinsupp.smul_apply n x.val i

end AddCommGroup

section Module

variable {R : Type w} {ι : Type u} {A : ι → Type v}
  [Semiring R] [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]

instance instModule : Module R (TychonoffDirectSum ι A) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg mk (one_smul R x.val)
  mul_smul r s x := congrArg mk (mul_smul r s x.val)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.val y.val)
  add_smul r s x := congrArg mk (add_smul r s x.val)
  zero_smul x := congrArg mk (zero_smul R x.val)

@[simp, grind =]
theorem smul_apply (r : R) (x : TychonoffDirectSum ι A) (i : ι) :
    (r • x) i = r • x i := DFinsupp.smul_apply r x.val i

@[simp]
theorem single_smul (r : R) (i : ι) (a : A i) :
    r • single i a = single i (r • a) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [smul_apply, single_apply_ne hji, single_apply_ne hji, smul_zero]

/-- Canonical `R`-linear inclusion `A i →ₗ[R] TychonoffDirectSum ι A`. -/
@[expose]
noncomputable def singleLinearMap (i : ι) : A i →ₗ[R] TychonoffDirectSum ι A where
  __ := single i
  map_smul' r a := (single_smul r i a).symm

@[simp, grind =]
theorem coe_singleLinearMap (i : ι) :
    (singleLinearMap (R := R) (A := A) i : A i → TychonoffDirectSum ι A) = single i := rfl

/-- Algebraic `R`-linear universal lift. -/
@[expose]
noncomputable def liftLinearMap {B : Type z} [AddCommMonoid B] [Module R B]
    (f : ∀ i, A i →ₗ[R] B) : TychonoffDirectSum ι A →ₗ[R] B where
  __ := liftAddHom (fun i ↦ (f i).toAddMonoidHom)
  map_smul' r x := by
    classical
    change liftAddHom (fun i ↦ (f i).toAddMonoidHom) (r • x) =
      r • liftAddHom (fun i ↦ (f i).toAddMonoidHom) x
    induction x using TychonoffDirectSum.induction_on with
    | zero => simp
    | single i a => rw [single_smul, liftAddHom_single, liftAddHom_single]; exact (f i).map_smul r a
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]

@[simp, grind =]
theorem coe_liftLinearMap {B : Type z} [AddCommMonoid B] [Module R B] (f : ∀ i, A i →ₗ[R] B) :
    (liftLinearMap f : TychonoffDirectSum ι A → B) =
      liftAddHom (fun i ↦ (f i).toAddMonoidHom) := rfl

end Module

/-! ### Tychonoff Product-Subspace Topology (Additive) -/

section Topology

section ToPiFun

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommMonoid (A i)]

/-- Underlying coordinate inclusion `TychonoffDirectSum ι A → (∀ i, A i)`. -/
@[expose]
def toPiFun (x : TychonoffDirectSum ι A) (i : ι) : A i := x i

/-- Definitional characterization of `toPiFun`. -/
theorem toPiFun_def (x : TychonoffDirectSum ι A) : toPiFun x = fun i ↦ x i := rfl

/-- Coordinate evaluation of `TychonoffDirectSum.toPiFun`. -/
@[grind =]
theorem toPiFun_apply (x : TychonoffDirectSum ι A) (i : ι) : toPiFun x i = x i := rfl

/-- The coordinate inclusion `toPiFun` into the product is injective. -/
theorem toPiFun_injective : Function.Injective (toPiFun (ι := ι) (A := A)) :=
  fun _ _ h ↦ ext fun i ↦ congrFun h i

end ToPiFun

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommMonoid (A i)] [∀ i, TopologicalSpace (A i)]

/-- The Tychonoff product-subspace topology on `TychonoffDirectSum ι A`. -/
instance instTopologicalSpace : TopologicalSpace (TychonoffDirectSum ι A) :=
  TopologicalSpace.induced toPiFun Pi.topologicalSpace

/-- `toPiFun` is topology-inducing by definition of the Tychonoff direct sum topology. -/
theorem isInducing_toPiFun : IsInducing (toPiFun (ι := ι) (A := A)) := ⟨rfl⟩

/-- `toPiFun` is a topological embedding into `∀ i, A i`. -/
theorem isEmbedding_toPiFun : IsEmbedding (toPiFun (ι := ι) (A := A)) :=
  ⟨isInducing_toPiFun, toPiFun_injective⟩

/-- A map into `TychonoffDirectSum ι A` is continuous if and only if each coordinate map is
continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → TychonoffDirectSum ι A} :
    Continuous f ↔ ∀ i, Continuous (fun z ↦ f z i) := by
  rw [isInducing_toPiFun.continuous_iff, continuous_pi_iff]
  rfl

/-- Coordinate evaluation `x ↦ x i` on `TychonoffDirectSum ι A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_apply (i : ι) : Continuous (fun x : TychonoffDirectSum ι A ↦ x i) :=
  continuous_iff.mp continuous_id i

instance instContinuousAdd [∀ i, ContinuousAdd (A i)] : ContinuousAdd (TychonoffDirectSum ι A) :=
  ⟨continuous_iff.mpr fun i ↦ (continuous_apply i).comp continuous_fst |>.add
    ((continuous_apply i).comp continuous_snd)⟩

instance instIsTopologicalAddGroup {B : ι → Type v} [∀ i, AddCommGroup (B i)]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalAddGroup (B i)] :
    IsTopologicalAddGroup (TychonoffDirectSum ι B) where
  continuous_neg := continuous_iff.mpr fun i ↦ (continuous_apply i).neg

instance instContinuousSMul {R : Type w} [Semiring R] [TopologicalSpace R]
    [∀ i, Module R (A i)] [∀ i, ContinuousSMul R (A i)] :
    ContinuousSMul R (TychonoffDirectSum ι A) :=
  ⟨continuous_iff.mpr fun i ↦ continuous_fst.smul ((continuous_apply i).comp continuous_snd)⟩

/-- Continuous additive coordinate inclusion `TychonoffDirectSum ι A →ₜ+ (∀ i, A i)`. -/
@[expose]
def toPi : TychonoffDirectSum ι A →ₜ+ (∀ i, A i) where
  toFun := toPiFun
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := isInducing_toPiFun.continuous

/-- Definitional characterization of `toPi`. -/
theorem toPi_def :
    (toPi (ι := ι) (A := A) : TychonoffDirectSum ι A → ∀ i, A i) = toPiFun := rfl

@[simp, grind =]
theorem toPi_apply (x : TychonoffDirectSum ι A) (i : ι) :
    toPi x i = x i := rfl

/-- The canonical continuous inclusion `toPi : TychonoffDirectSum ι A →ₜ+ (∀ i, A i)` is a
topological embedding. -/
theorem isEmbedding_toPi :
    IsEmbedding (toPi (ι := ι) (A := A)) := isEmbedding_toPiFun

/-- Continuous `i`-th coordinate projection `TychonoffDirectSum ι A →ₜ+ A i`. -/
@[expose]
def proj (i : ι) : TychonoffDirectSum ι A →ₜ+ A i where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_apply i

/-- Definitional characterization of `proj`. -/
theorem proj_def (i : ι) :
    (proj (ι := ι) (A := A) i : TychonoffDirectSum ι A → A i) = fun x ↦ x i := rfl

@[simp, grind =]
theorem proj_apply (i : ι) (x : TychonoffDirectSum ι A) :
    proj i x = x i := rfl

/-- Continuous `i`-th summand inclusion `A i →ₜ+ TychonoffDirectSum ι A`. -/
@[expose]
noncomputable def of (i : ι) : A i →ₜ+ TychonoffDirectSum ι A where
  __ := single i
  continuous_toFun := continuous_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji
      exact (show (fun a : A j ↦ single j a j) = id from funext (single_apply_same j)) ▸
        continuous_id
    · exact (show (fun a : A i ↦ single i a j) = fun _ ↦ (0 : A j) from
        funext (single_apply_ne hji)) ▸ continuous_const

/-- Definitional characterization of `of`. -/
theorem of_def (i : ι) :
    (of (ι := ι) (A := A) i : A i → TychonoffDirectSum ι A) = single i := rfl

@[simp, grind =]
theorem of_apply (i : ι) (a : A i) : of i a = single i a := rfl

/-- Composing `proj i` with `of i` yields the identity on `A i`. -/
theorem proj_of_same (i : ι) (a : A i) : proj i (of i a) = a :=
  single_apply_same i a

/-- Composing `proj j` with `of i` vanishes whenever `j ≠ i`. -/
theorem proj_of_ne {i j : ι} (h : j ≠ i) (a : A i) :
    proj j (of i a) = 0 := single_apply_ne h a

/-- Each coordinate projection `proj i` is surjective. -/
theorem proj_surjective (i : ι) :
    Function.Surjective (proj (ι := ι) (A := A) i) := fun a ↦ ⟨of i a, proj_of_same i a⟩

/-- Each continuous summand inclusion `of i : A i →ₜ+ TychonoffDirectSum ι A` is a topological
embedding. -/
theorem isEmbedding_of (i : ι) :
    IsEmbedding (of (ι := ι) (A := A) i) :=
  Function.LeftInverse.isEmbedding (proj_of_same i) (proj i).continuous (of i).continuous

/-- When every summand `A j` is $T_1$, each continuous summand inclusion `of i` is a closed
topological embedding. -/
theorem isClosedEmbedding_of [∀ i, T1Space (A i)] (i : ι) :
    IsClosedEmbedding (of (ι := ι) (A := A) i) := by
  refine ⟨isEmbedding_of i, ?_⟩
  have hrange : Set.range (of (ι := ι) (A := A) i) =
      ⋂ (j : ι) (_ : j ≠ i), (proj j) ⁻¹' {(0 : A j)} := by
    ext x
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, proj_apply]
    refine ⟨fun ⟨a, ha⟩ j hj ↦ by rw [← ha, of_apply, single_apply_ne hj], fun hx ↦ ⟨x i, ?_⟩⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [of_apply, single_apply_ne hji, hx j hji]
  rw [hrange]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (proj j).continuous

/-- Neighborhood characterization at `0` in `TychonoffDirectSum ι A`. -/
theorem nhds_zero_iff (U : Set (TychonoffDirectSum ι A)) :
    U ∈ 𝓝 (0 : TychonoffDirectSum ι A) ↔
      ∃ (F : Finset ι) (V : ∀ i, Set (A i)), (∀ i ∈ F, V i ∈ 𝓝 (0 : A i)) ∧
        {x : TychonoffDirectSum ι A | ∀ i ∈ F, x i ∈ V i} ⊆ U := by
  rw [isInducing_toPiFun.nhds_eq_comap, Filter.mem_comap]
  have h0 : toPiFun (A := A) 0 = 0 := rfl
  rw [h0]
  refine ⟨fun ⟨W, hW, hWU⟩ ↦ ?_, fun ⟨F, V, hV, hFV⟩ ↦ ?_⟩
  · rw [nhds_pi, Filter.mem_pi] at hW
    obtain ⟨F, hF, t, ht, htW⟩ := hW
    refine ⟨hF.toFinset, t, fun i _ ↦ ht i, fun x hx ↦ hWU ?_⟩
    exact htW fun i hi ↦ hx i (hF.mem_toFinset.mpr hi)
  · classical
    let V' : ∀ i, Set (A i) := fun i ↦ if i ∈ F then V i else Set.univ
    refine ⟨{y : ∀ i, A i | ∀ i ∈ F, y i ∈ V i}, ?_, fun x hx ↦ hFV hx⟩
    rw [nhds_pi, Filter.mem_pi]
    refine ⟨↑F, F.finite_toSet, V', fun i ↦ ?_, fun y hy i hi ↦ ?_⟩
    · dsimp only [V']
      split_ifs with hi
      · exact hV i hi
      · exact Filter.univ_mem
    · simpa [V', hi] using hy i hi

/-- When `ι` is finite, `TychonoffDirectSum ι A` is topologically isomorphic to `∀ i, A i`. -/
@[expose]
noncomputable def finiteContinuousAddEquivPi [Finite ι] [∀ i, ContinuousAdd (A i)] :
    TychonoffDirectSum ι A ≃ₜ+ (∀ i, A i) :=
  let _ := Fintype.ofFinite ι
  have hsum (g : ∀ i, A i) (j : ι) : (∑ i : ι, single i (g i)) j = g j := by
    rw [sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact single_apply_ne hij.symm (g i)
    · intro h; exact absurd (Finset.mem_univ j) h
  { toFun := toPiFun
    invFun := fun f ↦ ∑ i : ι, single i (f i)
    left_inv := fun x ↦ ext fun j ↦ hsum (fun i ↦ x i) j
    right_inv := fun f ↦ funext fun j ↦ hsum f j
    map_add' := fun _ _ ↦ rfl
    continuous_toFun := isInducing_toPiFun.continuous
    continuous_invFun := by
      classical
      have hsum : ∀ s : Finset ι, Continuous (fun f : ∀ j, A j ↦ ∑ j ∈ s, single j (f j)) :=
        fun s ↦ Finset.induction_on s
          (by simpa only [Finset.sum_empty] using _root_.continuous_const)
          fun i s hi ih ↦ by
            have hterm : Continuous (fun f : ∀ j, A j ↦ single i (f i)) :=
              (of i).continuous.comp (_root_.continuous_apply i)
            simp_rw [Finset.sum_insert hi]
            exact hterm.add ih
      exact hsum Finset.univ }

section ContinuousLinear

variable {R : Type w} [Semiring R] [∀ i, Module R (A i)]

/-- Continuous `R`-linear projection `TychonoffDirectSum ι A →L[R] A i`. -/
@[expose]
def projL (i : ι) : TychonoffDirectSum ι A →L[R] A i where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply i

@[simp, grind =]
theorem projL_apply (i : ι) (x : TychonoffDirectSum ι A) : projL (R := R) i x = x i := rfl

/-- Continuous `R`-linear summand inclusion `A i →L[R] TychonoffDirectSum ι A`. -/
@[expose]
noncomputable def ofL (i : ι) : A i →L[R] TychonoffDirectSum ι A where
  __ := singleLinearMap (R := R) i
  cont := (of i).continuous

@[simp, grind =]
theorem ofL_apply (i : ι) (a : A i) :
    ofL (R := R) i a = single i a := rfl

/-- When `ι` is finite, `TychonoffDirectSum ι A ≃L[R] (∀ i, A i)`. -/
@[expose]
noncomputable def finiteContinuousLinearEquivPi [Finite ι]
    [∀ i, ContinuousAdd (A i)] :
    TychonoffDirectSum ι A ≃L[R] (∀ i, A i) :=
  { finiteContinuousAddEquivPi with
    map_smul' := fun _ _ ↦ rfl }

end ContinuousLinear

/-! ### Functoriality and Reindexing (Additive) -/

section Functoriality

variable {B : ι → Type z} [∀ i, AddCommMonoid (B i)] [∀ i, TopologicalSpace (B i)]

/-- Coordinatewise continuous additive map `TychonoffDirectSum ι A →ₜ+ TychonoffDirectSum ι B`. -/
@[expose]
noncomputable def map (f : ∀ i, A i →ₜ+ B i) :
    TychonoffDirectSum ι A →ₜ+ TychonoffDirectSum ι B :=
  let φ : TychonoffDirectSum ι A →+ TychonoffDirectSum ι B :=
    liftAddHom (fun i ↦ (single i).comp (f i).toAddMonoidHom)
  { __ := φ
    continuous_toFun := continuous_iff.mpr fun j ↦ by
      have hcomp : (fun x : TychonoffDirectSum ι A ↦ φ x j) = fun x ↦ f j (x j) :=
        funext fun x ↦ liftAddHom_comp_single_apply (fun i ↦ (f i).toAddMonoidHom) x j
      exact hcomp ▸ (f j).continuous.comp (continuous_apply j) }

/-- Coordinate evaluation of `TychonoffDirectSum.map`. -/
@[simp, grind =]
theorem map_apply (f : ∀ i, A i →ₜ+ B i) (x : TychonoffDirectSum ι A) (j : ι) :
    TychonoffDirectSum.map f x j = f j (x j) :=
  liftAddHom_comp_single_apply (fun i ↦ (f i).toAddMonoidHom) x j

/-- If every component `f i` is a topological embedding, then `TychonoffDirectSum.map f` is a
topological embedding. -/
theorem isEmbedding_map (f : ∀ i, A i →ₜ+ B i) (hf : ∀ i, IsEmbedding (f i)) :
    IsEmbedding (TychonoffDirectSum.map f) := by
  have hpi : IsEmbedding (Pi.map fun i ↦ ⇑(f i)) := IsEmbedding.piMap hf
  have hcomp : (toPiFun ∘ ⇑(TychonoffDirectSum.map f)) = (Pi.map fun i ↦ ⇑(f i)) ∘ toPiFun := by
    ext x j; simp [toPiFun_apply]
  have hemb : IsEmbedding (toPiFun ∘ ⇑(TychonoffDirectSum.map f)) := by
    rw [hcomp]
    exact hpi.comp isEmbedding_toPiFun
  exact hemb.of_comp (TychonoffDirectSum.map f).continuous isEmbedding_toPiFun.continuous

/-- Index reindexing topological additive isomorphism along `e : ι ≃ κ`. -/
@[expose]
noncomputable def congrLeft {κ : Type*} (e : ι ≃ κ) :
    TychonoffDirectSum ι A ≃ₜ+ TychonoffDirectSum κ (fun k ↦ A (e.symm k)) :=
  let _ := Classical.decEq ι
  let _ := Classical.decEq κ
  let equivAdd : TychonoffDirectSum ι A ≃+ TychonoffDirectSum κ (fun k ↦ A (e.symm k)) :=
    toDirectSum.trans ((DirectSum.equivCongrLeft e).trans ofDirectSum)
  have hto : ∀ x k, equivAdd x k = x (e.symm k) := fun x k ↦
    DirectSum.equivCongrLeft_apply e (toDirectSum x) k
  have hinv : ∀ y i, equivAdd.symm y i = e.symm_apply_apply i ▸ y (e i) := fun y i ↦ by
    have h := hto (equivAdd.symm y) (e i)
    rw [equivAdd.apply_symm_apply] at h
    have aux : ∀ (j : ι) (hj : j = i) (v : A j),
        v = equivAdd.symm y j → (hj ▸ v : A i) = equivAdd.symm y i := by
      intro j hj v hv; subst hj; exact hv
    exact (aux (e.symm (e i)) (e.symm_apply_apply i) (y (e i)) h).symm
  { toAddEquiv := equivAdd
    continuous_toFun := continuous_iff.mpr fun k ↦ by
      have hk : (fun x ↦ equivAdd x k) = fun x ↦ x (e.symm k) :=
        funext fun x ↦ hto x k
      exact hk ▸ continuous_apply (e.symm k)
    continuous_invFun := continuous_iff.mpr fun i ↦ by
      have hi : (fun y ↦ equivAdd.symm y i) = fun y ↦ e.symm_apply_apply i ▸ y (e i) :=
        funext fun y ↦ hinv y i
      have hcont : ∀ (j : ι) (hj : j = i)
          (g : TychonoffDirectSum κ (fun k ↦ A (e.symm k)) → A j),
          Continuous g → Continuous (fun y ↦ hj ▸ g y) := by
        intro j hj g hg; subst hj; exact hg
      exact hi ▸ hcont (e.symm (e i)) (e.symm_apply_apply i)
        (fun y ↦ y (e i)) (continuous_apply (e i)) }

@[simp, grind =]
theorem congrLeft_apply {κ : Type*} (e : ι ≃ κ)
    (x : TychonoffDirectSum ι A) (k : κ) : congrLeft e x k = x (e.symm k) := by
  classical
  exact DirectSum.equivCongrLeft_apply e (toDirectSum x) k

/-- Index reindexing topological `R`-linear isomorphism along `e : ι ≃ κ`. -/
@[expose]
noncomputable def congrLeftL {R : Type w} [Semiring R]
    [∀ i, Module R (A i)] {κ : Type*} (e : ι ≃ κ) :
    TychonoffDirectSum ι A ≃L[R] TychonoffDirectSum κ (fun k ↦ A (e.symm k)) where
  toLinearEquiv :=
    { (congrLeft (ι := ι) (A := A) e).toAddEquiv with
      map_smul' := fun r x ↦ by
        ext k
        change congrLeft e (r • x) k = r • congrLeft e x k
        simp }
  continuous_toFun := (congrLeft (ι := ι) (A := A) e).continuous_toFun
  continuous_invFun := (congrLeft (ι := ι) (A := A) e).continuous_invFun

@[simp, grind =]
theorem congrLeftL_apply {R : Type w} [Semiring R]
    [∀ i, Module R (A i)] {κ : Type*} (e : ι ≃ κ) (x : TychonoffDirectSum ι A) (k : κ) :
    congrLeftL (R := R) e x k = x (e.symm k) :=
  congrLeft_apply e x k

end Functoriality

/-! ### Separation, Discreteness, and Weak Topology -/

section SeparationAndDiscreteness

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommMonoid (A i)] [∀ i, TopologicalSpace (A i)]

instance instT2Space [∀ i, T2Space (A i)] : T2Space (TychonoffDirectSum ι A) :=
  isEmbedding_toPiFun.t2Space

/-- `TychonoffDirectSum ι A` is Hausdorff if and only if every summand `A i` is Hausdorff. -/
theorem t2Space_iff :
    T2Space (TychonoffDirectSum ι A) ↔ ∀ i, T2Space (A i) :=
  ⟨fun _ i ↦ (isEmbedding_of i).t2Space, fun _ ↦ inferInstance⟩

/-- `TychonoffDirectSum ι A` is discrete if and only if every summand `A i` is discrete and only
finitely many summands are nontrivial. -/
theorem discreteTopology_iff :
    DiscreteTopology (TychonoffDirectSum ι A) ↔
      (∀ i, DiscreteTopology (A i)) ∧ {i : ι | Nontrivial (A i)}.Finite := by
  classical
  refine ⟨fun hdisc ↦ ⟨fun i ↦ (isEmbedding_of i).discreteTopology, ?_⟩, fun ⟨hdisc, hfin⟩ ↦ ?_⟩
  · have hopen : ({(0 : TychonoffDirectSum ι A)} : Set (TychonoffDirectSum ι A)) ∈
        𝓝 (0 : TychonoffDirectSum ι A) := (isOpen_discrete _).mem_nhds rfl
    obtain ⟨F, V, hV, hFV⟩ := (nhds_zero_iff _).mp hopen
    refine F.finite_toSet.subset fun i (hi : Nontrivial (A i)) ↦ ?_
    by_contra hiF
    let _ := hi
    obtain ⟨a, ha⟩ := exists_ne (0 : A i)
    have hmem : single i a ∈ {x : TychonoffDirectSum ι A | ∀ j ∈ F, x j ∈ V j} := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hiF (h ▸ hj)
      rw [single_apply_ne hji]
      exact mem_of_mem_nhds (hV j hj)
    have heq0 : single i a = 0 := hFV hmem
    exact ha (by simpa using DFunLike.congr_fun heq0 i)
  · refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    let F : Finset ι := hfin.toFinset
    have heq : ({x} : Set (TychonoffDirectSum ι A)) =
        ⋂ i ∈ F, (fun y : TychonoffDirectSum ι A ↦ y i) ⁻¹' {x i} := by
      ext y
      simp only [mem_singleton_iff, mem_iInter, mem_preimage, F, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      refine ⟨fun hy i _ ↦ hy ▸ rfl, fun hy ↦ ext fun i ↦ ?_⟩
      by_cases hnt : Nontrivial (A i)
      · exact hy i hnt
      · exact (not_nontrivial_iff_subsingleton.mp hnt).elim (y i) (x i)
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {x i}).preimage (continuous_apply i)

/-- The Tychonoff direct sum of infinitely many nontrivial topological monoids is never
discrete. -/
theorem not_discreteTopology_of_infinite_nontrivial
    (hinf : {i : ι | Nontrivial (A i)}.Infinite) :
    ¬ DiscreteTopology (TychonoffDirectSum ι A) := fun hdisc ↦
  hinf ((discreteTopology_iff (ι := ι) (A := A)).mp hdisc).2

end SeparationAndDiscreteness

/-- The real Tychonoff direct sum `TychonoffDirectSum ι (fun _ ↦ ℝ)` carries its weak topology
induced by all continuous linear functionals. -/
instance instIsWeak_topDualPairing {ι : Type u} :
    LinearMap.IsWeak (topDualPairing ℝ (TychonoffDirectSum ι (fun _ ↦ ℝ))).flip where
  eq_induced := by
    refine le_antisymm ?_ ?_
    · rw [← continuous_iff_le_induced]
      exact continuous_pi fun f ↦ f.continuous
    · change TopologicalSpace.induced _ Pi.topologicalSpace ≤
        TopologicalSpace.induced (toPiFun (ι := ι) (A := fun _ ↦ ℝ)) Pi.topologicalSpace
      conv_rhs => rw [Pi.topologicalSpace, induced_iInf]
      refine le_iInf fun i ↦ ?_
      let V := TychonoffDirectSum ι (fun _ ↦ ℝ)
      let f₀ : StrongDual ℝ V := projL (R := ℝ) (ι := ι) (A := fun _ ↦ ℝ) i
      let φ : V → (StrongDual ℝ V → ℝ) := fun x f ↦ ((topDualPairing ℝ V).flip x) f
      have hcomp : (fun x : V ↦ x i) = (fun y : StrongDual ℝ V → ℝ ↦ y f₀) ∘ φ := rfl
      rw [induced_compose]
      change TopologicalSpace.induced φ Pi.topologicalSpace ≤
        TopologicalSpace.induced (fun x : V ↦ x i) inferInstance
      rw [hcomp, ← induced_compose]
      exact induced_mono (continuous_iff_le_induced.mp (_root_.continuous_apply f₀))

end Topology

/-! ### Additive Kalton Map -/

section Kalton

variable (E : Type u) [AddCommGroup E]

/-- The additive Kalton map `TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure {(a : E)}) →+ E`
sending a finitely supported tuple to the sum of its coordinates in `E`. -/
@[expose]
noncomputable def kaltonHom (A : Set E) :
    TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) →+ E :=
  liftAddHom (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))
    fun a ↦ (AddSubgroup.closure ({(a : E)} : Set E)).subtype

/-- Definitional characterization of `kaltonHom`. -/
theorem kaltonHom_def (A : Set E) :
    kaltonHom E A = liftAddHom (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))
      fun a ↦ (AddSubgroup.closure ({(a : E)} : Set E)).subtype := rfl

@[simp, grind =]
theorem kaltonHom_single (A : Set E) (a : A)
    (x : AddSubgroup.closure ({(a : E)} : Set E)) :
    kaltonHom E A (single a x) = (x : E) :=
  liftAddHom_single (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) _ a x

/-- Formula for `kaltonHom E A x` as the finite sum of its coordinates over `x.support`. -/
theorem kaltonHom_eq_sum (A : Set E)
    (x : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E))) :
    kaltonHom E A x = ∑ a ∈ by classical exact x.support, (x a : E) := by
  classical
  exact liftAddHom_eq_sum (A := fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) _ x

/-- The range of the additive Kalton map `kaltonHom E A` is `AddSubgroup.closure A`. -/
theorem range_kaltonHom (A : Set E) :
    (kaltonHom E A).range = AddSubgroup.closure A := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TychonoffDirectSum.induction_on with
    | zero => simp
    | single a y =>
      rw [kaltonHom_single]
      exact AddSubgroup.closure_mono (singleton_subset_iff.mpr a.property) y.property
    | add x y ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy
  · rw [AddSubgroup.closure_le]
    intro a ha
    refine ⟨single (A := fun x : A ↦ AddSubgroup.closure ({(x : E)} : Set E))
      ⟨a, ha⟩ ⟨a, AddSubgroup.subset_closure (Set.mem_singleton a)⟩, ?_⟩
    dsimp only
    rw [kaltonHom_single]

/-- Uniqueness of the additive Kalton map: `kaltonHom E A` is the unique additive homomorphism
restricting to the subgroup inclusion on every summand `single a`. -/
theorem kaltonHom_unique (A : Set E)
    (φ : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) →+ E)
    (hφ : ∀ (a : A) (x : AddSubgroup.closure ({(a : E)} : Set E)), φ (single a x) = (x : E)) :
    φ = kaltonHom E A :=
  addHom_ext fun a x ↦ (hφ a x).trans (kaltonHom_single E A a x).symm

/-- The additive Kalton map `kaltonHom E A` is a topological embedding if and only if it restricts
to a topological additive group isomorphism onto `AddSubgroup.closure A`. -/
theorem isEmbedding_kaltonHom_iff [TopologicalSpace E] (A : Set E) :
    IsEmbedding (kaltonHom E A) ↔
      ∃ e : TychonoffDirectSum A
          (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) ≃ₜ+ AddSubgroup.closure A,
        ∀ x, (e x : E) = kaltonHom E A x := by
  refine ⟨fun hemb ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let f : TychonoffDirectSum A (fun a : A ↦ AddSubgroup.closure ({(a : E)} : Set E)) →+
        AddSubgroup.closure A :=
      (kaltonHom E A).codRestrict (AddSubgroup.closure A) fun x ↦
        (range_kaltonHom E A) ▸ ⟨x, rfl⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ hemb.injective (congrArg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := show y ∈ (kaltonHom E A).range from (range_kaltonHom E A).symm ▸ hy
      exact ⟨x, rfl⟩
    let eAdd := AddEquiv.ofBijective f hbij
    have hcont_to : Continuous eAdd := IsInducing.subtypeVal.continuous_iff.mpr hemb.continuous
    have he_emb : IsEmbedding eAdd :=
      hemb.of_comp hcont_to continuous_subtypeVal
    have hinv_comp : (⇑eAdd ∘ ⇑eAdd.symm) = id := funext eAdd.apply_symm_apply
    have hcont_inv : Continuous eAdd.symm :=
      (he_emb.isInducing.continuous_iff (f := ⇑eAdd.symm)).mpr
        (show Continuous (⇑eAdd ∘ ⇑eAdd.symm) from hinv_comp ▸ continuous_id)
    exact ⟨{ toAddEquiv := eAdd, continuous_toFun := hcont_to, continuous_invFun := hcont_inv },
      fun _ ↦ rfl⟩
  · have hcomp : ⇑(kaltonHom E A) = Subtype.val ∘ ⇑e := funext fun x ↦ (he x).symm
    rw [hcomp]
    exact IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding

end Kalton

end TychonoffDirectSum

/-! ### Multiplicative Tychonoff Direct Sum and Kalton Map -/

/-- Thin wrapper around `⨁ i, Additive (G i)` equipped with the Tychonoff product-subspace
topology inherited from `∀ i, G i`. -/
structure TychonoffMulDirectSum (ι : Type u) (G : ι → Type v) [∀ i, CommMonoid (G i)] where
  /-- Unwrap to `TychonoffDirectSum ι (fun i ↦ Additive (G i))`. -/
  toAdd : TychonoffDirectSum ι (fun i ↦ Additive (G i))

namespace TychonoffMulDirectSum

section CommMonoid

variable {ι : Type u} {G : ι → Type v} [∀ i, CommMonoid (G i)]

instance instCommMonoid : CommMonoid (TychonoffMulDirectSum ι G) where
  one := ⟨0⟩
  mul x y := ⟨x.toAdd + y.toAdd⟩
  npow n x := ⟨n • x.toAdd⟩
  mul_assoc x y z := congrArg mk (add_assoc x.toAdd y.toAdd z.toAdd)
  one_mul x := congrArg mk (zero_add x.toAdd)
  mul_one x := congrArg mk (add_zero x.toAdd)
  mul_comm x y := congrArg mk (add_comm x.toAdd y.toAdd)
  npow_zero x := congrArg mk (zero_nsmul x.toAdd)
  npow_succ n x := congrArg mk (succ_nsmul x.toAdd n)

instance instInhabited : Inhabited (TychonoffMulDirectSum ι G) := ⟨1⟩

instance instDFunLike : DFunLike (TychonoffMulDirectSum ι G) ι G where
  coe x i := Additive.toMul (x.toAdd i)
  coe_injective x y h := by
    cases x; cases y
    exact congrArg mk (TychonoffDirectSum.ext fun i ↦ Additive.toMul.injective (congrFun h i))

/-- Extensionality for elements of `TychonoffMulDirectSum ι G`: two elements with identical
coordinates are equal. -/
@[ext]
theorem ext {x y : TychonoffMulDirectSum ι G} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp, grind =] theorem one_apply (i : ι) : (1 : TychonoffMulDirectSum ι G) i = 1 := rfl

@[simp, grind =] theorem mul_apply (x y : TychonoffMulDirectSum ι G) (i : ι) :
    (x * y) i = x i * y i := rfl

@[simp, grind =] theorem npow_apply (n : ℕ) (x : TychonoffMulDirectSum ι G) (i : ι) :
    (x ^ n) i = x i ^ n := by
  change Additive.toMul ((n • x.toAdd) i) = Additive.toMul (x.toAdd i) ^ n
  rw [TychonoffDirectSum.nsmul_apply, toMul_nsmul]

@[simp]
theorem prod_apply {α : Type*} (s : Finset α) (g : α → TychonoffMulDirectSum ι G) (i : ι) :
    (∏ a ∈ s, g a) i = ∏ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- Canonical multiplicative inclusion `G i →* TychonoffMulDirectSum ι G`. -/
@[expose]
noncomputable def single (i : ι) : G i →* TychonoffMulDirectSum ι G where
  toFun g := ⟨TychonoffDirectSum.single (A := fun j ↦ Additive (G j)) i (Additive.ofMul g)⟩
  map_one' := by
    ext j
    change Additive.toMul (TychonoffDirectSum.single (A := fun k ↦ Additive (G k)) i 0 j) = 1
    rw [map_zero, TychonoffDirectSum.zero_apply]; rfl
  map_mul' a b := congrArg mk
    (map_add (TychonoffDirectSum.single (A := fun k ↦ Additive (G k)) i)
      (Additive.ofMul a) (Additive.ofMul b))

@[simp, grind =]
theorem single_apply_same (i : ι) (g : G i) : single i g i = g :=
  TychonoffDirectSum.single_apply_same (A := fun k ↦ Additive (G k)) i (Additive.ofMul g)

@[simp]
theorem single_apply_ne {i j : ι} (h : j ≠ i) (g : G i) : single i g j = 1 :=
  TychonoffDirectSum.single_apply_ne (A := fun k ↦ Additive (G k)) h (Additive.ofMul g)

/-- Finite support `{i | x i ≠ 1}` of `x : TychonoffMulDirectSum ι G`. -/
@[expose]
noncomputable def support [∀ i, DecidableEq (G i)] (x : TychonoffMulDirectSum ι G) : Finset ι :=
  let _ : ∀ j, DecidableEq (Additive (G j)) := fun _ ↦ Additive.ofMul.injective.decidableEq
  x.toAdd.support

@[simp]
theorem mem_support_iff [∀ i, DecidableEq (G i)] (x : TychonoffMulDirectSum ι G) (i : ι) :
    i ∈ x.support ↔ x i ≠ 1 := by
  let _ : ∀ j, DecidableEq (Additive (G j)) := fun _ ↦ Additive.ofMul.injective.decidableEq
  exact TychonoffDirectSum.mem_support_iff x.toAdd i

/-- Every element of `TychonoffMulDirectSum ι G` equals the finite product of `single i (x i)` over
its support. -/
theorem eq_prod_support [∀ i, DecidableEq (G i)] (x : TychonoffMulDirectSum ι G) :
    x = ∏ i ∈ x.support, single i (x i) := by
  ext j
  rw [prod_apply]
  by_cases hj : x j = 1
  · rw [hj, Finset.prod_eq_one]
    intro i hi
    have hij : j ≠ i := fun h ↦ (mem_support_iff x j).mp (h ▸ hi) hj
    exact single_apply_ne hij (x i)
  · rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; exact single_apply_ne hij.symm (x i)
    · intro hnot; exact absurd ((mem_support_iff x j).mpr hj) hnot

/-- Algebraic universal lift `(∀ i, G i →* H) → (TychonoffMulDirectSum ι G →* H)`. -/
@[expose]
noncomputable def liftMonoidHom {H : Type w} [CommMonoid H] (f : ∀ i, G i →* H) :
    TychonoffMulDirectSum ι G →* H :=
  let fAdd : ∀ i, Additive (G i) →+ Additive H := fun i ↦
    { toFun := fun x ↦ Additive.ofMul (f i (Additive.toMul x))
      map_zero' := map_one (f i)
      map_add' := fun x y ↦ map_mul (f i) (Additive.toMul x) (Additive.toMul y) }
  { toFun := fun x ↦ Additive.toMul
      (TychonoffDirectSum.liftAddHom (A := fun i ↦ Additive (G i)) fAdd x.toAdd)
    map_one' := by
      change Additive.toMul
        (TychonoffDirectSum.liftAddHom (A := fun i ↦ Additive (G i)) fAdd 0) = 1
      rw [map_zero]; rfl
    map_mul' := fun x y ↦ by
      change Additive.toMul
        (TychonoffDirectSum.liftAddHom (A := fun i ↦ Additive (G i)) fAdd (x.toAdd + y.toAdd)) = _
      rw [map_add]; rfl }

@[simp, grind =]
theorem liftMonoidHom_single {H : Type w} [CommMonoid H] (f : ∀ i, G i →* H) (i : ι) (g : G i) :
    liftMonoidHom f (single i g) = f i g := by
  let fAdd : ∀ j, Additive (G j) →+ Additive H := fun j ↦
    { toFun := fun x ↦ Additive.ofMul (f j (Additive.toMul x))
      map_zero' := map_one (f j)
      map_add' := fun x y ↦ map_mul (f j) (Additive.toMul x) (Additive.toMul y) }
  change Additive.toMul (TychonoffDirectSum.liftAddHom (A := fun j ↦ Additive (G j)) fAdd
    (TychonoffDirectSum.single (A := fun j ↦ Additive (G j)) i (Additive.ofMul g))) = f i g
  rw [TychonoffDirectSum.liftAddHom_single]
  rfl

/-- Expansion of `liftMonoidHom f x` as a finite product over `x.support`. -/
theorem liftMonoidHom_eq_prod {H : Type w} [CommMonoid H] [∀ i, DecidableEq (G i)]
    (f : ∀ i, G i →* H) (x : TychonoffMulDirectSum ι G) :
    liftMonoidHom f x = ∏ i ∈ x.support, f i (x i) := by
  conv_lhs => rw [eq_prod_support x]
  simp

/-- Principle of multiplicative induction on `TychonoffMulDirectSum` via `1`, `single`, and `*`. -/
protected theorem induction_on {motive : TychonoffMulDirectSum ι G → Prop}
    (x : TychonoffMulDirectSum ι G) (one : motive 1)
    (single : ∀ (i : ι) (g : G i), motive (single i g))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x := by
  have h : motive ⟨x.toAdd⟩ := by
    induction x.toAdd using TychonoffDirectSum.induction_on with
    | zero => exact one
    | single i a => exact single i (Additive.toMul a)
    | add u v ihu ihv => exact mul ⟨u⟩ ⟨v⟩ ihu ihv
  exact h

/-- Two monoid homomorphisms out of `TychonoffMulDirectSum ι G` agree if they agree on all summand
inclusions `single i`. -/
theorem monoidHom_ext {H : Type w} [CommMonoid H] ⦃φ ψ : TychonoffMulDirectSum ι G →* H⦄
    (h : ∀ i g, φ (single i g) = ψ (single i g)) : φ = ψ := by
  ext x
  induction x using TychonoffMulDirectSum.induction_on with
  | one => simp
  | single i g => exact h i g
  | mul x y ihx ihy => rw [map_mul, map_mul, ihx, ihy]

end CommMonoid

section CommGroup

variable {ι : Type u} {G : ι → Type v} [∀ i, CommGroup (G i)]

instance instCommGroup : CommGroup (TychonoffMulDirectSum ι G) where
  inv x := ⟨-x.toAdd⟩
  div x y := ⟨x.toAdd - y.toAdd⟩
  zpow n x := ⟨n • x.toAdd⟩
  zpow_zero' x := congrArg mk (zero_zsmul x.toAdd)
  zpow_succ' n x := congrArg mk (by
    change ((n + 1 : ℕ) : ℤ) • x.toAdd = (n : ℤ) • x.toAdd + x.toAdd
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zpow_neg' n x := congrArg mk (by rw [Int.negSucc_eq, neg_zsmul]; rfl)
  div_eq_mul_inv x y := congrArg mk (sub_eq_add_neg x.toAdd y.toAdd)
  inv_mul_cancel x := congrArg mk (neg_add_cancel x.toAdd)

@[simp, grind =] theorem inv_apply (x : TychonoffMulDirectSum ι G) (i : ι) :
    (x⁻¹) i = (x i)⁻¹ :=
  TychonoffDirectSum.neg_apply x.toAdd i

@[simp, grind =] theorem div_apply (x y : TychonoffMulDirectSum ι G) (i : ι) :
    (x / y) i = x i / y i := rfl

@[simp, grind =] theorem zpow_apply (n : ℤ) (x : TychonoffMulDirectSum ι G) (i : ι) :
    (x ^ n) i = x i ^ n := by
  change Additive.toMul ((n • x.toAdd) i) = Additive.toMul (x.toAdd i) ^ n
  rw [TychonoffDirectSum.zsmul_apply, toMul_zsmul]

end CommGroup

section Topology

variable {ι : Type u} {G : ι → Type v} [∀ i, CommMonoid (G i)]

/-- Underlying coordinate inclusion `TychonoffMulDirectSum ι G → (∀ i, G i)`. -/
@[expose]
def toPiFun (x : TychonoffMulDirectSum ι G) (i : ι) : G i := x i

/-- Coordinate evaluation of `TychonoffMulDirectSum.toPiFun`. -/
@[grind =]
theorem toPiFun_apply (x : TychonoffMulDirectSum ι G) (i : ι) : toPiFun x i = x i := rfl

/-- The coordinate inclusion `toPiFun` into the product is injective. -/
theorem toPiFun_injective : Function.Injective (toPiFun (ι := ι) (G := G)) :=
  fun _ _ h ↦ ext fun i ↦ congrFun h i

variable [∀ i, TopologicalSpace (G i)]

/-- The Tychonoff product-subspace topology on `TychonoffMulDirectSum ι G`. -/
instance instTopologicalSpace : TopologicalSpace (TychonoffMulDirectSum ι G) :=
  TopologicalSpace.induced toPiFun Pi.topologicalSpace

/-- `toPiFun` is topology-inducing by definition of the Tychonoff direct sum topology. -/
theorem isInducing_toPiFun : IsInducing (toPiFun (ι := ι) (G := G)) := ⟨rfl⟩

/-- `toPiFun` is a topological embedding into `∀ i, G i`. -/
theorem isEmbedding_toPiFun : IsEmbedding (toPiFun (ι := ι) (G := G)) :=
  ⟨isInducing_toPiFun, toPiFun_injective⟩

/-- A map into `TychonoffMulDirectSum ι G` is continuous if and only if each coordinate map is
continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → TychonoffMulDirectSum ι G} :
    Continuous f ↔ ∀ i, Continuous (fun z ↦ f z i) := by
  rw [isInducing_toPiFun.continuous_iff, continuous_pi_iff]
  rfl

/-- Coordinate evaluation `x ↦ x i` on `TychonoffMulDirectSum ι G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_apply (i : ι) : Continuous (fun x : TychonoffMulDirectSum ι G ↦ x i) :=
  continuous_iff.mp continuous_id i

instance instContinuousMul [∀ i, ContinuousMul (G i)] :
    ContinuousMul (TychonoffMulDirectSum ι G) :=
  ⟨continuous_iff.mpr fun i ↦ (continuous_apply i).comp continuous_fst |>.mul
    ((continuous_apply i).comp continuous_snd)⟩

instance instIsTopologicalGroup {H : ι → Type v} [∀ i, CommGroup (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] :
    IsTopologicalGroup (TychonoffMulDirectSum ι H) where
  continuous_inv := continuous_iff.mpr fun i ↦ (continuous_apply i).inv

instance instT2Space [∀ i, T2Space (G i)] : T2Space (TychonoffMulDirectSum ι G) :=
  isEmbedding_toPiFun.t2Space

private def toAddHomeomorph :
    TychonoffMulDirectSum ι G ≃ₜ TychonoffDirectSum ι (fun i ↦ Additive (G i)) where
  toFun := toAdd
  invFun := mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := TychonoffDirectSum.continuous_iff.mpr fun i ↦ continuous_apply i
  continuous_invFun := continuous_iff.mpr fun i ↦
    TychonoffDirectSum.continuous_apply (A := fun j ↦ Additive (G j)) i

/-- Neighborhood characterization at `1` in `TychonoffMulDirectSum ι G`. -/
theorem nhds_one_iff (U : Set (TychonoffMulDirectSum ι G)) :
    U ∈ 𝓝 (1 : TychonoffMulDirectSum ι G) ↔
      ∃ (F : Finset ι) (V : ∀ i, Set (G i)), (∀ i ∈ F, V i ∈ 𝓝 (1 : G i)) ∧
        {x : TychonoffMulDirectSum ι G | ∀ i ∈ F, x i ∈ V i} ⊆ U := by
  have hmem : U ∈ 𝓝 (1 : TychonoffMulDirectSum ι G) ↔
      (toAddHomeomorph (ι := ι) (G := G)).symm ⁻¹' U ∈
        𝓝 (0 : TychonoffDirectSum ι (fun i ↦ Additive (G i))) := by
    rw [(toAddHomeomorph (ι := ι) (G := G)).isInducing.nhds_eq_comap, Filter.mem_comap]
    exact ⟨fun ⟨W, hW, hWU⟩ ↦ mem_of_superset hW fun _ hy ↦ hWU hy,
      fun hU ↦ ⟨(toAddHomeomorph (ι := ι) (G := G)).symm ⁻¹' U, hU, fun _ hx ↦ hx⟩⟩
  rw [hmem, TychonoffDirectSum.nhds_zero_iff]
  exact exists₂_congr fun F V ↦ and_congr Iff.rfl ⟨fun h x hx ↦ h hx, fun h x hx ↦ h hx⟩

/-- `TychonoffMulDirectSum ι G` is discrete if and only if every summand `G i` is discrete and only
finitely many summands are nontrivial. -/
theorem discreteTopology_iff :
    DiscreteTopology (TychonoffMulDirectSum ι G) ↔
      (∀ i, DiscreteTopology (G i)) ∧ {i : ι | Nontrivial (G i)}.Finite := by
  rw [(toAddHomeomorph (ι := ι) (G := G)).discreteTopology_iff,
    TychonoffDirectSum.discreteTopology_iff]
  rfl

/-- The multiplicative Tychonoff direct sum of infinitely many nontrivial topological monoids is
never discrete. -/
theorem not_discreteTopology_of_infinite_nontrivial
    (hinf : {i : ι | Nontrivial (G i)}.Infinite) :
    ¬ DiscreteTopology (TychonoffMulDirectSum ι G) := fun hdisc ↦
  hinf ((discreteTopology_iff (ι := ι) (G := G)).mp hdisc).2

end Topology

section Kalton

variable (G : Type u) [CommGroup G]

/-- The multiplicative Kalton map
`TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure {(a : G)}) →* G` sending a finitely
supported tuple to the product of its coordinates in `G`. -/
@[expose]
noncomputable def kaltonHom (A : Set G) :
    TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) →* G :=
  liftMonoidHom (G := fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))
    fun a ↦ (Subgroup.closure ({(a : G)} : Set G)).subtype

/-- Definitional characterization of `TychonoffMulDirectSum.kaltonHom`. -/
theorem kaltonHom_def (A : Set G) :
    kaltonHom G A = liftMonoidHom (G := fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))
      fun a ↦ (Subgroup.closure ({(a : G)} : Set G)).subtype := rfl

@[simp, grind =]
theorem kaltonHom_single (A : Set G) (a : A)
    (x : Subgroup.closure ({(a : G)} : Set G)) :
    kaltonHom G A (single a x) = (x : G) :=
  liftMonoidHom_single (G := fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) _ a x

/-- Formula for `kaltonHom G A x` as the finite product of its coordinates over `x.support`. -/
theorem kaltonHom_eq_prod (A : Set G)
    (x : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))) :
    kaltonHom G A x = ∏ a ∈ by classical exact x.support, (x a : G) := by
  classical
  exact liftMonoidHom_eq_prod (G := fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) _ x

/-- The range of the multiplicative Kalton map `kaltonHom G A` is `Subgroup.closure A`. -/
theorem range_kaltonHom (A : Set G) :
    (kaltonHom G A).range = Subgroup.closure A := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [kaltonHom_eq_prod]
    exact prod_mem fun a _ ↦ Subgroup.closure_mono (singleton_subset_iff.mpr a.property)
      (x a).property
  · rw [Subgroup.closure_le]
    intro a ha
    refine ⟨single (G := fun x : A ↦ Subgroup.closure ({(x : G)} : Set G))
      ⟨a, ha⟩ ⟨a, Subgroup.subset_closure (Set.mem_singleton a)⟩, ?_⟩
    dsimp only
    rw [kaltonHom_single]

/-- Uniqueness of the multiplicative Kalton map: `kaltonHom G A` is the unique monoid homomorphism
restricting to the subgroup inclusion on every summand `single a`. -/
theorem kaltonHom_unique (A : Set G)
    (φ : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) →* G)
    (hφ : ∀ (a : A) (x : Subgroup.closure ({(a : G)} : Set G)), φ (single a x) = (x : G)) :
    φ = kaltonHom G A :=
  monoidHom_ext fun a x ↦ (hφ a x).trans (kaltonHom_single G A a x).symm

/-- The multiplicative Kalton map `kaltonHom G A` is a topological embedding if and only if it
restricts to a topological group isomorphism onto `Subgroup.closure A`. -/
theorem isEmbedding_kaltonHom_iff [TopologicalSpace G] (A : Set G) :
    IsEmbedding (kaltonHom G A) ↔
      ∃ e : TychonoffMulDirectSum A
          (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) ≃ₜ* Subgroup.closure A,
        ∀ x, (e x : G) = kaltonHom G A x := by
  refine ⟨fun hemb ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let f : TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G)) →*
        Subgroup.closure A :=
      (kaltonHom G A).codRestrict (Subgroup.closure A) fun x ↦
        (range_kaltonHom G A) ▸ ⟨x, rfl⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ hemb.injective (congrArg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := show y ∈ (kaltonHom G A).range from (range_kaltonHom G A).symm ▸ hy
      exact ⟨x, rfl⟩
    let eMul := MulEquiv.ofBijective f hbij
    have hcont_to : Continuous eMul := IsInducing.subtypeVal.continuous_iff.mpr hemb.continuous
    have he_emb : IsEmbedding eMul :=
      hemb.of_comp hcont_to continuous_subtypeVal
    have hinv_comp : (⇑eMul ∘ ⇑eMul.symm) = id := funext eMul.apply_symm_apply
    have hcont_inv : Continuous eMul.symm :=
      (he_emb.isInducing.continuous_iff (f := ⇑eMul.symm)).mpr
        (show Continuous (⇑eMul ∘ ⇑eMul.symm) from hinv_comp ▸ continuous_id)
    exact ⟨{ toMulEquiv := eMul, continuous_toFun := hcont_to, continuous_invFun := hcont_inv },
      fun _ ↦ rfl⟩
  · have hcomp : ⇑(kaltonHom G A) = Subtype.val ∘ ⇑e := funext fun x ↦ (he x).symm
    rw [hcomp]
    exact IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding

end Kalton

end TychonoffMulDirectSum

/-! ### Concrete `[Nontrivial]` Witnesses -/

namespace TychonoffDirectSum

/-- `TychonoffDirectSum ι A` is nontrivial whenever at least one summand `A i` is nontrivial. -/
theorem nontrivial_of_nontrivial {ι : Type u} {A : ι → Type v} [∀ i, AddCommMonoid (A i)]
    (i : ι) [Nontrivial (A i)] : Nontrivial (TychonoffDirectSum ι A) :=
  let ⟨a, b, hab⟩ := exists_pair_ne (A i)
  ⟨⟨single i a, single i b, fun h ↦ hab (single_injective i h)⟩⟩

/-- Positive `[Nontrivial]` witness: `TychonoffDirectSum ℕ (fun _ ↦ ℝ)` is nontrivial. -/
theorem nontrivial_nat_real : Nontrivial (TychonoffDirectSum ℕ (fun _ ↦ ℝ)) :=
  nontrivial_of_nontrivial 0

/-- Positive `[Nontrivial]` witness: `TychonoffDirectSum ℕ (fun _ ↦ ℤ)` is nontrivial. -/
theorem nontrivial_nat_int : Nontrivial (TychonoffDirectSum ℕ (fun _ ↦ ℤ)) :=
  nontrivial_of_nontrivial 0

/-- Negative `[Nontrivial]` witness: `TychonoffDirectSum ℕ (fun _ ↦ ℝ)` is not discrete. -/
theorem not_discreteTopology_nat_real :
    ¬ DiscreteTopology (TychonoffDirectSum ℕ (fun _ ↦ ℝ)) := by
  refine not_discreteTopology_of_infinite_nontrivial (ι := ℕ) (A := fun _ ↦ ℝ) ?_
  have huniv : ({_i : ℕ | Nontrivial ℝ} : Set ℕ) = Set.univ :=
    Set.ext fun _ ↦ iff_true_intro inferInstance
  rw [huniv]
  exact Set.infinite_univ_iff.mpr inferInstance

/-- Negative `[Nontrivial]` witness: `TychonoffDirectSum ℕ (fun _ ↦ ℤ)` is not discrete. -/
theorem not_discreteTopology_nat_int :
    ¬ DiscreteTopology (TychonoffDirectSum ℕ (fun _ ↦ ℤ)) := by
  refine not_discreteTopology_of_infinite_nontrivial (ι := ℕ) (A := fun _ ↦ ℤ) ?_
  have huniv : ({_i : ℕ | Nontrivial ℤ} : Set ℕ) = Set.univ :=
    Set.ext fun _ ↦ iff_true_intro inferInstance
  rw [huniv]
  exact Set.infinite_univ_iff.mpr inferInstance

end TychonoffDirectSum

end PaperLib

end
