/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.Tactic.Abel

/-!
# The Loday--Ronco Hopf Algebra of Planar Binary Trees

This module constructs the universe-polymorphic Loday--Ronco connected graded Hopf algebra
`BinaryTree.LodayRonco R` of rooted planar binary trees (Loday and Ronco, *Adv. Math.* **139**
(1998), 293--309) over an arbitrary commutative (semi)ring `R` under standard Lean axioms.

## Main declarations

- `BinaryTree.LodayRonco`, `BinaryTree.LodayRonco.of`, `BinaryTree.LodayRonco.coeff`,
  `BinaryTree.LodayRonco.of_injective`, `BinaryTree.LodayRonco.liftLinear`,
  `BinaryTree.LodayRonco.homogeneousSubmodule`:
  free `R`-module on `BinaryTree Unit`, basis elements, coordinate functionals, universal
  linear property, and degree-`n` homogeneous submodules.
- `BinaryTree.LodayRonco.graftLin`, `BinaryTree.LodayRonco.mulTree`,
  `BinaryTree.LodayRonco.mulLinear`, `BinaryTree.LodayRonco.instSemiring`,
  `BinaryTree.LodayRonco.instAlgebra`, `BinaryTree.LodayRonco.not_comm_of_nontrivial`,
  `BinaryTree.LodayRonco.of_corolla_pow`,
  `BinaryTree.LodayRonco.sum_treesOfNumNodesEq_mul_sum_treesOfNumNodesEq`:
  root grafting, recursive Loday--Ronco multiplication, associativity, unitality,
  noncommutativity witness, and corolla power / Catalan sum identities.
- `BinaryTree.LodayRonco.graftTensor`, `BinaryTree.LodayRonco.comulTree`,
  `BinaryTree.LodayRonco.comulLinear`, `BinaryTree.LodayRonco.counitLinear`,
  `BinaryTree.LodayRonco.instCoalgebra`, `BinaryTree.LodayRonco.instBialgebra`,
  `BinaryTree.LodayRonco.comul_of_corolla`,
  `BinaryTree.LodayRonco.isPrimitiveElem_of_corolla`,
  `BinaryTree.LodayRonco.not_isCocomm_of_nontrivial`:
  coassociative coproduct, counit, bialgebra compatibility, primitivity of the corolla generator,
  and non-cocommutativity witness.
- `BinaryTree.LodayRonco.decomposeLinear`, `BinaryTree.LodayRonco.instGradedAlgebra`,
  `BinaryTree.LodayRonco.instRing`, `BinaryTree.LodayRonco.instIsConnectedGraded`,
  `BinaryTree.LodayRonco.instIsTakeuchiConilpotent`, `BinaryTree.LodayRonco.instHopfAlgebra`,
  `BinaryTree.LodayRonco.antipode_of_corolla`,
  `BinaryTree.LodayRonco.antipode_of_corolla_pow`:
  connected `ℕ`-grading, Takeuchi conilpotency, Hopf algebra structure, and antipode formulas.

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BinaryTree TensorProduct

namespace BinaryTree

universe u v

/-- The Loday--Ronco algebra `BinaryTree.LodayRonco R` over `R`, spanned freely over `R` by
all planar binary trees `BinaryTree Unit`. -/
structure LodayRonco (R : Type u) [CommSemiring R] : Type u where
  /-- Underlying finitely supported coefficient function on `BinaryTree Unit`. -/
  toFinsupp : BinaryTree Unit →₀ R

namespace LodayRonco

/-! ### 1. Free module basis, coordinate functionals, and homogeneous subspaces -/

section Module
variable {R : Type u} [CommSemiring R]

/-- Additive commutative monoid structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (LodayRonco R) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc x y z := congrArg mk (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := congrArg mk (zero_add x.toFinsupp)
  add_zero x := congrArg mk (add_zero x.toFinsupp)
  nsmul_zero x := congrArg mk (zero_nsmul x.toFinsupp)
  nsmul_succ n x := congrArg mk (succ_nsmul x.toFinsupp n)
  add_comm x y := congrArg mk (add_comm x.toFinsupp y.toFinsupp)

/-- `R`-module structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instModule : Module R (LodayRonco R) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul x := congrArg mk (one_smul R x.toFinsupp)
  mul_smul r s x := congrArg mk (mul_smul r s x.toFinsupp)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := congrArg mk (add_smul r s x.toFinsupp)
  zero_smul x := congrArg mk (zero_smul R x.toFinsupp)

@[simp] private lemma toFinsupp_zero : (0 : LodayRonco R).toFinsupp = 0 := rfl

@[simp] private lemma toFinsupp_add (x y : LodayRonco R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] private lemma toFinsupp_smul (r : R) (x : LodayRonco R) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

variable (R) in
private def toFinsuppLinearEquiv : LodayRonco R ≃ₗ[R] (BinaryTree Unit →₀ R) :=
  { toFun := toFinsupp, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Basis element `of t` indexed by a planar binary tree `t : BinaryTree Unit`. -/
noncomputable def of (t : BinaryTree Unit) : LodayRonco R := ⟨Finsupp.single t 1⟩

@[simp] private lemma toFinsupp_of (t : BinaryTree Unit) :
    (of (R := R) t).toFinsupp = Finsupp.single t 1 := rfl

/-- Coordinate functional extracting the `t`-coefficient of an element of `LodayRonco R`. -/
def coeff (t : BinaryTree Unit) : LodayRonco R →ₗ[R] R :=
  { toFun := fun x ↦ x.toFinsupp t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma coeff_apply (t : BinaryTree Unit) (x : LodayRonco R) :
    coeff t x = x.toFinsupp t := rfl

/-- Extensionality for `BinaryTree.LodayRonco R` via tree coordinates `coeff t`. -/
@[ext] theorem ext {x y : LodayRonco R} (h : ∀ t : BinaryTree Unit, coeff t x = coeff t y) :
    x = y := by
  cases x; cases y; congr 1; ext t; exact h t

/-- Evaluation of coordinate `coeff t` on basis element `of s`. -/
@[simp, grind =] theorem coeff_of (t s : BinaryTree Unit) :
    coeff (R := R) t (of s) = if s = t then 1 else 0 := by
  rw [coeff_apply, toFinsupp_of, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Coordinate of `of t` at `t` equals `1`. -/
theorem coeff_of_self (t : BinaryTree Unit) : coeff (R := R) t (of t) = 1 := by simp

/-- The basis embedding `of : BinaryTree Unit → LodayRonco R` is injective over any nontrivial
commutative semiring `R`. -/
theorem of_injective [Nontrivial R] : Function.Injective (of (R := R)) := fun t₁ t₂ h ↦ by
  by_contra hne
  have hc := congrArg (coeff (R := R) t₁) h
  rw [coeff_of_self, coeff_of, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne] at hc
  exact one_ne_zero hc

/-- Nontriviality of `LodayRonco R` over a nontrivial commutative semiring `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (LodayRonco R) :=
  ⟨⟨of .nil, 0, fun h ↦ one_ne_zero (α := R) <| by
    have hc := congrArg (coeff (R := R) .nil) h; rwa [coeff_of_self, map_zero] at hc⟩⟩

/-- Linear induction principle for `BinaryTree.LodayRonco R`. -/
@[elab_as_elim] theorem induction_on {motive : LodayRonco R → Prop} (x : LodayRonco R)
    (zero : motive 0) (smul_of : ∀ (t : BinaryTree Unit) (r : R), motive (r • of t))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add ⟨f⟩ ⟨g⟩ hf hg
  | single t r =>
    have hsr : (⟨Finsupp.single t r⟩ : LodayRonco R) = r • of t :=
      congrArg mk (by rw [toFinsupp_of, Finsupp.smul_single, smul_eq_mul, mul_one])
    rw [hsr]; exact smul_of t r

variable (R) in
private def curryTreeEquiv {M : Type v} [AddCommMonoid M] [Module R M] :
    (BinaryTree Unit → M) ≃ₗ[R] (BinaryTree Unit → R →ₗ[R] M) where
  toFun f t := (LinearMap.ringLmapEquivSelf R R M).symm (f t)
  invFun g t := LinearMap.ringLmapEquivSelf R R M (g t)
  left_inv f := by ext t; simp
  right_inv g := by ext t; simp
  map_add' f g := by ext t; simp
  map_smul' r f := by ext t; simp

variable (R) in
/-- Universal property of `BinaryTree.LodayRonco R` as the free `R`-module on
`BinaryTree Unit`. -/
noncomputable def liftLinear {M : Type v} [AddCommMonoid M] [Module R M] :
    (BinaryTree Unit → M) ≃ₗ[R] (LodayRonco R →ₗ[R] M) :=
  (curryTreeEquiv R).trans <| (Finsupp.lsum R).trans <|
    LinearEquiv.arrowCongr (toFinsuppLinearEquiv R).symm (LinearEquiv.refl R M)

/-- Evaluation of `liftLinear R f` on basis element `of t`. -/
@[simp, grind =] theorem liftLinear_of {M : Type v} [AddCommMonoid M] [Module R M]
    (f : BinaryTree Unit → M) (t : BinaryTree Unit) : liftLinear R f (of t) = f t := by
  simp [liftLinear, curryTreeEquiv, toFinsuppLinearEquiv, of]

/-- Two `R`-linear maps out of `LodayRonco R` are equal if they agree on all `of t`. -/
theorem linearMap_ext {M : Type v} [AddCommMonoid M] [Module R M] {f g : LodayRonco R →ₗ[R] M}
    (h : ∀ t : BinaryTree Unit, f (of t) = g (of t)) : f = g :=
  (liftLinear R).symm.injective (funext h)

/-- Two `R`-bilinear maps out of `LodayRonco R` agree if they agree on all `(of l, of r)`. -/
theorem linearMap_ext₂ {M : Type v} [AddCommMonoid M] [Module R M]
    {f g : LodayRonco R →ₗ[R] LodayRonco R →ₗ[R] M}
    (h : ∀ l r : BinaryTree Unit, f (of l) (of r) = g (of l) (of r)) : f = g :=
  linearMap_ext fun l ↦ linearMap_ext fun r ↦ h l r

variable (R) in
/-- The `n`-th homogeneous submodule of `LodayRonco R`, spanned by trees with `n` internal
nodes. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (LodayRonco R) where
  carrier := {x | ∀ t : BinaryTree Unit, t.numNodes ≠ n → coeff t x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy t ht := by rw [map_add, hx t ht, hy t ht, add_zero]
  smul_mem' r x hx t ht := by rw [map_smul, hx t ht, smul_eq_mul, mul_zero]

/-- Membership characterization for `homogeneousSubmodule R n`. -/
@[simp, grind =] theorem mem_homogeneousSubmodule {n : ℕ} {x : LodayRonco R} :
    x ∈ homogeneousSubmodule R n ↔ ∀ t : BinaryTree Unit, t.numNodes ≠ n → coeff t x = 0 := by
  rfl

/-- Every basis element `of t` belongs to `homogeneousSubmodule R t.numNodes`. -/
theorem of_mem_homogeneousSubmodule (t : BinaryTree Unit) :
    of (R := R) t ∈ homogeneousSubmodule R t.numNodes := fun s hs ↦ by
  rw [coeff_of, ite_eq_right_iff]; exact fun h ↦ absurd (congrArg numNodes h.symm) hs

private lemma eq_sum_of_mem_homogeneousSubmodule {n : ℕ} {x : LodayRonco R}
    (hx : x ∈ homogeneousSubmodule R n) :
    x = ∑ t ∈ treesOfNumNodesEq n, coeff t x • of t := by
  ext s; rw [map_sum]; by_cases hs : s.numNodes = n
  · rw [Finset.sum_eq_single s]
    · rw [map_smul, coeff_of_self, smul_eq_mul, mul_one]
    · intro t _ hts
      rw [map_smul, coeff_of, ite_eq_right_iff.mpr fun h ↦ absurd h hts, smul_eq_mul, mul_zero]
    · exact fun hmem ↦ (hmem (mem_treesOfNumNodesEq.mpr hs)).elim
  · rw [hx s hs, Finset.sum_eq_zero]; intro t ht
    have hts : t ≠ s := fun h ↦ hs (h ▸ mem_treesOfNumNodesEq.mp ht)
    rw [map_smul, coeff_of, ite_eq_right_iff.mpr fun h ↦ absurd h hts, smul_eq_mul, mul_zero]

end Module

/-! ### 2. Loday--Ronco grafting product, associativity, and corolla powers -/

section Algebra
variable {R : Type u} [CommSemiring R]

/-- Bilinear root grafting `graftLin (of l) (of r) = of (l △ r)` on `LodayRonco R`. -/
noncomputable def graftLin : LodayRonco R →ₗ[R] LodayRonco R →ₗ[R] LodayRonco R :=
  liftLinear R fun l ↦ liftLinear R fun r ↦ of (l △ r)

/-- Evaluation of `graftLin` on basis elements `of l` and `of r`. -/
@[simp, grind =] theorem graftLin_of (l r : BinaryTree Unit) :
    graftLin (R := R) (of l) (of r) = of (l △ r) := by simp [graftLin]

/-- Recursive Loday--Ronco product of two planar binary trees. -/
noncomputable def mulTree : BinaryTree Unit → BinaryTree Unit → LodayRonco R
  | .nil, t₂ => of t₂
  | t₁, .nil => of t₁
  | .node () l₁ r₁, .node () l₂ r₂ =>
    graftLin (mulTree (l₁ △ r₁) l₂) (of r₂) + graftLin (of l₁) (mulTree r₁ (l₂ △ r₂))
termination_by t₁ t₂ => t₁.numNodes + t₂.numNodes
decreasing_by
  · simp [BinaryTree.numNodes]
  · simp [BinaryTree.numNodes]

/-- Left leaf unit law for `mulTree`. -/
@[simp, grind =] theorem mulTree_nil_left (t : BinaryTree Unit) :
    mulTree (R := R) .nil t = of t := by
  cases t with
  | nil => rw [mulTree]
  | node u _ _ => cases u; rw [mulTree]

/-- Right leaf unit law for `mulTree`. -/
@[simp, grind =] theorem mulTree_nil_right (t : BinaryTree Unit) :
    mulTree (R := R) t .nil = of t := by
  cases t with
  | nil => rw [mulTree]
  | node u _ _ => cases u; rw [mulTree]; intro h; cases h

/-- Recursive expansion of `mulTree` on two non-leaf trees. -/
@[simp, grind =] theorem mulTree_node_node (l₁ r₁ l₂ r₂ : BinaryTree Unit) :
    mulTree (R := R) (l₁ △ r₁) (l₂ △ r₂) =
      graftLin (mulTree (l₁ △ r₁) l₂) (of r₂) + graftLin (of l₁) (mulTree r₁ (l₂ △ r₂)) := by
  rw [mulTree]

/-- The `R`-bilinear Loday--Ronco multiplication map on `LodayRonco R`. -/
noncomputable def mulLinear : LodayRonco R →ₗ[R] LodayRonco R →ₗ[R] LodayRonco R :=
  liftLinear R fun t₁ ↦ liftLinear R fun t₂ ↦ mulTree t₁ t₂

/-- Evaluation of `mulLinear` on basis elements `of t₁` and `of t₂`. -/
@[simp, grind =] theorem mulLinear_of (t₁ t₂ : BinaryTree Unit) :
    mulLinear (R := R) (of t₁) (of t₂) = mulTree t₁ t₂ := by simp [mulLinear]

private lemma mulLinear_nil_left (x : LodayRonco R) : mulLinear (R := R) (of .nil) x = x :=
  LinearMap.congr_fun
    (linearMap_ext (f := mulLinear (of .nil)) (g := LinearMap.id) fun t ↦ by simp) x

private lemma mulLinear_nil_right (x : LodayRonco R) : mulLinear (R := R) x (of .nil) = x :=
  LinearMap.congr_fun
    (linearMap_ext (f := mulLinear.flip (of .nil)) (g := LinearMap.id) fun t ↦ by simp) x

private lemma mulLinear_graftLin_left (a b : LodayRonco R) (l r : BinaryTree Unit) :
    mulLinear (R := R) (graftLin a b) (of (l △ r)) =
      graftLin (mulLinear (graftLin a b) (of l)) (of r) +
        graftLin a (mulLinear b (of (l △ r))) := by
  induction a using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | smul_of u r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add]; congr 1
    induction b using induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
    | smul_of v r₂ =>
      simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add]; congr 1
      simp [mulTree_node_node]

private lemma mulLinear_graftLin_right (l r : BinaryTree Unit) (c d : LodayRonco R) :
    mulLinear (R := R) (of (l △ r)) (graftLin c d) =
      graftLin (mulLinear (of (l △ r)) c) d +
        graftLin (of l) (mulLinear (of r) (graftLin c d)) := by
  induction c using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | smul_of u r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; rw [← smul_add]; congr 1
    induction d using induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | smul_of v r₂ =>
      simp only [map_smul]; rw [← smul_add]; congr 1
      simp [mulTree_node_node]

private lemma mulLinear_tree_assoc : ∀ (n : ℕ) (t₁ t₂ t₃ : BinaryTree Unit),
    t₁.numNodes + t₂.numNodes + t₃.numNodes ≤ n →
    mulLinear (R := R) (mulTree t₁ t₂) (of t₃) = mulLinear (R := R) (of t₁) (mulTree t₂ t₃) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ t₃ hn
    cases t₁ using BinaryTree.unitRecOn with
    | base => simp [mulLinear_nil_left]
    | ind l₁ r₁ =>
      cases t₂ using BinaryTree.unitRecOn with
      | base => simp
      | ind l₂ r₂ =>
        cases t₃ using BinaryTree.unitRecOn with
        | base => simp [mulLinear_nil_right]
        | ind l₃ r₃ =>
          have hsz : (l₁ △ r₁).numNodes + (l₂ △ r₂).numNodes + (l₃ △ r₃).numNodes ≤ n := hn
          have h1 : (l₁ △ r₁).numNodes + (l₂ △ r₂).numNodes + l₃.numNodes < n := by
            simp only [BinaryTree.numNodes] at hsz ⊢; omega
          have h2 : r₁.numNodes + (l₂ △ r₂).numNodes + (l₃ △ r₃).numNodes < n := by
            simp only [BinaryTree.numNodes] at hsz ⊢; omega
          have ih1 := ih _ h1 (l₁ △ r₁) (l₂ △ r₂) l₃ le_rfl
          have ih2 := ih _ h2 r₁ (l₂ △ r₂) (l₃ △ r₃) le_rfl
          rw [mulTree_node_node, map_add, LinearMap.add_apply, mulLinear_graftLin_left,
            mulLinear_graftLin_left]
          rw [mulTree_node_node l₂ r₂ l₃ r₃, map_add, mulLinear_graftLin_right,
            mulLinear_graftLin_right]
          have hL : graftLin (R := R)
              (mulLinear (graftLin (mulTree (l₁ △ r₁) l₂) (of r₂)) (of l₃)) (of r₃) +
              graftLin (mulLinear (graftLin (of l₁) (mulTree r₁ (l₂ △ r₂))) (of l₃)) (of r₃) =
              graftLin (mulLinear (of (l₁ △ r₁)) (mulTree (l₂ △ r₂) l₃)) (of r₃) := by
            rw [← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add,
              ← mulTree_node_node, ih1]
          have hR : graftLin (R := R) (of l₁)
              (mulLinear (of r₁) (graftLin (mulTree (l₂ △ r₂) l₃) (of r₃))) +
              graftLin (of l₁)
                (mulLinear (of r₁) (graftLin (of l₂) (mulTree r₂ (l₃ △ r₃)))) =
              graftLin (of l₁) (mulLinear (mulTree r₁ (l₂ △ r₂)) (of (l₃ △ r₃))) := by
            rw [← map_add, ← map_add, ← mulTree_node_node, ih2]
          rw [add_add_add_comm, hL, ← hR,
            ← mulLinear_of (l₁ △ r₁) l₂, ← mulLinear_of r₂ (l₃ △ r₃)]; abel

private lemma mulLinear_assoc (x y z : LodayRonco R) :
    mulLinear (mulLinear x y) z = mulLinear x (mulLinear y z) := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul_of t₁ r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul_of t₂ r₂ =>
      simp only [map_smul, LinearMap.smul_apply]; congr 1
      induction z using induction_on with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | smul_of t₃ r₃ =>
        simp only [map_smul, mulLinear_of]
        exact congrArg (r₃ • ·)
          (mulLinear_tree_assoc (t₁.numNodes + t₂.numNodes + t₃.numNodes) t₁ t₂ t₃ le_rfl)

/-- Associative unital `Semiring` structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instSemiring : Semiring (LodayRonco R) where
  __ := instAddCommMonoid
  one := of .nil
  mul x y := mulLinear x y
  mul_assoc x y z := by exact mulLinear_assoc x y z
  one_mul x := by exact mulLinear_nil_left x
  mul_one x := by exact mulLinear_nil_right x
  zero_mul x := by change mulLinear 0 x = 0; simp
  mul_zero x := by change mulLinear x 0 = 0; simp
  left_distrib x y z := map_add (mulLinear x) y z
  right_distrib x y z := LinearMap.congr_fun (map_add mulLinear x y) z

/-- The multiplicative identity of `LodayRonco R` is `of .nil`. -/
theorem one_def : (1 : LodayRonco R) = of .nil := by rfl

/-- The basis element `of .nil` is `1 : LodayRonco R`. -/
@[simp, grind =] theorem of_nil_eq_one : of (R := R) .nil = 1 := by rfl

/-- Left multiplication by `of .nil` is the identity on `LodayRonco R`. -/
theorem of_nil_mul (x : LodayRonco R) : of (R := R) .nil * x = x := by
  rw [of_nil_eq_one, one_mul]

/-- Right multiplication by `of .nil` is the identity on `LodayRonco R`. -/
theorem mul_of_nil (x : LodayRonco R) : x * of (R := R) .nil = x := by
  rw [of_nil_eq_one, mul_one]

/-- Multiplication of basis elements `of t₁` and `of t₂` evaluates via `mulTree`. -/
@[simp, grind =] theorem of_mul_of (t₁ t₂ : BinaryTree Unit) :
    of (R := R) t₁ * of (R := R) t₂ = mulTree t₁ t₂ := mulLinear_of t₁ t₂

/-- `R`-algebra structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instAlgebra : Algebra R (LodayRonco R) :=
  Algebra.ofModule
    (fun r x y ↦ by change mulLinear (r • x) y = r • mulLinear x y; simp)
    (fun r x y ↦ by change mulLinear x (r • y) = r • mulLinear x y; simp)

/-- Action of `algebraMap R (LodayRonco R)` as scalar multiples of `of .nil`. -/
@[simp, grind =] theorem algebraMap_apply (r : R) :
    algebraMap R (LodayRonco R) r = r • of .nil := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

/-- Over any nontrivial commutative semiring `R`, `LodayRonco R` is noncommutative. -/
theorem not_comm_of_nontrivial [Nontrivial R] :
    ∃ x y : LodayRonco R, x * y ≠ y * x := by
  refine ⟨of corolla, of (corolla △ .nil), fun h ↦ ?_⟩
  have hc := congrArg (coeff (R := R) (corolla △ corolla)) h
  have h1 : of (R := R) corolla * of (corolla △ .nil) =
      of ((corolla △ .nil) △ .nil) + of ((.nil △ corolla) △ .nil) +
        of (.nil △ (corolla △ .nil)) := by
    rw [of_mul_of, corolla_def, mulTree_node_node, mulTree_node_node]
    simp only [mulTree_nil_left, mulTree_nil_right, map_add, LinearMap.add_apply, graftLin_of,
      add_assoc, ← corolla_def]
  have h2 : of (R := R) (corolla △ .nil) * of corolla =
      of ((corolla △ .nil) △ .nil) + of (corolla △ corolla) := by
    rw [of_mul_of, corolla_def, mulTree_node_node]
    simp only [mulTree_nil_left, mulTree_nil_right, graftLin_of, ← corolla_def]
  rw [h1, h2] at hc
  simp only [map_add, coeff_of, corolla_def] at hc
  simp at hc

private lemma sum_treesOfNumNodesEq_mul_corolla : ∀ (n : ℕ) (k : ℕ), k ≤ n →
    (∑ t ∈ treesOfNumNodesEq k, of (R := R) t) * of corolla =
      ∑ t ∈ treesOfNumNodesEq (k + 1), of (R := R) t := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    cases k with
    | zero =>
      rw [treesOfNumNodesEq_zero, Finset.sum_singleton, of_nil_mul, treesOfNumNodesEq_succ,
        show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.singleton_biUnion,
        treesOfNumNodesEq_zero, pairwiseNode, Finset.sum_map, Finset.sum_product,
        Finset.sum_singleton, Finset.sum_singleton]
      exact congrArg of corolla_def.symm
    | succ m =>
      let S (d : ℕ) : LodayRonco R := ∑ t ∈ treesOfNumNodesEq d, of (R := R) t
      have hsucc (d : ℕ) : S (d + 1) =
          ∑ ij ∈ Finset.antidiagonal d, graftLin (S ij.1) (S ij.2) := by
        dsimp only [S]
        rw [treesOfNumNodesEq_succ, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [pairwiseNode, Finset.sum_map, Finset.sum_product]
          change ∑ l ∈ treesOfNumNodesEq ij.1, ∑ r ∈ treesOfNumNodesEq ij.2,
              of (R := R) (l △ r) = _
          simp only [← graftLin_of]; simp_rw [← map_sum]
          rw [← LinearMap.sum_apply]; congr 1; rw [map_sum]
        · intro ij₁ _ ij₂ _ hne
          refine Finset.disjoint_left.mpr fun t h₁ h₂ ↦ ?_
          rw [Finset.mem_map] at h₁ h₂
          rcases h₁ with ⟨⟨l₁, r₁⟩, hl₁, rfl⟩
          rcases h₂ with ⟨⟨l₂, r₂⟩, hl₂, heq⟩
          change node () l₂ r₂ = node () l₁ r₁ at heq
          rcases heq with ⟨rfl, rfl⟩
          rcases Finset.mem_product.mp hl₁ with ⟨hl₁, hr₁⟩
          rcases Finset.mem_product.mp hl₂ with ⟨hl₂, hr₂⟩
          have e1 := (mem_treesOfNumNodesEq.mp hl₁).symm.trans (mem_treesOfNumNodesEq.mp hl₂)
          have e2 := (mem_treesOfNumNodesEq.mp hr₁).symm.trans (mem_treesOfNumNodesEq.mp hr₂)
          exact hne (Prod.ext e1 e2)
      have hgraft (x y : LodayRonco R) :
          graftLin x y * of corolla =
            graftLin (graftLin x y) (of .nil) + graftLin x (y * of corolla) := by
        have h0 := mulLinear_graftLin_left x y .nil .nil
        rw [mulLinear_nil_right, ← corolla_def] at h0; exact h0
      change S (m + 1) * of corolla = S (m + 1 + 1)
      rw [hsucc m, Finset.sum_mul]; simp_rw [hgraft, Finset.sum_add_distrib]
      have hfst : (∑ ij ∈ Finset.antidiagonal m,
            graftLin (graftLin (S ij.1) (S ij.2)) (of (R := R) .nil)) =
          graftLin (S (m + 1)) (S 0) := by
        rw [show S 0 = of (R := R) .nil by simp [S, treesOfNumNodesEq_zero], hsucc m]
        simp_rw [map_sum, LinearMap.sum_apply]
      have hsnd : (∑ ij ∈ Finset.antidiagonal m, graftLin (S ij.1) (S ij.2 * of corolla)) =
          ∑ ij ∈ Finset.antidiagonal m, graftLin (S ij.1) (S (ij.2 + 1)) := by
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hle : ij.2 ≤ m := (Finset.mem_antidiagonal.mp hij) ▸ Nat.le_add_left _ _
        rw [ih m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk) ij.2 hle]
      rw [hfst, hsnd, hsucc (m + 1)]
      have hmem0 : (m + 1, 0) ∈ Finset.antidiagonal (m + 1) :=
        Finset.mem_antidiagonal.mpr (Nat.add_zero (m + 1))
      conv_rhs => rw [← Finset.add_sum_erase (Finset.antidiagonal (m + 1)) _ hmem0]
      congr 1
      refine Finset.sum_bij (fun ij _ ↦ (ij.1, ij.2 + 1))
        (fun ij hij ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ Nat.succ_ne_zero _ (congrArg Prod.snd h),
           Finset.mem_antidiagonal.mpr (by have := Finset.mem_antidiagonal.mp hij; omega)⟩)
        (fun ij₁ _ ij₂ _ h ↦ by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (Nat.succ.inj h2))
        (fun ⟨a, b⟩ hab ↦ by
          rcases Finset.mem_erase.mp hab with ⟨hne, habm⟩
          have hsum : a + b = m + 1 := Finset.mem_antidiagonal.mp habm
          cases b with
          | zero => exact (hne (Prod.ext hsum rfl)).elim
          | succ b' => exact ⟨(a, b'), Finset.mem_antidiagonal.mpr (by omega), rfl⟩)
        (fun _ _ ↦ rfl)

/-- The `n`-th power of the corolla generator `of corolla` equals the sum of all trees with `n`
internal vertices. -/
theorem of_corolla_pow (n : ℕ) :
    (of (R := R) BinaryTree.corolla) ^ n = ∑ t ∈ BinaryTree.treesOfNumNodesEq n, of t := by
  induction n with
  | zero => simp [treesOfNumNodesEq_zero]
  | succ n ih => rw [pow_succ, ih]; exact sum_treesOfNumNodesEq_mul_corolla n n le_rfl

/-- Multiplication law for powers of the corolla generator `of BinaryTree.corolla`. -/
theorem of_corolla_pow_add (m n : ℕ) :
    (of (R := R) BinaryTree.corolla) ^ m * (of (R := R) BinaryTree.corolla) ^ n =
      (of (R := R) BinaryTree.corolla) ^ (m + n) :=
  (pow_add _ m n).symm

/-- Multiplying the sums of trees with `m` and `n` internal vertices yields the sum of trees with
`m + n` internal vertices. -/
theorem sum_treesOfNumNodesEq_mul_sum_treesOfNumNodesEq (m n : ℕ) :
    (∑ t ∈ BinaryTree.treesOfNumNodesEq m, of (R := R) t) *
        (∑ t ∈ BinaryTree.treesOfNumNodesEq n, of (R := R) t) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (m + n), of (R := R) t := by
  rw [← of_corolla_pow, ← of_corolla_pow, ← of_corolla_pow, pow_add]

end Algebra

/-! ### 3. Coalgebra and bialgebra structure, primitivity, and non-cocommutativity -/

section Bialgebra
variable {R : Type u} [CommSemiring R]

/-- Tensor-level grafting `(x₁ ⊗ x₂, y₁ ⊗ y₂) ↦ (x₁ * y₁) ⊗ graftLin x₂ y₂`. -/
noncomputable def graftTensor :
    (LodayRonco R ⊗[R] LodayRonco R) →ₗ[R]
      (LodayRonco R ⊗[R] LodayRonco R) →ₗ[R] (LodayRonco R ⊗[R] LodayRonco R) :=
  _root_.TensorProduct.lift
    { toFun := fun x₁ ↦
        { toFun := fun x₂ ↦
            _root_.TensorProduct.map (LinearMap.mul R (LodayRonco R) x₁) (graftLin x₂)
          map_add' := fun a b ↦ by ext y₁ y₂; simp [_root_.TensorProduct.tmul_add]
          map_smul' := fun r a ↦ by ext y₁ y₂; simp [_root_.TensorProduct.tmul_smul] }
      map_add' := fun a b ↦ by ext x₂ y₁ y₂; simp [_root_.TensorProduct.add_tmul]
      map_smul' := fun r a ↦ by ext x₂ y₁ y₂; simp [_root_.TensorProduct.smul_tmul'] }

/-- Evaluation of `graftTensor` on pure tensors. -/
@[simp, grind =] theorem graftTensor_tmul (x₁ x₂ y₁ y₂ : LodayRonco R) :
    graftTensor (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) = (x₁ * y₁) ⊗ₜ[R] graftLin x₂ y₂ := by
  simp [graftTensor]

/-- Recursive Loday--Ronco coproduct on planar binary trees. -/
noncomputable def comulTree : BinaryTree Unit → LodayRonco R ⊗[R] LodayRonco R
  | .nil => (1 : LodayRonco R) ⊗ₜ[R] 1
  | .node () l r => of (l △ r) ⊗ₜ[R] 1 + graftTensor (comulTree l) (comulTree r)

/-- The `R`-linear coproduct on `BinaryTree.LodayRonco R`. -/
noncomputable def comulLinear : LodayRonco R →ₗ[R] LodayRonco R ⊗[R] LodayRonco R :=
  liftLinear R comulTree

/-- The `R`-linear counit on `BinaryTree.LodayRonco R`, extracting the `.nil` coefficient. -/
def counitLinear : LodayRonco R →ₗ[R] R := coeff .nil

/-- `CoalgebraStruct` on `BinaryTree.LodayRonco R` via `comulLinear` and `counitLinear`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (LodayRonco R) where
  comul := comulLinear
  counit := counitLinear

/-- Coproduct of the empty leaf basis element `of .nil`. -/
theorem comul_of_nil :
    Coalgebra.comul (R := R) (of (R := R) .nil) = (1 : LodayRonco R) ⊗ₜ[R] 1 := by
  change comulLinear (of .nil) = (1 : LodayRonco R) ⊗ₜ[R] 1
  rw [comulLinear, liftLinear_of, comulTree]

/-- Recursive coproduct formula on a non-leaf tree `l △ r`. -/
@[simp, grind =] theorem comul_of_node (l r : BinaryTree Unit) :
    Coalgebra.comul (R := R) (of (R := R) (l △ r)) =
      of (l △ r) ⊗ₜ[R] 1 + graftTensor (Coalgebra.comul (of l)) (Coalgebra.comul (of r)) := by
  simp [Coalgebra.comul, comulLinear, comulTree]

/-- Counit evaluation on basis element `of t`. -/
@[simp, grind =] theorem counit_of (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (of (R := R) t) = if t = .nil then 1 else 0 := by
  change coeff .nil (of t) = _; rw [coeff_of]

private lemma comulLinear_graftLin_of (l : BinaryTree Unit) (y : LodayRonco R) :
    comulLinear (graftLin (of l) y) =
      graftLin (of l) y ⊗ₜ[R] 1 + graftTensor (comulLinear (of l)) (comulLinear y) := by
  induction y using induction_on with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ =>
    simp only [map_add, _root_.TensorProduct.add_tmul, ih₁, ih₂]; abel
  | smul_of r r₂ =>
    simp only [map_smul, ← _root_.TensorProduct.smul_tmul', ← smul_add]; congr 1
    simpa [Coalgebra.comul] using comul_of_node (R := R) l r

private lemma comulLinear_graftLin (x y : LodayRonco R) :
    comulLinear (graftLin x y) =
      graftLin x y ⊗ₜ[R] 1 + graftTensor (comulLinear x) (comulLinear y) := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, ih₁, ih₂]; abel
  | smul_of l r₁ =>
    simp only [map_smul, LinearMap.smul_apply, ← _root_.TensorProduct.smul_tmul', ← smul_add]
    congr 1
    exact comulLinear_graftLin_of l y

private lemma graftLin_mul_graftLin (a b c d : LodayRonco R) :
    graftLin a b * graftLin c d =
      graftLin (graftLin a b * c) d + graftLin a (b * graftLin c d) := by
  induction c using induction_on with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, mul_add, ih₁, ih₂]; abel
  | smul_of u r₁ =>
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, ← smul_add]; congr 1
    induction d using induction_on with
    | zero => simp
    | add d₁ d₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, ih₁, ih₂]; abel
    | smul_of v r₂ =>
      simp only [map_smul, mul_smul_comm, ← smul_add]; congr 1
      rw [graftLin_of]
      exact mulLinear_graftLin_left a b u v

private lemma tmul_one_mul_graftTensor (x : LodayRonco R)
    (u v : LodayRonco R ⊗[R] LodayRonco R) :
    (x ⊗ₜ[R] 1) * graftTensor u v = graftTensor ((x ⊗ₜ[R] 1) * u) v := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul v₁ v₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]

private lemma graftTensor_mul_tmul_one (u v : LodayRonco R ⊗[R] LodayRonco R)
    (y : LodayRonco R) :
    graftTensor u v * (y ⊗ₜ[R] 1) = graftTensor u (v * (y ⊗ₜ[R] 1)) := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    induction v using _root_.TensorProduct.inductionOn with
    | tmul v₁ v₂ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]

private lemma graftTensor_mul_graftTensor (a₁ b₁ a₂ b₂ : LodayRonco R ⊗[R] LodayRonco R) :
    graftTensor a₁ b₁ * graftTensor a₂ b₂ =
      graftTensor (graftTensor a₁ b₁ * a₂) b₂ + graftTensor a₁ (b₁ * graftTensor a₂ b₂) := by
  induction a₁ using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, add_mul, hu, hv]; abel
  | tmul x₁ x₂ =>
    induction b₁ using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, add_mul, hu, hv]; abel
    | tmul y₁ y₂ =>
      induction a₂ using _root_.TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, mul_add, hu, hv]; abel
      | tmul z₁ z₂ =>
        induction b₂ using _root_.TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, mul_add, hu, hv]; abel
        | tmul w₁ w₂ =>
          simp only [graftTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, graftLin_mul_graftLin,
            _root_.TensorProduct.tmul_add, mul_assoc]

private lemma comulLinear_mul_tree : ∀ (n : ℕ) (t₁ t₂ : BinaryTree Unit),
    t₁.numNodes + t₂.numNodes ≤ n →
    comulLinear (of (R := R) t₁ * of t₂) = comulLinear (of t₁) * comulLinear (of t₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn
    cases t₁ using BinaryTree.unitRecOn with
    | base =>
      rw [of_nil_mul]
      change comulLinear (of t₂) = Coalgebra.comul (of (R := R) .nil) * comulLinear (of t₂)
      rw [comul_of_nil, ← Algebra.TensorProduct.one_def, one_mul]
    | ind l₁ r₁ =>
      cases t₂ using BinaryTree.unitRecOn with
      | base =>
        rw [mul_of_nil]
        change comulLinear (of (l₁ △ r₁)) =
          comulLinear (of (l₁ △ r₁)) * Coalgebra.comul (of (R := R) .nil)
        rw [comul_of_nil, ← Algebra.TensorProduct.one_def, mul_one]
      | ind l₂ r₂ =>
        have h1 : (l₁ △ r₁).numNodes + l₂.numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have h2 : r₁.numNodes + (l₂ △ r₂).numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have ih1 := ih _ h1 (l₁ △ r₁) l₂ le_rfl
        have ih2 := ih _ h2 r₁ (l₂ △ r₂) le_rfl
        have hL : comulLinear (of (R := R) (l₁ △ r₁) * of (l₂ △ r₂)) =
            (of (l₁ △ r₁) * of (l₂ △ r₂)) ⊗ₜ[R] 1 +
              graftTensor (comulLinear (of (l₁ △ r₁)) * comulLinear (of l₂))
                (comulLinear (of r₂)) +
              graftTensor (comulLinear (of l₁))
                (comulLinear (of r₁) * comulLinear (of (l₂ △ r₂))) := by
          rw [of_mul_of, mulTree_node_node, map_add, comulLinear_graftLin, comulLinear_graftLin,
            ← of_mul_of, ← of_mul_of, ih1, ih2]
          simp only [_root_.TensorProduct.add_tmul]
          have hsum : graftLin (of (R := R) (l₁ △ r₁) * of l₂) (of r₂) ⊗ₜ[R] (1 : LodayRonco R) +
              graftLin (of (R := R) l₁) (of r₁ * of (l₂ △ r₂)) ⊗ₜ[R] (1 : LodayRonco R) =
              (of (R := R) (l₁ △ r₁) * of (l₂ △ r₂)) ⊗ₜ[R] (1 : LodayRonco R) := by
            rw [← _root_.TensorProduct.add_tmul, of_mul_of, of_mul_of, of_mul_of,
              mulTree_node_node]
          rw [add_add_add_comm, hsum, add_assoc]
        have hR : comulLinear (of (R := R) (l₁ △ r₁)) * comulLinear (of (l₂ △ r₂)) =
            (of (l₁ △ r₁) * of (l₂ △ r₂)) ⊗ₜ[R] 1 +
              graftTensor (comulLinear (of (l₁ △ r₁)) * comulLinear (of l₂))
                (comulLinear (of r₂)) +
              graftTensor (comulLinear (of l₁))
                (comulLinear (of r₁) * comulLinear (of (l₂ △ r₂))) := by
          have h1c : comulLinear (of (R := R) (l₁ △ r₁)) =
              of (l₁ △ r₁) ⊗ₜ[R] 1 + graftTensor (comulLinear (of l₁)) (comulLinear (of r₁)) :=
            comul_of_node l₁ r₁
          have h2c : comulLinear (of (R := R) (l₂ △ r₂)) =
              of (l₂ △ r₂) ⊗ₜ[R] 1 + graftTensor (comulLinear (of l₂)) (comulLinear (of r₂)) :=
            comul_of_node l₂ r₂
          have hexp :
              (of (R := R) (l₁ △ r₁) ⊗ₜ[R] 1 +
                graftTensor (comulLinear (of l₁)) (comulLinear (of r₁))) *
              (of (R := R) (l₂ △ r₂) ⊗ₜ[R] 1 +
                graftTensor (comulLinear (of l₂)) (comulLinear (of r₂))) =
              (of (l₁ △ r₁) * of (l₂ △ r₂)) ⊗ₜ[R] 1 +
                graftTensor ((of (l₁ △ r₁) ⊗ₜ[R] 1 +
                  graftTensor (comulLinear (of l₁)) (comulLinear (of r₁))) *
                  comulLinear (of l₂)) (comulLinear (of r₂)) +
                graftTensor (comulLinear (of l₁)) (comulLinear (of r₁) *
                  (of (l₂ △ r₂) ⊗ₜ[R] 1 +
                    graftTensor (comulLinear (of l₂)) (comulLinear (of r₂)))) := by
            rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
              tmul_one_mul_graftTensor, graftTensor_mul_tmul_one, graftTensor_mul_graftTensor]
            simp only [add_mul, mul_add, map_add, LinearMap.add_apply]; abel
          rw [← h1c, ← h2c] at hexp; exact hexp
        exact hL.trans hR.symm

private lemma comulLinear_mul (x y : LodayRonco R) :
    comulLinear (x * y) = comulLinear x * comulLinear y := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | smul_of t₁ r₁ =>
    simp only [smul_mul_assoc, map_smul]; congr 1
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | smul_of t₂ r₂ =>
      simp only [mul_smul_comm, map_smul]; congr 1
      exact comulLinear_mul_tree _ t₁ t₂ le_rfl

private noncomputable def graft3 :
    ((LodayRonco R ⊗[R] LodayRonco R) ⊗[R] LodayRonco R) →ₗ[R]
      ((LodayRonco R ⊗[R] LodayRonco R) ⊗[R] LodayRonco R) →ₗ[R]
      ((LodayRonco R ⊗[R] LodayRonco R) ⊗[R] LodayRonco R) :=
  _root_.TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun a₃ ↦
            _root_.TensorProduct.map (LinearMap.mul R (LodayRonco R ⊗[R] LodayRonco R) u)
              (graftLin a₃)
          map_add' := fun a b ↦ by ext v b₃; simp [_root_.TensorProduct.tmul_add]
          map_smul' := fun r a ↦ by ext v b₃; simp [_root_.TensorProduct.tmul_smul] }
      map_add' := fun u₁ u₂ ↦ by ext a₃ v b₃; simp [_root_.TensorProduct.add_tmul]
      map_smul' := fun r u ↦ by ext a₃ v b₃; simp [_root_.TensorProduct.smul_tmul'] }

@[simp] private lemma graft3_tmul (u v : LodayRonco R ⊗[R] LodayRonco R)
    (a₃ b₃ : LodayRonco R) :
    graft3 (u ⊗ₜ[R] a₃) (v ⊗ₜ[R] b₃) = (u * v) ⊗ₜ[R] graftLin a₃ b₃ := by
  simp [graft3]

private lemma rTensor_comul_graftTensor (x y : LodayRonco R ⊗[R] LodayRonco R) :
    LinearMap.rTensor (LodayRonco R) comulLinear (graftTensor x y) =
      graft3 (LinearMap.rTensor (LodayRonco R) comulLinear x)
        (LinearMap.rTensor (LodayRonco R) comulLinear y) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul x₁ x₂ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y₁ y₂ =>
      rw [graftTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, graft3_tmul, comulLinear_mul]

private lemma assoc_symm_tmul_graftTensor (x₁ y₁ : LodayRonco R)
    (z₁ z₂ : LodayRonco R ⊗[R] LodayRonco R) :
    (_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
        ((x₁ * y₁) ⊗ₜ[R] graftTensor z₁ z₂) =
      graft3
        ((_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
          (x₁ ⊗ₜ[R] z₁))
        ((_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
          (y₁ ⊗ₜ[R] z₂)) := by
  induction z₁ using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hu, hv]
  | tmul a₁ a₂ =>
    induction z₂ using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, _root_.TensorProduct.tmul_add, hu, hv]
    | tmul b₁ b₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]

private lemma assoc_symm_lTensor_comul_graftTensor (x y : LodayRonco R ⊗[R] LodayRonco R) :
    (_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
        (LinearMap.lTensor (LodayRonco R) comulLinear (graftTensor x y)) =
      graftTensor x y ⊗ₜ[R] 1 +
        graft3
          ((_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
            (LinearMap.lTensor (LodayRonco R) comulLinear x))
          ((_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
            (LinearMap.lTensor (LodayRonco R) comulLinear y)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, hu, hv]; abel
  | tmul x₁ x₂ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add, _root_.TensorProduct.add_tmul, hu, hv]; abel
    | tmul y₁ y₂ =>
      simp only [graftTensor_tmul, LinearMap.lTensor_tmul, comulLinear_graftLin,
        _root_.TensorProduct.tmul_add, map_add, _root_.TensorProduct.assoc_symm_tmul,
        assoc_symm_tmul_graftTensor]

private lemma counit_graftLin (x y : LodayRonco R) : counitLinear (graftLin x y) = 0 := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul_of l r₁ =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    induction y using induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb, add_zero]
    | smul_of r r₂ =>
      simp only [map_smul, graftLin_of, smul_eq_mul]
      change r₁ * (r₂ * coeff (R := R) .nil (of (l △ r))) = 0
      rw [coeff_of, ite_eq_right_iff.mpr (by simp), mul_zero, mul_zero]

private lemma counit_mul (x y : LodayRonco R) :
    counitLinear (x * y) = counitLinear x * counitLinear y := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | smul_of t₁ r₁ =>
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]; congr 1
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | smul_of t₂ r₂ =>
      simp only [mul_smul_comm, map_smul, smul_eq_mul]; rw [mul_left_comm]; congr 1
      cases t₁ using BinaryTree.unitRecOn with
      | base =>
        rw [of_nil_mul]
        change counitLinear (of t₂) = coeff (R := R) .nil (of .nil) * counitLinear (of t₂)
        rw [coeff_of_self, one_mul]
      | ind l₁ r₁ =>
        cases t₂ using BinaryTree.unitRecOn with
        | base =>
          rw [mul_of_nil]
          change counitLinear (of (l₁ △ r₁)) =
            counitLinear (of (l₁ △ r₁)) * coeff (R := R) .nil (of .nil)
          rw [coeff_of_self, mul_one]
        | ind l₂ r₂ =>
          rw [of_mul_of, mulTree_node_node, map_add, counit_graftLin, counit_graftLin, add_zero]
          change _ = coeff .nil (of (l₁ △ r₁)) * coeff .nil (of (l₂ △ r₂))
          simp [coeff_of]

private lemma rTensor_counit_graftTensor (x y : LodayRonco R ⊗[R] LodayRonco R) :
    (_root_.TensorProduct.lid R (LodayRonco R))
        (LinearMap.rTensor (LodayRonco R) counitLinear (graftTensor x y)) =
      graftLin ((_root_.TensorProduct.lid R (LodayRonco R))
        (LinearMap.rTensor (LodayRonco R) counitLinear x))
        ((_root_.TensorProduct.lid R (LodayRonco R))
          (LinearMap.rTensor (LodayRonco R) counitLinear y)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul x₁ x₂ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y₁ y₂ =>
      rw [graftTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, _root_.TensorProduct.lid_tmul,
        _root_.TensorProduct.lid_tmul, counit_mul, map_smul, map_smul, LinearMap.smul_apply,
        smul_smul, mul_comm (counitLinear y₁)]

private lemma lTensor_counit_graftTensor (x y : LodayRonco R ⊗[R] LodayRonco R) :
    LinearMap.lTensor (LodayRonco R) counitLinear (graftTensor x y) = 0 := by
  induction x using _root_.TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_zero]
  | tmul x₁ x₂ =>
    induction y using _root_.TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv, add_zero]
    | tmul y₁ y₂ => simp [counit_graftLin]

private lemma comulLinear_one : comulLinear (R := R) (1 : LodayRonco R) = 1 ⊗ₜ[R] 1 := by
  rw [one_def]; exact comul_of_nil

private lemma counitLinear_one : counitLinear (R := R) (1 : LodayRonco R) = 1 := by
  rw [one_def]; exact coeff_of_self .nil

/-- Coassociative `R`-coalgebra structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instCoalgebra : Coalgebra R (LodayRonco R) where
  coassoc := by
    refine linearMap_ext fun t ↦ ?_
    apply (_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R)
      (LodayRonco R)).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    change LinearMap.rTensor (LodayRonco R) comulLinear (comulLinear (R := R) (of t)) =
      (_root_.TensorProduct.assoc R (LodayRonco R) (LodayRonco R) (LodayRonco R)).symm
        (LinearMap.lTensor (LodayRonco R) comulLinear (comulLinear (R := R) (of t)))
    induction t using BinaryTree.unitRecOn with
    | base =>
      rw [of_nil_eq_one, comulLinear_one, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        comulLinear_one, _root_.TensorProduct.assoc_symm_tmul]
    | ind l r ihl ihr =>
      have hc : comulLinear (of (R := R) (l △ r)) =
          of (l △ r) ⊗ₜ[R] 1 + graftTensor (comulLinear (of l)) (comulLinear (of r)) :=
        comul_of_node l r
      rw [hc, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comulLinear_one,
        hc, _root_.TensorProduct.add_tmul, map_add, _root_.TensorProduct.assoc_symm_tmul,
        rTensor_comul_graftTensor, assoc_symm_lTensor_comul_graftTensor, ihl, ihr]
      abel
  rTensor_counit_comp_comul := by
    refine linearMap_ext fun t ↦ (_root_.TensorProduct.lid R (LodayRonco R)).injective ?_
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply, _root_.TensorProduct.lid_tmul,
      one_smul]
    change (_root_.TensorProduct.lid R (LodayRonco R))
        (LinearMap.rTensor (LodayRonco R) counitLinear (comulLinear (R := R) (of t))) = of t
    induction t using BinaryTree.unitRecOn with
    | base =>
      rw [of_nil_eq_one, comulLinear_one, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
        counitLinear_one, one_smul]
    | ind l r ihl ihr =>
      have hc : comulLinear (of (R := R) (l △ r)) =
          of (l △ r) ⊗ₜ[R] 1 + graftTensor (comulLinear (of l)) (comulLinear (of r)) :=
        comul_of_node l r
      rw [hc, map_add, map_add, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
        show counitLinear (of (R := R) (l △ r)) = 0 from by
          change coeff .nil (of (l △ r)) = 0; simp [coeff_of],
        zero_smul, zero_add, rTensor_counit_graftTensor, ihl, ihr, graftLin_of]
  lTensor_counit_comp_comul := by
    refine linearMap_ext fun t ↦ (_root_.TensorProduct.rid R (LodayRonco R)).injective ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
      _root_.TensorProduct.rid_tmul, one_smul]
    change (_root_.TensorProduct.rid R (LodayRonco R))
        (LinearMap.lTensor (LodayRonco R) counitLinear (comulLinear (R := R) (of t))) = of t
    induction t using BinaryTree.unitRecOn with
    | base =>
      rw [of_nil_eq_one, comulLinear_one, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul,
        counitLinear_one, one_smul]
    | ind l r _ _ =>
      have hc : comulLinear (of (R := R) (l △ r)) =
          of (l △ r) ⊗ₜ[R] 1 + graftTensor (comulLinear (of l)) (comulLinear (of r)) :=
        comul_of_node l r
      rw [hc, map_add, map_add, LinearMap.lTensor_tmul, lTensor_counit_graftTensor, map_zero,
        add_zero, _root_.TensorProduct.rid_tmul, counitLinear_one, one_smul]

/-- `R`-bialgebra structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instBialgebra : Bialgebra R (LodayRonco R) :=
  Bialgebra.mk' R (LodayRonco R)
    (by exact counitLinear_one)
    (fun {x y} ↦ by exact counit_mul x y)
    (by exact comulLinear_one)
    (fun {x y} ↦ by exact comulLinear_mul x y)

/-- Coproduct of the corolla generator `of BinaryTree.corolla`. -/
@[simp, grind =] theorem comul_of_corolla :
    Coalgebra.comul (R := R) (of (R := R) BinaryTree.corolla) =
      1 ⊗ₜ[R] of BinaryTree.corolla + of BinaryTree.corolla ⊗ₜ[R] 1 := by
  rw [corolla_def, comul_of_node, comul_of_nil, graftTensor_tmul, mul_one, one_def, graftLin_of,
    ← one_def, ← corolla_def, add_comm]

/-- The corolla generator `of BinaryTree.corolla` is primitive in `LodayRonco R`. -/
theorem isPrimitiveElem_of_corolla :
    Bialgebra.IsPrimitiveElem R (of (R := R) BinaryTree.corolla) :=
  ⟨by rw [counit_of]; exact ite_eq_right_iff.mpr fun h ↦ absurd h corolla_ne_nil,
   comul_of_corolla⟩

/-- Over any nontrivial commutative semiring `R`, `LodayRonco R` is not cocommutative,
witnessed by the degree-`3` tree `(.nil △ corolla) △ .nil`. -/
theorem not_isCocomm_of_nontrivial [Nontrivial R] :
    ¬ Coalgebra.IsCocomm R (LodayRonco R) := by
  intro h
  let t : BinaryTree Unit := (.nil △ corolla) △ .nil
  let φ : (LodayRonco R ⊗[R] LodayRonco R) →ₗ[R] R := _root_.TensorProduct.lift
    (((LinearMap.mul R R).comp (coeff (R := R) corolla)).compl₂ (coeff (.nil △ corolla)))
  have hcomm := congrArg φ (Coalgebra.comm_comul R (of (R := R) t))
  have hΔ : Coalgebra.comul (R := R) (of (R := R) t) =
      of t ⊗ₜ[R] 1 + of (.nil △ corolla) ⊗ₜ[R] of corolla +
        of corolla ⊗ₜ[R] of (corolla △ .nil) + 1 ⊗ₜ[R] of t := by
    have h1 : Coalgebra.comul (R := R) (of (R := R) (.nil △ corolla)) =
        of (.nil △ corolla) ⊗ₜ[R] 1 + of corolla ⊗ₜ[R] of corolla +
          1 ⊗ₜ[R] of (.nil △ corolla) := by
      rw [comul_of_node, comul_of_nil, comul_of_corolla, map_add, graftTensor_tmul,
        graftTensor_tmul, mul_one, one_mul, one_def, graftLin_of, graftLin_of, ← one_def,
        ← corolla_def]
      abel
    rw [show t = (.nil △ corolla) △ .nil from rfl, comul_of_node, h1, comul_of_nil]
    simp only [map_add, LinearMap.add_apply, graftTensor_tmul, mul_one]
    rw [one_def, graftLin_of, graftLin_of, graftLin_of, ← one_def, ← corolla_def]
    abel
  rw [hΔ] at hcomm
  have hL : φ (_root_.TensorProduct.comm R (LodayRonco R) (LodayRonco R)
      (of (R := R) t ⊗ₜ[R] 1 + of (.nil △ corolla) ⊗ₜ[R] of corolla +
        of corolla ⊗ₜ[R] of (corolla △ .nil) + 1 ⊗ₜ[R] of t)) = 1 := by
    rw [one_def]; simp [φ, corolla_def, t]
  have hR : φ (of (R := R) t ⊗ₜ[R] 1 + of (.nil △ corolla) ⊗ₜ[R] of corolla +
      of corolla ⊗ₜ[R] of (corolla △ .nil) + 1 ⊗ₜ[R] of t) = 0 := by
    rw [one_def]; simp [φ, corolla_def, t]
  rw [hL, hR] at hcomm
  exact one_ne_zero hcomm

end Bialgebra

/-! ### 4. Connected grading and Takeuchi Hopf algebra structure -/

section Graded
variable {R : Type u} [CommSemiring R]

private lemma graftLin_mem_homogeneousSubmodule {a b : ℕ} {x y : LodayRonco R}
    (hx : x ∈ homogeneousSubmodule R a) (hy : y ∈ homogeneousSubmodule R b) :
    graftLin x y ∈ homogeneousSubmodule R (a + b + 1) := by
  rw [eq_sum_of_mem_homogeneousSubmodule hx, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [eq_sum_of_mem_homogeneousSubmodule hy, map_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [graftLin_of, ← mem_treesOfNumNodesEq.mp hu, ← mem_treesOfNumNodesEq.mp hv]
  exact of_mem_homogeneousSubmodule (u △ v)

private lemma mulTree_mem_homogeneousSubmodule : ∀ (n : ℕ) (t₁ t₂ : BinaryTree Unit),
    t₁.numNodes + t₂.numNodes ≤ n →
    mulTree (R := R) t₁ t₂ ∈ homogeneousSubmodule R (t₁.numNodes + t₂.numNodes) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn
    cases t₁ using BinaryTree.unitRecOn with
    | base => simp
    | ind l₁ r₁ =>
      cases t₂ using BinaryTree.unitRecOn with
      | base => simp
      | ind l₂ r₂ =>
        rw [mulTree_node_node]
        have h1 : (l₁ △ r₁).numNodes + l₂.numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have h2 : r₁.numNodes + (l₂ △ r₂).numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have hm1 := ih _ h1 (l₁ △ r₁) l₂ le_rfl
        have hm2 := ih _ h2 r₁ (l₂ △ r₂) le_rfl
        have he1 : (l₁ △ r₁).numNodes + l₂.numNodes + r₂.numNodes + 1 =
            (l₁ △ r₁).numNodes + (l₂ △ r₂).numNodes := by
          simp [BinaryTree.numNodes]; omega
        have he2 : l₁.numNodes + (r₁.numNodes + (l₂ △ r₂).numNodes) + 1 =
            (l₁ △ r₁).numNodes + (l₂ △ r₂).numNodes := by
          simp [BinaryTree.numNodes]; omega
        exact Submodule.add_mem _
          (he1 ▸ graftLin_mem_homogeneousSubmodule hm1 (of_mem_homogeneousSubmodule r₂))
          (he2 ▸ graftLin_mem_homogeneousSubmodule (of_mem_homogeneousSubmodule l₁) hm2)

/-- Multiplicative `ℕ`-grading on `BinaryTree.LodayRonco R` by `homogeneousSubmodule R`. -/
instance instGradedMonoid : SetLike.GradedMonoid (homogeneousSubmodule R) where
  one_mem := of_mem_homogeneousSubmodule .nil
  mul_mem {i j x y} hx hy := by
    rw [eq_sum_of_mem_homogeneousSubmodule hx, eq_sum_of_mem_homogeneousSubmodule hy,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun t₁ ht₁ ↦ ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun t₂ ht₂ ↦ ?_
    rw [smul_mul_smul_comm, of_mul_of]
    refine Submodule.smul_mem _ _ ?_
    rw [← mem_treesOfNumNodesEq.mp ht₁, ← mem_treesOfNumNodesEq.mp ht₂]
    exact mulTree_mem_homogeneousSubmodule _ t₁ t₂ le_rfl

/-- Canonical `R`-linear homogeneous decomposition map for `BinaryTree.LodayRonco R`. -/
noncomputable def decomposeLinear :
    LodayRonco R →ₗ[R] DirectSum ℕ fun n ↦ ↥(homogeneousSubmodule R n) :=
  liftLinear R fun t ↦ DirectSum.lof R ℕ (fun n ↦ ↥(homogeneousSubmodule R n)) t.numNodes
    ⟨of t, of_mem_homogeneousSubmodule t⟩

/-- Internal `ℕ`-graded `R`-algebra structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule R) where
  __ := instGradedMonoid
  decompose' := decomposeLinear
  left_inv x := LinearMap.congr_fun
    (linearMap_ext (f := DirectSum.coeLinearMap (homogeneousSubmodule R) ∘ₗ decomposeLinear)
      (g := LinearMap.id) fun t ↦ by simp [decomposeLinear]) x
  right_inv d := LinearMap.congr_fun
    (DirectSum.linearMap_ext R (ψ := decomposeLinear ∘ₗ
        DirectSum.coeLinearMap (homogeneousSubmodule R)) (ψ' := LinearMap.id) fun n ↦
      LinearMap.ext fun u ↦ by
        have hmem (t : BinaryTree Unit) (ht : t ∈ treesOfNumNodesEq n) :
            of (R := R) t ∈ homogeneousSubmodule R n := by
          rw [← mem_treesOfNumNodesEq.mp ht]; exact of_mem_homogeneousSubmodule t
        have hsum : u = ∑ t ∈ (treesOfNumNodesEq n).attach, coeff t.val u.val •
            (⟨of t.val, hmem t.val t.property⟩ : ↥(homogeneousSubmodule R n)) := by
          refine Subtype.ext ?_
          rw [Submodule.coe_sum]
          simpa [Finset.sum_attach (treesOfNumNodesEq n) fun t ↦ coeff t u.val • of t] using
            eq_sum_of_mem_homogeneousSubmodule u.property
        have hdec (t : BinaryTree Unit) (ht : t.numNodes = n) :
            decomposeLinear (R := R) (of t) = DirectSum.lof R ℕ
              (fun k ↦ ↥(homogeneousSubmodule R k)) n
              ⟨of t, ht ▸ of_mem_homogeneousSubmodule t⟩ := by
          subst ht; simp [decomposeLinear]
        rw [hsum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [LinearMap.comp_apply, map_smul, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        exact congrArg (coeff t.val u.val • ·) (hdec t.val (mem_treesOfNumNodesEq.mp t.property))) d

end Graded

section HopfAlgebra
variable {R : Type u} [CommRing R]

/-- Additive commutative group structure on `BinaryTree.LodayRonco R` over a commutative ring. -/
noncomputable instance instAddCommGroup : AddCommGroup (LodayRonco R) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul_zero' x := congrArg mk (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.toFinsupp)

/-- Associative unital `Ring` structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instRing : Ring (LodayRonco R) where
  __ := instSemiring
  __ := instAddCommGroup

private lemma submodule_finset_sum_le {M : Type*} [AddCommMonoid M] [Module R M]
    {ι : Type*} {s : Finset ι} {F : ι → Submodule R M} {K : Submodule R M}
    (hF : ∀ i ∈ s, F i ≤ K) : ∑ i ∈ s, F i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma mem_sum_antidiagonal_of_tmul {n i j : ℕ} (hij : i + j = n)
    {x y : LodayRonco R} (hx : x ∈ homogeneousSubmodule R i)
    (hy : y ∈ homogeneousSubmodule R j) :
    x ⊗ₜ[R] y ∈ ∑ pq ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R pq.1).subtype
        (homogeneousSubmodule R pq.2).subtype) :=
  le_iff_mem_imp_mem.mp (Finset.single_le_sum (a := (i, j)) (f := fun pq : ℕ × ℕ ↦
    LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R pq.1).subtype
      (homogeneousSubmodule R pq.2).subtype)) (fun _ _ ↦ bot_le)
    (Finset.mem_antidiagonal.mpr hij)) ⟨⟨x, hx⟩ ⊗ₜ[R] ⟨y, hy⟩, rfl⟩

private lemma graftTensor_mem_antidiagonal {a b : ℕ} {u v : LodayRonco R ⊗[R] LodayRonco R}
    (hu : u ∈ ∑ ij ∈ Finset.antidiagonal a,
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R ij.1).subtype
        (homogeneousSubmodule R ij.2).subtype))
    (hv : v ∈ ∑ kl ∈ Finset.antidiagonal b,
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R kl.1).subtype
        (homogeneousSubmodule R kl.2).subtype)) :
    graftTensor u v ∈ ∑ pq ∈ Finset.antidiagonal (a + b + 1),
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R pq.1).subtype
        (homogeneousSubmodule R pq.2).subtype) := by
  let A (n : ℕ) : Submodule R (LodayRonco R ⊗[R] LodayRonco R) :=
    ∑ pq ∈ Finset.antidiagonal n,
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R pq.1).subtype
        (homogeneousSubmodule R pq.2).subtype)
  have h1 : A a ≤ (A (a + b + 1)).comap (graftTensor.flip v) := by
    refine submodule_finset_sum_le fun ij hij ↦ ?_; rintro _ ⟨t₁, rfl⟩; change v ∈ A b at hv
    have h2 : A b ≤ (A (a + b + 1)).comap
        (graftTensor (_root_.TensorProduct.map (homogeneousSubmodule R ij.1).subtype
          (homogeneousSubmodule R ij.2).subtype t₁)) := by
      refine submodule_finset_sum_le fun kl hkl ↦ ?_; rintro _ ⟨t₂, rfl⟩
      change graftTensor (_root_.TensorProduct.map _ _ t₁) (_root_.TensorProduct.map _ _ t₂) ∈
        A (a + b + 1)
      induction t₁ using _root_.TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
      | tmul x₁ x₂ =>
        induction t₂ using _root_.TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
        | tmul y₁ y₂ =>
          simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, graftTensor_tmul]
          have := Finset.mem_antidiagonal.mp hij; have := Finset.mem_antidiagonal.mp hkl
          exact mem_sum_antidiagonal_of_tmul (by omega)
            (SetLike.GradedMul.mul_mem x₁.property y₁.property)
                (graftLin_mem_homogeneousSubmodule x₂.property y₂.property)
    exact h2 hv
  exact h1 hu

private lemma comul_of_mem_antidiagonal (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (of (R := R) t) ∈
      ∑ ij ∈ Finset.antidiagonal t.numNodes,
        LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R ij.1).subtype
          (homogeneousSubmodule R ij.2).subtype) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    rw [comul_of_nil, ← Algebra.TensorProduct.one_def]
    exact mem_sum_antidiagonal_of_tmul rfl SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
  | ind l r ihl ihr =>
    rw [comul_of_node]
    exact Submodule.add_mem _ (mem_sum_antidiagonal_of_tmul (Nat.add_zero _)
      (of_mem_homogeneousSubmodule (l △ r)) SetLike.GradedOne.one_mem)
      (graftTensor_mem_antidiagonal ihl ihr)

/-- `BinaryTree.LodayRonco R` is a connected `ℕ`-graded `R`-bialgebra under
`homogeneousSubmodule R`. -/
instance instIsConnectedGraded : Bialgebra.IsConnectedGraded R (homogeneousSubmodule R) where
  grade_zero_le_range x hx := ⟨coeff .nil x, by
    have hsum := eq_sum_of_mem_homogeneousSubmodule hx
    rw [treesOfNumNodesEq_zero, Finset.sum_singleton] at hsum
    simpa [algebraMap_apply] using hsum.symm⟩
  counit_eq_zero_of_mem_pos _ hn _ hx := hx .nil (by simp; omega)
  comul_mem_antidiagonal _ _ hx := by
    rw [eq_sum_of_mem_homogeneousSubmodule hx, map_sum]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    rw [map_smul, ← mem_treesOfNumNodesEq.mp ht]
    exact Submodule.smul_mem _ _ (comul_of_mem_antidiagonal t)

/-- `BinaryTree.LodayRonco R` is Takeuchi conilpotent over any commutative ring `R`. -/
instance instIsTakeuchiConilpotent : Bialgebra.IsTakeuchiConilpotent R (LodayRonco R) :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (homogeneousSubmodule R)

/-- Connected graded Takeuchi `HopfAlgebra` structure on `BinaryTree.LodayRonco R`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (LodayRonco R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (homogeneousSubmodule R)

/-- Antipode of the corolla generator `of BinaryTree.corolla`. -/
@[grind =] theorem antipode_of_corolla :
    HopfAlgebra.antipode R (of (R := R) BinaryTree.corolla) =
      -of (R := R) BinaryTree.corolla :=
  Bialgebra.takeuchiAntipode_of_mem_one (ℬ := homogeneousSubmodule R)
    (numNodes_corolla ▸ of_mem_homogeneousSubmodule BinaryTree.corolla)

/-- Takeuchi antipode of the corolla generator `of BinaryTree.corolla`. -/
@[simp, grind =] theorem takeuchiAntipode_of_corolla :
    Bialgebra.takeuchiAntipode R (LodayRonco R) (of (R := R) BinaryTree.corolla) =
      -of (R := R) BinaryTree.corolla :=
  Bialgebra.takeuchiAntipode_of_mem_one (ℬ := homogeneousSubmodule R)
    (numNodes_corolla ▸ of_mem_homogeneousSubmodule BinaryTree.corolla)

/-- Antipode of the `n`-th power of the corolla generator `of BinaryTree.corolla`. -/
theorem antipode_of_corolla_pow (n : ℕ) :
    HopfAlgebra.antipode R ((of (R := R) BinaryTree.corolla) ^ n) =
      (-of (R := R) BinaryTree.corolla) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HopfAlgebra.antipode_one]
  | succ n ih =>
    rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, ih, antipode_of_corolla, pow_succ']

end HopfAlgebra

end LodayRonco
end BinaryTree
