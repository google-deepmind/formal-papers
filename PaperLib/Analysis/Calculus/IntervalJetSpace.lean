/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.C1ClosedInterval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Interval Jet Banach Spaces, Initial-Jet Isomorphisms, and Fiberwise Nemytskii Calculus

This module constructs the canonical Banach space `ContDiffIccMap n a b F` of `C^n` vector-valued
functions on an arbitrary closed real interval `Set.Icc a b` equipped with the finite-jet supremum
norm, establishes its canonical Banach-space equivalence with `Calculus.C1IccMap a b hab F` for
`n = 1` and `a < b`, establishes the Banach-space isomorphism for second-order scalar linear
differential operators on the closed zero-initial-jet subspace `ContDiffIccMap.zeroJetSubspace a b`,
and proves Fréchet differentiability and operator-norm continuity for locally defined fiberwise
Nemytskii superposition operators on `C(K, E)` over an arbitrary compact topological space `K`.

## Main declarations

* Interval jet Banach space `C^n([a, b], F)`:
  `ContDiff.ContDiffIccMap`, `ContDiff.ContDiffIccMap.restrictContDiffOn`,
  `ContDiff.ContDiffIccMap.ofContDiffOn`,
  `ContDiff.ContDiffIccMap.iteratedDerivMap`, `ContDiff.ContDiffIccMap.jetLinearMap`,
  `ContDiff.ContDiffIccMap.norm_def`, `ContDiff.ContDiffIccMap.norm_le_iff`,
  `ContDiff.ContDiffIccMap.instCompleteSpace`, `ContDiff.ContDiffIccMap.iteratedDerivCLM`,
  `ContDiff.ContDiffIccMap.toContinuousMapCLM`, `ContDiff.ContDiffIccMap.evalCLM`,
  `ContDiff.ContDiffIccMap.derivCLM`.
* Canonical `C^1` comparison equivalence with `Calculus.C1IccMap`:
  `ContDiff.ContDiffIccMap.toC1IccMap`, `ContDiff.ContDiffIccMap.ofC1IccMap`,
  `ContDiff.ContDiffIccMap.toC1IccMap_restrictContDiffOn`,
  `ContDiff.ContDiffIccMap.ofC1IccMap_ofContDiffOn`,
  `ContDiff.ContDiffIccMap.norm_le_norm_toC1IccMap`,
  `ContDiff.ContDiffIccMap.norm_toC1IccMap_le`,
  `ContDiff.ContDiffIccMap.toC1IccMapCLE`.
* Closed zero-initial-jet subspace and second-order linear IVP isomorphism:
  `ContDiff.ContDiffIccMap.zeroJetSubspace`, `ContDiff.ContDiffIccMap.isClosed_zeroJetSubspace`,
  `ContDiff.ContDiffIccMap.secondOrderLinearCLM`, `ContDiff.ContDiffIccMap.secondOrderZeroJetCLM`,
  `ContDiff.ContDiffIccMap.secondOrderZeroJetCLM_bijective`,
  `ContDiff.ContDiffIccMap.isInvertible_secondOrderZeroJetCLM`,
  `ContDiff.ContDiffIccMap.secondOrderZeroJetCLE`,
  `ContDiff.ContDiffIccMap.quadZeroJetWitness`,
  `ContDiff.ContDiffIccMap.quadZeroJetWitness_mem_zeroJetSubspace`,
  `ContDiff.ContDiffIccMap.quadZeroJetWitness_ne_zero`,
  `ContDiff.ContDiffIccMap.not_surjective_secondOrderZeroJetCLM_zero`,
  `ContDiff.ContDiffIccMap.subsingleton_zeroJetSubspace_self`,
  `ContDiff.ContDiffIccMap.not_surjective_secondOrderZeroJetCLM_self`.
* Fiberwise local Nemytskii calculus on `C(K, E)`:
  `ContinuousMap.isOpen_setOf_forall_mem`, `ContinuousMap.nemytskiiFDeriv`,
  `ContinuousMap.hasFDerivAt_of_eventually_fiberwise_apply_eq`,
  `ContinuousMap.hasFDerivAt_nemytskiiFDeriv_of_eventually_apply_eq`,
  `ContinuousMap.continuousOn_nemytskiiFDeriv`,
  `ContinuousMap.continuous_subtype_applyContinuousLinearMap`,
  `ContinuousMap.contDiffAt_one_of_eventually_fiberwise_apply_eq`,
  `ContinuousMap.contDiffOn_one_of_fiberwise_apply_eq`.

## References

* Cristina Gheorghe, Andrei Stan, *Stratified equatorial flows in cylindrical coordinates with
  surface tension*, arXiv:2506.08016 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff ContinuousMap

namespace ContDiff

/-! ### 1. Canonical Banach Space `C^n([a, b], F)` -/

/-- The space `C^n([a, b], F)` of `n`-times continuously differentiable maps from the closed real
interval `Set.Icc a b` into a real normed vector space `F`, represented canonically by an
underlying continuous map whose zero-extension to `ℝ` satisfies `ContDiffOn ℝ n` on `Set.Icc a b`
and equipped with the finite-jet supremum norm `max_{0 ≤ j ≤ n} ‖u^{(j)}‖_{C([a, b], F)}`. -/
structure ContDiffIccMap (n : ℕ) (a b : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying continuous map on `Set.Icc a b`. -/
  toContinuousMap : C(Set.Icc a b, F)
  /-- Zero-extension of `toContinuousMap` outside `Set.Icc a b` is `C^n` within `Set.Icc a b`. -/
  contDiffOn_extend : ContDiffOn ℝ n (Function.extend Subtype.val toContinuousMap 0) (Set.Icc a b)

namespace ContDiffIccMap

private lemma eqOn_extend_of_forall_eq {a b : ℝ} {F : Type*} [Zero F]
    {g : Set.Icc a b → F} {f : ℝ → F} (hf : ∀ x : Set.Icc a b, f x = g x) :
    EqOn (Function.extend Subtype.val g 0) f (Set.Icc a b) := fun t ht ↦
  (Subtype.val_injective.extend_apply g 0 (⟨t, ht⟩ : Set.Icc a b)).trans (hf ⟨t, ht⟩).symm

private lemma not_accPt_Icc_of_ge {a b : ℝ} (hba : b ≤ a) (x : Set.Icc a b) :
    ¬ AccPt (x : ℝ) (𝓟 (Set.Icc a b)) := by
  rw [accPt_principal_iff_nhdsWithin]
  have hemp : Set.Icc a b \ {(x : ℝ)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy ↦ hy.2 ((subsingleton_Icc_of_ge hba) hy.1 x.property)
  simp [hemp]

private lemma iteratedDerivWithin_succ_of_ge {a b : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hba : b ≤ a) (m : ℕ) (f : ℝ → F)
    (x : Set.Icc a b) : iteratedDerivWithin (m + 1) f (Set.Icc a b) x = 0 := by
  rw [iteratedDerivWithin_succ]
  exact derivWithin_zero_of_not_accPt (not_accPt_Icc_of_ge hba x)

section Basic

variable {n : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The forgetful map `toContinuousMap` is injective. -/
theorem toContinuousMap_injective :
    Injective (toContinuousMap : ContDiffIccMap n a b F → C(Set.Icc a b, F))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `ContDiffIccMap n a b F` coerces to functions `Set.Icc a b → F` via `toContinuousMap`. -/
instance instFunLike : FunLike (ContDiffIccMap n a b F) (Set.Icc a b) F where
  coe u := u.toContinuousMap
  coe_injective _ _ h := by exact toContinuousMap_injective (DFunLike.coe_injective h)

/-- Elements of `ContDiffIccMap n a b F` are continuous maps on `Set.Icc a b`. -/
instance instContinuousMapClass :
    ContinuousMapClass (ContDiffIccMap n a b F) (Set.Icc a b) F where
  map_continuous u := by exact u.toContinuousMap.continuous

@[ext]
theorem ext {u v : ContDiffIccMap n a b F} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem coe_toContinuousMap (u : ContDiffIccMap n a b F) :
    (u.toContinuousMap : Set.Icc a b → F) = u := by rfl

theorem toContinuousMap_apply (u : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    u.toContinuousMap x = u x := by rfl

private lemma extend_apply_coe (u : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    Function.extend Subtype.val u.toContinuousMap 0 x = u x :=
  Subtype.val_injective.extend_apply u.toContinuousMap 0 x

/-- Any ambient map `f : ℝ → F` agreeing with `u` on `Set.Icc a b` is `C^n` on `Set.Icc a b`. -/
theorem contDiffOn_of_eq (u : ContDiffIccMap n a b F) {f : ℝ → F}
    (hf : ∀ x : Set.Icc a b, f x = u x) : ContDiffOn ℝ n f (Set.Icc a b) :=
  u.contDiffOn_extend.congr (eqOn_extend_of_forall_eq hf).symm

/-- Clamping `u` to `ℝ` via `Set.projIcc a b hab` yields a `C^n` map on `Set.Icc a b`. -/
theorem contDiffOn_comp_projIcc (u : ContDiffIccMap n a b F) (hab : a ≤ b) :
    ContDiffOn ℝ n (fun t ↦ u (Set.projIcc a b hab t)) (Set.Icc a b) :=
  u.contDiffOn_of_eq fun x ↦ by simp only [projIcc_val]

/-- Construct an element of `ContDiffIccMap n a b F` by restricting a map `f : ℝ → F` that is
`C^n` within `Set.Icc a b`. -/
def restrictContDiffOn (f : ℝ → F) (hf : ContDiffOn ℝ n f (Set.Icc a b)) :
    ContDiffIccMap n a b F where
  toContinuousMap := ⟨fun x ↦ f x, by
    exact hf.continuousOn.comp_continuous continuous_subtypeVal (·.property)⟩
  contDiffOn_extend := by exact hf.congr (eqOn_extend_of_forall_eq fun _ ↦ rfl)

@[simp, grind =]
theorem restrictContDiffOn_apply (f : ℝ → F) (hf : ContDiffOn ℝ n f (Set.Icc a b))
    (x : Set.Icc a b) : restrictContDiffOn f hf x = f x := by rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `ContDiff.ContDiffIccMap.restrictContDiffOn`. -/
abbrev ofContDiffOn (f : ℝ → F) (hf : ContDiffOn ℝ n f (Set.Icc a b)) :
    ContDiffIccMap n a b F :=
  restrictContDiffOn f hf

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
theorem ofContDiffOn_apply (f : ℝ → F) (hf : ContDiffOn ℝ n f (Set.Icc a b))
    (x : Set.Icc a b) : ofContDiffOn f hf x = f x :=
  restrictContDiffOn_apply f hf x

/-! #### Vector-space structure -/

private lemma contDiffOn_extend_add (u v : ContDiffIccMap n a b F) :
    ContDiffOn ℝ n (Function.extend Subtype.val (u.toContinuousMap + v.toContinuousMap) 0)
      (Set.Icc a b) := by
  refine (ContDiffOn.add u.contDiffOn_extend v.contDiffOn_extend).congr
    (eqOn_extend_of_forall_eq fun x ↦ ?_)
  change Function.extend Subtype.val u.toContinuousMap 0 x +
    Function.extend Subtype.val v.toContinuousMap 0 x = u x + v x
  rw [extend_apply_coe u x, extend_apply_coe v x]

private lemma contDiffOn_extend_neg (u : ContDiffIccMap n a b F) :
    ContDiffOn ℝ n (Function.extend Subtype.val (-u.toContinuousMap) 0) (Set.Icc a b) := by
  refine u.contDiffOn_extend.neg.congr (eqOn_extend_of_forall_eq fun x ↦ ?_)
  change -Function.extend Subtype.val u.toContinuousMap 0 x = -u x
  rw [extend_apply_coe u x]

private lemma contDiffOn_extend_sub (u v : ContDiffIccMap n a b F) :
    ContDiffOn ℝ n (Function.extend Subtype.val (u.toContinuousMap - v.toContinuousMap) 0)
      (Set.Icc a b) := by
  refine (ContDiffOn.sub u.contDiffOn_extend v.contDiffOn_extend).congr
    (eqOn_extend_of_forall_eq fun x ↦ ?_)
  change Function.extend Subtype.val u.toContinuousMap 0 x -
    Function.extend Subtype.val v.toContinuousMap 0 x = u x - v x
  rw [extend_apply_coe u x, extend_apply_coe v x]

private lemma contDiffOn_extend_smul (c : ℝ) (u : ContDiffIccMap n a b F) :
    ContDiffOn ℝ n (Function.extend Subtype.val (c • u.toContinuousMap) 0) (Set.Icc a b) := by
  refine (u.contDiffOn_extend.const_smul c).congr (eqOn_extend_of_forall_eq fun x ↦ ?_)
  change c • Function.extend Subtype.val u.toContinuousMap 0 x = c • u x
  rw [extend_apply_coe u x]

/-- Zero element of `ContDiffIccMap n a b F`. -/
instance instZero : Zero (ContDiffIccMap n a b F) :=
  ⟨restrictContDiffOn 0 (by exact contDiffOn_const)⟩

/-- Pointwise addition on `ContDiffIccMap n a b F`. -/
instance instAdd : Add (ContDiffIccMap n a b F) where
  add u v :=
    { toContinuousMap := u.toContinuousMap + v.toContinuousMap
      contDiffOn_extend := by exact contDiffOn_extend_add u v }

/-- Pointwise negation on `ContDiffIccMap n a b F`. -/
instance instNeg : Neg (ContDiffIccMap n a b F) where
  neg u :=
    { toContinuousMap := -u.toContinuousMap
      contDiffOn_extend := by exact contDiffOn_extend_neg u }

/-- Pointwise subtraction on `ContDiffIccMap n a b F`. -/
instance instSub : Sub (ContDiffIccMap n a b F) where
  sub u v :=
    { toContinuousMap := u.toContinuousMap - v.toContinuousMap
      contDiffOn_extend := by exact contDiffOn_extend_sub u v }

/-- Pointwise scalar multiplication by `ℝ` on `ContDiffIccMap n a b F`. -/
instance instSMul : SMul ℝ (ContDiffIccMap n a b F) where
  smul c u :=
    { toContinuousMap := c • u.toContinuousMap
      contDiffOn_extend := by exact contDiffOn_extend_smul c u }

/-- Pointwise scalar multiplication by `ℕ` on `ContDiffIccMap n a b F`. -/
instance instNSMul : SMul ℕ (ContDiffIccMap n a b F) := ⟨fun k u ↦ (k : ℝ) • u⟩

/-- Pointwise scalar multiplication by `ℤ` on `ContDiffIccMap n a b F`. -/
instance instZSMul : SMul ℤ (ContDiffIccMap n a b F) := ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp] theorem toContinuousMap_zero :
    (0 : ContDiffIccMap n a b F).toContinuousMap = 0 := by ext; rfl

@[simp] theorem zero_apply (x : Set.Icc a b) : (0 : ContDiffIccMap n a b F) x = 0 := by rfl

@[simp] theorem toContinuousMap_add (u v : ContDiffIccMap n a b F) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := by rfl

@[simp] theorem add_apply (u v : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    (u + v) x = u x + v x := by rfl

@[simp] theorem toContinuousMap_neg (u : ContDiffIccMap n a b F) :
    (-u).toContinuousMap = -u.toContinuousMap := by rfl

@[simp] theorem neg_apply (u : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    (-u) x = -u x := by rfl

@[simp] theorem toContinuousMap_sub (u v : ContDiffIccMap n a b F) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := by rfl

@[simp] theorem sub_apply (u v : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    (u - v) x = u x - v x := by rfl

@[simp] theorem toContinuousMap_smul (c : ℝ) (u : ContDiffIccMap n a b F) :
    (c • u).toContinuousMap = c • u.toContinuousMap := by rfl

@[simp] theorem smul_apply (c : ℝ) (u : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    (c • u) x = c • u x := by rfl

@[simp]
theorem toContinuousMap_nsmul (k : ℕ) (u : ContDiffIccMap n a b F) :
    (k • u).toContinuousMap = k • u.toContinuousMap :=
  (toContinuousMap_smul (k : ℝ) u).trans (Nat.cast_smul_eq_nsmul ℝ k u.toContinuousMap)

@[simp]
theorem toContinuousMap_zsmul (k : ℤ) (u : ContDiffIccMap n a b F) :
    (k • u).toContinuousMap = k • u.toContinuousMap :=
  (toContinuousMap_smul (k : ℝ) u).trans (Int.cast_smul_eq_zsmul ℝ k u.toContinuousMap)

/-- Additive commutative group structure on `ContDiffIccMap n a b F`. -/
instance instAddCommGroup : AddCommGroup (ContDiffIccMap n a b F) :=
  fast_instance% toContinuousMap_injective.addCommGroup toContinuousMap
    toContinuousMap_zero toContinuousMap_add toContinuousMap_neg toContinuousMap_sub
    (fun u k ↦ toContinuousMap_nsmul k u) (fun u k ↦ toContinuousMap_zsmul k u)

/-- Real vector-space structure on `ContDiffIccMap n a b F`. -/
instance instModule : Module ℝ (ContDiffIccMap n a b F) :=
  fast_instance% Function.Injective.module ℝ
    (⟨⟨toContinuousMap, toContinuousMap_zero⟩, toContinuousMap_add⟩ :
      ContDiffIccMap n a b F →+ C(Set.Icc a b, F))
    toContinuousMap_injective toContinuousMap_smul

/-! #### Iterated derivative jet maps and jet supremum norm -/

private lemma continuous_iteratedDerivWithin_domRestrict (j : Fin (n + 1))
    (u : ContDiffIccMap n a b F) :
    Continuous (fun x : Set.Icc a b ↦
      iteratedDerivWithin (j : ℕ) (Function.extend Subtype.val u.toContinuousMap 0)
        (Set.Icc a b) x) := by
  rcases lt_or_ge a b with hab | hba
  · exact (u.contDiffOn_extend.continuousOn_iteratedDerivWithin
      (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (uniqueDiffOn_Icc hab)).comp_continuous
        continuous_subtypeVal (·.property)
  · have : Subsingleton (Set.Icc a b) := (subsingleton_Icc_of_ge hba).coe_sort
    have : DiscreteTopology (Set.Icc a b) := Subsingleton.discreteTopology
    exact continuous_of_discreteTopology

/-- The `j`-th iterated within-interval derivative of `u : ContDiffIccMap n a b F` (`0 ≤ j ≤ n`),
bundled as a continuous map `C(Set.Icc a b, F)`. -/
noncomputable def iteratedDerivMap (j : Fin (n + 1)) (u : ContDiffIccMap n a b F) :
    C(Set.Icc a b, F) :=
  ⟨fun x ↦ iteratedDerivWithin (j : ℕ) (Function.extend Subtype.val u.toContinuousMap 0)
      (Set.Icc a b) x,
    by exact continuous_iteratedDerivWithin_domRestrict j u⟩

@[simp, grind =]
theorem iteratedDerivMap_apply (j : Fin (n + 1)) (u : ContDiffIccMap n a b F)
    (x : Set.Icc a b) :
    iteratedDerivMap j u x =
      iteratedDerivWithin (j : ℕ) (Function.extend Subtype.val u.toContinuousMap 0)
        (Set.Icc a b) x := by rfl

/-- Any ambient function `f : ℝ → F` agreeing with `u` on `Set.Icc a b` computes
`iteratedDerivMap j u` via `iteratedDerivWithin`. -/
theorem iteratedDerivMap_apply_eq_iteratedDerivWithin (j : Fin (n + 1))
    (u : ContDiffIccMap n a b F) {f : ℝ → F} (hf : ∀ y : Set.Icc a b, f y = u y)
    (x : Set.Icc a b) :
    iteratedDerivMap j u x = iteratedDerivWithin (j : ℕ) f (Set.Icc a b) x :=
  iteratedDerivWithin_congr (eqOn_extend_of_forall_eq hf) x.property

@[simp]
theorem iteratedDerivMap_zero (u : ContDiffIccMap n a b F) :
    iteratedDerivMap 0 u = u.toContinuousMap := by
  ext x; simp

private lemma iteratedDerivMap_add (j : Fin (n + 1)) (u v : ContDiffIccMap n a b F) :
    iteratedDerivMap j (u + v) = iteratedDerivMap j u + iteratedDerivMap j v := by
  ext x
  have hcongr : iteratedDerivMap j (u + v) x =
      iteratedDerivWithin (j : ℕ)
        (Function.extend Subtype.val u.toContinuousMap 0 +
          Function.extend Subtype.val v.toContinuousMap 0)
        (Set.Icc a b) x :=
    iteratedDerivMap_apply_eq_iteratedDerivWithin j (u + v) (fun y ↦ by simp) x
  rw [hcongr, _root_.add_apply]
  rcases lt_or_ge a b with hab | hba
  · have hj : ((j : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact iteratedDerivWithin_add x.property (uniqueDiffOn_Icc hab)
      ((u.contDiffOn_extend x.val x.property).of_le hj)
          ((v.contDiffOn_extend x.val x.property).of_le hj)
  · rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · simp [hj0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      simp [hm, iteratedDerivWithin_succ_of_ge hba]

private lemma iteratedDerivMap_smul (j : Fin (n + 1)) (c : ℝ) (u : ContDiffIccMap n a b F) :
    iteratedDerivMap j (c • u) = c • iteratedDerivMap j u := by
  ext x
  have hcongr : iteratedDerivMap j (c • u) x =
      iteratedDerivWithin (j : ℕ) (c • Function.extend Subtype.val u.toContinuousMap 0)
        (Set.Icc a b) x :=
    iteratedDerivMap_apply_eq_iteratedDerivWithin j (c • u) (fun y ↦ by simp) x
  rw [hcongr, _root_.smul_apply, iteratedDerivWithin_const_smul_field]
  rfl

variable (n a b F) in
/-- The linear jet embedding sending `u : ContDiffIccMap n a b F` to its tuple of iterated
within-interval derivatives `j ↦ iteratedDerivMap j u`. -/
noncomputable def jetLinearMap :
    ContDiffIccMap n a b F →ₗ[ℝ] (Fin (n + 1) → C(Set.Icc a b, F)) where
  toFun u j := iteratedDerivMap j u
  map_add' u v := by exact funext fun j ↦ iteratedDerivMap_add j u v
  map_smul' c u := by exact funext fun j ↦ iteratedDerivMap_smul j c u

@[simp]
theorem jetLinearMap_apply (u : ContDiffIccMap n a b F) (j : Fin (n + 1)) :
    jetLinearMap n a b F u j = iteratedDerivMap j u := by rfl

private lemma jetLinearMap_injective :
    Injective (jetLinearMap n a b F) := fun _ _ h ↦
  toContinuousMap_injective <| by
    simpa only [jetLinearMap_apply, iteratedDerivMap_zero] using congrFun h 0

/-- Normed additive group structure on `ContDiffIccMap n a b F`, with norm given by the finite-jet
supremum `sup_{j : Fin (n + 1)} ‖iteratedDerivMap j u‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffIccMap n a b F) :=
  fast_instance% NormedAddCommGroup.induced (ContDiffIccMap n a b F)
    (Fin (n + 1) → C(Set.Icc a b, F)) (jetLinearMap n a b F) (by exact jetLinearMap_injective)

@[simp]
theorem norm_jetLinearMap (u : ContDiffIccMap n a b F) :
    ‖jetLinearMap n a b F u‖ = ‖u‖ := by rfl

/-- Real normed vector-space structure on `ContDiffIccMap n a b F`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ContDiffIccMap n a b F) where
  norm_smul_le c u := by simp [← norm_jetLinearMap, norm_smul]

/-- Explicit formula for the jet supremum norm on `ContDiffIccMap n a b F`. -/
theorem norm_def (u : ContDiffIccMap n a b F) :
    ‖u‖ = ↑(Finset.univ.sup fun j : Fin (n + 1) ↦ ‖iteratedDerivMap j u‖₊) := by
  simpa only [norm_jetLinearMap, jetLinearMap_apply] using Pi.norm_def (f := jetLinearMap n a b F u)

/-- A nonnegative bound controls `‖u‖` if and only if it controls every jet component
`‖iteratedDerivMap j u‖` for `j : Fin (n + 1)`. -/
theorem norm_le_iff {u : ContDiffIccMap n a b F} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ j : Fin (n + 1), ‖iteratedDerivMap j u‖ ≤ C := by
  simpa only [norm_jetLinearMap, jetLinearMap_apply] using
    pi_norm_le_iff_of_nonneg (x := jetLinearMap n a b F u) hC

/-- Every iterated derivative jet `iteratedDerivMap j u` has uniform norm at most `‖u‖`. -/
theorem norm_iteratedDerivMap_le (j : Fin (n + 1)) (u : ContDiffIccMap n a b F) :
    ‖iteratedDerivMap j u‖ ≤ ‖u‖ := by
  simpa only [norm_jetLinearMap, jetLinearMap_apply] using
    norm_le_pi_norm (jetLinearMap n a b F u) j

/-- The underlying continuous map `u.toContinuousMap` has uniform norm at most `‖u‖`. -/
theorem norm_toContinuousMap_le (u : ContDiffIccMap n a b F) :
    ‖u.toContinuousMap‖ ≤ ‖u‖ := by
  simpa only [iteratedDerivMap_zero] using norm_iteratedDerivMap_le 0 u

/-- Pointwise evaluation is bounded by the `C^n` jet norm. -/
theorem norm_apply_le (u : ContDiffIccMap n a b F) (x : Set.Icc a b) :
    ‖u x‖ ≤ ‖u‖ :=
  (u.toContinuousMap.norm_coe_le_norm x).trans (norm_toContinuousMap_le u)

/-! #### Completeness of `C^n([a, b], F)` for arbitrary `a b : ℝ` -/

private lemma range_jetLinearMap_eq_of_eq (a : ℝ) :
    Set.range (jetLinearMap n a a F) = {J | ∀ j : Fin (n + 1), (j : ℕ) ≠ 0 → J j = 0} := by
  ext J; constructor
  · rintro ⟨u, rfl⟩ j hj; ext x
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [jetLinearMap_apply, iteratedDerivMap_apply, hm, iteratedDerivWithin_succ_of_ge le_rfl m]
    rfl
  · intro hJ
    refine ⟨{ toContinuousMap := J 0
              contDiffOn_extend := fun t ht ↦
                contDiffWithinAt_singleton.mono fun y hy ↦
                  (subsingleton_Icc_of_ge le_rfl) hy ht }, ?_⟩
    ext j x
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hjval : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne hj
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjval
      rw [jetLinearMap_apply, iteratedDerivMap_apply, hm, iteratedDerivWithin_succ_of_ge le_rfl m,
        hJ j hjval]
      rfl

private lemma range_jetLinearMap_eq_of_lt [CompleteSpace F] (hab : a < b) :
    Set.range (jetLinearMap n a b F) =
      {J | ∀ k : Fin n,
        J k.castSucc =
          ContinuousMap.const (Set.Icc a b) (J k.castSucc ⟨a, left_mem_Icc.mpr hab.le⟩) +
            ContinuousMap.intervalIntegralOperator a b hab.le (J k.succ)} := by
  let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
  ext J; constructor
  · rintro ⟨u, rfl⟩ k
    let f := Function.extend Subtype.val u.toContinuousMap 0
    have hf := u.contDiffOn_extend
    ext t
    simp only [jetLinearMap_apply, _root_.add_apply, ContinuousMap.const_apply,
      ContinuousMap.intervalIntegralOperator_apply, iteratedDerivMap_apply, Fin.val_castSucc,
      Fin.val_succ]
    let g := iteratedDerivWithin (k : ℕ) f (Set.Icc a b)
    let g' := iteratedDerivWithin ((k : ℕ) + 1) f (Set.Icc a b)
    have hsub : Set.Icc a t.val ⊆ Set.Icc a b := fun s hs ↦ ⟨hs.1, hs.2.trans t.property.2⟩
    have hg_cont : ContinuousOn g (Set.Icc a t.val) :=
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast k.isLt.le)
        (uniqueDiffOn_Icc hab)).mono hsub
    have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_of_lt k.isLt)
        (uniqueDiffOn_Icc hab)
    have hderiv : ∀ s ∈ Set.Ioo a t.val, HasDerivWithinAt g (g' s) (Set.Ioi s) s := fun s hs ↦
      (hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast k.isLt)
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 t.property.2))).hasDerivWithinAt
    have hint_eq : (∫ s in a..(t : ℝ), g' (Set.projIcc a b hab.le s)) =
        ∫ s in a..(t : ℝ), g' s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.property.1] at hs
      rw [Set.projIcc_of_mem hab.le (hsub hs)]
    have hint : IntervalIntegrable g' MeasureTheory.volume a t.val :=
      (hg'_cont.mono (by rw [uIcc_of_le t.property.1]; exact hsub)).intervalIntegrable
    rw [hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1 hg_cont hderiv hint]
    exact (add_sub_cancel (g a) (g t)).symm
  · intro hJ
    let Jext : ℕ → ℝ → F := fun j s ↦
      if hj : j < n + 1 then J ⟨j, hj⟩ (Set.projIcc a b hab.le s) else 0
    have hc : ∀ j ≤ n, ContinuousOn (Jext j) (Set.Icc a b) := by
      intro j hj
      have hj' : j < n + 1 := Nat.lt_succ_of_le hj
      have heq : Jext j = fun s ↦ J ⟨j, hj'⟩ (Set.projIcc a b hab.le s) := by
        ext s; simp only [Jext, hj', ↓reduceDIte]
      rw [heq]
      exact ((J ⟨j, hj'⟩).continuous.comp continuous_projIcc).continuousOn
    have hd : ∀ j < n, ∀ s ∈ Set.Ioo a b, HasDerivAt (Jext j) (Jext (j + 1) s) s := by
      intro j hj s hs
      let k : Fin n := ⟨j, hj⟩
      let hnext : ℝ → F := fun r ↦ J k.succ (Set.projIcc a b hab.le r)
      have hhnext : Continuous hnext := (J k.succ).continuous.comp continuous_projIcc
      have hprim : HasDerivAt (fun r : ℝ ↦ J k.castSucc x₀ + ∫ τ in a..r, hnext τ)
          (hnext s) s :=
        (intervalIntegral.integral_hasDerivAt_right (hhnext.intervalIntegrable a s)
          (hhnext.stronglyMeasurableAtFilter _ _) hhnext.continuousAt).const_add (J k.castSucc x₀)
      have hev : Jext j =ᶠ[𝓝 s] fun r : ℝ ↦ J k.castSucc x₀ + ∫ τ in a..r, hnext τ := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
        have hj' : j < n + 1 := Nat.lt_succ_of_lt hj
        have hval := congrArg (fun φ : C(Set.Icc a b, F) ↦ φ ⟨r, hr⟩) (hJ k)
        simp only [_root_.add_apply, ContinuousMap.const_apply,
          ContinuousMap.intervalIntegralOperator_apply] at hval
        have hJr : Jext j r = J k.castSucc ⟨r, hr⟩ := by
          simp only [Jext, hj', ↓reduceDIte, Set.projIcc_of_mem hab.le hr, k, Fin.castSucc_mk]
        exact hJr.trans hval
      have hsval : hnext s = Jext (j + 1) s := by
        have hj1 : j + 1 < n + 1 := Nat.succ_lt_succ hj
        simp only [hnext, Jext, hj1, ↓reduceDIte,
          Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hs), k, Fin.succ]
      rw [← hsval]
      exact hprim.congr_of_eventuallyEq hev
    have hf0 : ContDiffOn ℝ n (Jext 0) (Set.Icc a b) :=
      TauCeti.contDiffOn_Icc_of_continuous_jet (eqOn_refl _ _) hc hd
    refine ⟨ofContDiffOn (Jext 0) hf0, ?_⟩
    ext j t
    rw [jetLinearMap_apply,
      iteratedDerivMap_apply_eq_iteratedDerivWithin j _
        (fun y ↦ (ofContDiffOn_apply (Jext 0) hf0 y).symm) t,
      TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab (eqOn_refl _ _) hc hd
        (Nat.le_of_lt_succ j.isLt) t.property]
    simp only [Jext, j.isLt, ↓reduceDIte, Fin.eta, Set.projIcc_val]

/-- When `F` is a Banach space, `ContDiffIccMap n a b F` is a Banach space unconditionally for all
endpoints `a b : ℝ`. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (ContDiffIccMap n a b F) := by
  have hiso : Isometry (jetLinearMap n a b F) := Isometry.of_dist_eq fun _ _ ↦ by rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  apply IsClosed.isComplete
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [range_jetLinearMap_eq_of_lt hab]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_eq (continuous_apply k.castSucc) ?_
    have hc1 : Continuous fun J : Fin (n + 1) → C(Set.Icc a b, F) ↦
        ContinuousMap.const (Set.Icc a b) (J k.castSucc ⟨a, left_mem_Icc.mpr hab.le⟩) :=
      ContinuousMap.continuous_const'.comp
        ((ContinuousMap.evalCLM ℝ _).continuous.comp (continuous_apply k.castSucc))
    have hc2 : Continuous fun J : Fin (n + 1) → C(Set.Icc a b, F) ↦
        ContinuousMap.intervalIntegralOperator a b hab.le (J k.succ) :=
      (ContinuousMap.intervalIntegralOperator a b hab.le).continuous.comp
        (continuous_apply k.succ)
    exact hc1.add hc2
  · rw [range_jetLinearMap_eq_of_eq a]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply j) continuous_const
  · have : IsEmpty (Set.Icc a b) := ⟨fun x ↦ hba.not_ge (x.property.1.trans x.property.2)⟩
    exact Set.Subsingleton.isClosed Set.subsingleton_of_subsingleton

/-! #### Continuous linear operators on `ContDiffIccMap n a b F` -/

/-- The `j`-th iterated derivative operator `C^n([a, b], F) →L[ℝ] C([a, b], F)` (`0 ≤ j ≤ n`). -/
noncomputable def iteratedDerivCLM (j : Fin (n + 1)) :
    ContDiffIccMap n a b F →L[ℝ] C(Set.Icc a b, F) :=
  LinearMap.mkContinuous
    { toFun := iteratedDerivMap j
      map_add' := by exact iteratedDerivMap_add j
      map_smul' := by exact iteratedDerivMap_smul j }
    1 fun u ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using norm_iteratedDerivMap_le j u

theorem iteratedDerivCLM_eq_iteratedDerivMap (j : Fin (n + 1)) (u : ContDiffIccMap n a b F) :
    iteratedDerivCLM j u = iteratedDerivMap j u := by rfl

@[simp]
theorem iteratedDerivCLM_zero (u : ContDiffIccMap n a b F) :
    iteratedDerivCLM 0 u = u.toContinuousMap :=
  (iteratedDerivCLM_eq_iteratedDerivMap 0 u).trans (iteratedDerivMap_zero u)

/-- If `f : ℝ → F` agrees with `u` on `Set.Icc a b`, then `iteratedDerivCLM j u` evaluates
pointwise to `iteratedDerivWithin j f (Set.Icc a b)`. -/
theorem iteratedDerivCLM_apply_eq_iteratedDerivWithin (j : Fin (n + 1))
    (u : ContDiffIccMap n a b F) {f : ℝ → F} (hf : ∀ y : Set.Icc a b, f y = u y)
    (x : Set.Icc a b) :
    iteratedDerivCLM j u x = iteratedDerivWithin (j : ℕ) f (Set.Icc a b) x := by
  rw [iteratedDerivCLM_eq_iteratedDerivMap]
  exact iteratedDerivMap_apply_eq_iteratedDerivWithin j u hf x

/-- On the open interior `Set.Ioo a b`, `iteratedDerivCLM j u` agrees with the ambient iterated
derivative `iteratedDeriv j f` for any `f : ℝ → F` extending `u`. -/
theorem iteratedDerivCLM_apply_eq_iteratedDeriv (j : Fin (n + 1))
    (u : ContDiffIccMap n a b F) {f : ℝ → F} (hf : ∀ y : Set.Icc a b, f y = u y)
    {x : Set.Icc a b} (hx : (x : ℝ) ∈ Set.Ioo a b) :
    iteratedDerivCLM j u x = iteratedDeriv (j : ℕ) f x := by
  rw [iteratedDerivCLM_apply_eq_iteratedDerivWithin j u hf x]
  have hset : (Set.Icc a b : Set ℝ) =ᶠ[𝓝 (x : ℝ)] Set.univ := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩
  have hev : iteratedDerivWithin (j : ℕ) f (Set.Icc a b) =ᶠ[𝓝 (x : ℝ)]
      iteratedDerivWithin (j : ℕ) f Set.univ := by
    filter_upwards [iteratedFDerivWithin_eventually_congr_set (𝕜 := ℝ) (f := f) hset (j : ℕ)]
      with y hy
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, hy]
  exact hev.self_of_nhds.trans (by rw [iteratedDerivWithin_univ])

@[simp]
theorem iteratedDerivCLM_ofContDiffOn_apply (f : ℝ → F)
    (hf : ContDiffOn ℝ n f (Set.Icc a b)) (j : Fin (n + 1)) (x : Set.Icc a b) :
    iteratedDerivCLM j (ofContDiffOn f hf) x =
      iteratedDerivWithin (j : ℕ) f (Set.Icc a b) x :=
  iteratedDerivCLM_apply_eq_iteratedDerivWithin j (ofContDiffOn f hf)
    (fun y ↦ (ofContDiffOn_apply f hf y).symm) x

/-- At interior points `(x : ℝ) ∈ Set.Ioo a b`, `iteratedDerivCLM j (ofContDiffOn f hf) x` equals
the ordinary iterated derivative `iteratedDeriv j f x`. -/
theorem iteratedDerivCLM_ofContDiffOn_apply_of_mem_Ioo (f : ℝ → F)
    (hf : ContDiffOn ℝ n f (Set.Icc a b)) (j : Fin (n + 1))
    {x : Set.Icc a b} (hx : (x : ℝ) ∈ Set.Ioo a b) :
    iteratedDerivCLM j (ofContDiffOn f hf) x = iteratedDeriv (j : ℕ) f x :=
  iteratedDerivCLM_apply_eq_iteratedDeriv j (ofContDiffOn f hf)
    (fun y ↦ (ofContDiffOn_apply f hf y).symm) hx

/-- At interior points `(x : ℝ) ∈ Set.Ioo a b`, the first jet `iteratedDerivCLM 1` of
`ofContDiffOn f hf` (for order `n + 1`) equals `deriv f x`. -/
theorem iteratedDerivCLM_one_ofContDiffOn_apply_of_mem_Ioo (f : ℝ → F)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    {x : Set.Icc a b} (hx : (x : ℝ) ∈ Set.Ioo a b) :
    iteratedDerivCLM 1 (ofContDiffOn f hf) x = deriv f x := by
  simpa only [Fin.val_one, iteratedDeriv_one] using
    iteratedDerivCLM_ofContDiffOn_apply_of_mem_Ioo f hf 1 hx

/-- The continuous linear inclusion `C^n([a, b], F) →L[ℝ] C([a, b], F)`. -/
noncomputable def toContinuousMapCLM :
    ContDiffIccMap n a b F →L[ℝ] C(Set.Icc a b, F) :=
  LinearMap.mkContinuous
    { toFun := toContinuousMap
      map_add' := by exact toContinuousMap_add
      map_smul' := by exact toContinuousMap_smul }
    1 fun u ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using norm_toContinuousMap_le u

@[simp]
theorem toContinuousMapCLM_apply (u : ContDiffIccMap n a b F) :
    toContinuousMapCLM u = u.toContinuousMap := by rfl

/-- Pointwise evaluation at `x : Set.Icc a b` as a continuous linear map on `C^n([a, b], F)`. -/
noncomputable def evalCLM (x : Set.Icc a b) : ContDiffIccMap n a b F →L[ℝ] F :=
  (ContinuousMap.evalCLM ℝ x).comp toContinuousMapCLM

@[simp, grind =]
theorem evalCLM_apply (x : Set.Icc a b) (u : ContDiffIccMap n a b F) :
    evalCLM x u = u x := by rfl

private lemma contDiffOn_extend_iteratedDerivMap_one (u : ContDiffIccMap (n + 1) a b F) :
    ContDiffOn ℝ n (Function.extend Subtype.val (iteratedDerivMap 1 u) 0) (Set.Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · refine (u.contDiffOn_extend.derivWithin (uniqueDiffOn_Icc hab)
      (by exact_mod_cast le_refl (n + 1))).congr (eqOn_extend_of_forall_eq fun x ↦ ?_)
    simp only [iteratedDerivMap_apply, Fin.val_one, iteratedDerivWithin_one]
  · exact fun t ht ↦ contDiffWithinAt_singleton.mono fun y hy ↦ (subsingleton_Icc_of_ge hba) hy ht

private noncomputable def derivFun (u : ContDiffIccMap (n + 1) a b F) :
    ContDiffIccMap n a b F :=
  ⟨iteratedDerivMap 1 u, contDiffOn_extend_iteratedDerivMap_one u⟩

private lemma iteratedDerivMap_derivFun (j : Fin (n + 1)) (u : ContDiffIccMap (n + 1) a b F) :
    iteratedDerivMap j (derivFun u) = iteratedDerivMap j.succ u := by
  ext x
  let f := Function.extend Subtype.val u.toContinuousMap 0
  have heq : ∀ y : Set.Icc a b, derivWithin f (Set.Icc a b) y = derivFun u y := fun y ↦ by
    change derivWithin f (Set.Icc a b) y = iteratedDerivMap 1 u y
    rw [iteratedDerivMap_apply, Fin.val_one, iteratedDerivWithin_one]
  rw [iteratedDerivMap_apply_eq_iteratedDerivWithin j (derivFun u) heq x,
    iteratedDerivMap_apply, Fin.val_succ, iteratedDerivWithin_succ']

/-- First-derivative operator `C^{n + 1}([a, b], F) →L[ℝ] C^n([a, b], F)`. -/
noncomputable def derivCLM :
    ContDiffIccMap (n + 1) a b F →L[ℝ] ContDiffIccMap n a b F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨iteratedDerivMap 1 u, by exact contDiffOn_extend_iteratedDerivMap_one u⟩
      map_add' := fun u v ↦ by exact toContinuousMap_injective (iteratedDerivMap_add 1 u v)
      map_smul' := fun c u ↦ by exact toContinuousMap_injective (iteratedDerivMap_smul 1 c u) }
    1 fun u ↦ by
      rw [one_mul, norm_le_iff (norm_nonneg u)]
      intro j
      change ‖iteratedDerivMap j (derivFun u)‖ ≤ ‖u‖
      rw [iteratedDerivMap_derivFun]
      exact norm_iteratedDerivMap_le j.succ u

@[simp]
theorem toContinuousMap_derivCLM (u : ContDiffIccMap (n + 1) a b F) :
    (derivCLM u).toContinuousMap = iteratedDerivCLM 1 u := by rfl

@[simp, grind =]
theorem derivCLM_apply (u : ContDiffIccMap (n + 1) a b F) (x : Set.Icc a b) :
    derivCLM u x = iteratedDerivCLM 1 u x := by rfl

@[simp]
theorem iteratedDerivCLM_derivCLM (j : Fin (n + 1)) (u : ContDiffIccMap (n + 1) a b F) :
    iteratedDerivCLM j (derivCLM u) = iteratedDerivCLM j.succ u := by
  rw [iteratedDerivCLM_eq_iteratedDerivMap, iteratedDerivCLM_eq_iteratedDerivMap]
  exact iteratedDerivMap_derivFun j u

/-- At interior points `(x : ℝ) ∈ Set.Ioo a b`, `derivCLM (ofContDiffOn f hf) x` agrees with
`deriv f x`. -/
theorem derivCLM_ofContDiffOn_apply_of_mem_Ioo (f : ℝ → F)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    {x : Set.Icc a b} (hx : (x : ℝ) ∈ Set.Ioo a b) :
    derivCLM (ofContDiffOn f hf) x = deriv f x := by
  rw [derivCLM_apply]
  exact iteratedDerivCLM_one_ofContDiffOn_apply_of_mem_Ioo f hf hx

end Basic

section C1Comparison

variable {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical map from `ContDiffIccMap 1 a b F` to `Calculus.C1IccMap a b hab F` for
nondegenerate closed intervals `a < b`, constructed via `Calculus.C1IccMap.ofContDiffOn`. -/
noncomputable def toC1IccMap (hab : a < b) (u : ContDiffIccMap 1 a b F) :
    Calculus.C1IccMap a b hab F :=
  Calculus.C1IccMap.ofContDiffOn hab (by simpa only [Nat.cast_one] using u.contDiffOn_extend)

/-- Canonical map from `Calculus.C1IccMap a b hab F` to `ContDiffIccMap 1 a b F`, constructed
by restricting the canonical `Set.projIcc` extension `f.extend`. -/
noncomputable def ofC1IccMap {hab : a < b} (f : Calculus.C1IccMap a b hab F) :
    ContDiffIccMap 1 a b F :=
  restrictContDiffOn f.extend (by simpa only [Nat.cast_one] using f.contDiffOn_one_extend)

@[simp]
theorem toC1IccMap_apply (hab : a < b) (u : ContDiffIccMap 1 a b F) (x : Set.Icc a b) :
    u.toC1IccMap hab x = u x := by
  rw [toC1IccMap, Calculus.C1IccMap.ofContDiffOn_apply]
  exact extend_apply_coe u x

@[simp]
theorem derivMap_toC1IccMap_apply (hab : a < b) (u : ContDiffIccMap 1 a b F) (x : Set.Icc a b) :
    (u.toC1IccMap hab).derivMap x = iteratedDerivMap 1 u x := by
  rw [toC1IccMap, Calculus.C1IccMap.derivMap_ofContDiffOn_apply, iteratedDerivMap_apply,
    Fin.val_one, iteratedDerivWithin_one]

@[simp]
theorem ofC1IccMap_apply {hab : a < b} (f : Calculus.C1IccMap a b hab F) (x : Set.Icc a b) :
    ofC1IccMap f x = f x := by
  rw [ofC1IccMap, restrictContDiffOn_apply, f.extend_coe]

@[simp]
theorem toC1IccMap_ofC1IccMap {hab : a < b} (f : Calculus.C1IccMap a b hab F) :
    (ofC1IccMap f).toC1IccMap hab = f := by
  ext x
  simp

@[simp]
theorem ofC1IccMap_toC1IccMap (hab : a < b) (u : ContDiffIccMap 1 a b F) :
    ofC1IccMap (u.toC1IccMap hab) = u := by
  ext x
  simp

/-- Restricting a `C^1` map via `ContDiffIccMap.restrictContDiffOn` and mapping to
`Calculus.C1IccMap` coincides with `Calculus.C1IccMap.ofContDiffOn`. -/
theorem toC1IccMap_restrictContDiffOn (hab : a < b) (f : ℝ → F)
    (hf : ContDiffOn ℝ (1 : ℕ) f (Set.Icc a b)) :
    (restrictContDiffOn f hf).toC1IccMap hab =
      Calculus.C1IccMap.ofContDiffOn hab (f := f) (by simpa only [Nat.cast_one] using hf) := by
  ext x
  simp

/-- Mapping `Calculus.C1IccMap.ofContDiffOn hab hf` into `ContDiffIccMap 1 a b F` recovers
`ContDiffIccMap.restrictContDiffOn f hf`. -/
theorem ofC1IccMap_ofContDiffOn (hab : a < b) (f : ℝ → F)
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) :
    ofC1IccMap (Calculus.C1IccMap.ofContDiffOn hab hf) =
      restrictContDiffOn (n := 1) f (by simpa only [Nat.cast_one] using hf) := by
  ext x
  simp

/-- The finite-jet supremum norm on `ContDiffIccMap 1 a b F` is bounded above by the sum norm on
`Calculus.C1IccMap a b hab F`. -/
theorem norm_le_norm_toC1IccMap (hab : a < b) (u : ContDiffIccMap 1 a b F) :
    ‖u‖ ≤ ‖u.toC1IccMap hab‖ := by
  rw [norm_le_iff (norm_nonneg _), Fin.forall_fin_two]
  constructor
  · have h0 : iteratedDerivMap 0 u = (u.toC1IccMap hab).toContinuousMap := by
      ext x
      simp
    rw [h0]
    exact Calculus.C1IccMap.norm_toContinuousMap_le (u.toC1IccMap hab)
  · have h1 : iteratedDerivMap 1 u = (u.toC1IccMap hab).derivMap := by
      ext x
      simp
    rw [h1]
    exact Calculus.C1IccMap.norm_derivMap_le (u.toC1IccMap hab)

/-- The sum norm on `Calculus.C1IccMap a b hab F` is bounded above by twice the finite-jet supremum
norm on `ContDiffIccMap 1 a b F`. -/
theorem norm_toC1IccMap_le (hab : a < b) (u : ContDiffIccMap 1 a b F) :
    ‖u.toC1IccMap hab‖ ≤ 2 * ‖u‖ := by
  rw [Calculus.C1IccMap.norm_eq_add]
  have h0 : (u.toC1IccMap hab).toContinuousMap = u.toContinuousMap := by
    ext x
    simp
  have h1 : (u.toC1IccMap hab).derivMap = iteratedDerivMap 1 u := by
    ext x
    simp
  rw [h0, h1, two_mul]
  exact add_le_add (norm_toContinuousMap_le u) (norm_iteratedDerivMap_le 1 u)

/-- Canonical continuous linear equivalence
`ContDiffIccMap 1 a b F ≃L[ℝ] Calculus.C1IccMap a b hab F` identifying the order-1 interval jet
space with `Calculus.C1IccMap` on nondegenerate intervals `a < b`. -/
noncomputable def toC1IccMapCLE (hab : a < b) :
    ContDiffIccMap 1 a b F ≃L[ℝ] Calculus.C1IccMap a b hab F :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous
      { toFun := toC1IccMap hab
        map_add' := fun u v ↦ by ext x; simp
        map_smul' := fun c u ↦ by ext x; simp }
      2 fun u ↦ norm_toC1IccMap_le hab u)
    (LinearMap.mkContinuous
      { toFun := ofC1IccMap
        map_add' := fun f g ↦ by ext x; simp
        map_smul' := fun c f ↦ by ext x; simp }
      1 fun f ↦ by
        rw [one_mul]
        simpa only [toC1IccMap_ofC1IccMap, LinearMap.coe_mk, AddHom.coe_mk] using
          norm_le_norm_toC1IccMap hab (ofC1IccMap f))
    (ContinuousLinearMap.ext toC1IccMap_ofC1IccMap)
    (ContinuousLinearMap.ext (ofC1IccMap_toC1IccMap hab))

@[simp]
theorem toC1IccMapCLE_apply (hab : a < b) (u : ContDiffIccMap 1 a b F) :
    toC1IccMapCLE hab u = u.toC1IccMap hab := by rfl

@[simp]
theorem toC1IccMapCLE_symm_apply (hab : a < b) (f : Calculus.C1IccMap a b hab F) :
    (toC1IccMapCLE hab).symm f = ofC1IccMap f := by rfl

end C1Comparison

/-! ### 2. Closed Initial-Jet Subspace and Second-Order Linear IVP Banach Isomorphism -/

section SecondOrderIVP

/-- The closed subspace `{u ∈ C^2([a, b], ℝ) | ∀ hab : a ≤ b, u(a) = 0 ∧ u'(a) = 0}` of scalar
`C^2` functions on `Set.Icc a b` with vanishing value and first derivative at the left endpoint. -/
noncomputable def zeroJetSubspace (a b : ℝ) : Submodule ℝ (ContDiffIccMap 2 a b ℝ) where
  carrier := {u | ∀ hab : a ≤ b,
    u ⟨a, left_mem_Icc.mpr hab⟩ = 0 ∧
      iteratedDerivCLM 1 u ⟨a, left_mem_Icc.mpr hab⟩ = 0}
  zero_mem' _ := ⟨by simp, by simp⟩
  add_mem' {u v} hu hv hab := by
    obtain ⟨hu0, hu1⟩ := hu hab
    obtain ⟨hv0, hv1⟩ := hv hab
    exact ⟨by simp [hu0, hv0], by rw [map_add, _root_.add_apply, hu1, hv1, add_zero]⟩
  smul_mem' c {u} hu hab := by
    obtain ⟨hu0, hu1⟩ := hu hab
    exact ⟨by simp [hu0], by rw [map_smul, _root_.smul_apply, hu1, smul_zero]⟩

@[simp, grind =]
theorem mem_zeroJetSubspace_iff {a b : ℝ} (hab : a ≤ b) {u : ContDiffIccMap 2 a b ℝ} :
    u ∈ zeroJetSubspace a b ↔
      u ⟨a, left_mem_Icc.mpr hab⟩ = 0 ∧
        iteratedDerivCLM 1 u ⟨a, left_mem_Icc.mpr hab⟩ = 0 :=
  ⟨fun h ↦ h hab, fun h _ ↦ h⟩

/-- When `b < a`, `Set.Icc a b` is empty and every element belongs to `zeroJetSubspace a b`. -/
theorem mem_zeroJetSubspace_of_lt {a b : ℝ} (hba : b < a) (u : ContDiffIccMap 2 a b ℝ) :
    u ∈ zeroJetSubspace a b := fun hab ↦ absurd hab (not_le.mpr hba)

/-- `zeroJetSubspace a b` is a closed subspace of `ContDiffIccMap 2 a b ℝ` (as an intersection of
kernels of continuous linear functionals), so `CompleteSpace (zeroJetSubspace a b)` is synthesized
automatically by typeclass inference. -/
instance isClosed_zeroJetSubspace (a b : ℝ) :
    IsClosed (zeroJetSubspace a b : Set (ContDiffIccMap 2 a b ℝ)) := by
  change IsClosed {u : ContDiffIccMap 2 a b ℝ | ∀ hab : a ≤ b,
    evalCLM (⟨a, left_mem_Icc.mpr hab⟩ : Set.Icc a b) u = 0 ∧
      ((ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.mpr hab⟩ : Set.Icc a b)).comp
        (iteratedDerivCLM 1)) u = 0}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun hab ↦
    (isClosed_eq (evalCLM _).continuous continuous_const).inter
      (isClosed_eq (((ContinuousMap.evalCLM ℝ _).comp (iteratedDerivCLM 1)).continuous)
        continuous_const)

/-- The bounded second-order scalar linear differential operator
`L_{d, γ}(u) = d • u'' + γ * u` from `C^2([a, b], ℝ)` to `C([a, b], ℝ)`. -/
noncomputable def secondOrderLinearCLM (a b : ℝ) (d : ℝ) (γ : C(Set.Icc a b, ℝ)) :
    ContDiffIccMap 2 a b ℝ →L[ℝ] C(Set.Icc a b, ℝ) :=
  d • iteratedDerivCLM 2 +
    (ContinuousLinearMap.mul ℝ C(Set.Icc a b, ℝ) γ).comp toContinuousMapCLM

theorem secondOrderLinearCLM_apply_eq (a b : ℝ) (d : ℝ) (γ : C(Set.Icc a b, ℝ))
    (u : ContDiffIccMap 2 a b ℝ) :
    secondOrderLinearCLM a b d γ u = d • iteratedDerivCLM 2 u + γ * u.toContinuousMap := by rfl

@[simp, grind =]
theorem secondOrderLinearCLM_apply (a b : ℝ) (d : ℝ) (γ : C(Set.Icc a b, ℝ))
    (u : ContDiffIccMap 2 a b ℝ) (x : Set.Icc a b) :
    secondOrderLinearCLM a b d γ u x = d * iteratedDerivCLM 2 u x + γ x * u x := by
  simp only [secondOrderLinearCLM_apply_eq, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, mul_apply, coe_toContinuousMap]

/-- Restriction of `secondOrderLinearCLM a b d γ` to the closed zero-initial-jet subspace
`zeroJetSubspace a b`. -/
noncomputable def secondOrderZeroJetCLM (a b : ℝ) (d : ℝ) (γ : C(Set.Icc a b, ℝ)) :
    zeroJetSubspace a b →L[ℝ] C(Set.Icc a b, ℝ) :=
  (secondOrderLinearCLM a b d γ).comp (zeroJetSubspace a b).subtypeL

@[simp, grind =]
theorem secondOrderZeroJetCLM_apply (a b : ℝ) (d : ℝ) (γ : C(Set.Icc a b, ℝ))
    (u : zeroJetSubspace a b) :
    secondOrderZeroJetCLM a b d γ u = secondOrderLinearCLM a b d γ u.val := by rfl

private lemma injective_secondOrderZeroJetCLM {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) : Injective (secondOrderZeroJetCLM a b d γ) := by
  intro u₁ u₂ h_eq
  set u : zeroJetSubspace a b := u₁ - u₂
  have hu : secondOrderZeroJetCLM a b d γ u = 0 := by rw [map_sub, h_eq, sub_self]
  let f := Function.extend Subtype.val u.val.toContinuousMap 0
  let v := iteratedDerivWithin 1 f (Set.Icc a b)
  let v' := iteratedDerivWithin 2 f (Set.Icc a b)
  have hf := u.val.contDiffOn_extend
  have hy : ∀ s ∈ Set.Icc a b, HasDerivWithinAt f (v s) (Set.Icc a b) s :=
    fun s hs ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn (f := f) (g := v)
      (by simpa only [iteratedDerivWithin_zero] using
        hf.continuousOn_iteratedDerivWithin (m := 0) (by simp) (uniqueDiffOn_Icc hab))
      (hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Icc hab))
      (fun t ht ↦ by
        simpa only [iteratedDerivWithin_zero] using
          hf.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num) (Icc_mem_nhds ht.1 ht.2)) hs
  have hv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt v (v' s) (Set.Icc a b) s :=
    fun s hs ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn (f := v) (g := v')
      (hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Icc hab))
      (hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab))
      (fun t ht ↦ hf.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num) (Icc_mem_nhds ht.1 ht.2))
      hs
  have hbound : ∀ s ∈ Set.Icc a b, ‖v' s‖ ≤ (‖γ‖ / |d|) * ‖f s‖ := by
    intro s hs
    have hpt := congrArg (fun φ : C(Set.Icc a b, ℝ) ↦ φ ⟨s, hs⟩) hu
    simp only [secondOrderZeroJetCLM_apply, secondOrderLinearCLM_apply, _root_.zero_apply,
      iteratedDerivCLM_eq_iteratedDerivMap, iteratedDerivMap_apply, Fin.val_two] at hpt
    rw [(extend_apply_coe u.val ⟨s, hs⟩).symm] at hpt
    have hv'eq : v' s = -(γ ⟨s, hs⟩ * f s) / d := eq_div_of_mul_eq hd (by linarith)
    rw [hv'eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_mul]
    calc
      |γ ⟨s, hs⟩| * |f s| / |d| = (|γ ⟨s, hs⟩| / |d|) * |f s| := by ring
      _ ≤ (‖γ‖ / |d|) * |f s| := by gcongr; exact γ.norm_coe_le_norm ⟨s, hs⟩
  obtain ⟨hu0, hu1⟩ := (mem_zeroJetSubspace_iff hab.le).mp u.property
  have hfa : f a = 0 := (extend_apply_coe u.val ⟨a, left_mem_Icc.mpr hab.le⟩).trans hu0
  have hva : v a = 0 := by
    simpa only [v, iteratedDerivCLM_eq_iteratedDerivMap, iteratedDerivMap_apply, Fin.val_one]
      using hu1
  have hu_zero : u = 0 := by
    apply Subtype.ext; ext x
    have hmax := TauCeti.max_norm_le_exp_of_second_order hy hv hbound x.property
    rw [hfa, hva, norm_zero, max_self, zero_mul] at hmax
    have hfx : f x = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hmax)
    simpa only [f, extend_apply_coe, Submodule.coe_zero, zero_apply] using hfx
  exact sub_eq_zero.mp hu_zero

private lemma surjective_secondOrderZeroJetCLM {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) : Surjective (secondOrderZeroJetCLM a b d γ) := by
  intro φ
  let tClamp : ℝ → Set.Icc a b := fun s ↦ Set.projIcc a b hab.le (a + s)
  have htClamp : Continuous tClamp := continuous_projIcc.comp (continuous_const.add continuous_id)
  let coeff : ℝ → ℝ := fun s ↦ -(γ (tClamp s) / d)
  have hcoeff : Continuous coeff := ((γ.continuous.comp htClamp).div_const d).neg
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (coeff s • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hM : Continuous M :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      (continuous_const.prodMk (hcoeff.smul continuous_const))
  let Fforce : ℝ → ℝ × ℝ := fun s ↦ (0, φ (tClamp s) / d)
  have hF : Continuous Fforce :=
    continuous_const.prodMk ((φ.continuous.comp htClamp).div_const d)
  let w : ℝ → ℝ × ℝ := fun s ↦
    TauCeti.dysonSeriesLeft M s
      ((0 : ℝ × ℝ) + ∫ r in (0 : ℝ)..s, TauCeti.dysonSeries (-M) r (Fforce r))
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (M s (w s) + Fforce s) s :=
    TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hF (0 : ℝ × ℝ)
  have hw0 : w 0 = 0 := by
    simp only [w, intervalIntegral.integral_same, add_zero, map_zero]
  let W : ℝ → ℝ × ℝ := fun t ↦ w (t - a)
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (M (t - a) (W t) + Fforce (t - a)) t := fun t ↦ by
    simpa only [Function.comp_def, W, one_smul] using
      (hw_deriv (t - a)).scomp t ((hasDerivAt_id' t).sub_const a)
  have hW_cont : Continuous W :=
    continuous_iff_continuousAt.mpr fun t ↦ (hW_deriv t).continuousAt
  let y : ℝ → ℝ := fun t ↦ (W t).1
  let y₁ : ℝ → ℝ := fun t ↦ (W t).2
  let y₂ : ℝ → ℝ := fun t ↦
    -(γ (Set.projIcc a b hab.le t) / d) * y t + φ (Set.projIcc a b hab.le t) / d
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (y₁ t) t := fun t ↦ by
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW_deriv t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      y, y₁, M, Fforce, ContinuousLinearMap.prod_apply, Prod.fst_add, add_zero] using hd1
  have hy₁_deriv : ∀ t : ℝ, HasDerivAt y₁ (y₂ t) t := fun t ↦ by
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW_deriv t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      y, y₁, y₂, M, Fforce, coeff, tClamp, add_sub_cancel a t, ContinuousLinearMap.prod_apply,
      _root_.smul_apply, smul_eq_mul, Prod.snd_add] using hd2
  have hy_cont : Continuous y := continuous_fst.comp hW_cont
  have hy₁_cont : Continuous y₁ := continuous_snd.comp hW_cont
  have hy₂_cont : Continuous y₂ :=
    ((((γ.continuous.comp continuous_projIcc).div_const d).neg).mul hy_cont).add
      ((φ.continuous.comp continuous_projIcc).div_const d)
  let J : ℕ → ℝ → ℝ
    | 0 => y
    | 1 => y₁
    | 2 => y₂
    | _ + 3 => 0
  have hc : ∀ j ≤ 2, ContinuousOn (J j) (Set.Icc a b) := fun j hj ↦ by
    interval_cases j
    · exact hy_cont.continuousOn
    · exact hy₁_cont.continuousOn
    · exact hy₂_cont.continuousOn
  have hd_jet : ∀ j < 2, ∀ t ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) t) t := fun j hj t _ ↦ by
    interval_cases j
    · exact hy_deriv t
    · exact hy₁_deriv t
  have hy_cd : ContDiffOn ℝ 2 y (Set.Icc a b) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (eqOn_refl _ _) hc hd_jet
  let u : ContDiffIccMap 2 a b ℝ := ofContDiffOn y hy_cd
  have hu_d1 : ∀ x : Set.Icc a b, iteratedDerivCLM 1 u x = y₁ x := fun x ↦ by
    rw [iteratedDerivCLM_ofContDiffOn_apply, Fin.val_one]
    exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab (eqOn_refl _ _) hc hd_jet
      (by omega) x.property
  have hu_d2 : ∀ x : Set.Icc a b, iteratedDerivCLM 2 u x = y₂ x := fun x ↦ by
    rw [iteratedDerivCLM_ofContDiffOn_apply, Fin.val_two]
    exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab (eqOn_refl _ _) hc hd_jet
      (by omega) x.property
  have hWa : W a = 0 := by simp only [W, sub_self, hw0]
  have hu_mem : u ∈ zeroJetSubspace a b := by
    rw [mem_zeroJetSubspace_iff hab.le]
    exact ⟨by simp only [u, ofContDiffOn_apply, y, hWa, Prod.fst_zero],
      by simp only [hu_d1, y₁, hWa, Prod.snd_zero]⟩
  refine ⟨⟨u, hu_mem⟩, ?_⟩
  ext x
  rw [secondOrderZeroJetCLM_apply, secondOrderLinearCLM_apply, hu_d2 x, ofContDiffOn_apply]
  simp only [y₂, Set.projIcc_val]
  field_simp [hd]
  ring

/-- For `a < b`, `d ≠ 0`, and any continuous potential `γ ∈ C([a, b], ℝ)`, the restricted
second-order linear differential operator `secondOrderZeroJetCLM a b d γ` is bijective onto
`C([a, b], ℝ)`. -/
theorem secondOrderZeroJetCLM_bijective {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) : Bijective (secondOrderZeroJetCLM a b d γ) :=
  ⟨injective_secondOrderZeroJetCLM hab hd γ, surjective_secondOrderZeroJetCLM hab hd γ⟩

/-- By Banach's open mapping theorem (`ContinuousLinearMap.isInvertible_iff_bijective`),
`secondOrderZeroJetCLM a b d γ` is invertible as a bounded linear operator when `a < b` and
`d ≠ 0`. -/
theorem isInvertible_secondOrderZeroJetCLM {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) : (secondOrderZeroJetCLM a b d γ).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.mpr (secondOrderZeroJetCLM_bijective hab hd γ)

/-- Banach-space continuous linear equivalence `zeroJetSubspace a b ≃L[ℝ] C(Set.Icc a b, ℝ)`
implementing the second-order linear initial-value problem `d u'' + γ u = φ`, `u(a) = u'(a) = 0`
for `a < b` and `d ≠ 0`. -/
noncomputable def secondOrderZeroJetCLE {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) : zeroJetSubspace a b ≃L[ℝ] C(Set.Icc a b, ℝ) :=
  let hf := isInvertible_secondOrderZeroJetCLM hab hd γ
  ContinuousLinearEquiv.ofContinuousLinearMap (secondOrderZeroJetCLM a b d γ)
    (secondOrderZeroJetCLM a b d γ).inverse hf.self_comp_inverse hf.inverse_comp_self

@[simp]
theorem toContinuousLinearMap_secondOrderZeroJetCLE {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) :
    (secondOrderZeroJetCLE hab hd γ : zeroJetSubspace a b →L[ℝ] C(Set.Icc a b, ℝ)) =
      secondOrderZeroJetCLM a b d γ := by rfl

@[simp, grind =]
theorem secondOrderZeroJetCLE_apply {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) (u : zeroJetSubspace a b) :
    secondOrderZeroJetCLE hab hd γ u = secondOrderLinearCLM a b d γ u.val := by rfl

theorem secondOrderZeroJetCLM_symm_apply {a b : ℝ} (hab : a < b) {d : ℝ} (hd : d ≠ 0)
    (γ : C(Set.Icc a b, ℝ)) (φ : C(Set.Icc a b, ℝ)) :
    secondOrderZeroJetCLM a b d γ ((secondOrderZeroJetCLE hab hd γ).symm φ) = φ :=
  (secondOrderZeroJetCLE hab hd γ).apply_symm_apply φ

@[simp]
theorem secondOrderLinearCLM_secondOrderZeroJetCLE_symm_apply {a b : ℝ} (hab : a < b) {d : ℝ}
    (hd : d ≠ 0) (γ : C(Set.Icc a b, ℝ)) (φ : C(Set.Icc a b, ℝ)) :
    secondOrderLinearCLM a b d γ ((secondOrderZeroJetCLE hab hd γ).symm φ).val = φ :=
  secondOrderZeroJetCLM_symm_apply hab hd γ φ

/-! #### Nontrivial witnesses and hypothesis-sharpness counterexamples -/

/-- The quadratic polynomial `x ↦ (x - a) ^ 2` restricted to `ContDiffIccMap 2 a b ℝ`. -/
noncomputable def quadZeroJetWitness (a b : ℝ) : ContDiffIccMap 2 a b ℝ :=
  ofContDiffOn (fun x : ℝ ↦ (x - a) ^ 2)
    (by exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn)

@[simp, grind =]
theorem quadZeroJetWitness_apply (a b : ℝ) (x : Set.Icc a b) :
    quadZeroJetWitness a b x = ((x : ℝ) - a) ^ 2 := by rfl

/-- The quadratic witness `(x - a) ^ 2` lies in `zeroJetSubspace a b` for all `a b : ℝ`. -/
theorem quadZeroJetWitness_mem_zeroJetSubspace (a b : ℝ) :
    quadZeroJetWitness a b ∈ zeroJetSubspace a b := by
  intro hab
  refine ⟨by simp, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [quadZeroJetWitness, iteratedDerivCLM_ofContDiffOn_apply, Fin.val_one]
    exact iteratedDerivWithin_succ_of_ge le_rfl 0 _ _
  · let J : ℕ → ℝ → ℝ
      | 0 => fun x ↦ (x - a) ^ 2
      | 1 => fun x ↦ 2 * (x - a)
      | _ + 2 => fun _ ↦ 2
    have hc : ∀ j ≤ 1, ContinuousOn (J j) (Set.Icc a b) := fun j hj ↦ by
      interval_cases j <;> fun_prop
    have hd : ∀ j < 1, ∀ x ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) x) x := fun j hj x _ ↦ by
      interval_cases j
      simpa only [J, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
        ((hasDerivAt_id' x).sub_const a).fun_pow 2
    rw [quadZeroJetWitness, iteratedDerivCLM_ofContDiffOn_apply, Fin.val_one,
      TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hlt (eqOn_refl _ _) hc hd le_rfl
        (left_mem_Icc.mpr hab)]
    simp [J]

/-- On every nondegenerate interval `a < b`, `(x - a) ^ 2` defines a nonzero element of
`zeroJetSubspace a b`. -/
theorem quadZeroJetWitness_ne_zero {a b : ℝ} (hab : a < b) :
    (⟨quadZeroJetWitness a b, quadZeroJetWitness_mem_zeroJetSubspace a b⟩ :
      zeroJetSubspace a b) ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : zeroJetSubspace a b ↦ u.val ⟨b, right_mem_Icc.mpr hab.le⟩) h0
  simp only [quadZeroJetWitness_apply, Submodule.coe_zero, zero_apply] at hval
  exact pow_ne_zero 2 (sub_ne_zero.mpr hab.ne') hval

/-- Sharpness of `d ≠ 0`: when `a ≤ b` and `d = 0`, `secondOrderZeroJetCLM a b 0 γ` is never
surjective because every image vanishes at the left endpoint `a`. -/
theorem not_surjective_secondOrderZeroJetCLM_zero {a b : ℝ} (hab : a ≤ b)
    (γ : C(Set.Icc a b, ℝ)) : ¬ Surjective (secondOrderZeroJetCLM a b 0 γ) := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj 1
  have hpt := congrArg (fun φ : C(Set.Icc a b, ℝ) ↦ φ ⟨a, left_mem_Icc.mpr hab⟩) hu
  obtain ⟨hu0, -⟩ := (mem_zeroJetSubspace_iff hab).mp u.property
  simp only [secondOrderZeroJetCLM_apply, secondOrderLinearCLM_apply, zero_mul, hu0, mul_zero,
    add_zero, one_apply] at hpt
  exact zero_ne_one hpt

/-- On a degenerate singleton interval `[a, a]`, `zeroJetSubspace a a` is a subsingleton. -/
instance subsingleton_zeroJetSubspace_self (a : ℝ) : Subsingleton (zeroJetSubspace a a) := by
  refine ⟨fun u v ↦ Subtype.ext (ext fun x ↦ ?_)⟩
  have hx : x = ⟨a, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm x.property.2 x.property.1)
  rw [hx, ((mem_zeroJetSubspace_iff le_rfl).mp u.property).1,
    ((mem_zeroJetSubspace_iff le_rfl).mp v.property).1]

/-- Sharpness of `a < b`: on a singleton interval `[a, a]`, `secondOrderZeroJetCLM a a d γ` is
never surjective for any `d : ℝ` and `γ : C(Set.Icc a a, ℝ)`, because `zeroJetSubspace a a` is
trivial whereas `C(Set.Icc a a, ℝ)` is one-dimensional (hence nontrivial). -/
theorem not_surjective_secondOrderZeroJetCLM_self (a d : ℝ) (γ : C(Set.Icc a a, ℝ)) :
    ¬ Surjective (secondOrderZeroJetCLM a a d γ) := by
  intro hsurj
  obtain ⟨u₀, hu₀⟩ := hsurj 0
  obtain ⟨u₁, hu₁⟩ := hsurj 1
  have heq : (0 : C(Set.Icc a a, ℝ)) = 1 :=
    hu₀.symm.trans ((congrArg _ (Subsingleton.elim u₀ u₁)).trans hu₁)
  exact zero_ne_one (congrArg (fun φ : C(Set.Icc a a, ℝ) ↦ φ ⟨a, left_mem_Icc.mpr le_rfl⟩) heq)

end SecondOrderIVP

end ContDiffIccMap

end ContDiff

/-! ### 3. Fiberwise Local Nemytskii `HasFDerivAt` and Operator-Norm Continuity on `C(K, E)` -/

namespace ContinuousMap

section FiberwiseNemytskii

/-- On a compact space `K`, the subset `{u : C(K, E) | ∀ t, u t ∈ U}` of continuous maps taking
values in an open subset `U ⊆ E` is open in `C(K, E)`. -/
theorem isOpen_setOf_forall_mem {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace E] {U : Set E} (hU : IsOpen U) :
    IsOpen {u : C(K, E) | ∀ t, u t ∈ U} := by
  have heq : {u : C(K, E) | ∀ t, u t ∈ U} = {u : C(K, E) | Set.range u ⊆ U} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.range_subset_iff]
  rw [heq]
  exact isOpen_setOfPred_range_subset hU

section Normed

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Totalized fiberwise derivative operator `(nemytskiiFDeriv G' u v) t = G' t (u t) (v t)` on
`C(K, E)`, defined everywhere via `ContinuousMap.mkD` so no domain membership proof is needed in
its signature. -/
noncomputable def nemytskiiFDeriv (G' : K → E → (E →L[ℝ] F)) (u : C(K, E)) :
    C(K, E) →L[ℝ] C(K, F) :=
  applyContinuousLinearMap (mkD (fun t ↦ G' t (u t)) 0)

/-- When `G'` is jointly continuous on `Set.univ ×ˢ U` and `u` maps `K` into `U`,
`nemytskiiFDeriv G' u` coincides with `applyContinuousLinearMap` applied to the bundled continuous
family `t ↦ G' t (u t)`. -/
theorem nemytskiiFDeriv_eq_applyContinuousLinearMap {U : Set E}
    {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    {u : C(K, E)} (hu : ∀ t, u t ∈ U) :
    nemytskiiFDeriv G' u =
      applyContinuousLinearMap
        ⟨fun t ↦ G' t (u t),
          hG'.comp_continuous (continuous_id.prodMk u.continuous)
            fun t ↦ ⟨Set.mem_univ t, hu t⟩⟩ := by
  rw [nemytskiiFDeriv, mkD_of_continuous]

/-- Pointwise evaluation of `nemytskiiFDeriv G' u` when `u` takes values in `U`. -/
theorem nemytskiiFDeriv_apply {U : Set E} {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    {u : C(K, E)} (hu : ∀ t, u t ∈ U) (v : C(K, E)) (t : K) :
    nemytskiiFDeriv G' u v t = G' t (u t) (v t) := by
  rw [nemytskiiFDeriv_eq_applyContinuousLinearMap hG' hu, applyContinuousLinearMap_apply]
  rfl

/-- Compact-graph uniform-continuity tube lemma on `K × E`: if `K` is compact, `U ⊆ E` is open,
`G'` is jointly continuous on `Set.univ ×ˢ U`, and `u₀ : C(K, E)` maps `K` into `U`, then for
every `ε > 0` there exists `δ > 0` such that `dist z (u₀ t) < δ` implies both `z ∈ U` and
`‖G' t z - G' t (u₀ t)‖ < ε` uniformly across all `t : K`. -/
private lemma exists_pos_forall_ball_mem_and_norm_sub_lt {U : Set E} (hU : IsOpen U)
    {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    {u₀ : C(K, E)} (hu₀ : ∀ t, u₀ t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : K) (z : E), dist z (u₀ t) < δ →
      z ∈ U ∧ ‖G' t z - G' t (u₀ t)‖ < ε := by
  have hlocal : ∀ t₀ : K, ∃ V : Set K, IsOpen V ∧ t₀ ∈ V ∧ ∃ δ > 0,
      ∀ t ∈ V, ∀ z : E, dist z (u₀ t) < δ →
        z ∈ U ∧ ‖G' t z - G' t (u₀ t)‖ < ε := by
    intro t₀
    have hmem : (t₀, u₀ t₀) ∈ Set.univ ×ˢ U := ⟨Set.mem_univ t₀, hu₀ t₀⟩
    have hcont : ContinuousAt (fun p : K × E ↦ G' p.1 p.2) (t₀, u₀ t₀) :=
      hG'.continuousAt ((isOpen_univ.prod hU).mem_nhds hmem)
    have hev : ∀ᶠ p : K × E in 𝓝 (t₀, u₀ t₀),
        p.2 ∈ U ∧ ‖G' p.1 p.2 - G' t₀ (u₀ t₀)‖ < ε / 2 := by
      filter_upwards [(isOpen_univ.prod hU).mem_nhds hmem,
        hcont.eventually (Metric.ball_mem_nhds (G' t₀ (u₀ t₀)) (half_pos hε))] with p hp1 hp2
      exact ⟨hp1.2, by simpa only [dist_eq_norm] using hp2⟩
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := hev
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hP₂
    have hu₀_nhds : u₀ ⁻¹' Metric.ball (u₀ t₀) (r / 2) ∈ 𝓝 t₀ :=
      u₀.continuous.continuousAt (Metric.ball_mem_nhds (u₀ t₀) (half_pos hr))
    let V := interior ({t : K | P₁ t} ∩ u₀ ⁻¹' Metric.ball (u₀ t₀) (r / 2))
    refine ⟨V, isOpen_interior, mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hP₁ hu₀_nhds),
      r / 2, half_pos hr, fun t ht z hz ↦ ?_⟩
    obtain ⟨htP₁, htu₀⟩ := interior_subset ht
    rw [Set.mem_preimage, Metric.mem_ball] at htu₀
    have hz_ball : z ∈ Metric.ball (u₀ t₀) r := by
      rw [Metric.mem_ball]
      exact (dist_triangle z (u₀ t) (u₀ t₀)).trans_lt
        ((add_lt_add hz htu₀).trans_eq (add_halves r))
    have hzt₀ := hP htP₁ (hball hz_ball)
    have hut₀ := hP htP₁ (hball (Metric.mem_ball.mpr (htu₀.trans (half_lt_self hr))))
    refine ⟨hzt₀.1, ?_⟩
    calc
      ‖G' t z - G' t (u₀ t)‖
        = ‖(G' t z - G' t₀ (u₀ t₀)) - (G' t (u₀ t) - G' t₀ (u₀ t₀))‖ := by abel_nf
      _ ≤ ‖G' t z - G' t₀ (u₀ t₀)‖ + ‖G' t (u₀ t) - G' t₀ (u₀ t₀)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hzt₀.2 hut₀.2
      _ = ε := add_halves ε
  classical
  choose V hVopen htV δ hδpos hVbound using hlocal
  obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover V hVopen
    fun t _ ↦ Set.mem_iUnion.mpr ⟨t, htV t⟩
  have hfin : ∀ T : Finset K, ∃ δ₀ > 0, ∀ t ∈ ⋃ i ∈ T, V i, ∀ z : E,
      dist z (u₀ t) < δ₀ → z ∈ U ∧ ‖G' t z - G' t (u₀ t)‖ < ε := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i T _ ih =>
      obtain ⟨δT, hδT, hT⟩ := ih
      refine ⟨min (δ i) δT, lt_min (hδpos i) hδT, fun t ht z hz ↦ ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_insert] at ht
      rcases ht with ⟨j, rfl | hjT, htj⟩
      · exact hVbound j t htj z (hz.trans_le (min_le_left _ _))
      · exact hT t (Set.mem_biUnion hjT htj) z (hz.trans_le (min_le_right _ _))
  obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ := hfin S
  exact ⟨δ₀, hδ₀, fun t z hz ↦ hδ₀_bound t (hScover (Set.mem_univ t)) z hz⟩

/-- **Fiberwise local Nemytskii Fréchet differentiability on `C(K, E)`**: if `K` is compact,
`U ⊆ E` is open, `G' : K → E → (E →L[ℝ] F)` is jointly continuous on `Set.univ ×ˢ U`,
`∀ t y, y ∈ U → HasFDerivAt (G t) (G' t y) y`, `u₀ : C(K, E)` maps `K` into `U`, and `Θ` agrees
with `u ↦ (t ↦ G t (u t))` near `u₀`, then `Θ` is Fréchet differentiable at `u₀` with derivative
`applyContinuousLinearMap ⟨fun t ↦ G' t (u₀ t), ...⟩`. -/
theorem hasFDerivAt_of_eventually_fiberwise_apply_eq {U : Set E} (hU : IsOpen U)
    {G : K → E → F} {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    (hG : ∀ (t : K) (y : E), y ∈ U → HasFDerivAt (G t) (G' t y) y)
    {u₀ : C(K, E)} (hu₀ : ∀ t, u₀ t ∈ U)
    {Θ : C(K, E) → C(K, F)} (hΘ : ∀ᶠ u in 𝓝 u₀, ∀ t, Θ u t = G t (u t)) :
    HasFDerivAt Θ
      (applyContinuousLinearMap
        ⟨fun t ↦ G' t (u₀ t),
          hG'.comp_continuous (continuous_id.prodMk u₀.continuous)
            fun t ↦ ⟨Set.mem_univ t, hu₀ t⟩⟩) u₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_ball_mem_and_norm_sub_lt hU hG' hu₀ hc
  filter_upwards [hΘ, Metric.ball_mem_nhds u₀ hδ] with u hu hball
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro t
  have hpt : dist (u t) (u₀ t) < δ := (dist_apply_le_dist t).trans_lt hball
  have hseg : ∀ z ∈ segment ℝ (u₀ t) (u t), dist z (u₀ t) < δ := fun z hz ↦ by
    simpa only [dist_eq_norm] using
      (norm_sub_le_of_mem_segment hz).trans_lt (by simpa only [dist_eq_norm] using hpt)
  have hderiv_seg : ∀ z ∈ segment ℝ (u₀ t) (u t),
      HasFDerivWithinAt (G t) (G' t z) (segment ℝ (u₀ t) (u t)) z :=
    fun z hz ↦ (hG t z (htube t z (hseg z hz)).1).hasFDerivWithinAt
  have hbound_seg : ∀ z ∈ segment ℝ (u₀ t) (u t), ‖G' t z - G' t (u₀ t)‖ ≤ c :=
    fun z hz ↦ (htube t z (hseg z hz)).2.le
  simp only [sub_apply, hu t, hΘ.self_of_nhds t, applyContinuousLinearMap_apply,
    ContinuousMap.coe_mk]
  exact ((convex_segment (u₀ t) (u t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hderiv_seg hbound_seg (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
      (mul_le_mul_of_nonneg_left ((u - u₀).norm_coe_le_norm t) hc.le)

/-- Bundled `nemytskiiFDeriv` spelling of
`ContinuousMap.hasFDerivAt_of_eventually_fiberwise_apply_eq`. -/
theorem hasFDerivAt_nemytskiiFDeriv_of_eventually_apply_eq {U : Set E} (hU : IsOpen U)
    {G : K → E → F} {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    (hG : ∀ (t : K) (y : E), y ∈ U → HasFDerivAt (G t) (G' t y) y)
    {u₀ : C(K, E)} (hu₀ : ∀ t, u₀ t ∈ U)
    {Θ : C(K, E) → C(K, F)} (hΘ : ∀ᶠ u in 𝓝 u₀, ∀ t, Θ u t = G t (u t)) :
    HasFDerivAt Θ (nemytskiiFDeriv G' u₀) u₀ := by
  rw [nemytskiiFDeriv_eq_applyContinuousLinearMap hG' hu₀]
  exact hasFDerivAt_of_eventually_fiberwise_apply_eq hU hG' hG hu₀ hΘ

/-- **Operator-norm continuity of the fiberwise Nemytskii derivative** on the open domain
`{u : C(K, E) | ∀ t, u t ∈ U}` inside `C(K, E) →L[ℝ] C(K, F)`. -/
theorem continuousOn_nemytskiiFDeriv {U : Set E} (hU : IsOpen U)
    {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U)) :
    ContinuousOn (nemytskiiFDeriv G') {u : C(K, E) | ∀ t, u t ∈ U} := by
  intro u₀ hu₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨δ, hδ, htube⟩ := exists_pos_forall_ball_mem_and_norm_sub_lt hU hG' hu₀ (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hball
  have hu : ∀ t, u t ∈ U :=
    fun t ↦ (htube t (u t) ((dist_apply_le_dist t).trans_lt hball)).1
  rw [dist_eq_norm, nemytskiiFDeriv_eq_applyContinuousLinearMap hG' hu,
    nemytskiiFDeriv_eq_applyContinuousLinearMap hG' hu₀]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (half_pos hε).le (norm_nonneg v))).2
  intro t
  rw [← map_sub, applyContinuousLinearMap_apply, sub_apply]
  calc
    ‖(G' t (u t) - G' t (u₀ t)) (v t)‖
      ≤ ‖G' t (u t) - G' t (u₀ t)‖ * ‖v t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε / 2) * ‖v‖ :=
      mul_le_mul ((htube t (u t) ((dist_apply_le_dist t).trans_lt hball)).2.le)
        (v.norm_coe_le_norm t) (norm_nonneg _) (half_pos hε).le

/-- Subtype-bundled operator-norm continuity of `u ↦ applyContinuousLinearMap ⟨t ↦ G' t (u t), _⟩`
on `{u : C(K, E) | ∀ t, u t ∈ U}`. -/
theorem continuous_subtype_applyContinuousLinearMap {U : Set E} (hU : IsOpen U)
    {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U)) :
    Continuous (fun u : {u : C(K, E) | ∀ t, u t ∈ U} ↦
      applyContinuousLinearMap
        ⟨fun t ↦ G' t (u.val t),
          hG'.comp_continuous (continuous_id.prodMk u.val.continuous)
            fun t ↦ ⟨Set.mem_univ t, u.property t⟩⟩) :=
  (continuousOn_iff_continuous_domRestrict.mp (continuousOn_nemytskiiFDeriv hU hG')).congr fun u ↦
    nemytskiiFDeriv_eq_applyContinuousLinearMap hG' u.property

/-- Local `C^1` smoothness of a fiberwise Nemytskii superposition operator at `u₀`. -/
theorem contDiffAt_one_of_eventually_fiberwise_apply_eq {U : Set E} (hU : IsOpen U)
    {G : K → E → F} {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    (hG : ∀ (t : K) (y : E), y ∈ U → HasFDerivAt (G t) (G' t y) y)
    {u₀ : C(K, E)} (hu₀ : ∀ t, u₀ t ∈ U)
    {Θ : C(K, E) → C(K, F)} (hΘ : ∀ᶠ u in 𝓝 u₀, ∀ t, Θ u t = G t (u t)) :
    ContDiffAt ℝ 1 Θ u₀ := by
  rw [show (1 : ℕ∞ω) = ((0 : ℕ) : ℕ∞ω) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨nemytskiiFDeriv G', ?_, ?_⟩
  · rw [← Filter.eventually_iff_exists_mem]
    filter_upwards [eventually_eventually_nhds.mpr hΘ,
      (isOpen_setOf_forall_mem hU).mem_nhds hu₀] with u hu hmem
    exact hasFDerivAt_nemytskiiFDeriv_of_eventually_apply_eq hU hG' hG hmem hu
  · exact contDiffAt_zero.mpr
      ⟨{u : C(K, E) | ∀ t, u t ∈ U}, (isOpen_setOf_forall_mem hU).mem_nhds hu₀,
        continuousOn_nemytskiiFDeriv hU hG'⟩

/-- `C^1` smoothness of a fiberwise Nemytskii superposition operator across the open set
`{u : C(K, E) | ∀ t, u t ∈ U}`. -/
theorem contDiffOn_one_of_fiberwise_apply_eq {U : Set E} (hU : IsOpen U)
    {G : K → E → F} {G' : K → E → (E →L[ℝ] F)}
    (hG' : ContinuousOn (fun p : K × E ↦ G' p.1 p.2) (Set.univ ×ˢ U))
    (hG : ∀ (t : K) (y : E), y ∈ U → HasFDerivAt (G t) (G' t y) y)
    {Θ : C(K, E) → C(K, F)}
    (hΘ : ∀ u : C(K, E), (∀ t, u t ∈ U) → ∀ t, Θ u t = G t (u t)) :
    ContDiffOn ℝ 1 Θ {u : C(K, E) | ∀ t, u t ∈ U} := by
  intro u₀ hu₀
  refine (contDiffAt_one_of_eventually_fiberwise_apply_eq hU hG' hG hu₀ ?_).contDiffWithinAt
  filter_upwards [(isOpen_setOf_forall_mem hU).mem_nhds hu₀] with u hu
  exact hΘ u hu

end Normed

end FiberwiseNemytskii

end ContinuousMap
