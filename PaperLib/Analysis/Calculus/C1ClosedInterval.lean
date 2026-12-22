/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Banach Spaces of Continuously Differentiable Maps on Closed Intervals

This module constructs the Banach space `Calculus.C1IccMap a b hab F` of continuously
differentiable maps on a nondegenerate closed real interval `Set.Icc a b` (`a < b`) valued in
a real normed space `F`, together with the weighted norm variant `Calculus.WeightedC1IccMap`
and concrete examples on `[0, 1]`.

## Main declarations

* `Calculus.C1IccMap`: bundled continuously differentiable map on `Set.Icc a b` (`a < b`)
  carrying `toContinuousMap`, `derivMap`, and the within-interval derivative property on the
  canonical `Set.projIcc` extension.
* `Calculus.C1IccMap.ext`: extensionality requiring only equality of values on `Set.Icc a b`.
* `Calculus.C1IccMap.mkOfInterior`, `Calculus.C1IccMap.ofContDiffOn`: constructors from a
  continuous interior derivative extension and from `ContDiffOn ℝ 1 f (Set.Icc a b)`.
* `Calculus.C1IccMap.extend`, `Calculus.C1IccMap.derivExtend`,
  `Calculus.C1IccMap.hasDerivWithinAt_extend`, `Calculus.C1IccMap.hasDerivAt_extend`,
  `Calculus.C1IccMap.deriv_extend_eq`, `Calculus.C1IccMap.contDiffOn_one_extend`: canonical
  projection extension to `ℝ`, its derivative identities, and `C¹` regularity on `Set.Icc a b`.
* `Calculus.C1IccMap.instNormedAddCommGroup`, `Calculus.C1IccMap.instNormedSpace`,
  `Calculus.C1IccMap.norm_eq_add`, `Calculus.C1IccMap.instCompleteSpace`: Banach space
  structure with exact norm `‖f‖ = ‖f.toContinuousMap‖ + ‖f.derivMap‖`.
* `Calculus.WeightedC1IccMap`, `Calculus.WeightedC1IccMap.ofC1`,
  `Calculus.WeightedC1IccMap.toC1LinearEquiv`,
  `Calculus.WeightedC1IccMap.toC1ContinuousLinearEquiv`, `Calculus.WeightedC1IccMap.norm_eq_max`,
  `Calculus.WeightedC1IccMap.instCompleteSpace`: weighted Banach space with exact norm
  `‖x‖ = max (w₁ * ‖x.toC1.toContinuousMap‖) (w₂ * ‖x.toC1.derivMap‖)`.
* `Calculus.unitConstOne`, `Calculus.unitIdentity`, `Calculus.weightedUnitIdentity`,
  `Calculus.not_exists_c1IccMap_abs_sub_half`: concrete examples on `[0, 1]`, including that
  `t ↦ |t - 1 / 2|` does not lift to `C1IccMap 0 1 zero_lt_one ℝ`.

## References

* Nicola Fabiano, Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to Singh
  Contractions*, arXiv:2607.01261 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction NNReal

namespace Calculus

/-! ### 1. Continuously Differentiable Maps on a Closed Interval `C1IccMap` -/

/-- A continuously differentiable map on a nondegenerate closed real interval `Set.Icc a b`
(`a < b`) valued in a real normed space `F`, bundling the continuous value map, continuous
derivative map, and the within-interval derivative identity via `Set.projIcc`. -/
structure C1IccMap (a b : ℝ) (hab : a < b) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying continuous value map on `Set.Icc a b`. -/
  toContinuousMap : C(Set.Icc a b, F)
  /-- The continuous derivative map on `Set.Icc a b`. -/
  derivMap : C(Set.Icc a b, F)
  /-- Within-interval differentiability of the `Set.projIcc` extension along `Set.Icc a b`. -/
  hasDerivWithinAt' : ∀ t : Set.Icc a b,
    HasDerivWithinAt (fun s : ℝ ↦ toContinuousMap (Set.projIcc a b hab.le s))
      (derivMap t) (Set.Icc a b) t

namespace C1IccMap

section Basic

variable {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma derivMap_eq_of_toContinuousMap_eq {f g : C1IccMap a b hab F}
    (h : f.toContinuousMap = g.toContinuousMap) : f.derivMap = g.derivMap := by
  ext t
  have hf := f.hasDerivWithinAt' t
  have hg := g.hasDerivWithinAt' t
  rw [← h] at hg
  exact (uniqueDiffOn_Icc hab t t.property).eq_deriv (Set.Icc a b) hf hg

instance instFunLike : FunLike (C1IccMap a b hab F) (Set.Icc a b) F where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    have htc : f.toContinuousMap = g.toContinuousMap := DFunLike.coe_injective h
    have hd : f.derivMap = g.derivMap := derivMap_eq_of_toContinuousMap_eq htc
    cases f
    cases g
    subst htc
    subst hd
    rfl

instance instContinuousMapClass : ContinuousMapClass (C1IccMap a b hab F) (Set.Icc a b) F where
  map_continuous f := f.toContinuousMap.continuous

/-- Extensionality for `C1IccMap`: equality of values on `Set.Icc a b` determines the
derivative map uniquely because `Set.Icc a b` has unique derivatives when `a < b`. -/
@[ext]
theorem ext {f g : C1IccMap a b hab F} (h : ∀ t : Set.Icc a b, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toContinuousMap (f : C1IccMap a b hab F) :
    (f.toContinuousMap : Set.Icc a b → F) = f :=
  rfl

/-- Pointwise equality between `f.toContinuousMap` and `f`. -/
theorem toContinuousMap_apply (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    f.toContinuousMap t = f t :=
  rfl

@[simp]
theorem coe_mk (f f' : C(Set.Icc a b, F))
    (h : ∀ t : Set.Icc a b,
      HasDerivWithinAt (fun s : ℝ ↦ f (Set.projIcc a b hab.le s)) (f' t) (Set.Icc a b) t) :
    ⇑(mk f f' h : C1IccMap a b hab F) = f :=
  rfl

/-- Continuity of the underlying function of a `C1IccMap`. -/
protected theorem continuous (f : C1IccMap a b hab F) : Continuous f :=
  map_continuous f

/-- Continuity of the derivative map of a `C1IccMap`. -/
protected theorem continuous_derivMap (f : C1IccMap a b hab F) : Continuous f.derivMap :=
  f.derivMap.continuous

/-- Construct a `C1IccMap` from functions `f f' : ℝ → F` continuous on `Set.Icc a b` that satisfy
`HasDerivAt f (f' x) x` on the open interior `Set.Ioo a b`. -/
def mkOfInterior {a b : ℝ} (hab : a < b) {f f' : ℝ → F}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) : C1IccMap a b hab F where
  toContinuousMap := ⟨fun t ↦ f t, hf.domRestrict⟩
  derivMap := ⟨fun t ↦ f' t, hf'.domRestrict⟩
  hasDerivWithinAt' t := by
    have h := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hf hf' hd t.property
    refine h.congr (fun s hs ↦ ?_) ?_
    · change f (Set.projIcc a b hab.le s) = f s
      rw [Set.projIcc_of_mem hab.le hs]
    · change f (Set.projIcc a b hab.le t) = f t
      rw [Set.projIcc_val]

@[simp]
theorem mkOfInterior_apply {f f' : ℝ → F}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (t : Set.Icc a b) :
    mkOfInterior hab hf hf' hd t = f t := by
  rw [mkOfInterior]
  rfl

@[simp]
theorem derivMap_mkOfInterior_apply {f f' : ℝ → F}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (t : Set.Icc a b) :
    (mkOfInterior hab hf hf' hd).derivMap t = f' t := by
  rw [mkOfInterior]
  rfl

/-- Construct a `C1IccMap` directly from a function satisfying `ContDiffOn ℝ 1 f (Set.Icc a b)`. -/
def ofContDiffOn {a b : ℝ} (hab : a < b) {f : ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) : C1IccMap a b hab F :=
  mkOfInterior hab hf.continuousOn (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
    fun x hx ↦ by
      have hdiff : DifferentiableAt ℝ f x :=
        (hf.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).differentiableAt
          (Icc_mem_nhds hx.1 hx.2)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hdiff.hasDerivAt

@[simp]
theorem ofContDiffOn_apply {f : ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (t : Set.Icc a b) :
    ofContDiffOn hab hf t = f t := by
  rw [ofContDiffOn, mkOfInterior_apply]

@[simp]
theorem derivMap_ofContDiffOn_apply {f : ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) (t : Set.Icc a b) :
    (ofContDiffOn hab hf).derivMap t = derivWithin f (Set.Icc a b) t := by
  rw [ofContDiffOn, derivMap_mkOfInterior_apply]

/-- At interior points `t.1 ∈ Set.Ioo a b`, the derivative map of `ofContDiffOn` agrees with
the ordinary derivative `deriv f t`. -/
theorem derivMap_ofContDiffOn_of_mem_Ioo {f : ℝ → F}
    (hf : ContDiffOn ℝ 1 f (Set.Icc a b)) {t : Set.Icc a b} (ht : t.val ∈ Set.Ioo a b) :
    (ofContDiffOn hab hf).derivMap t = deriv f t := by
  rw [derivMap_ofContDiffOn_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-! #### Canonical Extension to `ℝ` and Smoothness -/

/-- Canonical continuous extension of a `C1IccMap` to `ℝ` via `Set.projIcc`. -/
def extend (f : C1IccMap a b hab F) (s : ℝ) : F :=
  f (Set.projIcc a b hab.le s)

/-- Definitional unfolding of `C1IccMap.extend`. -/
theorem extend_def (f : C1IccMap a b hab F) (s : ℝ) :
    f.extend s = f (Set.projIcc a b hab.le s) := by
  rw [extend]

/-- Canonical continuous extension of `f.derivMap` to `ℝ` via `Set.projIcc`. -/
def derivExtend (f : C1IccMap a b hab F) (s : ℝ) : F :=
  f.derivMap (Set.projIcc a b hab.le s)

/-- Definitional unfolding of `C1IccMap.derivExtend`. -/
theorem derivExtend_def (f : C1IccMap a b hab F) (s : ℝ) :
    f.derivExtend s = f.derivMap (Set.projIcc a b hab.le s) := by
  rw [derivExtend]

theorem extend_coe (f : C1IccMap a b hab F) (t : Set.Icc a b) : f.extend t = f t := by
  rw [extend_def, Set.projIcc_val]

@[simp]
theorem extend_of_mem (f : C1IccMap a b hab F) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    f.extend s = f ⟨s, hs⟩ := by
  rw [extend_def, Set.projIcc_of_mem hab.le hs]

theorem derivExtend_coe (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    f.derivExtend t = f.derivMap t := by
  rw [derivExtend_def, Set.projIcc_val]

@[simp]
theorem derivExtend_of_mem (f : C1IccMap a b hab F) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    f.derivExtend s = f.derivMap ⟨s, hs⟩ := by
  rw [derivExtend_def, Set.projIcc_of_mem hab.le hs]

/-- Continuity of the canonical extension `f.extend` on `ℝ`. -/
theorem continuous_extend (f : C1IccMap a b hab F) : Continuous f.extend := by
  change Continuous (fun s : ℝ ↦ f (Set.projIcc a b hab.le s))
  exact f.continuous.comp continuous_projIcc

/-- Continuity of the canonical derivative extension `f.derivExtend` on `ℝ`. -/
theorem continuous_derivExtend (f : C1IccMap a b hab F) : Continuous f.derivExtend := by
  change Continuous (fun s : ℝ ↦ f.derivMap (Set.projIcc a b hab.le s))
  exact f.continuous_derivMap.comp continuous_projIcc

/-- Within-interval differentiability of `f.extend` at every point `t : Set.Icc a b`. -/
theorem hasDerivWithinAt_extend (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    HasDerivWithinAt f.extend (f.derivMap t) (Set.Icc a b) t := by
  have heq : (fun s : ℝ ↦ f.toContinuousMap (Set.projIcc a b hab.le s)) = f.extend :=
    funext fun s ↦ (f.extend_def s).symm
  exact heq ▸ f.hasDerivWithinAt' t

/-- Within-interval differentiability of `f.extend` at any `x ∈ Set.Icc a b`. -/
theorem hasDerivWithinAt_extend_of_mem (f : C1IccMap a b hab F) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt f.extend (f.derivExtend x) (Set.Icc a b) x := by
  simpa only [derivExtend_of_mem f hx] using f.hasDerivWithinAt_extend ⟨x, hx⟩

/-- Ordinary differentiability of `f.extend` at every interior point `x ∈ Set.Ioo a b`. -/
theorem hasDerivAt_extend (f : C1IccMap a b hab F) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt f.extend (f.derivExtend x) x :=
  (f.hasDerivWithinAt_extend_of_mem (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Ordinary derivative identity for `f.extend` on the open interior `Set.Ioo a b`. -/
theorem deriv_extend_eq (f : C1IccMap a b hab F) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    deriv f.extend x = f.derivExtend x :=
  (f.hasDerivAt_extend hx).deriv

/-- Within-interval derivative identity for `f.extend` on `Set.Icc a b`. -/
theorem derivWithin_extend_eq (f : C1IccMap a b hab F) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    derivWithin f.extend (Set.Icc a b) x = f.derivExtend x :=
  (f.hasDerivWithinAt_extend_of_mem hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Any `C1IccMap` yields a `ContDiffOn ℝ 1` map on `Set.Icc a b` via its canonical extension. -/
theorem contDiffOn_one_extend (f : C1IccMap a b hab F) :
    ContDiffOn ℝ 1 f.extend (Set.Icc a b) := by
  refine TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun j ↦ match j with | 0 => f.extend | _ => f.derivExtend)
    (Set.eqOn_refl _ _) ?_ ?_
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact f.continuous_extend.continuousOn
    · exact f.continuous_derivExtend.continuousOn
  · intro j hj x hx
    rcases Nat.lt_one_iff.mp hj with rfl
    exact f.hasDerivAt_extend hx

end Basic

/-! #### Vector Space Structure and Constant Maps -/

section Algebra

variable {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instZero : Zero (C1IccMap a b hab F) where
  zero :=
    { toContinuousMap := 0
      derivMap := 0
      hasDerivWithinAt' := fun _ ↦ hasDerivWithinAt_const _ _ _ }

instance instAdd : Add (C1IccMap a b hab F) where
  add f g :=
    { toContinuousMap := f.toContinuousMap + g.toContinuousMap
      derivMap := f.derivMap + g.derivMap
      hasDerivWithinAt' := fun t ↦ by
        simpa [Pi.add_def] using (f.hasDerivWithinAt' t).add (g.hasDerivWithinAt' t) }

instance instNeg : Neg (C1IccMap a b hab F) where
  neg f :=
    { toContinuousMap := -f.toContinuousMap
      derivMap := -f.derivMap
      hasDerivWithinAt' := fun t ↦ by
        simpa [Pi.neg_def] using (f.hasDerivWithinAt' t).neg }

instance instSub : Sub (C1IccMap a b hab F) where
  sub f g :=
    { toContinuousMap := f.toContinuousMap - g.toContinuousMap
      derivMap := f.derivMap - g.derivMap
      hasDerivWithinAt' := fun t ↦ by
        simpa [Pi.sub_def] using (f.hasDerivWithinAt' t).sub (g.hasDerivWithinAt' t) }

@[simp]
theorem toContinuousMap_zero :
    (0 : C1IccMap a b hab F).toContinuousMap = 0 :=
  rfl

@[simp]
theorem toContinuousMap_add (f g : C1IccMap a b hab F) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap :=
  rfl

@[simp]
theorem toContinuousMap_neg (f : C1IccMap a b hab F) :
    (-f).toContinuousMap = -f.toContinuousMap :=
  rfl

@[simp]
theorem toContinuousMap_sub (f g : C1IccMap a b hab F) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap :=
  rfl

@[simp]
theorem derivMap_zero :
    (0 : C1IccMap a b hab F).derivMap = 0 :=
  rfl

@[simp]
theorem derivMap_add (f g : C1IccMap a b hab F) :
    (f + g).derivMap = f.derivMap + g.derivMap :=
  rfl

@[simp]
theorem derivMap_neg (f : C1IccMap a b hab F) :
    (-f).derivMap = -f.derivMap :=
  rfl

@[simp]
theorem derivMap_sub (f g : C1IccMap a b hab F) :
    (f - g).derivMap = f.derivMap - g.derivMap :=
  rfl

@[simp]
theorem zero_apply (t : Set.Icc a b) : (0 : C1IccMap a b hab F) t = 0 :=
  rfl

@[simp]
theorem add_apply (f g : C1IccMap a b hab F) (t : Set.Icc a b) : (f + g) t = f t + g t :=
  rfl

@[simp]
theorem neg_apply (f : C1IccMap a b hab F) (t : Set.Icc a b) : (-f) t = -f t :=
  rfl

@[simp]
theorem sub_apply (f g : C1IccMap a b hab F) (t : Set.Icc a b) : (f - g) t = f t - g t :=
  rfl

instance instAddCommGroup : AddCommGroup (C1IccMap a b hab F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

instance instSMul : SMul ℝ (C1IccMap a b hab F) where
  smul c f :=
    { toContinuousMap := c • f.toContinuousMap
      derivMap := c • f.derivMap
      hasDerivWithinAt' := fun t ↦ by
        simpa [Pi.smul_def] using (f.hasDerivWithinAt' t).const_smul c }

@[simp]
theorem toContinuousMap_smul (c : ℝ) (f : C1IccMap a b hab F) :
    (c • f).toContinuousMap = c • f.toContinuousMap :=
  rfl

@[simp]
theorem derivMap_smul (c : ℝ) (f : C1IccMap a b hab F) :
    (c • f).derivMap = c • f.derivMap :=
  rfl

@[simp]
theorem smul_apply (c : ℝ) (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    (c • f) t = c • f t :=
  rfl

instance instModule : Module ℝ (C1IccMap a b hab F) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _

@[simp]
theorem extend_zero (s : ℝ) : (0 : C1IccMap a b hab F).extend s = 0 := by
  rw [extend_def, zero_apply]

@[simp]
theorem extend_add (f g : C1IccMap a b hab F) (s : ℝ) :
    (f + g).extend s = f.extend s + g.extend s := by
  rw [extend_def, extend_def, extend_def, add_apply]

@[simp]
theorem extend_neg (f : C1IccMap a b hab F) (s : ℝ) : (-f).extend s = -f.extend s := by
  rw [extend_def, extend_def, neg_apply]

@[simp]
theorem extend_sub (f g : C1IccMap a b hab F) (s : ℝ) :
    (f - g).extend s = f.extend s - g.extend s := by
  rw [extend_def, extend_def, extend_def, sub_apply]

@[simp]
theorem extend_smul (c : ℝ) (f : C1IccMap a b hab F) (s : ℝ) :
    (c • f).extend s = c • f.extend s := by
  rw [extend_def, extend_def, smul_apply]

@[simp]
theorem derivExtend_zero (s : ℝ) : (0 : C1IccMap a b hab F).derivExtend s = 0 := by
  rw [derivExtend_def, derivMap_zero, _root_.zero_apply]

@[simp]
theorem derivExtend_add (f g : C1IccMap a b hab F) (s : ℝ) :
    (f + g).derivExtend s = f.derivExtend s + g.derivExtend s := by
  rw [derivExtend_def, derivExtend_def, derivExtend_def, derivMap_add, _root_.add_apply]

@[simp]
theorem derivExtend_neg (f : C1IccMap a b hab F) (s : ℝ) :
    (-f).derivExtend s = -f.derivExtend s := by
  rw [derivExtend_def, derivExtend_def, derivMap_neg, _root_.neg_apply]

@[simp]
theorem derivExtend_sub (f g : C1IccMap a b hab F) (s : ℝ) :
    (f - g).derivExtend s = f.derivExtend s - g.derivExtend s := by
  rw [derivExtend_def, derivExtend_def, derivExtend_def, derivMap_sub, _root_.sub_apply]

@[simp]
theorem derivExtend_smul (c : ℝ) (f : C1IccMap a b hab F) (s : ℝ) :
    (c • f).derivExtend s = c • f.derivExtend s := by
  rw [derivExtend_def, derivExtend_def, derivMap_smul, _root_.smul_apply]

/-- Constant map `t ↦ c` on `Set.Icc a b` as a `C1IccMap`, with zero derivative. -/
def const {a b : ℝ} {hab : a < b} (c : F) : C1IccMap a b hab F where
  toContinuousMap := ContinuousMap.const (Set.Icc a b) c
  derivMap := 0
  hasDerivWithinAt' := fun _ ↦ hasDerivWithinAt_const _ _ _

@[simp]
theorem toContinuousMap_const (c : F) :
    (const (hab := hab) c).toContinuousMap = ContinuousMap.const (Set.Icc a b) c := by
  rw [const]

@[simp]
theorem derivMap_const (c : F) : (const (hab := hab) c).derivMap = 0 := by
  rw [const]

@[simp]
theorem const_apply (c : F) (t : Set.Icc a b) : (const (hab := hab) c) t = c := by
  rw [← coe_toContinuousMap, toContinuousMap_const, ContinuousMap.const_apply]

@[simp]
theorem const_zero : (const (hab := hab) (0 : F)) = 0 :=
  ext fun _ ↦ by rw [const_apply, zero_apply]

@[simp]
theorem extend_const (c : F) (s : ℝ) : (const (hab := hab) c).extend s = c := by
  rw [extend_def, const_apply]

@[simp]
theorem derivExtend_const (c : F) (s : ℝ) : (const (hab := hab) c).derivExtend s = 0 := by
  rw [derivExtend_def, derivMap_const, _root_.zero_apply]

end Algebra

/-! #### Normed Space and Banach Completeness -/

section Normed

/-- Canonical `ℝ`-linear embedding of `C1IccMap a b hab F` into
`WithLp 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F))`. -/
def toBoundedPairLinear (a b : ℝ) (hab : a < b) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C1IccMap a b hab F →ₗ[ℝ] WithLp 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)) where
  toFun f := WithLp.toLp 1
    (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F f.toContinuousMap,
      ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F f.derivMap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Injectivity of `toBoundedPairLinear`. -/
theorem toBoundedPairLinear_injective (a b : ℝ) (hab : a < b) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Function.Injective (toBoundedPairLinear a b hab F) := by
  intro f g hfg
  have hfst :
      ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F f.toContinuousMap =
        ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F g.toContinuousMap := by
    have := congrArg WithLp.fst hfg
    simpa [toBoundedPairLinear] using this
  have htc : f.toContinuousMap = g.toContinuousMap :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F).injective hfst
  exact ext fun t ↦ congrArg (fun φ : C(Set.Icc a b, F) ↦ φ t) htc

variable {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normed additive commutative group structure on `C1IccMap a b hab F`, induced from
`WithLp 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F))` so that
`‖f‖ = ‖f.toContinuousMap‖ + ‖f.derivMap‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (C1IccMap a b hab F) :=
  NormedAddCommGroup.induced (C1IccMap a b hab F)
    (WithLp 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)))
    (toBoundedPairLinear a b hab F) (toBoundedPairLinear_injective a b hab F)

/-- Real normed vector space structure on `C1IccMap a b hab F`. -/
instance instNormedSpace : NormedSpace ℝ (C1IccMap a b hab F) :=
  NormedSpace.induced ℝ (C1IccMap a b hab F)
    (WithLp 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)))
    (toBoundedPairLinear a b hab F)

/-- Exact formula for the `C¹` norm on `C1IccMap a b hab F`. -/
theorem norm_eq_add (f : C1IccMap a b hab F) :
    ‖f‖ = ‖f.toContinuousMap‖ + ‖f.derivMap‖ := by
  change ‖toBoundedPairLinear a b hab F f‖ = ‖f.toContinuousMap‖ + ‖f.derivMap‖
  rw [WithLp.prod_norm_eq_add (by norm_num)]
  simp [toBoundedPairLinear]

/-- Exact formula for the distance on `C1IccMap a b hab F`. -/
theorem dist_eq_add (f g : C1IccMap a b hab F) :
    dist f g = dist f.toContinuousMap g.toContinuousMap + dist f.derivMap g.derivMap := by
  rw [dist_eq_norm, norm_eq_add, toContinuousMap_sub, derivMap_sub, ← dist_eq_norm,
    ← dist_eq_norm]

/-- The uniform norm of the value map is bounded by the `C¹` norm. -/
theorem norm_toContinuousMap_le (f : C1IccMap a b hab F) :
    ‖f.toContinuousMap‖ ≤ ‖f‖ := by
  rw [norm_eq_add]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The uniform norm of the derivative map is bounded by the `C¹` norm. -/
theorem norm_derivMap_le (f : C1IccMap a b hab F) :
    ‖f.derivMap‖ ≤ ‖f‖ := by
  rw [norm_eq_add]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- Pointwise value norms on `Set.Icc a b` are bounded by the `C¹` norm. -/
theorem norm_eval_le (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    ‖f t‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm f.toContinuousMap t).trans (norm_toContinuousMap_le f)

/-- Pointwise derivative norms on `Set.Icc a b` are bounded by the `C¹` norm. -/
theorem norm_derivMap_eval_le (f : C1IccMap a b hab F) (t : Set.Icc a b) :
    ‖f.derivMap t‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm f.derivMap t).trans (norm_derivMap_le f)

@[simp]
theorem norm_const (c : F) :
    ‖(const (hab := hab) c : C1IccMap a b hab F)‖ = ‖c‖ := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩⟩
  rw [norm_eq_add, toContinuousMap_const, derivMap_const, norm_zero, add_zero]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_of_nonempty]
    intro _
    rfl
  · exact ContinuousMap.norm_coe_le_norm (ContinuousMap.const (Set.Icc a b) c)
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩

/-- If `F` is a real Banach space, then `C1IccMap a b hab F` is a real Banach space. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (C1IccMap a b hab F) := by
  have hIso : Isometry (toBoundedPairLinear a b hab F) := by
    intro f g
    rfl
  rw [completeSpace_iff_isComplete_range hIso.isUniformInducing]
  refine IsClosed.isComplete ?_
  have hClosed :
      IsClosed {J : (Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F) |
        ∀ t : Set.Icc a b,
          HasDerivWithinAt (fun s : ℝ ↦ J.1 (Set.projIcc a b hab.le s))
            (J.2 t) (Set.Icc a b) t} :=
    TauCeti.isClosed_setOf_hasDerivWithinAt_Icc hab
  have hPre :
      Set.range (toBoundedPairLinear a b hab F) =
        WithLp.ofLp ⁻¹'
          {J : (Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F) |
            ∀ t : Set.Icc a b,
              HasDerivWithinAt (fun s : ℝ ↦ J.1 (Set.projIcc a b hab.le s))
                (J.2 t) (Set.Icc a b) t} := by
    ext y
    constructor
    · rintro ⟨f, rfl⟩ t
      simpa [toBoundedPairLinear] using f.hasDerivWithinAt' t
    · intro hy
      let J := WithLp.ofLp y
      refine ⟨⟨J.1.toContinuousMap, J.2.toContinuousMap, fun t ↦ by
        simpa [J] using hy t⟩, ?_⟩
      apply (WithLp.equiv 1 ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F))).injective
      ext <;> rfl
  rw [hPre]
  exact hClosed.preimage
    (WithLp.prod_continuous_ofLp (p := 1) (α := Set.Icc a b →ᵇ F) (β := Set.Icc a b →ᵇ F))

end Normed

end C1IccMap

/-! ### 2. Weighted `C¹` Banach Space `WeightedC1IccMap` -/

/-- Weighted wrapper around `C1IccMap a b hab F` carrying the weighted supremum norm
`‖x‖ = max (w₁ * ‖x.toC1.toContinuousMap‖) (w₂ * ‖x.toC1.derivMap‖)` for positive weights
`w₁, w₂ > 0`. -/
@[ext]
structure WeightedC1IccMap (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a b : ℝ) (hab : a < b) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying `C1IccMap` element. -/
  toC1 : C1IccMap a b hab F

namespace WeightedC1IccMap

section Basic

variable {w₁ w₂ : ℝ} {hw₁ : 0 < w₁} {hw₂ : 0 < w₂}
  {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical constructor from `C1IccMap a b hab F` into `WeightedC1IccMap`. -/
def ofC1 (f : C1IccMap a b hab F) : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F :=
  ⟨f⟩

@[simp]
theorem toC1_ofC1 (f : C1IccMap a b hab F) :
    (ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) f).toC1 = f := by
  rw [ofC1]

@[simp]
theorem ofC1_toC1 (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) x.toC1 = x := by
  rw [ofC1]

instance instZero : Zero (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  zero := ⟨0⟩

instance instAdd : Add (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  add x y := ⟨x.toC1 + y.toC1⟩

instance instNeg : Neg (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  neg x := ⟨-x.toC1⟩

instance instSub : Sub (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  sub x y := ⟨x.toC1 - y.toC1⟩

@[simp]
theorem toC1_zero : (0 : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F).toC1 = 0 :=
  rfl

@[simp]
theorem toC1_add (x y : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    (x + y).toC1 = x.toC1 + y.toC1 :=
  rfl

@[simp]
theorem toC1_neg (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    (-x).toC1 = -x.toC1 :=
  rfl

@[simp]
theorem toC1_sub (x y : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    (x - y).toC1 = x.toC1 - y.toC1 :=
  rfl

@[simp]
theorem ofC1_zero :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (0 : C1IccMap a b hab F) = 0 := by
  rw [ofC1]
  rfl

@[simp]
theorem ofC1_add (f g : C1IccMap a b hab F) :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (f + g) =
      ofC1 f + ofC1 g := by
  rw [ofC1, ofC1, ofC1]
  rfl

@[simp]
theorem ofC1_neg (f : C1IccMap a b hab F) :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (-f) = -ofC1 f := by
  rw [ofC1, ofC1]
  rfl

@[simp]
theorem ofC1_sub (f g : C1IccMap a b hab F) :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (f - g) =
      ofC1 f - ofC1 g := by
  rw [ofC1, ofC1, ofC1]
  rfl

instance instAddCommGroup : AddCommGroup (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := WeightedC1IccMap.ext (add_assoc _ _ _)
  zero_add _ := WeightedC1IccMap.ext (zero_add _)
  add_zero _ := WeightedC1IccMap.ext (add_zero _)
  neg_add_cancel _ := WeightedC1IccMap.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := WeightedC1IccMap.ext (sub_eq_add_neg _ _)
  add_comm _ _ := WeightedC1IccMap.ext (add_comm _ _)

instance instSMul : SMul ℝ (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  smul c x := ⟨c • x.toC1⟩

@[simp]
theorem toC1_smul (c : ℝ) (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    (c • x).toC1 = c • x.toC1 :=
  rfl

@[simp]
theorem ofC1_smul (c : ℝ) (f : C1IccMap a b hab F) :
    ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (c • f) = c • ofC1 f := by
  rw [ofC1, ofC1]
  rfl

instance instModule : Module ℝ (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) where
  one_smul _ := WeightedC1IccMap.ext (one_smul _ _)
  mul_smul _ _ _ := WeightedC1IccMap.ext (mul_smul _ _ _)
  smul_zero _ := WeightedC1IccMap.ext (smul_zero _)
  smul_add _ _ _ := WeightedC1IccMap.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedC1IccMap.ext (add_smul _ _ _)
  zero_smul _ := WeightedC1IccMap.ext (zero_smul _ _)

end Basic

/-- Canonical `ℝ`-linear equivalence between `WeightedC1IccMap` and `C1IccMap`. -/
def toC1LinearEquiv (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a b : ℝ) (hab : a < b) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F ≃ₗ[ℝ] C1IccMap a b hab F where
  toFun x := x.toC1
  invFun f := ofC1 f
  left_inv x := by simp
  right_inv f := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section LinearEquiv

variable {w₁ w₂ : ℝ} {hw₁ : 0 < w₁} {hw₂ : 0 < w₂}
  {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp]
theorem toC1LinearEquiv_apply (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    toC1LinearEquiv w₁ w₂ hw₁ hw₂ a b hab F x = x.toC1 := by
  rw [toC1LinearEquiv]
  rfl

@[simp]
theorem toC1LinearEquiv_symm_apply (f : C1IccMap a b hab F) :
    (toC1LinearEquiv w₁ w₂ hw₁ hw₂ a b hab F).symm f = ofC1 f := by
  rw [toC1LinearEquiv]
  rfl

end LinearEquiv

section Normed

/-- Canonical `ℝ`-linear embedding of `WeightedC1IccMap` into the scaled product
`(Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)`. -/
def toWeightedBoundedPairLinear (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a b : ℝ) (hab : a < b) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F →ₗ[ℝ]
      (Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F) where
  toFun x :=
    (w₁ • ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F x.toC1.toContinuousMap,
      w₂ • ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F x.toC1.derivMap)
  map_add' x y := by
    ext <;> simp [smul_add]
  map_smul' c x :=
    Prod.ext (by ext t; simp [smul_smul, mul_comm]) (by ext t; simp [smul_smul, mul_comm])

/-- Injectivity of `toWeightedBoundedPairLinear`. -/
theorem toWeightedBoundedPairLinear_injective (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a b : ℝ) (hab : a < b) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Function.Injective (toWeightedBoundedPairLinear w₁ w₂ hw₁ hw₂ a b hab F) := by
  intro x y hxy
  have h1 :
      w₁ • ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F x.toC1.toContinuousMap =
        w₁ • ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F y.toC1.toContinuousMap :=
    congrArg Prod.fst hxy
  have h2 := congrArg (w₁⁻¹ • ·) h1
  rw [inv_smul_smul₀ hw₁.ne', inv_smul_smul₀ hw₁.ne'] at h2
  have htc : x.toC1.toContinuousMap = y.toC1.toContinuousMap :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F).injective h2
  exact WeightedC1IccMap.ext
    (C1IccMap.ext fun t ↦ congrArg (fun φ : C(Set.Icc a b, F) ↦ φ t) htc)

variable {w₁ w₂ : ℝ} {hw₁ : 0 < w₁} {hw₂ : 0 < w₂}
  {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normed additive commutative group structure on `WeightedC1IccMap`, induced from the scaled
product `(Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F)`. -/
instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :=
  NormedAddCommGroup.induced (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F)
    ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F))
    (toWeightedBoundedPairLinear w₁ w₂ hw₁ hw₂ a b hab F)
    (toWeightedBoundedPairLinear_injective w₁ w₂ hw₁ hw₂ a b hab F)

/-- Real normed vector space structure on `WeightedC1IccMap`. -/
instance instNormedSpace :
    NormedSpace ℝ (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :=
  NormedSpace.induced ℝ (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F)
    ((Set.Icc a b →ᵇ F) × (Set.Icc a b →ᵇ F))
    (toWeightedBoundedPairLinear w₁ w₂ hw₁ hw₂ a b hab F)

/-- Exact weighted maximum-norm formula on `WeightedC1IccMap`. -/
theorem norm_eq_max (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ‖x‖ = max (w₁ * ‖x.toC1.toContinuousMap‖) (w₂ * ‖x.toC1.derivMap‖) := by
  change ‖toWeightedBoundedPairLinear w₁ w₂ hw₁ hw₂ a b hab F x‖ = _
  rw [Prod.norm_def]
  simp [toWeightedBoundedPairLinear, norm_smul, Real.norm_of_nonneg hw₁.le,
    Real.norm_of_nonneg hw₂.le]

/-- Characterization of weighted norm bounds in terms of the two scaled supremum norms. -/
theorem norm_le_iff (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) {C : ℝ} :
    ‖x‖ ≤ C ↔ w₁ * ‖x.toC1.toContinuousMap‖ ≤ C ∧ w₂ * ‖x.toC1.derivMap‖ ≤ C := by
  rw [norm_eq_max, max_le_iff]

/-- Pointwise characterization of weighted norm bounds on `Set.Icc a b`. -/
theorem norm_le_iff_pointwise (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) {C : ℝ} :
    ‖x‖ ≤ C ↔
      (∀ t : Set.Icc a b, w₁ * ‖x.toC1 t‖ ≤ C) ∧
        (∀ t : Set.Icc a b, w₂ * ‖x.toC1.derivMap t‖ ≤ C) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩⟩
  rw [norm_le_iff, ← le_div_iff₀' hw₁, ← le_div_iff₀' hw₂,
    ContinuousMap.norm_le_of_nonempty, ContinuousMap.norm_le_of_nonempty]
  simp [le_div_iff₀' hw₁, le_div_iff₀' hw₂]

/-- Exact weighted maximum-distance formula on `WeightedC1IccMap`. -/
theorem dist_eq_max (x y : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    dist x y =
      max (w₁ * dist x.toC1.toContinuousMap y.toC1.toContinuousMap)
        (w₂ * dist x.toC1.derivMap y.toC1.derivMap) := by
  rw [dist_eq_norm, norm_eq_max, toC1_sub, C1IccMap.toContinuousMap_sub, C1IccMap.derivMap_sub,
    ← dist_eq_norm, ← dist_eq_norm]

/-- The scaled value norm is bounded by the weighted norm. -/
theorem mul_norm_toContinuousMap_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    w₁ * ‖x.toC1.toContinuousMap‖ ≤ ‖x‖ :=
  (norm_le_iff x).mp le_rfl |>.1

/-- The scaled derivative norm is bounded by the weighted norm. -/
theorem mul_norm_derivMap_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    w₂ * ‖x.toC1.derivMap‖ ≤ ‖x‖ :=
  (norm_le_iff x).mp le_rfl |>.2

/-- The uniform norm of the value map is bounded by `w₁⁻¹ * ‖x‖`. -/
theorem norm_toContinuousMap_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ‖x.toC1.toContinuousMap‖ ≤ w₁⁻¹ * ‖x‖ := by
  rw [inv_mul_eq_div, le_div_iff₀' hw₁]
  exact mul_norm_toContinuousMap_le x

/-- The uniform norm of the derivative map is bounded by `w₂⁻¹ * ‖x‖`. -/
theorem norm_derivMap_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ‖x.toC1.derivMap‖ ≤ w₂⁻¹ * ‖x‖ := by
  rw [inv_mul_eq_div, le_div_iff₀' hw₂]
  exact mul_norm_derivMap_le x

/-- Pointwise value bound `‖x.toC1 t‖ ≤ w₁⁻¹ * ‖x‖`. -/
theorem norm_eval_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) (t : Set.Icc a b) :
    ‖x.toC1 t‖ ≤ w₁⁻¹ * ‖x‖ :=
  (ContinuousMap.norm_coe_le_norm x.toC1.toContinuousMap t).trans (norm_toContinuousMap_le x)

/-- Pointwise derivative bound `‖x.toC1.derivMap t‖ ≤ w₂⁻¹ * ‖x‖`. -/
theorem norm_derivMap_eval_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) (t : Set.Icc a b) :
    ‖x.toC1.derivMap t‖ ≤ w₂⁻¹ * ‖x‖ :=
  (ContinuousMap.norm_coe_le_norm x.toC1.derivMap t).trans (norm_derivMap_le x)

/-- Upper bound on the weighted norm by the standard `C1IccMap` norm. -/
theorem norm_le_max_mul_norm_toC1 (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ‖x‖ ≤ max w₁ w₂ * ‖x.toC1‖ := by
  rw [norm_eq_max, C1IccMap.norm_eq_add, max_le_iff]
  have h01 : 0 ≤ ‖x.toC1.toContinuousMap‖ := norm_nonneg _
  have h02 : 0 ≤ ‖x.toC1.derivMap‖ := norm_nonneg _
  have hw_nonneg : 0 ≤ max w₁ w₂ := le_max_of_le_left hw₁.le
  constructor
  · calc
      w₁ * ‖x.toC1.toContinuousMap‖
          ≤ max w₁ w₂ * ‖x.toC1.toContinuousMap‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) h01
      _ ≤ max w₁ w₂ * (‖x.toC1.toContinuousMap‖ + ‖x.toC1.derivMap‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h02) hw_nonneg
  · calc
      w₂ * ‖x.toC1.derivMap‖
          ≤ max w₁ w₂ * ‖x.toC1.derivMap‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) h02
      _ ≤ max w₁ w₂ * (‖x.toC1.toContinuousMap‖ + ‖x.toC1.derivMap‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h01) hw_nonneg

/-- Upper bound on the standard `C1IccMap` norm by the weighted norm. -/
theorem norm_toC1_le (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    ‖x.toC1‖ ≤ (w₁⁻¹ + w₂⁻¹) * ‖x‖ := by
  rw [C1IccMap.norm_eq_add, add_mul]
  exact add_le_add (norm_toContinuousMap_le x) (norm_derivMap_le x)

/-- The forgetful map `toC1` is globally Lipschitz with constant `w₁⁻¹ + w₂⁻¹`. -/
theorem lipschitzWith_toC1 :
    LipschitzWith (⟨w₁⁻¹ + w₂⁻¹, by positivity⟩ : ℝ≥0)
      (fun x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F ↦ x.toC1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← toC1_sub]
  exact norm_toC1_le (x - y)

/-- The canonical lift `ofC1` is globally Lipschitz with constant `max w₁ w₂`. -/
theorem lipschitzWith_ofC1 :
    LipschitzWith (⟨max w₁ w₂, le_max_of_le_left hw₁.le⟩ : ℝ≥0)
      (ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) :
        C1IccMap a b hab F → WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← ofC1_sub]
  have h := norm_le_max_mul_norm_toC1
    (ofC1 (w₁ := w₁) (w₂ := w₂) (hw₁ := hw₁) (hw₂ := hw₂) (f - g))
  rw [toC1_ofC1] at h
  exact h

end Normed

/-- Continuous `ℝ`-linear equivalence between `WeightedC1IccMap` and `C1IccMap`. -/
def toC1ContinuousLinearEquiv (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (a b : ℝ) (hab : a < b) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F ≃L[ℝ] C1IccMap a b hab F where
  toLinearEquiv := toC1LinearEquiv w₁ w₂ hw₁ hw₂ a b hab F
  continuous_toFun := by
    change Continuous (fun x ↦ (toC1LinearEquiv w₁ w₂ hw₁ hw₂ a b hab F) x)
    simp only [toC1LinearEquiv_apply]
    exact lipschitzWith_toC1.continuous
  continuous_invFun := by
    change Continuous (fun f ↦ (toC1LinearEquiv w₁ w₂ hw₁ hw₂ a b hab F).symm f)
    simp only [toC1LinearEquiv_symm_apply]
    exact lipschitzWith_ofC1.continuous

section ContinuousLinearEquiv

variable {w₁ w₂ : ℝ} {hw₁ : 0 < w₁} {hw₂ : 0 < w₂}
  {a b : ℝ} {hab : a < b} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp]
theorem toC1ContinuousLinearEquiv_apply (x : WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) :
    toC1ContinuousLinearEquiv w₁ w₂ hw₁ hw₂ a b hab F x = x.toC1 := by
  rw [toC1ContinuousLinearEquiv]
  exact toC1LinearEquiv_apply x

@[simp]
theorem toC1ContinuousLinearEquiv_symm_apply (f : C1IccMap a b hab F) :
    (toC1ContinuousLinearEquiv w₁ w₂ hw₁ hw₂ a b hab F).symm f = ofC1 f := by
  rw [toC1ContinuousLinearEquiv]
  exact toC1LinearEquiv_symm_apply f

/-- If `F` is a real Banach space, then `WeightedC1IccMap` is a real Banach space. -/
instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (WeightedC1IccMap w₁ w₂ hw₁ hw₂ a b hab F) := by
  let e := toC1ContinuousLinearEquiv w₁ w₂ hw₁ hw₂ a b hab F
  rw [completeSpace_iff_isComplete_range e.isUniformEmbedding.isUniformInducing]
  rw [e.surjective.range_eq]
  exact isComplete_univ

end ContinuousLinearEquiv

end WeightedC1IccMap

/-! ### 3. Concrete Examples on `[0, 1]` -/

section Witnesses

/-- Constant function `1` on `[0, 1]` as an element of `C1IccMap 0 1 zero_lt_one ℝ`. -/
def unitConstOne : C1IccMap 0 1 zero_lt_one ℝ :=
  C1IccMap.const 1

@[simp]
theorem unitConstOne_apply (t : Set.Icc (0 : ℝ) 1) : unitConstOne t = 1 := by
  rw [unitConstOne, C1IccMap.const_apply]

/-- Exact norm `‖unitConstOne‖ = 1`. -/
theorem norm_unitConstOne : ‖unitConstOne‖ = 1 := by
  rw [unitConstOne, C1IccMap.norm_const, norm_one]

/-- Identity map `t ↦ t` on `[0, 1]` as an element of `C1IccMap 0 1 zero_lt_one ℝ`. -/
def unitIdentity : C1IccMap 0 1 zero_lt_one ℝ :=
  C1IccMap.mkOfInterior zero_lt_one continuousOn_id continuousOn_const
    fun _ _ ↦ hasDerivAt_id _

@[simp]
theorem unitIdentity_apply (t : Set.Icc (0 : ℝ) 1) : unitIdentity t = t.val := by
  rw [unitIdentity, C1IccMap.mkOfInterior_apply]
  rfl

/-- The derivative map of `unitIdentity` is the constant map `1`. -/
theorem derivMap_unitIdentity :
    unitIdentity.derivMap = ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1 := by
  rw [unitIdentity]
  ext t
  rw [C1IccMap.derivMap_mkOfInterior_apply, ContinuousMap.const_apply]

private lemma norm_unitIdentity_toContinuousMap : ‖unitIdentity.toContinuousMap‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_of_nonempty]
    intro t
    change |t.val| ≤ 1
    rw [abs_of_nonneg t.property.1]
    exact t.property.2
  · exact (ContinuousMap.norm_coe_le_norm unitIdentity.toContinuousMap
      ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩).trans' (by simp [unitIdentity_apply])

private lemma norm_unitIdentity_derivMap : ‖unitIdentity.derivMap‖ = 1 := by
  rw [derivMap_unitIdentity]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_of_nonempty]
    intro _
    norm_num
  · exact (ContinuousMap.norm_coe_le_norm (ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).trans' (by norm_num)

/-- Exact norm `‖unitIdentity‖ = 2` in `C1IccMap 0 1 zero_lt_one ℝ`. -/
theorem norm_unitIdentity : ‖unitIdentity‖ = 2 := by
  rw [C1IccMap.norm_eq_add, norm_unitIdentity_toContinuousMap, norm_unitIdentity_derivMap]
  norm_num

/-- Concrete weighted example on `[0, 1]` with weights `w₁ = 2`, `w₂ = 3`. -/
def weightedUnitIdentity :
    WeightedC1IccMap 2 3 (by norm_num) (by norm_num) 0 1 zero_lt_one ℝ :=
  WeightedC1IccMap.ofC1 unitIdentity

/-- Exact weighted norm `‖weightedUnitIdentity‖ = 3` (`max (2 * 1) (3 * 1) = 3`). -/
theorem norm_weightedUnitIdentity : ‖weightedUnitIdentity‖ = 3 := by
  rw [WeightedC1IccMap.norm_eq_max, weightedUnitIdentity, WeightedC1IccMap.toC1_ofC1,
    norm_unitIdentity_toContinuousMap, norm_unitIdentity_derivMap]
  norm_num

/-- The continuous function `t ↦ |t - 1 / 2|` on `[0, 1]` is not differentiable at `1 / 2` and
therefore cannot be lifted to `C1IccMap 0 1 zero_lt_one ℝ`. -/
theorem not_exists_c1IccMap_abs_sub_half :
    ¬ ∃ f : C1IccMap 0 1 zero_lt_one ℝ, ∀ t : Set.Icc (0 : ℝ) 1, f t = |t.val - 1 / 2| := by
  rintro ⟨f, hf⟩
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hdiff_ext : DifferentiableAt ℝ f.extend (1 / 2) :=
    (f.hasDerivAt_extend hx).differentiableAt
  have heq : f.extend =ᶠ[𝓝 (1 / 2 : ℝ)] fun s : ℝ ↦ |s - 1 / 2| := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    rw [f.extend_of_mem (Set.Ioo_subset_Icc_self hs), hf ⟨s, Set.Ioo_subset_Icc_self hs⟩]
  have hdiff_sub : DifferentiableAt ℝ (fun s : ℝ ↦ |s - 1 / 2|) (1 / 2) :=
    hdiff_ext.congr_of_eventuallyEq heq.symm
  have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hadd : DifferentiableAt ℝ (fun s : ℝ ↦ s + 1 / 2) (0 : ℝ) :=
      (differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).add_const (1 / 2 : ℝ)
    have hsub' : DifferentiableAt ℝ (fun s : ℝ ↦ |s - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
      simpa using hdiff_sub
    have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ |(s + 1 / 2) - 1 / 2|) (0 : ℝ) := by
      simpa only [Function.comp_def] using hsub'.comp (0 : ℝ) hadd
    simpa [add_sub_cancel_right] using hcomp
  exact not_differentiableAt_abs_zero hdiff_abs

end Witnesses

end Calculus
