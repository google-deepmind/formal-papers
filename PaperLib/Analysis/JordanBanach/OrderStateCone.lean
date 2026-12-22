/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Jordan.JBOrderCone
public import PaperLib.Analysis.JordanBanach.Subalgebras
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Order-Unit Norm, Homomorphism Contractivity, and Pure States on JB-Algebras

This module develops the Hanche-Olsen and Størmer Chapter 3 order, homomorphism, and state-space
foundations on the unital `JBAlgebra` hierarchy (`PaperLib.Algebra.Jordan.JBAlgebra`):

1. **Square cone and unconditional norm characterization (`IsPos`)**: the intrinsic algebraic
   square cone `IsPos a ↔ ∃ x, a = x * x` on any `[JBAlgebra A]` (including `Subsingleton A`),
   proper closed convex cone laws, quadratic operator invariance `isPos_quadOp`, unconditional
   norm-ball characterization `isPos_iff_norm_smul_sub_le`, and the exact order-unit norm formula
   `norm_eq_sInf_orderUnitRadiusSet`.
2. **Automatic positivity, contractivity, CFC intertwining, and isometry criterion for unital
   Jordan homomorphisms**: every `Φ : A →ⱼ[ℝ] B` between unital JB-algebras preserves `IsPos`,
   satisfies `‖Φ a‖ ≤ ‖a‖` (`norm_map_le`) without any continuity assumption, intertwines
   `CommJordan.jbCfc` for all continuous `f : ℝ → ℝ` (`map_jbCfc`), and is an isometry if and
   only if it is injective (`isometry_iff_injective`, `isometry_cstarSelfAdjoint_iff_injective`).
3. **JB states, Kadison–Schwarz inequality, and Krein–Milman pure-state separation**: strong-dual
   states `IsJBState` and the weak-* compact convex state space `jbStateSpace A`, norm-one state
   characterization, Cauchy–Schwarz and Kadison–Schwarz inequalities, Hahn–Banach norm attainment,
   and Krein–Milman pure-state norm attainment, order detection, and point separation.
4. **Concrete Pauli quantum state producers and sharpness witnesses**: closed `0`-binder vector
   states `pauliSpinUpState`, `pauliSpinDownState`, and `pauliSpinPlusState` on the $2 \times 2$
   self-adjoint operator JB-algebra witnessing non-multiplicativity (strict Kadison–Schwarz) and
   hypothesis sharpness.

## Main declarations

* `JBAlgebra.OrderStateCone.IsPos`, `JBAlgebra.OrderStateCone.isPos_iff_norm_smul_sub_le`,
  `JBAlgebra.OrderStateCone.orderUnitRadiusSet`,
  `JBAlgebra.OrderStateCone.norm_eq_sInf_orderUnitRadiusSet`
* `JBAlgebra.OrderStateCone.IsPos.map`, `JBAlgebra.OrderStateCone.norm_map_le`,
  `JBAlgebra.OrderStateCone.toCLM`, `JBAlgebra.OrderStateCone.map_jbCfc`,
  `JBAlgebra.OrderStateCone.isometry_iff_injective`,
  `JBAlgebra.OrderStateCone.isometry_cstarSelfAdjoint_iff_injective`
* `JBAlgebra.OrderStateCone.IsJBState`, `JBAlgebra.OrderStateCone.jbStateSpace`,
  `JBAlgebra.OrderStateCone.isCompact_jbStateSpace`,
  `JBAlgebra.OrderStateCone.exists_mem_extremePoints_jbStateSpace_abs_eq_norm`,
  `JBAlgebra.OrderStateCone.norm_eq_sSup_extremePoints_jbStateSpace`,
  `JBAlgebra.OrderStateCone.isPos_iff_forall_extremePoints_nonneg`,
  `JBAlgebra.OrderStateCone.eq_of_forall_extremePoints_eq`
* `JBAlgebra.OrderStateCone.pauliElemX`, `JBAlgebra.OrderStateCone.pauliElemZ`,
  `JBAlgebra.OrderStateCone.pauliSpinUpState`, `JBAlgebra.OrderStateCone.pauliSpinDownState`,
  `JBAlgebra.OrderStateCone.pauliSpinPlusState`,
  `JBAlgebra.OrderStateCone.strict_kadison_schwarz_pauliSpinUpState`,
  `JBAlgebra.OrderStateCone.exists_linear_injective_not_isometry`
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib (NormSymAlg)
open scoped JordanAlgHom Polynomial

namespace JBAlgebra.OrderStateCone

/-! ### 1. Square Cone and Unconditional Norm Characterization -/

section SquareCone

/-- An element `a` of a unital JB-algebra `A` lies in the positive cone (`IsPos a`) if it is a
Jordan square `a = x * x` for some `x : A`. -/
def IsPos {A : Type*} [JBAlgebra A] (a : A) : Prop :=
  ∃ x : A, a = x * x

/-- Definitional unfolding of `JBAlgebra.OrderStateCone.IsPos`. -/
@[scoped simp]
theorem isPos_iff {A : Type*} [JBAlgebra A] {a : A} :
    IsPos a ↔ ∃ x : A, a = x * x :=
  Iff.rfl

/-- Zero lies in the positive cone of any unital JB-algebra. -/
theorem isPos_zero (A : Type*) [JBAlgebra A] : IsPos (0 : A) :=
  ⟨0, (zero_mul 0).symm⟩

/-- The multiplicative identity `1` lies in the positive cone of any unital JB-algebra. -/
theorem isPos_one (A : Type*) [JBAlgebra A] : IsPos (1 : A) :=
  ⟨1, (one_mul 1).symm⟩

/-- Every Jordan square `x * x` lies in the positive cone. -/
theorem isPos_mul_self {A : Type*} [JBAlgebra A] (x : A) : IsPos (x * x) :=
  ⟨x, rfl⟩

/-- Nonnegative real scalar multiples preserve `IsPos`. -/
theorem isPos_smul {A : Type*} [JBAlgebra A] {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : IsPos a) :
    IsPos (c • a) := by
  obtain ⟨x, rfl⟩ := ha
  refine ⟨Real.sqrt c • x, ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hc]

/-- Equivalence between `IsPos` and `CommJordan.IsJBPositive` on any nontrivial JB-algebra. -/
theorem isPos_iff_isJBPositive {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) :
    IsPos a ↔ CommJordan.IsJBPositive a :=
  (CommJordan.isJBPositive_iff_exists_sq a).symm

/-- Spectral characterization `IsPos a ↔ CommJordan.jbSpectrum a ⊆ Set.Ici 0` when
`[Nontrivial A]`. -/
theorem isPos_iff_jbSpectrum_subset_Ici {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) :
    IsPos a ↔ CommJordan.jbSpectrum a ⊆ Set.Ici 0 :=
  (isPos_iff_isJBPositive a).trans (CommJordan.isJBPositive_iff_jbSpectrum_subset_Ici a)

/-- Convex-cone additivity: if `IsPos a` and `IsPos b`, then `IsPos (a + b)`. -/
theorem isPos_add {A : Type*} [JBAlgebra A] {a b : A} (ha : IsPos a) (hb : IsPos b) :
    IsPos (a + b) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [isPos_iff_isJBPositive] at ha hb ⊢
    exact CommJordan.isJBPositive_add ha hb

/-- Pointedness (antisymmetry) of `IsPos`: if `IsPos a` and `IsPos (-a)`, then `a = 0`. -/
theorem isPos_antisymm {A : Type*} [JBAlgebra A] {a : A} (ha : IsPos a) (hna : IsPos (-a)) :
    a = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Subsingleton.elim a 0
  · rw [isPos_iff_isJBPositive] at ha hna
    exact CommJordan.isJBPositive_antisymm ha hna

/-- Invariance of `IsPos` under McCrimmon's quadratic operator `CommJordan.quadOp ℝ x`. -/
theorem isPos_quadOp {A : Type*} [JBAlgebra A] (x : A) {a : A} (ha : IsPos a) :
    IsPos (CommJordan.quadOp ℝ x a) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [isPos_iff_isJBPositive] at ha ⊢
    exact CommJordan.quadOp_nonneg x ha

private lemma norm_smul_one_sub_eq_sup {A : Type*} [JBAlgebra A] [Nontrivial A]
    (a : A) (c : ℝ) :
    ‖c • (1 : A) - a‖ =
      ‖(⟨fun t : CommJordan.jbSpectrum a ↦ c - t.val,
          continuous_const.sub continuous_subtypeVal⟩ :
        C(CommJordan.jbSpectrum a, ℝ))‖ := by
  let g : C(CommJordan.jbSpectrum a, ℝ) :=
    ⟨fun t ↦ c - t.val, continuous_const.sub continuous_subtypeVal⟩
  have hg : g = c • 1 - ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext t
    simp [g]
  have heq : c • (1 : A) - a = CommJordan.jbCfcHom a g := by
    rw [hg, map_sub, map_smul, CommJordan.jbCfcHom_one, CommJordan.jbCfcHom_id]
  rw [heq, LinearIsometry.norm_map]

/-- Unconditional norm-ball characterization of positivity in any unital JB-algebra:
`IsPos a ↔ ‖‖a‖ • (1 : A) - a‖ ≤ ‖a‖`. -/
theorem isPos_iff_norm_smul_sub_le {A : Type*} [JBAlgebra A] (a : A) :
    IsPos a ↔ ‖‖a‖ • (1 : A) - a‖ ≤ ‖a‖ := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    rw [Subsingleton.elim (‖a‖ • (1 : A) - a) a]
  · rw [isPos_iff_jbSpectrum_subset_Ici, norm_smul_one_sub_eq_sup,
      ContinuousMap.norm_le _ (norm_nonneg a)]
    refine ⟨fun h t ↦ ?_, fun h r hr ↦ ?_⟩
    · have ht0 : 0 ≤ t.val := h t.property
      have htle : t.val ≤ ‖a‖ :=
          (le_abs_self t.val).trans (CommJordan.mem_jbSpectrum_norm_le a t.property)
      change |‖a‖ - t.val| ≤ ‖a‖
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle := h ⟨r, hr⟩
      change |‖a‖ - r| ≤ ‖a‖ at hle
      have hsub : ‖a‖ - r ≤ |‖a‖ - r| := le_abs_self _
      change (0 : ℝ) ≤ r
      linarith

/-- The positive cone `{a : A | IsPos a}` is norm-closed in every unital JB-algebra. -/
theorem isClosed_setOf_isPos (A : Type*) [JBAlgebra A] :
    IsClosed {a : A | IsPos a} := by
  have heq : {a : A | IsPos a} = {a : A | ‖‖a‖ • (1 : A) - a‖ ≤ ‖a‖} := by
    ext a
    exact isPos_iff_norm_smul_sub_le a
  rw [heq]
  exact isClosed_le
    (continuous_norm.comp ((continuous_norm.smul continuous_const).sub continuous_id))
    continuous_norm

/-- Generalized ball criterion for positivity: if `0 ≤ r` and `‖r • (1 : A) - a‖ ≤ r`, then
`IsPos a`. -/
theorem isPos_of_norm_sub_le {A : Type*} [JBAlgebra A] {a : A} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖r • (1 : A) - a‖ ≤ r) : IsPos a := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [isPos_iff_jbSpectrum_subset_Ici]
    rw [norm_smul_one_sub_eq_sup, ContinuousMap.norm_le _ hr] at h
    intro t ht
    have ht_le := h ⟨t, ht⟩
    change |r - t| ≤ r at ht_le
    have hsub : r - t ≤ |r - t| := le_abs_self _
    change (0 : ℝ) ≤ t
    linarith

end SquareCone

/-! ### 2. Order-Unit Sandwich and Exact Order-Unit Norm Formula -/

section OrderUnitNorm

/-- For every `a : A` in a unital JB-algebra, `‖a‖ • 1 - a` is positive. -/
theorem isPos_norm_smul_one_sub {A : Type*} [JBAlgebra A] (a : A) :
    IsPos (‖a‖ • (1 : A) - a) := by
  refine isPos_of_norm_sub_le (norm_nonneg a) ?_
  rw [sub_sub_cancel]

/-- For every `a : A` in a unital JB-algebra, `‖a‖ • 1 + a` is positive. -/
theorem isPos_norm_smul_one_add {A : Type*} [JBAlgebra A] (a : A) :
    IsPos (‖a‖ • (1 : A) + a) := by
  have h := isPos_norm_smul_one_sub (-a)
  simpa only [norm_neg, sub_neg_eq_add] using h

/-- If `a` is positive and `r • 1 - a` is positive with `0 ≤ r`, then `‖a‖ ≤ r`. -/
theorem norm_le_of_isPos_of_isPos_smul_one_sub {A : Type*} [JBAlgebra A] {a : A} {r : ℝ}
    (hr : 0 ≤ r) (ha : IsPos a) (hra : IsPos (r • (1 : A) - a)) : ‖a‖ ≤ r := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, hy⟩ := hra
  have hsum : x * x + y * y = r • (1 : A) := by
    rw [← hy]
    abel
  have hsq : ‖x‖ ^ 2 ≤ r := by
    calc
      ‖x‖ ^ 2 = ‖x * x‖ := (JBAlgebra.norm_mul_self x).symm
      _ ≤ ‖x * x + y * y‖ := JBAlgebra.norm_mul_self_le_add x y
      _ = ‖r • (1 : A)‖ := by rw [hsum]
      _ = r * ‖(1 : A)‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left JBAlgebra.norm_one_le hr
      _ = r := mul_one r
  rwa [JBAlgebra.norm_mul_self]

/-- Norm monotonicity on the positive cone: if `IsPos a` and `IsPos (b - a)`, then `‖a‖ ≤ ‖b‖`. -/
theorem norm_le_of_isPos_of_isPos_sub {A : Type*} [JBAlgebra A] {a b : A}
    (ha : IsPos a) (hab : IsPos (b - a)) : ‖a‖ ≤ ‖b‖ := by
  have hrb : IsPos (‖b‖ • (1 : A) - a) := by
    have heq : ‖b‖ • (1 : A) - a = (‖b‖ • (1 : A) - b) + (b - a) := by abel
    rw [heq]
    exact isPos_add (isPos_norm_smul_one_sub b) hab
  exact norm_le_of_isPos_of_isPos_smul_one_sub (norm_nonneg b) ha hrb

/-- Converse order-unit sandwich bound: if `IsPos (r • 1 - a)` and `IsPos (r • 1 + a)`, then
`0 ≤ r` (when `[Nontrivial A]`) and `‖a‖ ≤ r` (assuming `0 ≤ r` unconditionally). -/
theorem norm_le_of_isPos_sub_of_isPos_add {A : Type*} [JBAlgebra A] {a : A} {r : ℝ}
    (hr : 0 ≤ r) (hsub : IsPos (r • (1 : A) - a)) (hadd : IsPos (r • (1 : A) + a)) :
    ‖a‖ ≤ r := by
  rcases subsingleton_or_nontrivial A with hsubA | hnt
  · rw [Subsingleton.elim a 0, norm_zero]
    exact hr
  · by_contra hlt_not
    have hgt : r < ‖a‖ := lt_of_not_ge hlt_not
    let f : C(CommJordan.jbSpectrum a, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hf_norm : ‖f‖ = ‖a‖ := by
      have hid := CommJordan.jbCfcHom_id a
      calc
        ‖f‖ = ‖CommJordan.jbCfcHom a f‖ := (LinearIsometry.norm_map _ f).symm
        _ = ‖a‖ := congrArg norm hid
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp f.continuous).continuousOn
    have ht₀_abs : |t₀.val| = ‖a‖ := by
      refine le_antisymm (CommJordan.mem_jbSpectrum_norm_le a t₀.property) ?_
      rw [← hf_norm]
      exact ContinuousMap.norm_le _ (abs_nonneg t₀.val) |>.mpr fun s ↦ ht₀_max (Set.mem_univ s)
    have hsp_sub : CommJordan.jbSpectrum (r • (1 : A) - a) =
        (fun x : ℝ ↦ r - x) '' CommJordan.jbSpectrum a := by
      have heq : r • (1 : A) - a = CommJordan.jbCfc a (fun x : ℝ ↦ r - x) := by
        have hm := CommJordan.jbCfc_smul a (-1 : ℝ) (f := id) continuousOn_id
        have hc := CommJordan.jbCfc_smul a r (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
        have hc1 : (fun _ : ℝ ↦ r * (1 : ℝ)) = (fun _ : ℝ ↦ r) := by
          ext x
          ring
        have hm_cont : ContinuousOn (fun x : ℝ ↦ (-1 : ℝ) * id x) (CommJordan.jbSpectrum a) :=
          continuousOn_const.mul continuousOn_id
        have hadd_cfc := CommJordan.jbCfc_add a (continuousOn_const (c := r)) hm_cont
        rw [CommJordan.jbCfc_one, hc1] at hc
        rw [CommJordan.jbCfc_id] at hm
        have hfn : (fun x : ℝ ↦ r - x) = (fun x : ℝ ↦ r + (-1 : ℝ) * id x) := by
          ext x
          change r - x = r + (-1 : ℝ) * x
          ring
        rw [hfn, hadd_cfc, hc, hm, neg_one_smul, ← sub_eq_add_neg]
      rw [heq]
      exact CommJordan.jbSpectrum_jbCfc a (continuousOn_const.sub continuousOn_id)
    have hsp_add : CommJordan.jbSpectrum (r • (1 : A) + a) =
        (fun x : ℝ ↦ r + x) '' CommJordan.jbSpectrum a := by
      have heq : r • (1 : A) + a = CommJordan.jbCfc a (fun x : ℝ ↦ r + x) := by
        have hc := CommJordan.jbCfc_smul a r (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
        have hc1 : (fun _ : ℝ ↦ r * (1 : ℝ)) = (fun _ : ℝ ↦ r) := by
          ext x
          ring
        have hadd_cfc := CommJordan.jbCfc_add a (continuousOn_const (c := r)) continuousOn_id
        have hfn : (fun x : ℝ ↦ r + x) = (fun x : ℝ ↦ r + id x) := rfl
        rw [CommJordan.jbCfc_one, hc1] at hc
        rw [hfn, hadd_cfc, hc, CommJordan.jbCfc_id]
      rw [heq]
      exact CommJordan.jbSpectrum_jbCfc a (continuousOn_const.add continuousOn_id)
    have hge1 : 0 ≤ r - t₀.val := by
      have hsp := (isPos_iff_jbSpectrum_subset_Ici _).mp hsub
      rw [hsp_sub] at hsp
      exact hsp ⟨t₀.val, t₀.property, rfl⟩
    have hge2 : 0 ≤ r + t₀.val := by
      have hsp := (isPos_iff_jbSpectrum_subset_Ici _).mp hadd
      rw [hsp_add] at hsp
      exact hsp ⟨t₀.val, t₀.property, rfl⟩
    have habs_le : |t₀.val| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- The set of nonnegative order-unit radii bounding `a : A`:
`{r : ℝ | 0 ≤ r ∧ IsPos (r • 1 - a) ∧ IsPos (r • 1 + a)}`. -/
def orderUnitRadiusSet {A : Type*} [JBAlgebra A] (a : A) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ IsPos (r • (1 : A) - a) ∧ IsPos (r • (1 : A) + a)}

/-- Membership characterization for `orderUnitRadiusSet`. -/
@[scoped simp]
theorem mem_orderUnitRadiusSet_iff {A : Type*} [JBAlgebra A] {a : A} {r : ℝ} :
    r ∈ orderUnitRadiusSet a ↔
      0 ≤ r ∧ IsPos (r • (1 : A) - a) ∧ IsPos (r • (1 : A) + a) :=
  Iff.rfl

/-- The norm `‖a‖` belongs to `orderUnitRadiusSet a`. -/
theorem norm_mem_orderUnitRadiusSet {A : Type*} [JBAlgebra A] (a : A) :
    ‖a‖ ∈ orderUnitRadiusSet a :=
  ⟨norm_nonneg a, isPos_norm_smul_one_sub a, isPos_norm_smul_one_add a⟩

/-- `orderUnitRadiusSet a` is always nonempty. -/
theorem orderUnitRadiusSet_nonempty {A : Type*} [JBAlgebra A] (a : A) :
    (orderUnitRadiusSet a).Nonempty :=
  ⟨‖a‖, norm_mem_orderUnitRadiusSet a⟩

/-- `orderUnitRadiusSet a` is bounded below by `‖a‖`. -/
theorem bddBelow_orderUnitRadiusSet {A : Type*} [JBAlgebra A] (a : A) :
    BddBelow (orderUnitRadiusSet a) :=
  ⟨‖a‖, fun _ hr ↦ norm_le_of_isPos_sub_of_isPos_add hr.1 hr.2.1 hr.2.2⟩

/-- **Order-unit norm theorem (Hanche-Olsen and Størmer, Proposition 3.1.6 / 3.3.10):** in any
unital JB-algebra `A`, the norm of `a` equals `sInf (orderUnitRadiusSet a)`. -/
theorem norm_eq_sInf_orderUnitRadiusSet {A : Type*} [JBAlgebra A] (a : A) :
    ‖a‖ = sInf (orderUnitRadiusSet a) :=
  le_antisymm
    (le_csInf (orderUnitRadiusSet_nonempty a)
      fun _ hr ↦ norm_le_of_isPos_sub_of_isPos_add hr.1 hr.2.1 hr.2.2)
    (csInf_le (bddBelow_orderUnitRadiusSet a) (norm_mem_orderUnitRadiusSet a))

end OrderUnitNorm

/-! ### 3. Unital Jordan Homomorphisms: Automatic Contractivity, CFC, and Isometry Criterion -/

section Homomorphisms

/-- Every unital Jordan homomorphism preserves the positive cone `IsPos` without requiring any
continuity hypothesis. -/
theorem IsPos.map {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) {a : A}
    (ha : IsPos a) : IsPos (Φ a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨Φ x, map_mul Φ x x⟩

/-- **Automatic contractivity of unital Jordan homomorphisms (Hanche-Olsen and Størmer,
Lemma 3.4.2):** every unital Jordan homomorphism `Φ : A →ⱼ[ℝ] B` between unital JB-algebras
satisfies `‖Φ a‖ ≤ ‖a‖` for all `a : A`. -/
theorem norm_map_le {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) (a : A) :
    ‖Φ a‖ ≤ ‖a‖ := by
  have hsub : IsPos (‖a‖ • (1 : B) - Φ a) := by
    have h1 := (isPos_norm_smul_one_sub a).map Φ
    simpa only [map_sub, map_smul, map_one] using h1
  have hadd : IsPos (‖a‖ • (1 : B) + Φ a) := by
    have h2 := (isPos_norm_smul_one_add a).map Φ
    simpa only [map_add, map_smul, map_one] using h2
  exact norm_le_of_isPos_sub_of_isPos_add (norm_nonneg a) hsub hadd

/-- Every unital Jordan homomorphism between unital JB-algebras is `1`-Lipschitz
(`dist`-contractive). -/
theorem dist_map_le {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) (x y : A) :
    dist (Φ x) (Φ y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_map_le Φ (x - y)

/-- Every unital Jordan homomorphism between unital JB-algebras is automatically continuous. -/
theorem continuous_jordanAlgHom {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) :
    Continuous Φ :=
  (LipschitzWith.mk_one (dist_map_le Φ)).continuous

/-- Canonical bundling of a unital Jordan homomorphism `Φ : A →ⱼ[ℝ] B` between JB-algebras as a
continuous `ℝ`-linear map `A →L[ℝ] B`. -/
def toCLM {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) : A →L[ℝ] B :=
  Φ.toLinearMap.mkContinuous 1 fun a ↦ by
    simpa only [JordanAlgHom.toLinearMap_apply, one_mul] using norm_map_le Φ a

/-- Pointwise evaluation of `toCLM Φ`. -/
@[scoped simp]
theorem toCLM_apply {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) (a : A) :
    toCLM Φ a = Φ a :=
  rfl

/-- Operator norm bound `‖toCLM Φ‖ ≤ 1`. -/
theorem norm_toCLM_le_one {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) :
    ‖toCLM Φ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- When the codomain JB-algebra `B` is nontrivial, `‖toCLM Φ‖ = 1`. -/
theorem norm_toCLM_eq_one {A B : Type*} [JBAlgebra A] [JBAlgebra B] [Nontrivial B]
    (Φ : A →ⱼ[ℝ] B) : ‖toCLM Φ‖ = 1 := by
  refine le_antisymm (norm_toCLM_le_one Φ) ?_
  have hntA : Nontrivial A := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hB : Φ 1 = Φ 0 := congrArg Φ h10
    rw [map_one, map_zero] at hB
    exact one_ne_zero hB
  have hle := (toCLM Φ).le_opNorm 1
  simpa only [toCLM_apply, map_one, JBAlgebra.norm_one, mul_one] using hle

private lemma jbCfc_eval_poly {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) (p : ℝ[X]) :
    CommJordan.jbCfc a (fun t : ℝ ↦ p.eval t) =
      (Polynomial.aeval (CommJordan.SingleGenSubalgebra.gen ℝ a) p).val := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hp : ContinuousOn (fun t : ℝ ↦ p.eval t) (CommJordan.jbSpectrum a) :=
      p.continuous.continuousOn
    have hq : ContinuousOn (fun t : ℝ ↦ q.eval t) (CommJordan.jbSpectrum a) :=
      q.continuous.continuousOn
    have hfn : (fun t : ℝ ↦ (p + q).eval t) = (fun t : ℝ ↦ p.eval t + q.eval t) := by
      ext t
      exact Polynomial.eval_add
    rw [hfn, CommJordan.jbCfc_add a hp hq, ihp, ihq, map_add,
      CommJordan.SingleGenSubalgebra.val_add]
  | monomial n c =>
    have hpow : ∀ k : ℕ,
        CommJordan.jbCfc a (fun t : ℝ ↦ t ^ k) = unitalMulPow a k := by
      intro k
      induction k with
      | zero =>
        simpa only [pow_zero, unitalMulPow_zero] using CommJordan.jbCfc_one a
      | succ k ih =>
        have hk : ContinuousOn (fun t : ℝ ↦ t ^ k) (CommJordan.jbSpectrum a) :=
          (continuous_pow k).continuousOn
        have hfn : (fun t : ℝ ↦ t ^ (k + 1)) = (fun t : ℝ ↦ t ^ k * id t) := by
          ext t
          exact pow_succ t k
        rw [hfn, CommJordan.jbCfc_mul a hk continuousOn_id, ih, CommJordan.jbCfc_id,
          PaperLib.JordanBanach.unitalMulPow_add a k 1, unitalMulPow_one]
    have hfn : (fun t : ℝ ↦ (Polynomial.monomial n c).eval t) = (fun t : ℝ ↦ c * t ^ n) := by
      ext t
      exact Polynomial.eval_monomial
    rw [hfn, CommJordan.jbCfc_smul a c (continuous_pow n).continuousOn, hpow n,
      Polynomial.aeval_monomial, ← Algebra.smul_def, CommJordan.SingleGenSubalgebra.val_smul,
      CommJordan.SingleGenSubalgebra.val_pow, CommJordan.SingleGenSubalgebra.val_gen]

private lemma map_aeval_singleGen {A B : Type*} [JBAlgebra A] [JBAlgebra B]
    (Φ : A →ⱼ[ℝ] B) (a : A) (p : ℝ[X]) :
    Φ ((Polynomial.aeval (CommJordan.SingleGenSubalgebra.gen ℝ a) p).val) =
      (Polynomial.aeval (CommJordan.SingleGenSubalgebra.gen ℝ (Φ a)) p).val := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, CommJordan.SingleGenSubalgebra.val_add, map_add, ihp, ihq,
      ← CommJordan.SingleGenSubalgebra.val_add, ← map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, CommJordan.SingleGenSubalgebra.val_smul,
      CommJordan.SingleGenSubalgebra.val_pow, CommJordan.SingleGenSubalgebra.val_gen,
      map_smul, JordanAlgHom.map_unitalMulPow, Polynomial.aeval_monomial, ← Algebra.smul_def,
      CommJordan.SingleGenSubalgebra.val_smul, CommJordan.SingleGenSubalgebra.val_pow,
      CommJordan.SingleGenSubalgebra.val_gen]

private lemma norm_jbCfc_sub_le_of_forall {A : Type*} [JBAlgebra A] [Nontrivial A]
    (a : A) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ CommJordan.jbSpectrum a, |f t - g t| ≤ ε) :
    ‖CommJordan.jbCfc a f - CommJordan.jbCfc a g‖ ≤ ε := by
  rw [CommJordan.jbCfc_apply_of_continuousOn a hf.continuousOn,
    CommJordan.jbCfc_apply_of_continuousOn a hg.continuousOn, ← map_sub,
    LinearIsometry.norm_map, ContinuousMap.norm_le _ hε]
  intro t
  exact hbound t.val t.property

/-- **CFC intertwining theorem (Hanche-Olsen and Størmer, Proposition 3.2.5):** for any unital
Jordan homomorphism `Φ : A →ⱼ[ℝ] B` between nontrivial unital JB-algebras and any globally
continuous function `f : ℝ → ℝ`, `Φ (CommJordan.jbCfc a f) = CommJordan.jbCfc (Φ a) f`. -/
theorem map_jbCfc {A B : Type*} [JBAlgebra A] [JBAlgebra B] [Nontrivial A] [Nontrivial B]
    (Φ : A →ⱼ[ℝ] B) (a : A) {f : ℝ → ℝ} (hf : Continuous f) :
    Φ (CommJordan.jbCfc a f) = CommJordan.jbCfc (Φ a) f := by
  apply eq_of_sub_eq_zero
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let R : ℝ := ‖a‖ + 1
  have hR : -R ≤ R := by
    dsimp only [R]
    linarith [norm_nonneg a]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn (ε / 2)
    (half_pos hε)
  have hspA : ∀ t ∈ CommJordan.jbSpectrum a, t ∈ Set.Icc (-R) R := fun t ht ↦ by
    have habs := CommJordan.mem_jbSpectrum_norm_le a ht
    have hRle : ‖a‖ ≤ R := by
      dsimp only [R]
      linarith
    exact abs_le.mp (habs.trans hRle)
  have hspB : ∀ t ∈ CommJordan.jbSpectrum (Φ a), t ∈ Set.Icc (-R) R := fun t ht ↦ by
    have habs := (CommJordan.mem_jbSpectrum_norm_le (Φ a) ht).trans (norm_map_le Φ a)
    have hRle : ‖a‖ ≤ R := by
      dsimp only [R]
      linarith
    exact abs_le.mp (habs.trans hRle)
  have hpoly : Φ (CommJordan.jbCfc a (fun t ↦ p.eval t)) =
      CommJordan.jbCfc (Φ a) (fun t ↦ p.eval t) := by
    rw [jbCfc_eval_poly a p, jbCfc_eval_poly (Φ a) p, map_aeval_singleGen Φ a p]
  have hA : ‖CommJordan.jbCfc a f - CommJordan.jbCfc a (fun t ↦ p.eval t)‖ ≤ ε / 2 :=
    norm_jbCfc_sub_le_of_forall a hf p.continuous (half_pos hε).le fun t ht ↦ by
      rw [abs_sub_comm]
      exact (hp t (hspA t ht)).le
  have hB : ‖CommJordan.jbCfc (Φ a) (fun t ↦ p.eval t) - CommJordan.jbCfc (Φ a) f‖ ≤ ε / 2 :=
    norm_jbCfc_sub_le_of_forall (Φ a) p.continuous hf (half_pos hε).le fun t ht ↦
      (hp t (hspB t ht)).le
  have hsplit : Φ (CommJordan.jbCfc a f) - CommJordan.jbCfc (Φ a) f =
      Φ (CommJordan.jbCfc a f - CommJordan.jbCfc a (fun t ↦ p.eval t)) +
        (CommJordan.jbCfc (Φ a) (fun t ↦ p.eval t) - CommJordan.jbCfc (Φ a) f) := by
    rw [map_sub, hpoly]
    abel
  calc
    ‖Φ (CommJordan.jbCfc a f) - CommJordan.jbCfc (Φ a) f‖
        ≤ ‖Φ (CommJordan.jbCfc a f - CommJordan.jbCfc a (fun t ↦ p.eval t))‖ +
            ‖CommJordan.jbCfc (Φ a) (fun t ↦ p.eval t) - CommJordan.jbCfc (Φ a) f‖ := by
          rw [hsplit]
          exact norm_add_le _ _
    _ ≤ ‖CommJordan.jbCfc a f - CommJordan.jbCfc a (fun t ↦ p.eval t)‖ +
          ‖CommJordan.jbCfc (Φ a) (fun t ↦ p.eval t) - CommJordan.jbCfc (Φ a) f‖ :=
        add_le_add (norm_map_le Φ _) le_rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add hA hB
    _ = ε := add_halves ε

/-- Spectral inclusion `CommJordan.jbSpectrum (Φ a) ⊆ CommJordan.jbSpectrum a` under any unital
Jordan homomorphism between nontrivial JB-algebras. -/
theorem jbSpectrum_map_subset {A B : Type*} [JBAlgebra A] [JBAlgebra B]
    [Nontrivial A] [Nontrivial B] (Φ : A →ⱼ[ℝ] B) (a : A) :
    CommJordan.jbSpectrum (Φ a) ⊆ CommJordan.jbSpectrum a := by
  intro r hr
  by_contra hnot
  have hclosed : IsClosed (CommJordan.jbSpectrum a) :=
    (CommJordan.isCompact_jbSpectrum a).isClosed
  obtain ⟨δ, hδ_pos, hball_disj⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl r hnot
  let f : ℝ → ℝ := fun t ↦ max 0 (δ - |t - r|)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_id.sub
      continuous_const)))
  have hf_zero_on_A : ∀ t ∈ CommJordan.jbSpectrum a, f t = 0 := by
    intro t ht
    have hnot_ball : t ∉ Metric.ball r δ := fun hmem ↦ hball_disj hmem ht
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot_ball
    exact max_eq_left (sub_nonpos.mpr hnot_ball)
  have hcfcA_zero : CommJordan.jbCfc a f = 0 := by
    have hnorm0 : ‖CommJordan.jbCfc a f - CommJordan.jbCfc a (fun _ ↦ 0)‖ ≤ 0 :=
      norm_jbCfc_sub_le_of_forall a hf_cont continuous_const le_rfl fun t ht ↦ by
        simp [hf_zero_on_A t ht]
    have hzero : CommJordan.jbCfc a (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
      have hm := CommJordan.jbCfc_smul a 0 (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
      simpa using hm
    rw [hzero, sub_zero] at hnorm0
    exact norm_le_zero_iff.mp hnorm0
  have hcfcB_zero : CommJordan.jbCfc (Φ a) f = 0 := by
    rw [← map_jbCfc Φ a hf_cont, hcfcA_zero, map_zero]
  have hspB := CommJordan.jbSpectrum_jbCfc (Φ a) hf_cont.continuousOn
  have hmem0 : f r ∈ CommJordan.jbSpectrum (0 : B) := by
    rw [← hcfcB_zero, hspB]
    exact ⟨r, hr, rfl⟩
  have hfr : f r = δ := by
    dsimp only [f]
    rw [sub_self, abs_zero, sub_zero, max_eq_right hδ_pos.le]
  have hle0 := CommJordan.mem_jbSpectrum_norm_le (0 : B) hmem0
  rw [hfr, norm_zero, abs_of_pos hδ_pos] at hle0
  linarith

/-- **Injectivity–isometry theorem (Hanche-Olsen and Størmer, Proposition 3.4.3):** a unital
Jordan homomorphism `Φ : A →ⱼ[ℝ] B` between unital JB-algebras is an isometry if and only if it
is injective. -/
theorem isometry_iff_injective {A B : Type*} [JBAlgebra A] [JBAlgebra B] (Φ : A →ⱼ[ℝ] B) :
    Isometry Φ ↔ Function.Injective Φ := by
  refine ⟨Isometry.injective, fun hinj ↦ ?_⟩
  refine AddMonoidHomClass.isometry_of_norm Φ fun a ↦ ?_
  rcases subsingleton_or_nontrivial A with hsub | hntA
  · rw [Subsingleton.elim a 0, map_zero, norm_zero, norm_zero]
  · have hntB : Nontrivial B := ⟨⟨Φ 1, Φ 0, fun h ↦ one_ne_zero (hinj h)⟩⟩
    refine le_antisymm (norm_map_le Φ a) ?_
    by_contra hlt_not
    have hlt : ‖Φ a‖ < ‖a‖ := lt_of_not_ge hlt_not
    let f : ℝ → ℝ := fun t ↦ max 0 (|t| - ‖Φ a‖)
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_abs.sub continuous_const)
    have hzero_B : CommJordan.jbCfc (Φ a) f = 0 := by
      have h0_fn : CommJordan.jbCfc (Φ a) (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
        have hm := CommJordan.jbCfc_smul (Φ a) 0 (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
        simpa using hm
      have hle0 : ‖CommJordan.jbCfc (Φ a) f - CommJordan.jbCfc (Φ a) (fun _ ↦ 0)‖ ≤ 0 :=
        norm_jbCfc_sub_le_of_forall (Φ a) hf_cont continuous_const le_rfl fun t ht ↦ by
          have ht_le := CommJordan.mem_jbSpectrum_norm_le (Φ a) ht
          have hft : f t = 0 := max_eq_left (sub_nonpos.mpr ht_le)
          simp [hft]
      rw [h0_fn, sub_zero] at hle0
      exact norm_le_zero_iff.mp hle0
    have hΦ_zero : Φ (CommJordan.jbCfc a f) = Φ 0 := by
      rw [map_jbCfc Φ a hf_cont, hzero_B, map_zero]
    have hcfcA_zero : CommJordan.jbCfc a f = 0 := hinj hΦ_zero
    let idMap : C(CommJordan.jbSpectrum a, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hid_norm : ‖idMap‖ = ‖a‖ := by
      calc
        ‖idMap‖ = ‖CommJordan.jbCfcHom a idMap‖ := (LinearIsometry.norm_map _ idMap).symm
        _ = ‖a‖ := congrArg norm (CommJordan.jbCfcHom_id a)
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp idMap.continuous).continuousOn
    have ht₀_abs : |t₀.val| = ‖a‖ := by
      refine le_antisymm (CommJordan.mem_jbSpectrum_norm_le a t₀.property) ?_
      rw [← hid_norm]
      exact ContinuousMap.norm_le _ (abs_nonneg t₀.val) |>.mpr fun s ↦ ht₀_max (Set.mem_univ s)
    let fc : C(CommJordan.jbSpectrum a, ℝ) :=
      ⟨(CommJordan.jbSpectrum a).domRestrict f, hf_cont.continuousOn.domRestrict⟩
    have hfc_norm : ‖fc‖ = 0 := by
      calc
        ‖fc‖ = ‖CommJordan.jbCfcHom a fc‖ := (LinearIsometry.norm_map _ fc).symm
        _ = ‖CommJordan.jbCfc a f‖ := by
              rw [← CommJordan.jbCfc_apply_of_continuousOn a hf_cont.continuousOn]
        _ = 0 := by rw [hcfcA_zero, norm_zero]
    have hpt_le : |fc t₀| ≤ ‖fc‖ := ContinuousMap.norm_coe_le_norm fc t₀
    have hfc_t₀ : fc t₀ = ‖a‖ - ‖Φ a‖ := by
      change max 0 (|t₀.val| - ‖Φ a‖) = ‖a‖ - ‖Φ a‖
      rw [ht₀_abs]
      exact max_eq_right (by linarith)
    rw [hfc_t₀, hfc_norm, abs_of_pos (by linarith)] at hpt_le
    linarith

/-- Specialization to $C^*$-representations: a unital Jordan homomorphism
`Φ : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B` from a JB-algebra into the self-adjoint part
of a unital complex $C^*$-algebra `B` is an isometry if and only if it is injective. -/
theorem isometry_cstarSelfAdjoint_iff_injective {A B : Type*} [JBAlgebra A] [CStarAlgebra B]
    (Φ : A →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B) :
    Isometry Φ ↔ Function.Injective Φ :=
  isometry_iff_injective Φ

end Homomorphisms

/-! ### 4. JB States, Kadison–Schwarz, and Pure-State Norm & Order Separation -/

section States

/-- A continuous linear functional `φ : StrongDual ℝ A` on a unital JB-algebra `A` is a
*JB state* (`IsJBState φ`) if `φ 1 = 1` and `0 ≤ φ a` for all `a` with `IsPos a`. -/
def IsJBState {A : Type*} [JBAlgebra A] (φ : StrongDual ℝ A) : Prop :=
  φ 1 = 1 ∧ ∀ a : A, IsPos a → 0 ≤ φ a

/-- Definitional characterization of `IsJBState`. -/
@[scoped simp]
theorem isJBState_iff {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A} :
    IsJBState φ ↔ φ 1 = 1 ∧ ∀ a : A, IsPos a → 0 ≤ φ a :=
  Iff.rfl

/-- Unit normalization `φ 1 = 1` of a `JB` state. -/
theorem IsJBState.map_one {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A} (hφ : IsJBState φ) :
    φ 1 = 1 :=
  hφ.1

/-- Nonnegativity `0 ≤ φ a` of a `JB` state on positive elements `IsPos a`. -/
theorem IsJBState.nonneg_of_isPos {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) {a : A} (ha : IsPos a) : 0 ≤ φ a :=
  hφ.2 a ha

/-- Nonnegativity `0 ≤ φ (x * x)` of a `JB` state on Jordan squares. -/
theorem IsJBState.nonneg_mul_self {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) (x : A) : 0 ≤ φ (x * x) :=
  hφ.nonneg_of_isPos (isPos_mul_self x)

/-- Pointwise bound `|φ a| ≤ ‖a‖` for any `JB` state `φ`. -/
theorem IsJBState.abs_apply_le_norm {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) (a : A) : |φ a| ≤ ‖a‖ := by
  have h1 := hφ.nonneg_of_isPos (isPos_norm_smul_one_sub a)
  have h2 := hφ.nonneg_of_isPos (isPos_norm_smul_one_add a)
  rw [map_sub, map_smul, hφ.map_one, smul_eq_mul, mul_one] at h1
  rw [map_add, map_smul, hφ.map_one, smul_eq_mul, mul_one] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Dual norm bound `‖φ‖ ≤ 1` for any `JB` state `φ`. -/
theorem IsJBState.norm_le_one {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) : ‖φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun a ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using hφ.abs_apply_le_norm a

/-- On a nontrivial JB-algebra, every `JB` state has dual norm `‖φ‖ = 1`. -/
theorem IsJBState.norm_eq_one {A : Type*} [JBAlgebra A] [Nontrivial A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) : ‖φ‖ = 1 := by
  refine le_antisymm hφ.norm_le_one ?_
  have hle := φ.le_opNorm 1
  simpa only [hφ.map_one, Real.norm_eq_abs, abs_one, JBAlgebra.norm_one, mul_one] using hle

/-- **State norm characterization (Hanche-Olsen and Størmer, Lemma 3.5.2):** `φ : StrongDual ℝ A`
is a JB state if and only if `φ 1 = 1` and `‖φ‖ ≤ 1`. -/
theorem isJBState_iff_map_one_and_norm_le_one {A : Type*} [JBAlgebra A]
    (φ : StrongDual ℝ A) :
    IsJBState φ ↔ φ 1 = 1 ∧ ‖φ‖ ≤ 1 := by
  refine ⟨fun hφ ↦ ⟨hφ.map_one, hφ.norm_le_one⟩, fun ⟨h1, hnorm⟩ ↦ ⟨h1, fun a ha ↦ ?_⟩⟩
  have hball := (isPos_iff_norm_smul_sub_le a).mp ha
  have hval : ‖a‖ - φ a ≤ ‖a‖ := by
    calc
      ‖a‖ - φ a = φ (‖a‖ • (1 : A) - a) := by
        rw [map_sub, map_smul, h1, smul_eq_mul, mul_one]
      _ ≤ |φ (‖a‖ • (1 : A) - a)| := le_abs_self _
      _ = ‖φ (‖a‖ • (1 : A) - a)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖‖a‖ • (1 : A) - a‖ := φ.le_opNorm _
      _ ≤ 1 * ‖a‖ := mul_le_mul hnorm hball (norm_nonneg _) zero_le_one
      _ = ‖a‖ := one_mul _
  linarith

/-- On a nontrivial unital JB-algebra, `IsJBState φ ↔ φ 1 = 1 ∧ ‖φ‖ = 1`. -/
theorem isJBState_iff_map_one_and_norm_eq_one {A : Type*} [JBAlgebra A] [Nontrivial A]
    (φ : StrongDual ℝ A) :
    IsJBState φ ↔ φ 1 = 1 ∧ ‖φ‖ = 1 := by
  refine ⟨fun hφ ↦ ⟨hφ.map_one, hφ.norm_eq_one⟩, fun ⟨h1, hnorm⟩ ↦ ?_⟩
  exact (isJBState_iff_map_one_and_norm_le_one φ).mpr ⟨h1, hnorm.le⟩

/-- Pulling back a `JB` state along any unital Jordan homomorphism `Φ : A →ⱼ[ℝ] B` produces a
`JB` state on `A`. -/
theorem IsJBState.comp_jordanAlgHom {A B : Type*} [JBAlgebra A] [JBAlgebra B]
    {ψ : StrongDual ℝ B} (hψ : IsJBState ψ) (Φ : A →ⱼ[ℝ] B) :
    IsJBState (ψ.comp (toCLM Φ)) :=
  ⟨by simp [hψ.map_one], fun _ ha ↦ hψ.nonneg_of_isPos (ha.map Φ)⟩

/-- **Cauchy–Schwarz inequality for JB states:** for any `JB` state `φ` and `a, b : A`,
`(φ (a * b)) ^ 2 ≤ φ (a * a) * φ (b * b)`. -/
theorem IsJBState.sq_apply_mul_le {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) (a b : A) :
    (φ (a * b)) ^ 2 ≤ φ (a * a) * φ (b * b) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * φ (a * a) + 2 * t * φ (a * b) + φ (b * b) := by
    intro t
    have hnn := hφ.nonneg_mul_self (t • a + b)
    have hexp : (t • a + b) * (t • a + b) =
        (t ^ 2) • (a * a) + (2 * t) • (a * b) + b * b := by
      rw [add_mul, mul_add, mul_add, mul_comm b (t • a)]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    rw [hexp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hnn
    linarith
  have haa : 0 ≤ φ (a * a) := hφ.nonneg_mul_self a
  rcases eq_or_lt_of_le haa with haa0 | haa_pos
  · have hab0 : φ (a * b) = 0 := by
      by_contra hne
      let t : ℝ := -(φ (b * b) + 1) / (2 * φ (a * b))
      have hq := hquad t
      rw [← haa0, mul_zero, zero_add] at hq
      have hmul : 2 * t * φ (a * b) = -(φ (b * b) + 1) := by
        dsimp only [t]
        have h2ne : 2 * φ (a * b) ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2ne]
      linarith
    rw [hab0, ← haa0]
    norm_num
  · let t : ℝ := -φ (a * b) / φ (a * a)
    have hq := hquad t
    have hne : φ (a * a) ≠ 0 := haa_pos.ne'
    have hmul : t ^ 2 * φ (a * a) + 2 * t * φ (a * b) + φ (b * b) =
        (φ (a * a) * φ (b * b) - (φ (a * b)) ^ 2) / φ (a * a) := by
      dsimp only [t]
      field_simp [hne]
      ring
    rw [hmul, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Kadison–Schwarz inequality for JB states:** `(φ a) ^ 2 ≤ φ (a * a)` for every `JB` state `φ`
and `a : A`. -/
theorem IsJBState.sq_apply_le_apply_mul_self {A : Type*} [JBAlgebra A] {φ : StrongDual ℝ A}
    (hφ : IsJBState φ) (a : A) :
    (φ a) ^ 2 ≤ φ (a * a) := by
  have hcs := hφ.sq_apply_mul_le a 1
  simpa only [mul_one, hφ.map_one] using hcs

/-- The weak-* state space `jbStateSpace A ⊆ WeakDual ℝ A` of a unital JB-algebra `A`. -/
def jbStateSpace (A : Type*) [JBAlgebra A] : Set (WeakDual ℝ A) :=
  {φ : WeakDual ℝ A | φ 1 = 1 ∧ ∀ a : A, IsPos a → 0 ≤ φ a}

/-- Membership characterization for `jbStateSpace A`. -/
@[scoped simp]
theorem mem_jbStateSpace_iff {A : Type*} [JBAlgebra A] {φ : WeakDual ℝ A} :
    φ ∈ jbStateSpace A ↔ φ 1 = 1 ∧ ∀ a : A, IsPos a → 0 ≤ φ a :=
  Iff.rfl

/-- Equivalence between `φ ∈ jbStateSpace A` and `IsJBState (WeakDual.toStrongDual φ)`. -/
theorem mem_jbStateSpace_iff_isJBState {A : Type*} [JBAlgebra A] (φ : WeakDual ℝ A) :
    φ ∈ jbStateSpace A ↔ IsJBState (WeakDual.toStrongDual φ) :=
  Iff.rfl

/-- `jbStateSpace A` is convex over `ℝ`. -/
theorem convex_jbStateSpace (A : Type*) [JBAlgebra A] :
    Convex ℝ (jbStateSpace A) := by
  intro φ₁ hφ₁ φ₂ hφ₂ u v hu hv huv
  refine ⟨?_, fun a ha ↦ ?_⟩
  · change u * φ₁ 1 + v * φ₂ 1 = 1
    rw [hφ₁.1, hφ₂.1, mul_one, mul_one, huv]
  · change 0 ≤ u * φ₁ a + v * φ₂ a
    exact add_nonneg (mul_nonneg hu (hφ₁.2 a ha)) (mul_nonneg hv (hφ₂.2 a ha))

/-- `jbStateSpace A` is weak-* closed in `WeakDual ℝ A`. -/
theorem isClosed_jbStateSpace (A : Type*) [JBAlgebra A] :
    IsClosed (jbStateSpace A) := by
  have heq : jbStateSpace A =
      {φ : WeakDual ℝ A | φ 1 = 1} ∩
        ⋂ (a : A) (_ : IsPos a), {φ : WeakDual ℝ A | 0 ≤ φ a} := by
    ext φ
    simp [jbStateSpace]
  rw [heq]
  exact (isClosed_eq (WeakDual.continuous_eval continuous_id 1) continuous_const).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.continuous_eval continuous_id a))

/-- **Banach–Alaoglu compactness of `jbStateSpace A`:** the weak-* state space of any unital
JB-algebra is compact. -/
theorem isCompact_jbStateSpace (A : Type*) [JBAlgebra A] :
    IsCompact (jbStateSpace A) := by
  have hsub :
      jbStateSpace A ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ A) 1 := by
    intro φ hφ
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact ((mem_jbStateSpace_iff_isJBState φ).mp hφ).norm_le_one
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ A) 1).of_isClosed_subset
    (isClosed_jbStateSpace A) hsub

/-- **Hahn–Banach state norm attainment:** on any nontrivial unital JB-algebra `A`, every `a : A`
admits a `JB` state `φ : StrongDual ℝ A` and `s ∈ ({-1, 1} : Set ℝ)` with `s * φ a = ‖a‖` (and in
particular `|φ a| = ‖a‖`). -/
theorem exists_isJBState_signed_eq_norm {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) :
    ∃ (φ : StrongDual ℝ A) (s : ℝ), IsJBState φ ∧ (s = 1 ∨ s = -1) ∧ s * φ a = ‖a‖ := by
  let idMap : C(CommJordan.jbSpectrum a, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hid_norm : ‖idMap‖ = ‖a‖ := by
    calc
      ‖idMap‖ = ‖CommJordan.jbCfcHom a idMap‖ := (LinearIsometry.norm_map _ idMap).symm
      _ = ‖a‖ := congrArg norm (CommJordan.jbCfcHom_id a)
  obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp idMap.continuous).continuousOn
  have ht₀_abs : |t₀.val| = ‖a‖ := by
    refine le_antisymm (CommJordan.mem_jbSpectrum_norm_le a t₀.property) ?_
    rw [← hid_norm]
    exact ContinuousMap.norm_le _ (abs_nonneg t₀.val) |>.mpr fun r ↦ ht₀_max (Set.mem_univ r)
  let p : Subspace ℝ A := LinearMap.range (CommJordan.jbCfcHom a).toLinearMap
  let e := (CommJordan.jbCfcHom a).equivRange
  let evP : StrongDual ℝ p :=
    ({ toFun := fun x ↦ (e.symm x) t₀
       map_add' := fun x y ↦
         congrArg (fun g : C(CommJordan.jbSpectrum a, ℝ) ↦ g t₀) (map_add e.symm x y)
       map_smul' := fun r x ↦
         congrArg (fun g : C(CommJordan.jbSpectrum a, ℝ) ↦ g t₀) (map_smul e.symm r x) } :
      p →ₗ[ℝ] ℝ).mkContinuous 1 fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul,
        LinearIsometryEquiv.norm_map] using ContinuousMap.norm_coe_le_norm (e.symm x) t₀
  have hev_norm : ‖evP‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq p evP
  have hφ_le1 : ‖φ‖ ≤ 1 := hφ_norm.trans_le hev_norm
  have hφ_one : φ 1 = 1 := by
    rw [← CommJordan.jbCfcHom_one a]
    change φ (e 1 : A) = 1
    rw [hφ_ext (e 1)]
    change (e.symm (e 1)) t₀ = 1
    rw [e.symm_apply_apply]
    rfl
  have hφ_a : φ a = t₀.val := by
    have ha_eq : a = (e idMap : A) := (CommJordan.jbCfcHom_id a).symm
    conv_lhs => rw [ha_eq]
    rw [hφ_ext (e idMap)]
    change (e.symm (e idMap)) t₀ = t₀.val
    rw [e.symm_apply_apply]
    rfl
  have hstate : IsJBState φ := (isJBState_iff_map_one_and_norm_le_one φ).mpr ⟨hφ_one, hφ_le1⟩
  by_cases hnonneg : 0 ≤ t₀.val
  · refine ⟨φ, 1, hstate, Or.inl rfl, ?_⟩
    rw [one_mul, hφ_a, ← ht₀_abs, abs_of_nonneg hnonneg]
  · refine ⟨φ, -1, hstate, Or.inr rfl, ?_⟩
    rw [neg_one_mul, hφ_a, ← ht₀_abs, abs_of_neg (lt_of_not_ge hnonneg)]

/-- On any nontrivial unital JB-algebra `A`, `jbStateSpace A` is nonempty. -/
theorem jbStateSpace_nonempty (A : Type*) [JBAlgebra A] [Nontrivial A] :
    (jbStateSpace A).Nonempty := by
  obtain ⟨φ, -, hφ, -, -⟩ := exists_isJBState_signed_eq_norm (1 : A)
  exact ⟨StrongDual.toWeakDual φ, (mem_jbStateSpace_iff_isJBState _).mpr hφ⟩

/-- **Krein–Milman pure-state norm attainment (Hanche-Olsen and Størmer, Lemma 3.6.3):** on any
nontrivial unital JB-algebra `A`, every element `a : A` admits an extreme point (pure state)
`ω ∈ (jbStateSpace A).extremePoints ℝ` with `|ω a| = ‖a‖`. -/
theorem exists_mem_extremePoints_jbStateSpace_abs_eq_norm {A : Type*} [JBAlgebra A]
    [Nontrivial A] (a : A) :
    ∃ ω ∈ (jbStateSpace A).extremePoints ℝ, |ω a| = ‖a‖ := by
  obtain ⟨φ₀, s, hφ₀, hs_sign, hs_eq⟩ := exists_isJBState_signed_eq_norm a
  have hs_abs : |s| = 1 := by
    rcases hs_sign with rfl | rfl
    · exact abs_one
    · norm_num
  let F : Set (WeakDual ℝ A) := {ψ ∈ jbStateSpace A | s * ψ a = ‖a‖}
  have hF_ne : F.Nonempty := ⟨StrongDual.toWeakDual φ₀, hφ₀, hs_eq⟩
  have hF_closed : IsClosed F :=
    (isClosed_jbStateSpace A).inter
      (isClosed_eq (continuous_const.mul (WeakDual.continuous_eval continuous_id a))
        continuous_const)
  have hF_cpt : IsCompact F :=
    (isCompact_jbStateSpace A).of_isClosed_subset hF_closed fun _ h ↦ h.1
  have hF_extr : IsExtreme ℝ (jbStateSpace A) F := by
    refine ⟨fun _ h ↦ h.1, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψF ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
    subst hcomb
    have hle : ∀ ξ ∈ jbStateSpace A, s * ξ a ≤ ‖a‖ := fun ξ hξ ↦ by
      have habs := ((mem_jbStateSpace_iff_isJBState ξ).mp hξ).abs_apply_le_norm a
      calc
        s * ξ a ≤ |s * ξ a| := le_abs_self _
        _ = |s| * |ξ a| := abs_mul s (ξ a)
        _ = |ξ a| := by rw [hs_abs, one_mul]
        _ ≤ ‖a‖ := habs
    have hlin : u * (s * ψ₁ a) + v * (s * ψ₂ a) = ‖a‖ := by
      have h1 : s * (u * ψ₁ a + v * ψ₂ a) = ‖a‖ := hψF.2
      linarith
    have hψ₁_eq : s * ψ₁ a = ‖a‖ := by
      refine le_antisymm (hle ψ₁ hψ₁) (le_of_not_gt fun hlt ↦ ?_)
      have h1 : u * (s * ψ₁ a) < u * ‖a‖ := mul_lt_mul_of_pos_left hlt hu
      have h2 : v * (s * ψ₂ a) ≤ v * ‖a‖ := mul_le_mul_of_nonneg_left (hle ψ₂ hψ₂) hv.le
      have hsum : u * ‖a‖ + v * ‖a‖ = ‖a‖ := by
        rw [← add_mul, huv, one_mul]
      linarith
    exact ⟨hψ₁, hψ₁_eq⟩
  obtain ⟨ω, hωF⟩ := hF_cpt.extremePoints_nonempty hF_ne
  have hω_ext : ω ∈ (jbStateSpace A).extremePoints ℝ :=
    hF_extr.extremePoints_subset_extremePoints hωF
  refine ⟨ω, hω_ext, ?_⟩
  have hprod : |s * ω a| = ‖a‖ := by
    rw [hωF.1.2, abs_of_nonneg (norm_nonneg a)]
  rwa [abs_mul, hs_abs, one_mul] at hprod

/-- Every positive element `IsPos a` on a nontrivial unital JB-algebra attains `ω a = ‖a‖` at
some pure state `ω ∈ (jbStateSpace A).extremePoints ℝ`. -/
theorem exists_mem_extremePoints_jbStateSpace_eq_norm_of_isPos {A : Type*} [JBAlgebra A]
    [Nontrivial A] {a : A} (ha : IsPos a) :
    ∃ ω ∈ (jbStateSpace A).extremePoints ℝ, ω a = ‖a‖ := by
  obtain ⟨ω, hω, habs⟩ := exists_mem_extremePoints_jbStateSpace_abs_eq_norm a
  have hnn : 0 ≤ ω a := hω.1.2 a ha
  rw [abs_of_nonneg hnn] at habs
  exact ⟨ω, hω, habs⟩

/-- **Pure-state supremum norm formula:** on any nontrivial unital JB-algebra `A`,
`‖a‖ = sSup ((fun ω : WeakDual ℝ A ↦ |ω a|) '' (jbStateSpace A).extremePoints ℝ)`. -/
theorem norm_eq_sSup_extremePoints_jbStateSpace {A : Type*} [JBAlgebra A] [Nontrivial A]
    (a : A) :
    ‖a‖ = sSup ((fun ω : WeakDual ℝ A ↦ |ω a|) '' (jbStateSpace A).extremePoints ℝ) := by
  obtain ⟨ω₀, hω₀, hω₀_eq⟩ := exists_mem_extremePoints_jbStateSpace_abs_eq_norm a
  have hbdd : BddAbove ((fun ω : WeakDual ℝ A ↦ |ω a|) '' (jbStateSpace A).extremePoints ℝ) := by
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    exact ((mem_jbStateSpace_iff_isJBState ω).mp hω.1).abs_apply_le_norm a
  refine le_antisymm ?_ ?_
  · rw [← hω₀_eq]
    exact le_csSup hbdd ⟨ω₀, hω₀, rfl⟩
  · refine csSup_le ⟨|ω₀ a|, ω₀, hω₀, rfl⟩ ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact ((mem_jbStateSpace_iff_isJBState ω).mp hω.1).abs_apply_le_norm a

/-- **Pure-state positivity detection (Hanche-Olsen and Størmer, Proposition 3.6.2):** in any
unital JB-algebra `A` (trivial or nontrivial), `IsPos a` holds if and only if `0 ≤ ω a` for every
pure state `ω ∈ (jbStateSpace A).extremePoints ℝ`. -/
theorem isPos_iff_forall_extremePoints_nonneg {A : Type*} [JBAlgebra A] (a : A) :
    IsPos a ↔ ∀ ω ∈ (jbStateSpace A).extremePoints ℝ, 0 ≤ ω a := by
  refine ⟨fun ha ω hω ↦ hω.1.2 a ha, fun h ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _⟩
  · rw [isPos_iff_norm_smul_sub_le]
    obtain ⟨ω, hω, habs⟩ :=
      exists_mem_extremePoints_jbStateSpace_abs_eq_norm (‖a‖ • (1 : A) - a)
    have hval : ω (‖a‖ • (1 : A) - a) = ‖a‖ - ω a := by
      change (WeakDual.toStrongDual ω) (‖a‖ • (1 : A) - a) = ‖a‖ - ω a
      rw [map_sub, map_smul, smul_eq_mul]
      change ‖a‖ * ω 1 - ω a = ‖a‖ - ω a
      rw [hω.1.1, mul_one]
    have hle_top : ω a ≤ ‖a‖ :=
      (le_abs_self _).trans (((mem_jbStateSpace_iff_isJBState ω).mp hω.1).abs_apply_le_norm a)
    have hge0 : 0 ≤ ω a := h ω hω
    rw [← habs, hval, abs_of_nonneg (by linarith)]
    linarith

/-- **Pure-state point separation:** if `ω x = ω y` for every pure state
`ω ∈ (jbStateSpace A).extremePoints ℝ`, then `x = y`. -/
theorem eq_of_forall_extremePoints_eq {A : Type*} [JBAlgebra A] {x y : A}
    (h : ∀ ω ∈ (jbStateSpace A).extremePoints ℝ, ω x = ω y) : x = y := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Subsingleton.elim x y
  · apply eq_of_sub_eq_zero
    rw [← norm_eq_zero]
    obtain ⟨ω, hω, habs⟩ := exists_mem_extremePoints_jbStateSpace_abs_eq_norm (x - y)
    have hsub0 : ω (x - y) = 0 := by
      change (WeakDual.toStrongDual ω) (x - y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (h ω hω)
    rw [← habs, hsub0, abs_zero]

end States

/-! ### 5. Concrete Quantum State Producers and Hypothesis-Sharpness Counterexamples -/

section PauliWitnessesAndSharpness

/-- Closed `0`-binder self-adjoint Pauli-$X$ element in the $2 \times 2$ operator JB-algebra. -/
def pauliElemX :
    CStarAlgebra.selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨NormSymAlg.toNormSym ℝ CStarAlgebra.pauliX,
    CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
      simpa only [NormSymAlg.ofNormSym_toNormSym] using CStarAlgebra.isSelfAdjoint_pauliX)⟩

/-- Closed `0`-binder self-adjoint Pauli-$Z$ element in the $2 \times 2$ operator JB-algebra. -/
def pauliElemZ :
    CStarAlgebra.selfAdjointSubalgebra (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨NormSymAlg.toNormSym ℝ CStarAlgebra.pauliZ,
    CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
      simpa only [NormSymAlg.ofNormSym_toNormSym] using CStarAlgebra.isSelfAdjoint_pauliZ)⟩

/-- Vector `(c₀, c₁)` in `EuclideanSpace ℂ (Fin 2)`. -/
def pauliKet (c₀ c₁ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![c₀, c₁]

private lemma norm_pauliKet_sq (c₀ c₁ : ℂ) :
    ‖pauliKet c₀ c₁‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [pauliKet]

/-- Real vector functional `x ↦ Re ⟪v, x v⟫` on the $2 \times 2$ self-adjoint JB-algebra. -/
def pauliVectorFunctional (v : EuclideanSpace ℂ (Fin 2)) :
    StrongDual ℝ
      (CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  ({ toFun := fun x ↦
       (inner ℂ v ((NormSymAlg.ofNormSym (x : NormSymAlg ℝ
         (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) v)).re
     map_add' := fun x y ↦ by
       let Tx := NormSymAlg.ofNormSym (x : NormSymAlg ℝ
         (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
       let Ty := NormSymAlg.ofNormSym (y : NormSymAlg ℝ
         (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
       change (inner ℂ v (Tx v + Ty v)).re = (inner ℂ v (Tx v)).re + (inner ℂ v (Ty v)).re
       rw [inner_add_right, Complex.add_re]
     map_smul' := fun r x ↦ by
       let Tx := NormSymAlg.ofNormSym (x : NormSymAlg ℝ
         (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
       change (inner ℂ v ((r : ℝ) • (Tx v))).re = r * (inner ℂ v (Tx v)).re
       have hsmul : (r : ℝ) • (Tx v) = (r : ℂ) • (Tx v) := (Complex.coe_smul r _).symm
       rw [hsmul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
         zero_mul, sub_zero] } :
    CStarAlgebra.selfAdjointSubalgebra
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℝ] ℝ).mkContinuous
      (‖v‖ ^ 2) fun x ↦ by
    let T := NormSymAlg.ofNormSym (x : NormSymAlg ℝ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    have hTx : ‖T‖ = ‖x‖ := rfl
    calc
      ‖(inner ℂ v (T v)).re‖ = |(inner ℂ v (T v)).re| := Real.norm_eq_abs _
      _ ≤ ‖inner ℂ v (T v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ = ‖v‖ ^ 2 * ‖x‖ := by
          rw [hTx]
          ring

/-- Pointwise evaluation of `pauliVectorFunctional v`. -/
@[scoped simp]
theorem pauliVectorFunctional_apply (v : EuclideanSpace ℂ (Fin 2))
    (x : CStarAlgebra.selfAdjointSubalgebra
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    pauliVectorFunctional v x =
      (inner ℂ v ((NormSymAlg.ofNormSym (x : NormSymAlg ℝ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) v)).re :=
  rfl

private lemma isJBState_pauliVectorFunctional {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    IsJBState (pauliVectorFunctional v) := by
  refine (isJBState_iff_map_one_and_norm_le_one _).mpr ⟨?_, ?_⟩
  · rw [pauliVectorFunctional_apply]
    change (inner ℂ v v).re = 1
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  · refine (LinearMap.mkContinuous_norm_le _ (sq_nonneg _) _).trans_eq ?_
    rw [hv, one_pow]

/-- Closed `0`-binder spin-up JB state `A ↦ Re ⟪e₀, A e₀⟫` on the $2 \times 2$ self-adjoint
JB-algebra. -/
def pauliSpinUpState :
    StrongDual ℝ
      (CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  pauliVectorFunctional (pauliKet 1 0)

/-- Closed `0`-binder spin-down JB state `A ↦ Re ⟪e₁, A e₁⟫` on the $2 \times 2$ self-adjoint
JB-algebra. -/
def pauliSpinDownState :
    StrongDual ℝ
      (CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  pauliVectorFunctional (pauliKet 0 1)

/-- Closed `0`-binder spin-plus JB state `A ↦ Re ⟪(e₀ + e₁)/√2, A ((e₀ + e₁)/√2)⟫` on the
$2 \times 2$ self-adjoint JB-algebra. -/
def pauliSpinPlusState :
    StrongDual ℝ
      (CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  pauliVectorFunctional (pauliKet (Complex.ofReal (Real.sqrt 2)⁻¹) (Complex.ofReal (Real.sqrt 2)⁻¹))

/-- `pauliSpinUpState` is a valid `JB` state. -/
theorem isJBState_pauliSpinUpState : IsJBState pauliSpinUpState := by
  refine isJBState_pauliVectorFunctional ?_
  have hsq : ‖pauliKet 1 0‖ ^ 2 = 1 := by
    rw [norm_pauliKet_sq]
    norm_num
  nlinarith [norm_nonneg (pauliKet 1 0)]

/-- `pauliSpinDownState` is a valid `JB` state. -/
theorem isJBState_pauliSpinDownState : IsJBState pauliSpinDownState := by
  refine isJBState_pauliVectorFunctional ?_
  have hsq : ‖pauliKet 0 1‖ ^ 2 = 1 := by
    rw [norm_pauliKet_sq]
    norm_num
  nlinarith [norm_nonneg (pauliKet 0 1)]

/-- `pauliSpinPlusState` is a valid `JB` state. -/
theorem isJBState_pauliSpinPlusState : IsJBState pauliSpinPlusState := by
  refine isJBState_pauliVectorFunctional ?_
  let c : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹
  have hsq : ‖pauliKet c c‖ ^ 2 = 1 := by
    rw [norm_pauliKet_sq]
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (pauliKet c c)]

/-- Evaluation `pauliSpinUpState pauliElemZ = 1`. -/
@[scoped simp]
theorem pauliSpinUpState_pauliElemZ : pauliSpinUpState pauliElemZ = 1 := by
  rw [pauliSpinUpState, pauliVectorFunctional_apply]
  change (inner ℂ (pauliKet 1 0) (CStarAlgebra.pauliZ (pauliKet 1 0))).re = 1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pauliKet]

/-- Evaluation `pauliSpinDownState pauliElemZ = -1`. -/
@[scoped simp]
theorem pauliSpinDownState_pauliElemZ : pauliSpinDownState pauliElemZ = -1 := by
  rw [pauliSpinDownState, pauliVectorFunctional_apply]
  change (inner ℂ (pauliKet 0 1) (CStarAlgebra.pauliZ (pauliKet 0 1))).re = -1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pauliKet]

/-- Evaluation `pauliSpinUpState pauliElemX = 0`. -/
@[scoped simp]
theorem pauliSpinUpState_pauliElemX : pauliSpinUpState pauliElemX = 0 := by
  rw [pauliSpinUpState, pauliVectorFunctional_apply]
  change (inner ℂ (pauliKet 1 0) (CStarAlgebra.pauliX (pauliKet 1 0))).re = 0
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pauliKet]

/-- Evaluation `pauliSpinPlusState pauliElemX = 1`. -/
@[scoped simp]
theorem pauliSpinPlusState_pauliElemX : pauliSpinPlusState pauliElemX = 1 := by
  rw [pauliSpinPlusState, pauliVectorFunctional_apply]
  let c : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹
  change (inner ℂ (pauliKet c c) (CStarAlgebra.pauliX (pauliKet c c))).re = 1
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [c, pauliKet, WithLp.ofLp_toLp, CStarAlgebra.pauliX_apply, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  linarith

/-- Non-degeneracy witness separating `pauliSpinUpState` from `pauliSpinDownState`. -/
theorem pauliSpinUpState_ne_pauliSpinDownState : pauliSpinUpState ≠ pauliSpinDownState := by
  intro h
  have hz := congrArg (fun φ ↦ φ pauliElemZ) h
  rw [pauliSpinUpState_pauliElemZ, pauliSpinDownState_pauliElemZ] at hz
  linarith

/-- Non-degeneracy witness separating `pauliSpinUpState` from `pauliSpinPlusState`. -/
theorem pauliSpinUpState_ne_pauliSpinPlusState : pauliSpinUpState ≠ pauliSpinPlusState := by
  intro h
  have hx := congrArg (fun φ ↦ φ pauliElemX) h
  rw [pauliSpinUpState_pauliElemX, pauliSpinPlusState_pauliElemX] at hx
  linarith

/-- **Strict Kadison–Schwarz witness:** JB states are not multiplicative in general, witnessed by
`(pauliSpinUpState pauliElemX) ^ 2 = 0 < 1 = pauliSpinUpState (pauliElemX * pauliElemX)`. -/
theorem strict_kadison_schwarz_pauliSpinUpState :
    (pauliSpinUpState pauliElemX) ^ 2 < pauliSpinUpState (pauliElemX * pauliElemX) := by
  have hsq : pauliElemX * pauliElemX = 1 := by
    ext1
    apply NormSymAlg.ext
    change NormSymAlg.ofNormSym
      (NormSymAlg.toNormSym ℝ CStarAlgebra.pauliX *
        NormSymAlg.toNormSym ℝ CStarAlgebra.pauliX) = 1
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym]
    ext v i
    fin_cases i
    · simp [mul_apply_eq_comp]
    · simp [mul_apply_eq_comp]
  rw [pauliSpinUpState_pauliElemX, hsq, isJBState_pauliSpinUpState.map_one]
  norm_num

/-- **Hypothesis-sharpness counterexample for `isometry_iff_injective`:** on `ℝ` as a JB-algebra,
there exists an injective continuous `ℝ`-linear map `L : ℝ →L[ℝ] ℝ` that is not an isometry
(showing that the unital Jordan homomorphism hypothesis in `isometry_iff_injective` cannot be
weakened to linear injectivity). -/
theorem exists_linear_injective_not_isometry :
    ∃ L : ℝ →L[ℝ] ℝ, Function.Injective L ∧ ¬ Isometry L := by
  refine ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · intro x y hxy
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hxy
    linarith
  · intro hiso
    have hd := hiso.dist_eq (1 : ℝ) 0
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_zero,
      mul_one, Real.dist_eq, sub_zero] at hd
    norm_num at hd

end PauliWitnessesAndSharpness

end JBAlgebra.OrderStateCone

end
