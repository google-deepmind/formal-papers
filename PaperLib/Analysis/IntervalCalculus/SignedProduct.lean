/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntervalCalculus.Subdifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# LU Suprema/Infima, Weak Differentiability, and Signed gH-Inner Products

Paper-independent interval dominance order completeness, monotone/homogeneous interval maps,
weak endpoint differentiability, Euclidean partial $gH$-derivatives and $gH$-gradients, and the
signed vector--interval $gH$-inner product on `NonemptyInterval ℝ` ($I(\mathbb{R})$) built on
`PaperLib.Analysis.IntervalCalculus.Subdifferential`.

## Main declarations

* Dominance linear combinations and strict convex-combination cancellation:
  `NonemptyInterval.domLe_linear_combination`, `NonemptyInterval.domLt_iff_three_cases`,
  `NonemptyInterval.domLt_of_domLt_convex_combo`, `NonemptyInterval.sum_smulReal_of_nonneg`.
* Dominance extrema, bounds, completeness, and monotone/homogeneous maps:
  `NonemptyInterval.IsLUMax`, `NonemptyInterval.IsLULB`, `NonemptyInterval.IsLUUB`,
  `NonemptyInterval.IsLUInf`, `NonemptyInterval.IsLUSup`, `NonemptyInterval.isLUInf_iff_isGLB`,
  `NonemptyInterval.isLUSup_iff_isLUB`, `NonemptyInterval.isLUInf_sInfDom`,
  `NonemptyInterval.isLUSup_sSupDom`, `NonemptyInterval.exists_isLUInf`,
  `NonemptyInterval.exists_isLUSup`, `NonemptyInterval.IsLUSup.smulReal_of_nonneg`,
  `NonemptyInterval.IsLUSup.add`, `NonemptyInterval.IsLUMonotone`,
  `NonemptyInterval.IsPosHomogeneous`, `NonemptyInterval.isLUMonotone_smulReal_of_nonneg`,
  `NonemptyInterval.isPosHomogeneous_smulReal`.
* Weak endpoint differentiability and Euclidean $gH$-gradient bridge:
  `NonemptyInterval.IsWeaklyDifferentiableAt`, `NonemptyInterval.IsWeaklyDifferentiableOn`,
  `NonemptyInterval.IsWeaklyDifferentiableAt.hasGHDerivAt`,
  `NonemptyInterval.ghDifferentiableAt_abs_not_weakly`,
  `NonemptyInterval.hasGHPartialDerivAt_euclidean_iff`,
  `NonemptyInterval.ghPartialDerivEuclidean`, `NonemptyInterval.ghGradEuclidean`,
  `NonemptyInterval.IsWeaklyDifferentiableAt.hasGHPartialDerivAt`,
  `NonemptyInterval.IsWeaklyDifferentiableAt.ghPartialDerivEuclidean_eq`,
  `NonemptyInterval.IsWeaklyDifferentiableAt.ghGradEuclidean_apply_eq`.
* Signed vector--interval $gH$-inner product and endpoint collapse regimes:
  `NonemptyInterval.ghInner`, `NonemptyInterval.ghInner_zero_left`,
  `NonemptyInterval.ghInner_zero_right`, `NonemptyInterval.ghInner_neg_left`,
  `NonemptyInterval.ghInner_eq_piDotInterval_of_nonneg`,
  `NonemptyInterval.ghInner_of_uniform_order`,
  `NonemptyInterval.ghInner_ghGradEuclidean_of_uniform_order`,
  `NonemptyInterval.ghInner_ghGradEuclidean_fin_one`,
  `NonemptyInterval.ghInner_ghGradEuclidean_of_gradient_eq`,
  `NonemptyInterval.exists_ghInner_ghGradEuclidean_ne_endpoints`.

## References

* Tauheed, Akhlad Iqbal, Amir Suhail, *Interval-Valued Optimization Problems for Strongly
  LU-E-Invex and Strongly LU-E-Preinvex Functions*, arXiv:2602.23704 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NonemptyInterval IntervalDominance

namespace NonemptyInterval

/-! ### 1. Dominance combinations and strict cancellation -/

section DominanceExtras

/-- Preservation of interval dominance under nonnegative linear combinations. -/
theorem domLe_linear_combination {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u₁ u₂ v₁ v₂ : NonemptyInterval ℝ} (h₁ : u₁.domLe v₁) (h₂ : u₂.domLe v₂) :
    (u₁.smulReal a + u₂.smulReal b).domLe (v₁.smulReal a + v₂.smulReal b) :=
  add_domLe_add (smulReal_domLe_of_nonneg ha h₁) (smulReal_domLe_of_nonneg hb h₂)

/-- Finite nonnegative weight sums distribute over `smulReal`. -/
theorem sum_smulReal_of_nonneg {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (X : NonemptyInterval ℝ) :
    X.smulReal (∑ i ∈ s, w i) = ∑ i ∈ s, X.smulReal (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    have hmul : 0 ≤ w i * ∑ j ∈ s, w j :=
      mul_nonneg (hw i (Finset.mem_insert_self i s)) (Finset.sum_nonneg hs)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_smulReal_of_mul_nonneg hmul, ih hs]

/-- Three-branch endpoint characterization of strict interval dominance `domLt`. -/
theorem domLt_iff_three_cases (u v : NonemptyInterval ℝ) :
    u.domLt v ↔
      (u.fst < v.fst ∧ u.snd < v.snd) ∨
      (u.fst < v.fst ∧ u.snd = v.snd) ∨
      (u.fst = v.fst ∧ u.snd < v.snd) := by
  rw [domLt_iff_domLe_and_ne, domLe_iff]
  constructor
  · rintro ⟨⟨hf, hs⟩, hne⟩
    rcases lt_or_eq_of_le hf with hflt | hfeq <;> rcases lt_or_eq_of_le hs with hslt | hseq
    · exact Or.inl ⟨hflt, hslt⟩
    · exact Or.inr (Or.inl ⟨hflt, hseq⟩)
    · exact Or.inr (Or.inr ⟨hfeq, hslt⟩)
    · exact absurd (NonemptyInterval.ext (Prod.ext hfeq hseq)) hne
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1.le, h2.le⟩, fun h ↦ h1.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) h)⟩
    · exact ⟨⟨h1.le, h2.le⟩, fun h ↦ h1.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) h)⟩
    · exact ⟨⟨h1.le, h2.le⟩, fun h ↦ h2.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) h)⟩

/-- Strict dominance under a convex combination forces strict dominance at the target. -/
theorem domLt_of_domLt_convex_combo {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1)
    {u w : NonemptyInterval ℝ} (h : u.domLt (w.smulReal lam + u.smulReal (1 - lam))) :
    u.domLt w := by
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hle
  have hle_combo := h.1
  rw [domLe_iff, fst_add, snd_add, fst_smulReal_of_nonneg hpos.le,
    snd_smulReal_of_nonneg hpos.le, fst_smulReal_of_nonneg h1,
    snd_smulReal_of_nonneg h1] at hle_combo
  have hf : u.fst ≤ w.fst := by
    have : lam * u.fst ≤ lam * w.fst := by linarith
    exact le_of_mul_le_mul_left this hpos
  have hs : u.snd ≤ w.snd := by
    have : lam * u.snd ≤ lam * w.snd := by linarith
    exact le_of_mul_le_mul_left this hpos
  refine ⟨⟨hf, hs⟩, fun heq ↦ h.2 ?_⟩
  subst heq
  rw [← add_smulReal_of_mul_nonneg (mul_nonneg hpos.le h1)]
  simp

end DominanceExtras

/-! ### 2. LU extrema, order completeness, and monotone/homogeneous maps -/

section BoundsAndMaps

/-- `IsLUMax S u` holds when `u` is the dominance-order maximum element of `S`. -/
def IsLUMax (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) : Prop :=
  u ∈ S ∧ ∀ v ∈ S, v.domLe u

/-- `IsLULB S u` holds when `u` is a dominance-order lower bound of `S`. -/
def IsLULB (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) : Prop :=
  ∀ v ∈ S, u.domLe v

/-- `IsLUUB S u` holds when `u` is a dominance-order upper bound of `S`. -/
def IsLUUB (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) : Prop :=
  ∀ v ∈ S, v.domLe u

/-- `IsLUInf S u` holds when `u` is the greatest dominance-order lower bound of `S`. -/
def IsLUInf (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) : Prop :=
  IsLULB S u ∧ ∀ l, IsLULB S l → l.domLe u

/-- `IsLUSup S u` holds when `u` is the least dominance-order upper bound of `S`. -/
def IsLUSup (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) : Prop :=
  IsLUUB S u ∧ ∀ m, IsLUUB S m → u.domLe m

/-- Definitional equality for `NonemptyInterval.IsLUMax`. -/
theorem isLUMax_def (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUMax S u = (u ∈ S ∧ ∀ v ∈ S, v.domLe u) :=
  (rfl)

/-- Definitional equality for `NonemptyInterval.IsLULB`. -/
theorem isLULB_def (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLULB S u = (∀ v ∈ S, u.domLe v) :=
  (rfl)

/-- Definitional equality for `NonemptyInterval.IsLUUB`. -/
theorem isLUUB_def (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUUB S u = (∀ v ∈ S, v.domLe u) :=
  (rfl)

/-- Definitional equality for `NonemptyInterval.IsLUInf`. -/
theorem isLUInf_def (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUInf S u = (IsLULB S u ∧ ∀ l, IsLULB S l → l.domLe u) :=
  (rfl)

/-- Definitional equality for `NonemptyInterval.IsLUSup`. -/
theorem isLUSup_def (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUSup S u = (IsLUUB S u ∧ ∀ m, IsLUUB S m → u.domLe m) :=
  (rfl)

@[simp, grind =]
theorem isLUMax_iff (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUMax S u ↔ u ∈ S ∧ ∀ v ∈ S, v.domLe u :=
  Iff.rfl

@[simp, grind =]
theorem isLULB_iff (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLULB S u ↔ ∀ v ∈ S, u.domLe v :=
  Iff.rfl

@[simp, grind =]
theorem isLUUB_iff (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUUB S u ↔ ∀ v ∈ S, v.domLe u :=
  Iff.rfl

@[simp, grind =]
theorem isLUInf_iff (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUInf S u ↔ IsLULB S u ∧ ∀ l, IsLULB S l → l.domLe u :=
  Iff.rfl

@[simp, grind =]
theorem isLUSup_iff (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUSup S u ↔ IsLUUB S u ∧ ∀ m, IsLUUB S m → u.domLe m :=
  Iff.rfl

/-- Uniqueness of the LU infimum. -/
theorem IsLUInf.eq {S : Set (NonemptyInterval ℝ)} {u v : NonemptyInterval ℝ}
    (hu : IsLUInf S u) (hv : IsLUInf S v) : u = v :=
  domLe_antisymm (hv.2 u hu.1) (hu.2 v hv.1)

/-- Uniqueness of the LU supremum. -/
theorem IsLUSup.eq {S : Set (NonemptyInterval ℝ)} {u v : NonemptyInterval ℝ}
    (hu : IsLUSup S u) (hv : IsLUSup S v) : u = v :=
  domLe_antisymm (hu.2 v hv.1) (hv.2 u hu.1)

/-- Every LU maximum is an LU supremum. -/
theorem IsLUSup.of_isLUMax {S : Set (NonemptyInterval ℝ)} {u : NonemptyInterval ℝ}
    (h : IsLUMax S u) : IsLUSup S u :=
  ⟨h.2, fun _ hm ↦ hm u h.1⟩

/-- Attainment/infimum characterization for interval-valued maps `f : α → NonemptyInterval ℝ`. -/
theorem isLUInf_image_iff {α : Type*} (f : α → NonemptyInterval ℝ) (D : Set α)
    (u : NonemptyInterval ℝ) :
    IsLUInf (f '' D) u ↔
      (∀ x ∈ D, u.domLe (f x)) ∧
      (∀ l : NonemptyInterval ℝ, (∀ x ∈ D, l.domLe (f x)) → l.domLe u) := by
  simp [isLUInf_iff, isLULB_iff]

/-- Endpoint GLB characterization of `IsLUInf`. -/
theorem isLUInf_iff_isGLB (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUInf S u ↔
      IsGLB ((fun x : NonemptyInterval ℝ ↦ x.fst) '' S) u.fst ∧
      IsGLB ((fun x : NonemptyInterval ℝ ↦ x.snd) '' S) u.snd := by
  constructor
  · rintro ⟨hlb, hgreatest⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hlb v hv).1
    · intro a ha
      have hpure : IsLULB S (pure a) := fun v hv ↦
        ⟨ha ⟨v, hv, rfl⟩, (ha ⟨v, hv, rfl⟩).trans v.fst_le_snd⟩
      exact (hgreatest (pure a) hpure).1
    · rintro _ ⟨v, hv, rfl⟩
      exact (hlb v hv).2
    · intro b hb
      let l : NonemptyInterval ℝ := ⟨(min u.fst b, b), min_le_right _ _⟩
      have hl : IsLULB S l := fun v hv ↦
        ⟨(min_le_left _ _).trans (hlb v hv).1, hb ⟨v, hv, rfl⟩⟩
      exact (hgreatest l hl).2
  · rintro ⟨⟨hflb, hfg⟩, ⟨hslb, hsg⟩⟩
    refine ⟨fun v hv ↦ ⟨hflb ⟨v, hv, rfl⟩, hslb ⟨v, hv, rfl⟩⟩, fun l hl ↦ ?_⟩
    exact ⟨hfg fun _ ⟨v, hv, heq⟩ ↦ heq ▸ (hl v hv).1,
      hsg fun _ ⟨v, hv, heq⟩ ↦ heq ▸ (hl v hv).2⟩

/-- Endpoint LUB characterization of `IsLUSup`. -/
theorem isLUSup_iff_isLUB (S : Set (NonemptyInterval ℝ)) (u : NonemptyInterval ℝ) :
    IsLUSup S u ↔
      IsLUB ((fun x : NonemptyInterval ℝ ↦ x.fst) '' S) u.fst ∧
      IsLUB ((fun x : NonemptyInterval ℝ ↦ x.snd) '' S) u.snd := by
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hub v hv).1
    · intro a ha
      let m : NonemptyInterval ℝ := ⟨(a, max a u.snd), le_max_left _ _⟩
      have hm : IsLUUB S m := fun v hv ↦
        ⟨ha ⟨v, hv, rfl⟩, (hub v hv).2.trans (le_max_right _ _)⟩
      exact (hleast m hm).1
    · rintro _ ⟨v, hv, rfl⟩
      exact (hub v hv).2
    · intro b hb
      have hpure : IsLUUB S (pure b) := fun v hv ↦
        ⟨v.fst_le_snd.trans (hb ⟨v, hv, rfl⟩), hb ⟨v, hv, rfl⟩⟩
      exact (hleast (pure b) hpure).2
  · rintro ⟨⟨hfub, hfl⟩, ⟨hsub, hsl⟩⟩
    refine ⟨fun v hv ↦ ⟨hfub ⟨v, hv, rfl⟩, hsub ⟨v, hv, rfl⟩⟩, fun m hm ↦ ?_⟩
    exact ⟨hfl fun _ ⟨v, hv, heq⟩ ↦ heq ▸ (hm v hv).1,
      hsl fun _ ⟨v, hv, heq⟩ ↦ heq ▸ (hm v hv).2⟩

/-- `sInfDom S` satisfies `IsLUInf S` whenever `S` is nonempty and lower-endpoint bounded below. -/
theorem isLUInf_sInfDom {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hf : BddBelow ((fun x : NonemptyInterval ℝ ↦ x.fst) '' S)) :
    IsLUInf S (sInfDom S) :=
  ⟨fun _ hv ↦ sInfDom_domLe hf hv, fun _ hl ↦ domLe_sInfDom hS hl⟩

/-- `sSupDom S` satisfies `IsLUSup S` whenever `S` is nonempty and upper-endpoint bounded above. -/
theorem isLUSup_sSupDom {S : Set (NonemptyInterval ℝ)} (hS : S.Nonempty)
    (hs : BddAbove ((fun x : NonemptyInterval ℝ ↦ x.snd) '' S)) :
    IsLUSup S (sSupDom S) :=
  ⟨fun _ hv ↦ domLe_sSupDom hs hv, fun _ hm ↦ sSupDom_domLe hS hm⟩

/-- Conditional dominance order-completeness (supremum). -/
theorem exists_isLUSup {S : Set (NonemptyInterval ℝ)} (hne : S.Nonempty)
    (hs : BddAbove ((fun x : NonemptyInterval ℝ ↦ x.snd) '' S)) :
    ∃ u : NonemptyInterval ℝ, IsLUSup S u :=
  ⟨sSupDom S, isLUSup_sSupDom hne hs⟩

/-- Conditional dominance order-completeness (infimum). -/
theorem exists_isLUInf {S : Set (NonemptyInterval ℝ)} (hne : S.Nonempty)
    (hf : BddBelow ((fun x : NonemptyInterval ℝ ↦ x.fst) '' S)) :
    ∃ u : NonemptyInterval ℝ, IsLUInf S u :=
  ⟨sInfDom S, isLUInf_sInfDom hne hf⟩

/-- Nonnegative scalar multiplication preserves LU suprema. -/
theorem IsLUSup.smulReal_of_nonneg {S : Set (NonemptyInterval ℝ)} {u : NonemptyInterval ℝ}
    (hu : IsLUSup S u) {k : ℝ} (hk : 0 ≤ k) :
    IsLUSup ((fun v ↦ v.smulReal k) '' S) (u.smulReal k) := by
  rw [isLUSup_iff_isLUB] at hu ⊢
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · have hS : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hu0 : u.fst ≤ u.fst - 1 := hu.1.2 fun _ hy ↦ by simp [hempty] at hy
      linarith
    rcases hS with ⟨v₀, hv₀⟩
    have him : (fun v : NonemptyInterval ℝ ↦ v.smulReal 0) '' S = {0} := by
      ext x
      simp only [Set.mem_image, smulReal_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨v₀, hv₀, h.symm⟩⟩
    rw [him]
    simp [isLUB_singleton]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simp only [fst_smulReal_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (hu.1.1 ⟨v, hv, rfl⟩) hk
    · intro a ha
      simp only [fst_smulReal_of_nonneg hk]
      rw [← le_div_iff₀' hkpos]
      apply hu.1.2
      rintro _ ⟨v, hv, rfl⟩
      rw [le_div_iff₀' hkpos]
      exact ha ⟨v.smulReal k, ⟨v, hv, rfl⟩, fst_smulReal_of_nonneg hk v⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simp only [snd_smulReal_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (hu.2.1 ⟨v, hv, rfl⟩) hk
    · intro b hb
      simp only [snd_smulReal_of_nonneg hk]
      rw [← le_div_iff₀' hkpos]
      apply hu.2.2
      rintro _ ⟨v, hv, rfl⟩
      rw [le_div_iff₀' hkpos]
      exact hb ⟨v.smulReal k, ⟨v, hv, rfl⟩, snd_smulReal_of_nonneg hk v⟩

/-- Minkowski addition preserves LU suprema. -/
theorem IsLUSup.add {S₁ S₂ : Set (NonemptyInterval ℝ)} {u₁ u₂ : NonemptyInterval ℝ}
    (h₁ : IsLUSup S₁ u₁) (h₂ : IsLUSup S₂ u₂) :
    IsLUSup {w | ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, w = v₁ + v₂} (u₁ + u₂) := by
  rw [isLUSup_iff_isLUB] at h₁ h₂ ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
    simp only [fst_add]
    exact add_le_add (h₁.1.1 ⟨v₁, hv₁, rfl⟩) (h₂.1.1 ⟨v₂, hv₂, rfl⟩)
  · intro a ha
    simp only [fst_add]
    have hle1 : u₁.fst ≤ a - u₂.fst := by
      apply h₁.1.2
      rintro _ ⟨v₁, hv₁, rfl⟩
      rw [le_sub_iff_add_le]
      have hle2 : u₂.fst ≤ a - v₁.fst := by
        apply h₂.1.2
        rintro _ ⟨v₂, hv₂, rfl⟩
        rw [le_sub_iff_add_le, add_comm]
        have hmem := ha ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
        simpa [fst_add] using hmem
      linarith
    linarith
  · rintro _ ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
    simp only [snd_add]
    exact add_le_add (h₁.2.1 ⟨v₁, hv₁, rfl⟩) (h₂.2.1 ⟨v₂, hv₂, rfl⟩)
  · intro b hb
    simp only [snd_add]
    have hle1 : u₁.snd ≤ b - u₂.snd := by
      apply h₁.2.2
      rintro _ ⟨v₁, hv₁, rfl⟩
      rw [le_sub_iff_add_le]
      have hle2 : u₂.snd ≤ b - v₁.snd := by
        apply h₂.2.2
        rintro _ ⟨v₂, hv₂, rfl⟩
        rw [le_sub_iff_add_le, add_comm]
        have hmem := hb ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
        simpa [snd_add] using hmem
      linarith
    linarith

/-- An interval map `φ : NonemptyInterval ℝ → NonemptyInterval ℝ` is LU-monotone if
`u.domLe v → (φ u).domLe (φ v)`. -/
class IsLUMonotone (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop where
  /-- Order-preservation under `domLe`. -/
  mono : ∀ ⦃u v : NonemptyInterval ℝ⦄, u.domLe v → (φ u).domLe (φ v)

/-- Definitional characterization of `NonemptyInterval.IsLUMonotone`. -/
theorem isLUMonotone_def (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsLUMonotone φ ↔ ∀ ⦃u v : NonemptyInterval ℝ⦄, u.domLe v → (φ u).domLe (φ v) :=
  ⟨fun h ↦ h.mono, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isLUMonotone_iff (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsLUMonotone φ ↔ ∀ ⦃u v : NonemptyInterval ℝ⦄, u.domLe v → (φ u).domLe (φ v) :=
  isLUMonotone_def φ

/-- An interval map `φ : NonemptyInterval ℝ → NonemptyInterval ℝ` is positively homogeneous if
`φ (u.smulReal α) = (φ u).smulReal α` for all `α ≥ 0`. -/
class IsPosHomogeneous (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop where
  /-- Commutation with nonnegative real scalar multiplication. -/
  smulReal_of_nonneg :
    ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ u : NonemptyInterval ℝ, φ (u.smulReal α) = (φ u).smulReal α

/-- Definitional characterization of `NonemptyInterval.IsPosHomogeneous`. -/
theorem isPosHomogeneous_def (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsPosHomogeneous φ ↔
      ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ u : NonemptyInterval ℝ, φ (u.smulReal α) = (φ u).smulReal α :=
  ⟨fun h ↦ h.smulReal_of_nonneg, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isPosHomogeneous_iff (φ : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsPosHomogeneous φ ↔
      ∀ ⦃α : ℝ⦄, 0 ≤ α → ∀ u : NonemptyInterval ℝ, φ (u.smulReal α) = (φ u).smulReal α :=
  isPosHomogeneous_def φ

/-- Real scalar multiplication by any constant `c` is positively homogeneous. -/
theorem isPosHomogeneous_smulReal (c : ℝ) :
    IsPosHomogeneous (fun u : NonemptyInterval ℝ ↦ u.smulReal c) :=
  ⟨fun α _ u ↦ by rw [smulReal_smulReal, mul_comm c α, ← smulReal_smulReal]⟩

/-- Real scalar multiplication by a nonnegative constant `c ≥ 0` is LU-monotone. -/
theorem isLUMonotone_smulReal_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    IsLUMonotone (fun u : NonemptyInterval ℝ ↦ u.smulReal c) :=
  ⟨fun _ _ h ↦ smulReal_domLe_of_nonneg hc h⟩

end BoundsAndMaps

/-! ### 3. Weak differentiability and Euclidean $gH$-gradient bridge -/

section WeakDiffAndEuclidean

section WeakDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An interval-valued map `h : E → NonemptyInterval ℝ` is weakly differentiable at `x₀` if both
its lower and upper endpoint functions are differentiable at `x₀`. -/
def IsWeaklyDifferentiableAt (h : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  DifferentiableAt ℝ (fun x ↦ (h x).fst) x₀ ∧ DifferentiableAt ℝ (fun x ↦ (h x).snd) x₀

/-- Definitional equality for `NonemptyInterval.IsWeaklyDifferentiableAt`. -/
theorem isWeaklyDifferentiableAt_def (h : E → NonemptyInterval ℝ) (x₀ : E) :
    IsWeaklyDifferentiableAt h x₀ =
      (DifferentiableAt ℝ (fun x ↦ (h x).fst) x₀ ∧ DifferentiableAt ℝ (fun x ↦ (h x).snd) x₀) :=
  (rfl)

@[simp, grind =]
theorem isWeaklyDifferentiableAt_iff {h : E → NonemptyInterval ℝ} {x₀ : E} :
    IsWeaklyDifferentiableAt h x₀ ↔
      DifferentiableAt ℝ (fun x ↦ (h x).fst) x₀ ∧ DifferentiableAt ℝ (fun x ↦ (h x).snd) x₀ :=
  Iff.rfl

/-- An interval-valued map `h : E → NonemptyInterval ℝ` is weakly differentiable on `S` if it is
weakly differentiable at every point of `S`. -/
def IsWeaklyDifferentiableOn (h : E → NonemptyInterval ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, IsWeaklyDifferentiableAt h x

/-- Definitional equality for `NonemptyInterval.IsWeaklyDifferentiableOn`. -/
theorem isWeaklyDifferentiableOn_def (h : E → NonemptyInterval ℝ) (S : Set E) :
    IsWeaklyDifferentiableOn h S = ∀ x ∈ S, IsWeaklyDifferentiableAt h x :=
  (rfl)

@[simp, grind =]
theorem isWeaklyDifferentiableOn_iff {h : E → NonemptyInterval ℝ} {S : Set E} :
    IsWeaklyDifferentiableOn h S ↔ ∀ x ∈ S, IsWeaklyDifferentiableAt h x :=
  Iff.rfl

end WeakDifferentiability

/-- Weak differentiability of `h : ℝ → NonemptyInterval ℝ` at `x₀` implies $gH$-differentiability
with derivative `[min (deriv h^L x₀) (deriv h^U x₀), max (deriv h^L x₀) (deriv h^U x₀)]`. -/
theorem IsWeaklyDifferentiableAt.hasGHDerivAt {h : ℝ → NonemptyInterval ℝ} {x₀ : ℝ}
    (hw : IsWeaklyDifferentiableAt h x₀) :
    HasGHDerivAt h
      ⟨(min (deriv (fun x ↦ (h x).fst) x₀) (deriv (fun x ↦ (h x).snd) x₀),
        max (deriv (fun x ↦ (h x).fst) x₀) (deriv (fun x ↦ (h x).snd) x₀)), min_le_max⟩
      x₀ :=
  hasGHDerivAt_of_hasDerivAt hw.1.hasDerivAt hw.2.hasDerivAt

/-- Counterexample showing $gH$-differentiability does not imply weak differentiability:
`h(x) = [-|x|, |x|]` has $gH$-derivative `[-1, 1]` at `0` without being weakly differentiable. -/
theorem ghDifferentiableAt_abs_not_weakly :
    let h : ℝ → NonemptyInterval ℝ := fun x ↦ ⟨(-|x|, |x|), by linarith [abs_nonneg x]⟩
    HasGHDerivAt h ⟨(-1, 1), by norm_num⟩ 0 ∧ ¬ IsWeaklyDifferentiableAt h 0 := by
  intro h
  refine ⟨?_, fun hw ↦ not_differentiableAt_abs_zero hw.2⟩
  rw [hasGHDerivAt_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ 0 := ht
  symm
  refine NonemptyInterval.toProd_injective (Prod.ext ?_ ?_)
  · change (((h (0 + t)).ghSub (h 0)).smulReal t⁻¹).fst = (-1 : ℝ)
    rw [fst_smulReal, fst_ghSub, snd_ghSub]
    dsimp [h]
    simp only [zero_add, abs_zero, neg_zero, sub_zero]
    have hle : -|t| ≤ |t| := by linarith [abs_nonneg t]
    rw [min_eq_left hle, max_eq_right hle]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have habs : |t| = -t := abs_of_neg hlt
      rw [habs, neg_neg, mul_neg, inv_mul_cancel₀ hne]
      norm_num
    · have habs : |t| = t := abs_of_pos hgt
      rw [habs, mul_neg, inv_mul_cancel₀ hne]
      norm_num
  · change (((h (0 + t)).ghSub (h 0)).smulReal t⁻¹).snd = (1 : ℝ)
    rw [snd_smulReal, fst_ghSub, snd_ghSub]
    dsimp [h]
    simp only [zero_add, abs_zero, neg_zero, sub_zero]
    have hle : -|t| ≤ |t| := by linarith [abs_nonneg t]
    rw [min_eq_left hle, max_eq_right hle]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have habs : |t| = -t := abs_of_neg hlt
      rw [habs, neg_neg, mul_neg, inv_mul_cancel₀ hne]
      norm_num
    · have habs : |t| = t := abs_of_pos hgt
      rw [habs, mul_neg, inv_mul_cancel₀ hne]
      norm_num

section EuclideanPartial

variable {ι : Type*}

private lemma toLp_update_eq_add_smul {d : DecidableEq ι} (ζ : EuclideanSpace ℝ ι) (i : ι)
    (t : ℝ) :
    WithLp.toLp 2 (@Function.update ι (fun _ ↦ ℝ) d (WithLp.ofLp ζ) i ((WithLp.ofLp ζ) i + t)) =
      ζ + t • WithLp.toLp 2 (let _ := d; Pi.single i (1 : ℝ)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Coordinate-slice characterization of `HasGHPartialDerivAt` on `EuclideanSpace ℝ ι`. -/
theorem hasGHPartialDerivAt_euclidean_iff [DecidableEq ι]
    (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ) (d : NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) (i : ι) :
    HasGHPartialDerivAt (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x)) d (WithLp.ofLp ζ) i ↔
      HasGHDerivAt (fun t : ℝ ↦ h (ζ + t • EuclideanSpace.single i 1)) d 0 := by
  rw [hasGHPartialDerivAt_def, hasGHDerivAt_def]
  have hsingle :
      WithLp.toLp 2 (let _ := Classical.decEq ι; Pi.single i (1 : ℝ)) =
        EuclideanSpace.single i 1 := by
    dsimp only
    rw [show Classical.decEq ι = ‹DecidableEq ι› from Subsingleton.elim _ _]
    rfl
  have hfun : ∀ t : ℝ,
      h (WithLp.toLp 2
        (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) (WithLp.ofLp ζ) i
          ((WithLp.ofLp ζ) i + t))) =
        h (ζ + t • EuclideanSpace.single i 1) := by
    intro t
    rw [toLp_update_eq_add_smul, hsingle]
  have h0 : h (WithLp.toLp 2 (WithLp.ofLp ζ)) = h (ζ + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simp
  simp only [zero_add, h0]
  simp_rw [hfun]

/-- The `i`-th partial $gH$-derivative of `h : EuclideanSpace ℝ ι → NonemptyInterval ℝ` at `ζ`. -/
noncomputable def ghPartialDerivEuclidean (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) (i : ι) : NonemptyInterval ℝ :=
  ghPartialDeriv (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x)) (WithLp.ofLp ζ) i

/-- Definitional equality for `NonemptyInterval.ghPartialDerivEuclidean`. -/
theorem ghPartialDerivEuclidean_def (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) (i : ι) :
    ghPartialDerivEuclidean h ζ i =
      ghPartialDeriv (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x)) (WithLp.ofLp ζ) i :=
  (rfl)

/-- The $gH$-gradient of `h : EuclideanSpace ℝ ι → NonemptyInterval ℝ` at `ζ`. -/
noncomputable def ghGradEuclidean (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) : ι → NonemptyInterval ℝ :=
  ghGrad (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x)) (WithLp.ofLp ζ)

/-- Definitional equality for `NonemptyInterval.ghGradEuclidean`. -/
theorem ghGradEuclidean_def (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) :
    ghGradEuclidean h ζ = ghGrad (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x)) (WithLp.ofLp ζ) :=
  (rfl)

@[simp, grind =]
theorem ghGradEuclidean_apply (h : EuclideanSpace ℝ ι → NonemptyInterval ℝ)
    (ζ : EuclideanSpace ℝ ι) (i : ι) :
    ghGradEuclidean h ζ i = ghPartialDerivEuclidean h ζ i :=
  (rfl)

private lemma hasDerivAt_slice_euclidean [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {ζ : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f ζ) (i : ι) :
    HasDerivAt
      (fun t : ℝ ↦ f (WithLp.toLp 2
        (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) (WithLp.ofLp ζ) i
          ((WithLp.ofLp ζ) i + t))))
      (gradient f ζ i) 0 := by
  classical
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hcurve : HasDerivAt (fun t : ℝ ↦ ζ + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add ζ
  have hfun :
      (fun t : ℝ ↦ f (WithLp.toLp 2
        (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) (WithLp.ofLp ζ) i
          ((WithLp.ofLp ζ) i + t)))) = fun t : ℝ ↦ f (ζ + t • e) := by
    funext t
    have heq := toLp_update_eq_add_smul (d := Classical.decEq ι) ζ i t
    exact congrArg f heq
  rw [hfun]
  have hfgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient f ζ))
      (ζ + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have hcomp := hfgrad.comp_hasDerivAt (0 : ℝ) hcurve
  have hinner :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient f ζ)) e = gradient f ζ i := by
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [e, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simpa only [Function.comp_def, hinner] using hcomp

/-- Weak differentiability of `h` at `ζ` implies existence and the exact endpoint formula for the
`i`-th partial $gH$-derivative in terms of the classical gradients of `h^L` and `h^U`. -/
theorem IsWeaklyDifferentiableAt.hasGHPartialDerivAt [Fintype ι]
    {h : EuclideanSpace ℝ ι → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ ι}
    (hw : IsWeaklyDifferentiableAt h ζ) (i : ι) :
    HasGHPartialDerivAt (fun x : ι → ℝ ↦ h (WithLp.toLp 2 x))
      ⟨(min (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i),
        max (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i)), min_le_max⟩
      (WithLp.ofLp ζ) i :=
  hasGHPartialDerivAt_of_hasDerivAt (hasDerivAt_slice_euclidean hw.1 i)
    (hasDerivAt_slice_euclidean hw.2 i)

/-- Under weak differentiability at `ζ`, `ghPartialDerivEuclidean h ζ i` equals
`[min (∇ h^L ζ i) (∇ h^U ζ i), max (∇ h^L ζ i) (∇ h^U ζ i)]`. -/
theorem IsWeaklyDifferentiableAt.ghPartialDerivEuclidean_eq [Fintype ι]
    {h : EuclideanSpace ℝ ι → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ ι}
    (hw : IsWeaklyDifferentiableAt h ζ) (i : ι) :
    ghPartialDerivEuclidean h ζ i =
      ⟨(min (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i),
        max (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i)),
        min_le_max⟩ :=
  (hw.hasGHPartialDerivAt i).ghPartialDeriv_eq

/-- Under weak differentiability at `ζ`, `ghGradEuclidean h ζ i` equals
`[min (∇ h^L ζ i) (∇ h^U ζ i), max (∇ h^L ζ i) (∇ h^U ζ i)]`. -/
theorem IsWeaklyDifferentiableAt.ghGradEuclidean_apply_eq [Fintype ι]
    {h : EuclideanSpace ℝ ι → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ ι}
    (hw : IsWeaklyDifferentiableAt h ζ) (i : ι) :
    ghGradEuclidean h ζ i =
      ⟨(min (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i),
        max (gradient (fun x ↦ (h x).fst) ζ i) (gradient (fun x ↦ (h x).snd) ζ i)),
        min_le_max⟩ :=
  (hw.hasGHPartialDerivAt i).ghGrad_apply_eq

end EuclideanPartial

end WeakDiffAndEuclidean

/-! ### 4. Signed vector--interval $gH$-inner product and endpoint collapse -/

section GHInnerProduct

variable {ι : Type*}

/-- Signed vector--interval $gH$-inner product of `ν : EuclideanSpace ℝ ι` with an interval tuple
`U : ι → NonemptyInterval ℝ`:
`(∑_{i : ν i ≥ 0} ν i ⊙ U i) ⊖_{gH} (∑_{k : ν k < 0} |ν k| ⊙ U k)`. -/
noncomputable def ghInner [Fintype ι] (ν : EuclideanSpace ℝ ι) (U : ι → NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  let _ := Classical.propDecidable
  (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ ν i), (U i).smulReal (ν i)).ghSub
    (∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), (U k).smulReal |ν k|)

/-- Definitional equality for `NonemptyInterval.ghInner`. -/
theorem ghInner_def [Fintype ι] (ν : EuclideanSpace ℝ ι) (U : ι → NonemptyInterval ℝ) :
    ghInner ν U =
      let _ := Classical.propDecidable
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ ν i), (U i).smulReal (ν i)).ghSub
        (∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), (U k).smulReal |ν k|) :=
  (rfl)

@[simp, grind =]
theorem ghInner_zero_left [Fintype ι] (U : ι → NonemptyInterval ℝ) :
    ghInner (0 : EuclideanSpace ℝ ι) U = 0 := by
  classical
  rw [ghInner_def]
  dsimp only
  have h1 :
      (∑ i ∈ Finset.univ.filter (fun i : ι ↦ (0 : ℝ) ≤ (0 : EuclideanSpace ℝ ι) i),
        (U i).smulReal ((0 : EuclideanSpace ℝ ι) i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  have h2 : Finset.univ.filter (fun k : ι ↦ (0 : EuclideanSpace ℝ ι) k < 0) = ∅ := by
    ext k
    simp
  rw [h1, h2, Finset.sum_empty, ghSub_zero]

@[simp, grind =]
theorem ghInner_zero_right [Fintype ι] (ν : EuclideanSpace ℝ ι) :
    ghInner ν (fun _ ↦ (0 : NonemptyInterval ℝ)) = 0 := by
  classical
  rw [ghInner_def]
  simp only [zero_smulReal, Finset.sum_const_zero, ghSub_self]

/-- For coordinatewise nonnegative vectors `ν`, `ghInner ν U` agrees with `piDotInterval`. -/
theorem ghInner_eq_piDotInterval_of_nonneg [Fintype ι] {ν : EuclideanSpace ℝ ι}
    (hν : ∀ i, 0 ≤ ν i) (U : ι → NonemptyInterval ℝ) :
    ghInner ν U = piDotInterval (WithLp.ofLp ν) U := by
  classical
  rw [ghInner_def, piDotInterval_def]
  dsimp only
  have hpos : Finset.univ.filter (fun i : ι ↦ 0 ≤ ν i) = Finset.univ := by
    ext i
    simp [hν i]
  have hneg : Finset.univ.filter (fun k : ι ↦ ν k < 0) = ∅ := by
    ext k
    simp [not_lt.mpr (hν k)]
  rw [hpos, hneg, Finset.sum_empty, ghSub_zero]

private lemma fst_sum_nonneg_smulReal (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (U : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, (U i).smulReal (c i)).fst = ∑ i ∈ s, c i * (U i).fst := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fst_add, Finset.sum_insert ha,
      fst_smulReal_of_nonneg (hc a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)]

private lemma snd_sum_nonneg_smulReal (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (U : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, (U i).smulReal (c i)).snd = ∑ i ∈ s, c i * (U i).snd := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, snd_add, Finset.sum_insert ha,
      snd_smulReal_of_nonneg (hc a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)]

private lemma fst_sum_ghInner_eq [Fintype ι] (ν : EuclideanSpace ℝ ι)
    (U : ι → NonemptyInterval ℝ) :
    let _ := Classical.propDecidable
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ ν i), (U i).smulReal (ν i)).fst -
        (∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), (U k).smulReal |ν k|).fst =
      ∑ i : ι, ν i * (U i).fst := by
  classical
  dsimp only
  rw [fst_sum_nonneg_smulReal _ _ (fun i hi ↦ (Finset.mem_filter.mp hi).2),
    fst_sum_nonneg_smulReal _ _ (fun k _ ↦ abs_nonneg _)]
  have hneg :
      ∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), |ν k| * (U k).fst =
        - ∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), ν k * (U k).fst := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [abs_of_neg (Finset.mem_filter.mp hk).2, neg_mul]
  rw [hneg, sub_neg_eq_add]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 ≤ ν i)
    (fun i ↦ ν i * (U i).fst)
  simpa only [not_le] using hpart

private lemma snd_sum_ghInner_eq [Fintype ι] (ν : EuclideanSpace ℝ ι)
    (U : ι → NonemptyInterval ℝ) :
    let _ := Classical.propDecidable
    (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ ν i), (U i).smulReal (ν i)).snd -
        (∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), (U k).smulReal |ν k|).snd =
      ∑ i : ι, ν i * (U i).snd := by
  classical
  dsimp only
  rw [snd_sum_nonneg_smulReal _ _ (fun i hi ↦ (Finset.mem_filter.mp hi).2),
    snd_sum_nonneg_smulReal _ _ (fun k _ ↦ abs_nonneg _)]
  have hneg :
      ∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), |ν k| * (U k).snd =
        - ∑ k ∈ Finset.univ.filter (fun k ↦ ν k < 0), ν k * (U k).snd := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [abs_of_neg (Finset.mem_filter.mp hk).2, neg_mul]
  rw [hneg, sub_neg_eq_add]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 ≤ ν i)
    (fun i ↦ ν i * (U i).snd)
  simpa only [not_le] using hpart

/-- Exact endpoint formula for `ghInner` when every interval `U i` has its endpoints in the fixed
pair `(a i, b i)` uniformly ordered across all coordinates. -/
theorem ghInner_of_uniform_order [Fintype ι] (ν a b : EuclideanSpace ℝ ι)
    (U : ι → NonemptyInterval ℝ)
    (hU : ∀ i, U i = ⟨(min (a i) (b i), max (a i) (b i)), min_le_max⟩)
    (hord : (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i)) :
    ghInner ν U =
      ⟨(min (inner ℝ ν a) (inner ℝ ν b), max (inner ℝ ν a) (inner ℝ ν b)), min_le_max⟩ := by
  classical
  have hinner_a : inner ℝ ν a = ∑ i : ι, ν i * a i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hinner_b : inner ℝ ν b = ∑ i : ι, ν i * b i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rcases hord with hab | hba
  · have hfst : ∀ i, (U i).fst = a i := fun i ↦ by
      rw [hU i]
      exact min_eq_left (hab i)
    have hsnd : ∀ i, (U i).snd = b i := fun i ↦ by
      rw [hU i]
      exact max_eq_right (hab i)
    ext
    · rw [ghInner_def, fst_ghSub, fst_sum_ghInner_eq, snd_sum_ghInner_eq, hinner_a, hinner_b]
      simp only [hfst, hsnd]
    · rw [ghInner_def, snd_ghSub, fst_sum_ghInner_eq, snd_sum_ghInner_eq, hinner_a, hinner_b]
      simp only [hfst, hsnd]
  · have hfst : ∀ i, (U i).fst = b i := fun i ↦ by
      rw [hU i]
      exact min_eq_right (hba i)
    have hsnd : ∀ i, (U i).snd = a i := fun i ↦ by
      rw [hU i]
      exact max_eq_left (hba i)
    ext
    · rw [ghInner_def, fst_ghSub, fst_sum_ghInner_eq, snd_sum_ghInner_eq, hinner_a, hinner_b,
        min_comm]
      simp only [hfst, hsnd]
    · rw [ghInner_def, snd_ghSub, fst_sum_ghInner_eq, snd_sum_ghInner_eq, hinner_a, hinner_b,
        max_comm]
      simp only [hfst, hsnd]

/-- Negating the vector argument negates `ghInner`. -/
theorem ghInner_neg_left [Fintype ι] (ν : EuclideanSpace ℝ ι) (U : ι → NonemptyInterval ℝ) :
    ghInner (-ν) U = -(ghInner ν U) := by
  classical
  have hfst_sum :
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ (-ν) i), (U i).smulReal ((-ν) i)).fst -
          (∑ k ∈ Finset.univ.filter (fun k ↦ (-ν) k < 0), (U k).smulReal |(-ν) k|).fst =
        -(∑ i : ι, ν i * (U i).fst) := by
    rw [fst_sum_ghInner_eq]
    simp [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hsnd_sum :
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ (-ν) i), (U i).smulReal ((-ν) i)).snd -
          (∑ k ∈ Finset.univ.filter (fun k ↦ (-ν) k < 0), (U k).smulReal |(-ν) k|).snd =
        -(∑ i : ι, ν i * (U i).snd) := by
    rw [snd_sum_ghInner_eq]
    simp [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ext
  · rw [fst_neg, ghInner_def, fst_ghSub, ghInner_def, snd_ghSub, hfst_sum, hsnd_sum,
      fst_sum_ghInner_eq, snd_sum_ghInner_eq, min_neg_neg]
  · rw [snd_neg, ghInner_def, snd_ghSub, ghInner_def, fst_ghSub, hfst_sum, hsnd_sum,
      fst_sum_ghInner_eq, snd_sum_ghInner_eq, max_neg_neg]

/-- Exact endpoint collapse for `ghInner ν (ghGradEuclidean h ζ)` when the classical gradients of
`h^L` and `h^U` at `ζ` are uniformly ordered coordinatewise. -/
theorem ghInner_ghGradEuclidean_of_uniform_order [Fintype ι]
    {h : EuclideanSpace ℝ ι → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ ι}
    (hw : IsWeaklyDifferentiableAt h ζ) (ν : EuclideanSpace ℝ ι)
    (hord : (∀ i, gradient (fun x ↦ (h x).fst) ζ i ≤ gradient (fun x ↦ (h x).snd) ζ i) ∨
      (∀ i, gradient (fun x ↦ (h x).snd) ζ i ≤ gradient (fun x ↦ (h x).fst) ζ i)) :
    ghInner ν (ghGradEuclidean h ζ) =
      ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
        max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ :=
  ghInner_of_uniform_order ν _ _ (ghGradEuclidean h ζ)
    (fun i ↦ hw.ghGradEuclidean_apply_eq i) hord

/-- Unconditional endpoint collapse of `ghInner ν (ghGradEuclidean h ζ)` in dimension `1`. -/
theorem ghInner_ghGradEuclidean_fin_one
    {h : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ (Fin 1)}
    (hw : IsWeaklyDifferentiableAt h ζ) (ν : EuclideanSpace ℝ (Fin 1)) :
    ghInner ν (ghGradEuclidean h ζ) =
      ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
        max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
          (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ := by
  refine ghInner_ghGradEuclidean_of_uniform_order hw ν ?_
  rcases le_total (gradient (fun x ↦ (h x).fst) ζ 0)
      (gradient (fun x ↦ (h x).snd) ζ 0) with hle | hle
  · exact Or.inl fun i ↦ by fin_cases i; exact hle
  · exact Or.inr fun i ↦ by fin_cases i; exact hle

/-- Degenerate collapse when `∇ h^L ζ = ∇ h^U ζ`: `ghInner ν (ghGradEuclidean h ζ)` equals
`pure (inner ℝ ν (∇ h^L ζ))`. -/
theorem ghInner_ghGradEuclidean_of_gradient_eq [Fintype ι]
    {h : EuclideanSpace ℝ ι → NonemptyInterval ℝ} {ζ : EuclideanSpace ℝ ι}
    (hw : IsWeaklyDifferentiableAt h ζ)
    (heq : gradient (fun x ↦ (h x).fst) ζ = gradient (fun x ↦ (h x).snd) ζ)
    (ν : EuclideanSpace ℝ ι) :
    ghInner ν (ghGradEuclidean h ζ) = pure (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ)) := by
  have hord : ∀ i, gradient (fun x ↦ (h x).fst) ζ i ≤ gradient (fun x ↦ (h x).snd) ζ i :=
    fun i ↦ by rw [heq]
  rw [ghInner_ghGradEuclidean_of_uniform_order hw ν (Or.inl hord)]
  ext <;> simp [heq]

/-- Two-dimensional sharpness counterexample showing mixed-sign partial ordering prevents
unconditional endpoint collapse of `ghInner ν (ghGradEuclidean h ζ)`. -/
theorem exists_ghInner_ghGradEuclidean_ne_endpoints :
    let h : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun x ↦
      ⟨(x 0 + 2 * x 1, max (x 0 + 2 * x 1) (2 * x 0 + x 1 + 10)), le_max_left _ _⟩
    let ζ : EuclideanSpace ℝ (Fin 2) := 0
    let ν : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    IsWeaklyDifferentiableAt h ζ ∧
      ghInner ν (ghGradEuclidean h ζ) = ⟨(2, 4), by norm_num⟩ ∧
      ghInner ν (ghGradEuclidean h ζ) ≠
        ⟨(min (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
            (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ)),
          max (inner ℝ ν (gradient (fun x ↦ (h x).fst) ζ))
            (inner ℝ ν (gradient (fun x ↦ (h x).snd) ζ))), min_le_max⟩ := by
  intro h ζ ν
  let gL : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let gU : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  have hfL : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (h x).fst)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gL) ζ := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (h x).fst) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gL) x := by
      ext x
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [h, RCLike.inner_apply, starRingEnd_apply, star_trivial, gL]
      norm_num
      ring
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt _
  have hgradL : HasGradientAt (fun x ↦ (h x).fst) gL ζ :=
    hasGradientAt_iff_hasFDerivAt.mpr hfL
  have hfU_lin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + x 1 + 10)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gU) ζ := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + x 1) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gU) x := by
      ext x
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, gU]
      norm_num
      ring
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + x 1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gU) ζ := by
      rw [hlin]
      exact ContinuousLinearMap.hasFDerivAt _
    simpa only using h1.add_const (10 : ℝ)
  have heq_nhds : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (h x).snd) =ᶠ[𝓝 ζ]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + x 1 + 10) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * x 0 + x 1 + 10) - (x 0 + 2 * x 1)) := by
      fun_prop
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) |
        0 < (2 * x 0 + x 1 + 10) - (x 0 + 2 * x 1)} := isOpen_lt continuous_const hcont
    have hmem : ζ ∈ {x : EuclideanSpace ℝ (Fin 2) |
        0 < (2 * x 0 + x 1 + 10) - (x 0 + 2 * x 1)} := by
      simp [ζ]
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have hle : x 0 + 2 * x 1 ≤ 2 * x 0 + x 1 + 10 := by linarith [hx.le]
    change max (x 0 + 2 * x 1) (2 * x 0 + x 1 + 10) = _
    exact max_eq_right hle
  have hfU : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (h x).snd)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gU) ζ :=
    hfU_lin.congr_of_eventuallyEq heq_nhds
  have hgradU : HasGradientAt (fun x ↦ (h x).snd) gU ζ :=
    hasGradientAt_iff_hasFDerivAt.mpr hfU
  have hw : IsWeaklyDifferentiableAt h ζ := ⟨hgradL.differentiableAt, hgradU.differentiableAt⟩
  have hgL_eq : gradient (fun x ↦ (h x).fst) ζ = gL := hgradL.gradient
  have hgU_eq : gradient (fun x ↦ (h x).snd) ζ = gU := hgradU.gradient
  have hgrad_part : ∀ i : Fin 2, ghGradEuclidean h ζ i = ⟨(1, 2), by norm_num⟩ := by
    intro i
    rw [hw.ghGradEuclidean_apply_eq i, hgL_eq, hgU_eq]
    fin_cases i <;> ext <;> norm_num [gL, gU]
  have hgh : ghInner ν (ghGradEuclidean h ζ) = ⟨(2, 4), by norm_num⟩ := by
    have hord : ∀ i : Fin 2, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) i ≤
        (!₂[2, 2] : EuclideanSpace ℝ (Fin 2)) i := fun i ↦ by fin_cases i <;> norm_num
    have hconst := ghInner_of_uniform_order ν (!₂[1, 1]) (!₂[2, 2]) (ghGradEuclidean h ζ)
      (fun i ↦ by
        rw [hgrad_part i]
        fin_cases i <;> ext <;> norm_num)
      (Or.inl hord)
    rw [hconst]
    have hin1 : inner ℝ ν (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ν]
      norm_num
    have hin2 : inner ℝ ν (!₂[2, 2] : EuclideanSpace ℝ (Fin 2)) = 4 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ν]
      norm_num
    rw [hin1, hin2]
    ext <;> norm_num
  refine ⟨hw, hgh, ?_⟩
  rw [hgh, hgL_eq, hgU_eq]
  have hinL : inner ℝ ν gL = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ν, gL]
    norm_num
  have hinU : inner ℝ ν gU = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ν, gU]
    norm_num
  rw [hinL, hinU]
  intro heq
  have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) heq
  norm_num at hfst

end GHInnerProduct

end NonemptyInterval
