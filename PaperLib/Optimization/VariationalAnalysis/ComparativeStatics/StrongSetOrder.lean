/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Veinott's Strong Set Order and Topkis's Correspondence Monotonicity

Lattice-theoretic comparative statics of optimal solution correspondences without convexity or
uniqueness assumptions, following Veinott (1989) and Topkis (1998), *Supermodularity and
Complementarity*, Princeton University Press:

1. **Veinott's strong set order (`PaperLib.Optimization.ComparativeStatics.StrongSetLE`)**:
   The induced lattice set relation `StrongSetLE A B` requiring `a ⊓ b ∈ A` and `a ⊔ b ∈ B` for all
   `a ∈ A` and `b ∈ B`, sublattice self-comparability (`strongSetLE_self_iff`), reflexivity on
   linear orders (`strongSetLE_refl`), transitivity and antisymmetry on nonempty sets in arbitrary
   lattices (`StrongSetLE.trans`, `StrongSetLE.antisymm`), weak upper and lower domination
   (`StrongSetLE.exists_ge_of_nonempty`, `StrongSetLE.exists_le_of_nonempty`), interval
   monotonicity (`strongSetLE_Icc`), pushforward along monotone maps between linear orders
   (`StrongSetLE.image_of_monotone`), and extremal element monotonicity on finite nonempty sets
   (`StrongSetLE.min'_le`, `StrongSetLE.max'_le`).
2. **Maximizer and minimizer correspondences
   (`PaperLib.Optimization.ComparativeStatics.argmaxSet`, `argminSet'`, `argmaxFinset`,
   `argminFinset`)**:
   Set-valued and finite-set-valued global maximizer and minimizer correspondences, bridges to
   `IsMaxOn` and `IsMinOn`, negation dualities (`argminSet_eq_argmaxSet_neg`,
   `argmaxSet_eq_argminSet_neg`, `argminFinset_eq_argmaxFinset_neg`), coercion identities
   (`coe_argmaxFinset`, `coe_argminFinset`), and finite nonemptiness (`argmaxFinset_nonempty`,
   `argminFinset_nonempty`).
3. **Topkis's monotonicity theorem for correspondences**:
   Strong set order monotonicity of `argmaxSet` and `argminSet'` under pairwise difference bounds
   (`strongSetLE_argmaxSet_of_strongSetLE_of_diff_le`, `strongSetLE_argmaxSet_of_diff_le`,
   `strongSetLE_argminSet_of_diff_ge`) and parametric increasing or decreasing differences
   (`strongSetLE_argmaxSet_of_strongSetLE_of_hasIncreasingDifferencesOn`,
   `strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn`,
   `strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn`,
   `strongSetLE_argminSet_of_strongSetLE_of_hasDecreasingDifferencesOn`,
   `strongSetLE_argminSet_of_hasDecreasingDifferencesOn`,
   `strongSetLE_argminSet_of_hasIncreasingDifferencesOn`), complete elementwise domination under
   strict increasing differences (`le_of_mem_argmaxSet_of_hasStrictIncreasingDifferencesOn`), and
   monotonicity/antitonicity of finite-action smallest and largest optimal selectors (`Finset.min'`
   and `Finset.max'`).
4. **Sharpness under ties**:
   A private finite witness on `Fin 2` with weak increasing differences and multiple maximizers
   demonstrating that arbitrary maximizer selections need not be monotone even though `StrongSetLE`
   and extremal selector monotonicity hold.

## Main declarations

All public declarations below live in `namespace PaperLib.Optimization.ComparativeStatics`:

- `StrongSetLE`, `strongSetLE_def`, `strongSetLE_iff`, `strongSetLE_empty_left`,
  `strongSetLE_empty_right`, `strongSetLE_singleton_iff`, `strongSetLE_self_iff`,
  `StrongSetLE.trans`, `StrongSetLE.antisymm`, `StrongSetLE.exists_ge_of_nonempty`,
  `StrongSetLE.exists_le_of_nonempty`, `strongSetLE_Icc`, `strongSetLE_refl`,
  `strongSetLE_iff_swap_mem`, `StrongSetLE.image_of_monotone`, `StrongSetLE.min'_le`,
  `StrongSetLE.max'_le`.
- `argmaxSet`, `argminSet'`, `argmaxFinset`, `argminFinset`, `argminSet_eq_argmaxSet_neg`,
  `coe_argmaxFinset`, `coe_argminFinset`, `argmaxFinset_nonempty`, `argminFinset_nonempty`.
- `strongSetLE_argmaxSet_of_strongSetLE_of_diff_le`, `strongSetLE_argmaxSet_of_diff_le`,
  `strongSetLE_argminSet_of_diff_ge`,
  `strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn`,
  `strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn`,
  `strongSetLE_argminSet_of_hasDecreasingDifferencesOn`,
  `strongSetLE_argminSet_of_hasIncreasingDifferencesOn`,
  `le_of_mem_argmaxSet_of_hasStrictIncreasingDifferencesOn`.
- `monotoneOn_min_argmaxFinset_of_hasIncreasingDifferencesOn`,
  `monotoneOn_max_argmaxFinset_of_hasIncreasingDifferencesOn`,
  `antitoneOn_min_argmaxFinset_of_hasDecreasingDifferencesOn`,
  `antitoneOn_max_argmaxFinset_of_hasDecreasingDifferencesOn`,
  `monotoneOn_min_argminFinset_of_hasDecreasingDifferencesOn`,
  `monotoneOn_max_argminFinset_of_hasDecreasingDifferencesOn`,
  `antitoneOn_min_argminFinset_of_hasIncreasingDifferencesOn`,
  `antitoneOn_max_argminFinset_of_hasIncreasingDifferencesOn`.

## References

* Matthew Francis Dixon, *Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy
  for Sequential Decision Authority*, arXiv:2606.29406 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.ComparativeStatics

section StrongSetOrderLattice

variable {X : Type*} [Lattice X]

/-- Veinott's strong set order on subsets of a lattice: `StrongSetLE A B` holds if for every
`a ∈ A` and `b ∈ B`, their meet `a ⊓ b` belongs to `A` and their join `a ⊔ b` belongs to `B`. -/
def StrongSetLE (A B : Set X) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a ⊓ b ∈ A ∧ a ⊔ b ∈ B

/-- Explicit definitional unfolding of `StrongSetLE`. -/
theorem strongSetLE_def (A B : Set X) :
    StrongSetLE A B = (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a ⊓ b ∈ A ∧ a ⊔ b ∈ B) := by
  rfl

/-- Logical characterization of `StrongSetLE` via pointwise meet and join closure. -/
@[grind =]
theorem strongSetLE_iff {A B : Set X} :
    StrongSetLE A B ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a ⊓ b ∈ A ∧ a ⊔ b ∈ B := by
  rfl

/-- Under `StrongSetLE A B`, the meet `a ⊓ b` of `a ∈ A` and `b ∈ B` lies in `A`. -/
theorem StrongSetLE.inf_mem {A B : Set X} (h : StrongSetLE A B) {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) : a ⊓ b ∈ A := by
  exact (h ha hb).1

/-- Under `StrongSetLE A B`, the join `a ⊔ b` of `a ∈ A` and `b ∈ B` lies in `B`. -/
theorem StrongSetLE.sup_mem {A B : Set X} (h : StrongSetLE A B) {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) : a ⊔ b ∈ B := by
  exact (h ha hb).2

/-- The empty set precedes every subset in Veinott's strong set order. -/
theorem strongSetLE_empty_left (B : Set X) : StrongSetLE ∅ B := by
  intro _ ha
  exact False.elim ha

/-- Every subset precedes the empty set in Veinott's strong set order. -/
theorem strongSetLE_empty_right (A : Set X) : StrongSetLE A ∅ := by
  intro _ _ _ hb
  exact False.elim hb

/-- Two singleton subsets are ordered in `StrongSetLE` if and only if their elements are ordered in
`X`. -/
theorem strongSetLE_singleton_iff {a b : X} :
    StrongSetLE ({a} : Set X) {b} ↔ a ≤ b := by
  rw [strongSetLE_iff]
  refine ⟨fun h ↦ ?_, fun hab x hx y hy ↦ ?_⟩
  · have hmem := (h rfl rfl).1
    rw [Set.mem_singleton_iff, inf_eq_left] at hmem
    exact hmem
  · rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact ⟨Set.mem_singleton_iff.mpr (inf_eq_left.mpr hab),
      Set.mem_singleton_iff.mpr (sup_eq_right.mpr hab)⟩

/-- Sublattice characterization: `StrongSetLE A A` holds if and only if `A` is closed under binary
meets and joins. -/
theorem strongSetLE_self_iff {A : Set X} :
    StrongSetLE A A ↔ ∀ a ∈ A, ∀ b ∈ A, a ⊓ b ∈ A ∧ a ⊔ b ∈ A := by
  rfl

/-- Transitivity of `StrongSetLE` through any nonempty intermediate set in an arbitrary lattice. -/
theorem StrongSetLE.trans {A B C : Set X} (hB : B.Nonempty)
    (hAB : StrongSetLE A B) (hBC : StrongSetLE B C) : StrongSetLE A C := by
  obtain ⟨b, hb⟩ := hB
  intro a ha c hc
  refine ⟨?_, ?_⟩
  · have hab : a ⊔ b ∈ B := (hAB ha hb).2
    have habc : (a ⊔ b) ⊓ c ∈ B := (hBC hab hc).1
    have hainf : a ⊓ ((a ⊔ b) ⊓ c) ∈ A := (hAB ha habc).1
    rwa [← inf_assoc, inf_sup_self] at hainf
  · have hbc : b ⊓ c ∈ B := (hBC hb hc).1
    have habc : a ⊔ (b ⊓ c) ∈ B := (hAB ha hbc).2
    have hcsup : (a ⊔ (b ⊓ c)) ⊔ c ∈ C := (hBC habc hc).2
    have heq : (a ⊔ (b ⊓ c)) ⊔ c = a ⊔ c := by
      rw [sup_assoc, sup_comm (b ⊓ c) c, inf_comm, sup_inf_self]
    rwa [heq] at hcsup

/-- Antisymmetry of `StrongSetLE` on nonempty subsets of an arbitrary lattice. -/
theorem StrongSetLE.antisymm {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : StrongSetLE A B) (hBA : StrongSetLE B A) : A = B := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  ext x
  refine ⟨fun hxA ↦ ?_, fun hxB ↦ ?_⟩
  · have hinf : b₀ ⊓ x ∈ B := (hBA hb₀ hxA).1
    have hsup : x ⊔ (b₀ ⊓ x) ∈ B := (hAB hxA hinf).2
    rwa [inf_comm, sup_inf_self] at hsup
  · have hsup : x ⊔ a₀ ∈ A := (hBA hxB ha₀).2
    have hinf : (x ⊔ a₀) ⊓ x ∈ A := (hAB hsup hxB).1
    rwa [inf_comm, inf_sup_self] at hinf

/-- Weak upper domination: if `StrongSetLE A B` and `B` is nonempty, every element of `A` is
bounded above by some element of `B`. -/
theorem StrongSetLE.exists_ge_of_nonempty {A B : Set X} (h : StrongSetLE A B)
    (hB : B.Nonempty) {a : X} (ha : a ∈ A) : ∃ b ∈ B, a ≤ b := by
  obtain ⟨b₀, hb₀⟩ := hB
  exact ⟨a ⊔ b₀, (h ha hb₀).2, le_sup_left⟩

/-- Weak lower domination: if `StrongSetLE A B` and `A` is nonempty, every element of `B` is
bounded below by some element of `A`. -/
theorem StrongSetLE.exists_le_of_nonempty {A B : Set X} (h : StrongSetLE A B)
    (hA : A.Nonempty) {b : X} (hb : b ∈ B) : ∃ a ∈ A, a ≤ b := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact ⟨a₀ ⊓ b, (h ha₀ hb).1, inf_le_right⟩

/-- Order intervals `[a₁, b₁]` and `[a₂, b₂]` with `a₁ ≤ a₂` and `b₁ ≤ b₂` satisfy
`StrongSetLE (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)`. -/
theorem strongSetLE_Icc {a₁ b₁ a₂ b₂ : X} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    StrongSetLE (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  intro x hx y hy
  refine ⟨⟨le_inf hx.1 (ha.trans hy.1), inf_le_left.trans hx.2⟩,
    ⟨hy.1.trans le_sup_right, sup_le (hx.2.trans hb) hy.2⟩⟩

end StrongSetOrderLattice

section StrongSetOrderLinearOrder

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- Every subset of a linearly ordered type is reflexive in Veinott's strong set order. -/
theorem strongSetLE_refl (A : Set X) : StrongSetLE A A := by
  intro a ha b hb
  rcases le_total a b with hab | hba
  · rw [inf_eq_left.mpr hab, sup_eq_right.mpr hab]
    exact ⟨ha, hb⟩
  · rw [inf_eq_right.mpr hba, sup_eq_left.mpr hba]
    exact ⟨hb, ha⟩

/-- On a linear order, `StrongSetLE A B` holds if and only if every inverted pair `a ∈ A`, `b ∈ B`
with `b < a` satisfies `b ∈ A` and `a ∈ B`. -/
theorem strongSetLE_iff_swap_mem {A B : Set X} :
    StrongSetLE A B ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → b < a → b ∈ A ∧ a ∈ B := by
  refine ⟨fun h a ha b hb hba ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · have hmem := h ha hb
    rwa [inf_eq_right.mpr hba.le, sup_eq_left.mpr hba.le] at hmem
  · rcases le_or_gt a b with hab | hba
    · rw [inf_eq_left.mpr hab, sup_eq_right.mpr hab]
      exact ⟨ha, hb⟩
    · rw [inf_eq_right.mpr hba.le, sup_eq_left.mpr hba.le]
      exact h ha hb hba

/-- Pushforward of `StrongSetLE` along a monotone map between linearly ordered types. -/
theorem StrongSetLE.image_of_monotone {φ : X → Y} (hφ : Monotone φ) {A B : Set X}
    (h : StrongSetLE A B) : StrongSetLE (φ '' A) (φ '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hmem := h ha hb
  rw [← hφ.map_inf a b, ← hφ.map_sup a b]
  exact ⟨⟨a ⊓ b, hmem.1, rfl⟩, ⟨a ⊔ b, hmem.2, rfl⟩⟩

/-- If two nonempty finite subsets of a linear order satisfy `StrongSetLE`, the minimum element of
the first is at most the minimum element of the second. -/
theorem StrongSetLE.min'_le {A B : Finset X}
    (h : StrongSetLE (A : Set X) (B : Set X)) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.min' hA ≤ B.min' hB := by
  have hb : B.min' hB ∈ (B : Set X) := Finset.mem_coe.mpr (Finset.min'_mem B hB)
  obtain ⟨a, ha, hle⟩ := h.exists_le_of_nonempty (Finset.coe_nonempty.mpr hA) hb
  exact (Finset.min'_le A a (Finset.mem_coe.mp ha)).trans hle

/-- If two nonempty finite subsets of a linear order satisfy `StrongSetLE`, the maximum element of
the first is at most the maximum element of the second. -/
theorem StrongSetLE.max'_le {A B : Finset X}
    (h : StrongSetLE (A : Set X) (B : Set X)) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.max' hA ≤ B.max' hB := by
  have ha : A.max' hA ∈ (A : Set X) := Finset.mem_coe.mpr (Finset.max'_mem A hA)
  obtain ⟨b, hb, hle⟩ := h.exists_ge_of_nonempty (Finset.coe_nonempty.mpr hB) ha
  exact hle.trans (Finset.le_max' B b (Finset.mem_coe.mp hb))

end StrongSetOrderLinearOrder

section Correspondences

variable {X : Type*}

/-- The set of global maximizers of `g : X → ℝ` over a constraint set `S : Set X`. -/
def argmaxSet (S : Set X) (g : X → ℝ) : Set X :=
  {x ∈ S | ∀ y ∈ S, g y ≤ g x}

/-- Explicit definitional unfolding of `argmaxSet`. -/
theorem argmaxSet_def (S : Set X) (g : X → ℝ) :
    argmaxSet S g = {x ∈ S | ∀ y ∈ S, g y ≤ g x} := by
  rfl

/-- Membership characterization for `argmaxSet`. -/
@[grind =]
theorem mem_argmaxSet_iff {S : Set X} {g : X → ℝ} {x : X} :
    x ∈ argmaxSet S g ↔ x ∈ S ∧ ∀ y ∈ S, g y ≤ g x := by
  rfl

/-- Equivalence between `argmaxSet` membership and `IsMaxOn`. -/
theorem mem_argmaxSet_iff_isMaxOn {S : Set X} {g : X → ℝ} {x : X} :
    x ∈ argmaxSet S g ↔ x ∈ S ∧ IsMaxOn g S x := by
  rw [mem_argmaxSet_iff, isMaxOn_iff]

/-- Every maximizer of `g` on `S` belongs to `S`. -/
theorem argmaxSet_subset (S : Set X) (g : X → ℝ) : argmaxSet S g ⊆ S := by
  intro _ hx
  exact (mem_argmaxSet_iff.mp hx).1

/-- The set of global minimizers of `g : X → ℝ` over a constraint set `S : Set X`. -/
def argminSet' (S : Set X) (g : X → ℝ) : Set X :=
  {x ∈ S | ∀ y ∈ S, g x ≤ g y}

/-- Explicit definitional unfolding of `argminSet`. -/
private theorem argminSet_def (S : Set X) (g : X → ℝ) :
    argminSet' S g = {x ∈ S | ∀ y ∈ S, g x ≤ g y} := by
  rfl

/-- Membership characterization for `argminSet`. -/
@[grind =]
theorem mem_argminSet_iff' {S : Set X} {g : X → ℝ} {x : X} :
    x ∈ argminSet' S g ↔ x ∈ S ∧ ∀ y ∈ S, g x ≤ g y := by
  rfl

/-- Equivalence between `argminSet` membership and `IsMinOn`. -/
private theorem mem_argminSet_iff_isMinOn {S : Set X} {g : X → ℝ} {x : X} :
    x ∈ argminSet' S g ↔ x ∈ S ∧ IsMinOn g S x := by
  rw [mem_argminSet_iff', isMinOn_iff]

/-- Every minimizer of `g` on `S` belongs to `S`. -/
theorem argminSet_subset (S : Set X) (g : X → ℝ) : argminSet' S g ⊆ S := by
  intro _ hx
  exact (mem_argminSet_iff'.mp hx).1

/-- Minimizing `g` on `S` is identical to maximizing `-g` on `S`. -/
theorem argminSet_eq_argmaxSet_neg (S : Set X) (g : X → ℝ) :
    argminSet' S g = argmaxSet S (fun x ↦ -g x) := by
  ext x
  simp only [mem_argminSet_iff', mem_argmaxSet_iff, neg_le_neg_iff]

/-- Maximizing `g` on `S` is identical to minimizing `-g` on `S`. -/
theorem argmaxSet_eq_argminSet_neg (S : Set X) (g : X → ℝ) :
    argmaxSet S g = argminSet' S (fun x ↦ -g x) := by
  ext x
  simp only [mem_argmaxSet_iff, mem_argminSet_iff', neg_le_neg_iff]

/-- The finite set of global maximizers of `g : X → ℝ` over a finite set `A : Finset X`. -/
noncomputable def argmaxFinset (A : Finset X) (g : X → ℝ) : Finset X := by
  classical exact A.filter (fun x ↦ ∀ y ∈ A, g y ≤ g x)

/-- Explicit filter representation of `argmaxFinset`. -/
theorem argmaxFinset_def (A : Finset X) (g : X → ℝ)
    [DecidablePred (fun x ↦ ∀ y ∈ A, g y ≤ g x)] :
    argmaxFinset A g = A.filter (fun x ↦ ∀ y ∈ A, g y ≤ g x) := by
  unfold argmaxFinset
  congr

/-- Membership characterization for `argmaxFinset`. -/
@[grind =]
theorem mem_argmaxFinset_iff {A : Finset X} {g : X → ℝ} {x : X} :
    x ∈ argmaxFinset A g ↔ x ∈ A ∧ ∀ y ∈ A, g y ≤ g x := by
  classical
  rw [argmaxFinset_def, Finset.mem_filter]

/-- Coercing `argmaxFinset A g` to `Set X` yields `argmaxSet (A : Set X) g`. -/
@[simp]
theorem coe_argmaxFinset (A : Finset X) (g : X → ℝ) :
    (argmaxFinset A g : Set X) = argmaxSet (A : Set X) g := by
  ext x
  simp only [Finset.mem_coe, mem_argmaxFinset_iff, mem_argmaxSet_iff]

/-- Every real-valued function on a nonempty `Finset` attains a global maximum. -/
theorem argmaxFinset_nonempty {A : Finset X} (hA : A.Nonempty) (g : X → ℝ) :
    (argmaxFinset A g).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image g hA
  exact ⟨x, mem_argmaxFinset_iff.mpr ⟨hx, hmax⟩⟩

/-- The finite set of global minimizers of `g : X → ℝ` over a finite set `A : Finset X`. -/
noncomputable def argminFinset (A : Finset X) (g : X → ℝ) : Finset X := by
  classical exact A.filter (fun x ↦ ∀ y ∈ A, g x ≤ g y)

/-- Explicit filter representation of `argminFinset`. -/
theorem argminFinset_def (A : Finset X) (g : X → ℝ)
    [DecidablePred (fun x ↦ ∀ y ∈ A, g x ≤ g y)] :
    argminFinset A g = A.filter (fun x ↦ ∀ y ∈ A, g x ≤ g y) := by
  unfold argminFinset
  congr

/-- Membership characterization for `argminFinset`. -/
@[grind =]
theorem mem_argminFinset_iff {A : Finset X} {g : X → ℝ} {x : X} :
    x ∈ argminFinset A g ↔ x ∈ A ∧ ∀ y ∈ A, g x ≤ g y := by
  classical
  rw [argminFinset_def, Finset.mem_filter]

/-- Coercing `argminFinset A g` to `Set X` yields `argminSet (A : Set X) g`. -/
@[simp]
theorem coe_argminFinset (A : Finset X) (g : X → ℝ) :
    (argminFinset A g : Set X) = argminSet' (A : Set X) g := by
  ext x
  simp only [Finset.mem_coe, mem_argminFinset_iff, mem_argminSet_iff']

/-- Minimizing `g` over a `Finset` `A` is identical to maximizing `-g` over `A`. -/
theorem argminFinset_eq_argmaxFinset_neg (A : Finset X) (g : X → ℝ) :
    argminFinset A g = argmaxFinset A (fun x ↦ -g x) := by
  ext x
  simp only [mem_argminFinset_iff, mem_argmaxFinset_iff, neg_le_neg_iff]

/-- Every real-valued function on a nonempty `Finset` attains a global minimum. -/
theorem argminFinset_nonempty {A : Finset X} (hA : A.Nonempty) (g : X → ℝ) :
    (argminFinset A g).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := A.exists_min_image g hA
  exact ⟨x, mem_argminFinset_iff.mpr ⟨hx, hmin⟩⟩

end Correspondences

section TopkisCorrespondenceMonotonicity

variable {X T : Type*} [LinearOrder X] [PartialOrder T]

/-- Pairwise Topkis correspondence monotonicity on moving constraint sets: if `StrongSetLE S₀ S₁`,
`S₀, S₁ ⊆ D`, and `g₁` dominates `g₀` in pairwise differences on `D`, then
`StrongSetLE (argmaxSet S₀ g₀) (argmaxSet S₁ g₁)`. -/
theorem strongSetLE_argmaxSet_of_strongSetLE_of_diff_le {S₀ S₁ D : Set X} {g₀ g₁ : X → ℝ}
    (hS : StrongSetLE S₀ S₁) (hS₀ : S₀ ⊆ D) (hS₁ : S₁ ⊆ D)
    (hdiff : ∀ ⦃x₁⦄, x₁ ∈ D → ∀ ⦃x₂⦄, x₂ ∈ D → x₁ < x₂ → g₀ x₂ - g₀ x₁ ≤ g₁ x₂ - g₁ x₁) :
    StrongSetLE (argmaxSet S₀ g₀) (argmaxSet S₁ g₁) := by
  rw [strongSetLE_iff_swap_mem]
  intro a ha b hb hba
  rw [mem_argmaxSet_iff] at ha hb
  have hmem := hS ha.1 hb.1
  rw [inf_eq_right.mpr hba.le, sup_eq_left.mpr hba.le] at hmem
  obtain ⟨hbS₀, haS₁⟩ := hmem
  have hopt₀ : g₀ b ≤ g₀ a := ha.2 b hbS₀
  have hopt₁ : g₁ a ≤ g₁ b := hb.2 a haS₁
  have hd : g₀ a - g₀ b ≤ g₁ a - g₁ b := hdiff (hS₁ hb.1) (hS₀ ha.1) hba
  have heq₀ : g₀ a = g₀ b := by linarith
  have heq₁ : g₁ a = g₁ b := by linarith
  refine ⟨mem_argmaxSet_iff.mpr ⟨hbS₀, fun y hy ↦ ?_⟩,
    mem_argmaxSet_iff.mpr ⟨haS₁, fun y hy ↦ ?_⟩⟩
  · exact (ha.2 y hy).trans_eq heq₀
  · exact (hb.2 y hy).trans_eq heq₁.symm

/-- Pairwise Topkis monotonicity for `argmaxSet` on a fixed constraint set `S`: if
`g₀ x₂ - g₀ x₁ ≤ g₁ x₂ - g₁ x₁` for all `x₁ ≤ x₂` in `S`, then
`StrongSetLE (argmaxSet S g₀) (argmaxSet S g₁)`. -/
theorem strongSetLE_argmaxSet_of_diff_le {S : Set X} {g₀ g₁ : X → ℝ}
    (hdiff : ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → x₁ ≤ x₂ → g₀ x₂ - g₀ x₁ ≤ g₁ x₂ - g₁ x₁) :
    StrongSetLE (argmaxSet S g₀) (argmaxSet S g₁) := by
  exact strongSetLE_argmaxSet_of_strongSetLE_of_diff_le (strongSetLE_refl S)
    Set.Subset.rfl Set.Subset.rfl (fun _ hx₁ _ hx₂ hlt ↦ hdiff hx₁ hx₂ hlt.le)

/-- Pairwise Topkis monotonicity for `argminSet` on a fixed constraint set `S`: if
`g₁ x₂ - g₁ x₁ ≤ g₀ x₂ - g₀ x₁` for all `x₁ ≤ x₂` in `S`, then
`StrongSetLE (argminSet S g₀) (argminSet S g₁)`. -/
theorem strongSetLE_argminSet_of_diff_ge {S : Set X} {g₀ g₁ : X → ℝ}
    (hdiff : ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → x₁ ≤ x₂ → g₁ x₂ - g₁ x₁ ≤ g₀ x₂ - g₀ x₁) :
    StrongSetLE (argminSet' S g₀) (argminSet' S g₁) := by
  rw [argminSet_eq_argmaxSet_neg, argminSet_eq_argmaxSet_neg]
  refine strongSetLE_argmaxSet_of_diff_le (fun x₁ hx₁ x₂ hx₂ hle ↦ ?_)
  linarith [hdiff hx₁ hx₂ hle]

/-- Parametric Topkis monotonicity for `argmaxSet` on moving constraint sets ordered by
`StrongSetLE` under `HasIncreasingDifferencesOn`. -/
theorem strongSetLE_argmaxSet_of_strongSetLE_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {S : T → Set X} {D : Set X} {T₀ : Set T}
    (hS : ∀ ⦃t₁⦄, t₁ ∈ T₀ → ∀ ⦃t₂⦄, t₂ ∈ T₀ → t₁ ≤ t₂ → StrongSetLE (S t₁) (S t₂))
    (hsub : ∀ t ∈ T₀, S t ⊆ D)
    (hf : HasIncreasingDifferencesOn f D T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argmaxSet (S t₁) (fun x ↦ f x t₁)) (argmaxSet (S t₂) (fun x ↦ f x t₂)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact strongSetLE_refl _
  · exact strongSetLE_argmaxSet_of_strongSetLE_of_diff_le (hS ht₁ ht₂ ht)
      (hsub t₁ ht₁) (hsub t₂ ht₂)
      (fun _ hx₁ _ hx₂ hx ↦
        hasIncreasingDifferencesOn_iff_lt_sub_le.mp hf hx₁ hx₂ hx ht₁ ht₂ hlt)

/-- Topkis's monotonicity theorem for `argmaxSet` under `HasIncreasingDifferencesOn`: the maximizer
correspondence `t ↦ argmaxSet S (f · t)` is monotone in Veinott's strong set order on `T₀`. -/
theorem strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {S : Set X} {T₀ : Set T}
    (hf : HasIncreasingDifferencesOn f S T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argmaxSet S (fun x ↦ f x t₁)) (argmaxSet S (fun x ↦ f x t₂)) := by
  exact strongSetLE_argmaxSet_of_strongSetLE_of_hasIncreasingDifferencesOn
    (fun _ _ _ _ _ ↦ strongSetLE_refl S) (fun _ _ ↦ Set.Subset.rfl) hf ht₁ ht₂ ht

/-- Under `HasDecreasingDifferencesOn`, the maximizer correspondence `t ↦ argmaxSet S (f · t)` is
antitone in Veinott's strong set order on `T₀`. -/
theorem strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {S : Set X} {T₀ : Set T}
    (hf : HasDecreasingDifferencesOn f S T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argmaxSet S (fun x ↦ f x t₂)) (argmaxSet S (fun x ↦ f x t₁)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact strongSetLE_refl _
  · exact strongSetLE_argmaxSet_of_strongSetLE_of_diff_le (strongSetLE_refl S)
      Set.Subset.rfl Set.Subset.rfl
      (fun _ hx₁ _ hx₂ hx ↦
        hasDecreasingDifferencesOn_iff_lt_sub_le.mp hf hx₁ hx₂ hx ht₁ ht₂ hlt)

/-- Parametric Topkis monotonicity for `argminSet` on moving constraint sets ordered by
`StrongSetLE` under `HasDecreasingDifferencesOn`. -/
theorem strongSetLE_argminSet_of_strongSetLE_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {S : T → Set X} {D : Set X} {T₀ : Set T}
    (hS : ∀ ⦃t₁⦄, t₁ ∈ T₀ → ∀ ⦃t₂⦄, t₂ ∈ T₀ → t₁ ≤ t₂ → StrongSetLE (S t₁) (S t₂))
    (hsub : ∀ t ∈ T₀, S t ⊆ D)
    (hf : HasDecreasingDifferencesOn f D T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argminSet' (S t₁) (fun x ↦ f x t₁)) (argminSet' (S t₂) (fun x ↦ f x t₂)) := by
  rw [argminSet_eq_argmaxSet_neg, argminSet_eq_argmaxSet_neg]
  exact strongSetLE_argmaxSet_of_strongSetLE_of_hasIncreasingDifferencesOn hS hsub
    (hasIncreasingDifferencesOn_neg_iff.mpr hf) ht₁ ht₂ ht

/-- Under `HasDecreasingDifferencesOn`, the minimizer correspondence `t ↦ argminSet S (f · t)` is
monotone in Veinott's strong set order on `T₀`. -/
theorem strongSetLE_argminSet_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {S : Set X} {T₀ : Set T}
    (hf : HasDecreasingDifferencesOn f S T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argminSet' S (fun x ↦ f x t₁)) (argminSet' S (fun x ↦ f x t₂)) := by
  rw [argminSet_eq_argmaxSet_neg, argminSet_eq_argmaxSet_neg]
  exact strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn
    (hasIncreasingDifferencesOn_neg_iff.mpr hf) ht₁ ht₂ ht

/-- Under `HasIncreasingDifferencesOn`, the minimizer correspondence `t ↦ argminSet S (f · t)` is
antitone in Veinott's strong set order on `T₀`. -/
theorem strongSetLE_argminSet_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {S : Set X} {T₀ : Set T}
    (hf : HasIncreasingDifferencesOn f S T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ ≤ t₂) :
    StrongSetLE (argminSet' S (fun x ↦ f x t₂)) (argminSet' S (fun x ↦ f x t₁)) := by
  rw [argminSet_eq_argmaxSet_neg, argminSet_eq_argmaxSet_neg]
  have hdec : HasDecreasingDifferencesOn (fun x t ↦ -f x t) S T₀ := by
    intro x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ hx hu
    linarith [hf hx₁ hx₂ hu₁ hu₂ hx hu]
  exact strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn hdec ht₁ ht₂ ht

/-- Complete elementwise domination under `HasStrictIncreasingDifferencesOn`: for `t₁ < t₂` in
`T₀` and `StrongSetLE S₁ S₂`, every maximizer at `t₁` is less than or equal to every maximizer at
`t₂`. -/
theorem le_of_mem_argmaxSet_of_hasStrictIncreasingDifferencesOn
    {f : X → T → ℝ} {S₁ S₂ D : Set X} {T₀ : Set T}
    (hS : StrongSetLE S₁ S₂) (hS₁ : S₁ ⊆ D) (hS₂ : S₂ ⊆ D)
    (hf : HasStrictIncreasingDifferencesOn f D T₀)
    {t₁ t₂ : T} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) (ht : t₁ < t₂)
    {a b : X} (ha : a ∈ argmaxSet S₁ (fun x ↦ f x t₁))
    (hb : b ∈ argmaxSet S₂ (fun x ↦ f x t₂)) :
    a ≤ b := by
  by_contra! hlt
  rw [mem_argmaxSet_iff] at ha hb
  have hmem := hS ha.1 hb.1
  rw [inf_eq_right.mpr hlt.le, sup_eq_left.mpr hlt.le] at hmem
  have hopt₁ : f b t₁ ≤ f a t₁ := ha.2 b hmem.1
  have hopt₂ : f a t₂ ≤ f b t₂ := hb.2 a hmem.2
  have hstrict : f a t₁ - f b t₁ < f a t₂ - f b t₂ :=
    hasStrictIncreasingDifferencesOn_iff_lt_sub_lt.mp hf (hS₂ hb.1) (hS₁ ha.1) hlt ht₁ ht₂ ht
  linarith

/-- On a nonempty finite action set `A`, the smallest maximizer selector `Finset.min'` of
`argmaxFinset A (f · t)` is monotone on `T₀` under `HasIncreasingDifferencesOn`. -/
theorem monotoneOn_min_argmaxFinset_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasIncreasingDifferencesOn f (A : Set X) T₀) :
    MonotoneOn
      (fun t ↦ (argmaxFinset A (fun x ↦ f x t)).min'
        (argmaxFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.min'_le ?_ _ _
  simpa only [coe_argmaxFinset] using
    strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the largest maximizer selector `Finset.max'` of
`argmaxFinset A (f · t)` is monotone on `T₀` under `HasIncreasingDifferencesOn`. -/
theorem monotoneOn_max_argmaxFinset_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasIncreasingDifferencesOn f (A : Set X) T₀) :
    MonotoneOn
      (fun t ↦ (argmaxFinset A (fun x ↦ f x t)).max'
        (argmaxFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.max'_le ?_ _ _
  simpa only [coe_argmaxFinset] using
    strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the smallest maximizer selector `Finset.min'` of
`argmaxFinset A (f · t)` is antitone on `T₀` under `HasDecreasingDifferencesOn`. -/
theorem antitoneOn_min_argmaxFinset_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasDecreasingDifferencesOn f (A : Set X) T₀) :
    AntitoneOn
      (fun t ↦ (argmaxFinset A (fun x ↦ f x t)).min'
        (argmaxFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.min'_le ?_ _ _
  simpa only [coe_argmaxFinset] using
    strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the largest maximizer selector `Finset.max'` of
`argmaxFinset A (f · t)` is antitone on `T₀` under `HasDecreasingDifferencesOn`. -/
theorem antitoneOn_max_argmaxFinset_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasDecreasingDifferencesOn f (A : Set X) T₀) :
    AntitoneOn
      (fun t ↦ (argmaxFinset A (fun x ↦ f x t)).max'
        (argmaxFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.max'_le ?_ _ _
  simpa only [coe_argmaxFinset] using
    strongSetLE_argmaxSet_of_hasDecreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the smallest minimizer selector `Finset.min'` of
`argminFinset A (f · t)` is monotone on `T₀` under `HasDecreasingDifferencesOn`. -/
theorem monotoneOn_min_argminFinset_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasDecreasingDifferencesOn f (A : Set X) T₀) :
    MonotoneOn
      (fun t ↦ (argminFinset A (fun x ↦ f x t)).min'
        (argminFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.min'_le ?_ _ _
  simpa only [coe_argminFinset] using
    strongSetLE_argminSet_of_hasDecreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the largest minimizer selector `Finset.max'` of
`argminFinset A (f · t)` is monotone on `T₀` under `HasDecreasingDifferencesOn`. -/
theorem monotoneOn_max_argminFinset_of_hasDecreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasDecreasingDifferencesOn f (A : Set X) T₀) :
    MonotoneOn
      (fun t ↦ (argminFinset A (fun x ↦ f x t)).max'
        (argminFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.max'_le ?_ _ _
  simpa only [coe_argminFinset] using
    strongSetLE_argminSet_of_hasDecreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the smallest minimizer selector `Finset.min'` of
`argminFinset A (f · t)` is antitone on `T₀` under `HasIncreasingDifferencesOn`. -/
theorem antitoneOn_min_argminFinset_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasIncreasingDifferencesOn f (A : Set X) T₀) :
    AntitoneOn
      (fun t ↦ (argminFinset A (fun x ↦ f x t)).min'
        (argminFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.min'_le ?_ _ _
  simpa only [coe_argminFinset] using
    strongSetLE_argminSet_of_hasIncreasingDifferencesOn hf ht₁ ht₂ hle

/-- On a nonempty finite action set `A`, the largest minimizer selector `Finset.max'` of
`argminFinset A (f · t)` is antitone on `T₀` under `HasIncreasingDifferencesOn`. -/
theorem antitoneOn_max_argminFinset_of_hasIncreasingDifferencesOn
    {f : X → T → ℝ} {A : Finset X} {T₀ : Set T} (hA : A.Nonempty)
    (hf : HasIncreasingDifferencesOn f (A : Set X) T₀) :
    AntitoneOn
      (fun t ↦ (argminFinset A (fun x ↦ f x t)).max'
        (argminFinset_nonempty hA (fun x ↦ f x t))) T₀ := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine StrongSetLE.max'_le ?_ _ _
  simpa only [coe_argminFinset] using
    strongSetLE_argminSet_of_hasIncreasingDifferencesOn hf ht₁ ht₂ hle

end TopkisCorrespondenceMonotonicity

section TieSharpnessWitness

/-- Finite sharpness witness on `Fin 2`: there exists a parametric objective `f : Fin 2 → Fin 2 → ℝ`
with weak (non-strict) increasing differences on `Set.univ × Set.univ` such that for `0 < 1` in
`Fin 2`, `StrongSetLE (argmaxSet Set.univ (f · 0)) (argmaxSet Set.univ (f · 1))` holds, yet ties
produce maximizers `a ∈ argmaxSet Set.univ (f · 0)` and `b ∈ argmaxSet Set.univ (f · 1)` satisfying
`¬ a ≤ b`. -/
private theorem strongSetLE_argmaxSet_tie_witness :
    ∃ f : Fin 2 → Fin 2 → ℝ,
      HasIncreasingDifferencesOn f Set.univ Set.univ ∧
      ¬ HasStrictIncreasingDifferencesOn f Set.univ Set.univ ∧
      StrongSetLE (argmaxSet Set.univ (fun x ↦ f x 0))
        (argmaxSet Set.univ (fun x ↦ f x 1)) ∧
      ∃ a ∈ argmaxSet Set.univ (fun x ↦ f x 0),
        ∃ b ∈ argmaxSet Set.univ (fun x ↦ f x 1), ¬ a ≤ b := by
  refine ⟨fun _ t ↦ (t.val : ℝ), ?_, ?_, ?_, ?_⟩
  · intro x₁ _ x₂ _ t₁ _ t₂ _ _ _
    linarith
  · intro hstrict
    have hlt := hstrict (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2))
      (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2)) (by decide) (by decide)
    norm_num at hlt
  · exact strongSetLE_argmaxSet_of_hasIncreasingDifferencesOn
      (fun _ _ _ _ _ _ _ _ _ _ ↦ by linarith)
      (Set.mem_univ 0) (Set.mem_univ 1) (Fin.zero_le 1)
  · refine ⟨1, ?_, 0, ?_, by decide⟩
    · exact mem_argmaxSet_iff.mpr ⟨Set.mem_univ 1, fun _ _ ↦ le_rfl⟩
    · exact mem_argmaxSet_iff.mpr ⟨Set.mem_univ 0, fun _ _ ↦ le_rfl⟩

end TieSharpnessWitness

end PaperLib.Optimization.ComparativeStatics
