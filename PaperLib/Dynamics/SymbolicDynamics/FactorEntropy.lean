/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

/-!
# Products, Disjoint Unions, and Factor Entropy Monotonicity

Constructs direct product and disjoint-union subshifts `MulSubshift.prod` and `MulSubshift.sum`
over general monoids and finitely generated groups, establishes their canonical homeomorphisms,
coordinate projections, branch embeddings, universal sum combinator, and closure under finite type,
and proves topological-entropy monotonicity under factor maps, conjugacy invariance, injective
morphism monotonicity, and summand/product lower bounds over countable amenable groups.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `SymbolicDynamics.FullShift.MulSubshift.prod`, `MulSubshift.prodHomeomorph`: direct product
  subshift `X.prod Y` on `(A × B)^G` and canonical homeomorphism `X.prod Y ≃ₜ X × Y`.
* `SymbolicDynamics.FullShift.MulSubshift.sum`, `MulSubshift.sumHomeomorph`,
  `MulSubshift.botSumEquiv`, `MulSubshift.sumBotEquiv`, `MulSubshift.sumCommEquiv`,
  `MulSubshift.sumElim`: disjoint-union subshift `X.sum Y` on `(A ⊕ B)^G`, canonical
  homeomorphism `X.sum Y ≃ₜ X ⊕ Y`, algebraic conjugacy laws, and universal map combinator.

## Main results

* `SymbolicDynamics.FullShift.MulSubshift.isFactorMap_prodFst`,
  `MulSubshift.isFactorMap_prodSnd`, `MulSubshift.IsOfFiniteType.prod`: coordinate projections are
  factor maps whenever the complementary subshift is nonempty, and finite-type subshifts over finite
  discrete inhabited alphabets and left-cancellative monoids are closed under products.
* `SymbolicDynamics.FullShift.MulSubshift.isMorphism_sumInl`, `MulSubshift.injective_sumInl`,
  `MulSubshift.isMorphism_sumInr`, `MulSubshift.injective_sumInr`,
  `MulSubshift.isFactorMap_sumElim_of_right`, `MulSubshift.IsOfFiniteType.sum`: branch embeddings,
  factor-map lifting for `sumElim`, and closure of finite-type subshifts under disjoint unions over
  finitely generated groups.
* `SymbolicDynamics.FullShift.MulSubshift.topEntropy_le_of_isFactorMap_of_isRightFoelnerSeq`,
  `MulSubshift.topEntropy_le_of_isFactorMap`, `MulSubshiftEquiv.topEntropy_eq`,
  `MulSubshift.topEntropy_le_of_injective_isMorphism`, `MulSubshift.topEntropy_le_sum_left`,
  `MulSubshift.topEntropy_le_sum_right`, `MulSubshift.topEntropy_le_prod_left`,
  `MulSubshift.topEntropy_le_prod_right`: monotonicity along factor maps over right Følner
  sequences and countable amenable groups, conjugacy invariance, injective-morphism monotonicity,
  and summand/factor entropy lower bounds.

## References

* T. Downarowicz, *Entropy in Dynamical Systems*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9780511976155`.
* D. Kerr and H. Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, Springer, 2016, `doi:10.1007/978-3-319-49847-8`.
* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`.
* D. S. Ornstein and B. Weiss, *Entropy and isomorphism theorems for actions of amenable groups*,
  J. Anal. Math. 48 (1987), 1–141, `doi:10.1007/bf02790325`.
* Nicanor Carrasco-Vargas, *On a Rice theorem for dynamical properties of SFTs on groups*,
  arXiv:2401.10347 (2025) (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, finite type, product subshift, disjoint union, topological entropy,
factor map, amenable group
-/

public section

noncomputable section

open Filter Set Function
open scoped BigOperators Pointwise symmDiff Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Product subshifts -/

section ProductSubshift

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]

/-- The **direct product subshift** `X.prod Y` on `(A × B)^G` whose configurations project
coordinatewise into `X` and `Y`. -/
@[expose] def MulSubshift.prod (X : MulSubshift A G) (Y : MulSubshift B G) :
    MulSubshift (A × B) G where
  carrier := {z : G → A × B | (fun g ↦ (z g).1) ∈ X ∧ (fun g ↦ (z g).2) ∈ Y}
  isClosed := by
    have hfst : Continuous (fun (z : G → A × B) g ↦ (z g).1) :=
      continuous_pi fun g ↦ continuous_fst.comp (continuous_apply g)
    have hsnd : Continuous (fun (z : G → A × B) g ↦ (z g).2) :=
      continuous_pi fun g ↦ continuous_snd.comp (continuous_apply g)
    exact (X.isClosed.preimage hfst).inter (Y.isClosed.preimage hsnd)
  mapsTo g _ hz := ⟨X.mapsTo g hz.1, Y.mapsTo g hz.2⟩

/-- Definitional expansion of `MulSubshift.prod`. -/
theorem MulSubshift.prod_def (X : MulSubshift A G) (Y : MulSubshift B G) :
    (X.prod Y : Set (G → A × B)) =
      {z : G → A × B | (fun g ↦ (z g).1) ∈ X ∧ (fun g ↦ (z g).2) ∈ Y} := rfl

/-- Membership characterization for `MulSubshift.prod`. -/
@[simp, grind =]
theorem MulSubshift.mem_prod_iff {X : MulSubshift A G} {Y : MulSubshift B G} {z : G → A × B} :
    z ∈ X.prod Y ↔ (fun g ↦ (z g).1) ∈ X ∧ (fun g ↦ (z g).2) ∈ Y := Iff.rfl

/-- `X.prod Y` is nonempty if and only if both `X` and `Y` are nonempty. -/
theorem MulSubshift.prod_nonempty_iff {X : MulSubshift A G} {Y : MulSubshift B G} :
    ((X.prod Y : MulSubshift (A × B) G) : Set (G → A × B)).Nonempty ↔
      (X : Set (G → A)).Nonempty ∧ (Y : Set (G → B)).Nonempty :=
  ⟨fun ⟨_, hz⟩ ↦ ⟨⟨_, hz.1⟩, ⟨_, hz.2⟩⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨fun g ↦ (x g, y g), hx, hy⟩⟩

/-- Canonical homeomorphism `X.prod Y ≃ₜ X × Y` between the product subshift and the topological
product. -/
@[expose] def MulSubshift.prodHomeomorph (X : MulSubshift A G) (Y : MulSubshift B G) :
    X.prod Y ≃ₜ X × Y where
  toFun z := (⟨fun g ↦ (z.val g).1, z.property.1⟩, ⟨fun g ↦ (z.val g).2, z.property.2⟩)
  invFun p := ⟨fun g ↦ (p.1.val g, p.2.val g), p.1.property, p.2.property⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ Prod.eta _
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun := Continuous.prodMk
    ((continuous_pi fun g ↦ continuous_fst.comp
      ((continuous_apply g).comp continuous_subtypeVal)).subtype_mk _)
    ((continuous_pi fun g ↦ continuous_snd.comp
      ((continuous_apply g).comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun := (continuous_pi fun g ↦ Continuous.prodMk
    ((continuous_apply g).comp
      (continuous_subtypeVal.comp (continuous_fst : Continuous fun p : X × Y ↦ p.1)))
    ((continuous_apply g).comp
      (continuous_subtypeVal.comp (continuous_snd : Continuous fun p : X × Y ↦ p.2)))).subtype_mk
    _

@[simp, grind =]
theorem MulSubshift.prodHomeomorph_apply (X : MulSubshift A G) (Y : MulSubshift B G)
    (z : X.prod Y) :
    X.prodHomeomorph Y z =
        (⟨fun g ↦ (z.val g).1, z.property.1⟩, ⟨fun g ↦ (z.val g).2, z.property.2⟩) := rfl

@[simp, grind =]
theorem MulSubshift.prodHomeomorph_symm_apply (X : MulSubshift A G) (Y : MulSubshift B G)
    (p : X × Y) :
    ((X.prodHomeomorph Y).symm p : G → A × B) = fun g ↦ (p.1.val g, p.2.val g) := rfl

/-- `MulSubshift.prodHomeomorph` intertwines the restricted shift action diagonally. -/
theorem MulSubshift.prodHomeomorph_restrictShift (X : MulSubshift A G) (Y : MulSubshift B G)
    (g : G) (z : X.prod Y) :
    X.prodHomeomorph Y ((X.prod Y).restrictShift g z) =
      (X.restrictShift g (X.prodHomeomorph Y z).1,
        Y.restrictShift g (X.prodHomeomorph Y z).2) := rfl

/-- First coordinate projection out of `X.prod Y` is a morphism. -/
theorem MulSubshift.isMorphism_prodFst (X : MulSubshift A G) (Y : MulSubshift B G) :
    (X.prod Y).IsMorphism X (fun z ↦ (X.prodHomeomorph Y z).1) :=
  ⟨continuous_fst.comp (X.prodHomeomorph Y).continuous, fun _ _ ↦ rfl⟩

/-- When `Y` is nonempty, the first projection `X.prod Y → X` is a factor map. -/
theorem MulSubshift.isFactorMap_prodFst (X : MulSubshift A G) {Y : MulSubshift B G}
    (hY : (Y : Set (G → B)).Nonempty) :
    (X.prod Y).IsFactorMap X (fun z ↦ (X.prodHomeomorph Y z).1) :=
  ⟨X.isMorphism_prodFst Y, fun x ↦ let ⟨y, hy⟩ := hY
    ⟨(X.prodHomeomorph Y).symm (x, ⟨y, hy⟩), Subtype.ext rfl⟩⟩

/-- Second coordinate projection out of `X.prod Y` is a morphism. -/
theorem MulSubshift.isMorphism_prodSnd (X : MulSubshift A G) (Y : MulSubshift B G) :
    (X.prod Y).IsMorphism Y (fun z ↦ (X.prodHomeomorph Y z).2) :=
  ⟨continuous_snd.comp (X.prodHomeomorph Y).continuous, fun _ _ ↦ rfl⟩

/-- When `X` is nonempty, the second projection `X.prod Y → Y` is a factor map. -/
theorem MulSubshift.isFactorMap_prodSnd {X : MulSubshift A G} (hX : (X : Set (G → A)).Nonempty)
    (Y : MulSubshift B G) :
    (X.prod Y).IsFactorMap Y (fun z ↦ (X.prodHomeomorph Y z).2) :=
  ⟨X.isMorphism_prodSnd Y, fun y ↦ let ⟨x, hx⟩ := hX
    ⟨(X.prodHomeomorph Y).symm (⟨x, hx⟩, y), Subtype.ext rfl⟩⟩

end ProductSubshift

section ProductSFT

private def liftPatternFst {A B G : Type*} [Inhabited A] [Inhabited B]
    (p : Pattern A G) (q : p.support → B) : Pattern (A × B) G where
  config g := by
    classical
    exact if hg : g ∈ p.support then (p.config g, q ⟨g, hg⟩) else default
  support := p.support
  condition _ hg := by classical exact dite_eq_right hg

private def liftPatternSnd {A B G : Type*} [Inhabited A] [Inhabited B]
    (p : Pattern B G) (q : p.support → A) : Pattern (A × B) G where
  config g := by
    classical
    exact if hg : g ∈ p.support then (q ⟨g, hg⟩, p.config g) else default
  support := p.support
  condition _ hg := by classical exact dite_eq_right hg

private lemma liftPatternFst_occurs_iff {A B G : Type*} [Inhabited A] [Inhabited B] [Monoid G]
    (p : Pattern A G) (q : p.support → B) (z : G → A × B) (g : G) :
    (liftPatternFst p q).mulOccursInAt z g ↔
      p.mulOccursInAt (fun h ↦ (z h).1) g ∧ ∀ u : p.support, (z (g * u.val)).2 = q u := by
  classical
  simp only [Pattern.mulOccursInAt_iff, liftPatternFst]
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
    · have hu' := congrArg Prod.fst (h u hu)
      simpa [hu] using hu'
    · have hu' := congrArg Prod.snd (h u.val u.property)
      simpa [u.property] using hu'
  · rintro ⟨h1, h2⟩ u hu
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact Prod.ext (h1 u hu) (h2 ⟨u, hu⟩)

private lemma liftPatternSnd_occurs_iff {A B G : Type*} [Inhabited A] [Inhabited B] [Monoid G]
    (p : Pattern B G) (q : p.support → A) (z : G → A × B) (g : G) :
    (liftPatternSnd p q).mulOccursInAt z g ↔
      p.mulOccursInAt (fun h ↦ (z h).2) g ∧ ∀ u : p.support, (z (g * u.val)).1 = q u := by
  classical
  simp only [Pattern.mulOccursInAt_iff, liftPatternSnd]
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
    · have hu' := congrArg Prod.snd (h u hu)
      simpa [hu] using hu'
    · have hu' := congrArg Prod.fst (h u.val u.property)
      simpa [u.property] using hu'
  · rintro ⟨h1, h2⟩ u hu
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact Prod.ext (h2 ⟨u, hu⟩) (h1 u hu)

/-- Over finite discrete inhabited alphabets, the direct product of two subshifts of finite type
is a subshift of finite type. -/
theorem MulSubshift.IsOfFiniteType.prod {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Inhabited A] [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [Monoid G] [IsLeftCancelMul G] {X : MulSubshift A G} {Y : MulSubshift B G}
    (hX : X.IsOfFiniteType) (hY : Y.IsOfFiniteType) : (X.prod Y).IsOfFiniteType := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rcases hX with ⟨F₁, rfl⟩
  rcases hY with ⟨F₂, rfl⟩
  let G₁ : Finset (Pattern (A × B) G) :=
    F₁.biUnion fun p ↦ (Finset.univ : Finset (p.support → B)).image (liftPatternFst p)
  let G₂ : Finset (Pattern (A × B) G) :=
    F₂.biUnion fun p ↦ (Finset.univ : Finset (p.support → A)).image (liftPatternSnd p)
  refine ⟨G₁ ∪ G₂, MulSubshift.ext fun z ↦ ?_⟩
  rw [MulSubshift.mem_prod_iff, MulSubshift.mem_ofForbidden_iff,
    MulSubshift.mem_ofForbidden_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  · rintro ⟨hz₁, hz₂⟩ p hp g hoc
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp₁ | hp₂
    · rcases Finset.mem_biUnion.mp hp₁ with ⟨p₁, hp₁F, hlift⟩
      rcases Finset.mem_image.mp hlift with ⟨q, _, rfl⟩
      exact hz₁ p₁ hp₁F g ((liftPatternFst_occurs_iff p₁ q z g).mp hoc).1
    · rcases Finset.mem_biUnion.mp hp₂ with ⟨p₂, hp₂F, hlift⟩
      rcases Finset.mem_image.mp hlift with ⟨q, _, rfl⟩
      exact hz₂ p₂ hp₂F g ((liftPatternSnd_occurs_iff p₂ q z g).mp hoc).1
  · intro hz
    refine ⟨fun p hp g hoc ↦ ?_, fun p hp g hoc ↦ ?_⟩
    · let q : p.support → B := fun u ↦ (z (g * u.val)).2
      exact hz (liftPatternFst p q) (Finset.mem_coe.mpr (Finset.mem_union_left G₂
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩))) g
        ((liftPatternFst_occurs_iff p q z g).mpr ⟨hoc, fun _ ↦ rfl⟩)
    · let q : p.support → A := fun u ↦ (z (g * u.val)).1
      exact hz (liftPatternSnd p q) (Finset.mem_coe.mpr (Finset.mem_union_right G₁
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩))) g
        ((liftPatternSnd_occurs_iff p q z g).mpr ⟨hoc, fun _ ↦ rfl⟩)

end ProductSFT

/-! ### 2. Disjoint-union subshifts -/

section SumSubshift

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]

private lemma sum_branch_isClosed {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
    (X : MulSubshift C G) :
    IsClosed {z : G → C ⊕ D | ∃ x ∈ X, z = Sum.inl ∘ x} := by
  by_cases hC : Nonempty C
  · obtain ⟨c₀⟩ := hC
    have heq : {z : G → C ⊕ D | ∃ x ∈ X, z = Sum.inl ∘ x} =
        {z : G → C ⊕ D | ∀ g : G, z g ∈ Set.range (Sum.inl : C → C ⊕ D)} ∩
          ((fun z g ↦ Sum.elim id (fun _ ↦ c₀) (z g)) ⁻¹' (X : Set (G → C))) := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun g ↦ ⟨x g, rfl⟩, by simpa [Function.comp_def] using hx⟩
      · rintro ⟨hmem, hx⟩
        choose x hxg using hmem
        refine ⟨x, ?_, funext fun g ↦ (hxg g).symm⟩
        have hproj : (fun g ↦ Sum.elim id (fun _ ↦ c₀) (z g)) = x :=
          funext fun g ↦ by rw [← hxg g]; rfl
        rwa [← hproj]
    rw [heq]
    have hrange : IsClosed (Set.range (Sum.inl : C → C ⊕ D)) := by
      rw [← Set.compl_range_inr]
      exact isOpen_range_inr.isClosed_compl
    have h1 : IsClosed {z : G → C ⊕ D | ∀ g : G, z g ∈ Set.range (Sum.inl : C → C ⊕ D)} := by
      rw [show {z : G → C ⊕ D | ∀ g : G, z g ∈ Set.range (Sum.inl : C → C ⊕ D)} =
          ⋂ g : G, (fun z : G → C ⊕ D ↦ z g) ⁻¹' Set.range (Sum.inl : C → C ⊕ D) by ext; simp]
      exact isClosed_iInter fun g ↦ hrange.preimage (continuous_apply g)
    have h2 : Continuous (fun (z : G → C ⊕ D) g ↦ Sum.elim id (fun _ ↦ c₀) (z g)) :=
      continuous_pi fun g ↦ (continuous_id.sumElim continuous_const).comp (continuous_apply g)
    exact h1.inter (X.isClosed.preimage h2)
  · have : IsEmpty C := not_nonempty_iff.mp hC
    have hempty : {z : G → C ⊕ D | ∃ x ∈ X, z = Sum.inl ∘ x} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x _ _
      exact IsEmpty.false (x 1)
    rw [hempty]
    exact isClosed_empty

private lemma sum_swap_comp_mem_iff {C D : Type*} [TopologicalSpace D]
    {Y : MulSubshift D G} {z : G → C ⊕ D} :
    (∃ y ∈ Y, (fun g ↦ (z g).swap) = Sum.inl ∘ y) ↔ ∃ y ∈ Y, z = Sum.inr ∘ y := by
  constructor
  · rintro ⟨y, hy, hw⟩
    exact ⟨y, hy, funext fun g ↦ by simpa using congrArg Sum.swap (congrFun hw g)⟩
  · rintro ⟨y, hy, hz⟩
    exact ⟨y, hy, funext fun g ↦ by simp [congrFun hz g]⟩

private lemma sum_isClosed (X : MulSubshift A G) (Y : MulSubshift B G) :
    IsClosed {z : G → A ⊕ B | (∃ x ∈ X, z = Sum.inl ∘ x) ∨ (∃ y ∈ Y, z = Sum.inr ∘ y)} := by
  have heq : {z : G → A ⊕ B | (∃ x ∈ X, z = Sum.inl ∘ x) ∨ (∃ y ∈ Y, z = Sum.inr ∘ y)} =
      {z : G → A ⊕ B | ∃ x ∈ X, z = Sum.inl ∘ x} ∪
        ((fun (z : G → A ⊕ B) g ↦ (z g).swap) ⁻¹'
          {w : G → B ⊕ A | ∃ y ∈ Y, w = Sum.inl ∘ y}) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_preimage]
    exact or_congr_right sum_swap_comp_mem_iff.symm
  rw [heq]
  have hswap : Continuous (fun (z : G → A ⊕ B) g ↦ (z g).swap) :=
    continuous_pi fun g ↦ (Homeomorph.sumComm A B).continuous.comp (continuous_apply g)
  exact (sum_branch_isClosed X).union ((sum_branch_isClosed Y).preimage hswap)

/-- The **disjoint-union subshift** `X.sum Y` on `(A ⊕ B)^G`, consisting of left-tagged copies of
configurations in `X` and right-tagged copies of configurations in `Y`. -/
@[expose] def MulSubshift.sum (X : MulSubshift A G) (Y : MulSubshift B G) :
    MulSubshift (A ⊕ B) G where
  carrier := {z : G → A ⊕ B | (∃ x ∈ X, z = Sum.inl ∘ x) ∨ (∃ y ∈ Y, z = Sum.inr ∘ y)}
  isClosed := by exact sum_isClosed X Y
  mapsTo g _ hz := by
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact .inl ⟨mulShift g x, X.mapsTo g hx, rfl⟩
    · exact .inr ⟨mulShift g y, Y.mapsTo g hy, rfl⟩

/-- Definitional expansion of `MulSubshift.sum`. -/
theorem MulSubshift.sum_def (X : MulSubshift A G) (Y : MulSubshift B G) :
    (X.sum Y : Set (G → A ⊕ B)) =
      {z : G → A ⊕ B | (∃ x ∈ X, z = Sum.inl ∘ x) ∨ (∃ y ∈ Y, z = Sum.inr ∘ y)} := rfl

/-- Membership characterization for `MulSubshift.sum`. -/
theorem MulSubshift.mem_sum_iff {X : MulSubshift A G} {Y : MulSubshift B G} {z : G → A ⊕ B} :
    z ∈ X.sum Y ↔ (∃ x ∈ X, z = Sum.inl ∘ x) ∨ (∃ y ∈ Y, z = Sum.inr ∘ y) := Iff.rfl

/-- `X.sum Y` is nonempty if and only if `X` is nonempty or `Y` is nonempty. -/
theorem MulSubshift.sum_nonempty_iff {X : MulSubshift A G} {Y : MulSubshift B G} :
    ((X.sum Y : MulSubshift (A ⊕ B) G) : Set (G → A ⊕ B)).Nonempty ↔
      (X : Set (G → A)).Nonempty ∨ (Y : Set (G → B)).Nonempty := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · exact .inl ⟨x, hx⟩
    · exact .inr ⟨y, hy⟩
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨Sum.inl ∘ x, .inl ⟨x, hx, rfl⟩⟩
    · exact ⟨Sum.inr ∘ y, .inr ⟨y, hy, rfl⟩⟩

private lemma mem_of_sum_branch_inl {X : MulSubshift A G} {Y : MulSubshift B G}
    {z : X.sum Y} {a₀ : A} (hz : z.val 1 = Sum.inl a₀) :
    (fun g ↦ Sum.elim id (fun _ ↦ a₀) (z.val g)) ∈ X := by
  rcases z.property with ⟨x, hx, hzx⟩ | ⟨_, _, hzy⟩
  · convert hx using 1
    funext g
    simp [hzx]
  · exfalso
    have hcon := congrFun hzy 1
    rw [hz] at hcon
    cases hcon

private lemma mem_of_sum_branch_inr {X : MulSubshift A G} {Y : MulSubshift B G}
    {z : X.sum Y} {b₀ : B} (hz : z.val 1 = Sum.inr b₀) :
    (fun g ↦ Sum.elim (fun _ ↦ b₀) id (z.val g)) ∈ Y := by
  rcases z.property with ⟨_, _, hzx⟩ | ⟨y, hy, hzy⟩
  · exfalso
    have hcon := congrFun hzx 1
    rw [hz] at hcon
    cases hcon
  · convert hy using 1
    funext g
    simp [hzy]

private lemma sumHomeomorph_continuous_toFun (X : MulSubshift A G) (Y : MulSubshift B G) :
    Continuous (fun z : X.sum Y ↦
      match hz : z.val 1 with
      | Sum.inl a₀ => (Sum.inl ⟨fun g ↦ Sum.elim id (fun _ ↦ a₀) (z.val g),
          mem_of_sum_branch_inl hz⟩ : X ⊕ Y)
      | Sum.inr b₀ => Sum.inr ⟨fun g ↦ Sum.elim (fun _ ↦ b₀) id (z.val g),
          mem_of_sum_branch_inr hz⟩) := by
  classical
  -- Step: separate branches locally using the clopen evaluation `(z.1 1).isLeft`.
  let p : X.sum Y → Bool := fun z ↦ (z.val 1).isLeft
  have hleft : Continuous (Sum.isLeft : A ⊕ B → Bool) :=
    continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩
  have hp : Continuous p :=
    hleft.comp ((continuous_apply (1 : G)).comp continuous_subtypeVal)
  rw [continuous_iff_continuousAt]
  intro z₀
  have hpre : p ⁻¹' {p z₀} ∈ 𝓝 z₀ := (isOpen_discrete _).preimage hp |>.mem_nhds rfl
  cases hz0 : z₀.val 1 with
  | inl a₀ =>
    rcases z₀.property with ⟨x₀, hx₀, _⟩ | ⟨_, _, hzy⟩
    · let fL : X.sum Y → X ⊕ Y := fun z ↦
        Sum.inl ⟨fun g ↦ Sum.elim id (fun _ ↦ x₀ g) (z.val g), by
          rcases z.property with ⟨x, hx, hzx⟩ | ⟨_, _, hzy⟩
          · convert hx using 1; funext g; simp [hzx]
          · convert hx₀ using 1; funext g; simp [hzy]⟩
      have hfL_cont : ContinuousAt fL z₀ := Continuous.continuousAt <| continuous_inl.comp <|
        (continuous_pi fun g ↦ (continuous_id.sumElim continuous_const).comp
          ((continuous_apply g).comp continuous_subtypeVal)).subtype_mk _
      refine hfL_cont.congr_of_eventuallyEq (Filter.eventually_of_mem hpre fun z hz ↦ ?_)
      have hzl : (z.val 1).isLeft = true := by simpa [p, hz0] using hz
      rcases Sum.isLeft_iff.mp hzl with ⟨a, ha⟩
      rcases z with ⟨z, ⟨x, hx, rfl⟩ | ⟨y, hy, hzy⟩⟩
      · simp [fL, Function.comp_apply]
      · have hcon := congrFun hzy 1
        simp [hcon] at ha
    · exfalso
      have hcon := congrFun hzy 1
      rw [hz0] at hcon
      cases hcon
  | inr b₀ =>
    rcases z₀.property with ⟨_, _, hzx⟩ | ⟨y₀, hy₀, _⟩
    · exfalso
      have hcon := congrFun hzx 1
      rw [hz0] at hcon
      cases hcon
    · let fR : X.sum Y → X ⊕ Y := fun z ↦
        Sum.inr ⟨fun g ↦ Sum.elim (fun _ ↦ y₀ g) id (z.val g), by
          rcases z.property with ⟨_, _, hzx⟩ | ⟨y, hy, hzy⟩
          · convert hy₀ using 1; funext g; simp [hzx]
          · convert hy using 1; funext g; simp [hzy]⟩
      have hfR_cont : ContinuousAt fR z₀ := Continuous.continuousAt <| continuous_inr.comp <|
        (continuous_pi fun g ↦ (continuous_const.sumElim continuous_id).comp
          ((continuous_apply g).comp continuous_subtypeVal)).subtype_mk _
      refine hfR_cont.congr_of_eventuallyEq (Filter.eventually_of_mem hpre fun z hz ↦ ?_)
      have hzr : (z.val 1).isLeft = false := by simpa [p, hz0] using hz
      cases hzw : z.val 1 with
      | inl a => simp [hzw] at hzr
      | inr b =>
        rcases z with ⟨z, ⟨x, hx, hzx⟩ | ⟨y, hy, rfl⟩⟩
        · have hcon := congrFun hzx 1
          simp [hcon] at hzw
        · simp [fR, Function.comp_apply]

/-- Canonical homeomorphism `X.sum Y ≃ₜ X ⊕ Y`. -/
@[expose] def MulSubshift.sumHomeomorph (X : MulSubshift A G) (Y : MulSubshift B G) :
    X.sum Y ≃ₜ X ⊕ Y where
  toFun z := match hz : z.val 1 with
    | Sum.inl a₀ => Sum.inl ⟨fun g ↦ Sum.elim id (fun _ ↦ a₀) (z.val g), by
        exact mem_of_sum_branch_inl hz⟩
    | Sum.inr b₀ => Sum.inr ⟨fun g ↦ Sum.elim (fun _ ↦ b₀) id (z.val g), by
        exact mem_of_sum_branch_inr hz⟩
  invFun s := match s with
    | Sum.inl x => ⟨Sum.inl ∘ x.val, .inl ⟨x.val, x.property, rfl⟩⟩
    | Sum.inr y => ⟨Sum.inr ∘ y.val, .inr ⟨y.val, y.property, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨z, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · dsimp only [Function.comp_apply]; apply Subtype.ext; funext g; rfl
    · dsimp only [Function.comp_apply]; apply Subtype.ext; funext g; rfl
  right_inv s := by
    rcases s with x | y <;> rfl
  continuous_toFun := by exact sumHomeomorph_continuous_toFun X Y
  continuous_invFun := continuous_sum_dom.mpr
    ⟨(continuous_pi fun g ↦ continuous_inl.comp
      ((continuous_apply g).comp
        (continuous_subtypeVal : Continuous fun x : X ↦ x.val))).subtype_mk _,
     (continuous_pi fun g ↦ continuous_inr.comp
      ((continuous_apply g).comp
        (continuous_subtypeVal : Continuous fun y : Y ↦ y.val))).subtype_mk _⟩

@[simp, grind =]
theorem MulSubshift.sumHomeomorph_symm_inl (X : MulSubshift A G) (Y : MulSubshift B G)
    (x : X) :
    ((X.sumHomeomorph Y).symm (.inl x) : G → A ⊕ B) = Sum.inl ∘ x.val := rfl

@[simp, grind =]
theorem MulSubshift.sumHomeomorph_symm_inr (X : MulSubshift A G) (Y : MulSubshift B G)
    (y : Y) :
    ((X.sumHomeomorph Y).symm (.inr y) : G → A ⊕ B) = Sum.inr ∘ y.val := rfl

theorem MulSubshift.sumHomeomorph_apply_symm_inl (X : MulSubshift A G) (Y : MulSubshift B G)
    (x : X) :
    X.sumHomeomorph Y ((X.sumHomeomorph Y).symm (.inl x)) = .inl x :=
  (X.sumHomeomorph Y).apply_symm_apply (.inl x)

theorem MulSubshift.sumHomeomorph_apply_symm_inr (X : MulSubshift A G) (Y : MulSubshift B G)
    (y : Y) :
    X.sumHomeomorph Y ((X.sumHomeomorph Y).symm (.inr y)) = .inr y :=
  (X.sumHomeomorph Y).apply_symm_apply (.inr y)

/-- `MulSubshift.sumHomeomorph` intertwines the restricted shift action on `X ⊕ Y`. -/
theorem MulSubshift.sumHomeomorph_restrictShift (X : MulSubshift A G) (Y : MulSubshift B G)
    (g : G) (z : X.sum Y) :
    X.sumHomeomorph Y ((X.sum Y).restrictShift g z) =
      Sum.map (X.restrictShift g) (Y.restrictShift g) (X.sumHomeomorph Y z) := by
  rcases z with ⟨z, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩ <;> rfl

/-- Left embedding `X → X.sum Y` is a morphism. -/
theorem MulSubshift.isMorphism_sumInl (X : MulSubshift A G) (Y : MulSubshift B G) :
    X.IsMorphism (X.sum Y) (fun x ↦ (X.sumHomeomorph Y).symm (.inl x)) :=
  ⟨(X.sumHomeomorph Y).continuous_invFun.comp continuous_inl, fun _ _ ↦ Subtype.ext rfl⟩

/-- Left embedding `X → X.sum Y` is injective. -/
theorem MulSubshift.injective_sumInl (X : MulSubshift A G) (Y : MulSubshift B G) :
    Injective (fun x : X ↦ (X.sumHomeomorph Y).symm (.inl x)) := fun _ _ h ↦
  Sum.inl.inj ((X.sumHomeomorph Y).symm.injective h)

/-- Right embedding `Y → X.sum Y` is a morphism. -/
theorem MulSubshift.isMorphism_sumInr (X : MulSubshift A G) (Y : MulSubshift B G) :
    Y.IsMorphism (X.sum Y) (fun y ↦ (X.sumHomeomorph Y).symm (.inr y)) :=
  ⟨(X.sumHomeomorph Y).continuous_invFun.comp continuous_inr, fun _ _ ↦ Subtype.ext rfl⟩

/-- Right embedding `Y → X.sum Y` is injective. -/
theorem MulSubshift.injective_sumInr (X : MulSubshift A G) (Y : MulSubshift B G) :
    Injective (fun y : Y ↦ (X.sumHomeomorph Y).symm (.inr y)) := fun _ _ h ↦
  Sum.inr.inj ((X.sumHomeomorph Y).symm.injective h)

/-- Topological conjugacy `(⊥ : MulSubshift B G).sum X ≃ₜ* X`. -/
@[expose] def MulSubshift.botSumEquiv (X : MulSubshift A G) :
    MulSubshiftEquiv ((⊥ : MulSubshift B G).sum X) X :=
  let h : ((⊥ : MulSubshift B G).sum X) ≃ₜ X :=
    { toFun := fun z ↦ (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X z).elim
        (fun b ↦ False.elim b.property) id
      invFun := fun x ↦ (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X).symm (.inr x)
      left_inv := fun z ↦ by
        rcases hz : (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X z) with b | x
        · exact False.elim b.property
        · simpa [hz] using
            (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X).symm_apply_apply z
      right_inv := fun x ↦ by simp
      continuous_toFun := ((continuous_iff_continuousAt.mpr fun b : (⊥ : MulSubshift B G) ↦
        False.elim b.property).sumElim continuous_id).comp
        (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X).continuous
      continuous_invFun :=
        (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X).continuous_invFun.comp
          continuous_inr }
  { toHomeomorph := h
    map_shift' := fun k z ↦ by
      change Sum.elim (fun b : (⊥ : MulSubshift B G) ↦ False.elim b.property) id
          (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X
            (((⊥ : MulSubshift B G).sum X).restrictShift k z)) =
        X.restrictShift k (Sum.elim (fun b : (⊥ : MulSubshift B G) ↦ False.elim b.property) id
          (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X z))
      rw [MulSubshift.sumHomeomorph_restrictShift]
      rcases (MulSubshift.sumHomeomorph (⊥ : MulSubshift B G) X z) with b | x
      · exact False.elim b.property
      · rfl }

/-- Topological conjugacy `X.sum (⊥ : MulSubshift B G) ≃ₜ* X`. -/
@[expose] def MulSubshift.sumBotEquiv (X : MulSubshift A G) :
    MulSubshiftEquiv (X.sum (⊥ : MulSubshift B G)) X :=
  let h : (X.sum (⊥ : MulSubshift B G)) ≃ₜ X :=
    { toFun := fun z ↦ (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G) z).elim
        id (fun b ↦ False.elim b.property)
      invFun := fun x ↦ (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G)).symm (.inl x)
      left_inv := fun z ↦ by
        rcases hz : (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G) z) with x | b
        · simpa [hz] using
            (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G)).symm_apply_apply z
        · exact False.elim b.property
      right_inv := fun x ↦ by simp
      continuous_toFun := (continuous_id.sumElim
        (continuous_iff_continuousAt.mpr fun b : (⊥ : MulSubshift B G) ↦
          False.elim b.property)).comp
        (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G)).continuous
      continuous_invFun :=
        (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G)).continuous_invFun.comp
          continuous_inl }
  { toHomeomorph := h
    map_shift' := fun k z ↦ by
      change Sum.elim id (fun b : (⊥ : MulSubshift B G) ↦ False.elim b.property)
          (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G)
            ((X.sum (⊥ : MulSubshift B G)).restrictShift k z)) =
        X.restrictShift k (Sum.elim id (fun b : (⊥ : MulSubshift B G) ↦ False.elim b.property)
          (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G) z))
      rw [MulSubshift.sumHomeomorph_restrictShift]
      rcases (MulSubshift.sumHomeomorph X (⊥ : MulSubshift B G) z) with x | b
      · rfl
      · exact False.elim b.property }

/-- Topological conjugacy `X.sum Y ≃ₜ* Y.sum X`. -/
@[expose] def MulSubshift.sumCommEquiv (X : MulSubshift A G) (Y : MulSubshift B G) :
    MulSubshiftEquiv (X.sum Y) (Y.sum X) :=
  let h : (X.sum Y) ≃ₜ (Y.sum X) :=
    { toFun := fun z ↦ ⟨fun g ↦ (z.val g).swap, by
        rcases z.property with ⟨x, hx, hzx⟩ | ⟨y, hy, hzy⟩
        · exact .inr ⟨x, hx, funext fun g ↦ by simp [congrFun hzx g]⟩
        · exact .inl ⟨y, hy, funext fun g ↦ by simp [congrFun hzy g]⟩⟩
      invFun := fun z ↦ ⟨fun g ↦ (z.val g).swap, by
        rcases z.property with ⟨y, hy, hzy⟩ | ⟨x, hx, hzx⟩
        · exact .inr ⟨y, hy, funext fun g ↦ by simp [congrFun hzy g]⟩
        · exact .inl ⟨x, hx, funext fun g ↦ by simp [congrFun hzx g]⟩⟩
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ Sum.swap_swap _
      right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ Sum.swap_swap _
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun g ↦ (Homeomorph.sumComm A B).continuous.comp
          ((continuous_apply g).comp continuous_subtypeVal))
        fun z ↦ by
          rcases z.property with ⟨x, hx, hzx⟩ | ⟨y, hy, hzy⟩
          · exact .inr ⟨x, hx, funext fun g ↦ by simp [congrFun hzx g]⟩
          · exact .inl ⟨y, hy, funext fun g ↦ by simp [congrFun hzy g]⟩
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun g ↦ (Homeomorph.sumComm B A).continuous.comp
          ((continuous_apply g).comp continuous_subtypeVal))
        fun z ↦ by
          rcases z.property with ⟨y, hy, hzy⟩ | ⟨x, hx, hzx⟩
          · exact .inr ⟨y, hy, funext fun g ↦ by simp [congrFun hzy g]⟩
          · exact .inl ⟨x, hx, funext fun g ↦ by simp [congrFun hzx g]⟩ }
  { toHomeomorph := h
    map_shift' := fun _ _ ↦ Subtype.ext rfl }

/-- Combine two subshift maps `Φ₁ : X → Z` and `Φ₂ : Y → Z` into a map `X.sum Y → Z`. -/
@[expose] def MulSubshift.sumElim {C : Type*} [TopologicalSpace C] {X : MulSubshift A G}
    {Y : MulSubshift B G} {Z : MulSubshift C G} (Φ₁ : X → Z) (Φ₂ : Y → Z) :
    X.sum Y → Z :=
  fun z ↦ Sum.elim Φ₁ Φ₂ (X.sumHomeomorph Y z)

@[simp, grind =]
theorem MulSubshift.sumElim_inl {C : Type*} [TopologicalSpace C] {X : MulSubshift A G}
    {Y : MulSubshift B G} {Z : MulSubshift C G} (Φ₁ : X → Z) (Φ₂ : Y → Z) (x : X) :
    MulSubshift.sumElim Φ₁ Φ₂ ((X.sumHomeomorph Y).symm (.inl x)) = Φ₁ x := by
  simp [MulSubshift.sumElim]

@[simp, grind =]
theorem MulSubshift.sumElim_inr {C : Type*} [TopologicalSpace C] {X : MulSubshift A G}
    {Y : MulSubshift B G} {Z : MulSubshift C G} (Φ₁ : X → Z) (Φ₂ : Y → Z) (y : Y) :
    MulSubshift.sumElim Φ₁ Φ₂ ((X.sumHomeomorph Y).symm (.inr y)) = Φ₂ y := by
  simp [MulSubshift.sumElim]

/-- Combining two subshift morphisms `X → Z` and `Y → Z` yields a morphism `X.sum Y → Z`. -/
theorem MulSubshift.isMorphism_sumElim {C : Type*} [TopologicalSpace C] {X : MulSubshift A G}
    {Y : MulSubshift B G} {Z : MulSubshift C G} {Φ₁ : X → Z} {Φ₂ : Y → Z}
    (h₁ : X.IsMorphism Z Φ₁) (h₂ : Y.IsMorphism Z Φ₂) :
    (X.sum Y).IsMorphism Z (MulSubshift.sumElim Φ₁ Φ₂) := by
  refine ⟨(h₁.1.sumElim h₂.1).comp (X.sumHomeomorph Y).continuous, fun g z ↦ ?_⟩
  dsimp only [MulSubshift.sumElim]
  rw [MulSubshift.sumHomeomorph_restrictShift]
  rcases X.sumHomeomorph Y z with x | y
  · exact h₁.2 g x
  · exact h₂.2 g y

/-- If `Φ₁ : X → Z` is a morphism and `Φ₂ : Y → Z` is a factor map, then
`sumElim Φ₁ Φ₂ : X.sum Y → Z` is a factor map. -/
theorem MulSubshift.isFactorMap_sumElim_of_right {C : Type*} [TopologicalSpace C]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Z : MulSubshift C G} {Φ₁ : X → Z} {Φ₂ : Y → Z}
    (h₁ : X.IsMorphism Z Φ₁) (h₂ : Y.IsFactorMap Z Φ₂) :
    (X.sum Y).IsFactorMap Z (MulSubshift.sumElim Φ₁ Φ₂) :=
  ⟨MulSubshift.isMorphism_sumElim h₁ h₂.1, fun z ↦
    let ⟨y, hy⟩ := h₂.2 z
    ⟨(X.sumHomeomorph Y).symm (.inr y), by simp [hy]⟩⟩

end SumSubshift

section SumSFT

private def sumPairPattern {A B G : Type*} [Inhabited B] [One G] (s : G)
    (c₁ c₂ : A ⊕ B) : Pattern (A ⊕ B) G where
  config g := by
    classical
    exact if g = 1 then c₁ else if g = s then c₂ else default
  support := by classical exact {1, s}
  condition g hg := by
    classical
    have h1 : g ≠ 1 := fun h ↦ hg (by simp [h])
    have hs : g ≠ s := fun h ↦ hg (by simp [h])
    simp [h1, hs]

private lemma sumPairPattern_occurs_iff {A B G : Type*} [Inhabited B] [Monoid G]
    {s : G} (hs1 : s ≠ 1) {c₁ c₂ : A ⊕ B} {z : G → A ⊕ B} {g : G} :
    (sumPairPattern s c₁ c₂).mulOccursInAt z g ↔ z (g * 1) = c₁ ∧ z (g * s) = c₂ := by
  classical
  simp only [Pattern.mulOccursInAt_iff, sumPairPattern]
  constructor
  · intro h
    exact ⟨by simpa using h 1 (by simp), by simpa [hs1] using h s (by simp)⟩
  · rintro ⟨h1, hs⟩ u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using h1
    · rw [Finset.mem_singleton] at hu'
      subst hu'
      simp [hs1, hs]

private def liftPatternSumInl {A B G : Type*} [Inhabited A] [Inhabited B]
    (p : Pattern A G) : Pattern (A ⊕ B) G where
  config g := by
    classical
    exact if g ∈ p.support then .inl (p.config g) else default
  support := p.support
  condition _ hg := by classical simp [hg]

private def liftPatternSumInr {A B G : Type*} [Inhabited B]
    (p : Pattern B G) : Pattern (A ⊕ B) G where
  config g := by
    classical
    exact if g ∈ p.support then .inr (p.config g) else default
  support := p.support
  condition _ hg := by classical simp [hg]

private def singletonPatternSum {A B G : Type*} [Inhabited B] [One G]
    (c : A ⊕ B) : Pattern (A ⊕ B) G where
  config g := by classical exact if g = 1 then c else default
  support := {1}
  condition _ hg := by
    classical
    simp [Finset.notMem_singleton.mp hg]

private lemma sum_sft_avoid_inl {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] [Inhabited A] [Fintype B] [Inhabited B]
    [Group G] [DecidableEq (Pattern (A ⊕ B) G)]
    {mix₁ mix₂ patL patR : Finset (Pattern (A ⊕ B) G)}
    {S' : Finset G} {F₁ : Finset (Pattern A G)}
    (hmix₁ : mix₁ = S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inl ab.1) (.inr ab.2))
    (hmix₂ : mix₂ = S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inr ab.2) (.inl ab.1))
    (hS' : ∀ s ∈ S', s ≠ 1)
    (hpatL : patL = F₁.biUnion fun p ↦ by
      classical exact if p.support.Nonempty then {liftPatternSumInl p}
        else (Finset.univ : Finset A).image fun a ↦ singletonPatternSum (.inl a))
    {F₂ : Finset (Pattern B G)}
    (hpatR : patR = F₂.biUnion fun q ↦ by
      classical exact if q.support.Nonempty then {liftPatternSumInr q}
        else (Finset.univ : Finset B).image fun b ↦ singletonPatternSum (.inr b))
    {x : G → A} (hx : x ∈ MulSubshift.ofForbidden (F₁ : Set (Pattern A G))) :
    ∀ p ∈ ((mix₁ ∪ mix₂ ∪ patL ∪ patR : Finset (Pattern (A ⊕ B) G)) :
        Set (Pattern (A ⊕ B) G)),
      ∀ g : G, ¬ p.mulOccursInAt (Sum.inl ∘ x) g := by
  classical
  intro p hp g hoc
  rw [MulSubshift.mem_ofForbidden_iff] at hx
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp
  rcases hp with ((hm | hm) | hl) | hr
  · rw [hmix₁] at hm
    rcases Finset.mem_biUnion.mp hm with ⟨s, hs, hab⟩
    rcases Finset.mem_image.mp hab with ⟨ab, _, rfl⟩
    have h := (sumPairPattern_occurs_iff (hS' s hs)).mp hoc |>.2
    simp at h
  · rw [hmix₂] at hm
    rcases Finset.mem_biUnion.mp hm with ⟨s, hs, hab⟩
    rcases Finset.mem_image.mp hab with ⟨ab, _, rfl⟩
    have h := (sumPairPattern_occurs_iff (hS' s hs)).mp hoc |>.1
    simp at h
  · rw [hpatL] at hl
    rcases Finset.mem_biUnion.mp hl with ⟨q, hqF, hqp⟩
    split_ifs at hqp with hqne
    · rw [Finset.mem_singleton] at hqp
      subst hqp
      refine hx q hqF g fun u hu ↦ ?_
      simpa [liftPatternSumInl, hu] using hoc u hu
    · rcases Finset.mem_image.mp hqp with ⟨a, _, rfl⟩
      exact hx q hqF g fun u hu ↦ False.elim (hqne ⟨u, hu⟩)
  · rw [hpatR] at hr
    rcases Finset.mem_biUnion.mp hr with ⟨q, _, hqp⟩
    split_ifs at hqp with hqne
    · rw [Finset.mem_singleton] at hqp
      subst hqp
      obtain ⟨u, hu⟩ := hqne
      have h := hoc u hu
      simp [liftPatternSumInr, hu] at h
    · rcases Finset.mem_image.mp hqp with ⟨b, _, rfl⟩
      have h := hoc 1 (by simp [singletonPatternSum])
      simp [singletonPatternSum] at h

private lemma sum_sft_avoid_inr {A B G : Type*} [Fintype A] [Inhabited A]
    [TopologicalSpace B] [DiscreteTopology B] [Fintype B] [Inhabited B]
    [Group G] [DecidableEq (Pattern (A ⊕ B) G)]
    {mix₁ mix₂ patL patR : Finset (Pattern (A ⊕ B) G)}
    {S' : Finset G} {F₁ : Finset (Pattern A G)}
    (hmix₁ : mix₁ = S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inl ab.1) (.inr ab.2))
    (hmix₂ : mix₂ = S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inr ab.2) (.inl ab.1))
    (hS' : ∀ s ∈ S', s ≠ 1)
    (hpatL : patL = F₁.biUnion fun p ↦ by
      classical exact if p.support.Nonempty then {liftPatternSumInl p}
        else (Finset.univ : Finset A).image fun a ↦ singletonPatternSum (.inl a))
    {F₂ : Finset (Pattern B G)}
    (hpatR : patR = F₂.biUnion fun q ↦ by
      classical exact if q.support.Nonempty then {liftPatternSumInr q}
        else (Finset.univ : Finset B).image fun b ↦ singletonPatternSum (.inr b))
    {y : G → B} (hy : y ∈ MulSubshift.ofForbidden (F₂ : Set (Pattern B G))) :
    ∀ p ∈ ((mix₁ ∪ mix₂ ∪ patL ∪ patR : Finset (Pattern (A ⊕ B) G)) :
        Set (Pattern (A ⊕ B) G)),
      ∀ g : G, ¬ p.mulOccursInAt (Sum.inr ∘ y) g := by
  classical
  intro p hp g hoc
  rw [MulSubshift.mem_ofForbidden_iff] at hy
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hp
  rcases hp with ((hm | hm) | hl) | hr
  · rw [hmix₁] at hm
    rcases Finset.mem_biUnion.mp hm with ⟨s, hs, hab⟩
    rcases Finset.mem_image.mp hab with ⟨ab, _, rfl⟩
    have h := (sumPairPattern_occurs_iff (hS' s hs)).mp hoc |>.1
    simp at h
  · rw [hmix₂] at hm
    rcases Finset.mem_biUnion.mp hm with ⟨s, hs, hab⟩
    rcases Finset.mem_image.mp hab with ⟨ab, _, rfl⟩
    have h := (sumPairPattern_occurs_iff (hS' s hs)).mp hoc |>.2
    simp at h
  · rw [hpatL] at hl
    rcases Finset.mem_biUnion.mp hl with ⟨q, _, hqp⟩
    split_ifs at hqp with hqne
    · rw [Finset.mem_singleton] at hqp
      subst hqp
      obtain ⟨u, hu⟩ := hqne
      have h := hoc u hu
      simp [liftPatternSumInl, hu] at h
    · rcases Finset.mem_image.mp hqp with ⟨a, _, rfl⟩
      have h := hoc 1 (by simp [singletonPatternSum])
      simp [singletonPatternSum] at h
  · rw [hpatR] at hr
    rcases Finset.mem_biUnion.mp hr with ⟨q, hqF, hqp⟩
    split_ifs at hqp with hqne
    · rw [Finset.mem_singleton] at hqp
      subst hqp
      refine hy q hqF g fun u hu ↦ ?_
      simpa [liftPatternSumInr, hu] using hoc u hu
    · rcases Finset.mem_image.mp hqp with ⟨b, _, rfl⟩
      exact hy q hqF g fun u hu ↦ False.elim (hqne ⟨u, hu⟩)

/-- Over a finitely generated group `G` and finite discrete inhabited alphabets, the disjoint
union of two subshifts of finite type is a subshift of finite type. -/
theorem MulSubshift.IsOfFiniteType.sum {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Inhabited A] [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [Group G] {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    {X : MulSubshift A G} {Y : MulSubshift B G}
    (hX : X.IsOfFiniteType) (hY : Y.IsOfFiniteType) : (X.sum Y).IsOfFiniteType := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rcases hX with ⟨F₁, rfl⟩
  rcases hY with ⟨F₂, rfl⟩
  let S' : Finset G := S.filter (· ≠ 1)
  have hS' : ∀ s ∈ S', s ≠ 1 := fun s hs ↦ (Finset.mem_filter.mp hs).2
  let mix₁ : Finset (Pattern (A ⊕ B) G) :=
    S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inl ab.1) (.inr ab.2)
  let mix₂ : Finset (Pattern (A ⊕ B) G) :=
    S'.biUnion fun s ↦ (Finset.univ : Finset (A × B)).image fun ab ↦
      sumPairPattern s (.inr ab.2) (.inl ab.1)
  let patL : Finset (Pattern (A ⊕ B) G) :=
    F₁.biUnion fun p ↦ if p.support.Nonempty then {liftPatternSumInl p}
      else (Finset.univ : Finset A).image fun a ↦ singletonPatternSum (.inl a)
  let patR : Finset (Pattern (A ⊕ B) G) :=
    F₂.biUnion fun q ↦ if q.support.Nonempty then {liftPatternSumInr q}
      else (Finset.univ : Finset B).image fun b ↦ singletonPatternSum (.inr b)
  refine ⟨mix₁ ∪ mix₂ ∪ patL ∪ patR, MulSubshift.ext fun z ↦ ?_⟩
  rw [MulSubshift.mem_sum_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact sum_sft_avoid_inl rfl rfl hS' rfl rfl hx
    · exact sum_sft_avoid_inr rfl rfl hS' rfl rfl hy
  · intro hz
    -- Step: branch-preserving shifts generate all of `G`, forcing `z` into a single summand.
    let H : Subgroup G :=
      { carrier := {g : G | ∀ h : G, (z (h * g)).isLeft = (z h).isLeft}
        one_mem' := fun h ↦ by simp
        mul_mem' := fun hg₁ hg₂ h ↦ by rw [← mul_assoc, hg₂ (h * _), hg₁ h]
        inv_mem' := fun {g} hg h ↦ by have h' := hg (h * g⁻¹); simpa using h'.symm }
    have hSH : (S : Set G) ⊆ (H : Set G) := fun s hs h ↦ by
      by_cases hs1 : s = 1
      · subst hs1; simp
      · have hs' : s ∈ S' := Finset.mem_filter.mpr ⟨hs, hs1⟩
        change (z (h * s)).isLeft = (z h).isLeft
        cases h1 : z h with
        | inl a =>
          cases h2 : z (h * s) with
          | inl _ => rfl
          | inr b =>
            exfalso
            refine hz (sumPairPattern s (.inl a) (.inr b)) ?_ h
              ((sumPairPattern_occurs_iff hs1).mpr ⟨by simpa using h1, h2⟩)
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs',
                Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))⟩))))
        | inr b =>
          cases h2 : z (h * s) with
          | inl a =>
            exfalso
            refine hz (sumPairPattern s (.inr b) (.inl a)) ?_ h
              ((sumPairPattern_occurs_iff hs1).mpr ⟨by simpa using h1, h2⟩)
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs',
                Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))⟩))))
          | inr _ => rfl
    have hle : Subgroup.closure (S : Set G) ≤ H := fun g hg ↦ by
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact hSH hs
      | one => exact H.one_mem
      | mul _ _ _ _ ih₁ ih₂ => exact H.mul_mem ih₁ ih₂
      | inv _ _ ih => exact H.inv_mem ih
    have hHtop : H = ⊤ := eq_top_iff.mpr (hS.closure_eq_top ▸ hle)
    have hconst : ∀ g : G, (z g).isLeft = (z 1).isLeft := fun g ↦ by
      have hg : g ∈ H := hHtop ▸ Subgroup.mem_top g
      simpa using hg 1
    -- Step: lift the branch configuration and check the forbidden patterns of `X` or `Y`.
    cases hz1 : z 1 with
    | inl a₀ =>
      let x : G → A := fun g ↦ Sum.elim id (fun _ ↦ a₀) (z g)
      have hzx : z = Sum.inl ∘ x := funext fun g ↦ by
        have hlg : (z g).isLeft = true := by rw [hconst g, hz1]; rfl
        rcases Sum.isLeft_iff.mp hlg with ⟨a, ha⟩
        simp [x, ha]
      refine .inl ⟨x, MulSubshift.mem_ofForbidden_iff.mpr fun p hp g hoc ↦ ?_, hzx⟩
      by_cases hpne : p.support.Nonempty
      · refine hz (liftPatternSumInl p) ?_ g fun u hu ↦ ?_
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp, by simp [hpne]⟩)))
        · have hu' : u ∈ p.support := hu
          rw [hzx, Function.comp_apply]
          simpa [liftPatternSumInl, hu'] using hoc u hu'
      · refine hz (singletonPatternSum (.inl a₀)) ?_ 1 fun u hu ↦ ?_
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp, by simp [hpne]⟩)))
        · simp only [singletonPatternSum, Finset.mem_singleton] at hu
          subst hu
          simp [singletonPatternSum, hz1]
    | inr b₀ =>
      let y : G → B := fun g ↦ Sum.elim (fun _ ↦ b₀) id (z g)
      have hzy : z = Sum.inr ∘ y := funext fun g ↦ by
        have hlg : (z g).isLeft = false := by rw [hconst g, hz1]; rfl
        cases hzg : z g with
        | inl _ => simp [hzg] at hlg
        | inr b => simp [y, hzg]
      refine .inr ⟨y, MulSubshift.mem_ofForbidden_iff.mpr fun p hp g hoc ↦ ?_, hzy⟩
      by_cases hpne : p.support.Nonempty
      · refine hz (liftPatternSumInr p) ?_ g fun u hu ↦ ?_
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp, by simp [hpne]⟩))
        · have hu' : u ∈ p.support := hu
          rw [hzy, Function.comp_apply]
          simpa [liftPatternSumInr, hu'] using hoc u hu'
      · refine hz (singletonPatternSum (.inr b₀)) ?_ 1 fun u hu ↦ ?_
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hp, by simp [hpne]⟩))
        · simp only [singletonPatternSum, Finset.mem_singleton] at hu
          subst hu
          simp [singletonPatternSum, hz1]

end SumSFT

/-! ### 3. Factor monotonicity, conjugacy invariance, and union/product entropy -/

section EntropyBounds

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Left summand entropy bound over finite alphabets and arbitrary monoids. -/
theorem MulSubshift.topEntropy_le_sum_left [Finite A] [Finite B] [Monoid G]
    (X : MulSubshift A G) (Y : MulSubshift B G) : X.topEntropy ≤ (X.sum Y).topEntropy := by
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | hXne
  · have hbot : X = ⊥ := MulSubshift.coe_eq_empty.mp hXe
    rw [hbot, MulSubshift.topEntropy_bot]
    exact MulSubshift.topEntropy_nonneg _
  · refine (MulSubshift.le_topEntropy_iff (X.sum Y)).mpr fun F hF ↦
      (X.topEntropy_le_div hF).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    let f : admissibleBlocks (X : Set (G → A)) F →
        admissibleBlocks ((X.sum Y) : Set (G → A ⊕ B)) F :=
      fun w ↦ ⟨fun u ↦ Sum.inl (w.val u), by
        rcases w.property with ⟨x, hx, hxw⟩
        exact ⟨Sum.inl ∘ x, .inl ⟨x, hx, rfl⟩, funext fun u ↦ by simp [← hxw]⟩⟩
    have hfinj : Injective f := fun _ _ h ↦ Subtype.ext <| funext fun u ↦
      Sum.inl.inj (congrFun (congrArg Subtype.val h) u)
    have _ : Nonempty (admissibleBlocks (X : Set (G → A)) F) :=
      (admissibleBlocks_nonempty_iff.mpr hXne).to_subtype
    let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
    let _ : Fintype (admissibleBlocks ((X.sum Y) : Set (G → A ⊕ B)) F) := Fintype.ofFinite _
    have hle : Nat.card (admissibleBlocks (X : Set (G → A)) F) ≤
        Nat.card (admissibleBlocks ((X.sum Y) : Set (G → A ⊕ B)) F) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hfinj
    exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hle)

/-- Right summand entropy bound over finite alphabets and arbitrary monoids. -/
theorem MulSubshift.topEntropy_le_sum_right [Finite A] [Finite B] [Monoid G]
    (X : MulSubshift A G) (Y : MulSubshift B G) : Y.topEntropy ≤ (X.sum Y).topEntropy := by
  have heq : (X.sum Y).topEntropy = (Y.sum X).topEntropy := by
    refine MulSubshift.topEntropy_eq_of_mulEquiv_equiv (MulEquiv.refl G) (Equiv.sumComm A B) ?_
    intro z
    simp only [MulSubshift.mem_sum_iff, Equiv.sumComm_apply]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact .inr ⟨x, hx, rfl⟩
      · exact .inl ⟨y, hy, rfl⟩
    · rintro (⟨y, hy, hyz⟩ | ⟨x, hx, hxz⟩)
      · exact .inr ⟨y, hy, funext fun g ↦ by simpa using congrArg Sum.swap (congrFun hyz g)⟩
      · exact .inl ⟨x, hx, funext fun g ↦ by simpa using congrArg Sum.swap (congrFun hxz g)⟩
  rw [heq]
  exact Y.topEntropy_le_sum_left X

private lemma card_admissibleBlocks_factor_le [Finite A] [Finite B] [Group G] [DecidableEq G]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y}
    (hΦ : X.IsFactorMap Y Φ) (U : Finset G) (f : (U → A) → B)
    (hcode : ∀ x : X, (Φ x : G → B) = mulSlidingBlockCode U f x.val) (F : Finset G) :
    Nat.card (admissibleBlocks (Y : Set (G → B)) F) ≤
      Nat.card (admissibleBlocks (X : Set (G → A)) F) *
        (Nat.card A) ^ ((F * U) \ F).card := by
  classical
  let _ : Fintype (admissibleBlocks (Y : Set (G → B)) F) := Fintype.ofFinite _
  let _ : Fintype (admissibleBlocks (X : Set (G → A)) (F * U)) := Fintype.ofFinite _
  let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
  let _ : Fintype A := Fintype.ofFinite A
  choose xOf hxOf using fun w : admissibleBlocks (X : Set (G → A)) (F * U) ↦ w.property
  -- Step: project `(F * U)`-blocks of `X` surjectively onto `F`-blocks of `Y` via `Φ`.
  let proj : admissibleBlocks (X : Set (G → A)) (F * U) →
      admissibleBlocks (Y : Set (G → B)) F :=
    fun w ↦ ⟨fun g ↦ (Φ ⟨xOf w, (hxOf w).1⟩).val g.val,
      ⟨(Φ ⟨xOf w, (hxOf w).1⟩).val, (Φ ⟨xOf w, (hxOf w).1⟩).property, rfl⟩⟩
  have hproj_surj : Surjective proj := by
    rintro ⟨v, y, hy, rfl⟩
    obtain ⟨x, hxΦ⟩ := hΦ.2 ⟨y, hy⟩
    let w : admissibleBlocks (X : Set (G → A)) (F * U) :=
      ⟨fun z ↦ x.val z.val, ⟨x.val, x.property, rfl⟩⟩
    refine ⟨w, Subtype.ext <| funext fun g ↦ ?_⟩
    change (Φ ⟨xOf w, (hxOf w).1⟩).val g.val = y g.val
    have hyΦ : (Φ x : G → B) g.val = y g.val := congrFun (congrArg Subtype.val hxΦ) g.val
    rw [hcode ⟨xOf w, (hxOf w).1⟩, ← hyΦ, hcode x]
    refine mulSlidingBlockCode_apply_congr f fun u hu ↦ ?_
    exact congrFun (hxOf w).2 ⟨g.val * u, Finset.mem_mul.mpr ⟨g.val, g.property, u, hu, rfl⟩⟩
  have h1 : Nat.card (admissibleBlocks (Y : Set (G → B)) F) ≤
      Nat.card (admissibleBlocks (X : Set (G → A)) (F * U)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective proj hproj_surj
  -- Step: split `(F * U)`-blocks of `X` into `F`-blocks and `A`-colorings of `(F * U) \ F`.
  let split : admissibleBlocks (X : Set (G → A)) (F * U) →
      admissibleBlocks (X : Set (G → A)) F × (↥((F * U) \ F) → A) :=
    fun w ↦ (⟨fun g ↦ (xOf w) g.val, ⟨xOf w, (hxOf w).1, rfl⟩⟩, fun d ↦ (xOf w) d.val)
  have hsplit_inj : Injective split := fun w₁ w₂ heq ↦ by
    apply Subtype.ext
    funext z
    have hF := congrFun (congrArg (fun p ↦ Subtype.val p.1) heq)
    have hD := congrFun (congrArg Prod.snd heq)
    rw [← congrFun (hxOf w₁).2 z, ← congrFun (hxOf w₂).2 z]
    by_cases hzF : z.val ∈ F
    · exact hF ⟨z.val, hzF⟩
    · exact hD ⟨z.val, Finset.mem_sdiff.mpr ⟨z.property, hzF⟩⟩
  have h2 : Nat.card (admissibleBlocks (X : Set (G → A)) (F * U)) ≤
      Nat.card (admissibleBlocks (X : Set (G → A)) F) *
        (Nat.card A) ^ ((F * U) \ F).card := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective split hsplit_inj).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
  exact h1.trans h2

/-- Along any right Følner sequence, factor maps over finite discrete alphabets cannot increase
topological entropy. -/
theorem MulSubshift.topEntropy_le_of_isFactorMap_of_isRightFoelnerSeq
    [Group G] [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y} (hΦ : X.IsFactorMap Y Φ)
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) : Y.topEntropy ≤ X.topEntropy := by
  classical
  rcases (Y : Set (G → B)).eq_empty_or_nonempty with hYe | hYne
  · rw [MulSubshift.coe_eq_empty.mp hYe, MulSubshift.topEntropy_bot]
    exact X.topEntropy_nonneg
  · have hXne : (X : Set (G → A)).Nonempty := by
      rcases hYne with ⟨y, hy⟩
      obtain ⟨x, _⟩ := hΦ.2 ⟨y, hy⟩
      exact ⟨x.val, x.property⟩
    have _ : Nonempty B := ⟨hYne.some 1⟩
    -- Step: represent `Φ` as a sliding-block code with finite window `U`.
    obtain ⟨U, f, hcode⟩ := (MulSubshift.isMorphism_iff_exists_mulSlidingBlockCode X Y Φ).mp hΦ.1
    -- Step: bound normalized log block counts at each Følner index `n` by the `U`-boundary sum.
    have hpt : ∀ n : ℕ,
        Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n))) / ((F n).card : ℝ) ≤
          Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) / ((F n).card : ℝ) +
            ((∑ u ∈ U, ((((F n).image (· * u)) ∆ F n).card : ℝ) / ((F n).card : ℝ)) *
              Real.log (Nat.card A)) := fun n ↦ by
      have _ : Nonempty (admissibleBlocks (Y : Set (G → B)) (F n)) :=
        (admissibleBlocks_nonempty_iff.mpr hYne).to_subtype
      have _ : Nonempty (admissibleBlocks (X : Set (G → A)) (F n)) :=
        (admissibleBlocks_nonempty_iff.mpr hXne).to_subtype
      have hAnz : (Nat.card A : ℝ) ≠ 0 := by
        have _ : Nonempty A := ⟨hXne.some 1⟩
        exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.nonempty n).card_pos
      have hcard := card_admissibleBlocks_factor_le hΦ U f hcode (F n)
      have hlog : Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n))) ≤
          Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) +
            (((F n * U) \ F n).card : ℝ) * Real.log (Nat.card A) := by
        have hpos₁ : (0 : ℝ) < Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)) :=
          Nat.cast_pos.mpr Nat.card_pos
        have hpos₂ : (0 : ℝ) < Nat.card (admissibleBlocks (X : Set (G → A)) (F n)) :=
          Nat.cast_pos.mpr Nat.card_pos
        have hle := Real.log_le_log hpos₁ (Nat.cast_le.mpr hcard)
        push_cast at hle
        rw [Real.log_mul hpos₂.ne' (pow_ne_zero _ hAnz), Real.log_pow] at hle
        exact hle
      have hsdiff : (((F n * U) \ F n).card : ℝ) ≤
          ∑ u ∈ U, ((((F n).image (· * u)) ∆ F n).card : ℝ) := by
        have hsub : (F n * U) \ F n ⊆ U.biUnion fun u ↦ ((F n).image (· * u)) ∆ F n := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzFU, hzF⟩
          rcases Finset.mem_mul.mp hzFU with ⟨g, hg, u, hu, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_symmDiff.mpr
            (.inl ⟨Finset.mem_image_of_mem _ hg, hzF⟩)⟩
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hdiv := div_le_div_of_nonneg_right hlog hFn_pos.le
      rw [add_div] at hdiv
      refine hdiv.trans (add_le_add le_rfl ?_)
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right hsdiff hFn_pos.le).trans_eq (Finset.sum_div _ _ _))
        (Real.log_natCast_nonneg _)
    -- Step: pass to the limit along the right Følner sequence `F`.
    have hF_foel : Tendsto (fun n ↦
        (∑ u ∈ U, ((((F n).image (· * u)) ∆ F n).card : ℝ) / ((F n).card : ℝ)) *
          Real.log (Nat.card A)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦
          ∑ u ∈ U, ((((F n).image (· * u)) ∆ F n).card : ℝ) / ((F n).card : ℝ))
          atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _u ∈ U, (0 : ℝ) := by simp
        rw [h0]
        refine Finset.induction_on U (by simp) fun u s hus ih ↦ ?_
        simp_rw [Finset.sum_insert hus]
        exact ((isRightFoelnerSeq_iff_finset.mp hF).2 u).add ih
      simpa using hsum.mul_const (Real.log (Nat.card A))
    exact le_of_tendsto_of_tendsto (Y.tendsto_topEntropy_of_isRightFoelnerSeq hF)
      (by simpa only [add_zero] using (X.tendsto_topEntropy_of_isRightFoelnerSeq hF).add hF_foel)
      (Eventually.of_forall hpt)

/-- Over a countable group admitting Følner sets, factor maps over finite discrete alphabets cannot
increase topological entropy. -/
theorem MulSubshift.topEntropy_le_of_isFactorMap
    [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y} (hΦ : X.IsFactorMap Y Φ) :
    Y.topEntropy ≤ X.topEntropy := by
  obtain ⟨F, hF⟩ := hasFoelnerSets_iff_exists_isRightFoelnerSeq.mp hG
  exact MulSubshift.topEntropy_le_of_isFactorMap_of_isRightFoelnerSeq hΦ hF

/-- Over a countable group admitting Følner sets, topological conjugacies over finite discrete
alphabets preserve topological entropy. -/
theorem MulSubshiftEquiv.topEntropy_eq
    [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} (e : MulSubshiftEquiv X Y) :
    X.topEntropy = Y.topEntropy :=
  le_antisymm (MulSubshift.topEntropy_le_of_isFactorMap hG e.symm.isFactorMap)
    (MulSubshift.topEntropy_le_of_isFactorMap hG e.isFactorMap)

/-- Over a countable group admitting Følner sets, an injective subshift morphism between subshifts
over finite discrete alphabets cannot decrease topological entropy. -/
theorem MulSubshift.topEntropy_le_of_injective_isMorphism
    [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} {Ψ : X → Y}
    (hΨ : X.IsMorphism Y Ψ) (hinj : Injective Ψ) :
    X.topEntropy ≤ Y.topEntropy := by
  let Φ : X → (G → B) := Subtype.val ∘ Ψ
  have hcont : Continuous Φ := continuous_subtypeVal.comp hΨ.1
  have hequiv : IsMulShiftEquivariant X Φ :=
    (MulSubshift.isMorphism_iff_continuous_and_isMulShiftEquivariant.mp hΨ).2
  let Z : MulSubshift B G := X.imageOfMorphism Φ hcont hequiv
  have hZle : Z ≤ Y := by
    rintro _ ⟨x, rfl⟩
    exact (Ψ x).property
  let equiv : X ≃ Z := Equiv.ofBijective (Set.rangeFactorization Φ)
    ⟨fun x₁ x₂ h ↦ hinj (Subtype.ext (show (Ψ x₁ : G → B) = (Ψ x₂ : G → B) from
      congrArg (Subtype.val : Z → G → B) h)), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  have he : MulSubshiftEquiv X Z :=
    MulSubshiftEquiv.ofEquiv equiv (hcont.subtype_mk _)
      ((hcont.subtype_mk _).continuous_symm_of_equiv_compact_to_t2)
      fun g x ↦ Subtype.ext (hequiv g x)
  rw [MulSubshiftEquiv.topEntropy_eq hG he]
  exact MulSubshift.topEntropy_mono hZle

/-- Over a countable group admitting Følner sets, if `Y` is nonempty then
`X.topEntropy ≤ (X.prod Y).topEntropy`. -/
theorem MulSubshift.topEntropy_le_prod_left
    [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    (X : MulSubshift A G) {Y : MulSubshift B G} (hY : (Y : Set (G → B)).Nonempty) :
    X.topEntropy ≤ (X.prod Y).topEntropy :=
  MulSubshift.topEntropy_le_of_isFactorMap hG (X.isFactorMap_prodFst hY)

/-- Over a countable group admitting Følner sets, if `X` is nonempty then
`Y.topEntropy ≤ (X.prod Y).topEntropy`. -/
theorem MulSubshift.topEntropy_le_prod_right
    [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} (hX : (X : Set (G → A)).Nonempty) (Y : MulSubshift B G) :
    Y.topEntropy ≤ (X.prod Y).topEntropy :=
  MulSubshift.topEntropy_le_of_isFactorMap hG (X.isFactorMap_prodSnd hX Y)

end EntropyBounds

end SymbolicDynamics.FullShift
