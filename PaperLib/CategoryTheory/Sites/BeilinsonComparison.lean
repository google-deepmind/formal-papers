/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Sites.DenseAtomic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# Beilinson's Lemma, the Comparison Lemma, and Dense Preorder Sheaf Equivalences

This module formalizes Beilinson's site-theoretic comparison criterion (Beilinson 2012, §2.1,
Proposition 1), derives Grothendieck's Comparison Lemma as a direct corollary, and applies
Beilinson's criterion to dense morphisms between forcing preorders. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Beilinson's covering-refinement condition (`CategoryTheory.Functor.HasBeilinsonProperty`)**:
   a functor `F : C ⥤ D` into a site `(D, K)` satisfies `F.HasBeilinsonProperty K` if for every
   `X : D` and every finite family `(f_i : X ⟶ F.obj (c_i))_{i : I}` of morphisms out of `X`,
   there exists a `K`-covering family `(g_j : F.obj (E_j) ⟶ X)_{j : ι}` such that each composite
   `g_j ≫ f_i` lies in the image of `F.map : (E_j ⟶ c_i) → (F.obj (E_j) ⟶ F.obj (c_i))`.
2. **Beilinson's Lemma**:
   taking `I = Empty` yields `F.IsCoverDense K`, and taking `I = Bool` (`𝟙 (F.obj U)` paired with
   `f : F.obj U ⟶ F.obj V`) yields `F.IsLocallyFull K`. Combined with `[F.Faithful]`,
   `mem_inducedTopology_iff_of_hasBeilinsonProperty` characterizes `F.inducedTopology K` via
   pushforward (`S ∈ F.inducedTopology K X ↔ S.functorPushforward F ∈ K (F.obj X)`), and
   `sheafInducedTopologyEquivOfHasBeilinsonProperty` /
   `sheafEquivInducedTopologyOfHasBeilinsonProperty` establish `Sheaf (F.inducedTopology K) A ≌
   Sheaf K A`.
3. **Comparison Lemma**:
   whenever `F : C ⥤ D` is full, faithful, and `K`-cover-dense, `F.HasBeilinsonProperty K` holds
   (`hasBeilinsonProperty_of_full_of_isCoverDense`), yielding `comparison_mem_inducedTopology_iff`
   and `sheafComparisonEquiv`.
4. **Dense morphisms of preorders and double-negation sheaves**:
   any monotone compatibility-reflecting map `i : P → Q` with dense range between preorders
   satisfies `hi.functor.HasBeilinsonProperty dense`, induces `dense` on `P`, and induces
   `Sheaf (dense : GrothendieckTopology P) A ≌ Sheaf (dense : GrothendieckTopology Q) A`.
5. **Concrete `[Nontrivial]` positive and sharpness witnesses**:
   Beilinson verification for `Functor.id`, plus a separating counterexample on `Fin 2` showing
   that omitting `F.IsCoverDense K` invalidates the Comparison Lemma.

## Main definitions

* `CategoryTheory.Functor.HasBeilinsonProperty`: Beilinson's finite-cospan covering-refinement
  property for `F : C ⥤ D` into a site `(D, K)`.
* `CategoryTheory.Functor.sheafInducedTopologyEquivOfHasBeilinsonProperty`,
  `CategoryTheory.Functor.sheafEquivInducedTopologyOfHasBeilinsonProperty`,
  `CategoryTheory.Functor.sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes`: Beilinson's
  sheaf equivalences between `Sheaf (F.inducedTopology K) A` and `Sheaf K A` (and `Type w`).
* `CategoryTheory.Functor.sheafComparisonEquiv`: Grothendieck's Comparison Lemma sheaf equivalence
  via Beilinson's property.
* `Monotone.sheafDenseEquivOfDenseMorphism`, `Monotone.sheafDenseEquivOfDenseMorphismTypes`:
  sheaf equivalence along a dense compatibility-reflecting monotone map of preorders.

## Main results

* `CategoryTheory.Functor.hasBeilinsonProperty_def`,
  `CategoryTheory.Functor.hasBeilinsonProperty_iff`,
  `CategoryTheory.Functor.HasBeilinsonProperty.of_arrows`: definitional characterizations and
  universe-polymorphic constructor for `HasBeilinsonProperty`.
* `CategoryTheory.Functor.HasBeilinsonProperty.isCoverDense`,
  `CategoryTheory.Functor.HasBeilinsonProperty.isLocallyFull`,
  `CategoryTheory.Functor.mem_inducedTopology_iff_of_hasBeilinsonProperty`: Beilinson's Lemma
  for cover-density, local fullness, and induced topologies.
* `CategoryTheory.Functor.hasBeilinsonProperty_of_full_of_isCoverDense`,
  `CategoryTheory.Functor.comparison_mem_inducedTopology_iff`: Comparison Lemma via
  `HasBeilinsonProperty`.
* `Monotone.hasBeilinsonProperty_dense`, `Monotone.inducedTopology_dense_eq_dense`,
  `Monotone.isDenseSubsite_dense`: dense-site comparison for forcing preorders.
* `CategoryTheory.Functor.hasBeilinsonProperty_id`,
  `CategoryTheory.GrothendieckTopology.not_equiv_sheaf_without_coverDense_finTwo`: positive
  identity witness and `[Nontrivial]` sharpness witness on `Fin 2` showing cover-density cannot
  be omitted.

## Implementation notes

* All general definitions and theorems are universe-polymorphic over `C : Type u₁`,
  `D : Type u₂`, and `A : Type w`, with `HasBeilinsonProperty.of_arrows` absorbing families
  indexed in any universe `w` into `Type (max u₁ v₂)`.
* Blanket `@[expose] public section` is avoided; only the public `def`s whose bodies downstream
  callers unfold are tagged `@[expose]`, keeping all theorem proofs encapsulated.

## References

* A. Beilinson, *p-adic periods and derived de Rham cohomology*, J. Amer. Math. Soc. 25 (2012),
  §2.1, Proposition 1.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*, Lecture Notes in Mathematics 269, Springer, 1972, Exposé III, §4,
  doi:10.1007/BFb0081551, Zbl 0234.00007.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press, 2002, Section C2.2.
* S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Springer-Verlag, 1992, Chapter III and Appendix, §4.
* Michel Viana Smykalla, Hugo Luiz Mariano, *Relating forcing relations*, arXiv:2605.26896
  (2026) (source licensed under CC BY 4.0).

## Tags

Beilinson lemma, comparison lemma, Grothendieck topology, dense subsite, induced topology,
forcing preorder, sheaf equivalence
-/

public section

universe w' w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category Opposite Limits

/-! ### 1. Beilinson's condition and Beilinson's Lemma -/

namespace Functor

section Beilinson

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Beilinson's finite-cospan covering-refinement property for a functor `F : C ⥤ D` into a site
`(D, K)`: every finite family `(f_i : X ⟶ F(c_i))_{i : I}` in `D` is covered in `K X` by a family
`(g_j : F(E_j) ⟶ X)_{j : ι}` whose composites `g_j ≫ f_i` all lie in the image of `F`. -/
@[expose] def HasBeilinsonProperty (F : C ⥤ D) (K : GrothendieckTopology D) : Prop :=
  ∀ (X : D) {I : Type} [Finite I] (c : I → C) (f : ∀ i : I, X ⟶ F.obj (c i)),
    ∃ (ι : Type (max u₁ v₂)) (E : ι → C) (g : ∀ j : ι, F.obj (E j) ⟶ X),
      (∀ (i : I) (j : ι), ∃ h : E j ⟶ c i, F.map h = g j ≫ f i) ∧
        Sieve.ofArrows (fun j ↦ F.obj (E j)) g ∈ K X

/-- Definitional expansion of `Functor.HasBeilinsonProperty`. -/
theorem hasBeilinsonProperty_def (F : C ⥤ D) (K : GrothendieckTopology D) :
    F.HasBeilinsonProperty K =
      (∀ (X : D) {I : Type} [Finite I] (c : I → C) (f : ∀ i : I, X ⟶ F.obj (c i)),
        ∃ (ι : Type (max u₁ v₂)) (E : ι → C) (g : ∀ j : ι, F.obj (E j) ⟶ X),
          (∀ (i : I) (j : ι), ∃ h : E j ⟶ c i, F.map h = g j ≫ f i) ∧
            Sieve.ofArrows (fun j ↦ F.obj (E j)) g ∈ K X) :=
  rfl

/-- Unpacking equivalence for `Functor.HasBeilinsonProperty`. -/
@[grind =]
theorem hasBeilinsonProperty_iff (F : C ⥤ D) (K : GrothendieckTopology D) :
    F.HasBeilinsonProperty K ↔
      ∀ (X : D) {I : Type} [Finite I] (c : I → C) (f : ∀ i : I, X ⟶ F.obj (c i)),
        ∃ (ι : Type (max u₁ v₂)) (E : ι → C) (g : ∀ j : ι, F.obj (E j) ⟶ X),
          (∀ (i : I) (j : ι), ∃ h : E j ⟶ c i, F.map h = g j ≫ f i) ∧
            Sieve.ofArrows (fun j ↦ F.obj (E j)) g ∈ K X :=
  Iff.rfl

/-- Universe-polymorphic constructor for `Functor.HasBeilinsonProperty` accepting covering families
indexed in any universe `ι : Type w`. -/
theorem HasBeilinsonProperty.of_arrows {F : C ⥤ D} {K : GrothendieckTopology D}
    (H : ∀ (X : D) {I : Type} [Finite I] (c : I → C) (f : ∀ i : I, X ⟶ F.obj (c i)),
      ∃ (ι : Type w) (E : ι → C) (g : ∀ j : ι, F.obj (E j) ⟶ X),
        (∀ (i : I) (j : ι), ∃ h : E j ⟶ c i, F.map h = g j ≫ f i) ∧
          Sieve.ofArrows (fun j ↦ F.obj (E j)) g ∈ K X) :
    F.HasBeilinsonProperty K := by
  intro X I _ c f
  obtain ⟨ι, E, g, hmap, hcov⟩ := H X c f
  let ι' := {p : (E : C) × (F.obj E ⟶ X) // ∀ i : I, ∃ h : p.1 ⟶ c i, F.map h = p.2 ≫ f i}
  refine ⟨ι', fun p ↦ p.val.1, fun p ↦ p.val.2, fun i p ↦ p.property i, ?_⟩
  refine K.superset_covering ?_ hcov
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro Y u ⟨j⟩
  let p : ι' := ⟨⟨E j, g j⟩, fun i ↦ hmap i j⟩
  exact Sieve.ofArrows_mk (fun q : ι' ↦ F.obj q.val.1) (fun q : ι' ↦ q.val.2) p

/-- Every functor satisfying `F.HasBeilinsonProperty K` is `K`-cover-dense (`F.IsCoverDense K`),
obtained from the empty finite family (`I = Empty`). -/
theorem HasBeilinsonProperty.isCoverDense (F : C ⥤ D) (K : GrothendieckTopology D)
    (hB : F.HasBeilinsonProperty K) : F.IsCoverDense K where
  is_cover X := by
    obtain ⟨ι, E, g, _, hcov⟩ := hB X (I := Empty) Empty.elim (fun e ↦ Empty.elim e)
    refine K.superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y _ ⟨j⟩
    exact Presieve.in_coverByImage F (g j)

/-- Every functor satisfying `F.HasBeilinsonProperty K` is `K`-locally full (`F.IsLocallyFull K`),
obtained from the two-element family `{𝟙 (F.obj U), f}` (`I = Bool`). -/
theorem HasBeilinsonProperty.isLocallyFull (F : C ⥤ D) (K : GrothendieckTopology D)
    (hB : F.HasBeilinsonProperty K) : F.IsLocallyFull K where
  functorPushforward_imageSieve_mem {U V} f := by
    let c : Bool → C := fun b ↦ cond b U V
    let fs : ∀ b : Bool, F.obj U ⟶ F.obj (c b) := fun b ↦ match b with
      | true => 𝟙 (F.obj U)
      | false => f
    obtain ⟨ι, E, g, hmap, hcov⟩ := hB (F.obj U) c fs
    refine K.superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y _ ⟨j⟩
    obtain ⟨hU, hhU⟩ := hmap true j
    obtain ⟨hV, hhV⟩ := hmap false j
    have hUg : F.map hU = g j := hhU.trans (Category.comp_id (g j))
    have him : F.imageSieve f hU := ⟨hV, by rw [hUg]; exact hhV⟩
    exact ⟨E j, hU, 𝟙 (F.obj (E j)), him, by simp [hUg]⟩

/-- **Beilinson's Lemma (Induced Topology Characterization)**: if `F : C ⥤ D` is faithful and
satisfies `F.HasBeilinsonProperty K`, then a sieve `S : Sieve X` belongs to `F.inducedTopology K X`
if and only if `S.functorPushforward F ∈ K (F.obj X)`. -/
theorem mem_inducedTopology_iff_of_hasBeilinsonProperty (F : C ⥤ D) (K : GrothendieckTopology D)
    [F.Faithful] (hB : F.HasBeilinsonProperty K) {X : C} (S : Sieve X) :
    S ∈ F.inducedTopology K X ↔ S.functorPushforward F ∈ K (F.obj X) := by
  have : F.IsCoverDense K := hB.isCoverDense F K
  have : F.IsLocallyFull K := hB.isLocallyFull F K
  exact F.mem_inducedTopology_iff_of_isCoverDense K S

/-- **Beilinson's Lemma (Sheaf Equivalence, Pushforward Form)**: if `F : C ⥤ D` is faithful and
satisfies `F.HasBeilinsonProperty K`, and `A` has the requisite small limits, then
`Sheaf (F.inducedTopology K) A ≌ Sheaf K A`. -/
@[expose] noncomputable def sheafInducedTopologyEquivOfHasBeilinsonProperty (F : C ⥤ D)
    (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] :
    Sheaf (F.inducedTopology K) A ≌ Sheaf K A :=
  let _ : F.IsCoverDense K := hB.isCoverDense F K
  let _ : F.IsLocallyFull K := hB.isLocallyFull F K
  F.sheafInducedTopologyEquivOfIsCoverDense K A

/-- Underlying presheaf of the inverse functor of
`sheafInducedTopologyEquivOfHasBeilinsonProperty`. -/
@[simp]
theorem sheafInducedTopologyEquivOfHasBeilinsonProperty_inverse_obj_obj (F : C ⥤ D)
    (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] (G : Sheaf K A) :
    ((sheafInducedTopologyEquivOfHasBeilinsonProperty F K hB A).inverse.obj G).obj =
      F.op ⋙ G.obj :=
  rfl

/-- **Beilinson's Lemma (Sheaf Equivalence, Restriction Functor Form)**: under the hypotheses of
Beilinson's Lemma, precomposition with `F` yields `Sheaf K A ≌ Sheaf (F.inducedTopology K) A`. -/
@[expose] noncomputable def sheafEquivInducedTopologyOfHasBeilinsonProperty (F : C ⥤ D)
    (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] :
    Sheaf K A ≌ Sheaf (F.inducedTopology K) A :=
  (sheafInducedTopologyEquivOfHasBeilinsonProperty F K hB A).symm

/-- Underlying presheaf of the forward functor of
`sheafEquivInducedTopologyOfHasBeilinsonProperty`. -/
@[simp]
theorem sheafEquivInducedTopologyOfHasBeilinsonProperty_functor_obj_obj (F : C ⥤ D)
    (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] (G : Sheaf K A) :
    ((sheafEquivInducedTopologyOfHasBeilinsonProperty F K hB A).functor.obj G).obj =
      F.op ⋙ G.obj :=
  rfl

/-- Specialization of Beilinson's Lemma to `Type w`-valued sheaves over small categories `C` and `D`
when `UnivLE.{max u₁ u₂, w}` holds (in particular for `Type u` when `C, D : Type u`). -/
@[expose] noncomputable def sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes
    {C : Type u₁} [SmallCategory C] {D : Type u₂} [SmallCategory D]
    (F : C ⥤ D) (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    [UnivLE.{max u₁ u₂, w}] :
    Sheaf K (Type w) ≌ Sheaf (F.inducedTopology K) (Type w) :=
  sheafEquivInducedTopologyOfHasBeilinsonProperty F K hB (Type w)

/-- Underlying presheaf of the forward functor of
`sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes`. -/
@[simp]
theorem sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes_functor_obj_obj
    {C : Type u₁} [SmallCategory C] {D : Type u₂} [SmallCategory D]
    (F : C ⥤ D) (K : GrothendieckTopology D) [F.Faithful] (hB : F.HasBeilinsonProperty K)
    [UnivLE.{max u₁ u₂, w}] (G : Sheaf K (Type w)) :
    ((sheafEquivInducedTopologyOfHasBeilinsonPropertyTypes F K hB).functor.obj G).obj =
      F.op ⋙ G.obj :=
  rfl

end Beilinson

/-! ### 2. The Comparison Lemma via Beilinson's Lemma -/

section Comparison

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Every full, `K`-cover-dense functor `F : C ⥤ D` satisfies `F.HasBeilinsonProperty K`. -/
theorem hasBeilinsonProperty_of_full_of_isCoverDense (F : C ⥤ D) (K : GrothendieckTopology D)
    [F.Full] [F.IsCoverDense K] : F.HasBeilinsonProperty K := by
  refine HasBeilinsonProperty.of_arrows.{max u₁ v₂} fun X I _ c f ↦ ?_
  let ι := (E : C) × (F.obj E ⟶ X)
  refine ⟨ι, fun p ↦ p.1, fun p ↦ p.2, fun i p ↦ ⟨F.preimage (p.2 ≫ f i), F.map_preimage _⟩, ?_⟩
  refine K.superset_covering ?_ (F.is_cover_of_isCoverDense K X)
  rintro Y u ⟨E, lift, map, rfl⟩
  exact ⟨F.obj E, lift, map, Presieve.ofArrows.mk (⟨E, map⟩ : ι), rfl⟩

/-- **Comparison Lemma (Induced Topology)**: for a full, faithful, `K`-cover-dense functor
`F : C ⥤ D`, `S ∈ F.inducedTopology K X ↔ S.functorPushforward F ∈ K (F.obj X)`. -/
theorem comparison_mem_inducedTopology_iff (F : C ⥤ D) (K : GrothendieckTopology D)
    [F.Full] [F.Faithful] [F.IsCoverDense K] {X : C} (S : Sieve X) :
    S ∈ F.inducedTopology K X ↔ S.functorPushforward F ∈ K (F.obj X) :=
  mem_inducedTopology_iff_of_hasBeilinsonProperty F K
    (hasBeilinsonProperty_of_full_of_isCoverDense F K) S

/-- **Comparison Lemma (Sheaf Equivalence)**: if `F : C ⥤ D` is full, faithful, and
`K`-cover-dense, and `A` has the requisite small limits, then
`Sheaf (F.inducedTopology K) A ≌ Sheaf K A`. -/
@[expose] noncomputable def sheafComparisonEquiv (F : C ⥤ D) (K : GrothendieckTopology D)
    [F.Full] [F.Faithful] [F.IsCoverDense K]
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] :
    Sheaf (F.inducedTopology K) A ≌ Sheaf K A :=
  sheafInducedTopologyEquivOfHasBeilinsonProperty F K
    (hasBeilinsonProperty_of_full_of_isCoverDense F K) A

/-- Underlying presheaf of the inverse functor of `sheafComparisonEquiv`. -/
@[simp]
theorem sheafComparisonEquiv_inverse_obj_obj (F : C ⥤ D) (K : GrothendieckTopology D)
    [F.Full] [F.Faithful] [F.IsCoverDense K]
    (A : Type w) [Category.{w'} A]
    [∀ X : Dᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X F.op) A] (G : Sheaf K A) :
    ((sheafComparisonEquiv F K A).inverse.obj G).obj = F.op ⋙ G.obj :=
  rfl

end Comparison

end Functor

end CategoryTheory

/-! ### 3. Dense morphisms between forcing preorders and double-negation sheaves -/

namespace Monotone

open CategoryTheory Opposite Limits

section PreorderDenseMorphism

variable {P : Type u₁} {Q : Type u₂} [Preorder P] [Preorder Q]

private lemma exists_common_le_of_finite {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q)
    {b : Q} {n : ℕ} (c : Fin n → P) (hb : ∀ k : Fin n, b ≤ i (c k)) {q : Q} (hqb : q ≤ b) :
    ∃ e : P, i e ≤ q ∧ ∀ k : Fin n, e ≤ c k := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := hdense q
    exact ⟨e, he, fun k ↦ k.elim0⟩
  | succ m ih =>
    obtain ⟨e₀, he₀q, he₀c⟩ :=
      ih (fun k ↦ c k.castSucc) (fun k ↦ hb k.castSucc)
    have hcompat : ∃ r : Q, r ≤ i e₀ ∧ r ≤ i (c (Fin.last m)) :=
      ⟨i e₀, le_rfl, he₀q.trans (hqb.trans (hb (Fin.last m)))⟩
    obtain ⟨e, hee₀, helast⟩ := hrefl hcompat
    refine ⟨e, (hi hee₀).trans he₀q, fun k ↦ Fin.lastCases helast (fun j ↦ hee₀.trans (he₀c j)) k⟩

/-- Any monotone map `i : P → Q` between preorders that reflects compatibility and has dense range
satisfies `hi.functor.HasBeilinsonProperty GrothendieckTopology.dense`. -/
theorem hasBeilinsonProperty_dense {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q) :
    hi.functor.HasBeilinsonProperty (GrothendieckTopology.dense : GrothendieckTopology Q) := by
  refine Functor.HasBeilinsonProperty.of_arrows.{u₁} fun b I _ c f ↦ ?_
  let eSet := {e : P // i e ≤ b ∧ ∀ k : I, e ≤ c k}
  refine ⟨eSet, fun e ↦ e.val, fun e ↦ homOfLE e.property.1, fun k e ↦ ⟨homOfLE
      (e.property.2 k), rfl⟩, ?_⟩
  rw [GrothendieckTopology.dense_covering]
  intro q hqb
  have hex : ∃ e₀ : P, i e₀ ≤ q ∧ ∀ k : I, e₀ ≤ c k := by
    classical
    obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin I
    have hb_fin : ∀ k : Fin n, b ≤ i (c (eqv.symm k)) := fun k ↦ (f (eqv.symm k)).le
    obtain ⟨e, heq, hec⟩ :=
      exists_common_le_of_finite hi hrefl hdense (fun k ↦ c (eqv.symm k)) hb_fin hqb.le
    exact ⟨e, heq, fun k ↦ by simpa using hec (eqv k)⟩
  obtain ⟨e₀, he₀q, he₀c⟩ := hex
  let e : eSet := ⟨e₀, he₀q.trans hqb.le, he₀c⟩
  refine ⟨i e.val, homOfLE he₀q, ?_⟩
  exact Sieve.ofArrows_mk (fun x : eSet ↦ hi.functor.obj x.val)
      (fun x : eSet ↦ homOfLE x.property.1) e

/-- Under a dense compatibility-reflecting monotone map `i : P → Q`, the topology induced on `P`
from `GrothendieckTopology.dense` on `Q` coincides with `GrothendieckTopology.dense` on `P`. -/
theorem inducedTopology_dense_eq_dense {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q) :
    hi.functor.inducedTopology (GrothendieckTopology.dense : GrothendieckTopology Q) =
      (GrothendieckTopology.dense : GrothendieckTopology P) := by
  have : hi.functor.Faithful := inferInstance
  ext p S
  rw [Functor.mem_inducedTopology_iff_of_hasBeilinsonProperty hi.functor _
    (hi.hasBeilinsonProperty_dense hrefl hdense),
    GrothendieckTopology.dense_covering, GrothendieckTopology.dense_covering]
  constructor
  · intro hS q hqp
    obtain ⟨b', hb', W, h, g, hSh, _⟩ := hS (homOfLE (hi hqp.le))
    have hcompat : ∃ c : Q, c ≤ i W ∧ c ≤ i q := ⟨b', g.le, hb'.le⟩
    obtain ⟨v, hvW, hvq⟩ := hrefl hcompat
    have hvS : S (homOfLE (hvq.trans hqp.le)) := by
      have heq : homOfLE hvW ≫ h = homOfLE (hvq.trans hqp.le) := rfl
      rw [← heq]
      exact S.downward_closed hSh (homOfLE hvW)
    exact ⟨v, homOfLE hvq, hvS⟩
  · intro hS b hbp
    obtain ⟨a, ha⟩ := hdense b
    have hcompat : ∃ q : Q, q ≤ i a ∧ q ≤ i p := ⟨i a, le_rfl, ha.trans hbp.le⟩
    obtain ⟨c, hca, hcp⟩ := hrefl hcompat
    obtain ⟨d, hdc, hSd⟩ := hS (homOfLE hcp)
    refine ⟨i d, homOfLE ((hi (hdc.le.trans hca)).trans ha), ?_⟩
    exact ⟨d, homOfLE (hdc.le.trans hcp), 𝟙 (i d), hSd, rfl⟩

/-- Under a dense compatibility-reflecting monotone map `i : P → Q`, `hi.functor` exhibits
`(P, dense)` as a dense subsite of `(Q, dense)`. -/
lemma isDenseSubsite_dense {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q) :
    hi.functor.IsDenseSubsite
      (GrothendieckTopology.dense : GrothendieckTopology P)
      (GrothendieckTopology.dense : GrothendieckTopology Q) :=
  have hB := hi.hasBeilinsonProperty_dense hrefl hdense
  { isCoverDense' := hB.isCoverDense hi.functor _
    isLocallyFull' := hB.isLocallyFull hi.functor _
    isLocallyFaithful' := inferInstance
    functorPushforward_mem_iff := by
      intro p S
      rw [← Functor.mem_inducedTopology_iff_of_hasBeilinsonProperty hi.functor _ hB,
        hi.inducedTopology_dense_eq_dense hrefl hdense] }

/-- **Sheaf Equivalence Along a Dense Preorder Morphism**: if `i : P → Q` is monotone, reflects
compatibility, and has dense range, then `Sheaf (dense : GrothendieckTopology P) A ≌
Sheaf (dense : GrothendieckTopology Q) A` for every category `A` with the requisite limits. -/
@[expose] noncomputable def sheafDenseEquivOfDenseMorphism {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q)
    (A : Type w) [Category.{w'} A]
    [∀ X : Qᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X hi.functor.op) A] :
    Sheaf (GrothendieckTopology.dense : GrothendieckTopology P) A ≌
      Sheaf (GrothendieckTopology.dense : GrothendieckTopology Q) A :=
  let _ : hi.functor.IsDenseSubsite GrothendieckTopology.dense GrothendieckTopology.dense :=
    hi.isDenseSubsite_dense hrefl hdense
  Functor.IsDenseSubsite.sheafEquiv
    (GrothendieckTopology.dense : GrothendieckTopology P)
    (GrothendieckTopology.dense : GrothendieckTopology Q)
    hi.functor A

/-- Underlying presheaf of the inverse functor of `Monotone.sheafDenseEquivOfDenseMorphism`. -/
@[simp]
theorem sheafDenseEquivOfDenseMorphism_inverse_obj_obj {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q)
    (A : Type w) [Category.{w'} A]
    [∀ X : Qᵒᵖ, Limits.HasLimitsOfShape (StructuredArrow X hi.functor.op) A]
    (G : Sheaf (GrothendieckTopology.dense : GrothendieckTopology Q) A) :
    ((sheafDenseEquivOfDenseMorphism hi hrefl hdense A).inverse.obj G).obj =
      hi.functor.op ⋙ G.obj :=
  rfl

/-- Specialization of `Monotone.sheafDenseEquivOfDenseMorphism` to `Type w`-valued sheaves when
`UnivLE.{max u₁ u₂, w}` holds (in particular for `Type u` when `P, Q : Type u`). -/
@[expose] noncomputable def sheafDenseEquivOfDenseMorphismTypes {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q) [UnivLE.{max u₁ u₂, w}] :
    Sheaf (GrothendieckTopology.dense : GrothendieckTopology P) (Type w) ≌
      Sheaf (GrothendieckTopology.dense : GrothendieckTopology Q) (Type w) :=
  hi.sheafDenseEquivOfDenseMorphism hrefl hdense (Type w)

/-- Underlying presheaf of the inverse functor of
`Monotone.sheafDenseEquivOfDenseMorphismTypes`. -/
@[simp]
theorem sheafDenseEquivOfDenseMorphismTypes_inverse_obj_obj {i : P → Q} (hi : Monotone i)
    (hrefl : ∀ ⦃p₁ p₂ : P⦄, (∃ q : Q, q ≤ i p₁ ∧ q ≤ i p₂) → ∃ r : P, r ≤ p₁ ∧ r ≤ p₂)
    (hdense : ∀ q : Q, ∃ p : P, i p ≤ q) [UnivLE.{max u₁ u₂, w}]
    (G : Sheaf (GrothendieckTopology.dense : GrothendieckTopology Q) (Type w)) :
    ((sheafDenseEquivOfDenseMorphismTypes hi hrefl hdense).inverse.obj G).obj =
      hi.functor.op ⋙ G.obj :=
  rfl

end PreorderDenseMorphism

end Monotone

/-! ### 4. Concrete `[Nontrivial]` witnesses and sharpness separation -/

namespace CategoryTheory

open Opposite

namespace Functor

/-- Positive witness: the identity functor `𝟭 C` on any site `(C, K)` satisfies
`HasBeilinsonProperty`. -/
theorem hasBeilinsonProperty_id (C : Type u₁) [Category.{v₁} C] (K : GrothendieckTopology C) :
    (𝟭 C).HasBeilinsonProperty K := by
  refine HasBeilinsonProperty.of_arrows.{u₁} fun X I _ c f ↦ ?_
  refine ⟨PUnit, fun _ ↦ X, fun _ ↦ 𝟙 X, fun i _ ↦ ⟨f i, by simp⟩, ?_⟩
  refine K.superset_covering ?_ (K.top_mem X)
  intro Y g _
  have hmk : Sieve.ofArrows (fun _ : PUnit ↦ X) (fun _ ↦ 𝟙 X) (𝟙 X) :=
    Sieve.ofArrows_mk (fun _ : PUnit ↦ X) (fun _ ↦ 𝟙 X) PUnit.unit
  simpa using Sieve.downward_closed _ hmk g

end Functor

namespace GrothendieckTopology

private abbrev constZeroFinOneToFinTwo : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (0 : Fin 2)

private lemma not_isCoverDense_constZero_bot :
    ¬ constZeroFinOneToFinTwo.IsCoverDense (⊥ : GrothendieckTopology (Fin 2)) := by
  intro hcd
  have hcov := bot_covering.1 (hcd.is_cover (1 : Fin 2))
  have hmem : (Sieve.coverByImage constZeroFinOneToFinTwo (1 : Fin 2)) (𝟙 (1 : Fin 2)) :=
    hcov.symm ▸ Sieve.top_apply _
  obtain ⟨⟨_, l, m, _⟩⟩ := hmem
  exact Fin.zero_ne_one (le_antisymm m.le l.le)

private lemma inducedTopology_constZero_bot :
    constZeroFinOneToFinTwo.inducedTopology (⊥ : GrothendieckTopology (Fin 2)) = ⊥ := by
  refine le_bot_iff.mp fun X S hS ↦ ?_
  let P_const : (Fin 2)ᵒᵖ ⥤ Type 0 := (Functor.const (Fin 2)ᵒᵖ).obj Bool
  have hcomp := Functor.op_comp_isSheaf_of_types constZeroFinOneToFinTwo
    (constZeroFinOneToFinTwo.inducedTopology ⊥) ⊥ ⟨P_const, Presheaf.isSheaf_bot _⟩
  have hsep := (hcomp S hS).isSeparatedFor
  by_contra hne
  have hSbot : S = ⊥ := by
    ext Y f
    constructor
    · intro hf
      have hYX : Y = X := Subsingleton.elim Y X
      subst hYX
      exact False.elim (hne (Sieve.id_mem_iff_eq_top.mp (by
        simpa [Subsingleton.elim f (𝟙 Y)] using hf)))
    · exact False.elim
  subst hSbot
  have hfeq : (true : Bool) = false := hsep.ext fun _ _ hf ↦ False.elim hf
  exact Bool.false_ne_true hfeq.symm

private def finTwoSubterminalObj (a b : Type 0) (X : (Fin 2)ᵒᵖ) : Type 0 :=
  if X.unop = 0 then a else b

private def finTwoSubterminalMap (a b : Type 0) (hab : b → a) {X Y : (Fin 2)ᵒᵖ} (f : X ⟶ Y) :
    finTwoSubterminalObj a b X ⟶ finTwoSubterminalObj a b Y :=
  ConcreteCategory.ofHom
    { toFun := fun x ↦ by
        dsimp [finTwoSubterminalObj] at x ⊢
        by_cases hX : X.unop = 0 <;> by_cases hY : Y.unop = 0
        · simpa [hX, hY] using x
        · exact False.elim (hY (nonpos_iff_eq_zero.mp (hX ▸ f.unop.le)))
        · simpa [hX, hY] using hab (by simpa [hX] using x)
        · simpa [hX, hY] using x }

private def finTwoSubterminalSheaf (a b : Type 0) [Subsingleton a] [Subsingleton b] (hab : b → a) :
    Sheaf (⊥ : GrothendieckTopology (Fin 2)) (Type 0) :=
  have hsubX : ∀ X : (Fin 2)ᵒᵖ, Subsingleton (finTwoSubterminalObj a b X) := fun X ↦ by
    dsimp [finTwoSubterminalObj]
    split_ifs <;> infer_instance
  ⟨{ obj := finTwoSubterminalObj a b
     map := fun {X Y} f ↦ finTwoSubterminalMap a b hab f
     map_id := fun X ↦ by
       ext x
       exact @Subsingleton.elim _ (hsubX X) _ _
     map_comp := fun {X Y Z} f g ↦ by
       ext x
       exact @Subsingleton.elim _ (hsubX Z) _ _ },
   Presheaf.isSheaf_bot _⟩

private def IsSubterminalSheaf {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (U : Sheaf J (Type 0)) : Prop :=
  ∀ V : Sheaf J (Type 0), Subsingleton (V ⟶ U)

private lemma isSubterminalSheaf_finTwo {a b : Type 0} [Subsingleton a] [Subsingleton b]
    (hab : b → a) : IsSubterminalSheaf (⊥ : GrothendieckTopology (Fin 2))
      (finTwoSubterminalSheaf a b hab) := by
  intro V
  exact ⟨fun α β ↦ by
    ext X v
    have hX : Subsingleton ((finTwoSubterminalSheaf a b hab).obj.obj X) := by
      dsimp [finTwoSubterminalSheaf, finTwoSubterminalObj]
      split_ifs <;> infer_instance
    exact @Subsingleton.elim _ hX _ _⟩

private lemma subsingleton_eval_zero_of_isSubterminal_finOne
    (U : Sheaf (constZeroFinOneToFinTwo.inducedTopology ⊥) (Type 0))
    (hU : IsSubterminalSheaf _ U) :
    Subsingleton (U.obj.obj (op 0)) := by
  constructor
  intro x y
  let T : Sheaf (constZeroFinOneToFinTwo.inducedTopology ⊥) (Type 0) :=
    ⟨(Functor.const (Fin 1)ᵒᵖ).obj PUnit, by
      rw [inducedTopology_constZero_bot]
      exact Presheaf.isSheaf_bot _⟩
  let mkHom (z : U.obj.obj (op 0)) : T ⟶ U :=
    ⟨{ app := fun X ↦ ConcreteCategory.ofHom
           { toFun := fun _ ↦ by
               have hX : X = op 0 := Subsingleton.elim _ _
               exact hX ▸ z },
       naturality := fun {X Y} f ↦ by
         ext _
         have hX : X = op 0 := Subsingleton.elim _ _
         have hY : Y = op 0 := Subsingleton.elim _ _
         subst hX hY
         simp [Subsingleton.elim f (𝟙 (op (0 : Fin 1)))] }⟩
  simpa [mkHom] using congrArg (fun α : T ⟶ U ↦ α.hom.app (op 0) PUnit.unit)
    ((hU T).elim (mkHom x) (mkHom y))

private def finOneSubsingletonNatTrans
    {A B : (Fin 1)ᵒᵖ ⥤ Type 0} [Subsingleton (B.obj (op 0))]
    (φ : A.obj (op 0) → B.obj (op 0)) : A ⟶ B where
  app X := ConcreteCategory.ofHom
    { toFun := fun x ↦ by
        have hX : X = op 0 := Subsingleton.elim _ _
        subst hX
        exact φ x }
  naturality {X Y} _ := by
    ext x
    have hX : X = op 0 := Subsingleton.elim _ _
    have hY : Y = op 0 := Subsingleton.elim _ _
    subst hX hY
    exact Subsingleton.elim _ _

private lemma finOne_iso_of_subsingleton_equiv
    {A B : Sheaf (constZeroFinOneToFinTwo.inducedTopology ⊥) (Type 0)}
    [Subsingleton (A.obj.obj (op 0))] [Subsingleton (B.obj.obj (op 0))]
    (heq : A.obj.obj (op 0) ≃ B.obj.obj (op 0)) :
    Nonempty (A ≅ B) :=
  ⟨{ hom := ⟨finOneSubsingletonNatTrans heq⟩
     inv := ⟨finOneSubsingletonNatTrans heq.symm⟩
     hom_inv_id := by
       ext X x
       have hX : X = op 0 := Subsingleton.elim _ _
       subst hX
       simp [finOneSubsingletonNatTrans]
     inv_hom_id := by
       ext X y
       have hX : X = op 0 := Subsingleton.elim _ _
       subst hX
       simp [finOneSubsingletonNatTrans] }⟩

private lemma finOne_iso_of_pair_same_inhabitation
    {A B : Sheaf (constZeroFinOneToFinTwo.inducedTopology ⊥) (Type 0)}
    (hA : Subsingleton (A.obj.obj (op 0))) (hB : Subsingleton (B.obj.obj (op 0)))
    (hsame : (Nonempty (A.obj.obj (op 0)) ∧ Nonempty (B.obj.obj (op 0))) ∨
      (IsEmpty (A.obj.obj (op 0)) ∧ IsEmpty (B.obj.obj (op 0)))) :
    Nonempty (A ≅ B) := by
  rcases hsame with ⟨⟨a⟩, ⟨b⟩⟩ | ⟨_, _⟩
  · exact finOne_iso_of_subsingleton_equiv
      ⟨fun _ ↦ b, fun _ ↦ a, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · exact finOne_iso_of_subsingleton_equiv
      ((Equiv.equivEmpty (A.obj.obj (op 0))).trans (Equiv.equivEmpty (B.obj.obj (op 0))).symm)

private lemma exists_iso_of_three_subterminal_finOne
    {U₀ U₁ U₂ : Sheaf (constZeroFinOneToFinTwo.inducedTopology ⊥) (Type 0)}
    (h₀ : IsSubterminalSheaf _ U₀) (h₁ : IsSubterminalSheaf _ U₁)
    (h₂ : IsSubterminalSheaf _ U₂) :
    Nonempty (U₀ ≅ U₁) ∨ Nonempty (U₀ ≅ U₂) ∨ Nonempty (U₁ ≅ U₂) := by
  have hs₀ := subsingleton_eval_zero_of_isSubterminal_finOne U₀ h₀
  have hs₁ := subsingleton_eval_zero_of_isSubterminal_finOne U₁ h₁
  have hs₂ := subsingleton_eval_zero_of_isSubterminal_finOne U₂ h₂
  by_cases hn₀ : Nonempty (U₀.obj.obj (op 0)) <;>
    by_cases hn₁ : Nonempty (U₁.obj.obj (op 0)) <;>
    by_cases hn₂ : Nonempty (U₂.obj.obj (op 0))
  · exact .inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₁ (.inl ⟨hn₀, hn₁⟩))
  · exact .inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₁ (.inl ⟨hn₀, hn₁⟩))
  · exact .inr (.inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₂ (.inl ⟨hn₀, hn₂⟩)))
  · exact .inr (.inr (finOne_iso_of_pair_same_inhabitation hs₁ hs₂
      (.inr ⟨not_nonempty_iff.mp hn₁, not_nonempty_iff.mp hn₂⟩)))
  · exact .inr (.inr (finOne_iso_of_pair_same_inhabitation hs₁ hs₂ (.inl ⟨hn₁, hn₂⟩)))
  · exact .inr (.inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₂
      (.inr ⟨not_nonempty_iff.mp hn₀, not_nonempty_iff.mp hn₂⟩)))
  · exact .inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₁
      (.inr ⟨not_nonempty_iff.mp hn₀, not_nonempty_iff.mp hn₁⟩))
  · exact .inl (finOne_iso_of_pair_same_inhabitation hs₀ hs₁
      (.inr ⟨not_nonempty_iff.mp hn₀, not_nonempty_iff.mp hn₁⟩))

/-- Sharpness witness for the Comparison Lemma: taking `F : Fin 1 ⥤ Fin 2` constant at `0` (which
is full and faithful) and `K = ⊥` on `[Nontrivial] Fin 2`, `F` is not `⊥`-cover-dense and
`Sheaf (F.inducedTopology ⊥) (Type 0)` cannot be equivalent to `Sheaf ⊥ (Type 0)`, witnessed by
counting isomorphism classes of subterminal sheaves (2 vs 3). -/
theorem not_equiv_sheaf_without_coverDense_finTwo :
    let F : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (0 : Fin 2)
    F.Full ∧ F.Faithful ∧ ¬ F.IsCoverDense (⊥ : GrothendieckTopology (Fin 2)) ∧
      IsEmpty (Sheaf (F.inducedTopology (⊥ : GrothendieckTopology (Fin 2))) (Type 0) ≌
        Sheaf (⊥ : GrothendieckTopology (Fin 2)) (Type 0)) := by
  intro F
  -- Step 1: Fullness, faithfulness, and failure of `⊥`-cover-density for `F`
  refine ⟨⟨fun {X Y} _ ↦ ⟨homOfLE (Subsingleton.elim X Y).le, Subsingleton.elim _ _⟩⟩,
    ⟨fun {X Y f g} _ ↦ Subsingleton.elim f g⟩, not_isCoverDense_constZero_bot, ⟨fun e ↦ ?_⟩⟩
  -- Step 2: Three pairwise non-isomorphic subterminal sheaves on `(Fin 2, ⊥)`
  let S0 := finTwoSubterminalSheaf Empty Empty Empty.elim
  let S1 := finTwoSubterminalSheaf PUnit Empty Empty.elim
  let S2 := finTwoSubterminalSheaf PUnit PUnit id
  have hS0 : IsSubterminalSheaf (⊥ : GrothendieckTopology (Fin 2)) S0 :=
    isSubterminalSheaf_finTwo Empty.elim
  have hS1 : IsSubterminalSheaf (⊥ : GrothendieckTopology (Fin 2)) S1 :=
    isSubterminalSheaf_finTwo Empty.elim
  have hS2 : IsSubterminalSheaf (⊥ : GrothendieckTopology (Fin 2)) S2 :=
    isSubterminalSheaf_finTwo id
  have hS0_0 : S0.obj.obj (op 0) = Empty := by
    simp [S0, finTwoSubterminalSheaf, finTwoSubterminalObj]
  have hS1_0 : S1.obj.obj (op 0) = PUnit := by
    simp [S1, finTwoSubterminalSheaf, finTwoSubterminalObj]
  have hS1_1 : S1.obj.obj (op 1) = Empty := by
    simp [S1, finTwoSubterminalSheaf, finTwoSubterminalObj]
  have hS2_0 : S2.obj.obj (op 0) = PUnit := by
    simp [S2, finTwoSubterminalSheaf, finTwoSubterminalObj]
  have hS2_1 : S2.obj.obj (op 1) = PUnit := by
    simp [S2, finTwoSubterminalSheaf, finTwoSubterminalObj]
  have hne01 : IsEmpty (S0 ≅ S1) :=
    ⟨fun α ↦ Empty.elim (hS0_0.mp (α.inv.hom.app (op 0) (hS1_0.mpr PUnit.unit)))⟩
  have hne02 : IsEmpty (S0 ≅ S2) :=
    ⟨fun α ↦ Empty.elim (hS0_0.mp (α.inv.hom.app (op 0) (hS2_0.mpr PUnit.unit)))⟩
  have hne12 : IsEmpty (S1 ≅ S2) :=
    ⟨fun α ↦ Empty.elim (hS1_1.mp (α.inv.hom.app (op 1) (hS2_1.mpr PUnit.unit)))⟩
  -- Step 3: Equivalence preserves subterminal sheaves, violating the 2-class pigeonhole bound
  have he_sub : ∀ {U}, IsSubterminalSheaf _ U → IsSubterminalSheaf _ (e.inverse.obj U) :=
    fun hU V ↦ ⟨fun α β ↦ e.functor.map_injective ((cancel_mono (e.counit.app _)).mp
      ((hU (e.functor.obj V)).elim (e.functor.map α ≫ e.counit.app _)
        (e.functor.map β ≫ e.counit.app _)))⟩
  rcases exists_iso_of_three_subterminal_finOne (he_sub hS0) (he_sub hS1) (he_sub hS2) with
    h01 | h02 | h12
  · exact hne01.false (e.inverse.preimageIso (Classical.choice h01))
  · exact hne02.false (e.inverse.preimageIso (Classical.choice h02))
  · exact hne12.false (e.inverse.preimageIso (Classical.choice h12))

end GrothendieckTopology

end CategoryTheory
