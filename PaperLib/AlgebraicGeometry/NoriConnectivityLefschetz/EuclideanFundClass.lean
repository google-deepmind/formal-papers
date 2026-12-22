/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Euclidean Fundamental Classes and Open Poincaré Duality Map

This module constructs canonical rational fundamental classes for compact subsets of finite-
dimensional real normed spaces and their pullbacks along open embeddings, proves top-degree
vanishing of rational compactly supported cohomology and singular homology for spaces openly
embedded in a Euclidean space, defines the open Poincaré duality cap-product map
`openDualityMap : H^p_c(X; ℚ) ⟶ H_q(X; ℚ)` (`p + q = dim E`), proves its naturality under
extension-by-zero along open embeddings, and establishes that it is an isomorphism for every open
embedding with convex image.

## Main declarations

* Rational coefficient helpers: `AlgebraicGeometry.ratMod`, `projective_moduleCat_rat`,
  `singularKronecker_bijective_rat`,
  `isZero_singularCohomology_of_isZero_rat`, `isIso_singularCohomologyMap_of_isIso_rat`.
* Euclidean fundamental classes: `straightPath`, `euclidOriginClass`, `euclidLocalClass`,
  `euclidFundClass`, `openLocalHomologyIso`, `openFundClass`, `openFundClass_restrict`,
  `openFundClass_naturality`.
* Top-degree vanishing: `isZero_compactSupportCohomology_of_gt`, `isZero_singularHomology_of_gt`.
* Open Poincaré duality map and convex base case: `openDualityComp`, `openDualityMap`,
  `compactSupportCohomologyExtend_comp_openDualityMap`, `isIso_openDualityMap_of_convex`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace Topology
open scoped Simplicial

namespace AlgebraicGeometry

/-! ### Rational Coefficients and Universal Coefficient Helpers -/

/-- The rational coefficient object `ℚ` in `ModuleCat.{0} ℚ`, identified with the tensor unit. -/
abbrev ratMod : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)

/-- Every `ℚ`-module object in `ModuleCat.{0} ℚ` is projective. -/
theorem projective_moduleCat_rat (M : ModuleCat.{0} ℚ) : Projective M := by
  have : Module.Projective ℚ M := Module.Projective.of_free
  exact inferInstance

/-- Over `ℚ`, the relative Kronecker map is bijective in every degree for every pair. -/
theorem singularKronecker_bijective_rat (P : TopPair.{0}) (n : ℕ) :
    Function.Bijective (P.singularKronecker (R := ratMod) (M := ratMod) ℚ n) :=
  P.singularKronecker_bijective_of_projective_homology_lt ratMod ratMod n
    fun _ _ ↦ projective_moduleCat_rat _

/-- Over `ℚ`, vanishing of relative homology in degree `n` implies vanishing of relative
cohomology in degree `n`. -/
theorem isZero_singularCohomology_of_isZero_rat (P : TopPair.{0}) (n : ℕ)
    (h : IsZero (P.singularHomology ratMod n)) :
    IsZero (P.singularCohomology ratMod ℚ ratMod n) := by
  have : Subsingleton (P.singularHomology ratMod n ⟶ ratMod) := ⟨h.eq_of_src⟩
  have := (singularKronecker_bijective_rat P n).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Over `ℚ`, a map of topological pairs inducing an isomorphism on `H_n(-; ℚ)` also induces an
isomorphism on `H^n(-; ℚ)`. -/
theorem isIso_singularCohomologyMap_of_isIso_rat {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    [IsIso (TopPair.singularHomologyMap f ratMod n)] :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) f n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hP := singularKronecker_bijective_rat P n
  have hQ := singularKronecker_bijective_rat Q n
  have hcomp :
      (P.singularKronecker (R := ratMod) (M := ratMod) ℚ n) ∘
        (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) f n) =
      (fun g : Q.singularHomology ratMod n ⟶ ratMod ↦
        TopPair.singularHomologyMap f ratMod n ≫ g) ∘
        (Q.singularKronecker (R := ratMod) (M := ratMod) ℚ n) := by
    ext α : 1
    exact TopPair.singularKronecker_naturality f ℚ n α
  have hpre : Function.Bijective
      (fun g : Q.singularHomology ratMod n ⟶ ratMod ↦
        TopPair.singularHomologyMap f ratMod n ≫ g) := by
    refine ⟨fun g₁ g₂ h ↦ (cancel_epi (TopPair.singularHomologyMap f ratMod n)).1 h,
      fun g ↦ ⟨inv (TopPair.singularHomologyMap f ratMod n) ≫ g, by simp⟩⟩
  have hbij : Function.Bijective
      ((P.singularKronecker (R := ratMod) (M := ratMod) ℚ n) ∘
        (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) f n)) := by
    rw [hcomp]
    exact hpre.comp hQ
  exact (Function.Bijective.of_comp_iff' hP _).1 hbij

/-! ### Canonical Fundamental Classes in a Finite-Dimensional Real Normed Space -/

section StraightPaths

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight-line path from `x` to `y` in a real normed space `E`. -/
@[expose]
def straightPath (x y : E) : Path x y where
  toFun t := (1 - (t : ℝ)) • x + (t : ℝ) • y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The straight-line path from `x` to `y` evaluates at `t ∈ I` to `(1 - t) • x + t • y`. -/
@[simp]
lemma straightPath_apply (x y : E) (t : unitInterval) :
    straightPath x y t = (1 - (t : ℝ)) • x + (t : ℝ) • y := rfl

/-- Any two paths with the same endpoints in a real normed space `E` are homotopic. -/
lemma path_homotopic_euclidean {x y : E} (γ₁ γ₂ : Path x y) : γ₁.Homotopic γ₂ := by
  refine ⟨{
    toFun := fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) • γ₁ p.2 + (p.1 : ℝ) • γ₂ p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun t ↦ by simp
    map_one_left := fun t ↦ by simp
    prop' := fun s t ht ↦ ?_ }⟩
  rcases ht with rfl | rfl
  · simp [γ₁.source, γ₂.source, ← add_smul]
  · simp [γ₁.target, γ₂.target, ← add_smul]

/-- In the fundamental groupoid of a real normed space `E`, any two morphisms between the same
endpoints coincide. -/
lemma fundamentalGroupoid_hom_eq {x y : FundamentalGroupoid E} (f g : x ⟶ y) : f = g := by
  induction f using Quotient.inductionOn with
  | h γ₁ =>
    induction g using Quotient.inductionOn with
    | h γ₂ => exact Quotient.sound (path_homotopic_euclidean γ₁ γ₂)

end StraightPaths

section EuclideanClasses

variable (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The canonical generator of `H_n(E, E \ {0}; ℚ)` (`n = finrank ℝ E`). -/
def euclidOriginClass :
    (TauCeti.localHomology ratMod ({(0 : E)} : Set E) (Module.finrank ℝ E) : ModuleCat.{0} ℚ) :=
  (TauCeti.singularHomologyComplSingletonFinrankIso ratMod
    (OpenPartialHomeomorph.refl E) (Set.mem_univ (0 : E))).inv (1 : ℚ)

/-- The canonical local homology generator of `E` at `x : E`, transported from the origin. -/
def euclidLocalClass (x : E) :
    (TauCeti.localHomology ratMod ({x} : Set E) (Module.finrank ℝ E) : ModuleCat.{0} ℚ) :=
  TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E)
    (x := FundamentalGroupoid.mk (0 : E)) (y := FundamentalGroupoid.mk x)
    (Path.Homotopic.Quotient.mk (straightPath (0 : E) x)) (euclidOriginClass E)

/-- The family `euclidLocalClass E` is invariant under path transport in `E`. -/
lemma euclidLocalClass_transport {x y : FundamentalGroupoid E} (f : x ⟶ y) :
    TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) f (euclidLocalClass E x.as) =
      euclidLocalClass E y.as := by
  let p₀ : FundamentalGroupoid.mk (0 : E) ⟶ x :=
    Path.Homotopic.Quotient.mk (straightPath (0 : E) x.as)
  let p₁ : FundamentalGroupoid.mk (0 : E) ⟶ y :=
    Path.Homotopic.Quotient.mk (straightPath (0 : E) y.as)
  have hcomp : p₀ ≫ f = p₁ := fundamentalGroupoid_hom_eq (p₀ ≫ f) p₁
  calc
    TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) f (euclidLocalClass E x.as)
        = (TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) p₀ ≫
            TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) f)
            (euclidOriginClass E) := rfl
    _ = TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) (p₀ ≫ f)
            (euclidOriginClass E) := by
          rw [TauCeti.localHomologyTransport_comp]
    _ = TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E) p₁
            (euclidOriginClass E) := by rw [hcomp]
    _ = euclidLocalClass E y.as := rfl

/-- `euclidLocalClass E x` is nonzero for every `x : E`. -/
lemma euclidLocalClass_ne_zero (x : E) : euclidLocalClass E x ≠ 0 := by
  have h1 : euclidOriginClass E ≠ 0 := by
    intro h0
    have h := congrArg
      (TauCeti.singularHomologyComplSingletonFinrankIso ratMod
        (OpenPartialHomeomorph.refl E) (Set.mem_univ (0 : E))).hom h0
    simp only [euclidOriginClass, Iso.inv_hom_id_apply, map_zero] at h
    exact (one_ne_zero (α := ℚ)) h
  intro h0
  let q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (0 : E) :=
    Path.Homotopic.Quotient.mk (straightPath x (0 : E))
  have hback := euclidLocalClass_transport E q
  rw [h0, map_zero] at hback
  have h0id : euclidLocalClass E (0 : E) = euclidOriginClass E := by
    change TauCeti.localHomologyTransport ratMod E E (Module.finrank ℝ E)
      (Path.Homotopic.Quotient.mk (straightPath (0 : E) (0 : E))) (euclidOriginClass E) = _
    have hid : (Path.Homotopic.Quotient.mk (straightPath (0 : E) (0 : E)) :
        FundamentalGroupoid.mk (0 : E) ⟶ FundamentalGroupoid.mk (0 : E)) =
        𝟙 (FundamentalGroupoid.mk (0 : E)) :=
      fundamentalGroupoid_hom_eq _ _
    rw [hid, TauCeti.localHomologyTransport_id]
    rfl
  exact h1 (h0id.symm.trans hback.symm)

variable {E}

/-- The canonical fundamental class of a compact subset `K ⊆ E` in `H_n(E, E \ K; ℚ)`. -/
def euclidFundClass {K : Set E} (hK : IsCompact K) :
    (TauCeti.localHomology ratMod K (Module.finrank ℝ E) : ModuleCat.{0} ℚ) :=
  (TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant ratMod rfl hK
    (euclidLocalClass E) (fun f ↦ euclidLocalClass_transport E f)).choose

/-- Restricting `euclidFundClass hK` to `{x}` (`x ∈ K`) yields `euclidLocalClass E x`. -/
lemma localHomologyRestriction_euclidFundClass {K : Set E} (hK : IsCompact K)
    {x : E} (hx : x ∈ K) :
    TauCeti.localHomologyRestriction ratMod (Set.singleton_subset_iff.2 hx) (Module.finrank ℝ E)
      (euclidFundClass hK) = euclidLocalClass E x :=
  (TauCeti.existsUnique_localHomologyRestriction_eq_of_invariant ratMod rfl hK
    (euclidLocalClass E) (fun f ↦ euclidLocalClass_transport E f)).choose_spec.1 x hx

/-- Restricting `euclidFundClass hL` along `K ⊆ L` yields `euclidFundClass hK`. -/
@[simp]
lemma localHomologyRestriction_euclidFundClass_subset {K L : Set E} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K ⊆ L) :
    TauCeti.localHomologyRestriction ratMod hKL (Module.finrank ℝ E) (euclidFundClass hL) =
      euclidFundClass hK := by
  refine TauCeti.localHomology_ext_of_isCompact ratMod rfl hK fun x hx ↦ ?_
  have hcomp := ConcreteCategory.congr_hom
    (TauCeti.localHomologyRestriction_comp ratMod (Set.singleton_subset_iff.2 hx) hKL
      (Module.finrank ℝ E)) (euclidFundClass hL)
  rw [ConcreteCategory.comp_apply] at hcomp
  rw [hcomp, localHomologyRestriction_euclidFundClass hL (hKL hx),
    localHomologyRestriction_euclidFundClass hK hx]

/-- On a singleton `{x}`, `euclidFundClass` coincides with `euclidLocalClass E x`. -/
@[simp]
lemma euclidFundClass_singleton (x : E) :
    euclidFundClass (isCompact_singleton (x := x)) = euclidLocalClass E x := by
  have h := localHomologyRestriction_euclidFundClass (isCompact_singleton (x := x))
    (Set.mem_singleton x)
  rw [TauCeti.localHomologyRestriction_refl] at h
  exact h

end EuclideanClasses

/-! ### Pullback of Fundamental Classes Along Open Embeddings -/

section OpenFundClasses

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For an open embedding `j : X ⟶ E` and compact `K ⊆ X`, the excision map
`H_k(X, X \ K; ℚ) ⟶ H_k(E, E \ j(K); ℚ)` is an isomorphism. -/
lemma isIso_localHomologyMap_compacts {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (K : Compacts X) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K)) ratMod k) := by
  have h := TauCeti.isIso_localHomologyMap ratMod j.hom hj
    (hj.injective.preimage_image (K : Set X))
    (K.isCompact.image j.hom.continuous).isClosed (Set.image_subset_range j (K : Set X)) k
  rw [TauCeti.localHomologyMap_def] at h
  exact h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The excision isomorphism `H_k(X, X \ K; ℚ) ≅ H_k(E, E \ j(K); ℚ)` for an open embedding
`j : X ⟶ E` and compact `K ⊆ X`. -/
def openLocalHomologyIso {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (K : Compacts X) (k : ℕ) :
    (TopPair.ofSubset (K : Set X)ᶜ).singularHomology ratMod k ≅
      (TopPair.ofSubset
        ((K.map j j.hom.continuous : Compacts (TopCat.of E)) : Set (TopCat.of E))ᶜ).singularHomology
        ratMod k :=
  have : IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K)) ratMod k) :=
    isIso_localHomologyMap_compacts hj K k
  asIso (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K)) ratMod k)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The forward morphism of `openLocalHomologyIso hj K k` is the excision map induced by `j`. -/
@[simp]
lemma openLocalHomologyIso_hom {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (K : Compacts X) (k : ℕ) :
    (openLocalHomologyIso hj K k).hom =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K)) ratMod k := by
  rw [openLocalHomologyIso]
  rfl

/-- The canonical fundamental class of a compact subset `K ⊆ X` for an open embedding
`j : X ⟶ E`, pulled back from `euclidFundClass` via excision. -/
def openFundClass {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (K : Compacts X) :
    ((TopPair.ofSubset (K : Set X)ᶜ).singularHomology ratMod (Module.finrank ℝ E) :
      ModuleCat.{0} ℚ) :=
  (openLocalHomologyIso hj K (Module.finrank ℝ E)).inv
    (euclidFundClass (K.map j j.hom.continuous).isCompact)

/-- Pushing `openFundClass hj K` forward along `j` recovers `euclidFundClass` of `j(K)`. -/
lemma openFundClass_map_eq {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (K : Compacts X) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K)) ratMod
      (Module.finrank ℝ E) (openFundClass hj K) =
      euclidFundClass (K.map j j.hom.continuous).isCompact := by
  rw [openFundClass, ← openLocalHomologyIso_hom]
  exact Iso.inv_hom_id_apply _ _

/-- Restricting `openFundClass hj L` along `K ≤ L` yields `openFundClass hj K`. -/
@[simp]
lemma openFundClass_restrict {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    {K L : Compacts X} (h : K ≤ L) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h))
      ratMod (Module.finrank ℝ E) (openFundClass hj L) = openFundClass hj K := by
  have hmono : Function.Injective (openLocalHomologyIso hj K (Module.finrank ℝ E)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmono
  rw [openLocalHomologyIso_hom, openFundClass_map_eq]
  have hsq : TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h) ≫
      TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K) =
      TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective L) ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of E))
        (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono j j.hom.continuous h)) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hmap := congrArg (fun φ ↦ TopPair.singularHomologyMap φ ratMod (Module.finrank ℝ E)) hsq
  simp only [TopPair.singularHomologyMap_comp] at hmap
  have happ := ConcreteCategory.congr_hom hmap (openFundClass hj L)
  simp only [ConcreteCategory.comp_apply] at happ
  rw [happ, openFundClass_map_eq]
  have hres := localHomologyRestriction_euclidFundClass_subset
    (K.map j j.hom.continuous).isCompact (L.map j j.hom.continuous).isCompact
    (show ((K.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) ⊆
      ((L.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) from
      Compacts.map_mono j j.hom.continuous h)
  rw [TauCeti.localHomologyRestriction_def] at hres
  exact hres

/-- Pushing `openFundClass hfj K` forward along an open embedding `f : U ⟶ X` yields
`openFundClass hj (f '' K)`. -/
lemma openFundClass_naturality {U X : TopCat.{0}} {f : U ⟶ X} {j : X ⟶ TopCat.of E}
    (hf : IsOpenEmbedding f) (hj : IsOpenEmbedding j)
    (hfj : IsOpenEmbedding (f ≫ j) := by simpa using hj.comp hf) (K : Compacts U) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_map hf.injective K)) ratMod
      (Module.finrank ℝ E) (openFundClass hfj K) =
      openFundClass hj (K.map f f.hom.continuous) := by
  let Kf : Compacts X := K.map f f.hom.continuous
  have hmono : Function.Injective (openLocalHomologyIso hj Kf (Module.finrank ℝ E)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hmono
  rw [openLocalHomologyIso_hom, openFundClass_map_eq]
  have hset : ((K.map (f ≫ j) (f ≫ j).hom.continuous : Compacts (TopCat.of E)) : Set E) =
      ((Kf.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) := by
    ext y
    simp only [Kf, Compacts.coe_map, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨f u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have hsq : TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_map hf.injective K) ≫
      TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective Kf) =
      TopPair.ofSubsetMap (f ≫ j) (TopCat.mapsTo_compl_compacts_map hfj.injective K) ≫
      TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (Set.compl_subset_compl.2 hset.symm.subset) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hmap := congrArg (fun φ ↦ TopPair.singularHomologyMap φ ratMod (Module.finrank ℝ E)) hsq
  simp only [TopPair.singularHomologyMap_comp] at hmap
  have happ := ConcreteCategory.congr_hom hmap (openFundClass hfj K)
  simp only [ConcreteCategory.comp_apply] at happ
  rw [happ, openFundClass_map_eq]
  have hres := localHomologyRestriction_euclidFundClass_subset
    (Kf.map j j.hom.continuous).isCompact
    (K.map (f ≫ j) (f ≫ j).hom.continuous).isCompact hset.symm.subset
  rw [TauCeti.localHomologyRestriction_def] at hres
  exact hres

end OpenFundClasses

/-! ### Top-Degree Vanishing for Openly Embedded Spaces -/

section TopDegreeVanishing

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compactly supported rational cohomology of a space openly embedded in `E` vanishes above
`dim E`. -/
theorem isZero_compactSupportCohomology_of_gt {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {p : ℕ} (hp : Module.finrank ℝ E < p) :
    IsZero (X.compactSupportCohomology ratMod ℚ ratMod p) := by
  have : Subsingleton (X.compactSupportCohomology ratMod ℚ ratMod p) := ⟨fun x y ↦ by
    obtain ⟨K, -, x', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
    obtain ⟨L, hKL, y', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq y K
    have hZ : IsZero ((TopPair.ofSubset (L : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p) := by
      refine isZero_singularCohomology_of_isZero_rat _ p ?_
      have hE : IsZero (TauCeti.localHomology ratMod
          ((L.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) p) :=
        TauCeti.isZero_localHomology_of_isCompact ratMod rfl (L.map j j.hom.continuous).isCompact hp
      exact hE.of_iso (openLocalHomologyIso hj L p)
    have hsub := ModuleCat.subsingleton_of_isZero hZ
    have hx : TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod) p K x' =
        TopCat.compactSupportCohomologyι p L
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
            (TopCat.mapsTo_id_compl_compacts hKL)) p x') := by
      rw [TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hKL x']
    exact hx.trans (congrArg _ (hsub.elim _ y'))⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- For a bounded open subset `W ⊆ E`, singular homology `H_q(W; ℚ)` vanishes for `q > dim E`. -/
private theorem isZero_singularHomology_of_bounded_open {W : Set E} (hWopen : IsOpen W)
    {R : ℝ} (hWR : W ⊆ Metric.ball 0 R) {q : ℕ} (hq : Module.finrank ℝ E < q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj (TopCat.of W)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · have : IsEmpty (TopCat.of (∅ : Set E)) := Set.isEmpty_coe_sort.2 rfl
    exact TauCeti.isZero_singularHomology_of_isEmpty ratMod (TopCat.of (∅ : Set E)) q
  let A : Set E := Metric.closedBall 0 R \ W
  have hAc : IsCompact A := (isCompact_closedBall (0 : E) R).diff hWopen
  have hWA : W ⊆ Aᶜ := fun x hx hA ↦ hA.2 hx
  have hEA : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj
      (TopCat.of (Aᶜ : Set E))) := by
    have hZ_rel : IsZero ((TopPair.ofSubset (Aᶜ : Set (TopCat.of E))).singularHomology ratMod
        (q + 1)) :=
      TauCeti.isZero_localHomology_of_isCompact (E := E) ratMod rfl hAc (by omega)
    have hZ_E : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj
        (TopCat.of E)) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod (TopCat.of E) (by omega)
    have hex := TopPair.singularHomology_exact_subspace
      (TopPair.ofSubset (Aᶜ : Set (TopCat.of E))) ratMod (q + 1) q
    exact hex.isZero_of_both_zeros (hZ_rel.eq_of_src _ _) (hZ_E.eq_of_tgt _ _)
  -- Retract `E \ A = W ⊔ (E \ closedBall 0 R)` onto `W` by sending the exterior to `w₀`.
  let incl : TopCat.of W ⟶ TopCat.of (Aᶜ : Set E) :=
    TopCat.ofHom (ContinuousMap.inclusion hWA)
  have hclopen : IsClopen (Subtype.val ⁻¹' W : Set (Aᶜ : Set E)) := by
    refine ⟨?_, hWopen.preimage continuous_subtypeVal⟩
    have hcompl : (Subtype.val ⁻¹' W : Set (Aᶜ : Set E))ᶜ =
        Subtype.val ⁻¹' (Metric.closedBall (0 : E) R)ᶜ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage]
      constructor
      · intro hnotW hcb
        exact hx ⟨hcb, hnotW⟩
      · intro hnotcb hxW
        exact hnotcb (Metric.ball_subset_closedBall (hWR hxW))
    rw [← isOpen_compl_iff, hcompl]
    exact Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtypeVal
  let retrFun : (Aᶜ : Set E) → W := fun x ↦
    @dite _ (x.val ∈ W) (Classical.dec _) (fun hx ↦ ⟨x.val, hx⟩) (fun _ ↦ ⟨w₀, hw₀⟩)
  have hretr_cont : Continuous retrFun := by
    refine continuous_iff_isClosed.2 fun F hF ↦ ?_
    let S₂ : Set (Aᶜ : Set E) :=
      @ite _ ((⟨w₀, hw₀⟩ : W) ∈ F) (Classical.dec _) (Subtype.val ⁻¹' W : Set (Aᶜ : Set E))ᶜ ∅
    have hpre : retrFun ⁻¹' F = (Subtype.val ⁻¹' (Subtype.val '' F)) ∪ S₂ := by
      ext ⟨x, hx⟩
      by_cases hxW : x ∈ W
      · have hval : retrFun ⟨x, hx⟩ = ⟨x, hxW⟩ := dite_eq_left hxW
        simp only [Set.mem_preimage, hval, Set.mem_union, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, S₂]
        by_cases hw : (⟨w₀, hw₀⟩ : W) ∈ F
        · simp [ite_eq_left hw, hxW]
        · simp [ite_eq_right hw, hxW]
      · have hval : retrFun ⟨x, hx⟩ = ⟨w₀, hw₀⟩ := dite_eq_right hxW
        simp only [Set.mem_preimage, hval, Set.mem_union, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, S₂]
        by_cases hw : (⟨w₀, hw₀⟩ : W) ∈ F
        · simp [hxW, hw]
        · simp [hxW, hw]
    rw [hpre]
    refine IsClosed.union ?_ ?_
    · obtain ⟨T, hTclosed, hTF⟩ := isClosed_induced_iff.1 hF
      have hset : (Subtype.val ⁻¹' (Subtype.val '' F) : Set (Aᶜ : Set E)) =
          (Subtype.val ⁻¹' W : Set (Aᶜ : Set E)) ∩ (Subtype.val ⁻¹' T : Set (Aᶜ : Set E)) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨hxW, hxF⟩
          refine ⟨hxW, ?_⟩
          have : (⟨x, hxW⟩ : W) ∈ Subtype.val ⁻¹' T := hTF.symm ▸ hxF
          exact this
        · rintro ⟨hxW, hxT⟩
          refine ⟨hxW, ?_⟩
          have : (⟨x, hxW⟩ : W) ∈ Subtype.val ⁻¹' T := hxT
          exact hTF ▸ this
      rw [hset]
      exact hclopen.isClosed.inter (hTclosed.preimage continuous_subtypeVal)
    · by_cases hw : (⟨w₀, hw₀⟩ : W) ∈ F
      · simp [S₂, ite_eq_left hw, hclopen.isOpen.isClosed_compl]
      · simp [S₂, ite_eq_right hw]
  let retr : TopCat.of (Aᶜ : Set E) ⟶ TopCat.of W := TopCat.ofHom ⟨retrFun, hretr_cont⟩
  have hcomp : incl ≫ retr = 𝟙 (TopCat.of W) := by
    ext ⟨x, hx⟩
    change (retrFun ⟨x, hWA hx⟩).val = x
    have hval : retrFun ⟨x, hWA hx⟩ = ⟨x, hx⟩ := dite_eq_left hx
    rw [hval]
  have hId : (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incl ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map retr) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
  rw [IsZero.iff_id_eq_zero, ← hId]
  rw [hEA.eq_of_tgt (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map incl) 0,
    zero_comp]

/-- Rational singular homology of a space openly embedded in `E` vanishes above `dim E`. -/
theorem isZero_singularHomology_of_gt {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) {q : ℕ} (hq : Module.finrank ℝ E < q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) := by
  let U : ℕ → Set X := fun k ↦ j ⁻¹' Metric.ball (0 : E) (k + 1 : ℝ)
  have hU_mono : Monotone U := fun a b hab x hx ↦
    Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hab 1) hx
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ Metric.isOpen_ball.preimage j.hom.continuous
  let F : ℕ ⥤ TopCat.{0} :=
    { obj k := TopCat.of (U k)
      map h := TopCat.ofHom (ContinuousMap.inclusion (hU_mono h.le)) }
  let c : Cocone F :=
    { pt := X
      ι := { app k := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ } }
  have hcolim := TauCeti.isColimitMapCoconeSingularHomology ratMod q c
    (fun _ ↦ IsEmbedding.subtypeVal) fun K hK ↦ by
      have hcov : K ⊆ ⋃ k : ℕ, U k := fun x _ ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt ‖j x‖
        exact Set.mem_iUnion.2 ⟨k, by
          change dist (j x) 0 < (k : ℝ) + 1
          rw [dist_zero_right]
          linarith⟩
      obtain ⟨k, hk⟩ := hK.elim_directed_cover U hU_open hcov (Monotone.directed_le hU_mono)
      exact ⟨k, fun x hx ↦ ⟨⟨x, hk hx⟩, rfl⟩⟩
  refine IsZero.of_iso ?_ (hcolim.coconePointUniqueUpToIso (colimit.isColimit _))
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun k ↦ ?_
  simp only [comp_zero]
  have hWopen : IsOpen (j '' U k) := hj.isOpenMap _ (hU_open k)
  have hWR : j '' U k ⊆ Metric.ball (0 : E) (k + 1 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  have hZW : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj
      (TopCat.of (j '' U k))) :=
    isZero_singularHomology_of_bounded_open hWopen hWR hq
  by_cases hne : Nonempty (U k)
  · have : Nonempty X := ⟨hne.some.val⟩
    let φ := hj.toOpenPartialHomeomorph j
    let e : (U k) ≃ₜ (j '' U k) :=
      { toFun x := ⟨j x.val, x.val, x.property, rfl⟩
        invFun y := ⟨Classical.choose y.property, (Classical.choose_spec y.property).1⟩
        left_inv x := Subtype.ext (hj.injective (Classical.choose_spec
          (⟨x.val, x.property, rfl⟩ : j x.val ∈ j '' U k)).2)
        right_inv y := Subtype.ext (Classical.choose_spec y.property).2
        continuous_toFun := (j.hom.continuous.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          have hcomp : (fun y : j '' U k ↦ Classical.choose y.property) = φ.symm ∘ Subtype.val := by
            ext y
            have hy : j (Classical.choose y.property) = y.val :=
              (Classical.choose_spec y.property).2
            have hleft := φ.left_inv (x := Classical.choose y.property)
              (by rw [hj.toOpenPartialHomeomorph_source]; exact Set.mem_univ _)
            have h1 : φ.symm (j (Classical.choose y.property)) = Classical.choose y.property := by
              simpa [φ, hj.toOpenPartialHomeomorph_apply] using hleft
            rw [Function.comp_apply]
            exact h1.symm.trans (congrArg φ.symm hy)
          rw [hcomp]
          refine φ.symm.continuousOn.comp_continuous continuous_subtypeVal fun y ↦ ?_
          rcases y.property with ⟨x, -, hx⟩
          change y.val ∈ φ.target
          rw [hj.toOpenPartialHomeomorph_target]
          exact ⟨x, hx⟩ }
    have hZk : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj
        (TopCat.of (U k))) :=
      hZW.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).mapIso
        (TopCat.isoOfHomeo e))
    exact hZk.eq_of_src _ _
  · have : IsEmpty (TopCat.of (U k)) := not_nonempty_iff.1 hne
    exact (TauCeti.isZero_singularHomology_of_isEmpty ratMod (TopCat.of (U k)) q).eq_of_src _ _

end TopDegreeVanishing

/-! ### Open Poincaré Duality Map and Its Naturality -/

section OpenDualityMap

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a compact subset `K ⊆ X`, capping a relative cohomology class in `H^p(X, X \ K; ℚ)` with
the fundamental class `openFundClass hj K` yields a morphism `H^p(X, X \ K; ℚ) ⟶ H_q(X; ℚ)`. -/
def openDualityComp {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) (K : Compacts X) :
    (TopPair.ofSubset (K : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p ⟶
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X :=
  let evalMap :
      ((TopPair.ofSubset (K : Set X)ᶜ).singularHomology ratMod (Module.finrank ℝ E) ⟶
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) →ₗ[ℚ]
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) :=
    { toFun f := f (openFundClass hj K)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  ModuleCat.ofHom (evalMap.comp
    ((TopPair.ofSubset (K : Set X)ᶜ).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom
      p q (Module.finrank ℝ E) hpq))

/-- Evaluating `openDualityComp hj p q hpq K` on `α ∈ H^p(X, X \ K; ℚ)` caps `α` against
`openFundClass hj K`. -/
@[simp]
lemma openDualityComp_apply {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) (K : Compacts X)
    (α : (TopPair.ofSubset (K : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p) :
    openDualityComp hj p q hpq K α =
      ((TopPair.ofSubset (K : Set X)ᶜ).singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom
        p q (Module.finrank ℝ E) hpq α) (openFundClass hj K) := by
  rw [openDualityComp]
  rfl

/-- The components `openDualityComp` are compatible with enlarging the compact support `K ≤ L`. -/
lemma singularCohomologyMap_comp_openDualityComp {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (p q : ℕ) (hpq : p + q = Module.finrank ℝ E)
    {K L : Compacts X} (h : K ≤ L) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h))
      p ≫ openDualityComp hj p q hpq L = openDualityComp hj p q hpq K := by
  ext α
  simp only [ConcreteCategory.comp_apply, openDualityComp_apply]
  have hnat := TopPair.singularCap_naturality
    (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts h))
    ℚ (λ_ ratMod).inv (λ_ ratMod).hom p q (Module.finrank ℝ E) hpq α
  rw [TopPair.ofSubsetMap_fst] at hnat
  have happ := ConcreteCategory.congr_hom hnat (openFundClass hj L)
  simp only [ConcreteCategory.comp_apply] at happ
  have hfst : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (𝟙 X) =
      𝟙 (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) :=
    CategoryTheory.Functor.map_id _ X
  have hid : ∀ v : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X,
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (𝟙 X)) v = v := fun v ↦ by
    rw [hfst, ModuleCat.id_apply]
  have happ' := (hid _).symm.trans happ
  exact happ'.trans (by rw [openFundClass_restrict hj h])

/-- **The open Poincaré duality map** `H^p_c(X; ℚ) ⟶ H_q(X; ℚ)` (`p + q = dim E`) for a space
`X` equipped with an open embedding `j : X ⟶ E` into a finite-dimensional real normed space. -/
def openDualityMap {X : TopCat.{0}} {j : X ⟶ TopCat.of E} (hj : IsOpenEmbedding j)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    X.compactSupportCohomology ratMod ℚ ratMod p ⟶
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X :=
  TopCat.compactSupportCohomologyDesc (openDualityComp hj p q hpq)
    (fun _ _ h ↦ singularCohomologyMap_comp_openDualityComp hj p q hpq h)

/-- Precomposing `openDualityMap` with the canonical inclusion from compact support `K` yields
`openDualityComp`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_openDualityMap {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) (K : Compacts X) :
    TopCat.compactSupportCohomologyι p K ≫ openDualityMap hj p q hpq =
      openDualityComp hj p q hpq K :=
  TopCat.compactSupportCohomologyι_desc _ _ K

/-- **Naturality of the open Poincaré duality map** under extension by zero along an open
embedding `f : U ⟶ X`. -/
@[reassoc]
theorem compactSupportCohomologyExtend_comp_openDualityMap {U X : TopCat.{0}} [T2Space X]
    {f : U ⟶ X} {j : X ⟶ TopCat.of E} (hf : IsOpenEmbedding f) (hj : IsOpenEmbedding j)
    (hfj : IsOpenEmbedding (f ≫ j) := by simpa using hj.comp hf)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod) hf p ≫
        openDualityMap hj p q hpq =
      openDualityMap hfj p q hpq ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map f := by
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [TopCat.compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_openDualityMap, compactSupportCohomologyι_openDualityMap_assoc,
    Iso.inv_comp_eq]
  ext α
  simp only [TopCat.singularCohomologyComplCompactsMapIso_hom, ConcreteCategory.comp_apply,
    openDualityComp_apply]
  have hnat := TopPair.singularCap_naturality
    (TopPair.ofSubsetMap f (TopCat.mapsTo_compl_compacts_map hf.injective K))
    ℚ (λ_ ratMod).inv (λ_ ratMod).hom p q (Module.finrank ℝ E) hpq α
  have happ := ConcreteCategory.congr_hom hnat (openFundClass hfj K)
  simp only [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst] at happ
  rw [← openFundClass_naturality hf hj hfj K]
  exact happ.symm

end OpenDualityMap

/-! ### Base Case: Open Embeddings with Convex Image -/

section ConvexBaseCase

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `H_0(X; ℚ)`, the Kronecker pairing of the constant unit `0`-cocycle is the augmentation
`X.singularHomology₀ε ratMod`. -/
private lemma singularKronecker_constSingularCocycle_eq_ε (X : TopCat.{0}) :
    X.singularKronecker (R := ratMod) (M := ratMod) ℚ 0
      ((X.singularCochainComplex ratMod ℚ ratMod).homologyπ 0
        (X.constSingularCocycle ℚ (𝟙 ratMod))) = X.singularHomology₀ε ratMod := by
  refine TauCeti.singularHomology₀_hom_ext ratMod fun x ↦ ?_
  rw [TauCeti.singularHomology₀Section_singularHomology₀ε, TauCeti.singularHomology₀Section_def,
    SSet.ιHomology₀_def, TopCat.singularKronecker_def]
  refine (Category.assoc
    (HomologicalComplex.liftCycles ((TopCat.toSSet.obj X).chainComplex ratMod)
      ((TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)) 0 _ _)
    (((TopCat.toSSet.obj X).chainComplex ratMod).homologyπ 0)
    (TauCeti.ChainComplex.kronecker ℚ ((TopCat.toSSet.obj X).chainComplex ratMod) ratMod 0
      _)).trans ?_
  rw [TauCeti.ChainComplex.kronecker_homologyπ]
  change HomologicalComplex.liftCycles ((TopCat.toSSet.obj X).chainComplex ratMod)
      ((TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)) 0 _ _ ≫
      (((TopCat.toSSet.obj X).chainComplex ratMod).iCycles 0 ≫
        (X.singularCochainComplex ratMod ℚ ratMod).iCycles 0
          (X.constSingularCocycle ℚ (𝟙 ratMod))) = 𝟙 ratMod
  rw [TopCat.iCycles_constSingularCocycle, ← Category.assoc,
    HomologicalComplex.liftCycles_i, SSet.ιChainComplex_constCochain]

/-- Pairing a relative cap product `(X, A)` with the augmentation `ε : H_0(X; ℚ) ⟶ ℚ` equals the
relative Kronecker pairing on `H_n(X, A; ℚ)`. -/
private lemma singularCap_comp_singularHomology₀ε (P : TopPair.{0}) (n : ℕ)
    (α : P.singularCohomology ratMod ℚ ratMod n) :
    P.singularCap ℚ (λ_ ratMod).inv (λ_ ratMod).hom n 0 n (Nat.add_zero n) α ≫
        P.fst.singularHomology₀ε ratMod =
      P.singularKronecker ℚ n α := by
  rw [← singularKronecker_constSingularCocycle_eq_ε P.fst]
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n α
  let ψ := P.fst.constSingularCocycle (R := ratMod) (M := ratMod) ℚ (𝟙 ratMod)
  rw [TopPair.singularCap_def, TopCat.singularKronecker_def, TopPair.singularKronecker_def]
  have hcap := TauCeti.ChainComplex.cap_comp_kronecker
    (D := P.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    (a := (TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ ratMod).hom)
    (ν := (λ_ ratMod).hom) n 0 n (Nat.add_zero n) φ ψ ψ (by
      rw [SSet.chainComplexPairing_leftUnitor_hom_f]
      exact (leftUnitor_naturality _).symm)
  refine hcap.trans ?_
  congr 1
  rw [TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  -- Check cochain equality after precomposing with the epimorphism `π_n : C_n(X) ⟶ C_n(X, A)`.
  let φ' : (P.singularChainComplex ratMod).X n ⟶ ratMod :=
    (P.singularCochainComplex ratMod ℚ ratMod).iCycles n φ
  change TauCeti.ChainComplex.cupCochain ℚ (P.alexanderWhitneyDiagonal (λ_ ratMod).inv)
      (λ_ ratMod).hom n 0 n (Nat.add_zero n) φ'
      ((P.fst.singularCochainComplex ratMod ℚ ratMod).iCycles 0 ψ) = φ'
  rw [TopCat.iCycles_constSingularCocycle]
  have : Epi ((P.singularChainComplexπ ratMod).f n) := inferInstance
  apply (cancel_epi ((P.singularChainComplexπ ratMod).f n)).1
  have hnat := TauCeti.ChainComplex.cupCochain_naturality (k := ℚ)
    (D := P.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    (μ := (λ_ ratMod).hom)
    (D' := P.fst.alexanderWhitneyDiagonal (λ_ ratMod).inv)
    (P.singularChainComplexπ ratMod) (P.singularChainComplexπ ratMod) (𝟙 _)
    (P.singularChainComplexπ_alexanderWhitneyDiagonal (λ_ ratMod).inv)
    n 0 n (Nat.add_zero n) φ'
    ((TopCat.toSSet.obj P.fst).constCochain (𝟙 ratMod))
  rw [HomologicalComplex.id_f, Category.id_comp] at hnat
  refine hnat.symm.trans ?_
  exact TopCat.cupCochain_constCochain_right P.fst (η := 𝟙 ratMod)
    (by rw [MonoidalCategory.unitors_inv_equal]) (by rw [MonoidalCategory.unitors_equal]; simp)
    (Nat.add_zero n) _

omit [FiniteDimensional ℝ E] in
/-- For an open embedding `j : X ⟶ E` with convex image and a point `x₀ : X`, every compact
subset `K ⊆ X` is contained in a compact `L ⊇ K ∪ {x₀}` whose image `j(L)` is star-convex about
`j x₀`. -/
private lemma exists_starConvex_compact_sup {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (hconv : Convex ℝ (Set.range j)) (x₀ : X) (K : Compacts X) :
    ∃ L : Compacts X, K ≤ L ∧ x₀ ∈ L ∧ StarConvex ℝ (j x₀) (j '' (L : Set X)) := by
  have : Nonempty X := ⟨x₀⟩
  let S : Set E := (j '' (K : Set X)) ∪ {j x₀}
  have hS_comp : IsCompact S := (K.isCompact.image j.hom.continuous).union isCompact_singleton
  have hS_sub : S ⊆ Set.range j := by
    rintro _ (⟨x, -, rfl⟩ | rfl)
    · exact Set.mem_range_self x
    · exact Set.mem_range_self x₀
  let coneFun : unitInterval × E → E := fun p ↦ (1 - (p.1 : ℝ)) • j x₀ + (p.1 : ℝ) • p.2
  have hcone_cont : Continuous coneFun := by fun_prop
  let LE : Set E := coneFun '' (Set.univ ×ˢ S)
  have hLE_comp : IsCompact LE := (isCompact_univ.prod hS_comp).image hcone_cont
  have hLE_sub : LE ⊆ Set.range j := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    have ht0 : (0 : ℝ) ≤ t := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    exact hconv (Set.mem_range_self x₀) (hS_sub hy) (sub_nonneg.2 ht1) ht0 (by ring)
  have hLE_star : StarConvex ℝ (j x₀) LE := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ a b ha hb hab
    refine ⟨⟨⟨b * (t : ℝ), mul_nonneg hb t.property.1, by nlinarith [t.property.1, t.property.2]⟩,
      y⟩,
      ⟨Set.mem_univ _, hy⟩, ?_⟩
    simp only [coneFun, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]
    congr 2
    linarith
  have hS_LE : S ⊆ LE := fun y hy ↦
    ⟨⟨1, y⟩, ⟨Set.mem_univ _, hy⟩, by simp [coneFun]⟩
  let φ := hj.toOpenPartialHomeomorph j
  have hLE_target : LE ⊆ φ.target := by
    rw [hj.toOpenPartialHomeomorph_target]; exact hLE_sub
  let LX : Set X := φ.symm '' LE
  have hLX_comp : IsCompact LX :=
    hLE_comp.image_of_continuousOn (φ.symm.continuousOn.mono hLE_target)
  have hjLX : j '' LX = LE := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      have hr : j (φ.symm z) = z := by
        simpa [φ, hj.toOpenPartialHomeomorph_apply] using φ.right_inv (hLE_target hz)
      rw [hr]
      exact hz
    · intro hy
      refine ⟨φ.symm y, ⟨y, hy, rfl⟩, ?_⟩
      simpa [φ, hj.toOpenPartialHomeomorph_apply] using φ.right_inv (hLE_target hy)
  refine ⟨⟨LX, hLX_comp⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : j x ∈ LE := hS_LE (Or.inl ⟨x, hx, rfl⟩)
    refine ⟨j x, hmem, ?_⟩
    have hl := φ.left_inv (by rw [hj.toOpenPartialHomeomorph_source]; exact Set.mem_univ x)
    simpa [φ, hj.toOpenPartialHomeomorph_apply] using hl
  · refine ⟨j x₀, hS_LE (Or.inr rfl), ?_⟩
    have hl := φ.left_inv (by rw [hj.toOpenPartialHomeomorph_source]; exact Set.mem_univ x₀)
    simpa [φ, hj.toOpenPartialHomeomorph_apply] using hl
  · simpa [Compacts.coe_mk, hjLX] using hLE_star

omit [FiniteDimensional ℝ E] in
/-- Helper for transporting `isIso_singularHomologyMap_compl_of_starConvex` across a singleton
set equality `{y₀} = K₀`. -/
private lemma isIso_ofSubsetMap_id_compl_of_starConvex {y₀ : E} {K₀ L : Set (TopCat.of E)}
    (hK₀ : K₀ = {y₀}) (hsub : K₀ ⊆ L) (hstar : StarConvex ℝ y₀ L)
    (hbd : Bornology.IsBounded L) (p : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (Set.compl_subset_compl.2 hsub)) ratMod p) := by
  subst hK₀
  exact TauCeti.isIso_singularHomologyMap_compl_of_starConvex ratMod hstar
    (Set.singleton_subset_iff.1 hsub) hbd p

/-- **Poincaré duality on open convex subsets of Euclidean space**: for any open embedding
`j : X ⟶ E` with convex image, `openDualityMap hj p q hpq` is an isomorphism. -/
theorem isIso_openDualityMap_of_convex {X : TopCat.{0}} {j : X ⟶ TopCat.of E}
    (hj : IsOpenEmbedding j) (hconv : Convex ℝ (Set.range j))
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    IsIso (openDualityMap hj p q hpq) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    -- Step 1: `X` is contractible since `Set.range j` is convex and nonempty.
    let eRange : X ≃ₜ Set.range j := hj.isEmbedding.toHomeomorph
    have : ContractibleSpace (Set.range j) :=
      hconv.contractibleSpace ⟨j x₀, Set.mem_range_self x₀⟩
    have : ContractibleSpace X := eRange.contractibleSpace
    -- Step 2: `compactSupportCohomologyι p {x₀}` is an isomorphism.
    let K₀ : Compacts X := ⟨{x₀}, isCompact_singleton⟩
    have hiso_star (L : Compacts X) (hx₀L : x₀ ∈ L)
        (hstar : StarConvex ℝ (j x₀) (j '' (L : Set X))) :
        IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
            (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))) p) := by
      have : IsIso (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
            (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))) ratMod p) := by
        have hsq : TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
              (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L)) ≫
            TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K₀) =
            TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective L) ≫
            TopPair.ofSubsetMap (𝟙 (TopCat.of E))
              (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono j j.hom.continuous
                (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))) :=
          TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
        have hmap := congrArg (fun φ ↦ TopPair.singularHomologyMap φ ratMod p) hsq
        simp only [TopPair.singularHomologyMap_comp] at hmap
        have hLE_star : IsIso (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
              (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono j j.hom.continuous
                (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L)))) ratMod p) :=
          isIso_ofSubsetMap_id_compl_of_starConvex (y₀ := j x₀)
            (K₀ := ((K₀.map j j.hom.continuous : Compacts (TopCat.of E)) : Set (TopCat.of E)))
            (L := ((L.map j j.hom.continuous : Compacts (TopCat.of E)) : Set (TopCat.of E)))
            (by simp [K₀]) (Compacts.map_mono j j.hom.continuous
              (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))
            hstar (L.isCompact.image j.hom.continuous).isBounded p
        have : IsIso (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective L))
            ratMod p) := by
          rw [← openLocalHomologyIso_hom hj]; exact inferInstance
        have : IsIso (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K₀))
            ratMod p) := by
          rw [← openLocalHomologyIso_hom hj]; exact inferInstance
        have hrhs : IsIso (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective L)) ratMod p ≫
            TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E))
              (TopCat.mapsTo_id_compl_compacts (Compacts.map_mono j j.hom.continuous
                (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L)))) ratMod p) :=
          inferInstance
        rw [← hmap] at hrhs
        exact IsIso.of_isIso_comp_right _
          (TopPair.singularHomologyMap
            (TopPair.ofSubsetMap j (TopCat.mapsTo_compl_compacts_map hj.injective K₀)) ratMod p)
      exact isIso_singularCohomologyMap_of_isIso_rat _ p
    have hiso_ι : IsIso (TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod)
        (X := X) p K₀) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hzero : TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod)
            (X := X) p K₀ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        obtain ⟨K, hK₀K, hKzero⟩ := (TopCat.compactSupportCohomologyι_eq_zero_iff (a - b)).1 hzero
        obtain ⟨L, hKL, hx₀L, hstar⟩ := exists_starConvex_compact_sup hj hconv x₀ K
        have := hiso_star L hx₀L hstar
        have htrans := TopCat.singularCohomologyMap_ofSubsetMap_id_trans
          (R := ratMod) (k := ℚ) (M := ratMod) hK₀K hKL p
        have happ := ConcreteCategory.congr_hom htrans (a - b)
        simp only [ConcreteCategory.comp_apply] at happ
        rw [hKzero, map_zero] at happ
        have hinj := (ModuleCat.mono_iff_injective
          (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
              (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))) p)).1 inferInstance
        have hab' : a - b = 0 := hinj (by rw [map_zero]; exact happ.symm)
        exact sub_eq_zero.1 hab'
      · intro y
        obtain ⟨K, -, y', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq y K₀
        obtain ⟨L, hKL, hx₀L, hstar⟩ := exists_starConvex_compact_sup hj hconv x₀ K
        have := hiso_star L hx₀L hstar
        let rL := TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hKL)) p y'
        let eL := asIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts
            (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L))) p)
        refine ⟨eL.inv rL, ?_⟩
        rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p
          (show K₀ ≤ L from Set.singleton_subset_iff.2 hx₀L)]
        change TopCat.compactSupportCohomologyι p L (eL.hom (eL.inv rL)) = _
        rw [eL.inv_hom_id_apply]
        exact TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hKL y'
    -- Step 3: Reduce to showing `openDualityComp hj p q hpq K₀` is an isomorphism.
    suffices hcomp : IsIso (openDualityComp hj p q hpq K₀) by
      rw [← compactSupportCohomologyι_openDualityMap hj p q hpq K₀] at hcomp
      exact IsIso.of_isIso_comp_left (TopCat.compactSupportCohomologyι p K₀) _
    by_cases hq : q = 0
    · -- Top cohomology degree `p = dim E`, `q = 0`: compare with Kronecker pairing via `ε`.
      subst hq
      have hp : p = Module.finrank ℝ E := by omega
      subst hp
      have : PathConnectedSpace X := inferInstance
      have hiso_ε : IsIso (X.singularHomology₀ε ratMod) :=
        ⟨TauCeti.singularHomology₀Section ratMod x₀,
          TauCeti.singularHomology₀ε_singularHomology₀Section ratMod x₀,
          TauCeti.singularHomology₀Section_singularHomology₀ε ratMod x₀⟩
      suffices hcomp_ε : IsIso (openDualityComp hj (Module.finrank ℝ E) 0 hpq K₀ ≫
          X.singularHomology₀ε ratMod) by
        exact IsIso.of_isIso_comp_right _ (X.singularHomology₀ε ratMod)
      rw [ConcreteCategory.isIso_iff_bijective]
      have heval : ∀ α,
          (openDualityComp hj (Module.finrank ℝ E) 0 hpq K₀ ≫ X.singularHomology₀ε ratMod) α =
          ((TopPair.ofSubset (K₀ : Set X)ᶜ).singularKronecker ℚ (Module.finrank ℝ E) α)
            (openFundClass hj K₀) := fun α ↦ by
        simp only [ConcreteCategory.comp_apply, openDualityComp_apply]
        have h := ConcreteCategory.congr_hom
          (singularCap_comp_singularHomology₀ε (TopPair.ofSubset (K₀ : Set X)ᶜ)
            (Module.finrank ℝ E) α) (openFundClass hj K₀)
        simp only [ConcreteCategory.comp_apply] at h
        exact h
      have hne0 : openFundClass hj K₀ ≠ 0 := by
        intro h0
        have hm := openFundClass_map_eq hj K₀
        rw [h0, map_zero] at hm
        have hset0 : ((K₀.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) = {j x₀} := by
          simp [K₀]
        have hneE := euclidLocalClass_ne_zero E (j x₀)
        rw [← euclidFundClass_singleton (j x₀)] at hneE
        have hres := localHomologyRestriction_euclidFundClass_subset
          (isCompact_singleton (x := j x₀)) (K₀.map j j.hom.continuous).isCompact hset0.symm.subset
        rw [← hm, map_zero] at hres
        exact hneE hres.symm
      -- `H_n(X, X \ {x₀}; ℚ) ≅ ℚ` is 1-dimensional, so evaluating at the nonzero vector
      -- `openFundClass hj K₀` is an isomorphism `Hom(H_n(X, X \ {x₀}), ℚ) ≃ ℚ`.
      have hT1 : T1Space X := hj.isEmbedding.t2Space.t1Space
      let φ : OpenPartialHomeomorph X E := hj.toOpenPartialHomeomorph j
      let eH : (TopPair.ofSubset (K₀ : Set X)ᶜ).singularHomology ratMod (Module.finrank ℝ E) ≅
          ratMod :=
        TauCeti.singularHomologyComplSingletonFinrankIso ratMod φ (Set.mem_univ x₀)
      let c : ℚ := eH.hom (openFundClass hj K₀)
      have hc : c ≠ 0 := by
        intro hc0
        have hinj := (ModuleCat.mono_iff_injective eH.hom).1 inferInstance
        exact hne0 (hinj (by rw [map_zero]; exact hc0))
      have hbij_eval : Function.Bijective
          (fun g : (TopPair.ofSubset (K₀ : Set X)ᶜ).singularHomology ratMod
            (Module.finrank ℝ E) ⟶ ratMod ↦ g (openFundClass hj K₀)) := by
        refine ⟨fun g₁ g₂ hg ↦ ?_, fun qval ↦ ?_⟩
        · have h1 : eH.inv ≫ g₁ = eH.inv ≫ g₂ := by
            refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
            have hr : r = (r * c⁻¹) • c := by
              rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
            rw [hr, map_smul, map_smul]
            congr 1
            change g₁ (eH.inv (eH.hom (openFundClass hj K₀))) =
              g₂ (eH.inv (eH.hom (openFundClass hj K₀)))
            rw [eH.hom_inv_id_apply]
            exact hg
          exact (cancel_epi eH.inv).1 h1
        · refine ⟨eH.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ (qval * c⁻¹)), ?_⟩
          simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
            ModuleCat.hom_ofHom]
          change c * (qval * c⁻¹) = qval
          rw [mul_comm c, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      have hcomp_eq :
          (fun α ↦ (openDualityComp hj (Module.finrank ℝ E) 0 hpq K₀ ≫
            X.singularHomology₀ε ratMod) α) =
          (fun g : (TopPair.ofSubset (K₀ : Set X)ᶜ).singularHomology ratMod
            (Module.finrank ℝ E) ⟶ ratMod ↦ g (openFundClass hj K₀)) ∘
            (TopPair.ofSubset (K₀ : Set X)ᶜ).singularKronecker ℚ (Module.finrank ℝ E) := by
        ext α; exact heval α
      change Function.Bijective (fun α ↦ (openDualityComp hj (Module.finrank ℝ E) 0 hpq K₀ ≫
        X.singularHomology₀ε ratMod) α)
      rw [hcomp_eq]
      exact hbij_eval.comp (singularKronecker_bijective_rat _ _)
    · -- `q ≠ 0`: both source `H^p(X, X \ {x₀})` (`p ≠ dim E`) and target `H_q(X)` vanish.
      have hT1 : T1Space X := hj.isEmbedding.t2Space.t1Space
      let φ : OpenPartialHomeomorph X E := hj.toOpenPartialHomeomorph j
      have hsrc : IsZero ((TopPair.ofSubset (K₀ : Set X)ᶜ).singularCohomology ratMod ℚ ratMod p) :=
        TauCeti.isZero_singularCohomology_complSingleton_of_ne ratMod ratMod
          φ (Set.mem_univ x₀) rfl (by omega)
      have htgt : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) :=
        TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod X hq
      exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_tgt _ _⟩
  · -- Empty `X`: both `H^p_c(X)` and `H_q(X)` are zero.
    have : IsEmpty X := not_nonempty_iff.1 hne
    have htgt : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj X) :=
      TauCeti.isZero_singularHomology_of_isEmpty ratMod X q
    have hsrc : IsZero (X.compactSupportCohomology ratMod ℚ ratMod p) := by
      have : Subsingleton (X.compactSupportCohomology ratMod ℚ ratMod p) := ⟨fun x y ↦ by
        obtain ⟨K, -, x', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq x ⊥
        obtain ⟨L, hKL, y', rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq y K
        have hZ : IsZero ((TopPair.ofSubset (L : Set X)ᶜ).singularCohomology
            ratMod ℚ ratMod p) := by
          refine isZero_singularCohomology_of_isZero_rat _ p ?_
          have hLempty : ((L.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ ⟨u, _, _⟩ ↦ IsEmpty.false u
          have hE : IsZero (TauCeti.localHomology ratMod
              ((L.map j j.hom.continuous : Compacts (TopCat.of E)) : Set E) p) := by
            rw [hLempty]
            exact TauCeti.isZero_localHomology_empty ratMod p
          exact hE.of_iso (openLocalHomologyIso hj L p)
        have hsub := ModuleCat.subsingleton_of_isZero hZ
        have hx : TopCat.compactSupportCohomologyι (R := ratMod) (k := ℚ) (M := ratMod) p K x' =
            TopCat.compactSupportCohomologyι p L
              (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
                (TopCat.mapsTo_id_compl_compacts hKL)) p x') := by
          rw [TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_apply p hKL x']
        exact hx.trans (congrArg _ (hsub.elim _ y'))⟩
      exact ModuleCat.isZero_of_subsingleton _
    exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_tgt _ _⟩

end ConvexBaseCase

end AlgebraicGeometry
