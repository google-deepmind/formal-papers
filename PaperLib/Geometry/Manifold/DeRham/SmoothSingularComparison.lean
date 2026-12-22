/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
public import PaperLib.Geometry.Manifold.DeRham.SmoothSingularHomotopy
public import PaperLib.Geometry.Manifold.DeRham.SmoothSmallChains
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth Singular Comparison Theorem (Lee's Smoothing Theorem)

This module proves Lee's smoothing comparison theorem under standard Lean axioms: for every
Hausdorff, σ-compact, finite-dimensional `C^∞` manifold `M` (possibly with boundary or corners),
the inclusion of smooth singular chains into continuous singular chains is a quasi-isomorphism, and
the dual restriction from continuous singular cochains to smooth singular cochains is a
quasi-isomorphism.

## Main declarations

* `Manifold.DeRham.quasiIso_smoothSingularChainInclusion_of_union`,
  `Manifold.DeRham.quasiIso_smoothSingularCochainRestriction_of_union`,
  `Manifold.DeRham.quasiIso_smoothSingularChainInclusion_sup`,
  `Manifold.DeRham.quasiIso_smoothSingularCochainRestriction_sup` (with compatibility aliases
  `quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_union`,
  `quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_union`,
  `quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_sup`, and
  `quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_sup`): binary Mayer–Vietoris closure.
* `Manifold.DeRham.quasiIso_smoothSingularChainInclusion`,
  `Manifold.DeRham.quasiIso_smoothSingularCochainRestriction`,
  `Manifold.DeRham.smoothSingularHomologyIso`, `Manifold.DeRham.smoothSingularCohomologyIso`:
  Lee's smoothing comparison theorem, naturality under `C^∞` maps, and compatibility with
  Mayer–Vietoris connecting morphisms.

## Formalization notes

None.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Convexity Set Function Topology TopologicalSpace Simplicial Opposite
open scoped Manifold ContDiff

universe w v u

namespace Manifold.DeRham

open TauCeti

/-! ### Binary Mayer–Vietoris Five-Lemma closure -/

section MayerVietoris

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The biproduct of two quasi-isomorphisms in an abelian category is a quasi-isomorphism. -/
private lemma quasiIso_biprod_map {D : Type*} [Category* D] [Abelian D] {ι : Type*}
    {c : ComplexShape ι} {K₁ K₂ L₁ L₂ : HomologicalComplex D c}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (biprod.map f g) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hiso : HomologicalComplex.homologyMap (biprod.map f g) n =
      ((HomologicalComplex.homologyBiprodIso K₁ K₂ n).hom ≫
        biprod.map (HomologicalComplex.homologyMap f n) (HomologicalComplex.homologyMap g n)) ≫
        (HomologicalComplex.homologyBiprodIso L₁ L₂ n).inv := by
    rw [Iso.eq_comp_inv]
    apply biprod.hom_ext
    · have hfK : (HomologicalComplex.homologyBiprodIso K₁ K₂ n).hom ≫ biprod.fst =
          HomologicalComplex.homologyMap biprod.fst n := by
        have h1 := HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom
          (A := K₁) (B := K₂) (f₁ := biprod.fst) (f₂ := biprod.snd) n
        have hid : biprod.lift (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) biprod.snd = 𝟙 (K₁ ⊞ K₂) := by
          apply biprod.hom_ext <;> simp
        rw [hid, HomologicalComplex.homologyMap_id, Category.id_comp] at h1
        rw [h1, biprod.lift_fst]
      have hfL : (HomologicalComplex.homologyBiprodIso L₁ L₂ n).hom ≫ biprod.fst =
          HomologicalComplex.homologyMap biprod.fst n := by
        have h2 := HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom
          (A := L₁) (B := L₂) (f₁ := biprod.fst) (f₂ := biprod.snd) n
        have hid : biprod.lift (biprod.fst : L₁ ⊞ L₂ ⟶ L₁) biprod.snd = 𝟙 (L₁ ⊞ L₂) := by
          apply biprod.hom_ext <;> simp
        rw [hid, HomologicalComplex.homologyMap_id, Category.id_comp] at h2
        rw [h2, biprod.lift_fst]
      rw [Category.assoc, Category.assoc, hfL, ← HomologicalComplex.homologyMap_comp,
        biprod.map_fst, HomologicalComplex.homologyMap_comp, ← hfK, Category.assoc, biprod.map_fst]
    · have hsK : (HomologicalComplex.homologyBiprodIso K₁ K₂ n).hom ≫ biprod.snd =
          HomologicalComplex.homologyMap biprod.snd n := by
        have h1 := HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom
          (A := K₁) (B := K₂) (f₁ := biprod.fst) (f₂ := biprod.snd) n
        have hid : biprod.lift (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) biprod.snd = 𝟙 (K₁ ⊞ K₂) := by
          apply biprod.hom_ext <;> simp
        rw [hid, HomologicalComplex.homologyMap_id, Category.id_comp] at h1
        rw [h1, biprod.lift_snd]
      have hsL : (HomologicalComplex.homologyBiprodIso L₁ L₂ n).hom ≫ biprod.snd =
          HomologicalComplex.homologyMap biprod.snd n := by
        have h2 := HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom
          (A := L₁) (B := L₂) (f₁ := biprod.fst) (f₂ := biprod.snd) n
        have hid : biprod.lift (biprod.fst : L₁ ⊞ L₂ ⟶ L₁) biprod.snd = 𝟙 (L₁ ⊞ L₂) := by
          apply biprod.hom_ext <;> simp
        rw [hid, HomologicalComplex.homologyMap_id, Category.id_comp] at h2
        rw [h2, biprod.lift_snd]
      rw [Category.assoc, Category.assoc, hsL, ← HomologicalComplex.homologyMap_comp,
        biprod.map_snd, HomologicalComplex.homologyMap_comp, ← hsK, Category.assoc, biprod.map_snd]
  rw [hiso]
  have : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp (QuasiIso.quasiIsoAt n)
  have : IsIso (HomologicalComplex.homologyMap g n) :=
    (quasiIsoAt_iff_isIso_homologyMap g n).mp (QuasiIso.quasiIsoAt n)
  have : IsIso (biprod.map (HomologicalComplex.homologyMap f n)
      (HomologicalComplex.homologyMap g n)) := by
    have hmap : biprod.map (HomologicalComplex.homologyMap f n)
        (HomologicalComplex.homologyMap g n) =
        (biprod.mapIso (asIso (HomologicalComplex.homologyMap f n))
          (asIso (HomologicalComplex.homologyMap g n))).hom := by
      simp [biprod.mapIso_hom]
    rw [hmap]
    infer_instance
  infer_instance

/-- **Binary Mayer–Vietoris closure (chains, covering `M`).** If `U ⊔ V = ⊤` and the
smooth-to-singular chain inclusion is a quasi-isomorphism on `U`, `V`, and `U ⊓ V`, then it is a
quasi-isomorphism on `M`. -/
theorem quasiIso_smoothSingularChainInclusion_of_union
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R))
    (hV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R))
    (hUV_qi : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  have hcov : ⋃ i, (![(U : Set M), (V : Set M)] : Fin 2 → Set M) i = Set.univ :=
    ((U : Set M).iUnion_vecCons_pair V).trans (congrArg SetLike.coe hUV)
  have hOpen : ∀ i, IsOpen ((![(U : Set M), (V : Set M)] : Fin 2 → Set M) i) :=
    U.isOpen.vecCons V.isOpen
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  let sqS := isPushout_smoothSingularSubcomplex_inter_small (I := I) U V
  let sqT := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
    (X := TopCat.of M) (U : Set M) (V : Set M)
  let S₁ : ShortComplex (ChainComplex C ℕ) := ShortComplex.mk
    (biprod.lift
      (SSet.chainComplexMap (smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) R)
      (-SSet.chainComplexMap (smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V))) R))
    (biprod.desc
      (SSet.chainComplexMap (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset) R)
      (SSet.chainComplexMap (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
        ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
          (Matrix.cons_val_zero (V : Set M) ![])).superset) R))
    (sqS.map ((SSet.chainComplexFunctor.{w} C).obj R)).shortComplex.zero
  let S₂ : ShortComplex (ChainComplex C ℕ) := ShortComplex.mk
    (biprod.lift
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion (Set.inter_subset_left (s := (U : Set M)) (t := (V : Set M))))))
        R)
      (-SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion
          (Set.inter_subset_right (s := (U : Set M)) (t := (V : Set M)))))) R))
    (biprod.desc
      (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex (X := TopCat.of M)
        ![(U : Set M), (V : Set M)]
        (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset) R)
      (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex (X := TopCat.of M)
        ![(U : Set M), (V : Set M)]
        ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
          (Matrix.cons_val_zero (V : Set M) ![])).superset) R))
    (sqT.map ((SSet.chainComplexFunctor.{w} C).obj R)).shortComplex.zero
  have hS : S₁.ShortExact := SSet.shortExact_mayerVietoris R sqS
  have hT : S₂.ShortExact := SSet.shortExact_mayerVietoris R sqT
  have hsq1 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) ≫
        (smoothSingularSubcomplex I ↥U).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq2 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) ≫
        (smoothSingularSubcomplex I ↥V).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R
      τ₂ := biprod.map (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R)
        (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R)
      τ₃ := SSet.chainComplexMap
        (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) R
      comm₁₂ := by
        apply biprod.hom_ext
        · dsimp only [S₁, S₂]
          simp only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc,
            ← CategoryTheory.Functor.map_comp, hsq1]
        · dsimp only [S₁, S₂]
          simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc,
            Preadditive.neg_comp, Preadditive.comp_neg, ← CategoryTheory.Functor.map_comp, hsq2]
      comm₂₃ := by
        apply biprod.hom_ext'
        · dsimp only [S₁, S₂]
          simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc,
            ← CategoryTheory.Functor.map_comp, toSmoothSmallSingularSubcomplex_comp_toSmall]
        · dsimp only [S₁, S₂]
          simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
            ← CategoryTheory.Functor.map_comp, toSmoothSmallSingularSubcomplex_comp_toSmall] }
  have hSmall : QuasiIso (SSet.chainComplexMap
      (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) R) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS hT hUV_qi
      (quasiIso_biprod_map (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R)
        (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R))
  have hsq :
      SSet.chainComplexMap
          (smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]) R ≫
        SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R =
      SSet.chainComplexMap
          (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) R ≫
        SSet.chainComplexMap
          ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι R := by
    simp only [← CategoryTheory.Functor.map_comp]
    rfl
  have := quasiIso_chainComplexMap_smoothSmallSingularSubcomplexι (I := I) (M := M) R
    ![(U : Set M), (V : Set M)] hOpen hcov
  have := TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι (X := TopCat.of M) R
    ![(U : Set M), (V : Set M)] hOpen hcov
  have : QuasiIso (SSet.chainComplexMap
      (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) R ≫
      SSet.chainComplexMap
        ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι R) :=
    quasiIso_comp _ _
  rw [← hsq] at this
  exact quasiIso_of_comp_left
    (φ := SSet.chainComplexMap
      (smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]) R)
    (φ' := SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R)

/-- **Binary Mayer–Vietoris closure (cochains, covering `M`).** If `U ⊔ V = ⊤` and the
singular-to-smooth cochain restriction is a quasi-isomorphism on `U`, `V`, and `U ⊓ V`, then it is
a quasi-isomorphism on `M`. -/
theorem quasiIso_smoothSingularCochainRestriction_of_union
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥U).ι))
    (hV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥V).ι))
    (hUV_qi : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) := by
  have hcov : ⋃ i, (![(U : Set M), (V : Set M)] : Fin 2 → Set M) i = Set.univ :=
    ((U : Set M).iUnion_vecCons_pair V).trans (congrArg SetLike.coe hUV)
  have hOpen : ∀ i, IsOpen ((![(U : Set M), (V : Set M)] : Fin 2 → Set M) i) :=
    U.isOpen.vecCons V.isOpen
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  let sqS := isPushout_smoothSingularSubcomplex_inter_small (I := I) U V
  let sqT := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
    (X := TopCat.of M) (U : Set M) (V : Set M)
  have hS := SSet.shortExact_mayerVietorisCochainShortComplex R k A sqS
  have hT := SSet.shortExact_mayerVietorisCochainShortComplex R k A sqT
  have hsq1 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) ≫
        (smoothSingularSubcomplex I ↥U).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  have hsq2 :
      smoothSingularSubcomplexMap (I := I) (J := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) ≫
        (smoothSingularSubcomplex I ↥V).ι =
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right
          (s := (U : Set M)) (t := (V : Set M))))) :=
    smoothSingularSubcomplexMap_ι _
  let S₁ := SSet.mayerVietorisCochainShortComplex R k A sqT.toCommSq
  let S₂ := SSet.mayerVietorisCochainShortComplex R k A sqS.toCommSq
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)])
      τ₂ := biprod.map
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I ↥U).ι)
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I ↥V).ι)
      τ₃ := SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplex I ↥(U ⊓ V)).ι
      comm₁₂ := by
        apply biprod.hom_ext
        · change (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) ≫
            biprod.lift
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)] _))
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)] _))) ≫
              biprod.fst = _
          rw [Category.assoc, Category.assoc, biprod.map_fst, biprod.lift_fst,
            biprod.lift_fst_assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
            toSmoothSmallSingularSubcomplex_comp_toSmall]
        · change (SSet.cochainComplexMap (R := R) (k := k) (M := A)
              (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) ≫
            biprod.lift
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)] _))
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)] _))) ≫
              biprod.snd = _
          rw [Category.assoc, Category.assoc, biprod.map_snd, biprod.lift_snd,
            biprod.lift_snd_assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
            toSmoothSmallSingularSubcomplex_comp_toSmall]
      comm₂₃ := by
        apply biprod.hom_ext'
        · change biprod.inl ≫ biprod.map _ _ ≫ biprod.desc
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (smoothSingularSubcomplexMap (I := I) (J := I)
                  (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
                  (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))))
              (-SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (smoothSingularSubcomplexMap (I := I) (J := I)
                  (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
                  (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)))) = _
          rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
            ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, hsq1]
        · change biprod.inr ≫ biprod.map _ _ ≫ biprod.desc
              (SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (smoothSingularSubcomplexMap (I := I) (J := I)
                  (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
                  (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))))
              (-SSet.cochainComplexMap (R := R) (k := k) (M := A)
                (smoothSingularSubcomplexMap (I := I) (J := I)
                  (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
                  (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)))) = _
          rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp,
            ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, hsq2] }
  have hSmall : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)])) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₁ φ hT hS
      (quasiIso_biprod_map
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I ↥U).ι)
        (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I ↥V).ι))
      hUV_qi
  have hsq :
      SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι ≫
        SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]) =
      SSet.cochainComplexMap (R := R) (k := k) (M := A)
          ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι ≫
        SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)]) := by
    rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp]
    rfl
  have := quasiIso_cochainComplexMap_smoothSmallSingularSubcomplexι (I := I) (M := M) R
    ![(U : Set M), (V : Set M)] hOpen hcov k A
  have := TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι (X := TopCat.of M) R k A
    ![(U : Set M), (V : Set M)] hOpen hcov
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι ≫
      SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)])) :=
    quasiIso_comp _ _
  rw [← hsq] at this
  exact quasiIso_of_comp_right
    (φ := SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι)
    (φ' := SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]))

/-- **Binary Mayer–Vietoris closure (chains, on `U ⊔ V`).** -/
theorem quasiIso_smoothSingularChainInclusion_sup
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (U V : Opens M)
    (hU : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R))
    (hV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R))
    (hUV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊔ V)).ι R) := by
  let W := U ⊔ V
  let U' := opensComapSubtype W U
  let V' := opensComapSubtype W V
  have htop : U' ⊔ V' = ⊤ := by
    ext x
    simp only [SetLike.mem_coe, Opens.mem_sup, Opens.mem_top, iff_true, U', V',
      mem_opensComapSubtype]
    exact Opens.mem_sup.mp x.property
  have hinf : U' ⊓ V' = opensComapSubtype W (U ⊓ V) := by
    ext x
    simp only [SetLike.mem_coe, Opens.mem_inf, U', V', mem_opensComapSubtype]
  exact quasiIso_smoothSingularChainInclusion_of_union R U' V' htop
    (quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R
      (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_left : U ≤ W)).symm hU)
    (quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R
      (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_right : V ≤ W)).symm hV)
    (hinf ▸ quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R
      (opensSubtypeEquiv (I := I) (n := ∞) (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm hUV)

/-- **Binary Mayer–Vietoris closure (cochains, on `U ⊔ V`).** -/
theorem quasiIso_smoothSingularCochainRestriction_sup
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (U V : Opens M)
    (hU : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥U).ι))
    (hV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥V).ι))
    (hUV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊔ V)).ι) := by
  let W := U ⊔ V
  let U' := opensComapSubtype W U
  let V' := opensComapSubtype W V
  have htop : U' ⊔ V' = ⊤ := by
    ext x
    simp only [SetLike.mem_coe, Opens.mem_sup, Opens.mem_top, iff_true, U', V',
      mem_opensComapSubtype]
    exact Opens.mem_sup.mp x.property
  have hinf : U' ⊓ V' = opensComapSubtype W (U ⊓ V) := by
    ext x
    simp only [SetLike.mem_coe, Opens.mem_inf, U', V', mem_opensComapSubtype]
  exact quasiIso_smoothSingularCochainRestriction_of_union R k A U' V' htop
    (quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R k A
      (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_left : U ≤ W)).symm hU)
    (quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R k A
      (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_right : V ≤ W)).symm hV)
    (hinf ▸ quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R k A
      (opensSubtypeEquiv (I := I) (n := ∞) (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm hUV)

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Manifold.DeRham.quasiIso_smoothSingularChainInclusion_of_union`. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_union
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R))
    (hV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R))
    (hUV_qi : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) :=
  quasiIso_smoothSingularChainInclusion_of_union R U V hUV hU hV hUV_qi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Manifold.DeRham.quasiIso_smoothSingularCochainRestriction_of_union`. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_union
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥U).ι))
    (hV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥V).ι))
    (hUV_qi : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) :=
  quasiIso_smoothSingularCochainRestriction_of_union R k A U V hUV hU hV hUV_qi

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Manifold.DeRham.quasiIso_smoothSingularChainInclusion_sup`. -/
theorem quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_sup
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    (U V : Opens M)
    (hU : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥U).ι R))
    (hV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥V).ι R))
    (hUV : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊓ V)).ι R)) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(U ⊔ V)).ι R) :=
  quasiIso_smoothSingularChainInclusion_sup R U V hU hV hUV

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Manifold.DeRham.quasiIso_smoothSingularCochainRestriction_sup`. -/
theorem quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_sup
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (U V : Opens M)
    (hU : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥U).ι))
    (hV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥V).ι))
    (hUV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(U ⊔ V)).ι) :=
  quasiIso_smoothSingularCochainRestriction_sup R k A U V hU hV hUV

end MayerVietoris

/-! ### Lee's Smoothing Comparison Theorem -/

section LeeSmoothingComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Universe-independent open-cover bootstrap on `M` from relatively convex open subsets of `H`,
keeping `E`, `H`, and `M` in independent universes. -/
private theorem opens_top_of_diffeomorph_relativelyConvex {M : Type w} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (P : Opens M → Prop)
    (hbot : P ⊥)
    (hconvex : ∀ (U : Opens M) (V : Opens H), Convex ℝ (I '' (V : Set H)) →
      Nonempty (U ≃ₘ⟮I, I⟯ V) → P U)
    (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P (U m)) → P (⨆ m, U m)) :
    P ⊤ := by
  let P_H : Opens H → Prop := fun V ↦ ∀ (U : Opens M), Nonempty (U ≃ₘ⟮I, I⟯ V) → P U
  have hpull : ∀ {U : Opens M} {V W : Opens H} (Φ : U ≃ₘ⟮I, I⟯ V) (hWV : W ≤ V),
      Nonempty (opensMapSubtype U (Φ.symm.opensImage (opensComapSubtype V W)) ≃ₘ⟮I, I⟯ W) := by
    intro U V W Φ hWV
    exact ⟨(opensMapSubtypeDiffeomorph U _).symm.trans
      ((Φ.symm.restrictToOpensImage (opensComapSubtype V W)).symm.trans
        (opensSubtypeEquiv (I := I) (n := ∞) hWV).symm)⟩
  have hP_H_bot : P_H ⊥ := fun U ⟨Φ⟩ ↦ by
    have : U = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact (Φ ⟨x, hx⟩).property
    rwa [this]
  have hP_H_sup : ∀ V₁ V₂ : Opens H, P_H V₁ → P_H V₂ → P_H (V₁ ⊓ V₂) → P_H (V₁ ⊔ V₂) := by
    intro V₁ V₂ h₁ h₂ h₁₂ U ⟨Φ⟩
    let U₁ := opensMapSubtype U (Φ.symm.opensImage (opensComapSubtype (V₁ ⊔ V₂) V₁))
    let U₂ := opensMapSubtype U (Φ.symm.opensImage (opensComapSubtype (V₁ ⊔ V₂) V₂))
    have hU_sup : U₁ ⊔ U₂ = U := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_sup, U₁, U₂, mem_opensMapSubtype,
        Diffeomorph.mem_opensImage, mem_opensComapSubtype]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Opens.mem_sup.mp (Φ ⟨x, hx⟩).property with hV₁ | hV₂
        · exact Or.inl ⟨hx, hV₁⟩
        · exact Or.inr ⟨hx, hV₂⟩
    have hU_inf : U₁ ⊓ U₂ =
        opensMapSubtype U (Φ.symm.opensImage (opensComapSubtype (V₁ ⊔ V₂) (V₁ ⊓ V₂))) := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_inf, U₁, U₂, mem_opensMapSubtype,
        Diffeomorph.mem_opensImage, mem_opensComapSubtype]
      exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, h1, h2⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩⟩
    rw [← hU_sup]
    exact hsup U₁ U₂ (h₁ U₁ (hpull Φ le_sup_left)) (h₂ U₂ (hpull Φ le_sup_right))
      (hU_inf ▸ h₁₂ _ (hpull Φ (inf_le_left.trans le_sup_left)))
  have hP_H_iSup : ∀ V : ℕ → Opens H, Pairwise (Disjoint on V) →
      (∀ m, P_H (V m)) → P_H (⨆ m, V m) := by
    intro V hVdisj hV U ⟨Φ⟩
    let U' (m : ℕ) : Opens M :=
      opensMapSubtype U (Φ.symm.opensImage (opensComapSubtype (⨆ k, V k) (V m)))
    have hU_iSup : ⨆ m, U' m = U := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_iSup, U', mem_opensMapSubtype,
        Diffeomorph.mem_opensImage, mem_opensComapSubtype]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        obtain ⟨m, hm⟩ := Opens.mem_iSup.mp (Φ ⟨x, hx⟩).property
        exact ⟨m, hx, hm⟩
    have hU'_disj : Pairwise (Disjoint on U') := fun i j hij ↦ by
      rw [Function.onFun, disjoint_iff]
      ext x
      simp only [SetLike.mem_coe, Opens.mem_inf, U', mem_opensMapSubtype,
        Diffeomorph.mem_opensImage, mem_opensComapSubtype,
        Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hx, hi⟩ ⟨_, hj⟩
      have hbot : (Φ ⟨x, hx⟩ : H) ∈ (V i ⊓ V j : Opens H) := ⟨hi, hj⟩
      rw [(hVdisj hij).eq_bot] at hbot
      exact hbot
    rw [← hU_iSup]
    exact hiSup U' hU'_disj fun m ↦ hV m (U' m) (hpull Φ (le_iSup V m))
  exact opens_bootstrap_of_convex_model I P_H P hP_H_bot (fun V hV U hU ↦ hconvex U V hV hU)
    hP_H_sup hP_H_iSup hbot (fun U V hUV hV ↦ hV U hUV) hsup hiSup ⊤

/-- **Lee's Smoothing Comparison Theorem (chains).** For any Hausdorff, σ-compact,
finite-dimensional `C^∞` manifold `M` (possibly with boundary or corners) and any abelian category
`C` with exact countable coproducts (such as `ModuleCat.{w} k`), the inclusion of smooth singular
chains into continuous singular chains is a quasi-isomorphism. -/
theorem quasiIso_smoothSingularChainInclusion
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (R : C)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  have htop : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥(⊤ : Opens M)).ι R) :=
    opens_top_of_diffeomorph_relativelyConvex I
      (fun W : Opens M ↦ QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I ↥W).ι R))
      (by
        have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
        exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty R I ↥(⊥ : Opens M))
      (fun U V hV ⟨Φ⟩ ↦
        quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex R hV Φ)
      (fun U V hU hV hUV ↦ quasiIso_smoothSingularChainInclusion_sup R U V hU hV hUV)
      (fun U hUdisj hU ↦ by
        let W := ⨆ m, U m
        let U' (i : ULift.{w} ℕ) : Opens ↥W := opensComapSubtype W (U i.down)
        have hdisj' : Pairwise (Disjoint on U') := fun i j hij ↦ by
          rw [Function.onFun, disjoint_iff]
          ext x
          simp only [SetLike.mem_coe, Opens.mem_inf, U', mem_opensComapSubtype,
            Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
          intro hi hj
          have hbot : (x : M) ∈ (U i.down ⊓ U j.down : Opens M) := ⟨hi, hj⟩
          rw [(hUdisj (fun h ↦ hij (ULift.ext h))).eq_bot] at hbot
          exact hbot
        have htop' : ⨆ i : ULift.{w} ℕ, U' i = ⊤ := by
          ext x
          simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true, U',
            mem_opensComapSubtype]
          obtain ⟨m, hm⟩ := Opens.mem_iSup.mp x.property
          exact ⟨ULift.up m, hm⟩
        exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion R U' hdisj'
          htop' fun i ↦ quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R
            (opensSubtypeEquiv (I := I) (n := ∞) (le_iSup U i.down)).symm (hU i.down))
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R
    (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm htop

/-- **Lee's Smoothing Comparison Theorem (cochains).** For any Hausdorff, σ-compact,
finite-dimensional `C^∞` manifold `M` (possibly with boundary or corners), the restriction from
continuous singular cochains to smooth singular cochains is a quasi-isomorphism. -/
theorem quasiIso_smoothSingularCochainRestriction
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I M).ι) := by
  have htop : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (smoothSingularSubcomplex I ↥(⊤ : Opens M)).ι) :=
    opens_top_of_diffeomorph_relativelyConvex I
      (fun W : Opens M ↦ QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (smoothSingularSubcomplex I ↥W).ι))
      (by
        have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
        exact quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty R k A I
          ↥(⊥ : Opens M))
      (fun U V hV ⟨Φ⟩ ↦
        quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph_relativelyConvex
          R k A hV Φ)
      (fun U V hU hV hUV ↦
        quasiIso_smoothSingularCochainRestriction_sup R k A U V hU hV hUV)
      (fun U hUdisj hU ↦ by
        let W := ⨆ m, U m
        let U' (i : ULift.{w} ℕ) : Opens ↥W := opensComapSubtype W (U i.down)
        have hdisj' : Pairwise (Disjoint on U') := fun i j hij ↦ by
          rw [Function.onFun, disjoint_iff]
          ext x
          simp only [SetLike.mem_coe, Opens.mem_inf, U', mem_opensComapSubtype,
            Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
          intro hi hj
          have hbot : (x : M) ∈ (U i.down ⊓ U j.down : Opens M) := ⟨hi, hj⟩
          rw [(hUdisj (fun h ↦ hij (ULift.ext h))).eq_bot] at hbot
          exact hbot
        have htop' : ⨆ i : ULift.{w} ℕ, U' i = ⊤ := by
          ext x
          simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true, U',
            mem_opensComapSubtype]
          obtain ⟨m, hm⟩ := Opens.mem_iSup.mp x.property
          exact ⟨ULift.up m, hm⟩
        have : Small.{v} (ULift.{w} ℕ) :=
          Small.mk ⟨ULift.{v} ℕ, ⟨Equiv.ulift.trans Equiv.ulift.symm⟩⟩
        exact quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_disjointUnion R k A U'
          hdisj' htop' fun i ↦
            quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R k A
              (opensSubtypeEquiv (I := I) (n := ∞) (le_iSup U i.down)).symm (hU i.down))
  exact quasiIso_cochainComplexMap_smoothSingularSubcomplex_ι_of_diffeomorph R k A
    (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm htop

/-- The natural isomorphism from smooth singular homology to singular homology induced by the
inclusion of smooth singular chains into continuous singular chains. -/
def smoothSingularHomologyIso
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C]
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (R : C) (n : ℕ) :
    ((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor.{w} C n).obj R).obj (TopCat.of M) :=
  @asIso _ _ _ _
    (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n)
    (by
      have := quasiIso_smoothSingularChainInclusion I R M
      exact (quasiIsoAt_iff_isIso_homologyMap
        (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n).mp
        (QuasiIso.quasiIsoAt n))

@[simp]
theorem smoothSingularHomologyIso_hom
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C]
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (R : C) (n : ℕ) :
    (smoothSingularHomologyIso I M R n).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) n := by
  dsimp only [smoothSingularHomologyIso, asIso_hom]
  rfl

/-- Naturality of `smoothSingularHomologyIso` under `C^∞` maps of manifolds. -/
@[reassoc]
theorem smoothSingularHomologyIso_hom_naturality
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (R : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (n : ℕ) :
    SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n ≫
        (smoothSingularHomologyIso J N R n).hom =
      (smoothSingularHomologyIso I M R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{w} C n).obj R).map
          (TopCat.ofHom ⟨f, hf.continuous⟩) := by
  simp only [smoothSingularHomologyIso_hom]
  change SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n ≫
      SSet.homologyMap (smoothSingularSubcomplex J N).ι R n =
    SSet.homologyMap (smoothSingularSubcomplex I M).ι R n ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) R n
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, smoothSingularSubcomplexMap_ι]

/-- Naturality of `(smoothSingularHomologyIso).inv` under `C^∞` maps of manifolds. -/
@[reassoc]
theorem smoothSingularHomologyIso_inv_naturality
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (R : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor.{w} C n).obj R).map
          (TopCat.ofHom ⟨f, hf.continuous⟩) ≫
        (smoothSingularHomologyIso J N R n).inv =
      (smoothSingularHomologyIso I M R n).inv ≫
        SSet.homologyMap (smoothSingularSubcomplexMap f hf) R n := by
  rw [Iso.comp_inv_eq, Category.assoc, smoothSingularHomologyIso_hom_naturality I J R hf n,
    Iso.inv_hom_id_assoc]

/-- Compatibility of `smoothSingularHomologyIso` with the smooth and singular Mayer–Vietoris
connecting morphisms. -/
@[reassoc]
theorem smoothSingularMayerVietorisδ_comp_smoothSingularHomologyIso_hom
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [HasExactColimitsOfShape (Discrete (ULift.{w} ℕ)) C] (R : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : (U : Set M) ∪ (V : Set M) = Set.univ)
    [SigmaCompactSpace ↥(U ⊓ V)] (n m : ℕ) (h : m + 1 = n := by lia) :
    smoothSingularMayerVietorisδ (I := I) R hUV n m h ≫
        (smoothSingularHomologyIso I ↥(U ⊓ V) R m).hom =
      (smoothSingularHomologyIso I M R n).hom ≫
        TopCat.mayerVietorisδ R U.isOpen V.isOpen hUV n m h := by
  rw [smoothSingularHomologyIso_hom, smoothSingularHomologyIso_hom]
  exact smoothSingularMayerVietorisδ_comp_homologyMap (I := I) R hUV n m h

/-- The natural isomorphism from singular cohomology to smooth singular cohomology induced by
restriction of singular cochains to smooth singular simplices. -/
def smoothSingularCohomologyIso
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C) (n : ℕ) :
    (TopCat.of M).singularCohomology R k A n ≅
      (((smoothSingularSubcomplex I M : SSet.{w}).chainComplex R).linearYonedaObj k A).homology n :=
  @asIso _ _ _ _
    (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A) (smoothSingularSubcomplex I M).ι) n)
    (by
      have := quasiIso_smoothSingularCochainRestriction I R k A M
      exact (quasiIsoAt_iff_isIso_homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSingularSubcomplex I M).ι) n).mp
        (QuasiIso.quasiIsoAt n))

@[simp]
theorem smoothSingularCohomologyIso_hom
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C) (n : ℕ) :
    (smoothSingularCohomologyIso I M R k A n).hom =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (smoothSingularSubcomplex I M).ι) n := by
  dsimp only [smoothSingularCohomologyIso, asIso_hom]

/-- Naturality of `smoothSingularCohomologyIso` under `C^∞` maps of manifolds. -/
@[reassoc]
theorem smoothSingularCohomologyIso_hom_naturality
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := A)
          (TopCat.ofHom ⟨f, hf.continuous⟩) n ≫
        (smoothSingularCohomologyIso I M R k A n).hom =
      (smoothSingularCohomologyIso J N R k A n).hom ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := A)
            (smoothSingularSubcomplexMap f hf)) n := by
  simp only [smoothSingularCohomologyIso_hom]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, smoothSingularSubcomplexMap_ι]

/-- Naturality of `(smoothSingularCohomologyIso).inv` under `C^∞` maps of manifolds. -/
@[reassoc]
theorem smoothSingularCohomologyIso_inv_naturality
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {M N : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {f : M → N} (hf : ContMDiff I J ∞ f) (n : ℕ) :
    HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R) (k := k) (M := A)
            (smoothSingularSubcomplexMap f hf)) n ≫
        (smoothSingularCohomologyIso I M R k A n).inv =
      (smoothSingularCohomologyIso J N R k A n).inv ≫
        TopCat.singularCohomologyMap (R := R) (k := k) (M := A)
          (TopCat.ofHom ⟨f, hf.continuous⟩) n := by
  rw [Iso.comp_inv_eq, Category.assoc, smoothSingularCohomologyIso_hom_naturality I J R k A hf n,
    Iso.inv_hom_id_assoc]

/-- Compatibility of `smoothSingularCohomologyIso` with the singular and smooth Mayer–Vietoris
connecting morphisms. -/
@[reassoc]
theorem singularCohomologyMayerVietorisδ_comp_smoothSingularCohomologyIso_hom
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hUV : (U : Set M) ∪ (V : Set M) = Set.univ)
    [SigmaCompactSpace ↥(U ⊓ V)] (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.singularCohomologyMayerVietorisδ R k A U.isOpen V.isOpen hUV n m h ≫
        (smoothSingularCohomologyIso I M R k A m).hom =
      (smoothSingularCohomologyIso I ↥(U ⊓ V) R k A n).hom ≫
        smoothSingularCohomologyMayerVietorisδ (I := I) R hUV k A n m h := by
  rw [smoothSingularCohomologyIso_hom, smoothSingularCohomologyIso_hom]
  exact singularCohomologyMayerVietorisδ_comp_homologyMap (I := I) R hUV k A n m h

end LeeSmoothingComparison

end Manifold.DeRham
