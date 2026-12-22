module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.RadicalFiltration
public import PaperLib.RingTheory.KrullSchmidt.Multiplicity
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.CompositionSeries.Multiplicity

import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Homology.Ext.DualNumbers
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian

/-!
# Foundations of $\tau$-Tilting Theory

Foundational module-theoretic notions for Adachi–Iyama–Reiten $\tau$-tilting theory over an
associative ring or finite-dimensional $k$-algebra $\Lambda$: indecomposable summand count `|M|`
and basic modules, `Fac(M)`, functorially finite torsion classes, torsion closure, left finite
modules, bricks, Ext-projectives, exhaustive projective/simple families, dimension vectors,
$\delta$-vectors, $g$-vectors, and concrete `[Nontrivial]` witnesses over `ℚ` and `DualNumber ℚ`.

## Main declarations

* `ModuleCat.numIndecSummands`, `ModuleCat.numIndecSummands_of_iso`,
  `ModuleCat.numIndecSummands_zero`, `ModuleCat.numIndecSummands_of_indecomposable`,
  `ModuleCat.numIndecSummands_biproduct_eq`, `ModuleCat.numIndecSummands_biprod_le`,
  `ModuleCat.numIndecSummands_biprod_eq_add_iff`, `ModuleCat.numIndecSummands_le_of_retract`,
  `ModuleCat.numIndecSummands_le_of_additiveClosure`,
  `ModuleCat.numIndecSummands_regular_eq_card_simples`.
* `ModuleCat.IsBasic`, `ModuleCat.isBasicModule_iff_exists_biproduct`,
  `ModuleCat.IsBasic.numIndecSummands_eq_summandCount`, `ModuleCat.exists_basic_version`,
  `ModuleCat.nonempty_iso_of_isBasicModule_of_additiveClosure_eq`.
* `ModuleCat.facClass`, `ModuleCat.IsFunctoriallyFiniteTorsionClass`,
  `ModuleCat.torsionClosure`, `ModuleCat.torsionClosure_eq_facClass_of_isTauRigid`,
  `ModuleCat.IsLeftFiniteModule`.
* `ModuleCat.IsBrick`, `ModuleCat.IsBrick.divisionRingEnd`, `ModuleCat.IsBrick.indecomposable`,
  `ModuleCat.IsBrick.of_simple`, `ModuleCat.IsBrick.of_radBrick`.
* `ModuleCat.IsExtProjectiveIn`, `ModuleCat.IsTauRigid.isExtProjectiveIn_facClass`.
* `ModuleCat.exists_exhaustive_indecProj_simple_family`, `ModuleCat.dimVector`,
  `ModuleCat.deltaVector`, `ModuleCat.gVector`.

## Source correspondence

Foundational infrastructure for Adachi–Iyama–Reiten $\tau$-tilting theory.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

/-! ### 1. Number of Non-Isomorphic Indecomposable Direct Summands -/

section NumIndecSummands

variable {Λ : Type u} [Ring Λ]

/-- The object property of indecomposable direct summands (retracts) of `M` in `ModuleCat.{u} Λ`. -/
def indecSummandProp (M : ModuleCat.{u} Λ) : ObjectProperty (ModuleCat.{u} Λ) :=
  fun N ↦ Indecomposable N ∧ Nonempty (Retract N M)
lemma indecSummandProp_def (M : ModuleCat.{u} Λ) :
    indecSummandProp M = fun N ↦ Indecomposable N ∧ Nonempty (Retract N M) := rfl
@[simp, grind =] lemma indecSummandProp_iff (M N : ModuleCat.{u} Λ) :
    indecSummandProp M N ↔ Indecomposable N ∧ Nonempty (Retract N M) := Iff.rfl

/-- The number `|M|` of isomorphism classes of indecomposable direct summands of `M`. -/
noncomputable def numIndecSummands (M : ModuleCat.{u} Λ) : ℕ :=
  Nat.card (Skeleton (indecSummandProp M).FullSubcategory)
lemma numIndecSummands_def (M : ModuleCat.{u} Λ) :
    numIndecSummands M = Nat.card (Skeleton (indecSummandProp M).FullSubcategory) := rfl

private lemma indecSummandProp_of_iso {M M' : ModuleCat.{u} Λ} (e : M ≅ M') :
    indecSummandProp M = indecSummandProp M' := by
  ext N; exact and_congr_right fun _ ↦
    ⟨fun ⟨r⟩ ↦ ⟨r.trans e.retract⟩, fun ⟨r⟩ ↦ ⟨r.trans e.symm.retract⟩⟩
private lemma indecSummandProp_le_of_retract {M N : ModuleCat.{u} Λ} (r : Retract M N) :
    indecSummandProp M ≤ indecSummandProp N := fun _ ⟨hX, ⟨rX⟩⟩ ↦ ⟨hX, ⟨rX.trans r⟩⟩
private noncomputable def skeletonIncl {P Q : ObjectProperty (ModuleCat.{u} Λ)} (hPQ : P ≤ Q) :
    Skeleton P.FullSubcategory → Skeleton Q.FullSubcategory :=
  (ObjectProperty.ιOfLE hPQ).mapSkeleton.obj
private lemma skeletonIncl_injective {P Q : ObjectProperty (ModuleCat.{u} Λ)} (hPQ : P ≤ Q) :
    Function.Injective (skeletonIncl hPQ) := fun x y hxy ↦ by
  rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at hxy ⊢
  rw [skeletonIncl, Functor.mapSkeleton_obj_toSkeleton, Functor.mapSkeleton_obj_toSkeleton,
    toSkeleton_eq_toSkeleton_iff] at hxy
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(ObjectProperty.ιOfLE hPQ).preimageIso hxy.some⟩

/-- Isomorphic modules have the same number of non-isomorphic indecomposable direct summands. -/
theorem numIndecSummands_of_iso {M N : ModuleCat.{u} Λ} (e : M ≅ N) :
    numIndecSummands M = numIndecSummands N := by
  rw [numIndecSummands_def, numIndecSummands_def, indecSummandProp_of_iso e]

/-- The zero module has `0` indecomposable direct summands. -/
@[simp, grind =] theorem numIndecSummands_zero : numIndecSummands (0 : ModuleCat.{u} Λ) = 0 := by
  rw [numIndecSummands_def]
  have : IsEmpty (Skeleton (indecSummandProp (0 : ModuleCat.{u} Λ)).FullSubcategory) :=
    ⟨fun x ↦ let ⟨hN, ⟨r⟩⟩ := ((fromSkeleton _).obj x).property
      hN.1 ((IsZero.iff_id_eq_zero _).mpr <| by
        rw [← r.retract, (isZero_zero _).eq_of_tgt r.i 0, zero_comp])⟩
  exact Nat.card_of_isEmpty

/-- A zero object has `0` indecomposable direct summands. -/
theorem numIndecSummands_of_isZero {M : ModuleCat.{u} Λ} (hM : IsZero M) :
    numIndecSummands M = 0 :=
  (numIndecSummands_of_iso (hM.iso (isZero_zero _))).trans numIndecSummands_zero

/-- An indecomposable module has exactly `1` isomorphism class of indecomposable direct summands. -/
theorem numIndecSummands_of_indecomposable {M : ModuleCat.{u} Λ} (hM : Indecomposable M) :
    numIndecSummands M = 1 := by
  rw [numIndecSummands_def]
  have : Unique (Skeleton (indecSummandProp M).FullSubcategory) :=
    { default := toSkeleton ⟨M, hM, ⟨Retract.refl M⟩⟩
      uniq := fun x ↦ by
        rw [← toSkeleton_fromSkeleton_obj x, toSkeleton_eq_toSkeleton_iff]
        set X := (fromSkeleton _).obj x; obtain ⟨hX, ⟨r⟩⟩ := X.property
        have hidem : (r.r ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ r.i := by
          rw [Category.assoc, ← Category.assoc r.i r.r r.i, r.retract, Category.id_comp]
        have hne0 : r.r ≫ r.i ≠ 0 := fun h0 ↦ hX.1 ((IsZero.iff_id_eq_zero X.obj).mpr <| by
          calc 𝟙 X.obj = (r.i ≫ r.r) ≫ r.i ≫ r.r := by rw [r.retract, Category.id_comp]
            _ = r.i ≫ (r.r ≫ r.i) ≫ r.r := by simp only [Category.assoc]
            _ = 0 := by rw [h0, zero_comp, comp_zero])
        have hri := ((TauCeti.indecomposable_iff_idempotent_eq_zero_or_id).mp hM).2 _ hidem
          |>.resolve_left hne0
        exact ⟨ObjectProperty.isoMk _ ⟨r.i, r.r, r.retract, hri⟩⟩ }
  exact Nat.card_unique

end NumIndecSummands

section FinDimIndecSummands

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

private lemma mono_of_retract {X M : ModuleCat.{u} Λ} (r : Retract X M) : Mono r.i :=
  ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
private lemma finiteDimensional_of_retract {X M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    (r : Retract X M) : FiniteDimensional k X :=
  have := mono_of_retract r; (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])
private lemma finiteDimensional_biprod (M N : ModuleCat.{u} Λ) [FiniteDimensional k M]
    [FiniteDimensional k N] : FiniteDimensional k (M ⊞ N : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
    ((finDimProp_iff k Λ M).mpr inferInstance) ((finDimProp_iff k Λ N).mpr inferInstance))
private lemma finiteDimensional_biproduct {n : ℕ} {U : Fin n → ModuleCat.{u} Λ}
    (hfin : ∀ i, FiniteDimensional k (U i)) : FiniteDimensional k (biproduct U : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp (prop_biproduct_fin U fun i ↦ (finDimProp_iff k Λ _).mpr (hfin i))
private lemma exists_iso_summand_of_retract_biproduct_finDim {n : ℕ}
    {U : Fin n → ModuleCat.{u} Λ} (hfin : ∀ i, FiniteDimensional k (U i))
    (hind : ∀ i, Indecomposable (U i)) {X : ModuleCat.{u} Λ} (hX : Indecomposable X)
    (r : Retract X (biproduct U)) : ∃ i : Fin n, Nonempty (X ≅ U i) := by
  have := finiteDimensional_biproduct hfin; have := finiteDimensional_of_retract (k := k) r
  exact exists_iso_summand_of_retract_biproduct (k := k) hind hX r.i r.r r.retract
private lemma exists_finDim_indecomposable_iso_biproduct (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] : ∃ (n : ℕ) (Q : Fin n → ModuleCat.{u} Λ),
      (∀ i, FiniteDimensional k (Q i)) ∧ (∀ i, Indecomposable (Q i)) ∧
      Nonempty (M ≅ biproduct Q) := by
  have : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  obtain ⟨n, Q, hQind, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
  exact ⟨n, Q, fun i ↦ finiteDimensional_of_retract (k := k)
    { i := biproduct.ι Q i ≫ e.inv, r := e.hom ≫ biproduct.π Q i, retract := by simp },
    hQind, ⟨e⟩⟩

/-- For a finite pairwise non-isomorphic family `U : Fin r → ModuleCat.{u} Λ` of finite-dimensional
indecomposable modules, `numIndecSummands (biproduct U) = r`. -/
theorem numIndecSummands_biproduct_eq {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hfin : ∀ i, FiniteDimensional k (U i)) (hind : ∀ i, Indecomposable (U i))
    (hneq : ∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) :
    numIndecSummands (biproduct U) = r := by
  rw [numIndecSummands_def]
  let f : Fin r → Skeleton (indecSummandProp (biproduct U)).FullSubcategory := fun i ↦
    toSkeleton ⟨U i, hind i, ⟨{ i := biproduct.ι U i, r := biproduct.π U i }⟩⟩
  have hbij : Function.Bijective f := ⟨fun i j hij ↦ by
    rw [toSkeleton_eq_toSkeleton_iff] at hij
    by_contra hne; exact hneq i j hne ⟨(indecSummandProp (biproduct U)).ι.mapIso hij.some⟩,
    fun x ↦ by
      set X := (fromSkeleton _).obj x; obtain ⟨hXind, ⟨rX⟩⟩ := X.property
      obtain ⟨i, ⟨e⟩⟩ := exists_iso_summand_of_retract_biproduct_finDim (k := k) hfin hind hXind rX
      exact ⟨i, by rw [← toSkeleton_fromSkeleton_obj x, toSkeleton_eq_toSkeleton_iff]
                   exact ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩
  simpa using (Nat.card_eq_of_bijective f hbij).symm

private lemma finite_skeleton_indecSummandProp (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    Finite (Skeleton (indecSummandProp M).FullSubcategory) := by
  obtain ⟨n, Q, hQfin, hQind, ⟨e⟩⟩ := exists_finDim_indecomposable_iso_biproduct (k := k) M
  let rQ (i : Fin n) : Retract (Q i) M :=
    { i := biproduct.ι Q i ≫ e.inv, r := e.hom ≫ biproduct.π Q i, retract := by simp }
  refine Finite.of_surjective (fun i : Fin n ↦ (toSkeleton ⟨Q i, hQind i, ⟨rQ i⟩⟩ :
    Skeleton (indecSummandProp M).FullSubcategory)) fun x ↦ ?_
  set X := (fromSkeleton _).obj x; obtain ⟨hXind, ⟨rX⟩⟩ := X.property
  obtain ⟨i, ⟨eXi⟩⟩ := exists_iso_summand_of_retract_biproduct_finDim (k := k) hQfin hQind hXind
    (rX.trans e.retract)
  exact ⟨i, by rw [← toSkeleton_fromSkeleton_obj x, toSkeleton_eq_toSkeleton_iff]
               exact ⟨ObjectProperty.isoMk _ eXi.symm⟩⟩

private lemma retract_biprod_or {M N X : ModuleCat.{u} Λ} [FiniteDimensional k M]
    [FiniteDimensional k N] (hX : Indecomposable X) (r : Retract X (M ⊞ N)) :
    Nonempty (Retract X M) ∨ Nonempty (Retract X N) := by
  have := finiteDimensional_biprod (k := k) M N; have := finiteDimensional_of_retract (k := k) r
  have := isLocalRing_end_of_indecomposable (k := k) hX
  let f₁ : X ⟶ X := r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r
  let f₂ : X ⟶ X := r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r
  have h1 : f₁ + f₂ = 𝟙 X := by
    calc f₁ + f₂ = r.i ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r.r := by
            simp only [f₁, f₂, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = 𝟙 X := by rw [biprod.total, Category.id_comp, r.retract]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (End.ext h1 : End.of f₁ + End.of f₂ = 1) with
    hu | hu
  · left; have : IsIso f₁ := (isUnit_end_iff_isIso f₁).mp hu
    exact ⟨{ i := r.i ≫ biprod.fst, r := biprod.inl ≫ r.r ≫ inv f₁,
             retract := by simp only [Category.assoc]; exact IsIso.hom_inv_id f₁ }⟩
  · right; have : IsIso f₂ := (isUnit_end_iff_isIso f₂).mp hu
    exact ⟨{ i := r.i ≫ biprod.snd, r := biprod.inr ≫ r.r ≫ inv f₂,
             retract := by simp only [Category.assoc]; exact IsIso.hom_inv_id f₂ }⟩

private noncomputable def biprodSkeletonSurj (M N : ModuleCat.{u} Λ) :
    Skeleton (indecSummandProp M).FullSubcategory ⊕ Skeleton (indecSummandProp N).FullSubcategory →
      Skeleton (indecSummandProp (M ⊞ N)).FullSubcategory :=
  Sum.elim (skeletonIncl (indecSummandProp_le_of_retract { i := biprod.inl, r := biprod.fst }))
    (skeletonIncl (indecSummandProp_le_of_retract { i := biprod.inr, r := biprod.snd }))

private lemma biprodSkeletonSurj_surjective (M N : ModuleCat.{u} Λ) [FiniteDimensional k M]
    [FiniteDimensional k N] : Function.Surjective (biprodSkeletonSurj M N) := fun x ↦ by
  set X := (fromSkeleton _).obj x; obtain ⟨hXind, ⟨rX⟩⟩ := X.property
  rcases retract_biprod_or (k := k) hXind rX with hM | hN
  · exact ⟨Sum.inl (toSkeleton ⟨X.obj, hXind, hM⟩), by
      change (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton _) = x
      rw [Functor.mapSkeleton_obj_toSkeleton, ← toSkeleton_fromSkeleton_obj x,
        toSkeleton_eq_toSkeleton_iff]; exact ⟨Iso.refl _⟩⟩
  · exact ⟨Sum.inr (toSkeleton ⟨X.obj, hXind, hN⟩), by
      change (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton _) = x
      rw [Functor.mapSkeleton_obj_toSkeleton, ← toSkeleton_fromSkeleton_obj x,
        toSkeleton_eq_toSkeleton_iff]; exact ⟨Iso.refl _⟩⟩

/-- Subadditivity of `numIndecSummands` under binary biproducts of finite-dimensional modules. -/
theorem numIndecSummands_biprod_le (M N : ModuleCat.{u} Λ) [FiniteDimensional k M]
    [FiniteDimensional k N] :
    numIndecSummands (M ⊞ N) ≤ numIndecSummands M + numIndecSummands N := by
  have := finite_skeleton_indecSummandProp (k := k) M
  have := finite_skeleton_indecSummandProp (k := k) N
  rw [numIndecSummands_def, numIndecSummands_def, numIndecSummands_def, ← Nat.card_sum]
  exact Nat.card_le_card_of_surjective _ (biprodSkeletonSurj_surjective (k := k) M N)

private lemma retract_of_biprodSkeletonSurj_eq {M N : ModuleCat.{u} Λ}
    (a : Skeleton (indecSummandProp M).FullSubcategory)
    (b : Skeleton (indecSummandProp N).FullSubcategory)
    (hab : biprodSkeletonSurj M N (Sum.inl a) = biprodSkeletonSurj M N (Sum.inr b)) :
    Nonempty (Retract ((fromSkeleton _).obj a).obj N) := by
  rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab
  change (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton _) =
    (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton _) at hab
  rw [Functor.mapSkeleton_obj_toSkeleton, Functor.mapSkeleton_obj_toSkeleton,
    toSkeleton_eq_toSkeleton_iff] at hab
  exact ⟨((indecSummandProp (M ⊞ N)).ι.mapIso hab.some).retract.trans
    ((fromSkeleton _).obj b).property.2.some⟩

/-- For finite-dimensional `M` and `N`, `|M ⊞ N| = |M| + |N|` if and only if `M` and `N` share no
indecomposable direct summand up to isomorphism. -/
theorem numIndecSummands_biprod_eq_add_iff (M N : ModuleCat.{u} Λ) [FiniteDimensional k M]
    [FiniteDimensional k N] :
    numIndecSummands (M ⊞ N) = numIndecSummands M + numIndecSummands N ↔
      ∀ X : ModuleCat.{u} Λ, Indecomposable X →
        Nonempty (Retract X M) → Nonempty (Retract X N) → False := by
  classical
  have := finiteDimensional_biprod (k := k) M N
  have := finite_skeleton_indecSummandProp (k := k) M
  have := finite_skeleton_indecSummandProp (k := k) N
  have := finite_skeleton_indecSummandProp (k := k) (M ⊞ N)
  let _ := Fintype.ofFinite (Skeleton (indecSummandProp M).FullSubcategory)
  let _ := Fintype.ofFinite (Skeleton (indecSummandProp N).FullSubcategory)
  let _ := Fintype.ofFinite (Skeleton (indecSummandProp (M ⊞ N)).FullSubcategory)
  have hsurj := biprodSkeletonSurj_surjective (k := k) M N
  have hcard_eq : numIndecSummands (M ⊞ N) = numIndecSummands M + numIndecSummands N ↔
      Function.Injective (biprodSkeletonSurj M N) := by
    rw [numIndecSummands_def, numIndecSummands_def, numIndecSummands_def, ← Nat.card_sum,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨fun h ↦ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, h.symm⟩).1,
      fun hinj ↦ (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm⟩
  rw [hcard_eq]
  refine ⟨fun hinj X hXind hM hN ↦ Sum.inl_ne_inr (hinj <| by
    change (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton ⟨X, hXind, hM⟩) =
      (ObjectProperty.ιOfLE _).mapSkeleton.obj (toSkeleton ⟨X, hXind, hN⟩)
    rw [Functor.mapSkeleton_obj_toSkeleton, Functor.mapSkeleton_obj_toSkeleton,
      toSkeleton_eq_toSkeleton_iff]; exact ⟨Iso.refl _⟩), fun hdisj a b hab ↦ ?_⟩
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (skeletonIncl_injective _ hab)
  · exact (hdisj _ ((fromSkeleton _).obj a).property.1 ((fromSkeleton _).obj a).property.2
      (retract_of_biprodSkeletonSurj_eq a b hab)).elim
  · exact (hdisj _ ((fromSkeleton _).obj b).property.1 ((fromSkeleton _).obj b).property.2
      (retract_of_biprodSkeletonSurj_eq b a hab.symm)).elim
  · exact congrArg Sum.inr (skeletonIncl_injective _ hab)

/-- If `M` is a retract of a finite-dimensional module `N`, then `|M| ≤ |N|`. -/
theorem numIndecSummands_le_of_retract {M N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (h : Nonempty (Retract M N)) : numIndecSummands M ≤ numIndecSummands N := by
  have := finite_skeleton_indecSummandProp (k := k) N
  rw [numIndecSummands_def, numIndecSummands_def]
  exact Nat.card_le_card_of_injective _
    (skeletonIncl_injective (indecSummandProp_le_of_retract h.some))

private lemma retract_of_retract_biproduct_const {N X : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (hX : Indecomposable X) {d : ℕ} (r : Retract X (biproduct (fun _ : Fin d ↦ N))) :
    Nonempty (Retract X N) := by
  let F : Fin d → ModuleCat.{u} Λ := fun _ ↦ N
  have := finiteDimensional_biproduct (k := k) (U := F) fun _ ↦ inferInstance
  have := finiteDimensional_of_retract (k := k) r
  have := isLocalRing_end_of_indecomposable (k := k) hX
  let f : Fin d → (X ⟶ X) := fun i ↦ (r.i ≫ biproduct.π F i) ≫ (biproduct.ι F i ≫ r.r)
  have h1 : ∑ i : Fin d, f i = 𝟙 X := by
    calc ∑ i : Fin d, f i
        = r.i ≫ (∑ i : Fin d, biproduct.π F i ≫ biproduct.ι F i) ≫ r.r := by
            simp only [f, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, r.retract]
  have hsum : ∑ i : Fin d, End.of (f i) = 1 := by
    apply End.ext
    have hfold : (∑ i : Fin d, End.of (f i)).asHom = ∑ i : Fin d, f i := by
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => rfl | cons a s ha ih => simp
    rw [hfold, h1]; rfl
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)
  have : IsIso (f i) := (isUnit_end_iff_isIso (f i)).mp hi
  exact ⟨{ i := r.i ≫ biproduct.π F i, r := (biproduct.ι F i ≫ r.r) ≫ inv (f i),
           retract := by
             calc (r.i ≫ biproduct.π F i) ≫ ((biproduct.ι F i ≫ r.r) ≫ inv (f i))
                 = f i ≫ inv (f i) := by simp only [f, Category.assoc]
               _ = 𝟙 X := IsIso.hom_inv_id (f i) }⟩

/-- If `M ∈ add(N)` with `N` finite-dimensional, then `|M| ≤ |N|`. -/
theorem numIndecSummands_le_of_additiveClosure {M N : ModuleCat.{u} Λ} [FiniteDimensional k N]
    (h : TauCeti.additiveClosure N M) : numIndecSummands M ≤ numIndecSummands N := by
  obtain ⟨d, ⟨rMN⟩⟩ := TauCeti.additiveClosure_iff.mp h
  have hle : indecSummandProp M ≤ indecSummandProp N := fun X ⟨hXind, ⟨rXM⟩⟩ ↦
    ⟨hXind, retract_of_retract_biproduct_const (k := k) hXind (rXM.trans rMN)⟩
  have := finite_skeleton_indecSummandProp (k := k) N
  rw [numIndecSummands_def, numIndecSummands_def]
  exact Nat.card_le_card_of_injective _ (skeletonIncl_injective hle)

private lemma finiteDimensional_of_moduleCat_finite [FiniteDimensional k Λ] (X : ModuleCat.{u} Λ)
    [Module.Finite Λ X] :
    @FiniteDimensional k X _ X.isAddCommGroup (ModuleCat.moduleOfAlgebraModule X) := by
  let : Module k X := ModuleCat.moduleOfAlgebraModule X
  let : IsScalarTower k Λ X := ModuleCat.isScalarTower_of_algebra_moduleCat X
  exact Module.Finite.trans Λ X

private lemma exists_retract_regular_of_indecProj [FiniteDimensional k Λ]
    {P : ModuleCat.{u} Λ} [FiniteDimensional k P] [Projective P] (hP : Indecomposable P) :
    Nonempty (Retract P (ModuleCat.of Λ Λ)) := by
  let R : ModuleCat.{u} Λ := ModuleCat.of Λ Λ
  have hR : @FiniteDimensional k R _ R.isAddCommGroup (ModuleCat.moduleOfAlgebraModule R) :=
    finiteDimensional_of_moduleCat_finite (k := k) R
  have : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := P)
  let π : (⨁ fun _ : Fin d ↦ R) ⟶ P :=
    biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ P (s i))
  have hEpi : Epi π := (ModuleCat.epi_iff_surjective π).mpr fun x ↦ by
    have hx : x ∈ Submodule.span Λ (Set.range s) := hs.symm ▸ Submodule.mem_top
    rw [← Finsupp.range_linearCombination] at hx; obtain ⟨c, rfl⟩ := hx
    refine ⟨∑ i : Fin d, (biproduct.ι (fun _ : Fin d ↦ R) i).hom (c i), ?_⟩
    simp only [Finsupp.linearCombination_apply]
    change π.hom (∑ i : Fin d, (biproduct.ι (fun _ : Fin d ↦ R) i).hom (c i)) =
      Finsupp.sum c fun i a ↦ a • s i
    rw [map_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (biproduct.ι (fun _ : Fin d ↦ R) i ≫ π).hom (c i) = c i • s i
    rw [biproduct.ι_desc]; exact LinearMap.toSpanSingleton_apply Λ P (s i) (c i)
  exact @retract_of_retract_biproduct_const k Λ _ _ _ R P hR hP d
    ⟨Projective.factorThru (𝟙 P) π, π, Projective.factorThru_comp (𝟙 P) π⟩

/-- `|Λ|` equals the length `n` of any exhaustive pairwise non-isomorphic family of indecomposable
finitely generated projective `Λ`-modules. -/
theorem numIndecSummands_regular_eq_card_indecProj [FiniteDimensional k Λ] {n : ℕ}
    (P : Fin n → ModuleCat.{u} Λ) (hPfin : ∀ i, FiniteDimensional k (P i))
    (hPproj : ∀ i, Projective (P i)) (hPind : ∀ i, Indecomposable (P i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (P i ≅ P j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ P i)) :
    numIndecSummands (ModuleCat.of Λ Λ) = n := by
  let R : ModuleCat.{u} Λ := ModuleCat.of Λ Λ
  have hR : @FiniteDimensional k R _ R.isAddCommGroup (ModuleCat.moduleOfAlgebraModule R) :=
    finiteDimensional_of_moduleCat_finite (k := k) R
  rw [numIndecSummands_def]
  let f : Fin n → Skeleton (indecSummandProp R).FullSubcategory := fun i ↦
    let _ := hPfin i; let _ := hPproj i
    toSkeleton ⟨P i, hPind i, exists_retract_regular_of_indecProj (k := k) (hPind i)⟩
  have hbij : Function.Bijective f := ⟨fun i j hij ↦ by
    rw [toSkeleton_eq_toSkeleton_iff] at hij
    by_contra hne; exact hPneq i j hne ⟨(indecSummandProp R).ι.mapIso hij.some⟩,
    fun x ↦ by
      set Q := (fromSkeleton _).obj x; obtain ⟨hQind, ⟨rQ⟩⟩ := Q.property
      obtain ⟨i, ⟨e⟩⟩ := hPexh Q.obj (@finiteDimensional_of_retract k Λ _ _ _ Q.obj R hR rQ)
        rQ.projective hQind
      exact ⟨i, by rw [← toSkeleton_fromSkeleton_obj x, toSkeleton_eq_toSkeleton_iff]
                   exact ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩
  simpa using (Nat.card_eq_of_bijective f hbij).symm

end FinDimIndecSummands

/-! ### 2. Basic Modules -/

section BasicModules

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- An Artinian module `M` in `ModuleCat.{u} Λ` is **basic** if every indecomposable `Λ`-module
occurs in `M` with Krull–Schmidt multiplicity at most `1`. -/
def IsBasic (M : ModuleCat.{u} Λ) [IsArtinian Λ M] : Prop :=
  ∀ N : ModuleCat.{u} Λ, Indecomposable N → TauCeti.indecomposableMultiplicity Λ M N ≤ 1
lemma isBasic_def (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    IsBasic M =
      (∀ N : ModuleCat.{u} Λ, Indecomposable N → TauCeti.indecomposableMultiplicity Λ M N ≤ 1) :=
  rfl
@[simp, grind =] lemma isBasic_iff (M : ModuleCat.{u} Λ) [IsArtinian Λ M] :
    IsBasic M ↔
      ∀ N : ModuleCat.{u} Λ, Indecomposable N → TauCeti.indecomposableMultiplicity Λ M N ≤ 1 :=
  Iff.rfl
theorem IsBasic.of_iso {M M' : ModuleCat.{u} Λ} [IsNoetherian Λ M] [IsArtinian Λ M]
    [IsArtinian Λ M'] (hM : IsBasic M) (e : M ≅ M') : IsBasic M' := fun N hN ↦ by
  simpa [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (A := Λ) (N := N) e.toLinearEquiv]
    using hM N hN
theorem isBasic_zero [IsArtinian Λ (0 : ModuleCat.{u} Λ)] :
    IsBasic (0 : ModuleCat.{u} Λ) := fun _ _ ↦ by
  have : Subsingleton (0 : ModuleCat.{u} Λ) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  simp
theorem IsBasic.of_indecomposable {M : ModuleCat.{u} Λ} [IsArtinian Λ M]
    (hM : Indecomposable M) : IsBasic M := fun N _ ↦ by
  have hMind := (TauCeti.indecomposable_iff_isIndecomposableModule M).mp hM
  by_cases h : Nonempty (M ≃ₗ[Λ] N)
  · rw [TauCeti.indecomposableMultiplicity_self hMind h.some]
  · rw [TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hMind
      (not_nonempty_iff.mp h)]; exact Nat.zero_le 1
theorem IsBasic.of_retract {M N : ModuleCat.{u} Λ} [IsNoetherian Λ N] [IsArtinian Λ N]
    [IsArtinian Λ M] (hN : IsBasic N) (r : Retract M N) : IsBasic M := fun X hX ↦ by
  have := mono_of_retract r
  have : IsNoetherian Λ M := isNoetherian_of_injective r.i.hom
    ((ModuleCat.mono_iff_injective r.i).mp inferInstance)
  have hadd := TauCeti.indecomposableMultiplicity_eq_add_of_exact_of_rightInverse
    (A := Λ) (N := X) (f := (LinearMap.ker r.r.hom).subtype) (g := r.r.hom) (σ := r.i.hom)
    (LinearMap.ker r.r.hom).injective_subtype (LinearMap.exact_subtype_ker_map r.r.hom)
    (fun x ↦ ConcreteCategory.congr_hom r.retract x)
  have := hN X hX; omega

/-- For a finite-dimensional module `M`, `IsBasic M` holds if and only if `M` is isomorphic to
a finite biproduct of pairwise non-isomorphic indecomposable modules. -/
theorem isBasicModule_iff_exists_biproduct (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
    IsBasic M ↔
      ∃ (r : ℕ) (U : Fin r → ModuleCat.{u} Λ),
        (∀ i, Indecomposable (U i)) ∧ (∀ i j, i ≠ j → ¬ Nonempty (U i ≅ U j)) ∧
        Nonempty (M ≅ biproduct U) := by
  classical
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  constructor
  · intro hbasic
    obtain ⟨r, U, hUind, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
    refine ⟨r, U, hUind, fun i j hij ⟨eij⟩ ↦ ?_, ⟨e⟩⟩
    have hmul := Module.indecomposableMultiplicity_eq_natCard_of_directSum (A := Λ) (M := M)
      (N := U i) (e.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv U))
      (fun l ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (U l)).mp (hUind l))
    have hle1 : Nat.card {l : Fin r // Nonempty ((U l : Type u) ≃ₗ[Λ] U i)} ≤ 1 :=
      hmul ▸ hbasic (U i) (hUind i)
    let a : {l : Fin r // Nonempty ((U l : Type u) ≃ₗ[Λ] U i)} := ⟨i, ⟨LinearEquiv.refl Λ _⟩⟩
    let b : {l : Fin r // Nonempty ((U l : Type u) ≃ₗ[Λ] U i)} := ⟨j, ⟨eij.symm.toLinearEquiv⟩⟩
    have hab : a ≠ b := fun h ↦ hij (congrArg Subtype.val h)
    have htwo : 2 ≤ Nat.card {l : Fin r // Nonempty ((U l : Type u) ≃ₗ[Λ] U i)} := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_pair hab]
      exact Finset.card_le_univ ({a, b} : Finset _)
    omega
  · rintro ⟨r, U, hUind, hUneq, ⟨e⟩⟩ N hN
    rw [Module.indecomposableMultiplicity_eq_natCard_of_directSum (A := Λ) (M := M) (N := N)
      (e.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv U))
      (fun l ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (U l)).mp (hUind l)),
      Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun ⟨i, ⟨ei⟩⟩ ⟨j, ⟨ej⟩⟩ ↦ Subtype.ext <| by
        by_contra hij; exact hUneq i j hij ⟨(ei.trans ej.symm).toModuleIso⟩⟩

/-- A finite-dimensional module `M` is basic if and only if `|M|` equals its total number of
indecomposable summands (counted with multiplicity). -/
theorem isBasicModule_iff_numIndecSummands_eq_summandCount (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] :
    let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
    IsBasic M ↔ numIndecSummands M = Module.indecomposableSummandCount Λ M := by
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  constructor
  · intro hbasic
    obtain ⟨r, U, hUind, hUneq, ⟨e⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) M).mp hbasic
    have hUfin : ∀ i, FiniteDimensional k (U i) := fun i ↦ finiteDimensional_of_retract (k := k)
      { i := biproduct.ι U i ≫ e.inv, r := e.hom ≫ biproduct.π U i, retract := by simp }
    have hnum := (numIndecSummands_of_iso e).trans
      (numIndecSummands_biproduct_eq (k := k) U hUfin hUind hUneq)
    have hcnt : Module.indecomposableSummandCount Λ M = r := by
      simpa using (Module.natCard_eq_indecomposableSummandCount_of_directSum (A := Λ) (M := M)
        (e.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv U))
        (fun i ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (U i)).mp (hUind i))).symm
    exact hnum.trans hcnt.symm
  · intro heq
    obtain ⟨n, Q, hQfin, hQind, ⟨e⟩⟩ := exists_finDim_indecomposable_iso_biproduct (k := k) M
    obtain ⟨r, U, hUsub, hQtoU, hUneq⟩ := exists_dedup_indecomposables Q
    have hUfin : ∀ i, FiniteDimensional k (U i) := fun i ↦ let ⟨a, ha⟩ := hUsub i; ha ▸ hQfin a
    have hUind : ∀ i, Indecomposable (U i) := fun i ↦ let ⟨a, ha⟩ := hUsub i; ha ▸ hQind a
    have hcnt : Module.indecomposableSummandCount Λ M = n := by
      simpa using (Module.natCard_eq_indecomposableSummandCount_of_directSum (A := Λ) (M := M)
        (e.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv Q))
        (fun a ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (Q a)).mp (hQind a))).symm
    have hprop : indecSummandProp M = indecSummandProp (biproduct U) := by
      ext X; simp only [indecSummandProp_iff]
      refine and_congr_right fun hX ↦ ⟨fun ⟨rXM⟩ ↦ ?_, fun ⟨rXU⟩ ↦ ?_⟩
      · obtain ⟨a, ⟨eXa⟩⟩ := exists_iso_summand_of_retract_biproduct_finDim (k := k) hQfin hQind hX
          (rXM.trans e.retract)
        obtain ⟨i, ⟨eai⟩⟩ := hQtoU a
        exact ⟨{ i := eXa.hom ≫ eai.hom ≫ biproduct.ι U i,
                 r := biproduct.π U i ≫ eai.inv ≫ eXa.inv, retract := by simp }⟩
      · obtain ⟨i, ⟨eXi⟩⟩ := exists_iso_summand_of_retract_biproduct_finDim (k := k) hUfin hUind hX
          rXU
        obtain ⟨a, ha⟩ := hUsub i
        exact ⟨{ i := eXi.hom ≫ eqToHom ha ≫ biproduct.ι Q a ≫ e.inv,
                 r := e.hom ≫ biproduct.π Q a ≫ eqToHom ha.symm ≫ eXi.inv, retract := by simp }⟩
    have hrn : r = n :=
      (by rw [numIndecSummands_def, hprop, ← numIndecSummands_def]
          exact numIndecSummands_biproduct_eq (k := k) U hUfin hUind hUneq :
            numIndecSummands M = r).symm.trans (heq.trans hcnt)
    choose idx hidx using hQtoU
    have hsurj : Function.Surjective idx := fun i ↦ let ⟨a, ha⟩ := hUsub i
      ⟨a, by by_contra hne; exact hUneq _ _ hne ⟨(hidx a).some.symm ≪≫ eqToIso ha.symm⟩⟩
    have hinj := ((Fintype.bijective_iff_surjective_and_card idx).mpr ⟨hsurj, by simp [hrn]⟩).1
    refine (isBasicModule_iff_exists_biproduct (k := k) M).mpr ⟨n, Q, hQind, ?_, ⟨e⟩⟩
    intro a b hab ⟨eab⟩
    have hidx_eq : idx a = idx b := by
      by_contra hne
      exact hUneq _ _ hne ⟨(hidx a).some.symm ≪≫ eab ≪≫ (hidx b).some⟩
    exact hab (hinj hidx_eq)

theorem IsBasic.numIndecSummands_eq_summandCount {M : ModuleCat.{u} Λ}
    [FiniteDimensional k M]
    (hM : let : IsArtinian Λ M := isArtinian_of_tower k inferInstance; IsBasic M) :
    let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
    numIndecSummands M = Module.indecomposableSummandCount Λ M :=
  (isBasicModule_iff_numIndecSummands_eq_summandCount (k := k) M).mp hM

private lemma indecomposableMultiplicity_pos_iff_retract {M X : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (hX : Indecomposable X) :
    let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
    0 < TauCeti.indecomposableMultiplicity Λ M X ↔ Nonempty (Retract X M) := by
  dsimp only
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  have hXind := (TauCeti.indecomposable_iff_isIndecomposableModule X).mp hX
  rw [Module.indecomposableMultiplicity_pos_iff_exists_prod]
  refine ⟨fun ⟨_, K, ⟨e⟩⟩ ↦ ?_, fun ⟨r⟩ ↦ ⟨hXind, ?_⟩⟩
  · let eCat : M ≅ ModuleCat.of Λ (X × K) := e.toModuleIso
    exact ⟨{ i := ModuleCat.ofHom (LinearMap.inl Λ X K) ≫ eCat.inv,
             r := eCat.hom ≫ ModuleCat.ofHom (LinearMap.fst Λ X K),
             retract := by
               apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
               change (LinearMap.fst Λ X K) (e (e.symm (x, 0))) = x; simp }⟩
  · obtain ⟨_, U, hUfin, hUind, ⟨eM⟩⟩ := exists_finDim_indecomposable_iso_biproduct (k := k) M
    obtain ⟨i, ⟨eXi⟩⟩ := exists_iso_summand_of_retract_biproduct_finDim (k := k) hUfin hUind hX
      (r.trans eM.retract)
    have hpos : 0 < TauCeti.indecomposableMultiplicity Λ M X := by
      rw [Module.indecomposableMultiplicity_eq_natCard_of_directSum (A := Λ) (M := M) (N := X)
        (eM.toLinearEquiv.trans (TauCeti.biproductDirectSumEquiv U))
        (fun l ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (U l)).mp (hUind l)),
        Nat.card_pos_iff]
      exact ⟨⟨⟨i, ⟨eXi.symm.toLinearEquiv⟩⟩⟩, inferInstance⟩
    exact ((Module.indecomposableMultiplicity_pos_iff_exists_prod (A := Λ) (M := M) (N := X)).mp
      hpos).2

/-- Two basic finite-dimensional modules with the same additive closure are isomorphic. -/
theorem nonempty_iso_of_isBasicModule_of_additiveClosure_eq {M N : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k N]
    (hM : let : IsArtinian Λ M := isArtinian_of_tower k inferInstance; IsBasic M)
    (hN : let : IsArtinian Λ N := isArtinian_of_tower k inferInstance; IsBasic N)
    (hadd : TauCeti.additiveClosure M = TauCeti.additiveClosure N) :
    Nonempty (M ≅ N) := by
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ N := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ N := isArtinian_of_tower k inferInstance
  suffices hlin : Nonempty ((M : Type u) ≃ₗ[Λ] (N : Type u)) from ⟨hlin.some.toModuleIso⟩
  rw [Module.nonempty_linearEquiv_iff_forall_isIndecomposableModule_multiplicity_eq (A := Λ)]
  intro X hXind
  let Xm : ModuleCat.{u} Λ := ModuleCat.of Λ X
  have hXind' := (TauCeti.indecomposable_iff_isIndecomposableModule Xm).mpr hXind
  have hMle : TauCeti.indecomposableMultiplicity Λ M X ≤ 1 := hM Xm hXind'
  have hNle : TauCeti.indecomposableMultiplicity Λ N X ≤ 1 := hN Xm hXind'
  have hmem : Nonempty (Retract Xm M) ↔ Nonempty (Retract Xm N) := by
    refine ⟨fun ⟨rXM⟩ ↦ ?_, fun ⟨rXN⟩ ↦ ?_⟩
    · obtain ⟨_, ⟨rXd⟩⟩ := TauCeti.additiveClosure_iff.mp
        (hadd ▸ (TauCeti.additiveClosure M).prop_of_retract rXM (TauCeti.additiveClosure_self M))
      exact retract_of_retract_biproduct_const (k := k) hXind' rXd
    · obtain ⟨_, ⟨rXd⟩⟩ := TauCeti.additiveClosure_iff.mp
        (hadd.symm ▸ (TauCeti.additiveClosure N).prop_of_retract rXN
          (TauCeti.additiveClosure_self N))
      exact retract_of_retract_biproduct_const (k := k) hXind' rXd
  have hiff : 0 < TauCeti.indecomposableMultiplicity Λ M X ↔
      0 < TauCeti.indecomposableMultiplicity Λ N X :=
    (indecomposableMultiplicity_pos_iff_retract (k := k) (M := M) hXind').trans
      (hmem.trans (indecomposableMultiplicity_pos_iff_retract (k := k) (M := N) hXind').symm)
  omega

end BasicModules

/-! ### 3. `Fac(M)`, Functorially Finite Torsion Classes, and Left Finite Modules -/

section FacAndTorsionClosure

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- The class `Fac(M) = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` of finite-dimensional
quotients of finite direct sums of copies of `M`. -/
def facClass (M : ModuleCat.{u} Λ) : ObjectProperty (ModuleCat.{u} Λ) :=
  ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ
lemma facClass_def (M : ModuleCat.{u} Λ) :
    facClass k M = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ := rfl
@[simp, grind =] lemma facClass_iff (M X : ModuleCat.{u} Λ) :
    facClass k M X ↔
      (∃ (m : ℕ) (π : (⨁ fun _ : Fin m ↦ M) ⟶ X), Epi π) ∧ FiniteDimensional k X := Iff.rfl
instance instIsClosedUnderIsomorphismsFacClass (M : ModuleCat.{u} Λ) :
    (facClass k M).IsClosedUnderIsomorphisms :=
  inferInstanceAs
    (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ).IsClosedUnderIsomorphisms
instance instIsClosedUnderQuotientsFacClass (M : ModuleCat.{u} Λ) :
    (facClass k M).IsClosedUnderQuotients where
  prop_of_epi p _ hX :=
    ⟨(ObjectProperty.isFinitelyGeneratedByObj M).prop_of_epi p hX.1,
     (finDimProp k Λ).prop_of_epi p hX.2⟩
lemma facClass_self (M : ModuleCat.{u} Λ) [FiniteDimensional k M] : facClass k M M :=
  ⟨ObjectProperty.isFinitelyGeneratedByObj_self M, (finDimProp_iff k Λ M).mpr inferInstance⟩
lemma facClass_of_iso {M N : ModuleCat.{u} Λ} (e : M ≅ N) : facClass k M = facClass k N := by
  ext X; simp only [facClass_iff]
  refine and_congr_left fun _ ↦ ⟨fun ⟨m, π, _⟩ ↦ ?_, fun ⟨m, π, _⟩ ↦ ?_⟩
  · have : IsIso (biproduct.map (fun _ : Fin m ↦ e.inv)) :=
      ⟨biproduct.map (fun _ : Fin m ↦ e.hom), by ext i; simp, by ext i; simp⟩
    exact ⟨m, biproduct.map (fun _ : Fin m ↦ e.inv) ≫ π, epi_comp _ π⟩
  · have : IsIso (biproduct.map (fun _ : Fin m ↦ e.hom)) :=
      ⟨biproduct.map (fun _ : Fin m ↦ e.inv), by ext i; simp, by ext i; simp⟩
    exact ⟨m, biproduct.map (fun _ : Fin m ↦ e.hom) ≫ π, epi_comp _ π⟩

/-- If `M ∈ add(N)`, then `facClass k M ≤ facClass k N`. -/
lemma facClass_le_of_additiveClosure {M N : ModuleCat.{u} Λ}
    (h : TauCeti.additiveClosure N M) : facClass k M ≤ facClass k N := by
  intro X ⟨⟨m, π, _⟩, hXfin⟩
  obtain ⟨d, ⟨rMN⟩⟩ := TauCeti.additiveClosure_iff.mp h
  have : Epi (biproduct.map (fun _ : Fin m ↦ rMN.r)) := by
    have hsec : biproduct.map (fun _ : Fin m ↦ rMN.i) ≫ biproduct.map (fun _ : Fin m ↦ rMN.r) =
        𝟙 _ := by apply biproduct.hom_ext'; intro i; simp
    have : Epi (biproduct.map (fun _ : Fin m ↦ rMN.i) ≫
        biproduct.map (fun _ : Fin m ↦ rMN.r)) := by rw [hsec]; infer_instance
    exact epi_of_epi (biproduct.map (fun _ : Fin m ↦ rMN.i)) _
  let eMul : (⨁ fun _ : Fin (m * d) ↦ N) ⟶ (⨁ fun _ : Fin m ↦ (⨁ fun _ : Fin d ↦ N)) :=
    biproduct.lift fun j ↦ biproduct.lift fun a ↦
      biproduct.π (fun _ : Fin (m * d) ↦ N) (finProdFinEquiv (j, a))
  let eInv : (⨁ fun _ : Fin m ↦ (⨁ fun _ : Fin d ↦ N)) ⟶ (⨁ fun _ : Fin (m * d) ↦ N) :=
    biproduct.desc fun j ↦ biproduct.desc fun a ↦
      biproduct.ι (fun _ : Fin (m * d) ↦ N) (finProdFinEquiv (j, a))
  have hsecMul : eInv ≫ eMul = 𝟙 _ := by
    apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext'; intro a
    apply biproduct.hom_ext; intro j'; apply biproduct.hom_ext; intro a'
    by_cases hj : j = j'
    · subst hj; by_cases ha : a = a'
      · subst ha; simp [eMul, eInv]
      · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j, a') :=
          fun h ↦ ha (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [eMul, eInv, biproduct.ι_π_ne _ ha, biproduct.ι_π_ne _ hne]
    · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j', a') :=
        fun h ↦ hj (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [eMul, eInv, biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne]
  have : Epi (eInv ≫ eMul) := by rw [hsecMul]; infer_instance
  have : Epi eMul := epi_of_epi eInv eMul
  have : Epi (biproduct.map (fun _ : Fin m ↦ rMN.r) ≫ π) := epi_comp _ π
  exact ⟨⟨m * d, eMul ≫ biproduct.map (fun _ : Fin m ↦ rMN.r) ≫ π, epi_comp eMul _⟩, hXfin⟩
lemma facClass_eq_of_additiveClosure_eq {M N : ModuleCat.{u} Λ}
    (h : TauCeti.additiveClosure M = TauCeti.additiveClosure N) : facClass k M = facClass k N :=
  le_antisymm (facClass_le_of_additiveClosure k (h ▸ TauCeti.additiveClosure_self M))
    (facClass_le_of_additiveClosure k (h.symm ▸ TauCeti.additiveClosure_self N))

/-- For a finite-dimensional torsion class `T` and finite-dimensional `M`,
`facClass k M ≤ T ↔ T M`. -/
theorem facClass_le_iff {T : ObjectProperty (ModuleCat.{u} Λ)}
    (hT : IsFinDimTorsionClass k Λ T) (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    facClass k M ≤ T ↔ T M := by
  refine ⟨fun hle ↦ hle M (facClass_self k M), fun hTM X ⟨⟨m, π, _⟩, _⟩ ↦ ?_⟩
  obtain ⟨V, hTV⟩ := hT; have : T.IsClosedUnderIsomorphisms := hTV.2.2.1
  have hcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) T hTV.1).mp ⟨V, hTV⟩
  have := hcl.1; have := hcl.2.1; have := hcl.2.2.2
  exact T.prop_of_epi π (prop_biproduct_fin _ fun _ ↦ hTM)

/-- A finite-dimensional torsion class `T` in `mod(Λ)` is **functorially finite** if
`T = facClass k M` for some finite-dimensional `Λ`-module `M`. -/
def IsFunctoriallyFiniteTorsionClass (T : ObjectProperty (ModuleCat.{u} Λ)) : Prop :=
  IsFinDimTorsionClass k Λ T ∧ ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = facClass k M
lemma isFunctoriallyFiniteTorsionClass_def (T : ObjectProperty (ModuleCat.{u} Λ)) :
    IsFunctoriallyFiniteTorsionClass k T =
      (IsFinDimTorsionClass k Λ T ∧
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = facClass k M) := rfl
@[simp, grind =] lemma isFunctoriallyFiniteTorsionClass_iff (T : ObjectProperty (ModuleCat.{u} Λ)) :
    IsFunctoriallyFiniteTorsionClass k T ↔
      IsFinDimTorsionClass k Λ T ∧
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ T = facClass k M := Iff.rfl

/-- The smallest finite-dimensional torsion class `T(N)` containing `N`. -/
def torsionClosure (N : ModuleCat.{u} Λ) : ObjectProperty (ModuleCat.{u} Λ) :=
  ⨅ (T : ObjectProperty (ModuleCat.{u} Λ)) (_ : IsFinDimTorsionClass k Λ T ∧ T N), T
lemma torsionClosure_def (N : ModuleCat.{u} Λ) :
    torsionClosure k N =
      ⨅ (T : ObjectProperty (ModuleCat.{u} Λ)) (_ : IsFinDimTorsionClass k Λ T ∧ T N), T := rfl
@[simp, grind =] lemma torsionClosure_iff (N X : ModuleCat.{u} Λ) :
    torsionClosure k N X ↔
      ∀ T : ObjectProperty (ModuleCat.{u} Λ), IsFinDimTorsionClass k Λ T → T N → T X := by
  simp only [torsionClosure_def, iInf_apply, iInf_Prop_eq, and_imp]

/-- For any finite-dimensional module `N`, `torsionClosure k N` is a finite-dimensional torsion
class. -/
theorem isFinDimTorsionClass_torsionClosure (N : ModuleCat.{u} Λ) [FiniteDimensional k N] :
    IsFinDimTorsionClass k Λ (torsionClosure k N) := by
  have hfinT : IsFinDimTorsionClass k Λ (finDimProp k Λ) :=
    (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) _ le_rfl).mpr
      ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hle : torsionClosure k N ≤ finDimProp k Λ := fun X hX ↦
    (torsionClosure_iff k N X).mp hX _ hfinT ((finDimProp_iff k Λ N).mpr inferInstance)
  have hiso : (torsionClosure k N).IsClosedUnderIsomorphisms :=
    { of_iso := fun e hX ↦ (torsionClosure_iff k N _).mpr fun T ⟨V, hTV⟩ hTN ↦
        have : T.IsClosedUnderIsomorphisms := hTV.2.2.1
        T.prop_of_iso e ((torsionClosure_iff k N _).mp hX T ⟨V, hTV⟩ hTN) }
  have hcl : ∀ (T : ObjectProperty (ModuleCat.{u} Λ)), IsFinDimTorsionClass k Λ T →
      T.IsClosedUnderIsomorphisms ∧ T.ContainsZero ∧ T.IsClosedUnderQuotients ∧
        T.IsClosedUnderExtensions ∧ T.IsClosedUnderBinaryProducts := fun T ⟨V, hTV⟩ ↦ by
    have : T.IsClosedUnderIsomorphisms := hTV.2.2.1
    exact ⟨this, (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) T hTV.1).mp ⟨V, hTV⟩⟩
  rw [isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) _ hle]
  refine ⟨⟨0, isZero_zero _, (torsionClosure_iff k N _).mpr fun T hT _ ↦
      have := (hcl T hT).1; have := (hcl T hT).2.1; T.prop_of_isZero (isZero_zero _)⟩,
    ⟨fun p _ hX ↦ (torsionClosure_iff k N _).mpr fun T hT hTN ↦
      have := (hcl T hT).2.2.1; T.prop_of_epi p ((torsionClosure_iff k N _).mp hX T hT hTN)⟩,
    ⟨fun hS h1 h3 ↦ (torsionClosure_iff k N _).mpr fun T hT hTN ↦
      have := (hcl T hT).2.2.2.1
      T.prop_X₂_of_shortExact hS ((torsionClosure_iff k N _).mp h1 T hT hTN)
        ((torsionClosure_iff k N _).mp h3 T hT hTN)⟩,
    ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y hX hY ↦
      (torsionClosure_iff k N _).mpr fun T hT hTN ↦
        have := (hcl T hT).1; have := (hcl T hT).2.2.2.2
        T.prop_of_iso (biprod.isoProd X Y).symm (T.prop_prod X Y
          ((torsionClosure_iff k N _).mp hX T hT hTN)
          ((torsionClosure_iff k N _).mp hY T hT hTN))⟩
lemma torsionClosure_self (N : ModuleCat.{u} Λ) : torsionClosure k N N :=
  (torsionClosure_iff k N N).mpr fun _ _ hTN ↦ hTN
/-- Universal property of `torsionClosure k N`: for any finite-dimensional torsion class `T`,
`torsionClosure k N ≤ T ↔ T N`. -/
theorem torsionClosure_le_iff {T : ObjectProperty (ModuleCat.{u} Λ)}
    (hT : IsFinDimTorsionClass k Λ T) (N : ModuleCat.{u} Λ) : torsionClosure k N ≤ T ↔ T N :=
  ⟨fun h ↦ h N (torsionClosure_self k N),
   fun hTN X hX ↦ (torsionClosure_iff k N X).mp hX T hT hTN⟩
theorem torsionClosure_eq_of_iso {M N : ModuleCat.{u} Λ} (e : M ≅ N) :
    torsionClosure k M = torsionClosure k N := by
  ext X; simp only [torsionClosure_iff]
  refine forall_congr' fun T ↦ forall_congr' fun ⟨V, hTV⟩ ↦ ?_
  have : T.IsClosedUnderIsomorphisms := hTV.2.2.1
  exact ⟨fun h hTN ↦ h (T.prop_of_iso e.symm hTN), fun h hTM ↦ h (T.prop_of_iso e hTM)⟩
theorem facClass_le_torsionClosure (N : ModuleCat.{u} Λ) [FiniteDimensional k N] :
    facClass k N ≤ torsionClosure k N :=
  (facClass_le_iff k (isFinDimTorsionClass_torsionClosure k N) N).mpr (torsionClosure_self k N)
/-- For a $\tau$-rigid finite-dimensional module `N`, `torsionClosure k N = facClass k N`. -/
theorem torsionClosure_eq_facClass_of_isTauRigid [FiniteDimensional k Λ] (N : ModuleCat.{u} Λ)
    [FiniteDimensional k N]
    (hN : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) : torsionClosure k N = facClass k N :=
  le_antisymm
    ((torsionClosure_le_iff k (isFinDimTorsionClass_fac_of_isTauRigid (k := k) N hN) N).mpr
      (facClass_self k N))
    (facClass_le_torsionClosure k N)

/-- A module `N` is **left finite** if the smallest finite-dimensional torsion class containing `N`
is functorially finite. -/
def IsLeftFiniteModule (N : ModuleCat.{u} Λ) : Prop :=
  IsFunctoriallyFiniteTorsionClass k (torsionClosure k N)
lemma isLeftFiniteModule_def (N : ModuleCat.{u} Λ) :
    IsLeftFiniteModule k N = IsFunctoriallyFiniteTorsionClass k (torsionClosure k N) := rfl
@[simp, grind =] lemma isLeftFiniteModule_iff (N : ModuleCat.{u} Λ) :
    IsLeftFiniteModule k N ↔ IsFunctoriallyFiniteTorsionClass k (torsionClosure k N) := Iff.rfl
theorem isLeftFiniteModule_iff_exists_facClass (N : ModuleCat.{u} Λ) [FiniteDimensional k N] :
    IsLeftFiniteModule k N ↔
      ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧ torsionClosure k N = facClass k M := by
  rw [isLeftFiniteModule_iff, isFunctoriallyFiniteTorsionClass_iff]
  exact and_iff_right (isFinDimTorsionClass_torsionClosure k N)
theorem IsLeftFiniteModule.of_isTauRigid [FiniteDimensional k Λ] {N : ModuleCat.{u} Λ}
    [FiniteDimensional k N]
    (hN : let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
      IsTauRigid k N) :
    IsLeftFiniteModule k N :=
  (isLeftFiniteModule_iff_exists_facClass k N).mpr
    ⟨N, inferInstance, torsionClosure_eq_facClass_of_isTauRigid k N hN⟩
theorem IsLeftFiniteModule.of_iso {M N : ModuleCat.{u} Λ} (hM : IsLeftFiniteModule k M)
    (e : M ≅ N) : IsLeftFiniteModule k N := by
  rw [isLeftFiniteModule_iff, ← torsionClosure_eq_of_iso k e]; exact hM

end FacAndTorsionClosure

section BasicVersion

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- If `M₀` and `M` are finite-dimensional with `add(M₀) = add(M)`, then `M₀` is $\tau$-rigid iff
`M` is $\tau$-rigid. -/
theorem isTauRigid_iff_of_additiveClosure_eq [FiniteDimensional k Λ] {M₀ M : ModuleCat.{u} Λ}
    [FiniteDimensional k M₀] [FiniteDimensional k M]
    (hadd : TauCeti.additiveClosure M₀ = TauCeti.additiveClosure M) :
    let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    IsTauRigid k M₀ ↔ IsTauRigid k M := by
  dsimp only
  let : Module.Finite Λ M₀ := Module.Finite.of_restrictScalars_finite k Λ M₀
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  have hfac := facClass_eq_of_additiveClosure_eq k hadd
  have h0 : IsTauRigid k M₀ ↔ ∀ Y, facClass k M₀ Y → IsExtOneSplit M₀ Y :=
    (isTauRigid_iff k M₀).trans (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M₀ M₀)
  have h1 : IsTauRigid k M ↔ ∀ Y, facClass k M Y → IsExtOneSplit M Y :=
    (isTauRigid_iff k M).trans (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M)
  rw [h0, h1, hfac]
  exact ⟨fun h Y hY ↦
      let ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hadd.symm ▸ TauCeti.additiveClosure_self M)
      isExtOneSplit_of_retract r.i r.r r.retract
        (isExtOneSplit_biproduct (fun _ : Fin d ↦ M₀) Y fun _ ↦ h Y hY),
    fun h Y hY ↦
      let ⟨d, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp (hadd ▸ TauCeti.additiveClosure_self M₀)
      isExtOneSplit_of_retract r.i r.r r.retract
        (isExtOneSplit_biproduct (fun _ : Fin d ↦ M) Y fun _ ↦ h Y hY)⟩

/-- Every finite-dimensional `Λ`-module `M` admits a basic finite-dimensional module `M₀` with the
same additive closure, the same `facClass`, and the same `numIndecSummands`. -/
theorem exists_basic_version (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    ∃ M₀ : ModuleCat.{u} Λ,
      FiniteDimensional k M₀ ∧ (∀ _ : IsArtinian Λ M₀, IsBasic M₀) ∧
      TauCeti.additiveClosure M₀ = TauCeti.additiveClosure M ∧
      facClass k M₀ = facClass k M ∧ numIndecSummands M₀ = numIndecSummands M := by
  obtain ⟨n, Q, hQfin, hQind, ⟨e⟩⟩ := exists_finDim_indecomposable_iso_biproduct (k := k) M
  obtain ⟨r, U, hUsub, hQtoU, hUneq⟩ := exists_dedup_indecomposables Q
  have hUfin : ∀ i, FiniteDimensional k (U i) := fun i ↦ let ⟨a, ha⟩ := hUsub i; ha ▸ hQfin a
  have hUind : ∀ i, Indecomposable (U i) := fun i ↦ let ⟨a, ha⟩ := hUsub i; ha ▸ hQind a
  let M₀ : ModuleCat.{u} Λ := biproduct U
  have hM₀fin : FiniteDimensional k M₀ := finiteDimensional_biproduct (k := k) hUfin
  have hbasic : ∀ _ : IsArtinian Λ M₀, IsBasic M₀ := fun _ ↦
    (isBasicModule_iff_exists_biproduct (k := k) M₀).mpr ⟨r, U, hUind, hUneq, ⟨Iso.refl _⟩⟩
  have hadd : TauCeti.additiveClosure M₀ = TauCeti.additiveClosure M := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.additiveClosure_le_iff]
      exact prop_biproduct_fin U fun i ↦ let ⟨a, ha⟩ := hUsub i
        (TauCeti.additiveClosure M).prop_of_retract
          { i := eqToHom ha ≫ biproduct.ι Q a ≫ e.inv,
            r := e.hom ≫ biproduct.π Q a ≫ eqToHom ha.symm, retract := by simp }
          (TauCeti.additiveClosure_self M)
    · rw [TauCeti.additiveClosure_le_iff]
      exact (TauCeti.additiveClosure M₀).prop_of_iso e.symm (prop_biproduct_fin Q fun a ↦
        let ⟨i, ⟨eai⟩⟩ := hQtoU a
        (TauCeti.additiveClosure M₀).prop_of_retract
          { i := eai.hom ≫ biproduct.ι U i, r := biproduct.π U i ≫ eai.inv, retract := by simp }
          (TauCeti.additiveClosure_self M₀))
  exact ⟨M₀, hM₀fin, hbasic, hadd, facClass_eq_of_additiveClosure_eq k hadd, le_antisymm
    (numIndecSummands_le_of_additiveClosure (k := k) (hadd ▸ TauCeti.additiveClosure_self M₀))
    (numIndecSummands_le_of_additiveClosure (k := k) (hadd.symm ▸ TauCeti.additiveClosure_self M))⟩

end BasicVersion

/-! ### 4. Bricks and Ext-Projectives -/

section BricksAndExtProjective

variable {Λ : Type u} [Ring Λ]

/-- A left `Λ`-module `M` in `ModuleCat.{u} Λ` is a **brick** if `M` is nonzero and every nonzero
endomorphism `f : M ⟶ M` is an isomorphism. -/
def IsBrick (M : ModuleCat.{u} Λ) : Prop := ¬ IsZero M ∧ ∀ f : M ⟶ M, f ≠ 0 → IsIso f
lemma isBrick_def (M : ModuleCat.{u} Λ) :
    IsBrick M = (¬ IsZero M ∧ ∀ f : M ⟶ M, f ≠ 0 → IsIso f) := rfl
@[simp, grind =] lemma isBrick_iff (M : ModuleCat.{u} Λ) :
    IsBrick M ↔ ¬ IsZero M ∧ ∀ f : M ⟶ M, f ≠ 0 → IsIso f := Iff.rfl
lemma IsBrick.not_isZero {M : ModuleCat.{u} Λ} (h : IsBrick M) : ¬ IsZero M := h.1

/-- The endomorphism ring `End M` of a brick `M` is a division ring. -/
@[instance_reducible] noncomputable def IsBrick.divisionRingEnd {M : ModuleCat.{u} Λ}
    (h : IsBrick M) : DivisionRing (End M) := by
  classical
  have hid : (𝟙 M : M ⟶ M) ≠ 0 := fun h0 ↦ h.1 ((IsZero.iff_id_eq_zero M).mpr h0)
  have : Nontrivial (End M) := ⟨⟨1, 0, fun h10 ↦ hid (congrArg End.asHom h10)⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun f ↦ or_iff_not_imp_right.mpr fun hf ↦
    (isUnit_end_iff_isIso f.asHom).mpr (h.2 f.asHom fun h0 ↦ hf (End.ext h0))

/-- Being a brick is preserved by isomorphisms. -/
theorem IsBrick.of_iso {M N : ModuleCat.{u} Λ} (hM : IsBrick M) (e : M ≅ N) : IsBrick N := by
  refine ⟨fun hN ↦ hM.1 (hN.of_iso e), fun g hg ↦ ?_⟩
  have hconj : e.hom ≫ g ≫ e.inv ≠ 0 := fun h0 ↦ hg <| by
    calc g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  have : IsIso (e.hom ≫ g ≫ e.inv) := hM.2 _ hconj
  have hg' : g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
  rw [hg']; infer_instance
theorem isBrick_congr {M N : ModuleCat.{u} Λ} (e : M ≅ N) : IsBrick M ↔ IsBrick N :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every brick is indecomposable. -/
theorem IsBrick.indecomposable {M : ModuleCat.{u} Λ} (h : IsBrick M) : Indecomposable M := by
  classical
  exact indecomposable_of_idempotent_eq_zero_or_id h.1 fun e he ↦
    if he0 : e = 0 then Or.inl he0 else
      have : IsIso e := h.2 e he0
      Or.inr ((cancel_epi e).mp (he.trans (Category.comp_id e).symm))

/-- Every simple left `Λ`-module is a brick (Schur's lemma). -/
theorem IsBrick.of_simple (S : ModuleCat.{u} Λ) [IsSimpleModule Λ S] : IsBrick S := by
  refine ⟨fun h0 ↦ ?_, fun f hf ↦ ?_⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp h0
    exact not_nontrivial S (IsSimpleModule.nontrivial Λ S)
  · have hf' : f.hom ≠ 0 := fun h0 ↦ hf (ModuleCat.hom_ext h0)
    have hker := (eq_bot_or_eq_top (LinearMap.ker f.hom)).resolve_right
      (LinearMap.ker_eq_top.not.mpr hf')
    have hrange := (eq_bot_or_eq_top (LinearMap.range f.hom)).resolve_left
      (LinearMap.range_eq_bot.not.mpr hf')
    have : Mono f := (ModuleCat.mono_iff_injective f).mpr (LinearMap.ker_eq_bot.mp hker)
    have : Epi f := (ModuleCat.epi_iff_surjective f).mpr (LinearMap.range_eq_top.mp hrange)
    exact isIso_of_mono_of_epi f

/-- Every nonzero brick quotient `radBrick U i` of a family `U` satisfying
`Ext¹(U_i, radKernel U i) = 0` is a brick. -/
theorem IsBrick.of_radBrick {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hsplit : ∀ i : Fin r, IsExtOneSplit (U i) (ModuleCat.of Λ (radKernel U i))) (i : Fin r)
    (hne : ¬ IsZero (radBrick U i)) : IsBrick (radBrick U i) := by
  refine ⟨hne, fun f hf ↦ ?_⟩
  let eK : kernel (radBrickProj U i) ≅ ModuleCat.of Λ (radKernel U i) :=
    ModuleCat.kernelIsoKer (radBrickProj U i) ≪≫
      (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (radKernel U i))).toModuleIso
  obtain ⟨u, hu⟩ := exists_lift_of_isExtOneSplit (radBrickProj U i)
    (isExtOneSplit_of_iso (Iso.refl (U i)) eK.symm (hsplit i)) (radBrickProj U i ≫ f)
  have hu_iso : IsIso u := by
    by_contra hnot; apply hf; apply (cancel_epi (radBrickProj U i)).mp
    rw [comp_zero, ← hu]; ext x
    change (radKernel U i).mkQ (u.hom x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hnot ⟨x, rfl⟩))
  have hinv_mem : ∀ x ∈ radKernel U i, (inv u).hom x ∈ radKernel U i := fun x hx ↦
    (sup_le (iSup₂_le fun j φ _ ⟨y, hy⟩ ↦ hy ▸ Submodule.mem_sup_left
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (φ ≫ inv u) ⟨y, rfl⟩)))
      (iSup₂_le fun h hh _ ⟨y, hy⟩ ↦ hy ▸ Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (h ≫ inv u)
          (Submodule.mem_iSup_of_mem (fun _ ↦ hh (by
            have : h = (h ≫ inv u) ≫ u := by simp
            rw [this]; infer_instance)) ⟨y, rfl⟩))) :
      radKernel U i ≤ (radKernel U i).comap (inv u).hom) hx
  let g : radBrick U i ⟶ radBrick U i :=
    ModuleCat.ofHom (Submodule.mapQ (radKernel U i) (radKernel U i) (inv u).hom hinv_mem)
  have hg : radBrickProj U i ≫ g = inv u ≫ radBrickProj U i := by ext x; rfl
  refine ⟨⟨g, (cancel_epi (radBrickProj U i)).mp ?_, (cancel_epi (radBrickProj U i)).mp ?_⟩⟩
  · rw [Category.comp_id, ← Category.assoc, ← hu, Category.assoc, hg, ← Category.assoc,
      IsIso.hom_inv_id, Category.id_comp]
  · rw [Category.comp_id, ← Category.assoc, hg, Category.assoc, ← hu, ← Category.assoc,
      IsIso.inv_hom_id, Category.id_comp]

/-- An object `U` is **Ext-projective** in a subcategory `C` of `ModuleCat.{u} Λ` if `C U` and
every short exact sequence `0 ⟶ Y ⟶ E ⟶ U ⟶ 0` with `C Y` splits. -/
def IsExtProjectiveIn (C : ObjectProperty (ModuleCat.{u} Λ)) (U : ModuleCat.{u} Λ) : Prop :=
  C U ∧ ∀ Y : ModuleCat.{u} Λ, C Y → IsExtOneSplit U Y
lemma isExtProjectiveIn_def (C : ObjectProperty (ModuleCat.{u} Λ)) (U : ModuleCat.{u} Λ) :
    IsExtProjectiveIn C U = (C U ∧ ∀ Y : ModuleCat.{u} Λ, C Y → IsExtOneSplit U Y) := rfl
@[simp, grind =] lemma isExtProjectiveIn_iff (C : ObjectProperty (ModuleCat.{u} Λ))
    (U : ModuleCat.{u} Λ) :
    IsExtProjectiveIn C U ↔ C U ∧ ∀ Y : ModuleCat.{u} Λ, C Y → IsExtOneSplit U Y := Iff.rfl
theorem IsExtProjectiveIn.of_iso {C : ObjectProperty (ModuleCat.{u} Λ)}
    [C.IsClosedUnderIsomorphisms] {U V : ModuleCat.{u} Λ} (hU : IsExtProjectiveIn C U)
    (e : U ≅ V) : IsExtProjectiveIn C V :=
  ⟨C.prop_of_iso e hU.1, fun Y hY ↦ isExtOneSplit_of_iso e (Iso.refl Y) (hU.2 Y hY)⟩
theorem IsExtProjectiveIn.of_retract {C : ObjectProperty (ModuleCat.{u} Λ)}
    [C.IsStableUnderRetracts] {U V : ModuleCat.{u} Λ} (hV : IsExtProjectiveIn C V)
    (r : Retract U V) : IsExtProjectiveIn C U :=
  ⟨C.prop_of_retract r hV.1, fun Y hY ↦ isExtOneSplit_of_retract r.i r.r r.retract (hV.2 Y hY)⟩
theorem isExtProjectiveIn_biproduct {C : ObjectProperty (ModuleCat.{u} Λ)}
    [C.IsClosedUnderIsomorphisms] [C.ContainsZero] [C.IsClosedUnderBinaryProducts]
    {ι : Type} [Finite ι] (U : ι → ModuleCat.{u} Λ) (hU : ∀ i, IsExtProjectiveIn C (U i)) :
    IsExtProjectiveIn C (biproduct U) :=
  ⟨prop_biproduct_finite U fun i ↦ (hU i).1,
   fun Y hY ↦ isExtOneSplit_biproduct U Y fun i ↦ (hU i).2 Y hY⟩
/-- Every finite-dimensional $\tau$-rigid module `M` is Ext-projective in `Fac(M)`. -/
theorem IsTauRigid.isExtProjectiveIn_facClass {k : Type u} [Field k] [Algebra k Λ]
    [FiniteDimensional k Λ] {M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    (hM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M) : IsExtProjectiveIn (facClass k M) M :=
  ⟨facClass_self k M, (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp hM⟩

end BricksAndExtProjective

/-! ### 5. Exhaustive Projective/Simple Families -/

section ExhaustiveFamilies

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

private lemma finite_of_isSimpleModule {T : Type u} [AddCommGroup T] [Module Λ T]
    [IsSimpleModule Λ T] : Module.Finite Λ T := by
  have : Nontrivial T := IsSimpleModule.nontrivial Λ T
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  exact ⟨⟨{v}, by simpa using IsSimpleModule.span_singleton_eq_top Λ hv⟩⟩

/-- Every finite-dimensional `k`-algebra `Λ` admits matched finite exhaustive pairwise
non-isomorphic families `P` of indecomposable finitely generated projective `Λ`-modules and `S` of
simple `Λ`-modules with projective covers `π i : P i →ₗ[Λ] S i`, of length
`n = numIndecSummands (ModuleCat.of Λ Λ)`. -/
theorem exists_exhaustive_indecProj_simple_family :
    ∃ (n : ℕ) (P S : Fin n → ModuleCat.{u} Λ) (π : ∀ i, (P i : Type u) →ₗ[Λ] (S i : Type u)),
      (∀ i, FiniteDimensional k (P i)) ∧ (∀ i, Projective (P i)) ∧
      (∀ i, Indecomposable (P i)) ∧ (∀ i j, i ≠ j → ¬ Nonempty (P i ≅ P j)) ∧
      (∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
        ∃ i, Nonempty (Q ≅ P i)) ∧
      (∀ i, FiniteDimensional k (S i)) ∧ (∀ i, IsSimpleModule Λ (S i)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty (S i ≅ S j)) ∧
      (∀ T : ModuleCat.{u} Λ, IsSimpleModule Λ T → ∃ i, Nonempty (T ≅ S i)) ∧
      (∀ i, TauCeti.IsProjectiveCover (π i)) ∧ n = numIndecSummands (ModuleCat.of Λ Λ) := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  obtain ⟨n, Sfg, hSsimple, hSnoniso, hSexh⟩ := TauCeti.exists_isExhaustiveSimpleFamily Λ
  let S : Fin n → ModuleCat.{u} Λ := fun i ↦ ModuleCat.of Λ (Sfg i)
  have hSfin : ∀ i, FiniteDimensional k (S i) := fun i ↦
    have : Module.Finite Λ (S i) := let _ := hSsimple i; finite_of_isSimpleModule
    finiteDimensional_of_moduleCat_finite (k := k) (S i)
  choose Psub hPsub using fun i : Fin n ↦ TauCeti.exists_isProjectiveCover Λ (S i)
  let P : Fin n → ModuleCat.{u} Λ := fun i ↦ ModuleCat.of Λ (Psub i)
  let π : ∀ i, (P i : Type u) →ₗ[Λ] (S i : Type u) :=
    fun i ↦ Finsupp.linearCombination Λ id ∘ₗ (Psub i).subtype
  have hPfin : ∀ i, @FiniteDimensional k (P i) _ (P i).isAddCommGroup
      (ModuleCat.moduleOfAlgebraModule (P i)) := fun i ↦
    have : Module.Finite Λ (S i) := let _ := hSsimple i; finite_of_isSimpleModule
    have : Module.Finite Λ (P i) := (hPsub i).finite
    finiteDimensional_of_moduleCat_finite (k := k) (P i)
  have hPproj : ∀ i, Projective (P i) := fun i ↦
    have := (hPsub i).projective; (IsProjective.iff_projective (R := Λ) (P i)).mp inferInstance
  have hPind : ∀ i, Indecomposable (P i) := fun i ↦
    let _ := hSsimple i
    (TauCeti.indecomposable_iff_isIndecomposableModule (P i)).mpr (hPsub i).isIndecomposableModule
  have hSneq : ∀ i j, i ≠ j → ¬ Nonempty (S i ≅ S j) := fun i j hij ⟨e⟩ ↦
    (hSnoniso hij).false e.toLinearEquiv
  have hSexh' : ∀ T : ModuleCat.{u} Λ, IsSimpleModule Λ T → ∃ i, Nonempty (T ≅ S i) := fun T hT ↦
    have : Module.Finite Λ T := finite_of_isSimpleModule
    let ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff Sfg).mp hSexh (FGModuleCat.of Λ T) hT
    ⟨i, ⟨e.toModuleIso⟩⟩
  have hPneq : ∀ i j, i ≠ j → ¬ Nonempty (P i ≅ P j) := fun i j hij ⟨e⟩ ↦ by
    let _ := hSsimple i; let _ := hSsimple j
    have := (hPsub i).projective; have : Module.Finite Λ (S i) := finite_of_isSimpleModule
    have : Module.Finite Λ (P i) := (hPsub i).finite
    have := IsSimpleModule.nontrivial Λ (S i); have := IsSimpleModule.nontrivial Λ (S j)
    have hPiHead : IsSimpleModule Λ (P i ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ (P i))) :=
      ((TauCeti.indecomposable_iff_isIndecomposableModule (P i)).mp (hPind i))
        |>.isSimpleModule_quotient_jacobson_smul_top (TauCeti.isFiniteLength_of_finite Λ (P i))
    have hkeri : LinearMap.ker (π i) = Ring.jacobson Λ • (⊤ : Submodule Λ (P i)) :=
      TauCeti.ker_eq_jacobson_smul_top_of_ne_zero
        (LinearMap.ne_zero_of_surjective (hPsub i).surjective)
    have hsurjj := (hPsub j).surjective.comp e.toLinearEquiv.surjective
    have hkerj : LinearMap.ker ((π j) ∘ₗ e.toLinearEquiv.toLinearMap) =
        Ring.jacobson Λ • (⊤ : Submodule Λ (P i)) :=
      TauCeti.ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hsurjj)
    exact hSneq i j hij ⟨((LinearMap.quotKerEquivOfSurjective (π i) (hPsub i).surjective).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hkeri.trans hkerj.symm)).trans
        (LinearMap.quotKerEquivOfSurjective _ hsurjj))).toModuleIso⟩
  have hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ P i) := fun Q hQfin hQproj hQind ↦ by
    have : Module.Finite Λ Q := Module.Finite.of_restrictScalars_finite k Λ Q
    have : Module.Projective Λ Q := (IsProjective.iff_projective (R := Λ) Q).mpr hQproj
    have hQHead : IsSimpleModule Λ (Q ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ Q)) :=
      ((TauCeti.indecomposable_iff_isIndecomposableModule Q).mp hQind)
        |>.isSimpleModule_quotient_jacobson_smul_top (TauCeti.isFiniteLength_of_finite Λ Q)
    obtain ⟨i, ⟨eHead⟩⟩ :=
      hSexh' (ModuleCat.of Λ (Q ⧸ Ring.jacobson Λ • (⊤ : Submodule Λ Q))) hQHead
    let _ := hSsimple i; have := IsSimpleModule.nontrivial Λ (S i)
    have hcovQ : TauCeti.IsProjectiveCover
        (eHead.toLinearEquiv.toLinearMap ∘ₗ (Ring.jacobson Λ • (⊤ : Submodule Λ Q)).mkQ) :=
      TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
        (eHead.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _))
    obtain ⟨eQP, _⟩ := hcovQ.exists_linearEquiv (hPsub i)
    exact ⟨i, ⟨eQP.toModuleIso⟩⟩
  exact ⟨n, P, S, π, hPfin, hPproj, hPind, hPneq, hPexh, hSfin, hSsimple, hSneq, hSexh', hPsub,
    (numIndecSummands_regular_eq_card_indecProj (k := k) P hPfin hPproj hPind hPneq hPexh).symm⟩

include k in
/-- `|Λ|` equals the length `n` of any exhaustive pairwise non-isomorphic family of simple
`Λ`-modules. -/
theorem numIndecSummands_regular_eq_card_simples {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (hSsimp : ∀ i, IsSimpleModule Λ (S i)) (hSneq : ∀ i j, i ≠ j → ¬ Nonempty (S i ≅ S j))
    (hSexh : ∀ T : ModuleCat.{u} Λ, IsSimpleModule Λ T → ∃ i, Nonempty (T ≅ S i)) :
    numIndecSummands (ModuleCat.of Λ Λ) = n := by
  classical
  obtain ⟨m, _, S', _, _, _, _, _, _, _, hS'simp, hS'neq, hS'exh, _, hcard⟩ :=
    exists_exhaustive_indecProj_simple_family (k := k) (Λ := Λ)
  choose f hf using fun i : Fin n ↦ hS'exh (S i) (hSsimp i)
  have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
    by_contra hne
    exact hSneq i₁ i₂ hne ⟨(hf i₁).some ≪≫ eqToIso (congrArg S' h) ≪≫ (hf i₂).some.symm⟩
  have hfsurj : Function.Surjective f := fun j ↦ let ⟨i, ⟨eji⟩⟩ := hSexh (S' j) (hS'simp j)
    ⟨i, by by_contra hne; exact hS'neq (f i) j hne ⟨(hf i).some.symm ≪≫ eji.symm⟩⟩
  exact hcard.symm.trans (by simpa using Fintype.card_of_bijective (f := f) ⟨hfinj, hfsurj⟩ :
    n = m).symm

end ExhaustiveFamilies

/-! ### 6. Dimension Vectors, $\delta$-Vectors, and $g$-Vectors -/

section DimAndDeltaVectors

variable {Λ : Type u} [Ring Λ]

/-- The **dimension vector** of a finite-length left `Λ`-module `M` relative to a family
`S : Fin n → ModuleCat.{u} Λ` of simple modules, recording Jordan–Hölder multiplicities
`i ↦ [M : S i]`. -/
noncomputable def dimVector {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] : Fin n → ℕ :=
  fun i ↦ TauCeti.jordanHolderMultiplicity Λ M (S i)
lemma dimVector_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] :
    dimVector S M = fun i ↦ TauCeti.jordanHolderMultiplicity Λ M (S i) := rfl
@[simp, grind =] lemma dimVector_apply {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (M : ModuleCat.{u} Λ)
    [IsNoetherian Λ M] [IsArtinian Λ M] (i : Fin n) :
    dimVector S M i = TauCeti.jordanHolderMultiplicity Λ M (S i) := rfl
theorem dimVector_of_iso {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {M N : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N] (e : M ≅ N) :
    dimVector S M = dimVector S N :=
  funext fun i ↦ TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e.toLinearEquiv (S i)
theorem dimVector_zero {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    [IsNoetherian Λ (0 : ModuleCat.{u} Λ)] [IsArtinian Λ (0 : ModuleCat.{u} Λ)] :
    dimVector S (0 : ModuleCat.{u} Λ) = 0 := by
  have : Subsingleton (0 : ModuleCat.{u} Λ) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  funext i; exact TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton (S i)
theorem dimVector_add_of_shortExact {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    {C : ShortComplex (ModuleCat.{u} Λ)} (hC : C.ShortExact)
    [IsNoetherian Λ C.X₁] [IsArtinian Λ C.X₁] [IsNoetherian Λ C.X₂] [IsArtinian Λ C.X₂]
    [IsNoetherian Λ C.X₃] [IsArtinian Λ C.X₃] :
    dimVector S C.X₂ = dimVector S C.X₁ + dimVector S C.X₃ :=
  funext fun i ↦ TauCeti.jordanHolderMultiplicity_eq_add_of_exact (S := S i) C.f.hom C.g.hom
    ((ModuleCat.mono_iff_injective C.f).mp hC.mono_f)
    ((ModuleCat.epi_iff_surjective C.g).mp hC.epi_g)
    (LinearMap.exact_iff.mpr (C.moduleCat_exact_iff_range_eq_ker.mp hC.exact).symm)
theorem dimVector_le_of_epi {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) {M N : ModuleCat.{u} Λ}
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsNoetherian Λ N] [IsArtinian Λ N]
    (p : M ⟶ N) [Epi p] : dimVector S N ≤ dimVector S M :=
  fun i ↦ TauCeti.jordanHolderMultiplicity_le_of_surjective (S := S i) p.hom
    ((ModuleCat.epi_iff_surjective p).mp inferInstance)

/-- Relative to an exhaustive family `S` of simple modules, a finite-length module `M` has
`dimVector S M = 0` if and only if `IsZero M`. -/
theorem dimVector_eq_zero_iff_isZero {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (hSexh : ∀ T : ModuleCat.{u} Λ, IsSimpleModule Λ T → ∃ i, Nonempty (T ≅ S i))
    (M : ModuleCat.{u} Λ) [IsNoetherian Λ M] [IsArtinian Λ M] : dimVector S M = 0 ↔ IsZero M := by
  constructor
  · intro h0
    obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian Λ M
    have hlen : s.length = 0 := by
      by_contra hpos
      let idx : Fin s.length := ⟨0, Nat.pos_of_ne_zero hpos⟩
      let F : ModuleCat.{u} Λ := ModuleCat.of Λ
        (↥(s idx.succ) ⧸ Submodule.comap (s idx.succ).subtype (s idx.castSucc))
      obtain ⟨i, ⟨e⟩⟩ := hSexh F (TauCeti.isSimpleModule_subquotient s idx)
      exact ((TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop (S i)).mpr
        ⟨idx, (TauCeti.isCompositionFactorAt_iff).mpr ⟨e.toLinearEquiv⟩⟩) (congrFun h0 i)
    have hbt : (⊥ : Submodule Λ M) = ⊤ := by
      rw [← hbot, ← htop, ← s.apply_zero, ← s.apply_last]; congr 1; ext; simp [hlen]
    exact ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_iff_forall_eq 0 |>.mpr fun x ↦
      (Submodule.mem_bot Λ).mp (hbt ▸ Submodule.mem_top))
  · intro hM
    have : Subsingleton (0 : ModuleCat.{u} Λ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    exact (dimVector_of_iso S (hM.iso (isZero_zero _))).trans (dimVector_zero S)

private lemma isArtinian_of_fin [IsArtinianRing Λ] (X : ModuleCat.{u} Λ) [Module.Finite Λ X] :
    IsArtinian Λ X :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite Λ X)).2
private lemma isNoetherian_of_fin [IsArtinianRing Λ] (X : ModuleCat.{u} Λ) [Module.Finite Λ X] :
    IsNoetherian Λ X :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite Λ X)).1
private lemma projective_of_subsingleton (Z : Type u) [AddCommGroup Z] [Module Λ Z]
    [Subsingleton Z] : Module.Projective Λ Z :=
  Module.Projective.of_basis (Module.Basis.empty (ι := PEmpty.{1}) Z)

/-- The **$\delta$-vector** (index vector) of a finitely generated module `M` over an Artinian
ring `Λ`, defined from a minimal projective presentation `P₁ → P₀ → M → 0` as
`i ↦ [P₀ : P i] - [P₁ : P i]`. -/
noncomputable def deltaVector [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] : Fin n → ℤ :=
  let : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
  let pres := FiniteProjectivePresentation.minimal (M := M)
  let : IsArtinian Λ pres.P₀ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite Λ pres.P₀)).2
  let : IsArtinian Λ pres.P₁ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (TauCeti.isFiniteLength_of_finite Λ pres.P₁)).2
  fun i ↦ (TauCeti.indecomposableMultiplicity Λ pres.P₀ (P i) : ℤ) -
    (TauCeti.indecomposableMultiplicity Λ pres.P₁ (P i) : ℤ)
lemma deltaVector_def [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    deltaVector P M =
      let : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
      let pres := FiniteProjectivePresentation.minimal (M := M)
      let : IsArtinian Λ pres.P₀ :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp
          (TauCeti.isFiniteLength_of_finite Λ pres.P₀)).2
      let : IsArtinian Λ pres.P₁ :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp
          (TauCeti.isFiniteLength_of_finite Λ pres.P₁)).2
      fun i ↦ (TauCeti.indecomposableMultiplicity Λ pres.P₀ (P i) : ℤ) -
        (TauCeti.indecomposableMultiplicity Λ pres.P₁ (P i) : ℤ) := rfl

/-- Any minimal projective presentation `p₁ : Q₁ →ₗ[Λ] Q₀`, `p₀ : Q₀ →ₗ[Λ] M` of `M` computes
`deltaVector P M`. -/
theorem deltaVector_eq_of_isMinimalProjectivePresentation [IsArtinianRing Λ] {n : ℕ}
    (P : Fin n → ModuleCat.{u} Λ) {M : ModuleCat.{u} Λ} [Module.Finite Λ M]
    {Q₀ Q₁ : ModuleCat.{u} Λ} [IsArtinian Λ Q₀] [IsArtinian Λ Q₁]
    {p₁ : (Q₁ : Type u) →ₗ[Λ] (Q₀ : Type u)} {p₀ : (Q₀ : Type u) →ₗ[Λ] (M : Type u)}
    (hmin : TauCeti.IsMinimalProjectivePresentation p₁ p₀) :
    deltaVector P M = fun i ↦
      (TauCeti.indecomposableMultiplicity Λ Q₀ (P i) : ℤ) -
        (TauCeti.indecomposableMultiplicity Λ Q₁ (P i) : ℤ) := by
  have : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
  let pres := FiniteProjectivePresentation.minimal (M := M)
  obtain ⟨e₀, e₁, _, _⟩ :=
    (FiniteProjectivePresentation.isMinimal_minimal (M := M)).exists_linearEquiv hmin
  let _ := isNoetherian_of_fin pres.P₀; let _ := isArtinian_of_fin pres.P₀
  let _ := isNoetherian_of_fin pres.P₁; let _ := isArtinian_of_fin pres.P₁
  funext i; rw [deltaVector_def]
  simp only [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (A := Λ) (N := P i) e₀,
    TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (A := Λ) (N := P i) e₁]
theorem deltaVector_of_iso [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    {M N : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ N] (e : M ≅ N) :
    deltaVector P M = deltaVector P N := by
  have : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
  let pres := FiniteProjectivePresentation.minimal (M := M)
  let _ := isArtinian_of_fin pres.P₀; let _ := isArtinian_of_fin pres.P₁
  rw [deltaVector_def, ← deltaVector_eq_of_isMinimalProjectivePresentation P
    ((FiniteProjectivePresentation.isMinimal_minimal (M := M)).comp_linearEquiv e.toLinearEquiv)]
/-- For a projective finitely generated module `Q`, `deltaVector P Q` records the Krull–Schmidt
multiplicities of `P i` in `Q`. -/
theorem deltaVector_projective [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (Q : ModuleCat.{u} Λ) [Module.Finite Λ Q] [Module.Projective Λ Q] [IsArtinian Λ Q] :
    deltaVector P Q = fun i ↦ (TauCeti.indecomposableMultiplicity Λ Q (P i) : ℤ) := by
  have hsub0 : Subsingleton (0 : ModuleCat.{u} Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  let : IsArtinian Λ (0 : ModuleCat.{u} Λ) := inferInstance
  have hmin : TauCeti.IsMinimalProjectivePresentation
      (0 : ((0 : ModuleCat.{u} Λ) : Type u) →ₗ[Λ] (Q : Type u))
      (LinearMap.id : (Q : Type u) →ₗ[Λ] (Q : Type u)) :=
    { isProjectiveCover := TauCeti.isProjectiveCover_id
      projective := projective_of_subsingleton (0 : ModuleCat.{u} Λ)
      range_eq_ker := by simp
      isSuperfluous_ker := by
        rw [LinearMap.ker_zero]
        exact TauCeti.isSuperfluous_top_iff.mpr ((Submodule.subsingleton_iff Λ).mpr hsub0) }
  rw [deltaVector_eq_of_isMinimalProjectivePresentation P hmin]; funext i; simp
theorem deltaVector_zero [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    [Module.Finite Λ (0 : ModuleCat.{u} Λ)] : deltaVector P (0 : ModuleCat.{u} Λ) = 0 := by
  have : Subsingleton (0 : ModuleCat.{u} Λ) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  have := projective_of_subsingleton (Λ := Λ) (0 : ModuleCat.{u} Λ)
  rw [deltaVector_projective P 0]; funext i; simp
/-- On an indecomposable projective family `P`, `deltaVector P (P j) = Pi.single j 1`. -/
theorem deltaVector_indecProj [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (hPfin : ∀ i, Module.Finite Λ (P i)) (hPproj : ∀ i, Module.Projective Λ (P i))
    (hPind : ∀ i, Indecomposable (P i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (P i ≅ P j)) (j : Fin n) :
    let _ := hPfin j
    deltaVector P (P j) = Pi.single j 1 := by
  dsimp only; let _ := hPfin j; let _ := hPproj j; let _ := isArtinian_of_fin (P j)
  rw [deltaVector_projective P (P j)]; funext i; rw [Pi.single_apply]
  have hPj := (TauCeti.indecomposable_iff_isIndecomposableModule (P j)).mp (hPind j)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, TauCeti.indecomposableMultiplicity_self hPj (LinearEquiv.refl Λ _)]; rfl
  · have hempty : IsEmpty ((P j : Type u) ≃ₗ[Λ] (P i : Type u)) :=
      ⟨fun e ↦ hPneq j i (Ne.symm hij) ⟨e.toModuleIso⟩⟩
    simp only [hij, ↓reduceIte,
      TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hPj hempty]; rfl

private lemma isSuperfluous_prod {A B : Type u} [AddCommGroup A] [Module Λ A]
    [AddCommGroup B] [Module Λ B] {KA : Submodule Λ A} {KB : Submodule Λ B}
    (hA : TauCeti.IsSuperfluous KA) (hB : TauCeti.IsSuperfluous KB) :
    TauCeti.IsSuperfluous (KA.prod KB) := by
  rw [TauCeti.isSuperfluous_iff]; intro L hL
  have hprod : KA.prod KB = KA.map (LinearMap.inl Λ A B) ⊔ KB.map (LinearMap.inr Λ A B) := by
    ext ⟨a, b⟩
    simp only [Submodule.mem_prod, Submodule.mem_sup, Submodule.mem_map, LinearMap.inl_apply,
      LinearMap.inr_apply]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(a, 0), ⟨a, ha, rfl⟩, (0, b), ⟨b, hb, rfl⟩, by ext <;> simp⟩,
      fun ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, h⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by simpa using Prod.ext_iff.mp h
    exact ⟨ha', hb'⟩
  have hL1 : KA.map (LinearMap.inl Λ A B) ⊔ (KB.map (LinearMap.inr Λ A B) ⊔ L) = ⊤ := by
    rwa [← sup_assoc, ← hprod]
  exact (hB.map (LinearMap.inr Λ A B)).eq_top_of_sup_eq_top
    ((hA.map (LinearMap.inl Λ A B)).eq_top_of_sup_eq_top hL1)

/-- Additivity of `deltaVector` on binary biproducts of finitely generated modules. -/
theorem deltaVector_biprod [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M N : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ N]
    [Module.Finite Λ (M ⊞ N : ModuleCat.{u} Λ)] :
    deltaVector P (M ⊞ N) = deltaVector P M + deltaVector P N := by
  have : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
  have : Module.FinitePresentation Λ N := Module.finitePresentation_of_finite Λ N
  let pM := FiniteProjectivePresentation.minimal (M := M)
  let pN := FiniteProjectivePresentation.minimal (M := N)
  have hpM := FiniteProjectivePresentation.isMinimal_minimal (M := M)
  have hpN := FiniteProjectivePresentation.isMinimal_minimal (M := N)
  let Q₀ : ModuleCat.{u} Λ := ModuleCat.of Λ (pM.P₀ × pN.P₀)
  let Q₁ : ModuleCat.{u} Λ := ModuleCat.of Λ (pM.P₁ × pN.P₁)
  let f₁ : (Q₁ : Type u) →ₗ[Λ] (Q₀ : Type u) := pM.p.prodMap pN.p
  let f₀ : (Q₀ : Type u) →ₗ[Λ] (M × N) := pM.π.prodMap pN.π
  have hker0 : LinearMap.ker f₀ = (LinearMap.ker pM.π).prod (LinearMap.ker pN.π) := by
    ext ⟨x, y⟩; exact Prod.ext_iff
  have hker1 : LinearMap.ker f₁ = (LinearMap.ker pM.p).prod (LinearMap.ker pN.p) := by
    ext ⟨x, y⟩; exact Prod.ext_iff
  have hrange1 : LinearMap.range f₁ = (LinearMap.range pM.p).prod (LinearMap.range pN.p) := by
    ext ⟨x, y⟩
    exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ let ⟨ha, hb⟩ := Prod.ext_iff.mp h; ⟨⟨a, ha⟩, ⟨b, hb⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩
  have hminProd : TauCeti.IsMinimalProjectivePresentation f₁ f₀ :=
    { isProjectiveCover :=
        { projective := inferInstance
          surjective := fun ⟨x, y⟩ ↦
            let ⟨a, ha⟩ := hpM.surjective x; let ⟨b, hb⟩ := hpN.surjective y
            ⟨(a, b), Prod.ext ha hb⟩
          isSuperfluous_ker := hker0 ▸ isSuperfluous_prod
            hpM.isProjectiveCover.isSuperfluous_ker hpN.isProjectiveCover.isSuperfluous_ker }
      projective := inferInstance
      range_eq_ker := by rw [hrange1, hker0, hpM.range_eq_ker, hpN.range_eq_ker]
      isSuperfluous_ker := hker1 ▸ isSuperfluous_prod hpM.isSuperfluous_ker hpN.isSuperfluous_ker }
  let _ := isNoetherian_of_fin pM.P₀; let _ := isArtinian_of_fin pM.P₀
  let _ := isNoetherian_of_fin pN.P₀; let _ := isArtinian_of_fin pN.P₀
  let _ := isNoetherian_of_fin pM.P₁; let _ := isArtinian_of_fin pM.P₁
  let _ := isNoetherian_of_fin pN.P₁; let _ := isArtinian_of_fin pN.P₁
  rw [deltaVector_eq_of_isMinimalProjectivePresentation P
    (hminProd.comp_linearEquiv (ModuleCat.biprodIsoProd M N).symm.toLinearEquiv)]
  funext i; simp only [Pi.add_apply, deltaVector_def]
  change (TauCeti.indecomposableMultiplicity Λ (pM.P₀ × pN.P₀) (P i) : ℤ) -
      (TauCeti.indecomposableMultiplicity Λ (pM.P₁ × pN.P₁) (P i) : ℤ) = _
  rw [TauCeti.indecomposableMultiplicity_prod, TauCeti.indecomposableMultiplicity_prod]
  push_cast; ring

/-- The **$g$-vector** of a finitely generated module `M` over an Artinian ring `Λ`, defined as
`- deltaVector P M`. -/
noncomputable def gVector [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] : Fin n → ℤ := - deltaVector P M
lemma gVector_def [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] : gVector P M = - deltaVector P M := rfl
@[simp, grind =] lemma gVector_apply [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] (i : Fin n) :
    gVector P M i = - deltaVector P M i := rfl
theorem gVector_of_iso [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    {M N : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ N] (e : M ≅ N) :
    gVector P M = gVector P N := by rw [gVector_def, gVector_def, deltaVector_of_iso P e]
theorem gVector_zero [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    [Module.Finite Λ (0 : ModuleCat.{u} Λ)] : gVector P (0 : ModuleCat.{u} Λ) = 0 := by
  rw [gVector_def, deltaVector_zero, neg_zero]
theorem gVector_biprod [IsArtinianRing Λ] {n : ℕ} (P : Fin n → ModuleCat.{u} Λ)
    (M N : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ N]
    [Module.Finite Λ (M ⊞ N : ModuleCat.{u} Λ)] :
    gVector P (M ⊞ N) = gVector P M + gVector P N := by
  rw [gVector_def, gVector_def, gVector_def, deltaVector_biprod P M N, neg_add]

end DimAndDeltaVectors

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Positive witness over `ℚ`: `ModuleCat.of ℚ ℚ` is a brick, indecomposable, basic, left finite,
has `numIndecSummands = 1`, `dimVector = ![1]`, and `deltaVector = ![1]`. -/
theorem tauTilting_rat_witness :
    let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    IsBrick Q ∧ Indecomposable Q ∧ IsBasic Q ∧ IsLeftFiniteModule ℚ Q ∧
      numIndecSummands Q = 1 ∧ dimVector (fun _ : Fin 1 ↦ Q) Q 0 = 1 ∧
      deltaVector (fun _ : Fin 1 ↦ Q) Q 0 = 1 := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have : IsSimpleModule ℚ Q := inferInstanceAs (IsSimpleModule ℚ ℚ)
  have hbrick : IsBrick Q := IsBrick.of_simple Q
  have hind : Indecomposable Q := hbrick.indecomposable
  refine ⟨hbrick, hind, IsBasic.of_indecomposable hind,
    IsLeftFiniteModule.of_isTauRigid ℚ isTauRigid_rat_self,
    numIndecSummands_of_indecomposable hind,
    TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv Q
      (LinearEquiv.refl ℚ Q), ?_⟩
  rw [deltaVector_projective (fun _ : Fin 1 ↦ Q) Q,
    TauCeti.indecomposableMultiplicity_self
      ((TauCeti.indecomposable_iff_isIndecomposableModule Q).mp hind) (LinearEquiv.refl ℚ Q)]; rfl

/-- Negative witness over `ℚ`: the biproduct `ℚ ⊞ ℚ` has `numIndecSummands = 1`, is not basic,
and is not a brick. -/
theorem not_isBasicModule_and_not_isBrick_rat_biprod :
    let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let M : ModuleCat.{0} ℚ := Q ⊞ Q
    numIndecSummands M = 1 ∧ (∀ _ : IsArtinian ℚ M, ¬ IsBasic M) ∧ ¬ IsBrick M := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ; let M : ModuleCat.{0} ℚ := Q ⊞ Q
  have := finiteDimensional_biprod (k := ℚ) Q Q
  have : IsSimpleModule ℚ Q := inferInstanceAs (IsSimpleModule ℚ ℚ)
  have hQind : Indecomposable Q := (IsBrick.of_simple Q).indecomposable
  have hQind' := (TauCeti.indecomposable_iff_isIndecomposableModule Q).mp hQind
  refine ⟨le_antisymm
    ((numIndecSummands_le_of_additiveClosure (k := ℚ)
      ((TauCeti.additiveClosure Q).prop_of_iso (biprod.isoProd Q Q).symm
        ((TauCeti.additiveClosure Q).prop_prod Q Q
          (TauCeti.additiveClosure_self Q) (TauCeti.additiveClosure_self Q)))).trans_eq
      (numIndecSummands_of_indecomposable hQind))
    (by rw [← numIndecSummands_of_indecomposable hQind]
        exact numIndecSummands_le_of_retract (k := ℚ) ⟨{ i := biprod.inl, r := biprod.fst }⟩),
    fun _ hbasic ↦ by
      have : IsNoetherian ℚ M := isNoetherian_of_tower ℚ inferInstance
      have hle : TauCeti.indecomposableMultiplicity ℚ M Q ≤ 1 := hbasic Q hQind
      have heq : TauCeti.indecomposableMultiplicity ℚ M Q = 2 := by
        rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
            (ModuleCat.biprodIsoProd Q Q).toLinearEquiv,
          TauCeti.indecomposableMultiplicity_prod,
          TauCeti.indecomposableMultiplicity_self hQind' (LinearEquiv.refl ℚ Q)]
      omega,
    fun hbrick ↦ by
      let p : M ⟶ M := biprod.fst ≫ biprod.inl
      have hp_ne : p ≠ 0 := fun h0 ↦ by
        have h1 : (biprod.inl ≫ p ≫ biprod.fst : Q ⟶ Q) = 𝟙 Q := by simp [p]
        rw [h0, zero_comp, comp_zero] at h1; exact hQind.1 ((IsZero.iff_id_eq_zero Q).mpr h1.symm)
      have : IsIso p := hbrick.2 p hp_ne
      have hinr0 : (biprod.inr : Q ⟶ M) = 0 := (cancel_mono p).mp (by simp [p])
      exact hQind.1 ((IsZero.iff_id_eq_zero Q).mpr <| by
        calc (𝟙 Q : Q ⟶ Q) = biprod.inr ≫ biprod.snd := by simp
          _ = 0 := by rw [hinr0, zero_comp])⟩

/-- Witness over `DualNumber ℚ`: the regular module `DualNumber ℚ` is indecomposable, basic,
with `numIndecSummands = 1`, yet is **not** a brick (multiplication by `ε` is nonzero and
non-invertible). -/
theorem dualNumber_rat_regular_witness :
    let Λ := DualNumber ℚ
    let M : ModuleCat.{0} Λ := ModuleCat.of Λ Λ
    FiniteDimensional ℚ Λ ∧ Indecomposable M ∧ (∀ _ : IsArtinian Λ M, IsBasic M) ∧
      numIndecSummands M = 1 ∧ ¬ IsBrick M := by
  let Λ := DualNumber ℚ; let M : ModuleCat.{0} Λ := ModuleCat.of Λ Λ
  have hΛfin : FiniteDimensional ℚ Λ := FiniteDimensional.of_injective
    ({ toFun := fun x : Λ ↦ (x.fst, x.snd), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Λ →ₗ[ℚ] ℚ × ℚ)
    fun a b h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hlocal : IsLocalRing (End M) :=
    ({ toFun := fun a ↦ End.of (ModuleCat.ofHom (LinearMap.mulRight Λ a))
       invFun := fun f ↦ f.asHom.hom 1
       left_inv := fun a ↦ by simp
       right_inv := fun f ↦ by
         apply End.ext; apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
         change x * f.asHom.hom 1 = f.asHom.hom x
         rw [← smul_eq_mul, ← f.asHom.hom.map_smul, smul_eq_mul, mul_one]
       map_mul' := fun a b ↦ by
         apply End.ext; apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
         change x * (a * b) = (x * b) * a; ring
       map_add' := fun a b ↦ by
         apply End.ext; apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
         change x * (a + b) = x * a + x * b; ring } : Λ ≃+* End M).isLocalRing
  have : IsArtinianRing Λ := IsArtinianRing.of_finite ℚ Λ
  have hMind : Indecomposable M :=
    (TauCeti.indecomposable_iff_isLocalRing_end M (TauCeti.isFiniteLength_of_finite Λ M)).mpr hlocal
  refine ⟨hΛfin, hMind, fun _ ↦ IsBasic.of_indecomposable hMind,
    numIndecSummands_of_indecomposable hMind, fun hbrick ↦ ?_⟩
  let f : M ⟶ M := ModuleCat.ofHom (LinearMap.mulRight Λ (DualNumber.eps : Λ))
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (congrArg TrivSqZeroExt.snd
    (by simpa [f] using ConcreteCategory.congr_hom h0 (1 : Λ)) : (DualNumber.eps : Λ).snd = 0)
  have : IsIso f := hbrick.2 f hf_ne
  have hff : f ≫ f = 0 := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
    change (x * DualNumber.eps) * DualNumber.eps = 0
    rw [mul_assoc, DualNumber.eps_mul_eps, mul_zero]
  exact hf_ne ((cancel_epi f).mp (by simpa using hff))

end ConcreteWitnesses

end ModuleCat
