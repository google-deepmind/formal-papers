module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.Disk
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Zero-Differential Complexes and Elementary Disk Complexes

This module develops the homological and homotopy-theoretic properties of complexes with zero
differential, binary biproducts of homological complexes in categories with zero morphisms, and
elementary two-term disk complexes in homological algebra.

## Main definitions

- `PaperLib.HomologicalComplex.instHasBinaryBiproductOfTermwise`,
  `PaperLib.HomologicalComplex.instPreservesBinaryBiproductEvalOfTermwise`,
  `PaperLib.HomologicalComplex.biprodXIso'`: binary biproducts of homological complexes and
  preservation by degreewise evaluation under `[HasZeroMorphisms C]`.
- `PaperLib.HomologicalComplex.HasZeroDifferential`: predicate stating that all differentials of a
  homological complex vanish.
- `PaperLib.HomotopyEquiv.toIsoOfHasZeroDifferential`: promotion of a homotopy equivalence between
  zero-differential complexes to an isomorphism of complexes.
- `PaperLib.HomologicalComplex.doubleHomotopyOfIsIso`: explicit square-zero contracting homotopy
  for a two-term complex `double f hi₀₁` associated to an isomorphism `f`.
- `PaperLib.HomologicalComplex.diskComplex`, `PaperLib.HomologicalComplex.diskComplexHomotopy`:
  elementary two-term disk complexes and their canonical contracting homotopies.
- `PaperLib.CochainComplex.diskComplexNegOneZeroIsoDisk`: canonical comparison isomorphism
  identifying `PaperLib.HomologicalComplex.diskComplex (ComplexShape.up ℤ)` in degrees `-1` and `0`
  with `CochainComplex.disk`.

## Main results

- `PaperLib.HomologicalComplex.inl_f_comp_biprod_d_comp_fst_f`,
  `PaperLib.HomologicalComplex.inr_f_comp_biprod_d_comp_snd_f`,
  `PaperLib.HomologicalComplex.biprodX_ext_from'`,
  `PaperLib.HomologicalComplex.biprodX_ext_to'`,
  `PaperLib.HomologicalComplex.biprod_d_eq`: degreewise matrix projections and extensionality for
  binary biproducts of homological complexes.
- `PaperLib.HomologicalComplex.hasZeroDifferential_graded`,
  `PaperLib.HomologicalComplex.hasZeroDifferential_single`,
  `PaperLib.HomologicalComplex.HasZeroDifferential.of_iso`,
  `PaperLib.CategoryTheory.Iso.hasZeroDifferential_iff`,
  `PaperLib.HomologicalComplex.hasZeroDifferential_biprod_iff`,
  `PaperLib.HomologicalComplex.hasZeroDifferential_double_iff`: permanence and characterization laws
  for `PaperLib.HomologicalComplex.HasZeroDifferential`.
- `PaperLib.Homotopy.eq_of_hasZeroDifferential`,
  `PaperLib.HomologicalComplex.HasZeroDifferential.nonempty_homotopyEquiv_iff_nonempty_iso`,
  `PaperLib.HomologicalComplex.HasZeroDifferential.nonempty_homotopy_id_zero_iff`: homotopy
  rigidity of zero-differential complexes and contractibility characterization by degreewise
  vanishing.
- `PaperLib.HomologicalComplex.nonempty_homotopy_id_zero_double_iff`,
  `PaperLib.HomologicalComplex.nonempty_homotopy_id_zero_diskComplex`,
  `PaperLib.HomologicalComplex.diskComplexHomotopy_hom_self`,
  `PaperLib.HomologicalComplex.diskComplexHomotopy_hom_comp_hom`: contractibility criterion for
  `double f hi₀₁` and square-zero contracting homotopy laws for elementary disk complexes.
- `PaperLib.CochainComplex.diskComplexNegOneZeroIsoDisk_hom_f_neg_one`,
  `PaperLib.CochainComplex.diskComplexNegOneZeroIsoDisk_hom_f_zero`,
  `PaperLib.CochainComplex.diskComplexNegOneZeroIsoDisk_inv_f_neg_one`,
  `PaperLib.CochainComplex.diskComplexNegOneZeroIsoDisk_inv_f_zero`: degreewise comparison formulas
  with `CochainComplex.disk`.
- `PaperLib.HomologicalComplex.hasZeroDifferential_single_zero_int`,
  `PaperLib.HomologicalComplex.not_isZero_single_zero_int`,
  `PaperLib.HomologicalComplex.not_nonempty_homotopy_id_zero_single_zero_int`,
  `PaperLib.HomologicalComplex.not_hasZeroDifferential_diskComplex_one_zero_int`,
  `PaperLib.HomologicalComplex.nonempty_homotopy_id_zero_diskComplex_one_zero_int`,
  `PaperLib.HomologicalComplex.not_hasZeroDifferential_double_two_smul_int`,
  `PaperLib.HomologicalComplex.not_nonempty_homotopy_id_zero_double_two_smul_int`,
  `PaperLib.HomologicalComplex.exists_nontrivial_hasZeroDifferential`,
  `PaperLib.HomologicalComplex.exists_nontrivial_not_hasZeroDifferential`,
  `PaperLib.HomologicalComplex.exists_nontrivial_not_nonempty_homotopy_id_zero_double`:
  separation witnesses on `ChainComplex (ModuleCat ℤ) ℕ`.

## References

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9781139644136`.
- Joseph J. Rotman, *An Introduction to Homological Algebra*, Springer, New York, 2008.
  DOI: `10.1007/b98977`.
- Peter J. Hilton and Urs Stammbach, *A Course in Homological Algebra*, Springer, New York, 1997.
  DOI: `10.1007/978-1-4419-8566-8`.
- Saunders Mac Lane, *Homology*, Springer-Verlag, Berlin, 1963.
  DOI: `10.1007/978-3-642-62029-4`.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, Princeton,
  NJ, 1956. DOI: `10.1515/9781400883844`.
* Wajid Mannan, *Homotopy types of truncated projective resolutions*, arXiv:2308.11871 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Category Limits

namespace PaperLib

namespace HomologicalComplex

open _root_.HomologicalComplex

section BinaryBiproduct

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- When termwise binary biproducts `K.X i ⊞ L.X i` exist in a category with zero morphisms, the
binary biproduct `K ⊞ L` of homological complexes exists. -/
scoped instance instHasBinaryBiproductOfTermwise (K L : HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (K.X i) (L.X i)] : HasBinaryBiproduct K L := by
  let b : BinaryBicone K L :=
    { pt :=
        { X := fun i ↦ K.X i ⊞ L.X i
          d := fun i j ↦ biprod.map (K.d i j) (L.d i j)
          shape := fun i j hij ↦ by ext <;> simp [K.shape i j hij, L.shape i j hij]
          d_comp_d' := fun _ _ _ _ _ ↦ by ext <;> simp }
      fst := { f := fun _ ↦ biprod.fst, comm' := fun i j _ ↦ (biprod.map_fst (K.d i j) _).symm }
      snd := { f := fun _ ↦ biprod.snd, comm' := fun i j _ ↦ (biprod.map_snd _ (L.d i j)).symm }
      inl := { f := fun _ ↦ biprod.inl, comm' := fun i j _ ↦ biprod.inl_map (K.d i j) _ }
      inr := { f := fun _ ↦ biprod.inr, comm' := fun i j _ ↦ biprod.inr_map _ (L.d i j) }
      inl_fst := by ext; exact biprod.inl_fst
      inl_snd := by ext; exact biprod.inl_snd
      inr_fst := by ext; exact biprod.inr_fst
      inr_snd := by ext; exact biprod.inr_snd }
  exact HasBinaryBiproduct.mk
    { bicone := b
      isBilimit :=
        { isLimit := isLimitOfEval (pair K L) b.toCone fun i ↦
            (isLimitMapConeBinaryFanEquiv (eval C c i) b.fst b.snd).symm
              (BinaryBiproduct.isLimit (K.X i) (L.X i))
          isColimit := isColimitOfEval (pair K L) b.toCocone fun i ↦
            (isColimitMapCoconeBinaryCofanEquiv (eval C c i) b.inl b.inr).symm
              (BinaryBiproduct.isColimit (K.X i) (L.X i)) } }

/-- The degree-`i` evaluation functor `eval C c i` preserves binary biproducts of homological
complexes whenever termwise binary biproducts exist. -/
scoped instance instPreservesBinaryBiproductEvalOfTermwise (K L : HomologicalComplex C c)
    [∀ j, HasBinaryBiproduct (K.X j) (L.X j)] (i : ι) :
    PreservesBinaryBiproduct K L (eval C c i) := by
  have : ∀ n : ι, HasLimit (pair K L ⋙ eval C c n) := fun n ↦ by
    have e : _ ≅ pair (K.X n) (L.X n) := diagramIsoPair (pair K L ⋙ eval C c n)
    exact hasLimit_of_iso e.symm
  have : ∀ n : ι, HasColimit (pair K L ⋙ eval C c n) := fun n ↦ by
    have e : _ ≅ pair (K.X n) (L.X n) := diagramIsoPair (pair K L ⋙ eval C c n)
    exact hasColimit_of_iso e
  exact
    { preserves := fun {b} hb ↦
        ⟨{ isLimit := mapIsLimitOfPreservesOfIsLimit (eval C c i) b.fst b.snd hb.isLimit
           isColimit :=
             mapIsColimitOfPreservesOfIsColimit (eval C c i) b.inl b.inr hb.isColimit }⟩ }

/-- Canonical degree-`i` isomorphism `(K ⊞ L).X i ≅ K.X i ⊞ L.X i` in any category with zero
morphisms and termwise binary biproducts. -/
noncomputable def biprodXIso' (K L : HomologicalComplex C c)
    [∀ j, HasBinaryBiproduct (K.X j) (L.X j)] (i : ι) :
    (K ⊞ L).X i ≅ K.X i ⊞ L.X i :=
  (eval C c i).mapBiprod K L

/-- Definitional equality for `biprodXIso'`. -/
lemma biprodXIso'_def (K L : HomologicalComplex C c)
    [∀ j, HasBinaryBiproduct (K.X j) (L.X j)] (i : ι) :
    biprodXIso' K L i = (eval C c i).mapBiprod K L := by
  rfl

/-- Explicit lift formula for the forward morphism of `biprodXIso'`. -/
lemma biprodXIso'_hom (K L : HomologicalComplex C c)
    [∀ j, HasBinaryBiproduct (K.X j) (L.X j)] (i : ι) :
    (biprodXIso' K L i).hom =
      biprod.lift ((biprod.fst : K ⊞ L ⟶ K).f i) ((biprod.snd : K ⊞ L ⟶ L).f i) := by
  rfl

/-- Explicit desc formula for the inverse morphism of `biprodXIso'`. -/
lemma biprodXIso'_inv (K L : HomologicalComplex C c)
    [∀ j, HasBinaryBiproduct (K.X j) (L.X j)] (i : ι) :
    (biprodXIso' K L i).inv =
      biprod.desc ((biprod.inl : K ⟶ K ⊞ L).f i) ((biprod.inr : L ⟶ K ⊞ L).f i) := by
  rfl

/-- Two morphisms out of `(K ⊞ L).X i` are equal if their precompositions with the degree-`i`
inclusions `(biprod.inl : K ⟶ K ⊞ L).f i` and `(biprod.inr : L ⟶ K ⊞ L).f i` agree. -/
lemma biprodX_ext_from' {K L : HomologicalComplex C c}
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] {A : C} {i : ι}
    {f g : (K ⊞ L).X i ⟶ A}
    (h₁ : (biprod.inl : K ⟶ K ⊞ L).f i ≫ f = (biprod.inl : K ⟶ K ⊞ L).f i ≫ g)
    (h₂ : (biprod.inr : L ⟶ K ⊞ L).f i ≫ f = (biprod.inr : L ⟶ K ⊞ L).f i ≫ g) :
    f = g := by
  rw [← cancel_epi (biprodXIso' K L i).inv]
  apply biprod.hom_ext'
  · simpa only [biprodXIso'_inv, biprod.inl_desc_assoc] using h₁
  · simpa only [biprodXIso'_inv, biprod.inr_desc_assoc] using h₂

/-- Two morphisms into `(K ⊞ L).X i` are equal if their postcompositions with the degree-`i`
projections `(biprod.fst : K ⊞ L ⟶ K).f i` and `(biprod.snd : K ⊞ L ⟶ L).f i` agree. -/
lemma biprodX_ext_to' {K L : HomologicalComplex C c}
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] {A : C} {i : ι}
    {f g : A ⟶ (K ⊞ L).X i}
    (h₁ : f ≫ (biprod.fst : K ⊞ L ⟶ K).f i = g ≫ (biprod.fst : K ⊞ L ⟶ K).f i)
    (h₂ : f ≫ (biprod.snd : K ⊞ L ⟶ L).f i = g ≫ (biprod.snd : K ⊞ L ⟶ L).f i) :
    f = g := by
  rw [← cancel_mono (biprodXIso' K L i).hom]
  apply biprod.hom_ext
  · simpa only [biprodXIso'_hom, assoc, biprod.lift_fst] using h₁
  · simpa only [biprodXIso'_hom, assoc, biprod.lift_snd] using h₂

/-- Degree-`i` retraction identity `(biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprod.fst : K ⊞ L ⟶ K).f i =
𝟙 (K.X i)` in a category with zero morphisms. -/
@[reassoc (attr := scoped simp)]
lemma inl_f_comp_fst_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i : ι) :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprod.fst : K ⊞ L ⟶ K).f i = 𝟙 (K.X i) := by
  rw [← comp_f, biprod.inl_fst, id_f]

/-- Degree-`i` orthogonality `(biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprod.snd : K ⊞ L ⟶ L).f i = 0` in
a category with zero morphisms. -/
@[reassoc (attr := scoped simp)]
lemma inl_f_comp_snd_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i : ι) :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (biprod.snd : K ⊞ L ⟶ L).f i = 0 := by
  rw [← comp_f, biprod.inl_snd, zero_f]

/-- Degree-`i` orthogonality `(biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprod.fst : K ⊞ L ⟶ K).f i = 0` in
a category with zero morphisms. -/
@[reassoc (attr := scoped simp)]
lemma inr_f_comp_fst_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i : ι) :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprod.fst : K ⊞ L ⟶ K).f i = 0 := by
  rw [← comp_f, biprod.inr_fst, zero_f]

/-- Degree-`i` retraction identity `(biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprod.snd : K ⊞ L ⟶ L).f i =
𝟙 (L.X i)` in a category with zero morphisms. -/
@[reassoc (attr := scoped simp)]
lemma inr_f_comp_snd_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i : ι) :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (biprod.snd : K ⊞ L ⟶ L).f i = 𝟙 (L.X i) := by
  rw [← comp_f, biprod.inr_snd, id_f]

/-- Upper-left matrix entry of `(K ⊞ L).d i j`: precomposing with `biprod.inl` and postcomposing
with `biprod.fst` recovers `K.d i j`. -/
@[reassoc]
lemma inl_f_comp_biprod_d_comp_fst_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i j : ι) :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (K ⊞ L).d i j ≫ (biprod.fst : K ⊞ L ⟶ K).f j = K.d i j := by
  simp

/-- Lower-right matrix entry of `(K ⊞ L).d i j`: precomposing with `biprod.inr` and postcomposing
with `biprod.snd` recovers `L.d i j`. -/
@[reassoc]
lemma inr_f_comp_biprod_d_comp_snd_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i j : ι) :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (K ⊞ L).d i j ≫ (biprod.snd : K ⊞ L ⟶ L).f j = L.d i j := by
  simp

/-- Off-diagonal `(K, L)` matrix entry of `(K ⊞ L).d i j` vanishes. -/
@[reassoc]
lemma inl_f_comp_biprod_d_comp_snd_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i j : ι) :
    (biprod.inl : K ⟶ K ⊞ L).f i ≫ (K ⊞ L).d i j ≫ (biprod.snd : K ⊞ L ⟶ L).f j = 0 := by
  simp

/-- Off-diagonal `(L, K)` matrix entry of `(K ⊞ L).d i j` vanishes. -/
@[reassoc]
lemma inr_f_comp_biprod_d_comp_fst_f (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i j : ι) :
    (biprod.inr : L ⟶ K ⊞ L).f i ≫ (K ⊞ L).d i j ≫ (biprod.fst : K ⊞ L ⟶ K).f j = 0 := by
  simp

/-- Under the degreewise biproduct isomorphisms `biprodXIso'`, the differential of `K ⊞ L` is
`biprod.map (K.d i j) (L.d i j)`. -/
lemma biprod_d_eq (K L : HomologicalComplex C c)
    [∀ k, HasBinaryBiproduct (K.X k) (L.X k)] (i j : ι) :
    (K ⊞ L).d i j =
      (biprodXIso' K L i).hom ≫ biprod.map (K.d i j) (L.d i j) ≫ (biprodXIso' K L j).inv := by
  rw [← cancel_epi (biprodXIso' K L i).inv, ← cancel_mono (biprodXIso' K L j).hom]
  simp only [Iso.inv_hom_id_assoc, assoc, Iso.inv_hom_id, comp_id]
  ext <;> simp [biprodXIso'_inv, biprodXIso'_hom]

end BinaryBiproduct

section ZeroDifferential

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- A homological complex $K$ has zero differential if $d_{i,j}^K = 0$ for all degrees $i, j$. -/
@[expose]
def HasZeroDifferential (K : HomologicalComplex C c) : Prop :=
  ∀ i j : ι, K.d i j = 0

/-- Definitional equality for `HasZeroDifferential`. -/
lemma hasZeroDifferential_def (K : HomologicalComplex C c) :
    HasZeroDifferential K = ∀ i j : ι, K.d i j = 0 :=
  rfl

/-- Unfolding equivalence characterizing `HasZeroDifferential` by degreewise vanishing of `K.d`. -/
@[grind =]
lemma hasZeroDifferential_iff {K : HomologicalComplex C c} :
    HasZeroDifferential K ↔ ∀ i j : ι, K.d i j = 0 :=
  Iff.rfl

/-- Every differential of a complex satisfying `HasZeroDifferential` vanishes. -/
lemma HasZeroDifferential.d_eq_zero {K : HomologicalComplex C c} (hK : HasZeroDifferential K)
    (i j : ι) : K.d i j = 0 :=
  hK i j

/-- The graded complex `graded c E` on any family of objects `E : ι → C` has zero differential. -/
@[simp high]
lemma hasZeroDifferential_graded (c : ComplexShape ι) (E : ι → C) :
    HasZeroDifferential (graded c E) :=
  fun _ _ ↦ rfl

/-- Any single-degree complex `((single C c i).obj X)` has zero differential. -/
@[simp high]
lemma hasZeroDifferential_single [HasZeroObject C] [DecidableEq ι] (c : ComplexShape ι) (i : ι)
    (X : C) : HasZeroDifferential ((single C c i).obj X) :=
  fun _ _ ↦ rfl

/-- Having zero differential transfers across an isomorphism of homological complexes. -/
lemma HasZeroDifferential.of_iso {K L : HomologicalComplex C c} (hK : HasZeroDifferential K)
    (e : K ≅ L) : HasZeroDifferential L := by
  intro i j
  rw [← cancel_epi (e.hom.f i), e.hom.comm, hK.d_eq_zero, zero_comp, comp_zero]

end ZeroDifferential

end HomologicalComplex

namespace CategoryTheory.Iso

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- Isomorphic homological complexes simultaneously have or fail to have zero differential. -/
lemma hasZeroDifferential_iff {K L : _root_.HomologicalComplex C c}
    (e : K ≅ L) : HomologicalComplex.HasZeroDifferential K ↔
      HomologicalComplex.HasZeroDifferential L :=
  ⟨fun hK ↦ hK.of_iso e, fun hL ↦ hL.of_iso e.symm⟩

end CategoryTheory.Iso

namespace HomologicalComplex

open _root_.HomologicalComplex

section ZeroDifferential

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- A binary biproduct `K ⊞ L` of homological complexes in a category with zero morphisms has zero
differential if and only if both `K` and `L` have zero differential. -/
theorem hasZeroDifferential_biprod_iff (K L : HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (K.X i) (L.X i)] :
    HasZeroDifferential (K ⊞ L) ↔ HasZeroDifferential K ∧ HasZeroDifferential L := by
  constructor
  · intro hKL
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [← inl_f_comp_biprod_d_comp_fst_f K L i j, hKL.d_eq_zero, zero_comp, comp_zero]
    · rw [← inr_f_comp_biprod_d_comp_snd_f K L i j, hKL.d_eq_zero, zero_comp, comp_zero]
  · rintro ⟨hK, hL⟩ i j
    apply biprodX_ext_from'
    · rw [comp_zero, (biprod.inl : K ⟶ K ⊞ L).comm, hK.d_eq_zero, zero_comp]
    · rw [comp_zero, (biprod.inr : L ⟶ K ⊞ L).comm, hL.d_eq_zero, zero_comp]

/-- A two-term complex `double f hi₀₁` on distinct related indices `i₀ ≠ i₁` has zero differential
if and only if `f = 0`. -/
theorem hasZeroDifferential_double_iff [HasZeroObject C] {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    HasZeroDifferential (double f hi₀₁) ↔ f = 0 := by
  constructor
  · intro hzero
    have hd := hzero.d_eq_zero i₀ i₁
    rw [double_d f hi₀₁ h] at hd
    rw [← cancel_epi (doubleXIso₀ f hi₀₁).hom, ← cancel_mono (doubleXIso₁ f hi₀₁ h).inv]
    simpa only [Category.assoc, zero_comp, comp_zero] using hd
  · rintro rfl i j
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = i₁
      · subst hj
        rw [double_d _ hi₀₁ h, zero_comp, comp_zero]
      · exact double_d_eq_zero₁ _ hi₀₁ _ _ hj
    · exact double_d_eq_zero₀ _ hi₀₁ _ _ hi

/-- Elementary disk complex on an object `X : C` supported along `hi₀₁ : c.Rel i₀ i₁`, defined as
`double (𝟙 X) hi₀₁`. -/
@[expose]
noncomputable def diskComplex [HasZeroObject C] (c : ComplexShape ι) {i₀ i₁ : ι}
    (hi₀₁ : c.Rel i₀ i₁) (X : C) : HomologicalComplex C c :=
  double (𝟙 X) hi₀₁

/-- Definitional equality for `diskComplex`. -/
lemma diskComplex_def [HasZeroObject C] (c : ComplexShape ι) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)
    (X : C) : diskComplex c hi₀₁ X = double (𝟙 X) hi₀₁ :=
  rfl

end ZeroDifferential

end HomologicalComplex

namespace Homotopy

open _root_.HomologicalComplex

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}

/-- Any chain homotopy between morphisms of zero-differential complexes is an equality of chain
maps. -/
theorem eq_of_hasZeroDifferential {K L : _root_.HomologicalComplex C c} {f g : K ⟶ L}
    (hK : HomologicalComplex.HasZeroDifferential K)
    (hL : HomologicalComplex.HasZeroDifferential L) (H : _root_.Homotopy f g) :
    f = g := by
  ext i
  have hd : dNext i H.hom = 0 := by
    rw [dNext_eq_dFrom_fromNext]
    change K.d i (c.next i) ≫ fromNext i H.hom = 0
    rw [hK.d_eq_zero, zero_comp]
  have hp : prevD i H.hom = 0 := by
    rw [prevD_eq_toPrev_dTo]
    change toPrev i H.hom ≫ L.d (c.prev i) i = 0
    rw [hL.d_eq_zero, comp_zero]
  rw [H.comm i, hd, hp, add_zero, zero_add]

end Homotopy

namespace HomotopyEquiv

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}

/-- A homotopy equivalence between zero-differential complexes is an isomorphism of complexes. -/
def toIsoOfHasZeroDifferential {K L : _root_.HomologicalComplex C c}
    (e : _root_.HomotopyEquiv K L) (hK : HomologicalComplex.HasZeroDifferential K)
    (hL : HomologicalComplex.HasZeroDifferential L) :
    K ≅ L where
  hom := e.hom
  inv := e.inv
  hom_inv_id := PaperLib.Homotopy.eq_of_hasZeroDifferential hK hK e.homotopyHomInvId
  inv_hom_id := PaperLib.Homotopy.eq_of_hasZeroDifferential hL hL e.homotopyInvHomId

/-- Forward chain map of `toIsoOfHasZeroDifferential e hK hL` is `e.hom`. -/
@[simp]
lemma toIsoOfHasZeroDifferential_hom {K L : _root_.HomologicalComplex C c}
    (e : _root_.HomotopyEquiv K L) (hK : HomologicalComplex.HasZeroDifferential K)
    (hL : HomologicalComplex.HasZeroDifferential L) :
    (toIsoOfHasZeroDifferential e hK hL).hom = e.hom := by
  rfl

/-- Inverse chain map of `toIsoOfHasZeroDifferential e hK hL` is `e.inv`. -/
@[simp]
lemma toIsoOfHasZeroDifferential_inv {K L : _root_.HomologicalComplex C c}
    (e : _root_.HomotopyEquiv K L) (hK : HomologicalComplex.HasZeroDifferential K)
    (hL : HomologicalComplex.HasZeroDifferential L) :
    (toIsoOfHasZeroDifferential e hK hL).inv = e.inv := by
  rfl

end HomotopyEquiv

namespace HomologicalComplex

open _root_.HomologicalComplex

section PreadditiveZeroDifferential

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}

/-- Two zero-differential complexes are chain-homotopy equivalent if and only if they are
isomorphic as complexes. -/
theorem HasZeroDifferential.nonempty_homotopyEquiv_iff_nonempty_iso
    {K L : HomologicalComplex C c} (hK : HasZeroDifferential K) (hL : HasZeroDifferential L) :
    Nonempty (_root_.HomotopyEquiv K L) ↔ Nonempty (K ≅ L) :=
  ⟨fun ⟨e⟩ ↦ ⟨PaperLib.HomotopyEquiv.toIsoOfHasZeroDifferential e hK hL⟩,
    fun ⟨e⟩ ↦ ⟨_root_.HomotopyEquiv.ofIso e⟩⟩

/-- A zero-differential complex is contractible if and only if every term `K.X i` is a zero
object. -/
theorem HasZeroDifferential.nonempty_homotopy_id_zero_iff {K : HomologicalComplex C c}
    (hK : HasZeroDifferential K) :
    Nonempty (_root_.Homotopy (𝟙 K) 0) ↔ ∀ i : ι, IsZero (K.X i) := by
  constructor
  · rintro ⟨H⟩ i
    have hid := PaperLib.Homotopy.eq_of_hasZeroDifferential hK hK H
    rw [IsZero.iff_id_eq_zero]
    simpa only [id_f, zero_f] using congr_hom hid i
  · intro hzero
    refine ⟨{
      hom := 0
      zero := fun _ _ _ ↦ rfl
      comm := fun i ↦ ?_ }⟩
    rw [map_zero, map_zero, zero_f, id_f, add_zero, add_zero]
    exact (hzero i).eq_of_src _ _

end PreadditiveZeroDifferential

section ElementaryDisk

variable {C ι : Type*} [Category* C] [Preadditive C] [HasZeroObject C] {c : ComplexShape ι}

section DoubleContractibility

variable {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)

/-- Explicit contracting homotopy on `double f hi₀₁` when `f : X₀ ⟶ X₁` is an isomorphism and
`i₀ ≠ i₁`, given in degree `(i₁, i₀)` by `inv f` transported along `doubleXIso₁` and
`doubleXIso₀`. -/
noncomputable def doubleHomotopyOfIsIso (h : i₀ ≠ i₁) [IsIso f] :
    Homotopy (𝟙 (double f hi₀₁)) 0 := by
  classical
  let s : ∀ a b : ι, (double f hi₀₁).X a ⟶ (double f hi₀₁).X b := fun a b ↦
    if hab : a = i₁ ∧ b = i₀ then
      eqToHom (by rw [hab.1]) ≫ (doubleXIso₁ f hi₀₁ h).hom ≫ inv f ≫
        (doubleXIso₀ f hi₀₁).inv ≫ eqToHom (by rw [hab.2])
    else 0
  have hs_self : s i₁ i₀ = (doubleXIso₁ f hi₀₁ h).hom ≫ inv f ≫ (doubleXIso₀ f hi₀₁).inv := by
    simp [s]
  refine
    { hom := s
      zero := fun a b hab ↦ ?_
      comm := fun i ↦ ?_ }
  · dsimp only [s]
    rw [dite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hab hi₀₁
  · rw [zero_f, add_zero, id_f]
    by_cases hi₀ : i = i₀
    · subst hi₀
      have hp : prevD i s = 0 := by
        rw [prevD_eq_toPrev_dTo]
        change toPrev i s ≫ (double f hi₀₁).d (c.prev i) i = 0
        rw [double_d_eq_zero₁ f hi₀₁ _ _ h, comp_zero]
      rw [hp, add_zero, dNext_eq s hi₀₁, hs_self, double_d f hi₀₁ h]
      simp
    · by_cases hi₁ : i = i₁
      · subst hi₁
        have hd : dNext i s = 0 := by
          rw [dNext_eq_dFrom_fromNext]
          change (double f hi₀₁).d i (c.next i) ≫ fromNext i s = 0
          rw [double_d_eq_zero₀ f hi₀₁ _ _ h.symm, zero_comp]
        rw [hd, zero_add, prevD_eq s hi₀₁, hs_self, double_d f hi₀₁ h]
        simp
      · exact (isZero_double_X f hi₀₁ i hi₀ hi₁).eq_of_src _ _

/-- In degrees `(i₁, i₀)`, `doubleHomotopyOfIsIso` transports `inv f` across `doubleXIso₁` and
`doubleXIso₀`. -/
@[simp]
lemma doubleHomotopyOfIsIso_hom_self (h : i₀ ≠ i₁) [IsIso f] :
    (doubleHomotopyOfIsIso f hi₀₁ h).hom i₁ i₀ =
      (doubleXIso₁ f hi₀₁ h).hom ≫ inv f ≫ (doubleXIso₀ f hi₀₁).inv := by
  classical
  simp [doubleHomotopyOfIsIso]

/-- Outside degrees `(i₁, i₀)`, the components of `doubleHomotopyOfIsIso` vanish. -/
lemma doubleHomotopyOfIsIso_hom_eq_zero (h : i₀ ≠ i₁) [IsIso f] {a b : ι}
    (hab : a ≠ i₁ ∨ b ≠ i₀) :
    (doubleHomotopyOfIsIso f hi₀₁ h).hom a b = 0 := by
  classical
  dsimp [doubleHomotopyOfIsIso]
  rw [dite_eq_right]
  tauto

/-- Square-zero (2-step nilpotency) property of the contracting homotopy
`doubleHomotopyOfIsIso`: any two composable components compose to zero. -/
@[simp, reassoc]
lemma doubleHomotopyOfIsIso_hom_comp_hom (h : i₀ ≠ i₁) [IsIso f] (a b k : ι) :
    (doubleHomotopyOfIsIso f hi₀₁ h).hom a b ≫ (doubleHomotopyOfIsIso f hi₀₁ h).hom b k = 0 := by
  by_cases hb : b = i₀
  · subst hb
    rw [doubleHomotopyOfIsIso_hom_eq_zero f hi₀₁ h (Or.inl h), comp_zero]
  · rw [doubleHomotopyOfIsIso_hom_eq_zero f hi₀₁ h (Or.inr hb), zero_comp]

/-- For distinct related indices `i₀ ≠ i₁`, the two-term complex `double f hi₀₁` is contractible
if and only if `f` is an isomorphism. -/
theorem nonempty_homotopy_id_zero_double_iff (h : i₀ ≠ i₁) :
    Nonempty (Homotopy (𝟙 (double f hi₀₁)) 0) ↔ IsIso f := by
  constructor
  · rintro ⟨H⟩
    have hp₀ : prevD i₀ H.hom = 0 := by
      rw [prevD_eq_toPrev_dTo]
      change toPrev i₀ H.hom ≫ (double f hi₀₁).d (c.prev i₀) i₀ = 0
      rw [double_d_eq_zero₁ f hi₀₁ _ _ h, comp_zero]
    have hd₁ : dNext i₁ H.hom = 0 := by
      rw [dNext_eq_dFrom_fromNext]
      change (double f hi₀₁).d i₁ (c.next i₁) ≫ fromNext i₁ H.hom = 0
      rw [double_d_eq_zero₀ f hi₀₁ _ _ h.symm, zero_comp]
    have hc₀ := H.comm i₀
    rw [id_f, zero_f, add_zero, hp₀, add_zero, dNext_eq H.hom hi₀₁] at hc₀
    have hc₁ := H.comm i₁
    rw [id_f, zero_f, add_zero, hd₁, zero_add, prevD_eq H.hom hi₀₁] at hc₁
    have hiso_d : IsIso ((double f hi₀₁).d i₀ i₁) := ⟨H.hom i₁ i₀, hc₀.symm, hc₁.symm⟩
    have hf : f = (doubleXIso₀ f hi₀₁).inv ≫ (double f hi₀₁).d i₀ i₁ ≫
        (doubleXIso₁ f hi₀₁ h).hom := by
      simp [double_d f hi₀₁ h]
    rw [hf]
    infer_instance
  · intro _
    exact ⟨doubleHomotopyOfIsIso f hi₀₁ h⟩

end DoubleContractibility

/-- Canonical contracting homotopy of the elementary disk complex `diskComplex c hi₀₁ X` when
`i₀ ≠ i₁`. -/
noncomputable def diskComplexHomotopy {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (X : C) :
    Homotopy (𝟙 (diskComplex c hi₀₁ X)) 0 :=
  doubleHomotopyOfIsIso (𝟙 X) hi₀₁ h

/-- Definitional equality for `diskComplexHomotopy`. -/
lemma diskComplexHomotopy_def {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (X : C) :
    diskComplexHomotopy hi₀₁ h X = doubleHomotopyOfIsIso (𝟙 X) hi₀₁ h := by
  rfl

/-- In degrees `(i₁, i₀)`, `diskComplexHomotopy` transports `𝟙 X` across `doubleXIso₁` and
`doubleXIso₀`. -/
@[simp]
lemma diskComplexHomotopy_hom_self {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (X : C) :
    (diskComplexHomotopy hi₀₁ h X).hom i₁ i₀ =
      (doubleXIso₁ (𝟙 X) hi₀₁ h).hom ≫ (doubleXIso₀ (𝟙 X) hi₀₁).inv := by
  change (doubleHomotopyOfIsIso (𝟙 X) hi₀₁ h).hom i₁ i₀ = _
  simp

/-- Outside degrees `(i₁, i₀)`, the components of `diskComplexHomotopy` vanish. -/
lemma diskComplexHomotopy_hom_eq_zero {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (X : C)
    {a b : ι} (hab : a ≠ i₁ ∨ b ≠ i₀) :
    (diskComplexHomotopy hi₀₁ h X).hom a b = 0 :=
  doubleHomotopyOfIsIso_hom_eq_zero (𝟙 X) hi₀₁ h hab

/-- Square-zero (2-step nilpotency) property of `diskComplexHomotopy`: any two composable
components compose to zero. -/
@[simp, reassoc]
lemma diskComplexHomotopy_hom_comp_hom {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) (X : C)
    (a b k : ι) :
    (diskComplexHomotopy hi₀₁ h X).hom a b ≫ (diskComplexHomotopy hi₀₁ h X).hom b k = 0 :=
  doubleHomotopyOfIsIso_hom_comp_hom (𝟙 X) hi₀₁ h a b k

/-- Every elementary disk complex `diskComplex c hi₀₁ X` on distinct related indices `i₀ ≠ i₁` is
contractible. -/
theorem nonempty_homotopy_id_zero_diskComplex {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁)
    (X : C) : Nonempty (Homotopy (𝟙 (diskComplex c hi₀₁ X)) 0) :=
  ⟨diskComplexHomotopy hi₀₁ h X⟩

end ElementaryDisk

end HomologicalComplex

namespace CochainComplex

open _root_.CochainComplex

section DiskComparison

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- Canonical comparison isomorphism identifying
`PaperLib.HomologicalComplex.diskComplex (ComplexShape.up ℤ)` in degrees `-1` and `0` with
`CochainComplex.disk Q`. -/
noncomputable def diskComplexNegOneZeroIsoDisk (Q : C) :
    HomologicalComplex.diskComplex (ComplexShape.up ℤ)
        (by simp : (ComplexShape.up ℤ).Rel (-1) 0) Q ≅
      _root_.CochainComplex.disk Q := by
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hne : (-1 : ℤ) ≠ 0 := by decide
  change _root_.HomologicalComplex.double (𝟙 Q) hrel ≅ _root_.CochainComplex.disk Q
  refine _root_.HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      if h₀ : n = -1 then
        (_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq h₀ ≪≫
          _root_.HomologicalComplex.doubleXIso₀ (𝟙 Q) hrel ≪≫ (diskXIso₀ Q).symm ≪≫
          ((disk Q).XIsoOfEq h₀).symm
      else if h₁ : n = 0 then
        (_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq h₁ ≪≫
          _root_.HomologicalComplex.doubleXIso₁ (𝟙 Q) hrel hne ≪≫ (diskXIso₁ Q).symm ≪≫
          ((disk Q).XIsoOfEq h₁).symm
      else
        IsZero.iso (_root_.HomologicalComplex.isZero_double_X (𝟙 Q) hrel n h₀ h₁)
          (isZero_disk_X Q n h₀ h₁)) ?_
  intro i j hij
  by_cases hi : i = -1
  · subst hi
    have hj : j = 0 := by simpa using hij.symm
    subst hj
    rw [dite_eq_left rfl, dite_eq_right (by decide), dite_eq_left rfl,
      _root_.HomologicalComplex.double_d (𝟙 Q) hrel hne, disk_d Q]
    simp
  · rw [_root_.HomologicalComplex.double_d_eq_zero₀ (𝟙 Q) hrel i j hi, disk_d_eq_zero Q i j hi,
      comp_zero, zero_comp]

/-- In degree `-1`, the forward morphism of `diskComplexNegOneZeroIsoDisk Q` transports along
`HomologicalComplex.doubleXIso₀` and `CochainComplex.diskXIso₀`. -/
@[simp, reassoc]
lemma diskComplexNegOneZeroIsoDisk_hom_f_neg_one (Q : C) :
    (diskComplexNegOneZeroIsoDisk Q).hom.f (-1) =
      (_root_.HomologicalComplex.doubleXIso₀ (𝟙 Q) (by simp : (ComplexShape.up ℤ).Rel (-1) 0)).hom ≫
        (diskXIso₀ Q).inv := by
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  change ((_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq rfl ≪≫
    _root_.HomologicalComplex.doubleXIso₀ (𝟙 Q) hrel ≪≫ (diskXIso₀ Q).symm ≪≫
    ((disk Q).XIsoOfEq rfl).symm).hom = _
  simp

/-- In degree `0`, the forward morphism of `diskComplexNegOneZeroIsoDisk Q` transports along
`HomologicalComplex.doubleXIso₁` and `CochainComplex.diskXIso₁`. -/
@[simp, reassoc]
lemma diskComplexNegOneZeroIsoDisk_hom_f_zero (Q : C) :
    (diskComplexNegOneZeroIsoDisk Q).hom.f 0 =
      (_root_.HomologicalComplex.doubleXIso₁ (𝟙 Q) (by simp : (ComplexShape.up ℤ).Rel (-1) 0)
          (by decide)).hom ≫
        (diskXIso₁ Q).inv := by
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hne : (-1 : ℤ) ≠ 0 := by decide
  change ((_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq rfl ≪≫
    _root_.HomologicalComplex.doubleXIso₁ (𝟙 Q) hrel hne ≪≫ (diskXIso₁ Q).symm ≪≫
    ((disk Q).XIsoOfEq rfl).symm).hom = _
  simp

/-- In degree `-1`, the inverse morphism of `diskComplexNegOneZeroIsoDisk Q` transports along
`CochainComplex.diskXIso₀` and `HomologicalComplex.doubleXIso₀`. -/
@[simp, reassoc]
lemma diskComplexNegOneZeroIsoDisk_inv_f_neg_one (Q : C) :
    (diskComplexNegOneZeroIsoDisk Q).inv.f (-1) =
      (diskXIso₀ Q).hom ≫
        (_root_.HomologicalComplex.doubleXIso₀ (𝟙 Q)
          (by simp : (ComplexShape.up ℤ).Rel (-1) 0)).inv := by
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  change ((_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq rfl ≪≫
    _root_.HomologicalComplex.doubleXIso₀ (𝟙 Q) hrel ≪≫ (diskXIso₀ Q).symm ≪≫
    ((disk Q).XIsoOfEq rfl).symm).inv = _
  simp

/-- In degree `0`, the inverse morphism of `diskComplexNegOneZeroIsoDisk Q` transports along
`CochainComplex.diskXIso₁` and `HomologicalComplex.doubleXIso₁`. -/
@[simp, reassoc]
lemma diskComplexNegOneZeroIsoDisk_inv_f_zero (Q : C) :
    (diskComplexNegOneZeroIsoDisk Q).inv.f 0 =
      (diskXIso₁ Q).hom ≫
        (_root_.HomologicalComplex.doubleXIso₁ (𝟙 Q) (by simp : (ComplexShape.up ℤ).Rel (-1) 0)
            (by decide)).inv := by
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hne : (-1 : ℤ) ≠ 0 := by decide
  change ((_root_.HomologicalComplex.double (𝟙 Q) hrel).XIsoOfEq rfl ≪≫
    _root_.HomologicalComplex.doubleXIso₁ (𝟙 Q) hrel hne ≪≫ (diskXIso₁ Q).symm ≪≫
    ((disk Q).XIsoOfEq rfl).symm).inv = _
  simp

end DiskComparison

end CochainComplex

namespace HomologicalComplex

open _root_.HomologicalComplex

section SeparationWitnesses

/-- Positive witness on `ChainComplex (ModuleCat ℤ) ℕ`: the single-degree complex of `ℤ` in degree
`0` has zero differential. -/
theorem hasZeroDifferential_single_zero_int :
    HasZeroDifferential ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj
      (ModuleCat.of ℤ ℤ)) :=
  hasZeroDifferential_single (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ)

/-- Non-vanishing witness on `ChainComplex (ModuleCat ℤ) ℕ`: the single-degree complex of `ℤ` in
degree `0` is not a zero object. -/
theorem not_isZero_single_zero_int :
    ¬ IsZero (((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ))) := by
  intro hzero
  have h0 : IsZero (ModuleCat.of ℤ ℤ) := by
    have heval : IsZero (((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of ℤ ℤ)).X 0) :=
      (eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).map_isZero hzero
    exact heval.of_iso (singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ)).symm
  rw [ModuleCat.isZero_of_iff_subsingleton] at h0
  exact not_subsingleton ℤ h0

/-- Non-contractibility witness on `ChainComplex (ModuleCat ℤ) ℕ`: the single-degree complex of
`ℤ` in degree `0` is not contractible. -/
theorem not_nonempty_homotopy_id_zero_single_zero_int :
    ¬ Nonempty (_root_.Homotopy (𝟙 ((single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj
      (ModuleCat.of ℤ ℤ))) 0) := by
  rw [hasZeroDifferential_single_zero_int.nonempty_homotopy_id_zero_iff]
  intro hall
  have h0 : IsZero (ModuleCat.of ℤ ℤ) :=
    (hall 0).of_iso (singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ)).symm
  rw [ModuleCat.isZero_of_iff_subsingleton] at h0
  exact not_subsingleton ℤ h0

/-- Negative witness for `HasZeroDifferential` on `ChainComplex (ModuleCat ℤ) ℕ`: the elementary
disk complex on `ℤ` in degrees `1` and `0` does not have zero differential. -/
theorem not_hasZeroDifferential_diskComplex_one_zero_int :
    ¬ HasZeroDifferential (diskComplex (ComplexShape.down ℕ)
        (by simp : (ComplexShape.down ℕ).Rel 1 0) (ModuleCat.of ℤ ℤ)) := by
  rw [diskComplex_def, hasZeroDifferential_double_iff _ _ (by decide)]
  intro hid
  have h10 : (1 : ℤ) = 0 := by
    simpa using ConcreteCategory.congr_hom hid (1 : ℤ)
  omega

/-- Positive contractibility witness on `ChainComplex (ModuleCat ℤ) ℕ`: the elementary disk
complex on `ℤ` in degrees `1` and `0` admits a contracting homotopy. -/
theorem nonempty_homotopy_id_zero_diskComplex_one_zero_int :
    Nonempty (_root_.Homotopy (𝟙 (diskComplex (ComplexShape.down ℕ)
      (by simp : (ComplexShape.down ℕ).Rel 1 0) (ModuleCat.of ℤ ℤ))) 0) :=
  nonempty_homotopy_id_zero_diskComplex (by simp : (ComplexShape.down ℕ).Rel 1 0) (by decide)
    (ModuleCat.of ℤ ℤ)

/-- Nonzero-differential witness on `ChainComplex (ModuleCat ℤ) ℕ`: the two-term complex
`ℤ --(2 • 𝟙)--> ℤ` in degrees `1` and `0` does not have zero differential. -/
theorem not_hasZeroDifferential_double_two_smul_int :
    ¬ HasZeroDifferential (double ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0)) := by
  rw [hasZeroDifferential_double_iff _ _ (by decide)]
  intro hf0
  have h20 : (2 : ℤ) = 0 := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf0) (1 : ℤ)
  omega

/-- Non-contractibility witness on `ChainComplex (ModuleCat ℤ) ℕ`: the two-term complex
`ℤ --(2 • 𝟙)--> ℤ` in degrees `1` and `0` is not contractible. -/
theorem not_nonempty_homotopy_id_zero_double_two_smul_int :
    ¬ Nonempty (_root_.Homotopy (𝟙 (double ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0))) 0) := by
  rw [nonempty_homotopy_id_zero_double_iff _ _ (by decide)]
  intro hiso
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)
  have hinv : f ≫ inv f = 𝟙 (ModuleCat.of ℤ ℤ) := IsIso.hom_inv_id f
  have h1 : (inv f).hom (f.hom (1 : ℤ)) = (1 : ℤ) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hinv) (1 : ℤ)
  have hf1 : f.hom (1 : ℤ) = 2 := by
    simp [f]
  rw [hf1] at h1
  have h2 : (2 : ℤ) * (inv f).hom (1 : ℤ) = 1 := by
    have hm : (inv f).hom ((2 : ℤ) • (1 : ℤ)) = 1 := by simpa using h1
    rw [map_smul, smul_eq_mul] at hm
    exact hm
  omega

/-- Existential separation witness exhibiting a nontrivial zero-differential complex on
`ChainComplex (ModuleCat ℤ) ℕ` that is neither zero nor contractible. -/
theorem exists_nontrivial_hasZeroDifferential :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ, Nontrivial (K.X 0) ∧
      HasZeroDifferential K ∧ ¬ IsZero K ∧ ¬ Nonempty (_root_.Homotopy (𝟙 K) 0) := by
  refine ⟨(single (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj (ModuleCat.of ℤ ℤ), ?_,
    hasZeroDifferential_single_zero_int, not_isZero_single_zero_int,
    not_nonempty_homotopy_id_zero_single_zero_int⟩
  rw [single_obj_X_self]
  infer_instance

/-- Existential separation witness exhibiting a nontrivial contractible complex on
`ChainComplex (ModuleCat ℤ) ℕ` whose differential is nonzero. -/
theorem exists_nontrivial_not_hasZeroDifferential :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ, Nontrivial (K.X 0) ∧
      ¬ HasZeroDifferential K ∧ Nonempty (_root_.Homotopy (𝟙 K) 0) := by
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  refine ⟨diskComplex (ComplexShape.down ℕ) hrel (ModuleCat.of ℤ ℤ), ?_,
    not_hasZeroDifferential_diskComplex_one_zero_int,
    nonempty_homotopy_id_zero_diskComplex_one_zero_int⟩
  have e : (diskComplex (ComplexShape.down ℕ) hrel (ModuleCat.of ℤ ℤ)).X 0 ≅ ModuleCat.of ℤ ℤ :=
    doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) hrel (by decide)
  exact e.toLinearEquiv.toEquiv.nontrivial

/-- Existential separation witness exhibiting a nontrivial two-term complex on
`ChainComplex (ModuleCat ℤ) ℕ` that is neither zero-differential nor contractible. -/
theorem exists_nontrivial_not_nonempty_homotopy_id_zero_double :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ, Nontrivial (K.X 0) ∧
      ¬ HasZeroDifferential K ∧ ¬ Nonempty (_root_.Homotopy (𝟙 K) 0) := by
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)
  refine ⟨double f hrel, (doubleXIso₁ f hrel (by decide)).toLinearEquiv.toEquiv.nontrivial,
    not_hasZeroDifferential_double_two_smul_int,
    not_nonempty_homotopy_id_zero_double_two_smul_int⟩

end SeparationWitnesses

end HomologicalComplex

end PaperLib
