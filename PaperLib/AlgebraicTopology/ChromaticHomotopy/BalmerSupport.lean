module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic

/-!
# Balmer Support Systems, Zero Loci, Unit Generation, and Principal Thick Subcategories

Reusable Layer 3 extensions to `PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal` and
`PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic`:
1. **Closed subsets and support ideals (`BalmerSpectrum.zeroLocus`, `idealOfSubset`,
   `openKernel`)**: zero loci $Z(\mathcal{F})$ of object families, exact characterization of
   closed subsets of `BalmerSpectrum C` as zero loci, radical thick tensor-ideals
   `idealOfSubset Z = {X | balmerSupport X ⊆ Z}`, and open-set kernels `openKernel U`.
2. **Prop-valued support systems and terminal universality (`IsBalmerSupport`)**: axiomatic
   support assignments $\sigma : C \to \mathcal{P}(X)$ on a pretriangulated monoidal category,
   invariance under isomorphisms, arbitrary `ℤ`-shifts, retracts, and triangle rotations, and
   Balmer's terminal universality theorem constructing a unique continuous map
   `hσ.toBalmerSpectrum : C(X, BalmerSpectrum C)` pulling back `balmerSupport` to `σ`.
3. **Unit-generation tensor-thick theorem**: preimages of a thick subcategory `Q` along
   `tensorRight Y` and `tensorLeft Y` are thick; whenever `𝟙_ C` thick-generates `C`, every thick
   subcategory is a thick tensor-ideal.
4. **Principal thick subcategories (`ObjectProperty.principalThick`,
   `Triangulated.PrincipalThickSubcategory`)**: singly generated thick subcategories with
   `SetLike`, `PartialOrder`, `OrderBot`, biproduct `SemilatticeSup`, and order embedding into
   `Triangulated.ThickSubcategory C`.
5. **Concrete `[Nontrivial]` witnesses**: unit thick-generation and thick-equals-tensor-ideal
   classification on `PeriodicVectorCat K` (specialized to `ℚ`), positive and negative
   `IsBalmerSupport` witnesses, and a strict chain `⊥ < ofObj (𝟙_, 0) < ⊤` with incomparability
   in `PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`.

## Main declarations

- `CategoryTheory.BalmerSpectrum.zeroLocus`,
  `CategoryTheory.BalmerSpectrum.isClosed_iff_eq_zeroLocus`,
  `CategoryTheory.BalmerSpectrum.idealOfSubset`, `CategoryTheory.BalmerSpectrum.openKernel`.
- `CategoryTheory.IsBalmerSupport`, `CategoryTheory.IsBalmerSupport.idealAt`,
  `CategoryTheory.IsBalmerSupport.toBalmerSpectrum`,
  `CategoryTheory.IsBalmerSupport.existsUnique_continuousMap_preimage_balmerSupport`.
- `CategoryTheory.ObjectProperty.isThickTensorIdeal_of_isThick_of_thickClosure_unit_eq_top`,
  `CategoryTheory.ObjectProperty.isThickTensorIdeal_iff_isThick_of_thickClosure_unit_eq_top`.
- `CategoryTheory.ObjectProperty.principalThick`,
  `CategoryTheory.Triangulated.PrincipalThickSubcategory`,
  `CategoryTheory.Triangulated.PrincipalThickSubcategory.toThickSubcategory`.
- `CategoryTheory.PeriodicVectorCat.principalThick_unit_eq_top`,
  `CategoryTheory.PeriodicVectorCat.isThickTensorIdeal_iff_isThick`,
  `CategoryTheory.PeriodicVectorCat.not_isBalmerSupport_const_univ_ratProd`,
  `CategoryTheory.PeriodicVectorCat.bot_lt_ofObj_unit_zero_ratProd`,
  `CategoryTheory.PeriodicVectorCat.ofObj_unit_zero_lt_top_ratProd`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits MonoidalCategory Pretriangulated Triangulated ZeroObject
universe v v₁ v₂ u u₁ u₂

private lemma exists_iso_biprod_of_retract {C : Type u} [Category.{v} C] [HasZeroObject C]
    [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P Q : C} (r : Retract P Q) : ∃ R : C, Nonempty (Q ≅ P ⊞ R) := by
  obtain ⟨R, g, h, hT⟩ := distinguished_cocone_triangle r.i
  have hr1 : r.i⟦(1 : ℤ)⟧' ≫ r.r⟦(1 : ℤ)⟧' = 𝟙 (P⟦(1 : ℤ)⟧) := by
    rw [← Functor.map_comp, r.retract, Functor.map_id]
  have hh0 : h = 0 := by
    have hcomp : h ≫ r.i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    calc h = h ≫ 𝟙 (P⟦(1 : ℤ)⟧) := (Category.comp_id h).symm
      _ = (h ≫ r.i⟦(1 : ℤ)⟧') ≫ r.r⟦(1 : ℤ)⟧' := by rw [← hr1, Category.assoc]
      _ = 0 := by rw [hcomp, Limits.zero_comp]
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hh0
  exact ⟨R, ⟨e⟩⟩

/-! ### 1. Zero Loci and Support Ideals on `BalmerSpectrum C` -/

namespace BalmerSpectrum
section ZeroLocusAndKernels
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The **zero locus** $Z(\mathcal{F}) = \{\mathcal{P} \in \mathrm{Spc}(C) \mid
\mathcal{F} \cap \mathcal{P} = \emptyset\}$ of a set of objects `ℱ : Set C`. -/
def zeroLocus (ℱ : Set C) : Set (BalmerSpectrum C) := {P | ∀ X ∈ ℱ, ¬ P.carrier X}

/-- Definitional unfolding of `BalmerSpectrum.zeroLocus`. -/
lemma zeroLocus_def (ℱ : Set C) :
    zeroLocus ℱ = {P : BalmerSpectrum C | ∀ X ∈ ℱ, ¬ P.carrier X} := rfl

@[simp, grind =] lemma mem_zeroLocus_iff (ℱ : Set C) (P : BalmerSpectrum C) :
    P ∈ zeroLocus ℱ ↔ ∀ X ∈ ℱ, ¬ P.carrier X := Iff.rfl

/-- `zeroLocus ℱ` is the intersection of the Balmer supports of objects in `ℱ`. -/
lemma zeroLocus_eq_biInter_balmerSupport (ℱ : Set C) :
    zeroLocus ℱ = ⋂ X ∈ ℱ, balmerSupport X := by
  ext P; simp only [mem_zeroLocus_iff, Set.mem_iInter, mem_balmerSupport_iff]

@[simp, grind =] lemma zeroLocus_singleton_eq_balmerSupport (X : C) :
    zeroLocus ({X} : Set C) = balmerSupport X := by ext P; simp

@[simp, grind =] lemma zeroLocus_empty : zeroLocus (∅ : Set C) = Set.univ := by ext P; simp

@[simp, grind =] lemma zeroLocus_univ : zeroLocus (Set.univ : Set C) = ∅ := by
  ext P; simp only [mem_zeroLocus_iff, Set.mem_univ, forall_const, Set.mem_empty_iff_false,
    iff_false, not_forall, not_not]
  exact ⟨0, P.carrier.prop_zero⟩

@[simp, grind =] lemma zeroLocus_union (ℱ 𝒢 : Set C) :
    zeroLocus (ℱ ∪ 𝒢) = zeroLocus ℱ ∩ zeroLocus 𝒢 := by
  ext P; simp only [mem_zeroLocus_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun X hX ↦ h X (Or.inl hX), fun X hX ↦ h X (Or.inr hX)⟩,
    fun ⟨h₁, h₂⟩ X hX ↦ hX.elim (h₁ X) (h₂ X)⟩

/-- Zero loci convert indexed unions of object sets into intersections. -/
lemma zeroLocus_iUnion {ι : Sort*} (ℱ : ι → Set C) :
    zeroLocus (⋃ i, ℱ i) = ⋂ i, zeroLocus (ℱ i) := by
  ext P; simp only [mem_zeroLocus_iff, Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun h i X hX ↦ h X ⟨i, hX⟩, fun h X ⟨i, hX⟩ ↦ h i X hX⟩

/-- `BalmerSpectrum.zeroLocus` is antitone with respect to inclusion of object sets. -/
lemma antitone_zeroLocus : Antitone (zeroLocus (C := C)) :=
  fun _ _ h _ hP X hX ↦ hP X (h hX)

/-- Every zero locus `zeroLocus ℱ` is closed in `BalmerSpectrum C`. -/
theorem isClosed_zeroLocus (ℱ : Set C) : IsClosed (zeroLocus ℱ) := by
  rw [zeroLocus_eq_biInter_balmerSupport]
  exact isClosed_biInter fun X _ ↦ isClosed_balmerSupport X

/-- A subset `Z` of `BalmerSpectrum C` is closed iff `Z = zeroLocus ℱ` for some `ℱ : Set C`. -/
theorem isClosed_iff_eq_zeroLocus (Z : Set (BalmerSpectrum C)) :
    IsClosed Z ↔ ∃ ℱ : Set C, Z = zeroLocus ℱ := by
  refine ⟨fun hZ ↦ ⟨{X : C | Z ⊆ balmerSupport X}, Set.Subset.antisymm ?_ ?_⟩,
    fun ⟨ℱ, hℱ⟩ ↦ hℱ ▸ isClosed_zeroLocus ℱ⟩
  · exact fun P hP X hXZ ↦ hXZ hP
  · intro P hP
    by_contra hPZ
    obtain ⟨_, ⟨X, rfl⟩, hPX, hUX⟩ :=
      (isTopologicalBasis_balmerOpen (C := C)).isOpen_iff.mp hZ.isOpen_compl P hPZ
    exact hP X (fun _ hQZ hQX ↦ hUX hQX hQZ) hPX

/-- The **support ideal** $\{X \in C \mid \mathrm{supp}(X) \subseteq Z\}$ attached to a subset
`Z : Set (BalmerSpectrum C)`. -/
def idealOfSubset (Z : Set (BalmerSpectrum C)) : ObjectProperty C :=
  fun X ↦ balmerSupport X ⊆ Z

/-- Definitional unfolding of `BalmerSpectrum.idealOfSubset`. -/
lemma idealOfSubset_def (Z : Set (BalmerSpectrum C)) :
    idealOfSubset Z = fun X ↦ balmerSupport X ⊆ Z := rfl

@[simp, grind =] lemma mem_idealOfSubset_iff (Z : Set (BalmerSpectrum C)) (X : C) :
    idealOfSubset Z X ↔ balmerSupport X ⊆ Z := Iff.rfl

/-- `idealOfSubset Z` is the intersection $\bigcap_{\mathcal{P} \notin Z} \mathcal{P}$ of all
prime thick tensor-ideals outside `Z`. -/
theorem idealOfSubset_eq_iInf (Z : Set (BalmerSpectrum C)) :
    idealOfSubset Z = ⨅ P : {P : BalmerSpectrum C // P ∉ Z}, P.val.carrier := by
  ext X; rw [mem_idealOfSubset_iff, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h ⟨P, hPZ⟩ ↦ by_contra fun hPX ↦ hPZ (h hPX),
    fun h P hPX ↦ by_contra fun hPZ ↦ hPX (h ⟨P, hPZ⟩)⟩

/-- `idealOfSubset Z` as `sInf` of `{Q | ∃ P ∉ Z, Q = P.carrier}`. -/
theorem idealOfSubset_eq_sInf (Z : Set (BalmerSpectrum C)) :
    idealOfSubset Z =
      sInf {Q : ObjectProperty C | ∃ P : BalmerSpectrum C, P ∉ Z ∧ Q = P.carrier} := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨P, hPZ, rfl⟩ X hX; by_contra hPX; exact hPZ (hX hPX)
  · rw [idealOfSubset_eq_iInf]; exact le_iInf fun ⟨P, hPZ⟩ ↦ sInf_le ⟨P, hPZ, rfl⟩

/-- `idealOfSubset Z` is a radical thick tensor-ideal for every `Z : Set (BalmerSpectrum C)`. -/
instance instIsRadicalTensorIdealIdealOfSubset (Z : Set (BalmerSpectrum C)) :
    (idealOfSubset Z).IsRadicalTensorIdeal := by
  rw [idealOfSubset_eq_iInf]; infer_instance

@[simp, grind =] lemma idealOfSubset_univ :
    idealOfSubset (Set.univ : Set (BalmerSpectrum C)) = ⊤ := by ext X; simp

/-- `idealOfSubset ∅` is the intersection of all prime thick tensor-ideals of `C`. -/
lemma idealOfSubset_empty :
    idealOfSubset (∅ : Set (BalmerSpectrum C)) = ⨅ P : BalmerSpectrum C, P.carrier := by
  rw [idealOfSubset_eq_iInf]; ext X; simp [iInf_apply, iInf_Prop_eq]

/-- `BalmerSpectrum.idealOfSubset` is monotone. -/
lemma monotone_idealOfSubset : Monotone (idealOfSubset (C := C)) :=
  fun _ _ h _ hX ↦ hX.trans h

@[simp, grind =] lemma idealOfSubset_inter (Z₁ Z₂ : Set (BalmerSpectrum C)) :
    idealOfSubset (Z₁ ∩ Z₂) = idealOfSubset Z₁ ⊓ idealOfSubset Z₂ := by
  ext X; simp [Set.subset_inter_iff]

/-- `idealOfSubset` preserves arbitrary indexed intersections. -/
lemma idealOfSubset_iInter {ι : Sort*} (Z : ι → Set (BalmerSpectrum C)) :
    idealOfSubset (⋂ i, Z i) = ⨅ i, idealOfSubset (Z i) := by
  ext X; simp only [mem_idealOfSubset_iff, Set.subset_iInter_iff, iInf_apply, iInf_Prop_eq]

/-- The **open kernel** of `U : Set (BalmerSpectrum C)`: the radical thick tensor-ideal of objects
vanishing on `U` ($\mathrm{supp}(X) \cap U = \emptyset$, i.e., $\mathrm{supp}(X) \subseteq U^c$). -/
def openKernel (U : Set (BalmerSpectrum C)) : ObjectProperty C := idealOfSubset Uᶜ

/-- Definitional unfolding of `BalmerSpectrum.openKernel`. -/
lemma openKernel_def (U : Set (BalmerSpectrum C)) : openKernel U = idealOfSubset Uᶜ := rfl

@[simp, grind =] lemma mem_openKernel_iff (U : Set (BalmerSpectrum C)) (X : C) :
    openKernel U X ↔ ∀ P ∈ U, P.carrier X := by
  rw [openKernel_def, mem_idealOfSubset_iff, Set.subset_def]
  exact ⟨fun h P hPU ↦ by_contra fun hPX ↦ h P hPX hPU, fun h P hPX hPU ↦ hPX (h P hPU)⟩

/-- An object `X` lies in `openKernel U` iff `U ⊆ balmerOpen X`. -/
lemma mem_openKernel_iff_subset_balmerOpen (U : Set (BalmerSpectrum C)) (X : C) :
    openKernel U X ↔ U ⊆ balmerOpen X := by
  simp only [mem_openKernel_iff, Set.subset_def, mem_balmerOpen_iff]

/-- `openKernel U` is the intersection $\bigcap_{\mathcal{P} \in U} \mathcal{P}$ of all primes in
`U`. -/
theorem openKernel_eq_iInf (U : Set (BalmerSpectrum C)) :
    openKernel U = ⨅ P : {P : BalmerSpectrum C // P ∈ U}, P.val.carrier := by
  ext X; rw [mem_openKernel_iff, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h ⟨P, hPU⟩ ↦ h P hPU, fun h P hPU ↦ h ⟨P, hPU⟩⟩

/-- `openKernel U` is a radical thick tensor-ideal for every `U : Set (BalmerSpectrum C)`. -/
instance instIsRadicalTensorIdealOpenKernel (U : Set (BalmerSpectrum C)) :
    (openKernel U).IsRadicalTensorIdeal := by
  rw [openKernel_def]; infer_instance

@[simp, grind =] lemma openKernel_empty : openKernel (∅ : Set (BalmerSpectrum C)) = ⊤ := by
  ext X; simp

/-- `openKernel Set.univ` is the intersection of all prime thick tensor-ideals of `C`. -/
lemma openKernel_univ :
    openKernel (Set.univ : Set (BalmerSpectrum C)) = ⨅ P : BalmerSpectrum C, P.carrier := by
  ext X; simp [iInf_apply, iInf_Prop_eq]

/-- `BalmerSpectrum.openKernel` is antitone. -/
lemma antitone_openKernel : Antitone (openKernel (C := C)) :=
  fun _ _ h ↦ monotone_idealOfSubset (Set.compl_subset_compl.mpr h)

@[simp, grind =] lemma openKernel_union (U₁ U₂ : Set (BalmerSpectrum C)) :
    openKernel (U₁ ∪ U₂) = openKernel U₁ ⊓ openKernel U₂ := by
  simp only [openKernel_def, Set.compl_union, idealOfSubset_inter]

/-- `openKernel` converts indexed unions of subsets into indexed intersections of ideals. -/
lemma openKernel_iUnion {ι : Sort*} (U : ι → Set (BalmerSpectrum C)) :
    openKernel (⋃ i, U i) = ⨅ i, openKernel (U i) := by
  simp only [openKernel_def, Set.compl_iUnion, idealOfSubset_iInter]

/-- Every object `X` belongs to the open kernel of its own `balmerOpen X`. -/
lemma mem_openKernel_balmerOpen_self (X : C) : openKernel (balmerOpen X) X :=
  (mem_openKernel_iff_subset_balmerOpen _ _).mpr subset_rfl

end ZeroLocusAndKernels
end BalmerSpectrum

/-! ### 2. Support Systems (`IsBalmerSupport`) and Terminal Universality -/

section BalmerSupportSystem
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {X : Type*} [TopologicalSpace X]

/-- A **support system** (Balmer support assignment) on a pretriangulated monoidal category `C`
with values in a topological space `X` assigns a closed subset `σ P ⊆ X` to each `P : C` satisfying
the zero, unit, biproduct, suspension, distinguished-triangle, and tensor laws. -/
class IsBalmerSupport (σ : C → Set X) : Prop where
  /-- Every support set `σ P` is closed in `X`. -/
  isClosed (P : C) : IsClosed (σ P)
  /-- Zero objects have empty support. -/
  zero : σ 0 = ∅
  /-- The monoidal unit has full support `Set.univ`. -/
  unit : σ (𝟙_ C) = Set.univ
  /-- Support distributes over binary biproducts as union. -/
  biprod (P Q : C) : σ (P ⊞ Q) = σ P ∪ σ Q
  /-- Support is invariant under the suspension shift `⟦(1 : ℤ)⟧`. -/
  shift (P : C) : σ (P⟦(1 : ℤ)⟧) = σ P
  /-- Support is subadditive across distinguished triangles (`σ T.obj₂ ⊆ σ T.obj₁ ∪ σ T.obj₃`). -/
  distTriang_subset (T : Triangle C) : T ∈ distTriang C → σ T.obj₂ ⊆ σ T.obj₁ ∪ σ T.obj₃
  /-- Support turns tensor products into intersections. -/
  tensor (P Q : C) : σ (P ⊗ Q) = σ P ∩ σ Q

@[simp, grind =] lemma isBalmerSupport_iff (σ : C → Set X) :
    IsBalmerSupport σ ↔
      (∀ P : C, IsClosed (σ P)) ∧ σ 0 = ∅ ∧ σ (𝟙_ C) = Set.univ ∧
      (∀ P Q : C, σ (P ⊞ Q) = σ P ∪ σ Q) ∧ (∀ P : C, σ (P⟦(1 : ℤ)⟧) = σ P) ∧
      (∀ T : Triangle C, T ∈ distTriang C → σ T.obj₂ ⊆ σ T.obj₁ ∪ σ T.obj₃) ∧
      (∀ P Q : C, σ (P ⊗ Q) = σ P ∩ σ Q) :=
  ⟨fun h ↦ ⟨h.isClosed, h.zero, h.unit, h.biprod, h.shift, h.distTriang_subset, h.tensor⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦
      { isClosed := h₁, zero := h₂, unit := h₃, biprod := h₄, shift := h₅,
        distTriang_subset := h₆, tensor := h₇ }⟩

namespace IsBalmerSupport
variable {σ : C → Set X}

/-- Isomorphic objects have identical support under any `IsBalmerSupport σ`. -/
lemma iso (hσ : IsBalmerSupport σ) {P Q : C} (e : P ≅ Q) : σ P = σ Q := by
  have hsub : ∀ {A B : C}, (A ≅ B) → σ B ⊆ σ A := fun {A B} e' ↦ by
    have hT : Triangle.mk e'.hom (0 : B ⟶ 0) (0 : 0 ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C :=
      (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).mpr
        (inferInstanceAs (IsIso e'.hom))
    simpa [hσ.zero] using hσ.distTriang_subset _ hT
  exact le_antisymm (hsub e.symm) (hsub e)

/-- Every zero object has empty support under any `IsBalmerSupport σ`. -/
lemma isZero (hσ : IsBalmerSupport σ) {Z : C} (hZ : IsZero Z) : σ Z = ∅ :=
  (hσ.iso (hZ.isoZero)).trans hσ.zero

/-- Any `IsBalmerSupport σ` is invariant under arbitrary `ℤ`-shifts `P⟦k⟧`. -/
theorem shift_int (hσ : IsBalmerSupport σ) (P : C) (k : ℤ) : σ (P⟦k⟧) = σ P := by
  have h_neg_one : ∀ Q : C, σ (Q⟦(-1 : ℤ)⟧) = σ Q := fun Q ↦
    (hσ.shift (Q⟦(-1 : ℤ)⟧)).symm.trans (hσ.iso ((shiftEquiv C (1 : ℤ)).counitIso.app Q))
  refine Int.induction_on k (hσ.iso ((shiftFunctorZero C ℤ).app P)) (fun n ih ↦ ?_)
    (fun n ih ↦ ?_)
  · exact (hσ.iso ((shiftFunctorAdd C (n : ℤ) 1).app P)).trans
      ((hσ.shift (P⟦(n : ℤ)⟧)).trans ih)
  · have e := (shiftFunctorAdd' C (-(n : ℤ)) (-1) (-(n : ℤ) - 1) (sub_eq_add_neg _ _).symm).app P
    exact (hσ.iso e).trans ((h_neg_one (P⟦(-(n : ℤ))⟧)).trans ih)

/-- Rotated triangle bound on the first vertex: `σ T.obj₁ ⊆ σ T.obj₂ ∪ σ T.obj₃`. -/
theorem distTriang_obj₁ (hσ : IsBalmerSupport σ) (T : Triangle C) (hT : T ∈ distTriang C) :
    σ T.obj₁ ⊆ σ T.obj₂ ∪ σ T.obj₃ := by
  have hsub := hσ.distTriang_subset T.invRotate (inv_rot_of_distTriang T hT)
  change σ T.obj₁ ⊆ σ (T.obj₃⟦(-1 : ℤ)⟧) ∪ σ T.obj₂ at hsub
  rwa [hσ.shift_int, Set.union_comm] at hsub

/-- Rotated triangle bound on the third vertex: `σ T.obj₃ ⊆ σ T.obj₁ ∪ σ T.obj₂`. -/
theorem distTriang_obj₃ (hσ : IsBalmerSupport σ) (T : Triangle C) (hT : T ∈ distTriang C) :
    σ T.obj₃ ⊆ σ T.obj₁ ∪ σ T.obj₂ := by
  have hsub := hσ.distTriang_subset T.rotate (rot_of_distTriang T hT)
  change σ T.obj₃ ⊆ σ T.obj₂ ∪ σ (T.obj₁⟦(1 : ℤ)⟧) at hsub
  rwa [hσ.shift, Set.union_comm] at hsub

/-- Retract monotonicity of support: if `P` is a retract of `Q`, then `σ P ⊆ σ Q`. -/
theorem subset_of_retract (hσ : IsBalmerSupport σ) {P Q : C} (r : Retract P Q) : σ P ⊆ σ Q := by
  obtain ⟨R, ⟨e⟩⟩ := exists_iso_biprod_of_retract r
  rw [hσ.iso e, hσ.biprod]; exact Set.subset_union_left

/-- For every `m ≥ 1`, `σ (TauCeti.tensorPow P m) = σ P`. -/
lemma tensorPow (hσ : IsBalmerSupport σ) (P : C) {m : ℕ} (hm : 1 ≤ m) :
    σ (TauCeti.tensorPow P m) = σ P := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hσ.iso (ρ_ P)
    | succ l =>
      change σ (P ⊗ TauCeti.tensorPow P (l + 1)) = σ P
      rw [hσ.tensor, ih (Nat.succ_pos l), Set.inter_self]

/-- Alternative constructor for `IsBalmerSupport` using the rotated triangle axiom
`σ T.obj₁ ⊆ σ T.obj₂ ∪ σ T.obj₃`. -/
theorem ofObj₁
    (hclosed : ∀ P : C, IsClosed (σ P)) (hzero : σ 0 = ∅) (hunit : σ (𝟙_ C) = Set.univ)
    (hbiprod : ∀ P Q : C, σ (P ⊞ Q) = σ P ∪ σ Q) (hshift : ∀ P : C, σ (P⟦(1 : ℤ)⟧) = σ P)
    (hdist₁ : ∀ T : Triangle C, T ∈ distTriang C → σ T.obj₁ ⊆ σ T.obj₂ ∪ σ T.obj₃)
    (htensor : ∀ P Q : C, σ (P ⊗ Q) = σ P ∩ σ Q) : IsBalmerSupport σ where
  isClosed := hclosed; zero := hzero; unit := hunit; biprod := hbiprod; shift := hshift
  distTriang_subset T hT := by
    have hsub := hdist₁ T.rotate (rot_of_distTriang T hT)
    change σ T.obj₂ ⊆ σ T.obj₃ ∪ σ (T.obj₁⟦(1 : ℤ)⟧) at hsub
    rwa [hshift, Set.union_comm] at hsub
  tensor := htensor

/-- Pullback of a support system along a continuous map `f : C(Y, X)`. -/
theorem preimage (hσ : IsBalmerSupport σ) {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) :
    IsBalmerSupport (fun P ↦ f ⁻¹' σ P) where
  isClosed P := (hσ.isClosed P).preimage f.continuous
  zero := by rw [hσ.zero, Set.preimage_empty]
  unit := by rw [hσ.unit, Set.preimage_univ]
  biprod P Q := by rw [hσ.biprod, Set.preimage_union]
  shift P := by rw [hσ.shift]
  distTriang_subset T hT := Set.preimage_mono (hσ.distTriang_subset T hT)
  tensor P Q := by rw [hσ.tensor, Set.preimage_inter]

end IsBalmerSupport
end BalmerSupportSystem

section BalmerSupportIdealAt
namespace IsBalmerSupport
variable {C : Type u} [Category.{v} C] {X : Type*}
/-- The prime thick tensor-ideal `{P : C | x ∉ σ P}` cut out by a point `x : X` under a support
assignment `σ : C → Set X`. -/
def idealAt (σ : C → Set X) (x : X) : ObjectProperty C := fun P ↦ x ∉ σ P

/-- Definitional unfolding of `IsBalmerSupport.idealAt`. -/
lemma idealAt_def (σ : C → Set X) (x : X) : idealAt σ x = fun P ↦ x ∉ σ P := rfl

@[simp, grind =] lemma mem_idealAt_iff (σ : C → Set X) (x : X) (P : C) :
    idealAt σ x P ↔ x ∉ σ P := Iff.rfl
end IsBalmerSupport
end BalmerSupportIdealAt

section BalmerSupportSpectrum
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {X : Type*} [TopologicalSpace X] {σ : C → Set X}
namespace IsBalmerSupport

/-- Every point `x : X` under `[hσ : IsBalmerSupport σ]` cuts out a prime thick tensor-ideal
`idealAt σ x`. -/
instance instIsPrimeThickIdealIdealAt [hσ : IsBalmerSupport σ] (x : X) :
    (idealAt σ x).IsPrimeThickIdeal where
  exists_zero := ⟨0, isZero_zero C, by rw [mem_idealAt_iff, hσ.zero]; exact Set.notMem_empty x⟩
  isStableUnderShiftBy n :=
    { le_shift := fun P hP ↦ by
        rw [ObjectProperty.prop_shift_iff, mem_idealAt_iff, hσ.shift_int]; exact hP }
  toIsTriangulatedClosed₂ := by
    have : (idealAt σ x).IsClosedUnderIsomorphisms :=
      { of_iso := fun e hP hx ↦ hP ((hσ.iso e).symm ▸ hx) }
    exact ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ hx ↦
      (hσ.distTriang_subset T hT hx).elim h₁ h₃
  of_retract r hQ hx := hQ (hσ.subset_of_retract r hx)
  prop_tensor X Y _ hY hx := hY ((hσ.tensor X Y ▸ hx).2)
  toIsRightTensorIdeal := { prop_tensor := fun X Y hX _ hx ↦ hX ((hσ.tensor X Y ▸ hx).1) }
  exists_not_mem := ⟨𝟙_ C, fun h1 ↦ h1 (hσ.unit ▸ trivial)⟩
  mem_or_mem_of_tensor {P Q} hPQ := by
    change x ∉ σ (P ⊗ Q) at hPQ
    rwa [hσ.tensor, Set.mem_inter_iff, not_and_or] at hPQ

/-- Continuous map `X → BalmerSpectrum C` induced by `hσ`, sending `x ↦ {P | x ∉ σ P}`. -/
def toBalmerSpectrum (hσ : IsBalmerSupport σ) : C(X, BalmerSpectrum C) where
  toFun x := ⟨idealAt σ x, inferInstance⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]; rintro _ ⟨P, rfl⟩
    have heq : (fun x ↦ (⟨idealAt σ x, inferInstance⟩ : BalmerSpectrum C)) ⁻¹'
        balmerOpen P = (σ P)ᶜ := by
      ext x; simp only [Set.mem_preimage, mem_balmerOpen_iff, mem_idealAt_iff, Set.mem_compl_iff]
    rw [heq]; exact (hσ.isClosed P).isOpen_compl

/-- Definitional unfolding of `IsBalmerSupport.toBalmerSpectrum`. -/
lemma toBalmerSpectrum_def (hσ : IsBalmerSupport σ) :
    hσ.toBalmerSpectrum =
      ⟨fun x ↦ ⟨idealAt σ x, inferInstance⟩, hσ.toBalmerSpectrum.continuous_toFun⟩ := rfl

@[simp, grind =] lemma toBalmerSpectrum_apply (hσ : IsBalmerSupport σ) (x : X) :
    (hσ.toBalmerSpectrum x).carrier = idealAt σ x := rfl

@[grind =] lemma toBalmerSpectrum_carrier_apply (hσ : IsBalmerSupport σ) (x : X) (P : C) :
    (hσ.toBalmerSpectrum x).carrier P ↔ x ∉ σ P := Iff.rfl

@[simp, grind =] theorem preimage_balmerSupport (hσ : IsBalmerSupport σ) (P : C) :
    hσ.toBalmerSpectrum ⁻¹' balmerSupport P = σ P := by ext x; simp

@[simp, grind =] theorem preimage_balmerOpen (hσ : IsBalmerSupport σ) (P : C) :
    hσ.toBalmerSpectrum ⁻¹' balmerOpen P = (σ P)ᶜ := by ext x; simp

/-- Morphism compatibility: if a continuous map `f : C(X, Y)` pulls `τ` back to `σ`, then
`hτ.toBalmerSpectrum.comp f = hσ.toBalmerSpectrum`. -/
theorem toBalmerSpectrum_comp_of_preimage {Y : Type*} [TopologicalSpace Y] {τ : C → Set Y}
    (hσ : IsBalmerSupport σ) (hτ : IsBalmerSupport τ) (f : C(X, Y))
    (hf : ∀ P : C, f ⁻¹' τ P = σ P) : hτ.toBalmerSpectrum.comp f = hσ.toBalmerSpectrum := by
  ext x P
  have hx : f x ∈ τ P ↔ x ∈ σ P := by rw [← Set.mem_preimage, hf P]
  simp only [ContinuousMap.comp_apply, toBalmerSpectrum_carrier_apply, hx]

/-- **Terminal universality of the Balmer spectrum**: for every support system `hσ`, there is a
unique continuous map `f : C(X, BalmerSpectrum C)` satisfying `f ⁻¹' balmerSupport P = σ P` for
all `P : C`. -/
theorem existsUnique_continuousMap_preimage_balmerSupport (hσ : IsBalmerSupport σ) :
    ∃! f : C(X, BalmerSpectrum C), ∀ P : C, f ⁻¹' balmerSupport P = σ P :=
  ⟨hσ.toBalmerSpectrum, hσ.preimage_balmerSupport, fun f hf ↦ by
    ext x P
    have hx : (x ∈ f ⁻¹' balmerSupport P) ↔ (x ∈ σ P) := by rw [hf P]
    rw [Set.mem_preimage, mem_balmerSupport_iff] at hx
    rw [toBalmerSpectrum_carrier_apply, ← hx, not_not]⟩

end IsBalmerSupport

/-- The canonical Balmer support `(BalmerSpectrum C, balmerSupport)` is an `IsBalmerSupport`. -/
instance isBalmerSupport_balmerSupport : IsBalmerSupport (balmerSupport (C := C)) where
  isClosed := isClosed_balmerSupport; zero := balmerSupport_zero; unit := balmerSupport_unit
  biprod P Q := balmerSupport_biprod P Q; shift P := balmerSupport_shift P 1
  distTriang_subset := balmerSupport_distTriang_subset; tensor := balmerSupport_tensor

@[simp, grind =] theorem IsBalmerSupport.toBalmerSpectrum_balmerSupport :
    (isBalmerSupport_balmerSupport (C := C)).toBalmerSpectrum =
      ContinuousMap.id (BalmerSpectrum C) := by
  ext P X; simp

end BalmerSupportSpectrum

/-! ### 3. General Unit-Generation Tensor-Thick Theorem -/

namespace ObjectProperty
section UnitGenerationTensorThick
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated C]

/-- For any thick subcategory `Q` and fixed object `Y`, the left-tensor preimage
`{P : C | Q (P ⊗ Y)}` (`Q.inverseImage (tensorRight Y)`) is a thick subcategory of `C`. -/
lemma isThick_tensorRight_preimage (Q : ObjectProperty C) [Q.IsThick] (Y : C) :
    IsThick (fun P : C ↦ Q (P ⊗ Y)) :=
  inferInstanceAs (Q.inverseImage (tensorRight Y)).IsThick

/-- For any thick subcategory `Q` and fixed object `Y`, the right-tensor preimage
`{P : C | Q (Y ⊗ P)}` (`Q.inverseImage (tensorLeft Y)`) is a thick subcategory of `C`. -/
lemma isThick_tensorLeft_preimage (Q : ObjectProperty C) [Q.IsThick] (Y : C) :
    IsThick (fun P : C ↦ Q (Y ⊗ P)) :=
  inferInstanceAs (Q.inverseImage (tensorLeft Y)).IsThick

/-- General generator criterion for left tensor absorption: if `S.thickClosure = ⊤` and `Q` is
thick with `S X → Q Y → Q (X ⊗ Y)`, then `Q` absorbs left tensor factors from all of `C`. -/
theorem prop_tensor_left_of_thickClosure_eq_top {S Q : ObjectProperty C} [Q.IsThick]
    (hgen : S.thickClosure = ⊤) (hS : ∀ X Y : C, S X → Q Y → Q (X ⊗ Y))
    (X : C) {Y : C} (hY : Q Y) : Q (X ⊗ Y) :=
  ((hgen ▸ thickClosure_le_iff.mpr (fun P hP ↦ hS P Y hP hY) :
    (⊤ : ObjectProperty C) ≤ Q.inverseImage (tensorRight Y)) X trivial)

/-- General generator criterion for right tensor absorption: if `S.thickClosure = ⊤` and `Q` is
thick with `S Y → Q X → Q (X ⊗ Y)`, then `Q` absorbs right tensor factors from all of `C`. -/
theorem prop_tensor_right_of_thickClosure_eq_top {S Q : ObjectProperty C} [Q.IsThick]
    (hgen : S.thickClosure = ⊤) (hS : ∀ X Y : C, S Y → Q X → Q (X ⊗ Y))
    {X : C} (hX : Q X) (Y : C) : Q (X ⊗ Y) :=
  ((hgen ▸ thickClosure_le_iff.mpr (fun P hP ↦ hS X P hP hX) :
    (⊤ : ObjectProperty C) ≤ Q.inverseImage (tensorLeft X)) Y trivial)

/-- When the monoidal unit `𝟙_ C` thick-generates `C`, every thick subcategory `Q` absorbs
arbitrary left tensor factors. -/
theorem prop_tensor_left_of_thickClosure_unit_eq_top {Q : ObjectProperty C} [Q.IsThick]
    (hgen : thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤) (X : C) {Y : C} (hY : Q Y) :
    Q (X ⊗ Y) :=
  prop_tensor_left_of_thickClosure_eq_top hgen
    (fun _ _ hX hY' ↦ by subst hX; exact Q.prop_of_iso (λ_ _).symm hY') X hY

/-- When the monoidal unit `𝟙_ C` thick-generates `C`, every thick subcategory `Q` absorbs
arbitrary right tensor factors. -/
theorem prop_tensor_right_of_thickClosure_unit_eq_top {Q : ObjectProperty C} [Q.IsThick]
    (hgen : thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤) {X : C} (hX : Q X) (Y : C) :
    Q (X ⊗ Y) :=
  prop_tensor_right_of_thickClosure_eq_top hgen
    (fun _ _ hY hX' ↦ by subst hY; exact Q.prop_of_iso (ρ_ _).symm hX') hX Y

/-- If `thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤`, then every thick subcategory `Q` of `C` is a
thick tensor-ideal. -/
theorem isThickTensorIdeal_of_isThick_of_thickClosure_unit_eq_top
    (Q : ObjectProperty C) [Q.IsThick]
    (hgen : thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤) : Q.IsThickTensorIdeal where
  prop_tensor X _ _ hY := prop_tensor_left_of_thickClosure_unit_eq_top hgen X hY
  toIsRightTensorIdeal :=
    { prop_tensor := fun _ Y hX _ ↦ prop_tensor_right_of_thickClosure_unit_eq_top hgen hX Y }

/-- If `thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤`, then an object property `Q` on `C` is a thick
tensor-ideal iff it is a thick subcategory. -/
theorem isThickTensorIdeal_iff_isThick_of_thickClosure_unit_eq_top (Q : ObjectProperty C)
    (hgen : thickClosure (fun X : C ↦ X = 𝟙_ C) = ⊤) : Q.IsThickTensorIdeal ↔ Q.IsThick :=
  ⟨fun h ↦ { toIsTriangulated := h.toIsTriangulated
             toIsStableUnderRetracts := h.toIsStableUnderRetracts },
    fun h ↦ by have : Q.IsThick := h
               exact isThickTensorIdeal_of_isThick_of_thickClosure_unit_eq_top Q hgen⟩

/-- In a tensor-triangulated category generated classically by `𝟙_ C`, `IsThickTensorIdeal Q` is
equivalent to `IsThick Q`. -/
theorem isThickTensorIdeal_iff_isThick_of_classicalGen_unit [IsTriangulated C]
    (Q : ObjectProperty C) (hgen : IsClassicalTriangulatedGenerator (fun X : C ↦ X = 𝟙_ C)) :
    Q.IsThickTensorIdeal ↔ Q.IsThick := by
  have : ObjectProperty.Nonempty (fun X : C ↦ X = 𝟙_ C) := ⟨𝟙_ C, rfl⟩
  rw [isClassicalTriangulatedGenerator_iff, ← thickClosure_eq_triangEnvelope] at hgen
  exact isThickTensorIdeal_iff_isThick_of_thickClosure_unit_eq_top Q hgen

end UnitGenerationTensorThick
end ObjectProperty

/-! ### 4. Principal Thick Subcategories `PS(C)` -/

namespace ObjectProperty
section PrincipalThick
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The **principal thick subcategory** generated by `P : C`, i.e., the smallest thick
subcategory of `C` containing `P`. -/
def principalThick (P : C) : ObjectProperty C := thickClosure (fun X : C ↦ X = P)

/-- Definitional unfolding of `ObjectProperty.principalThick`. -/
lemma principalThick_def (P : C) :
    principalThick P = thickClosure (fun X : C ↦ X = P) := rfl

/-- `principalThick P` is a thick subcategory of `C`. -/
instance instIsThickPrincipalThick (P : C) : (principalThick P).IsThick :=
  inferInstanceAs (thickClosure (fun X : C ↦ X = P)).IsThick

@[simp] lemma prop_principalThick_self (P : C) : principalThick P P := by
  rw [principalThick_def]; exact le_thickClosure _ P rfl

@[simp, grind =] theorem principalThick_le_iff {P : C} {Q : ObjectProperty C} [Q.IsThick] :
    principalThick P ≤ Q ↔ Q P := by
  rw [principalThick_def, thickClosure_le_iff]
  exact ⟨fun h ↦ h P rfl, fun h _ hX ↦ hX ▸ h⟩

/-- Any zero object generates `IsZero (C := C)`. -/
theorem principalThick_of_isZero {Z : C} (hZ : IsZero Z) :
    principalThick Z = IsZero (C := C) :=
  le_antisymm (principalThick_le_iff.mpr hZ) (isZero_le_of_isThick _)

@[simp, grind =] theorem principalThick_zero_eq_isZero :
    principalThick (0 : C) = IsZero (C := C) :=
  principalThick_of_isZero (isZero_zero C)

/-- Isomorphic objects generate the same principal thick subcategory. -/
theorem principalThick_iso {P Q : C} (e : P ≅ Q) : principalThick P = principalThick Q :=
  le_antisymm
    (principalThick_le_iff.mpr ((principalThick Q).prop_of_iso e.symm (prop_principalThick_self Q)))
    (principalThick_le_iff.mpr ((principalThick P).prop_of_iso e (prop_principalThick_self P)))

@[simp, grind =] theorem principalThick_shift (P : C) (n : ℤ) :
    principalThick (P⟦n⟧) = principalThick P :=
  le_antisymm
    (principalThick_le_iff.mpr ((principalThick P).le_shift n P (prop_principalThick_self P)))
    (principalThick_le_iff.mpr
      (((principalThick (P⟦n⟧)).prop_shift_iff_of_isStableUnderShift P n).mp
        (prop_principalThick_self (P⟦n⟧))))

/-- `principalThick P ≤ principalThick (P ⊞ Q)`. -/
theorem principalThick_le_biprod_left (P Q : C) : principalThick P ≤ principalThick (P ⊞ Q) :=
  principalThick_le_iff.mpr
    ((prop_biprod_iff_of_isThick (principalThick (P ⊞ Q)) P Q).mp
      (prop_principalThick_self (P ⊞ Q))).1

/-- `principalThick Q ≤ principalThick (P ⊞ Q)`. -/
theorem principalThick_le_biprod_right (P Q : C) : principalThick Q ≤ principalThick (P ⊞ Q) :=
  principalThick_le_iff.mpr
    ((prop_biprod_iff_of_isThick (principalThick (P ⊞ Q)) P Q).mp
      (prop_principalThick_self (P ⊞ Q))).2

/-- The principal thick subcategory generated by `P ⊞ Q` is the thick join of `principalThick P`
and `principalThick Q`. -/
theorem principalThick_biprod (P Q : C) :
    principalThick (P ⊞ Q) = (principalThick P ⊔ principalThick Q).thickClosure := by
  refine le_antisymm ?_ (thickClosure_le_iff.mpr
    (sup_le (principalThick_le_biprod_left P Q) (principalThick_le_biprod_right P Q)))
  refine principalThick_le_iff.mpr ((prop_biprod_iff_of_isThick _ P Q).mpr ?_)
  exact ⟨le_thickClosure _ P (Or.inl (prop_principalThick_self P)),
    le_thickClosure _ Q (Or.inr (prop_principalThick_self Q))⟩

/-- In a triangulated category, `principalThick P` coincides with
`triangEnvelope (fun X : C ↦ X = P)`. -/
theorem principalThick_eq_triangEnvelope [IsTriangulated C] (P : C) :
    principalThick P = triangEnvelope (fun X : C ↦ X = P) := by
  have : ObjectProperty.Nonempty (fun X : C ↦ X = P) := ⟨P, rfl⟩
  exact thickClosure_eq_triangEnvelope _

end PrincipalThick

section ProductGenerator
variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroObject C₁] [HasShift C₁ ℤ] [Preadditive C₁]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [HasShift C₂ ℤ] [Preadditive C₂]
  [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂]

/-- If `G₁` thick-generates `C₁` and `G₂` thick-generates `C₂`, then `(G₁, G₂)` thick-generates
the Cartesian product `C₁ × C₂`. -/
theorem principalThick_prod_eq_top {G₁ : C₁} {G₂ : C₂}
    (h₁ : principalThick G₁ = ⊤) (h₂ : principalThick G₂ = ⊤) :
    principalThick (G₁, G₂) = ⊤ := by
  rw [eq_top_iff]; intro X _
  have r₁ : Retract (G₁, (0 : C₂)) (G₁, G₂) :=
    { i := (𝟙 G₁, (0 : 0 ⟶ G₂)), r := (𝟙 G₁, (0 : G₂ ⟶ 0)), retract := by ext; simp }
  have r₂ : Retract ((0 : C₁), G₂) (G₁, G₂) :=
    { i := ((0 : 0 ⟶ G₁), 𝟙 G₂), r := ((0 : G₁ ⟶ 0), 𝟙 G₂), retract := by ext; simp }
  have hL : (principalThick (G₁, G₂)).inverseImage (CategoryTheory.Prod.sectL C₁ (0 : C₂)) = ⊤ := by
    rw [eq_top_iff]
    exact h₁ ▸ principalThick_le_iff.mpr
      ((principalThick (G₁, G₂)).prop_of_retract r₁ (prop_principalThick_self (G₁, G₂)))
  have hR : (principalThick (G₁, G₂)).inverseImage (CategoryTheory.Prod.sectR (0 : C₁) C₂) = ⊤ := by
    rw [eq_top_iff]
    exact h₂ ▸ principalThick_le_iff.mpr
      ((principalThick (G₁, G₂)).prop_of_retract r₂ (prop_principalThick_self (G₁, G₂)))
  have hX₁ : principalThick (G₁, G₂) (X.1, (0 : C₂)) := by
    change ((principalThick (G₁, G₂)).inverseImage (CategoryTheory.Prod.sectL C₁ (0 : C₂))) X.1
    rw [hL]; trivial
  have hX₂ : principalThick (G₁, G₂) ((0 : C₁), X.2) := by
    change ((principalThick (G₁, G₂)).inverseImage (CategoryTheory.Prod.sectR (0 : C₁) C₂)) X.2
    rw [hR]; trivial
  exact (principalThick (G₁, G₂)).prop_of_iso (CategoryTheory.prod.biprodComponentsIso X)
    ((prop_biprod_iff_of_isThick _ _ _).mpr ⟨hX₁, hX₂⟩)

end ProductGenerator
end ObjectProperty

namespace Triangulated
section PrincipalThickSubcategory
variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Bundled **principal thick subcategory** $PS(C)$: a thick subcategory of `C` generated by a
single object `P : C`. -/
structure PrincipalThickSubcategory where
  /-- The underlying `ObjectProperty C`. -/
  carrier : ObjectProperty C
  /-- Witness that `carrier` is generated by a single object `P : C`. -/
  exists_gen : ∃ P : C, carrier = ObjectProperty.principalThick P

namespace PrincipalThickSubcategory
variable {C}

/-- The underlying `ObjectProperty C` of a `PrincipalThickSubcategory C` is thick. -/
instance instIsThickCarrier (A : PrincipalThickSubcategory C) : A.carrier.IsThick := by
  obtain ⟨P, hP⟩ := A.exists_gen; exact hP ▸ inferInstance

/-- Construct the principal thick subcategory $\langle P \rangle$ generated by `P : C`. -/
def ofObj (P : C) : PrincipalThickSubcategory C where
  carrier := ObjectProperty.principalThick P
  exists_gen := ⟨P, rfl⟩

@[simp] lemma carrier_mk (P : ObjectProperty C)
    (hP : ∃ X : C, P = ObjectProperty.principalThick X) : (mk P hP).carrier = P := rfl

@[simp, grind =] lemma carrier_ofObj (P : C) :
    (ofObj P).carrier = ObjectProperty.principalThick P := rfl

@[ext] theorem ext {A B : PrincipalThickSubcategory C}
    (h : ∀ X : C, A.carrier X ↔ B.carrier X) : A = B := by
  match A, B with | ⟨_, _⟩, ⟨_, _⟩ => congr 1; ext X; exact h X

/-- `SetLike` membership on `PrincipalThickSubcategory C`. -/
instance instSetLike : SetLike (PrincipalThickSubcategory C) C where
  coe A := {X : C | A.carrier X}
  coe_injective _ _ h := ext fun X ↦ Set.ext_iff.1 h X

/-- Inclusion partial order on `PrincipalThickSubcategory C`. -/
instance instPartialOrder : PartialOrder (PrincipalThickSubcategory C) :=
  PartialOrder.ofSetLike (PrincipalThickSubcategory C)

@[simp, grind =] lemma mem_carrier_iff (A : PrincipalThickSubcategory C) (X : C) :
    A.carrier X ↔ X ∈ A := Iff.rfl

@[simp, grind =] lemma carrier_le_carrier_iff {A B : PrincipalThickSubcategory C} :
    A.carrier ≤ B.carrier ↔ A ≤ B :=
  ⟨fun h _ hX ↦ h _ hX, fun h _ hX ↦ h hX⟩

@[simp, grind =] lemma mem_ofObj_iff (P X : C) :
    X ∈ ofObj P ↔ ObjectProperty.principalThick P X := Iff.rfl

lemma self_mem_ofObj (P : C) : P ∈ ofObj P :=
  ObjectProperty.prop_principalThick_self P

@[simp, grind =] lemma ofObj_le_iff (P : C) (A : PrincipalThickSubcategory C) :
    ofObj P ≤ A ↔ P ∈ A := by
  rw [← carrier_le_carrier_iff, carrier_ofObj, ObjectProperty.principalThick_le_iff,
    mem_carrier_iff]

/-- Isomorphic objects generate the same principal thick subcategory. -/
lemma ofObj_iso {P Q : C} (e : P ≅ Q) : ofObj P = ofObj Q := by
  ext X; rw [carrier_ofObj, carrier_ofObj, ObjectProperty.principalThick_iso e]

@[simp, grind =] lemma ofObj_shift (P : C) (n : ℤ) : ofObj (P⟦n⟧) = ofObj P := by
  ext X; rw [carrier_ofObj, carrier_ofObj, ObjectProperty.principalThick_shift]

/-- The bottom principal thick subcategory `⊥ = ofObj 0`. -/
noncomputable instance instOrderBot : OrderBot (PrincipalThickSubcategory C) where
  bot := ofObj (0 : C)
  bot_le A X hX := by
    change X ∈ ofObj (0 : C) at hX
    rw [mem_ofObj_iff, ObjectProperty.principalThick_zero_eq_isZero] at hX
    exact A.carrier.prop_of_isZero hX

@[simp, grind =] lemma mem_bot_iff (X : C) :
    X ∈ (⊥ : PrincipalThickSubcategory C) ↔ IsZero X := by
  change X ∈ ofObj (0 : C) ↔ _
  rw [mem_ofObj_iff, ObjectProperty.principalThick_zero_eq_isZero]

@[simp, grind =] lemma ofObj_zero : ofObj (0 : C) = ⊥ := rfl

/-- Any zero object generates `⊥ : PrincipalThickSubcategory C`. -/
lemma ofObj_of_isZero {Z : C} (hZ : IsZero Z) : ofObj Z = ⊥ := by
  ext X; rw [carrier_ofObj, ObjectProperty.principalThick_of_isZero hZ]
  exact (mem_bot_iff X).symm

/-- Join-semilattice structure on `PrincipalThickSubcategory C`, with `ofObj P ⊔ ofObj Q =
ofObj (P ⊞ Q)`. -/
instance instSemilatticeSup : SemilatticeSup (PrincipalThickSubcategory C) where
  sup A B :=
    { carrier := (A.carrier ⊔ B.carrier).thickClosure
      exists_gen := by
        obtain ⟨P, hP⟩ := A.exists_gen; obtain ⟨Q, hQ⟩ := B.exists_gen
        exact ⟨P ⊞ Q, by rw [hP, hQ, ObjectProperty.principalThick_biprod]⟩ }
  le_sup_left A B := by
    rw [← carrier_le_carrier_iff]; exact le_sup_left.trans (ObjectProperty.le_thickClosure _)
  le_sup_right A B := by
    rw [← carrier_le_carrier_iff]; exact le_sup_right.trans (ObjectProperty.le_thickClosure _)
  sup_le _ _ _ hAC hBC := by
    rw [← carrier_le_carrier_iff]
    exact ObjectProperty.thickClosure_le_iff.mpr
      (sup_le (carrier_le_carrier_iff.mpr hAC) (carrier_le_carrier_iff.mpr hBC))

@[simp, grind =] lemma carrier_sup (A B : PrincipalThickSubcategory C) :
    (A ⊔ B).carrier = (A.carrier ⊔ B.carrier).thickClosure := rfl

@[simp, grind =] lemma ofObj_biprod (P Q : C) : ofObj (P ⊞ Q) = ofObj P ⊔ ofObj Q := by
  ext X; rw [carrier_ofObj, ObjectProperty.principalThick_biprod]; rfl

/-- Order embedding of principal thick subcategories into all thick subcategories. -/
def toThickSubcategory : PrincipalThickSubcategory C ↪o ThickSubcategory C where
  toFun A := ⟨A.carrier, inferInstance⟩
  inj' _ _ h := ext fun X ↦ iff_of_eq (congrArg (fun S : ThickSubcategory C ↦ S.carrier X) h)
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma toThickSubcategory_apply (A : PrincipalThickSubcategory C) :
    (toThickSubcategory A).carrier = A.carrier := rfl

@[simp, grind =] lemma toThickSubcategory_bot :
    toThickSubcategory (⊥ : PrincipalThickSubcategory C) = ⊥ := by
  refine ThickSubcategory.ext fun X ↦ ?_
  rw [toThickSubcategory_apply, ThickSubcategory.carrier_bot, mem_carrier_iff]
  exact mem_bot_iff X

@[simp, grind =] lemma toThickSubcategory_sup (A B : PrincipalThickSubcategory C) :
    toThickSubcategory (A ⊔ B) = toThickSubcategory A ⊔ toThickSubcategory B := by
  refine ThickSubcategory.ext fun X ↦ ?_
  simp only [toThickSubcategory_apply, carrier_sup, ThickSubcategory.carrier_sup]

/-- Top element on `PrincipalThickSubcategory C` when an object `G : C` thick-generates `C`. -/
@[instance_reducible]
def orderTopOfPrincipalThickEqTop {G : C} (hG : ObjectProperty.principalThick G = ⊤) :
    OrderTop (PrincipalThickSubcategory C) where
  top := ofObj G
  le_top A X _ := by rw [mem_ofObj_iff, hG]; trivial

end PrincipalThickSubcategory
end PrincipalThickSubcategory
end Triangulated

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `PeriodicVectorCat` -/

namespace PeriodicVectorCat
open Triangulated

private noncomputable def biprodLinearEquiv (K : Type) [Field K]
    (A B : PeriodicVectorCat K) :
    (asFG K (A ⊞ B)).obj ≃ₗ[K] (asFG K A).obj × (asFG K B).obj where
  toFun x := ((biprod.fst : A ⊞ B ⟶ A).hom.hom x, (biprod.snd : A ⊞ B ⟶ B).hom.hom x)
  invFun p := (biprod.inl : A ⟶ A ⊞ B).hom.hom p.1 + (biprod.inr : B ⟶ A ⊞ B).hom.hom p.2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv x := by
    have ht : (biprod.fst : A ⊞ B ⟶ A) ≫ biprod.inl +
        (biprod.snd : A ⊞ B ⟶ B) ≫ biprod.inr = 𝟙 (A ⊞ B) := biprod.total
    exact LinearMap.congr_fun (congrArg (fun φ : A ⊞ B ⟶ A ⊞ B ↦ φ.hom.hom) ht) x
  right_inv p := by
    have e1 := LinearMap.congr_fun (congrArg (fun φ : A ⟶ A ↦ φ.hom.hom)
      (biprod.inl_fst : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.fst = 𝟙 A)) p.1
    have e2 := LinearMap.congr_fun (congrArg (fun φ : B ⟶ A ↦ φ.hom.hom)
      (biprod.inr_fst : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0)) p.2
    have e3 := LinearMap.congr_fun (congrArg (fun φ : A ⟶ B ↦ φ.hom.hom)
      (biprod.inl_snd : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0)) p.1
    have e4 := LinearMap.congr_fun (congrArg (fun φ : B ⟶ B ↦ φ.hom.hom)
      (biprod.inr_snd : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B)) p.2
    exact Prod.ext
      ((map_add (biprod.fst : A ⊞ B ⟶ A).hom.hom _ _).trans
        ((congrArg₂ (· + ·) e1 e2).trans (add_zero p.1)))
      ((map_add (biprod.snd : A ⊞ B ⟶ B).hom.hom _ _).trans
        ((congrArg₂ (· + ·) e3 e4).trans (zero_add p.2)))

private lemma not_isZero_of_finrank_pos (K : Type) [Field K] {X : PeriodicVectorCat K}
    (hd : 0 < Module.finrank K (asFG K X).obj) : ¬ IsZero X := by
  intro h0
  let F := forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)
  have hF0 : IsZero (F.obj (asFG K X)) := F.map_isZero h0
  have : Subsingleton (asFG K X).obj := by
    refine ⟨fun x y ↦ ?_⟩
    have hid : 𝟙 (F.obj (asFG K X)) = 0 := hF0.eq_of_src _ _
    have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) x
    have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) y
    simpa using hx.trans hy.symm
  have : Module.finrank K (asFG K X).obj = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- Over any field `K`, the monoidal unit `𝟙_ (PeriodicVectorCat K)` thick-generates
`PeriodicVectorCat K`. -/
theorem principalThick_unit_eq_top (K : Type) [Field K] :
    ObjectProperty.principalThick (𝟙_ (PeriodicVectorCat K)) = ⊤ := by
  rw [eq_top_iff]
  suffices h : ∀ (d : ℕ) (X : PeriodicVectorCat K),
      Module.finrank K (asFG K X).obj = d →
        ObjectProperty.principalThick (𝟙_ (PeriodicVectorCat K)) X from
    fun X _ ↦ h _ X rfl
  intro d
  induction d with
  | zero =>
    intro X hd
    have : Subsingleton (asFG K X).obj := Module.finrank_zero_iff.mp hd
    have h0 : IsZero X := by
      rw [IsZero.iff_id_eq_zero]
      exact FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    exact (ObjectProperty.principalThick _).prop_of_isZero h0
  | succ n ih =>
    intro X hd
    obtain ⟨r⟩ := retract_unit_of_not_isZero K (not_isZero_of_finrank_pos K (X := X) (by omega))
    obtain ⟨R, ⟨e⟩⟩ := exists_iso_biprod_of_retract r
    have eLin : (asFG K X).obj ≃ₗ[K]
        (asFG K (𝟙_ (PeriodicVectorCat K))).obj × (asFG K R).obj :=
      (FGModuleCat.isoToLinearEquiv e).trans (biprodLinearEquiv K (𝟙_ (PeriodicVectorCat K)) R)
    have hfr1 : Module.finrank K (asFG K (𝟙_ (PeriodicVectorCat K))).obj = 1 :=
      Module.finrank_self K
    have hfr : Module.finrank K (asFG K X).obj =
        Module.finrank K (asFG K (𝟙_ (PeriodicVectorCat K))).obj +
          Module.finrank K (asFG K R).obj := by
      rw [eLin.finrank_eq, Module.finrank_prod]
    exact (ObjectProperty.principalThick _).prop_of_iso e.symm
      ((ObjectProperty.prop_biprod_iff_of_isThick _ _ _).mpr
        ⟨ObjectProperty.prop_principalThick_self _, ih R (by omega)⟩)

/-- Over `ℚ`, `ObjectProperty.thickClosure (fun X : PeriodicVectorCat ℚ ↦ X = 𝟙_ _) = ⊤`. -/
theorem thickClosure_unit_eq_top_rat :
    ObjectProperty.thickClosure (fun X : PeriodicVectorCat ℚ ↦ X = 𝟙_ (PeriodicVectorCat ℚ)) =
      ⊤ :=
  principalThick_unit_eq_top ℚ

/-- Over any field `K`, every thick subcategory of `PeriodicVectorCat K` is a thick
tensor-ideal. -/
theorem isThickTensorIdeal_iff_isThick (K : Type) [Field K]
    (P : ObjectProperty (PeriodicVectorCat K)) : P.IsThickTensorIdeal ↔ P.IsThick :=
  ObjectProperty.isThickTensorIdeal_iff_isThick_of_thickClosure_unit_eq_top P
    (principalThick_unit_eq_top K)

/-- Every thick subcategory of `PeriodicVectorCat K` is either `IsZero` or `⊤`. -/
theorem isThick_eq_isZero_or_top (K : Type) [Field K]
    (P : ObjectProperty (PeriodicVectorCat K)) [P.IsThick] :
    P = IsZero (C := PeriodicVectorCat K) ∨ P = ⊤ := by
  by_cases h : ∀ X : PeriodicVectorCat K, P X → IsZero X
  · exact Or.inl (le_antisymm h (ObjectProperty.isZero_le_of_isThick P))
  · push Not at h
    obtain ⟨X, hPX, hnz⟩ := h
    obtain ⟨r⟩ := retract_unit_of_not_isZero K hnz
    exact Or.inr (eq_top_iff.mpr
      (principalThick_unit_eq_top K ▸ ObjectProperty.principalThick_le_iff.mpr
        (P.prop_of_retract r hPX)))

/-- The monoidal unit `(𝟙_, 𝟙_)` thick-generates `PeriodicVectorCat K × PeriodicVectorCat K`. -/
theorem principalThick_prod_unit_eq_top (K : Type) [Field K] :
    ObjectProperty.principalThick (𝟙_ (PeriodicVectorCat K × PeriodicVectorCat K)) = ⊤ :=
  ObjectProperty.principalThick_prod_eq_top (principalThick_unit_eq_top K)
    (principalThick_unit_eq_top K)

/-- `OrderTop` instance on `PrincipalThickSubcategory (PeriodicVectorCat K)`. -/
noncomputable instance instOrderTopPrincipalThick (K : Type) [Field K] :
    OrderTop (PrincipalThickSubcategory (PeriodicVectorCat K)) :=
  PrincipalThickSubcategory.orderTopOfPrincipalThickEqTop (principalThick_unit_eq_top K)

/-- `OrderTop` instance on `PrincipalThickSubcategory (PeriodicVectorCat K × PeriodicVectorCat K)`.
-/
noncomputable instance instOrderTopPrincipalThickProd (K : Type) [Field K] :
    OrderTop (PrincipalThickSubcategory (PeriodicVectorCat K × PeriodicVectorCat K)) :=
  PrincipalThickSubcategory.orderTopOfPrincipalThickEqTop (principalThick_prod_unit_eq_top K)

/-- Positive `[Nontrivial]` support-system witness: `balmerSupport` on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` satisfies `IsBalmerSupport`. -/
theorem isBalmerSupport_balmerSupport_ratProd :
    IsBalmerSupport (balmerSupport (C := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
  inferInstance

/-- Negative `[Nontrivial]` support-system witness: the constant `Set.univ` assignment on
`PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` fails `zero` and is not an `IsBalmerSupport`. -/
theorem not_isBalmerSupport_const_univ_ratProd :
    ¬ IsBalmerSupport (fun _ : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ ↦
      (Set.univ : Set (BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)))) := by
  intro h
  have hmem : fstZeroPrime ℚ ∈ (Set.univ :
      Set (BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))) := trivial
  rw [h.zero] at hmem; exact hmem

private lemma not_mem_of_principalThick_le_prime {A B : PeriodicVectorCat ℚ × PeriodicVectorCat ℚ}
    (Q : BalmerSpectrum (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ))
    (hle : PrincipalThickSubcategory.ofObj B ≤ PrincipalThickSubcategory.ofObj A)
    (hQ : Q.carrier A) (hnot : ¬ Q.carrier B) : False := by
  have : Q.carrier.IsThick := {}
  exact hnot ((ObjectProperty.principalThick_le_iff.mpr hQ) _
    ((PrincipalThickSubcategory.ofObj_le_iff _ _).mp hle))

/-- In `PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`,
`⊥ < ofObj (𝟙_, 0)`. -/
theorem bot_lt_ofObj_unit_zero_ratProd :
    (⊥ : PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) <
      PrincipalThickSubcategory.ofObj (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have h0 : (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ∈
      (⊥ : PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) :=
    h ▸ PrincipalThickSubcategory.self_mem_ofObj _
  exact not_isZero_unit ℚ
    ((CategoryTheory.Prod.fst _ _).map_isZero ((PrincipalThickSubcategory.mem_bot_iff _).mp h0))

/-- In `PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`,
`ofObj (𝟙_, 0) < ⊤`. -/
theorem ofObj_unit_zero_lt_top_ratProd :
    PrincipalThickSubcategory.ofObj (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) <
      (⊤ : PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hle : PrincipalThickSubcategory.ofObj ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) ≤
      PrincipalThickSubcategory.ofObj (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) := by
    rw [h]; exact le_top
  exact not_mem_of_principalThick_le_prime (sndZeroPrime ℚ) hle
    (Limits.isZero_zero _) (not_isZero_unit ℚ)

/-- Incomparability witness: `ofObj (𝟙_, 0) ≰ ofObj (0, 𝟙_)` in
`PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`. -/
theorem not_ofObj_unit_zero_le_zero_unit_ratProd :
    ¬ PrincipalThickSubcategory.ofObj (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) ≤
      PrincipalThickSubcategory.ofObj ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) :=
  fun hle ↦ not_mem_of_principalThick_le_prime (fstZeroPrime ℚ) hle
    (Limits.isZero_zero _) (not_isZero_unit ℚ)

/-- Incomparability witness: `ofObj (0, 𝟙_) ≰ ofObj (𝟙_, 0)` in
`PrincipalThickSubcategory (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ)`. -/
theorem not_ofObj_zero_unit_le_unit_zero_ratProd :
    ¬ PrincipalThickSubcategory.ofObj ((0 : PeriodicVectorCat ℚ), 𝟙_ (PeriodicVectorCat ℚ)) ≤
      PrincipalThickSubcategory.ofObj (𝟙_ (PeriodicVectorCat ℚ), (0 : PeriodicVectorCat ℚ)) :=
  fun hle ↦ not_mem_of_principalThick_le_prime (sndZeroPrime ℚ) hle
    (Limits.isZero_zero _) (not_isZero_unit ℚ)
end PeriodicVectorCat
end CategoryTheory
