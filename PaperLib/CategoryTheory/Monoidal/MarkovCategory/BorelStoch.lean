module

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.Representable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# The Category `BorelStoch` of Standard Borel Spaces and Markov Kernels

This module constructs the symmetric monoidal positive Markov category `BorelStoch` of standard
Borel measurable spaces and Markov kernels, establishes the standard Borel structure on Giry
probability spaces `ProbabilityMeasure X`, characterizes deterministic morphisms by measurable maps,
and proves that `BorelStoch` is representable and strongly representable via kernel disintegration,
following Fritz (2020) and Fritz–Gonda–Perrone–Rischel (2023) under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.MarkovCategory.instStandardBorelSpaceProbabilityMeasure`: scoped
  standard Borel structure on `ProbabilityMeasure X`.
* `PaperLib.CategoryTheory.MarkovCategory.BorelStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.of`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.Hom`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.ofKernel`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.ofMeasurable`,
  `PaperLib.CategoryTheory.MarkovCategory.borelStochToStoch`: Markov category of standard Borel
  spaces and Markov kernels and its full and faithful inclusion into `Stoch`.
* `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instMonoidalCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instSymmetricCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instCopyDiscardCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instMarkovCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.instPositiveCategory`: symmetric monoidal
  positive Markov category instances on `BorelStoch`.
* `PaperLib.CategoryTheory.MarkovCategory.instRepresentableMarkovCategoryBorelStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.instStronglyRepresentableMarkovCategoryBorelStoch`,
  `PaperLib.CategoryTheory.MarkovCategory.instIsCausalBorelStoch`: Giry representability, strong
  representability, and causality of `BorelStoch`.
* `PaperLib.CategoryTheory.MarkovCategory.fairCoinBorel`,
  `PaperLib.CategoryTheory.MarkovCategory.indepCoinsBorel`: Bernoulli coin witnesses in
  `BorelStoch.{0}`.

## Main results

* `PaperLib.CategoryTheory.MarkovCategory.standardBorelSpace_probabilityMeasure`: if `X` is
  standard Borel, then `ProbabilityMeasure X` with the Giry σ-algebra is standard Borel.
* `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.deterministic_iff_isDeterministic`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.deterministic_iff_exists_measurable_eq`:
  characterization of deterministic morphisms in `BorelStoch` as Dirac kernels of measurable maps.
* `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.condSource_comp_id_tensor_hom`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.isConditional_iff_compProd`,
  `PaperLib.CategoryTheory.MarkovCategory.BorelStoch.isGASEq₂_iff_ae_eq`: categorical conditioning
  and g.a.s. equality as kernel composition-products and pointwise a.e. equality.
* `PaperLib.CategoryTheory.MarkovCategory.dirac_borelStoch_real_apply`,
  `PaperLib.CategoryTheory.MarkovCategory.condDist_copy_borelStoch_real`,
  `PaperLib.CategoryTheory.MarkovCategory.not_deterministic_fairCoinBorel`,
  `PaperLib.CategoryTheory.MarkovCategory.not_isDeterministicGiven_indepCoinsBorel`,
  `PaperLib.CategoryTheory.MarkovCategory.condDist_indepCoinsBorel`: concrete witnesses on `ℝ` and
  `Bool` in `BorelStoch.{0}`.

## References

* Tobias Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Advances in Mathematics **370** (2020), 107239,
  doi:10.1016/j.aim.2020.107239.
* Tobias Fritz, Tomáš Gonda, Paolo Perrone, and Eigil Fjeldgren Rischel, *Representable Markov
  categories and comparison of statistical experiments in categorical probability*, Theoretical
  Computer Science **961** (2023), 113896, doi:10.1016/j.tcs.2023.113896.
* Michèle Giry, *A categorical approach to probability theory*, Categorical Aspects of Topology and
  Analysis, Lecture Notes in Mathematics **915**, Springer, Berlin, 1982, pp. 68–85,
  doi:10.1007/BFb0092872.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.
* Steve Awodey, *Category Theory*, Oxford Logic Guides, Oxford University Press, 2006,
  doi:10.1093/acprof:oso/9780198568612.001.0001.
* Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*,
  arXiv:2305.02826 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.CategoryTheory.MarkovCategory

open _root_.CategoryTheory _root_.CategoryTheory.MarkovCategory
open MeasureTheory ProbabilityTheory MonoidalCategory CopyDiscardCategory ComonObj BraidedCategory
open scoped ENNReal ProbabilityTheory

/-! ### 1. Standard Borel structure on `ProbabilityMeasure X` -/

/-- If `X` is a standard Borel measurable space, then `MeasureTheory.ProbabilityMeasure X` equipped
with the Giry σ-algebra is a standard Borel space. -/
theorem standardBorelSpace_probabilityMeasure (X : Type u) [MeasurableSpace X]
    [StandardBorelSpace X] : StandardBorelSpace (ProbabilityMeasure X) := by
  rcases ‹StandardBorelSpace X›.polish with ⟨τ, hBorel, hPolish⟩
  let _ : TopologicalSpace X := τ; have _ : BorelSpace X := hBorel
  have _ : PolishSpace X := hPolish
  exact ⟨inferInstance, TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace,
    MeasureTheory.ProbabilityMeasure.instPolishSpace X⟩

/-- Scoped standard Borel instance on `ProbabilityMeasure X`. -/
scoped instance instStandardBorelSpaceProbabilityMeasure (X : Type u) [MeasurableSpace X]
    [StandardBorelSpace X] : StandardBorelSpace (ProbabilityMeasure X) :=
  standardBorelSpace_probabilityMeasure X

/-! ### 2. The category `BorelStoch` and its Markov category structure -/

/-- The category `BorelStoch` of standard Borel measurable spaces and Markov kernels. -/
structure BorelStoch : Type (u + 1) where
  /-- Bundle a standard Borel measurable space as an object of `BorelStoch`. -/
  of ::
  /-- The underlying carrier type. -/
  obj : Type u
  /-- The measurable space structure on `obj`. -/
  [meas : MeasurableSpace obj]
  /-- Witness that `obj` is a standard Borel space. -/
  [borel : StandardBorelSpace obj]
attribute [instance] BorelStoch.meas BorelStoch.borel

namespace BorelStoch
@[simp] theorem of_obj (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] :
    (BorelStoch.of X).obj = X := rfl

/-- A morphism in `BorelStoch` from `X` to `Y` is a Markov kernel `Kernel X.obj Y.obj`. -/
@[ext] structure Hom (X Y : BorelStoch.{u}) where
  /-- Construct a morphism in `BorelStoch` from a Markov kernel. -/
  ofKernel ::
  /-- The underlying Markov kernel. -/
  hom : Kernel X.obj Y.obj
  /-- Proof that `hom` is a Markov kernel. -/
  [isMarkov : IsMarkovKernel hom]
attribute [instance] Hom.isMarkov

/-- Large category structure on `BorelStoch` with identity `Kernel.id` and composition `∘ₖ`. -/
noncomputable instance instCategory : LargeCategory BorelStoch.{u} where
  Hom X Y := Hom X Y
  id _ := { hom := Kernel.id }
  comp f g := { hom := g.hom ∘ₖ f.hom }
  id_comp f := Hom.ext (Kernel.comp_id f.hom)
  comp_id f := Hom.ext (Kernel.id_comp f.hom)
  assoc f g h := Hom.ext (Kernel.comp_assoc h.hom g.hom f.hom).symm

/-- The underlying kernel of any morphism `f : X ⟶ Y` in `BorelStoch` is a Markov kernel. -/
instance instIsMarkovKernelHom {X Y : BorelStoch.{u}} (f : X ⟶ Y) : IsMarkovKernel f.hom :=
  f.isMarkov

@[ext] theorem hom_ext {X Y : BorelStoch.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- Bundle a Markov kernel `κ : Kernel X.obj Y.obj` as a morphism `X ⟶ Y` in `BorelStoch`. -/
@[expose] def ofKernel {X Y : BorelStoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    X ⟶ Y :=
  { hom := κ }

@[simp] theorem ofKernel_hom {X Y : BorelStoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    (ofKernel (X := X) (Y := Y) κ).hom = κ := rfl

/-- Bundle a measurable function `g : X.obj → Y.obj` as a deterministic morphism `X ⟶ Y`. -/
@[expose] noncomputable def ofMeasurable {X Y : BorelStoch.{u}} (g : X.obj → Y.obj)
    (hg : Measurable g) : X ⟶ Y := ofKernel (Kernel.deterministic g hg)

@[simp] theorem ofMeasurable_hom {X Y : BorelStoch.{u}} (g : X.obj → Y.obj) (hg : Measurable g) :
    (ofMeasurable (X := X) (Y := Y) g hg).hom = Kernel.deterministic g hg := rfl

@[simp] theorem id_hom (X : BorelStoch.{u}) : (𝟙 X : X ⟶ X).hom = Kernel.id := rfl

@[simp] theorem comp_hom {X Y Z : BorelStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ₖ f.hom := rfl

/-- Underlying object in `Stoch` of an object in `BorelStoch`. -/
@[expose] def toStoch (X : BorelStoch.{u}) : Stoch.{u} := ⟨SFinKer.of X.obj⟩

/-- Monoidal category structure on `BorelStoch` via Cartesian products and `∥ₖ`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory BorelStoch.{u} where
  tensorObj X Y := BorelStoch.of (X.obj × Y.obj)
  whiskerLeft X _ _ f := { hom := Kernel.id ∥ₖ f.hom }
  whiskerRight f Y := { hom := f.hom ∥ₖ Kernel.id }
  tensorHom f g := { hom := f.hom ∥ₖ g.hom }
  tensorUnit := BorelStoch.of PUnit.{u + 1}
  associator X Y Z :=
    { hom := ofMeasurable MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _)
      inv := ofMeasurable MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _)
      hom_inv_id := by ext1; simp [Kernel.deterministic_comp_deterministic]; rfl
      inv_hom_id := by ext1; simp [Kernel.deterministic_comp_deterministic]; rfl }
  leftUnitor X :=
    { hom := ofMeasurable _root_.Prod.snd measurable_snd
      inv := ofMeasurable (fun x : X.obj ↦ (PUnit.unit, x)) (measurable_const.prodMk measurable_id)
      hom_inv_id := by
        ext1; simp only [comp_hom, ofMeasurable_hom, id_hom,
          Kernel.deterministic_comp_deterministic]
        ext ⟨⟨⟩, x⟩ s hs; simp [Kernel.deterministic_apply' _ _ hs, Kernel.id_apply]; rfl
      inv_hom_id := by ext1; simp [Kernel.deterministic_comp_deterministic]; rfl }
  rightUnitor X :=
    { hom := ofMeasurable _root_.Prod.fst measurable_fst
      inv := ofMeasurable (fun x : X.obj ↦ (x, PUnit.unit)) (measurable_id.prodMk measurable_const)
      hom_inv_id := by
        ext1; simp only [comp_hom, ofMeasurable_hom, id_hom,
          Kernel.deterministic_comp_deterministic]
        ext ⟨x, ⟨⟩⟩ s hs; simp [Kernel.deterministic_apply' _ _ hs, Kernel.id_apply]; rfl
      inv_hom_id := by ext1; simp [Kernel.deterministic_comp_deterministic]; rfl }
  tensorHom_def _ _ := Hom.ext Kernel.id_parallelComp_comp_parallelComp_id.symm
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext Kernel.parallelComp_comp_parallelComp
  whiskerLeft_id _ _ := Hom.ext Kernel.id_parallelComp_id
  id_whiskerRight _ _ := Hom.ext Kernel.id_parallelComp_id
  associator_naturality _ _ _ := by
    ext1; dsimp only [comp_hom, ofMeasurable_hom]
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]; ext p s hs
    rw [Kernel.map_apply' _ (by fun_prop) _ hs, Kernel.comap_apply' _ (by fun_prop)]
    repeat rw [Kernel.parallelComp_apply]
    rw [Measure.prod_apply hs, Measure.prod_apply (by measurability), lintegral_prod]
    · congr with a; rw [Measure.prod_apply (by measurability)]; rfl
    · exact (measurable_measure_prodMk_left (by measurability)).aemeasurable
  leftUnitor_naturality _ := by
    ext1; dsimp only [comp_hom, ofMeasurable_hom]
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]; ext p s hs
    rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.comap_apply' _ measurable_snd,
      Kernel.parallelComp_apply' (measurable_snd hs), Kernel.id_apply, lintegral_dirac]; rfl
  rightUnitor_naturality _ := by
    ext1; dsimp only [comp_hom, ofMeasurable_hom]
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]; ext p s hs
    rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.comap_apply' _ measurable_fst,
      Kernel.parallelComp_apply' (measurable_fst hs)]
    simp only [Kernel.id_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply']
    rw [← lintegral_indicator_one hs]; rfl
  pentagon _ _ _ _ := by
    ext1; simp [Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Kernel.deterministic_comp_deterministic]; rfl
  triangle _ _ := by
    ext1; simp [Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Kernel.deterministic_comp_deterministic]; rfl

@[simp] theorem tensorObj_obj (X Y : BorelStoch.{u}) : (X ⊗ Y).obj = (X.obj × Y.obj) := rfl

@[simp] theorem tensorUnit_obj : (𝟙_ BorelStoch.{u}).obj = PUnit.{u + 1} := rfl

@[simp] theorem whiskerLeft_hom (X : BorelStoch.{u}) {Y₁ Y₂ : BorelStoch.{u}} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom = Kernel.id ∥ₖ f.hom := rfl

@[simp] theorem whiskerRight_hom {X₁ X₂ : BorelStoch.{u}} (f : X₁ ⟶ X₂) (Y : BorelStoch.{u}) :
    (f ▷ Y).hom = f.hom ∥ₖ Kernel.id := rfl

@[simp] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : BorelStoch.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ∥ₖ g.hom := rfl

@[simp] theorem associator_hom_hom (X Y Z : BorelStoch.{u}) : (α_ X Y Z).hom.hom =
    Kernel.deterministic MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _) := rfl

@[simp] theorem associator_inv_hom (X Y Z : BorelStoch.{u}) : (α_ X Y Z).inv.hom =
    Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _) := rfl

@[simp] theorem leftUnitor_hom_hom (X : BorelStoch.{u}) :
    (λ_ X).hom.hom = Kernel.deterministic _root_.Prod.snd measurable_snd := rfl

@[simp] theorem leftUnitor_inv_hom (X : BorelStoch.{u}) : (λ_ X).inv.hom =
    Kernel.deterministic (fun x : X.obj ↦ (PUnit.unit, x))
      (measurable_const.prodMk measurable_id) := rfl

@[simp] theorem rightUnitor_hom_hom (X : BorelStoch.{u}) :
    (ρ_ X).hom.hom = Kernel.deterministic _root_.Prod.fst measurable_fst := rfl

@[simp] theorem rightUnitor_inv_hom (X : BorelStoch.{u}) : (ρ_ X).inv.hom =
    Kernel.deterministic (fun x : X.obj ↦ (x, PUnit.unit))
      (measurable_id.prodMk measurable_const) := rfl

/-- Symmetric monoidal structure on `BorelStoch` given by `Kernel.swap`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory BorelStoch.{u} where
  braiding X Y :=
    { hom := { hom := Kernel.swap X.obj Y.obj, isMarkov := by rw [Kernel.swap]; infer_instance }
      inv := { hom := Kernel.swap Y.obj X.obj, isMarkov := by rw [Kernel.swap]; infer_instance }
      hom_inv_id := by ext1; simp
      inv_hom_id := by ext1; simp }
  braiding_naturality_right _ _ _ _ := Hom.ext Kernel.swap_parallelComp
  braiding_naturality_left _ _ := Hom.ext Kernel.swap_parallelComp
  hexagon_forward _ _ _ := by
    ext1; simp only [comp_hom, associator_hom_hom, whiskerLeft_hom, whiskerRight_hom, Kernel.id,
      Kernel.swap, Kernel.deterministic_parallelComp_deterministic,
      Kernel.deterministic_comp_deterministic]; rfl
  hexagon_reverse _ _ _ := by
    ext1; simp only [comp_hom, associator_inv_hom, whiskerRight_hom, whiskerLeft_hom, Kernel.id,
      Kernel.swap, Kernel.deterministic_parallelComp_deterministic,
      Kernel.deterministic_comp_deterministic]; rfl
  symmetry _ _ := by ext1; simp

@[simp] theorem braiding_hom_hom (X Y : BorelStoch.{u}) :
    (β_ X Y).hom.hom = Kernel.swap X.obj Y.obj := rfl

@[simp] theorem braiding_inv_hom (X Y : BorelStoch.{u}) :
    (β_ X Y).inv.hom = Kernel.swap Y.obj X.obj := rfl

/-- Canonical comonoid object structure `(Kernel.copy, Kernel.discard)` on `BorelStoch`. -/
noncomputable instance instComonObj (X : BorelStoch.{u}) : ComonObj X where
  counit := { hom := Kernel.discard X.obj, isMarkov := by rw [Kernel.discard]; infer_instance }
  comul := { hom := Kernel.copy X.obj, isMarkov := by rw [Kernel.copy]; infer_instance }
  counit_comul := by
    ext1; simp only [comp_hom, whiskerRight_hom, Kernel.discard, Kernel.copy, Kernel.id,
      Kernel.deterministic_parallelComp_deterministic, Kernel.deterministic_comp_deterministic]; rfl
  comul_counit := by
    ext1; simp only [comp_hom, whiskerLeft_hom, Kernel.discard, Kernel.copy, Kernel.id,
      Kernel.deterministic_parallelComp_deterministic, Kernel.deterministic_comp_deterministic]; rfl
  comul_assoc := by
    ext1; simp only [comp_hom, whiskerRight_hom, whiskerLeft_hom, associator_hom_hom, Kernel.copy,
      Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Kernel.deterministic_comp_deterministic]; rfl

@[simp] theorem counit_hom (X : BorelStoch.{u}) : (ε[X]).hom = Kernel.discard X.obj := rfl

@[simp] theorem comul_hom (X : BorelStoch.{u}) : (Δ[X]).hom = Kernel.copy X.obj := rfl

/-- Copy-discard category structure on `BorelStoch`. -/
noncomputable instance instCopyDiscardCategory : CopyDiscardCategory BorelStoch.{u} where
  isCommComonObj _ := ⟨Hom.ext Kernel.swap_copy⟩
  copy_tensor _ _ := by
    ext1; dsimp only [MonoidalCategory.tensorμ]
    simp only [comp_hom, tensorHom_hom, comul_hom, associator_hom_hom, whiskerLeft_hom,
      associator_inv_hom, whiskerRight_hom, braiding_hom_hom, Kernel.copy, Kernel.id, Kernel.swap,
      Kernel.deterministic_parallelComp_deterministic, Kernel.deterministic_comp_deterministic]; rfl
  discard_tensor _ _ := by
    ext1; simp only [counit_hom, comp_hom, tensorHom_hom, leftUnitor_hom_hom, Kernel.discard,
      Kernel.deterministic_parallelComp_deterministic, Kernel.deterministic_comp_deterministic]; rfl
  copy_unit := by
    ext1; ext ⟨⟩ s hs
    simp [comul_hom, leftUnitor_inv_hom, Kernel.copy_apply, Kernel.deterministic_apply' _ _ hs]; rfl
  discard_unit := by
    ext1; ext ⟨⟩ s _; simp [counit_hom, id_hom, Kernel.discard_apply, Kernel.id_apply]

/-- Markov category structure on `BorelStoch`: every Markov kernel commutes with discarding. -/
noncomputable instance instMarkovCategory : MarkovCategory BorelStoch.{u} where
  discard_natural _ := by ext1; simp

end BorelStoch

/-- Full and faithful forgetful functor `BorelStoch.{u} ⥤ Stoch.{u}`. -/
@[expose, simps] def borelStochToStoch : BorelStoch.{u} ⥤ Stoch.{u} where
  obj X := X.toStoch
  map f := ⟨⟨f.hom, (inferInstance : IsSFiniteKernel f.hom)⟩, f.isMarkov⟩

/-- `borelStochToStoch` is faithful. -/
instance instFaithfulBorelStochToStoch : borelStochToStoch.{u}.Faithful where
  map_injective h := BorelStoch.hom_ext (congrArg (fun m ↦ m.hom.hom) h)

/-- `borelStochToStoch` is full. -/
instance instFullBorelStochToStoch : borelStochToStoch.{u}.Full where
  map_surjective f := ⟨{ hom := f.hom.hom, isMarkov := f.property }, rfl⟩

/-! ### 3. Deterministic morphisms and positive Markov category structure -/

namespace BorelStoch

/-- `Deterministic f` in `BorelStoch` coincides with `ProbabilityTheory.IsDeterministic f.hom`. -/
theorem deterministic_iff_isDeterministic {X Y : BorelStoch.{u}} (f : X ⟶ Y) :
    Deterministic f ↔ IsDeterministic f.hom := by
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ⟨by simp, ?_⟩⟩
  · simpa only [comp_hom, comul_hom, tensorHom_hom] using
      (congrArg Hom.hom (Deterministic.copy_natural f)).symm
  · ext1; simpa only [comp_hom, comul_hom, tensorHom_hom] using h.parallelComp_self_comp_copy'.symm

/-- The underlying kernel of a deterministic morphism in `BorelStoch` is `IsDeterministic`. -/
instance instIsDeterministicHom {X Y : BorelStoch.{u}} (f : X ⟶ Y) [Deterministic f] :
    IsDeterministic f.hom := (deterministic_iff_isDeterministic f).mp ‹_›

/-- `ofKernel κ` is deterministic whenever `κ` is `IsDeterministic`. -/
instance instDeterministicOfKernel {X Y : BorelStoch.{u}} (κ : Kernel X.obj Y.obj)
    [IsMarkovKernel κ] [IsDeterministic κ] : Deterministic (ofKernel (X := X) (Y := Y) κ) :=
  (deterministic_iff_isDeterministic _).mpr ‹_›

/-- `ofMeasurable g hg` is deterministic for every measurable map `g`. -/
instance instDeterministicOfMeasurable {X Y : BorelStoch.{u}} (g : X.obj → Y.obj)
    (hg : Measurable g) : Deterministic (ofMeasurable (X := X) (Y := Y) g hg) := by
  rw [ofMeasurable]; infer_instance

/-- The discard morphism `ε[X]` in `BorelStoch` is deterministic. -/
instance instDeterministicCounit (X : BorelStoch.{u}) : Deterministic (ε[X]) :=
  (deterministic_iff_isDeterministic _).mpr (by rw [counit_hom, Kernel.discard]; infer_instance)

/-- Positive Markov category structure on `BorelStoch`. -/
noncomputable instance instPositiveCategory : PositiveCategory BorelStoch.{u} where
  copy_comp_natural f g _ := by
    have : IsDeterministic (g.hom ∘ₖ f.hom) := instIsDeterministicHom (f ≫ g)
    ext1; simpa only [comp_hom, comul_hom, tensorHom_hom, id_hom] using
      Kernel.comp_parallelComp_comp_copy.symm

/-- A morphism `f : X ⟶ Y` in `BorelStoch` is deterministic iff its kernel is `Kernel.deterministic`
of a measurable map `g : X.obj → Y.obj`. -/
theorem deterministic_iff_exists_measurable_eq {X Y : BorelStoch.{u}} (f : X ⟶ Y) :
    Deterministic f ↔
      ∃ (g : X.obj → Y.obj) (hg : Measurable g), f.hom = Kernel.deterministic g hg := by
  rw [deterministic_iff_isDeterministic]
  exact ⟨fun _ ↦ Kernel.IsDeterministic.exists_eq_deterministic f.hom,
    fun ⟨_, _, hfg⟩ ↦ by rw [hfg]; infer_instance⟩

end BorelStoch

/-- Alias of `BorelStoch.deterministic_iff_exists_measurable_eq` in the parent namespace. -/
theorem deterministic_iff_exists_measurable_eq {X Y : BorelStoch.{u}} (f : X ⟶ Y) :
    Deterministic f ↔
      ∃ (g : X.obj → Y.obj) (hg : Measurable g), f.hom = Kernel.deterministic g hg :=
  BorelStoch.deterministic_iff_exists_measurable_eq f

/-! ### 4. Marginals, conditioning, and g.a.s. equality via kernel composition-products -/

namespace BorelStoch

private lemma comp_hom_apply' {W₁ W₂ W₃ : BorelStoch.{u}} (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃)
    (w : W₁.obj) {s : Set W₃.obj} (hs : MeasurableSet s) :
    (f ≫ g).hom w s = ∫⁻ y, g.hom y s ∂(f.hom w) := Kernel.comp_apply' g.hom f.hom w hs

private lemma comp_hom_prod_apply' {W₁ W₂ W₃ W₄ : BorelStoch.{u}} (f : W₁ ⊗ W₂ ⟶ W₃)
    (g : W₃ ⟶ W₄) (w₁ : W₁.obj) (w₂ : W₂.obj) {s : Set W₄.obj} (hs : MeasurableSet s) :
    (f ≫ g).hom (w₁, w₂) s = ∫⁻ y, g.hom y s ∂(f.hom (w₁, w₂)) :=
  Kernel.comp_apply' g.hom f.hom (w₁, w₂) hs

private lemma comp_hom_unit_apply' {W₂ W₃ : BorelStoch.{u}} (f : 𝟙_ BorelStoch.{u} ⟶ W₂)
    (g : W₂ ⟶ W₃) {s : Set W₃.obj} (hs : MeasurableSet s) :
    (f ≫ g).hom PUnit.unit s = ∫⁻ y, g.hom y s ∂(f.hom PUnit.unit) :=
  Kernel.comp_apply' g.hom f.hom PUnit.unit hs

@[simp] theorem marginalFst_hom {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y) :
    (marginalFst f).hom = Kernel.fst f.hom := by
  rw [marginalFst_def]
  simp only [comp_hom, id_tensorHom, whiskerLeft_hom, counit_hom, rightUnitor_hom_hom, Kernel.id,
    Kernel.discard, Kernel.deterministic_parallelComp_deterministic,
    Kernel.deterministic_comp_deterministic]
  change Kernel.deterministic _root_.Prod.fst measurable_fst ∘ₖ f.hom = Kernel.fst f.hom
  rw [Kernel.deterministic_comp_eq_map, Kernel.fst_eq]

@[simp] theorem marginalSnd_hom {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y) :
    (marginalSnd f).hom = Kernel.snd f.hom := by
  rw [marginalSnd_def]
  simp only [comp_hom, tensorHom_id, whiskerRight_hom, counit_hom, leftUnitor_hom_hom, Kernel.id,
    Kernel.discard, Kernel.deterministic_parallelComp_deterministic,
    Kernel.deterministic_comp_deterministic]
  change Kernel.deterministic _root_.Prod.snd measurable_snd ∘ₖ f.hom = Kernel.snd f.hom
  rw [Kernel.deterministic_comp_eq_map, Kernel.snd_eq]

/-- In `BorelStoch`, composing `condSource p` with `𝟙 X ⊗ₘ c` corresponds on underlying kernels to
the composition-product `p.hom ⊗ₖ Kernel.comap c.hom _root_.Prod.swap measurable_swap`. -/
theorem condSource_comp_id_tensor_hom {A X Z : BorelStoch.{u}} (p : A ⟶ X) (c : X ⊗ A ⟶ Z) :
    (condSource p ≫ (𝟙 X ⊗ₘ c)).hom =
      p.hom ⊗ₖ Kernel.comap c.hom _root_.Prod.swap measurable_swap := by
  ext a : 1
  have : @IsFiniteMeasure (X.obj × Z.obj) inferInstance ((condSource p ≫ (𝟙 X ⊗ₘ c)).hom a) := by
    change IsFiniteMeasure ((condSource p ≫ (𝟙 X ⊗ₘ c)).hom a); infer_instance
  refine Measure.ext_prod fun {u v} hu hv ↦ ?_
  rw [Kernel.compProd_apply_prod hu hv]
  have hRHS : ∫⁻ x in u, (Kernel.comap c.hom _root_.Prod.swap measurable_swap) (a, x) v ∂(p.hom a) =
      ∫⁻ x, u.indicator (fun x ↦ c.hom (x, a) v) x ∂(p.hom a) := by
    rw [← lintegral_indicator hu]; rfl
  rw [hRHS, condSource_def, Category.assoc, Category.assoc, comp_hom_apply' _ _ a (hu.prod hv),
    comul_hom, Kernel.copy_apply, lintegral_dirac' _ (Kernel.measurable_coe _ (hu.prod hv)),
    comp_hom_prod_apply' _ _ a a (hu.prod hv), tensorHom_id, whiskerRight_hom,
    Kernel.parallelComp_apply]
  have : @SFinite (X.obj × X.obj) inferInstance ((p ≫ Δ[X]).hom a) := by
    change SFinite ((p ≫ Δ[X]).hom a); infer_instance
  refine (lintegral_prod _ (Kernel.measurable_coe _ (hu.prod hv)).aemeasurable).trans ?_
  have hinner : ∀ xx : (X ⊗ X).obj,
      ∫⁻ b, ((α_ X X A).hom ≫ (𝟙 X ⊗ₘ c)).hom (xx, b) (u ×ˢ v) ∂(Kernel.id a) =
        ((α_ X X A).hom ≫ (𝟙 X ⊗ₘ c)).hom (xx, a) (u ×ˢ v) := fun xx ↦ by
    rw [Kernel.id_apply, lintegral_dirac' _]
    exact (Kernel.measurable_coe _ (hu.prod hv)).comp measurable_prodMk_left
  simp_rw [hinner]
  rw [comp_hom, comul_hom, Kernel.copy, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (f := Function.diag) (measurable_id.prodMk measurable_id)]
  refine (lintegral_map ((Kernel.measurable_coe _ (hu.prod hv)).comp measurable_prodMk_right)
    (show Measurable Function.diag from measurable_id.prodMk measurable_id)).trans
    (lintegral_congr fun x ↦ ?_)
  dsimp only [Function.diag, Function.comp_def]
  rw [comp_hom, Kernel.comp_apply' _ _ _ (hu.prod hv), associator_hom_hom,
    Kernel.deterministic_apply, lintegral_dirac' _ (Kernel.measurable_coe _ (hu.prod hv))]
  change ((𝟙 X ⊗ₘ c).hom (x, (x, a))) (u ×ˢ v) = _
  rw [id_tensorHom, whiskerLeft_hom, Kernel.parallelComp_apply_prod,
    Kernel.id_apply, Measure.dirac_apply' _ hu]
  by_cases hxu : x ∈ u <;> simp [hxu]

/-- `c : X ⊗ A ⟶ Y` is a categorical conditional of `f : A ⟶ X ⊗ Y` in `BorelStoch` iff
`Kernel.comap c.hom _root_.Prod.swap measurable_swap` disintegrates `f.hom`. -/
theorem isConditional_iff_compProd {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditional f c ↔
      Kernel.fst f.hom ⊗ₖ Kernel.comap c.hom _root_.Prod.swap measurable_swap = f.hom := by
  rw [isConditional_def, BorelStoch.hom_ext_iff, condSource_comp_id_tensor_hom, marginalFst_hom]

/-- Two morphisms `c₁, c₂ : X ⊗ A ⟶ Z` in `BorelStoch` satisfy `IsGASEq₂ p c₁ c₂` iff for every
`a : A.obj`, `c₁.hom (x, a) = c₂.hom (x, a)` for `(p.hom a)`-almost every `x : X.obj`. -/
theorem isGASEq₂_iff_ae_eq {A X Z : BorelStoch.{u}} (p : A ⟶ X) (c₁ c₂ : X ⊗ A ⟶ Z) :
    IsGASEq₂ p c₁ c₂ ↔ ∀ a : A.obj, ∀ᵐ x ∂(p.hom a), c₁.hom (x, a) = c₂.hom (x, a) := by
  rw [isGASEq₂_def, BorelStoch.hom_ext_iff, condSource_comp_id_tensor_hom,
    condSource_comp_id_tensor_hom]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (p.hom a)
    have hZ : Nonempty Z.obj := nonempty_of_isProbabilityMeasure (c₁.hom (x₀, a))
    let κ₁ : Kernel X.obj Z.obj := Kernel.comap c₁.hom (fun x ↦ (x, a)) measurable_prodMk_right
    let κ₂ : Kernel X.obj Z.obj := Kernel.comap c₂.hom (fun x ↦ (x, a)) measurable_prodMk_right
    let ρ : Measure (X.obj × Z.obj) := (p.hom a) ⊗ₘ κ₁
    have hfst : ρ.fst = p.hom a := Measure.fst_compProd (p.hom a) κ₁
    have hρ₁ : ρ = ρ.fst ⊗ₘ κ₁ := by rw [hfst]
    have hρ₂ : ρ = ρ.fst ⊗ₘ κ₂ := by
      rw [hfst]; ext s hs
      simpa only [Measure.compProd_apply hs, Kernel.compProd_apply hs, κ₁, κ₂, ρ,
        Kernel.comap_apply, _root_.Prod.swap_prod_mk] using congrArg (fun η ↦ η a s) h
    have hae₁ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₁ hρ₁
    have hae₂ := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ₂ hρ₂
    rw [hfst] at hae₁ hae₂
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂ using hx₁.trans hx₂.symm
  · ext a : 1; refine Measure.ext_prod fun {u v} hu hv ↦ ?_
    rw [Kernel.compProd_apply_prod hu hv, Kernel.compProd_apply_prod hu hv]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h a] with x hx; simp only [Kernel.comap_apply, _root_.Prod.swap_prod_mk, hx]
end BorelStoch

/-! ### 5. Representability and strong representability of `BorelStoch` -/

/-- `BorelStoch` is a representable Markov category with distribution objects
`distObj X = BorelStoch.of (ProbabilityMeasure X.obj)` and sampling kernel
`TauCeti.Probability.samplingKernel X.obj`. -/
noncomputable instance instRepresentableMarkovCategoryBorelStoch :
    RepresentableMarkovCategory BorelStoch.{u} where
  distObj X := BorelStoch.of (ProbabilityMeasure X.obj)
  samp X := BorelStoch.ofKernel (X := BorelStoch.of (ProbabilityMeasure X.obj)) (Y := X)
    (TauCeti.Probability.samplingKernel X.obj)
  detLift {A X} f :=
    BorelStoch.ofMeasurable (X := A) (Y := BorelStoch.of (ProbabilityMeasure X.obj))
      f.hom.probabilityMeasure f.hom.measurable_probabilityMeasure
  det_detLift {A X} f :=
    BorelStoch.instDeterministicOfMeasurable (X := A)
      (Y := BorelStoch.of (ProbabilityMeasure X.obj))
      f.hom.probabilityMeasure f.hom.measurable_probabilityMeasure
  detLift_samp {A X} f := by
    ext1
    change TauCeti.Probability.samplingKernel X.obj ∘ₖ
      Kernel.deterministic f.hom.probabilityMeasure f.hom.measurable_probabilityMeasure = f.hom
    rw [Kernel.comp_deterministic_eq_comap]
    ext a : 1
    simp [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
  detLift_unique {A X f} g _ hg := by
    obtain ⟨k, hk, hgk⟩ := (BorelStoch.deterministic_iff_exists_measurable_eq g).mp ‹_›
    ext1; rw [hgk]
    change Kernel.deterministic k hk =
      Kernel.deterministic f.hom.probabilityMeasure f.hom.measurable_probabilityMeasure
    have hfun : k = f.hom.probabilityMeasure := by
      ext a : 1
      have ha : (k a : Measure X.obj) = f.hom a := by
        simpa only [BorelStoch.comp_hom, hgk, BorelStoch.ofKernel_hom,
          Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
          TauCeti.Probability.samplingKernel_apply] using
          congrArg (fun m ↦ m.hom a) hg
      exact ProbabilityMeasure.toMeasure_injective
        (ha.trans (f.hom.probabilityMeasure_toMeasure a).symm)
    subst hfun; rfl

namespace BorelStoch
@[simp] theorem distObj_eq (X : BorelStoch.{u}) :
    distObj X = BorelStoch.of (ProbabilityMeasure X.obj) := rfl

@[simp] theorem distObj_obj (X : BorelStoch.{u}) : (distObj X).obj = ProbabilityMeasure X.obj := rfl

@[simp] theorem samp_hom (X : BorelStoch.{u}) :
    (samp X).hom = TauCeti.Probability.samplingKernel X.obj := rfl

@[simp] theorem detLift_hom {A X : BorelStoch.{u}} (f : A ⟶ X) :
    (detLift f).hom =
      Kernel.deterministic f.hom.probabilityMeasure f.hom.measurable_probabilityMeasure := rfl

/-- View `f.hom` for `f : A ⟶ X ⊗ Y` directly as `Kernel A.obj (X.obj × Y.obj)`. -/
@[expose] def prodHom {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y) :
    Kernel A.obj (X.obj × Y.obj) := f.hom

/-- `prodHom f` is a Markov kernel. -/
instance instIsMarkovProdHom {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y) :
    IsMarkovKernel (prodHom f) := f.isMarkov

/-- Bundle `κ : Kernel (X.obj × A.obj) Y.obj` as a morphism `X ⊗ A ⟶ Y` in `BorelStoch`. -/
@[expose] def ofDomProdKernel {X A Y : BorelStoch.{u}} (κ : Kernel (X.obj × A.obj) Y.obj)
    [h : IsMarkovKernel κ] : X ⊗ A ⟶ Y := { hom := κ, isMarkov := h }

/-- The unique morphism `A ⟶ W` in `BorelStoch` out of an empty carrier `A.obj`. -/
@[expose] noncomputable def emptyHom (A W : BorelStoch.{u}) [IsEmpty A.obj] : A ⟶ W :=
  ofKernel { toFun := fun a ↦ isEmptyElim a
             measurable' := fun s _ ↦ by
               rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]; exact MeasurableSet.empty }

private lemma isEmpty_source_of_not_nonempty {A X Y : BorelStoch.{u}} (f : A ⟶ X ⊗ Y)
    (hY : ¬ Nonempty Y.obj) : IsEmpty A.obj := by
  have : IsEmpty Y.obj := not_nonempty_iff.mp hY
  have : IsEmpty (X ⊗ Y).obj := isEmpty_prod.mpr (Or.inr ‹_›)
  exact ⟨fun a ↦ isEmptyElim (nonempty_of_isProbabilityMeasure (f.hom a)).some⟩

private lemma hom_eq_of_isEmpty {A W : BorelStoch.{u}} [IsEmpty A.obj] (u v : A ⟶ W) : u = v := by
  ext1; ext a : 1; exact isEmptyElim a

private lemma isZeroOneMeasure_hom_of_comul {W Ω : BorelStoch.{u}} (c : W ⟶ Ω) (w : W.obj)
    (hw : (c ≫ Δ[Ω]).hom w = (Δ[W] ≫ (c ⊗ₘ c)).hom w) : IsZeroOneMeasure (c.hom w) := by
  refine ⟨fun s hs ↦ ?_⟩
  have hss := congrArg (fun μ : Measure (Ω.obj × Ω.obj) ↦ μ (s ×ˢ s)) hw
  change (Kernel.copy Ω.obj ∘ₖ c.hom) w (s ×ˢ s) =
    ((c.hom ∥ₖ c.hom) ∘ₖ Kernel.copy W.obj) w (s ×ˢ s) at hss
  rw [Kernel.copy_comp_apply_prod c.hom w hs hs, Set.inter_self, Kernel.parallelComp_comp_copy,
    Kernel.prod_apply_prod] at hss
  by_cases hc0 : c.hom w s = 0
  · exact Or.inl hc0
  · exact Or.inr ((ENNReal.mul_eq_left hc0 (measure_ne_top (c.hom w) s)).mp hss.symm)

private lemma samp_comp_hom_apply_of_eq_dirac {W Y : BorelStoch.{u}} (c : W ⟶ distObj Y)
    (w : W.obj) {q : ProbabilityMeasure Y.obj} (hq : c.hom w = Measure.dirac q) :
    (c ≫ samp Y).hom w = (q : Measure Y.obj) := by
  ext s hs; rw [comp_hom_apply' _ _ w hs, hq, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    samp_hom, TauCeti.Probability.samplingKernel_apply]

private lemma tensor_comul_eq (X Y : BorelStoch.{u}) :
    @ComonObj.comul _ _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul _ _ _ (X ⊗ Y) (instComonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, CopyDiscardCategory.copy_tensor]
end BorelStoch

/-- `BorelStoch` is a strongly representable Markov category via standard Borel kernel
disintegration (`ProbabilityTheory.Kernel.condKernel`) and almost-everywhere uniqueness
(`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`). -/
noncomputable instance instStronglyRepresentableMarkovCategoryBorelStoch :
    StronglyRepresentableMarkovCategory BorelStoch.{u} where
  condDist {A X Y} f := by
    classical
    exact if hY : Nonempty Y.obj then
      let _ : Nonempty Y.obj := hY
      let κ := Kernel.condKernel (BorelStoch.prodHom f)
      condSource (marginalFst f) ≫ (𝟙 X ⊗ₘ
        detLift (BorelStoch.ofDomProdKernel (Kernel.comap κ _root_.Prod.swap measurable_swap)))
    else
      have : IsEmpty Y.obj := not_nonempty_iff.mp hY
      have : IsEmpty (X ⊗ Y).obj := isEmpty_prod.mpr (Or.inr ‹_›)
      have : IsEmpty A.obj :=
        ⟨fun a ↦ isEmptyElim (nonempty_of_isProbabilityMeasure (f.hom a)).some⟩
      BorelStoch.emptyHom A (X ⊗ distObj Y)
  isDeterministicGiven_condDist {A X Y} f := by
    classical
    dsimp only; split_ifs with hY
    · let _ : Nonempty Y.obj := hY
      let κ := Kernel.condKernel (BorelStoch.prodHom f)
      let cSwap : X ⊗ A ⟶ Y :=
        BorelStoch.ofDomProdKernel (Kernel.comap κ _root_.Prod.swap measurable_swap)
      exact (isConditional_of_condSource_comp (p := marginalFst f) (c := detLift cSwap)
        rfl).isDeterministicGiven_of_deterministic
    · have := BorelStoch.isEmpty_source_of_not_nonempty f hY
      have : IsEmpty (X ⊗ A).obj := isEmpty_prod.mpr (Or.inr ‹_›)
      exact ⟨BorelStoch.emptyHom (X ⊗ A) (distObj Y),
        (isConditional_def _ _).mpr (BorelStoch.hom_eq_of_isEmpty _ _),
        (isConditionalDeterministic_def _ _).mpr (BorelStoch.hom_eq_of_isEmpty _ _)⟩
  condDist_comp_samp {A X Y} f := by
    classical
    dsimp only; split_ifs with hY
    · let _ : Nonempty Y.obj := hY
      let κ := Kernel.condKernel (BorelStoch.prodHom f)
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, detLift_samp]
      ext1; rw [BorelStoch.condSource_comp_id_tensor_hom, BorelStoch.marginalFst_hom]
      have hswap : Kernel.comap
          (BorelStoch.ofDomProdKernel (X := X) (A := A) (Y := Y)
            (Kernel.comap κ _root_.Prod.swap measurable_swap)).hom
          _root_.Prod.swap measurable_swap = κ := by
        ext p : 1; simp [BorelStoch.ofDomProdKernel, Kernel.comap_apply]
      rw [hswap]; exact Kernel.disintegrate (BorelStoch.prodHom f) κ
    · have := BorelStoch.isEmpty_source_of_not_nonempty f hY
      exact BorelStoch.hom_eq_of_isEmpty _ _
  condDist_unique {A X Y f} g hg_det hg_samp := by
    classical
    dsimp only; split_ifs with hY
    · let _ : Nonempty Y.obj := hY
      let κ : Kernel (A.obj × X.obj) Y.obj := Kernel.condKernel (BorelStoch.prodHom f)
      let cSwap : X ⊗ A ⟶ Y :=
        BorelStoch.ofDomProdKernel (Kernel.comap κ _root_.Prod.swap measurable_swap)
      let c_f : X ⊗ A ⟶ distObj Y := detLift cSwap
      have hswap : Kernel.comap cSwap.hom _root_.Prod.swap measurable_swap = κ := by
        ext p : 1; simp [cSwap, BorelStoch.ofDomProdKernel, Kernel.comap_apply]
      obtain ⟨c, hc_cond, hc_det⟩ := hg_det
      have hmf : marginalFst g = marginalFst f := by
        rw [← hg_samp, marginalFst_comp_tensorHom, Category.comp_id]
      have hc_f_cond : IsConditional f (c_f ≫ samp Y) := by
        rw [BorelStoch.isConditional_iff_compProd, detLift_samp, hswap]
        exact Kernel.disintegrate (BorelStoch.prodHom f) κ
      have hc_samp_cond : IsConditional f (c ≫ samp Y) := by
        rw [← hg_samp]; exact hc_cond.comp_id_tensor (samp Y)
      have hae_samp := (BorelStoch.isGASEq₂_iff_ae_eq _ _ _).mp (hc_samp_cond.isGASEq₂ hc_f_cond)
      have hae_copy := (BorelStoch.isGASEq₂_iff_ae_eq _ _ _).mp
        (hmf ▸ (isConditionalDeterministic_iff_isGASEq₂ g c).mp hc_det)
      have hae_c : ∀ a : A.obj, ∀ᵐ x ∂((marginalFst f).hom a),
          c.hom (x, a) = c_f.hom (x, a) := fun a ↦ by
        filter_upwards [hae_samp a, hae_copy a] with x hxs hxc
        rw [BorelStoch.tensor_comul_eq] at hxc
        have hzo := BorelStoch.isZeroOneMeasure_hom_of_comul c (x, a) hxc
        obtain ⟨q, hq⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := c.hom (x, a))
        have h1 := BorelStoch.samp_comp_hom_apply_of_eq_dirac c (x, a) hq
        have h2 : (c_f ≫ samp Y).hom (x, a) = cSwap.hom (x, a) := by
          rw [detLift_samp]
        have hq_eq : q = cSwap.hom.probabilityMeasure (x, a) :=
          ProbabilityMeasure.toMeasure_injective (h1.symm.trans
            (hxs.trans (h2.trans (cSwap.hom.probabilityMeasure_toMeasure (x, a)).symm)))
        rw [hq, hq_eq]; symm; rw [BorelStoch.detLift_hom, Kernel.deterministic_apply]
      rw [← hc_cond.eq, hmf]
      exact (isGASEq₂_def _ _ _).mp ((BorelStoch.isGASEq₂_iff_ae_eq _ _ _).mpr hae_c)
    · have := BorelStoch.isEmpty_source_of_not_nonempty f hY
      exact BorelStoch.hom_eq_of_isEmpty _ _

/-- `BorelStoch` is a causal Markov category. -/
instance instIsCausalBorelStoch : IsCausal BorelStoch.{u} := isCausal_of_hasConditionals

/-! ### 6. Concrete witnesses in `BorelStoch.{0}` (`ℝ` and `Bool`) -/
section Witnesses

private lemma isConditional_leftUnitor_inv_tensor {X Y : BorelStoch.{u}}
    (p : 𝟙_ BorelStoch.{u} ⟶ X) (q : 𝟙_ BorelStoch.{u} ⟶ Y) :
    IsConditional ((λ_ (𝟙_ BorelStoch.{u})).inv ≫ (p ⊗ₘ q)) (ε[X ⊗ 𝟙_ BorelStoch.{u}] ≫ q) := by
  rw [BorelStoch.isConditional_iff_compProd, ← BorelStoch.marginalFst_hom,
    marginalFst_comp_tensorHom, marginalFst_tensorUnit_left, discard_unit, Category.id_comp]
  ext ⟨⟩ : 1
  have : @IsFiniteMeasure (X.obj × Y.obj) inferInstance
      (((λ_ (𝟙_ BorelStoch.{u})).inv ≫ (p ⊗ₘ q)).hom PUnit.unit) := by
    change IsFiniteMeasure (((λ_ (𝟙_ BorelStoch.{u})).inv ≫ (p ⊗ₘ q)).hom PUnit.unit)
    infer_instance
  refine Measure.ext_prod fun {u v} hu hv ↦ ?_
  rw [Kernel.compProd_apply_prod hu hv, BorelStoch.comp_hom_unit_apply' _ _ (hu.prod hv),
    BorelStoch.leftUnitor_inv_hom, Kernel.deterministic_apply,
    lintegral_dirac' _ (Kernel.measurable_coe _ (hu.prod hv)), BorelStoch.tensorHom_hom,
    Kernel.parallelComp_apply_prod]
  have hconst : ∀ x : X.obj,
      (Kernel.comap (ε[X ⊗ 𝟙_ BorelStoch.{u}] ≫ q).hom _root_.Prod.swap measurable_swap)
        (PUnit.unit, x) v = q.hom PUnit.unit v := fun x ↦ by
    simp [Kernel.comap_apply, BorelStoch.comp_hom, BorelStoch.counit_hom, Kernel.discard,
      Kernel.comp_deterministic_eq_comap]
  simp_rw [hconst, setLIntegral_const, mul_comm]

/-- On `BorelStoch.of ℝ`, `dirac (BorelStoch.of ℝ)` sends `x : ℝ` to `Measure.dirac ⟨δ_x, _⟩`. -/
theorem dirac_borelStoch_real_apply (x : ℝ) :
    (dirac (BorelStoch.of ℝ)).hom x = Measure.dirac (Measure.dirac x).toProbabilityMeasure := by
  rw [dirac_def, BorelStoch.detLift_hom, Kernel.deterministic_apply]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp [BorelStoch.id_hom, Kernel.id_apply]

/-- On `BorelStoch.of ℝ`, `condDist Δ[BorelStoch.of ℝ] = Δ[BorelStoch.of ℝ] ≫ (𝟙 _ ⊗ₘ dirac _)`. -/
theorem condDist_copy_borelStoch_real :
    condDist (Δ[BorelStoch.of ℝ]) =
      Δ[BorelStoch.of ℝ] ≫ (𝟙 (BorelStoch.of ℝ) ⊗ₘ dirac (BorelStoch.of ℝ)) := by
  symm; refine condDist_unique _ ?_ ?_
  · let R := BorelStoch.of ℝ
    let proj : R ⊗ R ⟶ R := (𝟙 R ⊗ₘ ε[R]) ≫ (ρ_ R).hom
    have : Deterministic proj := (BorelStoch.deterministic_iff_isDeterministic _).mpr (by
      simp only [proj, BorelStoch.comp_hom, BorelStoch.tensorHom_hom, BorelStoch.id_hom,
        BorelStoch.counit_hom, BorelStoch.rightUnitor_hom_hom, BorelStoch.tensorObj_obj,
        Kernel.discard, Kernel.id, Kernel.deterministic_parallelComp_deterministic,
        Kernel.deterministic_comp_deterministic]
      infer_instance)
    have hc : IsConditional (Δ[R]) proj := by
      rw [isConditional_def, marginalFst_copy, condSource_of_deterministic (𝟙 R)]
      ext1; simp only [proj, BorelStoch.comp_hom, BorelStoch.comul_hom, BorelStoch.whiskerRight_hom,
        BorelStoch.tensorHom_hom, BorelStoch.id_hom, BorelStoch.counit_hom,
        BorelStoch.rightUnitor_hom_hom, Kernel.copy, Kernel.discard, Kernel.id,
        Kernel.deterministic_parallelComp_deterministic, Kernel.deterministic_comp_deterministic]
      rfl
    exact hc.isDeterministicGiven_of_deterministic.comp_id_tensor (dirac R)
  · rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, dirac_samp, id_tensorHom_id,
      Category.comp_id]

/-- The fair Bernoulli coin `𝟙_ BorelStoch.{0} ⟶ BorelStoch.of Bool`. -/
noncomputable def fairCoinBorel : 𝟙_ BorelStoch.{0} ⟶ BorelStoch.of Bool :=
  BorelStoch.ofKernel (Kernel.const PUnit.{1} (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩))

/-- Evaluating `fairCoinBorel` on any singleton `{b}` gives probability `1 / 2`. -/
theorem fairCoinBorel_apply (b : Bool) : fairCoinBorel.hom PUnit.unit {b} = 1 / 2 := by
  dsimp [fairCoinBorel]; cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (.singleton false) (by simp) (by simp),
      show unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (1 / 2 : NNReal) from
        NNReal.coe_injective (by simp; norm_num)]; norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (.singleton true) (by simp) (by simp),
      show unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (1 / 2 : NNReal) from
        NNReal.coe_injective (by norm_num)]; norm_num

/-- `fairCoinBorel` is genuinely stochastic (not deterministic) in `BorelStoch.{0}`. -/
theorem not_deterministic_fairCoinBorel : ¬ Deterministic fairCoinBorel := by
  rw [BorelStoch.deterministic_iff_exists_measurable_eq]; rintro ⟨g, hg, h⟩
  have hev := congrArg (fun κ : Kernel PUnit.{1} Bool ↦ κ PUnit.unit {g PUnit.unit}) h
  have hR : Kernel.deterministic g hg PUnit.unit {g PUnit.unit} = 1 := by
    rw [Kernel.deterministic_apply' hg _ (.singleton _)]; simp
  have hL : fairCoinBorel.hom PUnit.unit {g PUnit.unit} = 1 / 2 :=
    fairCoinBorel_apply (g PUnit.unit)
  rw [hL, hR] at hev; norm_num at hev

/-- Two independent fair Bernoulli coins
`𝟙_ BorelStoch.{0} ⟶ BorelStoch.of Bool ⊗ BorelStoch.of Bool`. -/
@[expose] noncomputable def indepCoinsBorel :
    𝟙_ BorelStoch.{0} ⟶ BorelStoch.of Bool ⊗ BorelStoch.of Bool :=
  (λ_ (𝟙_ BorelStoch.{0})).inv ≫ (fairCoinBorel ⊗ₘ fairCoinBorel)

/-- Two independent fair coins in `BorelStoch.{0}` are not deterministic given the first coin. -/
theorem not_isDeterministicGiven_indepCoinsBorel : ¬ IsDeterministicGiven indepCoinsBorel := by
  have hc := isConditional_leftUnitor_inv_tensor fairCoinBorel fairCoinBorel
  change ¬ IsDeterministicGiven ((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (fairCoinBorel ⊗ₘ fairCoinBorel))
  rw [isDeterministicGiven_iff_of_isConditional hc]; intro hd
  have hmf : marginalFst ((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (fairCoinBorel ⊗ₘ fairCoinBorel)) =
      fairCoinBorel := by
    rw [marginalFst_comp_tensorHom, marginalFst_tensorUnit_left, discard_unit, Category.id_comp]
  have hae := (BorelStoch.isGASEq₂_iff_ae_eq _ _ _).mp
    (hmf ▸ (isConditionalDeterministic_iff_isGASEq₂ _ _).mp hd) PUnit.unit
  have hne : fairCoinBorel.hom PUnit.unit {true} ≠ 0 := by
    rw [fairCoinBorel_apply]; norm_num
  let c₀ := ε[BorelStoch.of Bool ⊗ 𝟙_ BorelStoch.{0}] ≫ fairCoinBorel
  have htrue : (c₀ ≫ Δ[BorelStoch.of Bool]).hom (true, PUnit.unit) =
      (@ComonObj.comul _ _ _ (BorelStoch.of Bool ⊗ 𝟙_ BorelStoch.{0})
        (Comon.instComonObjTensorObj _ _) ≫ (c₀ ⊗ₘ c₀)).hom (true, PUnit.unit) := by
    by_contra hfalse
    have hsub : ({true} : Set Bool) ⊆ {b | (c₀ ≫ Δ[BorelStoch.of Bool]).hom (b, PUnit.unit) ≠
        (@ComonObj.comul _ _ _ (BorelStoch.of Bool ⊗ 𝟙_ BorelStoch.{0})
          (Comon.instComonObjTensorObj _ _) ≫ (c₀ ⊗ₘ c₀)).hom (b, PUnit.unit)} := by
      intro b hb h_eq; rw [Set.mem_singleton_iff.mp hb] at h_eq; exact hfalse h_eq
    exact hne (measure_mono_null hsub (ae_iff.mp hae))
  rw [BorelStoch.tensor_comul_eq] at htrue
  have hzo := BorelStoch.isZeroOneMeasure_hom_of_comul c₀ (true, PUnit.unit) htrue
  have hdet : Deterministic fairCoinBorel := by
    rw [BorelStoch.deterministic_iff_isDeterministic]
    change IsDeterministic
      (Kernel.const PUnit.{1} (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩))
    rw [Kernel.isDeterministic_iff_isZeroOneMeasure]; rintro ⟨⟩
    have heq : c₀.hom (true, PUnit.unit) = fairCoinBorel.hom PUnit.unit := by
      simp [c₀, BorelStoch.comp_hom, BorelStoch.counit_hom, Kernel.discard,
        Kernel.comp_deterministic_eq_comap]
    rwa [heq] at hzo
  exact not_deterministic_fairCoinBorel hdet

/-- Strong representability of `BorelStoch.{0}` internalizes the conditional distribution of
`indepCoinsBorel` as `detLift fairCoinBorel`. -/
theorem condDist_indepCoinsBorel :
    condDist indepCoinsBorel =
      (λ_ (𝟙_ BorelStoch.{0})).inv ≫ (fairCoinBorel ⊗ₘ detLift fairCoinBorel) := by
  symm; refine condDist_unique _ ?_ ?_
  · have hc := isConditional_leftUnitor_inv_tensor fairCoinBorel (detLift fairCoinBorel)
    have : Deterministic (@ComonObj.counit _ _ _ (BorelStoch.of Bool ⊗ 𝟙_ BorelStoch.{0})
        (Comon.instComonObjTensorObj _ _)) := by
      rw [Comon.tensorObj_counit, ← CopyDiscardCategory.discard_tensor]
      exact BorelStoch.instDeterministicCounit _
    exact hc.isDeterministicGiven_of_deterministic
  · rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, detLift_samp]; rfl
end Witnesses

end PaperLib.CategoryTheory.MarkovCategory
