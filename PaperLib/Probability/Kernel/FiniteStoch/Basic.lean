module

public import PaperLib.Probability.Kernel.FiniteStoch.MatrixCategory
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import TauCeti.Probability.Kernel.Matrix.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# The Category of Finite Nonempty Sets and Stochastic Matrices

We define `ProbabilityTheory.FinStoch`, the symmetric monoidal copy-discard, Markov, and
copy-discard-uniform (CDU) category of finite nonempty types with decidable equality and
column-stochastic matrices over `ℝ≥0` (rows indexed by target, columns by source, summing to `1`).
We verify that `MarkovCategory FinStoch` and `CDUCategory FinStoch` share the exact same
`CopyDiscardCategory` instance (no diamond), construct the CDU embedding `FinStoch.toMatNNReal`,
bridge to `Matrix.colStochastic`, `ProbabilityTheory.Kernel`, `PMF`, and `IsProbDist`, and prove
unique disintegration, `2`-comb composition, comb disintegration, and unit specializations.

## Main declarations

- `ProbabilityTheory.FinStoch`, `ProbabilityTheory.FinStoch.of`,
  `ProbabilityTheory.FinStoch.Hom`, `ProbabilityTheory.FinStoch.instCategory`: category of finite
  nonempty sets and column-stochastic matrices.
- `ProbabilityTheory.FinStoch.toMatNNReal`,
  `ProbabilityTheory.FinStoch.isStochastic_iff_comp_discard`: faithful embedding into `MatNNReal`
  and discard characterization of stochastic matrices.
- `ProbabilityTheory.FinStoch.endEquivColStochastic`, `ProbabilityTheory.FinStoch.Hom.toKernel`,
  `ProbabilityTheory.FinStoch.ofKernel`, `ProbabilityTheory.FinStoch.equivMarkovKernel`,
  `ProbabilityTheory.FinStoch.stateEquivPMF`, `ProbabilityTheory.FinStoch.stateEquivProbDist`:
  bridges to `Matrix.colStochastic`, `ProbabilityTheory.Kernel`, `PMF`, and `IsProbDist`.
- `ProbabilityTheory.FinStoch.instMonoidalCategory`,
  `ProbabilityTheory.FinStoch.instSymmetricCategory`,
  `ProbabilityTheory.FinStoch.instCopyDiscardCategory`,
  `ProbabilityTheory.FinStoch.instMarkovCategory`, `ProbabilityTheory.FinStoch.instCDUCategory`,
  `ProbabilityTheory.FinStoch.instCDUFunctorToMatNNReal`: categorical probability structures.
- `ProbabilityTheory.FinStoch.FullSupport`, `ProbabilityTheory.FinStoch.marginalFst`,
  `ProbabilityTheory.FinStoch.disintChannel`,
  `ProbabilityTheory.FinStoch.disintegrate_existsUnique`: unique bipartite disintegration.
- `ProbabilityTheory.FinStoch.isTwoComb_iff`, `ProbabilityTheory.FinStoch.combPlug`,
  `ProbabilityTheory.FinStoch.combCompose`,
  `ProbabilityTheory.FinStoch.combCompose_eq_compactClosed`,
  `ProbabilityTheory.FinStoch.combDisintegrate_existsUnique`: `2`-combs, plugging, compact-closed
  composition, comb disintegration, and unit specializations.

## References

* Bart Jacobs, Aleks Kissinger, Fabio Zanasi, *Causal Inference by String Diagram Surgery*,
  arXiv:1811.08338 (2018) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace ProbabilityTheory

open CategoryTheory
open scoped NNReal ENNReal

/-- An object of `FinStoch` is a finite nonempty type equipped with decidable equality. -/
structure FinStoch : Type (u + 1) where
  /-- The underlying object in `MatNNReal`. -/
  toMatNNRealObj : MatNNReal.{u}

namespace FinStoch

/-- Underlying finite nonempty type of an object in `FinStoch`. -/
@[coe] abbrev toType (X : FinStoch.{u}) : Type u := X.toMatNNRealObj.carrier

instance instCoeSort : CoeSort FinStoch.{u} (Type u) where coe := toType

@[instance_reducible] instance instFintype (X : FinStoch.{u}) : Fintype X :=
  X.toMatNNRealObj.fintype

@[instance_reducible] instance instDecidableEq (X : FinStoch.{u}) : DecidableEq X :=
  X.toMatNNRealObj.decidableEq

instance instNonempty (X : FinStoch.{u}) : Nonempty X := X.toMatNNRealObj.nonempty

/-- Construct an object of `FinStoch` from a finite nonempty type with decidable equality. -/
abbrev of (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] : FinStoch.{u} :=
  ⟨MatNNReal.of α⟩

instance : Inhabited FinStoch.{u} := ⟨of PUnit.{u + 1}⟩

/-- A morphism `X ⟶ Y` in `FinStoch` is a nonnegative matrix `Matrix Y X ℝ≥0` whose columns
each sum to `1`. -/
@[ext]
structure Hom (X Y : FinStoch.{u}) : Type u where
  /-- The underlying matrix morphism in `MatNNReal`. -/
  toMat : X.toMatNNRealObj ⟶ Y.toMatNNRealObj
  /-- Every column sums to `1`. -/
  colSum_eq_one : ∀ x : X, ∑ y : Y, toMat.val y x = 1

/-- Entrywise extensionality for morphisms in `FinStoch`. -/
lemma hom_ext {X Y : FinStoch.{u}} {f g : Hom X Y}
    (h : ∀ (y : Y) (x : X), f.toMat.val y x = g.toMat.val y x) : f = g :=
  Hom.ext (MatNNReal.hom_ext h)

/-- Injectivity of the underlying matrix projection `Hom.toMat`. -/
lemma toMat_injective {X Y : FinStoch.{u}} :
    Function.Injective (Hom.toMat : Hom X Y → (X.toMatNNRealObj ⟶ Y.toMatNNRealObj)) :=
  fun _ _ h ↦ Hom.ext h

private lemma comp_colSum {X Y Z : FinStoch.{u}} (f : Hom X Y) (g : Hom Y Z) (x : X) :
    ∑ z : Z, (f.toMat ≫ g.toMat).val z x = 1 := by
  simp only [MatNNReal.comp_val]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, g.colSum_eq_one, one_mul]; exact f.colSum_eq_one x

instance instCategory : Category.{u} FinStoch.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toMatNNRealObj, fun x ↦ by simp⟩
  comp f g := ⟨f.toMat ≫ g.toMat, by exact comp_colSum f g⟩
  id_comp f := toMat_injective (Category.id_comp f.toMat)
  comp_id f := toMat_injective (Category.comp_id f.toMat)
  assoc f g h := toMat_injective (Category.assoc f.toMat g.toMat h.toMat)

@[simp] lemma id_toMat (X : FinStoch.{u}) : (𝟙 X : X ⟶ X).toMat = 𝟙 X.toMatNNRealObj := rfl

@[simp] lemma comp_toMat {X Y Z : FinStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toMat = f.toMat ≫ g.toMat := rfl

/-- Entrywise formula for the identity morphism in `FinStoch`. -/
lemma id_val (X : FinStoch.{u}) (y x : X) :
    (𝟙 X : X ⟶ X).toMat.val y x = if y = x then 1 else 0 := by simp

/-- Entrywise formula for composition of morphisms in `FinStoch`. -/
lemma comp_val {X Y Z : FinStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : Z) (x : X) :
    (f ≫ g).toMat.val z x = ∑ y : Y, g.toMat.val z y * f.toMat.val y x := by simp

/-- The faithful inclusion functor from `FinStoch` into `MatNNReal`. -/
@[expose] def toMatNNReal : FinStoch.{u} ⥤ MatNNReal.{u} where
  obj X := X.toMatNNRealObj
  map f := f.toMat
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma toMatNNReal_obj (X : FinStoch.{u}) : toMatNNReal.obj X = X.toMatNNRealObj := rfl

@[simp] lemma toMatNNReal_map {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    toMatNNReal.map f = f.toMat := rfl

instance instFaithfulToMatNNReal : toMatNNReal.{u}.Faithful where
  map_injective h := toMat_injective h

section DiscardCharacterization

open MonoidalCategory ComonObj

/-- A morphism in `MatNNReal` has all column sums equal to `1` if and only if postcomposing
with the discard morphism equals the source discard morphism. -/
theorem colSum_eq_one_iff_comp_discard {X Y : MatNNReal.{u}} (f : X ⟶ Y) :
    (∀ x : X, ∑ y : Y, f.val y x = 1) ↔ f ≫ ε[Y] = ε[X] := by
  constructor
  · intro h; apply MatNNReal.hom_ext; intro ⟨⟩ x; simpa [MatNNReal.comp_val] using h x
  · intro h x; simpa [MatNNReal.comp_val] using
      congrArg (fun m : X ⟶ 𝟙_ MatNNReal.{u} ↦ m.val PUnit.unit x) h

/-- A morphism in `MatNNReal` between objects of `FinStoch` arises from `FinStoch` if and only
if it commutes with the discard morphisms. -/
theorem isStochastic_iff_comp_discard {X Y : FinStoch.{u}}
    (f : toMatNNReal.obj X ⟶ toMatNNReal.obj Y) :
    (∃ g : X ⟶ Y, toMatNNReal.map g = f) ↔
      f ≫ ε[toMatNNReal.obj Y] = ε[toMatNNReal.obj X] :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ (colSum_eq_one_iff_comp_discard g.toMat).mp g.colSum_eq_one,
    fun h ↦ ⟨⟨f, (colSum_eq_one_iff_comp_discard f).mpr h⟩, rfl⟩⟩

end DiscardCharacterization

section Bridges

open MeasureTheory

/-- Every endomorphism `f : X ⟶ X` in `FinStoch` has column-stochastic underlying matrix. -/
theorem mem_colStochastic {X : FinStoch.{u}} (f : X ⟶ X) :
    f.toMat.val ∈ Matrix.colStochastic ℝ≥0 X :=
  Matrix.mem_colStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, f.colSum_eq_one⟩

/-- Equivalence between endomorphisms `X ⟶ X` in `FinStoch` and column-stochastic matrices
`Matrix.colStochastic ℝ≥0 X`. -/
@[expose] def endEquivColStochastic (X : FinStoch.{u}) :
    (X ⟶ X) ≃ Matrix.colStochastic ℝ≥0 X where
  toFun f := ⟨f.toMat.val, mem_colStochastic f⟩
  invFun M := ⟨⟨M.val⟩, Matrix.sum_col_of_mem_colStochastic M.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma endEquivColStochastic_apply (X : FinStoch.{u}) (f : X ⟶ X) :
    (endEquivColStochastic X f).val = f.toMat.val := rfl

@[simp] lemma endEquivColStochastic_symm_toMat (X : FinStoch.{u})
    (M : Matrix.colStochastic ℝ≥0 X) : ((endEquivColStochastic X).symm M).toMat.val = M.val := rfl

lemma endEquivColStochastic_id (X : FinStoch.{u}) : endEquivColStochastic X (𝟙 X) = 1 := rfl

lemma endEquivColStochastic_comp {X : FinStoch.{u}} (f g : X ⟶ X) :
    (endEquivColStochastic X (f ≫ g)).val =
      (endEquivColStochastic X g * endEquivColStochastic X f).val := rfl

section KernelBridge

/-- Discrete measurable space on objects of `FinStoch`. -/
local instance instDiscreteMeasurableFinStoch (X : FinStoch.{u}) : MeasurableSpace X := ⊤

/-- Discrete measurable space instance on objects of `FinStoch`. -/
local instance instDiscreteMeasurableSpaceFinStoch (X : FinStoch.{u}) :
    DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩

/-- The Markov kernel associated to a morphism `f : X ⟶ Y` in `FinStoch`, equipping `X` and `Y`
with the discrete measurable space `⊤`. -/
noncomputable def Hom.toKernel {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    @ProbabilityTheory.Kernel X Y ⊤ ⊤ :=
  ProbabilityTheory.Kernel.ofPMF fun x : X ↦
    PMF.ofFintype (fun y : Y ↦ (f.toMat.val y x : ℝ≥0∞)) (by norm_cast; exact f.colSum_eq_one x)

instance instIsMarkovKernel_toKernel {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    @IsMarkovKernel X Y ⊤ ⊤ f.toKernel :=
  inferInstanceAs (IsMarkovKernel (ProbabilityTheory.Kernel.ofPMF _))

@[simp] lemma Hom.toKernel_apply_singleton {X Y : FinStoch.{u}} (f : X ⟶ Y) (x : X) (y : Y) :
    f.toKernel x {y} = (f.toMat.val y x : ℝ≥0∞) := by
  simp [Hom.toKernel, PMF.ofFintype_apply]

/-- Recovering the matrix entry `f.toMat.val y x` from the singleton mass of `f.toKernel`. -/
lemma toMat_val_eq_toKernel {X Y : FinStoch.{u}} (f : X ⟶ Y) (y : Y) (x : X) :
    f.toMat.val y x = (f.toKernel x {y}).toNNReal := by simp

@[simp] lemma toKernel_id (X : FinStoch.{u}) :
    (𝟙 X : X ⟶ X).toKernel = @ProbabilityTheory.Kernel.id X ⊤ := by
  apply (ProbabilityTheory.Kernel.toMatrix_inj _ _).mp
  rw [ProbabilityTheory.Kernel.toMatrix_id]; funext x y
  simp [ProbabilityTheory.Kernel.toMatrix_apply, Matrix.one_apply, eq_comm]

@[simp] lemma toKernel_comp {X Y Z : FinStoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toKernel = g.toKernel ∘ₖ f.toKernel := by
  apply (ProbabilityTheory.Kernel.toMatrix_inj _ _).mp
  rw [ProbabilityTheory.Kernel.toMatrix_comp]; funext x z
  simp only [Matrix.mul_apply, ProbabilityTheory.Kernel.toMatrix_apply,
    Hom.toKernel_apply_singleton, ENNReal.toNNReal_coe, comp_val]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- The `FinStoch` morphism induced by a discrete Markov kernel `κ : @Kernel X Y ⊤ ⊤`. -/
noncomputable def ofKernel {X Y : FinStoch.{u}}
    (κ : @ProbabilityTheory.Kernel X Y ⊤ ⊤) [@IsMarkovKernel X Y ⊤ ⊤ κ] : X ⟶ Y where
  toMat := ⟨Matrix.of fun y x ↦ κ.toMatrix x y⟩
  colSum_eq_one x := by
    apply ENNReal.coe_injective
    simp only [Matrix.of_apply, ENNReal.ofNNReal_finsetSum, ENNReal.coe_one]
    simp_rw [ProbabilityTheory.Kernel.coe_toMatrix_apply]; simp

@[simp] lemma ofKernel_toMat_val {X Y : FinStoch.{u}} (κ : @ProbabilityTheory.Kernel X Y ⊤ ⊤)
    [@IsMarkovKernel X Y ⊤ ⊤ κ] (y : Y) (x : X) :
    (ofKernel κ).toMat.val y x = (κ x {y}).toNNReal := by
  simp [ofKernel, ProbabilityTheory.Kernel.toMatrix_apply]

@[simp] lemma ofKernel_toKernel {X Y : FinStoch.{u}} (f : X ⟶ Y) : ofKernel f.toKernel = f := by
  apply hom_ext; intro y x; simp

@[simp] lemma toKernel_ofKernel {X Y : FinStoch.{u}} (κ : @ProbabilityTheory.Kernel X Y ⊤ ⊤)
    [@IsMarkovKernel X Y ⊤ ⊤ κ] : (ofKernel κ).toKernel = κ := by
  apply (ProbabilityTheory.Kernel.toMatrix_inj _ _).mp; funext x y
  simp [ProbabilityTheory.Kernel.toMatrix_apply]

/-- Equivalence between `FinStoch` morphisms `X ⟶ Y` and discrete Markov kernels `X → Y`. -/
noncomputable def equivMarkovKernel (X Y : FinStoch.{u}) :
    (X ⟶ Y) ≃ {κ : @ProbabilityTheory.Kernel X Y ⊤ ⊤ // @IsMarkovKernel X Y ⊤ ⊤ κ} where
  toFun f := ⟨f.toKernel, inferInstance⟩
  invFun κ := @ofKernel X Y κ.val κ.property
  left_inv := ofKernel_toKernel
  right_inv κ := Subtype.ext (@toKernel_ofKernel X Y κ.val κ.property)

@[simp] lemma equivMarkovKernel_apply {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    (equivMarkovKernel X Y f).val = f.toKernel := by simp [equivMarkovKernel]

@[simp] lemma equivMarkovKernel_symm_apply {X Y : FinStoch.{u}}
    (κ : {κ : @ProbabilityTheory.Kernel X Y ⊤ ⊤ // @IsMarkovKernel X Y ⊤ ⊤ κ}) :
    (equivMarkovKernel X Y).symm κ = @ofKernel X Y κ.val κ.property := by simp [equivMarkovKernel]

end KernelBridge

end Bridges

section MonoidalAndCDU

open MonoidalCategory BraidedCategory CopyDiscardCategory

/-- Permutation morphism in `FinStoch` induced by an equivalence `X ≃ Y`. -/
@[expose] def ofEquiv {X Y : FinStoch.{u}} (e : X ≃ Y) : X ⟶ Y where
  toMat := MatNNReal.ofEquiv e
  colSum_eq_one x := by simp

@[simp] lemma ofEquiv_toMat {X Y : FinStoch.{u}} (e : X ≃ Y) :
    (ofEquiv e).toMat = MatNNReal.ofEquiv e := rfl

/-- Isomorphism in `FinStoch` induced by an equivalence `X ≃ Y`. -/
@[expose] def isoOfEquiv {X Y : FinStoch.{u}} (e : X ≃ Y) : X ≅ Y where
  hom := ofEquiv e
  inv := ofEquiv e.symm
  hom_inv_id := toMat_injective (by simp)
  inv_hom_id := toMat_injective (by simp)

@[simp] lemma isoOfEquiv_hom_toMat {X Y : FinStoch.{u}} (e : X ≃ Y) :
    (isoOfEquiv e).hom.toMat = MatNNReal.ofEquiv e := rfl

@[simp] lemma isoOfEquiv_inv_toMat {X Y : FinStoch.{u}} (e : X ≃ Y) :
    (isoOfEquiv e).inv.toMat = MatNNReal.ofEquiv e.symm := rfl

private lemma tensorHom_colSum {X₁ Y₁ X₂ Y₂ : FinStoch.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : ↥(X₁.toMatNNRealObj ⊗ X₂.toMatNNRealObj)) :
    ∑ q : ↥(Y₁.toMatNNRealObj ⊗ Y₂.toMatNNRealObj), (f.toMat ⊗ₘ g.toMat).val q p = 1 := by
  rw [MatNNReal.sum_tensor]
  simp only [MatNNReal.tensorHom_val, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [f.colSum_eq_one p.1, g.colSum_eq_one p.2, mul_one]

private lemma whiskerLeft_colSum (X : FinStoch.{u}) {Y₁ Y₂ : FinStoch.{u}} (g : Y₁ ⟶ Y₂)
    (p : ↥(X.toMatNNRealObj ⊗ Y₁.toMatNNRealObj)) :
    ∑ q : ↥(X.toMatNNRealObj ⊗ Y₂.toMatNNRealObj),
      (X.toMatNNRealObj ◁ g.toMat).val q p = 1 := by
  rw [MatNNReal.sum_tensor]; simp [MatNNReal.whiskerLeft_val, g.colSum_eq_one]

private lemma whiskerRight_colSum {X₁ X₂ : FinStoch.{u}} (f : X₁ ⟶ X₂) (Y : FinStoch.{u})
    (p : ↥(X₁.toMatNNRealObj ⊗ Y.toMatNNRealObj)) :
    ∑ q : ↥(X₂.toMatNNRealObj ⊗ Y.toMatNNRealObj),
      (f.toMat ▷ Y.toMatNNRealObj).val q p = 1 := by
  rw [MatNNReal.sum_tensor]; simp [MatNNReal.whiskerRight_val, f.colSum_eq_one]

@[instance_reducible]
instance instMonoidalCategoryStruct : MonoidalCategoryStruct FinStoch.{u} where
  tensorObj X Y := ⟨X.toMatNNRealObj ⊗ Y.toMatNNRealObj⟩
  tensorUnit := ⟨𝟙_ MatNNReal.{u}⟩
  tensorHom f g := ⟨f.toMat ⊗ₘ g.toMat, by exact tensorHom_colSum f g⟩
  whiskerLeft X {_ _} g := ⟨X.toMatNNRealObj ◁ g.toMat, by exact whiskerLeft_colSum X g⟩
  whiskerRight {_ _} f Y := ⟨f.toMat ▷ Y.toMatNNRealObj, by exact whiskerRight_colSum f Y⟩
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X Y Z)
  leftUnitor X := isoOfEquiv (Equiv.punitProd X)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X)

instance instUniqueUnit : Unique (𝟙_ FinStoch.{u}) := inferInstanceAs (Unique PUnit.{u + 1})

@[simp] lemma tensorObj_toMat (X Y : FinStoch.{u}) :
    (X ⊗ Y).toMatNNRealObj = X.toMatNNRealObj ⊗ Y.toMatNNRealObj := rfl

@[simp] lemma tensorUnit_toMat : (𝟙_ FinStoch.{u}).toMatNNRealObj = 𝟙_ MatNNReal.{u} := rfl

@[simp] lemma tensorHom_toMat {X₁ Y₁ X₂ Y₂ : FinStoch.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toMat = f.toMat ⊗ₘ g.toMat := rfl

@[simp] lemma whiskerLeft_toMat (X : FinStoch.{u}) {Y₁ Y₂ : FinStoch.{u}} (g : Y₁ ⟶ Y₂) :
    (X ◁ g).toMat = X.toMatNNRealObj ◁ g.toMat := rfl

@[simp] lemma whiskerRight_toMat {X₁ X₂ : FinStoch.{u}} (f : X₁ ⟶ X₂) (Y : FinStoch.{u}) :
    (f ▷ Y).toMat = f.toMat ▷ Y.toMatNNRealObj := rfl

@[simp] lemma associator_hom_toMat (X Y Z : FinStoch.{u}) :
    (α_ X Y Z).hom.toMat = (α_ X.toMatNNRealObj Y.toMatNNRealObj Z.toMatNNRealObj).hom := rfl

@[simp] lemma associator_inv_toMat (X Y Z : FinStoch.{u}) :
    (α_ X Y Z).inv.toMat = (α_ X.toMatNNRealObj Y.toMatNNRealObj Z.toMatNNRealObj).inv := rfl

@[simp] lemma leftUnitor_hom_toMat (X : FinStoch.{u}) :
    (λ_ X).hom.toMat = (λ_ X.toMatNNRealObj).hom := rfl

@[simp] lemma leftUnitor_inv_toMat (X : FinStoch.{u}) :
    (λ_ X).inv.toMat = (λ_ X.toMatNNRealObj).inv := rfl

@[simp] lemma rightUnitor_hom_toMat (X : FinStoch.{u}) :
    (ρ_ X).hom.toMat = (ρ_ X.toMatNNRealObj).hom := rfl

@[simp] lemma rightUnitor_inv_toMat (X : FinStoch.{u}) :
    (ρ_ X).inv.toMat = (ρ_ X.toMatNNRealObj).inv := rfl

@[instance_reducible]
instance instMonoidalCategory : MonoidalCategory FinStoch.{u} :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ toMat_injective (by simp))
    (id_tensorHom := fun _ _ _ _ ↦ rfl) (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ toMat_injective
      (MonoidalCategory.tensorHom_comp_tensorHom f₁.toMat f₂.toMat g₁.toMat g₂.toMat))
    (associator_naturality := fun f₁ f₂ f₃ ↦
      toMat_injective (MonoidalCategory.associator_naturality f₁.toMat f₂.toMat f₃.toMat))
    (leftUnitor_naturality := fun f ↦
      toMat_injective (MonoidalCategory.leftUnitor_naturality f.toMat))
    (rightUnitor_naturality := fun f ↦
      toMat_injective (MonoidalCategory.rightUnitor_naturality f.toMat))
    (pentagon := fun W X Y Z ↦ toMat_injective (MonoidalCategory.pentagon
      W.toMatNNRealObj X.toMatNNRealObj Y.toMatNNRealObj Z.toMatNNRealObj))
    (triangle := fun X Y ↦
      toMat_injective (MonoidalCategory.triangle X.toMatNNRealObj Y.toMatNNRealObj))

@[instance_reducible]
instance instBraidedCategory : BraidedCategory FinStoch.{u} where
  braiding X Y := isoOfEquiv (Equiv.prodComm X Y)
  braiding_naturality_right X {_ _} f :=
    toMat_injective (BraidedCategory.braiding_naturality_right X.toMatNNRealObj f.toMat)
  braiding_naturality_left {_ _} f Z :=
    toMat_injective (BraidedCategory.braiding_naturality_left f.toMat Z.toMatNNRealObj)
  hexagon_forward X Y Z := toMat_injective (BraidedCategory.hexagon_forward
    X.toMatNNRealObj Y.toMatNNRealObj Z.toMatNNRealObj)
  hexagon_reverse X Y Z := toMat_injective (BraidedCategory.hexagon_reverse
    X.toMatNNRealObj Y.toMatNNRealObj Z.toMatNNRealObj)

@[simp] lemma braiding_hom_toMat (X Y : FinStoch.{u}) :
    (β_ X Y).hom.toMat = (β_ X.toMatNNRealObj Y.toMatNNRealObj).hom := rfl

@[simp] lemma braiding_inv_toMat (X Y : FinStoch.{u}) :
    (β_ X Y).inv.toMat = (β_ X.toMatNNRealObj Y.toMatNNRealObj).inv := rfl

@[instance_reducible]
instance instSymmetricCategory : SymmetricCategory FinStoch.{u} where
  symmetry X Y :=
    toMat_injective (SymmetricCategory.symmetry X.toMatNNRealObj Y.toMatNNRealObj)

/-- The copy (diagonal) morphism `X ⟶ X ⊗ X` in `FinStoch`. -/
@[expose] def copyMap (X : FinStoch.{u}) : X ⟶ X ⊗ X where
  toMat := MatNNReal.copyMap X.toMatNNRealObj
  colSum_eq_one x := by
    change ∑ p : ↥(X.toMatNNRealObj ⊗ X.toMatNNRealObj),
      (MatNNReal.copyMap X.toMatNNRealObj).val p x = 1
    rw [MatNNReal.sum_tensor, Fintype.sum_eq_single x (fun x₁ hx ↦ by simp [Ne.symm hx])]; simp

/-- The discard (counit) morphism `X ⟶ 𝟙_ FinStoch` in `FinStoch`. -/
@[expose] def discardMap (X : FinStoch.{u}) : X ⟶ 𝟙_ FinStoch.{u} where
  toMat := MatNNReal.discardMap X.toMatNNRealObj
  colSum_eq_one x := by
    change ∑ u : ↥(𝟙_ MatNNReal.{u}), (MatNNReal.discardMap X.toMatNNRealObj).val u x = 1
    rw [MatNNReal.sum_punit]; simp

/-- The uniform state `𝟙_ FinStoch ⟶ X` in `FinStoch`. -/
@[expose] noncomputable def uniformMap (X : FinStoch.{u}) : 𝟙_ FinStoch.{u} ⟶ X where
  toMat := MatNNReal.uniformMap X.toMatNNRealObj
  colSum_eq_one _ := by
    simp only [MatNNReal.uniformMap_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

@[instance_reducible]
instance instCopyDiscardCategory : CopyDiscardCategory FinStoch.{u} :=
  let comon (X : FinStoch.{u}) : ComonObj X :=
    { counit := discardMap X, comul := copyMap X
      counit_comul := toMat_injective <| by
        have h := ComonObj.counit_comul X.toMatNNRealObj
        rwa [MatNNReal.comul_eq_copyMap, MatNNReal.counit_eq_discardMap] at h
      comul_counit := toMat_injective <| by
        have h := ComonObj.comul_counit X.toMatNNRealObj
        rwa [MatNNReal.comul_eq_copyMap, MatNNReal.counit_eq_discardMap] at h
      comul_assoc := toMat_injective <| by
        have h := ComonObj.comul_assoc X.toMatNNRealObj
        rwa [MatNNReal.comul_eq_copyMap] at h }
  { comonObj := comon
    isCommComonObj := fun X ↦
      let _ : ComonObj X := comon X
      { comul_comm := toMat_injective <| by
          have h := IsCommComonObj.comul_comm X.toMatNNRealObj
          rwa [MatNNReal.comul_eq_copyMap] at h }
    copy_tensor := fun X Y ↦ toMat_injective <| by
      have h := CopyDiscardCategory.copy_tensor X.toMatNNRealObj Y.toMatNNRealObj
      rwa [MatNNReal.comul_eq_copyMap] at h
    discard_tensor := fun X Y ↦ toMat_injective <| by
      have h := CopyDiscardCategory.discard_tensor X.toMatNNRealObj Y.toMatNNRealObj
      rwa [MatNNReal.counit_eq_discardMap] at h
    copy_unit := toMat_injective <| by
      have h := CopyDiscardCategory.copy_unit (C := MatNNReal.{u})
      rwa [MatNNReal.comul_eq_copyMap] at h
    discard_unit := toMat_injective <| by
      have h := CopyDiscardCategory.discard_unit (C := MatNNReal.{u})
      rwa [MatNNReal.counit_eq_discardMap] at h }

open ComonObj in
@[instance_reducible]
instance instMarkovCategory : MarkovCategory FinStoch.{u} where
  toCopyDiscardCategory := instCopyDiscardCategory
  discard_natural f :=
    toMat_injective ((colSum_eq_one_iff_comp_discard f.toMat).mp f.colSum_eq_one)

@[instance_reducible]
noncomputable instance instCDUCategory : CDUCategory FinStoch.{u} where
  toCopyDiscardCategory := instCopyDiscardCategory
  uniform := uniformMap
  uniform_discard X := toMat_injective <| by
    have h := CDUCategory.uniform_discard X.toMatNNRealObj
    rwa [MatNNReal.uniform_eq_uniformMap, MatNNReal.counit_eq_discardMap] at h
  uniform_unit := toMat_injective <| by
    have h := CDUCategory.uniform_unit (C := MatNNReal.{u})
    rwa [MatNNReal.uniform_eq_uniformMap] at h
  uniform_tensor X Y := toMat_injective <| by
    have h := CDUCategory.uniform_tensor X.toMatNNRealObj Y.toMatNNRealObj
    rwa [MatNNReal.uniform_eq_uniformMap] at h

/-- The `MarkovCategory` and `CDUCategory` instances on `FinStoch` share the exact same
`CopyDiscardCategory` instance (zero diamond). -/
lemma toCopyDiscardCategory_eq :
    (instMarkovCategory.{u}).toCopyDiscardCategory =
      (instCDUCategory.{u}).toCopyDiscardCategory := rfl

open ComonObj in
@[simp] lemma comul_toMat (X : FinStoch.{u}) :
    (Δ[X] : X ⟶ X ⊗ X).toMat = Δ[X.toMatNNRealObj] := rfl

open ComonObj in
@[simp] lemma counit_toMat (X : FinStoch.{u}) :
    (ε[X] : X ⟶ 𝟙_ FinStoch.{u}).toMat = ε[X.toMatNNRealObj] := rfl

@[simp] lemma uniform_toMat (X : FinStoch.{u}) :
    (CDUCategory.uniform X : 𝟙_ FinStoch.{u} ⟶ X).toMat =
      CDUCategory.uniform X.toMatNNRealObj := rfl

instance instMonoidalToMatNNReal : toMatNNReal.{u}.Monoidal where
  ε := 𝟙 (𝟙_ MatNNReal.{u}); η := 𝟙 (𝟙_ MatNNReal.{u}); μ _ _ := 𝟙 _; δ _ _ := 𝟙 _

@[simp] lemma toMatNNReal_ε : Functor.LaxMonoidal.ε toMatNNReal.{u} = 𝟙 _ := rfl

@[simp] lemma toMatNNReal_η : Functor.OplaxMonoidal.η toMatNNReal.{u} = 𝟙 _ := rfl

@[simp] lemma toMatNNReal_μ (X Y : FinStoch.{u}) :
    Functor.LaxMonoidal.μ toMatNNReal.{u} X Y = 𝟙 _ := rfl

@[simp] lemma toMatNNReal_δ (X Y : FinStoch.{u}) :
    Functor.OplaxMonoidal.δ toMatNNReal.{u} X Y = 𝟙 _ := rfl

instance instBraidedToMatNNReal : toMatNNReal.{u}.Braided where braided _ _ := by simp

instance instCDUFunctorToMatNNReal : CDUFunctor toMatNNReal.{u} where
  preserves_comul _ := Category.comp_id _
  preserves_counit _ := Category.comp_id _
  preserves_uniform _ := Category.id_comp _

/-- Equivalence between states `𝟙_ FinStoch ⟶ X` and probability mass functions `PMF X`. -/
noncomputable def stateEquivPMF (X : FinStoch.{u}) : (𝟙_ FinStoch.{u} ⟶ X) ≃ PMF X where
  toFun ω := PMF.ofFintype (fun x : X ↦ (ω.toMat.val x PUnit.unit : ℝ≥0∞))
    (by norm_cast; exact ω.colSum_eq_one PUnit.unit)
  invFun p :=
    { toMat := ⟨Matrix.of fun x _ ↦ (p x).toNNReal⟩
      colSum_eq_one := fun _ ↦ by
        apply ENNReal.coe_injective
        simp only [Matrix.of_apply, ENNReal.ofNNReal_finsetSum, ENNReal.coe_one]
        simp_rw [fun x : X ↦ ENNReal.coe_toNNReal (p.apply_ne_top x)]
        simpa [tsum_fintype] using p.tsum_coe }
  left_inv ω := by apply hom_ext; intro x ⟨⟩; simp [PMF.ofFintype_apply]
  right_inv p := by ext x; simp [PMF.ofFintype_apply, ENNReal.coe_toNNReal (p.apply_ne_top x)]

@[simp] lemma stateEquivPMF_apply (X : FinStoch.{u}) (ω : 𝟙_ FinStoch.{u} ⟶ X) (x : X) :
    stateEquivPMF X ω x = (ω.toMat.val x PUnit.unit : ℝ≥0∞) := by
  simp [stateEquivPMF, PMF.ofFintype_apply]

@[simp] lemma stateEquivPMF_symm_val (X : FinStoch.{u}) (p : PMF X) (x : X)
    (u : ↥(𝟙_ FinStoch.{u})) :
    ((stateEquivPMF X).symm p).toMat.val x u = (p x).toNNReal := by
  simp [stateEquivPMF]

/-- Equivalence between states `𝟙_ FinStoch ⟶ X` and real-valued finite probability
distributions `{p : X → ℝ // IsProbDist p}`. -/
noncomputable def stateEquivProbDist (X : FinStoch.{u}) :
    (𝟙_ FinStoch.{u} ⟶ X) ≃ {p : X → ℝ // IsProbDist p} :=
  (stateEquivPMF X).trans (probDistEquivPMF X).symm

@[simp] lemma stateEquivProbDist_apply (X : FinStoch.{u}) (ω : 𝟙_ FinStoch.{u} ⟶ X) (x : X) :
    (stateEquivProbDist X ω).val x = (ω.toMat.val x PUnit.unit : ℝ) := by
  simp [stateEquivProbDist, PMF.toProbDist_apply]

end MonoidalAndCDU

section Disintegration

open MonoidalCategory CopyDiscardCategory ComonObj

private lemma sum_ne_zero_of_pos {α : Type*} [Fintype α] (f : α → ℝ≥0)
    (a : α) (ha : 0 < f a) : ∑ x : α, f x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le ha (Finset.single_le_sum (fun x _ ↦ (zero_le : 0 ≤ f x))
    (Finset.mem_univ a)))

/-- A morphism `f : X ⟶ Y` in `FinStoch` has *full support* if every entry `f.toMat.val y x` is
nonzero. -/
@[expose] def FullSupport {X Y : FinStoch.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (y : Y) (x : X), f.toMat.val y x ≠ 0

/-- Unfolding formula for `FinStoch.FullSupport`. -/
lemma fullSupport_def {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    FullSupport f = ∀ (y : Y) (x : X), f.toMat.val y x ≠ 0 := rfl

/-- Characterization of `FinStoch.FullSupport`. -/
@[simp, grind =] lemma fullSupport_iff {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    FullSupport f ↔ ∀ (y : Y) (x : X), f.toMat.val y x ≠ 0 := Iff.rfl

/-- Positivity characterization of `FinStoch.FullSupport`. -/
lemma fullSupport_pos_iff {X Y : FinStoch.{u}} (f : X ⟶ Y) :
    FullSupport f ↔ ∀ (y : Y) (x : X), 0 < f.toMat.val y x := by simp [pos_iff_ne_zero]

lemma FullSupport.ne_zero {X Y : FinStoch.{u}} {f : X ⟶ Y} (hf : FullSupport f)
    (y : Y) (x : X) : f.toMat.val y x ≠ 0 := hf y x

lemma FullSupport.pos {X Y : FinStoch.{u}} {f : X ⟶ Y} (hf : FullSupport f)
    (y : Y) (x : X) : 0 < f.toMat.val y x := (fullSupport_pos_iff f).mp hf y x

/-- The uniform state on any object of `FinStoch` has full support. -/
theorem fullSupport_uniform (X : FinStoch.{u}) : FullSupport (CDUCategory.uniform X) := by
  intro x _
  simp only [uniform_toMat, MatNNReal.uniform_val, ne_eq, inv_eq_zero, Nat.cast_eq_zero]
  exact Fintype.card_ne_zero

/-- The tensor product of two full-support morphisms has full support. -/
theorem fullSupport_tensor {X₁ Y₁ X₂ Y₂ : FinStoch.{u}} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : FullSupport f) (hg : FullSupport g) : FullSupport (f ⊗ₘ g) := by
  intro q p
  simp only [tensorHom_toMat, MatNNReal.tensorHom_val, ne_eq, mul_eq_zero, not_or]
  exact ⟨hf q.1 p.1, hg q.2 p.2⟩

/-- The composition of two full-support morphisms has full support. -/
theorem fullSupport_comp {X Y Z : FinStoch.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : FullSupport f) (hg : FullSupport g) : FullSupport (f ≫ g) := by
  intro z x; rw [comp_val]
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  exact sum_ne_zero_of_pos _ y₀ (mul_pos (hg.pos z y₀) (hf.pos y₀ x))

/-- The first marginal of a bipartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B`. -/
@[expose] def marginalFst {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) :
    𝟙_ FinStoch.{u} ⟶ A :=
  ω ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom

lemma marginalFst_def {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) :
    marginalFst ω = ω ≫ (𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom := rfl

@[simp] lemma marginalFst_val {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) (a : A)
    (u : ↥(𝟙_ FinStoch.{u})) :
    (marginalFst ω).toMat.val a u = ∑ b : B, ω.toMat.val (a, b) u := by
  rw [marginalFst, comp_toMat, MatNNReal.comp_val]
  change ∑ p : ↥(A.toMatNNRealObj ⊗ B.toMatNNRealObj),
    ((𝟙 A.toMatNNRealObj ⊗ₘ ε[B.toMatNNRealObj]) ≫
      (ρ_ A.toMatNNRealObj).hom).val a p * ω.toMat.val p u = _
  simp only [MatNNReal.comp_val, MatNNReal.sum_tensor, MatNNReal.sum_punit,
    MatNNReal.rightUnitor_hom_val, MatNNReal.tensorHom_val, MatNNReal.id_val,
    MatNNReal.counit_val, mul_one]
  simp [ite_mul]

/-- The second marginal of a bipartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B`. -/
@[expose] def marginalSnd {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) :
    𝟙_ FinStoch.{u} ⟶ B :=
  ω ≫ (ε[A] ⊗ₘ 𝟙 B) ≫ (λ_ B).hom

lemma marginalSnd_def {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) :
    marginalSnd ω = ω ≫ (ε[A] ⊗ₘ 𝟙 B) ≫ (λ_ B).hom := rfl

@[simp] lemma marginalSnd_val {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B) (b : B)
    (u : ↥(𝟙_ FinStoch.{u})) :
    (marginalSnd ω).toMat.val b u = ∑ a : A, ω.toMat.val (a, b) u := by
  rw [marginalSnd, comp_toMat, MatNNReal.comp_val]
  change ∑ p : ↥(A.toMatNNRealObj ⊗ B.toMatNNRealObj),
    ((ε[A.toMatNNRealObj] ⊗ₘ 𝟙 B.toMatNNRealObj) ≫
      (λ_ B.toMatNNRealObj).hom).val b p * ω.toMat.val p u = _
  simp only [MatNNReal.comp_val, MatNNReal.sum_tensor, MatNNReal.sum_punit,
    MatNNReal.leftUnitor_hom_val, MatNNReal.tensorHom_val, MatNNReal.id_val,
    MatNNReal.counit_val, one_mul]
  simp [ite_mul]

/-- The first marginal of a full-support bipartite state has full support. -/
theorem marginalFst_fullSupport {A B : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B}
    (hω : FullSupport ω) : FullSupport (marginalFst ω) := by
  intro a u; rw [marginalFst_val]
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  exact sum_ne_zero_of_pos _ b₀ (hω.pos (a, b₀) u)

/-- The second marginal of a full-support bipartite state has full support. -/
theorem marginalSnd_fullSupport {A B : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B}
    (hω : FullSupport ω) : FullSupport (marginalSnd ω) := by
  intro b u; rw [marginalSnd_val]
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  exact sum_ne_zero_of_pos _ a₀ (hω.pos (a₀, b) u)

/-- The canonical conditional channel `A ⟶ B` obtained by disintegrating a full-support state
`ω : 𝟙_ FinStoch ⟶ A ⊗ B`. -/
noncomputable def disintChannel {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FullSupport ω) : A ⟶ B where
  toMat := ⟨Matrix.of fun b a ↦ ω.toMat.val (a, b) PUnit.unit /
    (marginalFst ω).toMat.val a PUnit.unit⟩
  colSum_eq_one a := by
    simp only [Matrix.of_apply, ← Finset.sum_div, ← marginalFst_val]
    exact div_self (marginalFst_fullSupport hω a PUnit.unit)

lemma disintChannel_val {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FullSupport ω) (b : B) (a : A) :
    (disintChannel ω hω).toMat.val b a =
      ω.toMat.val (a, b) PUnit.unit / (marginalFst ω).toMat.val a PUnit.unit := by
  simp [disintChannel]

/-- The disintegration channel of a full-support bipartite state has full support. -/
theorem disintChannel_fullSupport {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FullSupport ω) : FullSupport (disintChannel ω hω) := by
  intro b a; rw [disintChannel_val]
  exact div_ne_zero (hω (a, b) PUnit.unit) (marginalFst_fullSupport hω a PUnit.unit)

private lemma state_copy_tensor_val {A B : FinStoch.{u}} (q : 𝟙_ FinStoch.{u} ⟶ A) (c : A ⟶ B)
    (a : A) (b : B) (u : ↥(𝟙_ FinStoch.{u})) :
    (q ≫ Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) u = q.toMat.val a u * c.toMat.val b a := by
  have hc : ∀ a' : A, (Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) a' =
      if a' = a then c.toMat.val b a else 0 := by
    intro a'
    rw [comp_toMat, comul_toMat, tensorHom_toMat, id_toMat, MatNNReal.comp_val]
    change ∑ p : ↥(A.toMatNNRealObj ⊗ A.toMatNNRealObj),
      (𝟙 A.toMatNNRealObj ⊗ₘ c.toMat).val (a, b) p * Δ[A.toMatNNRealObj].val p a' = _
    rw [MatNNReal.sum_tensor]
    simp [ite_and, mul_ite, eq_comm]
    by_cases h : a = a' <;> simp [h]
  rw [comp_toMat, MatNNReal.comp_val]
  have hsum : ∀ a' : A.toMatNNRealObj, (Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) a' *
      q.toMat.val a' u = (if a' = a then c.toMat.val b a else 0) * q.toMat.val a' u :=
    fun a' ↦ congrArg (· * q.toMat.val a' u) (hc a')
  simp_rw [hsum]
  simp [mul_comm]

/-- Explicit disintegration identity for a full-support bipartite state. -/
theorem disintegrate_eq {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FullSupport ω) :
    ω = marginalFst ω ≫ Δ[A] ≫ (𝟙 A ⊗ₘ disintChannel ω hω) := by
  apply hom_ext; intro ⟨a, b⟩ u
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  rw [state_copy_tensor_val, disintChannel_val,
    mul_div_cancel₀ _ (marginalFst_fullSupport hω a PUnit.unit)]

/-- Uniqueness of bipartite disintegration components for a full-support state. -/
theorem disintegrate_unique {A B : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B}
    (hω : FullSupport ω) {q : 𝟙_ FinStoch.{u} ⟶ A} {c : A ⟶ B}
    (hqc : ω = q ≫ Δ[A] ≫ (𝟙 A ⊗ₘ c)) :
    q = marginalFst ω ∧ c = disintChannel ω hω := by
  have hq : q = marginalFst ω := by
    apply hom_ext; intro a u; rw [marginalFst_val]
    have hsum : ∑ b : B, ω.toMat.val (a, b) u = ∑ b : B, q.toMat.val a u * c.toMat.val b a :=
      Finset.sum_congr rfl fun b _ ↦ by rw [hqc, state_copy_tensor_val]
    rw [hsum, ← Finset.mul_sum, c.colSum_eq_one a, mul_one]
  refine ⟨hq, ?_⟩
  subst hq
  apply hom_ext; intro b a; rw [disintChannel_val]
  have heq : (marginalFst ω).toMat.val a PUnit.unit * c.toMat.val b a =
      ω.toMat.val (a, b) PUnit.unit := by
    rw [← state_copy_tensor_val (marginalFst ω) c a b PUnit.unit, ← hqc]
  exact (eq_div_iff (marginalFst_fullSupport hω a PUnit.unit)).mpr
    (by simpa [mul_comm] using heq)

/-- Every full-support bipartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B` admits a unique
disintegration `ω = p ≫ Δ[A] ≫ (𝟙 A ⊗ₘ c)`, with `p = marginalFst ω` and
`c = disintChannel ω hω`. -/
theorem disintegrate_existsUnique {A B : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B)
    (hω : FullSupport ω) :
    ∃! p : (𝟙_ FinStoch.{u} ⟶ A) × (A ⟶ B), ω = p.1 ≫ Δ[A] ≫ (𝟙 A ⊗ₘ p.2) := by
  refine ⟨(marginalFst ω, disintChannel ω hω), disintegrate_eq ω hω, ?_⟩
  rintro ⟨q, c⟩ hqc
  rcases disintegrate_unique hω hqc with ⟨rfl, rfl⟩
  rfl

end Disintegration

section Combs

open MonoidalCategory BraidedCategory CopyDiscardCategory ComonObj

private lemma matTwoComb_entry {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂)
    {f' : A₁.toMatNNRealObj ⟶ B₁.toMatNNRealObj}
    (hf' : f.toMat ≫ (𝟙 B₁.toMatNNRealObj ⊗ₘ ε[B₂.toMatNNRealObj]) ≫ (ρ_ B₁.toMatNNRealObj).hom =
      (f' ⊗ₘ ε[A₂.toMatNNRealObj]) ≫ (ρ_ B₁.toMatNNRealObj).hom)
    (b₁ : B₁) (a₁ : A₁) (a₂ : A₂) :
    ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂) = f'.val b₁ a₁ := by
  have h := congrArg (fun m : A₁.toMatNNRealObj ⊗ A₂.toMatNNRealObj ⟶ B₁.toMatNNRealObj ↦
    m.val b₁ (a₁, a₂)) hf'
  have h1 : (f.toMat ≫ (𝟙 B₁.toMatNNRealObj ⊗ₘ ε[B₂.toMatNNRealObj]) ≫
      (ρ_ B₁.toMatNNRealObj).hom).val b₁ (a₁, a₂) =
      ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂) := by
    simp only [MatNNReal.comp_val, MatNNReal.rightUnitor_hom_val, MatNNReal.tensorHom_val,
      MatNNReal.id_val, MatNNReal.counit_val, mul_one]
    simp_rw [MatNNReal.sum_tensor, MatNNReal.sum_punit]
    simp only [tensorObj_toMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ite_mul, one_mul, zero_mul]
    rw [MatNNReal.sum_tensor, Fintype.sum_eq_single b₁ (fun b hb ↦ by simp [hb])]
    simp
  have h2 : ((f' ⊗ₘ ε[A₂.toMatNNRealObj]) ≫ (ρ_ B₁.toMatNNRealObj).hom).val b₁ (a₁, a₂) =
      f'.val b₁ a₁ := by
    simp only [MatNNReal.comp_val, MatNNReal.sum_tensor, MatNNReal.sum_punit,
      MatNNReal.rightUnitor_hom_val, MatNNReal.tensorHom_val, MatNNReal.counit_val, mul_one]
    simp [ite_mul]
  rwa [h1, h2] at h

private lemma twoComb_witness_colSum {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂)
    {f' : A₁.toMatNNRealObj ⟶ B₁.toMatNNRealObj}
    (hf' : ∀ (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
      ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂) = f'.val b₁ a₁) (a₁ : A₁) :
    ∑ b₁ : B₁, f'.val b₁ a₁ = 1 := by
  obtain ⟨a₂₀⟩ := (inferInstance : Nonempty A₂)
  calc ∑ b₁ : B₁, f'.val b₁ a₁
    _ = ∑ b₁ : B₁, ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂₀) :=
      Finset.sum_congr rfl fun b₁ _ ↦ (hf' b₁ a₁ a₂₀).symm
    _ = ∑ p : ↥(B₁.toMatNNRealObj ⊗ B₂.toMatNNRealObj), f.toMat.val p (a₁, a₂₀) := by
      rw [MatNNReal.sum_tensor]
    _ = 1 := f.colSum_eq_one (a₁, a₂₀)

/-- A morphism `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂` in `FinStoch` is a `2`-comb if and only if its image in
`MatNNReal` is a `2`-comb. -/
theorem isTwoComb_iff_toMatNNReal {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔ IsTwoComb (toMatNNReal.map f) := by
  constructor
  · rintro ⟨f', hf'⟩; exact ⟨f'.toMat, congrArg Hom.toMat hf'⟩
  · rintro ⟨f', hf'⟩
    exact ⟨⟨f', twoComb_witness_colSum f (matTwoComb_entry f hf')⟩, toMat_injective hf'⟩

/-- Entrywise characterization of `2`-combs in `FinStoch`: the `B₁`-marginal is independent of
`A₂`. -/
theorem isTwoComb_iff {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔
      ∃ f' : A₁ ⟶ B₁, ∀ (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
        ∑ b₂ : B₂, f.toMat.val (b₁, b₂) (a₁, a₂) = f'.toMat.val b₁ a₁ := by
  rw [isTwoComb_iff_toMatNNReal]
  change IsTwoComb (f.toMat : A₁.toMatNNRealObj ⊗ A₂.toMatNNRealObj ⟶
    B₁.toMatNNRealObj ⊗ B₂.toMatNNRealObj) ↔ _
  rw [MatNNReal.isTwoComb_iff]
  exact ⟨fun ⟨f', hf'⟩ ↦ ⟨⟨f', twoComb_witness_colSum f hf'⟩, hf'⟩,
    fun ⟨f', hf'⟩ ↦ ⟨f'.toMat, hf'⟩⟩

/-- Plugging a morphism `g : B₁ ⟶ A₂` into a `2`-comb `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂` in `FinStoch`. -/
@[expose] def combPlug {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) : A₁ ⟶ B₂ where
  toMat := MatNNReal.plugComb f.toMat g.toMat
  colSum_eq_one a₁ := by
    rcases hf with ⟨f', hf'⟩
    have hmat : MatNNReal.plugComb f.toMat g.toMat ≫ ε[B₂.toMatNNRealObj] =
        ε[A₁.toMatNNRealObj] := by
      rw [MatNNReal.plugComb_discard_of_isTwoComb (f' := f'.toMat) (congrArg Hom.toMat hf')
        ((colSum_eq_one_iff_comp_discard g.toMat).mp g.colSum_eq_one)]
      exact (colSum_eq_one_iff_comp_discard f'.toMat).mp f'.colSum_eq_one
    exact (colSum_eq_one_iff_comp_discard _).mpr hmat a₁

@[simp] lemma toMat_combPlug {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) :
    (combPlug hf g).toMat = MatNNReal.plugComb f.toMat g.toMat := rfl

/-- Explicit entrywise summation formula for `FinStoch.combPlug`. -/
lemma combPlug_val {A₁ A₂ B₁ B₂ : FinStoch.{u}} {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂}
    (hf : IsTwoComb f) (g : B₁ ⟶ A₂) (b₂ : B₂) (a₁ : A₁) :
    (combPlug hf g).toMat.val b₂ a₁ =
      ∑ b₁ : B₁, ∑ a₂ : A₂, f.toMat.val (b₁, b₂) (a₁, a₂) * g.toMat.val a₂ b₁ := by simp

/-- Plugging `g : B₁ ⟶ A₂` into a tensor-product comb `f₁ ⊗ₘ f₂` gives `f₁ ≫ g ≫ f₂`. -/
theorem combPlug_tensor {A₁ A₂ B₁ B₂ : FinStoch.{u}} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (g : B₁ ⟶ A₂) :
    combPlug (isTwoComb_of_tensor f₁ (MarkovCategory.discard_natural f₂)) g = f₁ ≫ g ≫ f₂ :=
  toMat_injective (MatNNReal.plugComb_tensor f₁.toMat f₂.toMat g.toMat)

/-- Composing a `2`-comb `f : 𝟙_ FinStoch ⊗ B ⟶ A ⊗ C` with a channel `g : A ⟶ B` to form a
tripartite joint state `𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`. -/
@[expose] def combCompose {A B C : FinStoch.{u}} (f : 𝟙_ FinStoch.{u} ⊗ B ⟶ A ⊗ C)
    (hf : IsTwoComb f) (g : A ⟶ B) : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C where
  toMat := ⟨Matrix.of fun p _ ↦
    f.toMat.val (p.1, p.2.2) (PUnit.unit, p.2.1) * g.toMat.val p.2.1 p.1⟩
  colSum_eq_one _ := by
    rcases (isTwoComb_iff f).mp hf with ⟨f', hf'⟩
    change ∑ p : ↥(A.toMatNNRealObj ⊗ B.toMatNNRealObj ⊗ C.toMatNNRealObj),
      f.toMat.val (p.1, p.2.2) (PUnit.unit, p.2.1) * g.toMat.val p.2.1 p.1 = 1
    rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_tensor]
    calc ∑ a : A, ∑ b : B, ∑ c : C, f.toMat.val (a, c) (PUnit.unit, b) * g.toMat.val b a
      _ = ∑ a : A, ∑ b : B, (∑ c : C, f.toMat.val (a, c) (PUnit.unit, b)) * g.toMat.val b a :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          (Finset.sum_mul _ _ _).symm
      _ = ∑ a : A, ∑ b : B, f'.toMat.val a PUnit.unit * g.toMat.val b a :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hf' a PUnit.unit b]
      _ = ∑ a : A, f'.toMat.val a PUnit.unit * ∑ b : B, g.toMat.val b a :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : A, f'.toMat.val a PUnit.unit :=
        Finset.sum_congr rfl fun a _ ↦ by rw [g.colSum_eq_one a, mul_one]
      _ = 1 := f'.colSum_eq_one PUnit.unit

@[simp] lemma combCompose_val {A B C : FinStoch.{u}} (f : 𝟙_ FinStoch.{u} ⊗ B ⟶ A ⊗ C)
    (hf : IsTwoComb f) (g : A ⟶ B) (a : A) (b : B) (c : C) (u : ↥(𝟙_ FinStoch.{u})) :
    (combCompose f hf g).toMat.val (a, (b, c)) u =
      f.toMat.val (a, c) (PUnit.unit, b) * g.toMat.val b a := rfl

/-- Compact-closed string-diagram wiring of `combCompose` in `MatNNReal` using `cup`, `cap`,
`Δ[A]`, and `Δ[B]`. -/
theorem combCompose_eq_compactClosed {A B C : FinStoch.{u}}
    (f : 𝟙_ FinStoch.{u} ⊗ B ⟶ A ⊗ C) (hf : IsTwoComb f) (g : A ⟶ B) :
    let A' := A.toMatNNRealObj
    let B' := B.toMatNNRealObj
    let C' := C.toMatNNRealObj
    let rewire : (((A' ⊗ B') ⊗ C') ⊗ B') ⊗ B' ⟶ (A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B') :=
      (α_ (A' ⊗ B') C' B').hom ▷ B' ≫ ((A' ⊗ B') ◁ (β_ C' B').hom) ▷ B' ≫
        (α_ A' B' (B' ⊗ C')).hom ▷ B' ≫ (A' ◁ (β_ B' (B' ⊗ C')).hom) ▷ B' ≫
        (α_ A' (B' ⊗ C') B').inv ▷ B' ≫ (α_ (A' ⊗ B' ⊗ C') B' B').hom
    (combCompose f hf g).toMat =
      MatNNReal.cup B' ≫ Δ[B'] ▷ B' ≫ (((λ_ B').inv ≫ f.toMat) ▷ B') ▷ B' ≫
        ((Δ[A'] ▷ C') ▷ B') ▷ B' ≫ (((A' ◁ g.toMat) ▷ C') ▷ B') ▷ B' ≫ rewire ≫
        (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom := by
  intro A' B' C' rewire
  let e : ↥((((A' ⊗ B') ⊗ C') ⊗ B') ⊗ B') ≃ ↥((A' ⊗ B' ⊗ C') ⊗ (B' ⊗ B')) :=
    { toFun := fun p ↦ ((p.1.1.1.1, (p.1.2, p.1.1.2)), (p.1.1.1.2, p.2))
      invFun := fun q ↦ ((((q.1.1, q.2.1), q.1.2.2), q.1.2.1), q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrewire : rewire = MatNNReal.ofEquiv e := by
    dsimp only [rewire, associator, braiding, MatNNReal.isoOfEquiv_hom, MatNNReal.isoOfEquiv_inv]
    rw [MatNNReal.whiskerLeft_ofEquiv, MatNNReal.whiskerLeft_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.whiskerRight_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.whiskerRight_ofEquiv,
      MatNNReal.whiskerRight_ofEquiv, MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans,
      MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans, MatNNReal.ofEquiv_trans]
    exact congrArg MatNNReal.ofEquiv (by ext p; rfl)
  apply MatNNReal.hom_ext; intro ⟨a, ⟨b, c⟩⟩ ⟨⟩; rw [combCompose_val]
  have htop : ∀ p : ↥((((A' ⊗ B') ⊗ C') ⊗ B') ⊗ B'),
      (rewire ≫ (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom).val
        (a, (b, c)) p =
        if p.1.1.1.1 = a ∧ p.1.2 = b ∧ p.1.1.2 = c ∧ p.1.1.1.2 = p.2 then 1 else 0 := by
    intro ⟨⟨⟨⟨a', b'⟩, c'⟩, b_k⟩, b_c⟩
    rw [hrewire, MatNNReal.ofEquiv_comp_val]
    dsimp only [rightUnitor, MatNNReal.isoOfEquiv_hom]
    rw [MatNNReal.comp_ofEquiv_val, MatNNReal.whiskerLeft_val, MatNNReal.cap_val]
    simp only [e, Equiv.coe_fn_mk]
    change (if (a, (b, c)) = (a', (b_k, c')) then
        (if b' = b_c then (1 : ℝ≥0) else 0) else 0) = _
    by_cases h1 : (a, (b, c)) = (a', (b_k, c'))
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      by_cases hb' : b' = b_c <;> simp [hb']
    · have hne : ¬(a' = a ∧ b_k = b ∧ c' = c ∧ b' = b_c) := by
        rintro ⟨rfl, rfl, rfl, _⟩; exact h1 rfl
      simp [h1, hne]
  let mid : B' ⟶ (A' ⊗ B') ⊗ C' :=
    ((λ_ B').inv ≫ f.toMat) ≫ ((Δ[A'] ≫ A' ◁ g.toMat) ▷ C')
  have hmid : ∀ (a₁ : A') (b₁ : B') (c₁ : C') (b₀ : B'),
      mid.val ((a₁, b₁), c₁) b₀ = g.toMat.val b₁ a₁ * f.toMat.val (a₁, c₁) (PUnit.unit, b₀) := by
    intro a₁ b₁ c₁ b₀
    have hg : ∀ a₀ : A', (Δ[A'] ≫ A' ◁ g.toMat).val (a₁, b₁) a₀ =
        if a₁ = a₀ then g.toMat.val b₁ a₁ else 0 := fun a₀ ↦ by
      simp only [MatNNReal.comp_val, MatNNReal.sum_tensor, MatNNReal.whiskerLeft_val,
        MatNNReal.comul_val]
      simp [ite_and, mul_ite, eq_comm]; by_cases h : a₁ = a₀ <;> simp [h]
    have hf₀ : ∀ x : ↥(A' ⊗ C'),
        ((λ_ B').inv ≫ f.toMat).val x b₀ = f.toMat.val x (PUnit.unit, b₀) := by
      intro x; dsimp only [leftUnitor, MatNNReal.isoOfEquiv_inv]
      exact MatNNReal.ofEquiv_comp_val _ _ _ _
    dsimp only [mid]; rw [MatNNReal.comp_val]
    change ∑ j : ↥(A' ⊗ C'), ((Δ[A'] ≫ A' ◁ g.toMat) ▷ C').val ((a₁, b₁), c₁) j *
      ((λ_ B').inv ≫ f.toMat).val j b₀ = _
    rw [MatNNReal.sum_tensor]
    simp_rw [MatNNReal.whiskerRight_val, hg, hf₀]; simp [ite_mul]
  have hbot : ∀ q : ↥((((A' ⊗ B') ⊗ C') ⊗ B') ⊗ B'),
      ((MatNNReal.cup B' ≫ Δ[B'] ▷ B') ≫ (mid ▷ B') ▷ B').val q PUnit.unit =
        if q.1.2 = q.2 then g.toMat.val q.1.1.1.2 q.1.1.1.1 *
          f.toMat.val (q.1.1.1.1, q.1.1.2) (PUnit.unit, q.1.2) else 0 := by
    intro ⟨⟨⟨⟨a₁, b₁⟩, c₁⟩, b_k⟩, b_c⟩
    have h1 : ∀ y : ↥((B' ⊗ B') ⊗ B'), (MatNNReal.cup B' ≫ Δ[B'] ▷ B').val y PUnit.unit =
        if y.1.1 = y.1.2 ∧ y.1.1 = y.2 then 1 else 0 := fun ⟨⟨y₁, y₂⟩, y₃⟩ ↦ by
      simp only [MatNNReal.comp_val, MatNNReal.sum_tensor, MatNNReal.whiskerRight_val,
        MatNNReal.comul_val, MatNNReal.cup_val, ite_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases h12 : y₁ = y₂; · subst h12; by_cases h13 : y₁ = y₃ <;> simp [h13, eq_comm]
      · by_cases h13 : y₁ = y₃ <;> simp [h12, h13, eq_comm]
    rw [MatNNReal.comp_val, MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_tensor]
    simp only [MatNNReal.whiskerRight_val, hmid, h1, mul_ite, mul_one, mul_zero]
    by_cases hbc : b_k = b_c
    · subst hbc; simp [ite_and]
    · simp [ite_and, hbc]
  have hsplit : MatNNReal.cup B' ≫ Δ[B'] ▷ B' ≫ (((λ_ B').inv ≫ f.toMat) ▷ B') ▷ B' ≫
        ((Δ[A'] ▷ C') ▷ B') ▷ B' ≫ (((A' ◁ g.toMat) ▷ C') ▷ B') ▷ B' ≫
        rewire ≫ (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom =
      ((MatNNReal.cup B' ≫ Δ[B'] ▷ B') ≫ (mid ▷ B') ▷ B') ≫
        (rewire ≫ (A' ⊗ B' ⊗ C') ◁ MatNNReal.cap B' ≫ (ρ_ (A' ⊗ B' ⊗ C')).hom) := by
    simp only [mid, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [hsplit, MatNNReal.comp_val]
  simp_rw [htop, hbot, MatNNReal.sum_tensor]
  simp [ite_and, ite_mul, mul_ite, eq_comm, mul_comm]

/-- The `(A, B)`-marginal of a tripartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C` obtained by
discarding `C`. -/
@[expose] def combMarginalAB {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) :
    𝟙_ FinStoch.{u} ⟶ A ⊗ B :=
  ω ≫ (A ◁ ((𝟙 B ⊗ₘ ε[C]) ≫ (ρ_ B).hom))

@[simp] lemma combMarginalAB_val {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (a : A) (b : B) (u : ↥(𝟙_ FinStoch.{u})) :
    (combMarginalAB ω).toMat.val (a, b) u = ∑ c : C, ω.toMat.val (a, (b, c)) u := by
  rw [combMarginalAB, comp_toMat, MatNNReal.comp_val]
  change ∑ j : ↥(A.toMatNNRealObj ⊗ (B.toMatNNRealObj ⊗ C.toMatNNRealObj)),
    (A.toMatNNRealObj ◁ ((𝟙 B.toMatNNRealObj ⊗ₘ ε[C.toMatNNRealObj]) ≫
      (ρ_ B.toMatNNRealObj).hom)).val (a, b) j * ω.toMat.val j u = _
  simp only [MatNNReal.whiskerLeft_val, MatNNReal.comp_val, MatNNReal.sum_tensor,
    MatNNReal.sum_punit, MatNNReal.rightUnitor_hom_val, MatNNReal.tensorHom_val,
    MatNNReal.id_val, MatNNReal.counit_val, mul_one]
  simp [ite_mul]

/-- Discarding `B` from `combMarginalAB ω` yields `marginalFst ω`. -/
lemma marginalFst_combMarginalAB {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) :
    marginalFst (combMarginalAB ω) = marginalFst ω := by
  apply hom_ext; intro a u
  rw [marginalFst_val, marginalFst_val]
  change (∑ b : B, (combMarginalAB ω).toMat.val (a, b) u) =
    ∑ bc : ↥(B.toMatNNRealObj ⊗ C.toMatNNRealObj), ω.toMat.val (a, bc) u
  rw [MatNNReal.sum_tensor]; simp [combMarginalAB_val]

/-- The `(A, B)`-marginal of a full-support tripartite state has full support. -/
theorem combMarginalAB_fullSupport {A B C : FinStoch.{u}} {ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C}
    (hω : FullSupport ω) : FullSupport (combMarginalAB ω) := by
  intro ⟨a, b⟩ u; rw [combMarginalAB_val]
  obtain ⟨c₀⟩ := (inferInstance : Nonempty C)
  exact sum_ne_zero_of_pos _ c₀ (hω.pos (a, (b, c₀)) u)

/-- The second-component channel `A ⟶ B` in the comb disintegration of a full-support state
`ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`. -/
noncomputable def combDisintSnd {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FullSupport ω) : A ⟶ B :=
  disintChannel (combMarginalAB ω) (combMarginalAB_fullSupport hω)

lemma combDisintSnd_val {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) (b : B) (a : A) :
    (combDisintSnd ω hω).toMat.val b a =
      (combMarginalAB ω).toMat.val (a, b) PUnit.unit /
        (marginalFst ω).toMat.val a PUnit.unit := by
  rw [combDisintSnd, disintChannel_val, marginalFst_combMarginalAB]

/-- The second-component channel in comb disintegration has full support. -/
theorem combDisintSnd_fullSupport {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) : FullSupport (combDisintSnd ω hω) :=
  disintChannel_fullSupport (combMarginalAB ω) (combMarginalAB_fullSupport hω)

/-- The first-component `2`-comb `𝟙_ FinStoch ⊗ B ⟶ A ⊗ C` in the comb disintegration of a
full-support state `ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`. -/
noncomputable def combDisintFst {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FullSupport ω) : 𝟙_ FinStoch.{u} ⊗ B ⟶ A ⊗ C where
  toMat := ⟨Matrix.of fun ac ub ↦
    ω.toMat.val (ac.1, (ub.2, ac.2)) PUnit.unit / (combDisintSnd ω hω).toMat.val ub.2 ac.1⟩
  colSum_eq_one := fun ⟨_, b⟩ ↦ by
    change ∑ ac : ↥(A.toMatNNRealObj ⊗ C.toMatNNRealObj), _ = 1
    rw [MatNNReal.sum_tensor]
    simp only [Matrix.of_apply, combDisintSnd_val]
    have hsum : ∀ a : A, ∑ c : C, ω.toMat.val (a, (b, c)) PUnit.unit /
          ((combMarginalAB ω).toMat.val (a, b) PUnit.unit /
            (marginalFst ω).toMat.val a PUnit.unit) =
        (marginalFst ω).toMat.val a PUnit.unit := fun a ↦ by
      rw [← Finset.sum_div, ← combMarginalAB_val, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (combMarginalAB_fullSupport hω (a, b) PUnit.unit)]
    simp_rw [hsum]
    exact (marginalFst ω).colSum_eq_one PUnit.unit

lemma combDisintFst_val {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) (a : A) (c : C) (u : ↥(𝟙_ FinStoch.{u})) (b : B) :
    (combDisintFst ω hω).toMat.val (a, c) (u, b) =
      ω.toMat.val (a, (b, c)) PUnit.unit / (combDisintSnd ω hω).toMat.val b a := by
  simp [combDisintFst]

/-- The first-component morphism `combDisintFst ω hω` has full support. -/
theorem combDisintFst_fullSupport {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) : FullSupport (combDisintFst ω hω) := by
  intro ⟨a, c⟩ ⟨_, b⟩; rw [combDisintFst_val]
  exact div_ne_zero (hω (a, (b, c)) PUnit.unit) (combDisintSnd_fullSupport ω hω b a)

/-- Double-disintegration formula for `combDisintFst`: its entry equals the product of the
`A`-marginal of `ω` and the conditional distribution of `C` given `(A, B)`. -/
theorem combDisintFst_eq_marginal_mul_disint {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FullSupport ω)
    (a : A) (b : B) (c : C) (u : ↥(𝟙_ FinStoch.{u})) :
    (combDisintFst ω hω).toMat.val (a, c) (u, b) =
      (marginalFst ω).toMat.val a PUnit.unit *
        (ω.toMat.val (a, (b, c)) PUnit.unit /
          (combMarginalAB ω).toMat.val (a, b) PUnit.unit) := by
  rw [combDisintFst_val, combDisintSnd_val, div_div_eq_mul_div, mul_comm, ← mul_div_assoc]

/-- The first-component morphism `combDisintFst ω hω` is a `2`-comb witnessed by
`marginalFst ω`. -/
theorem combDisintFst_isTwoComb {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) : IsTwoComb (combDisintFst ω hω) := by
  rw [isTwoComb_iff]
  refine ⟨marginalFst ω, fun a u b ↦ ?_⟩
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  simp_rw [combDisintFst_val, combDisintSnd_val]
  rw [← Finset.sum_div, ← combMarginalAB_val, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (combMarginalAB_fullSupport hω (a, b) PUnit.unit)]

/-- Reconstructing `ω` from its comb disintegration components. -/
theorem combCompose_combDisint {A B C : FinStoch.{u}} (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C)
    (hω : FullSupport ω) :
    combCompose (combDisintFst ω hω) (combDisintFst_isTwoComb ω hω) (combDisintSnd ω hω) = ω := by
  apply hom_ext; intro ⟨a, ⟨b, c⟩⟩ u
  obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
  rw [combCompose_val, combDisintFst_val,
    div_mul_cancel₀ _ (combDisintSnd_fullSupport ω hω b a)]

/-- Comb disintegration: every full-support tripartite state `ω : 𝟙_ FinStoch ⟶ A ⊗ B ⊗ C`
factors uniquely as `combCompose f hf g` with `f : 𝟙_ FinStoch ⊗ B ⟶ A ⊗ C` a `2`-comb and
`g : A ⟶ B`. -/
theorem combDisintegrate_existsUnique {A B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C) (hω : FullSupport ω) :
    ∃! p : { f : 𝟙_ FinStoch.{u} ⊗ B ⟶ A ⊗ C // IsTwoComb f } × (A ⟶ B),
      ω = combCompose p.1.val p.1.property p.2 := by
  refine ⟨(⟨combDisintFst ω hω, combDisintFst_isTwoComb ω hω⟩, combDisintSnd ω hω),
    (combCompose_combDisint ω hω).symm, ?_⟩
  rintro ⟨⟨f, hf⟩, g⟩ hfg
  rcases (isTwoComb_iff f).mp hf with ⟨f', hf'⟩
  have hAB : combMarginalAB ω = f' ≫ Δ[A] ≫ (𝟙 A ⊗ₘ g) := by
    apply hom_ext; intro ⟨a, b⟩ u
    obtain rfl : u = PUnit.unit := Subsingleton.elim u PUnit.unit
    rw [combMarginalAB_val, state_copy_tensor_val]
    calc ∑ c : C, ω.toMat.val (a, (b, c)) PUnit.unit
      _ = ∑ c : C, f.toMat.val (a, c) (PUnit.unit, b) * g.toMat.val b a :=
        Finset.sum_congr rfl fun c _ ↦ by rw [hfg, combCompose_val]
      _ = (∑ c : C, f.toMat.val (a, c) (PUnit.unit, b)) * g.toMat.val b a :=
        (Finset.sum_mul _ _ _).symm
      _ = f'.toMat.val a PUnit.unit * g.toMat.val b a := by rw [hf' a PUnit.unit b]
  have hdis : combDisintSnd ω hω =
      disintChannel (combMarginalAB ω) (combMarginalAB_fullSupport hω) := by
    simp [combDisintSnd]
  have hg : g = combDisintSnd ω hω :=
    (disintegrate_unique (combMarginalAB_fullSupport hω) hAB).2.trans hdis.symm
  subst hg
  have hf_eq : f = combDisintFst ω hω := by
    apply hom_ext; intro ⟨a, c⟩ ⟨⟨⟩, b⟩
    rw [combDisintFst_val]
    have hmul : f.toMat.val (a, c) (PUnit.unit, b) * (combDisintSnd ω hω).toMat.val b a =
        ω.toMat.val (a, (b, c)) PUnit.unit :=
      (congrArg (fun m : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ C ↦
        m.toMat.val (a, (b, c)) PUnit.unit) hfg).symm
    exact (eq_div_iff (combDisintSnd_fullSupport ω hω b a)).mpr hmul
  exact Prod.ext (Subtype.ext hf_eq) rfl

private lemma sum_unit {M : Type*} [AddCommMonoid M] (f : ↥(𝟙_ FinStoch.{u}) → M) :
    (∑ u : ↥(𝟙_ FinStoch.{u}), f u) = f PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun u hu ↦ absurd (Subsingleton.elim u PUnit.unit) hu

private lemma state_comp_leftUnitor_val {B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ 𝟙_ FinStoch.{u} ⊗ B ⊗ C) (b : B) (c : C)
    (u : ↥(𝟙_ FinStoch.{u})) :
    (ω ≫ (λ_ (B ⊗ C)).hom).toMat.val (b, c) u = ω.toMat.val (PUnit.unit, (b, c)) u := by
  rw [comp_val]
  change ∑ p : ↥(𝟙_ MatNNReal.{u} ⊗ (B ⊗ C).toMatNNRealObj),
    ((λ_ (B ⊗ C)).hom).toMat.val (b, c) p * ω.toMat.val p u = _
  rw [MatNNReal.sum_tensor, MatNNReal.sum_punit]
  simp

private lemma state_comp_whiskerLeft_rightUnitor_val {A B : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ 𝟙_ FinStoch.{u}) (a : A) (b : B)
    (u : ↥(𝟙_ FinStoch.{u})) :
    (ω ≫ A ◁ (ρ_ B).hom).toMat.val (a, b) u = ω.toMat.val (a, (b, PUnit.unit)) u := by
  rw [comp_val]
  change ∑ p : ↥(A.toMatNNRealObj ⊗ (B.toMatNNRealObj ⊗ 𝟙_ MatNNReal.{u})),
    (A ◁ (ρ_ B).hom).toMat.val (a, b) p * ω.toMat.val p u = _
  rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_tensor, MatNNReal.sum_punit]
  simp [-MonoidalCategory.whiskerLeft_rightUnitor, eq_comm]

/-- When `A = 𝟙_ FinStoch`, comb disintegration specializes to ordinary bipartite disintegration
of `ω ≫ (λ_ (B ⊗ C)).hom : 𝟙_ FinStoch ⟶ B ⊗ C`. -/
theorem combDisintegrate_unit_left {B C : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ 𝟙_ FinStoch.{u} ⊗ B ⊗ C) (hω : FullSupport ω) :
    let ω' : 𝟙_ FinStoch.{u} ⟶ B ⊗ C := ω ≫ (λ_ (B ⊗ C)).hom
    FullSupport ω' ∧ combDisintSnd ω hω = marginalFst ω' ∧
      (λ_ B).inv ≫ combDisintFst ω hω ≫ (λ_ C).hom =
        disintChannel ω' (fun ⟨b, c⟩ u ↦ by
          rw [state_comp_leftUnitor_val]; exact hω (PUnit.unit, (b, c)) u) := by
  intro ω'
  have hω' : FullSupport ω' := fun ⟨b, c⟩ u ↦ by
    rw [state_comp_leftUnitor_val]; exact hω (PUnit.unit, (b, c)) u
  have hm : (marginalFst ω).toMat.val PUnit.unit PUnit.unit = 1 := by
    have h1 := (marginalFst ω).colSum_eq_one PUnit.unit
    rwa [sum_unit] at h1
  refine ⟨hω', ?_, ?_⟩
  · apply hom_ext; intro b ⟨⟩
    rw [combDisintSnd_val, hm, div_one, combMarginalAB_val, marginalFst_val]
    exact Finset.sum_congr rfl fun c _ ↦ (state_comp_leftUnitor_val ω b c PUnit.unit).symm
  · apply hom_ext; intro c b
    have hlhs : ((λ_ B).inv ≫ combDisintFst ω hω ≫ (λ_ C).hom).toMat.val c b =
        (combDisintFst ω hω).toMat.val (PUnit.unit, c) (PUnit.unit, b) := by
      rw [comp_toMat, comp_toMat, leftUnitor_inv_toMat, leftUnitor_hom_toMat]
      change (MatNNReal.ofEquiv (Equiv.punitProd B.toMatNNRealObj.carrier).symm ≫
        ((combDisintFst ω hω).toMat ≫
          MatNNReal.ofEquiv (Equiv.punitProd C.toMatNNRealObj.carrier))).val c b = _
      rw [MatNNReal.ofEquiv_comp_val, MatNNReal.comp_ofEquiv_val]; rfl
    refine Eq.trans ?_ (disintChannel_val ω' _ c b).symm
    rw [hlhs, combDisintFst_val, combDisintSnd_val, hm, div_one,
      state_comp_leftUnitor_val, marginalFst_val, combMarginalAB_val]
    congr 1; exact Finset.sum_congr rfl fun c' _ ↦
      (state_comp_leftUnitor_val ω b c' PUnit.unit).symm

/-- When `C = 𝟙_ FinStoch`, comb disintegration specializes to ordinary bipartite disintegration
of `ω ≫ A ◁ (ρ_ B).hom : 𝟙_ FinStoch ⟶ A ⊗ B`. -/
theorem combDisintegrate_unit_right {A B : FinStoch.{u}}
    (ω : 𝟙_ FinStoch.{u} ⟶ A ⊗ B ⊗ 𝟙_ FinStoch.{u}) (hω : FullSupport ω) :
    let ω' : 𝟙_ FinStoch.{u} ⟶ A ⊗ B := ω ≫ A ◁ (ρ_ B).hom
    FullSupport ω' ∧ combDisintSnd ω hω = disintChannel ω' (fun ⟨a, b⟩ u ↦ by
        rw [state_comp_whiskerLeft_rightUnitor_val]; exact hω (a, (b, PUnit.unit)) u) ∧
      combDisintFst ω hω ≫ (ρ_ A).hom = (marginalFst ω' ⊗ₘ ε[B]) ≫ (ρ_ A).hom := by
  intro ω'
  have hω' : FullSupport ω' := fun ⟨a, b⟩ u ↦ by
    rw [state_comp_whiskerLeft_rightUnitor_val]; exact hω (a, (b, PUnit.unit)) u
  have hm : ∀ a : A, (marginalFst ω).toMat.val a PUnit.unit =
      (marginalFst ω').toMat.val a PUnit.unit := fun a ↦ by
    rw [marginalFst_val, marginalFst_val]
    change ∑ bc : ↥(B.toMatNNRealObj ⊗ 𝟙_ MatNNReal.{u}),
      ω.toMat.val (a, bc) PUnit.unit = _
    rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_punit]
    exact Finset.sum_congr rfl fun b _ ↦
      (state_comp_whiskerLeft_rightUnitor_val ω a b PUnit.unit).symm
  refine ⟨hω', ?_, ?_⟩
  · apply hom_ext; intro b a
    refine Eq.trans ?_ (disintChannel_val ω' _ b a).symm
    rw [combDisintSnd_val, combMarginalAB_val, sum_unit,
      state_comp_whiskerLeft_rightUnitor_val, hm a]
  · apply hom_ext; intro a ⟨⟨⟩, b⟩
    have hlhs : (combDisintFst ω hω ≫ (ρ_ A).hom).toMat.val a (PUnit.unit, b) =
        (combDisintFst ω hω).toMat.val (a, PUnit.unit) (PUnit.unit, b) := by
      rw [comp_val]
      change ∑ ac : ↥(A.toMatNNRealObj ⊗ 𝟙_ MatNNReal.{u}),
        ((ρ_ A).hom).toMat.val a ac * (combDisintFst ω hω).toMat.val ac (PUnit.unit, b) = _
      rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_punit]; simp [ite_mul]
    have hrhs : ((marginalFst ω' ⊗ₘ ε[B]) ≫ (ρ_ A).hom).toMat.val a (PUnit.unit, b) =
        (marginalFst ω').toMat.val a PUnit.unit := by
      rw [comp_val]
      change ∑ x : ↥(A.toMatNNRealObj ⊗ 𝟙_ MatNNReal.{u}),
        ((ρ_ A).hom).toMat.val a x *
          (marginalFst ω' ⊗ₘ ε[B]).toMat.val x (PUnit.unit, b) = _
      rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_punit]; simp [ite_mul]
    rw [hlhs, hrhs, combDisintFst_val, combDisintSnd_val, combMarginalAB_val, sum_unit,
      div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (hω (a, (b, PUnit.unit)) PUnit.unit), hm a]

end Combs

end FinStoch

end ProbabilityTheory
