/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import PaperLib.MeasureTheory.Measure.ThickSubset

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Symmetric Monoidal Closed Structure on Measurable Spaces and Thick Function Spaces

This module develops the symmetric monoidal closed (SMCC) structure on measurable spaces,
the separated-cylinder $\pi$-system generating the cylindrical $\sigma$-algebra on measurable
function spaces, and Halmos's thick-subset measure transfer from ambient product spaces to spaces
of measurable functions. All results are proved under standard Lean axioms:

1. Coinduced and induced $\sigma$-algebra universal properties.
2. Tensor product measurable space `MeasurableSpace.tensorProd` and bundled
   `MeasurableSpace.TensorProd`, comparison `prod_le_tensorProd`, functoriality, monoidal
   equivalences (`assoc`, `comm`, `leftUnitor`, `rightUnitor`) with
   pentagon/triangle/hexagon/symmetry coherence, and strictness/non-countable generation on
   $\mathbb{R} \otimes \mathbb{R}$.
3. Measurable function space `MeasurableSpace.MeasurableFunc`, evaluation measurability,
   SMCC currying measurable equivalence `curryEquiv`, adjunction unit `tensorUnit`, graph maps
   `graphMap` and `graphToPi`, and non-countable generation on `MeasurableFunc ℝ ℝ`.
4. Measurable atoms, `IsAtomSeparated`, `IsAtomUnseparated`, and the generating $\pi$-system
   `separatedCylinders`.
5. Halmos thick-subset measure transfer from `X → Y` to `MeasurableFunc X Y` when
   `[MeasurableSingletonClass X]` and `[Nonempty Y]`, with pushforward recovery, finiteness,
   probability preservation, uniqueness, and concrete nontrivial witnesses.

## Main definitions

- `MeasurableSpace.tensorProd`, `MeasurableSpace.TensorProd`,
  `MeasurableSpace.TensorProd.toProdEquiv`, `MeasurableSpace.TensorProd.sliceLeft`,
  `MeasurableSpace.TensorProd.sliceRight`, `MeasurableSpace.TensorProd.map`,
  `MeasurableSpace.TensorProd.assoc`, `MeasurableSpace.TensorProd.comm`,
  `MeasurableSpace.TensorProd.leftUnitor`, `MeasurableSpace.TensorProd.rightUnitor`
- `MeasurableSpace.MeasurableFunc`, `MeasurableSpace.MeasurableFunc.toSubtypeEquiv`,
  `MeasurableSpace.MeasurableFunc.evalAt`, `MeasurableSpace.MeasurableFunc.curryEquiv`,
  `MeasurableSpace.MeasurableFunc.tensorUnit`, `MeasurableSpace.MeasurableFunc.graphMap`,
  `MeasurableSpace.MeasurableFunc.graphToPi`
- `MeasurableSpace.IsAtomSeparated`, `MeasurableSpace.IsAtomUnseparated`,
  `MeasurableSpace.separatedCylinders`, `MeasureTheory.Measure.toMeasurableFunc`

## Main results

- `MeasurableSpace.measurable_iff_comp_of_coinduced`,
  `MeasurableSpace.measurable_iff_comp_of_induced`,
  `MeasurableSpace.measurableSet_tensorProd_iff`,
  `MeasurableSpace.measurable_of_tensorProd_iff`,
  `MeasurableSpace.prod_le_tensorProd`,
  `MeasurableSpace.TensorProd.pentagon`, `MeasurableSpace.TensorProd.triangle`,
  `MeasurableSpace.TensorProd.hexagon`, `MeasurableSpace.TensorProd.comm_comm`
- `MeasurableSpace.measurableSet_tensorProd_diag_image`,
  `MeasurableSpace.not_countablyGenerated_tensorProd_real`,
  `MeasurableSpace.prod_lt_tensorProd_real`, `MeasurableSpace.not_measurable_diag_tensorProd_real`
- `MeasurableSpace.MeasurableFunc.measurable_toMeasurableFunc_iff`,
  `MeasurableSpace.MeasurableFunc.comap_coe_eq`, `MeasurableSpace.MeasurableFunc.measurable_eval`,
  `MeasurableSpace.not_countablyGenerated_measurableFunc_real`
- `MeasurableSpace.isAtomSeparated_iff_measurableAtom`,
  `MeasurableSpace.isAtomSeparated_iff_injOn_measurableAtom`,
  `MeasurableSpace.isPiSystem_separatedCylinders`,
  `MeasurableSpace.generateFrom_separatedCylinders`
- `MeasureTheory.exists_countable_coord_support_of_measurableSet_pi`,
  `MeasureTheory.exists_measurable_mem_of_measurableSet_pi`,
  `MeasureTheory.isThickSubset_measurableFunc`,
  `MeasureTheory.Measure.map_coe_toMeasurableFunc`, `MeasureTheory.Measure.toMeasurableFunc_unique`
- `MeasurableSpace.isAtomSeparated_bool_univ`,
  `MeasurableSpace.not_isAtomSeparated_bot_bool_univ`,
  `MeasurableSpace.isAtomUnseparated_bot_bool_univ`,
  `MeasureTheory.exists_nonDirac_toMeasurableFunc_prob_real`

## References

* P. R. Halmos, *Measure Theory*, Springer-Verlag, 1950, `doi:10.1007/978-1-4684-9440-2`,
  ISBN `978-1-4684-9440-2`.
* R. J. Aumann, *Borel structures for function spaces*, Illinois J. Math. **5** (1961), no. 4,
  614–630, `doi:10.1215/ijm/1255631584`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007, `doi:10.1007/978-3-540-34514-5`,
  ISBN `978-3-540-34513-8`.
* C. Heunen, O. Kammar, S. Staton, and H. Yang, *A convenient category for higher-order
  probability theory*, Proc. 32nd Annual ACM/IEEE Symp. Logic in Computer Science (LICS), 2017,
  `doi:10.1109/lics.2017.8005137`.
* Jared Culbertson, Kirk Sturtz, *Bayesian machine learning via category theory*,
  arXiv:1312.1445 (2013) (source licensed under CC-PDDC).
-/

public section

open Set Function
open scoped MeasureTheory Cardinal

namespace MeasurableSpace

/-! ### 1. Coinduced and Induced σ-Algebra Universal Properties -/

section CoinducedInduced

/-- Universal property of the coinduced σ-algebra `⨅ i, MeasurableSpace.map (f i) inferInstance`:
a map out of `Y` is measurable iff its precomposition with every `f i` is measurable. -/
theorem measurable_iff_comp_of_coinduced {ι : Type*} {X : ι → Type*} {Y Z : Type*}
    [∀ i, MeasurableSpace (X i)] [mZ : MeasurableSpace Z] (f : ∀ i, X i → Y) (g : Y → Z) :
    Measurable[⨅ i, MeasurableSpace.map (f i) inferInstance, mZ] g ↔
      ∀ i, Measurable (g ∘ f i) :=
  ⟨fun hg i _ hs ↦ (MeasurableSpace.measurableSet_iInf.mp (hg hs)) i,
    fun h _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun i ↦ h i hs⟩

/-- Universal property of the induced σ-algebra `⨆ i, MeasurableSpace.comap (g i) inferInstance`:
a map into `Y` is measurable iff its postcomposition with every `g i` is measurable. -/
theorem measurable_iff_comp_of_induced {ι : Type*} {X Y : Type*} {Z : ι → Type*}
    [mX : MeasurableSpace X] [∀ i, MeasurableSpace (Z i)] (g : ∀ i, Y → Z i) (f : X → Y) :
    Measurable[mX, ⨆ i, MeasurableSpace.comap (g i) inferInstance] f ↔
      ∀ i, Measurable (g i ∘ f) := by
  rw [measurable_iff_le_map, iSup_le_iff]
  exact forall_congr' fun i ↦ by
    rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp, ← measurable_iff_le_map]

end CoinducedInduced

/-! ### 2. Tensor Product Measurable Space (X ⊗ Y) -/

section TensorProdSigma

variable {X Y Z : Type*}

/-- The tensor product σ-algebra on `X × Y`, coinduced by all constant-slice inclusions
`Prod.mk x : Y → X × Y` (`x : X`) and `fun x ↦ (x, y)` (`y : Y`). -/
@[expose, instance_reducible]
def tensorProd (mX : MeasurableSpace X) (mY : MeasurableSpace Y) : MeasurableSpace (X × Y) :=
  (⨅ x : X, mY.map (Prod.mk x)) ⊓ (⨅ y : Y, mX.map (fun x ↦ (x, y)))

/-- Definitional unfolding of `tensorProd`. -/
theorem tensorProd_def (mX : MeasurableSpace X) (mY : MeasurableSpace Y) :
    tensorProd mX mY = (⨅ x : X, mY.map (Prod.mk x)) ⊓ (⨅ y : Y, mX.map (fun x ↦ (x, y))) := rfl

/-- A subset of `X × Y` is measurable for `tensorProd mX mY` iff every vertical and horizontal
slice is measurable. -/
@[simp, grind =]
theorem measurableSet_tensorProd_iff {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    {s : Set (X × Y)} :
    MeasurableSet[tensorProd mX mY] s ↔
      (∀ x : X, MeasurableSet[mY] (Prod.mk x ⁻¹' s)) ∧
        (∀ y : Y, MeasurableSet[mX] ((fun x ↦ (x, y)) ⁻¹' s)) :=
  (MeasurableSpace.measurableSet_inf (m₁ := ⨅ x : X, mY.map (Prod.mk x))
      (m₂ := ⨅ y : Y, mX.map (fun x ↦ (x, y)))).trans
    (and_congr MeasurableSpace.measurableSet_iInf MeasurableSpace.measurableSet_iInf)

/-- A function out of `(X × Y, tensorProd mX mY)` is measurable iff it is separately measurable
in each variable. -/
theorem measurable_of_tensorProd_iff {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    {mZ : MeasurableSpace Z} {g : X × Y → Z} :
    Measurable[tensorProd mX mY, mZ] g ↔
      (∀ x : X, Measurable[mY, mZ] (fun y ↦ g (x, y))) ∧
        (∀ y : Y, Measurable[mX, mZ] (fun x ↦ g (x, y))) :=
  ⟨fun hg ↦ ⟨fun x _ hs ↦ (measurableSet_tensorProd_iff.mp (hg hs)).1 x,
      fun y _ hs ↦ (measurableSet_tensorProd_iff.mp (hg hs)).2 y⟩,
    fun ⟨hg₁, hg₂⟩ _ hs ↦ measurableSet_tensorProd_iff.mpr ⟨fun x ↦ hg₁ x hs, fun y ↦ hg₂ y hs⟩⟩

/-- The tensor product σ-algebra refines the standard product σ-algebra. -/
theorem prod_le_tensorProd (mX : MeasurableSpace X) (mY : MeasurableSpace Y) :
    mX.prod mY ≤ tensorProd mX mY := by
  let _ : MeasurableSpace X := mX; let _ : MeasurableSpace Y := mY
  exact le_inf (le_iInf fun _ ↦ Measurable.le_map (measurable_const.prodMk measurable_id))
    (le_iInf fun _ ↦ Measurable.le_map (measurable_id.prodMk measurable_const))

end TensorProdSigma

/-- The bundled tensor product `X ⊗ Y` of measurable spaces, carrying pairs in `X × Y` equipped
with the separately-measurable σ-algebra `MeasurableSpace.tensorProd`. -/
@[ext]
structure TensorProd (X Y : Type*) where
  /-- First coordinate of a point in `TensorProd X Y`. -/
  fst : X
  /-- Second coordinate of a point in `TensorProd X Y`. -/
  snd : Y

namespace TensorProd

section Carrier

variable {X Y X' Y' : Type*}

/-- Canonical bijection between `TensorProd X Y` and `X × Y`. -/
@[expose]
def toProdEquiv (X Y : Type*) : TensorProd X Y ≃ X × Y where
  toFun p := (p.fst, p.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =]
theorem toProdEquiv_apply (p : TensorProd X Y) : toProdEquiv X Y p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem toProdEquiv_symm_apply (p : X × Y) : (toProdEquiv X Y).symm p = ⟨p.1, p.2⟩ := rfl

/-- The tensor product σ-algebra on `TensorProd X Y`, obtained by pushing
`MeasurableSpace.tensorProd` across `(toProdEquiv X Y).symm`. -/
instance instMeasurableSpace [mX : MeasurableSpace X] [mY : MeasurableSpace Y] :
    MeasurableSpace (TensorProd X Y) :=
  (tensorProd mX mY).map (toProdEquiv X Y).symm

/-- Constant-left slice inclusion `y ↦ ⟨x, y⟩` into `TensorProd X Y`. -/
@[expose] def sliceLeft (x : X) (y : Y) : TensorProd X Y := ⟨x, y⟩

/-- Constant-right slice inclusion `x ↦ ⟨x, y⟩` into `TensorProd X Y`. -/
@[expose] def sliceRight (y : Y) (x : X) : TensorProd X Y := ⟨x, y⟩

@[simp, grind =] theorem sliceLeft_apply (x : X) (y : Y) : sliceLeft x y = ⟨x, y⟩ := rfl

@[simp, grind =] theorem sliceRight_apply (y : Y) (x : X) : sliceRight y x = ⟨x, y⟩ := rfl

/-- Functorial action of a pair of maps on `TensorProd`. -/
@[expose]
def map (f : X → X') (g : Y → Y') (p : TensorProd X Y) : TensorProd X' Y' := ⟨f p.fst, g p.snd⟩

@[simp, grind =]
theorem map_apply (f : X → X') (g : Y → Y') (p : TensorProd X Y) :
    map f g p = ⟨f p.fst, g p.snd⟩ := rfl

end Carrier

section Measurability

variable {X Y Z W X' Y' : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
variable [MeasurableSpace X'] [MeasurableSpace Y']

/-- A subset of `TensorProd X Y` is measurable iff all its left and right slices are measurable. -/
@[simp, grind =]
theorem measurableSet_iff {s : Set (TensorProd X Y)} :
    MeasurableSet s ↔
      (∀ x : X, MeasurableSet (sliceLeft x ⁻¹' s)) ∧
        (∀ y : Y, MeasurableSet (sliceRight y ⁻¹' s)) := by
  change MeasurableSet[tensorProd _ _] ((toProdEquiv X Y).symm ⁻¹' s) ↔ _
  rw [measurableSet_tensorProd_iff]; rfl

/-- A function out of `TensorProd X Y` is measurable iff it is separately measurable in each
coordinate. -/
theorem measurable_iff {g : TensorProd X Y → Z} :
    Measurable g ↔
      (∀ x : X, Measurable (fun y ↦ g ⟨x, y⟩)) ∧ (∀ y : Y, Measurable (fun x ↦ g ⟨x, y⟩)) :=
  ⟨fun hg ↦ ⟨fun x _ hs ↦ (measurableSet_iff.mp (hg hs)).1 x,
      fun y _ hs ↦ (measurableSet_iff.mp (hg hs)).2 y⟩,
    fun ⟨hg₁, hg₂⟩ _ hs ↦ measurableSet_iff.mpr ⟨fun x ↦ hg₁ x hs, fun y ↦ hg₂ y hs⟩⟩

/-- Every left slice `sliceLeft x : Y → TensorProd X Y` is measurable. -/
@[fun_prop]
theorem measurable_sliceLeft (x : X) : Measurable (sliceLeft x : Y → TensorProd X Y) :=
  fun _ hs ↦ (measurableSet_iff.mp hs).1 x

/-- Every right slice `sliceRight y : X → TensorProd X Y` is measurable. -/
@[fun_prop]
theorem measurable_sliceRight (y : Y) : Measurable (sliceRight y : X → TensorProd X Y) :=
  fun _ hs ↦ (measurableSet_iff.mp hs).2 y

/-- The first projection `TensorProd.fst : TensorProd X Y → X` is measurable. -/
@[fun_prop]
theorem measurable_fst : Measurable (TensorProd.fst : TensorProd X Y → X) :=
  measurable_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_id⟩

/-- The second projection `TensorProd.snd : TensorProd X Y → Y` is measurable. -/
@[fun_prop]
theorem measurable_snd : Measurable (TensorProd.snd : TensorProd X Y → Y) :=
  measurable_iff.mpr ⟨fun _ ↦ measurable_id, fun _ ↦ measurable_const⟩

/-- The forgetful bijection `toProdEquiv X Y : TensorProd X Y → X × Y` is measurable, reflecting
the inclusion `prod_le_tensorProd`. -/
@[fun_prop]
theorem measurable_toProd : Measurable (toProdEquiv X Y : TensorProd X Y → X × Y) :=
  measurable_fst.prodMk measurable_snd

/-- Functoriality of `TensorProd`: if `f` and `g` are measurable, so is `TensorProd.map f g`. -/
@[fun_prop]
theorem measurable_map {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g) :
    Measurable (map f g) :=
  measurable_iff.mpr
    ⟨fun x ↦ (measurable_sliceLeft (f x)).comp hg, fun y ↦ (measurable_sliceRight (g y)).comp hf⟩

end Measurability

section MonoidalEquivs

/-- Associativity measurable equivalence `(X ⊗ Y) ⊗ Z ≃ᵐ X ⊗ (Y ⊗ Z)`. -/
@[expose]
def assoc (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] :
    TensorProd (TensorProd X Y) Z ≃ᵐ TensorProd X (TensorProd Y Z) where
  toFun p := ⟨p.fst.fst, ⟨p.fst.snd, p.snd⟩⟩
  invFun p := ⟨⟨p.fst, p.snd.fst⟩, p.snd.snd⟩
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_iff.mpr
    ⟨fun xy ↦ (measurable_sliceLeft xy.fst).comp (measurable_sliceLeft xy.snd),
      fun z ↦ measurable_iff.mpr
        ⟨fun x ↦ (measurable_sliceLeft x).comp (measurable_sliceRight z),
          fun y ↦ measurable_sliceRight (⟨y, z⟩ : TensorProd Y Z)⟩⟩
  measurable_invFun := measurable_iff.mpr
    ⟨fun x ↦ measurable_iff.mpr
      ⟨fun y ↦ measurable_sliceLeft (⟨x, y⟩ : TensorProd X Y),
        fun z ↦ (measurable_sliceRight z).comp (measurable_sliceLeft x)⟩,
      fun yz ↦ (measurable_sliceRight yz.snd).comp (measurable_sliceRight yz.fst)⟩

/-- Symmetry measurable equivalence `X ⊗ Y ≃ᵐ Y ⊗ X`. -/
@[expose]
def comm (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    TensorProd X Y ≃ᵐ TensorProd Y X where
  toFun p := ⟨p.snd, p.fst⟩; invFun p := ⟨p.snd, p.fst⟩; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun :=
    measurable_iff.mpr ⟨fun x ↦ measurable_sliceRight x, fun y ↦ measurable_sliceLeft y⟩
  measurable_invFun :=
    measurable_iff.mpr ⟨fun y ↦ measurable_sliceRight y, fun x ↦ measurable_sliceLeft x⟩

/-- Left unitor measurable equivalence `PUnit ⊗ X ≃ᵐ X`. -/
@[expose]
def leftUnitor (X : Type*) [MeasurableSpace X] : TensorProd PUnit X ≃ᵐ X where
  toFun p := p.snd; invFun x := ⟨PUnit.unit, x⟩; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_snd
  measurable_invFun := measurable_sliceLeft PUnit.unit

/-- Right unitor measurable equivalence `X ⊗ PUnit ≃ᵐ X`. -/
@[expose]
def rightUnitor (X : Type*) [MeasurableSpace X] : TensorProd X PUnit ≃ᵐ X where
  toFun p := p.fst; invFun x := ⟨x, PUnit.unit⟩; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_sliceRight PUnit.unit

variable {X Y Z W : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

@[simp, grind =] theorem assoc_apply (p : TensorProd (TensorProd X Y) Z) :
    assoc X Y Z p = ⟨p.fst.fst, ⟨p.fst.snd, p.snd⟩⟩ := rfl

@[simp, grind =] theorem assoc_symm_apply (p : TensorProd X (TensorProd Y Z)) :
    (assoc X Y Z).symm p = ⟨⟨p.fst, p.snd.fst⟩, p.snd.snd⟩ := rfl

@[simp, grind =] theorem comm_apply (p : TensorProd X Y) : comm X Y p = ⟨p.snd, p.fst⟩ := rfl

@[simp, grind =]
theorem comm_symm_apply (p : TensorProd Y X) : (comm X Y).symm p = ⟨p.snd, p.fst⟩ := rfl

/-- Symmetry involution coherence: swapping twice is the identity. -/
theorem comm_comm (p : TensorProd X Y) : comm Y X (comm X Y p) = p := rfl

@[simp, grind =] theorem leftUnitor_apply (p : TensorProd PUnit X) : leftUnitor X p = p.snd := rfl

@[simp, grind =]
theorem leftUnitor_symm_apply (x : X) : (leftUnitor X).symm x = ⟨PUnit.unit, x⟩ := rfl

@[simp, grind =] theorem rightUnitor_apply (p : TensorProd X PUnit) : rightUnitor X p = p.fst := rfl

@[simp, grind =]
theorem rightUnitor_symm_apply (x : X) : (rightUnitor X).symm x = ⟨x, PUnit.unit⟩ := rfl

/-- Mac Lane pentagon coherence for `TensorProd.assoc`. -/
theorem pentagon (p : TensorProd (TensorProd (TensorProd X Y) Z) W) :
    map id (assoc Y Z W) (assoc X (TensorProd Y Z) W (map (assoc X Y Z) id p)) =
      assoc X Y (TensorProd Z W) (assoc (TensorProd X Y) Z W p) := rfl

/-- Mac Lane triangle coherence for `TensorProd.assoc`, `leftUnitor`, and `rightUnitor`. -/
theorem triangle (p : TensorProd (TensorProd X PUnit) Y) :
    map id (leftUnitor Y) (assoc X PUnit Y p) = map (rightUnitor X) id p := rfl

/-- Hexagon coherence for `TensorProd.assoc` and `TensorProd.comm`. -/
theorem hexagon (p : TensorProd (TensorProd X Y) Z) :
    map id (comm X Z) (assoc Y X Z (map (comm X Y) id p)) =
      assoc Y Z X (comm X (TensorProd Y Z) (assoc X Y Z p)) := rfl

end MonoidalEquivs

end TensorProd

/-! ### 3. Strictness and Non-Countable Generation on ℝ ⊗ ℝ -/

section TensorProdReal

/-- For any measurable space with measurable singletons and any subset `N ⊆ X`, the diagonal
image `{(x, x) | x ∈ N}` is measurable in `tensorProd mX mX`. -/
theorem measurableSet_tensorProd_diag_image {X : Type*} [mX : MeasurableSpace X]
    [MeasurableSingletonClass X] (N : Set X) :
    MeasurableSet[tensorProd mX mX] ((fun x ↦ (x, x)) '' N) := by
  rw [measurableSet_tensorProd_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · by_cases hx : x ∈ N
    · suffices Prod.mk x ⁻¹' ((fun t ↦ (t, t)) '' N) = {x} from this ▸ measurableSet_singleton x
      ext y; simp only [mem_preimage, mem_image, Prod.mk.injEq, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h2.symm.trans h1, fun hy ↦ ⟨x, hx, rfl, hy.symm⟩⟩
    · suffices Prod.mk x ⁻¹' ((fun t ↦ (t, t)) '' N) = ∅ from this ▸ MeasurableSet.empty
      ext y; simp only [mem_preimage, mem_image, Prod.mk.injEq, mem_empty_iff_false, iff_false]
      rintro ⟨_, ht, rfl, _⟩; exact hx ht
  · by_cases hy : y ∈ N
    · suffices (fun x ↦ (x, y)) ⁻¹' ((fun t ↦ (t, t)) '' N) = {y} from
        this ▸ measurableSet_singleton y
      ext x; simp only [mem_preimage, mem_image, Prod.mk.injEq, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.symm.trans h2, fun hx ↦ ⟨y, hy, hx.symm, rfl⟩⟩
    · suffices (fun x ↦ (x, y)) ⁻¹' ((fun t ↦ (t, t)) '' N) = ∅ from this ▸ MeasurableSet.empty
      ext x; simp only [mem_preimage, mem_image, Prod.mk.injEq, mem_empty_iff_false, iff_false]
      rintro ⟨_, ht, _, rfl⟩; exact hy ht

private lemma diag_image_injective {X : Type*} :
    Injective (fun N : Set X ↦ (fun x ↦ (x, x)) '' N) := fun _ _ h ↦ by
  ext x
  simpa only [mem_image, Prod.mk.injEq, and_self, exists_eq_right] using Set.ext_iff.mp h (x, x)

private lemma exists_not_measurableSet_real : ∃ N : Set ℝ, ¬ MeasurableSet N := by
  by_contra hall; push Not at hall
  have hcg : CountablyGenerated ℝ := inferInstance
  obtain ⟨b, hb_count, hb_eq⟩ := hcg.isCountablyGenerated
  have hcard_le : #{s : Set ℝ | MeasurableSet s} ≤ 𝔠 :=
    hb_eq ▸ MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.mk_le_aleph0_iff.mpr hb_count).trans Cardinal.aleph0_le_continuum)
  have hset_eq : {s : Set ℝ | MeasurableSet s} = Set.univ := Set.eq_univ_iff_forall.mpr hall
  rw [hset_eq, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hcard_le
  exact not_lt_of_ge hcard_le (Cardinal.cantor 𝔠)

/-- The tensor product σ-algebra on `ℝ × ℝ` is not countably generated: it contains the diagonal
image of every subset of `ℝ`, giving cardinality at least `2 ^ 𝔠 > 𝔠`, whereas every countably
generated σ-algebra has cardinality at most `𝔠`. -/
theorem not_countablyGenerated_tensorProd_real :
    ¬ @MeasurableSpace.CountablyGenerated (ℝ × ℝ)
        (tensorProd (inferInstance : MeasurableSpace ℝ) inferInstance) := by
  intro hcg
  obtain ⟨b, hb_count, hb_eq⟩ := hcg.isCountablyGenerated
  have hcard_le : #{s : Set (ℝ × ℝ) |
      MeasurableSet[tensorProd (inferInstance : MeasurableSpace ℝ) inferInstance] s} ≤ 𝔠 :=
    hb_eq ▸ MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.mk_le_aleph0_iff.mpr hb_count).trans Cardinal.aleph0_le_continuum)
  let emb : Set ℝ →
      {s : Set (ℝ × ℝ) |
        MeasurableSet[tensorProd (inferInstance : MeasurableSpace ℝ) inferInstance] s} :=
    fun N ↦ ⟨(fun x ↦ (x, x)) '' N, measurableSet_tensorProd_diag_image N⟩
  have hemb : Injective emb := fun _ _ h ↦ diag_image_injective (congrArg Subtype.val h)
  have hpow_le : #(Set ℝ) ≤ 𝔠 := (Cardinal.mk_le_of_injective hemb).trans hcard_le
  rw [Cardinal.mk_set, Cardinal.mk_real] at hpow_le
  exact not_lt_of_ge hpow_le (Cardinal.cantor 𝔠)

/-- On `ℝ × ℝ`, the tensor product σ-algebra is strictly finer than the Borel product σ-algebra. -/
theorem prod_lt_tensorProd_real :
    (inferInstance : MeasurableSpace ℝ).prod (inferInstance : MeasurableSpace ℝ) <
      tensorProd (inferInstance : MeasurableSpace ℝ) inferInstance := by
  refine lt_of_le_of_ne (prod_le_tensorProd _ _) fun heq ↦ not_countablyGenerated_tensorProd_real ?_
  rw [← heq]; exact inferInstance

/-- The diagonal map `x ↦ ⟨x, x⟩ : ℝ → TensorProd ℝ ℝ` is not measurable: the diagonal image of
any non-Borel subset of `ℝ` is measurable in `TensorProd ℝ ℝ`, so its preimage is non-Borel. -/
theorem not_measurable_diag_tensorProd_real :
    ¬ Measurable (fun x : ℝ ↦ (⟨x, x⟩ : TensorProd ℝ ℝ)) := by
  intro hdiag
  obtain ⟨N, hN⟩ := exists_not_measurableSet_real
  let S : Set (TensorProd ℝ ℝ) := (TensorProd.toProdEquiv ℝ ℝ) ⁻¹' ((fun x ↦ (x, x)) '' N)
  have hS : MeasurableSet S := by
    change MeasurableSet[tensorProd _ _] ((TensorProd.toProdEquiv ℝ ℝ).symm ⁻¹' S)
    have heq : (TensorProd.toProdEquiv ℝ ℝ).symm ⁻¹' S = (fun x ↦ (x, x)) '' N := by ext p; simp [S]
    exact heq ▸ measurableSet_tensorProd_diag_image N
  have hpre : (fun x : ℝ ↦ (⟨x, x⟩ : TensorProd ℝ ℝ)) ⁻¹' S = N := by ext x; simp [S]
  exact hN (hpre ▸ hdiag hS)

end TensorProdReal

/-! ### 4. Measurable Function Space (Y^X) and Currying Adjunction (SMCC) -/

/-- Bundled measurable functions from `X` to `Y`, equipped with the cylindrical (evaluation-induced)
σ-algebra `⨆ x : X, MeasurableSpace.comap (fun f ↦ f x) inferInstance`. -/
@[ext]
structure MeasurableFunc (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Proof that the underlying function is measurable. -/
  measurable' : Measurable toFun

namespace MeasurableFunc

section Basic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

instance instFunLike : FunLike (MeasurableFunc X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : Measurable f) : ((⟨f, hf⟩ : MeasurableFunc X Y) : X → Y) = f :=
  rfl

/-- Every `f : MeasurableFunc X Y` is measurable as a function `X → Y`. -/
@[fun_prop]
theorem measurable (f : MeasurableFunc X Y) : Measurable f := f.measurable'

/-- Pointwise evaluation map `f ↦ f x` on `MeasurableFunc X Y`. -/
@[expose] def evalAt (x : X) (f : MeasurableFunc X Y) : Y := f x

@[simp, grind =] theorem evalAt_apply (x : X) (f : MeasurableFunc X Y) : evalAt x f = f x := rfl

/-- The cylindrical σ-algebra on `MeasurableFunc X Y`, induced by all point evaluations
`evalAt x : MeasurableFunc X Y → Y`. -/
instance instMeasurableSpace : MeasurableSpace (MeasurableFunc X Y) :=
  ⨆ x : X, MeasurableSpace.comap (evalAt x) inferInstance

/-- Pointwise evaluation `evalAt x : MeasurableFunc X Y → Y` is measurable. -/
@[fun_prop]
theorem measurable_evalAt (x : X) : Measurable (evalAt x : MeasurableFunc X Y → Y) :=
  measurable_iff_comap_le.mpr
    (le_iSup (fun t : X ↦ MeasurableSpace.comap (evalAt t) inferInstance) x)

/-- Universal property of the cylindrical σ-algebra on `MeasurableFunc X Y`: a map into
`MeasurableFunc X Y` is measurable iff its composition with every point evaluation is measurable. -/
theorem measurable_toMeasurableFunc_iff {φ : Z → MeasurableFunc X Y} :
    Measurable φ ↔ ∀ x : X, Measurable (fun z ↦ φ z x) :=
  measurable_iff_comp_of_induced (fun x ↦ (evalAt x : MeasurableFunc X Y → Y)) φ

/-- The coercion `MeasurableFunc X Y → (X → Y)` is measurable. -/
@[fun_prop]
theorem measurable_coe : Measurable (fun f : MeasurableFunc X Y ↦ (f : X → Y)) :=
  measurable_pi_iff.mpr fun x ↦ measurable_evalAt x

/-- The cylindrical σ-algebra on `MeasurableFunc X Y` is the pullback of the product σ-algebra on
`X → Y` along the canonical coercion `MeasurableFunc X Y → (X → Y)`. -/
theorem comap_coe_eq :
    MeasurableSpace.comap (fun f : MeasurableFunc X Y ↦ (f : X → Y)) inferInstance =
      (inferInstance : MeasurableSpace (MeasurableFunc X Y)) := by
  change MeasurableSpace.comap (fun f : MeasurableFunc X Y ↦ (f : X → Y))
      (⨆ x : X, MeasurableSpace.comap (Function.eval x) inferInstance) =
    ⨆ x : X, MeasurableSpace.comap (evalAt x) inferInstance
  rw [MeasurableSpace.comap_iSup]
  exact iSup_congr fun x ↦ by rw [MeasurableSpace.comap_comp]; rfl

/-- Joint evaluation `p ↦ p.snd p.fst` is measurable on `TensorProd X (MeasurableFunc X Y)`. -/
@[fun_prop]
theorem measurable_eval :
    Measurable (fun p : TensorProd X (MeasurableFunc X Y) ↦ p.snd p.fst) :=
  TensorProd.measurable_iff.mpr ⟨fun x ↦ measurable_evalAt x, fun f ↦ f.measurable⟩

/-- The canonical SMCC adjunction unit `Z → MeasurableFunc X (TensorProd X Z)`, sending `z` to
the constant-right slice `x ↦ ⟨x, z⟩`. -/
@[expose]
def tensorUnit (z : Z) : MeasurableFunc X (TensorProd X Z) :=
  ⟨TensorProd.sliceRight z, TensorProd.measurable_sliceRight z⟩

@[simp, grind =] theorem tensorUnit_apply (z : Z) (x : X) : tensorUnit z x = ⟨x, z⟩ := rfl

/-- The SMCC adjunction unit `tensorUnit : Z → MeasurableFunc X (TensorProd X Z)` is measurable. -/
@[fun_prop]
theorem measurable_tensorUnit :
    Measurable (tensorUnit : Z → MeasurableFunc X (TensorProd X Z)) :=
  measurable_toMeasurableFunc_iff.mpr fun x ↦ TensorProd.measurable_sliceLeft x

/-- The graph map sending `f : MeasurableFunc X Y` to the measurable graph section
`x ↦ (x, f x)` in `MeasurableFunc X (X × Y)` (with the product σ-algebra on `X × Y`). -/
@[expose]
def graphMap (f : MeasurableFunc X Y) : MeasurableFunc X (X × Y) :=
  ⟨fun x ↦ (x, f x), measurable_id.prodMk f.measurable⟩

@[simp, grind =]
theorem graphMap_apply (f : MeasurableFunc X Y) (x : X) : graphMap f x = (x, f x) := rfl

/-- Evaluating the graph map `graphMap f` at `x` yields `(x, f x)`. -/
theorem evalAt_graphMap (f : MeasurableFunc X Y) (x : X) : evalAt x (graphMap f) = (x, f x) := rfl

/-- The graph map `graphMap : MeasurableFunc X Y → MeasurableFunc X (X × Y)` is measurable. -/
@[fun_prop]
theorem measurable_graphMap :
    Measurable (graphMap : MeasurableFunc X Y → MeasurableFunc X (X × Y)) :=
  measurable_toMeasurableFunc_iff.mpr fun x ↦ measurable_const.prodMk (measurable_evalAt x)

/-- The pointwise tensor-graph map `MeasurableFunc X Y → (X → TensorProd X Y)` sending `f` to
`x ↦ TensorProd.sliceLeft x (f x)` in the product space `X → TensorProd X Y`. -/
@[expose]
def graphToPi (f : MeasurableFunc X Y) (x : X) : TensorProd X Y := TensorProd.sliceLeft x (f x)

@[simp, grind =] theorem graphToPi_apply (f : MeasurableFunc X Y) (x : X) :
    graphToPi f x = TensorProd.sliceLeft x (f x) := rfl

/-- The pointwise tensor-graph map `graphToPi : MeasurableFunc X Y → (X → TensorProd X Y)` is
measurable for the product σ-algebra on `X → TensorProd X Y`. -/
@[fun_prop]
theorem measurable_graphToPi :
    Measurable (graphToPi : MeasurableFunc X Y → (X → TensorProd X Y)) :=
  measurable_pi_iff.mpr fun x ↦ (TensorProd.measurable_sliceLeft x).comp (measurable_evalAt x)

end Basic

section Equivs

/-- Canonical measurable equivalence between `MeasurableFunc X Y` and the subtype
`{f : X → Y // Measurable f}` equipped with the subspace σ-algebra from `MeasurableSpace.pi`. -/
@[expose]
def toSubtypeEquiv (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableFunc X Y ≃ᵐ {f : X → Y // Measurable f} where
  toFun f := ⟨f, f.measurable⟩; invFun f := ⟨f.val, f.property⟩; left_inv _ :=
      rfl; right_inv _ := rfl
  measurable_toFun := measurable_coe.subtype_mk
  measurable_invFun :=
    measurable_toMeasurableFunc_iff.mpr fun x ↦ (measurable_pi_apply x).comp measurable_subtypeVal

/-- The symmetric monoidal closed currying measurable equivalence
`MeasurableFunc (TensorProd X Z) Y ≃ᵐ MeasurableFunc Z (MeasurableFunc X Y)`. -/
@[expose]
def curryEquiv (X Z Y : Type*) [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] :
    MeasurableFunc (TensorProd X Z) Y ≃ᵐ MeasurableFunc Z (MeasurableFunc X Y) where
  toFun g :=
    ⟨fun z ↦ ⟨fun x ↦ g ⟨x, z⟩, (TensorProd.measurable_iff.mp g.measurable).2 z⟩,
      measurable_toMeasurableFunc_iff.mpr fun x ↦ (TensorProd.measurable_iff.mp g.measurable).1 x⟩
  invFun h :=
    ⟨fun p ↦ h p.snd p.fst,
      TensorProd.measurable_iff.mpr
        ⟨fun x ↦ (measurable_toMeasurableFunc_iff.mp h.measurable) x, fun z ↦ (h z).measurable⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_toMeasurableFunc_iff.mpr fun z ↦
    measurable_toMeasurableFunc_iff.mpr fun x ↦ measurable_evalAt (⟨x, z⟩ : TensorProd X Z)
  measurable_invFun := measurable_toMeasurableFunc_iff.mpr fun p ↦
    (measurable_evalAt p.fst).comp (measurable_evalAt p.snd)

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

@[simp, grind =] theorem toSubtypeEquiv_apply (f : MeasurableFunc X Y) :
    (toSubtypeEquiv X Y f : X → Y) = (f : X → Y) := rfl

@[simp, grind =] theorem toSubtypeEquiv_symm_apply (f : {g : X → Y // Measurable g}) (x : X) :
    (toSubtypeEquiv X Y).symm f x = f.val x := rfl

@[simp, grind =] theorem curryEquiv_apply (g : MeasurableFunc (TensorProd X Z) Y) (z : Z) (x : X) :
    curryEquiv X Z Y g z x = g ⟨x, z⟩ := rfl

@[simp, grind =]
theorem curryEquiv_symm_apply (h : MeasurableFunc Z (MeasurableFunc X Y)) (p : TensorProd X Z) :
    (curryEquiv X Z Y).symm h p = h p.snd p.fst := rfl

end Equivs

end MeasurableFunc

/-- The cylindrical σ-algebra on `MeasurableFunc ℝ ℝ` is not countably generated: any countably
generated sub-σ-algebra depends on only countably many evaluation coordinates in `ℝ`, whereas `ℝ`
is uncountable and measurable indicator functions separate any omitted coordinate. -/
theorem not_countablyGenerated_measurableFunc_real :
    ¬ MeasurableSpace.CountablyGenerated (MeasurableFunc ℝ ℝ) := by
  intro hcg
  obtain ⟨b, hb_count, hb_eq⟩ := hcg.isCountablyGenerated
  -- Step 1: Bound the countably generated σ-algebra by countably many cylinder generators.
  let G : Set (Set (MeasurableFunc ℝ ℝ)) :=
    {B | ∃ (x : ℝ) (A : Set ℝ), MeasurableSet A ∧ MeasurableFunc.evalAt x ⁻¹' A = B}
  have hm_gen : (inferInstance : MeasurableSpace (MeasurableFunc ℝ ℝ)) = generateFrom G := by
    change (⨆ x : ℝ, MeasurableSpace.comap (MeasurableFunc.evalAt x) inferInstance) = _
    simp only [← MeasurableSpace.generateFrom_iUnion_measurableSet, Set.iUnion_ofPred,
      MeasurableSpace.measurableSet_comap]
    rfl
  choose D hDG hDcount hDmeas using fun s (hs : s ∈ b) ↦
    MeasurableSet.exists_countable_subset_generateFrom
      (show MeasurableSet[generateFrom G] s by
        rw [← hm_gen, hb_eq]; exact measurableSet_generateFrom hs)
  let R : Set (Set (MeasurableFunc ℝ ℝ)) := ⋃ (s : Set (MeasurableFunc ℝ ℝ)) (hs : s ∈ b), D s hs
  have hgen_le : (inferInstance : MeasurableSpace (MeasurableFunc ℝ ℝ)) ≤ generateFrom R :=
    hb_eq ▸ generateFrom_le fun s hs ↦ generateFrom_mono (subset_iUnion₂ s hs) s (hDmeas s hs)
  -- Step 2: Pick an unreferenced coordinate x₀ ∈ ℝ outside the countable support S.
  choose xCoord ACoord _ hCoordEq using fun B (hB : B ∈ R) ↦ iUnion₂_subset hDG hB
  let S : Set ℝ := Set.range (fun B : R ↦ xCoord B.val B.property)
  have hScount : S.Countable := by
    have : Countable R := (hb_count.biUnion hDcount).to_subtype
    exact Set.countable_range _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ ∉ S := by
    by_contra hall; push Not at hall
    have hle : #ℝ ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.mk_le_aleph0_iff.mpr (Set.eq_univ_iff_forall.mpr hall ▸ hScount)
    rw [Cardinal.mk_real] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  -- Step 3: Separate f₀ ≡ 0 and f₁ = 1_{x₀} at x₀ while agreeing on all sets in generateFrom R.
  classical
  let f₀ : MeasurableFunc ℝ ℝ := ⟨fun _ ↦ 0, measurable_const⟩
  let f₁ : MeasurableFunc ℝ ℝ :=
    ⟨fun x ↦ if x = x₀ then 1 else 0,
      Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const⟩
  have hagree : ∀ B ∈ R, (f₀ ∈ B ↔ f₁ ∈ B) := fun B hB ↦ by
    rw [← hCoordEq B hB]
    have hne : xCoord B hB ≠ x₀ := fun heq ↦ hx₀ ⟨⟨B, hB⟩, heq⟩
    simp [MeasurableFunc.evalAt, f₀, f₁, hne]
  have hiff := (MeasurableSpace.forall_generateFrom_mem_iff_mem_iff.mpr hagree) _
    (hgen_le _ (MeasurableFunc.measurable_evalAt x₀ (measurableSet_singleton 1)))
  have hf₀ : f₀ ∈ MeasurableFunc.evalAt x₀ ⁻¹' ({1} : Set ℝ) :=
    hiff.mpr (by simp [MeasurableFunc.evalAt, f₁])
  simp [MeasurableFunc.evalAt, f₀] at hf₀

/-! ### 5. Atoms, Separated Subsets, and the Separated-Cylinder π-System -/

section Atoms

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A subset `s ⊆ X` is *atom-separated* if distinct elements of `s` are separated by a measurable
set. -/
@[expose]
def IsAtomSeparated (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ y ∉ B

/-- Definitional unfolding of `IsAtomSeparated`. -/
theorem isAtomSeparated_def (s : Set X) :
    IsAtomSeparated s =
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ y ∉ B) := rfl

/-- Characterization of `IsAtomSeparated` in terms of separating measurable sets. -/
@[simp, grind =]
theorem isAtomSeparated_iff {s : Set X} :
    IsAtomSeparated s ↔
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ y ∉ B := Iff.rfl

/-- Atom separation in terms of `measurableAtom`: distinct elements of `s` do not lie in each
other's measurable atom. -/
theorem isAtomSeparated_iff_measurableAtom {s : Set X} :
    IsAtomSeparated s ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → y ∉ measurableAtom x := by
  simp only [isAtomSeparated_iff, measurableAtom, mem_iInter, not_forall, exists_prop]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

/-- Atom separation is equivalent to injectivity of `measurableAtom` on `s`. -/
theorem isAtomSeparated_iff_injOn_measurableAtom {s : Set X} :
    IsAtomSeparated s ↔ s.InjOn measurableAtom := by
  rw [isAtomSeparated_iff_measurableAtom]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hne hyx ↦ hne ?_⟩
  · by_contra hne; exact h x hx y hy hne (hxy ▸ mem_measurableAtom_self y)
  · exact (h hy hx (measurableAtom_eq_of_mem hyx)).symm

/-- Every subset of a space with measurable singletons is atom-separated. -/
theorem isAtomSeparated_of_measurableSingletonClass [MeasurableSingletonClass X] (s : Set X) :
    IsAtomSeparated s := fun x _ _ _ hxy ↦
  ⟨{x}, measurableSet_singleton x, mem_singleton x, fun hy ↦ hxy (mem_singleton_iff.mp hy).symm⟩

/-- Monotonicity of atom separation under subset inclusion. -/
theorem IsAtomSeparated.mono {s t : Set X} (ht : IsAtomSeparated t) (hst : s ⊆ t) :
    IsAtomSeparated s := fun x hx y hy hne ↦ ht x (hst hx) y (hst hy) hne

/-- A subset `s ⊆ X` is *atom-unseparated* if it is contained in a single measurable atom. -/
@[expose] def IsAtomUnseparated (s : Set X) : Prop := ∃ a : X, s ⊆ measurableAtom a

/-- Definitional unfolding of `IsAtomUnseparated`. -/
theorem isAtomUnseparated_def (s : Set X) :
    IsAtomUnseparated s = (∃ a : X, s ⊆ measurableAtom a) := rfl

/-- Characterization of `IsAtomUnseparated` as containment in a single measurable atom. -/
@[simp, grind =] theorem isAtomUnseparated_iff {s : Set X} :
    IsAtomUnseparated s ↔ ∃ a : X, s ⊆ measurableAtom a := Iff.rfl

/-- A subset that is both atom-separated and atom-unseparated is a subsingleton. -/
theorem IsAtomSeparated.subsingleton_of_isAtomUnseparated {s : Set X}
    (hsep : IsAtomSeparated s) (hunsep : IsAtomUnseparated s) : s.Subsingleton := by
  obtain ⟨a, ha⟩ := hunsep
  exact fun _ hx _ hy ↦ (isAtomSeparated_iff_injOn_measurableAtom.mp hsep) hx hy
    ((measurableAtom_eq_of_mem (ha hx)).trans (measurableAtom_eq_of_mem (ha hy)).symm)

/-- Points in the same measurable atom have identical evaluation preimages for every measurable set
in the codomain. -/
theorem evalAt_preimage_eq_of_mem_measurableAtom {x y : X} (hxy : x ∈ measurableAtom y)
    {A : Set Y} (hA : MeasurableSet A) :
    MeasurableFunc.evalAt x ⁻¹' A = MeasurableFunc.evalAt y ⁻¹' A := by
  ext f; simp only [mem_preimage, MeasurableFunc.evalAt_apply]
  exact ⟨fun hfx ↦ measurableAtom_subset (f.measurable hA) hfx
      ((measurableAtom_eq_of_mem hxy).symm ▸ mem_measurableAtom_self y),
    fun hfy ↦ measurableAtom_subset (f.measurable hA) hfy hxy⟩

end Atoms

section SeparatedCylinders

/-- The family of *separated cylinders* in `MeasurableFunc X Y`, consisting of `∅` together with
all nonempty finite intersections `⋂ i ∈ I, evalAt i ⁻¹' A i` over nonempty atom-separated finite
coordinate sets `I : Finset X` with measurable, nonempty, proper factors `A i`. -/
@[expose]
def separatedCylinders (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    Set (Set (MeasurableFunc X Y)) :=
  insert ∅
    {S : Set (MeasurableFunc X Y) |
      ∃ (I : Finset X) (A : X → Set Y),
        I.Nonempty ∧ IsAtomSeparated (I : Set X) ∧
          (∀ i ∈ I, MeasurableSet (A i) ∧ (A i).Nonempty ∧ A i ≠ Set.univ) ∧
          S = ⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i}

/-- Definitional unfolding of `separatedCylinders`. -/
theorem separatedCylinders_def (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    separatedCylinders X Y =
      insert ∅
        {S : Set (MeasurableFunc X Y) |
          ∃ (I : Finset X) (A : X → Set Y),
            I.Nonempty ∧ IsAtomSeparated (I : Set X) ∧
              (∀ i ∈ I, MeasurableSet (A i) ∧ (A i).Nonempty ∧ A i ≠ Set.univ) ∧
              S = ⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i} := rfl

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The separated cylinders in `MeasurableFunc X Y` form a π-system. -/
theorem isPiSystem_separatedCylinders : IsPiSystem (separatedCylinders X Y) := by
  classical
  rintro S₁ hS₁ S₂ hS₂ hne
  rcases hS₁ with rfl | ⟨I₁, A₁, hI₁_ne, hI₁_sep, hA₁, rfl⟩; · simp at hne
  rcases hS₂ with rfl | ⟨I₂, A₂, _, hI₂_sep, hA₂, rfl⟩; · simp at hne
  obtain ⟨f₀, hf₀₁, hf₀₂⟩ := hne
  -- Step 1: Merge atom-equivalent coordinates from I₂ into I₁ and keep unaligned coordinates J₂.
  let J₂ : Finset X := I₂.filter fun j ↦ ∀ i ∈ I₁, j ∉ measurableAtom i
  let I : Finset X := I₁ ∪ J₂
  let D : X → Set Y := fun x ↦
    if x ∈ I₁ then A₁ x ∩ ⋂ (j ∈ I₂) (_ : j ∈ measurableAtom x), A₂ j else A₂ x
  refine Or.inr ⟨I, D, hI₁_ne.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · -- Step 2: Verify I is atom-separated.
    rw [isAtomSeparated_iff_measurableAtom]
    intro u hu v hv huv
    simp only [I, Finset.coe_union, mem_union, Finset.mem_coe] at hu hv
    rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
    · exact (isAtomSeparated_iff_measurableAtom.mp hI₁_sep) u hu₁ v hv₁ huv
    · exact (Finset.mem_filter.mp hv₂).2 u hu₁
    · intro hvu
      exact (Finset.mem_filter.mp hu₂).2 v hv₁
        ((measurableAtom_eq_of_mem hvu).symm ▸ mem_measurableAtom_self u)
    · exact (isAtomSeparated_iff_measurableAtom.mp hI₂_sep)
        u (Finset.mem_filter.mp hu₂).1 v (Finset.mem_filter.mp hv₂).1 huv
  · intro x hx
    simp only [I, Finset.mem_union] at hx
    by_cases hx₁ : x ∈ I₁
    · simp only [D, ite_true, hx₁]
      refine ⟨(hA₁ x hx₁).1.inter (Finset.measurableSet_biInter I₂ fun j hj ↦
          MeasurableSet.iInter fun _ ↦ (hA₂ j hj).1),
        ⟨f₀ x, mem_iInter₂.mp hf₀₁ x hx₁, mem_iInter₂.mpr fun j hj ↦ mem_iInter.mpr fun hjx ↦ ?_⟩,
        fun heq ↦ (hA₁ x hx₁).2.2 (Set.eq_univ_of_subset inter_subset_left heq)⟩
      have hfj : f₀ ∈ MeasurableFunc.evalAt j ⁻¹' A₂ j := mem_iInter₂.mp hf₀₂ j hj
      rwa [evalAt_preimage_eq_of_mem_measurableAtom hjx (hA₂ j hj).1] at hfj
    · simp only [D, ite_false, hx₁]
      exact hA₂ x (Finset.mem_filter.mp (hx.resolve_left hx₁)).1
  · ext f
    simp only [mem_inter_iff, mem_iInter, mem_preimage, MeasurableFunc.evalAt_apply]
    refine ⟨fun ⟨hf₁, hf₂⟩ x hx ↦ ?_, fun hf ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
    · simp only [I, Finset.mem_union] at hx
      by_cases hx₁ : x ∈ I₁
      · simp only [D, ite_true, hx₁]
        refine ⟨hf₁ x hx₁, mem_iInter₂.mpr fun j hj ↦ mem_iInter.mpr fun hjx ↦ ?_⟩
        have hfj : f ∈ MeasurableFunc.evalAt j ⁻¹' A₂ j := hf₂ j hj
        rwa [evalAt_preimage_eq_of_mem_measurableAtom hjx (hA₂ j hj).1] at hfj
      · simp only [D, ite_false, hx₁]
        exact hf₂ x (Finset.mem_filter.mp (hx.resolve_left hx₁)).1
    · have hfi := hf i (Finset.mem_union_left J₂ hi)
      simp only [D, ite_true, hi] at hfi; exact hfi.1
    · by_cases hex : ∃ i ∈ I₁, j ∈ measurableAtom i
      · obtain ⟨i, hi, hji⟩ := hex
        have hfi := hf i (Finset.mem_union_left J₂ hi)
        simp only [D, ite_true, hi] at hfi
        have hfij : f ∈ MeasurableFunc.evalAt i ⁻¹' A₂ j :=
          mem_iInter.mp (mem_iInter₂.mp hfi.2 j hj) hji
        rwa [← evalAt_preimage_eq_of_mem_measurableAtom hji (hA₂ j hj).1] at hfij
      · push Not at hex
        have hj_not_I₁ : j ∉ I₁ := fun hj₁ ↦ hex j hj₁ (mem_measurableAtom_self j)
        have hfj := hf j (Finset.mem_union_right I₁ (Finset.mem_filter.mpr ⟨hj, hex⟩))
        simp only [D, ite_false, hj_not_I₁] at hfj; exact hfj

/-- The separated cylinders generate the cylindrical σ-algebra on `MeasurableFunc X Y`. -/
theorem generateFrom_separatedCylinders :
    MeasurableSpace.generateFrom (separatedCylinders X Y) =
      (inferInstance : MeasurableSpace (MeasurableFunc X Y)) := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun x ↦ ?_)
  · rintro S (rfl | ⟨I, A, _, _, hA, rfl⟩)
    · exact MeasurableSet.empty
    · exact Finset.measurableSet_biInter I fun i hi ↦
        MeasurableFunc.measurable_evalAt i (hA i hi).1
  · rintro _ ⟨A, hA, rfl⟩
    by_cases hAne : A.Nonempty
    · by_cases hAuniv : A = Set.univ
      · rw [hAuniv, preimage_univ]; exact MeasurableSet.univ
      · refine measurableSet_generateFrom (Or.inr ⟨{x}, fun _ ↦ A,
          Finset.singleton_nonempty x, ?_, ?_, by simp⟩)
        · intro u hu v hv huv
          simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
          exact False.elim (huv (hu.trans hv.symm))
        · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨hA, hAne, hAuniv⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne, preimage_empty]
      exact @MeasurableSet.empty _ (generateFrom (separatedCylinders X Y))

end SeparatedCylinders

end MeasurableSpace

/-! ### 6. Halmos Thick-Subset Measure Transfer to MeasurableFunc -/

namespace MeasureTheory

section PiCoordSupport

open MeasurableSpace

/-- Every set measurable in the product σ-algebra `MeasurableSpace.pi` on `X → Y` depends on at
most countably many coordinates of `X`. -/
theorem exists_countable_coord_support_of_measurableSet_pi {X Y : Type*} [MeasurableSpace Y]
    {C : Set (X → Y)} (hC : MeasurableSet C) :
    ∃ S : Set X, S.Countable ∧ ∀ f g : X → Y, (∀ x ∈ S, f x = g x) → (f ∈ C ↔ g ∈ C) := by
  let G : Set (Set (X → Y)) :=
    {B | ∃ (x : X) (A : Set Y), MeasurableSet A ∧ Function.eval x ⁻¹' A = B}
  have hC_gen : MeasurableSet[generateFrom G] C := by
    rwa [← MeasurableSpace.pi_eq_generateFrom_projections]
  obtain ⟨D, hDG, hDcount, hDmeas⟩ := MeasurableSet.exists_countable_subset_generateFrom hC_gen
  choose xCoord ACoord _ hCoordEq using fun B (hB : B ∈ D) ↦ hDG hB
  let S : Set X := Set.range (fun B : D ↦ xCoord B.val B.property)
  have hScount : S.Countable := by
    have : Countable D := hDcount.to_subtype
    exact Set.countable_range _
  refine ⟨S, hScount, fun f g hfg ↦ ?_⟩
  have hagree : ∀ B ∈ D, (f ∈ B ↔ g ∈ B) := fun B hB ↦ by
    rw [← hCoordEq B hB]
    simp only [mem_preimage, Function.eval, hfg _ ⟨⟨B, hB⟩, rfl⟩]
  exact (MeasurableSpace.forall_generateFrom_mem_iff_mem_iff.mpr hagree) C hDmeas

end PiCoordSupport

section ThickTransfer

open MeasurableSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Whenever singletons in `X` are measurable and `Y` is nonempty, every nonempty
product-measurable subset of `X → Y` contains a measurable function `X → Y`. -/
theorem exists_measurable_mem_of_measurableSet_pi [MeasurableSingletonClass X] [Nonempty Y]
    {C : Set (X → Y)} (hC : MeasurableSet C) (hne : C.Nonempty) :
    ∃ f : X → Y, Measurable f ∧ f ∈ C := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨S, hScount, hSdep⟩ := exists_countable_coord_support_of_measurableSet_pi hC
  let g : X → Y := fun x ↦ if x ∈ S then f₀ x else y₀
  have hg_meas : Measurable g := by
    refine measurable_of_measurable_on_compl_countable S hScount ?_
    have hconst : (Sᶜ).domRestrict g = fun _ : (Sᶜ : Set X) ↦ y₀ := by
      ext ⟨x, hx⟩; exact ite_eq_right fun h ↦ False.elim (hx h)
    exact hconst ▸ measurable_const
  exact ⟨g, hg_meas, (hSdep g f₀ fun x hx ↦ by simp [g, hx]).mpr hf₀⟩

/-- Whenever singletons in `X` are measurable and `Y` is nonempty, the subset
`{f : X → Y | Measurable f}` is thick in `(X → Y, μ)` for every measure `μ`. -/
theorem isThickSubset_measurableFunc [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) : IsThickSubset μ {f : X → Y | Measurable f} := by
  intro C hC hCsub
  by_cases hne : C.Nonempty
  · obtain ⟨g, hg_meas, hgC⟩ := exists_measurable_mem_of_measurableSet_pi hC hne
    exact False.elim (hCsub hgC hg_meas)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- The canonical measure on `MeasurableFunc X Y` transferred from a measure `μ` on `X → Y` via
Halmos's thick-subset theorem. -/
@[expose]
noncomputable def Measure.toMeasurableFunc [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) : Measure (MeasurableFunc X Y) :=
  ((isThickSubset_measurableFunc μ).inducedMeasure).map (MeasurableFunc.toSubtypeEquiv X Y).symm

/-- On preimages of product-measurable sets `C ⊆ (X → Y)`, `Measure.toMeasurableFunc μ` agrees
with `μ`. -/
@[simp, grind =]
theorem Measure.toMeasurableFunc_preimage [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) {C : Set (X → Y)} (hC : MeasurableSet C) :
    Measure.toMeasurableFunc μ ((fun f : MeasurableFunc X Y ↦ (f : X → Y)) ⁻¹' C) = μ C := by
  rw [Measure.toMeasurableFunc,
    Measure.map_apply (MeasurableFunc.toSubtypeEquiv X Y).symm.measurable
      (MeasurableFunc.measurable_coe hC)]
  exact (isThickSubset_measurableFunc μ).inducedMeasure_preimage hC

/-- Pushing `Measure.toMeasurableFunc μ` forward along `MeasurableFunc X Y → (X → Y)` recovers
`μ`. -/
@[simp]
theorem Measure.map_coe_toMeasurableFunc [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) :
    (Measure.toMeasurableFunc μ).map (fun f : MeasurableFunc X Y ↦ (f : X → Y)) = μ := by
  ext C hC
  rw [Measure.map_apply MeasurableFunc.measurable_coe hC, Measure.toMeasurableFunc_preimage μ hC]

/-- The transferred measure of a probability measure on `X → Y` is a probability measure on
`MeasurableFunc X Y`. -/
instance Measure.isProbabilityMeasure_toMeasurableFunc [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Measure.toMeasurableFunc μ) :=
  ⟨by simpa only [preimage_univ] using
    (Measure.toMeasurableFunc_preimage μ MeasurableSet.univ).trans MeasureTheory.measure_univ⟩

/-- The transferred measure of a finite measure on `X → Y` is a finite measure on
`MeasurableFunc X Y`. -/
instance Measure.isFiniteMeasure_toMeasurableFunc [MeasurableSingletonClass X] [Nonempty Y]
    (μ : Measure (X → Y)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (Measure.toMeasurableFunc μ) :=
  ⟨by simpa only [preimage_univ] using
    (Measure.toMeasurableFunc_preimage μ MeasurableSet.univ).trans_lt (measure_lt_top μ univ)⟩

/-- Uniqueness of the transferred measure on `MeasurableFunc X Y`: any measure `ν` whose
pushforward along `MeasurableFunc X Y → (X → Y)` equals `μ` equals `Measure.toMeasurableFunc μ`. -/
theorem Measure.toMeasurableFunc_unique [MeasurableSingletonClass X] [Nonempty Y]
    {μ : Measure (X → Y)} {ν : Measure (MeasurableFunc X Y)}
    (hν : ν.map (fun f : MeasurableFunc X Y ↦ (f : X → Y)) = μ) :
    ν = Measure.toMeasurableFunc μ := by
  ext B hB
  have hB' : MeasurableSet[MeasurableSpace.comap
      (fun f : MeasurableFunc X Y ↦ (f : X → Y)) inferInstance] B := by
    rwa [MeasurableFunc.comap_coe_eq]
  rcases MeasurableSpace.measurableSet_comap.mp hB' with ⟨C, hC, rfl⟩
  rw [Measure.toMeasurableFunc_preimage μ hC, ← hν,
    Measure.map_apply MeasurableFunc.measurable_coe hC]

end ThickTransfer

end MeasureTheory

/-! ### 7. Concrete Nontrivial Witnesses -/

namespace MeasurableSpace

/-- Positive witness: on `Bool` with its discrete σ-algebra, `Set.univ` is atom-separated. -/
theorem isAtomSeparated_bool_univ : IsAtomSeparated (Set.univ : Set Bool) :=
  isAtomSeparated_of_measurableSingletonClass Set.univ

/-- Negative witness: on `Bool` with the indiscrete σ-algebra `⊥`, `Set.univ` is not
atom-separated. -/
theorem not_isAtomSeparated_bot_bool_univ : ¬ @IsAtomSeparated Bool ⊥ Set.univ := by
  intro hsep
  obtain ⟨B, hB, htrue, hfalse⟩ := hsep true (mem_univ true) false (mem_univ false) (by decide)
  rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
  · exact htrue
  · exact hfalse (mem_univ false)

/-- Companion witness: on `Bool` with the indiscrete σ-algebra `⊥`, `Set.univ` is
atom-unseparated. -/
theorem isAtomUnseparated_bot_bool_univ : @IsAtomUnseparated Bool ⊥ Set.univ := by
  refine ⟨true, fun x _ ↦ ?_⟩
  simp only [measurableAtom, mem_iInter]
  intro s htrue hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · exact False.elim htrue
  · exact mem_univ x

end MeasurableSpace

namespace MeasureTheory

/-- Concrete nontrivial witness for `Measure.toMeasurableFunc`: transferring the Dirac measure at
the indicator of a non-Borel subset of `ℝ` yields a probability measure `ν` on `MeasurableFunc ℝ ℝ`
that is not a Dirac mass at any single measurable function, while pushing forward to the original
Dirac mass on `ℝ → ℝ`. -/
theorem exists_nonDirac_toMeasurableFunc_prob_real :
    ∃ (f₀ : ℝ → ℝ) (ν : Measure (MeasurableSpace.MeasurableFunc ℝ ℝ)),
      ¬ Measurable f₀ ∧ IsProbabilityMeasure ν ∧
        ν.map (fun f : MeasurableSpace.MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ)) = Measure.dirac f₀ ∧
        ∀ g : MeasurableSpace.MeasurableFunc ℝ ℝ, ν ≠ Measure.dirac g := by
  obtain ⟨N, hN⟩ := MeasurableSpace.exists_not_measurableSet_real
  let f₀ : ℝ → ℝ := Set.indicator N (fun _ ↦ (1 : ℝ))
  have hf₀_not : ¬ Measurable f₀ := fun hf₀ ↦ by
    have hpre : f₀ ⁻¹' ({1} : Set ℝ) = N := by ext x; by_cases hx : x ∈ N <;> simp [f₀, hx]
    exact hN (hpre ▸ hf₀ (measurableSet_singleton 1))
  let μ : Measure (ℝ → ℝ) := Measure.dirac f₀
  refine ⟨f₀, Measure.toMeasurableFunc μ, hf₀_not, inferInstance,
    Measure.map_coe_toMeasurableFunc μ, fun g heq ↦ ?_⟩
  have hmap : Measure.dirac (g : ℝ → ℝ) = Measure.dirac f₀ := by
    have h1 := congrArg
      (Measure.map (fun f : MeasurableSpace.MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ))) heq
    rw [Measure.map_coe_toMeasurableFunc μ,
      Measure.map_dirac' MeasurableSpace.MeasurableFunc.measurable_coe] at h1
    exact h1.symm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, g x ≠ f₀ x := by
    by_contra hall; push Not at hall
    exact hf₀_not ((funext hall : (g : ℝ → ℝ) = f₀) ▸ g.measurable)
  let C : Set (ℝ → ℝ) := (fun h : ℝ → ℝ ↦ h x) ⁻¹' {f₀ x}
  have hC : MeasurableSet C := (measurable_pi_apply x) (measurableSet_singleton (f₀ x))
  have heval := congrArg (fun m : Measure (ℝ → ℝ) ↦ m C) hmap
  rw [Measure.dirac_apply' _ hC, Measure.dirac_apply' _ hC,
    indicator_of_notMem (hx : (g : ℝ → ℝ) ∉ C), indicator_of_mem (rfl : f₀ ∈ C)] at heval
  exact zero_ne_one heval

end MeasureTheory
