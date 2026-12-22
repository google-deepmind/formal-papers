module

public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Freudenthal
public import PaperLib.Topology.Compactification.Wallman
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Order.CompleteLattice.Defs
public import TauCeti.Topology.Compactification.OnePoint.Collapse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Small.Set
import Mathlib.Topology.InductiveDimension.Functions

/-!
# The Poset, Extremal Reflections, and Complete Semilattice of Hausdorff Compactifications

This module constructs the equivalence-quotient poset `TopologicalSpace.CompactificationClass` of
bundled Hausdorff compactifications of a topological space $X$, proves its `Small.{u}` reduction to
the universe of $X$, characterizes its greatest and least elements via the Stone--Čech and
Alexandroff one-point compactifications, builds nonempty diagonal Tychonoff suprema and
bounded-below infima, proves the complete-lattice criterion and locally compact `CompleteLattice`
instance, establishes strict separation on every infinite discrete space, and bridges the Wallman
and Freudenthal compactifications into `CompactificationClass` (culminating in the strict chain
$\mathbb{R}^+ < \widehat{\mathbb{R}} < \beta\mathbb{R}$).

## Main declarations

- `TopologicalSpace.CompactificationClass`, `TopologicalSpace.CompactificationClass.mk`,
  `TopologicalSpace.CompactificationClass.out`, `CompactificationClass.instPartialOrder`,
  `CompactificationClass.instSmall`: poset $\mathcal{K}(X)$ and universe-`u` smallness.
- `HausdorffCompactification.fromStoneCechHom`, `HausdorffCompactification.le_stoneCech`,
  `CompactificationClass.instOrderTop`: Stone--Čech maximality and $\top = [\beta X, \eta_X]$.
- `isHausdorffCompactification_onePointCoe`, `HausdorffCompactification.onePoint`,
  `HausdorffCompactification.onePointCollapse`, `HausdorffCompactification.toOnePointHom`,
  `HausdorffCompactification.onePoint_le`,
  `HausdorffCompactification.nonempty_equiv_onePoint_iff_singleton_remainder`,
  `CompactificationClass.instOrderBotOfWeaklyLocallyCompact`,
  `CompactificationClass.bot_eq_mk_onePoint`: Alexandroff minimality and singleton corona.
- `HausdorffCompactification.piDiagonal`, `HausdorffCompactification.piSup`,
  `HausdorffCompactification.le_piSup`, `HausdorffCompactification.piSup_le`,
  `CompactificationClass.exists_isLUB_of_nonempty`,
  `CompactificationClass.exists_isGLB_of_bddBelow`,
  `CompactificationClass.completeLatticeOfOrderBot`,
  `CompactificationClass.exists_completeLattice_iff_exists_bot`,
  `CompactificationClass.instCompleteLattice`,
  `CompactificationClass.onePoint_lt_stoneCech_of_infinite_discrete`: diagonal suprema, complete
  lattice criterion, locally compact `CompleteLattice`, and infinite discrete separation.
- `HausdorffCompactification.wallman`, `HausdorffCompactification.wallmanEquivStoneCech`,
  `CompactificationClass.mk_wallman_eq_top`, `HausdorffCompactification.freudenthal`,
  `HausdorffCompactification.freudenthalRealEquivEReal`,
  `CompactificationClass.onePoint_lt_freudenthal_real`,
  `CompactificationClass.freudenthal_lt_stoneCech_real`: Wallman and Freudenthal bridges and the
  strict chain on $\mathbb{R}$.
-/

@[expose] public section

namespace TopologicalSpace
open Filter Function Set Topology
open scoped Cardinal OnePoint

universe u v

/-! ### 1. The equivalence quotient poset `CompactificationClass X` -/

/-- The **poset of Hausdorff compactifications** $\mathcal{K}(X)$ of a topological space $X$,
formed as the antisymmetrization quotient of `HausdorffCompactification X` modulo mutual dominance
(equivalently, modulo compactification equivalence `HausdorffCompactification.Equiv`). -/
def CompactificationClass (X : Type u) [TopologicalSpace X] : Type (u + 1) :=
  Antisymmetrization (HausdorffCompactification X) (· ≤ ·)

namespace CompactificationClass
section PosetStructure
variable {X : Type u} [TopologicalSpace X]

/-- Partial order on `CompactificationClass X` induced by compactification dominance:
`mk C₂ ≤ mk C₁` holds if and only if `C₁` dominates `C₂` (`Nonempty (C₁.Hom C₂)`). -/
instance instPartialOrder : PartialOrder (CompactificationClass X) :=
  instPartialOrderAntisymmetrization

/-- Equivalence class `[C] : CompactificationClass X` of a bundled `HausdorffCompactification`. -/
def mk (C : HausdorffCompactification X) : CompactificationClass X :=
  toAntisymmetrization (· ≤ ·) C

theorem mk_def (C : HausdorffCompactification X) : mk C = toAntisymmetrization (· ≤ ·) C := rfl

/-- Chosen representative `HausdorffCompactification X` of an equivalence class `c`. -/
noncomputable def out (c : CompactificationClass X) : HausdorffCompactification X :=
  ofAntisymmetrization (· ≤ ·) c

theorem out_def (c : CompactificationClass X) : out c = ofAntisymmetrization (· ≤ ·) c := rfl

/-- Elimination principle for propositions on `CompactificationClass X`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected theorem ind {p : CompactificationClass X → Prop}
    (c : CompactificationClass X) (h : ∀ C : HausdorffCompactification X, p (mk C)) : p c :=
  Antisymmetrization.induction_on (· ≤ ·) c h

/-- The quotient projection `CompactificationClass.mk` is surjective. -/
theorem surjective_mk : Function.Surjective (mk (X := X)) := Quot.mk_surjective

@[simp, grind =] theorem mk_out (c : CompactificationClass X) : mk c.out = c :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) c

/-- Two representatives have the same class in `CompactificationClass X` if and only if they are
equivalent as Hausdorff compactifications (`Nonempty (C₁.Equiv C₂)`). -/
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification X} :
    mk C₁ = mk C₂ ↔ Nonempty (C₁.Equiv C₂) :=
  (toAntisymmetrization_eq (· ≤ ·) C₁ C₂).trans
    HausdorffCompactification.le_antisymm_iff_nonempty_equiv

/-- The chosen representative `(mk C).out` of `mk C` is equivalent to `C`. -/
theorem nonempty_equiv_out (C : HausdorffCompactification X) : Nonempty ((mk C).out.Equiv C) :=
  mk_eq_mk_iff.mp (mk_out (mk C))

/-- Dominance in `CompactificationClass X`: `mk C₂ ≤ mk C₁` if and only if there exists a morphism
of compactifications `C₁.Hom C₂` (`C₂ ≤ C₁`). -/
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification X} :
    mk C₂ ≤ mk C₁ ↔ Nonempty (C₁.Hom C₂) := Iff.rfl

@[simp, grind =] theorem mk_lt_mk_iff {C₁ C₂ : HausdorffCompactification X} :
    mk C₂ < mk C₁ ↔ Nonempty (C₁.Hom C₂) ∧ ¬ Nonempty (C₂.Hom C₁) := lt_iff_le_not_ge

/-- The quotient projection `CompactificationClass.mk` is monotone with respect to dominance. -/
@[gcongr, mono] theorem mk_mono : Monotone (mk (X := X)) := toAntisymmetrization_mono

@[grind =] theorem out_le_out_iff {c₁ c₂ : CompactificationClass X} : c₁.out ≤ c₂.out ↔ c₁ ≤ c₂ :=
  ofAntisymmetrization_le_ofAntisymmetrization_iff

@[simp, grind =] theorem out_lt_out_iff {c₁ c₂ : CompactificationClass X} :
    c₁.out < c₂.out ↔ c₁ < c₂ := ofAntisymmetrization_lt_ofAntisymmetrization_iff

/-- `CompactificationClass X` is nonempty if and only if $X$ is Tychonoff ($T_{3\frac{1}{2}}$). -/
@[simp, grind =] theorem nonempty_iff_t35Space : Nonempty (CompactificationClass X) ↔ T35Space X :=
  ⟨fun ⟨c⟩ ↦ c.out.isHausdorffCompactification_emb.t35Space, fun _ ↦ ⟨mk (.stoneCech X)⟩⟩

/-- If $X$ is not Tychonoff ($T_{3\frac{1}{2}}$), then `CompactificationClass X` is empty. -/
theorem isEmpty_of_not_t35Space (h : ¬ T35Space X) : IsEmpty (CompactificationClass X) :=
  not_nonempty_iff.mp (mt nonempty_iff_t35Space.mp h)

private noncomputable def stoneCechKernel (C : HausdorffCompactification X) :
    Setoid (StoneCech X) :=
  Setoid.ker C.isHausdorffCompactification_emb.stoneCechExtensionMap

private lemma nonempty_equiv_of_stoneCechKernel_eq {C₁ C₂ : HausdorffCompactification X}
    (hker : stoneCechKernel C₁ = stoneCechKernel C₂) : Nonempty (C₁.Equiv C₂) := by
  let q₁ := C₁.isHausdorffCompactification_emb.stoneCechExtensionMap
  let q₂ := C₂.isHausdorffCompactification_emb.stoneCechExtensionMap
  have hq₁ := C₁.isHausdorffCompactification_emb.isQuotientMap_stoneCechExtensionMap
  have hq₂ := C₂.isHausdorffCompactification_emb.isQuotientMap_stoneCechExtensionMap
  have hrel₁₂ : Function.FactorsThrough q₂ q₁ := fun z₁ z₂ h ↦ by
    have hm : stoneCechKernel C₁ z₁ z₂ := h; rwa [hker] at hm
  have hrel₂₁ : Function.FactorsThrough q₁ q₂ := fun z₁ z₂ h ↦ by
    have hm : stoneCechKernel C₂ z₁ z₂ := h; rwa [← hker] at hm
  let f₁₂ : C(C₁, C₂) := hq₁.lift q₂ hrel₁₂
  let f₂₁ : C(C₂, C₁) := hq₂.lift q₁ hrel₂₁
  have hcomm₁₂ (x : X) : f₁₂ (C₁.emb x) = C₂.emb x := by
    rw [← stoneCechExtend_stoneCechUnit C₁.continuous_emb x,
      ← stoneCechExtend_stoneCechUnit C₂.continuous_emb x]
    exact DFunLike.congr_fun (hq₁.lift_comp q₂ hrel₁₂) (stoneCechUnit x)
  have hcomm₂₁ (x : X) : f₂₁ (C₂.emb x) = C₁.emb x := by
    rw [← stoneCechExtend_stoneCechUnit C₂.continuous_emb x,
      ← stoneCechExtend_stoneCechUnit C₁.continuous_emb x]
    exact DFunLike.congr_fun (hq₂.lift_comp q₁ hrel₂₁) (stoneCechUnit x)
  exact ⟨HausdorffCompactification.equivOfHomOfHom ⟨f₁₂, hcomm₁₂⟩ ⟨f₂₁, hcomm₂₁⟩⟩

/-- **Universe smallness of `CompactificationClass X`**: `CompactificationClass X` is `Small.{u}`
for every topological space $X : \mathrm{Type}\ u$, embedding into `Setoid (StoneCech X)`. -/
instance instSmall : Small.{u} (CompactificationClass X) :=
  small_of_injective (β := Setoid (StoneCech X)) (f := fun c ↦ stoneCechKernel c.out)
    fun c₁ c₂ hEq ↦ by
      rw [← mk_out c₁, ← mk_out c₂, mk_eq_mk_iff]
      exact nonempty_equiv_of_stoneCechKernel_eq hEq
end PosetStructure
end CompactificationClass

/-! ### 2. Stone–Čech top element and Alexandroff one-point bottom element -/

namespace IsHausdorffCompactification
section StoneCechTop
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}

/-- Evaluation of `stoneCechExtensionMap` on `StoneCech X`. -/
theorem stoneCechExtensionMap_apply (hι : IsHausdorffCompactification ι) (z : StoneCech X) :
    hι.stoneCechExtensionMap z =
      (have := hι.compactSpace; have := hι.t2Space; stoneCechExtend hι.continuous z) := rfl

/-- The Stone--Čech extension `hι.stoneCechExtensionMap` extends $\iota$ along `stoneCechUnit`. -/
@[simp, grind =]
theorem stoneCechExtensionMap_stoneCechUnit (hι : IsHausdorffCompactification ι) (x : X) :
    hι.stoneCechExtensionMap (stoneCechUnit x) = ι x := by
  have := hι.compactSpace; have := hι.t2Space
  exact stoneCechExtend_stoneCechUnit hι.continuous x

@[simp] theorem stoneCechExtensionMap_comp_stoneCechUnit (hι : IsHausdorffCompactification ι) :
    (hι.stoneCechExtensionMap : StoneCech X → Y) ∘ stoneCechUnit = ι :=
  funext hι.stoneCechExtensionMap_stoneCechUnit

/-- **Universe-polymorphic Stone--Čech maximality**: for any Hausdorff compactification
$\iota : X \to Y$, there is a unique continuous map $q : \beta X \to Y$ satisfying
$q \circ \eta_X = \iota$. -/
theorem existsUnique_continuous_stoneCech_comp_eq (hι : IsHausdorffCompactification ι) :
    ∃! q : StoneCech X → Y, Continuous q ∧ q ∘ stoneCechUnit = ι := by
  have := hι.t35Space
  refine ⟨hι.stoneCechExtensionMap,
    ⟨hι.stoneCechExtensionMap.continuous, hι.stoneCechExtensionMap_comp_stoneCechUnit⟩,
    fun q ⟨hq, hcomm⟩ ↦ isHausdorffCompactification_stoneCechUnit.eq_of_continuous_comp_eq hι
      hq hι.stoneCechExtensionMap.continuous hcomm hι.stoneCechExtensionMap_comp_stoneCechUnit⟩
end StoneCechTop
end IsHausdorffCompactification
section StoneCechBundled
variable {X : Type u} [TopologicalSpace X] [T35Space X]

/-- Canonical morphism of Hausdorff compactifications from `HausdorffCompactification.stoneCech X`
to any bundled `C : HausdorffCompactification X`, given by `stoneCechExtend C.continuous_emb`. -/
noncomputable def HausdorffCompactification.fromStoneCechHom
    (C : HausdorffCompactification X) : (HausdorffCompactification.stoneCech X).Hom C :=
  ⟨C.isHausdorffCompactification_emb.stoneCechExtensionMap,
    C.isHausdorffCompactification_emb.stoneCechExtensionMap_stoneCechUnit⟩

@[simp, grind =]
theorem HausdorffCompactification.fromStoneCechHom_apply (C : HausdorffCompactification X)
    (z : StoneCech X) : C.fromStoneCechHom z = stoneCechExtend C.continuous_emb z := rfl

/-- The canonical morphism `C.fromStoneCechHom` sends `stoneCechUnit x` to `C.emb x`. -/
@[grind =]
theorem HausdorffCompactification.fromStoneCechHom_stoneCechUnit (C : HausdorffCompactification X)
    (x : X) : C.fromStoneCechHom (stoneCechUnit x) = C.emb x :=
  stoneCechExtend_stoneCechUnit C.continuous_emb x

/-- **Stone--Čech maximality** (bundled): every bundled Hausdorff compactification `C` of a
Tychonoff space $X$ is dominated by `HausdorffCompactification.stoneCech X`. -/
theorem HausdorffCompactification.le_stoneCech (C : HausdorffCompactification X) :
    C ≤ HausdorffCompactification.stoneCech X := ⟨C.fromStoneCechHom⟩

@[simp] theorem HausdorffCompactification.nonempty_hom_from_stoneCech
    (C : HausdorffCompactification X) :
    Nonempty ((HausdorffCompactification.stoneCech X).Hom C) := ⟨C.fromStoneCechHom⟩

/-- **Stone--Čech greatest element**: on a Tychonoff space $X$, `CompactificationClass X` has a
greatest element `⊤ = mk (.stoneCech X)`. -/
noncomputable instance CompactificationClass.instOrderTop :
    OrderTop (CompactificationClass X) where
  top := CompactificationClass.mk (.stoneCech X)
  le_top c := by induction c with | h C => exact C.le_stoneCech

theorem CompactificationClass.top_def :
    (⊤ : CompactificationClass X) = CompactificationClass.mk (.stoneCech X) := rfl

@[simp, grind =] theorem CompactificationClass.mk_stoneCech :
    CompactificationClass.mk (.stoneCech X) = (⊤ : CompactificationClass X) := rfl

/-- A compactification class `mk C` equals `⊤` if and only if `C` is equivalent to
`HausdorffCompactification.stoneCech X`. -/
theorem CompactificationClass.eq_top_iff_nonempty_equiv_stoneCech
    {C : HausdorffCompactification X} :
    CompactificationClass.mk C = ⊤ ↔ Nonempty (C.Equiv (.stoneCech X)) :=
  CompactificationClass.mk_eq_mk_iff

end StoneCechBundled

@[simp] theorem compactificationRemainder_onePointCoe {X : Type u} :
    compactificationRemainder ((↑) : X → OnePoint X) = {∞} := by
  rw [compactificationRemainder_def, OnePoint.compl_range_coe]
section AlexandroffOnePoint
variable {X : Type u} [TopologicalSpace X]

/-- When $X$ is a noncompact weakly locally compact Hausdorff space, the canonical inclusion
`(↑) : X → OnePoint X` into the Alexandroff one-point compactification is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_onePointCoe
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    IsHausdorffCompactification ((↑) : X → OnePoint X) :=
  ⟨inferInstance, inferInstance, OnePoint.isDenseEmbedding_coe⟩

variable (X) in
/-- The **Alexandroff one-point compactification** $X^+$ packaged as a bundled
`HausdorffCompactification X` for any noncompact weakly locally compact Hausdorff space $X$. -/
def HausdorffCompactification.onePoint
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    HausdorffCompactification X := ⟨OnePoint X, (↑), OnePoint.isDenseEmbedding_coe⟩

variable (X) in
@[simp] theorem HausdorffCompactification.emb_onePoint
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    (HausdorffCompactification.onePoint X).emb = ((↑) : X → OnePoint X) := rfl

@[grind =] theorem HausdorffCompactification.emb_onePoint_apply
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] (x : X) :
    (HausdorffCompactification.onePoint X).emb x = (x : OnePoint X) := rfl

@[simp] theorem HausdorffCompactification.remainder_onePoint
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    (HausdorffCompactification.onePoint X).remainder = ({∞} : Set (OnePoint X)) :=
  compactificationRemainder_onePointCoe

namespace HausdorffCompactification
/-- Canonical **Alexandroff collapse map** $c_C : C \to X^+$ specializing Layer 2's
`TauCeti.onePointCollapse C.emb id`, sending `C.emb x` to `(x : OnePoint X)` and collapsing
`C.remainder` to `∞`. -/
noncomputable def onePointCollapse (C : HausdorffCompactification X) : C → OnePoint X :=
  TauCeti.onePointCollapse C.emb _root_.id

theorem onePointCollapse_def (C : HausdorffCompactification X) :
    C.onePointCollapse = TauCeti.onePointCollapse C.emb _root_.id := rfl

@[simp, grind =] theorem onePointCollapse_emb (C : HausdorffCompactification X) (x : X) :
    C.onePointCollapse (C.emb x) = (x : OnePoint X) :=
  TauCeti.onePointCollapse_apply C.injective_emb _root_.id x

@[simp] theorem onePointCollapse_comp_emb (C : HausdorffCompactification X) :
    C.onePointCollapse ∘ C.emb = ((↑) : X → OnePoint X) := funext C.onePointCollapse_emb

@[simp, grind =] theorem onePointCollapse_of_mem_remainder (C : HausdorffCompactification X) {y : C}
    (hy : y ∈ C.remainder) : C.onePointCollapse y = ∞ :=
  TauCeti.onePointCollapse_of_notMem_range (C.mem_remainder_iff.mp hy)

@[simp, grind =] theorem onePointCollapse_eq_infty_iff (C : HausdorffCompactification X) {y : C} :
    C.onePointCollapse y = ∞ ↔ y ∈ C.remainder :=
  (TauCeti.onePointCollapse_eq_infty_iff C.injective_emb).trans C.mem_remainder_iff.symm

@[simp, grind =] theorem onePointCollapse_eq_coe_iff (C : HausdorffCompactification X) {y : C}
    {x : X} : C.onePointCollapse y = (x : OnePoint X) ↔ y = C.emb x := by
  rw [onePointCollapse_def, TauCeti.onePointCollapse_eq_coe_iff C.injective_emb]
  exact ⟨fun ⟨x', hx', hy⟩ ↦ hx' ▸ hy.symm, fun hy ↦ ⟨x, rfl, hy.symm⟩⟩

@[simp] theorem preimage_onePointCollapse_infty (C : HausdorffCompactification X) :
    C.onePointCollapse ⁻¹' ({∞} : Set (OnePoint X)) = C.remainder := by ext y; simp

@[simp] theorem preimage_onePointCollapse_image_coe (C : HausdorffCompactification X) (s : Set X) :
    C.onePointCollapse ⁻¹' ((↑) '' s : Set (OnePoint X)) = C.emb '' s := by
  rw [onePointCollapse_def,
    TauCeti.preimage_onePointCollapse C.injective_emb OnePoint.infty_notMem_image_coe,
    preimage_id, OnePoint.coe_injective.preimage_image]

/-- For a subset `W` of `OnePoint X` not containing `∞`, the preimage of `W` under
`C.onePointCollapse` is the image under `C.emb` of its trace in `X`. -/
theorem preimage_onePointCollapse_of_infty_notMem (C : HausdorffCompactification X)
    {W : Set (OnePoint X)} (hW : ∞ ∉ W) :
    C.onePointCollapse ⁻¹' W = C.emb '' (((↑) : X → OnePoint X) ⁻¹' W) := by
  rw [onePointCollapse_def, TauCeti.preimage_onePointCollapse C.injective_emb hW, preimage_id]

/-- Continuity of the Alexandroff collapse map $c_C : C \to X^+$ when $X$ is weakly locally
compact, deduced directly from `TauCeti.continuous_onePointCollapse`. -/
@[continuity, fun_prop]
theorem continuous_onePointCollapse [WeaklyLocallyCompactSpace X]
    (C : HausdorffCompactification X) : Continuous C.onePointCollapse := by
  have hloc : LocallyCompactSpace X :=
    C.isHausdorffCompactification_emb.locallyCompactSpace_iff_weaklyLocallyCompactSpace.mpr ‹_›
  exact TauCeti.continuous_onePointCollapse
    (C.isHausdorffCompactification_emb.isOpenEmbedding_iff_locallyCompactSpace.mpr hloc)
    isProperMap_id

/-- Canonical morphism of Hausdorff compactifications `C.Hom (.onePoint X)` collapsing `C.remainder`
onto `{∞}` on any noncompact weakly locally compact Hausdorff space $X$. -/
noncomputable def toOnePointHom [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) : C.Hom (.onePoint X) :=
  ⟨⟨C.onePointCollapse, C.continuous_onePointCollapse⟩, C.onePointCollapse_emb⟩

@[simp, grind =]
theorem toOnePointHom_apply [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) (y : C) : C.toOnePointHom y = C.onePointCollapse y := rfl

/-- **Alexandroff one-point minimality** (bundled): on a noncompact weakly locally compact
Hausdorff space $X$, `HausdorffCompactification.onePoint X` is dominated by every bundled Hausdorff
compactification `C` of $X$. -/
theorem onePoint_le [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) : HausdorffCompactification.onePoint X ≤ C :=
  ⟨C.toOnePointHom⟩

@[simp]
theorem nonempty_hom_to_onePoint [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) : Nonempty (C.Hom (.onePoint X)) := ⟨C.toOnePointHom⟩

/-- **Singleton-remainder characterization of the Alexandroff one-point compactification**: on a
noncompact weakly locally compact Hausdorff space $X$, a Hausdorff compactification `C` is
equivalent to `onePoint X` if and only if its remainder `C.remainder` is a singleton `{y₀}`. -/
theorem nonempty_equiv_onePoint_iff_singleton_remainder
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) :
    Nonempty (C.Equiv (.onePoint X)) ↔ ∃ y₀ : C, C.remainder = {y₀} := by
  constructor
  · rintro ⟨e⟩
    let z₀ : onePoint X := (∞ : OnePoint X)
    have hrem1 : (onePoint X).remainder = ({z₀} : Set (onePoint X)) := remainder_onePoint
    refine ⟨e.symm z₀, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr ?_)⟩
    · have hy' : e y ∈ (onePoint X).remainder := by
        rw [← e.toHom.preimage_remainder] at hy; exact hy
      have hinf : e y = z₀ := mem_singleton_iff.mp (hrem1 ▸ hy')
      rw [mem_singleton_iff, ← e.symm_apply_apply y, hinf]
    · rw [← e.toHom.preimage_remainder, mem_preimage, Equiv.coe_toHom, e.apply_symm_apply z₀, hrem1]
      exact mem_singleton z₀
  · rintro ⟨y₀, hrem⟩
    have hbij : Function.Bijective C.onePointCollapse := by
      refine ⟨fun y₁ y₂ hEq ↦ ?_, C.toOnePointHom.surjective⟩
      cases hz : C.onePointCollapse y₂ using OnePoint.rec with
      | infty =>
        have hy₁ : y₁ ∈ C.remainder := C.onePointCollapse_eq_infty_iff.mp (hEq.trans hz)
        have hy₂ : y₂ ∈ C.remainder := C.onePointCollapse_eq_infty_iff.mp hz
        rw [hrem] at hy₁ hy₂; exact hy₁.trans hy₂.symm
      | coe x =>
        exact (C.onePointCollapse_eq_coe_iff.mp (hEq.trans hz)).trans
          (C.onePointCollapse_eq_coe_iff.mp hz).symm
    let e : C ≃ₜ OnePoint X :=
      Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective _ hbij)
        C.continuous_onePointCollapse
    exact ⟨⟨e, C.onePointCollapse_emb⟩⟩

/-- Cardinality form of `nonempty_equiv_onePoint_iff_singleton_remainder`: `C` is equivalent to
`onePoint X` if and only if `Nat.card C.remainder = 1`. -/
theorem nonempty_equiv_onePoint_iff_natCard_remainder_eq_one
    [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (C : HausdorffCompactification X) :
    Nonempty (C.Equiv (.onePoint X)) ↔ Nat.card C.remainder = 1 := by
  rw [nonempty_equiv_onePoint_iff_singleton_remainder, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨y₀, hrem⟩ ↦ ⟨⟨y₀, hrem ▸ mem_singleton y₀⟩,
      fun ⟨z, hz⟩ ↦ Subtype.ext (mem_singleton_iff.mp (hrem ▸ hz))⟩,
    fun ⟨⟨y₀, hy₀⟩, hall⟩ ↦ ⟨y₀, Subset.antisymm
      (fun z hz ↦ mem_singleton_iff.mpr (congrArg Subtype.val (hall ⟨z, hz⟩)))
      (singleton_subset_iff.mpr hy₀)⟩⟩

end HausdorffCompactification

end AlexandroffOnePoint

/-! ### 3. Diagonal suprema, complete semilattice structure, and complete lattice criterion -/

namespace HausdorffCompactification
section DiagonalSup
variable {X : Type u} [TopologicalSpace X] {ι : Type u}

/-- Diagonal map $\Delta_\iota : X \to \prod_{i : \iota} C_i$ sending
$x \mapsto (C_i.\mathrm{emb}(x))_{i : \iota}$. -/
def piDiagonal (F : ι → HausdorffCompactification X) (x : X) (i : ι) : F i := (F i).emb x

@[simp, grind =] theorem piDiagonal_apply (F : ι → HausdorffCompactification X) (x : X) (i : ι) :
    piDiagonal F x i = (F i).emb x := rfl

/-- The diagonal map `piDiagonal F` into the product $\prod_{i : \iota} F_i$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_piDiagonal (F : ι → HausdorffCompactification X) : Continuous (piDiagonal F) :=
  continuous_pi fun i ↦ (F i).continuous_emb

/-- Corestricted diagonal map $\delta_\iota : X \to \overline{\Delta_\iota(X)}$ into the closure of
the diagonal inside the Tychonoff product $\prod_{i : \iota} C_i$. -/
def piDiagonalClosure (F : ι → HausdorffCompactification X) (x : X) :
    closure (Set.range (piDiagonal F)) := ⟨piDiagonal F x, subset_closure ⟨x, rfl⟩⟩

@[simp, grind =]
theorem coe_piDiagonalClosure_apply (F : ι → HausdorffCompactification X) (x : X) (i : ι) :
    (piDiagonalClosure F x : ∀ j : ι, F j) i = (F i).emb x := rfl

/-- The corestricted diagonal map `piDiagonalClosure F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_piDiagonalClosure (F : ι → HausdorffCompactification X) :
    Continuous (piDiagonalClosure F) := (continuous_piDiagonal F).subtype_mk _

/-- The corestricted diagonal map `piDiagonalClosure F` has dense range in
`closure (Set.range (piDiagonal F))`. -/
theorem denseRange_piDiagonalClosure (F : ι → HausdorffCompactification X) :
    DenseRange (piDiagonalClosure F) := by
  intro ⟨z, hz⟩; rw [closure_subtype]
  have himg : Subtype.val '' Set.range (piDiagonalClosure F) = Set.range (piDiagonal F) := by
    ext w; simp [piDiagonalClosure]
  rwa [himg]

/-- For a nonempty index type $\iota : \mathrm{Type}\ u$, the corestricted diagonal map into
$\overline{\Delta_\iota(X)} \subseteq \prod_{i : \iota} C_i$ is a dense topological embedding. -/
theorem isDenseEmbedding_piDiagonalClosure [Nonempty ι] (F : ι → HausdorffCompactification X) :
    IsDenseEmbedding (piDiagonalClosure F) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpr : Continuous (fun z : closure (Set.range (piDiagonal F)) ↦ (z : ∀ i, F i) i₀) :=
    (continuous_apply i₀).comp continuous_subtypeVal
  have hemb : IsEmbedding (piDiagonalClosure F) :=
    IsEmbedding.of_comp (continuous_piDiagonalClosure F) hpr (F i₀).isDenseEmbedding_emb.isEmbedding
  exact { hemb with dense := denseRange_piDiagonalClosure F }

/-- **Diagonal product supremum** $\bigsqcup_{i \in \iota} C_i$ of a nonempty `Type u`-indexed
family of bundled Hausdorff compactifications of $X$, realized as the closure of the diagonal inside
the Tychonoff product $\prod_{i : \iota} C_i$. -/
def piSup [Nonempty ι] (F : ι → HausdorffCompactification X) : HausdorffCompactification X :=
  have : CompactSpace (closure (Set.range (piDiagonal F))) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  ⟨closure (Set.range (piDiagonal F)), piDiagonalClosure F, isDenseEmbedding_piDiagonalClosure F⟩

@[simp] theorem emb_piSup [Nonempty ι] (F : ι → HausdorffCompactification X) :
    (piSup F).emb = piDiagonalClosure F := rfl

/-- Coordinate projection morphism `(piSup F).Hom (F i)` from the diagonal supremum to the $i$-th
factor. -/
def piSupProjHom [Nonempty ι] (F : ι → HausdorffCompactification X) (i : ι) :
    (piSup F).Hom (F i) :=
  ⟨⟨fun z : closure (Set.range (piDiagonal F)) ↦ z.val i,
    (continuous_apply i).comp continuous_subtypeVal⟩, fun _ ↦ rfl⟩

@[simp, grind =] theorem piSupProjHom_apply [Nonempty ι] (F : ι → HausdorffCompactification X)
    (i : ι) (z : closure (Set.range (piDiagonal F))) : piSupProjHom F i z = z.val i := rfl

/-- The diagonal supremum `piSup F` dominates each factor `F i`. -/
theorem le_piSup [Nonempty ι] (F : ι → HausdorffCompactification X) (i : ι) : F i ≤ piSup F :=
  ⟨piSupProjHom F i⟩

/-- Image of any compactification `W` under coordinate morphisms `q : ∀ i, W.Hom (F i)` lies in
the closure of the diagonal `Set.range (piDiagonal F)`. -/
theorem mem_closure_piDiagonal_of_hom {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} (q : ∀ i : ι, W.Hom (F i)) (w : W) :
    (fun i : ι ↦ q i w) ∈ closure (Set.range (piDiagonal F)) := by
  have hQ : Continuous (fun w' : W ↦ fun i : ι ↦ q i w') := continuous_pi fun i ↦ (q i).continuous
  have hdense : Set.range W.emb ⊆ (fun w' : W ↦ fun i : ι ↦ q i w') ⁻¹'
      closure (Set.range (piDiagonal F)) := by
    rintro _ ⟨x, rfl⟩
    exact subset_closure ⟨x, funext fun i ↦ ((q i).map_emb x).symm⟩
  have hcl : IsClosed ((fun w' : W ↦ fun i : ι ↦ q i w') ⁻¹'
      closure (Set.range (piDiagonal F))) := isClosed_closure.preimage hQ
  exact (W.denseRange_emb.closure_range ▸ hcl.closure_subset_iff.mpr hdense) (mem_univ w)

/-- Universal property morphism `W.Hom (piSup F)` induced by a family of morphisms
`q : ∀ i, W.Hom (F i)` into each factor. -/
def piSupLiftHom [Nonempty ι] {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} (q : ∀ i : ι, W.Hom (F i)) : W.Hom (piSup F) :=
  ⟨⟨fun w ↦ ⟨fun i ↦ q i w, mem_closure_piDiagonal_of_hom q w⟩,
    (continuous_pi fun i ↦ (q i).continuous).subtype_mk _⟩,
    fun x ↦ Subtype.ext <| funext fun i ↦ (q i).map_emb x⟩

@[simp, grind =] theorem coe_piSupLiftHom_apply [Nonempty ι] {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} (q : ∀ i : ι, W.Hom (F i)) (w : W) (i : ι) :
    (piSupLiftHom q w).val i = q i w := rfl

/-- `piSup F` is the least upper bound of `F` in the dominance preorder: `piSup F ≤ W` if and only
if `F i ≤ W` for every `i : ι`. -/
theorem piSup_le_iff [Nonempty ι] {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} : piSup F ≤ W ↔ ∀ i : ι, F i ≤ W :=
  ⟨fun h i ↦ (le_piSup F i).trans h, fun h ↦ ⟨piSupLiftHom fun i ↦ (h i).some⟩⟩

@[simp] theorem nonempty_hom_piSup_iff [Nonempty ι] {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} :
    Nonempty (W.Hom (piSup F)) ↔ ∀ i : ι, Nonempty (W.Hom (F i)) := piSup_le_iff

/-- Least-upper-bound elimination rule for `piSup F`. -/
theorem piSup_le [Nonempty ι] {F : ι → HausdorffCompactification X}
    {W : HausdorffCompactification X} (h : ∀ i : ι, F i ≤ W) : piSup F ≤ W :=
  piSup_le_iff.mpr h
end DiagonalSup
end HausdorffCompactification

namespace CompactificationClass
section SemilatticeAndLattice
variable {X : Type u} [TopologicalSpace X]

/-- For any nonempty `Type u`-indexed family `F : ι → HausdorffCompactification X`, `mk (piSup F)`
is the least upper bound of `{mk (F i) | i : ι}` in `CompactificationClass X`. -/
theorem isLUB_range_mk_piSup {ι : Type u} [Nonempty ι] (F : ι → HausdorffCompactification X) :
    IsLUB (Set.range fun i : ι ↦ mk (F i)) (mk (.piSup F)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact HausdorffCompactification.le_piSup F i
  · intro c hc; induction c with
    | h W => exact HausdorffCompactification.piSup_le fun i ↦ hc ⟨i, rfl⟩

/-- **Unconditional nonempty suprema**: in `CompactificationClass X` (for any topological space
$X$), every nonempty subset `S : Set (CompactificationClass X)` possesses a least upper bound,
constructed by shrinking `S` to `Type u` via `Small.{u}` and taking the diagonal Tychonoff
supremum. -/
theorem exists_isLUB_of_nonempty {S : Set (CompactificationClass X)} (hS : S.Nonempty) :
    ∃ c : CompactificationClass X, IsLUB S c := by
  have : Nonempty S := hS.to_subtype
  have : Nonempty (Shrink.{u} S) := ⟨equivShrink S ⟨hS.some, hS.some_mem⟩⟩
  let F : Shrink.{u} S → HausdorffCompactification X := fun j ↦ ((equivShrink S).symm j).val.out
  refine ⟨mk (.piSup F), ?_⟩
  have hrange : Set.range (fun j : Shrink.{u} S ↦ mk (F j)) = S := by
    ext c; simp only [F, mem_range, mk_out]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((equivShrink S).symm j).property,
      fun hc ↦ ⟨equivShrink S ⟨c, hc⟩, by simp⟩⟩
  simpa only [hrange] using isLUB_range_mk_piSup F

/-- **Bounded-below infima**: every bounded-below subset `S : Set (CompactificationClass X)`
possesses a greatest lower bound in `CompactificationClass X`. -/
theorem exists_isGLB_of_bddBelow {S : Set (CompactificationClass X)} (hS : BddBelow S) :
    ∃ c : CompactificationClass X, IsGLB S c := by
  obtain ⟨c, hc⟩ := exists_isLUB_of_nonempty (S := lowerBounds S) hS
  exact ⟨c, isLUB_lowerBounds.mp hc⟩

/-- Explicit `CompleteLattice` structure on `CompactificationClass X` induced by any `OrderBot`
instance on a Tychonoff space $X$, sharing the canonical `PartialOrder` of
`CompactificationClass X`. -/
@[instance_reducible]
noncomputable def completeLatticeOfOrderBot [T35Space X] [OrderBot (CompactificationClass X)] :
    CompleteLattice (CompactificationClass X) :=
  let supFn : SupSet (CompactificationClass X) :=
    ⟨fun S ↦
      have := Classical.propDecidable S.Nonempty
      if hS : S.Nonempty then (exists_isLUB_of_nonempty hS).choose else ⊥⟩
  have hlub : ∀ S : Set (CompactificationClass X), IsLUB S (supFn.sSup S) := fun S ↦ by
    classical
    change IsLUB S (if hS : S.Nonempty then (exists_isLUB_of_nonempty hS).choose else ⊥)
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte]; exact (exists_isLUB_of_nonempty hS).choose_spec
    · simp only [hS, ↓reduceDIte]; rw [Set.not_nonempty_iff_eq_empty.mp hS]; exact isLUB_empty
  { __ := @completeLatticeOfSup (CompactificationClass X) instPartialOrder supFn hlub
    top := ⊤, le_top := fun _ ↦ le_top, bot := ⊥, bot_le := fun _ ↦ bot_le }

/-- **Complete lattice criterion for $\mathcal{K}(X)$**: on a Tychonoff space $X$, the poset
`CompactificationClass X` admits a `CompleteLattice` structure extending its partial order if and
only if `CompactificationClass X` possesses a least element `⊥`. -/
theorem exists_completeLattice_iff_exists_bot [T35Space X] :
    (∃ L : CompleteLattice (CompactificationClass X), L.toPartialOrder = instPartialOrder) ↔
      ∃ b : CompactificationClass X, ∀ c : CompactificationClass X, b ≤ c := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨@Bot.bot _ L.toBot, fun c ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · have hle : @LE.le (CompactificationClass X) L.toPartialOrder.toLE (@Bot.bot _ L.toBot) c :=
      @OrderBot.bot_le _ L.toLE L.toOrderBot c
    have hEq := congrArg (fun P : PartialOrder (CompactificationClass X) ↦
      @LE.le _ P.toLE (@Bot.bot _ L.toBot) c) hL
    exact hEq ▸ hle
  · let ob : OrderBot (CompactificationClass X) := { bot := b, bot_le := hb }
    exact ⟨@completeLatticeOfOrderBot X _ _ ob, rfl⟩

/-- When $X$ is already compact and Hausdorff, `CompactificationClass X` has a unique element
`mk (.id X)`. -/
noncomputable instance instUniqueOfCompactSpace [CompactSpace X] [T2Space X] :
    Unique (CompactificationClass X) where
  default := mk (.id X)
  uniq c := by induction c with | h C => exact mk_eq_mk_iff.mpr ⟨C.equivId⟩

/-- On a compact Hausdorff space $X$, `CompactificationClass X` is a `Subsingleton`. -/
theorem subsingleton_of_compactSpace [CompactSpace X] [T2Space X] :
    Subsingleton (CompactificationClass X) := inferInstance

/-- Unified `OrderBot` on `CompactificationClass X` for any weakly locally compact Hausdorff space
$X$ (equal to `mk (.id X)` when $X$ is compact and `mk (.onePoint X)` when $X$ is noncompact),
shared definitionally with `instCompleteLattice`. -/
@[instance_reducible]
noncomputable def instOrderBotOfWeaklyLocallyCompact [WeaklyLocallyCompactSpace X] [T2Space X] :
    OrderBot (CompactificationClass X) where
  bot :=
    have := Classical.propDecidable (CompactSpace X)
    if hcomp : CompactSpace X then (have := hcomp; mk (.id X))
    else (have : NoncompactSpace X := not_compactSpace_iff.mp hcomp; mk (.onePoint X))
  bot_le c := by
    classical
    by_cases hcomp : CompactSpace X
    · simp only [hcomp, ↓reduceDIte]
      have : Subsingleton (CompactificationClass X) := inferInstance
      exact (Subsingleton.elim _ c).le
    · simp only [hcomp, ↓reduceDIte]
      have : NoncompactSpace X := not_compactSpace_iff.mp hcomp
      induction c with | h C => exact C.onePoint_le

attribute [instance] instOrderBotOfWeaklyLocallyCompact

/-- **Complete lattice of Hausdorff compactifications on locally compact Hausdorff spaces**: when
$X$ is weakly locally compact and Hausdorff (equivalently, locally compact and Hausdorff),
`CompactificationClass X` forms a `CompleteLattice` sharing its canonical partial order. -/
noncomputable instance instCompleteLattice [WeaklyLocallyCompactSpace X] [T2Space X] :
    CompleteLattice (CompactificationClass X) :=
  have : T35Space X := OnePoint.isOpenEmbedding_coe.isEmbedding.t35Space
  completeLatticeOfOrderBot

/-- On a compact Hausdorff space $X$, the least element `⊥` of `CompactificationClass X` is
`mk (.id X)`. -/
theorem bot_eq_mk_id [CompactSpace X] [T2Space X] :
    (⊥ : CompactificationClass X) = mk (.id X) := by
  have hcomp : CompactSpace X := inferInstance
  change (have := Classical.propDecidable (CompactSpace X)
    if hcomp : CompactSpace X then (have := hcomp; mk (.id X))
    else (have : NoncompactSpace X := not_compactSpace_iff.mp hcomp; mk (.onePoint X))) = _
  simp only [hcomp, ↓reduceDIte]

/-- On a noncompact weakly locally compact Hausdorff space $X$, the least element `⊥` of
`CompactificationClass X` is the Alexandroff one-point compactification `mk (.onePoint X)`. -/
theorem bot_eq_mk_onePoint [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    (⊥ : CompactificationClass X) = mk (.onePoint X) := by
  have hcomp : ¬ CompactSpace X := not_compactSpace_iff.mpr inferInstance
  change (have := Classical.propDecidable (CompactSpace X)
    if hcomp : CompactSpace X then (have := hcomp; mk (.id X))
    else (have : NoncompactSpace X := not_compactSpace_iff.mp hcomp; mk (.onePoint X))) = _
  simp only [hcomp, ↓reduceDIte]

@[simp, grind =] theorem mk_onePoint [WeaklyLocallyCompactSpace X] [T2Space X] [NoncompactSpace X] :
    mk (.onePoint X) = (⊥ : CompactificationClass X) :=
  bot_eq_mk_onePoint.symm

/-- On a noncompact weakly locally compact Hausdorff space $X$, a compactification class equals `⊥`
if and only if its remainder is a singleton. -/
theorem mk_eq_bot_iff_singleton_remainder [WeaklyLocallyCompactSpace X] [T2Space X]
    [NoncompactSpace X] {C : HausdorffCompactification X} :
    mk C = (⊥ : CompactificationClass X) ↔ ∃ y₀ : C, C.remainder = {y₀} := by
  rw [bot_eq_mk_onePoint]
  exact mk_eq_mk_iff.trans C.nonempty_equiv_onePoint_iff_singleton_remainder

/-- Every infinite discrete topological space is noncompact. -/
scoped instance instNoncompactSpaceOfInfiniteDiscrete
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [Infinite D] : NoncompactSpace D :=
  noncompactSpace_of_neBot <| by simp only [Filter.cocompact_eq_cofinite, Filter.cofinite_neBot]

private lemma mem_stoneCech_remainder_of_injective_mapClusterPt
    {D : Type u} [TopologicalSpace D] [DiscreteTopology D] {g : ℕ → D} (hg : Function.Injective g)
    {z : HausdorffCompactification.stoneCech D}
    (hz : MapClusterPt z atTop (fun n ↦ (HausdorffCompactification.stoneCech D).emb (g n))) :
    z ∈ (HausdorffCompactification.stoneCech D).remainder := by
  rw [HausdorffCompactification.mem_remainder_iff]; rintro ⟨d, rfl⟩
  have hopen : IsOpen ({(HausdorffCompactification.stoneCech D).emb d} :
      Set (HausdorffCompactification.stoneCech D)) := by
    have hopenEmb : Topology.IsOpenEmbedding (HausdorffCompactification.stoneCech D).emb :=
      (HausdorffCompactification.stoneCech D).isHausdorffCompactification_emb
        |>.isOpenEmbedding_iff_locallyCompactSpace.mpr inferInstance
    simpa only [image_singleton] using hopenEmb.isOpenMap {d} (isOpen_discrete {d})
  have hfreq := frequently_atTop.mp (hz.frequently (hopen.mem_nhds (mem_singleton _)))
  obtain ⟨n₁, -, h₁⟩ := hfreq 0
  obtain ⟨n₂, hn₂, h₂⟩ := hfreq (n₁ + 1)
  have hinj := (HausdorffCompactification.stoneCech D).injective_emb (h₁.trans h₂.symm)
  have hnn : n₁ = n₂ := hg hinj
  omega

/-- On an infinite discrete space $D$, the corona of `StoneCech D` is not a singleton: extending the
even/odd indicator along `Infinite.natEmbedding D` into `Bool` produces two distinct corona cluster
points with values `true` and `false`. -/
theorem not_nonempty_stoneCech_equiv_onePoint_of_infinite_discrete
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    ¬ Nonempty ((HausdorffCompactification.stoneCech D).Equiv (.onePoint D)) := by
  intro ⟨e⟩
  let βD := HausdorffCompactification.stoneCech D
  obtain ⟨y₀, hrem⟩ := (βD.nonempty_equiv_onePoint_iff_singleton_remainder).mp ⟨e⟩
  classical
  let embN : ℕ ↪ D := Infinite.natEmbedding D
  let A : Set D := Set.range fun n : ℕ ↦ embN (2 * n)
  let f : D → Bool := fun d ↦ if d ∈ A then true else false
  let bf : βD → Bool := stoneCechExtend (continuous_of_discreteTopology (f := f))
  have hbf_cont : Continuous bf :=
    continuous_stoneCechExtend (continuous_of_discreteTopology (f := f))
  let u₀ : ℕ → βD := fun n ↦ βD.emb (embN (2 * n))
  let u₁ : ℕ → βD := fun n ↦ βD.emb (embN (2 * n + 1))
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u₀)
    (le_principal_iff.mpr univ_mem)
  obtain ⟨z₁, -, hz₁⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u₁)
    (le_principal_iff.mpr univ_mem)
  have hz₀_rem : z₀ ∈ βD.remainder := mem_stoneCech_remainder_of_injective_mapClusterPt
    (fun _ _ h ↦ by have := embN.injective h; omega) hz₀
  have hz₁_rem : z₁ ∈ βD.remainder := mem_stoneCech_remainder_of_injective_mapClusterPt
    (fun _ _ h ↦ by have := embN.injective h; omega) hz₁
  have hval₀ : bf z₀ = true :=
    isClosed_singleton.mem_of_mapClusterPt (hz₀.continuousAt_comp hbf_cont.continuousAt) <|
      Filter.Eventually.of_forall fun n ↦ by
        have hA : embN (2 * n) ∈ A := ⟨n, rfl⟩
        change stoneCechExtend _ (stoneCechUnit (embN (2 * n))) = true
        rw [stoneCechExtend_stoneCechUnit]; simp [f, hA]
  have hval₁ : bf z₁ = false :=
    isClosed_singleton.mem_of_mapClusterPt (hz₁.continuousAt_comp hbf_cont.continuousAt) <|
      Filter.Eventually.of_forall fun n ↦ by
        have hA : embN (2 * n + 1) ∉ A := fun ⟨m, hm⟩ ↦ by have := embN.injective hm; omega
        change stoneCechExtend _ (stoneCechUnit (embN (2 * n + 1))) = false
        rw [stoneCechExtend_stoneCechUnit]; simp [f, hA]
  have hz₀_eq : z₀ = y₀ := mem_singleton_iff.mp (hrem ▸ hz₀_rem)
  have hz₁_eq : z₁ = y₀ := mem_singleton_iff.mp (hrem ▸ hz₁_rem)
  exact Bool.noConfusion
    (hval₀.symm.trans ((congrArg bf (hz₀_eq.trans hz₁_eq.symm)).trans hval₁))

/-- **Strict separation on infinite discrete spaces**: for every infinite discrete space $D$ (such
as $\mathbb{N}$), `[D⁺, ι_∞] < [βD, η_D]` strictly in `CompactificationClass D`, so
`CompactificationClass D` is `[Nontrivial]`. -/
theorem onePoint_lt_stoneCech_of_infinite_discrete
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    mk (.onePoint D) < mk (.stoneCech D) :=
  lt_of_le_of_ne (HausdorffCompactification.onePoint D).le_stoneCech fun hEq ↦
    not_nonempty_stoneCech_equiv_onePoint_of_infinite_discrete D (mk_eq_mk_iff.mp hEq.symm)

/-- For every infinite discrete space $D$, the compactification poset `CompactificationClass D` is
`[Nontrivial]`. -/
instance instNontrivialOfInfiniteDiscrete
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [Infinite D] :
    Nontrivial (CompactificationClass D) :=
  ⟨⟨mk (.onePoint D), mk (.stoneCech D), (onePoint_lt_stoneCech_of_infinite_discrete D).ne⟩⟩
end SemilatticeAndLattice
end CompactificationClass

/-! ### 4. Wallman and Freudenthal bridges in `CompactificationClass` -/
section WallmanBridge
variable {X : Type u} [TopologicalSpace X] [NormalSpace X] [T1Space X]

/-- On a normal $T_1$ ($T_4$) space $X$, `wallmanUnit : X → WallmanSpace X` is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_wallmanUnit :
    IsHausdorffCompactification (wallmanUnit : X → WallmanSpace X) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_wallmanUnit⟩

variable (X) in
/-- The **Wallman compactification** $(wX, \omega_X)$ packaged as a bundled
`HausdorffCompactification X` on any normal $T_1$ ($T_4$) space $X$. -/
def HausdorffCompactification.wallman : HausdorffCompactification X :=
  ⟨WallmanSpace X, wallmanUnit, isDenseEmbedding_wallmanUnit⟩

variable (X) in
@[simp] theorem HausdorffCompactification.emb_wallman :
    (HausdorffCompactification.wallman X).emb = (wallmanUnit : X → WallmanSpace X) := rfl

@[grind =] theorem HausdorffCompactification.emb_wallman_apply (x : X) :
    (HausdorffCompactification.wallman X).emb x = wallmanUnit x := rfl

/-- Canonical equivalence of Hausdorff compactifications `(wallman X).Equiv (.stoneCech X)` on a
normal $T_1$ space $X$, induced by `wallmanHomeomorphStoneCech`. -/
noncomputable def HausdorffCompactification.wallmanEquivStoneCech :
    (HausdorffCompactification.wallman X).Equiv (.stoneCech X) :=
  ⟨wallmanHomeomorphStoneCech, wallmanHomeomorphStoneCech_wallmanUnit⟩

@[simp, grind =] theorem HausdorffCompactification.wallmanEquivStoneCech_apply
    (U : WallmanSpace X) :
    HausdorffCompactification.wallmanEquivStoneCech U = wallmanHomeomorphStoneCech U := rfl

@[simp, grind =] theorem HausdorffCompactification.wallmanEquivStoneCech_symm_apply
    (z : StoneCech X) : (HausdorffCompactification.wallmanEquivStoneCech (X := X)).symm z =
      wallmanHomeomorphStoneCech.symm z := rfl

/-- In `CompactificationClass X`, the Wallman compactification of a normal $T_1$ space coincides
with the greatest element `⊤ = mk (.stoneCech X)`. -/
@[simp, grind =] theorem CompactificationClass.mk_wallman_eq_top :
    CompactificationClass.mk (.wallman X) = (⊤ : CompactificationClass X) :=
  CompactificationClass.mk_eq_mk_iff.mpr ⟨HausdorffCompactification.wallmanEquivStoneCech⟩

end WallmanBridge
section FreudenthalBridge
variable {X : Type u} [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
  [SigmaCompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- On a preconnected, locally connected, $\sigma$-compact, weakly locally compact Hausdorff space
$X$, `FreudenthalEndSpace.inl : X → FreudenthalEndSpace X` is a Hausdorff compactification. -/
theorem isHausdorffCompactification_freudenthalInl :
    IsHausdorffCompactification (FreudenthalEndSpace.inl : X → FreudenthalEndSpace X) :=
  ⟨inferInstance, inferInstance, FreudenthalEndSpace.isDenseEmbedding_inl⟩

variable (X) in
/-- The **Freudenthal end compactification** $(\widehat{X}, \iota_X)$ packaged as a bundled
`HausdorffCompactification X` on a preconnected, locally connected, $\sigma$-compact, weakly locally
compact Hausdorff space $X$. -/
noncomputable def HausdorffCompactification.freudenthal : HausdorffCompactification X :=
  ⟨FreudenthalEndSpace X, FreudenthalEndSpace.inl, FreudenthalEndSpace.isDenseEmbedding_inl⟩

variable (X) in
@[simp] theorem HausdorffCompactification.emb_freudenthal :
    (HausdorffCompactification.freudenthal X).emb =
      (FreudenthalEndSpace.inl : X → FreudenthalEndSpace X) := rfl

@[grind =] theorem HausdorffCompactification.emb_freudenthal_apply (x : X) :
    (HausdorffCompactification.freudenthal X).emb x = FreudenthalEndSpace.inl x := rfl

/-- Canonical homeomorphism between the space of ends `TauCeti.EndComponents X` and the corona
`(HausdorffCompactification.freudenthal X).remainder`. -/
noncomputable def HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder :
    TauCeti.EndComponents X ≃ₜ (HausdorffCompactification.freudenthal X).remainder :=
  FreudenthalEndSpace.endComponentsHomeomorphRemainder

@[simp, grind =] theorem HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder_coe
    (e : TauCeti.EndComponents X) :
    (HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder e).val =
      FreudenthalEndSpace.inr e := rfl

/-- Compactness of the Freudenthal remainder `(freudenthal X).remainder`. -/
instance HausdorffCompactification.compactSpace_freudenthalRemainder :
    CompactSpace (HausdorffCompactification.freudenthal X).remainder :=
  (HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder (X := X)).compactSpace

/-- Total disconnectedness of the Freudenthal remainder `(freudenthal X).remainder`. -/
instance HausdorffCompactification.totallyDisconnectedSpace_freudenthalRemainder :
    TotallyDisconnectedSpace (HausdorffCompactification.freudenthal X).remainder :=
  (HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder
    (X := X)).totallyDisconnectedSpace

/-- Zero-dimensionality of the Freudenthal remainder `(freudenthal X).remainder`. -/
theorem HausdorffCompactification.zeroDimensionalSpace_freudenthalRemainder :
    ZeroDimensionalSpace (HausdorffCompactification.freudenthal X).remainder :=
  ((HausdorffCompactification.endComponentsHomeomorphFreudenthalRemainder
    (X := X)).hasSmallInductiveDimensionLT 1).mp inferInstance

end FreudenthalBridge

section RealChain

/-- Canonical `IsHausdorffCompactification` instance for `((↑) : ℝ → EReal)`. -/
theorem isHausdorffCompactification_coe_real_ereal :
    IsHausdorffCompactification ((↑) : ℝ → EReal) :=
  (isHausdorffCompactification_freudenthalInl (X := ℝ)).comp_homeomorph
    freudenthalRealHomeomorphEReal

/-- The extended real line `EReal = [-∞, +∞]` packaged as a bundled
`HausdorffCompactification ℝ`. -/
noncomputable def HausdorffCompactification.ereal : HausdorffCompactification ℝ :=
  HausdorffCompactification.ofIsHausdorffCompactification isHausdorffCompactification_coe_real_ereal

@[simp, grind =] theorem HausdorffCompactification.emb_ereal_apply (x : ℝ) :
    HausdorffCompactification.ereal.emb x = (x : EReal) := rfl

/-- Canonical equivalence of Hausdorff compactifications `(freudenthal ℝ).Equiv .ereal`,
witnessed by `freudenthalRealHomeomorphEReal`. -/
noncomputable def HausdorffCompactification.freudenthalRealEquivEReal :
    (HausdorffCompactification.freudenthal ℝ).Equiv .ereal :=
  ⟨freudenthalRealHomeomorphEReal, freudenthalRealHomeomorphEReal_inl⟩

@[simp] theorem CompactificationClass.mk_freudenthal_real_eq_mk_ereal :
    CompactificationClass.mk (.freudenthal ℝ) = CompactificationClass.mk .ereal :=
  CompactificationClass.mk_eq_mk_iff.mpr ⟨HausdorffCompactification.freudenthalRealEquivEReal⟩

/-- **Strict lower link on $\mathbb{R}$**: `[ℝ⁺] < [ℝ̂]` strictly in `CompactificationClass ℝ`, as
`freudenthal ℝ` has a two-point remainder `{+∞, -∞}` whereas `onePoint ℝ` has a singleton
remainder. -/
theorem CompactificationClass.onePoint_lt_freudenthal_real :
    CompactificationClass.mk (.onePoint ℝ) < CompactificationClass.mk (.freudenthal ℝ) := by
  refine lt_of_le_of_ne (HausdorffCompactification.freudenthal ℝ).onePoint_le fun hEq ↦ ?_
  have h1 := ((HausdorffCompactification.freudenthal ℝ
      ).nonempty_equiv_onePoint_iff_natCard_remainder_eq_one).mp
      (CompactificationClass.mk_eq_mk_iff.mp hEq.symm)
  have h2 : Nat.card (HausdorffCompactification.freudenthal ℝ).remainder = 2 :=
    FreudenthalEndSpace.natCard_compl_range_inl_real
  omega

private noncomputable def sinIcc (x : ℝ) : Set.Icc (-1 : ℝ) 1 := ⟨Real.sin x, Real.sin_mem_Icc x⟩

private lemma not_exists_continuous_ereal_comp_eq_sinIcc :
    ¬ ∃ F : EReal → Set.Icc (-1 : ℝ) 1, Continuous F ∧ ∀ x : ℝ, F (x : EReal) = sinIcc x := by
  rintro ⟨F, hF_cont, hF_ext⟩
  have ha : Tendsto (fun n : ℕ ↦ ((2 * Real.pi * (n : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have hb : Tendsto (fun n : ℕ ↦ ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : EReal))
      atTop (𝓝 ⊤) := EReal.tendsto_coe_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hFa := ((continuous_subtypeVal.comp hF_cont).continuousAt.tendsto).comp ha
  have hFb := ((continuous_subtypeVal.comp hF_cont).continuousAt.tendsto).comp hb
  have hFa0 : ((Subtype.val ∘ F) ∘ fun n : ℕ ↦ ((2 * Real.pi * (n : ℝ) : ℝ) : EReal)) =
      fun _ ↦ 0 := by
    ext n; simp only [comp_apply, hF_ext]
    change Real.sin (2 * Real.pi * (n : ℝ)) = 0
    have hmul : 2 * Real.pi * (n : ℝ) = 0 + (n : ℝ) * (2 * Real.pi) := by ring
    rw [hmul, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hFb1 : ((Subtype.val ∘ F) ∘
      fun n : ℕ ↦ ((2 * Real.pi * (n : ℝ) + Real.pi / 2 : ℝ) : EReal)) = fun _ ↦ 1 := by
    ext n; simp only [comp_apply, hF_ext]
    change Real.sin (2 * Real.pi * (n : ℝ) + Real.pi / 2) = 1
    have hmul : 2 * Real.pi * (n : ℝ) + Real.pi / 2 = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by
      ring
    rw [hmul, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [hFa0] at hFa; rw [hFb1] at hFb
  linarith [tendsto_nhds_unique hFa tendsto_const_nhds, tendsto_nhds_unique hFb tendsto_const_nhds]

/-- **Strict upper link on $\mathbb{R}$**: `[ℝ̂] < [βℝ]` strictly in `CompactificationClass ℝ`, as
the bounded oscillatory function $\sin : \mathbb{R} \to [-1, 1]$ extends continuously to
`StoneCech ℝ` but not to `FreudenthalEndSpace ℝ ≃ₜ EReal`. -/
theorem CompactificationClass.freudenthal_lt_stoneCech_real :
    CompactificationClass.mk (.freudenthal ℝ) < CompactificationClass.mk (.stoneCech ℝ) := by
  refine lt_of_le_of_ne (HausdorffCompactification.freudenthal ℝ).le_stoneCech fun hEq ↦ ?_
  obtain ⟨e⟩ := CompactificationClass.mk_eq_mk_iff.mp
    (CompactificationClass.mk_freudenthal_real_eq_mk_ereal.symm.trans hEq)
  have hsin_cont : Continuous sinIcc := Real.continuous_sin.subtype_mk _
  refine not_exists_continuous_ereal_comp_eq_sinIcc
    ⟨stoneCechExtend hsin_cont ∘ e, (continuous_stoneCechExtend hsin_cont).comp e.toHom.continuous,
      fun x ↦ ?_⟩
  change stoneCechExtend hsin_cont (e (HausdorffCompactification.ereal.emb x)) = sinIcc x
  rw [e.apply_emb, HausdorffCompactification.emb_stoneCech, stoneCechExtend_stoneCechUnit]

/-- **Strict three-element compactification chain on $\mathbb{R}$**:
`[ℝ⁺] < [ℝ̂] < [βℝ]` strictly in `CompactificationClass ℝ`. -/
theorem CompactificationClass.strict_chain_real :
    CompactificationClass.mk (.onePoint ℝ) < CompactificationClass.mk (.freudenthal ℝ) ∧
      CompactificationClass.mk (.freudenthal ℝ) < CompactificationClass.mk (.stoneCech ℝ) :=
  ⟨onePoint_lt_freudenthal_real, freudenthal_lt_stoneCech_real⟩
end RealChain
end TopologicalSpace
