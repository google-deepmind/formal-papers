module

public import PaperLib.AlgebraicTopology.Homotopy.PointedRetract
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic

import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel

/-!
# CW Complex Structure, Homotopy Extension, and Homotopy Invariance for Wedge Sums

Point-set embeddings, basepoint homotopy extension properties (HEP), canonical structural
homeomorphisms, finite CW complex structures, and pointed/unpointed homotopy invariance of the
wedge sum `TauCeti.WedgeSum x`.

## Main declarations

- **Embeddings and HEP**: `isClosed_base`, `isClosedEmbedding_incl`, `isClosed_range_incl`,
  `mem_range_incl_iff`, `range_incl_eq`, `hasHomotopyExtensionProperty_base`,
  `instDiscreteTopology`, `instFinite`.
- **Structural homeomorphisms**: `pairFamily`, `pairPt`, `isEmptyHomeomorphPUnit`,
  `uniqueHomeomorph`, `elimPUnitHomeomorph`, `sumHomeomorph`, `sumULiftHomeomorph`,
  `optionHomeomorph`, `optionULiftHomeomorph`, `boolBinaryCommHomeomorph`,
  `punitRightHomeomorph`, `punitLeftHomeomorph`, `boolBinaryAssocHomeomorph`,
  `constBoolHomeomorphFin`, `pairConstULiftBoolHomeomorphSum`, `constSphereZeroHomeomorphFin`.
- **Finite CW structure**: `cwComplexUniv`, `finite_cwComplexUniv`, `base_mem_skeletonLT_one`,
  `nat_card_cell_cwComplexUniv_zero`, `nat_card_cell_cwComplexUniv_succ`, `summandSubcomplex`,
  `iSup_summandSubcomplex`, `coe_inf_summandSubcomplex`, `finiteCWType_of_cwComplex`,
  `finiteCWType`.
- **Homotopy invariance & witnesses**: `pointedHomotopyEquivCongr`, `homotopyEquivCongrRel`,
  `pointedHomotopyEquivCongr_of_hep`, `homotopyEquivCongr_of_hep`,
  `homotopyEquivCongr_of_pathConnected`, `pointedHomotopyEquivSubfamily_of_contractible`,
  `homotopyEquivSubfamily_of_contractible`, `nontrivial_constBool_fin_two`,
  `nontrivial_wedgeSum_sphereOne_fin_two`, `nontrivial_wedgeSum_circle_fin_two_cw`,
  `homotopyEquiv_circle_real_circle`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Metric Set Topology unitInterval
open Topology.RelCWComplex (Subcomplex cell closedCell closedCell_zero_eq_singleton map openCell
  openCell_zero_eq_singleton skeletonLT)
open scoped ContinuousMap

universe u v w

namespace TauCeti.WedgeSum

/-! ### Private Helpers -/

private def homeoOfMaps {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : A ≃ₜ B :=
  ⟨⟨f, g, hl, hr⟩, f.continuous, g.continuous⟩

private theorem homeoOfMaps_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) (a : A) :
    homeoOfMaps f g hl hr a = f a := rfl

private theorem homeoOfMaps_symm_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) (b : B) :
    (homeoOfMaps f g hl hr).symm b = g b := rfl

private def uliftUpC (A : Type*) [TopologicalSpace A] : C(A, ULift.{w} A) := ⟨ULift.up, by fun_prop⟩

private def uliftDownC (A : Type*) [TopologicalSpace A] : C(ULift.{w} A, A) :=
  ⟨ULift.down, by fun_prop⟩

private theorem zero_ball_eq {Y : Type*} (p : Y) :
    PartialEquiv.single (0 : Fin 0 → ℝ) p '' ball 0 1 = {p} := by ext y; simp [eq_comm]

private theorem nat_card_sigma {α : Type*} [Fintype α] (β : α → Type*) [∀ a, Finite (β a)] :
    Nat.card (Σ a, β a) = ∑ a, Nat.card (β a) := by
  classical
  have := fun a ↦ Fintype.ofFinite (β a)
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

private theorem neg_ne_self_sphere {ι : Type*} [Fintype ι]
    (p : sphere (0 : EuclideanSpace ℝ ι) 1) : -p ≠ p := fun h ↦ by
  have h2 : (2 : ℝ) • p.val = 0 := by rw [two_smul]; nth_rw 2 [← h]; exact add_neg_cancel _
  have hp0 : p.val = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hn := mem_sphere_zero_iff_norm.1 p.property; simp [hp0] at hn

private theorem pointedHomotopyEquivOfHomotopyEquivSameUniv {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (hx : TauCeti.HasHomotopyExtensionProperty ({x₀} : Set X))
    (hy : TauCeti.HasHomotopyExtensionProperty ({y₀} : Set Y))
    (e : X ≃ₕ Y) (hjoin : Joined (e x₀) y₀) :
    Nonempty (TauCeti.PointedHomotopyEquiv X x₀ Y y₀) := by
  obtain ⟨γ⟩ := hjoin
  obtain ⟨H, hH₀, hH₁⟩ := hx.exists_extension e.toFun
    ⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩ fun a ↦ by simp [mem_singleton_iff.1
        a.property]
  let f : C(X, Y) := ⟨fun x ↦ H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf_pt : f x₀ = y₀ := by simpa [f] using hH₁ 1 ⟨x₀, rfl⟩
  have hef : e.toFun.Homotopic f := ⟨⟨H, hH₀, fun _ ↦ rfl⟩⟩
  let e' : X ≃ₕ Y := ⟨f, e.invFun,
    ((ContinuousMap.Homotopic.refl e.invFun).comp hef.symm).trans e.left_inv,
    (hef.symm.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩
  obtain ⟨g, hg_pt, hgf, hfg⟩ :=
    TauCeti.HasHomotopyExtensionProperty.exists_basedInverse_homotopicRel hx hy e' hf_pt
  exact ⟨⟨f, hf_pt, g, hg_pt, hgf, hfg⟩⟩

private def homeomorphToPointedHomotopyEquiv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (h : A ≃ₜ B) (a₀ : A) : TauCeti.PointedHomotopyEquiv A a₀ B (h a₀) where
  toFun := ⟨h, h.continuous⟩; map_basepoint_toFun := rfl
  invFun := ⟨h.symm, h.symm.continuous⟩; map_basepoint_invFun := h.symm_apply_apply a₀
  left_inv := (show ContinuousMap.comp ⟨h.symm, h.symm.continuous⟩ ⟨h, h.continuous⟩ =
    ContinuousMap.id A by ext x; simp) ▸ .refl _
  right_inv := (show ContinuousMap.comp ⟨h, h.continuous⟩ ⟨h.symm, h.symm.continuous⟩ =
    ContinuousMap.id B by ext y; simp) ▸ .refl _

private theorem pointedHomotopyEquivOfHomotopyEquiv {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (hxcl : IsClosed ({x₀} : Set X)) (hx : TauCeti.HasHomotopyExtensionProperty ({x₀} : Set X))
    (hycl : IsClosed ({y₀} : Set Y)) (hy : TauCeti.HasHomotopyExtensionProperty ({y₀} : Set Y))
    (e : X ≃ₕ Y) (hjoin : Joined (e x₀) y₀) :
    Nonempty (TauCeti.PointedHomotopyEquiv X x₀ Y y₀) := by
  have hx' : TauCeti.HasHomotopyExtensionProperty
      ({Homeomorph.ulift.symm x₀} : Set (ULift.{w} X)) :=
    Set.image_singleton ▸ hx.image_of_isClosed Homeomorph.ulift.symm hxcl
  have hy' : TauCeti.HasHomotopyExtensionProperty
      ({Homeomorph.ulift.symm y₀} : Set (ULift.{v} Y)) :=
    Set.image_singleton ▸ hy.image_of_isClosed Homeomorph.ulift.symm hycl
  let e' : ULift.{w} X ≃ₕ ULift.{v} Y :=
    Homeomorph.ulift.toHomotopyEquiv.trans (e.trans Homeomorph.ulift.symm.toHomotopyEquiv)
  obtain ⟨pe⟩ := pointedHomotopyEquivOfHomotopyEquivSameUniv hx' hy' e'
    (hjoin.map Homeomorph.ulift.symm.continuous)
  exact ⟨(homeomorphToPointedHomotopyEquiv Homeomorph.ulift.symm x₀).trans
    (pe.trans (homeomorphToPointedHomotopyEquiv Homeomorph.ulift (Homeomorph.ulift.symm y₀)))⟩

private def pointedHomotopyEquivToHomotopyEquiv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (e : TauCeti.PointedHomotopyEquiv A a₀ B b₀) :
    A ≃ₕ B where
  toFun := e.toFun; invFun := e.invFun
  left_inv := e.left_inv.elim fun H ↦ ⟨H.toHomotopy⟩
  right_inv := e.right_inv.elim fun H ↦ ⟨H.toHomotopy⟩

/-! ### 1. Topological & Homotopy-Extension Basics -/

section Basics

variable {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i)

/-- If every `{x i}` is closed in `X i`, then `{base x}` is closed in `WedgeSum x`. -/
theorem isClosed_base (hclosed : ∀ i, IsClosed ({x i} : Set (X i))) :
    IsClosed ({base x} : Set (WedgeSum x)) := by
  rw [isClosed_iff]; intro i; rw [preimage_incl_singleton_base]; exact hclosed i

/-- In a family of Hausdorff spaces, every summand inclusion `incl x i : X i → WedgeSum x`
is a closed embedding. -/
theorem isClosedEmbedding_incl [∀ i, T2Space (X i)] (i : ι) : IsClosedEmbedding (incl x i) :=
  (isClosedEmbedding_incl_iff i).2 fun _ _ ↦ isClosed_singleton

/-- When the basepoints are closed singletons, each summand image `range (incl x i)` is closed
in `WedgeSum x`. -/
theorem isClosed_range_incl_of_isClosed (hclosed : ∀ j, IsClosed ({x j} : Set (X j))) (i : ι) :
    IsClosed (range (incl x i)) :=
  ((isClosedEmbedding_incl_iff i).2 fun j _ ↦ hclosed j).isClosed_range

/-- In a family of Hausdorff spaces, each `range (incl x i)` is closed in `WedgeSum x`. -/
theorem isClosed_range_incl [∀ i, T2Space (X i)] (i : ι) : IsClosed (range (incl x i)) :=
  (isClosedEmbedding_incl x i).isClosed_range

/-- Membership characterization for `range (incl x i)` splitting into the wedge point and
non-basepoint points of the `i`-th summand. -/
theorem mem_range_incl_iff {i : ι} {w : WedgeSum x} :
    w ∈ range (incl x i) ↔ w = base x ∨ ∃ a : X i, a ≠ x i ∧ incl x i a = w := by
  constructor
  · rintro ⟨a, rfl⟩; by_cases ha : a = x i
    exacts [Or.inl (by rw [ha, incl_apply_self]), Or.inr ⟨a, ha, rfl⟩]
  · rintro (rfl | ⟨a, _, rfl⟩) <;> [exact ⟨x i, incl_apply_self i⟩; exact ⟨a, rfl⟩]

/-- Retraction characterization of `range (incl x i)` via the canonical projection `proj x i`. -/
theorem mem_range_incl_iff_incl_proj {i : ι} {w : WedgeSum x} :
    w ∈ range (incl x i) ↔ incl x i (proj x i w) = w :=
  ⟨by rintro ⟨a, rfl⟩; rw [proj_incl_self], fun h ↦ ⟨proj x i w, h⟩⟩

/-- Set equality describing `range (incl x i)` as the union of `{base x}` and the non-basepoint
image of `X i`. -/
theorem range_incl_eq (i : ι) :
    range (incl x i) = {w : WedgeSum x | w = base x ∨ ∃ a : X i, a ≠ x i ∧ incl x i a = w} :=
  Set.ext fun _ ↦ mem_range_incl_iff x

/-- **Basepoint HEP for wedge sums.** If every `{x i} ⊆ X i` is closed and has the homotopy
extension property, then `{base x} ⊆ WedgeSum x` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_base (hclosed : ∀ i, IsClosed ({x i} : Set (X i)))
    (hHEP : ∀ i, TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    TauCeti.HasHomotopyExtensionProperty ({base x} : Set (WedgeSum x)) := by
  have hbase : IsClosed ({base x} : Set (WedgeSum x)) := isClosed_base x hclosed
  choose r hr hr' using fun i ↦ (hHEP i).exists_retraction
  let rBranch (i : ι) : C(I × X i, I × WedgeSum x) :=
    ⟨fun p ↦ ((r i p).1, incl x i (r i p).2), by fun_prop⟩
  let rBase : C(I, I × WedgeSum x) := ⟨fun t ↦ (t, base x), continuous_id.prodMk continuous_const⟩
  let R : C(I × WedgeSum x, I × WedgeSum x) := liftProd rBranch rBase fun i t ↦ by
    simp [rBranch, rBase, hr' i (t, x i) (TauCeti.mem_cylinderExtensionDomain_of_mem rfl),
      incl_apply_self]
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction hbase (r := R) ?_ ?_
  · rintro ⟨t, w⟩; induction w using WedgeSum.ind with
    | base => simp [R, rBase, TauCeti.mem_cylinderExtensionDomain_iff]
    | incl i a =>
      rw [TauCeti.mem_cylinderExtensionDomain_iff]
      rcases TauCeti.mem_cylinderExtensionDomain_iff.1 (hr i (t, a)) with ht0 | ha0
      · exact Or.inl (by simpa [R, rBranch] using ht0)
      · exact Or.inr (by simp [R, rBranch, mem_singleton_iff.1 ha0, incl_apply_self])
  · rintro ⟨t, w⟩ hw; rw [TauCeti.mem_cylinderExtensionDomain_iff] at hw
    rcases hw with rfl | hwbase
    · induction w using WedgeSum.ind with
      | base => simp [R, rBase]
      | incl i a =>
        simp [R, rBranch, hr' i ((0 : I), a) (TauCeti.zero_mem_cylinderExtensionDomain a)]
    · dsimp at hwbase; rw [mem_singleton_iff.1 hwbase]; simp [R, rBase]

/-- A wedge sum of discrete spaces is discrete. -/
instance instDiscreteTopology [∀ i, DiscreteTopology (X i)] : DiscreteTopology (WedgeSum x) :=
  discreteTopology_iff_isOpen_singleton.2 fun _ ↦ isOpen_iff.2 fun _ ↦ isOpen_discrete _

/-- A wedge sum of finitely many finite spaces is finite. -/
instance instFinite [Finite ι] [∀ i, Finite (X i)] : Finite (WedgeSum x) :=
  Finite.of_surjective _ (isQuotientMap_sumElim (x := x)).surjective

end Basics

/-! ### 2. Canonical Structural Homeomorphisms -/

section StructuralHomeomorphisms

/-- Binary index family `Bool → Type u` selecting `X₀` at `false` and `X₁` at `true`. -/
abbrev pairFamily (X₀ X₁ : Type u) : Bool → Type u
  | false => X₀
  | true => X₁

/-- Product-wise topological space instance on `pairFamily X₀ X₁`. -/
@[instance_reducible]
instance instTopologicalSpacePairFamily (X₀ X₁ : Type u) [TopologicalSpace X₀]
    [TopologicalSpace X₁] : ∀ b, TopologicalSpace (pairFamily X₀ X₁ b) :=
  fun b ↦ Bool.rec ‹TopologicalSpace X₀› ‹TopologicalSpace X₁› b

/-- Distinguished basepoint pair `(x₀, x₁)` in `∀ b, pairFamily X₀ X₁ b`. -/
abbrev pairPt {X₀ X₁ : Type u} (x₀ : X₀) (x₁ : X₁) : ∀ b, pairFamily X₀ X₁ b
  | false => x₀
  | true => x₁

section UnaryAndElim

variable {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i)

/-- A wedge sum over an empty index type is homeomorphic to `PUnit`. -/
def isEmptyHomeomorphPUnit [IsEmpty ι] : WedgeSum x ≃ₜ PUnit.{max u v + 1} :=
  homeoOfMaps (ContinuousMap.const (WedgeSum x) PUnit.unit)
    (ContinuousMap.const PUnit.{max u v + 1} (base x))
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)

@[simp, grind =] theorem isEmptyHomeomorphPUnit_base [IsEmpty ι] :
    isEmptyHomeomorphPUnit x (base x) = PUnit.unit := rfl

/-- A wedge sum over a `Unique` index type is homeomorphic to its unique summand. -/
def uniqueHomeomorph [Unique ι] : WedgeSum x ≃ₜ X default :=
  homeoOfMaps (proj x default) (incl x default) (fun w ↦ by
    induction w using WedgeSum.ind with
    | base => simp [incl_apply_self]
    | incl i a => obtain rfl := Unique.eq_default i; simp) (fun _ ↦ by simp)

@[simp, grind =] theorem uniqueHomeomorph_base [Unique ι] :
    uniqueHomeomorph x (base x) = x default := by simp [uniqueHomeomorph, homeoOfMaps]

@[simp, grind =] theorem uniqueHomeomorph_incl [Unique ι] (a : X default) :
    uniqueHomeomorph x (incl x default a) = a := by simp [uniqueHomeomorph, homeoOfMaps]

@[simp, grind =] theorem uniqueHomeomorph_symm_apply [Unique ι] (a : X default) :
    (uniqueHomeomorph x).symm a = incl x default a := by simp [uniqueHomeomorph, homeoOfMaps]

/-- Dropping summands indexed outside `s : Set ι` whose fibers are subsingletons (`PUnit`). -/
def elimPUnitHomeomorph (s : Set ι) (hs : ∀ i, i ∉ s → Subsingleton (X i)) :
    WedgeSum x ≃ₜ WedgeSum (fun i : s ↦ x i.val) := by
  classical
  exact homeoOfMaps
    (lift (fun i ↦ if hi : i ∈ s then incl (fun j : s ↦ x j.val) ⟨i, hi⟩
        else ContinuousMap.const (X i) (base (fun j : s ↦ x j.val)))
      (base (fun j : s ↦ x j.val)) fun i ↦ by split_ifs with hi; exacts [incl_apply_self _, rfl])
    (lift (fun i : s ↦ incl x i.val) (base x) (fun i ↦ incl_apply_self i.val))
    (fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl i a =>
        by_cases hi : i ∈ s
        · simp [hi]
        · have := hs i hi
          have ha : a = x i := Subsingleton.elim a (x i); simp [ha, incl_apply_self])
    (fun w ↦ by induction w using WedgeSum.ind with | base => simp | incl i a => simp [i.property])

@[simp, grind =] theorem elimPUnitHomeomorph_base (s : Set ι)
    (hs : ∀ i, i ∉ s → Subsingleton (X i)) :
    elimPUnitHomeomorph x s hs (base x) = base (fun i : s ↦ x i.val) := by
  simp [elimPUnitHomeomorph, homeoOfMaps]

@[simp, grind =] theorem elimPUnitHomeomorph_incl_mem (s : Set ι)
    (hs : ∀ i, i ∉ s → Subsingleton (X i)) {i : ι} (hi : i ∈ s) (a : X i) :
    elimPUnitHomeomorph x s hs (incl x i a) = incl (fun j : s ↦ x j.val) ⟨i, hi⟩ a := by
  rw [elimPUnitHomeomorph, homeoOfMaps_apply, lift_incl, dite_eq_left hi]

@[simp, grind =] theorem elimPUnitHomeomorph_incl_notMem (s : Set ι)
    (hs : ∀ i, i ∉ s → Subsingleton (X i)) {i : ι} (hi : i ∉ s) (a : X i) :
    elimPUnitHomeomorph x s hs (incl x i a) = base (fun j : s ↦ x j.val) := by
  rw [elimPUnitHomeomorph, homeoOfMaps_apply, lift_incl, dite_eq_right hi]; rfl

@[simp, grind =] theorem elimPUnitHomeomorph_symm_incl (s : Set ι)
    (hs : ∀ i, i ∉ s → Subsingleton (X i)) (i : s) (a : X i.val) :
    (elimPUnitHomeomorph x s hs).symm (incl (fun j : s ↦ x j.val) i a) = incl x i.val a := by
  simp [elimPUnitHomeomorph, homeoOfMaps]

end UnaryAndElim

section SumAndOption

variable {ι₁ ι₂ : Type u} {X : ι₁ ⊕ ι₂ → Type v} [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k)

/-- Binary wedge associativity for indexed families over `ι₁ ⊕ ι₂` in the same universe:
`(⋁ i, X (.inl i)) ∨ (⋁ j, X (.inr j)) ≃ₜ ⋁ k, X k`. -/
def sumHomeomorph :
    WedgeSum (pairPt (base fun i : ι₁ ↦ x (.inl i)) (base fun j : ι₂ ↦ x (.inr j))) ≃ₜ
      WedgeSum x :=
  homeoOfMaps
    (lift (Bool.rec (lift (fun i ↦ incl x (.inl i)) (base x) fun _ ↦ incl_apply_self _)
      (lift (fun j ↦ incl x (.inr j)) (base x) fun _ ↦ incl_apply_self _))
      (base x) fun b ↦ by cases b <;> simp)
    (lift (Sum.rec
      (fun i ↦ (incl (pairPt (base fun i : ι₁ ↦ x (.inl i))
        (base fun j : ι₂ ↦ x (.inr j))) false).comp (incl (fun i : ι₁ ↦ x (.inl i)) i))
      (fun j ↦ (incl (pairPt (base fun i : ι₁ ↦ x (.inl i))
        (base fun j : ι₂ ↦ x (.inr j))) true).comp (incl (fun j : ι₂ ↦ x (.inr j)) j)))
      (base (pairPt (base fun i : ι₁ ↦ x (.inl i)) (base fun j : ι₂ ↦ x (.inr j))))
      fun k ↦ by rcases k with i | j <;> simp)
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp | incl b u => cases b <;> induction u using WedgeSum.ind <;> simp)
    (fun w ↦ by
      induction w using WedgeSum.ind with | base => simp | incl k a => rcases k with i | j <;> simp)

@[simp, grind =] theorem sumHomeomorph_base :
    sumHomeomorph x (base (pairPt (base fun i : ι₁ ↦ x (.inl i))
      (base fun j : ι₂ ↦ x (.inr j)))) = base x := by simp [sumHomeomorph, homeoOfMaps]

theorem sumHomeomorph_incl_false (i : ι₁) (a : X (.inl i)) :
    sumHomeomorph x (incl (pairPt (base fun i : ι₁ ↦ x (.inl i))
      (base fun j : ι₂ ↦ x (.inr j))) false (incl (fun i : ι₁ ↦ x (.inl i)) i a)) =
      incl x (.inl i) a := by rw [sumHomeomorph, homeoOfMaps_apply, lift_incl]; simp

theorem sumHomeomorph_incl_true (j : ι₂) (a : X (.inr j)) :
    sumHomeomorph x (incl (pairPt (base fun i : ι₁ ↦ x (.inl i))
      (base fun j : ι₂ ↦ x (.inr j))) true (incl (fun j : ι₂ ↦ x (.inr j)) j a)) =
      incl x (.inr j) a := by rw [sumHomeomorph, homeoOfMaps_apply, lift_incl]; simp

end SumAndOption

/-- Cross-universe binary wedge associativity over `ι₁ ⊕ ι₂` using `ULift` on each side. -/
def sumULiftHomeomorph {ι₁ : Type u} {ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type v}
    [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    WedgeSum (pairPt (ULift.up.{w} (base fun i : ι₁ ↦ x (.inl i)))
      (ULift.up.{u} (base fun j : ι₂ ↦ x (.inr j)))) ≃ₜ WedgeSum x :=
  homeoOfMaps
    (lift (Bool.rec ((lift (fun i ↦ incl x (.inl i)) (base x) fun _ ↦ incl_apply_self _).comp
        (uliftDownC.{w} _))
      ((lift (fun j ↦ incl x (.inr j)) (base x) fun _ ↦ incl_apply_self _).comp
        (uliftDownC.{u} _)))
      (base x) fun b ↦ by cases b <;> simp [uliftDownC])
    (lift (Sum.rec
      (fun i ↦ ((incl (pairPt (ULift.up.{w} (base fun i : ι₁ ↦ x (.inl i)))
        (ULift.up.{u} (base fun j : ι₂ ↦ x (.inr j)))) false).comp (uliftUpC.{w} _)).comp
          (incl (fun i : ι₁ ↦ x (.inl i)) i))
      (fun j ↦ ((incl (pairPt (ULift.up.{w} (base fun i : ι₁ ↦ x (.inl i)))
        (ULift.up.{u} (base fun j : ι₂ ↦ x (.inr j)))) true).comp (uliftUpC.{u} _)).comp
          (incl (fun j : ι₂ ↦ x (.inr j)) j)))
      (base (pairPt (ULift.up.{w} (base fun i : ι₁ ↦ x (.inl i)))
        (ULift.up.{u} (base fun j : ι₂ ↦ x (.inr j)))))
      fun k ↦ by rcases k with i | j <;> simp [uliftUpC])
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp
      | incl b v => cases b with
        | false => rcases v with ⟨v⟩; induction v using WedgeSum.ind <;> simp [uliftDownC, uliftUpC]
        | true => rcases v with ⟨v⟩; induction v using WedgeSum.ind <;> simp [uliftDownC, uliftUpC])
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp | incl k a => rcases k with i | j <;> simp [uliftDownC, uliftUpC])

@[simp, grind =] theorem sumULiftHomeomorph_base {ι₁ : Type u} {ι₂ : Type w}
    {X : ι₁ ⊕ ι₂ → Type v} [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    sumULiftHomeomorph x (base (pairPt (ULift.up.{w} (base fun i : ι₁ ↦ x (.inl i)))
      (ULift.up.{u} (base fun j : ι₂ ↦ x (.inr j))))) = base x := by
  simp [sumULiftHomeomorph, homeoOfMaps]

/-- Splitting off the `none` summand from an `Option ι`-indexed wedge sum (when fibers live in
`Type (max u v)`). -/
def optionHomeomorph {ι : Type u} {X : Option ι → Type max u v}
    [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    WedgeSum (pairPt (base fun i : ι ↦ x (some i)) (x none)) ≃ₜ WedgeSum x :=
  homeoOfMaps
    (lift (Bool.rec (lift (fun i ↦ incl x (some i)) (base x) fun _ ↦ incl_apply_self _)
      (incl x none)) (base x) fun b ↦ by cases b <;> simp)
    (lift (Option.rec (incl (pairPt (base fun i : ι ↦ x (some i)) (x none)) true)
      (fun i ↦ (incl (pairPt (base fun i : ι ↦ x (some i)) (x none)) false).comp
        (incl (fun i : ι ↦ x (some i)) i)))
      (base (pairPt (base fun i : ι ↦ x (some i)) (x none)))
      fun k ↦ by rcases k with _ | i <;> simp)
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp
      | incl b u =>
        cases b with | false => induction u using WedgeSum.ind <;> simp | true => simp)
    (fun w ↦ by
      induction w using WedgeSum.ind with | base => simp | incl k a => rcases k with _ | i <;> simp)

@[simp, grind =] theorem optionHomeomorph_base {ι : Type u} {X : Option ι → Type max u v}
    [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    optionHomeomorph x (base (pairPt (base fun i : ι ↦ x (some i)) (x none))) = base x := by
  simp [optionHomeomorph, homeoOfMaps]

/-- Universe-lifted splitting off the `none` summand from an `Option ι`-indexed wedge sum
for fibers in `Type v`. -/
def optionULiftHomeomorph {ι : Type u} {X : Option ι → Type v}
    [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    WedgeSum (pairPt (base fun i : ι ↦ x (some i)) (ULift.up.{u} (x none))) ≃ₜ WedgeSum x :=
  homeoOfMaps
    (lift (Bool.rec (lift (fun i ↦ incl x (some i)) (base x) fun _ ↦ incl_apply_self _)
      ((incl x none).comp (uliftDownC.{u} _))) (base x) fun b ↦ by cases b <;> simp [uliftDownC])
    (lift (Option.rec ((incl (pairPt (base fun i : ι ↦ x (some i))
        (ULift.up.{u} (x none))) true).comp (uliftUpC.{u} _))
      (fun i ↦ (incl (pairPt (base fun i : ι ↦ x (some i)) (ULift.up.{u} (x none))) false).comp
        (incl (fun i : ι ↦ x (some i)) i)))
      (base (pairPt (base fun i : ι ↦ x (some i)) (ULift.up.{u} (x none))))
      fun k ↦ by rcases k with _ | i <;> simp [uliftUpC])
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp
      | incl b u => cases b with
        | false => induction u using WedgeSum.ind <;> simp
        | true => rcases u with ⟨a⟩; simp [uliftDownC, uliftUpC])
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp | incl k a => rcases k with _ | i <;> simp [uliftDownC, uliftUpC])

@[simp, grind =] theorem optionULiftHomeomorph_base {ι : Type u} {X : Option ι → Type v}
    [∀ k, TopologicalSpace (X k)] (x : ∀ k, X k) :
    optionULiftHomeomorph x
      (base (pairPt (base fun i : ι ↦ x (some i)) (ULift.up.{u} (x none)))) = base x := by
  simp [optionULiftHomeomorph, homeoOfMaps]

section BoolPair

variable {X : Bool → Type v} [∀ b, TopologicalSpace (X b)] (x : ∀ b, X b)

/-- Commutativity homeomorphism for a binary wedge sum over `Bool`: `X false ∨ X true ≃ₜ X true ∨ X
false`. -/
def boolBinaryCommHomeomorph : WedgeSum x ≃ₜ WedgeSum (fun b ↦ x (!b)) :=
  (equivHomeomorph x ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩).symm

@[simp, grind =] theorem boolBinaryCommHomeomorph_base :
    boolBinaryCommHomeomorph x (base x) = base (fun b ↦ x (!b)) := by
  rw [boolBinaryCommHomeomorph, Homeomorph.symm_apply_eq]
  exact (equivHomeomorph_base x ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩).symm

@[simp, grind =] theorem boolBinaryCommHomeomorph_incl (b : Bool) (a : X b) :
    boolBinaryCommHomeomorph x (incl x b a) =
      incl (fun c ↦ x (!c)) (!b) ((Bool.not_not b).symm ▸ a) := by
  let e : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  rw [boolBinaryCommHomeomorph, Homeomorph.symm_apply_eq]
  cases b with
  | false => exact (equivHomeomorph_incl x e true a).symm
  | true => exact (equivHomeomorph_incl x e false a).symm

/-- Right unit law `X false ∨ PUnit ≃ₜ X false` when `Subsingleton (X true)`. -/
def punitRightHomeomorph [Subsingleton (X true)] : WedgeSum x ≃ₜ X false :=
  homeoOfMaps (proj x false) (incl x false) (fun w ↦ by
    induction w using WedgeSum.ind with
    | base => simp [incl_apply_self]
    | incl b a => cases b with
      | false => simp
      | true => have ha : a = x true := Subsingleton.elim a (x true); simp [ha, incl_apply_self])
    (fun _ ↦ by simp)

@[simp, grind =] theorem punitRightHomeomorph_base [Subsingleton (X true)] :
    punitRightHomeomorph x (base x) = x false := by simp [punitRightHomeomorph, homeoOfMaps]

@[simp, grind =] theorem punitRightHomeomorph_incl_false [Subsingleton (X true)] (a : X false) :
    punitRightHomeomorph x (incl x false a) = a := by
  rw [punitRightHomeomorph, homeoOfMaps_apply, proj_incl_self]

@[simp, grind =] theorem punitRightHomeomorph_incl_true [Subsingleton (X true)] (a : X true) :
    punitRightHomeomorph x (incl x true a) = x false := by
  rw [punitRightHomeomorph, homeoOfMaps_apply, proj_incl_of_ne (by decide)]

@[simp, grind =] theorem punitRightHomeomorph_symm_apply [Subsingleton (X true)] (a : X false) :
    (punitRightHomeomorph x).symm a = incl x false a := by simp [punitRightHomeomorph, homeoOfMaps]

/-- Left unit law `PUnit ∨ X true ≃ₜ X true` when `Subsingleton (X false)`. -/
def punitLeftHomeomorph [Subsingleton (X false)] : WedgeSum x ≃ₜ X true :=
  homeoOfMaps (proj x true) (incl x true) (fun w ↦ by
    induction w using WedgeSum.ind with
    | base => simp [incl_apply_self]
    | incl b a => cases b with
      | false => have ha : a = x false := Subsingleton.elim a (x false); simp [ha, incl_apply_self]
      | true => simp) (fun _ ↦ by simp)

@[simp, grind =] theorem punitLeftHomeomorph_base [Subsingleton (X false)] :
    punitLeftHomeomorph x (base x) = x true := by simp [punitLeftHomeomorph, homeoOfMaps]

@[simp, grind =] theorem punitLeftHomeomorph_incl_true [Subsingleton (X false)] (a : X true) :
    punitLeftHomeomorph x (incl x true a) = a := by
  rw [punitLeftHomeomorph, homeoOfMaps_apply, proj_incl_self]

@[simp, grind =] theorem punitLeftHomeomorph_incl_false [Subsingleton (X false)] (a : X false) :
    punitLeftHomeomorph x (incl x false a) = x true := by
  rw [punitLeftHomeomorph, homeoOfMaps_apply, proj_incl_of_ne (by decide)]

@[simp, grind =] theorem punitLeftHomeomorph_symm_apply [Subsingleton (X false)] (a : X true) :
    (punitLeftHomeomorph x).symm a = incl x true a := by simp [punitLeftHomeomorph, homeoOfMaps]

end BoolPair

/-- Binary wedge associativity `(X₀ ∨ X₁) ∨ X₂ ≃ₜ X₀ ∨ (X₁ ∨ X₂)`. -/
def boolBinaryAssocHomeomorph {X₀ X₁ X₂ : Type v} [TopologicalSpace X₀]
    [TopologicalSpace X₁] [TopologicalSpace X₂] (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) :
    WedgeSum (pairPt (base (pairPt x₀ x₁)) x₂) ≃ₜ
      WedgeSum (pairPt x₀ (base (pairPt x₁ x₂))) :=
  homeoOfMaps
    (lift (Bool.rec
      (lift (Bool.rec (incl (pairPt x₀ (base (pairPt x₁ x₂))) false)
        ((incl (pairPt x₀ (base (pairPt x₁ x₂))) true).comp (incl (pairPt x₁ x₂) false)))
        (base (pairPt x₀ (base (pairPt x₁ x₂)))) fun c ↦ by cases c <;> simp)
      ((incl (pairPt x₀ (base (pairPt x₁ x₂))) true).comp (incl (pairPt x₁ x₂) true)))
      (base (pairPt x₀ (base (pairPt x₁ x₂)))) fun b ↦ by cases b <;> simp)
    (lift (Bool.rec
      ((incl (pairPt (base (pairPt x₀ x₁)) x₂) false).comp (incl (pairPt x₀ x₁) false))
      (lift (Bool.rec ((incl (pairPt (base (pairPt x₀ x₁)) x₂) false).comp
        (incl (pairPt x₀ x₁) true)) (incl (pairPt (base (pairPt x₀ x₁)) x₂) true))
        (base (pairPt (base (pairPt x₀ x₁)) x₂)) fun c ↦ by cases c <;> simp))
      (base (pairPt (base (pairPt x₀ x₁)) x₂)) fun b ↦ by cases b <;> simp)
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp
      | incl b u => cases b with
        | false => induction u using WedgeSum.ind with | base => simp | incl c a => cases c <;> simp
        | true => simp)
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp
      | incl b u => cases b with
        | false => simp
        | true => induction u using WedgeSum.ind with | base => simp | incl c a => cases c <;> simp)

@[simp, grind =] theorem boolBinaryAssocHomeomorph_base {X₀ X₁ X₂ : Type v}
    [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) :
    boolBinaryAssocHomeomorph x₀ x₁ x₂ (base (pairPt (base (pairPt x₀ x₁)) x₂)) =
      base (pairPt x₀ (base (pairPt x₁ x₂))) := by simp [boolBinaryAssocHomeomorph, homeoOfMaps]

/-- Wedge sum of `n` pointed copies of `(Bool, true)` is homeomorphic to `Fin (n + 1)`. -/
def constBoolHomeomorphFin (n : ℕ) : WedgeSum (fun _ : Fin n ↦ true) ≃ₜ Fin (n + 1) :=
  homeoOfMaps
    (lift (fun i ↦ ⟨fun b ↦ if b then 0 else i.succ, continuous_of_discreteTopology⟩) 0
      fun _ ↦ rfl)
    ⟨Fin.cases (base (fun _ : Fin n ↦ true)) (fun i ↦ incl (fun _ : Fin n ↦ true) i false),
      continuous_of_discreteTopology⟩
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp | incl i b => cases b <;> simp [incl_apply_self])
    (fun k ↦ by induction k using Fin.cases with | zero => simp | succ i => simp)

@[simp, grind =] theorem constBoolHomeomorphFin_base (n : ℕ) :
    constBoolHomeomorphFin n (base (fun _ : Fin n ↦ true)) = 0 := by
  simp [constBoolHomeomorphFin, homeoOfMaps]

@[simp, grind =] theorem constBoolHomeomorphFin_incl_false (n : ℕ) (i : Fin n) :
    constBoolHomeomorphFin n (incl (fun _ : Fin n ↦ true) i false) = i.succ := by
  rw [constBoolHomeomorphFin, homeoOfMaps_apply, lift_incl]; rfl

/-- Universe-polymorphic homeomorphism identifying `(X, x₀) ∨ ⋁_{Fin n} (ULift Bool, ↑true)`
with the topological sum `X ⊕ Fin n`. -/
def pairConstULiftBoolHomeomorphSum {X : Type u} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    WedgeSum (pairPt x₀ (base (fun _ : Fin n ↦ ULift.up.{u} true))) ≃ₜ X ⊕ Fin n :=
  homeoOfMaps
    (lift (Bool.rec ⟨Sum.inl, continuous_inl⟩
      (lift (fun i ↦ ⟨fun u ↦ if u.down then Sum.inl x₀ else Sum.inr i,
          continuous_of_discreteTopology⟩) (Sum.inl x₀) fun _ ↦ rfl))
      (Sum.inl x₀) fun b ↦ by cases b <;> simp)
    ⟨Sum.elim (incl (pairPt x₀ (base fun _ : Fin n ↦ ULift.up.{u} true)) false)
      (fun i ↦ incl (pairPt x₀ (base fun _ : Fin n ↦ ULift.up.{u} true)) true
        (incl (fun _ : Fin n ↦ ULift.up.{u} true) i (ULift.up false))),
      (incl (pairPt x₀ (base fun _ : Fin n ↦ ULift.up.{u} true)) false).continuous.sumElim
        continuous_of_discreteTopology⟩
    (fun w ↦ by induction w using WedgeSum.ind with
      | base => simp [incl_apply_self]
      | incl b u => cases b with
        | false => simp
        | true => induction u using WedgeSum.ind with
          | base => simp [incl_apply_self]
          | incl i v => rcases v with ⟨_ | _⟩ <;> simp [incl_apply_self])
    (fun z ↦ by rcases z with a | i <;> simp)

@[simp, grind =] theorem pairConstULiftBoolHomeomorphSum_base {X : Type u} [TopologicalSpace X]
    (x₀ : X) (n : ℕ) : pairConstULiftBoolHomeomorphSum x₀ n
      (base (pairPt x₀ (base (fun _ : Fin n ↦ ULift.up.{u} true)))) = Sum.inl x₀ := by
  simp [pairConstULiftBoolHomeomorphSum, homeoOfMaps]

private theorem sphere_finOne_eq_or_neg (p₀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    v = p₀ ∨ v = -p₀ := by
  have abs0 (w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : |w.val 0| = 1 := by
    have h := mem_sphere_zero_iff_norm.1 w.property
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      at h
  have hsq : (v.val 0) ^ 2 = (p₀.val 0) ^ 2 := by
      rw [← sq_abs (v.val 0), ← sq_abs (p₀.val 0), abs0, abs0]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;> [left; right] <;>
    (ext i; fin_cases i; exact h)

private def sphereFinOneHomeomorphBool (p₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ Bool := by
  classical
  have hne : -p₀ ≠ p₀ := neg_ne_self_sphere p₀
  let f : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → Bool := fun v ↦ decide (v = p₀)
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := Finite.of_injective f fun v w hvw ↦ by
    rcases sphere_finOne_eq_or_neg p₀ v with hv | hv <;>
      rcases sphere_finOne_eq_or_neg p₀ w with hw | hw <;> simp_all [f]
  let _ : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Finite.instDiscreteTopology
  exact homeoOfMaps ⟨f, continuous_of_discreteTopology⟩
    ⟨fun b ↦ if b then p₀ else -p₀, continuous_of_discreteTopology⟩
    (fun v ↦ by rcases sphere_finOne_eq_or_neg p₀ v with hv | hv <;> simp [f, hv, hne])
    (fun b ↦ by cases b <;> simp [f, hne])

private theorem sphereFinOneHomeomorphBool_self (p₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphereFinOneHomeomorphBool p₀ p₀ = true := by simp [sphereFinOneHomeomorphBool, homeoOfMaps]

/-- Wedge sum of `n` pointed copies of the `0`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`
at `TauCeti.spherePole` is homeomorphic to `Fin (n + 1)`. -/
def constSphereZeroHomeomorphFin (n : ℕ) :
    WedgeSum (fun _ : Fin n ↦
      (⟨TauCeti.spherePole (ι := Fin 1) (n := 0) (by simp),
        TauCeti.spherePole_mem_sphere (ι := Fin 1) (n := 0) (by simp)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) ≃ₜ Fin (n + 1) :=
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨TauCeti.spherePole (ι := Fin 1) (n := 0) (by simp),
      TauCeti.spherePole_mem_sphere (ι := Fin 1) (n := 0) (by simp)⟩
  (congrHomeomorph (fun _ : Fin n ↦ sphereFinOneHomeomorphBool p₀)
    fun _ ↦ sphereFinOneHomeomorphBool_self p₀).trans (constBoolHomeomorphFin n)

@[simp, grind =] theorem constSphereZeroHomeomorphFin_base (n : ℕ) :
    constSphereZeroHomeomorphFin n (base (fun _ : Fin n ↦
      (⟨TauCeti.spherePole (ι := Fin 1) (n := 0) (by simp),
        TauCeti.spherePole_mem_sphere (ι := Fin 1) (n := 0) (by simp)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))) = 0 := by simp [constSphereZeroHomeomorphFin]

end StructuralHomeomorphisms

/-! ### 3. Finite CW Complex Structure and `TauCeti.FiniteCWType` -/

section FiniteCWStructure

section Cells

variable {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, CWComplex (@univ (X i))] (x : ∀ i, X i) (hx : ∀ i, x i ∈ skeletonLT (@univ (X i)) 1)

private theorem exists_cell_zero_basepoint {i : ι} (hxi : x i ∈ skeletonLT (univ : Set (X i)) 1) :
    ∃ j : cell (univ : Set (X i)) 0, map (C := (univ : Set (X i))) 0 j 0 = x i := by
  obtain ⟨m, hm, j, hj⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 hxi
  obtain rfl : m = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hm)
  rw [openCell_zero_eq_singleton, mem_singleton_iff] at hj
  exact ⟨j, (congrArg (map (C := (univ : Set (X i))) 0 j) (Subsingleton.elim 0 ![])).trans hj.symm⟩

private def baseCell {i : ι} (hxi : x i ∈ skeletonLT (univ : Set (X i)) 1) :
    cell (univ : Set (X i)) 0 := Classical.choose (exists_cell_zero_basepoint x hxi)

private theorem map_baseCell {i : ι} (hxi : x i ∈ skeletonLT (univ : Set (X i)) 1) :
    map (C := (univ : Set (X i))) 0 (baseCell x hxi) 0 = x i :=
  Classical.choose_spec (exists_cell_zero_basepoint x hxi)

private theorem ne_basepoint_of_cell_zero_ne {i : ι} (hxi : x i ∈ skeletonLT (univ : Set (X i)) 1)
    {c : cell (univ : Set (X i)) 0} (hc : c ≠ baseCell x hxi) :
    map (C := (univ : Set (X i))) 0 c 0 ≠ x i := by
  intro heq; apply hc; apply RelCWComplex.injective_map_zero (univ : Set (X i))
  exact (congrArg (map 0 c) (Subsingleton.elim ![] 0)).trans
    (heq.trans ((map_baseCell x hxi).symm.trans
      (congrArg (map 0 (baseCell x hxi)) (Subsingleton.elim 0 ![]))))

private def wedgePartialEquiv (i : ι) : PartialEquiv (X i) (WedgeSum x) where
  toFun := incl x i; invFun := proj x i; source := univ; target := range (incl x i)
  map_source' a _ := mem_range_self a; map_target' _ _ := mem_univ _
  left_inv' a _ := proj_incl_self i a; right_inv' _ hw := by obtain ⟨a, rfl⟩ := hw; simp

private def wedgeImageCellMap (i : ι) (n : ℕ) (c : cell (univ : Set (X i)) n) :
    PartialEquiv (Fin n → ℝ) (WedgeSum x) :=
  (map (C := (univ : Set (X i))) n c).trans (wedgePartialEquiv x i)

private def wedgeCell : ℕ → Type (max u v)
  | 0 => PUnit.{max u v + 1} ⊕ Σ i : ι, {c : cell (univ : Set (X i)) 0 // c ≠ baseCell x (hx i)}
  | n + 1 => Σ i : ι, cell (univ : Set (X i)) (n + 1)

private def wedgeCellMap : (n : ℕ) → wedgeCell x hx n → PartialEquiv (Fin n → ℝ) (WedgeSum x)
  | 0, .inl _ => .single 0 (base x)
  | 0, .inr ⟨i, c⟩ => .single 0 (incl x i (map (C := (univ : Set (X i))) 0 c.val 0))
  | n + 1, ⟨i, c⟩ => wedgeImageCellMap x i (n + 1) c

private theorem wedgeCellMap_source_eq (n : ℕ) (c : wedgeCell x hx n) :
    (wedgeCellMap x hx n c).source = ball 0 1 := by
  cases n with
  | zero => rcases c with _ | ⟨i, c⟩ <;> · ext y; simp [wedgeCellMap, Subsingleton.elim y 0]
  | succ n =>
    rcases c with ⟨i, c⟩; simp [wedgeCellMap, wedgeImageCellMap, PartialEquiv.trans_source,
      wedgePartialEquiv, RelCWComplex.source_eq (C := (univ : Set (X i))) (n + 1) c]

private theorem wedgeCellMap_continuousOn (n : ℕ) (c : wedgeCell x hx n) :
    ContinuousOn (wedgeCellMap x hx n c) (closedBall 0 1) := by
  cases n with
  | zero => rcases c with _ | ⟨_, _⟩ <;> exact continuousOn_const
  | succ n =>
    exact (incl x c.1).continuous.comp_continuousOn (RelCWComplex.continuousOn (n + 1) c.2)

private theorem wedgeCellMap_continuousOn_symm (n : ℕ) (c : wedgeCell x hx n) :
    ContinuousOn (wedgeCellMap x hx n c).symm (wedgeCellMap x hx n c).target := by
  cases n with
  | zero => rcases c with _ | ⟨_, _⟩ <;> exact continuousOn_const
  | succ n => exact (RelCWComplex.continuousOn_symm (C := (univ : Set (X c.1))) (n + 1) c.2).comp
                (proj x c.1).continuous.continuousOn fun _ hy ↦ hy.2

private theorem wedgeCellMap_image_succ (m : ℕ) (i : ι)
    (c : cell (univ : Set (X i)) (m + 1)) (S : Set (Fin (m + 1) → ℝ)) :
    wedgeCellMap x hx (m + 1) ⟨i, c⟩ '' S =
      incl x i '' (map (C := (univ : Set (X i))) (m + 1) c '' S) := by
  change (incl x i ∘ map (C := (univ : Set (X i))) (m + 1) c) '' S = _; rw [image_comp]

include hx in
private theorem notMem_openCell_succ {i : ι} (m : ℕ) (c : cell (univ : Set (X i)) (m + 1)) :
    x i ∉ openCell (C := (univ : Set (X i))) (m + 1) c :=
  (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set (X i)))
    (n := (1 : ℕ∞)) (m := m + 1) (j := c)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))).notMem_of_mem_left (hx i)

private theorem wedgeOpenCell_zero_succ_disjoint (c : wedgeCell x hx 0) (m : ℕ)
    (d : wedgeCell x hx (m + 1)) :
    Disjoint (wedgeCellMap x hx 0 c '' ball 0 1) (wedgeCellMap x hx (m + 1) d '' ball 0 1) := by
  rcases d with ⟨j, d⟩; rw [wedgeCellMap_image_succ]
  rcases c with _ | ⟨i, c⟩
  · rw [wedgeCellMap, zero_ball_eq, disjoint_singleton_left, mem_image]
    rintro ⟨a, ha, ha_eq⟩; exact notMem_openCell_succ x hx m d ((incl_eq_base_iff.1 ha_eq) ▸ ha)
  · rw [wedgeCellMap, zero_ball_eq, disjoint_singleton_left, mem_image]
    rintro ⟨a, ha, ha_eq⟩; rcases incl_eq_incl_iff.1 ha_eq with ⟨_, hc⟩ | hSig
    · exact ne_basepoint_of_cell_zero_ne x (hx i) c.property hc
    · obtain rfl : j = i := congrArg Sigma.fst hSig
      have hdisj := RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set (X j)))
        (n := m + 1) (m := 0) (i := d) (j := c.val) (by simp)
      rw [show a = map (C := (univ : Set (X j))) 0 c.val 0 from eq_of_heq (Sigma.ext_iff.1 hSig).2]
        at ha
      refine hdisj.notMem_of_mem_left ha ?_; rw [openCell_zero_eq_singleton, mem_singleton_iff]
      exact congrArg (map 0 c.val) (Subsingleton.elim 0 ![])

private theorem wedgeCellMap_pairwiseDisjoint :
    (univ : Set (Σ n, wedgeCell x hx n)).PairwiseDisjoint
      (fun nc ↦ wedgeCellMap x hx nc.1 nc.2 '' ball 0 1) := by
  rintro ⟨n, c⟩ - ⟨m, d⟩ - hne; dsimp only [Function.onFun]
  cases n with
  | zero => cases m with
    | zero =>
      rcases c with _ | ⟨i, c⟩ <;> rcases d with _ | ⟨j, d⟩
      · exact absurd rfl hne
      · rw [wedgeCellMap, wedgeCellMap, zero_ball_eq, zero_ball_eq, disjoint_singleton]
        exact fun h ↦ ne_basepoint_of_cell_zero_ne x (hx j) d.property (incl_eq_base_iff.1 h.symm)
      · rw [wedgeCellMap, wedgeCellMap, zero_ball_eq, zero_ball_eq, disjoint_singleton]
        exact fun h ↦ ne_basepoint_of_cell_zero_ne x (hx i) c.property (incl_eq_base_iff.1 h)
      · rw [wedgeCellMap, wedgeCellMap, zero_ball_eq, zero_ball_eq, disjoint_singleton]; intro heq
        rcases incl_eq_incl_iff.1 heq with ⟨h1, _⟩ | hSig
        · exact ne_basepoint_of_cell_zero_ne x (hx i) c.property h1
        · obtain rfl : i = j := congrArg Sigma.fst hSig
          have hc : c.val = d.val := RelCWComplex.injective_map_zero (univ : Set (X i))
            ((congrArg (map 0 c.val) (Subsingleton.elim ![] 0)).trans
              ((eq_of_heq (Sigma.ext_iff.1 hSig).2).trans
                (congrArg (map 0 d.val) (Subsingleton.elim 0 ![]))))
          exact hne (congrArg (fun d' ↦ (⟨0, .inr ⟨i, d'⟩⟩ : Σ n, wedgeCell x hx n))
            (Subtype.ext hc))
    | succ m => exact wedgeOpenCell_zero_succ_disjoint x hx c m d
  | succ n => cases m with
    | zero => exact (wedgeOpenCell_zero_succ_disjoint x hx d n c).symm
    | succ m =>
      rcases c with ⟨i, c⟩; rcases d with ⟨j, d⟩
      rw [wedgeCellMap_image_succ, wedgeCellMap_image_succ]
      by_cases hij : i = j
      · subst hij; rw [disjoint_image_iff (incl_injective i)]
        exact RelCWComplex.disjoint_openCell_of_ne fun hSig ↦ hne (by rcases hSig with ⟨⟩; rfl)
      · rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, _, hEq⟩
        rcases incl_eq_incl_iff.1 hEq with ⟨_, ha'⟩ | hSig
        exacts [notMem_openCell_succ x hx n c (ha' ▸ ha), hij (congrArg Sigma.fst hSig).symm]

private theorem wedgeCellMap_mapsTo (n : ℕ) (c : wedgeCell x hx n) :
    MapsTo (wedgeCellMap x hx n c) (sphere 0 1)
      (⋃ (m < n) (d : wedgeCell x hx m), wedgeCellMap x hx m d '' closedBall 0 1) := by
  cases n with
  | zero => intro y hy
            exact ((sphere_eq_empty_of_subsingleton (α := Fin 0 → ℝ) one_ne_zero).subset hy).elim
  | succ n =>
    rcases c with ⟨i, c⟩; intro y hy
    obtain ⟨J, hJ⟩ := Topology.CWComplex.mapsTo (C := (univ : Set (X i))) (n + 1) c
    have hmem := hJ hy; simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨m, hm, j, _, hj⟩ := hmem
    change incl x i (map (C := (univ : Set (X i))) (n + 1) c y) ∈ _
    cases m with
    | zero =>
      rcases hj with ⟨z, -, hz⟩
      have hj' := (congrArg (map (C := (univ : Set (X i))) 0 j) (Subsingleton.elim 0 z)).trans hz
      by_cases hj0 : j = baseCell x (hx i)
      · subst hj0; refine mem_iUnion₂.2 ⟨0, Nat.succ_pos n, mem_iUnion.2 ⟨.inl PUnit.unit, 0,
          by simp, by rw [← hj', map_baseCell]; exact (incl_apply_self i).symm⟩⟩
      · exact mem_iUnion₂.2 ⟨0, Nat.succ_pos n, mem_iUnion.2
          ⟨.inr ⟨i, ⟨j, hj0⟩⟩, 0, by simp, congrArg (incl x i) hj'⟩⟩
    | succ m =>
      refine mem_iUnion₂.2 ⟨m + 1, hm, mem_iUnion.2 ⟨⟨i, j⟩, ?_⟩⟩
      rw [wedgeCellMap_image_succ]; exact ⟨_, hj, rfl⟩

private theorem wedgeCellMap_union :
    ⋃ (n : ℕ) (c : wedgeCell x hx n), wedgeCellMap x hx n c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  induction w using WedgeSum.ind with
  | base => exact mem_iUnion₂.2 ⟨0, .inl PUnit.unit, 0, by simp, rfl⟩
  | incl i a =>
    have ha : a ∈ ⋃ (n : ℕ) (c : cell (univ : Set (X i)) n),
        closedCell (C := (univ : Set (X i))) n c :=
      (Topology.CWComplex.union (C := (univ : Set (X i)))).symm ▸ mem_univ a
    obtain ⟨n, c, hc⟩ := mem_iUnion₂.1 ha
    cases n with
    | zero =>
      rw [closedCell_zero_eq_singleton, mem_singleton_iff] at hc
      have ha_eq : a = map (C := (univ : Set (X i))) 0 c 0 :=
        hc.trans (congrArg (map 0 c) (Subsingleton.elim ![] 0))
      by_cases hc0 : c = baseCell x (hx i)
      · subst hc0; rw [ha_eq, map_baseCell, incl_apply_self]
        exact mem_iUnion₂.2 ⟨0, .inl PUnit.unit, 0, by simp, rfl⟩
      · rw [ha_eq]; exact mem_iUnion₂.2 ⟨0, .inr ⟨i, ⟨c, hc0⟩⟩, 0, by simp, rfl⟩
    | succ n =>
      refine mem_iUnion₂.2 ⟨n + 1, ⟨i, c⟩, ?_⟩; rw [wedgeCellMap_image_succ]; exact ⟨a, hc, rfl⟩

private def summandCellSet (i : ι) : (n : ℕ) → Set (wedgeCell x hx n)
  | 0 => {c | c = .inl PUnit.unit ∨
      ∃ d : {d : cell (univ : Set (X i)) 0 // d ≠ baseCell x (hx i)}, c = .inr ⟨i, d⟩}
  | _ + 1 => {p | p.1 = i}

private theorem summandCell_closedCell_subset (i : ι) (n : ℕ) (c : wedgeCell x hx n)
    (hc : c ∈ summandCellSet x hx i n) :
    wedgeCellMap x hx n c '' closedBall 0 1 ⊆ range (incl x i) := by
  cases n with
  | zero => rcases hc with rfl | ⟨d, rfl⟩ <;> rintro y hy
            · exact (by simpa [wedgeCellMap] using hy : base x = y) ▸ ⟨x i, incl_apply_self i⟩
            · exact (by simpa [wedgeCellMap] using hy :
                incl x i (map (C := (univ : Set (X i))) 0 d.val 0) = y) ▸ ⟨_, rfl⟩
  | succ n => rcases c with ⟨j, d⟩; change j = i at hc; subst hc
              rw [wedgeCellMap_image_succ]; exact image_subset_range _ _

end Cells

section CWStructure

variable {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
  [∀ i, T2Space (X i)] [∀ i, CWComplex (@univ (X i))]
  [∀ i, RelCWComplex.Finite (@univ (X i))] (x : ∀ i, X i)
  (hx : ∀ i, x i ∈ skeletonLT (@univ (X i)) 1)

private theorem wedgeCell_finite (n : ℕ) : Finite (wedgeCell x hx n) := by
  cases n with
  | zero => have : ∀ i : ι, Finite (cell (univ : Set (X i)) 0) :=
              fun _ ↦ RelCWComplex.FiniteType.finite_cell 0
            exact inferInstanceAs (Finite (PUnit.{max u v + 1} ⊕ _))
  | succ n => have : ∀ i : ι, Finite (cell (univ : Set (X i)) (n + 1)) :=
                fun _ ↦ RelCWComplex.FiniteType.finite_cell (n + 1)
              exact inferInstanceAs (Finite (Σ i : ι, cell (univ : Set (X i)) (n + 1)))

private theorem wedgeCell_eventually_isEmpty :
    ∀ᶠ n in Filter.atTop, IsEmpty (wedgeCell x hx n) := by
  have hall : ∀ i : ι, ∀ᶠ n in Filter.atTop, IsEmpty (cell (univ : Set (X i)) n) :=
    fun i ↦ RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
  refine ((Filter.eventually_ge_atTop 1).and (Filter.eventually_all.2 hall)).mono fun n ⟨hn, h⟩ ↦
    ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact ⟨fun ⟨i, c⟩ ↦ (h i).false c⟩

/-- **Finite CW structure on a finite wedge sum.** Given a finite family of Hausdorff finite CW
complexes `(X i, x i)` whose basepoints lie in the `0`-skeleton `skeletonLT _ 1`, the wedge sum
`WedgeSum x` carries a finite classical CW structure on `univ : Set (WedgeSum x)` obtained by
identifying the `0`-cells corresponding to `x i` into a single `0`-cell `base x`. -/
@[instance_reducible]
def cwComplexUniv : CWComplex (univ : Set (WedgeSum x)) :=
  Topology.CWComplex.mkFinite (univ : Set (WedgeSum x)) (wedgeCell x hx) (wedgeCellMap x hx)
    (wedgeCell_eventually_isEmpty x hx) (wedgeCell_finite x hx)
    (wedgeCellMap_source_eq x hx) (wedgeCellMap_continuousOn x hx)
    (wedgeCellMap_continuousOn_symm x hx) (wedgeCellMap_pairwiseDisjoint x hx)
    (wedgeCellMap_mapsTo x hx) (wedgeCellMap_union x hx)

/-- The CW structure `cwComplexUniv x hx` on `WedgeSum x` is finite. -/
theorem finite_cwComplexUniv :
    let _ := cwComplexUniv x hx; RelCWComplex.Finite (univ : Set (WedgeSum x)) :=
  Topology.CWComplex.finite_mkFinite (univ : Set (WedgeSum x)) (wedgeCell x hx)
    (wedgeCellMap x hx) _ _ _ _ _ _ _ _

/-- The wedge point `base x` belongs to the `0`-skeleton of `cwComplexUniv x hx`. -/
theorem base_mem_skeletonLT_one :
    let _ := cwComplexUniv x hx; base x ∈ skeletonLT (univ : Set (WedgeSum x)) 1 :=
  let _ := cwComplexUniv x hx
  Topology.CWComplex.mem_skeletonLT_iff.2 ⟨0, zero_lt_one, .inl PUnit.unit, 0, by simp, rfl⟩

/-- Each summand `range (incl x i)` is a subcomplex of `cwComplexUniv x hx`. -/
def summandSubcomplex (i : ι) :
    let _ := cwComplexUniv x hx; Subcomplex (univ : Set (WedgeSum x)) :=
  let _ := cwComplexUniv x hx
  Topology.CWComplex.Subcomplex.mk' (univ : Set (WedgeSum x)) (range (incl x i))
    (summandCellSet x hx i) (fun n c ↦ summandCell_closedCell_subset x hx i n c.val c.property)
    (subset_antisymm (iUnion₂_subset fun n c ↦ (image_mono ball_subset_closedBall).trans
      (summandCell_closedCell_subset x hx i n c.val c.property)) <| by
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ ⋃ (n : ℕ) (d : cell (univ : Set (X i)) n),
          openCell (C := (univ : Set (X i))) n d := by
        rw [Topology.CWComplex.iUnion_openCell_eq_complex]; exact mem_univ a
      obtain ⟨n, d, hd⟩ := mem_iUnion₂.1 ha
      cases n with
      | zero =>
        rw [openCell_zero_eq_singleton, mem_singleton_iff] at hd
        have ha_eq :=
          hd.trans (congrArg (map (C := (univ : Set (X i))) 0 d) (Subsingleton.elim ![] 0))
        by_cases hd0 : d = baseCell x (hx i)
        · subst hd0; rw [ha_eq, map_baseCell, incl_apply_self]
          exact mem_iUnion₂.2 ⟨0, ⟨.inl PUnit.unit, Or.inl rfl⟩, 0, by simp, rfl⟩
        · rw [ha_eq]
          exact mem_iUnion₂.2 ⟨0, ⟨.inr ⟨i, ⟨d, hd0⟩⟩, Or.inr ⟨⟨d, hd0⟩, rfl⟩⟩, 0, by simp, rfl⟩
      | succ n =>
        refine mem_iUnion₂.2 ⟨n + 1, ⟨⟨i, d⟩, rfl⟩, ?_⟩
        change incl x i a ∈ wedgeCellMap x hx (n + 1) ⟨i, d⟩ '' ball 0 1
        rw [wedgeCellMap_image_succ]; exact ⟨a, hd, rfl⟩)

@[simp] theorem coe_summandSubcomplex (i : ι) :
    let _ := cwComplexUniv x hx
    ((summandSubcomplex x hx i : Subcomplex (univ : Set (WedgeSum x))) : Set (WedgeSum x)) =
      range (incl x i) := by dsimp only; rw [summandSubcomplex]; rfl

/-- For nonempty finite index types, the supremum of all summand subcomplexes is `⊤`. -/
theorem iSup_summandSubcomplex [Nonempty ι] :
    let _ := cwComplexUniv x hx; (⨆ i : ι, summandSubcomplex x hx i) = ⊤ := by
  let _ := cwComplexUniv x hx
  rw [Subcomplex.eq_iff, Topology.CWComplex.Subcomplex.coe_iSup, Subcomplex.coe_top]
  simp only [coe_summandSubcomplex]; refine eq_univ_of_forall fun w ↦ ?_
  induction w using WedgeSum.ind with
  | base => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact mem_iUnion.2 ⟨i₀, x i₀, incl_apply_self i₀⟩
  | incl i a => exact mem_iUnion.2 ⟨i, a, rfl⟩

/-- Any two distinct summand subcomplexes intersect exclusively in `{base x}`. -/
theorem coe_inf_summandSubcomplex {i j : ι} (hij : i ≠ j) :
    let _ := cwComplexUniv x hx
    ((summandSubcomplex x hx i ⊓ summandSubcomplex x hx j : Subcomplex (univ : Set (WedgeSum x))) :
        Set (WedgeSum x)) = {base x} := by
  dsimp only; let _ := cwComplexUniv x hx
  rw [Subcomplex.coe_inf, coe_summandSubcomplex, coe_summandSubcomplex]
  ext w; simp only [mem_inter_iff, mem_range, mem_singleton_iff]; constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩; rcases incl_eq_incl_iff.1 hb.symm with ⟨ha, _⟩ | hSig
    exacts [by rw [ha, incl_apply_self], False.elim (hij (congrArg Sigma.fst hSig))]
  · rintro rfl; exact ⟨⟨x i, incl_apply_self i⟩, ⟨x j, incl_apply_self j⟩⟩

include hx in
/-- If each summand `(X i, x i)` is a Hausdorff finite CW complex with `x i` in its `0`-skeleton,
then `WedgeSum x` has `TauCeti.FiniteCWType`. -/
theorem finiteCWType_of_cwComplex : TauCeti.FiniteCWType (WedgeSum x) :=
  let _ := cwComplexUniv x hx; have := finite_cwComplexUniv x hx
  have := TauCeti.FiniteCWType.of_cwComplex (univ : Set (WedgeSum x))
  (Homeomorph.Set.univ (WedgeSum x)).symm.finiteCWType

end CWStructure

section CardAndBool

/-- The `0`-cells of `cwComplexUniv x hx` consist of one wedge `0`-cell together with the
remaining `0`-cells of each summand `X i`. -/
theorem nat_card_cell_cwComplexUniv_zero {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, CWComplex (@univ (X i))]
    [∀ i, RelCWComplex.Finite (@univ (X i))] (x : ∀ i, X i)
    (hx : ∀ i, x i ∈ skeletonLT (@univ (X i)) 1) :
    let _ := cwComplexUniv x hx
    Nat.card (cell (univ : Set (WedgeSum x)) 0) =
      1 + ∑ i : ι, (Nat.card (cell (univ : Set (X i)) 0) - 1) := by
  classical
  have : ∀ i : ι, Finite (cell (univ : Set (X i)) 0) :=
    fun _ ↦ RelCWComplex.FiniteType.finite_cell 0
  change Nat.card (wedgeCell x hx 0) = _; dsimp only [wedgeCell]
  rw [Nat.card_sum, Nat.card_unique, nat_card_sigma]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : Fintype (cell (univ : Set (X i)) 0) := Fintype.ofFinite _
  have heq := Fintype.card_subtype_compl (fun c : cell (univ : Set (X i)) 0 ↦ c = baseCell x (hx i))
  rw [Fintype.card_subtype_eq] at heq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega

/-- For `m ≥ 0`, the `(m + 1)`-cells of `cwComplexUniv x hx` are the disjoint union of the
`(m + 1)`-cells of the summands `X i`. -/
theorem nat_card_cell_cwComplexUniv_succ {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, CWComplex (@univ (X i))]
    [∀ i, RelCWComplex.Finite (@univ (X i))] (x : ∀ i, X i)
    (hx : ∀ i, x i ∈ skeletonLT (@univ (X i)) 1) (m : ℕ) :
    let _ := cwComplexUniv x hx
    Nat.card (cell (univ : Set (WedgeSum x)) (m + 1)) =
      ∑ i : ι, Nat.card (cell (univ : Set (X i)) (m + 1)) :=
  have : ∀ i : ι, Finite (cell (univ : Set (X i)) (m + 1)) :=
    fun _ ↦ RelCWComplex.FiniteType.finite_cell (m + 1)
  nat_card_sigma _

/-- For a binary wedge sum over `Bool`, the two summand subcomplexes join to `⊤`. -/
theorem summandSubcomplex_sup_bool {X : Bool → Type v} [∀ b, TopologicalSpace (X b)]
    [∀ b, T2Space (X b)] [∀ b, CWComplex (@univ (X b))] [∀ b, RelCWComplex.Finite (@univ (X b))]
    (x : ∀ b, X b) (hx : ∀ b, x b ∈ skeletonLT (@univ (X b)) 1) :
    let _ := cwComplexUniv x hx
    summandSubcomplex x hx false ⊔ summandSubcomplex x hx true = ⊤ := by
  dsimp only; let _ := cwComplexUniv x hx
  rw [Subcomplex.eq_iff, Subcomplex.coe_sup, Subcomplex.coe_top, coe_summandSubcomplex,
    coe_summandSubcomplex]
  refine eq_univ_of_forall fun w ↦ ?_; induction w using WedgeSum.ind with
  | base => exact Or.inl ⟨x false, incl_apply_self false⟩
  | incl b a => cases b <;> [left; right] <;> exact ⟨a, rfl⟩

/-- For a binary wedge sum over `Bool`, the intersection of the two summand subcomplexes is
`{base x}`. -/
theorem coe_inf_summandSubcomplex_bool {X : Bool → Type v} [∀ b, TopologicalSpace (X b)]
    [∀ b, T2Space (X b)] [∀ b, CWComplex (@univ (X b))] [∀ b, RelCWComplex.Finite (@univ (X b))]
    (x : ∀ b, X b) (hx : ∀ b, x b ∈ skeletonLT (@univ (X b)) 1) :
    let _ := cwComplexUniv x hx
    ((summandSubcomplex x hx false ⊓ summandSubcomplex x hx true :
        Subcomplex (univ : Set (WedgeSum x))) : Set (WedgeSum x)) = {base x} :=
  coe_inf_summandSubcomplex x hx Bool.false_ne_true

end CardAndBool

end FiniteCWStructure

/-! ### 4. Pointed & Unpointed Homotopy Congruence and Contractible Summand Absorption -/

section HomotopyInvariance

private theorem pointedHomotopyEquivCongr_rel {ι : Type u} {A : ι → Type v} {B : ι → Type w}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] {a : ∀ i, A i} {b : ∀ i, B i}
    (p : ∀ i, C(A i, B i)) (hp : ∀ i, p i (a i) = b i)
    (q : ∀ i, C(B i, A i)) (hq : ∀ i, q i (b i) = a i)
    (h : ∀ i, ((q i).comp (p i)).HomotopicRel (ContinuousMap.id (A i)) {a i}) :
    ((lift (fun i ↦ (incl a i).comp (q i)) (base a) fun i ↦ by simp [hq i, incl_apply_self]).comp
      (lift (fun i ↦ (incl b i).comp (p i)) (base b)
        fun i ↦ by simp [hp i, incl_apply_self])).HomotopicRel
      (ContinuousMap.id (WedgeSum a)) {base a} := by
  rw [homotopicRel_iff (mem_singleton (base a))]
  refine ⟨by simp, fun i ↦ ?_⟩
  rw [preimage_incl_singleton_base]
  obtain ⟨H⟩ := h i
  exact ⟨(H.compContinuousMap (incl a i)).cast (by ext z; simp) (by ext z; simp)⟩

section Congruence

variable {ι : Type u} {X : ι → Type v} {Y : ι → Type w}
  [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {x : ∀ i, X i} {y : ∀ i, Y i}

/-- **Pointed homotopy congruence for wedge sums.** Pointed homotopy equivalences
`(X i, x i) ≃_* (Y i, y i)` induce a pointed homotopy equivalence
`(WedgeSum x, base x) ≃_* (WedgeSum y, base y)`. -/
def pointedHomotopyEquivCongr (e : ∀ i, TauCeti.PointedHomotopyEquiv (X i) (x i) (Y i) (y i)) :
    TauCeti.PointedHomotopyEquiv (WedgeSum x) (base x) (WedgeSum y) (base y) where
  toFun := lift (fun i ↦ (incl y i).comp (e i).toFun) (base y) fun i ↦ by simp [incl_apply_self]
  map_basepoint_toFun := lift_base _ _ _
  invFun := lift (fun i ↦ (incl x i).comp (e i).invFun) (base x) fun i ↦ by simp [incl_apply_self]
  map_basepoint_invFun := lift_base _ _ _
  left_inv := pointedHomotopyEquivCongr_rel (fun i ↦ (e i).toFun)
    (fun i ↦ (e i).map_basepoint_toFun) (fun i ↦ (e i).invFun)
    (fun i ↦ (e i).map_basepoint_invFun) (fun i ↦ (e i).left_inv)
  right_inv := pointedHomotopyEquivCongr_rel (fun i ↦ (e i).invFun)
    (fun i ↦ (e i).map_basepoint_invFun) (fun i ↦ (e i).toFun)
    (fun i ↦ (e i).map_basepoint_toFun) (fun i ↦ (e i).right_inv)

theorem pointedHomotopyEquivCongr_base
    (e : ∀ i, TauCeti.PointedHomotopyEquiv (X i) (x i) (Y i) (y i)) :
    pointedHomotopyEquivCongr e (base x) = base y := (pointedHomotopyEquivCongr e).map_basepoint

@[simp, grind =] theorem pointedHomotopyEquivCongr_incl
    (e : ∀ i, TauCeti.PointedHomotopyEquiv (X i) (x i) (Y i) (y i)) (i : ι) (a : X i) :
    pointedHomotopyEquivCongr e (incl x i a) = incl y i (e i a) := by
  change (pointedHomotopyEquivCongr e).toFun (incl x i a) = _; simp [pointedHomotopyEquivCongr]

@[simp, grind =] theorem pointedHomotopyEquivCongr_symm_incl
    (e : ∀ i, TauCeti.PointedHomotopyEquiv (X i) (x i) (Y i) (y i)) (i : ι) (b : Y i) :
    (pointedHomotopyEquivCongr e).symm (incl y i b) = incl x i ((e i).symm b) := by
  rw [TauCeti.PointedHomotopyEquiv.symm_def]
  change (pointedHomotopyEquivCongr e).invFun (incl y i b) = _; simp [pointedHomotopyEquivCongr]

/-- Unpointed homotopy equivalence `WedgeSum x ≃ₕ WedgeSum y` induced by pointed homotopy
equivalences on the summands. -/
def homotopyEquivCongrRel (e : ∀ i, TauCeti.PointedHomotopyEquiv (X i) (x i) (Y i) (y i)) :
    WedgeSum x ≃ₕ WedgeSum y := pointedHomotopyEquivToHomotopyEquiv (pointedHomotopyEquivCongr e)

/-- **Pointed homotopy congruence from unpointed homotopy equivalences under basepoint HEP.**
If `{x i}` and `{y i}` are closed with the homotopy extension property and each `e i : X i ≃ₕ Y i`
maps `x i` into the same path component as `y i`, then `(WedgeSum x, base x) ≃_* (WedgeSum y,
base y)`. -/
theorem pointedHomotopyEquivCongr_of_hep (hxcl : ∀ i, IsClosed ({x i} : Set (X i)))
    (hx : ∀ i, TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i)))
    (hycl : ∀ i, IsClosed ({y i} : Set (Y i)))
    (hy : ∀ i, TauCeti.HasHomotopyExtensionProperty ({y i} : Set (Y i)))
    (e : ∀ i, X i ≃ₕ Y i) (hjoin : ∀ i, Joined (e i (x i)) (y i)) :
    Nonempty (TauCeti.PointedHomotopyEquiv (WedgeSum x) (base x) (WedgeSum y) (base y)) :=
  ⟨pointedHomotopyEquivCongr fun i ↦ Classical.choice
    (pointedHomotopyEquivOfHomotopyEquiv (hxcl i) (hx i) (hycl i) (hy i) (e i) (hjoin i))⟩

/-- Unpointed homotopy congruence `WedgeSum x ≃ₕ WedgeSum y` from unpointed homotopy equivalences
when all basepoint singletons are closed and have the homotopy extension property and `e i (x i)`
is joined to `y i`. -/
theorem homotopyEquivCongr_of_hep (hxcl : ∀ i, IsClosed ({x i} : Set (X i)))
    (hx : ∀ i, TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i)))
    (hycl : ∀ i, IsClosed ({y i} : Set (Y i)))
    (hy : ∀ i, TauCeti.HasHomotopyExtensionProperty ({y i} : Set (Y i)))
    (e : ∀ i, X i ≃ₕ Y i) (hjoin : ∀ i, Joined (e i (x i)) (y i)) :
    Nonempty (WedgeSum x ≃ₕ WedgeSum y) :=
  let ⟨pe⟩ := pointedHomotopyEquivCongr_of_hep hxcl hx hycl hy e hjoin
  ⟨pointedHomotopyEquivToHomotopyEquiv pe⟩

/-- Unpointed homotopy congruence `WedgeSum x ≃ₕ WedgeSum y` when every `Y i` is path-connected
and all basepoint singletons are closed with the homotopy extension property. -/
theorem homotopyEquivCongr_of_pathConnected [∀ i, PathConnectedSpace (Y i)]
    (hxcl : ∀ i, IsClosed ({x i} : Set (X i)))
    (hx : ∀ i, TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i)))
    (hycl : ∀ i, IsClosed ({y i} : Set (Y i)))
    (hy : ∀ i, TauCeti.HasHomotopyExtensionProperty ({y i} : Set (Y i)))
    (e : ∀ i, X i ≃ₕ Y i) : Nonempty (WedgeSum x ≃ₕ WedgeSum y) :=
  homotopyEquivCongr_of_hep hxcl hx hycl hy e fun _ ↦ PathConnectedSpace.joined _ _

end Congruence

/-- **Finite CW type for wedge sums.** A finite wedge sum of spaces of finite CW type whose
basepoints have the homotopy extension property itself has `TauCeti.FiniteCWType`. -/
theorem finiteCWType {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) [∀ i, TauCeti.FiniteCWType (X i)]
    (hHEP : ∀ i, TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    TauCeti.FiniteCWType (WedgeSum x) := by
  choose Z _ _ _ _ he using fun i ↦ TauCeti.FiniteCWType.exists_homotopyEquiv_univ (X i)
  have hjoin_ex : ∀ i : ι, ∃ z : Z i,
      z ∈ skeletonLT (univ : Set (Z i)) 1 ∧ Joined (he i |>.some (x i)) z := fun i ↦ by
    obtain ⟨a, ha⟩ := TauCeti.exists_joined_skeletonLT (C := (univ : Set (Z i)))
      (n := 0) (A := (skeletonLT (univ : Set (Z i)) 1 : Set (Z i))) rfl (Set.subset_univ _)
      ⟨(he i).some (x i), mem_univ _⟩
    exact ⟨a.val, a.property, (ha.map continuous_subtypeVal).symm⟩
  choose z hz_skel hz_join using hjoin_ex
  let pe := fun i ↦ Classical.choice (pointedHomotopyEquivOfHomotopyEquivSameUniv (hHEP i)
    (TauCeti.hasHomotopyExtensionProperty_singleton_of_cwComplex (z i))
    (he i).some (hz_join i))
  exact (homotopyEquivCongrRel pe).finiteCWType (h := finiteCWType_of_cwComplex z hz_skel)

/-- **Contractible summand absorption (pointed).** If every summand `X i` with `i ∉ s` is
contractible and `{x i} ⊆ X i` has the homotopy extension property, then
`(WedgeSum x, base x) ≃_* (WedgeSum (fun i : s ↦ x i.1), base _)`. -/
theorem pointedHomotopyEquivSubfamily_of_contractible {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) (s : Set ι)
    (hs : ∀ i, i ∉ s →
      ContractibleSpace (X i) ∧ TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    Nonempty (TauCeti.PointedHomotopyEquiv (WedgeSum x) (base x)
      (WedgeSum (fun i : s ↦ x i.val)) (base (fun i : s ↦ x i.val))) := by
  classical
  have hcontr_rel : ∀ i, i ∉ s →
      (ContinuousMap.id (X i)).HomotopicRel (.const (X i) (x i)) {x i} := fun i hi ↦ by
    obtain ⟨hC, hHEP⟩ := hs i hi; have : ContractibleSpace (X i) := hC
    obtain ⟨e⟩ := ContractibleSpace.hequiv (X i) PUnit.{v + 1}
    obtain ⟨g, -, hgf, _⟩ := TauCeti.HasHomotopyExtensionProperty.exists_basedInverse_homotopicRel
      hHEP (isClopen_discrete {PUnit.unit}).hasHomotopyExtensionProperty e (Subsingleton.elim _ _)
    have hconst : g.comp e.toFun = ContinuousMap.const (X i) (x i) := by
      ext a; rw [ContinuousMap.comp_apply, show e a = PUnit.unit from Subsingleton.elim _ _]
      simpa using hgf.fst_eq_snd (mem_singleton (x i))
    exact hconst ▸ hgf.symm
  let f : C(WedgeSum x, WedgeSum (fun i : s ↦ x i.val)) :=
    lift (fun i ↦ if hi : i ∈ s then incl (fun j : s ↦ x j.val) ⟨i, hi⟩
        else ContinuousMap.const (X i) (base (fun j : s ↦ x j.val)))
      (base (fun j : s ↦ x j.val)) fun i ↦ by split_ifs with hi; exacts [incl_apply_self _, rfl]
  let g : C(WedgeSum (fun i : s ↦ x i.val), WedgeSum x) :=
    lift (fun i : s ↦ incl x i.val) (base x) (fun i ↦ incl_apply_self i.val)
  have hfg : f.comp g = ContinuousMap.id _ :=
    hom_ext (by simp [f, g]) fun i ↦ by ext a; simp [f, g, i.property]
  have hgf : (g.comp f).HomotopicRel (ContinuousMap.id (WedgeSum x)) {base x} := by
    rw [homotopicRel_iff (mem_singleton (base x))]
    refine ⟨by simp [f, g], fun i ↦ ?_⟩
    rw [preimage_incl_singleton_base]
    by_cases hi : i ∈ s
    · exact ⟨(ContinuousMap.HomotopyRel.refl (incl x i) {x i}).cast
        (by ext a; simp [f, g, hi]) (by ext a; simp)⟩
    · obtain ⟨H⟩ := hcontr_rel i hi
      exact ⟨(H.symm.compContinuousMap (incl x i)).cast
        (by ext a; simp [f, g, hi, incl_apply_self]) (by ext a; simp)⟩
  exact ⟨⟨f, lift_base _ _ _, g, lift_base _ _ _, hgf, by rw [hfg]; exact .refl _⟩⟩

/-- **Contractible summand absorption (unpointed).** Dropping contractible summands whose
basepoints have the homotopy extension property yields a homotopy equivalence
`WedgeSum x ≃ₕ WedgeSum (fun i : s ↦ x i.1)`. -/
theorem homotopyEquivSubfamily_of_contractible {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) (s : Set ι)
    (hs : ∀ i, i ∉ s →
      ContractibleSpace (X i) ∧ TauCeti.HasHomotopyExtensionProperty ({x i} : Set (X i))) :
    Nonempty (WedgeSum x ≃ₕ WedgeSum (fun i : s ↦ x i.val)) :=
  let ⟨pe⟩ := pointedHomotopyEquivSubfamily_of_contractible x s hs
  ⟨pointedHomotopyEquivToHomotopyEquiv pe⟩

end HomotopyInvariance

/-! ### 5. Positive `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` discrete witness: the wedge of two pointed copies of `(Bool, true)`
is nontrivial and has cardinality `3`. -/
theorem nontrivial_constBool_fin_two :
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ true) ∧
      Nat.card (WedgeSum fun _ : Fin 2 ↦ true) = 3 := by
  refine ⟨⟨⟨incl _ 0 false, incl _ 1 false, ?_⟩⟩, ?_⟩
  · intro h; rcases incl_eq_incl_iff.1 h with ⟨h0, _⟩ | hSig
    exacts [Bool.false_ne_true h0, absurd (congrArg Sigma.fst hSig) (by decide)]
  · rw [Nat.card_congr (constBoolHomeomorphFin 2).toEquiv, Nat.card_fin]

/-- Positive `[Nontrivial]` CW witness: the wedge of two pointed copies of the Euclidean circle
`sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` at `TauCeti.spherePole` is nontrivial, of finite CW
type, and has the homotopy extension property at its wedge point. -/
theorem nontrivial_wedgeSum_sphereOne_fin_two :
    let hcard : Fintype.card (Fin 2) = 1 + 1 := by simp
    let p₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨TauCeti.spherePole hcard, TauCeti.spherePole_mem_sphere hcard⟩
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ p₁) ∧
      TauCeti.FiniteCWType (WedgeSum fun _ : Fin 2 ↦ p₁) ∧
      TauCeti.HasHomotopyExtensionProperty
        ({base (fun _ : Fin 2 ↦ p₁)} : Set (WedgeSum fun _ : Fin 2 ↦ p₁)) := by
  intro hcard p₁; let _ := TauCeti.sphereCWComplex hcard
  have := TauCeti.finite_sphereCWComplex hcard
  have hp₁_hep : TauCeti.HasHomotopyExtensionProperty
      ({p₁} : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TauCeti.hasHomotopyExtensionProperty_singleton (Set.notMem_empty _)
  have hNT : Nontrivial (WedgeSum fun _ : Fin 2 ↦ p₁) := by
    refine ⟨⟨incl _ 0 ⟨-p₁.val, by simp⟩, incl _ 1 ⟨-p₁.val, by simp⟩, fun h ↦ ?_⟩⟩
    rcases incl_eq_incl_iff.1 h with ⟨h0, _⟩ | hSig
    exacts [neg_ne_self_sphere p₁ (Subtype.ext (congrArg Subtype.val h0)),
      absurd (congrArg Sigma.fst hSig) (by decide)]
  exact ⟨hNT, finiteCWType (fun _ : Fin 2 ↦ p₁) (fun _ ↦ hp₁_hep),
    hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton) fun _ ↦ hp₁_hep⟩

private theorem circle_hasHomotopyExtensionProperty_one :
    TauCeti.HasHomotopyExtensionProperty ({(1 : Circle)} : Set Circle) := by
  let e := uniqueHomeomorph (fun _ : PUnit ↦ (1 : Circle))
  have himg : e '' {base (fun _ : PUnit ↦ (1 : Circle))} = {(1 : Circle)} := by ext y; simp [e]
  simpa [himg] using
    (TauCeti.hasHomotopyExtensionProperty_singleton_of_cwComplex
      (base (fun _ : PUnit ↦ (1 : Circle)))).image e

/-- Positive `[Nontrivial]` witness for `WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))`: it is
nontrivial, of finite CW type, and has the homotopy extension property at its wedge point. -/
theorem nontrivial_wedgeSum_circle_fin_two_cw :
    Nontrivial (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      TauCeti.FiniteCWType (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      TauCeti.HasHomotopyExtensionProperty
        ({base (fun _ : Fin 2 ↦ (1 : Circle))} :
          Set (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) := by
  have h1 : (-1 : Circle) ≠ 1 := fun h ↦ by
    have h1c : (-1 : ℂ) = 1 := congrArg Subtype.val h; norm_num at h1c
  have hNT : Nontrivial (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) := ⟨⟨incl _ 0 (-1), incl _ 1 (-1),
    fun h ↦ (incl_eq_incl_iff.1 h).elim (fun ⟨h0, _⟩ ↦ h1 h0)
      (fun hSig ↦ absurd (congrArg Sigma.fst hSig) (by decide))⟩⟩
  have hCW : TauCeti.FiniteCWType (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) :=
    let _ := TauCeti.FiniteCWType.of_cwComplex (univ : Set (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)))
    (Homeomorph.Set.univ _).symm.finiteCWType
  exact ⟨hNT, hCW, hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
    fun _ ↦ circle_hasHomotopyExtensionProperty_one⟩

private theorem real_hasHomotopyExtensionProperty_zero :
    TauCeti.HasHomotopyExtensionProperty ({(0 : ℝ)} : Set ℝ) := by
  let r : C(I × ℝ, I × ℝ) :=
    ⟨fun p ↦ (⟨max 0 ((p.1 : ℝ) - |p.2|), le_max_left _ _,
        max_le zero_le_one ((sub_le_self _ (abs_nonneg p.2)).trans p.1.property.2)⟩,
      max 0 (p.2 - p.1) + min 0 (p.2 + p.1)), by fun_prop⟩
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction isClosed_singleton (r := r) ?_ ?_
  · rintro ⟨t, a⟩; rw [TauCeti.mem_cylinderExtensionDomain_iff]
    rcases le_total (t : ℝ) |a| with hta | hat
    · left; ext; simp [r, hta]
    · right; rw [mem_singleton_iff]; rcases le_total 0 a with ha | ha
      · have h1 : a - t ≤ 0 := by rw [abs_of_nonneg ha] at hat; linarith
        simp [r, h1, show (0 : ℝ) ≤ a + t by linarith [t.property.1]]
      · have h2 : 0 ≤ a + t := by rw [abs_of_nonpos ha] at hat; linarith
        simp [r, show a - t ≤ 0 by linarith [t.property.1], h2]
  · rintro ⟨t, a⟩ hw; rw [TauCeti.mem_cylinderExtensionDomain_iff] at hw
    rcases hw with rfl | rfl
    · ext <;> [simp [r]; (dsimp [r]; rcases le_total 0 a with ha | ha <;> simp [ha])]
    · ext <;> simp [r, t.property.1]

/-- Positive contractible-summand absorption witness: `(Circle, 1) ∨ (ℝ, 0)` is homotopy
equivalent to `Circle`. -/
theorem homotopyEquiv_circle_real_circle :
    Nonempty (WedgeSum (pairPt (1 : Circle) (0 : ℝ)) ≃ₕ Circle) := by
  obtain ⟨e1⟩ := homotopyEquivSubfamily_of_contractible (pairPt (1 : Circle) (0 : ℝ)) {false}
    fun b hb ↦ by cases b with
      | false => exact False.elim (hb rfl)
      | true => exact ⟨inferInstanceAs _, real_hasHomotopyExtensionProperty_zero⟩
  let _ : Unique ({b : Bool // b ∈ ({false} : Set Bool)}) :=
    ⟨⟨⟨false, rfl⟩⟩, fun ⟨b, hb⟩ ↦ by cases b with | false => rfl | true => simp at hb⟩
  exact ⟨e1.trans (uniqueHomeomorph (fun i : ({false} : Set Bool) ↦
    pairPt (1 : Circle) (0 : ℝ) i.val)).toHomotopyEquiv⟩

end Witnesses

end TauCeti.WedgeSum

end

end
