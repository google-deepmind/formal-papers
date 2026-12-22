module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic

import PaperLib.Combinatorics.CoxeterPoset.WeakLattice

/-!
# Right-Angled Coxeter Systems, Labeled Heaps, and Fully Commutative Elements

This module develops right-angled Coxeter matrices, Viennot–Stembridge labeled heaps, Stembridge's
theory of fully commutative elements and word heaps in arbitrary Coxeter systems, the Hart–Rowley
ancestor property on weak right intervals, and simple-reflection conjugacy rigidity in right-angled
systems.

## Main declarations

* `CoxeterMatrix.IsRightAngled`, `CoxeterMatrix.isRightAngled_iff`,
  `CoxeterMatrix.isRightAngled_iff_le_two`, `CoxeterMatrix.IsRightAngled.comap`,
  `CoxeterMatrix.isRightAngled_I_zero`, `CoxeterMatrix.not_isRightAngled_I_succ`.
* `LabeledHeap.Heap`, `LabeledHeap.HeapHom`, `LabeledHeap.HeapIso`, `LabeledHeap.Heap.subheap`,
  `LabeledHeap.HeapHom.exists_inv_iff_exists_heapIso`, `LabeledHeap.HeapIso.restrictSubheap`,
  `LabeledHeap.Heap.subheapUnivIso`, `LabeledHeap.Heap.subheapSubheapIso`.
* `CoxeterMatrix.IsCommMove`, `CoxeterMatrix.CommEquivalent`, `CoxeterSystem.IsFullyCommutative`,
  `CoxeterSystem.isFullyCommutative_iff_forall_not_isBraidMoveOfLen`,
  `CoxeterMatrix.IsRightAngled.isFullyCommutative`,
  `CoxeterSystem.IsFullyCommutative.of_rightWeakLE`,
  `CoxeterSystem.IsFullyCommutative.of_leftWeakLE`.
* `CoxeterMatrix.WordPos`, `CoxeterMatrix.wordHeap`, `CoxeterMatrix.IsCommMove.heapIso`,
  `CoxeterMatrix.CommEquivalent.heapIso`, `CoxeterSystem.IsFullyCommutative.wordHeap_iso`,
  `CoxeterSystem.heap`, `CoxeterSystem.IsFullyCommutative.heapIsoWordHeap`.
* `CoxeterSystem.HasAncestorProperty`, `CoxeterSystem.HartRowleyConjecture`,
  `CoxeterSystem.exists_max_involution_rightWeakLE`.
* `CoxeterMatrix.IsRightAngled.simple_isConj_iff`,
  `CoxeterMatrix.IsRightAngled.eq_of_conj_simple_eq`,
  `CoxeterSystem.not_isFullyCommutative_I_one_longest`.

## References

* Harrison Gimenez, *On the Weak Right Order of a Right-Angled Coxeter System*, arXiv:2606.21104
  (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Right-angled Coxeter matrices -/

namespace CoxeterMatrix
/-- A Coxeter matrix `M` is *right-angled* if every off-diagonal entry equals `2` or `0` (`∞`). -/
def IsRightAngled {B : Type*} (M : CoxeterMatrix B) : Prop :=
  ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0

theorem isRightAngled_def {B : Type*} (M : CoxeterMatrix B) :
    M.IsRightAngled = (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) := (rfl)

@[grind =] theorem isRightAngled_iff {B : Type*} {M : CoxeterMatrix B} :
    M.IsRightAngled ↔ ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0 := Iff.rfl

/-- Under `ℕ`-encoding (`0` for `∞`), `M` is right-angled iff every entry is at most `2`. -/
theorem isRightAngled_iff_le_two {B : Type*} {M : CoxeterMatrix B} :
    M.IsRightAngled ↔ ∀ i j : B, M i j ≤ 2 := by
  refine ⟨fun h i j ↦ ?_, fun h i j hij ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rcases h i j hij with h2 | h0 <;> omega
  · have hne1 := M.off_diagonal i j hij; have hle := h i j; omega

/-- In a right-angled Coxeter matrix, distinct indices with `M i j ≠ 2` satisfy `M i j = 0`. -/
theorem IsRightAngled.eq_zero_of_ne_two {B : Type*} {M : CoxeterMatrix B}
    (hM : M.IsRightAngled) {i j : B} (hij : i ≠ j) (h2 : M i j ≠ 2) : M i j = 0 :=
  (hM i j hij).resolve_left h2

/-- Pulling back a right-angled Coxeter matrix along an injective map preserves right-angledness. -/
theorem IsRightAngled.comap {B B' : Type*} {M : CoxeterMatrix B} (hM : M.IsRightAngled)
    {f : B' → B} (hf : Function.Injective f) : (M.comap hf).IsRightAngled := fun i j hij ↦ by
  rw [comap_apply]; exact hM (f i) (f j) (hf.ne hij)

/-- Reindexing a right-angled Coxeter matrix along an equivalence preserves right-angledness. -/
theorem IsRightAngled.reindex {B B' : Type*} {M : CoxeterMatrix B} (hM : M.IsRightAngled)
    (e : B ≃ B') : (M.reindex e).IsRightAngled := fun i j hij ↦ by
  rw [reindex_apply]; exact hM (e.symm i) (e.symm j) (e.symm.injective.ne hij)

/-- The dihedral Coxeter matrix `CoxeterMatrix.I 0` ($I_2(2)$) is right-angled. -/
theorem isRightAngled_I_zero : (CoxeterMatrix.I 0).IsRightAngled := by
  intro i j hij; left; simp [CoxeterMatrix.I, hij]

/-- For every `k : ℕ`, `CoxeterMatrix.I (k + 1)` ($I_2(k + 3)$) is not right-angled. -/
theorem not_isRightAngled_I_succ (k : ℕ) : ¬ (CoxeterMatrix.I (k + 1)).IsRightAngled := by
  intro h; have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hentry : CoxeterMatrix.I (k + 1) 0 1 = k + 3 := by simp [CoxeterMatrix.I, h01]
  rcases h 0 1 h01 with h2 | h0 <;> omega
end CoxeterMatrix

/-! ### 2. Labeled heaps, morphisms, isomorphisms, and induced subheaps -/

namespace LabeledHeap

/-- An `α`-labeled heap (`Heap α`), consisting of a partially ordered vertex carrier `Carrier` and
a labeling map `label : Carrier → α`. -/
structure Heap.{v, u} (α : Type u) : Type (max u (v + 1)) where
  /-- The underlying partially ordered vertex type of the heap. -/
  Carrier : Type v
  /-- The partial order equipping `Carrier`. -/
  [instPartialOrder : PartialOrder Carrier]
  /-- The `α`-labeling function on vertices of the heap. -/
  label : Carrier → α
attribute [instance] Heap.instPartialOrder
universe v u in
/-- Coercion from an `α`-heap to its underlying partially ordered vertex carrier. -/
instance Heap.instCoeSort (α : Type u) : CoeSort (Heap.{v, u} α) (Type v) := ⟨Heap.Carrier⟩

universe v₁ v₂ u in
/-- A morphism of `α`-labeled heaps `φ : HeapHom H₁ H₂`, i.e., a monotone map preserving labels. -/
structure HeapHom {α : Type u} (H₁ : Heap.{v₁, u} α) (H₂ : Heap.{v₂, u} α) where
  /-- The underlying map between heap carriers. -/
  toFun : H₁ → H₂
  /-- Monotonicity of `toFun` with respect to the heap partial orders. -/
  monotone' : Monotone toFun
  /-- Label preservation `H₂.label (toFun x) = H₁.label x` on every vertex. -/
  label_apply' : ∀ x : H₁, H₂.label (toFun x) = H₁.label x

namespace HeapHom
section Basic
universe v₁ v₂ v₃ v₄ u
variable {α : Type u} {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α} {H₃ : Heap.{v₃, u} α}
/-- `FunLike` instance coercing a morphism of `α`-heaps to a function between carriers. -/
instance instFunLike : FunLike (HeapHom H₁ H₂) H₁ H₂ where
  coe := toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp] theorem coe_mk (f : H₁ → H₂) (hm : Monotone f) (hl : ∀ x, H₂.label (f x) = H₁.label x) :
    ⇑(HeapHom.mk f hm hl) = f := (rfl)

@[simp] theorem toFun_eq_coe (φ : HeapHom H₁ H₂) : φ.toFun = ⇑φ := (rfl)

@[ext (iff := false)] theorem ext {φ ψ : HeapHom H₁ H₂} (h : ∀ x : H₁, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Every morphism of `α`-heaps is monotone. -/
theorem monotone (φ : HeapHom H₁ H₂) : Monotone φ := φ.monotone'

@[simp, grind =] theorem label_apply (φ : HeapHom H₁ H₂) (x : H₁) : H₂.label (φ x) = H₁.label x :=
  φ.label_apply' x

/-- The identity morphism on an `α`-heap `H`. -/
protected def id (H : Heap.{v₁, u} α) : HeapHom H H := ⟨fun x ↦ x, monotone_id, fun _ ↦ rfl⟩

@[simp] theorem id_apply (H : Heap.{v₁, u} α) (x : H) : HeapHom.id H x = x := (rfl)

/-- Composition of morphisms of `α`-heaps. -/
def comp (ψ : HeapHom H₂ H₃) (φ : HeapHom H₁ H₂) : HeapHom H₁ H₃ :=
  ⟨fun x ↦ ψ (φ x), ψ.monotone.comp φ.monotone,
    fun x ↦ (ψ.label_apply (φ x)).trans (φ.label_apply x)⟩

@[simp] theorem comp_apply (ψ : HeapHom H₂ H₃) (φ : HeapHom H₁ H₂) (x : H₁) :
    ψ.comp φ x = ψ (φ x) := (rfl)

@[simp] theorem id_comp (φ : HeapHom H₁ H₂) : (HeapHom.id H₂).comp φ = φ := by ext; rfl

@[simp] theorem comp_id (φ : HeapHom H₁ H₂) : φ.comp (HeapHom.id H₁) = φ := by ext; rfl

/-- Associativity of composition of `HeapHom`s. -/
theorem comp_assoc {H₄ : Heap.{v₄, u} α} (χ : HeapHom H₃ H₄) (ψ : HeapHom H₂ H₃)
    (φ : HeapHom H₁ H₂) : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext; rfl
end Basic
end HeapHom
universe v₁ v₂ u in
/-- An isomorphism of `α`-labeled heaps `e : HeapIso H₁ H₂` (label-preserving order isomorphism). -/
structure HeapIso {α : Type u} (H₁ : Heap.{v₁, u} α) (H₂ : Heap.{v₂, u} α) where
  /-- The underlying order isomorphism between heap carriers. -/
  toOrderIso : H₁ ≃o H₂
  /-- Label preservation `H₂.label (toOrderIso x) = H₁.label x` on every vertex. -/
  label_apply' : ∀ x : H₁, H₂.label (toOrderIso x) = H₁.label x
namespace HeapIso
section Basic
universe v₁ v₂ v₃ u
variable {α : Type u} {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α} {H₃ : Heap.{v₃, u} α}
/-- `EquivLike` instance on `HeapIso H₁ H₂`. -/
instance instEquivLike : EquivLike (HeapIso H₁ H₂) H₁ H₂ where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toOrderIso (e : HeapIso H₁ H₂) : ⇑e.toOrderIso = ⇑e := (rfl)

@[simp] theorem apply_mk (f : H₁ ≃o H₂) (hl : ∀ x, H₂.label (f x) = H₁.label x) (x : H₁) :
    (HeapIso.mk f hl) x = f x := (rfl)

@[ext (iff := false)] theorem ext {e₁ e₂ : HeapIso H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem label_apply (e : HeapIso H₁ H₂) (x : H₁) : H₂.label (e x) = H₁.label x :=
  e.label_apply' x

/-- Identity isomorphism on an `α`-heap `H`. -/
@[refl] protected def refl (H : Heap.{v₁, u} α) : HeapIso H H := ⟨OrderIso.refl H, fun _ ↦ rfl⟩

@[simp] theorem refl_apply (H : Heap.{v₁, u} α) (x : H) : HeapIso.refl H x = x := (rfl)

/-- Inverse of an isomorphism of `α`-heaps. -/
@[symm] protected def symm (e : HeapIso H₁ H₂) : HeapIso H₂ H₁ where
  toOrderIso := e.toOrderIso.symm
  label_apply' y := by
    simpa only [OrderIso.apply_symm_apply] using (e.label_apply' (e.toOrderIso.symm y)).symm

@[simp] theorem symm_toOrderIso (e : HeapIso H₁ H₂) : e.symm.toOrderIso = e.toOrderIso.symm := (rfl)

@[simp] theorem symm_apply_apply (e : HeapIso H₁ H₂) (x : H₁) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : HeapIso H₁ H₂) (y : H₂) : e (e.symm y) = y :=
  e.toOrderIso.apply_symm_apply y

@[simp] theorem symm_symm (e : HeapIso H₁ H₂) : e.symm.symm = e := by ext; rfl

/-- Label preservation along the inverse of a `HeapIso`. -/
theorem symm_label_apply (e : HeapIso H₁ H₂) (y : H₂) : H₁.label (e.symm y) = H₂.label y :=
  e.symm.label_apply y

/-- Composition of isomorphisms of `α`-heaps. -/
@[trans] protected def trans (e₁ : HeapIso H₁ H₂) (e₂ : HeapIso H₂ H₃) : HeapIso H₁ H₃ :=
  ⟨e₁.toOrderIso.trans e₂.toOrderIso, fun x ↦ (e₂.label_apply (e₁ x)).trans (e₁.label_apply x)⟩

@[simp] theorem trans_apply (e₁ : HeapIso H₁ H₂) (e₂ : HeapIso H₂ H₃) (x : H₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := (rfl)

/-- Underlying forward morphism `HeapHom H₁ H₂` of a `HeapIso`. -/
def toHom (e : HeapIso H₁ H₂) : HeapHom H₁ H₂ := ⟨e, e.toOrderIso.monotone, e.label_apply⟩

/-- Underlying inverse morphism `HeapHom H₂ H₁` of a `HeapIso`. -/
def invHom (e : HeapIso H₁ H₂) : HeapHom H₂ H₁ := e.symm.toHom

@[simp] theorem toHom_apply (e : HeapIso H₁ H₂) (x : H₁) : e.toHom x = e x := (rfl)

@[simp] theorem invHom_apply (e : HeapIso H₁ H₂) (y : H₂) : e.invHom y = e.symm y := (rfl)

@[simp] theorem invHom_comp_toHom (e : HeapIso H₁ H₂) :
    e.invHom.comp e.toHom = HeapHom.id H₁ := by ext x; simp

@[simp] theorem toHom_comp_invHom (e : HeapIso H₁ H₂) :
    e.toHom.comp e.invHom = HeapHom.id H₂ := by ext y; simp

/-- Construct an isomorphism of `α`-heaps from a pair of mutually inverse `HeapHom`s. -/
def ofHomInv (φ : HeapHom H₁ H₂) (ψ : HeapHom H₂ H₁)
    (h₁ : ψ.comp φ = HeapHom.id H₁) (h₂ : φ.comp ψ = HeapHom.id H₂) : HeapIso H₁ H₂ where
  toOrderIso :=
    { toFun := φ, invFun := ψ, left_inv := fun x ↦ DFunLike.congr_fun h₁ x,
      right_inv := fun y ↦ DFunLike.congr_fun h₂ y,
      map_rel_iff' := @fun x y ↦ ⟨fun hle ↦ by
        have hx : ψ (φ x) = x := DFunLike.congr_fun h₁ x
        have hy : ψ (φ y) = y := DFunLike.congr_fun h₁ y
        have h : ψ (φ x) ≤ ψ (φ y) := ψ.monotone hle
        rwa [hx, hy] at h, fun hle ↦ φ.monotone hle⟩ }
  label_apply' := φ.label_apply

@[simp] theorem ofHomInv_apply (φ : HeapHom H₁ H₂) (ψ : HeapHom H₂ H₁)
    (h₁ : ψ.comp φ = HeapHom.id H₁) (h₂ : φ.comp ψ = HeapHom.id H₂) (x : H₁) :
    ofHomInv φ ψ h₁ h₂ x = φ x := (rfl)

@[simp] theorem toHom_ofHomInv (φ : HeapHom H₁ H₂) (ψ : HeapHom H₂ H₁)
    (h₁ : ψ.comp φ = HeapHom.id H₁) (h₂ : φ.comp ψ = HeapHom.id H₂) :
    (ofHomInv φ ψ h₁ h₂).toHom = φ := by ext; rfl

@[simp, grind =] theorem le_iff_le (e : HeapIso H₁ H₂) {x y : H₁} : e x ≤ e y ↔ x ≤ y :=
  e.toOrderIso.le_iff_le

@[simp, grind =] theorem lt_iff_lt (e : HeapIso H₁ H₂) {x y : H₁} : e x < e y ↔ x < y :=
  e.toOrderIso.lt_iff_lt

@[simp, grind =] theorem covBy_iff (e : HeapIso H₁ H₂) {x y : H₁} : e x ⋖ e y ↔ x ⋖ y := by
  rw [covBy_iff_lt_and_eq_or_eq, covBy_iff_lt_and_eq_or_eq, e.lt_iff_lt]
  refine and_congr_right fun _ ↦ ⟨fun h z hxz hzy ↦ ?_, fun h z hxz hzy ↦ ?_⟩
  · exact (h (e z) (e.le_iff_le.mpr hxz) (e.le_iff_le.mpr hzy)).imp
      (fun heq ↦ EquivLike.injective e heq) (fun heq ↦ EquivLike.injective e heq)
  · rcases h (e.symm z) (by simpa using e.symm.le_iff_le.mpr hxz)
      (by simpa using e.symm.le_iff_le.mpr hzy) with heq | heq <;> [left; right] <;> simp [← heq]

@[simp, grind =] theorem isMax_iff (e : HeapIso H₁ H₂) {x : H₁} : IsMax (e x) ↔ IsMax x := by
  refine ⟨fun h y hxy ↦ e.le_iff_le.mp (h (e.le_iff_le.mpr hxy)), fun h y hxy ↦ ?_⟩
  have hy : x ≤ e.symm y := by simpa using e.symm.le_iff_le.mpr hxy
  have hy' : e.symm y ≤ x := h hy; simpa using e.le_iff_le.mpr hy'

@[simp, grind =] theorem isMin_iff (e : HeapIso H₁ H₂) {x : H₁} : IsMin (e x) ↔ IsMin x := by
  refine ⟨fun h y hyx ↦ e.le_iff_le.mp (h (e.le_iff_le.mpr hyx)), fun h y hyx ↦ ?_⟩
  have hy : e.symm y ≤ x := by simpa using e.symm.le_iff_le.mpr hyx
  have hy' : x ≤ e.symm y := h hy; simpa using e.le_iff_le.mpr hy'

/-- Isomorphic finite `α`-heaps have equal `Fintype.card`. -/
theorem card_eq [Fintype H₁] [Fintype H₂] (e : HeapIso H₁ H₂) :
    Fintype.card H₁ = Fintype.card H₂ := Fintype.card_congr e.toOrderIso.toEquiv

/-- Isomorphic `α`-heaps have equal `Nat.card`. -/
theorem natCard_eq (e : HeapIso H₁ H₂) : Nat.card H₁ = Nat.card H₂ :=
  Nat.card_congr e.toOrderIso.toEquiv

@[simp] theorem isLowerSet_image (e : HeapIso H₁ H₂) {I : Set H₁} :
    IsLowerSet (e '' I) ↔ IsLowerSet I := by
  refine ⟨fun h x y hyx hx ↦ ?_, fun h x y hyx ⟨z, hz, heq⟩ ↦ ?_⟩
  · obtain ⟨z, hz, heq⟩ := h (e.le_iff_le.mpr hyx) ⟨x, hx, rfl⟩
    exact EquivLike.injective e heq ▸ hz
  · subst heq; exact ⟨e.symm y, h (by simpa using e.symm.le_iff_le.mpr hyx) hz, by simp⟩

@[simp] theorem isLowerSet_preimage (e : HeapIso H₁ H₂) {J : Set H₂} :
    IsLowerSet (e ⁻¹' J) ↔ IsLowerSet J := by
  refine ⟨fun h x y hyx hx ↦ ?_, fun h x y hyx hx ↦ h (e.le_iff_le.mpr hyx) hx⟩
  have hx' : e.symm x ∈ e ⁻¹' J := by simp [hx]
  simpa using h (e.symm.le_iff_le.mpr hyx) hx'

@[simp] theorem image_Iic (e : HeapIso H₁ H₂) (q : H₁) : e '' Set.Iic q = Set.Iic (e q) :=
  e.toOrderIso.image_Iic q
end Basic
end HeapIso

universe v₁ v₂ u in
/-- A morphism of `α`-heaps admits a two-sided inverse morphism iff it comes from a `HeapIso`. -/
theorem HeapHom.exists_inv_iff_exists_heapIso {α : Type u}
    {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α} (φ : HeapHom H₁ H₂) :
    (∃ ψ : HeapHom H₂ H₁, ψ.comp φ = HeapHom.id H₁ ∧ φ.comp ψ = HeapHom.id H₂) ↔
      ∃ e : HeapIso H₁ H₂, e.toHom = φ :=
  ⟨fun ⟨ψ, h₁, h₂⟩ ↦ ⟨HeapIso.ofHomInv φ ψ h₁ h₂, HeapIso.toHom_ofHomInv φ ψ h₁ h₂⟩,
   fun ⟨e, he⟩ ↦ ⟨e.invHom, he ▸ e.invHom_comp_toHom, he ▸ e.toHom_comp_invHom⟩⟩

namespace Heap
section Subheap
universe v u
variable {α : Type u}
/-- The induced subheap of `H` on a subset `S : Set H`, with subtype order and restricted labels. -/
@[expose] def subheap (H : Heap.{v, u} α) (S : Set H) : Heap.{v, u} α := ⟨S, fun x ↦ H.label x.val⟩

@[simp, grind =] theorem subheap_label (H : Heap.{v, u} α) (S : Set H) (x : H.subheap S) :
    (H.subheap S).label x = H.label x.val := (rfl)

@[simp] theorem subheap_le_iff {H : Heap.{v, u} α} {S : Set H} {x y : H.subheap S} :
    x ≤ y ↔ (x.val : H) ≤ y.val := Iff.rfl

@[simp] theorem subheap_lt_iff {H : Heap.{v, u} α} {S : Set H} {x y : H.subheap S} :
    x < y ↔ (x.val : H) < y.val := Iff.rfl

/-- Canonical isomorphism between `H.subheap Set.univ` and `H`. -/
def subheapUnivIso (H : Heap.{v, u} α) : HeapIso (H.subheap Set.univ) H :=
  ⟨{ toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }, fun _ ↦ rfl⟩

@[simp] theorem subheapUnivIso_apply (H : Heap.{v, u} α) (x : H.subheap Set.univ) :
    H.subheapUnivIso x = x.val := (rfl)

@[simp] theorem subheapUnivIso_symm_apply (H : Heap.{v, u} α) (x : H) :
    H.subheapUnivIso.symm x = ⟨x, trivial⟩ := (rfl)

/-- Transitivity isomorphism `((H.subheap S).subheap T)` to `H.subheap (Subtype.val '' T)`. -/
def subheapSubheapIso (H : Heap.{v, u} α) (S : Set H) (T : Set (H.subheap S)) :
    HeapIso ((H.subheap S).subheap T) (H.subheap (Subtype.val '' T)) where
  toOrderIso :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦
        have hyS : y.val ∈ S := by obtain ⟨z, _, hz⟩ := y.property; exact hz ▸ z.property
        ⟨⟨y.val, hyS⟩, by
          obtain ⟨z, hzT, hz⟩ := y.property
          have heq : (⟨y.val, hyS⟩ : H.subheap S) = z := Subtype.ext hz.symm; exact heq ▸ hzT⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  label_apply' _ := rfl

@[simp] theorem subheapSubheapIso_apply_coe (H : Heap.{v, u} α) (S : Set H)
    (T : Set (H.subheap S)) (x : (H.subheap S).subheap T) :
    ((H.subheapSubheapIso S T x).val : H) = x.val.val := (rfl)
end Subheap
end Heap

namespace HeapIso
section SubheapIso
universe v v₁ v₂ u
variable {α : Type u}
/-- Congruence isomorphism between subheaps defined by equal subsets `S₁ = S₂`. -/
def subheapCongr {H : Heap.{v, u} α} {S₁ S₂ : Set H} (h : S₁ = S₂) :
    HeapIso (H.subheap S₁) (H.subheap S₂) :=
  ⟨{ toFun := fun x ↦ ⟨x.val, h ▸ x.property⟩, invFun := fun y ↦ ⟨y.val, h.symm ▸ y.property⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }, fun _ ↦ rfl⟩

@[simp] theorem subheapCongr_apply_coe {H : Heap.{v, u} α} {S₁ S₂ : Set H} (h : S₁ = S₂)
    (x : H.subheap S₁) : ((subheapCongr h x).val : H) = x.val := (rfl)

/-- Restrict a `HeapIso H₁ H₂` to subheaps `S₁ : Set H₁` and `S₂ : Set H₂` matched by `e`. -/
def restrictSubheap {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α} (e : HeapIso H₁ H₂)
    (S₁ : Set H₁) (S₂ : Set H₂) (h : ∀ x : H₁, x ∈ S₁ ↔ e x ∈ S₂) :
    HeapIso (H₁.subheap S₁) (H₂.subheap S₂) :=
  ⟨{ toFun := fun x ↦ ⟨e x.val, (h x.val).mp x.property⟩,
     invFun := fun y ↦ ⟨e.symm y.val, (h (e.symm y.val)).mpr (by simpa using y.property)⟩,
     left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val),
     right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val),
     map_rel_iff' := @fun _ _ ↦ e.le_iff_le }, fun x ↦ e.label_apply x.val⟩

@[simp] theorem restrictSubheap_apply_coe {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α}
    (e : HeapIso H₁ H₂) (S₁ : Set H₁) (S₂ : Set H₂) (h : ∀ x : H₁, x ∈ S₁ ↔ e x ∈ S₂)
    (x : H₁.subheap S₁) : ((e.restrictSubheap S₁ S₂ h x).val : H₂) = e x.val := (rfl)

@[simp] theorem restrictSubheap_symm_apply_coe {H₁ : Heap.{v₁, u} α} {H₂ : Heap.{v₂, u} α}
    (e : HeapIso H₁ H₂) (S₁ : Set H₁) (S₂ : Set H₂) (h : ∀ x : H₁, x ∈ S₁ ↔ e x ∈ S₂)
    (y : H₂.subheap S₂) : ((e.restrictSubheap S₁ S₂ h).symm y).val = e.symm y.val := (rfl)
end SubheapIso
end HeapIso

end LabeledHeap

/-- Removing a maximal element from a partially ordered type yields a lower set. -/
theorem IsMax.isLowerSet_compl_singleton {P : Type*} [PartialOrder P] {q : P} (hq : IsMax q) :
    IsLowerSet ({q}ᶜ : Set P) :=
  fun _ _ hyx hx hyq ↦ hx (le_antisymm (hq (hyq ▸ hyx)) (hyq ▸ hyx))

universe v u in
/-- Inside a lower set `I` of `H`, subheap covers coincide with ambient covers. -/
theorem IsLowerSet.subheap_covBy_iff {α : Type u} {H : LabeledHeap.Heap.{v, u} α} {I : Set H}
    (hI : IsLowerSet I) {x y : H.subheap I} : x ⋖ y ↔ (x.val : H) ⋖ y.val := by
  rw [covBy_iff_lt_and_eq_or_eq, covBy_iff_lt_and_eq_or_eq, LabeledHeap.Heap.subheap_lt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hxz hzy ↦ ?_, fun h z hxz hzy ↦ ?_⟩
  · exact (h ⟨z, hI hzy y.property⟩ hxz hzy).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · exact (h z.val hxz hzy).imp Subtype.ext Subtype.ext

universe v u in
/-- Inside a lower set `I` of `H`, `x` is minimal in `H.subheap I` iff `x.1` is minimal in `H`. -/
theorem IsLowerSet.subheap_isMin_iff {α : Type u} {H : LabeledHeap.Heap.{v, u} α} {I : Set H}
    (hI : IsLowerSet I) {x : H.subheap I} : IsMin x ↔ IsMin (x.val : H) :=
  ⟨fun h z hzx ↦ h (show (⟨z, hI hzx x.property⟩ : H.subheap I) ≤ x from hzx), fun h _ hzx ↦ h hzx⟩

/-! ### 3. Commutation moves, fully commutative elements, word heaps, and Stembridge's theorems -/

namespace CoxeterMatrix
section CommMoves
variable {B : Type*}
/-- Elementary commutation move swapping an adjacent commuting pair `[i, j]` (`M i j = 2`). -/
def IsCommMove (M : CoxeterMatrix B) (u v : List B) : Prop :=
  ∃ pre suf : List B, ∃ i j : B,
    M i j = 2 ∧ u = pre ++ [i, j] ++ suf ∧ v = pre ++ [j, i] ++ suf

theorem isCommMove_def (M : CoxeterMatrix B) (u v : List B) :
    M.IsCommMove u v = (∃ pre suf : List B, ∃ i j : B,
      M i j = 2 ∧ u = pre ++ [i, j] ++ suf ∧ v = pre ++ [j, i] ++ suf) := (rfl)

@[grind =] theorem isCommMove_iff {M : CoxeterMatrix B} {u v : List B} :
    M.IsCommMove u v ↔ ∃ pre suf : List B, ∃ i j : B,
      M i j = 2 ∧ u = pre ++ [i, j] ++ suf ∧ v = pre ++ [j, i] ++ suf := Iff.rfl

private lemma leftBraidWord_eq_pair {M : CoxeterMatrix B} {i j : B} (hM : M i j = 2) :
    CoxeterSystem.leftBraidWord M i j = [i, j] := by
  rw [CoxeterSystem.leftBraidWord_def, hM, CoxeterSystem.leftAlternatingWord_succ,
    CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_zero]

/-- Elementary commutation moves coincide with genuine braid moves of length `2`. -/
theorem isCommMove_iff_isBraidMoveOfLen_two {M : CoxeterMatrix B} {u v : List B} :
    M.IsCommMove u v ↔ CoxeterSystem.IsBraidMoveOfLen M 2 u v := by
  rw [isCommMove_iff, CoxeterSystem.isBraidMoveOfLen_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨pre, suf, i, j, hM, rfl, rfl⟩
    have hij : i ≠ j := fun h ↦ by subst h; simp at hM
    exact ⟨pre, suf, i, j, hij, hM, by decide, (leftBraidWord_eq_pair hM).symm ▸ rfl,
      (leftBraidWord_eq_pair ((M.symmetric j i).trans hM)).symm ▸ rfl⟩
  · rintro ⟨pre, suf, i, j, _, hM, _, rfl, rfl⟩
    exact ⟨pre, suf, i, j, hM, by rw [leftBraidWord_eq_pair hM],
      by rw [leftBraidWord_eq_pair ((M.symmetric j i).trans hM)]⟩

namespace IsCommMove
variable {M : CoxeterMatrix B} {u v : List B}
/-- Symmetry of elementary commutation moves. -/
theorem symm (h : M.IsCommMove u v) : M.IsCommMove v u :=
  isCommMove_iff_isBraidMoveOfLen_two.mpr (isCommMove_iff_isBraidMoveOfLen_two.mp h).symm

/-- Elementary commutation moves connect distinct words. -/
theorem ne (h : M.IsCommMove u v) : u ≠ v := (isCommMove_iff_isBraidMoveOfLen_two.mp h).ne

/-- Every elementary commutation move is a braid move. -/
theorem isBraidMove (h : M.IsCommMove u v) : CoxeterSystem.IsBraidMove M u v :=
  (isCommMove_iff_isBraidMoveOfLen_two.mp h).isBraidMove

/-- Elementary commutation moves preserve word length. -/
theorem length_eq (h : M.IsCommMove u v) : u.length = v.length := h.isBraidMove.length_eq

/-- Prepending a prefix preserves an elementary commutation move. -/
theorem append_left (pre₀ : List B) (h : M.IsCommMove u v) :
    M.IsCommMove (pre₀ ++ u) (pre₀ ++ v) :=
  isCommMove_iff_isBraidMoveOfLen_two.mpr
    ((isCommMove_iff_isBraidMoveOfLen_two.mp h).append_left pre₀)

/-- Appending a suffix preserves an elementary commutation move. -/
theorem append_right (h : M.IsCommMove u v) (suf₀ : List B) :
    M.IsCommMove (u ++ suf₀) (v ++ suf₀) :=
  isCommMove_iff_isBraidMoveOfLen_two.mpr
    ((isCommMove_iff_isBraidMoveOfLen_two.mp h).append_right suf₀)

/-- Reversing words preserves an elementary commutation move. -/
theorem reverse (h : M.IsCommMove u v) : M.IsCommMove u.reverse v.reverse := by
  obtain ⟨pre, suf, i, j, hM, rfl, rfl⟩ := h
  refine ⟨suf.reverse, pre.reverse, j, i, (M.symmetric j i).trans hM, ?_, ?_⟩ <;>
    simp [List.append_assoc]

/-- Elementary commutation moves preserve the word product in any Coxeter system for `M`. -/
theorem wordProd_eq {W : Type*} [Group W] (cs : CoxeterSystem M W) (h : M.IsCommMove u v) :
    cs.wordProd u = cs.wordProd v := h.isBraidMove.wordProd_eq cs
end IsCommMove

/-- *Commutation equivalence* of words over `B` generated by `M.IsCommMove`. -/
def CommEquivalent (M : CoxeterMatrix B) : List B → List B → Prop := Relation.EqvGen M.IsCommMove

theorem commEquivalent_def (M : CoxeterMatrix B) :
    M.CommEquivalent = Relation.EqvGen M.IsCommMove := (rfl)
namespace CommEquivalent
variable {M : CoxeterMatrix B}
@[refl] protected theorem refl (u : List B) : M.CommEquivalent u u := Relation.EqvGen.refl u

@[symm] protected theorem symm {u v : List B} (h : M.CommEquivalent u v) : M.CommEquivalent v u :=
  Relation.EqvGen.symm _ _ h

@[trans] protected theorem trans {u v w : List B} (h₁ : M.CommEquivalent u v)
    (h₂ : M.CommEquivalent v w) : M.CommEquivalent u w := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A single elementary commutation move induces commutation equivalence. -/
theorem of_isCommMove {u v : List B} (h : M.IsCommMove u v) : M.CommEquivalent u v :=
  Relation.EqvGen.rel _ _ h

/-- Induction principle for `CoxeterMatrix.CommEquivalent`. -/
protected theorem induction_on {P : List B → List B → Prop} {u v : List B}
    (h : M.CommEquivalent u v) (move : ∀ {x y}, M.IsCommMove x y → P x y) (refl : ∀ x, P x x)
    (symm : ∀ {x y}, P x y → P y x) (trans : ∀ {x y z}, P x y → P y z → P x z) : P u v := by
  induction h with
  | rel _ _ h => exact move h
  | refl x => exact refl x
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Prepending a common prefix preserves commutation equivalence. -/
theorem append_left (pre : List B) {u v : List B} (h : M.CommEquivalent u v) :
    M.CommEquivalent (pre ++ u) (pre ++ v) :=
  h.induction_on (fun hm ↦ of_isCommMove (hm.append_left pre)) (fun _ ↦ .refl _) .symm .trans

/-- Appending a common suffix preserves commutation equivalence. -/
theorem append_right {u v : List B} (h : M.CommEquivalent u v) (suf : List B) :
    M.CommEquivalent (u ++ suf) (v ++ suf) :=
  h.induction_on (fun hm ↦ of_isCommMove (hm.append_right suf)) (fun _ ↦ .refl _) .symm .trans

/-- Concatenating commutation-equivalent words preserves commutation equivalence. -/
theorem append {u₁ u₂ v₁ v₂ : List B} (h₁ : M.CommEquivalent u₁ u₂)
    (h₂ : M.CommEquivalent v₁ v₂) : M.CommEquivalent (u₁ ++ v₁) (u₂ ++ v₂) :=
  (h₁.append_right v₁).trans (h₂.append_left u₂)

/-- Consing a common head letter preserves commutation equivalence. -/
theorem cons (s : B) {u v : List B} (h : M.CommEquivalent u v) :
    M.CommEquivalent (s :: u) (s :: v) := by simpa using h.append_left [s]

/-- Reversing words preserves commutation equivalence. -/
theorem reverse {u v : List B} (h : M.CommEquivalent u v) :
    M.CommEquivalent u.reverse v.reverse :=
  h.induction_on (fun hm ↦ of_isCommMove hm.reverse) (fun _ ↦ .refl _) .symm .trans

/-- Commutation equivalence refines braid equivalence. -/
theorem braidEquivalent {u v : List B} (h : M.CommEquivalent u v) :
    CoxeterSystem.BraidEquivalent M u v :=
  h.induction_on (fun hm ↦ .of_isBraidMove hm.isBraidMove) (fun _ ↦ .refl _) .symm .trans

/-- Commutation-equivalent words have equal length. -/
theorem length_eq {u v : List B} (h : M.CommEquivalent u v) : u.length = v.length :=
  h.braidEquivalent.length_eq

/-- Commutation-equivalent words represent the same element in any Coxeter system for `M`. -/
theorem wordProd_eq {W : Type*} [Group W] (cs : CoxeterSystem M W) {u v : List B}
    (h : M.CommEquivalent u v) : cs.wordProd u = cs.wordProd v := h.braidEquivalent.wordProd_eq cs

/-- Commutation equivalence preserves reducedness in any Coxeter system for `M`. -/
theorem isReduced_iff {W : Type*} [Group W] (cs : CoxeterSystem M W) {u v : List B}
    (h : M.CommEquivalent u v) : cs.IsReduced u ↔ cs.IsReduced v :=
  h.braidEquivalent.isReduced_iff cs

/-- Bubbling `s` to the right past a suffix `suf` commuting with `s` in `M`. -/
theorem bubble_right (pre suf : List B) (s : B) (hcomm : ∀ a ∈ suf, M s a = 2) :
    M.CommEquivalent (pre ++ [s] ++ suf) (pre ++ suf ++ [s]) := by
  induction suf generalizing pre with
  | nil => simp; rfl
  | cons a suf ih =>
    have hstep : M.IsCommMove (pre ++ [s] ++ (a :: suf)) ((pre ++ [a]) ++ [s] ++ suf) :=
      ⟨pre, suf, s, a, hcomm a List.mem_cons_self, by simp [List.append_assoc],
        by simp [List.append_assoc]⟩
    simpa [List.append_assoc] using
      (of_isCommMove hstep).trans (ih (pre ++ [a]) fun b hb ↦ hcomm b (List.mem_cons_of_mem a hb))

/-- Bubbling `s` to the left past a prefix `pre` commuting with `s` in `M`. -/
theorem bubble_left (pre suf : List B) (s : B) (hcomm : ∀ a ∈ pre, M a s = 2) :
    M.CommEquivalent (pre ++ [s] ++ suf) ([s] ++ pre ++ suf) := by
  have hrev := bubble_right (M := M) suf.reverse pre.reverse s fun a ha ↦
    (M.symmetric s a).trans (hcomm a (List.mem_reverse.mp ha))
  simpa [List.append_assoc] using hrev.reverse
end CommEquivalent
end CommMoves
end CoxeterMatrix

namespace CoxeterSystem
section FullyCommutative
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- Following Stembridge (1996), an element `w : W` is *fully commutative* if any two reduced
expressions for `w` are commutation-equivalent (`M.CommEquivalent`). -/
def IsFullyCommutative (w : W) : Prop :=
  ∀ ω₁ ω₂ : List B, cs.IsReduced ω₁ → cs.IsReduced ω₂ →
    cs.wordProd ω₁ = w → cs.wordProd ω₂ = w → M.CommEquivalent ω₁ ω₂

theorem isFullyCommutative_def (w : W) :
    cs.IsFullyCommutative w =
      (∀ ω₁ ω₂ : List B, cs.IsReduced ω₁ → cs.IsReduced ω₂ →
        cs.wordProd ω₁ = w → cs.wordProd ω₂ = w → M.CommEquivalent ω₁ ω₂) := (rfl)

@[grind =] theorem isFullyCommutative_iff {w : W} :
    cs.IsFullyCommutative w ↔
      ∀ ω₁ ω₂ : List B, cs.IsReduced ω₁ → cs.IsReduced ω₂ →
        cs.wordProd ω₁ = w → cs.wordProd ω₂ = w → M.CommEquivalent ω₁ ω₂ := Iff.rfl

@[simp] theorem isFullyCommutative_one : cs.IsFullyCommutative 1 := by
  intro ω₁ ω₂ h₁ h₂ hp₁ hp₂
  have hl₁ : ω₁ = [] := List.length_eq_zero_iff.mp (by rw [← h₁.eq, hp₁, cs.length_one])
  have hl₂ : ω₂ = [] := List.length_eq_zero_iff.mp (by rw [← h₂.eq, hp₂, cs.length_one])
  subst hl₁ hl₂; exact .refl []

@[simp] theorem isFullyCommutative_simple (i : B) : cs.IsFullyCommutative (cs.simple i) := by
  intro ω₁ ω₂ h₁ h₂ hp₁ hp₂
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by rw [← h₁.eq, hp₁, cs.length_simple])
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by rw [← h₂.eq, hp₂, cs.length_simple])
  rw [cs.wordProd_singleton] at hp₁ hp₂; exact cs.simple_injective (hp₁.trans hp₂.symm) ▸ .refl [a]

@[simp] theorem isFullyCommutative_inv_iff {w : W} :
    cs.IsFullyCommutative w⁻¹ ↔ cs.IsFullyCommutative w := by
  have aux : ∀ x : W, cs.IsFullyCommutative x → cs.IsFullyCommutative x⁻¹ := by
    intro x hx ω₁ ω₂ h₁ h₂ hp₁ hp₂
    have hpr₁ : cs.wordProd ω₁.reverse = x := by rw [cs.wordProd_reverse, hp₁, inv_inv]
    have hpr₂ : cs.wordProd ω₂.reverse = x := by rw [cs.wordProd_reverse, hp₂, inv_inv]
    simpa using (hx ω₁.reverse ω₂.reverse h₁.reverse h₂.reverse hpr₁ hpr₂).reverse
  exact ⟨fun h ↦ inv_inv w ▸ aux w⁻¹ h, aux w⟩

private lemma filter_pair_eq_of_commEquivalent {a b : B} (hab : M a b ≠ 2)
    (p : B → Bool) (hp : ∀ x : B, p x = true ↔ x = a ∨ x = b)
    {u v : List B} (h : M.CommEquivalent u v) : u.filter p = v.filter p := by
  refine h.induction_on (P := fun x y ↦ x.filter p = y.filter p)
    (fun hm ↦ ?_) (fun _ ↦ rfl) Eq.symm Eq.trans
  obtain ⟨pre, suf, i, j, hM, rfl, rfl⟩ := hm
  have hij : i ≠ j := fun heq ↦ by subst heq; simp at hM
  have hnotboth : ¬ (p i = true ∧ p j = true) := by
    rintro ⟨hpi, hpj⟩
    rcases (hp i).mp hpi with rfl | rfl <;> rcases (hp j).mp hpj with rfl | rfl
    · exact hij rfl
    · exact hab hM
    · exact hab ((M.symmetric _ _).trans hM)
    · exact hij rfl
  simp only [List.filter_append]; congr 2
  cases hpi : p i <;> cases hpj : p j
  · simp [hpi, hpj]
  · simp [hpi, hpj]
  · simp [hpi, hpj]
  · exact absurd ⟨hpi, hpj⟩ hnotboth

private lemma filter_leftAlternatingWord_pair (a b : B) (p : B → Bool)
    (hpa : p a = true) (hpb : p b = true) (k : ℕ) :
    (leftAlternatingWord a b k).filter p = leftAlternatingWord a b k := by
  induction k generalizing a b with
  | zero => rw [leftAlternatingWord_zero]; rfl
  | succ k ih => rw [leftAlternatingWord_succ, List.filter_cons_of_pos hpa, ih b a hpb hpa]

/-- **Stembridge's braid-avoidance characterization** (Stembridge 1996, Proposition 2.1): `w` is
fully commutative iff no reduced word `ω` for `w` admits a genuine braid move of length `m ≠ 2`. -/
theorem isFullyCommutative_iff_forall_not_isBraidMoveOfLen {w : W} :
    cs.IsFullyCommutative w ↔
      ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω = w →
        ∀ (m : ℕ) (v : List B), m ≠ 2 → ¬ IsBraidMoveOfLen M m ω v := by
  refine ⟨fun hw ω hω hp m v hm hmove ↦ ?_, fun hno ω₁ ω₂ h₁ h₂ hp₁ hp₂ ↦ ?_⟩
  · classical
    have hbraid : BraidEquivalent M ω v := .of_isBraidMove hmove.isBraidMove
    have hcomm := hw ω v hω ((hbraid.isReduced_iff cs).mp hω) hp
      ((hbraid.wordProd_eq cs).symm.trans hp)
    obtain ⟨pre, suf, a, b, hab, hMab, hm0, hω_eq, hv_eq⟩ := isBraidMoveOfLen_iff.mp hmove
    let p : B → Bool := fun x ↦ decide (x = a ∨ x = b)
    have hp_iff : ∀ x : B, p x = true ↔ x = a ∨ x = b := fun _ ↦ decide_eq_true_iff
    have hpa : p a = true := (hp_iff a).mpr (Or.inl rfl)
    have hpb : p b = true := (hp_iff b).mpr (Or.inr rfl)
    have hfilt := filter_pair_eq_of_commEquivalent (M := M) (hMab ▸ hm) p hp_iff hcomm
    rw [hω_eq, hv_eq] at hfilt
    simp only [List.filter_append, leftBraidWord_def,
      filter_leftAlternatingWord_pair a b p hpa hpb,
      filter_leftAlternatingWord_pair b a p hpb hpa, List.append_assoc] at hfilt
    have htail := List.append_cancel_left hfilt
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hMba : M b a = k + 1 := (M.symmetric b a).trans (hMab.trans hk)
    rw [hMab, hk, hMba, leftAlternatingWord_succ, leftAlternatingWord_succ,
      List.cons_append, List.cons_append] at htail
    exact hab (List.cons.inj htail).1
  · have heqv := TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs h₁ h₂ (hp₁.trans hp₂.symm)
    refine (BraidEquivalent.induction_on (P := fun x y ↦ BraidEquivalent M x y ∧
      (cs.IsReduced x → cs.wordProd x = w → M.CommEquivalent x y)) heqv
      (fun hab ↦ ⟨.of_isBraidMove hab, fun hx hpx ↦ by
        rcases hab.eq_or_exists_isBraidMoveOfLen with rfl | ⟨m, hm⟩
        · exact .refl _
        · by_cases hm2 : m = 2
          · exact .of_isCommMove (M.isCommMove_iff_isBraidMoveOfLen_two.mpr (hm2 ▸ hm))
          · exact False.elim (hno _ hx hpx m _ hm2 hm)⟩)
      (fun a ↦ ⟨.refl a, fun _ _ ↦ .refl a⟩)
      (fun ih ↦ ⟨ih.1.symm, fun hy hpy ↦
        (ih.2 ((ih.1.isReduced_iff cs).mpr hy) ((ih.1.wordProd_eq cs).trans hpy)).symm⟩)
      (fun iha ihb ↦ ⟨iha.1.trans ihb.1, fun hx hpx ↦
        (iha.2 hx hpx).trans (ihb.2 ((iha.1.isReduced_iff cs).mp hx)
          ((iha.1.wordProd_eq cs).symm.trans hpx))⟩)).2 h₁ hp₁
end FullyCommutative
end CoxeterSystem

namespace CoxeterMatrix
/-- Every element of a right-angled Coxeter system is fully commutative. -/
theorem IsRightAngled.isFullyCommutative {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (hM : M.IsRightAngled) (cs : CoxeterSystem M W) (w : W) : cs.IsFullyCommutative w := by
  rw [cs.isFullyCommutative_iff_forall_not_isBraidMoveOfLen]
  rintro ω - - m v hm2 hmove
  obtain ⟨_, _, i, j, hij, hMij, hm0, -, -⟩ := CoxeterSystem.isBraidMoveOfLen_iff.mp hmove
  exact (hM i j hij).elim (fun h2 ↦ hm2 (hMij.symm.trans h2)) (fun h0 ↦ hm0 (hMij.symm.trans h0))
end CoxeterMatrix

namespace CoxeterSystem
section DotWeak
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
/-- **Stembridge's weak-order heredity (right weak order)** (Stembridge 1996, Proposition 2.4). -/
theorem IsFullyCommutative.of_rightWeakLE {x w : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.RightWeakLE x w) : cs.IsFullyCommutative x := by
  rw [cs.isFullyCommutative_iff_forall_not_isBraidMoveOfLen] at hw ⊢
  intro ω₁ hω₁ hp₁ m v hm2 hmove
  obtain ⟨ω₂, hω₂, hp₂⟩ := cs.exists_isReduced (x⁻¹ * w)
  have hprod : cs.wordProd (ω₁ ++ ω₂) = w := by
    rw [cs.wordProd_append, hp₁, ← hp₂, mul_inv_cancel_left]
  have hred : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [IsReduced, hprod, List.length_append, ← hω₁.eq, hp₁, ← hω₂.eq, ← hp₂]
    exact (cs.rightWeakLE_iff.mp hxw).symm
  exact hw (ω₁ ++ ω₂) hred hprod m (v ++ ω₂) hm2 (hmove.append_right ω₂)

/-- **Stembridge's weak-order heredity (left weak order)** (Stembridge 1996, Proposition 2.4). -/
theorem IsFullyCommutative.of_leftWeakLE {x w : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.LeftWeakLE x w) : cs.IsFullyCommutative x := by
  rw [← cs.isFullyCommutative_inv_iff] at hw ⊢
  exact hw.of_rightWeakLE (cs.leftWeakLE_iff_rightWeakLE_inv.mp hxw)

/-- Combined weak-order heredity for fully commutative elements. -/
theorem IsFullyCommutative.of_leftWeakLE_or_rightWeakLE {x w : W}
    (hw : cs.IsFullyCommutative w) (hxw : cs.LeftWeakLE x w ∨ cs.RightWeakLE x w) :
    cs.IsFullyCommutative x := hxw.elim hw.of_leftWeakLE hw.of_rightWeakLE
end DotWeak
end CoxeterSystem

/-! ### Word heaps and Stembridge's heap well-definedness theorem -/

namespace CoxeterMatrix
section WordHeap
open LabeledHeap
universe u
variable {B : Type u}
/-- Vertex wrapper around `Fin ω.length` for `M.wordHeap ω`, isolating the word-heap partial order
from the standard linear order on `Fin ω.length`. -/
structure WordPos (M : CoxeterMatrix B) (ω : List B) where
  /-- Construct a vertex of `M.wordHeap ω` from its position in `Fin ω.length`. -/
  ofFin ::
  /-- Underlying position in `Fin ω.length`. -/
  pos : Fin ω.length
namespace WordPos
variable {M : CoxeterMatrix B} {ω : List B}
@[ext (iff := false)]
theorem ext {p q : WordPos M ω} (h : p.pos = q.pos) : p = q := by cases p; cases q; congr

/-- Canonical equivalence between `WordPos M ω` and `Fin ω.length`. -/
def equivFin (M : CoxeterMatrix B) (ω : List B) : WordPos M ω ≃ Fin ω.length :=
  ⟨pos, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem equivFin_apply (p : WordPos M ω) : equivFin M ω p = p.pos := (rfl)

@[simp] theorem equivFin_symm_apply (i : Fin ω.length) : (equivFin M ω).symm i = ofFin i := (rfl)

/-- `DecidableEq` instance on `WordPos M ω`. -/
instance instDecidableEq (M : CoxeterMatrix B) (ω : List B) : DecidableEq (WordPos M ω) :=
  fun p q ↦ decidable_of_iff (p.pos = q.pos) ⟨WordPos.ext, congrArg WordPos.pos⟩

/-- `Fintype` instance on `WordPos M ω`. -/
instance instFintype (M : CoxeterMatrix B) (ω : List B) : Fintype (WordPos M ω) :=
  Fintype.ofEquiv (Fin ω.length) (WordPos.equivFin M ω).symm
end WordPos
/-- Direct generating relation on positions of `ω`: `(p.pos : ℕ) < (q.pos : ℕ)` and
`M ω[p.pos] ω[q.pos] ≠ 2`. -/
def WordHeapRel (M : CoxeterMatrix B) (ω : List B) (p q : WordPos M ω) : Prop :=
  (p.pos : ℕ) < (q.pos : ℕ) ∧ M ω[p.pos] ω[q.pos] ≠ 2

/-- Along `Relation.ReflTransGen (M.WordHeapRel ω)`, underlying natural indices are monotone. -/
theorem wordHeapRel_reflTransGen_val_le {M : CoxeterMatrix B} {ω : List B}
    {p q : WordPos M ω} (h : Relation.ReflTransGen (M.WordHeapRel ω) p q) :
    (p.pos : ℕ) ≤ (q.pos : ℕ) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.1.le

/-- The word-heap partial order on `WordPos M ω`. -/
instance instPartialOrderWordPos (M : CoxeterMatrix B) (ω : List B) :
    PartialOrder (WordPos M ω) where
  le := Relation.ReflTransGen (M.WordHeapRel ω)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ h₁ h₂ := WordPos.ext <| Fin.ext <|
    Nat.le_antisymm (wordHeapRel_reflTransGen_val_le h₁) (wordHeapRel_reflTransGen_val_le h₂)

/-- The `B`-labeled heap of a word `ω : List B` with respect to `M`. -/
@[expose] def wordHeap (M : CoxeterMatrix B) (ω : List B) : Heap.{0, u} B :=
  ⟨WordPos M ω, fun p ↦ ω[p.pos]⟩

/-- `Fintype` instance on `M.wordHeap ω`. -/
instance instFintypeWordHeap (M : CoxeterMatrix B) (ω : List B) : Fintype (M.wordHeap ω) :=
  WordPos.instFintype M ω

/-- `DecidableEq` instance on `M.wordHeap ω`. -/
instance instDecidableEqWordHeap (M : CoxeterMatrix B) (ω : List B) :
    DecidableEq (M.wordHeap ω) := WordPos.instDecidableEq M ω

@[simp, grind =] theorem wordHeap_label (M : CoxeterMatrix B) (ω : List B) (p : M.wordHeap ω) :
    (M.wordHeap ω).label p = ω[p.pos] := (rfl)

@[simp] theorem card_wordHeap (M : CoxeterMatrix B) (ω : List B) :
    Fintype.card (M.wordHeap ω) = ω.length := by
  change Fintype.card (WordPos M ω) = ω.length
  simpa using Fintype.card_congr (WordPos.equivFin M ω)

/-- The `Nat.card` of `M.wordHeap ω` equals `ω.length`. -/
theorem natCard_wordHeap (M : CoxeterMatrix B) (ω : List B) :
    Nat.card (M.wordHeap ω) = ω.length := by rw [Nat.card_eq_fintype_card, card_wordHeap]

/-- In `M.wordHeap ω`, `p ≤ q` implies `(p.pos : ℕ) ≤ (q.pos : ℕ)`. -/
theorem wordHeap_le_imp_val_le {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (h : p ≤ q) : (p.pos : ℕ) ≤ (q.pos : ℕ) := wordHeapRel_reflTransGen_val_le h

/-- In `M.wordHeap ω`, `p < q` implies `(p.pos : ℕ) < (q.pos : ℕ)`. -/
theorem wordHeap_lt_imp_val_lt {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (h : p < q) : (p.pos : ℕ) < (q.pos : ℕ) :=
  lt_of_le_of_ne (wordHeap_le_imp_val_le h.le) fun heq ↦ h.ne (WordPos.ext (Fin.ext heq))

/-- If `(p.pos : ℕ) < (q.pos : ℕ)` and `M label(p) label(q) ≠ 2`, then `p < q` in `M.wordHeap ω`. -/
theorem wordHeap_lt_of_lt_of_ne_two {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (hlt : (p.pos : ℕ) < (q.pos : ℕ))
    (hne2 : M ((M.wordHeap ω).label p) ((M.wordHeap ω).label q) ≠ 2) : p < q :=
  lt_of_le_of_ne (Relation.ReflTransGen.single ⟨hlt, hne2⟩)
    fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)

/-- Distinct vertices `p ≠ q` of `M.wordHeap ω` with `M label(p) label(q) ≠ 2` are comparable. -/
theorem wordHeap_comparable_of_ne_two {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (hpq : p ≠ q) (hne2 : M ((M.wordHeap ω).label p) ((M.wordHeap ω).label q) ≠ 2) :
    p < q ∨ q < p := by
  rcases lt_or_gt_of_ne (fun h : (p.pos : ℕ) = (q.pos : ℕ) ↦ hpq (WordPos.ext (Fin.ext h))) with
    hlt | hgt
  · exact Or.inl (wordHeap_lt_of_lt_of_ne_two hlt hne2)
  · exact Or.inr (wordHeap_lt_of_lt_of_ne_two hgt (M.symmetric _ _ ▸ hne2))

/-- Distinct vertices `p ≠ q` of `M.wordHeap ω` with equal labels are strictly comparable. -/
theorem wordHeap_comparable_of_label_eq {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (hpq : p ≠ q) (hlab : (M.wordHeap ω).label p = (M.wordHeap ω).label q) : p < q ∨ q < p :=
  wordHeap_comparable_of_ne_two hpq (by rw [hlab, M.diagonal]; decide)

/-- If `p ≠ q` in `M.wordHeap ω` are incomparable, then `M label(p) label(q) = 2`. -/
theorem wordHeap_eq_two_of_incomparable {M : CoxeterMatrix B} {ω : List B} {p q : M.wordHeap ω}
    (hpq : p ≠ q) (h₁ : ¬ p ≤ q) (h₂ : ¬ q ≤ p) :
    M ((M.wordHeap ω).label p) ((M.wordHeap ω).label q) = 2 := by
  by_contra hne2
  exact (wordHeap_comparable_of_ne_two hpq hne2).elim (fun h ↦ h₁ h.le) (fun h ↦ h₂ h.le)

/-- If every vertex of `M.wordHeap ω` is minimal, distinct vertices have commuting labels. -/
theorem wordHeapPairwiseCommute_of_forall_isMin {M : CoxeterMatrix B} {ω : List B}
    (hmin : ∀ p : M.wordHeap ω, IsMin p) {p q : M.wordHeap ω} (hpq : p ≠ q) :
    M ((M.wordHeap ω).label p) ((M.wordHeap ω).label q) = 2 :=
  wordHeap_eq_two_of_incomparable hpq
    (fun hle ↦ hpq (le_antisymm hle (hmin q hle)))
    (fun hle ↦ hpq (le_antisymm (hmin p hle) hle))

/-- A maximal vertex `q` of `M.wordHeap ω` commutes in `M` with every strictly later vertex `k`. -/
theorem eq_two_of_isMax_of_pos_lt {M : CoxeterMatrix B} {ω : List B} {q k : M.wordHeap ω}
    (hq : IsMax q) (hlt : (q.pos : ℕ) < (k.pos : ℕ)) :
    M ((M.wordHeap ω).label q) ((M.wordHeap ω).label k) = 2 := by
  by_contra hne2; have hqk := wordHeap_lt_of_lt_of_ne_two hlt hne2
  exact hqk.ne (le_antisymm hqk.le (hq hqk.le))

/-- A minimal vertex `p` of `M.wordHeap ω` commutes in `M` with earlier vertices `k`. -/
theorem eq_two_of_isMin_of_pos_gt {M : CoxeterMatrix B} {ω : List B} {p k : M.wordHeap ω}
    (hp : IsMin p) (hlt : (k.pos : ℕ) < (p.pos : ℕ)) :
    M ((M.wordHeap ω).label k) ((M.wordHeap ω).label p) = 2 := by
  by_contra hne2; have hkp := wordHeap_lt_of_lt_of_ne_two hlt hne2
  exact hkp.ne (le_antisymm hkp.le (hp hkp.le))

private lemma reflTransGen_map {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hf : ∀ x y, r₁ x y → r₂ (f x) (f y)) {a b : α}
    (h : Relation.ReflTransGen r₁ a b) : Relation.ReflTransGen r₂ (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf _ _ hstep)

/-- The final vertex of `M.wordHeap (ω ++ [s])`, corresponding to index `ω.length`. -/
def wordHeapSnocMax (M : CoxeterMatrix B) (ω : List B) (s : B) : M.wordHeap (ω ++ [s]) :=
  WordPos.ofFin ⟨ω.length, by simp⟩

@[simp] theorem wordHeapSnocMax_pos_val (M : CoxeterMatrix B) (ω : List B) (s : B) :
    ((M.wordHeapSnocMax ω s).pos : ℕ) = ω.length := (rfl)

/-- The label of `M.wordHeapSnocMax ω s` in `M.wordHeap (ω ++ [s])` is `s`. -/
theorem wordHeapSnocMax_label (M : CoxeterMatrix B) (ω : List B) (s : B) :
    (M.wordHeap (ω ++ [s])).label (M.wordHeapSnocMax ω s) = s := by simp [wordHeap, wordHeapSnocMax]

/-- The final vertex `M.wordHeapSnocMax ω s` is maximal in `M.wordHeap (ω ++ [s])`. -/
theorem isMax_wordHeapSnocMax (M : CoxeterMatrix B) (ω : List B) (s : B) :
    IsMax (M.wordHeapSnocMax ω s) := by
  intro q hle
  have hval := wordHeap_le_imp_val_le hle; rw [wordHeapSnocMax_pos_val] at hval
  have hlt := q.pos.isLt; simp only [List.length_append, List.length_singleton] at hlt
  have hq : q = M.wordHeapSnocMax ω s :=
    WordPos.ext (Fin.ext (by dsimp [wordHeapSnocMax]; omega))
  exact hq ▸ le_rfl

private lemma snoc_pos_lt {M : CoxeterMatrix B} {ω : List B} {s : B}
    (p : (M.wordHeap (ω ++ [s])).subheap {M.wordHeapSnocMax ω s}ᶜ) :
        (p.val.pos : ℕ) < ω.length := by
  have hlt := p.val.pos.isLt
  have hne : (p.val.pos : ℕ) ≠ ω.length := fun h ↦ p.property (WordPos.ext (Fin.ext h))
  simp only [List.length_append, List.length_singleton] at hlt; omega

private lemma snoc_idx_lt {ω : List B} (s : B) (i : Fin ω.length) :
    (i : ℕ) < (ω ++ [s]).length := by
  rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.isLt

private lemma snoc_le_iff {M : CoxeterMatrix B} {ω : List B} {s : B}
    (p q : (M.wordHeap (ω ++ [s])).subheap {M.wordHeapSnocMax ω s}ᶜ) :
    (WordPos.ofFin ⟨p.val.pos.val, snoc_pos_lt p⟩ : M.wordHeap ω) ≤
      WordPos.ofFin ⟨q.val.pos.val, snoc_pos_lt q⟩ ↔ p ≤ q := by
  refine ⟨fun h ↦ reflTransGen_map
      (fun x : M.wordHeap ω ↦ (WordPos.ofFin ⟨x.pos.val, snoc_idx_lt s x.pos⟩ :
        M.wordHeap (ω ++ [s])))
      (fun a b hab ↦ ⟨hab.1, by
        have h1 : (ω ++ [s])[a.pos.val]'(snoc_idx_lt s a.pos) = ω[a.pos] :=
          List.getElem_append_left a.pos.isLt
        have h2 : (ω ++ [s])[b.pos.val]'(snoc_idx_lt s b.pos) = ω[b.pos] :=
          List.getElem_append_left b.pos.isLt
        simpa [h1, h2] using hab.2⟩) h, fun h ↦ ?_⟩
  have H : ∀ {x y : M.wordHeap (ω ++ [s])},
      Relation.ReflTransGen (M.WordHeapRel (ω ++ [s])) x y →
      ∀ (hx : (x.pos : ℕ) < ω.length) (hy : (y.pos : ℕ) < ω.length),
      Relation.ReflTransGen (M.WordHeapRel ω)
        (WordPos.ofFin ⟨x.pos.val, hx⟩) (WordPos.ofFin ⟨y.pos.val, hy⟩) := by
    intro x y hxy; induction hxy with
    | refl => intro _ _; exact .refl
    | @tail b c _ hbc ih =>
      intro hx hc; have hb := lt_trans hbc.1 hc
      exact (ih hx hb).tail
        ⟨hbc.1, by simpa [List.getElem_append_left hb, List.getElem_append_left hc] using hbc.2⟩
  exact H h (snoc_pos_lt p) (snoc_pos_lt q)

/-- Removing `M.wordHeapSnocMax ω s` from `M.wordHeap (ω ++ [s])` recovers `M.wordHeap ω`. -/
def wordHeapSnocSubheapIso (M : CoxeterMatrix B) (ω : List B) (s : B) :
    HeapIso ((M.wordHeap (ω ++ [s])).subheap {M.wordHeapSnocMax ω s}ᶜ) (M.wordHeap ω) :=
  ⟨{ toFun := fun p ↦ WordPos.ofFin ⟨p.val.pos.val, snoc_pos_lt p⟩,
     invFun := fun q ↦ ⟨WordPos.ofFin ⟨q.pos.val, snoc_idx_lt s q.pos⟩, fun h ↦
       q.pos.isLt.ne (congrArg (fun x : M.wordHeap (ω ++ [s]) ↦ (x.pos : ℕ)) h)⟩,
     left_inv := fun _ ↦ Subtype.ext (WordPos.ext rfl), right_inv := fun _ ↦ WordPos.ext rfl,
     map_rel_iff' := @fun p q ↦ snoc_le_iff p q },
   fun p ↦ (List.getElem_append_left (snoc_pos_lt p)).symm⟩

/-- The initial vertex of `M.wordHeap (s :: ω)`, corresponding to index `0`. -/
def wordHeapConsMin (M : CoxeterMatrix B) (s : B) (ω : List B) : M.wordHeap (s :: ω) :=
  WordPos.ofFin ⟨0, by simp⟩

@[simp] theorem wordHeapConsMin_pos_val (M : CoxeterMatrix B) (s : B) (ω : List B) :
    ((M.wordHeapConsMin s ω).pos : ℕ) = 0 := (rfl)

/-- The label of `M.wordHeapConsMin s ω` in `M.wordHeap (s :: ω)` is `s`. -/
theorem wordHeapConsMin_label (M : CoxeterMatrix B) (s : B) (ω : List B) :
    (M.wordHeap (s :: ω)).label (M.wordHeapConsMin s ω) = s := (rfl)

/-- The initial vertex `M.wordHeapConsMin s ω` is minimal in `M.wordHeap (s :: ω)`. -/
theorem isMin_wordHeapConsMin (M : CoxeterMatrix B) (s : B) (ω : List B) :
    IsMin (M.wordHeapConsMin s ω) := by
  intro q hle; have hval := wordHeap_le_imp_val_le hle; rw [wordHeapConsMin_pos_val] at hval
  have hq : q = M.wordHeapConsMin s ω := WordPos.ext (Fin.ext (Nat.eq_zero_of_le_zero hval))
  exact hq ▸ le_rfl

private lemma cons_pos_pred_lt {s : B} {ω : List B} (i : Fin (s :: ω).length)
    (hi : (i : ℕ) ≠ 0) : i.val - 1 < ω.length := by
  have hlt := i.isLt; simp only [List.length_cons] at hlt; omega

private lemma getElem_cons_pred {s : B} {ω : List B} (i : Fin (s :: ω).length)
    (hi : (i : ℕ) ≠ 0) : (s :: ω)[i] = ω[i.val - 1]'(cons_pos_pred_lt i hi) := by
  simp [List.getElem_cons, hi]

private lemma cons_sub_ne_zero {M : CoxeterMatrix B} {s : B} {ω : List B}
    (p : (M.wordHeap (s :: ω)).subheap {M.wordHeapConsMin s ω}ᶜ) : (p.val.pos : ℕ) ≠ 0 :=
  fun h ↦ p.property (WordPos.ext (Fin.ext h))

private lemma cons_le_iff {M : CoxeterMatrix B} {s : B} {ω : List B}
    (p q : (M.wordHeap (s :: ω)).subheap {M.wordHeapConsMin s ω}ᶜ) :
    (WordPos.ofFin ⟨p.val.pos.val -
        1, cons_pos_pred_lt p.val.pos (cons_sub_ne_zero p)⟩ : M.wordHeap ω) ≤
      WordPos.ofFin ⟨q.val.pos.val - 1, cons_pos_pred_lt q.val.pos (cons_sub_ne_zero q)⟩ ↔
          p ≤ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := reflTransGen_map (r₂ := M.WordHeapRel (s :: ω))
      (fun x : M.wordHeap ω ↦ (WordPos.ofFin ⟨x.pos.val + 1, by simp⟩ : M.wordHeap (s :: ω)))
      (fun a b hab ↦ ⟨Nat.add_lt_add_right hab.1 1, by simpa using hab.2⟩) h
    have hp0 : p.val.pos.val ≠ 0 := cons_sub_ne_zero p
    have hq0 : q.val.pos.val ≠ 0 := cons_sub_ne_zero q
    have hp_eq : (WordPos.ofFin ⟨p.val.pos.val - 1 + 1,
        by simp [cons_pos_pred_lt p.val.pos hp0]⟩ : M.wordHeap (s :: ω)) = p.val :=
      WordPos.ext (Fin.ext (by dsimp; omega))
    have hq_eq : (WordPos.ofFin ⟨q.val.pos.val - 1 + 1,
        by simp [cons_pos_pred_lt q.val.pos hq0]⟩ : M.wordHeap (s :: ω)) = q.val :=
      WordPos.ext (Fin.ext (by dsimp; omega))
    change Relation.ReflTransGen (M.WordHeapRel (s :: ω)) p.val q.val; rwa [hp_eq, hq_eq] at hmap
  · have hp_pos : 0 < (p.val.pos : ℕ) := Nat.pos_of_ne_zero (cons_sub_ne_zero p)
    have H : ∀ {x y : M.wordHeap (s :: ω)},
        Relation.ReflTransGen (M.WordHeapRel (s :: ω)) x y →
        ∀ (hx : (x.pos : ℕ) ≠ 0) (hy : (y.pos : ℕ) ≠ 0),
        Relation.ReflTransGen (M.WordHeapRel ω)
          (WordPos.ofFin ⟨x.pos.val - 1, cons_pos_pred_lt x.pos hx⟩)
          (WordPos.ofFin ⟨y.pos.val - 1, cons_pos_pred_lt y.pos hy⟩) := by
      intro x y hxy; induction hxy with
      | refl => intro _ _; exact .refl
      | @tail b c hxb hbc ih =>
        intro hx _
        have hb := (lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (wordHeap_le_imp_val_le hxb)).ne'
        have hc := (lt_trans (Nat.pos_of_ne_zero hb) hbc.1).ne'
        have hlt_bc : b.pos.val - 1 < c.pos.val - 1 := by
          have hb0 : b.pos.val ≠ 0 := hb; have h1 : b.pos.val < c.pos.val := hbc.1; omega
        exact (ih hx hb).tail ⟨hlt_bc,
          by simpa [getElem_cons_pred b.pos hb, getElem_cons_pred c.pos hc] using hbc.2⟩
    exact H h (cons_sub_ne_zero p) (lt_of_lt_of_le hp_pos (wordHeap_le_imp_val_le h)).ne'

/-- Removing `M.wordHeapConsMin s ω` from `M.wordHeap (s :: ω)` recovers `M.wordHeap ω`. -/
def wordHeapConsSubheapIso (M : CoxeterMatrix B) (s : B) (ω : List B) :
    HeapIso ((M.wordHeap (s :: ω)).subheap {M.wordHeapConsMin s ω}ᶜ) (M.wordHeap ω) :=
  ⟨{ toFun := fun p ↦ WordPos.ofFin ⟨p.val.pos.val -
      1, cons_pos_pred_lt p.val.pos (cons_sub_ne_zero p)⟩,
     invFun := fun q ↦ ⟨WordPos.ofFin ⟨q.pos.val + 1, by simp⟩, fun h ↦
       Nat.succ_ne_zero q.pos.val (congrArg (fun x : M.wordHeap (s :: ω) ↦ (x.pos : ℕ)) h)⟩,
     left_inv := fun p ↦ by
       have hp0 : p.val.pos.val ≠ 0 := cons_sub_ne_zero p
       exact Subtype.ext (WordPos.ext (Fin.ext (by dsimp; omega))),
     right_inv := fun _ ↦ WordPos.ext rfl, map_rel_iff' := @fun p q ↦ cons_le_iff p q },
   fun p ↦ (getElem_cons_pred p.val.pos (cons_sub_ne_zero p)).symm⟩

private def swapIdx (k m : ℕ) : ℕ := if m = k then k + 1 else if m = k + 1 then k else m

private lemma swapIdx_involutive (k m : ℕ) : swapIdx k (swapIdx k m) = m := by
  dsimp [swapIdx]; split_ifs <;> omega

private lemma getElem_commMove_swap (pre suf : List B) (i j : B) (m : ℕ)
    (hm : m < (pre ++ [i, j] ++ suf).length) :
    (pre ++ [j, i] ++ suf)[swapIdx pre.length m]'(by
      dsimp [swapIdx]; simp only [List.length_append, List.length_cons, List.length_nil] at hm ⊢
      split_ifs <;> omega) = (pre ++ [i, j] ++ suf)[m] := by
  dsimp [swapIdx]; simp only [List.length_append, List.length_cons, List.length_nil] at hm
  by_cases hlt : m < pre.length
  · have h1 : ¬ m = pre.length := by omega
    have h2 : ¬ m = pre.length + 1 := by omega
    simp only [h1, h2, ↓reduceIte, List.append_assoc, List.getElem_append_left hlt]
  · by_cases heq0 : m = pre.length
    · subst heq0; simp [List.append_assoc, List.getElem_append_right]
    · by_cases heq1 : m = pre.length + 1
      · subst heq1; simp [List.append_assoc, List.getElem_append_right]
      · simp only [heq0, heq1, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp

private lemma exists_commMove_heapHom (M : CoxeterMatrix B) (pre suf : List B) {i j : B}
    (hM : M i j = 2) :
    ∃ φ : HeapHom (M.wordHeap (pre ++ [i, j] ++ suf)) (M.wordHeap (pre ++ [j, i] ++ suf)),
      ∀ p, (φ p).pos.val = swapIdx pre.length p.pos.val := by
  let f : M.wordHeap (pre ++ [i, j] ++ suf) → M.wordHeap (pre ++ [j, i] ++ suf) := fun p ↦
    WordPos.ofFin ⟨swapIdx pre.length p.pos.val, by
      have hm := p.pos.isLt
      dsimp [swapIdx]; simp only [List.length_append, List.length_cons, List.length_nil] at hm ⊢
      split_ifs <;> omega⟩
  refine ⟨⟨f, fun p q hpq ↦ reflTransGen_map f (fun b c hbc ↦ ⟨?_, ?_⟩) hpq,
    fun p ↦ getElem_commMove_swap pre suf i j p.pos.val p.pos.isLt⟩, fun _ ↦ rfl⟩
  · have hnot : ¬ ((b.pos : ℕ) = pre.length ∧ (c.pos : ℕ) = pre.length + 1) := by
      rintro ⟨hb0, hc1⟩
      have hbi : (pre ++ [i, j] ++ suf)[b.pos] = i := by
        have : (b.pos : ℕ) = pre.length := hb0
        simp [this, List.append_assoc, List.getElem_append_right]
      have hcj : (pre ++ [i, j] ++ suf)[c.pos] = j := by
        have : (c.pos : ℕ) = pre.length + 1 := hc1
        simp [this, List.append_assoc, List.getElem_append_right]
      exact hbc.2 (by rw [hbi, hcj, hM])
    have hlt := hbc.1; dsimp [f, swapIdx]; split_ifs <;> omega
  · dsimp [f]; rw [getElem_commMove_swap pre suf i j b.pos.val b.pos.isLt,
      getElem_commMove_swap pre suf i j c.pos.val c.pos.isLt]; exact hbc.2

/-- An elementary commutation move induces an isomorphism of word heaps. -/
theorem IsCommMove.heapIso {M : CoxeterMatrix B} {u v : List B} (h : M.IsCommMove u v) :
    Nonempty (HeapIso (M.wordHeap u) (M.wordHeap v)) := by
  obtain ⟨pre, suf, i, j, hM, rfl, rfl⟩ := h
  obtain ⟨φ, hφ⟩ := exists_commMove_heapHom M pre suf hM
  obtain ⟨ψ, hψ⟩ := exists_commMove_heapHom M pre suf ((M.symmetric j i).trans hM)
  refine ⟨HeapIso.ofHomInv φ ψ ?_ ?_⟩
  · ext p; exact WordPos.ext (Fin.ext ((hψ (φ p)).trans ((congrArg _ (hφ p)).trans
      (swapIdx_involutive pre.length p.pos.val))))
  · ext q; exact WordPos.ext (Fin.ext ((hφ (ψ q)).trans ((congrArg _ (hψ q)).trans
      (swapIdx_involutive pre.length q.pos.val))))

/-- **Stembridge's heap invariance under commutation equivalence** (Stembridge 1996, Proposition
2.2): any two commutation-equivalent words have isomorphic `B`-heaps. -/
theorem CommEquivalent.heapIso {M : CoxeterMatrix B} {u v : List B} (h : M.CommEquivalent u v) :
    Nonempty (HeapIso (M.wordHeap u) (M.wordHeap v)) :=
  h.induction_on IsCommMove.heapIso (fun x ↦ ⟨HeapIso.refl (M.wordHeap x)⟩)
    (fun ⟨e⟩ ↦ ⟨e.symm⟩) (fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩)
end WordHeap
end CoxeterMatrix

namespace CoxeterSystem
section CanonicalHeap
open LabeledHeap
universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
/-- **Stembridge's heap well-definedness theorem** (Stembridge 1996, Proposition 2.2): any two
reduced expressions for a fully commutative element `w` have isomorphic word heaps. -/
theorem IsFullyCommutative.wordHeap_iso {cs : CoxeterSystem M W} {w : W}
    (hw : cs.IsFullyCommutative w) {ω₁ ω₂ : List B}
    (hω₁ : cs.IsReduced ω₁) (hω₂ : cs.IsReduced ω₂)
    (hp₁ : cs.wordProd ω₁ = w) (hp₂ : cs.wordProd ω₂ = w) :
    Nonempty (HeapIso (M.wordHeap ω₁) (M.wordHeap ω₂)) := (hw ω₁ ω₂ hω₁ hω₂ hp₁ hp₂).heapIso

/-- Canonical `B`-heap representative `cs.heap w` of an element `w : W`. -/
@[expose] noncomputable def heap (cs : CoxeterSystem M W) (w : W) : Heap.{0, u} B :=
  M.wordHeap (cs.exists_isReduced w).choose

/-- `Fintype` instance on `cs.heap w`. -/
noncomputable instance instFintypeHeap (cs : CoxeterSystem M W) (w : W) : Fintype (cs.heap w) :=
  CoxeterMatrix.instFintypeWordHeap M (cs.exists_isReduced w).choose

/-- `DecidableEq` instance on `cs.heap w`. -/
noncomputable instance instDecidableEqHeap (cs : CoxeterSystem M W) (w : W) :
    DecidableEq (cs.heap w) :=
  CoxeterMatrix.instDecidableEqWordHeap M (cs.exists_isReduced w).choose

@[simp] theorem card_heap (cs : CoxeterSystem M W) (w : W) :
    Fintype.card (cs.heap w) = cs.length w := by
  have hspec := (cs.exists_isReduced w).choose_spec
  change Fintype.card (M.wordHeap (cs.exists_isReduced w).choose) = cs.length w
  rw [CoxeterMatrix.card_wordHeap, ← hspec.1.eq, ← hspec.2]

/-- The `Nat.card` of `cs.heap w` equals `cs.length w`. -/
theorem natCard_heap (cs : CoxeterSystem M W) (w : W) :
    Nat.card (cs.heap w) = cs.length w := by rw [Nat.card_eq_fintype_card, cs.card_heap]

/-- For a fully commutative element `w` and reduced expression `ω` for `w`, `cs.heap w` is
isomorphic to `M.wordHeap ω`. -/
theorem IsFullyCommutative.heapIsoWordHeap {cs : CoxeterSystem M W} {w : W}
    (hw : cs.IsFullyCommutative w) {ω : List B} (hω : cs.IsReduced ω) (hp : cs.wordProd ω = w) :
    Nonempty (HeapIso (cs.heap w) (M.wordHeap ω)) :=
  hw.wordHeap_iso (cs.exists_isReduced w).choose_spec.1 hω
    (cs.exists_isReduced w).choose_spec.2.symm hp

/-- Chosen `HeapIso (cs.heap w) (M.wordHeap ω)` for a fully commutative `w` and reduced word `ω`. -/
noncomputable def IsFullyCommutative.heapIsoOfIsReduced {cs : CoxeterSystem M W} {w : W}
    (hw : cs.IsFullyCommutative w) {ω : List B} (hω : cs.IsReduced ω) (hp : cs.wordProd ω = w) :
    HeapIso (cs.heap w) (M.wordHeap ω) := (hw.heapIsoWordHeap hω hp).some
end CanonicalHeap
/-! ### 4. The Ancestor Property and the Hart–Rowley Conjecture -/
section AncestorProperty
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
/-- `w` has the *ancestor property* (Hart–Rowley 2025) if `[1, w] = {x | cs.RightWeakLE x w}`
contains a unique nontrivial involution of maximal Coxeter length. -/
def HasAncestorProperty (w : W) : Prop :=
  ∃! x : W, (cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1) ∧
    ∀ y : W, cs.RightWeakLE y w → y ≠ 1 → y ^ 2 = 1 → cs.length y ≤ cs.length x

theorem hasAncestorProperty_def (w : W) :
    cs.HasAncestorProperty w =
      (∃! x : W, (cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1) ∧
        ∀ y : W, cs.RightWeakLE y w → y ≠ 1 → y ^ 2 = 1 → cs.length y ≤ cs.length x) := (rfl)

@[grind =] theorem hasAncestorProperty_iff {w : W} :
    cs.HasAncestorProperty w ↔
      ∃! x : W, (cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1) ∧
        ∀ y : W, cs.RightWeakLE y w → y ≠ 1 → y ^ 2 = 1 → cs.length y ≤ cs.length x := Iff.rfl

/-- The identity element `1 : W` never has the ancestor property. -/
@[simp] theorem not_hasAncestorProperty_one : ¬ cs.HasAncestorProperty 1 := by
  rintro ⟨x, ⟨⟨hx1, hne, -⟩, -⟩, -⟩; exact hne (cs.rightWeakLE_one_iff.mp hx1)

/-- Every simple reflection `cs.simple i` has the ancestor property. -/
theorem hasAncestorProperty_simple (i : B) : cs.HasAncestorProperty (cs.simple i) := by
  have hs_ne : cs.simple i ≠ 1 := fun h ↦ by have hlen := congrArg cs.length h; simp at hlen
  refine ⟨cs.simple i, ⟨⟨cs.rightWeakLE_refl _, hs_ne, cs.simple_sq i⟩,
    fun y hy _ _ ↦ hy.length_le⟩, ?_⟩
  rintro y ⟨⟨hy, hy_ne, -⟩, -⟩
  have hsum := cs.rightWeakLE_iff.mp hy; rw [cs.length_simple] at hsum
  have hy_pos : cs.length y ≠ 0 := mt cs.length_eq_zero_iff.mp hy_ne
  exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp (by omega))

/-- Every `w ≠ 1` admits at least one maximal-length nontrivial involution in `[1, w]`. -/
theorem exists_max_involution_rightWeakLE {w : W} (hw : w ≠ 1) :
    ∃ x : W, (cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1) ∧
      ∀ y : W, cs.RightWeakLE y w → y ≠ 1 → y ^ 2 = 1 → cs.length y ≤ cs.length x := by
  classical
  let S : Set W := {x : W | cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1}
  have hfin : S.Finite := (cs.finite_setOf_rightWeakLE w).subset fun _ hx ↦ hx.1
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  have hs_ne : cs.simple i ≠ 1 := fun h ↦ by have hlen := congrArg cs.length h; simp at hlen
  have hne : hfin.toFinset.Nonempty :=
    ⟨cs.simple i, hfin.mem_toFinset.mpr
      ⟨cs.simple_rightWeakLE_iff_isLeftDescent.mpr hi, hs_ne, cs.simple_sq i⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image hfin.toFinset cs.length hne
  exact ⟨x, hfin.mem_toFinset.mp hx,
    fun y hyw hy1 hy2 ↦ hmax y (hfin.mem_toFinset.mpr ⟨hyw, hy1, hy2⟩)⟩

/-- Uniqueness among maximal-length nontrivial involutions in `[1, w]` suffices for `w ≠ 1`. -/
theorem hasAncestorProperty_of_unique_max_involution {w : W} (hw : w ≠ 1)
    (huniq : ∀ x y : W,
      (cs.RightWeakLE x w ∧ x ≠ 1 ∧ x ^ 2 = 1) →
      (∀ z : W, cs.RightWeakLE z w → z ≠ 1 → z ^ 2 = 1 → cs.length z ≤ cs.length x) →
      (cs.RightWeakLE y w ∧ y ≠ 1 ∧ y ^ 2 = 1) →
      (∀ z : W, cs.RightWeakLE z w → z ≠ 1 → z ^ 2 = 1 → cs.length z ≤ cs.length y) →
      x = y) : cs.HasAncestorProperty w := by
  obtain ⟨x, hx, hxmax⟩ := cs.exists_max_involution_rightWeakLE hw
  exact ⟨x, ⟨hx, hxmax⟩, fun y ⟨hy, hymax⟩ ↦ huniq y x hy hymax hx hxmax⟩
end AncestorProperty
section HartRowley
universe u v
/-- **Hart–Rowley Conjecture** (Hart and Rowley, *"A note on involution prefixes in Coxeter
groups"*, 2025): in every finite Coxeter system, every `w ≠ 1` has the ancestor property. -/
def HartRowleyConjecture : Prop :=
  ∀ (B : Type u) (W : Type v) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) [Finite W]
    (w : W), w ≠ 1 → cs.HasAncestorProperty w

theorem hartRowleyConjecture_def :
    HartRowleyConjecture.{u, v} =
      (∀ (B : Type u) (W : Type v) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
        [Finite W] (w : W), w ≠ 1 → cs.HasAncestorProperty w) := (rfl)

@[grind =] theorem hartRowleyConjecture_iff :
    HartRowleyConjecture.{u, v} ↔
      ∀ (B : Type u) (W : Type v) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
        [Finite W] (w : W), w ≠ 1 → cs.HasAncestorProperty w := Iff.rfl

/-- Specialization of `CoxeterSystem.HartRowleyConjecture` to a finite Coxeter system. -/
theorem HasAncestorProperty.of_hartRowleyConjecture (h : HartRowleyConjecture.{u, v})
    {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]
    {w : W} (hw : w ≠ 1) : cs.HasAncestorProperty w := h B W M cs w hw
end HartRowley
end CoxeterSystem

/-! ### 5. Simple-reflection conjugacy in right-angled systems and concrete witnesses -/

namespace CoxeterMatrix
/-- In a right-angled Coxeter system, `cs.simple i` and `cs.simple j` are conjugate iff `i = j`. -/
theorem IsRightAngled.simple_isConj_iff {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (hM : M.IsRightAngled) (cs : CoxeterSystem M W) {i j : B} :
    IsConj (cs.simple i) (cs.simple j) ↔ i = j := by
  refine ⟨fun hconj ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  have hsq : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  classical
  let f : B → Multiplicative (ZMod 2) := fun k ↦ if k = i then Multiplicative.ofAdd 1 else 1
  have hrel : M.IsLiftable f := fun r s ↦ by
    by_cases hrs : r = s
    · subst hrs; have hmul : f r * f r = 1 := by simpa [pow_two] using hsq (f r)
      rw [hmul, one_pow]
    · exact (hM r s hrs).elim (fun h2 ↦ by rw [h2]; exact hsq (f r * f s))
        (fun h0 ↦ by rw [h0, pow_zero])
  let φ : W →* Multiplicative (ZMod 2) := cs.lift ⟨f, hrel⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have himg : φ (cs.simple j) = φ (cs.simple i) := by
    rw [← hg, map_mul, map_mul, map_inv]; exact mul_inv_cancel_comm (φ g) (φ (cs.simple i))
  rw [cs.lift_apply_simple hrel j, cs.lift_apply_simple hrel i] at himg; by_contra hne
  have hfi : f i = Multiplicative.ofAdd 1 := by simp [f]
  have hfj : f j = 1 := by simp [f, Ne.symm hne]
  rw [hfi, hfj] at himg; exact zero_ne_one (congrArg Multiplicative.toAdd himg)

/-- In a right-angled Coxeter system, `u * cs.simple i * u⁻¹ = v * cs.simple j * v⁻¹ → i = j`. -/
theorem IsRightAngled.eq_of_conj_simple_eq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (hM : M.IsRightAngled) (cs : CoxeterSystem M W) {u v : W} {i j : B}
    (h : u * cs.simple i * u⁻¹ = v * cs.simple j * v⁻¹) : i = j := by
  refine (hM.simple_isConj_iff cs).mp (isConj_iff.mpr ⟨v⁻¹ * u, ?_⟩)
  calc
    (v⁻¹ * u) * cs.simple i * (v⁻¹ * u)⁻¹ = v⁻¹ * (u * cs.simple i * u⁻¹) * v := by group
    _ = cs.simple j := by rw [h]; group
end CoxeterMatrix

namespace CoxeterSystem
/-- Concrete negative witness: in `(CoxeterMatrix.I 1).toCoxeterSystem` ($I_2(3) \cong S_3$), the
longest element spelled by `[0, 1, 0]` is not fully commutative. -/
theorem not_isFullyCommutative_I_one_longest :
    ¬ (CoxeterMatrix.I 1).toCoxeterSystem.IsFullyCommutative
        ((CoxeterMatrix.I 1).toCoxeterSystem.wordProd [0, 1, 0]) := by
  let M := CoxeterMatrix.I 1; let cs := M.toCoxeterSystem
  rw [cs.isFullyCommutative_iff_forall_not_isBraidMoveOfLen]; push Not
  have hM01 : M 0 1 = 3 := by decide
  have hM10 : M 1 0 = 3 := by decide
  have hb01 : leftBraidWord M 0 1 = [0, 1, 0] := by
    rw [leftBraidWord_def, hM01, leftAlternatingWord_succ, leftAlternatingWord_succ,
      leftAlternatingWord_succ, leftAlternatingWord_zero]
  have hb10 : leftBraidWord M 1 0 = [1, 0, 1] := by
    rw [leftBraidWord_def, hM10, leftAlternatingWord_succ, leftAlternatingWord_succ,
      leftAlternatingWord_succ, leftAlternatingWord_zero]
  exact ⟨[0, 1, 0], hb01 ▸ cs.isReduced_leftBraidWord 0 1, rfl, 3, [1, 0, 1], by decide,
    isBraidMoveOfLen_iff.mpr
      ⟨[], [], 0, 1, by decide, hM01, by decide, by simp [hb01], by simp [hb10]⟩⟩
end CoxeterSystem
