module

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear and Affine Relations, Maximally Monotone Linear Operators, and Monotone Matrices

Linear and affine set-valued relations `A : E → Set F` on real vector spaces, maximally monotone
linear relations (`InMLR`), bounded monotone linear operators (`InBML`), and invertible bounded
monotone linear operators (`InBMLI`) on real inner product and Hilbert spaces, together with
finite-dimensional characterizations, paramonotonicity/rectangularity equivalences, and determinant
and orthogonal-group properties of monotone matrices.

## Main declarations

- **Linear relations**: `IsLinearRelation`, `isLinearRelation_iff`, `isLinearRelation_iff_mem`,
  `isLinearRelation_iff_exists_submodule`, `IsLinearRelation.graphSubmodule`,
  `IsLinearRelation.effectiveDomainSubmodule`, `IsLinearRelation.operatorRangeSubmodule`,
  `IsLinearRelation.zeroSubmodule`, `IsLinearRelation.applyZeroSubmodule`,
  `IsLinearRelation.add_subset`, `IsLinearRelation.add_eq_of_mem_effectiveDomain`,
  `IsLinearRelation.mem_iff_sub_mem_zero`, `IsLinearRelation.eq_image_add_zero`,
  `IsLinearRelation.isAtMostSingleValued_iff_apply_zero`,
  `IsLinearRelation.isDisjointlyInjective_iff_zeroSet`,
  `IsLinearRelation.exists_linearMap_of_univ_of_singleValued`, `IsLinearRelation.opInv`,
  `isLinearRelation_opInv_iff`, `IsLinearRelation.opSmul`, `IsLinearRelation.compSmulOp`,
  `IsLinearRelation.opAdd`, `IsLinearRelation.opSum`, `IsLinearRelation.weightedSumOp`,
  `IsLinearRelation.setResolvent`, `isLinearRelation_setResolvent_iff`.
- **Affine relations**: `IsAffineRelation`, `isAffineRelation_iff`, `isAffineRelation_iff_mem`,
  `isAffineRelation_iff_exists_affineSubspace`, `isAffineRelation_iff_line_closed`,
  `IsLinearRelation.isAffineRelation`, `isLinearRelation_iff_isAffineRelation_and_zero_mem`,
  `isAffineRelation_iff_exists_isLinearRelation`, `IsAffineRelation.opInv`,
  `isAffineRelation_opInv_iff`, `IsAffineRelation.shiftValOp`, `IsAffineRelation.shiftArgOp`,
  `IsAffineRelation.opSmul`, `IsAffineRelation.compSmulOp`, `IsAffineRelation.opAdd`,
  `IsAffineRelation.weightedSumOp`, `IsAffineRelation.setResolvent`,
  `isAffineRelation_setResolvent_iff`.
- **Maximally monotone linear classes**: `IsMaximalMonotone.isClosed_graph`, `InMLR`,
  `InMLR.opInv`, `inMLR_opInv_iff`, `InMLR.opSmul`, `InMLR.applyZeroSubmodule_eq_orthogonal`,
  `InMLR.zeroSubmodule_eq_orthogonal`, `isMaximalMonotone_and_isAffineRelation_iff_exists_inMLR`,
  `IsMaximalMonotone.isLinearRelation_iff_exists_continuousLinearMap_resolvent`,
  `IsMaximalMonotone.isAffineRelation_iff_exists_continuous_affine_resolvent`,
  `InBML`, `inBML_of_continuousLinearMap`, `inBML_iff_exists_continuousLinearMap`,
  `InBMLI`, `inBMLI_iff_inBML_and_opInv`, `inBMLI_of_continuousLinearEquiv`,
  `inBMLI_iff_exists_continuousLinearEquiv`.
- **Finite-dimensional characterizations**: `InMLR.tfae_inBML`, `InMLR.tfae_inBML_opInv`,
  `InBML.tfae_inBMLI`.
- **Paramonotonicity & rectangularity for linear monotone maps**: `symPart`,
  `inner_eq_zero_iff_symPart_eq_zero`, `isParamonotone_of_isRectangular_ofFun_linearMap`,
  `tfae_paramonotone_rectangular_linearMap`, `InBML.isParamonotone_iff_isRectangular`,
  `IsMonotoneMatrix`, `IsMonotoneMatrix.tfae_paramonotone_rectangular`.
- **Determinants & orthogonal group**: `IsMonotoneMatrix.det_smul_add_one_sub_smul_pos`,
  `IsMonotoneMatrix.det_nonneg`, `IsMonotoneMatrix.det_pos_of_det_ne_zero`,
  `IsMonotoneMatrix.det_pos_of_isUnit`, `IsMonotoneMatrix.det_eq_one_of_mem_orthogonalGroup`,
  `IsMonotoneMatrix.mem_specialOrthogonalGroup_of_mem_orthogonalGroup`,
  `isMonotoneMatrix_and_mem_orthogonalGroup_iff_specialOrthogonalGroup`.
- **Nontrivial witnesses**: `reflectionMatrix2`, `rotMatrix2`,
  `exists_nontrivial_linear_affine_witness`, `exists_nontrivial_mlr_bml_bmli_witness`,
  `exists_nontrivial_monotone_orthogonal_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Pointwise

namespace MonotoneOperator

/-! ### Linear Relations -/

section LinearRelation

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A set-valued operator $A : E \to \mathcal{P}(F)$ is a **linear relation** if its graph
$\mathrm{gra}(A) \subseteq E \times F$ is a real linear subspace (contains $0$ and is closed under
addition and real scalar multiplication). -/
def IsLinearRelation (A : E → Set F) : Prop :=
  (0 : E × F) ∈ graph A ∧
    (∀ p ∈ graph A, ∀ q ∈ graph A, p + q ∈ graph A) ∧
    (∀ (c : ℝ), ∀ p ∈ graph A, c • p ∈ graph A)
theorem isLinearRelation_def (A : E → Set F) :
    IsLinearRelation A ↔ (0 : E × F) ∈ graph A ∧
      (∀ p ∈ graph A, ∀ q ∈ graph A, p + q ∈ graph A) ∧
      (∀ (c : ℝ), ∀ p ∈ graph A, c • p ∈ graph A) := Iff.rfl
@[grind =] theorem isLinearRelation_iff {A : E → Set F} :
    IsLinearRelation A ↔ (0 : E × F) ∈ graph A ∧
      (∀ p ∈ graph A, ∀ q ∈ graph A, p + q ∈ graph A) ∧
      (∀ (c : ℝ), ∀ p ∈ graph A, c • p ∈ graph A) := Iff.rfl

/-- Componentwise characterization of `IsLinearRelation`. -/
theorem isLinearRelation_iff_mem {A : E → Set F} :
    IsLinearRelation A ↔ (0 : F) ∈ A 0 ∧
      (∀ ⦃x y : E⦄ ⦃u v : F⦄, u ∈ A x → v ∈ A y → u + v ∈ A (x + y)) ∧
      (∀ (c : ℝ) ⦃x : E⦄ ⦃u : F⦄, u ∈ A x → c • u ∈ A (c • x)) :=
  ⟨fun ⟨h0, ha, hs⟩ ↦ ⟨h0, fun x y u v hu hv ↦ ha (x, u) hu (y, v) hv,
      fun c x u hu ↦ hs c (x, u) hu⟩,
    fun ⟨h0, ha, hs⟩ ↦ ⟨h0, fun _ hp _ hq ↦ ha hp hq, fun c _ hp ↦ hs c hp⟩⟩

theorem IsLinearRelation.zero_mem_zero {A : E → Set F} (hA : IsLinearRelation A) : (0 : F) ∈ A 0 :=
  hA.1
theorem IsLinearRelation.add_mem {A : E → Set F} (hA : IsLinearRelation A)
    {x y : E} {u v : F} (hu : u ∈ A x) (hv : v ∈ A y) : u + v ∈ A (x + y) :=
  hA.2.1 (x, u) hu (y, v) hv
theorem IsLinearRelation.smul_mem {A : E → Set F} (hA : IsLinearRelation A)
    (c : ℝ) {x : E} {u : F} (hu : u ∈ A x) : c • u ∈ A (c • x) :=
  hA.2.2 c (x, u) hu
theorem IsLinearRelation.neg_mem {A : E → Set F} (hA : IsLinearRelation A)
    {x : E} {u : F} (hu : u ∈ A x) : -u ∈ A (-x) := by
  simpa using hA.smul_mem (-1 : ℝ) hu
theorem IsLinearRelation.sub_mem {A : E → Set F} (hA : IsLinearRelation A)
    {x y : E} {u v : F} (hu : u ∈ A x) (hv : v ∈ A y) : u - v ∈ A (x - y) := by
  simpa [sub_eq_add_neg] using hA.add_mem hu (hA.neg_mem hv)
theorem IsLinearRelation.sum_mem {A : E → Set F} (hA : IsLinearRelation A)
    {s : Finset ι} {x : ι → E} {u : ι → F} (h : ∀ i ∈ s, u i ∈ A (x i)) :
    ∑ i ∈ s, u i ∈ A (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA.zero_mem_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hA.add_mem (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The graph of a linear relation packaged as a `Submodule ℝ (E × F)`. -/
def IsLinearRelation.graphSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    Submodule ℝ (E × F) where
  carrier := graph A
  zero_mem' := hA.1
  add_mem' := fun {p q} hp hq ↦ hA.2.1 p hp q hq
  smul_mem' := fun c {p} hp ↦ hA.2.2 c p hp
@[simp, grind =] theorem IsLinearRelation.mem_graphSubmodule_iff {A : E → Set F}
    (hA : IsLinearRelation A) {p : E × F} : p ∈ hA.graphSubmodule ↔ p.2 ∈ A p.1 := Iff.rfl
@[simp] theorem IsLinearRelation.coe_graphSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    (hA.graphSubmodule : Set (E × F)) = graph A := rfl

/-- A set-valued operator is a linear relation iff its graph is a `Submodule ℝ (E × F)`. -/
theorem isLinearRelation_iff_exists_submodule {A : E → Set F} :
    IsLinearRelation A ↔ ∃ S : Submodule ℝ (E × F), (S : Set (E × F)) = graph A :=
  ⟨fun hA ↦ ⟨hA.graphSubmodule, rfl⟩, fun ⟨S, hS⟩ ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hS]; exact S.zero_mem
    · intro p hp q hq; rw [← hS] at hp hq ⊢; exact S.add_mem hp hq
    · intro c p hp; rw [← hS] at hp ⊢; exact S.smul_mem c hp⟩

/-- The effective domain $\mathrm{dom}(A)$ of a linear relation as a `Submodule ℝ E`. -/
def IsLinearRelation.effectiveDomainSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    Submodule ℝ E where
  carrier := effectiveDomain A
  zero_mem' := ⟨0, hA.zero_mem_zero⟩
  add_mem' := fun {_ _} ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, hA.add_mem hu hv⟩
  smul_mem' := fun c {_} ⟨u, hu⟩ ↦ ⟨c • u, hA.smul_mem c hu⟩
@[simp, grind =] theorem IsLinearRelation.mem_effectiveDomainSubmodule_iff {A : E → Set F}
    (hA : IsLinearRelation A) {x : E} :
    x ∈ hA.effectiveDomainSubmodule ↔ x ∈ effectiveDomain A := Iff.rfl
@[simp] theorem IsLinearRelation.coe_effectiveDomainSubmodule {A : E → Set F}
    (hA : IsLinearRelation A) : (hA.effectiveDomainSubmodule : Set E) = effectiveDomain A := rfl

/-- The range $\mathrm{ran}(A)$ of a linear relation as a `Submodule ℝ F`. -/
def IsLinearRelation.operatorRangeSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    Submodule ℝ F where
  carrier := operatorRange A
  zero_mem' := ⟨0, hA.zero_mem_zero⟩
  add_mem' := fun {_ _} ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, hA.add_mem hx hy⟩
  smul_mem' := fun c {_} ⟨x, hx⟩ ↦ ⟨c • x, hA.smul_mem c hx⟩
@[simp, grind =] theorem IsLinearRelation.mem_operatorRangeSubmodule_iff {A : E → Set F}
    (hA : IsLinearRelation A) {u : F} :
    u ∈ hA.operatorRangeSubmodule ↔ u ∈ operatorRange A := Iff.rfl
@[simp] theorem IsLinearRelation.coe_operatorRangeSubmodule {A : E → Set F}
    (hA : IsLinearRelation A) : (hA.operatorRangeSubmodule : Set F) = operatorRange A := rfl

/-- The kernel $\mathrm{zer}(A) = A^{-1}(0)$ of a linear relation as a `Submodule ℝ E`. -/
def IsLinearRelation.zeroSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    Submodule ℝ E where
  carrier := zeroSet A
  zero_mem' := hA.zero_mem_zero
  add_mem' := fun {_ _} hx hy ↦ by simpa using hA.add_mem hx hy
  smul_mem' := fun c {_} hx ↦ by simpa using hA.smul_mem c hx
@[simp, grind =] theorem IsLinearRelation.mem_zeroSubmodule_iff {A : E → Set F}
    (hA : IsLinearRelation A) {x : E} : x ∈ hA.zeroSubmodule ↔ (0 : F) ∈ A x := Iff.rfl
@[simp] theorem IsLinearRelation.coe_zeroSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    (hA.zeroSubmodule : Set E) = zeroSet A := rfl

/-- The multivalued part $A(0)$ of a linear relation as a `Submodule ℝ F`. -/
def IsLinearRelation.applyZeroSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    Submodule ℝ F where
  carrier := A 0
  zero_mem' := hA.zero_mem_zero
  add_mem' := fun {_ _} hu hv ↦ by simpa using hA.add_mem hu hv
  smul_mem' := fun c {_} hu ↦ by simpa using hA.smul_mem c hu
@[simp, grind =] theorem IsLinearRelation.mem_applyZeroSubmodule_iff {A : E → Set F}
    (hA : IsLinearRelation A) {u : F} : u ∈ hA.applyZeroSubmodule ↔ u ∈ A 0 := Iff.rfl
@[simp] theorem IsLinearRelation.coe_applyZeroSubmodule {A : E → Set F} (hA : IsLinearRelation A) :
    (hA.applyZeroSubmodule : Set F) = A 0 := rfl

/-- For a linear relation $A$, $A(x) + A(y) \subseteq A(x + y)$ for all $x, y \in E$. -/
theorem IsLinearRelation.add_subset {A : E → Set F} (hA : IsLinearRelation A) (x y : E) :
    A x + A y ⊆ A (x + y) := by rintro _ ⟨u, hu, v, hv, rfl⟩; exact hA.add_mem hu hv

/-- For a linear relation $A$ and $x \in \mathrm{dom}(A)$, $A(x) + A(y) = A(x + y)$ for every
$y \in E$. -/
theorem IsLinearRelation.add_eq_of_mem_effectiveDomain {A : E → Set F} (hA : IsLinearRelation A)
    {x : E} (hx : x ∈ effectiveDomain A) (y : E) : A x + A y = A (x + y) := by
  refine subset_antisymm (hA.add_subset x y) fun w hw ↦ ?_
  rcases hx with ⟨u, hu⟩
  exact ⟨u, hu, w - u, by simpa using hA.sub_mem hw hu, add_sub_cancel u w⟩

/-- Coset characterization of values of a linear relation: if $u \in A(x)$, then
$w \in A(x) \iff w - u \in A(0)$. -/
theorem IsLinearRelation.mem_iff_sub_mem_zero {A : E → Set F} (hA : IsLinearRelation A)
    {x : E} {u w : F} (hu : u ∈ A x) : w ∈ A x ↔ w - u ∈ A 0 :=
  ⟨fun hw ↦ by simpa using hA.sub_mem hw hu, fun h0 ↦ by simpa using hA.add_mem hu h0⟩

/-- If $u \in A(x)$ for a linear relation $A$, then $A(x) = u + A(0)$. -/
theorem IsLinearRelation.eq_image_add_zero {A : E → Set F} (hA : IsLinearRelation A)
    {x : E} {u : F} (hu : u ∈ A x) : A x = (u + ·) '' A 0 := by
  ext w; rw [hA.mem_iff_sub_mem_zero hu]
  exact ⟨fun h ↦ ⟨w - u, h, add_sub_cancel u w⟩, fun ⟨_, hv, heq⟩ ↦ by simpa [← heq] using hv⟩

/-- A linear relation $A$ is at most single-valued iff $A(0) = \{0\}$. -/
theorem IsLinearRelation.isAtMostSingleValued_iff_apply_zero {A : E → Set F}
    (hA : IsLinearRelation A) : IsAtMostSingleValued A ↔ A 0 = {0} := by
  constructor
  · intro h; ext u; simp only [Set.mem_singleton_iff]
    exact ⟨fun hu ↦ h 0 hu hA.zero_mem_zero, fun hu ↦ hu ▸ hA.zero_mem_zero⟩
  · intro h x u hu v hv
    have hsub : u - v ∈ A 0 := by simpa using hA.sub_mem hu hv
    rw [h, Set.mem_singleton_iff] at hsub; exact sub_eq_zero.mp hsub

/-- A linear relation $A$ is at most single-valued iff $A(0)$ is a singleton. -/
theorem IsLinearRelation.isAtMostSingleValued_iff_exists_singleton {A : E → Set F}
    (hA : IsLinearRelation A) : IsAtMostSingleValued A ↔ ∃ u : F, A 0 = {u} := by
  rw [hA.isAtMostSingleValued_iff_apply_zero]
  refine ⟨fun h ↦ ⟨0, h⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  have h0 : (0 : F) ∈ ({u} : Set F) := hu ▸ hA.zero_mem_zero
  rw [Set.mem_singleton_iff] at h0; simpa [h0] using hu

/-- Relational inversion preserves `IsLinearRelation`. -/
theorem IsLinearRelation.opInv {A : E → Set F} (hA : IsLinearRelation A) :
    IsLinearRelation (opInv A) :=
  isLinearRelation_iff_mem.mpr ⟨hA.zero_mem_zero, fun _ _ _ _ hu hv ↦ hA.add_mem hu hv,
    fun c _ _ hu ↦ hA.smul_mem c hu⟩
@[simp, grind =] theorem isLinearRelation_opInv_iff {A : E → Set F} :
    IsLinearRelation (opInv A) ↔ IsLinearRelation A :=
  ⟨fun h ↦ by simpa using h.opInv, IsLinearRelation.opInv⟩

/-- A linear relation $A$ is disjointly injective iff $\mathrm{zer}(A) = \{0\}$. -/
theorem IsLinearRelation.isDisjointlyInjective_iff_zeroSet {A : E → Set F}
    (hA : IsLinearRelation A) : IsDisjointlyInjective A ↔ zeroSet A = {0} :=
  hA.opInv.isAtMostSingleValued_iff_apply_zero

/-- Every `LinearMap` yields a linear relation via `ofFun`. -/
theorem isLinearRelation_ofFun_linearMap (L : E →ₗ[ℝ] F) : IsLinearRelation (ofFun L) :=
  isLinearRelation_iff_mem.mpr
    ⟨by simp, fun _ _ _ _ hu hv ↦ by simp only [mem_ofFun_iff] at hu hv ⊢; rw [hu, hv, map_add],
      fun c _ _ hu ↦ by simp only [mem_ofFun_iff] at hu ⊢; rw [hu, map_smul]⟩

/-- A single-valued operator `ofFun f` is a linear relation iff `f` is linear. -/
theorem isLinearRelation_ofFun_iff {f : E → F} :
    IsLinearRelation (ofFun f) ↔ ∃ L : E →ₗ[ℝ] F, ⇑L = f := by
  refine ⟨fun hf ↦ ⟨{
      toFun := f
      map_add' := fun x y ↦ (hf.add_mem (u := f x) (v := f y) rfl rfl).symm
      map_smul' := fun c x ↦ (hf.smul_mem c (u := f x) rfl).symm }, rfl⟩,
    fun ⟨L, hL⟩ ↦ hL ▸ isLinearRelation_ofFun_linearMap L⟩

theorem isLinearRelation_ofFun_id : IsLinearRelation (ofFun (id : E → E)) :=
  isLinearRelation_ofFun_linearMap LinearMap.id
theorem isLinearRelation_zero : IsLinearRelation (ofFun (0 : E → F)) :=
  isLinearRelation_ofFun_linearMap 0

/-- A full-domain, at-most-single-valued linear relation is the lift `ofFun L` of a `LinearMap`. -/
theorem IsLinearRelation.exists_linearMap_of_univ_of_singleValued {A : E → Set F}
    (hA : IsLinearRelation A) (hdom : effectiveDomain A = Set.univ)
    (hsv : IsAtMostSingleValued A) : ∃ L : E →ₗ[ℝ] F, A = ofFun L := by
  classical
  have hex : ∀ x : E, (A x).Nonempty := fun x ↦ by
    change x ∈ effectiveDomain A; rw [hdom]; exact Set.mem_univ x
  let f : E → F := fun x ↦ (hex x).choose
  have hf_eq : A = ofFun f := by
    funext x; ext u; simp only [mem_ofFun_iff]
    exact ⟨fun hu ↦ hsv x hu (hex x).choose_spec, fun hu ↦ hu ▸ (hex x).choose_spec⟩
  rw [hf_eq] at hA; obtain ⟨L, hL⟩ := isLinearRelation_ofFun_iff.mp hA
  exact ⟨L, by rwa [hL]⟩

/-- Scalar multiplication $c A$ preserves `IsLinearRelation` for every $c \in \mathbb{R}$. -/
theorem IsLinearRelation.opSmul (c : ℝ) {A : E → Set F} (hA : IsLinearRelation A) :
    IsLinearRelation (MonotoneOperator.opSmul c A) := by
  rw [isLinearRelation_iff_mem]
  refine ⟨⟨0, hA.zero_mem_zero, smul_zero c⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hA.add_mem hu hv, smul_add c u v⟩
  · rintro d _ _ ⟨u, hu, rfl⟩
    exact ⟨d • u, hA.smul_mem d hu, smul_comm c d u⟩

/-- Precomposition $x \mapsto A(c x)$ preserves `IsLinearRelation` for every $c \in \mathbb{R}$. -/
theorem IsLinearRelation.compSmulOp (c : ℝ) {A : E → Set F} (hA : IsLinearRelation A) :
    IsLinearRelation (MonotoneOperator.compSmulOp c A) := by
  rw [isLinearRelation_iff_mem]
  refine ⟨by simpa [smul_zero] using hA.zero_mem_zero,
    fun _ _ _ _ hu hv ↦ by rw [mem_compSmulOp_iff, smul_add]; exact hA.add_mem hu hv,
    fun d _ _ hu ↦ by rw [mem_compSmulOp_iff, smul_comm]; exact hA.smul_mem d hu⟩

/-- Pointwise addition $A + B$ preserves `IsLinearRelation`. -/
theorem IsLinearRelation.opAdd {A B : E → Set F} (hA : IsLinearRelation A)
    (hB : IsLinearRelation B) : IsLinearRelation (MonotoneOperator.opAdd A B) := by
  rw [isLinearRelation_iff_mem]
  refine ⟨⟨0, hA.zero_mem_zero, 0, hB.zero_mem_zero, add_zero 0⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, hA.add_mem hu₁ hu₂, v₁ + v₂, hB.add_mem hv₁ hv₂,
      (add_add_add_comm u₁ v₁ u₂ v₂).symm⟩
  · rintro c _ _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨c • u, hA.smul_mem c hu, c • v, hB.smul_mem c hv, (smul_add c u v).symm⟩

/-- Finite pointwise sums preserve `IsLinearRelation`. -/
theorem IsLinearRelation.opSum {s : Finset ι} {A : ι → E → Set F}
    (hA : ∀ i ∈ s, IsLinearRelation (A i)) : IsLinearRelation (MonotoneOperator.opSum s A) := by
  rw [isLinearRelation_iff_mem]
  refine ⟨⟨0, fun i hi ↦ (hA i hi).zero_mem_zero, by simp⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨fun i ↦ u i + v i, fun i hi ↦ (hA i hi).add_mem (hu i hi) (hv i hi),
      Finset.sum_add_distrib⟩
  · rintro c _ _ ⟨u, hu, rfl⟩
    exact ⟨fun i ↦ c • u i, fun i hi ↦ (hA i hi).smul_mem c (hu i hi), (Finset.smul_sum).symm⟩

/-- Finite weighted pointwise sums preserve `IsLinearRelation`. -/
theorem IsLinearRelation.weightedSumOp {s : Finset ι} (w : ι → ℝ) {A : ι → E → Set F}
    (hA : ∀ i ∈ s, IsLinearRelation (A i)) :
    IsLinearRelation (MonotoneOperator.weightedSumOp s w A) := by
  rw [weightedSumOp_eq_opSum_opSmul]
  exact IsLinearRelation.opSum fun i hi ↦ (hA i hi).opSmul (w i)

/-- The set-valued resolvent $J_{\gamma A} = (\mathrm{Id} + \gamma A)^{-1}$ of a linear relation
is a linear relation for every $\gamma \in \mathbb{R}$. -/
theorem IsLinearRelation.setResolvent {A : E → Set E} (hA : IsLinearRelation A) (γ : ℝ) :
    IsLinearRelation (MonotoneOperator.setResolvent A γ) := by
  rw [setResolvent_def]; exact (isLinearRelation_ofFun_id.opAdd (hA.opSmul γ)).opInv

/-- For $\gamma \neq 0$, $J_{\gamma A}$ is a linear relation iff $A$ is a linear relation. -/
theorem isLinearRelation_setResolvent_iff {A : E → Set E} {γ : ℝ} (hγ : γ ≠ 0) :
    IsLinearRelation (setResolvent A γ) ↔ IsLinearRelation A := by
  refine ⟨fun hJ ↦ isLinearRelation_iff_mem.mpr ⟨?_, ?_, ?_⟩, fun hA ↦ hA.setResolvent γ⟩
  · have h0 := hJ.zero_mem_zero; rw [mem_setResolvent_iff_mem hγ] at h0; simpa using h0
  · intro x y u v hu hv
    have hx : x ∈ setResolvent A γ (x + γ • u) :=
      (mem_setResolvent_iff_mem hγ).mpr (by simpa [inv_smul_smul₀ hγ] using hu)
    have hy : y ∈ setResolvent A γ (y + γ • v) :=
      (mem_setResolvent_iff_mem hγ).mpr (by simpa [inv_smul_smul₀ hγ] using hv)
    have hxy := hJ.add_mem hx hy; rw [mem_setResolvent_iff_mem hγ] at hxy
    have heq : x + γ • u + (y + γ • v) - (x + y) = γ • (u + v) := by rw [smul_add]; abel
    rwa [heq, inv_smul_smul₀ hγ] at hxy
  · intro c x u hu
    have hx : x ∈ setResolvent A γ (x + γ • u) :=
      (mem_setResolvent_iff_mem hγ).mpr (by simpa [inv_smul_smul₀ hγ] using hu)
    have hcx := hJ.smul_mem c hx; rw [mem_setResolvent_iff_mem hγ] at hcx
    have heq : c • (x + γ • u) - c • x = γ • (c • u) := by
      rw [smul_add, add_sub_cancel_left, smul_comm]
    rwa [heq, inv_smul_smul₀ hγ] at hcx

end LinearRelation

/-! ### Affine Relations -/

section AffineRelation

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A set-valued operator $A : E \to \mathcal{P}(F)$ is an **affine relation** if its graph
$\mathrm{gra}(A) \subseteq E \times F$ is a nonempty real affine subspace (closed under
$c (p - q) + r$ for all $c \in \mathbb{R}$ and $p, q, r \in \mathrm{gra}(A)$). -/
def IsAffineRelation (A : E → Set F) : Prop :=
  (graph A).Nonempty ∧
    ∀ (c : ℝ), ∀ p ∈ graph A, ∀ q ∈ graph A, ∀ r ∈ graph A, c • (p - q) + r ∈ graph A
theorem isAffineRelation_def (A : E → Set F) :
    IsAffineRelation A ↔ (graph A).Nonempty ∧
      ∀ (c : ℝ), ∀ p ∈ graph A, ∀ q ∈ graph A, ∀ r ∈ graph A, c • (p - q) + r ∈ graph A := Iff.rfl
@[grind =] theorem isAffineRelation_iff {A : E → Set F} :
    IsAffineRelation A ↔ (graph A).Nonempty ∧
      ∀ (c : ℝ), ∀ p ∈ graph A, ∀ q ∈ graph A, ∀ r ∈ graph A, c • (p - q) + r ∈ graph A := Iff.rfl

/-- Componentwise characterization of `IsAffineRelation`. -/
theorem isAffineRelation_iff_mem {A : E → Set F} :
    IsAffineRelation A ↔ (∃ x : E, ∃ u : F, u ∈ A x) ∧
      ∀ (c : ℝ) ⦃x₁ x₂ x₃ : E⦄ ⦃u₁ u₂ u₃ : F⦄, u₁ ∈ A x₁ → u₂ ∈ A x₂ → u₃ ∈ A x₃ →
        c • (u₁ - u₂) + u₃ ∈ A (c • (x₁ - x₂) + x₃) :=
  ⟨fun ⟨⟨⟨x, u⟩, hxu⟩, ha⟩ ↦ ⟨⟨x, u, hxu⟩, fun c x₁ x₂ x₃ u₁ u₂ u₃ h₁ h₂ h₃ ↦
      ha c (x₁, u₁) h₁ (x₂, u₂) h₂ (x₃, u₃) h₃⟩,
    fun ⟨⟨x, u, hxu⟩, ha⟩ ↦ ⟨⟨(x, u), hxu⟩, fun c _ hp _ hq _ hr ↦ ha c hp hq hr⟩⟩

theorem IsAffineRelation.graph_nonempty {A : E → Set F} (hA : IsAffineRelation A) :
    (graph A).Nonempty := hA.1
theorem IsAffineRelation.smul_sub_add_mem {A : E → Set F} (hA : IsAffineRelation A)
    (c : ℝ) {x₁ x₂ x₃ : E} {u₁ u₂ u₃ : F}
    (h₁ : u₁ ∈ A x₁) (h₂ : u₂ ∈ A x₂) (h₃ : u₃ ∈ A x₃) :
    c • (u₁ - u₂) + u₃ ∈ A (c • (x₁ - x₂) + x₃) :=
  hA.2 c (x₁, u₁) h₁ (x₂, u₂) h₂ (x₃, u₃) h₃
theorem IsAffineRelation.line_mem {A : E → Set F} (hA : IsAffineRelation A)
    (c : ℝ) {p q : E × F} (hp : p ∈ graph A) (hq : q ∈ graph A) :
    c • p + (1 - c) • q ∈ graph A := by
  have h := hA.2 c p hp q hq q hq
  rwa [show c • (p - q) + q = c • p + (1 - c) • q by rw [smul_sub, sub_smul, one_smul]; abel] at h

/-- The graph of an affine relation packaged as an `AffineSubspace ℝ (E × F)`. -/
def IsAffineRelation.graphAffineSubspace {A : E → Set F} (hA : IsAffineRelation A) :
    AffineSubspace ℝ (E × F) where
  carrier := graph A
  smul_vsub_vadd_mem' := fun c {p₁ p₂ p₃} h₁ h₂ h₃ ↦ hA.2 c p₁ h₁ p₂ h₂ p₃ h₃
@[simp, grind =] theorem IsAffineRelation.mem_graphAffineSubspace_iff {A : E → Set F}
    (hA : IsAffineRelation A) {p : E × F} : p ∈ hA.graphAffineSubspace ↔ p.2 ∈ A p.1 := Iff.rfl
@[simp] theorem IsAffineRelation.coe_graphAffineSubspace {A : E → Set F}
    (hA : IsAffineRelation A) : (hA.graphAffineSubspace : Set (E × F)) = graph A := rfl

/-- A set-valued operator is an affine relation iff its graph is a nonempty `AffineSubspace`. -/
theorem isAffineRelation_iff_exists_affineSubspace {A : E → Set F} :
    IsAffineRelation A ↔
      ∃ s : AffineSubspace ℝ (E × F), (s : Set (E × F)).Nonempty ∧ (s : Set (E × F)) = graph A :=
  ⟨fun hA ↦ ⟨hA.graphAffineSubspace, hA.1, rfl⟩,
    fun ⟨s, hne, hs⟩ ↦ ⟨hs ▸ hne, fun c p hp q hq r hr ↦ by
      rw [← hs] at hp hq hr ⊢
      exact s.smul_vsub_vadd_mem c hp hq hr⟩⟩

/-- Line-closure characterization of affine relations over $\mathbb{R}$. -/
theorem isAffineRelation_iff_line_closed {A : E → Set F} :
    IsAffineRelation A ↔ (graph A).Nonempty ∧
      ∀ (c : ℝ), ∀ p ∈ graph A, ∀ q ∈ graph A, c • p + (1 - c) • q ∈ graph A := by
  refine ⟨fun hA ↦ ⟨hA.1, fun c _ hp _ hq ↦ hA.line_mem c hp hq⟩, fun ⟨hne, hline⟩ ↦ ⟨hne, ?_⟩⟩
  intro c p hp q hq r hr
  have hmid := hline (2⁻¹) _ (hline c p hp q hq) r hr
  have hfin := hline 2 _ hmid q hq
  have heq : (2 : ℝ) • ((2⁻¹ : ℝ) • (c • p + (1 - c) • q) + (1 - (2⁻¹ : ℝ)) • r) +
      (1 - (2 : ℝ)) • q = c • (p - q) + r := by
    rw [smul_add, smul_smul, smul_smul]; norm_num; rw [smul_sub, sub_smul, one_smul]; abel
  rwa [heq] at hfin

/-- Every linear relation is an affine relation. -/
theorem IsLinearRelation.isAffineRelation {A : E → Set F} (hA : IsLinearRelation A) :
    IsAffineRelation A :=
  ⟨⟨(0, 0), hA.zero_mem_zero⟩, fun c _ hp _ hq _ hr ↦
    hA.add_mem (hA.smul_mem c (hA.sub_mem hp hq)) hr⟩

/-- A relation is linear iff it is affine and $(0, 0) \in \mathrm{gra}(A)$. -/
theorem isLinearRelation_iff_isAffineRelation_and_zero_mem {A : E → Set F} :
    IsLinearRelation A ↔ IsAffineRelation A ∧ (0 : F) ∈ A 0 :=
  ⟨fun hA ↦ ⟨hA.isAffineRelation, hA.zero_mem_zero⟩, fun ⟨hA, h0⟩ ↦
    isLinearRelation_iff_mem.mpr
      ⟨h0, fun _ _ _ _ hu hv ↦ by simpa using hA.smul_sub_add_mem 1 hu h0 hv,
        fun c _ _ hu ↦ by simpa using hA.smul_sub_add_mem c hu h0 h0⟩⟩

/-- Relational inversion preserves `IsAffineRelation`. -/
theorem IsAffineRelation.opInv {A : E → Set F} (hA : IsAffineRelation A) :
    IsAffineRelation (opInv A) := by
  rw [isAffineRelation_iff_mem] at hA ⊢
  rcases hA with ⟨⟨x, u, hxu⟩, haff⟩
  exact ⟨⟨u, x, hxu⟩, fun c _ _ _ _ _ _ h₁ h₂ h₃ ↦ haff c h₁ h₂ h₃⟩
@[simp, grind =] theorem isAffineRelation_opInv_iff {A : E → Set F} :
    IsAffineRelation (opInv A) ↔ IsAffineRelation A :=
  ⟨fun h ↦ by simpa using h.opInv, IsAffineRelation.opInv⟩

/-- Value shifting preserves `IsAffineRelation`. -/
theorem IsAffineRelation.shiftValOp {A : E → Set F} (hA : IsAffineRelation A) (u₀ : F) :
    IsAffineRelation (MonotoneOperator.shiftValOp A u₀) := by
  rw [isAffineRelation_iff_mem] at hA ⊢
  rcases hA with ⟨⟨x, u, hxu⟩, haff⟩
  refine ⟨⟨x, u + u₀, ⟨u, hxu, rfl⟩⟩, fun c _ _ _ w₁ w₂ w₃ h₁ h₂ h₃ ↦ ?_⟩
  rw [mem_shiftValOp_iff_sub] at h₁ h₂ h₃ ⊢
  have h := haff c h₁ h₂ h₃
  rwa [show c • (w₁ - u₀ - (w₂ - u₀)) + (w₃ - u₀) = c • (w₁ - w₂) + w₃ - u₀ by
    rw [sub_sub_sub_cancel_right]; abel] at h
@[simp, grind =] theorem isAffineRelation_shiftValOp_iff {A : E → Set F} (u₀ : F) :
    IsAffineRelation (shiftValOp A u₀) ↔ IsAffineRelation A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shiftValOp u₀⟩
  have h' := h.shiftValOp (-u₀)
  rwa [show shiftValOp (shiftValOp A u₀) (-u₀) = A by
    funext x; ext w; simp] at h'

/-- Argument shifting preserves `IsAffineRelation`. -/
theorem IsAffineRelation.shiftArgOp {A : E → Set F} (hA : IsAffineRelation A) (x₀ : E) :
    IsAffineRelation (MonotoneOperator.shiftArgOp A x₀) := by
  rw [← isAffineRelation_opInv_iff, opInv_shiftArgOp]; exact hA.opInv.shiftValOp (-x₀)
@[simp, grind =] theorem isAffineRelation_shiftArgOp_iff {A : E → Set F} (x₀ : E) :
    IsAffineRelation (shiftArgOp A x₀) ↔ IsAffineRelation A := by
  rw [← isAffineRelation_opInv_iff, opInv_shiftArgOp, isAffineRelation_shiftValOp_iff,
    isAffineRelation_opInv_iff]

/-- Every affine relation containing $(x_0, u_0)$ is a translate of a linear relation. -/
theorem IsAffineRelation.exists_isLinearRelation_of_mem {A : E → Set F}
    (hA : IsAffineRelation A) {x₀ : E} {u₀ : F} (h₀ : u₀ ∈ A x₀) :
    ∃ L : E → Set F, IsLinearRelation L ∧
      A = MonotoneOperator.shiftValOp (MonotoneOperator.shiftArgOp L (-x₀)) u₀ := by
  let L : E → Set F := MonotoneOperator.shiftValOp (MonotoneOperator.shiftArgOp A x₀) (-u₀)
  refine ⟨L, ?_, ?_⟩
  · rw [isLinearRelation_iff_isAffineRelation_and_zero_mem]
    refine ⟨(hA.shiftArgOp x₀).shiftValOp (-u₀), ?_⟩
    change (0 : F) ∈ MonotoneOperator.shiftValOp (MonotoneOperator.shiftArgOp A x₀) (-u₀) 0
    rw [mem_shiftValOp_iff_sub, mem_shiftArgOp_iff, zero_add, zero_sub, neg_neg]
    exact h₀
  · funext x; ext w; simp [L]

/-- An operator is an affine relation iff it is a shift of a linear relation. -/
theorem isAffineRelation_iff_exists_isLinearRelation {A : E → Set F} :
    IsAffineRelation A ↔ ∃ (x₀ : E) (u₀ : F) (L : E → Set F),
      IsLinearRelation L ∧ A = shiftValOp (shiftArgOp L (-x₀)) u₀ :=
  ⟨fun hA ↦ let ⟨⟨x₀, u₀⟩, h₀⟩ := hA.1
      let ⟨L, hL, hEq⟩ := hA.exists_isLinearRelation_of_mem h₀; ⟨x₀, u₀, L, hL, hEq⟩,
    fun ⟨x₀, u₀, _, hL, hEq⟩ ↦ hEq ▸ (hL.isAffineRelation.shiftArgOp (-x₀)).shiftValOp u₀⟩

/-- Every affine map $f : E \to^a F$ yields an affine relation via `ofFun`. -/
theorem isAffineRelation_ofFun_affineMap (f : E →ᵃ[ℝ] F) : IsAffineRelation (ofFun f) := by
  rw [isAffineRelation_iff_exists_isLinearRelation]
  refine ⟨0, f 0, ofFun f.linear, isLinearRelation_ofFun_linearMap f.linear, ?_⟩
  funext x; ext w
  simp only [mem_ofFun_iff, mem_shiftValOp_iff_sub, mem_shiftArgOp_iff, neg_zero, add_zero]
  have hfx : f x = f.linear x + f 0 := by simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  rw [hfx, sub_eq_iff_eq_add]

/-- Every shifted linear map $x \mapsto L x + b$ yields an affine relation via `ofFun`. -/
theorem isAffineRelation_ofFun_shift (L : E →ₗ[ℝ] F) (b : F) :
    IsAffineRelation (ofFun fun x ↦ L x + b) := by
  rw [isAffineRelation_iff_exists_isLinearRelation]
  refine ⟨0, b, ofFun L, isLinearRelation_ofFun_linearMap L, ?_⟩
  funext x; ext w
  simp only [mem_ofFun_iff, mem_shiftValOp_iff_sub, mem_shiftArgOp_iff, neg_zero, add_zero,
    sub_eq_iff_eq_add]

/-- Scalar multiplication $c A$ preserves `IsAffineRelation` for every $c \in \mathbb{R}$. -/
theorem IsAffineRelation.opSmul (c : ℝ) {A : E → Set F} (hA : IsAffineRelation A) :
    IsAffineRelation (MonotoneOperator.opSmul c A) := by
  rw [isAffineRelation_iff_mem] at hA ⊢
  rcases hA with ⟨⟨x, u, hxu⟩, haff⟩
  refine ⟨⟨x, c • u, ⟨u, hxu, rfl⟩⟩, ?_⟩
  rintro d _ _ _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ ⟨u₃, hu₃, rfl⟩
  refine ⟨d • (u₁ - u₂) + u₃, haff d hu₁ hu₂ hu₃, ?_⟩
  dsimp only; rw [smul_add, smul_comm c d, smul_sub]

/-- Precomposition $x \mapsto A(c x)$ preserves `IsAffineRelation` for nonzero
$c \in \mathbb{R}$. -/
theorem IsAffineRelation.compSmulOp {c : ℝ} (hc : c ≠ 0) {A : E → Set F}
    (hA : IsAffineRelation A) : IsAffineRelation (MonotoneOperator.compSmulOp c A) := by
  rw [← isAffineRelation_opInv_iff, opInv_compSmulOp hc]; exact hA.opInv.opSmul c⁻¹

/-- Pointwise addition $A + B$ of affine relations with overlapping domains is affine. -/
theorem IsAffineRelation.opAdd {A B : E → Set F} (hA : IsAffineRelation A)
    (hB : IsAffineRelation B) (hne : (effectiveDomain A ∩ effectiveDomain B).Nonempty) :
    IsAffineRelation (MonotoneOperator.opAdd A B) := by
  rw [isAffineRelation_iff_mem]
  rcases hne with ⟨x₀, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩
  refine ⟨⟨x₀, u₀ + v₀, u₀, hu₀, v₀, hv₀, rfl⟩, ?_⟩
  rintro c _ _ _ _ _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ ⟨u₃, hu₃, v₃, hv₃, rfl⟩
  refine ⟨c • (u₁ - u₂) + u₃, hA.smul_sub_add_mem c hu₁ hu₂ hu₃,
    c • (v₁ - v₂) + v₃, hB.smul_sub_add_mem c hv₁ hv₂ hv₃, ?_⟩
  rw [add_sub_add_comm, smul_add]; abel

/-- Finite weighted pointwise sums of affine relations with a common domain point are affine. -/
theorem IsAffineRelation.weightedSumOp {s : Finset ι} (w : ι → ℝ) {A : ι → E → Set F}
    (hA : ∀ i ∈ s, IsAffineRelation (A i))
    (hne : ∃ x : E, ∀ i ∈ s, x ∈ effectiveDomain (A i)) :
    IsAffineRelation (MonotoneOperator.weightedSumOp s w A) := by
  classical
  rcases hne with ⟨x₀, hx₀⟩
  rw [isAffineRelation_iff_mem]
  refine ⟨⟨x₀, ∑ i ∈ s, w i • (if hi : i ∈ s then (hx₀ i hi).choose else 0),
      fun i ↦ if hi : i ∈ s then (hx₀ i hi).choose else 0,
      fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact (hx₀ i hi).choose_spec, rfl⟩, ?_⟩
  rintro c _ _ _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ ⟨u₃, hu₃, rfl⟩
  refine ⟨fun i ↦ c • (u₁ i - u₂ i) + u₃ i,
    fun i hi ↦ (hA i hi).smul_sub_add_mem c (hu₁ i hi) (hu₂ i hi) (hu₃ i hi), ?_⟩
  calc ∑ i ∈ s, w i • (c • (u₁ i - u₂ i) + u₃ i)
      = ∑ i ∈ s, (c • (w i • u₁ i - w i • u₂ i) + w i • u₃ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [smul_add, smul_comm (w i) c, smul_sub]
    _ = c • (∑ i ∈ s, w i • u₁ i - ∑ i ∈ s, w i • u₂ i) + ∑ i ∈ s, w i • u₃ i := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib]

/-- The set-valued resolvent $J_{\gamma A}$ of an affine relation is affine for every
$\gamma \in \mathbb{R}$. -/
theorem IsAffineRelation.setResolvent {A : E → Set E} (hA : IsAffineRelation A) (γ : ℝ) :
    IsAffineRelation (MonotoneOperator.setResolvent A γ) := by
  rw [setResolvent_def]; rcases hA.1 with ⟨⟨x₀, u₀⟩, h₀⟩
  exact (isLinearRelation_ofFun_id.isAffineRelation.opAdd (hA.opSmul γ)
    ⟨x₀, ⟨x₀, rfl⟩, ⟨γ • u₀, u₀, h₀, rfl⟩⟩).opInv

/-- For $\gamma \neq 0$, $J_{\gamma A}$ is an affine relation iff $A$ is an affine relation. -/
theorem isAffineRelation_setResolvent_iff {A : E → Set E} {γ : ℝ} (hγ : γ ≠ 0) :
    IsAffineRelation (setResolvent A γ) ↔ IsAffineRelation A := by
  refine ⟨fun hJ ↦ ?_, fun hA ↦ hA.setResolvent γ⟩
  rw [isAffineRelation_iff_mem]
  rcases hJ.1 with ⟨⟨y₀, x₀⟩, h₀⟩
  refine ⟨⟨x₀, γ⁻¹ • (y₀ - x₀), (mem_setResolvent_iff_mem hγ).mp h₀⟩,
    fun c x₁ x₂ x₃ u₁ u₂ u₃ h₁ h₂ h₃ ↦ ?_⟩
  have mk (x u : E) (h : u ∈ A x) : x ∈ setResolvent A γ (x + γ • u) :=
    (mem_setResolvent_iff_mem hγ).mpr (by simpa [inv_smul_smul₀ hγ] using h)
  have hmem := hJ.smul_sub_add_mem c (mk x₁ u₁ h₁) (mk x₂ u₂ h₂) (mk x₃ u₃ h₃)
  rw [mem_setResolvent_iff_mem hγ] at hmem
  have heq : c • (x₁ + γ • u₁ - (x₂ + γ • u₂)) + (x₃ + γ • u₃) - (c • (x₁ - x₂) + x₃) =
      γ • (c • (u₁ - u₂) + u₃) := by
    simp only [smul_add, smul_sub, smul_comm c γ]; abel
  rwa [heq, inv_smul_smul₀ hγ] at hmem

end AffineRelation

/-! ### Maximally Monotone Linear Relations, `InMLR`, `InBML`, and `InBMLI` -/

section MaximalMonotoneLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The graph of any maximally monotone operator on a real inner product space is closed in
$H \times H$. -/
theorem IsMaximalMonotone.isClosed_graph {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsClosed (graph A) := by
  have heq : graph A = ⋂ p ∈ graph A, {q : H × H | 0 ≤ ⟪q.1 - p.1, q.2 - p.2⟫_ℝ} := by
    ext q; simp only [mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hq p hp ↦ hA.isSetMonotone hq hp,
      fun h ↦ hA.mem_of_monotone fun y v hv ↦ h (y, v) hv⟩
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_le continuous_const
    ((continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_const))

/-- The class $\mathcal{MLR}(H)$ of maximally monotone linear relations on $H$. -/
def InMLR (A : H → Set H) : Prop := IsMaximalMonotone A ∧ IsLinearRelation A
theorem inMLR_def (A : H → Set H) : InMLR A ↔ IsMaximalMonotone A ∧ IsLinearRelation A := Iff.rfl
@[grind =] theorem inMLR_iff {A : H → Set H} :
    InMLR A ↔ IsMaximalMonotone A ∧ IsLinearRelation A := Iff.rfl
theorem InMLR.isMaximalMonotone {A : H → Set H} (hA : InMLR A) : IsMaximalMonotone A := hA.1
theorem InMLR.isLinearRelation {A : H → Set H} (hA : InMLR A) : IsLinearRelation A := hA.2

/-- Relational inversion preserves $\mathcal{MLR}(H)$. -/
theorem InMLR.opInv {A : H → Set H} (hA : InMLR A) : InMLR (opInv A) := ⟨hA.1.opInv, hA.2.opInv⟩
@[simp, grind =] theorem inMLR_opInv_iff {A : H → Set H} : InMLR (opInv A) ↔ InMLR A :=
  ⟨fun h ↦ by simpa using h.opInv, InMLR.opInv⟩

/-- Positive scalar multiplication preserves $\mathcal{MLR}(H)$. -/
theorem InMLR.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H} (hA : InMLR A) :
    InMLR (MonotoneOperator.opSmul c A) := ⟨hA.1.opSmul hc, hA.2.opSmul c⟩
theorem inMLR_ofFun_id : InMLR (ofFun (id : H → H)) :=
  ⟨isMaximalMonotone_ofFun_id, isLinearRelation_ofFun_id⟩
theorem inMLR_zero : InMLR (ofFun (0 : H → H)) := ⟨isMaximalMonotone_zero, isLinearRelation_zero⟩

/-- For any monotone linear relation $A$, $A(0) \subseteq \mathrm{dom}(A)^\perp$. -/
theorem IsSetMonotone.applyZeroSubmodule_le_orthogonal {A : H → Set H}
    (hm : IsSetMonotone A) (hlin : IsLinearRelation A) :
    hlin.applyZeroSubmodule ≤ hlin.effectiveDomainSubmoduleᗮ := by
  intro u hu y ⟨w, hw⟩
  by_contra hne
  have hpos (t : ℝ) : 0 ≤ ⟪y, w⟫_ℝ - t * ⟪y, u⟫_ℝ := by
    simpa [sub_zero, inner_sub_right, real_inner_smul_right] using
      hm hw (hlin.smul_mem t (x := 0) hu)
  have ht0 := hpos ((⟪y, w⟫_ℝ + 1) / ⟪y, u⟫_ℝ)
  rw [div_mul_cancel₀ _ hne] at ht0; linarith

/-- For a maximally monotone linear relation $A \in \mathcal{MLR}(H)$,
$A(0) = \mathrm{dom}(A)^\perp$. -/
theorem InMLR.applyZeroSubmodule_eq_orthogonal {A : H → Set H} (hA : InMLR A) :
    hA.isLinearRelation.applyZeroSubmodule = hA.isLinearRelation.effectiveDomainSubmoduleᗮ := by
  refine le_antisymm (hA.1.isSetMonotone.applyZeroSubmodule_le_orthogonal hA.2) fun u hu ↦ ?_
  refine hA.1.mem_of_monotone fun y v hv ↦ ?_
  have hyu : ⟪y, u⟫_ℝ = 0 := hu y ⟨v, hv⟩
  have hmono : 0 ≤ ⟪y, v⟫_ℝ := by simpa using hA.1.isSetMonotone hv hA.2.zero_mem_zero
  rw [zero_sub, inner_neg_left, inner_sub_right, hyu, zero_sub, neg_neg]; exact hmono

/-- Dual orthogonality: for $A \in \mathcal{MLR}(H)$,
$\mathrm{zer}(A) = \mathrm{ran}(A)^\perp$. -/
theorem InMLR.zeroSubmodule_eq_orthogonal {A : H → Set H} (hA : InMLR A) :
    hA.isLinearRelation.zeroSubmodule = hA.isLinearRelation.operatorRangeSubmoduleᗮ :=
  hA.opInv.applyZeroSubmodule_eq_orthogonal

/-- A maximally monotone operator is an affine relation iff it is a shift of a maximally monotone
linear relation. -/
theorem isMaximalMonotone_and_isAffineRelation_iff_exists_inMLR {A : H → Set H} :
    (IsMaximalMonotone A ∧ IsAffineRelation A) ↔
      ∃ (x₀ u₀ : H) (L : H → Set H), InMLR L ∧ A = shiftValOp (shiftArgOp L (-x₀)) u₀ := by
  constructor
  · rintro ⟨hmax, haff⟩
    obtain ⟨x₀, u₀, L, hL, hEq⟩ := isAffineRelation_iff_exists_isLinearRelation.mp haff
    have heq : L = shiftValOp (shiftArgOp A x₀) (-u₀) := by
      rw [hEq]; funext x; ext w; simp
    exact ⟨x₀, u₀, L, ⟨heq ▸ (hmax.shiftArgOp x₀).shiftValOp (-u₀), hL⟩, hEq⟩
  · rintro ⟨x₀, u₀, _, ⟨hmax, hlin⟩, rfl⟩
    exact ⟨(hmax.shiftArgOp (-x₀)).shiftValOp u₀,
      (hlin.isAffineRelation.shiftArgOp (-x₀)).shiftValOp u₀⟩

/-- On a real Hilbert space, a maximally monotone operator $A$ is a linear relation iff its
resolvent $J_{\gamma A}$ ($\gamma > 0$) is a bounded linear operator. -/
theorem IsMaximalMonotone.isLinearRelation_iff_exists_continuousLinearMap_resolvent
    [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsLinearRelation A ↔ ∃ R : H →L[ℝ] H, ⇑R = resolvent A γ := by
  rw [← isLinearRelation_setResolvent_iff hγ.ne', hA.setResolvent_eq_ofFun_resolvent hγ,
    isLinearRelation_ofFun_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ⟨R.toLinearMap, hR⟩⟩
  have hcont : Continuous L := by
    rw [hL]
    exact (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous
  exact ⟨⟨L, hcont⟩, hL⟩

/-- The resolvent $J_{\gamma A}$ ($\gamma > 0$) of $A \in \mathcal{MLR}(H)$ on a Hilbert space is
a bounded linear operator. -/
theorem InMLR.exists_continuousLinearMap_resolvent [CompleteSpace H] {A : H → Set H}
    (hA : InMLR A) {γ : ℝ} (hγ : 0 < γ) : ∃ R : H →L[ℝ] H, ⇑R = resolvent A γ :=
  (hA.1.isLinearRelation_iff_exists_continuousLinearMap_resolvent hγ).mp hA.2

/-- On a real Hilbert space, a maximally monotone operator $A$ is an affine relation iff its
resolvent $J_{\gamma A}$ ($\gamma > 0$) is a continuous affine map $x \mapsto R x + b$. -/
theorem IsMaximalMonotone.isAffineRelation_iff_exists_continuous_affine_resolvent
    [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsAffineRelation A ↔ ∃ (R : H →L[ℝ] H) (b : H), ∀ x : H, resolvent A γ x = R x + b := by
  rw [← isAffineRelation_setResolvent_iff hγ.ne', hA.setResolvent_eq_ofFun_resolvent hγ]
  constructor
  · intro haff
    set b := resolvent A γ 0
    obtain ⟨L, hL, hEq⟩ := haff.exists_isLinearRelation_of_mem (x₀ := 0) (u₀ := b) rfl
    have hL_ofFun : L = ofFun (fun x ↦ resolvent A γ x - b) := by
      funext x; ext w
      have hx := Set.ext_iff.mp (congrFun hEq x) (w + b)
      simp only [mem_ofFun_iff, mem_shiftValOp_iff_sub, mem_shiftArgOp_iff, neg_zero, add_zero,
        add_sub_cancel_right] at hx
      rw [← hx, mem_ofFun_iff, eq_sub_iff_add_eq]
    rw [hL_ofFun] at hL; obtain ⟨M, hM⟩ := isLinearRelation_ofFun_iff.mp hL
    have hcont : Continuous M := by
      rw [hM]
      exact (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous.sub continuous_const
    exact ⟨⟨M, hcont⟩, b, fun x ↦ by
      have hx : M x = resolvent A γ x - b := congrFun hM x
      exact sub_eq_iff_eq_add.mp hx.symm⟩
  · rintro ⟨R, b, hRb⟩
    have heq : ofFun (resolvent A γ) = ofFun (fun x ↦ R.toLinearMap x + b) := by
      funext x; simp [ofFun_def, hRb x]
    rw [heq]; exact isAffineRelation_ofFun_shift R.toLinearMap b

/-- The class $\mathcal{BML}(H)$ of full-domain, single-valued maximally monotone linear
operators on $H$. -/
def InBML (A : H → Set H) : Prop :=
  InMLR A ∧ effectiveDomain A = Set.univ ∧ IsAtMostSingleValued A
theorem inBML_def (A : H → Set H) :
    InBML A ↔ InMLR A ∧ effectiveDomain A = Set.univ ∧ IsAtMostSingleValued A := Iff.rfl
@[grind =] theorem inBML_iff {A : H → Set H} :
    InBML A ↔ InMLR A ∧ effectiveDomain A = Set.univ ∧ IsAtMostSingleValued A := Iff.rfl
theorem InBML.inMLR {A : H → Set H} (hA : InBML A) : InMLR A := hA.1
theorem InBML.isMaximalMonotone {A : H → Set H} (hA : InBML A) : IsMaximalMonotone A := hA.1.1
theorem InBML.isLinearRelation {A : H → Set H} (hA : InBML A) : IsLinearRelation A := hA.1.2
theorem InBML.effectiveDomain_eq_univ {A : H → Set H} (hA : InBML A) :
    effectiveDomain A = Set.univ := hA.2.1
theorem InBML.isAtMostSingleValued {A : H → Set H} (hA : InBML A) :
    IsAtMostSingleValued A := hA.2.2

/-- Every monotone continuous linear operator $T : H \to_L H$ belongs to $\mathcal{BML}(H)$. -/
theorem inBML_of_continuousLinearMap {T : H →L[ℝ] H} (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    InBML (ofFun T) :=
  ⟨⟨isMaximalMonotone_ofFun_continuousLinearMap hT,
      isLinearRelation_ofFun_linearMap T.toLinearMap⟩,
    effectiveDomain_ofFun T, isAtMostSingleValued_ofFun T⟩

/-- Characterization of $\mathcal{BML}(H)$ on a real Hilbert space via the **Closed Graph
Theorem**: $A \in \mathcal{BML}(H)$ iff $A = \mathrm{ofFun}(T)$ for a monotone bounded linear
operator $T : H \to_L H$. -/
theorem inBML_iff_exists_continuousLinearMap [CompleteSpace H] {A : H → Set H} :
    InBML A ↔ ∃ T : H →L[ℝ] H, (∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) ∧ A = ofFun T := by
  refine ⟨fun hA ↦ ?_, fun ⟨T, hT, hEq⟩ ↦ hEq ▸ inBML_of_continuousLinearMap hT⟩
  obtain ⟨L, hL⟩ := hA.isLinearRelation.exists_linearMap_of_univ_of_singleValued
    hA.effectiveDomain_eq_univ hA.isAtMostSingleValued
  have hclosed : IsClosed (L.graph : Set (H × H)) := by
    have hgr : (L.graph : Set (H × H)) = graph A := by
      ext ⟨x, u⟩; simp [hL, LinearMap.mem_graph_iff]
    rw [hgr]; exact hA.isMaximalMonotone.isClosed_graph
  let T : H →L[ℝ] H := ⟨L, L.continuous_of_isClosed_graph hclosed⟩
  refine ⟨T, fun x ↦ ?_, hL⟩
  simpa [T, hL] using hA.isMaximalMonotone.isSetMonotone (x := x) (y := 0) (u := L x) (v := 0)
    (by simp [hL]) (by simp [hL])

/-- Positive scalar multiplication preserves $\mathcal{BML}(H)$. -/
theorem InBML.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H} (hA : InBML A) :
    InBML (MonotoneOperator.opSmul c A) :=
  ⟨hA.1.opSmul hc, by rw [effectiveDomain_opSmul]; exact hA.2.1,
    (isAtMostSingleValued_opSmul_iff hc.ne').mpr hA.2.2⟩
theorem inBML_ofFun_id : InBML (ofFun (id : H → H)) :=
  ⟨inMLR_ofFun_id, effectiveDomain_ofFun id, isAtMostSingleValued_ofFun id⟩
theorem inBML_zero : InBML (ofFun (0 : H → H)) :=
  ⟨inMLR_zero, effectiveDomain_ofFun 0, isAtMostSingleValued_ofFun 0⟩

/-- The class $\mathcal{BMLI}(H)$ of invertible bounded monotone linear operators on $H$. -/
def InBMLI (A : H → Set H) : Prop :=
  InBML A ∧ operatorRange A = Set.univ ∧ IsDisjointlyInjective A
theorem inBMLI_def (A : H → Set H) :
    InBMLI A ↔ InBML A ∧ operatorRange A = Set.univ ∧ IsDisjointlyInjective A := Iff.rfl
@[grind =] theorem inBMLI_iff {A : H → Set H} :
    InBMLI A ↔ InBML A ∧ operatorRange A = Set.univ ∧ IsDisjointlyInjective A := Iff.rfl
theorem InBMLI.inBML {A : H → Set H} (hA : InBMLI A) : InBML A := hA.1
theorem InBMLI.inMLR {A : H → Set H} (hA : InBMLI A) : InMLR A := hA.1.1
theorem InBMLI.operatorRange_eq_univ {A : H → Set H} (hA : InBMLI A) :
    operatorRange A = Set.univ := hA.2.1
theorem InBMLI.isDisjointlyInjective {A : H → Set H} (hA : InBMLI A) :
    IsDisjointlyInjective A := hA.2.2

/-- $A \in \mathcal{BMLI}(H)$ iff both $A$ and $A^{-1}$ belong to $\mathcal{BML}(H)$. -/
theorem inBMLI_iff_inBML_and_opInv {A : H → Set H} : InBMLI A ↔ InBML A ∧ InBML (opInv A) :=
  ⟨fun ⟨hB, hran, hinj⟩ ↦ ⟨hB, hB.1.opInv, hran, hinj⟩, fun ⟨hB, _, hdom, hsv⟩ ↦ ⟨hB, hdom, hsv⟩⟩

/-- Relational inversion preserves $\mathcal{BMLI}(H)$. -/
theorem InBMLI.opInv {A : H → Set H} (hA : InBMLI A) : InBMLI (opInv A) :=
  inBMLI_iff_inBML_and_opInv.mpr ⟨(inBMLI_iff_inBML_and_opInv.mp hA).2,
    by simpa using (inBMLI_iff_inBML_and_opInv.mp hA).1⟩
@[simp, grind =] theorem inBMLI_opInv_iff {A : H → Set H} : InBMLI (opInv A) ↔ InBMLI A :=
  ⟨fun h ↦ by simpa using h.opInv, InBMLI.opInv⟩

/-- Positive scalar multiplication preserves $\mathcal{BMLI}(H)$. -/
theorem InBMLI.opSmul {c : ℝ} (hc : 0 < c) {A : H → Set H} (hA : InBMLI A) :
    InBMLI (MonotoneOperator.opSmul c A) := by
  refine ⟨hA.1.opSmul hc, ?_, (isDisjointlyInjective_opSmul_iff hc.ne').mpr hA.2.2⟩
  ext y; simp only [Set.mem_univ, iff_true]; rw [operatorRange_opSmul]
  exact ⟨c⁻¹ • y, by rw [hA.2.1]; exact Set.mem_univ _, smul_inv_smul₀ hc.ne' y⟩

/-- Every monotone continuous linear equivalence $T : H \simeq_L H$ belongs to
$\mathcal{BMLI}(H)$. -/
theorem inBMLI_of_continuousLinearEquiv {T : H ≃L[ℝ] H} (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    InBMLI (ofFun T) :=
  ⟨inBML_of_continuousLinearMap (T := T.toContinuousLinearMap) hT,
    by rw [operatorRange_ofFun, T.surjective.range_eq],
    isDisjointlyInjective_iff.mpr fun _ _ _ hx hy ↦ T.injective (hx.symm.trans hy)⟩

/-- Characterization of $\mathcal{BMLI}(H)$ on a real Hilbert space via the **Bounded Inverse
Theorem**: $A \in \mathcal{BMLI}(H)$ iff $A = \mathrm{ofFun}(T)$ for a monotone continuous linear
equivalence $T : H \simeq_L H$. -/
theorem inBMLI_iff_exists_continuousLinearEquiv [CompleteSpace H] {A : H → Set H} :
    InBMLI A ↔ ∃ T : H ≃L[ℝ] H, (∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) ∧ A = ofFun T := by
  refine ⟨fun hA ↦ ?_, fun ⟨T, hT, hEq⟩ ↦ hEq ▸ inBMLI_of_continuousLinearEquiv hT⟩
  obtain ⟨T, hT, hEq⟩ := inBML_iff_exists_continuousLinearMap.mp hA.inBML
  have hinj : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hdisj := hA.isDisjointlyInjective
    rw [isDisjointlyInjective_iff, hEq] at hdisj
    exact hdisj (x := x) (y := 0) (u := 0) (by simpa using hx.symm) (by simp)
  have hsurj : T.range = ⊤ := by
    ext y; simp only [Submodule.mem_top, iff_true]
    have hy : y ∈ operatorRange A := hA.operatorRange_eq_univ ▸ Set.mem_univ y
    rw [hEq, operatorRange_ofFun] at hy
    exact hy
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective T hinj hsurj
  exact ⟨e, fun x ↦ by simpa [e, ContinuousLinearEquiv.coeFn_ofBijective] using hT x,
    by simpa [e, ContinuousLinearEquiv.coeFn_ofBijective] using hEq⟩

theorem inBMLI_ofFun_id : InBMLI (ofFun (id : H → H)) :=
  inBMLI_of_continuousLinearEquiv
    (T := ContinuousLinearEquiv.refl ℝ H) fun _ ↦ real_inner_self_nonneg

end MaximalMonotoneLinear

/-! ### Finite-Dimensional Characterization of `ML(n)` inside `MLR(n)` -/

section FiniteDimMLR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Characterization of single-valued monotone linear operators in finite dimensions**: for
$A \in \mathcal{MLR}(H)$ on a finite-dimensional real inner product space $H$, the following are
equivalent:
1. $A \in \mathcal{BML}(H)$;
2. $A$ is at most single-valued;
3. $A(0)$ is a singleton;
4. $A(0) = \{0\}$;
5. $\mathrm{dom}(A) = H$. -/
theorem InMLR.tfae_inBML {A : H → Set H} (hA : InMLR A) :
    List.TFAE [InBML A, IsAtMostSingleValued A, ∃ u : H, A 0 = {u}, A 0 = {0},
      effectiveDomain A = Set.univ] := by
  tfae_have 1 → 2 := InBML.isAtMostSingleValued
  tfae_have 2 ↔ 3 := hA.isLinearRelation.isAtMostSingleValued_iff_exists_singleton
  tfae_have 2 ↔ 4 := hA.isLinearRelation.isAtMostSingleValued_iff_apply_zero
  tfae_have 4 ↔ 5 := by
    have hbot : hA.isLinearRelation.applyZeroSubmodule = ⊥ ↔ A 0 = {0} :=
      ⟨fun h ↦ by ext u; simp [← hA.isLinearRelation.mem_applyZeroSubmodule_iff, h],
        fun h ↦ by ext u; simp [hA.isLinearRelation.mem_applyZeroSubmodule_iff, h]⟩
    have htop : hA.isLinearRelation.effectiveDomainSubmodule = ⊤ ↔
        effectiveDomain A = Set.univ :=
      ⟨fun h ↦ by ext x; simp [← hA.isLinearRelation.mem_effectiveDomainSubmodule_iff, h],
        fun h ↦ by ext x; simp [hA.isLinearRelation.mem_effectiveDomainSubmodule_iff, h]⟩
    rw [← hbot, ← htop, hA.applyZeroSubmodule_eq_orthogonal]
    exact Submodule.orthogonal_eq_bot_iff
  tfae_have 5 → 1 := fun hdom ↦ ⟨hA, hdom,
    hA.isLinearRelation.isAtMostSingleValued_iff_apply_zero.mpr (tfae_4_iff_5.mpr hdom)⟩
  tfae_finish

/-- Dual characterization for $A^{-1} \in \mathcal{BML}(H)$ on a finite-dimensional real inner
product space $H$. -/
theorem InMLR.tfae_inBML_opInv {A : H → Set H} (hA : InMLR A) :
    List.TFAE [InBML (MonotoneOperator.opInv A), IsDisjointlyInjective A,
      ∃ x : H, zeroSet A = {x}, zeroSet A = {0}, operatorRange A = Set.univ] :=
  hA.opInv.tfae_inBML

/-- For $A \in \mathcal{BML}(H)$ on a finite-dimensional real inner product space $H$,
invertibility is equivalent to injectivity, trivial kernel, and surjectivity. -/
theorem InBML.tfae_inBMLI {A : H → Set H} (hA : InBML A) :
    List.TFAE [InBMLI A, IsDisjointlyInjective A, zeroSet A = {0}, operatorRange A = Set.univ] := by
  have h := hA.inMLR.tfae_inBML_opInv
  tfae_have 1 → 2 := InBMLI.isDisjointlyInjective
  tfae_have 2 ↔ 3 := h.out 2 4
  tfae_have 3 ↔ 4 := h.out 4 5
  tfae_have 4 → 1 := fun hran ↦ ⟨hA, hran, (h.out 2 5).mpr hran⟩
  tfae_finish

end FiniteDimMLR

/-! ### Symmetric Part, Paramonotonicity, and Rectangularity -/

section ParamonotoneRectangular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Without finite dimensionality: every rectangular monotone linear operator $T : H \to_\ell H$ is
paramonotone. -/
theorem isParamonotone_of_isRectangular_ofFun_linearMap {T : H →ₗ[ℝ] H}
    (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (hrec : IsRectangular (ofFun T)) :
    IsParamonotone (ofFun T) := by
  have hm : IsSetMonotone (ofFun T) := fun x y u v hu hv ↦ by
    rw [mem_ofFun_iff] at hu hv; subst hu hv; rw [← map_sub]; exact hT (x - y)
  refine ⟨hm, fun x y u v hu hv h0 ↦ ?_⟩
  rw [mem_ofFun_iff] at hu hv; subst hu hv
  suffices hTz : T (x - y) = 0 by
    have heq : T x = T y := sub_eq_zero.mp (by rwa [map_sub] at hTz)
    exact ⟨by simp [heq], by simp [heq]⟩
  set z := x - y
  have hz : ⟪z, T z⟫_ℝ = 0 := by rwa [map_sub]
  obtain ⟨M, hM⟩ := hrec (x := T z) ⟨T (T z), rfl⟩ (u := 0) ⟨0, by simp⟩
  have hbound (t : ℝ) : M ≤ -t * ‖T z‖ ^ 2 := by
    have h := hM (y := t • z) (v := T (t • z)) rfl
    rw [map_smul, zero_sub, inner_neg_right, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero, sub_zero,
      real_inner_self_eq_norm_sq] at h
    linarith
  by_contra hne
  have hpos : 0 < ‖T z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h := hbound ((1 - M) / ‖T z‖ ^ 2)
  have hmul : -((1 - M) / ‖T z‖ ^ 2) * ‖T z‖ ^ 2 = M - 1 := by
    rw [neg_mul, div_mul_cancel₀ _ hpos.ne']; ring
  linarith

section FiniteDimSymPart

variable [FiniteDimensional ℝ H]

/-- The symmetric part $T_+ = \frac{1}{2}(T + T^*)$ of a linear operator $T : H \to_\ell H$ on a
finite-dimensional real inner product space $H$. -/
noncomputable def symPart (T : H →ₗ[ℝ] H) : H →ₗ[ℝ] H :=
  (2⁻¹ : ℝ) • (T + LinearMap.adjoint T)
theorem symPart_def (T : H →ₗ[ℝ] H) :
    symPart T = (2⁻¹ : ℝ) • (T + LinearMap.adjoint T) := rfl
@[simp, grind =] theorem symPart_apply (T : H →ₗ[ℝ] H) (x : H) :
    symPart T x = (2⁻¹ : ℝ) • (T x + LinearMap.adjoint T x) := rfl

@[simp] theorem adjoint_symPart (T : H →ₗ[ℝ] H) : LinearMap.adjoint (symPart T) = symPart T := by
  ext x; simp only [symPart_def, map_smul, map_add, LinearMap.adjoint_adjoint,
    add_comm (LinearMap.adjoint T)]

/-- Symmetry of the inner product with `symPart T`. -/
theorem inner_symPart_comm (T : H →ₗ[ℝ] H) (x y : H) :
    ⟪x, symPart T y⟫_ℝ = ⟪symPart T x, y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, adjoint_symPart]

/-- Quadratic form identity: $\langle x, T_+ x \rangle = \langle x, T x \rangle$. -/
theorem inner_symPart_self (T : H →ₗ[ℝ] H) (x : H) :
    ⟪x, symPart T x⟫_ℝ = ⟪x, T x⟫_ℝ := by
  rw [symPart_apply, real_inner_smul_right, inner_add_right, LinearMap.adjoint_inner_right,
    real_inner_comm (T x) x]
  ring

/-- For a monotone linear operator $T : H \to_\ell H$,
$\langle x, T x \rangle = 0 \iff T_+ x = 0$. -/
theorem inner_eq_zero_iff_symPart_eq_zero {T : H →ₗ[ℝ] H}
    (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (x : H) : ⟪x, T x⟫_ℝ = 0 ↔ symPart T x = 0 := by
  constructor
  · intro hx
    set w := symPart T x
    have hquad (t : ℝ) : 0 ≤ 2 * t * ⟪w, w⟫_ℝ + t ^ 2 * ⟪w, symPart T w⟫_ℝ := by
      have h0 : 0 ≤ ⟪x + t • w, symPart T (x + t • w)⟫_ℝ := by
        rw [inner_symPart_self]; exact hT (x + t • w)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_symPart_self,
        hx, zero_add, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, inner_symPart_comm T x w, real_inner_comm (symPart T x) w] at h0
      change 0 ≤ t * ⟪w, w⟫_ℝ + (t * ⟪w, w⟫_ℝ + t * (t * ⟪w, symPart T w⟫_ℝ)) at h0; linarith
    have hc : 0 ≤ ⟪w, symPart T w⟫_ℝ := by rw [inner_symPart_self]; exact hT w
    set c := ⟪w, symPart T w⟫_ℝ; set b := ⟪w, w⟫_ℝ
    have hden : (0 : ℝ) < c + 1 := by linarith
    have hmul : 0 ≤ (c + 1) ^ 2 * (2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c) :=
      mul_nonneg (sq_nonneg _) (hquad (-b / (c + 1)))
    have halg : (c + 1) ^ 2 * (2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c) =
        -(b ^ 2 * (c + 2)) := by field_simp [hden.ne']; ring
    rw [halg] at hmul
    exact inner_self_eq_zero (𝕜 := ℝ).mp (by nlinarith)
  · intro hx; rw [← inner_symPart_self, hx, inner_zero_right]

/-- Always $\ker T \subseteq \ker T_+$ for monotone linear $T$. -/
theorem ker_le_ker_symPart {T : H →ₗ[ℝ] H} (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    LinearMap.ker T ≤ LinearMap.ker (symPart T) := fun x hx ↦
  (inner_eq_zero_iff_symPart_eq_zero hT x).mp (by rw [LinearMap.mem_ker.mp hx, inner_zero_right])

/-- Always $\ker T^* \subseteq \ker T_+$ for monotone linear $T$. -/
theorem ker_adjoint_le_ker_symPart {T : H →ₗ[ℝ] H} (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    LinearMap.ker (LinearMap.adjoint T) ≤ LinearMap.ker (symPart T) := fun x hx ↦
  (inner_eq_zero_iff_symPart_eq_zero hT x).mp (by
    rw [← LinearMap.adjoint_inner_left, LinearMap.mem_ker.mp hx, inner_zero_left])

private lemma ker_adjoint_eq_ker_symPart {T : H →ₗ[ℝ] H} (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ)
    (hker : LinearMap.ker T = LinearMap.ker (symPart T)) :
    LinearMap.ker (LinearMap.adjoint T) = LinearMap.ker (symPart T) := by
  refine le_antisymm (ker_adjoint_le_ker_symPart hT) fun x hx ↦ ?_
  have hTx : T x = 0 := LinearMap.mem_ker.mp (hker ▸ hx)
  have h2 : symPart T x = (2⁻¹ : ℝ) • (T x + LinearMap.adjoint T x) := rfl
  rw [LinearMap.mem_ker.mp hx, hTx, zero_add] at h2
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp h2.symm).resolve_left (by norm_num))

/-- For monotone linear $T$, `ofFun T` is paramonotone iff $\ker T = \ker T_+$. -/
theorem isParamonotone_ofFun_linearMap_iff_ker_eq {T : H →ₗ[ℝ] H}
    (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    IsParamonotone (ofFun T) ↔ LinearMap.ker T = LinearMap.ker (symPart T) := by
  have hm : IsSetMonotone (ofFun T) := fun x y u v hu hv ↦ by
    rw [mem_ofFun_iff] at hu hv; subst hu hv; rw [← map_sub]; exact hT (x - y)
  constructor
  · intro hp
    refine le_antisymm (ker_le_ker_symPart hT) fun x hx ↦ ?_
    have h0 : ⟪x - 0, T x - T 0⟫_ℝ = 0 := by
      simpa using (inner_eq_zero_iff_symPart_eq_zero hT x).mpr (LinearMap.mem_ker.mp hx)
    have hmem := (hp.2 (x := x) (y := 0) (u := T x) (v := T 0) rfl rfl h0).1
    exact LinearMap.mem_ker.mpr (by simpa using hmem.symm)
  · intro hker
    refine ⟨hm, fun x y u v hu hv h0 ↦ ?_⟩
    rw [mem_ofFun_iff] at hu hv; subst hu hv; rw [← map_sub] at h0
    have hmem : x - y ∈ LinearMap.ker (symPart T) :=
      (inner_eq_zero_iff_symPart_eq_zero hT (x - y)).mp h0
    rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
    exact ⟨by simp [hmem], by simp [hmem]⟩

private lemma range_eq_orthogonal_ker_adjoint (T : H →ₗ[ℝ] H) :
    LinearMap.range T = (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
  have h1 : (LinearMap.range T)ᗮ = LinearMap.ker (LinearMap.adjoint T) := by
    ext y; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.mem_ker]
    refine ⟨fun h ↦ inner_self_eq_zero (𝕜 := ℝ).mp ?_, fun h x ↦ by
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]⟩
    have hy := h (LinearMap.adjoint T y)
    rwa [← LinearMap.adjoint_inner_right] at hy
  rw [← h1, Submodule.orthogonal_orthogonal]

private lemma exists_pos_coercive_symPart_orthogonal {T : H →ₗ[ℝ] H}
    (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ (LinearMap.ker (symPart T))ᗮ, c * ‖w‖ ^ 2 ≤ ⟪w, symPart T w⟫_ℝ := by
  set W := (LinearMap.ker (symPart T))ᗮ
  by_cases hW : W = ⊥
  · exact ⟨1, one_pos, fun w hw ↦ by rw [hW, Submodule.mem_bot] at hw; simp [hw]⟩
  · have hSne : ({w : H | w ∈ W ∧ ‖w‖ = 1}).Nonempty := by
      have hne : ∃ w ∈ W, w ≠ 0 := by by_contra h; push Not at h; exact hW (W.eq_bot_iff.mpr h)
      rcases hne with ⟨w, hw, hw0⟩
      exact ⟨‖w‖⁻¹ • w, W.smul_mem ‖w‖⁻¹ hw, by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
    have hScomp : IsCompact {w : H | w ∈ W ∧ ‖w‖ = 1} := by
      rw [show {w : H | w ∈ W ∧ ‖w‖ = 1} = (W : Set H) ∩ Metric.sphere (0 : H) 1 by ext; simp]
      exact (isCompact_sphere (0 : H) 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
    have hcont : Continuous fun w : H ↦ ⟪w, symPart T w⟫_ℝ :=
      continuous_id.inner (LinearMap.continuous_of_finiteDimensional (symPart T))
    obtain ⟨w₀, ⟨hw₀W, hw₀n⟩, hmin⟩ := hScomp.exists_isMinOn hSne hcont.continuousOn
    have hcpos : 0 < ⟪w₀, symPart T w₀⟫_ℝ := by
      refine lt_of_le_of_ne (by rw [inner_symPart_self]; exact hT w₀) fun h0 ↦ ?_
      rw [inner_symPart_self] at h0
      have hker : w₀ ∈ LinearMap.ker (symPart T) :=
        (inner_eq_zero_iff_symPart_eq_zero hT w₀).mp h0.symm
      rw [inner_self_eq_zero (𝕜 := ℝ).mp (hw₀W w₀ hker), norm_zero] at hw₀n
      exact zero_ne_one hw₀n
    refine ⟨⟪w₀, symPart T w₀⟫_ℝ, hcpos, fun w hw ↦ ?_⟩
    by_cases hwz : w = 0
    · simp [hwz]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hwz
      have hu : ‖w‖⁻¹ • w ∈ {v : H | v ∈ W ∧ ‖v‖ = 1} := ⟨W.smul_mem _ hw, by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']⟩
      have hle : ⟪w₀, symPart T w₀⟫_ℝ ≤ (‖w‖ ^ 2)⁻¹ * ⟪w, symPart T w⟫_ℝ :=
        (hmin hu).trans_eq (by
          simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring)
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
      rwa [mul_comm ((‖w‖ ^ 2)⁻¹) _, mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hnw).ne',
        mul_one] at hmul

/-- **Equivalence of paramonotonicity, rectangularity, rank, range, and kernel** for monotone
linear operators on a finite-dimensional real inner product space $H$. -/
theorem tfae_paramonotone_rectangular_linearMap {T : H →ₗ[ℝ] H}
    (hT : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) :
    List.TFAE
      [ IsParamonotone (ofFun T)
      , IsRectangular (ofFun T)
      , Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (LinearMap.range (symPart T))
      , LinearMap.range T = LinearMap.range (symPart T)
      , LinearMap.ker T = LinearMap.ker (symPart T) ] := by
  tfae_have 1 ↔ 5 := isParamonotone_ofFun_linearMap_iff_ker_eq hT
  tfae_have 2 → 1 := isParamonotone_of_isRectangular_ofFun_linearMap hT
  tfae_have 5 → 2 := fun hker ↦ by
    obtain ⟨c, hc, hcoerc⟩ := exists_pos_coercive_symPart_orthogonal hT
    have hker_adj := ker_adjoint_eq_ker_symPart hT hker
    intro x _ u hu
    rcases mem_operatorRange_iff.mp hu with ⟨z, hz⟩
    rw [mem_ofFun_iff] at hz; subst hz
    set b := ‖LinearMap.adjoint T x + T z‖
    refine ⟨⟪x, T z⟫_ℝ - b ^ 2 / (4 * c), fun y v hv ↦ ?_⟩
    rw [mem_ofFun_iff] at hv; subst hv
    let y₁ : H := (LinearMap.ker (symPart T)).starProjection y
    let y₂ : H := y - y₁
    have hy₁ : y₁ ∈ LinearMap.ker (symPart T) := Submodule.starProjection_apply_mem _ y
    have hy₂ : y₂ ∈ (LinearMap.ker (symPart T))ᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hy_eq : y = y₁ + y₂ := by simp [y₂]
    have hT_eq : T y = T y₂ := by
      rw [hy_eq, map_add, LinearMap.mem_ker.mp (hker.symm ▸ hy₁), zero_add]
    have hTz_orth : T z ∈ (LinearMap.ker (symPart T))ᗮ := by
      rw [← hker_adj, ← range_eq_orthogonal_ker_adjoint T]; exact ⟨z, rfl⟩
    have hy_Tz : ⟪y, T z⟫_ℝ = ⟪y₂, T z⟫_ℝ := by
      rw [hy_eq, inner_add_left, hTz_orth y₁ hy₁, zero_add]
    have hy_Ty : ⟪y, T y⟫_ℝ = ⟪y₂, symPart T y₂⟫_ℝ := by
      have hs : symPart T y₁ = 0 := hy₁
      rw [← inner_symPart_self T y, hy_eq, map_add, hs, zero_add, inner_add_left,
        inner_symPart_comm, hs, inner_zero_left, zero_add]
    have hsplit : ⟪x - y, T z - T y⟫_ℝ =
        ⟪x, T z⟫_ℝ - ⟪LinearMap.adjoint T x + T z, y₂⟫_ℝ + ⟪y₂, symPart T y₂⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hy_Tz, hy_Ty, hT_eq,
        (LinearMap.adjoint_inner_left T y₂ x).symm, inner_add_left, real_inner_comm (T z) y₂]
      ring
    rw [hsplit]
    have hquad : -(b ^ 2 / (4 * c)) ≤ -(b * ‖y₂‖) + c * ‖y₂‖ ^ 2 := by
      rw [neg_le, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)]
      nlinarith [sq_nonneg (2 * c * ‖y₂‖ - b)]
    linarith [real_inner_le_norm (LinearMap.adjoint T x + T z) y₂, hcoerc y₂ hy₂]
  tfae_have 5 → 4 := fun hker ↦ by
    rw [range_eq_orthogonal_ker_adjoint T, range_eq_orthogonal_ker_adjoint (symPart T),
      adjoint_symPart, ker_adjoint_eq_ker_symPart hT hker]
  tfae_have 4 → 3 := fun hran ↦ congrArg (fun S : Submodule ℝ H ↦ Module.finrank ℝ S) hran
  tfae_have 3 → 5 := fun hrank ↦ Submodule.eq_of_le_of_finrank_eq (ker_le_ker_symPart hT) (by
    have := LinearMap.finrank_range_add_finrank_ker T
    have := LinearMap.finrank_range_add_finrank_ker (symPart T); omega)
  tfae_finish

/-- On a finite-dimensional real inner product space, $A \in \mathcal{BML}(H)$ is paramonotone iff
it is rectangular. -/
theorem InBML.isParamonotone_iff_isRectangular {A : H → Set H} (hA : InBML A) :
    IsParamonotone A ↔ IsRectangular A := by
  obtain ⟨L, hL⟩ := hA.isLinearRelation.exists_linearMap_of_univ_of_singleValued
    hA.effectiveDomain_eq_univ hA.isAtMostSingleValued
  have hmono : ∀ x : H, 0 ≤ ⟪x, L x⟫_ℝ := fun x ↦ by
    simpa [hL] using hA.isMaximalMonotone.isSetMonotone (x := x) (y := 0) (u := L x) (v := 0)
      (by simp [hL]) (by simp [hL])
  rw [hL]; exact (tfae_paramonotone_rectangular_linearMap hmono).out 1 2

end FiniteDimSymPart

end ParamonotoneRectangular

/-! ### Monotone Matrices, Determinant Positivity, and Orthogonal Group -/

section MonotoneMatrices

variable {n : Type*} [Fintype n]

/-- A real square matrix $A \in \mathbb{R}^{n \times n}$ is **monotone** ($A \in ML(n)$) if
$x^\top A x \ge 0$ for all $x \in \mathbb{R}^n$. -/
def IsMonotoneMatrix (A : Matrix n n ℝ) : Prop := ∀ x : n → ℝ, 0 ≤ dotProduct x (A *ᵥ x)
theorem isMonotoneMatrix_def (A : Matrix n n ℝ) :
    IsMonotoneMatrix A ↔ ∀ x : n → ℝ, 0 ≤ dotProduct x (A *ᵥ x) := Iff.rfl
@[grind =] theorem isMonotoneMatrix_iff {A : Matrix n n ℝ} :
    IsMonotoneMatrix A ↔ ∀ x : n → ℝ, 0 ≤ dotProduct x (A *ᵥ x) := Iff.rfl

theorem isMonotoneMatrix_zero : IsMonotoneMatrix (0 : Matrix n n ℝ) := fun _ ↦ by simp
theorem isMonotoneMatrix_one [DecidableEq n] : IsMonotoneMatrix (1 : Matrix n n ℝ) := fun x ↦ by
  simp only [Matrix.one_mulVec, dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

@[simp, grind =] theorem isMonotoneMatrix_transpose_iff {A : Matrix n n ℝ} :
    IsMonotoneMatrix Aᵀ ↔ IsMonotoneMatrix A := by
  simp only [isMonotoneMatrix_iff]
  exact forall_congr' fun x ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma inner_toEuclideanLin_eq_dotProduct [DecidableEq n] (A : Matrix n n ℝ)
    (x y : EuclideanSpace ℝ n) : ⟪x, A.toEuclideanLin y⟫_ℝ = dotProduct x.ofLp (A *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

theorem isMonotoneMatrix_iff_inner_toEuclideanLin [DecidableEq n] {A : Matrix n n ℝ} :
    IsMonotoneMatrix A ↔ ∀ x : EuclideanSpace ℝ n, 0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ :=
  ⟨fun h x ↦ (inner_toEuclideanLin_eq_dotProduct A x x).symm ▸ h x.ofLp,
    fun h x ↦ (inner_toEuclideanLin_eq_dotProduct A (WithLp.toLp 2 x) (WithLp.toLp 2 x)) ▸
      h (WithLp.toLp 2 x)⟩

theorem isMonotoneMatrix_iff_isSetMonotone_toEuclideanLin [DecidableEq n] {A : Matrix n n ℝ} :
    IsMonotoneMatrix A ↔ IsSetMonotone (ofFun A.toEuclideanLin) := by
  rw [isMonotoneMatrix_iff_inner_toEuclideanLin]
  exact ⟨fun h x y u v hu hv ↦ by
      rw [mem_ofFun_iff] at hu hv; subst hu hv; rw [← map_sub]; exact h (x - y),
    fun h x ↦ by
      simpa using h (x := x) (y := 0) (u := A.toEuclideanLin x) (v := 0) rfl (by simp)⟩

/-- A matrix $A$ is monotone iff `ofFun A.toEuclideanLin` belongs to
$\mathcal{BML}(\mathbb{R}^n)$. -/
theorem isMonotoneMatrix_iff_inBML_toEuclideanLin [DecidableEq n] {A : Matrix n n ℝ} :
    IsMonotoneMatrix A ↔ InBML (ofFun A.toEuclideanLin) := by
  rw [isMonotoneMatrix_iff_inner_toEuclideanLin]
  refine ⟨fun h ↦ inBML_of_continuousLinearMap
      (T := ⟨A.toEuclideanLin, LinearMap.continuous_of_finiteDimensional A.toEuclideanLin⟩) h,
    fun h x ↦ by
      simpa using h.isMaximalMonotone.isSetMonotone (x := x) (y := 0)
        (u := A.toEuclideanLin x) (v := 0) rfl (by simp)⟩

/-- **Paramonotonicity and rectangularity equivalence for real matrices**: for any monotone matrix
$A \in \mathbb{R}^{n \times n}$ with symmetric part $A_+ = \frac{1}{2}(A + A^\top)$, the
following are equivalent:
1. $A$ is paramonotone;
2. $A$ is rectangular;
3. $\mathrm{rank}(A) = \mathrm{rank}(A_+)$;
4. $\mathrm{ran}(A) = \mathrm{ran}(A_+)$ (as Euclidean linear maps);
5. $\mathrm{ran}(A) = \mathrm{ran}(A_+)$ (as `mulVecLin`). -/
theorem IsMonotoneMatrix.tfae_paramonotone_rectangular [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) :
    let Aplus : Matrix n n ℝ := (2⁻¹ : ℝ) • (A + Aᵀ)
    List.TFAE
      [ IsParamonotone (ofFun A.toEuclideanLin)
      , IsRectangular (ofFun A.toEuclideanLin)
      , A.rank = Aplus.rank
      , LinearMap.range A.toEuclideanLin = LinearMap.range Aplus.toEuclideanLin
      , LinearMap.range A.mulVecLin = LinearMap.range Aplus.mulVecLin ] := by
  intro Aplus
  have hsym : symPart A.toEuclideanLin = Aplus.toEuclideanLin := by
    have hadj : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
    rw [symPart_def, hadj]; simp [Aplus, map_smul, map_add]
  let e := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  have hrng_eq (M : Matrix n n ℝ) :
      LinearMap.range M.toEuclideanLin =
        Submodule.map e.toLinearMap (LinearMap.range M.mulVecLin) := by
    have hcomp : M.toEuclideanLin = e.toLinearMap.comp (M.mulVecLin.comp e.symm.toLinearMap) := by
      ext x i; rfl
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hfin (M : Matrix n n ℝ) :
      Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = M.rank := by
    rw [hrng_eq M, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  have htfae := tfae_paramonotone_rectangular_linearMap
    (isMonotoneMatrix_iff_inner_toEuclideanLin.mp hA)
  rw [hsym] at htfae
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := by rw [← hfin A, ← hfin Aplus]; exact htfae.out 2 3
  tfae_have 3 ↔ 4 := by rw [← hfin A, ← hfin Aplus]; exact htfae.out 3 4
  tfae_have 4 ↔ 5 := by
    rw [hrng_eq A, hrng_eq Aplus]
    exact ⟨fun h ↦ Submodule.map_injective_of_injective e.injective h, congrArg _⟩
  tfae_finish

private lemma det_smul_add_one_sub_smul_ne_zero [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t • A + (1 - t) • (1 : Matrix n n ℝ)).det ≠ 0 := by
  set M := t • A + (1 - t) • (1 : Matrix n n ℝ)
  have hinj : Function.Injective M.mulVec := fun x y hxy ↦ by
    have hsub : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    set z := x - y
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr hne)
    have hz_pos : 0 < dotProduct z z := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hdot : dotProduct z (M *ᵥ z) = t * dotProduct z (A *ᵥ z) + (1 - t) * dotProduct z z := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hpos : 0 < dotProduct z (M *ᵥ z) := by
      rw [hdot]; linarith [mul_nonneg ht0 (hA z), mul_pos (sub_pos.mpr ht1) hz_pos]
    rw [hsub, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

/-- If $A \in \mathbb{R}^{n \times n}$ is monotone, then $\det(\lambda A + (1 - \lambda) I) > 0$
for every $\lambda \in [0, 1)$. -/
theorem IsMonotoneMatrix.det_smul_add_one_sub_smul_pos [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < (t • A + (1 - t) • (1 : Matrix n n ℝ)).det := by
  let φ : ℝ → ℝ := fun s ↦ (s • A + (1 - s) • (1 : Matrix n n ℝ)).det
  have hcont : Continuous φ := ((continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)).matrix_det
  by_contra hle; push Not at hle
  have hlt : φ t < 0 := lt_of_le_of_ne hle (det_smul_add_one_sub_smul_ne_zero hA ht0 ht1)
  obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' ht0 hcont.continuousOn ⟨hlt.le, by simp [φ]⟩
  exact det_smul_add_one_sub_smul_ne_zero hA hc.1 (lt_of_le_of_lt hc.2 ht1) hφc

/-- Every monotone real square matrix has nonnegative determinant: $0 \le \det A$. -/
theorem IsMonotoneMatrix.det_nonneg [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) : 0 ≤ A.det := by
  let φ : ℝ → ℝ := fun s ↦ (s • A + (1 - s) • (1 : Matrix n n ℝ)).det
  have hcont : Continuous φ := ((continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)).matrix_det
  have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2))
  have hpos : ∀ k : ℕ, 0 ≤ φ (1 - 1 / ((k + 2 : ℕ) : ℝ)) := fun k ↦ by
    have hden : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    have hk1 : 0 ≤ (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hden
    have hk2 : (1 : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) by positivity]
    exact (hA.det_smul_add_one_sub_smul_pos hk1 hk2).le
  simpa [φ] using ge_of_tendsto ((hcont.tendsto 1).comp hseq) (Eventually.of_forall hpos)

/-- An invertible monotone matrix has strictly positive determinant. -/
theorem IsMonotoneMatrix.det_pos_of_det_ne_zero [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) (hne : A.det ≠ 0) : 0 < A.det :=
  lt_of_le_of_ne hA.det_nonneg hne.symm

/-- A unit monotone matrix has strictly positive determinant. -/
theorem IsMonotoneMatrix.det_pos_of_isUnit [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) (hu : IsUnit A.det) : 0 < A.det :=
  hA.det_pos_of_det_ne_zero hu.ne_zero

/-- Every monotone orthogonal matrix has determinant $1$. -/
theorem IsMonotoneMatrix.det_eq_one_of_mem_orthogonalGroup [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsMonotoneMatrix A) (ho : A ∈ Matrix.orthogonalGroup n ℝ) : A.det = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at ho
  have hsq : A.det * A.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det ho
  rcases mul_self_eq_one_iff.mp hsq with h1 | hneg
  · exact h1
  · linarith [hA.det_nonneg]

/-- Every monotone orthogonal matrix belongs to $SO(n)$. -/
theorem IsMonotoneMatrix.mem_specialOrthogonalGroup_of_mem_orthogonalGroup [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsMonotoneMatrix A) (ho : A ∈ Matrix.orthogonalGroup n ℝ) :
    A ∈ Matrix.specialOrthogonalGroup n ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨ho, hA.det_eq_one_of_mem_orthogonalGroup ho⟩

/-- $ML(n) \cap O(n) = ML(n) \cap SO(n)$ (pointwise equivalence). -/
theorem isMonotoneMatrix_and_mem_orthogonalGroup_iff_specialOrthogonalGroup [DecidableEq n]
    {A : Matrix n n ℝ} :
    (IsMonotoneMatrix A ∧ A ∈ Matrix.orthogonalGroup n ℝ) ↔
      (IsMonotoneMatrix A ∧ A ∈ Matrix.specialOrthogonalGroup n ℝ) :=
  ⟨fun ⟨hA, ho⟩ ↦ ⟨hA, hA.mem_specialOrthogonalGroup_of_mem_orthogonalGroup ho⟩,
    fun ⟨hA, hso⟩ ↦ ⟨hA, (Matrix.mem_specialOrthogonalGroup_iff.mp hso).1⟩⟩

/-- $ML(n) \cap O(n) = ML(n) \cap SO(n)$ (set equality). -/
theorem setOf_isMonotoneMatrix_inter_orthogonalGroup_eq [DecidableEq n] :
    {A : Matrix n n ℝ | IsMonotoneMatrix A ∧ A ∈ Matrix.orthogonalGroup n ℝ} =
      {A : Matrix n n ℝ | IsMonotoneMatrix A ∧ A ∈ Matrix.specialOrthogonalGroup n ℝ} := by
  ext A; exact isMonotoneMatrix_and_mem_orthogonalGroup_iff_specialOrthogonalGroup

end MonotoneMatrices

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- The $2 \times 2$ reflection matrix $\mathrm{diag}(1, -1) \in O(2) \setminus SO(2)$. -/
def reflectionMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else -1) else 0

theorem reflectionMatrix2_mem_orthogonalGroup :
    reflectionMatrix2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectionMatrix2, Matrix.mul_apply]

theorem reflectionMatrix2_det : reflectionMatrix2.det = -1 := by
  simp [reflectionMatrix2, Matrix.det_fin_two]

theorem reflectionMatrix2_not_mem_specialOrthogonalGroup :
    reflectionMatrix2 ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, reflectionMatrix2_det]; intro h; linarith [h.2]

theorem not_isMonotoneMatrix_reflectionMatrix2 : ¬ IsMonotoneMatrix reflectionMatrix2 := by
  intro h; have h1 := h (fun i ↦ if i = 1 then (1 : ℝ) else 0)
  simp [reflectionMatrix2, dotProduct, Matrix.mulVec] at h1; norm_num at h1

/-- The $2 \times 2$ counterclockwise rotation matrix by angle $\theta \in \mathbb{R}$. -/
noncomputable def rotMatrix2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

theorem rotMatrix2_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMatrix2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
  · simp [rotMatrix2, Matrix.det_fin_two]
    linarith [Real.cos_sq_add_sin_sq θ, sq (Real.cos θ), sq (Real.sin θ)]

theorem isMonotoneMatrix_rotMatrix2_iff (θ : ℝ) :
    IsMonotoneMatrix (rotMatrix2 θ) ↔ 0 ≤ Real.cos θ := by
  rw [isMonotoneMatrix_iff]
  refine ⟨fun h ↦ by
      simpa [rotMatrix2, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        h (fun i ↦ if i = 0 then (1 : ℝ) else 0),
    fun hcos x ↦ ?_⟩
  rw [show dotProduct x (rotMatrix2 θ *ᵥ x) = Real.cos θ * (x 0 ^ 2 + x 1 ^ 2) by
    simp [rotMatrix2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  exact mul_nonneg hcos (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Positive and negative witnesses for `IsLinearRelation` and `IsAffineRelation` on any nontrivial
real inner product space $H$. -/
theorem exists_nontrivial_linear_affine_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, IsLinearRelation A ∧ IsAffineRelation A) ∧
    (∃ A : H → Set H, IsAffineRelation A ∧ ¬ IsLinearRelation A) ∧
    (∃ A : H → Set H, (graph A).Nonempty ∧ ¬ IsAffineRelation A) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨ofFun id, isLinearRelation_ofFun_id, isLinearRelation_ofFun_id.isAffineRelation⟩,
    ⟨ofFun fun x ↦ x + v, isAffineRelation_ofFun_shift LinearMap.id v, fun hlin ↦ by
      have h0 : (0 : H) ∈ ofFun (fun x ↦ x + v) 0 := hlin.zero_mem_zero
      simp only [mem_ofFun_iff, zero_add] at h0; exact hv h0.symm⟩,
    ⟨ofFun fun x ↦ (‖x‖ ^ 2) • v, ⟨(0, 0), by simp⟩, fun haff ↦ ?_⟩⟩
  have hline := haff.line_mem (2 : ℝ) (p := (v, (‖v‖ ^ 2) • v)) rfl (q := (0, 0)) (by simp)
  simp only [mem_graph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    mem_ofFun_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hline
  have hsm : (2 * ‖v‖ ^ 2 - 4 * ‖v‖ ^ 2) • v = 0 := by
    rw [sub_smul, mul_smul, mul_smul, ← smul_assoc, sub_eq_zero]
    rw [show ((2 * ‖v‖) ^ 2 : ℝ) • v = (4 : ℝ) • (‖v‖ ^ 2 • v) by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_smul]] at hline
    simpa [mul_smul] using hline
  rcases smul_eq_zero.mp hsm with hcoeff | hv0
  · linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  · exact hv hv0

/-- Strict separation witnesses $\mathcal{BMLI}(H) \subsetneq \mathcal{BML}(H) \subsetneq
\mathcal{MLR}(H)$ on any nontrivial real inner product space $H$. -/
theorem exists_nontrivial_mlr_bml_bmli_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, InBMLI A) ∧
    (∃ A : H → Set H, InBML A ∧ ¬ InBMLI A) ∧
    (∃ A : H → Set H, InMLR A ∧ ¬ InBML A) :=
  ⟨⟨ofFun id, inBMLI_ofFun_id⟩,
    ⟨ofFun 0, inBML_zero, fun h ↦ not_isDisjointlyInjective_zero h.isDisjointlyInjective⟩,
    ⟨opInv (ofFun 0), inMLR_zero.opInv,
      fun h ↦ not_isAtMostSingleValued_opInv_zero h.isAtMostSingleValued⟩⟩

/-- Separation witnesses on $2 \times 2$ matrices: `rotMatrix2 (π / 2)` lies in
$ML(2) \cap SO(2)$, `rotMatrix2 π` lies in $SO(2) \setminus ML(2)$, and `reflectionMatrix2` lies
in $O(2) \setminus SO(2)$ and is not monotone. -/
theorem exists_nontrivial_monotone_orthogonal_witness :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsMonotoneMatrix A ∧ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsMonotoneMatrix A ∧ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsMonotoneMatrix A ∧ A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        A ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  ⟨⟨rotMatrix2 (Real.pi / 2),
      (isMonotoneMatrix_rotMatrix2_iff _).mpr (by simp [Real.cos_pi_div_two]),
      rotMatrix2_mem_specialOrthogonalGroup _⟩,
    ⟨rotMatrix2 Real.pi,
      by rw [isMonotoneMatrix_rotMatrix2_iff, Real.cos_pi]; norm_num,
      rotMatrix2_mem_specialOrthogonalGroup _⟩,
    ⟨reflectionMatrix2, not_isMonotoneMatrix_reflectionMatrix2,
      reflectionMatrix2_mem_orthogonalGroup, reflectionMatrix2_not_mem_specialOrthogonalGroup⟩⟩

end Witnesses

end MonotoneOperator
