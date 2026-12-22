module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.ColumnReflection

/-!
# Generalized Cartan Matrices, Cartan Schemes, Weyl Groupoids, and Root Families

Foundations of Heckenberger's classification of Nichols algebras of diagonal type, building on
Mathlib's generalized Cartan matrices (`Matrix.IsGeneralizedCartan`): Cuntz--Heckenberger Cartan
schemes (`NicholsAlgebra.CartanScheme`), simple root reflections and the Weyl groupoid
(`NicholsAlgebra.WeylObj`) with classical Weyl-group recovery (`constUnitHomMulEquiv`), generalized
root families (`NicholsAlgebra.IsWeylRootFamily`) with positive-root bijections, and Heckenberger's
connected $5$-chamber, $5$-positive-root rank-$2$ non-Cartan scheme (`nonCartanScheme`,
`nonCartanRootFamily`).

## Main declarations

- `Matrix.isGeneralizedCartan_cartanMatrix_A`, `Matrix.isGeneralizedCartan_cartanMatrix_B`,
  `Matrix.isGeneralizedCartan_cartanMatrix_C`, `Matrix.isGeneralizedCartan_cartanMatrix_G₂`
- `NicholsAlgebra.CartanScheme`, `NicholsAlgebra.CartanScheme.const`,
  `NicholsAlgebra.CartanScheme.reflectSubgroup`, `NicholsAlgebra.CartanScheme.SameComponent`,
  `NicholsAlgebra.CartanScheme.IsConnected`, `NicholsAlgebra.CartanScheme.IsStandard`
- `NicholsAlgebra.rootBasis`, `NicholsAlgebra.CartanScheme.simpleReflection`,
  `NicholsAlgebra.IsWeylHom`, `NicholsAlgebra.WeylObj`, `NicholsAlgebra.simpleWeylHom`,
  `NicholsAlgebra.constUnitHomMulEquiv`
- `NicholsAlgebra.IsNonnegVec`, `NicholsAlgebra.posRoots`, `NicholsAlgebra.IsWeylRootFamily`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsDiffEquiv`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsSimpleEquiv`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsEquivOfHom`,
  `NicholsAlgebra.IsWeylRootFamily.natCard_posRoots_eq_of_hom`
- `NicholsAlgebra.nonCartanScheme`, `NicholsAlgebra.nonCartanRootFamily`,
  `NicholsAlgebra.isWeylRootFamily_nonCartanRootFamily`,
  `NicholsAlgebra.natCard_posRoots_nonCartanRootFamily`,
  `NicholsAlgebra.not_isWeylRootFamily_empty`

## Source correspondence

- Subsection: `NicholsAlgebra.CartanScheme`, `NicholsAlgebra.WeylObj`,
  `NicholsAlgebra.IsWeylRootFamily`, `NicholsAlgebra.nonCartanScheme`,
  `NicholsAlgebra.nonCartanRootFamily`.
- Definition: `NicholsAlgebra.CartanScheme`,
  `NicholsAlgebra.CartanScheme.const`, `NicholsAlgebra.CartanScheme.reflectSubgroup`,
  `NicholsAlgebra.CartanScheme.SameComponent`, `NicholsAlgebra.CartanScheme.IsConnected`,
  `NicholsAlgebra.CartanScheme.IsStandard`,
  `NicholsAlgebra.rootBasis`, `NicholsAlgebra.CartanScheme.simpleReflection`.
- Theorem:
  `NicholsAlgebra.CartanScheme.simpleReflection_rootBasis_self`,
  `NicholsAlgebra.CartanScheme.simpleReflection_reflectObj`,
  `NicholsAlgebra.CartanScheme.simpleReflection_simpleReflection`,
  `NicholsAlgebra.CartanScheme.simpleReflection_symm`, `NicholsAlgebra.IsWeylHom`,
  `NicholsAlgebra.WeylObj`, `NicholsAlgebra.instGroupoidWeylObj`, `NicholsAlgebra.simpleWeylHom`,
  `NicholsAlgebra.inv_simpleWeylHom`, `NicholsAlgebra.constUnitHomMulEquiv`.
- Definition: `NicholsAlgebra.IsNonnegVec`,
  `NicholsAlgebra.posRoots`, `NicholsAlgebra.IsWeylRootFamily`.
- Theorem:
  `NicholsAlgebra.IsWeylRootFamily.image_weylHom`,
  `NicholsAlgebra.IsWeylRootFamily.simpleReflection_mem_posRoots_of_ne`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsDiffEquiv`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsSimpleEquiv`,
  `NicholsAlgebra.IsWeylRootFamily.posRootsEquivOfHom`,
  `NicholsAlgebra.IsWeylRootFamily.natCard_posRoots_eq_of_hom`,
  `NicholsAlgebra.IsWeylRootFamily.natCard_posRoots_eq_of_sameComponent`,
  `NicholsAlgebra.isConnected_nonCartanScheme`,
  `NicholsAlgebra.nonCartanScheme`, `NicholsAlgebra.nonCartanRootFamily`,
  `NicholsAlgebra.not_isStandard_nonCartanScheme`,
  `NicholsAlgebra.not_isFiniteCartan_nonCartanScheme_two`,
  `NicholsAlgebra.nonempty_hom_nonCartanScheme`,
  `NicholsAlgebra.isWeylRootFamily_nonCartanRootFamily`,
  `NicholsAlgebra.natCard_posRoots_nonCartanRootFamily`,
  `NicholsAlgebra.natCard_nonCartanRootFamily`.
-/

@[expose] public section

open CategoryTheory Matrix

/-! ### 1. Generalized Cartan Matrices -/
namespace Matrix
section GeneralizedCartan
variable {I : Type*}

namespace IsGeneralizedCartan
variable {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan)
include hM

/-- Every diagonal entry of the transpose `Mᵀ` of a generalized Cartan matrix `M` equals `2`. -/
theorem transpose_diag (i : I) : Mᵀ i i = 2 := hM.diag i

/-- Reindexing a generalized Cartan matrix along an equivalence preserves `IsGeneralizedCartan`. -/
theorem reindex {J : Type*} (e : I ≃ J) : (M.reindex e e).IsGeneralizedCartan :=
  hM.submatrix e.symm.injective

end IsGeneralizedCartan

/-- The classical Cartan matrix `CartanMatrix.A n` is a generalized Cartan matrix for every `n`. -/
theorem isGeneralizedCartan_cartanMatrix_A (n : ℕ) : (CartanMatrix.A n).IsGeneralizedCartan :=
  ⟨fun i ↦ congr_fun (CartanMatrix.A_diag n) i, CartanMatrix.A_apply_le_zero_of_ne n,
    fun i j ↦ by rw [(CartanMatrix.A_isSymm n).apply i j]⟩

/-- The classical Cartan matrix `CartanMatrix.B n` is a generalized Cartan matrix for every `n`. -/
theorem isGeneralizedCartan_cartanMatrix_B (n : ℕ) : (CartanMatrix.B n).IsGeneralizedCartan :=
  ⟨CartanMatrix.B_diag n, CartanMatrix.B_off_diag_nonpos n,
    fun i j ↦ by simp only [CartanMatrix.B, Matrix.of_apply]; grind⟩

/-- The classical Cartan matrix `CartanMatrix.C n` is a generalized Cartan matrix for every `n`. -/
theorem isGeneralizedCartan_cartanMatrix_C (n : ℕ) : (CartanMatrix.C n).IsGeneralizedCartan := by
  rw [← CartanMatrix.B_transpose n, Matrix.IsGeneralizedCartan.transpose_iff]
  exact isGeneralizedCartan_cartanMatrix_B n

/-- The exceptional Cartan matrix `CartanMatrix.G₂` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cartanMatrix_G₂ : CartanMatrix.G₂.IsGeneralizedCartan :=
  ⟨CartanMatrix.G₂_diag, CartanMatrix.G₂_off_diag_nonpos,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- The affine rank-$2$ matrix $A_1^{(1)} = \begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$ is a
generalized Cartan matrix that is not a finite-type Cartan matrix (since its determinant is `0`). -/
theorem isGeneralizedCartan_and_not_isFiniteCartan_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -2
    M.IsGeneralizedCartan ∧ ¬ M.IsFiniteCartan := by
  intro M
  refine ⟨⟨fun i ↦ by simp [M], fun i j hij ↦ by simp [M, hij],
    fun i j ↦ by simp [M, eq_comm]⟩, fun hfin ↦ ?_⟩
  exact hfin.det_pos.ne' (by rw [Matrix.det_fin_two]; simp [M])

/-- Nontrivial positive witness on `Matrix (Fin 2) (Fin 2) ℤ` satisfying `IsGeneralizedCartan`
and `¬ IsFiniteCartan`. -/
theorem exists_isGeneralizedCartan_not_isFiniteCartan_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.IsGeneralizedCartan ∧ ¬ M.IsFiniteCartan :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -2,
    isGeneralizedCartan_and_not_isFiniteCartan_fin_two⟩

/-- Nontrivial negative witness on `Matrix (Fin 2) (Fin 2) ℤ` failing `IsGeneralizedCartan` despite
having diagonal entries equal to `2`. -/
theorem exists_not_isGeneralizedCartan_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (∀ i, M i i = 2) ∧ ¬ M.IsGeneralizedCartan := by
  refine ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1, fun i ↦ by simp, fun hM ↦ ?_⟩
  have hoff := hM.offDiag_nonpos 0 1 (by decide : (0 : Fin 2) ≠ 1); simp at hoff

end GeneralizedCartan
end Matrix

/-! ### 2. Cartan Schemes -/

namespace NicholsAlgebra

/-- A **Cartan scheme** indexed by `I` over an object (chamber) type `A` consists of involutive
object reflections `reflectObj i : A → A` (`r_i`) and generalized Cartan matrices
`cartan a : Matrix I I ℤ` (`C^a`) satisfying $C^{r_i(a)}_{i,j} = C^a_{i,j}$. -/
@[ext]
structure CartanScheme (I A : Type*) where
  /-- The object reflection $r_i : A \to A$ in direction $i \in I$. -/
  reflectObj : I → A → A
  /-- The generalized Cartan matrix $C^a$ attached to object $a \in A$. -/
  cartan : A → Matrix I I ℤ
  /-- Every object reflection $r_i$ is an involution on $A$. -/
  reflectObj_involutive : ∀ i a, reflectObj i (reflectObj i a) = a
  /-- Every matrix $C^a$ is a generalized Cartan matrix. -/
  isGeneralizedCartan : ∀ a, (cartan a).IsGeneralizedCartan
  /-- Reflecting object $a$ in direction $i$ preserves the $i$-th row of the Cartan matrix. -/
  cartan_reflectObj_row : ∀ a i j, cartan (reflectObj i a) i j = cartan a i j
namespace CartanScheme
section Basic
variable {I A : Type*} (C : CartanScheme I A)

@[simp, grind =] theorem reflectObj_reflectObj (i : I) (a : A) :
    C.reflectObj i (C.reflectObj i a) = a := C.reflectObj_involutive i a

/-- Every object reflection `C.reflectObj i` of a Cartan scheme is an involution on `A`. -/
theorem involutive_reflectObj (i : I) : Function.Involutive (C.reflectObj i) :=
  C.reflectObj_involutive i

@[simp, grind =] theorem cartan_diag (a : A) (i : I) : C.cartan a i i = 2 :=
  (C.isGeneralizedCartan a).diag i

/-- Every off-diagonal entry `C.cartan a i j` (`i ≠ j`) in a Cartan scheme is nonpositive. -/
theorem cartan_offDiag_nonpos (a : A) {i j : I} (h : i ≠ j) : C.cartan a i j ≤ 0 :=
  (C.isGeneralizedCartan a).offDiag_nonpos i j h

theorem cartan_eq_zero_iff (a : A) (i j : I) : C.cartan a i j = 0 ↔ C.cartan a j i = 0 :=
  (C.isGeneralizedCartan a).zero_comm i j

@[simp, grind =] theorem cartan_reflectObj_apply (a : A) (i j : I) :
    C.cartan (C.reflectObj i a) i j = C.cartan a i j := C.cartan_reflectObj_row a i j

/-- The involutive object reflection $r_i$ packaged as a self-equivalence $A \simeq A$. -/
def reflectObjEquiv (i : I) : A ≃ A := (C.involutive_reflectObj i).toPerm

theorem reflectObjEquiv_def (i : I) :
    C.reflectObjEquiv i = (C.involutive_reflectObj i).toPerm := rfl

@[simp, grind =] theorem reflectObjEquiv_apply (i : I) (a : A) :
    C.reflectObjEquiv i a = C.reflectObj i a := rfl

@[simp, grind =] theorem reflectObjEquiv_symm (i : I) :
    (C.reflectObjEquiv i).symm = C.reflectObjEquiv i := Equiv.ext fun _ ↦ rfl

/-- The **constant Cartan scheme** on `A` attached to a single generalized Cartan matrix `M`, with
trivial object reflections $r_i(a) = a$ and constant Cartan matrices $C^a = M$. -/
def const (A : Type*) {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan) : CartanScheme I A where
  reflectObj _ a := a
  cartan _ := M
  reflectObj_involutive _ _ := rfl
  isGeneralizedCartan _ := hM
  cartan_reflectObj_row _ _ _ := rfl

theorem const_def (A : Type*) {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan) :
    const A hM = ⟨fun _ a ↦ a, fun _ ↦ M, fun _ _ ↦ rfl, fun _ ↦ hM, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem const_reflectObj (A : Type*) {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) (i : I) (a : A) : (const A hM).reflectObj i a = a := rfl

@[simp, grind =] theorem const_cartan (A : Type*) {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) (a : A) : (const A hM).cartan a = M := rfl

/-- A Cartan scheme `C` is **standard** if all objects share the same Cartan matrix. -/
def IsStandard (C : CartanScheme I A) : Prop := ∀ a b : A, C.cartan a = C.cartan b

theorem isStandard_def (C : CartanScheme I A) :
    C.IsStandard = ∀ a b : A, C.cartan a = C.cartan b := rfl

@[simp, grind =] theorem isStandard_iff {C : CartanScheme I A} :
    C.IsStandard ↔ ∀ a b : A, C.cartan a = C.cartan b := Iff.rfl

/-- Every constant Cartan scheme is standard. -/
theorem isStandard_const (A : Type*) {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan) :
    (const A hM).IsStandard := fun _ _ ↦ rfl

/-- The permutation subgroup of `Equiv.Perm A` generated by the chamber reflections
`{ C.reflectObjEquiv i | i : I }`. -/
def reflectSubgroup (C : CartanScheme I A) : Subgroup (Equiv.Perm A) :=
  Subgroup.closure (Set.range C.reflectObjEquiv)

theorem reflectSubgroup_def (C : CartanScheme I A) :
    C.reflectSubgroup = Subgroup.closure (Set.range C.reflectObjEquiv) := rfl

/-- Every chamber reflection `C.reflectObjEquiv i` belongs to `C.reflectSubgroup`. -/
theorem reflectObjEquiv_mem_reflectSubgroup (i : I) :
    C.reflectObjEquiv i ∈ C.reflectSubgroup :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Two chambers `a, b : A` lie in the **same connected component** of a Cartan scheme `C` when
some permutation `g ∈ C.reflectSubgroup` maps `a` to `b`. -/
def SameComponent (C : CartanScheme I A) (a b : A) : Prop :=
  ∃ g ∈ C.reflectSubgroup, g a = b

theorem sameComponent_def (C : CartanScheme I A) (a b : A) :
    C.SameComponent a b = ∃ g ∈ C.reflectSubgroup, g a = b := rfl

@[simp, grind =] theorem sameComponent_iff {C : CartanScheme I A} {a b : A} :
    C.SameComponent a b ↔ ∃ g ∈ C.reflectSubgroup, g a = b := Iff.rfl

/-- Reflexivity of `CartanScheme.SameComponent`. -/
@[refl] theorem SameComponent.refl (a : A) : C.SameComponent a a := ⟨1, Subgroup.one_mem _, rfl⟩

/-- Symmetry of `CartanScheme.SameComponent`. -/
@[symm] theorem SameComponent.symm {C : CartanScheme I A} {a b : A} (h : C.SameComponent a b) :
    C.SameComponent b a := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, Subgroup.inv_mem _ hg, g.symm_apply_apply a⟩

/-- Transitivity of `CartanScheme.SameComponent`. -/
@[trans] theorem SameComponent.trans {C : CartanScheme I A} {a b c : A}
    (h₁ : C.SameComponent a b) (h₂ : C.SameComponent b c) : C.SameComponent a c := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, rfl⟩ := h₂
  exact ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, rfl⟩

/-- Reflecting a chamber `a` in direction `i` stays in the same connected component of `C`. -/
theorem sameComponent_reflectObj (i : I) (a : A) : C.SameComponent a (C.reflectObj i a) :=
  ⟨C.reflectObjEquiv i, C.reflectObjEquiv_mem_reflectSubgroup i, rfl⟩

/-- A Cartan scheme `C` is **connected** if its chamber type `A` is nonempty and forms a single
orbit under `C.reflectSubgroup`. -/
def IsConnected (C : CartanScheme I A) : Prop :=
  Nonempty A ∧ ∀ a b : A, C.SameComponent a b

theorem isConnected_def (C : CartanScheme I A) :
    C.IsConnected = (Nonempty A ∧ ∀ a b : A, C.SameComponent a b) := rfl

@[simp, grind =] theorem isConnected_iff {C : CartanScheme I A} :
    C.IsConnected ↔ Nonempty A ∧ ∀ a b : A, C.SameComponent a b := Iff.rfl

/-- Every constant Cartan scheme on a singleton chamber type `[Unique A]` is connected. -/
theorem isConnected_const_unique (A : Type*) [Unique A] {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) : (const A hM).IsConnected :=
  ⟨⟨default⟩, fun a b ↦ Subsingleton.elim a b ▸ SameComponent.refl (const A hM) a⟩

/-- Non-tautology witness: the constant Cartan scheme on `Bool` (two unlinked chambers) is not
connected. -/
theorem not_isConnected_const_bool {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan) :
    ¬ (const Bool hM).IsConnected := by
  rintro ⟨_, hall⟩
  obtain ⟨g, hg, hft⟩ := hall false true
  have hfix : ∀ x : Bool, g x = x := by
    refine Subgroup.closure_induction
      (fun p hp x ↦ by obtain ⟨i, rfl⟩ := hp; rfl)
      (fun _ ↦ rfl)
      (fun _ _ _ _ hx hy z ↦ (hx _).trans (hy z))
      (fun p _ hx z ↦ p.symm_apply_eq.mpr (hx _).symm) hg
  exact Bool.false_ne_true ((hfix false).symm.trans hft)

end Basic
end CartanScheme

/-! ### 3. Simple Root Reflections and the Weyl Groupoid -/

section RootBasis
variable {I : Type*}

/-- The $i$-th standard basis vector $\alpha_i = e_i \in \mathbb{Z}^I$ of `I → ℤ`, defined without
requiring `[DecidableEq I]` in its public signature. -/
noncomputable def rootBasis (i : I) : I → ℤ := by classical exact Pi.single i 1

theorem rootBasis_def [DecidableEq I] (i : I) : rootBasis i = Pi.single i (1 : ℤ) := by
  unfold rootBasis; ext k; by_cases h : k = i <;> simp [h]

@[simp, grind =] theorem rootBasis_self (i : I) : rootBasis i i = 1 := by
  classical simp [rootBasis]

/-- The standard basis vector `rootBasis i` vanishes at every coordinate `j ≠ i`. -/
theorem rootBasis_of_ne {i j : I} (h : j ≠ i) : rootBasis i j = 0 := by
  classical exact Pi.single_eq_of_ne h 1

/-- The standard root basis vectors `(rootBasis i)_{i : I}` are $\mathbb{Z}$-linearly independent in
`I → ℤ`. -/
theorem linearIndependent_rootBasis (I : Type*) :
    LinearIndependent ℤ (rootBasis : I → I → ℤ) := by
  classical
  simpa only [funext rootBasis_def] using Pi.linearIndependent_single_one I ℤ

end RootBasis
namespace CartanScheme
section SimpleReflection
variable {I A : Type*} [Fintype I] (C : CartanScheme I A)

/-- The **simple root reflection** $s_i^a : \mathbb{Z}^I \simeq_{\mathbb{Z}} \mathbb{Z}^I$ at object
$a \in A$ in direction $i \in I$, sending $\alpha_j \mapsto \alpha_j - C^a_{i,j} \alpha_i$,
implemented directly via `Matrix.columnReflection (C.cartan a)ᵀ`. -/
noncomputable def simpleReflection (a : A) (i : I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) := by
  classical
  exact Matrix.columnReflection (C.cartan a)ᵀ (C.isGeneralizedCartan a).transpose_diag i

theorem simpleReflection_def [DecidableEq I] (a : A) (i : I) :
    C.simpleReflection a i =
      Matrix.columnReflection (C.cartan a)ᵀ (C.isGeneralizedCartan a).transpose_diag i := by
  ext v k; obtain rfl | hki := eq_or_ne k i <;> [simp [simpleReflection];
    simp [simpleReflection, hki]]

@[simp, grind =] theorem simpleReflection_apply_self (a : A) (i : I) (v : I → ℤ) :
    C.simpleReflection a i v i = v i - ∑ j, C.cartan a i j * v j := by
  classical simp [simpleReflection]

/-- The simple reflection `C.simpleReflection a i` fixes every coordinate `k ≠ i`. -/
theorem simpleReflection_apply_of_ne (a : A) {k i : I} (h : k ≠ i) (v : I → ℤ) :
    C.simpleReflection a i v k = v k := by classical simp [simpleReflection, h]

theorem simpleReflection_apply (a : A) (i : I) (v : I → ℤ) :
    C.simpleReflection a i v = v - (∑ j, C.cartan a i j * v j) • rootBasis i := by
  ext k; classical
  obtain rfl | hki := eq_or_ne k i <;> [simp;
    (rw [C.simpleReflection_apply_of_ne a hki]; simp [rootBasis_of_ne hki])]

/-- Reflecting the chamber `a` in direction `i` leaves `C.simpleReflection a i` unchanged. -/
@[simp, grind =] theorem simpleReflection_reflectObj (a : A) (i : I) :
    C.simpleReflection (C.reflectObj i a) i = C.simpleReflection a i := by
  ext v k; classical
  obtain rfl | hki := eq_or_ne k i <;> [simp;
    rw [C.simpleReflection_apply_of_ne _ hki, C.simpleReflection_apply_of_ne _ hki]]

/-- Applying `C.simpleReflection a i` twice recovers the original vector `v`. -/
@[simp, grind =] theorem simpleReflection_simpleReflection (a : A) (i : I) (v : I → ℤ) :
    C.simpleReflection a i (C.simpleReflection a i v) = v := by classical simp [simpleReflection]

/-- Every simple reflection `C.simpleReflection a i` is an involution on `I → ℤ`. -/
theorem involutive_simpleReflection (a : A) (i : I) :
    Function.Involutive (C.simpleReflection a i) := C.simpleReflection_simpleReflection a i

/-- Every simple reflection `C.simpleReflection a i` is equal to its own inverse. -/
@[simp, grind =] theorem simpleReflection_symm (a : A) (i : I) :
    (C.simpleReflection a i).symm = C.simpleReflection a i := by classical simp [simpleReflection]

private theorem sum_cartan_mul_rootBasis (a : A) (i j : I) :
    (∑ m, C.cartan a i m * rootBasis j m) = C.cartan a i j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj; rw [rootBasis_of_ne hmj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Action of `C.simpleReflection a i` on `rootBasis j`:
$s_i^a(\alpha_j) = \alpha_j - C^a_{i,j} \alpha_i$. -/
theorem simpleReflection_rootBasis (a : A) (i j : I) :
    C.simpleReflection a i (rootBasis j) = rootBasis j - C.cartan a i j • rootBasis i := by
  rw [C.simpleReflection_apply a i (rootBasis j), C.sum_cartan_mul_rootBasis a i j]

/-- The simple reflection `C.simpleReflection a i` negates `rootBasis i`. -/
@[simp, grind =] theorem simpleReflection_rootBasis_self (a : A) (i : I) :
    C.simpleReflection a i (rootBasis i) = -rootBasis i := by
  rw [C.simpleReflection_rootBasis a i i, C.cartan_diag a i]
  ext k; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; omega

end SimpleReflection
end CartanScheme
section WeylGroupoid
variable {I A : Type*} [Fintype I]

/-- Inductive predicate characterizing morphisms $w \in \mathrm{Hom}_{\mathcal{W}(C)}(a, b)$ in the
Weyl groupoid of a Cartan scheme `C`: generated from identities `.refl ℤ (I → ℤ)` by right
diagrammatic composition `w.trans (C.simpleReflection b i)` from `b` to `C.reflectObj i b`. -/
inductive IsWeylHom (C : CartanScheme I A) :
    A → ((I → ℤ) ≃ₗ[ℤ] (I → ℤ)) → A → Prop
  /-- The identity linear automorphism is a Weyl morphism at every object `a`. -/
  | id (a : A) : IsWeylHom C a (.refl ℤ (I → ℤ)) a
  /-- Composing a Weyl morphism `a → b` with `C.simpleReflection b i` yields a Weyl step. -/
  | step {a b : A} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (i : I) :
      IsWeylHom C a w b → IsWeylHom C a (w.trans (C.simpleReflection b i)) (C.reflectObj i b)

/-- Weyl morphisms are closed under composition (`LinearEquiv.trans`). -/
theorem IsWeylHom.trans {C : CartanScheme I A} {a b c : A}
    {w₁ w₂ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (h₁ : IsWeylHom C a w₁ b) (h₂ : IsWeylHom C b w₂ c) :
    IsWeylHom C a (w₁.trans w₂) c := by
  induction h₂ with
  | id => exact h₁
  | step i _ ih => exact IsWeylHom.step i ih

/-- Every simple reflection `C.simpleReflection a i` is a Weyl morphism `a → C.reflectObj i a`. -/
theorem IsWeylHom.simpleReflection (C : CartanScheme I A) (a : A) (i : I) :
    IsWeylHom C a (C.simpleReflection a i) (C.reflectObj i a) := IsWeylHom.step i (IsWeylHom.id a)

/-- Weyl morphisms are closed under inversion (`LinearEquiv.symm`). -/
theorem IsWeylHom.symm {C : CartanScheme I A} {a b : A} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (h : IsWeylHom C a w b) : IsWeylHom C b w.symm a := by
  induction h with
  | id => exact IsWeylHom.id a
  | @step b' w' i _ ih =>
    have hstep : IsWeylHom C (C.reflectObj i b') (C.simpleReflection b' i) b' := by
      simpa using IsWeylHom.simpleReflection C (C.reflectObj i b') i
    simpa [LinearEquiv.symm_trans_apply] using hstep.trans ih

/-- Objects of the **Weyl groupoid** $\mathcal{W}(C)$ of a Cartan scheme `C`, carrying a
`CategoryTheory.Groupoid` structure with morphisms `{ w // IsWeylHom C x.obj w y.obj }`. -/
@[ext]
structure WeylObj (C : CartanScheme I A) where
  /-- The underlying chamber/object in `A`. -/
  obj : A

/-- The `CategoryTheory.Groupoid` structure on `WeylObj C`, with categorical composition
`Subtype.val (f ≫ g) = f.1.trans g.1` (`(f ≫ g) v = g (f v)`). -/
instance instGroupoidWeylObj (C : CartanScheme I A) : Groupoid (WeylObj C) where
  Hom x y := { w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) // IsWeylHom C x.obj w y.obj }
  id x := ⟨.refl ℤ (I → ℤ), .id x.obj⟩
  comp f g := ⟨f.val.trans g.val, f.property.trans g.property⟩
  inv f := ⟨f.val.symm, f.property.symm⟩
  id_comp _ := Subtype.ext (LinearEquiv.refl_trans _)
  comp_id _ := Subtype.ext (LinearEquiv.trans_refl _)
  assoc _ _ _ := Subtype.ext (LinearEquiv.trans_assoc _ _ _)
  inv_comp f := Subtype.ext (LinearEquiv.symm_trans_self f.val)
  comp_inv f := Subtype.ext (LinearEquiv.self_trans_symm f.val)

@[simp, grind =] theorem weylObj_id_val {C : CartanScheme I A} (x : WeylObj C) :
    Subtype.val (𝟙 x) = LinearEquiv.refl ℤ (I → ℤ) := rfl

@[simp, grind =] theorem weylObj_comp_val {C : CartanScheme I A} {x y z : WeylObj C}
    (f : x ⟶ y) (g : y ⟶ z) : Subtype.val (f ≫ g) = f.val.trans g.val := rfl

@[simp, grind =] theorem weylObj_groupoidInv_val {C : CartanScheme I A} {x y : WeylObj C}
    (f : x ⟶ y) : Subtype.val (Groupoid.inv f) = f.val.symm := rfl

@[simp, grind =] theorem weylObj_inv_val {C : CartanScheme I A} {x y : WeylObj C} (f : x ⟶ y) :
    Subtype.val (CategoryTheory.inv f) = f.val.symm := by rw [← Groupoid.inv_eq_inv]; rfl

/-- The generating morphism $s_i^a : a \to r_i(a)$ in the Weyl groupoid `WeylObj C`. -/
noncomputable def simpleWeylHom (C : CartanScheme I A) (a : A) (i : I) :
    (⟨a⟩ : WeylObj C) ⟶ (⟨C.reflectObj i a⟩ : WeylObj C) :=
  ⟨C.simpleReflection a i, IsWeylHom.simpleReflection C a i⟩

theorem simpleWeylHom_def (C : CartanScheme I A) (a : A) (i : I) :
    simpleWeylHom C a i = ⟨C.simpleReflection a i, IsWeylHom.simpleReflection C a i⟩ := rfl

@[simp, grind =] theorem simpleWeylHom_val (C : CartanScheme I A) (a : A) (i : I) :
    Subtype.val (simpleWeylHom C a i) = C.simpleReflection a i := rfl

/-- Composing `simpleWeylHom C a i` with `simpleWeylHom C (C.reflectObj i a) i` yields `eqToHom`. -/
theorem simpleWeylHom_comp_reflectObj (C : CartanScheme I A) (a : A) (i : I) :
    simpleWeylHom C a i ≫ simpleWeylHom C (C.reflectObj i a) i =
      eqToHom (congrArg WeylObj.mk (C.reflectObj_reflectObj i a).symm) := by
  apply Subtype.ext
  have hval : ∀ {x y : WeylObj C} (h : x = y), Subtype.val (eqToHom h) = .refl ℤ (I → ℤ) := by
    rintro x _ rfl; rfl
  rw [hval]; ext v; simp

/-- The categorical inverse of `simpleWeylHom C a i` equals `simpleWeylHom C (C.reflectObj i a) i`
composed with the involutive object identification `eqToHom`. -/
theorem inv_simpleWeylHom (C : CartanScheme I A) (a : A) (i : I) :
    CategoryTheory.inv (simpleWeylHom C a i) =
      simpleWeylHom C (C.reflectObj i a) i ≫
        eqToHom (congrArg WeylObj.mk (C.reflectObj_reflectObj i a)) :=
  IsIso.inv_eq_of_hom_inv_id (by
    rw [← Category.assoc, simpleWeylHom_comp_reflectObj, eqToHom_trans, eqToHom_refl])

/-- The underlying linear equivalence of `CategoryTheory.inv (simpleWeylHom C a i)` is
`C.simpleReflection a i`. -/
theorem inv_simpleWeylHom_val (C : CartanScheme I A) (a : A) (i : I) :
    Subtype.val (CategoryTheory.inv (simpleWeylHom C a i)) = C.simpleReflection a i := by simp

/-- Two chambers `a, b : A` lie in the same connected component of `C` if and only if there is a
morphism `⟨a⟩ ⟶ ⟨b⟩` in the Weyl groupoid `WeylObj C`. -/
theorem CartanScheme.sameComponent_iff_nonempty_hom {C : CartanScheme I A} {a b : A} :
    C.SameComponent a b ↔ Nonempty ((⟨a⟩ : WeylObj C) ⟶ ⟨b⟩) := by
  refine ⟨fun ⟨g, hg, hab⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · subst hab
    have hgen : ∀ x : A, Nonempty ((⟨x⟩ : WeylObj C) ⟶ ⟨g x⟩) :=
      Subgroup.closure_induction
        (fun p hp x ↦ by obtain ⟨i, rfl⟩ := hp; exact ⟨simpleWeylHom C x i⟩)
        (fun x ↦ ⟨𝟙 (⟨x⟩ : WeylObj C)⟩)
        (fun p₁ p₂ _ _ h₁ h₂ x ↦ by
          obtain ⟨f₂⟩ := h₂ x; obtain ⟨f₁⟩ := h₁ (p₂ x); exact ⟨f₂ ≫ f₁⟩)
        (fun p _ hp x ↦ by
          obtain ⟨f⟩ := hp (p⁻¹ x)
          exact ⟨Groupoid.inv (f ≫ eqToHom (congrArg WeylObj.mk (p.apply_symm_apply x)))⟩)
        hg
    exact hgen a
  · refine (show ∀ {x y : A} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)},
        IsWeylHom C x w y → C.SameComponent x y from fun hw ↦ ?_) f.property
    induction hw with
    | id => exact CartanScheme.SameComponent.refl C _
    | @step y' _ i _ ih => exact ih.trans (C.sameComponent_reflectObj i y')

/-- A Cartan scheme `C` on a finite index set `I` is connected if and only if `A` is nonempty and
every pair of objects in `WeylObj C` is linked by a Weyl morphism. -/
theorem CartanScheme.isConnected_iff_nonempty_and_nonempty_hom {C : CartanScheme I A} :
    C.IsConnected ↔ Nonempty A ∧ ∀ x y : WeylObj C, Nonempty (x ⟶ y) :=
  ⟨fun ⟨hne, hall⟩ ↦
      ⟨hne, fun x y ↦ CartanScheme.sameComponent_iff_nonempty_hom.mp (hall x.obj y.obj)⟩,
    fun ⟨hne, hall⟩ ↦
      ⟨hne, fun a b ↦ CartanScheme.sameComponent_iff_nonempty_hom.mpr (hall ⟨a⟩ ⟨b⟩)⟩⟩

/-- Group structure on the vertex automorphism type `(x ⟶ x)` at `x : WeylObj C`, with
multiplication `f * g = g ≫ f` (`Subtype.val (f * g) = f.1 * g.1`) matching operator composition. -/
instance instGroupWeylObjEndHom (C : CartanScheme I A) (x : WeylObj C) : Group (x ⟶ x) where
  mul f g := g ≫ f
  one := 𝟙 x
  inv := Groupoid.inv
  mul_assoc f g h := (Category.assoc h g f).symm
  one_mul := Category.comp_id
  mul_one := Category.id_comp
  inv_mul_cancel := Groupoid.comp_inv

theorem weylObj_end_one_val {C : CartanScheme I A} (x : WeylObj C) :
    Subtype.val (1 : x ⟶ x) = 1 := rfl

@[simp, grind =] theorem weylObj_end_mul_val {C : CartanScheme I A} {x : WeylObj C} (f g : x ⟶ x) :
    Subtype.val (f * g) = f.val * g.val := rfl

@[grind =] theorem weylObj_end_inv_val {C : CartanScheme I A} {x : WeylObj C} (f : x ⟶ x) :
    Subtype.val (f⁻¹ : x ⟶ x) = f.val⁻¹ := rfl

/-- On a constant Cartan scheme `CartanScheme.const A hM`, every simple reflection equals the
column reflection of `Mᵀ`. -/
theorem simpleReflection_const_eq [DecidableEq I] (A : Type*) {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) (a : A) (i : I) :
    (CartanScheme.const A hM).simpleReflection a i =
      Mᵀ.columnReflection hM.transpose_diag i :=
  (CartanScheme.const A hM).simpleReflection_def a i

/-- Every Weyl endomorphism on a one-object constant Cartan scheme belongs to
`Mᵀ.columnReflectionGroup (fun k ↦ hM.diag k)`. -/
theorem mem_columnReflectionGroup_of_isWeylHom_const_unit [DecidableEq I] {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : IsWeylHom (CartanScheme.const Unit hM) () w ()) :
    w ∈ Mᵀ.columnReflectionGroup (fun k ↦ hM.diag k) := by
  have hgen : ∀ a b : Unit, ∀ g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ),
      IsWeylHom (CartanScheme.const Unit hM) a g b →
        g ∈ Mᵀ.columnReflectionGroup (fun k ↦ hM.diag k) := by
    intro a b g hg; induction hg with
    | id => exact Subgroup.one_mem _
    | @step b' w' i _ ih =>
      rw [simpleReflection_const_eq Unit hM b' i]
      exact Subgroup.mul_mem _ (Mᵀ.columnReflection_mem_columnReflectionGroup _ i) ih
  exact hgen () () w hw

/-- Characterization of Weyl endomorphisms on a one-object constant Cartan scheme: `w` is a
morphism `() ⟶ ()` in `WeylObj (CartanScheme.const Unit hM)` iff `w` belongs to the subgroup
generated by the column reflections `Mᵀ.columnReflection hM.transpose_diag`. -/
theorem isWeylHom_const_unit_iff_mem_closure_columnReflection [DecidableEq I] {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
    IsWeylHom (CartanScheme.const Unit hM) () w () ↔
      w ∈ Subgroup.closure (Set.range (Mᵀ.columnReflection hM.transpose_diag)) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ Subgroup.closure_induction ?_ (IsWeylHom.id ())
    (fun _ _ _ _ hx hy ↦ hy.trans hx) (fun _ _ hx ↦ hx.symm) hw⟩
  · have hgen : ∀ a b : Unit, ∀ g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ),
        IsWeylHom (CartanScheme.const Unit hM) a g b →
          g ∈ Subgroup.closure (Set.range (Mᵀ.columnReflection hM.transpose_diag)) := by
      intro a b g hg; induction hg with
      | id => exact Subgroup.one_mem _
      | @step b' w' i _ ih =>
        rw [simpleReflection_const_eq Unit hM b' i]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih
    exact hgen () () w hw
  · rintro g ⟨i, rfl⟩
    have hsr : Mᵀ.columnReflection hM.transpose_diag i =
        (CartanScheme.const Unit hM).simpleReflection () i :=
      (simpleReflection_const_eq Unit hM () i).symm
    rw [hsr]; exact IsWeylHom.simpleReflection (CartanScheme.const Unit hM) () i

/-- **Classical Weyl-group recovery**: for any generalized Cartan matrix `M`, the vertex group at
`()` of `CartanScheme.const Unit hM` is canonically isomorphic via a `MulEquiv` to the subgroup
generated by the column reflections `Mᵀ.columnReflection hM.transpose_diag`. -/
def constUnitHomMulEquiv [DecidableEq I] {M : Matrix I I ℤ} (hM : M.IsGeneralizedCartan) :
    ((⟨()⟩ : WeylObj (CartanScheme.const Unit hM)) ⟶ ⟨()⟩) ≃*
      Subgroup.closure (Set.range (Mᵀ.columnReflection hM.transpose_diag)) where
  toFun f :=
    ⟨f.val, (isWeylHom_const_unit_iff_mem_closure_columnReflection hM f.val).mp f.property⟩
  invFun g :=
    ⟨g.val, (isWeylHom_const_unit_iff_mem_closure_columnReflection hM g.val).mpr g.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem constUnitHomMulEquiv_apply_val [DecidableEq I] {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan) (f : (⟨()⟩ : WeylObj (CartanScheme.const Unit hM)) ⟶ ⟨()⟩) :
    (constUnitHomMulEquiv hM f).val = f.val := rfl

@[simp, grind =] theorem constUnitHomMulEquiv_symm_apply_val [DecidableEq I] {M : Matrix I I ℤ}
    (hM : M.IsGeneralizedCartan)
    (g : Subgroup.closure (Set.range (Mᵀ.columnReflection hM.transpose_diag))) :
    ((constUnitHomMulEquiv hM).symm g).val = g.val := rfl

end WeylGroupoid

/-! ### 4. Generalized Root Families and Positive-Root Bijections -/
section RootFamily
variable {I A : Type*}

/-- Predicate asserting that every coordinate of `v : I → ℤ` is nonnegative. -/
def IsNonnegVec (v : I → ℤ) : Prop := ∀ i, 0 ≤ v i

theorem isNonnegVec_def (v : I → ℤ) : IsNonnegVec v = ∀ i, 0 ≤ v i := rfl

@[simp, grind =] theorem isNonnegVec_iff {v : I → ℤ} : IsNonnegVec v ↔ ∀ i, 0 ≤ v i := Iff.rfl

/-- The zero vector `0 : I → ℤ` has nonnegative coordinates. -/
theorem isNonnegVec_zero : IsNonnegVec (0 : I → ℤ) := fun _ ↦ le_rfl

/-- A vector `v : I → ℤ` such that both `v` and `-v` are nonnegative must be `0`. -/
theorem eq_zero_of_isNonnegVec_of_neg {v : I → ℤ} (hv : IsNonnegVec v) (hneg : IsNonnegVec (-v)) :
    v = 0 := by
  ext i; have h1 : 0 ≤ v i := hv i; have h2 : 0 ≤ -(v i) := hneg i; change v i = 0; omega

/-- The set of **positive roots** $\Delta^a_+ = \Delta^a \cap \mathbb{N}_0^I$ at object `a`. -/
def posRoots (Δ : A → Set (I → ℤ)) (a : A) : Set (I → ℤ) := { α ∈ Δ a | IsNonnegVec α }

theorem posRoots_def (Δ : A → Set (I → ℤ)) (a : A) :
    posRoots Δ a = { α ∈ Δ a | IsNonnegVec α } := rfl

@[simp, grind =] theorem mem_posRoots_iff {Δ : A → Set (I → ℤ)} {a : A} {α : I → ℤ} :
    α ∈ posRoots Δ a ↔ α ∈ Δ a ∧ IsNonnegVec α := Iff.rfl

/-- The positive roots `posRoots Δ a` form a subset of `Δ a`. -/
theorem posRoots_subset (Δ : A → Set (I → ℤ)) (a : A) : posRoots Δ a ⊆ Δ a := fun _ h ↦ h.1

variable [Fintype I]

/-- A family of subsets $\Delta : A \to \mathcal{P}(\mathbb{Z}^I)$ is a **generalized Weyl root
family** attached to a Cartan scheme `C` if $0 \notin \Delta^a$, every root is nonnegative or
nonpositive, $\Delta^a$ is symmetric under negation, $\Delta^a \cap \mathbb{Z}\alpha_i =
\{\pm\alpha_i\}$, $s_i^a(\Delta^a) = \Delta^{r_i(a)}$, and for $i \ne j$ and $m \in \mathbb{N}$,
$\alpha_j + m \alpha_i \in \Delta^a \iff m \le -C^a_{i,j}$. -/
def IsWeylRootFamily (C : CartanScheme I A) (Δ : A → Set (I → ℤ)) : Prop :=
  (∀ a, (0 : I → ℤ) ∉ Δ a) ∧ (∀ a, ∀ α ∈ Δ a, IsNonnegVec α ∨ IsNonnegVec (-α)) ∧
  (∀ a, ∀ α ∈ Δ a, -α ∈ Δ a) ∧ (∀ a i (n : ℤ), n • rootBasis i ∈ Δ a ↔ n = 1 ∨ n = -1) ∧
  (∀ a i, C.simpleReflection a i '' (Δ a) = Δ (C.reflectObj i a)) ∧
  ∀ a i j, i ≠ j → ∀ m : ℕ, rootBasis j + (m : ℤ) • rootBasis i ∈ Δ a ↔ (m : ℤ) ≤ -C.cartan a i j

theorem isWeylRootFamily_def (C : CartanScheme I A) (Δ : A → Set (I → ℤ)) :
    IsWeylRootFamily C Δ =
      ((∀ a, (0 : I → ℤ) ∉ Δ a) ∧ (∀ a, ∀ α ∈ Δ a, IsNonnegVec α ∨ IsNonnegVec (-α)) ∧
        (∀ a, ∀ α ∈ Δ a, -α ∈ Δ a) ∧ (∀ a i (n : ℤ), n • rootBasis i ∈ Δ a ↔ n = 1 ∨ n = -1) ∧
        (∀ a i, C.simpleReflection a i '' (Δ a) = Δ (C.reflectObj i a)) ∧
        ∀ a i j, i ≠ j → ∀ m : ℕ,
          rootBasis j + (m : ℤ) • rootBasis i ∈ Δ a ↔ (m : ℤ) ≤ -C.cartan a i j) := rfl

@[simp, grind =] theorem isWeylRootFamily_iff {C : CartanScheme I A} {Δ : A → Set (I → ℤ)} :
    IsWeylRootFamily C Δ ↔
      (∀ a, (0 : I → ℤ) ∉ Δ a) ∧ (∀ a, ∀ α ∈ Δ a, IsNonnegVec α ∨ IsNonnegVec (-α)) ∧
      (∀ a, ∀ α ∈ Δ a, -α ∈ Δ a) ∧ (∀ a i (n : ℤ), n • rootBasis i ∈ Δ a ↔ n = 1 ∨ n = -1) ∧
      (∀ a i, C.simpleReflection a i '' (Δ a) = Δ (C.reflectObj i a)) ∧
      ∀ a i j, i ≠ j → ∀ m : ℕ,
        rootBasis j + (m : ℤ) • rootBasis i ∈ Δ a ↔ (m : ℤ) ≤ -C.cartan a i j := Iff.rfl

namespace IsWeylRootFamily
variable {C : CartanScheme I A} {Δ : A → Set (I → ℤ)} (hΔ : IsWeylRootFamily C Δ)
include hΔ

/-- The zero vector `0 : I → ℤ` does not belong to `Δ a` in any generalized Weyl root family. -/
theorem zero_not_mem (a : A) : (0 : I → ℤ) ∉ Δ a := hΔ.1 a

/-- Every root `α ∈ Δ a` in a generalized Weyl root family is either nonnegative or nonpositive. -/
theorem nonneg_or_neg_nonneg (a : A) {α : I → ℤ} (hα : α ∈ Δ a) :
    IsNonnegVec α ∨ IsNonnegVec (-α) := hΔ.2.1 a α hα

/-- Every root set `Δ a` in a generalized Weyl root family is closed under negation. -/
theorem neg_mem (a : A) {α : I → ℤ} (hα : α ∈ Δ a) : -α ∈ Δ a := hΔ.2.2.1 a α hα

theorem zsmul_rootBasis_mem_iff (a : A) (i : I) (n : ℤ) :
    n • rootBasis i ∈ Δ a ↔ n = 1 ∨ n = -1 := hΔ.2.2.2.1 a i n

/-- The simple reflection `C.simpleReflection a i` maps `Δ a` onto `Δ (C.reflectObj i a)`. -/
theorem image_simpleReflection (a : A) (i : I) :
    C.simpleReflection a i '' (Δ a) = Δ (C.reflectObj i a) := hΔ.2.2.2.2.1 a i

theorem add_zsmul_rootBasis_mem_iff (a : A) {i j : I} (hij : i ≠ j) (m : ℕ) :
    rootBasis j + (m : ℤ) • rootBasis i ∈ Δ a ↔ (m : ℤ) ≤ -C.cartan a i j :=
  hΔ.2.2.2.2.2 a i j hij m

/-- Every root `α ∈ Δ a` in a generalized Weyl root family is nonzero. -/
theorem ne_zero_of_mem {a : A} {α : I → ℤ} (hα : α ∈ Δ a) : α ≠ 0 :=
  fun h0 ↦ hΔ.zero_not_mem a (h0 ▸ hα)

/-- Every simple root `rootBasis i` belongs to `Δ a`. -/
theorem rootBasis_mem (a : A) (i : I) : rootBasis i ∈ Δ a := by
  simpa using (hΔ.zsmul_rootBasis_mem_iff a i 1).mpr (Or.inl rfl)

/-- Every simple root `rootBasis i` belongs to `posRoots Δ a`. -/
theorem rootBasis_mem_posRoots (a : A) (i : I) : rootBasis i ∈ posRoots Δ a := by
  refine ⟨hΔ.rootBasis_mem a i, fun k ↦ ?_⟩; classical
  obtain rfl | hki := eq_or_ne k i <;> [simp; simp [rootBasis_of_ne hki]]

/-- Negation preserves membership in `Δ a`. -/
theorem neg_mem_iff (a : A) {α : I → ℤ} : -α ∈ Δ a ↔ α ∈ Δ a :=
  ⟨fun h ↦ neg_neg α ▸ hΔ.neg_mem a h, hΔ.neg_mem a⟩

/-- Every root in `Δ a` is either a positive root or the negative of a positive root. -/
theorem mem_iff_mem_posRoots_or_neg (a : A) {α : I → ℤ} :
    α ∈ Δ a ↔ α ∈ posRoots Δ a ∨ -α ∈ posRoots Δ a :=
  ⟨fun hα ↦ (hΔ.nonneg_or_neg_nonneg a hα).elim (fun h ↦ .inl ⟨hα, h⟩)
    (fun h ↦ .inr ⟨hΔ.neg_mem a hα, h⟩),
    fun h ↦ h.elim (·.1) fun hn ↦ (hΔ.neg_mem_iff a).mp hn.1⟩

/-- Decomposition $\Delta^a = \Delta^a_+ \cup (-\Delta^a_+)$ at every chamber $a \in A$. -/
theorem union_posRoots_neg_eq (a : A) :
    posRoots Δ a ∪ Neg.neg '' posRoots Δ a = Δ a := by
  ext α; rw [Set.mem_union, Set.mem_image, hΔ.mem_iff_mem_posRoots_or_neg a]
  refine or_congr_right ⟨fun ⟨β, hβ, hneg⟩ ↦ ?_, fun hneg ↦ ⟨-α, hneg, neg_neg α⟩⟩
  rw [← hneg, neg_neg]; exact hβ

/-- Positive roots `posRoots Δ a` and negative roots `Neg.neg '' posRoots Δ a` are disjoint. -/
theorem disjoint_posRoots_neg (a : A) :
    Disjoint (posRoots Δ a) (Neg.neg '' posRoots Δ a) := by
  refine Set.disjoint_left.mpr fun α hpos ⟨β, hβ, hneg⟩ ↦ ?_
  subst hneg; exact hΔ.ne_zero_of_mem hβ.1 (eq_zero_of_isNonnegVec_of_neg hβ.2 hpos.2)

theorem simpleReflection_mem_iff (a : A) (i : I) {α : I → ℤ} :
    C.simpleReflection a i α ∈ Δ (C.reflectObj i a) ↔ α ∈ Δ a := by
  rw [← hΔ.image_simpleReflection a i]
  refine ⟨fun ⟨β, hβ, hβeq⟩ ↦ ?_, fun hα ↦ ⟨α, hα, rfl⟩⟩
  have hinj := congrArg (C.simpleReflection a i) hβeq
  simp only [CartanScheme.simpleReflection_simpleReflection] at hinj; exact hinj ▸ hβ

private theorem image_of_isWeylHom {a b : A} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : IsWeylHom C a w b) : w '' (Δ a) = Δ b := by
  induction hw with
  | id => exact Set.image_id (Δ a)
  | @step b' w' i _ ih =>
    change (C.simpleReflection b' i ∘ w') '' (Δ a) = Δ (C.reflectObj i b')
    rw [Set.image_comp, ih, hΔ.image_simpleReflection b' i]

/-- Every morphism `f : x ⟶ y` in `WeylObj C` maps `Δ x.obj` onto `Δ y.obj`. -/
theorem image_weylHom {x y : WeylObj C} (f : x ⟶ y) :
    f.val '' (Δ x.obj) = Δ y.obj := hΔ.image_of_isWeylHom f.property

/-- If $\alpha \in \Delta^a_+ \setminus \{\alpha_i\}$, then $s_i^a(\alpha)$ remains in
$\Delta^{r_i(a)}_+$ and satisfies $s_i^a(\alpha) \ne \alpha_i$. -/
theorem simpleReflection_mem_posRoots_of_ne {a : A} {i : I} {α : I → ℤ}
    (hα : α ∈ posRoots Δ a) (hne : α ≠ rootBasis i) :
    C.simpleReflection a i α ∈ posRoots Δ (C.reflectObj i a) ∧
      C.simpleReflection a i α ≠ rootBasis i := by
  have hmem : C.simpleReflection a i α ∈ Δ (C.reflectObj i a) :=
    (hΔ.simpleReflection_mem_iff a i).mpr hα.1
  have hne' : C.simpleReflection a i α ≠ rootBasis i := fun heq ↦ by
    have h1 := congrArg (C.simpleReflection a i) heq
    simp only [CartanScheme.simpleReflection_simpleReflection,
      CartanScheme.simpleReflection_rootBasis_self] at h1
    have hi : α i = -1 := by simpa using congr_fun h1 i
    have h0 : 0 ≤ α i := hα.2 i; omega
  refine ⟨⟨hmem, ?_⟩, hne'⟩
  rcases hΔ.nonneg_or_neg_nonneg (C.reflectObj i a) hmem with hpos | hneg
  · exact hpos
  exfalso
  have hzero_ne : ∀ k : I, k ≠ i → α k = 0 := fun k hki ↦ by
    have hk := hneg k; rw [Pi.neg_apply, C.simpleReflection_apply_of_ne a hki] at hk
    exact le_antisymm (by omega) (hα.2 k)
  have hα_eq : α = α i • rootBasis i := by
    ext k; classical
    obtain rfl | hki := eq_or_ne k i <;> [simp; simp [hzero_ne k hki, rootBasis_of_ne hki]]
  rcases (hΔ.zsmul_rootBasis_mem_iff a i (α i)).mp (hα_eq ▸ hα.1) with h1 | hm1
  · exact hne (by rw [hα_eq, h1, one_smul])
  · have h0 : 0 ≤ α i := hα.2 i; omega

/-- Explicit bijection between `posRoots Δ a \ {rootBasis i}` and
`posRoots Δ (C.reflectObj i a) \ {rootBasis i}` induced by the simple reflection $s_i^a$. -/
noncomputable def posRootsDiffEquiv (a : A) (i : I) :
    ↑(posRoots Δ a \ {rootBasis i}) ≃ ↑(posRoots Δ (C.reflectObj i a) \ {rootBasis i}) where
  toFun α := ⟨C.simpleReflection a i α.val,
    let h := hΔ.simpleReflection_mem_posRoots_of_ne α.property.1 α.property.2; ⟨h.1, h.2⟩⟩
  invFun β := ⟨C.simpleReflection (C.reflectObj i a) i β.val, by
    have h := hΔ.simpleReflection_mem_posRoots_of_ne (a :=
      C.reflectObj i a) β.property.1 β.property.2
    rw [C.reflectObj_reflectObj i a] at h; exact ⟨h.1, h.2⟩⟩
  left_inv α := by ext; simp
  right_inv β := by ext; simp

@[simp, grind =] theorem posRootsDiffEquiv_apply_coe (a : A) (i : I)
    (α : ↑(posRoots Δ a \ {rootBasis i})) :
    (hΔ.posRootsDiffEquiv a i α : I → ℤ) = C.simpleReflection a i α.val := rfl

@[simp, grind =] theorem posRootsDiffEquiv_symm_apply_coe (a : A) (i : I)
    (β : ↑(posRoots Δ (C.reflectObj i a) \ {rootBasis i})) :
    ((hΔ.posRootsDiffEquiv a i).symm β : I → ℤ) = C.simpleReflection a i β.val := by
  change C.simpleReflection (C.reflectObj i a) i β.val = _; rw [C.simpleReflection_reflectObj a i]

/-- Explicit bijection `posRoots Δ a ≃ posRoots Δ (C.reflectObj i a)` fixing `rootBasis i` and
acting as `C.simpleReflection a i` on all other positive roots. -/
noncomputable def posRootsSimpleEquiv (a : A) (i : I) :
    ↑(posRoots Δ a) ≃ ↑(posRoots Δ (C.reflectObj i a)) := by
  classical
  exact
    { toFun := fun α ↦
        if h : α.val =
          rootBasis i then ⟨rootBasis i, hΔ.rootBasis_mem_posRoots (C.reflectObj i a) i⟩
        else ⟨(hΔ.posRootsDiffEquiv a i ⟨α.val, α.property, h⟩).val,
          (hΔ.posRootsDiffEquiv a i ⟨α.val, α.property, h⟩).property.1⟩
      invFun := fun β ↦
        if h : β.val = rootBasis i then ⟨rootBasis i, hΔ.rootBasis_mem_posRoots a i⟩
        else ⟨((hΔ.posRootsDiffEquiv a i).symm ⟨β.val, β.property, h⟩).val,
          ((hΔ.posRootsDiffEquiv a i).symm ⟨β.val, β.property, h⟩).property.1⟩
      left_inv := fun α ↦ by
        apply Subtype.ext; by_cases h : α.val = rootBasis i
        · simp [h]
        · have hne : (hΔ.posRootsDiffEquiv a i ⟨α.val, α.property, h⟩).val ≠ rootBasis i :=
            (hΔ.posRootsDiffEquiv a i ⟨α.val, α.property, h⟩).property.2
          simp only [dite_eq_right h, dite_eq_right hne]
          exact congrArg Subtype.val ((hΔ.posRootsDiffEquiv a i).left_inv ⟨α.val, α.property, h⟩)
      right_inv := fun β ↦ by
        apply Subtype.ext; by_cases h : β.val = rootBasis i
        · simp [h]
        · have hne : ((hΔ.posRootsDiffEquiv a i).symm ⟨β.val, β.property, h⟩).val ≠ rootBasis i :=
            ((hΔ.posRootsDiffEquiv a i).symm ⟨β.val, β.property, h⟩).property.2
          simp only [dite_eq_right h, dite_eq_right hne]
          exact congrArg Subtype.val ((hΔ.posRootsDiffEquiv a i).right_inv ⟨β.val, β.property, h⟩) }

@[simp] theorem posRootsSimpleEquiv_apply_rootBasis (a : A) (i : I) :
    (hΔ.posRootsSimpleEquiv a i ⟨rootBasis i, hΔ.rootBasis_mem_posRoots a i⟩ : I → ℤ) =
      rootBasis i := by classical simp [posRootsSimpleEquiv]

/-- On any positive root `α ≠ rootBasis i`, `hΔ.posRootsSimpleEquiv a i` acts as
`C.simpleReflection a i`. -/
theorem posRootsSimpleEquiv_apply_of_ne (a : A) (i : I) (α : ↑(posRoots Δ a))
    (hne : α.val ≠ rootBasis i) :
    (hΔ.posRootsSimpleEquiv a i α : I → ℤ) = C.simpleReflection a i α.val := by
  classical simp [posRootsSimpleEquiv, hne]

/-- Every Weyl morphism `IsWeylHom C a w b` witnesses a bijection between `posRoots Δ a` and
`posRoots Δ b`. -/
theorem nonempty_posRootsEquiv_of_isWeylHom {a b : A} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : IsWeylHom C a w b) : Nonempty (↑(posRoots Δ a) ≃ ↑(posRoots Δ b)) := by
  induction hw with
  | id => exact ⟨Equiv.refl _⟩
  | @step b' w' i _ ih => obtain ⟨e⟩ := ih; exact ⟨e.trans (hΔ.posRootsSimpleEquiv b' i)⟩

/-- Every morphism `f : x ⟶ y` in `WeylObj C` induces `posRoots Δ x.obj ≃ posRoots Δ y.obj`. -/
noncomputable def posRootsEquivOfHom {x y : WeylObj C} (f : x ⟶ y) :
    ↑(posRoots Δ x.obj) ≃ ↑(posRoots Δ y.obj) :=
  Classical.choice (nonempty_posRootsEquiv_of_isWeylHom hΔ f.property)

/-- The cardinality `Nat.card (posRoots Δ x.obj)` is constant along connected components of
`WeylObj C`. -/
theorem natCard_posRoots_eq_of_hom {x y : WeylObj C} (f : x ⟶ y) :
    Nat.card (posRoots Δ x.obj) = Nat.card (posRoots Δ y.obj) :=
  Nat.card_congr (posRootsEquivOfHom hΔ f)

/-- Positive-root sets at chambers in the same connected component of `C` are in bijection. -/
theorem nonempty_posRootsEquiv_of_sameComponent {a b : A} (hab : C.SameComponent a b) :
    Nonempty (↑(posRoots Δ a) ≃ ↑(posRoots Δ b)) := by
  obtain ⟨f⟩ := CartanScheme.sameComponent_iff_nonempty_hom.mp hab
  exact ⟨posRootsEquivOfHom hΔ f⟩

/-- `Nat.card (posRoots Δ a)` is constant across chambers in the same connected component of `C`. -/
theorem natCard_posRoots_eq_of_sameComponent {a b : A} (hab : C.SameComponent a b) :
    Nat.card (posRoots Δ a) = Nat.card (posRoots Δ b) := by
  obtain ⟨e⟩ := nonempty_posRootsEquiv_of_sameComponent hΔ hab
  exact Nat.card_congr e

end IsWeylRootFamily
end RootFamily

/-! ### 5. Heckenberger's 5-Chamber, 5-Positive-Root Non-Cartan Rank-2 Witness -/
section NonCartanRankTwoWitness

/-- Chamber involutions $r_0 = (1\; 2)(3\; 4)$ ($r_0(0) = 0$) and $r_1 = (0\; 1)(2\; 3)$
($r_1(4) = 4$) of Heckenberger's $5$-chamber Cartan scheme on `Fin 5`. -/
def nonCartanReflect : Fin 2 → Fin 5 → Fin 5
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 4 | 0, 4 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 4

/-- Off-diagonal entry pairs $(C^a_{0,1}, C^a_{1,0})$ for `a : Fin 5` in Heckenberger's scheme. -/
def nonCartanOffDiag : Fin 5 → ℤ × ℤ
  | 0 => (-3, -1) | 1 => (-2, -1) | 2 => (-2, -2) | 3 => (-1, -2) | 4 => (-1, -3)

/-- Generalized Cartan matrices $C^0 = G_2$, $C^1 = B_2$,
$C^2 = \begin{psmallmatrix} 2 & -2 \\ -2 & 2 \end{psmallmatrix}$, $C^3 = C_2$, and
$C^4 = G_2^{\mathsf{T}}$ of Heckenberger's $5$-chamber Cartan scheme. -/
def nonCartanMatrix (a : Fin 5) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if i = 0 then (nonCartanOffDiag a).1 else (nonCartanOffDiag a).2

/-- **Heckenberger's rank-$2$, $5$-chamber non-Cartan scheme** on `Fin 5`, with involutions
$r_0 = (1\; 2)(3\; 4)$, $r_1 = (0\; 1)(2\; 3)$ and chamber matrices $G_2$, $B_2$,
$\begin{psmallmatrix} 2 & -2 \\ -2 & 2 \end{psmallmatrix}$, $C_2$, and $G_2^{\mathsf{T}}$. -/
def nonCartanScheme : CartanScheme (Fin 2) (Fin 5) where
  reflectObj := nonCartanReflect
  cartan := nonCartanMatrix
  reflectObj_involutive i a := by fin_cases i <;> fin_cases a <;> rfl
  isGeneralizedCartan a :=
    ⟨fun i ↦ by fin_cases a <;> fin_cases i <;> decide,
      fun i j hij ↦ by
        fin_cases a <;> fin_cases i <;> fin_cases j <;>
          (try exact False.elim (hij rfl)) <;> decide,
      fun i j ↦ by fin_cases a <;> fin_cases i <;> fin_cases j <;> decide⟩
  cartan_reflectObj_row a i j := by fin_cases a <;> fin_cases i <;> fin_cases j <;> decide

/-- Chamber `0` of `nonCartanScheme` carries the $G_2$ Cartan matrix. -/
theorem nonCartanScheme_cartan_zero : nonCartanScheme.cartan 0 = CartanMatrix.G₂ :=
  Matrix.ext <| Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 (by decide),
    Fin.forall_fin_two.2 (by decide)⟩

/-- Chamber `1` of `nonCartanScheme` carries the $B_2$ Cartan matrix. -/
theorem nonCartanScheme_cartan_one : nonCartanScheme.cartan 1 = CartanMatrix.B 2 :=
  Matrix.ext <| Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 (by decide),
    Fin.forall_fin_two.2 (by decide)⟩

/-- Chamber `3` of `nonCartanScheme` carries the $C_2$ Cartan matrix. -/
theorem nonCartanScheme_cartan_three : nonCartanScheme.cartan 3 = CartanMatrix.C 2 :=
  Matrix.ext <| Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 (by decide),
    Fin.forall_fin_two.2 (by decide)⟩

/-- Chamber `4` of `nonCartanScheme` carries the transposed $G_2^{\mathsf{T}}$ Cartan matrix. -/
theorem nonCartanScheme_cartan_four : nonCartanScheme.cartan 4 = CartanMatrix.G₂ᵀ :=
  Matrix.ext <| Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 (by decide),
    Fin.forall_fin_two.2 (by decide)⟩

/-- `nonCartanScheme` is genuinely non-standard (`cartan 0 ≠ cartan 1`). -/
theorem not_isStandard_nonCartanScheme : ¬ nonCartanScheme.IsStandard := fun hstd ↦ by
  have h01 : nonCartanMatrix 0 0 1 = nonCartanMatrix 1 0 1 := congr_fun (congr_fun (hstd 0 1) 0) 1
  revert h01; decide

/-- Chamber `2` of `nonCartanScheme` carries the singular affine matrix
$\begin{pmatrix} 2 & -2 \\ -2 & 2 \end{pmatrix}$, which is not a finite-type Cartan matrix. -/
theorem not_isFiniteCartan_nonCartanScheme_two : ¬ (nonCartanScheme.cartan 2).IsFiniteCartan := by
  intro hfin; have hdet : (nonCartanMatrix 2).det = 0 := by rw [Matrix.det_fin_two]; decide
  exact hfin.det_pos.ne' hdet

private theorem nonempty_hom_zero_to_all (b : Fin 5) :
    Nonempty ((⟨0⟩ : WeylObj nonCartanScheme) ⟶ ⟨b⟩) := by
  have h01 := simpleWeylHom nonCartanScheme 0 1
  have h12 := simpleWeylHom nonCartanScheme 1 0
  have h23 := simpleWeylHom nonCartanScheme 2 1
  have h34 := simpleWeylHom nonCartanScheme 3 0
  fin_cases b <;> [exact ⟨𝟙 _⟩; exact ⟨h01⟩; exact ⟨h01 ≫ h12⟩; exact ⟨h01 ≫ h12 ≫ h23⟩;
    exact ⟨h01 ≫ h12 ≫ h23 ≫ h34⟩]

/-- The Weyl groupoid `WeylObj nonCartanScheme` is connected: every pair of chambers is linked by
a Weyl morphism. -/
theorem nonempty_hom_nonCartanScheme (x y : WeylObj nonCartanScheme) : Nonempty (x ⟶ y) := by
  obtain ⟨fa⟩ := nonempty_hom_zero_to_all x.obj; obtain ⟨fb⟩ := nonempty_hom_zero_to_all y.obj
  exact ⟨Groupoid.inv fa ≫ fb⟩

/-- Heckenberger's `5`-chamber rank-`2` Cartan scheme `nonCartanScheme` is connected. -/
theorem isConnected_nonCartanScheme : nonCartanScheme.IsConnected :=
  CartanScheme.isConnected_iff_nonempty_and_nonempty_hom.mpr ⟨⟨0⟩, nonempty_hom_nonCartanScheme⟩

/-- Two-coordinate integer vector constructor `(x, y) : Fin 2 → ℤ`. -/
def vec2 (x y : ℤ) : Fin 2 → ℤ := ![x, y]

/-- Explicit `Finset` of the `5` positive roots at each chamber `a : Fin 5` of Heckenberger's
rank-$2$ non-Cartan root system. -/
def nonCartanPosFinset : Fin 5 → Finset (Fin 2 → ℤ)
  | 0 => {vec2 1 0, vec2 0 1, vec2 1 1, vec2 2 1, vec2 3 1}
  | 1 => {vec2 1 0, vec2 0 1, vec2 1 1, vec2 2 1, vec2 3 2}
  | 2 => {vec2 1 0, vec2 0 1, vec2 1 1, vec2 2 1, vec2 1 2}
  | 3 => {vec2 1 0, vec2 0 1, vec2 1 1, vec2 1 2, vec2 2 3}
  | 4 => {vec2 1 0, vec2 0 1, vec2 1 1, vec2 1 2, vec2 1 3}

/-- Explicit `Finset` of all `10` roots at each chamber `a : Fin 5` of Heckenberger's rank-$2$
non-Cartan root system. -/
def nonCartanRootFinset (a : Fin 5) : Finset (Fin 2 → ℤ) :=
  nonCartanPosFinset a ∪ (nonCartanPosFinset a).image Neg.neg

/-- **Heckenberger's $5$-positive-root family** on `Fin 5` attached to `nonCartanScheme`, with
positive roots $\Delta^0_+ = \{(1,0),(0,1),(1,1),(2,1),(3,1)\}$,
$\Delta^1_+ = \{(1,0),(0,1),(1,1),(2,1),(3,2)\}$,
$\Delta^2_+ = \{(1,0),(0,1),(1,1),(2,1),(1,2)\}$,
$\Delta^3_+ = \{(1,0),(0,1),(1,1),(1,2),(2,3)\}$, and
$\Delta^4_+ = \{(1,0),(0,1),(1,1),(1,2),(1,3)\}$ together with their negatives. -/
def nonCartanRootFamily (a : Fin 5) : Set (Fin 2 → ℤ) := (nonCartanRootFinset a : Set (Fin 2 → ℤ))

private theorem rootBasis_fin2_eq (i : Fin 2) :
    (rootBasis i : Fin 2 → ℤ) = if i = 0 then vec2 1 0 else vec2 0 1 := by
  ext k; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
    [simp [vec2]; (rw [rootBasis_of_ne (by decide : (1 : Fin 2) ≠ 0)]; rfl);
      (rw [rootBasis_of_ne (by decide : (0 : Fin 2) ≠ 1)]; rfl); simp [vec2]]

private def nonCartanReflectVec (a : Fin 5) (i : Fin 2) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  if i = 0 then vec2 (v 0 - (nonCartanMatrix a 0 0 * v 0 + nonCartanMatrix a 0 1 * v 1)) (v 1)
  else vec2 (v 0) (v 1 - (nonCartanMatrix a 1 0 * v 0 + nonCartanMatrix a 1 1 * v 1))

private theorem simpleReflection_nonCartanScheme_eq (a : Fin 5) (i : Fin 2) (v : Fin 2 → ℤ) :
    nonCartanScheme.simpleReflection a i v = nonCartanReflectVec a i v := by
  ext k; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · simp [nonCartanReflectVec, vec2, Fin.sum_univ_two, nonCartanScheme]
  · rw [nonCartanScheme.simpleReflection_apply_of_ne a (by decide : (1 : Fin 2) ≠ 0) v]; rfl
  · rw [nonCartanScheme.simpleReflection_apply_of_ne a (by decide : (0 : Fin 2) ≠ 1) v]; rfl
  · simp [nonCartanReflectVec, vec2, Fin.sum_univ_two, nonCartanScheme]

private theorem nonCartanPosFinset_bounds (a : Fin 5) {v : Fin 2 → ℤ}
    (hv : v ∈ nonCartanPosFinset a) : 0 ≤ v 0 ∧ v 0 ≤ 3 ∧ 0 ≤ v 1 ∧ v 1 ≤ 3 := by
  revert v hv; fin_cases a <;> decide

private theorem zsmul_vec2_mem_nonCartanRootFamily_iff (a : Fin 5) (i : Fin 2) (n : ℤ) :
    n • rootBasis i ∈ nonCartanRootFamily a ↔ n = 1 ∨ n = -1 := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ ?_⟩
  · simp only [nonCartanRootFamily, nonCartanRootFinset, Finset.coe_union, Finset.coe_image,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hmem
    have hcoord : ∀ u ∈ nonCartanPosFinset a, u (1 - i) = 0 → u i = 1 := by
      fin_cases i <;> fin_cases a <;> decide
    have hni : (n • rootBasis i) i = n ∧ (n • rootBasis i) (1 - i) = 0 := by
      rw [rootBasis_fin2_eq]; fin_cases i <;> simp [vec2]
    rcases hmem with hpos | ⟨β, hβ, hneg⟩
    · exact .inl (hni.1 ▸ hcoord _ hpos hni.2)
    · have hβ0 : β (1 - i) = 0 := by
        have := congr_fun hneg (1 - i); simp only [Pi.neg_apply, hni.2] at this; omega
      have := congr_fun hneg i; simp only [Pi.neg_apply, hni.1, hcoord β hβ hβ0] at this
      exact .inr (by omega)
  · rcases h with rfl | rfl <;> rw [rootBasis_fin2_eq, nonCartanRootFamily, Finset.mem_coe] <;>
      (fin_cases i <;> fin_cases a <;> decide)

private theorem not_mem_nonCartanRootFinset_of_coord_gt (a : Fin 5) {v : Fin 2 → ℤ}
    (h : (3 < v 0 ∧ 0 < v 1) ∨ (0 < v 0 ∧ 3 < v 1)) : v ∉ nonCartanRootFinset a := by
  intro hmem
  have hmem' : v ∈ (nonCartanRootFinset a : Set (Fin 2 → ℤ)) := Finset.mem_coe.mpr hmem
  simp only [nonCartanRootFinset, Finset.coe_union, Finset.coe_image, Set.mem_union,
    Set.mem_image, Finset.mem_coe] at hmem'
  rcases hmem' with hpos | ⟨β, hβ, hneg⟩
  · obtain ⟨_, hu0, _, hu1⟩ := nonCartanPosFinset_bounds a hpos; omega
  · obtain ⟨hβ0, _, hβ1⟩ := nonCartanPosFinset_bounds a hβ
    have hv0 := congr_fun hneg 0; have hv1 := congr_fun hneg 1
    simp only [Pi.neg_apply] at hv0 hv1; omega

/-- `nonCartanRootFamily` satisfies all six axioms of a generalized Weyl root family over
`nonCartanScheme`. -/
theorem isWeylRootFamily_nonCartanRootFamily :
    IsWeylRootFamily nonCartanScheme nonCartanRootFamily := by
  refine ⟨?_, ?_, ?_, zsmul_vec2_mem_nonCartanRootFamily_iff, ?_, ?_⟩
  · intro a; rw [nonCartanRootFamily, Finset.mem_coe]; fin_cases a <;> decide
  · intro a α hα
    simp only [nonCartanRootFamily, nonCartanRootFinset, Finset.coe_union, Finset.coe_image,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hα
    rcases hα with hpos | ⟨β, hβ, rfl⟩
    · left; intro k; revert α k; fin_cases a <;> decide
    · right; rw [neg_neg]; intro k; revert β k; fin_cases a <;> decide
  · intro a α hα
    simp only [nonCartanRootFamily, nonCartanRootFinset, Finset.coe_union, Finset.coe_image,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hα ⊢
    exact hα.elim (fun hpos ↦ .inr ⟨α, hpos, rfl⟩) fun ⟨β, hβ, h⟩ ↦ h ▸ (neg_neg β).symm ▸ .inl hβ
  · intro a i
    have hfun : (nonCartanScheme.simpleReflection a i : (Fin 2 → ℤ) → (Fin 2 → ℤ)) =
        nonCartanReflectVec a i := funext (simpleReflection_nonCartanScheme_eq a i)
    have himg : (nonCartanRootFinset a).image (nonCartanReflectVec a i) =
        nonCartanRootFinset (nonCartanReflect i a) := by fin_cases a <;> fin_cases i <;> decide
    rw [hfun, nonCartanRootFamily, nonCartanRootFamily, ← Finset.coe_image, himg]; rfl
  · intro a i j hij m
    have hstr : rootBasis j + (m : ℤ) • rootBasis i =
        if i = 0 then vec2 m 1 else vec2 1 m := by
      ext k; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
        (try exact False.elim (hij rfl)) <;>
        (rw [rootBasis_fin2_eq, rootBasis_fin2_eq];
          rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [vec2])
    rw [hstr, nonCartanRootFamily, Finset.mem_coe]
    rcases le_or_gt m 4 with hm4 | hm4
    · change (if i = 0 then vec2 m 1 else vec2 1 m) ∈ nonCartanRootFinset a ↔
        (m : ℤ) ≤ -nonCartanMatrix a i j
      interval_cases m <;> (fin_cases i <;> fin_cases j <;>
        (try exact False.elim (hij rfl)) <;> fin_cases a <;> decide)
    · refine ⟨fun hmem ↦ False.elim (not_mem_nonCartanRootFinset_of_coord_gt a ?_ hmem),
        fun hle ↦ ?_⟩
      · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · exact .inl ⟨by simp [vec2]; omega, by simp [vec2]⟩
        · exact .inr ⟨by simp [vec2], by simp [vec2]; omega⟩
      · change (m : ℤ) ≤ -nonCartanMatrix a i j at hle
        have hc : -nonCartanMatrix a i j ≤ 3 := by
          fin_cases i <;> fin_cases j <;> fin_cases a <;> decide
        omega

/-- The set of positive roots at chamber `a : Fin 5` of `nonCartanRootFamily` coincides with
`nonCartanPosFinset a`. -/
theorem posRoots_nonCartanRootFamily_eq (a : Fin 5) :
    posRoots nonCartanRootFamily a = (nonCartanPosFinset a : Set (Fin 2 → ℤ)) := by
  ext α
  simp only [posRoots, nonCartanRootFamily, nonCartanRootFinset, IsNonnegVec, Set.mem_ofPred_eq,
    Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨h, hnonneg⟩ ↦ ?_, fun hmem ↦ ⟨Or.inl hmem, ?_⟩⟩
  · rcases h with hmem | ⟨β, hβ, rfl⟩
    · exact hmem
    · exfalso; have h0 : 0 ≤ (-β) 0 := hnonneg 0; have h1 : 0 ≤ (-β) 1 := hnonneg 1
      revert β; fin_cases a <;> decide
  · revert α; fin_cases a <;> decide

/-- Every chamber `a : Fin 5` of Heckenberger's non-Cartan rank-$2$ root family has `5` positive
roots (`|Δ^a_+| = 5`). -/
theorem natCard_posRoots_nonCartanRootFamily (a : Fin 5) :
    Nat.card (posRoots nonCartanRootFamily a) = 5 := by
  have hcard : (nonCartanPosFinset a).card = 5 := by fin_cases a <;> decide
  rw [posRoots_nonCartanRootFamily_eq a, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]

/-- Every chamber `a : Fin 5` of Heckenberger's non-Cartan rank-$2$ root family has `10` roots
(`|Δ^a| = 10`). -/
theorem natCard_nonCartanRootFamily (a : Fin 5) :
    Nat.card (nonCartanRootFamily a) = 10 := by
  have hcard : (nonCartanRootFinset a).card = 10 := by fin_cases a <;> decide
  rw [nonCartanRootFamily, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]

/-- Negative witness for `IsWeylRootFamily`: the empty set family `fun _ ↦ ∅` fails to be a
generalized Weyl root family over `nonCartanScheme` because simple roots are missing. -/
theorem not_isWeylRootFamily_empty :
    ¬ IsWeylRootFamily nonCartanScheme (fun _ ↦ (∅ : Set (Fin 2 → ℤ))) :=
  fun h ↦ h.rootBasis_mem 0 0

end NonCartanRankTwoWitness
end NicholsAlgebra
end
