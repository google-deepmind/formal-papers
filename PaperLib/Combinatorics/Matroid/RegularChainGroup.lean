/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Regular Chain Groups, Primitive Chains, and Group-Valued Chain Groups

Theory (under standard Lean axioms) of integer chain groups (`Matrix.chainGroup`,
`Matrix.orthoChainGroup`, `Matrix.rowSpanChainGroup`), regular chain groups
(`Matroid.IsRegularChainGroup`, `Matroid.chainGroupMatroid`), totally unimodular basis reduction
(`Matrix.fundChain`), Tutte's elementary and primitive chains (`Matroid.IsElementaryChain`,
`Matroid.IsPrimitiveChain`), group-valued $A$-chain groups (`Matroid.groupChainSubgroup`,
Arrowsmith--Jaeger orthogonality), minor permanence (`Matroid.deleteElemChainGroup`,
`Matroid.contractElemChainGroup`), and concrete non-vacuity and sharpness witnesses.

## Main declarations

- Matrix chain groups & TU pivoting: `Matrix.chainGroup`, `Matrix.rowSpanChainGroup`,
  `Matrix.orthoChainGroup`, `Matrix.IsTotallyUnimodular.inv_mul_isTotallyUnimodular`,
  `Matrix.fundChain`, `Matrix.IsTotallyUnimodular.exists_reduced_basis_matrix`,
  `Matrix.IsTotallyUnimodular.orthoChainGroup_eq_rowSpanChainGroup`.
- Regular chain groups, circuits & $A$-chains: `Matroid.chainGroupOrtho`,
  `Matroid.IsRegularChainGroup`, `Matroid.chainGroupMatroid`,
  `Matroid.IsRegular.of_isRegularChainGroup`, `Matroid.IsElementaryChain`,
  `Matroid.IsPrimitiveChain`, `Matroid.IsRegularChainGroup.chainGroupMatroid_isCircuit_iff`,
  `Matroid.IsRegularChainGroup.closure_isPrimitiveChain_eq`, `Matroid.groupChainSubgroup`,
  `Matroid.IsRegularChainGroup.mem_groupChainSubgroup_iff`.
- Minors: `Matroid.deleteElemChainGroup`, `Matroid.contractElemChainGroup`,
  `Matroid.IsRegularChainGroup.deleteElem`, `Matroid.IsRegularChainGroup.contractElem`.

## References

* Houshan Fu, *Polynomials counting group colorings in graphs*, arXiv:2409.12404 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Function Matrix

private lemma mul_hasFiniteSupport_left {α : Type*} {g f : α → ℤ}
    (hg : (Function.support g).Finite) : (fun e ↦ g e * f e).HasFiniteSupport :=
  hg.subset fun _ he ↦ (mul_ne_zero_iff.mp he).1

private lemma mul_hasFiniteSupport_right {α : Type*} {g f : α → ℤ}
    (hf : (Function.support f).Finite) : (fun e ↦ g e * f e).HasFiniteSupport :=
  hf.subset fun _ he ↦ (mul_ne_zero_iff.mp he).2

private lemma indicator_mul_eq_of_support_subset {α : Type*} {E : Set α} {u f : α → ℤ}
    (hf : Function.support f ⊆ E) : (fun e ↦ E.indicator u e * f e) = fun e ↦ u e * f e := by
  classical
  exact funext fun e ↦ if he : e ∈ E then by simp [he]
    else by simp [Function.notMem_support.mp fun hs ↦ he (hf hs)]

private def mkOrthoGroup {α : Type*} (E : Set α) (N : AddSubgroup (α → ℤ)) :
    AddSubgroup (α → ℤ) where
  carrier := {g : α → ℤ | Function.support g ⊆ E ∧ (Function.support g).Finite ∧
    ∀ f ∈ N, ∑ᶠ e : α, g e * f e = 0}
  zero_mem' := ⟨by simp, by simp, fun _ _ ↦ by simp⟩
  add_mem' {g₁ g₂} hg₁ hg₂ := ⟨(Function.support_add g₁ g₂).trans (union_subset hg₁.1 hg₂.1),
    (hg₁.2.1.union hg₂.2.1).subset (Function.support_add g₁ g₂), fun f hf ↦ by
      simp_rw [Pi.add_apply, add_mul]
      rw [finsum_add_distrib (mul_hasFiniteSupport_left hg₁.2.1)
        (mul_hasFiniteSupport_left hg₂.2.1), hg₁.2.2 f hf, hg₂.2.2 f hf, add_zero]⟩
  neg_mem' {g} hg := ⟨(Function.support_neg g).symm ▸ hg.1,
    (Function.support_neg g).symm ▸ hg.2.1, fun f hf ↦ by
      simp_rw [Pi.neg_apply, neg_mul, finsum_neg_distrib, hg.2.2 f hf, neg_zero]⟩

/-! ### 1. Matrix Chain Groups and Row-Span Orthogonal Complements -/

namespace Matrix

section MatrixChainGroup

variable {m α : Type*}

/-- The integer chain group of `U : Matrix m α ℤ` on ground set `E : Set α`, consisting of
finitely supported integer functions `f : α → ℤ` with support contained in `E` satisfying
`∑ᶠ e, U i e * f e = 0` for every row `i : m`. -/
def chainGroup (U : Matrix m α ℤ) (E : Set α) : AddSubgroup (α → ℤ) where
  carrier := {f : α → ℤ | Function.support f ⊆ E ∧ (Function.support f).Finite ∧
    ∀ i : m, ∑ᶠ e : α, U i e * f e = 0}
  zero_mem' := ⟨by simp, by simp, fun _ ↦ by simp⟩
  add_mem' {f g} hf hg := ⟨(Function.support_add f g).trans (union_subset hf.1 hg.1),
    (hf.2.1.union hg.2.1).subset (Function.support_add f g), fun i ↦ by
      simp_rw [Pi.add_apply, mul_add]
      rw [finsum_add_distrib (mul_hasFiniteSupport_right hf.2.1)
        (mul_hasFiniteSupport_right hg.2.1), hf.2.2 i, hg.2.2 i, add_zero]⟩
  neg_mem' {f} hf := ⟨(Function.support_neg f).symm ▸ hf.1,
    (Function.support_neg f).symm ▸ hf.2.1, fun i ↦ by
      simp_rw [Pi.neg_apply, mul_neg, finsum_neg_distrib, hf.2.2 i, neg_zero]⟩

/-- Membership characterization for `Matrix.chainGroup`. -/
@[simp]
theorem mem_chainGroup_iff (U : Matrix m α ℤ) (E : Set α) (f : α → ℤ) :
    f ∈ U.chainGroup E ↔ Function.support f ⊆ E ∧ (Function.support f).Finite ∧
      ∀ i : m, ∑ᶠ e : α, U i e * f e = 0 := by rfl

/-- Membership characterization for `Matrix.chainGroup` when `E` is finite. -/
theorem mem_chainGroup_iff_of_finite (U : Matrix m α ℤ) {E : Set α} (hE : E.Finite) (f : α → ℤ) :
    f ∈ U.chainGroup E ↔ Function.support f ⊆ E ∧ ∀ i : m, ∑ᶠ e : α, U i e * f e = 0 := by
  rw [mem_chainGroup_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hE.subset h1, h3⟩⟩

/-- Two integer matrices agreeing column-by-column on `E` define the same chain group on `E`. -/
theorem chainGroup_congr {U V : Matrix m α ℤ} {E : Set α} (h : ∀ i, EqOn (U i) (V i) E) :
    U.chainGroup E = V.chainGroup E := by
  classical
  ext f; simp only [mem_chainGroup_iff, and_congr_right_iff]
  refine fun hfE _ ↦ forall_congr' fun i ↦ ?_
  rw [show (fun e ↦ U i e * f e) = fun e ↦ V i e * f e from funext fun e ↦
    if he : e ∈ E then by rw [h i he]
    else by simp [Function.notMem_support.mp fun hs ↦ he (hfE hs)]]

/-- Enlarging the ground set increases `Matrix.chainGroup`. -/
theorem chainGroup_mono_set (U : Matrix m α ℤ) {E₁ E₂ : Set α} (hE : E₁ ⊆ E₂) :
    U.chainGroup E₁ ≤ U.chainGroup E₂ := fun _ hf ↦
  ⟨((mem_chainGroup_iff _ _ _).mp hf).1.trans hE, ((mem_chainGroup_iff _ _ _).mp hf).2.1,
    ((mem_chainGroup_iff _ _ _).mp hf).2.2⟩

/-- The integer subgroup generated by the rows of `U : Matrix m α ℤ` restricted to `E : Set α`. -/
noncomputable def rowSpanChainGroup (U : Matrix m α ℤ) (E : Set α) : AddSubgroup (α → ℤ) :=
  AddSubgroup.closure (Set.range fun i : m ↦ E.indicator (U i))

/-- Unfolded definition of `Matrix.rowSpanChainGroup`. -/
theorem rowSpanChainGroup_def (U : Matrix m α ℤ) (E : Set α) :
    U.rowSpanChainGroup E =
      AddSubgroup.closure (Set.range fun i : m ↦ E.indicator (U i)) := by rfl

/-- Every restricted row `E.indicator (U i)` belongs to `U.rowSpanChainGroup E`. -/
theorem indicator_row_mem_rowSpanChainGroup (U : Matrix m α ℤ) (E : Set α) (i : m) :
    E.indicator (U i) ∈ U.rowSpanChainGroup E := by
  rw [rowSpanChainGroup_def]; exact AddSubgroup.subset_closure ⟨i, rfl⟩

/-- Every element of `U.rowSpanChainGroup E` has support contained in `E`. -/
theorem support_subset_of_mem_rowSpanChainGroup {U : Matrix m α ℤ} {E : Set α} {g : α → ℤ}
    (hg : g ∈ U.rowSpanChainGroup E) : Function.support g ⊆ E := by
  rw [rowSpanChainGroup_def] at hg
  refine AddSubgroup.closure_induction ?_ (by simp) ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩; exact Set.support_indicator_subset
  · intro x y _ _ hx hy; exact (Function.support_add x y).trans (union_subset hx hy)
  · intro x _ hx; simpa [Function.support_neg] using hx

/-- The orthogonal complement of `U.chainGroup E`, consisting of finitely supported integer
functions `g : α → ℤ` supported in `E` with `∑ᶠ e, g e * f e = 0` for all `f ∈ U.chainGroup E`. -/
def orthoChainGroup (U : Matrix m α ℤ) (E : Set α) : AddSubgroup (α → ℤ) :=
  mkOrthoGroup E (U.chainGroup E)

/-- Membership characterization for `Matrix.orthoChainGroup`. -/
@[simp]
theorem mem_orthoChainGroup_iff (U : Matrix m α ℤ) (E : Set α) (g : α → ℤ) :
    g ∈ U.orthoChainGroup E ↔ Function.support g ⊆ E ∧ (Function.support g).Finite ∧
      ∀ f ∈ U.chainGroup E, ∑ᶠ e : α, g e * f e = 0 := by rfl

/-- Membership characterization for `Matrix.orthoChainGroup` when `E` is finite. -/
theorem mem_orthoChainGroup_iff_of_finite (U : Matrix m α ℤ) {E : Set α} (hE : E.Finite)
    (g : α → ℤ) : g ∈ U.orthoChainGroup E ↔
      Function.support g ⊆ E ∧ ∀ f ∈ U.chainGroup E, ∑ᶠ e : α, g e * f e = 0 := by
  rw [mem_orthoChainGroup_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hE.subset h1, h3⟩⟩

/-- When `E` is finite, the row span of `U` on `E` is contained in `U.orthoChainGroup E`. -/
theorem rowSpanChainGroup_le_orthoChainGroup (U : Matrix m α ℤ) {E : Set α} (hE : E.Finite) :
    U.rowSpanChainGroup E ≤ U.orthoChainGroup E := by
  rw [rowSpanChainGroup_def, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, mem_orthoChainGroup_iff_of_finite U hE]
  refine ⟨Set.support_indicator_subset, fun f hf ↦ ?_⟩
  rw [mem_chainGroup_iff] at hf; dsimp only
  rw [indicator_mul_eq_of_support_subset hf.1, hf.2.2 i]

end MatrixChainGroup

/-! ### 2. Totally Unimodular Pivoting -/

section TUPivot

private lemma mul_mem_range_signTypeCast {a b : ℤ}
    (ha : a ∈ Set.range (SignType.cast : SignType → ℤ))
    (hb : b ∈ Set.range (SignType.cast : SignType → ℤ)) :
    a * b ∈ Set.range (SignType.cast : SignType → ℤ) := by
  obtain ⟨sa, rfl⟩ := ha; obtain ⟨sb, rfl⟩ := hb
  cases sa <;> cases sb <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨-1, rfl⟩

private lemma isUnit_int_mem_range_signTypeCast {a : ℤ} (ha : IsUnit a) :
    a ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rcases Int.isUnit_iff.mp ha with rfl | rfl <;> [exact ⟨1, rfl⟩; exact ⟨-1, rfl⟩]

/-- **Pivoting invariance of total unimodularity**: if `U : Matrix m α ℤ` is totally unimodular
and `U_B := U.submatrix rowIdx colIdx` is a unimodular square submatrix (`IsUnit U_B.det`),
then the reduced matrix `U_B⁻¹ * U.submatrix rowIdx id` is totally unimodular. -/
theorem IsTotallyUnimodular.inv_mul_isTotallyUnimodular {m α B : Type*}
    [Fintype B] [DecidableEq B] {U : Matrix m α ℤ} (hU : U.IsTotallyUnimodular)
    (rowIdx : B → m) (colIdx : B → α) (hdet : IsUnit (U.submatrix rowIdx colIdx).det) :
    ((U.submatrix rowIdx colIdx)⁻¹ * U.submatrix rowIdx id).IsTotallyUnimodular := by
  classical
  let U_B : Matrix B B ℤ := U.submatrix rowIdx colIdx
  let W : Matrix B α ℤ := U_B⁻¹ * U.submatrix rowIdx id
  change W.IsTotallyUnimodular
  intro k f g hf _
  let B₁ := {b : B // b ∉ Set.range f}
  let eFun : B₁ ⊕ Fin k → B := Sum.elim Subtype.val f
  have heBij : Bijective eFun := ⟨fun x y h ↦ match x, y with
    | .inl _, .inl _ => congr_arg Sum.inl (Subtype.ext h)
    | .inl b₁, .inr j₂ => (b₁.property ⟨j₂, h.symm⟩).elim
    | .inr j₁, .inl b₂ => (b₂.property ⟨j₁, h⟩).elim
    | .inr _, .inr _ => congr_arg Sum.inr (hf h),
    fun b ↦ if hb : b ∈ Set.range f then let ⟨j, hj⟩ := hb; ⟨.inr j, hj⟩
      else ⟨.inl ⟨b, hb⟩, rfl⟩⟩
  let e : B₁ ⊕ Fin k ≃ B := Equiv.ofBijective eFun heBij
  let colMap : B₁ ⊕ Fin k → α := Sum.elim (fun b₁ : B₁ ↦ colIdx b₁.val) g
  let H : Matrix B (B₁ ⊕ Fin k) ℤ := U.submatrix rowIdx colMap
  have hH_TU : (H.submatrix e id).det ∈ Set.range (SignType.cast : SignType → ℤ) :=
    (Matrix.isTotallyUnimodular_iff_fintype U).mp hU (B₁ ⊕ Fin k) (rowIdx ∘ e) colMap
  let M' : Matrix (B₁ ⊕ Fin k) (B₁ ⊕ Fin k) ℤ := (U_B⁻¹ * H).submatrix e id
  have hM'_mul : M' = U_B⁻¹.submatrix e e * H.submatrix e id := by
    ext x y; simp only [M', Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    exact (Equiv.sum_comp e fun r ↦ U_B⁻¹ (e x) r * H r y).symm
  have hU_B_inv : U_B⁻¹ * U_B = 1 := Matrix.nonsing_inv_mul U_B hdet
  have hM'_blocks :
      M' = Matrix.fromBlocks (1 : Matrix B₁ B₁ ℤ) M'.toBlocks₁₂ 0 (W.submatrix f g) := by
    ext x y; rcases x with b₁ | j <;> rcases y with b₁' | j'
    · have h11 : M' (.inl b₁) (.inl b₁') = (U_B⁻¹ * U_B) b₁.val b₁'.val := by
        simp [M', Matrix.mul_apply, e, eFun, H, colMap, U_B]
      rw [h11, hU_B_inv, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Matrix.one_apply]
      by_cases h : b₁ = b₁'
      · subst h; simp
      · have hne : b₁.val ≠ b₁'.val := fun h' ↦ h (Subtype.ext h')
        simp [h, hne]
    · rfl
    · have h21 : M' (.inr j) (.inl b₁') = (U_B⁻¹ * U_B) (f j) b₁'.val := by
        simp [M', Matrix.mul_apply, e, eFun, H, colMap, U_B]
      rw [h21, hU_B_inv]; simp [show f j ≠ b₁'.val from fun h ↦ b₁'.property ⟨j, h⟩]
    · simp [M', Matrix.mul_apply, e, eFun, H, colMap, W]
  have hdet_M' : M'.det = (W.submatrix f g).det := by
    rw [hM'_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_inv : IsUnit U_B⁻¹.det :=
    isUnit_iff_exists_inv.mpr ⟨U_B.det, by rw [← Matrix.det_mul, hU_B_inv, Matrix.det_one]⟩
  rw [← hdet_M', hM'_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
  exact mul_mem_range_signTypeCast (isUnit_int_mem_range_signTypeCast hdet_inv) hH_TU

end TUPivot

end Matrix

/-! ### 3. Regular Chain Groups and Chain-Group Matroids -/

namespace Matroid

section RegularChainGroup

variable {α : Type*}

/-- The orthogonal chain group of a subgroup `N ≤ (α → ℤ)` on ground set `E : Set α`, consisting
of finitely supported integer functions `g : α → ℤ` supported in `E` that are orthogonal to every
chain `f ∈ N`. -/
def chainGroupOrtho (E : Set α) (N : AddSubgroup (α → ℤ)) : AddSubgroup (α → ℤ) :=
  mkOrthoGroup E N

/-- Membership characterization for `Matroid.chainGroupOrtho`. -/
@[simp]
theorem mem_chainGroupOrtho_iff (E : Set α) (N : AddSubgroup (α → ℤ)) (g : α → ℤ) :
    g ∈ chainGroupOrtho E N ↔ Function.support g ⊆ E ∧ (Function.support g).Finite ∧
      ∀ f ∈ N, ∑ᶠ e : α, g e * f e = 0 := by rfl

/-- Membership characterization for `Matroid.chainGroupOrtho` when `E` is finite. -/
theorem mem_chainGroupOrtho_iff_of_finite {E : Set α} (hE : E.Finite) (N : AddSubgroup (α → ℤ))
    (g : α → ℤ) :
    g ∈ chainGroupOrtho E N ↔ Function.support g ⊆ E ∧ ∀ f ∈ N, ∑ᶠ e : α, g e * f e = 0 := by
  rw [mem_chainGroupOrtho_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hE.subset h1, h3⟩⟩

/-- For any matrix `U : Matrix m α ℤ`, `U.orthoChainGroup E` coincides with
`chainGroupOrtho E (U.chainGroup E)`. -/
theorem orthoChainGroup_eq_chainGroupOrtho {m : Type*} (U : Matrix m α ℤ) (E : Set α) :
    U.orthoChainGroup E = chainGroupOrtho E (U.chainGroup E) := by ext g; simp

/-- An additive subgroup `N ≤ (α → ℤ)` is a *regular chain group* on `E : Set α` if `N` is the
integer chain group `U.chainGroup E` of some totally unimodular matrix
`U : Matrix (Fin r) α ℤ`. -/
def IsRegularChainGroup (E : Set α) (N : AddSubgroup (α → ℤ)) : Prop :=
  ∃ (r : ℕ) (U : Matrix (Fin r) α ℤ), U.IsTotallyUnimodular ∧ N = U.chainGroup E

/-- Unfolded definition of `Matroid.IsRegularChainGroup`. -/
theorem isRegularChainGroup_def (E : Set α) (N : AddSubgroup (α → ℤ)) : IsRegularChainGroup E N =
    ∃ (r : ℕ) (U : Matrix (Fin r) α ℤ), U.IsTotallyUnimodular ∧ N = U.chainGroup E := by rfl

/-- Characterization of `Matroid.IsRegularChainGroup`. -/
theorem isRegularChainGroup_iff {E : Set α} {N : AddSubgroup (α → ℤ)} : IsRegularChainGroup E N ↔
    ∃ (r : ℕ) (U : Matrix (Fin r) α ℤ), U.IsTotallyUnimodular ∧ N = U.chainGroup E := by rfl

/-- Every totally unimodular integer matrix `U : Matrix m α ℤ` indexed by a finite row type `m`
defines a regular chain group `U.chainGroup E` on any ground set `E : Set α`. -/
theorem isRegularChainGroup_of_isTotallyUnimodular {m : Type*} [Finite m] {U : Matrix m α ℤ}
    (hU : U.IsTotallyUnimodular) (E : Set α) : IsRegularChainGroup E (U.chainGroup E) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  refine ⟨Fintype.card m, U.submatrix e id, hU.submatrix e id, ?_⟩
  ext f; simp only [mem_chainGroup_iff, Matrix.submatrix_apply, id_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h j ↦ h (e j), fun h i ↦ by simpa using h (e.symm i)⟩

/-- Every chain in a regular chain group on `E` has support contained in `E`. -/
theorem IsRegularChainGroup.support_subset {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) {f : α → ℤ} (hf : f ∈ N) : Function.support f ⊆ E := by
  obtain ⟨_, _, _, rfl⟩ := hN; exact ((mem_chainGroup_iff _ _ _).mp hf).1

/-- Every chain in a regular chain group has finite support. -/
theorem IsRegularChainGroup.finite_support {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) {f : α → ℤ} (hf : f ∈ N) : (Function.support f).Finite := by
  obtain ⟨_, _, _, rfl⟩ := hN; exact ((mem_chainGroup_iff _ _ _).mp hf).2.1

private lemma vectorMatroid_rat_indep_iff_chainGroup {m : Type*}
    (U : Matrix m α ℤ) (E I : Set α) :
    (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).Indep I ↔
      I ⊆ E ∧ ∀ f ∈ U.chainGroup E, Function.support f ⊆ I → f = 0 := by
  classical
  rw [vectorMatroid_indep_iff]
  refine and_congr_right fun hIE ↦ ⟨fun hli f hf hfI ↦ ?_, fun hmin ↦ ?_⟩
  · have hfsup := ((mem_chainGroup_iff _ _ _).mp hf).2.1
    let s : Finset I := hfsup.toFinset.subtype (· ∈ I)
    have hsum : ∑ x ∈ s, (f x.val : ℚ) • (fun i : m ↦ (U i x.val : ℚ)) = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsupp : Function.support (fun e ↦ U i e * f e) ⊆ (s.image Subtype.val : Finset α) :=
        fun e he ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨e, hfI (mul_ne_zero_iff.mp he).2⟩,
          Finset.mem_subtype.mpr (hfsup.mem_toFinset.mpr (mul_ne_zero_iff.mp he).2), rfl⟩)
      have hrow := ((mem_chainGroup_iff _ _ _).mp hf).2.2 i
      rw [finsum_eq_finsetSum_of_support_subset _ hsupp,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hrow
      simpa [mul_comm] using congr_arg (Int.cast : ℤ → ℚ) hrow
    refine funext fun e ↦ if he : e ∈ Function.support f then Int.cast_injective (α := ℚ) (by
      simpa using linearIndependent_iff'.mp hli s (fun x ↦ (f x.val : ℚ)) hsum
        ⟨e, hfI he⟩ (by simp [s, Function.mem_support.mp he]))
      else Function.notMem_support.mp he
  · rw [linearIndependent_iff']; intro s c hsum x₀ hx₀; by_contra hc₀
    let D : ℤ := ∏ y ∈ s, ((c y).den : ℤ)
    have hD_ne : (D : ℚ) ≠ 0 := by
      rw [Int.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun y _ ↦
        Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr (c y).den_nz)
    let z : I → ℤ := fun y ↦ (c y).num * ∏ w ∈ s.erase y, ((c w).den : ℤ)
    have hz_eq : ∀ y ∈ s, (z y : ℚ) = c y * (D : ℚ) := fun y hy ↦ by
      have hDs : (D : ℚ) = ((c y).den : ℚ) * ∏ w ∈ s.erase y, ((c w).den : ℚ) := by
        simpa [D, Int.cast_prod] using (Finset.mul_prod_erase s (fun w ↦ ((c w).den : ℚ)) hy).symm
      rw [hDs, ← mul_assoc, Rat.mul_den_eq_num]; simp [z]
    let f : α → ℤ := fun e ↦ if he : e ∈ I then if ⟨e, he⟩ ∈ s then z ⟨e, he⟩ else 0 else 0
    have hfI : Function.support f ⊆ I := fun e he ↦ by by_contra heI; simp [f, heI] at he
    have hf_sub : Function.support f ⊆ (s.image Subtype.val : Finset α) := fun e he ↦ by
      simp only [Function.mem_support, f] at he; split_ifs at he with heI hes
      exacts [Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨e, heI⟩, hes, rfl⟩),
        (he rfl).elim, (he rfl).elim]
    have hf_mem : f ∈ U.chainGroup E := by
      rw [mem_chainGroup_iff]
      refine ⟨hfI.trans hIE, (s.image Subtype.val).finite_toSet.subset hf_sub, fun i ↦ ?_⟩
      have hsupp : Function.support (fun e ↦ U i e * f e) ⊆ (s.image Subtype.val : Finset α) :=
        fun e he ↦ hf_sub (mul_ne_zero_iff.mp he).2
      rw [finsum_eq_finsetSum_of_support_subset _ hsupp,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      apply Int.cast_injective (α := ℚ)
      have hsum_i := congr_fun hsum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_i
      rw [Int.cast_sum, Int.cast_zero, show ∑ y ∈ s, ((U i y.val * f y.val : ℤ) : ℚ) =
          (D : ℚ) * ∑ y ∈ s, c y * (U i y.val : ℚ) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y hy ↦ by
          simp [f, y.property, hy, hz_eq y hy]; ring, hsum_i, mul_zero]
    have hzq : (z x₀ : ℚ) = 0 := by
      exact_mod_cast (by simpa [f, x₀.property, hx₀] using congr_fun (hmin f hf_mem hfI) x₀.val)
    rw [hz_eq x₀ hx₀, mul_eq_zero] at hzq; exact hc₀ (hzq.resolve_right hD_ne)

/-- The regular matroid associated with a chain group `N` on ground set `E`. When
`IsRegularChainGroup E N` holds, a subset `I ⊆ E` is independent iff no nonzero chain in `N`
is supported inside `I` (equivalently, `vectorMatroid ℚ` of any TU representation); otherwise it
defaults to `freeOn E`. -/
noncomputable def chainGroupMatroid (E : Set α) (N : AddSubgroup (α → ℤ)) : Matroid α := by
  classical
  exact if h : IsRegularChainGroup E N then
    vectorMatroid ℚ (fun e i ↦ (h.choose_spec.choose i e : ℚ)) E
  else freeOn E

/-- The ground set of `Matroid.chainGroupMatroid E N` is always `E`. -/
@[simp, grind =]
theorem chainGroupMatroid_ground (E : Set α) (N : AddSubgroup (α → ℤ)) :
    (chainGroupMatroid E N).E = E := by
  classical
  simp only [chainGroupMatroid]; split_ifs <;> simp

/-- Every `Matroid.chainGroupMatroid E N` is finitary. -/
instance instFinitaryChainGroupMatroid (E : Set α) (N : AddSubgroup (α → ℤ)) :
    Finitary (chainGroupMatroid E N) := by
  classical
  simp only [chainGroupMatroid]; split_ifs <;> infer_instance

/-- Independence characterization for `Matroid.chainGroupMatroid` of a regular chain group:
`I` is independent iff `I ⊆ E` and no nonzero chain in `N` has support contained in `I`. -/
theorem chainGroupMatroid_indep_iff {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (I : Set α) :
    (chainGroupMatroid E N).Indep I ↔ I ⊆ E ∧ ∀ f ∈ N, Function.support f ⊆ I → f = 0 := by
  classical
  have hcm : chainGroupMatroid E N =
      vectorMatroid ℚ (fun e i ↦ (hN.choose_spec.choose i e : ℚ)) E := by
    simp [chainGroupMatroid, hN]
  rw [hcm, vectorMatroid_rat_indep_iff_chainGroup, ← hN.choose_spec.choose_spec.2]

/-- Independence characterization for `vectorMatroid ℚ` of any integer matrix `U` in terms of
its integer chain group `U.chainGroup E`. -/
theorem vectorMatroid_indep_iff_chainGroup {m : Type*} (U : Matrix m α ℤ) (E I : Set α) :
    (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).Indep I ↔
      I ⊆ E ∧ ∀ f ∈ U.chainGroup E, Function.support f ⊆ I → f = 0 :=
  vectorMatroid_rat_indep_iff_chainGroup U E I

/-- For any finite-row totally unimodular matrix `U : Matrix m α ℤ`, the chain-group matroid of
`U.chainGroup E` agrees with the rational vector matroid of columns of `U` on `E`. -/
theorem chainGroupMatroid_eq_vectorMatroid {m : Type*} [Finite m] {U : Matrix m α ℤ}
    (hU : U.IsTotallyUnimodular) (E : Set α) :
    chainGroupMatroid E (U.chainGroup E) = vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E := by
  have hN := isRegularChainGroup_of_isTotallyUnimodular hU E
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [chainGroupMatroid_indep_iff hN, vectorMatroid_rat_indep_iff_chainGroup]

/-- The matroid associated with any regular chain group `N` on `E` is regular. -/
theorem IsRegular.of_isRegularChainGroup {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) : (chainGroupMatroid E N).IsRegular := by
  obtain ⟨r, U, hU, rfl⟩ := hN
  rw [chainGroupMatroid_eq_vectorMatroid hU E]
  exact isRegular_vectorMatroid_of_isTotallyUnimodular hU E

end RegularChainGroup

end Matroid

/-! ### 4. TU Basis Reduction, Fundamental Circuit Chains, and Orthogonal Complement -/

namespace Matrix

section BasisReduction

variable {m α : Type*}

/-- Fundamental circuit chain `W.fundChain j` associated with a reduced basis matrix
`W : Matrix B α ℤ` and an element `j : α`: `1` at `j`, `-W ⟨e, he⟩ j` at `e ∈ B` (`e ≠ j`),
and `0` elsewhere. -/
noncomputable def fundChain {B : Set α} (W : Matrix B α ℤ) (j : α) : α → ℤ := by
  classical
  exact fun e ↦ if e = j then 1 else if he : e ∈ B then -W ⟨e, he⟩ j else 0

/-- Unfolded definition of `Matrix.fundChain`. -/
theorem fundChain_def {B : Set α} (W : Matrix B α ℤ) (j : α) :
    W.fundChain j = fun e ↦ by
      classical
      exact if e = j then 1 else if he : e ∈ B then -W ⟨e, he⟩ j else 0 := by rfl

/-- Evaluating `W.fundChain j` at `j` yields `1`. -/
@[simp]
theorem fundChain_self {B : Set α} (W : Matrix B α ℤ) (j : α) : W.fundChain j j = 1 := by
  classical
  simp [fundChain]

/-- Evaluating `W.fundChain j` at an element `e ∈ B` distinct from `j` yields `-W ⟨e, he⟩ j`. -/
theorem fundChain_of_mem {B : Set α} (W : Matrix B α ℤ) {j e : α} (hne : e ≠ j) (he : e ∈ B) :
    W.fundChain j e = -W ⟨e, he⟩ j := by
  classical
  simp [fundChain, hne, he]

/-- Evaluating `W.fundChain j` outside `insert j B` yields `0`. -/
theorem fundChain_of_notMem {B : Set α} (W : Matrix B α ℤ) {j e : α} (hne : e ≠ j) (he : e ∉ B) :
    W.fundChain j e = 0 := by
  classical
  simp [fundChain, hne, he]

/-- The support of `W.fundChain j` is contained in `insert j B`. -/
theorem support_fundChain_subset {B : Set α} (W : Matrix B α ℤ) (j : α) :
    Function.support (W.fundChain j) ⊆ insert j B := fun e he ↦ by
  by_cases hej : e = j
  · exact hej ▸ mem_insert j B
  · by_cases heB : e ∈ B
    · exact mem_insert_of_mem j heB
    · exact (he (fundChain_of_notMem W hej heB)).elim

/-- If `W` is totally unimodular, every entry of `W.fundChain j` lies in `{0, 1, -1}`. -/
theorem fundChain_mem_sign {B : Set α} {W : Matrix B α ℤ} (hW : W.IsTotallyUnimodular)
    (j e : α) : W.fundChain j e = 0 ∨ W.fundChain j e = 1 ∨ W.fundChain j e = -1 := by
  by_cases hej : e = j
  · subst hej; simp
  · by_cases heB : e ∈ B
    · rw [fundChain_of_mem W hej heB]
      obtain ⟨s, hs⟩ := hW.apply ⟨e, heB⟩ j
      rw [← hs]; cases s <;> simp
    · rw [fundChain_of_notMem W hej heB]; left; rfl

private lemma exists_submatrix_det_ne_zero_of_linearIndependent {m β K : Type*}
    [Fintype β] [DecidableEq β] [Field K] (A : Matrix m β K)
    (hli : LinearIndependent K (fun j : β ↦ fun i : m ↦ A i j)) :
    ∃ f : β → m, (A.submatrix f id).det ≠ 0 := by
  classical
  let S : Submodule K (β → K) := Submodule.span K (Set.range A.row)
  have hS : S = ⊤ := by_contra fun hne ↦ by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top] at hlt
    have hco := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    have : Nontrivial ↥S.dualAnnihilator :=
      Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K ↥S.dualAnnihilator by omega)
    obtain ⟨⟨φ, hφ_mem⟩, hφ_ne⟩ := exists_ne (0 : ↥S.dualAnnihilator)
    let u : β → K := fun j ↦ φ (Pi.single j 1)
    have hbasis : ∀ x : β → K, x = ∑ j : β, x j • Pi.single j (1 : K) :=
      fun x ↦ funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    have hu_ne : u ≠ 0 := fun hu ↦ hφ_ne <| Subtype.ext <| LinearMap.ext fun x ↦ by
      conv_lhs => rw [hbasis x]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show φ (Pi.single j 1) = 0 from congr_fun hu j, mul_zero]
    have hsum : ∑ j : β, u j • (fun i : m ↦ A i j) = 0 := by
      ext i
      have hφi := (Submodule.mem_dualAnnihilator φ).mp hφ_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hbasis (A.row i), map_sum] at hφi; simpa [Finset.sum_apply, u, mul_comm] using hφi
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
    exact hj₀ (Fintype.linearIndependent_iff.mp hli u hsum j₀)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range A.row)
  let b : Module.Basis s K (β → K) := Module.Basis.mk hs_li
    (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact (hs_span.trans hS).ge)
  have : Finite s := Module.Finite.finite_basis b; let _ : Fintype s := Fintype.ofFinite s
  let e : β ≃ s := Fintype.equivOfCardEq
    (by rw [← Module.finrank_fintype_fun_eq_card (R := K), Module.finrank_eq_card_basis b])
  choose f hf using fun j : β ↦ hs_sub (e j).property
  refine ⟨f, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ?_))⟩
  rw [show (A.submatrix f id).row = fun j : β ↦ (e j : β → K) from
    funext fun j ↦ funext fun k ↦ congr_fun (hf j) k]
  exact hs_li.comp e e.injective

private lemma sum_finsupp_eq_subtype_sum {α m : Type*} {B : Set α} [Fintype B]
    (U : Matrix m α ℤ) {l : α →₀ ℚ} (hlB : (l.support : Set α) ⊆ B)
    {v : m → ℚ} (hv : l.linearCombination ℚ (fun x i ↦ (U i x : ℚ)) = v) (i : m) :
    ∑ b : B, l b.val * (U i b.val : ℚ) = v i := by
  classical
  have h0 := congr_fun hv i
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h0
  rw [← h0, show ∑ b : B, l b.val * (U i b.val : ℚ) =
      ∑ b ∈ Finset.univ.filter (fun b : B ↦ b.val ∈ l.support), l b.val * (U i b.val : ℚ) from by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb <;> [rfl; simp [Finsupp.notMem_support_iff.mp hb]]]
  exact Finset.sum_bij' (fun b _ ↦ b.val) (fun a ha ↦ ⟨a, hlB (Finset.mem_coe.mpr ha)⟩)
    (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma finsum_fundChain_mul {α : Type*} {B : Set α} [Fintype B] (W : Matrix B α ℤ)
    (hBfin : B.Finite) {j : α} (hjB : j ∉ B) (u : α → ℤ) :
    ∑ᶠ x : α, u x * W.fundChain j x = u j - ∑ b : B, u b.val * W b j := by
  classical
  have hsupp : Function.support (fun x ↦ u x * W.fundChain j x) ⊆
      (insert j hBfin.toFinset : Finset α) := fun x hx ↦ by
    rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact support_fundChain_subset W j (mul_ne_zero_iff.mp hx).2
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp, Finset.sum_insert (by simp [hjB]),
    fundChain_self, mul_one, sub_eq_add_neg]
  congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun x hx ↦ ⟨x, hBfin.mem_toFinset.mp hx⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun b _ ↦ ⟨b.val, hBfin.mem_toFinset.mpr b.property, rfl⟩) fun x hx ↦ ?_
  have hxB := hBfin.mem_toFinset.mp hx
  rw [fundChain_of_mem W (fun (h : x = j) ↦ hjB (h ▸ hxB)) hxB, mul_neg]

/-- **Totally Unimodular Basis Reduction**: given a totally unimodular matrix
`U : Matrix m α ℤ`, a finite ground set `E : Set α`, and a base `B` of the vector matroid
`M := vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E`, there exists a totally unimodular reduced
matrix `W : Matrix B α ℤ` whose columns on `B` form the identity matrix, whose rows span the
restriction of `U` to `E`, whose chain group on `E` agrees with `U.chainGroup E`, and whose
fundamental circuit chains `W.fundChain j` (`j ∈ E \ B`) realize `M.fundCircuit j B` and form a
`ℤ`-basis of `U.chainGroup E`. -/
theorem IsTotallyUnimodular.exists_reduced_basis_matrix {U : Matrix m α ℤ}
    (hU : U.IsTotallyUnimodular) {E B : Set α} (hE : E.Finite)
    (hB : (Matroid.vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).IsBase B) :
    ∃ W : Matrix B α ℤ,
      W.IsTotallyUnimodular ∧ (∀ b : B, W b b.val = 1) ∧ (∀ b b' : B, b ≠ b' → W b b'.val = 0) ∧
      (∀ i : m, ∀ e ∈ E, U i e = ∑ᶠ b : B, U i b.val * W b e) ∧
      U.chainGroup E = W.chainGroup E ∧
      (∀ b : B, E.indicator (W b) ∈ U.rowSpanChainGroup E) ∧
      (∀ j ∈ E \ B, W.fundChain j ∈ U.chainGroup E) ∧
      (∀ j ∈ E \ B, Function.support (W.fundChain j) =
        (Matroid.vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).fundCircuit j B) ∧
      (∀ f ∈ U.chainGroup E, f = ∑ᶠ j ∈ E \ B, f j • W.fundChain j) := by
  classical
  let M := Matroid.vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E
  have hBE : B ⊆ E := hB.subset_ground; have hBfin : B.Finite := hE.subset hBE
  let _ : Fintype B := hBfin.fintype
  have hBli : LinearIndependent ℚ (fun x : B ↦ fun i : m ↦ (U i x.val : ℚ)) :=
    (Matroid.vectorMatroid_indep_iff.mp hB.indep).2
  obtain ⟨rowIdx, hdet_rat⟩ := exists_submatrix_det_ne_zero_of_linearIndependent
    (Matrix.of fun (i : m) (b : B) ↦ (U i b.val : ℚ)) hBli
  let U_B : Matrix B B ℤ := U.submatrix rowIdx Subtype.val
  have hU_B_ne0 : U_B.det ≠ 0 := fun h0 ↦ hdet_rat (by
    have : ((Int.castRingHom ℚ).mapMatrix U_B).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    simpa [U_B, Matrix.submatrix, Matrix.map] using this)
  obtain ⟨s_det, hs_det⟩ := (Matrix.isTotallyUnimodular_iff_fintype U).mp hU B rowIdx Subtype.val
  have hdet_unit : IsUnit U_B.det := by
    rw [Int.isUnit_iff]; rw [← hs_det] at hU_B_ne0 ⊢; cases s_det <;> simp_all
  let W : Matrix B α ℤ := U_B⁻¹ * U.submatrix rowIdx id
  have hW_TU : W.IsTotallyUnimodular :=
    hU.inv_mul_isTotallyUnimodular rowIdx Subtype.val hdet_unit
  have hinv_mul : U_B⁻¹ * U_B = 1 := Matrix.nonsing_inv_mul U_B hdet_unit
  have hW_diag : ∀ b : B, W b b.val = 1 := fun b ↦ by
    rw [show W b b.val = (U_B⁻¹ * U_B) b b from rfl, hinv_mul, Matrix.one_apply_eq]
  have hW_off : ∀ b b' : B, b ≠ b' → W b b'.val = 0 := fun b b' hne ↦ by
    rw [show W b b'.val = (U_B⁻¹ * U_B) b b' from rfl, hinv_mul, Matrix.one_apply_ne hne]
  have hU_eq : ∀ i : m, ∀ e ∈ E, U i e = ∑ᶠ b : B, U i b.val * W b e := fun i e heE ↦ by
    have hecl : e ∈ M.closure B := by rw [hB.closure_eq, Matroid.vectorMatroid_ground]; exact heE
    have hespan : (fun i : m ↦ (U i e : ℚ)) ∈
        Submodule.span ℚ ((fun x i ↦ (U i x : ℚ)) '' B) := by
      simpa [inter_eq_self_of_subset_left hBE] using
        (Matroid.mem_vectorMatroid_closure_iff.mp hecl).2
    rw [Finsupp.mem_span_image_iff_linearCombination] at hespan
    obtain ⟨l, hlB, hlsum⟩ := hespan; let c : B → ℚ := fun b ↦ l b.val
    have hc_eq : ∀ i' : m, (U i' e : ℚ) = ∑ b : B, c b * (U i' b.val : ℚ) := fun i' ↦
      (sum_finsupp_eq_subtype_sum U hlB hlsum i').symm
    have hc_W : ∀ b : B, c b = (W b e : ℚ) := fun b ↦ by
      calc c b = ∑ x : B, (1 : Matrix B B ℚ) b x * c x := by simp [Matrix.one_apply]
        _ = ∑ x : B, (∑ b' : B, (U_B⁻¹ b b' : ℚ) * (U_B b' x : ℚ)) * c x :=
          Finset.sum_congr rfl fun x _ ↦ congr_arg (· * c x) (by
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congr_arg (Int.cast : ℤ → ℚ) (congrFun (congrFun hinv_mul b) x).symm)
        _ = ∑ b' : B, (U_B⁻¹ b b' : ℚ) * ∑ x : B, c x * (U (rowIdx b') x.val : ℚ) := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b' _ ↦ by
            rw [← Finset.mul_sum]
            exact congr_arg _ (Finset.sum_congr rfl fun x _ ↦ by simp [U_B, mul_comm])
        _ = (W b e : ℚ) := by simp_rw [← hc_eq (rowIdx _)]; simp [W, Matrix.mul_apply]
    rw [finsum_eq_sum_of_fintype]; apply Int.cast_injective (α := ℚ); rw [Int.cast_sum, hc_eq i]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hc_W b, Int.cast_mul, mul_comm]
  have hchain_eq : U.chainGroup E = W.chainGroup E := by
    ext f; simp only [mem_chainGroup_iff, and_congr_right_iff]
    refine fun hfE hfFin ↦ ⟨fun hU0 b ↦ ?_, fun hW0 i ↦ ?_⟩
    · simp_rw [show ∀ x, W b x * f x = ∑ b' : B, U_B⁻¹ b b' * (U (rowIdx b') x * f x) from
        fun x ↦ by simp [W, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      rw [← sum_finsum_comm Finset.univ (fun b' x ↦ U_B⁻¹ b b' * (U (rowIdx b') x * f x))
        (fun _ _ ↦ mul_hasFiniteSupport_right (mul_hasFiniteSupport_right hfFin))]
      exact Finset.sum_eq_zero fun b' _ ↦ by
        rw [← mul_finsum', hU0 (rowIdx b'), mul_zero]; exact mul_hasFiniteSupport_right hfFin
    · have hUsum : ∀ x, U i x * f x = ∑ b : B, U i b.val * (W b x * f x) := fun x ↦ by
        by_cases hxE : x ∈ E
        · rw [hU_eq i x hxE, finsum_eq_sum_of_fintype, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
        · simp [Function.notMem_support.mp fun hs ↦ hxE (hfE hs)]
      simp_rw [hUsum]
      rw [← sum_finsum_comm Finset.univ (fun b x ↦ U i b.val * (W b x * f x))
        (fun _ _ ↦ mul_hasFiniteSupport_right (mul_hasFiniteSupport_right hfFin))]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [← mul_finsum', hW0 b, mul_zero]; exact mul_hasFiniteSupport_right hfFin
  have hW_rowSpan : ∀ b : B, E.indicator (W b) ∈ U.rowSpanChainGroup E := fun b ↦ by
    rw [show E.indicator (W b) = ∑ b' : B, U_B⁻¹ b b' • E.indicator (U (rowIdx b')) from by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ E <;> simp [hx, W, Matrix.mul_apply]]
    exact AddSubgroup.sum_mem _ fun b' _ ↦
      AddSubgroup.zsmul_mem _ (U.indicator_row_mem_rowSpanChainGroup E (rowIdx b')) _
  have hfund_mem : ∀ j ∈ E \ B, W.fundChain j ∈ U.chainGroup E := fun j ⟨hjE, hjB⟩ ↦ by
    rw [hchain_eq, mem_chainGroup_iff_of_finite W hE]
    refine ⟨(support_fundChain_subset W j).trans (insert_subset hjE hBE), fun b ↦ ?_⟩
    rw [finsum_fundChain_mul W hBfin hjB (W b), Fintype.sum_eq_single b
      (fun b' hne ↦ by rw [hW_off b b' hne.symm, zero_mul]), hW_diag b, one_mul, sub_self]
  have hfund_supp : ∀ j ∈ E \ B, Function.support (W.fundChain j) = M.fundCircuit j B := by
    intro j ⟨hjE, hjB⟩; let C := Function.support (W.fundChain j); let K := M.fundCircuit j B
    have hCne : W.fundChain j ≠ 0 := fun h0 ↦ by have := congr_fun h0 j; simp at this
    have hCdep : M.Dep C := Matroid.dep_iff.mpr ⟨fun hI ↦
      hCne (((Matroid.vectorMatroid_indep_iff_chainGroup U E C).mp hI).2
        (W.fundChain j) (hfund_mem j ⟨hjE, hjB⟩) Subset.rfl),
      (support_fundChain_subset W j).trans (insert_subset hjE hBE)⟩
    obtain ⟨C', hC'C, hC'⟩ := hCdep.exists_isCircuit_subset
    have hC'eq : C' = K :=
      hC'.eq_fundCircuit_of_subset hB.indep (hC'C.trans (support_fundChain_subset W j))
    have hKC : K ⊆ C := hC'eq ▸ hC'C; have hjK : j ∈ K := Matroid.mem_fundCircuit M j B
    have hj_cl := (hC'eq ▸ hC').mem_closure_sdiff_singleton_of_mem hjK
    rw [Matroid.mem_vectorMatroid_closure_iff] at hj_cl
    have hj_span : (fun i : m ↦ (U i j : ℚ)) ∈
        Submodule.span ℚ ((fun x i ↦ (U i x : ℚ)) '' (K \ {j})) :=
      Submodule.span_mono (image_mono inter_subset_left) hj_cl.2
    rw [Finsupp.mem_span_image_iff_linearCombination] at hj_span
    obtain ⟨l, hlK, hlsum⟩ := hj_span
    have hKB : K \ {j} ⊆ B := fun x hx ↦
      ((hKC.trans (support_fundChain_subset W j)) hx.1).elim (fun h ↦ (hx.2 h).elim) id
    have hdiff_sum : ∑ b : B, (l b.val - (W b j : ℚ)) • (fun i : m ↦ (U i b.val : ℚ)) = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply]
      rw [sum_finsupp_eq_subtype_sum U (fun x hx ↦ hKB (hlK hx)) hlsum i,
        show ∑ b : B, (W b j : ℚ) * (U i b.val : ℚ) = (U i j : ℚ) from by
          have hUij := hU_eq i j hjE; rw [finsum_eq_sum_of_fintype] at hUij
          simpa [mul_comm] using (congr_arg (Int.cast : ℤ → ℚ) hUij).symm, sub_self]
    have hd_eq : ∀ b : B, l b.val = (W b j : ℚ) := fun b ↦ sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hBli (fun b ↦ l b.val - (W b j : ℚ)) hdiff_sum b)
    refine Subset.antisymm (fun x hxC ↦ ?_) hKC
    by_cases hxj : x = j
    · exact hxj.symm ▸ hjK
    · have hxB : x ∈ B := (support_fundChain_subset W j hxC).elim (fun h ↦ (hxj h).elim) id
      rw [Function.mem_support, fundChain_of_mem W hxj hxB, neg_ne_zero] at hxC
      exact (hlK (Finsupp.mem_support_iff.mpr
        (by rw [hd_eq ⟨x, hxB⟩]; exact Int.cast_ne_zero.mpr hxC))).1
  have hfund_basis : ∀ f ∈ U.chainGroup E, f = ∑ᶠ j ∈ E \ B, f j • W.fundChain j := fun f hf ↦ by
    let hEB : (E \ B).Finite := hE.sdiff; rw [finsum_mem_eq_finite_toFinset_sum _ hEB]
    let g : α → ℤ := f - ∑ j ∈ hEB.toFinset, f j • W.fundChain j
    have hg_supp : Function.support g ⊆ B := fun x hx ↦ by
      by_contra hxB; refine hx ?_
      simp only [g, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxE : x ∈ E
      · rw [Finset.sum_eq_single x (fun _ _ hne ↦ by
          rw [fundChain_of_notMem W hne.symm hxB, mul_zero])
          (fun h ↦ (h (hEB.mem_toFinset.mpr ⟨hxE, hxB⟩)).elim)]; simp
      · rw [Function.notMem_support.mp fun hs ↦ hxE (((mem_chainGroup_iff U E f).mp hf).1 hs),
          Finset.sum_eq_zero fun j hj ↦ by rw [fundChain_of_notMem W
            (fun (h : x = j) ↦ hxE (h ▸ (hEB.mem_toFinset.mp hj).1)) hxB, mul_zero], sub_zero]
    exact sub_eq_zero.mp (((Matroid.vectorMatroid_indep_iff_chainGroup U E B).mp hB.indep).2 g
      (sub_mem hf (AddSubgroup.sum_mem _ fun j hj ↦
        AddSubgroup.zsmul_mem _ (hfund_mem j (hEB.mem_toFinset.mp hj)) _)) hg_supp)
  exact ⟨W, hW_TU, hW_diag, hW_off, hU_eq, hchain_eq, hW_rowSpan, hfund_mem, hfund_supp,
    hfund_basis⟩

/-- **Orthogonal Complement of a TU Chain Group**: when `U : Matrix m α ℤ` is totally unimodular
and `E : Set α` is finite, `U.orthoChainGroup E` coincides with `U.rowSpanChainGroup E`. -/
theorem IsTotallyUnimodular.orthoChainGroup_eq_rowSpanChainGroup {U : Matrix m α ℤ}
    (hU : U.IsTotallyUnimodular) {E : Set α} (hE : E.Finite) :
    U.orthoChainGroup E = U.rowSpanChainGroup E := by
  classical
  refine le_antisymm ?_ (U.rowSpanChainGroup_le_orthoChainGroup hE)
  intro g hg; rw [mem_orthoChainGroup_iff_of_finite U hE] at hg
  obtain ⟨B, hB⟩ := (Matroid.vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).exists_isBase
  obtain ⟨W, _, hW_diag, hW_off, _, _, hW_rowSpan, hfund_mem, _, _⟩ :=
    hU.exists_reduced_basis_matrix hE hB
  have hBfin : B.Finite := hE.subset hB.subset_ground; let _ : Fintype B := hBfin.fintype
  have hg_rel : ∀ j ∈ E \ B, g j = ∑ b : B, g b.val * W b j := fun j hjEB ↦ eq_of_sub_eq_zero
    ((finsum_fundChain_mul W hBfin hjEB.2 g).symm.trans (hg.2 _ (hfund_mem j hjEB)))
  rw [show g = ∑ b : B, g b.val • E.indicator (W b) from funext fun x ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxE : x ∈ E
    · simp_rw [Set.indicator_of_mem hxE]
      by_cases hxB : x ∈ B
      · symm; refine (Fintype.sum_eq_single ⟨x, hxB⟩ fun b hne ↦ by
          rw [hW_off b ⟨x, hxB⟩ hne, mul_zero]).trans ?_
        rw [hW_diag ⟨x, hxB⟩, mul_one]
      · exact hg_rel x ⟨hxE, hxB⟩
    · simp [Function.notMem_support.mp fun hs ↦ hxE (hg.1 hs), hxE]]
  exact AddSubgroup.sum_mem _ fun b _ ↦ AddSubgroup.zsmul_mem _ (hW_rowSpan b) _

end BasisReduction

end Matrix

/-! ### 5. Elementary and Primitive Chains (Tutte 1956) -/

namespace Matroid

section ElementaryPrimitive

variable {α : Type*}

/-- A nonzero chain `f ∈ N` is *elementary* if it has inclusion-minimal nonempty support among
nonzero chains of `N`. -/
def IsElementaryChain (N : AddSubgroup (α → ℤ)) (f : α → ℤ) : Prop :=
  f ∈ N ∧ f ≠ 0 ∧ ∀ g ∈ N, g ≠ 0 →
    Function.support g ⊆ Function.support f → Function.support g = Function.support f

/-- Unfolded definition of `Matroid.IsElementaryChain`. -/
theorem isElementaryChain_def (N : AddSubgroup (α → ℤ)) (f : α → ℤ) :
    IsElementaryChain N f = (f ∈ N ∧ f ≠ 0 ∧ ∀ g ∈ N, g ≠ 0 →
      Function.support g ⊆ Function.support f →
        Function.support g = Function.support f) := by rfl

/-- Characterization of `Matroid.IsElementaryChain`. -/
theorem isElementaryChain_iff {N : AddSubgroup (α → ℤ)} {f : α → ℤ} :
    IsElementaryChain N f ↔ f ∈ N ∧ f ≠ 0 ∧ ∀ g ∈ N, g ≠ 0 →
      Function.support g ⊆ Function.support f →
        Function.support g = Function.support f := by rfl

/-- A chain `c ∈ N` is *primitive* if it is elementary and every coordinate lies in
`{0, 1, -1}`. -/
def IsPrimitiveChain (N : AddSubgroup (α → ℤ)) (c : α → ℤ) : Prop :=
  IsElementaryChain N c ∧ ∀ e : α, c e = 0 ∨ c e = 1 ∨ c e = -1

/-- Unfolded definition of `Matroid.IsPrimitiveChain`. -/
theorem isPrimitiveChain_def (N : AddSubgroup (α → ℤ)) (c : α → ℤ) : IsPrimitiveChain N c =
    (IsElementaryChain N c ∧ ∀ e : α, c e = 0 ∨ c e = 1 ∨ c e = -1) := by rfl

/-- Characterization of `Matroid.IsPrimitiveChain`. -/
theorem isPrimitiveChain_iff {N : AddSubgroup (α → ℤ)} {c : α → ℤ} : IsPrimitiveChain N c ↔
    IsElementaryChain N c ∧ ∀ e : α, c e = 0 ∨ c e = 1 ∨ c e = -1 := by rfl

/-- The support of any elementary chain in a regular chain group `N` on `E` is a circuit of
`chainGroupMatroid E N`. -/
theorem IsRegularChainGroup.isCircuit_of_isElementaryChain {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) {f : α → ℤ} (hf : IsElementaryChain N f) :
    (chainGroupMatroid E N).IsCircuit (Function.support f) := by
  rw [isElementaryChain_iff] at hf
  refine isCircuit_iff.mpr ⟨dep_iff.mpr ⟨fun hI ↦
    hf.2.1 (((chainGroupMatroid_indep_iff hN _).mp hI).2 f hf.1 Subset.rfl),
    by rw [chainGroupMatroid_ground]; exact hN.support_subset hf.1⟩, fun D hD hDf ↦ ?_⟩
  rw [dep_iff, chainGroupMatroid_ground, chainGroupMatroid_indep_iff hN] at hD
  have hnot : ¬ ∀ g ∈ N, Function.support g ⊆ D → g = 0 := fun h ↦ hD.1 ⟨hD.2, h⟩
  push Not at hnot; obtain ⟨g, hgN, hgD, hgne⟩ := hnot
  exact Subset.antisymm hDf ((hf.2.2 g hgN hgne (hgD.trans hDf)) ▸ hgD)

/-- If `C` is a circuit of `chainGroupMatroid E N` and `c` is a primitive chain with support `C`,
then any chain `f ∈ N` supported in `C` is an integer multiple `k • c`. -/
theorem IsRegularChainGroup.eq_smul_of_isCircuit_of_support_subset {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) {C : Set α}
    (hC : (chainGroupMatroid E N).IsCircuit C) {c f : α → ℤ} (hc : IsPrimitiveChain N c)
    (hcC : Function.support c = C) (hf : f ∈ N) (hfC : Function.support f ⊆ C) :
    ∃ k : ℤ, f = k • c := by
  rw [isPrimitiveChain_iff, isElementaryChain_iff] at hc
  obtain ⟨e₀, he₀⟩ := hC.nonempty
  have hce₀_ne : c e₀ ≠ 0 := Function.mem_support.mp (hcC.symm ▸ he₀)
  have hce₀_sq : c e₀ * c e₀ = 1 := by
    rcases hc.2 e₀ with h0 | h1 | hm1 <;> [exact (hce₀_ne h0).elim; simp [h1]; simp [hm1]]
  refine ⟨f e₀ * c e₀, sub_eq_zero.mp (((chainGroupMatroid_indep_iff hN (C \ {e₀})).mp
    (hC.sdiff_singleton_indep he₀)).2 (f - (f e₀ * c e₀) • c)
    (sub_mem hf (AddSubgroup.zsmul_mem _ hc.1.1 _)) fun e he ↦ ⟨(Function.support_sub _ _ he).elim
      (fun h1 ↦ hfC h1) (fun h2 ↦ hcC ▸ (Function.support_smul_subset_right _ _ h2)),
      fun heq ↦ he (by rw [heq]; simp [mul_assoc, hce₀_sq])⟩)⟩

/-- Two primitive chains of a regular chain group having the same support agree up to sign. -/
theorem IsRegularChainGroup.eq_or_eq_neg_of_isPrimitiveChain_of_support_eq {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) {c₁ c₂ : α → ℤ}
    (hc₁ : IsPrimitiveChain N c₁) (hc₂ : IsPrimitiveChain N c₂)
    (hsupp : Function.support c₁ = Function.support c₂) : c₁ = c₂ ∨ c₁ = -c₂ := by
  have hC := hN.isCircuit_of_isElementaryChain ((isPrimitiveChain_iff.mp hc₁).1)
  obtain ⟨k, hk⟩ := hN.eq_smul_of_isCircuit_of_support_subset hC hc₂ hsupp.symm
    ((isPrimitiveChain_iff.mp hc₁).1.1) Subset.rfl
  obtain ⟨e₀, he₀⟩ := hC.nonempty; have heq : c₁ e₀ = k * c₂ e₀ := by simp [hk]
  have h1 : c₁ e₀ = 1 ∨ c₁ e₀ = -1 := ((isPrimitiveChain_iff.mp hc₁).2 e₀).elim
    (fun h ↦ (Function.mem_support.mp he₀ h).elim) id
  have h2 : c₂ e₀ = 1 ∨ c₂ e₀ = -1 := ((isPrimitiveChain_iff.mp hc₂).2 e₀).elim
    (fun h ↦ (Function.mem_support.mp (hsupp ▸ he₀) h).elim) id
  rcases (show k = 1 ∨ k = -1 by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> · rw [h1, h2] at heq; omega) with
    rfl | rfl <;> [left; right] <;> simpa using hk

private lemma fundChain_isPrimitiveChain {m α : Type*} {U : Matrix m α ℤ}
    {E B : Set α} {W : Matrix B α ℤ} (hW_TU : W.IsTotallyUnimodular) {j : α}
    (hmem : W.fundChain j ∈ U.chainGroup E)
    (hcirc : (Matroid.vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).IsCircuit
      (Function.support (W.fundChain j))) :
    IsPrimitiveChain (U.chainGroup E) (W.fundChain j) := by
  rw [isPrimitiveChain_iff, isElementaryChain_iff]
  refine ⟨⟨hmem, fun hc0 ↦ by have := congr_fun hc0 j; simp at this, fun g hgN hg0 hgc ↦ ?_⟩,
    fun e ↦ Matrix.fundChain_mem_sign hW_TU j e⟩
  have hdep : (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).Dep (Function.support g) := by
    rw [dep_iff, vectorMatroid_ground, vectorMatroid_indep_iff_chainGroup]
    exact ⟨fun hI ↦ hg0 (hI.2 g hgN Subset.rfl), ((Matrix.mem_chainGroup_iff _ _ _).mp hgN).1⟩
  exact (isCircuit_iff.mp hcirc).2 hdep hgc

/-- **Tutte (1956)**: every circuit `C` of the matroid of a finite regular chain group `N` is the
support of a primitive chain `c ∈ N`. -/
theorem IsRegularChainGroup.exists_isPrimitiveChain_of_isCircuit {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite) {C : Set α}
    (hC : (chainGroupMatroid E N).IsCircuit C) :
    ∃ c : α → ℤ, IsPrimitiveChain N c ∧ Function.support c = C := by
  classical
  obtain ⟨j, hjC⟩ := hC.nonempty
  obtain ⟨B, hB, hCB⟩ := (hC.sdiff_singleton_indep hjC).exists_isBase_superset
  have hjB : j ∉ B := fun hj ↦ hC.not_indep (hB.indep.subset fun x hx ↦
    if hxj : x = j then hxj ▸ hj else hCB ⟨hx, hxj⟩)
  have hjE : j ∈ E := chainGroupMatroid_ground E N ▸ hC.subset_ground hjC
  obtain ⟨r, U, hU, rfl⟩ := hN; rw [chainGroupMatroid_eq_vectorMatroid hU E] at hB hC
  obtain ⟨W, hW_TU, _, _, _, _, _, hfund_mem, hfund_supp, _⟩ :=
    hU.exists_reduced_basis_matrix hE hB
  have hC_eq := hC.eq_fundCircuit_of_subset hB.indep fun x hx ↦
    if hxj : x = j then hxj ▸ mem_insert j B else mem_insert_of_mem j (hCB ⟨hx, hxj⟩)
  have hsupp : Function.support (W.fundChain j) = C := (hfund_supp j ⟨hjE, hjB⟩).trans hC_eq.symm
  exact ⟨W.fundChain j,
    fundChain_isPrimitiveChain hW_TU (hfund_mem j ⟨hjE, hjB⟩) (hsupp.symm ▸ hC), hsupp⟩

/-- **Tutte's Circuit--Primitive Correspondence**: on a finite ground set `E`, the circuits of
`chainGroupMatroid E N` are precisely the supports of primitive chains of `N`. -/
theorem IsRegularChainGroup.chainGroupMatroid_isCircuit_iff {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite) (C : Set α) :
    (chainGroupMatroid E N).IsCircuit C ↔
      ∃ c : α → ℤ, IsPrimitiveChain N c ∧ Function.support c = C :=
  ⟨fun hC ↦ hN.exists_isPrimitiveChain_of_isCircuit hE hC, fun ⟨_, hc, hsupp⟩ ↦
    hsupp ▸ hN.isCircuit_of_isElementaryChain ((isPrimitiveChain_iff.mp hc).1)⟩

/-- Every elementary chain of a finite regular chain group is a nonzero integer multiple of a
primitive chain with the same support. -/
theorem IsRegularChainGroup.exists_isPrimitiveChain_smul_of_isElementaryChain {E : Set α}
    {N : AddSubgroup (α → ℤ)} (hN : IsRegularChainGroup E N) (hE : E.Finite) {f : α → ℤ}
    (hf : IsElementaryChain N f) :
    ∃ c : α → ℤ, IsPrimitiveChain N c ∧ Function.support c = Function.support f ∧
      ∃ k : ℤ, k ≠ 0 ∧ f = k • c := by
  have hC := hN.isCircuit_of_isElementaryChain hf
  obtain ⟨c, hc, hsupp⟩ := hN.exists_isPrimitiveChain_of_isCircuit hE hC
  obtain ⟨k, hk⟩ := hN.eq_smul_of_isCircuit_of_support_subset hC hc hsupp
    ((isElementaryChain_iff.mp hf).1) Subset.rfl
  exact ⟨c, hc, hsupp, k, fun h ↦ (isElementaryChain_iff.mp hf).2.1 (by simp [hk, h]), hk⟩

/-- Every finite regular chain group is generated over `ℤ` by its primitive chains. -/
theorem IsRegularChainGroup.closure_isPrimitiveChain_eq {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) :
    AddSubgroup.closure {c : α → ℤ | IsPrimitiveChain N c} = N := by
  refine le_antisymm (by rw [AddSubgroup.closure_le]; exact fun c hc ↦
    (isPrimitiveChain_iff.mp hc).1.1) fun f hf ↦ ?_
  obtain ⟨r, U, hU, rfl⟩ := hN
  obtain ⟨B, hB⟩ := (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).exists_isBase
  obtain ⟨W, hW_TU, _, _, _, _, _, hfund_mem, hfund_supp, hfund_basis⟩ :=
    hU.exists_reduced_basis_matrix hE hB
  rw [hfund_basis f hf, finsum_mem_eq_finite_toFinset_sum _ hE.sdiff]
  refine AddSubgroup.sum_mem _ fun j hj ↦
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
  have hjEB := hE.sdiff.mem_toFinset.mp hj
  exact fundChain_isPrimitiveChain hW_TU (hfund_mem j hjEB)
    ((hfund_supp j hjEB).symm ▸ hB.fundCircuit_isCircuit hjEB.1 hjEB.2)

end ElementaryPrimitive

/-! ### 6. Group-Valued $A$-Chain Groups (Arrowsmith--Jaeger 1982, Proposition 1) -/

section GroupChainSubgroup

variable {α : Type*}

/-- The subgroup of `A`-valued chains on `E : Set α` generated by `N ≤ (α → ℤ)`, defined as the
additive closure of `{E.indicator (fun e ↦ f e • a) | f ∈ N, a : A}`. -/
noncomputable def groupChainSubgroup (E : Set α) (N : AddSubgroup (α → ℤ))
    (A : Type*) [AddCommGroup A] : AddSubgroup (α → A) :=
  AddSubgroup.closure {g : α → A | ∃ f ∈ N, ∃ a : A, g = E.indicator (fun e ↦ f e • a)}

/-- Unfolded definition of `Matroid.groupChainSubgroup`. -/
theorem groupChainSubgroup_def (E : Set α) (N : AddSubgroup (α → ℤ))
    (A : Type*) [AddCommGroup A] :
    groupChainSubgroup E N A =
      AddSubgroup.closure
        {g : α → A | ∃ f ∈ N, ∃ a : A, g = E.indicator (fun e ↦ f e • a)} := by rfl

/-- Every element of `groupChainSubgroup E N A` has support contained in `E`. -/
theorem support_subset_of_mem_groupChainSubgroup {E : Set α} {N : AddSubgroup (α → ℤ)}
    {A : Type*} [AddCommGroup A] {g : α → A} (hg : g ∈ groupChainSubgroup E N A) :
    Function.support g ⊆ E := by
  rw [groupChainSubgroup_def] at hg
  refine AddSubgroup.closure_induction ?_ (by simp) ?_ ?_ hg
  · rintro _ ⟨f, _, a, rfl⟩; exact Set.support_indicator_subset
  · intro x y _ _ hx hy; exact (Function.support_add x y).trans (union_subset hx hy)
  · intro x _ hx; simpa [Function.support_neg] using hx

/-- If `f ∈ N` has support contained in `E`, then `fun e ↦ f e • a` belongs to
`groupChainSubgroup E N A`. -/
theorem smul_mem_groupChainSubgroup {E : Set α} {N : AddSubgroup (α → ℤ)}
    {A : Type*} [AddCommGroup A] {f : α → ℤ} (hf : f ∈ N) (hfE : Function.support f ⊆ E)
    (a : A) : (fun e ↦ f e • a) ∈ groupChainSubgroup E N A := by
  rw [groupChainSubgroup_def]
  refine AddSubgroup.subset_closure ⟨f, hf, a, funext fun e ↦ ?_⟩
  by_cases he : e ∈ E <;> [simp [he]; simp [he, Function.notMem_support.mp fun hs ↦ he (hfE hs)]]

/-- When every chain of `N` is supported in `E`, `groupChainSubgroup E N A` is generated directly
by `{fun e ↦ f e • a | f ∈ N, a : A}`. -/
theorem groupChainSubgroup_eq_closure_of_support_subset {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hNE : ∀ f ∈ N, Function.support f ⊆ E) (A : Type*) [AddCommGroup A] :
    groupChainSubgroup E N A =
      AddSubgroup.closure {g : α → A | ∃ f ∈ N, ∃ a : A, g = fun e ↦ f e • a} := by
  refine le_antisymm ?_ ?_
  · rw [groupChainSubgroup_def, AddSubgroup.closure_le]; rintro _ ⟨f, hf, a, rfl⟩
    refine AddSubgroup.subset_closure ⟨f, hf, a, funext fun e ↦ ?_⟩
    by_cases he : e ∈ E <;>
      [simp [he]; simp [he, Function.notMem_support.mp fun hs ↦ he (hNE f hf hs)]]
  · rw [AddSubgroup.closure_le]; rintro _ ⟨f, hf, a, rfl⟩
    exact smul_mem_groupChainSubgroup hf (hNE f hf) a

/-- **Arrowsmith--Jaeger (1982), Proposition 1**: for a regular chain group `N` on a finite
ground set `E` and any additive Abelian group `A`, a map `g : α → A` belongs to
`groupChainSubgroup E N A` if and only if `Function.support g ⊆ E` and `g` is orthogonal to every
integer chain `h ∈ chainGroupOrtho E N`. -/
theorem IsRegularChainGroup.mem_groupChainSubgroup_iff {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) (A : Type*) [AddCommGroup A] (g : α → A) :
    g ∈ groupChainSubgroup E N A ↔
      Function.support g ⊆ E ∧ ∀ h ∈ chainGroupOrtho E N, ∑ᶠ e : α, h e • g e = 0 := by
  classical
  refine ⟨fun hg ↦ ⟨support_subset_of_mem_groupChainSubgroup hg, fun h hh ↦ ?_⟩,
    fun ⟨hgE, hortho⟩ ↦ ?_⟩
  · have ⟨_, hh_fin, hh_sum⟩ := (mem_chainGroupOrtho_iff E N h).mp hh
    rw [groupChainSubgroup_def] at hg
    have hs : ∀ k ∈ AddSubgroup.closure {u : α → A | ∃ f ∈ N, ∃ a : A,
        u = E.indicator (fun e ↦ f e • a)}, (fun e ↦ h e • k e).HasFiniteSupport := fun k hk ↦
      (hE.subset (support_subset_of_mem_groupChainSubgroup
        (groupChainSubgroup_def E N A ▸ hk))).subset fun e he h0 ↦ he (by simp [h0])
    refine AddSubgroup.closure_induction ?_ (by simp) ?_ ?_ hg
    · rintro _ ⟨f, hf, a, rfl⟩
      rw [show (fun e ↦ h e • E.indicator (fun x ↦ f x • a) e) = fun e ↦ (h e * f e) • a from
        funext fun e ↦ if he : e ∈ E then by simp [he, mul_smul]
          else by simp [he, Function.notMem_support.mp fun hs ↦ he (hN.support_subset hf hs)],
        ← finsum_smul' (mul_hasFiniteSupport_left hh_fin) a, hh_sum f hf, zero_smul]
    · intro _ _ hg₁ hg₂ ih₁ ih₂
      simp_rw [Pi.add_apply, smul_add]
      rw [finsum_add_distrib (hs _ hg₁) (hs _ hg₂), ih₁, ih₂, add_zero]
    · intro _ _ ih₁; simp_rw [Pi.neg_apply, smul_neg, finsum_neg_distrib, ih₁, neg_zero]
  · obtain ⟨r, U, hU, rfl⟩ := hN
    obtain ⟨B, hB⟩ := (vectorMatroid ℚ (fun e i ↦ (U i e : ℚ)) E).exists_isBase
    obtain ⟨W, _, hW_diag, hW_off, _, _, hW_rowSpan, hfund_mem, _, _⟩ :=
      hU.exists_reduced_basis_matrix hE hB
    have hBE : B ⊆ E := hB.subset_ground; have hBfin : B.Finite := hE.subset hBE
    let _ : Fintype B := hBfin.fintype; have hEB : (E \ B).Finite := hE.sdiff
    let sEB : Finset α := hEB.toFinset
    have hg_rel : ∀ b : B, g b.val = ∑ j ∈ sEB, W.fundChain j b.val • g j := fun b ↦ by
      have h0 := hortho (E.indicator (W b)) ((orthoChainGroup_eq_chainGroupOrtho U E).symm ▸
        (U.rowSpanChainGroup_le_orthoChainGroup hE (hW_rowSpan b)))
      have hs0 : Function.support (fun e ↦ E.indicator (W b) e • g e) ⊆ hE.toFinset :=
        fun e he ↦ hE.mem_toFinset.mpr (hgE (fun h0' ↦ he (by simp [h0'])))
      rw [finsum_eq_finsetSum_of_support_subset _ hs0,
        ← Finset.sum_filter_add_sum_filter_not hE.toFinset (· ∈ B), Finset.sum_eq_single b.val
        (fun x hx hxb ↦ by
          rw [Set.indicator_of_mem (hE.mem_toFinset.mp (Finset.mem_filter.mp hx).1), hW_off b
            ⟨x, (Finset.mem_filter.mp hx).2⟩ (fun h ↦ hxb (congr_arg Subtype.val h).symm),
            zero_smul]) (fun h ↦ (h (Finset.mem_filter.mpr ⟨hE.mem_toFinset.mpr (hBE b.property),
              b.property⟩)).elim), Set.indicator_of_mem (hBE b.property), hW_diag b, one_smul,
        show ∑ j ∈ hE.toFinset.filter (· ∉ B), E.indicator (W b) j • g j =
            -∑ j ∈ sEB, W.fundChain j b.val • g j from by
          rw [show hE.toFinset.filter (· ∉ B) = sEB from by ext x; simp [sEB, mem_sdiff],
            ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjEB := hEB.mem_toFinset.mp hj
          rw [Set.indicator_of_mem hjEB.1,
            Matrix.fundChain_of_mem W (fun (h : b.val =
                j) ↦ hjEB.2 (h ▸ b.property)) b.property, neg_smul,
            neg_neg], ← sub_eq_add_neg] at h0
      exact eq_of_sub_eq_zero h0
    rw [show g = ∑ j ∈ sEB, (fun e ↦ W.fundChain j e • g j) from funext fun e ↦ by
      simp only [Finset.sum_apply]
      by_cases heE : e ∈ E
      · by_cases heB : e ∈ B
        · exact hg_rel ⟨e, heB⟩
        · rw [Finset.sum_eq_single e (fun _ _ hne ↦ by
            rw [Matrix.fundChain_of_notMem W hne.symm heB, zero_smul])
            (fun h ↦ (h (hEB.mem_toFinset.mpr ⟨heE, heB⟩)).elim)]; simp
      · rw [Function.notMem_support.mp fun hs ↦ heE (hgE hs), eq_comm]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.notMem_support.mp fun hs ↦ heE ((Matrix.support_fundChain_subset W j).trans
            (insert_subset (hEB.mem_toFinset.mp hj).1 hBE) hs), zero_smul]]
    exact AddSubgroup.sum_mem _ fun j hj ↦ smul_mem_groupChainSubgroup
      (hfund_mem j (hEB.mem_toFinset.mp hj))
      ((Matrix.support_fundChain_subset W j).trans (insert_subset (hEB.mem_toFinset.mp hj).1 hBE))
      (g j)

end GroupChainSubgroup

/-! ### 7. Deletion and Contraction of Regular Chain Groups -/

section Minors

variable {α : Type*}

/-- Element deletion of a chain group `N ≤ (α → ℤ)` at `e : α`: chains in `N` vanishing at `e`. -/
def deleteElemChainGroup (N : AddSubgroup (α → ℤ)) (e : α) : AddSubgroup (α → ℤ) where
  carrier := {f : α → ℤ | f ∈ N ∧ f e = 0}
  zero_mem' := ⟨N.zero_mem, rfl⟩
  add_mem' {f g} hf hg := ⟨N.add_mem hf.1 hg.1, by simp [hf.2, hg.2]⟩
  neg_mem' {f} hf := ⟨N.neg_mem hf.1, by simp [hf.2]⟩

/-- Membership characterization for `Matroid.deleteElemChainGroup`. -/
@[simp]
theorem mem_deleteElemChainGroup_iff (N : AddSubgroup (α → ℤ)) (e : α) (f : α → ℤ) :
    f ∈ deleteElemChainGroup N e ↔ f ∈ N ∧ f e = 0 := by rfl

/-- Deleting `e` from the matrix chain group `U.chainGroup E` yields `U.chainGroup (E \ {e})`. -/
theorem deleteElemChainGroup_chainGroup {m : Type*} (U : Matrix m α ℤ) (E : Set α) (e : α) :
    deleteElemChainGroup (U.chainGroup E) e = U.chainGroup (E \ {e}) := by
  ext f; simp only [mem_deleteElemChainGroup_iff, Matrix.mem_chainGroup_iff]
  exact ⟨fun ⟨⟨hfE, hfFin, hU⟩, hfe⟩ ↦ ⟨fun x hx ↦ ⟨hfE hx, fun hxe ↦ hx (hxe ▸ hfe)⟩, hfFin, hU⟩,
    fun ⟨hfE, hfFin, hU⟩ ↦ ⟨⟨hfE.trans sdiff_subset, hfFin, hU⟩,
      Function.notMem_support.mp fun h ↦ (hfE h).2 rfl⟩⟩

/-- Element deletion preserves `Matroid.IsRegularChainGroup`. -/
theorem IsRegularChainGroup.deleteElem {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (e : α) :
    IsRegularChainGroup (E \ {e}) (deleteElemChainGroup N e) := by
  obtain ⟨r, U, hU, rfl⟩ := hN; exact ⟨r, U, hU, deleteElemChainGroup_chainGroup U E e⟩

/-- The chain-group matroid of `deleteElemChainGroup N e` on `E \ {e}` equals
`(chainGroupMatroid E N) ＼ {e}`. -/
theorem IsRegularChainGroup.chainGroupMatroid_deleteElem {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (e : α) :
    chainGroupMatroid (E \ {e}) (deleteElemChainGroup N e) = (chainGroupMatroid E N) ＼ {e} := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [chainGroupMatroid_ground] at hI
  rw [chainGroupMatroid_indep_iff (hN.deleteElem e), deleteElem_indep_iff,
    chainGroupMatroid_indep_iff hN]
  have heI : e ∉ I := fun he ↦ (hI he).2 rfl
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨⟨hI.trans sdiff_subset, fun f hf hfI ↦ hmin f
    ((mem_deleteElemChainGroup_iff N e f).mpr
      ⟨hf, Function.notMem_support.mp fun hs ↦ heI (hfI hs)⟩) hfI⟩, heI⟩,
    fun ⟨⟨_, hmin⟩, _⟩ ↦ ⟨hI, fun f hf hfI ↦ hmin f
      ((mem_deleteElemChainGroup_iff N e f).mp hf).1 hfI⟩⟩

/-- Element contraction of a chain group `N ≤ (α → ℤ)` on `E` at `e : α`: restrictions
`(E \ {e}).indicator f` of chains `f ∈ N`. -/
noncomputable def contractElemChainGroup (E : Set α) (N : AddSubgroup (α → ℤ)) (e : α) :
    AddSubgroup (α → ℤ) where
  carrier := {g : α → ℤ | ∃ f ∈ N, g = (E \ {e}).indicator f}
  zero_mem' := ⟨0, N.zero_mem, by simp⟩
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    obtain ⟨f₁, hf₁, rfl⟩ := hg₁; obtain ⟨f₂, hf₂, rfl⟩ := hg₂
    exact ⟨f₁ + f₂, N.add_mem hf₁ hf₂, (Set.indicator_add (E \ {e}) f₁ f₂).symm⟩
  neg_mem' {g} hg := by
    obtain ⟨f, hf, rfl⟩ := hg; exact ⟨-f, N.neg_mem hf, (Set.indicator_neg (E \ {e}) f).symm⟩

/-- Membership characterization for `Matroid.contractElemChainGroup`. -/
theorem mem_contractElemChainGroup_iff (E : Set α) (N : AddSubgroup (α → ℤ)) (e : α)
    (g : α → ℤ) : g ∈ contractElemChainGroup E N e ↔ ∃ f ∈ N, g = (E \ {e}).indicator f := by
  rfl

/-- When all chains in `N` are supported in `E`, `g ∈ contractElemChainGroup E N e` holds iff
`g e = 0` and `g` agrees outside `e` with some `f ∈ N`. -/
theorem mem_contractElemChainGroup_iff_of_support_subset {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hNE : ∀ f ∈ N, Function.support f ⊆ E) (e : α) (g : α → ℤ) :
    g ∈ contractElemChainGroup E N e ↔ g e = 0 ∧ ∃ f ∈ N, ∀ x : α, x ≠ e → g x = f x := by
  rw [mem_contractElemChainGroup_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩; refine ⟨by simp, f, hf, fun x hx ↦ ?_⟩
    by_cases hxE : x ∈ E <;>
      [simp [hxE, hx]; simp [hxE, Function.notMem_support.mp fun hs ↦ hxE (hNE f hf hs)]]
  · rintro ⟨hge, f, hf, hfg⟩; refine ⟨f, hf, funext fun x ↦ ?_⟩
    by_cases hxe : x = e
    · simp [hxe, hge]
    · by_cases hxE : x ∈ E <;> [simp [hxE, hxe, hfg x hxe];
        simp [hxE, hfg x hxe, Function.notMem_support.mp fun hs ↦ hxE (hNE f hf hs)]]

private lemma mul_sdiff_singleton_indicator_eq {E : Set α} {e : α} {u f : α → ℤ}
    (hf : Function.support f ⊆ E) (hue : u e = 0) :
    (fun x ↦ u x * (E \ {e}).indicator f x) = fun x ↦ u x * f x := by
  classical
  refine funext fun x ↦ if hxe : x = e then by simp [hxe, hue]
    else if hxE : x ∈ E then by simp [hxE, hxe]
    else by simp [hxE, Function.notMem_support.mp fun hs ↦ hxE (hf hs)]

private lemma contractElem_nonloop_aux {r : ℕ} (U : Matrix (Fin r) α ℤ)
    (hU : U.IsTotallyUnimodular) {E : Set α} (hE : E.Finite) {e : α} (heE : e ∈ E)
    (heNL : (vectorMatroid ℚ (fun x i ↦ (U i x : ℚ)) E).IsNonloop e) :
    ∃ (r' : ℕ) (U' : Matrix (Fin r') α ℤ), U'.IsTotallyUnimodular ∧
      contractElemChainGroup E (U.chainGroup E) e = U'.chainGroup (E \ {e}) ∧
      chainGroupMatroid (E \ {e}) (U'.chainGroup (E \ {e})) =
        (chainGroupMatroid E (U.chainGroup E)) ／ {e} := by
  classical
  let M := vectorMatroid ℚ (fun x i ↦ (U i x : ℚ)) E
  have hMeq : chainGroupMatroid E (U.chainGroup E) = M := chainGroupMatroid_eq_vectorMatroid hU E
  obtain ⟨B, hB, heB_sub⟩ := heNL.indep.exists_isBase_superset
  have heB : e ∈ B := heB_sub (mem_singleton e)
  obtain ⟨W, hW_TU, hW_diag, hW_off, _, hchain_eq, _, _, _, _⟩ :=
    hU.exists_reduced_basis_matrix hE hB
  let _ : Fintype B := (hE.subset hB.subset_ground).fintype
  let B' := {b : B // b.val ≠ e}; let W' : Matrix B' α ℤ := W.submatrix Subtype.val id
  let eFin : Fin (Fintype.card B') ≃ B' := (Fintype.equivFin B').symm
  let U' : Matrix (Fin (Fintype.card B')) α ℤ := W'.submatrix eFin id
  have hU'_TU : U'.IsTotallyUnimodular := (hW_TU.submatrix Subtype.val id).submatrix eFin id
  have hU'_chain : U'.chainGroup (E \ {e}) = W'.chainGroup (E \ {e}) := by
    ext f; simp only [Matrix.mem_chainGroup_iff, Matrix.submatrix_apply, id_eq, U']
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h b' ↦ by simpa using h (eFin.symm b'), fun h i ↦ h (eFin i)⟩
  have hcon_eq : contractElemChainGroup E (U.chainGroup E) e = U'.chainGroup (E \ {e}) := by
    rw [hU'_chain, hchain_eq]; ext g
    rw [mem_contractElemChainGroup_iff, Matrix.mem_chainGroup_iff_of_finite W' hE.sdiff]
    constructor
    · rintro ⟨f, hf, rfl⟩; refine ⟨Set.support_indicator_subset, fun b' ↦ ?_⟩
      simp_rw [W', Matrix.submatrix_apply, id_eq]
      rw [mul_sdiff_singleton_indicator_eq ((Matrix.mem_chainGroup_iff W E f).mp hf).1
        (hW_off b'.val ⟨e, heB⟩ (fun h ↦ b'.property (congr_arg Subtype.val h)))]
      exact ((Matrix.mem_chainGroup_iff W E f).mp hf).2.2 b'.val
    · rintro ⟨hgE, hWg⟩
      let val : ℤ := -(∑ᶠ y : α, W ⟨e, heB⟩ y * g y)
      let f : α → ℤ := fun x ↦ if x = e then val else g x
      have hfg : ∀ x, x ≠ e → f x = g x := fun x hx ↦ by simp [f, hx]
      have hf_supp : Function.support f ⊆ E := fun x hx ↦ if hxe : x = e then hxe ▸ heE else
        (hgE (by rwa [Function.mem_support, hfg x hxe] at hx)).1
      have hf_mem : f ∈ W.chainGroup E := by
        rw [Matrix.mem_chainGroup_iff_of_finite W hE]; refine ⟨hf_supp, fun b ↦ ?_⟩
        by_cases hb : b = ⟨e, heB⟩
        · have hsf : Function.support (fun y ↦ W ⟨e, heB⟩ y * f y) ⊆ hE.toFinset :=
            fun y hy ↦ hE.mem_toFinset.mpr (hf_supp (mul_ne_zero_iff.mp hy).2)
          have hsg : Function.support (fun y ↦ W ⟨e, heB⟩ y * g y) ⊆ hE.toFinset :=
            fun y hy ↦ hE.mem_toFinset.mpr (hgE (mul_ne_zero_iff.mp hy).2).1
          rw [hb, finsum_eq_finsetSum_of_support_subset _ hsf,
            ← Finset.add_sum_erase _ _ (hE.mem_toFinset.mpr heE),
            show f e = val from by simp [f], hW_diag ⟨e, heB⟩, one_mul,
            show ∑ y ∈ hE.toFinset.erase e, W ⟨e, heB⟩ y * f y =
                ∑ y ∈ hE.toFinset, W ⟨e, heB⟩ y * g y from by
              rw [← Finset.add_sum_erase _ _ (hE.mem_toFinset.mpr heE),
                show g e = 0 from Function.notMem_support.mp fun hs ↦ (hgE hs).2 rfl,
                mul_zero, zero_add]
              exact Finset.sum_congr rfl fun y hy ↦ by rw [hfg y (Finset.ne_of_mem_erase hy)],
            ← finsum_eq_finsetSum_of_support_subset _ hsg]
          exact neg_add_cancel _
        · have hb_ne : b.val ≠ e := fun h ↦ hb (Subtype.ext h)
          rw [show (fun y ↦ W b y * f y) = fun y ↦ W' ⟨b, hb_ne⟩ y * g y from funext fun y ↦
            if hye : y = e then by simp [W', hye, hW_off b ⟨e, heB⟩ hb]
            else by simp [W', hfg y hye]]
          exact hWg ⟨b, hb_ne⟩
      exact ⟨f, hf_mem, funext fun x ↦ if hx : x ∈ E \ {e} then by simp [hx, hfg x hx.2]
        else by simp [hx, Function.notMem_support.mp fun hs ↦ hx (hgE hs)]⟩
  refine ⟨Fintype.card B', U', hU'_TU, hcon_eq, ?_⟩
  rw [chainGroupMatroid_eq_vectorMatroid hU'_TU (E \ {e}), hMeq]
  refine ext_indep (by simp [M]) fun I hI ↦ ?_
  rw [vectorMatroid_ground] at hI; have heI : e ∉ I := fun he ↦ (hI he).2 rfl
  rw [vectorMatroid_indep_iff_chainGroup, heNL.contractElem_indep_iff,
    vectorMatroid_indep_iff_chainGroup, ← hcon_eq, hchain_eq]
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨heI, insert_subset heE (hI.trans sdiff_subset), fun f hf hfI ↦ ?_⟩,
    fun ⟨_, _, hmin⟩ ↦ ⟨hI, fun g hg hgI ↦ ?_⟩⟩
  · have hg0 : (E \ {e}).indicator f = 0 := hmin _ ⟨f, hf, rfl⟩ fun x hx ↦
      (hfI (fun h0 ↦ hx (by simp [h0]))).elim (fun h ↦ (hx (by simp [h])).elim) id
    have hf_sub_e : Function.support f ⊆ {e} := fun x hx ↦ by
      by_contra hne; exact hx ((Set.indicator_of_mem (s := E \ {e})
        ⟨((Matrix.mem_chainGroup_iff W E f).mp hf).1 hx, hne⟩ f) ▸ congr_fun hg0 x)
    have hrow := ((Matrix.mem_chainGroup_iff W E f).mp hf).2.2 ⟨e, heB⟩
    rw [finsum_eq_single _ e fun x hne ↦ by
      simp [Function.notMem_support.mp fun hs ↦ hne (hf_sub_e hs)],
      hW_diag ⟨e, heB⟩, one_mul] at hrow
    exact funext fun x ↦ if hxe : x = e then hxe ▸ hrow
      else Function.notMem_support.mp fun hs ↦ hxe (hf_sub_e hs)
  · obtain ⟨f, hf, rfl⟩ := (mem_contractElemChainGroup_iff _ _ _ _).mp hg
    suffices f = 0 by simp [this]
    refine hmin f hf fun x hx ↦ if hxe : x = e then hxe ▸ mem_insert e I
      else mem_insert_of_mem e (hgI (by
        rw [Function.mem_support, Set.indicator_of_mem (s := E \ {e})
          ⟨((Matrix.mem_chainGroup_iff W E f).mp hf).1 hx, hxe⟩]; exact hx))

private lemma contractElem_aux {r : ℕ} (U : Matrix (Fin r) α ℤ) (hU : U.IsTotallyUnimodular)
    {E : Set α} (hE : E.Finite) (e : α) :
    ∃ (r' : ℕ) (U' : Matrix (Fin r') α ℤ), U'.IsTotallyUnimodular ∧
      contractElemChainGroup E (U.chainGroup E) e = U'.chainGroup (E \ {e}) ∧
      chainGroupMatroid (E \ {e}) (U'.chainGroup (E \ {e})) =
        (chainGroupMatroid E (U.chainGroup E)) ／ {e} := by
  classical
  let M := vectorMatroid ℚ (fun x i ↦ (U i x : ℚ)) E
  have hMeq : chainGroupMatroid E (U.chainGroup E) = M := chainGroupMatroid_eq_vectorMatroid hU E
  by_cases heE : e ∈ E
  · by_cases heLoop : M.IsLoop e
    · have hcol0 : ∀ i : Fin r, U i e = 0 := fun i ↦ by
        by_contra hi₀
        refine heLoop.not_indep_of_mem (mem_singleton e)
          (vectorMatroid_indep_iff.mpr ⟨singleton_subset_iff.mpr heE, ?_⟩)
        rw [Fintype.linearIndependent_iff]; intro c hc x
        obtain rfl : x = ⟨e, rfl⟩ := Subtype.ext x.property
        have h0 := congr_fun hc i
        simp only [Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, mul_eq_zero] at h0
        exact h0.resolve_right (Int.cast_ne_zero.mpr hi₀)
      have hcon_eq : contractElemChainGroup E (U.chainGroup E) e = U.chainGroup (E \ {e}) := by
        ext g; rw [mem_contractElemChainGroup_iff, Matrix.mem_chainGroup_iff_of_finite U hE.sdiff]
        refine ⟨?_, fun ⟨hgE, hUg⟩ ↦ ⟨g, (Matrix.mem_chainGroup_iff_of_finite U hE g).mpr
          ⟨hgE.trans sdiff_subset, hUg⟩, (Set.indicator_eq_self.mpr hgE).symm⟩⟩
        rintro ⟨f, hf, rfl⟩; refine ⟨Set.support_indicator_subset, fun i ↦ ?_⟩
        rw [mul_sdiff_singleton_indicator_eq
          ((Matrix.mem_chainGroup_iff U E f).mp hf).1 (hcol0 i)]
        exact ((Matrix.mem_chainGroup_iff U E f).mp hf).2.2 i
      refine ⟨r, U, hU, hcon_eq, ?_⟩
      rw [hMeq, contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr heLoop),
        ← deleteElemChainGroup_chainGroup U E e, ← hMeq]
      exact (isRegularChainGroup_of_isTotallyUnimodular hU E).chainGroupMatroid_deleteElem e
    · exact contractElem_nonloop_aux U hU hE heE
        ((M.not_isLoop_iff (by simpa [M] using heE)).mp heLoop)
  · have hEsdiff : E \ {e} = E := sdiff_singleton_eq_self heE
    have hcon_eq : contractElemChainGroup E (U.chainGroup E) e = U.chainGroup (E \ {e}) := by
      rw [hEsdiff]; ext g; rw [mem_contractElemChainGroup_iff]
      exact ⟨fun ⟨f, hf, hgf⟩ ↦ by
        rwa [hgf, hEsdiff, Set.indicator_eq_self.mpr ((Matrix.mem_chainGroup_iff U E f).mp hf).1],
        fun hg ↦ ⟨g, hg, (hEsdiff ▸ Set.indicator_eq_self.mpr
          ((Matrix.mem_chainGroup_iff U E g).mp hg).1).symm⟩⟩
    exact ⟨r, U, hU, hcon_eq, by
      rw [hEsdiff, hMeq, contractElem_eq_self (by simpa [M] using heE)]⟩

/-- Element contraction preserves `Matroid.IsRegularChainGroup` on a finite ground set. -/
theorem IsRegularChainGroup.contractElem {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) (e : α) :
    IsRegularChainGroup (E \ {e}) (contractElemChainGroup E N e) := by
  obtain ⟨r, U, hU, rfl⟩ := hN
  obtain ⟨r', U', hU', hcon, _⟩ := contractElem_aux U hU hE e; exact ⟨r', U', hU', hcon⟩

/-- The chain-group matroid of `contractElemChainGroup E N e` on `E \ {e}` equals
`(chainGroupMatroid E N) ／ {e}`. -/
theorem IsRegularChainGroup.chainGroupMatroid_contractElem {E : Set α} {N : AddSubgroup (α → ℤ)}
    (hN : IsRegularChainGroup E N) (hE : E.Finite) (e : α) :
    chainGroupMatroid (E \ {e}) (contractElemChainGroup E N e) =
      (chainGroupMatroid E N) ／ {e} := by
  obtain ⟨r, U, hU, rfl⟩ := hN
  obtain ⟨r', U', _, hcon, hmat⟩ := contractElem_aux U hU hE e; rw [hcon, hmat]

end Minors

/-! ### 8. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def triMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else if j.val = 1 then 0 else -1)
    else (if j.val = 0 then 0 else 1)

private lemma isTotallyUnimodular_triMatrix : triMatrix.IsTotallyUnimodular := by
  intro k f g hf _
  match k with
  | 0 => exact ⟨1, by simp⟩
  | 1 =>
    have h1 : ∀ a b, triMatrix a b = 0 ∨ triMatrix a b = 1 ∨ triMatrix a b = -1 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [triMatrix]
    rcases h1 (f 0) (g 0) with h | h | h <;>
      [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩; exact ⟨-1, by simp [h]⟩]
  | 2 =>
    have h2 : ∀ (f' : Fin 2 → Fin 2) (g' : Fin 2 → Fin 3), (triMatrix.submatrix f' g').det = 0 ∨
        (triMatrix.submatrix f' g').det = 1 ∨ (triMatrix.submatrix f' g').det = -1 := by decide
    rcases h2 f g with h | h | h <;>
      [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩; exact ⟨-1, by simp [h]⟩]
  | k + 3 => exfalso; have := Fintype.card_le_of_injective f hf; simp at this

private lemma not_tu_of_entry_two {m α : Type*} (U : Matrix m α ℤ) (i : m) (j : α)
    (hij : U i j = 2) : ¬ U.IsTotallyUnimodular := fun hTU ↦ by
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff U).mp hTU 1 (fun _ ↦ i) (fun _ ↦ j)
  rw [show (U.submatrix (fun _ : Fin 1 ↦ i) (fun _ ↦ j)).det = 2 by simp [hij]] at hs
  cases s <;> simp at hs

/-- **Non-vacuity witness**: there exists a regular chain group on `Fin 3` (the graphic chain
group of $K_3$) admitting a primitive chain with full support `Set.univ`, a `3`-circuit, a
`2`-element base, and a nontrivial `ZMod 3`-valued chain. -/
theorem exists_nontrivial_regularChainGroup_witness :
    ∃ (N : AddSubgroup (Fin 3 → ℤ)) (c : Fin 3 → ℤ) (B : Set (Fin 3)) (g : Fin 3 → ZMod 3),
      IsRegularChainGroup Set.univ N ∧ IsPrimitiveChain N c ∧
      Function.support c = Set.univ ∧ (chainGroupMatroid Set.univ N).IsCircuit Set.univ ∧
      (chainGroupMatroid Set.univ N).IsBase B ∧ B.ncard = 2 ∧
      g ≠ 0 ∧ g ∈ groupChainSubgroup Set.univ N (ZMod 3) := by
  let N := triMatrix.chainGroup Set.univ; let c : Fin 3 → ℤ := ![1, -1, 1]
  let B : Set (Fin 3) := {0, 1}; let g : Fin 3 → ZMod 3 := ![1, 2, 1]
  have hN := isRegularChainGroup_of_isTotallyUnimodular isTotallyUnimodular_triMatrix Set.univ
  have hc_mem : c ∈ N := by
    rw [Matrix.mem_chainGroup_iff_of_finite triMatrix Set.finite_univ]
    refine ⟨subset_univ _, fun i ↦ ?_⟩
    rw [finsum_eq_sum_of_fintype]; fin_cases i <;> simp [triMatrix, c, Fin.sum_univ_three]
  have hc_supp : Function.support c = Set.univ := by ext x; fin_cases x <;> simp [c]
  have hc_prim : IsPrimitiveChain N c := by
    rw [isPrimitiveChain_iff, isElementaryChain_iff]
    refine ⟨⟨hc_mem, fun h0 ↦ by have := congr_fun h0 0; simp [c] at this,
      fun g' hg'N hg'0 _ ↦ ?_⟩, fun e ↦ by fin_cases e <;> simp [c]⟩
    have hg'_eq := ((Matrix.mem_chainGroup_iff_of_finite triMatrix Set.finite_univ g').mp hg'N).2
    have h0' := hg'_eq 0; have h1' := hg'_eq 1
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at h0' h1'; simp [triMatrix] at h0' h1'
    have h0 : g' 0 ≠ 0 := fun hz ↦ hg'0 <| funext fun x ↦ by
      have h1 : g' 1 = 0 := by omega
      have h2 : g' 2 = 0 := by omega
      fin_cases x <;> assumption
    have hnz : g' 0 ≠ 0 ∧ g' 1 ≠ 0 ∧ g' 2 ≠ 0 :=
      ⟨h0, fun h ↦ h0 (by omega), fun h ↦ h0 (by omega)⟩
    rw [hc_supp]; ext x; fin_cases x <;> simp [hnz]
  have hcirc : (chainGroupMatroid Set.univ N).IsCircuit Set.univ := by
    simpa [hc_supp] using hN.isCircuit_of_isElementaryChain ((isPrimitiveChain_iff.mp hc_prim).1)
  have hB_ind : (chainGroupMatroid Set.univ N).Indep B := by
    rw [chainGroupMatroid_indep_iff hN]; refine ⟨subset_univ _, fun f hfN hfB ↦ ?_⟩
    have hf2 : f 2 = 0 := Function.notMem_support.mp fun hs ↦ by have := hfB hs; simp [B] at this
    have hf_eq := ((Matrix.mem_chainGroup_iff_of_finite triMatrix Set.finite_univ f).mp hfN).2
    have h0' := hf_eq 0; have h1' := hf_eq 1
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at h0' h1'; simp [triMatrix, hf2] at h0' h1'
    have hf0 : f 0 = 0 := by omega
    have hf1 : f 1 = 0 := by omega
    ext x; fin_cases x <;> assumption
  have hB : (chainGroupMatroid Set.univ N).IsBase B := by
    rw [isBase_iff_maximal_indep, maximal_iff]; refine ⟨hB_ind, fun J hJ hBJ ↦ ?_⟩
    by_contra hne; obtain ⟨x, hxJ, hxB⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hBJ hne)
    have hx2 : x = 2 := by fin_cases x <;> simp_all [B]
    have hJ0 : (0 : Fin 3) ∈ J := hBJ (by simp [B])
    have hJ1 : (1 : Fin 3) ∈ J := hBJ (by simp [B])
    exact hcirc.not_indep ((show J = Set.univ from by
      ext y; fin_cases y <;> simp [hJ0, hJ1, hx2 ▸ hxJ]) ▸ hJ)
  have hBcard : B.ncard = 2 := by
    rw [show B = ({0, 1} : Finset (Fin 3)) from by ext x; simp [B], ncard_coe_finset]; decide
  have hg_mem : g ∈ groupChainSubgroup Set.univ N (ZMod 3) := by
    rw [show g = fun e ↦ c e • (1 : ZMod 3) from funext fun x ↦ by fin_cases x <;> decide]
    exact smul_mem_groupChainSubgroup hc_mem (subset_univ _) (1 : ZMod 3)
  exact ⟨N, c, B, g, hN, hc_prim, hc_supp, hcirc, hB, hBcard,
    fun h0 ↦ by have := congr_fun h0 0; simp [g] at this, hg_mem⟩

/-- **Sharpness witness 1 (non-TU elementary chains)**: the non-TU matrix `[2, -1]` defines a
chain group on `Fin 2` possessing an elementary chain `![1, 2]` with full support, yet having no
primitive chains and failing `IsRegularChainGroup`. -/
theorem exists_nonTU_elementaryChain_without_primitive :
    ∃ (U : Matrix (Fin 1) (Fin 2) ℤ) (f : Fin 2 → ℤ),
      ¬ U.IsTotallyUnimodular ∧ IsElementaryChain (U.chainGroup Set.univ) f ∧
      (¬ ∃ c : Fin 2 → ℤ, IsPrimitiveChain (U.chainGroup Set.univ) c) ∧
      ¬ IsRegularChainGroup Set.univ (U.chainGroup Set.univ) := by
  let U : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j.val = 0 then 2 else -1
  let f : Fin 2 → ℤ := ![1, 2]
  have hf_mem : f ∈ U.chainGroup Set.univ := by
    rw [Matrix.mem_chainGroup_iff_of_finite U Set.finite_univ]; refine ⟨subset_univ _, fun i ↦ ?_⟩
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]; fin_cases i; simp [U, f]
  have hf_elem : IsElementaryChain (U.chainGroup Set.univ) f := by
    rw [isElementaryChain_iff]
    refine ⟨hf_mem, fun h0 ↦ by have := congr_fun h0 0; simp [f] at this, fun g hg hg0 _ ↦ ?_⟩
    have hg_eq := ((Matrix.mem_chainGroup_iff_of_finite U Set.finite_univ g).mp hg).2 0
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at hg_eq; simp [U] at hg_eq
    have h0 : g 0 ≠ 0 := fun hz ↦ hg0 <| funext fun x ↦ by
      have h1 : g 1 = 0 := by omega
      fin_cases x <;> assumption
    have hnz : g 0 ≠ 0 ∧ g 1 ≠ 0 := ⟨h0, fun h ↦ h0 (by omega)⟩
    rw [show Function.support f = Set.univ from by ext x; fin_cases x <;> simp [f]]
    ext x; fin_cases x <;> simp [hnz]
  have hno_prim : ¬ ∃ c : Fin 2 → ℤ, IsPrimitiveChain (U.chainGroup Set.univ) c := by
    rintro ⟨c, hc⟩; rw [isPrimitiveChain_iff, isElementaryChain_iff] at hc
    have hc_eq := ((Matrix.mem_chainGroup_iff_of_finite U Set.finite_univ c).mp hc.1.1).2 0
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at hc_eq; simp [U] at hc_eq
    rcases hc.2 0 with h0 | h1 | hm1
    · have h1' : c 1 = 0 := by omega
      exact hc.1.2.1 (funext fun x ↦ by fin_cases x <;> assumption)
    · rcases hc.2 1 with h | h | h <;> omega
    · rcases hc.2 1 with h | h | h <;> omega
  exact ⟨U, f, not_tu_of_entry_two U 0 0 (by simp [U]), hf_elem, hno_prim, fun hreg ↦
    let ⟨c, hc, _⟩ :=
      hreg.exists_isPrimitiveChain_smul_of_isElementaryChain Set.finite_univ hf_elem
    hno_prim ⟨c, hc⟩⟩

/-- **Sharpness witness 2 (non-TU orthogonal vs. row-span gap)**: for the non-TU matrix `[2]`
on `Fin 1`, `U.orthoChainGroup Set.univ ≠ U.rowSpanChainGroup Set.univ`. -/
theorem exists_nonTU_orthoChainGroup_ne_rowSpanChainGroup :
    ∃ U : Matrix (Fin 1) (Fin 1) ℤ,
      ¬ U.IsTotallyUnimodular ∧ U.orthoChainGroup Set.univ ≠ U.rowSpanChainGroup Set.univ := by
  let U : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
  refine ⟨U, not_tu_of_entry_two U 0 0 rfl, fun heq ↦ ?_⟩
  let g : Fin 1 → ℤ := fun _ ↦ 1
  have hg_ortho : g ∈ U.orthoChainGroup Set.univ := by
    rw [Matrix.mem_orthoChainGroup_iff_of_finite U Set.finite_univ]
    refine ⟨subset_univ _, fun f hf ↦ ?_⟩
    have hf0 := ((Matrix.mem_chainGroup_iff_of_finite U Set.finite_univ f).mp hf).2 0
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_one] at hf0; simp [U] at hf0
    rw [finsum_eq_sum_of_fintype]; simp [g, show f 0 = 0 by omega]
  have heven : ∀ h ∈ U.rowSpanChainGroup Set.univ, Even (h 0) := fun h hh ↦ by
    rw [Matrix.rowSpanChainGroup_def] at hh
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩ (fun _ _ _ _ hx hy ↦ hx.add hy)
      (fun _ _ hx ↦ hx.neg) hh
    rintro _ ⟨i, rfl⟩; exact ⟨1, by simp [U]⟩
  obtain ⟨k, hk⟩ := heven g (heq ▸ hg_ortho); simp [g] at hk; omega

end Witnesses

end Matroid
