module

public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Schubert Hyperplanes, Block Decompositions, and Schubert Decomposability

This module develops consecutive block-end decompositions of Schubert indices, Schubert
hyperplanes in ambient Pl\"ucker space, exterior wedge hyperplanes, Schubert decomposability
of exterior vectors and hyperplanes (Ghorpade–Singh Definition 2.1), and ambient flag truncation
invariance to the terminal Schubert flag step under standard Lean axioms.

## Main declarations

* **Consecutive block ends**: `Grassmannian.schubertBlockEnds`,
  `Grassmannian.schubertBlockEnds_eq_empty_iff`, `Grassmannian.schubertFullBlockEnds`,
  `Grassmannian.schubertBlockEnds_consecutive_sub`,
  `Grassmannian.exists_unique_schubertBlockEnd_decomp`.
* **Schubert hyperplanes and wedge hyperplanes**: `Grassmannian.IsSchubertHyperplane`,
  `Grassmannian.isSchubertHyperplane_iff_covBy_submodule`,
  `Grassmannian.dualAnnihilatorHyperplane`, `Grassmannian.isSchubertHyperplane_iff_exists_dual`,
  `Grassmannian.isSchubertHyperplane_inf_of_isCoatom`, `Grassmannian.wedgeHyperplane`,
  `Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane`.
* **Schubert decomposability and truncation**: `Grassmannian.IsSchubertDecomposableElem`,
  `Grassmannian.IsSchubertDecomposableHyperplane`,
  `Grassmannian.isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane`,
  `Grassmannian.isSchubertDecomposableHyperplane_independent_vol`,
  `Grassmannian.truncatedFlagBasis`, `Grassmannian.truncatedSchubertIndex`,
  `Grassmannian.isSchubertDecomposableHyperplane_truncated_iff`.

## References

* S. R. Ghorpade and P. Singh, *Minimum distance and the minimum weight codewords of Schubert
  codes*, Finite Fields Appl. 49 (2018), 1–28.
* S. R. Ghorpade and M. A. Tsfasman, *Schubert varieties, linear codes and enumerative
  combinatorics*, Finite Fields Appl. 11 (2005), 684–699.
* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Grassmannian

/-! ### 1. Consecutive Block Ends and Decomposition -/

section BlockEnds

/-- The 0-based indices `i : Fin ℓ` where a consecutive block of `α : Fin ℓ ↪o Fin m` ends
and a gap of at least `2` occurs before `i + 1`. -/
def schubertBlockEnds {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i ↦ ∃ hi : i.val + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.val + 1, hi⟩ : ℕ)

/-- Definitional unfolding of `Grassmannian.schubertBlockEnds`. -/
theorem schubertBlockEnds_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertBlockEnds α =
      Finset.univ.filter fun i ↦ ∃ hi : i.val + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.val + 1, hi⟩ : ℕ) := by
  rfl

/-- Membership characterization of `Grassmannian.schubertBlockEnds`. -/
@[simp, grind =]
theorem mem_schubertBlockEnds_iff {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} {i : Fin ℓ} :
    i ∈ schubertBlockEnds α ↔ ∃ hi : i.val + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.val + 1, hi⟩ : ℕ) := by
  simp [schubertBlockEnds_def]

/-- `schubertBlockEnds α` is empty if and only if `α` consists of a single consecutive block. -/
theorem schubertBlockEnds_eq_empty_iff {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertBlockEnds α = ∅ ↔
      ∀ i : Fin ℓ, (hi : i.val + 1 < ℓ) → (α ⟨i.val + 1, hi⟩ : ℕ) = (α i : ℕ) + 1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hnot := h i
    rw [mem_schubertBlockEnds_iff] at hnot
    push Not at hnot
    have hlt : (α i : ℕ) < (α ⟨i.val + 1, hi⟩ : ℕ) :=
      Fin.lt_def.mp (α.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))
    have hle := hnot hi
    omega
  · rcases mem_schubertBlockEnds_iff.mp hi with ⟨hidx, hgap⟩
    have heq := h i hidx
    omega

/-- The full block-end set of `α : Fin ℓ ↪o Fin m`, adjoining the terminal index `ℓ - 1` when
`0 < ℓ`. -/
def schubertFullBlockEnds {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : Finset (Fin ℓ) :=
  if hℓ : 0 < ℓ then insert ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ (schubertBlockEnds α) else ∅

/-- Definitional unfolding of `Grassmannian.schubertFullBlockEnds`. -/
theorem schubertFullBlockEnds_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertFullBlockEnds α =
      if hℓ : 0 < ℓ then insert ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ (schubertBlockEnds α)
      else ∅ := by
  rfl

/-- Membership characterization of `Grassmannian.schubertFullBlockEnds`. -/
@[simp, grind =]
theorem mem_schubertFullBlockEnds_iff {ℓ m : ℕ} {α : Fin ℓ ↪o Fin m} {i : Fin ℓ} :
    i ∈ schubertFullBlockEnds α ↔
      i.val + 1 = ℓ ∨ ∃ hi : i.val + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.val + 1, hi⟩ : ℕ) := by
  rw [schubertFullBlockEnds_def]
  split_ifs with hℓ
  · rw [Finset.mem_insert, mem_schubertBlockEnds_iff, Fin.ext_iff]
    dsimp
    constructor
    · rintro (heq | ⟨hi, hle⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hi, hle⟩
    · rintro (hlast | ⟨hi, hle⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hi, hle⟩
  · exact ⟨fun h ↦ False.elim (Finset.notMem_empty i h), fun _ ↦ absurd i.isLt (by omega)⟩

/-- Every gap endpoint in `schubertBlockEnds α` lies in `schubertFullBlockEnds α`. -/
theorem schubertBlockEnds_subset_schubertFullBlockEnds {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertBlockEnds α ⊆ schubertFullBlockEnds α := fun _ hi ↦
  mem_schubertFullBlockEnds_iff.mpr (Or.inr (mem_schubertBlockEnds_iff.mp hi))

/-- On any gap-free interval `[a, b]` inside `Fin ℓ`, `α` steps down by `1` at each step from `b`.
-/
theorem schubertBlockEnds_consecutive_sub {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) {a b : Fin ℓ}
    (hab : a ≤ b) (hgap : ∀ i : Fin ℓ, a ≤ i → i < b → i ∉ schubertBlockEnds α)
    {j : ℕ} (hj : j ≤ b.val - a.val) :
    j ≤ (α b : ℕ) ∧ (α ⟨b.val - j, by omega⟩ : ℕ) = (α b : ℕ) - j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases ih (by omega) with ⟨hk1, hk2⟩
    let i : Fin ℓ := ⟨b.val - (k + 1), by omega⟩
    have hi_a : a ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp [i]; omega)
    have hi_b : i < b := Fin.lt_def.mpr (by dsimp [i]; omega)
    have hnot := hgap i hi_a hi_b
    rw [mem_schubertBlockEnds_iff] at hnot
    push Not at hnot
    have hi1 : i.val + 1 < ℓ := by dsimp [i]; omega
    have hle := hnot hi1
    have hlt : (α i : ℕ) < (α ⟨i.val + 1, hi1⟩ : ℕ) :=
      Fin.lt_def.mp (α.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))
    have hsucc : (⟨i.val + 1, hi1⟩ : Fin ℓ) = ⟨b.val - k, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hsucc, hk2] at hle hlt
    exact ⟨by omega, by change (α i : ℕ) = (α b : ℕ) - (k + 1); omega⟩

/-- Existence and uniqueness of the full block-end decomposition for `0 < ℓ`:
`schubertFullBlockEnds α` is the unique finite set `S : Finset (Fin ℓ)` whose order embedding
`p` partitions `Fin ℓ` into maximal consecutive blocks ending at `ℓ - 1`. -/
theorem exists_unique_schubertBlockEnd_decomp {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    ∃! S : Finset (Fin ℓ),
      ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ∈ S ∧
      (∀ i : Fin ℓ, (hi : i.val + 1 < ℓ) → i ∉ S →
        (α ⟨i.val + 1, hi⟩ : ℕ) = (α i : ℕ) + 1) ∧
      (∀ i ∈ S, ∀ hi : i.val + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.val + 1, hi⟩ : ℕ)) := by
  refine ⟨schubertFullBlockEnds α, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact mem_schubertFullBlockEnds_iff.mpr (Or.inl (by dsimp; omega))
  · intro i hi hnot
    rw [mem_schubertFullBlockEnds_iff] at hnot
    push Not at hnot
    have hlt : (α i : ℕ) < (α ⟨i.val + 1, hi⟩ : ℕ) :=
      Fin.lt_def.mp (α.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))
    have hle := hnot.2 hi
    omega
  · intro i hi hidx
    rcases mem_schubertFullBlockEnds_iff.mp hi with hlast | ⟨_, hgap⟩
    · omega
    · exact hgap
  · rintro S ⟨hlast, hcon, hgap⟩
    ext i
    rw [mem_schubertFullBlockEnds_iff]
    constructor
    · intro hi
      by_cases hlast_i : i.val + 1 = ℓ
      · exact Or.inl hlast_i
      · exact Or.inr ⟨by omega, hgap i hi (by omega)⟩
    · rintro (hlast_i | ⟨hi1, hle⟩)
      · have : i = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        exact this ▸ hlast
      · by_contra hnot
        have heq := hcon i hi1 hnot
        omega

/-- Subtracting `1` from all entries of `α : Fin ℓ ↪o Fin m` when `0 < α 0` yields an order
embedding into `Fin (m - 1)` with the same `schubertBlockEnds`. -/
def schubertIndexPred {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (hα0 : 0 < (α ⟨0, hℓ⟩ : ℕ)) : Fin ℓ ↪o Fin (m - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(α i : ℕ) - 1, by
      have hi0 : (α ⟨0, hℓ⟩ : ℕ) ≤ (α i : ℕ) :=
        Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      have him : (α i : ℕ) < m := (α i).isLt
      omega⟩)
    (fun i j hij ↦ by
      have hval : (α i : ℕ) < (α j : ℕ) := Fin.lt_def.mp (α.lt_iff_lt.mpr hij)
      have hi0 : (α ⟨0, hℓ⟩ : ℕ) ≤ (α i : ℕ) :=
        Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      exact Fin.lt_def.mpr (by dsimp; omega))

/-- Definitional unfolding of `Grassmannian.schubertIndexPred`. -/
theorem schubertIndexPred_def {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (hα0 : 0 < (α ⟨0, hℓ⟩ : ℕ)) (i : Fin ℓ) :
    (schubertIndexPred hℓ α hα0 i : ℕ) = (α i : ℕ) - 1 := by rfl

/-- Evaluation of `Grassmannian.schubertIndexPred` in `ℕ`. -/
@[simp, grind =]
theorem val_schubertIndexPred {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (hα0 : 0 < (α ⟨0, hℓ⟩ : ℕ)) (i : Fin ℓ) :
    (schubertIndexPred hℓ α hα0 i : ℕ) = (α i : ℕ) - 1 := by rfl

/-- `schubertBlockEnds` is invariant under `schubertIndexPred`. -/
@[simp]
theorem schubertBlockEnds_schubertIndexPred {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (hα0 : 0 < (α ⟨0, hℓ⟩ : ℕ)) :
    schubertBlockEnds (schubertIndexPred hℓ α hα0) = schubertBlockEnds α := by
  ext i
  simp only [mem_schubertBlockEnds_iff, val_schubertIndexPred]
  refine exists_congr fun hi ↦ ?_
  have hi0 : (α ⟨0, hℓ⟩ : ℕ) ≤ (α i : ℕ) :=
    Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hi1 : (α ⟨0, hℓ⟩ : ℕ) ≤ (α ⟨i.val + 1, hi⟩ : ℕ) :=
    Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  omega

end BlockEnds

/-! ### 2. Schubert Hyperplanes and Wedge Hyperplanes -/

section SchubertHyperplanes

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A projective subspace `P` of `ℙ(⋀^ℓ V)` is a *Schubert hyperplane* of `Ω_α(b)` if it is a
codimension-`1` subspace (`CovBy`) of `(pluckerSchubertSubspace b α).projectivization`. -/
def IsSchubertHyperplane {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) : Prop :=
  P ⋖ (pluckerSchubertSubspace b α).projectivization

/-- Definitional unfolding of `Grassmannian.IsSchubertHyperplane`. -/
theorem isSchubertHyperplane_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertHyperplane b α P = (P ⋖ (pluckerSchubertSubspace b α).projectivization) := by rfl

/-- Module-covering characterization of `Grassmannian.IsSchubertHyperplane`. -/
theorem isSchubertHyperplane_iff_covBy_submodule {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertHyperplane b α P ↔ P.submodule ⋖ pluckerSchubertSubspace b α := by
  rw [isSchubertHyperplane_def]
  have heq : (pluckerSchubertSubspace b α).projectivization.submodule =
      pluckerSchubertSubspace b α :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  refine ⟨fun h ↦ ⟨?_, fun N h1 h2 ↦ ?_⟩, fun h ↦ ⟨?_, fun Q h1 h2 ↦ ?_⟩⟩
  · rw [← heq]
    exact Projectivization.Subspace.submodule.strictMono h.1
  · refine h.2 (c := N.projectivization) ?_ ?_
    · rw [← Projectivization.Subspace.submodule.lt_iff_lt,
        Projectivization.Subspace.submodule.apply_symm_apply]
      exact h1
    · rw [← Projectivization.Subspace.submodule.lt_iff_lt,
        Projectivization.Subspace.submodule.apply_symm_apply,
        Projectivization.Subspace.submodule.apply_symm_apply]
      exact h2
  · rw [← Projectivization.Subspace.submodule.lt_iff_lt, heq]
    exact h.1
  · refine h.2 (c := Q.submodule) ?_ ?_
    · exact Projectivization.Subspace.submodule.strictMono h1
    · rw [← heq]
      exact Projectivization.Subspace.submodule.strictMono h2

private lemma submodule_inf {E : Type*} [AddCommGroup E] [Module K E]
    (A B : Projectivization.Subspace K E) :
    (A ⊓ B).submodule = A.submodule ⊓ B.submodule := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · simp only [Submodule.mem_inf, Projectivization.Subspace.mem_submodule_iff _ hv]
    rfl

/-- The projective subspace cut out by the kernel of a linear functional `φ : Module.Dual K E`. -/
def dualAnnihilatorHyperplane {E : Type*} [AddCommGroup E] [Module K E] (φ : Module.Dual K E) :
    Projectivization.Subspace K E :=
  (LinearMap.ker φ).projectivization

/-- Definitional unfolding of `Grassmannian.dualAnnihilatorHyperplane`. -/
theorem dualAnnihilatorHyperplane_def {E : Type*} [AddCommGroup E] [Module K E]
    (φ : Module.Dual K E) :
    dualAnnihilatorHyperplane φ = (LinearMap.ker φ).projectivization := by rfl

/-- Membership characterization of `Grassmannian.dualAnnihilatorHyperplane`. -/
@[simp]
theorem mk_mem_dualAnnihilatorHyperplane_iff {E : Type*} [AddCommGroup E] [Module K E]
    (φ : Module.Dual K E) {v : E} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ dualAnnihilatorHyperplane φ ↔ φ v = 0 := by
  rw [dualAnnihilatorHyperplane_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]

private lemma covBy_of_eq_ker_inf {E : Type*} [AddCommGroup E] [Module K E]
    {W H : Submodule K E} {φ : Module.Dual K E} (hW : ¬ W ≤ LinearMap.ker φ)
    (hH : H = LinearMap.ker φ ⊓ W) : H ⋖ W := by
  have hle : H ≤ W := hH ▸ inf_le_right
  have hxex : ∃ x ∈ W, φ x ≠ 0 := by
    by_contra! hall
    exact hW fun x hx ↦ LinearMap.mem_ker.mpr (hall x hx)
  rcases hxex with ⟨x, hxW, hxφ⟩
  refine ⟨lt_of_le_of_ne hle fun heq ↦ hxφ ?_, fun N hHN hNW ↦ ?_⟩
  · have hxH : x ∈ H := heq.symm ▸ hxW
    rw [hH] at hxH
    exact LinearMap.mem_ker.mp hxH.1
  · rcases exists_mem_notMem_of_lt hHN with ⟨y, hyN, hyH⟩
    have hyW : y ∈ W := hNW.le hyN
    have hyφ : φ y ≠ 0 := fun h0 ↦ hyH (hH ▸ ⟨LinearMap.mem_ker.mpr h0, hyW⟩)
    have hdiff_H : x - (φ x / φ y) • y ∈ H := by
      rw [hH]
      refine ⟨LinearMap.mem_ker.mpr ?_, W.sub_mem hxW (W.smul_mem _ hyW)⟩
      simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hyφ]
    have hxN : x ∈ N := by
      have hadd := N.add_mem (hHN.le hdiff_H) (N.smul_mem (φ x / φ y) hyN)
      simpa using hadd
    refine hNW.not_ge fun z hzW ↦ ?_
    have hzH : z - (φ z / φ x) • x ∈ H := by
      rw [hH]
      refine ⟨LinearMap.mem_ker.mpr ?_, W.sub_mem hzW (W.smul_mem _ hxW)⟩
      simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hxφ]
    have hadd := N.add_mem (hHN.le hzH) (N.smul_mem (φ z / φ x) hxN)
    simpa using hadd

private lemma exists_dual_of_covBy {E : Type*} [AddCommGroup E] [Module K E]
    {W H : Submodule K E} (h : H ⋖ W) :
    ∃ φ : Module.Dual K E, ¬ W ≤ LinearMap.ker φ ∧ H = LinearMap.ker φ ⊓ W := by
  rcases exists_mem_notMem_of_lt h.1 with ⟨x, hxW, hxH⟩
  have hsupW : H ⊔ (K ∙ x) = W := by
    have hlt : H < H ⊔ (K ∙ x) := lt_of_le_of_ne le_sup_left fun heq ↦
      hxH (heq ▸ (le_sup_right : (K ∙ x) ≤ H ⊔ (K ∙ x)) (Submodule.mem_span_singleton_self x))
    have hle : H ⊔ (K ∙ x) ≤ W :=
      sup_le h.1.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW))
    exact eq_of_le_of_not_lt hle (fun hl ↦ h.2 hlt hl)
  obtain ⟨D, hDW⟩ := Submodule.exists_isCompl W
  have hx_not_HD : x ∉ H ⊔ D := by
    intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, haH, d, hdD, had⟩
    have hdW : d ∈ W := by
      have : d = x - a := eq_sub_of_add_eq' had
      exact this ▸ W.sub_mem hxW (h.1.le haH)
    have hd0 : d = 0 := Submodule.disjoint_def.mp hDW.disjoint d hdW hdD
    rw [hd0, add_zero] at had
    exact hxH (had ▸ haH)
  have hHD_compl : IsCompl (H ⊔ D) (K ∙ x) := by
    refine ⟨(Submodule.disjoint_span_singleton_of_notMem hx_not_HD), ?_⟩
    rw [codisjoint_iff]
    calc (H ⊔ D) ⊔ (K ∙ x) = (H ⊔ (K ∙ x)) ⊔ D := by ac_rfl
      _ = W ⊔ D := by rw [hsupW]
      _ = ⊤ := hDW.sup_eq_top
  have hxne : x ≠ 0 := fun h0 ↦ hxH (h0 ▸ H.zero_mem)
  let cproj : (K ∙ x) →ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K E x hxne).symm.toLinearMap
  let φ : Module.Dual K E := cproj.comp ((K ∙ x).projectionOnto (H ⊔ D) hHD_compl.symm)
  have hφx : φ x = 1 := by
    dsimp [φ, cproj]
    have hmem : x ∈ (K ∙ x) := Submodule.mem_span_singleton_self x
    have hproj : ((K ∙ x).projectionOnto (H ⊔ D) hHD_compl.symm) x = ⟨x, hmem⟩ :=
      Submodule.projectionOnto_apply_left (h := hHD_compl.symm) ⟨x, hmem⟩
    change (LinearEquiv.toSpanNonzeroSingleton K E x hxne).symm
      (((K ∙ x).projectionOnto (H ⊔ D) hHD_compl.symm) x) = 1
    rw [hproj, LinearEquiv.symm_apply_eq]
    ext
    simp
  have hker_eq : LinearMap.ker φ = H ⊔ D := by
    have hcproj_ker : LinearMap.ker cproj = ⊥ :=
      LinearEquiv.ker (LinearEquiv.toSpanNonzeroSingleton K E x hxne).symm
    have hker_proj := Submodule.ker_projectionOnto hHD_compl.symm
    ext z
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply]
    change cproj (((K ∙ x).projectionOnto (H ⊔ D) hHD_compl.symm) z) = 0 ↔ _
    rw [← LinearMap.mem_ker, hcproj_ker, Submodule.mem_bot, ← LinearMap.mem_ker, hker_proj]
  refine ⟨φ, fun hle ↦ one_ne_zero (hφx.symm.trans (LinearMap.mem_ker.mp (hle hxW))), ?_⟩
  rw [hker_eq]
  have hinf : (H ⊔ D) ⊓ W = H ⊔ (D ⊓ W) := by
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le D h.1.le, inf_comm, sup_comm]
  rw [hinf, hDW.symm.inf_eq_bot, sup_bot_eq]

/-- Restricting a linear functional `φ` that does not vanish on `pluckerSchubertSubspace b α`
yields a Schubert hyperplane of `Ω_α(b)`. -/
theorem isSchubertHyperplane_dualAnnihilatorHyperplane_inf {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (φ : Module.Dual K (⋀[K]^ℓ V))
    (hφ : ¬ pluckerSchubertSubspace b α ≤ LinearMap.ker φ) :
    IsSchubertHyperplane b α
      (dualAnnihilatorHyperplane φ ⊓ (pluckerSchubertSubspace b α).projectivization) := by
  rw [isSchubertHyperplane_iff_covBy_submodule]
  have hsub :
      (dualAnnihilatorHyperplane φ ⊓ (pluckerSchubertSubspace b α).projectivization).submodule =
        LinearMap.ker φ ⊓ pluckerSchubertSubspace b α := by
    rw [submodule_inf, dualAnnihilatorHyperplane_def,
      Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply]
  rw [hsub]
  exact covBy_of_eq_ker_inf hφ rfl

/-- Characterization of `IsSchubertHyperplane b α P` via a linear functional `φ` not vanishing
on `pluckerSchubertSubspace b α`. -/
theorem isSchubertHyperplane_iff_exists_dual {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertHyperplane b α P ↔
      ∃ φ : Module.Dual K (⋀[K]^ℓ V),
        ¬ pluckerSchubertSubspace b α ≤ LinearMap.ker φ ∧
          P = dualAnnihilatorHyperplane φ ⊓ (pluckerSchubertSubspace b α).projectivization := by
  refine ⟨fun hP ↦ ?_, fun ⟨φ, hφ, hEq⟩ ↦ hEq ▸
    isSchubertHyperplane_dualAnnihilatorHyperplane_inf b α φ hφ⟩
  rw [isSchubertHyperplane_iff_covBy_submodule] at hP
  rcases exists_dual_of_covBy hP with ⟨φ, hφ, hker⟩
  refine ⟨φ, hφ, Projectivization.Subspace.submodule.injective ?_⟩
  rw [submodule_inf, dualAnnihilatorHyperplane_def,
    Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.Subspace.submodule.apply_symm_apply]
  exact hker

/-- Characterization of `IsSchubertHyperplane b α P` via a linear functional `φ` not vanishing on
`pluckerEmbedding '' schubertSubvariety b α`. -/
theorem isSchubertHyperplane_iff_exists_dual_schubertSubvariety {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertHyperplane b α P ↔
      ∃ φ : Module.Dual K (⋀[K]^ℓ V),
        (∃ L ∈ schubertSubvariety b α, φ (pluckerEmbedding L).rep ≠ 0) ∧
          P = dualAnnihilatorHyperplane φ ⊓ (pluckerSchubertSubspace b α).projectivization := by
  rw [isSchubertHyperplane_iff_exists_dual]
  refine exists_congr fun φ ↦ and_congr_left fun _ ↦ ⟨fun hne ↦ ?_, fun ⟨L, hL, hrep⟩ hle ↦ ?_⟩
  · by_contra! hall
    exact hne fun x hx ↦ LinearMap.mem_ker.mpr
      (eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety b α hall hx)
  · exact hrep (LinearMap.mem_ker.mp
      (hle ((Submodule.mem_projectivization_iff_submodule_le _ _).mp
        ((mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL)
          (by rw [Projectivization.submodule_eq]
              exact Submodule.mem_span_singleton_self _))))

/-- Any hyperplane `H` of `ℙ(⋀^ℓ V)` not containing `ℙ(W_α(b))` restricts to a Schubert
hyperplane of `Ω_α(b)`. -/
theorem isSchubertHyperplane_inf_of_isCoatom {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) {H : Projectivization.Subspace K (⋀[K]^ℓ V)} (hH : H ⋖ ⊤)
    (hnot : ¬ (pluckerSchubertSubspace b α).projectivization ≤ H) :
    IsSchubertHyperplane b α (H ⊓ (pluckerSchubertSubspace b α).projectivization) := by
  have hHsub : H.submodule ⋖ ⊤ := by
    have hcov : H.submodule ⋖ (⊤ : Projectivization.Subspace K (⋀[K]^ℓ V)).submodule := by
      refine ⟨Projectivization.Subspace.submodule.strictMono hH.1, fun N h1 h2 ↦ ?_⟩
      exact hH.2
        (by rw [← Projectivization.Subspace.submodule.lt_iff_lt,
          Projectivization.Subspace.submodule.apply_symm_apply]; exact h1)
        (by rw [← Projectivization.Subspace.submodule.lt_iff_lt,
          Projectivization.Subspace.submodule.apply_symm_apply]; exact h2)
    simpa using hcov
  rcases exists_dual_of_covBy hHsub with ⟨φ, -, hker⟩
  have hker_eq : H.submodule = LinearMap.ker φ := by simpa using hker
  have hnot_le : ¬ pluckerSchubertSubspace b α ≤ LinearMap.ker φ := fun hle ↦ hnot <| by
    rw [← Projectivization.Subspace.submodule.le_iff_le,
      Projectivization.Subspace.submodule.apply_symm_apply, hker_eq]
    exact hle
  have hHeq : H = dualAnnihilatorHyperplane φ := by
    apply Projectivization.Subspace.submodule.injective
    rw [hker_eq, dualAnnihilatorHyperplane_def,
      Projectivization.Subspace.submodule.apply_symm_apply]
  rw [hHeq]
  exact isSchubertHyperplane_dualAnnihilatorHyperplane_inf b α φ hnot_le

/-- The projective hyperplane in `ℙ(⋀^ℓ V)` defined by `z : ⋀[K]^p V` via `wedgePairing`. -/
noncomputable def wedgeHyperplane {p ℓ : ℕ} (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K)
    (hpℓ : p + ℓ = Module.finrank K V) (z : ⋀[K]^p V) :
    Projectivization.Subspace K (⋀[K]^ℓ V) :=
  dualAnnihilatorHyperplane ((exteriorPower.wedgePairing vol hpℓ) z)

/-- Definitional unfolding of `Grassmannian.wedgeHyperplane`. -/
theorem wedgeHyperplane_def {p ℓ : ℕ} (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K)
    (hpℓ : p + ℓ = Module.finrank K V) (z : ⋀[K]^p V) :
    wedgeHyperplane vol hpℓ z =
      dualAnnihilatorHyperplane ((exteriorPower.wedgePairing vol hpℓ) z) := by rfl

/-- `wedgeHyperplane vol hpℓ z` equals `(LinearMap.ker (exteriorPower.wedge K V p ℓ z))`
projectivized, independently of `vol` and `hpℓ`. -/
theorem wedgeHyperplane_eq_ker_wedge {p ℓ : ℕ}
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : p + ℓ = Module.finrank K V)
    (z : ⋀[K]^p V) :
    wedgeHyperplane vol hpℓ z =
      (LinearMap.ker (exteriorPower.wedge K V p ℓ z)).projectivization := by
  rw [wedgeHyperplane_def, dualAnnihilatorHyperplane_def]
  congr 1
  ext y
  exact exteriorPower.wedgePairing_eq_zero_iff vol hpℓ z y

/-- Plücker incidence characterization of `wedgeHyperplane`: `pluckerEmbedding L` lies in
`wedgeHyperplane vol hpℓ z` if and only if `WedgeAnnihilates z L`. -/
theorem pluckerEmbedding_mem_wedgeHyperplane_iff {p ℓ : ℕ}
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : p + ℓ = Module.finrank K V)
    (z : ⋀[K]^p V) (L : Grassmannian K ℓ V) :
    pluckerEmbedding L ∈ wedgeHyperplane vol hpℓ z ↔ WedgeAnnihilates z L := by
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  rw [pluckerEmbedding_eq_mk_of_basis L bL, wedgeHyperplane_def,
    mk_mem_dualAnnihilatorHyperplane_iff]
  change exteriorPower.wedgePairing vol hpℓ z
      (exteriorPower.ιMulti K ℓ (L.submodule.subtype ∘ bL)) = 0 ↔ _
  exact (wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis vol hpℓ bL).symm

/-- Preimage of the restricted wedge hyperplane `wedgeHyperplane vol hpℓ z ⊓ ℙ(W_α(b))` under
`pluckerEmbedding`. -/
theorem mem_preimage_wedgeHyperplane_inf_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K)
    (hpℓ : (m - ℓ) + ℓ = Module.finrank K V) (z : ⋀[K]^(m - ℓ) V) (L : Grassmannian K ℓ V) :
    L ∈ pluckerEmbedding ⁻¹'
      ↑(wedgeHyperplane vol hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization) ↔
      L ∈ schubertSubvariety b α ∧ WedgeAnnihilates z L := by
  rw [Set.mem_preimage, SetLike.mem_coe]
  change (pluckerEmbedding L ∈ wedgeHyperplane vol hpℓ z ∧
    pluckerEmbedding L ∈ (pluckerSchubertSubspace b α).projectivization) ↔ _
  rw [pluckerEmbedding_mem_wedgeHyperplane_iff, ← mem_schubertSubvariety_iff_pluckerEmbedding,
    and_comm]

/-- Every Schubert hyperplane `P` of `Ω_α(b)` restricts from `wedgeHyperplane vol hpℓ z` for
some `z : ⋀^(m - ℓ) V` that does not wedge-annihilate all of `schubertSubvariety b α`. -/
theorem isSchubertHyperplane_iff_exists_wedgeHyperplane {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : (m - ℓ) + ℓ = Module.finrank K V)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertHyperplane b α P ↔
      ∃ z : ⋀[K]^(m - ℓ) V, (∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) ∧
        P = wedgeHyperplane vol hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  rw [isSchubertHyperplane_iff_exists_dual_schubertSubvariety]
  constructor
  · rintro ⟨φ, ⟨L, hL, hrep⟩, hP⟩
    let z := (exteriorPower.wedgePairing vol hpℓ).toPerfPair.symm φ
    have hzφ : (exteriorPower.wedgePairing vol hpℓ) z = φ :=
      LinearMap.apply_symm_toPerfPair_self (p := exteriorPower.wedgePairing vol hpℓ) φ
    refine ⟨z, ⟨L, hL, fun hwa ↦ ?_⟩, ?_⟩
    · rw [← pluckerEmbedding_mem_wedgeHyperplane_iff vol hpℓ z L, wedgeHyperplane_def, hzφ] at hwa
      have : (pluckerEmbedding L).rep ∈ LinearMap.ker φ :=
        (Submodule.mem_projectivization_iff_submodule_le _ _).mp hwa
          (by rw [Projectivization.submodule_eq]
              exact Submodule.mem_span_singleton_self _)
      exact hrep (LinearMap.mem_ker.mp this)
    · rw [hP, wedgeHyperplane_def, hzφ]
  · rintro ⟨z, ⟨L, hL, hwa⟩, hP⟩
    refine ⟨(exteriorPower.wedgePairing vol hpℓ) z, ⟨L, hL, fun h0 ↦ hwa ?_⟩, hP⟩
    rw [← pluckerEmbedding_mem_wedgeHyperplane_iff vol hpℓ z L, wedgeHyperplane_def,
      dualAnnihilatorHyperplane_def, Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact h0

end SchubertHyperplanes

/-! ### 3. Schubert Decomposability and Ambient Flag Truncation -/

section SchubertDecomposability

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- An exterior vector `z : ⋀[K]^(m - ℓ) V` is *Schubert decomposable* relative to `b` and `α`
(Ghorpade–Singh Definition 2.1) if `z` is decomposable and at every gap endpoint
`i ∈ schubertBlockEnds α`, `dim_K(Ann(z) ∩ F_{α_i + 1}) = α_i - i`. -/
def IsSchubertDecomposableElem {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (z : ⋀[K]^(m - ℓ) V) : Prop :=
  exteriorPower.IsDecomposable z ∧
    ∀ i ∈ schubertBlockEnds α,
      Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
        (α i : ℕ) - (i : ℕ)

/-- Definitional unfolding of `Grassmannian.IsSchubertDecomposableElem`. -/
theorem isSchubertDecomposableElem_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (z : ⋀[K]^(m - ℓ) V) :
    IsSchubertDecomposableElem b α z =
      (exteriorPower.IsDecomposable z ∧
        ∀ i ∈ schubertBlockEnds α,
          Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
            (α i : ℕ) - (i : ℕ)) := by rfl

/-- Unfolding equivalence for `Grassmannian.IsSchubertDecomposableElem`. -/
@[simp, grind =]
theorem isSchubertDecomposableElem_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (z : ⋀[K]^(m - ℓ) V) :
    IsSchubertDecomposableElem b α z ↔
      exteriorPower.IsDecomposable z ∧
        ∀ i ∈ schubertBlockEnds α,
          Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
            (α i : ℕ) - (i : ℕ) := by rfl

/-- At the terminal Schubert index `last = ℓ - 1`, any decomposable `z : ⋀[K]^(m - ℓ) V` not
wedge-annihilating all of `Ω_α(b)` automatically meets `F_{α_{ℓ-1} + 1}` in dimension
`α_{ℓ-1} - (ℓ - 1)`. -/
theorem finrank_annihilatorSubspace_inf_flag_last_of_not_forall_wedgeAnnihilates {ℓ m : ℕ}
    (hℓ : 0 < ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V}
    (hz : exteriorPower.IsDecomposable z)
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) :
    let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α lastIdx).succ) =
      (α lastIdx : ℕ) - (lastIdx : ℕ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let W := exteriorPower.annihilatorSubspace z
  let U := b.flag (α lastIdx).succ
  rcases hne with ⟨L₀, hL₀, hwa⟩
  have hL₀U : L₀.submodule ≤ U := submodule_le_flag_of_mem_schubertSubvariety hℓ hL₀
  have hdisj : L₀.submodule ⊓ (W ⊓ U) = ⊥ := by
    have hbot := (not_wedgeAnnihilates_iff_inf_eq_bot hz L₀).mp hwa
    calc L₀.submodule ⊓ (W ⊓ U) = (L₀.submodule ⊓ W) ⊓ U := by ac_rfl
      _ = ⊥ ⊓ U := by rw [hbot]
      _ = ⊥ := bot_inf_eq _
  have hsup_le : L₀.submodule ⊔ (W ⊓ U) ≤ U := sup_le hL₀U inf_le_right
  have hadd₁ := Submodule.finrank_sup_add_finrank_inf_eq L₀.submodule (W ⊓ U)
  have hfin_sup_le : Module.finrank K ↥(L₀.submodule ⊔ (W ⊓ U)) ≤ Module.finrank K U :=
    Submodule.finrank_mono hsup_le
  have hfinU : Module.finrank K U = (α lastIdx : ℕ) + 1 := b.finrank_flag _
  have hfinL₀ : Module.finrank K L₀.submodule = ℓ := L₀.finrank_submodule
  rw [hdisj, finrank_bot, add_zero, hfinL₀] at hadd₁
  have hle_ub : Module.finrank K ↥(W ⊓ U) ≤ (α lastIdx : ℕ) - (lastIdx : ℕ) := by
    change _ ≤ (α lastIdx : ℕ) - (ℓ - 1)
    omega
  have hadd₂ := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hfinW : Module.finrank K W = m - ℓ :=
    exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hsup_top : Module.finrank K ↥(W ⊔ U) ≤ m :=
    hfinV ▸ Submodule.finrank_le (W ⊔ U)
  rw [hfinW, hfinU] at hadd₂
  have hle_lb : (α lastIdx : ℕ) - (lastIdx : ℕ) ≤ Module.finrank K ↥(W ⊓ U) := by
    have hα_lt : (α lastIdx : ℕ) < m := (α lastIdx).isLt
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    change (α lastIdx : ℕ) - (ℓ - 1) ≤ _
    omega
  exact le_antisymm hle_ub hle_lb

/-- A Schubert hyperplane `P` of `Ω_α(b)` is *Schubert decomposable* (Ghorpade–Singh
Definition 2.1) if it is the restriction to `ℙ(W_α(b))` of the hyperplane defined by a
Schubert decomposable element `z : ⋀^(m - ℓ) V`. -/
def IsSchubertDecomposableHyperplane {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (P : Projectivization.Subspace K (⋀[K]^ℓ V)) : Prop :=
  IsSchubertHyperplane b α P ∧
    ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
      P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
        (pluckerSchubertSubspace b α).projectivization

/-- Definitional unfolding of `Grassmannian.IsSchubertDecomposableHyperplane`. -/
theorem isSchubertDecomposableHyperplane_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertDecomposableHyperplane b α P =
      (IsSchubertHyperplane b α P ∧
        ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
          P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
            (pluckerSchubertSubspace b α).projectivization) := by rfl

/-- Characterization of `Grassmannian.IsSchubertDecomposableHyperplane` via `wedgeHyperplane`
for any volume isomorphism `vol : ⋀^(dim_K V) V ≃ₗ[K] K`. -/
theorem isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : (m - ℓ) + ℓ = Module.finrank K V)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    IsSchubertDecomposableHyperplane b α P ↔
      IsSchubertHyperplane b α P ∧
        ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
          P = wedgeHyperplane vol hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization := by
  simp only [isSchubertDecomposableHyperplane_def, wedgeHyperplane_eq_ker_wedge vol hpℓ]

/-- Independence of the `wedgeHyperplane` formulation of `IsSchubertDecomposableHyperplane`
from the choice of volume trivialization `vol₁, vol₂`. -/
theorem isSchubertDecomposableHyperplane_independent_vol {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (vol₁ vol₂ : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K)
    (hpℓ : (m - ℓ) + ℓ = Module.finrank K V)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    (IsSchubertHyperplane b α P ∧ ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
      P = wedgeHyperplane vol₁ hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization) ↔
    (IsSchubertHyperplane b α P ∧ ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
      P = wedgeHyperplane vol₂ hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization) := by
  rw [← isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane b α vol₁ hpℓ,
    ← isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane b α vol₂ hpℓ]

section Truncation

/-- The truncated ordered basis `(b 0, ..., b (α_{ℓ-1}))` of `b.flag (α_{ℓ-1}).succ`. -/
noncomputable def truncatedFlagBasis {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Module.Basis (Fin ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1)) K
      ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ) := by
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  let U := b.flag (α lastIdx).succ
  let v : Fin r → U := fun j ↦
    ⟨b ⟨j.val, by have := (α lastIdx).isLt; omega⟩,
      b.self_mem_flag (Fin.castSucc_lt_succ_iff.mpr (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))⟩
  have hv_li : LinearIndependent K v :=
    LinearIndependent.of_comp U.subtype
      (b.linearIndependent.comp (fun j : Fin r ↦ ⟨j.val, by have := (α lastIdx).isLt; omega⟩)
        fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hmap : (Submodule.span K (Set.range v)).map U.subtype = U := by
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range fun j : Fin r ↦
        b ⟨j.val, by have := (α lastIdx).isLt; omega⟩) = b.flag (α lastIdx).succ
      rw [Module.Basis.flag]
      congr 1
      ext y
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Fin.castSucc_lt_succ_iff]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by have := (α lastIdx).isLt; omega⟩,
        Fin.le_iff_val_le_val.mpr (by dsimp; omega), hj⟩, fun ⟨i, hi, hix⟩ ↦ ?_⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hi)⟩, hix⟩
    have hx' : x ∈ (Submodule.span K (Set.range v)).map U.subtype := by
      rw [hmap]
      exact hx
    rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy_eq ▸ hy
  exact Module.Basis.mk hv_li hv_span

/-- Definitional unfolding of `Grassmannian.truncatedFlagBasis`. -/
theorem truncatedFlagBasis_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (j : Fin ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1)) :
    (truncatedFlagBasis b hℓ α j : V) =
      b ⟨j.val, by have := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt; omega⟩ := by
  simp [truncatedFlagBasis]

/-- Coordinate evaluation of `Grassmannian.truncatedFlagBasis` in `V`. -/
@[simp, grind =]
theorem coe_truncatedFlagBasis {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (j : Fin ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1)) :
    (truncatedFlagBasis b hℓ α j : V) =
      b ⟨j.val, by have := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt; omega⟩ :=
  truncatedFlagBasis_def b hℓ α j

/-- The truncated Schubert index `α_U : Fin ℓ ↪o Fin (α_{ℓ-1} + 1)`. -/
def truncatedSchubertIndex {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Fin ℓ ↪o Fin ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(α i : ℕ), Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp
      (α.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))))⟩)
    (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (α.lt_iff_lt.mpr hij)))

/-- Definitional unfolding of `Grassmannian.truncatedSchubertIndex`. -/
theorem truncatedSchubertIndex_def {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) (i : Fin ℓ) :
    (truncatedSchubertIndex hℓ α i : ℕ) = (α i : ℕ) := by rfl

/-- Coordinate evaluation of `Grassmannian.truncatedSchubertIndex`. -/
@[simp, grind =]
theorem val_truncatedSchubertIndex {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) (i : Fin ℓ) :
    (truncatedSchubertIndex hℓ α i : ℕ) = (α i : ℕ) := by rfl

private lemma flag_truncatedFlagBasis_map {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (k : Fin ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 2)) :
    ((truncatedFlagBasis b hℓ α).flag k).map
      (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype =
      b.flag ⟨k.val, by
        have := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt
        omega⟩ := by
  change (Submodule.span K ((truncatedFlagBasis b hℓ α) '' {i | i.castSucc < k})).map _ =
    Submodule.span K (b '' _)
  rw [Submodule.map_span, Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, coe_truncatedFlagBasis]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, by have := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt; omega⟩,
      Fin.lt_def.mpr (Fin.lt_def.mp hj), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hilt : i.val < (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1 := by
      have hk := k.isLt
      have hi1 : i.val < k.val := Fin.lt_def.mp hi
      omega
    exact ⟨⟨i.val, hilt⟩, Fin.lt_def.mpr (Fin.lt_def.mp hi), rfl⟩

/-- `Grassmannian.map U.subtype` maps `schubertSubvariety (truncatedFlagBasis b hℓ α)
(truncatedSchubertIndex hℓ α)` onto `schubertSubvariety b α`. -/
theorem map_schubertSubvariety_truncated {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) (L' : Grassmannian K ℓ
      ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)) :
    L'.map (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype
      (Submodule.injective_subtype _) ∈ schubertSubvariety b α ↔
      L' ∈ schubertSubvariety (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) := by
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  rw [mem_schubertSubvariety_iff_finrank_inf_flag, mem_schubertSubvariety_iff_finrank_inf_flag]
  refine forall_congr' fun i ↦ ?_
  have hflag : ((truncatedFlagBasis b hℓ α).flag (truncatedSchubertIndex hℓ α i).succ).map
      U.subtype = b.flag (α i).succ := by
    have h := flag_truncatedFlagBasis_map b hℓ α (truncatedSchubertIndex hℓ α i).succ
    convert h using 2
    ext
    simp
  have hmap : (L'.map U.subtype (Submodule.injective_subtype _)).submodule ⊓ b.flag (α i).succ =
      (L'.submodule ⊓ (truncatedFlagBasis b hℓ α).flag
        (truncatedSchubertIndex hℓ α i).succ).map U.subtype := by
    rw [map_submodule, ← hflag, Submodule.map_inf U.subtype (Submodule.injective_subtype _)]
  have hfin := LinearEquiv.finrank_eq
    ((L'.submodule ⊓ (truncatedFlagBasis b hℓ α).flag
      (truncatedSchubertIndex hℓ α i).succ).equivMapOfInjective
        U.subtype (Submodule.injective_subtype _))
  rw [hmap, ← hfin]

/-- Bijective restriction equivalence between `schubertSubvariety b α` and the truncated
Schubert subvariety inside `b.flag (α_{ℓ-1}).succ`. -/
noncomputable def schubertSubvarietyTruncatedEquiv {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    schubertSubvariety (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) ≃
      schubertSubvariety b α where
  toFun L' :=
    ⟨L'.val.map _ (Submodule.injective_subtype _),
      (map_schubertSubvariety_truncated b hℓ α L'.val).mpr L'.property⟩
  invFun L :=
    have : FiniteDimensional K V := Module.Finite.of_basis b
    let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
    have hLU : L.val.submodule ≤ U := submodule_le_flag_of_mem_schubertSubvariety hℓ L.property
    let S' : Submodule K U := L.val.submodule.comap U.subtype
    have hmapS' : S'.map U.subtype = L.val.submodule := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hLU]
    have hfinS' : Module.finrank K S' = ℓ := by
      have hfin := LinearEquiv.finrank_eq
        (S'.equivMapOfInjective U.subtype U.injective_subtype)
      rw [hmapS', L.val.finrank_submodule] at hfin
      exact hfin
    let L' : Grassmannian K ℓ U := ⟨S', inferInstance, hfinS'⟩
    have hEq : L'.map U.subtype U.injective_subtype = L.val := Grassmannian.ext hmapS'
    ⟨L', (map_schubertSubvariety_truncated b hℓ α L').mp (hEq ▸ L.property)⟩
  left_inv L' := by
    apply Subtype.ext
    apply Grassmannian.ext
    let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
    change (L'.val.submodule.map U.subtype).comap U.subtype = L'.val.submodule
    exact Submodule.comap_map_eq_of_injective U.injective_subtype _
  right_inv L := by
    apply Subtype.ext
    apply Grassmannian.ext
    let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
    have hLU : L.val.submodule ≤ U := submodule_le_flag_of_mem_schubertSubvariety hℓ L.property
    change (L.val.submodule.comap U.subtype).map U.subtype = L.val.submodule
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hLU]

private lemma pluckerSchubertSubspace_truncated_map {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    (pluckerSchubertSubspace (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α)).map
      (exteriorPower.map ℓ (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype) =
      pluckerSchubertSubspace b α := by
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  rw [pluckerSchubertSubspace_def, pluckerSchubertSubspace_def, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨β', hβ', rfl⟩
    let β : Fin ℓ ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(β' i : ℕ), by have := (β' i).isLt; have := (α lastIdx).isLt; omega⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (β'.lt_iff_lt.mpr hij)))
    refine ⟨β, fun i ↦ Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp (hβ' i)), ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    congr 1; ext i; simp [coe_truncatedFlagBasis, β]; rfl
  · rintro ⟨β, hβα, rfl⟩
    let β' : Fin ℓ ↪o Fin r := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(β i : ℕ), Nat.lt_succ_of_le ((Fin.le_iff_val_le_val.mp (hβα i)).trans
        (Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr
          (Nat.le_pred_of_lt i.isLt)))))⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (β.lt_iff_lt.mpr hij)))
    refine ⟨β', fun i ↦ Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp (hβα i)), ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    congr 1; ext i; simp [coe_truncatedFlagBasis, β']; rfl

private lemma span_map_submodule {U : Type*} [AddCommGroup U] [Module K U]
    {E : Type*} [AddCommGroup E] [Module K E] (f : U →ₗ[K] E) (hf : Function.Injective f)
    (P' : Projectivization.Subspace K U) :
    (Projectivization.Subspace.span (Projectivization.map f hf '' P')).submodule =
      P'.submodule.map f := by
  refine le_antisymm ?_ ?_
  · rw [← Projectivization.Subspace.submodule.apply_symm_apply (P'.submodule.map f),
      Projectivization.Subspace.submodule.le_iff_le]
    change Projectivization.Subspace.span (Projectivization.map f hf '' P') ≤
      (P'.submodule.map f).projectivization
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨Q, hQ, rfl⟩
    induction Q using Projectivization.ind with | h u hu =>
    rw [Projectivization.map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact Submodule.mem_map_of_mem ((Projectivization.Subspace.mem_submodule_iff _ hu).mpr hQ)
  · rw [Submodule.map_le_iff_le_comap]
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Submodule.zero_mem _
    · rw [Submodule.mem_comap, Projectivization.Subspace.mem_submodule_iff _ (fun h ↦
          hu0 (hf (h.trans (map_zero f).symm))), ← Projectivization.map_mk f hf u hu0]
      exact Projectivization.Subspace.subset_span _
        ⟨Projectivization.mk K u hu0,
          (Projectivization.Subspace.mem_submodule_iff _ hu0).mp hu, rfl⟩

/-- Truncation invariance of `Grassmannian.IsSchubertHyperplane` to `b.flag (α_{ℓ-1}).succ`. -/
theorem isSchubertHyperplane_truncated_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (P' : Projectivization.Subspace K
      (⋀[K]^ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ))) :
    IsSchubertHyperplane b α
      (Projectivization.Subspace.span
        (Projectivization.map (exteriorPower.map ℓ
          (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype)
          (exteriorPower.map_injective_field (Submodule.injective_subtype _)) '' P')) ↔
      IsSchubertHyperplane (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) P' := by
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  let f : ⋀[K]^ℓ U →ₗ[K] ⋀[K]^ℓ V := exteriorPower.map ℓ U.subtype
  have hf : Function.Injective f := exteriorPower.map_injective_field U.injective_subtype
  rw [isSchubertHyperplane_iff_covBy_submodule, isSchubertHyperplane_iff_covBy_submodule,
    span_map_submodule f hf P', ← pluckerSchubertSubspace_truncated_map b hℓ α]
  refine ⟨fun hcov ↦ ⟨?_, fun N h1 h2 ↦ ?_⟩, fun hcov ↦ ⟨?_, fun N h1 h2 ↦ ?_⟩⟩
  · have hlt := hcov.1; rw [lt_iff_le_and_ne] at hlt ⊢
    exact ⟨(LinearMap.map_le_map_iff' (LinearMap.ker_eq_bot.mpr hf)).mp hlt.1,
      fun heq ↦ hlt.2 (congr_arg (Submodule.map f) heq)⟩
  · refine hcov.2 (c := N.map f) ?_ ?_
    · rw [lt_iff_le_and_ne] at h1 ⊢
      exact ⟨Submodule.map_mono h1.1, fun heq ↦ h1.2 (Submodule.map_injective_of_injective hf heq)⟩
    · rw [lt_iff_le_and_ne] at h2 ⊢
      exact ⟨Submodule.map_mono h2.1, fun heq ↦ h2.2 (Submodule.map_injective_of_injective hf heq)⟩
  · have hlt := hcov.1; rw [lt_iff_le_and_ne] at hlt ⊢
    exact ⟨Submodule.map_mono hlt.1, fun heq ↦ hlt.2 (Submodule.map_injective_of_injective hf heq)⟩
  · have hrange : N ≤ LinearMap.range f := fun x hx ↦ by
      rcases h2.le hx with ⟨y, _, rfl⟩; exact LinearMap.mem_range_self f y
    obtain ⟨N₀, rfl⟩ : ∃ N₀ : Submodule K ↥(⋀[K]^ℓ U), N₀.map f = N :=
      ⟨N.comap f, by rw [Submodule.map_comap_eq, inf_eq_right.mpr hrange]⟩
    refine hcov.2 (c := N₀) ?_ ?_
    · rw [lt_iff_le_and_ne] at h1 ⊢
      exact ⟨(LinearMap.map_le_map_iff' (LinearMap.ker_eq_bot.mpr hf)).mp h1.1,
        fun heq ↦ h1.2 (congr_arg (Submodule.map f) heq)⟩
    · rw [lt_iff_le_and_ne] at h2 ⊢
      exact ⟨(LinearMap.map_le_map_iff' (LinearMap.ker_eq_bot.mpr hf)).mp h2.1,
        fun heq ↦ h2.2 (congr_arg (Submodule.map f) heq)⟩

private lemma mul_ιMulti_comm_exterior [FiniteDimensional K V] {p k : ℕ} (y : ⋀[K]^p V)
    (w : Fin k → V) :
    (exteriorPower.ιMulti K k w : ExteriorAlgebra K V) * (y : ExteriorAlgebra K V) =
      (-1 : K) ^ (p * k) •
        ((y : ExteriorAlgebra K V) * (exteriorPower.ιMulti K k w : ExteriorAlgebra K V)) := by
  let bV := Module.finBasis K V
  let S : Submodule K ↥(⋀[K]^p V) :=
    { carrier := {y | (exteriorPower.ιMulti K k w : ExteriorAlgebra K V) *
          (y : ExteriorAlgebra K V) =
        (-1 : K) ^ (p * k) •
          ((y : ExteriorAlgebra K V) * (exteriorPower.ιMulti K k w : ExteriorAlgebra K V))}
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Submodule.coe_add, add_mul, mul_add, smul_add] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp [Set.mem_ofPred_eq]
      smul_mem' := fun c y hy ↦ by
        simp only [Set.mem_ofPred_eq, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm] at hy ⊢
        rw [hy, smul_comm] }
  have hy_mem : y ∈ Submodule.span K (Set.range (bV.exteriorPower p)) := by
    rw [(bV.exteriorPower p).span_eq]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ (zero_mem S) (fun _ _ _ _ ha hb ↦ S.add_mem ha hb)
    (fun c _ _ ha ↦ S.smul_mem c ha) hy_mem
  rintro _ ⟨s, rfl⟩
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change (ExteriorAlgebra.ιMulti K k w) *
      (ExteriorAlgebra.ιMulti K p (bV ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) =
    (-1 : K) ^ (p * k) • _
  exact TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul _ _

private lemma linearIndependent_append_of_disjoint {k₁ k₂ : ℕ} {U W : Submodule K V}
    (hUW : Disjoint U W) {u : Fin k₁ → U} (hu : LinearIndependent K u)
    {w : Fin k₂ → W} (hw : LinearIndependent K w) :
    LinearIndependent K (Fin.append (U.subtype ∘ u) (W.subtype ∘ w)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply, Submodule.coe_subtype] at hg
  have hUmem : (∑ i : Fin k₁, g (Fin.castAdd k₂ i) • (u i : V)) ∈ U :=
    U.sum_mem fun i _ ↦ U.smul_mem _ (u i).property
  have hWmem : (∑ j : Fin k₂, g (Fin.natAdd k₁ j) • (w j : V)) ∈ W :=
    W.sum_mem fun j _ ↦ W.smul_mem _ (w j).property
  have hU0 : (∑ i : Fin k₁, g (Fin.castAdd k₂ i) • (u i : V)) = 0 :=
    Submodule.disjoint_def.mp hUW _ hUmem (eq_neg_of_add_eq_zero_left hg ▸ W.neg_mem hWmem)
  have hW0 : (∑ j : Fin k₂, g (Fin.natAdd k₁ j) • (w j : V)) = 0 := by
    rw [hU0, zero_add] at hg; exact hg
  have h1 : ∀ i, g (Fin.castAdd k₂ i) = 0 := (Fintype.linearIndependent_iff.mp
    (hu.map' U.subtype (LinearMap.ker_eq_bot.mpr U.injective_subtype))) _ hU0
  have h2 : ∀ j, g (Fin.natAdd k₁ j) = 0 := (Fintype.linearIndependent_iff.mp
    (hw.map' W.subtype (LinearMap.ker_eq_bot.mpr W.injective_subtype))) _ hW0
  exact fun x ↦ Fin.addCases h1 h2 x

private lemma coe_linearEquiv_ofEq {E : Type*} [AddCommGroup E] [Module K E] {p q : ℕ}
    (h : p = q) (x : ⋀[K]^p E) :
    ((LinearEquiv.ofEq (⋀[K]^p E) (⋀[K]^q E) (congrArg (⋀[K]^· E) h) x : ⋀[K]^q E) :
      ExteriorAlgebra K E) = (x : ExteriorAlgebra K E) := by
  subst h; rfl

private lemma coe_map_ofEq_symm {U : Type*} [AddCommGroup U] [Module K U] {p q : ℕ}
    (h : p = q) (f : U →ₗ[K] V) (x : ⋀[K]^q U) :
    (exteriorPower.map p f ((LinearEquiv.ofEq (⋀[K]^p U) (⋀[K]^q U)
      (congrArg (⋀[K]^· U) h)).symm x) : ExteriorAlgebra K V) =
      (exteriorPower.map q f x : ExteriorAlgebra K V) := by
  subst h; rfl

private lemma wedge_map_append_eq_zero_iff [FiniteDimensional K V] {ℓ r m : ℕ}
    (U : Submodule K V) (bU : Module.Basis (Fin r) K U) (hℓr : ℓ ≤ r)
    (w : Fin (m - r) → V) (hli : LinearIndependent K (Fin.append (U.subtype ∘ bU) w))
    {z' : ⋀[K]^(r - ℓ) U} {z : ⋀[K]^(m - ℓ) V}
    (hz : (z : ExteriorAlgebra K V) =
      (exteriorPower.map (r - ℓ) U.subtype z' : ExteriorAlgebra K V) *
        (exteriorPower.ιMulti K (m - r) w : ExteriorAlgebra K V))
    (y : ⋀[K]^ℓ U) :
    exteriorPower.wedge K V (m - ℓ) ℓ z (exteriorPower.map ℓ U.subtype y) = 0 ↔
      exteriorPower.wedge K U (r - ℓ) ℓ z' y = 0 := by
  have hfinU : Module.finrank K U = r :=
    (Module.finrank_eq_card_basis bU).trans (Fintype.card_fin r)
  have hfinTop : Module.finrank K ↥(⋀[K]^r U) = 1 := by
    rw [exteriorPower.finrank_eq, hfinU, Nat.choose_self]
  have htop_ne : exteriorPower.ιMulti K r bU ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff bU).mpr bU.linearIndependent
  have hspan_top : Submodule.span K {exteriorPower.ιMulti K r bU} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton htop_ne, hfinTop])
  have hdeg : (r - ℓ) + ℓ = r := Nat.sub_add_cancel hℓr
  let eU := LinearEquiv.ofEq (⋀[K]^((r - ℓ) + ℓ) U) (⋀[K]^r U) (congrArg (⋀[K]^· U) hdeg)
  have hy0 : eU (exteriorPower.wedge K U (r - ℓ) ℓ z' y) ∈
      Submodule.span K {exteriorPower.ιMulti K r bU} := hspan_top ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hy0 with ⟨a, ha⟩
  have hL : exteriorPower.wedge K U (r - ℓ) ℓ z' y = 0 ↔ a = 0 := by
    rw [← eU.map_eq_zero_iff, ← ha, smul_eq_zero, or_iff_left htop_ne]
  have hcoe_w : (exteriorPower.map ((r - ℓ) + ℓ) U.subtype
      (exteriorPower.wedge K U (r - ℓ) ℓ z' y) : ExteriorAlgebra K V) =
      a • (exteriorPower.ιMulti K r (U.subtype ∘ bU) : ExteriorAlgebra K V) := by
    have hweq : exteriorPower.wedge K U (r - ℓ) ℓ z' y =
        eU.symm (a • exteriorPower.ιMulti K r bU) := eU.eq_symm_apply.mpr ha.symm
    rw [hweq, coe_map_ofEq_symm hdeg U.subtype (a • exteriorPower.ιMulti K r bU), map_smul,
      Submodule.coe_smul, exteriorPower.map_apply_ιMulti]
  have hR_eq : (z : ExteriorAlgebra K V) * (exteriorPower.map ℓ U.subtype y : ExteriorAlgebra K V) =
      ((-1 : K) ^ (ℓ * (m - r)) * a) •
        (exteriorPower.ιMulti K (r + (m - r)) (Fin.append (U.subtype ∘ bU) w) :
          ExteriorAlgebra K V) := by
    rw [hz, mul_assoc, mul_ιMulti_comm_exterior (exteriorPower.map ℓ U.subtype y) w,
      mul_smul_comm, ← mul_assoc]
    have hwm : (exteriorPower.map (r - ℓ) U.subtype z' : ExteriorAlgebra K V) *
        (exteriorPower.map ℓ U.subtype y : ExteriorAlgebra K V) =
        (exteriorPower.map ((r - ℓ) + ℓ) U.subtype (exteriorPower.wedge K U (r - ℓ) ℓ z' y) :
          ExteriorAlgebra K V) := by
      rw [← exteriorPower.coe_wedge, exteriorPower.wedge_map_apply]
    rw [hwm, hcoe_w, smul_mul_assoc, smul_smul]
    congr 1
    exact (TauCeti.ExteriorAlgebra.ιMulti_comp_append LinearMap.id (U.subtype ∘ bU) w).symm
  have happ_ne : exteriorPower.ιMulti K (r + (m - r)) (Fin.append (U.subtype ∘ bU) w) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).mpr hli
  have hsign_ne : (-1 : K) ^ (ℓ * (m - r)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hR : exteriorPower.wedge K V (m - ℓ) ℓ z (exteriorPower.map ℓ U.subtype y) = 0 ↔ a = 0 := by
    rw [← Subtype.coe_inj, Submodule.coe_zero, exteriorPower.coe_wedge, hR_eq, smul_eq_zero,
      Submodule.coe_eq_zero, mul_eq_zero, or_iff_left happ_ne, or_iff_right hsign_ne]
  exact hR.trans hL.symm

private lemma cast_ιMulti_append {k₁ k₂ p : ℕ} (hdeg : k₁ + k₂ = p) (u : Fin k₁ → V)
    (w : Fin k₂ → V) :
    (LinearEquiv.ofEq (⋀[K]^(k₁ + k₂) V) (⋀[K]^p V) (congrArg (⋀[K]^· V) hdeg))
        (exteriorPower.wedge K V k₁ k₂ (exteriorPower.ιMulti K k₁ u)
          (exteriorPower.ιMulti K k₂ w)) =
      exteriorPower.ιMulti K p (Fin.append u w ∘ finCongr hdeg.symm) := by
  apply Subtype.ext
  change ((LinearEquiv.ofEq (⋀[K]^(k₁ + k₂) V) (⋀[K]^p V) (congrArg (⋀[K]^· V) hdeg) _ :
    ⋀[K]^p V) : ExteriorAlgebra K V) = _
  rw [coe_linearEquiv_ofEq hdeg, exteriorPower.coe_wedge]
  change (ExteriorAlgebra.ιMulti K k₁ u) * (ExteriorAlgebra.ιMulti K k₂ w) =
    ExteriorAlgebra.ιMulti K p (Fin.append u w ∘ finCongr hdeg.symm)
  exact (TauCeti.ExteriorAlgebra.ιMulti_comp_append LinearMap.id u w).symm.trans
    (TauCeti.ExteriorAlgebra.ιMulti_comp_cast hdeg.symm (Fin.append u w)).symm

private lemma exists_nonzero_smul_of_span_eq [FiniteDimensional K V] {p : ℕ} {W : Submodule K V}
    (hW : Module.finrank K W = p) {w₀ w₁ : Fin p → V} (hw₀ : LinearIndependent K w₀)
    (hw₁ : LinearIndependent K w₁) (hsp₀ : Submodule.span K (Set.range w₀) = W)
    (hsp₁ : Submodule.span K (Set.range w₁) = W) :
    ∃ c : K, c ≠ 0 ∧ exteriorPower.ιMulti K p w₀ = c • exteriorPower.ιMulti K p w₁ := by
  have hW_top : Module.finrank K ↥(⋀[K]^p W) = 1 := by
    rw [exteriorPower.finrank_eq, hW, Nat.choose_self]
  let w₀W : Fin p → W := fun i ↦ ⟨w₀ i, hsp₀ ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  let w₁W : Fin p → W := fun i ↦ ⟨w₁ i, hsp₁ ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  let e₀ := exteriorPower.ιMulti K p w₀W
  let e₁ := exteriorPower.ιMulti K p w₁W
  have he₀_ne : e₀ ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff w₀W).mpr
    (LinearIndependent.of_comp W.subtype hw₀)
  have he₁_ne : e₁ ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff w₁W).mpr
    (LinearIndependent.of_comp W.subtype hw₁)
  have hsp : Submodule.span K {e₁} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he₁_ne, hW_top])
  rcases Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top : e₀ ∈ _) with ⟨c, hc⟩
  refine ⟨c, fun h0 ↦ he₀_ne (by rw [← hc, h0, zero_smul]), ?_⟩
  have h0 : exteriorPower.map p W.subtype e₀ = exteriorPower.ιMulti K p w₀ := by
    rw [exteriorPower.map_apply_ιMulti]; rfl
  have h1 : exteriorPower.map p W.subtype e₁ = exteriorPower.ιMulti K p w₁ := by
    rw [exteriorPower.map_apply_ιMulti]; rfl
  rw [← h0, ← hc, map_smul, h1]

private lemma submodule_eq_inf_of_proj_eq {E : Type*} [AddCommGroup E] [Module K E]
    {P : Projectivization.Subspace K E} {A B : Submodule K E}
    (h : P = A.projectivization ⊓ B.projectivization) : P.submodule = A ⊓ B := by
  have h' := congr_arg Projectivization.Subspace.submodule h
  rwa [submodule_inf, Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.Subspace.submodule.apply_symm_apply] at h'

private lemma isSchubertDecomposableHyperplane_truncated_mp {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (P' : Projectivization.Subspace K
      (⋀[K]^ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)))
    (hhyp' : IsSchubertHyperplane (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) P')
    {z : ⋀[K]^(m - ℓ) V} (hz_dec : exteriorPower.IsDecomposable z)
    (hz_blk : ∀ i ∈ schubertBlockEnds α,
      Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
        (α i : ℕ) - (i : ℕ))
    (hz_eq : Projectivization.Subspace.span
        (Projectivization.map (exteriorPower.map ℓ
          (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype)
          (exteriorPower.map_injective_field (Submodule.injective_subtype _)) '' P') =
      (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
        (pluckerSchubertSubspace b α).projectivization) :
    ∃ z' : ⋀[K]^(((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1) - ℓ)
        ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ),
      IsSchubertDecomposableElem (truncatedFlagBasis b hℓ α) (truncatedSchubertIndex hℓ α) z' ∧
        P' = (LinearMap.ker (exteriorPower.wedge K _ _ ℓ z')).projectivization ⊓
          (pluckerSchubertSubspace (truncatedFlagBasis b hℓ α)
            (truncatedSchubertIndex hℓ α)).projectivization := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  let U := b.flag (α lastIdx).succ
  let bU := truncatedFlagBasis b hℓ α
  let αU := truncatedSchubertIndex hℓ α
  let f : ⋀[K]^ℓ U →ₗ[K] ⋀[K]^ℓ V := exteriorPower.map ℓ U.subtype
  have hf : Function.Injective f := exteriorPower.map_injective_field U.injective_subtype
  have hPsub : (Projectivization.Subspace.span (Projectivization.map f hf '' P')).submodule =
      P'.submodule.map f := span_map_submodule f hf P'
  have hℓr : ℓ ≤ r := le_of_orderEmbedding αU
  have hdeg : (r - ℓ) + (m - r) = m - ℓ := by have := (α lastIdx).isLt; omega
  have hWmap : pluckerSchubertSubspace b α = (pluckerSchubertSubspace bU αU).map f :=
    (pluckerSchubertSubspace_truncated_map b hℓ α).symm
  have hz_P := submodule_eq_inf_of_proj_eq hz_eq
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L := by
    have htop : Module.finrank K ↥(⋀[K]^(Module.finrank K V) V) = 1 := by
      rw [exteriorPower.finrank_eq, Nat.choose_self]
    have : Nontrivial ↥(⋀[K]^(Module.finrank K V) V) :=
      Module.finrank_pos_iff.mp (by rw [htop]; omega)
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : ⋀[K]^(Module.finrank K V) V)
    have hsp : (K ∙ e₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he₀, htop])
    let vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K :=
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ (K ∙ e₀) hsp.symm)).trans
        (LinearEquiv.toSpanNonzeroSingleton K _ e₀ he₀).symm
    have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by have := le_of_orderEmbedding α; omega
    by_contra! hall
    have hle : pluckerSchubertSubspace b α ≤
        LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z) := fun x hx ↦ by
      rw [LinearMap.mem_ker, ← exteriorPower.wedgePairing_eq_zero_iff vol hpℓ]
      refine eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety b α
        (f := exteriorPower.wedgePairing vol hpℓ z) (fun L hL ↦ ?_) hx
      have hwa := hall L hL
      rwa [← pluckerEmbedding_mem_wedgeHyperplane_iff vol hpℓ z L, wedgeHyperplane_def,
        dualAnnihilatorHyperplane_def, Submodule.mem_projectivization_iff_submodule_le,
        Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem,
        LinearMap.mem_ker] at hwa
    have hlt : P'.submodule.map f < pluckerSchubertSubspace b α := by
      rw [hWmap, lt_iff_le_and_ne]
      have h1 := ((isSchubertHyperplane_iff_covBy_submodule bU αU P').mp hhyp').1
      exact ⟨Submodule.map_mono h1.le, fun heq ↦
        h1.ne (Submodule.map_injective_of_injective hf heq)⟩
    exact hlt.not_ge ((hPsub.symm.trans hz_P) ▸ le_inf hle le_rfl)
  let W := exteriorPower.annihilatorSubspace z
  have hfinWU : Module.finrank K ↥(W ⊓ U) = r - ℓ := by
    have h := finrank_annihilatorSubspace_inf_flag_last_of_not_forall_wedgeAnnihilates
      hℓ b α hz_dec hne
    have hαlast : ℓ - 1 ≤ (α lastIdx : ℕ) := by
      simpa [lastIdx] using val_le_orderEmbedding_apply α lastIdx
    change Module.finrank K ↥(W ⊓ U) = (α lastIdx : ℕ) - (ℓ - 1) at h
    omega
  let W' : Submodule K U := W.comap U.subtype
  have hW'map : W'.map U.subtype = W ⊓ U := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hfinW' : Module.finrank K W' = r - ℓ :=
    (LinearEquiv.finrank_eq (W'.equivMapOfInjective U.subtype U.injective_subtype)).trans
      (by rw [hW'map, hfinWU])
  let bW' := Module.finBasisOfFinrankEq K W' hfinW'
  let u : Fin (r - ℓ) → U := W'.subtype ∘ bW'
  let z' := exteriorPower.ιMulti K (r - ℓ) u
  have hu_li : LinearIndependent K u :=
    bW'.linearIndependent.map' W'.subtype (LinearMap.ker_eq_bot.mpr W'.injective_subtype)
  have hz'_dec : exteriorPower.IsDecomposable z' :=
    exteriorPower.isDecomposable_ιMulti_of_linearIndependent hu_li
  have hAnn_z' : exteriorPower.annihilatorSubspace z' = W' := by
    rw [exteriorPower.annihilatorSubspace_ιMulti_eq_span hu_li]
    change Submodule.span K (Set.range (W'.subtype ∘ bW')) = W'
    rw [Set.range_comp, ← Submodule.map_span, bW'.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hz'_blk : ∀ i ∈ schubertBlockEnds αU,
      Module.finrank K ↥(exteriorPower.annihilatorSubspace z' ⊓ bU.flag (αU i).succ) =
        (αU i : ℕ) - (i : ℕ) := by
    intro i hi
    have hi' : i ∈ schubertBlockEnds α := by simpa [schubertBlockEnds_def, αU] using hi
    have hle_U : b.flag (α i).succ ≤ U := b.flag_mono (Fin.succ_le_succ_iff.mpr
      (α.monotone (Fin.le_iff_val_le_val.mpr (show i.val ≤ lastIdx.val by dsimp [lastIdx]; omega))))
    have hblk_i : b.flag (α i).succ = (bU.flag (αU i).succ).map U.subtype := by
      convert (flag_truncatedFlagBasis_map b hℓ α (αU i).succ).symm using 2; ext; simp [αU]
    have hmap_inf : (W' ⊓ bU.flag (αU i).succ).map U.subtype = W ⊓ b.flag (α i).succ := by
      rw [Submodule.map_inf U.subtype U.injective_subtype, hW'map, ← hblk_i]
      ext x; exact ⟨fun ⟨⟨hxW, _⟩, hxF⟩ ↦ ⟨hxW, hxF⟩, fun ⟨hxW, hxF⟩ ↦ ⟨⟨hxW, hle_U hxF⟩, hxF⟩⟩
    have hfeq := LinearEquiv.finrank_eq
      ((W' ⊓ bU.flag (αU i).succ).equivMapOfInjective U.subtype U.injective_subtype)
    rw [hAnn_z', hfeq, hmap_inf]
    exact hz_blk i hi'
  let WU_sub : Submodule K W := (W ⊓ U).comap W.subtype
  obtain ⟨C_sub, hC_sub⟩ := Submodule.exists_isCompl WU_sub
  let C := C_sub.map W.subtype
  have hWU_map : WU_sub.map W.subtype = W ⊓ U := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
  have hfin_WU_sub : Module.finrank K WU_sub = r - ℓ :=
    (LinearEquiv.finrank_eq (WU_sub.equivMapOfInjective W.subtype W.injective_subtype)).trans
      (by rw [hWU_map, hfinWU])
  have hfinW : Module.finrank K W = m - ℓ :=
    exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz_dec
  have hfinC : Module.finrank K C = m - r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq WU_sub C_sub
    rw [hC_sub.codisjoint.eq_top, hC_sub.disjoint.eq_bot, finrank_bot, add_zero, finrank_top,
      hfinW, hfin_WU_sub] at hadd
    rw [← LinearEquiv.finrank_eq (C_sub.equivMapOfInjective W.subtype W.injective_subtype)]
    change Module.finrank K C_sub = m - r; omega
  let bC := Module.finBasisOfFinrankEq K C hfinC
  let w : Fin (m - r) → V := C.subtype ∘ bC
  have hdisj_UC : Disjoint U C := by
    rw [Submodule.disjoint_def]; intro x hxU hxC
    rcases Submodule.mem_map.mp hxC with ⟨⟨y, hyW⟩, hyC, rfl⟩
    exact congr_arg Subtype.val
      (Submodule.disjoint_def.mp hC_sub.disjoint ⟨y, hyW⟩ ⟨hyW, hxU⟩ hyC)
  have hli_bU :=
    linearIndependent_append_of_disjoint hdisj_UC bU.linearIndependent bC.linearIndependent
  have hli_uw :=
    linearIndependent_append_of_disjoint hdisj_UC hu_li bC.linearIndependent
  let z₁_pre := exteriorPower.wedge K V (r - ℓ) (m - r)
    (exteriorPower.map (r - ℓ) U.subtype z') (exteriorPower.ιMulti K (m - r) w)
  let z₁ : ⋀[K]^(m - ℓ) V := LinearEquiv.ofEq _ _ (congrArg (⋀[K]^· V) hdeg) z₁_pre
  have hz₁_coe : (z₁ : ExteriorAlgebra K V) =
      (exteriorPower.map (r - ℓ) U.subtype z' : ExteriorAlgebra K V) *
        (exteriorPower.ιMulti K (m - r) w : ExteriorAlgebra K V) := by
    change (z₁_pre : ExteriorAlgebra K V) = _; rw [exteriorPower.coe_wedge]
  have hz_span : Submodule.span K (Set.range (Fin.append (U.subtype ∘ u) w)) = W := by
    have hle : Submodule.span K (Set.range (Fin.append (U.subtype ∘ u) w)) ≤ W := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine Fin.addCases (motive := fun k ↦ Fin.append (U.subtype ∘ u) w k ∈ W)
        (fun t ↦ ?_) (fun t ↦ ?_) i
      · rw [Fin.append_left]; exact (bW' t).property
      · rw [Fin.append_right]
        rcases Submodule.mem_map.mp (bC t).property with ⟨⟨y, hyW⟩, _, hy⟩
        change (bC t : V) ∈ W; rw [← hy]; exact hyW
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card hli_uw, Fintype.card_fin, hfinW, hdeg])
  rcases hz_dec.exists_linearIndependent with ⟨w₀, hw₀_li, hw₀_eq⟩
  have hw₀_span : Submodule.span K (Set.range w₀) = W := by
    rw [← exteriorPower.annihilatorSubspace_ιMulti_eq_span hw₀_li, hw₀_eq]
  have hz₁_eq : z₁ = exteriorPower.ιMulti K (m - ℓ)
      (Fin.append (U.subtype ∘ u) w ∘ finCongr hdeg.symm) := by
    dsimp [z₁, z₁_pre, z']
    rw [exteriorPower.map_apply_ιMulti]
    exact cast_ιMulti_append hdeg (U.subtype ∘ u) w
  rcases exists_nonzero_smul_of_span_eq hfinW hw₀_li
      (hli_uw.comp _ (finCongr hdeg.symm).injective) hw₀_span
      (by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hz_span)
    with ⟨c, hc0, hc⟩
  have hz_eq_smul : z = c • z₁ := by
    rw [← hw₀_eq, hc, hz₁_eq]
  have hker_eq : (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).comap f =
      LinearMap.ker (exteriorPower.wedge K U (r - ℓ) ℓ z') := by
    ext y
    simp only [hz_eq_smul, Submodule.mem_comap, LinearMap.mem_ker, map_smul, LinearMap.smul_apply,
      smul_eq_zero, or_iff_right hc0]
    exact wedge_map_append_eq_zero_iff U bU hℓr w hli_bU hz₁_coe y
  have hWrange : pluckerSchubertSubspace b α ≤ LinearMap.range f :=
    hWmap ▸ LinearMap.map_le_range
  have hP'_sub : P'.submodule =
      LinearMap.ker (exteriorPower.wedge K U (r - ℓ) ℓ z') ⊓ pluckerSchubertSubspace bU αU := by
    apply Submodule.map_injective_of_injective (f := f) hf
    rw [← hPsub, hz_P, Submodule.map_inf _ hf, ← hWmap, ← hker_eq, Submodule.map_comap_eq,
      inf_comm (LinearMap.range f), inf_assoc, inf_eq_right.mpr hWrange]
  refine ⟨z', ⟨hz'_dec, hz'_blk⟩, Projectivization.Subspace.submodule.injective ?_⟩
  rw [submodule_inf, Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.Subspace.submodule.apply_symm_apply, hP'_sub]

private lemma linearIndependent_shift_tail {m r : ℕ} (b : Module.Basis (Fin m) K V)
    (hrm : r ≤ m) :
    LinearIndependent K (fun j : Fin (m - r) ↦ b ⟨r + j.val, by omega⟩) := by
  refine b.linearIndependent.comp (fun j : Fin (m - r) ↦ ⟨r + j.val, by omega⟩) fun a c h ↦ ?_
  have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

private lemma disjoint_flag_span_tail {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Disjoint (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)
      (Submodule.span K (Set.range fun j :
          Fin (m - ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1)) ↦
        b ⟨((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1) + j.val,
          by have := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt; omega⟩)) := by
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  have hrm : r ≤ m := (α lastIdx).isLt
  have hspU : b.flag (α lastIdx).succ = Submodule.span K (b '' {i : Fin m | i.val < r}) := by
    rw [Module.Basis.flag]
    refine congr_arg (Submodule.span K) (congr_arg (Set.image b) ?_)
    ext i; simp only [Set.mem_ofPred_eq, Fin.castSucc_lt_succ_iff, Fin.le_iff_val_le_val, r]; omega
  have hspC : Submodule.span K (Set.range fun j : Fin (m - r) ↦ b ⟨r + j.val, by omega⟩) =
      Submodule.span K (b '' {k : Fin m | r ≤ k.val}) := by
    congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨r + j.val, by omega⟩, by simp, hj⟩, fun ⟨i, hi, hix⟩ ↦ ?_⟩
    refine ⟨⟨i.val - r, by omega⟩, Eq.trans ?_ hix⟩
    exact congr_arg b (Fin.ext (by dsimp; omega))
  change Disjoint (b.flag (α lastIdx).succ)
    (Submodule.span K (Set.range fun j : Fin (m - r) ↦ b ⟨r + j.val, by omega⟩))
  rw [hspU, hspC]
  exact b.linearIndependent.disjoint_span_image (Set.disjoint_iff.mpr fun i ⟨h1, h2⟩ ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; omega)

private lemma isSchubertDecomposableHyperplane_truncated_mpr {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (P' : Projectivization.Subspace K
      (⋀[K]^ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)))
    {z' : ⋀[K]^(((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1) - ℓ)
      ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)}
    (hz'_dec : exteriorPower.IsDecomposable z')
    (hz'_blk : ∀ i ∈ schubertBlockEnds (truncatedSchubertIndex hℓ α),
      Module.finrank K ↥(exteriorPower.annihilatorSubspace z' ⊓
        (truncatedFlagBasis b hℓ α).flag (truncatedSchubertIndex hℓ α i).succ) =
        (truncatedSchubertIndex hℓ α i : ℕ) - (i : ℕ))
    (hz'_eq : P' = (LinearMap.ker (exteriorPower.wedge K _ _ ℓ z')).projectivization ⊓
      (pluckerSchubertSubspace (truncatedFlagBasis b hℓ α)
        (truncatedSchubertIndex hℓ α)).projectivization) :
    ∃ z : ⋀[K]^(m - ℓ) V, IsSchubertDecomposableElem b α z ∧
      Projectivization.Subspace.span
        (Projectivization.map (exteriorPower.map ℓ
          (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype)
          (exteriorPower.map_injective_field (Submodule.injective_subtype _)) '' P') =
      (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
        (pluckerSchubertSubspace b α).projectivization := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  let U := b.flag (α lastIdx).succ
  let bU := truncatedFlagBasis b hℓ α
  let αU := truncatedSchubertIndex hℓ α
  let f : ⋀[K]^ℓ U →ₗ[K] ⋀[K]^ℓ V := exteriorPower.map ℓ U.subtype
  have hf : Function.Injective f := exteriorPower.map_injective_field U.injective_subtype
  have hPsub : (Projectivization.Subspace.span (Projectivization.map f hf '' P')).submodule =
      P'.submodule.map f := span_map_submodule f hf P'
  have hℓr : ℓ ≤ r := le_of_orderEmbedding αU
  have hrm : r ≤ m := (α lastIdx).isLt
  have hdeg : (r - ℓ) + (m - r) = m - ℓ := by omega
  have hWmap : pluckerSchubertSubspace b α = (pluckerSchubertSubspace bU αU).map f :=
    (pluckerSchubertSubspace_truncated_map b hℓ α).symm
  have hz'_P := submodule_eq_inf_of_proj_eq hz'_eq
  let w₀ : Fin (m - r) → V := fun j ↦ b ⟨r + j.val, by omega⟩
  let C := Submodule.span K (Set.range w₀)
  have hw₀_li : LinearIndependent K w₀ := linearIndependent_shift_tail b hrm
  let w : Fin (m - r) → C := fun j ↦ ⟨w₀ j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hw_li : LinearIndependent K w := LinearIndependent.of_comp C.subtype hw₀_li
  have hdisj_UC : Disjoint U C := disjoint_flag_span_tail b hℓ α
  have hli_bU := linearIndependent_append_of_disjoint hdisj_UC bU.linearIndependent hw_li
  let z₁_pre := exteriorPower.wedge K V (r - ℓ) (m - r)
    (exteriorPower.map (r - ℓ) U.subtype z') (exteriorPower.ιMulti K (m - r) (C.subtype ∘ w))
  let z : ⋀[K]^(m - ℓ) V := LinearEquiv.ofEq _ _ (congrArg (⋀[K]^· V) hdeg) z₁_pre
  have hz_coe : (z : ExteriorAlgebra K V) =
      (exteriorPower.map (r - ℓ) U.subtype z' : ExteriorAlgebra K V) *
        (exteriorPower.ιMulti K (m - r) (C.subtype ∘ w) : ExteriorAlgebra K V) := by
    change (z₁_pre : ExteriorAlgebra K V) = _; rw [exteriorPower.coe_wedge]
  rcases hz'_dec.exists_linearIndependent with ⟨u, hu_li, hu_eq⟩
  have hli_uw := linearIndependent_append_of_disjoint hdisj_UC hu_li hw_li
  have hz_eq_ι : z = exteriorPower.ιMulti K (m - ℓ)
      (Fin.append (U.subtype ∘ u) (C.subtype ∘ w) ∘ finCongr hdeg.symm) := by
    dsimp [z, z₁_pre]
    rw [← hu_eq, exteriorPower.map_apply_ιMulti]
    exact cast_ιMulti_append hdeg (U.subtype ∘ u) (C.subtype ∘ w)
  have hz_dec : exteriorPower.IsDecomposable z :=
    hz_eq_ι ▸ exteriorPower.isDecomposable_ιMulti_of_linearIndependent
      (hli_uw.comp _ (finCongr hdeg.symm).injective)
  have hAnn_z : exteriorPower.annihilatorSubspace z =
      (exteriorPower.annihilatorSubspace z').map U.subtype ⊔ C := by
    rw [hz_eq_ι, exteriorPower.annihilatorSubspace_ιMulti_eq_span
        (hli_uw.comp _ (finCongr hdeg.symm).injective),
      ← hu_eq, exteriorPower.annihilatorSubspace_ιMulti_eq_span hu_li,
      Submodule.map_span, ← Set.range_comp, ← Submodule.span_union]
    congr 1; ext x
    simp only [Set.mem_range, Set.mem_union, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.addCases
        (motive := fun k ↦ Fin.append (U.subtype ∘ u) (C.subtype ∘ w) k ∈
          Set.range (U.subtype ∘ u) ∪ Set.range w₀)
        (fun t ↦ Or.inl ⟨t, by simp⟩) (fun t ↦ Or.inr ⟨t, by simp [w]⟩) (finCongr hdeg.symm i)
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨finCongr hdeg (Fin.castAdd (m - r) t), by simp⟩
      · refine ⟨finCongr hdeg (Fin.natAdd (r - ℓ) t), ?_⟩
        have hfc : finCongr hdeg.symm (finCongr hdeg (Fin.natAdd (r - ℓ) t)) =
            Fin.natAdd (r - ℓ) t := by simp
        rw [hfc, Fin.append_right]; rfl
  have hz_blk : ∀ i ∈ schubertBlockEnds α,
      Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
        (α i : ℕ) - (i : ℕ) := by
    intro i hi
    have hi' : i ∈ schubertBlockEnds αU := by simpa [schubertBlockEnds_def, αU] using hi
    have hle_U : b.flag (α i).succ ≤ U := b.flag_mono (Fin.succ_le_succ_iff.mpr
      (α.monotone (Fin.le_iff_val_le_val.mpr (show i.val ≤ lastIdx.val by dsimp [lastIdx]; omega))))
    have hblk_i : b.flag (α i).succ = (bU.flag (αU i).succ).map U.subtype := by
      convert (flag_truncatedFlagBasis_map b hℓ α (αU i).succ).symm using 2; ext; simp [αU]
    have hmap_inf : exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ =
        (exteriorPower.annihilatorSubspace z' ⊓ bU.flag (αU i).succ).map U.subtype := by
      rw [hAnn_z, Submodule.map_inf U.subtype U.injective_subtype, ← hblk_i]
      ext x; simp only [Submodule.mem_inf]
      constructor
      · rintro ⟨hxAnn, hxF⟩
        rcases Submodule.mem_sup.mp hxAnn with ⟨a, ha, c, hc, rfl⟩
        have haU : a ∈ U := by rcases Submodule.mem_map.mp ha with ⟨a', _, rfl⟩; exact a'.property
        have hc0 : c = 0 := Submodule.disjoint_def.mp hdisj_UC c
          (by simpa using U.sub_mem (hle_U hxF) haU) hc
        rw [hc0, add_zero] at hxF ⊢; exact ⟨ha, hxF⟩
      · rintro ⟨ha, hxF⟩
        exact ⟨(le_sup_left : _ ≤ _ ⊔ C) ha, hxF⟩
    have hfeq := LinearEquiv.finrank_eq
      ((exteriorPower.annihilatorSubspace z' ⊓ bU.flag (αU i).succ).equivMapOfInjective
        U.subtype U.injective_subtype)
    rw [hmap_inf, ← hfeq]
    exact hz'_blk i hi'
  have hker_eq : (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).comap f =
      LinearMap.ker (exteriorPower.wedge K U (r - ℓ) ℓ z') := by
    ext y; exact wedge_map_append_eq_zero_iff U bU hℓr (C.subtype ∘ w) hli_bU hz_coe y
  have hWrange : pluckerSchubertSubspace b α ≤ LinearMap.range f :=
    hWmap ▸ LinearMap.map_le_range
  have hP_sub : (Projectivization.Subspace.span (Projectivization.map f hf '' P')).submodule =
      LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z) ⊓ pluckerSchubertSubspace b α := by
    rw [hPsub, hz'_P, Submodule.map_inf _ hf, ← hWmap, ← hker_eq, Submodule.map_comap_eq,
      inf_comm (LinearMap.range f), inf_assoc, inf_eq_right.mpr hWrange]
  refine ⟨z, ⟨hz_dec, hz_blk⟩, Projectivization.Subspace.submodule.injective ?_⟩
  rw [submodule_inf, Projectivization.Subspace.submodule.apply_symm_apply,
    Projectivization.Subspace.submodule.apply_symm_apply, hP_sub]

/-- Truncation invariance of `Grassmannian.IsSchubertDecomposableHyperplane` to
`b.flag (α_{ℓ-1}).succ`. -/
theorem isSchubertDecomposableHyperplane_truncated_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (P' : Projectivization.Subspace K
      (⋀[K]^ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ))) :
    IsSchubertDecomposableHyperplane b α
      (Projectivization.Subspace.span
        (Projectivization.map (exteriorPower.map ℓ
          (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype)
          (exteriorPower.map_injective_field (Submodule.injective_subtype _)) '' P')) ↔
      IsSchubertDecomposableHyperplane (truncatedFlagBasis b hℓ α)
        (truncatedSchubertIndex hℓ α) P' := by
  rw [isSchubertDecomposableHyperplane_def, isSchubertDecomposableHyperplane_def,
    isSchubertHyperplane_truncated_iff]
  exact and_congr_right fun hhyp' ↦
    ⟨fun ⟨z, ⟨hz_dec, hz_blk⟩, hz_eq⟩ ↦
      isSchubertDecomposableHyperplane_truncated_mp b hℓ α P' hhyp' hz_dec hz_blk hz_eq,
     fun ⟨z', ⟨hz'_dec, hz'_blk⟩, hz'_eq⟩ ↦
      isSchubertDecomposableHyperplane_truncated_mpr b hℓ α P' hz'_dec hz'_blk hz'_eq⟩

end Truncation

end SchubertDecomposability

end Grassmannian
