module

public import PaperLib.Combinatorics.AssociationScheme.Rainbow

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rainbow Algebra Properties, Fusions, Isomorphisms, and Witnesses

Continuation of `PaperLib.Combinatorics.AssociationScheme.Rainbow`:
1. Symmetry, homogeneity, and characteristic-dependent regularity of rainbow algebras
   (`RainbowAlgebra.IsSymmetric`, `RainbowAlgebra.IsHomogeneous`, `RainbowAlgebra.IsRegular`),
   showing that regularity of a rainbow algebra matches relational regularity whenever
   `|X| < ringChar F` or `ringChar F = 0`, and that regular rainbow algebras are homogeneous in
   every characteristic.
2. Relational fusions (`IsFusion`), subalgebra inclusion equivalence, rank monotonicity, bounded
   order structure (`⊥` and `⊤`) on `RainbowAlgebra X F`, combinatorial rainbow isomorphisms
   (`RelRainbowIso`), transport along vertex equivalences (`RainbowAlgebra.map`), and permutation
   conjugation (`RainbowAlgebra.conjPerm`).
3. Concrete non-degenerate finite witnesses (`discreteRelRainbow`, `trivialRelRainbow`,
   `directedThreeCycleRainbow`, and the modular regularity sharpness witness
   `finFiveModThreeRainbow` on `Fin 5` over `ZMod 3`).

## Main declarations

* `RainbowAlgebra.IsSymmetric`, `RainbowAlgebra.IsHomogeneous`, `RainbowAlgebra.IsRegular`,
  `isSymmetric_rainbowAlgebra_iff`, `isHomogeneous_rainbowAlgebra_iff`,
  `isRegular_rainbowAlgebra_of_isRegular`, `isRegular_rainbowAlgebra_iff_of_char`,
  `isRegular_rainbowAlgebra_iff`, `RainbowAlgebra.IsRegular.isHomogeneous`.
* `IsFusion`, `isFusion_iff_forall_subset`, `isFusion_iff_relAt`, `IsFusion.antisymm`,
  `rainbowAlgebra_le_iff_isFusion`, `RainbowAlgebra.le_iff_isFusion`, `rainbowRank_le_of_isFusion`.
* `RelRainbowIso`, `RelRainbowIso.refl`, `RelRainbowIso.symm`, `RelRainbowIso.trans`,
  `RainbowAlgebra.map`, `map_rainbowAlgebra`, `permMatrix_conj_eq_reindex`,
  `RainbowAlgebra.conjPerm`.
* `directedThreeCycleRel`, `directedThreeCycleRainbow`, `finFiveModThreeRainbow`,
  `exists_isRegular_not_isRegularRelRainbow`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Symmetry, Homogeneity, and Regularity of Rainbow Algebras -/

section RainbowAlgebraProperties
universe u v
variable {X : Type u} {F : Type v} [Fintype X] [DecidableEq X] [Field F]

namespace RainbowAlgebra

/-- A rainbow algebra is *symmetric* if every member equals its transpose. -/
@[expose] def IsSymmetric (A : RainbowAlgebra X F) : Prop := ∀ M ∈ A, Mᵀ = M

lemma isSymmetric_def (A : RainbowAlgebra X F) : A.IsSymmetric = (∀ M ∈ A, Mᵀ = M) := rfl

@[simp, grind =] lemma isSymmetric_iff {A : RainbowAlgebra X F} :
    A.IsSymmetric ↔ ∀ M ∈ A, Mᵀ = M := Iff.rfl

/-- A rainbow algebra is *homogeneous* if $I_X \circ M \in \mathrm{span}_F\{I_X\}$ for all
$M \in A$. -/
@[expose] def IsHomogeneous (A : RainbowAlgebra X F) : Prop :=
  ∀ M ∈ A, Matrix.hadamard 1 M ∈ Submodule.span F ({(1 : Matrix X X F)} : Set _)

lemma isHomogeneous_def (A : RainbowAlgebra X F) : A.IsHomogeneous =
    (∀ M ∈ A, Matrix.hadamard 1 M ∈ Submodule.span F ({(1 : Matrix X X F)} : Set _)) := rfl

@[simp, grind =] lemma isHomogeneous_iff {A : RainbowAlgebra X F} : A.IsHomogeneous ↔
    ∀ M ∈ A, Matrix.hadamard 1 M ∈ Submodule.span F ({(1 : Matrix X X F)} : Set _) := Iff.rfl

/-- A rainbow algebra is homogeneous iff every matrix in it has constant diagonal. -/
lemma isHomogeneous_iff_exists_diag_eq {A : RainbowAlgebra X F} :
    A.IsHomogeneous ↔ ∀ M ∈ A, ∃ c : F, ∀ x : X, M x x = c := by
  refine forall₂_congr fun M _ ↦ ?_; rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ by
      simpa [Matrix.hadamard_apply] using (congr_fun (congr_fun hc x) x).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Matrix.ext fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [Matrix.hadamard_apply, hc x]
      · simp [Matrix.hadamard_apply, Matrix.one_apply_ne hxy]⟩⟩

/-- A rainbow algebra is *regular* if $J_X M \in \mathrm{span}_F\{J_X\}$ for all $M \in A$. -/
@[expose] def IsRegular (A : RainbowAlgebra X F) : Prop :=
  ∀ M ∈ A, allOnes X F * M ∈ Submodule.span F ({allOnes X F} : Set _)

lemma isRegular_def (A : RainbowAlgebra X F) :
    A.IsRegular = (∀ M ∈ A, allOnes X F * M ∈ Submodule.span F ({allOnes X F} : Set _)) := rfl

@[simp, grind =] lemma isRegular_iff {A : RainbowAlgebra X F} :
    A.IsRegular ↔ ∀ M ∈ A, allOnes X F * M ∈ Submodule.span F ({allOnes X F} : Set _) := Iff.rfl

/-- Regularity is equivalent to closure under right multiplication by $J_X$ into
$\mathrm{span}_F\{J_X\}$. -/
lemma isRegular_iff_mul_allOnes {A : RainbowAlgebra X F} :
    A.IsRegular ↔ ∀ M ∈ A, M * allOnes X F ∈ Submodule.span F ({allOnes X F} : Set _) := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩ <;>
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h Mᵀ (A.transpose_mem hM))
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      simpa [Matrix.transpose_mul, Matrix.transpose_smul] using congr_arg Matrix.transpose hc⟩

/-- On a nonempty vertex type, a rainbow algebra is regular iff every matrix has constant column
sums. -/
lemma isRegular_iff_const_col_sum [Nonempty X] {A : RainbowAlgebra X F} :
    A.IsRegular ↔ ∀ M ∈ A, ∃ c : F, ∀ y : X, ∑ x : X, M x y = c := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine forall₂_congr fun M _ ↦ ?_; rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun y ↦ by
      simpa [Matrix.mul_apply, allOnes_apply] using (congr_fun (congr_fun hc x₀) y).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Matrix.ext fun x y ↦ by
      simpa [Matrix.mul_apply, allOnes_apply] using (hc y).symm⟩⟩

/-- On a nonempty vertex type, a rainbow algebra is regular iff every matrix has constant row
sums. -/
lemma isRegular_iff_const_row_sum [Nonempty X] {A : RainbowAlgebra X F} :
    A.IsRegular ↔ ∀ M ∈ A, ∃ c : F, ∀ x : X, ∑ y : X, M x y = c := by
  rw [isRegular_iff_mul_allOnes]; obtain ⟨y₀⟩ := ‹Nonempty X›
  refine forall₂_congr fun M _ ↦ ?_; rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ by
      simpa [Matrix.mul_apply, allOnes_apply] using (congr_fun (congr_fun hc x) y₀).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Matrix.ext fun x y ↦ by
      simpa [Matrix.mul_apply, allOnes_apply] using (hc x).symm⟩⟩

end RainbowAlgebra

private lemma nat_eq_of_cast_eq_of_char_rf {n : ℕ}
    (hchar : n < ringChar F ∨ ringChar F = 0) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (heq : (a : F) = (b : F)) : a = b := by
  rcases hchar with hlt | hz
  · have hord : ∀ x y : ℕ, x ≤ y → y < ringChar F → (x : F) = (y : F) → x = y := by
      intro x y hxy hylt hc
      have hdvd := ringChar.dvd (by rw [Nat.cast_sub hxy, hc, sub_self] : ((y - x : ℕ) : F) = 0)
      rcases Nat.eq_zero_or_pos (y - x) with h0 | hpos
      · omega
      · exact False.elim ((Nat.le_of_dvd hpos hdvd).not_gt (by omega))
    rcases le_total a b with h | h
    · exact hord a b h (hb.trans_lt hlt) heq
    · exact (hord b a h (ha.trans_lt hlt) heq.symm).symm
  · have : CharZero F := (@CharP.ringChar_zero_iff_CharZero F _).mp hz
    exact Nat.cast_injective heq

/-- Over any field, `rainbowAlgebra F hS` is symmetric iff `S` is symmetric. -/
theorem isSymmetric_rainbowAlgebra_iff {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsSymmetric ↔ IsSymmetricRelRainbow S := by
  refine ⟨fun hsym s hs ↦ ?_, fun hsym M hM ↦ ?_⟩
  · have ht := hsym (relAdjMatrix F s) (relAdjMatrix_mem_rainbowAlgebra F hS hs)
    rw [transpose_relAdjMatrix_eq] at ht; simpa using congr_arg matrixRel ht
  · rw [mem_rainbowAlgebra_iff] at hM
    refine Submodule.span_induction ?_ Matrix.transpose_zero
      (fun _ _ _ _ hA hB ↦ by rw [Matrix.transpose_add, hA, hB])
      (fun c _ _ hA ↦ by rw [Matrix.transpose_smul, hA]) hM
    rintro _ ⟨s, hs, rfl⟩; rw [transpose_relAdjMatrix_eq, hsym s hs]

/-- A rainbow algebra `A` is symmetric iff its basic relations `A.relSet` are symmetric. -/
theorem RainbowAlgebra.isSymmetric_iff_isSymmetricRelRainbow (A : RainbowAlgebra X F) :
    A.IsSymmetric ↔ IsSymmetricRelRainbow A.relSet := by
  conv_lhs => rw [← rainbowAlgebra_relSet A]
  exact isSymmetric_rainbowAlgebra_iff A.isRelRainbow_relSet

/-- On a nonempty finite set, `rainbowAlgebra F hS` is homogeneous iff `S` is homogeneous. -/
theorem isHomogeneous_rainbowAlgebra_iff [Nonempty X] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) : (rainbowAlgebra F hS).IsHomogeneous ↔ IsHomogeneousRelRainbow S := by
  rw [RainbowAlgebra.isHomogeneous_iff_exists_diag_eq, isHomogeneousRelRainbow_iff]
  refine ⟨fun h ↦ ?_, fun hdiag M hM ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨c, hc⟩ := h (relAdjMatrix F (relAt S x₀ x₀))
      (relAdjMatrix_mem_rainbowAlgebra F hS (hS.relAt_mem x₀ x₀))
    have hc1 : c = 1 := (hc x₀).symm.trans (relAdjMatrix_apply_of_mem (hS.mem_relAt x₀ x₀))
    exact diag_eq_of_forall_mem hS x₀ fun x ↦ by
      by_contra hnot
      have h1 : relAdjMatrix F (relAt S x₀ x₀) x x = 1 := (hc x).trans hc1
      rw [relAdjMatrix_apply_of_notMem hnot] at h1; exact zero_ne_one h1
  · rw [mem_rainbowAlgebra_iff] at hM
    refine Submodule.span_induction (p := fun M _ ↦ ∃ c : F, ∀ x : X, M x x = c) ?_
      ⟨0, fun _ ↦ rfl⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun x ↦ by simp [h₁ x, h₂ x]⟩)
      (fun c _ _ ⟨c₁, h₁⟩ ↦ ⟨c * c₁, fun x ↦ by simp [h₁ x]⟩) hM
    rintro _ ⟨s, hs, rfl⟩; by_cases heq : s = fullDiagRel X
    · subst heq; exact ⟨1, fun x ↦ relAdjMatrix_apply_of_mem (mem_fullDiagRel_iff.mpr rfl)⟩
    · exact ⟨0, fun x ↦ relAdjMatrix_apply_of_notMem fun hxx ↦
        heq (hS.eq_of_mem hs hdiag hxx (mem_fullDiagRel_iff.mpr rfl))⟩

/-- On a nonempty finite set, a rainbow algebra `A` is homogeneous iff `A.relSet` is
homogeneous. -/
theorem RainbowAlgebra.isHomogeneous_iff_isHomogeneousRelRainbow [Nonempty X]
    (A : RainbowAlgebra X F) : A.IsHomogeneous ↔ IsHomogeneousRelRainbow A.relSet := by
  conv_lhs => rw [← rainbowAlgebra_relSet A]
  exact isHomogeneous_rainbowAlgebra_iff A.isRelRainbow_relSet

/-- Over any field, if every basic relation of `S` is regular, then `rainbowAlgebra F hS` is
regular. -/
theorem isRegular_rainbowAlgebra_of_isRegular {S : Set (Set (X × X))} (hS : IsRelRainbow S)
    (hreg : IsRegularRelRainbow S) : (rainbowAlgebra F hS).IsRegular := by
  intro M hM; rw [mem_rainbowAlgebra_iff] at hM
  refine Submodule.span_induction ?_ (by rw [Matrix.mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hA hB ↦ by rw [Matrix.mul_add]; exact Submodule.add_mem _ hA hB)
    (fun c _ _ hA ↦ by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hA) hM
  rintro _ ⟨s, hs, rfl⟩
  refine Submodule.mem_span_singleton.mpr
    ⟨(relValency (relTranspose s) : F), Matrix.ext fun _ y ↦ ?_⟩
  classical
  have hst := hreg (relTranspose s) (hS.relTranspose_mem hs)
  have hcol : ∑ z : X, relAdjMatrix F s z y = (relValency (relTranspose s) : F) := by
    have hterm : ∀ z : X, relAdjMatrix F s z y = if (y, z) ∈ relTranspose s then (1 : F) else 0 :=
      fun z ↦ by by_cases hz : (z, y) ∈ s <;> simp [mem_relTranspose_iff, hz]
    simp_rw [hterm, Finset.sum_boole]; exact congr_arg Nat.cast (hst.card_relNbhd_eq y)
  simpa [Matrix.mul_apply, allOnes_apply] using hcol.symm

/-- When `|X| < ringChar F` or `ringChar F = 0`, `rainbowAlgebra F hS` is regular iff every basic
relation of `S` is regular. -/
theorem isRegular_rainbowAlgebra_iff_of_char
    (hchar : Fintype.card X < ringChar F ∨ ringChar F = 0)
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsRegular ↔ IsRegularRelRainbow S := by
  refine ⟨fun hreg s hs ↦ ?_, isRegular_rainbowAlgebra_of_isRegular hS⟩
  by_cases hne : Nonempty X
  · obtain ⟨c, hc⟩ := (RainbowAlgebra.isRegular_iff_const_row_sum.mp hreg)
      (relAdjMatrix F s) (relAdjMatrix_mem_rainbowAlgebra F hS hs)
    classical
    let x₀ := Classical.choice hne; let k₀ := (Finset.univ.filter fun y ↦ (x₀, y) ∈ s).card
    refine ⟨k₀, fun x ↦ ?_⟩
    have hsum_cast : ∀ u : X, ((Finset.univ.filter fun y ↦ (u, y) ∈ s).card : F) = c := fun u ↦ by
      have hterm : ∀ y : X, relAdjMatrix F s u y =
          if (u, y) ∈ s then (1 : F) else 0 := fun y ↦ by by_cases hy : (u, y) ∈ s <;> simp [hy]
      simpa [hterm, Finset.sum_boole] using hc u
    rw [← card_filter_eq_ncard_relNbhd]
    exact nat_eq_of_cast_eq_of_char_rf hchar (Finset.card_filter_le _ _)
      (Finset.card_filter_le _ _) ((hsum_cast x).trans (hsum_cast x₀).symm)
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- Over a characteristic-zero field, `rainbowAlgebra F hS` is regular iff `S` is regular. -/
theorem isRegular_rainbowAlgebra_iff [CharZero F] {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsRegular ↔ IsRegularRelRainbow S :=
  isRegular_rainbowAlgebra_iff_of_char (Or.inr ringChar.eq_zero) hS

/-- When `|X| < ringChar F` or `ringChar F = 0`, a rainbow algebra `A` is regular iff `A.relSet`
is regular. -/
theorem RainbowAlgebra.isRegular_iff_isRegularRelRainbow_of_char
    (hchar : Fintype.card X < ringChar F ∨ ringChar F = 0) (A : RainbowAlgebra X F) :
    A.IsRegular ↔ IsRegularRelRainbow A.relSet := by
  conv_lhs => rw [← rainbowAlgebra_relSet A]
  exact isRegular_rainbowAlgebra_iff_of_char hchar A.isRelRainbow_relSet

/-- Over a characteristic-zero field, a rainbow algebra `A` is regular iff `A.relSet` is
regular. -/
theorem RainbowAlgebra.isRegular_iff_isRegularRelRainbow [CharZero F] (A : RainbowAlgebra X F) :
    A.IsRegular ↔ IsRegularRelRainbow A.relSet :=
  A.isRegular_iff_isRegularRelRainbow_of_char (Or.inr ringChar.eq_zero)

/-- Every regular rainbow algebra over an arbitrary field is homogeneous. -/
theorem RainbowAlgebra.IsRegular.isHomogeneous {A : RainbowAlgebra X F} (hreg : A.IsRegular) :
    A.IsHomogeneous := by
  by_cases hne : Nonempty X
  · have : Nonempty X := hne; rw [A.isHomogeneous_iff_isHomogeneousRelRainbow]
    obtain ⟨x₀⟩ := hne; let s₀ := relAt A.relSet x₀ x₀
    have hs₀ := A.isRelRainbow_relSet.relAt_mem x₀ x₀
    have hsub : s₀ ⊆ fullDiagRel X :=
      (A.isRelRainbow_relSet.diag_subset_or_disjoint hs₀).resolve_right fun hdisj ↦
        Set.disjoint_left.mp hdisj (A.isRelRainbow_relSet.mem_relAt x₀ x₀)
          (mem_fullDiagRel_iff.mpr rfl)
    obtain ⟨c, hc⟩ := (RainbowAlgebra.isRegular_iff_const_row_sum.mp hreg)
      (relAdjMatrix F s₀) (A.relAdjMatrix_mem_of_mem_relSet hs₀)
    have hdiag_val : ∀ x : X, ∑ y : X, relAdjMatrix F s₀ x y = relAdjMatrix F s₀ x x := fun x ↦
      Finset.sum_eq_single x (fun y _ hyx ↦ relAdjMatrix_apply_of_notMem fun hxy ↦
        hyx (mem_fullDiagRel_iff.mp (hsub hxy)).symm) (by simp)
    have hc1 : c = 1 := by
      rw [← hc x₀, hdiag_val x₀, relAdjMatrix_apply_of_mem (A.isRelRainbow_relSet.mem_relAt x₀ x₀)]
    exact diag_eq_of_forall_mem A.isRelRainbow_relSet x₀ fun x ↦ by
      by_contra hnot
      have h1 : relAdjMatrix F s₀ x x = 1 := (hdiag_val x).symm.trans ((hc x).trans hc1)
      rw [relAdjMatrix_apply_of_notMem hnot] at h1; exact zero_ne_one h1
  · rw [RainbowAlgebra.isHomogeneous_iff_exists_diag_eq]
    intro M _; exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

end RainbowAlgebraProperties

/-! ### Section 2: Fusions, Permutation Conjugation, and Combinatorial Isomorphisms -/

section FusionsAndIso
universe u v w z
variable {X : Type u} {Y : Type w} {Z : Type z} {F : Type v}

/-- $S$ is a *fusion* of $S'$ ($S \sqsubseteq S'$) if every relation in $S$ is a union of relations
from $S'$. -/
@[expose] def IsFusion (S S' : Set (Set (X × X))) : Prop := ∀ s ∈ S, ∃ T ⊆ S', s = ⋃₀ T

lemma isFusion_def (S S' : Set (Set (X × X))) :
    IsFusion S S' = (∀ s ∈ S, ∃ T ⊆ S', s = ⋃₀ T) := rfl

@[simp, grind =] lemma isFusion_iff {S S' : Set (Set (X × X))} :
    IsFusion S S' ↔ ∀ s ∈ S, ∃ T ⊆ S', s = ⋃₀ T := Iff.rfl

/-- Every relation family is a fusion of itself. -/
lemma IsFusion.refl (S : Set (Set (X × X))) : IsFusion S S := fun s hs ↦
  ⟨{s}, Set.singleton_subset_iff.mpr hs, (Set.sUnion_singleton s).symm⟩

/-- Transitivity of `IsFusion`. -/
lemma IsFusion.trans {S₁ S₂ S₃ : Set (Set (X × X))} (h₁₂ : IsFusion S₁ S₂)
    (h₂₃ : IsFusion S₂ S₃) : IsFusion S₁ S₃ := fun s hs ↦ by
  obtain ⟨T, hTS₂, rfl⟩ := h₁₂ s hs; choose F hF using fun t : T ↦ h₂₃ t.val (hTS₂ t.property)
  refine ⟨⋃ t : T, F t, Set.iUnion_subset fun t ↦ (hF t).1, Set.Subset.antisymm ?_ ?_⟩
  · intro p ⟨t, ht, hpt⟩; have ht' := (hF ⟨t, ht⟩).2; dsimp only at ht'; rw [ht'] at hpt
    obtain ⟨u, hu, hpu⟩ := Set.mem_sUnion.mp hpt
    exact Set.mem_sUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hu⟩, hpu⟩
  · intro p ⟨u, hu, hpu⟩; obtain ⟨⟨t, ht⟩, hut⟩ := Set.mem_iUnion.mp hu
    have ht' := (hF ⟨t, ht⟩).2; dsimp only at ht'
    exact Set.mem_sUnion.mpr ⟨t, ht, ht' ▸ Set.mem_sUnion.mpr ⟨u, hut, hpu⟩⟩

/-- For rainbows, $S \sqsubseteq S'$ iff every basic relation of $S'$ is contained in one of $S$. -/
theorem isFusion_iff_forall_subset {S S' : Set (Set (X × X))} (hS : IsRelRainbow S)
    (hS' : IsRelRainbow S') : IsFusion S S' ↔ ∀ s' ∈ S', ∃ s ∈ S, s' ⊆ s := by
  refine ⟨fun hfus s' hs' ↦ ?_, fun hsub s hs ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hS'.nonempty hs'; let s := relAt S p.1 p.2; have hs := hS.relAt_mem p.1 p.2
    obtain ⟨T, hTS', hsT⟩ := hfus s hs
    obtain ⟨t, htT, hpt⟩ := Set.mem_sUnion.mp (hsT ▸ (show p ∈ s from hS.mem_relAt p.1 p.2))
    exact ⟨s, hs, (hS'.eq_of_mem hs' (hTS' htT) hp hpt) ▸ hsT.symm ▸ Set.subset_sUnion_of_mem htT⟩
  · refine ⟨{s' ∈ S' | s' ⊆ s}, fun _ h ↦ h.1, Set.Subset.antisymm ?_
      (Set.sUnion_subset fun _ h ↦ h.2)⟩
    intro ⟨x, y⟩ hxy; obtain ⟨t, ht, hs't⟩ := hsub _ (hS'.relAt_mem x y)
    exact Set.mem_sUnion.mpr ⟨_, ⟨hS'.relAt_mem x y,
      (hS.eq_of_mem ht hs (hs't (hS'.mem_relAt x y)) hxy) ▸ hs't⟩, hS'.mem_relAt x y⟩

/-- For rainbows, $S \sqsubseteq S'$ iff equality of `relAt S'` implies equality of `relAt S`. -/
theorem isFusion_iff_relAt {S S' : Set (Set (X × X))} (hS : IsRelRainbow S)
    (hS' : IsRelRainbow S') :
    IsFusion S S' ↔ ∀ x₁ y₁ x₂ y₂ : X,
      relAt S' x₁ y₁ = relAt S' x₂ y₂ → relAt S x₁ y₁ = relAt S x₂ y₂ := by
  rw [isFusion_iff_forall_subset hS hS']
  refine ⟨fun hsub x₁ y₁ x₂ y₂ heq ↦ ?_, fun href s' hs' ↦ ?_⟩
  · obtain ⟨s, hs, hs's⟩ := hsub _ (hS'.relAt_mem x₁ y₁)
    exact (hS.relAt_unique hs (hs's (hS'.mem_relAt x₁ y₁))).symm.trans
      (hS.relAt_unique hs (hs's (heq ▸ hS'.mem_relAt x₂ y₂)))
  · obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hS'.nonempty hs'
    refine ⟨relAt S x₀ y₀, hS.relAt_mem x₀ y₀, fun ⟨x, y⟩ hxy ↦ ?_⟩
    rw [← href x y x₀ y₀ ((hS'.relAt_unique hs' hxy).symm.trans (hS'.relAt_unique hs' hp₀))]
    exact hS.mem_relAt x y

private lemma isFusion_subset_of_antisymm {S S' : Set (Set (X × X))}
    (hS : IsRelRainbow S) (hS' : IsRelRainbow S') (h₁ : IsFusion S S') (h₂ : IsFusion S' S) :
    S ⊆ S' := fun s hs ↦ by
  obtain ⟨s', hs', hss'⟩ := (isFusion_iff_forall_subset hS' hS).mp h₂ s hs
  obtain ⟨t, ht, hs't⟩ := (isFusion_iff_forall_subset hS hS').mp h₁ s' hs'
  obtain ⟨p, hp⟩ := hS.nonempty hs
  rwa [Set.Subset.antisymm hss' ((hS.eq_of_mem hs ht hp (hs't (hss' hp))) ▸ hs't)]

/-- Antisymmetry of `IsFusion` on rainbows. -/
theorem IsFusion.antisymm {S S' : Set (Set (X × X))} (hS : IsRelRainbow S) (hS' : IsRelRainbow S')
    (h₁ : IsFusion S S') (h₂ : IsFusion S' S) : S = S' :=
  Set.Subset.antisymm (isFusion_subset_of_antisymm hS hS' h₁ h₂)
    (isFusion_subset_of_antisymm hS' hS h₂ h₁)

/-- Inclusion of rainbow algebras is equivalent to `IsFusion` on their underlying rainbows. -/
theorem rainbowAlgebra_le_iff_isFusion (F : Type v) [Field F] [Fintype X] [DecidableEq X]
    {S S' : Set (Set (X × X))} (hS : IsRelRainbow S) (hS' : IsRelRainbow S') :
    rainbowAlgebra F hS ≤ rainbowAlgebra F hS' ↔ IsFusion S S' := by
  rw [isFusion_iff_relAt hS hS']; refine ⟨fun hle x₁ y₁ x₂ y₂ heq ↦ ?_, fun href M hM ↦ ?_⟩
  · have hmem : relAdjMatrix F (relAt S x₁ y₁) ∈ rainbowAlgebra F hS' :=
      hle (relAdjMatrix_mem_rainbowAlgebra F hS (hS.relAt_mem x₁ y₁))
    have heval := pairSetoid_span_relAdj F hS' (p := (x₁, y₁)) (q := (x₂, y₂)) heq _
      ((mem_rainbowAlgebra_iff F hS').mp hmem)
    rw [relAdjMatrix_apply_of_mem (hS.mem_relAt x₁ y₁)] at heval
    have h2 : (x₂, y₂) ∈ relAt S x₁ y₁ := by
      by_contra hnot; rw [relAdjMatrix_apply_of_notMem hnot] at heval; exact one_ne_zero heval
    exact hS.relAt_unique (hS.relAt_mem x₁ y₁) h2
  · rw [rainbowAlgebra_def] at hM ⊢
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hM
    rintro _ ⟨s, hs, rfl⟩; classical
    have hfinS' := hS'.finite; let Tfin := hfinS'.toFinset.filter (· ⊆ s)
    have hsum : relAdjMatrix F s = ∑ s' ∈ Tfin, relAdjMatrix F s' := by
      ext x y; rw [Matrix.sum_apply]; by_cases hxy : (x, y) ∈ s
      · have hs'T : relAt S' x y ∈ Tfin := Finset.mem_filter.mpr
          ⟨hfinS'.mem_toFinset.mpr (hS'.relAt_mem x y), fun ⟨u, v⟩ huv ↦ by
            have heq := href u v x y (hS'.relAt_unique (hS'.relAt_mem x y) huv).symm
            rw [← hS.relAt_unique hs hxy] at heq; exact heq ▸ hS.mem_relAt u v⟩
        rw [relAdjMatrix_apply_of_mem hxy, Finset.sum_eq_single (relAt S' x y)]
        · exact (relAdjMatrix_apply_of_mem (hS'.mem_relAt x y)).symm
        · exact fun s' hs' hne ↦ relAdjMatrix_apply_of_notMem fun hm ↦
            hne (hS'.relAt_unique (hfinS'.mem_toFinset.mp (Finset.mem_filter.mp hs').1) hm)
        · exact fun habs ↦ False.elim (habs hs'T)
      · rw [relAdjMatrix_apply_of_notMem hxy]; symm; exact Finset.sum_eq_zero fun s' hs' ↦
          relAdjMatrix_apply_of_notMem fun hm ↦ hxy ((Finset.mem_filter.mp hs').2 hm)
    rw [hsum]; exact Submodule.sum_mem _ fun s' hs' ↦
      Submodule.subset_span ⟨s', hfinS'.mem_toFinset.mp (Finset.mem_filter.mp hs').1, rfl⟩

/-- Order on `RainbowAlgebra X F` coincides with `IsFusion` on `relSet`. -/
theorem RainbowAlgebra.le_iff_isFusion [Fintype X] [DecidableEq X] [Field F]
    {A B : RainbowAlgebra X F} : A ≤ B ↔ IsFusion A.relSet B.relSet := by
  conv_lhs => rw [← rainbowAlgebra_relSet A, ← rainbowAlgebra_relSet B]
  exact rainbowAlgebra_le_iff_isFusion F A.isRelRainbow_relSet B.isRelRainbow_relSet

/-- If `S` is a fusion of `S'`, then `rainbowRank S ≤ rainbowRank S'`. -/
lemma rainbowRank_le_of_isFusion [Finite X] {S S' : Set (Set (X × X))}
    (hS : IsRelRainbow S) (hS' : IsRelRainbow S') (hfus : IsFusion S S') :
    rainbowRank S ≤ rainbowRank S' := by
  cases nonempty_fintype X; classical
  rw [← finrank_rainbowAlgebra ℚ hS, ← finrank_rainbowAlgebra ℚ hS']
  exact Submodule.finrank_mono ((rainbowAlgebra_le_iff_isFusion ℚ hS hS').mpr hfus)

/-- `discreteRelRainbow X` is a rainbow. -/
lemma isRelRainbow_discreteRelRainbow (X : Type u) : IsRelRainbow (discreteRelRainbow X) := by
  refine ⟨?_, fun x y ↦ ⟨{(x, y)}, ⟨Set.mem_range_self _, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩
  · rintro _ ⟨⟨p, rfl⟩, h⟩; exact congr_arg _ (Set.mem_singleton_iff.mp h).symm
  · refine ⟨Set.range fun x : X ↦ ({(x, x)} : Set (X × X)), fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨(x, x), rfl⟩,
      Set.Subset.antisymm ?_ ?_⟩
    · rintro ⟨x, y⟩ ⟨_, ⟨z, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h : (x, y) ∈ ({(z, z)} : Set (X × X)))
      exact mem_fullDiagRel_iff.mpr rfl
    · rintro ⟨x, y⟩ h; obtain rfl : x = y := mem_fullDiagRel_iff.mp h
      exact ⟨{(x, x)}, Set.mem_range_self x, rfl⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩; refine ⟨(y, x), Set.ext fun ⟨u, v⟩ ↦ ?_⟩
    simp only [mem_relTranspose_iff, Set.mem_singleton_iff, Prod.mk.injEq]; tauto

/-- `trivialRelRainbow X` is a rainbow. -/
lemma isRelRainbow_trivialRelRainbow (X : Type u) : IsRelRainbow (trivialRelRainbow X) := by
  refine ⟨fun _ hs ↦ hs.1, fun x y ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      refine ⟨fullDiagRel X, ⟨⟨⟨(x, x), mem_fullDiagRel_iff.mpr rfl⟩, Or.inl rfl⟩,
        mem_fullDiagRel_iff.mpr rfl⟩, ?_⟩
      rintro s ⟨⟨_, rfl | rfl⟩, h⟩
      · rfl
      · exact False.elim (h (mem_fullDiagRel_iff.mpr rfl))
    · refine ⟨(fullDiagRel X)ᶜ, ⟨⟨⟨(x, y), by simp [hxy]⟩, Or.inr rfl⟩, by simp [hxy]⟩, ?_⟩
      rintro s ⟨⟨_, rfl | rfl⟩, h⟩
      · exact False.elim (hxy (mem_fullDiagRel_iff.mp h))
      · rfl
  · by_cases hne : Nonempty X
    · obtain ⟨x⟩ := hne
      exact ⟨{fullDiagRel X}, Set.singleton_subset_iff.mpr
        ⟨⟨(x, x), mem_fullDiagRel_iff.mpr rfl⟩, Or.inl rfl⟩, Set.sUnion_singleton _⟩
    · exact ⟨∅, Set.empty_subset _, Set.Subset.antisymm (by rw [Set.sUnion_empty]; simp)
        fun ⟨x, _⟩ _ ↦ False.elim (hne ⟨x⟩)⟩
  · rcases hs with ⟨hne, rfl | rfl⟩
    · rw [relTranspose_fullDiagRel]; exact ⟨hne, Or.inl rfl⟩
    · have hc : relTranspose (fullDiagRel X)ᶜ = (fullDiagRel X)ᶜ := by ext ⟨x, y⟩; simp [eq_comm]
      rw [hc]; obtain ⟨⟨u, v⟩, huv⟩ := hne
      exact ⟨⟨(v, u), by simp only [Set.mem_compl_iff, mem_fullDiagRel_iff] at huv ⊢; tauto⟩,
        Or.inr rfl⟩

/-- Every rainbow refines the trivial rainbow: `trivialRelRainbow X ⊑ S`. -/
theorem isFusion_trivialRelRainbow {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    IsFusion (trivialRelRainbow X) S := by
  rw [isFusion_iff_forall_subset (isRelRainbow_trivialRelRainbow X) hS]
  intro s hs; obtain ⟨⟨x, y⟩, hxy⟩ := hS.nonempty hs
  rcases hS.diag_subset_or_disjoint hs with hsub | hdisj
  · exact ⟨fullDiagRel X, ⟨⟨(x, y), hsub hxy⟩, Or.inl rfl⟩, hsub⟩
  · exact ⟨(fullDiagRel X)ᶜ, ⟨⟨(x, y), Set.disjoint_left.mp hdisj hxy⟩, Or.inr rfl⟩,
      Set.disjoint_left.mp hdisj⟩

/-- The discrete rainbow refines every rainbow: `S ⊑ discreteRelRainbow X`. -/
theorem isFusion_discreteRelRainbow {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    IsFusion S (discreteRelRainbow X) := by
  rw [isFusion_iff_forall_subset hS (isRelRainbow_discreteRelRainbow X)]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact ⟨relAt S x y, hS.relAt_mem x y, Set.singleton_subset_iff.mpr (hS.mem_relAt x y)⟩

section RainbowAlgebraBounds
variable [Fintype X] [DecidableEq X] [Field F]

namespace RainbowAlgebra

/-- Bottom element of `RainbowAlgebra X F`, given by the trivial rainbow algebra. -/
noncomputable instance instBot : Bot (RainbowAlgebra X F) where
  bot := rainbowAlgebra F (isRelRainbow_trivialRelRainbow X)

end RainbowAlgebra

/-- The bottom rainbow algebra equals $\mathrm{span}_F\{I_X, J_X\}$. -/
lemma bot_eq_span_one_allOnes :
    (⊥ : RainbowAlgebra X F).toSubmodule = Submodule.span F {1, allOnes X F} := by
  change (rainbowAlgebra F (isRelRainbow_trivialRelRainbow X)).toSubmodule = _
  rw [rainbowAlgebra_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨s, ⟨_, rfl | rfl⟩, rfl⟩
    · rw [relAdjMatrix_fullDiagRel]; exact Submodule.subset_span (by simp)
    · rw [show relAdjMatrix F (fullDiagRel X)ᶜ = allOnes X F - 1 from
        Matrix.ext fun x y ↦ by by_cases h : x = y <;> simp [h]]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rintro M (rfl | rfl)
    · by_cases hne : Nonempty X
      · rw [← relAdjMatrix_fullDiagRel (X := X) F]
        exact Submodule.subset_span ⟨fullDiagRel X,
          ⟨⟨(Classical.choice hne, Classical.choice hne), mem_fullDiagRel_iff.mpr rfl⟩, Or.inl rfl⟩,
          rfl⟩
      · rw [show (1 : Matrix X X F) = 0 from Matrix.ext fun x ↦ False.elim (hne ⟨x⟩)]
        exact Submodule.zero_mem _
    · exact (mem_rainbowAlgebra_iff F (isRelRainbow_trivialRelRainbow X)).mp
        (rainbowAlgebra F (isRelRainbow_trivialRelRainbow X)).allOnes_mem

namespace RainbowAlgebra

/-- Bounded-order structure on `RainbowAlgebra X F` with `⊥` trivial and `⊤` discrete. -/
noncomputable instance instBoundedOrder : BoundedOrder (RainbowAlgebra X F) where
  bot_le A M hM := by
    change M ∈ (⊥ : RainbowAlgebra X F).toSubmodule at hM; rw [bot_eq_span_one_allOnes] at hM
    exact (Submodule.span_le.mpr (by
      rintro N (rfl | rfl) <;> [exact A.one_mem; exact A.allOnes_mem])) hM
  le_top _ _ _ := trivial

end RainbowAlgebra

@[simp] lemma rainbowAlgebra_discreteRelRainbow :
    rainbowAlgebra F (isRelRainbow_discreteRelRainbow X) = ⊤ := by
  refine RainbowAlgebra.ext (le_antisymm le_top fun M _ ↦ ?_)
  have hsum : M = ∑ p : X × X, M p.1 p.2 • relAdjMatrix F ({p} : Set (X × X)) := by
    ext x y; rw [Matrix.sum_apply, Finset.sum_eq_single (x, y)]
    · simp
    · intro q _ hq
      simp [relAdjMatrix_apply_of_notMem fun hm ↦ hq (Set.mem_singleton_iff.mp hm).symm]
    · simp
  rw [rainbowAlgebra_def]
  rw [hsum]; exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨{p}, ⟨p, rfl⟩, rfl⟩)

@[simp] lemma rainbowAlgebra_trivialRelRainbow :
    rainbowAlgebra F (isRelRainbow_trivialRelRainbow X) = ⊥ := rfl

end RainbowAlgebraBounds

/-- A combinatorial isomorphism between relation families $S$ on $X$ and $S'$ on $Y$: a bijection
$f : X \simeq Y$ mapping $S$ onto $S'$. -/
@[ext]
structure RelRainbowIso (S : Set (Set (X × X))) (S' : Set (Set (Y × Y))) where
  /-- The underlying bijection between vertex sets. -/
  toEquiv : X ≃ Y
  /-- Compatibility stating that the diagonal image of $S$ equals $S'$. -/
  image_eq' : (fun s ↦ Prod.map toEquiv toEquiv '' s) '' S = S'

namespace RelRainbowIso
variable {S : Set (Set (X × X))} {S' : Set (Set (Y × Y))} {S'' : Set (Set (Z × Z))}

private lemma prodMap_image_inj {A B : Type*} (e : A ≃ B) :
    Function.Injective fun s : Set (A × A) ↦ Prod.map e e '' s := fun s₁ s₂ heq ↦ by
  dsimp only at heq; have hinj := e.injective.prodMap e.injective
  ext p; exact hinj.mem_set_image.symm.trans (heq ▸ hinj.mem_set_image)

/-- `EquivLike` instance on `RelRainbowIso`. -/
instance instEquivLike : EquivLike (RelRainbowIso S S') X Y where
  coe φ := φ.toEquiv; inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv; right_inv φ := φ.toEquiv.right_inv
  coe_injective' _ _ h _ := RelRainbowIso.ext (DFunLike.coe_injective h)

/-- Identity isomorphism of a relation family $S$. -/
def refl (S : Set (Set (X × X))) : RelRainbowIso S S where
  toEquiv := Equiv.refl X; image_eq' := by simp

/-- Inverse isomorphism of a `RelRainbowIso`. -/
def symm (φ : RelRainbowIso S S') : RelRainbowIso S' S where
  toEquiv := φ.toEquiv.symm
  image_eq' := by
    rcases φ with ⟨f, rfl⟩; ext s; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ (show t = s from by rw [← h]; ext ⟨x, y⟩; simp) ▸ ht,
      fun hs ↦ ⟨_, ⟨s, hs, rfl⟩, by ext ⟨x, y⟩; simp⟩⟩

/-- Composition of two `RelRainbowIso`s. -/
def trans (φ : RelRainbowIso S S') (ψ : RelRainbowIso S' S'') : RelRainbowIso S S'' where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  image_eq' := by
    rcases φ with ⟨f, rfl⟩; rcases ψ with ⟨g, rfl⟩; ext u; simp only [Set.mem_image]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, by rw [← h]; ext ⟨a, b⟩; simp⟩,
      fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, by rw [← h]; ext ⟨a, b⟩; simp⟩⟩

/-- Image membership preservation under a `RelRainbowIso`. -/
lemma map_mem_iff (φ : RelRainbowIso S S') {s : Set (X × X)} :
    Prod.map φ.toEquiv φ.toEquiv '' s ∈ S' ↔ s ∈ S := by
  rcases φ with ⟨f, rfl⟩; dsimp only
  exact ⟨fun ⟨t, ht, hts⟩ ↦ prodMap_image_inj f hts ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩

private lemma image_relTranspose {A B : Type*} (f : A ≃ B) (s : Set (A × A)) :
    Prod.map f f '' relTranspose s = relTranspose (Prod.map f f '' s) := by
  ext ⟨y₁, y₂⟩; simp only [mem_relTranspose_iff, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  exact ⟨fun ⟨a, b, h, h1, h2⟩ ↦ ⟨b, a, h, h2, h1⟩, fun ⟨a, b, h, h1, h2⟩ ↦ ⟨b, a, h, h2, h1⟩⟩

private lemma image_fullDiagRel {A B : Type*} (f : A ≃ B) :
    Prod.map f f '' fullDiagRel A = fullDiagRel B := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Prod.exists, Prod.map_apply, mem_fullDiagRel_iff,
    Prod.mk.injEq]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by subst hab; exact ha.symm.trans hb,
    fun h ↦ ⟨f.symm y₁, f.symm y₁, rfl, f.apply_symm_apply y₁, h ▸ f.apply_symm_apply y₁⟩⟩

private lemma relNbhd_image_equiv {A B : Type*} (e : A ≃ B) (t : Set (A × A)) (y : B) :
    relNbhd (Prod.map e e '' t) y = e '' relNbhd t (e.symm y) := by
  ext z; simp only [mem_relNbhd_iff, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, h, h1, h2⟩ ↦ ⟨b, (e.eq_symm_apply.mpr h1) ▸ h, h2⟩,
    fun ⟨b, hb, h2⟩ ↦ ⟨e.symm y, b, hb, e.apply_symm_apply y, h2⟩⟩

private lemma isRelRainbow_of_equiv {A B : Type*} (e : A ≃ B)
    {R₁ : Set (Set (A × A))} {R₂ : Set (Set (B × B))}
    (him : (fun s ↦ Prod.map e e '' s) '' R₁ = R₂) (hR : IsRelRainbow R₁) : IsRelRainbow R₂ := by
  obtain ⟨hne, hpart, ⟨D, hDR, hDU⟩, htr⟩ := hR; rw [← him]; refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact (hne s hs).image _
  · intro y₁ y₂; obtain ⟨s, ⟨hs, hm⟩, hu⟩ := hpart (e.symm y₁) (e.symm y₂)
    refine ⟨Prod.map e e '' s, ⟨⟨s, hs, rfl⟩, ⟨(e.symm y₁, e.symm y₂), hm, by simp⟩⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, ⟨a, b⟩, hab, hmap⟩
    obtain ⟨rfl, rfl⟩ : a = e.symm y₁ ∧ b = e.symm y₂ :=
      ⟨e.eq_symm_apply.mpr (Prod.mk.inj hmap).1, e.eq_symm_apply.mpr (Prod.mk.inj hmap).2⟩
    rw [hu t ⟨ht, hab⟩]
  · refine ⟨(fun s ↦ Prod.map e e '' s) '' D, Set.image_mono hDR, ?_⟩
    ext ⟨y₁, y₂⟩; simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    rw [← image_fullDiagRel e]; simp only [Set.mem_image]
    exact ⟨fun ⟨s, hsD, p, hxs, hxy⟩ ↦ ⟨p, hDU ▸ Set.mem_sUnion.mpr ⟨s, hsD, hxs⟩, hxy⟩,
      fun ⟨p, hxD, hxy⟩ ↦ let ⟨s, hsD, hxs⟩ := Set.mem_sUnion.mp (hDU.symm ▸ hxD)
        ⟨s, hsD, p, hxs, hxy⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; rw [← image_relTranspose]; exact ⟨relTranspose s, htr s hs, rfl⟩

/-- `RelRainbowIso` preserves `IsRelRainbow`. -/
theorem isRelRainbow_iff (φ : RelRainbowIso S S') : IsRelRainbow S ↔ IsRelRainbow S' :=
  ⟨isRelRainbow_of_equiv φ.toEquiv φ.image_eq',
    isRelRainbow_of_equiv φ.symm.toEquiv φ.symm.image_eq'⟩

/-- `RelRainbowIso` preserves `rainbowRank`. -/
lemma rainbowRank_eq (φ : RelRainbowIso S S') : rainbowRank S = rainbowRank S' := by
  rw [rainbowRank_def, rainbowRank_def, ← φ.image_eq']
  exact (Set.ncard_image_of_injective S (prodMap_image_inj φ.toEquiv)).symm

/-- `RelRainbowIso` preserves `IsSymmetricRelRainbow`. -/
lemma isSymmetric_iff (φ : RelRainbowIso S S') :
    IsSymmetricRelRainbow S ↔ IsSymmetricRelRainbow S' := by
  refine ⟨fun h s' hs' ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := φ.image_eq' ▸ hs'; rw [← image_relTranspose, h s hs]
  · refine prodMap_image_inj φ.toEquiv ?_; dsimp only
    rw [image_relTranspose]; exact h _ (φ.map_mem_iff.mpr hs)

/-- `RelRainbowIso` preserves `IsHomogeneousRelRainbow`. -/
lemma isHomogeneous_iff (φ : RelRainbowIso S S') :
    IsHomogeneousRelRainbow S ↔ IsHomogeneousRelRainbow S' := by
  rw [isHomogeneousRelRainbow_iff, isHomogeneousRelRainbow_iff, ← image_fullDiagRel φ.toEquiv]
  exact φ.map_mem_iff.symm

private lemma isRegular_of_equiv {A B : Type*} (e : A ≃ B)
    {R₁ : Set (Set (A × A))} {R₂ : Set (Set (B × B))}
    (him : (fun s ↦ Prod.map e e '' s) '' R₁ = R₂) (hreg : IsRegularRelRainbow R₁) :
    IsRegularRelRainbow R₂ := fun _ hs' ↦ by
  obtain ⟨s, hs, rfl⟩ := him ▸ hs'; obtain ⟨n, hn⟩ := hreg s hs
  exact ⟨n, fun y ↦ by rw [relNbhd_image_equiv, Set.ncard_image_of_injective _ e.injective, hn]⟩

/-- `RelRainbowIso` preserves `IsRegularRelRainbow`. -/
lemma isRegular_iff (φ : RelRainbowIso S S') :
    IsRegularRelRainbow S ↔ IsRegularRelRainbow S' :=
  ⟨isRegular_of_equiv φ.toEquiv φ.image_eq', isRegular_of_equiv φ.symm.toEquiv φ.symm.image_eq'⟩

private lemma isThin_of_equiv {A B : Type*} (e : A ≃ B)
    {R₁ : Set (Set (A × A))} {R₂ : Set (Set (B × B))}
    (him : (fun s ↦ Prod.map e e '' s) '' R₁ = R₂) (hthin : IsThinRelRainbow R₁) :
    IsThinRelRainbow R₂ := fun _ hs' y ↦ by
  obtain ⟨s, hs, rfl⟩ := him ▸ hs'
  refine ⟨(relNbhd_image_equiv e s y).symm ▸ (hthin s hs (e.symm y)).1.image e, ?_⟩
  rw [← image_relTranspose, relNbhd_image_equiv]; exact (hthin s hs (e.symm y)).2.image e

/-- `RelRainbowIso` preserves `IsThinRelRainbow`. -/
lemma isThin_iff (φ : RelRainbowIso S S') :
    IsThinRelRainbow S ↔ IsThinRelRainbow S' :=
  ⟨isThin_of_equiv φ.toEquiv φ.image_eq', isThin_of_equiv φ.symm.toEquiv φ.symm.image_eq'⟩

end RelRainbowIso

section ReindexAndPermConj
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

section MapAndConj
variable [Field F]

/-- Transport of a rainbow algebra along a vertex bijection $f : X \simeq Y$. -/
def RainbowAlgebra.map (f : X ≃ Y) (A : RainbowAlgebra X F) : RainbowAlgebra Y F where
  toSubmodule := A.toSubmodule.map (Matrix.reindexLinearEquiv F F f f).toLinearMap
  one_mem' := ⟨1, A.one_mem, Matrix.reindexLinearEquiv_one F F f⟩
  allOnes_mem' := ⟨allOnes X F, A.allOnes_mem, by ext y₁ y₂; simp [Matrix.reindex_apply]⟩
  transpose_mem' := by rintro _ ⟨M, hM, rfl⟩; exact ⟨Mᵀ, A.transpose_mem hM, rfl⟩
  hadamard_mem' := by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩; exact ⟨Matrix.hadamard M N, A.hadamard_mem hM hN, rfl⟩

@[simp, grind =] lemma RainbowAlgebra.mem_map_iff (f : X ≃ Y) {A : RainbowAlgebra X F}
    {M : Matrix Y Y F} : M ∈ A.map f ↔ Matrix.reindex f.symm f.symm M ∈ A := by
  change M ∈ A.toSubmodule.map (Matrix.reindexLinearEquiv F F f f).toLinearMap ↔ _
  rw [Submodule.mem_map]
  refine ⟨fun ⟨N, hN, hNM⟩ ↦ hNM ▸ by simpa [Matrix.coe_reindexLinearEquiv] using hN,
    fun hM ↦ ⟨Matrix.reindex f.symm f.symm M, hM, by simp [Matrix.coe_reindexLinearEquiv]⟩⟩

@[simp] lemma RainbowAlgebra.map_symm_map (f : X ≃ Y) (A : RainbowAlgebra X F) :
    (A.map f).map f.symm = A := by ext M; simp

private lemma pairSetoid_map_eq (f : X ≃ Y) (A : RainbowAlgebra X F) (x₁ x₂ : X) :
    {q : Y × Y | (A.map f).pairSetoid.r (f x₁, f x₂) q} =
      Prod.map f f '' {q : X × X | A.pairSetoid.r (x₁, x₂) q} := by
  ext ⟨u, v⟩; simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨f.symm u, f.symm v, ?_, f.apply_symm_apply u, f.apply_symm_apply v⟩,
    fun ⟨a, b, hab, ha, hb⟩ ↦ ?_⟩
  · intro N hN; simpa [Matrix.reindex_apply] using
      h (Matrix.reindex f f N) ((A.mem_map_iff f).mpr (by simpa))
  · subst ha hb; intro M hM; simpa [Matrix.reindex_apply] using
      hab (Matrix.reindex f.symm f.symm M) ((A.mem_map_iff f).mp hM)

/-- Transporting a rainbow algebra along `f : X ≃ Y` pushes forward `relSet` by `Prod.map f f`. -/
theorem RainbowAlgebra.relSet_map (f : X ≃ Y) (A : RainbowAlgebra X F) :
    (A.map f).relSet = (fun s ↦ Prod.map f f '' s) '' A.relSet := by
  ext s'; simp only [mem_relSet_iff, Set.mem_image]; constructor
  · rintro ⟨⟨y₁, y₂⟩, rfl⟩
    refine ⟨{q | A.pairSetoid.r (f.symm y₁, f.symm y₂) q}, ⟨(f.symm y₁, f.symm y₂), rfl⟩, ?_⟩
    simpa [f.apply_symm_apply] using (pairSetoid_map_eq f A (f.symm y₁) (f.symm y₂)).symm
  · rintro ⟨s, ⟨⟨x₁, x₂⟩, rfl⟩, rfl⟩; exact ⟨(f x₁, f x₂), pairSetoid_map_eq f A x₁ x₂⟩

/-- Canonical `RelRainbowIso` between `A.relSet` and `(A.map f).relSet`. -/
def RainbowAlgebra.relRainbowIsoMap (f : X ≃ Y) (A : RainbowAlgebra X F) :
    RelRainbowIso A.relSet (A.map f).relSet where
  toEquiv := f; image_eq' := (A.relSet_map f).symm

end MapAndConj

/-- Mapping `rainbowAlgebra F hS` along a combinatorial isomorphism `φ : RelRainbowIso S S'` yields
`rainbowAlgebra F hS'`. -/
theorem map_rainbowAlgebra (F : Type v) [Field F] {S : Set (Set (X × X))}
    {S' : Set (Set (Y × Y))} (hS : IsRelRainbow S) (hS' : IsRelRainbow S')
    (φ : RelRainbowIso S S') : (rainbowAlgebra F hS).map φ.toEquiv = rainbowAlgebra F hS' :=
  (rainbowEquiv Y F).injective (Subtype.ext <| by
    simp only [rainbowEquiv_apply, RainbowAlgebra.relSet_map, relSet_rainbowAlgebra, φ.image_eq'])

section PermConjAndPreservation
variable [Field F]

/-- Permutation conjugation equals matrix reindexing by `σ⁻¹`:
$P_\sigma M P_\sigma^{-1} = \mathrm{reindex}\,\sigma^{-1}\,\sigma^{-1}\,M$. -/
theorem permMatrix_conj_eq_reindex (σ : Equiv.Perm X) (M : Matrix X X F) :
    σ.permMatrix F * M * (σ⁻¹).permMatrix F = Matrix.reindex σ⁻¹ σ⁻¹ M := by
  ext x y; rw [Matrix.mul_apply, Matrix.reindex_apply]
  have h1 : ∀ z : X, (σ.permMatrix F * M) x z = M (σ x) z := fun z ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · exact fun w _ hne ↦ by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne]
    · simp
  simp_rw [h1]; rw [Finset.sum_eq_single (σ y)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  · intro z _ hne
    have hne' : (Equiv.symm σ) z ≠ y := fun h ↦ hne (h ▸ (Equiv.apply_symm_apply σ z).symm)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def,
      hne']
  · simp

/-- Conjugation of a rainbow algebra by a permutation $\sigma \in \mathrm{Sym}(X)$. -/
@[expose] def RainbowAlgebra.conjPerm (σ : Equiv.Perm X) (A : RainbowAlgebra X F) :
    RainbowAlgebra X F := A.map σ⁻¹

lemma RainbowAlgebra.conjPerm_def (σ : Equiv.Perm X) (A : RainbowAlgebra X F) :
    A.conjPerm σ = A.map σ⁻¹ := rfl

@[simp, grind =] lemma RainbowAlgebra.mem_conjPerm_iff (σ : Equiv.Perm X)
    {A : RainbowAlgebra X F} {M : Matrix X X F} :
    M ∈ A.conjPerm σ ↔ (σ⁻¹).permMatrix F * M * σ.permMatrix F ∈ A := by
  have hconj := permMatrix_conj_eq_reindex σ⁻¹ M (F := F); rw [inv_inv] at hconj
  rw [conjPerm_def, mem_map_iff, show (σ⁻¹).symm = σ from Equiv.symm_symm σ, ← hconj]

/-- Conjugating `N ∈ A` by `σ.permMatrix F` lands in `A.conjPerm σ`. -/
lemma RainbowAlgebra.permMatrix_conj_mem (σ : Equiv.Perm X) {A : RainbowAlgebra X F}
    {N : Matrix X X F} (hN : N ∈ A) : σ.permMatrix F * N * (σ⁻¹).permMatrix F ∈ A.conjPerm σ := by
  rw [mem_conjPerm_iff]
  have hmul : (σ⁻¹).permMatrix F * (σ.permMatrix F * N * (σ⁻¹).permMatrix F) * σ.permMatrix F =
      N := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one, one_mul, Matrix.mul_assoc, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one, mul_one]
  rwa [hmul]

/-- Canonical `RelRainbowIso` between `A.relSet` and `(A.conjPerm σ).relSet`. -/
def RainbowAlgebra.relRainbowIsoConjPerm (σ : Equiv.Perm X) (A : RainbowAlgebra X F) :
    RelRainbowIso A.relSet (A.conjPerm σ).relSet := A.relRainbowIsoMap σ⁻¹

private lemma map_isSymmetric_of {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (f : A ≃ B) {R : RainbowAlgebra A F} (h : R.IsSymmetric) :
    (R.map f).IsSymmetric := fun M hM ↦ by
  have ht := h (Matrix.reindex f.symm f.symm M) ((R.mem_map_iff f).mp hM)
  simpa [Matrix.reindex_apply] using congr_arg (Matrix.reindex f f) ht

/-- Transporting a rainbow algebra along `f : X ≃ Y` preserves `IsSymmetric`. -/
lemma RainbowAlgebra.map_isSymmetric (f : X ≃ Y) {A : RainbowAlgebra X F} :
    (A.map f).IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h ↦ (A.map_symm_map f) ▸ map_isSymmetric_of f.symm h, map_isSymmetric_of f⟩

private lemma map_isHomogeneous_of {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (f : A ≃ B) {R : RainbowAlgebra A F} (h : R.IsHomogeneous) :
    (R.map f).IsHomogeneous := by
  rw [RainbowAlgebra.isHomogeneous_iff_exists_diag_eq] at h ⊢
  intro M hM; obtain ⟨c, hc⟩ := h (Matrix.reindex f.symm f.symm M) ((R.mem_map_iff f).mp hM)
  exact ⟨c, fun y ↦ by simpa [Matrix.reindex_apply] using hc (f.symm y)⟩

/-- Transporting a rainbow algebra along `f : X ≃ Y` preserves `IsHomogeneous`. -/
lemma RainbowAlgebra.map_isHomogeneous (f : X ≃ Y) {A : RainbowAlgebra X F} :
    (A.map f).IsHomogeneous ↔ A.IsHomogeneous :=
  ⟨fun h ↦ (A.map_symm_map f) ▸ map_isHomogeneous_of f.symm h, map_isHomogeneous_of f⟩

private lemma map_isRegular_of {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : A ≃ B) {R : RainbowAlgebra A F} (h : R.IsRegular) : (R.map f).IsRegular := by
  by_cases hneB : Nonempty B
  · have : Nonempty B := hneB; have : Nonempty A := ⟨f.symm (Classical.choice hneB)⟩
    rw [RainbowAlgebra.isRegular_iff_const_row_sum] at h ⊢
    intro M hM; obtain ⟨c, hc⟩ := h (Matrix.reindex f.symm f.symm M) ((R.mem_map_iff f).mp hM)
    have hsum : ∀ y : B, ∑ x : A, Matrix.reindex f.symm f.symm M (f.symm y) x =
        ∑ x : B, M y x := fun y ↦ by
      simpa [Matrix.reindex_apply] using Equiv.sum_comp f fun x ↦ M y x
    exact ⟨c, fun y ↦ (hsum y).symm.trans (hc (f.symm y))⟩
  · exact fun M _ ↦ Submodule.mem_span_singleton.mpr ⟨0, Matrix.ext fun y ↦ False.elim (hneB ⟨y⟩)⟩

/-- Transporting a rainbow algebra along `f : X ≃ Y` preserves `IsRegular`. -/
lemma RainbowAlgebra.map_isRegular (f : X ≃ Y) {A : RainbowAlgebra X F} :
    (A.map f).IsRegular ↔ A.IsRegular :=
  ⟨fun h ↦ (A.map_symm_map f) ▸ map_isRegular_of f.symm h, map_isRegular_of f⟩

end PermConjAndPreservation
end ReindexAndPermConj
end FusionsAndIso

/-! ### Section 3: Concrete Non-Degenerate Witnesses -/

section RainbowWitnesses

/-- `discreteRelRainbow X` satisfies `IsDiscreteRelRainbow`. -/
lemma isDiscreteRelRainbow_discreteRelRainbow (X : Type*) :
    IsDiscreteRelRainbow (discreteRelRainbow X) := by rfl

/-- `discreteRelRainbow X` is thin. -/
lemma isThinRelRainbow_discreteRelRainbow (X : Type*) :
    IsThinRelRainbow (discreteRelRainbow X) := by
  rintro _ ⟨⟨_, _⟩, rfl⟩ _
  exact ⟨fun _ ha _ hb ↦ (Prod.mk.inj (ha.trans hb.symm)).2,
    fun _ ha _ hb ↦ (Prod.mk.inj (ha.trans hb.symm)).1⟩

/-- The rank of `discreteRelRainbow X` is `|X| ^ 2`. -/
theorem rainbowRank_discreteRelRainbow (X : Type*) [Fintype X] :
    rainbowRank (discreteRelRainbow X) = Fintype.card X ^ 2 := by
  rw [rainbowRank_def, discreteRelRainbow_def, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h),
    Set.ncard_univ, Nat.card_prod, Fintype.card_eq_nat_card, sq]

/-- On a nontrivial set, `discreteRelRainbow X` is not homogeneous. -/
theorem not_isHomogeneousRelRainbow_discreteRelRainbow (X : Type*) [Nontrivial X] :
    ¬ IsHomogeneousRelRainbow (discreteRelRainbow X) := by
  rintro ⟨⟨_, _⟩, h⟩; obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have h1 : (u, u) ∈ fullDiagRel X := mem_fullDiagRel_iff.mpr rfl
  have h2 : (v, v) ∈ fullDiagRel X := mem_fullDiagRel_iff.mpr rfl
  rw [← h] at h1 h2; exact huv (congr_arg Prod.fst (h1.trans h2.symm))

/-- On a nontrivial set, `discreteRelRainbow X` is not symmetric. -/
theorem not_isSymmetricRelRainbow_discreteRelRainbow (X : Type*) [Nontrivial X] :
    ¬ IsSymmetricRelRainbow (discreteRelRainbow X) := fun h ↦ by
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have hm : (v, u) ∈ ({(u, v)} : Set (X × X)) := by rw [← h {(u, v)} (Set.mem_range_self _)]; rfl
  exact huv (Prod.mk.inj hm).1.symm

/-- On a nontrivial set, `discreteRelRainbow X` is not regular. -/
theorem not_isRegularRelRainbow_discreteRelRainbow (X : Type*) [Nontrivial X] :
    ¬ IsRegularRelRainbow (discreteRelRainbow X) := fun h ↦ by
  obtain ⟨u, v, huv⟩ := exists_pair_ne X; obtain ⟨n, hn⟩ := h {(u, u)} ⟨(u, u), rfl⟩
  have h1 := hn u; have h0 := hn v
  rw [show relNbhd ({(u, u)} : Set (X × X)) u = {u} from by ext z; simp, Set.ncard_singleton] at h1
  rw [show relNbhd ({(u, u)} : Set (X × X)) v = ∅ from by ext z; simp [huv.symm],
    Set.ncard_empty] at h0
  exact one_ne_zero (h1.trans h0.symm)

/-- On a nontrivial set, `trivialRelRainbow X` has rank `2`. -/
theorem rainbowRank_trivialRelRainbow (X : Type*) [Nontrivial X] :
    rainbowRank (trivialRelRainbow X) = 2 := by
  rw [rainbowRank_def, trivialRelRainbow_eq_pair]; refine Set.ncard_pair fun h ↦ ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hm : (x, y) ∈ (fullDiagRel X)ᶜ := by simp [hxy]
  rw [← h] at hm; exact hxy (mem_fullDiagRel_iff.mp hm)

/-- `trivialRelRainbow X` is symmetric. -/
lemma isSymmetricRelRainbow_trivialRelRainbow (X : Type*) :
    IsSymmetricRelRainbow (trivialRelRainbow X) := by
  rintro s ⟨_, rfl | rfl⟩
  · exact relTranspose_fullDiagRel X
  · ext ⟨x, y⟩; simp [eq_comm]

/-- On a nonempty set, `trivialRelRainbow X` is homogeneous. -/
lemma isHomogeneousRelRainbow_trivialRelRainbow (X : Type*) [Nonempty X] :
    IsHomogeneousRelRainbow (trivialRelRainbow X) :=
  ⟨⟨(Classical.arbitrary X, Classical.arbitrary X), mem_fullDiagRel_iff.mpr rfl⟩, Or.inl rfl⟩

/-- On a finite set, `trivialRelRainbow X` is regular. -/
lemma isRegularRelRainbow_trivialRelRainbow (X : Type*) [Finite X] :
    IsRegularRelRainbow (trivialRelRainbow X) := by
  cases nonempty_fintype X; rintro s ⟨_, rfl | rfl⟩
  · exact isRegularRel_fullDiagRel
  · refine ⟨Fintype.card X - 1, fun x ↦ ?_⟩
    rw [show relNbhd (fullDiagRel X)ᶜ x = ({x} : Set X)ᶜ from by ext y; simp [eq_comm],
      Set.ncard_compl, Set.ncard_singleton, Fintype.card_eq_nat_card]

/-- The directed $3$-cycle relation $R_i$ ($i \in \mathrm{Fin}\,3$) on $\mathbb{Z}/3\mathbb{Z}$. -/
@[expose] def directedThreeCycleRel (i : Fin 3) : Set (ZMod 3 × ZMod 3) :=
  {p : ZMod 3 × ZMod 3 | directedThreeCycleClass p.1 p.2 = i}

/-- The rank-$3$ thin non-symmetric regular rainbow on $\mathbb{Z}/3\mathbb{Z}$. -/
@[expose] def directedThreeCycleRainbow : Set (Set (ZMod 3 × ZMod 3)) :=
  Set.range directedThreeCycleRel

/-- `directedThreeCycleRainbow` is a rainbow on `ZMod 3`. -/
lemma isRelRainbow_directedThreeCycleRainbow : IsRelRainbow directedThreeCycleRainbow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨(0, 0), by dsimp only [directedThreeCycleRel]; decide⟩
    · exact ⟨(0, 1), by dsimp only [directedThreeCycleRel]; decide⟩
    · exact ⟨(0, 2), by dsimp only [directedThreeCycleRel]; decide⟩
  · intro x y; refine ⟨directedThreeCycleRel (directedThreeCycleClass x y), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hmem⟩; rw [hmem]
  · refine ⟨{directedThreeCycleRel 0}, Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    rw [Set.sUnion_singleton]; ext ⟨x, y⟩; rw [mem_fullDiagRel_iff]
    change directedThreeCycleClass x y = 0 ↔ x = y; revert x y; decide
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨0, Set.ext fun ⟨x, y⟩ ↦ by
        change directedThreeCycleClass x y = 0 ↔ directedThreeCycleClass y x = 0
        revert x y; decide⟩
    · exact ⟨2, Set.ext fun ⟨x, y⟩ ↦ by
        change directedThreeCycleClass x y = 2 ↔ directedThreeCycleClass y x = 1
        revert x y; decide⟩
    · exact ⟨1, Set.ext fun ⟨x, y⟩ ↦ by
        change directedThreeCycleClass x y = 1 ↔ directedThreeCycleClass y x = 2
        revert x y; decide⟩

/-- `directedThreeCycleRainbow` is thin. -/
theorem isThinRelRainbow_directedThreeCycleRainbow :
    IsThinRelRainbow directedThreeCycleRainbow := by
  rintro _ ⟨i, rfl⟩ x; refine ⟨fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · change directedThreeCycleClass x y₁ = i at hy₁
    change directedThreeCycleClass x y₂ = i at hy₂
    revert x y₁ y₂ i hy₁ hy₂; decide
  · change directedThreeCycleClass y₁ x = i at hy₁
    change directedThreeCycleClass y₂ x = i at hy₂
    revert x y₁ y₂ i hy₁ hy₂; decide

/-- `directedThreeCycleRainbow` is regular. -/
theorem isRegularRelRainbow_directedThreeCycleRainbow :
    IsRegularRelRainbow directedThreeCycleRainbow := by
  rintro _ ⟨i, rfl⟩; refine ⟨1, fun x ↦ ?_⟩
  have h : (Finset.univ.filter fun y : ZMod 3 ↦ directedThreeCycleClass x y = i).card = 1 := by
    revert x i; decide
  rw [← h, ← Set.ncard_coe_finset]; congr 1; ext y; simp [directedThreeCycleRel]

/-- `directedThreeCycleRainbow` is homogeneous. -/
theorem isHomogeneousRelRainbow_directedThreeCycleRainbow :
    IsHomogeneousRelRainbow directedThreeCycleRainbow := by
  refine ⟨0, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
  simp only [directedThreeCycleRel, mem_fullDiagRel_iff]
  change directedThreeCycleClass x y = 0 ↔ x = y; revert x y; decide

/-- `directedThreeCycleRainbow` is not symmetric. -/
theorem not_isSymmetricRelRainbow_directedThreeCycleRainbow :
    ¬ IsSymmetricRelRainbow directedThreeCycleRainbow := fun h ↦ by
  have heq := h (directedThreeCycleRel 1) ⟨1, rfl⟩
  have h01 : (0, 1) ∈ directedThreeCycleRel 1 := by dsimp only [directedThreeCycleRel]; decide
  have h10 : (1, 0) ∈ directedThreeCycleRel 1 := by rw [← heq]; exact h01
  change directedThreeCycleClass 1 0 = 1 at h10; revert h10; decide

/-- `directedThreeCycleRainbow` has rank `3`. -/
theorem rainbowRank_directedThreeCycleRainbow : rainbowRank directedThreeCycleRainbow = 3 := by
  rw [rainbowRank_def, directedThreeCycleRainbow, ← Set.image_univ]
  have hinj : Function.Injective directedThreeCycleRel := fun i j heq ↦ by
    have hp : (0, (i.val : ZMod 3)) ∈ directedThreeCycleRel i := by
      fin_cases i <;> dsimp only [directedThreeCycleRel] <;> decide
    have hpj : (0, (i.val : ZMod 3)) ∈ directedThreeCycleRel j := heq ▸ hp
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; revert hpj; dsimp only [directedThreeCycleRel]; decide)
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

private def finFiveModThreeClass (x y : Fin 5) : Fin 3 :=
  if x = y then 0 else if x.val < 4 ∧ y.val < 4 then 1 else 2

/-- A rank-$3$ non-regular rainbow on `Fin 5` whose `ZMod 3`-rainbow algebra is regular, showing
sharpness of `|X| < ringChar F ∨ ringChar F = 0` in `isRegular_rainbowAlgebra_iff_of_char`. -/
def finFiveModThreeRainbow : Set (Set (Fin 5 × Fin 5)) :=
  Set.range fun i : Fin 3 ↦ {p : Fin 5 × Fin 5 | finFiveModThreeClass p.1 p.2 = i}

/-- `finFiveModThreeRainbow` is a rainbow on `Fin 5`. -/
lemma isRelRainbow_finFiveModThreeRainbow : IsRelRainbow finFiveModThreeRainbow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨(0, 0), by decide⟩
    · exact ⟨(0, 1), by decide⟩
    · exact ⟨(0, 4), by decide⟩
  · intro x y; refine ⟨{p | finFiveModThreeClass p.1 p.2 = finFiveModThreeClass x y},
      ⟨Set.mem_range_self _, rfl⟩, ?_⟩
    rintro _ ⟨⟨_, rfl⟩, hmem⟩; rw [hmem]
  · refine ⟨{{p | finFiveModThreeClass p.1 p.2 = 0}}, Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    rw [Set.sUnion_singleton]; ext ⟨x, y⟩; rw [mem_fullDiagRel_iff]
    change finFiveModThreeClass x y = 0 ↔ x = y; revert x y; decide
  · rintro _ ⟨i, rfl⟩; refine ⟨i, Set.ext fun ⟨x, y⟩ ↦ ?_⟩
    have hsym : ∀ a b : Fin 5, finFiveModThreeClass a b = finFiveModThreeClass b a := by decide
    simp only [mem_relTranspose_iff]; exact Iff.of_eq (congr_arg (· = i) (hsym x y))

/-- The rainbow algebra of `finFiveModThreeRainbow` over `ZMod 3` is regular. -/
theorem isRegular_rainbowAlgebra_finFiveModThree_zmod3 :
    (rainbowAlgebra (ZMod 3) isRelRainbow_finFiveModThreeRainbow).IsRegular := by
  intro M hM; rw [mem_rainbowAlgebra_iff] at hM
  refine Submodule.span_induction ?_ (by rw [Matrix.mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hA hB ↦ by rw [Matrix.mul_add]; exact Submodule.add_mem _ hA hB)
    (fun c _ _ hA ↦ by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hA) hM
  rintro _ ⟨s, ⟨i, rfl⟩, rfl⟩
  have hterm : ∀ z y : Fin 5, relAdjMatrix (ZMod 3) {p | finFiveModThreeClass p.1 p.2 = i} z y =
      if finFiveModThreeClass z y = i then (1 : ZMod 3) else 0 := fun z y ↦ by
    by_cases h : finFiveModThreeClass z y = i <;> simp [h]
  refine Submodule.mem_span_singleton.mpr ⟨(![1, 0, 1] : Fin 3 → ZMod 3) i, Matrix.ext fun x y ↦ ?_⟩
  simp_rw [Matrix.smul_apply, Matrix.mul_apply, allOnes_apply, one_mul, smul_eq_mul, mul_one, hterm]
  fin_cases i <;> revert x y <;> decide

/-- `finFiveModThreeRainbow` fails `IsRegularRelRainbow` because vertex `0` has `3` out-neighbors
in class `1` while vertex `4` has `0`. -/
theorem not_isRegularRelRainbow_finFiveModThreeRainbow :
    ¬ IsRegularRelRainbow finFiveModThreeRainbow := fun h ↦ by
  obtain ⟨n, hn⟩ := h {p | finFiveModThreeClass p.1 p.2 = 1} ⟨1, rfl⟩
  have h0 := hn 0; have h4 := hn 4
  have hnb0 : relNbhd {p | finFiveModThreeClass p.1 p.2 = 1} 0 =
      (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    ext y; fin_cases y <;> simp [finFiveModThreeClass]
  have hnb4 : relNbhd {p | finFiveModThreeClass p.1 p.2 = 1} 4 = ∅ := by
    ext y; fin_cases y <;> simp [finFiveModThreeClass]
  rw [hnb0, Set.ncard_coe_finset, show ({1, 2, 3} : Finset (Fin 5)).card = 3 from by decide] at h0
  rw [hnb4, Set.ncard_empty] at h4; exact absurd (h0.trans h4.symm) (by decide)

/-- Witness showing that regularity of `rainbowAlgebra F hS` does not imply `IsRegularRelRainbow S`
in small positive characteristic (`Fin 5` over `ZMod 3`). -/
theorem exists_isRegular_not_isRegularRelRainbow :
    ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Field F)
      (S : Set (Set (X × X))) (hS : IsRelRainbow S),
      (rainbowAlgebra F hS).IsRegular ∧ ¬ IsRegularRelRainbow S :=
  ⟨Fin 5, ZMod 3, inferInstance, inferInstance, inferInstance,
    finFiveModThreeRainbow, isRelRainbow_finFiveModThreeRainbow,
    isRegular_rainbowAlgebra_finFiveModThree_zmod3,
    not_isRegularRelRainbow_finFiveModThreeRainbow⟩

end RainbowWitnesses

end AssociationScheme
