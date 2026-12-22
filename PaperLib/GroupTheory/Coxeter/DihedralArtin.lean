/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.Coxeter.Graph
public import TauCeti.GroupTheory.Coxeter.Matrix
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Reducibility, Direct/Free Product Splittings, Dihedral Quotients, and 2D Artin Groups

This module develops structural theory for Artin--Tits groups `TauCeti.ArtinGroup M` attached to
arbitrary Coxeter matrices `M : CoxeterMatrix B`:

1. **Matrix restriction, Artin joins, and irreducibility (`CoxeterMatrix.restrict`,
   `CoxeterMatrix.IsArtinJoin`, `CoxeterMatrix.IsArtinReducible`,
   `CoxeterMatrix.IsArtinIrreducible`)**: restricts `M` to subsets `S : Set B`, defines Artin
   reducibility via nontrivial orthogonal joins (`M i j = 2` across `S × Sᶜ`), and links Artin
   irreducibility to preconnectivity (and, when `Nonempty B`, connectivity) of `M.graph`.
2. **Product splittings and degenerate ranks (`TauCeti.ArtinGroup`)**: establishes reindexing
   invariance (`reindexEquiv`), degenerate ranks (`subsingleton_of_isEmpty`, `mulEquivIntOfUnique`),
   direct-product splittings along joins (`mulEquivProdOfEqTwo`, `mulEquivProdOfJoin`), and
   free-product splittings along `0`-separated partitions (`mulEquivCoprodOfZero`).
3. **Dihedral Artin groups (`|B| = 2`)**: for `M : CoxeterMatrix (Fin 2)` with `m := M 0 1`,
   classifies `ArtinGroup M` as `FreeGroup (Fin 2)` (`m = 0`),
   `Multiplicative ℤ × Multiplicative ℤ` (`m = 2`), or a central extension of
   `Multiplicative (ZMod k) ∗ Multiplicative ℤ` (`m = 2 * k`, `1 ≤ k`) or
   `Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1))` (`m = 2 * k + 1`, `1 ≤ k`),
   unified in `TauCeti.ArtinGroup.exists_dihedral_structure` for any `[Fintype B]` with
   `Fintype.card B = 2`.
4. **Two-dimensional Artin groups (`CoxeterMatrix.IsTwoDimensional`)**: defines the
   nonpositive-curvature triangle condition (`mᵢⱼ = ∞` or `1/mᵢⱼ + 1/mⱼₖ + 1/mᵢₖ ≤ 1` for
   distinct `i, j, k`), proves closure under restriction and reindexing and automatic validity when
   `|B| ≤ 2`, and provides concrete nontrivial witnesses (`(3, 3, 3)` is 2D and irreducible;
   type `A₃` is not 2D; `(2, 2, 2)` is reducible; `B₃ = A_{I₂(3)}` has central quotient
   `ZMod 2 ∗ ZMod 3`).

## Main declarations

* `CoxeterMatrix.restrict`, `CoxeterMatrix.IsArtinJoin`, `CoxeterMatrix.IsArtinReducible`,
  `CoxeterMatrix.IsArtinIrreducible`, `CoxeterMatrix.isArtinIrreducible_iff_preconnected`,
  `CoxeterMatrix.isArtinIrreducible_iff_connected`
* `TauCeti.ArtinGroup.reindexEquiv`, `TauCeti.ArtinGroup.subsingleton_of_isEmpty`,
  `TauCeti.ArtinGroup.mulEquivIntOfUnique`, `TauCeti.ArtinGroup.mulEquivProdOfJoin`,
  `TauCeti.ArtinGroup.mulEquivCoprodOfZero`
* `TauCeti.ArtinGroup.dihedralFreeGroupEquiv`, `TauCeti.ArtinGroup.dihedralProdIntEquiv`,
  `TauCeti.ArtinGroup.dihedralEvenCentral_mem_center`,
  `TauCeti.ArtinGroup.dihedralEvenQuotientEquiv`,
  `TauCeti.ArtinGroup.dihedralOddCentral_mem_center`,
  `TauCeti.ArtinGroup.dihedralOddQuotientEquiv`,
  `TauCeti.ArtinGroup.exists_dihedral_structure`
* `CoxeterMatrix.IsTwoDimensional`, `CoxeterMatrix.isTwoDimensional_iff_inv_sum_le_one`,
  `CoxeterMatrix.IsTwoDimensional.restrict`, `CoxeterMatrix.isTwoDimensional_of_card_le_two`
* `CoxeterMatrix.triangleThreeThreeThree`, `CoxeterMatrix.commutingThree`,
  `TauCeti.BraidGroup.braidThreeCentral_mem_center`,
  `TauCeti.BraidGroup.braidThreeQuotientEquiv`

## References

* Joseph MacManus, Lawk Mineh, *Tiling in some nonpositively curved groups*, arXiv:2401.09545
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Monoid.Coprod

namespace CoxeterMatrix

section RestrictAndReducible

variable {B B' : Type*}

/-- Definitional unfolding of the underlying matrix of `CoxeterMatrix.restrict`. -/
theorem restrict_def (M : CoxeterMatrix B) (S : Set B) :
    (M.restrict S).M = M.M.submatrix Subtype.val Subtype.val :=
  Matrix.ext fun i j ↦ M.restrict_apply S i j

/-- A subset `S : Set B` defines a nontrivial Artin join decomposition of `M` when both `S` and
`Sᶜ` are nonempty and every cross entry `M i j` with `i ∈ S` and `j ∈ Sᶜ` equals `2`. -/
@[expose] def IsArtinJoin (M : CoxeterMatrix B) (S : Set B) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2

/-- Definitional equation for `CoxeterMatrix.IsArtinJoin`. -/
theorem isArtinJoin_def (M : CoxeterMatrix B) (S : Set B) :
    M.IsArtinJoin S = (S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) := (rfl)

@[simp, grind =]
theorem isArtinJoin_iff {M : CoxeterMatrix B} {S : Set B} :
    M.IsArtinJoin S ↔ S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2 := Iff.rfl

theorem IsArtinJoin.nonempty {M : CoxeterMatrix B} {S : Set B} (h : M.IsArtinJoin S) :
    S.Nonempty := h.1

theorem IsArtinJoin.nonempty_compl {M : CoxeterMatrix B} {S : Set B} (h : M.IsArtinJoin S) :
    Sᶜ.Nonempty := h.2.1

theorem IsArtinJoin.apply_eq_two {M : CoxeterMatrix B} {S : Set B} (h : M.IsArtinJoin S)
    {i j : B} (hi : i ∈ S) (hj : j ∈ Sᶜ) : M i j = 2 :=
  h.2.2 i hi j hj

/-- Complement symmetry of an Artin join decomposition. -/
theorem IsArtinJoin.compl {M : CoxeterMatrix B} {S : Set B} (h : M.IsArtinJoin S) :
    M.IsArtinJoin Sᶜ :=
  ⟨h.2.1, by simpa using h.1, fun i hi j hj ↦
    M.symmetric i j ▸ h.2.2 j (by simpa using hj) i hi⟩

theorem isArtinJoin_compl_iff {M : CoxeterMatrix B} {S : Set B} :
    M.IsArtinJoin Sᶜ ↔ M.IsArtinJoin S :=
  ⟨fun h ↦ by simpa using h.compl, IsArtinJoin.compl⟩

/-- Transfer of `IsArtinJoin` along `CoxeterMatrix.reindex`. -/
theorem isArtinJoin_reindex_iff (M : CoxeterMatrix B) (e : B ≃ B') (S : Set B') :
    (M.reindex e).IsArtinJoin S ↔ M.IsArtinJoin (e ⁻¹' S) := by
  refine ⟨fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, h2⟩ ↦
      ⟨⟨e.symm y₁, by simpa using hy₁⟩, ⟨e.symm y₂, by simpa using hy₂⟩,
        fun i hi j hj ↦ by
          rw [Set.mem_compl_iff] at hj
          simpa [reindex_apply] using h2 (e i) hi (e j) hj⟩,
    fun ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, h2⟩ ↦
      ⟨⟨e i₀, by simpa⟩, ⟨e j₀, by simpa⟩, fun i hi j hj ↦ by
        rw [reindex_apply]
        exact h2 (e.symm i) (by simpa using hi) (e.symm j) (by simpa using hj)⟩⟩

/-- A Coxeter matrix `M` is Artin reducible if its index type admits a nontrivial Artin join
partition `S` and `Sᶜ` with all cross entries equal to `2`. -/
@[expose] def IsArtinReducible (M : CoxeterMatrix B) : Prop :=
  ∃ S : Set B, M.IsArtinJoin S

/-- Definitional equation for `CoxeterMatrix.IsArtinReducible`. -/
theorem isArtinReducible_def (M : CoxeterMatrix B) :
    M.IsArtinReducible = (∃ S : Set B, M.IsArtinJoin S) := (rfl)

@[simp, grind =]
theorem isArtinReducible_iff {M : CoxeterMatrix B} :
    M.IsArtinReducible ↔ ∃ S : Set B, M.IsArtinJoin S := Iff.rfl

/-- Transfer of `IsArtinReducible` under reindexing. -/
theorem isArtinReducible_reindex_iff (M : CoxeterMatrix B) (e : B ≃ B') :
    (M.reindex e).IsArtinReducible ↔ M.IsArtinReducible := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e ⁻¹' S, (M.isArtinJoin_reindex_iff e S).mp hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨e.symm ⁻¹' S, (M.isArtinJoin_reindex_iff e _).mpr ?_⟩⟩
  simpa [Set.preimage_preimage] using hS

/-- A Coxeter matrix `M` is Artin irreducible if it is not Artin reducible. -/
@[expose] def IsArtinIrreducible (M : CoxeterMatrix B) : Prop :=
  ¬ M.IsArtinReducible

/-- Definitional equation for `CoxeterMatrix.IsArtinIrreducible`. -/
theorem isArtinIrreducible_def (M : CoxeterMatrix B) :
    M.IsArtinIrreducible = ¬ M.IsArtinReducible := (rfl)

@[simp, grind =]
theorem isArtinIrreducible_iff {M : CoxeterMatrix B} :
    M.IsArtinIrreducible ↔ ¬ M.IsArtinReducible := Iff.rfl

/-- Transfer of `IsArtinIrreducible` under reindexing. -/
theorem isArtinIrreducible_reindex_iff (M : CoxeterMatrix B) (e : B ≃ B') :
    (M.reindex e).IsArtinIrreducible ↔ M.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff, isArtinIrreducible_iff, isArtinReducible_reindex_iff]

/-- Subset-splitting characterization of Artin irreducibility: every subset `S` separated from `Sᶜ`
by entries `2` must be `∅` or `Set.univ`. -/
theorem isArtinIrreducible_iff_forall_subset {M : CoxeterMatrix B} :
    M.IsArtinIrreducible ↔
      ∀ S : Set B, (∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) → S = ∅ ∨ S = Set.univ := by
  rw [isArtinIrreducible_iff, isArtinReducible_iff]
  refine ⟨fun h S hS ↦ ?_, fun h ⟨S, hS⟩ ↦ ?_⟩
  · by_contra hne
    exact h ⟨S, Set.ne_empty_iff_nonempty.mp (mt Or.inl hne),
      Set.ne_empty_iff_nonempty.mp fun hc ↦ hne (Or.inr (Set.compl_empty_iff.mp hc)), hS⟩
  · rcases h S hS.2.2 with rfl | rfl
    · exact hS.1.ne_empty rfl
    · exact hS.2.1.ne_empty Set.compl_univ

private lemma graph_walk_mem_of_forall_eq_two {M : CoxeterMatrix B} {S : Set B}
    (hS : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) :
    ∀ {u v : B}, M.graph.Walk u v → u ∈ S → v ∈ S
  | _, _, .nil, hu => hu
  | _, _, .cons hadj p, hu =>
    graph_walk_mem_of_forall_eq_two hS p (by_contra fun hv ↦ (M.graph_adj.mp hadj).2 (hS _ hu _ hv))

/-- A Coxeter matrix is Artin irreducible if and only if its Coxeter graph is preconnected.
This equivalence holds unconditionally, including when `B` is empty or a subsingleton. -/
theorem isArtinIrreducible_iff_preconnected {M : CoxeterMatrix B} :
    M.IsArtinIrreducible ↔ M.graph.Preconnected := by
  rw [isArtinIrreducible_iff_forall_subset]
  refine ⟨fun h u v ↦ ?_, fun h S hS ↦ ?_⟩
  · let S : Set B := {x | M.graph.Reachable u x}
    have hS : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2 := fun i hi j hj ↦ by_contra fun h2 ↦
      hj (hi.trans (SimpleGraph.Adj.reachable (M.graph_adj.mpr ⟨fun heq ↦ hj (heq ▸ hi), h2⟩)))
    rcases h S hS with hemp | huniv
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp u) (SimpleGraph.Reachable.refl u))
    · have hv : v ∈ S := huniv ▸ Set.mem_univ v
      exact hv
  · by_cases hemp : S = ∅
    · exact Or.inl hemp
    · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hemp
      refine Or.inr (Set.eq_univ_of_forall fun v ↦ ?_)
      obtain ⟨p⟩ := h u v
      exact graph_walk_mem_of_forall_eq_two hS p hu

/-- Over a nonempty index type, Artin irreducibility coincides with connectivity of the Coxeter
graph. -/
theorem isArtinIrreducible_iff_connected [Nonempty B] {M : CoxeterMatrix B} :
    M.IsArtinIrreducible ↔ M.graph.Connected := by
  rw [isArtinIrreducible_iff_preconnected, SimpleGraph.connected_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Every Coxeter matrix on a subsingleton index type is Artin irreducible. -/
theorem isArtinIrreducible_of_subsingleton [Subsingleton B] (M : CoxeterMatrix B) :
    M.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff_preconnected]
  intro u v
  rw [Subsingleton.elim u v]

end RestrictAndReducible

section TwoDimensional

variable {B B' : Type*}

/-- A Coxeter matrix `M` is two-dimensional if for every triple of distinct indices `i, j, k`,
either one of the pairwise entries is `0` (representing `∞`) or
`1 / M i j + 1 / M j k + 1 / M i k ≤ 1`, cleared of denominators as
`M j k * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k`. -/
@[expose] def IsTwoDimensional (M : CoxeterMatrix B) : Prop :=
  ∀ i j k : B, i ≠ j → j ≠ k → i ≠ k →
    M i j = 0 ∨ M j k = 0 ∨ M i k = 0 ∨
      M j k * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k

/-- Definitional equation for `CoxeterMatrix.IsTwoDimensional`. -/
theorem isTwoDimensional_def (M : CoxeterMatrix B) :
    M.IsTwoDimensional =
      (∀ i j k : B, i ≠ j → j ≠ k → i ≠ k →
        M i j = 0 ∨ M j k = 0 ∨ M i k = 0 ∨
          M j k * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k) :=
  (rfl)

@[simp, grind =]
theorem isTwoDimensional_iff {M : CoxeterMatrix B} :
    M.IsTwoDimensional ↔
      ∀ i j k : B, i ≠ j → j ≠ k → i ≠ k →
        M i j = 0 ∨ M j k = 0 ∨ M i k = 0 ∨
          M j k * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k :=
  Iff.rfl

private lemma inv_le_half_of_ne_one {n : ℕ} (hn : n ≠ 1) : (n : ℝ)⁻¹ ≤ 1 / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    rw [one_div]
    exact inv_anti₀ zero_lt_two h2

/-- Reciprocal-sum characterization of `IsTwoDimensional`: a Coxeter matrix is two-dimensional if
and only if `(M i j : ℝ)⁻¹ + (M j k : ℝ)⁻¹ + (M i k : ℝ)⁻¹ ≤ 1` for all pairwise distinct
`i, j, k : B` (here `(0 : ℝ)⁻¹ = 0` matches the Coxeter-matrix convention `1 / ∞ = 0`, and
off-diagonal entries satisfy `M x y ≠ 1`, so `0`-entries contribute `0` while finite entries
contribute at most `1 / 2`). -/
theorem isTwoDimensional_iff_inv_sum_le_one {M : CoxeterMatrix B} :
    M.IsTwoDimensional ↔
      ∀ i j k : B, i ≠ j → j ≠ k → i ≠ k →
        (M i j : ℝ)⁻¹ + (M j k : ℝ)⁻¹ + (M i k : ℝ)⁻¹ ≤ 1 := by
  refine ⟨fun h i j k hij hjk hik ↦ ?_, fun h i j k hij hjk hik ↦ ?_⟩
  · by_cases ha0 : M i j = 0
    · have := inv_le_half_of_ne_one (M.off_diagonal j k hjk)
      have := inv_le_half_of_ne_one (M.off_diagonal i k hik)
      simp only [ha0, Nat.cast_zero, inv_zero, zero_add]; linarith
    by_cases hb0 : M j k = 0
    · have := inv_le_half_of_ne_one (M.off_diagonal i j hij)
      have := inv_le_half_of_ne_one (M.off_diagonal i k hik)
      simp only [hb0, Nat.cast_zero, inv_zero, add_zero]; linarith
    by_cases hc0 : M i k = 0
    · have := inv_le_half_of_ne_one (M.off_diagonal i j hij)
      have := inv_le_half_of_ne_one (M.off_diagonal j k hjk)
      simp only [hc0, Nat.cast_zero, inv_zero, add_zero]; linarith
    have hle : M j k * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k := by
      rcases h i j k hij hjk hik with h0 | h0 | h0 | hle
      · exact absurd h0 ha0
      · exact absurd h0 hb0
      · exact absurd h0 hc0
      · exact hle
    have haR : (0 : ℝ) < M i j := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hbR : (0 : ℝ) < M j k := by exact_mod_cast Nat.pos_of_ne_zero hb0
    have hcR : (0 : ℝ) < M i k := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have hleR : (M j k : ℝ) * M i k + M i j * M i k + M i j * M j k ≤ M i j * M j k * M i k := by
      exact_mod_cast hle
    have hprod : (0 : ℝ) < M i j * M j k * M i k := mul_pos (mul_pos haR hbR) hcR
    rw [← mul_le_mul_iff_right₀ hprod]
    have hid : ((M i j : ℝ)⁻¹ + (M j k : ℝ)⁻¹ + (M i k : ℝ)⁻¹) * (M i j * M j k * M i k) =
        M j k * M i k + M i j * M i k + M i j * M j k := by
      field_simp [haR.ne', hbR.ne', hcR.ne']
    linarith [hid, hleR]
  · by_cases ha0 : M i j = 0; · exact Or.inl ha0
    by_cases hb0 : M j k = 0; · exact Or.inr (Or.inl hb0)
    by_cases hc0 : M i k = 0; · exact Or.inr (Or.inr (Or.inl hc0))
    refine Or.inr (Or.inr (Or.inr ?_))
    have haR : (0 : ℝ) < M i j := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hbR : (0 : ℝ) < M j k := by exact_mod_cast Nat.pos_of_ne_zero hb0
    have hcR : (0 : ℝ) < M i k := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have hprod : (0 : ℝ) < M i j * M j k * M i k := mul_pos (mul_pos haR hbR) hcR
    have hmul := mul_le_mul_of_nonneg_right (h i j k hij hjk hik) hprod.le
    have hid : ((M i j : ℝ)⁻¹ + (M j k : ℝ)⁻¹ + (M i k : ℝ)⁻¹) * (M i j * M j k * M i k) =
        M j k * M i k + M i j * M i k + M i j * M j k := by
      field_simp [haR.ne', hbR.ne', hcR.ne']
    rw [hid, one_mul] at hmul
    exact_mod_cast hmul

/-- Two-dimensionality is hereditary under restricting to any subset of generators. -/
theorem IsTwoDimensional.restrict {M : CoxeterMatrix B} (hM : M.IsTwoDimensional) (S : Set B) :
    (M.restrict S).IsTwoDimensional := by
  intro i j k hij hjk hik
  simp only [restrict_apply]
  exact hM i.val j.val k.val (Subtype.coe_ne_coe.mpr hij) (Subtype.coe_ne_coe.mpr hjk)
    (Subtype.coe_ne_coe.mpr hik)

/-- Transfer of `IsTwoDimensional` along `CoxeterMatrix.reindex`. -/
theorem isTwoDimensional_reindex_iff (M : CoxeterMatrix B) (e : B ≃ B') :
    (M.reindex e).IsTwoDimensional ↔ M.IsTwoDimensional := by
  refine ⟨fun h i j k hij hjk hik ↦ ?_, fun h i j k hij hjk hik ↦ ?_⟩
  · simpa [reindex_apply] using h (e i) (e j) (e k) (e.injective.ne hij)
      (e.injective.ne hjk) (e.injective.ne hik)
  · exact h (e.symm i) (e.symm j) (e.symm k) (e.symm.injective.ne hij)
      (e.symm.injective.ne hjk) (e.symm.injective.ne hik)

/-- Every Coxeter matrix on at most two generators is two-dimensional vacuously. -/
theorem isTwoDimensional_of_card_le_two [Fintype B] (hB : Fintype.card B ≤ 2)
    (M : CoxeterMatrix B) : M.IsTwoDimensional := by
  classical
  intro i j k hij hjk hik
  exfalso
  have hle : ({i, j, k} : Finset B).card ≤ 2 := (Finset.card_le_univ _).trans hB
  have h3 : ({i, j, k} : Finset B).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hjk
    · simp [hij, hik]
  omega

/-- Any Coxeter matrix whose off-diagonal entries are all `0` or `≥ 3` (such as extra-large
Artin groups) is two-dimensional. -/
theorem isTwoDimensional_of_forall_eq_zero_or_three_le (M : CoxeterMatrix B)
    (h : ∀ i j : B, i ≠ j → M i j = 0 ∨ 3 ≤ M i j) : M.IsTwoDimensional := by
  rw [isTwoDimensional_iff_inv_sum_le_one]
  intro i j k hij hjk hik
  have le_third : ∀ x y : B, x ≠ y → (M x y : ℝ)⁻¹ ≤ 1 / 3 := fun x y hxy ↦ by
    rcases h x y hxy with h0 | h3
    · simp [h0]
    · have h3R : (3 : ℝ) ≤ M x y := by exact_mod_cast h3
      rw [one_div]; exact inv_anti₀ (by norm_num) h3R
  linarith [le_third i j hij, le_third j k hjk, le_third i k hik]

end TwoDimensional

section Witnesses

/-- The equilateral `(3, 3, 3)` Coxeter matrix on `Fin 3` (affine type `Ã₂`). -/
@[expose] def triangleThreeThreeThree : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else 3
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> simp_all
  diagonal i := by simp
  off_diagonal i j hij := by simp [hij]

/-- Definitional formula for `triangleThreeThreeThree`. -/
theorem triangleThreeThreeThree_def :
    triangleThreeThreeThree.M = Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else 3 := (rfl)

@[simp, grind =]
theorem triangleThreeThreeThree_apply (i j : Fin 3) :
    triangleThreeThreeThree i j = if i = j then 1 else 3 := (rfl)

/-- The `(3, 3, 3)` Coxeter matrix is two-dimensional. -/
theorem triangleThreeThreeThree_isTwoDimensional :
    triangleThreeThreeThree.IsTwoDimensional := by
  intro i j k hij hjk hik
  simp [hij, hjk, hik]

/-- The `(3, 3, 3)` Coxeter matrix is Artin irreducible. -/
theorem triangleThreeThreeThree_isArtinIrreducible :
    triangleThreeThreeThree.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff_forall_subset]
  intro S hS
  by_contra hneither
  obtain ⟨i, hi⟩ := Set.ne_empty_iff_nonempty.mp (mt Or.inl hneither)
  have hSc : Sᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp fun hc ↦
    hneither (Or.inr (Set.compl_empty_iff.mp hc))
  obtain ⟨j, hj⟩ := hSc
  have h2 := hS i hi j hj
  simp [show i ≠ j from fun heq ↦ hj (heq ▸ hi)] at h2

/-- Type `A₃` (a `(2, 3, 3)` triangle) is not two-dimensional. -/
theorem not_isTwoDimensional_A_three : ¬ (CoxeterMatrix.A 3).IsTwoDimensional := by
  intro h
  have htri := h 0 1 2 (by decide) (by decide) (by decide)
  have h01 : CoxeterMatrix.A 3 0 1 = 3 := rfl
  have h12 : CoxeterMatrix.A 3 1 2 = 3 := rfl
  have h02 : CoxeterMatrix.A 3 0 2 = 2 := rfl
  rw [h01, h12, h02] at htri
  omega

/-- The commuting `(2, 2, 2)` Coxeter matrix on `Fin 3`. -/
@[expose] def commutingThree : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> simp_all
  diagonal i := by simp
  off_diagonal i j hij := by simp [hij]

/-- Definitional formula for `commutingThree`. -/
theorem commutingThree_def :
    commutingThree.M = Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else 2 := (rfl)

@[simp, grind =]
theorem commutingThree_apply (i j : Fin 3) :
    commutingThree i j = if i = j then 1 else 2 := (rfl)

/-- The `(2, 2, 2)` Coxeter matrix is Artin reducible (and hence not Artin irreducible). -/
theorem commutingThree_isArtinReducible : commutingThree.IsArtinReducible := by
  refine ⟨{0}, ⟨0, rfl⟩, ⟨1, by decide⟩, fun i hi j hj ↦ ?_⟩
  simp [show i ≠ j from fun heq ↦ hj (heq ▸ hi)]

theorem commutingThree_not_isArtinIrreducible : ¬ commutingThree.IsArtinIrreducible := by
  rw [isArtinIrreducible_iff, not_not]
  exact commutingThree_isArtinReducible

end Witnesses

end CoxeterMatrix

namespace TauCeti.ArtinGroup

section FunctorialityAndRanks

variable {B B' : Type*}

/-- Reindexing a Coxeter matrix along an equivalence `e : B ≃ B'` induces an isomorphism of
Artin--Tits groups. -/
noncomputable def reindexEquiv (M : CoxeterMatrix B) (e : B ≃ B') :
    ArtinGroup M ≃* ArtinGroup (M.reindex e) :=
  let toFun : ArtinGroup M →* ArtinGroup (M.reindex e) :=
    ArtinGroup.lift M ⟨fun i ↦ ArtinGroup.gen (M.reindex e) (e i),
      (ArtinGroup.isLiftable_iff M _).mpr fun i j ↦ by
        have hb := ArtinGroup.prod_map_gen_braidWord (M.reindex e) (e i) (e j)
        simpa only [CoxeterSystem.braidWord, CoxeterMatrix.reindex_apply, e.symm_apply_apply,
          TauCeti.prod_map_alternatingWord] using hb⟩
  let invFun : ArtinGroup (M.reindex e) →* ArtinGroup M :=
    ArtinGroup.lift (M.reindex e) ⟨fun i' ↦ ArtinGroup.gen M (e.symm i'),
      (ArtinGroup.isLiftable_iff (M.reindex e) _).mpr fun i' j' ↦ by
        have hb := ArtinGroup.prod_map_gen_braidWord M (e.symm i') (e.symm j')
        simpa only [CoxeterSystem.braidWord, CoxeterMatrix.reindex_apply,
          TauCeti.prod_map_alternatingWord] using hb⟩
  { toFun := toFun
    invFun := invFun
    left_inv x := by
      suffices h : invFun.comp toFun = MonoidHom.id (ArtinGroup M) from congrArg (· x) h
      apply ArtinGroup.hom_ext
      intro i; simp [toFun, invFun]
    right_inv x := by
      suffices h : toFun.comp invFun =
          MonoidHom.id (ArtinGroup (M.reindex e)) from congrArg (· x) h
      apply ArtinGroup.hom_ext
      intro i'; simp [toFun, invFun]
    map_mul' := map_mul toFun }

@[simp]
theorem reindexEquiv_gen (M : CoxeterMatrix B) (e : B ≃ B') (i : B) :
    reindexEquiv M e (gen M i) = gen (M.reindex e) (e i) :=
  ArtinGroup.lift_apply_gen M _ i

@[simp]
theorem reindexEquiv_symm_gen (M : CoxeterMatrix B) (e : B ≃ B') (i' : B') :
    (reindexEquiv M e).symm (gen (M.reindex e) i') = gen M (e.symm i') :=
  ArtinGroup.lift_apply_gen (M.reindex e) _ i'

/-- An Artin--Tits group on an empty generating set is trivial. -/
theorem subsingleton_of_isEmpty (M : CoxeterMatrix B) [IsEmpty B] :
    Subsingleton (ArtinGroup M) := by
  rw [subsingleton_iff]
  have hone : ∀ g : ArtinGroup M, g = 1 := fun g ↦ by
    induction g using ArtinGroup.gen_induction_on with
    | gen i => exact isEmptyElim i
    | one => rfl
    | mul _ _ hx hy => rw [hx, hy, mul_one]
    | inv _ hx => rw [hx, inv_one]
  intro x y; rw [hone x, hone y]

/-- An Artin--Tits group on a single generator is infinite cyclic (`≃* Multiplicative ℤ`). -/
noncomputable def mulEquivIntOfUnique (M : CoxeterMatrix B) [Unique B] :
    ArtinGroup M ≃* Multiplicative ℤ where
  toFun := ArtinGroup.exponentSum M
  invFun := zpowersHom (ArtinGroup M) (gen M default)
  left_inv x := by
    suffices h : (zpowersHom (ArtinGroup M) (gen M default)).comp (ArtinGroup.exponentSum M) =
        MonoidHom.id (ArtinGroup M) from congrArg (· x) h
    apply ArtinGroup.hom_ext; intro i
    rw [Unique.eq_default i]; simp
  right_inv n := by
    change ArtinGroup.exponentSum M (gen M default ^ Multiplicative.toAdd n) = n
    rw [map_zpow, ArtinGroup.exponentSum_gen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  map_mul' := map_mul _

@[simp]
theorem mulEquivIntOfUnique_gen (M : CoxeterMatrix B) [Unique B] (i : B) :
    mulEquivIntOfUnique M (gen M i) = Multiplicative.ofAdd 1 :=
  ArtinGroup.exponentSum_gen M i

@[simp]
theorem mulEquivIntOfUnique_symm_ofAdd (M : CoxeterMatrix B) [Unique B] (k : ℤ) :
    (mulEquivIntOfUnique M).symm (Multiplicative.ofAdd k) = gen M default ^ k := by
  apply (mulEquivIntOfUnique M).injective
  rw [MulEquiv.apply_symm_apply, map_zpow, mulEquivIntOfUnique_gen, ← ofAdd_zsmul, smul_eq_mul,
    mul_one]

end FunctorialityAndRanks

section Splittings

variable {B : Type*}

private lemma map_alternatingWord_subset {S : Set B} {G : Type*} [Group G]
    (f : B → G) (g : S → G) (hfg : ∀ (k : B) (hk : k ∈ S), f k = g ⟨k, hk⟩) :
    ∀ (n : ℕ) {a b : B} (ha : a ∈ S) (hb : b ∈ S),
      (CoxeterSystem.alternatingWord a b n).map f =
        (CoxeterSystem.alternatingWord ⟨a, ha⟩ ⟨b, hb⟩ n).map g
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, ha, hb => by
    simp only [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.map_append,
      List.map_singleton, map_alternatingWord_subset f g hfg n hb ha, hfg b hb]

private lemma braidWord_map_prod_of_mem {M : CoxeterMatrix B} {S : Set B} {G : Type*} [Group G]
    (ι : ArtinGroup (M.restrict S) →* G) (f : B → G)
    (hfg : ∀ (k : B) (hk : k ∈ S), f k = ι (gen (M.restrict S) ⟨k, hk⟩))
    {i j : B} (hi : i ∈ S) (hj : j ∈ S) :
    ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod := by
  have h1 : (CoxeterSystem.braidWord M i j).map f =
      (CoxeterSystem.braidWord (M.restrict S) ⟨i, hi⟩ ⟨j, hj⟩).map
        (ι ∘ gen (M.restrict S)) := by
    simp only [CoxeterSystem.braidWord, CoxeterMatrix.restrict_apply]
    exact map_alternatingWord_subset f (ι ∘ gen (M.restrict S)) hfg (M i j) hi hj
  have h2 : (CoxeterSystem.braidWord M j i).map f =
      (CoxeterSystem.braidWord (M.restrict S) ⟨j, hj⟩ ⟨i, hi⟩).map
        (ι ∘ gen (M.restrict S)) := by
    simp only [CoxeterSystem.braidWord, CoxeterMatrix.restrict_apply]
    exact map_alternatingWord_subset f (ι ∘ gen (M.restrict S)) hfg (M j i) hj hi
  rw [h1, h2]
  simp only [← List.map_map, ← map_list_prod,
    ArtinGroup.prod_map_gen_braidWord (M.restrict S) ⟨i, hi⟩ ⟨j, hj⟩]

private lemma commute_prod_of_eq_two {M : CoxeterMatrix B} {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2)
    (f : ArtinGroup (M.restrict S) →* ArtinGroup M)
    (g : ArtinGroup (M.restrict Sᶜ) →* ArtinGroup M)
    (hf : ∀ i : S, f (gen (M.restrict S) i) = gen M i.val)
    (hg : ∀ j : ↥Sᶜ, g (gen (M.restrict Sᶜ) j) = gen M j.val)
    (x : ArtinGroup (M.restrict S)) (y : ArtinGroup (M.restrict Sᶜ)) :
    Commute (f x) (g y) := by
  induction x using ArtinGroup.gen_induction_on with
  | gen i =>
    rw [hf i]
    induction y using ArtinGroup.gen_induction_on with
    | gen j => rw [hg j]; exact ArtinGroup.gen_mul_gen_comm M (h i.val i.property j.val j.property)
    | one => simp [Commute.one_right]
    | mul y₁ y₂ hy₁ hy₂ => rw [map_mul]; exact hy₁.mul_right hy₂
    | inv y hy => rw [map_inv]; exact hy.inv_right
  | one => simp [Commute.one_left]
  | mul x₁ x₂ hx₁ hx₂ => rw [map_mul]; exact hx₁.mul_left hx₂
  | inv x hx => rw [map_inv]; exact hx.inv_left

private noncomputable def restrictInclude (M : CoxeterMatrix B) (S : Set B) :
    ArtinGroup (M.restrict S) →* ArtinGroup M :=
  ArtinGroup.lift (M.restrict S) ⟨fun i ↦ gen M i.val,
    (ArtinGroup.isLiftable_iff (M.restrict S) _).mpr fun i j ↦ by
      have hb := ArtinGroup.prod_map_gen_braidWord M i.val j.val
      simpa only [CoxeterSystem.braidWord, CoxeterMatrix.restrict_apply,
        TauCeti.prod_map_alternatingWord] using hb⟩

@[simp]
private lemma restrictInclude_gen (M : CoxeterMatrix B) (S : Set B) (i : S) :
    restrictInclude M S (gen (M.restrict S) i) = gen M i.val :=
  ArtinGroup.lift_apply_gen (M.restrict S) _ i

/-- Direct-product splitting for any partition `(S, Sᶜ)` whose cross Coxeter entries are all `2`. -/
noncomputable def mulEquivProdOfEqTwo (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) :
    ArtinGroup M ≃* ArtinGroup (M.restrict S) × ArtinGroup (M.restrict Sᶜ) := by
  classical
  let f₁ := restrictInclude M S
  let f₂ := restrictInclude M Sᶜ
  let f : B → ArtinGroup (M.restrict S) × ArtinGroup (M.restrict Sᶜ) :=
    fun i ↦ if hi : i ∈ S then (gen (M.restrict S) ⟨i, hi⟩, 1)
      else (1, gen (M.restrict Sᶜ) ⟨i, hi⟩)
  let toFun : ArtinGroup M →* ArtinGroup (M.restrict S) × ArtinGroup (M.restrict Sᶜ) :=
    ArtinGroup.lift M ⟨f, (ArtinGroup.isLiftable_iff M f).mpr fun i j ↦ by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · exact braidWord_map_prod_of_mem (MonoidHom.inl _ _) f (fun k hk ↦ by simp [f, hk]) hi hj
      · have hij : M i j = 2 := h i hi j hj
        have hji : M j i = 2 := M.symmetric i j ▸ hij
        simp only [CoxeterSystem.braidWord, hij, hji, TauCeti.prod_map_alternatingWord_two,
          f, hi, hj, ↓reduceDIte, Prod.mk_mul_mk, mul_one, one_mul]
      · have hji : M j i = 2 := h j hj i hi
        have hij : M i j = 2 := M.symmetric j i ▸ hji
        simp only [CoxeterSystem.braidWord, hij, hji, TauCeti.prod_map_alternatingWord_two,
          f, hi, hj, ↓reduceDIte, Prod.mk_mul_mk, one_mul, mul_one]
      · exact braidWord_map_prod_of_mem (MonoidHom.inr _ _) f
          (fun k hk ↦ by simp [f, show k ∉ S from hk]) hi hj⟩
  let invFun : ArtinGroup (M.restrict S) × ArtinGroup (M.restrict Sᶜ) →* ArtinGroup M :=
    { toFun := fun p ↦ f₁ p.1 * f₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        have hc := commute_prod_of_eq_two h f₁ f₂
          (restrictInclude_gen M S) (restrictInclude_gen M Sᶜ) q.1 p.2
        calc f₁ p.1 * f₁ q.1 * (f₂ p.2 * f₂ q.2)
            = f₁ p.1 * (f₁ q.1 * f₂ p.2) * f₂ q.2 := by group
          _ = f₁ p.1 * (f₂ p.2 * f₁ q.1) * f₂ q.2 := by rw [hc.eq]
          _ = f₁ p.1 * f₂ p.2 * (f₁ q.1 * f₂ q.2) := by group }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        suffices hl : invFun.comp toFun = MonoidHom.id (ArtinGroup M) from congrArg (· x) hl
        apply ArtinGroup.hom_ext
        intro i; by_cases hi : i ∈ S <;> simp [toFun, invFun, f₁, f₂, f, hi]
      right_inv := fun ⟨x, y⟩ ↦ by
        have hx : toFun (f₁ x) = (x, 1) := by
          suffices hcomp : toFun.comp f₁ = MonoidHom.inl _ _ from congrArg (· x) hcomp
          apply ArtinGroup.hom_ext; intro i; simp [toFun, f₁, f]
        have hy : toFun (f₂ y) = (1, y) := by
          suffices hcomp : toFun.comp f₂ = MonoidHom.inr _ _ from congrArg (· y) hcomp
          apply ArtinGroup.hom_ext; intro j
          have hj : j.val ∉ S := j.property; simp [toFun, f₂, f, hj]
        change toFun (f₁ x * f₂ y) = (x, y); rw [map_mul, hx, hy]; simp
      map_mul' := map_mul toFun }

/-- Direct-product splitting of an Artin--Tits group along an Artin join decomposition. -/
noncomputable def mulEquivProdOfJoin (M : CoxeterMatrix B) {S : Set B} (h : M.IsArtinJoin S) :
    ArtinGroup M ≃* ArtinGroup (M.restrict S) × ArtinGroup (M.restrict Sᶜ) :=
  mulEquivProdOfEqTwo M (fun _ hi _ hj ↦ h.apply_eq_two hi hj)

@[simp]
theorem mulEquivProdOfEqTwo_gen_mem (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) {i : B} (hi : i ∈ S) :
    mulEquivProdOfEqTwo M h (gen M i) = (gen (M.restrict S) ⟨i, hi⟩, 1) := by
  classical
  change ArtinGroup.lift M ⟨_, _⟩ (gen M i) = _
  rw [ArtinGroup.lift_apply_gen]; simp [hi]

@[simp]
theorem mulEquivProdOfEqTwo_gen_notMem (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 2) {i : B} (hi : i ∉ S) :
    mulEquivProdOfEqTwo M h (gen M i) = (1, gen (M.restrict Sᶜ) ⟨i, hi⟩) := by
  classical
  change ArtinGroup.lift M ⟨_, _⟩ (gen M i) = _
  rw [ArtinGroup.lift_apply_gen]; simp [hi]

@[simp]
theorem mulEquivProdOfJoin_gen_mem (M : CoxeterMatrix B) {S : Set B} (h : M.IsArtinJoin S)
    {i : B} (hi : i ∈ S) :
    mulEquivProdOfJoin M h (gen M i) = (gen (M.restrict S) ⟨i, hi⟩, 1) :=
  mulEquivProdOfEqTwo_gen_mem M (fun _ hi _ hj ↦ h.apply_eq_two hi hj) hi

@[simp]
theorem mulEquivProdOfJoin_gen_notMem (M : CoxeterMatrix B) {S : Set B} (h : M.IsArtinJoin S)
    {i : B} (hi : i ∉ S) :
    mulEquivProdOfJoin M h (gen M i) = (1, gen (M.restrict Sᶜ) ⟨i, hi⟩) :=
  mulEquivProdOfEqTwo_gen_notMem M (fun _ hi _ hj ↦ h.apply_eq_two hi hj) hi

/-- Free-product splitting of an Artin--Tits group along a partition `(S, Sᶜ)` whose cross
Coxeter entries are all `0` (`∞`). -/
noncomputable def mulEquivCoprodOfZero (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 0) :
    ArtinGroup M ≃* ArtinGroup (M.restrict S) ∗ ArtinGroup (M.restrict Sᶜ) := by
  classical
  let f₁ := restrictInclude M S
  let f₂ := restrictInclude M Sᶜ
  let f : B → ArtinGroup (M.restrict S) ∗ ArtinGroup (M.restrict Sᶜ) :=
    fun i ↦ if hi : i ∈ S then Monoid.Coprod.inl (gen (M.restrict S) ⟨i, hi⟩)
      else Monoid.Coprod.inr (gen (M.restrict Sᶜ) ⟨i, hi⟩)
  let toFun : ArtinGroup M →* ArtinGroup (M.restrict S) ∗ ArtinGroup (M.restrict Sᶜ) :=
    ArtinGroup.lift M ⟨f, (ArtinGroup.isLiftable_iff M f).mpr fun i j ↦ by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · exact braidWord_map_prod_of_mem Monoid.Coprod.inl f (fun k hk ↦ by simp [f, hk]) hi hj
      · simp [CoxeterSystem.braidWord, h i hi j hj, M.symmetric j i,
          CoxeterSystem.alternatingWord]
      · simp [CoxeterSystem.braidWord, M.symmetric i j, h j hj i hi,
          CoxeterSystem.alternatingWord]
      · exact braidWord_map_prod_of_mem Monoid.Coprod.inr f
          (fun k hk ↦ by simp [f, show k ∉ S from hk]) hi hj⟩
  let invFun : ArtinGroup (M.restrict S) ∗ ArtinGroup (M.restrict Sᶜ) →* ArtinGroup M :=
    Monoid.Coprod.lift f₁ f₂
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        suffices hl : invFun.comp toFun = MonoidHom.id (ArtinGroup M) from congrArg (· x) hl
        apply ArtinGroup.hom_ext
        intro i; by_cases hi : i ∈ S <;> simp [toFun, invFun, f₁, f₂, f, hi]
      right_inv := fun x ↦ by
        suffices hr : toFun.comp invFun =
            MonoidHom.id (ArtinGroup (M.restrict S) ∗ ArtinGroup (M.restrict Sᶜ)) from
          congrArg (· x) hr
        apply Monoid.Coprod.hom_ext
        · apply ArtinGroup.hom_ext; intro i; simp [toFun, invFun, f₁, f]
        · apply ArtinGroup.hom_ext; intro j
          have hj : j.val ∉ S := j.property; simp [toFun, invFun, f₂, f, hj]
      map_mul' := map_mul toFun }

@[simp]
theorem mulEquivCoprodOfZero_gen_mem (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 0) {i : B} (hi : i ∈ S) :
    mulEquivCoprodOfZero M h (gen M i) = Monoid.Coprod.inl (gen (M.restrict S) ⟨i, hi⟩) := by
  classical
  change ArtinGroup.lift M ⟨_, _⟩ (gen M i) = _
  rw [ArtinGroup.lift_apply_gen]; simp [hi]

@[simp]
theorem mulEquivCoprodOfZero_gen_notMem (M : CoxeterMatrix B) {S : Set B}
    (h : ∀ i ∈ S, ∀ j ∈ Sᶜ, M i j = 0) {i : B} (hi : i ∉ S) :
    mulEquivCoprodOfZero M h (gen M i) = Monoid.Coprod.inr (gen (M.restrict Sᶜ) ⟨i, hi⟩) := by
  classical
  change ArtinGroup.lift M ⟨_, _⟩ (gen M i) = _
  rw [ArtinGroup.lift_apply_gen]; simp [hi]

end Splittings

section Dihedral

private def intToAdditive {G : Type*} [Group G] (g : G) : ℤ →+ Additive G where
  toFun k := Additive.ofMul (g ^ k)
  map_zero' := by simp
  map_add' a b := by simp [zpow_add]

private def zmodLift {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨intToAdditive g, by
    change Additive.ofMul (g ^ (n : ℤ)) = 0; simp [hg]⟩).toMultiplicative

private lemma zmodLift_ofAdd_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    zmodLift n g hg (Multiplicative.ofAdd 1) = g := by
  change (ZMod.lift n ⟨intToAdditive g, _⟩ (1 : ZMod n)).toMul = g
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
  rw [h1, ZMod.lift_coe]; simp [intToAdditive]

private lemma zmod_hom_ext {G : Type*} [Group G] {n : ℕ}
    {φ ψ : Multiplicative (ZMod n) →* G}
    (h : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) : φ = ψ := by
  apply MonoidHom.ext; intro x
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by
    rw [← ofAdd_zsmul, zsmul_one]; exact congrArg Multiplicative.ofAdd hk.symm
  rw [hx, map_zpow, map_zpow, h]

private lemma int_hom_ext {G : Type*} [Group G]
    {φ ψ : Multiplicative ℤ →* G}
    (h : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) : φ = ψ := by
  apply MonoidHom.ext; intro x
  have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [hx, map_zpow, map_zpow, h]

private lemma isCyclic_multiplicative_zmod (n : ℕ) : IsCyclic (Multiplicative (ZMod n)) :=
  ⟨⟨Multiplicative.ofAdd 1, fun x ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    refine ⟨k, ?_⟩
    change (Multiplicative.ofAdd (1 : ZMod n)) ^ k = x
    rw [← ofAdd_zsmul, zsmul_one]
    exact congrArg Multiplicative.ofAdd hk⟩⟩

private lemma dihedral_lift_of_fin2 {G : Type*} [Group G] (M : CoxeterMatrix (Fin 2))
    (f : Fin 2 → G)
    (h01 : ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 (M 0 1)).map f).prod =
      ((CoxeterSystem.alternatingWord (1 : Fin 2) 0 (M 0 1)).map f).prod) :
    ∀ i j : Fin 2, ((CoxeterSystem.braidWord M i j).map f).prod =
      ((CoxeterSystem.braidWord M j i).map f).prod := by
  intro i j
  match i, j with
  | 0, 0 => rfl
  | 0, 1 => simp only [CoxeterSystem.braidWord, M.symmetric 1 0]; exact h01
  | 1, 0 => simp only [CoxeterSystem.braidWord, M.symmetric 1 0]; exact h01.symm
  | 1, 1 => rfl

private lemma alternating_mul_left_eq {G : Type*} [Group G] (x y : G) (k : ℕ) :
    (x * y) ^ k * x = x * (y * x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (x * y) ^ (k + 1) * x = (x * y) * (x * y) ^ k * x := by rw [pow_succ']
      _ = (x * y) * ((x * y) ^ k * x) := by rw [mul_assoc]
      _ = (x * y) * (x * (y * x) ^ k) := by rw [ih]
      _ = x * ((y * x) * (y * x) ^ k) := by simp only [mul_assoc]
      _ = x * (y * x) ^ (k + 1) := by rw [← pow_succ']

private lemma inv_conj_pow {G : Type*} [Group G] (y x : G) (k : ℕ) :
    (y⁻¹ * x * y) ^ k = y⁻¹ * x ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih]; group

/-- A dihedral Artin group with matrix entry `M 0 1 = 0` is free of rank `2`. -/
noncomputable def dihedralFreeGroupEquiv (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 0) :
    ArtinGroup M ≃* FreeGroup (Fin 2) :=
  let toFun : ArtinGroup M →* FreeGroup (Fin 2) :=
    ArtinGroup.lift M ⟨FreeGroup.of, (ArtinGroup.isLiftable_iff M FreeGroup.of).mpr
      (dihedral_lift_of_fin2 M FreeGroup.of (by simp [h, CoxeterSystem.alternatingWord]))⟩
  let invFun : FreeGroup (Fin 2) →* ArtinGroup M := FreeGroup.lift (ArtinGroup.gen M)
  { toFun := toFun
    invFun := invFun
    left_inv x := by
      suffices hl : invFun.comp toFun = MonoidHom.id (ArtinGroup M) from congrArg (· x) hl
      apply ArtinGroup.hom_ext; intro i; simp [toFun, invFun]
    right_inv x := by
      suffices hr : toFun.comp invFun = MonoidHom.id (FreeGroup (Fin 2)) from congrArg (· x) hr
      apply FreeGroup.ext_hom; intro i; simp [toFun, invFun]
    map_mul' := map_mul toFun }

@[simp]
theorem dihedralFreeGroupEquiv_gen (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 0) (i : Fin 2) :
    dihedralFreeGroupEquiv M h (gen M i) = FreeGroup.of i :=
  ArtinGroup.lift_apply_gen M _ i

@[simp]
theorem dihedralFreeGroupEquiv_symm_of (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 0) (i : Fin 2) :
    (dihedralFreeGroupEquiv M h).symm (FreeGroup.of i) = gen M i :=
  FreeGroup.lift_apply_of

/-- A dihedral Artin group with matrix entry `M 0 1 = 2` is free abelian of rank `2`. -/
noncomputable def dihedralProdIntEquiv (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 2) :
    ArtinGroup M ≃* Multiplicative ℤ × Multiplicative ℤ :=
  let f : Fin 2 → Multiplicative ℤ × Multiplicative ℤ :=
    fun i ↦ if i = 0 then (Multiplicative.ofAdd 1, 1) else (1, Multiplicative.ofAdd 1)
  let toFun : ArtinGroup M →* Multiplicative ℤ × Multiplicative ℤ :=
    ArtinGroup.lift M ⟨f, (ArtinGroup.isLiftable_iff M f).mpr
      (dihedral_lift_of_fin2 M f (by simp [f, h, TauCeti.prod_map_alternatingWord_two]))⟩
  let invFun : Multiplicative ℤ × Multiplicative ℤ →* ArtinGroup M :=
    { toFun := fun p ↦ gen M 0 ^ Multiplicative.toAdd p.1 * gen M 1 ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        have hzp : Commute (gen M 0 ^ Multiplicative.toAdd q.1)
            (gen M 1 ^ Multiplicative.toAdd p.2) :=
          ((show Commute (gen M 0) (gen M 1) from
            ArtinGroup.gen_mul_gen_comm M h).zpow_left _).zpow_right _
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        calc gen M 0 ^ Multiplicative.toAdd p.1 * gen M 0 ^ Multiplicative.toAdd q.1 *
              (gen M 1 ^ Multiplicative.toAdd p.2 * gen M 1 ^ Multiplicative.toAdd q.2)
            = gen M 0 ^ Multiplicative.toAdd p.1 *
                (gen M 0 ^ Multiplicative.toAdd q.1 * gen M 1 ^ Multiplicative.toAdd p.2) *
                gen M 1 ^ Multiplicative.toAdd q.2 := by simp only [mul_assoc]
          _ = gen M 0 ^ Multiplicative.toAdd p.1 *
                (gen M 1 ^ Multiplicative.toAdd p.2 * gen M 0 ^ Multiplicative.toAdd q.1) *
                gen M 1 ^ Multiplicative.toAdd q.2 := by rw [hzp.eq]
          _ = _ := by simp only [mul_assoc] }
  { toFun := toFun
    invFun := invFun
    left_inv x := by
      suffices hl : invFun.comp toFun = MonoidHom.id (ArtinGroup M) from congrArg (· x) hl
      apply ArtinGroup.hom_ext; intro i; fin_cases i <;> simp [toFun, invFun, f]
    right_inv := fun ⟨x, y⟩ ↦ by
      change toFun (gen M 0 ^ Multiplicative.toAdd x * gen M 1 ^ Multiplicative.toAdd y) = (x, y)
      simp only [map_mul, map_zpow, toFun, ArtinGroup.lift_apply_gen]
      ext <;> simp [f]
    map_mul' := map_mul toFun }

@[simp]
theorem dihedralProdIntEquiv_gen_zero (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 2) :
    dihedralProdIntEquiv M h (gen M 0) = (Multiplicative.ofAdd 1, 1) := by
  simp [dihedralProdIntEquiv]

@[simp]
theorem dihedralProdIntEquiv_gen_one (M : CoxeterMatrix (Fin 2)) (h : M 0 1 = 2) :
    dihedralProdIntEquiv M h (gen M 1) = (1, Multiplicative.ofAdd 1) := by
  simp [dihedralProdIntEquiv]

private lemma mem_center_of_commute_fin2 (M : CoxeterMatrix (Fin 2)) {z : ArtinGroup M}
    (h0 : Commute (gen M 0) z) (h1 : Commute (gen M 1) z) :
    z ∈ Subgroup.center (ArtinGroup M) := by
  rw [Subgroup.mem_center_iff]
  intro g
  induction g using ArtinGroup.gen_induction_on with
  | gen i => fin_cases i <;> [exact h0.eq; exact h1.eq]
  | one => simp
  | mul x y hx hy =>
    calc (x * y) * z = x * (y * z) := by rw [mul_assoc]
      _ = x * (z * y) := by rw [hy]
      _ = (x * z) * y := by rw [mul_assoc]
      _ = (z * x) * y := by rw [hx]
      _ = z * (x * y) := by rw [mul_assoc]
  | inv x hx =>
    calc x⁻¹ * z = x⁻¹ * (z * x) * x⁻¹ := by group
      _ = x⁻¹ * (x * z) * x⁻¹ := by rw [hx]
      _ = z * x⁻¹ := by group

/-- In an even dihedral Artin group with `M 0 1 = 2 * k`, the element `(σ₀ σ₁)^k` lies in the
center. -/
theorem dihedralEvenCentral_mem_center (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (h : M 0 1 = 2 * k) :
    (gen M 0 * gen M 1) ^ k ∈ Subgroup.center (ArtinGroup M) := by
  have hb := ArtinGroup.prod_map_gen_braidWord M 0 1
  have h10 : M 1 0 = 2 * k := M.symmetric 1 0 ▸ h
  simp only [CoxeterSystem.braidWord, h, h10, TauCeti.prod_map_alternatingWord,
    even_two_mul, ↓reduceIte, one_mul, Nat.mul_div_right _ zero_lt_two] at hb
  have hcomm0 : Commute (gen M 0) ((gen M 0 * gen M 1) ^ k) :=
    (calc gen M 0 * (gen M 0 * gen M 1) ^ k
        = gen M 0 * (gen M 1 * gen M 0) ^ k := by rw [hb]
      _ = (gen M 0 * gen M 1) ^ k * gen M 0 := (alternating_mul_left_eq _ _ k).symm)
  have hcomm1 : Commute (gen M 1) ((gen M 0 * gen M 1) ^ k) :=
    (calc gen M 1 * (gen M 0 * gen M 1) ^ k
        = (gen M 1 * gen M 0) ^ k * gen M 1 := (alternating_mul_left_eq _ _ k).symm
      _ = (gen M 0 * gen M 1) ^ k * gen M 1 := by rw [← hb])
  exact mem_center_of_commute_fin2 M hcomm0 hcomm1

/-- The cyclic subgroup generated by `(σ₀ σ₁)^k` in an even dihedral Artin group is normal. -/
theorem dihedralEvenCentral_normal (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k) :
    (Subgroup.zpowers ((gen M 0 * gen M 1) ^ k)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (dihedralEvenCentral_mem_center M h))

private lemma ofAdd_one_zmod_pow (n : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl

private noncomputable def dihedralEvenLift (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (hk : 1 ≤ k) (h : M 0 1 = 2 * k) :
    ArtinGroup M →* Multiplicative (ZMod k) ∗ Multiplicative ℤ :=
  have : NeZero k := ⟨by omega⟩
  let Q := Multiplicative (ZMod k) ∗ Multiplicative ℤ
  let x : Q := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod k))
  let y : Q := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))
  have hxk : x ^ k = 1 := by simp [x, ← map_pow, ofAdd_one_zmod_pow k]
  let f : Fin 2 → Q := fun i ↦ if i = 0 then y else y⁻¹ * x
  ArtinGroup.lift M ⟨f, (ArtinGroup.isLiftable_iff M f).mpr (dihedral_lift_of_fin2 M f (by
    simp only [h, TauCeti.prod_map_alternatingWord, even_two_mul, ↓reduceIte, one_mul,
      Nat.mul_div_right _ zero_lt_two]
    have hf01 : f 0 * f 1 = x := by simp [f]
    have hf10 : f 1 * f 0 = y⁻¹ * x * y := by simp [f]
    rw [hf01, hf10, hxk, inv_conj_pow, hxk, mul_one, inv_mul_cancel]))⟩

/-- For an even dihedral Artin group (`M 0 1 = 2 * k`, `1 ≤ k`), the quotient by the central
cyclic subgroup `⟨(σ₀ σ₁)^k⟩` is isomorphic to `Multiplicative (ZMod k) ∗ Multiplicative ℤ`. -/
noncomputable def dihedralEvenQuotientEquiv (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (hk : 1 ≤ k) (h : M 0 1 = 2 * k)
    [(Subgroup.zpowers ((gen M 0 * gen M 1) ^ k)).Normal] :
    ArtinGroup M ⧸ Subgroup.zpowers ((gen M 0 * gen M 1) ^ k) ≃*
      Multiplicative (ZMod k) ∗ Multiplicative ℤ :=
  let Q := Multiplicative (ZMod k) ∗ Multiplicative ℤ
  let Z := Subgroup.zpowers ((gen M 0 * gen M 1) ^ k)
  let φ := dihedralEvenLift M hk h
  have hφ0 : φ (gen M 0) = Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) := by
    simp [φ, dihedralEvenLift]
  have hφ01 : φ (gen M 0 * gen M 1) = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod k)) := by
    simp [φ, dihedralEvenLift]
  have hker : Z ≤ φ.ker := by
    have : NeZero k := ⟨by omega⟩
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, hφ01, ← map_pow,
      ofAdd_one_zmod_pow k, map_one]
  let toFun : ArtinGroup M ⧸ Z →* Q := QuotientGroup.lift Z φ hker
  let mkZ : ArtinGroup M →* ArtinGroup M ⧸ Z := QuotientGroup.mk' Z
  have hmkzk : (mkZ (gen M 0 * gen M 1)) ^ k = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers _
  let ψ₁ : Multiplicative (ZMod k) →* ArtinGroup M ⧸ Z :=
    zmodLift k (mkZ (gen M 0 * gen M 1)) hmkzk
  let ψ₂ : Multiplicative ℤ →* ArtinGroup M ⧸ Z := zpowersHom _ (mkZ (gen M 0))
  let invFun : Q →* ArtinGroup M ⧸ Z := Monoid.Coprod.lift ψ₁ ψ₂
  { toFun := toFun
    invFun := invFun
    left_inv q := by
      suffices hl : (invFun.comp toFun).comp mkZ = mkZ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact congrArg (· g) hl
      apply ArtinGroup.hom_ext; intro i
      have hmk0 : toFun (mkZ (gen M 0)) = Monoid.Coprod.inr (Multiplicative.ofAdd 1) := hφ0
      have hmk1 : toFun (mkZ (gen M 1)) =
          (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
            Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod k)) := by
        change φ (gen M 1) = _; simp [φ, dihedralEvenLift]
      match i with
      | 0 =>
        change invFun (toFun (mkZ (gen M 0))) = mkZ (gen M 0)
        rw [hmk0]; dsimp only [invFun]
        rw [Monoid.Coprod.lift_apply_inr]; dsimp only [ψ₂]
        rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
      | 1 =>
        change invFun (toFun (mkZ (gen M 1))) = mkZ (gen M 1)
        rw [hmk1, map_mul, map_inv]; dsimp only [invFun]
        rw [Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]; dsimp only [ψ₁, ψ₂]
        rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, zmodLift_ofAdd_one, ← map_inv, ← map_mul]
        simp
    right_inv q := by
      suffices hr : toFun.comp invFun = MonoidHom.id Q from congrArg (· q) hr
      apply Monoid.Coprod.hom_ext
      · apply zmod_hom_ext
        change toFun (ψ₁ (Multiplicative.ofAdd 1)) = _
        dsimp only [ψ₁]; rw [zmodLift_ofAdd_one]; exact hφ01
      · apply int_hom_ext
        change toFun (ψ₂ (Multiplicative.ofAdd 1)) = _
        dsimp only [ψ₂]; rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]; exact hφ0
    map_mul' := map_mul toFun }

@[simp]
theorem dihedralEvenQuotientEquiv_mk_gen_zero (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (hk : 1 ≤ k) (h : M 0 1 = 2 * k)
    [(Subgroup.zpowers ((gen M 0 * gen M 1) ^ k)).Normal] :
    dihedralEvenQuotientEquiv M hk h (QuotientGroup.mk (gen M 0)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  change dihedralEvenLift M hk h (gen M 0) = _
  simp [dihedralEvenLift]

theorem dihedralEvenQuotientEquiv_mk_gen_zero_mul_gen_one (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (hk : 1 ≤ k) (h : M 0 1 = 2 * k)
    [(Subgroup.zpowers ((gen M 0 * gen M 1) ^ k)).Normal] :
    dihedralEvenQuotientEquiv M hk h (QuotientGroup.mk (gen M 0 * gen M 1)) =
      Monoid.Coprod.inl (Multiplicative.ofAdd 1) := by
  change dihedralEvenLift M hk h (gen M 0 * gen M 1) = _
  simp [dihedralEvenLift]

/-- In an odd dihedral Artin group with `M 0 1 = 2 * k + 1`, the square of
`u := (σ₀ σ₁)^k σ₀` equals `(σ₀ σ₁)^(2 * k + 1)`. -/
theorem dihedralOddCentral_sq_eq (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k + 1) :
    ((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2 = (gen M 0 * gen M 1) ^ (2 * k + 1) := by
  have hb := ArtinGroup.prod_map_gen_braidWord M 0 1
  have h10 : M 1 0 = 2 * k + 1 := M.symmetric 1 0 ▸ h
  simp only [CoxeterSystem.braidWord, h, h10, TauCeti.prod_map_alternatingWord,
    Nat.not_even_two_mul_add_one, ↓reduceIte, show (2 * k + 1) / 2 = k by omega] at hb
  have hswap : gen M 1 * (gen M 0 * gen M 1) ^ k = (gen M 0 * gen M 1) ^ k * gen M 0 := by
    rw [hb, ← alternating_mul_left_eq]
  rw [pow_two]
  conv_lhs => rhs; rw [← hswap]
  calc ((gen M 0 * gen M 1) ^ k * gen M 0) * (gen M 1 * (gen M 0 * gen M 1) ^ k)
      = (gen M 0 * gen M 1) ^ k * (gen M 0 * gen M 1) * (gen M 0 * gen M 1) ^ k := by
        simp only [mul_assoc]
    _ = (gen M 0 * gen M 1) ^ (k + 1 + k) := by rw [← pow_succ, ← pow_add]
    _ = (gen M 0 * gen M 1) ^ (2 * k + 1) := by congr 1; omega

/-- In an odd dihedral Artin group with `M 0 1 = 2 * k + 1`, the element
`z := ((σ₀ σ₁)^k σ₀)^2` lies in the center. -/
theorem dihedralOddCentral_mem_center (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k + 1) :
    (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2) ∈ Subgroup.center (ArtinGroup M) := by
  set u := (gen M 0 * gen M 1) ^ k * gen M 0
  set v := gen M 0 * gen M 1
  have hcu : Commute u (u ^ 2) := Commute.self_pow u 2
  have hcv : Commute v (u ^ 2) := (dihedralOddCentral_sq_eq M h) ▸ Commute.self_pow v (2 * k + 1)
  have hca : Commute (gen M 0) (u ^ 2) := by
    rw [show gen M 0 = (v ^ k)⁻¹ * u by simp [u, v]]
    exact (hcv.pow_left k).inv_left.mul_left hcu
  have hcb : Commute (gen M 1) (u ^ 2) := by
    rw [show gen M 1 = (gen M 0)⁻¹ * v by simp [v]]
    exact hca.inv_left.mul_left hcv
  exact mem_center_of_commute_fin2 M hca hcb

/-- The cyclic subgroup generated by `((σ₀ σ₁)^k σ₀)^2` in an odd dihedral Artin group is
normal. -/
theorem dihedralOddCentral_normal (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k + 1) :
    (Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (dihedralOddCentral_mem_center M h))

private noncomputable def dihedralOddLift (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (h : M 0 1 = 2 * k + 1) :
    ArtinGroup M →* Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let Q := Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1))
  let u₀ : Q := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
  let v₀ : Q := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod (2 * k + 1)))
  have hu0 : u₀ ^ 2 = 1 := by simp [u₀, ← map_pow, ofAdd_one_zmod_pow 2]
  have hv0 : v₀ ^ (2 * k + 1) = 1 := by simp [v₀, ← map_pow, ofAdd_one_zmod_pow (2 * k + 1)]
  let f : Fin 2 → Q := fun i ↦ if i = 0 then (v₀ ^ k)⁻¹ * u₀ else u₀⁻¹ * v₀ ^ (k + 1)
  have hf01 : f 0 * f 1 = v₀ := by
    simp only [f, ↓reduceIte, Fin.one_eq_zero_iff]
    calc ((v₀ ^ k)⁻¹ * u₀) * (u₀⁻¹ * v₀ ^ (k + 1))
        = (v₀ ^ k)⁻¹ * (u₀ * u₀⁻¹) * v₀ ^ (k + 1) := by group
      _ = (v₀ ^ k)⁻¹ * (v₀ ^ k * v₀) := by rw [mul_inv_cancel, mul_one, pow_succ]
      _ = v₀ := by group
  ArtinGroup.lift M ⟨f, (ArtinGroup.isLiftable_iff M f).mpr (dihedral_lift_of_fin2 M f (by
    simp only [h, TauCeti.prod_map_alternatingWord, Nat.not_even_two_mul_add_one, ↓reduceIte,
      show (2 * k + 1) / 2 = k by omega]
    rw [hf01, ← alternating_mul_left_eq, hf01]
    have hlhs : f 1 * v₀ ^ k = u₀ := by
      have hf1 : f 1 = u₀⁻¹ * v₀ ^ (k + 1) := by simp [f]
      rw [hf1, mul_assoc, ← pow_add, show k + 1 + k = 2 * k + 1 by omega, hv0, mul_one]
      calc u₀⁻¹ = u₀⁻¹ * (u₀ ^ 2) := by rw [hu0, mul_one]
        _ = u₀ := by rw [pow_two]; group
    have hrhs : v₀ ^ k * f 0 = u₀ := by
      have hf0 : f 0 = (v₀ ^ k)⁻¹ * u₀ := by simp [f]
      rw [hf0, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hlhs, hrhs]))⟩

private lemma dihedralOddLift_v (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k + 1) :
    dihedralOddLift M h (gen M 0 * gen M 1) =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod (2 * k + 1))) := by
  let u₀ : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
  let v₀ : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod (2 * k + 1)))
  rw [map_mul]
  have h0 : dihedralOddLift M h (gen M 0) = (v₀ ^ k)⁻¹ * u₀ := by simp [dihedralOddLift, u₀, v₀]
  have h1 : dihedralOddLift M h (gen M 1) = u₀⁻¹ * v₀ ^ (k + 1) := by simp [dihedralOddLift, u₀, v₀]
  rw [h0, h1]
  calc ((v₀ ^ k)⁻¹ * u₀) * (u₀⁻¹ * v₀ ^ (k + 1))
      = (v₀ ^ k)⁻¹ * (u₀ * u₀⁻¹) * v₀ ^ (k + 1) := by group
    _ = (v₀ ^ k)⁻¹ * (v₀ ^ k * v₀) := by rw [mul_inv_cancel, mul_one, pow_succ]
    _ = v₀ := by group

private lemma dihedralOddLift_u (M : CoxeterMatrix (Fin 2)) {k : ℕ} (h : M 0 1 = 2 * k + 1) :
    dihedralOddLift M h ((gen M 0 * gen M 1) ^ k * gen M 0) =
      Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)) := by
  let u₀ : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
  let v₀ : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod (2 * k + 1)))
  rw [map_mul, map_pow, dihedralOddLift_v M h]
  have h0 : dihedralOddLift M h (gen M 0) = (v₀ ^ k)⁻¹ * u₀ := by simp [dihedralOddLift, u₀, v₀]
  rw [h0]
  change (v₀ ^ k) * ((v₀ ^ k)⁻¹ * u₀) = u₀
  group

/-- For an odd dihedral Artin group (`M 0 1 = 2 * k + 1`), the quotient by the central
cyclic subgroup `⟨((σ₀ σ₁)^k σ₀)^2⟩` is isomorphic to
`Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1))`. -/
noncomputable def dihedralOddQuotientEquiv (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (h : M 0 1 = 2 * k + 1)
    [(Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2)).Normal] :
    ArtinGroup M ⧸ Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2) ≃*
      Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1)) :=
  let Q := Multiplicative (ZMod 2) ∗ Multiplicative (ZMod (2 * k + 1))
  let Z := Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2)
  let φ := dihedralOddLift M h
  have hker : Z ≤ φ.ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, dihedralOddLift_u M h, ← map_pow,
      ofAdd_one_zmod_pow 2, map_one]
  let toFun : ArtinGroup M ⧸ Z →* Q := QuotientGroup.lift Z φ hker
  let mkZ : ArtinGroup M →* ArtinGroup M ⧸ Z := QuotientGroup.mk' Z
  have hmkz2 : (mkZ ((gen M 0 * gen M 1) ^ k * gen M 0)) ^ 2 = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers _
  have hmkzv : (mkZ (gen M 0 * gen M 1)) ^ (2 * k + 1) = 1 := by
    rw [← map_pow, ← dihedralOddCentral_sq_eq M h, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers _
  let ψ₁ : Multiplicative (ZMod 2) →* ArtinGroup M ⧸ Z :=
    zmodLift 2 (mkZ ((gen M 0 * gen M 1) ^ k * gen M 0)) hmkz2
  let ψ₂ : Multiplicative (ZMod (2 * k + 1)) →* ArtinGroup M ⧸ Z :=
    zmodLift (2 * k + 1) (mkZ (gen M 0 * gen M 1)) hmkzv
  let invFun : Q →* ArtinGroup M ⧸ Z := Monoid.Coprod.lift ψ₁ ψ₂
  { toFun := toFun
    invFun := invFun
    left_inv q := by
      suffices hl : (invFun.comp toFun).comp mkZ = mkZ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact congrArg (· g) hl
      apply ArtinGroup.hom_ext; intro i
      let F : ArtinGroup M →* ArtinGroup M ⧸ Z := (invFun.comp toFun).comp mkZ
      have h_u : F ((gen M 0 * gen M 1) ^ k * gen M 0) =
          mkZ ((gen M 0 * gen M 1) ^ k * gen M 0) := by
        change invFun (φ ((gen M 0 * gen M 1) ^ k * gen M 0)) = _
        rw [dihedralOddLift_u M h]; dsimp only [invFun]
        rw [Monoid.Coprod.lift_apply_inl]; dsimp only [ψ₁]; rw [zmodLift_ofAdd_one]
      have h_v : F (gen M 0 * gen M 1) = mkZ (gen M 0 * gen M 1) := by
        change invFun (φ (gen M 0 * gen M 1)) = _
        rw [dihedralOddLift_v M h]; dsimp only [invFun]
        rw [Monoid.Coprod.lift_apply_inr]; dsimp only [ψ₂]; rw [zmodLift_ofAdd_one]
      have h_0 : F (gen M 0) = mkZ (gen M 0) := by
        have hrel : gen M 0 =
            ((gen M 0 * gen M 1) ^ k)⁻¹ * ((gen M 0 * gen M 1) ^ k * gen M 0) := by group
        calc F (gen M 0)
            = F (((gen M 0 * gen M 1) ^ k)⁻¹ * ((gen M 0 * gen M 1) ^ k * gen M 0)) :=
              congrArg F hrel
          _ = (F (gen M 0 * gen M 1) ^ k)⁻¹ * F ((gen M 0 * gen M 1) ^ k * gen M 0) := by
              rw [map_mul, map_inv, map_pow]
          _ = (mkZ (gen M 0 * gen M 1) ^ k)⁻¹ * mkZ ((gen M 0 * gen M 1) ^ k * gen M 0) := by
              rw [h_v, h_u]
          _ = mkZ (gen M 0) := by
              rw [← map_pow, ← map_inv, ← map_mul, ← hrel]
      match i with
      | 0 => exact h_0
      | 1 =>
        change F (gen M 1) = mkZ (gen M 1)
        have hrel : gen M 1 = (gen M 0)⁻¹ * (gen M 0 * gen M 1) := by group
        calc F (gen M 1) = F ((gen M 0)⁻¹ * (gen M 0 * gen M 1)) := congrArg F hrel
          _ = (F (gen M 0))⁻¹ * F (gen M 0 * gen M 1) := by rw [map_mul, map_inv]
          _ = (mkZ (gen M 0))⁻¹ * mkZ (gen M 0 * gen M 1) := by rw [h_0, h_v]
          _ = mkZ (gen M 1) := by rw [← map_inv, ← map_mul, ← hrel]
    right_inv q := by
      suffices hr : toFun.comp invFun = MonoidHom.id Q from congrArg (· q) hr
      apply Monoid.Coprod.hom_ext
      · apply zmod_hom_ext
        change toFun (ψ₁ (Multiplicative.ofAdd 1)) = _
        dsimp only [ψ₁]; rw [zmodLift_ofAdd_one]; exact dihedralOddLift_u M h
      · apply zmod_hom_ext
        change toFun (ψ₂ (Multiplicative.ofAdd 1)) = _
        dsimp only [ψ₂]; rw [zmodLift_ofAdd_one]; exact dihedralOddLift_v M h
    map_mul' := map_mul toFun }

theorem dihedralOddQuotientEquiv_mk_u (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (h : M 0 1 = 2 * k + 1)
    [(Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2)).Normal] :
    dihedralOddQuotientEquiv M h
        (QuotientGroup.mk ((gen M 0 * gen M 1) ^ k * gen M 0)) =
      Monoid.Coprod.inl (Multiplicative.ofAdd 1) := by
  change dihedralOddLift M h ((gen M 0 * gen M 1) ^ k * gen M 0) = _
  exact dihedralOddLift_u M h

theorem dihedralOddQuotientEquiv_mk_v (M : CoxeterMatrix (Fin 2)) {k : ℕ}
    (h : M 0 1 = 2 * k + 1)
    [(Subgroup.zpowers (((gen M 0 * gen M 1) ^ k * gen M 0) ^ 2)).Normal] :
    dihedralOddQuotientEquiv M h (QuotientGroup.mk (gen M 0 * gen M 1)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  change dihedralOddLift M h (gen M 0 * gen M 1) = _
  exact dihedralOddLift_v M h

private lemma mem_center_comap_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {Z : Subgroup H} (hZ : Z ≤ Subgroup.center H) :
    Z.comap e.toMonoidHom ≤ Subgroup.center G := by
  intro g hg
  rw [Subgroup.mem_center_iff]; intro x; apply e.injective
  rw [map_mul, map_mul]
  exact (Subgroup.mem_center_iff.mp (hZ hg)) (e x)

private lemma isCyclic_comap_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {Z : Subgroup H} [IsCyclic Z] :
    IsCyclic (Z.comap e.toMonoidHom) := by
  let ψ : Z.comap e.toMonoidHom →* Z :=
    { toFun := fun g ↦ ⟨e g.val, g.property⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e a.val b.val) }
  have hbij : Function.Bijective ψ :=
    ⟨fun _ _ hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)),
     fun ⟨y, hy⟩ ↦ ⟨⟨e.symm y, by simpa using hy⟩, Subtype.ext (e.apply_symm_apply y)⟩⟩
  let eqv := MulEquiv.ofBijective ψ hbij
  exact isCyclic_of_surjective eqv.symm eqv.symm.surjective

private lemma dihedral_quotient_transfer {G H Q : Type*} [Group G] [Group H] [Group Q]
    (eqv : G ≃* H) {Z' : Subgroup H} [Z'.Normal]
    (hZ'_center : Z' ≤ Subgroup.center H) [IsCyclic Z'] (hq' : H ⧸ Z' ≃* Q) :
    ∃ (Z : Subgroup G) (_ : Z.Normal),
      Z ≤ Subgroup.center G ∧ IsCyclic Z ∧ Nonempty (G ⧸ Z ≃* Q) :=
  let Z := Z'.comap eqv.toMonoidHom
  have hZ_center : Z ≤ Subgroup.center G := mem_center_comap_equiv eqv hZ'_center
  have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZ_center
  have hmap : Z.map eqv.toMonoidHom = Z' :=
    Subgroup.map_comap_eq_self_of_surjective eqv.surjective Z'
  ⟨Z, hZ_norm, hZ_center, isCyclic_comap_equiv eqv,
    ⟨(QuotientGroup.congr Z Z' eqv hmap).trans hq'⟩⟩

/-- Structural classification of dihedral Artin groups (`|B| = 2`): every Artin--Tits group on
two generators is either isomorphic to `FreeGroup (Fin 2)` (`m = 0`), isomorphic to
`Multiplicative ℤ × Multiplicative ℤ` (`m = 2`), or a central extension of a free product of
two cyclic groups by a cyclic central subgroup (`m ≥ 3`). -/
theorem exists_dihedral_structure {B : Type*} [Fintype B] (hB : Fintype.card B = 2)
    (M : CoxeterMatrix B) :
    Nonempty (ArtinGroup M ≃* FreeGroup (Fin 2)) ∨
      Nonempty (ArtinGroup M ≃* Multiplicative ℤ × Multiplicative ℤ) ∨
      ∃ (Z : Subgroup (ArtinGroup M)) (_ : Z.Normal),
        Z ≤ Subgroup.center (ArtinGroup M) ∧ IsCyclic Z ∧
          ∃ (A B' : Type) (_ : Group A) (_ : Group B'),
            IsCyclic A ∧ IsCyclic B' ∧ Nonempty (ArtinGroup M ⧸ Z ≃* A ∗ B') := by
  let e : B ≃ Fin 2 := Fintype.equivFinOfCardEq hB
  let M' : CoxeterMatrix (Fin 2) := M.reindex e
  let eqv : ArtinGroup M ≃* ArtinGroup M' := reindexEquiv M e
  have hne1 : M' 0 1 ≠ 1 := M'.off_diagonal 0 1 (by decide)
  rcases eq_or_ne (M' 0 1) 0 with h0 | hne0
  · exact Or.inl ⟨eqv.trans (dihedralFreeGroupEquiv M' h0)⟩
  rcases eq_or_ne (M' 0 1) 2 with h2 | hne2
  · exact Or.inr (Or.inl ⟨eqv.trans (dihedralProdIntEquiv M' h2)⟩)
  refine Or.inr (Or.inr ?_)
  rcases Nat.even_or_odd' (M' 0 1) with ⟨k, hk_eq | hk_eq⟩
  · have hk1 : 1 ≤ k := by omega
    have hZ'_center := Subgroup.zpowers_le.mpr (dihedralEvenCentral_mem_center M' hk_eq)
    have hZ'_norm := dihedralEvenCentral_normal M' hk_eq
    obtain ⟨Z, hZn, hZc, hZcyc, ⟨hq⟩⟩ :=
      dihedral_quotient_transfer eqv hZ'_center (dihedralEvenQuotientEquiv M' hk1 hk_eq)
    exact ⟨Z, hZn, hZc, hZcyc, Multiplicative (ZMod k), Multiplicative ℤ, inferInstance,
      inferInstance, isCyclic_multiplicative_zmod k, inferInstance, ⟨hq⟩⟩
  · have hZ'_center := Subgroup.zpowers_le.mpr (dihedralOddCentral_mem_center M' hk_eq)
    have hZ'_norm := dihedralOddCentral_normal M' hk_eq
    obtain ⟨Z, hZn, hZc, hZcyc, ⟨hq⟩⟩ :=
      dihedral_quotient_transfer eqv hZ'_center (dihedralOddQuotientEquiv M' hk_eq)
    exact ⟨Z, hZn, hZc, hZcyc, Multiplicative (ZMod 2), Multiplicative (ZMod (2 * k + 1)),
      inferInstance, inferInstance, isCyclic_multiplicative_zmod 2,
      isCyclic_multiplicative_zmod (2 * k + 1), ⟨hq⟩⟩

end Dihedral

end TauCeti.ArtinGroup

namespace TauCeti.BraidGroup

/-- The Coxeter matrix of type `A₂` coincides with the dihedral Coxeter matrix `CoxeterMatrix.I 1`
(off-diagonal entry `3`). -/
theorem coxeterMatrixA_two_eq_I_one : CoxeterMatrix.A 2 = CoxeterMatrix.I 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- In the 3-strand braid group `B₃ = A_{I₂(3)}`, the full twist
`(σ₀ σ₁ σ₀)²` lies in the center. -/
theorem braidThreeCentral_mem_center :
    ((sigma (0 : Fin 2) : BraidGroup 3) * (sigma (1 : Fin 2) : BraidGroup 3) *
      (sigma (0 : Fin 2) : BraidGroup 3)) ^ 2 ∈ Subgroup.center (BraidGroup 3) := by
  have h : (CoxeterMatrix.A 2) 0 1 = 2 * 1 + 1 := rfl
  simpa only [sigma_eq_gen, pow_one] using
    TauCeti.ArtinGroup.dihedralOddCentral_mem_center (CoxeterMatrix.A 2) h

/-- The cyclic subgroup generated by the full twist `(σ₀ σ₁ σ₀)²` in `B₃` is normal. -/
@[instance]
theorem braidThreeCentral_normal :
    (Subgroup.zpowers (((sigma (0 : Fin 2) : BraidGroup 3) * (sigma (1 : Fin 2) : BraidGroup 3) *
      (sigma (0 : Fin 2) : BraidGroup 3)) ^ 2)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr braidThreeCentral_mem_center)

/-- The central quotient of `B₃ = A_{I₂(3)}` by `⟨(σ₀ σ₁ σ₀)²⟩` is isomorphic to
`Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 3)`. -/
noncomputable def braidThreeQuotientEquiv :
    BraidGroup 3 ⧸ Subgroup.zpowers (((sigma (0 : Fin 2) : BraidGroup 3) *
      (sigma (1 : Fin 2) : BraidGroup 3) * (sigma (0 : Fin 2) : BraidGroup 3)) ^ 2) ≃*
      Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 3) :=
  let h : (CoxeterMatrix.A 2) 0 1 = 2 * 1 + 1 := rfl
  let hz : Subgroup.zpowers (((sigma (0 : Fin 2) : BraidGroup 3) *
        (sigma (1 : Fin 2) : BraidGroup 3) * (sigma (0 : Fin 2) : BraidGroup 3)) ^ 2) =
      Subgroup.zpowers (((TauCeti.ArtinGroup.gen (CoxeterMatrix.A 2) 0 *
        TauCeti.ArtinGroup.gen (CoxeterMatrix.A 2) 1) ^ 1 *
        TauCeti.ArtinGroup.gen (CoxeterMatrix.A 2) 0) ^ 2) := by
    simp only [sigma_eq_gen, pow_one]
  @MulEquiv.trans _ _ _ _
    (@QuotientGroup.Quotient.group _ _ _
      (TauCeti.ArtinGroup.dihedralOddCentral_normal (CoxeterMatrix.A 2) h)).toMul _
    (@QuotientGroup.quotientMulEquivOfEq (BraidGroup 3) _ _ _ braidThreeCentral_normal
      (TauCeti.ArtinGroup.dihedralOddCentral_normal (CoxeterMatrix.A 2) h) hz)
    (@TauCeti.ArtinGroup.dihedralOddQuotientEquiv (CoxeterMatrix.A 2) 1 h
      (TauCeti.ArtinGroup.dihedralOddCentral_normal (CoxeterMatrix.A 2) h))

end TauCeti.BraidGroup
