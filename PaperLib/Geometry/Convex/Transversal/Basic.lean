module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Convex Transversals, Cylinders, Well-Roundedness, and Line Transversal Conjectures

Foundational definitions and Helly-type hyperplane transversal infrastructure for convex
transversal geometry over real vector spaces, real normed spaces, and `EuclideanSpace ℝ (Fin 3)`:

- **Affine, line, and hyperplane transversals**: rank-`k` affine transversals, line transversals,
  and hyperplane transversals (via codimension-1 affine subspaces and nonzero linear/dual
  functionals), with `_def`/`_iff` APIs, monotonicity, reindexing, and `AffineEquiv` invariance.
- **Convex cylinders and well-rounded sets**: `IsCylinder` (`C + L` with `dim L = 1`, equivalently
  nonzero or unit direction span) and `IsWellRounded` (concentric inner/outer ball sandwiching),
  with scaling, translation, boundedness incompatibility, and concrete `ℝ³` witnesses.
- **Helly hyperplane transversals**: every finite pairwise intersecting family of convex sets in a
  nontrivial real normed space admits a hyperplane transversal via Helly's theorem on `ℝ`.
- **Martínez–Roldán–Rubin conjectures (2020)**: canonical open-conjecture predicates
  `LineTransversalConjecture` and `BipartiteLineTransversalConjecture`, `Fintype` equivalences,
  the bipartite implication, and unconditional base cases for `n ≤ 3` sets.

## Main declarations

- `Convex.IsAffineTransversal`, `Convex.HasAffineTransversal`, `Convex.IsLineTransversal`,
  `Convex.HasLineTransversal`, `Convex.IsHyperplaneTransversal`,
  `Convex.HasHyperplaneTransversal`.
- `Convex.IsCylinder`, `Convex.isCylinder_iff_exists_unit_dir`, `Convex.IsCylinder.nonempty`,
  `Convex.IsCylinder.convex`, `Convex.IsCylinder.affine_image`, `Convex.IsCylinder.add_dir_eq`,
  `Convex.IsCylinder.not_isBounded`, `Convex.unitCylinder3`, `Convex.isCylinder_unitCylinder3`,
  `Convex.not_isCylinder_singleton_zero3`.
- `Convex.IsWellRounded`, `Convex.isWellRounded_of_closedBall_subset`,
  `Convex.isWellRounded_of_ball_subset`, `Convex.IsWellRounded.one_lt`,
  `Convex.IsWellRounded.nonempty`, `Convex.IsWellRounded.isBounded`, `Convex.IsWellRounded.vadd`,
  `Convex.IsWellRounded.smul`, `Convex.isWellRounded_closedBall_zero_one3`,
  `Convex.not_isWellRounded_unitCylinder3`.
- `Convex.exists_hyperplane_inter_nonempty_of_pairwise_nonempty`,
  `Convex.hasHyperplaneTransversal_of_pairwise_nonempty`.
- `Convex.LineTransversalConjecture`, `Convex.lineTransversalConjecture_iff_fintype`,
  `Convex.BipartiteLineTransversalConjecture`,
  `Convex.bipartiteLineTransversalConjecture_iff_fintype`,
  `Convex.lineTransversalConjecture_of_bipartite`, `Convex.hasLineTransversal_of_le_three`,
  `Convex.hasLineTransversal_of_le_two`, `Convex.exists_lineTransversal_card_ge_of_le_two`.

## References

* Imre Barany, *Pairwise intersecting convex sets and cylinders in $\R^3$*, arXiv:2104.02148
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

private lemma affineEquiv_symm_image_family {E E' ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) :
    (fun i ↦ e.symm '' (e '' F i)) = F := by ext i x; simp

private lemma affineSubspace_map_symm {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (L : AffineSubspace ℝ E) :
    (L.map e.toAffineMap).map e.symm.toAffineMap = L := by
  rw [AffineSubspace.map_map]; ext x; simp

private lemma nonempty_of_finrank_direction_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : AffineSubspace ℝ E} (hL : Module.finrank ℝ L.direction = 1) : (L : Set E).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, L.coe_eq_bot_iff] at hemp
  rw [hemp, AffineSubspace.direction_bot, finrank_bot] at hL; omega

/-! ### 1. Affine, line, and hyperplane transversals -/

section Transversal

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine subspace `L` is an affine `k`-transversal to `F` if `L` is nonempty,
`L.direction` is finite-dimensional of `ℝ`-rank `k`, and `L` meets every `F i`. -/
def IsAffineTransversal (k : ℕ) {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) : Prop :=
  (L : Set E).Nonempty ∧ FiniteDimensional ℝ L.direction ∧
    Module.finrank ℝ L.direction = k ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty

theorem isAffineTransversal_def (k : ℕ) {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsAffineTransversal k F L =
      ((L : Set E).Nonempty ∧ FiniteDimensional ℝ L.direction ∧
        Module.finrank ℝ L.direction = k ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty) := rfl

@[simp, grind =] theorem isAffineTransversal_iff {k : ℕ} {ι : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} : IsAffineTransversal k F L ↔
      (L : Set E).Nonempty ∧ FiniteDimensional ℝ L.direction ∧
        Module.finrank ℝ L.direction = k ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty := Iff.rfl

/-- Every affine `k`-transversal is nonempty. -/
theorem IsAffineTransversal.nonempty {k : ℕ} {ι : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} (hL : IsAffineTransversal k F L) :
    (L : Set E).Nonempty := hL.1

/-- The direction of every affine `k`-transversal is finite-dimensional. -/
theorem IsAffineTransversal.finiteDimensional_direction {k : ℕ} {ι : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} (hL : IsAffineTransversal k F L) :
    FiniteDimensional ℝ L.direction := hL.2.1

/-- Enlarging every set in a family preserves an affine `k`-transversal. -/
theorem IsAffineTransversal.mono {k : ℕ} {ι : Type*} {F G : ι → Set E}
    {L : AffineSubspace ℝ E} (hL : IsAffineTransversal k F L) (hFG : ∀ i, F i ⊆ G i) :
    IsAffineTransversal k G L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun i ↦ (hL.2.2.2 i).mono (Set.inter_subset_inter_left _ (hFG i))⟩

/-- Reindexing a family preserves an affine `k`-transversal. -/
theorem IsAffineTransversal.comp {k : ℕ} {ι ι' : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} (g : ι' → ι) (hL : IsAffineTransversal k F L) :
    IsAffineTransversal k (F ∘ g) L :=
  ⟨hL.1, hL.2.1, hL.2.2.1, fun i ↦ hL.2.2.2 (g i)⟩

/-- Affine equivalences map affine `k`-transversals to affine `k`-transversals. -/
theorem IsAffineTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} {ι : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E}
    (e : E ≃ᵃ[ℝ] E') (hL : IsAffineTransversal k F L) :
    IsAffineTransversal k (fun i ↦ e '' F i) (L.map e.toAffineMap) := by
  refine ⟨let ⟨x, hx⟩ := hL.1; ⟨e x, AffineSubspace.mem_map_of_mem e.toAffineMap hx⟩, ?_,
    by
      rw [AffineSubspace.map_direction]
      exact (e.linear.finrank_map_eq L.direction).trans hL.2.2.1,
    fun i ↦ let ⟨x, hxF, hxL⟩ := hL.2.2.2 i
      ⟨e x, ⟨x, hxF, rfl⟩, AffineSubspace.mem_map_of_mem e.toAffineMap hxL⟩⟩
  have := hL.2.1
  rw [AffineSubspace.map_direction]
  exact Module.Finite.equiv (e.linear.submoduleMap L.direction)

/-- Affine equivalences preserve and reflect affine `k`-transversals. -/
theorem isAffineTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsAffineTransversal k (fun i ↦ e '' F i) (L.map e.toAffineMap) ↔
      IsAffineTransversal k F L :=
  ⟨fun h ↦ by
    have hb := h.image_affineEquiv e.symm
    rwa [affineEquiv_symm_image_family, affineSubspace_map_symm] at hb,
    fun h ↦ h.image_affineEquiv e⟩

/-- A family `F` admits an affine `k`-transversal if some affine subspace `L` satisfies
`Convex.IsAffineTransversal k F L`. -/
def HasAffineTransversal (k : ℕ) {ι : Type*} (F : ι → Set E) : Prop :=
  ∃ L : AffineSubspace ℝ E, IsAffineTransversal k F L

theorem hasAffineTransversal_def (k : ℕ) {ι : Type*} (F : ι → Set E) :
    HasAffineTransversal k F = ∃ L : AffineSubspace ℝ E, IsAffineTransversal k F L := rfl

@[simp, grind =] theorem hasAffineTransversal_iff {k : ℕ} {ι : Type*} {F : ι → Set E} :
    HasAffineTransversal k F ↔ ∃ L : AffineSubspace ℝ E,
      (L : Set E).Nonempty ∧ FiniteDimensional ℝ L.direction ∧
        Module.finrank ℝ L.direction = k ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty := Iff.rfl

/-- Enlarging every set in a family preserves existence of an affine `k`-transversal. -/
theorem HasAffineTransversal.mono {k : ℕ} {ι : Type*} {F G : ι → Set E}
    (h : HasAffineTransversal k F) (hFG : ∀ i, F i ⊆ G i) : HasAffineTransversal k G :=
  let ⟨L, hL⟩ := h; ⟨L, hL.mono hFG⟩

/-- Reindexing a family preserves existence of an affine `k`-transversal. -/
theorem HasAffineTransversal.comp {k : ℕ} {ι ι' : Type*} {F : ι → Set E}
    (g : ι' → ι) (h : HasAffineTransversal k F) : HasAffineTransversal k (F ∘ g) :=
  let ⟨L, hL⟩ := h; ⟨L, hL.comp g⟩

/-- Affine equivalences preserve existence of an affine `k`-transversal. -/
theorem HasAffineTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} {ι : Type*} {F : ι → Set E} (e : E ≃ᵃ[ℝ] E') (h : HasAffineTransversal k F) :
    HasAffineTransversal k (fun i ↦ e '' F i) :=
  let ⟨L, hL⟩ := h; ⟨L.map e.toAffineMap, hL.image_affineEquiv e⟩

/-- Affine equivalences preserve and reflect existence of an affine `k`-transversal. -/
theorem hasAffineTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) :
    HasAffineTransversal k (fun i ↦ e '' F i) ↔ HasAffineTransversal k F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hback := h.image_affineEquiv e.symm; rwa [affineEquiv_symm_image_family] at hback

/-- An affine subspace `L` is a line transversal to `F` if it is an affine `1`-transversal. -/
def IsLineTransversal {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) : Prop :=
  IsAffineTransversal 1 F L

theorem isLineTransversal_def {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsLineTransversal F L = IsAffineTransversal 1 F L := rfl

@[simp, grind =] theorem isLineTransversal_iff {ι : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} : IsLineTransversal F L ↔
      Module.finrank ℝ L.direction = 1 ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty :=
  ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨hdim, hhit⟩ ↦
    ⟨nonempty_of_finrank_direction_eq_one hdim, FiniteDimensional.of_finrank_eq_succ hdim,
      hdim, hhit⟩⟩

/-- Every line transversal is nonempty. -/
theorem IsLineTransversal.nonempty {ι : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E}
    (hL : IsLineTransversal F L) : (L : Set E).Nonempty :=
  IsAffineTransversal.nonempty hL

/-- Enlarging every set in a family preserves a line transversal. -/
theorem IsLineTransversal.mono {ι : Type*} {F G : ι → Set E} {L : AffineSubspace ℝ E}
    (hL : IsLineTransversal F L) (hFG : ∀ i, F i ⊆ G i) : IsLineTransversal G L :=
  IsAffineTransversal.mono hL hFG

/-- Reindexing a family preserves a line transversal. -/
theorem IsLineTransversal.comp {ι ι' : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E}
    (g : ι' → ι) (hL : IsLineTransversal F L) : IsLineTransversal (F ∘ g) L :=
  IsAffineTransversal.comp g hL

/-- Affine equivalences map line transversals to line transversals. -/
theorem IsLineTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E} (e : E ≃ᵃ[ℝ] E')
    (hL : IsLineTransversal F L) :
    IsLineTransversal (fun i ↦ e '' F i) (L.map e.toAffineMap) :=
  IsAffineTransversal.image_affineEquiv e hL

/-- Affine equivalences preserve and reflect line transversals. -/
theorem isLineTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsLineTransversal (fun i ↦ e '' F i) (L.map e.toAffineMap) ↔ IsLineTransversal F L :=
  isAffineTransversal_image_affineEquiv_iff e F L

/-- A family `F` admits a line transversal if there exists a line meeting every `F i`. -/
def HasLineTransversal {ι : Type*} (F : ι → Set E) : Prop := HasAffineTransversal 1 F

theorem hasLineTransversal_def {ι : Type*} (F : ι → Set E) :
    HasLineTransversal F = HasAffineTransversal 1 F := rfl

@[simp, grind =] theorem hasLineTransversal_iff {ι : Type*} {F : ι → Set E} :
    HasLineTransversal F ↔ ∃ L : AffineSubspace ℝ E,
      Module.finrank ℝ L.direction = 1 ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty := by
  rw [hasLineTransversal_def, HasAffineTransversal]
  exact exists_congr fun L ↦ isLineTransversal_iff

/-- Enlarging every set in a family preserves existence of a line transversal. -/
theorem HasLineTransversal.mono {ι : Type*} {F G : ι → Set E} (h : HasLineTransversal F)
    (hFG : ∀ i, F i ⊆ G i) : HasLineTransversal G := HasAffineTransversal.mono h hFG

/-- Reindexing a family preserves existence of a line transversal. -/
theorem HasLineTransversal.comp {ι ι' : Type*} {F : ι → Set E} (g : ι' → ι)
    (h : HasLineTransversal F) : HasLineTransversal (F ∘ g) := HasAffineTransversal.comp g h

/-- Affine equivalences preserve existence of a line transversal. -/
theorem HasLineTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} {F : ι → Set E} (e : E ≃ᵃ[ℝ] E') (h : HasLineTransversal F) :
    HasLineTransversal (fun i ↦ e '' F i) := HasAffineTransversal.image_affineEquiv e h

/-- Affine equivalences preserve and reflect existence of a line transversal. -/
theorem hasLineTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) :
    HasLineTransversal (fun i ↦ e '' F i) ↔ HasLineTransversal F :=
  hasAffineTransversal_image_affineEquiv_iff e F

/-- An affine subspace `L` is a hyperplane transversal to `F` if `L` is nonempty,
`Module.finrank ℝ (E ⧸ L.direction) = 1`, and `L` meets every `F i`. -/
def IsHyperplaneTransversal {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) : Prop :=
  (L : Set E).Nonempty ∧ Module.finrank ℝ (E ⧸ L.direction) = 1 ∧
    ∀ i, (F i ∩ (L : Set E)).Nonempty

theorem isHyperplaneTransversal_def {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsHyperplaneTransversal F L = ((L : Set E).Nonempty ∧
      Module.finrank ℝ (E ⧸ L.direction) = 1 ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty) := rfl

@[simp, grind =] theorem isHyperplaneTransversal_iff {ι : Type*} {F : ι → Set E}
    {L : AffineSubspace ℝ E} : IsHyperplaneTransversal F L ↔
      (L : Set E).Nonempty ∧ Module.finrank ℝ (E ⧸ L.direction) = 1 ∧
        ∀ i, (F i ∩ (L : Set E)).Nonempty := Iff.rfl

/-- Every hyperplane transversal is nonempty. -/
theorem IsHyperplaneTransversal.nonempty {ι : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E}
    (hL : IsHyperplaneTransversal F L) : (L : Set E).Nonempty := hL.1

/-- Enlarging every set in a family preserves a hyperplane transversal. -/
theorem IsHyperplaneTransversal.mono {ι : Type*} {F G : ι → Set E} {L : AffineSubspace ℝ E}
    (hL : IsHyperplaneTransversal F L) (hFG : ∀ i, F i ⊆ G i) : IsHyperplaneTransversal G L :=
  ⟨hL.1, hL.2.1, fun i ↦ (hL.2.2 i).mono (Set.inter_subset_inter_left _ (hFG i))⟩

/-- Reindexing a family preserves a hyperplane transversal. -/
theorem IsHyperplaneTransversal.comp {ι ι' : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E}
    (g : ι' → ι) (hL : IsHyperplaneTransversal F L) : IsHyperplaneTransversal (F ∘ g) L :=
  ⟨hL.1, hL.2.1, fun i ↦ hL.2.2 (g i)⟩

/-- Affine equivalences map hyperplane transversals to hyperplane transversals. -/
theorem IsHyperplaneTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} {F : ι → Set E} {L : AffineSubspace ℝ E} (e : E ≃ᵃ[ℝ] E')
    (hL : IsHyperplaneTransversal F L) :
    IsHyperplaneTransversal (fun i ↦ e '' F i) (L.map e.toAffineMap) :=
  ⟨let ⟨x, hx⟩ := hL.1; ⟨e x, AffineSubspace.mem_map_of_mem e.toAffineMap hx⟩,
    by rw [← (Submodule.Quotient.equiv L.direction (L.map e.toAffineMap).direction e.linear
        (by rw [AffineSubspace.map_direction]; rfl)).finrank_eq]; exact hL.2.1,
    fun i ↦ let ⟨x, hxF, hxL⟩ := hL.2.2 i
      ⟨e x, ⟨x, hxF, rfl⟩, AffineSubspace.mem_map_of_mem e.toAffineMap hxL⟩⟩

/-- Affine equivalences preserve and reflect hyperplane transversals. -/
theorem isHyperplaneTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) (L : AffineSubspace ℝ E) :
    IsHyperplaneTransversal (fun i ↦ e '' F i) (L.map e.toAffineMap) ↔
      IsHyperplaneTransversal F L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hback := h.image_affineEquiv e.symm
  rwa [affineEquiv_symm_image_family, affineSubspace_map_symm] at hback

private def hyperplaneAffineSubspace (f : E →ₗ[ℝ] ℝ) (t : ℝ) : AffineSubspace ℝ E where
  carrier := {x | f x = t}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change f (c • (p₁ -ᵥ p₂) +ᵥ p₃) = t
    change f p₁ = t at hp₁; change f p₂ = t at hp₂; change f p₃ = t at hp₃
    simp [vsub_eq_sub, vadd_eq_add, hp₁, hp₂, hp₃]

private lemma exists_apply_ne_zero_of_ne_zero {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∃ v : E, f v ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private lemma hyperplaneAffineSubspace_nonempty {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (t : ℝ) :
    (hyperplaneAffineSubspace f t : Set E).Nonempty := by
  obtain ⟨v, hv⟩ := exists_apply_ne_zero_of_ne_zero hf
  exact ⟨(t / f v) • v, show f ((t / f v) • v) = t by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

private lemma finrank_quotient_hyperplaneAffineSubspace {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) (t : ℝ) :
    Module.finrank ℝ (E ⧸ (hyperplaneAffineSubspace f t).direction) = 1 := by
  obtain ⟨x₀, hx₀⟩ := hyperplaneAffineSubspace_nonempty hf t
  have hker : (hyperplaneAffineSubspace f t).direction = LinearMap.ker f := by
    ext v; rw [LinearMap.mem_ker]; constructor
    · intro hv
      have hx := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
      change f (v +ᵥ x₀) = t at hx; change f x₀ = t at hx₀
      simp only [vadd_eq_add, map_add, hx₀] at hx; linarith
    · intro hv
      have hx : v +ᵥ x₀ ∈ hyperplaneAffineSubspace f t := by
        change f (v +ᵥ x₀) = t; change f x₀ = t at hx₀; simp [vadd_eq_add, hx₀, hv]
      simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hx hx₀
  have hrange : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦ by
    obtain ⟨v, hv⟩ := exists_apply_ne_zero_of_ne_zero hf
    exact ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  rw [(Submodule.quotEquivOfEq _ _ hker).finrank_eq, f.quotKerEquivRange.finrank_eq,
    (LinearEquiv.ofEq _ _ hrange).finrank_eq, Submodule.topEquiv.finrank_eq, Module.finrank_self]

/-- Hyperplane transversals are equivalently cut out by nonzero linear functionals `f x = t`. -/
theorem isHyperplaneTransversal_iff_exists_linearMap {ι : Type*} (F : ι → Set E)
    (L : AffineSubspace ℝ E) : IsHyperplaneTransversal F L ↔
      (∃ (f : E →ₗ[ℝ] ℝ) (t : ℝ), f ≠ 0 ∧ (L : Set E) = {x | f x = t}) ∧
        ∀ i, (F i ∩ (L : Set E)).Nonempty := by
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hcodim, hhit⟩
    have hf_fin : FiniteDimensional ℝ (E ⧸ L.direction) :=
      FiniteDimensional.of_finrank_eq_succ hcodim
    let φ : (E ⧸ L.direction) ≃ₗ[ℝ] ℝ :=
      LinearEquiv.ofFinrankEq (E ⧸ L.direction) ℝ (by rw [hcodim, Module.finrank_self])
    let f : E →ₗ[ℝ] ℝ := φ.toLinearMap.comp L.direction.mkQ
    have hf : f ≠ 0 := fun h0 ↦ by
      obtain ⟨y, hy⟩ := L.direction.mkQ_surjective (φ.symm 1)
      have h0y : f y = 0 := DFunLike.congr_fun h0 y
      simp only [f, LinearMap.comp_apply, hy, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, one_ne_zero] at h0y
    refine ⟨⟨f, f x₀, hf, ?_⟩, hhit⟩
    ext x; change x ∈ L ↔ f x = f x₀; rw [← sub_eq_zero, ← map_sub]
    have hfx : f x - f x₀ = φ (L.direction.mkQ (x - x₀)) := by simp [f]
    rw [map_sub, hfx, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hx₀, fun hx ↦ by
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hx hx₀⟩
  · rintro ⟨⟨f, t, hf, hL⟩, hhit⟩
    have hL_eq : L = hyperplaneAffineSubspace f t :=
      AffineSubspace.ext fun x ↦ by rw [← SetLike.mem_coe, hL]; rfl
    subst hL_eq; exact ⟨hyperplaneAffineSubspace_nonempty hf t,
      finrank_quotient_hyperplaneAffineSubspace hf t, hhit⟩

/-- In a nontrivial finite-dimensional space, a hyperplane transversal is equivalently an affine
`(finrank ℝ E - 1)`-transversal. -/
theorem isHyperplaneTransversal_iff_isAffineTransversal [FiniteDimensional ℝ E] [Nontrivial E]
    {ι : Type*} (F : ι → Set E) (L : AffineSubspace ℝ E) : IsHyperplaneTransversal F L ↔
      IsAffineTransversal (Module.finrank ℝ E - 1) F L := by
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hsum := L.direction.finrank_quotient_add_finrank
  rw [isHyperplaneTransversal_iff, isAffineTransversal_iff]
  exact ⟨fun ⟨hne, hcodim, hhit⟩ ↦ ⟨hne, inferInstance, by omega, hhit⟩,
    fun ⟨hne, _, hdim, hhit⟩ ↦ ⟨hne, by omega, hhit⟩⟩

/-- A family `F` admits a hyperplane transversal if some affine hyperplane meets every `F i`. -/
def HasHyperplaneTransversal {ι : Type*} (F : ι → Set E) : Prop :=
  ∃ L : AffineSubspace ℝ E, IsHyperplaneTransversal F L

theorem hasHyperplaneTransversal_def {ι : Type*} (F : ι → Set E) :
    HasHyperplaneTransversal F = ∃ L : AffineSubspace ℝ E, IsHyperplaneTransversal F L := rfl

@[simp, grind =] theorem hasHyperplaneTransversal_iff {ι : Type*} {F : ι → Set E} :
    HasHyperplaneTransversal F ↔ ∃ L : AffineSubspace ℝ E, (L : Set E).Nonempty ∧
      Module.finrank ℝ (E ⧸ L.direction) = 1 ∧ ∀ i, (F i ∩ (L : Set E)).Nonempty := Iff.rfl

/-- A family admits a hyperplane transversal iff some nonzero linear functional attains a common
value on every set in the family. -/
theorem hasHyperplaneTransversal_iff_exists_linearMap {ι : Type*} (F : ι → Set E) :
    HasHyperplaneTransversal F ↔
      ∃ (f : E →ₗ[ℝ] ℝ) (t : ℝ), f ≠ 0 ∧ ∀ i, (F i ∩ {x | f x = t}).Nonempty :=
  ⟨fun ⟨L, hL⟩ ↦ let ⟨⟨f, t, hf, hL_eq⟩, hhit⟩ :=
      (isHyperplaneTransversal_iff_exists_linearMap F L).mp hL
    ⟨f, t, hf, fun i ↦ by simpa [hL_eq] using hhit i⟩,
   fun ⟨f, t, hf, hhit⟩ ↦ ⟨hyperplaneAffineSubspace f t,
    (isHyperplaneTransversal_iff_exists_linearMap F _).mpr ⟨⟨f, t, hf, rfl⟩, hhit⟩⟩⟩

/-- In a nontrivial finite-dimensional space, admitting a hyperplane transversal is equivalent to
admitting an affine `(finrank ℝ E - 1)`-transversal. -/
theorem hasHyperplaneTransversal_iff_hasAffineTransversal [FiniteDimensional ℝ E] [Nontrivial E]
    {ι : Type*} (F : ι → Set E) :
    HasHyperplaneTransversal F ↔ HasAffineTransversal (Module.finrank ℝ E - 1) F :=
  exists_congr fun L ↦ isHyperplaneTransversal_iff_isAffineTransversal F L

/-- Enlarging every set in a family preserves existence of a hyperplane transversal. -/
theorem HasHyperplaneTransversal.mono {ι : Type*} {F G : ι → Set E}
    (h : HasHyperplaneTransversal F) (hFG : ∀ i, F i ⊆ G i) : HasHyperplaneTransversal G :=
  let ⟨L, hL⟩ := h; ⟨L, hL.mono hFG⟩

/-- Reindexing a family preserves existence of a hyperplane transversal. -/
theorem HasHyperplaneTransversal.comp {ι ι' : Type*} {F : ι → Set E} (g : ι' → ι)
    (h : HasHyperplaneTransversal F) : HasHyperplaneTransversal (F ∘ g) :=
  let ⟨L, hL⟩ := h; ⟨L, hL.comp g⟩

/-- Affine equivalences preserve existence of a hyperplane transversal. -/
theorem HasHyperplaneTransversal.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} {F : ι → Set E} (e : E ≃ᵃ[ℝ] E') (h : HasHyperplaneTransversal F) :
    HasHyperplaneTransversal (fun i ↦ e '' F i) :=
  let ⟨L, hL⟩ := h; ⟨L.map e.toAffineMap, hL.image_affineEquiv e⟩

/-- Affine equivalences preserve and reflect existence of a hyperplane transversal. -/
theorem hasHyperplaneTransversal_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {ι : Type*} (e : E ≃ᵃ[ℝ] E') (F : ι → Set E) :
    HasHyperplaneTransversal (fun i ↦ e '' F i) ↔ HasHyperplaneTransversal F :=
  ⟨fun h ↦ by have hb := h.image_affineEquiv e.symm; rwa [affineEquiv_symm_image_family] at hb,
    fun h ↦ h.image_affineEquiv e⟩

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero `StrongDual ℝ E` level set meeting every `F i` yields a hyperplane transversal. -/
theorem hasHyperplaneTransversal_of_forall_strongDual_inter_nonempty {ι : Type*} {F : ι → Set E}
    {f : StrongDual ℝ E} (hf : f ≠ 0) (t : ℝ)
    (h : ∀ i, (F i ∩ {x | f x = t}).Nonempty) : HasHyperplaneTransversal F := by
  rw [hasHyperplaneTransversal_iff_exists_linearMap]
  exact ⟨f.toLinearMap, t, fun h0 ↦ hf (by ext x; exact DFunLike.congr_fun h0 x), h⟩

/-- In a finite-dimensional real normed space, a family admits a hyperplane transversal iff some
nonzero continuous linear functional attains a common value on every set in the family. -/
theorem hasHyperplaneTransversal_iff_exists_strongDual [FiniteDimensional ℝ E] {ι : Type*}
    (F : ι → Set E) : HasHyperplaneTransversal F ↔
      ∃ (f : StrongDual ℝ E) (t : ℝ), f ≠ 0 ∧ ∀ i, (F i ∩ {x | f x = t}).Nonempty := by
  rw [hasHyperplaneTransversal_iff_exists_linearMap]
  exact ⟨fun ⟨f, t, hf, h⟩ ↦ ⟨⟨f, f.continuous_of_finiteDimensional⟩, t,
      fun h0 ↦ hf (by ext x; exact DFunLike.congr_fun h0 x), h⟩,
    fun ⟨f, t, hf, h⟩ ↦
      ⟨f.toLinearMap, t, fun h0 ↦ hf (by ext x; exact DFunLike.congr_fun h0 x), h⟩⟩

end Normed

end Transversal

/-! ### 2. Convex cylinders -/

section Cylinder

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `A ⊆ E` is a convex cylinder if `A = C + L` for a nonempty convex set `C` and a
1-dimensional affine subspace `L`. -/
def IsCylinder (A : Set E) : Prop := ∃ (C : Set E) (L : AffineSubspace ℝ E),
  C.Nonempty ∧ Convex ℝ C ∧ Module.finrank ℝ L.direction = 1 ∧ A = C + (L : Set E)

theorem isCylinder_def (A : Set E) : IsCylinder A = ∃ (C : Set E) (L : AffineSubspace ℝ E),
    C.Nonempty ∧ Convex ℝ C ∧ Module.finrank ℝ L.direction = 1 ∧ A = C + (L : Set E) := rfl

@[simp, grind =] theorem isCylinder_iff {A : Set E} : IsCylinder A ↔
    ∃ (C : Set E) (L : AffineSubspace ℝ E),
      C.Nonempty ∧ Convex ℝ C ∧ Module.finrank ℝ L.direction = 1 ∧ A = C + (L : Set E) := Iff.rfl

private lemma affineSubspace_eq_vadd_direction {L : AffineSubspace ℝ E} {p : E} (hp : p ∈ L) :
    (L : Set E) = p +ᵥ (L.direction : Set E) := by
  ext x; rw [Set.mem_vadd_set]; simp only [vadd_eq_add]; constructor
  · intro hx; exact ⟨x - p, AffineSubspace.vsub_mem_direction hx hp, by abel⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [add_comm, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hp

private lemma span_singleton_eq_of_finrank_one {S : Submodule ℝ E}
    (hS : Module.finrank ℝ S = 1) : ∃ v : E, v ≠ 0 ∧ S = ℝ ∙ v := by
  have hne : S ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hS; omega
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_eq_succ hS
  exact ⟨v, hv0, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
    (by rw [finrank_span_singleton hv0, hS])).symm⟩

private lemma add_span_singleton_self (C : Set E) (u : E) :
    (C + (ℝ ∙ u : Set E)) + (ℝ ∙ u : Set E) = C + (ℝ ∙ u : Set E) := by
  rw [add_assoc]; congr 1; ext x; simp only [Set.mem_add, SetLike.mem_coe]
  exact ⟨fun ⟨_, hy, _, hz, h⟩ ↦ h ▸ Submodule.add_mem _ hy hz,
    fun hx ↦ ⟨x, hx, 0, Submodule.zero_mem _, add_zero x⟩⟩

/-- A set is a cylinder iff it has the form `C + (ℝ ∙ u)` for a nonempty convex set `C` and a
nonzero direction vector `u`. -/
theorem isCylinder_iff_exists_nonzero_dir {A : Set E} :
    IsCylinder A ↔
      ∃ (C : Set E) (u : E), C.Nonempty ∧ Convex ℝ C ∧ u ≠ 0 ∧ A = C + (ℝ ∙ u : Set E) := by
  constructor
  · rintro ⟨C, L, hCne, hCconv, hLdim, rfl⟩
    obtain ⟨p, hpL⟩ := nonempty_of_finrank_direction_eq_one hLdim
    obtain ⟨u, hu0, hu_eq⟩ := span_singleton_eq_of_finrank_one hLdim
    refine ⟨p +ᵥ C, u, hCne.vadd_set, hCconv.vadd p, hu0, ?_⟩
    rw [affineSubspace_eq_vadd_direction hpL, hu_eq]
    ext x; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    exact ⟨fun ⟨c, hc, _, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨p + c, ⟨c, hc, rfl⟩, v, hv, by rw [← h]; abel⟩,
      fun ⟨_, ⟨c, hc, rfl⟩, v, hv, h⟩ ↦ ⟨c, hc, p + v, ⟨v, hv, rfl⟩, by rw [← h]; abel⟩⟩
  · rintro ⟨C, u, hCne, hCconv, hu0, rfl⟩
    exact ⟨C, (ℝ ∙ u).toAffineSubspace, hCne, hCconv,
      by rw [Submodule.toAffineSubspace_direction, finrank_span_singleton hu0], rfl⟩

/-- Every cylinder is nonempty. -/
theorem IsCylinder.nonempty {A : Set E} (hA : IsCylinder A) : A.Nonempty :=
  let ⟨_, _, hCne, _, hLdim, hEq⟩ := hA
  hEq ▸ hCne.add (nonempty_of_finrank_direction_eq_one hLdim)

/-- Every cylinder is convex. -/
theorem IsCylinder.convex {A : Set E} (hA : IsCylinder A) : Convex ℝ A :=
  let ⟨_, L, _, hCconv, _, hEq⟩ := hA; hEq ▸ hCconv.add L.convex

/-- Affine equivalences map cylinders to cylinders. -/
theorem IsCylinder.affine_image {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {A : Set E}
    (e : E ≃ᵃ[ℝ] E') (hA : IsCylinder A) : IsCylinder (e '' A) := by
  obtain ⟨C, L, hCne, hCconv, hLdim, rfl⟩ := hA
  refine ⟨e.linear '' C, L.map e.toAffineMap, hCne.image _, hCconv.linear_image _, ?_, ?_⟩
  · rw [AffineSubspace.map_direction]; exact (e.linear.finrank_map_eq L.direction).trans hLdim
  · ext y; simp only [Set.mem_image, Set.mem_add, AffineSubspace.coe_map, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨c, hc, l, hl, rfl⟩, rfl⟩
      exact ⟨e.linear c, ⟨c, hc, rfl⟩, e l, ⟨l, hl, rfl⟩,
        by simpa [vadd_eq_add] using (e.map_vadd l c).symm⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨c + l, ⟨c, hc, l, hl, rfl⟩, by simpa [vadd_eq_add] using e.map_vadd l c⟩

/-- Affine equivalences preserve and reflect cylinders. -/
theorem isCylinder_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (e : E ≃ᵃ[ℝ] E') (A : Set E) : IsCylinder (e '' A) ↔ IsCylinder A :=
  ⟨fun h ↦ by
    have hb := h.affine_image e.symm; rwa [show e.symm '' (e '' A) = A by ext x; simp] at hb,
    fun h ↦ h.affine_image e⟩

/-- Translation preserves cylinders. -/
theorem IsCylinder.vadd {A : Set E} (hA : IsCylinder A) (v : E) : IsCylinder (v +ᵥ A) := by
  rw [← Set.image_vadd]; exact hA.affine_image (AffineEquiv.constVAdd ℝ E v)

/-- Nonzero scalar dilation preserves cylinders. -/
theorem IsCylinder.smul {A : Set E} (hA : IsCylinder A) {c : ℝ} (hc : c ≠ 0) :
    IsCylinder (c • A) := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 c hc)
  rw [show c • A = e '' A by ext y; simp [e, AffineMap.homothety_apply, Set.mem_smul_set]]
  exact hA.affine_image e

/-- Every cylinder is invariant under Minkowski addition with its 1-dimensional line direction. -/
theorem IsCylinder.add_dir_eq {A : Set E} (hA : IsCylinder A) :
    ∃ u : E, u ≠ 0 ∧ A + (ℝ ∙ u : Set E) = A :=
  let ⟨C, u, _, _, hu0, hEq⟩ := isCylinder_iff_exists_nonzero_dir.mp hA
  ⟨u, hu0, hEq ▸ add_span_singleton_self C u⟩

/-- Every cylinder contains an affine line. -/
theorem IsCylinder.exists_affineSubspace_subset {A : Set E} (hA : IsCylinder A) :
    ∃ L : AffineSubspace ℝ E, Module.finrank ℝ L.direction = 1 ∧ (L : Set E) ⊆ A := by
  obtain ⟨C, L₀, ⟨c, hc⟩, _, hLdim, rfl⟩ := hA
  refine ⟨L₀.map (AffineEquiv.constVAdd ℝ E c).toAffineMap, ?_, ?_⟩
  · rw [AffineSubspace.map_direction]
    exact ((AffineEquiv.constVAdd ℝ E c).linear.finrank_map_eq L₀.direction).trans hLdim
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨c, hc, y, hy, by simp [vadd_eq_add]⟩

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, `A` is a cylinder iff `A = C + (ℝ ∙ u)` for a nonempty convex set `C`
and a unit direction vector `u` (`‖u‖ = 1`). -/
theorem isCylinder_iff_exists_unit_dir {A : Set E} :
    IsCylinder A ↔
      ∃ (C : Set E) (u : E), C.Nonempty ∧ Convex ℝ C ∧ ‖u‖ = 1 ∧ A = C + (ℝ ∙ u : Set E) := by
  rw [isCylinder_iff_exists_nonzero_dir]
  constructor
  · rintro ⟨C, v, hCne, hCconv, hv0, rfl⟩
    refine ⟨C, ‖v‖⁻¹ • v, hCne, hCconv, norm_smul_inv_norm hv0, ?_⟩
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hv0)))]
  · rintro ⟨C, u, hCne, hCconv, hu1, rfl⟩
    exact ⟨C, u, hCne, hCconv, fun h0 ↦ by simp [h0] at hu1, rfl⟩

/-- Every cylinder in a real normed space is invariant under Minkowski addition with a unit line
direction. -/
theorem IsCylinder.exists_unit_add_dir_eq {A : Set E} (hA : IsCylinder A) :
    ∃ u : E, ‖u‖ = 1 ∧ A + (ℝ ∙ u : Set E) = A :=
  let ⟨C, u, _, _, hu1, hEq⟩ := isCylinder_iff_exists_unit_dir.mp hA
  ⟨u, hu1, hEq ▸ add_span_singleton_self C u⟩

/-- No cylinder in a real normed space is bounded, since it contains an affine line. -/
theorem IsCylinder.not_isBounded {A : Set E} (hA : IsCylinder A) : ¬ Bornology.IsBounded A := by
  intro hbdd
  obtain ⟨L, hLdim, hLA⟩ := hA.exists_affineSubspace_subset
  obtain ⟨p, hp⟩ := nonempty_of_finrank_direction_eq_one hLdim
  obtain ⟨v, hv0, hv_eq⟩ := span_singleton_eq_of_finrank_one hLdim
  have hv_mem : v ∈ L.direction := hv_eq ▸ Submodule.mem_span_singleton_self v
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall p).mp (hbdd.subset hLA)
  have hmem : ((max R 0 + 1) / ‖v‖) • v + p ∈ (L : Set E) := by
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ hv_mem) hp
  have hdist := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_pos_iff.mpr hv0).ne'] at hdist
  linarith [le_max_left R 0]

/-- No bounded set in a real normed space is a cylinder. -/
theorem not_isCylinder_of_isBounded {A : Set E} (hbdd : Bornology.IsBounded A) :
    ¬ IsCylinder A := fun hA ↦ hA.not_isBounded hbdd

end Normed

section Witnesses

/-- The infinite unit circular cylinder `{x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}` in `ℝ³`. -/
def unitCylinder3 : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- Positive witness: `Convex.unitCylinder3` is a cylinder in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCylinder_unitCylinder3 : IsCylinder unitCylinder3 := by
  rw [isCylinder_iff_exists_unit_dir]
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ u
  let C : Set (EuclideanSpace ℝ (Fin 3)) := (Kᗮ : Set _) ∩ Metric.closedBall 0 1
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u, PiLp.single_apply]
  have hC_mem : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ C ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0 := by
    intro x
    have horth : x ∈ Kᗮ ↔ x 2 = 0 := by
      dsimp only [K]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply, Fin.sum_univ_three]
      simp [u]
    have hball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
      rw [EuclideanSpace.closedBall_zero_eq _ zero_le_one]
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, one_pow]
    simp only [C, Set.mem_inter_iff, SetLike.mem_coe, horth, hball]
    exact ⟨fun ⟨hx2, hs⟩ ↦ ⟨by simpa [hx2] using hs, hx2⟩,
      fun ⟨hxy, hx2⟩ ↦ ⟨hx2, by simpa [hx2] using hxy⟩⟩
  refine ⟨C, u, ⟨0, (hC_mem 0).mpr (by simp)⟩, Kᗮ.convex.inter (convex_closedBall 0 1), hu, ?_⟩
  ext x; change x 0 ^ 2 + x 1 ^ 2 ≤ 1 ↔ x ∈ C + (ℝ ∙ u : Set _); rw [Set.mem_add]
  constructor
  · intro hx
    refine ⟨Kᗮ.starProjection x, ?_, K.starProjection x, K.starProjection_apply_mem x, ?_⟩
    · have hproj : K.starProjection x = x 2 • u :=
        Submodule.eq_starProjection_of_mem_orthogonal' (z := x - x 2 • u)
          (Submodule.smul_mem K (x 2) (Submodule.mem_span_singleton_self u)) (by
            dsimp only [K]
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
              Fin.sum_univ_three]
            simp [u, PiLp.sub_apply, PiLp.smul_apply]) (by abel)
      rw [hC_mem, Submodule.starProjection_orthogonal_val, hproj]
      simp [u, PiLp.sub_apply, PiLp.smul_apply, hx]
    · rw [add_comm]; exact K.starProjection_add_starProjection_orthogonal x
  · rintro ⟨c, hc, y, hy, rfl⟩
    rw [hC_mem] at hc; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h0 : (c + r • u) 0 = c 0 := by simp [u, PiLp.add_apply, PiLp.smul_apply]
    have h1 : (c + r • u) 1 = c 1 := by simp [u, PiLp.add_apply, PiLp.smul_apply]
    simpa [h0, h1] using hc.1

/-- Negative witness: the singleton `{0}` in `EuclideanSpace ℝ (Fin 3)` is not a cylinder. -/
theorem not_isCylinder_singleton_zero3 : ¬ IsCylinder ({0} : Set (EuclideanSpace ℝ (Fin 3))) :=
  not_isCylinder_of_isBounded Bornology.isBounded_singleton

end Witnesses

end Cylinder

/-! ### 3. Well-rounded sets -/

section WellRounded

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A set `A` is `D`-well-rounded if it is sandwiched between an open ball of radius `r > 0` and a
concentric closed ball of radius `R` with `r < R < D * r`. -/
def IsWellRounded (D : ℝ) (A : Set E) : Prop :=
  ∃ (a : E) (r R : ℝ), 0 < r ∧ r < R ∧ R < D * r ∧ Metric.ball a r ⊆ A ∧ A ⊆ Metric.closedBall a R

theorem isWellRounded_def (D : ℝ) (A : Set E) : IsWellRounded D A = ∃ (a : E) (r R : ℝ),
    0 < r ∧ r < R ∧ R < D * r ∧ Metric.ball a r ⊆ A ∧ A ⊆ Metric.closedBall a R := rfl

@[simp, grind =] theorem isWellRounded_iff {D : ℝ} {A : Set E} : IsWellRounded D A ↔
    ∃ (a : E) (r R : ℝ),
      0 < r ∧ r < R ∧ R < D * r ∧ Metric.ball a r ⊆ A ∧ A ⊆ Metric.closedBall a R := Iff.rfl

/-- Sufficient condition for `D`-well-roundedness allowing `r ≤ R` with `ball a r ⊆ A`. -/
theorem isWellRounded_of_ball_subset {D : ℝ} {A : Set E} {a : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRD : R < D * r)
    (h1 : Metric.ball a r ⊆ A) (h2 : A ⊆ Metric.closedBall a R) : IsWellRounded D A :=
  ⟨a, r, (R + D * r) / 2, hr, by linarith, by linarith, h1,
    h2.trans (Metric.closedBall_subset_closedBall (by linarith))⟩

/-- Sufficient condition for `D`-well-roundedness from concentric closed balls (`r ≤ R < D * r`). -/
theorem isWellRounded_of_closedBall_subset {D : ℝ} {A : Set E} {a : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRD : R < D * r)
    (h1 : Metric.closedBall a r ⊆ A) (h2 : A ⊆ Metric.closedBall a R) : IsWellRounded D A :=
  isWellRounded_of_ball_subset hr hrR hRD (Metric.ball_subset_closedBall.trans h1) h2

/-- Any `D`-well-rounded set forces `1 < D`. -/
theorem IsWellRounded.one_lt {D : ℝ} {A : Set E} (hA : IsWellRounded D A) : 1 < D := by
  obtain ⟨_, r, R, hr, hrR, hRD, _⟩ := hA
  exact (mul_lt_mul_iff_left₀ hr).mp (by linarith : 1 * r < D * r)

/-- Monotonicity of `Convex.IsWellRounded` in the aspect ratio `D`. -/
theorem IsWellRounded.mono {D D' : ℝ} {A : Set E} (hDD' : D ≤ D') (hA : IsWellRounded D A) :
    IsWellRounded D' A :=
  let ⟨a, r, R, hr, hrR, hRD, h1, h2⟩ := hA
  ⟨a, r, R, hr, hrR, hRD.trans_le (mul_le_mul_of_nonneg_right hDD' hr.le), h1, h2⟩

/-- Every well-rounded set is nonempty. -/
theorem IsWellRounded.nonempty {D : ℝ} {A : Set E} (hA : IsWellRounded D A) : A.Nonempty :=
  let ⟨a, _, _, hr, _, _, h1, _⟩ := hA; ⟨a, h1 (Metric.mem_ball_self hr)⟩

/-- Every well-rounded set is bounded. -/
theorem IsWellRounded.isBounded {D : ℝ} {A : Set E} (hA : IsWellRounded D A) :
    Bornology.IsBounded A :=
  let ⟨_, _, _, _, _, _, _, h2⟩ := hA; (Metric.isBounded_closedBall).subset h2

/-- Translation preserves `D`-well-roundedness. -/
theorem IsWellRounded.vadd {D : ℝ} {A : Set E} (hA : IsWellRounded D A) (v : E) :
    IsWellRounded D (v +ᵥ A) := by
  obtain ⟨a, r, R, hr, hrR, hRD, h1, h2⟩ := hA
  refine ⟨v +ᵥ a, r, R, hr, hrR, hRD, ?_, ?_⟩
  · rw [← Metric.vadd_ball]; exact Set.vadd_set_mono h1
  · rw [← Metric.vadd_closedBall]; exact Set.vadd_set_mono h2

/-- Translation preserves and reflects `D`-well-roundedness. -/
theorem isWellRounded_vadd_iff {D : ℝ} {A : Set E} (v : E) :
    IsWellRounded D (v +ᵥ A) ↔ IsWellRounded D A :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

section NormedSpace

variable [NormedSpace ℝ E]

/-- Positive scalar dilation preserves `D`-well-roundedness. -/
theorem IsWellRounded.smul {D : ℝ} {A : Set E} (hA : IsWellRounded D A) {c : ℝ} (hc : 0 < c) :
    IsWellRounded D (c • A) := by
  obtain ⟨a, r, R, hr, hrR, hRD, h1, h2⟩ := hA
  refine ⟨c • a, c * r, c * R, mul_pos hc hr, mul_lt_mul_of_pos_left hrR hc, ?_, ?_, ?_⟩
  · calc c * R < c * (D * r) := mul_lt_mul_of_pos_left hRD hc
      _ = D * (c * r) := by ring
  · rw [show Metric.ball (c • a) (c * r) = c • Metric.ball a r by
      rw [_root_.smul_ball hc.ne', Real.norm_of_nonneg hc.le]]; exact Set.smul_set_mono h1
  · rw [show Metric.closedBall (c • a) (c * R) = c • Metric.closedBall a R by
      rw [smul_closedBall' hc.ne', Real.norm_of_nonneg hc.le]]; exact Set.smul_set_mono h2

/-- Positive scalar dilation preserves and reflects `D`-well-roundedness. -/
theorem isWellRounded_smul_iff {D : ℝ} {A : Set E} {c : ℝ} (hc : 0 < c) :
    IsWellRounded D (c • A) ↔ IsWellRounded D A :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul (inv_pos.mpr hc),
    fun h ↦ h.smul hc⟩

end NormedSpace

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No cylinder is well-rounded. -/
theorem IsCylinder.not_isWellRounded {D : ℝ} {A : Set E} (hA : IsCylinder A) :
    ¬ IsWellRounded D A := fun hW ↦ hA.not_isBounded hW.isBounded

/-- No well-rounded set is a cylinder. -/
theorem IsWellRounded.not_isCylinder {D : ℝ} {A : Set E} (hW : IsWellRounded D A) :
    ¬ IsCylinder A := fun hA ↦ hA.not_isWellRounded hW

end Normed

section Witnesses

/-- Positive witness: `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 3)` is `2`-well-rounded. -/
theorem isWellRounded_closedBall_zero_one3 :
    IsWellRounded 2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isWellRounded_of_closedBall_subset one_pos le_rfl (by norm_num) Subset.rfl Subset.rfl

/-- Negative witness: `Convex.unitCylinder3` is not `D`-well-rounded for any `D`. -/
theorem not_isWellRounded_unitCylinder3 (D : ℝ) : ¬ IsWellRounded D unitCylinder3 :=
  isCylinder_unitCylinder3.not_isWellRounded

end Witnesses

end WellRounded

/-! ### 4. Helly hyperplane transversals -/

section HellyHyperplane

/-- **Helly hyperplane transversal theorem**: every finite pairwise intersecting family of convex
sets in a nontrivial real normed space admits a closed hyperplane `{x | f x = t}` (`f ≠ 0`)
meeting every set in the family. -/
theorem exists_hyperplane_inter_nonempty_of_pairwise_nonempty {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [Finite ι] {F : ι → Set E}
    (hconv : ∀ i, Convex ℝ (F i)) (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    ∃ (f : StrongDual ℝ E) (t : ℝ), f ≠ 0 ∧ ∀ i, (F i ∩ {x | f x = t}).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨f, hf_norm, _⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.mpr hx₀)
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_norm
  have hhelly : (⋂ i ∈ (Finset.univ : Finset ι), f '' F i).Nonempty := by
    refine Convex.helly_theorem' (fun i _ ↦ (hconv i).linear_image f.toLinearMap) ?_
    intro I _ hIcard; rw [Module.finrank_self] at hIcard
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨0, by simp⟩
    · by_cases hj : ∃ j ∈ I, j ≠ i
      · obtain ⟨j, hjI, hij⟩ := hj
        obtain ⟨x, hxi, hxj⟩ := hinter i j
        refine ⟨f x, Set.mem_iInter₂.mpr fun k hk ↦ ⟨x, ?_, rfl⟩⟩
        by_cases hki : k = i
        · exact hki ▸ hxi
        · by_cases hkj : k = j
          · exact hkj ▸ hxj
          · exfalso
            have hsub : ({i, j, k} : Finset ι) ⊆ I := fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have h3 : ({i, j, k} : Finset ι).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hij.symm, Ne.symm hki]),
                Finset.card_insert_of_notMem (by simp [Ne.symm hkj]), Finset.card_singleton]
            have := Finset.card_le_card hsub; omega
      · push Not at hj
        obtain ⟨x, hx, _⟩ := hinter i i
        exact ⟨f x, Set.mem_iInter₂.mpr fun k hk ↦ ⟨x, (hj k hk) ▸ hx, rfl⟩⟩
  obtain ⟨t, ht⟩ := hhelly
  exact ⟨f, t, hf_ne, fun i ↦ Set.mem_iInter₂.mp ht i (Finset.mem_univ i)⟩

/-- Every finite pairwise intersecting family of convex sets in a nontrivial real normed space
admits a hyperplane transversal. -/
theorem hasHyperplaneTransversal_of_pairwise_nonempty {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [Finite ι] {F : ι → Set E}
    (hconv : ∀ i, Convex ℝ (F i)) (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    HasHyperplaneTransversal F := by
  obtain ⟨f, t, hf, hhit⟩ := exists_hyperplane_inter_nonempty_of_pairwise_nonempty hconv hinter
  exact hasHyperplaneTransversal_of_forall_strongDual_inter_nonempty hf t hhit

end HellyHyperplane

/-! ### 5. Martínez–Roldán–Rubin line transversal conjectures and base cases -/

section LineTransversalConjecture

/-- **Martínez–Roldán–Rubin Line Transversal Conjecture (2020)**: there exists a universal
constant `α > 0` such that every finite pairwise intersecting family of convex sets in `ℝ³`
admits a line meeting at least `α * n` sets of the family. -/
def LineTransversalConjecture : Prop :=
  ∃ α : ℝ, 0 < α ∧
    ∀ {n : ℕ} (F : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, Convex ℝ (F i)) → (∀ i j, (F i ∩ F j).Nonempty) →
      ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ L.direction = 1 ∧ α * (n : ℝ) ≤
          ((@Finset.filter _ (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ)

theorem lineTransversalConjecture_def : LineTransversalConjecture =
    (∃ α : ℝ, 0 < α ∧
      ∀ {n : ℕ} (F : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, Convex ℝ (F i)) → (∀ i j, (F i ∩ F j).Nonempty) →
        ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          Module.finrank ℝ L.direction = 1 ∧ α * (n : ℝ) ≤
            ((@Finset.filter _ (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
              (Classical.decPred _) Finset.univ).card : ℝ)) := rfl

private lemma card_filter_equiv_comp {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (p : ι → Prop) (q : ι' → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i ↔ q (e i)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hpq i).mp hi
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨e.symm j, by simpa using (hpq (e.symm j)).mpr (by simpa using hj), by simp⟩

/-- Equivalence between `Convex.LineTransversalConjecture` and its general `[Fintype ι]`
formulation. -/
theorem lineTransversalConjecture_iff_fintype :
    LineTransversalConjecture ↔
      ∃ α : ℝ, 0 < α ∧
        ∀ {ι : Type*} [Fintype ι] (F : ι → Set (EuclideanSpace ℝ (Fin 3))),
          (∀ i, Convex ℝ (F i)) → (∀ i j, (F i ∩ F j).Nonempty) →
          ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
            Module.finrank ℝ L.direction = 1 ∧ α * (Fintype.card ι : ℝ) ≤
              ((@Finset.filter _ (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
                (Classical.decPred _) Finset.univ).card : ℝ) := by
  classical
  constructor
  · rintro ⟨α, hα, hFin⟩; refine ⟨α, hα, fun {ι} _ F hconv hinter ↦ ?_⟩
    let e := Fintype.equivFin ι
    obtain ⟨L, hLdim, hcard⟩ :=
      hFin (F ∘ e.symm) (fun i ↦ hconv (e.symm i)) (fun i j ↦ hinter (e.symm i) (e.symm j))
    have hEq := card_filter_equiv_comp e (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
      (fun j ↦ ((F ∘ e.symm) j ∩ (L : Set _)).Nonempty) (fun i ↦ by simp)
    refine ⟨L, hLdim, ?_⟩; rw [hEq]; simpa using hcard
  · rintro ⟨α, hα, hFintype⟩; refine ⟨α, hα, fun {n} F hconv hinter ↦ ?_⟩
    let e : ULift (Fin n) ≃ Fin n := Equiv.ulift
    obtain ⟨L, hLdim, hcard⟩ :=
      hFintype (F ∘ e) (fun i ↦ hconv (e i)) (fun i j ↦ hinter (e i) (e j))
    have hEq := card_filter_equiv_comp e (fun i ↦ ((F ∘ e) i ∩ (L : Set _)).Nonempty)
      (fun j ↦ (F j ∩ (L : Set _)).Nonempty) (fun _ ↦ Iff.rfl)
    rw [Fintype.card_ulift, Fintype.card_fin, hEq] at hcard; exact ⟨L, hLdim, hcard⟩

/-- **Bipartite Martínez–Roldán–Rubin Line Transversal Conjecture (2020)**: there exists a
universal constant `β > 0` such that whenever every set in `A` intersects every set in `B`, some
line meets at least `β * m` sets of `A` or at least `β * n` sets of `B`. -/
def BipartiteLineTransversalConjecture : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∀ {m n : ℕ} (A : Fin m → Set (EuclideanSpace ℝ (Fin 3)))
      (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, Convex ℝ (A i)) → (∀ j, Convex ℝ (B j)) → (∀ i j, (A i ∩ B j).Nonempty) →
      ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ L.direction = 1 ∧
        (β * (m : ℝ) ≤ ((@Finset.filter _ (fun i ↦ (A i ∩ (L : Set _)).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ) ∨
          β * (n : ℝ) ≤ ((@Finset.filter _ (fun j ↦ (B j ∩ (L : Set _)).Nonempty)
            (Classical.decPred _) Finset.univ).card : ℝ))

theorem bipartiteLineTransversalConjecture_def : BipartiteLineTransversalConjecture =
    (∃ β : ℝ, 0 < β ∧
      ∀ {m n : ℕ} (A : Fin m → Set (EuclideanSpace ℝ (Fin 3)))
        (B : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, Convex ℝ (A i)) → (∀ j, Convex ℝ (B j)) → (∀ i j, (A i ∩ B j).Nonempty) →
        ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          Module.finrank ℝ L.direction = 1 ∧
          (β * (m : ℝ) ≤ ((@Finset.filter _ (fun i ↦ (A i ∩ (L : Set _)).Nonempty)
              (Classical.decPred _) Finset.univ).card : ℝ) ∨
            β * (n : ℝ) ≤ ((@Finset.filter _ (fun j ↦ (B j ∩ (L : Set _)).Nonempty)
              (Classical.decPred _) Finset.univ).card : ℝ))) := rfl

/-- Equivalence between `Convex.BipartiteLineTransversalConjecture` and its general
`[Fintype ι₁] [Fintype ι₂]` formulation. -/
theorem bipartiteLineTransversalConjecture_iff_fintype :
    BipartiteLineTransversalConjecture ↔
      ∃ β : ℝ, 0 < β ∧
        ∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
          (A : ι₁ → Set (EuclideanSpace ℝ (Fin 3))) (B : ι₂ → Set (EuclideanSpace ℝ (Fin 3))),
          (∀ i, Convex ℝ (A i)) → (∀ j, Convex ℝ (B j)) → (∀ i j, (A i ∩ B j).Nonempty) →
          ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
            Module.finrank ℝ L.direction = 1 ∧
            (β * (Fintype.card ι₁ : ℝ) ≤ ((@Finset.filter _ (fun i ↦ (A i ∩ (L : Set _)).Nonempty)
                (Classical.decPred _) Finset.univ).card : ℝ) ∨
              β * (Fintype.card ι₂ : ℝ) ≤ ((@Finset.filter _ (fun j ↦ (B j ∩ (L : Set _)).Nonempty)
                (Classical.decPred _) Finset.univ).card : ℝ)) := by
  classical
  constructor
  · rintro ⟨β, hβ, hFin⟩; refine ⟨β, hβ, fun {ι₁} {ι₂} _ _ A B hA hB hAB ↦ ?_⟩
    let e₁ := Fintype.equivFin ι₁; let e₂ := Fintype.equivFin ι₂
    obtain ⟨L, hLdim, hL⟩ := hFin (A ∘ e₁.symm) (B ∘ e₂.symm)
      (fun i ↦ hA (e₁.symm i)) (fun j ↦ hB (e₂.symm j)) (fun i j ↦ hAB (e₁.symm i) (e₂.symm j))
    have hEq₁ := card_filter_equiv_comp e₁ (fun i ↦ (A i ∩ (L : Set _)).Nonempty)
      (fun j ↦ ((A ∘ e₁.symm) j ∩ (L : Set _)).Nonempty) (fun i ↦ by simp)
    have hEq₂ := card_filter_equiv_comp e₂ (fun i ↦ (B i ∩ (L : Set _)).Nonempty)
      (fun j ↦ ((B ∘ e₂.symm) j ∩ (L : Set _)).Nonempty) (fun j ↦ by simp)
    refine ⟨L, hLdim, ?_⟩; rw [hEq₁, hEq₂]; simpa using hL
  · rintro ⟨β, hβ, hFintype⟩; refine ⟨β, hβ, fun {m} {n} A B hA hB hAB ↦ ?_⟩
    let e₁ : ULift (Fin m) ≃ Fin m := Equiv.ulift; let e₂ : ULift (Fin n) ≃ Fin n := Equiv.ulift
    obtain ⟨L, hLdim, hL⟩ := hFintype (A ∘ e₁) (B ∘ e₂)
      (fun i ↦ hA (e₁ i)) (fun j ↦ hB (e₂ j)) (fun i j ↦ hAB (e₁ i) (e₂ j))
    have hEq₁ := card_filter_equiv_comp e₁ (fun i ↦ ((A ∘ e₁) i ∩ (L : Set _)).Nonempty)
      (fun j ↦ (A j ∩ (L : Set _)).Nonempty) (fun _ ↦ Iff.rfl)
    have hEq₂ := card_filter_equiv_comp e₂ (fun i ↦ ((B ∘ e₂) i ∩ (L : Set _)).Nonempty)
      (fun j ↦ (B j ∩ (L : Set _)).Nonempty) (fun _ ↦ Iff.rfl)
    rw [Fintype.card_ulift, Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin,
      hEq₁, hEq₂] at hL
    exact ⟨L, hLdim, hL⟩

/-- The bipartite Martínez–Roldán–Rubin conjecture implies the line transversal conjecture. -/
theorem lineTransversalConjecture_of_bipartite :
    BipartiteLineTransversalConjecture → LineTransversalConjecture := by
  rintro ⟨β, hβ, hBip⟩; refine ⟨β, hβ, fun {n} F hconv hinter ↦ ?_⟩
  obtain ⟨L, hLdim, hL⟩ := hBip F F hconv hconv hinter
  rcases hL with hL | hL <;> exact ⟨L, hLdim, hL⟩

private lemma hasLineTransversal_of_mem_iInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] {ι : Type*} {F : ι → Set E} (p : E) (hp : ∀ i, p ∈ F i) :
    HasLineTransversal F := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  rw [hasLineTransversal_iff]
  refine ⟨AffineSubspace.mk' p (ℝ ∙ u₀), ?_, fun i ↦ ⟨p, hp i, AffineSubspace.self_mem_mk' p _⟩⟩
  rw [AffineSubspace.direction_mk', finrank_span_singleton hu₀]

/-- Base case: in any nontrivial real vector space, every pairwise intersecting family of at most
`3` sets admits a full line transversal. -/
theorem hasLineTransversal_of_le_three {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E]
    {n : ℕ} (hn : n ≤ 3) {F : Fin n → Set E} (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    HasLineTransversal F := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hzero : n = 0 := by omega
    subst hzero; exact hasLineTransversal_of_mem_iInter (0 : E) (fun i ↦ Fin.elim0 i)
  · obtain ⟨p, hp⟩ := hinter 0 0
    exact hasLineTransversal_of_mem_iInter p fun i ↦ by fin_cases i; exact hp.1
  · by_cases hn2eq : n = 2
    · subst hn2eq; obtain ⟨p, hp0, hp1⟩ := hinter 0 1
      exact hasLineTransversal_of_mem_iInter p fun i ↦ by fin_cases i <;> assumption
    · have hn3 : n = 3 := by omega
      subst hn3; obtain ⟨p, hp0, hp1⟩ := hinter 0 1; obtain ⟨q, _, hq2⟩ := hinter 1 2
      by_cases hpq : p = q
      · subst hpq
        exact hasLineTransversal_of_mem_iInter p fun i ↦ by fin_cases i <;> assumption
      · let L := AffineSubspace.mk' p (ℝ ∙ (q - p))
        have hqL : q ∈ L := by
          rw [AffineSubspace.mem_mk', vsub_eq_sub]; exact Submodule.mem_span_singleton_self (q - p)
        rw [hasLineTransversal_iff]
        refine ⟨L, by rw [AffineSubspace.direction_mk',
          finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hpq))], fun i ↦ ?_⟩
        fin_cases i
        · exact ⟨p, hp0, AffineSubspace.self_mem_mk' p _⟩
        · exact ⟨p, hp1, AffineSubspace.self_mem_mk' p _⟩
        · exact ⟨q, hq2, hqL⟩

/-- Base case: in any nontrivial real vector space, every pairwise intersecting family of at most
`2` sets admits a full line transversal. -/
theorem hasLineTransversal_of_le_two {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E]
    {n : ℕ} (hn : n ≤ 2) {F : Fin n → Set E} (hinter : ∀ i j, (F i ∩ F j).Nonempty) :
    HasLineTransversal F := hasLineTransversal_of_le_three (by omega) hinter

/-- Unconditional `n ≤ 2` base-case witness for `Convex.LineTransversalConjecture`: for any
`α ≤ 1` and any pairwise intersecting family of `n ≤ 2` sets in `EuclideanSpace ℝ (Fin 3)`, there
exists a line piercing all `n` sets (hence at least `α * n`). -/
theorem exists_lineTransversal_card_ge_of_le_two {n : ℕ} (hn : n ≤ 2)
    {F : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    (hinter : ∀ i j, (F i ∩ F j).Nonempty) {α : ℝ} (hα : α ≤ 1) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ L.direction = 1 ∧ α * (n : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
  obtain ⟨L, hLdim, hLhit⟩ := hasLineTransversal_iff.mp (hasLineTransversal_of_le_two hn hinter)
  refine ⟨L, hLdim, ?_⟩
  have hfilt : @Finset.filter _ (fun i ↦ (F i ∩ (L : Set _)).Nonempty)
      (Classical.decPred _) Finset.univ = Finset.univ := by ext i; simp [hLhit i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end LineTransversalConjecture

end Convex
