/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Orthogonally Convex Grid Configurations, $\ell_1$ Isometries, and Cut Decompositions

This module develops the metric and hypercube-embedding theory of orthogonally (`hv`-)convex
finite lattice configurations $P \subseteq \mathbb{Z} \times \mathbb{Z}$ on
`Combinatorics.Grid.gridGraphZ2`:
1. **Row, column, and `hv` convexity**: `PaperLib.Combinatorics.Grid.IsRowConvex`,
   `PaperLib.Combinatorics.Grid.IsColConvex`, `PaperLib.Combinatorics.Grid.IsHVConvex`,
   lattice automorphism invariance, and the exact exposed-perimeter formula
   $2(|\pi_X(P)| + |\pi_Y(P)|)$.
2. **Exact $\ell_1$ shortest-path metric**: `PaperLib.Combinatorics.Grid.gridL1Dist`,
   unconditional walk lower bounds, segment geodesics, shortest-walk coordinate monotonicity,
   and the $\ell_1$-isometry theorem
   (`PaperLib.Combinatorics.Grid.IsHVConvex.exists_walk_length_eq_gridL1Dist`,
   `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoGraph_edist_eq`,
   `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoGraph_dist_eq`).
3. **Unary thermometer hypercube embedding**:
   `PaperLib.Combinatorics.Grid.gridThermometerEmb` into `SimpleGraph.hypercubeGraph` and
   isometric hypercube realization
   `PaperLib.Combinatorics.Grid.IsHVConvex.exists_hypercubeGraph_isometry`.
4. **Horizontal and vertical half-plane cut decomposition**:
   `PaperLib.Combinatorics.Grid.horizLowerSet`, `PaperLib.Combinatorics.Grid.horizUpperSet`,
   `PaperLib.Combinatorics.Grid.vertLeftSet`, `PaperLib.Combinatorics.Grid.vertRightSet`,
   and `PaperLib.Combinatorics.Grid.sum_gridL1Dist_eq_two_mul_cut_sum`.
5. **Benchmark witnesses**: `PaperLib.Combinatorics.Grid.unitSquare2x2` and
   `PaperLib.Combinatorics.Grid.cShapeFive`.

## Main declarations
- `PaperLib.Combinatorics.Grid.IsRowConvex`, `PaperLib.Combinatorics.Grid.IsColConvex`,
  `PaperLib.Combinatorics.Grid.IsHVConvex`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoPerimeter_eq`.
- `PaperLib.Combinatorics.Grid.gridL1Dist`,
  `PaperLib.Combinatorics.Grid.gridL1Dist_le_walk_length`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.exists_walk_length_eq_gridL1Dist`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoGraph_edist_eq`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.polyominoGraph_dist_eq`.
- `PaperLib.Combinatorics.Grid.gridThermometerEmb`,
  `PaperLib.Combinatorics.Grid.hammingDist_gridThermometerEmb`,
  `PaperLib.Combinatorics.Grid.edist_hypercubeGraph_gridThermometerEmb`,
  `PaperLib.Combinatorics.Grid.exists_bounding_box`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.exists_hypercubeGraph_isometry`.
- `PaperLib.Combinatorics.Grid.horizLowerSet`, `PaperLib.Combinatorics.Grid.horizUpperSet`,
  `PaperLib.Combinatorics.Grid.vertLeftSet`, `PaperLib.Combinatorics.Grid.vertRightSet`,
  `PaperLib.Combinatorics.Grid.sum_gridL1Dist_eq_two_mul_cut_sum`,
  `PaperLib.Combinatorics.Grid.IsHVConvex.sum_polyominoGraph_dist_eq_two_mul_cut_sum`.
- `PaperLib.Combinatorics.Grid.unitSquare2x2`, `PaperLib.Combinatorics.Grid.cShapeFive`.

## References
- D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, J. Combin. Theory Ser. B
  **14** (1973), 263--267, doi:10.1016/0095-8956(73)90010-5.
- P. M. Winkler, *Isometric embedding in products of complete graphs*, Discrete Appl. Math.
  **7** (1984), 221--225, doi:10.1016/0166-218x(84)90069-6.
- S. Klavžar, I. Gutman, and B. Mohar, *Labeling of benzenoid systems which reflects the
  vertex-distance relations*, J. Chem. Inf. Comput. Sci. **35** (1995), 590--593,
  doi:10.1021/ci00025a030.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press,
  2011, doi:10.1201/b10959.
* S. Prabhu, Sandi Klavžar, M. Anitha, M. Arulperumjothi, Paul Manuel, *Wiener and Average
  Distance of Irregular Square-Cell Configuration*, arXiv:2604.08992 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.Grid

open _root_.Combinatorics.Grid

/-! ### Row, column, and orthogonal (`hv`) convexity -/
section Convexity
/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *row-convex*
(horizontally convex) if every lattice cell lying horizontally between two cells of $P$ in the same
row $y$ also belongs to $P$. -/
@[expose] def IsRowConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ ⦃x₁ x x₂ y : ℤ⦄, x₁ ≤ x → x ≤ x₂ → (x₁, y) ∈ P → (x₂, y) ∈ P → (x, y) ∈ P

lemma isRowConvex_def (P : Finset (ℤ × ℤ)) :
    IsRowConvex P =
      ∀ ⦃x₁ x x₂ y : ℤ⦄, x₁ ≤ x → x ≤ x₂ → (x₁, y) ∈ P → (x₂, y) ∈ P → (x, y) ∈ P := rfl

@[grind =] lemma isRowConvex_iff {P : Finset (ℤ × ℤ)} :
    IsRowConvex P ↔
      ∀ ⦃x₁ x x₂ y : ℤ⦄, x₁ ≤ x → x ≤ x₂ → (x₁, y) ∈ P → (x₂, y) ∈ P → (x, y) ∈ P := Iff.rfl

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *column-convex*
(vertically convex) if every lattice cell lying vertically between two cells of $P$ in the same
column $x$ also belongs to $P$. -/
@[expose] def IsColConvex (P : Finset (ℤ × ℤ)) : Prop :=
  ∀ ⦃x y₁ y y₂ : ℤ⦄, y₁ ≤ y → y ≤ y₂ → (x, y₁) ∈ P → (x, y₂) ∈ P → (x, y) ∈ P

lemma isColConvex_def (P : Finset (ℤ × ℤ)) :
    IsColConvex P =
      ∀ ⦃x y₁ y y₂ : ℤ⦄, y₁ ≤ y → y ≤ y₂ → (x, y₁) ∈ P → (x, y₂) ∈ P → (x, y) ∈ P := rfl

@[grind =] lemma isColConvex_iff {P : Finset (ℤ × ℤ)} :
    IsColConvex P ↔
      ∀ ⦃x y₁ y y₂ : ℤ⦄, y₁ ≤ y → y ≤ y₂ → (x, y₁) ∈ P → (x, y₂) ∈ P → (x, y) ∈ P := Iff.rfl

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *orthogonally
convex* (`hv`-convex) if it is both row-convex and column-convex. -/
@[expose] def IsHVConvex (P : Finset (ℤ × ℤ)) : Prop := IsRowConvex P ∧ IsColConvex P

lemma isHVConvex_def (P : Finset (ℤ × ℤ)) :
    IsHVConvex P = (IsRowConvex P ∧ IsColConvex P) := rfl

@[simp, grind =] lemma isHVConvex_iff {P : Finset (ℤ × ℤ)} :
    IsHVConvex P ↔ IsRowConvex P ∧ IsColConvex P := Iff.rfl

/-- Row-convexity projection of `PaperLib.Combinatorics.Grid.IsHVConvex`. -/
lemma IsHVConvex.isRowConvex {P : Finset (ℤ × ℤ)} (h : IsHVConvex P) : IsRowConvex P := h.1

/-- Column-convexity projection of `PaperLib.Combinatorics.Grid.IsHVConvex`. -/
lemma IsHVConvex.isColConvex {P : Finset (ℤ × ℤ)} (h : IsHVConvex P) : IsColConvex P := h.2

/-- The empty lattice configuration is orthogonally convex. -/
lemma isHVConvex_empty : IsHVConvex ∅ := by simp [isRowConvex_iff, isColConvex_iff]

/-- Every singleton lattice configuration $\{v\}$ is orthogonally convex. -/
lemma isHVConvex_singleton (v : ℤ × ℤ) : IsHVConvex {v} := by
  rw [isHVConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨fun _ _ _ _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ _ _ _ h₁ h₂ ↦ ?_⟩ <;>
    (simp only [Finset.mem_singleton, Prod.ext_iff] at h₁ h₂ ⊢; omega)

/-- Every Cartesian product of integer intervals $[x_1, x_2] \times [y_1, y_2]$ is orthogonally
convex. -/
lemma isHVConvex_Icc_product (x₁ x₂ y₁ y₂ : ℤ) :
    IsHVConvex (Finset.Icc x₁ x₂ ×ˢ Finset.Icc y₁ y₂) := by
  rw [isHVConvex_iff, isRowConvex_iff, isColConvex_iff]
  refine ⟨fun _ _ _ _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ _ _ _ h₁ h₂ ↦ ?_⟩ <;>
    (simp only [Finset.mem_product, Finset.mem_Icc] at h₁ h₂ ⊢; omega)

private lemma mem_map_gridIso_iff (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ))
    (v : ℤ × ℤ) : v ∈ P.map e.toEquiv.toEmbedding ↔ e.symm v ∈ P := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ by have huv' : e u = v := huv; simpa [← huv'] using hu,
    fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩

private lemma map_gridIso_self_cancel (e : gridGraphZ2 ≃g gridGraphZ2)
    (he : ∀ v, e (e v) = v) (P : Finset (ℤ × ℤ)) :
    (P.map e.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = P := by
  ext v
  have hsymm : ∀ w, e.symm w = e w := fun w ↦ e.symm_apply_eq.mpr (he w).symm
  rw [mem_map_gridIso_iff, hsymm, mem_map_gridIso_iff, hsymm, he v]

private lemma map_gridTranslateIso_neg_cancel (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (P.map (gridTranslateIso t).toEquiv.toEmbedding).map
      (gridTranslateIso (-t)).toEquiv.toEmbedding = P := by
  ext v; rw [mem_map_gridIso_iff, mem_map_gridIso_iff]; simp

/-- Lattice translation preserves `PaperLib.Combinatorics.Grid.IsRowConvex`. -/
lemma IsRowConvex.map_gridTranslateIso {P : Finset (ℤ × ℤ)} (h : IsRowConvex P) (t : ℤ × ℤ) :
    IsRowConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) := fun _ _ _ _ hx₁ hx₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridTranslateIso_symm_apply] at h₁ h₂ ⊢
  exact h (by omega) (by omega) h₁ h₂

/-- Lattice translation preserves `PaperLib.Combinatorics.Grid.IsRowConvex` in both directions. -/
lemma isRowConvex_map_gridTranslateIso (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsRowConvex P :=
  ⟨fun h ↦ map_gridTranslateIso_neg_cancel t P ▸ h.map_gridTranslateIso (-t),
    fun h ↦ h.map_gridTranslateIso t⟩

/-- Lattice translation preserves `PaperLib.Combinatorics.Grid.IsColConvex`. -/
lemma IsColConvex.map_gridTranslateIso {P : Finset (ℤ × ℤ)} (h : IsColConvex P) (t : ℤ × ℤ) :
    IsColConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) := fun _ _ _ _ hy₁ hy₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridTranslateIso_symm_apply] at h₁ h₂ ⊢
  exact h (by omega) (by omega) h₁ h₂

/-- Lattice translation preserves `PaperLib.Combinatorics.Grid.IsColConvex` in both directions. -/
lemma isColConvex_map_gridTranslateIso (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsColConvex P :=
  ⟨fun h ↦ map_gridTranslateIso_neg_cancel t P ▸ h.map_gridTranslateIso (-t),
    fun h ↦ h.map_gridTranslateIso t⟩

/-- Lattice translation preserves `PaperLib.Combinatorics.Grid.IsHVConvex`. -/
lemma isHVConvex_map_gridTranslateIso (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsHVConvex (P.map (gridTranslateIso t).toEquiv.toEmbedding) ↔ IsHVConvex P := by
  rw [isHVConvex_def, isHVConvex_def, isRowConvex_map_gridTranslateIso,
    isColConvex_map_gridTranslateIso]

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsRowConvex`. -/
lemma IsRowConvex.map_gridReflectXIso {P : Finset (ℤ × ℤ)} (h : IsRowConvex P) :
    IsRowConvex (P.map gridReflectXIso.toEquiv.toEmbedding) := fun _ _ _ _ hx₁ hx₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridReflectXIso_symm_apply] at h₁ h₂ ⊢
  exact h (by omega) (by omega) h₂ h₁

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsRowConvex` in both directions. -/
lemma isRowConvex_map_gridReflectXIso (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsRowConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridReflectXIso (by simp) P ▸ h.map_gridReflectXIso,
    IsRowConvex.map_gridReflectXIso⟩

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsColConvex`. -/
lemma IsColConvex.map_gridReflectXIso {P : Finset (ℤ × ℤ)} (h : IsColConvex P) :
    IsColConvex (P.map gridReflectXIso.toEquiv.toEmbedding) := fun _ _ _ _ hy₁ hy₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridReflectXIso_symm_apply] at h₁ h₂ ⊢
  exact h hy₁ hy₂ h₁ h₂

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsColConvex` in both directions. -/
lemma isColConvex_map_gridReflectXIso (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsColConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridReflectXIso (by simp) P ▸ h.map_gridReflectXIso,
    IsColConvex.map_gridReflectXIso⟩

/-- Horizontal reflection $(x, y) \mapsto (-x, y)$ preserves `IsHVConvex`. -/
lemma isHVConvex_map_gridReflectXIso (P : Finset (ℤ × ℤ)) :
    IsHVConvex (P.map gridReflectXIso.toEquiv.toEmbedding) ↔ IsHVConvex P := by
  rw [isHVConvex_def, isHVConvex_def, isRowConvex_map_gridReflectXIso,
    isColConvex_map_gridReflectXIso]

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsRowConvex`. -/
lemma IsRowConvex.map_gridReflectYIso {P : Finset (ℤ × ℤ)} (h : IsRowConvex P) :
    IsRowConvex (P.map gridReflectYIso.toEquiv.toEmbedding) := fun _ _ _ _ hx₁ hx₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridReflectYIso_symm_apply] at h₁ h₂ ⊢
  exact h hx₁ hx₂ h₁ h₂

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsRowConvex` in both directions. -/
lemma isRowConvex_map_gridReflectYIso (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsRowConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridReflectYIso (by simp) P ▸ h.map_gridReflectYIso,
    IsRowConvex.map_gridReflectYIso⟩

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsColConvex`. -/
lemma IsColConvex.map_gridReflectYIso {P : Finset (ℤ × ℤ)} (h : IsColConvex P) :
    IsColConvex (P.map gridReflectYIso.toEquiv.toEmbedding) := fun _ _ _ _ hy₁ hy₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridReflectYIso_symm_apply] at h₁ h₂ ⊢
  exact h (by omega) (by omega) h₂ h₁

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsColConvex` in both directions. -/
lemma isColConvex_map_gridReflectYIso (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsColConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridReflectYIso (by simp) P ▸ h.map_gridReflectYIso,
    IsColConvex.map_gridReflectYIso⟩

/-- Vertical reflection $(x, y) \mapsto (x, -y)$ preserves `IsHVConvex`. -/
lemma isHVConvex_map_gridReflectYIso (P : Finset (ℤ × ℤ)) :
    IsHVConvex (P.map gridReflectYIso.toEquiv.toEmbedding) ↔ IsHVConvex P := by
  rw [isHVConvex_def, isHVConvex_def, isRowConvex_map_gridReflectYIso,
    isColConvex_map_gridReflectYIso]

/-- Coordinate swap $(x, y) \mapsto (y, x)$ carries `IsColConvex` to `IsRowConvex`. -/
lemma IsColConvex.isRowConvex_map_gridSwapIso {P : Finset (ℤ × ℤ)} (h : IsColConvex P) :
    IsRowConvex (P.map gridSwapIso.toEquiv.toEmbedding) := fun _ _ _ _ hx₁ hx₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridSwapIso_symm_apply, Prod.swap_prod_mk] at *
  exact h hx₁ hx₂ h₁ h₂

/-- Coordinate swap $(x, y) \mapsto (y, x)$ carries `IsRowConvex` to `IsColConvex`. -/
lemma IsRowConvex.isColConvex_map_gridSwapIso {P : Finset (ℤ × ℤ)} (h : IsRowConvex P) :
    IsColConvex (P.map gridSwapIso.toEquiv.toEmbedding) := fun _ _ _ _ hy₁ hy₂ h₁ h₂ ↦ by
  rw [mem_map_gridIso_iff] at h₁ h₂ ⊢; simp only [gridSwapIso_symm_apply, Prod.swap_prod_mk] at *
  exact h hy₁ hy₂ h₁ h₂

/-- Coordinate swap $(x, y) \mapsto (y, x)$ exchanges `IsRowConvex` with `IsColConvex`. -/
lemma isRowConvex_map_gridSwapIso (P : Finset (ℤ × ℤ)) :
    IsRowConvex (P.map gridSwapIso.toEquiv.toEmbedding) ↔ IsColConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridSwapIso (by simp) P ▸ h.isColConvex_map_gridSwapIso,
    IsColConvex.isRowConvex_map_gridSwapIso⟩

/-- Coordinate swap $(x, y) \mapsto (y, x)$ exchanges `IsColConvex` with `IsRowConvex`. -/
lemma isColConvex_map_gridSwapIso (P : Finset (ℤ × ℤ)) :
    IsColConvex (P.map gridSwapIso.toEquiv.toEmbedding) ↔ IsRowConvex P :=
  ⟨fun h ↦ map_gridIso_self_cancel gridSwapIso (by simp) P ▸ h.isRowConvex_map_gridSwapIso,
    IsRowConvex.isColConvex_map_gridSwapIso⟩

/-- Coordinate swap $(x, y) \mapsto (y, x)$ preserves `IsHVConvex`. -/
lemma isHVConvex_map_gridSwapIso (P : Finset (ℤ × ℤ)) :
    IsHVConvex (P.map gridSwapIso.toEquiv.toEmbedding) ↔ IsHVConvex P := by
  rw [isHVConvex_def, isHVConvex_def, isRowConvex_map_gridSwapIso,
    isColConvex_map_gridSwapIso, and_comm]

/-- For every row-convex finite lattice configuration $P$, each nonempty row contributes exactly
two horizontal exposed boundary steps, so $|\partial_H P| = 2 |\pi_Y(P)|$. -/
theorem IsRowConvex.card_horizBoundary_eq {P : Finset (ℤ × ℤ)} (hRow : IsRowConvex P) :
    (horizBoundary P).card = 2 * (projY P).card := by
  refine le_antisymm ?_ (two_mul_card_projY_le_card_horizBoundary P)
  have hfib : horizBoundary P =
      (projY P).biUnion fun y ↦ (horizBoundary P).filter fun e ↦ e.1.2 = y := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun he ↦ ⟨e.1.2, mem_projY.mpr ⟨e.1.1,
      (mem_exposedBoundary.mp (Finset.mem_filter.mp (horizBoundary_def P ▸ he)).1).1⟩, he, rfl⟩,
      fun ⟨_, _, he, _⟩ ↦ he⟩
  rw [hfib]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun y hy ↦ ?_).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
  obtain ⟨x₀, hx₀⟩ := mem_projY.mp hy
  let S := (P.filter fun u ↦ u.2 = y).image Prod.fst
  have hS : S.Nonempty := ⟨x₀, Finset.mem_image.mpr ⟨(x₀, y),
    Finset.mem_filter.mpr ⟨hx₀, rfl⟩, rfl⟩⟩
  let xmin := S.min' hS; let xmax := S.max' hS
  have hxmin_mem : (xmin, y) ∈ P := by
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    obtain ⟨huP, huy⟩ := Finset.mem_filter.mp hu
    have hueq : u = (xmin, y) := Prod.ext hux huy; rwa [← hueq]
  have hxmax_mem : (xmax, y) ∈ P := by
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    obtain ⟨huP, huy⟩ := Finset.mem_filter.mp hu
    have hueq : u = (xmax, y) := Prod.ext hux huy; rwa [← hueq]
  have hsub : ((horizBoundary P).filter fun e ↦ e.1.2 = y) ⊆
      {((xmin, y), (xmin - 1, y)), ((xmax, y), (xmax + 1, y))} := by
    intro ⟨⟨x, y₁⟩, ⟨x', y₂⟩⟩ he
    obtain ⟨heH, hy₁⟩ := Finset.mem_filter.mp he; dsimp only at hy₁; subst hy₁
    rw [horizBoundary_def] at heH
    obtain ⟨heB, hy₂⟩ := Finset.mem_filter.mp heH; dsimp only at hy₂; subst hy₂
    obtain ⟨hxP, hx'P, hadj⟩ := mem_exposedBoundary.mp heB
    have hxS : x ∈ S := Finset.mem_image.mpr ⟨(x, y₁), Finset.mem_filter.mpr ⟨hxP, rfl⟩, rfl⟩
    have hmin_le := Finset.min'_le S x hxS; have hle_max := Finset.le_max' S x hxS
    have hadj' : (x - x').natAbs = 1 := by simpa [gridGraphZ2_adj] using hadj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases (by omega : x' = x - 1 ∨ x' = x + 1) with rfl | rfl
    · by_cases hxm : x = xmin
      · subst hxm; left; trivial
      · exact False.elim (hx'P (hRow (by omega) (by omega) hxmin_mem hxP))
    · by_cases hxm : x = xmax
      · subst hxm; right; trivial
      · exact False.elim (hx'P (hRow (by omega) (by omega) hxP hxmax_mem))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- For every column-convex finite lattice configuration $P$, each nonempty column contributes
exactly two vertical exposed boundary steps, so $|\partial_V P| = 2 |\pi_X(P)|$. -/
theorem IsColConvex.card_vertBoundary_eq {P : Finset (ℤ × ℤ)} (hCol : IsColConvex P) :
    (vertBoundary P).card = 2 * (projX P).card := by
  let Q := P.map gridSwapIso.toEquiv.toEmbedding
  have hproj : projY Q = projX P := by
    ext x; simp only [Q, mem_projY, mem_projX, mem_map_gridIso_iff, gridSwapIso_symm_apply,
      Prod.swap_prod_mk]
  have hcard : (vertBoundary P).card ≤ (horizBoundary Q).card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (e.1.swap, e.2.swap)) (fun e he ↦ ?_)
      fun _ _ _ _ h ↦ Prod.ext (Prod.swap_injective (Prod.mk.inj h).1)
        (Prod.swap_injective (Prod.mk.inj h).2)
    rw [vertBoundary_def] at he; obtain ⟨heB, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨huP, hwP, hadj⟩ := mem_exposedBoundary.mp heB; rw [horizBoundary_def]
    refine Finset.mem_filter.mpr ⟨mem_exposedBoundary.mpr ⟨?_, ?_,
      gridSwapIso.map_rel_iff.mpr hadj⟩, he1⟩ <;>
      rwa [mem_map_gridIso_iff, gridSwapIso_symm_apply, Prod.swap_swap]
  exact le_antisymm (hcard.trans_eq (hCol.isRowConvex_map_gridSwapIso.card_horizBoundary_eq.trans
    (by rw [hproj]))) (two_mul_card_projX_le_card_vertBoundary P)

/-- Every orthogonally convex finite lattice configuration $P \subseteq \mathbb{Z} \times
\mathbb{Z}$ attains the projection perimeter bound with equality:
$\mathrm{perim}(P) = 2(|\pi_X(P)| + |\pi_Y(P)|)$. -/
theorem IsHVConvex.polyominoPerimeter_eq {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P) :
    polyominoPerimeter P = 2 * ((projX P).card + (projY P).card) := by
  rw [polyominoPerimeter_eq_horizBoundary_add_vertBoundary, hHV.isRowConvex.card_horizBoundary_eq,
    hHV.isColConvex.card_vertBoundary_eq]; omega
end Convexity

/-! ### Exact $\ell_1$ shortest-path distance on `polyominoGraph` -/
section L1Isometry
/-- The planar $\ell_1$ (Manhattan) distance $|u_1 - v_1| + |u_2 - v_2|$ between two lattice points
$u, v \in \mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def gridL1Dist (u v : ℤ × ℤ) : ℕ := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

lemma gridL1Dist_def (u v : ℤ × ℤ) :
    gridL1Dist u v = (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := rfl

@[simp, grind =] lemma gridL1Dist_self (u : ℤ × ℤ) : gridL1Dist u u = 0 := by simp [gridL1Dist_def]

@[simp, grind =] lemma gridL1Dist_eq_zero {u v : ℤ × ℤ} : gridL1Dist u v = 0 ↔ u = v := by
  simp only [gridL1Dist_def, Prod.ext_iff]; omega

/-- Symmetry of the planar $\ell_1$ distance `PaperLib.Combinatorics.Grid.gridL1Dist`. -/
lemma gridL1Dist_comm (u v : ℤ × ℤ) : gridL1Dist u v = gridL1Dist v u := by
  simp only [gridL1Dist_def]; omega

/-- Triangle inequality for the planar $\ell_1$ distance
`PaperLib.Combinatorics.Grid.gridL1Dist`. -/
lemma gridL1Dist_triangle (u v w : ℤ × ℤ) :
    gridL1Dist u w ≤ gridL1Dist u v + gridL1Dist v w := by simp only [gridL1Dist_def]; omega

/-- Two lattice points are adjacent in `Combinatorics.Grid.gridGraphZ2` if and only if their
`PaperLib.Combinatorics.Grid.gridL1Dist` equals $1$. -/
lemma gridGraphZ2_adj_iff_gridL1Dist_eq_one {u v : ℤ × ℤ} :
    gridGraphZ2.Adj u v ↔ gridL1Dist u v = 1 := by rw [gridGraphZ2_adj, gridL1Dist_def]

@[simp, grind =] lemma gridL1Dist_add_right (u v t : ℤ × ℤ) :
    gridL1Dist (u + t) (v + t) = gridL1Dist u v := by
  simp only [gridL1Dist_def, Prod.fst_add, Prod.snd_add]; omega

@[simp, grind =] lemma gridL1Dist_add_left (t u v : ℤ × ℤ) :
    gridL1Dist (t + u) (t + v) = gridL1Dist u v := by
  simp only [gridL1Dist_def, Prod.fst_add, Prod.snd_add]; omega

@[simp, grind =] lemma gridL1Dist_neg_fst (x₁ y₁ x₂ y₂ : ℤ) :
    gridL1Dist (-x₁, y₁) (-x₂, y₂) = gridL1Dist (x₁, y₁) (x₂, y₂) := by
  simp only [gridL1Dist_def]; omega

@[simp, grind =] lemma gridL1Dist_neg_snd (x₁ y₁ x₂ y₂ : ℤ) :
    gridL1Dist (x₁, -y₁) (x₂, -y₂) = gridL1Dist (x₁, y₁) (x₂, y₂) := by
  simp only [gridL1Dist_def]; omega

@[simp, grind =] lemma gridL1Dist_swap (u v : ℤ × ℤ) : gridL1Dist u.swap v.swap = gridL1Dist u v :=
  by simp only [gridL1Dist_def, Prod.fst_swap, Prod.snd_swap]; omega

/-- Lattice translation `Combinatorics.Grid.gridTranslateIso` preserves `gridL1Dist`. -/
lemma gridL1Dist_gridTranslateIso (t u v : ℤ × ℤ) :
    gridL1Dist (gridTranslateIso t u) (gridTranslateIso t v) = gridL1Dist u v := by simp

/-- Horizontal reflection `Combinatorics.Grid.gridReflectXIso` preserves `gridL1Dist`. -/
lemma gridL1Dist_gridReflectXIso (u v : ℤ × ℤ) :
    gridL1Dist (gridReflectXIso u) (gridReflectXIso v) = gridL1Dist u v := by simp

/-- Vertical reflection `Combinatorics.Grid.gridReflectYIso` preserves `gridL1Dist`. -/
lemma gridL1Dist_gridReflectYIso (u v : ℤ × ℤ) :
    gridL1Dist (gridReflectYIso u) (gridReflectYIso v) = gridL1Dist u v := by simp

/-- Coordinate swap `Combinatorics.Grid.gridSwapIso` preserves
`PaperLib.Combinatorics.Grid.gridL1Dist`. -/
lemma gridL1Dist_gridSwapIso (u v : ℤ × ℤ) :
    gridL1Dist (gridSwapIso u) (gridSwapIso v) = gridL1Dist u v := by simp

/-- Every walk in `gridGraphZ2` has length at least `gridL1Dist` between its endpoints. -/
theorem gridL1Dist_le_walk_length_gridGraphZ2 {u v : ℤ × ℤ} (w : gridGraphZ2.Walk u v) :
    gridL1Dist u v ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hadj' := gridGraphZ2_adj_iff_gridL1Dist_eq_one.mp hadj
    exact (gridL1Dist_triangle a b c).trans
      ((Nat.add_le_add hadj'.le ih).trans_eq (by simp [Nat.add_comm]))

/-- **Walk Lower Bound**: for any finite lattice configuration $P \subseteq \mathbb{Z} \times
\mathbb{Z}$, every walk in `polyominoGraph P` has length at least `gridL1Dist`. -/
theorem gridL1Dist_le_walk_length {P : Finset (ℤ × ℤ)} {u v : P}
    (w : (polyominoGraph P).Walk u v) : gridL1Dist u.val v.val ≤ w.length := by
  simpa using gridL1Dist_le_walk_length_gridGraphZ2
    (w.map { toFun := Subtype.val, map_rel' := polyominoGraph_adj.mp })

/-- For any finite lattice configuration $P$, the extended shortest-path distance in
`Combinatorics.Grid.polyominoGraph` $P$ is bounded below by
`PaperLib.Combinatorics.Grid.gridL1Dist`. -/
theorem natCast_gridL1Dist_le_polyominoGraph_edist (P : Finset (ℤ × ℤ)) (u v : P) :
    (gridL1Dist u.val v.val : ℕ∞) ≤ (polyominoGraph P).edist u v :=
  le_iInf fun w ↦ Nat.cast_le.mpr (gridL1Dist_le_walk_length w)

private lemma exists_walk_length_map_iff (e : gridGraphZ2 ≃g gridGraphZ2)
    (P : Finset (ℤ × ℤ)) (u v : P) (k : ℕ) :
    (∃ w : (polyominoGraph (P.map e.toEquiv.toEmbedding)).Walk
        (polyominoGraphMapIso e P u) (polyominoGraphMapIso e P v), w.length = k) ↔
      ∃ w : (polyominoGraph P).Walk u v, w.length = k := by
  let φ := polyominoGraphMapIso e P
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v),
      by simpa using hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w.map φ.toHom, by simpa using hw⟩⟩

private lemma exists_horiz_walk_of_add {P : Finset (ℤ × ℤ)} (hRow : IsRowConvex P) :
    ∀ (k : ℕ) {x₁ x₂ y : ℤ}, x₁ + k = x₂ → ∀ (h₁ : (x₁, y) ∈ P) (h₂ : (x₂, y) ∈ P),
      ∃ w : (polyominoGraph P).Walk ⟨(x₁, y), h₁⟩ ⟨(x₂, y), h₂⟩, w.length = k
  | 0, x₁, x₂, _, hx, h₁, _ => by
    have hxeq : x₁ = x₂ := by omega
    subst hxeq; exact ⟨.nil, rfl⟩
  | k + 1, x₁, x₂, y, hx, h₁, h₂ => by
    have hmid : (x₁ + 1, y) ∈ P := hRow (by omega) (by omega) h₁ h₂
    have hadj : (polyominoGraph P).Adj ⟨(x₁, y), h₁⟩ ⟨(x₁ + 1, y), hmid⟩ :=
      polyominoGraph_adj.mpr (gridGraphZ2_adj_add_one_fst x₁ y)
    obtain ⟨w', hw'⟩ := exists_horiz_walk_of_add hRow k (by omega : (x₁ + 1) + k = x₂) hmid h₂
    exact ⟨.cons hadj w', by simp [hw']⟩

/-- In a row-convex configuration $P$, any two cells in the same row ($u_2 = v_2$) are joined in
`Combinatorics.Grid.polyominoGraph` $P$ by a horizontal walk of exact length
`PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
lemma IsRowConvex.exists_horiz_walk {P : Finset (ℤ × ℤ)} (hRow : IsRowConvex P) {u v : P}
    (hy : u.val.2 = v.val.2) : ∃ w : (polyominoGraph P).Walk u v, w.length =
        gridL1Dist u.val v.val := by
  rcases u with ⟨⟨x₁, y₁⟩, huP⟩; rcases v with ⟨⟨x₂, y₂⟩, hvP⟩
  dsimp only at hy; subst hy
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨w, hw⟩ := exists_horiz_walk_of_add hRow (x₂ - x₁).toNat (by omega) huP hvP
    exact ⟨w, hw.trans (by simp only [gridL1Dist_def]; omega)⟩
  · obtain ⟨w, hw⟩ := exists_horiz_walk_of_add hRow (x₁ - x₂).toNat (by omega) hvP huP
    exact ⟨w.reverse, (SimpleGraph.Walk.length_reverse w).trans
      (hw.trans (by simp only [gridL1Dist_def]; omega))⟩

/-- In a column-convex configuration $P$, any two cells in the same column ($u_1 = v_1$) are joined
in `Combinatorics.Grid.polyominoGraph` $P$ by a vertical walk of exact length
`PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
lemma IsColConvex.exists_vert_walk {P : Finset (ℤ × ℤ)} (hCol : IsColConvex P) {u v : P}
    (hx : u.val.1 = v.val.1) : ∃ w : (polyominoGraph P).Walk u v, w.length =
        gridL1Dist u.val v.val := by
  rw [← exists_walk_length_map_iff gridSwapIso P u v, ← gridL1Dist_gridSwapIso u.val v.val]
  exact hCol.isRowConvex_map_gridSwapIso.exists_horiz_walk hx

private lemma mem_support_cons_of_mem {V : Type*} {G : SimpleGraph V} {u v w z : V}
    (h : G.Adj u v) {p : G.Walk v w} (hz : z ∈ p.support) :
    z ∈ (SimpleGraph.Walk.cons h p).support := by
  rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u hz

private lemma exit_xMin {P : Finset (ℤ × ℤ)} {xMin : ℤ} {c b : P}
    (q : (polyominoGraph P).Walk c b) (hc : c.val.1 = xMin) (hb : xMin < b.val.1)
    (hge : ∀ z ∈ q.support, xMin ≤ z.val.1) :
    ∃ (d : P) (r : (polyominoGraph P).Walk d b),
      d.val.1 = xMin + 1 ∧ (c.val.2 - d.val.2).natAbs + 1 + r.length ≤ q.length := by
  induction q with
  | nil => omega
  | @cons c c₁ b hadj q₁ ih =>
    have hc₁_ge : xMin ≤ c₁.val.1 := hge c₁ (mem_support_cons_of_mem hadj q₁.start_mem_support)
    have hadj' : (c.val.1 - c₁.val.1).natAbs + (c.val.2 - c₁.val.2).natAbs = 1 := by
      rwa [polyominoGraph_adj, gridGraphZ2_adj] at hadj
    rcases (by omega : (c₁.val.1 = xMin + 1 ∧ c₁.val.2 = c.val.2) ∨
        (c₁.val.1 = xMin ∧ (c.val.2 - c₁.val.2).natAbs = 1)) with ⟨hc₁x, hc₁y⟩ | ⟨hc₁x, hc₁y⟩
    · exact ⟨c₁, q₁, hc₁x, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · obtain ⟨d, r, hd, hlen⟩ := ih hc₁x hb fun z hz ↦ hge z (mem_support_cons_of_mem hadj hz)
      exact ⟨d, r, hd, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma exists_shorter_walk_of_xMin {P : Finset (ℤ × ℤ)} (hCol : IsColConvex P)
    {xMin : ℤ} {a b : P} (p : (polyominoGraph P).Walk a b) (ha : xMin < a.val.1)
        (hb : xMin < b.val.1)
    (hge : ∀ z ∈ p.support, xMin ≤ z.val.1) (hhit : ∃ z ∈ p.support, z.val.1 = xMin) :
    ∃ p' : (polyominoGraph P).Walk a b, p'.length < p.length := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hzx⟩ := hhit; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; omega
  | @cons a c b hadj q ih =>
    have hc_ge : xMin ≤ c.val.1 := hge c (mem_support_cons_of_mem hadj q.start_mem_support)
    have hge_q : ∀ z ∈ q.support, xMin ≤ z.val.1 :=
        fun z hz ↦ hge z (mem_support_cons_of_mem hadj hz)
    rcases eq_or_lt_of_le hc_ge with hc_eq | hc_lt
    · have hadj' : (a.val.1 - c.val.1).natAbs + (a.val.2 - c.val.2).natAbs = 1 := by
        rwa [polyominoGraph_adj, gridGraphZ2_adj] at hadj
      have hax : a.val.1 = xMin + 1 := by omega
      have hay : a.val.2 = c.val.2 := by omega
      obtain ⟨d, r, hd, hlen⟩ := exit_xMin q hc_eq.symm hb hge_q
      obtain ⟨wVert, hwVert⟩ := hCol.exists_vert_walk (hax.trans hd.symm)
      refine ⟨wVert.append r, ?_⟩
      rw [SimpleGraph.Walk.length_append, hwVert, gridL1Dist_def, SimpleGraph.Walk.length_cons]
      omega
    · have hhit_q : ∃ z ∈ q.support, z.val.1 = xMin := by
        obtain ⟨z, hz, hzx⟩ := hhit; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ by subst h; omega) fun hz' ↦ ⟨z, hz', hzx⟩
      obtain ⟨q', hq'⟩ := ih hc_lt hb hge_q hhit_q
      exact ⟨.cons hadj q', by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private lemma fst_le_of_mem_support_of_min_walk {P : Finset (ℤ × ℤ)} (hCol : IsColConvex P)
    {u v : P} (hx : u.val.1 ≤ v.val.1) {w : (polyominoGraph P).Walk u v}
    (hmin : ∀ w' : (polyominoGraph P).Walk u v, w.length ≤ w'.length)
    {z : P} (hz : z ∈ w.support) : u.val.1 ≤ z.val.1 := by
  by_contra hlt; push Not at hlt; classical
  let S : Finset ℤ := w.support.toFinset.image fun t : P ↦ t.val.1
  have hS : S.Nonempty :=
    ⟨u.val.1, Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr w.start_mem_support, rfl⟩⟩
  let xMin : ℤ := S.min' hS
  have hge : ∀ t ∈ w.support, xMin ≤ t.val.1 := fun t ht ↦
    Finset.min'_le S t.val.1 (Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩)
  have hxMin_le_z := hge z hz
  have hhit : ∃ t ∈ w.support, t.val.1 = xMin := by
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨t, List.mem_toFinset.mp ht, htx⟩
  obtain ⟨w', hw'⟩ := exists_shorter_walk_of_xMin hCol w (by omega) (by omega) hge hhit
  exact absurd (hmin w') (by omega)

private lemma snd_le_of_mem_support_of_min_walk {P : Finset (ℤ × ℤ)} (hRow : IsRowConvex P)
    {u v : P} (hy : u.val.2 ≤ v.val.2) {w : (polyominoGraph P).Walk u v}
    (hmin : ∀ w' : (polyominoGraph P).Walk u v, w.length ≤ w'.length)
    {z : P} (hz : z ∈ w.support) : u.val.2 ≤ z.val.2 := by
  let φ := polyominoGraphMapIso gridSwapIso P
  let wQ := w.map φ.toHom
  have hminQ : ∀ wQ' : (polyominoGraph (P.map gridSwapIso.toEquiv.toEmbedding)).Walk (φ u) (φ v),
      wQ.length ≤ wQ'.length := fun wQ' ↦ by
    let wBack := (wQ'.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)
    simpa [wQ, wBack] using hmin wBack
  have hzQ : φ z ∈ wQ.support := by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hz
  exact fst_le_of_mem_support_of_min_walk hRow.isColConvex_map_gridSwapIso hy hminQ hzQ

private lemma exists_walk_length_eq_of_le_le {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P) :
    ∀ (k : ℕ) {u v : P}, (polyominoGraph P).Reachable u v →
      u.val.1 ≤ v.val.1 → u.val.2 ≤ v.val.2 → gridL1Dist u.val v.val = k →
      ∃ w : (polyominoGraph P).Walk u v, w.length = k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hr hx hy hk
    rcases eq_or_lt_of_le hx with hxeq | hxlt
    · obtain ⟨w, hw⟩ := hHV.isColConvex.exists_vert_walk hxeq; exact ⟨w, hw.trans hk⟩
    · rcases eq_or_lt_of_le hy with hyeq | hylt
      · obtain ⟨w, hw⟩ := hHV.isRowConvex.exists_horiz_walk hyeq; exact ⟨w, hw.trans hk⟩
      · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
        have hmin : ∀ w' : (polyominoGraph P).Walk u v, w.length ≤ w'.length := fun w' ↦
          hw ▸ SimpleGraph.dist_le w'
        cases w with
        | nil => omega
        | @cons _ u' _ hadj w₁ =>
          have hu'mem := mem_support_cons_of_mem hadj w₁.start_mem_support
          have hu'x := fst_le_of_mem_support_of_min_walk hHV.isColConvex hx hmin hu'mem
          have hu'y := snd_le_of_mem_support_of_min_walk hHV.isRowConvex hy hmin hu'mem
          have hadj' : (u.val.1 - u'.val.1).natAbs + (u.val.2 - u'.val.2).natAbs = 1 := by
            rwa [polyominoGraph_adj, gridGraphZ2_adj] at hadj
          have hk' : gridL1Dist u'.val v.val < k := by
            rw [← hk, gridL1Dist_def, gridL1Dist_def]; omega
          obtain ⟨w₂, hw₂⟩ := ih (gridL1Dist u'.val v.val) hk' ⟨w₁⟩ (by omega) (by omega) rfl
          refine ⟨.cons hadj w₂, ?_⟩
          rw [SimpleGraph.Walk.length_cons, hw₂, ← hk, gridL1Dist_def, gridL1Dist_def]; omega

private lemma exists_walk_length_eq_of_fst_le {P : Finset (ℤ × ℤ)} (hHV : IsHVConvex P)
    {u v : P} (hr : (polyominoGraph P).Reachable u v) (hx : u.val.1 ≤ v.val.1) :
    ∃ w : (polyominoGraph P).Walk u v, w.length = gridL1Dist u.val v.val := by
  rcases le_total u.val.2 v.val.2 with hy | hy
  · exact exists_walk_length_eq_of_le_le hHV (gridL1Dist u.val v.val) hr hx hy rfl
  · rw [← exists_walk_length_map_iff gridReflectYIso P u v, ← gridL1Dist_gridReflectYIso u.val
      v.val]
    exact exists_walk_length_eq_of_le_le ((isHVConvex_map_gridReflectYIso P).mpr hHV) _
      (hr.map (polyominoGraphMapIso gridReflectYIso P).toHom) hx (by simpa using hy) rfl

/-- Between any two cells in the same connected component of an orthogonally convex configuration
$P$, there exists a walk in `Combinatorics.Grid.polyominoGraph` $P$ of exact length
`PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem IsHVConvex.exists_walk_length_eq_gridL1Dist_of_reachable {P : Finset (ℤ × ℤ)}
    (hHV : IsHVConvex P) {u v : P} (hr : (polyominoGraph P).Reachable u v) :
    ∃ w : (polyominoGraph P).Walk u v, w.length = gridL1Dist u.val v.val := by
  rcases le_total u.val.1 v.val.1 with hx | hx
  · exact exists_walk_length_eq_of_fst_le hHV hr hx
  · rw [← exists_walk_length_map_iff gridReflectXIso P u v, ← gridL1Dist_gridReflectXIso u.val
      v.val]
    exact exists_walk_length_eq_of_fst_le ((isHVConvex_map_gridReflectXIso P).mpr hHV)
      (hr.map (polyominoGraphMapIso gridReflectXIso P).toHom) (by simpa using hx)

/-- **$\ell_1$ Geodesic Walk Theorem**: for every orthogonally convex polyomino $P$ and any two
cells $u, v \in P$, there exists a walk in `Combinatorics.Grid.polyominoGraph` $P$ of length equal
to `PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem IsHVConvex.exists_walk_length_eq_gridL1Dist {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) (u v : P) :
    ∃ w : (polyominoGraph P).Walk u v, w.length = gridL1Dist u.val v.val :=
  hHV.exists_walk_length_eq_gridL1Dist_of_reachable (hP.connected u v)

/-- **$\ell_1$ Extended-Distance Isometry**: for every orthogonally convex polyomino $P$, the
extended shortest-path distance in `Combinatorics.Grid.polyominoGraph` $P$ equals the planar
$\ell_1$ distance `PaperLib.Combinatorics.Grid.gridL1Dist`. -/
theorem IsHVConvex.polyominoGraph_edist_eq {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) (u v : P) :
    (polyominoGraph P).edist u v = (gridL1Dist u.val v.val : ℕ∞) := by
  refine le_antisymm ?_ (natCast_gridL1Dist_le_polyominoGraph_edist P u v)
  obtain ⟨w, hw⟩ := hHV.exists_walk_length_eq_gridL1Dist hP u v
  exact ((polyominoGraph P).edist_le w).trans_eq (by rw [hw])

/-- **$\ell_1$ Shortest-Path Isometry**: for every orthogonally convex polyomino $P$, the
shortest-path distance in `Combinatorics.Grid.polyominoGraph` $P$ equals the planar $\ell_1$
distance `PaperLib.Combinatorics.Grid.gridL1Dist`. -/
theorem IsHVConvex.polyominoGraph_dist_eq {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) (u v : P) :
    (polyominoGraph P).dist u v = gridL1Dist u.val v.val := by
  rw [SimpleGraph.dist, hHV.polyominoGraph_edist_eq hP u v, ENat.toNat_natCast]

/-- Between any two cells of an orthogonally convex polyomino $P$, there exists a simple path in
`Combinatorics.Grid.polyominoGraph` $P$ of length
`PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem IsHVConvex.exists_path_length_eq_gridL1Dist {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) (u v : P) :
    ∃ p : (polyominoGraph P).Walk u v, p.IsPath ∧ p.length = gridL1Dist u.val v.val := by
  obtain ⟨p, hp⟩ := hHV.exists_walk_length_eq_gridL1Dist hP u v
  exact ⟨p, p.isPath_of_length_eq_dist (hp.trans (hHV.polyominoGraph_dist_eq hP u v).symm), hp⟩
end L1Isometry

/-! ### Unary thermometer hypercube embedding -/
section ThermometerEmbedding
/-- Unary thermometer encoding of lattice points $v \in \mathbb{Z} \times \mathbb{Z}$ relative to a
lower-left anchor $(x_0, y_0)$ and dimensions $(W, H) \in \mathbb{N}^2$, assigning $W$ horizontal
threshold bits $x_0 + i < v_1$ followed by $H$ vertical threshold bits $y_0 + (i - W) < v_2$. -/
@[expose] def gridThermometerEmb (x₀ y₀ : ℤ) (W H : ℕ) (v : ℤ × ℤ) (i : Fin (W + H)) : Bool :=
  if (i : ℕ) < W then decide (x₀ + (i : ℕ) < v.1) else decide (y₀ + ((i : ℕ) - W) < v.2)

lemma gridThermometerEmb_def (x₀ y₀ : ℤ) (W H : ℕ) (v : ℤ × ℤ) :
    gridThermometerEmb x₀ y₀ W H v = fun i : Fin (W + H) ↦
      if (i : ℕ) < W then decide (x₀ + (i : ℕ) < v.1) else decide (y₀ + ((i : ℕ) - W) < v.2) :=
  rfl

lemma gridThermometerEmb_apply (x₀ y₀ : ℤ) (W H : ℕ) (v : ℤ × ℤ) (i : Fin (W + H)) :
    gridThermometerEmb x₀ y₀ W H v i =
      if (i : ℕ) < W then decide (x₀ + (i : ℕ) < v.1) else decide (y₀ + ((i : ℕ) - W) < v.2) :=
  rfl

@[simp, grind =] lemma gridThermometerEmb_castAdd (x₀ y₀ : ℤ) (W H : ℕ) (v : ℤ × ℤ) (j : Fin W) :
    gridThermometerEmb x₀ y₀ W H v (Fin.castAdd H j) = decide (x₀ + (j : ℕ) < v.1) := by
  simp [gridThermometerEmb_apply, j.isLt]

@[simp, grind =] lemma gridThermometerEmb_natAdd (x₀ y₀ : ℤ) (W H : ℕ) (v : ℤ × ℤ) (k : Fin H) :
    gridThermometerEmb x₀ y₀ W H v (Fin.natAdd W k) = decide (y₀ + (k : ℕ) < v.2) := by
  simp [gridThermometerEmb_apply]

private lemma sum_thermometer_diff :
    ∀ (L : ℕ) {m a b : ℤ}, m ≤ a → a ≤ m + L → m ≤ b → b ≤ m + L →
      (∑ j : Fin L, if decide (m + (j : ℕ) < a) ≠ decide (m + (j : ℕ) < b) then 1 else 0) =
        (a - b).natAbs
  | 0, _, _, _, ha₁, ha₂, hb₁, hb₂ => by
    simp only [Nat.cast_zero, add_zero] at ha₂ hb₂
    simp only [Finset.univ_eq_empty, Finset.sum_empty]; omega
  | L + 1, m, a, b, ha₁, ha₂, hb₁, hb₂ => by
    rw [Fin.sum_univ_castSucc]
    have hcongr :
        (∑ j : Fin L,
            if decide (m + (j.castSucc : ℕ) < a) ≠ decide (m + (j.castSucc : ℕ) < b)
            then 1 else 0) =
          ∑ j : Fin L,
            if decide (m + (j : ℕ) < min a (m + L)) ≠ decide (m + (j : ℕ) < min b (m + L))
            then 1 else 0 := Finset.sum_congr rfl fun j _ ↦ by
      have hj : (j : ℕ) < L := j.isLt
      have hja : (m + (j.castSucc : ℕ) < a) ↔ (m + (j : ℕ) < min a (m + L)) := by
        simp only [Fin.val_castSucc, lt_min_iff]; omega
      have hjb : (m + (j.castSucc : ℕ) < b) ↔ (m + (j : ℕ) < min b (m + L)) := by
        simp only [Fin.val_castSucc, lt_min_iff]; omega
      simp only [decide_eq_decide.mpr hja, decide_eq_decide.mpr hjb]
    rw [hcongr, sum_thermometer_diff L (le_min ha₁ (by omega)) (min_le_right _ _)
      (le_min hb₁ (by omega)) (min_le_right _ _)]
    simp only [Fin.val_last, ne_eq, decide_eq_decide]
    by_cases hlast : (m + L < a ↔ m + L < b) <;> simp only [hlast] <;> simp <;> omega

/-- **Unary Thermometer Distance Preservation**: for any two lattice points $u, v$ inside the
integer box $[x_0, x_0 + W] \times [y_0, y_0 + H]$, the Hamming distance between their thermometer
bitstrings equals `PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem hammingDist_gridThermometerEmb {x₀ y₀ : ℤ} {W H : ℕ} {u v : ℤ × ℤ}
    (hu : x₀ ≤ u.1 ∧ u.1 ≤ x₀ + W ∧ y₀ ≤ u.2 ∧ u.2 ≤ y₀ + H)
    (hv : x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) :
    hammingDist (gridThermometerEmb x₀ y₀ W H u) (gridThermometerEmb x₀ y₀ W H v) =
      gridL1Dist u v := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_add]
  simp only [gridThermometerEmb_castAdd, gridThermometerEmb_natAdd]
  rw [sum_thermometer_diff W hu.1 hu.2.1 hv.1 hv.2.1,
    sum_thermometer_diff H hu.2.2.1 hu.2.2.2 hv.2.2.1 hv.2.2.2, gridL1Dist_def]

/-- For any two lattice points $u, v$ inside $[x_0, x_0 + W] \times [y_0, y_0 + H]$, the extended
shortest-path distance between their thermometer encodings in `SimpleGraph.hypercubeGraph`
$(W + H)$ equals `PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem edist_hypercubeGraph_gridThermometerEmb {x₀ y₀ : ℤ} {W H : ℕ} {u v : ℤ × ℤ}
    (hu : x₀ ≤ u.1 ∧ u.1 ≤ x₀ + W ∧ y₀ ≤ u.2 ∧ u.2 ≤ y₀ + H)
    (hv : x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) :
    (SimpleGraph.hypercubeGraph (W + H)).edist
      (gridThermometerEmb x₀ y₀ W H u) (gridThermometerEmb x₀ y₀ W H v) =
      (gridL1Dist u v : ℕ∞) := by
  rw [SimpleGraph.edist_hypercubeGraph, hammingDist_gridThermometerEmb hu hv]

/-- For any two lattice points $u, v$ inside $[x_0, x_0 + W] \times [y_0, y_0 + H]$, the
shortest-path distance between their thermometer encodings in `SimpleGraph.hypercubeGraph`
$(W + H)$ equals `PaperLib.Combinatorics.Grid.gridL1Dist` $u$ $v$. -/
theorem dist_hypercubeGraph_gridThermometerEmb {x₀ y₀ : ℤ} {W H : ℕ} {u v : ℤ × ℤ}
    (hu : x₀ ≤ u.1 ∧ u.1 ≤ x₀ + W ∧ y₀ ≤ u.2 ∧ u.2 ≤ y₀ + H)
    (hv : x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) :
    (SimpleGraph.hypercubeGraph (W + H)).dist
      (gridThermometerEmb x₀ y₀ W H u) (gridThermometerEmb x₀ y₀ W H v) =
      gridL1Dist u v := by
  rw [SimpleGraph.dist_hypercubeGraph, hammingDist_gridThermometerEmb hu hv]

/-- `PaperLib.Combinatorics.Grid.gridThermometerEmb` induces a graph homomorphism from
`Combinatorics.Grid.polyominoGraph` $P$ to `SimpleGraph.hypercubeGraph` $(W + H)$ whenever $P$ lies
inside $[x_0, x_0 + W] \times [y_0, y_0 + H]$. -/
@[expose] def polyominoThermometerHom {P : Finset (ℤ × ℤ)} {x₀ y₀ : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) :
    polyominoGraph P →g SimpleGraph.hypercubeGraph (W + H) where
  toFun u := gridThermometerEmb x₀ y₀ W H u.val
  map_rel' {u v} hadj := by
    rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
      hammingDist_gridThermometerEmb (hBound u.val u.property) (hBound v.val v.property)]
    exact gridGraphZ2_adj_iff_gridL1Dist_eq_one.mp (polyominoGraph_adj.mp hadj)

@[simp, grind =] lemma polyominoThermometerHom_apply {P : Finset (ℤ × ℤ)} {x₀ y₀ : ℤ} {W H : ℕ}
    (hBound : ∀ v ∈ P, x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H) (u : P) :
    polyominoThermometerHom hBound u = gridThermometerEmb x₀ y₀ W H u.val := rfl

/-- Every finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is enclosed in a
bounding box $[x_0, x_0 + W] \times [y_0, y_0 + H]$ for some $x_0, y_0 \in \mathbb{Z}$ and
$W, H \in \mathbb{N}$. -/
lemma exists_bounding_box (P : Finset (ℤ × ℤ)) :
    ∃ (x₀ y₀ : ℤ) (W H : ℕ),
      ∀ v ∈ P, x₀ ≤ v.1 ∧ v.1 ≤ x₀ + W ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₀ + H := by
  by_cases hP : P.Nonempty
  · have hX : (projX P).Nonempty := projX_def P ▸ hP.image Prod.fst
    have hY : (projY P).Nonempty := projY_def P ▸ hP.image Prod.snd
    let x₀ := (projX P).min' hX; let x₁ := (projX P).max' hX
    let y₀ := (projY P).min' hY; let y₁ := (projY P).max' hY
    refine ⟨x₀, y₀, (x₁ - x₀).toNat, (y₁ - y₀).toNat, fun v hv ↦ ?_⟩
    have hx₀ := Finset.min'_le (projX P) v.1 (mem_projX.mpr ⟨v.2, hv⟩)
    have hx₁ := Finset.le_max' (projX P) v.1 (mem_projX.mpr ⟨v.2, hv⟩)
    have hy₀ := Finset.min'_le (projY P) v.2 (mem_projY.mpr ⟨v.1, hv⟩)
    have hy₁ := Finset.le_max' (projY P) v.2 (mem_projY.mpr ⟨v.1, hv⟩)
    refine ⟨hx₀, ?_, hy₀, ?_⟩ <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hP; subst hP
    exact ⟨0, 0, 0, 0, fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)⟩

/-- **Partial-Cube Hypercube Isometry**: every orthogonally convex polyomino $P$ embeds
isometrically into a finite-dimensional hypercube graph `SimpleGraph.hypercubeGraph` $d$. -/
theorem IsHVConvex.exists_hypercubeGraph_isometry {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) :
    ∃ (d : ℕ) (f : P → (Fin d → Bool)),
      ∀ u v : P,
        (polyominoGraph P).edist u v = (SimpleGraph.hypercubeGraph d).edist (f u) (f v) := by
  obtain ⟨x₀, y₀, W, H, hB⟩ := exists_bounding_box P
  exact ⟨W + H, fun u ↦ gridThermometerEmb x₀ y₀ W H u.val, fun u v ↦
    (hHV.polyominoGraph_edist_eq hP u v).trans
      (edist_hypercubeGraph_gridThermometerEmb (hB u.val u.property) (hB v.val v.property)).symm⟩
end ThermometerEmbedding

/-! ### Horizontal and vertical half-plane cut decomposition -/
section CutDecomposition
/-- Lower half-plane slice $\{v \in P \mid v_2 \le y\}$ determined by a horizontal cut line between
rows $y$ and $y + 1$. -/
@[expose] def horizLowerSet (P : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  P.filter fun v ↦ v.2 ≤ y

lemma horizLowerSet_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    horizLowerSet P y = P.filter fun v ↦ v.2 ≤ y := rfl

/-- Upper half-plane slice $\{v \in P \mid y < v_2\}$ determined by a horizontal cut line between
rows $y$ and $y + 1$. -/
@[expose] def horizUpperSet (P : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  P.filter fun v ↦ y < v.2

lemma horizUpperSet_def (P : Finset (ℤ × ℤ)) (y : ℤ) :
    horizUpperSet P y = P.filter fun v ↦ y < v.2 := rfl

/-- Left half-plane slice $\{v \in P \mid v_1 \le x\}$ determined by a vertical cut line between
columns $x$ and $x + 1$. -/
@[expose] def vertLeftSet (P : Finset (ℤ × ℤ)) (x : ℤ) : Finset (ℤ × ℤ) := P.filter fun v ↦ v.1 ≤ x

lemma vertLeftSet_def (P : Finset (ℤ × ℤ)) (x : ℤ) :
    vertLeftSet P x = P.filter fun v ↦ v.1 ≤ x := rfl

/-- Right half-plane slice $\{v \in P \mid x < v_1\}$ determined by a vertical cut line between
columns $x$ and $x + 1$. -/
@[expose] def vertRightSet (P : Finset (ℤ × ℤ)) (x : ℤ) : Finset (ℤ × ℤ) := P.filter fun v ↦ x < v.1

lemma vertRightSet_def (P : Finset (ℤ × ℤ)) (x : ℤ) :
    vertRightSet P x = P.filter fun v ↦ x < v.1 := rfl

@[simp, grind =] lemma mem_horizLowerSet {P : Finset (ℤ × ℤ)} {y : ℤ} {v : ℤ × ℤ} :
    v ∈ horizLowerSet P y ↔ v ∈ P ∧ v.2 ≤ y := Finset.mem_filter

@[simp, grind =] lemma mem_horizUpperSet {P : Finset (ℤ × ℤ)} {y : ℤ} {v : ℤ × ℤ} :
    v ∈ horizUpperSet P y ↔ v ∈ P ∧ y < v.2 := Finset.mem_filter

@[simp, grind =] lemma mem_vertLeftSet {P : Finset (ℤ × ℤ)} {x : ℤ} {v : ℤ × ℤ} :
    v ∈ vertLeftSet P x ↔ v ∈ P ∧ v.1 ≤ x := Finset.mem_filter

@[simp, grind =] lemma mem_vertRightSet {P : Finset (ℤ × ℤ)} {x : ℤ} {v : ℤ × ℤ} :
    v ∈ vertRightSet P x ↔ v ∈ P ∧ x < v.1 := Finset.mem_filter

/-- The lower and upper half-plane slices of $P$ at row $y$ are disjoint. -/
lemma disjoint_horizLowerSet_horizUpperSet (P : Finset (ℤ × ℤ)) (y : ℤ) :
    Disjoint (horizLowerSet P y) (horizUpperSet P y) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge (mem_horizLowerSet.mp h₁).2
    (mem_horizUpperSet.mp h₂).2

/-- The lower and upper half-plane slices of $P$ at row $y$ partition $P$. -/
lemma horizLowerSet_union_horizUpperSet (P : Finset (ℤ × ℤ)) (y : ℤ) :
    horizLowerSet P y ∪ horizUpperSet P y = P := by
  ext v; simp only [Finset.mem_union, mem_horizLowerSet, mem_horizUpperSet]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ (le_or_gt v.2 y).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩

/-- Complementary cardinality identity $|L_y(P)| + |U_y(P)| = |P|$ for horizontal cuts. -/
theorem card_horizLowerSet_add_card_horizUpperSet (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (horizLowerSet P y).card + (horizUpperSet P y).card = P.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_horizLowerSet_horizUpperSet P y),
    horizLowerSet_union_horizUpperSet]

/-- The upper slice cardinality equals $|P| - |L_y(P)|$. -/
lemma card_horizUpperSet_eq_sub (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (horizUpperSet P y).card = P.card - (horizLowerSet P y).card := by
  have h := card_horizLowerSet_add_card_horizUpperSet P y; omega

/-- The lower slice cardinality equals $|P| - |U_y(P)|$. -/
lemma card_horizLowerSet_eq_sub (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (horizLowerSet P y).card = P.card - (horizUpperSet P y).card := by
  have h := card_horizLowerSet_add_card_horizUpperSet P y; omega

/-- The left and right half-plane slices of $P$ at column $x$ are disjoint. -/
lemma disjoint_vertLeftSet_vertRightSet (P : Finset (ℤ × ℤ)) (x : ℤ) :
    Disjoint (vertLeftSet P x) (vertRightSet P x) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge (mem_vertLeftSet.mp h₁).2
    (mem_vertRightSet.mp h₂).2

/-- The left and right half-plane slices of $P$ at column $x$ partition $P$. -/
lemma vertLeftSet_union_vertRightSet (P : Finset (ℤ × ℤ)) (x : ℤ) :
    vertLeftSet P x ∪ vertRightSet P x = P := by
  ext v; simp only [Finset.mem_union, mem_vertLeftSet, mem_vertRightSet]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ (le_or_gt v.1 x).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩

/-- Complementary cardinality identity $|V^{\le}_x(P)| + |V^{>}_x(P)| = |P|$ for vertical cuts. -/
theorem card_vertLeftSet_add_card_vertRightSet (P : Finset (ℤ × ℤ)) (x : ℤ) :
    (vertLeftSet P x).card + (vertRightSet P x).card = P.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_vertLeftSet_vertRightSet P x),
    vertLeftSet_union_vertRightSet]

/-- The right slice cardinality equals $|P| - |V^{\le}_x(P)|$. -/
lemma card_vertRightSet_eq_sub (P : Finset (ℤ × ℤ)) (x : ℤ) :
    (vertRightSet P x).card = P.card - (vertLeftSet P x).card := by
  have h := card_vertLeftSet_add_card_vertRightSet P x; omega

/-- The left slice cardinality equals $|P| - |V^{>}_x(P)|$. -/
lemma card_vertLeftSet_eq_sub (P : Finset (ℤ × ℤ)) (x : ℤ) :
    (vertLeftSet P x).card = P.card - (vertRightSet P x).card := by
  have h := card_vertLeftSet_add_card_vertRightSet P x; omega

/-- Horizontal thermometer coordinate $j$ takes value `false` on `vertLeftSet` at $x_0 + j$. -/
lemma filter_gridThermometerEmb_castAdd_false (P : Finset (ℤ × ℤ)) (x₀ y₀ : ℤ) (W H : ℕ)
    (j : Fin W) : (P.filter fun v ↦ gridThermometerEmb x₀ y₀ W H v (Fin.castAdd H j) = false) =
      vertLeftSet P (x₀ + (j : ℕ)) := by ext v; simp [mem_vertLeftSet]

/-- Horizontal thermometer coordinate $j$ takes value `true` on `vertRightSet` at $x_0 + j$. -/
lemma filter_gridThermometerEmb_castAdd_true (P : Finset (ℤ × ℤ)) (x₀ y₀ : ℤ) (W H : ℕ)
    (j : Fin W) : (P.filter fun v ↦ gridThermometerEmb x₀ y₀ W H v (Fin.castAdd H j) = true) =
      vertRightSet P (x₀ + (j : ℕ)) := by ext v; simp [mem_vertRightSet]

/-- Vertical thermometer coordinate $k$ takes value `false` on `horizLowerSet` at $y_0 + k$. -/
lemma filter_gridThermometerEmb_natAdd_false (P : Finset (ℤ × ℤ)) (x₀ y₀ : ℤ) (W H : ℕ)
    (k : Fin H) : (P.filter fun v ↦ gridThermometerEmb x₀ y₀ W H v (Fin.natAdd W k) = false) =
      horizLowerSet P (y₀ + (k : ℕ)) := by ext v; simp [mem_horizLowerSet]

/-- Vertical thermometer coordinate $k$ takes value `true` on `horizUpperSet` at $y_0 + k$. -/
lemma filter_gridThermometerEmb_natAdd_true (P : Finset (ℤ × ℤ)) (x₀ y₀ : ℤ) (W H : ℕ)
    (k : Fin H) : (P.filter fun v ↦ gridThermometerEmb x₀ y₀ W H v (Fin.natAdd W k) = true) =
      horizUpperSet P (y₀ + (k : ℕ)) := by ext v; simp [mem_horizUpperSet]

private lemma natAbs_sub_eq_sum_Ico {m M a b : ℤ} (ha₁ : m ≤ a) (ha₂ : a ≤ M)
    (hb₁ : m ≤ b) (hb₂ : b ≤ M) : (a - b).natAbs = ∑ t ∈ Finset.Ico m M,
      ((if a ≤ t ∧ t < b then 1 else 0) + (if b ≤ t ∧ t < a then 1 else 0)) := by
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
  rcases le_or_gt a b with hab | hab
  · have h₁ : ((Finset.Ico m M).filter fun t ↦ a ≤ t ∧ t < b) = Finset.Ico a b := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have h₂ : ((Finset.Ico m M).filter fun t ↦ b ≤ t ∧ t < a) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [h₁, h₂, Finset.card_empty, add_zero, Int.card_Ico]; omega
  · have h₁ : ((Finset.Ico m M).filter fun t ↦ a ≤ t ∧ t < b) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    have h₂ : ((Finset.Ico m M).filter fun t ↦ b ≤ t ∧ t < a) = Finset.Ico b a := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [h₁, h₂, Finset.card_empty, zero_add, Int.card_Ico]; omega

private lemma sum_coord_natAbs_eq_two_mul_sum_Ico (P : Finset (ℤ × ℤ))
    (coord : (ℤ × ℤ) → ℤ) (m M : ℤ) (hBound : ∀ v ∈ P, m ≤ coord v ∧ coord v ≤ M) :
    (∑ u ∈ P, ∑ v ∈ P, (coord u - coord v).natAbs) = 2 * ∑ t ∈ Finset.Ico m M,
      (P.filter fun v ↦ coord v ≤ t).card * (P.filter fun v ↦ t < coord v).card := by
  have hswap : ∀ t : ℤ, (∑ u ∈ P, ∑ v ∈ P, ((if coord u ≤ t ∧ t < coord v then 1 else 0) +
      (if coord v ≤ t ∧ t < coord u then 1 else 0))) =
      2 * ((P.filter fun v ↦ coord v ≤ t).card * (P.filter fun v ↦ t < coord v).card) := fun t ↦ by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := P) (t := P)
      (f := fun u v ↦ if coord v ≤ t ∧ t < coord u then 1 else 0), ← two_mul]; congr 1
    have hprod : ∀ u v : ℤ × ℤ, (if coord u ≤ t ∧ t < coord v then (1 : ℕ) else 0) =
        (if coord u ≤ t then 1 else 0) * (if t < coord v then 1 else 0) := fun u v ↦ by
      by_cases h1 : coord u ≤ t <;> by_cases h2 : t < coord v <;> simp [h1, h2]
    simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.card_filter]
  calc ∑ u ∈ P, ∑ v ∈ P, (coord u - coord v).natAbs
      = ∑ u ∈ P, ∑ v ∈ P, ∑ t ∈ Finset.Ico m M, ((if coord u ≤ t ∧ t < coord v then 1 else 0) +
          (if coord v ≤ t ∧ t < coord u then 1 else 0)) :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
          natAbs_sub_eq_sum_Ico (hBound u hu).1 (hBound u hu).2 (hBound v hv).1 (hBound v hv).2
    _ = ∑ u ∈ P, ∑ t ∈ Finset.Ico m M, ∑ v ∈ P, ((if coord u ≤ t ∧ t < coord v then 1 else 0) +
          (if coord v ≤ t ∧ t < coord u then 1 else 0)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t ∈ Finset.Ico m M, ∑ u ∈ P, ∑ v ∈ P, ((if coord u ≤ t ∧ t < coord v then 1 else 0) +
          (if coord v ≤ t ∧ t < coord u then 1 else 0)) := Finset.sum_comm
    _ = ∑ t ∈ Finset.Ico m M,
          2 * ((P.filter fun v ↦ coord v ≤ t).card * (P.filter fun v ↦ t < coord v).card) :=
        Finset.sum_congr rfl fun t _ ↦ hswap t
    _ = 2 * ∑ t ∈ Finset.Ico m M,
          (P.filter fun v ↦ coord v ≤ t).card * (P.filter fun v ↦ t < coord v).card :=
        (Finset.mul_sum _ _ _).symm

/-- **Double-Sum $\ell_1$ Cut Decomposition**: for any finite lattice configuration $P \subseteq
[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$, the ordered double sum of planar $\ell_1$
distances over $P \times P$ equals twice the sum of horizontal and vertical half-plane cut products.
-/
theorem sum_gridL1Dist_eq_two_mul_cut_sum (P : Finset (ℤ × ℤ)) (xMin xMax yMin yMax : ℤ)
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMax ∧ yMin ≤ v.2 ∧ v.2 ≤ yMax) :
    ∑ u ∈ P, ∑ v ∈ P, gridL1Dist u v =
      2 * ((∑ y ∈ Finset.Ico yMin yMax, (horizLowerSet P y).card * (horizUpperSet P y).card) +
        (∑ x ∈ Finset.Ico xMin xMax, (vertLeftSet P x).card * (vertRightSet P x).card)) := by
  simp_rw [gridL1Dist_def, Finset.sum_add_distrib]
  have hx := sum_coord_natAbs_eq_two_mul_sum_Ico P Prod.fst xMin xMax
    fun v hv ↦ ⟨(hBound v hv).1, (hBound v hv).2.1⟩
  have hy := sum_coord_natAbs_eq_two_mul_sum_Ico P Prod.snd yMin yMax
    fun v hv ↦ ⟨(hBound v hv).2.2.1, (hBound v hv).2.2.2⟩
  rw [hx, hy]; simp only [horizLowerSet_def, horizUpperSet_def, vertLeftSet_def, vertRightSet_def]
  omega

/-- For any orthogonally convex polyomino $P \subseteq [x_{\min}, x_{\max}] \times
[y_{\min}, y_{\max}]$, the ordered double sum of shortest-path distances in `polyominoGraph P`
equals twice the sum of horizontal and vertical half-plane cut products. -/
theorem IsHVConvex.sum_polyominoGraph_dist_eq_two_mul_cut_sum {P : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hHV : IsHVConvex P) (xMin xMax yMin yMax : ℤ)
    (hBound : ∀ v ∈ P, xMin ≤ v.1 ∧ v.1 ≤ xMax ∧ yMin ≤ v.2 ∧ v.2 ≤ yMax) :
    ∑ u : P, ∑ v : P, (polyominoGraph P).dist u v =
      2 * ((∑ y ∈ Finset.Ico yMin yMax, (horizLowerSet P y).card * (horizUpperSet P y).card) +
        (∑ x ∈ Finset.Ico xMin xMax, (vertLeftSet P x).card * (vertRightSet P x).card)) := by
  simp_rw [hHV.polyominoGraph_dist_eq hP, Finset.univ_eq_attach, Finset.sum_attach]
  rw [Finset.sum_attach P fun u ↦ ∑ v ∈ P, gridL1Dist u v]
  exact sum_gridL1Dist_eq_two_mul_cut_sum P xMin xMax yMin yMax hBound
end CutDecomposition

/-! ### Positive and negative benchmark witnesses -/
section Witnesses
/-- The $2 \times 2$ unit square polyomino $\{(0, 0), (1, 0), (0, 1), (1, 1)\}$. -/
@[expose] def unitSquare2x2 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

lemma unitSquare2x2_def : unitSquare2x2 = {(0, 0), (1, 0), (0, 1), (1, 1)} := rfl

@[simp, grind =] lemma card_unitSquare2x2 : unitSquare2x2.card = 4 := by decide

/-- The $2 \times 2$ unit square `PaperLib.Combinatorics.Grid.unitSquare2x2` is a polyomino. -/
theorem isPolyomino_unitSquare2x2 : IsPolyomino unitSquare2x2 := by
  have h₁ : IsPolyomino {(0, 1), (1, 1)} :=
    (isPolyomino_singleton (1, 1)).insert_of_adj (Finset.mem_singleton_self _) (by simp)
  have h₂ : IsPolyomino {(1, 0), (0, 1), (1, 1)} :=
    h₁.insert_of_adj (by simp : (1, 1) ∈ ({(0, 1), (1, 1)} : Finset (ℤ × ℤ))) (by simp)
  exact h₂.insert_of_adj (by simp : (1, 0) ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)))
    (by simp)

/-- The $2 \times 2$ unit square `PaperLib.Combinatorics.Grid.unitSquare2x2` is orthogonally
convex. -/
theorem isHVConvex_unitSquare2x2 : IsHVConvex unitSquare2x2 := by
  have heq : unitSquare2x2 = Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 := by
    ext ⟨x, y⟩; simp only [unitSquare2x2_def, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Finset.mem_product, Finset.mem_Icc]; omega
  exact heq ▸ isHVConvex_Icc_product 0 1 0 1

/-- The five-cell C-pentomino $\{(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)\}$, which is row-convex and
connected but not column-convex. -/
@[expose] def cShapeFive : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)}

lemma cShapeFive_def : cShapeFive = {(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)} := rfl

@[simp, grind =] lemma card_cShapeFive : cShapeFive.card = 5 := by decide

/-- Membership of $(1, 0)$ in `PaperLib.Combinatorics.Grid.cShapeFive`. -/
lemma mem_cShapeFive_one_zero : ((1 : ℤ), (0 : ℤ)) ∈ cShapeFive := by simp [cShapeFive_def]

/-- Membership of $(1, 2)$ in `PaperLib.Combinatorics.Grid.cShapeFive`. -/
lemma mem_cShapeFive_one_two : ((1 : ℤ), (2 : ℤ)) ∈ cShapeFive := by simp [cShapeFive_def]

/-- The five-cell C-pentomino `PaperLib.Combinatorics.Grid.cShapeFive` is a polyomino. -/
theorem isPolyomino_cShapeFive : IsPolyomino cShapeFive := by
  have h₁ : IsPolyomino {(0, 2), (1, 2)} :=
    (isPolyomino_singleton (1, 2)).insert_of_adj (Finset.mem_singleton_self _) (by simp)
  have h₂ : IsPolyomino {(0, 1), (0, 2), (1, 2)} :=
    h₁.insert_of_adj (by simp : (0, 2) ∈ ({(0, 2), (1, 2)} : Finset (ℤ × ℤ))) (by simp)
  have h₃ : IsPolyomino {(0, 0), (0, 1), (0, 2), (1, 2)} :=
    h₂.insert_of_adj (by simp : (0, 1) ∈ ({(0, 1), (0, 2), (1, 2)} : Finset (ℤ × ℤ))) (by simp)
  have h₄ : IsPolyomino {(1, 0), (0, 0), (0, 1), (0, 2), (1, 2)} :=
    h₃.insert_of_adj (by simp : (0, 0) ∈ ({(0, 0), (0, 1), (0, 2), (1, 2)} : Finset (ℤ × ℤ)))
      (by simp)
  rwa [cShapeFive_def, Finset.insert_comm]

/-- The five-cell C-pentomino `PaperLib.Combinatorics.Grid.cShapeFive` is row-convex. -/
theorem isRowConvex_cShapeFive : IsRowConvex cShapeFive := by
  rw [isRowConvex_iff]; intro x₁ x x₂ y hx₁ hx₂ h₁ h₂
  simp only [cShapeFive_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂ ⊢
  omega

/-- The pentomino `cShapeFive` fails column convexity since $(1, 1) \notin \text{cShapeFive}$. -/
theorem not_isColConvex_cShapeFive : ¬ IsColConvex cShapeFive := fun hCol ↦ by
  have hmem := hCol (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) ≤ 2)
    mem_cShapeFive_one_zero mem_cShapeFive_one_two
  simp [cShapeFive_def] at hmem

/-- The five-cell C-pentomino `PaperLib.Combinatorics.Grid.cShapeFive` is not orthogonally
convex. -/
theorem not_isHVConvex_cShapeFive : ¬ IsHVConvex cShapeFive :=
  fun hHV ↦ not_isColConvex_cShapeFive hHV.isColConvex

/-- In `cShapeFive`, the shortest-path distance between $(1, 0)$ and $(1, 2)$ equals $4$. -/
theorem polyominoGraph_dist_cShapeFive_eq_four :
    (polyominoGraph cShapeFive).dist ⟨(1, 0), mem_cShapeFive_one_zero⟩
      ⟨(1, 2), mem_cShapeFive_one_two⟩ = 4 := by
  let u₀ : cShapeFive := ⟨(1, 0), mem_cShapeFive_one_zero⟩
  let u₁ : cShapeFive := ⟨(0, 0), by simp [cShapeFive_def]⟩
  let u₂ : cShapeFive := ⟨(0, 1), by simp [cShapeFive_def]⟩
  let u₃ : cShapeFive := ⟨(0, 2), by simp [cShapeFive_def]⟩
  let u₄ : cShapeFive := ⟨(1, 2), mem_cShapeFive_one_two⟩
  refine le_antisymm ?_ ?_
  · have h01 : (polyominoGraph cShapeFive).Adj u₀ u₁ := by decide
    have h12 : (polyominoGraph cShapeFive).Adj u₁ u₂ := by decide
    have h23 : (polyominoGraph cShapeFive).Adj u₂ u₃ := by decide
    have h34 : (polyominoGraph cShapeFive).Adj u₃ u₄ := by decide
    exact ((polyominoGraph cShapeFive).dist_le
      (.cons h01 (.cons h12 (.cons h23 (.cons h34 .nil))))).trans_eq rfl
  · obtain ⟨w, hw⟩ := isPolyomino_cShapeFive.connected.exists_walk_length_eq_dist u₀ u₄
    rw [← hw]; generalize hstart : u₀ = a at w
    cases w with
    | nil => have hne : (0 : ℤ) = 2 := congrArg (fun z : cShapeFive ↦ z.val.2) hstart; omega
    | @cons _ z _ hadj w' =>
      rw [← hstart, polyominoGraph_adj, gridGraphZ2_adj] at hadj; dsimp only [u₀] at hadj
      have hz : z.val = (0, 0) := by
        have hzmem := z.property
        simp only [cShapeFive_def, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hzmem ⊢
        omega
      have hlen := gridL1Dist_le_walk_length w'
      rw [hz] at hlen; simp only [u₄, gridL1Dist_def, SimpleGraph.Walk.length_cons] at hlen ⊢; omega

/-- Without column convexity, the shortest-path distance in `polyominoGraph cShapeFive` between
$(1, 0)$ and $(1, 2)$ strictly exceeds `gridL1Dist (1, 0) (1, 2)`. -/
theorem polyominoGraph_dist_cShapeFive_ne_gridL1Dist :
    (polyominoGraph cShapeFive).dist ⟨(1, 0), mem_cShapeFive_one_zero⟩
      ⟨(1, 2), mem_cShapeFive_one_two⟩ ≠ gridL1Dist (1, 0) (1, 2) := by
  rw [polyominoGraph_dist_cShapeFive_eq_four, gridL1Dist_def]; decide
end Witnesses


end PaperLib.Combinatorics.Grid
