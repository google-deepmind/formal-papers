module

public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.BoardTiling.Counting
public import PaperLib.Combinatorics.Grid.Polyomino

/-!
# Planar Lattice Domino Tilings and the `2 × n` Strip Correspondence

Planar lattice dominoes on `ℤ × ℤ` (built on `Combinatorics.Grid.gridGraphZ2`), domino tilings of
finite lattice regions represented as `Finpartition R`, horizontal-pair locking on the `2 × n`
strip `stripBoard n := ({1, 2} : Finset ℤ) ×ˢ Finset.Icc (1 : ℤ) n`, and the canonical
tile-intersection-preserving bijection with `{1, 2}`-board tilings of `Finset.Icc 1 n`.

## Main declarations

- `Combinatorics.Grid.IsDomino`, `Combinatorics.Grid.isDomino_pair_iff`,
  `Combinatorics.Grid.IsDomino.card_eq_two`, `Combinatorics.Grid.IsDomino.isPolyomino`:
  planar lattice dominoes as unit-adjacent pairs in `Combinatorics.Grid.gridGraphZ2`.
- `Combinatorics.Grid.stripBoard`, `Combinatorics.Grid.vertDomino`,
  `Combinatorics.Grid.horizDomino`, `Combinatorics.Grid.isDomino_subset_stripBoard_iff`:
  the `2 × n` strip board, vertical and horizontal strip dominoes, and their exact classification.
- `Finpartition.IsDominoTiling`, `Finpartition.dominoTilings`,
  `Finpartition.IsDominoTiling.even_card_region`: domino tilings of finite lattice regions and the
  even-cardinality obstruction.
- `Finpartition.horizDomino_one_mem_parts_iff_two`: horizontal-pair locking on `stripBoard n`.
- `Finpartition.dominoStripToBoardTiling`, `Finpartition.boardTilingToDominoStrip`,
  `Finpartition.dominoStripEquivBoardTiling`,
  `Finpartition.inter_parts_dominoStripToBoardTiling_nonempty_iff`,
  `Finpartition.card_dominoTilings_stripBoard_eq_card_boardTilings`,
  `Finpartition.card_dominoTilings_stripBoard_filter_vertDomino`,
  `Finpartition.card_dominoTilings_stripBoard_eq_fib`: canonical bijection with `{1, 2}`-board
  tilings of `[n]`, exact tile-sharing equivalence, and Fibonacci count.

## References

* Gaurav Bhatnagar, Archna Kumari, Michael J. Schlosser, *A weighted extension of Fibonacci
  numbers*, arXiv:2301.08016 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics.Grid

/-! ### Planar Lattice Dominoes -/

section PlanarDomino

/-- A finite subset `D ⊆ ℤ × ℤ` is a planar lattice domino if `D = {u, v}` for two unit
`ℓ₁`-adjacent cells `u, v` in `Combinatorics.Grid.gridGraphZ2`. -/
def IsDomino (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ u v : ℤ × ℤ, gridGraphZ2.Adj u v ∧ D = {u, v}

/-- Definitional unfolding of `Combinatorics.Grid.IsDomino`. -/
theorem isDomino_def (D : Finset (ℤ × ℤ)) :
    IsDomino D = ∃ u v : ℤ × ℤ, gridGraphZ2.Adj u v ∧ D = {u, v} := by rfl

/-- Characterization of `Combinatorics.Grid.IsDomino` as a unit-adjacent pair. -/
theorem isDomino_iff {D : Finset (ℤ × ℤ)} :
    IsDomino D ↔ ∃ u v : ℤ × ℤ, gridGraphZ2.Adj u v ∧ D = {u, v} := by rfl

/-- Every planar lattice domino is nonempty. -/
theorem IsDomino.nonempty {D : Finset (ℤ × ℤ)} (hD : IsDomino D) : D.Nonempty := by
  rcases hD with ⟨u, _, _, rfl⟩; exact ⟨u, Finset.mem_insert_self u _⟩

/-- Every planar lattice domino has cardinality `2`. -/
theorem IsDomino.card_eq_two {D : Finset (ℤ × ℤ)} (hD : IsDomino D) : #D = 2 := by
  rcases hD with ⟨u, v, hadj, rfl⟩; exact Finset.card_pair hadj.ne

/-- A two-element set `{u, v}` is a planar lattice domino iff `u` and `v` are adjacent in
`Combinatorics.Grid.gridGraphZ2`. -/
theorem isDomino_pair_iff {u v : ℤ × ℤ} :
    IsDomino ({u, v} : Finset (ℤ × ℤ)) ↔ gridGraphZ2.Adj u v := by
  refine ⟨fun ⟨a, b, hadj, hEq⟩ ↦ ?_, fun hadj ↦ ⟨u, v, hadj, rfl⟩⟩
  have hu : u = a ∨ u = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_self u {v} : u ∈ ({a, b} : Finset (ℤ × ℤ)))
  have hv : v = a ∨ v = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) : v ∈ ({a, b} : Finset (ℤ × ℤ)))
  have huv : u ≠ v := fun h ↦ by
    have hcard : #({u, v} : Finset (ℤ × ℤ)) = 2 := hEq ▸ Finset.card_pair hadj.ne
    rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact hadj
  · exact hadj.symm
  · exact (huv rfl).elim

/-- Every planar lattice domino is a connected polyomino. -/
theorem IsDomino.isPolyomino {D : Finset (ℤ × ℤ)} (hD : IsDomino D) : IsPolyomino D := by
  rcases hD with ⟨u, v, hadj, rfl⟩
  rw [isPolyomino_iff]
  have : Nonempty ({u, v} : Finset (ℤ × ℤ)) := ⟨⟨u, Finset.mem_insert_self u {v}⟩⟩
  refine ⟨⟨u, Finset.mem_insert_self u {v}⟩, ⟨fun x y ↦ ?_⟩⟩
  by_cases hxy : x = y
  · exact hxy ▸ SimpleGraph.Reachable.refl x
  · apply SimpleGraph.Adj.reachable; rw [polyominoGraph_adj]
    have hx : x.val = u ∨ x.val = v := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using x.property
    have hy : y.val = u ∨ y.val = v := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using y.property
    rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
    · exact (hxy (Subtype.ext (hx'.trans hy'.symm))).elim
    · rwa [hx', hy']
    · rw [hx', hy']; exact hadj.symm
    · exact (hxy (Subtype.ext (hx'.trans hy'.symm))).elim

/-- Every planar lattice domino is a `2`-omino. -/
theorem IsDomino.isNOmino {D : Finset (ℤ × ℤ)} (hD : IsDomino D) : IsNOmino 2 D :=
  isNOmino_iff.mpr ⟨hD.isPolyomino, hD.card_eq_two⟩

/-- The diagonal pair `{(0, 0), (1, 1)}` is not a planar lattice domino. -/
theorem not_isDomino_diag : ¬ IsDomino ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  rw [isDomino_pair_iff, gridGraphZ2_adj]; decide

end PlanarDomino

/-! ### The `2 × n` Strip Board and Strip Dominoes -/

section StripBoard

/-- The `2 × n` planar lattice strip `{1, 2} × [1, n]` in `ℤ × ℤ`. -/
def stripBoard (n : ℕ) : Finset (ℤ × ℤ) :=
  ({1, 2} : Finset ℤ) ×ˢ Finset.Icc (1 : ℤ) n

/-- Definitional unfolding of `Combinatorics.Grid.stripBoard`. -/
theorem stripBoard_def (n : ℕ) :
    stripBoard n = ({1, 2} : Finset ℤ) ×ˢ Finset.Icc (1 : ℤ) n := by rfl

@[simp, grind =]
theorem mem_stripBoard {n : ℕ} {p : ℤ × ℤ} :
    p ∈ stripBoard n ↔ (p.1 = 1 ∨ p.1 = 2) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [stripBoard_def, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc]

@[simp]
theorem card_stripBoard (n : ℕ) : #(stripBoard n) = 2 * n := by
  rw [stripBoard_def, Finset.card_product, Finset.card_pair (by decide), Int.card_Icc]; omega

@[simp]
theorem stripBoard_zero : stripBoard 0 = ∅ := by
  ext p; simp only [mem_stripBoard, Nat.cast_zero, Finset.notMem_empty, iff_false]; omega

/-- The vertical domino `{(1, c), (2, c)}` occupying column `c` of a two-row strip. -/
def vertDomino (c : ℤ) : Finset (ℤ × ℤ) := {(1, c), (2, c)}

/-- Definitional unfolding of `Combinatorics.Grid.vertDomino`. -/
theorem vertDomino_def (c : ℤ) : vertDomino c = {(1, c), (2, c)} := by rfl

@[simp, grind =]
theorem mem_vertDomino {c : ℤ} {p : ℤ × ℤ} : p ∈ vertDomino c ↔ p = (1, c) ∨ p = (2, c) := by
  simp only [vertDomino_def, Finset.mem_insert, Finset.mem_singleton]

/-- The horizontal domino `{(r, c), (r, c + 1)}` occupying row `r` and columns `c, c + 1`. -/
def horizDomino (r c : ℤ) : Finset (ℤ × ℤ) := {(r, c), (r, c + 1)}

/-- Definitional unfolding of `Combinatorics.Grid.horizDomino`. -/
theorem horizDomino_def (r c : ℤ) : horizDomino r c = {(r, c), (r, c + 1)} := by rfl

@[simp, grind =]
theorem mem_horizDomino {r c : ℤ} {p : ℤ × ℤ} :
    p ∈ horizDomino r c ↔ p = (r, c) ∨ p = (r, c + 1) := by
  simp only [horizDomino_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every vertical domino `vertDomino c` is a planar lattice domino. -/
theorem isDomino_vertDomino (c : ℤ) : IsDomino (vertDomino c) := by
  rw [vertDomino_def, isDomino_pair_iff, gridGraphZ2_adj]; omega

/-- Every horizontal domino `horizDomino r c` is a planar lattice domino. -/
theorem isDomino_horizDomino (r c : ℤ) : IsDomino (horizDomino r c) := by
  rw [horizDomino_def, isDomino_pair_iff, gridGraphZ2_adj]; omega

/-- Two vertical dominoes are equal iff they share the same column. -/
theorem vertDomino_inj {c₁ c₂ : ℤ} : vertDomino c₁ = vertDomino c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : (1, c₁) ∈ vertDomino c₂ := h ▸ mem_vertDomino.mpr (Or.inl rfl)
  simp only [mem_vertDomino, Prod.mk.injEq] at hmem; omega

/-- Two horizontal dominoes are equal iff they share the same row and left column. -/
theorem horizDomino_inj {r₁ c₁ r₂ c₂ : ℤ} :
    horizDomino r₁ c₁ = horizDomino r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hc⟩ ↦ by rw [hr, hc]⟩
  have h1 : (r₁, c₁) ∈ horizDomino r₂ c₂ := h ▸ mem_horizDomino.mpr (Or.inl rfl)
  have h2 : (r₁, c₁ + 1) ∈ horizDomino r₂ c₂ := h ▸ mem_horizDomino.mpr (Or.inr rfl)
  simp only [mem_horizDomino, Prod.mk.injEq] at h1 h2; omega

/-- A vertical domino can never equal a horizontal domino. -/
theorem vertDomino_ne_horizDomino (c₁ r c₂ : ℤ) : vertDomino c₁ ≠ horizDomino r c₂ := fun h ↦ by
  have h1 : (1, c₁) ∈ horizDomino r c₂ := h ▸ mem_vertDomino.mpr (Or.inl rfl)
  have h2 : (2, c₁) ∈ horizDomino r c₂ := h ▸ mem_vertDomino.mpr (Or.inr rfl)
  simp only [mem_horizDomino, Prod.mk.injEq] at h1 h2; omega

/-- A vertical domino lies in `stripBoard n` iff its column lies in `[1, n]`. -/
theorem vertDomino_subset_stripBoard_iff {n : ℕ} {c : ℤ} :
    vertDomino c ⊆ stripBoard n ↔ 1 ≤ c ∧ c ≤ n := by
  simp only [Finset.subset_iff, mem_vertDomino, mem_stripBoard]
  refine ⟨fun h ↦ by have := h (Or.inl rfl); omega, fun ⟨h1, h2⟩ p hp ↦ ?_⟩
  rcases hp with rfl | rfl <;> simp [h1, h2]

/-- A horizontal domino lies in `stripBoard n` iff its row is `1` or `2` and both columns lie in
`[1, n]`. -/
theorem horizDomino_subset_stripBoard_iff {n : ℕ} {r c : ℤ} :
    horizDomino r c ⊆ stripBoard n ↔ (r = 1 ∨ r = 2) ∧ 1 ≤ c ∧ c + 1 ≤ n := by
  simp only [Finset.subset_iff, mem_horizDomino, mem_stripBoard]
  refine ⟨fun h ↦ ⟨(h (Or.inl rfl)).1, (h (Or.inl rfl)).2.1, (h (Or.inr rfl)).2.2⟩,
    fun ⟨hr, h1, h2⟩ p hp ↦ ?_⟩
  rcases hp with rfl | rfl
  · exact ⟨hr, h1, by omega⟩
  · exact ⟨hr, by omega, h2⟩

/-- Classification of dominoes in `stripBoard n`: every planar domino `D ⊆ stripBoard n` is either
a vertical domino `vertDomino c` (`1 ≤ c ≤ n`) or a horizontal domino `horizDomino r c`
(`r ∈ {1, 2}`, `1 ≤ c`, `c + 1 ≤ n`). -/
theorem isDomino_subset_stripBoard_iff {n : ℕ} {D : Finset (ℤ × ℤ)} :
    (IsDomino D ∧ D ⊆ stripBoard n) ↔
      (∃ c : ℤ, 1 ≤ c ∧ c ≤ n ∧ D = vertDomino c) ∨
        (∃ r c : ℤ, (r = 1 ∨ r = 2) ∧ 1 ≤ c ∧ c + 1 ≤ n ∧ D = horizDomino r c) := by
  refine ⟨fun ⟨hD, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hD with ⟨u, v, hadj, rfl⟩
    have hu := mem_stripBoard.mp (hsub (Finset.mem_insert_self u {v}))
    have hv := mem_stripBoard.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    rcases gridGraphZ2_adj_iff.mp hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · refine Or.inr ⟨u.1, v.2, hu.1, hv.2.1, by omega, ?_⟩
      rw [horizDomino_def, Finset.pair_comm]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset (ℤ × ℤ)))
        (Prod.ext h1.symm rfl) (Prod.ext rfl h2)
    · refine Or.inr ⟨u.1, u.2, hu.1, hu.2.1, by omega, ?_⟩
      rw [horizDomino_def]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset (ℤ × ℤ))) rfl (Prod.ext h1.symm (by omega))
    · refine Or.inl ⟨u.2, hu.2.1, hu.2.2, ?_⟩
      rw [vertDomino_def, Finset.pair_comm]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset (ℤ × ℤ)))
        (Prod.ext (by omega) h2.symm) (Prod.ext (by omega) rfl)
    · refine Or.inl ⟨u.2, hu.2.1, hu.2.2, ?_⟩
      rw [vertDomino_def]
      exact congrArg₂ (fun a b ↦ ({a, b} : Finset (ℤ × ℤ)))
        (Prod.ext (by omega) rfl) (Prod.ext (by omega) h2.symm)
  · rcases h with ⟨c, h1, h2, rfl⟩ | ⟨r, c, hr, h1, h2, rfl⟩
    · exact ⟨isDomino_vertDomino c, vertDomino_subset_stripBoard_iff.mpr ⟨h1, h2⟩⟩
    · exact ⟨isDomino_horizDomino r c, horizDomino_subset_stripBoard_iff.mpr ⟨hr, h1, h2⟩⟩

end StripBoard

end Combinatorics.Grid

/-! ### Domino Tilings and the `2 × n` Strip Correspondence -/

namespace Finpartition

open Combinatorics.Grid

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

section DominoTilingPred

/-- A finite partition `P` of a finite lattice region `R ⊆ ℤ × ℤ` is a domino tiling if every
block `D ∈ P.parts` is a planar lattice domino. -/
def IsDominoTiling {R : Finset (ℤ × ℤ)} (P : Finpartition R) : Prop :=
  ∀ D ∈ P.parts, IsDomino D

/-- Definitional unfolding of `Finpartition.IsDominoTiling`. -/
theorem isDominoTiling_def {R : Finset (ℤ × ℤ)} (P : Finpartition R) :
    P.IsDominoTiling = ∀ D ∈ P.parts, IsDomino D := by rfl

/-- Characterization of `Finpartition.IsDominoTiling` in terms of its parts. -/
theorem isDominoTiling_iff {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    P.IsDominoTiling ↔ ∀ D ∈ P.parts, IsDomino D := by rfl

/-- Any finite lattice region admitting a domino tiling has even cardinality. -/
theorem IsDominoTiling.even_card_region {R : Finset (ℤ × ℤ)} {P : Finpartition R}
    (hP : P.IsDominoTiling) : Even #R := by
  have hsum : ∑ D ∈ P.parts, #D = #R := P.sum_card_parts
  rw [Finset.sum_congr rfl fun D hD ↦ (hP D hD).card_eq_two, Finset.sum_const, smul_eq_mul] at hsum
  exact ⟨#P.parts, by omega⟩

/-- The finite set of all domino tilings of a finite lattice region `R ⊆ ℤ × ℤ`. -/
noncomputable def dominoTilings (R : Finset (ℤ × ℤ)) : Finset (Finpartition R) :=
  @Finset.filter _ IsDominoTiling (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Finpartition.dominoTilings`. -/
theorem dominoTilings_def (R : Finset (ℤ × ℤ)) :
    dominoTilings R = @Finset.filter _ IsDominoTiling (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_dominoTilings {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    P ∈ dominoTilings R ↔ P.IsDominoTiling := by
  simp only [dominoTilings_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A finite lattice region of odd cardinality admits no domino tilings. -/
theorem dominoTilings_eq_empty_of_odd {R : Finset (ℤ × ℤ)} (hR : Odd #R) :
    dominoTilings R = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hP ↦ by
    rcases (mem_dominoTilings.mp hP).even_card_region with ⟨m, hm⟩
    rcases hR with ⟨k, hk⟩; omega

/-- The single-cell region `{(0, 0)}` admits no domino tilings. -/
theorem dominoTilings_singleton_zero : dominoTilings ({(0, 0)} : Finset (ℤ × ℤ)) = ∅ :=
  dominoTilings_eq_empty_of_odd ⟨0, by simp⟩

end DominoTilingPred

/-! ### Horizontal-Pair Locking on `stripBoard n` -/

section HorizontalLocking

private lemma horizDomino_step_of_prev {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {r₁ r₂ : ℤ} (hrows : (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 1))
    {k : ℕ} (h1 : horizDomino r₁ ((k + 1 : ℕ) : ℤ) ∈ P.parts)
    (hprev : horizDomino r₂ (k : ℤ) ∈ P.parts → horizDomino r₁ (k : ℤ) ∈ P.parts) :
    horizDomino r₂ ((k + 1 : ℕ) : ℤ) ∈ P.parts := by
  have hsub := horizDomino_subset_stripBoard_iff.mp (P.subset h1)
  have hmem₂ : (r₂, ((k + 1 : ℕ) : ℤ)) ∈ stripBoard n :=
    mem_stripBoard.mpr ⟨by omega, hsub.2.1, by omega⟩
  have hD : P.part (r₂, ((k + 1 : ℕ) : ℤ)) ∈ P.parts := P.part_mem.mpr hmem₂
  have hpD : (r₂, ((k + 1 : ℕ) : ℤ)) ∈ P.part (r₂, ((k + 1 : ℕ) : ℤ)) := P.mem_part_self.mpr hmem₂
  rcases isDomino_subset_stripBoard_iff.mp ⟨hP _ hD, P.subset hD⟩ with
    ⟨c, _, _, hDeq⟩ | ⟨r', c, _, _, _, hDeq⟩
  · rw [hDeq, mem_vertDomino] at hpD
    have hc : c = ((k + 1 : ℕ) : ℤ) := by
      rcases hpD with hpD | hpD <;> exact (congrArg Prod.snd hpD).symm
    have hEq := P.eq_of_mem_parts hD h1
      (by rw [hDeq, hc, mem_vertDomino]; rcases hrows with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
      (mem_horizDomino.mpr (Or.inl rfl))
    exact (vertDomino_ne_horizDomino c r₁ _ (hDeq.symm.trans hEq)).elim
  · rw [hDeq, mem_horizDomino] at hpD
    rcases hpD with hpD | hpD
    · rcases Prod.mk.inj hpD with ⟨rfl, rfl⟩; exact hDeq ▸ hD
    · rcases Prod.mk.inj hpD with ⟨rfl, hc⟩
      have hck : c = (k : ℤ) := by push_cast at hc; omega
      have hEq := P.eq_of_mem_parts (hprev (hck ▸ hDeq ▸ hD)) h1
        (mem_horizDomino.mpr (Or.inr (by push_cast; rfl))) (mem_horizDomino.mpr (Or.inl rfl))
      have := (horizDomino_inj.mp hEq).2; push_cast at this; omega

private lemma horizDomino_one_mem_parts_iff_two_nat {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) :
    ∀ k : ℕ, horizDomino 1 (k : ℤ) ∈ P.parts ↔ horizDomino 2 (k : ℤ) ∈ P.parts
  | 0 => ⟨fun h ↦ by have := horizDomino_subset_stripBoard_iff.mp (P.subset h); omega,
      fun h ↦ by have := horizDomino_subset_stripBoard_iff.mp (P.subset h); omega⟩
  | k + 1 =>
    have ih := horizDomino_one_mem_parts_iff_two_nat hP k
    ⟨fun h ↦ horizDomino_step_of_prev hP (Or.inl ⟨rfl, rfl⟩) h ih.mpr,
      fun h ↦ horizDomino_step_of_prev hP (Or.inr ⟨rfl, rfl⟩) h ih.mp⟩

/-- Horizontal-pair locking on `stripBoard n`: in any domino tiling of `stripBoard n`, the row-1
horizontal domino at column `c` appears iff the row-2 horizontal domino at column `c` appears. -/
theorem horizDomino_one_mem_parts_iff_two {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {c : ℤ} :
    horizDomino 1 c ∈ P.parts ↔ horizDomino 2 c ∈ P.parts := by
  by_cases hc : 0 ≤ c
  · rw [← Int.toNat_of_nonneg hc]; exact horizDomino_one_mem_parts_iff_two_nat hP c.toNat
  · exact ⟨fun h ↦ by have := horizDomino_subset_stripBoard_iff.mp (P.subset h); omega,
      fun h ↦ by have := horizDomino_subset_stripBoard_iff.mp (P.subset h); omega⟩

end HorizontalLocking

/-! ### Canonical Equivalence with `{1, 2}`-Board Tilings of `[n]` -/

section StripBoardEquiv

private def topRowCols (D : Finset (ℤ × ℤ)) : Finset ℕ :=
  (D.filter fun p ↦ p.1 = 1 ∧ 1 ≤ p.2).image fun p ↦ p.2.toNat

private lemma mem_topRowCols {D : Finset (ℤ × ℤ)} {k : ℕ} :
    k ∈ topRowCols D ↔ 1 ≤ k ∧ ((1 : ℤ), (k : ℤ)) ∈ D := by
  simp only [topRowCols, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨p, ⟨hpD, hp1, hp2⟩, hpk⟩ ↦ ?_, fun ⟨hk, hmem⟩ ↦
    ⟨(1, (k : ℤ)), ⟨hmem, rfl, by omega⟩, by simp⟩⟩
  have hEq : (k : ℤ) = p.2 := by rw [← hpk]; exact Int.toNat_of_nonneg (by omega)
  exact ⟨by omega, by rwa [show ((1 : ℤ), (k : ℤ)) = p from Prod.ext hp1.symm hEq]⟩

private lemma topRowCols_vertDomino {c : ℕ} (hc : 1 ≤ c) :
    topRowCols (vertDomino (c : ℤ)) = {c} := by
  ext k; simp only [mem_topRowCols, mem_vertDomino, Prod.mk.injEq, Finset.mem_singleton]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, Or.inl ⟨trivial, by omega⟩⟩⟩

private lemma topRowCols_horizDomino_one {c : ℕ} (hc : 1 ≤ c) :
    topRowCols (horizDomino 1 (c : ℤ)) = {c, c + 1} := by
  ext k; simp only [mem_topRowCols, mem_horizDomino, Prod.mk.injEq, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨hc, Or.inl ⟨trivial, rfl⟩⟩
  · exact ⟨by omega, Or.inr ⟨trivial, by push_cast; rfl⟩⟩

private lemma topRowCols_horizDomino_two (c : ℤ) : topRowCols (horizDomino 2 c) = ∅ := by
  ext k; simp only [mem_topRowCols, mem_horizDomino, Prod.mk.injEq, Finset.notMem_empty, iff_false]
  omega

private def tileToDominoes (I : Finset ℕ) : Finset (Finset (ℤ × ℤ)) :=
  if hI : I.Nonempty then
    if I = {I.min' hI, I.min' hI + 1} then
      {horizDomino 1 (I.min' hI), horizDomino 2 (I.min' hI)}
    else I.image fun c : ℕ ↦ vertDomino (c : ℤ)
  else ∅

private lemma tileToDominoes_singleton (c : ℕ) :
    tileToDominoes ({c} : Finset ℕ) = {vertDomino (c : ℤ)} := by
  have hne : ({c} : Finset ℕ).Nonempty := Finset.singleton_nonempty c
  have hmin : ({c} : Finset ℕ).min' hne = c := Finset.min'_singleton c
  have hnot : ({c} : Finset ℕ) ≠ {c, c + 1} := fun h ↦ by
    have : c + 1 ∈ ({c} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp at this
  simp [tileToDominoes, hne, hmin, hnot]

private lemma tileToDominoes_pair_succ (c : ℕ) :
    tileToDominoes ({c, c + 1} : Finset ℕ) = {horizDomino 1 (c : ℤ), horizDomino 2 (c : ℤ)} := by
  have hne : ({c, c + 1} : Finset ℕ).Nonempty := Finset.insert_nonempty c {c + 1}
  have hmin : ({c, c + 1} : Finset ℕ).min' hne = c :=
    le_antisymm (Finset.min'_le _ c (Finset.mem_insert_self c {c + 1}))
      (Finset.le_min' _ hne c fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
  simp [tileToDominoes, hne, hmin]

private lemma isDomino_of_mem_tileToDominoes {I : Finset ℕ} {D : Finset (ℤ × ℤ)}
    (hD : D ∈ tileToDominoes I) : IsDomino D := by
  unfold tileToDominoes at hD; split_ifs at hD with hI hpair
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> exact isDomino_horizDomino _ _
  · rcases Finset.mem_image.mp hD with ⟨_, _, rfl⟩; exact isDomino_vertDomino _
  · exact (Finset.notMem_empty D hD).elim

private lemma pairwiseDisjoint_tileToDominoes (I : Finset ℕ) :
    (tileToDominoes I : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
  intro D₁ hD₁ D₂ hD₂ hne; change Disjoint D₁ D₂; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  simp only [Finset.mem_coe, tileToDominoes] at hD₁ hD₂
  split_ifs at hD₁ hD₂ with hI hpair
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hD₁ hD₂
    rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl
    · exact hne rfl
    · simp only [mem_horizDomino] at hp₁ hp₂; rcases hp₁ with rfl | rfl <;> simp at hp₂
    · simp only [mem_horizDomino] at hp₁ hp₂; rcases hp₁ with rfl | rfl <;> simp at hp₂
    · exact hne rfl
  · rcases Finset.mem_image.mp hD₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hD₂ with ⟨c₂, _, rfl⟩
    simp only [mem_vertDomino] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with hp₂ | hp₂ <;>
      · have hEq : c₁ = c₂ := by have := congrArg Prod.snd hp₂; omega
        exact hne (by rw [hEq])
  · exact (Finset.notMem_empty D₁ hD₁).elim

private lemma exists_mem_tileToDominoes_iff {I : Finset ℕ} {p : ℤ × ℤ} :
    (∃ D ∈ tileToDominoes I, p ∈ D) ↔ (p.1 = 1 ∨ p.1 = 2) ∧ ∃ c ∈ I, (c : ℤ) = p.2 := by
  unfold tileToDominoes; split_ifs with hI hpair
  · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      mem_horizDomino]
    refine ⟨fun h ↦ ?_, fun ⟨hr, c, hcI, hcp⟩ ↦ ?_⟩
    · have hsucc : I.min' hI + 1 ∈ I := (Finset.ext_iff.mp hpair (I.min' hI + 1)).mpr (by simp)
      rcases h with (rfl | rfl) | (rfl | rfl)
      · exact ⟨Or.inl rfl, I.min' hI, Finset.min'_mem I hI, rfl⟩
      · exact ⟨Or.inl rfl, I.min' hI + 1, hsucc, by push_cast; rfl⟩
      · exact ⟨Or.inr rfl, I.min' hI, Finset.min'_mem I hI, rfl⟩
      · exact ⟨Or.inr rfl, I.min' hI + 1, hsucc, by push_cast; rfl⟩
    · have hc' : c = I.min' hI ∨ c = I.min' hI + 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          (Finset.ext_iff.mp hpair c).mp hcI
      rcases hr with hr | hr <;> rcases hc' with rfl | rfl
      · exact Or.inl (Or.inl (Prod.ext hr hcp.symm))
      · exact Or.inl (Or.inr (Prod.ext hr (by push_cast at hcp; omega)))
      · exact Or.inr (Or.inl (Prod.ext hr hcp.symm))
      · exact Or.inr (Or.inr (Prod.ext hr (by push_cast at hcp; omega)))
  · simp only [Finset.mem_image, exists_exists_and_eq_and, mem_vertDomino]
    refine ⟨fun ⟨c, hcI, hp⟩ ↦ by rcases hp with rfl | rfl <;> exact ⟨by simp, c, hcI, rfl⟩,
      fun ⟨hr, c, hcI, hcp⟩ ↦ ⟨c, hcI, ?_⟩⟩
    rcases hr with hr | hr
    · exact Or.inl (Prod.ext hr hcp.symm)
    · exact Or.inr (Prod.ext hr hcp.symm)
  · simp only [Finset.notMem_empty, false_and, exists_false, false_iff, not_and, not_exists]
    exact fun _ c hcI _ ↦ hI ⟨c, hcI⟩

private lemma eq_singleton_or_pair_succ_of_isBoardTiling_one_two {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling ({1, 2} : Set ℕ))
    {I : Finset ℕ} (hI : I ∈ T.parts) :
    (∃ c : ℕ, 1 ≤ c ∧ I = {c}) ∨ (∃ c : ℕ, 1 ≤ c ∧ I = {c, c + 1}) := by
  rcases (isBoardTiling_iff.mp hT) I hI with ⟨hcont, hcard⟩
  rcases isContiguousInterval_iff.mp hcont with ⟨a, b, ha, hab, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.card_Icc] at hcard
  rcases hcard with h1 | h2
  · exact Or.inl ⟨a, ha, by rw [show b = a by omega, Finset.Icc_self]⟩
  · refine Or.inr ⟨a, ha, ?_⟩
    rw [show b = a + 1 by omega]; ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

/-- Column projection sending any partition `P` of `stripBoard n` to the partition of
`Finset.Icc 1 n` induced by the top row `{1} × [1, n]`. On domino tilings, each vertical domino
`vertDomino c` maps to `{c}` and each horizontal pair `{horizDomino 1 c, horizDomino 2 c}` maps to
`{c, c + 1}`. -/
def dominoStripToBoardTiling (n : ℕ) (P : Finpartition (stripBoard n)) :
    Finpartition (Finset.Icc 1 n) where
  parts := (P.parts.image topRowCols).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hA) with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hB) with ⟨D₂, hD₂, rfl⟩
    change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    have hEq := P.eq_of_mem_parts hD₁ hD₂ (mem_topRowCols.mp hk₁).2 (mem_topRowCols.mp hk₂).2
    exact hAB (by rw [hEq])
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext k
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, id_eq, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hk1, hkn⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨_, D, hD, rfl⟩, hk⟩
      rcases mem_topRowCols.mp hk with ⟨hk1, hmem⟩
      have := mem_stripBoard.mp (P.subset hD hmem); exact ⟨hk1, by omega⟩
    · rcases P.exists_mem (a := ((1 : ℤ), (k : ℤ)))
        (mem_stripBoard.mpr ⟨Or.inl rfl, by omega, by omega⟩) with ⟨D, hD, hmem⟩
      have hk : k ∈ topRowCols D := mem_topRowCols.mpr ⟨hk1, hmem⟩
      exact ⟨topRowCols D, ⟨Finset.Nonempty.ne_empty ⟨k, hk⟩, D, hD, rfl⟩, hk⟩
  bot_notMem := Finset.notMem_erase ∅ _

/-- Membership characterization for blocks of `dominoStripToBoardTiling n P`. -/
theorem mem_parts_dominoStripToBoardTiling {n : ℕ} {P : Finpartition (stripBoard n)}
    {I : Finset ℕ} :
    I ∈ (dominoStripToBoardTiling n P).parts ↔
      I.Nonempty ∧ ∃ D ∈ P.parts, (D.filter fun p ↦ p.1 = 1 ∧ 1 ≤ p.2).image (fun p ↦ p.2.toNat) =
        I := by
  change I ∈ (P.parts.image topRowCols).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, Finset.ne_empty_iff_nonempty, topRowCols]

/-- Lifting any partition `T` of `Finset.Icc 1 n` to a domino tiling of `stripBoard n`: each
two-element contiguous pair `{c, c + 1}` lifts to `{horizDomino 1 c, horizDomino 2 c}`, and every
other block lifts columnwise to vertical dominoes. -/
def boardTilingToDominoStrip (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    Finpartition (stripBoard n) where
  parts := T.parts.biUnion tileToDominoes
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro D₁ hD₁ D₂ hD₂ hne
    rcases Finset.mem_biUnion.mp hD₁ with ⟨I₁, hI₁, hD₁'⟩
    rcases Finset.mem_biUnion.mp hD₂ with ⟨I₂, hI₂, hD₂'⟩
    change Disjoint D₁ D₂; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    rcases (exists_mem_tileToDominoes_iff.mp ⟨D₁, hD₁', hp₁⟩).2 with ⟨c₁, hc₁, hcp₁⟩
    rcases (exists_mem_tileToDominoes_iff.mp ⟨D₂, hD₂', hp₂⟩).2 with ⟨c₂, hc₂, hcp₂⟩
    have hIEq : I₁ = I₂ := T.eq_of_mem_parts hI₁ hI₂ hc₁ (show c₁ = c₂ by omega ▸ hc₂)
    subst hIEq
    exact Finset.disjoint_left.mp (pairwiseDisjoint_tileToDominoes I₁ hD₁' hD₂' hne) hp₁ hp₂
  sup_parts := by
    rw [Finset.sup_eq_biUnion]; ext p; simp only [Finset.mem_biUnion, id_eq, mem_stripBoard]
    refine ⟨fun ⟨D, ⟨I, hI, hD⟩, hp⟩ ↦ ?_, fun ⟨hr, hp1, hpn⟩ ↦ ?_⟩
    · rcases exists_mem_tileToDominoes_iff.mp ⟨D, hD, hp⟩ with ⟨hr, c, hcI, hcp⟩
      have := Finset.mem_Icc.mp (T.subset hI hcI); exact ⟨hr, by omega, by omega⟩
    · rcases T.exists_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : p.2.toNat ∈ Finset.Icc 1 n)
        with ⟨I, hI, hkI⟩
      rcases exists_mem_tileToDominoes_iff.mpr
        ⟨hr, p.2.toNat, hkI, Int.toNat_of_nonneg (by omega)⟩ with ⟨D, hD, hpD⟩
      exact ⟨D, ⟨I, hI, hD⟩, hpD⟩
  bot_notMem := fun hbot ↦ by
    rcases Finset.mem_biUnion.mp hbot with ⟨_, _, hD⟩
    exact (isDomino_of_mem_tileToDominoes hD).nonempty.ne_empty rfl

/-- Every partition `T` of `Finset.Icc 1 n` lifts via `boardTilingToDominoStrip` to a domino tiling
of `stripBoard n`. -/
theorem isDominoTiling_boardTilingToDominoStrip (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    (boardTilingToDominoStrip n T).IsDominoTiling := fun _ hD ↦ by
  rcases Finset.mem_biUnion.mp hD with ⟨_, _, hD'⟩; exact isDomino_of_mem_tileToDominoes hD'

/-- Every `T : Finpartition (Finset.Icc 1 n)` maps under `boardTilingToDominoStrip n` into
`dominoTilings (stripBoard n)`. -/
theorem boardTilingToDominoStrip_mem_dominoTilings (n : ℕ) (T : Finpartition (Finset.Icc 1 n)) :
    boardTilingToDominoStrip n T ∈ dominoTilings (stripBoard n) :=
  mem_dominoTilings.mpr (isDominoTiling_boardTilingToDominoStrip n T)

private lemma domino_mem_parts_stripBoard_nat {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {D : Finset (ℤ × ℤ)} (hD : D ∈ P.parts) :
    (∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ D = vertDomino (c : ℤ)) ∨
      (∃ r : ℤ, ∃ c : ℕ, (r = 1 ∨ r = 2) ∧ 1 ≤ c ∧ c + 1 ≤ n ∧ D = horizDomino r (c : ℤ)) := by
  rcases isDomino_subset_stripBoard_iff.mp ⟨hP D hD, P.subset hD⟩ with
    ⟨c, hc1, hcn, rfl⟩ | ⟨r, c, hr, hc1, hcn, rfl⟩
  · have hcEq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
    exact Or.inl ⟨c.toNat, by omega, by omega, hcEq.symm ▸ rfl⟩
  · have hcEq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
    exact Or.inr ⟨r, c.toNat, hr, by omega, by omega, hcEq.symm ▸ rfl⟩

private lemma mem_parts_dominoStripToBoardTiling_cases {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {I : Finset ℕ} (hI : I ∈ (dominoStripToBoardTiling n P).parts) :
    (∃ c : ℕ, 1 ≤ c ∧ I = {c} ∧ vertDomino (c : ℤ) ∈ P.parts) ∨
      (∃ c : ℕ, 1 ≤ c ∧ I = {c, c + 1} ∧ horizDomino 1 (c : ℤ) ∈ P.parts) := by
  rcases mem_parts_dominoStripToBoardTiling.mp hI with ⟨hIne, D, hD, hDeq⟩
  change topRowCols D = I at hDeq
  rcases domino_mem_parts_stripBoard_nat hP hD with
    ⟨c, hc1, _, rfl⟩ | ⟨r, c, hr, hc1, _, rfl⟩
  · rw [topRowCols_vertDomino hc1] at hDeq; exact Or.inl ⟨c, hc1, hDeq.symm, hD⟩
  · rcases hr with rfl | rfl
    · rw [topRowCols_horizDomino_one hc1] at hDeq; exact Or.inr ⟨c, hc1, hDeq.symm, hD⟩
    · rw [topRowCols_horizDomino_two] at hDeq; exact (hIne.ne_empty hDeq.symm).elim

/-- Every domino tiling of `stripBoard n` projects via `dominoStripToBoardTiling` to a
`{1, 2}`-board tiling of `Finset.Icc 1 n`. -/
theorem isBoardTiling_dominoStripToBoardTiling {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) :
    (dominoStripToBoardTiling n P).IsBoardTiling ({1, 2} : Set ℕ) := by
  rw [isBoardTiling_iff]; intro I hI
  rcases mem_parts_dominoStripToBoardTiling_cases hP hI with ⟨c, hc1, rfl, _⟩ | ⟨c, hc1, rfl, _⟩
  · exact ⟨isContiguousInterval_singleton hc1, by simp⟩
  · have hIcc : ({c, c + 1} : Finset ℕ) = Finset.Icc c (c + 1) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hIcc]; exact ⟨isContiguousInterval_Icc hc1 (by omega), by simp [Nat.card_Icc]; omega⟩

/-- Every domino tiling of `stripBoard n` maps under `dominoStripToBoardTiling n` into
`boardTilings ({1, 2} : Set ℕ) n`. -/
theorem dominoStripToBoardTiling_mem_boardTilings {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) :
    dominoStripToBoardTiling n P ∈ boardTilings ({1, 2} : Set ℕ) n :=
  mem_boardTilings.mpr (isBoardTiling_dominoStripToBoardTiling hP)

/-- Exact correspondence for singleton tiles: `{c}` is a tile of `dominoStripToBoardTiling n P` iff
the vertical domino `vertDomino c` belongs to `P`. -/
theorem singleton_mem_parts_dominoStripToBoardTiling_iff {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {c : ℕ} :
    ({c} : Finset ℕ) ∈ (dominoStripToBoardTiling n P).parts ↔ vertDomino (c : ℤ) ∈ P.parts := by
  refine ⟨fun hI ↦ ?_, fun hV ↦ ?_⟩
  · rcases mem_parts_dominoStripToBoardTiling_cases hP hI with ⟨c', _, hEq, hV⟩ | ⟨c', _, hEq, _⟩
    · rwa [Finset.singleton_injective hEq.symm] at hV
    · have hcard := congrArg Finset.card hEq
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hcard; omega
  · have hc := vertDomino_subset_stripBoard_iff.mp (P.subset hV)
    exact mem_parts_dominoStripToBoardTiling.mpr
      ⟨Finset.singleton_nonempty c, vertDomino (c : ℤ), hV, topRowCols_vertDomino (by omega)⟩

/-- Exact correspondence for length-`2` tiles: for `r ∈ {1, 2}`, `{c, c + 1}` is a tile of
`dominoStripToBoardTiling n P` iff `horizDomino r c` belongs to `P`. -/
theorem pair_succ_mem_parts_dominoStripToBoardTiling_iff {n : ℕ} {P : Finpartition (stripBoard n)}
    (hP : P.IsDominoTiling) {r : ℤ} (hr : r = 1 ∨ r = 2) {c : ℕ} :
    ({c, c + 1} : Finset ℕ) ∈ (dominoStripToBoardTiling n P).parts ↔
      horizDomino r (c : ℤ) ∈ P.parts := by
  have hrow : horizDomino r (c : ℤ) ∈ P.parts ↔ horizDomino 1 (c : ℤ) ∈ P.parts := by
    rcases hr with rfl | rfl
    · exact Iff.rfl
    · exact (horizDomino_one_mem_parts_iff_two hP).symm
  rw [hrow]
  refine ⟨fun hI ↦ ?_, fun hH ↦ ?_⟩
  · rcases mem_parts_dominoStripToBoardTiling_cases hP hI with ⟨c', _, hEq, _⟩ | ⟨c', _, hEq, hH⟩
    · have hcard := congrArg Finset.card hEq
      rw [Finset.card_pair (by omega), Finset.card_singleton] at hcard; omega
    · have h1 : c' ∈ ({c, c + 1} : Finset ℕ) := hEq.symm ▸ Finset.mem_insert_self c' _
      have h2 : c' + 1 ∈ ({c, c + 1} : Finset ℕ) :=
        hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rwa [show c' = c by omega] at hH
  · have hc := horizDomino_subset_stripBoard_iff.mp (P.subset hH)
    exact mem_parts_dominoStripToBoardTiling.mpr ⟨Finset.insert_nonempty c {c + 1},
      horizDomino 1 (c : ℤ), hH, topRowCols_horizDomino_one (by omega)⟩

/-- `boardTilingToDominoStrip n` is a left inverse to `dominoStripToBoardTiling n` on every domino
tiling of `stripBoard n`. -/
theorem boardTilingToDominoStrip_dominoStripToBoardTiling {n : ℕ}
    {P : Finpartition (stripBoard n)} (hP : P.IsDominoTiling) :
    boardTilingToDominoStrip n (dominoStripToBoardTiling n P) = P := by
  symm; refine eq_of_parts_subset fun D hD ↦ ?_
  change D ∈ (dominoStripToBoardTiling n P).parts.biUnion tileToDominoes; rw [Finset.mem_biUnion]
  rcases domino_mem_parts_stripBoard_nat hP hD with ⟨c, _, _, rfl⟩ | ⟨r, c, hr, _, _, rfl⟩
  · exact ⟨{c}, (singleton_mem_parts_dominoStripToBoardTiling_iff hP).mpr hD,
      by simp [tileToDominoes_singleton]⟩
  · refine ⟨{c, c + 1}, (pair_succ_mem_parts_dominoStripToBoardTiling_iff hP hr).mpr hD, ?_⟩
    rw [tileToDominoes_pair_succ]; rcases hr with rfl | rfl <;> simp

/-- `dominoStripToBoardTiling n` is a left inverse to `boardTilingToDominoStrip n` on every
`{1, 2}`-board tiling of `Finset.Icc 1 n`. -/
theorem dominoStripToBoardTiling_boardTilingToDominoStrip {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling ({1, 2} : Set ℕ)) :
    dominoStripToBoardTiling n (boardTilingToDominoStrip n T) = T := by
  symm; refine eq_of_parts_subset fun I hI ↦ ?_
  rcases eq_singleton_or_pair_succ_of_isBoardTiling_one_two hT hI with ⟨c, hc1, rfl⟩ | ⟨c, hc1, rfl⟩
  · exact mem_parts_dominoStripToBoardTiling.mpr ⟨Finset.singleton_nonempty c, vertDomino (c : ℤ),
      Finset.mem_biUnion.mpr ⟨{c}, hI, by simp [tileToDominoes_singleton]⟩,
      topRowCols_vertDomino hc1⟩
  · exact mem_parts_dominoStripToBoardTiling.mpr ⟨Finset.insert_nonempty c {c + 1},
      horizDomino 1 (c : ℤ),
      Finset.mem_biUnion.mpr ⟨{c, c + 1}, hI, by simp [tileToDominoes_pair_succ]⟩,
      topRowCols_horizDomino_one hc1⟩

/-- Vertical domino membership in `boardTilingToDominoStrip n T` for `{1, 2}`-board tilings. -/
theorem vertDomino_mem_parts_boardTilingToDominoStrip_iff {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling ({1, 2} : Set ℕ)) {c : ℕ} :
    vertDomino (c : ℤ) ∈ (boardTilingToDominoStrip n T).parts ↔ ({c} : Finset ℕ) ∈ T.parts := by
  rw [← singleton_mem_parts_dominoStripToBoardTiling_iff
    (isDominoTiling_boardTilingToDominoStrip n T),
    dominoStripToBoardTiling_boardTilingToDominoStrip hT]

/-- Horizontal domino membership in `boardTilingToDominoStrip n T` for `{1, 2}`-board tilings. -/
theorem horizDomino_mem_parts_boardTilingToDominoStrip_iff {n : ℕ}
    {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling ({1, 2} : Set ℕ))
    {r : ℤ} (hr : r = 1 ∨ r = 2) {c : ℕ} :
    horizDomino r (c : ℤ) ∈ (boardTilingToDominoStrip n T).parts ↔
      ({c, c + 1} : Finset ℕ) ∈ T.parts := by
  rw [← pair_succ_mem_parts_dominoStripToBoardTiling_iff
    (isDominoTiling_boardTilingToDominoStrip n T) hr,
    dominoStripToBoardTiling_boardTilingToDominoStrip hT]

/-- Canonical bijection between domino tilings of `stripBoard n` and `{1, 2}`-board tilings of
`Finset.Icc 1 n`. -/
def dominoStripEquivBoardTiling (n : ℕ) :
    {P : Finpartition (stripBoard n) // P.IsDominoTiling} ≃
      {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling ({1, 2} : Set ℕ)} where
  toFun P := ⟨dominoStripToBoardTiling n P.val, isBoardTiling_dominoStripToBoardTiling P.property⟩
  invFun T := ⟨boardTilingToDominoStrip n T.val, isDominoTiling_boardTilingToDominoStrip n T.val⟩
  left_inv P := Subtype.ext (boardTilingToDominoStrip_dominoStripToBoardTiling P.property)
  right_inv T := Subtype.ext (dominoStripToBoardTiling_boardTilingToDominoStrip T.property)

@[simp]
theorem coe_dominoStripEquivBoardTiling_apply {n : ℕ}
    (P : {P : Finpartition (stripBoard n) // P.IsDominoTiling}) :
    (dominoStripEquivBoardTiling n P : Finpartition (Finset.Icc 1 n)) =
      dominoStripToBoardTiling n P.val := by rfl

@[simp]
theorem coe_dominoStripEquivBoardTiling_symm_apply {n : ℕ}
    (T : {T : Finpartition (Finset.Icc 1 n) // T.IsBoardTiling ({1, 2} : Set ℕ)}) :
    ((dominoStripEquivBoardTiling n).symm T : Finpartition (stripBoard n)) =
      boardTilingToDominoStrip n T.val := by rfl

/-- Tile-sharing equivalence: two domino tilings of `stripBoard n` share a domino iff their
corresponding `{1, 2}`-board tilings of `Finset.Icc 1 n` share a tile. -/
theorem inter_parts_dominoStripToBoardTiling_nonempty_iff {n : ℕ}
    {P Q : Finpartition (stripBoard n)} (hP : P.IsDominoTiling) (hQ : Q.IsDominoTiling) :
    ((dominoStripToBoardTiling n P).parts ∩ (dominoStripToBoardTiling n Q).parts).Nonempty ↔
      (P.parts ∩ Q.parts).Nonempty := by
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
  · rw [Finset.mem_inter] at hI
    rcases mem_parts_dominoStripToBoardTiling_cases hP hI.1 with ⟨c, _, rfl, hVP⟩ | ⟨c, _, rfl, hHP⟩
    · exact ⟨vertDomino (c : ℤ), Finset.mem_inter.mpr
        ⟨hVP, (singleton_mem_parts_dominoStripToBoardTiling_iff hQ).mp hI.2⟩⟩
    · exact ⟨horizDomino 1 (c : ℤ), Finset.mem_inter.mpr
        ⟨hHP, (pair_succ_mem_parts_dominoStripToBoardTiling_iff hQ (Or.inl rfl)).mp hI.2⟩⟩
  · rw [Finset.mem_inter] at hD
    rcases domino_mem_parts_stripBoard_nat hP hD.1 with ⟨c, _, _, rfl⟩ | ⟨r, c, hr, _, _, rfl⟩
    · exact ⟨{c}, Finset.mem_inter.mpr
        ⟨(singleton_mem_parts_dominoStripToBoardTiling_iff hP).mpr hD.1,
          (singleton_mem_parts_dominoStripToBoardTiling_iff hQ).mpr hD.2⟩⟩
    · exact ⟨{c, c + 1}, Finset.mem_inter.mpr
        ⟨(pair_succ_mem_parts_dominoStripToBoardTiling_iff hP hr).mpr hD.1,
          (pair_succ_mem_parts_dominoStripToBoardTiling_iff hQ hr).mpr hD.2⟩⟩

/-- Subtype form of tile-sharing equivalence for `dominoStripEquivBoardTiling`. -/
theorem inter_parts_dominoStripEquivBoardTiling_nonempty_iff {n : ℕ}
    (P Q : {P : Finpartition (stripBoard n) // P.IsDominoTiling}) :
    ((dominoStripEquivBoardTiling n P).val.parts ∩
      (dominoStripEquivBoardTiling n Q).val.parts).Nonempty ↔
        (P.val.parts ∩ Q.val.parts).Nonempty :=
  inter_parts_dominoStripToBoardTiling_nonempty_iff P.property Q.property

/-- The number of domino tilings of `stripBoard n` equals the number of `{1, 2}`-board tilings of
`Finset.Icc 1 n`. -/
theorem card_dominoTilings_stripBoard_eq_card_boardTilings (n : ℕ) :
    #(dominoTilings (stripBoard n)) = #(boardTilings ({1, 2} : Set ℕ) n) :=
  Finset.card_bij (fun P _ ↦ dominoStripToBoardTiling n P)
    (fun _ hP ↦ dominoStripToBoardTiling_mem_boardTilings (mem_dominoTilings.mp hP))
    (fun _ h₁ _ h₂ hEq ↦ by
      rw [← boardTilingToDominoStrip_dominoStripToBoardTiling (mem_dominoTilings.mp h₁),
        ← boardTilingToDominoStrip_dominoStripToBoardTiling (mem_dominoTilings.mp h₂), hEq])
    (fun T hT ↦ ⟨boardTilingToDominoStrip n T, boardTilingToDominoStrip_mem_dominoTilings n T,
      dominoStripToBoardTiling_boardTilingToDominoStrip (mem_boardTilings.mp hT)⟩)

/-- For every column `c : ℕ`, the number of domino tilings of `stripBoard n` containing the
vertical domino `vertDomino c` equals the number of `{1, 2}`-board tilings of `Finset.Icc 1 n`
containing the singleton tile `{c}`. -/
theorem card_dominoTilings_stripBoard_filter_vertDomino (n c : ℕ) :
    #((dominoTilings (stripBoard n)).filter fun P ↦ vertDomino (c : ℤ) ∈ P.parts) =
      #((boardTilings ({1, 2} : Set ℕ) n).filter fun T ↦ ({c} : Finset ℕ) ∈ T.parts) :=
  Finset.card_bij (fun P _ ↦ dominoStripToBoardTiling n P)
    (fun _ hP ↦ by
      rcases Finset.mem_filter.mp hP with ⟨hPmem, hV⟩
      have hPdom := mem_dominoTilings.mp hPmem
      exact Finset.mem_filter.mpr ⟨dominoStripToBoardTiling_mem_boardTilings hPdom,
        (singleton_mem_parts_dominoStripToBoardTiling_iff hPdom).mpr hV⟩)
    (fun _ h₁ _ h₂ hEq ↦ by
      rw [← boardTilingToDominoStrip_dominoStripToBoardTiling
          (mem_dominoTilings.mp (Finset.mem_filter.mp h₁).1),
        ← boardTilingToDominoStrip_dominoStripToBoardTiling
          (mem_dominoTilings.mp (Finset.mem_filter.mp h₂).1), hEq])
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTmem, hsing⟩
      have hTbt := mem_boardTilings.mp hTmem
      exact ⟨boardTilingToDominoStrip n T, Finset.mem_filter.mpr
        ⟨boardTilingToDominoStrip_mem_dominoTilings n T,
          (vertDomino_mem_parts_boardTilingToDominoStrip_iff hTbt).mpr hsing⟩,
        dominoStripToBoardTiling_boardTilingToDominoStrip hTbt⟩)

/-- The `2 × n` lattice strip `stripBoard n` admits exactly `Nat.fib (n + 1)` domino tilings. -/
theorem card_dominoTilings_stripBoard_eq_fib (n : ℕ) :
    #(dominoTilings (stripBoard n)) = Nat.fib (n + 1) := by
  rw [card_dominoTilings_stripBoard_eq_card_boardTilings, card_boardTilings_one_two]

/-- The `2 × 2` strip admits at least two distinct domino tilings (two vertical dominoes vs. two
horizontal dominoes). -/
instance instNontrivialDominoTilingStripBoardTwo :
    Nontrivial {P : Finpartition (stripBoard 2) // P.IsDominoTiling} := by
  let T₁ : Finpartition (Finset.Icc 1 2) := ⊥
  have hT₁ : T₁.IsBoardTiling ({1, 2} : Set ℕ) := isBoardTiling_bot_iff.mpr (Or.inl (by simp))
  have hne : Finset.Icc 1 2 ≠ (⊥ : Finset ℕ) := by decide
  let T₂ : Finpartition (Finset.Icc 1 2) := Finpartition.indiscrete hne
  have hT₂ : T₂.IsBoardTiling ({1, 2} : Set ℕ) := isBoardTiling_indiscrete (by omega) (by simp) hne
  refine ⟨⟨boardTilingToDominoStrip 2 T₁, isDominoTiling_boardTilingToDominoStrip 2 T₁⟩,
    ⟨boardTilingToDominoStrip 2 T₂, isDominoTiling_boardTilingToDominoStrip 2 T₂⟩, fun hEq ↦ ?_⟩
  have hT : T₁ = T₂ := by
    simpa only [dominoStripToBoardTiling_boardTilingToDominoStrip hT₁,
      dominoStripToBoardTiling_boardTilingToDominoStrip hT₂] using
      congrArg (fun X ↦ dominoStripToBoardTiling 2 X.val) hEq
  have hmem : ({1} : Finset ℕ) ∈ T₁.parts := Finpartition.mem_bot_iff.mpr ⟨1, by decide, rfl⟩
  rw [hT] at hmem
  have : 2 ∈ ({1} : Finset ℕ) := (Finset.mem_singleton.mp hmem) ▸ by decide
  simp at this

end StripBoardEquiv

end Finpartition
