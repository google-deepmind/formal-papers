module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.Combinatorics.Young.Abacus
public import Mathlib.Data.Int.Interval

/-!
# Young-Diagram Interlacing, Maya Edge Sequences, and Hook-Inversion Bijections

This module develops the equivalent characterizations of $2$-dimensional Young-diagram row and
column interlacing, Maya bead sets and $\pm 1$-valued Maya edge sequences, signed interlacing
relations, the charge-zero identity, and the cell-to-hook-inversion bijection underlying partition
vertex operators and orbifold Donaldson–Thomas / pyramid-partition slicing:

1. **Equivalent characterizations of Young-diagram interlacing**: building on
   `YoungDiagram.InterlacedBy` ($\mu \succ \nu$) and `YoungDiagram.IsVerticalStrip`
   ($\mu \succ' \nu$), we establish the column-difference characterizations
   `YoungDiagram.interlacedBy_iff_sub_colLen_mem` and
   `YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one`, the $0$-indexed column sharpness
   counterexample `YoungDiagram.not_interlacedBy_bot_ofRowLens_two_ones`, the adjacent
   plane-partition diagonal-slice characterization
   `YoungDiagram.interlacedBy_iff_exists_planePartition_diagSlice`, and the three-way equivalence
   `YoungDiagram.interlacedBy_tfae`.
2. **Maya bead sets, Maya edge sequences, and signed interlacing**: `YoungDiagram.mayaBeadSet`
   realizes $S(\nu) = \{\nu_j - j - 1 \mid j \in \mathbb{N}\}$ as `ν.shiftedBetaSet (-1)` with
   computable membership `YoungDiagram.decidableMemMayaBeadSet`, complement column-hole description
   `YoungDiagram.notMem_mayaBeadSet_iff`, $\pm 1$ edge sequence `YoungDiagram.edgeSeq` (including
   closed alternating evaluations on `YoungDiagram.staircase`), finite positive-bead and
   negative-hole sets `YoungDiagram.mayaPosBeads` and `YoungDiagram.mayaNegHoles`, and signed row
   and column interlacing relations `YoungDiagram.SignedInterlaced` and
   `YoungDiagram.SignedColInterlaced`.
3. **Charge-zero property and hook-inversion bijection**: `YoungDiagram.edgeSeq_eq_one_of_lt` and
   `YoungDiagram.edgeSeq_eq_neg_one_of_ge` establish asymptotic stabilization of `edgeSeq`,
   `YoungDiagram.card_mayaPosBeads_eq_card_mayaNegHoles` proves $|S_+(\nu)| = |S_-(\nu)|$, and
   `YoungDiagram.cellsEquivEdgeHookInversions` constructs the canonical equivalence between
   `ν.cells` and `YoungDiagram.edgeHookInversions` sending $(i, j) \in \nu$ to
   $(j - \nu'_j,\, \nu_i - i - 1)$ with gap equal to `(ν.hookLength (i, j) : ℤ)`.

## Main declarations

- `YoungDiagram.interlacedBy_iff_isVerticalStrip_transpose`,
  `YoungDiagram.interlacedBy_iff_sub_colLen_mem`,
  `YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one`,
  `YoungDiagram.not_interlacedBy_bot_ofRowLens_two_ones`,
  `YoungDiagram.interlacedBy_iff_exists_planePartition_diagSlice`,
  `YoungDiagram.interlacedBy_tfae`, `YoungDiagram.interlacedBy_staircase_succ`,
  `YoungDiagram.isVerticalStrip_staircase_succ`: equivalent characterizations of Young-diagram
  interlacing, plane-partition slice realization, staircase witnesses, and column-zero sharpness.
- `YoungDiagram.mayaBeadSet`, `YoungDiagram.decidableMemMayaBeadSet`,
  `YoungDiagram.notMem_mayaBeadSet_iff`, `YoungDiagram.mem_mayaBeadSet_transpose`,
  `YoungDiagram.edgeSeq`, `YoungDiagram.edgeSeq_transpose`, `YoungDiagram.mayaBeadSet_staircase`,
  `YoungDiagram.edgeSeq_staircase`, `YoungDiagram.edgeSeq_staircase_two_mul`,
  `YoungDiagram.edgeSeq_staircase_two_mul_add_one`: Maya bead sets, $\pm 1$ Maya edge sequences,
  transpose duality, and staircase evaluations.
- `YoungDiagram.mayaPosBeads`, `YoungDiagram.mayaNegHoles`, `YoungDiagram.SignedInterlaced`,
  `YoungDiagram.SignedColInterlaced`, `YoungDiagram.signedColInterlaced_iff_transpose`: positive
  Maya beads, negative Maya holes, and signed row/column interlacing relations.
- `YoungDiagram.edgeSeq_eq_one_of_lt`, `YoungDiagram.edgeSeq_eq_neg_one_of_ge`,
  `YoungDiagram.card_mayaPosBeads_eq_card_mayaNegHoles`, `YoungDiagram.edgeHookInversions`,
  `YoungDiagram.cellsEquivEdgeHookInversions`,
  `YoungDiagram.snd_sub_fst_cellsEquivEdgeHookInversions`,
  `YoungDiagram.card_edgeHookInversions`, `YoungDiagram.prod_edgeHookInversions`: asymptotic
  stabilization, charge-zero identity, and cell-to-hook-inversion equivalence.

## Formalization Notes

None.

## References

* Yijie Lin, *On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex*,
  arXiv:2512.24196 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace YoungDiagram

/-! ### 1. Equivalent characterizations of Young-diagram interlacing -/

/-- Row interlacing `μ.InterlacedBy ν` is equivalent to vertical-strip containment
`μ.transpose.IsVerticalStrip ν.transpose` on the transposed Young diagrams. -/
theorem interlacedBy_iff_isVerticalStrip_transpose {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ μ.transpose.IsVerticalStrip ν.transpose := by
  rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose]

/-- **Sharp integer column-difference characterization of row interlacing**: `μ.InterlacedBy ν`
holds if and only if `(μ.colLen j : ℤ) - (ν.colLen j : ℤ) ∈ {0, 1}` for every `j : ℕ`. -/
theorem interlacedBy_iff_sub_colLen_mem {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔
      ∀ j : ℕ, (μ.colLen j : ℤ) - (ν.colLen j : ℤ) = 0 ∨
        (μ.colLen j : ℤ) - (ν.colLen j : ℤ) = 1 := by
  rw [interlacedBy_iff_isVerticalStrip_transpose, isVerticalStrip_iff]
  exact forall_congr' fun j ↦ by rw [rowLen_transpose, rowLen_transpose]; omega

/-- **Containment and column-difference characterization of row interlacing**: `μ.InterlacedBy ν`
holds if and only if `ν ≤ μ` and every column of `μ / ν` has at most one cell
(`μ.colLen j - ν.colLen j ≤ 1` for all `j : ℕ`). -/
theorem interlacedBy_iff_le_and_colLen_sub_le_one {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ν ≤ μ ∧ ∀ j : ℕ, μ.colLen j - ν.colLen j ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.le, fun j ↦ ?_⟩, fun ⟨hle, hcol⟩ ↦ ?_⟩
  · have hj := interlacedBy_iff_sub_colLen_mem.mp h j; omega
  · refine interlacedBy_iff_sub_colLen_mem.mpr fun j ↦ ?_
    have := colLen_le_of_le hle j; have := hcol j; omega

/-- Restricting the column-difference condition to positive column indices `1 ≤ j` fails to detect
violations in column `0`: the two-row single-column diagram `[1, 1]` and `⊥` have equal column
lengths for all `1 ≤ j`, yet `(ofRowLens [1, 1] _)` is not interlaced by `⊥`. -/
theorem not_interlacedBy_bot_ofRowLens_two_ones :
    (∀ j : ℕ, 1 ≤ j →
      ((YoungDiagram.ofRowLens [1, 1] (by decide)).colLen j : ℤ) -
        ((⊥ : YoungDiagram).colLen j : ℤ) = 0) ∧
      ¬ (YoungDiagram.ofRowLens [1, 1] (by decide)).InterlacedBy ⊥ := by
  set ξ := YoungDiagram.ofRowLens [1, 1] (by decide)
  have hrow0 : ξ.rowLen 0 = 1 := rowLen_ofRowLens (w := [1, 1]) (hw := by decide) ⟨0, by decide⟩
  have hrow1 : ξ.rowLen 1 = 1 := rowLen_ofRowLens (w := [1, 1]) (hw := by decide) ⟨1, by decide⟩
  refine ⟨fun j hj ↦ ?_, fun hint ↦ ?_⟩
  · have hcol : ξ.colLen j = 0 := by
      by_contra hne
      have hlt := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)); omega
    rw [hcol, colLen_bot]; rfl
  · have hle := (interlacedBy_iff.mp hint 0).1; rw [hrow1, rowLen_bot] at hle; omega

private theorem dropRows_zero (ξ : YoungDiagram) : ξ.dropRows 0 = ξ :=
  rowLen_injective (funext fun r ↦ by rw [rowLen_dropRows, Nat.zero_add])

private theorem dropRows_eq_bot_of_colLen_le {ξ : YoungDiagram} {s : ℕ} (hs : ξ.colLen 0 ≤ s) :
    ξ.dropRows s = ⊥ :=
  rowLen_injective (funext fun r ↦ by
    rw [rowLen_dropRows, rowLen_bot, rowLen_eq_zero_iff.mpr (by omega)])

private theorem interlacedBy_dropRows_succ (ξ : YoungDiagram) (s : ℕ) :
    (ξ.dropRows s).InterlacedBy (ξ.dropRows (s + 1)) :=
  interlacedBy_iff.mpr fun r ↦ by
    rw [rowLen_dropRows, rowLen_dropRows, rowLen_dropRows, show s + (r + 1) = s + 1 + r by omega]
    exact ⟨le_rfl, ξ.rowLen_anti _ _ (by omega)⟩

/-- **Adjacent plane-partition diagonal-slice characterization of row interlacing**:
`μ.InterlacedBy ν` holds if and only if `(μ, ν)` occurs as `(π.diagSlice 0, π.diagSlice 1)` for
some plane partition `π`. -/
theorem interlacedBy_iff_exists_planePartition_diagSlice {μ ν : YoungDiagram} :
    μ.InterlacedBy ν ↔ ∃ π : PlanePartition, π.diagSlice 0 = μ ∧ π.diagSlice 1 = ν := by
  refine ⟨fun h ↦ ?_, fun ⟨π, h0, h1⟩ ↦ ?_⟩
  · let Λ : ℤ → YoungDiagram := fun d ↦
      if 0 < d then ν.dropRows (d.natAbs - 1) else μ.dropRows (-d).natAbs
    have hΛ0 : Λ 0 = μ := by
      dsimp only [Λ]
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (lt_irrefl 0), neg_zero, Int.natAbs_zero,
        dropRows_zero]
    have hΛ1 : Λ 1 = ν := by
      dsimp only [Λ]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd zero_lt_one hn, Int.natAbs_one, Nat.sub_self,
        dropRows_zero]
    have hchain : PlanePartition.IsInterlacingDiagChain Λ := by
      let B : ℕ := max (μ.colLen 0) (ν.colLen 0) + 1
      refine PlanePartition.isInterlacingDiagChain_iff.mpr
        ⟨(Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.subset fun d hd ↦ ?_,
          fun d ↦ ?_, fun m ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq] at hd
        rw [Finset.mem_coe, Finset.mem_Icc]
        by_contra hout
        refine hd ?_
        dsimp only [Λ]
        split_ifs with hpos
        · have := le_max_right (μ.colLen 0) (ν.colLen 0)
          exact dropRows_eq_bot_of_colLen_le (by omega)
        · have := le_max_left (μ.colLen 0) (ν.colLen 0)
          exact dropRows_eq_bot_of_colLen_le (by omega)
      · rcases d with _ | d
        · simpa only [Nat.cast_zero, zero_add, hΛ0, hΛ1] using h
        · have hp1 : (0 : ℤ) < ((d + 1 : ℕ) : ℤ) := by omega
          have hp2 : (0 : ℤ) < ((d + 1 : ℕ) : ℤ) + 1 := by omega
          have ha2 : ((((d + 1 : ℕ) : ℤ) + 1)).natAbs = d + 2 := by
            exact_mod_cast Int.natAbs_natCast (d + 2)
          dsimp only [Λ]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp1 hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hp2 hn,
            Int.natAbs_natCast, ha2, Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega]
          exact interlacedBy_dropRows_succ ν d
      · have hn1 : ¬ (0 : ℤ) < -((m : ℤ)) := by omega
        have hn2 : ¬ (0 : ℤ) < -(((m + 1 : ℕ) : ℤ)) := by omega
        dsimp only [Λ]
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hn1,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hn2,
          neg_neg, neg_neg, Int.natAbs_natCast, Int.natAbs_natCast]
        exact interlacedBy_dropRows_succ μ m
    let π := PlanePartition.diagSliceEquiv.symm ⟨Λ, hchain⟩
    have hslice (d : ℤ) : π.diagSlice d = Λ d := by
      rw [← PlanePartition.diagSliceEquiv_apply,
        PlanePartition.diagSliceEquiv.apply_symm_apply ⟨Λ, hchain⟩]
    exact ⟨π, (hslice 0).trans hΛ0, (hslice 1).trans hΛ1⟩
  · have hstep := (PlanePartition.isInterlacingDiagChain_iff.mp
      π.isInterlacingDiagChain_diagSlice).2.1 0
    simpa only [Nat.cast_zero, zero_add, h0, h1] using hstep

/-- **Three-way equivalence of Young-diagram row interlacing**: row interlacing `μ.InterlacedBy ν`,
containment `ν ≤ μ` with column-length differences at most `1`, and realization as adjacent
diagonal slices `(π.diagSlice 0, π.diagSlice 1)` of a plane partition `π` are equivalent. -/
theorem interlacedBy_tfae (μ ν : YoungDiagram) :
    List.TFAE [μ.InterlacedBy ν,
      ν ≤ μ ∧ ∀ j : ℕ, μ.colLen j - ν.colLen j ≤ 1,
      ∃ π : PlanePartition, π.diagSlice 0 = μ ∧ π.diagSlice 1 = ν] := by
  tfae_have 1 ↔ 2 := interlacedBy_iff_le_and_colLen_sub_le_one
  tfae_have 1 ↔ 3 := interlacedBy_iff_exists_planePartition_diagSlice
  tfae_finish

/-- Consecutive staircase Young diagrams satisfy row interlacing:
`(staircase (m + 1)).InterlacedBy (staircase m)`. -/
theorem interlacedBy_staircase_succ (m : ℕ) :
    (staircase (m + 1)).InterlacedBy (staircase m) :=
  interlacedBy_iff.mpr fun i ↦ by rw [rowLen_staircase, rowLen_staircase, rowLen_staircase]; omega

/-- Consecutive staircase Young diagrams satisfy column interlacing (vertical-strip containment):
`(staircase (m + 1)).IsVerticalStrip (staircase m)`. -/
theorem isVerticalStrip_staircase_succ (m : ℕ) :
    (staircase (m + 1)).IsVerticalStrip (staircase m) := by
  rw [isVerticalStrip_iff_interlacedBy_transpose, staircase_transpose, staircase_transpose]
  exact interlacedBy_staircase_succ m

/-! ### 2. Maya bead sets, Maya edge sequences, and signed interlacing relations -/

/-- The **Maya bead set** $S(\nu) = \{\nu_j - j - 1 \mid j \in \mathbb{N}\} \subseteq \mathbb{Z}$
of a Young diagram `ν`, defined as the charge-$(-1)$ shifted $\beta$-set
`ν.shiftedBetaSet (-1)`. -/
def mayaBeadSet (ν : YoungDiagram) : Set ℤ := ν.shiftedBetaSet (-1)

/-- Definitional formula for `YoungDiagram.mayaBeadSet` via `YoungDiagram.shiftedBetaSet`. -/
theorem mayaBeadSet_def (ν : YoungDiagram) : ν.mayaBeadSet = ν.shiftedBetaSet (-1) := (rfl)

/-- Membership characterization for `YoungDiagram.mayaBeadSet`: `t ∈ ν.mayaBeadSet` if and only if
`t = ν_j - j - 1` for some `j : ℕ`. -/
theorem mem_mayaBeadSet_iff {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.mayaBeadSet ↔ ∃ j : ℕ, (ν.rowLen j : ℤ) - (j : ℤ) - 1 = t := by
  rw [mayaBeadSet_def, mem_shiftedBetaSet_iff]
  exact exists_congr fun j ↦ by rw [intBetaNumber_apply]; omega

/-- Bridge between `YoungDiagram.mayaBeadSet` and `YoungDiagram.intBetaNumber`:
`t ∈ ν.mayaBeadSet` if and only if `ν.intBetaNumber j - 1 = t` for some `j : ℕ`. -/
theorem mem_mayaBeadSet_iff_intBetaNumber {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.mayaBeadSet ↔ ∃ j : ℕ, ν.intBetaNumber j - 1 = t := by
  rw [mayaBeadSet_def, mem_shiftedBetaSet_iff]
  exact exists_congr fun j ↦ by omega

/-- Shift relation between `YoungDiagram.mayaBeadSet` and the unshifted $\beta$-number range:
`t ∈ ν.mayaBeadSet` if and only if `t + 1 ∈ Set.range ν.intBetaNumber`. -/
theorem mem_mayaBeadSet_iff_add_one_mem_range_intBetaNumber {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.mayaBeadSet ↔ t + 1 ∈ Set.range ν.intBetaNumber := by
  rw [mem_mayaBeadSet_iff_intBetaNumber, Set.mem_range]
  exact exists_congr fun j ↦ by omega

/-- Every Maya bead set `ν.mayaBeadSet` is a Maya set in the sense of `Abacus.IsMayaSet`. -/
theorem isMayaSet_mayaBeadSet (ν : YoungDiagram) : Abacus.IsMayaSet ν.mayaBeadSet :=
  Abacus.isMayaSet_shiftedBetaSet (-1) ν

/-- The Maya bead set determines the Young diagram uniquely. -/
@[simp]
theorem mayaBeadSet_inj {ν₁ ν₂ : YoungDiagram} :
    ν₁.mayaBeadSet = ν₂.mayaBeadSet ↔ ν₁ = ν₂ := by
  rw [mayaBeadSet_def, mayaBeadSet_def, shiftedBetaSet_inj]; simp

/-- The Maya bead set of the empty Young diagram `⊥` is the negative integer ray `{t | t < 0}`. -/
@[simp]
theorem mayaBeadSet_bot : (⊥ : YoungDiagram).mayaBeadSet = {t : ℤ | t < 0} := by
  rw [mayaBeadSet_def, shiftedBetaSet_bot]; ext t; simp only [Set.mem_ofPred_eq]; omega

/-- Every integer strictly below `-ν.colLen 0` belongs to `ν.mayaBeadSet`. -/
theorem mem_mayaBeadSet_of_lt {ν : YoungDiagram} {t : ℤ} (ht : t < -(ν.colLen 0 : ℤ)) :
    t ∈ ν.mayaBeadSet := by
  refine mem_mayaBeadSet_iff.mpr ⟨(-t - 1).toNat, ?_⟩
  rw [rowLen_eq_zero_iff.mpr (by omega), Int.toNat_of_nonneg (by omega)]; omega

/-- No integer `t ≥ ν.rowLen 0` belongs to `ν.mayaBeadSet`. -/
theorem notMem_mayaBeadSet_of_ge {ν : YoungDiagram} {t : ℤ} (ht : (ν.rowLen 0 : ℤ) ≤ t) :
    t ∉ ν.mayaBeadSet := fun hmem ↦ by
  obtain ⟨j, hj⟩ := mem_mayaBeadSet_iff.mp hmem
  have := ν.rowLen_anti 0 j (Nat.zero_le j); omega

/-- Computable decidability of membership in `YoungDiagram.mayaBeadSet`, checking `t < -ν.colLen 0`
or bounded row indices `j ∈ Finset.range (ν.colLen 0)`. -/
instance decidableMemMayaBeadSet (ν : YoungDiagram) : DecidablePred (· ∈ ν.mayaBeadSet) :=
  fun t ↦ decidable_of_iff
    (t < -(ν.colLen 0 : ℤ) ∨
      ∃ j ∈ Finset.range (ν.colLen 0), (ν.rowLen j : ℤ) - (j : ℤ) - 1 = t)
    ⟨fun h ↦ h.elim mem_mayaBeadSet_of_lt fun ⟨j, _, hj⟩ ↦ mem_mayaBeadSet_iff.mpr ⟨j, hj⟩,
     fun ht ↦ by
      obtain ⟨j, hj⟩ := mem_mayaBeadSet_iff.mp ht
      by_cases hjlt : j < ν.colLen 0
      · exact Or.inr ⟨j, Finset.mem_range.mpr hjlt, hj⟩
      · rw [rowLen_eq_zero_iff.mpr (not_lt.mp hjlt)] at hj
        exact Or.inl (by omega)⟩

/-- **Column-hole characterization of the complement of `YoungDiagram.mayaBeadSet`**: an integer
`t` lies outside `ν.mayaBeadSet` if and only if `t = j - ν.colLen j` for some column index `j : ℕ`.
-/
theorem notMem_mayaBeadSet_iff {ν : YoungDiagram} {t : ℤ} :
    t ∉ ν.mayaBeadSet ↔ ∃ j : ℕ, (j : ℤ) - (ν.colLen j : ℤ) = t := by
  refine ⟨fun ht ↦ ?_, fun ⟨j, hj⟩ hmem ↦ ?_⟩
  · classical
    have hex : ∃ i : ℕ, (ν.rowLen i : ℤ) - (i : ℤ) - 1 ≤ t :=
      ⟨ν.colLen 0 + (-t).toNat, by
        rw [rowLen_eq_zero_iff.mpr (Nat.le_add_right _ _)]; omega⟩
    let i₀ := Nat.find hex
    have hi₀ : (ν.rowLen i₀ : ℤ) - (i₀ : ℤ) - 1 ≤ t := Nat.find_spec hex
    have hlt : (ν.rowLen i₀ : ℤ) - (i₀ : ℤ) - 1 < t :=
      lt_of_le_of_ne hi₀ fun heq ↦ ht (mem_mayaBeadSet_iff.mpr ⟨i₀, heq⟩)
    let j₀ := (t + (i₀ : ℤ)).toNat
    have hj₀ : (j₀ : ℤ) = t + (i₀ : ℤ) := Int.toNat_of_nonneg (by omega)
    have hcol_le : ν.colLen j₀ ≤ i₀ :=
      not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
    have hi₀_le : i₀ ≤ ν.colLen j₀ := by
      rcases eq_or_ne i₀ 0 with hi0 | hpos
      · omega
      · have hprev := Nat.find_min hex (by omega : i₀ - 1 < i₀)
        have hmem' : (i₀ - 1, j₀) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
        have := mem_iff_lt_colLen.mp hmem'
        omega
    exact ⟨j₀, by omega⟩
  · obtain ⟨i, hi⟩ := mem_mayaBeadSet_iff.mp hmem
    have := ν.rowLen_add_colLen_ne_add_add_one i j
    omega

/-- Transpose duality on Maya bead sets: `t ∈ ν.transpose.mayaBeadSet` if and only if
`-t - 1 ∉ ν.mayaBeadSet`. -/
theorem mem_mayaBeadSet_transpose {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.transpose.mayaBeadSet ↔ -t - 1 ∉ ν.mayaBeadSet := by
  rw [notMem_mayaBeadSet_iff, mem_mayaBeadSet_iff]
  exact exists_congr fun j ↦ by rw [rowLen_transpose]; omega

/-- The **Maya edge sequence** $\nu_{\mathrm{edge}} \colon \mathbb{Z} \to \{\pm 1\}$ of a Young
diagram `ν`, taking value `1` on `ν.mayaBeadSet` and `-1` on its complement. -/
def edgeSeq (ν : YoungDiagram) (t : ℤ) : ℤ := if t ∈ ν.mayaBeadSet then 1 else -1

/-- Definitional `if`-formula for `YoungDiagram.edgeSeq`. -/
theorem edgeSeq_def (ν : YoungDiagram) (t : ℤ) :
    ν.edgeSeq t = if t ∈ ν.mayaBeadSet then 1 else -1 := (rfl)

/-- The Maya edge sequence of the empty diagram `⊥` is `1` for `t < 0` and `-1` for `0 ≤ t`. -/
@[simp, grind =]
theorem edgeSeq_bot (t : ℤ) : (⊥ : YoungDiagram).edgeSeq t = if t < 0 then 1 else -1 := by
  simp [edgeSeq_def]

/-- `ν.edgeSeq t = 1` if and only if `t ∈ ν.mayaBeadSet`. -/
@[simp, grind =]
theorem edgeSeq_eq_one_iff {ν : YoungDiagram} {t : ℤ} :
    ν.edgeSeq t = 1 ↔ t ∈ ν.mayaBeadSet := by
  rw [edgeSeq_def]; split_ifs with h <;> simp [h]

/-- `ν.edgeSeq t = -1` if and only if `t ∉ ν.mayaBeadSet`. -/
@[simp, grind =]
theorem edgeSeq_eq_neg_one_iff {ν : YoungDiagram} {t : ℤ} :
    ν.edgeSeq t = -1 ↔ t ∉ ν.mayaBeadSet := by
  rw [edgeSeq_def]; split_ifs with h <;> simp [h]

/-- Every value of `YoungDiagram.edgeSeq` is either `1` or `-1`. -/
theorem edgeSeq_mem_pair (ν : YoungDiagram) (t : ℤ) :
    ν.edgeSeq t = 1 ∨ ν.edgeSeq t = -1 := by
  rw [edgeSeq_def]; split_ifs with h; · exact Or.inl rfl
  exact Or.inr rfl

/-- Every value of `YoungDiagram.edgeSeq` is nonzero. -/
theorem edgeSeq_ne_zero (ν : YoungDiagram) (t : ℤ) : ν.edgeSeq t ≠ 0 := by
  rcases ν.edgeSeq_mem_pair t with h | h <;> omega

/-- Squaring `YoungDiagram.edgeSeq` yields `1` everywhere on `ℤ`. -/
@[simp]
theorem edgeSeq_sq (ν : YoungDiagram) (t : ℤ) : ν.edgeSeq t ^ 2 = 1 := by
  rcases ν.edgeSeq_mem_pair t with h | h <;> rw [h] <;> rfl

/-- Transpose reflection identity for `YoungDiagram.edgeSeq`:
`ν.transpose.edgeSeq t = -ν.edgeSeq (-t - 1)`. -/
theorem edgeSeq_transpose (ν : YoungDiagram) (t : ℤ) :
    ν.transpose.edgeSeq t = -ν.edgeSeq (-t - 1) := by
  simp only [edgeSeq_def, mem_mayaBeadSet_transpose]
  by_cases h : -t - 1 ∈ ν.mayaBeadSet <;> simp [h]

/-- Explicit set decomposition of the Maya bead set of `YoungDiagram.staircase m`:
`(staircase m).mayaBeadSet = {m - 1 - 2 * j | j < m} ∪ {t | t < -m}`. -/
theorem mayaBeadSet_staircase (m : ℕ) :
    (staircase m).mayaBeadSet =
      {t : ℤ | ∃ j < m, (m : ℤ) - 1 - 2 * (j : ℤ) = t} ∪ {t : ℤ | t < -(m : ℤ)} := by
  ext t
  simp only [mem_mayaBeadSet_iff, rowLen_staircase, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hjm : j < m
    · exact Or.inl ⟨j, hjm, by omega⟩
    · rw [Nat.sub_eq_zero_of_le (not_lt.mp hjm)] at hj
      exact Or.inr (by omega)
  · rcases h with ⟨j, hjm, hj⟩ | hlt
    · exact ⟨j, by omega⟩
    · refine ⟨(-t - 1).toNat, ?_⟩
      rw [Nat.sub_eq_zero_of_le (by omega), Int.toNat_of_nonneg (by omega)]
      omega

/-- Parity characterization of membership in `(staircase m).mayaBeadSet`. -/
theorem mem_mayaBeadSet_staircase_iff {m : ℕ} {t : ℤ} :
    t ∈ (staircase m).mayaBeadSet ↔
      t < -(m : ℤ) ∨ (-(m : ℤ) ≤ t ∧ t < (m : ℤ) ∧ (t + (m : ℤ)) % 2 = 1) := by
  rw [mayaBeadSet_staircase, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨j, hjm, rfl⟩ | hlt
    · exact Or.inr ⟨by omega, by omega, by omega⟩
    · exact Or.inl hlt
  · rcases h with hlt | ⟨hlow, hhigh, hpar⟩
    · exact Or.inr hlt
    · exact Or.inl ⟨(((m : ℤ) - 1 - t) / 2).toNat, by omega, by omega⟩

/-- Closed piecewise evaluation of the Maya edge sequence `(staircase m).edgeSeq t` for all
`m : ℕ` and `t : ℤ`. -/
theorem edgeSeq_staircase (m : ℕ) (t : ℤ) :
    (staircase m).edgeSeq t =
      if t < -(m : ℤ) then 1
      else if t < (m : ℤ) then (if (t + (m : ℤ)) % 2 = 1 then 1 else -1)
      else -1 := by
  by_cases hm : t ∈ (staircase m).mayaBeadSet
  · rw [edgeSeq_eq_one_iff.mpr hm]
    have hiff := mem_mayaBeadSet_staircase_iff.mp hm
    split_ifs <;> omega
  · rw [edgeSeq_eq_neg_one_iff.mpr hm]
    rw [mem_mayaBeadSet_staircase_iff] at hm
    split_ifs <;> omega

/-- Alternating evaluation of `(staircase (2 * r)).edgeSeq t` inside the active core window
`[-2 * r, 2 * r)`. -/
theorem edgeSeq_staircase_two_mul {r : ℕ} {t : ℤ} (hlow : -2 * (r : ℤ) ≤ t)
    (hhigh : t < 2 * (r : ℤ)) :
    (staircase (2 * r)).edgeSeq t = if t % 2 = 1 then 1 else -1 := by
  rw [edgeSeq_staircase]
  have hnlt : ¬ t < -(((2 * r : ℕ) : ℤ)) := by push_cast; omega
  have hlt : t < ((2 * r : ℕ) : ℤ) := by push_cast; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  split_ifs <;> push_cast at * <;> omega

/-- Alternating evaluation of `(staircase (2 * r + 1)).edgeSeq t` inside the active core window
`[-(2 * r + 1), 2 * r + 1)`. -/
theorem edgeSeq_staircase_two_mul_add_one {r : ℕ} {t : ℤ} (hlow : -(2 * (r : ℤ) + 1) ≤ t)
    (hhigh : t < 2 * (r : ℤ) + 1) :
    (staircase (2 * r + 1)).edgeSeq t = if t % 2 = 0 then 1 else -1 := by
  rw [edgeSeq_staircase]
  have hnlt : ¬ t < -(((2 * r + 1 : ℕ) : ℤ)) := by push_cast; omega
  have hlt : t < ((2 * r + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  split_ifs <;> push_cast at * <;> omega

/-- At `m - 1 - 2 * j` (`j < m`), the staircase Maya edge sequence equals `1`. -/
@[simp]
theorem edgeSeq_staircase_sub_one_sub_two_mul {m j : ℕ} (hj : j < m) :
    (staircase m).edgeSeq ((m : ℤ) - 1 - 2 * (j : ℤ)) = 1 := by
  rw [edgeSeq_eq_one_iff, mayaBeadSet_staircase]
  exact Set.mem_union_left _ ⟨j, hj, rfl⟩

/-- At `m - 2 - 2 * j` (`j < m`), the staircase Maya edge sequence equals `-1`. -/
@[simp]
theorem edgeSeq_staircase_sub_two_sub_two_mul {m j : ℕ} (hj : j < m) :
    (staircase m).edgeSeq ((m : ℤ) - 2 - 2 * (j : ℤ)) = -1 := by
  rw [edgeSeq_eq_neg_one_iff, mem_mayaBeadSet_staircase_iff]
  omega

/-- The finite set $S_+(\nu) = \{t \in \mathbb{Z} \mid 0 \le t \wedge t \in S(\nu)\}$ of
nonnegative Maya beads of a Young diagram `ν`. -/
def mayaPosBeads (ν : YoungDiagram) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) (ν.rowLen 0 : ℤ)).filter (· ∈ ν.mayaBeadSet)

/-- Definitional formula for `YoungDiagram.mayaPosBeads`. -/
theorem mayaPosBeads_def (ν : YoungDiagram) :
    ν.mayaPosBeads = (Finset.Ico (0 : ℤ) (ν.rowLen 0 : ℤ)).filter (· ∈ ν.mayaBeadSet) := (rfl)

/-- Membership in `YoungDiagram.mayaPosBeads`: `t ∈ ν.mayaPosBeads` iff `0 ≤ t` and
`t ∈ ν.mayaBeadSet`. -/
@[simp, grind =]
theorem mem_mayaPosBeads {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.mayaPosBeads ↔ 0 ≤ t ∧ t ∈ ν.mayaBeadSet := by
  rw [mayaPosBeads_def, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨h0, _⟩, ht⟩ ↦ ⟨h0, ht⟩,
    fun ⟨h0, ht⟩ ↦ ⟨⟨h0, not_le.mp fun hge ↦ notMem_mayaBeadSet_of_ge hge ht⟩, ht⟩⟩

/-- The finite set $S_-(\nu) = \{t \in \mathbb{Z} \mid t < 0 \wedge t \notin S(\nu)\}$ of negative
Maya holes of a Young diagram `ν`. -/
def mayaNegHoles (ν : YoungDiagram) : Finset ℤ :=
  (Finset.Ico (-(ν.colLen 0 : ℤ)) (0 : ℤ)).filter (· ∉ ν.mayaBeadSet)

/-- Definitional formula for `YoungDiagram.mayaNegHoles`. -/
theorem mayaNegHoles_def (ν : YoungDiagram) :
    ν.mayaNegHoles = (Finset.Ico (-(ν.colLen 0 : ℤ)) (0 : ℤ)).filter (· ∉ ν.mayaBeadSet) := (rfl)

/-- Membership in `YoungDiagram.mayaNegHoles`: `t ∈ ν.mayaNegHoles` iff `t < 0` and
`t ∉ ν.mayaBeadSet`. -/
@[simp, grind =]
theorem mem_mayaNegHoles {ν : YoungDiagram} {t : ℤ} :
    t ∈ ν.mayaNegHoles ↔ t < 0 ∧ t ∉ ν.mayaBeadSet := by
  rw [mayaNegHoles_def, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨_, h0⟩, ht⟩ ↦ ⟨h0, ht⟩,
    fun ⟨h0, ht⟩ ↦ ⟨⟨not_lt.mp fun hlt ↦ ht (mem_mayaBeadSet_of_lt hlt), h0⟩, ht⟩⟩

/-- **Signed row-interlacing relation** $\xi_1 \prec\succ_\tau \xi_2$: holds when `τ = 1` and
`ξ₂.InterlacedBy ξ₁` ($\xi_1 \prec \xi_2$), or `τ = -1` and `ξ₁.InterlacedBy ξ₂`
($\xi_1 \succ \xi_2$); false for `τ ∉ {1, -1}`. -/
def SignedInterlaced (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) : Prop :=
  (τ = 1 ∧ ξ₂.InterlacedBy ξ₁) ∨ (τ = -1 ∧ ξ₁.InterlacedBy ξ₂)

/-- Definitional disjunction formula for `YoungDiagram.SignedInterlaced`. -/
theorem signedInterlaced_def (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    SignedInterlaced τ ξ₁ ξ₂ =
      ((τ = 1 ∧ ξ₂.InterlacedBy ξ₁) ∨ (τ = -1 ∧ ξ₁.InterlacedBy ξ₂)) := (rfl)

/-- At `τ = 1`, `SignedInterlaced 1 ξ₁ ξ₂` is `ξ₂.InterlacedBy ξ₁` ($\xi_1 \prec \xi_2$). -/
@[simp, grind =]
theorem signedInterlaced_one (ξ₁ ξ₂ : YoungDiagram) :
    SignedInterlaced 1 ξ₁ ξ₂ ↔ ξ₂.InterlacedBy ξ₁ := by
  simp [SignedInterlaced]

/-- At `τ = -1`, `SignedInterlaced (-1) ξ₁ ξ₂` is `ξ₁.InterlacedBy ξ₂` ($\xi_1 \succ \xi_2$). -/
@[simp, grind =]
theorem signedInterlaced_neg_one (ξ₁ ξ₂ : YoungDiagram) :
    SignedInterlaced (-1) ξ₁ ξ₂ ↔ ξ₁.InterlacedBy ξ₂ := by
  simp [SignedInterlaced]

/-- Computable decidability of `YoungDiagram.SignedInterlaced`. -/
instance decidableSignedInterlaced (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    Decidable (SignedInterlaced τ ξ₁ ξ₂) :=
  inferInstanceAs
    (Decidable ((τ = 1 ∧ ξ₂.InterlacedBy ξ₁) ∨ (τ = -1 ∧ ξ₁.InterlacedBy ξ₂)))

/-- **Signed column-interlacing relation** $\xi_1 \prec\succ'_\tau \xi_2$: holds when `τ = 1` and
`ξ₂.IsVerticalStrip ξ₁` ($\xi_1 \prec' \xi_2$), or `τ = -1` and `ξ₁.IsVerticalStrip ξ₂`
($\xi_1 \succ' \xi_2$); false for `τ ∉ {1, -1}`. -/
def SignedColInterlaced (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) : Prop :=
  (τ = 1 ∧ ξ₂.IsVerticalStrip ξ₁) ∨ (τ = -1 ∧ ξ₁.IsVerticalStrip ξ₂)

/-- Definitional disjunction formula for `YoungDiagram.SignedColInterlaced`. -/
theorem signedColInterlaced_def (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    SignedColInterlaced τ ξ₁ ξ₂ =
      ((τ = 1 ∧ ξ₂.IsVerticalStrip ξ₁) ∨ (τ = -1 ∧ ξ₁.IsVerticalStrip ξ₂)) := (rfl)

/-- At `τ = 1`, `SignedColInterlaced 1 ξ₁ ξ₂` is `ξ₂.IsVerticalStrip ξ₁` ($\xi_1 \prec' \xi_2$). -/
@[simp, grind =]
theorem signedColInterlaced_one (ξ₁ ξ₂ : YoungDiagram) :
    SignedColInterlaced 1 ξ₁ ξ₂ ↔ ξ₂.IsVerticalStrip ξ₁ := by
  simp [SignedColInterlaced]

/-- At `τ = -1`, `SignedColInterlaced (-1) ξ₁ ξ₂` is `ξ₁.IsVerticalStrip ξ₂`
($\xi_1 \succ' \xi_2$). -/
@[simp, grind =]
theorem signedColInterlaced_neg_one (ξ₁ ξ₂ : YoungDiagram) :
    SignedColInterlaced (-1) ξ₁ ξ₂ ↔ ξ₁.IsVerticalStrip ξ₂ := by
  simp [SignedColInterlaced]

/-- Computable decidability of `YoungDiagram.SignedColInterlaced`. -/
instance decidableSignedColInterlaced (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    Decidable (SignedColInterlaced τ ξ₁ ξ₂) :=
  inferInstanceAs
    (Decidable ((τ = 1 ∧ ξ₂.IsVerticalStrip ξ₁) ∨ (τ = -1 ∧ ξ₁.IsVerticalStrip ξ₂)))

/-- Transpose compatibility between signed column interlacing and signed row interlacing:
`SignedColInterlaced τ ξ₁ ξ₂ ↔ SignedInterlaced τ ξ₁.transpose ξ₂.transpose`. -/
theorem signedColInterlaced_iff_transpose {τ : ℤ} {ξ₁ ξ₂ : YoungDiagram} :
    SignedColInterlaced τ ξ₁ ξ₂ ↔ SignedInterlaced τ ξ₁.transpose ξ₂.transpose := by
  simp only [SignedColInterlaced, SignedInterlaced, isVerticalStrip_iff_interlacedBy_transpose]

/-- Negating the sign swaps the arguments of `YoungDiagram.SignedInterlaced`. -/
theorem signedInterlaced_neg (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    SignedInterlaced (-τ) ξ₁ ξ₂ ↔ SignedInterlaced τ ξ₂ ξ₁ := by
  simp only [SignedInterlaced]
  constructor <;> rintro (⟨h, hi⟩ | ⟨h, hi⟩)
  · exact Or.inr ⟨by omega, hi⟩
  · exact Or.inl ⟨by omega, hi⟩
  · exact Or.inr ⟨by omega, hi⟩
  · exact Or.inl ⟨by omega, hi⟩

/-- Negating the sign swaps the arguments of `YoungDiagram.SignedColInterlaced`. -/
theorem signedColInterlaced_neg (τ : ℤ) (ξ₁ ξ₂ : YoungDiagram) :
    SignedColInterlaced (-τ) ξ₁ ξ₂ ↔ SignedColInterlaced τ ξ₂ ξ₁ := by
  simp only [SignedColInterlaced]
  constructor <;> rintro (⟨h, hi⟩ | ⟨h, hi⟩)
  · exact Or.inr ⟨by omega, hi⟩
  · exact Or.inl ⟨by omega, hi⟩
  · exact Or.inr ⟨by omega, hi⟩
  · exact Or.inl ⟨by omega, hi⟩

/-! ### 3. Charge-zero property and hook-inversion bijection -/

/-- **Negative-ray stabilization of `YoungDiagram.edgeSeq`**: for `t < -ν.colLen 0`,
`ν.edgeSeq t = 1`. -/
theorem edgeSeq_eq_one_of_lt {ν : YoungDiagram} {t : ℤ} (ht : t < -(ν.colLen 0 : ℤ)) :
    ν.edgeSeq t = 1 :=
  edgeSeq_eq_one_iff.mpr (mem_mayaBeadSet_of_lt ht)

/-- **Positive-ray stabilization of `YoungDiagram.edgeSeq`**: for `ν.rowLen 0 ≤ t`,
`ν.edgeSeq t = -1`. -/
theorem edgeSeq_eq_neg_one_of_ge {ν : YoungDiagram} {t : ℤ} (ht : (ν.rowLen 0 : ℤ) ≤ t) :
    ν.edgeSeq t = -1 :=
  edgeSeq_eq_neg_one_iff.mpr (notMem_mayaBeadSet_of_ge ht)

/-- The empty Young diagram `⊥` has no nonnegative Maya beads. -/
@[simp]
theorem mayaPosBeads_bot : (⊥ : YoungDiagram).mayaPosBeads = ∅ := by
  ext t; simp [mayaBeadSet_bot]

/-- The empty Young diagram `⊥` has no negative Maya holes. -/
@[simp]
theorem mayaNegHoles_bot : (⊥ : YoungDiagram).mayaNegHoles = ∅ := by
  ext t; simp [mayaBeadSet_bot]

/-- **Charge-zero identity for Maya edge sequences**: for every Young diagram `ν`, the number of
nonnegative Maya beads equals the number of negative Maya holes (`|S_+(ν)| = |S_-(ν)|`). -/
theorem card_mayaPosBeads_eq_card_mayaNegHoles (ν : YoungDiagram) :
    ν.mayaPosBeads.card = ν.mayaNegHoles.card := by
  let N : ℕ := max (ν.rowLen 0) (ν.colLen 0)
  have hrowN : ν.rowLen 0 ≤ N := le_max_left _ _
  have hcolN : ν.colLen 0 ≤ N := le_max_right _ _
  let f : ℕ → ℤ := fun j ↦ (ν.rowLen j : ℤ) - (j : ℤ) - 1
  have hf_inj : Function.Injective f := fun i j hij ↦
    ν.strictAnti_intBetaNumber.injective (by simp only [f, intBetaNumber_apply] at hij ⊢; omega)
  let I := (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter (· ∈ ν.mayaBeadSet)
  have hI_eq_img : I = (Finset.range N).image f := by
    ext t
    simp only [I, f, Finset.mem_filter, Finset.mem_Ico, mem_mayaBeadSet_iff, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨⟨hlow, _⟩, ⟨j, hj⟩⟩ ↦ ⟨j, ?_, hj⟩, fun ⟨j, hjN, hj⟩ ↦ ?_⟩
    · by_contra hge
      rw [rowLen_eq_zero_iff.mpr (hcolN.trans (not_lt.mp hge))] at hj
      omega
    · have hle0 := ν.rowLen_anti 0 j (Nat.zero_le j)
      exact ⟨⟨by omega, by omega⟩, ⟨j, hj⟩⟩
  have hI_card : I.card = N := by
    rw [hI_eq_img, Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  let Ineg := (Finset.Ico (-(N : ℤ)) (0 : ℤ)).filter (· ∈ ν.mayaBeadSet)
  have hI_union : I = Ineg ∪ ν.mayaPosBeads := by
    ext t
    simp only [I, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, mem_mayaPosBeads]
    refine ⟨fun ⟨⟨hlow, hhigh⟩, ht⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases ht0 : t < 0
      · exact Or.inl ⟨⟨hlow, ht0⟩, ht⟩
      · exact Or.inr ⟨not_lt.mp ht0, ht⟩
    · rcases h with ⟨⟨hlow, ht0⟩, ht⟩ | ⟨ht0, ht⟩
      · exact ⟨⟨hlow, by omega⟩, ht⟩
      · have hlt_row : t < (ν.rowLen 0 : ℤ) := not_le.mp fun hge ↦ notMem_mayaBeadSet_of_ge hge ht
        exact ⟨⟨by omega, by omega⟩, ht⟩
  have hdisj : Disjoint Ineg ν.mayaPosBeads :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have ht1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
      have ht2 := (mem_mayaPosBeads.mp h2).1
      omega
  have hI_split : I.card = Ineg.card + ν.mayaPosBeads.card := by
    rw [hI_union, Finset.card_union_of_disjoint hdisj]
  have hholes_eq :
      (Finset.Ico (-(N : ℤ)) (0 : ℤ)).filter (fun t ↦ ¬ t ∈ ν.mayaBeadSet) = ν.mayaNegHoles := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_mayaNegHoles]
    exact ⟨fun ⟨⟨_, ht0⟩, hnot⟩ ↦ ⟨ht0, hnot⟩, fun ⟨ht0, hnot⟩ ↦
      ⟨⟨not_lt.mp fun hlt ↦ hnot (mem_mayaBeadSet_of_lt (by omega)), ht0⟩, hnot⟩⟩
  have hneg_total : Ineg.card + ν.mayaNegHoles.card = N := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Ico (-(N : ℤ)) (0 : ℤ))
      (· ∈ ν.mayaBeadSet)
    change Ineg.card + _ = _ at hsum
    rw [hholes_eq, Int.card_Ico] at hsum
    omega
  omega

/-- A Young diagram `ν` has empty positive Maya bead set `S_+(ν)` if and only if `ν = ⊥`. -/
@[simp]
theorem mayaPosBeads_eq_empty_iff {ν : YoungDiagram} : ν.mayaPosBeads = ∅ ↔ ν = ⊥ := by
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ mayaPosBeads_bot⟩
  by_contra hne
  have h00 : (0, 0) ∈ ν := by
    by_contra hnot
    refine hne (rowLen_injective (funext fun i ↦ ?_))
    rw [rowLen_bot]
    have hrow0 : ν.rowLen 0 = 0 := by
      have := mt mem_iff_lt_rowLen.mpr hnot; omega
    have := ν.rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hpos : 1 ≤ ν.rowLen 0 := mem_iff_lt_rowLen.mp h00
  have hmem : (ν.rowLen 0 : ℤ) - 1 ∈ ν.mayaPosBeads :=
    mem_mayaPosBeads.mpr ⟨by omega, mem_mayaBeadSet_iff.mpr ⟨0, by omega⟩⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

/-- A Young diagram `ν` has empty negative Maya hole set `S_-(ν)` if and only if `ν = ⊥`. -/
@[simp]
theorem mayaNegHoles_eq_empty_iff {ν : YoungDiagram} : ν.mayaNegHoles = ∅ ↔ ν = ⊥ := by
  rw [← Finset.card_eq_zero, ← card_mayaPosBeads_eq_card_mayaNegHoles, Finset.card_eq_zero,
    mayaPosBeads_eq_empty_iff]

/-- The finite set $\mathcal{H}(\nu)$ of **Maya edge-sequence hook inversions** of a Young diagram
`ν`, consisting of all pairs `(t₁, t₂) ∈ ℤ × ℤ` with `t₁ < t₂`, `ν.edgeSeq t₁ = -1`, and
`ν.edgeSeq t₂ = 1`. -/
def edgeHookInversions (ν : YoungDiagram) : Finset (ℤ × ℤ) :=
  let I := Finset.Ico (-(ν.colLen 0 : ℤ)) (ν.rowLen 0 : ℤ)
  (I ×ˢ I).filter fun p ↦ p.1 < p.2 ∧ ν.edgeSeq p.1 = -1 ∧ ν.edgeSeq p.2 = 1

/-- Definitional formula for `YoungDiagram.edgeHookInversions`. -/
theorem edgeHookInversions_def (ν : YoungDiagram) :
    ν.edgeHookInversions =
      (Finset.Ico (-(ν.colLen 0 : ℤ)) (ν.rowLen 0 : ℤ) ×ˢ
        Finset.Ico (-(ν.colLen 0 : ℤ)) (ν.rowLen 0 : ℤ)).filter
          fun p ↦ p.1 < p.2 ∧ ν.edgeSeq p.1 = -1 ∧ ν.edgeSeq p.2 = 1 := (rfl)

/-- Membership characterization for `YoungDiagram.edgeHookInversions`:
`p ∈ ν.edgeHookInversions ↔ p.1 < p.2 ∧ ν.edgeSeq p.1 = -1 ∧ ν.edgeSeq p.2 = 1`. -/
@[simp, grind =]
theorem mem_edgeHookInversions {ν : YoungDiagram} {p : ℤ × ℤ} :
    p ∈ ν.edgeHookInversions ↔ p.1 < p.2 ∧ ν.edgeSeq p.1 = -1 ∧ ν.edgeSeq p.2 = 1 := by
  rw [edgeHookInversions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  refine ⟨fun h ↦ h.2, fun ⟨hlt, h1, h2⟩ ↦ ⟨?_, hlt, h1, h2⟩⟩
  have hlow : -(ν.colLen 0 : ℤ) ≤ p.1 :=
    not_lt.mp fun h ↦ absurd (edgeSeq_eq_one_of_lt h) (by omega)
  have hhigh : p.2 < (ν.rowLen 0 : ℤ) :=
    not_le.mp fun h ↦ absurd (edgeSeq_eq_neg_one_of_ge h) (by omega)
  exact ⟨⟨hlow, by omega⟩, ⟨by omega, hhigh⟩⟩

/-- The empty Young diagram `⊥` has no Maya edge-sequence hook inversions. -/
@[simp]
theorem edgeHookInversions_bot : (⊥ : YoungDiagram).edgeHookInversions = ∅ := by
  ext ⟨t₁, t₂⟩; simp; omega

private theorem mem_iff_colHole_lt_rowBead {ν : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ ν ↔ (j : ℤ) - (ν.colLen j : ℤ) < (ν.rowLen i : ℤ) - (i : ℤ) - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := mem_iff_lt_rowLen.mp h
    have := mem_iff_lt_colLen.mp h
    omega
  · by_contra hnot
    have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnot)
    have := not_lt.mp (mt mem_iff_lt_colLen.mpr hnot)
    omega

private theorem strictMono_colHole (ν : YoungDiagram) :
    StrictMono fun j : ℕ ↦ (j : ℤ) - (ν.colLen j : ℤ) := fun j₁ j₂ hj ↦ by
  dsimp only
  have := ν.colLen_anti j₁ j₂ hj.le
  omega

private theorem sum_filter_rowBead_eq {ν : YoungDiagram} {t₂ : ℤ} {i : ℕ}
    (hi : i < ν.colLen 0) (ht₂ : (ν.rowLen i : ℤ) - (i : ℤ) - 1 = t₂) :
    ((Finset.range (ν.colLen 0)).filter fun k : ℕ ↦
      (ν.rowLen k : ℤ) - (k : ℤ) - 1 = t₂).sum id = i := by
  subst ht₂
  have hsing : ((Finset.range (ν.colLen 0)).filter fun k : ℕ ↦
      (ν.rowLen k : ℤ) - (k : ℤ) - 1 = (ν.rowLen i : ℤ) - (i : ℤ) - 1) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hk⟩ ↦ ν.strictAnti_intBetaNumber.injective (by
      simp only [intBetaNumber_apply]; omega), fun hrfl ↦ ⟨hrfl ▸ hi, hrfl ▸ rfl⟩⟩
  rw [hsing, Finset.sum_singleton, id]

private theorem sum_filter_colHole_eq {ν : YoungDiagram} {t₁ : ℤ} {j : ℕ}
    (hj : j < ν.rowLen 0) (ht₁ : (j : ℤ) - (ν.colLen j : ℤ) = t₁) :
    ((Finset.range (ν.rowLen 0)).filter fun k : ℕ ↦
      (k : ℤ) - (ν.colLen k : ℤ) = t₁).sum id = j := by
  subst ht₁
  have hsing : ((Finset.range (ν.rowLen 0)).filter fun k : ℕ ↦
      (k : ℤ) - (ν.colLen k : ℤ) = (j : ℤ) - (ν.colLen j : ℤ)) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hk⟩ ↦ ν.strictMono_colHole.injective hk, fun hrfl ↦ ⟨hrfl ▸ hj, hrfl ▸ rfl⟩⟩
  rw [hsing, Finset.sum_singleton, id]

/-- **Hook-inversion bijection**: canonical equivalence between the cells `ν.cells` of a Young
diagram `ν` and its Maya edge-sequence hook inversions `ν.edgeHookInversions`, sending a cell
`(i, j) ∈ ν` to `(j - ν.colLen j, ν.rowLen i - i - 1)`. -/
def cellsEquivEdgeHookInversions (ν : YoungDiagram) : ν.cells ≃ ν.edgeHookInversions where
  toFun c :=
    ⟨((c.val.2 : ℤ) - (ν.colLen c.val.2 : ℤ), (ν.rowLen c.val.1 : ℤ) - (c.val.1 : ℤ) - 1),
      mem_edgeHookInversions.mpr
        ⟨mem_iff_colHole_lt_rowBead.mp ((mem_cells c.val).mp c.property),
          edgeSeq_eq_neg_one_iff.mpr (notMem_mayaBeadSet_iff.mpr ⟨c.val.2, rfl⟩),
          edgeSeq_eq_one_iff.mpr (mem_mayaBeadSet_iff.mpr ⟨c.val.1, rfl⟩)⟩⟩
  invFun p :=
    let i := ((Finset.range (ν.colLen 0)).filter fun k : ℕ ↦
      (ν.rowLen k : ℤ) - (k : ℤ) - 1 = p.val.2).sum id
    let j := ((Finset.range (ν.rowLen 0)).filter fun k : ℕ ↦
      (k : ℤ) - (ν.colLen k : ℤ) = p.val.1).sum id
    ⟨(i, j), by
      obtain ⟨hlt, h1, h2⟩ := mem_edgeHookInversions.mp p.property
      obtain ⟨j₀, hj₀⟩ := notMem_mayaBeadSet_iff.mp (edgeSeq_eq_neg_one_iff.mp h1)
      obtain ⟨i₀, hi₀⟩ := mem_mayaBeadSet_iff.mp (edgeSeq_eq_one_iff.mp h2)
      have hcell : (i₀, j₀) ∈ ν := mem_iff_colHole_lt_rowBead.mpr (by omega)
      have hi₀_lt : i₀ < ν.colLen 0 := lt_colLen_zero_of_mem hcell
      have hj₀_lt : j₀ < ν.rowLen 0 :=
        (mem_iff_lt_rowLen.mp hcell).trans_le (ν.rowLen_anti 0 i₀ (Nat.zero_le i₀))
      rw [show i = i₀ from sum_filter_rowBead_eq hi₀_lt hi₀,
        show j = j₀ from sum_filter_colHole_eq hj₀_lt hj₀, mem_cells]
      exact hcell⟩
  left_inv c := by
    rcases c with ⟨⟨i, j⟩, hc⟩
    have hcell : (i, j) ∈ ν := (mem_cells (i, j)).mp hc
    have hi_lt : i < ν.colLen 0 := lt_colLen_zero_of_mem hcell
    have hj_lt : j < ν.rowLen 0 :=
      (mem_iff_lt_rowLen.mp hcell).trans_le (ν.rowLen_anti 0 i (Nat.zero_le i))
    exact Subtype.ext (Prod.ext (sum_filter_rowBead_eq hi_lt rfl) (sum_filter_colHole_eq hj_lt rfl))
  right_inv p := by
    rcases p with ⟨⟨t₁, t₂⟩, hp⟩
    obtain ⟨hlt, h1, h2⟩ := mem_edgeHookInversions.mp hp
    obtain ⟨j₀, hj₀⟩ := notMem_mayaBeadSet_iff.mp (edgeSeq_eq_neg_one_iff.mp h1)
    obtain ⟨i₀, hi₀⟩ := mem_mayaBeadSet_iff.mp (edgeSeq_eq_one_iff.mp h2)
    have hcell : (i₀, j₀) ∈ ν := mem_iff_colHole_lt_rowBead.mpr (by omega)
    have hi₀_lt : i₀ < ν.colLen 0 := lt_colLen_zero_of_mem hcell
    have hj₀_lt : j₀ < ν.rowLen 0 :=
      (mem_iff_lt_rowLen.mp hcell).trans_le (ν.rowLen_anti 0 i₀ (Nat.zero_le i₀))
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only at hj₀ ⊢
      rw [sum_filter_colHole_eq hj₀_lt hj₀, hj₀]
    · dsimp only at hi₀ ⊢
      rw [sum_filter_rowBead_eq hi₀_lt hi₀, hi₀]

/-- Forward evaluation of `YoungDiagram.cellsEquivEdgeHookInversions` on a cell `c ∈ ν.cells`. -/
@[simp, grind =]
theorem cellsEquivEdgeHookInversions_apply (ν : YoungDiagram) (c : ν.cells) :
    (ν.cellsEquivEdgeHookInversions c).val =
      ((c.val.2 : ℤ) - (ν.colLen c.val.2 : ℤ), (ν.rowLen c.val.1 : ℤ) - (c.val.1 : ℤ) - 1) := (rfl)

/-- Inverse characterization of `YoungDiagram.cellsEquivEdgeHookInversions`: `symm p` has cell
coordinates `(i, j)` if and only if `j - ν.colLen j = p.1.1` and `ν.rowLen i - i - 1 = p.1.2`. -/
theorem cellsEquivEdgeHookInversions_symm_eq_iff {ν : YoungDiagram} {p : ν.edgeHookInversions}
    {i j : ℕ} :
    (ν.cellsEquivEdgeHookInversions.symm p).val = (i, j) ↔
      (j : ℤ) - (ν.colLen j : ℤ) = p.val.1 ∧ (ν.rowLen i : ℤ) - (i : ℤ) - 1 = p.val.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hi⟩ ↦ ?_⟩
  · have hp := congrArg Subtype.val (ν.cellsEquivEdgeHookInversions.apply_symm_apply p)
    rw [cellsEquivEdgeHookInversions_apply, h] at hp
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · have hlt := (mem_edgeHookInversions.mp p.property).1
    have hcell : (i, j) ∈ ν.cells :=
      (mem_cells (i, j)).mpr (mem_iff_colHole_lt_rowBead.mpr (by omega))
    have heq : ν.cellsEquivEdgeHookInversions ⟨(i, j), hcell⟩ = p :=
      Subtype.ext (Prod.ext hj hi)
    exact congrArg Subtype.val ((ν.cellsEquivEdgeHookInversions.symm_apply_eq).mpr heq.symm)

/-- **Hook-length gap identity**: for every cell `c ∈ ν.cells`, the gap `t₂ - t₁` of its image
under `YoungDiagram.cellsEquivEdgeHookInversions` equals `(ν.hookLength c.1 : ℤ)`. -/
theorem snd_sub_fst_cellsEquivEdgeHookInversions (ν : YoungDiagram) (c : ν.cells) :
    (ν.cellsEquivEdgeHookInversions c).val.2 - (ν.cellsEquivEdgeHookInversions c).val.1 =
      (ν.hookLength c.val : ℤ) := by
  rw [cellsEquivEdgeHookInversions_apply]
  have h := ν.hookLength_int_eq_intBetaNumber_sub ((mem_cells c.val).mp c.property)
  rw [intBetaNumber_apply] at h
  linarith

/-- The number of Maya edge-sequence hook inversions of `ν` equals the cell count `ν.card`. -/
@[simp]
theorem card_edgeHookInversions (ν : YoungDiagram) : ν.edgeHookInversions.card = ν.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr ν.cellsEquivEdgeHookInversions).symm

/-- Reindexing a product over `YoungDiagram.edgeHookInversions` into a product over `ν.cells` via
`YoungDiagram.cellsEquivEdgeHookInversions`. -/
theorem prod_edgeHookInversions {M : Type*} [CommMonoid M] (ν : YoungDiagram) (f : ℤ × ℤ → M) :
    ∏ p ∈ ν.edgeHookInversions, f p =
      ∏ c ∈ ν.cells, f ((c.2 : ℤ) - (ν.colLen c.2 : ℤ), (ν.rowLen c.1 : ℤ) - (c.1 : ℤ) - 1) := by
  rw [← Finset.prod_coe_sort ν.edgeHookInversions f, ← Finset.prod_coe_sort ν.cells]
  exact (Equiv.prod_comp ν.cellsEquivEdgeHookInversions fun p ↦ f p.val).symm

end YoungDiagram
