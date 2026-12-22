module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.InterlacingMaya
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.MacMahon

/-!
# Asymptotic Three-Dimensional Partitions, Diagonal Slicing, and Orbifold DT Vertices

Combinatorial and formal generating-series theory of asymptotic $3$-dimensional partitions and
orbifold Donaldson–Thomas topological vertices over `MvPowerSeries.FormalSeriesField`:

1. **Planar BCY coordinates and diagonal rays**: `YoungDiagram.memBCY` and `YoungDiagram.bcyCells`
   realize $\eta_{\mathrm{BCY}} = \{(a, b) \in \mathbb{N}^2 \mid a < \eta_b\}$, while
   `YoungDiagram.bcyDiagCount`, `YoungDiagram.sliceOrigin`, and `YoungDiagram.sliceRay` parameterize
   diagonal rays $i - j = m$ outside $\nu_{\mathrm{BCY}}$ with step recurrence governed by
   `ν.transpose.edgeSeq (-m)`.
2. **Asymptotic $3$-dimensional partitions**: `AlgebraicGeometry.Asymptotic3DPartition ξ μ ν`
   models lower sets in $\mathbb{N}^3$ containing `legCylinder1`, `legCylinder2`, and
   `legCylinder3` with finite residual set `extraCells`, equipped with `PartialOrder`, `OrderBot`,
   cyclic symmetry `cycleEquiv`, and unlegged order isomorphisms `equivSolidYoungDiagram` and
   `equivPlanePartition`.
3. **Renormalized $g$-box counts and finiteness**: `boxWeight` and `doubleTripleLegFinset` isolate
   cells with nonzero multiplicity $\xi_\pi(i, j, k)$, yielding `renormCount`, the decomposition
   `renormCount_eq_min_add_card_extra`, and finiteness of bounded-extra-volume and fixed-multidegree
   asymptotic partitions.
4. **Bryan–Cadman–Young diagonal slicing**: `diagSliceEquiv` bijects
   `AlgebraicGeometry.Asymptotic3DPartition ξ μ ν` with signed-interlacing chains `IsDiagSliceChain`
   controlled by `ν.transpose.edgeSeq (-m)` and stabilizing to `ξ.transpose` at $+\infty$ and `μ` at
   $-\infty$.
5. **Orbifold Donaldson–Thomas $G$-vertices**: `extraPartitionSeries` and `orbifoldVertex` construct
   $V_{\xi\mu\nu}^G$ in `FormalSeriesField G` without topological summation defaults, proving
   nonvanishing, renaming/cyclic covariance, and $\mathbb{Z}_n$ and $\mathbb{Z}_2 \times
   \mathbb{Z}_2$ specializations `dtZnVertex` and `dtZ2Z2Vertex`.

## Main declarations

- `YoungDiagram.memBCY`, `YoungDiagram.bcyCells`, `YoungDiagram.bcyDiagCount`,
  `YoungDiagram.sliceOrigin`, `YoungDiagram.sliceRay`.
- `AlgebraicGeometry.Asymptotic3DPartition` (`legCylinder1`, `legCylinder2`, `legCylinder3`,
  `legUnion`, `isLowerSet_legUnion`, `extraCells`, `extraCells_injective`, `equivSolidYoungDiagram`,
  `equivPlanePartition`, `cycleEquiv`).
- `AlgebraicGeometry.Asymptotic3DPartition` (`boxWeight`, `doubleTripleLegFinset`,
  `extraColorFinsupp`, `renormCount`, `renormCount_eq_min_add_card_extra`,
  `finite_card_extraCells_le`, `finite_card_extraCells_eq`, `finite_extraColorFinsupp_eq`).
- `AlgebraicGeometry.Asymptotic3DPartition` (`colHeight`, `diagSlice`, `IsDiagSliceChain`,
  `diagSliceEquiv`).
- `AlgebraicGeometry.extraPartitionSeries`, `AlgebraicGeometry.orbifoldVertex`,
  `AlgebraicGeometry.orbifoldVertex_ne_zero`, `AlgebraicGeometry.znColoring`,
  `AlgebraicGeometry.dtZnVertex`, `AlgebraicGeometry.z2z2Coloring`,
  `AlgebraicGeometry.dtZ2Z2Vertex`, `AlgebraicGeometry.z2z2CycleEquiv`,
  `AlgebraicGeometry.renameFormalSeriesFieldEquiv_dtZ2Z2Vertex_cycle`.

## References

* Yijie Lin, *On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex*,
  arXiv:2512.24196 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### 1. Planar BCY coordinate convention and diagonal slice rays -/

namespace YoungDiagram
/-- **Bryan–Cadman–Young planar cell membership**: `p ∈ η_BCY` iff `p.1 < η.rowLen p.2`. -/
def memBCY (η : YoungDiagram) (p : ℕ × ℕ) : Prop := p ∈ η.transpose
theorem memBCY_def (η : YoungDiagram) (p : ℕ × ℕ) : η.memBCY p = (p ∈ η.transpose) := by rfl
/-- Computable decidability of `YoungDiagram.memBCY`. -/
instance decidableMemBCY (η : YoungDiagram) : DecidablePred η.memBCY :=
  inferInstanceAs (DecidablePred (· ∈ η.transpose))
@[simp, grind =] theorem memBCY_iff {η : YoungDiagram} {p : ℕ × ℕ} :
    η.memBCY p ↔ p.1 < η.rowLen p.2 := by rw [memBCY_def, mem_transpose, mem_iff_lt_rowLen]; simp
theorem memBCY_iff_mem_transpose {η : YoungDiagram} {p : ℕ × ℕ} :
    η.memBCY p ↔ p ∈ η.transpose := by rfl
theorem memBCY_iff_lt_colLen {η : YoungDiagram} {p : ℕ × ℕ} :
    η.memBCY p ↔ p.2 < η.colLen p.1 := by rw [memBCY_def, mem_transpose, mem_iff_lt_colLen]; simp
/-- First-coordinate bound: `η.memBCY p → p.1 < η.rowLen 0`. -/
theorem fst_lt_rowLen_zero_of_memBCY {η : YoungDiagram} {p : ℕ × ℕ} (hp : η.memBCY p) :
    p.1 < η.rowLen 0 := lt_of_lt_of_le (memBCY_iff.mp hp) (η.rowLen_anti 0 p.2 (Nat.zero_le p.2))
/-- Second-coordinate bound: `η.memBCY p → p.2 < η.colLen 0`. -/
theorem snd_lt_colLen_zero_of_memBCY {η : YoungDiagram} {p : ℕ × ℕ} (hp : η.memBCY p) :
    p.2 < η.colLen 0 :=
  lt_of_lt_of_le (memBCY_iff_lt_colLen.mp hp) (η.colLen_anti 0 p.1 (Nat.zero_le p.1))
/-- Downward closure of `{p : ℕ × ℕ | η.memBCY p}` in the coordinatewise order on `ℕ × ℕ`. -/
theorem isLowerSet_memBCY (η : YoungDiagram) : IsLowerSet {p : ℕ × ℕ | η.memBCY p} :=
  fun _ _ hba ha ↦ memBCY_iff.mpr <|
    lt_of_le_of_lt hba.1 (lt_of_lt_of_le (memBCY_iff.mp ha) (η.rowLen_anti _ _ hba.2))
/-- Finite set $\eta_{\mathrm{BCY}} = \{(a, b) \in \mathbb{N}^2 \mid a < \eta_b\}$ of BCY cells. -/
def bcyCells (η : YoungDiagram) : Finset (ℕ × ℕ) := η.transpose.cells
theorem bcyCells_def (η : YoungDiagram) : η.bcyCells = η.transpose.cells := by rfl
@[simp, grind =] theorem mem_bcyCells {η : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ η.bcyCells ↔ η.memBCY p := by rw [bcyCells_def, mem_cells, memBCY_def]
@[simp] theorem card_bcyCells (η : YoungDiagram) : η.bcyCells.card = η.card := card_transpose η
@[simp] theorem bcyCells_bot : (⊥ : YoungDiagram).bcyCells = ∅ := by ext; simp
@[simp] theorem bcyCells_transpose (η : YoungDiagram) : η.transpose.bcyCells = η.cells := by
  rw [bcyCells_def, transpose_transpose]
private def baseRay (m : ℤ) (s : ℕ) : ℕ × ℕ := (m.toNat + s, (-m).toNat + s)
private lemma fst_sub_snd_baseRay (m : ℤ) (s : ℕ) :
    ((baseRay m s).1 : ℤ) - ((baseRay m s).2 : ℤ) = m := by dsimp only [baseRay]; omega
private lemma min_baseRay (m : ℤ) (s : ℕ) : min (baseRay m s).1 (baseRay m s).2 = s := by
  dsimp only [baseRay]; omega
private lemma baseRay_sub_min (p : ℕ × ℕ) :
    baseRay ((p.1 : ℤ) - (p.2 : ℤ)) (min p.1 p.2) = p := by ext <;> dsimp only [baseRay] <;> omega
/-- Number $|\nu|_m^{\mathrm{diag}} = |\{(i, j) \in \nu_{\mathrm{BCY}} \mid i - j = m\}|$. -/
def bcyDiagCount (ν : YoungDiagram) (m : ℤ) : ℕ :=
  (ν.bcyCells.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = m).card
theorem bcyDiagCount_def (ν : YoungDiagram) (m : ℤ) :
    ν.bcyDiagCount m = (ν.bcyCells.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = m).card := by rfl
@[simp] theorem bcyDiagCount_bot (m : ℤ) : (⊥ : YoungDiagram).bcyDiagCount m = 0 := by
  simp [bcyDiagCount_def]
/-- Above `ν.rowLen 0`, every diagonal $i - j = m$ misses `ν.bcyCells`. -/
theorem bcyDiagCount_eq_zero_of_rowLen_le {ν : YoungDiagram} {m : ℤ}
    (hm : (ν.rowLen 0 : ℤ) ≤ m) : ν.bcyDiagCount m = 0 := by
  rw [bcyDiagCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp _; have := fst_lt_rowLen_zero_of_memBCY (mem_bcyCells.mp hp); omega
/-- Below `-ν.colLen 0`, every diagonal $i - j = m$ misses `ν.bcyCells`. -/
theorem bcyDiagCount_eq_zero_of_le_neg_colLen {ν : YoungDiagram} {m : ℤ}
    (hm : m ≤ -(ν.colLen 0 : ℤ)) : ν.bcyDiagCount m = 0 := by
  rw [bcyDiagCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp _; have := snd_lt_colLen_zero_of_memBCY (mem_bcyCells.mp hp); omega
private lemma memBCY_baseRay_iff (ν : YoungDiagram) (m : ℤ) (s : ℕ) :
    ν.memBCY (baseRay m s) ↔ s < ν.bcyDiagCount m := by
  let S := ν.bcyCells.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = m
  let T := (Finset.range (ν.rowLen 0)).filter fun u ↦ ν.memBCY (baseRay m u)
  have hbij : S = T.image (baseRay m) := by
    ext p; simp only [S, T, Finset.mem_filter, mem_bcyCells, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hp, hm⟩ ↦ ⟨min p.1 p.2, ⟨?_, by rwa [← hm, baseRay_sub_min]⟩,
      by rw [← hm, baseRay_sub_min]⟩, fun ⟨u, ⟨_, hu⟩, h⟩ ↦ h ▸ ⟨hu, fst_sub_snd_baseRay m u⟩⟩
    have := fst_lt_rowLen_zero_of_memBCY hp; omega
  have hcard : T.card = ν.bcyDiagCount m := by
    rw [bcyDiagCount_def, show (ν.bcyCells.filter _) = S from rfl, hbij,
      Finset.card_image_of_injective _ fun u₁ u₂ h ↦ by
        simpa only [min_baseRay] using congrArg (fun q ↦ min q.1 q.2) h]
  have hlow : ∀ ⦃u₁ u₂ : ℕ⦄, u₁ ≤ u₂ → u₂ ∈ T → u₁ ∈ T := fun u₁ u₂ hle hu₂ ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hu₂ ⊢
    exact ⟨by omega, ν.isLowerSet_memBCY ⟨by dsimp [baseRay]; omega, by dsimp [baseRay]; omega⟩
      hu₂.2⟩
  have hT_eq : T = Finset.range T.card := by
    ext u; rw [Finset.mem_range]; refine ⟨fun hu ↦ ?_, fun hlt ↦ ?_⟩
    · have hc := Finset.card_le_card (show Finset.range (u + 1) ⊆ T from fun v hv ↦
        hlow (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hu)
      rw [Finset.card_range] at hc; omega
    · by_contra hnot
      have hc := Finset.card_le_card (show T ⊆ Finset.range u from fun v hv ↦
        Finset.mem_range.mpr <| by by_contra hge; exact hnot (hlow (not_lt.mp hge) hv))
      rw [Finset.card_range] at hc; omega
  have hmemT : s ∈ T ↔ ν.memBCY (baseRay m s) := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨by have := fst_lt_rowLen_zero_of_memBCY h; dsimp [baseRay] at this; omega, h⟩⟩
  rw [← hmemT, ← hcard]; nth_rw 1 [hT_eq]; exact Finset.mem_range
/-- **Origin of the $m$-th diagonal ray outside $\nu_{\mathrm{BCY}}$** on $i - j = m$. -/
def sliceOrigin (ν : YoungDiagram) (m : ℤ) : ℕ × ℕ :=
  (m.toNat + ν.bcyDiagCount m, (-m).toNat + ν.bcyDiagCount m)
theorem sliceOrigin_def (ν : YoungDiagram) (m : ℤ) :
    ν.sliceOrigin m = (m.toNat + ν.bcyDiagCount m, (-m).toNat + ν.bcyDiagCount m) := by rfl
@[simp] theorem sliceOrigin_bot (m : ℤ) :
    (⊥ : YoungDiagram).sliceOrigin m = (m.toNat, (-m).toNat) := by simp [sliceOrigin_def]
@[simp, grind =] theorem fst_sub_snd_sliceOrigin (ν : YoungDiagram) (m : ℤ) :
    ((ν.sliceOrigin m).1 : ℤ) - ((ν.sliceOrigin m).2 : ℤ) = m :=
  fst_sub_snd_baseRay m (ν.bcyDiagCount m)
/-- The ray origin `ν.sliceOrigin m` lies outside `ν_BCY`. -/
theorem not_memBCY_sliceOrigin (ν : YoungDiagram) (m : ℤ) : ¬ ν.memBCY (ν.sliceOrigin m) := by
  change ¬ ν.memBCY (baseRay m (ν.bcyDiagCount m)); rw [memBCY_baseRay_iff]; exact lt_irrefl _
/-- Intrinsic characterization of `YoungDiagram.sliceOrigin`. -/
theorem eq_sliceOrigin_iff {ν : YoungDiagram} {m : ℤ} {p : ℕ × ℕ} :
    p = ν.sliceOrigin m ↔
      (p.1 : ℤ) - (p.2 : ℤ) = m ∧ ¬ ν.memBCY p ∧
        (p.1 = 0 ∨ p.2 = 0 ∨ ν.memBCY (p.1 - 1, p.2 - 1)) := by
  refine ⟨?_, fun ⟨hm, hnot, hprev⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨fst_sub_snd_sliceOrigin ν m, not_memBCY_sliceOrigin ν m, ?_⟩
    rcases Nat.eq_zero_or_pos (ν.bcyDiagCount m) with hc | hc
    · rw [sliceOrigin_def, hc, add_zero, add_zero]
      by_cases hm0 : 0 ≤ m; · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
    · refine Or.inr (Or.inr ?_)
      have heq : ((ν.sliceOrigin m).1 - 1, (ν.sliceOrigin m).2 - 1) =
          baseRay m (ν.bcyDiagCount m - 1) := by ext <;> dsimp only [sliceOrigin, baseRay] <;> omega
      rw [heq, memBCY_baseRay_iff]; omega
  · have hp : baseRay m (min p.1 p.2) = p := by rw [← hm]; exact baseRay_sub_min p
    have hge : ν.bcyDiagCount m ≤ min p.1 p.2 := by rw [← hp, memBCY_baseRay_iff] at hnot; omega
    have hle : min p.1 p.2 ≤ ν.bcyDiagCount m := by
      rcases hprev with hp1 | hp2 | hmem
      · omega
      · omega
      · rcases Nat.eq_zero_or_pos (min p.1 p.2) with hmin | hmin
        · omega
        · have hsub : (p.1 - 1, p.2 - 1) = baseRay m (min p.1 p.2 - 1) := by
            rw [← hp]; ext <;> dsimp only [baseRay] <;> omega
          rw [hsub, memBCY_baseRay_iff] at hmem; omega
    rw [← hp, show min p.1 p.2 = ν.bcyDiagCount m by omega]; rfl
/-- **Origin-step recurrence at a $+1$ Maya edge** (`ν.transpose.edgeSeq (-m) = 1`). -/
theorem sliceOrigin_of_edgeSeq_eq_one {ν : YoungDiagram} {m : ℤ}
    (h : ν.transpose.edgeSeq (-m) = 1) :
    ν.sliceOrigin m = ((ν.sliceOrigin (m - 1)).1 + 1, (ν.sliceOrigin (m - 1)).2) := by
  obtain ⟨i, hi⟩ := mem_mayaBeadSet_iff.mp (edgeSeq_eq_one_iff.mp h); rw [rowLen_transpose] at hi
  have h1 : (i, ν.colLen i) = ν.sliceOrigin (m - 1) := by
    refine eq_sliceOrigin_iff.mpr ⟨by omega, by rw [memBCY_iff_lt_colLen]; exact lt_irrefl _, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | _; · exact Or.inl rfl
    rcases Nat.eq_zero_or_pos (ν.colLen i) with hcol | _; · exact Or.inr (Or.inl hcol)
    refine Or.inr (Or.inr (memBCY_iff_lt_colLen.mpr ?_)); dsimp only
    exact lt_of_lt_of_le (by omega) (ν.colLen_anti (i - 1) i (by omega))
  have h2 : (i + 1, ν.colLen i) = ν.sliceOrigin m := by
    refine eq_sliceOrigin_iff.mpr ⟨by omega,
      by rw [memBCY_iff_lt_colLen]; exact not_lt.mpr (ν.colLen_anti i (i + 1) (Nat.le_succ i)), ?_⟩
    rcases Nat.eq_zero_or_pos (ν.colLen i) with hcol | _; · exact Or.inr (Or.inl hcol)
    refine Or.inr (Or.inr (memBCY_iff_lt_colLen.mpr ?_)); dsimp only; rw [Nat.add_sub_cancel]; omega
  rw [← h1, ← h2]
/-- **Origin-step recurrence at a $-1$ Maya edge** (`ν.transpose.edgeSeq (-m) = -1`). -/
theorem sliceOrigin_of_edgeSeq_eq_neg_one {ν : YoungDiagram} {m : ℤ}
    (h : ν.transpose.edgeSeq (-m) = -1) :
    ν.sliceOrigin (m - 1) = ((ν.sliceOrigin m).1, (ν.sliceOrigin m).2 + 1) := by
  obtain ⟨j, hj⟩ := notMem_mayaBeadSet_iff.mp (edgeSeq_eq_neg_one_iff.mp h)
  rw [colLen_transpose] at hj
  have h1 : (ν.rowLen j, j) = ν.sliceOrigin m := by
    refine eq_sliceOrigin_iff.mpr ⟨by omega, by rw [memBCY_iff]; exact lt_irrefl _, ?_⟩
    rcases Nat.eq_zero_or_pos (ν.rowLen j) with hrow | _; · exact Or.inl hrow
    rcases Nat.eq_zero_or_pos j with rfl | _; · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr (memBCY_iff.mpr ?_)); dsimp only
    exact lt_of_lt_of_le (by omega) (ν.rowLen_anti (j - 1) j (by omega))
  have h2 : (ν.rowLen j, j + 1) = ν.sliceOrigin (m - 1) := by
    refine eq_sliceOrigin_iff.mpr ⟨by omega,
      by rw [memBCY_iff]; exact not_lt.mpr (ν.rowLen_anti j (j + 1) (Nat.le_succ j)), ?_⟩
    rcases Nat.eq_zero_or_pos (ν.rowLen j) with hrow | _; · exact Or.inl hrow
    refine Or.inr (Or.inr (memBCY_iff.mpr ?_)); dsimp only; rw [Nat.add_sub_cancel]; omega
  rw [← h1, ← h2]
/-- **Parameterized $m$-th diagonal ray outside $\nu_{\mathrm{BCY}}$**. -/
def sliceRay (ν : YoungDiagram) (m : ℤ) (r : ℕ) : ℕ × ℕ :=
  ((ν.sliceOrigin m).1 + r, (ν.sliceOrigin m).2 + r)
theorem sliceRay_def (ν : YoungDiagram) (m : ℤ) (r : ℕ) :
    ν.sliceRay m r = ((ν.sliceOrigin m).1 + r, (ν.sliceOrigin m).2 + r) := by rfl
@[simp] theorem sliceRay_zero (ν : YoungDiagram) (m : ℤ) : ν.sliceRay m 0 = ν.sliceOrigin m := by
  simp [sliceRay_def]
@[simp, grind =] theorem fst_sub_snd_sliceRay (ν : YoungDiagram) (m : ℤ) (r : ℕ) :
    ((ν.sliceRay m r).1 : ℤ) - ((ν.sliceRay m r).2 : ℤ) = m := by
  have := fst_sub_snd_sliceOrigin ν m; dsimp only [sliceRay]; omega
/-- Every point on `ν.sliceRay m` lies outside `ν_BCY`. -/
theorem not_memBCY_sliceRay (ν : YoungDiagram) (m : ℤ) (r : ℕ) :
    ¬ ν.memBCY (ν.sliceRay m r) := fun h ↦
  not_memBCY_sliceOrigin ν m <|
    ν.isLowerSet_memBCY ⟨Nat.le_add_right _ r, Nat.le_add_right _ r⟩ h
/-- Every `p` outside `ν_BCY` satisfies `ν.bcyDiagCount (p.1 - p.2) ≤ min p.1 p.2`. -/
theorem bcyDiagCount_le_min_of_not_memBCY {ν : YoungDiagram} {p : ℕ × ℕ} (hp : ¬ ν.memBCY p) :
    ν.bcyDiagCount ((p.1 : ℤ) - (p.2 : ℤ)) ≤ min p.1 p.2 := by
  rw [← baseRay_sub_min p, memBCY_baseRay_iff] at hp; omega
/-- Reconstruction of any point `p` outside `ν_BCY` along its diagonal ray `ν.sliceRay`. -/
theorem sliceRay_sub_bcyDiagCount {ν : YoungDiagram} {p : ℕ × ℕ} (hp : ¬ ν.memBCY p) :
    ν.sliceRay ((p.1 : ℤ) - (p.2 : ℤ))
      (min p.1 p.2 - ν.bcyDiagCount ((p.1 : ℤ) - (p.2 : ℤ))) = p := by
  have hle := bcyDiagCount_le_min_of_not_memBCY hp; have hbase := baseRay_sub_min p
  ext <;> dsimp only [sliceRay, sliceOrigin] <;> dsimp only [baseRay] at hbase
  · have := congrArg Prod.fst hbase; omega
  · have := congrArg Prod.snd hbase; omega
@[simp] theorem min_sliceRay_sub_bcyDiagCount (ν : YoungDiagram) (m : ℤ) (r : ℕ) :
    min (ν.sliceRay m r).1 (ν.sliceRay m r).2 - ν.bcyDiagCount m = r := by
  dsimp only [sliceRay, sliceOrigin]; omega
end YoungDiagram

/-! ### 2. Leg cylinders and asymptotic three-dimensional partitions -/

namespace AlgebraicGeometry

namespace Asymptotic3DPartition
/-- First leg cylinder $\mathcal{L}_1(\xi) = \{(i, j, k) \mid (j, k) \in \xi_{\mathrm{BCY}}\}$. -/
def legCylinder1 (ξ : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {x | ξ.memBCY (x.2.1, x.2.2)}
/-- Second leg cylinder $\mathcal{L}_2(\mu) = \{(i, j, k) \mid (k, i) \in \mu_{\mathrm{BCY}}\}$. -/
def legCylinder2 (μ : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {x | μ.memBCY (x.2.2, x.1)}
/-- Third leg cylinder $\mathcal{L}_3(\nu) = \{(i, j, k) \mid (i, j) \in \nu_{\mathrm{BCY}}\}$. -/
def legCylinder3 (ν : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {x | ν.memBCY (x.1, x.2.1)}
/-- Union $\mathcal{L}_1(\xi) \cup \mathcal{L}_2(\mu) \cup \mathcal{L}_3(\nu)$ of the three legs.
-/
def legUnion (ξ μ ν : YoungDiagram) : Set (ℕ × ℕ × ℕ) :=
  legCylinder1 ξ ∪ legCylinder2 μ ∪ legCylinder3 ν
theorem legCylinder1_def (ξ : YoungDiagram) :
    legCylinder1 ξ = {x | ξ.memBCY (x.2.1, x.2.2)} := by rfl
theorem legCylinder2_def (μ : YoungDiagram) :
    legCylinder2 μ = {x | μ.memBCY (x.2.2, x.1)} := by rfl
theorem legCylinder3_def (ν : YoungDiagram) :
    legCylinder3 ν = {x | ν.memBCY (x.1, x.2.1)} := by rfl
theorem legUnion_def (ξ μ ν : YoungDiagram) :
    legUnion ξ μ ν = legCylinder1 ξ ∪ legCylinder2 μ ∪ legCylinder3 ν := by rfl
@[simp, grind =] theorem mem_legCylinder1 {ξ : YoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ legCylinder1 ξ ↔ x.2.1 < ξ.rowLen x.2.2 := YoungDiagram.memBCY_iff
@[simp, grind =] theorem mem_legCylinder2 {μ : YoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ legCylinder2 μ ↔ x.2.2 < μ.rowLen x.1 := YoungDiagram.memBCY_iff
@[simp, grind =] theorem mem_legCylinder3 {ν : YoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ legCylinder3 ν ↔ x.1 < ν.rowLen x.2.1 := YoungDiagram.memBCY_iff
@[simp, grind =] theorem mem_legUnion {ξ μ ν : YoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ legUnion ξ μ ν ↔
      x.2.1 < ξ.rowLen x.2.2 ∨ x.2.2 < μ.rowLen x.1 ∨ x.1 < ν.rowLen x.2.1 := by
  simp only [legUnion_def, Set.mem_union, mem_legCylinder1, mem_legCylinder2, mem_legCylinder3,
    or_assoc]
/-- Computable decidability of membership in `legCylinder1 ξ`. -/
instance decidableMemLegCylinder1 (ξ : YoungDiagram) : DecidablePred (· ∈ legCylinder1 ξ) :=
  fun x ↦ inferInstanceAs (Decidable (ξ.memBCY (x.2.1, x.2.2)))
/-- Computable decidability of membership in `legCylinder2 μ`. -/
instance decidableMemLegCylinder2 (μ : YoungDiagram) : DecidablePred (· ∈ legCylinder2 μ) :=
  fun x ↦ inferInstanceAs (Decidable (μ.memBCY (x.2.2, x.1)))
/-- Computable decidability of membership in `legCylinder3 ν`. -/
instance decidableMemLegCylinder3 (ν : YoungDiagram) : DecidablePred (· ∈ legCylinder3 ν) :=
  fun x ↦ inferInstanceAs (Decidable (ν.memBCY (x.1, x.2.1)))
/-- Computable decidability of membership in `legUnion ξ μ ν`. -/
instance decidableMemLegUnion (ξ μ ν : YoungDiagram) : DecidablePred (· ∈ legUnion ξ μ ν) :=
  fun x ↦ inferInstanceAs (Decidable (x ∈ legCylinder1 ξ ∪ legCylinder2 μ ∪ legCylinder3 ν))
@[simp] theorem legCylinder1_bot : legCylinder1 ⊥ = ∅ := by ext; simp
@[simp] theorem legCylinder2_bot : legCylinder2 ⊥ = ∅ := by ext; simp
@[simp] theorem legCylinder3_bot : legCylinder3 ⊥ = ∅ := by ext; simp
@[simp] theorem legUnion_bot : legUnion ⊥ ⊥ ⊥ = ∅ := by ext; simp
/-- `legCylinder1 ξ` is a lower set in `ℕ × ℕ × ℕ`. -/
theorem isLowerSet_legCylinder1 (ξ : YoungDiagram) : IsLowerSet (legCylinder1 ξ) :=
  fun _ _ hba ha ↦ ξ.isLowerSet_memBCY ⟨hba.2.1, hba.2.2⟩ ha
/-- `legCylinder2 μ` is a lower set in `ℕ × ℕ × ℕ`. -/
theorem isLowerSet_legCylinder2 (μ : YoungDiagram) : IsLowerSet (legCylinder2 μ) :=
  fun _ _ hba ha ↦ μ.isLowerSet_memBCY ⟨hba.2.2, hba.1⟩ ha
/-- `legCylinder3 ν` is a lower set in `ℕ × ℕ × ℕ`. -/
theorem isLowerSet_legCylinder3 (ν : YoungDiagram) : IsLowerSet (legCylinder3 ν) :=
  fun _ _ hba ha ↦ ν.isLowerSet_memBCY ⟨hba.1, hba.2.1⟩ ha
/-- **Downward closure of `legUnion ξ μ ν`** in `ℕ × ℕ × ℕ`. -/
theorem isLowerSet_legUnion (ξ μ ν : YoungDiagram) : IsLowerSet (legUnion ξ μ ν) :=
  ((isLowerSet_legCylinder1 ξ).union (isLowerSet_legCylinder2 μ)).union
    (isLowerSet_legCylinder3 ν)
end Asymptotic3DPartition

/-- A **$3$-dimensional partition asymptotic to $(\xi, \mu, \nu)$** ($\pi \in \mathcal{P}(\xi, \mu,
\nu)$) is a lower set $\pi \subseteq \mathbb{N}^3$ containing the three leg cylinders
$\mathcal{L}_1(\xi)$, $\mathcal{L}_2(\mu)$, $\mathcal{L}_3(\nu)$ with finite residual set. -/
@[ext]
structure Asymptotic3DPartition (ξ μ ν : YoungDiagram) where
  /-- The underlying set of lattice cells in $\mathbb{N}^3$ belonging to $\pi$. -/
  cells : Set (ℕ × ℕ × ℕ)
  /-- Downward closure of `cells` in the coordinatewise product partial order on $\mathbb{N}^3$. -/
  isLowerSet : IsLowerSet cells
  /-- Containment of the first leg cylinder $\mathcal{L}_1(\xi)$. -/
  leg1_subset : Asymptotic3DPartition.legCylinder1 ξ ⊆ cells
  /-- Containment of the second leg cylinder $\mathcal{L}_2(\mu)$. -/
  leg2_subset : Asymptotic3DPartition.legCylinder2 μ ⊆ cells
  /-- Containment of the third leg cylinder $\mathcal{L}_3(\nu)$. -/
  leg3_subset : Asymptotic3DPartition.legCylinder3 ν ⊆ cells
  /-- Finiteness of the residual cell set outside the union of the three leg cylinders. -/
  diff_finite : (cells \ Asymptotic3DPartition.legUnion ξ μ ν).Finite

namespace Asymptotic3DPartition

section Basic
variable {ξ μ ν : YoungDiagram}
/-- `SetLike` membership of lattice cells in $\mathbb{N}^3$ for `Asymptotic3DPartition ξ μ ν`. -/
instance instSetLike : SetLike (Asymptotic3DPartition ξ μ ν) (ℕ × ℕ × ℕ) where
  coe π := π.cells
  coe_injective _ _ h := Asymptotic3DPartition.ext h
/-- Inclusion partial order on `Asymptotic3DPartition ξ μ ν`. -/
instance instPartialOrder : PartialOrder (Asymptotic3DPartition ξ μ ν) :=
  .ofSetLike (Asymptotic3DPartition ξ μ ν)
@[simp, grind =] theorem mem_cells {π : Asymptotic3DPartition ξ μ ν} {x : ℕ × ℕ × ℕ} :
    x ∈ π.cells ↔ x ∈ π := Iff.rfl
@[simp] theorem coe_cells (π : Asymptotic3DPartition ξ μ ν) :
    (π : Set (ℕ × ℕ × ℕ)) = π.cells := by rfl
/-- Downward closure of cell membership in an asymptotic $3$-dimensional partition. -/
theorem mem_of_le (π : Asymptotic3DPartition ξ μ ν) {x y : ℕ × ℕ × ℕ} (hxy : x ≤ y)
    (hy : y ∈ π) : x ∈ π := π.isLowerSet hxy hy
/-- Every asymptotic $3$-dimensional partition contains `legUnion ξ μ ν`. -/
theorem legUnion_subset (π : Asymptotic3DPartition ξ μ ν) : legUnion ξ μ ν ⊆ π.cells :=
  Set.union_subset (Set.union_subset π.leg1_subset π.leg2_subset) π.leg3_subset
/-- The minimal asymptotic $3$-dimensional partition `legUnion ξ μ ν` with zero extra cells. -/
def minAsymptotic (ξ μ ν : YoungDiagram) : Asymptotic3DPartition ξ μ ν where
  cells := legUnion ξ μ ν
  isLowerSet := isLowerSet_legUnion ξ μ ν
  leg1_subset := Set.subset_union_of_subset_left Set.subset_union_left _
  leg2_subset := Set.subset_union_of_subset_left Set.subset_union_right _
  leg3_subset := Set.subset_union_right
  diff_finite := by simp
/-- `OrderBot` structure on `Asymptotic3DPartition ξ μ ν` with `⊥ = minAsymptotic ξ μ ν`. -/
instance instOrderBot : OrderBot (Asymptotic3DPartition ξ μ ν) where
  bot := minAsymptotic ξ μ ν
  bot_le π := by exact π.legUnion_subset
@[simp] theorem cells_bot : (⊥ : Asymptotic3DPartition ξ μ ν).cells = legUnion ξ μ ν := by rfl
@[simp, grind =] theorem mem_bot {x : ℕ × ℕ × ℕ} :
    x ∈ (⊥ : Asymptotic3DPartition ξ μ ν) ↔ x ∈ legUnion ξ μ ν := Iff.rfl
/-- Finite set $\pi \setminus (\mathcal{L}_1(\xi) \cup \mathcal{L}_2(\mu) \cup \mathcal{L}_3(\nu))$
of **extra cells** of `π`. -/
noncomputable def extraCells (π : Asymptotic3DPartition ξ μ ν) : Finset (ℕ × ℕ × ℕ) :=
  π.diff_finite.toFinset
theorem extraCells_def (π : Asymptotic3DPartition ξ μ ν) :
    π.extraCells = π.diff_finite.toFinset := by rfl
@[simp, grind =] theorem mem_extraCells {π : Asymptotic3DPartition ξ μ ν} {x : ℕ × ℕ × ℕ} :
    x ∈ π.extraCells ↔ x ∈ π ∧ x ∉ legUnion ξ μ ν := π.diff_finite.mem_toFinset
@[simp] theorem extraCells_bot : (⊥ : Asymptotic3DPartition ξ μ ν).extraCells = ∅ := by
  ext x; simp only [mem_extraCells, mem_bot, Finset.notMem_empty, iff_false]; tauto
/-- Every asymptotic $3$-dimensional partition decomposes as `legUnion ξ μ ν ∪ π.extraCells`. -/
theorem cells_eq_legUnion_union_extraCells (π : Asymptotic3DPartition ξ μ ν) :
    π.cells = legUnion ξ μ ν ∪ (π.extraCells : Set (ℕ × ℕ × ℕ)) := by
  rw [extraCells_def, Set.Finite.coe_toFinset, Set.union_sdiff_cancel π.legUnion_subset]
/-- Disjointness between `legUnion ξ μ ν` and `π.extraCells`. -/
theorem disjoint_legUnion_extraCells (π : Asymptotic3DPartition ξ μ ν) :
    Disjoint (legUnion ξ μ ν) (π.extraCells : Set (ℕ × ℕ × ℕ)) := by
  rw [extraCells_def, Set.Finite.coe_toFinset]; exact Set.disjoint_sdiff_right
/-- **Injectivity of `extraCells`**: `π` is uniquely determined by `π.extraCells`. -/
theorem extraCells_injective :
    Function.Injective (extraCells (ξ := ξ) (μ := μ) (ν := ν)) := fun π₁ π₂ h ↦ by
  ext x
  rw [π₁.cells_eq_legUnion_union_extraCells, π₂.cells_eq_legUnion_union_extraCells, h]
@[simp, grind =] theorem extraCells_subset_extraCells_iff {π₁ π₂ : Asymptotic3DPartition ξ μ ν} :
    π₁.extraCells ⊆ π₂.extraCells ↔ π₁ ≤ π₂ :=
  ⟨fun h x hx ↦ by
    by_cases hleg : x ∈ legUnion ξ μ ν; · exact π₂.legUnion_subset hleg
    · exact (mem_extraCells.mp (h (mem_extraCells.mpr ⟨hx, hleg⟩))).1,
   fun h _ hx ↦ mem_extraCells.mpr ⟨h (mem_extraCells.mp hx).1, (mem_extraCells.mp hx).2⟩⟩
@[simp] theorem extraCells_eq_empty_iff {π : Asymptotic3DPartition ξ μ ν} :
    π.extraCells = ∅ ↔ π = ⊥ := by
  rw [← extraCells_bot (ξ := ξ) (μ := μ) (ν := ν), extraCells_injective.eq_iff]
/-- Every `Asymptotic3DPartition ξ μ ν` is nontrivial (`⊥` vs adjoining a bounded corner box). -/
instance instNontrivial (ξ μ ν : YoungDiagram) : Nontrivial (Asymptotic3DPartition ξ μ ν) := by
  let i₀ := max (μ.colLen 0) (ν.rowLen 0); let j₀ := max (ξ.rowLen 0) (ν.colLen 0)
  let k₀ := max (ξ.colLen 0) (μ.rowLen 0)
  let B : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (i₀ + 1) ×ˢ Finset.range (j₀ + 1) ×ˢ Finset.range (k₀ + 1)
  have hB_mem {y : ℕ × ℕ × ℕ} : y ∈ B ↔ y ≤ (i₀, j₀, k₀) := by
    simp only [B, Finset.mem_product, Finset.mem_range, Prod.le_def]; omega
  let π₁ : Asymptotic3DPartition ξ μ ν :=
    { cells := legUnion ξ μ ν ∪ (B : Set (ℕ × ℕ × ℕ))
      isLowerSet := (isLowerSet_legUnion ξ μ ν).union fun _ _ hba ha ↦ by
        rw [Finset.mem_coe, hB_mem] at ha ⊢; exact hba.trans ha
      leg1_subset := Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_left _) _
      leg2_subset := Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_right _) _
      leg3_subset := Set.subset_union_of_subset_left Set.subset_union_right _
      diff_finite := B.finite_toSet.subset fun _ hy ↦ hy.1.elim (fun hl ↦ absurd hl hy.2) id }
  refine ⟨⟨⊥, π₁, fun heq ↦ ?_⟩⟩
  have hx₀ : (i₀, j₀, k₀) ∈ π₁ := Set.mem_union_right _ (Finset.mem_coe.mpr (hB_mem.mpr le_rfl))
  rw [← heq, mem_bot, mem_legUnion] at hx₀; dsimp only at hx₀
  have := (ξ.rowLen_anti 0 k₀ (Nat.zero_le _)).trans (le_max_left _ (ν.colLen 0))
  have := (μ.rowLen_anti 0 i₀ (Nat.zero_le _)).trans (le_max_right (ξ.colLen 0) _)
  have := (ν.rowLen_anti 0 j₀ (Nat.zero_le _)).trans (le_max_right (μ.colLen 0) _); omega
end Basic

/-! ### Unlegged order isomorphisms and cyclic $C_3$-symmetry -/

section UnleggedAndCyclic
private noncomputable def toSolid (π : Asymptotic3DPartition ⊥ ⊥ ⊥) : SolidYoungDiagram where
  cells := π.extraCells
  isLowerSet := by
    have hcoe : (π.extraCells : Set (ℕ × ℕ × ℕ)) = π.cells := by ext; simp
    rw [hcoe]; exact π.isLowerSet
private def ofSolid (D : SolidYoungDiagram) : Asymptotic3DPartition ⊥ ⊥ ⊥ where
  cells := (D.cells : Set (ℕ × ℕ × ℕ))
  isLowerSet := D.isLowerSet
  leg1_subset := by simp
  leg2_subset := by simp
  leg3_subset := by simp
  diff_finite := by simp
/-- **Canonical order isomorphism** between `Asymptotic3DPartition ⊥ ⊥ ⊥` and `SolidYoungDiagram`.
-/
noncomputable def equivSolidYoungDiagram : Asymptotic3DPartition ⊥ ⊥ ⊥ ≃o SolidYoungDiagram where
  toFun := toSolid
  invFun := ofSolid
  left_inv π := by ext x; simp [toSolid, ofSolid]
  right_inv D := by
    ext x; simp [toSolid, ofSolid, ← mem_cells]
  map_rel_iff' {π₁ π₂} := by
    change (π₁.extraCells : Set (ℕ × ℕ × ℕ)) ⊆ (π₂.extraCells : Set (ℕ × ℕ × ℕ)) ↔ π₁ ≤ π₂
    rw [Finset.coe_subset, extraCells_subset_extraCells_iff]
@[simp] theorem mem_equivSolidYoungDiagram {π : Asymptotic3DPartition ⊥ ⊥ ⊥} {x : ℕ × ℕ × ℕ} :
    x ∈ equivSolidYoungDiagram π ↔ x ∈ π := by change x ∈ (toSolid π).cells ↔ x ∈ π; simp [toSolid]
@[simp] theorem mem_equivSolidYoungDiagram_symm {D : SolidYoungDiagram} {x : ℕ × ℕ × ℕ} :
    x ∈ equivSolidYoungDiagram.symm D ↔ x ∈ D := by
  rw [← mem_cells]; change x ∈ (ofSolid D).cells ↔ x ∈ D
  change x ∈ (D.cells : Set (ℕ × ℕ × ℕ)) ↔ x ∈ D; simp
@[simp] theorem volume_equivSolidYoungDiagram (π : Asymptotic3DPartition ⊥ ⊥ ⊥) :
    (equivSolidYoungDiagram π).volume = π.extraCells.card := by
  rw [SolidYoungDiagram.volume_def]; rfl
/-- **Canonical order isomorphism** between `Asymptotic3DPartition ⊥ ⊥ ⊥` and `PlanePartition`. -/
noncomputable def equivPlanePartition : Asymptotic3DPartition ⊥ ⊥ ⊥ ≃o PlanePartition :=
  equivSolidYoungDiagram.trans SolidYoungDiagram.equivPlanePartition
private def cycleCoords : (ℕ × ℕ × ℕ) ≃o (ℕ × ℕ × ℕ) where
  toFun x := (x.2.2, x.1, x.2.1)
  invFun y := (y.2.1, y.2.2, y.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩
/-- **Cyclic $C_3$-symmetry** $(i, j, k) \mapsto (k, i, j)$ sending
`Asymptotic3DPartition ξ μ ν` order-isomorphically onto `Asymptotic3DPartition ν ξ μ`. -/
def cycleEquiv (ξ μ ν : YoungDiagram) :
    Asymptotic3DPartition ξ μ ν ≃o Asymptotic3DPartition ν ξ μ where
  toFun π :=
    { cells := {y | (y.2.1, y.2.2, y.1) ∈ π}
      isLowerSet := fun _ _ hba ha ↦ π.isLowerSet ⟨hba.2.1, hba.2.2, hba.1⟩ ha
      leg1_subset := fun _ hy ↦ π.leg3_subset hy
      leg2_subset := fun _ hy ↦ π.leg1_subset hy
      leg3_subset := fun _ hy ↦ π.leg2_subset hy
      diff_finite := (π.diff_finite.image cycleCoords).subset fun y hy ↦
        ⟨(y.2.1, y.2.2, y.1), ⟨hy.1, fun hleg ↦ hy.2 <| by
          simp only [mem_legUnion] at hleg ⊢; tauto⟩, rfl⟩ }
  invFun π :=
    { cells := {x | (x.2.2, x.1, x.2.1) ∈ π}
      isLowerSet := fun _ _ hba ha ↦ π.isLowerSet ⟨hba.2.2, hba.1, hba.2.1⟩ ha
      leg1_subset := fun _ hx ↦ π.leg2_subset hx
      leg2_subset := fun _ hx ↦ π.leg3_subset hx
      leg3_subset := fun _ hx ↦ π.leg1_subset hx
      diff_finite := (π.diff_finite.image cycleCoords.symm).subset fun x hx ↦
        ⟨(x.2.2, x.1, x.2.1), ⟨hx.1, fun hleg ↦ hx.2 <| by
          simp only [mem_legUnion] at hleg ⊢; tauto⟩, rfl⟩ }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h x hx ↦ @h (x.2.2, x.1, x.2.1) hx, fun h _ hy ↦ h hy⟩
@[simp, grind =] theorem mem_cycleEquiv {ξ μ ν : YoungDiagram} {π : Asymptotic3DPartition ξ μ ν}
    {y : ℕ × ℕ × ℕ} : y ∈ cycleEquiv ξ μ ν π ↔ (y.2.1, y.2.2, y.1) ∈ π := by rfl
@[simp, grind =] theorem mem_cycleEquiv_symm {ξ μ ν : YoungDiagram}
    {π : Asymptotic3DPartition ν ξ μ} {x : ℕ × ℕ × ℕ} :
    x ∈ (cycleEquiv ξ μ ν).symm π ↔ (x.2.2, x.1, x.2.1) ∈ π := by rfl
theorem cycleEquiv_bot (ξ μ ν : YoungDiagram) : cycleEquiv ξ μ ν ⊥ = ⊥ := by
  ext y; change (y.2.1, y.2.2, y.1) ∈ legUnion ξ μ ν ↔ y ∈ legUnion ν ξ μ
  simp only [mem_legUnion]; tauto
/-- Image of `extraCells` under cyclic $C_3$-symmetry `cycleEquiv`. -/
theorem extraCells_cycleEquiv {ξ μ ν : YoungDiagram} (π : Asymptotic3DPartition ξ μ ν) :
    (cycleEquiv ξ μ ν π).extraCells =
      π.extraCells.image fun x ↦ (x.2.2, x.1, x.2.1) := by
  ext y; simp only [mem_extraCells, mem_cycleEquiv, Finset.mem_image]
  refine ⟨fun ⟨hy, hnot⟩ ↦ ⟨(y.2.1, y.2.2, y.1), ⟨hy, fun hleg ↦ hnot ?_⟩, rfl⟩, ?_⟩
  · simp only [mem_legUnion] at hleg ⊢; tauto
  · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
    exact ⟨hx, fun hleg ↦ hnot (by simp only [mem_legUnion] at hleg ⊢; tauto)⟩
end UnleggedAndCyclic

/-! ### 3. Renormalized box weights, $g$-box counts, and multidegree finiteness -/

section RenormAndFinite
variable {ξ μ ν : YoungDiagram}
/-- **Renormalized box weight**
$\xi_\pi(i, j, k) = 1 - (1_{(j, k) \in \xi_{\mathrm{BCY}}} + 1_{(k, i) \in \mu_{\mathrm{BCY}}} +
1_{(i, j) \in \nu_{\mathrm{BCY}}}) \in \mathbb{Z}$. -/
def boxWeight (ξ μ ν : YoungDiagram) (x : ℕ × ℕ × ℕ) : ℤ :=
  1 - ((if ξ.memBCY (x.2.1, x.2.2) then 1 else 0) +
    (if μ.memBCY (x.2.2, x.1) then 1 else 0) + (if ν.memBCY (x.1, x.2.1) then 1 else 0))
theorem boxWeight_def (ξ μ ν : YoungDiagram) (x : ℕ × ℕ × ℕ) :
    boxWeight ξ μ ν x =
      1 - ((if ξ.memBCY (x.2.1, x.2.2) then 1 else 0) +
        (if μ.memBCY (x.2.2, x.1) then 1 else 0) +
        (if ν.memBCY (x.1, x.2.1) then 1 else 0)) := by rfl
@[simp] theorem boxWeight_bot (x : ℕ × ℕ × ℕ) : boxWeight ⊥ ⊥ ⊥ x = 1 := by simp [boxWeight_def]
/-- Outside `legUnion ξ μ ν`, every cell has `boxWeight = 1`. -/
theorem boxWeight_of_notMem_legUnion {x : ℕ × ℕ × ℕ}
    (hx : x ∉ legUnion ξ μ ν) : boxWeight ξ μ ν x = 1 := by
  rw [mem_legUnion] at hx; rw [boxWeight_def]; simp only [YoungDiagram.memBCY_iff]
  split_ifs <;> omega
@[simp] theorem boxWeight_cycle (ξ μ ν : YoungDiagram) (x : ℕ × ℕ × ℕ) :
    boxWeight ν ξ μ (x.2.2, x.1, x.2.1) = boxWeight ξ μ ν x := by simp only [boxWeight_def]; ring
/-- Inside `legUnion ξ μ ν`, `boxWeight ξ μ ν x ≠ 0` iff `x` belongs to at least two legs. -/
theorem mem_legUnion_and_boxWeight_ne_zero_iff {x : ℕ × ℕ × ℕ} :
    (x ∈ legUnion ξ μ ν ∧ boxWeight ξ μ ν x ≠ 0) ↔
      (x ∈ legCylinder1 ξ ∧ x ∈ legCylinder2 μ) ∨
        (x ∈ legCylinder2 μ ∧ x ∈ legCylinder3 ν) ∨
        (x ∈ legCylinder3 ν ∧ x ∈ legCylinder1 ξ) := by
  simp only [mem_legUnion, mem_legCylinder1, mem_legCylinder2, mem_legCylinder3, boxWeight_def,
    YoungDiagram.memBCY_iff]
  by_cases h1 : x.2.1 < ξ.rowLen x.2.2 <;> by_cases h2 : x.2.2 < μ.rowLen x.1 <;>
    by_cases h3 : x.1 < ν.rowLen x.2.1 <;> simp [h1, h2, h3]
/-- Computable finite set of cells in `legUnion ξ μ ν` belonging to at least two leg cylinders. -/
def doubleTripleLegFinset (ξ μ ν : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (max (μ.colLen 0) (ν.rowLen 0)) ×ˢ
    Finset.range (max (ξ.rowLen 0) (ν.colLen 0)) ×ˢ
    Finset.range (max (ξ.colLen 0) (μ.rowLen 0))).filter
    fun x ↦ x ∈ legUnion ξ μ ν ∧ boxWeight ξ μ ν x ≠ 0
theorem doubleTripleLegFinset_def (ξ μ ν : YoungDiagram) :
    doubleTripleLegFinset ξ μ ν =
      (Finset.range (max (μ.colLen 0) (ν.rowLen 0)) ×ˢ
        Finset.range (max (ξ.rowLen 0) (ν.colLen 0)) ×ˢ
        Finset.range (max (ξ.colLen 0) (μ.rowLen 0))).filter
        fun x ↦ x ∈ legUnion ξ μ ν ∧ boxWeight ξ μ ν x ≠ 0 := by rfl
@[simp, grind =] theorem mem_doubleTripleLegFinset {x : ℕ × ℕ × ℕ} :
    x ∈ doubleTripleLegFinset ξ μ ν ↔ x ∈ legUnion ξ μ ν ∧ boxWeight ξ μ ν x ≠ 0 := by
  rw [doubleTripleLegFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases mem_legUnion_and_boxWeight_ne_zero_iff.mp h with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
  · exact ⟨lt_of_lt_of_le (YoungDiagram.snd_lt_colLen_zero_of_memBCY h2) (le_max_left _ _),
      lt_of_lt_of_le (YoungDiagram.fst_lt_rowLen_zero_of_memBCY h1) (le_max_left _ _),
      lt_of_lt_of_le (YoungDiagram.snd_lt_colLen_zero_of_memBCY h1) (le_max_left _ _)⟩
  · exact ⟨lt_of_lt_of_le (YoungDiagram.fst_lt_rowLen_zero_of_memBCY h3) (le_max_right _ _),
      lt_of_lt_of_le (YoungDiagram.snd_lt_colLen_zero_of_memBCY h3) (le_max_right _ _),
      lt_of_lt_of_le (YoungDiagram.fst_lt_rowLen_zero_of_memBCY h2) (le_max_right _ _)⟩
  · exact ⟨lt_of_lt_of_le (YoungDiagram.fst_lt_rowLen_zero_of_memBCY h3) (le_max_right _ _),
      lt_of_lt_of_le (YoungDiagram.fst_lt_rowLen_zero_of_memBCY h1) (le_max_left _ _),
      lt_of_lt_of_le (YoungDiagram.snd_lt_colLen_zero_of_memBCY h1) (le_max_left _ _)⟩
@[simp] theorem doubleTripleLegFinset_bot : doubleTripleLegFinset ⊥ ⊥ ⊥ = ∅ := by ext; simp
/-- Cyclic covariance of `doubleTripleLegFinset` under `(i, j, k) ↦ (k, i, j)`. -/
theorem doubleTripleLegFinset_cycle (ξ μ ν : YoungDiagram) :
    doubleTripleLegFinset ν ξ μ =
      (doubleTripleLegFinset ξ μ ν).image fun x ↦ (x.2.2, x.1, x.2.1) := by
  ext y; simp only [mem_doubleTripleLegFinset, Finset.mem_image]
  refine ⟨fun ⟨hleg, hw⟩ ↦ ⟨(y.2.1, y.2.2, y.1), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · simp only [mem_legUnion] at hleg ⊢; tauto
  · rwa [← boxWeight_cycle ξ μ ν (y.2.1, y.2.2, y.1)]
  · rintro ⟨x, ⟨hleg, hw⟩, rfl⟩
    exact ⟨by simp only [mem_legUnion] at hleg ⊢; tauto, by rwa [boxWeight_cycle]⟩
/-- Disjointness between `doubleTripleLegFinset ξ μ ν` and `π.extraCells`. -/
theorem disjoint_doubleTripleLegFinset_extraCells (π : Asymptotic3DPartition ξ μ ν) :
    Disjoint (doubleTripleLegFinset ξ μ ν) π.extraCells :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (mem_extraCells.mp hx₂).2 (mem_doubleTripleLegFinset.mp hx₁).1
/-- The set `{x ∈ π | boxWeight ξ μ ν x ≠ 0}` equals `doubleTripleLegFinset ξ μ ν ∪ π.extraCells`.
-/
theorem coe_doubleTripleLegFinset_union_extraCells (π : Asymptotic3DPartition ξ μ ν) :
    ((doubleTripleLegFinset ξ μ ν ∪ π.extraCells : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) =
      {x : ℕ × ℕ × ℕ | x ∈ π ∧ boxWeight ξ μ ν x ≠ 0} := by
  ext x
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_doubleTripleLegFinset,
    mem_extraCells, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hw⟩ ↦ ?_⟩
  · rcases h with ⟨hleg, hw⟩ | ⟨hx, hnot⟩
    · exact ⟨π.legUnion_subset hleg, hw⟩
    · rw [boxWeight_of_notMem_legUnion hnot]; exact ⟨hx, one_ne_zero⟩
  · by_cases hleg : x ∈ legUnion ξ μ ν; · exact Or.inl ⟨hleg, hw⟩
    · exact Or.inr ⟨hx, hleg⟩
/-- Finiteness of `{x ∈ π | boxWeight ξ μ ν x ≠ 0}` for every `π : Asymptotic3DPartition ξ μ ν`. -/
theorem finite_mem_and_boxWeight_ne_zero (π : Asymptotic3DPartition ξ μ ν) :
    {x : ℕ × ℕ × ℕ | x ∈ π ∧ boxWeight ξ μ ν x ≠ 0}.Finite := by
  rw [← π.coe_doubleTripleLegFinset_union_extraCells]; exact Finset.finite_toSet _
private lemma finset_sum_single_apply {α G : Type*} [DecidableEq G] (s : Finset α) (f : α → G)
    (g : G) : (∑ x ∈ s, Finsupp.single (f x) (1 : ℕ)) g = (s.filter fun x ↦ f x = g).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.filter_insert]
    split_ifs with h <;> simp [h, ha, add_comm]
/-- Multidegree `G →₀ ℕ` of extra-cell colors of `π` under `K : (ℕ × ℕ × ℕ) → G`. -/
noncomputable def extraColorFinsupp {G : Type*} (K : (ℕ × ℕ × ℕ) → G)
    (π : Asymptotic3DPartition ξ μ ν) : G →₀ ℕ := ∑ x ∈ π.extraCells, Finsupp.single (K x) 1
theorem extraColorFinsupp_def {G : Type*} (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) :
    π.extraColorFinsupp K = ∑ x ∈ π.extraCells, Finsupp.single (K x) 1 := by rfl
/-- Over `[DecidableEq G]`, `π.extraColorFinsupp K g` counts extra cells of color `g`. -/
theorem extraColorFinsupp_apply_eq_card_filter {G : Type*} [DecidableEq G]
    (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    π.extraColorFinsupp K g = (π.extraCells.filter fun x ↦ K x = g).card :=
  finset_sum_single_apply π.extraCells K g
@[simp] theorem extraColorFinsupp_bot {G : Type*} (K : (ℕ × ℕ × ℕ) → G) :
    (⊥ : Asymptotic3DPartition ξ μ ν).extraColorFinsupp K = 0 := by simp [extraColorFinsupp_def]
@[simp, grind =] theorem degree_extraColorFinsupp {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) :
    (π.extraColorFinsupp K).degree = π.extraCells.card := by
  rw [extraColorFinsupp_def, map_sum]; simp [Finsupp.degree_single]
@[simp] theorem extraColorFinsupp_eq_zero_iff {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) {π : Asymptotic3DPartition ξ μ ν} :
    π.extraColorFinsupp K = 0 ↔ π = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ extraColorFinsupp_bot K⟩
  have hdeg := congrArg Finsupp.degree h
  rwa [degree_extraColorFinsupp, map_zero, Finset.card_eq_zero, extraCells_eq_empty_iff] at hdeg
/-- **Renormalized $g$-box count**
$\|\pi\|_g = \sum_{(i, j, k) \in \pi,\, K(i, j, k) = g} \xi_\pi(i, j, k) \in \mathbb{Z}$. -/
noncomputable def renormCount {G : Type*} (K : (ℕ × ℕ × ℕ) → G)
    (π : Asymptotic3DPartition ξ μ ν) (g : G) : ℤ := by
  classical
  exact ∑ x ∈ (doubleTripleLegFinset ξ μ ν ∪ π.extraCells).filter (fun x ↦ K x = g),
    boxWeight ξ μ ν x
/-- Evaluation of `renormCount` as a `finsum` over `{x ∈ π // K x = g}`. -/
theorem renormCount_eq_finsum {G : Type*} (K : (ℕ × ℕ × ℕ) → G)
    (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    π.renormCount K g = ∑ᶠ x : {x : ℕ × ℕ × ℕ // x ∈ π ∧ K x = g}, boxWeight ξ μ ν x.val := by
  classical
  let s := (doubleTripleLegFinset ξ μ ν ∪ π.extraCells).filter fun x ↦ K x = g
  have hs_mem {x : ℕ × ℕ × ℕ} (hx : x ∈ s) : x ∈ π ∧ K x = g := by
    obtain ⟨hmem, hcol⟩ := Finset.mem_filter.mp hx
    have hset : x ∈ ((doubleTripleLegFinset ξ μ ν ∪ π.extraCells : Finset _) : Set _) :=
      Finset.mem_coe.mpr hmem
    rw [π.coe_doubleTripleLegFinset_union_extraCells] at hset; exact ⟨hset.1, hcol⟩
  let sSub : Finset {x : ℕ × ℕ × ℕ // x ∈ π ∧ K x = g} :=
    s.attach.image fun x ↦ ⟨x.val, hs_mem x.property⟩
  have hsupp : Function.support
      (fun x : {x : ℕ × ℕ × ℕ // x ∈ π ∧ K x = g} ↦ boxWeight ξ μ ν x.val) ⊆
      (sSub : Set {x : ℕ × ℕ × ℕ // x ∈ π ∧ K x = g}) := fun ⟨x, hxπ, hxg⟩ hx ↦ by
    rw [Function.mem_support] at hx; rw [Finset.mem_coe, Finset.mem_image]
    have hxs : x ∈ s := Finset.mem_filter.mpr ⟨by
      rw [← Finset.mem_coe, π.coe_doubleTripleLegFinset_union_extraCells]; exact ⟨hxπ, hx⟩, hxg⟩
    exact ⟨⟨x, hxs⟩, Finset.mem_attach _ _, rfl⟩
  have hinj : Set.InjOn (fun x : {x : ℕ × ℕ × ℕ // x ∈ s} ↦
      (⟨x.val, hs_mem x.property⟩ : {x : ℕ × ℕ × ℕ // x ∈ π ∧ K x = g})) ↑s.attach :=
    fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun u : {x // x ∈ π ∧ K x = g} ↦ u.val) h)
  rw [finsum_eq_sum_of_support_subset _ hsupp, show sSub = s.attach.image _ from rfl,
    Finset.sum_image hinj, Finset.sum_attach, renormCount]
/-- Explicit finite-sum formula for `(⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g`. -/
theorem renormCount_bot_eq_sum {G : Type*} [DecidableEq G] (K : (ℕ × ℕ × ℕ) → G) (g : G) :
    (⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g =
      ∑ x ∈ (doubleTripleLegFinset ξ μ ν).filter (fun x ↦ K x = g), boxWeight ξ μ ν x := by
  unfold renormCount; congr 1; ext; simp
/-- **Decomposition of `renormCount`** (typeclass-free form):
`π.renormCount K g = (⊥).renormCount K g + π.extraColorFinsupp K g`. -/
theorem renormCount_eq_bot_add_extraColorFinsupp {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    π.renormCount K g =
      (⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g + (π.extraColorFinsupp K g : ℤ) := by
  classical
  have hdisj := Finset.disjoint_filter_filter (p := fun x ↦ K x = g)
    (q := fun x ↦ K x = g) (disjoint_doubleTripleLegFinset_extraCells π)
  rw [renormCount, renormCount, extraCells_bot, Finset.union_empty, Finset.filter_union,
    Finset.sum_union hdisj, extraColorFinsupp_apply_eq_card_filter]
  congr 1
  have h1 : ∀ x ∈ π.extraCells.filter (fun x ↦ K x = g), boxWeight ξ μ ν x = 1 :=
    fun x hx ↦ boxWeight_of_notMem_legUnion (mem_extraCells.mp (Finset.mem_filter.mp hx).1).2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
/-- **Decomposition of the renormalized $g$-box count**:
`π.renormCount K g = (⊥).renormCount K g + (π.extraCells.filter (K · = g)).card`. -/
theorem renormCount_eq_min_add_card_extra {G : Type*} [DecidableEq G]
    (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    π.renormCount K g =
      (⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g +
        ((π.extraCells.filter fun x ↦ K x = g).card : ℤ) := by
  rw [renormCount_eq_bot_add_extraColorFinsupp, extraColorFinsupp_apply_eq_card_filter]
@[simp] theorem renormCount_unlegged_bot {G : Type*} (K : (ℕ × ℕ × ℕ) → G) (g : G) :
    (⊥ : Asymptotic3DPartition ⊥ ⊥ ⊥).renormCount K g = 0 := by classical simp [renormCount]
/-- Finiteness of the color support of `(⊥).renormCount K`. -/
theorem finite_support_renormCount_bot (ξ μ ν : YoungDiagram) {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) :
    (Function.support fun g : G ↦ (⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g).Finite := by
  classical
  refine ((doubleTripleLegFinset ξ μ ν).image K).finite_toSet.subset fun g hg ↦ ?_
  rw [Function.mem_support] at hg; rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot; push Not at hnot; refine hg ?_
  rw [renormCount, extraCells_bot, Finset.union_empty]
  exact Finset.sum_eq_zero fun x hx ↦
    absurd (Finset.mem_filter.mp hx).2 (hnot x (Finset.mem_filter.mp hx).1)
/-- Cyclic covariance of `extraColorFinsupp` under `cycleEquiv`. -/
theorem extraColorFinsupp_cycleEquiv {G : Type*} (K : (ℕ × ℕ × ℕ) → G)
    (π : Asymptotic3DPartition ξ μ ν) :
    (cycleEquiv ξ μ ν π).extraColorFinsupp (fun y ↦ K (y.2.1, y.2.2, y.1)) =
      π.extraColorFinsupp K := by
  rw [extraColorFinsupp_def, extraColorFinsupp_def, extraCells_cycleEquiv,
    Finset.sum_image fun _ _ _ _ h ↦ by
      injection h with h1 h'; injection h' with h2 h3; exact Prod.ext h2 (Prod.ext h3 h1)]
/-- Cyclic covariance of `renormCount` under `cycleEquiv`. -/
theorem renormCount_cycleEquiv {G : Type*} (K : (ℕ × ℕ × ℕ) → G)
    (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    (cycleEquiv ξ μ ν π).renormCount (fun y ↦ K (y.2.1, y.2.2, y.1)) g = π.renormCount K g := by
  rw [(cycleEquiv ξ μ ν π).renormCount_eq_bot_add_extraColorFinsupp,
    π.renormCount_eq_bot_add_extraColorFinsupp, extraColorFinsupp_cycleEquiv]
  congr 1; classical
  rw [renormCount, renormCount, extraCells_bot, extraCells_bot, Finset.union_empty,
    Finset.union_empty, doubleTripleLegFinset_cycle, Finset.filter_image,
    Finset.sum_image fun _ _ _ _ h ↦ by
      injection h with h1 h'; injection h' with h2 h3; exact Prod.ext h2 (Prod.ext h3 h1)]
  exact Finset.sum_congr rfl fun x _ ↦ boxWeight_cycle ξ μ ν x
/-- Injective color renaming preserves `renormCount`. -/
theorem renormCount_comp_injective {G H : Type*} {e : G → H} (he : Function.Injective e)
    (K : (ℕ × ℕ × ℕ) → G) (π : Asymptotic3DPartition ξ μ ν) (g : G) :
    π.renormCount (e ∘ K) (e g) = π.renormCount K g := by
  classical rw [renormCount, renormCount]; congr 1; ext; simp [Function.comp_apply, he.eq_iff]
private lemma not_le_card_extraCells_of_ray {π : Asymptotic3DPartition ξ μ ν} {N : ℕ}
    (hcard : π.extraCells.card ≤ N) (f : ℕ → ℕ × ℕ × ℕ) (hinj : Set.InjOn f ↑(Finset.range (N + 1)))
    (hmem : ∀ m ≤ N, f m ∈ π ∧ f m ∉ legUnion ξ μ ν) : False := by
  have hc := Finset.card_le_card (show (Finset.range (N + 1)).image f ⊆ π.extraCells from
    fun p hp ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      exact mem_extraCells.mpr (hmem m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))))
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc; omega
/-- Coordinate bounds on every extra cell of `π` when `π.extraCells.card ≤ N`. -/
theorem coords_lt_of_mem_extraCells {π : Asymptotic3DPartition ξ μ ν} {N : ℕ}
    (hcard : π.extraCells.card ≤ N) {x : ℕ × ℕ × ℕ} (hx : x ∈ π.extraCells) :
    x.1 < max (μ.colLen 0) (ν.rowLen 0) + N ∧
      x.2.1 < max (ξ.rowLen 0) (ν.colLen 0) + N ∧
      x.2.2 < max (ξ.colLen 0) (μ.rowLen 0) + N := by
  rcases x with ⟨i, j, k⟩; obtain ⟨hπ, hnot⟩ := mem_extraCells.mp hx
  rw [mem_legUnion] at hnot; dsimp only at hnot ⊢; refine ⟨?_, ?_, ?_⟩
  · by_contra hge; have hi := not_lt.mp hge
    have := le_max_left (μ.colLen 0) (ν.rowLen 0); have := le_max_right (μ.colLen 0) (ν.rowLen 0)
    refine not_le_card_extraCells_of_ray hcard (fun m ↦ (i - m, j, k)) (fun m₁ hm₁ m₂ hm₂ hm ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      have := congrArg Prod.fst hm; dsimp only at this; omega) fun m hm ↦
      ⟨π.mem_of_le (y := (i, j, k)) ⟨Nat.sub_le i m, le_rfl, le_rfl⟩ hπ, ?_⟩
    rw [mem_legUnion]; dsimp only; rintro (h1 | h2 | h3)
    · exact hnot (Or.inl h1)
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)] at h2; omega
    · have := ν.rowLen_anti 0 j (Nat.zero_le j); omega
  · by_contra hge; have hj := not_lt.mp hge
    have := le_max_left (ξ.rowLen 0) (ν.colLen 0); have := le_max_right (ξ.rowLen 0) (ν.colLen 0)
    refine not_le_card_extraCells_of_ray hcard (fun m ↦ (i, j - m, k)) (fun m₁ hm₁ m₂ hm₂ hm ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      have := congrArg (fun p ↦ p.2.1) hm; dsimp only at this; omega) fun m hm ↦
      ⟨π.mem_of_le (y := (i, j, k)) ⟨le_rfl, Nat.sub_le j m, le_rfl⟩ hπ, ?_⟩
    rw [mem_legUnion]; dsimp only; rintro (h1 | h2 | h3)
    · have := ξ.rowLen_anti 0 k (Nat.zero_le k); omega
    · exact hnot (Or.inr (Or.inl h2))
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)] at h3; omega
  · by_contra hge; have hk := not_lt.mp hge
    have := le_max_left (ξ.colLen 0) (μ.rowLen 0); have := le_max_right (ξ.colLen 0) (μ.rowLen 0)
    refine not_le_card_extraCells_of_ray hcard (fun m ↦ (i, j, k - m)) (fun m₁ hm₁ m₂ hm₂ hm ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      have := congrArg (fun p ↦ p.2.2) hm; dsimp only at this; omega) fun m hm ↦
      ⟨π.mem_of_le (y := (i, j, k)) ⟨le_rfl, le_rfl, Nat.sub_le k m⟩ hπ, ?_⟩
    rw [mem_legUnion]; dsimp only; rintro (h1 | h2 | h3)
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)] at h1; omega
    · have := μ.rowLen_anti 0 i (Nat.zero_le i); omega
    · exact hnot (Or.inr (Or.inr h3))
/-- **Finiteness of bounded-extra-volume asymptotic partitions**. -/
theorem finite_card_extraCells_le (ξ μ ν : YoungDiagram) (N : ℕ) :
    {π : Asymptotic3DPartition ξ μ ν | π.extraCells.card ≤ N}.Finite := by
  let B : Finset (ℕ × ℕ × ℕ) := Finset.range (max (μ.colLen 0) (ν.rowLen 0) + N) ×ˢ
    Finset.range (max (ξ.rowLen 0) (ν.colLen 0) + N) ×ˢ
    Finset.range (max (ξ.colLen 0) (μ.rowLen 0) + N)
  have : Finite {π : Asymptotic3DPartition ξ μ ν | π.extraCells.card ≤ N} :=
    Finite.of_injective
      (fun (π : {π : Asymptotic3DPartition ξ μ ν | π.extraCells.card ≤ N}) ↦
        (⟨π.val.extraCells, Finset.mem_powerset.mpr fun x hx ↦ by
          obtain ⟨h1, h2, h3⟩ := coords_lt_of_mem_extraCells π.property hx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2, Finset.mem_range.mpr h3⟩⟩⟩ :
          B.powerset))
      fun _ _ h ↦ Subtype.ext <| extraCells_injective (congrArg Subtype.val h)
  exact Set.toFinite _
/-- **Finiteness of fixed-extra-volume asymptotic partitions**. -/
theorem finite_card_extraCells_eq (ξ μ ν : YoungDiagram) (N : ℕ) :
    {π : Asymptotic3DPartition ξ μ ν | π.extraCells.card = N}.Finite :=
  (finite_card_extraCells_le ξ μ ν N).subset fun _ h ↦ le_of_eq h
/-- **Finiteness of fixed-multidegree asymptotic partitions** for any color type `G`. -/
theorem finite_extraColorFinsupp_eq (ξ μ ν : YoungDiagram) {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) (d : G →₀ ℕ) :
    {π : Asymptotic3DPartition ξ μ ν | π.extraColorFinsupp K = d}.Finite :=
  (finite_card_extraCells_eq ξ μ ν d.degree).subset fun π h ↦ by
    have hdeg := congrArg Finsupp.degree h; rwa [degree_extraColorFinsupp] at hdeg
/-- `Finite` subtype instance on `{π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d}`.
-/
instance instFiniteExtraColorFinsuppSubtype (ξ μ ν : YoungDiagram) {G : Type*}
    (K : (ℕ × ℕ × ℕ) → G) (d : G →₀ ℕ) :
    Finite {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d} :=
  finite_extraColorFinsupp_eq ξ μ ν K d
end RenormAndFinite

/-! ### 4. Bryan–Cadman–Young diagonal slicing bijection -/

section DiagonalSlicing
variable {ξ μ ν : YoungDiagram}
private lemma third_lt_bound_of_not_memBCY (π : Asymptotic3DPartition ξ μ ν)
    {i j k : ℕ} (hij : ¬ ν.memBCY (i, j)) (hk : (i, j, k) ∈ π) :
    k < max (ξ.colLen 0) (μ.rowLen 0) + π.extraCells.card := by
  by_cases hleg : (i, j, k) ∈ legUnion ξ μ ν
  · rw [mem_legUnion] at hleg; dsimp only at hleg; rcases hleg with h1 | h2 | h3
    · have := YoungDiagram.snd_lt_colLen_zero_of_memBCY
        (YoungDiagram.memBCY_iff (p := (j, k)).mpr h1)
      have := le_max_left (ξ.colLen 0) (μ.rowLen 0); omega
    · have := YoungDiagram.fst_lt_rowLen_zero_of_memBCY
        (YoungDiagram.memBCY_iff (p := (k, i)).mpr h2)
      have := le_max_right (ξ.colLen 0) (μ.rowLen 0); omega
    · exact absurd (YoungDiagram.memBCY_iff (p := (i, j)).mpr h3) hij
  · exact (coords_lt_of_mem_extraCells le_rfl (mem_extraCells.mpr ⟨hk, hleg⟩)).2.2
/-- Vertical column height $|\{k \in \mathbb{N} \mid (i, j, k) \in \pi\}|$ of `π` outside `ν_BCY`.
-/
noncomputable def colHeight (π : Asymptotic3DPartition ξ μ ν) (i j : ℕ) : ℕ := by
  classical
  exact ((Finset.range (max (ξ.colLen 0) (μ.rowLen 0) + π.extraCells.card)).filter
    fun k ↦ (i, j, k) ∈ π).card
/-- Vertical membership characterization outside `ν_BCY`: `(i, j, k) ∈ π ↔ k < π.colHeight i j`. -/
theorem mem_iff_lt_colHeight {π : Asymptotic3DPartition ξ μ ν} {i j : ℕ}
    (hij : ¬ ν.memBCY (i, j)) {k : ℕ} :
    (i, j, k) ∈ π ↔ k < π.colHeight i j := by
  classical
  let B := max (ξ.colLen 0) (μ.rowLen 0) + π.extraCells.card
  change (i, j, k) ∈ π ↔ k < ((Finset.range B).filter fun m ↦ (i, j, m) ∈ π).card
  refine ⟨fun hk ↦ ?_, fun hlt ↦ ?_⟩
  · have hc := Finset.card_le_card (show Finset.range (k + 1) ⊆
        (Finset.range B).filter fun m ↦ (i, j, m) ∈ π from fun m hm ↦ by
      have hmπ := π.mem_of_le (x := (i, j, m)) (y := (i, j, k))
        ⟨le_rfl, le_rfl, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩ hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (third_lt_bound_of_not_memBCY π hij hmπ), hmπ⟩)
    rw [Finset.card_range] at hc; omega
  · by_contra hnot
    have hsub : ((Finset.range B).filter fun m ↦ (i, j, m) ∈ π) ⊆ Finset.range k :=
      fun m hm ↦ Finset.mem_range.mpr <| by
        by_contra hge
        exact hnot (π.mem_of_le (x := (i, j, k)) (y := (i, j, m))
          ⟨le_rfl, le_rfl, not_lt.mp hge⟩ (Finset.mem_filter.mp hm).2)
    have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range k); omega
private lemma colHeight_eq_of_mem_iff {π : Asymptotic3DPartition ξ μ ν} {i j n : ℕ}
    (hij : ¬ ν.memBCY (i, j)) (h : ∀ k, (i, j, k) ∈ π ↔ k < n) :
    π.colHeight i j = n :=
  le_antisymm
    (not_lt.mp fun hlt ↦ lt_irrefl n ((h n).mp ((mem_iff_lt_colHeight hij).mpr hlt)))
    (not_lt.mp fun hlt ↦ lt_irrefl _ ((mem_iff_lt_colHeight hij).mp ((h _).mpr hlt)))
/-- Antitonicity of `colHeight` outside `ν_BCY`. -/
theorem colHeight_anti {π : Asymptotic3DPartition ξ μ ν} {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h₁ : ¬ ν.memBCY (i₁, j₁)) :
    π.colHeight i₂ j₂ ≤ π.colHeight i₁ j₁ := by
  have h₂ : ¬ ν.memBCY (i₂, j₂) := fun hm ↦ h₁ (ν.isLowerSet_memBCY ⟨hi, hj⟩ hm)
  by_contra hlt
  exact lt_irrefl _ <| (mem_iff_lt_colHeight h₁).mp <|
    π.mem_of_le (y := (i₂, j₂, π.colHeight i₁ j₁)) ⟨hi, hj, le_rfl⟩
      ((mem_iff_lt_colHeight h₂).mpr (not_le.mp hlt))
private lemma colHeight_sliceRay_eq_zero_of_le (π : Asymptotic3DPartition ξ μ ν) (m : ℤ) {r : ℕ}
    (hr : max (max (ξ.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0)) +
      π.extraCells.card ≤ r) :
    π.colHeight (ν.sliceRay m r).1 (ν.sliceRay m r).2 = 0 := by
  by_contra hne
  have h0 : ((ν.sliceRay m r).1, (ν.sliceRay m r).2, 0) ∈ π :=
    (mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m r)).mpr (Nat.pos_of_ne_zero hne)
  have hi : max (μ.colLen 0) (ν.rowLen 0) + π.extraCells.card ≤ (ν.sliceRay m r).1 := by
    have := le_max_right (max (ξ.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
    dsimp only [YoungDiagram.sliceRay]; omega
  have hj : max (ξ.rowLen 0) (ν.colLen 0) + π.extraCells.card ≤ (ν.sliceRay m r).2 := by
    have := le_max_left (max (ξ.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
    dsimp only [YoungDiagram.sliceRay]; omega
  by_cases hleg : ((ν.sliceRay m r).1, (ν.sliceRay m r).2, 0) ∈ legUnion ξ μ ν
  · rw [mem_legUnion] at hleg; dsimp only at hleg; rcases hleg with h1 | h2 | h3
    · have := le_max_left (ξ.rowLen 0) (ν.colLen 0); omega
    · have := le_max_left (μ.colLen 0) (ν.rowLen 0)
      rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)] at h2; omega
    · exact ν.not_memBCY_sliceRay m r (YoungDiagram.memBCY_iff.mpr h3)
  · have hlt := (coords_lt_of_mem_extraCells le_rfl (mem_extraCells.mpr ⟨h0, hleg⟩)).1; omega
/-- **The $m$-th diagonal slice** $\eta_{-m}(\pi)$ of `π : Asymptotic3DPartition ξ μ ν` outside
`legCylinder3 ν` along $i - j = m$. -/
noncomputable def diagSlice (π : Asymptotic3DPartition ξ μ ν) (m : ℤ) : YoungDiagram :=
  let R := max (max (ξ.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0)) + π.extraCells.card
  YoungDiagram.ofRowLensFin
    (fun r : Fin R ↦ π.colHeight (ν.sliceRay m r.val).1 (ν.sliceRay m r.val).2)
    (fun r₁ _ hr ↦ colHeight_anti (Nat.add_le_add_left hr _) (Nat.add_le_add_left hr _)
      (ν.not_memBCY_sliceRay m r₁.val))
@[simp, grind =] theorem rowLen_diagSlice (π : Asymptotic3DPartition ξ μ ν) (m : ℤ) (r : ℕ) :
    (π.diagSlice m).rowLen r = π.colHeight (ν.sliceRay m r).1 (ν.sliceRay m r).2 := by
  let R := max (max (ξ.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0)) + π.extraCells.card
  have hanti :
      Antitone (fun u : Fin R ↦ π.colHeight (ν.sliceRay m u.val).1 (ν.sliceRay m u.val).2) :=
    fun r₁ _ hr ↦ colHeight_anti (Nat.add_le_add_left hr _) (Nat.add_le_add_left hr _)
      (ν.not_memBCY_sliceRay m r₁.val)
  change (YoungDiagram.ofRowLensFin _ hanti).rowLen r = _
  by_cases hr : r < R
  · exact YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨r, hr⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (not_lt.mp hr),
      colHeight_sliceRay_eq_zero_of_le π m (not_lt.mp hr)]
private lemma sliceRay_of_rowLen_le {m : ℤ} (hm : (ν.rowLen 0 : ℤ) ≤ m) (r : ℕ) :
    ν.sliceRay m r = (m.toNat + r, r) := by
  rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
    YoungDiagram.bcyDiagCount_eq_zero_of_rowLen_le hm]; ext <;> dsimp only <;> omega
private lemma sliceRay_of_le_neg_colLen {m : ℤ} (hm : m ≤ -(ν.colLen 0 : ℤ)) (r : ℕ) :
    ν.sliceRay m r = (r, (-m).toNat + r) := by
  rw [YoungDiagram.sliceRay_def, YoungDiagram.sliceOrigin_def,
    YoungDiagram.bcyDiagCount_eq_zero_of_le_neg_colLen hm]; ext <;> dsimp only <;> omega
/-- Predicate characterizing $\mathbb{Z}$-indexed Young-diagram chains arising as diagonal slices
of `Asymptotic3DPartition ξ μ ν`. -/
def IsDiagSliceChain (ξ μ ν : YoungDiagram) (η : ℤ → YoungDiagram) : Prop :=
  (∀ m : ℤ, YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-m)) (η m) (η (m - 1))) ∧
    (∃ M₁ : ℤ, ∀ m : ℤ, M₁ ≤ m → η m = ξ.transpose) ∧
    (∃ M₂ : ℤ, ∀ m : ℤ, m ≤ M₂ → η m = μ)
theorem isDiagSliceChain_def (ξ μ ν : YoungDiagram) (η : ℤ → YoungDiagram) :
    IsDiagSliceChain ξ μ ν η =
      ((∀ m : ℤ, YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-m)) (η m) (η (m - 1))) ∧
        (∃ M₁ : ℤ, ∀ m : ℤ, M₁ ≤ m → η m = ξ.transpose) ∧
        (∃ M₂ : ℤ, ∀ m : ℤ, m ≤ M₂ → η m = μ)) := by rfl
/-- Every asymptotic $3$-dimensional partition's diagonal slices satisfy `IsDiagSliceChain`. -/
theorem isDiagSliceChain_diagSlice (π : Asymptotic3DPartition ξ μ ν) :
    IsDiagSliceChain ξ μ ν π.diagSlice := by
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · rcases ν.transpose.edgeSeq_mem_pair (-m) with hpos | hneg
    · rw [hpos, YoungDiagram.signedInterlaced_one, YoungDiagram.interlacedBy_iff]
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_one hpos; intro r
      have hnot₁ : ¬ ν.memBCY ((ν.sliceOrigin (m - 1)).1 + 1 + r, (ν.sliceOrigin (m - 1)).2 + r) :=
        by simpa only [YoungDiagram.sliceRay_def, horig] using ν.not_memBCY_sliceRay m r
      have hnot₂ := ν.not_memBCY_sliceRay (m - 1) r
      simp only [rowLen_diagSlice, YoungDiagram.sliceRay_def, horig]
      exact ⟨colHeight_anti (by omega) (by omega) hnot₁, colHeight_anti (by omega) le_rfl hnot₂⟩
    · rw [hneg, YoungDiagram.signedInterlaced_neg_one, YoungDiagram.interlacedBy_iff]
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_neg_one hneg; intro r
      have hnot₁ : ¬ ν.memBCY ((ν.sliceOrigin m).1 + r, (ν.sliceOrigin m).2 + 1 + r) :=
        by simpa only [YoungDiagram.sliceRay_def, horig] using ν.not_memBCY_sliceRay (m - 1) r
      have hnot₂ := ν.not_memBCY_sliceRay m r
      simp only [rowLen_diagSlice, YoungDiagram.sliceRay_def, horig]
      exact ⟨colHeight_anti (by omega) (by omega) hnot₁, colHeight_anti le_rfl (by omega) hnot₂⟩
  · let M₁ : ℕ := max (μ.colLen 0) (ν.rowLen 0) + π.extraCells.card
    refine ⟨(M₁ : ℤ), fun m hm ↦ YoungDiagram.rowLen_injective (funext fun r ↦ ?_)⟩
    have hν0 : (ν.rowLen 0 : ℤ) ≤ m := by have := le_max_right (μ.colLen 0) (ν.rowLen 0); omega
    have hμ0 : μ.colLen 0 ≤ m.toNat + r := by have := le_max_left (μ.colLen 0) (ν.rowLen 0); omega
    have hray := sliceRay_of_rowLen_le hν0 r; rw [rowLen_diagSlice, hray]
    refine colHeight_eq_of_mem_iff (hray ▸ ν.not_memBCY_sliceRay m r) fun k ↦ ⟨fun hk ↦ ?_, ?_⟩
    · by_cases hleg : (m.toNat + r, r, k) ∈ legUnion ξ μ ν
      · rw [mem_legUnion] at hleg; dsimp only at hleg; rcases hleg with h1 | h2 | h3
        · rw [YoungDiagram.rowLen_transpose]
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h1)
        · rw [YoungDiagram.rowLen_eq_zero_iff.mpr hμ0] at h2; omega
        · have := ν.rowLen_anti 0 r (Nat.zero_le r); omega
      · have hlt := (coords_lt_of_mem_extraCells le_rfl (mem_extraCells.mpr ⟨hk, hleg⟩)).1
        dsimp only at hlt; omega
    · intro hk; rw [YoungDiagram.rowLen_transpose] at hk
      exact π.leg1_subset <| (mem_legCylinder1 (x := (m.toNat + r, r, k))).mpr <|
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk)
  · let M₂ : ℕ := max (ξ.rowLen 0) (ν.colLen 0) + π.extraCells.card
    refine ⟨-(M₂ : ℤ), fun m hm ↦ YoungDiagram.rowLen_injective (funext fun r ↦ ?_)⟩
    have hν0 : m ≤ -(ν.colLen 0 : ℤ) := by have := le_max_right (ξ.rowLen 0) (ν.colLen 0); omega
    have hξ0 : ξ.rowLen 0 ≤ (-m).toNat + r := by
      have := le_max_left (ξ.rowLen 0) (ν.colLen 0); omega
    have hray := sliceRay_of_le_neg_colLen hν0 r; rw [rowLen_diagSlice, hray]
    refine colHeight_eq_of_mem_iff (hray ▸ ν.not_memBCY_sliceRay m r) fun k ↦ ⟨fun hk ↦ ?_, ?_⟩
    · by_cases hleg : (r, (-m).toNat + r, k) ∈ legUnion ξ μ ν
      · rw [mem_legUnion] at hleg; dsimp only at hleg; rcases hleg with h1 | h2 | h3
        · have := ξ.rowLen_anti 0 k (Nat.zero_le k); omega
        · exact h2
        · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)] at h3; omega
      · have hlt := (coords_lt_of_mem_extraCells le_rfl (mem_extraCells.mpr ⟨hk, hleg⟩)).2.1
        dsimp only at hlt; omega
    · exact fun hk ↦ π.leg2_subset ((mem_legCylinder2 (x := (r, (-m).toNat + r, k))).mpr hk)
private def sliceChainCells (ν : YoungDiagram) (η : ℤ → YoungDiagram) : Set (ℕ × ℕ × ℕ) :=
  {x | ν.memBCY (x.1, x.2.1) ∨
    x.2.2 < (η ((x.1 : ℤ) - (x.2.1 : ℤ))).rowLen
      (min x.1 x.2.1 - ν.bcyDiagCount ((x.1 : ℤ) - (x.2.1 : ℤ)))}
private lemma mem_sliceChainCells_sliceRay (ν : YoungDiagram) (η : ℤ → YoungDiagram)
    (m : ℤ) (r k : ℕ) :
    ((ν.sliceRay m r).1, (ν.sliceRay m r).2, k) ∈ sliceChainCells ν η ↔ k < (η m).rowLen r := by
  simp only [sliceChainCells, Set.mem_ofPred_eq, Prod.eta, ν.not_memBCY_sliceRay m r, false_or,
    ν.fst_sub_snd_sliceRay m r, ν.min_sliceRay_sub_bcyDiagCount m r]
private lemma isLowerSet_sliceChainCells (ν : YoungDiagram) {η : ℤ → YoungDiagram}
    (hinter : ∀ m : ℤ, YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-m)) (η m) (η (m - 1))) :
    IsLowerSet (sliceChainCells ν η) := by
  have step_i (i j k : ℕ) (h : (i + 1, j, k) ∈ sliceChainCells ν η) :
      (i, j, k) ∈ sliceChainCells ν η := by
    by_cases hν : ν.memBCY (i, j); · exact Or.inl hν
    have hν' : ¬ ν.memBCY (i + 1, j) := fun hm ↦
      hν (ν.isLowerSet_memBCY (a := (i + 1, j)) (b := (i, j)) ⟨Nat.le_succ i, le_rfl⟩ hm)
    let m : ℤ := ((i + 1 : ℕ) : ℤ) - (j : ℤ); have hm' : (i : ℤ) - (j : ℤ) = m - 1 := by omega
    let r₁ := min (i + 1) j - ν.bcyDiagCount m; let r₂ := min i j - ν.bcyDiagCount (m - 1)
    have hray₁ : ν.sliceRay m r₁ = (i + 1, j) := ν.sliceRay_sub_bcyDiagCount hν'
    have hray₂ : ν.sliceRay (m - 1) r₂ = (i, j) := by
      simpa only [hm'] using ν.sliceRay_sub_bcyDiagCount hν
    have hk₁ : k < (η m).rowLen r₁ := (mem_sliceChainCells_sliceRay ν η m r₁ k).mp
      (by rwa [show ((ν.sliceRay m r₁).1, (ν.sliceRay m r₁).2, k) = (i + 1, j, k) by rw [hray₁]])
    suffices hk₂ : k < (η (m - 1)).rowLen r₂ by
      have h'' := (mem_sliceChainCells_sliceRay ν η (m - 1) r₂ k).mpr hk₂
      rwa [show ((ν.sliceRay (m - 1) r₂).1, (ν.sliceRay (m - 1) r₂).2, k) = (i, j, k) by
        rw [hray₂]] at h''
    rcases ν.transpose.edgeSeq_mem_pair (-m) with hpos | hneg
    · have hs := hinter m; rw [hpos, YoungDiagram.signedInterlaced_one] at hs
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_one hpos
      have hr_eq : r₁ = r₂ := by
        have hsnd₁ := congrArg Prod.snd hray₁; have hsnd₂ := congrArg Prod.snd hray₂
        dsimp only [YoungDiagram.sliceRay] at hsnd₁ hsnd₂
        rw [horig] at hsnd₁; dsimp only at hsnd₁; omega
      exact lt_of_lt_of_le hk₁ (hr_eq ▸ (YoungDiagram.interlacedBy_iff.mp hs r₁).2)
    · have hs := hinter m; rw [hneg, YoungDiagram.signedInterlaced_neg_one] at hs
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_neg_one hneg
      have hr_eq : r₁ = r₂ + 1 := by
        have hfst₁ := congrArg Prod.fst hray₁; have hfst₂ := congrArg Prod.fst hray₂
        dsimp only [YoungDiagram.sliceRay] at hfst₁ hfst₂
        rw [horig] at hfst₂; dsimp only at hfst₂; omega
      exact lt_of_lt_of_le hk₁ (hr_eq ▸ (YoungDiagram.interlacedBy_iff.mp hs r₂).1)
  have step_j (i j k : ℕ) (h : (i, j + 1, k) ∈ sliceChainCells ν η) :
      (i, j, k) ∈ sliceChainCells ν η := by
    by_cases hν : ν.memBCY (i, j); · exact Or.inl hν
    have hν' : ¬ ν.memBCY (i, j + 1) := fun hm ↦
      hν (ν.isLowerSet_memBCY (a := (i, j + 1)) (b := (i, j)) ⟨le_rfl, Nat.le_succ j⟩ hm)
    let m : ℤ := (i : ℤ) - (j : ℤ); have hm' : (i : ℤ) - ((j + 1 : ℕ) : ℤ) = m - 1 := by omega
    let r₁ := min i j - ν.bcyDiagCount m; let r₂ := min i (j + 1) - ν.bcyDiagCount (m - 1)
    have hray₁ : ν.sliceRay m r₁ = (i, j) := ν.sliceRay_sub_bcyDiagCount hν
    have hray₂ : ν.sliceRay (m - 1) r₂ = (i, j + 1) := by
      simpa only [hm'] using ν.sliceRay_sub_bcyDiagCount hν'
    have hk₂ : k < (η (m - 1)).rowLen r₂ := (mem_sliceChainCells_sliceRay ν η (m - 1) r₂ k).mp
      (by rwa [show ((ν.sliceRay (m - 1) r₂).1, (ν.sliceRay (m - 1) r₂).2, k) =
        (i, j + 1, k) by rw [hray₂]])
    suffices hk₁ : k < (η m).rowLen r₁ by
      have h'' := (mem_sliceChainCells_sliceRay ν η m r₁ k).mpr hk₁
      rwa [show ((ν.sliceRay m r₁).1, (ν.sliceRay m r₁).2, k) = (i, j, k) by rw [hray₁]] at h''
    rcases ν.transpose.edgeSeq_mem_pair (-m) with hpos | hneg
    · have hs := hinter m; rw [hpos, YoungDiagram.signedInterlaced_one] at hs
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_one hpos
      have hr_eq : r₂ = r₁ + 1 := by
        have hfst₁ := congrArg Prod.fst hray₁; have hfst₂ := congrArg Prod.fst hray₂
        dsimp only [YoungDiagram.sliceRay] at hfst₁ hfst₂
        rw [horig] at hfst₁; dsimp only at hfst₁; omega
      exact lt_of_lt_of_le hk₂ (hr_eq ▸ (YoungDiagram.interlacedBy_iff.mp hs r₁).1)
    · have hs := hinter m; rw [hneg, YoungDiagram.signedInterlaced_neg_one] at hs
      have horig := YoungDiagram.sliceOrigin_of_edgeSeq_eq_neg_one hneg
      have hr_eq : r₂ = r₁ := by
        have hfst₁ := congrArg Prod.fst hray₁; have hfst₂ := congrArg Prod.fst hray₂
        dsimp only [YoungDiagram.sliceRay] at hfst₁ hfst₂
        rw [horig] at hfst₂; dsimp only at hfst₂; omega
      exact lt_of_lt_of_le hk₂ (hr_eq ▸ (YoungDiagram.interlacedBy_iff.mp hs r₁).2)
  rintro ⟨i₂, j₂, k₂⟩ ⟨i₁, j₁, k₁⟩ ⟨hi, hj, hk⟩ h₂
  have hk₁ : (i₂, j₂, k₁) ∈ sliceChainCells ν η :=
    h₂.elim Or.inl fun hlt ↦ Or.inr (lt_of_le_of_lt hk hlt)
  obtain ⟨di, rfl⟩ := Nat.exists_eq_add_of_le hi; obtain ⟨dj, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hi hj hk h₂
  induction di with
  | zero =>
    rw [Nat.add_zero] at hk₁
    induction dj with
    | zero => simpa using hk₁
    | succ dj ihj => exact ihj (step_j i₁ (j₁ + dj) k₁ hk₁)
  | succ di ihi => exact ihi (step_i (i₁ + di) (j₁ + dj) k₁ (by rwa [Nat.add_assoc]))
/-- Reconstruct an `Asymptotic3DPartition ξ μ ν` from a diagonal-slice chain `η`. -/
noncomputable def ofDiagSliceChain (η : ℤ → YoungDiagram) (hη : IsDiagSliceChain ξ μ ν η) :
    Asymptotic3DPartition ξ μ ν where
  cells := sliceChainCells ν η
  isLowerSet := isLowerSet_sliceChainCells ν hη.1
  leg1_subset := by
    obtain ⟨M₁, hM₁⟩ := hη.2.1; rintro ⟨i, j, k⟩ hx; rw [mem_legCylinder1] at hx; dsimp only at hx
    let m : ℤ := max M₁ (max (ν.rowLen 0 : ℤ) ((i : ℤ) - (j : ℤ)))
    have hm₁ : M₁ ≤ m := le_max_left _ _
    have hmν : (ν.rowLen 0 : ℤ) ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hmij : (i : ℤ) - (j : ℤ) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hray := sliceRay_of_rowLen_le hmν j
    have hy : (m.toNat + j, j, k) ∈ sliceChainCells ν η := by
      have h' : ((ν.sliceRay m j).1, (ν.sliceRay m j).2, k) ∈ sliceChainCells ν η := by
        rw [mem_sliceChainCells_sliceRay, hM₁ m hm₁, YoungDiagram.rowLen_transpose]
        exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hx)
      rwa [show ((ν.sliceRay m j).1, (ν.sliceRay m j).2, k) =
        (m.toNat + j, j, k) by rw [hray]] at h'
    exact isLowerSet_sliceChainCells ν hη.1
      (a := (m.toNat + j, j, k)) (b := (i, j, k)) ⟨by omega, le_rfl, le_rfl⟩ hy
  leg2_subset := by
    obtain ⟨M₂, hM₂⟩ := hη.2.2; rintro ⟨i, j, k⟩ hx; rw [mem_legCylinder2] at hx; dsimp only at hx
    let m : ℤ := min M₂ (min (-(ν.colLen 0 : ℤ)) ((i : ℤ) - (j : ℤ)))
    have hm₂ : m ≤ M₂ := min_le_left _ _
    have hmν : m ≤ -(ν.colLen 0 : ℤ) := (min_le_right _ _).trans (min_le_left _ _)
    have hmij : m ≤ (i : ℤ) - (j : ℤ) := (min_le_right _ _).trans (min_le_right _ _)
    have hray := sliceRay_of_le_neg_colLen hmν i
    have hy : (i, (-m).toNat + i, k) ∈ sliceChainCells ν η := by
      have h' : ((ν.sliceRay m i).1, (ν.sliceRay m i).2, k) ∈ sliceChainCells ν η := by
        rw [mem_sliceChainCells_sliceRay, hM₂ m hm₂]; exact hx
      rwa [show ((ν.sliceRay m i).1, (ν.sliceRay m i).2, k) = (i, (-m).toNat + i, k) by
        rw [hray]] at h'
    have hjm : j ≤ (-m).toNat + i := by omega
    exact isLowerSet_sliceChainCells ν hη.1
      (a := (i, (-m).toNat + i, k)) (b := (i, j, k)) ⟨le_rfl, hjm, le_rfl⟩ hy
  leg3_subset := fun _ hx ↦ Or.inl hx
  diff_finite := by
    classical
    obtain ⟨M₁, hM₁⟩ := hη.2.1; obtain ⟨M₂, hM₂⟩ := hη.2.2
    let B₁ : ℤ := max M₁ (ν.rowLen 0 : ℤ); let B₂ : ℤ := min M₂ (-(ν.colLen 0 : ℤ))
    let F : Finset (ℕ × ℕ × ℕ) := (Finset.Ioo B₂ B₁).biUnion fun m ↦
      (η m).cells.image fun p ↦ ((ν.sliceRay m p.1).1, (ν.sliceRay m p.1).2, p.2)
    refine F.finite_toSet.subset ?_
    rintro ⟨i, j, k⟩ ⟨hmem, hnot⟩
    have hnot3 : ¬ ν.memBCY (i, j) := fun h3 ↦ hnot (Set.mem_union_right _ h3)
    rcases hmem with h3 | hk; · exact absurd h3 hnot3
    dsimp only at hk
    let m : ℤ := (i : ℤ) - (j : ℤ); let r : ℕ := min i j - ν.bcyDiagCount m
    have hray : ν.sliceRay m r = (i, j) := ν.sliceRay_sub_bcyDiagCount hnot3
    have hm_lt : m < B₁ := by
      by_contra hge; have hB₁ := not_lt.mp hge
      have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hB₁
      have hmν : (ν.rowLen 0 : ℤ) ≤ m := (le_max_right _ _).trans hB₁
      have hrj : r = j := by rw [sliceRay_of_rowLen_le hmν] at hray; exact congrArg Prod.snd hray
      change k < (η m).rowLen r at hk; rw [hM₁ m hm₁, hrj, YoungDiagram.rowLen_transpose] at hk
      exact hnot <| Set.mem_union_left _ <| Set.mem_union_left _ <|
        (mem_legCylinder1 (x := (i, j, k))).mpr <|
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk)
    have hm_gt : B₂ < m := by
      by_contra hle; have hB₂ := not_lt.mp hle
      have hm₂ : m ≤ M₂ := hB₂.trans (min_le_left _ _)
      have hmν : m ≤ -(ν.colLen 0 : ℤ) := hB₂.trans (min_le_right _ _)
      have hri : r = i := by
        rw [sliceRay_of_le_neg_colLen hmν] at hray; exact congrArg Prod.fst hray
      change k < (η m).rowLen r at hk; rw [hM₂ m hm₂, hri] at hk
      exact hnot <| Set.mem_union_left _ <| Set.mem_union_right _ <|
        (mem_legCylinder2 (x := (i, j, k))).mpr hk
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_Ioo.mpr ⟨hm_gt, hm_lt⟩, Finset.mem_image.mpr
      ⟨(r, k), (YoungDiagram.mem_cells (r, k)).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hk),
        by dsimp only; rw [hray]⟩⟩
/-- **Bryan–Cadman–Young diagonal slicing bijection** between `Asymptotic3DPartition ξ μ ν` and
signed-interlacing chains `IsDiagSliceChain ξ μ ν`. -/
noncomputable def diagSliceEquiv (ξ μ ν : YoungDiagram) :
    Asymptotic3DPartition ξ μ ν ≃ {η : ℤ → YoungDiagram // IsDiagSliceChain ξ μ ν η} where
  toFun π := ⟨π.diagSlice, π.isDiagSliceChain_diagSlice⟩
  invFun η := ofDiagSliceChain η.val η.property
  left_inv π := by
    ext ⟨i, j, k⟩
    change ((i, j, k) ∈ sliceChainCells ν π.diagSlice) ↔ (i, j, k) ∈ π
    by_cases hν : ν.memBCY (i, j)
    · exact ⟨fun _ ↦ π.leg3_subset hν, fun _ ↦ Or.inl hν⟩
    · simp only [sliceChainCells, Set.mem_ofPred_eq, hν, false_or, rowLen_diagSlice,
        ν.sliceRay_sub_bcyDiagCount hν, mem_iff_lt_colHeight hν]
  right_inv η := Subtype.ext <| funext fun m ↦ YoungDiagram.rowLen_injective <| funext fun r ↦ by
    rw [rowLen_diagSlice]
    exact colHeight_eq_of_mem_iff (ν.not_memBCY_sliceRay m r)
      (mem_sliceChainCells_sliceRay ν η.val m r)
@[simp] theorem diagSliceEquiv_apply (π : Asymptotic3DPartition ξ μ ν) (m : ℤ) :
    (diagSliceEquiv ξ μ ν π).val m = π.diagSlice m := by rfl
end DiagonalSlicing

end Asymptotic3DPartition

/-! ### 5. Orbifold DT $G$-vertices and concrete colorings -/

open MvPowerSeries

section GeneralGroup
variable {G : Type*}
/-- **Extra-cell generating series** in `MvPowerSeries G ℚ` counting asymptotic $3$-dimensional
partitions `π : Asymptotic3DPartition ξ μ ν` of each extra-cell color multidegree `d : G →₀ ℕ`. -/
noncomputable def extraPartitionSeries (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) : MvPowerSeries G ℚ :=
  fun d ↦ (Nat.card {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d} : ℚ)
theorem coeff_extraPartitionSeries_def (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) (d : G →₀ ℕ) :
    coeff d (extraPartitionSeries K ξ μ ν) =
      (Nat.card {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d} : ℚ) := by rfl
@[simp, grind =] theorem coeff_extraPartitionSeries (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) (d : G →₀ ℕ) :
    coeff d (extraPartitionSeries K ξ μ ν) =
      (Nat.card {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d} : ℚ) := by rfl
/-- Over `[DecidableEq G]`, `coeff d (extraPartitionSeries K ξ μ ν)` counts partitions whose
extra-cell color cardinalities `(π.extraCells.filter (K · = g)).card` equal `d g` for all `g`. -/
theorem coeff_extraPartitionSeries_eq_natCard_filter [DecidableEq G]
    (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) (d : G →₀ ℕ) :
    coeff d (extraPartitionSeries K ξ μ ν) =
      (Nat.card {π : Asymptotic3DPartition ξ μ ν //
        ∀ g : G, (π.extraCells.filter fun x ↦ K x = g).card = d g} : ℚ) := by
  rw [coeff_extraPartitionSeries]; congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun π ↦ ?_)
  rw [Finsupp.ext_iff]
  exact forall_congr' fun g ↦ by rw [π.extraColorFinsupp_apply_eq_card_filter]
@[simp, grind =] theorem constantCoeff_extraPartitionSeries (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) : constantCoeff (extraPartitionSeries K ξ μ ν) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_extraPartitionSeries]
  have huniq : Unique {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = 0} :=
    { default := ⟨⊥, Asymptotic3DPartition.extraColorFinsupp_bot K⟩
      uniq := fun ⟨_, hπ⟩ ↦
        Subtype.ext ((Asymptotic3DPartition.extraColorFinsupp_eq_zero_iff K).mp hπ) }
  rw [Nat.card_unique, Nat.cast_one]
/-- `extraPartitionSeries K ξ μ ν` is always a unit in `MvPowerSeries G ℚ`. -/
theorem isUnit_extraPartitionSeries (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    IsUnit (extraPartitionSeries K ξ μ ν) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_extraPartitionSeries]; exact isUnit_one)
/-- `extraPartitionSeries K ξ μ ν` is always nonzero in `MvPowerSeries G ℚ`. -/
theorem extraPartitionSeries_ne_zero (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    extraPartitionSeries K ξ μ ν ≠ 0 := (isUnit_extraPartitionSeries K ξ μ ν).ne_zero
private lemma prod_X_eq_monomial (K : (ℕ × ℕ × ℕ) → G) (s : Finset (ℕ × ℕ × ℕ)) :
    (∏ x ∈ s, (X (K x) : MvPowerSeries G ℚ)) =
      monomial (∑ x ∈ s, Finsupp.single (K x) 1) (1 : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_def, monomial_mul_monomial, one_mul]
/-- **Finite-cutoff polynomial approximation of `extraPartitionSeries`** for `d.degree ≤ N`. -/
theorem coeff_extraPartitionSeries_eq_sum_le (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) {N : ℕ} {d : G →₀ ℕ} (hd : d.degree ≤ N) :
    coeff d (extraPartitionSeries K ξ μ ν) =
      coeff d (∑ π ∈ (Asymptotic3DPartition.finite_card_extraCells_le ξ μ ν N).toFinset,
        ∏ x ∈ π.extraCells, (X (K x) : MvPowerSeries G ℚ)) := by
  classical
  let S := (Asymptotic3DPartition.finite_card_extraCells_le ξ μ ν N).toFinset
  have heqv : {π : Asymptotic3DPartition ξ μ ν // π.extraColorFinsupp K = d} ≃
      (S.filter fun π ↦ π.extraColorFinsupp K = d) :=
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr <| by
        change π.extraCells.card ≤ N
        have hdeg := congrArg Finsupp.degree hπ
        rw [π.degree_extraColorFinsupp] at hdeg; omega, hπ⟩⟩
      invFun := fun ⟨π, h⟩ ↦ ⟨π, (Finset.mem_filter.mp h).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [coeff_extraPartitionSeries, Nat.card_congr heqv, Nat.card_eq_fintype_card,
    Fintype.card_coe, map_sum]
  simp_rw [prod_X_eq_monomial, coeff_monomial, ← Asymptotic3DPartition.extraColorFinsupp_def]
  rw [← Finset.sum_filter]; simp [S, eq_comm]
/-- Variable renaming of `extraPartitionSeries` along a color bijection `e : G ≃ H`. -/
theorem rename_extraPartitionSeries {H : Type*} (e : G ≃ H) (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) :
    rename e (extraPartitionSeries K ξ μ ν) = extraPartitionSeries (e ∘ K) ξ μ ν := by
  classical
  ext d
  have hmap (π : Asymptotic3DPartition ξ μ ν) :
      π.extraColorFinsupp (e ∘ K) = Finsupp.equivMapDomain e (π.extraColorFinsupp K) := by
    ext h; rw [Finsupp.equivMapDomain_apply, π.extraColorFinsupp_apply_eq_card_filter,
      π.extraColorFinsupp_apply_eq_card_filter]
    congr 1; ext x; simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff]
    exact fun _ ↦ ⟨fun heq ↦ by rw [← heq]; simp, fun heq ↦ by rw [heq]; simp⟩
  rw [show rename e (extraPartitionSeries K ξ μ ν) =
      rename e.toEmbedding (extraPartitionSeries K ξ μ ν) from rfl]
  obtain ⟨d₀, rfl⟩ : ∃ d₀ : G →₀ ℕ, Finsupp.embDomain e.toEmbedding d₀ = d :=
    ⟨d.comapDomain e e.injective.injOn, by
      ext h; obtain ⟨g, rfl⟩ := e.surjective h
      simp [Finsupp.embDomain_apply, Finsupp.comapDomain_apply]⟩
  rw [coeff_embDomain_rename, coeff_extraPartitionSeries, coeff_extraPartitionSeries]; congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun π ↦ ?_)
  rw [hmap π]
  exact ⟨fun h ↦ by
      rw [h]; ext; simp [Finsupp.equivMapDomain_apply, Finsupp.embDomain_eq_mapDomain],
    fun h ↦ by
      ext g; have hg := Finsupp.ext_iff.mp h (e g)
      simpa [Finsupp.equivMapDomain_apply, Finsupp.embDomain_eq_mapDomain] using hg⟩
/-- Cyclic invariance of `extraPartitionSeries` under `cycleEquiv`. -/
theorem extraPartitionSeries_cycle (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    extraPartitionSeries (fun y ↦ K (y.2.1, y.2.2, y.1)) ν ξ μ = extraPartitionSeries K ξ μ ν := by
  ext d; rw [coeff_extraPartitionSeries, coeff_extraPartitionSeries]; congr 1
  exact Nat.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨(Asymptotic3DPartition.cycleEquiv ξ μ ν).symm π, by
        rw [← Asymptotic3DPartition.extraColorFinsupp_cycleEquiv K,
          OrderIso.apply_symm_apply, hπ]⟩
      invFun := fun ⟨π, hπ⟩ ↦ ⟨Asymptotic3DPartition.cycleEquiv ξ μ ν π, by
        rw [Asymptotic3DPartition.extraColorFinsupp_cycleEquiv K, hπ]⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (OrderIso.apply_symm_apply _ π)
      right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (OrderIso.symm_apply_apply _ π) }
/-- **Orbifold Donaldson–Thomas $G$-vertex** $V_{\xi\mu\nu}^G$ in `FormalSeriesField G`. -/
noncomputable def orbifoldVertex (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    FormalSeriesField G :=
  (∏ᶠ g : G,
    (algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (X g)) ^
      ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g)) *
    algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (extraPartitionSeries K ξ μ ν)
theorem orbifoldVertex_def (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    orbifoldVertex K ξ μ ν =
      (∏ᶠ g : G,
        (algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (X g)) ^
          ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g)) *
        algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G)
          (extraPartitionSeries K ξ μ ν) := by rfl
/-- Over `[Fintype G]`, `orbifoldVertex` equals the finite product over `G`. -/
theorem orbifoldVertex_eq_prod [Fintype G] (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    orbifoldVertex K ξ μ ν =
      (∏ g : G,
        (algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (X g)) ^
          ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g)) *
        algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (extraPartitionSeries K ξ μ ν) := by
  rw [orbifoldVertex_def, finprod_eq_prod_of_fintype]
@[simp] theorem orbifoldVertex_bot (K : (ℕ × ℕ × ℕ) → G) :
    orbifoldVertex K ⊥ ⊥ ⊥ =
      algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (extraPartitionSeries K ⊥ ⊥ ⊥) := by
  simp [orbifoldVertex_def]
private lemma mulSupport_subset_support_renormCount_bot (K : (ℕ × ℕ × ℕ) → G)
    (ξ μ ν : YoungDiagram) :
    Function.mulSupport
      (fun g : G ↦ (algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (X g)) ^
        ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount K g)) ⊆
      ((Asymptotic3DPartition.finite_support_renormCount_bot ξ μ ν K).toFinset : Set G) :=
  fun g hg ↦ by
    rw [Function.mem_mulSupport] at hg
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; rw [h0, zpow_zero] at hg; exact hg rfl
/-- **Nonvanishing of the orbifold Donaldson–Thomas $G$-vertex** `orbifoldVertex K ξ μ ν ≠ 0`. -/
theorem orbifoldVertex_ne_zero (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    orbifoldVertex K ξ μ ν ≠ 0 := by
  rw [orbifoldVertex_def,
    finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_support_renormCount_bot K ξ μ ν)]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun g _ ↦ zpow_ne_zero _ ?_) ?_
  · rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro hX; have hc := congrArg (coeff (Finsupp.single g 1)) hX; simp at hc
  · rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact extraPartitionSeries_ne_zero K ξ μ ν
/-- **Variable-renaming covariance of `orbifoldVertex`** along a color bijection `e : G ≃ H`. -/
theorem renameFormalSeriesFieldEquiv_orbifoldVertex {H : Type*} (e : G ≃ H)
    (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    renameFormalSeriesFieldEquiv e (orbifoldVertex K ξ μ ν) = orbifoldVertex (e ∘ K) ξ μ ν := by
  classical
  let sG := (Asymptotic3DPartition.finite_support_renormCount_bot ξ μ ν K).toFinset
  have hsubH : Function.mulSupport
      (fun h : H ↦ (algebraMap (MvPowerSeries H ℚ) (FormalSeriesField H) (X h)) ^
        ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount (e ∘ K) h)) ⊆
      ((sG.map e.toEmbedding) : Set H) := fun h hh ↦ by
    obtain ⟨g, rfl⟩ := e.surjective h
    rw [Function.mem_mulSupport, Asymptotic3DPartition.renormCount_comp_injective e.injective] at hh
    rw [Finset.mem_coe, Finset.mem_map_equiv, Equiv.symm_apply_apply,
      Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; rw [h0, zpow_zero] at hh; exact hh rfl
  rw [orbifoldVertex_def, orbifoldVertex_def,
    finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_support_renormCount_bot K ξ μ ν),
    finprod_eq_prod_of_mulSupport_subset _ hsubH, map_mul, map_prod,
    renameFormalSeriesFieldEquiv_algebraMap, rename_extraPartitionSeries, Finset.prod_map]
  congr 1; refine Finset.prod_congr rfl fun g _ ↦ ?_
  rw [map_zpow₀, renameFormalSeriesFieldEquiv_algebraMap, rename_X]
  change (algebraMap (MvPowerSeries H ℚ) (FormalSeriesField H) (X (e g))) ^ _ =
    (algebraMap (MvPowerSeries H ℚ) (FormalSeriesField H) (X (e g))) ^
      ((⊥ : Asymptotic3DPartition ξ μ ν).renormCount (e ∘ K) (e g))
  rw [Asymptotic3DPartition.renormCount_comp_injective e.injective]
/-- **Cyclic $C_3$-symmetry of `orbifoldVertex`** under `(ξ, μ, ν) ↦ (ν, ξ, μ)`. -/
theorem orbifoldVertex_cycle (K : (ℕ × ℕ × ℕ) → G) (ξ μ ν : YoungDiagram) :
    orbifoldVertex (fun y ↦ K (y.2.1, y.2.2, y.1)) ν ξ μ = orbifoldVertex K ξ μ ν := by
  rw [orbifoldVertex_def, orbifoldVertex_def, extraPartitionSeries_cycle]
  congr 1; refine finprod_congr fun g ↦ ?_; congr 1
  rw [show (⊥ : Asymptotic3DPartition ν ξ μ) = Asymptotic3DPartition.cycleEquiv ξ μ ν ⊥ from
    (Asymptotic3DPartition.cycleEquiv_bot ξ μ ν).symm, Asymptotic3DPartition.renormCount_cycleEquiv]
end GeneralGroup

/-- **$\mathbb{Z}_n$-coloring monoid homomorphism** $K_{\mathbb{Z}_n}(i, j, k) = \overline{i} -
\overline{j} \in \mathbb{Z}_n$. -/
def znColoring (n : ℕ) : (ℕ × ℕ × ℕ) →+ ZMod n where
  toFun x := (x.1 : ZMod n) - (x.2.1 : ZMod n)
  map_zero' := by simp
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring
@[simp, grind =] theorem znColoring_apply (n : ℕ) (x : ℕ × ℕ × ℕ) :
    znColoring n x = (x.1 : ZMod n) - (x.2.1 : ZMod n) := by rfl
theorem znColoring_e1 (n : ℕ) : znColoring n (1, 0, 0) = 1 := by simp
theorem znColoring_e2 (n : ℕ) : znColoring n (0, 1, 0) = -1 := by simp
theorem znColoring_e3 (n : ℕ) : znColoring n (0, 0, 1) = 0 := by simp
/-- Monochromaticity of diagonal slices under `znColoring n`: every box along `ν.sliceRay m` has
color `(m : ZMod n)`. -/
@[grind =] theorem znColoring_sliceCell (n : ℕ) (ν : YoungDiagram) (m : ℤ) (r k : ℕ) :
    znColoring n ((ν.sliceRay m r).1, (ν.sliceRay m r).2, k) = (m : ZMod n) := by
  have h := congrArg (Int.cast (R := ZMod n)) (ν.fst_sub_snd_sliceRay m r)
  push_cast at h; exact h
/-- **Orbifold Donaldson–Thomas $\mathbb{Z}_n$-vertex** $V_{\xi\mu\nu}^{\mathbb{Z}_n}$ in
`FormalSeriesField (ZMod n)`. -/
noncomputable def dtZnVertex (n : ℕ) (ξ μ ν : YoungDiagram) : FormalSeriesField (ZMod n) :=
  orbifoldVertex (znColoring n) ξ μ ν
theorem dtZnVertex_def (n : ℕ) (ξ μ ν : YoungDiagram) :
    dtZnVertex n ξ μ ν = orbifoldVertex (znColoring n) ξ μ ν := by rfl
/-- Nonvanishing of `dtZnVertex n ξ μ ν`. -/
theorem dtZnVertex_ne_zero (n : ℕ) (ξ μ ν : YoungDiagram) : dtZnVertex n ξ μ ν ≠ 0 :=
  orbifoldVertex_ne_zero (znColoring n) ξ μ ν
/-- **$\mathbb{Z}_2 \times \mathbb{Z}_2$-coloring monoid homomorphism**
$K_{\mathbb{Z}_2 \times \mathbb{Z}_2}(i, j, k) = (i + k, j + k) \in \mathbb{Z}_2 \times
\mathbb{Z}_2$ sending $(1, 0, 0) \mapsto (1, 0)$, $(0, 1, 0) \mapsto (0, 1)$, $(0, 0, 1) \mapsto
(1, 1)$. -/
def z2z2Coloring : (ℕ × ℕ × ℕ) →+ ZMod 2 × ZMod 2 where
  toFun x := ((x.1 : ZMod 2) + (x.2.2 : ZMod 2), (x.2.1 : ZMod 2) + (x.2.2 : ZMod 2))
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp <;> ring
@[simp, grind =] theorem z2z2Coloring_apply (x : ℕ × ℕ × ℕ) :
    z2z2Coloring x =
      ((x.1 : ZMod 2) + (x.2.2 : ZMod 2), (x.2.1 : ZMod 2) + (x.2.2 : ZMod 2)) := by rfl
theorem z2z2Coloring_e1 : z2z2Coloring (1, 0, 0) = (1, 0) := by ext <;> simp
theorem z2z2Coloring_e2 : z2z2Coloring (0, 1, 0) = (0, 1) := by ext <;> simp
theorem z2z2Coloring_e3 : z2z2Coloring (0, 0, 1) = (1, 1) := by ext <;> simp
/-- Along `ν.sliceRay m`, `z2z2Coloring` alternates by `(1, 1)` according to `r + k` mod `2`. -/
theorem z2z2Coloring_sliceCell (ν : YoungDiagram) (m : ℤ) (r k : ℕ) :
    z2z2Coloring ((ν.sliceRay m r).1, (ν.sliceRay m r).2, k) =
      z2z2Coloring ((ν.sliceOrigin m).1, (ν.sliceOrigin m).2, 0) +
        (((r + k : ℕ) : ZMod 2), ((r + k : ℕ) : ZMod 2)) := by
  ext <;> simp [YoungDiagram.sliceRay_def] <;> ring
/-- Explicit origin color of the $m$-th diagonal slice under `z2z2Coloring`. -/
theorem z2z2Coloring_sliceOrigin (ν : YoungDiagram) (m : ℤ) :
    z2z2Coloring ((ν.sliceOrigin m).1, (ν.sliceOrigin m).2, 0) =
      (((m.toNat : ZMod 2) + (ν.bcyDiagCount m : ZMod 2)),
        (((-m).toNat : ZMod 2) + (ν.bcyDiagCount m : ZMod 2))) := by
  ext <;> simp [YoungDiagram.sliceOrigin_def]
/-- **Orbifold Donaldson–Thomas $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex**
$V_{\xi\mu\nu}^{\mathbb{Z}_2 \times \mathbb{Z}_2}$ in `FormalSeriesField (ZMod 2 × ZMod 2)`. -/
noncomputable def dtZ2Z2Vertex (ξ μ ν : YoungDiagram) : FormalSeriesField (ZMod 2 × ZMod 2) :=
  orbifoldVertex z2z2Coloring ξ μ ν
theorem dtZ2Z2Vertex_def (ξ μ ν : YoungDiagram) :
    dtZ2Z2Vertex ξ μ ν = orbifoldVertex z2z2Coloring ξ μ ν := by rfl
/-- Nonvanishing of `dtZ2Z2Vertex ξ μ ν`. -/
theorem dtZ2Z2Vertex_ne_zero (ξ μ ν : YoungDiagram) : dtZ2Z2Vertex ξ μ ν ≠ 0 :=
  orbifoldVertex_ne_zero z2z2Coloring ξ μ ν
/-- Order-$3$ automorphism $(u, v) \mapsto (u + v, u)$ of $\mathbb{Z}_2 \times \mathbb{Z}_2$
fixing $(0, 0)$ and cycling $(1, 0) \mapsto (1, 1) \mapsto (0, 1) \mapsto (1, 0)$. -/
def z2z2CycleEquiv : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun g := (g.1 + g.2, g.1)
  invFun g := (g.2, g.1 + g.2)
  left_inv g := by
    have h2 : (2 : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 2).mpr dvd_rfl
    ext; · rfl
    dsimp only; linear_combination h2 * g.1
  right_inv g := by
    have h2 : (2 : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 2).mpr dvd_rfl
    ext; · dsimp only; linear_combination h2 * g.2
    rfl
  map_add' _ _ := by ext <;> simp; ring
theorem z2z2CycleEquiv_comp_z2z2Coloring (y : ℕ × ℕ × ℕ) :
    z2z2CycleEquiv (z2z2Coloring y) = z2z2Coloring (y.2.1, y.2.2, y.1) := by
  have h2 : (2 : ZMod 2) = 0 := (CharP.cast_eq_zero_iff (ZMod 2) 2 2).mpr dvd_rfl
  ext
  · change ((y.1 : ZMod 2) + (y.2.2 : ZMod 2)) + ((y.2.1 : ZMod 2) + (y.2.2 : ZMod 2)) =
      (y.2.1 : ZMod 2) + (y.1 : ZMod 2)
    linear_combination h2 * (y.2.2 : ZMod 2)
  · change (y.1 : ZMod 2) + (y.2.2 : ZMod 2) = (y.2.2 : ZMod 2) + (y.1 : ZMod 2); ring
/-- **Cyclic $C_3$-symmetry of `dtZ2Z2Vertex`** under $(\nu, \xi, \mu) \mapsto (\xi, \mu, \nu)$ and
`z2z2CycleEquiv`. -/
theorem renameFormalSeriesFieldEquiv_dtZ2Z2Vertex_cycle (ξ μ ν : YoungDiagram) :
    renameFormalSeriesFieldEquiv z2z2CycleEquiv.toEquiv (dtZ2Z2Vertex ν ξ μ) =
      dtZ2Z2Vertex ξ μ ν := by
  rw [dtZ2Z2Vertex_def, dtZ2Z2Vertex_def, renameFormalSeriesFieldEquiv_orbifoldVertex]
  rw [show (z2z2CycleEquiv.toEquiv ∘ z2z2Coloring) = fun y ↦ z2z2Coloring (y.2.1, y.2.2, y.1) from
    funext z2z2CycleEquiv_comp_z2z2Coloring, orbifoldVertex_cycle]

end AlgebraicGeometry
