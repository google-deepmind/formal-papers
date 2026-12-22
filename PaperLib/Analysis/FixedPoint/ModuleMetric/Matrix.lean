module

public import PaperLib.Analysis.FixedPoint.ModuleMetric.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Topology.Instances.Matrix

/-!
# Entrywise Matrix Order, Operator-Norm Topology, Coordinate Cone, and Spectral Criterion

This module specializes the ordered-module cone and $R$-metric framework from
`PaperLib.Analysis.FixedPoint.ModuleMetric.Defs` to real square matrices `Matrix n n ℝ` acting on
`n → ℝ`.

## Main definitions

* `PaperLib.Matrix.entrywisePartialOrder`: entrywise partial order on `Matrix m n α`, scoped to
  `PaperLib.MatrixEntrywiseOrder` to avoid colliding with the Loewner partial order in
  `MatrixOrder`.
* `PaperLib.ModuleMetric.nonnegConePi`: the standard nonnegative orthant cone
  `{x : n → ℝ | ∀ i, 0 ≤ x i}` in `n → ℝ`.
* `PaperLib.ModuleMetric.matrixRMetricDist`: the vector-valued $R$-metric distance
  `d_A(x, y) = A *ᵥ (fun j ↦ |x j - y j|)` on `n → ℝ` induced by a matrix `A : Matrix n n ℝ`.

## Main results

* `PaperLib.Matrix.entrywiseIsOrderedRing`, `PaperLib.Matrix.entrywise_le_iff`,
  `PaperLib.Matrix.entrywise_lt_iff`: ordered-ring structure and entrywise order characterizations
  under `PaperLib.MatrixEntrywiseOrder`.
* `PaperLib.Matrix.linftyOpTopologicalSpace_eq_pi`, `PaperLib.Matrix.linftyOp_isTopologicalRing`,
  `PaperLib.Matrix.continuousSMul_linftyOp_pi`: identification of the `Matrix.Norms.Operator`
  topology with the entrywise product topology on `Matrix m n ℝ`, yielding topological-ring and
  jointly continuous action instances.
* `PaperLib.ModuleMetric.isModuleCone_nonnegConePi`, `PaperLib.ModuleMetric.interior_nonnegConePi`,
  `PaperLib.ModuleMetric.coneLL_nonnegConePi_iff`, `PaperLib.ModuleMetric.coneLE_nonnegConePi_iff`,
  `PaperLib.ModuleMetric.nonempty_interior_nonnegConePi`,
  `PaperLib.ModuleMetric.exists_posUnitSeq_matrix`: ordered-module cone, interior, order, and
  positive-unit sequence properties for the coordinate cone over real square matrices.
* `PaperLib.ModuleMetric.isRMetric_matrixRMetricDist`,
  `PaperLib.ModuleMetric.isRMetric_matrixRMetricDist_of_pos`,
  `PaperLib.ModuleMetric.isCompleteRMetric_matrixRMetricDist`,
  `PaperLib.ModuleMetric.isCompleteRMetric_matrixRMetricDist_of_pos`: $R$-metric and completeness
  theorems for nonnegative matrices with a strictly positive entry in every column.
* `PaperLib.ModuleMetric.isGeomSeriesRingElem_of_spectralRadius_lt_one`,
  `PaperLib.ModuleMetric.isGeomSeriesRingElem_of_spectralRadius_lt_one_linftyOp`,
  `PaperLib.ModuleMetric.isGeomSeriesRingElem_half_one_fin_two`,
  `PaperLib.ModuleMetric.not_isGeomSeriesRingElem_one_fin_two`,
  `PaperLib.ModuleMetric.not_isGeomSeriesRingElem_neg_half_one_fin_two`: spectral-radius criterion
  for geometric-series ring elements and `Fin 2` non-vacuity and sharpness witnesses.

## References

* Long-Guang Huang and Xian Zhang, *Cone metric spaces and fixed point theorems of contractive
  mappings*, J. Math. Anal. Appl. **332** (2006), 1468–1476, `doi:10.1016/j.jmaa.2005.03.087`.
* Hao Liu and Shaoyuan Xu, *Cone metric spaces with Banach algebras and fixed point theorems of
  generalized Lipschitz mappings*, Fixed Point Theory Appl. **2013**, 320,
  `doi:10.1186/1687-1812-2013-320`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, `doi:10.1017/cbo9781139020411`.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics in Applied Mathematics **9**, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* Ion Olaru, *Some common fixed points results on metric spaces over topological modules*,
  arXiv:1111.4537 (2011) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.Matrix

/-! ### 1. Scoped entrywise matrix partial order -/

section EntrywiseOrder

/-- Entrywise partial order on `Matrix m n α` (`A ≤ B ↔ ∀ i j, A i j ≤ B i j`).
Scoped to `PaperLib.MatrixEntrywiseOrder` to avoid colliding with the Loewner partial order in
`MatrixOrder`. -/
@[expose, instance_reducible]
def entrywisePartialOrder {m n α : Type*} [PartialOrder α] : PartialOrder (_root_.Matrix m n α) :=
  fast_instance% Pi.partialOrder

scoped[PaperLib.MatrixEntrywiseOrder] attribute [instance] PaperLib.Matrix.entrywisePartialOrder

section ScopedEntrywise

open scoped PaperLib.MatrixEntrywiseOrder

/-- Under the entrywise partial order, square matrices over an ordered ring form an ordered ring.
Scoped to `PaperLib.MatrixEntrywiseOrder`. -/
theorem entrywiseIsOrderedRing {n α : Type*} [Fintype n] [DecidableEq n] [Ring α]
    [PartialOrder α] [IsOrderedRing α] : IsOrderedRing (_root_.Matrix n n α) where
  add_le_add_left _ _ h c i j := add_le_add_left (h i j) (c i j)
  zero_le_one i j := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  mul_le_mul_of_nonneg_left A hA B C hBC i j := by
    simp only [_root_.Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hBC k j) (hA i k)
  mul_le_mul_of_nonneg_right A hA B C hBC i j := by
    simp only [_root_.Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hBC i k) (hA k j)

scoped[PaperLib.MatrixEntrywiseOrder] attribute [instance] PaperLib.Matrix.entrywiseIsOrderedRing

/-- Entrywise characterization of `≤` under `PaperLib.MatrixEntrywiseOrder`. -/
theorem entrywise_le_iff {m n α : Type*} [PartialOrder α] {A B : _root_.Matrix m n α} :
    A ≤ B ↔ ∀ i j, A i j ≤ B i j :=
  Iff.rfl

/-- Entrywise characterization of `<` under `PaperLib.MatrixEntrywiseOrder`. -/
theorem entrywise_lt_iff {m n α : Type*} [PartialOrder α] {A B : _root_.Matrix m n α} :
    A < B ↔ (∀ i j, A i j ≤ B i j) ∧ ∃ i j, A i j < B i j := by
  rw [lt_iff_le_not_ge, entrywise_le_iff, entrywise_le_iff]
  constructor
  · rintro ⟨hle, hn⟩
    push Not at hn
    obtain ⟨i, j, hij⟩ := hn
    exact ⟨hle, i, j, (hle i j).lt_of_not_ge hij⟩
  · rintro ⟨hle, i, j, hij⟩
    exact ⟨hle, fun hba ↦ hij.not_ge (hba i j)⟩

end ScopedEntrywise

end EntrywiseOrder

/-! ### 2. Matrix `ℓ^∞` operator-norm topology and product topology -/

section LinftyOpTopology

/-- The topology induced by `Matrix.linftyOpNormedAddCommGroup` agrees with the entrywise
product topology on `Matrix m n ℝ`. -/
theorem linftyOpTopologicalSpace_eq_pi (m n : Type*) [Fintype m] [Fintype n] :
    (_root_.Matrix.linftyOpNormedAddCommGroup (m := m) (n := n)
        (α := ℝ)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (_root_.Matrix m n ℝ)) :=
  rfl

section LinftyOpScoped

open scoped _root_.Matrix.Norms.Operator

attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

/-- Under the `Matrix.Norms.Operator` norm `‖A‖ = sup_i ∑_j |A i j|`, real square matrices form
a topological ring. -/
theorem linftyOp_isTopologicalRing (n : Type*) [Fintype n] :
    IsTopologicalRing (_root_.Matrix n n ℝ) := by
  rw [_root_.Matrix.linftyOpTopologicalSpace_eq n n ℝ]
  exact inferInstance

/-- Under the `Matrix.Norms.Operator` topology, `Matrix n n ℝ` acts jointly continuously on
`n → ℝ` via `Matrix.mulVec`. -/
theorem continuousSMul_linftyOp_pi (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousSMul (_root_.Matrix n n ℝ) (n → ℝ) := by
  rw [_root_.Matrix.linftyOpTopologicalSpace_eq n n ℝ]
  exact inferInstance

end LinftyOpScoped

end LinftyOpTopology

end PaperLib.Matrix

namespace PaperLib.ModuleMetric

/-! ### 3. Coordinate cone `nonnegConePi` and positive-matrix `R`-metric -/

section CoordinateCone

open scoped PaperLib.MatrixEntrywiseOrder

/-- The standard nonnegative orthant cone `{x : n → ℝ | ∀ i, 0 ≤ x i}` in `n → ℝ`. -/
@[expose]
def nonnegConePi (n : Type*) : Set (n → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional expansion of `PaperLib.ModuleMetric.nonnegConePi`. -/
theorem nonnegConePi_def (n : Type*) :
    nonnegConePi n = {x : n → ℝ | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization of `PaperLib.ModuleMetric.nonnegConePi`. -/
@[grind =]
theorem mem_nonnegConePi_iff {n : Type*} {x : n → ℝ} :
    x ∈ nonnegConePi n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

private lemma nonnegConePi_eq_pi (n : Type*) :
    nonnegConePi n = Set.pi Set.univ fun _ : n ↦ Set.Ici (0 : ℝ) := by
  ext x
  simp only [mem_nonnegConePi_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]

/-- For nonempty finite `n`, the nonnegative orthant `nonnegConePi n` is an ordered-module cone
in `n → ℝ` over `Matrix n n ℝ` with the entrywise order. -/
theorem isModuleCone_nonnegConePi {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsModuleCone (_root_.Matrix n n ℝ) (nonnegConePi n) := by
  rw [isModuleCone_iff]
  refine ⟨?_, ⟨0, fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
  · rw [nonnegConePi_eq_pi]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Ici
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hmem : (fun _ : n ↦ (1 : ℝ)) ∈ ({(0 : n → ℝ)} : Set (n → ℝ)) :=
      h ▸ (mem_nonnegConePi_iff.mpr fun _ ↦ zero_le_one)
    have h10 : (1 : ℝ) = 0 := congr_fun (Set.mem_singleton_iff.mp hmem) i₀
    exact one_ne_zero h10
  · intro A B hA hB x hx y hy
    rw [mem_nonnegConePi_iff] at hx hy ⊢
    rw [PaperLib.Matrix.entrywise_le_iff] at hA hB
    intro i
    simp only [Pi.add_apply, _root_.Matrix.smul_eq_mulVec, _root_.Matrix.mulVec, dotProduct]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hy j))
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_neg, mem_nonnegConePi_iff, Pi.neg_apply,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hnx⟩
      ext i
      exact le_antisymm (neg_nonneg.mp (hnx i)) (hx i)
    · rintro rfl
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- For finite `n`, the topological interior of `nonnegConePi n` is the strictly positive
orthant `{x : n → ℝ | ∀ i, 0 < x i}`. -/
theorem interior_nonnegConePi {n : Type*} [Finite n] :
    interior (nonnegConePi n) = {x : n → ℝ | ∀ i, 0 < x i} := by
  rw [nonnegConePi_eq_pi, interior_pi_set Set.finite_univ]
  ext x
  simp

/-- Membership characterization of the topological interior of `nonnegConePi n`. -/
theorem mem_interior_nonnegConePi_iff {n : Type*} [Finite n] {x : n → ℝ} :
    x ∈ interior (nonnegConePi n) ↔ ∀ i, 0 < x i := by
  rw [interior_nonnegConePi]
  rfl

/-- Characterization of `coneLL (nonnegConePi n) x y` for finite `n` as strict coordinatewise
inequality `∀ i, x i < y i`. -/
theorem coneLL_nonnegConePi_iff {n : Type*} [Finite n] {x y : n → ℝ} :
    coneLL (nonnegConePi n) x y ↔ ∀ i, x i < y i := by
  rw [coneLL_iff, mem_interior_nonnegConePi_iff]
  simp [sub_pos]

/-- Characterization of `coneLE (nonnegConePi n) x y` as coordinatewise inequality
`∀ i, x i ≤ y i`. -/
theorem coneLE_nonnegConePi_iff {n : Type*} {x y : n → ℝ} :
    coneLE (nonnegConePi n) x y ↔ ∀ i, x i ≤ y i := by
  rw [coneLE_iff, mem_nonnegConePi_iff]
  simp [sub_nonneg]

/-- For finite `n`, the interior of `nonnegConePi n` is nonempty. -/
theorem nonempty_interior_nonnegConePi {n : Type*} [Finite n] :
    (interior (nonnegConePi n)).Nonempty := by
  rw [interior_nonnegConePi]
  exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- For nonempty finite `n`, the sequence `α k = ((k + 1 : ℝ)⁻¹) • 1` consists of strictly
entrywise positive invertible matrices converging to `0`. -/
theorem exists_posUnitSeq_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ∃ α : ℕ → _root_.Matrix n n ℝ,
      (∀ k, IsUnit (α k) ∧ 0 < α k) ∧ Filter.Tendsto α Filter.atTop (nhds 0) := by
  refine ⟨fun k ↦ ((k + 1 : ℝ)⁻¹) • (1 : _root_.Matrix n n ℝ), fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · refine ⟨⟨((k + 1 : ℝ)⁻¹) • (1 : _root_.Matrix n n ℝ),
      (k + 1 : ℝ) • (1 : _root_.Matrix n n ℝ), ?_, ?_⟩, rfl⟩
    · have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [smul_smul, hk]
    · have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [smul_smul, hk]
  · rw [PaperLib.Matrix.entrywise_lt_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [_root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one]
        positivity
      · simp [hij]
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      refine ⟨i₀, i₀, ?_⟩
      simp only [_root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq, smul_eq_mul, mul_one]
      positivity
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using hlim.smul_const (1 : _root_.Matrix n n ℝ)

end CoordinateCone

section PositiveMatrixRMetric

open scoped _root_.Matrix

/-- The vector-valued `R`-metric distance `d_A(x, y) = A *ᵥ (fun j ↦ |x j - y j|)` on `n → ℝ`
induced by a matrix `A : Matrix n n ℝ`. -/
@[expose]
def matrixRMetricDist {n : Type*} [Fintype n] (A : _root_.Matrix n n ℝ) (x y : n → ℝ) : n → ℝ :=
  A *ᵥ (fun j ↦ |x j - y j|)

/-- Definitional expansion of `PaperLib.ModuleMetric.matrixRMetricDist`. -/
theorem matrixRMetricDist_def {n : Type*} [Fintype n] (A : _root_.Matrix n n ℝ) (x y : n → ℝ) :
    matrixRMetricDist A x y = A *ᵥ (fun j ↦ |x j - y j|) :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.ModuleMetric.matrixRMetricDist`. -/
@[simp, grind =]
theorem matrixRMetricDist_apply {n : Type*} [Fintype n] (A : _root_.Matrix n n ℝ)
    (x y : n → ℝ) (i : n) :
    matrixRMetricDist A x y i = ∑ j : n, A i j * |x j - y j| := by
  simp [matrixRMetricDist_def, _root_.Matrix.mulVec, dotProduct]

/-- If `A : Matrix n n ℝ` has nonnegative entries and every column has at least one strictly
positive entry, then `matrixRMetricDist A` is an `R`-metric with respect to `nonnegConePi n`. -/
theorem isRMetric_matrixRMetricDist {n : Type*} [Fintype n] {A : _root_.Matrix n n ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hApos : ∀ j, ∃ i, 0 < A i j) :
    IsRMetric (nonnegConePi n) (matrixRMetricDist A) := by
  rw [isRMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [coneLE_nonnegConePi_iff]
    intro i
    simp only [Pi.zero_apply, matrixRMetricDist_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA0 i j) (abs_nonneg _)
  · constructor
    · intro h
      ext j
      obtain ⟨i, hi⟩ := hApos j
      have hsum : ∑ k : n, A i k * |x k - y k| = 0 := by
        simpa [matrixRMetricDist_apply] using congr_fun h i
      have hterm : A i j * |x j - y j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hA0 i k) (abs_nonneg _)).mp
          hsum j (Finset.mem_univ j)
      have habs : |x j - y j| = 0 := (mul_eq_zero.mp hterm).resolve_left hi.ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · rintro rfl
      ext i
      simp
  · ext i
    simp [abs_sub_comm]
  · rw [coneLE_nonnegConePi_iff]
    intro i
    simp only [Pi.add_apply, matrixRMetricDist_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (x j) (y j) (z j)) (hA0 i j)

/-- Specialization of `isRMetric_matrixRMetricDist` when `[Nonempty n]` and every entry of `A`
is strictly positive. -/
theorem isRMetric_matrixRMetricDist_of_pos {n : Type*} [Fintype n] [Nonempty n]
    {A : _root_.Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    IsRMetric (nonnegConePi n) (matrixRMetricDist A) :=
  isRMetric_matrixRMetricDist (fun i j ↦ (hA i j).le) fun j ↦
    let ⟨i⟩ := ‹Nonempty n›
    ⟨i, hA i j⟩

/-- If `A : Matrix n n ℝ` has nonnegative entries and every column has at least one strictly
positive entry, then `(n → ℝ, matrixRMetricDist A)` is a complete `R`-metric space with respect to
`nonnegConePi n`. -/
theorem isCompleteRMetric_matrixRMetricDist {n : Type*} [Fintype n] {A : _root_.Matrix n n ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hApos : ∀ j, ∃ i, 0 < A i j) :
    IsCompleteRMetric (nonnegConePi n) (matrixRMetricDist A) := by
  rw [isCompleteRMetric_iff]
  intro x hx
  have hcauchy : ∀ j : n, CauchySeq (fun k ↦ x k j) := by
    intro j
    obtain ⟨i, hi⟩ := hApos j
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let c : n → ℝ := fun _ ↦ A i j * ε
    have hc : c ∈ interior (nonnegConePi n) := by
      rw [interior_nonnegConePi]
      intro _
      exact mul_pos hi hε
    obtain ⟨N, hN⟩ := hx.coneLL hc
    refine ⟨N + 1, fun m hm n' hn' ↦ ?_⟩
    have hll := (coneLL_nonnegConePi_iff.mp (hN m n' (Nat.lt_of_succ_le hm)
      (Nat.lt_of_succ_le hn'))) i
    rw [matrixRMetricDist_apply] at hll
    have hle : A i j * |x m j - x n' j| ≤ ∑ k : n, A i k * |x m k - x n' k| :=
      Finset.single_le_sum (f := fun k ↦ A i k * |x m k - x n' k|)
        (fun k _ ↦ mul_nonneg (hA0 i k) (abs_nonneg _)) (Finset.mem_univ j)
    have hmul : A i j * |x m j - x n' j| < A i j * ε := hle.trans_lt hll
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hmul hi.le
  choose l hl using fun j ↦ cauchySeq_tendsto_of_complete (hcauchy j)
  refine ⟨l, tendstoCone_iff.mpr fun c hc ↦ ?_⟩
  rw [interior_nonnegConePi] at hc
  have hlim_coord : ∀ i : n,
      Filter.Tendsto (fun k ↦ matrixRMetricDist A (x k) l i) Filter.atTop (nhds 0) := by
    intro i
    have hsum_lim : Filter.Tendsto (fun k ↦ ∑ j : n, A i j * |x k j - l j|)
        Filter.atTop (nhds (∑ j : n, A i j * |l j - l j|)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        ((continuous_abs.tendsto _).comp ((hl j).sub tendsto_const_nhds)).const_mul (A i j)
    simpa [matrixRMetricDist_apply] using hsum_lim
  have hev : ∀ᶠ k in Filter.atTop, ∀ i : n, matrixRMetricDist A (x k) l i < c i :=
    Filter.eventually_all.mpr fun i ↦ (hlim_coord i).eventually (Iio_mem_nhds (hc i))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun k hk ↦ coneLL_nonnegConePi_iff.mpr fun i ↦ hN k hk.le i⟩

/-- Specialization of `isCompleteRMetric_matrixRMetricDist` when `[Nonempty n]` and every entry
of `A` is strictly positive. -/
theorem isCompleteRMetric_matrixRMetricDist_of_pos {n : Type*} [Fintype n] [Nonempty n]
    {A : _root_.Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    IsCompleteRMetric (nonnegConePi n) (matrixRMetricDist A) :=
  isCompleteRMetric_matrixRMetricDist (fun i j ↦ (hA i j).le) fun j ↦
    let ⟨i⟩ := ‹Nonempty n›
    ⟨i, hA i j⟩

end PositiveMatrixRMetric

/-! ### 4. Spectral-radius criterion for `IsGeomSeriesRingElem` and `Fin 2` witnesses -/

section SpectralCriterion

open scoped PaperLib.MatrixEntrywiseOrder

section OperatorNormed

open scoped _root_.Matrix.Norms.Operator

attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

private lemma summable_pow_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℝ} (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    Summable (fun k : ℕ ↦ A ^ k) := by
  let Aℂ : _root_.Matrix n n ℂ := A.map Complex.ofRealHom
  have hlt : spectralRadius ℂ Aℂ < 1 := hρ
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
  have hgr : gelfandRadius Aℂ < 1 := ENNReal.ofReal_lt_one.mp hlt
  have hgr0 : 0 ≤ gelfandRadius Aℂ := gelfandRadius_nonneg Aℂ
  let γ : ℝ := (gelfandRadius Aℂ + 1) / 2
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hγ_gt : gelfandRadius Aℂ < γ := by dsimp [γ]; linarith
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Aℂ hγ_gt
  have hbound : ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := fun k ↦ by
    have hmap : Aℂ ^ k = (A ^ k).map Complex.ofRealHom := by
      simpa [Aℂ] using (map_pow Complex.ofRealHom.mapMatrix A k).symm
    have hnorm : ‖Aℂ ^ k‖ = ‖A ^ k‖ := by
      rw [hmap]
      simp [_root_.Matrix.linfty_opNorm_def, Complex.nnNorm_real]
    exact hnorm ▸ hpow k
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_left C) hbound

/-- Under the `Matrix.Norms.Operator` topology on `Matrix n n ℝ`, any entrywise nonnegative matrix
with complex spectral radius `< 1` belongs to the geometric-series class `IsGeomSeriesRingElem`. -/
theorem isGeomSeriesRingElem_of_spectralRadius_lt_one_linftyOp {n : Type*} [Fintype n]
    [DecidableEq n] {A : _root_.Matrix n n ℝ} (hA0 : 0 ≤ A)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    IsGeomSeriesRingElem A := by
  rw [isGeomSeriesRingElem_iff]
  refine ⟨hA0, ∑' k : ℕ, A ^ k, ?_, fun S hS ↦ ?_⟩
  · have hsum := (summable_pow_of_spectralRadius_lt_one hρ).hasSum.tendsto_sum_nat
    exact hsum.comp (Filter.tendsto_add_atTop_nat 1)
  · have hsum := (summable_pow_of_spectralRadius_lt_one hρ).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hS hsum

private lemma spectralRadius_half_one_fin_two_lt_one :
    spectralRadius ℂ
        (((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom) < 1 := by
  have hle :
      spectralRadius ℂ
          (((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom) ≤
        ‖(((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom)‖₊ :=
    spectralRadius_le_eNorm ℂ _
  have hmap : (((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom) =
      _root_.Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hnorm :
      ‖(((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom)‖₊ =
        (1 / 2 : NNReal) := by
    rw [hmap, _root_.Matrix.linfty_opNNNorm_diagonal]
    simp [Pi.nnNorm_def, Finset.sup_const Finset.univ_nonempty]
  exact hle.trans_lt (by rw [hnorm]; norm_num)

end OperatorNormed

/-- Any entrywise nonnegative real square matrix with complex spectral radius strictly less than
`1` belongs to the geometric-series class `IsGeomSeriesRingElem` (with the standard product
topology on `Matrix n n ℝ`). -/
theorem isGeomSeriesRingElem_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℝ} (hA0 : 0 ≤ A)
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    IsGeomSeriesRingElem A := by
  have h := isGeomSeriesRingElem_of_spectralRadius_lt_one_linftyOp hA0 hρ
  rwa [_root_.Matrix.linftyOpTopologicalSpace_eq n n ℝ] at h

/-- Non-vacuity witness on `Fin 2`: `(1 / 2 : ℝ) • 1` satisfies `IsGeomSeriesRingElem`. -/
theorem isGeomSeriesRingElem_half_one_fin_two :
    IsGeomSeriesRingElem ((1 / 2 : ℝ) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine isGeomSeriesRingElem_of_spectralRadius_lt_one ?_ spectralRadius_half_one_fin_two_lt_one
  rw [PaperLib.Matrix.entrywise_le_iff]
  intro i j
  by_cases hij : i = j <;> simp [hij]

/-- Sharpness witness for `ρ(A) < 1`: `1 : Matrix (Fin 2) (Fin 2) ℝ` has `0 ≤ 1` and spectral
radius `1`, and does not satisfy `IsGeomSeriesRingElem`. -/
theorem not_isGeomSeriesRingElem_one_fin_two :
    ¬ IsGeomSeriesRingElem (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  obtain ⟨S, hS, -⟩ := h.existsUnique_tendsto
  have heval : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) ^ j) 0 0)
      Filter.atTop (nhds (S 0 0)) :=
    ((continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).continuousAt.tendsto).comp hS
  have heval' : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) Filter.atTop (nhds (S 0 0)) :=
    heval.congr fun n ↦ by simp
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, (n + 1 : ℝ) < S 0 0 + 1 :=
    heval'.eventually (Iio_mem_nhds (lt_add_one (S 0 0)))
  have hge : ∀ᶠ n : ℕ in Filter.atTop, S 0 0 + 1 ≤ (n + 1 : ℝ) :=
    (Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (S 0 0 + 1)
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  exact hn1.not_ge hn2

/-- Sharpness witness for `0 ≤ A`: `(-(1 / 2 : ℝ)) • 1` on `Fin 2` has spectral radius `< 1` yet
fails entrywise nonnegativity and hence `IsGeomSeriesRingElem`. -/
theorem not_isGeomSeriesRingElem_neg_half_one_fin_two :
    ¬ IsGeomSeriesRingElem ((-(1 / 2 : ℝ)) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have h0 := (PaperLib.Matrix.entrywise_le_iff.mp h.nonneg) 0 0
  simp only [_root_.Matrix.zero_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h0
  norm_num at h0

end SpectralCriterion

end PaperLib.ModuleMetric
