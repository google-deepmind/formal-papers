module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Compactness.Compact

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Barycentric Spanners and the Awerbuch–Kleinberg Algorithm

This module develops the theory of exact and `C`-approximate barycentric spanners on finite-rank
real coordinate spaces together with Loewner co-occurrence domination and the polynomial-time
two-stage local-search construction of Awerbuch and Kleinberg:

* **Barycentric spanner matrix and `C`-approximate spanners**: for an indexed family of vectors
  `b : ι → ι → ℝ`, `barycentricSpannerMatrix b` places `b j` in column `j`, and
  `IsApproxBarycentricSpanner C A b` requires every `b j ∈ A` and every `x ∈ A` to admit
  barycentric coordinates `a : ι → ℝ` with `∀ j, |a j| ≤ C` and
  `barycentricSpannerMatrix b *ᵥ a = x`. When `Submodule.span ℝ A = ⊤`, any approximate
  barycentric spanner spans `ι → ℝ` and has invertible spanner matrix (`isUnit_det`,
  `isUnit_matrix`).
* **Existence of exact (`1`-approximate) barycentric spanners**: on any compact spanning subset
  `A ⊆ (ι → ℝ)`, maximizing `|(barycentricSpannerMatrix b).det|` over `A ^ ι` yields a
  `1`-approximate barycentric spanner (`exists_one_approxBarycentricSpanner`).
* **Spanner co-occurrence Loewner domination and inverse quadratic bound**: for
  `spannerCoOccurrence b = (Fintype.card ι : ℝ)⁻¹ • (B * Bᵀ)`, every `x ∈ A` satisfies the
  outer-product Loewner bound `(C ^ 2 * d ^ 2) • spannerCoOccurrence b - x xᵀ ≥ 0`
  (`spannerCoOccurrence_sub_outer_posSemidef`), convex combinations over `A` satisfy the same
  domination (`spannerCoOccurrence_sub_sum_outer_posSemidef`), and for full-rank `A` the inverse
  quadratic form satisfies `x ⬝ᵥ ((spannerCoOccurrence b)⁻¹ *ᵥ x) ≤ C ^ 2 * d ^ 2`
  (`dotProduct_spannerCoOccurrence_inv_mulVec_le`).
* **Awerbuch–Kleinberg two-stage oracle algorithm**: given a `LinearMaxOracle d A` and `1 < C`,
  `awerbuchKleinbergSpanner oracle C` constructs an initial basis `stageOneBasis` in `2 * d`
  oracle calls with determinant within `(d : ℝ) ^ d` of every `A`-column matrix, then performs at
  most `⌊d * log d / log C⌋ + 1` local-search determinant-increasing swaps (`stageTwoRefine`),
  returning a `C`-approximate barycentric spanner in at most
  `2 * d * (⌊d * log d / log C⌋ + 2)` oracle calls
  (`awerbuchKleinbergSpanner_isApproxBarycentricSpanner`,
  `awerbuchKleinbergOracleCalls_le`, `awerbuchKleinbergSpanner_congr_queries`).

## References

* B. Awerbuch and R. D. Kleinberg, *Adaptive routing with end-to-end feedback: distributed
  learning and geometric approaches*, Proceedings of the 36th Annual ACM Symposium on Theory of
  Computing (STOC), 45–53, 2004.
* B. Awerbuch and R. D. Kleinberg, *Online linear optimization and adaptive routing*, Journal of
  Computer and System Sciences 74(1), 97–114, 2008.
* Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, Ioannis Panageas, *Efficient
  Swap Regret Minimization in Combinatorial Bandits*, arXiv:2602.02087 (2026) (source licensed
  under CC BY 4.0).

## Main declarations

* `Optimization.barycentricSpannerMatrix`, `Optimization.IsApproxBarycentricSpanner`,
  `Optimization.IsApproxBarycentricSpanner.mono`,
  `Optimization.IsApproxBarycentricSpanner.isUnit_det`,
  `Optimization.IsApproxBarycentricSpanner.isUnit_matrix`.
* `Optimization.exists_one_approxBarycentricSpanner`.
* `Optimization.spannerCoOccurrence`, `Optimization.spannerCoOccurrence_posSemidef`,
  `Optimization.spannerCoOccurrence_posDef`,
  `Optimization.spannerCoOccurrence_sub_outer_posSemidef`,
  `Optimization.outer_dotProduct_le_spannerCoOccurrence`,
  `Optimization.spannerCoOccurrence_sub_sum_outer_posSemidef`,
  `Optimization.sum_outer_dotProduct_le_spannerCoOccurrence`,
  `Optimization.dotProduct_spannerCoOccurrence_inv_mulVec_le`.
* `Optimization.LinearMaxOracle`, `Optimization.LinearMaxOracle.nonempty_of_isCompact`,
  `Optimization.hypercubeLinearMaxOracle`, `Optimization.stageOneBasis`,
  `Optimization.stageTwoRefine`, `Optimization.awerbuchKleinbergFuel`,
  `Optimization.awerbuchKleinbergSpanner`, `Optimization.awerbuchKleinbergQueries`,
  `Optimization.awerbuchKleinbergOracleCalls`,
  `Optimization.awerbuchKleinbergSpanner_isApproxBarycentricSpanner`,
  `Optimization.awerbuchKleinbergOracleCalls_le`,
  `Optimization.awerbuchKleinbergSpanner_congr_queries`.
-/

public section

open scoped BigOperators Matrix

namespace Optimization

/-! ### Spanner matrix and `C`-approximate barycentric spanners -/

section SpannerDefs

/-- The matrix whose `j`-th column is the spanner vector `b j : ι → ℝ`, so that
`barycentricSpannerMatrix b *ᵥ a = ∑ j, a j • b j`. -/
def barycentricSpannerMatrix {ι : Type*} (b : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ b j i

theorem barycentricSpannerMatrix_def {ι : Type*} (b : ι → ι → ℝ) :
    barycentricSpannerMatrix b = Matrix.of fun i j ↦ b j i := by
  rfl

@[simp, grind =]
theorem barycentricSpannerMatrix_apply {ι : Type*} (b : ι → ι → ℝ) (i j : ι) :
    barycentricSpannerMatrix b i j = b j i := by
  rfl

@[simp]
theorem barycentricSpannerMatrix_mulVec {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) (a : ι → ℝ) :
    barycentricSpannerMatrix b *ᵥ a = ∑ j, a j • b j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

@[simp]
theorem barycentricSpannerMatrix_update {ι : Type*} [DecidableEq ι] (b : ι → ι → ℝ) (j : ι)
    (x : ι → ℝ) :
    barycentricSpannerMatrix (Function.update b j x) =
      (barycentricSpannerMatrix b).updateCol j x := by
  ext i k
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

/-- An indexed family `b : ι → ι → ℝ` is a `C`-approximate barycentric spanner of `A ⊆ (ι → ℝ)`
if every `b j` lies in `A` and every `x ∈ A` is a linear combination `∑ j, a j • b j` with
coefficients bounded in absolute value by `C`. -/
def IsApproxBarycentricSpanner {ι : Type*} [Fintype ι] (C : ℝ) (A : Set (ι → ℝ))
    (b : ι → ι → ℝ) : Prop :=
  (∀ j : ι, b j ∈ A) ∧
    ∀ x ∈ A, ∃ a : ι → ℝ, (∀ j : ι, |a j| ≤ C) ∧ barycentricSpannerMatrix b *ᵥ a = x

theorem isApproxBarycentricSpanner_def {ι : Type*} [Fintype ι] (C : ℝ) (A : Set (ι → ℝ))
    (b : ι → ι → ℝ) :
    IsApproxBarycentricSpanner C A b =
      ((∀ j : ι, b j ∈ A) ∧
        ∀ x ∈ A, ∃ a : ι → ℝ, (∀ j : ι, |a j| ≤ C) ∧ barycentricSpannerMatrix b *ᵥ a = x) := by
  rfl

@[simp, grind =]
theorem isApproxBarycentricSpanner_iff {ι : Type*} [Fintype ι] {C : ℝ} {A : Set (ι → ℝ)}
    {b : ι → ι → ℝ} :
    IsApproxBarycentricSpanner C A b ↔
      (∀ j : ι, b j ∈ A) ∧
        ∀ x ∈ A, ∃ a : ι → ℝ, (∀ j : ι, |a j| ≤ C) ∧ barycentricSpannerMatrix b *ᵥ a = x := by
  rfl

/-- Monotonicity of the approximation parameter `C` for approximate barycentric spanners. -/
theorem IsApproxBarycentricSpanner.mono {ι : Type*} [Fintype ι] {C C' : ℝ} {A : Set (ι → ℝ)}
    {b : ι → ι → ℝ} (hCC' : C ≤ C') (hb : IsApproxBarycentricSpanner C A b) :
    IsApproxBarycentricSpanner C' A b := by
  refine ⟨hb.1, fun x hx ↦ ?_⟩
  rcases hb.2 x hx with ⟨a, ha, hax⟩
  exact ⟨a, fun j ↦ (ha j).trans hCC', hax⟩

/-- When `A` spans `ι → ℝ`, the vectors of any approximate barycentric spanner of `A` span
`ι → ℝ`. -/
theorem IsApproxBarycentricSpanner.span_range_eq_top {ι : Type*} [Fintype ι] {C : ℝ}
    {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    (hspan : Submodule.span ℝ A = ⊤) :
    Submodule.span ℝ (Set.range b) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  intro x hx
  rcases hb.2 x hx with ⟨a, _, rfl⟩
  rw [barycentricSpannerMatrix_mulVec]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨j, rfl⟩)

/-- When `A` spans `ι → ℝ`, the spanner matrix of any approximate barycentric spanner of `A` has
nonzero (unit) determinant. -/
theorem IsApproxBarycentricSpanner.isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ}
    {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    (hspan : Submodule.span ℝ A = ⊤) :
    IsUnit (barycentricSpannerMatrix b).det := by
  let B := barycentricSpannerMatrix b
  have hsurj : ∀ y : ι → ℝ, ∃ a : ι → ℝ, B *ᵥ a = y := by
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range b) := by
      rw [hb.span_range_eq_top hspan]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [B]
    · exact ⟨0, by simp⟩
    · rintro u v _ _ ⟨au, rfl⟩ ⟨av, rfl⟩
      exact ⟨au + av, Matrix.mulVec_add B au av⟩
    · rintro r u _ ⟨au, rfl⟩
      exact ⟨r • au, Matrix.mulVec_smul B r au⟩
  let R : Matrix ι ι ℝ := Matrix.of fun j k ↦ Classical.choose (hsurj (Pi.single k 1)) j
  have hBR : B * R = 1 := by
    ext i k
    have hk := congr_fun (Classical.choose_spec (hsurj (Pi.single k 1))) i
    simpa [R, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hk
  have hdet : B.det * R.det = 1 := by
    rw [← Matrix.det_mul, hBR, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨R.det, hdet⟩

/-- When `A` spans `ι → ℝ`, the spanner matrix of any approximate barycentric spanner of `A` is
invertible in `Matrix ι ι ℝ`. -/
theorem IsApproxBarycentricSpanner.isUnit_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ}
    {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    (hspan : Submodule.span ℝ A = ⊤) :
    IsUnit (barycentricSpannerMatrix b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (hb.isUnit_det hspan)

end SpannerDefs

/-! ### Existence of exact (`1`-approximate) barycentric spanners -/

section ExactExistence

private lemma det_barycentricSpannerMatrix_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ι → ℝ) (j : ι) (a : ι → ℝ) :
    (barycentricSpannerMatrix
      (Function.update b j (barycentricSpannerMatrix b *ᵥ a))).det =
      a j * (barycentricSpannerMatrix b).det := by
  rw [barycentricSpannerMatrix_update]
  have hcol : barycentricSpannerMatrix b *ᵥ a =
      fun k ↦ ∑ i, a i • barycentricSpannerMatrix b k i := by
    ext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hcol, Matrix.det_updateCol_sum, smul_eq_mul]

private lemma exists_mem_det_ne_zero_of_span_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Set (ι → ℝ)} (hspan : Submodule.span ℝ A = ⊤) :
    ∃ b₀ : ι → ι → ℝ, (∀ j, b₀ j ∈ A) ∧ (barycentricSpannerMatrix b₀).det ≠ 0 := by
  obtain ⟨s, hsA, hspans, hli⟩ := exists_linearIndependent ℝ A
  rw [hspan] at hspans
  have hrange : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → (ι → ℝ))) := by
    simpa [Subtype.range_coe_subtype] using hspans.ge
  let bas : Module.Basis s ℝ (ι → ℝ) := Module.Basis.mk hli hrange
  let e : ι ≃ s := (Pi.basisFun ℝ ι).indexEquiv bas
  let b₀ : ι → ι → ℝ := fun j ↦ (e j : ι → ℝ)
  refine ⟨b₀, fun j ↦ hsA (e j).property, ?_⟩
  have hspan₀ : Submodule.span ℝ (Set.range b₀) = ⊤ := by
    have hset : Set.range b₀ = s := by
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e y).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [b₀]⟩⟩
    rw [hset]
    exact hspans
  have hsp₀ : IsApproxBarycentricSpanner 1 (Set.range b₀) b₀ := by
    refine ⟨fun j ↦ ⟨j, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun k ↦ ?_, ?_⟩
    · by_cases hkj : k = j <;> simp [hkj]
    · ext i
      simp
  exact (hsp₀.isUnit_det hspan₀).ne_zero

/-- Every compact subset `A ⊆ (ι → ℝ)` whose linear span is the whole space admits an exact
(`1`-approximate) barycentric spanner. -/
theorem exists_one_approxBarycentricSpanner {ι : Type*} [Fintype ι] {A : Set (ι → ℝ)}
    (hcomp : IsCompact A) (hspan : Submodule.span ℝ A = ⊤) :
    ∃ b : ι → ι → ℝ, IsApproxBarycentricSpanner 1 A b := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨isEmptyElim, fun j ↦ isEmptyElim j, fun x _ ↦ ⟨isEmptyElim, fun j ↦ isEmptyElim j, ?_⟩⟩
    ext i
    exact isEmptyElim i
  · obtain ⟨b₀, hb₀A, hb₀det⟩ := exists_mem_det_ne_zero_of_span_eq_top hspan
    let S : Set (ι → ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ A
    have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ hcomp
    have hS_ne : S.Nonempty := ⟨b₀, fun j _ ↦ hb₀A j⟩
    let f : (ι → ι → ℝ) → ℝ := fun b ↦ |(barycentricSpannerMatrix b).det|
    have hf_cont : Continuous f := by
      refine Continuous.abs (Continuous.matrix_det ?_)
      exact continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)
    obtain ⟨b, hbS, hbmax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
    have hbA : ∀ j, b j ∈ A := fun j ↦ hbS j trivial
    have hb_pos : 0 < |(barycentricSpannerMatrix b).det| :=
      lt_of_lt_of_le (abs_pos.mpr hb₀det) (hbmax (fun j _ ↦ hb₀A j))
    have hb_unit : IsUnit (barycentricSpannerMatrix b).det :=
      isUnit_iff_ne_zero.mpr (abs_pos.mp hb_pos)
    refine ⟨b, hbA, fun x hx ↦ ?_⟩
    let B := barycentricSpannerMatrix b
    let a : ι → ℝ := B⁻¹ *ᵥ x
    have hBa : B *ᵥ a = x := by
      simp [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hb_unit]
    refine ⟨a, fun j ↦ ?_, hBa⟩
    have hupd_mem : Function.update b j x ∈ S := by
      intro k _
      by_cases hkj : k = j
      · subst hkj; simpa using hx
      · simpa [hkj] using hbA k
    have hle : |(barycentricSpannerMatrix (Function.update b j x)).det| ≤ |B.det| :=
      hbmax hupd_mem
    have hdet_upd : (barycentricSpannerMatrix (Function.update b j x)).det = a j * B.det := by
      rw [← hBa]
      exact det_barycentricSpannerMatrix_update_eq b j a
    have hmul : |a j| * |B.det| ≤ 1 * |B.det| := by
      rw [hdet_upd, abs_mul] at hle
      linarith
    exact le_of_mul_le_mul_right hmul hb_pos

end ExactExistence

/-! ### Spanner co-occurrence Loewner domination and inverse quadratic bound -/

section CoOccurrence

/-- Normalized outer-product co-occurrence matrix
`(Fintype.card ι : ℝ)⁻¹ • (B * Bᵀ) = (1 / |ι|) ∑ j, b_j b_jᵀ` associated with `b : ι → ι → ℝ`. -/
noncomputable def spannerCoOccurrence {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • (barycentricSpannerMatrix b * (barycentricSpannerMatrix b)ᵀ)

theorem spannerCoOccurrence_def {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    spannerCoOccurrence b =
      (Fintype.card ι : ℝ)⁻¹ • (barycentricSpannerMatrix b * (barycentricSpannerMatrix b)ᵀ) := by
  rfl

@[simp, grind =]
theorem spannerCoOccurrence_apply {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) (i k : ι) :
    spannerCoOccurrence b i k = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, b j i * b j k := by
  simp [spannerCoOccurrence, Matrix.mul_apply]

/-- Sum-of-outer-products representation of `spannerCoOccurrence b`. -/
theorem spannerCoOccurrence_eq_sum_outer {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    spannerCoOccurrence b =
      (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, Matrix.of (fun i k ↦ b j i * b j k) := by
  ext i k
  simp [spannerCoOccurrence_apply, Matrix.sum_apply]

/-- `spannerCoOccurrence b` is symmetric (Hermitian over `ℝ`). -/
theorem spannerCoOccurrence_isHermitian {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    (spannerCoOccurrence b).IsHermitian := by
  ext i k
  simp [spannerCoOccurrence_apply, mul_comm]

/-- `spannerCoOccurrence b` is always positive semidefinite. -/
theorem spannerCoOccurrence_posSemidef {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) :
    (spannerCoOccurrence b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨spannerCoOccurrence_isHermitian b, fun u ↦ ?_⟩
  let B := barycentricSpannerMatrix b
  rw [star_trivial, spannerCoOccurrence_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad : dotProduct u ((B * Bᵀ) *ᵥ u) = ∑ j : ι, (Bᵀ *ᵥ u) j ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  rw [hquad]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- When `[Nonempty ι]` and `(barycentricSpannerMatrix b).det` is a unit, `spannerCoOccurrence b`
is strictly positive definite. -/
theorem spannerCoOccurrence_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {b : ι → ι → ℝ} (hdet : IsUnit (barycentricSpannerMatrix b).det) :
    (spannerCoOccurrence b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨spannerCoOccurrence_isHermitian b, fun u hu ↦ ?_⟩
  let B := barycentricSpannerMatrix b
  rw [star_trivial, spannerCoOccurrence_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad : dotProduct u ((B * Bᵀ) *ᵥ u) = dotProduct (Bᵀ *ᵥ u) (Bᵀ *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  have hBT_unit : IsUnit Bᵀ.det := by simpa [Matrix.det_transpose] using hdet
  have hne : Bᵀ *ᵥ u ≠ 0 := by
    intro hzero
    apply hu
    calc
      u = (Bᵀ⁻¹ * Bᵀ) *ᵥ u := by simp [Matrix.nonsing_inv_mul Bᵀ hBT_unit]
      _ = Bᵀ⁻¹ *ᵥ (Bᵀ *ᵥ u) := (Matrix.mulVec_mulVec u Bᵀ⁻¹ Bᵀ).symm
      _ = 0 := by simp [hzero]
  have hsq_pos : 0 < dotProduct (Bᵀ *ᵥ u) (Bᵀ *ᵥ u) := by
    have hnonneg : 0 ≤ dotProduct (Bᵀ *ᵥ u) (Bᵀ *ᵥ u) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    exact lt_of_le_of_ne hnonneg (Ne.symm (mt dotProduct_self_eq_zero.mp hne))
  have hd_pos : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact mul_pos hd_pos hsq_pos

/-- Quadratic-form domination of any vector `x ∈ A` by `spannerCoOccurrence b` for a
`C`-approximate barycentric spanner `b` of `A`. -/
theorem outer_dotProduct_le_spannerCoOccurrence {ι : Type*} [Fintype ι] {C : ℝ}
    {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b) {x : ι → ℝ}
    (hx : x ∈ A) (u : ι → ℝ) :
    dotProduct u (Matrix.of (fun i k ↦ x i * x k) *ᵥ u) ≤
      C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim u 0]
  · rcases hb.2 x hx with ⟨a, ha, rfl⟩
    let B := barycentricSpannerMatrix b
    have hlhs : dotProduct u (Matrix.of (fun i k ↦ (B *ᵥ a) i * (B *ᵥ a) k) *ᵥ u) =
        (∑ j : ι, (Bᵀ *ᵥ u) j * a j) ^ 2 := by
      have h1 : dotProduct u (Matrix.of (fun i k ↦ (B *ᵥ a) i * (B *ᵥ a) k) *ᵥ u) =
          (dotProduct u (B *ᵥ a)) ^ 2 := by
        calc
          dotProduct u (Matrix.of (fun i k ↦ (B *ᵥ a) i * (B *ᵥ a) k) *ᵥ u) =
              ∑ i : ι, u i * ∑ k : ι, (B *ᵥ a) i * (B *ᵥ a) k * u k := by
            simp [Matrix.mulVec, dotProduct]
          _ = (∑ i : ι, u i * (B *ᵥ a) i) * (∑ k : ι, u k * (B *ᵥ a) k) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
          _ = (dotProduct u (B *ᵥ a)) ^ 2 := by simp [dotProduct, sq]
      have h2 : dotProduct u (B *ᵥ a) = ∑ j : ι, (Bᵀ *ᵥ u) j * a j := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rfl
      rw [h1, h2]
    have hcs : (∑ j : ι, (Bᵀ *ᵥ u) j * a j) ^ 2 ≤
        (∑ j : ι, (Bᵀ *ᵥ u) j ^ 2) * (∑ j : ι, a j ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (Bᵀ *ᵥ u) j) a
    have ha_sq : ∑ j : ι, a j ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
      calc
        ∑ j : ι, a j ^ 2 = ∑ j : ι, |a j| ^ 2 := by simp [sq_abs]
        _ ≤ ∑ _j : ι, C ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg (a j)) (ha j) 2
        _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp
    have hu_sq : ∑ j : ι, (Bᵀ *ᵥ u) j ^ 2 = dotProduct u ((B * Bᵀ) *ᵥ u) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    have hu_nonneg : 0 ≤ ∑ j : ι, (Bᵀ *ᵥ u) j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hrhs : (dotProduct u ((B * Bᵀ) *ᵥ u)) * ((Fintype.card ι : ℝ) * C ^ 2) =
        C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u) := by
      simp only [spannerCoOccurrence, B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      field_simp [hd_ne]
    rw [hlhs, ← hrhs, ← hu_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_left ha_sq hu_nonneg)

/-- Loewner outer-product domination: for any `C`-approximate barycentric spanner `b` of `A` and
any `x ∈ A`, `(C ^ 2 * |ι| ^ 2) • spannerCoOccurrence b - x xᵀ` is positive semidefinite. -/
theorem spannerCoOccurrence_sub_outer_posSemidef {ι : Type*} [Fintype ι] {C : ℝ}
    {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b) {x : ι → ℝ}
    (hx : x ∈ A) :
    ((C ^ 2 * (Fintype.card ι : ℝ) ^ 2) • spannerCoOccurrence b -
      Matrix.of (fun i k ↦ x i * x k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i k
    simp [spannerCoOccurrence_apply, mul_comm]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    exact outer_dotProduct_le_spannerCoOccurrence hb hx u

/-- Quadratic-form domination for any convex combination (finite probability distribution) of
outer products supported on `A`. -/
theorem sum_outer_dotProduct_le_spannerCoOccurrence {ι α : Type*} [Fintype ι] [Fintype α]
    {C : ℝ} {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    {w : α → ℝ} (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : α, w s = 1)
    {f : α → ι → ℝ} (hf : ∀ s, f s ∈ A) (u : ι → ℝ) :
    dotProduct u ((∑ s : α, w s • Matrix.of (fun i k ↦ f s i * f s k)) *ᵥ u) ≤
      C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u) := by
  have hlhs :
      dotProduct u ((∑ s : α, w s • Matrix.of (fun i k ↦ f s i * f s k)) *ᵥ u) =
        ∑ s : α, w s * dotProduct u (Matrix.of (fun i k ↦ f s i * f s k) *ᵥ u) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hlhs]
  calc
    ∑ s : α, w s * dotProduct u (Matrix.of (fun i k ↦ f s i * f s k) *ᵥ u) ≤
        ∑ s : α, w s *
          (C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (outer_dotProduct_le_spannerCoOccurrence hb (hf s) u) (hw_nonneg s)
    _ = (∑ s : α, w s) *
          (C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u)) := by
      rw [← Finset.sum_mul]
    _ = C ^ 2 * (Fintype.card ι : ℝ) ^ 2 * dotProduct u (spannerCoOccurrence b *ᵥ u) := by
      rw [hw_sum, one_mul]

/-- Loewner domination of any convex combination (finite probability distribution) of outer
products in `A` by `(C ^ 2 * |ι| ^ 2) • spannerCoOccurrence b`. -/
theorem spannerCoOccurrence_sub_sum_outer_posSemidef {ι α : Type*} [Fintype ι] [Fintype α]
    {C : ℝ} {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    {w : α → ℝ} (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : α, w s = 1)
    {f : α → ι → ℝ} (hf : ∀ s, f s ∈ A) :
    ((C ^ 2 * (Fintype.card ι : ℝ) ^ 2) • spannerCoOccurrence b -
      ∑ s : α, w s • Matrix.of (fun i k ↦ f s i * f s k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i k
    simp [spannerCoOccurrence_apply, Matrix.sum_apply, mul_comm]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    exact sum_outer_dotProduct_le_spannerCoOccurrence hb hw_nonneg hw_sum hf u

/-- Inverse quadratic-form bound: when `Submodule.span ℝ A = ⊤` and `b` is a `C`-approximate
barycentric spanner of `A`, every `x ∈ A` satisfies
`x ⬝ᵥ ((spannerCoOccurrence b)⁻¹ *ᵥ x) ≤ C ^ 2 * |ι| ^ 2`. -/
theorem dotProduct_spannerCoOccurrence_inv_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ} {A : Set (ι → ℝ)} {b : ι → ι → ℝ} (hb : IsApproxBarycentricSpanner C A b)
    (hspan : Submodule.span ℝ A = ⊤) {x : ι → ℝ} (hx : x ∈ A) :
    dotProduct x ((spannerCoOccurrence b)⁻¹ *ᵥ x) ≤ C ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim x 0]
  · rcases hb.2 x hx with ⟨a, ha, rfl⟩
    let B := barycentricSpannerMatrix b
    have hB_unit : IsUnit B.det := hb.isUnit_det hspan
    have hBT_unit : IsUnit Bᵀ.det := by simpa [Matrix.det_transpose] using hB_unit
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : (spannerCoOccurrence b)⁻¹ = (Fintype.card ι : ℝ) • (Bᵀ⁻¹ * B⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [spannerCoOccurrence, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmid : B * Bᵀ * (Bᵀ⁻¹ * B⁻¹) = 1 := by
        calc
          B * Bᵀ * (Bᵀ⁻¹ * B⁻¹) = B * (Bᵀ * Bᵀ⁻¹) * B⁻¹ := by simp [Matrix.mul_assoc]
          _ = B * 1 * B⁻¹ := by rw [Matrix.mul_nonsing_inv Bᵀ hBT_unit]
          _ = 1 := by simp [Matrix.mul_nonsing_inv B hB_unit]
      rw [hmid, mul_inv_cancel₀ hd_ne, one_smul]
    have hquad :
        dotProduct (B *ᵥ a) ((spannerCoOccurrence b)⁻¹ *ᵥ (B *ᵥ a)) =
          (Fintype.card ι : ℝ) * ∑ j : ι, a j ^ 2 := by
      rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      have h1 : (Bᵀ⁻¹ * B⁻¹) *ᵥ (B *ᵥ a) = Bᵀ⁻¹ *ᵥ a := by
        calc
          (Bᵀ⁻¹ * B⁻¹) *ᵥ (B *ᵥ a) = (Bᵀ⁻¹ * B⁻¹ * B) *ᵥ a := Matrix.mulVec_mulVec a _ B
          _ = (Bᵀ⁻¹ * (B⁻¹ * B)) *ᵥ a := by rw [Matrix.mul_assoc]
          _ = Bᵀ⁻¹ *ᵥ a := by simp [Matrix.nonsing_inv_mul B hB_unit]
      rw [h1]
      calc
        dotProduct (B *ᵥ a) (Bᵀ⁻¹ *ᵥ a) = dotProduct (a ᵥ* Bᵀ) (Bᵀ⁻¹ *ᵥ a) := by
          rw [Matrix.vecMul_transpose]
        _ = dotProduct a ((Bᵀ * Bᵀ⁻¹) *ᵥ a) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct a a := by simp [Matrix.mul_nonsing_inv Bᵀ hBT_unit]
        _ = ∑ j : ι, a j ^ 2 := by simp [dotProduct, sq]
    rw [hquad]
    have ha_sq : ∑ j : ι, a j ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
      calc
        ∑ j : ι, a j ^ 2 = ∑ j : ι, |a j| ^ 2 := by simp [sq_abs]
        _ ≤ ∑ _j : ι, C ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg (a j)) (ha j) 2
        _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp
    have hd_nonneg : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc
      (Fintype.card ι : ℝ) * ∑ j : ι, a j ^ 2 ≤
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * C ^ 2) :=
        mul_le_mul_of_nonneg_left ha_sq hd_nonneg
      _ = C ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by ring

end CoOccurrence

/-! ### Awerbuch–Kleinberg two-stage polynomial-time oracle algorithm -/

section AwerbuchKleinberg

/-- A linear maximization oracle over a subset `A ⊆ (Fin d → ℝ)`, returning for each objective
vector `c : Fin d → ℝ` an element `maximizer c ∈ A` maximizing `x ↦ c ⬝ᵥ x` on `A`. -/
structure LinearMaxOracle (d : ℕ) (A : Set (Fin d → ℝ)) where
  /-- Chooses a maximizer in `A` for the linear objective `c`. -/
  maximizer : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Every returned vector lies in `A`. -/
  maximizer_mem : ∀ c, maximizer c ∈ A
  /-- Optimality of `maximizer c` over `A`. -/
  maximizer_spec : ∀ c, ∀ x ∈ A, dotProduct c x ≤ dotProduct c (maximizer c)

/-- Every nonempty compact set `A ⊆ (Fin d → ℝ)` admits a `LinearMaxOracle`. -/
theorem LinearMaxOracle.nonempty_of_isCompact {d : ℕ} {A : Set (Fin d → ℝ)}
    (hcomp : IsCompact A) (hne : A.Nonempty) :
    Nonempty (LinearMaxOracle d A) := by
  have hex : ∀ c : Fin d → ℝ, ∃ y ∈ A, ∀ x ∈ A, dotProduct c x ≤ dotProduct c y := by
    intro c
    have hcont : Continuous fun x : Fin d → ℝ ↦ dotProduct c x :=
      continuous_const.dotProduct continuous_id
    obtain ⟨y, hyA, hymax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    exact ⟨y, hyA, fun x hx ↦ hymax hx⟩
  exact ⟨{
    maximizer := fun c ↦ Classical.choose (hex c)
    maximizer_mem := fun c ↦ (Classical.choose_spec (hex c)).1
    maximizer_spec := fun c ↦ (Classical.choose_spec (hex c)).2
  }⟩

/-- Explicit closed-form `LinearMaxOracle` on the `d`-dimensional `[-1, 1]^d` hypercube. -/
noncomputable def hypercubeLinearMaxOracle (d : ℕ) :
    LinearMaxOracle d (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) where
  maximizer c i := if 0 ≤ c i then 1 else -1
  maximizer_mem c i _ := by
    dsimp only
    split_ifs <;> constructor <;> norm_num
  maximizer_spec c x hx := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hx i trivial with ⟨hlo, hhi⟩
    dsimp only
    split_ifs with hci
    · nlinarith
    · nlinarith

/-- The `[-1, 1]^d` hypercube spans `Fin d → ℝ`. -/
theorem hypercube_span_eq_top (d : ℕ) :
    Submodule.span ℝ (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (Submodule.subset_span ?_)
  intro j _
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Queries `oracle.maximizer` at `c` and `-c` to maximize `|c ⬝ᵥ x|` over `A`. -/
noncomputable def LinearMaxOracle.absMaximizer {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (c : Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact if |dotProduct c (oracle.maximizer (-c))| ≤ |dotProduct c (oracle.maximizer c)| then
    oracle.maximizer c
  else
    oracle.maximizer (-c)

/-- `oracle.absMaximizer c` belongs to `A`. -/
theorem LinearMaxOracle.absMaximizer_mem {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (c : Fin d → ℝ) :
    oracle.absMaximizer c ∈ A := by
  classical
  simp only [LinearMaxOracle.absMaximizer]
  split_ifs <;> exact oracle.maximizer_mem _

/-- `oracle.absMaximizer c` maximizes `|c ⬝ᵥ x|` over all `x ∈ A`. -/
theorem LinearMaxOracle.abs_dotProduct_le_absMaximizer {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (c : Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ A) :
    |dotProduct c x| ≤ |dotProduct c (oracle.absMaximizer c)| := by
  classical
  have hmax : |dotProduct c x| ≤
      max |dotProduct c (oracle.maximizer c)| |dotProduct c (oracle.maximizer (-c))| := by
    rcases le_or_gt 0 (dotProduct c x) with hnonneg | hneg
    · refine le_max_of_le_left ?_
      calc
        |dotProduct c x| = dotProduct c x := abs_of_nonneg hnonneg
        _ ≤ dotProduct c (oracle.maximizer c) := oracle.maximizer_spec c x hx
        _ ≤ |dotProduct c (oracle.maximizer c)| := le_abs_self _
    · refine le_max_of_le_right ?_
      have hspec := oracle.maximizer_spec (-c) x hx
      simp only [neg_dotProduct] at hspec
      calc
        |dotProduct c x| = -dotProduct c x := abs_of_neg hneg
        _ ≤ -dotProduct c (oracle.maximizer (-c)) := hspec
        _ ≤ |dotProduct c (oracle.maximizer (-c))| := neg_le_abs _
  refine hmax.trans ?_
  simp only [LinearMaxOracle.absMaximizer]
  split_ifs with hle
  · exact max_le le_rfl hle
  · exact max_le (le_of_not_ge hle) le_rfl

private lemma absMaximizer_congr {d : ℕ} {A : Set (Fin d → ℝ)}
    {oracle₁ oracle₂ : LinearMaxOracle d A} {c : Fin d → ℝ}
    (hc : oracle₁.maximizer c = oracle₂.maximizer c)
    (hnc : oracle₁.maximizer (-c) = oracle₂.maximizer (-c)) :
    oracle₁.absMaximizer c = oracle₂.absMaximizer c := by
  simp [LinearMaxOracle.absMaximizer, hc, hnc]

private lemma exists_orthog_ne_zero {d k : ℕ} (hk : k < d) (b : Fin k → Fin d → ℝ) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ ∀ j : Fin k, dotProduct v (b j) = 0 := by
  let P : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v j ↦ dotProduct v (b j)
      map_add' := fun u v ↦ by ext j; simp [add_dotProduct]
      map_smul' := fun r v ↦ by ext j; simp [smul_dotProduct] }
  by_contra! hall
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    rcases hall v hv0 with ⟨j, hj⟩
    exact hj (congr_fun hv j)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

private noncomputable def orthogDir {d k : ℕ} (hk : k < d) (b : Fin k → Fin d → ℝ) :
    Fin d → ℝ :=
  Classical.choose (exists_orthog_ne_zero hk b)

private lemma orthogDir_ne_zero {d k : ℕ} (hk : k < d) (b : Fin k → Fin d → ℝ) :
    orthogDir hk b ≠ 0 :=
  (Classical.choose_spec (exists_orthog_ne_zero hk b)).1

private lemma orthogDir_orthog {d k : ℕ} (hk : k < d) (b : Fin k → Fin d → ℝ) (j : Fin k) :
    dotProduct (orthogDir hk b) (b j) = 0 :=
  (Classical.choose_spec (exists_orthog_ne_zero hk b)).2 j

private noncomputable def stageOneAux {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) :
    (k : ℕ) → k ≤ d → (Fin k → Fin d → ℝ) × List (Fin d → ℝ)
  | 0, _ => (Fin.elim0, [])
  | k + 1, hk =>
    let prev := stageOneAux oracle k (Nat.le_of_succ_le hk)
    let v := orthogDir (Nat.lt_of_succ_le hk) prev.1
    let x := oracle.absMaximizer v
    (Fin.snoc prev.1 x, prev.2 ++ [v, -v])

private noncomputable def stageOneDualAux {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) :
    (k : ℕ) → k ≤ d → Fin k → Fin d → ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := stageOneAux oracle k (Nat.le_of_succ_le hk)
    let prevDual := stageOneDualAux oracle k (Nat.le_of_succ_le hk)
    let v := orthogDir (Nat.lt_of_succ_le hk) prev.1
    let x := oracle.absMaximizer v
    Fin.snoc prevDual ((dotProduct v x)⁻¹ • v)

/-- Stage 1 of the Awerbuch–Kleinberg algorithm: constructs an initial spanning basis
`b₀ : Fin d → Fin d → ℝ` in `A` using `2 * d` linear maximization oracle calls. -/
noncomputable def stageOneBasis {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) : Fin d → Fin d → ℝ :=
  (stageOneAux oracle d le_rfl).1

/-- The exact list of `2 * d` objective queries issued during `stageOneBasis oracle`. -/
noncomputable def stageOneQueries {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) : List (Fin d → ℝ) :=
  (stageOneAux oracle d le_rfl).2

private lemma stageOneAux_queries_length {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (k : ℕ) (hk : k ≤ d) :
    (stageOneAux oracle k hk).2.length = 2 * k := by
  induction k with
  | zero => simp [stageOneAux]
  | succ k ih =>
    simp only [stageOneAux, List.length_append, List.length_cons, List.length_nil]
    rw [ih (Nat.le_of_succ_le hk)]
    omega

/-- Stage 1 issues `2 * d` calls to `oracle.maximizer`. -/
@[simp]
theorem stageOneQueries_length {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) :
    (stageOneQueries oracle).length = 2 * d :=
  stageOneAux_queries_length oracle d le_rfl

private lemma stageOneAux_congr {d : ℕ} {A : Set (Fin d → ℝ)}
    {oracle₁ oracle₂ : LinearMaxOracle d A} (k : ℕ) (hk : k ≤ d)
    (hagree : ∀ c ∈ (stageOneAux oracle₁ k hk).2, oracle₁.maximizer c = oracle₂.maximizer c) :
    stageOneAux oracle₁ k hk = stageOneAux oracle₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hprev : stageOneAux oracle₁ k hk' = stageOneAux oracle₂ k hk' := by
      refine ih hk' fun c hc ↦ hagree c ?_
      simp [stageOneAux, hc]
    simp only [stageOneAux]
    have hv_mem : orthogDir (Nat.lt_of_succ_le hk) (stageOneAux oracle₁ k hk').1 ∈
        (stageOneAux oracle₁ (k + 1) hk).2 := by
      simp [stageOneAux]
    have hnv_mem : -orthogDir (Nat.lt_of_succ_le hk) (stageOneAux oracle₁ k hk').1 ∈
        (stageOneAux oracle₁ (k + 1) hk).2 := by
      simp [stageOneAux]
    have habs := absMaximizer_congr (hagree _ hv_mem) (hagree _ hnv_mem)
    rw [hprev] at habs ⊢
    rw [habs]

private lemma dotProduct_ne_zero_of_span_eq_top {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (hspan : Submodule.span ℝ A = ⊤) {v : Fin d → ℝ}
    (hv : v ≠ 0) :
    dotProduct v (oracle.absMaximizer v) ≠ 0 := by
  intro hzero
  have hall : ∀ x ∈ A, dotProduct v x = 0 := by
    intro x hx
    have hle := oracle.abs_dotProduct_le_absMaximizer v hx
    rw [hzero, abs_zero, abs_nonpos_iff] at hle
    exact hle
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ dotProduct v x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  have hker : A ≤ LinearMap.ker φ := fun x hx ↦ hall x hx
  have htop : (⊤ : Submodule ℝ (Fin d → ℝ)) ≤ LinearMap.ker φ := by
    rw [← hspan, Submodule.span_le]
    exact hker
  have hvv : dotProduct v v = 0 := htop trivial
  exact hv (dotProduct_self_eq_zero.mp hvv)

private lemma stageOneAux_invariant {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (hspan : Submodule.span ℝ A = ⊤) (k : ℕ) (hk : k ≤ d) :
    (∀ i : Fin k, (stageOneAux oracle k hk).1 i ∈ A) ∧
    (∀ i : Fin k,
      dotProduct (stageOneDualAux oracle k hk i) ((stageOneAux oracle k hk).1 i) = 1) ∧
    (∀ i j : Fin k, j < i →
      dotProduct (stageOneDualAux oracle k hk i) ((stageOneAux oracle k hk).1 j) = 0) ∧
    (∀ i : Fin k, ∀ y ∈ A, |dotProduct (stageOneDualAux oracle k hk i) y| ≤ 1) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rcases ih hk' with ⟨hmem, hdiag, htri, hbdd⟩
    let b := (stageOneAux oracle k hk').1
    let L := stageOneDualAux oracle k hk'
    let v := orthogDir (Nat.lt_of_succ_le hk) b
    let x := oracle.absMaximizer v
    have hv_ne : v ≠ 0 := orthogDir_ne_zero (Nat.lt_of_succ_le hk) b
    have hvx_ne : dotProduct v x ≠ 0 := dotProduct_ne_zero_of_span_eq_top oracle hspan hv_ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [stageOneAux, oracle.absMaximizer_mem]
      · intro i'
        simpa [stageOneAux, b] using hmem i'
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [stageOneAux, stageOneDualAux, b, v, x, smul_dotProduct,
          inv_mul_cancel₀ hvx_ne]
      · intro i'
        simpa [stageOneAux, stageOneDualAux, b, L] using hdiag i'
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hji
          exact (lt_irrefl _ hji).elim
        · intro j' _
          simp [stageOneAux, stageOneDualAux, b, smul_dotProduct,
            orthogDir_orthog (Nat.lt_of_succ_le hk) b j']
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro hlt
          exact (not_lt_of_ge (Fin.le_last (Fin.castSucc i')) hlt).elim
        · intro j' hlt
          have hji' : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hlt
          simpa [stageOneAux, stageOneDualAux, b, L] using htri i' j' hji'
    · intro i y hy
      refine Fin.lastCases ?_ ?_ i
      · simp only [stageOneDualAux, Fin.snoc_last, smul_dotProduct, smul_eq_mul, abs_mul,
          abs_inv]
        have hpos : 0 < |dotProduct v x| := abs_pos.mpr hvx_ne
        rw [inv_mul_le_iff₀ hpos, mul_one]
        exact oracle.abs_dotProduct_le_absMaximizer v hy
      · intro i'
        simpa [stageOneDualAux, L] using hbdd i' y hy

/-- Every vector produced by `stageOneBasis oracle` belongs to `A`. -/
theorem stageOneBasis_mem {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (j : Fin d) :
    stageOneBasis oracle j ∈ A := by
  have hmem : ∀ (k : ℕ) (hk : k ≤ d) (i : Fin k), (stageOneAux oracle k hk).1 i ∈ A := by
    intro k hk
    induction k with
    | zero => exact fun i ↦ i.elim0
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [stageOneAux, oracle.absMaximizer_mem]
      · intro i'
        simpa [stageOneAux] using ih (Nat.le_of_succ_le hk) i'
  exact hmem d le_rfl j

private lemma abs_det_le_factorial_of_abs_le_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (d.factorial : ℝ) := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i| ≤
        ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1 : ℝ) := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hM (σ i) i
    _ = (d.factorial : ℝ) := by simp [Fintype.card_perm]

private lemma factorial_le_pow_self (d : ℕ) : d.factorial ≤ d ^ d :=
  Nat.factorial_le_pow d

/-- When `Submodule.span ℝ A = ⊤`, the initial basis `stageOneBasis oracle` has nonzero
determinant. -/
theorem stageOneBasis_det_ne_zero {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (hspan : Submodule.span ℝ A = ⊤) :
    (barycentricSpannerMatrix (stageOneBasis oracle)).det ≠ 0 := by
  rcases stageOneAux_invariant oracle hspan d le_rfl with ⟨_, hdiag, htri, _⟩
  let Lmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i t ↦ stageOneDualAux oracle d le_rfl i t
  let B₀ := barycentricSpannerMatrix (stageOneBasis oracle)
  have hprod_ut : (Lmat * B₀).BlockTriangular id := by
    intro i j hji
    simpa [Lmat, B₀, stageOneBasis, Matrix.mul_apply, dotProduct] using htri i j hji
  have hprod_det : (Lmat * B₀).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hprod_ut]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa [Lmat, B₀, stageOneBasis, Matrix.mul_apply, dotProduct] using hdiag i
  rw [Matrix.det_mul] at hprod_det
  exact right_ne_zero_of_mul_eq_one hprod_det

/-- Stage 1 determinant approximation bound: for any family `X : Fin d → Fin d → ℝ` of vectors in
`A`, `|(barycentricSpannerMatrix X).det| ≤ (d : ℝ) ^ d * |(barycentricSpannerMatrix b₀).det|`. -/
theorem abs_det_le_pow_mul_stageOneBasis {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (hspan : Submodule.span ℝ A = ⊤)
    {X : Fin d → Fin d → ℝ} (hX : ∀ j, X j ∈ A) :
    |(barycentricSpannerMatrix X).det| ≤
      (d : ℝ) ^ d * |(barycentricSpannerMatrix (stageOneBasis oracle)).det| := by
  rcases stageOneAux_invariant oracle hspan d le_rfl with ⟨_, hdiag, htri, hbdd⟩
  let Lmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i t ↦ stageOneDualAux oracle d le_rfl i t
  let B₀ := barycentricSpannerMatrix (stageOneBasis oracle)
  let BX := barycentricSpannerMatrix X
  have hprod_ut : (Lmat * B₀).BlockTriangular id := by
    intro i j hji
    simpa [Lmat, B₀, stageOneBasis, Matrix.mul_apply, dotProduct] using htri i j hji
  have hprod_det : (Lmat * B₀).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hprod_ut]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa [Lmat, B₀, stageOneBasis, Matrix.mul_apply, dotProduct] using hdiag i
  have hLB₀ : |Lmat.det| * |B₀.det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, hprod_det, abs_one]
  have hLBX_entry : ∀ i j, |(Lmat * BX) i j| ≤ 1 := by
    intro i j
    simpa [Lmat, BX, Matrix.mul_apply, dotProduct] using hbdd i (X j) (hX j)
  have hLBX : |Lmat.det| * |BX.det| ≤ (d : ℝ) ^ d := by
    rw [← abs_mul, ← Matrix.det_mul]
    exact (abs_det_le_factorial_of_abs_le_one _ hLBX_entry).trans
      (by exact_mod_cast factorial_le_pow_self d)
  calc
    |BX.det| = (|Lmat.det| * |B₀.det|) * |BX.det| := by rw [hLB₀, one_mul]
    _ = (|Lmat.det| * |BX.det|) * |B₀.det| := by ring
    _ ≤ (d : ℝ) ^ d * |B₀.det| := mul_le_mul_of_nonneg_right hLBX (abs_nonneg _)

private noncomputable def invRow {d : ℕ} (b : Fin d → Fin d → ℝ) (j : Fin d) : Fin d → ℝ :=
  fun i ↦ (barycentricSpannerMatrix b)⁻¹ j i

private noncomputable def stageTwoStepQueries {d : ℕ} (b : Fin d → Fin d → ℝ) :
    List (Fin d → ℝ) :=
  (List.finRange d).flatMap fun j ↦ [invRow b j, -invRow b j]

private lemma stageTwoStepQueries_length {d : ℕ} (b : Fin d → Fin d → ℝ) :
    (stageTwoStepQueries b).length = 2 * d := by
  simp [stageTwoStepQueries, List.length_flatMap, mul_comm]

private lemma invRow_mem_stageTwoStepQueries {d : ℕ} (b : Fin d → Fin d → ℝ) (j : Fin d) :
    invRow b j ∈ stageTwoStepQueries b := by
  rw [stageTwoStepQueries, List.mem_flatMap]
  exact ⟨j, List.mem_finRange j, by simp⟩

private lemma neg_invRow_mem_stageTwoStepQueries {d : ℕ} (b : Fin d → Fin d → ℝ) (j : Fin d) :
    -invRow b j ∈ stageTwoStepQueries b := by
  rw [stageTwoStepQueries, List.mem_flatMap]
  exact ⟨j, List.mem_finRange j, by simp⟩

/-- Stage 2 of the Awerbuch–Kleinberg algorithm: iteratively checks rows of
`(barycentricSpannerMatrix b)⁻¹` via `oracle.absMaximizer` and performs a single-column swap
whenever a row exceeds `C`, up to `fuel` iterations. -/
noncomputable def stageTwoRefine {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) :
    ℕ → (Fin d → Fin d → ℝ) → (Fin d → Fin d → ℝ) × List (Fin d → ℝ)
  | 0, b => (b, [])
  | fuel + 1, b => by
    classical
    let qStep := stageTwoStepQueries b
    exact
      if h : ∃ j : Fin d, C < |dotProduct (invRow b j) (oracle.absMaximizer (invRow b j))| then
        let j := Classical.choose h
        let b' := Function.update b j (oracle.absMaximizer (invRow b j))
        let rest := stageTwoRefine oracle C fuel b'
        (rest.1, qStep ++ rest.2)
      else
        (b, qStep)

private lemma stageTwoRefine_queries_length_le {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) (fuel : ℕ) (b : Fin d → Fin d → ℝ) :
    (stageTwoRefine oracle C fuel b).2.length ≤ 2 * d * fuel := by
  classical
  induction fuel generalizing b with
  | zero => simp [stageTwoRefine]
  | succ fuel ih =>
    simp only [stageTwoRefine]
    split_ifs with h
    · simp only [List.length_append, stageTwoStepQueries_length]
      have hrest := ih (Function.update b (Classical.choose h)
        (oracle.absMaximizer (invRow b (Classical.choose h))))
      rw [mul_add, mul_one]
      omega
    · simp only [stageTwoStepQueries_length]
      exact Nat.le_mul_of_pos_right (2 * d) (Nat.succ_pos fuel)

private lemma stageTwoRefine_congr {d : ℕ} {A : Set (Fin d → ℝ)}
    {oracle₁ oracle₂ : LinearMaxOracle d A} (C : ℝ) (fuel : ℕ) (b : Fin d → Fin d → ℝ)
    (hagree : ∀ c ∈ (stageTwoRefine oracle₁ C fuel b).2,
      oracle₁.maximizer c = oracle₂.maximizer c) :
    stageTwoRefine oracle₁ C fuel b = stageTwoRefine oracle₂ C fuel b := by
  classical
  induction fuel generalizing b with
  | zero => rfl
  | succ fuel ih =>
    have hstep_agree : ∀ c ∈ stageTwoStepQueries b,
        oracle₁.maximizer c = oracle₂.maximizer c := by
      intro c hc
      apply hagree c
      simp only [stageTwoRefine]
      split_ifs <;> simp [hc]
    have habs_eq : ∀ j : Fin d,
        oracle₁.absMaximizer (invRow b j) = oracle₂.absMaximizer (invRow b j) := fun j ↦
      absMaximizer_congr
        (hstep_agree _ (invRow_mem_stageTwoStepQueries b j))
        (hstep_agree _ (neg_invRow_mem_stageTwoStepQueries b j))
    have hpred_eq :
        (fun j : Fin d ↦ C < |dotProduct (invRow b j) (oracle₁.absMaximizer (invRow b j))|) =
        (fun j : Fin d ↦ C < |dotProduct (invRow b j) (oracle₂.absMaximizer (invRow b j))|) := by
      ext j
      rw [habs_eq j]
    by_cases h₁ : ∃ j : Fin d, C < |dotProduct (invRow b j) (oracle₁.absMaximizer (invRow b j))|
    · have h₂ : ∃ j : Fin d, C < |dotProduct (invRow b j) (oracle₂.absMaximizer (invRow b j))| :=
        hpred_eq ▸ h₁
      have hj_eq : Classical.choose h₁ = Classical.choose h₂ := by
        congr 1
      let j := Classical.choose h₁
      let b' := Function.update b j (oracle₁.absMaximizer (invRow b j))
      have hb'_eq :
          Function.update b (Classical.choose h₂)
            (oracle₂.absMaximizer (invRow b (Classical.choose h₂))) = b' := by
        rw [← hj_eq, ← habs_eq j]
      have hrest_agree : ∀ c ∈ (stageTwoRefine oracle₁ C fuel b').2,
          oracle₁.maximizer c = oracle₂.maximizer c := by
        intro c hc
        apply hagree c
        simp [stageTwoRefine, h₁, j, b', hc]
      have hrest := ih b' hrest_agree
      simp [stageTwoRefine, h₁, h₂, hb'_eq, j, b', hrest]
    · have h₂ : ¬∃ j : Fin d,
          C < |dotProduct (invRow b j) (oracle₂.absMaximizer (invRow b j))| :=
        hpred_eq ▸ h₁
      simp [stageTwoRefine, h₁, h₂]

private lemma stageTwoRefine_spec {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) {C : ℝ} (hC : 1 < C) (fuel : ℕ)
    {b : Fin d → Fin d → ℝ} (hb_mem : ∀ j, b j ∈ A)
    (hb_det : (barycentricSpannerMatrix b).det ≠ 0) {M : ℝ}
    (hM : ∀ X : Fin d → Fin d → ℝ, (∀ j, X j ∈ A) → |(barycentricSpannerMatrix X).det| ≤ M)
    (hgap : M < C ^ fuel * |(barycentricSpannerMatrix b).det|) :
    IsApproxBarycentricSpanner C A (stageTwoRefine oracle C fuel b).1 := by
  classical
  induction fuel generalizing b with
  | zero =>
    have hle := hM b hb_mem
    simp only [pow_zero, one_mul] at hgap
    linarith
  | succ fuel ih =>
    simp only [stageTwoRefine]
    split_ifs with h
    · let j := Classical.choose h
      have hj : C < |dotProduct (invRow b j) (oracle.absMaximizer (invRow b j))| :=
        Classical.choose_spec h
      let x := oracle.absMaximizer (invRow b j)
      let b' := Function.update b j x
      have hb'_mem : ∀ k, b' k ∈ A := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp [b', x, oracle.absMaximizer_mem]
        · simp [b', hkj, hb_mem]
      let B := barycentricSpannerMatrix b
      have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hb_det
      let a : Fin d → ℝ := B⁻¹ *ᵥ x
      have hBa : B *ᵥ a = x := by
        simp [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit]
      have haj : a j = dotProduct (invRow b j) x := by
        simp [a, B, invRow, Matrix.mulVec, dotProduct]
      have hdet_upd : (barycentricSpannerMatrix b').det = dotProduct (invRow b j) x * B.det := by
        have hstep := det_barycentricSpannerMatrix_update_eq b j a
        rw [hBa, haj] at hstep
        exact hstep
      have hB_pos : 0 < |B.det| := abs_pos.mpr hb_det
      have hdet_gt : C * |B.det| < |(barycentricSpannerMatrix b').det| := by
        rw [hdet_upd, abs_mul]
        exact mul_lt_mul_of_pos_right hj hB_pos
      have hb'_det : (barycentricSpannerMatrix b').det ≠ 0 := by
        apply abs_pos.mp
        have hC_pos : 0 < C := by linarith
        exact lt_trans (mul_pos hC_pos hB_pos) hdet_gt
      have hC_pow_pos : 0 < C ^ fuel := pow_pos (by linarith) fuel
      have hgap' : M < C ^ fuel * |(barycentricSpannerMatrix b').det| := by
        calc
          M < C ^ (fuel + 1) * |B.det| := hgap
          _ = C ^ fuel * (C * |B.det|) := by ring
          _ < C ^ fuel * |(barycentricSpannerMatrix b').det| :=
            mul_lt_mul_of_pos_left hdet_gt hC_pow_pos
      exact ih hb'_mem hb'_det hgap'
    · push Not at h
      refine ⟨hb_mem, fun y hy ↦ ?_⟩
      let B := barycentricSpannerMatrix b
      have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hb_det
      let a : Fin d → ℝ := B⁻¹ *ᵥ y
      have hBa : B *ᵥ a = y := by
        simp [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit]
      refine ⟨a, fun j ↦ ?_, hBa⟩
      have haj : a j = dotProduct (invRow b j) y := by
        simp [a, B, invRow, Matrix.mulVec, dotProduct]
      rw [haj]
      exact (oracle.abs_dotProduct_le_absMaximizer (invRow b j) hy).trans (h j)

/-- Iteration budget `⌊d * log d / log C⌋ + 1` for Stage 2 of the Awerbuch–Kleinberg algorithm. -/
noncomputable def awerbuchKleinbergFuel (d : ℕ) (C : ℝ) : ℕ :=
  Nat.floor ((d : ℝ) * Real.log d / Real.log C) + 1

theorem awerbuchKleinbergFuel_def (d : ℕ) (C : ℝ) :
    awerbuchKleinbergFuel d C = Nat.floor ((d : ℝ) * Real.log d / Real.log C) + 1 := by
  rfl

private lemma pow_self_lt_pow_awerbuchKleinbergFuel (d : ℕ) {C : ℝ} (hC : 1 < C) :
    (d : ℝ) ^ d < C ^ awerbuchKleinbergFuel d C := by
  rcases d with _ | _ | m
  · simpa [awerbuchKleinbergFuel] using hC
  · simpa [awerbuchKleinbergFuel] using hC
  · set d' := m + 2
    have hd_pos : 0 < (d' : ℝ) := by positivity
    have hC_pos : 0 < C := by linarith
    have hlogC_pos : 0 < Real.log C := Real.log_pos hC
    have hlt_div : (d' : ℝ) * Real.log d' / Real.log C < (awerbuchKleinbergFuel d' C : ℝ) := by
      simpa [awerbuchKleinbergFuel] using
        Nat.lt_floor_add_one ((d' : ℝ) * Real.log d' / Real.log C)
    have hlt_mul : (d' : ℝ) * Real.log d' < (awerbuchKleinbergFuel d' C : ℝ) * Real.log C :=
      (div_lt_iff₀ hlogC_pos).mp hlt_div
    have hexp_d : Real.exp ((d' : ℝ) * Real.log d') = (d' : ℝ) ^ d' := by
      rw [Real.exp_natCast_mul, Real.exp_log hd_pos]
    have hexp_C : Real.exp ((awerbuchKleinbergFuel d' C : ℝ) * Real.log C) =
        C ^ awerbuchKleinbergFuel d' C := by
      rw [Real.exp_natCast_mul, Real.exp_log hC_pos]
    rw [← hexp_d, ← hexp_C]
    exact Real.exp_lt_exp.mpr hlt_mul

/-- The two-stage Awerbuch–Kleinberg polynomial-time barycentric spanner algorithm. -/
noncomputable def awerbuchKleinbergSpanner {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) : Fin d → Fin d → ℝ :=
  (stageTwoRefine oracle C (awerbuchKleinbergFuel d C) (stageOneBasis oracle)).1

theorem awerbuchKleinbergSpanner_def {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) :
    awerbuchKleinbergSpanner oracle C =
      (stageTwoRefine oracle C (awerbuchKleinbergFuel d C) (stageOneBasis oracle)).1 := by
  rfl

/-- Complete sequence of objective vectors queried to `oracle.maximizer` during
`awerbuchKleinbergSpanner oracle C`. -/
noncomputable def awerbuchKleinbergQueries {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) : List (Fin d → ℝ) :=
  stageOneQueries oracle ++
    (stageTwoRefine oracle C (awerbuchKleinbergFuel d C) (stageOneBasis oracle)).2

theorem awerbuchKleinbergQueries_def {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) :
    awerbuchKleinbergQueries oracle C =
      stageOneQueries oracle ++
        (stageTwoRefine oracle C (awerbuchKleinbergFuel d C) (stageOneBasis oracle)).2 := by
  rfl

/-- Total number of `oracle.maximizer` evaluations made by `awerbuchKleinbergSpanner oracle C`. -/
noncomputable def awerbuchKleinbergOracleCalls {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) : ℕ :=
  (awerbuchKleinbergQueries oracle C).length

theorem awerbuchKleinbergOracleCalls_def {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) :
    awerbuchKleinbergOracleCalls oracle C = (awerbuchKleinbergQueries oracle C).length := by
  rfl

/-- **Awerbuch–Kleinberg Barycentric Spanner Theorem**: for any full-dimensional subset
`A ⊆ (Fin d → ℝ)` (`Submodule.span ℝ A = ⊤`), linear maximization oracle `oracle` on `A`, and
approximation parameter `1 < C`, `awerbuchKleinbergSpanner oracle C` is a `C`-approximate
barycentric spanner of `A`. -/
theorem awerbuchKleinbergSpanner_isApproxBarycentricSpanner {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (hspan : Submodule.span ℝ A = ⊤) {C : ℝ} (hC : 1 < C) :
    IsApproxBarycentricSpanner C A (awerbuchKleinbergSpanner oracle C) := by
  have hb₀_mem := stageOneBasis_mem oracle
  have hb₀_det := stageOneBasis_det_ne_zero oracle hspan
  have hb₀_pos : 0 < |(barycentricSpannerMatrix (stageOneBasis oracle)).det| :=
    abs_pos.mpr hb₀_det
  refine stageTwoRefine_spec oracle hC (awerbuchKleinbergFuel d C) hb₀_mem hb₀_det
    (fun X hX ↦ abs_det_le_pow_mul_stageOneBasis oracle hspan hX) ?_
  exact mul_lt_mul_of_pos_right (pow_self_lt_pow_awerbuchKleinbergFuel d hC) hb₀_pos

/-- **Oracle Query Complexity Bound**: `awerbuchKleinbergSpanner oracle C` makes at most
`2 * d * (⌊d * log d / log C⌋ + 2)` calls to `oracle.maximizer`. -/
theorem awerbuchKleinbergOracleCalls_le {d : ℕ} {A : Set (Fin d → ℝ)}
    (oracle : LinearMaxOracle d A) (C : ℝ) :
    awerbuchKleinbergOracleCalls oracle C ≤
      2 * d * (Nat.floor ((d : ℝ) * Real.log d / Real.log C) + 2) := by
  rw [awerbuchKleinbergOracleCalls_def, awerbuchKleinbergQueries_def, List.length_append,
    stageOneQueries_length]
  have h2 := stageTwoRefine_queries_length_le oracle C (awerbuchKleinbergFuel d C)
    (stageOneBasis oracle)
  rw [awerbuchKleinbergFuel_def] at h2 ⊢
  calc
    2 * d + (stageTwoRefine oracle C (⌊(d : ℝ) * Real.log d / Real.log C⌋₊ + 1)
        (stageOneBasis oracle)).2.length ≤
      2 * d + 2 * d * (⌊(d : ℝ) * Real.log d / Real.log C⌋₊ + 1) :=
        Nat.add_le_add_left h2 (2 * d)
    _ = 2 * d * (⌊(d : ℝ) * Real.log d / Real.log C⌋₊ + 2) := by ring

/-- **Query-Trace Soundness**: `awerbuchKleinbergSpanner oracle C` depends on `oracle.maximizer`
exclusively at the objective vectors recorded in `awerbuchKleinbergQueries oracle C`. -/
theorem awerbuchKleinbergSpanner_congr_queries {d : ℕ} {A : Set (Fin d → ℝ)}
    {oracle₁ oracle₂ : LinearMaxOracle d A} (C : ℝ)
    (hagree : ∀ c ∈ awerbuchKleinbergQueries oracle₁ C,
      oracle₁.maximizer c = oracle₂.maximizer c) :
    awerbuchKleinbergSpanner oracle₁ C = awerbuchKleinbergSpanner oracle₂ C := by
  have h₁ : stageOneAux oracle₁ d le_rfl = stageOneAux oracle₂ d le_rfl := by
    refine stageOneAux_congr d le_rfl fun c hc ↦ hagree c ?_
    simp [awerbuchKleinbergQueries, stageOneQueries, hc]
  have hb₀ : stageOneBasis oracle₁ = stageOneBasis oracle₂ := congr_arg Prod.fst h₁
  have h₂ : stageTwoRefine oracle₁ C (awerbuchKleinbergFuel d C) (stageOneBasis oracle₁) =
      stageTwoRefine oracle₂ C (awerbuchKleinbergFuel d C) (stageOneBasis oracle₁) := by
    refine stageTwoRefine_congr C (awerbuchKleinbergFuel d C) (stageOneBasis oracle₁) fun c hc ↦
      hagree c ?_
    simp [awerbuchKleinbergQueries, hc]
  simp only [awerbuchKleinbergSpanner]
  rw [← hb₀, h₂]

end AwerbuchKleinberg

end Optimization
