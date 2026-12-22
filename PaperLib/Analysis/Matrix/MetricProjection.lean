module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.HardThreshold
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Metric Projections onto Structured Real Matrix Constraint Sets

Resolvent-to-metric-projection identity for characteristic indicators on pseudometric spaces,
together with topological, semialgebraic, and closed-form Frobenius metric projection theorems for
`Matrix.stiefelMatrixSet`, `Matrix.unitColNormSet`, and `Matrix.l0SparseColSet`.

## Main declarations

* `VariationalAnalysis.moreauYosidaResolvent_charIndicator_eq_metricProjSet`,
  `VariationalAnalysis.moreauYosidaResolvent_charIndicator_empty`.
* Constraint sets: `Matrix.stiefelMatrixSet`, `Matrix.unitColNormSet`, `Matrix.l0SparseColSet`
  (closedness, compactness, semialgebraicity, and nonemptiness).
* Stiefel projection: `Matrix.frobenius_dist_sq_eq_of_unitColNorm`,
  `Matrix.trace_transpose_mul_le_sum_of_thinSVD`,
  `Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet`,
  `Matrix.metricProjSet_stiefelMatrixSet_nonempty`,
  `Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor`,
  `Matrix.existsUnique_mem_metricProjSet_stiefelMatrixSet_iff`, and $2 \times 2$ witness.
* Unit-column and $\ell_0$ projections: `Matrix.mem_metricProjSet_unitColNormSet_iff`,
  `Matrix.metricProjSet_unitColNormSet_eq_singleton_mul_diagonal`,
  `Matrix.existsUnique_mem_metricProjSet_unitColNormSet_iff`, `Matrix.IsTopMagnitudeSupport`,
  `Matrix.IsTieFreeThreshold`, `Matrix.hardThresholdSupport`, `Matrix.colHardThreshold`,
  `Matrix.mem_metricProjSet_l0SparseColSet_iff`,
  `Matrix.colHardThreshold_mem_metricProjSet_l0SparseColSet`,
  `Matrix.existsUnique_mem_metricProjSet_l0SparseColSet_iff`, and $2 \times 2$ witnesses.

## References

* Yandong Shi, Hayoung Choi, Yuanming Shi, Yong Zhou, *Algorithm Unrolling for Massive Access
  via Deep Neural Network with Theoretical Guarantee*, arXiv:2106.10426 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace

/-! ### 1. Resolvent of the characteristic indicator as metric projection -/

namespace VariationalAnalysis

variable {X : Type*} [PseudoMetricSpace X]

/-- On any pseudometric space, the Moreau–Yosida resolvent of `charIndicator S` for a nonempty
set $S$ at any $\tau > 0$ equals `NormedSpace.metricProjSet S x`. -/
theorem moreauYosidaResolvent_charIndicator_eq_metricProjSet {S : Set X} (hS : S.Nonempty)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) :
    TauCeti.moreauYosidaResolvent (charIndicator S) τ x = NormedSpace.metricProjSet S x := by
  have h2τ : (0 : ℝ) < 2 * (τ : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr hτ)
  have hle_iff : ∀ {a b : X}, a ∈ S → b ∈ S →
      (charIndicator S a + ((edist x a ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) ≤
        charIndicator S b + ((edist x b ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) ↔
      dist x a ≤ dist x b) := fun {a b} ha hb ↦ by
    rw [charIndicator_of_mem ha, charIndicator_of_mem hb, zero_add, zero_add,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, EReal.coe_le_coe_iff,
      div_le_div_iff_of_pos_right h2τ, sq_le_sq₀ dist_nonneg dist_nonneg]
  ext y; rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
    NormedSpace.mem_metricProjSet_iff_forall_dist_le hS]
  refine ⟨fun hmin ↦ ?_, fun ⟨hyS, hle⟩ z ↦ ?_⟩
  · have hyS : y ∈ S := by
      by_contra hy; obtain ⟨z₀, hz₀⟩ := hS; have hle := hmin z₀
      rw [charIndicator_of_notMem hy, charIndicator_of_mem hz₀, zero_add,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, EReal.top_add_coe, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    exact ⟨hyS, fun z hz ↦ (hle_iff hyS hz).mp (hmin z)⟩
  · by_cases hz : z ∈ S
    · exact (hle_iff hyS hz).mpr (hle z hz)
    · rw [charIndicator_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

/-- Sharpness witness: the resolvent of `charIndicator ∅` is `Set.univ`, unlike `metricProjSet`. -/
theorem moreauYosidaResolvent_charIndicator_empty (τ : ℝ≥0) (x : X) :
    TauCeti.moreauYosidaResolvent (charIndicator (∅ : Set X)) τ x = Set.univ := by
  ext y; rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine iff_of_true (fun z ↦ ?_) trivial
  rw [charIndicator_of_notMem (Set.notMem_empty z),
    EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]; exact le_top

end VariationalAnalysis

/-! ### 2. Canonical matrix constraint sets: topology, compactness, and semialgebraicity -/

namespace Matrix

open WithLp

section ConstraintSets

/-- The real Stiefel matrix set $\{Q \in \mathbb{R}^{m \times n} \mid Q^\top Q = I_n\}$. -/
def stiefelMatrixSet (m n : Type*) [Fintype m] [DecidableEq n] : Set (Matrix m n ℝ) :=
  {Q : Matrix m n ℝ | Q.IsOrthonormalCols}

/-- Definitional expansion of `Matrix.stiefelMatrixSet`. -/
theorem stiefelMatrixSet_def (m n : Type*) [Fintype m] [DecidableEq n] :
    stiefelMatrixSet m n = {Q : Matrix m n ℝ | Q.IsOrthonormalCols} := rfl

/-- Membership criterion for `Matrix.stiefelMatrixSet`. -/
@[simp, grind =]
theorem mem_stiefelMatrixSet_iff {m n : Type*} [Fintype m] [DecidableEq n] {Q : Matrix m n ℝ} :
    Q ∈ stiefelMatrixSet m n ↔ Q.IsOrthonormalCols := Iff.rfl

/-- Unit-column-norm matrices $\{B \mid \forall j, \sum_i B_{ij}^2 = 1\}$. -/
def unitColNormSet (m n : Type*) [Fintype m] : Set (Matrix m n ℝ) :=
  {B : Matrix m n ℝ | ∀ j : n, ∑ i : m, (B i j) ^ 2 = 1}

/-- Definitional expansion of `Matrix.unitColNormSet`. -/
theorem unitColNormSet_def (m n : Type*) [Fintype m] :
    unitColNormSet m n = {B : Matrix m n ℝ | ∀ j : n, ∑ i : m, (B i j) ^ 2 = 1} := rfl

/-- Membership criterion for `Matrix.unitColNormSet`. -/
@[simp, grind =]
theorem mem_unitColNormSet_iff {m n : Type*} [Fintype m] {B : Matrix m n ℝ} :
    B ∈ unitColNormSet m n ↔ ∀ j : n, ∑ i : m, (B i j) ^ 2 = 1 := Iff.rfl

/-- Equivalent Euclidean column-norm characterization of `Matrix.unitColNormSet`. -/
theorem mem_unitColNormSet_iff_norm_col {m n : Type*} [Fintype m] {B : Matrix m n ℝ} :
    B ∈ unitColNormSet m n ↔ ∀ j : n, ‖(toLp 2 (B.col j) : EuclideanSpace ℝ m)‖ = 1 :=
  forall_congr' fun j ↦ by
    have hsq : ‖(toLp 2 (B.col j) : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i : m, (B i j) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq _
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (toLp 2 (B.col j) : EuclideanSpace ℝ m)],
      fun h ↦ by rw [← hsq, h, one_pow]⟩

/-- Every matrix in `Matrix.stiefelMatrixSet` has unit column norms. -/
theorem stiefelMatrixSet_subset_unitColNormSet (m n : Type*) [Fintype m] [DecidableEq n] :
    stiefelMatrixSet m n ⊆ unitColNormSet m n := fun Q hQ j ↦ by
  simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun (isOrthonormalCols_iff.mp hQ) j) j

/-- Column-$\ell_0$ sparse matrices $\{B \mid \forall j, \|B_{:, j}\|_0 \le \tau\}$. -/
def l0SparseColSet (τ : ℕ) (m n : Type*) [Fintype m] : Set (Matrix m n ℝ) :=
  {B : Matrix m n ℝ | ∀ j : n, EuclideanSpace.l0Norm (toLp 2 (B.col j)) ≤ τ}

/-- Definitional expansion of `Matrix.l0SparseColSet`. -/
theorem l0SparseColSet_def (τ : ℕ) (m n : Type*) [Fintype m] :
    l0SparseColSet τ m n =
      {B : Matrix m n ℝ | ∀ j : n, EuclideanSpace.l0Norm (toLp 2 (B.col j)) ≤ τ} := rfl

/-- Membership criterion for `Matrix.l0SparseColSet`. -/
@[simp, grind =]
theorem mem_l0SparseColSet_iff {τ : ℕ} {m n : Type*} [Fintype m] {B : Matrix m n ℝ} :
    B ∈ l0SparseColSet τ m n ↔ ∀ j : n, EuclideanSpace.l0Norm (toLp 2 (B.col j)) ≤ τ := Iff.rfl

/-- Equivalent finite-support characterization of `Matrix.l0SparseColSet`. -/
theorem mem_l0SparseColSet_iff_exists_finset {τ : ℕ} {m n : Type*} [Fintype m] {B : Matrix m n ℝ} :
    B ∈ l0SparseColSet τ m n ↔
      ∀ j : n, ∃ S : Finset m, S.card ≤ τ ∧ ∀ i : m, i ∉ S → B i j = 0 := by
  classical
  refine forall_congr' fun j ↦ ⟨fun h ↦ ⟨Finset.univ.filter (B · j ≠ 0), ?_, fun i hi ↦ ?_⟩,
    fun ⟨S, hS, hzero⟩ ↦ (Finset.card_le_card fun i hi ↦ ?_).trans hS⟩
  · exact (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans h
  · by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  · by_contra hiS; exact (Finset.mem_filter.mp hi).2 (hzero i hiS)

/-- The zero matrix belongs to `Matrix.l0SparseColSet` for every threshold $\tau$. -/
theorem zero_mem_l0SparseColSet (τ : ℕ) (m n : Type*) [Fintype m] :
    (0 : Matrix m n ℝ) ∈ l0SparseColSet τ m n := fun j ↦ by
  rw [show (toLp 2 ((0 : Matrix m n ℝ).col j) : EuclideanSpace ℝ m) = 0 from rfl,
    EuclideanSpace.l0Norm_zero]; exact Nat.zero_le τ

/-- `Matrix.l0SparseColSet` is always nonempty (it contains `0`). -/
theorem l0SparseColSet_nonempty (τ : ℕ) (m n : Type*) [Fintype m] :
    (l0SparseColSet τ m n).Nonempty := ⟨0, zero_mem_l0SparseColSet τ m n⟩

/-- `Matrix.unitColNormSet` is nonempty if and only if $m$ is nonempty or $n$ is empty. -/
theorem unitColNormSet_nonempty_iff (m n : Type*) [Fintype m] :
    (unitColNormSet m n).Nonempty ↔ Nonempty m ∨ IsEmpty n := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨i₀⟩ ↦ ?_) (fun hn ↦ ⟨0, fun j ↦ hn.elim j⟩)⟩
  · by_cases hn : IsEmpty n; · exact Or.inr hn
    left; obtain ⟨j₀⟩ := not_isEmpty_iff.mp hn
    by_contra hm; have := not_nonempty_iff.mp hm; have h1 := hB j₀; simp at h1
  · classical exact ⟨Matrix.of fun i _ ↦ if i = i₀ then 1 else 0, fun j ↦ by simp [ite_pow]⟩

/-- `Matrix.stiefelMatrixSet` is nonempty if and only if $|n| \le |m|$. -/
theorem stiefelMatrixSet_nonempty_iff (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    (stiefelMatrixSet m n).Nonempty ↔ Fintype.card n ≤ Fintype.card m := by
  refine ⟨fun ⟨_, hQ⟩ ↦ hQ.card_le, fun hcard ↦ ?_⟩
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  refine ⟨Matrix.of fun i j ↦ if (em i).val = (en j).val then 1 else 0,
    isOrthonormalCols_iff.mpr <| Matrix.ext fun j₁ j₂ ↦ ?_⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h12 : j₁ = j₂
  · subst h12; let i₀ : m := em.symm ⟨(en j₁).val, lt_of_lt_of_le (en j₁).isLt hcard⟩
    simp only [↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
      have hi : (em i).val ≠ (en j₁).val := fun hv ↦ hne (em.injective (Fin.ext (by simp [i₀, hv])))
      simp [hi]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp [i₀]
  · have hv : (en j₁).val ≠ (en j₂).val := fun hv ↦ h12 (en.injective (Fin.ext hv))
    simp only [h12, ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : (em i).val = (en j₁).val <;> simp [hi, hv]

open scoped Matrix.Norms.Frobenius in
/-- Under the Frobenius norm, every matrix in `Matrix.unitColNormSet` has squared norm $|n|$. -/
theorem frobenius_norm_sq_of_mem_unitColNormSet {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} (hB : B ∈ unitColNormSet m n) : ‖B‖ ^ 2 = Fintype.card n := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  simp [show ∀ j : n, ∑ i : m, B i j * B i j = 1 from fun j ↦ by simpa only [sq] using hB j]

/-- `Matrix.stiefelMatrixSet` is closed. -/
theorem isClosed_stiefelMatrixSet (m n : Type*) [Fintype m] [Finite n] [DecidableEq n] :
    IsClosed (stiefelMatrixSet m n) := by
  have : Fintype n := Fintype.ofFinite n
  rw [show stiefelMatrixSet m n = (fun Q : Matrix m n ℝ ↦ Qᵀ * Q) ⁻¹' {1} by ext Q; simp]
  exact isClosed_singleton.preimage (continuous_id.matrix_transpose.matrix_mul continuous_id)

/-- `Matrix.unitColNormSet` is closed. -/
theorem isClosed_unitColNormSet (m n : Type*) [Fintype m] : IsClosed (unitColNormSet m n) := by
  rw [show unitColNormSet m n =
    ⋂ j : n, (fun B : Matrix m n ℝ ↦ ∑ i : m, (B i j) ^ 2) ⁻¹' {1} by ext B; simp]
  exact isClosed_iInter fun _ ↦ isClosed_singleton.preimage (by fun_prop)

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.unitColNormSet` is compact. -/
theorem isCompact_unitColNormSet (m n : Type*) [Fintype m] [Finite n] :
    IsCompact (unitColNormSet m n) := by
  have : Fintype n := Fintype.ofFinite n
  refine (isCompact_closedBall (0 : Matrix m n ℝ) (Real.sqrt (Fintype.card n))).of_isClosed_subset
    (isClosed_unitColNormSet m n) fun B hB ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg B),
    frobenius_norm_sq_of_mem_unitColNormSet hB]

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.stiefelMatrixSet` is compact. -/
theorem isCompact_stiefelMatrixSet (m n : Type*) [Fintype m] [Finite n] [DecidableEq n] :
    IsCompact (stiefelMatrixSet m n) :=
  (isCompact_unitColNormSet m n).of_isClosed_subset (isClosed_stiefelMatrixSet m n)
    (stiefelMatrixSet_subset_unitColNormSet m n)

/-- `Matrix.l0SparseColSet` is closed. -/
theorem isClosed_l0SparseColSet (τ : ℕ) (m n : Type*) [Fintype m] :
    IsClosed (l0SparseColSet τ m n) := by
  rw [show l0SparseColSet τ m n = ⋂ j : n, ⋃ S ∈ {S : Finset m | S.card ≤ τ},
      ⋂ i ∈ {i : m | i ∉ S}, (fun B : Matrix m n ℝ ↦ B i j) ⁻¹' {0} by
    ext B; rw [mem_l0SparseColSet_iff_exists_finset]; simp]
  exact isClosed_iInter fun _ ↦ Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ ↦
    isClosed_biInter fun _ _ ↦ isClosed_singleton.preimage (by fun_prop)

/-- `Matrix.stiefelMatrixSet` is semialgebraic in the coordinate space `m × n → ℝ`. -/
theorem isSemialgebraic_stiefelMatrixSet (m n : Type*) [Fintype m] [Finite n] [DecidableEq n] :
    TauCeti.IsSemialgebraic
      {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ stiefelMatrixSet m n} := by
  rw [show {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ stiefelMatrixSet m n} =
      ⋂ j₁ : n, ⋂ j₂ : n, {x : m × n → ℝ | MvPolynomial.eval x
        ((∑ i : m, MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) -
          MvPolynomial.C (if j₁ = j₂ then (1 : ℝ) else 0)) = 0} by
    ext x; simp only [Set.mem_ofPred_eq, mem_stiefelMatrixSet_iff, isOrthonormalCols_iff,
      Set.mem_iInter, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_eq_zero]
    exact ⟨fun h j₁ j₂ ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply, Function.curry] using
          congr_fun (congr_fun h j₁) j₂,
      fun h ↦ Matrix.ext fun j₁ j₂ ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply, Function.curry] using h j₁ j₂⟩]
  exact TauCeti.IsSemialgebraic.iInter fun _ ↦
    TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _

/-- `Matrix.unitColNormSet` is semialgebraic in the coordinate space `m × n → ℝ`. -/
theorem isSemialgebraic_unitColNormSet (m n : Type*) [Fintype m] [Finite n] :
    TauCeti.IsSemialgebraic
      {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ unitColNormSet m n} := by
  rw [show {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ unitColNormSet m n} =
    ⋂ j : n, {x : m × n → ℝ | MvPolynomial.eval x
      ((∑ i : m, (MvPolynomial.X (i, j) : MvPolynomial (m × n) ℝ) ^ 2) - 1) = 0} by
    ext x; simp [Function.curry, sub_eq_zero]]
  exact TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _

/-- `Matrix.l0SparseColSet` is semialgebraic in the coordinate space `m × n → ℝ`. -/
theorem isSemialgebraic_l0SparseColSet (τ : ℕ) (m n : Type*) [Fintype m] [Finite n] :
    TauCeti.IsSemialgebraic
      {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ l0SparseColSet τ m n} := by
  rw [show {x : m × n → ℝ | Matrix.of (Function.curry x) ∈ l0SparseColSet τ m n} =
      ⋂ j : n, ⋃ S ∈ {S : Finset m | S.card ≤ τ}, ⋂ i ∈ {i : m | i ∉ S},
        {x : m × n → ℝ | MvPolynomial.eval x
          (MvPolynomial.X (i, j) : MvPolynomial (m × n) ℝ) = 0} by
    ext x; simp only [Set.mem_ofPred_eq, mem_l0SparseColSet_iff_exists_finset, Set.mem_iInter,
      Set.mem_iUnion, MvPolynomial.eval_X, Matrix.of_apply, Function.curry_apply, exists_prop]]
  exact TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.biUnion (Set.toFinite _)
    fun _ _ ↦ TauCeti.IsSemialgebraic.biInter (Set.toFinite _) fun _ _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _

end ConstraintSets

/-! ### 3. Closed-form Frobenius metric projections -/

section StiefelProjection

open scoped Matrix.Norms.Frobenius

private lemma norm_col_eq_one_of_isOrthonormalCols {m r : Type*} [Fintype m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (k : r) :
    ‖(toLp 2 (U.col k) : EuclideanSpace ℝ m)‖ = 1 :=
  (mem_unitColNormSet_iff_norm_col.mp (stiefelMatrixSet_subset_unitColNormSet m r hU)) k

private lemma mul_transpose_mem_stiefel {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq n]
    [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : U.IsOrthonormalCols) (hVVt : V * Vᵀ = 1) : U * Vᵀ ∈ stiefelMatrixSet m n := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]

private lemma norm_toLp_mulVec_of_isOrthonormalCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℝ} (hB : B.IsOrthonormalCols) (v : n → ℝ) :
    ‖(toLp 2 (B *ᵥ v) : EuclideanSpace ℝ m)‖ = ‖(toLp 2 v : EuclideanSpace ℝ n)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ i : m, (B *ᵥ v) i ^ 2 = ∑ j : n, v j ^ 2
  have h1 : ∑ i : m, (B *ᵥ v) i ^ 2 = ∑ j₁ : n, ∑ j₂ : n, v j₁ * v j₂ * (Bᵀ * B) j₁ j₂ := by
    simp only [sq, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, isOrthonormalCols_iff.mp hB]; simp [Matrix.one_apply, sq]

/-- Frobenius-norm-to-trace reduction on `Matrix.unitColNormSet`:
$\|A - B\|_F^2 = \|A\|_F^2 - 2\,\mathrm{tr}(B^\top A) + |n|$. -/
theorem frobenius_dist_sq_eq_of_unitColNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B ∈ unitColNormSet m n) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * Matrix.trace (Bᵀ * A) + Fintype.card n := by
  rw [norm_sub_sq_real, real_inner_comm B A,
    show ⟪B, A⟫_ℝ = (Bᵀ * A).trace by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        frobenius_inner_eq_trace_conjTranspose_mul B A,
    frobenius_norm_sq_of_mem_unitColNormSet hB]

/-- Frobenius-norm-to-trace reduction specialized to `Matrix.stiefelMatrixSet`. -/
theorem frobenius_dist_sq_eq_of_stiefelMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B ∈ stiefelMatrixSet m n) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * Matrix.trace (Bᵀ * A) + Fintype.card n :=
  frobenius_dist_sq_eq_of_unitColNorm A (stiefelMatrixSet_subset_unitColNormSet m n hB)

private lemma trace_transpose_mul_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {A B : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    Matrix.trace (Bᵀ * A) =
      ∑ k : r, σ k * ⟪(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℝ m),
        (toLp 2 (U.col k) : EuclideanSpace ℝ m)⟫_ℝ := by
  rw [hA, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ,
    Matrix.trace_mul_comm (Bᵀ * U * diagonal σ) Vᵀ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
  calc ∑ j : n, V j k * ∑ x : r, (∑ i : m, B i j * U i x) * diagonal σ x k
      = ∑ j : n, V j k * ((∑ i : m, B i j * U i k) * σ k) :=
        Finset.sum_congr rfl fun j _ ↦ congrArg (V j k * ·) (by
          simpa [Matrix.mul_apply] using
            show ((Bᵀ * U) * diagonal σ) j k = (∑ i : m, B i j * U i k) * σ k by
              rw [Matrix.mul_diagonal]; simp [Matrix.mul_apply])
    _ = ∑ i : m, σ k * (U.col k i * (B *ᵥ V.col k) i) := by
        simp_rw [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Von Neumann trace bound along a thin SVD**: $\mathrm{tr}(B^\top A) \le \sum_k \sigma_k$
for every $B \in \Theta_{m, n}$. -/
theorem trace_transpose_mul_le_sum_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    {σ : r → ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hσ : ∀ k, 0 ≤ σ k)
    (hA : A = U * Matrix.diagonal σ * Vᵀ) (hB : B ∈ stiefelMatrixSet m n) :
    Matrix.trace (Bᵀ * A) ≤ ∑ k : r, σ k := by
  rw [trace_transpose_mul_of_thinSVD hA]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hσ k)
    ((real_inner_le_norm _ _).trans_eq (by
      rw [norm_toLp_mulVec_of_isOrthonormalCols hB, norm_col_eq_one_of_isOrthonormalCols hV,
        norm_col_eq_one_of_isOrthonormalCols hU, mul_one]))

/-- Squared Frobenius distance gap $\|A - B\|_F^2 - \|A - U V^\top\|_F^2$ along a thin SVD. -/
theorem frobenius_dist_sq_sub_mul_transpose_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    {σ : r → ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hVVt : V * Vᵀ = 1)
    (hA : A = U * Matrix.diagonal σ * Vᵀ) (hB : B ∈ stiefelMatrixSet m n) :
    ‖A - B‖ ^ 2 - ‖A - U * Vᵀ‖ ^ 2 =
      ∑ k : r, σ k * ‖(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℝ m) -
        (toLp 2 (U.col k) : EuclideanSpace ℝ m)‖ ^ 2 := by
  have htrUV : Matrix.trace ((U * Vᵀ)ᵀ * A) = ∑ k : r, σ k := by
    have hprod : (U * Vᵀ)ᵀ * A = V * diagonal σ * Vᵀ := by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (V * diagonal σ) Vᵀ, ← Matrix.mul_assoc Vᵀ,
      isOrthonormalCols_iff.mp hV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [frobenius_dist_sq_eq_of_stiefelMatrixSet A hB,
    frobenius_dist_sq_eq_of_stiefelMatrixSet A (mul_transpose_mem_stiefel hU hVVt), htrUV,
    trace_transpose_mul_of_thinSVD hA]
  have hrhs : ∑ k : r, σ k * ‖(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℝ m) -
      (toLp 2 (U.col k) : EuclideanSpace ℝ m)‖ ^ 2 =
      2 * (∑ k : r, σ k) - 2 * ∑ k : r, σ k *
        ⟪(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℝ m),
          (toLp 2 (U.col k) : EuclideanSpace ℝ m)⟫_ℝ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_sub_sq_real, norm_toLp_mulVec_of_isOrthonormalCols hB,
      norm_col_eq_one_of_isOrthonormalCols hV, norm_col_eq_one_of_isOrthonormalCols hU]; ring
  linarith

/-- Thin-SVD projection attainment: $U V^\top \in P_{\Theta_{m, n}}(A)$. -/
theorem mul_transpose_mem_metricProjSet_stiefelMatrixSet {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {σ : r → ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hVVt : V * Vᵀ = 1) (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    U * Vᵀ ∈ NormedSpace.metricProjSet (stiefelMatrixSet m n) A := by
  have hUV := mul_transpose_mem_stiefel hU hVVt
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨U * Vᵀ, hUV⟩]
  refine ⟨hUV, fun B hB ↦ ?_⟩; rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp (by
    rw [frobenius_dist_sq_sub_mul_transpose_eq hU hV hVVt hA hB]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hσ k) (sq_nonneg _)))

/-- Characterization of $P_{\Theta_{m, n}}(A)$ along a thin SVD. -/
theorem mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {σ : r → ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hVVt : V * Vᵀ = 1) (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    B ∈ NormedSpace.metricProjSet (stiefelMatrixSet m n) A ↔
      B ∈ stiefelMatrixSet m n ∧ ∀ k : r, 0 < σ k → B *ᵥ V.col k = U.col k := by
  have hUV := mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt hσ hA
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨U * Vᵀ, hUV.1⟩] at hUV ⊢
  refine ⟨fun ⟨hB, hle⟩ ↦ ⟨hB, fun k hk ↦ ?_⟩, fun ⟨hB, hact⟩ ↦ ⟨hB, fun Z hZ ↦ ?_⟩⟩
  · have hnorm : ‖A - B‖ = ‖A - U * Vᵀ‖ :=
      le_antisymm (by simpa [dist_eq_norm] using hle _ hUV.1)
        (by simpa [dist_eq_norm] using hUV.2 B hB)
    have hgap := frobenius_dist_sq_sub_mul_transpose_eq hU hV hVVt hA hB
    rw [hnorm, sub_self] at hgap
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hσ j) (sq_nonneg _)).mp hgap.symm k (Finset.mem_univ k)) with hσ0 | hsq0
    · linarith
    · exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
  · have hzero : ‖A - B‖ ^ 2 - ‖A - U * Vᵀ‖ ^ 2 = 0 := by
      rw [frobenius_dist_sq_sub_mul_transpose_eq hU hV hVVt hA hB]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : 0 < σ k <;> [simp [hact k hk]; simp [le_antisymm (not_lt.mp hk) (hσ k)]]
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hzero)
    simpa only [dist_eq_norm, hnorm] using hUV.2 Z hZ

/-- Existence of a thin SVD $A = U\,\mathrm{diag}(\sigma)\,V^\top$ with $V V^\top = I_n$ and
$\sigma_k = \sigma_k(A) \ge 0$ whenever $|n| \le |m|$. -/
theorem exists_thinSVD_of_card_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n ≤ Fintype.card m) (A : Matrix m n ℝ) :
    ∃ (U : Matrix m (Fin (Fintype.card n)) ℝ) (V : Matrix n (Fin (Fintype.card n)) ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧
        A = U * Matrix.diagonal (fun k : Fin (Fintype.card n) ↦
          A.toEuclideanLin.singularValues k) * Vᵀ ∧
        ∀ k : Fin (Fintype.card n), 0 < A.toEuclideanLin.singularValues k →
          (toLp 2 (U.col k) : EuclideanSpace ℝ m) =
            A.toEuclideanLin.polarFactor (toLp 2 (V.col k)) := by
  let T := A.toEuclideanLin; let σ : Fin (Fintype.card n) → ℝ := fun k ↦ T.singularValues k
  let v := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  obtain ⟨w₀, hw₀⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let w := w₀.reindex (finCongr finrank_euclideanSpace)
  let emb : Fin (Fintype.card n) ↪ Fin (Fintype.card m) :=
    ⟨fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let U : Matrix m (Fin (Fintype.card n)) ℝ := Matrix.of fun i k ↦ (w (emb k)).ofLp i
  let V : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun j k ↦ (v k).ofLp j
  have hU_orth : U.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
    have h := (orthonormal_iff_ite.mp w.orthonormal) (emb k₁) (emb k₂); rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, RCLike.inner_apply, mul_comm,
      emb.injective.eq_iff] using h
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
    have h := (orthonormal_iff_ite.mp v.orthonormal) k₁ k₂; rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, V, RCLike.inner_apply, mul_comm] using h
  have hVVt : V * Vᵀ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := v.sum_inner_mul_inner (EuclideanSpace.single j₁ (1 : ℝ))
      (EuclideanSpace.single j₂ (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.single_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, V, mul_comm, eq_comm] using h
  have hv_eq : ∀ k : Fin (Fintype.card n),
      v k = T.rightSingularBasis ⟨k.val, by simp [finrank_euclideanSpace]⟩ := fun k ↦ by
    simp only [v, OrthonormalBasis.reindex_apply, finCongr_symm]
    exact congrArg T.rightSingularBasis (Fin.ext rfl)
  have hTv : ∀ k : Fin (Fintype.card n), T (v k) = σ k • w (emb k) := fun k ↦ by
    rw [hv_eq k, T.apply_rightSingularBasis ⟨k.val, by simp [finrank_euclideanSpace]⟩]
    by_cases hσ0 : σ k = 0; · simp [σ, hσ0]
    have hw_eq : w (emb k) = w₀ ⟨k.val, by simp [finrank_euclideanSpace]; omega⟩ := by
      simp only [w, emb, OrthonormalBasis.reindex_apply, finCongr_symm]
      exact congrArg w₀ (Fin.ext rfl)
    rw [hw_eq, hw₀ ⟨k.val, by simp [finrank_euclideanSpace]⟩ _ rfl hσ0]; rfl
  have hA : A = U * Matrix.diagonal σ * Vᵀ := by
    apply toEuclideanLin.injective; refine v.toBasis.ext fun k ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have hVtv : Vᵀ *ᵥ (v k).ofLp = fun l ↦ if l = k then 1 else 0 := funext fun l ↦ by
      have h := (orthonormal_iff_ite.mp v.orthonormal) l k; rw [PiLp.inner_apply] at h
      simpa [Matrix.mulVec, dotProduct, V, RCLike.inner_apply, mul_comm, eq_comm] using h
    refine (hTv k).trans (Eq.symm ?_); ext i
    change ((U * diagonal σ * Vᵀ) *ᵥ (v k).ofLp) i = σ k * (w (emb k)).ofLp i
    rw [← Matrix.mulVec_mulVec, hVtv]; simp [Matrix.mulVec, dotProduct, U, mul_comm]
  have hpolar : ∀ k : Fin (Fintype.card n), 0 < σ k →
      (toLp 2 (U.col k) : EuclideanSpace ℝ m) = T.polarFactor (toLp 2 (V.col k)) := fun k hk ↦ by
    change w (emb k) = T.polarFactor (v k)
    have hsq' : T.operatorAbs (T.operatorAbs (v k)) = (σ k ^ 2) • v k := by
      change (T.operatorAbs ∘ₗ T.operatorAbs) (v k) = _
      rw [LinearMap.operatorAbs_sq, hv_eq k]; exact T.adjoint_comp_self_rightSingularBasis _
    have habs : T.operatorAbs (v k) = σ k • v k := by
      have hpos := T.isPositive_operatorAbs
      have hself : ⟪T.operatorAbs (v k), T.operatorAbs (v k)⟫_ℝ = σ k ^ 2 := by
        rw [hpos.1 (v k) (T.operatorAbs (v k)), hsq', real_inner_smul_right,
          real_inner_self_eq_norm_sq, v.norm_eq_one, one_pow, mul_one]
      have hcross : ⟪T.operatorAbs (v k), v k⟫_ℝ ≤ σ k :=
        (real_inner_le_norm _ _).trans_eq (by
          rw [v.norm_eq_one, mul_one, ← Real.sqrt_sq (norm_nonneg _),
            ← real_inner_self_eq_norm_sq, hself, Real.sqrt_sq hk.le])
      have hge := hpos.2 (T.operatorAbs (v k) - σ k • v k)
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hsq', hself, real_inner_self_eq_norm_sq, v.norm_eq_one, one_pow,
        mul_one, RCLike.re_to_real] at hge
      rw [real_inner_comm (T.operatorAbs (v k)) (v k)] at hge
      have heq_in : ⟪T.operatorAbs (v k), v k⟫_ℝ = σ k := le_antisymm hcross <| sub_nonneg.mp <|
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2 * σ k ^ 2 *
          (⟪T.operatorAbs (v k), v k⟫_ℝ - σ k)) (by positivity)
      exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (T.operatorAbs (v k)), hself,
          real_inner_smul_right, heq_in, norm_smul, Real.norm_of_nonneg hk.le,
          v.norm_eq_one, mul_one]; ring
    have hpf := T.polarFactor_operatorAbs_apply (v k)
    rw [habs, map_smul, hTv k] at hpf; exact (smul_right_injective _ hk.ne' hpf).symm
  exact ⟨U, V, hU_orth, hV_orth, hVVt, hA, hpolar⟩

/-- When $|n| \le |m|$, every matrix has a Frobenius metric projection onto `stiefelMatrixSet`. -/
theorem metricProjSet_stiefelMatrixSet_nonempty {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n ≤ Fintype.card m) (A : Matrix m n ℝ) :
    (NormedSpace.metricProjSet (stiefelMatrixSet m n) A).Nonempty := by
  obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le hcard A
  exact ⟨U * Vᵀ, mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
    (fun k ↦ A.toEuclideanLin.singularValues_nonneg k) hA⟩

/-- When `A.rank = Fintype.card n`, the Frobenius metric projection onto `stiefelMatrixSet` is
the singleton of the matrix of `A.toEuclideanLin.polarFactor`. -/
theorem metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hrank : A.rank = Fintype.card n) :
    NormedSpace.metricProjSet (stiefelMatrixSet m n) A =
      {toEuclideanLin.symm A.toEuclideanLin.polarFactor} := by
  obtain ⟨U, V, hU, hV, hVVt, hA, hpolar⟩ :=
    exists_thinSVD_of_card_le (hrank ▸ A.rank_le_card_height) A
  have hpos : ∀ k : Fin (Fintype.card n), 0 < A.toEuclideanLin.singularValues k := fun k ↦ by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin, hrank]; exact k.isLt
  have hUV_col : ∀ k : Fin (Fintype.card n), (U * Vᵀ) *ᵥ V.col k = U.col k := fun k ↦ by
    have hVtk : Vᵀ *ᵥ V.col k = Pi.single k 1 := funext fun l ↦ by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congr_fun (congr_fun (isOrthonormalCols_iff.mp hV) l) k
    rw [← Matrix.mulVec_mulVec, hVtk]; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hUV_eq : U * Vᵀ = toEuclideanLin.symm A.toEuclideanLin.polarFactor := by
    apply toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ k : Fin (Fintype.card n), (Vᵀ *ᵥ x.ofLp) k • toLp 2 (V.col k) := by
      ext j; have hj : (V *ᵥ (Vᵀ *ᵥ x.ofLp)) j = x.ofLp j := by
        rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, mul_comm] using hj.symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg ((Vᵀ *ᵥ x.ofLp) k • ·) ?_
    rw [← hpolar k (hpos k)]; exact congrArg (toLp 2) (hUV_col k)
  ext B
  rw [mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD hU hV hVVt (fun k ↦ (hpos k).le) hA,
    Set.mem_singleton_iff, ← hUV_eq]
  refine ⟨fun ⟨_, hact⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨mul_transpose_mem_stiefel hU hVVt, fun k _ ↦ hUV_col k⟩⟩
  have hBV : B * V = U := Matrix.ext fun i k ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hact k (hpos k)) i
  rw [← Matrix.mul_one B, ← hVVt, ← Matrix.mul_assoc, hBV]

/-- When $|n| \le |m|$, the Frobenius metric projection of $A$ onto `stiefelMatrixSet` is unique
if and only if `A.rank = Fintype.card n` (equivalently `A.toEuclideanLin.ker = ⊥`). -/
theorem existsUnique_mem_metricProjSet_stiefelMatrixSet_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n ≤ Fintype.card m) (A : Matrix m n ℝ) :
    (∃! B, B ∈ NormedSpace.metricProjSet (stiefelMatrixSet m n) A) ↔
      A.rank = Fintype.card n := by
  refine ⟨fun ⟨_, _, huniq⟩ ↦ ?_, fun hrank ↦ ?_⟩
  · obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le hcard A
    let σ : Fin (Fintype.card n) → ℝ := fun k ↦ A.toEuclideanLin.singularValues k
    by_contra hne
    let k₀ : Fin (Fintype.card n) := ⟨A.rank, lt_of_le_of_ne A.rank_le_card_width hne⟩
    have hσ0 : σ k₀ = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin]
    let s : Fin (Fintype.card n) → ℝ := fun k ↦ if k = k₀ then -1 else 1
    let U' : Matrix m (Fin (Fintype.card n)) ℝ := U * Matrix.diagonal s
    have hU' : U'.IsOrthonormalCols := by
      have hs_sq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        by_cases hij : i = j
        · subst hij; by_cases hik : i = k₀ <;> simp [s, hik]
        · simp [hij]
      rw [isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul, hs_sq]
    have hA' : A = U' * Matrix.diagonal σ * Vᵀ := by
      have hds : Matrix.diagonal s * Matrix.diagonal σ = Matrix.diagonal σ := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k
        by_cases hk : k = k₀
        · subst hk; simp [s, hσ0]
        · simp [s, hk]
      calc A = U * (Matrix.diagonal s * Matrix.diagonal σ) * Vᵀ := by rw [hds, ← hA]
        _ = U' * Matrix.diagonal σ * Vᵀ := by simp only [U', Matrix.mul_assoc]
    have heq : U' * Vᵀ = U * Vᵀ :=
      (huniq _ (mul_transpose_mem_metricProjSet_stiefelMatrixSet hU' hV hVVt
        (fun k ↦ A.toEuclideanLin.singularValues_nonneg k) hA')).trans
      (huniq _ (mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
        (fun k ↦ A.toEuclideanLin.singularValues_nonneg k) hA)).symm
    have hUeq : U' = U := by
      simpa only [Matrix.mul_assoc, isOrthonormalCols_iff.mp hV, Matrix.mul_one] using
        congrArg (· * V) heq
    have hcol0 : ∀ i : m, U i k₀ = 0 := fun i ↦ by
      have hi := congr_fun (congr_fun hUeq i) k₀
      simp only [U', Matrix.mul_diagonal, s, ↓reduceIte] at hi; linarith
    have hdiag := congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) k₀) k₀
    simp [Matrix.mul_apply, hcol0] at hdiag
  · rw [metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank]
    exact ⟨_, Set.mem_singleton _, fun _ hB ↦ hB⟩

/-- Equivalence `A.rank = Fintype.card n ↔ LinearMap.ker A.toEuclideanLin = ⊥`. -/
theorem rank_eq_card_iff_ker_toEuclideanLin_eq_bot {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : A.rank = Fintype.card n ↔ LinearMap.ker A.toEuclideanLin = ⊥ := by
  have h := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [← A.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at h
  rw [← Submodule.finrank_eq_zero]; omega

/-- $2 \times 2$ witness at $A = 0$: both $I_2$ and $-I_2$ project onto `stiefelMatrixSet`. -/
theorem not_existsUnique_mem_metricProjSet_stiefelMatrixSet_zero_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        NormedSpace.metricProjSet (stiefelMatrixSet (Fin 2) (Fin 2)) 0 ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        NormedSpace.metricProjSet (stiefelMatrixSet (Fin 2) (Fin 2)) 0 ∧
      ¬ ∃! B, B ∈ NormedSpace.metricProjSet (stiefelMatrixSet (Fin 2) (Fin 2)) 0 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelMatrixSet (Fin 2) (Fin 2) :=
    isOrthonormalCols_one
  have hm1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]; simp
  have hmem : ∀ Q ∈ stiefelMatrixSet (Fin 2) (Fin 2),
      Q ∈ NormedSpace.metricProjSet (stiefelMatrixSet (Fin 2) (Fin 2)) 0 := fun Q hQ ↦
    (NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨1, h1⟩).mpr ⟨hQ, fun Z hZ ↦ by
      rw [dist_eq_norm, dist_eq_norm, zero_sub, zero_sub, norm_neg, norm_neg]
      exact le_of_eq <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
        (frobenius_norm_sq_of_mem_unitColNormSet
          (stiefelMatrixSet_subset_unitColNormSet _ _ hQ)).trans
        (frobenius_norm_sq_of_mem_unitColNormSet
          (stiefelMatrixSet_subset_unitColNormSet _ _ hZ)).symm⟩
  refine ⟨hmem 1 h1, hmem (-1) hm1, fun ⟨_, _, huniq⟩ ↦ ?_⟩
  have h00 := congr_fun (congr_fun
    ((huniq 1 (hmem 1 h1)).trans (huniq (-1) (hmem (-1) hm1)).symm) 0) 0
  simp at h00; linarith

end StiefelProjection

section UnitColNormProjection

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖(toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]

private lemma norm_eq_one_of_sum_sq {m : Type*} [Fintype m] {b : m → ℝ}
    (hb : ∑ i : m, b i ^ 2 = 1) : ‖(toLp 2 b : EuclideanSpace ℝ m)‖ = 1 :=
  have h : ‖(toLp 2 b : EuclideanSpace ℝ m)‖ ^ 2 = 1 := (EuclideanSpace.real_norm_sq_eq _).trans hb
  by nlinarith [norm_nonneg (toLp 2 b : EuclideanSpace ℝ m)]

private lemma col_norm_sub_unit_sq {m : Type*} [Fintype m] (a b : m → ℝ)
    (hb : ∑ i : m, b i ^ 2 = 1) :
    ‖(toLp 2 (a - b) : EuclideanSpace ℝ m)‖ ^ 2 =
      (‖(toLp 2 a : EuclideanSpace ℝ m)‖ - 1) ^ 2 +
        2 * (‖(toLp 2 a : EuclideanSpace ℝ m)‖ - ∑ i : m, b i * a i) := by
  have ha2 : ‖(toLp 2 a : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i : m, a i ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hab : ‖(toLp 2 (a - b) : EuclideanSpace ℝ m)‖ ^ 2 =
      (∑ i : m, a i ^ 2) - 2 * (∑ i : m, b i * a i) + ∑ i : m, b i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [Pi.sub_apply, show ∀ i, (a i - b i) ^ 2 = a i ^ 2 - 2 * (b i * a i) + b i ^ 2 from
      fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hab, ← ha2, hb]; ring

private lemma col_inner_le_norm_of_unit {m : Type*} [Fintype m] (a b : m → ℝ)
    (hb : ∑ i : m, b i ^ 2 = 1) :
    ∑ i : m, b i * a i ≤ ‖(toLp 2 a : EuclideanSpace ℝ m)‖ := by
  have hcs := real_inner_le_norm (toLp 2 b : EuclideanSpace ℝ m) (toLp 2 a : EuclideanSpace ℝ m)
  rw [norm_eq_one_of_sum_sq hb, one_mul, PiLp.inner_apply] at hcs
  simpa [RCLike.inner_apply, mul_comm] using hcs

private lemma col_inner_eq_norm_iff_smul_eq {m : Type*} [Fintype m] (a b : m → ℝ)
    (hb : ∑ i : m, b i ^ 2 = 1) :
    ∑ i : m, b i * a i = ‖(toLp 2 a : EuclideanSpace ℝ m)‖ ↔
      ‖(toLp 2 a : EuclideanSpace ℝ m)‖ • b = a := by
  set ra := ‖(toLp 2 a : EuclideanSpace ℝ m)‖
  have hid : ‖ra • (toLp 2 b : EuclideanSpace ℝ m) - (toLp 2 a : EuclideanSpace ℝ m)‖ ^ 2 =
      2 * ra * (ra - ∑ i : m, b i * a i) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_one_of_sum_sq hb,
      mul_one, real_inner_smul_left, PiLp.inner_apply,
      show ∑ i : m, inner ℝ (b i) (a i) = ∑ i : m, b i * a i by simp [RCLike.inner_apply, mul_comm]]
    ring
  by_cases ha0 : a = 0; · subst ha0; simp [ra]
  have hra_pos : 0 < ra := norm_pos_iff.mpr fun hlp ↦ ha0 (congrArg WithLp.ofLp hlp)
  exact ⟨fun heq ↦ by
      rw [heq, sub_self, mul_zero] at hid
      exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hid))),
    fun hsmul ↦ by
      rw [show ra • (toLp 2 b : EuclideanSpace ℝ m) = toLp 2 a from congrArg (toLp 2) hsmul,
        sub_self, norm_zero, zero_pow two_ne_zero] at hid; nlinarith⟩

/-- Columnwise characterization of `NormedSpace.metricProjSet (unitColNormSet m n) A`. -/
theorem mem_metricProjSet_unitColNormSet_iff {m n : Type*} [Fintype m] [Nonempty m] [Fintype n]
    {A B : Matrix m n ℝ} :
    B ∈ NormedSpace.metricProjSet (unitColNormSet m n) A ↔
      B ∈ unitColNormSet m n ∧
        ∀ j : n, ∑ i : m, B i j * A i j = ‖(toLp 2 (A.col j) : EuclideanSpace ℝ m)‖ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›; let r : n → ℝ := fun j ↦ ‖(toLp 2 (A.col j) : EuclideanSpace ℝ m)‖
  let B₀ : Matrix m n ℝ := Matrix.of fun i j ↦
    if A.col j = 0 then (if i = i₀ then 1 else 0) else (r j)⁻¹ * A i j
  have hcol : ∀ j : n, A.col j ≠ 0 → 0 < r j ∧ ∑ i : m, A i j ^ 2 = r j ^ 2 := fun j hj ↦
    ⟨norm_pos_iff.mpr fun hlp ↦ hj (congrArg WithLp.ofLp hlp),
      by rw [EuclideanSpace.real_norm_sq_eq]; rfl⟩
  have hB₀_mem : B₀ ∈ unitColNormSet m n := fun j ↦ by
    by_cases hj : A.col j = 0; · simp [B₀, hj, ite_pow]
    obtain ⟨hpos, ha2⟩ := hcol j hj
    simp only [B₀, Matrix.of_apply, hj, ↓reduceIte, mul_pow, ← Finset.mul_sum, ha2]
    field_simp [hpos.ne']
  have hB₀_align : ∀ j : n, ∑ i : m, B₀ i j * A i j = r j := fun j ↦ by
    by_cases hj : A.col j = 0; · simp [r, hj, show ∀ i, A i j = 0 from fun i ↦ congr_fun hj i]
    obtain ⟨hpos, ha2⟩ := hcol j hj
    simp only [B₀, Matrix.of_apply, hj, ↓reduceIte, mul_assoc, ← Finset.mul_sum, ← sq, ha2]
    field_simp [hpos.ne']
  have hsq_eq : ∀ Z ∈ unitColNormSet m n, ‖A - Z‖ ^ 2 =
      (∑ j : n, (r j - 1) ^ 2) + ∑ j : n, 2 * (r j - ∑ i : m, Z i j * A i j) := fun Z hZ ↦ by
    rw [frobenius_norm_sq_eq_sum_col, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ col_norm_sub_unit_sq (A.col j) (Z.col j) (hZ j)
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨B₀, hB₀_mem⟩]
  refine ⟨fun ⟨hB_mem, hle⟩ ↦ ⟨hB_mem, fun j ↦ ?_⟩, fun ⟨hB_mem, halign⟩ ↦ ⟨hB_mem, fun Z hZ ↦ ?_⟩⟩
  · have hsq_le : ‖A - B‖ ^ 2 ≤ ‖A - B₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hle B₀ hB₀_mem) 2
    have h0 : ∑ j' : n, 2 * (r j' - ∑ i : m, B₀ i j' * A i j') = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by simp [hB₀_align j']
    rw [hsq_eq B hB_mem, hsq_eq B₀ hB₀_mem, h0, add_zero] at hsq_le
    have hnn : ∀ j' : n, 0 ≤ 2 * (r j' - ∑ i : m, B i j' * A i j') := fun j' ↦
      mul_nonneg zero_le_two
        (sub_nonneg.mpr (col_inner_le_norm_of_unit (A.col j') (B.col j') (hB_mem j')))
    have hsum0 : ∑ j' : n, 2 * (r j' - ∑ i : m, B i j' * A i j') = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j' _ ↦ hnn j')
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn j').mp hsum0 j (Finset.mem_univ j)]
  · rw [dist_eq_norm, dist_eq_norm]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h0 : ∑ j : n, 2 * (r j - ∑ i : m, B i j * A i j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [r, halign j]
    rw [hsq_eq B hB_mem, hsq_eq Z hZ, h0, add_zero]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun j _ ↦
      mul_nonneg zero_le_two (sub_nonneg.mpr (col_inner_le_norm_of_unit (A.col j) (Z.col j) (hZ j)))

/-- Closed-form column normalization when every column of $A$ is nonzero. -/
theorem metricProjSet_unitColNormSet_eq_singleton_mul_diagonal {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hA : ∀ j : n, A.col j ≠ 0) :
    NormedSpace.metricProjSet (unitColNormSet m n) A =
      {A * Matrix.diagonal fun j ↦ (‖(toLp 2 (A.col j) : EuclideanSpace ℝ m)‖)⁻¹} := by
  let r : n → ℝ := fun j ↦ ‖(toLp 2 (A.col j) : EuclideanSpace ℝ m)‖
  by_cases hn : IsEmpty n
  · ext B; rw [show B = A * Matrix.diagonal fun j ↦ (r j)⁻¹ from Matrix.ext fun _ j ↦ hn.elim j,
      Set.mem_singleton_iff, eq_self_iff_true, iff_true,
      NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨0, fun j ↦ hn.elim j⟩]
    exact ⟨fun j ↦ hn.elim j, fun Z _ ↦ by
      rw [show A * Matrix.diagonal (fun j ↦ (r j)⁻¹) = Z from Matrix.ext fun _ j ↦ hn.elim j]⟩
  · obtain ⟨j₀⟩ := not_isEmpty_iff.mp hn
    have : Nonempty m := by
      by_contra hm; exact hA j₀ (funext fun i ↦ (not_nonempty_iff.mp hm).elim i)
    have hcol : ∀ j : n, 0 < r j ∧ ∑ i : m, A i j ^ 2 = r j ^ 2 := fun j ↦
      ⟨norm_pos_iff.mpr fun hlp ↦ hA j (congrArg WithLp.ofLp hlp),
        by rw [EuclideanSpace.real_norm_sq_eq]; rfl⟩
    dsimp only [r] at hcol
    ext B; rw [mem_metricProjSet_unitColNormSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hB, halign⟩ ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · have hij := congr_fun ((col_inner_eq_norm_iff_smul_eq (A.col j) (B.col j) (hB j)).mp
        (halign j)) i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hij
      rw [Matrix.mul_diagonal, ← hij]; field_simp [(hcol j).1.ne']
    · simp only [Matrix.mul_diagonal, mul_pow, ← Finset.sum_mul, (hcol j).2]
      field_simp [(hcol j).1.ne']
    · simp only [Matrix.mul_diagonal]
      have hsum : ∑ i : m, A i j * (r j)⁻¹ * A i j = (∑ i : m, A i j ^ 2) * (r j)⁻¹ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [r] at hsum; rw [hsum, (hcol j).2]; field_simp [(hcol j).1.ne']

/-- Uniqueness onto `unitColNormSet` holds iff every column of $A$ is nonzero. -/
theorem existsUnique_mem_metricProjSet_unitColNormSet_iff {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] (A : Matrix m n ℝ) :
    (∃! B, B ∈ NormedSpace.metricProjSet (unitColNormSet m n) A) ↔
      ∀ j : n, A.col j ≠ 0 := by
  classical
  refine ⟨fun ⟨B₀, hB₀, huniq⟩ j₀ hj₀ ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty m›; dsimp only at hB₀; rw [mem_metricProjSet_unitColNormSet_iff] at hB₀
    have ha0 : ∀ i, A i j₀ = 0 := fun i ↦ congr_fun hj₀ i
    let mkB : ℝ → Matrix m n ℝ := fun c ↦
      Matrix.of fun i j ↦ if j = j₀ then (if i = i₀ then c else 0) else B₀ i j
    have hmk : ∀ c : ℝ, c ^ 2 = 1 → mkB c ∈ NormedSpace.metricProjSet (unitColNormSet m n) A :=
      fun c hc ↦ mem_metricProjSet_unitColNormSet_iff.mpr
        ⟨fun j ↦ if hj : j = j₀ then by subst hj; simp [mkB, ite_pow, hc]
            else by simpa [mkB, hj] using hB₀.1 j,
         fun j ↦ if hj : j = j₀ then by subst hj; simp [hj₀, ha0]
            else by simpa [mkB, hj] using hB₀.2 j⟩
    have h0 := congr_fun (congr_fun ((huniq (mkB 1) (hmk 1 (by norm_num))).trans
      (huniq (mkB (-1)) (hmk (-1) (by norm_num))).symm) i₀) j₀
    simp [mkB] at h0; linarith
  · rw [metricProjSet_unitColNormSet_eq_singleton_mul_diagonal hA]
    exact ⟨_, Set.mem_singleton _, fun _ hB ↦ hB⟩

/-- $2 \times 2$ zero-column witness for `unitColNormSet`: both $I_2$ and $-I_2$ project $0$. -/
theorem not_existsUnique_mem_metricProjSet_unitColNormSet_zero_fin2 :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        NormedSpace.metricProjSet (unitColNormSet (Fin 2) (Fin 2)) 0 ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        NormedSpace.metricProjSet (unitColNormSet (Fin 2) (Fin 2)) 0 ∧
      ¬ ∃! B, B ∈ NormedSpace.metricProjSet (unitColNormSet (Fin 2) (Fin 2)) 0 := by
  refine ⟨mem_metricProjSet_unitColNormSet_iff.mpr
      ⟨stiefelMatrixSet_subset_unitColNormSet _ _ isOrthonormalCols_one, fun j ↦ by simp⟩,
    mem_metricProjSet_unitColNormSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two], fun j ↦ by simp⟩, ?_⟩
  rw [existsUnique_mem_metricProjSet_unitColNormSet_iff]; push Not; exact ⟨0, rfl⟩

end UnitColNormProjection

section SparseColProjection

open scoped Matrix.Norms.Frobenius

/-- Predicate asserting that $S \subseteq m$ has size $\min(\tau, |m|)$ and selects the largest
entries of $v \in \mathbb{R}^m$ in absolute value. -/
def IsTopMagnitudeSupport {m : Type*} [Fintype m] (τ : ℕ) (v : m → ℝ) (S : Finset m) : Prop :=
  S.card = min τ (Fintype.card m) ∧ ∀ i ∈ S, ∀ i' ∉ S, |v i'| ≤ |v i|

/-- Simplification equivalence for `Matrix.IsTopMagnitudeSupport`. -/
@[simp, grind =]
theorem isTopMagnitudeSupport_iff {m : Type*} [Fintype m] {τ : ℕ} {v : m → ℝ} {S : Finset m} :
    IsTopMagnitudeSupport τ v S ↔
      S.card = min τ (Fintype.card m) ∧ ∀ i ∈ S, ∀ i' ∉ S, |v i'| ≤ |v i| := Iff.rfl

/-- Non-vacuity positive and negative witnesses for `Matrix.IsTopMagnitudeSupport` on `Fin 2`. -/
theorem exists_isTopMagnitudeSupport_and_not_fin2 :
    (∃ (v : Fin 2 → ℝ) (S : Finset (Fin 2)), IsTopMagnitudeSupport 1 v S) ∧
      (∃ (v : Fin 2 → ℝ) (S : Finset (Fin 2)), ¬ IsTopMagnitudeSupport 1 v S) := by
  let v : Fin 2 → ℝ := ![2, 1]
  refine ⟨⟨v, {0}, by simp, fun i hi i' hi' ↦ ?_⟩, ⟨v, {1}, fun h ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases i' <;> simp_all [v]
  · have hle := h.2 1 (by simp) 0 (by simp); norm_num [v] at hle

/-- Tie-free threshold predicate: $v \in \mathbb{R}^m$ admits a top-$\min(\tau, |m|)$ magnitude
support with no nonzero magnitude tie across its boundary. -/
def IsTieFreeThreshold {m : Type*} [Fintype m] (τ : ℕ) (v : m → ℝ) : Prop :=
  ∃ S : Finset m, IsTopMagnitudeSupport τ v S ∧
    ∀ i ∈ S, ∀ i' ∉ S, |v i'| < |v i| ∨ (v i = 0 ∧ v i' = 0)

/-- Simplification equivalence for `Matrix.IsTieFreeThreshold`. -/
@[simp, grind =]
theorem isTieFreeThreshold_iff {m : Type*} [Fintype m] {τ : ℕ} {v : m → ℝ} :
    IsTieFreeThreshold τ v ↔ ∃ S : Finset m, IsTopMagnitudeSupport τ v S ∧
      ∀ i ∈ S, ∀ i' ∉ S, |v i'| < |v i| ∨ (v i = 0 ∧ v i' = 0) := Iff.rfl

/-- Non-vacuity positive and negative witnesses for `Matrix.IsTieFreeThreshold` on `Fin 2`. -/
theorem exists_isTieFreeThreshold_and_not_fin2 :
    (∃ v : Fin 2 → ℝ, IsTieFreeThreshold 1 v) ∧ (∃ v : Fin 2 → ℝ, ¬ IsTieFreeThreshold 1 v) := by
  refine ⟨⟨![2, 1], {0}, ⟨by simp, fun i hi i' hi' ↦ by fin_cases i <;> fin_cases i' <;> simp_all⟩,
    fun i hi i' hi' ↦ by fin_cases i <;> fin_cases i' <;> simp_all⟩, ⟨![1, 1], ?_⟩⟩
  rintro ⟨S, ⟨hcard, _⟩, hgap⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard)
  fin_cases a
  · have := hgap 0 (by simp) 1 (by simp); norm_num at this
  · have := hgap 1 (by simp) 0 (by simp); norm_num at this

/-- Columnwise support restriction zeroing entries outside $S(j)$ in each column $j$. -/
noncomputable def hardThresholdSupport {m n : Type*} (S : n → Finset m)
    (A : Matrix m n ℝ) : Matrix m n ℝ := by
  classical exact Matrix.of fun i j ↦ if i ∈ S j then A i j else 0

/-- Definitional expansion of `Matrix.hardThresholdSupport`. -/
theorem hardThresholdSupport_def {m n : Type*} (S : n → Finset m) (A : Matrix m n ℝ) :
    hardThresholdSupport S A =
      (by classical exact Matrix.of fun i j ↦ if i ∈ S j then A i j else 0) := rfl

/-- Entrywise evaluation of `Matrix.hardThresholdSupport`. -/
@[simp, grind =]
theorem hardThresholdSupport_apply {m n : Type*} [DecidableEq m] (S : n → Finset m)
    (A : Matrix m n ℝ) (i : m) (j : n) :
    hardThresholdSupport S A i j = if i ∈ S j then A i j else 0 := by
  classical simp [hardThresholdSupport]

private lemma IsTopMagnitudeSupport.sum_sq_ge {m : Type*} [Fintype m] {τ : ℕ} {a : m → ℝ}
    {S : Finset m} (hS : IsTopMagnitudeSupport τ a S) {T : Finset m} (hT : T.card ≤ τ) :
    (∑ i ∈ T, a i ^ 2) ≤ ∑ i ∈ S, a i ^ 2 := by
  classical
  have hT_le_S : T.card ≤ S.card := hS.1 ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T; rw [Finset.inter_comm S T] at h2; omega
  have hsdiff_le : (∑ i' ∈ T \ S, a i' ^ 2) ≤ ∑ i ∈ S \ T, a i ^ 2 := by
    by_cases hemp : (T \ S) = ∅
    · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun i' ↦ a i' ^ 2)
      (Finset.ne_empty_iff_nonempty.mp hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (sq_nonneg (a i₀)) hcard_sdiff)).trans <|
      Finset.card_nsmul_le_sum (S \ T) (fun i ↦ a i ^ 2) (a i₀ ^ 2) fun i hi ↦ by
        rw [← sq_abs (a i₀), ← sq_abs (a i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hS.2 i (Finset.mem_sdiff.mp hi).1 i₀ (Finset.mem_sdiff.mp hi₀).2) 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun i ↦ a i ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun i ↦ a i ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2; linarith

private lemma isTopMagnitudeSupport_of_max_sum_sq {m : Type*} [Fintype m] {τ : ℕ} {a : m → ℝ}
    {S : Finset m} (hcard : S.card = min τ (Fintype.card m))
    (hmax : ∀ T : Finset m, T.card ≤ τ → (∑ i ∈ T, a i ^ 2) ≤ ∑ i ∈ S, a i ^ 2) :
    IsTopMagnitudeSupport τ a S := by
  classical
  refine ⟨hcard, fun i hi i' hi' ↦ ?_⟩
  have hi'_not : i' ∉ S.erase i := fun hm ↦ hi' (Finset.mem_of_mem_erase hm)
  have hle := hmax (insert i' (S.erase i)) (by
    rw [Finset.card_insert_of_notMem hi'_not, Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hcard]; exact min_le_left _ _)
  rw [Finset.sum_insert hi'_not] at hle; have hS := Finset.add_sum_erase S (fun k ↦ a k ^ 2) hi
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs, sq_abs]; linarith)

/-- Every vector $v \in \mathbb{R}^m$ admits a top-$\min(\tau, |m|)$ magnitude support. -/
theorem exists_isTopMagnitudeSupport {m : Type*} [Fintype m] (τ : ℕ) (v : m → ℝ) :
    ∃ S : Finset m, IsTopMagnitudeSupport τ v S := by
  classical
  let r := min τ (Fintype.card m)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (Finset.univ.powersetCard r)
    (fun T ↦ ∑ i ∈ T, v i ^ 2)
    (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact min_le_right _ _))
  refine ⟨S, isTopMagnitudeSupport_of_max_sum_sq
    (Finset.mem_powersetCard.mp hS_mem).2 fun T hT ↦ ?_⟩
  have hTr : T.card ≤ r := le_min hT (Finset.card_le_univ T)
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := r - T.card) (by
    rw [Finset.card_compl]; have : r ≤ Fintype.card m := min_le_right _ _; omega)
  have hdisj : Disjoint T E :=
    Finset.disjoint_left.mpr fun i hiT hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiT
  refine (le_add_of_nonneg_right (Finset.sum_nonneg (s := E) fun i _ ↦ sq_nonneg (v i))).trans ?_
  rw [← Finset.sum_union hdisj]; exact hS_max (T ∪ E) (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega⟩)

/-- Canonical columnwise top-$\tau$ hard-thresholding operator $\mathrm{hard}_\tau(A)$, retaining a
top-$\min(\tau, |m|)$ magnitude support in each column (distinct from the entrywise real-cutoff
operator `Matrix.hardThreshold` in `TauCeti.Analysis.Matrix.HardThreshold`). -/
noncomputable def colHardThreshold {m n : Type*} [Fintype m] (τ : ℕ) (A : Matrix m n ℝ) :
    Matrix m n ℝ :=
  hardThresholdSupport (fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose) A

/-- Definitional expansion of `Matrix.colHardThreshold`. -/
theorem colHardThreshold_def {m n : Type*} [Fintype m] (τ : ℕ) (A : Matrix m n ℝ) :
    colHardThreshold τ A =
      hardThresholdSupport (fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose) A := rfl

private lemma sum_sub_sq_of_support_subset {m : Type*} [Fintype m] (a b : m → ℝ)
    {T : Finset m} (hb : ∀ i : m, i ∉ T → b i = 0) :
    (∑ i : m, (a i - b i) ^ 2) =
      (∑ i ∈ T, (a i - b i) ^ 2) + ((∑ i : m, a i ^ 2) - ∑ i ∈ T, a i ^ 2) := by
  classical
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)
    (fun i ↦ (a i - b i) ^ 2)).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T) (fun i ↦ a i ^ 2)).symm
  rw [show Finset.univ.filter (· ∈ T) = T by ext i; simp] at h1 h2
  have hc : (∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ T), (a i - b i) ^ 2) =
      ∑ i ∈ Finset.univ.filter (fun x ↦ x ∉ T), a i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hb i (Finset.mem_filter.mp hi).2, sub_zero]
  linarith

private lemma pad_max_sum_sq_support {m : Type*} [Fintype m] [DecidableEq m] {τ : ℕ}
    {a : m → ℝ} {S₀ : Finset m} (hcard : S₀.card ≤ τ)
    (hmax : ∀ T : Finset m, T.card ≤ τ → (∑ i ∈ T, a i ^ 2) ≤ ∑ i ∈ S₀, a i ^ 2) :
    ∃ S : Finset m, IsTopMagnitudeSupport τ a S ∧
      ∀ i : m, (if i ∈ S then a i else 0) = (if i ∈ S₀ then a i else 0) := by
  let r := min τ (Fintype.card m)
  have hle_r : S₀.card ≤ r := le_min hcard (Finset.card_le_univ S₀)
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (s := S₀ᶜ) (n := r - S₀.card) (by
    rw [Finset.card_compl]; have : r ≤ Fintype.card m := min_le_right _ _; omega)
  have hdisj : Disjoint S₀ E :=
    Finset.disjoint_left.mpr fun i hiS hiE ↦ (Finset.mem_compl.mp (hE_sub hiE)) hiS
  have hE_zero : ∀ i ∈ E, a i = 0 := fun i hiE ↦ by
    have hlt : S₀.card < r := by
      by_contra hge
      exact Finset.notMem_empty i (Finset.card_eq_zero.mp (by omega : E.card = 0) ▸ hiE)
    have hi_not : i ∉ S₀ := Finset.mem_compl.mp (hE_sub hiE)
    have hle := hmax (insert i S₀) (by
      rw [Finset.card_insert_of_notMem hi_not]; have : r ≤ τ := min_le_left _ _; omega)
    rw [Finset.sum_insert hi_not] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hsum_eq : (∑ i ∈ S₀ ∪ E, a i ^ 2) = ∑ i ∈ S₀, a i ^ 2 := by
    rw [Finset.sum_union hdisj, Finset.sum_eq_zero (s := E) fun i hi ↦ by simp [hE_zero i hi],
      add_zero]
  refine ⟨S₀ ∪ E, isTopMagnitudeSupport_of_max_sum_sq
    (by rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega) (fun T hT ↦ hsum_eq ▸ hmax T hT),
    fun i ↦ by by_cases hiS₀ : i ∈ S₀ <;> by_cases hiE : i ∈ E <;> simp [hiS₀, hiE, hE_zero]⟩

/-- Exact top-$\tau$ magnitude characterization of `NormedSpace.metricProjSet` onto
`Matrix.l0SparseColSet`. -/
theorem mem_metricProjSet_l0SparseColSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {τ : ℕ} {A B : Matrix m n ℝ} :
    B ∈ NormedSpace.metricProjSet (l0SparseColSet τ m n) A ↔
      ∃ S : n → Finset m, (∀ j : n, IsTopMagnitudeSupport τ (A.col j) (S j)) ∧
        B = hardThresholdSupport S A := by
  classical
  let S₀ : n → Finset m := fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose
  have hS₀ : ∀ j : n, IsTopMagnitudeSupport τ (A.col j) (S₀ j) :=
    fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose_spec
  have hS₀_max : ∀ (j : n) {T : Finset m}, T.card ≤ τ →
      (∑ i ∈ T, A i j ^ 2) ≤ ∑ i ∈ S₀ j, A i j ^ 2 := fun j _ hT ↦ (hS₀ j).sum_sq_ge hT
  have hHT_sq : ∀ S : n → Finset m, ‖A - hardThresholdSupport S A‖ ^ 2 =
      ∑ j : n, ((∑ i : m, A i j ^ 2) - ∑ i ∈ S j, A i j ^ 2) := fun S ↦ by
    rw [frobenius_norm_sq_eq_sum_col]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i : m, (A i j - hardThresholdSupport S A i j) ^ 2 = _
    rw [sum_sub_sq_of_support_subset _ _ (T := S j) (fun i hi ↦ by simp [hi]),
      Finset.sum_eq_zero fun i hi ↦ by simp [hi], zero_add]
  have hH_mem : colHardThreshold τ A ∈ l0SparseColSet τ m n :=
    mem_l0SparseColSet_iff_exists_finset.mpr fun j ↦
      ⟨S₀ j, by rw [(hS₀ j).1]; exact min_le_left _ _,
        fun i hi ↦ by simp [colHardThreshold, S₀, hi]⟩
  have hZ_ge : ∀ Z ∈ l0SparseColSet τ m n, ‖A - colHardThreshold τ A‖ ^ 2 ≤ ‖A - Z‖ ^ 2 := by
    intro Z hZ; rw [mem_l0SparseColSet_iff_exists_finset] at hZ
    rw [colHardThreshold_def, hHT_sq, frobenius_norm_sq_eq_sum_col]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨T, hT_card, hT_zero⟩ := hZ j; rw [EuclideanSpace.real_norm_sq_eq]
    change _ ≤ ∑ i : m, (A i j - Z i j) ^ 2; rw [sum_sub_sq_of_support_subset _ _ hT_zero]
    linarith [hS₀_max j hT_card, Finset.sum_nonneg (s := T) fun i _ ↦ sq_nonneg (A i j - Z i j)]
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le (l0SparseColSet_nonempty τ m n)]
  refine ⟨fun ⟨hB_mem, hB_le⟩ ↦ ?_, fun ⟨S, hS, hBeq⟩ ↦ hBeq ▸ ?_⟩
  · have hB_sq_eq : ‖A - B‖ ^ 2 = ‖A - colHardThreshold τ A‖ ^ 2 :=
      le_antisymm (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm] using hB_le _ hH_mem) 2) (hZ_ge B hB_mem)
    rw [mem_l0SparseColSet_iff_exists_finset] at hB_mem; choose S hS_card hS_zero using hB_mem
    have hgap_sum : (∑ j : n, ((∑ i ∈ S j, (A i j - B i j) ^ 2) +
        ((∑ i ∈ S₀ j, A i j ^ 2) - ∑ i ∈ S j, A i j ^ 2))) = 0 := by
      rw [frobenius_norm_sq_eq_sum_col, colHardThreshold_def, hHT_sq] at hB_sq_eq
      have hsub := sub_eq_zero.mpr hB_sq_eq; rw [← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
      rw [EuclideanSpace.real_norm_sq_eq]; change _ = (∑ i : m, (A i j - B i j) ^ 2) - _
      rw [sum_sub_sq_of_support_subset _ _ (hS_zero j)]; ring
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (hS₀_max j (hS_card j)))).mp hgap_sum
    have hS_max : ∀ (j : n) (T : Finset m), T.card ≤ τ →
        (∑ i ∈ T, A i j ^ 2) ≤ ∑ i ∈ S j, A i j ^ 2 := fun j T hT ↦ by
      have hj := hterm_zero j (Finset.mem_univ j)
      have hnn1 : 0 ≤ ∑ i ∈ S j, (A i j - B i j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [show (∑ i ∈ S j, A i j ^ 2) = ∑ i ∈ S₀ j, A i j ^ 2 by linarith [hS₀_max j (hS_card j)]]
      exact hS₀_max j hT
    have hB_eq : B = hardThresholdSupport S A := Matrix.ext fun i j ↦ by
      by_cases hi : i ∈ S j
      · have hj := hterm_zero j (Finset.mem_univ j)
        have hsum_sq0 : (∑ k ∈ S j, (A k j - B k j) ^ 2) = 0 := le_antisymm
          (by linarith [hS₀_max j (hS_card j)]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hki := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq0 i hi
        simp [hi, sub_eq_zero.mp (sq_eq_zero_iff.mp hki)]
      · simp [hi, hS_zero j i hi]
    choose S' hS'_top hS'_eq using fun j ↦ pad_max_sum_sq_support (hS_card j) (hS_max j)
    exact ⟨S', hS'_top, hB_eq.trans <| Matrix.ext fun i j ↦ by
      simpa [hardThresholdSupport_apply] using (hS'_eq j i).symm⟩
  · refine ⟨mem_l0SparseColSet_iff_exists_finset.mpr
      (fun j ↦ ⟨S j, by rw [(hS j).1]; exact min_le_left _ _, fun i hi ↦ by simp [hi]⟩),
      fun Z hZ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsq_eq : ‖A - hardThresholdSupport S A‖ ^ 2 = ‖A - colHardThreshold τ A‖ ^ 2 := by
      rw [hHT_sq, colHardThreshold_def, hHT_sq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq_max : (∑ i ∈ S j, A i j ^ 2) = ∑ i ∈ S₀ j, A i j ^ 2 :=
        le_antisymm (hS₀_max j (by rw [(hS j).1]; exact min_le_left _ _))
          ((hS j).sum_sq_ge (by rw [(hS₀ j).1]; exact min_le_left _ _))
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq_eq.le.trans (hZ_ge Z hZ))

/-- Canonical columnwise hard thresholding belongs to
`NormedSpace.metricProjSet (l0SparseColSet τ m n) A`. -/
theorem colHardThreshold_mem_metricProjSet_l0SparseColSet {m n : Type*} [Fintype m] [Fintype n]
    (τ : ℕ) (A : Matrix m n ℝ) :
    colHardThreshold τ A ∈ NormedSpace.metricProjSet (l0SparseColSet τ m n) A :=
  mem_metricProjSet_l0SparseColSet_iff.mpr
    ⟨fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose,
      fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose_spec, rfl⟩

private lemma IsTieFreeThreshold.ite_eq {m : Type*} [Fintype m] [DecidableEq m]
    {τ : ℕ} {a : m → ℝ} (htie : IsTieFreeThreshold τ a)
    {S₁ S₂ : Finset m} (h₁ : IsTopMagnitudeSupport τ a S₁) (h₂ : IsTopMagnitudeSupport τ a S₂)
    (i : m) : (if i ∈ S₁ then a i else 0) = (if i ∈ S₂ then a i else 0) := by
  obtain ⟨S₀, h₀, hgap⟩ := htie
  have hcard_eq : ∀ {A B : Finset m}, A.card = B.card → (A \ B).card = (B \ A).card :=
    fun {A B} h ↦ by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm B A] at h2; omega
  suffices haux : ∀ T : Finset m, IsTopMagnitudeSupport τ a T →
      (if i ∈ T then a i else 0) = (if i ∈ S₀ then a i else 0) from
    (haux S₁ h₁).trans (haux S₂ h₂).symm
  intro T hT; by_cases hiT : i ∈ T <;> by_cases hiS₀ : i ∈ S₀
  · simp [hiT, hiS₀]
  · obtain ⟨k, hk⟩ := Finset.card_pos.mp <| hcard_eq (h₀.1.trans hT.1.symm) ▸
      Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiT, hiS₀⟩⟩
    rcases Finset.mem_sdiff.mp hk with ⟨hkS₀, hk_notT⟩
    rcases hgap k hkS₀ i hiS₀ with hlt | ⟨_, hai0⟩
    · linarith [hT.2 i hiT k hk_notT]
    · simp [hiT, hiS₀, hai0]
  · obtain ⟨k, hk⟩ := Finset.card_pos.mp <| hcard_eq (hT.1.trans h₀.1.symm) ▸
      Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiS₀, hiT⟩⟩
    rcases Finset.mem_sdiff.mp hk with ⟨hkT, hk_notS₀⟩
    rcases hgap i hiS₀ k hk_notS₀ with hlt | ⟨hai0, _⟩
    · linarith [hT.2 k hkT i hiT]
    · simp [hiT, hiS₀, hai0]
  · simp [hiT, hiS₀]

/-- Uniqueness onto `l0SparseColSet` holds iff every column satisfies `IsTieFreeThreshold`. -/
theorem existsUnique_mem_metricProjSet_l0SparseColSet_iff {m n : Type*} [Fintype m] [Fintype n]
    (τ : ℕ) (A : Matrix m n ℝ) :
    (∃! B, B ∈ NormedSpace.metricProjSet (l0SparseColSet τ m n) A) ↔
      ∀ j : n, IsTieFreeThreshold τ (A.col j) := by
  classical
  refine ⟨fun ⟨_, _, huniq⟩ j₀ ↦ ?_, fun htie ↦ ?_⟩
  · let S₀ : n → Finset m := fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose
    have hS₀ : ∀ j : n, IsTopMagnitudeSupport τ (A.col j) (S₀ j) :=
      fun j ↦ (exists_isTopMagnitudeSupport τ (A.col j)).choose_spec
    refine ⟨S₀ j₀, hS₀ j₀, fun i hi i' hi' ↦ ?_⟩
    rcases lt_or_eq_of_le ((hS₀ j₀).2 i hi i' hi') with hlt | heq_abs; · exact Or.inl hlt
    right; by_contra hnot_zero
    have hai_ne : A i j₀ ≠ 0 := fun h0 ↦
      hnot_zero ⟨h0, abs_eq_zero.mp (by simpa [Matrix.col_apply, h0] using heq_abs)⟩
    let T : Finset m := insert i' ((S₀ j₀).erase i)
    have hi'_not : i' ∉ (S₀ j₀).erase i := fun hm ↦ hi' (Finset.mem_of_mem_erase hm)
    have hT_top : IsTopMagnitudeSupport τ (A.col j₀) T := by
      have hT_sum : (∑ k ∈ T, A k j₀ ^ 2) = ∑ k ∈ S₀ j₀, A k j₀ ^ 2 := by
        rw [Finset.sum_insert hi'_not, ← Finset.add_sum_erase (S₀ j₀) (fun k ↦ A k j₀ ^ 2) hi]
        have hsq : A i' j₀ ^ 2 = A i j₀ ^ 2 := by
          rw [← sq_abs (A i' j₀), ← sq_abs (A i j₀)]
          exact congrArg (· ^ 2) (by simpa [Matrix.col_apply] using heq_abs)
        linarith
      exact isTopMagnitudeSupport_of_max_sum_sq (by
        rw [Finset.card_insert_of_notMem hi'_not, Finset.card_erase_of_mem hi,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), (hS₀ j₀).1])
        fun U hU ↦ by simp only [Matrix.col_apply]; rw [hT_sum]; exact (hS₀ j₀).sum_sq_ge hU
    let S₂ : n → Finset m := fun j ↦ if j = j₀ then T else S₀ j
    have hB₁ := mem_metricProjSet_l0SparseColSet_iff.mpr ⟨S₀, hS₀, rfl⟩
    have hB₂ := mem_metricProjSet_l0SparseColSet_iff.mpr ⟨S₂, fun j ↦
      if hj : j = j₀ then by subst hj; simpa [S₂] using hT_top
      else by simpa [S₂, hj] using hS₀ j, rfl⟩
    have hentry := congr_fun (congr_fun ((huniq _ hB₁).trans (huniq _ hB₂).symm) i) j₀
    have hi_notT : i ∉ T := fun hm ↦
      (Finset.mem_insert.mp hm).elim (fun h ↦ hi' (h ▸ hi)) (Finset.notMem_erase i (S₀ j₀))
    simp only [hardThresholdSupport_apply, S₂, ↓reduceIte, hi, hi_notT] at hentry
    exact hai_ne hentry
  · refine ⟨colHardThreshold τ A, colHardThreshold_mem_metricProjSet_l0SparseColSet τ A,
      fun B hB ↦ ?_⟩
    dsimp only at hB; rcases mem_metricProjSet_l0SparseColSet_iff.mp hB with ⟨S, hS, rfl⟩
    ext i j; simpa [colHardThreshold_def, hardThresholdSupport_apply] using
      (htie j).ite_eq (hS j) (exists_isTopMagnitudeSupport τ (A.col j)).choose_spec i

/-- Under columnwise `IsTieFreeThreshold`, the projection onto `l0SparseColSet` is a singleton. -/
theorem metricProjSet_l0SparseColSet_eq_singleton_colHardThreshold {m n : Type*} [Fintype m]
    [Fintype n] {τ : ℕ} {A : Matrix m n ℝ} (htie : ∀ j : n, IsTieFreeThreshold τ (A.col j)) :
    NormedSpace.metricProjSet (l0SparseColSet τ m n) A = {colHardThreshold τ A} := by
  obtain ⟨B₀, hB₀, huniq⟩ := (existsUnique_mem_metricProjSet_l0SparseColSet_iff τ A).mpr htie
  have hH : colHardThreshold τ A = B₀ :=
    huniq _ (colHardThreshold_mem_metricProjSet_l0SparseColSet τ A)
  ext B; rw [Set.mem_singleton_iff, hH]; exact ⟨fun hB ↦ huniq B hB, fun h ↦ h ▸ hB₀⟩

/-- $2 \times 2$ tie witness for `l0SparseColSet 1` with two distinct Frobenius projections. -/
theorem not_existsUnique_mem_metricProjSet_l0SparseColSet_tie_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 1 | _, _ => 0
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | _, _ => 0
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 1, 0 => 1 | _, _ => 0
    B₁ ∈ NormedSpace.metricProjSet (l0SparseColSet 1 (Fin 2) (Fin 2)) A ∧
      B₂ ∈ NormedSpace.metricProjSet (l0SparseColSet 1 (Fin 2) (Fin 2)) A ∧
      ¬ ∃! B, B ∈ NormedSpace.metricProjSet (l0SparseColSet 1 (Fin 2) (Fin 2)) A := by
  extract_lets A B₁ B₂
  have hB₁ : B₁ ∈ NormedSpace.metricProjSet (l0SparseColSet 1 (Fin 2) (Fin 2)) A :=
    mem_metricProjSet_l0SparseColSet_iff.mpr ⟨fun _ ↦ {0}, fun j ↦ ⟨by simp, fun i hi i' hi' ↦ by
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp_all [A]⟩,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₁, A]⟩
  have hB₂ : B₂ ∈ NormedSpace.metricProjSet (l0SparseColSet 1 (Fin 2) (Fin 2)) A :=
    mem_metricProjSet_l0SparseColSet_iff.mpr ⟨fun _ ↦ {1}, fun j ↦ ⟨by simp, fun i hi i' hi' ↦ by
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp_all [A]⟩,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₂, A]⟩
  refine ⟨hB₁, hB₂, fun ⟨_, _, huniq⟩ ↦ ?_⟩
  have h00 := congr_fun (congr_fun ((huniq B₁ hB₁).trans (huniq B₂ hB₂).symm) 0) 0
  simp [B₁, B₂] at h00

end SparseColProjection
end Matrix
