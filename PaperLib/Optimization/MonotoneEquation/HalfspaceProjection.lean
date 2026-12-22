module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hilbert Projection Fejér Inequalities, Separating Half-Spaces, and Monotone Zero Sets

This module develops the Hilbert-space metric projection and separating half-space geometry
underlying projection-type methods for monotone equations, together with convex-concave saddle
operators and proper-space Fejér convergence:

1. **Hilbert projection Pythagorean and Fejér descent inequalities**: for a nonempty complete
   convex subset `K` of a real inner product space `E`, the metric projection
   `GameTheory.hilbertProjection K hne hcomp hconv x` satisfies the Pythagorean contraction
   inequality `‖p - z‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖x - z‖ ^ 2` for every `z ∈ K`, attains
   `Metric.infDist x K = ‖x - p‖`, and strictly contracts squared infimal distances to any
   nonempty subset `S ⊆ K`.
2. **Separating hyperplanes and closed half-spaces**: for base point `z : E` and normal `v : E`,
   `MonotoneEquation.sepHyperplane z v` and `MonotoneEquation.sepHalfspace z v` are closed convex
   sets, with closed-form projection `MonotoneEquation.projSepHalfspace z v x` whenever
   `0 < ⟪x - z, v⟫_ℝ`. This explicit projection agrees with `GameTheory.hilbertProjection` in
   complete spaces and yields completeness-free formulas for `Metric.infDist x (sepHalfspace z v)`,
   squared-norm Fejér descent, and squared infimal-distance descent toward any nonempty subset
   `S ⊆ sepHalfspace z v`.
3. **Monotone operator zero sets and convex-concave saddle operators**: for a monotone operator
   `F : E → E` (`IsMonotoneOperator F`), `MonotoneEquation.zeroSet F` is contained in every
   separating half-space `sepHalfspace z (F z)`. When `F` is also continuous, `zeroSet F` admits
   Minty's dual characterization and is closed and convex. On the `L²` product Hilbert space
   `WithLp 2 (U × V)`, the saddle operator `MonotoneEquation.saddleOperator gradU gradV` sending
   `(u, v)` to `(gradU u v, -gradV u v)` is monotone under first-order convex-concave inequalities.
4. **Fejér descent summability and proper-space convergence**: telescopic partial-sum bounds,
   summability, series upper bounds, and asymptotic vanishing for nonnegative dissipation terms
   in squared-norm Fejér recurrences; full-sequence and `Metric.infDist` convergence of a Fejér
   monotone sequence from any convergent subsequence whose limit lies in the target set;
   extraction of vanishing subsequences from failure of eventual lower bounds; and global
   convergence of Fejér monotone sequences in proper normed spaces when operator residuals are
   not eventually bounded away from zero.
5. **Nontrivial separation witnesses**: concrete witnesses on `ℝ` and `WithLp 2 (ℝ × ℝ)` certifying
   strict inclusion of separating hyperplanes in separating half-spaces, exact half-space
   projection and distance values, monotonicity of the bilinear saddle operator `(u, v) ↦ (v, -u)`,
   and failure of monotonicity for the negated-gradient saddle operator `(u, v) ↦ (-u, -v)`.

## Main declarations

- `MonotoneEquation.norm_hilbertProjection_sub_sq_add_le`,
  `MonotoneEquation.norm_hilbertProjection_sub_sq_le`,
  `MonotoneEquation.norm_hilbertProjection_sub_le`,
  `MonotoneEquation.infDist_eq_norm_sub_hilbertProjection`,
  `MonotoneEquation.infDist_hilbertProjection_sq_le`,
  `MonotoneEquation.infDist_hilbertProjection_le`: Hilbert projection Pythagorean inequalities and
  infimal-distance descent.
- `MonotoneEquation.sepHyperplane`, `MonotoneEquation.sepHyperplane_def`,
  `MonotoneEquation.mem_sepHyperplane_iff`, `MonotoneEquation.self_mem_sepHyperplane`,
  `MonotoneEquation.isClosed_sepHyperplane`, `MonotoneEquation.convex_sepHyperplane`,
  `MonotoneEquation.sepHalfspace`, `MonotoneEquation.sepHalfspace_def`,
  `MonotoneEquation.mem_sepHalfspace_iff`, `MonotoneEquation.self_mem_sepHalfspace`,
  `MonotoneEquation.sepHalfspace_nonempty`, `MonotoneEquation.sepHyperplane_subset_sepHalfspace`,
  `MonotoneEquation.isClosed_sepHalfspace`, `MonotoneEquation.convex_sepHalfspace`,
  `MonotoneEquation.sepHalfspaceCoeff`, `MonotoneEquation.sepHalfspaceCoeff_def`,
  `MonotoneEquation.sepHalfspaceCoeff_apply`, `MonotoneEquation.sepHalfspaceCoeff_pos`,
  `MonotoneEquation.projSepHalfspace`, `MonotoneEquation.projSepHalfspace_def`,
  `MonotoneEquation.projSepHalfspace_apply`, `MonotoneEquation.ne_zero_of_inner_sub_pos`,
  `MonotoneEquation.notMem_sepHalfspace_of_inner_pos`,
  `MonotoneEquation.projSepHalfspace_mem_sepHyperplane`,
  `MonotoneEquation.projSepHalfspace_mem_sepHalfspace`,
  `MonotoneEquation.inner_sub_projSepHalfspace_le_zero`,
  `MonotoneEquation.hilbertProjection_sepHalfspace_eq`,
  `MonotoneEquation.norm_projSepHalfspace_sub_self`,
  `MonotoneEquation.norm_self_sub_projSepHalfspace`,
  `MonotoneEquation.infDist_sepHalfspace_eq`,
  `MonotoneEquation.norm_projSepHalfspace_sub_sq_le_sub_norm_sq`,
  `MonotoneEquation.norm_projSepHalfspace_sub_sq_le`,
  `MonotoneEquation.infDist_projSepHalfspace_sq_le`: separating hyperplanes, closed half-spaces,
  explicit half-space projection, and completeness-free Fejér estimates.
- `MonotoneEquation.zeroSet`, `MonotoneEquation.zeroSet_def`,
  `MonotoneEquation.mem_zeroSet_iff`, `MonotoneEquation.isClosed_zeroSet`,
  `MonotoneEquation.inner_sub_le_zero_of_mem_zeroSet`,
  `MonotoneEquation.zeroSet_subset_sepHalfspace`,
  `MonotoneEquation.mem_zeroSet_iff_forall_inner_nonneg`,
  `MonotoneEquation.convex_zeroSet`, `MonotoneEquation.saddleOperator`,
  `MonotoneEquation.saddleOperator_def`, `MonotoneEquation.saddleOperator_fst`,
  `MonotoneEquation.saddleOperator_snd`, `MonotoneEquation.saddleOperator_eq_zero_iff`,
  `MonotoneEquation.mem_zeroSet_saddleOperator_iff`,
  `MonotoneEquation.isMonotoneOperator_saddleOperator`: monotone operator zero sets, Minty
  characterization, convexity, and convex-concave saddle operators on `WithLp 2 (U × V)`.
- `MonotoneEquation.sum_le_norm_sub_sq_sub_of_fejer_decrease`,
  `MonotoneEquation.summable_of_fejer_decrease`,
  `MonotoneEquation.tsum_le_norm_sub_sq_of_fejer_decrease`,
  `MonotoneEquation.tendsto_zero_of_fejer_decrease`,
  `MonotoneEquation.tendsto_of_subseq_tendsto_of_isFejerMonotone`,
  `MonotoneEquation.tendsto_of_strictMono_subseq_tendsto_of_isFejerMonotone`,
  `MonotoneEquation.tendsto_infDist_zero_of_subseq_tendsto_of_isFejerMonotone`,
  `MonotoneEquation.exists_strictMono_tendsto_zero_of_not_eventually_le`,
  `MonotoneEquation.exists_mem_zeroSet_tendsto_of_isFejerMonotone`: telescopic Fejér descent
  summability and proper-space convergence for monotone equations.
- `MonotoneEquation.sepHalfspace_real_witness`,
  `MonotoneEquation.projSepHalfspace_real_witness`,
  `MonotoneEquation.isMonotoneOperator_bilinearSaddle`,
  `MonotoneEquation.zeroSet_bilinearSaddle_eq_singleton`,
  `MonotoneEquation.not_isMonotoneOperator_negDiagSaddle`: nontrivial separation witnesses on `ℝ`
  and `WithLp 2 (ℝ × ℝ)`.

## References

* Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
  Problems*, arXiv:2406.02413 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace MonotoneEquation

private lemma infDist_sq_le_sub_of_forall_norm_sub_sq_add_le
    {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (hS : S.Nonempty)
    {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ z ∈ S, ‖y - z‖ ^ 2 + c ≤ ‖x - z‖ ^ 2) :
    Metric.infDist y S ^ 2 ≤ Metric.infDist x S ^ 2 - c := by
  have hrad : 0 ≤ Metric.infDist y S ^ 2 + c := add_nonneg (sq_nonneg _) hc
  have hle : Real.sqrt (Metric.infDist y S ^ 2 + c) ≤ Metric.infDist x S := by
    refine (Metric.le_infDist hS).mpr fun z hz ↦ ?_
    have hinf_le : Metric.infDist y S ≤ ‖y - z‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y) hz
    have hsq : Metric.infDist y S ^ 2 + c ≤ ‖x - z‖ ^ 2 := by
      have hsq_y : Metric.infDist y S ^ 2 ≤ ‖y - z‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
      linarith [h z hz]
    rw [dist_eq_norm]
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hsq⟩
  have hsq_le : Metric.infDist y S ^ 2 + c ≤ Metric.infDist x S ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt hrad] at hpow
  linarith

/-! ### Hilbert Projection Pythagorean and Fejér Descent Inequalities -/

section HilbertProjectionFejer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pythagorean contraction inequality for `GameTheory.hilbertProjection`: for any point `z ∈ K` in
a nonempty complete convex set `K` and any `x : E`, the metric projection `p` of `x` onto `K`
satisfies `‖p - z‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem norm_hilbertProjection_sub_sq_add_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) {z : E} (hz : z ∈ K) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv x - z‖ ^ 2 +
      ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  have hobtuse : ⟪x - p, z - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hz
  have hneg : p - z = -(z - p) := by abel
  have hnonneg : 0 ≤ ⟪x - p, p - z⟫_ℝ := by
    rw [hneg, inner_neg_right]
    linarith
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add x p z
  linarith

/-- Squared-distance Fejér descent inequality for `GameTheory.hilbertProjection`:
`‖p - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ‖x - p‖ ^ 2` for every `z ∈ K`. -/
theorem norm_hilbertProjection_sub_sq_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) {z : E} (hz : z ∈ K) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 := by
  linarith [norm_hilbertProjection_sub_sq_add_le hne hcomp hconv x hz]

/-- Anchor-wise distance non-expansion of `GameTheory.hilbertProjection`:
`‖p - z‖ ≤ ‖x - z‖` for every `z ∈ K`. -/
theorem norm_hilbertProjection_sub_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) {z : E} (hz : z ∈ K) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv x - z‖ ≤ ‖x - z‖ := by
  have h := norm_hilbertProjection_sub_sq_add_le hne hcomp hconv x hz
  nlinarith [norm_nonneg (GameTheory.hilbertProjection K hne hcomp hconv x - z),
    norm_nonneg (x - z), sq_nonneg ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖]

/-- The infimal distance `Metric.infDist x K` from `x` to a nonempty complete convex set `K` is
attained by `GameTheory.hilbertProjection K hne hcomp hconv x`. -/
theorem infDist_eq_norm_sub_hilbertProjection {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : E) :
    Metric.infDist x K = ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  refine le_antisymm ?_ ?_
  · simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := x) (GameTheory.hilbertProjection_mem K hne hcomp hconv x)
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    rw [dist_eq_norm]
    have h := norm_hilbertProjection_sub_sq_add_le hne hcomp hconv x hz
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - z), sq_nonneg ‖p - z‖]

/-- Squared infimal-distance Fejér descent for `GameTheory.hilbertProjection`: for any nonempty
subset `S ⊆ K`, `Metric.infDist p S ^ 2 ≤ Metric.infDist x S ^ 2 - ‖x - p‖ ^ 2`. -/
theorem infDist_hilbertProjection_sq_le {K S : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hS : S.Nonempty) (hSK : S ⊆ K) (x : E) :
    Metric.infDist (GameTheory.hilbertProjection K hne hcomp hconv x) S ^ 2 ≤
      Metric.infDist x S ^ 2 - ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 :=
  infDist_sq_le_sub_of_forall_norm_sub_sq_add_le hS (sq_nonneg _)
    fun _ hz ↦ norm_hilbertProjection_sub_sq_add_le hne hcomp hconv x (hSK hz)

/-- Infimal-distance non-expansion for `GameTheory.hilbertProjection`: for any nonempty subset
`S ⊆ K`, `Metric.infDist p S ≤ Metric.infDist x S`. -/
theorem infDist_hilbertProjection_le {K S : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hS : S.Nonempty) (hSK : S ⊆ K) (x : E) :
    Metric.infDist (GameTheory.hilbertProjection K hne hcomp hconv x) S ≤
      Metric.infDist x S := by
  have h := infDist_hilbertProjection_sq_le hne hcomp hconv hS hSK x
  nlinarith [Metric.infDist_nonneg (x := GameTheory.hilbertProjection K hne hcomp hconv x) (s := S),
    Metric.infDist_nonneg (x := x) (s := S),
    sq_nonneg ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖]

end HilbertProjectionFejer

/-! ### Separating Hyperplanes and Closed Half-Spaces -/

section SeparatingHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine separating hyperplane `{x : E | ⟪x - z, v⟫_ℝ = 0}` through `z` orthogonal to `v`. -/
def sepHyperplane (z v : E) : Set E :=
  {x | ⟪x - z, v⟫_ℝ = 0}

/-- Definitional unfolding of `MonotoneEquation.sepHyperplane`. -/
theorem sepHyperplane_def (z v : E) :
    sepHyperplane z v = {x | ⟪x - z, v⟫_ℝ = 0} :=
  rfl

/-- Membership characterization for `MonotoneEquation.sepHyperplane`. -/
@[simp, grind =]
theorem mem_sepHyperplane_iff {z v x : E} :
    x ∈ sepHyperplane z v ↔ ⟪x - z, v⟫_ℝ = 0 :=
  Iff.rfl

/-- The base point `z` belongs to `sepHyperplane z v`. -/
theorem self_mem_sepHyperplane (z v : E) : z ∈ sepHyperplane z v := by
  simp

/-- Every separating hyperplane `sepHyperplane z v` is closed. -/
theorem isClosed_sepHyperplane (z v : E) : IsClosed (sepHyperplane z v) :=
  isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- Every separating hyperplane `sepHyperplane z v` is convex. -/
theorem convex_sepHyperplane (z v : E) : Convex ℝ (sepHyperplane z v) := by
  intro x hx y hy a b _ _ hab
  rw [mem_sepHyperplane_iff] at hx hy ⊢
  have hcomb : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  ring

/-- Closed separating half-space `{x : E | ⟪x - z, v⟫_ℝ ≤ 0}` through `z` with outward normal
`v`. -/
def sepHalfspace (z v : E) : Set E :=
  {x | ⟪x - z, v⟫_ℝ ≤ 0}

/-- Definitional unfolding of `MonotoneEquation.sepHalfspace`. -/
theorem sepHalfspace_def (z v : E) :
    sepHalfspace z v = {x | ⟪x - z, v⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `MonotoneEquation.sepHalfspace`. -/
@[simp, grind =]
theorem mem_sepHalfspace_iff {z v x : E} :
    x ∈ sepHalfspace z v ↔ ⟪x - z, v⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- The base point `z` belongs to `sepHalfspace z v`. -/
theorem self_mem_sepHalfspace (z v : E) : z ∈ sepHalfspace z v := by
  simp

/-- Every separating half-space `sepHalfspace z v` is nonempty (containing `z`). -/
theorem sepHalfspace_nonempty (z v : E) : (sepHalfspace z v).Nonempty :=
  ⟨z, self_mem_sepHalfspace z v⟩

/-- The separating hyperplane `sepHyperplane z v` is contained in `sepHalfspace z v`. -/
theorem sepHyperplane_subset_sepHalfspace (z v : E) :
    sepHyperplane z v ⊆ sepHalfspace z v :=
  fun _ hx ↦ le_of_eq hx

/-- Every separating half-space `sepHalfspace z v` is closed. -/
theorem isClosed_sepHalfspace (z v : E) : IsClosed (sepHalfspace z v) :=
  isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- Every separating half-space `sepHalfspace z v` is convex. -/
theorem convex_sepHalfspace (z v : E) : Convex ℝ (sepHalfspace z v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sepHalfspace_iff] at hx hy ⊢
  have hcomb : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

/-- Projection step-length coefficient `⟪x - z, v⟫_ℝ / ‖v‖ ^ 2` onto the separating hyperplane
`sepHyperplane z v`. -/
noncomputable def sepHalfspaceCoeff (z v x : E) : ℝ :=
  ⟪x - z, v⟫_ℝ / ‖v‖ ^ 2

/-- Functional definitional unfolding of `MonotoneEquation.sepHalfspaceCoeff`. -/
theorem sepHalfspaceCoeff_def (z v : E) :
    sepHalfspaceCoeff z v = fun x ↦ ⟪x - z, v⟫_ℝ / ‖v‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `MonotoneEquation.sepHalfspaceCoeff`. -/
@[simp, grind =]
theorem sepHalfspaceCoeff_apply (z v x : E) :
    sepHalfspaceCoeff z v x = ⟪x - z, v⟫_ℝ / ‖v‖ ^ 2 :=
  rfl

/-- Strict positivity of `⟪x - z, v⟫_ℝ` implies that the normal vector `v` is nonzero. -/
theorem ne_zero_of_inner_sub_pos {x z v : E} (h : 0 < ⟪x - z, v⟫_ℝ) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- Positivity of `sepHalfspaceCoeff z v x` whenever `0 < ⟪x - z, v⟫_ℝ`. -/
theorem sepHalfspaceCoeff_pos {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    0 < sepHalfspaceCoeff z v x :=
  div_pos h (sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_of_inner_sub_pos h)))

/-- Closed-form projection `x - (⟪x - z, v⟫_ℝ / ‖v‖ ^ 2) • v` of `x` onto the separating
hyperplane `sepHyperplane z v` (agreeing with the metric projection onto `sepHalfspace z v`
whenever `0 < ⟪x - z, v⟫_ℝ`). -/
noncomputable def projSepHalfspace (z v x : E) : E :=
  x - sepHalfspaceCoeff z v x • v

/-- Definitional unfolding of `MonotoneEquation.projSepHalfspace` in terms of
`MonotoneEquation.sepHalfspaceCoeff`. -/
theorem projSepHalfspace_def (z v x : E) :
    projSepHalfspace z v x = x - sepHalfspaceCoeff z v x • v :=
  rfl

/-- Pointwise evaluation formula for `MonotoneEquation.projSepHalfspace`. -/
@[simp, grind =]
theorem projSepHalfspace_apply (z v x : E) :
    projSepHalfspace z v x = x - (⟪x - z, v⟫_ℝ / ‖v‖ ^ 2) • v :=
  rfl

/-- Any point `x` with `0 < ⟪x - z, v⟫_ℝ` lies strictly outside `sepHalfspace z v`. -/
theorem notMem_sepHalfspace_of_inner_pos {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    x ∉ sepHalfspace z v := by
  simp [not_le.mpr h]

/-- Whenever `0 < ⟪x - z, v⟫_ℝ`, `projSepHalfspace z v x` lies on `sepHyperplane z v`. -/
theorem projSepHalfspace_mem_sepHyperplane {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    projSepHalfspace z v x ∈ sepHyperplane z v := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne_zero_of_inner_sub_pos h))
  rw [mem_sepHyperplane_iff, projSepHalfspace_apply]
  have hsub : x - (⟪x - z, v⟫_ℝ / ‖v‖ ^ 2) • v - z = (x - z) - (⟪x - z, v⟫_ℝ / ‖v‖ ^ 2) • v := by
    abel
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hv2, sub_self]

/-- Whenever `0 < ⟪x - z, v⟫_ℝ`, `projSepHalfspace z v x` belongs to `sepHalfspace z v`. -/
theorem projSepHalfspace_mem_sepHalfspace {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    projSepHalfspace z v x ∈ sepHalfspace z v :=
  sepHyperplane_subset_sepHalfspace z v (projSepHalfspace_mem_sepHyperplane h)

/-- Obtuse-angle variational characterization of `projSepHalfspace z v x` on `sepHalfspace z v`
whenever `0 < ⟪x - z, v⟫_ℝ`. -/
theorem inner_sub_projSepHalfspace_le_zero {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    ∀ y ∈ sepHalfspace z v, ⟪x - projSepHalfspace z v x, y - projSepHalfspace z v x⟫_ℝ ≤ 0 := by
  intro y hy
  set p := projSepHalfspace z v x
  have hp_hyp : ⟪p - z, v⟫_ℝ = 0 := projSepHalfspace_mem_sepHyperplane h
  have hxp : x - p = sepHalfspaceCoeff z v x • v := by
    dsimp only [p]
    rw [projSepHalfspace_def, sub_sub_cancel]
  have hyp : y - p = (y - z) - (p - z) := by abel
  rw [hxp, real_inner_smul_left, real_inner_comm (y - p) v, hyp, inner_sub_left, hp_hyp, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sepHalfspaceCoeff_pos h).le hy

/-- In a complete real inner product space, `GameTheory.hilbertProjection` onto `sepHalfspace z v`
agrees with `projSepHalfspace z v x` whenever `0 < ⟪x - z, v⟫_ℝ`. -/
theorem hilbertProjection_sepHalfspace_eq [CompleteSpace E] {z v x : E}
    (h : 0 < ⟪x - z, v⟫_ℝ) :
    GameTheory.hilbertProjection (sepHalfspace z v) (sepHalfspace_nonempty z v)
        (isClosed_sepHalfspace z v).isComplete (convex_sepHalfspace z v) x =
      projSepHalfspace z v x :=
  ((GameTheory.eq_hilbertProjection_iff (sepHalfspace_nonempty z v)
    (isClosed_sepHalfspace z v).isComplete (convex_sepHalfspace z v)).mpr
    ⟨projSepHalfspace_mem_sepHalfspace h, inner_sub_projSepHalfspace_le_zero h⟩).symm

/-- Exact displacement norm `‖projSepHalfspace z v x - x‖ = ⟪x - z, v⟫_ℝ / ‖v‖` whenever
`0 < ⟪x - z, v⟫_ℝ`. -/
theorem norm_projSepHalfspace_sub_self {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    ‖projSepHalfspace z v x - x‖ = ⟪x - z, v⟫_ℝ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (ne_zero_of_inner_sub_pos h)
  have hsub : projSepHalfspace z v x - x = -(sepHalfspaceCoeff z v x • v) := by
    rw [projSepHalfspace_def, sub_sub_cancel_left]
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (sepHalfspaceCoeff_pos h).le,
    sepHalfspaceCoeff_apply]
  field_simp [hv_pos.ne']

/-- Symmetric displacement norm `‖x - projSepHalfspace z v x‖ = ⟪x - z, v⟫_ℝ / ‖v‖` whenever
`0 < ⟪x - z, v⟫_ℝ`. -/
theorem norm_self_sub_projSepHalfspace {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    ‖x - projSepHalfspace z v x‖ = ⟪x - z, v⟫_ℝ / ‖v‖ := by
  rw [norm_sub_rev, norm_projSepHalfspace_sub_self h]

/-- Completeness-free squared-norm Fejér descent inequality for `projSepHalfspace`: for any
`y ∈ sepHalfspace z v` and `0 < ⟪x - z, v⟫_ℝ`,
`‖projSepHalfspace z v x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖projSepHalfspace z v x - x‖ ^ 2`. -/
theorem norm_projSepHalfspace_sub_sq_le_sub_norm_sq {z v x y : E} (h : 0 < ⟪x - z, v⟫_ℝ)
    (hy : y ∈ sepHalfspace z v) :
    ‖projSepHalfspace z v x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖projSepHalfspace z v x - x‖ ^ 2 := by
  set p := projSepHalfspace z v x
  have hobtuse : ⟪x - p, y - p⟫_ℝ ≤ 0 := inner_sub_projSepHalfspace_le_zero h y hy
  have hneg : p - y = -(y - p) := by abel
  have hnonneg : 0 ≤ ⟪x - p, p - y⟫_ℝ := by
    rw [hneg, inner_neg_right]
    linarith
  have hid := norm_sub_sq_eq_norm_sub_sq_add_two_inner_add x p y
  rw [norm_sub_rev p x]
  linarith

/-- Explicit squared-norm Fejér descent inequality for `projSepHalfspace`: for any
`y ∈ sepHalfspace z v` and `0 < ⟪x - z, v⟫_ℝ`,
`‖projSepHalfspace z v x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (⟪x - z, v⟫_ℝ / ‖v‖) ^ 2`. -/
theorem norm_projSepHalfspace_sub_sq_le {z v x y : E} (h : 0 < ⟪x - z, v⟫_ℝ)
    (hy : y ∈ sepHalfspace z v) :
    ‖projSepHalfspace z v x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (⟪x - z, v⟫_ℝ / ‖v‖) ^ 2 := by
  rw [← norm_projSepHalfspace_sub_self h]
  exact norm_projSepHalfspace_sub_sq_le_sub_norm_sq h hy

/-- Completeness-free exact distance formula `Metric.infDist x (sepHalfspace z v) = ⟪x - z, v⟫_ℝ /
‖v‖` whenever `0 < ⟪x - z, v⟫_ℝ`. -/
theorem infDist_sepHalfspace_eq {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) :
    Metric.infDist x (sepHalfspace z v) = ⟪x - z, v⟫_ℝ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (ne_zero_of_inner_sub_pos h)
  have hq_nonneg : 0 ≤ ⟪x - z, v⟫_ℝ / ‖v‖ := div_nonneg h.le hv_pos.le
  refine le_antisymm ?_ ?_
  · rw [← norm_self_sub_projSepHalfspace h, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (projSepHalfspace_mem_sepHalfspace h)
  · refine (Metric.le_infDist (sepHalfspace_nonempty z v)).mpr fun y hy ↦ ?_
    rw [dist_eq_norm]
    have hsq := norm_projSepHalfspace_sub_sq_le h hy
    nlinarith [norm_nonneg (x - y), sq_nonneg ‖projSepHalfspace z v x - y‖]

/-- Completeness-free squared infimal-distance Fejér descent for `projSepHalfspace`: for any
nonempty `S ⊆ sepHalfspace z v` and `0 < ⟪x - z, v⟫_ℝ`,
`Metric.infDist (projSepHalfspace z v x) S ^ 2 ≤ Metric.infDist x S ^ 2 -
‖projSepHalfspace z v x - x‖ ^ 2`. -/
theorem infDist_projSepHalfspace_sq_le {z v x : E} (h : 0 < ⟪x - z, v⟫_ℝ) {S : Set E}
    (hS : S.Nonempty) (hSH : S ⊆ sepHalfspace z v) :
    Metric.infDist (projSepHalfspace z v x) S ^ 2 ≤
      Metric.infDist x S ^ 2 - ‖projSepHalfspace z v x - x‖ ^ 2 :=
  infDist_sq_le_sub_of_forall_norm_sub_sq_add_le hS (sq_nonneg _) fun y hy ↦ by
    linarith [norm_projSepHalfspace_sub_sq_le_sub_norm_sq h (hSH hy)]

end SeparatingHalfspace

/-! ### Monotone Operator Zero Sets and Convex-Concave Saddle Operators -/

section ZeroSetAndSaddle

/-- Zero set `{x | F x = 0}` of an operator `F : E → E`. -/
def zeroSet {E : Type*} [Zero E] (F : E → E) : Set E :=
  {x | F x = 0}

/-- Definitional unfolding of `MonotoneEquation.zeroSet`. -/
theorem zeroSet_def {E : Type*} [Zero E] (F : E → E) :
    zeroSet F = {x | F x = 0} :=
  rfl

/-- Membership characterization for `MonotoneEquation.zeroSet`. -/
@[simp, grind =]
theorem mem_zeroSet_iff {E : Type*} [Zero E] {F : E → E} {x : E} :
    x ∈ zeroSet F ↔ F x = 0 :=
  Iff.rfl

/-- The zero set of a continuous operator into a `T1Space` is closed. -/
theorem isClosed_zeroSet {E : Type*} [TopologicalSpace E] [T1Space E] [Zero E]
    {F : E → E} (hF : Continuous F) : IsClosed (zeroSet F) :=
  isClosed_singleton.preimage hF

section MonotoneZeroSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a monotone operator `F : E → E`, every zero `xStar ∈ zeroSet F` satisfies
`⟪xStar - z, F z⟫_ℝ ≤ 0` for every test point `z : E`. -/
theorem inner_sub_le_zero_of_mem_zeroSet {F : E → E} (hF : IsMonotoneOperator F)
    {xStar z : E} (hxStar : xStar ∈ zeroSet F) :
    ⟪xStar - z, F z⟫_ℝ ≤ 0 := by
  have hm := hF z xStar
  rw [mem_zeroSet_iff.mp hxStar, sub_zero, real_inner_comm] at hm
  have hneg : z - xStar = -(xStar - z) := by abel
  rw [hneg, inner_neg_left] at hm
  linarith

/-- For a monotone operator `F : E → E`, the zero set `zeroSet F` is contained in the separating
half-space `sepHalfspace z (F z)` at every point `z : E`. -/
theorem zeroSet_subset_sepHalfspace {F : E → E} (hF : IsMonotoneOperator F) (z : E) :
    zeroSet F ⊆ sepHalfspace z (F z) :=
  fun _ hx ↦ inner_sub_le_zero_of_mem_zeroSet hF hx

/-- Minty characterization of the zero set of a continuous monotone operator `F : E → E`:
`x ∈ zeroSet F` if and only if `0 ≤ ⟪F y, y - x⟫_ℝ` for all `y : E`. -/
theorem mem_zeroSet_iff_forall_inner_nonneg {F : E → E} (hF : IsMonotoneOperator F)
    (hcont : Continuous F) {x : E} :
    x ∈ zeroSet F ↔ ∀ y : E, 0 ≤ ⟪F y, y - x⟫_ℝ := by
  have hmono_on : GameTheory.IsMonotoneOperatorOn (Set.univ : Set E) F :=
    fun a _ b _ ↦ hF a b
  have hminty := GameTheory.isVariationalInequalitySol_iff_minty convex_univ hmono_on
    hcont.continuousOn (x := x)
  have hvi_iff : GameTheory.IsVariationalInequalitySol (Set.univ : Set E) F x ↔ x ∈ zeroSet F := by
    rw [GameTheory.isVariationalInequalitySol_iff, mem_zeroSet_iff]
    refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hx ↦ ⟨trivial, fun y _ ↦ by simp [hx]⟩⟩
    have htest := hvi (x - F x) trivial
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at htest
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F x)])
  rw [← hvi_iff, hminty]
  simp

/-- The zero set of a continuous monotone operator `F : E → E` is convex. -/
theorem convex_zeroSet {F : E → E} (hF : IsMonotoneOperator F) (hcont : Continuous F) :
    Convex ℝ (zeroSet F) := by
  have heq : zeroSet F = ⋂ y : E, sepHalfspace y (F y) := by
    ext x
    rw [mem_zeroSet_iff_forall_inner_nonneg hF hcont, Set.mem_iInter]
    refine forall_congr' fun y ↦ ?_
    rw [mem_sepHalfspace_iff]
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right, real_inner_comm]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact convex_iInter fun y ↦ convex_sepHalfspace y (F y)

end MonotoneZeroSet

section SaddleOperator

/-- Saddle-point primal-dual operator `(u, v) ↦ (gradU u v, -gradV u v)` on the `L²` product
space `WithLp 2 (U × V)`. -/
def saddleOperator {U V : Type*} [Neg V] (gradU : U → V → U) (gradV : U → V → V)
    (z : WithLp 2 (U × V)) : WithLp 2 (U × V) :=
  WithLp.toLp 2 (gradU z.fst z.snd, -gradV z.fst z.snd)

/-- Definitional unfolding of `MonotoneEquation.saddleOperator`. -/
theorem saddleOperator_def {U V : Type*} [Neg V] (gradU : U → V → U) (gradV : U → V → V)
    (z : WithLp 2 (U × V)) :
    saddleOperator gradU gradV z = WithLp.toLp 2 (gradU z.fst z.snd, -gradV z.fst z.snd) :=
  rfl

/-- Primal coordinate of `MonotoneEquation.saddleOperator`. -/
@[simp, grind =]
theorem saddleOperator_fst {U V : Type*} [Neg V] (gradU : U → V → U) (gradV : U → V → V)
    (z : WithLp 2 (U × V)) :
    (saddleOperator gradU gradV z).fst = gradU z.fst z.snd :=
  rfl

/-- Dual coordinate of `MonotoneEquation.saddleOperator`. -/
@[simp, grind =]
theorem saddleOperator_snd {U V : Type*} [Neg V] (gradU : U → V → U) (gradV : U → V → V)
    (z : WithLp 2 (U × V)) :
    (saddleOperator gradU gradV z).snd = -gradV z.fst z.snd :=
  rfl

/-- Vanishing characterization of `MonotoneEquation.saddleOperator`: `saddleOperator gradU gradV z`
equals `0` if and only if both partial gradients vanish at `z`. -/
@[simp, grind =]
theorem saddleOperator_eq_zero_iff {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {gradU : U → V → U} {gradV : U → V → V} {z : WithLp 2 (U × V)} :
    saddleOperator gradU gradV z = 0 ↔ gradU z.fst z.snd = 0 ∧ gradV z.fst z.snd = 0 := by
  constructor
  · intro h
    have h1 := congrArg WithLp.fst h
    have h2 := congrArg WithLp.snd h
    exact ⟨h1, neg_eq_zero.mp h2⟩
  · rintro ⟨h1, h2⟩
    apply WithLp.ofLp_injective 2
    ext
    · exact h1
    · change -gradV z.fst z.snd = 0
      rw [h2, neg_zero]

/-- Zero-set characterization of `MonotoneEquation.saddleOperator`: `z` belongs to
`zeroSet (saddleOperator gradU gradV)` if and only if both partial gradients vanish at `z`. -/
theorem mem_zeroSet_saddleOperator_iff {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {gradU : U → V → U} {gradV : U → V → V} {z : WithLp 2 (U × V)} :
    z ∈ zeroSet (saddleOperator gradU gradV) ↔ gradU z.fst z.snd = 0 ∧ gradV z.fst z.snd = 0 := by
  simp

/-- **Convex-concave saddle operator monotonicity**: if `L : U → V → ℝ` satisfies the first-order
convexity inequality in `u` with partial gradient `gradU` and concavity inequality in `v` with
partial gradient `gradV`, then `saddleOperator gradU gradV` is a monotone operator on
`WithLp 2 (U × V)`. -/
theorem isMonotoneOperator_saddleOperator {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : U → V → ℝ} {gradU : U → V → U} {gradV : U → V → V}
    (hconvU : ∀ u u' v, L u v + ⟪gradU u v, u' - u⟫_ℝ ≤ L u' v)
    (hconcV : ∀ u v v', L u v' ≤ L u v + ⟪gradV u v, v' - v⟫_ℝ) :
    IsMonotoneOperator (saddleOperator gradU gradV) := by
  intro z₁ z₂
  set u₁ := (WithLp.ofLp z₁).1
  set v₁ := (WithLp.ofLp z₁).2
  set u₂ := (WithLp.ofLp z₂).1
  set v₂ := (WithLp.ofLp z₂).2
  have h1 := hconvU u₁ u₂ v₁
  have h2 := hconvU u₂ u₁ v₂
  have h3 := hconcV u₁ v₁ v₂
  have h4 := hconcV u₂ v₂ v₁
  have hu_neg : u₂ - u₁ = -(u₁ - u₂) := by abel
  have hv_neg : v₂ - v₁ = -(v₁ - v₂) := by abel
  rw [hu_neg, inner_neg_right] at h1
  rw [hv_neg, inner_neg_right] at h3
  rw [WithLp.prod_inner_apply]
  change 0 ≤ ⟪gradU u₁ v₁ - gradU u₂ v₂, u₁ - u₂⟫_ℝ +
    ⟪-gradV u₁ v₁ - -gradV u₂ v₂, v₁ - v₂⟫_ℝ
  rw [inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]
  linarith

end SaddleOperator

end ZeroSetAndSaddle

/-! ### Fejér Descent Summability and Proper-Space Convergence -/

section FejerSummability

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Telescopic partial-sum upper bound for a squared-norm Fejér decrease recurrence:
if `‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n` for all `n`, then
`∑ k ∈ Finset.range n, d k ≤ ‖x 0 - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2`. -/
theorem sum_le_norm_sub_sq_sub_of_fejer_decrease {x : ℕ → E} {xStar : E} {d : ℕ → ℝ}
    (hdec : ∀ n, ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n) (n : ℕ) :
    ∑ k ∈ range n, d k ≤ ‖x 0 - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2 := by
  have htel : ∑ k ∈ range n, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
      ‖x 0 - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2 :=
    sum_range_sub' (fun k ↦ ‖x k - xStar‖ ^ 2) n
  rw [← htel]
  exact sum_le_sum fun k _ ↦ by linarith [hdec k]

/-- Summability of nonnegative dissipation terms `d` satisfying a squared-norm Fejér decrease
recurrence `‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n`. -/
theorem summable_of_fejer_decrease {x : ℕ → E} {xStar : E} {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n)
    (hdec : ∀ n, ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n) :
    Summable d :=
  summable_of_sum_range_le hd (c := ‖x 0 - xStar‖ ^ 2) fun n ↦ by
    linarith [sum_le_norm_sub_sq_sub_of_fejer_decrease hdec n, sq_nonneg ‖x n - xStar‖]

/-- Infinite-series upper bound `∑' k, d k ≤ ‖x 0 - xStar‖ ^ 2` for nonnegative dissipation terms
in a squared-norm Fejér decrease recurrence. -/
theorem tsum_le_norm_sub_sq_of_fejer_decrease {x : ℕ → E} {xStar : E} {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n)
    (hdec : ∀ n, ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n) :
    ∑' k, d k ≤ ‖x 0 - xStar‖ ^ 2 :=
  le_of_tendsto' (summable_of_fejer_decrease hd hdec).hasSum.tendsto_sum_nat fun n ↦ by
    linarith [sum_le_norm_sub_sq_sub_of_fejer_decrease hdec n, sq_nonneg ‖x n - xStar‖]

/-- Asymptotic vanishing `Tendsto d atTop (𝓝 0)` of nonnegative dissipation terms in a
squared-norm Fejér decrease recurrence. -/
theorem tendsto_zero_of_fejer_decrease {x : ℕ → E} {xStar : E} {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n)
    (hdec : ∀ n, ‖x (n + 1) - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 - d n) :
    Tendsto d atTop (𝓝 0) :=
  (summable_of_fejer_decrease hd hdec).tendsto_atTop_zero

end FejerSummability

section ProperSpaceConvergence

/-- Full-sequence convergence of a Fejér monotone sequence from any convergent subsequence whose
limit `xHat` belongs to the target set `S`. -/
theorem tendsto_of_subseq_tendsto_of_isFejerMonotone {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : ℕ → X} (hx : Metric.IsFejerMonotone S x)
    {xHat : X} (hxHat : xHat ∈ S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hsub : Tendsto (x ∘ φ) atTop (𝓝 xHat)) :
    Tendsto x atTop (𝓝 xHat) := by
  obtain ⟨l, -, hl⟩ := hx.exists_tendsto_dist hxHat
  have hcomp : Tendsto (fun k ↦ dist (x (φ k)) xHat) atTop (𝓝 l) := hl.comp hφ
  have hzero : Tendsto (fun k ↦ dist (x (φ k)) xHat) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hsub
  have hl0 : l = 0 := tendsto_nhds_unique hcomp hzero
  exact tendsto_iff_dist_tendsto_zero.mpr (hl0 ▸ hl)

/-- Strictly increasing subsequence specialization of
`MonotoneEquation.tendsto_of_subseq_tendsto_of_isFejerMonotone`. -/
theorem tendsto_of_strictMono_subseq_tendsto_of_isFejerMonotone {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : ℕ → X} (hx : Metric.IsFejerMonotone S x)
    {xHat : X} (hxHat : xHat ∈ S) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hsub : Tendsto (x ∘ φ) atTop (𝓝 xHat)) :
    Tendsto x atTop (𝓝 xHat) :=
  tendsto_of_subseq_tendsto_of_isFejerMonotone hx hxHat hφ.tendsto_atTop hsub

/-- Vanishing of `Metric.infDist (x n) S` for a Fejér monotone sequence admitting a subsequence
converging to a point `xHat ∈ S`. -/
theorem tendsto_infDist_zero_of_subseq_tendsto_of_isFejerMonotone {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : ℕ → X} (hx : Metric.IsFejerMonotone S x)
    {xHat : X} (hxHat : xHat ∈ S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hsub : Tendsto (x ∘ φ) atTop (𝓝 xHat)) :
    Tendsto (fun n ↦ Metric.infDist (x n) S) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun _ ↦ Metric.infDist_le_dist_of_mem hxHat)
    (tendsto_iff_dist_tendsto_zero.mp
      (tendsto_of_subseq_tendsto_of_isFejerMonotone hx hxHat hφ hsub))

/-- Extraction of a strictly increasing vanishing subsequence: if a nonnegative real sequence `r`
is not eventually bounded below by any positive constant `ε > 0`, then there exists a strictly
increasing index sequence `φ : ℕ → ℕ` such that `r ∘ φ → 0`. -/
theorem exists_strictMono_tendsto_zero_of_not_eventually_le {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hnot : ¬ ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ε ≤ r n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 0) := by
  have hsmall : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ n ≥ N, r n < ε := by
    intro ε hε N
    by_contra h
    push Not at h
    exact hnot ⟨ε, hε, N, h⟩
  let step : ℕ → ℕ → ℕ := fun k m ↦ (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose
  have hstep_ge : ∀ k m, m ≤ step k m := fun k m ↦
    (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose_spec.1
  have hstep_lt : ∀ k m, r (step k m) < 1 / ((k : ℝ) + 1) := fun k m ↦
    (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose_spec.2
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) (prev + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep_ge (k + 1) (φ k + 1))
  have hφ_lt : ∀ k, r (φ k) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact (hstep_lt 0 0).le
    | succ k => exact (hstep_lt (k + 1) (φ k + 1)).le
  exact ⟨φ, hφ_mono,
    squeeze_zero (fun k ↦ hr (φ k)) hφ_lt tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Proper-space Fejér convergence for monotone equations**: in a proper normed additive
commutative group `E`, if `F : E → E` is continuous with nonempty `zeroSet F`, `x : ℕ → E` is
Fejér monotone with respect to `zeroSet F`, and `‖F (x n)‖` is not eventually bounded below by any
positive constant, then `x` converges to some point `xHat ∈ zeroSet F`. -/
theorem exists_mem_zeroSet_tendsto_of_isFejerMonotone {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {F : E → E} (hF : Continuous F) {x : ℕ → E}
    (hx : Metric.IsFejerMonotone (zeroSet F) x) (hne : (zeroSet F).Nonempty)
    (hnot : ¬ ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ε ≤ ‖F (x n)‖) :
    ∃ xHat ∈ zeroSet F, Tendsto x atTop (𝓝 xHat) := by
  obtain ⟨φ, hφ, hFφ⟩ :=
    exists_strictMono_tendsto_zero_of_not_eventually_le (fun n ↦ norm_nonneg (F (x n))) hnot
  have hcomp : IsCompact (closure (range x)) := (hx.isBounded_range hne).isCompact_closure
  obtain ⟨xHat, -, ψ, hψ, hxψ⟩ :=
    hcomp.tendsto_subseq (x := fun k ↦ x (φ k)) fun k ↦ subset_closure (mem_range_self (φ k))
  have hF_lim : Tendsto (fun m ↦ ‖F (x (φ (ψ m)))‖) atTop (𝓝 ‖F xHat‖) :=
    ((hF.norm).tendsto xHat).comp hxψ
  have hF_zero : Tendsto (fun m ↦ ‖F (x (φ (ψ m)))‖) atTop (𝓝 0) :=
    hFφ.comp hψ.tendsto_atTop
  have hxHat : xHat ∈ zeroSet F :=
    mem_zeroSet_iff.mpr (norm_eq_zero.mp (tendsto_nhds_unique hF_lim hF_zero))
  exact ⟨xHat, hxHat,
    tendsto_of_strictMono_subseq_tendsto_of_isFejerMonotone hx hxHat (hφ.comp hψ) hxψ⟩

end ProperSpaceConvergence

/-! ### Nontrivial Separation Witnesses -/

section SeparationWitnesses

/-- Positive and negative membership witness on `ℝ` for `sepHyperplane` and `sepHalfspace`:
for base point `1` and normal `2`, `1` lies on the hyperplane, `0` lies strictly inside the
half-space (off the hyperplane), and `3` lies strictly outside the half-space. -/
theorem sepHalfspace_real_witness :
    (1 : ℝ) ∈ sepHyperplane (1 : ℝ) 2 ∧
      (0 : ℝ) ∈ sepHalfspace (1 : ℝ) 2 ∧
      (0 : ℝ) ∉ sepHyperplane (1 : ℝ) 2 ∧
      (3 : ℝ) ∉ sepHalfspace (1 : ℝ) 2 := by
  refine ⟨self_mem_sepHyperplane 1 2, ?_, ?_, ?_⟩
  · simp only [mem_sepHalfspace_iff, RCLike.inner_apply, conj_trivial]
    norm_num
  · simp only [mem_sepHyperplane_iff, RCLike.inner_apply, conj_trivial]
    norm_num
  · simp only [mem_sepHalfspace_iff, RCLike.inner_apply, conj_trivial, not_le]
    norm_num

/-- Exact projection and distance witness on `ℝ` for `projSepHalfspace`: projecting `3` onto
`sepHalfspace (1 : ℝ) 2` yields `1` with `Metric.infDist (3 : ℝ) (sepHalfspace 1 2) = 2`. -/
theorem projSepHalfspace_real_witness :
    projSepHalfspace (1 : ℝ) 2 3 = 1 ∧
      Metric.infDist (3 : ℝ) (sepHalfspace (1 : ℝ) 2) = 2 := by
  have hpos : 0 < ⟪(3 : ℝ) - 1, (2 : ℝ)⟫_ℝ := by
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  refine ⟨?_, ?_⟩
  · simp only [projSepHalfspace_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      smul_eq_mul]
    norm_num
  · rw [infDist_sepHalfspace_eq hpos]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num

/-- Active positive witness for `MonotoneEquation.saddleOperator` on `WithLp 2 (ℝ × ℝ)`: the
bilinear saddle function `(u, v) ↦ u * v` produces the monotone operator
`saddleOperator (fun _ v ↦ v) (fun u _ ↦ u)`. -/
theorem isMonotoneOperator_bilinearSaddle :
    IsMonotoneOperator (saddleOperator (fun _ v : ℝ ↦ v) (fun u _ : ℝ ↦ u)) := by
  refine isMonotoneOperator_saddleOperator (L := fun u v : ℝ ↦ u * v) ?_ ?_
  · intro u u' v
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  · intro u v v'
    simp only [RCLike.inner_apply, conj_trivial]
    linarith

/-- The bilinear saddle operator `(u, v) ↦ (v, -u)` on `WithLp 2 (ℝ × ℝ)` has exact zero set
`{0}`. -/
theorem zeroSet_bilinearSaddle_eq_singleton :
    zeroSet (saddleOperator (fun _ v : ℝ ↦ v) (fun u _ : ℝ ↦ u)) = {0} := by
  ext z
  rw [mem_zeroSet_saddleOperator_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hv, hu⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext hu hv
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Negative witness on `WithLp 2 (ℝ × ℝ)` showing that `MonotoneEquation.saddleOperator` is not
automatically monotone without convex-concave structure: `saddleOperator (fun u _ ↦ -u)
(fun _ v ↦ v)` (arising from the concave-convex quadratic `-u ^ 2 / 2 + v ^ 2 / 2`) fails
`IsMonotoneOperator`. -/
theorem not_isMonotoneOperator_negDiagSaddle :
    ¬ IsMonotoneOperator (saddleOperator (fun u _ : ℝ ↦ -u) (fun _ v : ℝ ↦ v)) := by
  intro hmono
  have h := hmono (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) 0
  rw [WithLp.prod_inner_apply] at h
  change 0 ≤ ⟪(-1 : ℝ) - -(0 : ℝ), (1 : ℝ) - 0⟫_ℝ + ⟪-(0 : ℝ) - -(0 : ℝ), (0 : ℝ) - 0⟫_ℝ at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  norm_num at h

end SeparationWitnesses

end MonotoneEquation
