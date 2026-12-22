module

public import PaperLib.Probability.RandomMeasure.FactorialPoissonConvergence
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# Box Partitions, Box Integrality, and Dyadic Grid-Laplace Bounds on `Fin d → ℝ`

This module provides the geometric, integrality, and dyadic grid-Laplace approximation
infrastructure underlying Kallenberg's simple point-process vague convergence criterion on
`Fin d → ℝ`.

## Main declarations

* `ProbabilityTheory.halfOpenIocBox` (`_def`, `mem_halfOpenIocBox`, `measurableSet_halfOpenIocBox`,
  `isBounded_halfOpenIocBox`, `isCompact_closure_halfOpenIocBox`, `halfOpenIocBox_nonempty_iff`,
  `isBounded_subset_halfOpenIocBox`, `exists_grid_halfOpenIocBox_partition`): half-open boxes in
  `Fin d → ℝ` and regular grid partitions.
* `ProbabilityTheory.dyadicGridLower`, `ProbabilityTheory.dyadicGridUpper`,
  `ProbabilityTheory.dyadicBox`, `ProbabilityTheory.dyadicInnerIndex`,
  `ProbabilityTheory.tendsto_measureReal_diff_dyadicInnerUnion`: dyadic grid boxes and inner
  exhaustions of bounded Borel sets with null frontier.
* `ProbabilityTheory.IsIntValuedOnBoxes` (`_def`, `isIntValuedOnBoxes_zero`,
  `isIntValuedOnBoxes_dirac`, `isIntValuedOnBoxes_add`, `isIntValuedOnBoxes_finset_sum`,
  `isIntValuedOnBoxes_finset_sum_dirac`, `isIntValuedOnBoxes_sum_dirac`,
  `isIntValuedOnBoxes_of_isIntegerValued`): box-count integrality for locally finite measures and
  finite Dirac superpositions.
* `ProbabilityTheory.exists_pos_measureReal_lt_of_isCompact`,
  `ProbabilityTheory.exists_pos_measureReal_halfOpenIocBox_lt_of_isCompact`: uniform small-diameter
  mass bounds on compact sets for diffuse locally finite measures.
* `ProbabilityTheory.tendsto_integral_measureReal_of_tendsto_lintegral`,
  `ProbabilityTheory.abs_exp_neg_setIntegral_sub_sum_le`,
  `ProbabilityTheory.simpleVoidProd_eq_sum`,
  `ProbabilityTheory.abs_exp_neg_sum_sub_simpleVoidProd_le`,
  `ProbabilityTheory.abs_integral_exp_neg_sub_simpleVoidProd_le`: integral and Laplace-functional
  approximation bounds over dyadic box partitions.

## References

* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Half-open boxes and regular grid partitions -/

section HalfOpenBox

/-- Half-open coordinate box `∏ i, (a i, b i]` in `Fin d → ℝ`. -/
def halfOpenIocBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioc (a i) (b i)

/-- Definitional unfolding of `halfOpenIocBox`. -/
theorem halfOpenIocBox_def {d : ℕ} (a b : Fin d → ℝ) :
    halfOpenIocBox a b = Set.univ.pi fun i ↦ Set.Ioc (a i) (b i) := by rfl

@[simp, grind =]
theorem mem_halfOpenIocBox {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ halfOpenIocBox a b ↔ ∀ i, a i < x i ∧ x i ≤ b i := by
  simp [halfOpenIocBox]

/-- Every half-open box `halfOpenIocBox a b` in `Fin d → ℝ` is Borel measurable. -/
theorem measurableSet_halfOpenIocBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (halfOpenIocBox a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Every half-open box `halfOpenIocBox a b` in `Fin d → ℝ` has compact closure. -/
theorem isCompact_closure_halfOpenIocBox {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (closure (halfOpenIocBox a b)) := by
  have hcomp : IsCompact (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcomp.of_isClosed_subset isClosed_closure (hcomp.isClosed.closure_subset_iff.mpr
    fun _ hx i _ ↦ Ioc_subset_Icc_self (hx i (mem_univ i)))

/-- Every half-open box `halfOpenIocBox a b` in `Fin d → ℝ` is bounded. -/
theorem isBounded_halfOpenIocBox {d : ℕ} (a b : Fin d → ℝ) :
    Bornology.IsBounded (halfOpenIocBox a b) :=
  (isCompact_closure_halfOpenIocBox a b).isBounded.subset subset_closure

/-- A half-open box `halfOpenIocBox a b` is nonempty if and only if `a i < b i` in every coordinate.
-/
theorem halfOpenIocBox_nonempty_iff {d : ℕ} (a b : Fin d → ℝ) :
    (halfOpenIocBox a b).Nonempty ↔ ∀ i, a i < b i :=
  ⟨fun ⟨_, hx⟩ i ↦ (mem_halfOpenIocBox.mp hx i).1.trans_le (mem_halfOpenIocBox.mp hx i).2,
   fun h ↦ ⟨b, mem_halfOpenIocBox.mpr fun i ↦ ⟨h i, le_rfl⟩⟩⟩

/-- Every bounded subset of `Fin d → ℝ` is contained in a symmetric half-open box `(-R, R]^d` for
some `R > 0`. -/
theorem isBounded_subset_halfOpenIocBox {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Bornology.IsBounded K) :
    ∃ R > 0, K ⊆ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)).mp hK
  refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
  have hball := Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hx)
  rw [Metric.mem_ball, dist_pi_lt_iff (by positivity : 0 < max R₀ 1)] at hball
  exact mem_halfOpenIocBox.mpr fun i ↦ by
    have hi := abs_lt.mp (by simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using hball i)
    exact ⟨hi.1, hi.2.le⟩

private def gridLower {d : ℕ} (R : ℝ) (m : ℕ) (κ : Fin d → Fin m) (i : Fin d) : ℝ :=
  -R + (κ i : ℝ) * (2 * R / m)

private def gridUpper {d : ℕ} (R : ℝ) (m : ℕ) (κ : Fin d → Fin m) (i : Fin d) : ℝ :=
  -R + ((κ i : ℝ) + 1) * (2 * R / m)

private lemma gridLower_lt_gridUpper {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (κ : Fin d → Fin m) (i : Fin d) : gridLower R m κ i < gridUpper R m κ i := by
  have : 0 < 2 * R / m := div_pos (by linarith) (Nat.cast_pos.mpr hm)
  dsimp only [gridLower, gridUpper]; linarith

private lemma gridUpper_sub_gridLower {d : ℕ} (R : ℝ) (m : ℕ) (κ : Fin d → Fin m) (i : Fin d) :
    gridUpper R m κ i - gridLower R m κ i = 2 * R / m := by
  dsimp only [gridLower, gridUpper]; ring

private lemma pairwise_disjoint_gridBox {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    Pairwise (Disjoint on fun κ : Fin d → Fin m ↦
      halfOpenIocBox (gridLower R m κ) (gridUpper R m κ)) := by
  intro κ₁ κ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  have hdiff : ∃ i, κ₁ i ≠ κ₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hdiff
  have hx₁i := mem_halfOpenIocBox.mp hx₁ i; have hx₂i := mem_halfOpenIocBox.mp hx₂ i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep : (0 : ℝ) < 2 * R / m := by positivity
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have hle : ((κ₁ i : ℕ) + 1 : ℝ) ≤ (κ₂ i : ℝ) := by exact_mod_cast hlt
    have : gridUpper R m κ₁ i ≤ gridLower R m κ₂ i := by dsimp [gridUpper, gridLower]; nlinarith
    linarith [hx₁i.2, hx₂i.1]
  · have hle : ((κ₂ i : ℕ) + 1 : ℝ) ≤ (κ₁ i : ℝ) := by exact_mod_cast hlt
    have : gridUpper R m κ₂ i ≤ gridLower R m κ₁ i := by dsimp [gridUpper, gridLower]; nlinarith
    linarith [hx₂i.2, hx₁i.1]

private lemma iUnion_gridBox {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    (⋃ κ : Fin d → Fin m, halfOpenIocBox (gridLower R m κ) (gridUpper R m κ)) =
      halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hstep : 0 < 2 * R / m := by positivity
  apply Set.Subset.antisymm
  · refine iUnion_subset fun κ x hx ↦ mem_halfOpenIocBox.mpr fun i ↦ ?_
    have hxi := mem_halfOpenIocBox.mp hx i
    have h0 : -R ≤ gridLower R m κ i := by
      dsimp only [gridLower]; linarith [mul_nonneg (Nat.cast_nonneg (κ i : ℕ)) hstep.le]
    have h1 : gridUpper R m κ i ≤ R := by
      dsimp only [gridUpper]
      have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast (κ i).isLt :
        ((κ i : ℕ) + 1 : ℝ) ≤ m) hstep.le
      rw [show (m : ℝ) * (2 * R / m) = 2 * R by field_simp] at hmul; linarith
    exact ⟨h0.trans_lt hxi.1, hxi.2.trans h1⟩
  · intro x hx
    have hcoord (i : Fin d) : ∃ k : Fin m,
        -R + (k : ℝ) * (2 * R / m) < x i ∧ x i ≤ -R + ((k : ℝ) + 1) * (2 * R / m) := by
      have hxi := mem_halfOpenIocBox.mp hx i
      have hrec : ∀ n : ℕ, n < m → x i ≤ -R + ((n : ℝ) + 1) * (2 * R / m) →
          ∃ k : Fin m, -R + (k : ℝ) * (2 * R / m) < x i ∧
            x i ≤ -R + ((k : ℝ) + 1) * (2 * R / m) := by
        intro n; induction n with
        | zero => intro hn hle; exact ⟨⟨0, hn⟩, by simpa using hxi.1, hle⟩
        | succ n ih =>
          intro hn hle; by_cases hle' : x i ≤ -R + ((n : ℝ) + 1) * (2 * R / m)
          · exact ih (Nat.lt_of_succ_lt hn) hle'
          · exact ⟨⟨n + 1, hn⟩, by push_cast; exact lt_of_not_ge hle', hle⟩
      have hlast : x i ≤ -R + (((m - 1 : ℕ) : ℝ) + 1) * (2 * R / m) := by
        have hm1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
        rw [hm1, show (m : ℝ) * (2 * R / m) = 2 * R by field_simp]; linarith [hxi.2]
      exact hrec (m - 1) (Nat.sub_lt hm zero_lt_one) hlast
    choose κ hκ using hcoord; exact Set.mem_iUnion.mpr ⟨κ, mem_halfOpenIocBox.mpr hκ⟩

private lemma dist_lt_of_mem_gridBox {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (κ : Fin d → Fin m) {x y : Fin d → ℝ}
    (hx : x ∈ halfOpenIocBox (gridLower R m κ) (gridUpper R m κ))
    (hy : y ∈ halfOpenIocBox (gridLower R m κ) (gridUpper R m κ)) :
    dist x y < 2 * R / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hstep : 0 < 2 * R / m := by positivity
  rw [dist_pi_lt_iff hstep]; intro i
  have hxi := mem_halfOpenIocBox.mp hx i; have hyi := mem_halfOpenIocBox.mp hy i
  rw [Real.dist_eq, abs_lt]; have := gridUpper_sub_gridLower R m κ i; constructor <;> linarith

private lemma diam_gridBox_le {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (κ : Fin d → Fin m) :
    Metric.diam (halfOpenIocBox (gridLower R m κ) (gridUpper R m κ)) ≤ 2 * R / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦
    (dist_lt_of_mem_gridBox hR hm κ hx hy).le

/-- Regular grid partition of `halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)` into `m ^ d` pairwise
disjoint half-open boxes of side length `2 * R / m` and diameter at most `2 * R / m`. -/
theorem exists_grid_halfOpenIocBox_partition {d : ℕ} {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    ∃ a b : Fin (m ^ d) → Fin d → ℝ,
      (∀ j i, a j i < b j i) ∧
      (∀ j i, b j i - a j i = 2 * R / m) ∧
      Pairwise (Disjoint on fun j ↦ halfOpenIocBox (a j) (b j)) ∧
      (⋃ j, halfOpenIocBox (a j) (b j) = halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)) ∧
      (∀ j, Metric.diam (halfOpenIocBox (a j) (b j)) ≤ 2 * R / m) ∧
      (∀ j, ∀ x ∈ halfOpenIocBox (a j) (b j),
        ∀ y ∈ halfOpenIocBox (a j) (b j), dist x y < 2 * R / m) := by
  let e : (Fin d → Fin m) ≃ Fin (m ^ d) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  refine ⟨fun j ↦ gridLower R m (e.symm j), fun j ↦ gridUpper R m (e.symm j),
    fun j i ↦ gridLower_lt_gridUpper hR hm (e.symm j) i,
    fun j i ↦ gridUpper_sub_gridLower R m (e.symm j) i,
    fun j₁ j₂ hj ↦ pairwise_disjoint_gridBox hR hm (e.symm.injective.ne hj), ?_,
    fun j ↦ diam_gridBox_le hR hm (e.symm j),
    fun j x hx y hy ↦ dist_lt_of_mem_gridBox hR hm (e.symm j) hx hy⟩
  rw [← iUnion_gridBox hR hm]
  exact e.symm.surjective.iUnion_comp fun κ ↦ halfOpenIocBox (gridLower R m κ) (gridUpper R m κ)

end HalfOpenBox

/-! ### Dyadic grid boxes and inner exhaustions -/

section DyadicGrid

/-- Lower corner of the `k`-th dyadic grid cell indexed by `κ` on `(-R, R]^d`. -/
def dyadicGridLower {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) : Fin d → ℝ :=
  gridLower R (2 ^ k) κ

/-- Upper corner of the `k`-th dyadic grid cell indexed by `κ` on `(-R, R]^d`. -/
def dyadicGridUpper {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) : Fin d → ℝ :=
  gridUpper R (2 ^ k) κ

/-- Half-open dyadic grid box at resolution `2 ^ k` on `(-R, R]^d`. -/
def dyadicBox {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) : Set (Fin d → ℝ) :=
  halfOpenIocBox (dyadicGridLower R k κ) (dyadicGridUpper R k κ)

/-- Definitional unfolding of `dyadicBox` as a `halfOpenIocBox`. -/
theorem dyadicBox_def {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) :
    dyadicBox R k κ = halfOpenIocBox (dyadicGridLower R k κ) (dyadicGridUpper R k κ) := by rfl

/-- Strict coordinate ordering of the lower and upper corners of a dyadic grid box. -/
theorem dyadicGridLower_lt_dyadicGridUpper {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (κ : Fin d → Fin (2 ^ k)) (i : Fin d) :
    dyadicGridLower R k κ i < dyadicGridUpper R k κ i :=
  gridLower_lt_gridUpper hR (pow_pos (by norm_num : 0 < 2) k) κ i

/-- Every dyadic grid box is Borel measurable. -/
theorem measurableSet_dyadicBox {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) :
    MeasurableSet (dyadicBox R k κ) :=
  measurableSet_halfOpenIocBox _ _

/-- Every dyadic grid box has compact closure. -/
theorem isCompact_closure_dyadicBox {d : ℕ} (R : ℝ) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) :
    IsCompact (closure (dyadicBox R k κ)) :=
  isCompact_closure_halfOpenIocBox _ _

/-- The upper corner `dyadicGridUpper R k κ` belongs to `dyadicBox R k κ` when `0 < R`. -/
theorem dyadicGridUpper_mem_dyadicBox {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (κ : Fin d → Fin (2 ^ k)) :
    dyadicGridUpper R k κ ∈ dyadicBox R k κ :=
  mem_halfOpenIocBox.mpr fun i ↦ ⟨dyadicGridLower_lt_dyadicGridUpper hR k κ i, le_rfl⟩

/-- Distinct dyadic grid boxes at level `k` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicBox {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Pairwise (Disjoint on fun κ : Fin d → Fin (2 ^ k) ↦ dyadicBox R k κ) :=
  pairwise_disjoint_gridBox hR (pow_pos (by norm_num : 0 < 2) k)

/-- The level-`k` dyadic grid boxes partition `halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)`. -/
theorem iUnion_dyadicBox {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (⋃ κ : Fin d → Fin (2 ^ k), dyadicBox R k κ) =
      halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) :=
  iUnion_gridBox hR (pow_pos (by norm_num : 0 < 2) k)

/-- Every level-`k` dyadic grid box lies inside `halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)`. -/
theorem dyadicBox_subset_halfOpenIocBox {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (κ : Fin d → Fin (2 ^ k)) :
    dyadicBox R k κ ⊆ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) := by
  rw [← iUnion_dyadicBox hR k]; exact Set.subset_iUnion _ κ

/-- Any two points in the same level-`k` dyadic box are at distance `< 2 * R / 2 ^ k`. -/
theorem dist_lt_of_mem_dyadicBox {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (κ : Fin d → Fin (2 ^ k)) {x y : Fin d → ℝ}
    (hx : x ∈ dyadicBox R k κ) (hy : y ∈ dyadicBox R k κ) :
    dist x y < 2 * R / ((2 ^ k : ℕ) : ℝ) :=
  dist_lt_of_mem_gridBox hR (pow_pos (by norm_num : 0 < 2) k) κ hx hy

/-- Every level-`k` dyadic box has diameter at most `2 * R / 2 ^ k`. -/
theorem diam_dyadicBox_le {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) (κ : Fin d → Fin (2 ^ k)) :
    Metric.diam (dyadicBox R k κ) ≤ 2 * R / ((2 ^ k : ℕ) : ℝ) :=
  diam_gridBox_le hR (pow_pos (by norm_num : 0 < 2) k) κ

private lemma dyadicBox_succ_subset {d : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ)
    (κ : Fin d → Fin (2 ^ (k + 1))) :
    dyadicBox R (k + 1) κ ⊆ dyadicBox R k (fun i ↦ ⟨(κ i).val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (κ i).isLt)⟩) := by
  intro x hx; rw [dyadicBox, mem_halfOpenIocBox] at hx ⊢; intro i; have hxi := hx i
  have hstep_pos : (0 : ℝ) < 2 * R / ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  have hstep_eq : 2 * R / ((2 ^ k : ℕ) : ℝ) = 2 * (2 * R / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
    push_cast [pow_succ']; ring
  have hq_low' : (2 * ((κ i).val / 2 : ℕ) : ℝ) ≤ ((κ i).val : ℝ) := by
    exact_mod_cast (by omega : 2 * ((κ i).val / 2) ≤ (κ i).val)
  have hq_hi' : (((κ i).val : ℝ) + 1) ≤ (2 * ((κ i).val / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (κ i).val + 1 ≤ 2 * ((κ i).val / 2 + 1))
  have hlow : dyadicGridLower R k (fun j ↦ ⟨(κ j).val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (κ j).isLt)⟩) i ≤
      dyadicGridLower R (k + 1) κ i := by
    dsimp only [dyadicGridLower, gridLower]; rw [hstep_eq]
    have hmul := mul_le_mul_of_nonneg_right hq_low' hstep_pos.le; push_cast at hmul ⊢; linarith
  have hhi : dyadicGridUpper R (k + 1) κ i ≤ dyadicGridUpper R k (fun j ↦ ⟨(κ j).val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (κ j).isLt)⟩) i := by
    dsimp only [dyadicGridUpper, gridUpper]; rw [hstep_eq]
    have hmul := mul_le_mul_of_nonneg_right hq_hi' hstep_pos.le; push_cast at hmul ⊢; linarith
  exact ⟨hlow.trans_lt hxi.1, hxi.2.trans hhi⟩

/-- Indices of level-`k` dyadic grid boxes whose closures lie inside `interior C`. -/
def dyadicInnerIndex {d : ℕ} (C : Set (Fin d → ℝ)) (R : ℝ) (k : ℕ) :
    Finset (Fin d → Fin (2 ^ k)) :=
  @Finset.filter _ (fun κ ↦ closure (dyadicBox R k κ) ⊆ interior C) (Classical.decPred _)
    Finset.univ

@[simp, grind =]
theorem mem_dyadicInnerIndex {d : ℕ} {C : Set (Fin d → ℝ)} {R : ℝ} {k : ℕ}
    {κ : Fin d → Fin (2 ^ k)} :
    κ ∈ dyadicInnerIndex C R k ↔ closure (dyadicBox R k κ) ⊆ interior C := by
  dsimp only [dyadicInnerIndex]; simp

/-- Every dyadic box indexed in `dyadicInnerIndex C R k` is a subset of `C`. -/
theorem dyadicBox_subset_of_mem_dyadicInnerIndex {d : ℕ} {C : Set (Fin d → ℝ)} {R : ℝ} {k : ℕ}
    {κ : Fin d → Fin (2 ^ k)} (hκ : κ ∈ dyadicInnerIndex C R k) :
    dyadicBox R k κ ⊆ C :=
  subset_closure.trans ((mem_dyadicInnerIndex.mp hκ).trans interior_subset)

/-- For a bounded measurable set `C ⊆ (-R, R]^d` whose frontier is `Λ`-null, the `Λ`-mass outside
the level-`k` inner dyadic exhaustion tends to `0` as `k → ∞`. -/
theorem tendsto_measureReal_diff_dyadicInnerUnion {d : ℕ} {Λ : Measure (Fin d → ℝ)}
    [IsLocallyFiniteMeasure Λ] {C : Set (Fin d → ℝ)} (hCm : MeasurableSet C)
    (hΛfrontier : Λ (frontier C) = 0) {R : ℝ} (hR : 0 < R)
    (hCsub : C ⊆ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)) :
    Tendsto (fun k ↦ Λ.real (C \ ⋃ κ ∈ dyadicInnerIndex C R k, dyadicBox R k κ))
      atTop (𝓝 0) := by
  let U (k : ℕ) : Set (Fin d → ℝ) := ⋃ κ ∈ dyadicInnerIndex C R k, dyadicBox R k κ
  have hU_mono : Monotone U := by
    refine monotone_nat_of_le_succ fun k x hx ↦ ?_
    obtain ⟨κ, hκ_mem, hxκ⟩ := Set.mem_iUnion₂.mp hx
    have hx_box : x ∈ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) :=
      dyadicBox_subset_halfOpenIocBox hR k κ hxκ
    rw [← iUnion_dyadicBox hR (k + 1)] at hx_box
    obtain ⟨κ', hxκ'⟩ := Set.mem_iUnion.mp hx_box
    let par : Fin d → Fin (2 ^ k) := fun i ↦ ⟨(κ' i).val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (κ' i).isLt)⟩
    have hpar_eq : par = κ := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicBox hR k hne)
        (dyadicBox_succ_subset hR k κ' hxκ') hxκ
    have hsub_cl : closure (dyadicBox R (k + 1) κ') ⊆ interior C := by
      refine (closure_mono (dyadicBox_succ_subset hR k κ')).trans ?_
      change closure (dyadicBox R k par) ⊆ interior C
      rw [hpar_eq]; exact mem_dyadicInnerIndex.mp hκ_mem
    exact Set.mem_iUnion₂.mpr ⟨κ', mem_dyadicInnerIndex.mpr hsub_cl, hxκ'⟩
  have hC_fin : Λ C < ∞ := (measure_mono (hCsub.trans subset_closure)).trans_lt
    (isCompact_closure_halfOpenIocBox _ _).measure_lt_top
  have hlim := tendsto_measure_iInter_atTop (μ := Λ) (s := fun k ↦ C \ U k)
    (fun k ↦ (hCm.diff (Finset.measurableSet_biUnion _ fun _ _ ↦
      measurableSet_dyadicBox _ _ _)).nullMeasurableSet)
    (fun _ _ hk ↦ Set.sdiff_subset_sdiff_right (hU_mono hk))
    ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hC_fin).ne⟩
  have hinter_sub : (⋂ k : ℕ, C \ U k) ⊆ frontier C := by
    intro x hx; rw [Set.mem_iInter] at hx; have hxC : x ∈ C := (hx 0).1; by_contra hxfr
    have hxint : x ∈ interior C := by
      have h1 : x ∈ closure C := subset_closure hxC
      by_contra hnot; exact hxfr ⟨h1, hnot⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    have hrad_lim : Tendsto (fun k : ℕ ↦ 2 * R / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
      have heq (k : ℕ) : 2 * R / ((2 ^ k : ℕ) : ℝ) = (2 * R) * (1 / 2 : ℝ) ^ k := by
        push_cast; simp [div_eq_mul_inv]
      simp_rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * R)
    obtain ⟨k, hk⟩ := (hrad_lim.eventually (gt_mem_nhds hr_pos)).exists
    have hx_box : x ∈ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R) := hCsub hxC
    rw [← iUnion_dyadicBox hR k] at hx_box
    obtain ⟨κ, hxκ⟩ := Set.mem_iUnion.mp hx_box
    have hcl_sub : closure (dyadicBox R k κ) ⊆ interior C :=
      (Metric.isClosed_closedBall.closure_subset_iff.mpr fun y hy ↦
        (dist_lt_of_mem_dyadicBox hR k κ hy hxκ).le).trans
        ((Metric.closedBall_subset_ball hk).trans hr_sub)
    exact (hx k).2 (Set.mem_iUnion₂.mpr ⟨κ, mem_dyadicInnerIndex.mpr hcl_sub, hxκ⟩)
  rw [measure_mono_null hinter_sub hΛfrontier] at hlim
  exact ((ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim).congr fun _ ↦ rfl

end DyadicGrid

/-! ### Integer-valuedness on boxes -/

section IntValuedOnBoxes

/-- A measure on `Fin d → ℝ` is integer-valued on boxes if every half-open box has natural-number
measure. -/
def IsIntValuedOnBoxes {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ a b : Fin d → ℝ, ∃ k : ℕ, μ (halfOpenIocBox a b) = k

/-- Definitional characterization of `IsIntValuedOnBoxes`. -/
theorem isIntValuedOnBoxes_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    IsIntValuedOnBoxes μ ↔ ∀ a b : Fin d → ℝ, ∃ k : ℕ, μ (halfOpenIocBox a b) = k :=
  Iff.rfl

/-- The zero measure on `Fin d → ℝ` is integer-valued on boxes. -/
theorem isIntValuedOnBoxes_zero {d : ℕ} : IsIntValuedOnBoxes (0 : Measure (Fin d → ℝ)) :=
  fun _ _ ↦ ⟨0, by simp⟩

/-- A Dirac mass on `Fin d → ℝ` is integer-valued on boxes. -/
theorem isIntValuedOnBoxes_dirac {d : ℕ} (x : Fin d → ℝ) :
    IsIntValuedOnBoxes (Measure.dirac x : Measure (Fin d → ℝ)) := by
  classical
  intro a b; by_cases hx : x ∈ halfOpenIocBox a b
  · exact ⟨1, by simp [Measure.dirac_apply' _ (measurableSet_halfOpenIocBox a b), hx]⟩
  · exact ⟨0, by simp [Measure.dirac_apply' _ (measurableSet_halfOpenIocBox a b), hx]⟩

/-- Integer-valuedness on boxes is closed under measure addition. -/
theorem isIntValuedOnBoxes_add {d : ℕ} {μ ν : Measure (Fin d → ℝ)}
    (hμ : IsIntValuedOnBoxes μ) (hν : IsIntValuedOnBoxes ν) : IsIntValuedOnBoxes (μ + ν) := by
  intro a b; obtain ⟨m, hm⟩ := hμ a b; obtain ⟨n, hn⟩ := hν a b; exact ⟨m + n, by simp [hm, hn]⟩

/-- Finite sums of measures that are integer-valued on boxes remain integer-valued on boxes. -/
theorem isIntValuedOnBoxes_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Fin d → ℝ)) (hμ : ∀ i ∈ s, IsIntValuedOnBoxes (μ i)) :
    IsIntValuedOnBoxes (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntValuedOnBoxes_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isIntValuedOnBoxes_add (hμ i (mem_insert_self i s))
      (ih fun j hj ↦ hμ j (mem_insert_of_mem hj))

/-- Any finite sum of Dirac masses over a `Finset` of points is integer-valued on boxes. -/
theorem isIntValuedOnBoxes_finset_sum_dirac {d : ℕ} (s : Finset (Fin d → ℝ)) :
    IsIntValuedOnBoxes (∑ x ∈ s, Measure.dirac x) :=
  isIntValuedOnBoxes_finset_sum s Measure.dirac fun x _ ↦ isIntValuedOnBoxes_dirac x

/-- Any indexed finite sum of Dirac masses on `Fin d → ℝ` is integer-valued on boxes. -/
theorem isIntValuedOnBoxes_sum_dirac {d : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Fin d → ℝ) :
    IsIntValuedOnBoxes (∑ i ∈ s, Measure.dirac (x i)) :=
  isIntValuedOnBoxes_finset_sum s (fun i ↦ Measure.dirac (x i)) fun i _ ↦
    isIntValuedOnBoxes_dirac (x i)

/-- Every locally finite integer-valued measure on `Fin d → ℝ` is integer-valued on boxes. -/
theorem isIntValuedOnBoxes_of_isIntegerValued {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsLocallyFiniteMeasure μ] (hμ : μ.IsIntegerValued) : IsIntValuedOnBoxes μ := fun a b ↦
  hμ.exists_eq_natCast (measurableSet_halfOpenIocBox a b)
    ((measure_mono subset_closure).trans_lt (isCompact_closure_halfOpenIocBox a b).measure_lt_top)

end IntValuedOnBoxes

/-! ### Diffuse measure small-box mass lemma -/

section DiffuseSmallBox

/-- A diffuse locally finite measure on a metric space gives uniformly small mass to all subsets of
a given compact set that have sufficiently small diameter. -/
theorem exists_pos_measureReal_lt_of_isCompact {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Λ : Measure X} [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ]
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ⊆ K, Metric.diam s < δ → Λ.real s < ε := by
  classical
  have hloc (x : X) : ∃ r > 0, Λ (Metric.ball x (2 * r)) < ENNReal.ofReal ε := by
    obtain ⟨U, hU, hUfin⟩ := Λ.finiteAt_nhds x
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    let B : ℕ → Set X := fun k ↦ Metric.ball x (r₀ / (k + 1 : ℝ))
    have hB_inter : (⋂ k : ℕ, B k) = {x} := by
      ext y; simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff, B]; constructor
      · intro hy; by_contra hne; have hpos : 0 < dist y x := dist_pos.mpr hne
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < dist y x / r₀ by positivity)
        have hlt : r₀ / (k + 1 : ℝ) < dist y x := by
          calc r₀ / (k + 1 : ℝ) = r₀ * (1 / (k + 1 : ℝ)) := by ring
            _ < r₀ * (dist y x / r₀) := mul_lt_mul_of_pos_left hk hr₀
            _ = dist y x := by field_simp
        exact (hy k).not_ge hlt.le
      · rintro rfl k; simpa using div_pos hr₀ (by positivity : (0 : ℝ) < k + 1)
    have hlim := tendsto_measure_iInter_atTop (s := B)
      (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      (fun _ _ hk ↦ Metric.ball_subset_ball (by gcongr))
      ⟨0, ((measure_mono (by simpa [B] using hr₀U)).trans_lt hUfin).ne⟩
    rw [hB_inter, measure_singleton] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨r₀ / (2 * (k + 1 : ℝ)), by positivity, ?_⟩
    rwa [show 2 * (r₀ / (2 * (k + 1 : ℝ))) = r₀ / (k + 1 : ℝ) by field_simp]
  choose rx hrx_pos hrx_lt using hloc
  by_cases hKne : K.Nonempty
  · obtain ⟨t, _, ht_fin, ht_cov⟩ :=
      hK.elim_finite_subcover_image (fun x _ ↦ Metric.isOpen_ball)
        (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hrx_pos x)))
    have ht_ne : ht_fin.toFinset.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne; obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp (ht_cov hx₀)
      exact ⟨c, ht_fin.mem_toFinset.mpr hc⟩
    let δ : ℝ := ht_fin.toFinset.inf' ht_ne rx
    refine ⟨δ, (Finset.lt_inf'_iff ht_ne).mpr fun c _ ↦ hrx_pos c, fun s hsK hdiam ↦ ?_⟩
    by_cases hsne : s.Nonempty
    · obtain ⟨y, hys⟩ := hsne; obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.mp (ht_cov (hsK hys))
      have hδ_le : δ ≤ rx c := Finset.inf'_le rx (ht_fin.mem_toFinset.mpr hct)
      have hs_sub : s ⊆ Metric.ball c (2 * rx c) := fun z hzs ↦ by
        have hzy := Metric.dist_le_diam_of_mem (hK.isBounded.subset hsK) hzs hys
        have hyc' := Metric.mem_ball.mp hyc; rw [Metric.mem_ball]; linarith [dist_triangle z y c]
      rw [Measure.real]
      exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hs_sub).trans_lt (hrx_lt c))
    · rw [Set.not_nonempty_iff_eq_empty.mp hsne]; simpa using hε
  · refine ⟨1, zero_lt_one, fun s hsK _ ↦ ?_⟩
    rw [Set.eq_empty_of_subset hsK (Set.not_nonempty_iff_eq_empty.mp hKne)]; simpa using hε

/-- A diffuse locally finite measure on `Fin d → ℝ` gives uniformly small mass to all half-open
boxes inside a given compact set whose side lengths are sufficiently small. -/
theorem exists_pos_measureReal_halfOpenIocBox_lt_of_isCompact {d : ℕ} {Λ : Measure (Fin d → ℝ)}
    [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ] {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : Fin d → ℝ, halfOpenIocBox a b ⊆ K → (∀ i, b i - a i < δ) →
      Λ.real (halfOpenIocBox a b) < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_measureReal_lt_of_isCompact (Λ := Λ) hK hε
  refine ⟨δ, hδ_pos, fun a b hsub hside ↦ hδ (halfOpenIocBox a b) hsub ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Metric.diam_subsingleton (Set.subsingleton_of_subsingleton)]; exact hδ_pos
  · by_cases hne : (halfOpenIocBox a b).Nonempty
    · have hab := (halfOpenIocBox_nonempty_iff a b).mp hne
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ b i - a i
      have hM_nn : 0 ≤ M := le_trans (sub_pos.mpr (hab ⟨0, hd⟩)).le
        (Finset.le_sup' (fun i ↦ b i - a i) (Finset.mem_univ ⟨0, hd⟩))
      have hdiam_le : Metric.diam (halfOpenIocBox a b) ≤ M := by
        refine Metric.diam_le_of_forall_dist_le hM_nn fun x hx y hy ↦ ?_
        rw [dist_pi_le_iff hM_nn]; intro i
        have hxi := mem_halfOpenIocBox.mp hx i; have hyi := mem_halfOpenIocBox.mp hy i
        have hiM : b i - a i ≤ M := Finset.le_sup' (fun j ↦ b j - a j) (Finset.mem_univ i)
        rw [Real.dist_eq, abs_le]; constructor <;> linarith
      exact hdiam_le.trans_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hside i)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.diam_empty]; exact hδ_pos

end DiffuseSmallBox

/-! ### Dyadic grid-Laplace approximation bounds -/

section GridLaplaceHelpers

private lemma abs_exp_neg_sub_exp_neg_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv))]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact h1 b a hb hba

/-- Convergence of expected `ℝ≥0∞`-masses of random locally finite measures on a relatively compact
Borel set `B` to a finite limit `Λ B < ⊤` implies eventual integrability and convergence of the
real-valued expected masses to `Λ.real B`. -/
theorem tendsto_integral_measureReal_of_tendsto_lintegral
    {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : ∀ n, Measurable (ξ n))
    {Λ : Measure (Fin d → ℝ)} {B : Set (Fin d → ℝ)} (hBm : MeasurableSet B)
    (hBc : IsCompact (closure B)) (hΛB : Λ B < ⊤)
    (hlim : Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) B ∂(P n)) atTop (𝓝 (Λ B))) :
    (∀ᶠ n in atTop, Integrable (fun ω ↦ (ξ n ω : Measure (Fin d → ℝ)).real B) (P n)) ∧
      Tendsto (fun n ↦ ∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real B ∂(P n))
        atTop (𝓝 (Λ.real B)) := by
  have hev := hlim.eventually (gt_mem_nhds hΛB)
  have hmeas (n : ℕ) : Measurable (fun ω ↦ (ξ n ω : Measure (Fin d → ℝ)).real B) :=
    ((Measure.measurable_coe hBm).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal
  have hpt (n : ℕ) (ω : Ω n) : ENNReal.ofReal ((ξ n ω : Measure (Fin d → ℝ)).real B) =
      (ξ n ω : Measure (Fin d → ℝ)) B := by
    rw [Measure.real, ENNReal.ofReal_toReal
      ((measure_mono subset_closure).trans_lt hBc.measure_lt_top).ne]
  have hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ (ξ n ω : Measure (Fin d → ℝ)).real B) (P n) :=
    hev.mono fun n hn ↦ ⟨(hmeas n).aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg, hpt n] using hn⟩
  refine ⟨hint, ((ENNReal.tendsto_toReal hΛB.ne).comp hlim).congr' ?_⟩
  filter_upwards [hint] with n hn
  have heq : ENNReal.ofReal (∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real B ∂(P n)) =
      ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) B ∂(P n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr (hpt n)
  rw [Function.comp_apply, ← heq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Piecewise-constant approximation bound for `exp (-∫_D ψ dμ)` over a finite disjoint family of
measurable subsets `B κ ⊆ D`. -/
theorem abs_exp_neg_setIntegral_sub_sum_le {d : ℕ} {ι : Type*} (μ : Measure (Fin d → ℝ))
    {D : Set (Fin d → ℝ)} (hDm : MeasurableSet D) (hDfin : μ D < ∞)
    {J : Finset ι} {B : ι → Set (Fin d → ℝ)} (hB_meas : ∀ κ, MeasurableSet (B κ))
    (hB_disj : Pairwise (Disjoint on B)) (hB_sub : ∀ κ ∈ J, B κ ⊆ D)
    {ψ : (Fin d → ℝ) → ℝ} (hψ_int : Integrable ψ μ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {a : ι → ℝ} (ha_nn : ∀ κ, 0 ≤ a κ) {η M : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ κ ∈ J, ∀ x ∈ B κ, |ψ x - a κ| ≤ η) (hM : ∀ x, ψ x ≤ M) :
    |Real.exp (-∫ x in D, ψ x ∂μ) - ∏ κ ∈ J, Real.exp (-μ.real (B κ) * a κ)| ≤
      η * μ.real D + M * μ.real (D \ ⋃ κ ∈ J, B κ) := by
  classical
  let E_out : Set (Fin d → ℝ) := D \ ⋃ κ ∈ J, B κ
  have hE_meas : MeasurableSet E_out :=
    hDm.diff (Finset.measurableSet_biUnion J fun κ _ ↦ hB_meas κ)
  have hE_disj : Disjoint (⋃ κ ∈ J, B κ) E_out := disjoint_sdiff_self_right
  have hD_split : (⋃ κ ∈ J, B κ) ∪ E_out = D := Set.union_sdiff_cancel (Set.iUnion₂_subset hB_sub)
  have hprod_eq : ∏ κ ∈ J, Real.exp (-μ.real (B κ) * a κ) =
      Real.exp (-∑ κ ∈ J, μ.real (B κ) * a κ) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun κ _ ↦ by rw [neg_mul]
  rw [hprod_eq]
  refine (abs_exp_neg_sub_exp_neg_le_aux (setIntegral_nonneg hDm fun x _ ↦ hψ_nn x)
    (Finset.sum_nonneg fun κ _ ↦ mul_nonneg measureReal_nonneg (ha_nn κ))).trans ?_
  conv_lhs =>
    rw [← hD_split, setIntegral_union hE_disj hE_meas hψ_int.integrableOn hψ_int.integrableOn,
      integral_biUnion_finset J (fun κ _ ↦ hB_meas κ) (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne)
        (fun κ _ ↦ hψ_int.integrableOn)]
  have hterm (κ : ι) (hκ : κ ∈ J) :
      ∫ x in B κ, (ψ x - a κ) ∂μ = ∫ x in B κ, ψ x ∂μ - μ.real (B κ) * a κ := by
    rw [integral_sub hψ_int.integrableOn
      (integrableOn_const ((measure_mono (hB_sub κ hκ)).trans_lt hDfin).ne),
      setIntegral_const, smul_eq_mul]
  have hsplit_sum :
      (∑ κ ∈ J, ∫ x in B κ, ψ x ∂μ) + ∫ x in E_out, ψ x ∂μ - ∑ κ ∈ J, μ.real (B κ) * a κ =
        (∑ κ ∈ J, ∫ x in B κ, (ψ x - a κ) ∂μ) + ∫ x in E_out, ψ x ∂μ := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]; ring
  rw [hsplit_sum]
  have h1 : |∑ κ ∈ J, ∫ x in B κ, (ψ x - a κ) ∂μ| ≤ η * ∑ κ ∈ J, μ.real (B κ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun κ hκ ↦ ?_).trans
      (by rw [← Finset.mul_sum]))
    have hB_fin : μ (B κ) < ⊤ := (measure_mono (hB_sub κ hκ)).trans_lt hDfin
    calc |∫ x in B κ, (ψ x - a κ) ∂μ| ≤ ∫ x in B κ, |ψ x - a κ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in B κ, η ∂μ := setIntegral_mono_on
          (hψ_int.integrableOn.sub (integrableOn_const hB_fin.ne)).norm
          (integrableOn_const hB_fin.ne) (hB_meas κ) fun x hx ↦ hosc κ hκ x hx
      _ = η * μ.real (B κ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : |∫ x in E_out, ψ x ∂μ| ≤ M * μ.real E_out := by
    have hE_fin : μ E_out < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hDfin
    calc |∫ x in E_out, ψ x ∂μ| ≤ ∫ x in E_out, |ψ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in E_out, M ∂μ := setIntegral_mono_on hψ_int.integrableOn.norm
          (integrableOn_const hE_fin.ne) hE_meas fun x _ ↦ by
            rw [abs_of_nonneg (hψ_nn x)]; exact hM x
      _ = M * μ.real E_out := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hsum_le_D : ∑ κ ∈ J, μ.real (B κ) ≤ μ.real D := by
    rw [← measureReal_biUnion_finset (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne) (fun κ _ ↦ hB_meas κ)
      fun κ hκ ↦ ((measure_mono (hB_sub κ hκ)).trans_lt hDfin).ne]
    exact measureReal_mono (Set.iUnion₂_subset hB_sub) hDfin.ne
  exact (abs_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hsum_le_D hη)) h2)

/-- Inclusion-exclusion expansion of the expected void-indicator product over a finite disjoint
family of measurable sets `B κ`. -/
theorem simpleVoidProd_eq_sum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : Measurable ξ)
    {ι : Type*} [DecidableEq ι] (J : Finset ι) {B : ι → Set (Fin d → ℝ)}
    (hB_meas : ∀ κ, MeasurableSet (B κ)) (hB_disj : Pairwise (Disjoint on B))
    (c : ι → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (fun ω ↦ ∏ κ ∈ J,
        if (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) P ∧
      ∫ ω, (∏ κ ∈ J,
          if (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) ∂P =
        ∑ S ∈ J.powerset,
          ((∏ κ ∈ J \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
            P.real {ω | (ξ ω : Measure (Fin d → ℝ)) (⋃ κ ∈ S, B κ) = 0} := by
  let voidEvent (S : Finset ι) : Set Ω := {ω | (ξ ω : Measure (Fin d → ℝ)) (⋃ κ ∈ S, B κ) = 0}
  have hvoid_meas (S : Finset ι) : MeasurableSet (voidEvent S) :=
    measurableSet_eq_fun ((Measure.measurable_coe (Finset.measurableSet_biUnion S
      fun κ _ ↦ hB_meas κ)).comp (LocallyFiniteMeasure.measurable_toMeasure.comp hξ))
      measurable_const
  let Φ (ω : Ω) : ℝ :=
    ∏ κ ∈ J, if (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)
  have hΦ_expand (ω : Ω) :
      Φ ω = ∑ S ∈ J.powerset,
        ((∏ κ ∈ J \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
          (voidEvent S).indicator (fun _ ↦ (1 : ℝ)) ω := by
    have hfac (κ : ι) :
        (if (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) =
          (1 - Real.exp (-c κ)) * (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω +
            Real.exp (-c κ) := by
      by_cases h0 : (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0
      · have hmem : ω ∈ voidEvent {κ} := by simpa [voidEvent] using h0
        simp [h0, hmem]
      · have hmem : ω ∉ voidEvent {κ} := by simpa [voidEvent] using h0
        simp [h0, hmem]
    calc Φ ω
        = ∏ κ ∈ J, ((1 - Real.exp (-c κ)) * (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω +
            Real.exp (-c κ)) := Finset.prod_congr rfl fun κ _ ↦ hfac κ
      _ = ∑ S ∈ J.powerset, (∏ κ ∈ S, (1 - Real.exp (-c κ)) *
            (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω) *
            (∏ κ ∈ J \ S, Real.exp (-c κ)) := Finset.prod_add _ _ J
      _ = _ := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.prod_mul_distrib]
          have hind : (∏ κ ∈ S, (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω) =
              (voidEvent S).indicator (fun _ ↦ (1 : ℝ)) ω := by
            by_cases hmem : ω ∈ voidEvent S
            · have hprod1 : (∏ κ ∈ S, (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω) = 1 :=
                Finset.prod_eq_one fun κ hκ ↦ Set.indicator_of_mem (by
                  simpa [voidEvent] using measure_mono_null (Set.subset_biUnion_of_mem hκ) hmem) _
              rw [hprod1, Set.indicator_of_mem hmem]
            · have hne : ∃ κ ∈ S, (ξ ω : Measure (Fin d → ℝ)) (B κ) ≠ 0 := by
                by_contra hall; push Not at hall; apply hmem
                change (ξ ω : Measure (Fin d → ℝ)) (⋃ κ ∈ S, B κ) = 0
                rw [measure_biUnion_finset (fun κ₁ _ κ₂ _ hne' ↦ hB_disj hne')
                  (fun κ _ ↦ hB_meas κ)]
                exact Finset.sum_eq_zero fun κ hκ ↦ hall κ hκ
              obtain ⟨κ₀, hκ₀S, hκ₀⟩ := hne
              have hprod0 : (∏ κ ∈ S, (voidEvent {κ}).indicator (fun _ ↦ (1 : ℝ)) ω) = 0 :=
                Finset.prod_eq_zero hκ₀S (Set.indicator_of_notMem (by
                  simpa [voidEvent] using hκ₀) _)
              rw [hprod0, Set.indicator_of_notMem hmem]
          rw [hind]; ring
  have hΦ_int : Integrable Φ P := by
    have hfun : Φ = fun ω ↦ ∑ S ∈ J.powerset,
        ((∏ κ ∈ J \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
          (voidEvent S).indicator (fun _ ↦ (1 : ℝ)) ω := funext hΦ_expand
    rw [hfun]
    exact integrable_finsetSum _ fun S _ ↦
      ((integrable_const (1 : ℝ)).indicator (hvoid_meas S)).const_mul _
  refine ⟨hΦ_int, ?_⟩
  have hfun : Φ = fun ω ↦ ∑ S ∈ J.powerset,
      ((∏ κ ∈ J \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
        (voidEvent S).indicator (fun _ ↦ (1 : ℝ)) ω := funext hΦ_expand
  change ∫ ω, Φ ω ∂P = _
  rw [hfun, integral_finsetSum _ fun S _ ↦
    ((integrable_const (1 : ℝ)).indicator (hvoid_meas S)).const_mul _]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hvoid_meas S), setIntegral_const, smul_eq_mul,
    mul_one]

/-- Simplicity truncation bound comparing the discrete Laplace functional against the binary
void-indicator product for measures taking natural-number values on each cell `B κ`. -/
theorem abs_exp_neg_sum_sub_simpleVoidProd_le {d : ℕ} (μ : Measure (Fin d → ℝ))
    {ι : Type*} (J : Finset ι) {B : ι → Set (Fin d → ℝ)}
    {c : ι → ℝ} (hc : ∀ κ, 0 ≤ c κ) (hint : ∀ κ ∈ J, ∃ m : ℕ, μ (B κ) = m) :
    |Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) -
        ∏ κ ∈ J, (if μ (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ))| ≤
      ∑ κ ∈ J, (μ.real (B κ) - (1 - if μ (B κ) = 0 then (1 : ℝ) else 0)) := by
  classical
  let m : ι → ℕ := fun κ ↦ if hκ : κ ∈ J then (hint κ hκ).choose else 0
  have hm (κ : ι) (hκ : κ ∈ J) : μ (B κ) = m κ := by
    dsimp only [m]; rw [dite_eq_left hκ]; exact (hint κ hκ).choose_spec
  have hterm_ge (κ : ι) (hκ : κ ∈ J) :
      (if 2 ≤ m κ then (1 : ℝ) else 0) ≤
        μ.real (B κ) - (1 - if μ (B κ) = 0 then (1 : ℝ) else 0) := by
    have hreal : μ.real (B κ) = (m κ : ℝ) := by simp [Measure.real, hm κ hκ]
    have h0_iff : μ (B κ) = 0 ↔ m κ = 0 := by rw [hm κ hκ]; simp
    simp_rw [h0_iff, hreal]; rcases m κ with _ | _ | k <;> simp
  by_cases hge2 : ∃ κ ∈ J, 2 ≤ m κ
  · obtain ⟨κ₀, hκ₀, hκ₀2⟩ := hge2
    have h1_le1 : Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun κ _ ↦ mul_nonneg (hc κ) measureReal_nonneg))
    have h2_le1 : ∏ κ ∈ J, (if μ (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) ≤ 1 :=
      Finset.prod_le_one₀
        (fun κ _ ↦ by split_ifs <;> [exact zero_le_one; exact (Real.exp_pos _).le])
        (fun κ _ ↦ by
          split_ifs <;> [exact le_rfl; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc κ))])
    have hdiff_le1 : |Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) -
        ∏ κ ∈ J, (if μ (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ))| ≤ 1 := by
      have h2_nn : 0 ≤ ∏ κ ∈ J, (if μ (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) :=
        Finset.prod_nonneg fun κ _ ↦ by split_ifs <;> [exact zero_le_one; exact (Real.exp_pos _).le]
      rw [abs_le]; constructor <;> linarith [(Real.exp_pos (-∑ κ ∈ J, c κ * μ.real (B κ))).le]
    have hsum_ge1 : (1 : ℝ) ≤
        ∑ κ ∈ J, (μ.real (B κ) - (1 - if μ (B κ) = 0 then (1 : ℝ) else 0)) := by
      calc (1 : ℝ) = (fun κ ↦ if 2 ≤ m κ then (1 : ℝ) else 0) κ₀ := by simp [hκ₀2]
        _ ≤ ∑ κ ∈ J, (fun κ ↦ if 2 ≤ m κ then (1 : ℝ) else 0) κ :=
            Finset.single_le_sum (f := fun κ ↦ if 2 ≤ m κ then (1 : ℝ) else 0)
              (fun κ _ ↦ by split_ifs <;> norm_num) hκ₀
        _ ≤ ∑ κ ∈ J, (μ.real (B κ) - (1 - if μ (B κ) = 0 then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun κ hκ ↦ hterm_ge κ hκ
    exact hdiff_le1.trans hsum_ge1
  · push Not at hge2
    have hprod_eq : Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) =
        ∏ κ ∈ J, Real.exp (-c κ * μ.real (B κ)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun κ _ ↦ by rw [neg_mul]
    have heq_prod : Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) =
        ∏ κ ∈ J, (if μ (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ)) := by
      rw [hprod_eq]; refine Finset.prod_congr rfl fun κ hκ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (hge2 κ hκ)) with hm0 | hm1
      · have h0 : μ (B κ) = 0 := by simpa [hm0] using hm κ hκ
        simp [h0, Measure.real]
      · have h1 : μ (B κ) = 1 := by simpa [hm1] using hm κ hκ
        simp [h1, Measure.real]
    rw [heq_prod, sub_self, abs_zero]
    exact Finset.sum_nonneg fun κ hκ ↦ le_trans (by split_ifs <;> norm_num) (hterm_ge κ hκ)

/-- Integrated dyadic grid-Laplace error bound comparing `E[exp (-∫ f dξ)]` with the expected
void-indicator product over a finite dyadic subgrid `J`. -/
theorem abs_integral_exp_neg_sub_simpleVoidProd_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, IsIntValuedOnBoxes (ξ ω : Measure (Fin d → ℝ)))
    {f : C_c(Fin d → ℝ, ℝ)} (hf : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 0 < R) (k : ℕ)
    {D : Set (Fin d → ℝ)} (hDm : MeasurableSet D) (hDc : IsCompact (closure D))
    (hf_eq : ∀ᵐ ω ∂P, ∫ x, f x ∂(ξ ω : Measure (Fin d → ℝ)) =
      ∫ x in D, f x ∂(ξ ω : Measure (Fin d → ℝ)))
    {J : Finset (Fin d → Fin (2 ^ k))} (hJ_sub : ∀ κ ∈ J, dyadicBox R k κ ⊆ D)
    {η M_f : ℝ} (hη : 0 ≤ η) (hM_f : ∀ x, f x ≤ M_f)
    (hosc : ∀ κ ∈ J, ∀ x ∈ dyadicBox R k κ, |f x - f (dyadicGridUpper R k κ)| ≤ η)
    (hnD : Integrable (fun ω ↦ (ξ ω : Measure (Fin d → ℝ)).real D) P)
    (hnE : Integrable (fun ω ↦ (ξ ω : Measure (Fin d → ℝ)).real (D \ ⋃ κ ∈ J, dyadicBox R k κ)) P)
    (hnB : ∀ κ ∈ J, Integrable (fun ω ↦ (ξ ω : Measure (Fin d → ℝ)).real (dyadicBox R k κ)) P) :
    |∫ ω, Real.exp (-∫ x, f x ∂(ξ ω : Measure (Fin d → ℝ))) ∂P -
        ∫ ω, (∏ κ ∈ J, if (ξ ω : Measure (Fin d → ℝ)) (dyadicBox R k κ) = 0 then (1 : ℝ)
          else Real.exp (-f (dyadicGridUpper R k κ))) ∂P| ≤
      η * ∫ ω, (ξ ω : Measure (Fin d → ℝ)).real D ∂P +
      M_f * ∫ ω, (ξ ω : Measure (Fin d → ℝ)).real (D \ ⋃ κ ∈ J, dyadicBox R k κ) ∂P +
      ∑ κ ∈ J, (∫ ω, (ξ ω : Measure (Fin d → ℝ)).real (dyadicBox R k κ) ∂P -
        (1 - P.real {ω | (ξ ω : Measure (Fin d → ℝ)) (dyadicBox R k κ) = 0})) := by
  classical
  let B : (Fin d → Fin (2 ^ k)) → Set (Fin d → ℝ) := dyadicBox R k
  let c := fun κ ↦ f (dyadicGridUpper R k κ)
  let E_out := D \ ⋃ κ ∈ J, B κ
  have hB_meas (κ) : MeasurableSet (B κ) := measurableSet_dyadicBox R k κ
  have hB_disj : Pairwise (Disjoint on B) := pairwise_disjoint_dyadicBox hR k
  have hvoid_meas (κ) : MeasurableSet {ω | (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe (hB_meas κ)).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp hξ)) measurable_const
  let Φ (ω : Ω) : ℝ :=
    ∏ κ ∈ J, if (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0 then 1 else Real.exp (-c κ)
  have hΦ_int : Integrable Φ P := (simpleVoidProd_eq_sum hξ J hB_meas hB_disj c P).1
  have hf_int : Integrable (fun ω ↦ Real.exp (-∫ x, f x ∂(ξ ω : Measure (Fin d → ℝ)))) P :=
    Integrable.of_bound
      ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp hξ
        ).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
  let Rhs (ω : Ω) : ℝ := η * (ξ ω : Measure (Fin d → ℝ)).real D +
    M_f * (ξ ω : Measure (Fin d → ℝ)).real E_out +
    ∑ κ ∈ J, ((ξ ω : Measure (Fin d → ℝ)).real (B κ) -
      (1 - ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator (fun _ ↦ (1 : ℝ)) ω))
  have h1 : Integrable (fun ω ↦ η * (ξ ω : Measure (Fin d → ℝ)).real D) P := hnD.const_mul η
  have h2 : Integrable (fun ω ↦ M_f * (ξ ω : Measure (Fin d → ℝ)).real E_out) P := hnE.const_mul M_f
  have h12 : Integrable (fun ω ↦ η * (ξ ω : Measure (Fin d → ℝ)).real D +
      M_f * (ξ ω : Measure (Fin d → ℝ)).real E_out) P := h1.add h2
  have h1m (κ) : Integrable (fun ω ↦
      1 - ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const 1).sub ((integrable_const 1).indicator (hvoid_meas κ))
  have hterm_int (κ) (hκ : κ ∈ J) : Integrable (fun ω ↦ (ξ ω : Measure (Fin d → ℝ)).real (B κ) -
      (1 - ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
    (hnB κ hκ).sub (h1m κ)
  have h3 : Integrable (fun ω ↦ ∑ κ ∈ J, ((ξ ω : Measure (Fin d → ℝ)).real (B κ) -
      (1 - ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator
        (fun _ ↦ (1 : ℝ)) ω))) P :=
    integrable_finsetSum J hterm_int
  have hRhs_int : Integrable Rhs P := h12.add h3
  have hRhs_eq : ∫ ω, Rhs ω ∂P = η * ∫ ω, (ξ ω : Measure (Fin d → ℝ)).real D ∂P +
      M_f * ∫ ω, (ξ ω : Measure (Fin d → ℝ)).real E_out ∂P +
      ∑ κ ∈ J, (∫ ω, (ξ ω : Measure (Fin d → ℝ)).real (B κ) ∂P -
        (1 - P.real {ω | (ξ ω : Measure (Fin d → ℝ)) (B κ) = 0})) := by
    dsimp only [Rhs]
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
    congr 1
    rw [integral_finsetSum J hterm_int]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [integral_sub (hnB κ hκ) (h1m κ),
      integral_sub (integrable_const 1) ((integrable_const 1).indicator (hvoid_meas κ)),
      integral_const, probReal_univ, one_smul, integral_indicator (hvoid_meas κ),
      setIntegral_const, smul_eq_mul, mul_one]
  have hae_pt : ∀ᵐ ω ∂P, |Real.exp (-∫ x, f x ∂(ξ ω : Measure (Fin d → ℝ))) - Φ ω| ≤ Rhs ω := by
    filter_upwards [hf_eq, hint] with ω hω_eq hω_int
    let μ : Measure (Fin d → ℝ) := (ξ ω : Measure (Fin d → ℝ))
    have hStepA : |Real.exp (-∫ x, f x ∂μ) - Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ))| ≤
        η * μ.real D + M_f * μ.real E_out := by
      have hprod_eq : ∏ κ ∈ J, Real.exp (-μ.real (B κ) * c κ) =
          Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_congr rfl fun κ _ ↦ by rw [neg_mul, mul_comm]
      rw [hω_eq, ← hprod_eq]
      exact abs_exp_neg_setIntegral_sub_sum_le μ hDm
        ((measure_mono subset_closure).trans_lt hDc.measure_lt_top) hB_meas hB_disj hJ_sub
        f.integrable hf (fun κ ↦ hf (dyadicGridUpper R k κ)) hη hosc hM_f
    have hStepB : |Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ)) - Φ ω| ≤
        ∑ κ ∈ J, (μ.real (B κ) - (1 - ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator
          (fun _ ↦ (1 : ℝ)) ω)) := by
      have hind (κ) : ({ω' | (ξ ω' : Measure (Fin d → ℝ)) (B κ) = 0}).indicator
          (fun _ ↦ (1 : ℝ)) ω = if μ (B κ) = 0 then (1 : ℝ) else 0 := by
        by_cases h0 : μ (B κ) = 0 <;> simp [μ, h0]
      simp_rw [hind]
      exact abs_exp_neg_sum_sub_simpleVoidProd_le μ J (fun κ ↦ hf (dyadicGridUpper R k κ))
        fun κ _ ↦ hω_int (dyadicGridLower R k κ) (dyadicGridUpper R k κ)
    exact (abs_sub_le _ (Real.exp (-∑ κ ∈ J, c κ * μ.real (B κ))) _).trans
      (add_le_add hStepA hStepB)
  rw [← hRhs_eq, ← integral_sub hf_int hΦ_int]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hf_int.sub hΦ_int).norm hRhs_int hae_pt)

end GridLaplaceHelpers

end ProbabilityTheory
