module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularLattice
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Graver Bases, Conformal Decompositions, and Separable Convex Augmentation

This module develops the general theory of conformal partial orders, orthant-Hilbert decompositions,
Graver bases, Cook–Fonlupt–Schrijver and Sebő conformal cardinality bounds, test sets, separable
convex optimality, and exact Graver-best augmentation for box-constrained linear integer systems:

- **Conformal partial order**: `ConformalLe`, `ConformalLt`, and `SameOrthant` over linearly ordered
  rings, coordinatewise monotonicity, $\ell_1$-norm strict monotonicity, and conformal partial-sum
  box containment.
- **Orthants and sign vectors**: `orthant` indexed by `n → Bool`, additive and nonnegative scaling
  closure, sign-vector covering, and conformal order characterization inside a fixed orthant.
- **Graver bases and Hilbert bases**: `Matrix.graverBasis` as $\sqsubseteq$-minimal nonzero elements
  of `LinearMap.ker A.mulVecLin`, the orthant-Hilbert decomposition
  `Matrix.graverBasis_eq_biUnion_hilbertBasis` reusing `Matrix.hilbertBasis`, and finiteness
  `Matrix.graverBasis_finite` via Dickson's lemma (`Set.IsPWO.pi`).
- **Unconditional conformal Graver decomposition and cardinality bounds**:
  `Matrix.exists_conformal_graver_sum`, the Cook–Fonlupt–Schrijver bound
  `Matrix.exists_conformal_graver_sum_card_le_two_mul_finrank_sub_one` ($r \le 2k - 1$), the Sebő
  bound `Matrix.exists_conformal_graver_sum_card_le_two_mul_sub_two` ($r \le 2n - 2$ for $n \ge 2$),
  and a sharp $n = 1$ counterexample showing $n \ge 2$ is necessary.
- **Box-constrained feasibility, test sets, separable convexity, and augmentation**:
  `Matrix.feasibleSet`, `IsTestSet`, finite kernel-box test sets, conformal bounded trajectory
  `Matrix.conformal_partial_sum_mem_feasibleSet`, Graver test-set optimality for separable convex
  objectives `Matrix.graverBasis_isTestSet_separable_convex`, exact well-founded Graver-best
  augmentation `graverBestAugment`, and nontrivial `Fin 2` separation witnesses.

## Main declarations

- `ConformalLe`, `ConformalLt`, `SameOrthant`, `conformalLe_sum_of_conformalLe`,
  `add_sum_mem_Icc_of_conformalLe`: conformal partial order, sign compatibility, and box
  containment.
- `orthant`, `sameOrthant_iff_exists_orthant`, `conformalLe_iff_of_mem_orthant`: coordinate
  orthants and sign-vector covering.
- `Matrix.graverBasis`, `Matrix.graverBasis_eq_biUnion_hilbertBasis`, `Matrix.graverBasis_finite`:
  Graver basis, orthant-Hilbert identity, and Dickson finiteness.
- `Matrix.exists_conformal_graver_sum`,
  `Matrix.exists_conformal_graver_sum_card_le_two_mul_finrank_sub_one`,
  `Matrix.exists_conformal_graver_sum_card_le_two_mul_sub_two`,
  `Matrix.not_exists_conformal_graver_sum_card_le_two_mul_sub_two_fin_one`:
  conformal Graver decomposition, $2k - 1$ and $2n - 2$ bounds, and $n = 1$ sharpness.
- `Matrix.feasibleSet`, `IsTestSet`, `Matrix.conformal_partial_sum_mem_feasibleSet`,
  `Matrix.graverBasis_isTestSet_separable_convex`,
  `Matrix.graverBasis_inter_Icc_isTestSet_separable_convex`, `graverBestAugment`,
  `graverBestAugment_isMinOn`: test sets, separable convex optimality, and Graver-best augmentation.

## References

* Wenbo Liu, Akang Wang, Wenguo Yang, *Parallel Graver Basis Extraction for Nonlinear Integer
  Optimization*, arXiv:2412.13576 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Conformal partial order and sign compatibility -/

section ConformalOrder

variable {ι R : Type*}

/-- The conformal (sign-compatible coordinatewise) partial order on `ι → R`: `x` is conformally
below `y` when every coordinate satisfies `0 ≤ x i * y i` and `|x i| ≤ |y i|`. -/
def ConformalLe [Ring R] [LinearOrder R] (x y : ι → R) : Prop :=
  ∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i|

lemma conformalLe_def [Ring R] [LinearOrder R] (x y : ι → R) :
    ConformalLe x y = ∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i| := rfl

@[simp, grind =]
lemma conformalLe_iff [Ring R] [LinearOrder R] {x y : ι → R} :
    ConformalLe x y ↔ ∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i| := Iff.rfl

/-- Strict conformal order: `x` is conformally below `y` and `x ≠ y`. -/
def ConformalLt [Ring R] [LinearOrder R] (x y : ι → R) : Prop := ConformalLe x y ∧ x ≠ y

lemma conformalLt_def [Ring R] [LinearOrder R] (x y : ι → R) :
    ConformalLt x y = (ConformalLe x y ∧ x ≠ y) := rfl

@[simp, grind =]
lemma conformalLt_iff [Ring R] [LinearOrder R] {x y : ι → R} :
    ConformalLt x y ↔ ConformalLe x y ∧ x ≠ y := Iff.rfl

/-- Sign compatibility (same-orthant relation) on `ι → R`: `0 ≤ x i * y i` in every coordinate. -/
def SameOrthant [Mul R] [Zero R] [LE R] (x y : ι → R) : Prop := ∀ i, 0 ≤ x i * y i

lemma sameOrthant_def [Mul R] [Zero R] [LE R] (x y : ι → R) :
    SameOrthant x y = ∀ i, 0 ≤ x i * y i := rfl

@[simp, grind =]
lemma sameOrthant_iff [Mul R] [Zero R] [LE R] {x y : ι → R} :
    SameOrthant x y ↔ ∀ i, 0 ≤ x i * y i := Iff.rfl

/-- Coordinatewise absolute-value monotonicity for `ConformalLe`. -/
theorem ConformalLe.abs_le [Ring R] [LinearOrder R] {x y : ι → R}
    (h : ConformalLe x y) (i : ι) : |x i| ≤ |y i| := (h i).2

/-- Negation preserves `ConformalLe`. -/
theorem ConformalLe.neg [Ring R] [LinearOrder R] {x y : ι → R}
    (h : ConformalLe x y) : ConformalLe (-x) (-y) :=
  fun i ↦ by simpa [neg_mul_neg, abs_neg] using h i

section OrderedRing

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Reflexivity of `ConformalLe`. -/
theorem conformalLe_refl (x : ι → R) : ConformalLe x x :=
  fun i ↦ ⟨mul_self_nonneg (x i), le_rfl⟩

/-- `0` is the bottom element of `ConformalLe`. -/
theorem zero_conformalLe (x : ι → R) : ConformalLe 0 x := fun i ↦ ⟨by simp, by simp⟩

/-- Only `0` is conformally below `0`. -/
theorem conformalLe_zero_iff {x : ι → R} : ConformalLe x 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp (by simpa using (h i).2),
    by rintro rfl; exact conformalLe_refl 0⟩

/-- Lower coordinate bound `min 0 (y i) ≤ x i` for `ConformalLe x y`. -/
theorem ConformalLe.min_zero_le {x y : ι → R} (h : ConformalLe x y) (i : ι) :
    min 0 (y i) ≤ x i := by
  obtain ⟨hmul, habs⟩ := h i
  by_cases hy : 0 ≤ y i
  · rw [min_eq_left hy]
    by_cases hy0 : y i = 0
    · exact le_of_eq (abs_nonpos_iff.mp (by simpa [hy0] using habs)).symm
    · exact nonneg_of_mul_nonneg_left hmul (lt_of_le_of_ne hy (Ne.symm hy0))
  · push Not at hy; rw [min_eq_right hy.le]
    have h1 := neg_le_of_abs_le habs; rwa [abs_of_neg hy, neg_neg] at h1

/-- Upper coordinate bound `x i ≤ max 0 (y i)` for `ConformalLe x y`. -/
theorem ConformalLe.le_max_zero {x y : ι → R} (h : ConformalLe x y) (i : ι) :
    x i ≤ max 0 (y i) := by
  obtain ⟨hmul, habs⟩ := h i
  by_cases hy : 0 ≤ y i
  · rw [max_eq_right hy]; have h1 := le_of_abs_le habs; rwa [abs_of_nonneg hy] at h1
  · push Not at hy; rw [max_eq_left hy.le]; exact nonpos_of_mul_nonneg_left hmul hy

/-- Antisymmetry of `ConformalLe`. -/
theorem conformalLe_antisymm {x y : ι → R} (hxy : ConformalLe x y) (hyx : ConformalLe y x) :
    x = y := by
  funext i
  rcases abs_eq_abs.mp (le_antisymm (hxy i).2 (hyx i).2) with heq | hneg
  · exact heq
  · have hmul := (hxy i).1; rw [hneg, neg_mul] at hmul
    have hy0 : y i = 0 :=
      mul_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hmul) (mul_self_nonneg (y i)))
    simp [hneg, hy0]

/-- Transitivity of `ConformalLe`. -/
theorem conformalLe_trans {x y z : ι → R} (hxy : ConformalLe x y) (hyz : ConformalLe y z) :
    ConformalLe x z := by
  intro i
  refine ⟨?_, le_trans (hxy i).2 (hyz i).2⟩
  by_cases hy : y i = 0
  · have hx0 : x i = 0 := by simpa [hy] using (hxy i).2
    simp [hx0]
  · rcases lt_or_gt_of_ne hy with hy' | hy'
    · exact mul_nonneg_of_nonpos_of_nonpos
        (nonpos_of_mul_nonneg_left (hxy i).1 hy') (nonpos_of_mul_nonneg_right (hyz i).1 hy')
    · exact mul_nonneg
        (nonneg_of_mul_nonneg_left (hxy i).1 hy') (nonneg_of_mul_nonneg_right (hyz i).1 hy')

/-- If `x` is conformally below `y`, then the remainder `y - x` is also conformally below `y`. -/
theorem ConformalLe.sub_conformalLe {x y : ι → R} (h : ConformalLe x y) :
    ConformalLe (y - x) y := by
  intro i
  have hlo := h.min_zero_le i; have hhi := h.le_max_zero i
  by_cases hy : 0 ≤ y i
  · rw [min_eq_left hy] at hlo; rw [max_eq_right hy] at hhi
    have hd : 0 ≤ y i - x i := sub_nonneg.mpr hhi
    exact ⟨mul_nonneg hd hy, by
      rw [Pi.sub_apply, abs_of_nonneg hd, abs_of_nonneg hy]; exact sub_le_self (y i) hlo⟩
  · push Not at hy; rw [min_eq_right hy.le] at hlo; rw [max_eq_left hy.le] at hhi
    have hd : y i - x i ≤ 0 := sub_nonpos.mpr hlo
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hd hy.le, by
      rw [Pi.sub_apply, abs_of_nonpos hd, abs_of_neg hy]
      exact neg_le_neg (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hhi))⟩

/-- Adding a sign-compatible vector stays conformally above each summand. -/
theorem ConformalLe.add_of_sameSign {x y : ι → R} (h : SameOrthant x y) :
    ConformalLe x (x + y) := by
  intro i
  by_cases hx : 0 ≤ x i
  · by_cases hx0 : x i = 0
    · simp [hx0]
    · have hy : 0 ≤ y i := nonneg_of_mul_nonneg_right (h i) (lt_of_le_of_ne hx (Ne.symm hx0))
      exact ⟨mul_nonneg hx (add_nonneg hx hy), by
        rw [Pi.add_apply, abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx hy)]
        exact le_add_of_nonneg_right hy⟩
  · push Not at hx
    have hy : y i ≤ 0 := nonpos_of_mul_nonneg_right (h i) hx
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hx.le (add_nonpos hx.le hy), by
      rw [Pi.add_apply, abs_of_neg hx, abs_of_nonpos (add_nonpos hx.le hy)]
      exact neg_le_neg (add_le_of_nonpos_right hy)⟩

/-- Casting integer vectors into a linearly ordered ring preserves and reflects `ConformalLe`. -/
theorem ConformalLe.map_intCast_iff {x y : ι → ℤ} :
    ConformalLe (fun i ↦ (x i : R)) (fun i ↦ (y i : R)) ↔ ConformalLe x y :=
  forall_congr' fun i ↦ by
    rw [← Int.cast_mul, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le]
    exact and_congr (by rw [← Int.cast_zero, Int.cast_le]) Iff.rfl

/-- Coordinatewise `natAbs` additivity for a conformal integer decomposition `x ⊑ y`. -/
lemma ConformalLe.natAbs_sub_add {x y : ι → ℤ} (h : ConformalLe x y) (i : ι) :
    (y i - x i).natAbs + (x i).natAbs = (y i).natAbs := by
  have hlo := h.min_zero_le i; have hhi := h.le_max_zero i
  by_cases hy : 0 ≤ y i
  · rw [min_eq_left hy] at hlo; rw [max_eq_right hy] at hhi; omega
  · push Not at hy; rw [min_eq_right hy.le] at hlo; rw [max_eq_left hy.le] at hhi; omega

/-- Monotonicity of the integer $\ell_1$-norm under `ConformalLe`. -/
theorem ConformalLe.sum_natAbs_le [Fintype ι] {x y : ι → ℤ} (h : ConformalLe x y) :
    ∑ i, (x i).natAbs ≤ ∑ i, (y i).natAbs :=
  Finset.sum_le_sum fun i _ ↦ by have := h.natAbs_sub_add i; omega

/-- Strict monotonicity of the integer $\ell_1$-norm under `ConformalLt`. -/
theorem ConformalLt.sum_natAbs_lt [Fintype ι] {x y : ι → ℤ} (h : ConformalLt x y) :
    ∑ i, (x i).natAbs < ∑ i, (y i).natAbs := by
  have hsub : ∑ i, (y i - x i).natAbs + ∑ i, (x i).natAbs = ∑ i, (y i).natAbs := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h.1.natAbs_sub_add i
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i - x i ≠ 0 := by
    by_contra hall; push Not at hall; exact h.2 (funext fun i ↦ by linarith [hall i])
  have hpos : 0 < ∑ i, (y i - x i).natAbs :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, Int.natAbs_pos.mpr hi₀⟩
  omega

end OrderedRing

/-- Every partial nonnegative integer combination of a conformal decomposition `d = ∑ c k • g k`
is conformally below `d`. -/
theorem conformalLe_sum_of_conformalLe {ι κ : Type*} {s : Finset κ} {g : κ → ι → ℤ}
    {c μ : κ → ℕ} {d : ι → ℤ} (hd : d = ∑ k ∈ s, (c k : ℤ) • g k)
    (hconf : ∀ k ∈ s, ConformalLe (g k) d) (hμ : ∀ k ∈ s, μ k ≤ c k) :
    ConformalLe (∑ k ∈ s, (μ k : ℤ) • g k) d := by
  intro i
  have hdi : d i = ∑ k ∈ s, (c k : ℤ) * g k i := by rw [hd]; simp [Finset.sum_apply]
  have hsi : (∑ k ∈ s, (μ k : ℤ) • g k) i = ∑ k ∈ s, (μ k : ℤ) * g k i := by
    simp [Finset.sum_apply]
  rw [hsi]
  by_cases hsign : 0 ≤ d i
  · have hg : ∀ k ∈ s, 0 ≤ g k i := fun k hk ↦ by
      have := (hconf k hk).min_zero_le i; rwa [min_eq_left hsign] at this
    have hnn : 0 ≤ ∑ k ∈ s, (μ k : ℤ) * g k i :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) (hg k hk)
    have hle : ∑ k ∈ s, (μ k : ℤ) * g k i ≤ d i := by
      rw [hdi]; exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hμ k hk)) (hg k hk)
    exact ⟨mul_nonneg hnn hsign, by rw [abs_of_nonneg hnn, abs_of_nonneg hsign]; exact hle⟩
  · push Not at hsign
    have hg : ∀ k ∈ s, g k i ≤ 0 := fun k hk ↦ by
      have := (hconf k hk).le_max_zero i; rwa [max_eq_left hsign.le] at this
    have hnp : ∑ k ∈ s, (μ k : ℤ) * g k i ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hg k hk)
    have hge : d i ≤ ∑ k ∈ s, (μ k : ℤ) * g k i := by
      rw [hdi]; exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (hμ k hk)) (hg k hk)
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hnp hsign.le,
      by rw [abs_of_nonpos hnp, abs_of_neg hsign]; linarith⟩

/-- Conformal partial-sum box containment: if `xBar, x ∈ Set.Icc l u` and `x - xBar` is decomposed
conformally as `∑ k ∈ s, (c k : ℤ) • g k`, then every partial sum with `μ k ≤ c k` remains in
`Set.Icc l u`. -/
theorem add_sum_mem_Icc_of_conformalLe {ι κ : Type*} {s : Finset κ} {g : κ → ι → ℤ}
    {c μ : κ → ℕ} {l u xBar x : ι → ℤ} (hxBar : xBar ∈ Set.Icc l u) (hx : x ∈ Set.Icc l u)
    (hd : x - xBar = ∑ k ∈ s, (c k : ℤ) • g k)
    (hconf : ∀ k ∈ s, ConformalLe (g k) (x - xBar)) (hμ : ∀ k ∈ s, μ k ≤ c k) :
    xBar + ∑ k ∈ s, (μ k : ℤ) • g k ∈ Set.Icc l u := by
  have hpart := conformalLe_sum_of_conformalLe hd hconf hμ
  constructor <;> intro i
  · have hlo := hpart.min_zero_le i; have := hxBar.1 i; have := hx.1 i
    simp only [Pi.sub_apply, Pi.add_apply] at hlo ⊢
    rcases le_total 0 (x i - xBar i) with h | h
    · rw [min_eq_left h] at hlo; linarith
    · rw [min_eq_right h] at hlo; linarith
  · have hhi := hpart.le_max_zero i; have := hxBar.2 i; have := hx.2 i
    simp only [Pi.sub_apply, Pi.add_apply] at hhi ⊢
    rcases le_total 0 (x i - xBar i) with h | h
    · rw [max_eq_right h] at hhi; linarith
    · rw [max_eq_left h] at hhi; linarith

end ConformalOrder

/-! ### Orthants and sign vectors -/

section Orthants

variable {n : Type*}

/-- The closed orthant of `n → ℝ` determined by a sign vector `s : n → Bool`, where `true`
corresponds to nonnegative coordinates and `false` to nonpositive coordinates. -/
def orthant (s : n → Bool) : Set (n → ℝ) :=
  {x | ∀ i, 0 ≤ (if s i then (1 : ℝ) else -1) * x i}

lemma orthant_def (s : n → Bool) :
    orthant s = {x | ∀ i, 0 ≤ (if s i then (1 : ℝ) else -1) * x i} := rfl

@[simp, grind =]
lemma mem_orthant_iff {s : n → Bool} {x : n → ℝ} :
    x ∈ orthant s ↔ ∀ i, 0 ≤ (if s i then (1 : ℝ) else -1) * x i := Iff.rfl

private lemma orthant_coord_true {s : n → Bool} {x : n → ℝ} {i : n}
    (hx : x ∈ orthant s) (hs : s i = true) : 0 ≤ x i := by simpa [hs] using hx i

private lemma orthant_coord_false {s : n → Bool} {x : n → ℝ} {i : n}
    (hx : x ∈ orthant s) (hs : s i = false) : x i ≤ 0 := by simpa [hs] using hx i

/-- `0` lies in every orthant. -/
theorem zero_mem_orthant (s : n → Bool) : (0 : n → ℝ) ∈ orthant s := fun _ ↦ by simp

/-- Each orthant is closed under vector addition. -/
theorem add_mem_orthant {s : n → Bool} {x y : n → ℝ} (hx : x ∈ orthant s) (hy : y ∈ orthant s) :
    x + y ∈ orthant s := fun i ↦ by simpa [mul_add] using add_nonneg (hx i) (hy i)

/-- Each orthant is closed under nonnegative scalar multiplication. -/
theorem smul_mem_orthant {s : n → Bool} {c : ℝ} {x : n → ℝ} (hc : 0 ≤ c) (hx : x ∈ orthant s) :
    c • x ∈ orthant s := fun i ↦ by simpa [mul_left_comm] using mul_nonneg hc (hx i)

/-- Every vector in `n → ℝ` belongs to at least one closed orthant. -/
theorem exists_orthant_mem (x : n → ℝ) : ∃ s : n → Bool, x ∈ orthant s := by
  classical
  refine ⟨fun i ↦ decide (0 ≤ x i), fun i ↦ ?_⟩
  by_cases h : 0 ≤ x i
  · simp [h]
  · push Not at h; simp [not_le.mpr h, h.le]

/-- Two vectors are sign-compatible if and only if they belong to a common closed orthant. -/
theorem sameOrthant_iff_exists_orthant {x y : n → ℝ} :
    SameOrthant x y ↔ ∃ s : n → Bool, x ∈ orthant s ∧ y ∈ orthant s := by
  classical
  constructor
  · intro h
    refine ⟨fun i ↦ decide (0 ≤ x i ∧ 0 ≤ y i), fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : 0 ≤ x i ∧ 0 ≤ y i
      · simp [hi]
      · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_nonneg]
        by_contra hpos; push Not at hpos
        exact hi ⟨hpos.le, nonneg_of_mul_nonneg_right (h i) hpos⟩
    · by_cases hi : 0 ≤ x i ∧ 0 ≤ y i
      · simp [hi]
      · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_nonneg]
        by_contra hpos; push Not at hpos
        exact hi ⟨nonneg_of_mul_nonneg_left (h i) hpos, hpos.le⟩
  · rintro ⟨s, hx, hy⟩ i
    cases hs : s i
    · exact mul_nonneg_of_nonpos_of_nonpos (orthant_coord_false hx hs) (orthant_coord_false hy hs)
    · exact mul_nonneg (orthant_coord_true hx hs) (orthant_coord_true hy hs)

/-- Inside a fixed orthant, `ConformalLe x y` is equivalent to `y - x` lying in the same orthant. -/
theorem conformalLe_iff_of_mem_orthant {s : n → Bool} {x y : n → ℝ}
    (hx : x ∈ orthant s) (hy : y ∈ orthant s) :
    ConformalLe x y ↔ y - x ∈ orthant s := by
  constructor
  · intro h i
    cases hs : s i
    · have hlo := h.min_zero_le i; rw [min_eq_right (orthant_coord_false hy hs)] at hlo
      simpa [hs] using sub_nonpos.mpr hlo
    · have hhi := h.le_max_zero i; rw [max_eq_right (orthant_coord_true hy hs)] at hhi
      simpa [hs] using sub_nonneg.mpr hhi
  · intro hsub i
    cases hs : s i
    · have hxi := orthant_coord_false hx hs; have hyi := orthant_coord_false hy hs
      have hsi := orthant_coord_false hsub hs; simp only [Pi.sub_apply] at hsi
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hxi hyi,
        by rw [abs_of_nonpos hxi, abs_of_nonpos hyi]; linarith⟩
    · have hxi := orthant_coord_true hx hs; have hyi := orthant_coord_true hy hs
      have hsi := orthant_coord_true hsub hs; simp only [Pi.sub_apply] at hsi
      exact ⟨mul_nonneg hxi hyi, by rw [abs_of_nonneg hxi, abs_of_nonneg hyi]; linarith⟩

/-- Any two vectors in the same orthant satisfy `ConformalLe x (x + y)`. -/
theorem conformalLe_add_left_of_mem_orthant {s : n → Bool} {x y : n → ℝ}
    (hx : x ∈ orthant s) (hy : y ∈ orthant s) : ConformalLe x (x + y) :=
  ConformalLe.add_of_sameSign (sameOrthant_iff_exists_orthant.mpr ⟨s, hx, hy⟩)

/-- If `y ∈ orthant s` and `ConformalLe x y`, then both `x` and `y - x` belong to `orthant s`. -/
theorem mem_orthant_and_sub_mem_orthant_of_conformalLe {s : n → Bool} {x y : n → ℝ}
    (hy : y ∈ orthant s) (hxy : ConformalLe x y) :
    x ∈ orthant s ∧ y - x ∈ orthant s := by
  have hx : x ∈ orthant s := fun i ↦ by
    cases hs : s i
    · have hhi := hxy.le_max_zero i; rw [max_eq_left (orthant_coord_false hy hs)] at hhi
      simpa [hs] using hhi
    · have hlo := hxy.min_zero_le i; rw [min_eq_left (orthant_coord_true hy hs)] at hlo
      simpa [hs] using hlo
  exact ⟨hx, (conformalLe_iff_of_mem_orthant hx hy).mp hxy⟩

end Orthants

/-! ### Graver bases, orthant-Hilbert decomposition, and Dickson finiteness -/

namespace Matrix

private lemma conformal_polytope_isCompact {n : Type*} {H : Finset (n → ℤ)} {d : n → ℤ}
    {s : n → Bool} {M_box : ℝ} (hs_d : (fun j ↦ (d j : ℝ)) ∈ orthant s)
    (hH_ne : ∀ h ∈ H, h ≠ 0) (hH_conf : ∀ h ∈ H, ConformalLe h d)
    (hM : ∀ j, |(d j : ℝ)| ≤ M_box) :
    IsCompact {α : H → ℝ | (∀ h, 0 ≤ α h) ∧
      ∑ h : H, α h • (fun j ↦ (h.val j : ℝ)) = (fun j ↦ (d j : ℝ))} := by
  have hsub : {α : H → ℝ | (∀ h, 0 ≤ α h) ∧
      ∑ h : H, α h • (fun j ↦ (h.val j : ℝ)) = (fun j ↦ (d j : ℝ))} ⊆
      Set.univ.pi fun _ : H ↦ Set.Icc (0 : ℝ) M_box := by
    rintro α ⟨hα_nn, hα_sum⟩ h _
    refine ⟨hα_nn h, ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, h.val j ≠ 0 := by
      by_contra hall; push Not at hall; exact hH_ne h.val h.property (funext hall)
    let σ : ℝ := if s j₀ then 1 else -1
    have hσ_abs : ∀ v : n → ℤ, ConformalLe v d → σ * (v j₀ : ℝ) = |(v j₀ : ℝ)| := fun v hv ↦ by
      have hvO := (mem_orthant_and_sub_mem_orthant_of_conformalLe hs_d
        (ConformalLe.map_intCast_iff.mpr hv)).1
      cases hsj : s j₀
      · simpa [σ, hsj] using (abs_of_nonpos (orthant_coord_false hvO hsj)).symm
      · simpa [σ, hsj] using (abs_of_nonneg (orthant_coord_true hvO hsj)).symm
    have hsum_j : ∑ h' : H, α h' * |(h'.val j₀ : ℝ)| = |(d j₀ : ℝ)| := by
      have h1 : ∑ h' : H, α h' * (σ * (h'.val j₀ : ℝ)) = σ * (d j₀ : ℝ) := by
        simpa [Finset.mul_sum, mul_left_comm] using congrArg (fun f ↦ σ * f j₀) hα_sum
      rw [← hσ_abs d (conformalLe_refl d), ← h1]
      exact Finset.sum_congr rfl fun h' _ ↦ by rw [hσ_abs h'.val (hH_conf h'.val h'.property)]
    have hge1 : (1 : ℝ) ≤ |(h.val j₀ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast Int.natAbs_pos.mpr hj₀
    have hterm_le : α h ≤ |(d j₀ : ℝ)| := calc
      α h = α h * 1 := (mul_one _).symm
      _ ≤ α h * |(h.val j₀ : ℝ)| := mul_le_mul_of_nonneg_left hge1 (hα_nn h)
      _ ≤ ∑ h' : H, α h' * |(h'.val j₀ : ℝ)| :=
        Finset.single_le_sum (f := fun h' : H ↦ α h' * |(h'.val j₀ : ℝ)|)
          (fun h' _ ↦ mul_nonneg (hα_nn h') (abs_nonneg _)) (Finset.mem_univ h)
      _ = |(d j₀ : ℝ)| := hsum_j
    exact le_trans hterm_le (hM j₀)
  have hclosed : IsClosed {α : H → ℝ | (∀ h, 0 ≤ α h) ∧
      ∑ h : H, α h • (fun j ↦ (h.val j : ℝ)) = (fun j ↦ (d j : ℝ))} := by
    have h1 : IsClosed {α : H → ℝ | ∀ h, 0 ≤ α h} := by
      rw [show {α : H → ℝ | ∀ h, 0 ≤ α h} = ⋂ h : H, {α | 0 ≤ α h} by ext; simp]
      exact isClosed_iInter fun h ↦ isClosed_le continuous_const (continuous_apply h)
    exact h1.inter (isClosed_eq
      (continuous_finsetSum _ fun h _ ↦ (continuous_apply h).smul continuous_const)
      continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma finite_Icc_pi {n : Type*} [Finite n] (l u : n → ℤ) : (Set.Icc l u).Finite := by
  have heq : Set.Icc l u = Set.univ.pi fun i ↦ Set.Icc (l i) (u i) := by ext x; simp [Pi.le_def]
  rw [heq]; exact Set.Finite.pi fun i ↦ Set.finite_Icc (l i) (u i)

section GraverBasis

variable {m n : Type*} [Fintype n]

/-- The Graver basis of an integer matrix `A : Matrix m n ℤ`: the set of all conformally minimal
nonzero vectors in `LinearMap.ker A.mulVecLin`. -/
def graverBasis (A : Matrix m n ℤ) : Set (n → ℤ) :=
  {g | g ∈ LinearMap.ker A.mulVecLin ∧ g ≠ 0 ∧
    ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 → ConformalLe h g → h = g}

lemma graverBasis_def (A : Matrix m n ℤ) :
    A.graverBasis = {g | g ∈ LinearMap.ker A.mulVecLin ∧ g ≠ 0 ∧
      ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 → ConformalLe h g → h = g} := rfl

@[simp, grind =]
lemma mem_graverBasis_iff {A : Matrix m n ℤ} {g : n → ℤ} :
    g ∈ A.graverBasis ↔ g ∈ LinearMap.ker A.mulVecLin ∧ g ≠ 0 ∧
      ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 → ConformalLe h g → h = g := Iff.rfl

/-- `0` never belongs to `A.graverBasis`. -/
theorem zero_notMem_graverBasis (A : Matrix m n ℤ) : (0 : n → ℤ) ∉ A.graverBasis :=
  fun h ↦ h.2.1 rfl

/-- Every element of `A.graverBasis` lies in `LinearMap.ker A.mulVecLin`. -/
theorem graverBasis_subset_ker (A : Matrix m n ℤ) :
    A.graverBasis ⊆ (LinearMap.ker A.mulVecLin : Set (n → ℤ)) := fun _ hg ↦ hg.1

/-- The Graver basis is centrally symmetric under negation. -/
theorem neg_mem_graverBasis_iff {A : Matrix m n ℤ} {g : n → ℤ} :
    -g ∈ A.graverBasis ↔ g ∈ A.graverBasis := by
  constructor <;> rintro ⟨hker, hne, hmin⟩
  · exact ⟨by simpa using (LinearMap.ker A.mulVecLin).neg_mem hker, neg_ne_zero.mp hne,
      fun h hh h0 hle ↦ neg_inj.mp
        (hmin (-h) ((LinearMap.ker A.mulVecLin).neg_mem hh) (neg_ne_zero.mpr h0) hle.neg)⟩
  · exact ⟨(LinearMap.ker A.mulVecLin).neg_mem hker, neg_ne_zero.mpr hne,
      fun h hh h0 hle ↦ neg_eq_iff_eq_neg.mp
        (hmin (-h) ((LinearMap.ker A.mulVecLin).neg_mem hh) (neg_ne_zero.mpr h0)
          (by simpa using hle.neg))⟩

private lemma intCast_mem_realKer_iff (A : Matrix m n ℤ) (x : n → ℤ) :
    (fun j ↦ (x j : ℝ)) ∈ LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin ↔
      x ∈ LinearMap.ker A.mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply, mulVec, dotProduct,
    map_apply]
  refine forall_congr' fun i ↦ ?_
  have hcast : ∑ j, (A i j : ℝ) * (x j : ℝ) = ((∑ j, A i j * x j : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, Int.cast_eq_zero]

/-- Orthant-Hilbert decomposition: the Graver basis of `A` is the union over all `2^n` orthants
of the Hilbert bases `Matrix.hilbertBasis` of `orthant s ∩ Ker_ℝ(A)`. -/
theorem graverBasis_eq_biUnion_hilbertBasis (A : Matrix m n ℤ) :
    A.graverBasis =
      ⋃ s : n → Bool,
        Matrix.hilbertBasis
          (orthant s ∩ (LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin : Set (n → ℝ))) := by
  ext g
  simp only [Set.mem_iUnion, mem_hilbertBasis_iff, Set.mem_inter_iff, SetLike.mem_coe,
    intCast_mem_realKer_iff]
  constructor
  · rintro ⟨hker, hne, hmin⟩
    obtain ⟨s, hs⟩ := exists_orthant_mem (fun j ↦ (g j : ℝ))
    refine ⟨s, hne, ⟨hs, hker⟩, fun u v ⟨huO, huK⟩ ⟨hvO, hvK⟩ hsum ↦ ?_⟩
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      have hcast_sum : (fun j ↦ (g j : ℝ)) = (fun j ↦ (u j : ℝ)) + (fun j ↦ (v j : ℝ)) :=
        funext fun j ↦ by simp [hsum]
      have hug : u = g := hmin u huK hu0 (ConformalLe.map_intCast_iff.mp
        (hcast_sum ▸ conformalLe_add_left_of_mem_orthant huO hvO))
      subst hug; simpa using hsum.symm
  · rintro ⟨s, hne, ⟨hs, hker⟩, hind⟩
    refine ⟨hker, hne, fun h hhK hh0 hconf ↦ ?_⟩
    obtain ⟨hhO, hsubO⟩ :=
      mem_orthant_and_sub_mem_orthant_of_conformalLe hs (ConformalLe.map_intCast_iff.mpr hconf)
    have hsubO' : (fun j ↦ ((g - h) j : ℝ)) ∈ orthant s := by
      convert hsubO using 1; ext j; simp
    rcases hind h (g - h) ⟨hhO, hhK⟩
        ⟨hsubO', (LinearMap.ker A.mulVecLin).sub_mem hker hhK⟩ (by abel) with rfl | hgh
    · exact (hh0 rfl).elim
    · exact (sub_eq_zero.mp hgh).symm

/-- Finiteness of the Graver basis via Dickson's lemma on each orthant. -/
theorem graverBasis_finite (A : Matrix m n ℤ) : A.graverBasis.Finite := by
  have hcover : A.graverBasis =
      ⋃ s : n → Bool, {g ∈ A.graverBasis | (fun j ↦ (g j : ℝ)) ∈ orthant s} := by
    ext g; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hg ↦ let ⟨s, hs⟩ := exists_orthant_mem (fun j ↦ (g j : ℝ)); ⟨s, hg, hs⟩,
      fun ⟨_, hg, _⟩ ↦ hg⟩
  rw [hcover]
  refine Set.finite_iUnion fun s ↦ ?_
  let G_s : Set (n → ℤ) := {g ∈ A.graverBasis | (fun j ↦ (g j : ℝ)) ∈ orthant s}
  let φ : (n → ℤ) → (n → ℕ) := fun g i ↦ (g i).natAbs
  have hle_conf : ∀ g₁ ∈ G_s, ∀ g₂ ∈ G_s, φ g₁ ≤ φ g₂ → ConformalLe g₁ g₂ :=
    fun g₁ hg₁ g₂ hg₂ hle i ↦
    ⟨by exact_mod_cast (show (0 : ℝ) ≤ (g₁ i : ℝ) * (g₂ i : ℝ) from
        sameOrthant_iff_exists_orthant.mpr ⟨s, hg₁.2, hg₂.2⟩ i),
      by rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (hle i)⟩
  have hinj : Set.InjOn φ G_s := fun g₁ hg₁ g₂ hg₂ heq ↦
    conformalLe_antisymm (hle_conf g₁ hg₁ g₂ hg₂ heq.le) (hle_conf g₂ hg₂ g₁ hg₁ heq.symm.le)
  have hanti : IsAntichain (· ≤ ·) (φ '' G_s) := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hne hle
    exact hne (congrArg φ (hg₂.1.2.2 g₁ hg₁.1.1 hg₁.1.2.1 (hle_conf g₁ hg₁ g₂ hg₂ hle)))
  have hpwo : (φ '' G_s).IsPWO :=
    (show (Set.univ : Set (n → ℕ)).IsPWO by
      simpa using Set.IsPWO.pi fun _ : n ↦ Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).mono
      (Set.subset_univ _)
  exact (hanti.finite_of_partiallyWellOrderedOn hpwo).of_finite_image hinj

/-! ### Conformal Graver decomposition and Cook–Fonlupt–Schrijver / Sebő bounds -/

private lemma exists_conformal_graver_finsupp (A : Matrix m n ℤ) :
    ∀ d ∈ LinearMap.ker A.mulVecLin,
      ∃ c : (n → ℤ) →₀ ℕ,
        (∀ g ∈ c.support, g ∈ A.graverBasis ∧ ConformalLe g d) ∧
        d = ∑ g ∈ c.support, (c g : ℤ) • g := by
  classical
  intro d hd
  induction hnorm : ∑ i, (d i).natAbs using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    by_cases hd0 : d = 0
    · exact ⟨0, by simp, by simp [hd0]⟩
    · have hex : ∃ m : ℕ, ∃ h ∈ LinearMap.ker A.mulVecLin,
          h ≠ 0 ∧ ConformalLe h d ∧ ∑ i, (h i).natAbs = m :=
        ⟨∑ i, (d i).natAbs, d, hd, hd0, conformalLe_refl d, rfl⟩
      obtain ⟨g, hgK, hg0, hgConf, hgNorm⟩ := Nat.find_spec hex
      have hgGrav : g ∈ A.graverBasis := ⟨hgK, hg0, fun h hhK hh0 hhg ↦ by
        by_contra hne
        exact Nat.find_min hex (hgNorm ▸ ConformalLt.sum_natAbs_lt ⟨hhg, hne⟩)
          ⟨h, hhK, hh0, conformalLe_trans hhg hgConf, rfl⟩⟩
      have hsubConf : ConformalLe (d - g) d := hgConf.sub_conformalLe
      have hsum_norm : ∑ i, ((d - g) i).natAbs + ∑ i, (g i).natAbs = ∑ i, (d i).natAbs := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hgConf.natAbs_sub_add i
      obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := by
        by_contra hall; push Not at hall; exact hg0 (funext hall)
      have hg_pos : 0 < ∑ i, (g i).natAbs :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, Int.natAbs_pos.mpr hi₀⟩
      obtain ⟨c', hc'supp, hc'eq⟩ :=
        ih _ (by omega) (d - g) ((LinearMap.ker A.mulVecLin).sub_mem hd hgK) rfl
      refine ⟨c' + Finsupp.single g 1, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
        · exact ⟨(hc'supp x h1).1, conformalLe_trans (hc'supp x h1).2 hsubConf⟩
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸ ⟨hgGrav, hgConf⟩
      · have h1 : ∀ (f : (n → ℤ) →₀ ℕ),
            ∑ x ∈ f.support, (f x : ℤ) • x = f.sum (fun x a ↦ (a : ℤ) • x) := fun _ ↦ rfl
        rw [h1, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; rw [add_smul]),
          Finsupp.sum_single_index (by simp)]
        simp only [Nat.cast_one, one_smul, ← h1, ← hc'eq]
        abel

/-- Unconditional conformal Graver decomposition: every vector in `LinearMap.ker A.mulVecLin` is a
positive integer combination of finitely many distinct Graver basis elements conformal to it. -/
theorem exists_conformal_graver_sum (A : Matrix m n ℤ) {d : n → ℤ}
    (hd : d ∈ LinearMap.ker A.mulVecLin) :
    ∃ (r : ℕ) (g : Fin r → n → ℤ) (c : Fin r → ℕ),
      (∀ i, 0 < c i) ∧ (∀ i, g i ∈ A.graverBasis) ∧ (∀ i, ConformalLe (g i) d) ∧
      Function.Injective g ∧ d = ∑ i, (c i : ℤ) • g i := by
  classical
  obtain ⟨f, hsupp, heq⟩ := exists_conformal_graver_finsupp A d hd
  let e := f.support.equivFin
  refine ⟨f.support.card, fun i ↦ (e.symm i).val, fun i ↦ f (e.symm i).val,
    fun i ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (e.symm i).property),
    fun i ↦ (hsupp _ (e.symm i).property).1, fun i ↦ (hsupp _ (e.symm i).property).2,
    fun _ _ hij ↦ e.symm.injective (Subtype.ext hij), ?_⟩
  rw [heq, ← Finset.sum_coe_sort f.support]
  exact (Equiv.sum_comp e.symm (fun x : f.support ↦ (f x.val : ℤ) • x.val)).symm

private lemma lp_maximizer_min_supp_linearIndependent {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (v : ι → V) (b : V) {α : ι → ℝ}
    (hα_nn : ∀ i, 0 ≤ α i) (hα_eq : ∑ i, α i • v i = b)
    (hα_max : ∀ β : ι → ℝ, (∀ i, 0 ≤ β i) → ∑ i, β i • v i = b → ∑ i, β i ≤ ∑ i, α i)
    (hα_min : ∀ β : ι → ℝ, (∀ i, 0 ≤ β i) → ∑ i, β i • v i = b → ∑ i, β i = ∑ i, α i →
      (Finset.univ.filter fun i ↦ α i ≠ 0).card ≤ (Finset.univ.filter fun i ↦ β i ≠ 0).card) :
    LinearIndependent ℝ (fun i : (Finset.univ.filter fun i ↦ α i ≠ 0) ↦ v i.val) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ α i ≠ 0
  have hα_pos : ∀ i ∈ S, 0 < α i := fun i hi ↦
    lt_of_le_of_ne (hα_nn i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hα_zero : ∀ i, i ∉ S → α i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  by_contra hdep
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨γ₀, hγ₀_sum, hγ₀_ne⟩ := hdep
  let γ : ι → ℝ := fun i ↦ if hi : i ∈ S then γ₀ ⟨i, hi⟩ else 0
  have hγ_out : ∀ i, i ∉ S → γ i = 0 := fun i hi ↦ by simp [γ, hi]
  have hγ_vec : ∑ i, γ i • v i = 0 := by
    have h1 : ∑ i, γ i • v i = ∑ i ∈ S, γ i • v i :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hγ_out i hi]).symm
    rw [h1, ← Finset.sum_coe_sort S]; simpa [γ] using hγ₀_sum
  have hγ_ne : ∃ i ∈ S, γ i ≠ 0 := by
    obtain ⟨⟨i, hi⟩, hne⟩ := hγ₀_ne
    have hiS : i ∈ S := hi
    refine ⟨i, hiS, ?_⟩
    change (if h : i ∈ S then γ₀ ⟨i, h⟩ else 0) ≠ 0
    rw [dite_eq_left hiS]
    exact hne
  have hγ_sum_zero : ∑ i, γ i = 0 := by
    by_contra hne0
    have hpert : ∀ δ : ι → ℝ, (∀ i, i ∉ S → δ i = 0) → (∑ i, δ i • v i = 0) →
        0 < ∑ i, δ i → False := fun δ hδ_out hδ_vec hδ_pos ↦ by
      let B : ℝ := 1 + ∑ i ∈ S, |δ i|
      have hB_pos : 0 < B := by
        have : 0 ≤ ∑ i ∈ S, |δ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image S α (let ⟨i, hi, _⟩ := hγ_ne; ⟨i, hi⟩)
      let ε : ℝ := α i₀ / B
      have hε_pos : 0 < ε := div_pos (hα_pos i₀ hi₀) hB_pos
      let α' : ι → ℝ := fun i ↦ α i + ε * δ i
      have hα'_nn : ∀ i, 0 ≤ α' i := fun i ↦ by
        by_cases hi : i ∈ S
        · have hle : |δ i| ≤ B := by
            have := Finset.single_le_sum (fun x _ ↦ abs_nonneg (δ x)) hi; linarith
          have h2 : ε * |δ i| ≤ α i := calc
            ε * |δ i| ≤ ε * B := mul_le_mul_of_nonneg_left hle hε_pos.le
            _ = α i₀ := div_mul_cancel₀ _ hB_pos.ne'
            _ ≤ α i := hi₀_min i hi
          have h3 : -(ε * |δ i|) ≤ ε * δ i := by
            have := mul_le_mul_of_nonneg_left (neg_abs_le (δ i)) hε_pos.le; linarith
          dsimp [α']; linarith
        · simp [α', hα_zero i hi, hδ_out i hi]
      have hα'_eq : ∑ i, α' i • v i = b := by
        have : ∑ i, α' i • v i = (∑ i, α i • v i) + ε • ∑ i, δ i • v i := by
          simp only [α', add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        rw [this, hα_eq, hδ_vec, smul_zero, add_zero]
      have hgt : ∑ i, α i < ∑ i, α' i := by
        have : ∑ i, α' i = (∑ i, α i) + ε * ∑ i, δ i := by
          simp only [α', Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [this]; nlinarith
      exact not_le_of_gt hgt (hα_max α' hα'_nn hα'_eq)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact hpert (-γ) (fun i hi ↦ by simp [hγ_out i hi]) (by simp [hγ_vec])
        (by simp [Finset.sum_neg_distrib, hlt])
    · exact hpert γ hγ_out hγ_vec hgt
  let Neg : Finset ι := S.filter fun i ↦ γ i < 0
  have hNeg_ne : Neg.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hnn : ∀ i ∈ S, 0 ≤ γ i := fun i hi ↦ by
      by_contra hlt; push Not at hlt
      exact (Finset.notMem_empty i) (hempty ▸ Finset.mem_filter.mpr ⟨hi, hlt⟩)
    have hsumS : ∑ i ∈ S, γ i = 0 := by
      rw [← hγ_sum_zero]; exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hγ_out i hi
    obtain ⟨i₀, hi₀, hne₀⟩ := hγ_ne
    exact hne₀ ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsumS i₀ hi₀)
  obtain ⟨i₁, hi₁, hi₁_min⟩ := Finset.exists_min_image Neg (fun i ↦ α i / (-γ i)) hNeg_ne
  have hi₁S : i₁ ∈ S := (Finset.mem_filter.mp hi₁).1
  have hγ₁_neg : γ i₁ < 0 := (Finset.mem_filter.mp hi₁).2
  let ε : ℝ := α i₁ / (-γ i₁)
  have hε_pos : 0 < ε := div_pos (hα_pos i₁ hi₁S) (neg_pos.mpr hγ₁_neg)
  let α' : ι → ℝ := fun i ↦ α i + ε * γ i
  have hα'_nn : ∀ i, 0 ≤ α' i := fun i ↦ by
    by_cases hi : i ∈ S
    · by_cases hneg : γ i < 0
      · have hmul := mul_le_mul_of_nonneg_right
          (hi₁_min i (Finset.mem_filter.mpr ⟨hi, hneg⟩)) (neg_pos.mpr hneg).le
        rw [div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'] at hmul; dsimp [α', ε]; linarith
      · push Not at hneg; exact add_nonneg (hα_nn i) (mul_nonneg hε_pos.le hneg)
    · simp [α', hα_zero i hi, hγ_out i hi]
  have hα'_eq : ∑ i, α' i • v i = b := by
    have : ∑ i, α' i • v i = (∑ i, α i • v i) + ε • ∑ i, γ i • v i := by
      simp only [α', add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    rw [this, hα_eq, hγ_vec, smul_zero, add_zero]
  have hα'_sum : ∑ i, α' i = ∑ i, α i := by
    have : ∑ i, α' i = (∑ i, α i) + ε * ∑ i, γ i := by
      simp only [α', Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this, hγ_sum_zero, mul_zero, add_zero]
  have hα'_i₁ : α' i₁ = 0 := by
    dsimp [α', ε]
    have : α i₁ / (-γ i₁) * γ i₁ = -(α i₁ / (-γ i₁) * (-γ i₁)) := by ring
    rw [this, div_mul_cancel₀ _ (neg_pos.mpr hγ₁_neg).ne']; ring
  have hsupp_sub : (Finset.univ.filter fun i ↦ α' i ≠ 0) ⊆ S.erase i₁ := fun i hi ↦ by
    have hne : α' i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hne (heq ▸ hα'_i₁), ?_⟩
    by_contra hnot; exact hne (by simp [α', hα_zero i hnot, hγ_out i hnot])
  exact not_lt_of_ge (hα_min α' hα'_nn hα'_eq hα'_sum)
    (lt_of_le_of_lt (Finset.card_le_card hsupp_sub) (Finset.card_erase_lt_of_mem hi₁S))

/-- Cook–Fonlupt–Schrijver conformal cardinality bound: every nonzero `d ∈ LinearMap.ker
A.mulVecLin` is a conformal positive integer combination of at most `2 * finrank ℝ (Ker_ℝ A) - 1`
distinct elements of `A.graverBasis`. -/
theorem exists_conformal_graver_sum_card_le_two_mul_finrank_sub_one (A : Matrix m n ℤ)
    {d : n → ℤ} (hd : d ∈ LinearMap.ker A.mulVecLin) (hd0 : d ≠ 0) :
    ∃ (r : ℕ) (g : Fin r → n → ℤ) (c : Fin r → ℕ),
      r ≤ 2 * Module.finrank ℝ (LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin) - 1 ∧
      (∀ i, 0 < c i) ∧ (∀ i, g i ∈ A.graverBasis) ∧ (∀ i, ConformalLe (g i) d) ∧
      Function.Injective g ∧ d = ∑ i, (c i : ℤ) • g i := by
  classical
  let K_ℝ := LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin
  let castVec : (n → ℤ) → (n → ℝ) := fun v j ↦ (v j : ℝ)
  have hHfin : {h ∈ A.graverBasis | ConformalLe h d}.Finite :=
    A.graverBasis_finite.subset fun _ hh ↦ hh.1
  let H : Finset (n → ℤ) := hHfin.toFinset
  have hH_mem : ∀ h : n → ℤ, h ∈ H ↔ h ∈ A.graverBasis ∧ ConformalLe h d := fun h ↦ by simp [H]
  let P : Set (H → ℝ) := {α | (∀ h, 0 ≤ α h) ∧ ∑ h : H, α h • castVec h.val = castVec d}
  have hP_nonempty : P.Nonempty := by
    obtain ⟨f, hsupp, heq⟩ := exists_conformal_graver_finsupp A d hd
    refine ⟨fun h ↦ (f h.val : ℝ), fun _ ↦ Nat.cast_nonneg _, funext fun j ↦ ?_⟩
    simp only [castVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.univ_eq_attach, Finset.sum_attach H (fun x ↦ (f x : ℝ) * (x j : ℝ)),
      ← Finset.sum_subset (fun x hx ↦ (hH_mem x).mpr (hsupp x hx))
        (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])]
    have hj : d j = ∑ x ∈ f.support, (f x : ℤ) * x j := by rw [heq]; simp [Finset.sum_apply]
    rw [hj]; push_cast; rfl
  obtain ⟨s, hs_d⟩ := exists_orthant_mem (castVec d)
  have hP_compact : IsCompact P :=
    conformal_polytope_isCompact (M_box := (∑ j, (d j).natAbs : ℕ)) hs_d
      (fun h hh ↦ ((hH_mem h).mp hh).1.2.1) (fun h hh ↦ ((hH_mem h).mp hh).2) fun j ↦ by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact Nat.cast_le.mpr (Finset.single_le_sum (f := fun i ↦ (d i).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  let Φ : (H → ℝ) → ℝ := fun α ↦ ∑ h : H, α h
  obtain ⟨α₀, hα₀P, hα₀Max⟩ := hP_compact.exists_isMaxOn hP_nonempty
    (continuous_finsetSum _ fun h _ ↦ continuous_apply h).continuousOn
  have hex_card :
      ∃ m : ℕ, ∃ α ∈ P, Φ α = Φ α₀ ∧ (Finset.univ.filter fun h : H ↦ α h ≠ 0).card = m :=
    ⟨_, α₀, hα₀P, rfl, rfl⟩
  obtain ⟨α, hαP, hαOpt, hαMinCard⟩ := Nat.find_spec hex_card
  let S : Finset H := Finset.univ.filter fun h : H ↦ α h ≠ 0
  have hα_max : ∀ β ∈ P, Φ β ≤ Φ α := fun β hβ ↦ hαOpt ▸ hα₀Max hβ
  have hα_zero : ∀ h, h ∉ S → α h = 0 := fun h hh ↦ by
    by_contra hne; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩)
  have hS_linInd : LinearIndependent ℝ (fun h : S ↦ castVec h.val.val) :=
    lp_maximizer_min_supp_linearIndependent (fun h : H ↦ castVec h.val) (castVec d) hαP.1 hαP.2
      (fun β hnn heq ↦ hα_max β ⟨hnn, heq⟩)
      (fun β hnn heq hsum ↦ by
        rw [hαMinCard]; exact Nat.find_min' hex_card ⟨β, ⟨hnn, heq⟩, hsum.trans hαOpt, rfl⟩)
  have hS_card_le_k : S.card ≤ Module.finrank ℝ K_ℝ := by
    let v : S → K_ℝ := fun h ↦
      ⟨castVec h.val.val,
        (intCast_mem_realKer_iff A h.val.val).mpr ((hH_mem h.val.val).mp h.val.property).1.1⟩
    have hv_ind : LinearIndependent ℝ v :=
      LinearIndependent.of_comp K_ℝ.subtype
        (show LinearIndependent ℝ (K_ℝ.subtype ∘ v) from hS_linInd)
    have hcard := hv_ind.fintype_card_le_finrank; rwa [Fintype.card_coe] at hcard
  let q : H → ℕ := fun h ↦ ⌊α h⌋₊
  let f : H → ℝ := fun h ↦ α h - (q h : ℝ)
  have hq_out : ∀ h, h ∉ S → q h = 0 := fun h hh ↦ by simp [q, hα_zero h hh]
  have hf_out : ∀ h, h ∉ S → f h = 0 := fun h hh ↦ by simp [f, q, hα_zero h hh]
  let w : n → ℤ := d - ∑ h ∈ S, (q h : ℤ) • h.val
  have hwK : w ∈ LinearMap.ker A.mulVecLin :=
    (LinearMap.ker A.mulVecLin).sub_mem hd (Submodule.sum_mem _ fun h _ ↦
      (LinearMap.ker A.mulVecLin).smul_mem _ ((hH_mem h.val).mp h.property).1.1)
  have hw_cast : castVec w = ∑ h ∈ S, f h • castVec h.val := by
    have hα_sumS : ∑ h ∈ S, α h • castVec h.val = castVec d := by
      rw [← hαP.2]
      exact Finset.sum_subset (Finset.subset_univ S) fun h _ hh ↦ by simp [hα_zero h hh]
    funext j
    have hd_j := congrArg (fun u ↦ u j) hα_sumS
    simp only [w, castVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hd_j ⊢
    rw [← hd_j, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by dsimp [f]; ring
  have hw_conf : ConformalLe w d := by
    have hcone : ∀ (u : H → ℝ), (∀ h ∈ S, 0 ≤ u h) →
        (∑ h ∈ S, u h • castVec h.val) ∈ orthant s := fun u hu j ↦ by
      have : (if s j then (1 : ℝ) else -1) * (∑ h ∈ S, u h • castVec h.val) j =
          ∑ h ∈ S, u h * ((if s j then (1 : ℝ) else -1) * (h.val j : ℝ)) := by
        simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm, castVec]
      rw [this]
      exact Finset.sum_nonneg fun h hh ↦ mul_nonneg (hu h hh)
        ((mem_orthant_and_sub_mem_orthant_of_conformalLe hs_d
          (ConformalLe.map_intCast_iff.mpr ((hH_mem h.val).mp h.property).2)).1 j)
    have hwO : castVec w ∈ orthant s :=
      hw_cast ▸ hcone f fun h _ ↦ sub_nonneg.mpr (Nat.floor_le (hαP.1 h))
    have hdwO : castVec d - castVec w ∈ orthant s :=
      (funext fun j ↦ by simp [w, castVec, Finset.sum_apply] :
        castVec d - castVec w = ∑ h ∈ S, (q h : ℝ) • castVec h.val) ▸
      hcone (fun h ↦ (q h : ℝ)) fun _ _ ↦ Nat.cast_nonneg _
    exact ConformalLe.map_intCast_iff.mp ((conformalLe_iff_of_mem_orthant hwO hs_d).mpr hdwO)
  obtain ⟨β₀, hβ₀_supp, hβ₀_eq⟩ := exists_conformal_graver_finsupp A w hwK
  let β : H → ℕ := fun h ↦ β₀ h.val
  have hw_eq_β : w = ∑ h : H, (β h : ℤ) • h.val := by
    rw [hβ₀_eq, Finset.univ_eq_attach, Finset.sum_attach H (fun x ↦ (β₀ x : ℤ) • x)]
    exact Finset.sum_subset (fun x hx ↦ (hH_mem x).mpr
      ⟨(hβ₀_supp x hx).1, conformalLe_trans (hβ₀_supp x hx).2 hw_conf⟩) fun x _ hx ↦ by
        simp [Finsupp.notMem_support_iff.mp hx]
  let c : H → ℕ := fun h ↦ q h + β h
  have hd_eq_c : d = ∑ h : H, (c h : ℤ) • h.val := by
    have hq_sum : ∑ h : H, (q h : ℤ) • h.val = ∑ h ∈ S, (q h : ℤ) • h.val :=
      (Finset.sum_subset (Finset.subset_univ S) fun h _ hh ↦ by simp [hq_out h hh]).symm
    calc d = (∑ h ∈ S, (q h : ℤ) • h.val) + w := by dsimp [w]; abel
      _ = (∑ h : H, (q h : ℤ) • h.val) + ∑ h : H, (β h : ℤ) • h.val := by rw [← hq_sum, ← hw_eq_β]
      _ = ∑ h : H, (c h : ℤ) • h.val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by dsimp [c]; rw [add_smul]
  have hc_P : (fun h : H ↦ (c h : ℝ)) ∈ P := ⟨fun _ ↦ Nat.cast_nonneg _, funext fun j ↦ by
    have hj := congrArg (fun u ↦ u j) hd_eq_c
    simp only [castVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul,
      Pi.mul_apply] at hj ⊢
    rw [hj]; push_cast; rfl⟩
  have hS_ne : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : castVec d = 0 := by rw [← hαP.2]; simp [fun h ↦ hα_zero h (by simp [hempty])]
    exact hd0 (funext fun j ↦ by simpa [castVec] using congrArg (fun u ↦ u j) this)
  have hβ_sum_lt : ∑ h : H, β h < S.card := by
    have hopt := hα_max (fun h ↦ (c h : ℝ)) hc_P
    have hΦc : Φ (fun h ↦ (c h : ℝ)) = (∑ h : H, (q h : ℝ)) + ∑ h : H, (β h : ℝ) := by
      simp [Φ, c, Finset.sum_add_distrib]
    have hΦα : Φ α = (∑ h : H, (q h : ℝ)) + ∑ h ∈ S, f h := by
      rw [show Φ α = (∑ h : H, (q h : ℝ)) + ∑ h : H, f h by
        simp only [Φ, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by dsimp [f]; ring]
      congr 1; exact (Finset.sum_subset (Finset.subset_univ S) fun h _ hh ↦ hf_out h hh).symm
    have hlt_R : (∑ h : H, (β h : ℝ)) < (S.card : ℝ) := calc
      (∑ h : H, (β h : ℝ)) ≤ ∑ h ∈ S, f h := by linarith
      _ < ∑ _h ∈ S, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hS_ne fun h _ ↦
        sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (α h))
      _ = (S.card : ℝ) := by simp
    exact_mod_cast hlt_R
  let suppC : Finset H := Finset.univ.filter fun h : H ↦ c h ≠ 0
  let suppβ : Finset H := Finset.univ.filter fun h : H ↦ β h ≠ 0
  have hsuppβ_card : suppβ.card ≤ ∑ h : H, β h := calc
    suppβ.card = ∑ _h ∈ suppβ, 1 := by simp
    _ ≤ ∑ h ∈ suppβ, β h :=
      Finset.sum_le_sum fun h hh ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hh).2
    _ ≤ ∑ h : H, β h := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsuppC_sub : suppC ⊆ S ∪ suppβ := fun h hh ↦ by
    have hcne : q h + β h ≠ 0 := (Finset.mem_filter.mp hh).2
    by_cases hβ0 : β h = 0
    · exact Finset.mem_union_left _ (by by_contra hnot; exact hcne (by simp [hq_out h hnot, hβ0]))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hβ0⟩)
  have hsuppC_card : suppC.card ≤ 2 * Module.finrank ℝ K_ℝ - 1 := by
    have := le_trans (Finset.card_le_card hsuppC_sub) (Finset.card_union_le S suppβ)
    have := Finset.Nonempty.card_pos hS_ne; omega
  let e := suppC.equivFin
  refine ⟨suppC.card, fun i ↦ (e.symm i).val.val, fun i ↦ c (e.symm i).val, hsuppC_card,
    fun i ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp (e.symm i).property).2,
    fun i ↦ ((hH_mem (e.symm i).val.val).mp (e.symm i).val.property).1,
    fun i ↦ ((hH_mem (e.symm i).val.val).mp (e.symm i).val.property).2,
    fun _ _ hij ↦ e.symm.injective (Subtype.ext (Subtype.ext hij)), ?_⟩
  rw [hd_eq_c,
    (Finset.sum_subset (Finset.subset_univ suppC) fun h _ hh ↦ by
      have hc0 : c h = 0 := by
        by_contra hne; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩)
      simp [hc0]).symm, ← Finset.sum_coe_sort suppC]
  exact (Equiv.sum_comp e.symm (fun h : suppC ↦ (c h.val : ℤ) • h.val.val)).symm

/-- Sebő / Cook–Fonlupt–Schrijver dimension bound: when `2 ≤ Fintype.card n`, every vector
`d ∈ LinearMap.ker A.mulVecLin` is a conformal positive integer combination of at most
`2 * Fintype.card n - 2` distinct elements of `A.graverBasis`. -/
theorem exists_conformal_graver_sum_card_le_two_mul_sub_two (A : Matrix m n ℤ)
    (hn : 2 ≤ Fintype.card n) {d : n → ℤ} (hd : d ∈ LinearMap.ker A.mulVecLin) :
    ∃ (r : ℕ) (g : Fin r → n → ℤ) (c : Fin r → ℕ),
      r ≤ 2 * Fintype.card n - 2 ∧
      (∀ i, 0 < c i) ∧ (∀ i, g i ∈ A.graverBasis) ∧ (∀ i, ConformalLe (g i) d) ∧
      Function.Injective g ∧ d = ∑ i, (c i : ℤ) • g i := by
  classical
  by_cases hd0 : d = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hd0]⟩
  · by_cases hA0 : A = 0
    · let S : Finset n := Finset.univ.filter fun j ↦ d j ≠ 0
      let sgn : n → ℤ := fun j ↦ if 0 ≤ d j then 1 else -1
      let dir : n → n → ℤ := fun j ↦ Pi.single j (sgn j)
      have hdir_grav : ∀ j, dir j ∈ A.graverBasis := fun j ↦
        ⟨by simp [hA0], fun heq ↦ by
          have := congrArg (fun u ↦ u j) heq
          dsimp [dir, sgn] at this; split_ifs at this <;> simp at this,
        fun h _ hh0 hconf ↦ funext fun k ↦ by
          by_cases hkj : k = j
          · subst hkj
            obtain ⟨hmul, habs⟩ := hconf k
            have hhk : h k ≠ 0 := fun hk0 ↦ hh0 (funext fun l ↦ by
              by_cases hlk : l = k
              · exact hlk ▸ hk0
              · have := (hconf l).2; simpa [dir, Pi.single_eq_of_ne hlk] using this)
            simp only [dir, Pi.single_eq_same] at hmul habs ⊢
            dsimp [sgn] at hmul habs ⊢
            split_ifs at hmul habs ⊢
            · rw [abs_one, abs_le] at habs; omega
            · rw [abs_neg, abs_one, abs_le] at habs; omega
          · have := (hconf k).2; simpa [dir, Pi.single_eq_of_ne hkj] using this⟩
      have hdir_conf : ∀ j ∈ S, ConformalLe (dir j) d := fun j hj k ↦ by
        have hdj : d j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_cases hkj : k = j
        · subst hkj
          simp only [dir, Pi.single_eq_same, sgn]
          split_ifs with hpos
          · rw [one_mul, abs_one, abs_of_nonneg hpos]; exact ⟨hpos, by omega⟩
          · push Not at hpos; rw [neg_one_mul, abs_neg, abs_one, abs_of_neg hpos]
            exact ⟨by omega, by omega⟩
        · simp [dir, Pi.single_eq_of_ne hkj]
      have hdir_inj : Set.InjOn dir S := fun i _ j _ heq ↦ by
        by_contra hne
        have := congrArg (fun u ↦ u i) heq
        simp only [dir, Pi.single_eq_same, Pi.single_eq_of_ne hne, sgn] at this
        split_ifs at this; omega
      let e := S.equivFin
      refine ⟨S.card, fun i ↦ dir (e.symm i).val, fun i ↦ (d (e.symm i).val).natAbs,
        by have := Finset.card_le_univ S; omega,
        fun i ↦ Int.natAbs_pos.mpr (Finset.mem_filter.mp (e.symm i).property).2,
        fun i ↦ hdir_grav (e.symm i).val, fun i ↦ hdir_conf (e.symm i).val (e.symm i).property,
        fun _ _ hij ↦ e.symm.injective (Subtype.ext (hdir_inj (e.symm _).property
            (e.symm _).property hij)),
        funext fun k ↦ ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Equiv.sum_comp e.symm (fun j : S ↦ ((d j.val).natAbs : ℤ) * dir j.val k),
        Finset.sum_coe_sort S (fun j ↦ ((d j).natAbs : ℤ) * dir j k)]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [dir, Pi.single_eq_of_ne (Ne.symm hjk)])
          (fun hnot ↦ (hnot hk).elim)]
        simp only [dir, Pi.single_eq_same, sgn]
        split_ifs with hpos
        · rw [mul_one]; exact (Int.natAbs_of_nonneg hpos).symm
        · push Not at hpos; omega
      · have hdk : d k = 0 := by
          by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        rw [hdk, Finset.sum_eq_zero]
        exact fun j hj ↦ by simp [dir, Pi.single_eq_of_ne (show k ≠ j from fun heq ↦ hk (heq ▸ hj))]
    · have hK_ne_top : LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin ≠ ⊤ := by
        intro htop; apply hA0; ext i j
        have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin := by
          rw [htop]; trivial
        have hzero := congrArg (fun u ↦ u i) (LinearMap.mem_ker.mp hmem)
        simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Pi.zero_apply] at hzero
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)]
          at hzero
        simpa using hzero
      have hk_lt : Module.finrank ℝ (LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin) <
          Fintype.card n := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt hK_ne_top
      obtain ⟨r, g, c, hr, hc, hg, hconf, hinj, heq⟩ :=
        exists_conformal_graver_sum_card_le_two_mul_finrank_sub_one A hd hd0
      exact ⟨r, g, c, by omega, hc, hg, hconf, hinj, heq⟩

end GraverBasis

/-! ### Box-constrained feasibility, test sets, separable convexity, and augmentation -/

section FeasibleSet

variable {m n : Type*} [Fintype n]

/-- The integer feasible set `{x : n → ℤ | A *ᵥ x = b ∧ l ≤ x ∧ x ≤ u}` of a box-constrained
linear integer program. -/
def feasibleSet (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ) : Set (n → ℤ) :=
  {x | A *ᵥ x = b ∧ l ≤ x ∧ x ≤ u}

lemma feasibleSet_def (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ) :
    A.feasibleSet b l u = {x | A *ᵥ x = b ∧ l ≤ x ∧ x ≤ u} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {A : Matrix m n ℤ} {b : m → ℤ} {l u x : n → ℤ} :
    x ∈ A.feasibleSet b l u ↔ A *ᵥ x = b ∧ l ≤ x ∧ x ≤ u := Iff.rfl

/-- Every box-constrained linear integer feasible set is finite. -/
theorem feasibleSet_finite (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ) :
    (A.feasibleSet b l u).Finite :=
  (finite_Icc_pi l u).subset fun _ hx ↦ ⟨hx.2.1, hx.2.2⟩

/-- The difference of any two feasible points lies in `LinearMap.ker A.mulVecLin`. -/
theorem sub_mem_ker_of_mem_feasibleSet {A : Matrix m n ℤ} {b : m → ℤ} {l u x y : n → ℤ}
    (hx : x ∈ A.feasibleSet b l u) (hy : y ∈ A.feasibleSet b l u) :
    x - y ∈ LinearMap.ker A.mulVecLin := by
  simp [LinearMap.mem_ker, mulVec_sub, hx.1, hy.1]

/-- Sharpness counterexample for `n = 1`: taking `A = 0 : Matrix (Fin 1) (Fin 1) ℤ`, `b = 0`,
`l = 0`, `u = 1`, `xBar = 0`, and `x = 1`, both `xBar` and `x` belong to `A.feasibleSet b l u`
with `x - xBar ∈ LinearMap.ker A.mulVecLin` nonzero, yet `2 * Fintype.card (Fin 1) - 2 = 0` allows
no decomposition of `x - xBar`. -/
theorem not_exists_conformal_graver_sum_card_le_two_mul_sub_two_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℤ := 0
    let b : Fin 1 → ℤ := 0
    let l : Fin 1 → ℤ := 0
    let u : Fin 1 → ℤ := fun _ ↦ 1
    let xBar : Fin 1 → ℤ := 0
    let x : Fin 1 → ℤ := fun _ ↦ 1
    xBar ∈ A.feasibleSet b l u ∧ x ∈ A.feasibleSet b l u ∧
      x - xBar ∈ LinearMap.ker A.mulVecLin ∧ x - xBar ≠ 0 ∧
      ¬ ∃ (r : ℕ) (g : Fin r → Fin 1 → ℤ) (c : Fin r → ℕ),
          r ≤ 2 * Fintype.card (Fin 1) - 2 ∧ x - xBar = ∑ i, (c i : ℤ) • g i := by
  refine ⟨⟨by simp, le_rfl, fun _ ↦ by norm_num⟩, ⟨by simp, fun _ ↦ by norm_num, le_rfl⟩,
    by simp, fun h ↦ by simpa using congrArg (fun v ↦ v 0) h, ?_⟩
  rintro ⟨r, g, c, hr, heq⟩
  have hr0 : r = 0 := by simp only [Fintype.card_fin] at hr; omega
  subst hr0
  simpa using congrArg (fun v ↦ v 0) heq

/-- Bounded trajectory property: if `xBar, x ∈ A.feasibleSet b l u` and `x - xBar` decomposes
conformally into kernel vectors `g k`, then every partial sum `xBar + ∑ k ∈ s, (μ k : ℤ) • g k`
with `μ k ≤ c k` remains in `A.feasibleSet b l u`. -/
theorem conformal_partial_sum_mem_feasibleSet {κ : Type*} {s : Finset κ} {A : Matrix m n ℤ}
    {b : m → ℤ} {l u xBar x : n → ℤ} {g : κ → n → ℤ} {c μ : κ → ℕ}
    (hxBar : xBar ∈ A.feasibleSet b l u) (hx : x ∈ A.feasibleSet b l u)
    (hgK : ∀ k ∈ s, g k ∈ LinearMap.ker A.mulVecLin)
    (hd : x - xBar = ∑ k ∈ s, (c k : ℤ) • g k)
    (hconf : ∀ k ∈ s, ConformalLe (g k) (x - xBar)) (hμ : ∀ k ∈ s, μ k ≤ c k) :
    xBar + ∑ k ∈ s, (μ k : ℤ) • g k ∈ A.feasibleSet b l u := by
  have hbox := add_sum_mem_Icc_of_conformalLe ⟨hxBar.2.1, hxBar.2.2⟩ ⟨hx.2.1, hx.2.2⟩ hd hconf hμ
  refine ⟨?_, hbox.1, hbox.2⟩
  have hzero : A *ᵥ (∑ k ∈ s, (μ k : ℤ) • g k) = 0 :=
    LinearMap.mem_ker.mp (Submodule.sum_mem _ fun k hk ↦
      (LinearMap.ker A.mulVecLin).smul_mem _ (hgK k hk))
  rw [mulVec_add, hxBar.1, hzero, add_zero]

end FeasibleSet

end Matrix

section TestSetAndAugmentation

variable {n : Type*}

/-- A set `T ⊆ (n → ℤ)` is a *test set* (optimality certificate) for minimizing `f` over `S` if
every non-optimal `x ∈ S` admits a direction `t ∈ T` and a positive integer step length `lam > 0`
with `x + (lam : ℤ) • t ∈ S` and `f (x + (lam : ℤ) • t) < f x`. -/
def IsTestSet (S : Set (n → ℤ)) (f : (n → ℝ) → ℝ) (T : Set (n → ℤ)) : Prop :=
  ∀ x ∈ S, (∃ y ∈ S, f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))) →
    ∃ t ∈ T, ∃ lam : ℕ, 0 < lam ∧ x + (lam : ℤ) • t ∈ S ∧
      f (fun j ↦ ((x + (lam : ℤ) • t) j : ℝ)) < f (fun j ↦ (x j : ℝ))

lemma isTestSet_def (S : Set (n → ℤ)) (f : (n → ℝ) → ℝ) (T : Set (n → ℤ)) :
    IsTestSet S f T =
      ∀ x ∈ S, (∃ y ∈ S, f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))) →
        ∃ t ∈ T, ∃ lam : ℕ, 0 < lam ∧ x + (lam : ℤ) • t ∈ S ∧
          f (fun j ↦ ((x + (lam : ℤ) • t) j : ℝ)) < f (fun j ↦ (x j : ℝ)) := rfl

@[simp, grind =]
lemma isTestSet_iff {S : Set (n → ℤ)} {f : (n → ℝ) → ℝ} {T : Set (n → ℤ)} :
    IsTestSet S f T ↔
      ∀ x ∈ S, (∃ y ∈ S, f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))) →
        ∃ t ∈ T, ∃ lam : ℕ, 0 < lam ∧ x + (lam : ℤ) • t ∈ S ∧
          f (fun j ↦ ((x + (lam : ℤ) • t) j : ℝ)) < f (fun j ↦ (x j : ℝ)) := Iff.rfl

/-- `T` is a test set for `(S, f)` if and only if local optimality with respect to positive integer
multiples of elements of `T` implies global optimality on `S`. -/
theorem isTestSet_iff_local_min_imp_global_min {S : Set (n → ℤ)} {f : (n → ℝ) → ℝ}
    {T : Set (n → ℤ)} :
    IsTestSet S f T ↔
      ∀ x ∈ S, (∀ t ∈ T, ∀ lam : ℕ, 0 < lam → x + (lam : ℤ) • t ∈ S →
        f (fun j ↦ (x j : ℝ)) ≤ f (fun j ↦ ((x + (lam : ℤ) • t) j : ℝ))) →
        ∀ y ∈ S, f (fun j ↦ (x j : ℝ)) ≤ f (fun j ↦ (y j : ℝ)) := by
  constructor
  · intro hT x hx hloc y hy
    by_contra hgt; push Not at hgt
    obtain ⟨t, htT, lam, hlam, hxtS, hlt⟩ := hT x hx ⟨y, hy, hgt⟩
    exact not_le_of_gt hlt (hloc t htT lam hlam hxtS)
  · intro h x hx ⟨y, hy, hlt⟩
    by_contra hno; push Not at hno
    exact not_le_of_gt hlt (h x hx hno y hy)

/-- Any superset of a test set is again a test set. -/
theorem IsTestSet.mono {S : Set (n → ℤ)} {f : (n → ℝ) → ℝ} {T₁ T₂ : Set (n → ℤ)}
    (hT : IsTestSet S f T₁) (hsub : T₁ ⊆ T₂) : IsTestSet S f T₂ :=
  fun x hx hne ↦ let ⟨t, ht, lam, hlam, hxt, hlt⟩ := hT x hx hne; ⟨t, hsub ht, lam, hlam, hxt, hlt⟩

private lemma convexOn_add_add_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x a b : ℝ)
    (hsame : 0 ≤ a * b) :
    (φ (x + a) - φ x) + (φ (x + b) - φ x) ≤ φ (x + (a + b)) - φ x := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hab_ne : a + b ≠ 0 := by
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hb' : b < 0 := lt_of_le_of_ne (nonpos_of_mul_nonneg_right hsame ha') hb; linarith
    · have hb' : 0 < b := lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsame ha') (Ne.symm hb)
      linarith
  have ht_nn : 0 ≤ a / (a + b) := by
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hb' : b < 0 := lt_of_le_of_ne (nonpos_of_mul_nonneg_right hsame ha') hb
      exact div_nonneg_of_nonpos ha'.le (by linarith)
    · have hb' : 0 < b := lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsame ha') (Ne.symm hb)
      exact div_nonneg ha'.le (by linarith)
  have hu_nn : 0 ≤ b / (a + b) := by
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hb' : b < 0 := lt_of_le_of_ne (nonpos_of_mul_nonneg_right hsame ha') hb
      exact div_nonneg_of_nonpos hb'.le (by linarith)
    · have hb' : 0 < b := lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsame ha') (Ne.symm hb)
      exact div_nonneg hb'.le (by linarith)
  have htu : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_ne]
  have h1 := hφ.2 (Set.mem_univ x) (Set.mem_univ (x + (a + b))) ht_nn hu_nn htu
  have h2 := hφ.2 (Set.mem_univ x) (Set.mem_univ (x + (a + b))) hu_nn ht_nn (by linarith)
  have hx_b : (a / (a + b)) • x + (b / (a + b)) • (x + (a + b)) = x + b := by
    simp only [smul_eq_mul]; field_simp [hab_ne]; ring
  have hx_a : (b / (a + b)) • x + (a / (a + b)) • (x + (a + b)) = x + a := by
    simp only [smul_eq_mul]; field_simp [hab_ne]; ring
  rw [hx_b] at h1; rw [hx_a] at h2; simp only [smul_eq_mul] at h1 h2
  have hsum : φ (x + a) + φ (x + b) ≤
      (a / (a + b) + b / (a + b)) * φ x + (a / (a + b) + b / (a + b)) * φ (x + (a + b)) := by
    linarith
  rw [htu, one_mul, one_mul] at hsum; linarith

private lemma convexOn_sum_sub_le {κ : Type*} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : ℝ) (s : Finset κ) (δ : κ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ k ∈ s, 0 ≤ σ * δ k) :
    ∑ k ∈ s, (φ (x + δ k) - φ x) ≤ φ (x + ∑ k ∈ s, δ k) - φ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsign_s : ∀ k ∈ s, 0 ≤ σ * δ k := fun k hk ↦ hsign k (Finset.mem_insert_of_mem hk)
    have hσ_sum : 0 ≤ σ * ∑ k ∈ s, δ k := by rw [Finset.mul_sum]; exact Finset.sum_nonneg hsign_s
    have hsame : 0 ≤ δ a * ∑ k ∈ s, δ k := by
      have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      calc 0 ≤ (σ * δ a) * (σ * ∑ k ∈ s, δ k) :=
            mul_nonneg (hsign a (Finset.mem_insert_self a s)) hσ_sum
        _ = (σ * σ) * (δ a * ∑ k ∈ s, δ k) := by ring
        _ = δ a * ∑ k ∈ s, δ k := by rw [hsq, one_mul]
    linarith [ih hsign_s, convexOn_add_add_le hφ x (δ a) (∑ k ∈ s, δ k) hsame]

private lemma convexOn_nsmul_sub_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x d : ℝ) (c : ℕ) :
    (c : ℝ) * (φ (x + d) - φ x) ≤ φ (x + (c : ℝ) * d) - φ x := by
  obtain ⟨σ, hσ_eq, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * d := by
    by_cases hd : 0 ≤ d
    · exact ⟨1, Or.inl rfl, by simpa using hd⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have h := convexOn_sum_sub_le hφ x (Finset.range c) (fun _ ↦ d) hσ_eq (fun _ _ ↦ hσd)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

namespace Matrix

variable {m : Type*} [Fintype n]

/-- The bounded integer kernel `Ker_ℤ(A) ∩ [l - u, u - l]` is finite. -/
theorem ker_inter_Icc_finite (A : Matrix m n ℤ) (l u : n → ℤ) :
    ((LinearMap.ker A.mulVecLin : Set (n → ℤ)) ∩ Set.Icc (l - u) (u - l)).Finite :=
  (finite_Icc_pi (l - u) (u - l)).subset Set.inter_subset_right

/-- The bounded integer kernel `Ker_ℤ(A) ∩ [l - u, u - l]` is a finite test set for any objective
function `f` on `A.feasibleSet b l u`. -/
theorem ker_inter_Icc_isTestSet (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ)
    (f : (n → ℝ) → ℝ) :
    IsTestSet (A.feasibleSet b l u) f
      ((LinearMap.ker A.mulVecLin : Set (n → ℤ)) ∩ Set.Icc (l - u) (u - l)) := by
  intro x hx ⟨y, hy, hlt⟩
  refine ⟨y - x, ⟨sub_mem_ker_of_mem_feasibleSet hy hx,
    fun j ↦ by have := hy.2.1 j; have := hx.2.2 j; simp only [Pi.sub_apply]; linarith,
    fun j ↦ by have := hy.2.2 j; have := hx.2.1 j; simp only [Pi.sub_apply]; linarith⟩,
    1, Nat.one_pos, by simpa [add_sub_cancel] using hy, by simpa [add_sub_cancel] using hlt⟩

/-- The box-restricted Graver basis `A.graverBasis ∩ [l - u, u - l]` is a test set for minimizing
any separable convex objective `f(x) = ∑ j, φ j (x j)` over `A.feasibleSet b l u`. -/
theorem graverBasis_inter_Icc_isTestSet_separable_convex (A : Matrix m n ℤ) (b : m → ℤ)
    (l u : n → ℤ) (φ : n → ℝ → ℝ) (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) :
    IsTestSet (A.feasibleSet b l u) (fun x ↦ ∑ j, φ j (x j))
      (A.graverBasis ∩ Set.Icc (l - u) (u - l)) := by
  intro xBar hxBar ⟨xStar, hxStar, hlt⟩
  obtain ⟨r, g, c, hc_pos, hg_grav, hg_conf, _, hd_eq⟩ :=
    exists_conformal_graver_sum A (sub_mem_ker_of_mem_feasibleSet hxStar hxBar)
  let f : (n → ℝ) → ℝ := fun x ↦ ∑ j, φ j (x j)
  have hcoord : ∀ j : n,
      ∑ i : Fin r, (c i : ℝ) * (φ j ((xBar j : ℝ) + (g i j : ℝ)) - φ j (xBar j : ℝ)) ≤
        φ j (xStar j : ℝ) - φ j (xBar j : ℝ) := by
    intro j
    obtain ⟨σ, hσ_eq, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ i : Fin r, 0 ≤ σ * ((c i : ℝ) * (g i j : ℝ)) := by
      by_cases hdj : 0 ≤ xStar j - xBar j
      · refine ⟨1, Or.inl rfl, fun i ↦ ?_⟩
        have hgij : 0 ≤ g i j := by
          have := (hg_conf i).min_zero_le j; simpa [min_eq_left hdj] using this
        have hgR : (0 : ℝ) ≤ (g i j : ℝ) := by exact_mod_cast hgij
        simpa using mul_nonneg (Nat.cast_nonneg (c i)) hgR
      · push Not at hdj
        refine ⟨-1, Or.inr rfl, fun i ↦ ?_⟩
        have hgij : g i j ≤ 0 := by
          have := (hg_conf i).le_max_zero j; simpa [max_eq_left hdj.le] using this
        have hgR : (g i j : ℝ) ≤ 0 := by exact_mod_cast hgij
        have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (c i)) hgR
        linarith
    have hstep1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦
      convexOn_nsmul_sub_le (hφ j) (xBar j : ℝ) (g i j : ℝ) (c i)
    have hstep2 := convexOn_sum_sub_le (hφ j) (xBar j : ℝ) Finset.univ
      (fun i : Fin r ↦ (c i : ℝ) * (g i j : ℝ)) hσ_eq (fun i _ ↦ hsign i)
    have hsum_eq : (xBar j : ℝ) + ∑ i : Fin r, (c i : ℝ) * (g i j : ℝ) = (xStar j : ℝ) := by
      have hj := congrArg (fun v ↦ v j) hd_eq
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hjR : (xStar j : ℝ) - (xBar j : ℝ) = ∑ i : Fin r, (c i : ℝ) * (g i j : ℝ) := by
        exact_mod_cast hj
      linarith
    rw [hsum_eq] at hstep2; exact le_trans hstep1 hstep2
  have htotal : ∑ i : Fin r, (c i : ℝ) *
      (f (fun j ↦ ((xBar + g i) j : ℝ)) - f (fun j ↦ (xBar j : ℝ))) < 0 := calc
    _ = ∑ j : n, ∑ i : Fin r,
          (c i : ℝ) * (φ j ((xBar j : ℝ) + (g i j : ℝ)) - φ j (xBar j : ℝ)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [f, Pi.add_apply, Int.cast_add, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ j : n, (φ j (xStar j : ℝ) - φ j (xBar j : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = f (fun j ↦ (xStar j : ℝ)) - f (fun j ↦ (xBar j : ℝ)) := by
      simp [f, Finset.sum_sub_distrib]
    _ < 0 := sub_neg.mpr hlt
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r,
      (c i : ℝ) * (f (fun j ↦ ((xBar + g i) j : ℝ)) - f (fun j ↦ (xBar j : ℝ))) < 0 := by
    by_contra hall; push Not at hall
    exact not_le_of_gt htotal (Finset.sum_nonneg fun i _ ↦ hall i)
  have hc₀ : (0 : ℝ) < (c i₀ : ℝ) := by exact_mod_cast hc_pos i₀
  have hstep_mem : xBar + g i₀ ∈ A.feasibleSet b l u := by
    classical
    let μ : Fin r → ℕ := fun i ↦ if i = i₀ then 1 else 0
    have hpart := conformal_partial_sum_mem_feasibleSet (μ := μ) hxBar hxStar
      (fun i _ ↦ (hg_grav i).1) hd_eq (fun i _ ↦ hg_conf i)
      (fun i _ ↦ by
        dsimp [μ]
        split_ifs
        · exact hc_pos i
        · exact Nat.zero_le _)
    have hsum_eq : ∑ i : Fin r, (μ i : ℤ) • g i = g i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [μ, hi])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
      simp [μ]
    rwa [hsum_eq] at hpart
  have hgi₀_box : g i₀ ∈ Set.Icc (l - u) (u - l) :=
    ⟨fun j ↦ by have := hstep_mem.2.1 j; have := hxBar.2.2 j
                simp only [Pi.sub_apply, Pi.add_apply] at *; linarith,
     fun j ↦ by have := hstep_mem.2.2 j; have := hxBar.2.1 j
                simp only [Pi.sub_apply, Pi.add_apply] at *; linarith⟩
  exact ⟨g i₀, ⟨hg_grav i₀, hgi₀_box⟩, 1, Nat.one_pos, by simpa using hstep_mem,
    by simpa using (show f (fun j ↦ ((xBar + g i₀) j : ℝ)) < f (fun j ↦ (xBar j : ℝ)) by
      nlinarith)⟩

/-- The Graver basis `A.graverBasis` is a test set for minimizing any separable convex objective
over `A.feasibleSet b l u`. -/
theorem graverBasis_isTestSet_separable_convex (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ)
    (φ : n → ℝ → ℝ) (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) :
    IsTestSet (A.feasibleSet b l u) (fun x ↦ ∑ j, φ j (x j)) A.graverBasis :=
  (graverBasis_inter_Icc_isTestSet_separable_convex A b l u φ hφ).mono Set.inter_subset_left

end Matrix

/-- Exact Graver-best augmentation: starting from `x`, repeatedly moves to a best strictly
improving feasible iterate `y = x + (lam : ℤ) • t ∈ S` over all directions `t ∈ T` and positive
integer step lengths `lam > 0`, terminating by strict descent of `{y ∈ S | f y < f x}.ncard`. -/
noncomputable def graverBestAugment (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) (x : n → ℤ) : n → ℤ := by
  classical
  let reach : Set (n → ℤ) :=
    {y ∈ S | (∃ t ∈ T, ∃ lam : ℕ, 0 < lam ∧ y = x + (lam : ℤ) • t) ∧
      f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))}
  exact if hne : reach.Nonempty then
    let hfin : reach.Finite := hS.subset fun _ hy ↦ hy.1
    let hmin := Finset.exists_min_image hfin.toFinset (fun y ↦ f (fun j ↦ (y j : ℝ)))
      (hfin.toFinset_nonempty.mpr hne)
    graverBestAugment S hS T f (Classical.choose hmin)
  else
    x
termination_by {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))}.ncard
decreasing_by
  have hy_reach : Classical.choose hmin ∈ reach :=
    (Set.Finite.mem_toFinset hfin).mp (Classical.choose_spec hmin).1
  have hsub : {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ ((Classical.choose hmin) j : ℝ))} ⊂
      {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))} :=
    ⟨fun y hy ↦ ⟨hy.1, lt_trans hy.2 hy_reach.2.2⟩,
      fun hle ↦ lt_irrefl _ (hle ⟨hy_reach.1, hy_reach.2.2⟩).2⟩
  exact Set.ncard_lt_ncard hsub (hS.subset fun _ hy ↦ hy.1)

/-- `graverBestAugment` preserves membership in `S`, never increases the objective `f`, and returns
a point admitting no strictly improving positive integer step along any `t ∈ T`. -/
theorem graverBestAugment_spec (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) {x : n → ℤ} (hx : x ∈ S) :
    let xStar := graverBestAugment S hS T f x
    xStar ∈ S ∧
      f (fun j ↦ (xStar j : ℝ)) ≤ f (fun j ↦ (x j : ℝ)) ∧
      ∀ t ∈ T, ∀ lam : ℕ, 0 < lam → xStar + (lam : ℤ) • t ∈ S →
        f (fun j ↦ (xStar j : ℝ)) ≤ f (fun j ↦ ((xStar + (lam : ℤ) • t) j : ℝ)) := by
  classical
  induction hcard : {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))}.ncard
      using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [graverBestAugment]
    set reach : Set (n → ℤ) :=
      {y ∈ S | (∃ t ∈ T, ∃ lam : ℕ, 0 < lam ∧ y = x + (lam : ℤ) • t) ∧
        f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))}
    by_cases hne : reach.Nonempty
    · rw [dite_eq_left hne]
      set hfin : reach.Finite := hS.subset fun _ hy ↦ hy.1
      set hmin := Finset.exists_min_image hfin.toFinset (fun y ↦ f (fun j ↦ (y j : ℝ)))
        (hfin.toFinset_nonempty.mpr hne)
      set y₀ := Classical.choose hmin
      have hy_reach : y₀ ∈ reach := (Set.Finite.mem_toFinset hfin).mp (Classical.choose_spec hmin).1
      have hsub : {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (y₀ j : ℝ))} ⊂
          {y ∈ S | f (fun j ↦ (y j : ℝ)) < f (fun j ↦ (x j : ℝ))} :=
        ⟨fun y hy ↦ ⟨hy.1, lt_trans hy.2 hy_reach.2.2⟩,
          fun hle ↦ lt_irrefl _ (hle ⟨hy_reach.1, hy_reach.2.2⟩).2⟩
      obtain ⟨hmem, hle, hloc⟩ :=
        ih _ (hcard ▸ Set.ncard_lt_ncard hsub (hS.subset fun _ hy ↦ hy.1)) hy_reach.1 rfl
      exact ⟨hmem, le_trans hle hy_reach.2.2.le, hloc⟩
    · rw [dite_eq_right hne]
      refine ⟨hx, le_rfl, fun t ht lam hlam hxt ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact hne ⟨x + (lam : ℤ) • t, hxt, ⟨t, ht, lam, hlam, rfl⟩, hlt⟩

/-- `graverBestAugment` preserves feasibility in `S`. -/
theorem graverBestAugment_mem (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) {x : n → ℤ} (hx : x ∈ S) : graverBestAugment S hS T f x ∈ S :=
  (graverBestAugment_spec S hS T f hx).1

/-- `graverBestAugment` never increases the objective value. -/
theorem graverBestAugment_le (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) {x : n → ℤ} (hx : x ∈ S) :
    f (fun j ↦ ((graverBestAugment S hS T f x) j : ℝ)) ≤ f (fun j ↦ (x j : ℝ)) :=
  (graverBestAugment_spec S hS T f hx).2.1

/-- `graverBestAugment` terminates at a local minimizer with respect to all positive integer
multiples of directions in `T`. -/
theorem graverBestAugment_local_min (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) {x : n → ℤ} (hx : x ∈ S) :
    ∀ t ∈ T, ∀ lam : ℕ, 0 < lam → graverBestAugment S hS T f x + (lam : ℤ) • t ∈ S →
      f (fun j ↦ ((graverBestAugment S hS T f x) j : ℝ)) ≤
        f (fun j ↦ ((graverBestAugment S hS T f x + (lam : ℤ) • t) j : ℝ)) :=
  (graverBestAugment_spec S hS T f hx).2.2

/-- When `T` is a test set for `(S, f)`, `graverBestAugment` returns a global minimizer on `S`. -/
theorem graverBestAugment_isMinOn (S : Set (n → ℤ)) (hS : S.Finite) (T : Set (n → ℤ))
    (f : (n → ℝ) → ℝ) (hT : IsTestSet S f T) {x : n → ℤ} (hx : x ∈ S) :
    ∀ y ∈ S, f (fun j ↦ ((graverBestAugment S hS T f x) j : ℝ)) ≤ f (fun j ↦ (y j : ℝ)) :=
  isTestSet_iff_local_min_imp_global_min.mp hT _
    (graverBestAugment_mem S hS T f hx) (graverBestAugment_local_min S hS T f hx)

/-- Exact global optimality of Graver-best augmentation for separable convex objectives on
`A.feasibleSet b l u`. -/
theorem Matrix.graverBestAugment_isMinOn_separable_convex {m : Type*} [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ) (φ : n → ℝ → ℝ)
    (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) {x : n → ℤ} (hx : x ∈ A.feasibleSet b l u) :
    let xStar := graverBestAugment (A.feasibleSet b l u) (A.feasibleSet_finite b l u)
      A.graverBasis (fun y ↦ ∑ j, φ j (y j)) x
    xStar ∈ A.feasibleSet b l u ∧
      ∀ y ∈ A.feasibleSet b l u, ∑ j, φ j (xStar j : ℝ) ≤ ∑ j, φ j (y j : ℝ) :=
  ⟨graverBestAugment_mem _ _ _ _ hx,
    graverBestAugment_isMinOn _ _ _ _ (A.graverBasis_isTestSet_separable_convex b l u φ hφ) hx⟩

end TestSetAndAugmentation

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- Nontrivial separation witness for `ConformalLe` on `Fin 2 → ℤ`: `![1, 0]` and `![0, 1]` are
conformally incomparable, whereas `![1, 0]` is conformally below `![1, 1]`. -/
theorem exists_nontrivial_conformalLe_separation :
    ∃ x y z : Fin 2 → ℤ, ConformalLe x z ∧ ¬ ConformalLe x y ∧ ¬ ConformalLe y x := by
  refine ⟨![1, 0], ![0, 1], ![1, 1], fun i ↦ by fin_cases i <;> simp,
    fun h ↦ by have := (h 0).2; norm_num at this,
    fun h ↦ by have := (h 1).2; norm_num at this⟩

/-- Nontrivial separation witness for `Matrix.graverBasis` on `Fin 2 → ℤ`: for the $1 \times 2$
integer matrix $A = (1\;\;-1)$, the vector $(1, 1)$ belongs to `A.graverBasis` while $(2, 2)$ lies
in `LinearMap.ker A.mulVecLin` but not in `A.graverBasis`. -/
theorem Matrix.exists_nontrivial_graverBasis_separation :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℤ) (g h : Fin 2 → ℤ),
      g ∈ A.graverBasis ∧ h ∈ LinearMap.ker A.mulVecLin ∧ h ∉ A.graverBasis := by
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let g : Fin 2 → ℤ := ![1, 1]
  let h : Fin 2 → ℤ := ![2, 2]
  have hgK : g ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]; funext i; fin_cases i
    simp [A, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hhK : h ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]; funext i; fin_cases i
    simp [A, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg0 : g ≠ 0 := fun heq ↦ by simpa [g] using congrArg (fun u ↦ u 0) heq
  have hgGrav : g ∈ A.graverBasis := by
    refine ⟨hgK, hg0, fun v hvK hv0 hconf ↦ ?_⟩
    have hv_eq : v 0 = v 1 := by
      have := congrArg (fun u ↦ u 0) (LinearMap.mem_ker.mp hvK)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, ↓reduceIte, Pi.zero_apply, A] at this
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at this
      omega
    have h0 := hconf 0
    simp only [g, Matrix.cons_val_zero, mul_one, abs_one, abs_le] at h0
    have hv_ne0 : v 0 ≠ 0 := fun h00 ↦ hv0 (funext fun j ↦ by
      fin_cases j
      · exact h00
      · exact hv_eq.symm.trans h00)
    funext j; fin_cases j
    · simp only [g]; exact show v 0 = 1 by omega
    · simp only [g]; exact show v 1 = 1 by omega
  have hhNot : h ∉ A.graverBasis := fun hhGrav ↦ by
    have heq := hhGrav.2.2 g hgK hg0 fun j ↦ by fin_cases j <;> simp [g, h]
    have := congrArg (fun u ↦ u 0) heq; norm_num [g, h] at this
  exact ⟨A, g, h, hgGrav, hhK, hhNot⟩

end Witnesses
