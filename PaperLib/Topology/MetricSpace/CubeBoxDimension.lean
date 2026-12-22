module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $b$-Adic Cube Partitions and Box-Counting Dimension of Graphs

This module formalizes $b$-adic half-open coordinate cubes (`Metric.adicCube`), the $b$-adic cube
grid (`Metric.adicGrid`), and the $b$-adic cube covering number (`Metric.adicCubeCoveringNumber`)
in Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), together with their Lebesgue
volume bounds, exact equivalence with `Metric.lowerBoxDim` and `Metric.upperBoxDim`, slice-sum
decomposition for graphs over $[0, 1)$, translation and product-metric invariance, and the upper
box-counting dimension bound for $\alpha$-Hölder graphs.

## Main declarations

- `Metric.adicCube`, `Metric.adicCube_def`, `Metric.mem_adicCube_iff`,
  `Metric.adicCube_nonempty`, `Metric.adicCube_pairwiseDisjoint`, `Metric.adicCube_injective`,
  `Metric.iUnion_adicCube`, `Metric.dist_le_of_mem_adicCube`, `Metric.adicCube_subset_closedBall`,
  `Metric.measurableSet_adicCube`, `Metric.volume_adicCube`: $b$-adic half-open coordinate cubes
  in $\mathbb{R}^d$, their partition, diameter, measurability, and exact Lebesgue volume
  $b^{-nd}$.
- `Metric.adicGrid`, `Metric.adicCubeCoverSet`, `Metric.adicCubeCoveringNumber`,
  `Metric.adicGrid_def`, `Metric.adicCubeCoverSet_def`, `Metric.mem_adicCubeCoverSet_iff`,
  `Metric.adicCubeCoveringNumber_def`, `Metric.adicCubeCoverSet_finite`,
  `Metric.adicCubeCoveringNumber_mono`, `Metric.adicCubeCoveringNumber_eq_ncard_adicGrid`:
  $b$-adic grid, active cube index sets, finiteness on bounded sets, and monotonicity.
- `Metric.volume_le_adicCubeCoveringNumber_mul`,
  `Metric.volume_real_mul_pow_le_adicCubeCoveringNumber`,
  `Metric.pi_mul_sq_mul_pow_le_adicCubeCoveringNumber_of_ball_subset`: Lebesgue volume lower bounds
  for $b$-adic cube covering numbers, including the planar disk specialization
  $\pi r^2 b^{2n} \le N_n^{b,2}(A)$.
- `Metric.coveringNumber_le_adicCubeCoveringNumber`,
  `Metric.adicCubeCoveringNumber_le_three_pow_mul_coveringNumber`,
  `Metric.lowerBoxDim_eq_liminf_adicCube`, `Metric.upperBoxDim_eq_limsup_adicCube`,
  `Metric.le_lowerBoxDim_of_eventually_adicCubeCoveringNumber_ge`,
  `Metric.upperBoxDim_le_of_eventually_adicCubeCoveringNumber_le`: covering-number sandwich, exact
  logarithmic `liminf`/`limsup` characterizations of `Metric.lowerBoxDim` and `Metric.upperBoxDim`
  via $b$-adic cube counts for $b \ge 2$ and $d \ge 1$, and asymptotic power-law criteria.
- `Metric.graphOnUnitInterval`, `Metric.graphOnUnitInterval_def`,
  `Metric.mem_graphOnUnitInterval_iff`, `Metric.isBounded_graphOnUnitInterval`,
  `Metric.adicCubeCoveringNumber_graphOnUnitInterval`,
  `Metric.lowerBoxDim_graphOnUnitInterval_add_const`,
  `Metric.upperBoxDim_graphOnUnitInterval_add_const`,
  `Metric.lowerBoxDim_prod_graph_eq_graphOnUnitInterval`,
  `Metric.upperBoxDim_prod_graph_eq_graphOnUnitInterval`,
  `Metric.upperBoxDim_graphOnUnitInterval_le_of_holderOnWith`: graphs over $[0, 1)$, exact
  slice-sum decomposition of $b$-adic cube covering numbers, translation invariance, bi-Lipschitz
  equivalence with product graphs, and the Hölder upper bound
  $\overline{\dim}_{\mathrm{B}}(\Gamma_{[0, 1)}(f)) \le d + 1 - d\alpha$.
- `Metric.adicCubeCoveringNumber_graphOnUnitInterval_const`,
  `Metric.lowerBoxDim_graphOnUnitInterval_const`,
  `Metric.upperBoxDim_graphOnUnitInterval_const`: exact cube count $b^n$ and exact lower and upper
  box-counting dimension $1$ for graphs of constant functions.

## References

* Haojie Ren, *Box dimension of the graphs of the generalized Weierstrass-type functions*,
  arXiv:2210.12434 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### $b$-Adic Half-Open Cubes in $\mathbb{R}^d$ -/

section AdicCubes

/-- The $b$-adic half-open coordinate cube of generation $n \in \mathbb{N}$ and integer multi-index
$k : \mathrm{Fin}\,d \to \mathbb{Z}$ in Euclidean space $\mathbb{R}^d$, given by
$\prod_{i} [k_i / b^n, (k_i + 1) / b^n)$. -/
def adicCube {d : ℕ} (b n : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d,
    (k i : ℝ) / (b : ℝ) ^ n ≤ x i ∧ x i < ((k i : ℝ) + 1) / (b : ℝ) ^ n}

/-- Definitional unfolding of `Metric.adicCube`. -/
theorem adicCube_def {d : ℕ} (b n : ℕ) (k : Fin d → ℤ) :
    adicCube b n k =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
        (k i : ℝ) / (b : ℝ) ^ n ≤ x i ∧ x i < ((k i : ℝ) + 1) / (b : ℝ) ^ n} :=
  rfl

/-- Coordinatewise membership criterion for `Metric.adicCube`. -/
@[grind =]
theorem mem_adicCube_iff {d b n : ℕ} {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ adicCube b n k ↔
      ∀ i : Fin d,
        (k i : ℝ) / (b : ℝ) ^ n ≤ x i ∧ x i < ((k i : ℝ) + 1) / (b : ℝ) ^ n :=
  Iff.rfl

/-- Every $b$-adic cube with $b \ge 1$ is nonempty (containing its lower corner). -/
theorem adicCube_nonempty {d b n : ℕ} (hb : 1 ≤ b) (k : Fin d → ℤ) :
    (adicCube b n k).Nonempty := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (k i : ℝ) / (b : ℝ) ^ n), fun i ↦ ?_⟩
  exact ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one (k i : ℝ)) hb_pos⟩

/-- Distinct integer multi-indices define disjoint $b$-adic cubes when $b \ge 1$. -/
theorem adicCube_pairwiseDisjoint {d b n : ℕ} (hb : 1 ≤ b) :
    Pairwise (Function.onFun Disjoint (adicCube (d := d) b n)) := by
  intro k₁ k₂ hne
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  ext i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hb_pos).mp ((hx₁ i).1.trans_lt (hx₂ i).2)
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hb_pos).mp ((hx₂ i).1.trans_lt (hx₁ i).2)
  exact le_antisymm (Int.lt_add_one_iff.mp (by exact_mod_cast hlt1))
    (Int.lt_add_one_iff.mp (by exact_mod_cast hlt2))

/-- The indexing map $k \mapsto \mathrm{adicCube}\,b\,n\,k$ is injective when $b \ge 1$. -/
theorem adicCube_injective {d b n : ℕ} (hb : 1 ≤ b) :
    Function.Injective (adicCube (d := d) b n) := by
  intro k₁ k₂ heq
  by_contra hne
  have hdisj : Disjoint (adicCube b n k₁) (adicCube b n k₂) :=
    adicCube_pairwiseDisjoint (d := d) (n := n) hb hne
  rw [heq, disjoint_self] at hdisj
  exact (adicCube_nonempty hb k₂).ne_empty hdisj

/-- The $b$-adic cubes of generation $n$ cover all of $\mathbb{R}^d$ when $b \ge 1$. -/
theorem iUnion_adicCube {d b n : ℕ} (hb : 1 ≤ b) :
    ⋃ k : Fin d → ℤ, adicCube b n k = (univ : Set (EuclideanSpace ℝ (Fin d))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨fun i ↦ ⌊x i * (b : ℝ) ^ n⌋, fun i ↦ ?_⟩
  exact ⟨(div_le_iff₀ hb_pos).mpr (Int.floor_le (x i * (b : ℝ) ^ n)),
    (lt_div_iff₀ hb_pos).mpr (Int.lt_floor_add_one (x i * (b : ℝ) ^ n))⟩

/-- Any two points in the same $b$-adic cube of generation $n$ satisfy
$\mathrm{dist}(x, y) \le \sqrt{d} / b^n$ when $b \ge 1$. -/
theorem dist_le_of_mem_adicCube {d b n : ℕ} (hb : 1 ≤ b) {k : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ adicCube b n k) (hy : y ∈ adicCube b n k) :
    dist x y ≤ Real.sqrt (d : ℝ) / (b : ℝ) ^ n := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ i : Fin d, dist (x i) (y i) ^ 2 ≤ (1 / (b : ℝ) ^ n) ^ 2 := fun i ↦ by
    have h1 : ((k i : ℝ) + 1) / (b : ℝ) ^ n - (k i : ℝ) / (b : ℝ) ^ n = 1 / (b : ℝ) ^ n := by
      rw [← sub_div, add_sub_cancel_left]
    have hdiff : |x i - y i| ≤ 1 / (b : ℝ) ^ n :=
      abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
    rw [Real.dist_eq]
    exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) hdiff
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) / ((b : ℝ) ^ n) ^ 2 := calc
    ∑ i : Fin d, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin d, (1 / (b : ℝ) ^ n) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) / ((b : ℝ) ^ n) ^ 2 := by simp [div_eq_mul_inv, mul_comm]
  calc
    Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) / ((b : ℝ) ^ n) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) / (b : ℝ) ^ n := by
      rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hb_pos.le]

/-- Every $b$-adic cube containing $x$ is contained in the closed ball centered at $x$ of radius
$\sqrt{d} / b^n$ when $b \ge 1$. -/
theorem adicCube_subset_closedBall {d b n : ℕ} (hb : 1 ≤ b) {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ adicCube b n k) :
    adicCube b n k ⊆ closedBall x (Real.sqrt (d : ℝ) / (b : ℝ) ^ n) :=
  fun _ hy ↦ mem_closedBall.mpr (dist_le_of_mem_adicCube hb hy hx)

/-- Preimage identity expressing `Metric.adicCube` as a coordinate product of half-open intervals
under `(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm`. -/
private lemma adicCube_eq_preimage_pi_Ico {d : ℕ} (b n : ℕ) (k : Fin d → ℤ) :
    adicCube b n k =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i : Fin d ↦
          Ico ((k i : ℝ) / (b : ℝ) ^ n) (((k i : ℝ) + 1) / (b : ℝ) ^ n)) := by
  ext x
  simp [adicCube, Set.mem_pi, Set.mem_Ico]

/-- Every $b$-adic cube in $\mathbb{R}^d$ is Borel measurable. -/
theorem measurableSet_adicCube {d : ℕ} (b n : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (adicCube b n k) := by
  rw [adicCube_eq_preimage_pi_Ico]
  exact ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

/-- The $d$-dimensional Lebesgue volume of any $b$-adic cube of generation $n$ is $(b^n)^{-d}$
when $b \ge 1$. -/
theorem volume_adicCube {d b n : ℕ} (hb : 1 ≤ b) (k : Fin d → ℤ) :
    volume (adicCube b n k) = ENNReal.ofReal (((b : ℝ) ^ n)⁻¹ ^ d) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  let a : Fin d → ℝ := fun i ↦ (k i : ℝ) / (b : ℝ) ^ n
  let c : Fin d → ℝ := fun i ↦ ((k i : ℝ) + 1) / (b : ℝ) ^ n
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmeas : MeasurableSet (Set.univ.pi (fun i : Fin d ↦ Ico (a i) (c i))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [adicCube_eq_preimage_pi_Ico, hmp.measure_preimage hmeas.nullMeasurableSet, Real.volume_pi_Ico]
  have hsub : ∀ i : Fin d, c i - a i = ((b : ℝ) ^ n)⁻¹ := fun i ↦ by
    dsimp only [a, c]; rw [← sub_div, add_sub_cancel_left, one_div]
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (inv_nonneg.mpr hb_pos.le) d).symm

end AdicCubes

/-! ### $b$-Adic Grids, Cube Covering Numbers, and Volume Lower Bounds -/

section AdicCoveringNumber

/-- The $b$-adic grid of generation $n$ in $\mathbb{R}^d$, consisting of all $b$-adic cubes
`Metric.adicCube b n k` for $k : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
def adicGrid (b n d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range (adicCube (d := d) b n)

/-- The set of integer multi-indices $k : \mathrm{Fin}\,d \to \mathbb{Z}$ whose $b$-adic cube of
generation $n$ intersects $A \subseteq \mathbb{R}^d$. -/
def adicCubeCoverSet {d : ℕ} (b n : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Fin d → ℤ) :=
  {k | (adicCube b n k ∩ A).Nonempty}

/-- The $b$-adic cube covering number $N_n^{b,d}(A) \in \mathbb{N}$ of a subset
$A \subseteq \mathbb{R}^d$, defined as the cardinality of the set of generation-$n$ $b$-adic cube
indices intersecting $A$. -/
noncomputable def adicCubeCoveringNumber {d : ℕ} (b n : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (adicCubeCoverSet b n A).ncard

/-- Definitional unfolding of `Metric.adicGrid`. -/
theorem adicGrid_def (b n d : ℕ) :
    adicGrid b n d = Set.range (adicCube (d := d) b n) :=
  rfl

/-- Definitional unfolding of `Metric.adicCubeCoverSet`. -/
theorem adicCubeCoverSet_def {d : ℕ} (b n : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    adicCubeCoverSet b n A = {k | (adicCube b n k ∩ A).Nonempty} :=
  rfl

/-- Membership characterization for `Metric.adicCubeCoverSet`. -/
@[simp, grind =]
theorem mem_adicCubeCoverSet_iff {d b n : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {k : Fin d → ℤ} :
    k ∈ adicCubeCoverSet b n A ↔ (adicCube b n k ∩ A).Nonempty :=
  Iff.rfl

/-- Definitional unfolding of `Metric.adicCubeCoveringNumber`. -/
theorem adicCubeCoveringNumber_def {d : ℕ} (b n : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    adicCubeCoveringNumber b n A = (adicCubeCoverSet b n A).ncard :=
  rfl

/-- Coordinatewise bound for any cube intersecting a closed ball around $y$ of radius $r$. -/
private lemma int_sub_floor_lt_of_mem_adicCube_inter_closedBall {d b n : ℕ} (hb : 1 ≤ b)
    {y x : EuclideanSpace ℝ (Fin d)} {r : ℝ} {k : Fin d → ℤ}
    (hx_cube : x ∈ adicCube b n k) (hx_ball : x ∈ closedBall y r) (i : Fin d) :
    |(k i : ℝ) - (⌊y i * (b : ℝ) ^ n⌋ : ℝ)| < r * (b : ℝ) ^ n + 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hcoord_dist : |x i - y i| ≤ r :=
    (Real.dist_eq (x i) (y i) ▸ PiLp.dist_apply_le x y i).trans (mem_closedBall.mp hx_ball)
  have hxb_diff : |x i * (b : ℝ) ^ n - y i * (b : ℝ) ^ n| ≤ r * (b : ℝ) ^ n := by
    rw [← sub_mul, abs_mul, abs_of_pos hb_pos]
    exact mul_le_mul_of_nonneg_right hcoord_dist hb_pos.le
  have hk_lo : (k i : ℝ) ≤ x i * (b : ℝ) ^ n := (div_le_iff₀ hb_pos).mp (hx_cube i).1
  have hk_hi : x i * (b : ℝ) ^ n < (k i : ℝ) + 1 := (lt_div_iff₀ hb_pos).mp (hx_cube i).2
  have hfl_lo : (⌊y i * (b : ℝ) ^ n⌋ : ℝ) ≤ y i * (b : ℝ) ^ n := Int.floor_le _
  have hfl_hi : y i * (b : ℝ) ^ n < (⌊y i * (b : ℝ) ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le] at hxb_diff
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Every bounded subset of $\mathbb{R}^d$ meets only finitely many $b$-adic cubes of generation
$n$ when $b \ge 1$. -/
theorem adicCubeCoverSet_finite {d b : ℕ} (n : ℕ) (hb : 1 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    (adicCubeCoverSet b n A).Finite := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let M : ℤ := ⌈max R 0 * (b : ℝ) ^ n⌉ + 2
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-M) M
  refine F.finite_toSet.subset fun k hk ↦ ?_
  rcases hk with ⟨x, hxk, hxA⟩
  have hxball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0) :=
    closedBall_subset_closedBall (le_max_left R 0) (hR hxA)
  simp only [Finset.mem_coe, F, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hlt := int_sub_floor_lt_of_mem_adicCube_inter_closedBall hb hxk hxball i
  simp only [PiLp.zero_apply, zero_mul, Int.floor_zero, Int.cast_zero, sub_zero] at hlt
  have hM_ge : max R 0 * (b : ℝ) ^ n + 2 ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Int.le_ceil (max R 0 * (b : ℝ) ^ n)]
  have habs := abs_lt.mp (hlt.trans_le hM_ge)
  exact ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩

/-- Subset monotonicity of $b$-adic cube covering numbers on bounded sets when $b \ge 1$. -/
theorem adicCubeCoveringNumber_mono {d b n : ℕ} (hb : 1 ≤ b)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    adicCubeCoveringNumber b n A ≤ adicCubeCoveringNumber b n B :=
  Set.ncard_le_ncard (fun _ ⟨x, hxk, hxA⟩ ↦ ⟨x, hxk, hAB hxA⟩) (adicCubeCoverSet_finite n hb hB)

/-- Identification of `Metric.adicCubeCoveringNumber` with the cardinality of the set of grid
elements in `Metric.adicGrid b n d` that intersect $A$, when $b \ge 1$. -/
theorem adicCubeCoveringNumber_eq_ncard_adicGrid {d b n : ℕ} (hb : 1 ≤ b)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    adicCubeCoveringNumber b n A =
      {D ∈ adicGrid b n d | (D ∩ A).Nonempty}.ncard := by
  have himg : adicCube (d := d) b n '' adicCubeCoverSet b n A =
      {D ∈ adicGrid b n d | (D ∩ A).Nonempty} := by
    ext D
    simp only [mem_image, mem_adicCubeCoverSet_iff, mem_ofPred_eq, adicGrid_def, mem_range]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, h⟩, h ▸ hk⟩, fun ⟨⟨k, h⟩, hk⟩ ↦ ⟨k, h ▸ hk, h⟩⟩
  rw [adicCubeCoveringNumber_def, ← himg,
    Set.ncard_image_of_injective _ (adicCube_injective hb)]

/-- Every subset $A \subseteq \mathbb{R}^d$ is covered by the $b$-adic cubes indexed by
`Metric.adicCubeCoverSet b n A` when $b \ge 1$. -/
private lemma subset_biUnion_adicCubeCoverSet {d b n : ℕ} (hb : 1 ≤ b)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    A ⊆ ⋃ k ∈ adicCubeCoverSet b n A, adicCube b n k := by
  intro x hxA
  have hxU : x ∈ ⋃ k : Fin d → ℤ, adicCube b n k := by rw [iUnion_adicCube hb]; exact mem_univ x
  rcases mem_iUnion.mp hxU with ⟨k, hxk⟩
  exact mem_biUnion (show k ∈ adicCubeCoverSet b n A from ⟨x, hxk, hxA⟩) hxk

/-- Volume upper bound by $b$-adic cube covering number: for $b \ge 1$ and bounded
$A \subseteq \mathbb{R}^d$, $\mathrm{vol}(A) \le N_n^{b,d}(A) \cdot (b^n)^{-d}$ in $[0, \infty]$. -/
theorem volume_le_adicCubeCoveringNumber_mul {d b n : ℕ} (hb : 1 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    volume A ≤
      (adicCubeCoveringNumber b n A : ℝ≥0∞) * ENNReal.ofReal (((b : ℝ) ^ n)⁻¹ ^ d) := by
  have hfin := adicCubeCoverSet_finite n hb hA
  let S : Finset (Fin d → ℤ) := hfin.toFinset
  have hcov : A ⊆ ⋃ k ∈ S, adicCube b n k := fun x hx ↦ by
    rcases mem_iUnion₂.mp (subset_biUnion_adicCubeCoverSet hb A hx) with ⟨k, hk, hxk⟩
    exact mem_iUnion₂.mpr ⟨k, hfin.mem_toFinset.mpr hk, hxk⟩
  have hcard : S.card = adicCubeCoveringNumber b n A := by
    rw [adicCubeCoveringNumber_def, Set.ncard_eq_toFinset_card _ hfin]
  calc
    volume A ≤ volume (⋃ k ∈ S, adicCube b n k) := measure_mono hcov
    _ ≤ ∑ k ∈ S, volume (adicCube b n k) := measure_biUnion_finset_le S _
    _ = ∑ _k ∈ S, ENNReal.ofReal (((b : ℝ) ^ n)⁻¹ ^ d) :=
      Finset.sum_congr rfl fun k _ ↦ volume_adicCube hb k
    _ = (adicCubeCoveringNumber b n A : ℝ≥0∞) * ENNReal.ofReal (((b : ℝ) ^ n)⁻¹ ^ d) := by
      simp [hcard]

/-- Real volume lower bound for $b$-adic cube covering numbers: if $b \ge 1$, $A \subseteq
\mathbb{R}^d$ is bounded, and $U \subseteq A$, then
$\mathrm{vol}_{\mathbb{R}}(U) \cdot b^{nd} \le N_n^{b,d}(A)$. -/
theorem volume_real_mul_pow_le_adicCubeCoveringNumber {d b n : ℕ} (hb : 1 ≤ b)
    {A U : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (hUA : U ⊆ A) :
    volume.real U * (b : ℝ) ^ (n * d) ≤ (adicCubeCoveringNumber b n A : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hvol_le := (measure_mono hUA).trans (volume_le_adicCubeCoveringNumber_mul (n := n) hb hA)
  have htoReal : volume.real U ≤ (adicCubeCoveringNumber b n A : ℝ) * (((b : ℝ) ^ n)⁻¹ ^ d) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hb_pos.le) d)] at h1
  have hcancel : (((b : ℝ) ^ n)⁻¹ ^ d) * (b : ℝ) ^ (n * d) = 1 := by
    rw [inv_pow, pow_mul, inv_mul_cancel₀ (pow_pos hb_pos d).ne']
  calc
    volume.real U * (b : ℝ) ^ (n * d)
      ≤ ((adicCubeCoveringNumber b n A : ℝ) * (((b : ℝ) ^ n)⁻¹ ^ d)) * (b : ℝ) ^ (n * d) :=
        mul_le_mul_of_nonneg_right htoReal (pow_nonneg (by positivity) _)
    _ = (adicCubeCoveringNumber b n A : ℝ) := by rw [mul_assoc, hcancel, mul_one]

/-- Planar disk lower bound for $b$-adic cube covering numbers in $\mathbb{R}^2$: if $b \ge 1$,
$A \subseteq \mathbb{R}^2$ is bounded, $r \ge 0$, and $B(z, r) \subseteq A$, then
$\pi r^2 b^{2n} \le N_n^{b,2}(A)$. -/
theorem pi_mul_sq_mul_pow_le_adicCubeCoveringNumber_of_ball_subset {b n : ℕ} (hb : 1 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hA : Bornology.IsBounded A) (hr : 0 ≤ r) (hball : ball z r ⊆ A) :
    Real.pi * r ^ 2 * (b : ℝ) ^ (2 * n) ≤ (adicCubeCoveringNumber b n A : ℝ) := by
  have hvol_ball : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_comm]
  have hstep := volume_real_mul_pow_le_adicCubeCoveringNumber (d := 2) (n := n) hb hA hball
  rwa [hvol_ball, mul_comm n 2] at hstep

end AdicCoveringNumber

/-! ### Exact Equivalence with Lower and Upper Box-Counting Dimensions -/

section BoxDimensionEquivalence

/-- Internal covering numbers at scale $\sqrt{d} / b^n$ are bounded above by the $b$-adic cube
covering number of generation $n$ when $b \ge 1$ and $A$ is bounded. -/
theorem coveringNumber_le_adicCubeCoveringNumber {d b n : ℕ} (hb : 1 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    coveringNumber (Real.toNNReal (Real.sqrt (d : ℝ) / (b : ℝ) ^ n)) A ≤
      adicCubeCoveringNumber b n A := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hfin := adicCubeCoverSet_finite n hb hA
  let S := adicCubeCoverSet b n A
  choose p hp_cube hpA using fun k : S ↦ k.property
  have hcov : IsCover (Real.toNNReal (Real.sqrt (d : ℝ) / (b : ℝ) ^ n)) A (Set.range p) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hxA
    rcases mem_iUnion₂.mp (subset_biUnion_adicCubeCoverSet hb A hxA) with ⟨k, hk, hxk⟩
    refine mem_iUnion₂.mpr ⟨p ⟨k, hk⟩, mem_range_self (⟨k, hk⟩ : S), ?_⟩
    rw [mem_closedBall, Real.coe_toNNReal _ (div_nonneg (Real.sqrt_nonneg _) hb_pos.le)]
    exact dist_le_of_mem_adicCube hb hxk (hp_cube ⟨k, hk⟩)
  have hD_card : (Set.range p).encard ≤ (adicCubeCoveringNumber b n A : ℕ∞) := by
    have hS_encard : (univ : Set S).encard = S.encard := by
      have heq : (Subtype.val : S → (Fin d → ℤ)) '' (univ : Set S) = S := by simp
      exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard heq)
    calc
      (Set.range p).encard = (p '' (univ : Set S)).encard := by rw [image_univ]
      _ ≤ (univ : Set S).encard := encard_image_le p univ
      _ = S.encard := hS_encard
      _ = (adicCubeCoveringNumber b n A : ℕ∞) := by
        rw [adicCubeCoveringNumber_def, ← hfin.cast_ncard_eq]
  exact (hcov.coveringNumber_le_encard (Set.range_subset_iff.mpr hpA)).trans hD_card

/-- A closed ball of radius $r \le b^{-n}$ meets at most $3^d$ $b$-adic cubes of generation $n$
when $b \ge 1$. -/
private lemma adicCubeCoverSet_closedBall_encard_le {d b n : ℕ} (hb : 1 ≤ b)
    (y : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r ≤ 1 / (b : ℝ) ^ n) :
    (adicCubeCoverSet b n (closedBall y r)).encard ≤ (3 ^ d : ℕ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  let k₀ : Fin d → ℤ := fun i ↦ ⌊y i * (b : ℝ) ^ n⌋
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (k₀ i - 1) (k₀ i + 1)
  have hsub : adicCubeCoverSet b n (closedBall y r) ⊆ (F : Set (Fin d → ℤ)) := by
    intro k ⟨x, hxk, hxball⟩
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hcoord_dist : |x i - y i| ≤ 1 / (b : ℝ) ^ n :=
      ((Real.dist_eq (x i) (y i) ▸ PiLp.dist_apply_le x y i).trans (mem_closedBall.mp hxball)).trans
        hr
    have hxb : |x i * (b : ℝ) ^ n - y i * (b : ℝ) ^ n| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos hb_pos]
      have h1 := mul_le_mul_of_nonneg_right hcoord_dist hb_pos.le
      rwa [one_div, inv_mul_cancel₀ hb_pos.ne'] at h1
    have hk_lo : (k i : ℝ) ≤ x i * (b : ℝ) ^ n := (div_le_iff₀ hb_pos).mp (hxk i).1
    have hk_hi : x i * (b : ℝ) ^ n < (k i : ℝ) + 1 := (lt_div_iff₀ hb_pos).mp (hxk i).2
    have hfl_lo : (k₀ i : ℝ) ≤ y i * (b : ℝ) ^ n := Int.floor_le _
    have hfl_hi : y i * (b : ℝ) ^ n < (k₀ i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le] at hxb
    have hlo' : k₀ i - 2 < k i := by
      exact_mod_cast (by push_cast; linarith : ((k₀ i - 2 : ℤ) : ℝ) < (k i : ℝ))
    have hhi' : k i < k₀ i + 2 := by
      exact_mod_cast (by push_cast; linarith : (k i : ℝ) < ((k₀ i + 2 : ℤ) : ℝ))
    exact ⟨by omega, by omega⟩
  have hIcc_card : ∀ i : Fin d, (Finset.Icc (k₀ i - 1) (k₀ i + 1)).card = 3 := fun i ↦ by
    rw [Int.card_Icc]; omega
  have hcard : F.card = 3 ^ d := by rw [Fintype.card_piFinset]; simp [hIcc_card]
  exact (Set.encard_le_encard hsub).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, hcard])

/-- Upper bound on $b$-adic cube covering numbers in terms of internal covering numbers at any
radius $\varepsilon \le b^{-n}$: $N_n^{b,d}(A) \le 3^d \cdot N_\varepsilon(A)$ in
$\mathbb{N}_\infty$ when $b \ge 1$. -/
theorem adicCubeCoveringNumber_le_three_pow_mul_coveringNumber {d b n : ℕ} (hb : 1 ≤ b)
    (A : Set (EuclideanSpace ℝ (Fin d))) {ε : ℝ≥0} (hε : (ε : ℝ) ≤ 1 / (b : ℝ) ^ n) :
    (adicCubeCoveringNumber b n A : ℕ∞) ≤ (3 ^ d : ℕ) * coveringNumber ε A := by
  by_cases hcov_top : coveringNumber ε A = ⊤
  · rw [hcov_top, ENat.mul_top (by positivity : ((3 ^ d : ℕ) : ℕ∞) ≠ 0)]
    exact le_top
  · have hD_fin : (minimalCover ε A).Finite := finite_minimalCover
    have hD_cov : IsCover ε A (minimalCover ε A) := isCover_minimalCover hcov_top
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov
    let G : EuclideanSpace ℝ (Fin d) → Finset (Fin d → ℤ) := fun y ↦
      (adicCubeCoverSet_finite (A := closedBall y (ε : ℝ)) n hb isBounded_closedBall).toFinset
    have hsub : adicCubeCoverSet b n A ⊆ ((hD_fin.toFinset.biUnion G : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) := by
      intro k ⟨x, hxk, hxA⟩
      rcases mem_iUnion₂.mp (hD_cov hxA) with ⟨y, hyD, hxy⟩
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hD_fin.mem_toFinset.mpr hyD, ?_⟩)
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, hxk, hxy⟩
    have hG_card : ∀ y : EuclideanSpace ℝ (Fin d), (G y).card ≤ 3 ^ d := fun y ↦ by
      have h1 := adicCubeCoverSet_closedBall_encard_le (d := d) (b := b) (n := n) hb y hε
      rw [(adicCubeCoverSet_finite (A := closedBall y (ε : ℝ)) n hb
        isBounded_closedBall).encard_eq_coe_toFinset_card] at h1
      exact Nat.cast_le.mp h1
    have hcard_le : adicCubeCoveringNumber b n A ≤ 3 ^ d * hD_fin.toFinset.card := by
      calc
        adicCubeCoveringNumber b n A
          ≤ ((hD_fin.toFinset.biUnion G : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)).ncard :=
            Set.ncard_le_ncard hsub (hD_fin.toFinset.biUnion G).finite_toSet
        _ = (hD_fin.toFinset.biUnion G).card := Set.ncard_coe_finset _
        _ ≤ ∑ y ∈ hD_fin.toFinset, (G y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ hD_fin.toFinset, 3 ^ d := Finset.sum_le_sum fun y _ ↦ hG_card y
        _ = 3 ^ d * hD_fin.toFinset.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc
      (adicCubeCoveringNumber b n A : ℕ∞) ≤ ((3 ^ d * hD_fin.toFinset.card : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hcard_le
      _ = (3 ^ d : ℕ) * (minimalCover ε A).encard := by
        rw [Nat.cast_mul, ← hD_fin.encard_eq_coe_toFinset_card]
      _ = (3 ^ d : ℕ) * coveringNumber ε A := by rw [encard_minimalCover hcov_top]

/-- Helper converting a logarithmic upper bound $\log N / (n \log b) < s$ ($b \ge 2$, $n \ge 1$)
into the power bound $N \le b^{s n}$. -/
private lemma natCast_le_rpow_of_ofReal_log_div_mul_lt {b n N : ℕ} {s : ℝ≥0}
    (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hlt : ENNReal.ofReal (Real.log (N : ℝ) / ((n : ℝ) * Real.log (b : ℝ))) < (s : ℝ≥0∞)) :
    (N : ℝ) ≤ (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv_lt : Real.log (N : ℝ) / ((n : ℝ) * Real.log (b : ℝ)) < (s : ℝ) := by
    by_contra! hge
    exact hlt.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp only [Nat.cast_zero]; positivity
  · have hlog_lt := (div_lt_iff₀ (mul_pos hn_pos (Real.log_pos hb_gt1))).mp hdiv_lt
    rw [← Real.exp_log (Nat.cast_pos.mpr hpos), Real.rpow_def_of_pos hb_pos]
    exact (Real.exp_lt_exp.mpr (by linarith)).le

/-- Helper converting a power-law upper bound $N \le K \cdot b^{s n}$ for large enough $n$ into
$\log N / (n \log b) \le t$ whenever $s < t$. -/
private lemma ofReal_log_div_mul_le_of_le_mul_rpow {b n N : ℕ} {K s t : ℝ}
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hst : s < t) (ht : 0 ≤ t)
    (hN : (N : ℝ) ≤ K * (b : ℝ) ^ (s * (n : ℝ)))
    (hn_large : (max (Real.log K) 0 + 1) / ((t - s) * Real.log (b : ℝ)) ≤ (n : ℝ)) :
    ENNReal.ofReal (Real.log (N : ℝ) / ((n : ℝ) * Real.log (b : ℝ))) ≤ ENNReal.ofReal t := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp [ht]
  · have hK_pos : 0 < K := by
      by_contra! hK0
      have hle := mul_nonpos_of_nonpos_of_nonneg hK0 (Real.rpow_nonneg hb_pos.le (s * (n : ℝ)))
      have hpos' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpos
      linarith
    have hlog_N : Real.log (N : ℝ) ≤ Real.log K + s * ((n : ℝ) * Real.log (b : ℝ)) := calc
      Real.log (N : ℝ) ≤ Real.log (K * (b : ℝ) ^ (s * (n : ℝ))) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos) hN
      _ = Real.log K + s * ((n : ℝ) * Real.log (b : ℝ)) := by
        rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hb_pos _).ne', Real.log_rpow hb_pos]; ring
    have hden_pos : 0 < (t - s) * Real.log (b : ℝ) := mul_pos (sub_pos.mpr hst) hlogb_pos
    have hmul_ge := (div_le_iff₀ hden_pos).mp hn_large
    rw [div_le_iff₀ (mul_pos hn_pos hlogb_pos)]
    linarith [le_max_left (Real.log K) 0]

/-- Exact logarithmic `liminf` characterization of `Metric.lowerBoxDim` via $b$-adic cube covering
numbers for $d \ge 1$ and $b \ge 2$. -/
theorem lowerBoxDim_eq_liminf_adicCube {d b : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    lowerBoxDim A =
      liminf
        (fun n : ℕ ↦
          ENNReal.ofReal
            (Real.log (adicCubeCoveringNumber b n A : ℝ) / ((n : ℝ) * Real.log (b : ℝ))))
        atTop := by
  have hb1 : 1 ≤ b := by omega
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set g : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.log (adicCubeCoveringNumber b n A : ℝ) / ((n : ℝ) * Real.log (b : ℝ)))
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun u hu ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hu with ⟨s, hls, hsu⟩
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hls
    refine (lowerBoxDim_le_of_hasLowerBoxScaling (C := Real.toNNReal (Real.sqrt (d : ℝ) ^ (s : ℝ)))
      ⟨hA, fun δ hδ ↦ ?_⟩).trans_lt hsu
    have htend : Tendsto (fun n : ℕ ↦ Real.sqrt (d : ℝ) / (b : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb_pos.le)
          (inv_lt_one_of_one_lt₀ hb_gt1)).const_mul (Real.sqrt (d : ℝ))
    obtain ⟨n, hn_lt, hn_small, hn1⟩ := (hfreq.and_eventually
      ((htend.eventually (Iic_mem_nhds (NNReal.coe_pos.mpr hδ))).and
        (eventually_ge_atTop 1))).exists
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
    let ε : ℝ≥0 := Real.toNNReal (Real.sqrt (d : ℝ) / (b : ℝ) ^ n)
    have hN_real := natCast_le_rpow_of_ofReal_log_div_mul_lt hb hn1 hn_lt
    have hrpow_eq : (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) =
        Real.sqrt (d : ℝ) ^ (s : ℝ) * (Real.sqrt (d : ℝ) / (b : ℝ) ^ n)⁻¹ ^ (s : ℝ) := by
      rw [inv_div, Real.div_rpow hbn_pos.le hsqrt_pos.le, mul_div_cancel₀ _
        (Real.rpow_pos_of_pos hsqrt_pos _).ne', ← Real.rpow_natCast (b : ℝ) n,
        ← Real.rpow_mul hb_pos.le, mul_comm (n : ℝ) (s : ℝ)]
    have hN_enn : (adicCubeCoveringNumber b n A : ℝ≥0∞) ≤
        ↑(Real.toNNReal (Real.sqrt (d : ℝ) ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ)) := by
      rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hsqrt_pos.le _),
        Real.coe_toNNReal _ (div_nonneg hsqrt_pos.le hbn_pos.le)]
      exact hN_real.trans_eq hrpow_eq
    refine ⟨ε, Real.toNNReal_pos.mpr (div_pos hsqrt_pos hbn_pos),
      Real.toNNReal_le_iff_le_coe.mpr hn_small, ?_⟩
    exact (by simpa using ENat.toENNReal_mono (coveringNumber_le_adicCubeCoveringNumber hb1 hA) :
      (coveringNumber ε A : ℝ≥0∞) ≤ _).trans hN_enn
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun u hu ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hu with ⟨t, hst, htu⟩
    have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
    let K : ℝ := (3 ^ d : ℕ) * (C : ℝ) * (b : ℝ) ^ (s : ℝ)
    have hfreq : ∃ᶠ n : ℕ in atTop, g n ≤ ENNReal.ofReal (t : ℝ) := by
      refine frequently_atTop.mpr fun N₀ ↦ ?_
      let M : ℕ := max (max N₀ 1)
        (Nat.ceil ((max (Real.log K) 0 + 1) / (((t : ℝ) - (s : ℝ)) * Real.log (b : ℝ))) + 1)
      obtain ⟨ε, hε0, hεδ, hcov⟩ :=
        hC.2 (Real.toNNReal_pos.mpr (by positivity) : 0 < Real.toNNReal (1 / (b : ℝ) ^ (M + 1)))
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
      have hε_lt_bM : (ε : ℝ) < 1 / (b : ℝ) ^ M := by
        have h1 : (ε : ℝ) ≤ 1 / (b : ℝ) ^ (M + 1) := by
          have := NNReal.coe_le_coe.mpr hεδ; rwa [Real.coe_toNNReal _ (by positivity)] at this
        refine h1.trans_lt ?_
        rw [div_lt_div_iff_of_pos_left zero_lt_one (pow_pos hb_pos _) (pow_pos hb_pos _)]
        exact pow_lt_pow_right₀ hb_gt1 (Nat.lt_succ_self M)
      have hlog_ge_M : (M : ℝ) < (-Real.log (ε : ℝ)) / Real.log (b : ℝ) := by
        rw [lt_div_iff₀ hlogb_pos]
        have h1 := Real.log_lt_log hε_pos hε_lt_bM
        rw [one_div, Real.log_inv, Real.log_pow] at h1; linarith
      let n : ℕ := ⌊(-Real.log (ε : ℝ)) / Real.log (b : ℝ)⌋₊
      have hM_le_n : M ≤ n := Nat.le_floor hlog_ge_M.le
      have hn1 : 1 ≤ n := ((le_max_right N₀ 1).trans (le_max_left _ _)).trans hM_le_n
      have hε_le_bn : (ε : ℝ) ≤ 1 / (b : ℝ) ^ n := by
        have h1 :=
          (le_div_iff₀ hlogb_pos).mp (Nat.floor_le ((Nat.cast_nonneg M).trans hlog_ge_M.le))
        rw [← Real.exp_log hε_pos, ← Real.exp_log (one_div_pos.mpr (pow_pos hb_pos n)),
          one_div, Real.log_inv, Real.log_pow]
        exact Real.exp_le_exp.mpr (by linarith)
      have hbn1_lt_ε : ((b : ℝ) ^ (n + 1))⁻¹ < (ε : ℝ) := by
        have h1 :=
          (div_lt_iff₀ hlogb_pos).mp (Nat.lt_floor_add_one ((-Real.log (ε : ℝ)) / Real.log (b : ℝ)))
        rw [← Real.exp_log (inv_pos.mpr (pow_pos hb_pos (n + 1))),
          ← Real.exp_log hε_pos, Real.log_inv, Real.log_pow]
        push_cast; exact Real.exp_lt_exp.mpr (by linarith)
      have hN_real : (adicCubeCoveringNumber b n A : ℝ) ≤ K * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by
        have hstep := ENat.toENNReal_mono
          (adicCubeCoveringNumber_le_three_pow_mul_coveringNumber hb1 A hε_le_bn)
        rw [ENat.toENNReal_coe, ENat.toENNReal_mul, ENat.toENNReal_coe] at hstep
        have h1 : (adicCubeCoveringNumber b n A : ℝ≥0∞) ≤
            ↑(((3 ^ d : ℕ) : ℝ≥0) * (C * ε⁻¹ ^ (s : ℝ))) := by
          simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
            hstep.trans (mul_le_mul_of_nonneg_left hcov zero_le)
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h1
        push_cast at h1
        have hε_inv_le : (ε : ℝ)⁻¹ ≤ (b : ℝ) ^ (n + 1) :=
          (inv_le_comm₀ (pow_pos hb_pos (n + 1)) hε_pos).mp hbn1_lt_ε.le
        have hrpow_le :
            (ε : ℝ)⁻¹ ^ (s : ℝ) ≤ (b : ℝ) ^ (s : ℝ) * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := calc
          (ε : ℝ)⁻¹ ^ (s : ℝ) ≤ ((b : ℝ) ^ (n + 1)) ^ (s : ℝ) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hε_pos.le) hε_inv_le s.coe_nonneg
          _ = (b : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (s : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
          _ = (b : ℝ) ^ (s : ℝ) * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by
            push_cast
            rw [add_mul, one_mul, mul_comm (n : ℝ) (s : ℝ), Real.rpow_add hb_pos, mul_comm]
        calc
          (adicCubeCoveringNumber b n A : ℝ) ≤ (3 ^ d : ℕ) * ((C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ)) := by
            simpa using h1
          _ ≤ (3 ^ d : ℕ) * ((C : ℝ) * ((b : ℝ) ^ (s : ℝ) * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_le C.coe_nonneg) (by positivity)
          _ = K * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by dsimp only [K]; ring
      have hn_large :
          (max (Real.log K) 0 + 1) / (((t : ℝ) - (s : ℝ)) * Real.log (b : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right _ _)).trans hM_le_n)
      exact ⟨n, ((le_max_left N₀ 1).trans (le_max_left _ _)).trans hM_le_n,
        ofReal_log_div_mul_le_of_le_mul_rpow hb hn1 hst_real t.coe_nonneg hN_real hn_large⟩
    exact (by simpa only [ENNReal.ofReal_coe_nnreal] using liminf_le_of_frequently_le' hfreq :
      liminf g atTop ≤ (t : ℝ≥0∞)).trans_lt htu

/-- Exact logarithmic `limsup` characterization of `Metric.upperBoxDim` via $b$-adic cube covering
numbers for $d \ge 1$ and $b \ge 2$. -/
theorem upperBoxDim_eq_limsup_adicCube {d b : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    upperBoxDim A =
      limsup
        (fun n : ℕ ↦
          ENNReal.ofReal
            (Real.log (adicCubeCoveringNumber b n A : ℝ) / ((n : ℝ) * Real.log (b : ℝ))))
        atTop := by
  have hb1 : 1 ≤ b := by omega
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set g : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.log (adicCubeCoveringNumber b n A : ℝ) / ((n : ℝ) * Real.log (b : ℝ)))
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun u hu ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hu with ⟨s, hls, hsu⟩
    rcases eventually_atTop.mp (eventually_lt_of_limsup_lt hls (by isBoundedDefault)) with ⟨N₁, hN₁⟩
    let N₀ : ℕ := max N₁ 1
    let C₀ : ℝ≥0 := Real.toNNReal ((Real.sqrt (d : ℝ) * (b : ℝ)) ^ (s : ℝ))
    have hsmall : ∀ ⦃ε : ℝ≥0⦄, 0 < ε → (ε : ℝ) ≤ Real.sqrt (d : ℝ) / (b : ℝ) ^ N₀ →
        (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C₀ * ε⁻¹ ^ (s : ℝ)) := fun ε hε0 hε_le ↦ by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
      have hratio_ge : (b : ℝ) ^ N₀ ≤ Real.sqrt (d : ℝ) / (ε : ℝ) := by
        rw [le_div_iff₀ hε_pos]; linarith [(le_div_iff₀ (pow_pos hb_pos N₀)).mp hε_le]
      have hlog_ge : (N₀ : ℝ) ≤ Real.log (Real.sqrt (d : ℝ) / (ε : ℝ)) / Real.log (b : ℝ) := by
        rw [le_div_iff₀ hlogb_pos, ← Real.log_pow]
        exact Real.log_le_log (pow_pos hb_pos N₀) hratio_ge
      let k : ℕ := ⌊Real.log (Real.sqrt (d : ℝ) / (ε : ℝ)) / Real.log (b : ℝ)⌋₊
      let n : ℕ := k + 1
      have hN₀_le_n : N₀ ≤ n := (Nat.le_floor hlog_ge).trans (Nat.le_succ _)
      have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hN₀_le_n
      have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
      have hsqrt_div_le : Real.sqrt (d : ℝ) / (b : ℝ) ^ n ≤ (ε : ℝ) := by
        have h1 : Real.log (Real.sqrt (d : ℝ) / (ε : ℝ)) < (n : ℝ) * Real.log (b : ℝ) := by
          have := (div_lt_iff₀ hlogb_pos).mp
            (Nat.lt_floor_add_one (Real.log (Real.sqrt (d : ℝ) / (ε : ℝ)) / Real.log (b : ℝ)))
          simpa only [n, k, Nat.cast_add, Nat.cast_one] using this
        have h2 : Real.sqrt (d : ℝ) / (ε : ℝ) < (b : ℝ) ^ n := by
          rw [← Real.exp_log (div_pos hsqrt_pos hε_pos), ← Real.exp_log hbn_pos, Real.log_pow]
          exact Real.exp_lt_exp.mpr h1
        rw [div_le_iff₀ hbn_pos]; linarith [(div_lt_iff₀ hε_pos).mp h2]
      have hbn_le : (b : ℝ) ^ n ≤ (Real.sqrt (d : ℝ) * (b : ℝ)) * (ε : ℝ)⁻¹ := by
        have h1 : (k : ℝ) * Real.log (b : ℝ) ≤ Real.log (Real.sqrt (d : ℝ) / (ε : ℝ)) :=
          (le_div_iff₀ hlogb_pos).mp (Nat.floor_le ((Nat.cast_nonneg N₀).trans hlog_ge))
        have h2 : (b : ℝ) ^ k ≤ Real.sqrt (d : ℝ) / (ε : ℝ) := by
          rw [← Real.exp_log (pow_pos hb_pos k), ← Real.exp_log (div_pos hsqrt_pos hε_pos),
            Real.log_pow]
          exact Real.exp_le_exp.mpr h1
        dsimp only [n]
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right h2 hb_pos.le).trans_eq (by ring)
      have hN_le_C₀ : (adicCubeCoveringNumber b n A : ℝ) ≤
          (Real.sqrt (d : ℝ) * (b : ℝ)) ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := calc
        (adicCubeCoveringNumber b n A : ℝ) ≤ (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) :=
          natCast_le_rpow_of_ofReal_log_div_mul_lt hb hn1
            (hN₁ n ((le_max_left N₁ 1).trans hN₀_le_n))
        _ = ((b : ℝ) ^ n) ^ (s : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, mul_comm]
        _ ≤ ((Real.sqrt (d : ℝ) * (b : ℝ)) * (ε : ℝ)⁻¹) ^ (s : ℝ) :=
          Real.rpow_le_rpow hbn_pos.le hbn_le s.coe_nonneg
        _ = (Real.sqrt (d : ℝ) * (b : ℝ)) ^ (s : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) :=
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hε_pos.le)
      have hcov_le : coveringNumber ε A ≤ adicCubeCoveringNumber b n A :=
        (coveringNumber_anti (Real.toNNReal_le_iff_le_coe.mpr hsqrt_div_le)).trans
          (coveringNumber_le_adicCubeCoveringNumber hb1 hA)
      have hN_enn : (adicCubeCoveringNumber b n A : ℝ≥0∞) ≤ ↑(C₀ * ε⁻¹ ^ (s : ℝ)) := by
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)]
        exact hN_le_C₀
      exact (by simpa using ENat.toENNReal_mono hcov_le : (coveringNumber ε A : ℝ≥0∞) ≤ _).trans
        hN_enn
    let ε₀ : ℝ≥0 := Real.toNNReal (Real.sqrt (d : ℝ) / (b : ℝ) ^ N₀)
    have hε₀_pos : 0 < ε₀ := Real.toNNReal_pos.mpr (div_pos hsqrt_pos (pow_pos hb_pos N₀))
    have hε₀_le : (ε₀ : ℝ) ≤ Real.sqrt (d : ℝ) / (b : ℝ) ^ N₀ :=
      (Real.coe_toNNReal _ (by positivity)).le
    let C : ℝ≥0 := max C₀ (C₀ * ε₀⁻¹ ^ (s : ℝ))
    refine (upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hA, fun ε hε0 hε1 ↦ ?_⟩).trans_lt hsu
    rcases le_or_gt (ε : ℝ) (Real.sqrt (d : ℝ) / (b : ℝ) ^ N₀) with hle | hgt
    · exact (hsmall hε0 hle).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
    · have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
        simpa only [NNReal.one_rpow] using
          NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
      have hC_le : C₀ * ε₀⁻¹ ^ (s : ℝ) ≤ C * ε⁻¹ ^ (s : ℝ) :=
        (le_max_right _ _).trans
          ((mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left hone_le zero_le))
      exact (ENat.toENNReal_mono
          (coveringNumber_anti (Real.toNNReal_le_iff_le_coe.mpr hgt.le))).trans
        ((hsmall hε₀_pos hε₀_le).trans (ENNReal.coe_le_coe.mpr hC_le))
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun u hu ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hu with ⟨t, hst, htu⟩
    have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
    let K : ℝ := (3 ^ d : ℕ) * (C : ℝ)
    let M : ℕ := max 1
      (Nat.ceil ((max (Real.log K) 0 + 1) / (((t : ℝ) - (s : ℝ)) * Real.log (b : ℝ))) + 1)
    have hev : ∀ᶠ n : ℕ in atTop, g n ≤ ENNReal.ofReal (t : ℝ) := by
      filter_upwards [eventually_ge_atTop M] with n hnM
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hnM
      have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
      let ε : ℝ≥0 := Real.toNNReal (1 / (b : ℝ) ^ n)
      have hε_eq : (ε : ℝ) = 1 / (b : ℝ) ^ n := Real.coe_toNNReal _ (by positivity)
      have hε_le_one : ε ≤ 1 := by
        rw [← NNReal.coe_le_coe, hε_eq, NNReal.coe_one]
        exact (div_le_one hbn_pos).mpr (one_le_pow₀ hb_gt1.le)
      have hN_real : (adicCubeCoveringNumber b n A : ℝ) ≤ K * (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by
        have hstep := ENat.toENNReal_mono
          (adicCubeCoveringNumber_le_three_pow_mul_coveringNumber hb1 A hε_eq.le)
        rw [ENat.toENNReal_coe, ENat.toENNReal_mul, ENat.toENNReal_coe] at hstep
        have h1 : (adicCubeCoveringNumber b n A : ℝ≥0∞) ≤
            ↑(((3 ^ d : ℕ) : ℝ≥0) * (C * ε⁻¹ ^ (s : ℝ))) := by
          simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
            hstep.trans (mul_le_mul_of_nonneg_left
              (hC.2 (Real.toNNReal_pos.mpr (one_div_pos.mpr hbn_pos)) hε_le_one) zero_le)
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h1
        push_cast at h1
        rw [hε_eq, one_div, inv_inv] at h1
        have hpow_eq : ((b : ℝ) ^ n) ^ (s : ℝ) = (b : ℝ) ^ ((s : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_mul hb_pos.le, mul_comm]
        rw [hpow_eq] at h1
        simpa [K, mul_assoc] using h1
      have hn_large :
          (max (Real.log K) 0 + 1) / (((t : ℝ) - (s : ℝ)) * Real.log (b : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 1 _)).trans hnM)
      exact ofReal_log_div_mul_le_of_le_mul_rpow hb hn1 hst_real t.coe_nonneg hN_real hn_large
    exact (by simpa only [ENNReal.ofReal_coe_nnreal] using
      limsup_le_of_le (by isBoundedDefault) hev :
      limsup g atTop ≤ (t : ℝ≥0∞)).trans_lt htu

/-- Power-law lower bound criterion for `Metric.lowerBoxDim` via $b$-adic cube covering numbers:
if $d \ge 1$, $b \ge 2$, $c > 0$, $s \in \mathbb{R}$, and eventually $c \cdot b^{sn} \le
N_n^{b,d}(A)$, then $\mathrm{ENNReal.ofReal}(s) \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem le_lowerBoxDim_of_eventually_adicCubeCoveringNumber_ge {d b : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} {c s : ℝ} (hc : 0 < c)
    (hN : ∀ᶠ n : ℕ in atTop, c * (b : ℝ) ^ (s * (n : ℝ)) ≤ (adicCubeCoveringNumber b n A : ℝ)) :
    ENNReal.ofReal s ≤ lowerBoxDim A := by
  by_cases hA : Bornology.IsBounded A
  · rw [lowerBoxDim_eq_liminf_adicCube hd hb hA]
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
    have htend_real : Tendsto (fun n : ℕ ↦ s + Real.log c / ((n : ℝ) * Real.log (b : ℝ)))
        atTop (𝓝 s) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlogb_pos))
    rw [← ((ENNReal.continuous_ofReal.tendsto s).comp htend_real).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
    have hden_pos : 0 < (n : ℝ) * Real.log (b : ℝ) := mul_pos (by exact_mod_cast hn1) hlogb_pos
    have hlog_le := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hb_pos _)) hn
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hb_pos _).ne', Real.log_rpow hb_pos] at hlog_le
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hden_pos).mpr ?_)
    have hcancel : (s + Real.log c / ((n : ℝ) * Real.log (b : ℝ))) * ((n : ℝ) * Real.log (b : ℝ)) =
        Real.log c + s * (n : ℝ) * Real.log (b : ℝ) := by field_simp [hden_pos.ne']; ring
    linarith
  · rw [lowerBoxDim_eq_top_of_not_isBounded hA]; exact le_top

/-- Power-law upper bound criterion for `Metric.upperBoxDim` via $b$-adic cube covering numbers:
if $d \ge 1$, $b \ge 2$, $A$ is bounded, $s \ge 0$, and eventually
$N_n^{b,d}(A) \le C \cdot b^{sn}$, then $\overline{\dim}_{\mathrm{B}}(A) \le s$. -/
theorem upperBoxDim_le_of_eventually_adicCubeCoveringNumber_le {d b : ℕ} (hd : 1 ≤ d) (hb : 2 ≤ b)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    {C s : ℝ} (hs : 0 ≤ s)
    (hN : ∀ᶠ n : ℕ in atTop, (adicCubeCoveringNumber b n A : ℝ) ≤ C * (b : ℝ) ^ (s * (n : ℝ))) :
    upperBoxDim A ≤ ENNReal.ofReal s := by
  rw [upperBoxDim_eq_limsup_adicCube hd hb hA]
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have htend_real : Tendsto (fun n : ℕ ↦ s + Real.log C' / ((n : ℝ) * Real.log (b : ℝ)))
      atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlogb_pos))
  rw [← ((ENNReal.continuous_ofReal.tendsto s).comp htend_real).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
  have hden_pos : 0 < (n : ℝ) * Real.log (b : ℝ) := mul_pos (by exact_mod_cast hn1) hlogb_pos
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos (adicCubeCoveringNumber b n A) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
    exact add_nonneg hs (div_nonneg (Real.log_nonneg hC'1) hden_pos.le)
  · have hN_le' : (adicCubeCoveringNumber b n A : ℝ) ≤ C' * (b : ℝ) ^ (s * (n : ℝ)) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hb_pos.le _))
    have hlog_le : Real.log (adicCubeCoveringNumber b n A : ℝ) ≤
        Real.log C' + s * (n : ℝ) * Real.log (b : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr hpos) hN_le').trans_eq
        (by rw [Real.log_mul (zero_lt_one.trans_le hC'1).ne' (Real.rpow_pos_of_pos hb_pos _).ne',
          Real.log_rpow hb_pos])
    rw [div_le_iff₀ hden_pos]
    have hcancel : (s + Real.log C' / ((n : ℝ) * Real.log (b : ℝ))) * ((n : ℝ) * Real.log (b : ℝ)) =
        Real.log C' + s * (n : ℝ) * Real.log (b : ℝ) := by field_simp [hden_pos.ne']; ring
    linarith

end BoxDimensionEquivalence

/-! ### Graphs over `[0, 1)`, Slice-Sum Decomposition, and Hölder Upper Bound -/

section UnitIntervalGraphs

/-- The graph of a map $f : \mathbb{R} \to \mathbb{R}^d$ over the half-open unit interval
$[0, 1)$, embedded in $\mathbb{R}^{d+1}$ via $s \mapsto (s, f(s))$. -/
noncomputable def graphOnUnitInterval {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  (fun s ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons s (f s))) '' Ico (0 : ℝ) 1

/-- Definitional unfolding of `Metric.graphOnUnitInterval`. -/
theorem graphOnUnitInterval_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    graphOnUnitInterval f =
      (fun s ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons s (f s))) '' Ico (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `Metric.graphOnUnitInterval`. -/
@[simp, grind =]
theorem mem_graphOnUnitInterval_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ graphOnUnitInterval f ↔
      ∃ s ∈ Ico (0 : ℝ) 1,
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons s (f s)) = p :=
  Iff.rfl

/-- The coordinate embedding $\mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^{d+1}$ given by
$(s, y) \mapsto \mathrm{Fin.cons}\,s\,y$ is $(1, \sqrt{2})$-bi-Lipschitz with respect to the
product $\ell^\infty$ metric on $\mathbb{R} \times \mathbb{R}^d$. -/
private lemma biLipschitzWith_cons_prod {d : ℕ} :
    BiLipschitzWith 1 (Real.toNNReal (Real.sqrt 2))
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons q.1 q.2)) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons q.1 q.2)
  have hdist_sq : ∀ p q : ℝ × EuclideanSpace ℝ (Fin d),
      dist (φ p) (φ q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_succ, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  refine biLipschitzWith_iff_dist.mpr fun p q ↦ ?_
  have hsq := hdist_sq p q
  constructor
  · rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp (by nlinarith [sq_nonneg (dist p.2 q.2)]))
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mp (by nlinarith [sq_nonneg (dist p.1 q.1)]))
  · rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]
    have h1 : dist p.1 q.1 ^ 2 ≤ dist p q ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (le_max_left _ _)
    have h2 : dist p.2 q.2 ^ 2 ≤ dist p q ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (le_max_right _ _)
    have hsq_le : dist (φ p) (φ q) ^ 2 ≤ (Real.sqrt 2 * dist p q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
    exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)).mp hsq_le

/-- If $f([0, 1))$ is bounded in $\mathbb{R}^d$, then `Metric.graphOnUnitInterval f` is bounded in
$\mathbb{R}^{d+1}$. -/
theorem isBounded_graphOnUnitInterval {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Bornology.IsBounded (f '' Ico (0 : ℝ) 1)) :
    Bornology.IsBounded (graphOnUnitInterval f) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons q.1 q.2)
  have hsub : graphOnUnitInterval f ⊆ φ '' (Ico (0 : ℝ) 1 ×ˢ (f '' Ico (0 : ℝ) 1)) := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨(s, f s), ⟨hs, mem_image_of_mem f hs⟩, rfl⟩
  exact (biLipschitzWith_cons_prod.2.isBounded_image
    ((isBounded_Ico (0 : ℝ) 1).prod hf)).subset hsub

/-- Exact slice-sum decomposition of $b$-adic cube covering numbers for graphs over $[0, 1)$:
$N_n^{b, d+1}(\Gamma_{[0, 1)}(f)) = \sum_{k=0}^{b^n - 1} N_n^{b, d}(f([k b^{-n}, (k+1) b^{-n})))$
when $b \ge 1$ and $f([0, 1))$ is bounded. -/
theorem adicCubeCoveringNumber_graphOnUnitInterval {d b n : ℕ} (hb : 1 ≤ b)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Bornology.IsBounded (f '' Ico (0 : ℝ) 1)) :
    adicCubeCoveringNumber b n (graphOnUnitInterval f) =
      ∑ k ∈ Finset.range (b ^ n),
        adicCubeCoveringNumber b n
          (f '' Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  let consInt : ℕ → (Fin d → ℤ) → (Fin (d + 1) → ℤ) :=
    fun k m ↦ Fin.cons (α := fun _ ↦ ℤ) (k : ℤ) m
  let sliceSet : ℕ → Set (Fin (d + 1) → ℤ) := fun k ↦
    consInt k ''
      adicCubeCoverSet b n (f '' Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n))
  have hcons_inj : ∀ k : ℕ, Function.Injective (consInt k) := fun k m₁ m₂ heq ↦ by
    ext i; simpa only [consInt, Fin.cons_succ] using congrFun heq i.succ
  have hslice_fin : ∀ k ∈ Finset.range (b ^ n), (sliceSet k).Finite := fun k hk ↦ by
    have hk_le : (k : ℝ) + 1 ≤ (b : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hsub : Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) ⊆ Ico (0 : ℝ) 1 :=
      fun s hs ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hb_pos.le) hs.1,
        hs.2.trans_le ((div_le_one hb_pos).mpr hk_le)⟩
    exact (adicCubeCoverSet_finite n hb (hf.subset (image_mono hsub))).image _
  have hcover_eq :
      adicCubeCoverSet b n (graphOnUnitInterval f) =
        ⋃ k ∈ Finset.range (b ^ n), sliceSet k := by
    ext j
    simp only [mem_adicCubeCoverSet_iff, mem_iUnion, exists_prop, Finset.mem_range, sliceSet,
      mem_image]
    constructor
    · rintro ⟨p, hjp, s, hs, rfl⟩
      have h0 : (j 0 : ℝ) / (b : ℝ) ^ n ≤ s ∧ s < ((j 0 : ℝ) + 1) / (b : ℝ) ^ n := hjp 0
      have hj0_nonneg : 0 ≤ j 0 := by
        have h1 : (0 : ℝ) < (j 0 : ℝ) + 1 :=
          (div_pos_iff_of_pos_right hb_pos).mp (hs.1.trans_lt h0.2)
        have h2 : (-1 : ℤ) < j 0 := by
          exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) < j 0)
        omega
      have hj0_lt : j 0 < (b ^ n : ℕ) := by
        have h1 : (j 0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by
          simpa using (div_lt_one hb_pos).mp (h0.1.trans_lt hs.2)
        exact_mod_cast h1
      refine ⟨(j 0).toNat, by omega, fun i ↦ j i.succ, ⟨f s, fun i ↦ hjp i.succ, s, ?_, rfl⟩, ?_⟩
      · have hk_eq : ((j 0).toNat : ℝ) = (j 0 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hj0_nonneg
        rwa [hk_eq]
      · ext i
        refine Fin.cases ?_ (fun i' ↦ by simp [consInt]) i
        simp [consInt, Int.toNat_of_nonneg hj0_nonneg]
    · rintro ⟨k, hk_lt, m, ⟨y, hym, s, hs, rfl⟩, rfl⟩
      have hk_le : (k : ℝ) + 1 ≤ (b : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk_lt
      have hs01 : s ∈ Ico (0 : ℝ) 1 :=
        ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hb_pos.le) hs.1,
          hs.2.trans_le ((div_le_one hb_pos).mpr hk_le)⟩
      refine ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons s (f s)), ?_, s, hs01, rfl⟩
      intro i
      refine Fin.cases ?_ (fun i' ↦ hym i') i
      change ((k : ℤ) : ℝ) / (b : ℝ) ^ n ≤ s ∧ s < (((k : ℤ) : ℝ) + 1) / (b : ℝ) ^ n
      simpa only [Int.cast_natCast] using Set.mem_Ico.mp hs
  have hdisj : (Finset.range (b ^ n) : Set ℕ).PairwiseDisjoint sliceSet := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro j ⟨m₁, _, rfl⟩ ⟨m₂, _, heq⟩
    have h0 := congrFun heq 0
    simp only [consInt, Fin.cons_zero, Nat.cast_inj] at h0
    exact hne h0.symm
  let F : ℕ → Finset (Fin (d + 1) → ℤ) := fun k ↦
    if hk : k ∈ Finset.range (b ^ n) then (hslice_fin k hk).toFinset else ∅
  have hF_mem : ∀ k ∈ Finset.range (b ^ n), ∀ j, j ∈ F k ↔ j ∈ sliceSet k := fun k hk j ↦ by
    simp only [F, hk, dite_true, Set.Finite.mem_toFinset]
  have hU_eq : ((Finset.range (b ^ n)).biUnion F : Set (Fin (d + 1) → ℤ)) =
      ⋃ k ∈ Finset.range (b ^ n), sliceSet k := by
    ext j
    simp only [Finset.coe_biUnion, Finset.mem_coe, mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hk, hj⟩ ↦ ⟨k, hk, (hF_mem k hk j).mp hj⟩,
      fun ⟨k, hk, hj⟩ ↦ ⟨k, hk, (hF_mem k hk j).mpr hj⟩⟩
  have hF_disj : (Finset.range (b ^ n) : Set ℕ).PairwiseDisjoint F := fun k₁ hk₁ k₂ hk₂ hne ↦
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      Set.disjoint_left.mp (hdisj hk₁ hk₂ hne) ((hF_mem k₁ hk₁ j).mp hj₁)
        ((hF_mem k₂ hk₂ j).mp hj₂)
  rw [adicCubeCoveringNumber_def, hcover_eq, ← hU_eq, Set.ncard_coe_finset,
    Finset.card_biUnion hF_disj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show F k = (hslice_fin k hk).toFinset from by simp only [F, hk, dite_true],
    ← Set.ncard_eq_toFinset_card _ (hslice_fin k hk), adicCubeCoveringNumber_def,
    Set.ncard_image_of_injective _ (hcons_inj k)]

/-- Translating a graph in $\mathbb{R}^{d+1}$ by $(0, c)$ produces the graph of $s \mapsto
f(s) + c$. -/
private lemma image_add_graphOnUnitInterval {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
        p + (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons 0 c)) ''
      graphOnUnitInterval f =
      graphOnUnitInterval (fun s ↦ f s + c) := by
  ext q
  simp only [mem_image, mem_graphOnUnitInterval_iff]
  constructor
  · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons s (f s)), ⟨s, hs, rfl⟩, ?_⟩
    ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp

/-- Adding a constant vector $c \in \mathbb{R}^d$ preserves the lower box-counting dimension of
`Metric.graphOnUnitInterval f`. -/
theorem lowerBoxDim_graphOnUnitInterval_add_const {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    lowerBoxDim (graphOnUnitInterval (fun s ↦ f s + c)) = lowerBoxDim (graphOnUnitInterval f) := by
  rw [← image_add_graphOnUnitInterval f c]
  exact ((isometry_add_right _).biLipschitzOnWith (s := graphOnUnitInterval f)).lowerBoxDim_image

/-- Adding a constant vector $c \in \mathbb{R}^d$ preserves the upper box-counting dimension of
`Metric.graphOnUnitInterval f`. -/
theorem upperBoxDim_graphOnUnitInterval_add_const {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    upperBoxDim (graphOnUnitInterval (fun s ↦ f s + c)) = upperBoxDim (graphOnUnitInterval f) := by
  rw [← image_add_graphOnUnitInterval f c]
  exact ((isometry_add_right _).biLipschitzOnWith (s := graphOnUnitInterval f)).upperBoxDim_image

/-- Bi-Lipschitz equivalence between the product graph in $\mathbb{R} \times \mathbb{R}^d$ and
`Metric.graphOnUnitInterval f` in $\mathbb{R}^{d+1}$ preserves lower box-counting dimension. -/
theorem lowerBoxDim_prod_graph_eq_graphOnUnitInterval {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    lowerBoxDim ((fun s ↦ (s, f s)) '' Ico (0 : ℝ) 1 : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
      lowerBoxDim (graphOnUnitInterval f) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons q.1 q.2)
  let G : Set (ℝ × EuclideanSpace ℝ (Fin d)) := (fun s ↦ (s, f s)) '' Ico (0 : ℝ) 1
  have himg : φ '' G = graphOnUnitInterval f := by
    ext p; simp only [φ, G, mem_image, mem_graphOnUnitInterval_iff]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨(s, f s), ⟨s, hs, rfl⟩, rfl⟩
  rw [← himg]
  exact (biLipschitzWith_cons_prod.biLipschitzOnWith (s := G)).lowerBoxDim_image.symm

/-- Bi-Lipschitz equivalence between the product graph in $\mathbb{R} \times \mathbb{R}^d$ and
`Metric.graphOnUnitInterval f` in $\mathbb{R}^{d+1}$ preserves upper box-counting dimension. -/
theorem upperBoxDim_prod_graph_eq_graphOnUnitInterval {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    upperBoxDim ((fun s ↦ (s, f s)) '' Ico (0 : ℝ) 1 : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
      upperBoxDim (graphOnUnitInterval f) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.cons q.1 q.2)
  let G : Set (ℝ × EuclideanSpace ℝ (Fin d)) := (fun s ↦ (s, f s)) '' Ico (0 : ℝ) 1
  have himg : φ '' G = graphOnUnitInterval f := by
    ext p; simp only [φ, G, mem_image, mem_graphOnUnitInterval_iff]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨(s, f s), ⟨s, hs, rfl⟩, rfl⟩
  rw [← himg]
  exact (biLipschitzWith_cons_prod.biLipschitzOnWith (s := G)).upperBoxDim_image.symm

/-- A closed ball of radius $R$ in $\mathbb{R}^d$ meets at most
$(2 \lceil R b^n \rceil + 5)^d$ $b$-adic cubes of generation $n$ when $b \ge 1$. -/
private lemma adicCubeCoveringNumber_closedBall_le {d b n : ℕ} (hb : 1 ≤ b)
    (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    adicCubeCoveringNumber b n (closedBall y R) ≤ (2 * ⌈R * (b : ℝ) ^ n⌉₊ + 5) ^ d := by
  let k₀ : Fin d → ℤ := fun i ↦ ⌊y i * (b : ℝ) ^ n⌋
  let M : ℕ := ⌈R * (b : ℝ) ^ n⌉₊ + 2
  let F : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (k₀ i - (M : ℤ)) (k₀ i + (M : ℤ))
  have hsub : adicCubeCoverSet b n (closedBall y R) ⊆ (F : Set (Fin d → ℤ)) := by
    intro k ⟨x, hxk, hxball⟩
    simp only [Finset.mem_coe, F, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hlt := int_sub_floor_lt_of_mem_adicCube_inter_closedBall hb hxk hxball i
    have hM_ge : R * (b : ℝ) ^ n + 2 ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil (R * (b : ℝ) ^ n)]
    have habs := abs_lt.mp (hlt.trans_le hM_ge)
    have h1 : k₀ i - (M : ℤ) < k i := by
      exact_mod_cast (by push_cast; linarith : ((k₀ i - (M : ℤ) : ℤ) : ℝ) < (k i : ℝ))
    have h2 : k i < k₀ i + (M : ℤ) := by
      exact_mod_cast (by push_cast; linarith : (k i : ℝ) < ((k₀ i + (M : ℤ) : ℤ) : ℝ))
    exact ⟨h1.le, h2.le⟩
  have hIcc_card : ∀ i : Fin d,
      (Finset.Icc (k₀ i - (M : ℤ)) (k₀ i + (M : ℤ))).card = 2 * ⌈R * (b : ℝ) ^ n⌉₊ + 5 := fun i ↦ by
    rw [Int.card_Icc]; dsimp only [M]; omega
  have hF_card : F.card = (2 * ⌈R * (b : ℝ) ^ n⌉₊ + 5) ^ d := by
    rw [Fintype.card_piFinset]; simp [hIcc_card]
  rw [adicCubeCoveringNumber_def, ← hF_card, ← Set.ncard_coe_finset F]
  exact Set.ncard_le_ncard hsub F.finite_toSet

/-- Upper box-counting dimension bound for $\alpha$-Hölder graphs over $[0, 1)$: if
$\alpha \le 1$ and $f : \mathbb{R} \to \mathbb{R}^d$ is $(C, \alpha)$-Hölder on $[0, 1)$,
then $\overline{\dim}_{\mathrm{B}}(\Gamma_{[0, 1)}(f)) \le d + 1 - d\alpha$. -/
theorem upperBoxDim_graphOnUnitInterval_le_of_holderOnWith {d : ℕ}
    {C α : ℝ≥0} (hα1 : α ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : HolderOnWith C α f (Ico (0 : ℝ) 1)) :
    upperBoxDim (graphOnUnitInterval f) ≤ ENNReal.ofReal ((d + 1 : ℝ) - (d : ℝ) * (α : ℝ)) := by
  have hf_bdd : Bornology.IsBounded (f '' Ico (0 : ℝ) 1) := by
    refine (Metric.isBounded_iff_subset_closedBall (f 0)).mpr ⟨(C : ℝ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hdist_le : dist s 0 ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.le
    have hpow : dist s 0 ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow dist_nonneg hdist_le α.coe_nonneg
    exact (hf.dist_le hs ⟨le_rfl, zero_lt_one⟩).trans
      ((mul_le_mul_of_nonneg_left hpow C.coe_nonneg).trans_eq (mul_one _))
  have hG_bdd : Bornology.IsBounded (graphOnUnitInterval f) := isBounded_graphOnUnitInterval hf_bdd
  have hα_le_one : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hs_nonneg : 0 ≤ (d + 1 : ℝ) - (d : ℝ) * (α : ℝ) := by
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
  let K : ℝ := (2 * (C : ℝ) + 7) ^ d
  refine upperBoxDim_le_of_eventually_adicCubeCoveringNumber_le (b := 2) (Nat.succ_pos d) le_rfl
    hG_bdd (C := K) hs_nonneg (Eventually.of_forall fun n ↦ ?_)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
  rw [adicCubeCoveringNumber_graphOnUnitInterval (by omega) hf_bdd]
  have hslice_bound : ∀ k ∈ Finset.range (2 ^ n),
      (adicCubeCoveringNumber 2 n
        (f '' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)) : ℝ) ≤
        K * (2 : ℝ) ^ (((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ)) := fun k hk ↦ by
    have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let s₀ : ℝ := (k : ℝ) / (2 : ℝ) ^ n
    have hs₀_mem : s₀ ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) h2n_pos.le, (div_lt_one h2n_pos).mpr (by linarith)⟩
    let R : ℝ := (C : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ (α : ℝ)
    have hsub_ball :
        f '' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) ⊆ closedBall (f s₀) R := by
      rintro _ ⟨s, hs, rfl⟩
      have hs_mem : s ∈ Ico (0 : ℝ) 1 :=
        ⟨le_trans (div_nonneg (Nat.cast_nonneg k) h2n_pos.le) hs.1,
          hs.2.trans_le ((div_le_one h2n_pos).mpr hk_le)⟩
      have hdist_s : dist s s₀ ≤ ((2 : ℝ) ^ n)⁻¹ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have hdiff : ((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
          rw [← sub_div, add_sub_cancel_left, one_div]
        linarith [hs.2]
      exact (hf.dist_le hs_mem hs₀_mem).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hdist_s α.coe_nonneg) C.coe_nonneg)
    have hnat_le :
        (adicCubeCoveringNumber 2 n
          (f '' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)) : ℝ) ≤
          ((2 * ⌈R * (2 : ℝ) ^ n⌉₊ + 5 : ℕ) : ℝ) ^ d := by
      exact_mod_cast (adicCubeCoveringNumber_mono (d := d) (b := 2) (n := n) (by omega)
        isBounded_closedBall hsub_ball).trans
        (adicCubeCoveringNumber_closedBall_le (b := 2) (n := n) (by omega) (f s₀) R)
    have hR2n : R * (2 : ℝ) ^ n = (C : ℝ) * (2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ)) := by
      dsimp only [R]
      rw [mul_assoc, Real.inv_rpow h2n_pos.le, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      congr 2; ring
    have h2pow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ)) :=
      Real.one_le_rpow one_le_two (mul_nonneg (sub_nonneg.mpr hα_le_one) (Nat.cast_nonneg n))
    have hbase_le :
        ((2 * ⌈R * (2 : ℝ) ^ n⌉₊ + 5 : ℕ) : ℝ) ≤
          (2 * (C : ℝ) + 7) * (2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ)) := by
      have hceil_lt : (⌈R * (2 : ℝ) ^ n⌉₊ : ℝ) < R * (2 : ℝ) ^ n + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by positivity) h2n_pos.le)
      push_cast
      nlinarith [hR2n, hceil_lt, h2pow_ge_one]
    calc
      (adicCubeCoveringNumber 2 n
          (f '' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)) : ℝ)
        ≤ ((2 * ⌈R * (2 : ℝ) ^ n⌉₊ + 5 : ℕ) : ℝ) ^ d := hnat_le
      _ ≤ ((2 * (C : ℝ) + 7) * (2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase_le d
      _ = K * ((2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ))) ^ d := by rw [mul_pow]
      _ = K * (2 : ℝ) ^ (((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 - (α : ℝ)) * (n : ℝ))) d,
          ← Real.rpow_mul zero_le_two]
        congr 2; ring
  push_cast
  calc
    ∑ k ∈ Finset.range (2 ^ n),
        (adicCubeCoveringNumber 2 n
          (f '' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)) : ℝ)
      ≤ ∑ _k ∈ Finset.range (2 ^ n), K * (2 : ℝ) ^ (((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ)) :=
        Finset.sum_le_sum hslice_bound
    _ = K * (2 : ℝ) ^ (((d + 1 : ℝ) - (d : ℝ) * (α : ℝ)) * (n : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) n]
      calc
        (2 : ℝ) ^ (n : ℝ) * (K * (2 : ℝ) ^ (((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ)))
          = K * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ))) := by ring
        _ = K * (2 : ℝ) ^ ((n : ℝ) + ((d : ℝ) * (1 - (α : ℝ))) * (n : ℝ)) := by
          rw [← Real.rpow_add two_pos]
        _ = K * (2 : ℝ) ^ (((d + 1 : ℝ) - (d : ℝ) * (α : ℝ)) * (n : ℝ)) := by congr 2; ring

end UnitIntervalGraphs

/-! ### Exact Evaluations and Non-Vacuity Witnesses -/

section ExactEvaluations

/-- The $b$-adic cube covering number of the graph of a constant map $s \mapsto c$ over $[0, 1)$
equals $b^n$ for all $b \ge 1$ and $n \in \mathbb{N}$. -/
theorem adicCubeCoveringNumber_graphOnUnitInterval_const {d b n : ℕ} (hb : 1 ≤ b)
    (c : EuclideanSpace ℝ (Fin d)) :
    adicCubeCoveringNumber b n (graphOnUnitInterval (fun _ : ℝ ↦ c)) = b ^ n := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by exact_mod_cast hb) n
  have hf_bdd : Bornology.IsBounded ((fun _ : ℝ ↦ c) '' Ico (0 : ℝ) 1) :=
    (Set.finite_singleton c).isBounded.subset (fun _ ⟨_, _, hy⟩ ↦ hy ▸ mem_singleton c)
  rw [adicCubeCoveringNumber_graphOnUnitInterval hb hf_bdd]
  have hterm : ∀ k ∈ Finset.range (b ^ n),
      adicCubeCoveringNumber b n
        ((fun _ : ℝ ↦ c) '' Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) = 1 := by
    intro k _
    have hne : (Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)).Nonempty :=
      ⟨(k : ℝ) / (b : ℝ) ^ n, le_rfl, div_lt_div_of_pos_right (lt_add_one (k : ℝ)) hb_pos⟩
    rw [hne.image_const c, adicCubeCoveringNumber_def]
    let k₀ : Fin d → ℤ := fun i ↦ ⌊c i * (b : ℝ) ^ n⌋
    have hset : adicCubeCoverSet b n ({c} : Set (EuclideanSpace ℝ (Fin d))) = {k₀} := by
      ext m
      simp only [mem_adicCubeCoverSet_iff, mem_singleton_iff]
      constructor
      · rintro ⟨x, hxm, rfl⟩
        ext i
        exact (Int.floor_eq_iff.mpr
          ⟨(div_le_iff₀ hb_pos).mp (hxm i).1, (lt_div_iff₀ hb_pos).mp (hxm i).2⟩).symm
      · rintro rfl
        exact ⟨c, fun i ↦ ⟨(div_le_iff₀ hb_pos).mpr (Int.floor_le _),
          (lt_div_iff₀ hb_pos).mpr (Int.lt_floor_add_one _)⟩, rfl⟩
    rw [hset, Set.ncard_singleton]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The upper box-counting dimension of the graph of any constant map $s \mapsto c$ over $[0, 1)$
equals $1$. -/
theorem upperBoxDim_graphOnUnitInterval_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    upperBoxDim (graphOnUnitInterval (fun _ : ℝ ↦ c)) = 1 := by
  have hG_bdd : Bornology.IsBounded (graphOnUnitInterval (fun _ : ℝ ↦ c)) :=
    isBounded_graphOnUnitInterval
      ((Set.finite_singleton c).isBounded.subset (fun _ ⟨_, _, hy⟩ ↦ hy ▸ mem_singleton c))
  have hge : 1 ≤ lowerBoxDim (graphOnUnitInterval (fun _ : ℝ ↦ c)) := by
    simpa only [ENNReal.ofReal_one] using
      le_lowerBoxDim_of_eventually_adicCubeCoveringNumber_ge (d := d + 1) (b := 2)
        (Nat.succ_pos d) le_rfl (c := 1) (s := 1) zero_lt_one
        (Eventually.of_forall fun n ↦ by
          rw [adicCubeCoveringNumber_graphOnUnitInterval_const (by omega) c, one_mul, one_mul,
            Real.rpow_natCast]; push_cast; exact le_rfl)
  have hle : upperBoxDim (graphOnUnitInterval (fun _ : ℝ ↦ c)) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      upperBoxDim_le_of_eventually_adicCubeCoveringNumber_le (d := d + 1) (b := 2)
        (Nat.succ_pos d) le_rfl hG_bdd (C := 1) (s := 1) zero_le_one
        (Eventually.of_forall fun n ↦ by
          rw [adicCubeCoveringNumber_graphOnUnitInterval_const (by omega) c, one_mul, one_mul,
            Real.rpow_natCast]; push_cast; exact le_rfl)
  exact le_antisymm hle (hge.trans (lowerBoxDim_le_upperBoxDim _))

/-- The lower box-counting dimension of the graph of any constant map $s \mapsto c$ over $[0, 1)$
equals $1$. -/
theorem lowerBoxDim_graphOnUnitInterval_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    lowerBoxDim (graphOnUnitInterval (fun _ : ℝ ↦ c)) = 1 := by
  have hge : 1 ≤ lowerBoxDim (graphOnUnitInterval (fun _ : ℝ ↦ c)) := by
    simpa only [ENNReal.ofReal_one] using
      le_lowerBoxDim_of_eventually_adicCubeCoveringNumber_ge (d := d + 1) (b := 2)
        (Nat.succ_pos d) le_rfl (c := 1) (s := 1) zero_lt_one
        (Eventually.of_forall fun n ↦ by
          rw [adicCubeCoveringNumber_graphOnUnitInterval_const (by omega) c, one_mul, one_mul,
            Real.rpow_natCast]; push_cast; exact le_rfl)
  exact le_antisymm
    ((lowerBoxDim_le_upperBoxDim _).trans_eq (upperBoxDim_graphOnUnitInterval_const c)) hge

end ExactEvaluations

end Metric

end
