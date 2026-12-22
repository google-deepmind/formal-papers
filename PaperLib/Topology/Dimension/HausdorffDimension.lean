/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Szpilrajn's Hausdorff Dimension Inequality and Infinite-Dimensional Cubes

This module establishes Eilenberg's Lipschitz fiber zero-measure lemma and Szpilrajn's theorem
bounding large inductive dimension and Lebesgue covering dimension by Hausdorff dimension on
arbitrary metric spaces, assembles the five-invariant metric comparison chain
$(\dim X)_+ \le (\mathrm{Ind}\,X)_+ \le \dim_{\mathrm{H}}(X) \le \underline{\dim}_{\mathrm{B}}(X)
\le \overline{\dim}_{\mathrm{B}}(X)$, proves that infinite cubes $[0, 1]^\iota$ (in particular the
Hilbert cube $[0, 1]^{\mathbb{N}}$) and infinite tori $\mathbb{T}^\iota$ have infinite covering
dimension, and constructs the rational unit-interval witness $\mathbb{Q} \cap [0, 1]$ exhibiting a
strict gap between topological/Hausdorff dimension ($0$) and lower box-counting dimension ($1$).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Topology.finPiIccHomeomorph`: canonical homeomorphism between
  `Fin k → Set.Icc (0 : ℝ) 1` and `Set.Icc (0 : Fin k → ℝ) 1`.
- `PaperLib.Topology.unitIntervalToAddCircle`, `PaperLib.Topology.piIccToUnitAddTorus`:
  half-period closed embeddings $[0, 1] \to \mathbb{R}/\mathbb{Z}$ and
  $[0, 1]^\iota \to \mathbb{T}^\iota$.
- `PaperLib.Topology.ratUnitInterval`: the rational unit interval
  $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$.

## Main results

- `PaperLib.MeasureTheory.ae_hausdorffMeasure_fiber_eq_zero_of_lipschitzOnWith`,
  `PaperLib.MeasureTheory.ae_restrict_Ioo_hausdorffMeasure_fiber_eq_zero`,
  `PaperLib.MeasureTheory.exists_mem_Ioo_hausdorffMeasure_preimage_eq_zero`: Eilenberg's Lipschitz
  fiber zero-measure lemma.
- `PaperLib.Topology.hasLargeInductiveDimensionLT_of_hausdorffMeasure_univ_eq_zero`,
  `PaperLib.Topology.hasCoveringDimLT_of_hausdorffMeasure_univ_eq_zero`,
  `PaperLib.Topology.hasLargeInductiveDimensionLT_of_dimH_lt`,
  `PaperLib.Topology.hasCoveringDimLT_of_dimH_lt`,
  `PaperLib.Topology.hasLargeInductiveDimensionLE_of_dimH_le_nat`,
  `PaperLib.Topology.hasCoveringDimLE_of_dimH_le_nat`,
  `PaperLib.Topology.largeInductiveDimension_le_of_dimH_le_nat`,
  `PaperLib.Topology.coveringDim_le_of_dimH_le_nat`: Szpilrajn's Hausdorff dimension theorem for
  metric spaces.
- `PaperLib.Topology.toENNReal_unbotD_coveringDim_le_largeInductiveDimension`,
  `PaperLib.Topology.toENNReal_unbotD_largeInductiveDimension_le_dimH_univ`,
  `PaperLib.Topology.toENNReal_unbotD_coveringDim_le_dimH_univ`,
  `PaperLib.Topology.toENNReal_unbotD_coveringDim_le_lowerBoxDim_univ`,
  `PaperLib.Topology.toENNReal_unbotD_coveringDim_le_upperBoxDim_univ`,
  `PaperLib.Topology.dimH_univ_eq_top_of_coveringDim_eq_top`,
  `PaperLib.Topology.lowerBoxDim_univ_eq_top_of_coveringDim_eq_top`,
  `PaperLib.Topology.upperBoxDim_univ_eq_top_of_coveringDim_eq_top`: five-invariant metric
  hierarchy and infinite-dimension divergence.
- `PaperLib.Topology.coveringDim_fin_pi_Icc`, `PaperLib.Topology.coveringDim_pi_Icc_of_infinite`,
  `PaperLib.Topology.coveringDim_hilbertCube`,
  `PaperLib.Topology.not_hasFiniteCoveringDim_hilbertCube`,
  `PaperLib.Topology.coveringDim_unitAddTorus_of_infinite`,
  `PaperLib.Topology.coveringDim_unitAddTorus_nat`,
  `PaperLib.Topology.not_hasFiniteCoveringDim_unitAddTorus_nat`: infinite covering dimension of
  infinite cubes and tori.
- `PaperLib.Topology.coveringDim_ratUnitInterval`, `PaperLib.Topology.dimH_ratUnitInterval`,
  `PaperLib.Topology.lowerBoxDim_ratUnitInterval`, `PaperLib.Topology.upperBoxDim_ratUnitInterval`,
  `PaperLib.Topology.dimH_lt_lowerBoxDim_ratUnitInterval`,
  `PaperLib.Topology.toENNReal_unbotD_coveringDim_lt_lowerBoxDim_univ_ratUnitInterval`,
  `PaperLib.Topology.coveringDim_image_ratCast_Icc`, `PaperLib.Topology.dimH_image_ratCast_Icc`,
  `PaperLib.Topology.lowerBoxDim_image_ratCast_Icc`: strict-gap witness $\mathbb{Q} \cap [0, 1]$.

## References

- E. Szpilrajn, *La dimension et la mesure*, Fund. Math. **28** (1937), 81–89,
  doi:10.4064/fm-28-1-81-89.
- W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series **4**, Princeton
  University Press, Princeton, NJ, 1941, doi:10.1515/9781400875665.
- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics
  **10**, Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  doi:10.1007/978-3-642-62010-2.
* Enhui Shi, Hui Xu, *A dynamical argument for a Ramsey property*, arXiv:2104.02358 (2021)
  (source licensed under CC BY 4.0).

## Tags

Hausdorff dimension, covering dimension, large inductive dimension, Szpilrajn theorem, Eilenberg
lemma, Hilbert cube, box-counting dimension
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Order Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Eilenberg's Lipschitz Fiber Zero-Measure Lemma -/

namespace PaperLib.MeasureTheory

section EilenbergFiberLemma

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Eilenberg's Lipschitz fiber zero-measure lemma**: if $f : X \to \mathbb{R}$ is $K$-Lipschitz
on $S \subseteq X$ and $\mathcal{H}^{s + 1}(S) = 0$ for $s \ge 0$, then for Lebesgue-almost every
$t \in \mathbb{R}$ the fiber $S \cap f^{-1}(\{t\})$ has $s$-dimensional Hausdorff measure zero. -/
theorem ae_hausdorffMeasure_fiber_eq_zero_of_lipschitzOnWith {s : ℝ} {K : ℝ≥0} {S : Set X}
    {f : X → ℝ} (_hs : 0 ≤ s) (hf : LipschitzOnWith K f S) (hS : μH[s + 1] S = 0) :
    ∀ᵐ t : ℝ ∂volume, μH[s] (S ∩ f ⁻¹' {t}) = 0 :=
  hf.ae_hausdorffMeasure_inter_preimage_eq_zero volume
    (by simpa [Module.finrank_self, add_comm] using hS)

/-- Restricted $(0, 1)$-interval form of Eilenberg's Lipschitz fiber zero-measure lemma for natural
exponents: if $f : X \to \mathbb{R}$ is $K$-Lipschitz on $S$ and $\mathcal{H}^{k + 1}(S) = 0$, then
for Lebesgue-almost every $t \in (0, 1)$, $\mathcal{H}^k(S \cap f^{-1}(\{t\})) = 0$. -/
theorem ae_restrict_Ioo_hausdorffMeasure_fiber_eq_zero {k : ℕ} {K : ℝ≥0} {S : Set X}
    {f : X → ℝ} (hf : LipschitzOnWith K f S) (hS : μH[(k + 1 : ℝ)] S = 0) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1), μH[(k : ℝ)] (S ∩ f ⁻¹' {t}) = 0 :=
  ae_restrict_of_ae
    (ae_hausdorffMeasure_fiber_eq_zero_of_lipschitzOnWith (Nat.cast_nonneg k) hf hS)

/-- Countable-piece existence form of Eilenberg's lemma: if $X = \bigcup_{m \in \mathbb{N}} S_m$,
$f : X \to \mathbb{R}$ is $K_m$-Lipschitz on each $S_m$, and $\mathcal{H}^{k + 1}(X) = 0$, then
there exists $t \in (0, 1)$ such that $\mathcal{H}^k(f^{-1}(\{t\})) = 0$. -/
theorem exists_mem_Ioo_hausdorffMeasure_preimage_eq_zero {k : ℕ} {S : ℕ → Set X}
    {K : ℕ → ℝ≥0} {f : X → ℝ} (hcov : (⋃ m, S m) = univ)
    (hf : ∀ m, LipschitzOnWith (K m) f (S m)) (hX : μH[(k + 1 : ℝ)] (univ : Set X) = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, μH[(k : ℝ)] (f ⁻¹' {t}) = 0 := by
  have hae_all : ∀ᵐ t : ℝ ∂volume, ∀ m : ℕ, μH[(k : ℝ)] (S m ∩ f ⁻¹' {t}) = 0 :=
    ae_all_iff.mpr fun m ↦ ae_hausdorffMeasure_fiber_eq_zero_of_lipschitzOnWith
      (Nat.cast_nonneg k) (hf m)
      (le_antisymm ((measure_mono (subset_univ (S m))).trans_eq hX) zero_le)
  have hae : ∀ᵐ t : ℝ ∂volume, μH[(k : ℝ)] (f ⁻¹' {t}) = 0 := hae_all.mono fun t ht ↦ by
    have heq : f ⁻¹' {t} = ⋃ m : ℕ, S m ∩ f ⁻¹' {t} := by
      rw [← iUnion_inter, hcov, univ_inter]
    rw [heq, measure_iUnion_null ht]
  by_contra! hnone
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | ¬ μH[(k : ℝ)] (f ⁻¹' {t}) = 0} := fun t ht ↦ hnone t ht
  have hvol0 : volume (Ioo (0 : ℝ) 1) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hae)) zero_le
  rw [Real.volume_Ioo] at hvol0
  norm_num at hvol0

end EilenbergFiberLemma

end PaperLib.MeasureTheory

namespace PaperLib.Topology

/-! ### Szpilrajn's Theorem and the Five-Invariant Metric Hierarchy -/

section SzpilrajnHierarchy

/-- Lipschitz estimate for the normalized distance ratio $a(y) / (a(y) + b(y))$ on the locus where
$a(y) + b(y) \ge (m + 1)^{-1}$. -/
private lemma lipschitzOnWith_infDist_ratio {Y : Type*} [MetricSpace Y] (A B : Set Y) (m : ℕ) :
    LipschitzOnWith (m + 1 : ℝ≥0)
      (fun y : Y ↦ infDist y A / (infDist y A + infDist y B))
      {y : Y | (1 : ℝ) / ((m : ℝ) + 1) ≤ infDist y A + infDist y B} := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  set ax := infDist x A; set bx := infDist x B
  set ay := infDist y A; set by_ := infDist y B
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := div_pos one_pos hm_pos
  have hsx_pos : 0 < ax + bx := hinv_pos.trans_le hx
  have hsy_pos : 0 < ay + by_ := hinv_pos.trans_le hy
  have hlipA : |ax - ay| ≤ dist x y := by
    simpa [Real.dist_eq] using (lipschitz_infDist_pt A).dist_le_mul x y
  have hlipB : |by_ - bx| ≤ dist x y := by
    rw [abs_sub_comm]; simpa [Real.dist_eq] using (lipschitz_infDist_pt B).dist_le_mul x y
  rw [Real.dist_eq, div_sub_div _ _ hsx_pos.ne' hsy_pos.ne',
    abs_div, abs_of_pos (mul_pos hsx_pos hsy_pos)]
  have hnum_le : |ax * (ay + by_) - (ax + bx) * ay| ≤ dist x y * (ay + by_) := calc
    |ax * (ay + by_) - (ax + bx) * ay|
      = |(ax - ay) * by_ + ay * (by_ - bx)| := by congr 1; ring
    _ ≤ |(ax - ay) * by_| + |ay * (by_ - bx)| := abs_add_le _ _
    _ = |ax - ay| * by_ + ay * |by_ - bx| := by
        rw [abs_mul, abs_mul, abs_of_nonneg infDist_nonneg, abs_of_nonneg infDist_nonneg]
    _ ≤ dist x y * by_ + ay * dist x y :=
        add_le_add (mul_le_mul_of_nonneg_right hlipA infDist_nonneg)
          (mul_le_mul_of_nonneg_left hlipB infDist_nonneg)
    _ = dist x y * (ay + by_) := by ring
  have hcancel : dist x y * (ay + by_) / ((ax + bx) * (ay + by_)) = dist x y / (ax + bx) :=
    mul_div_mul_right (dist x y) (ax + bx) hsy_pos.ne'
  have hrec : 1 / (ax + bx) ≤ (m : ℝ) + 1 := by simpa using one_div_le_one_div_of_le hinv_pos hx
  calc
    |ax * (ay + by_) - (ax + bx) * ay| / ((ax + bx) * (ay + by_))
      ≤ dist x y * (ay + by_) / ((ax + bx) * (ay + by_)) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hsx_pos hsy_pos).le
    _ = dist x y * (1 / (ax + bx)) := by rw [hcancel, div_eq_mul_one_div]
    _ ≤ dist x y * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hrec dist_nonneg
    _ = ↑(m + 1 : ℝ≥0) * dist x y := by push_cast; ring

/-- If a Borel metric space $X$ satisfies $\mathcal{H}^n(X) = 0$ ($n \in \mathbb{N}$), then $X$
has large inductive dimension strictly less than $n$. -/
theorem hasLargeInductiveDimensionLT_of_hausdorffMeasure_univ_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (h : μH[(n : ℝ)] (univ : Set X) = 0) :
    HasLargeInductiveDimensionLT X n := by
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_zero] at h
    refine hasLargeInductiveDimensionLT_zero_iff.mpr ⟨fun x ↦ ?_⟩
    have h1 : (1 : ℝ≥0∞) ≤ μH[(0 : ℝ)] (univ : Set X) :=
      one_le_hausdorffMeasure_zero_of_nonempty ⟨x, mem_univ x⟩
    exact one_ne_zero (le_antisymm (h ▸ h1) zero_le)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [hasLargeInductiveDimensionLT_succ_iff_subset_isOpen]
    intro A W hA hW hAW
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · refine ⟨∅, isOpen_empty, Subset.rfl, by simp, ?_⟩
      rw [frontier_empty]; infer_instance
    rcases eq_or_ne W univ with rfl | hW_ne
    · refine ⟨univ, isOpen_univ, subset_univ A, subset_univ _, ?_⟩
      rw [frontier_univ]; infer_instance
    -- Step 1: Build the normalized Urysohn distance ratio `f = a / (a + b)` separating `A`, `Wᶜ`.
    let B : Set X := Wᶜ
    have hB_closed : IsClosed B := hW.isClosed_compl
    have hB_ne : B.Nonempty := nonempty_compl.mpr hW_ne
    let a : X → ℝ := fun y ↦ infDist y A
    let b : X → ℝ := fun y ↦ infDist y B
    have hab_pos : ∀ y : X, 0 < a y + b y := fun y ↦ by
      by_cases hyA : y ∈ A
      · exact add_pos_of_nonneg_of_pos infDist_nonneg
          ((hB_closed.notMem_iff_infDist_pos hB_ne).mp fun hyB ↦ hyB (hAW hyA))
      · exact add_pos_of_pos_of_nonneg ((hA.notMem_iff_infDist_pos hA_ne).mp hyA) infDist_nonneg
    let f : X → ℝ := fun y ↦ a y / (a y + b y)
    have hf_cont : Continuous f := (continuous_infDist_pt A).div
      ((continuous_infDist_pt A).add (continuous_infDist_pt B)) fun y ↦ (hab_pos y).ne'
    have hf_A : ∀ y ∈ A, f y = 0 := fun y hyA ↦ by simp [f, a, infDist_zero_of_mem hyA]
    have hf_B : ∀ y ∈ B, f y = 1 := fun y hyB ↦ by
      have ha_pos : 0 < a y := (hA.notMem_iff_infDist_pos hA_ne).mp fun hyA ↦ hyB (hAW hyA)
      simp [f, b, infDist_zero_of_mem hyB, div_self ha_pos.ne']
    -- Step 2: Decompose `X` into Lipschitz loci and pick an `ℋ^k`-null level `t ∈ (0, 1)`.
    let S : ℕ → Set X := fun m ↦ {y : X | (1 : ℝ) / ((m : ℝ) + 1) ≤ a y + b y}
    have hS_cov : (⋃ m : ℕ, S m) = univ := eq_univ_of_forall fun y ↦
      let ⟨m, hm⟩ := exists_nat_one_div_lt (hab_pos y); mem_iUnion.mpr ⟨m, hm.le⟩
    obtain ⟨t, ⟨ht0, ht1⟩, ht_null⟩ :=
      PaperLib.MeasureTheory.exists_mem_Ioo_hausdorffMeasure_preimage_eq_zero hS_cov
        (fun m ↦ lipschitzOnWith_infDist_ratio A B m) h
    -- Step 3: Set `V = {y | f y < t}`, verify `A ⊆ V ⊆ closure V ⊆ W`, and apply `ih` to `∂V`.
    let V : Set X := {y : X | f y < t}
    have hV_open : IsOpen V := isOpen_lt hf_cont continuous_const
    have hAV : A ⊆ V := fun y hyA ↦ by change f y < t; rw [hf_A y hyA]; exact ht0
    have hclV_le : closure V ⊆ {y : X | f y ≤ t} :=
      closure_minimal (fun _ (hy : f _ < t) ↦ le_of_lt hy) (isClosed_le hf_cont continuous_const)
    have hclV_W : closure V ⊆ W := fun y hycl ↦ by
      by_contra hyW
      have hf1 : f y = 1 := hf_B y hyW
      have hfy : f y ≤ t := hclV_le hycl
      linarith
    have hfr_sub : frontier V ⊆ f ⁻¹' {t} := fun y hyfr ↦ by
      rw [hV_open.frontier_eq] at hyfr
      exact mem_singleton_iff.mpr (le_antisymm (hclV_le hyfr.1) (not_lt.mp hyfr.2))
    have hfr_null : μH[(k : ℝ)] (univ : Set (frontier V)) = 0 := by
      rw [← isometry_subtypeVal.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k)) univ,
        image_univ, Subtype.range_coe]
      exact le_antisymm ((measure_mono hfr_sub).trans_eq ht_null) zero_le
    exact ⟨V, hV_open, hAV, hclV_W, ih hfr_null⟩

/-- If a Borel metric space $X$ satisfies $\mathcal{H}^n(X) = 0$ ($n \in \mathbb{N}$), then $X$
has Lebesgue covering dimension strictly less than $n$. -/
theorem hasCoveringDimLT_of_hausdorffMeasure_univ_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (h : μH[(n : ℝ)] (univ : Set X) = 0) :
    HasCoveringDimLT X n :=
  (hasLargeInductiveDimensionLT_of_hausdorffMeasure_univ_eq_zero h).hasCoveringDimLT

section PureMetricSpace

variable {X : Type*} [MetricSpace X]

/-- **Szpilrajn's theorem** (large inductive dimension `<` form): if a metric space $X$ satisfies
$\dim_{\mathrm{H}}(X) < n$ for $n \in \mathbb{N}$, then `HasLargeInductiveDimensionLT X n`
holds. -/
theorem hasLargeInductiveDimensionLT_of_dimH_lt {n : ℕ} (h : dimH (univ : Set X) < n) :
    HasLargeInductiveDimensionLT X n := by
  borelize X
  have h0 : μH[((n : ℝ≥0) : ℝ)] (univ : Set X) = 0 :=
    hausdorffMeasure_of_dimH_lt (d := (n : ℝ≥0)) (by exact_mod_cast h)
  rw [NNReal.coe_natCast] at h0
  exact hasLargeInductiveDimensionLT_of_hausdorffMeasure_univ_eq_zero h0

/-- **Szpilrajn's theorem** (covering dimension `<` form): if a metric space $X$ satisfies
$\dim_{\mathrm{H}}(X) < n$ for $n \in \mathbb{N}$, then `HasCoveringDimLT X n` holds. -/
theorem hasCoveringDimLT_of_dimH_lt {n : ℕ} (h : dimH (univ : Set X) < n) :
    HasCoveringDimLT X n :=
  (hasLargeInductiveDimensionLT_of_dimH_lt h).hasCoveringDimLT

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) \le n$ for $n \in \mathbb{N}$, then
`HasLargeInductiveDimensionLE X n` holds. -/
theorem hasLargeInductiveDimensionLE_of_dimH_le_nat {n : ℕ} (h : dimH (univ : Set X) ≤ n) :
    HasLargeInductiveDimensionLE X n :=
  hasLargeInductiveDimensionLT_of_dimH_lt
    (h.trans_lt (by exact_mod_cast Nat.lt_succ_self n))

/-- If a metric space $X$ satisfies $\dim_{\mathrm{H}}(X) \le n$ for $n \in \mathbb{N}$, then
`HasCoveringDimLE X n` holds. -/
theorem hasCoveringDimLE_of_dimH_le_nat {n : ℕ} (h : dimH (univ : Set X) ≤ n) :
    HasCoveringDimLE X n :=
  (hasLargeInductiveDimensionLE_of_dimH_le_nat h).hasCoveringDimLE

/-- **Szpilrajn's inequality** (`ℕ`-bound form for $\mathrm{Ind}$): if $\dim_{\mathrm{H}}(X) \le n$
($n \in \mathbb{N}$), then $\mathrm{Ind}(X) \le n$. -/
theorem largeInductiveDimension_le_of_dimH_le_nat {n : ℕ} (h : dimH (univ : Set X) ≤ n) :
    largeInductiveDimension X ≤ n :=
  largeInductiveDimension_le_iff.mpr (hasLargeInductiveDimensionLE_of_dimH_le_nat h)

/-- **Szpilrajn's inequality** (`ℕ`-bound form for $\dim$): if $\dim_{\mathrm{H}}(X) \le n$
($n \in \mathbb{N}$), then $\dim X \le n$. -/
theorem coveringDim_le_of_dimH_le_nat {n : ℕ} (h : dimH (univ : Set X) ≤ n) :
    coveringDim X ≤ n :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_of_dimH_le_nat h)

private lemma monotone_toENNReal_unbotD_zero :
    Monotone (fun d : WithBot ℕ∞ ↦ (d.unbotD 0).toENNReal) := by
  intro a b hab
  induction a with
  | bot => simp
  | coe a =>
    induction b with
    | bot => exact absurd hab (by simp)
    | coe b => exact ENat.toENNReal_mono (WithBot.coe_le_coe.mp hab)

variable (X) in
/-- Nonnegative projection form of Vedenisov's inequality on metric spaces:
$(\dim X)_+ \le (\mathrm{Ind}\,X)_+$ in $[0, \infty]$. -/
theorem toENNReal_unbotD_coveringDim_le_largeInductiveDimension :
    ((coveringDim X).unbotD 0).toENNReal ≤ ((largeInductiveDimension X).unbotD 0).toENNReal :=
  monotone_toENNReal_unbotD_zero (coveringDim_le_largeInductiveDimension X)

variable (X) in
/-- **Szpilrajn's Hausdorff dimension inequality** (large inductive dimension form): on every metric
space $X$, $(\mathrm{Ind}\,X)_+ \le \dim_{\mathrm{H}}(X)$ in $[0, \infty]$. -/
theorem toENNReal_unbotD_largeInductiveDimension_le_dimH_univ :
    ((largeInductiveDimension X).unbotD 0).toENNReal ≤ dimH (univ : Set X) := by
  rcases eq_top_or_lt_top (dimH (univ : Set X)) with htop | hlt
  · rw [htop]; exact le_top
  · lift dimH (univ : Set X) to ℝ≥0 using hlt.ne with r hr
    let n : ℕ := ⌊(r : ℝ)⌋₊
    have hr_lt : (r : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.lt_floor_add_one (r : ℝ)
    have hInd_le : largeInductiveDimension X ≤ n := largeInductiveDimension_le_iff.mpr
      (hasLargeInductiveDimensionLT_of_dimH_lt (hr.symm ▸ hr_lt))
    have hn_le_r : (n : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
      exact_mod_cast Nat.floor_le r.coe_nonneg
    calc
      ((largeInductiveDimension X).unbotD 0).toENNReal
        ≤ (((n : WithBot ℕ∞).unbotD 0)).toENNReal := monotone_toENNReal_unbotD_zero hInd_le
      _ = (n : ℝ≥0∞) := by simp
      _ ≤ (r : ℝ≥0∞) := hn_le_r

variable (X) in
/-- **Szpilrajn's Hausdorff dimension inequality** (Lebesgue covering dimension form): on every
metric space $X$, $(\dim X)_+ \le \dim_{\mathrm{H}}(X)$ in $[0, \infty]$. -/
theorem toENNReal_unbotD_coveringDim_le_dimH_univ :
    ((coveringDim X).unbotD 0).toENNReal ≤ dimH (univ : Set X) :=
  (toENNReal_unbotD_coveringDim_le_largeInductiveDimension X).trans
    (toENNReal_unbotD_largeInductiveDimension_le_dimH_univ X)

variable (X) in
/-- **Pontryagin--Schnirelmann lower-box comparison**: on every metric space $X$,
$(\dim X)_+ \le \underline{\dim}_{\mathrm{B}}(X)$ in $[0, \infty]$. -/
theorem toENNReal_unbotD_coveringDim_le_lowerBoxDim_univ :
    ((coveringDim X).unbotD 0).toENNReal ≤ Metric.lowerBoxDim (univ : Set X) :=
  (toENNReal_unbotD_coveringDim_le_dimH_univ X).trans (Metric.dimH_le_lowerBoxDim univ)

variable (X) in
/-- Upper box-counting dimension comparison: on every metric space $X$,
$(\dim X)_+ \le \overline{\dim}_{\mathrm{B}}(X)$ in $[0, \infty]$. -/
theorem toENNReal_unbotD_coveringDim_le_upperBoxDim_univ :
    ((coveringDim X).unbotD 0).toENNReal ≤ Metric.upperBoxDim (univ : Set X) :=
  (toENNReal_unbotD_coveringDim_le_lowerBoxDim_univ X).trans
    (Metric.lowerBoxDim_le_upperBoxDim univ)

/-- If a metric space $X$ has infinite Lebesgue covering dimension ($\dim X = \infty$), then its
Hausdorff dimension is infinite ($\dim_{\mathrm{H}}(X) = \infty$). -/
theorem dimH_univ_eq_top_of_coveringDim_eq_top (h : coveringDim X = ⊤) :
    dimH (univ : Set X) = ⊤ := by
  have hle := toENNReal_unbotD_coveringDim_le_dimH_univ X
  rw [h, ← WithBot.coe_top, WithBot.unbotD_coe, ENat.toENNReal_top] at hle
  exact top_unique hle

/-- If a metric space $X$ has infinite Lebesgue covering dimension ($\dim X = \infty$), then its
lower box-counting dimension is infinite ($\underline{\dim}_{\mathrm{B}}(X) = \infty$). -/
theorem lowerBoxDim_univ_eq_top_of_coveringDim_eq_top (h : coveringDim X = ⊤) :
    Metric.lowerBoxDim (univ : Set X) = ⊤ :=
  top_unique ((dimH_univ_eq_top_of_coveringDim_eq_top h).symm.trans_le
    (Metric.dimH_le_lowerBoxDim univ))

/-- If a metric space $X$ has infinite Lebesgue covering dimension ($\dim X = \infty$), then its
upper box-counting dimension is infinite ($\overline{\dim}_{\mathrm{B}}(X) = \infty$). -/
theorem upperBoxDim_univ_eq_top_of_coveringDim_eq_top (h : coveringDim X = ⊤) :
    Metric.upperBoxDim (univ : Set X) = ⊤ :=
  top_unique ((lowerBoxDim_univ_eq_top_of_coveringDim_eq_top h).symm.trans_le
    (Metric.lowerBoxDim_le_upperBoxDim univ))

end PureMetricSpace

end SzpilrajnHierarchy

/-! ### Infinite Covering Dimension of the Hilbert Cube and Infinite Torus -/

section InfiniteCubesAndTori

/-- Canonical homeomorphism between the coordinatewise unit cube `Fin k → Icc (0 : ℝ) 1` and the
order-interval unit cube `Icc (0 : Fin k → ℝ) 1`. -/
@[expose] def finPiIccHomeomorph (k : ℕ) : (Fin k → Icc (0 : ℝ) 1) ≃ₜ Icc (0 : Fin k → ℝ) 1 where
  toFun x := ⟨fun j ↦ (x j).val, fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩
  invFun y j := ⟨y.val j, y.property.1 j, y.property.2 j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _

/-- Coordinate projection of `finPiIccHomeomorph`. -/
@[simp, grind =] theorem finPiIccHomeomorph_apply (k : ℕ) (x : Fin k → Icc (0 : ℝ) 1) (j : Fin k) :
    (finPiIccHomeomorph k x).val j = (x j).val := rfl

/-- Coordinate projection of `(finPiIccHomeomorph k).symm`. -/
@[simp, grind =] theorem finPiIccHomeomorph_symm_apply (k : ℕ) (y : Icc (0 : Fin k → ℝ) 1)
    (j : Fin k) : ((finPiIccHomeomorph k).symm y j).val = y.val j := rfl

/-- The coordinatewise finite unit cube `Fin k → Icc (0 : ℝ) 1` does not satisfy
`HasCoveringDimLT` at $k$. -/
theorem not_hasCoveringDimLT_fin_pi_Icc (k : ℕ) :
    ¬ HasCoveringDimLT (Fin k → Icc (0 : ℝ) 1) k :=
  fun h ↦ not_hasCoveringDimLT_unitCube_pi k (((finPiIccHomeomorph k).hasCoveringDimLT k).mp h)

/-- Exact Lebesgue covering dimension of the coordinatewise finite unit cube:
$\dim([0, 1]^k) = k$. -/
@[simp, grind =_] theorem coveringDim_fin_pi_Icc (k : ℕ) :
    coveringDim (Fin k → Icc (0 : ℝ) 1) = k := by
  rw [(finPiIccHomeomorph k).coveringDim_congr, coveringDim_unitCube_pi]

/-- Half-period embedding $\psi : [0, 1] \to \mathbb{R}/\mathbb{Z}$ sending $t \in [0, 1]$ to
$\overline{t / 2} \in \mathrm{UnitAddCircle}$. -/
@[expose] noncomputable def unitIntervalToAddCircle (t : Icc (0 : ℝ) 1) : UnitAddCircle :=
  ((t.val / 2 : ℝ) : UnitAddCircle)

/-- Definitional formula for `unitIntervalToAddCircle`. -/
theorem unitIntervalToAddCircle_def (t : Icc (0 : ℝ) 1) :
    unitIntervalToAddCircle t = ((t.val / 2 : ℝ) : UnitAddCircle) := rfl

/-- Evaluation formula for `unitIntervalToAddCircle`. -/
@[grind =] theorem unitIntervalToAddCircle_apply (t : Icc (0 : ℝ) 1) :
    unitIntervalToAddCircle t = ((t.val / 2 : ℝ) : UnitAddCircle) := rfl

/-- Continuity of `unitIntervalToAddCircle`. -/
@[continuity, fun_prop] theorem continuous_unitIntervalToAddCircle :
    Continuous unitIntervalToAddCircle :=
  continuous_quotient_mk'.comp (continuous_subtypeVal.div_const 2)

/-- Injectivity of `unitIntervalToAddCircle` on $[0, 1]$. -/
theorem injective_unitIntervalToAddCircle : Function.Injective unitIntervalToAddCircle := by
  intro t₁ t₂ h
  have hsub : (((t₁.val / 2 - t₂.val / 2 : ℝ) : UnitAddCircle)) = 0 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact h
  have habs_le : |t₁.val / 2 - t₂.val / 2| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; constructor <;> linarith [t₁.property.1, t₁.property.2, t₂.property.1,
        t₂.property.2]
  have hnorm : ‖((t₁.val / 2 - t₂.val / 2 : ℝ) : UnitAddCircle)‖ = |t₁.val / 2 - t₂.val / 2| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr habs_le
  rw [hsub, norm_zero] at hnorm
  exact Subtype.ext (by linarith [abs_eq_zero.mp hnorm.symm])

/-- The half-period map $[0, 1] \to \mathrm{UnitAddCircle}$ is a closed topological embedding. -/
theorem isClosedEmbedding_unitIntervalToAddCircle :
    IsClosedEmbedding unitIntervalToAddCircle :=
  continuous_unitIntervalToAddCircle.isClosedEmbedding injective_unitIntervalToAddCircle

/-- Coordinatewise half-period embedding $\Psi_\iota : [0, 1]^\iota \to \mathbb{T}^\iota$ sending
$x \in [0, 1]^\iota$ to $i \mapsto \overline{x_i / 2}$. -/
@[expose] noncomputable def piIccToUnitAddTorus {ι : Type*} (x : ι → Icc (0 : ℝ) 1) :
    UnitAddTorus ι :=
  fun i ↦ unitIntervalToAddCircle (x i)

/-- Definitional formula for `piIccToUnitAddTorus`. -/
theorem piIccToUnitAddTorus_def {ι : Type*} (x : ι → Icc (0 : ℝ) 1) :
    piIccToUnitAddTorus x = fun i ↦ unitIntervalToAddCircle (x i) := rfl

/-- Coordinate evaluation of `piIccToUnitAddTorus`. -/
@[grind =] theorem piIccToUnitAddTorus_apply {ι : Type*} (x : ι → Icc (0 : ℝ) 1) (i : ι) :
    piIccToUnitAddTorus x i = unitIntervalToAddCircle (x i) := rfl

/-- Continuity of `piIccToUnitAddTorus`. -/
@[continuity, fun_prop] theorem continuous_piIccToUnitAddTorus {ι : Type*} :
    Continuous (piIccToUnitAddTorus (ι := ι)) :=
  Continuous.piMap fun _ ↦ continuous_unitIntervalToAddCircle

/-- Injectivity of `piIccToUnitAddTorus`. -/
theorem injective_piIccToUnitAddTorus {ι : Type*} :
    Function.Injective (piIccToUnitAddTorus (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ injective_unitIntervalToAddCircle (congr_fun h i)

/-- For every index type $\iota$, `piIccToUnitAddTorus : (ι → Icc 0 1) → UnitAddTorus ι` is a
closed topological embedding. -/
theorem isClosedEmbedding_piIccToUnitAddTorus {ι : Type*} :
    IsClosedEmbedding (piIccToUnitAddTorus (ι := ι)) :=
  continuous_piIccToUnitAddTorus.isClosedEmbedding injective_piIccToUnitAddTorus

private lemma nat_le_coveringDim_pi_Icc_of_infinite {ι : Type*} [Infinite ι] (k : ℕ) :
    (k : WithBot ℕ∞) ≤ coveringDim (ι → Icc (0 : ℝ) 1) := by
  classical
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let z₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let Φ : (Fin k → Icc (0 : ℝ) 1) → (ι → Icc (0 : ℝ) 1) := fun x i ↦
    if h : ∃ j : Fin k, e j = i then x h.choose else z₀
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
    dsimp [Φ]; split_ifs with h
    · exact continuous_apply h.choose
    · exact continuous_const
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ funext fun j ↦ by
    have hj : ∃ j' : Fin k, e j' = e j := ⟨j, rfl⟩
    have hchoose : hj.choose = j := Fin.val_injective (e.injective hj.choose_spec)
    have hval := congr_fun hxy (e j)
    dsimp only [Φ] at hval
    rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj), hchoose]
      at hval
    exact hval
  simpa only [coveringDim_fin_pi_Icc] using (hΦ_cont.isClosedEmbedding hΦ_inj).coveringDim_le

/-- No infinite product cube `ι → Set.Icc (0 : ℝ) 1` has finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_pi_Icc_of_infinite {ι : Type*} [Infinite ι] :
    ¬ HasFiniteCoveringDim (ι → Icc (0 : ℝ) 1) := by
  rintro ⟨n, hn⟩
  have hcontra : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ n :=
    (nat_le_coveringDim_pi_Icc_of_infinite (n + 1)).trans (coveringDim_le_iff.mpr hn)
  exact Nat.not_succ_le_self n (by exact_mod_cast hcontra)

/-- Every infinite product cube `ι → Set.Icc (0 : ℝ) 1` has infinite Lebesgue covering dimension
($\dim([0, 1]^\iota) = \infty$). -/
@[simp] theorem coveringDim_pi_Icc_of_infinite {ι : Type*} [Infinite ι] :
    coveringDim (ι → Icc (0 : ℝ) 1) = ⊤ :=
  coveringDim_eq_top_iff.mpr not_hasFiniteCoveringDim_pi_Icc_of_infinite

/-- The Hilbert cube `ℕ → Set.Icc (0 : ℝ) 1` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_hilbertCube : ¬ HasFiniteCoveringDim (ℕ → Icc (0 : ℝ) 1) :=
  not_hasFiniteCoveringDim_pi_Icc_of_infinite

/-- The Hilbert cube `ℕ → Set.Icc (0 : ℝ) 1` has infinite Lebesgue covering dimension
($\dim([0, 1]^{\mathbb{N}}) = \infty$). -/
@[grind =] theorem coveringDim_hilbertCube : coveringDim (ℕ → Icc (0 : ℝ) 1) = ⊤ :=
  coveringDim_pi_Icc_of_infinite

/-- For every infinite index type $\iota$, the torus `UnitAddTorus ι` has infinite Lebesgue
covering dimension ($\dim(\mathbb{T}^\iota) = \infty$). -/
@[simp] theorem coveringDim_unitAddTorus_of_infinite {ι : Type*} [Infinite ι] :
    coveringDim (UnitAddTorus ι) = ⊤ :=
  top_unique (by simpa only [coveringDim_pi_Icc_of_infinite] using
    (isClosedEmbedding_piIccToUnitAddTorus (ι := ι)).coveringDim_le)

/-- No infinite torus `UnitAddTorus ι` has finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_unitAddTorus_of_infinite {ι : Type*} [Infinite ι] :
    ¬ HasFiniteCoveringDim (UnitAddTorus ι) :=
  coveringDim_eq_top_iff.mp coveringDim_unitAddTorus_of_infinite

/-- The countable torus `UnitAddTorus ℕ` has infinite Lebesgue covering dimension
($\dim(\mathbb{T}^{\mathbb{N}}) = \infty$). -/
@[grind =] theorem coveringDim_unitAddTorus_nat : coveringDim (UnitAddTorus ℕ) = ⊤ :=
  coveringDim_unitAddTorus_of_infinite

/-- The countable torus `UnitAddTorus ℕ` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_unitAddTorus_nat : ¬ HasFiniteCoveringDim (UnitAddTorus ℕ) :=
  not_hasFiniteCoveringDim_unitAddTorus_of_infinite

end InfiniteCubesAndTori

/-! ### Rational Unit-Interval Strict-Gap Witness -/

section RationalUnitIntervalWitness

/-- The rational unit interval $Q_1 = \mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$, defined as
`(Rat.cast : ℚ → ℝ) '' Set.Icc (0 : ℚ) 1`. -/
@[expose] def ratUnitInterval : Set ℝ := (Rat.cast : ℚ → ℝ) '' Icc (0 : ℚ) 1

/-- Definitional formula for `ratUnitInterval`. -/
theorem ratUnitInterval_def : ratUnitInterval = (Rat.cast : ℚ → ℝ) '' Icc (0 : ℚ) 1 := rfl

/-- Membership characterization for `ratUnitInterval`. -/
@[grind =] theorem mem_ratUnitInterval_iff {x : ℝ} :
    x ∈ ratUnitInterval ↔ ∃ q : ℚ, (0 ≤ q ∧ q ≤ 1) ∧ (q : ℝ) = x := Iff.rfl

private instance instNonemptyRatUnitInterval : Nonempty ↥ratUnitInterval :=
  ⟨⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Rat.cast_zero⟩⟩⟩

/-- The closure of `ratUnitInterval` in $\mathbb{R}$ is `[0, 1]`. -/
@[simp] theorem closure_ratUnitInterval : closure ratUnitInterval = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) fun x hx ↦ ?_
  · rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩; exact ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Rat.cast_zero⟩, by simpa using hε⟩
    · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (max_lt hx_pos (by linarith : x - ε / 2 < x))
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 (x - ε / 2)).trans hq_gt.le
      have hq1 : q ≤ 1 := by exact_mod_cast hq_lt.le.trans hx.2
      refine ⟨(q : ℝ), ⟨q, ⟨hq0, hq1⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [le_max_right 0 (x - ε / 2)]

/-- The Hausdorff dimension of $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$ is $0$. -/
@[simp] theorem dimH_ratUnitInterval : dimH ratUnitInterval = 0 :=
  ((Set.to_countable (Icc (0 : ℚ) 1)).image (Rat.cast : ℚ → ℝ)).dimH_zero

/-- The lower box-counting dimension of $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$ is $1$. -/
@[simp] theorem lowerBoxDim_ratUnitInterval : Metric.lowerBoxDim ratUnitInterval = 1 := by
  rw [← Metric.lowerBoxDim_closure, closure_ratUnitInterval, Metric.lowerBoxDim_Icc_zero_one]

/-- The upper box-counting dimension of $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$ is $1$. -/
@[simp] theorem upperBoxDim_ratUnitInterval : Metric.upperBoxDim ratUnitInterval = 1 := by
  rw [← Metric.upperBoxDim_closure, closure_ratUnitInterval, Metric.upperBoxDim_Icc_zero_one]

/-- Intrinsic Hausdorff dimension of the metric subspace `↥ratUnitInterval`:
$\dim_{\mathrm{H}}(\mathbb{Q} \cap [0, 1]) = 0$. -/
@[simp] theorem dimH_univ_ratUnitInterval : dimH (univ : Set ↥ratUnitInterval) = 0 := by
  rw [← isometry_subtypeVal.dimH_image univ, image_univ, Subtype.range_coe, dimH_ratUnitInterval]

/-- Intrinsic lower box-counting dimension of the metric subspace `↥ratUnitInterval`:
$\underline{\dim}_{\mathrm{B}}(\mathbb{Q} \cap [0, 1]) = 1$. -/
@[simp] theorem lowerBoxDim_univ_ratUnitInterval :
    Metric.lowerBoxDim (univ : Set ↥ratUnitInterval) = 1 := by
  have hbi : BiLipschitzOnWith 1 1 (Subtype.val : ↥ratUnitInterval → ℝ) univ :=
    isometry_subtypeVal.biLipschitzWith.biLipschitzOnWith
  rw [← hbi.lowerBoxDim_image, image_univ, Subtype.range_coe, lowerBoxDim_ratUnitInterval]

/-- Intrinsic upper box-counting dimension of the metric subspace `↥ratUnitInterval`:
$\overline{\dim}_{\mathrm{B}}(\mathbb{Q} \cap [0, 1]) = 1$. -/
@[simp] theorem upperBoxDim_univ_ratUnitInterval :
    Metric.upperBoxDim (univ : Set ↥ratUnitInterval) = 1 := by
  have hbi : BiLipschitzOnWith 1 1 (Subtype.val : ↥ratUnitInterval → ℝ) univ :=
    isometry_subtypeVal.biLipschitzWith.biLipschitzOnWith
  rw [← hbi.upperBoxDim_image, image_univ, Subtype.range_coe, upperBoxDim_ratUnitInterval]

/-- Exact large inductive dimension of `↥ratUnitInterval`:
$\mathrm{Ind}(\mathbb{Q} \cap [0, 1]) = 0$. -/
@[simp, grind =] theorem largeInductiveDimension_ratUnitInterval :
    largeInductiveDimension ↥ratUnitInterval = 0 :=
  le_antisymm (largeInductiveDimension_le_of_dimH_le_nat (n := 0) (by simp))
    (not_lt.mp <| largeInductiveDimension_lt_iff (n := 0).not.mpr <|
      hasLargeInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty _))

/-- Exact Lebesgue covering dimension of `↥ratUnitInterval`:
$\dim(\mathbb{Q} \cap [0, 1]) = 0$. -/
@[simp, grind =] theorem coveringDim_ratUnitInterval : coveringDim ↥ratUnitInterval = 0 :=
  le_antisymm (coveringDim_le_of_dimH_le_nat (n := 0) (by simp))
    (coveringDim_nonneg_of_nonempty ↥ratUnitInterval)

/-- Strict inequality $\dim_{\mathrm{H}}(\mathbb{Q} \cap [0, 1]) <
\underline{\dim}_{\mathrm{B}}(\mathbb{Q} \cap [0, 1])$ on $\mathbb{R}$. -/
theorem dimH_lt_lowerBoxDim_ratUnitInterval :
    dimH ratUnitInterval < Metric.lowerBoxDim ratUnitInterval := by simp

/-- Intrinsic strict inequality $(\dim Q_1)_+ < \underline{\dim}_{\mathrm{B}}(Q_1)$ on the metric
space $Q_1 = \mathbb{Q} \cap [0, 1]$. -/
theorem toENNReal_unbotD_coveringDim_lt_lowerBoxDim_univ_ratUnitInterval :
    ((coveringDim ↥ratUnitInterval).unbotD 0).toENNReal <
      Metric.lowerBoxDim (univ : Set ↥ratUnitInterval) := by simp

/-- Direct evaluation $\dim\bigl(\iota_{\mathbb{Q}}([0, 1]_{\mathbb{Q}})\bigr) = 0$ on the subtype
of `(Rat.cast : ℚ → ℝ) '' Set.Icc (0 : ℚ) 1`. -/
theorem coveringDim_image_ratCast_Icc :
    coveringDim ↥((Rat.cast : ℚ → ℝ) '' Icc (0 : ℚ) 1) = 0 := coveringDim_ratUnitInterval

/-- Direct evaluation $\dim_{\mathrm{H}}\bigl(\iota_{\mathbb{Q}}([0, 1]_{\mathbb{Q}})\bigr) = 0$. -/
theorem dimH_image_ratCast_Icc : dimH ((Rat.cast : ℚ → ℝ) '' Icc (0 : ℚ) 1) = 0 :=
  dimH_ratUnitInterval

/-- Direct evaluation
$\underline{\dim}_{\mathrm{B}}\bigl(\iota_{\mathbb{Q}}([0, 1]_{\mathbb{Q}})\bigr) = 1$. -/
theorem lowerBoxDim_image_ratCast_Icc :
    Metric.lowerBoxDim ((Rat.cast : ℚ → ℝ) '' Icc (0 : ℚ) 1) = 1 := lowerBoxDim_ratUnitInterval

end RationalUnitIntervalWitness

end PaperLib.Topology

end
