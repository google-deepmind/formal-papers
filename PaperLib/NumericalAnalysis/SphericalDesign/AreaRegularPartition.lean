module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic

/-!
# Area-Regular Spherical Partitions and Geodesic Partition Norm

Area-regular partitions $S^d = \bigcup_{i=1}^N R_i$ into closed equal-measure cells with pairwise
null overlaps, geodesic cell diameter and partition norm, point-augmentation stability, and equal
circular-arc partitions on $S^1$:

* `Quadrature.cellGeodesicDiam`, `Quadrature.IsAreaRegularPartition`, `Quadrature.partitionNorm`.
* `Quadrature.IsAreaRegularPartition.sum_setIntegral_eq`,
  `Quadrature.IsAreaRegularPartition.insert_points`,
  `Quadrature.exists_areaRegularPartition_dim_one`.

## Main declarations

* `Quadrature.cellGeodesicDiam`, `Quadrature.IsAreaRegularPartition`,
  `Quadrature.isAreaRegularPartition_of_closed_cover_measureReal`, `Quadrature.partitionNorm`.
* `Quadrature.exists_hemisphere_isAreaRegularPartition`,
  `Quadrature.exists_not_isAreaRegularPartition`,
  `Quadrature.IsAreaRegularPartition.insert_points`,
  `Quadrature.exists_areaRegularPartition_dim_one`.
-/

public section

noncomputable section

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Geodesic Diameter, Area-Regular Partitions, and Point Augmentation -/

/-- Geodesic diameter $\mathrm{diam}\,S = \sup_{x, y \in S} \mathrm{sphericalDist}(x, y)$ of a
subset $S \subseteq S^d$. -/
def cellGeodesicDiam {d : ℕ} (S : Set (UnitSphere d)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = sphericalDist x y}

/-- Definitional unfolding of `Quadrature.cellGeodesicDiam`. -/
theorem cellGeodesicDiam_def {d : ℕ} (S : Set (UnitSphere d)) :
    cellGeodesicDiam S = sSup {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = sphericalDist x y} := by
  rfl

private lemma bddAbove_distSet {d : ℕ} (S : Set (UnitSphere d)) :
    BddAbove {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = sphericalDist x y} := by
  refine ⟨Real.pi, ?_⟩
  rintro r ⟨x, _, y, _, rfl⟩
  exact sphericalDist_le_pi x y

/-- Any two points of $S \subseteq S^d$ lie at geodesic distance at most `cellGeodesicDiam S`. -/
theorem sphericalDist_le_cellGeodesicDiam {d : ℕ} {S : Set (UnitSphere d)}
    {x y : UnitSphere d} (hx : x ∈ S) (hy : y ∈ S) :
    sphericalDist x y ≤ cellGeodesicDiam S := by
  rw [cellGeodesicDiam_def]
  exact le_csSup (bddAbove_distSet S) ⟨x, hx, y, hy, rfl⟩

/-- Nonnegativity of the geodesic diameter `cellGeodesicDiam S`. -/
@[simp, grind =]
theorem cellGeodesicDiam_empty (d : ℕ) :
    cellGeodesicDiam (∅ : Set (UnitSphere d)) = 0 := by
  simp [cellGeodesicDiam_def]

theorem cellGeodesicDiam_nonneg {d : ℕ} (S : Set (UnitSphere d)) :
    0 ≤ cellGeodesicDiam S := by
  rw [cellGeodesicDiam_def]
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact le_csSup_of_le (bddAbove_distSet S) ⟨x, hx, x, hx, rfl⟩ (sphericalDist_nonneg x x)
  · have hempty : {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = sphericalDist x y} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩
      exact hne ⟨x, hx⟩
    rw [hempty, Real.sSup_empty]

/-- Pairwise geodesic upper bound criterion for `cellGeodesicDiam S ≤ B`. -/
theorem cellGeodesicDiam_le_of_forall_le {d : ℕ} {S : Set (UnitSphere d)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ S, sphericalDist x y ≤ B) :
    cellGeodesicDiam S ≤ B := by
  rw [cellGeodesicDiam_def]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine csSup_le ⟨sphericalDist x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  · have hempty : {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = sphericalDist x y} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩
      exact hne ⟨x, hx⟩
    rw [hempty, Real.sSup_empty]
    exact hB

/-- The geodesic diameter of any subset $S \subseteq S^d$ is at most $\pi$. -/
theorem cellGeodesicDiam_le_pi {d : ℕ} (S : Set (UnitSphere d)) :
    cellGeodesicDiam S ≤ Real.pi :=
  cellGeodesicDiam_le_of_forall_le Real.pi_pos.le fun x _ y _ ↦ sphericalDist_le_pi x y

/-- **Area-Regular Partition**: a collection $R : \mathrm{Fin}\,N \to \mathrm{Set}(S^d)$ ($N \ge 1$)
of closed subsets covering $S^d$ with pairwise null overlaps $\mu_d(R_i \cap R_j) = 0$ ($i \ne j$)
and equal normalized surface measure $\mu_d(R_i) = 1 / N$. -/
def IsAreaRegularPartition (d N : ℕ) (R : Fin N → Set (UnitSphere d)) : Prop :=
  1 ≤ N ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
    (∀ ⦃i j : Fin N⦄, i ≠ j → sphereProbMeasure d (R i ∩ R j) = 0) ∧
    (∀ i, (sphereProbMeasure d).real (R i) = (N : ℝ)⁻¹)

/-- Propositional unfolding of `Quadrature.IsAreaRegularPartition`. -/
theorem isAreaRegularPartition_def (d N : ℕ) (R : Fin N → Set (UnitSphere d)) :
    IsAreaRegularPartition d N R =
      (1 ≤ N ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
        (∀ ⦃i j : Fin N⦄, i ≠ j → sphereProbMeasure d (R i ∩ R j) = 0) ∧
        (∀ i, (sphereProbMeasure d).real (R i) = (N : ℝ)⁻¹)) := by
  rfl

/-- Equivalence characterization of `Quadrature.IsAreaRegularPartition`. -/
@[grind =]
theorem isAreaRegularPartition_iff (d N : ℕ) (R : Fin N → Set (UnitSphere d)) :
    IsAreaRegularPartition d N R ↔
      1 ≤ N ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
        (∀ ⦃i j : Fin N⦄, i ≠ j → sphereProbMeasure d (R i ∩ R j) = 0) ∧
        (∀ i, (sphereProbMeasure d).real (R i) = (N : ℝ)⁻¹) := by
  rfl

/-- Every area-regular partition of $S^d$ has $N \ge 1$ cells. -/
theorem IsAreaRegularPartition.one_le {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) : 1 ≤ N :=
  (isAreaRegularPartition_iff d N R).mp h |>.1

/-- Every cell $R_i$ of an area-regular partition is closed in $S^d$. -/
theorem IsAreaRegularPartition.isClosed_cell {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) (i : Fin N) : IsClosed (R i) :=
  (isAreaRegularPartition_iff d N R).mp h |>.2.1 i

/-- The cells of an area-regular partition cover $S^d$. -/
theorem IsAreaRegularPartition.iUnion_eq_univ {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) : ⋃ i, R i = Set.univ :=
  (isAreaRegularPartition_iff d N R).mp h |>.2.2.1

/-- Distinct cells of an area-regular partition have $\mu_d$-null intersection. -/
theorem IsAreaRegularPartition.inter_measure_zero {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) {i j : Fin N} (hij : i ≠ j) :
    sphereProbMeasure d (R i ∩ R j) = 0 :=
  (isAreaRegularPartition_iff d N R).mp h |>.2.2.2.1 hij

/-- Every cell of an area-regular $N$-partition has normalized area $\mu_d(R_i) = 1/N$. -/
theorem IsAreaRegularPartition.measureReal_eq {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) (i : Fin N) :
    (sphereProbMeasure d).real (R i) = (N : ℝ)⁻¹ :=
  (isAreaRegularPartition_iff d N R).mp h |>.2.2.2.2 i

/-- Every cell $R_i$ of an area-regular partition is nonempty. -/
theorem IsAreaRegularPartition.nonempty_cell {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (h : IsAreaRegularPartition d N R) (i : Fin N) : (R i).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hm := h.measureReal_eq i
  rw [hempty, measureReal_empty] at hm
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr h.one_le)
  linarith

/-- Any cover of $S^d$ by $N \ge 1$ closed sets each of $\mu_d$-measure $1/N$ automatically has
pairwise null overlaps $\mu_d(R_i \cap R_j) = 0$ ($i \ne j$) and is therefore area-regular. -/
theorem isAreaRegularPartition_of_closed_cover_measureReal {d N : ℕ} (hN : 1 ≤ N)
    {R : Fin N → Set (UnitSphere d)} (hclosed : ∀ i, IsClosed (R i))
    (hcover : ⋃ i, R i = Set.univ)
    (hmeas : ∀ i, (sphereProbMeasure d).real (R i) = (N : ℝ)⁻¹) :
    IsAreaRegularPartition d N R := by
  classical
  rw [isAreaRegularPartition_iff]
  refine ⟨hN, hclosed, hcover, ?_, hmeas⟩
  intro i j hij
  let μ := sphereProbMeasure d
  let T : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hcover_split : (Set.univ : Set (UnitSphere d)) ⊆ (R i ∪ R j) ∪ ⋃ k ∈ T, R k := by
    rw [← hcover]
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    by_cases hki : k = i
    · subst hki; exact Or.inl (Or.inl hk)
    · by_cases hkj : k = j
      · subst hkj; exact Or.inl (Or.inr hk)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkj,
          Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩) hk)
  have h1 : (1 : ℝ) ≤ μ.real (R i ∪ R j) + ∑ k ∈ T, μ.real (R k) :=
    calc (1 : ℝ) = μ.real Set.univ := by simp [μ]
      _ ≤ μ.real ((R i ∪ R j) ∪ ⋃ k ∈ T, R k) := measureReal_mono hcover_split
      _ ≤ μ.real (R i ∪ R j) + μ.real (⋃ k ∈ T, R k) := measureReal_union_le _ _
      _ ≤ μ.real (R i ∪ R j) + ∑ k ∈ T, μ.real (R k) :=
          by linarith [measureReal_biUnion_finset_le (μ := μ) T R]
  have hie : μ.real (R i ∪ R j) + μ.real (R i ∩ R j) = μ.real (R i) + μ.real (R j) :=
    measureReal_union_add_inter (hclosed j).measurableSet
  have hsum_all : μ.real (R i) + μ.real (R j) + ∑ k ∈ T, μ.real (R k) = 1 := by
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hT1 : μ.real (R j) + ∑ k ∈ T, μ.real (R k) =
        ∑ k ∈ Finset.univ.erase i, μ.real (R k) :=
      Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ μ.real (R k)) hj_mem
    have hT2 : μ.real (R i) + ∑ k ∈ Finset.univ.erase i, μ.real (R k) =
        ∑ k : Fin N, μ.real (R k) :=
      Finset.add_sum_erase Finset.univ (fun k ↦ μ.real (R k)) (Finset.mem_univ i)
    rw [add_assoc, hT1, hT2]
    have hcongr : (∑ k : Fin N, μ.real (R k)) = ∑ _ : Fin N, (N : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun k _ ↦ hmeas k
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hinter_le : μ.real (R i ∩ R j) ≤ 0 := by linarith
  have hinter_eq : μ.real (R i ∩ R j) = 0 :=
    le_antisymm hinter_le measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hinter_eq

/-- **Partition Mesh Norm**: $\|\mathcal{R}\| = \max_{1 \le i \le N} \mathrm{diam}(R_i)$ for
$N \ge 1$, and $0$ when $N = 0$. -/
def partitionNorm {d N : ℕ} (R : Fin N → Set (UnitSphere d)) : ℝ :=
  if hN : 1 ≤ N then
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ cellGeodesicDiam (R i))
  else 0

/-- Definitional unfolding of the partition mesh norm $\|\mathcal{R}\|$. -/
theorem partitionNorm_def {d N : ℕ} (R : Fin N → Set (UnitSphere d)) :
    partitionNorm R =
      if hN : 1 ≤ N then
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ cellGeodesicDiam (R i))
      else 0 := by
  rfl

/-- Nonnegativity of `Quadrature.partitionNorm`. -/
theorem partitionNorm_nonneg {d N : ℕ} (R : Fin N → Set (UnitSphere d)) :
    0 ≤ partitionNorm R := by
  rw [partitionNorm_def]
  split_ifs with hN
  · exact le_sup'_of_le _ (Finset.mem_univ (⟨0, hN⟩ : Fin N)) (cellGeodesicDiam_nonneg _)
  · exact le_rfl

/-- Each cell's geodesic diameter is bounded by `partitionNorm R`. -/
theorem cellGeodesicDiam_le_partitionNorm {d N : ℕ} (R : Fin N → Set (UnitSphere d)) (i : Fin N) :
    cellGeodesicDiam (R i) ≤ partitionNorm R := by
  have hN : 1 ≤ N := Nat.one_le_of_lt i.isLt
  simp only [partitionNorm_def, hN, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ cellGeodesicDiam (R j)) (Finset.mem_univ i)

/-- Points belonging to a common cell $R_i$ have geodesic distance at most `partitionNorm R`. -/
theorem sphericalDist_le_partitionNorm {d N : ℕ} (R : Fin N → Set (UnitSphere d))
    {i : Fin N} {x y : UnitSphere d} (hx : x ∈ R i) (hy : y ∈ R i) :
    sphericalDist x y ≤ partitionNorm R :=
  (sphericalDist_le_cellGeodesicDiam hx hy).trans (cellGeodesicDiam_le_partitionNorm R i)

/-- Characterization of $\|\mathcal{R}\| \le B$ via cellwise geodesic diameters when $N \ge 1$. -/
theorem partitionNorm_le_iff {d N : ℕ} (hN : 1 ≤ N) (R : Fin N → Set (UnitSphere d)) {B : ℝ} :
    partitionNorm R ≤ B ↔ ∀ i : Fin N, cellGeodesicDiam (R i) ≤ B := by
  rw [partitionNorm_def, dite_eq_left_of_eq_true (eq_true hN)]
  exact ⟨fun h i ↦ (Finset.le_sup' (fun j ↦ cellGeodesicDiam (R j)) (Finset.mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- When $d \ge 1$, every singleton $\{x\} \subseteq S^d$ has normalized surface measure zero. -/
theorem sphereProbMeasure_singleton_eq_zero {d : ℕ} (hd : 1 ≤ d) (x : UnitSphere d) :
    sphereProbMeasure d {x} = 0 := by
  obtain ⟨c₁, _, c₂, hc₂_pos, hbounds⟩ :=
    uniformSphereMeasure_real_closedSphericalCap_bounds (d := d + 1) (by omega)
  have hreal0 : (sphereProbMeasure d).real {x} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (c₂ / ε)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set r : ℝ := min Real.pi (1 / ((n : ℝ) + 1))
    have hr_pos : 0 < r := lt_min Real.pi_pos (div_pos one_pos hn1_pos)
    have hr_mem : r ∈ Set.Icc 0 Real.pi := ⟨hr_pos.le, min_le_left _ _⟩
    have hsub : ({x} : Set (UnitSphere d)) ⊆ closedSphericalCap x.val (Real.cos r) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, mem_closedSphericalCap,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]
      exact Real.cos_le_one r
    have hle_cap : (sphereProbMeasure d).real {x} ≤ c₂ * r ^ d := by
      rw [sphereProbMeasure_def]
      exact (measureReal_mono hsub).trans (hbounds x hr_mem).2
    have hr_le : r ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
    have hr_le1 : r ≤ 1 := hr_le.trans (div_le_one_of_le₀ (by linarith) hn1_pos.le)
    have hpow_le : r ^ d ≤ r := pow_le_of_le_one hr_pos.le hr_le1 (by omega)
    have hc₂_r : c₂ * r ≤ ε := by
      calc c₂ * r ≤ c₂ * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hr_le hc₂_pos.le
        _ = c₂ / ((n : ℝ) + 1) := mul_one_div c₂ _
        _ ≤ ε := by
            rw [div_le_iff₀ hn1_pos]
            have hlt : c₂ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
            linarith
    exact hle_cap.trans ((mul_le_mul_of_nonneg_left hpow_le hc₂_pos.le).trans hc₂_r)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0

/-- Positive nontrivial witness: for every $d \ge 1$, the closed upper and lower hemispheres
$H_\pm = \{x \in S^d \mid \pm x_0 \ge 0\}$ form a $2$-cell area-regular partition of $S^d$. -/
theorem exists_hemisphere_isAreaRegularPartition {d : ℕ} (hd : 1 ≤ d) :
    ∃ R : Fin 2 → Set (UnitSphere d),
      R 0 ≠ R 1 ∧ IsAreaRegularPartition d 2 R := by
  let e₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e₀_neg : UnitSphere d :=
    ⟨-(e₀ : EuclideanSpace ℝ (Fin (d + 1))), mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
  let H_pos : Set (UnitSphere d) := closedSphericalCap e₀.val (Real.cos (Real.pi / 2))
  let H_neg : Set (UnitSphere d) := closedSphericalCap e₀_neg.val (Real.cos (Real.pi / 2))
  refine ⟨fun i : Fin 2 ↦ if i.val = 0 then H_pos else H_neg, ?_, ?_⟩
  · intro heq
    have he₀_in : e₀ ∈ H_pos := by
      rw [mem_closedSphericalCap, Real.cos_pi_div_two, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp e₀.property]
      norm_num
    have he₀_in_neg : e₀ ∈ H_neg := by
      have h_eq : H_pos = H_neg := heq
      rwa [← h_eq]
    rw [mem_closedSphericalCap, Real.cos_pi_div_two, show e₀_neg.val = -e₀.val from rfl,
      inner_neg_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp e₀.property] at he₀_in_neg
    norm_num at he₀_in_neg
  · have h_total : sphereZonalNormConst (d + 1) *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (d - 1) = 1 := by
      have hcap := uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) e₀
        (r := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
      have hcap_univ : closedSphericalCap e₀.val (Real.cos Real.pi) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true, mem_closedSphericalCap, Real.cos_pi]
        have hcs := abs_real_inner_le_norm x.val e₀.val
        rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp e₀.property,
            mul_one] at hcs
        exact (abs_le.mp hcs).1
      rw [hcap_univ] at hcap
      simpa using hcap.symm
    have h_half : sphereZonalNormConst (d + 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1) = (2 : ℝ)⁻¹ := by
      have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ (d - 1)) := by fun_prop
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
        (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
      have hsymm : (∫ θ in (Real.pi / 2)..Real.pi, (Real.sin θ) ^ (d - 1)) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (d - 1) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (a := Real.pi / 2) (b := Real.pi) (fun θ ↦ (Real.sin θ) ^ (d - 1)) Real.pi
        simp only [Real.sin_pi_sub, sub_self] at hsub
        rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
        exact hsub
      rw [← hsplit, hsymm] at h_total
      linarith
    refine isAreaRegularPartition_of_closed_cover_measureReal (by omega) ?_ ?_ ?_
    · intro i
      fin_cases i <;> exact isClosed_closedSphericalCap _ _
    · ext x
      simp only [mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : 0 ≤ ⟪x.val, e₀.val⟫
      · refine ⟨0, ?_⟩
        change x ∈ H_pos
        rwa [mem_closedSphericalCap, Real.cos_pi_div_two]
      · refine ⟨1, ?_⟩
        change x ∈ H_neg
        rw [mem_closedSphericalCap, Real.cos_pi_div_two, show e₀_neg.val = -e₀.val from rfl,
          inner_neg_right]
        linarith
    · intro i
      have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      fin_cases i
      · change (sphereProbMeasure d).real H_pos = ((2 : ℕ) : ℝ)⁻¹
        rw [sphereProbMeasure_def,
          uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) e₀ hpi2]
        simpa using h_half
      · change (sphereProbMeasure d).real H_neg = ((2 : ℕ) : ℝ)⁻¹
        rw [sphereProbMeasure_def,
          uniformSphereMeasure_real_closedSphericalCap (d := d + 1) (by omega) e₀_neg hpi2]
        simpa using h_half

/-- Negative witness: repeating `Set.univ` twice is not an area-regular $2$-cell partition of
$S^d$. -/
theorem exists_not_isAreaRegularPartition (d : ℕ) :
    ∃ R : Fin 2 → Set (UnitSphere d), ¬ IsAreaRegularPartition d 2 R := by
  refine ⟨fun _ ↦ Set.univ, fun h ↦ ?_⟩
  have hm := h.measureReal_eq 0
  simp at hm

/-- **Point-Augmentation of Area-Regular Partitions**: adjoining one point $z_i \in S^d$ at
geodesic distance at most $\rho$ from some point of $R_i$ to each cell $R_i$ of an area-regular
partition ($d \ge 1$) produces an area-regular partition $R'_i = R_i \cup \{z_i\}$ with
$z_i \in R'_i$ and $\|\mathcal{R}'\| \le \|\mathcal{R}\| + \rho$. -/
theorem IsAreaRegularPartition.insert_points {d N : ℕ} (hd : 1 ≤ d)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R)
    (z : Fin N → UnitSphere d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdist : ∀ i : Fin N, ∃ w ∈ R i, sphericalDist w (z i) ≤ ρ) :
    IsAreaRegularPartition d N (fun i ↦ insert (z i) (R i)) ∧
      (∀ i : Fin N, z i ∈ insert (z i) (R i)) ∧
      partitionNorm (fun i ↦ insert (z i) (R i)) ≤ partitionNorm R + ρ := by
  have hN : 1 ≤ N := hR.one_le
  have hpart : IsAreaRegularPartition d N (fun i ↦ insert (z i) (R i)) := by
    refine isAreaRegularPartition_of_closed_cover_measureReal hN
      (fun i ↦ isClosed_singleton.union (hR.isClosed_cell i)) ?_ ?_
    · ext x
      simp only [mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, R i := by rw [hR.iUnion_eq_univ]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, Set.mem_insert_of_mem (z i) hi⟩
    · intro i
      have hsing : (sphereProbMeasure d).real {z i} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
          (sphereProbMeasure_singleton_eq_zero hd (z i))
      have hle1 : (sphereProbMeasure d).real (R i) ≤
          (sphereProbMeasure d).real (insert (z i) (R i)) :=
        measureReal_mono (Set.subset_insert (z i) (R i))
      have hle2 : (sphereProbMeasure d).real (insert (z i) (R i)) ≤
          (sphereProbMeasure d).real (R i) := by
        rw [Set.insert_eq]
        exact (measureReal_union_le _ _).trans (by rw [hsing, zero_add])
      rw [le_antisymm hle2 hle1, hR.measureReal_eq i]
  refine ⟨hpart, fun i ↦ Set.mem_insert (z i) (R i), ?_⟩
  rw [partitionNorm_le_iff hN]
  intro i
  obtain ⟨w, hw_mem, hw_dist⟩ := hdist i
  refine cellGeodesicDiam_le_of_forall_le
    (add_nonneg (partitionNorm_nonneg R) hρ) fun a ha b hb ↦ ?_
  rcases Set.mem_insert_iff.mp ha with rfl | haR <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hbR
  · rw [sphericalDist_self]
    exact add_nonneg (partitionNorm_nonneg R) hρ
  · calc sphericalDist (z i) b
        ≤ sphericalDist (z i) w + sphericalDist w b := sphericalDist_triangle _ _ _
      _ = sphericalDist w (z i) + sphericalDist w b := by rw [sphericalDist_comm (z i) w]
      _ ≤ ρ + partitionNorm R :=
          add_le_add hw_dist (sphericalDist_le_partitionNorm R hw_mem hbR)
      _ = partitionNorm R + ρ := add_comm _ _
  · calc sphericalDist a (z i)
        ≤ sphericalDist a w + sphericalDist w (z i) := sphericalDist_triangle _ _ _
      _ ≤ partitionNorm R + ρ :=
          add_le_add (sphericalDist_le_partitionNorm R haR hw_mem) hw_dist
  · exact (sphericalDist_le_partitionNorm R haR hbR).trans
      (le_add_of_nonneg_right hρ)

/-! ### 2. Base Case $d = 1$: Equal-Arc Partitions on $S^1$ -/

private def circleParam (θ : ℝ) : UnitSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], mem_sphere_zero_iff_norm.mpr <| by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩

private lemma continuous_circleParam : Continuous circleParam := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i <;> dsimp <;> fun_prop

private def planarRotLIE (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2
      ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]
    invFun := fun v ↦ WithLp.toLp 2
      ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1]
    left_inv := fun v ↦ by
      ext i; fin_cases i <;> dsimp
      · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
      · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
    right_inv := fun v ↦ by
      ext i; fin_cases i <;> dsimp
      · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
      · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
    map_add' := fun u v ↦ by ext i; fin_cases i <;> dsimp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> dsimp [RingHom.id_apply] <;> ring
    norm_map' := fun v ↦ by
      change ‖WithLp.toLp 2 ![Real.cos φ * v 0 - Real.sin φ * v 1,
        Real.sin φ * v 0 + Real.cos φ * v 1]‖ = ‖v‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      congr 1
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ }

private lemma planarRotLIE_circleParam (φ θ : ℝ) :
    planarRotLIE φ (circleParam θ).val = (circleParam (θ + φ)).val := by
  ext i
  fin_cases i <;> dsimp [planarRotLIE, circleParam]
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring

private lemma circleParam_surjective_Icc :
    ∀ x : UnitSphere 1, ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circleParam θ = x := by
  intro x
  have hx_norm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hx_norm
  simp only [Real.norm_eq_abs, sq_abs] at hx_norm
  have hsq : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    have hnn : 0 ≤ x.val 0 ^ 2 + x.val 1 ^ 2 := by positivity
    nlinarith [Real.sq_sqrt hnn]
  have hx0_le : -1 ≤ x.val 0 ∧ x.val 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x.val 1)]
  set α := Real.arccos (x.val 0)
  have hα_mem : α ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_α : Real.cos α = x.val 0 := Real.cos_arccos hx0_le.1 hx0_le.2
  have hsin_sq : Real.sin α ^ 2 = x.val 1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα_mem
  by_cases hx1 : 0 ≤ x.val 1
  · have hsin_eq : Real.sin α = x.val 1 := by nlinarith
    refine ⟨α, ⟨hα_mem.1, by linarith [hα_mem.2, Real.pi_pos]⟩, ?_⟩
    ext i; fin_cases i <;> simp [circleParam, hcos_α, hsin_eq]
  · push Not at hx1
    have hsin_eq : Real.sin α = -x.val 1 := by nlinarith
    refine ⟨2 * Real.pi - α, ⟨by linarith [hα_mem.2, Real.pi_pos], by linarith [hα_mem.1]⟩, ?_⟩
    ext i; fin_cases i
    · dsimp [circleParam]
      rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg,
        hcos_α]
    · dsimp [circleParam]
      rw [show 2 * Real.pi - α = -α + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg,
        hsin_eq, neg_neg]

private lemma circleArc_zero_eq_closedSphericalCap {N : ℕ} (hN2 : 2 ≤ N) :
    let r := Real.pi / (N : ℝ)
    circleParam '' Set.Icc 0 (2 * Real.pi * 1 / (N : ℝ)) =
      closedSphericalCap (circleParam r).val (Real.cos r) := by
  intro r
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hr_pos : 0 < r := div_pos Real.pi_pos hN_pos
  have hr_le_pi2 : r ≤ Real.pi / 2 := by
    dsimp only [r]
    rw [div_le_div_iff₀ hN_pos two_pos]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith [Real.pi_pos]
  have hr_mem : r ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hr_pos.le, by linarith [Real.pi_pos]⟩
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h2r : 2 * Real.pi * 1 / (N : ℝ) = 2 * r := by dsimp only [r]; ring
    rw [h2r] at hθ
    rw [mem_closedSphericalCap, real_inner_comm]
    have hin : ⟪(circleParam r).val, (circleParam θ).val⟫ = Real.cos (|θ - r|) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [circleParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial]
      rw [Real.cos_abs, ← Real.cos_sub]
    rw [hin]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hr_le_pi2]⟩
      hr_mem (by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2])
  · intro hx_cap
    rw [mem_closedSphericalCap, real_inner_comm] at hx_cap
    let y_vec := planarRotLIE (-r) x.val
    have hy_sphere : y_vec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.property
    obtain ⟨ψ, hψ, hy_eq⟩ := circleParam_surjective_Icc ⟨y_vec, hy_sphere⟩
    have hy0 : Real.cos ψ = ⟪(circleParam r).val, x.val⟫ := by
      have h0 : (circleParam ψ).val 0 = y_vec 0 := congrArg (fun z : UnitSphere 1 ↦ z.val 0) hy_eq
      have h0_lhs : (circleParam ψ).val 0 = Real.cos ψ := rfl
      have h0_rhs : y_vec 0 = Real.cos r * x.val 0 + Real.sin r * x.val 1 := by
        change (planarRotLIE (-r) x.val) 0 = _
        dsimp [planarRotLIE]
        rw [Real.cos_neg, Real.sin_neg]
        ring
      rw [h0_lhs, h0_rhs] at h0
      rw [h0, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [circleParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial]
      ring
    have hcos_ge : Real.cos r ≤ Real.cos ψ := by linarith
    have hinv_x : planarRotLIE r y_vec = x.val := by
      dsimp only [y_vec]
      ext j; fin_cases j <;> dsimp [planarRotLIE] <;> simp only [Real.cos_neg, Real.sin_neg]
      · linear_combination (x.val 0) * Real.cos_sq_add_sin_sq r
      · linear_combination (x.val 1) * Real.cos_sq_add_sin_sq r
    by_cases hψ_pi : ψ ≤ Real.pi
    · have hψ_le_r : ψ ≤ r := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hcos_ge (Real.strictAntiOn_cos hr_mem ⟨hψ.1, hψ_pi⟩ hgt)
      have h2r : 2 * Real.pi * 1 / (N : ℝ) = 2 * r := by dsimp only [r]; ring
      refine ⟨ψ + r, ⟨by linarith [hψ.1], by linarith [h2r, hψ_le_r]⟩, ?_⟩
      ext1
      rw [← planarRotLIE_circleParam r ψ, show (circleParam ψ).val = y_vec from
        congrArg Subtype.val hy_eq, hinv_x]
    · push Not at hψ_pi
      set ψ' := 2 * Real.pi - ψ
      have hψ'_mem : ψ' ∈ Set.Icc 0 Real.pi := ⟨by linarith [hψ.2], by linarith [hψ_pi]⟩
      have hcos_ψ' : Real.cos ψ' = Real.cos ψ := by
        dsimp only [ψ']
        rw [show 2 * Real.pi - ψ = -ψ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
      have hψ'_le_r : ψ' ≤ r := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge (hcos_ψ' ▸ hcos_ge) (Real.strictAntiOn_cos hr_mem hψ'_mem hgt)
      have h2r : 2 * Real.pi * 1 / (N : ℝ) = 2 * r := by dsimp only [r]; ring
      refine ⟨r - ψ', ⟨by linarith, by linarith [h2r, hψ'_mem.1, hr_pos]⟩, ?_⟩
      ext1
      have hper : (circleParam (r - ψ')).val = (circleParam (ψ + r)).val := by
        ext j; fin_cases j <;> dsimp [circleParam, ψ']
        · rw [show r - (2 * Real.pi - ψ) = (ψ + r) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
        · rw [show r - (2 * Real.pi - ψ) = (ψ + r) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
      rw [hper, ← planarRotLIE_circleParam r ψ, show (circleParam ψ).val = y_vec from
        congrArg Subtype.val hy_eq, hinv_x]

/-- **Equal-Arc Area-Regular Partition of $S^1$**: for every $N \ge 1$, $S^1$ admits an $N$-cell
area-regular partition of geodesic norm at most $\sqrt{2}\,\pi^2\,N^{-1}$. -/
theorem exists_areaRegularPartition_dim_one :
    ∃ B₁ > 0, ∀ N : ℕ, 1 ≤ N →
      ∃ R : Fin N → Set (UnitSphere 1),
        IsAreaRegularPartition 1 N R ∧
          partitionNorm R ≤ B₁ * (N : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) := by
  refine ⟨Real.sqrt 2 * Real.pi ^ 2, by positivity, fun N hN ↦ ?_⟩
  let R : Fin N → Set (UnitSphere 1) := fun i ↦
    circleParam '' Set.Icc (2 * Real.pi * (i : ℝ) / (N : ℝ))
      (2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hclosed : ∀ i, IsClosed (R i) := fun _ ↦
    (isCompact_Icc.image continuous_circleParam).isClosed
  have hcover : ⋃ i, R i = Set.univ := by
    ext x
    simp only [mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨θ, hθ, rfl⟩ := circleParam_surjective_Icc x
    by_cases hθ_end : θ = 2 * Real.pi
    · refine ⟨⟨N - 1, by omega⟩, 2 * Real.pi, ?_, by rw [hθ_end]⟩
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      refine ⟨?_, by rw [hcast, mul_div_cancel_right₀ _ hN_pos.ne']⟩
      rw [div_le_iff₀ hN_pos]
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      nlinarith [Real.pi_pos]
    · have hθ_lt : θ < 2 * Real.pi := lt_of_le_of_ne hθ.2 hθ_end
      set k : ℕ := ⌊θ * (N : ℝ) / (2 * Real.pi)⌋₊
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hk_lt : k < N := by
        rw [Nat.floor_lt (div_nonneg (mul_nonneg hθ.1 hN_pos.le) h2pi_pos.le)]
        rw [div_lt_iff₀ h2pi_pos]; nlinarith
      refine ⟨⟨k, hk_lt⟩, θ, ⟨?_, ?_⟩, rfl⟩
      · have hfl := Nat.floor_le (div_nonneg (mul_nonneg hθ.1 hN_pos.le) h2pi_pos.le)
        rw [le_div_iff₀ h2pi_pos] at hfl; rw [div_le_iff₀ hN_pos]; linarith
      · have hfl := (Nat.lt_floor_add_one (θ * (N : ℝ) / (2 * Real.pi))).le
        rw [div_le_iff₀ h2pi_pos] at hfl; rw [le_div_iff₀ hN_pos]; linarith
  have hmeas : ∀ i : Fin N, (sphereProbMeasure 1).real (R i) = (N : ℝ)⁻¹ := by
    by_cases hN1 : N = 1
    · intro i
      subst hN1
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have hR0_univ : R 0 = Set.univ := by rw [← hcover]; ext x; simp [Fin.exists_fin_one]
      simp [hR0_univ]
    · have hN2 : 2 ≤ N := by omega
      set r := Real.pi / (N : ℝ)
      have hr_pos : 0 < r := div_pos Real.pi_pos hN_pos
      have hr_mem : r ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hr_pos.le, by
        dsimp only [r]; rw [div_le_iff₀ hN_pos]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        nlinarith [Real.pi_pos]⟩
      let i₀ : Fin N := ⟨0, by omega⟩
      have hR0_eq : R i₀ = closedSphericalCap (circleParam r).val (Real.cos r) := by
        simpa [R, i₀] using circleArc_zero_eq_closedSphericalCap hN2
      have hmeas_R0 : (sphereProbMeasure 1).real (R i₀) = (N : ℝ)⁻¹ := by
        rw [hR0_eq, sphereProbMeasure_def,
          uniformSphereMeasure_real_closedSphericalCap (d := 2) le_rfl (circleParam r) hr_mem,
          sphereZonalNormConst_two]
        simp only [Nat.sub_self, pow_zero, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_one, r]
        field_simp [Real.pi_pos.ne']
      intro i
      set φ := 2 * Real.pi * (i : ℝ) / (N : ℝ)
      let rotS : UnitSphere 1 → UnitSphere 1 := fun x ↦
        ⟨planarRotLIE φ x.val, mem_sphere_zero_iff_norm.mpr <| by
          rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property⟩
      have hbij : Function.Bijective rotS :=
        ⟨fun a b hab ↦ Subtype.ext ((planarRotLIE φ).injective (congrArg Subtype.val hab)),
          fun y ↦ ⟨⟨(planarRotLIE φ).symm y.val, mem_sphere_zero_iff_norm.mpr <| by
            rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp y.property⟩,
            Subtype.ext ((planarRotLIE φ).apply_symm_apply y.val)⟩⟩
      have himg : rotS '' (R i₀) = R i := by
        ext y
        simp only [R, i₀, mem_image, Nat.cast_zero, mul_zero, zero_div, zero_add]
        constructor
        · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
          refine ⟨θ + φ, ⟨by linarith [hθ.1], ?_⟩, Subtype.ext (planarRotLIE_circleParam φ θ).symm⟩
          have hup : 2 * Real.pi * 1 / (N : ℝ) + φ = 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) := by
            dsimp only [φ]; ring
          linarith [hθ.2]
        · rintro ⟨θ, hθ, rfl⟩
          refine ⟨circleParam (θ - φ), ⟨θ - φ, ⟨by linarith [hθ.1], ?_⟩, rfl⟩, ?_⟩
          · have hup : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) - φ =
                2 * Real.pi * 1 / (N : ℝ) := by dsimp only [φ]; ring
            linarith [hθ.2]
          · refine Subtype.ext ?_
            change planarRotLIE φ (circleParam (θ - φ)).val = (circleParam θ).val
            rw [planarRotLIE_circleParam, sub_add_cancel]
      have hrot_pre : rotS ⁻¹' (R i) = R i₀ := by rw [← himg, hbij.injective.preimage_image]
      have hmap : (sphereProbMeasure 1).map rotS = sphereProbMeasure 1 := by
        rw [sphereProbMeasure_def]; exact (planarRotLIE φ).map_uniformSphereMeasure
      have hmeas_rot : sphereProbMeasure 1 (R i) = sphereProbMeasure 1 (R i₀) := by
        calc sphereProbMeasure 1 (R i)
            = ((sphereProbMeasure 1).map rotS) (R i) := by rw [hmap]
          _ = sphereProbMeasure 1 (rotS ⁻¹' (R i)) :=
              Measure.map_apply (Continuous.measurable (Continuous.subtype_mk
                ((planarRotLIE φ).continuous.comp continuous_subtypeVal) _))
                (hclosed i).measurableSet
          _ = sphereProbMeasure 1 (R i₀) := by rw [hrot_pre]
      simp only [Measure.real, hmeas_rot] at hmeas_R0 ⊢
      exact hmeas_R0
  refine ⟨R, isAreaRegularPartition_of_closed_cover_measureReal hN hclosed hcover hmeas, ?_⟩
  rw [partitionNorm_le_iff hN]
  intro i
  refine cellGeodesicDiam_le_of_forall_le (by positivity) ?_
  rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩
  have hdiff_le : |θ₁ - θ₂| ≤ 2 * Real.pi / (N : ℝ) := by
    rw [abs_le]
    have hlen : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) -
        2 * Real.pi * (i : ℝ) / (N : ℝ) = 2 * Real.pi / (N : ℝ) := by ring
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hnorm_le : ‖(circleParam θ₁).val - (circleParam θ₂).val‖ ≤
      Real.sqrt 2 * (2 * Real.pi / (N : ℝ)) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [circleParam, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hc_sq : |Real.cos θ₁ - Real.cos θ₂| ^ 2 ≤ (2 * Real.pi / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_cos_sub_cos_le θ₁ θ₂).trans hdiff_le) 2
    have hs_sq : |Real.sin θ₁ - Real.sin θ₂| ^ 2 ≤ (2 * Real.pi / (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_sin_sub_sin_le θ₁ θ₂).trans hdiff_le) 2
    linarith
  have hgeo := (sphericalDist_le_pi_div_two_mul_norm_sub (circleParam θ₁) (circleParam θ₂)).trans
    (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
  rw [div_one, Real.rpow_neg_one]
  calc sphericalDist (circleParam θ₁) (circleParam θ₂)
      ≤ Real.pi / 2 * (Real.sqrt 2 * (2 * Real.pi / (N : ℝ))) := hgeo
    _ = Real.sqrt 2 * Real.pi ^ 2 * (N : ℝ)⁻¹ := by ring

/-- For any area-regular partition $\mathcal{R} = \{R_1, \dots, R_N\}$ of $S^d$ and any continuous
function $f \colon S^d \to \mathbb{R}$, the sum of the cell integrals $\int_{R_i} f\,d\mu_d$ equals
$\int_{S^d} f\,d\mu_d$. -/
theorem IsAreaRegularPartition.sum_setIntegral_eq {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) {f : UnitSphere d → ℝ} (hf : Continuous f) :
    (∑ i : Fin N, ∫ x in R i, f x ∂(sphereProbMeasure d)) =
      ∫ x, f x ∂(sphereProbMeasure d) := by
  have hf_int : Integrable f (sphereProbMeasure d) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfin : ∀ t : Finset (Fin N),
      (∑ i ∈ t, ∫ x in R i, f x ∂(sphereProbMeasure d)) =
        ∫ x in (⋃ i ∈ t, R i), f x ∂(sphereProbMeasure d) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      have hae : AEDisjoint (sphereProbMeasure d) (R i) (⋃ j ∈ t, R j) := by
        change sphereProbMeasure d (R i ∩ ⋃ j ∈ t, R j) = 0
        have hsub : (R i ∩ ⋃ j ∈ t, R j) ⊆ ⋃ j ∈ (t : Set (Fin N)), (R i ∩ R j) := by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe] at hx ⊢
          rcases hx with ⟨hxi, j, hj, hxj⟩
          exact ⟨j, hj, hxi, hxj⟩
        exact measure_mono_null hsub ((measure_biUnion_null_iff t.countable_toSet).mpr
          fun j hj ↦ hR.inter_measure_zero fun hij ↦ hi (hij ▸ hj))
      have hmeas_t : MeasurableSet (⋃ j ∈ t, R j) :=
        MeasurableSet.biUnion t.countable_toSet fun j _ ↦ (hR.isClosed_cell j).measurableSet
      have hunion_ins : (⋃ j ∈ insert i t, R j) = R i ∪ ⋃ j ∈ t, R j := by ext x; simp
      rw [Finset.sum_insert hi, ih, hunion_ins,
        setIntegral_union₀ hae hmeas_t.nullMeasurableSet hf_int.integrableOn hf_int.integrableOn]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin N)), R i) = Set.univ := by
    simpa using hR.iUnion_eq_univ
  rw [hfin Finset.univ, huniv, setIntegral_univ]

end Quadrature

end
