module

public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction

import PaperLib.NumericalAnalysis.ScatteredData.MadychNelson
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Box Fill Distance, Madych–Nelson Norming Bounds, and Box Local Polynomial Reproduction

This module develops axis-aligned hypercube geometry, the box fill distance, the Madych–Nelson
multivariate polynomial subcube norming bound, its elementary base cases and sharpness
counterexamples, and global and local polynomial reproduction on hypercubes in
`EuclideanSpace ℝ (Fin d)`:

1. **Axis-aligned hypercubes, uniform subcubes, and box fill distance (`Metric`)**: closed
   axis-aligned hypercubes `Metric.euclideanBox`, closedness, boundedness, compactness, convexity,
   nonempty interior, uniform subcube partitions `Metric.euclideanSubcube`, the box fill distance
   `Metric.boxFillDistance`, monotonicity, boundedness, positive homogeneous scaling, and the
   subcube-occupancy theorem `Metric.nonempty_inter_euclideanSubcube_of_boxFillDistance_le`.
2. **Madych–Nelson dimensional sequence and polynomial subcube norming bound (`RadialBasis`)**:
   the dimensional recurrence sequence `RadialBasis.madychGamma`, the Madych–Nelson subcube
   polynomial norming bound `RadialBasis.madych_nelson_box_poly_bound`, direct elementary proofs
   for degree `0` in arbitrary dimension (`RadialBasis.madych_nelson_box_poly_bound_degree_zero`)
   and univariate degree `1` (`RadialBasis.madych_nelson_box_poly_bound_dim_one_degree_one`), and
   the empty-subcube sharpness counterexample
   (`RadialBasis.exists_not_madych_nelson_box_poly_bound_of_empty_subcube`).
3. **Box norming sets and global and local polynomial reproduction (`RadialBasis`)**: the discrete
   norming-family property `RadialBasis.isNormingOn_euclideanPolySubspace_of_boxFillDistance_le`,
   injectivity of the nodal sampling operator
   `RadialBasis.eq_of_eqOn_range_of_boxFillDistance_le`, global box polynomial reproduction
   `RadialBasis.exists_globalBoxPolyReproduction_of_boxFillDistance_le`, and local hypercube
   polynomial reproduction `RadialBasis.exists_localBoxPolyReproduction_of_boxFillDistance_le`.

## Main declarations

* `Metric.euclideanBox`, `Metric.euclideanBox_def`, `Metric.mem_euclideanBox_iff`,
  `Metric.self_mem_euclideanBox`, `Metric.euclideanBox_zero_one_eq`, `Metric.isClosed_euclideanBox`,
  `Metric.isBounded_euclideanBox`, `Metric.isCompact_euclideanBox`, `Metric.convex_euclideanBox`,
  `Metric.nonempty_euclideanBox`, `Metric.nonempty_interior_euclideanBox`,
  `Metric.abs_sub_apply_le_of_mem_euclideanBox`, `Metric.norm_sub_le_of_mem_euclideanBox`.
* `Metric.euclideanSubcube`, `Metric.euclideanSubcube_def`, `Metric.mem_euclideanSubcube_iff`,
  `Metric.euclideanSubcube_eq_euclideanBox`, `Metric.euclideanSubcube_subset_euclideanBox`,
  `Metric.isCompact_euclideanSubcube`, `Metric.convex_euclideanSubcube`,
  `Metric.nonempty_euclideanSubcube`, `Metric.iUnion_euclideanSubcube_eq_euclideanBox`.
* `Metric.boxFillDistance`, `Metric.boxFillDistance_def`, `Metric.boxFillDistance_nonneg`,
  `Metric.bddAbove_boxFillDistance_set_of_subset_euclideanBox`,
  `Metric.boxFillDistance_le_of_subset_euclideanBox`,
  `Metric.le_boxFillDistance_of_subset_of_disjoint`, `Metric.boxFillDistance_mono_right`,
  `Metric.boxFillDistance_anti_left`, `Metric.boxFillDistance_smul`,
  `Metric.nonempty_inter_euclideanSubcube_of_boxFillDistance_le`,
  `Metric.nonempty_inter_euclideanSubcube_range_of_boxFillDistance_le`.
* `RadialBasis.madychGamma`, `RadialBasis.madychGamma_zero`, `RadialBasis.madychGamma_one`,
  `RadialBasis.madychGamma_succ`, `RadialBasis.madychGamma_eq_of_pos`,
  `RadialBasis.two_le_madychGamma`, `RadialBasis.madychGamma_pos`.
* `RadialBasis.madych_nelson_box_poly_bound`,
  `RadialBasis.madych_nelson_box_poly_bound_degree_zero`,
  `RadialBasis.madych_nelson_box_poly_bound_dim_one_degree_one`,
  `RadialBasis.exists_not_madych_nelson_box_poly_bound_of_empty_subcube`.
* `RadialBasis.isNormingOn_euclideanPolySubspace_of_boxFillDistance_le`,
  `RadialBasis.eq_of_eqOn_range_of_boxFillDistance_le`,
  `RadialBasis.exists_globalBoxPolyReproduction_of_boxFillDistance_le`,
  `RadialBasis.exists_localBoxPolyReproduction_of_boxFillDistance_le`.

## References

* Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, Steven A. Niederer,
  *Probabilistic Richardson Extrapolation*, arXiv:2401.07562 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Set Function Filter
open scoped Topology

/-! ### 1. Axis-Aligned Hypercubes, Subcubes, and Box Fill Distance -/

namespace Metric

/-- The closed axis-aligned hypercube $Q(a, \lambda) = [a, a + \lambda \mathbf{1}]$ in
`EuclideanSpace ℝ (Fin d)` with lower corner `a` and side length `lam`. -/
def euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Icc (a i) (a i + lam)}

/-- Definitional unfolding of `Metric.euclideanBox`. -/
theorem euclideanBox_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    euclideanBox a lam = {y | ∀ i : Fin d, y i ∈ Set.Icc (a i) (a i + lam)} :=
  rfl

@[simp, grind =]
theorem mem_euclideanBox_iff {d : ℕ} {a y : EuclideanSpace ℝ (Fin d)} {lam : ℝ} :
    y ∈ euclideanBox a lam ↔ ∀ i : Fin d, y i ∈ Set.Icc (a i) (a i + lam) :=
  Iff.rfl

/-- For nonnegative side length `0 ≤ lam`, the lower corner `a` belongs to `euclideanBox a lam`. -/
theorem self_mem_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 ≤ lam) :
    a ∈ euclideanBox a lam :=
  fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hlam⟩

/-- The unit hypercube `euclideanBox 0 1` coincides with `[0, 1]^d`. -/
theorem euclideanBox_zero_one_eq (d : ℕ) :
    euclideanBox (0 : EuclideanSpace ℝ (Fin d)) 1 =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
  ext x; simp

/-- Every axis-aligned hypercube `euclideanBox a lam` is closed. -/
theorem isClosed_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsClosed (euclideanBox a lam) := by
  rw [show euclideanBox a lam =
      ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (a i) (a i + lam) by
    ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Coordinatewise distance bound on `euclideanBox a lam`. -/
theorem abs_sub_apply_le_of_mem_euclideanBox {d : ℕ} {a x z : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hx : x ∈ euclideanBox a lam) (hz : z ∈ euclideanBox a lam) (i : Fin d) :
    |x i - z i| ≤ lam :=
  abs_sub_le_iff.mpr ⟨by linarith [(hx i).2, (hz i).1], by linarith [(hx i).1, (hz i).2]⟩

/-- Euclidean norm diameter bound on `euclideanBox a lam`: any two points in `euclideanBox a lam`
are at Euclidean distance at most `Real.sqrt d * lam`. -/
theorem norm_sub_le_of_mem_euclideanBox {d : ℕ} {a x z : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hx : x ∈ euclideanBox a lam) (hz : z ∈ euclideanBox a lam) :
    ‖x - z‖ ≤ Real.sqrt d * lam := by
  by_cases hd0 : d = 0
  · subst hd0
    have hxz : x = z := by ext i; exact Fin.elim0 i
    rw [hxz, sub_self, norm_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul]
  · have : NeZero d := ⟨hd0⟩
    have hlam : 0 ≤ lam := by linarith [(hx 0).1, (hx 0).2]
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖(x - z) i‖ ^ 2 ≤ (d : ℝ) * lam ^ 2 := by
      calc ∑ i : Fin d, ‖(x - z) i‖ ^ 2
          ≤ ∑ _i : Fin d, lam ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have habs := abs_sub_apply_le_of_mem_euclideanBox hx hz i
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (d : ℝ) * lam ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ‖(x - z) i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * lam ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * lam := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hlam]

/-- Every axis-aligned hypercube `euclideanBox a lam` is bounded. -/
theorem isBounded_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Bornology.IsBounded (euclideanBox a lam) := by
  rw [Metric.isBounded_iff_subset_closedBall a]
  refine ⟨Real.sqrt d * |lam|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hx' : x ∈ euclideanBox a |lam| :=
    fun i ↦ ⟨(hx i).1, by linarith [(hx i).2, le_abs_self lam]⟩
  exact norm_sub_le_of_mem_euclideanBox hx' (self_mem_euclideanBox a (abs_nonneg lam))

/-- Every axis-aligned hypercube `euclideanBox a lam` is compact. -/
theorem isCompact_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsCompact (euclideanBox a lam) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_euclideanBox a lam)
    (isBounded_euclideanBox a lam)

/-- Every axis-aligned hypercube `euclideanBox a lam` is convex. -/
theorem convex_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Convex ℝ (euclideanBox a lam) :=
  fun _ hx _ hy _ _ hu hv huv i ↦ convex_Icc (a i) (a i + lam) (hx i) (hy i) hu hv huv

/-- For `0 ≤ lam`, `euclideanBox a lam` is nonempty. -/
theorem nonempty_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (euclideanBox a lam).Nonempty :=
  ⟨a, self_mem_euclideanBox a hlam⟩

/-- For `0 < lam`, `euclideanBox a lam` has nonempty interior. -/
theorem nonempty_interior_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) :
    (interior (euclideanBox a lam)).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (a i) (a i + lam)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hU_sub : U ⊆ euclideanBox a lam :=
    fun x hx i ↦ Set.Ioo_subset_Icc_self (by simpa using Set.mem_iInter.mp hx i)
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ a i + lam / 2), interior_maximal hU_sub hU_open ?_⟩
  simp only [U, mem_iInter, mem_preimage]; intro i
  change a i + lam / 2 ∈ Set.Ioo (a i) (a i + lam)
  constructor <;> linarith

/-- The `k`-th closed subcube $Q_{q, k}(a, \lambda)$ of `euclideanBox a lam` of side length
`lam / q` in a uniform $q^d$ partition. -/
def euclideanSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (q : ℕ)
    (k : Fin d → Fin q) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Icc (a i + (k i : ℝ) * (lam / (q : ℝ)))
    (a i + ((k i : ℝ) + 1) * (lam / (q : ℝ)))}

/-- Definitional unfolding of `Metric.euclideanSubcube`. -/
theorem euclideanSubcube_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (q : ℕ)
    (k : Fin d → Fin q) :
    euclideanSubcube a lam q k =
      {y | ∀ i : Fin d, y i ∈ Set.Icc (a i + (k i : ℝ) * (lam / (q : ℝ)))
        (a i + ((k i : ℝ) + 1) * (lam / (q : ℝ)))} :=
  rfl

@[simp, grind =]
theorem mem_euclideanSubcube_iff {d : ℕ} {a y : EuclideanSpace ℝ (Fin d)} {lam : ℝ} {q : ℕ}
    {k : Fin d → Fin q} :
    y ∈ euclideanSubcube a lam q k ↔
      ∀ i : Fin d, y i ∈ Set.Icc (a i + (k i : ℝ) * (lam / (q : ℝ)))
        (a i + ((k i : ℝ) + 1) * (lam / (q : ℝ))) :=
  Iff.rfl

/-- Representation of `Metric.euclideanSubcube` as an axis-aligned hypercube `Metric.euclideanBox`
of side length `lam / q`. -/
theorem euclideanSubcube_eq_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (q : ℕ) (k : Fin d → Fin q) :
    euclideanSubcube a lam q k =
      euclideanBox (WithLp.toLp 2 (fun i : Fin d ↦ a i + (k i : ℝ) * (lam / (q : ℝ))))
        (lam / (q : ℝ)) := by
  ext y
  simp only [mem_euclideanSubcube_iff, mem_euclideanBox_iff]
  refine forall_congr' fun i ↦ ?_
  have h : a i + (k i : ℝ) * (lam / (q : ℝ)) + lam / (q : ℝ) =
      a i + ((k i : ℝ) + 1) * (lam / (q : ℝ)) := by ring
  change y i ∈ Set.Icc _ _ ↔ y i ∈ Set.Icc (a i + (k i : ℝ) * (lam / (q : ℝ)))
    (a i + (k i : ℝ) * (lam / (q : ℝ)) + lam / (q : ℝ))
  rw [h]

/-- For `0 ≤ lam`, every subcube `euclideanSubcube a lam q k` is contained in
`euclideanBox a lam`. -/
theorem euclideanSubcube_subset_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 ≤ lam) (q : ℕ) (k : Fin d → Fin q) :
    euclideanSubcube a lam q k ⊆ euclideanBox a lam := by
  intro y hy i
  have hyi := hy i
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos (k i))
  have hδ : 0 ≤ lam / (q : ℝ) := div_nonneg hlam hq_pos.le
  have hk_nonneg : 0 ≤ (k i : ℝ) * (lam / (q : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hδ
  have hk_le : (k i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (k i).isLt
  have hup : ((k i : ℝ) + 1) * (lam / (q : ℝ)) ≤ lam :=
    (mul_le_mul_of_nonneg_right hk_le hδ).trans_eq (mul_div_cancel₀ lam hq_pos.ne')
  exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩

/-- Every subcube `euclideanSubcube a lam q k` is compact. -/
theorem isCompact_euclideanSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (q : ℕ)
    (k : Fin d → Fin q) :
    IsCompact (euclideanSubcube a lam q k) := by
  rw [euclideanSubcube_eq_euclideanBox]
  exact isCompact_euclideanBox _ _

/-- Every subcube `euclideanSubcube a lam q k` is convex. -/
theorem convex_euclideanSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (q : ℕ)
    (k : Fin d → Fin q) :
    Convex ℝ (euclideanSubcube a lam q k) := by
  rw [euclideanSubcube_eq_euclideanBox]
  exact convex_euclideanBox _ _

/-- For `0 ≤ lam`, every subcube `euclideanSubcube a lam q k` is nonempty. -/
theorem nonempty_euclideanSubcube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 ≤ lam) (q : ℕ) (k : Fin d → Fin q) :
    (euclideanSubcube a lam q k).Nonempty := by
  rw [euclideanSubcube_eq_euclideanBox]
  exact nonempty_euclideanBox _ (div_nonneg hlam (Nat.cast_nonneg q))

/-- For `0 ≤ lam` and `1 ≤ q`, the union of all `q^d` subcubes `euclideanSubcube a lam q k`
equals `euclideanBox a lam`. -/
theorem iUnion_euclideanSubcube_eq_euclideanBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) {q : ℕ} (hq : 1 ≤ q) :
    (⋃ k : Fin d → Fin q, euclideanSubcube a lam q k) = euclideanBox a lam := by
  refine Set.Subset.antisymm (Set.iUnion_subset (euclideanSubcube_subset_euclideanBox a hlam q)) ?_
  intro y hy
  rw [Set.mem_iUnion]
  have hq_pos : 0 < q := hq
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨fun _ ↦ ⟨0, hq_pos⟩, fun i ↦ ?_⟩
    have hyi := hy i
    have hyeq : y i = a i := le_antisymm (by linarith [hyi.2]) hyi.1
    simp [hyeq]
  · have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    set δ := lam / (q : ℝ)
    have hδ_pos : 0 < δ := div_pos hlam_pos hq_real_pos
    let k : Fin d → Fin q := fun i ↦
      ⟨min (Nat.floor ((y i - a i) / δ)) (q - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hq_pos Nat.one_pos)⟩
    refine ⟨k, fun i ↦ ?_⟩
    have hyi := hy i
    have hnonneg : 0 ≤ (y i - a i) / δ := div_nonneg (sub_nonneg.mpr hyi.1) hδ_pos.le
    have hle_q : (y i - a i) / δ ≤ (q : ℝ) := by
      rw [div_le_iff₀ hδ_pos]
      have : (q : ℝ) * δ = lam := mul_div_cancel₀ lam hq_real_pos.ne'
      linarith [hyi.2]
    set n := Nat.floor ((y i - a i) / δ)
    have hn_le : (n : ℝ) ≤ (y i - a i) / δ := Nat.floor_le hnonneg
    have hlt_n1 : (y i - a i) / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_le_q : n ≤ q := by exact_mod_cast hn_le.trans hle_q
    change a i + ((min n (q - 1) : ℕ) : ℝ) * δ ≤ y i ∧
      y i ≤ a i + (((min n (q - 1) : ℕ) : ℝ) + 1) * δ
    rcases le_or_gt n (q - 1) with hle | hgt
    · rw [Nat.min_eq_left hle]
      have h1 : (n : ℝ) * δ ≤ y i - a i := (le_div_iff₀ hδ_pos).mp hn_le
      have h2 : y i - a i ≤ ((n : ℝ) + 1) * δ := ((div_lt_iff₀ hδ_pos).mp hlt_n1).le
      exact ⟨by linarith, by linarith⟩
    · have hnq : (n : ℝ) = (q : ℝ) := by exact_mod_cast (by omega : n = q)
      rw [Nat.min_eq_right hgt.le, Nat.cast_sub hq, Nat.cast_one]
      have hyeq : (y i - a i) / δ = (q : ℝ) := le_antisymm hle_q (hnq ▸ hn_le)
      have hy_top : y i - a i = (q : ℝ) * δ := (div_eq_iff hδ_pos.ne').mp hyeq
      exact ⟨by linarith, by linarith⟩

/-- The box fill distance $\rho_{X, \Omega}$ of a point set `X` in a domain `Ω`: the supremum of
side lengths `ν ≥ 0` of closed axis-aligned hypercubes `euclideanBox x ν ⊆ Ω` disjoint from `X`. -/
noncomputable def boxFillDistance {d : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    euclideanBox x ν ⊆ Ω ∧ Disjoint X (euclideanBox x ν)}

/-- Definitional unfolding of `Metric.boxFillDistance`. -/
theorem boxFillDistance_def {d : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin d))) :
    boxFillDistance X Ω =
      sSup {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        euclideanBox x ν ⊆ Ω ∧ Disjoint X (euclideanBox x ν)} :=
  rfl

/-- `Metric.boxFillDistance` is always nonnegative. -/
theorem boxFillDistance_nonneg {d : ℕ} (X Ω : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ boxFillDistance X Ω :=
  Real.sSup_nonneg fun _ hν ↦ hν.1

/-- In dimension `d ≥ 1`, if `euclideanBox x ν ⊆ euclideanBox a lam` with `0 ≤ ν`, then
`ν ≤ lam`. -/
theorem le_of_euclideanBox_subset_euclideanBox {d : ℕ} [NeZero d]
    {x a : EuclideanSpace ℝ (Fin d)} {ν lam : ℝ} (hν : 0 ≤ ν)
    (hsub : euclideanBox x ν ⊆ euclideanBox a lam) :
    ν ≤ lam := by
  let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ x i + ν)
  have hx' : x' ∈ euclideanBox x ν := fun i ↦ ⟨le_add_of_nonneg_right hν, le_rfl⟩
  have hx0 := (hsub (self_mem_euclideanBox x hν)) 0
  have hx1 := (hsub hx') 0
  change a 0 ≤ x 0 + ν ∧ x 0 + ν ≤ a 0 + lam at hx1
  linarith [hx0.1, hx1.2]

/-- In dimension `d ≥ 1`, when `Ω ⊆ euclideanBox a lam`, the defining set of
`boxFillDistance X Ω` is bounded above by `lam`. -/
theorem bddAbove_boxFillDistance_set_of_subset_euclideanBox {d : ℕ} [NeZero d]
    {X Ω : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hΩ : Ω ⊆ euclideanBox a lam) :
    BddAbove {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      euclideanBox x ν ⊆ Ω ∧ Disjoint X (euclideanBox x ν)} := by
  refine ⟨lam, ?_⟩
  rintro ν ⟨hν, x, hxΩ, -⟩
  exact le_of_euclideanBox_subset_euclideanBox hν (hxΩ.trans hΩ)

/-- In dimension `d ≥ 1`, if `Ω ⊆ euclideanBox a lam` with `0 ≤ lam`, then
`boxFillDistance X Ω ≤ lam`. -/
theorem boxFillDistance_le_of_subset_euclideanBox {d : ℕ} [NeZero d]
    {X Ω : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hΩ : Ω ⊆ euclideanBox a lam) (hlam : 0 ≤ lam) :
    boxFillDistance X Ω ≤ lam := by
  refine Real.sSup_le ?_ hlam
  rintro ν ⟨hν, x, hxΩ, -⟩
  exact le_of_euclideanBox_subset_euclideanBox hν (hxΩ.trans hΩ)

/-- Any closed box `euclideanBox x ν ⊆ Ω` (`0 ≤ ν`) disjoint from `X` provides a lower bound
`ν ≤ boxFillDistance X Ω` whenever the defining set is bounded above. -/
theorem le_boxFillDistance_of_subset_of_disjoint {d : ℕ}
    {X Ω : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {ν : ℝ}
    (hν : 0 ≤ ν) (hxΩ : euclideanBox x ν ⊆ Ω) (hdisj : Disjoint X (euclideanBox x ν))
    (hbdd : BddAbove {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      euclideanBox x ν ⊆ Ω ∧ Disjoint X (euclideanBox x ν)}) :
    ν ≤ boxFillDistance X Ω :=
  le_csSup hbdd ⟨hν, x, hxΩ, hdisj⟩

/-- Monotonicity of `Metric.boxFillDistance` in the domain `Ω`. -/
theorem boxFillDistance_mono_right {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω₁ ⊆ Ω₂)
    (hbdd : BddAbove {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      euclideanBox x ν ⊆ Ω₂ ∧ Disjoint X (euclideanBox x ν)}) :
    boxFillDistance X Ω₁ ≤ boxFillDistance X Ω₂ := by
  refine Real.sSup_le ?_ (boxFillDistance_nonneg X Ω₂)
  rintro ν ⟨hν, x, hxΩ₁, hdisj⟩
  exact le_csSup hbdd ⟨hν, x, hxΩ₁.trans hΩ, hdisj⟩

/-- Antitonicity of `Metric.boxFillDistance` in the point set `X`. -/
theorem boxFillDistance_anti_left {d : ℕ} {X₁ X₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X₁ ⊆ X₂) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hbdd : BddAbove {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      euclideanBox x ν ⊆ Ω ∧ Disjoint X₁ (euclideanBox x ν)}) :
    boxFillDistance X₂ Ω ≤ boxFillDistance X₁ Ω := by
  refine Real.sSup_le ?_ (boxFillDistance_nonneg X₁ Ω)
  rintro ν ⟨hν, x, hxΩ, hdisj⟩
  exact le_csSup hbdd ⟨hν, x, hxΩ, hdisj.mono_left hX⟩

private lemma image_smul_euclideanBox {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) (ν : ℝ) :
    (h • ·) '' euclideanBox x ν = euclideanBox (h • x) (h * ν) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    change h * x i ≤ h * y i ∧ h * y i ≤ h * x i + h * ν
    exact ⟨mul_le_mul_of_nonneg_left hyi.1 hh.le,
      (mul_le_mul_of_nonneg_left hyi.2 hh.le).trans_eq (mul_add h (x i) ν)⟩
  · intro hz
    refine ⟨h⁻¹ • z, fun i ↦ ?_, smul_inv_smul₀ hh.ne' z⟩
    have hzi1 : h * x i ≤ z i := (hz i).1
    have hzi2 : z i ≤ h * (x i + ν) := ((hz i).2).trans_eq (mul_add h (x i) ν).symm
    change x i ≤ h⁻¹ * z i ∧ h⁻¹ * z i ≤ x i + ν
    exact ⟨(le_inv_mul_iff₀ hh).mpr hzi1, (inv_mul_le_iff₀ hh).mpr hzi2⟩

private lemma sSup_image_mul_pos {h : ℝ} (hh : 0 < h) (S : Set ℝ) :
    sSup ((fun ν ↦ h * ν) '' S) = h * sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · by_cases hbdd : BddAbove S
    · have hbdd_img : BddAbove ((fun ν ↦ h * ν) '' S) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨h * M, by rintro _ ⟨ν, hν, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hν) hh.le⟩
      refine le_antisymm (csSup_le (hS.image _) ?_) ?_
      · rintro _ ⟨ν, hν, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hν) hh.le
      · rw [← le_inv_mul_iff₀ hh]
        refine csSup_le hS fun ν hν ↦ (le_inv_mul_iff₀ hh).mpr ?_
        exact le_csSup hbdd_img ⟨ν, hν, rfl⟩
    · have hnot_bdd_img : ¬ BddAbove ((fun ν ↦ h * ν) '' S) := fun ⟨M, hM⟩ ↦
        hbdd ⟨h⁻¹ * M, fun ν hν ↦ (le_inv_mul_iff₀ hh).mpr (hM ⟨ν, hν, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot_bdd_img, mul_zero]

/-- Positive homogeneous scaling of `Metric.boxFillDistance`: for `0 < h`,
`boxFillDistance ((h • ·) '' X) ((h • ·) '' Ω) = h * boxFillDistance X Ω`. -/
theorem boxFillDistance_smul {d : ℕ} {h : ℝ} (hh : 0 < h)
    (X Ω : Set (EuclideanSpace ℝ (Fin d))) :
    boxFillDistance ((h • ·) '' X) ((h • ·) '' Ω) = h * boxFillDistance X Ω := by
  have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin d) ↦ h • y) :=
    smul_right_injective _ hh.ne'
  have hset : {μ : ℝ | 0 ≤ μ ∧ ∃ y : EuclideanSpace ℝ (Fin d),
      euclideanBox y μ ⊆ (h • ·) '' Ω ∧ Disjoint ((h • ·) '' X) (euclideanBox y μ)} =
    (fun ν ↦ h * ν) '' {ν : ℝ | 0 ≤ ν ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      euclideanBox x ν ⊆ Ω ∧ Disjoint X (euclideanBox x ν)} := by
    ext μ
    constructor
    · rintro ⟨hμ, y, hyΩ, hdisj⟩
      refine ⟨h⁻¹ * μ, ⟨mul_nonneg (inv_nonneg.mpr hh.le) hμ, h⁻¹ • y, ?_, ?_⟩,
        mul_inv_cancel_left₀ hh.ne' μ⟩
      · rw [← Set.image_subset_image_iff hinj, image_smul_euclideanBox hh,
          smul_inv_smul₀ hh.ne', mul_inv_cancel_left₀ hh.ne']
        exact hyΩ
      · rw [← Set.disjoint_image_iff hinj, image_smul_euclideanBox hh,
          smul_inv_smul₀ hh.ne', mul_inv_cancel_left₀ hh.ne']
        exact hdisj
    · rintro ⟨ν, ⟨hν, x, hxΩ, hdisj⟩, rfl⟩
      refine ⟨mul_nonneg hh.le hν, h • x, ?_, ?_⟩
      · rw [← image_smul_euclideanBox hh]
        exact Set.image_mono hxΩ
      · rw [← image_smul_euclideanBox hh]
        exact (Set.disjoint_image_iff hinj).mpr hdisj
  rw [boxFillDistance_def, boxFillDistance_def, hset, sSup_image_mul_pos hh]

/-- **Subcube occupancy under a box fill-distance threshold**: in dimension `d ≥ 1`, if `0 < lam`,
`2 ≤ q`, and `X` is a closed set satisfying
`boxFillDistance X (euclideanBox a lam) ≤ lam / (q : ℝ)`, then every subcube
`euclideanSubcube a lam q k` contains at least one point of `X`. -/
theorem nonempty_inter_euclideanSubcube_of_boxFillDistance_le {d : ℕ} [NeZero d]
    {a : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (hq : 2 ≤ q)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_closed : IsClosed X)
    (hrho : boxFillDistance X (euclideanBox a lam) ≤ lam / (q : ℝ)) (k : Fin d → Fin q) :
    (X ∩ euclideanSubcube a lam q k).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hq_two : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set δ := lam / (q : ℝ)
  have hδ_pos : 0 < δ := div_pos hlam hq_pos
  have h2δ_le : 2 * δ ≤ lam := by
    calc 2 * (lam / (q : ℝ)) ≤ (q : ℝ) * (lam / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_two hδ_pos.le
      _ = lam := mul_div_cancel₀ lam hq_pos.ne'
  have hbdd_box := bddAbove_boxFillDistance_set_of_subset_euclideanBox (X := X)
    (Subset.refl (euclideanBox a lam))
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · have hlam_le : lam ≤ boxFillDistance ∅ (euclideanBox a lam) :=
      le_boxFillDistance_of_subset_of_disjoint hlam.le Subset.rfl disjoint_bot_left hbdd_box
    linarith [hlam_le.trans hrho]
  · let Qk := euclideanSubcube a lam q k
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_euclideanSubcube a lam q k).exists_isMinOn
      (nonempty_euclideanSubcube a hlam.le q k) (Metric.continuous_infDist_pt X).continuousOn
    have hz₀_notMem : z₀ ∉ X := fun hzX ↦
      Set.eq_empty_iff_forall_notMem.mp h_empty z₀ ⟨hzX, hz₀_mem⟩
    set ε := Metric.infDist z₀ X
    have hε_pos : 0 < ε := (hX_closed.notMem_iff_infDist_pos hX_ne).mp hz₀_notMem
    have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    set η := min (ε / (2 * Real.sqrt d)) δ
    have hη_pos : 0 < η := lt_min (by positivity) hδ_pos
    have hη_le_δ : η ≤ δ := min_le_right _ _
    have hη_le_ε : η ≤ ε / (2 * Real.sqrt d) := min_le_left _ _
    let b : Fin d → ℝ := fun i ↦ a i + (k i : ℝ) * δ
    let b' : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if (k i : ℕ) = 0 then a i else b i - η)
    set ν := δ + η
    have hν_nonneg : 0 ≤ ν := by positivity
    have hbox_sub : euclideanBox b' ν ⊆ euclideanBox a lam := fun y hy i ↦ by
      have hyi := hy i
      change b' i ≤ y i ∧ y i ≤ b' i + (δ + η) at hyi
      dsimp only [b', b] at hyi
      split_ifs at hyi with hki
      · exact ⟨hyi.1, hyi.2.trans (by linarith)⟩
      · have hk1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hki
        have h1 : δ ≤ (k i : ℝ) * δ := by simpa using mul_le_mul_of_nonneg_right hk1 hδ_pos.le
        have hk_le : (k i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        have h2 : ((k i : ℝ) + 1) * δ ≤ lam :=
          (mul_le_mul_of_nonneg_right hk_le hδ_pos.le).trans_eq (mul_div_cancel₀ lam hq_pos.ne')
        exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    have hbox_disj : Disjoint X (euclideanBox b' ν) := by
      rw [Set.disjoint_left]
      intro y hyX hyBox
      let z : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ max (b i) (min (y i) (b i + δ)))
      have hz_mem : z ∈ Qk := fun i ↦ by
        change b i ≤ max (b i) (min (y i) (b i + δ)) ∧
          max (b i) (min (y i) (b i + δ)) ≤ a i + ((k i : ℝ) + 1) * δ
        refine ⟨le_max_left _ _, ?_⟩
        rw [show a i + ((k i : ℝ) + 1) * δ = b i + δ by dsimp [b]; ring]
        exact max_le (by linarith) (min_le_right _ _)
      have hyz_coord : ∀ i : Fin d, |y i - z i| ≤ η := fun i ↦ by
        have hyi := hyBox i
        change b' i ≤ y i ∧ y i ≤ b' i + (δ + η) at hyi
        have hbounds : b i - η ≤ y i ∧ y i ≤ b i + δ + η := by
          dsimp only [b'] at hyi
          split_ifs at hyi with hki
          · have hb0 : b i = a i := by simp [b, hki]
            exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
          · exact ⟨hyi.1, by linarith [hyi.2]⟩
        change |y i - max (b i) (min (y i) (b i + δ))| ≤ η
        rw [abs_le]
        rcases le_total (y i) (b i + δ) with hle | hge
        · rw [min_eq_left hle]
          rcases le_total (b i) (y i) with hle2 | hge2
          · rw [max_eq_right hle2]; constructor <;> linarith
          · rw [max_eq_left hge2]; constructor <;> linarith
        · rw [min_eq_right hge, max_eq_right (by linarith)]
          constructor <;> linarith
      have hnorm_yz : ‖y - z‖ ≤ Real.sqrt d * η := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin d, ‖(y - z) i‖ ^ 2 ≤ (d : ℝ) * η ^ 2 := by
          calc ∑ i : Fin d, ‖(y - z) i‖ ^ 2
              ≤ ∑ _i : Fin d, η ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hyz_coord i) 2
            _ = (d : ℝ) * η ^ 2 := by simp
        calc Real.sqrt (∑ i : Fin d, ‖(y - z) i‖ ^ 2)
            ≤ Real.sqrt ((d : ℝ) * η ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt d * η := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hη_pos.le]
      have hnorm_lt : ‖y - z‖ < ε := by
        calc ‖y - z‖
            ≤ Real.sqrt d * η := hnorm_yz
          _ ≤ Real.sqrt d * (ε / (2 * Real.sqrt d)) :=
              mul_le_mul_of_nonneg_left hη_le_ε hd_pos.le
          _ = ε / 2 := by field_simp [hd_pos.ne']
          _ < ε := half_lt_self hε_pos
      have hε_le : ε ≤ ‖y - z‖ := by
        calc ε ≤ Metric.infDist z X := hz₀_min hz_mem
          _ ≤ dist z y := Metric.infDist_le_dist_of_mem hyX
          _ = ‖y - z‖ := by rw [dist_comm, dist_eq_norm]
      linarith
    have hν_le : δ + η ≤ boxFillDistance X (euclideanBox a lam) :=
      le_boxFillDistance_of_subset_of_disjoint hν_nonneg hbox_sub hbox_disj hbdd_box
    linarith [hν_le.trans hrho]

/-- Finite-range specialization of
`Metric.nonempty_inter_euclideanSubcube_of_boxFillDistance_le`: every subcube
`euclideanSubcube a lam q k` intersects `Set.range x` for any finite node family `x` satisfying
`boxFillDistance (Set.range x) (euclideanBox a lam) ≤ lam / (q : ℝ)`. -/
theorem nonempty_inter_euclideanSubcube_range_of_boxFillDistance_le {d : ℕ} [NeZero d]
    {a : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (hq : 2 ≤ q)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hrho : boxFillDistance (Set.range x) (euclideanBox a lam) ≤ lam / (q : ℝ))
    (k : Fin d → Fin q) :
    (Set.range x ∩ euclideanSubcube a lam q k).Nonempty :=
  nonempty_inter_euclideanSubcube_of_boxFillDistance_le hlam hq (Set.finite_range x).isClosed hrho k

end Metric

/-! ### 2. Madych–Nelson Dimensional Sequence and Polynomial Subcube Norming Bound -/

namespace RadialBasis

/-- The Madych–Nelson dimensional sequence $\gamma_d$ defined recursively by $\gamma_0 = 0$ and
$\gamma_{d+1} = 2 (d + 1) (1 + \gamma_d)$. -/
def madychGamma : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * (d + 1) * (1 + madychGamma d)

@[simp, grind =]
theorem madychGamma_zero : madychGamma 0 = 0 :=
  rfl

/-- Recurrence step for `RadialBasis.madychGamma`. -/
theorem madychGamma_succ (d : ℕ) :
    madychGamma (d + 1) = 2 * (d + 1) * (1 + madychGamma d) :=
  rfl

@[simp, grind =]
theorem madychGamma_one : madychGamma 1 = 2 :=
  rfl

/-- Positive-dimension recurrence formula $\gamma_d = 2 d (1 + \gamma_{d-1})$ for $d \ge 1$. -/
theorem madychGamma_eq_of_pos {d : ℕ} (hd : 1 ≤ d) :
    madychGamma d = 2 * d * (1 + madychGamma (d - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

/-- For every dimension `d ≥ 1`, `2 ≤ madychGamma d`. -/
theorem two_le_madychGamma (d : ℕ) [NeZero d] : 2 ≤ madychGamma d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [madychGamma_succ]
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have h2 : 1 ≤ 1 + madychGamma n := Nat.le_add_right 1 _
  nlinarith

/-- For every dimension `d ≥ 1`, `0 < madychGamma d`. -/
theorem madychGamma_pos (d : ℕ) [NeZero d] : 0 < madychGamma d :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_madychGamma d)

private lemma apply_eq_of_mem_euclideanPolySubspace_zero {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    p y = p 0 := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have hα0 : α.val = 0 := by
      ext j
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans α.property)
    simp [hα0]
  | zero => rfl
  | add u v _ _ hu hv => simp [hu, hv]
  | smul c u _ hu => simp [hu]

private lemma supNormOn_eq_abs_zero_of_mem_euclideanPolySubspace_zero {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d 0) :
    Shepard.supNormOn S p = |p 0| := by
  have himg : (fun y ↦ |p y|) '' S = {|p 0|} := by
    ext r
    constructor
    · rintro ⟨y, -, rfl⟩
      exact Set.mem_singleton_iff.mpr
        (by dsimp only; rw [apply_eq_of_mem_euclideanPolySubspace_zero hp y])
    · intro hr
      obtain ⟨y₀, hy₀⟩ := hS
      rw [Set.mem_singleton_iff.mp hr]
      exact ⟨y₀, hy₀, by dsimp only; rw [apply_eq_of_mem_euclideanPolySubspace_zero hp y₀]⟩
  rw [Shepard.supNormOn_def, himg, csSup_singleton]

/-- **Degree-`0` base case of the Madych–Nelson bound**: in any dimension `d`, for any `a`,
`0 < lam`, nonempty `X ⊆ Metric.euclideanBox a lam`, and degree-`0` polynomial
`p ∈ euclideanPolySubspace d 0`, the Madych–Nelson subcube norming inequality holds without any
subcube-occupancy hypothesis beyond `X.Nonempty`. -/
theorem madych_nelson_box_poly_bound_degree_zero {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_ne : X.Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d 0) :
    Shepard.supNormOn (Metric.euclideanBox a lam) p ≤
      Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((0 : ℝ) + 1)) * Shepard.supNormOn X p := by
  rw [supNormOn_eq_abs_zero_of_mem_euclideanPolySubspace_zero
      (Metric.nonempty_euclideanBox a hlam.le) hp,
    supNormOn_eq_abs_zero_of_mem_euclideanPolySubspace_zero hX_ne hp]
  exact le_mul_of_one_le_left (abs_nonneg (p 0)) (Real.one_le_exp (by positivity))

private lemma mul_twenty_six_le_madychGamma {d : ℕ} (hd : 3 ≤ d) :
    26 * d ≤ madychGamma d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [madychGamma_succ]; nlinarith

private lemma symCube_poly_bound_all_dims {d ℓ q : ℕ} [NeZero d] (hℓ : 1 ≤ ℓ)
    (hq : madychGamma d * (ℓ + 1) ≤ q) {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY_sub : Y ⊆ {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1})
    (hY_subcube : ∀ k : Fin d → Fin q, ∃ x ∈ Y, ∀ i : Fin d,
      x i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ) :
    Shepard.supNormOn {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1} p ≤
      Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) * Shepard.supNormOn Y p := by
  rcases (by have := NeZero.ne d; omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · have hq1 : 2 * (ℓ + 1) ≤ q := by simpa [madychGamma_one] using hq
    refine (supNormOn_symmetricCube_le_of_subcube_one hℓ hq1 hY_sub hY_subcube hp).trans
      (mul_le_mul_of_nonneg_right ?_ (Shepard.supNormOn_nonneg Y p))
    have h12 : (12 : ℝ) ≤ Real.exp 3 :=
      ((by norm_num : (12 : ℝ) ≤ (4 / 3 : ℝ) ^ 9).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)] : (4 / 3 : ℝ) ≤ Real.exp (1 / 3))
        9)).trans_eq (by rw [← Real.exp_natCast_mul]; norm_num)
    have h12_pow : (12 : ℝ) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * 3) :=
      (pow_le_pow_left₀ (by norm_num) h12 ℓ).trans_eq (Real.exp_natCast_mul ℓ 3).symm
    have hL : (ℓ : ℝ) + 1 ≤ Real.exp ((ℓ : ℝ) + 4) := by
      linarith [Real.add_one_le_exp ((ℓ : ℝ) + 4)]
    refine (mul_le_mul h12_pow hL (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, madychGamma_one]; congr 1; push_cast; ring
  · have hg2 : madychGamma 2 = 12 := rfl
    have hq2 : 12 * (ℓ + 1) ≤ q := by simpa [hg2] using hq
    refine (supNormOn_symmetricCube_le_of_subcube_two hℓ hq2 hY_sub hY_subcube hp).trans
      (mul_le_mul_of_nonneg_right ?_ (Shepard.supNormOn_nonneg Y p))
    have h60 : (60 : ℝ) ≤ Real.exp 48 :=
      ((by norm_num : (60 : ℝ) ≤ (25 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (24 : ℝ)] : (25 : ℝ) ≤ Real.exp 24) 2)).trans_eq
        (by rw [← Real.exp_natCast_mul]; norm_num)
    have h49_pow : (49 : ℝ) ^ ℓ ≤ Real.exp ((ℓ : ℝ) * 48) :=
      (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (48 : ℝ)] : (49 : ℝ) ≤ Real.exp 48) ℓ).trans_eq
        (Real.exp_natCast_mul ℓ 48).symm
    refine (mul_le_mul h60 h49_pow (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, hg2]; congr 1; push_cast; ring
  · have hq3 : 26 * d * (ℓ + 1) ≤ q :=
      (Nat.mul_le_mul_right (ℓ + 1) (mul_twenty_six_le_madychGamma hd3)).trans hq
    refine (supNormOn_symmetricCube_le_of_subcube_ge_three hd3 hℓ hq3 hY_sub hY_subcube hp).trans
      (mul_le_mul_of_nonneg_right ?_ (Shepard.supNormOn_nonneg Y p))
    have h52 : (5 / 2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h6_pow : (6 : ℝ) ^ (d * ℓ) ≤ Real.exp (((d * ℓ : ℕ) : ℝ) * 5) :=
      (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (5 : ℝ)] : (6 : ℝ) ≤ Real.exp 5) (d * ℓ)).trans_eq
        (Real.exp_natCast_mul (d * ℓ) 5).symm
    refine ((mul_le_mul h52 h6_pow (by positivity) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add 2 (((d * ℓ : ℕ) : ℝ) * 5)).symm).trans (Real.exp_le_exp.mpr ?_)
    have hg78 : (78 : ℝ) ≤ (madychGamma d : ℝ) := by
      exact_mod_cast (by linarith [mul_twenty_six_le_madychGamma hd3] : 78 ≤ madychGamma d)
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hg78 (show 0 ≤ (d : ℝ) * ((ℓ : ℝ) + 1) by positivity)]

/-- **Madych–Nelson Polynomial Norming Bound on Subcube Grids** (Madych and Nelson 1992, Lemma 1):
for `d ≥ 1`, `madychGamma d * (ℓ + 1) ≤ q`, `0 < lam`, and any point set
`X ⊆ Metric.euclideanBox a lam` intersecting every subcube `Metric.euclideanSubcube a lam q k`,
every polynomial `p ∈ euclideanPolySubspace d ℓ` satisfies
`Shepard.supNormOn (Metric.euclideanBox a lam) p ≤
  Real.exp (2 * d * madychGamma d * (ℓ + 1)) * Shepard.supNormOn X p`. -/
theorem madych_nelson_box_poly_bound {d ℓ q : ℕ} [NeZero d]
    (hq : madychGamma d * (ℓ + 1) ≤ q) (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_sub : X ⊆ Metric.euclideanBox a lam)
    (hX_subcube : ∀ k : Fin d → Fin q, (X ∩ Metric.euclideanSubcube a lam q k).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ) :
    Shepard.supNormOn (Metric.euclideanBox a lam) p ≤
      Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) * Shepard.supNormOn X p := by
  have hq2 : 2 ≤ q := by
    have := two_le_madychGamma d; have := Nat.succ_pos ℓ; nlinarith
  rcases eq_or_ne ℓ 0 with rfl | hℓ_ne
  · obtain ⟨x₀, hx₀, -⟩ := hX_subcube (fun _ ↦ ⟨0, by omega⟩)
    simpa using madych_nelson_box_poly_bound_degree_zero a hlam ⟨x₀, hx₀⟩ hp
  have hℓ : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ_ne
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (lam / 2) • LinearMap.id
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ a i + lam / 2)
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ A u + b
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ (2 / lam) * (y i - a i) - 1)
  have hT_coord : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      T u i = (lam / 2) * u i + (a i + lam / 2) := fun u i ↦ by simp [T, A, b]
  have hT_Tinv : ∀ y : EuclideanSpace ℝ (Fin d), T (Tinv y) = y := fun y ↦ by
    ext i; rw [hT_coord]; change (lam / 2) * ((2 / lam) * (y i - a i) - 1) + (a i + lam / 2) = y i
    field_simp [hlam.ne']; ring
  have hTinv_mem : ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ Metric.euclideanBox a lam →
      ∀ i : Fin d, Tinv y i ∈ Set.Icc (-1 : ℝ) 1 := fun {y} hy i ↦ by
    change (2 / lam) * (y i - a i) - 1 ∈ Set.Icc (-1 : ℝ) 1
    have h0 : 0 ≤ (2 / lam) * (y i - a i) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hy i).1)
    have h2 : (2 / lam) * (y i - a i) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [(hy i).2] : y i - a i ≤ lam)
        (by positivity)).trans_eq (div_mul_cancel₀ 2 hlam.ne')
    exact ⟨by linarith, by linarith⟩
  let cube : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1}
  have hT_cube : T '' cube = Metric.euclideanBox a lam := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩ i
      rw [hT_coord]; exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
    · intro hy; exact ⟨Tinv y, hTinv_mem hy, hT_Tinv y⟩
  let Y : Set (EuclideanSpace ℝ (Fin d)) := T ⁻¹' X
  have hY_sub : Y ⊆ cube := fun u hu i ↦ by
    have hTu : T u ∈ Metric.euclideanBox a lam := hX_sub hu
    have hinv_T : Tinv (T u) i = u i := by
      change (2 / lam) * (T u i - a i) - 1 = u i; rw [hT_coord]; field_simp [hlam.ne']; ring
    rw [← hinv_T]; exact hTinv_mem hTu i
  have hT_Y : T '' Y = X := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hy; exact ⟨Tinv y, by change T (Tinv y) ∈ X; rwa [hT_Tinv], hT_Tinv y⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hY_subcube : ∀ k : Fin d → Fin q, ∃ u ∈ Y, ∀ i : Fin d,
      u i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))) :=
    fun k ↦ by
      obtain ⟨x, hxX, hxk⟩ := hX_subcube k
      refine ⟨Tinv x, by change T (Tinv x) ∈ X; rwa [hT_Tinv], fun i ↦ ?_⟩
      change (2 / lam) * (x i - a i) - 1 ∈ _
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hxk i).1 (a i))
        (by positivity : 0 ≤ 2 / lam)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hxk i).2 (a i))
        (by positivity : 0 ≤ 2 / lam)
      have heq1 : (2 / lam) * (a i + (k i : ℝ) * (lam / (q : ℝ)) - a i) =
          (k i : ℝ) * (2 / (q : ℝ)) := by field_simp [hlam.ne', hq_pos.ne']; ring
      have heq2 : (2 / lam) * (a i + ((k i : ℝ) + 1) * (lam / (q : ℝ)) - a i) =
          ((k i : ℝ) + 1) * (2 / (q : ℝ)) := by field_simp [hlam.ne', hq_pos.ne']; ring
      exact ⟨by linarith, by linarith⟩
  have hsup_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      Shepard.supNormOn S (fun u ↦ p (T u)) = Shepard.supNormOn (T '' S) p := fun S ↦ by
    rw [Shepard.supNormOn_def, Shepard.supNormOn_def, Set.image_image]
  have hmain := symCube_poly_bound_all_dims hℓ hq hY_sub hY_subcube
    (comp_linearMap_add_mem_euclideanPolySubspace hp A b)
  rwa [hsup_eq cube, hT_cube, hsup_eq Y, hT_Y] at hmain

private lemma exists_affine_of_mem_euclideanPolySubspace_one_one
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} (hp : p ∈ euclideanPolySubspace 1 1) :
    ∃ c₀ c₁ : ℝ, ∀ y : EuclideanSpace ℝ (Fin 1), p y = c₀ + c₁ * y 0 := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have hα : α.val 0 ≤ 1 := by simpa using α.property
    interval_cases h0 : α.val 0
    · refine ⟨1, 0, fun y ↦ ?_⟩
      simp [euclideanMonomial_def, h0]
    · refine ⟨0, 1, fun y ↦ ?_⟩
      simp [euclideanMonomial_def, h0]
  | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨c₀, c₁, hc⟩ := hu
    obtain ⟨d₀, d₁, hd⟩ := hv
    exact ⟨c₀ + d₀, c₁ + d₁, fun y ↦ by simp [hc y, hd y]; ring⟩
  | smul c u _ hu =>
    obtain ⟨c₀, c₁, hc⟩ := hu
    exact ⟨c * c₀, c * c₁, fun y ↦ by simp [hc y]; ring⟩

/-- **Elementary univariate degree-`1` base case of the Madych–Nelson bound**: for `d = 1`, `ℓ = 1`,
`madychGamma 1 * (1 + 1) ≤ q` (`4 ≤ q`), `0 < lam`, and any `X ⊆ Metric.euclideanBox a lam`
intersecting every subcube `Metric.euclideanSubcube a lam q k`, every affine polynomial
`p ∈ euclideanPolySubspace 1 1` satisfies the Madych–Nelson bound with sharp constant `4`. -/
theorem madych_nelson_box_poly_bound_dim_one_degree_one {q : ℕ}
    (hq : madychGamma 1 * (1 + 1) ≤ q) (a : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : 0 < lam)
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX_sub : X ⊆ Metric.euclideanBox a lam)
    (hX_subcube : ∀ k : Fin 1 → Fin q, (X ∩ Metric.euclideanSubcube a lam q k).Nonempty)
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} (hp : p ∈ euclideanPolySubspace 1 1) :
    Shepard.supNormOn (Metric.euclideanBox a lam) p ≤
      Real.exp (2 * (1 : ℝ) * (madychGamma 1 : ℝ) * ((1 : ℝ) + 1)) * Shepard.supNormOn X p := by
  have hq4 : 4 ≤ q := by simpa using hq
  have hq_pos : 0 < q := by omega
  let k₀ : Fin 1 → Fin q := fun _ ↦ ⟨0, hq_pos⟩
  let k₂ : Fin 1 → Fin q := fun _ ↦ ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩
  obtain ⟨x₀, hx₀X, hx₀Q⟩ := hX_subcube k₀
  obtain ⟨x₂, hx₂X, hx₂Q⟩ := hX_subcube k₂
  have hbdd_box : BddAbove ((fun y ↦ |p y|) '' Metric.euclideanBox a lam) :=
    ((Metric.isCompact_euclideanBox a lam).image
      (continuous_of_mem_euclideanPolySubspace hp).abs).bddAbove
  have hbdd_X : BddAbove ((fun y ↦ |p y|) '' X) := hbdd_box.mono (Set.image_mono hX_sub)
  have hx₀_le : |p x₀| ≤ Shepard.supNormOn X p := Shepard.abs_le_supNormOn hbdd_X hx₀X
  have hx₂_le : |p x₂| ≤ Shepard.supNormOn X p := Shepard.abs_le_supNormOn hbdd_X hx₂X
  obtain ⟨c₀, c₁, haff⟩ := exists_affine_of_mem_euclideanPolySubspace_one_one hp
  set δ := lam / (q : ℝ)
  have hq_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hδ_pos : 0 < δ := div_pos hlam hq_real_pos
  have h4δ_le : 4 * δ ≤ lam := by
    calc 4 * (lam / (q : ℝ)) ≤ (q : ℝ) * (lam / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_real hδ_pos.le
      _ = lam := mul_div_cancel₀ lam hq_real_pos.ne'
  have hk₀_val : ((k₀ 0 : ℕ) : ℝ) = 0 := by simp [k₀]
  have hk₂_val : ((k₂ 0 : ℕ) : ℝ) = (q : ℝ) - 1 := by simp [k₂, Nat.cast_sub hq_pos]
  have hx₀_l : a 0 ≤ x₀ 0 := by
    have h := (hx₀Q 0).1; rw [hk₀_val] at h; linarith
  have hx₀_u : x₀ 0 ≤ a 0 + δ := by
    have h := (hx₀Q 0).2; rw [hk₀_val] at h; dsimp [δ]; linarith
  have hx₂_l : a 0 + ((q : ℝ) - 1) * δ ≤ x₂ 0 := by
    have h := (hx₂Q 0).1; rw [hk₂_val] at h; exact h
  have hx₂_u : x₂ 0 ≤ a 0 + (q : ℝ) * δ := by
    have h := (hx₂Q 0).2; rw [hk₂_val] at h; dsimp [δ]; linarith
  have hq_mul : (q : ℝ) * δ = lam := mul_div_cancel₀ lam hq_real_pos.ne'
  have hgap : lam / 2 ≤ x₂ 0 - x₀ 0 := by linarith
  have hgap_pos : 0 < x₂ 0 - x₀ 0 := by linarith
  rw [Shepard.supNormOn_def]
  refine csSup_le ((Metric.nonempty_euclideanBox a hlam.le).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy0 := hy 0
  have hlagrange : p y * (x₂ 0 - x₀ 0) = p x₀ * (x₂ 0 - y 0) + p x₂ * (y 0 - x₀ 0) := by
    rw [haff y, haff x₀, haff x₂]; ring
  have hd1 : |x₂ 0 - y 0| ≤ lam :=
    abs_le.mpr ⟨by linarith [hy0.1, hy0.2], by linarith [hy0.1, hy0.2]⟩
  have hd2 : |y 0 - x₀ 0| ≤ lam :=
    abs_le.mpr ⟨by linarith [hy0.1, hy0.2], by linarith [hy0.1, hy0.2]⟩
  have hprod_le : |p y| * (x₂ 0 - x₀ 0) ≤ (4 * Shepard.supNormOn X p) * (x₂ 0 - x₀ 0) := by
    calc |p y| * (x₂ 0 - x₀ 0)
        = |p y * (x₂ 0 - x₀ 0)| := by rw [abs_mul, abs_of_pos hgap_pos]
      _ = |p x₀ * (x₂ 0 - y 0) + p x₂ * (y 0 - x₀ 0)| := by rw [hlagrange]
      _ ≤ |p x₀ * (x₂ 0 - y 0)| + |p x₂ * (y 0 - x₀ 0)| := abs_add_le _ _
      _ = |p x₀| * |x₂ 0 - y 0| + |p x₂| * |y 0 - x₀ 0| := by rw [abs_mul, abs_mul]
      _ ≤ Shepard.supNormOn X p * lam + Shepard.supNormOn X p * lam :=
          add_le_add (mul_le_mul hx₀_le hd1 (abs_nonneg _) (Shepard.supNormOn_nonneg X p))
            (mul_le_mul hx₂_le hd2 (abs_nonneg _) (Shepard.supNormOn_nonneg X p))
      _ = (2 * lam) * Shepard.supNormOn X p := by ring
      _ ≤ (4 * (x₂ 0 - x₀ 0)) * Shepard.supNormOn X p :=
          mul_le_mul_of_nonneg_right (by linarith) (Shepard.supNormOn_nonneg X p)
      _ = (4 * Shepard.supNormOn X p) * (x₂ 0 - x₀ 0) := by ring
  have hpy_le4 : |p y| ≤ 4 * Shepard.supNormOn X p :=
    le_of_mul_le_mul_right hprod_le hgap_pos
  have h4_le_exp : (4 : ℝ) ≤ Real.exp (2 * (1 : ℝ) * (madychGamma 1 : ℝ) * ((1 : ℝ) + 1)) := by
    rw [madychGamma_one]
    have hexp := Real.add_one_le_exp (2 * (1 : ℝ) * ((2 : ℕ) : ℝ) * ((1 : ℝ) + 1))
    push_cast at hexp ⊢
    linarith
  exact hpy_le4.trans
    (mul_le_mul_of_nonneg_right h4_le_exp (Shepard.supNormOn_nonneg X p))

/-- **Sharpness of the subcube-occupancy hypothesis in the Madych–Nelson bound**: in any dimension
`d ≥ 1` and degree `1 ≤ ℓ`, for any `a`, `0 < lam`, and any constant `C : ℝ`, there exist a
nonempty subset `X ⊆ Metric.euclideanBox a lam` (leaving away-from-corner subcubes empty) and a
polynomial `p ∈ euclideanPolySubspace d ℓ` such that `Shepard.supNormOn X p = 0` while
`Shepard.supNormOn (Metric.euclideanBox a lam) p = lam > C * Shepard.supNormOn X p`. -/
theorem exists_not_madych_nelson_box_poly_bound_of_empty_subcube {d ℓ : ℕ} [NeZero d]
    (hℓ : 1 ≤ ℓ) (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      X.Nonempty ∧ X ⊆ Metric.euclideanBox a lam ∧
      ∃ p ∈ euclideanPolySubspace d ℓ,
        Shepard.supNormOn X p = 0 ∧
        Shepard.supNormOn (Metric.euclideanBox a lam) p = lam ∧
        C * Shepard.supNormOn X p < Shepard.supNormOn (Metric.euclideanBox a lam) p := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y 0 - a 0
  have hp_mem : p ∈ euclideanPolySubspace d ℓ := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0) ∈ euclideanPolySubspace d ℓ := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0) =
          euclideanMonomial d (Pi.single 0 1) from
        funext fun y ↦ (euclideanMonomial_single_one d 0 y).symm]
      exact euclideanMonomial_mem_euclideanPolySubspace (by simp [hℓ])
    exact (euclideanPolySubspace d ℓ).sub_mem h1 (const_mem_euclideanPolySubspace d ℓ (a 0))
  have hsup_single : Shepard.supNormOn ({a} : Set (EuclideanSpace ℝ (Fin d))) p = 0 := by
    simp [Shepard.supNormOn_def, p]
  have hsup_box : Shepard.supNormOn (Metric.euclideanBox a lam) p = lam := by
    have hbdd : BddAbove ((fun y ↦ |p y|) '' Metric.euclideanBox a lam) := by
      refine ⟨lam, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy0 := hy 0
      exact abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    refine le_antisymm ?_ ?_
    · rw [Shepard.supNormOn_def]
      refine csSup_le ((Metric.nonempty_euclideanBox a hlam.le).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy0 := hy 0
      exact abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    · let y₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ a i + lam)
      have hy₁ : y₁ ∈ Metric.euclideanBox a lam := fun i ↦ ⟨by linarith, le_rfl⟩
      have hval : |p y₁| = lam := by
        change |(a 0 + lam) - a 0| = lam
        rw [add_sub_cancel_left, abs_of_pos hlam]
      simpa [hval] using Shepard.abs_le_supNormOn hbdd hy₁
  refine ⟨{a}, Set.singleton_nonempty a,
    Set.singleton_subset_iff.mpr (Metric.self_mem_euclideanBox a hlam.le), p, hp_mem,
    hsup_single, hsup_box, ?_⟩
  rw [hsup_single, hsup_box, mul_zero]
  exact hlam

/-! ### 3. Box Norming Sets and Global and Local Box Polynomial Reproduction -/

/-- **Box Norming-Set Theorem**: if a finite node family `x : ι → EuclideanSpace ℝ (Fin d)` in
`Metric.euclideanBox a lam` (`d ≥ 1`, `0 < lam`) satisfies
`Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
  lam / (madychGamma d * (ℓ + 1))`, then `x` is a norming family for `euclideanPolySubspace d ℓ`
on `Metric.euclideanBox a lam` with constant
`Real.exp (2 * d * madychGamma d * (ℓ + 1))`. -/
theorem isNormingOn_euclideanPolySubspace_of_boxFillDistance_le {d ℓ : ℕ} [NeZero d]
    (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) :
    (euclideanPolySubspace d ℓ).IsNormingOn (Metric.euclideanBox a lam) x
      (Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) := by
  set q : ℕ := madychGamma d * (ℓ + 1)
  have hq2 : 2 ≤ q := by
    have h1 : 2 ≤ madychGamma d := two_le_madychGamma d
    have h2 : 1 ≤ ℓ + 1 := Nat.succ_pos ℓ
    dsimp [q]; nlinarith
  have hq_cast : (q : ℝ) = (madychGamma d : ℝ) * ((ℓ : ℝ) + 1) := by dsimp [q]; push_cast; ring
  have hsubcube : ∀ k : Fin d → Fin q,
      (Set.range x ∩ Metric.euclideanSubcube a lam q k).Nonempty :=
    Metric.nonempty_inter_euclideanSubcube_range_of_boxFillDistance_le hlam hq2 x
      (by rwa [hq_cast])
  refine ⟨Real.exp_pos _, fun p hp ↦ ?_⟩
  refine ⟨((Metric.isCompact_euclideanBox a lam).image
      (continuous_of_mem_euclideanPolySubspace hp).abs).bddAbove, ?_⟩
  have hbound := madych_nelson_box_poly_bound (q := q) le_rfl a hlam hX_sub hsubcube hp
  have hsup_eq : Shepard.supNormOn (Set.range x) p = sSup (Set.range fun j ↦ |p (x j)|) := by
    rw [Shepard.supNormOn_def, ← Set.range_comp]; rfl
  rwa [hsup_eq] at hbound

private lemma analyticOnNhd_of_mem_euclideanPolySubspace' {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    AnalyticOnNhd ℝ p Set.univ := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    dsimp only
    rw [show euclideanMonomial d α.val =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∏ j ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α.val j) by
      ext x; rw [euclideanMonomial_def]; rfl]
    exact Finset.analyticOnNhd_fun_prod Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd Set.univ).pow (α.val j)
  | zero => exact analyticOnNhd_const
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact analyticOnNhd_const.mul hu

/-- **Injectivity of the nodal sampling operator under a box fill-distance threshold**: if a
finite node family `x : ι → EuclideanSpace ℝ (Fin d)` in `Metric.euclideanBox a lam` (`d ≥ 1`,
`0 < lam`) satisfies
`Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
  lam / (madychGamma d * (ℓ + 1))`, then any two polynomials `p₁, p₂ ∈ euclideanPolySubspace d ℓ`
agreeing at all nodes `x j` are equal everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem eq_of_eqOn_range_of_boxFillDistance_le {d ℓ : ℕ} [NeZero d]
    (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {ι : Type*} [Finite ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((madychGamma d : ℝ) * ((ℓ : ℝ) + 1)))
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₁ : p₁ ∈ euclideanPolySubspace d ℓ) (hp₂ : p₂ ∈ euclideanPolySubspace d ℓ)
    (heq : ∀ j : ι, p₁ (x j) = p₂ (x j)) :
    p₁ = p₂ := by
  have hnorm := isNormingOn_euclideanPolySubspace_of_boxFillDistance_le a hlam x hX_sub hrho
  let p := p₁ - p₂
  have hp : p ∈ euclideanPolySubspace d ℓ := (euclideanPolySubspace d ℓ).sub_mem hp₁ hp₂
  obtain ⟨hbdd, hle⟩ := hnorm.2 p hp
  have hsup_range_le : sSup (Set.range fun j : ι ↦ |p (x j)|) ≤ 0 := by
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    simp [p, heq j]
  have hsup_box_le : Shepard.supNormOn (Metric.euclideanBox a lam) p ≤ 0 :=
    hle.trans (mul_nonpos_of_nonneg_of_nonpos hnorm.1.le hsup_range_le)
  have hzero_box : ∀ y ∈ Metric.euclideanBox a lam, p y = 0 := fun y hy ↦
    abs_nonpos_iff.mp ((Shepard.abs_le_supNormOn hbdd hy).trans hsup_box_le)
  obtain ⟨y₀, hy₀⟩ := Metric.nonempty_interior_euclideanBox a hlam
  have hp0 : p = 0 :=
    (analyticOnNhd_of_mem_euclideanPolySubspace' hp).eq_of_eventuallyEq analyticOnNhd_const
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hy₀) fun y hy ↦ hzero_box y hy)
  exact sub_eq_zero.mp hp0

/-- **Global Box Polynomial Reproduction**: if a finite nonempty node family
`x : ι → EuclideanSpace ℝ (Fin d)` in `Metric.euclideanBox a lam` (`d ≥ 1`, `0 < lam`) satisfies
`Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
  lam / (madychGamma d * (ℓ + 1))`, then for every `z ∈ Metric.euclideanBox a lam` there exist
weights `u : ι → ℝ` reproducing `euclideanPolySubspace d ℓ` at `z` with
`∑ j, |u j| ≤ Real.exp (2 * d * madychGamma d * (ℓ + 1))`. -/
theorem exists_globalBoxPolyReproduction_of_boxFillDistance_le {d ℓ : ℕ} [NeZero d]
    (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((madychGamma d : ℝ) * ((ℓ : ℝ) + 1)))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.euclideanBox a lam) :
    ∃ u : ι → ℝ,
      (∀ p ∈ euclideanPolySubspace d ℓ, ∑ j, u j * p (x j) = p z) ∧
      ∑ j, |u j| ≤ Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) :=
  Submodule.exists_reproducing_weights_of_isNormingOn
    (isNormingOn_euclideanPolySubspace_of_boxFillDistance_le a hlam x hX_sub hrho) hz

/-- **Local Box Polynomial Reproduction on a Hypercube**: for `d ≥ 1`, `ℓ : ℕ`, `0 < lam`,
`lam ≤ gam`, a finite node family `x : ι → EuclideanSpace ℝ (Fin d)` satisfying
`Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a₀ gam) ≤
  lam / (madychGamma d * (ℓ + 1))`, and any target point `z ∈ Metric.euclideanBox a₀ gam`, there
exist a local lower corner `a_z` and weights `u : ι → ℝ` such that
`z ∈ Metric.euclideanBox a_z lam ⊆ Metric.euclideanBox a₀ gam`, `u` reproduces
`euclideanPolySubspace d ℓ` at `z` with
`∑ j, |u j| ≤ Real.exp (2 * d * madychGamma d * (ℓ + 1))`, and every active node (`u j ≠ 0`) lies
in `Metric.euclideanBox a_z lam` (hence satisfies `|x j i - z i| ≤ lam` and
`‖x j - z‖ ≤ Real.sqrt d * lam`). -/
theorem exists_localBoxPolyReproduction_of_boxFillDistance_le {d ℓ : ℕ} [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d)) {lam gam : ℝ} (hlam : 0 < lam) (hlg : lam ≤ gam)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a₀ gam) ≤
      lam / ((madychGamma d : ℝ) * ((ℓ : ℝ) + 1)))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.euclideanBox a₀ gam) :
    ∃ (a_z : EuclideanSpace ℝ (Fin d)) (u : ι → ℝ),
      z ∈ Metric.euclideanBox a_z lam ∧
      Metric.euclideanBox a_z lam ⊆ Metric.euclideanBox a₀ gam ∧
      (∀ p ∈ euclideanPolySubspace d ℓ, ∑ j, u j * p (x j) = p z) ∧
      (∑ j, |u j| ≤ Real.exp (2 * (d : ℝ) * (madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) ∧
      (∀ j, u j ≠ 0 →
        x j ∈ Metric.euclideanBox a_z lam ∧
        (∀ i : Fin d, |x j i - z i| ≤ lam) ∧
        ‖x j - z‖ ≤ Real.sqrt d * lam) := by
  classical
  let a_z : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ min (z i) (a₀ i + gam - lam))
  have hz_mem : z ∈ Metric.euclideanBox a_z lam := fun i ↦ by
    have hzi := hz i
    change min (z i) (a₀ i + gam - lam) ≤ z i ∧ z i ≤ min (z i) (a₀ i + gam - lam) + lam
    refine ⟨min_le_left _ _, ?_⟩
    have hmin : z i - lam ≤ min (z i) (a₀ i + gam - lam) :=
      le_min (by linarith) (by linarith [hzi.2])
    linarith
  have hbox_sub : Metric.euclideanBox a_z lam ⊆ Metric.euclideanBox a₀ gam := fun y hy i ↦ by
    have hyi := hy i
    have hzi := hz i
    change min (z i) (a₀ i + gam - lam) ≤ y i ∧ y i ≤ min (z i) (a₀ i + gam - lam) + lam at hyi
    have hlow : a₀ i ≤ min (z i) (a₀ i + gam - lam) := le_min hzi.1 (by linarith)
    have hhigh : min (z i) (a₀ i + gam - lam) + lam ≤ a₀ i + gam := by
      linarith [min_le_right (z i) (a₀ i + gam - lam)]
    exact ⟨hlow.trans hyi.1, hyi.2.trans hhigh⟩
  let S : Finset ι := Finset.univ.filter fun j : ι ↦ x j ∈ Metric.euclideanBox a_z lam
  let xS : S → EuclideanSpace ℝ (Fin d) := fun j ↦ x j.val
  have hrange_xS : Set.range xS = Set.range x ∩ Metric.euclideanBox a_z lam := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, rfl⟩, (Finset.mem_filter.mp j.property).2⟩
    · rintro ⟨⟨j, rfl⟩, hj_box⟩
      exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_box⟩⟩, rfl⟩
  have hxS_sub : Set.range xS ⊆ Metric.euclideanBox a_z lam := by
    rw [hrange_xS]; exact Set.inter_subset_right
  have hrho_S : Metric.boxFillDistance (Set.range xS) (Metric.euclideanBox a_z lam) ≤
      lam / ((madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) := by
    refine (?_ : Metric.boxFillDistance (Set.range xS) (Metric.euclideanBox a_z lam) ≤
        Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a₀ gam)).trans hrho
    rw [Metric.boxFillDistance_def]
    refine Real.sSup_le ?_
      (Metric.boxFillDistance_nonneg (Set.range x) (Metric.euclideanBox a₀ gam))
    rintro ν ⟨hν, w, hw_sub, hdisj⟩
    have hdisj_big : Disjoint (Set.range x) (Metric.euclideanBox w ν) := by
      rw [Set.disjoint_left]
      intro y hyX hyW
      exact Set.disjoint_left.mp hdisj (hrange_xS ▸ ⟨hyX, hw_sub hyW⟩) hyW
    exact Metric.le_boxFillDistance_of_subset_of_disjoint hν (hw_sub.trans hbox_sub) hdisj_big
      (Metric.bddAbove_boxFillDistance_set_of_subset_euclideanBox Subset.rfl)
  set q : ℕ := madychGamma d * (ℓ + 1)
  have hq2 : 2 ≤ q := by
    have h1 : 2 ≤ madychGamma d := two_le_madychGamma d
    have h2 : 1 ≤ ℓ + 1 := Nat.succ_pos ℓ
    dsimp [q]; nlinarith
  have hq_cast : (q : ℝ) = (madychGamma d : ℝ) * ((ℓ : ℝ) + 1) := by dsimp [q]; push_cast; ring
  have hS_ne : (Set.range xS).Nonempty := by
    obtain ⟨y, hyX, -⟩ := Metric.nonempty_inter_euclideanSubcube_range_of_boxFillDistance_le
      hlam hq2 xS (by rwa [hq_cast]) (fun _ ↦ ⟨0, by omega⟩)
    exact ⟨y, hyX⟩
  obtain ⟨_, ⟨j₀, _⟩⟩ := hS_ne
  have _ : Nonempty S := ⟨j₀⟩
  obtain ⟨uS, huS_repro, huS_l1⟩ :=
    exists_globalBoxPolyReproduction_of_boxFillDistance_le a_z hlam xS hxS_sub hrho_S hz_mem
  let u : ι → ℝ := fun j ↦ if hj : j ∈ S then uS ⟨j, hj⟩ else 0
  have hsum_S : ∀ F : S → ℝ,
      (∑ j : ι, if hj : j ∈ S then F ⟨j, hj⟩ else 0) = ∑ j : S, F j := fun F ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
        (if hj : j ∈ S then F ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
  refine ⟨a_z, u, hz_mem, hbox_sub, fun p hp ↦ ?_, ?_, fun j huj ↦ ?_⟩
  · calc ∑ j : ι, u j * p (x j)
        = ∑ j : ι, if hj : j ∈ S then uS ⟨j, hj⟩ * p (x j) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
      _ = ∑ j : S, uS j * p (xS j) := hsum_S fun j ↦ uS j * p (xS j)
      _ = p z := huS_repro p hp
  · have hl1 : (∑ j : ι, |u j|) = ∑ j : S, |uS j| := by
      calc ∑ j : ι, |u j|
          = ∑ j : ι, if hj : j ∈ S then |uS ⟨j, hj⟩| else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
        _ = ∑ j : S, |uS j| := hsum_S fun j ↦ |uS j|
    exact hl1.trans_le huS_l1
  · have hjS : j ∈ S := by by_contra hnot; exact huj (by simp [u, hnot])
    have hj_box : x j ∈ Metric.euclideanBox a_z lam := (Finset.mem_filter.mp hjS).2
    exact ⟨hj_box, Metric.abs_sub_apply_le_of_mem_euclideanBox hj_box hz_mem,
      Metric.norm_sub_le_of_mem_euclideanBox hj_box hz_mem⟩

end RadialBasis
