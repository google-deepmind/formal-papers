module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Lattice Sandwich and Mixed-Integer Hausdorff Measure

Using Minkowski erosion (`PaperLib.Set.minkowskiErosion`, re-exported from
`PaperLib.Geometry.Convex.InnerParallel.Basic`), this module develops the standard integer lattice
(`PaperLib.Convex.intLattice`) and centered unit cube (`PaperLib.Convex.unitCenterCube`) in
`EuclideanSpace ℝ (Fin n)`, the lattice sandwich inequality comparing lattice point counts with
eroded and thickened Lebesgue volumes, the mixed-integer lattice
(`PaperLib.Convex.mixedIntLattice`) and fiber-sum measure (`PaperLib.Convex.mixedIntMeasure`) on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)`, its identification with `d`-dimensional
Euclidean Hausdorff measure on `WithLp 2`, and invariance under unimodular integer matrices.

## Main declarations

- **Integer lattice & centered unit cube**: `PaperLib.Convex.intEuclideanVec`,
  `PaperLib.Convex.intEuclideanVec_def`, `PaperLib.Convex.intEuclideanVec_apply`,
  `PaperLib.Convex.intEuclideanVec_zero`, `PaperLib.Convex.intEuclideanVec_add`,
  `PaperLib.Convex.intEuclideanVec_neg`, `PaperLib.Convex.intEuclideanVec_sub`,
  `PaperLib.Convex.intEuclideanVec_injective`, `PaperLib.Convex.intEuclideanVec_inj`,
  `PaperLib.Convex.intLattice`, `PaperLib.Convex.intLattice_def`,
  `PaperLib.Convex.mem_intLattice_iff`,
  `PaperLib.Convex.mem_intLattice_iff_forall_exists_int`, `PaperLib.Convex.zero_mem_intLattice`,
  `PaperLib.Convex.add_mem_intLattice`, `PaperLib.Convex.neg_mem_intLattice`,
  `PaperLib.Convex.sub_mem_intLattice`, `PaperLib.Convex.isClosed_intLattice`,
  `PaperLib.Convex.finite_inter_intLattice_of_isBounded`, `PaperLib.Convex.unitCenterCube`,
  `PaperLib.Convex.unitCenterCube_def`, `PaperLib.Convex.mem_unitCenterCube_iff`,
  `PaperLib.Convex.zero_mem_unitCenterCube`, `PaperLib.Convex.neg_unitCenterCube`,
  `PaperLib.Convex.symmUnitCube_eq_two_smul_unitCenterCube`,
  `PaperLib.Convex.unitCenterCube_eq_half_smul_symmUnitCube`,
  `PaperLib.Convex.isConvexBody_unitCenterCube`, `PaperLib.Convex.isClosed_unitCenterCube`,
  `PaperLib.Convex.isCompact_unitCenterCube`, `PaperLib.Convex.convex_unitCenterCube`,
  `PaperLib.Convex.interior_unitCenterCube`, `PaperLib.Convex.volume_unitCenterCube`,
  `PaperLib.Convex.volumeReal_unitCenterCube`, `PaperLib.Convex.volume_interior_unitCenterCube`,
  `PaperLib.Convex.exists_mem_intLattice_mem_vadd_unitCenterCube`.
- **Lattice sandwich**: `PaperLib.Convex.volume_minkowskiErosion_le_encard_inter_intLattice`,
  `PaperLib.Convex.encard_inter_intLattice_le_volume_add`,
  `PaperLib.Convex.lattice_sandwich_ennreal`, `PaperLib.Convex.lattice_sandwich_volumeReal`.
- **Mixed-integer lattice, measure & Hausdorff bridge**: `PaperLib.Convex.mixedIntLattice`,
  `PaperLib.Convex.mixedIntLattice_def`, `PaperLib.Convex.mem_mixedIntLattice_iff`,
  `PaperLib.Convex.isClosed_mixedIntLattice`, `PaperLib.Convex.mixedIntMeasure`,
  `PaperLib.Convex.mixedIntMeasure_def`, `PaperLib.Convex.mixedIntMeasure_apply`,
  `PaperLib.Convex.mixedIntMeasure_inter_mixedIntLattice`,
  `PaperLib.Convex.mixedIntMeasure_real_inter_mixedIntLattice`,
  `PaperLib.Convex.mixedIntMeasure_lt_top_of_isBounded`,
  `PaperLib.Convex.mixedIntMeasure_ne_top_of_isBounded`,
  `PaperLib.Convex.summable_volumeReal_preimage_prodMk`,
  `PaperLib.Convex.mixedIntMeasure_real_eq_tsum`, `PaperLib.Convex.mixedIntMeasure_eq_sum_finset`,
  `PaperLib.Convex.mixedIntMeasure_real_eq_sum_finset`,
  `PaperLib.Convex.euclideanHausdorffMeasure_toLp_image_eq_mixedIntMeasure`,
  `PaperLib.Convex.euclideanHausdorffMeasure_real_toLp_image_eq_mixedIntMeasure_real`.
- **Unimodular invariance & benchmarks**: `PaperLib.Convex.intMatrixLin`,
  `PaperLib.Convex.intMatrixLin_def`, `PaperLib.Convex.intMatrixLin_apply`,
  `PaperLib.Convex.intMatrixLin_intEuclideanVec`, `PaperLib.Convex.intMatrixLin_one`,
  `PaperLib.Convex.intMatrixLin_mul`, `PaperLib.Convex.unimodularEquiv`,
  `PaperLib.Convex.unimodularEquiv_def`, `PaperLib.Convex.unimodularEquiv_apply`,
  `PaperLib.Convex.unimodularEquiv_symm_apply`, `PaperLib.Convex.unimodularEquiv_image_intLattice`,
  `PaperLib.Convex.unimodularEquiv_symm_image_intLattice`, `PaperLib.Convex.unimodularProdEquiv`,
  `PaperLib.Convex.unimodularProdEquiv_def`, `PaperLib.Convex.unimodularProdEquiv_apply`,
  `PaperLib.Convex.unimodularProdEquiv_symm_apply`,
  `PaperLib.Convex.unimodularProdEquiv_image_mixedIntLattice`,
  `PaperLib.Convex.unimodularProdEquiv_symm_image_mixedIntLattice`,
  `PaperLib.Convex.mixedIntMeasure_image_unimodularProdEquiv`,
  `PaperLib.Convex.mixedIntMeasure_real_image_unimodularProdEquiv`,
  `PaperLib.Convex.mixedIntMeasure_image_unimodularProdEquiv_symm`,
  `PaperLib.Convex.mixedIntMeasure_real_image_unimodularProdEquiv_symm`,
  `PaperLib.Convex.minkowskiErosion_unitCenterCube_self`, `PaperLib.Convex.unitCenterCube_add_self`,
  `PaperLib.Convex.unitCenterCube_inter_intLattice`,
  `PaperLib.Convex.volumeReal_minkowskiErosion_unitCenterCube_self`,
  `PaperLib.Convex.ncard_unitCenterCube_inter_intLattice`,
  `PaperLib.Convex.mixedIntMeasure_unitCenterCube_prod`,
  `PaperLib.Convex.mixedIntMeasure_real_unitCenterCube_prod`.

## References

* Hongyu Cheng, Amitabh Basu, *Linear Threshold for Oertel's Conjecture on the Mixed-Integer
  Volume*, arXiv:2603.00286 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### Integer lattice, centered unit cube, and lattice sandwich (`PaperLib.Convex`) -/

namespace PaperLib.Convex

open _root_.Convex PaperLib.Set

section IntLattice

/-- Canonical embedding of an integer coordinate tuple `z : Fin n → ℤ` into
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intEuclideanVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

theorem intEuclideanVec_def {n : ℕ} (z : Fin n → ℤ) :
    intEuclideanVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl

@[simp, grind =]
theorem intEuclideanVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intEuclideanVec z i = (z i : ℝ) := rfl

@[simp]
theorem intEuclideanVec_zero {n : ℕ} : intEuclideanVec (0 : Fin n → ℤ) = 0 := by ext i; simp

@[simp]
theorem intEuclideanVec_add {n : ℕ} (z w : Fin n → ℤ) :
    intEuclideanVec (z + w) = intEuclideanVec z + intEuclideanVec w := by ext i; simp

@[simp]
theorem intEuclideanVec_neg {n : ℕ} (z : Fin n → ℤ) :
    intEuclideanVec (-z) = -intEuclideanVec z := by ext i; simp

@[simp]
theorem intEuclideanVec_sub {n : ℕ} (z w : Fin n → ℤ) :
    intEuclideanVec (z - w) = intEuclideanVec z - intEuclideanVec w := by ext i; simp

/-- The integer coordinate embedding `intEuclideanVec` is injective. -/
theorem intEuclideanVec_injective {n : ℕ} : Function.Injective (intEuclideanVec (n := n)) :=
  fun _ _ h ↦ funext fun i ↦
    Int.cast_injective (congr_arg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) h)

@[simp]
theorem intEuclideanVec_inj {n : ℕ} {z w : Fin n → ℤ} :
    intEuclideanVec z = intEuclideanVec w ↔ z = w := intEuclideanVec_injective.eq_iff

private theorem one_le_dist_intEuclideanVec_of_ne {n : ℕ} {z w : Fin n → ℤ} (h : z ≠ w) :
    1 ≤ dist (intEuclideanVec z) (intEuclideanVec w) := by
  have hex : ∃ i, z i ≠ w i := by by_contra hall; push Not at hall; exact h (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hcoord : (1 : ℝ) ≤ |(z i : ℝ) - (w i : ℝ)| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hi) : (1 : ℤ) ≤ |z i - w i|)
  calc (1 : ℝ) ≤ |(z i : ℝ) - (w i : ℝ)| := hcoord
    _ = ‖(intEuclideanVec z - intEuclideanVec w) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖intEuclideanVec z - intEuclideanVec w‖ := PiLp.norm_apply_le _ i
    _ = dist (intEuclideanVec z) (intEuclideanVec w) := (dist_eq_norm _ _).symm

/-- The standard integer lattice `ℤ^n` inside `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Set.range intEuclideanVec

theorem intLattice_def (n : ℕ) : intLattice n = Set.range intEuclideanVec := rfl

@[grind =]
theorem mem_intLattice_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ intLattice n ↔ ∃ z : Fin n → ℤ, u = intEuclideanVec z := by simp [intLattice, eq_comm]

/-- A vector in `EuclideanSpace ℝ (Fin n)` lies in `intLattice n` if and only if each coordinate is
an integer. -/
theorem mem_intLattice_iff_forall_exists_int {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ intLattice n ↔ ∀ i, ∃ k : ℤ, u i = k := by
  rw [mem_intLattice_iff]
  refine ⟨fun ⟨z, h⟩ i ↦ ⟨z i, h ▸ rfl⟩, fun h ↦ ?_⟩
  choose z hz using h; exact ⟨z, by ext i; exact hz i⟩

/-- The origin belongs to `intLattice n`. -/
theorem zero_mem_intLattice (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ intLattice n :=
  ⟨0, intEuclideanVec_zero⟩

/-- `intLattice n` is closed under vector addition. -/
theorem add_mem_intLattice {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ intLattice n) (hv : v ∈ intLattice n) : u + v ∈ intLattice n := by
  rcases mem_intLattice_iff.mp hu with ⟨z, rfl⟩; rcases mem_intLattice_iff.mp hv with ⟨w, rfl⟩
  exact mem_intLattice_iff.mpr ⟨z + w, (intEuclideanVec_add z w).symm⟩

/-- `intLattice n` is closed under negation. -/
theorem neg_mem_intLattice {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ intLattice n) :
    -u ∈ intLattice n := by
  rcases mem_intLattice_iff.mp hu with ⟨z, rfl⟩
  exact mem_intLattice_iff.mpr ⟨-z, (intEuclideanVec_neg z).symm⟩

/-- `intLattice n` is closed under subtraction. -/
theorem sub_mem_intLattice {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ intLattice n) (hv : v ∈ intLattice n) : u - v ∈ intLattice n := by
  rcases mem_intLattice_iff.mp hu with ⟨z, rfl⟩; rcases mem_intLattice_iff.mp hv with ⟨w, rfl⟩
  exact mem_intLattice_iff.mpr ⟨z - w, (intEuclideanVec_sub z w).symm⟩

/-- The integer lattice `intLattice n` is a closed subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_intLattice (n : ℕ) : IsClosed (intLattice n) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨u₁, hu₁_mem, hu₁_dist⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
  by_cases hxu₁ : x = u₁
  · exact hxu₁ ▸ hu₁_mem
  have hpos : 0 < min (1 / 2) (dist x u₁) := lt_min (by norm_num) (dist_pos.mpr hxu₁)
  obtain ⟨u₂, hu₂_mem, hu₂_dist⟩ := Metric.mem_closure_iff.mp hx _ hpos
  rcases mem_intLattice_iff.mp hu₁_mem with ⟨z₁, rfl⟩
  rcases mem_intLattice_iff.mp hu₂_mem with ⟨z₂, rfl⟩
  have hne : z₁ ≠ z₂ := fun h ↦
    lt_irrefl _ (lt_of_lt_of_le (h ▸ hu₂_dist) (min_le_right _ _))
  have hge := one_le_dist_intEuclideanVec_of_ne hne
  have hlt : dist (intEuclideanVec z₁) (intEuclideanVec z₂) < 1 :=
    calc dist (intEuclideanVec z₁) (intEuclideanVec z₂)
        ≤ dist (intEuclideanVec z₁) x + dist x (intEuclideanVec z₂) := dist_triangle _ _ _
      _ = dist x (intEuclideanVec z₁) + dist x (intEuclideanVec z₂) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hu₁_dist (lt_of_lt_of_le hu₂_dist (min_le_left _ _))
      _ = 1 := by norm_num
  linarith

/-- Any bounded set in `EuclideanSpace ℝ (Fin n)` meets `intLattice n` in a finite set. -/
theorem finite_inter_intLattice_of_isBounded {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded A) : (A ∩ intLattice n).Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let M : ℤ := ⌈max R 0⌉
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M
  refine (B.finite_toSet.image intEuclideanVec).subset ?_
  rintro u ⟨huA, huL⟩; rcases mem_intLattice_iff.mp huL with ⟨z, rfl⟩
  refine ⟨z, ?_, rfl⟩; rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hnorm : |(z i : ℝ)| ≤ max R 0 :=
    calc |(z i : ℝ)| = ‖intEuclideanVec z i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖intEuclideanVec z‖ := PiLp.norm_apply_le _ i
      _ ≤ R := by simpa [Metric.mem_closedBall] using hR huA
      _ ≤ max R 0 := le_max_left R 0
  obtain ⟨h1, h2⟩ := abs_le.mp (hnorm.trans (Int.le_ceil (max R 0)))
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end IntLattice

section UnitCenterCube

/-- The centered unit cube `[-1/2, 1/2]^n` of unit Lebesgue measure in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def unitCenterCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i, |u i| ≤ 1 / 2}

theorem unitCenterCube_def (n : ℕ) :
    unitCenterCube n = {u : EuclideanSpace ℝ (Fin n) | ∀ i, |u i| ≤ 1 / 2} := rfl

@[grind =]
theorem mem_unitCenterCube_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ unitCenterCube n ↔ ∀ i, |u i| ≤ 1 / 2 := Iff.rfl

/-- The origin lies in `unitCenterCube n`. -/
theorem zero_mem_unitCenterCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCenterCube n := fun _ ↦ by norm_num

/-- `unitCenterCube n` is origin-symmetric. -/
theorem neg_unitCenterCube (n : ℕ) : -unitCenterCube n = unitCenterCube n := by
  ext u; simp [mem_unitCenterCube_iff]

/-- The symmetric unit cube `[-1, 1]^n` equals `2 • unitCenterCube n`. -/
theorem symmUnitCube_eq_two_smul_unitCenterCube (n : ℕ) :
    symmUnitCube n = (2 : ℝ) • unitCenterCube n := by
  ext u; simp only [mem_symmUnitCube_iff, mem_smul_set, mem_unitCenterCube_iff]
  refine ⟨fun hu ↦ ⟨(1 / 2 : ℝ) • u, fun i ↦ ?_, by module⟩, fun ⟨v, hv, h⟩ ↦ h ▸ fun i ↦ ?_⟩
  · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hu i]
  · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hv i]

/-- The centered unit cube `[-1/2, 1/2]^n` equals `(1 / 2) • symmUnitCube n`. -/
theorem unitCenterCube_eq_half_smul_symmUnitCube (n : ℕ) :
    unitCenterCube n = (1 / 2 : ℝ) • symmUnitCube n := by
  rw [symmUnitCube_eq_two_smul_unitCenterCube, smul_smul]; norm_num

/-- `unitCenterCube n` is a full-dimensional convex body for every `n`. -/
theorem isConvexBody_unitCenterCube (n : ℕ) : IsConvexBody (unitCenterCube n) := by
  rw [unitCenterCube_eq_half_smul_symmUnitCube]
  exact (isConvexBody_symmUnitCube n).smul (by norm_num)

/-- `unitCenterCube n` is closed. -/
theorem isClosed_unitCenterCube (n : ℕ) : IsClosed (unitCenterCube n) :=
  (isConvexBody_unitCenterCube n).isClosed

/-- `unitCenterCube n` is compact. -/
theorem isCompact_unitCenterCube (n : ℕ) : IsCompact (unitCenterCube n) :=
  (isConvexBody_unitCenterCube n).isCompact

/-- `unitCenterCube n` is convex. -/
theorem convex_unitCenterCube (n : ℕ) : Convex ℝ (unitCenterCube n) :=
  (isConvexBody_unitCenterCube n).convex

/-- The interior of `unitCenterCube n` is the open cube `{u | ∀ i, |u i| < 1 / 2}`. -/
theorem interior_unitCenterCube (n : ℕ) :
    interior (unitCenterCube n) = {u | ∀ i, |u i| < 1 / 2} := by
  apply Subset.antisymm
  · intro u hu i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i δ)
    have hv_norm : ‖v‖ < ε := by
      have hsq : ‖v‖ ^ 2 = δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
        · simp [v, Real.norm_eq_abs, sq_abs]
        · intro j _ hji; simp [v, Pi.single_eq_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hv_eq : ‖v‖ = δ := by nlinarith [norm_nonneg v, hδ_pos]
      rw [hv_eq]; exact half_lt_self hε
    have hplus : u + v ∈ unitCenterCube n :=
      hball (by simpa [Metric.mem_ball, dist_self_add_left] using hv_norm)
    have hminus : u - v ∈ unitCenterCube n :=
      hball (by simpa [Metric.mem_ball, sub_eq_add_neg, dist_self_add_left] using hv_norm)
    have h1 : u i + δ ≤ 1 / 2 := by simpa [v] using (abs_le.mp (hplus i)).2
    have h2 : -(1 / 2) ≤ u i - δ := by simpa [v] using (abs_le.mp (hminus i)).1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · refine interior_maximal (fun u hu i ↦ (hu i).le) ?_
    rw [show {u : EuclideanSpace ℝ (Fin n) | ∀ i, |u i| < 1 / 2} =
        ⋂ i : Fin n, {u : EuclideanSpace ℝ (Fin n) | |u i| < 1 / 2} from by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- The Lebesgue measure of `unitCenterCube n` is `1`. -/
theorem volume_unitCenterCube (n : ℕ) : MeasureTheory.volume (unitCenterCube n) = 1 := by
  rw [unitCenterCube_eq_half_smul_symmUnitCube,
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
    finrank_euclideanSpace_fin, volume_symmUnitCube, ENNReal.ofReal_pow (by norm_num),
    show ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ by simp [ENNReal.ofReal_inv_of_pos],
    ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_pow]

/-- The real Lebesgue volume of `unitCenterCube n` is `1`. -/
theorem volumeReal_unitCenterCube (n : ℕ) : MeasureTheory.volume.real (unitCenterCube n) = 1 := by
  rw [measureReal_def, volume_unitCenterCube, ENNReal.toReal_one]

/-- The Lebesgue measure of `interior (unitCenterCube n)` is `1`. -/
theorem volume_interior_unitCenterCube (n : ℕ) :
    MeasureTheory.volume (interior (unitCenterCube n)) = 1 := by
  have hpre : interior (unitCenterCube n) = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [interior_unitCenterCube]; ext u; simp [MeasurableEquiv.toLp_symm_apply, abs_lt]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **Nearest-integer rounding**: for every `ζ : EuclideanSpace ℝ (Fin n)`, rounding each
coordinate via `⌊ζ i + 1 / 2⌋` produces `z : Fin n → ℤ` satisfying both
`intEuclideanVec z ∈ ζ +ᵥ unitCenterCube n` and `ζ ∈ intEuclideanVec z +ᵥ unitCenterCube n`. -/
theorem exists_mem_intLattice_mem_vadd_unitCenterCube {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n)) :
    ∃ z : Fin n → ℤ, intEuclideanVec z ∈ ζ +ᵥ unitCenterCube n ∧
      ζ ∈ intEuclideanVec z +ᵥ unitCenterCube n := by
  let z : Fin n → ℤ := fun i ↦ ⌊ζ i + 1 / 2⌋
  have hdiff (i : Fin n) : |(z i : ℝ) - ζ i| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (ζ i + 1 / 2)],
      by linarith [Int.floor_le (ζ i + 1 / 2)]⟩
  exact ⟨z, ⟨intEuclideanVec z - ζ, fun i ↦ by simpa using hdiff i, add_sub_cancel ζ _⟩,
    ⟨ζ - intEuclideanVec z, fun i ↦ by simpa [abs_sub_comm] using hdiff i,
      add_sub_cancel (intEuclideanVec z) ζ⟩⟩

end UnitCenterCube

section LatticeSandwich

private theorem disjoint_vadd_interior_unitCenterCube {n : ℕ} :
    Pairwise fun z₁ z₂ : Fin n → ℤ ↦
      Disjoint (intEuclideanVec z₁ +ᵥ interior (unitCenterCube n))
        (intEuclideanVec z₂ +ᵥ interior (unitCenterCube n)) := by
  intro z₁ z₂ hne; rw [Set.disjoint_left]; rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  rw [interior_unitCenterCube] at hu₁ hu₂; apply hne; ext i
  have hcoord : (z₁ i : ℝ) + u₁ i = (z₂ i : ℝ) + u₂ i := by
    simpa [vadd_eq_add] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq.symm
  have habs : |(z₁ i - z₂ i : ℤ)| < (1 : ℤ) := by
    have hreal : |((z₁ i - z₂ i : ℤ) : ℝ)| < 1 := by
      rw [Int.cast_sub, show (z₁ i : ℝ) - (z₂ i : ℝ) = u₂ i - u₁ i by linarith]
      calc |u₂ i - u₁ i| ≤ |u₂ i| + |u₁ i| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hu₂ i) (hu₁ i)
        _ = 1 := by norm_num
    exact_mod_cast hreal
  have hlt := abs_lt.mp habs; omega

/-- **Lower lattice sandwich inequality** in `ℝ≥0∞`: for any closed set `A` in
`EuclideanSpace ℝ (Fin n)`, the Lebesgue measure of `minkowskiErosion A (unitCenterCube n)` is at
most `(A ∩ intLattice n).encard`. -/
theorem volume_minkowskiErosion_le_encard_inter_intLattice {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    MeasureTheory.volume (minkowskiErosion A (unitCenterCube n)) ≤
      (A ∩ intLattice n).encard := by
  have hmeas_er : MeasurableSet (minkowskiErosion A (unitCenterCube n)) :=
    (isClosed_minkowskiErosion hA (unitCenterCube n)).measurableSet
  have hmeas_inter : MeasurableSet (A ∩ intLattice n) :=
    (hA.inter (isClosed_intLattice n)).measurableSet
  have hcount : ((A ∩ intLattice n).encard : ℝ≥0∞) = Measure.count (A ∩ intLattice n) :=
    (Measure.count_apply hmeas_inter).symm
  rw [hcount]
  by_cases hfin : (A ∩ intLattice n).Finite
  · rw [Measure.count_apply_finite' hfin hmeas_inter]
    have hcov : minkowskiErosion A (unitCenterCube n) ⊆
        ⋃ u ∈ hfin.toFinset, (u +ᵥ unitCenterCube n) := fun ζ hζ ↦ by
      obtain ⟨z, ⟨q, hq, hzq⟩, hζ_mem⟩ := exists_mem_intLattice_mem_vadd_unitCenterCube ζ
      exact mem_biUnion (hfin.mem_toFinset.mpr ⟨hzq ▸ hζ q hq, mem_intLattice_iff.mpr ⟨z, rfl⟩⟩)
        hζ_mem
    let oneFn : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := 1
    calc volume (minkowskiErosion A (unitCenterCube n))
        = ∫⁻ x, (minkowskiErosion A (unitCenterCube n)).indicator oneFn x :=
            (lintegral_indicator_one hmeas_er).symm
      _ ≤ ∫⁻ x, (⋃ u ∈ hfin.toFinset, (u +ᵥ unitCenterCube n)).indicator oneFn x :=
            lintegral_mono fun x ↦ indicator_le_indicator_of_subset hcov (fun _ ↦ zero_le) x
      _ = volume (⋃ u ∈ hfin.toFinset, (u +ᵥ unitCenterCube n)) :=
            lintegral_indicator_one (Finset.measurableSet_biUnion _ fun u _ ↦
              (isClosed_unitCenterCube n).vadd u |>.measurableSet)
      _ ≤ ∑ u ∈ hfin.toFinset, volume (u +ᵥ unitCenterCube n) := measure_biUnion_finset_le _ _
      _ = ∑ _u ∈ hfin.toFinset, (1 : ℝ≥0∞) := by simp [measure_vadd, volume_unitCenterCube]
      _ = hfin.toFinset.card := by simp
  · rw [Measure.count_apply_infinite hfin]; exact le_top

/-- **Upper lattice sandwich inequality** in `ℝ≥0∞`: for any closed set `A` in
`EuclideanSpace ℝ (Fin n)`, `(A ∩ intLattice n).encard ≤ volume (A + unitCenterCube n)`. -/
theorem encard_inter_intLattice_le_volume_add {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    (A ∩ intLattice n).encard ≤ MeasureTheory.volume (A + unitCenterCube n) := by
  have hmeas_add : MeasurableSet (A + unitCenterCube n) := by
    have hclosed : IsClosed (unitCenterCube n +ᵥ A) :=
      hA.vadd_left_of_isCompact (isCompact_unitCenterCube n)
    rw [vadd_eq_add, add_comm] at hclosed; exact hclosed.measurableSet
  let Z : Set (Fin n → ℤ) := intEuclideanVec ⁻¹' A
  have hbij : intEuclideanVec '' Z = A ∩ intLattice n := by
    ext u; simp only [Z, mem_image, mem_preimage, mem_inter_iff, mem_intLattice_iff]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨h ▸ hz, z, h.symm⟩, fun ⟨huA, z, h⟩ ↦ ⟨z, h ▸ huA, h.symm⟩⟩
  have hencard : ((A ∩ intLattice n).encard : ℝ≥0∞) = ∑' _ : Z, (1 : ℝ≥0∞) := by
    rw [← hbij, intEuclideanVec_injective.encard_image, encard, ENNReal.tsum_one]
  have hdisj : Pairwise fun z₁ z₂ : Z ↦
      Disjoint (intEuclideanVec z₁.val +ᵥ interior (unitCenterCube n))
        (intEuclideanVec z₂.val +ᵥ interior (unitCenterCube n)) :=
    fun _ _ hne ↦ disjoint_vadd_interior_unitCenterCube (Subtype.coe_ne_coe.mpr hne)
  have hmeas_z (z : Z) : MeasurableSet (intEuclideanVec z.val +ᵥ interior (unitCenterCube n)) :=
    (isOpen_interior.vadd (intEuclideanVec z.val)).measurableSet
  have hsub : (⋃ z : Z, intEuclideanVec z.val +ᵥ interior (unitCenterCube n)) ⊆
      A + unitCenterCube n := by
    rintro _ ⟨_, ⟨z, rfl⟩, q, hq, rfl⟩
    exact ⟨intEuclideanVec z.val, z.property, q, interior_subset hq, rfl⟩
  let oneFn : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := 1
  calc ((A ∩ intLattice n).encard : ℝ≥0∞)
      = ∑' z : Z, volume (intEuclideanVec z.val +ᵥ interior (unitCenterCube n)) := by
          simp only [measure_vadd, volume_interior_unitCenterCube, hencard]
    _ = volume (⋃ z : Z, intEuclideanVec z.val +ᵥ interior (unitCenterCube n)) :=
          (measure_iUnion hdisj hmeas_z).symm
    _ = ∫⁻ x, (⋃ z : Z, intEuclideanVec z.val +ᵥ interior (unitCenterCube n)).indicator oneFn x :=
          (lintegral_indicator_one (MeasurableSet.iUnion hmeas_z)).symm
    _ ≤ ∫⁻ x, (A + unitCenterCube n).indicator oneFn x :=
          lintegral_mono fun x ↦ indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) x
    _ = volume (A + unitCenterCube n) := lintegral_indicator_one hmeas_add

/-- **Lattice sandwich theorem** in `ℝ≥0∞`: for any closed set `A ⊆ EuclideanSpace ℝ (Fin n)`,
`volume (minkowskiErosion A (unitCenterCube n))` and `volume (A + unitCenterCube n)` sandwich
`(A ∩ intLattice n).encard`. -/
theorem lattice_sandwich_ennreal {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsClosed A) :
    MeasureTheory.volume (minkowskiErosion A (unitCenterCube n)) ≤ (A ∩ intLattice n).encard ∧
      (A ∩ intLattice n).encard ≤ MeasureTheory.volume (A + unitCenterCube n) :=
  ⟨volume_minkowskiErosion_le_encard_inter_intLattice hA, encard_inter_intLattice_le_volume_add hA⟩

/-- **Lattice sandwich theorem** in `ℝ` (`volume.real` and `ncard`): for any bounded closed set
`A ⊆ EuclideanSpace ℝ (Fin n)`, `(A ∩ intLattice n).ncard` is sandwiched between the real volumes
of `minkowskiErosion A (unitCenterCube n)` and `A + unitCenterCube n`. -/
theorem lattice_sandwich_volumeReal {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsClosed A) (hbdd : Bornology.IsBounded A) :
    MeasureTheory.volume.real (minkowskiErosion A (unitCenterCube n)) ≤
        ((A ∩ intLattice n).ncard : ℝ) ∧
      ((A ∩ intLattice n).ncard : ℝ) ≤
        MeasureTheory.volume.real (A + unitCenterCube n) := by
  obtain ⟨hle₁, hle₂⟩ := lattice_sandwich_ennreal hA
  have hfin : (A ∩ intLattice n).Finite := finite_inter_intLattice_of_isBounded hbdd
  have hcard_ne_top : ((A ∩ intLattice n).encard : ℝ≥0∞) ≠ ∞ := by
    rw [ne_eq, ENat.toENNReal_eq_top]; exact hfin.encard_lt_top.ne
  have hadd_ne_top : volume (A + unitCenterCube n) ≠ ∞ :=
    (hbdd.add (isConvexBody_unitCenterCube n).isBounded).measure_lt_top.ne
  have htoReal : (((A ∩ intLattice n).encard : ℝ≥0∞)).toReal = ((A ∩ intLattice n).ncard : ℝ) := by
    rw [hfin.encard_eq_coe_toFinset_card, ncard_eq_toFinset_card _ hfin]; simp
  exact ⟨htoReal ▸ ENNReal.toReal_mono hcard_ne_top hle₁,
    htoReal ▸ ENNReal.toReal_mono hadd_ne_top hle₂⟩

end LatticeSandwich

/-! ### Mixed-integer lattice, mixed-integer measure, Hausdorff bridge, and unimodularity -/

section MixedIntMeasure

/-- The mixed-integer lattice `ℤ^n × ℝ^d` inside
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)`. -/
@[expose] def mixedIntLattice (n d : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
  intLattice n ×ˢ Set.univ

theorem mixedIntLattice_def (n d : ℕ) : mixedIntLattice n d = intLattice n ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_mixedIntLattice_iff {n d : ℕ}
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)} :
    y ∈ mixedIntLattice n d ↔ y.1 ∈ intLattice n := by simp [mixedIntLattice]

/-- `mixedIntLattice n d` is closed in `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_mixedIntLattice (n d : ℕ) : IsClosed (mixedIntLattice n d) :=
  (isClosed_intLattice n).prod isClosed_univ

/-- The mixed-integer measure `H_d` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)`,
defined as the sum over `z : Fin n → ℤ` of the pushforward of `d`-dimensional Lebesgue measure
along the fiber inclusion `x ↦ (intEuclideanVec z, x)`. -/
@[expose] noncomputable def mixedIntMeasure (n d : ℕ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.Measure.sum fun z : Fin n → ℤ ↦
    MeasureTheory.Measure.map (Prod.mk (intEuclideanVec z)) MeasureTheory.volume

theorem mixedIntMeasure_def (n d : ℕ) :
    mixedIntMeasure n d = MeasureTheory.Measure.sum fun z : Fin n → ℤ ↦
      MeasureTheory.Measure.map (Prod.mk (intEuclideanVec z)) MeasureTheory.volume := rfl

/-- Evaluation of `mixedIntMeasure n d` on any set `A` as the countable sum of `d`-dimensional
Lebesgue measures of its integer fibers. -/
@[grind =]
theorem mixedIntMeasure_apply (n d : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntMeasure n d A =
      ∑' z : Fin n → ℤ, MeasureTheory.volume (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
  rw [mixedIntMeasure_def, Measure.sum_apply_of_countable]
  exact tsum_congr fun z ↦ (measurableEmbedding_prodMk_left (intEuclideanVec z)).map_apply volume A

/-- Intersecting a set with `mixedIntLattice n d` leaves its `mixedIntMeasure` unchanged. -/
@[simp]
theorem mixedIntMeasure_inter_mixedIntLattice (n d : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntMeasure n d (A ∩ mixedIntLattice n d) = mixedIntMeasure n d A := by
  rw [mixedIntMeasure_apply, mixedIntMeasure_apply]
  exact tsum_congr fun z ↦ congr_arg volume (by ext x; simp [mem_intLattice_iff])

/-- Intersecting a set with `mixedIntLattice n d` leaves its real `mixedIntMeasure` unchanged. -/
@[simp]
theorem mixedIntMeasure_real_inter_mixedIntLattice (n d : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    (mixedIntMeasure n d).real (A ∩ mixedIntLattice n d) = (mixedIntMeasure n d).real A := by
  rw [measureReal_def, mixedIntMeasure_inter_mixedIntLattice, measureReal_def]

/-- Every bounded set in `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)` has finite
`mixedIntMeasure`. -/
theorem mixedIntMeasure_lt_top_of_isBounded {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded A) : mixedIntMeasure n d A < ∞ := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hfst_bdd : Bornology.IsBounded (Prod.fst '' A) := by
    refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := 0) (r := R)) ?_
    rintro _ ⟨⟨u, x⟩, hux, rfl⟩
    have hnorm : max ‖u‖ ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, Prod.norm_def] using hR hux
    simpa [Metric.mem_closedBall] using le_trans (le_max_left _ _) hnorm
  have hsnd_bdd : Bornology.IsBounded (Prod.snd '' A) := by
    refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := 0) (r := R)) ?_
    rintro _ ⟨⟨u, x⟩, hux, rfl⟩
    have hnorm : max ‖u‖ ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, Prod.norm_def] using hR hux
    simpa [Metric.mem_closedBall] using le_trans (le_max_right _ _) hnorm
  have hfin_z : (intEuclideanVec ⁻¹' (Prod.fst '' A ∩ intLattice n)).Finite :=
    (finite_inter_intLattice_of_isBounded hfst_bdd).preimage intEuclideanVec_injective.injOn
  rw [mixedIntMeasure_apply, tsum_eq_sum (s := hfin_z.toFinset)]
  · refine ENNReal.sum_lt_top.mpr fun z _ ↦ lt_of_le_of_lt (measure_mono ?_) hsnd_bdd.measure_lt_top
    exact fun x hx ↦ ⟨(intEuclideanVec z, x), hx, rfl⟩
  · intro z hz
    have hempty : Prod.mk (intEuclideanVec z) ⁻¹' A = ∅ := by
      ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun hx ↦ hz (hfin_z.mem_toFinset.mpr ⟨⟨(intEuclideanVec z, x), hx, rfl⟩, ⟨z, rfl⟩⟩)
    simp [hempty]

/-- Every bounded set has `mixedIntMeasure` not equal to `∞`. -/
theorem mixedIntMeasure_ne_top_of_isBounded {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded A) : mixedIntMeasure n d A ≠ ∞ :=
  (mixedIntMeasure_lt_top_of_isBounded hbdd).ne

/-- When `mixedIntMeasure n d A ≠ ∞`, the real fiber volumes
`z ↦ volume.real (Prod.mk (intEuclideanVec z) ⁻¹' A)` are summable. -/
theorem summable_volumeReal_preimage_prodMk {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hfin : mixedIntMeasure n d A ≠ ∞) :
    Summable fun z : Fin n → ℤ ↦ MeasureTheory.volume.real (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
  rw [mixedIntMeasure_apply] at hfin
  have hterm (z : Fin n → ℤ) : volume (Prod.mk (intEuclideanVec z) ⁻¹' A) ≠ ∞ :=
    ne_top_of_tsum_ne_top hfin z
  refine NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ?_)
  simpa only [ENNReal.coe_toNNReal (hterm _)] using hfin

/-- When `mixedIntMeasure n d A ≠ ∞`, `(mixedIntMeasure n d).real A` equals the `tsum` of the real
`d`-dimensional Lebesgue volumes of the integer fibers of `A`. -/
theorem mixedIntMeasure_real_eq_tsum {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hfin : mixedIntMeasure n d A ≠ ∞) :
    (mixedIntMeasure n d).real A =
      ∑' z : Fin n → ℤ, MeasureTheory.volume.real (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
  rw [measureReal_def, mixedIntMeasure_apply]; rw [mixedIntMeasure_apply] at hfin
  rw [ENNReal.tsum_toReal_eq fun z ↦ ne_top_of_tsum_ne_top hfin z]; rfl

/-- If all integer fibers of `A` outside a finite set `F` are empty, `mixedIntMeasure n d A` reduces
to the finite sum over `F`. -/
theorem mixedIntMeasure_eq_sum_finset {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))} (F : Finset (Fin n → ℤ))
    (hsupp : ∀ z ∉ F, Prod.mk (intEuclideanVec z) ⁻¹' A = ∅) :
    mixedIntMeasure n d A =
      ∑ z ∈ F, MeasureTheory.volume (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
  rw [mixedIntMeasure_apply]; exact tsum_eq_sum fun z hz ↦ by simp [hsupp z hz]

/-- If all integer fibers of `A` outside a finite set `F` are empty and `mixedIntMeasure n d A ≠ ∞`,
`(mixedIntMeasure n d).real A` reduces to the finite sum of real fiber volumes over `F`. -/
theorem mixedIntMeasure_real_eq_sum_finset {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))} (F : Finset (Fin n → ℤ))
    (hsupp : ∀ z ∉ F, Prod.mk (intEuclideanVec z) ⁻¹' A = ∅) (hfin : mixedIntMeasure n d A ≠ ∞) :
    (mixedIntMeasure n d).real A =
      ∑ z ∈ F, MeasureTheory.volume.real (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
  rw [mixedIntMeasure_real_eq_tsum hfin]; exact tsum_eq_sum fun z hz ↦ by simp [hsupp z hz]

private theorem isometry_toLp_prodMk {n d : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (p, x)) := by
  refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (p, x₁) - WithLp.toLp 2 (p, x₂)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (p, x₁) - WithLp.toLp 2 (p, x₂)), norm_nonneg (x₁ - x₂)]

/-- **Euclidean Hausdorff measure identification**: for any Borel measurable set
`A ⊆ mixedIntLattice n d`, the `d`-dimensional Euclidean Hausdorff measure of its `L²`-product image
`WithLp.toLp 2 '' A` equals `mixedIntMeasure n d A`. -/
theorem euclideanHausdorffMeasure_toLp_image_eq_mixedIntMeasure {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ mixedIntLattice n d) :
    MeasureTheory.Measure.euclideanHausdorffMeasure d (WithLp.toLp 2 '' A) =
      mixedIntMeasure n d A := by
  let ι (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin d) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ WithLp.toLp 2 (intEuclideanVec z, x)
  have hiso (z : Fin n → ℤ) : Isometry (ι z) := isometry_toLp_prodMk (intEuclideanVec z)
  have hemb (z : Fin n → ℤ) : MeasurableEmbedding (ι z) :=
    (hiso z).isClosedEmbedding.measurableEmbedding
  have hdecomp : WithLp.toLp 2 '' A =
      ⋃ z : Fin n → ℤ, ι z '' (Prod.mk (intEuclideanVec z) ⁻¹' A) := by
    ext w; simp only [mem_image, mem_iUnion, mem_preimage, ι]; constructor
    · rintro ⟨⟨u, x⟩, hux, rfl⟩
      rcases mem_intLattice_iff.mp (mem_mixedIntLattice_iff.mp (hA_sub hux)) with ⟨z, rfl⟩
      exact ⟨z, x, hux, rfl⟩
    · rintro ⟨z, x, hzx, rfl⟩; exact ⟨(intEuclideanVec z, x), hzx, rfl⟩
  have hdisj : Pairwise fun z₁ z₂ : Fin n → ℤ ↦
      Disjoint (ι z₁ '' (Prod.mk (intEuclideanVec z₁) ⁻¹' A))
        (ι z₂ '' (Prod.mk (intEuclideanVec z₂) ⁻¹' A)) := by
    intro z₁ z₂ hne; rw [Set.disjoint_left]; rintro w ⟨x₁, _, rfl⟩ ⟨x₂, _, heq⟩
    exact hne (intEuclideanVec_injective (congr_arg (fun q ↦ (WithLp.ofLp q).1) heq.symm))
  have hmeas (z : Fin n → ℤ) : MeasurableSet (ι z '' (Prod.mk (intEuclideanVec z) ⁻¹' A)) :=
    (hemb z).measurableSet_image.mpr (hA_meas.preimage (measurable_const.prodMk measurable_id))
  rw [hdecomp, measure_iUnion hdisj hmeas, mixedIntMeasure_apply]
  refine tsum_congr fun z ↦ ?_
  rw [(hiso z).euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- Real-valued form of `euclideanHausdorffMeasure_toLp_image_eq_mixedIntMeasure`. -/
theorem euclideanHausdorffMeasure_real_toLp_image_eq_mixedIntMeasure_real {n d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ mixedIntLattice n d) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure d).real (WithLp.toLp 2 '' A) =
      (mixedIntMeasure n d).real A := by
  rw [measureReal_def, euclideanHausdorffMeasure_toLp_image_eq_mixedIntMeasure hA_meas hA_sub,
    measureReal_def]

end MixedIntMeasure

section UnimodularInvariance

/-- Continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` induced by an integer matrix
`U : Matrix (Fin n) (Fin n) ℤ`. -/
@[expose] noncomputable def intMatrixLin {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (U.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap

theorem intMatrixLin_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixLin U =
      (Matrix.toEuclideanLin (U.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap := rfl

@[simp, grind =]
theorem intMatrixLin_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    intMatrixLin U u i = ∑ j : Fin n, (U i j : ℝ) * u j := by
  simp [intMatrixLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `intMatrixLin U` intertwines `intEuclideanVec` with integer matrix-vector multiplication. -/
@[simp]
theorem intMatrixLin_intEuclideanVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    intMatrixLin U (intEuclideanVec z) = intEuclideanVec (U *ᵥ z) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- The identity integer matrix induces the identity continuous linear map. -/
@[simp]
theorem intMatrixLin_one {n : ℕ} :
    intMatrixLin (1 : Matrix (Fin n) (Fin n) ℤ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext u i; simp [Matrix.one_apply]

/-- `intMatrixLin` respects matrix multiplication. -/
@[simp]
theorem intMatrixLin_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixLin (U * V) = (intMatrixLin U).comp (intMatrixLin V) := by
  ext u i
  simp only [intMatrixLin_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    ContinuousLinearMap.comp_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin n)` induced by a unimodular integer
matrix `U` (`|U.det| = 1`), with forward map `intMatrixLin U` and inverse `intMatrixLin U⁻¹`. -/
@[expose] noncomputable def unimodularEquiv {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hu : IsUnit U.det := Int.isUnit_iff_abs_eq.mpr hU
  ContinuousLinearEquiv.ofContinuousLinearMap (intMatrixLin U) (intMatrixLin U⁻¹)
    (by rw [← intMatrixLin_mul, U.mul_nonsing_inv hu, intMatrixLin_one])
    (by rw [← intMatrixLin_mul, U.nonsing_inv_mul hu, intMatrixLin_one])

theorem unimodularEquiv_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1) :
    (unimodularEquiv U hU : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      intMatrixLin U := rfl

@[simp, grind =]
theorem unimodularEquiv_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1)
    (u : EuclideanSpace ℝ (Fin n)) : unimodularEquiv U hU u = intMatrixLin U u := rfl

@[simp, grind =]
theorem unimodularEquiv_symm_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1)
    (u : EuclideanSpace ℝ (Fin n)) : (unimodularEquiv U hU).symm u = intMatrixLin U⁻¹ u := rfl

/-- A unimodular integer matrix maps `intLattice n` bijectively onto itself. -/
theorem unimodularEquiv_image_intLattice {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) : unimodularEquiv U hU '' intLattice n = intLattice n := by
  have hu : IsUnit U.det := Int.isUnit_iff_abs_eq.mpr hU
  ext u; simp only [mem_image, mem_intLattice_iff, unimodularEquiv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨U *ᵥ z, intMatrixLin_intEuclideanVec U z⟩
  · rintro ⟨z, rfl⟩; refine ⟨intEuclideanVec (U⁻¹ *ᵥ z), ⟨U⁻¹ *ᵥ z, rfl⟩, ?_⟩
    rw [intMatrixLin_intEuclideanVec, Matrix.mulVec_mulVec, U.mul_nonsing_inv hu, Matrix.one_mulVec]

/-- The inverse of `unimodularEquiv U hU` also maps `intLattice n` onto itself. -/
theorem unimodularEquiv_symm_image_intLattice {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) : (unimodularEquiv U hU).symm '' intLattice n = intLattice n := by
  conv_lhs => rw [← unimodularEquiv_image_intLattice U hU]
  ext u; simp

/-- Continuous linear equivalence `(z, x) ↦ (U z, x)` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)` induced by a unimodular matrix `U`. -/
@[expose] noncomputable def unimodularProdEquiv {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
  (unimodularEquiv U hU).prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))

theorem unimodularProdEquiv_def {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1) :
    unimodularProdEquiv (d := d) U hU =
      (unimodularEquiv U hU).prodCongr
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) := rfl

@[simp, grind =]
theorem unimodularProdEquiv_apply {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    unimodularProdEquiv U hU y = (intMatrixLin U y.1, y.2) := rfl

@[simp, grind =]
theorem unimodularProdEquiv_symm_apply {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (unimodularProdEquiv U hU).symm y = (intMatrixLin U⁻¹ y.1, y.2) := rfl

/-- `unimodularProdEquiv U hU` preserves `mixedIntLattice n d`. -/
theorem unimodularProdEquiv_image_mixedIntLattice {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) :
    unimodularProdEquiv (d := d) U hU '' mixedIntLattice n d = mixedIntLattice n d := by
  have himg := unimodularEquiv_image_intLattice U hU
  ext ⟨u, x⟩; constructor
  · rintro ⟨⟨v, _⟩, hv, heq⟩
    exact mem_mixedIntLattice_iff.mpr
      (himg ▸ ⟨v, mem_mixedIntLattice_iff.mp hv, congr_arg Prod.fst heq⟩)
  · intro hu_mem
    rcases himg.symm ▸ mem_mixedIntLattice_iff.mp hu_mem with ⟨v, hvL, rfl⟩
    exact ⟨(v, x), mem_mixedIntLattice_iff.mpr hvL, rfl⟩

/-- `(unimodularProdEquiv U hU).symm` preserves `mixedIntLattice n d`. -/
theorem unimodularProdEquiv_symm_image_mixedIntLattice {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) :
    (unimodularProdEquiv (d := d) U hU).symm '' mixedIntLattice n d = mixedIntLattice n d := by
  conv_lhs => rw [← unimodularProdEquiv_image_mixedIntLattice (d := d) U hU]
  ext y; simp

/-- **Unimodular invariance of `mixedIntMeasure`**: for any unimodular matrix `U` (`|U.det| = 1`)
and any set `A`, `mixedIntMeasure n d (unimodularProdEquiv U hU '' A) = mixedIntMeasure n d A`. -/
@[simp]
theorem mixedIntMeasure_image_unimodularProdEquiv {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntMeasure n d (unimodularProdEquiv U hU '' A) = mixedIntMeasure n d A := by
  have hu : IsUnit U.det := Int.isUnit_iff_abs_eq.mpr hU
  let eZ : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun z ↦ U⁻¹ *ᵥ z
      invFun := fun z ↦ U *ᵥ z
      left_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, U.mul_nonsing_inv hu, Matrix.one_mulVec]
      right_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, U.nonsing_inv_mul hu, Matrix.one_mulVec] }
  rw [mixedIntMeasure_apply, mixedIntMeasure_apply]
  have hfib (z : Fin n → ℤ) :
      Prod.mk (intEuclideanVec z) ⁻¹' (unimodularProdEquiv U hU '' A) =
        Prod.mk (intEuclideanVec (eZ z)) ⁻¹' A := by
    ext x; simp only [mem_preimage, mem_image]; constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hsymm := congr_arg (unimodularProdEquiv U hU).symm hy_eq
      rw [ContinuousLinearEquiv.symm_apply_apply] at hsymm
      simpa [eZ, hsymm] using hy
    · intro hmem; refine ⟨(intEuclideanVec (eZ z), x), hmem, ?_⟩
      simp [eZ, Matrix.mulVec_mulVec, U.mul_nonsing_inv hu]
  simp_rw [hfib]
  exact eZ.tsum_eq fun w ↦ volume (Prod.mk (intEuclideanVec w) ⁻¹' A)

/-- **Unimodular invariance of `(mixedIntMeasure n d).real`**. -/
@[simp]
theorem mixedIntMeasure_real_image_unimodularProdEquiv {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    (mixedIntMeasure n d).real (unimodularProdEquiv U hU '' A) = (mixedIntMeasure n d).real A := by
  rw [measureReal_def, mixedIntMeasure_image_unimodularProdEquiv, measureReal_def]

/-- Invariance of `mixedIntMeasure` under `(unimodularProdEquiv U hU).symm`. -/
@[simp]
theorem mixedIntMeasure_image_unimodularProdEquiv_symm {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : |U.det| = 1) (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntMeasure n d ((unimodularProdEquiv U hU).symm '' A) = mixedIntMeasure n d A := by
  rw [← mixedIntMeasure_image_unimodularProdEquiv U hU ((unimodularProdEquiv U hU).symm '' A),
    ContinuousLinearEquiv.image_symm_image]

/-- Invariance of `(mixedIntMeasure n d).real` under `(unimodularProdEquiv U hU).symm`. -/
@[simp]
theorem mixedIntMeasure_real_image_unimodularProdEquiv_symm {n d : ℕ}
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1)
    (A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    (mixedIntMeasure n d).real ((unimodularProdEquiv U hU).symm '' A) =
      (mixedIntMeasure n d).real A := by
  rw [measureReal_def, mixedIntMeasure_image_unimodularProdEquiv_symm, measureReal_def]

end UnimodularInvariance

/-! ### Concrete benchmarks on `unitCenterCube` -/

section Benchmarks

/-- Eroding `unitCenterCube n` by itself yields `{0}` for every `n`. -/
@[simp]
theorem minkowskiErosion_unitCenterCube_self (n : ℕ) :
    minkowskiErosion (unitCenterCube n) (unitCenterCube n) = {0} := by
  ext z; simp only [mem_minkowskiErosion_iff, mem_unitCenterCube_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h b hb i ↦ by subst h; simpa using hb i⟩
  ext i
  let ePos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 / 2 : ℝ))
  let eNeg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (-1 / 2 : ℝ))
  have hpos_mem : ∀ j, |ePos j| ≤ 1 / 2 := fun j ↦ by by_cases hji : j = i <;> simp [ePos, hji]
  have hneg_mem : ∀ j, |eNeg j| ≤ 1 / 2 := fun j ↦ by
    by_cases hji : j = i
    · simp [eNeg, hji]; norm_num
    · simp [eNeg, hji]
  have h1 : z i + 1 / 2 ≤ 1 / 2 := by simpa [ePos] using (abs_le.mp (hz ePos hpos_mem i)).2
  have h2 : -(1 / 2) ≤ z i + (-1 / 2) := by simpa [eNeg] using (abs_le.mp (hz eNeg hneg_mem i)).1
  simp only [PiLp.zero_apply]; linarith

/-- The Minkowski sum `unitCenterCube n + unitCenterCube n` equals `symmUnitCube n`. -/
@[simp]
theorem unitCenterCube_add_self (n : ℕ) :
    unitCenterCube n + unitCenterCube n = symmUnitCube n := by
  ext u; simp only [mem_add, mem_unitCenterCube_iff, mem_symmUnitCube_iff]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    calc |a i + b i| ≤ |a i| + |b i| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (ha i) (hb i)
      _ = 1 := by norm_num
  · intro hu
    refine ⟨(1 / 2 : ℝ) • u, fun i ↦ ?_, (1 / 2 : ℝ) • u, fun i ↦ ?_, by module⟩ <;>
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [hu i]

/-- The only integer lattice point inside `unitCenterCube n` is `0`. -/
@[simp]
theorem unitCenterCube_inter_intLattice (n : ℕ) :
    unitCenterCube n ∩ intLattice n = {0} := by
  ext u; simp only [mem_inter_iff, mem_unitCenterCube_iff, mem_intLattice_iff, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨zero_mem_unitCenterCube n, 0, intEuclideanVec_zero.symm⟩⟩
  rintro ⟨hu, z, rfl⟩; ext i
  have hui : |(z i : ℝ)| ≤ 1 / 2 := hu i
  have h : (2 : ℤ) * |z i| ≤ 1 := by exact_mod_cast (show (2 : ℝ) * |(z i : ℝ)| ≤ 1 by linarith)
  have hnn : 0 ≤ |z i| := abs_nonneg (z i)
  simp [abs_eq_zero.mp (show |z i| = 0 by omega)]

/-- For `n ≥ 1`, the eroded cube `minkowskiErosion (unitCenterCube n) (unitCenterCube n)` has real
Lebesgue volume `0`, showing strictness of the lower lattice sandwich inequality. -/
theorem volumeReal_minkowskiErosion_unitCenterCube_self (n : ℕ) [NeZero n] :
    MeasureTheory.volume.real (minkowskiErosion (unitCenterCube n) (unitCenterCube n)) = 0 := by
  rw [minkowskiErosion_unitCenterCube_self, measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- `unitCenterCube n` contains exactly `1` integer lattice point (`ncard = 1`). -/
theorem ncard_unitCenterCube_inter_intLattice (n : ℕ) :
    (unitCenterCube n ∩ intLattice n).ncard = 1 := by
  rw [unitCenterCube_inter_intLattice, ncard_singleton]

/-- On the product cube `unitCenterCube n ×ˢ unitCenterCube d`, `mixedIntMeasure n d` evaluates to
`1`. -/
@[simp]
theorem mixedIntMeasure_unitCenterCube_prod (n d : ℕ) :
    mixedIntMeasure n d (unitCenterCube n ×ˢ unitCenterCube d) = 1 := by
  rw [mixedIntMeasure_eq_sum_finset {0}]
  · simp [zero_mem_unitCenterCube, volume_unitCenterCube]
  · intro z hz; rw [Finset.mem_singleton] at hz; ext x
    simp only [mem_preimage, mem_prod, mem_empty_iff_false, iff_false, not_and]
    intro hmem _
    have h0 : intEuclideanVec z ∈ unitCenterCube n ∩ intLattice n := ⟨hmem, z, rfl⟩
    rw [unitCenterCube_inter_intLattice, mem_singleton_iff, ← intEuclideanVec_zero,
      intEuclideanVec_inj] at h0
    exact (hz h0).elim

/-- Real-valued benchmark: on `unitCenterCube n ×ˢ unitCenterCube d`, `(mixedIntMeasure n d).real`
evaluates to `1`. -/
@[simp]
theorem mixedIntMeasure_real_unitCenterCube_prod (n d : ℕ) :
    (mixedIntMeasure n d).real (unitCenterCube n ×ˢ unitCenterCube d) = 1 := by
  rw [measureReal_def, mixedIntMeasure_unitCenterCube_prod, ENNReal.toReal_one]

end Benchmarks

end PaperLib.Convex
