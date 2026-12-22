module

public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Real
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Lattice Packing Density, Lattice Similarity, and the Euclidean Leech Lattice

This module develops standard Lean axioms for optimal Euclidean lattice sphere packings and
canonically realizes the $24$-dimensional Leech lattice in `EuclideanSpace ℝ (Fin 24)`:
minimal nonzero lattice norm `ZLattice.minNorm` and attained vector `ZLattice.minVector`,
lattice packing densities `ZLattice.packingDensity` and `ZLattice.canonicalPackingDensity`,
lattice similarity `ZLattice.AreSimilar` and similarity invariance of canonical packing density,
densest/unique-densest predicates `ZLattice.IsDensestLattice` and `ZLattice.IsUniqueDensestLattice`
with $1$-dimensional uniqueness of $\mathbb{Z}$, and the
canonical realization `TauCeti.euclideanLeechLattice` (even, unimodular, covolume $1$, minimal
norm $2$, canonical density $\pi^{12} / 12!$, kissing number $196560$).

## Main declarations

- `ZLattice.minNorm`, `ZLattice.minVector`, `ZLattice.norm_minVector`, `ZLattice.minNorm_pos`,
  `ZLattice.minNorm_span_orthonormalBasis`, `ZLattice.isSpherePacking_iff_le_minNorm_div_two`,
  `ZLattice.contactNeighbors_minNorm_div_two_zero`, `ZLattice.contactDegree_minNorm_div_two_zero`.
- `ZLattice.packingDensity`, `ZLattice.packingDensity_le_one`, `ZLattice.canonicalPackingDensity`,
  `ZLattice.packingDensity_le_canonicalPackingDensity`,
  `ZLattice.canonicalPackingDensity_eq_mul_volume_unitBall`.
- `ZLattice.AreSimilar`, `ZLattice.AreSimilar.canonicalPackingDensity_eq`,
  `ZLattice.IsDensestLattice`, `ZLattice.IsUniqueDensestLattice`,
  `ZLattice.isUniqueDensestLattice_span_basisFun_one`.
- `TauCeti.euclideanLeechEmbedding`, `TauCeti.euclideanLeechLattice`,
  `TauCeti.isEven_euclideanLeechLattice`, `TauCeti.covolume_euclideanLeechLattice`,
  `TauCeti.isUnimodular_euclideanLeechLattice`, `TauCeti.minNorm_euclideanLeechLattice`,
  `TauCeti.isSpherePacking_euclideanLeechLattice`,
  `TauCeti.canonicalPackingDensity_euclideanLeechLattice`,
  `TauCeti.contactDegree_euclideanLeechLattice_zero`.
-/

public section

noncomputable section

open EuclideanGeometry MeasureTheory Metric Module Set Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### Minimal nonzero lattice norm, shells, and maximal sphere-packing radius -/

section MinNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Minimal norm $\inf_{v \in L \setminus \{0\}} \lVert v \rVert$ of a nonzero vector in $L \le E$,
taking the Mathlib convention `sInf ∅ = 0` on $L = \bot$ (`ZLattice.minNorm_bot`). -/
@[expose]
def minNorm (L : Submodule ℤ E) : ℝ := sInf ((‖·‖) '' ((L : Set E) \ {0}))

/-- Unfolding identity for `ZLattice.minNorm`. -/
theorem minNorm_def (L : Submodule ℤ E) : minNorm L = sInf ((‖·‖) '' ((L : Set E) \ {0})) := (rfl)

/-- On the trivial submodule $\bot$, `minNorm` vanishes. -/
@[simp, grind =]
theorem minNorm_bot : minNorm (⊥ : Submodule ℤ E) = 0 := by
  have hempty : ((⊥ : Submodule ℤ E) : Set E) \ {0} = ∅ := by ext x; simp
  rw [minNorm_def, hempty, Set.image_empty, Real.sInf_empty]

/-- `minNorm L` is always nonnegative. -/
theorem minNorm_nonneg (L : Submodule ℤ E) : 0 ≤ minNorm L :=
  minNorm_def L ▸ Real.sInf_nonneg (by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg v)

/-- Every nonzero vector $v \in L$ has norm at least `minNorm L`. -/
theorem minNorm_le_norm {L : Submodule ℤ E} {v : E} (hv : v ∈ L) (hne : v ≠ 0) :
    minNorm L ≤ ‖v‖ :=
  minNorm_def L ▸ csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg w⟩ ⟨v, ⟨hv, hne⟩, rfl⟩

/-- Any nonzero shell of squared norm strictly below `minNorm L ^ 2` is empty. -/
theorem shell_eq_empty_of_lt_minNorm_sq (L : Submodule ℤ E) {t : ℝ} (ht0 : t ≠ 0)
    (ht : t < minNorm L ^ 2) : shell L t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
  obtain ⟨hvL, hvt⟩ := mem_shell.mp hv
  have hv0 : v ≠ 0 := by rintro rfl; exact ht0 (by simpa using hvt.symm)
  linarith [pow_le_pow_left₀ (minNorm_nonneg L) (minNorm_le_norm hvL hv0) 2]

/-- Every discrete full-rank $\mathbb{Z}$-lattice in a nontrivial space has a nonzero vector. -/
theorem exists_mem_ne_zero [NormedSpace ℝ E] [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : ∃ v ∈ L, v ≠ 0 := by
  refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ ?_
  have hspan := IsZLattice.span_top (K := ℝ) (L := L)
  simp [hbot] at hspan

section ProperFullLattice

variable [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Every discrete full-rank $\mathbb{Z}$-lattice in a proper nontrivial space attains `minNorm`. -/
theorem exists_mem_ne_zero_norm_eq_minNorm : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = minNorm L := by
  obtain ⟨v₀, hv₀L, hv₀0⟩ := exists_mem_ne_zero L
  let S : Set E := (closedBall (0 : E) ‖v₀‖ ∩ (L : Set E)) \ {0}
  have hS_fin : S.Finite :=
    (L.toAddSubgroup.finite_inter (isBounded_closedBall (x := (0 : E)) (r := ‖v₀‖))).sdiff
  have hv₀S : v₀ ∈ S := ⟨⟨by simp, hv₀L⟩, hv₀0⟩
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (‖·‖) hS_fin ⟨v₀, hv₀S⟩
  refine ⟨v, hvS.1.2, hvS.2, le_antisymm ?_ (minNorm_le_norm hvS.1.2 hvS.2)⟩
  rw [minNorm_def]; refine le_csInf ⟨‖v₀‖, v₀, ⟨hv₀L, hv₀0⟩, rfl⟩ ?_
  rintro _ ⟨w, ⟨hwL, hw0⟩, rfl⟩
  by_cases hw : ‖w‖ ≤ ‖v₀‖
  · exact hvmin w ⟨⟨by simpa [mem_closedBall_zero_iff] using hw, hwL⟩, hw0⟩
  · exact (hvmin v₀ hv₀S).trans (le_of_not_ge hw)

/-- A chosen nonzero vector of `L` attaining `ZLattice.minNorm L`. -/
def minVector : E := (exists_mem_ne_zero_norm_eq_minNorm L).choose

/-- `minVector L` belongs to `L`. -/
theorem minVector_mem : minVector L ∈ L := (exists_mem_ne_zero_norm_eq_minNorm L).choose_spec.1

/-- `minVector L` is nonzero. -/
theorem minVector_ne_zero : minVector L ≠ 0 :=
  (exists_mem_ne_zero_norm_eq_minNorm L).choose_spec.2.1

/-- `minVector L` has norm equal to `minNorm L`. -/
@[simp, grind =]
theorem norm_minVector : ‖minVector L‖ = minNorm L :=
  (exists_mem_ne_zero_norm_eq_minNorm L).choose_spec.2.2

/-- `minNorm L` is strictly positive for a discrete full-rank lattice in a nontrivial space. -/
theorem minNorm_pos : 0 < minNorm L := norm_minVector L ▸ norm_pos_iff.mpr (minVector_ne_zero L)

/-- $r \le \mathrm{minNorm}(L)$ iff $r \le \lVert v \rVert$ for every nonzero $v \in L$. -/
theorem le_minNorm_iff {r : ℝ} : r ≤ minNorm L ↔ ∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖ :=
  ⟨fun hr _ hv hne ↦ hr.trans (minNorm_le_norm hv hne),
    fun h ↦ norm_minVector L ▸ h (minVector L) (minVector_mem L) (minVector_ne_zero L)⟩

/-- `minVector L` belongs to the minimal nonzero shell `shell L (minNorm L ^ 2)`. -/
theorem minVector_mem_shell_minNorm_sq : minVector L ∈ shell L (minNorm L ^ 2) :=
  mem_shell.mpr ⟨minVector_mem L, by rw [norm_minVector]⟩

/-- The representation number of the minimal nonzero shell `minNorm L ^ 2` is strictly positive. -/
theorem representationNumber_minNorm_sq_pos : 0 < representationNumber L (minNorm L ^ 2) :=
  (representationNumber_def L _) ▸ (Set.ncard_pos (finite_shell L _)).mpr
    ⟨minVector L, minVector_mem_shell_minNorm_sq L⟩

/-- $(L : \mathrm{Set}\,E)$ is a radius-$r$ sphere packing iff $0 < r \le \mathrm{minNorm}(L)/2$. -/
theorem isSpherePacking_iff_le_minNorm_div_two {r : ℝ} :
    IsSpherePacking r (L : Set E) ↔ 0 < r ∧ r ≤ minNorm L / 2 := by
  rw [isSpherePacking_iff]
  refine ⟨fun ⟨hr, hpair⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hle⟩ ↦ ⟨hr, fun x hx y hy hxy ↦ ?_⟩⟩
  · have hd : 2 * r ≤ dist (minVector L) 0 :=
      hpair (minVector_mem L) L.zero_mem (minVector_ne_zero L)
    rw [dist_zero_right, norm_minVector] at hd; linarith
  · change 2 * r ≤ dist x y
    rw [dist_eq_norm]; linarith [minNorm_le_norm (L.sub_mem hx hy) (sub_ne_zero.mpr hxy)]

/-- Open balls of maximal packing radius `minNorm L / 2` centered at `L` form a sphere packing. -/
theorem isSpherePacking_minNorm_div_two : IsSpherePacking (minNorm L / 2) (L : Set E) :=
  (isSpherePacking_iff_le_minNorm_div_two L).mpr ⟨half_pos (minNorm_pos L), le_rfl⟩

/-- At radius `minNorm L / 2`, the origin contact neighborhood in $L$ equals
`shell L (minNorm L ^ 2)`. -/
theorem contactNeighbors_minNorm_div_two_zero :
    contactNeighbors (minNorm L / 2) (L : Set E) 0 = shell L (minNorm L ^ 2) := by
  ext v
  simp only [mem_contactNeighbors_iff, SetLike.mem_coe, dist_zero_left, mem_shell]
  have hpos := minNorm_pos L
  refine ⟨fun ⟨hvL, _, hnorm⟩ ↦ ⟨hvL, by nlinarith⟩, fun ⟨hvL, hsq⟩ ↦ ?_⟩
  have hnorm : ‖v‖ = minNorm L := by nlinarith [norm_nonneg v]
  refine ⟨hvL, ?_, by linarith⟩
  rintro rfl; simp only [norm_zero] at hnorm; linarith

/-- At radius `minNorm L / 2`, the origin contact degree in $L$ equals
`representationNumber L (minNorm L ^ 2)`. -/
theorem contactDegree_minNorm_div_two_zero :
    contactDegree (minNorm L / 2) (L : Set E) 0 = representationNumber L (minNorm L ^ 2) := by
  rw [contactDegree_def, contactNeighbors_minNorm_div_two_zero, representationNumber_def]

/-- The minimal vectors of `L` form a kissing configuration of radius `minNorm L / 2` around $0$. -/
theorem isKissingConfiguration_contactNeighbors_minNorm_div_two_zero :
    IsKissingConfiguration (minNorm L / 2) 0
      (contactNeighbors (minNorm L / 2) (L : Set E) 0) :=
  ⟨(isSpherePacking_minNorm_div_two L).mono (contactNeighbors_subset _ _ _), fun _ hy ↦ hy.2.2⟩

end ProperFullLattice

/-- The $\mathbb{Z}$-span of any finite nonempty orthonormal basis has minimal nonzero norm $1$. -/
@[simp, grind =]
theorem minNorm_span_orthonormalBasis {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype ι] [Nonempty ι] (b : OrthonormalBasis ι ℝ F) :
    minNorm (Submodule.span ℤ (Set.range b)) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have := b.toBasis.finiteDimensional_of_finite
  have : Nontrivial F := ⟨0, b i₀, (b.orthonormal.ne_zero i₀).symm⟩
  let L : Submodule ℤ F := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  refine le_antisymm
    ((b.orthonormal.1 i₀) ▸ minNorm_le_norm (Submodule.subset_span ⟨i₀, rfl⟩)
      (b.orthonormal.ne_zero i₀)) ((le_minNorm_iff L).mpr fun v hvL hv0 ↦ ?_)
  obtain ⟨m, hm⟩ := isIntegral_iff.mp hUni.isIntegral v hvL v hvL
  rw [real_inner_self_eq_norm_sq] at hm
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm ▸ pow_pos (norm_pos_iff.mpr hv0) 2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  nlinarith [norm_nonneg v]

end MinNorm

/-! ### Lattice packing density and canonical lattice packing density in $\mathbb{R}^n$ -/

section PackingDensity

private theorem nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩

/-- Sphere-packing density $\mathrm{vol}(B(0, r)) / \mathrm{covolume}(L)$ of radius-$r$ balls on
$L \le \mathbb{R}^n$ (`= 0` when $r \le 0$). -/
def packingDensity {n : ℕ} (r : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) / covolume L

/-- Unfolding identity for `ZLattice.packingDensity`. -/
theorem packingDensity_def {n : ℕ} (r : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    packingDensity r L = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) / covolume L := (rfl)

/-- For $r \le 0$, `packingDensity r L = 0` because $B(0, r) = \emptyset$. -/
@[grind =]
theorem packingDensity_of_nonpos {n : ℕ} {r : ℝ} (hr : r ≤ 0)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : packingDensity r L = 0 := by
  rw [packingDensity_def, ball_eq_empty.mpr hr, measureReal_empty, zero_div]

/-- At radius $0$, `packingDensity 0 L = 0`. -/
@[simp, grind =]
theorem packingDensity_zero {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    packingDensity 0 L = 0 := packingDensity_of_nonpos le_rfl L

/-- For any discrete full-rank lattice $L \le \mathbb{R}^n$, `packingDensity r L ≥ 0`. -/
theorem packingDensity_nonneg {n : ℕ} (r : ℝ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 ≤ packingDensity r L := div_nonneg measureReal_nonneg (covolume_pos L volume).le

/-- For $r > 0$ and a discrete full-rank lattice $L \le \mathbb{R}^n$, `packingDensity r L > 0`. -/
theorem packingDensity_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < packingDensity r L :=
  div_pos (ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hr))
    measure_ball_lt_top.ne) (covolume_pos L volume)

/-- **Fundamental-domain density bound**: every radius-$r$ lattice sphere packing satisfies
`packingDensity r L ≤ 1`. -/
theorem packingDensity_le_one {n : ℕ} {r : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hP : IsSpherePacking r (L : Set (EuclideanSpace ℝ (Fin n)))) : packingDensity r L ≤ 1 := by
  let b := Free.chooseBasis ℤ L
  have hFD := isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have : MeasurableVAdd L (EuclideanSpace ℝ (Fin n)) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (EuclideanSpace ℝ (Fin n)))
  have : VAddInvariantMeasure L (EuclideanSpace ℝ (Fin n)) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (EuclideanSpace ℝ (Fin n)) volume)
  have hvol_le : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
      volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
    refine hFD.measure_le_of_aedisjoint_vadd measurableSet_ball.nullMeasurableSet fun g hg ↦
      (Set.disjoint_left.mpr ?_).aedisjoint
    rintro _ ⟨u, hu, rfl⟩ hz
    have hg0 : (g : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hg (Subtype.ext h0)
    have hdist : 2 * r ≤ ‖(g : EuclideanSpace ℝ (Fin n))‖ := by
      simpa [dist_zero_right] using hP.dist_le g.property L.zero_mem hg0
    have hu_lt : ‖u‖ < r := by simpa using hu
    change (g : EuclideanSpace ℝ (Fin n)) + u ∈ ball 0 r at hz; rw [mem_ball_zero_iff] at hz
    linarith [show ‖(g : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(g : EuclideanSpace ℝ (Fin n)) + u‖ + ‖u‖
      by simpa [add_sub_cancel_right] using norm_sub_le ((g : EuclideanSpace ℝ (Fin n)) + u) u]
  rw [packingDensity_def, div_le_one (covolume_pos L volume),
    covolume_eq_measure_fundamentalDomain L volume hFD, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne hvol_le

/-- Canonical sphere-packing density `packingDensity (minNorm L / 2) L` of $L \le \mathbb{R}^n$. -/
def canonicalPackingDensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  packingDensity (minNorm L / 2) L

/-- Unfolding identity for `ZLattice.canonicalPackingDensity`. -/
theorem canonicalPackingDensity_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    canonicalPackingDensity L = packingDensity (minNorm L / 2) L := (rfl)

/-- On $\bot \le \mathbb{R}^n$, `canonicalPackingDensity` vanishes. -/
@[simp, grind =]
theorem canonicalPackingDensity_bot {n : ℕ} :
    canonicalPackingDensity (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [canonicalPackingDensity_def, minNorm_bot, zero_div, packingDensity_zero]

/-- For $n > 0$ and discrete full-rank $L \le \mathbb{R}^n$, `canonicalPackingDensity L > 0`. -/
theorem canonicalPackingDensity_pos {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < canonicalPackingDensity L :=
  let := nontrivial_euclideanSpace_of_pos hn; packingDensity_pos (half_pos (minNorm_pos L)) L

/-- For $n > 0$ and discrete full-rank $L \le \mathbb{R}^n$, `canonicalPackingDensity L ≤ 1`. -/
theorem canonicalPackingDensity_le_one {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L ≤ 1 := by
  have := nontrivial_euclideanSpace_of_pos hn
  exact packingDensity_le_one (isSpherePacking_minNorm_div_two L)

/-- Every lattice sphere packing $(r, L)$ in $\mathbb{R}^n$ ($n > 0$) satisfies
`packingDensity r L ≤ canonicalPackingDensity L`. -/
theorem packingDensity_le_canonicalPackingDensity {n : ℕ} (hn : 0 < n) {r : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    (hP : IsSpherePacking r (L : Set (EuclideanSpace ℝ (Fin n)))) :
    packingDensity r L ≤ canonicalPackingDensity L := by
  have := nontrivial_euclideanSpace_of_pos hn
  have hle : r ≤ minNorm L / 2 := ((isSpherePacking_iff_le_minNorm_div_two L).mp hP).2
  exact div_le_div_of_nonneg_right
    (measureReal_mono (ball_subset_ball hle) measure_ball_lt_top.ne) (covolume_pos L volume).le

/-- Unit-ball scaling formula for `canonicalPackingDensity` ($n > 0$). -/
theorem canonicalPackingDensity_eq_mul_volume_unitBall {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    canonicalPackingDensity L =
      (minNorm L / 2) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / covolume L := by
  have := nontrivial_euclideanSpace_of_pos hn
  have hr : 0 < minNorm L / 2 := half_pos (minNorm_pos L)
  rw [canonicalPackingDensity_def, packingDensity_def]
  congr 1
  rw [measureReal_def, Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hr.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def]

/-- Canonical packing density of $\mathbb{Z}^n \le \mathbb{R}^n$ ($n > 0$):
$2^{-n} \mathrm{vol}(B(0, 1))$. -/
theorem canonicalPackingDensity_span_basisFun {n : ℕ} (hn : 0 < n) :
    canonicalPackingDensity
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))) =
      (1 / 2 : ℝ) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨hUni.span_eq_top⟩
  rw [canonicalPackingDensity_eq_mul_volume_unitBall hn L, minNorm_span_orthonormalBasis b,
    hUni.covolume_eq_one, div_one]

end PackingDensity

/-! ### Lattice similarity (`AreSimilar`) and similarity invariance of canonical packing density -/

section Similarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- $L_1, L_2 \le E$ are *similar* if $(L_1 : \mathrm{Set}\, E) = c \cdot U(L_2)$ for some $c > 0$
and $U : E \simeqₗᵢ[\mathbb{R}] E$. -/
@[expose]
def AreSimilar (L₁ L₂ : Submodule ℤ E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ U : E ≃ₗᵢ[ℝ] E, (L₁ : Set E) = c • (U '' (L₂ : Set E))

/-- Unfolding identity for `ZLattice.AreSimilar`. -/
theorem areSimilar_def (L₁ L₂ : Submodule ℤ E) : AreSimilar L₁ L₂ =
    (∃ c : ℝ, 0 < c ∧ ∃ U : E ≃ₗᵢ[ℝ] E, (L₁ : Set E) = c • (U '' (L₂ : Set E))) := (rfl)

/-- Equivalence characterization of `ZLattice.AreSimilar`. -/
@[grind =]
theorem areSimilar_iff {L₁ L₂ : Submodule ℤ E} : AreSimilar L₁ L₂ ↔
    ∃ c : ℝ, 0 < c ∧ ∃ U : E ≃ₗᵢ[ℝ] E, (L₁ : Set E) = c • (U '' (L₂ : Set E)) := Iff.rfl

/-- Because $0 \in L_1 \cap L_2$, similarity up to linear isometric equivalences is equivalent to
similarity up to arbitrary metric isometric equivalences $T : E \simeqᵢ E$. -/
theorem areSimilar_iff_exists_isometryEquiv {L₁ L₂ : Submodule ℤ E} :
    AreSimilar L₁ L₂ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ T : E ≃ᵢ E, (L₁ : Set E) = c • (T '' (L₂ : Set E)) := by
  refine ⟨fun ⟨c, hc, U, hL⟩ ↦ ⟨c, hc, U.toIsometryEquiv, hL⟩, fun ⟨c, hc, T, hL⟩ ↦ ?_⟩
  have h0_mem : (0 : E) ∈ c • (T '' (L₂ : Set E)) := hL ▸ L₁.zero_mem
  rcases h0_mem with ⟨_, ⟨y₀, hy₀L, rfl⟩, hcy₀⟩
  have hTy₀ : T y₀ = 0 := (smul_eq_zero.mp hcy₀).resolve_left hc.ne'
  let S : E → E := fun x ↦ T (x + y₀)
  have hS0 : S 0 = 0 := by simp [S, hTy₀]
  have hS_dist : ∀ x y : E, ‖S x - S y‖ = ‖x - y‖ := fun x y ↦ by
    simpa [S, dist_eq_norm, add_sub_add_right_eq_sub] using T.isometry.dist_eq (x + y₀) (y + y₀)
  have hS_norm : ∀ x : E, ‖S x‖ = ‖x‖ := fun x ↦ by simpa [hS0] using hS_dist x 0
  have hS_inner : ∀ x y : E, ⟪S x, S y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have hsq : ‖S x - S y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [hS_dist]
    rw [norm_sub_sq_real, norm_sub_sq_real, hS_norm x, hS_norm y] at hsq
    linarith
  have hS_add : ∀ x y : E, S (x + y) = S x + S y := fun x y ↦ by
    have h0 : ‖S (x + y) - (S x + S y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hS_inner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hS_smul : ∀ (a : ℝ) (x : E), S (a • x) = a • S x := fun a x ↦ by
    have h0 : ‖S (a • x) - a • S x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hS_inner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let U : E ≃ₗᵢ[ℝ] E :=
    { toFun := S
      invFun := fun z ↦ T.symm z - y₀
      map_add' := hS_add
      map_smul' := hS_smul
      left_inv := fun x ↦ by simp [S]
      right_inv := fun z ↦ by simp [S]
      norm_map' := hS_norm }
  refine ⟨c, hc, U, hL.trans (congrArg (c • ·) ?_)⟩
  ext z; simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y - y₀, L₂.sub_mem hy hy₀L, by simp [U, S, hyz]⟩,
    fun ⟨x, hx, hxz⟩ ↦ ⟨x + y₀, L₂.add_mem hx hy₀L, hxz⟩⟩

/-- `AreSimilar` is reflexive. -/
@[refl, simp]
theorem AreSimilar.refl (L : Submodule ℤ E) : AreSimilar L L :=
  ⟨1, one_pos, LinearIsometryEquiv.refl ℝ E, by simp⟩

/-- `AreSimilar` is symmetric. -/
@[symm]
theorem AreSimilar.symm {L₁ L₂ : Submodule ℤ E} (h : AreSimilar L₁ L₂) :
    AreSimilar L₂ L₁ := by
  rcases h with ⟨c, hc, U, hL⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, U.symm, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_smul_set, Set.mem_image]
  refine ⟨fun hx ↦ ⟨c • x, ⟨c • U x, hL ▸ ⟨U x, ⟨x, hx, rfl⟩, rfl⟩, by
      rw [map_smul, U.symm_apply_apply]⟩, inv_smul_smul₀ hc.ne' x⟩, ?_⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rcases hL ▸ hy with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rwa [map_smul, U.symm_apply_apply, inv_smul_smul₀ hc.ne']

/-- `AreSimilar` is transitive. -/
@[trans]
theorem AreSimilar.trans {L₁ L₂ L₃ : Submodule ℤ E}
    (h₁₂ : AreSimilar L₁ L₂) (h₂₃ : AreSimilar L₂ L₃) : AreSimilar L₁ L₃ := by
  rcases h₁₂ with ⟨c₁, hc₁, U₁, hL₁⟩
  rcases h₂₃ with ⟨c₂, hc₂, U₂, hL₂⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, U₂.trans U₁, ?_⟩
  rw [hL₁, hL₂]; ext x
  simp only [Set.mem_smul_set, Set.mem_image, LinearIsometryEquiv.trans_apply]
  exact ⟨fun ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, h⟩ ↦
      ⟨U₁ (U₂ w), ⟨w, hw, rfl⟩, by rw [← h, map_smul, smul_smul]⟩,
    fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨c₂ • U₁ (U₂ w),
      ⟨c₂ • U₂ w, ⟨U₂ w, ⟨w, hw, rfl⟩, rfl⟩, map_smul U₁ c₂ (U₂ w)⟩,
      by rw [← h, mul_smul]⟩⟩

/-- `AreSimilar` is an equivalence relation on `Submodule ℤ E`. -/
theorem areSimilar_equivalence : Equivalence (AreSimilar (E := E)) :=
  ⟨AreSimilar.refl, AreSimilar.symm, AreSimilar.trans⟩

/-- Positive scalar dilation $c \bullet L$ ($c > 0$) produces a similar lattice. -/
theorem AreSimilar.of_smul {c : ℝ} (hc : 0 < c) (L : Submodule ℤ E) : AreSimilar (c • L) L :=
  ⟨c, hc, LinearIsometryEquiv.refl ℝ E, by simp [Submodule.coe_pointwise_smul]⟩

/-- Pulling back a lattice along a linear isometric equivalence produces a similar lattice. -/
theorem AreSimilar.of_comap_linearIsometryEquiv (L : Submodule ℤ E) (U : E ≃ₗᵢ[ℝ] E) :
    AreSimilar (ZLattice.comap ℝ L U.toLinearEquiv.toLinearMap) L := by
  refine ⟨1, one_pos, U.symm, ?_⟩
  rw [one_smul]; ext x
  simp only [ZLattice.coe_comap, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    Set.mem_preimage, Set.mem_image]
  exact ⟨fun hx ↦ ⟨U x, hx, U.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩

/-- $\bot$ is not similar to any nontrivial submodule $L \ne \bot$. -/
theorem not_areSimilar_bot_of_ne_bot {L : Submodule ℤ E} (hL : L ≠ ⊥) :
    ¬ AreSimilar (⊥ : Submodule ℤ E) L := by
  rintro ⟨c, hc, U, heq⟩
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hmem : c • U x ∈ (⊥ : Submodule ℤ E) :=
    SetLike.mem_coe.mp (heq ▸ ⟨U x, ⟨x, hxL, rfl⟩, rfl⟩)
  rw [Submodule.mem_bot, smul_eq_zero] at hmem
  exact hx0 (U.map_eq_zero_iff.mp (hmem.resolve_left hc.ne'))

private theorem eq_smul_comap_of_similarity {L₁ L₂ : Submodule ℤ E} {c : ℝ}
    {U : E ≃ₗᵢ[ℝ] E} (hL : (L₁ : Set E) = c • (U '' (L₂ : Set E))) :
    L₁ = c • ZLattice.comap ℝ L₂ U.symm.toLinearEquiv.toLinearMap := by
  apply SetLike.coe_injective
  rw [hL, Submodule.coe_pointwise_smul]; congr 1; ext x
  simp only [Set.mem_image, ZLattice.coe_comap, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_preimage]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
    fun hx ↦ ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩

/-- Lattice similarity preserves `DiscreteTopology`. -/
theorem AreSimilar.discreteTopology {L₁ L₂ : Submodule ℤ E}
    (h : AreSimilar L₁ L₂) [DiscreteTopology L₂] : DiscreteTopology L₁ := by
  rcases h with ⟨c, hc, U, hL⟩
  have : NeZero c := ⟨hc.ne'⟩
  have : DiscreteTopology (ZLattice.comap ℝ L₂ U.symm.toContinuousLinearEquiv.toLinearMap) :=
    inferInstance
  rw [eq_smul_comap_of_similarity hL]; exact inferInstance

/-- Lattice similarity preserves the full-rank property `IsZLattice ℝ`. -/
theorem AreSimilar.isZLattice {L₁ L₂ : Submodule ℤ E}
    (h : AreSimilar L₁ L₂) [DiscreteTopology L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    IsZLattice ℝ L₁ := by
  rcases h with ⟨c, hc, U, hL⟩
  have : NeZero c := ⟨hc.ne'⟩
  have : DiscreteTopology (ZLattice.comap ℝ L₂ U.symm.toContinuousLinearEquiv.toLinearMap) :=
    inferInstance
  have : IsZLattice ℝ (ZLattice.comap ℝ L₂ U.symm.toContinuousLinearEquiv.toLinearMap) :=
    inferInstance
  exact ⟨eq_smul_comap_of_similarity hL ▸ IsZLattice.span_top (K := ℝ)
    (L := c • ZLattice.comap ℝ L₂ U.symm.toContinuousLinearEquiv.toLinearMap)⟩

/-- Under `(L₁ : Set E) = c • (U '' L₂)` ($c > 0$), `minNorm L₁ = c * minNorm L₂`. -/
theorem minNorm_eq_mul_of_similarity [ProperSpace E] [Nontrivial E]
    {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {c : ℝ} (hc : 0 < c) {U : E ≃ₗᵢ[ℝ] E} (hL : (L₁ : Set E) = c • (U '' (L₂ : Set E))) :
    minNorm L₁ = c * minNorm L₂ := by
  refine le_antisymm ?_ ?_
  · have hv₁_mem : c • U (minVector L₂) ∈ L₁ :=
      SetLike.mem_coe.mp (hL ▸ ⟨U (minVector L₂), ⟨minVector L₂, minVector_mem L₂, rfl⟩, rfl⟩)
    have hv₁_ne : c • U (minVector L₂) ≠ 0 :=
      smul_ne_zero hc.ne' (U.map_ne_zero_iff.mpr (minVector_ne_zero L₂))
    exact (minNorm_le_norm hv₁_mem hv₁_ne).trans_eq <| by
      rw [norm_smul, Real.norm_of_nonneg hc.le, U.norm_map, norm_minVector L₂]
  · rcases hL ▸ SetLike.mem_coe.mpr (minVector_mem L₁) with ⟨_, ⟨w₂, hw₂L, rfl⟩, hw_eq⟩
    dsimp only at hw_eq
    have hw₂_ne : w₂ ≠ 0 :=
      fun h0 ↦ minVector_ne_zero L₁ (by rw [← hw_eq, h0, map_zero, smul_zero])
    rw [← norm_minVector L₁, ← hw_eq, norm_smul, Real.norm_of_nonneg hc.le, U.norm_map]
    exact mul_le_mul_of_nonneg_left (minNorm_le_norm hw₂L hw₂_ne) hc.le

/-- Under `(L₁ : Set E) = c • (U '' L₂)` ($c > 0$), covolumes scale by $c^{\dim_{\mathbb{R}} E}$. -/
theorem covolume_eq_pow_mul_of_similarity [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {c : ℝ} (hc : 0 < c) {U : E ≃ₗᵢ[ℝ] E} (hL : (L₁ : Set E) = c • (U '' (L₂ : Set E))) :
    covolume L₁ = c ^ finrank ℝ E * covolume L₂ := by
  classical
  let e : L₂ ≃ₗ[ℤ] L₁ :=
    { toFun y := ⟨c • U (y : E), SetLike.mem_coe.mp (hL ▸ ⟨U y, ⟨y, y.property, rfl⟩, rfl⟩)⟩
      invFun x := ⟨U.symm (c⁻¹ • (x : E)), by
        rcases hL ▸ SetLike.mem_coe.mpr x.property with ⟨_, ⟨w, hw, rfl⟩, hwx⟩
        dsimp only at hwx; rwa [← hwx, inv_smul_smul₀ hc.ne', U.symm_apply_apply]⟩
      map_add' _ _ := by ext; simp [smul_add]
      map_smul' k _ := by ext; simp [map_zsmul, smul_comm k c]
      left_inv _ := by ext; simp [inv_smul_smul₀ hc.ne']
      right_inv _ := by ext; simp [smul_inv_smul₀ hc.ne'] }
  let b₂ := Free.chooseBasis ℤ L₂
  let b₁ := b₂.map e
  have hgram : Matrix.gram ℝ (fun i ↦ (b₁ i : E)) =
      (c ^ 2) • Matrix.gram ℝ (fun i ↦ (b₂ i : E)) := by
    ext i j
    simp only [b₁, Basis.map_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right, U.inner_map_map]; ring
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L₂) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L₂]
  have hsq : covolume L₁ ^ 2 = (c ^ finrank ℝ E * covolume L₂) ^ 2 := by
    rw [covolume_sq_eq_det_gram L₁ b₁, hgram, Matrix.det_smul, hcard,
      ← covolume_sq_eq_det_gram L₂ b₂]; ring
  exact (sq_eq_sq₀ (covolume_pos L₁ volume).le
    (mul_nonneg (pow_nonneg hc.le _) (covolume_pos L₂ volume).le)).mp hsq

/-- **Similarity invariance**: similar discrete full-rank lattices in $\mathbb{R}^n$ ($n > 0$) have
equal `canonicalPackingDensity`. -/
theorem AreSimilar.canonicalPackingDensity_eq {n : ℕ} (hn : 0 < n)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h : AreSimilar L₁ L₂) : canonicalPackingDensity L₁ = canonicalPackingDensity L₂ := by
  have := nontrivial_euclideanSpace_of_pos hn
  rcases h with ⟨c, hc, U, hL⟩
  have hmin := minNorm_eq_mul_of_similarity hc hL
  have hcov : covolume L₁ = c ^ n * covolume L₂ := by
    simpa [finrank_euclideanSpace_fin] using covolume_eq_pow_mul_of_similarity hc hL
  have hcov₂ : covolume L₂ ≠ 0 := (covolume_pos L₂ volume).ne'
  have hc_pow : c ^ n ≠ 0 := pow_ne_zero n hc.ne'
  rw [canonicalPackingDensity_eq_mul_volume_unitBall hn L₁,
    canonicalPackingDensity_eq_mul_volume_unitBall hn L₂, hmin, hcov]
  field_simp; ring

end Similarity

/-! ### Densest lattices, uniquely densest lattices, and 1D standard Lean axioms uniqueness -/

section Optimality

/-- $L_0 \le \mathbb{R}^n$ is a *densest lattice* if every discrete full-rank lattice
$L \le \mathbb{R}^n$ satisfies `canonicalPackingDensity L ≤ canonicalPackingDensity L₀`. -/
@[expose]
def IsDensestLattice {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L],
    canonicalPackingDensity L ≤ canonicalPackingDensity L₀

/-- Unfolding identity for `ZLattice.IsDensestLattice`. -/
theorem isDensestLattice_def {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    IsDensestLattice L₀ = ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
      [IsZLattice ℝ L], canonicalPackingDensity L ≤ canonicalPackingDensity L₀ := (rfl)

/-- Equivalence characterization of `ZLattice.IsDensestLattice`. -/
@[simp, grind =]
theorem isDensestLattice_iff {n : ℕ} {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} :
    IsDensestLattice L₀ ↔ ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
      [IsZLattice ℝ L], canonicalPackingDensity L ≤ canonicalPackingDensity L₀ := Iff.rfl

/-- $L_0 \le \mathbb{R}^n$ is the *unique densest lattice* (up to similarity) if every discrete
full-rank $L \le \mathbb{R}^n$ satisfies `canonicalPackingDensity L ≤ canonicalPackingDensity L₀`,
with equality iff `AreSimilar L L₀`. -/
@[expose]
def IsUniqueDensestLattice {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L],
    canonicalPackingDensity L ≤ canonicalPackingDensity L₀ ∧
      (canonicalPackingDensity L = canonicalPackingDensity L₀ ↔ AreSimilar L L₀)

/-- Unfolding identity for `ZLattice.IsUniqueDensestLattice`. -/
theorem isUniqueDensestLattice_def {n : ℕ} (L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    IsUniqueDensestLattice L₀ = ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
      [IsZLattice ℝ L], canonicalPackingDensity L ≤ canonicalPackingDensity L₀ ∧
        (canonicalPackingDensity L = canonicalPackingDensity L₀ ↔ AreSimilar L L₀) := (rfl)

/-- Equivalence characterization of `ZLattice.IsUniqueDensestLattice`. -/
@[simp, grind =]
theorem isUniqueDensestLattice_iff {n : ℕ} {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} :
    IsUniqueDensestLattice L₀ ↔ ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
      [IsZLattice ℝ L], canonicalPackingDensity L ≤ canonicalPackingDensity L₀ ∧
        (canonicalPackingDensity L = canonicalPackingDensity L₀ ↔ AreSimilar L L₀) := Iff.rfl

/-- Every uniquely densest lattice is a densest lattice. -/
theorem IsUniqueDensestLattice.isDensestLattice {n : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : IsUniqueDensestLattice L₀) :
    IsDensestLattice L₀ := fun L _ _ ↦ (h L).1

/-- Under `IsUniqueDensestLattice L₀`, a discrete full-rank $L$ is densest iff `AreSimilar L L₀`. -/
theorem IsUniqueDensestLattice.isDensestLattice_iff_areSimilar {n : ℕ}
    {L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L₀] [IsZLattice ℝ L₀]
    (h₀ : IsUniqueDensestLattice L₀)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsDensestLattice L ↔ AreSimilar L L₀ :=
  ⟨fun hL ↦ (h₀ L).2.mp (le_antisymm (h₀ L).1 (hL L₀)),
    fun hsim M _ _ ↦ (h₀ L).2.mpr hsim ▸ (h₀ M).1⟩

/-- Every discrete full-rank lattice $L \le \mathbb{R}^1$ is similar to $\mathbb{Z}$. -/
theorem areSimilar_span_basisFun_one
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) [DiscreteTopology L] [IsZLattice ℝ L] :
    AreSimilar L (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))) := by
  have := nontrivial_euclideanSpace_of_pos Nat.one_pos
  set v : EuclideanSpace ℝ (Fin 1) := minVector L; set c : ℝ := minNorm L
  have hc : 0 < c := minNorm_pos L
  have hv_mem : v ∈ L := minVector_mem L
  have hv_norm : ‖v‖ = c := norm_minVector L
  have hv0_abs : |v.ofLp 0| = c := by
    have h1 : ‖v‖ = |v.ofLp 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    linarith
  have hL_span : ∀ x ∈ L, ∃ k : ℤ, x = k • v := fun x hxL ↦ by
    have hv0_ne : v.ofLp 0 ≠ 0 := fun h0 ↦ hc.ne' (by simpa [h0] using hv0_abs.symm)
    let t : ℝ := x.ofLp 0 / v.ofLp 0; let k : ℤ := ⌊t⌋
    have hxt : x = t • v := by ext i; fin_cases i; simp [t, div_mul_cancel₀ _ hv0_ne]
    let r : EuclideanSpace ℝ (Fin 1) := x - k • v
    have hr_mem : r ∈ L := L.sub_mem hxL (L.smul_mem k hv_mem)
    have hr_eq : r = (t - (k : ℝ)) • v := by
      change x - k • v = (t - (k : ℝ)) • v; rw [hxt, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul]
    have hr_norm : ‖r‖ < c := by
      rw [hr_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le t)), hv_norm]
      nlinarith [Int.lt_floor_add_one t]
    have hr0 : r = 0 := by by_contra hr_ne; exact hr_norm.not_ge (minNorm_le_norm hr_mem hr_ne)
    exact ⟨k, sub_eq_zero.mp hr0⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let U : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    if 0 ≤ v.ofLp 0 then LinearIsometryEquiv.refl ℝ _ else LinearIsometryEquiv.neg ℝ
  have hv_eq : v = c • U e₀ := by
    ext i; fin_cases i; dsimp [U, e₀]; split_ifs with hpos
    · have hv0 : v.ofLp 0 = c := by rwa [abs_of_nonneg hpos] at hv0_abs
      simp [hv0]
    · have hv0 : v.ofLp 0 = -c := by have := abs_of_neg (lt_of_not_ge hpos); linarith
      simp [hv0]
  refine ⟨c, hc, U, Set.ext fun x ↦ ?_⟩
  simp only [SetLike.mem_coe, Set.mem_smul_set, Set.mem_image]; refine ⟨fun hxL ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hL_span x hxL
    refine ⟨U (k • e₀), ⟨k • e₀, Submodule.smul_mem _ k (Submodule.subset_span ⟨0, rfl⟩), rfl⟩, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ k e₀, U.map_smul, smul_comm c (k : ℝ), ← hv_eq,
      Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hrange : Set.range (EuclideanSpace.basisFun (Fin 1) ℝ) = {e₀} := by
      ext z; simp [e₀, eq_comm]
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp (hrange ▸ hy)
    rw [← Int.cast_smul_eq_zsmul ℝ k e₀, U.map_smul, smul_comm c (k : ℝ), ← hv_eq,
      Int.cast_smul_eq_zsmul ℝ]; exact L.smul_mem k hv_mem

/-- $\mathbb{Z} \le \mathbb{R}^1$ achieves canonical packing density $1$. -/
@[simp, grind =]
theorem canonicalPackingDensity_span_basisFun_one :
    canonicalPackingDensity (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))) =
      1 := by
  rw [canonicalPackingDensity_span_basisFun Nat.one_pos]
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 2 * 0 + 1 := by simp
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd hdim 0 1]
    have hdim1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    rw [hdim1]; norm_num
  rw [hvol]; norm_num

/-- **Unconditional $1$-dimensional optimality and uniqueness**: $\mathbb{Z} \le \mathbb{R}^1$ is
the unique densest lattice in $\mathbb{R}^1$ up to similarity. -/
theorem isUniqueDensestLattice_span_basisFun_one :
    IsUniqueDensestLattice (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))) := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) := Submodule.span ℤ (Set.range b)
  have hUni := isUnimodular_span_orthonormalBasis b
  have : DiscreteTopology L₀ := hUni.isIntegral.discreteTopology
  have : IsZLattice ℝ L₀ := ⟨hUni.span_eq_top⟩
  intro L _ _
  have hsim : AreSimilar L L₀ := areSimilar_span_basisFun_one L
  have heq := hsim.canonicalPackingDensity_eq Nat.one_pos
  exact ⟨heq.le, ⟨fun _ ↦ hsim, fun _ ↦ heq⟩⟩

/-- Under standard Lean axioms, $\mathbb{Z} \le \mathbb{R}^1$ is a densest lattice in
  $\mathbb{R}^1$. -/
theorem isDensestLattice_span_basisFun_one :
    IsDensestLattice (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ))) :=
  isUniqueDensestLattice_span_basisFun_one.isDensestLattice

end Optimality

end ZLattice

/-! ### Canonical realization of `TauCeti.leechLattice` in `EuclideanSpace ℝ (Fin 24)` -/

namespace TauCeti

open IntegralLattice

/-- Canonical coordinate embedding $\varphi_{\Lambda_{24}} : \Lambda_{24} \to \mathbb{R}^{24}$
dividing each rational coordinate of `TauCeti.leechLattice` by $\sqrt{2}$. -/
def euclideanLeechEmbedding : leechLattice →ₗ[ℤ] EuclideanSpace ℝ (Fin 24) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 24 → ℝ)).symm.toLinearMap.restrictScalars ℤ).comp
    (((ConstructionA.realEmbedding 2 (ι := Fin 24)).restrictScalars ℤ).comp
      leechLattice.carrier.subtype)

/-- Coordinate evaluation: $(\varphi_{\Lambda_{24}}(x))_i = x_i / \sqrt{2}$. -/
@[simp, grind =]
theorem euclideanLeechEmbedding_apply (x : leechLattice) (i : Fin 24) :
    (euclideanLeechEmbedding x).ofLp i = ((x : Fin 24 → ℚ) i : ℝ) / √2 := by
  simp [euclideanLeechEmbedding, ConstructionA.realEmbedding_apply]

/-- `euclideanLeechEmbedding` carries `leechLattice.integralForm` to the Euclidean inner product. -/
@[simp]
theorem inner_euclideanLeechEmbedding (x y : leechLattice) :
    ⟪euclideanLeechEmbedding x, euclideanLeechEmbedding y⟫ =
      (leechLattice.integralForm x y : ℝ) := by
  have hdot : ⟪euclideanLeechEmbedding x, euclideanLeechEmbedding y⟫ =
      ConstructionA.realEmbedding 2 (x : Fin 24 → ℚ) ⬝ᵥ
        ConstructionA.realEmbedding 2 (y : Fin 24 → ℚ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [euclideanLeechEmbedding_apply, mul_comm]
  rw [hdot, ConstructionA.dotProduct_realEmbedding, ← leechLattice_form,
    ← leechLattice.integralForm_cast x y, Rat.cast_intCast]

/-- `euclideanLeechEmbedding` carries `leechLattice.integralNorm` to squared Euclidean norm. -/
@[simp]
theorem norm_sq_euclideanLeechEmbedding (x : leechLattice) :
    ‖euclideanLeechEmbedding x‖ ^ 2 = (leechLattice.integralNorm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanLeechEmbedding, leechLattice.integralNorm_apply]

/-- `euclideanLeechEmbedding` is injective. -/
theorem euclideanLeechEmbedding_injective : Function.Injective euclideanLeechEmbedding :=
  injective_of_inner_eq inner_euclideanLeechEmbedding

/-- **The Euclidean Leech lattice** $\Lambda_{24} \le \mathbb{R}^{24}$: image of
`TauCeti.leechLattice` under `TauCeti.euclideanLeechEmbedding`. -/
def euclideanLeechLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  LinearMap.range euclideanLeechEmbedding

/-- Unfolding identity for `TauCeti.euclideanLeechLattice`. -/
theorem euclideanLeechLattice_def :
    euclideanLeechLattice = LinearMap.range euclideanLeechEmbedding := (rfl)

/-- Membership in `TauCeti.euclideanLeechLattice`. -/
theorem mem_euclideanLeechLattice_iff {v : EuclideanSpace ℝ (Fin 24)} :
    v ∈ euclideanLeechLattice ↔ ∃ x : leechLattice, euclideanLeechEmbedding x = v :=
  LinearMap.mem_range

/-- `TauCeti.euclideanLeechLattice` spans `EuclideanSpace ℝ (Fin 24)` over $\mathbb{R}$. -/
theorem span_real_euclideanLeechLattice :
    Submodule.span ℝ (euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) = ⊤ := by
  rw [euclideanLeechLattice_def, LinearMap.coe_range, eq_top_iff]
  have hli := linearIndependent_comp_basis inner_euclideanLeechEmbedding (finBasis ℤ leechLattice)
  have hcard : Fintype.card (Fin (finrank ℤ leechLattice)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 24)) := by
    rw [Fintype.card_fin, finrank_leechLattice, finrank_euclideanSpace_fin]
  rw [← hli.span_eq_top_of_card_eq_finrank' hcard]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

/-- `TauCeti.euclideanLeechLattice` is discrete in `EuclideanSpace ℝ (Fin 24)`. -/
instance instDiscreteTopologyEuclideanLeechLattice : DiscreteTopology euclideanLeechLattice :=
  discreteTopology_range inner_euclideanLeechEmbedding

/-- `TauCeti.euclideanLeechLattice` is a full-rank $\mathbb{Z}$-lattice in $\mathbb{R}^{24}$. -/
instance instIsZLatticeEuclideanLeechLattice : IsZLattice ℝ euclideanLeechLattice :=
  ⟨span_real_euclideanLeechLattice⟩

/-- **The Euclidean Leech lattice is even**: every $v \in \Lambda_{24}$ has even squared norm. -/
theorem isEven_euclideanLeechLattice : ZLattice.IsEven euclideanLeechLattice := by
  rw [ZLattice.isEven_iff]; rintro _ ⟨x, rfl⟩
  obtain ⟨m, hm⟩ := (leechLattice.even_integralNorm_iff x).mpr
    (isEven_leechLattice.exists_norm_eq_two_mul x)
  exact ⟨m, by rw [norm_sq_euclideanLeechEmbedding, hm]; push_cast; ring⟩

/-- **The Euclidean Leech lattice is integral**. -/
theorem isIntegral_euclideanLeechLattice : ZLattice.IsIntegral euclideanLeechLattice :=
  isEven_euclideanLeechLattice.isIntegral

/-- **The Euclidean Leech lattice has covolume $1$** in `EuclideanSpace ℝ (Fin 24)`. -/
@[simp, grind =]
theorem covolume_euclideanLeechLattice : ZLattice.covolume euclideanLeechLattice = 1 := by
  have hspan : Submodule.span ℝ (Set.range euclideanLeechEmbedding) = ⊤ := by
    rw [← LinearMap.coe_range, ← euclideanLeechLattice_def]; exact span_real_euclideanLeechLattice
  rw [euclideanLeechLattice_def, covolume_range_eq_sqrt_discriminant inner_euclideanLeechEmbedding
    hspan, discriminant_leechLattice, Nat.cast_one, Real.sqrt_one]

/-- **The Euclidean Leech lattice is unimodular** ($\Lambda_{24} = \Lambda_{24}^\vee$). -/
theorem isUnimodular_euclideanLeechLattice : ZLattice.IsUnimodular euclideanLeechLattice :=
  (isIntegral_euclideanLeechLattice.isUnimodular_iff_covolume_eq_one).mpr
    covolume_euclideanLeechLattice

/-- Self-duality of `TauCeti.euclideanLeechLattice`. -/
@[simp]
theorem dual_euclideanLeechLattice : ZLattice.dual euclideanLeechLattice = euclideanLeechLattice :=
  isUnimodular_euclideanLeechLattice.dual_eq

/-- **The Euclidean Leech lattice has minimal nonzero norm $2$** (squared norm $4$). -/
@[simp, grind =]
theorem minNorm_euclideanLeechLattice : ZLattice.minNorm euclideanLeechLattice = 2 := by
  refine le_antisymm ?_ ((ZLattice.le_minNorm_iff euclideanLeechLattice).mpr fun v hvL hv0 ↦ ?_)
  · let s : leechLattice := ⟨leechShift, leechShift_mem_leechLattice_carrier⟩
    have hs_sq : ‖euclideanLeechEmbedding s‖ ^ 2 = 4 := by
      rw [norm_sq_euclideanLeechEmbedding, ← Rat.cast_intCast, leechLattice.integralNorm_cast,
        leechLattice.norm_apply, leechLattice_form_leechShift_leechShift]; norm_num
    have hs_norm : ‖euclideanLeechEmbedding s‖ = 2 := by
      nlinarith [norm_nonneg (euclideanLeechEmbedding s)]
    exact hs_norm ▸ ZLattice.minNorm_le_norm ⟨s, rfl⟩ (fun h0 ↦ by simp [h0] at hs_norm)
  · rcases hvL with ⟨x, rfl⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    have h4 : (4 : ℤ) ≤ leechLattice.integralNorm x := by
      have hmin := isPosDef_leechLattice.isPosSemidef.minimum_le_integralNorm hx0
      rwa [minimum_leechLattice] at hmin
    have hsq : (4 : ℝ) ≤ ‖euclideanLeechEmbedding x‖ ^ 2 := by
      rw [norm_sq_euclideanLeechEmbedding]; exact_mod_cast h4
    nlinarith [norm_nonneg (euclideanLeechEmbedding x)]

/-- **The Euclidean Leech lattice forms a unit-radius sphere packing** (`r = 1`). -/
theorem isSpherePacking_euclideanLeechLattice :
    IsSpherePacking 1 (euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
  have h := ZLattice.isSpherePacking_minNorm_div_two euclideanLeechLattice
  rwa [minNorm_euclideanLeechLattice, div_self two_ne_zero] at h

/-- Lebesgue volume of the open unit ball in $\mathbb{R}^{24}$: $\pi^{12} / 12!$. -/
theorem volume_real_unitBall_twentyFour :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 24)) 1) =
      Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 24)) = 2 * 12 := by simp
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim 0 1]
  have hdim24 : finrank ℝ (EuclideanSpace ℝ (Fin 24)) = 24 := by simp
  rw [hdim24, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Unit-radius sphere-packing density of `TauCeti.euclideanLeechLattice`: $\pi^{12} / 12!$. -/
@[simp, grind =]
theorem packingDensity_one_euclideanLeechLattice :
    ZLattice.packingDensity 1 euclideanLeechLattice = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  rw [ZLattice.packingDensity_def, volume_real_unitBall_twentyFour, covolume_euclideanLeechLattice,
    div_one]

/-- **Canonical lattice packing density of the Euclidean Leech lattice**: $\pi^{12} / 12!$. -/
@[simp, grind =]
theorem canonicalPackingDensity_euclideanLeechLattice :
    ZLattice.canonicalPackingDensity euclideanLeechLattice =
      Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  rw [ZLattice.canonicalPackingDensity_def, minNorm_euclideanLeechLattice, div_self two_ne_zero,
    packingDensity_one_euclideanLeechLattice]

/-- `euclideanLeechEmbedding` maps `leechLattice.vectorsOfNorm 4` onto `ZLattice.shell _ 4`. -/
theorem image_euclideanLeechEmbedding_vectorsOfNorm_four :
    euclideanLeechEmbedding '' leechLattice.vectorsOfNorm 4 =
      ZLattice.shell euclideanLeechLattice 4 := by
  ext v
  simp only [Set.mem_image, mem_vectorsOfNorm, ZLattice.mem_shell, mem_euclideanLeechLattice_iff]
  refine ⟨fun ⟨x, hx, hxv⟩ ↦ ⟨⟨x, hxv⟩, ?_⟩, fun ⟨⟨x, hxv⟩, hsq⟩ ↦ ⟨x, ?_, hxv⟩⟩
  · rw [← hxv, norm_sq_euclideanLeechEmbedding, ← Rat.cast_intCast, leechLattice.integralNorm_cast,
      hx]; norm_num
  · rw [← hxv, norm_sq_euclideanLeechEmbedding, ← Rat.cast_intCast,
      leechLattice.integralNorm_cast] at hsq; exact_mod_cast hsq

/-- **The Euclidean Leech lattice has $196560$ minimal vectors** (squared norm $4$). -/
@[simp, grind =]
theorem representationNumber_four_euclideanLeechLattice :
    ZLattice.representationNumber euclideanLeechLattice 4 = 196560 := by
  rw [ZLattice.representationNumber_def, ← image_euclideanLeechEmbedding_vectorsOfNorm_four,
    Set.ncard_image_of_injective _ euclideanLeechEmbedding_injective,
    ncard_vectorsOfNorm_four_leechLattice]

/-- **Kissing number of the Euclidean Leech lattice**: contact degree at $0$ is $196560$. -/
@[simp, grind =]
theorem contactDegree_euclideanLeechLattice_zero :
    contactDegree 1 (euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) 0 = 196560 := by
  have h := ZLattice.contactDegree_minNorm_div_two_zero euclideanLeechLattice
  rw [minNorm_euclideanLeechLattice, div_self two_ne_zero] at h
  norm_num [h, representationNumber_four_euclideanLeechLattice]

/-- The $196560$ minimal vectors of `TauCeti.euclideanLeechLattice` form a unit-radius kissing
configuration around $0$ in $\mathbb{R}^{24}$. -/
theorem isKissingConfiguration_contactNeighbors_euclideanLeechLattice :
    IsKissingConfiguration 1 0
      (contactNeighbors 1 (euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) 0) := by
  have h := ZLattice.isKissingConfiguration_contactNeighbors_minNorm_div_two_zero
    euclideanLeechLattice
  rwa [minNorm_euclideanLeechLattice, div_self two_ne_zero] at h

end TauCeti
