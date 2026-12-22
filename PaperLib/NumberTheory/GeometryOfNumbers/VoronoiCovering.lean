module

public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Inhomogeneous Minima, Jarník's Inequalities, Admissible Packings, and Lattice Voronoi Cells

Inhomogeneous lattice approximation, admissible lattice packings, Jarník's transference
inequalities, and Euclidean lattice Voronoi tessellations on `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

- `ZLattice.IsAdmissible`, `ZLattice.packingRadius`, `ZLattice.inhomogeneousGauge`,
  `ZLattice.coveringRadius`
- `ZLattice.voronoiCell`, `ZLattice.voronoiBody`, `ZLattice.isAddFundamentalDomain_voronoiCell`,
  `ZLattice.volume_voronoiCell_eq_covolume`
- `ZLattice.stdEuclideanLattice`, `ZLattice.stdPlanarLattice`,
  `ZLattice.packingRadius_eq_coveringRadius_stdEuclideanLattice_euclideanUnitCube`

## References

* Herbert Edelsbrunner, Alexey Garber, Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, et
  al., *Brillouin Zones of Integer Lattices and Their Perturbations*, arXiv:2204.01077 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Function MeasureTheory Module Set Submodule
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace ZLattice

section IsAdmissible
variable {F : Type*} [Zero F] {S : Type*} [SetLike S F]

/-- A set-like carrier `L` is `s`-admissible if every nonzero `x ∈ L` lies outside `s`. -/
def IsAdmissible (L : S) (s : Set F) : Prop := ∀ x ∈ L, x ≠ 0 → x ∉ s

/-- Definitional unfolding of `ZLattice.IsAdmissible`. -/
lemma isAdmissible_def (L : S) (s : Set F) : IsAdmissible L s = (∀ x ∈ L, x ≠ 0 → x ∉ s) := by rfl

/-- Unfolded membership characterization of `ZLattice.IsAdmissible`: `L` is `s`-admissible if and
only if every nonzero element `x ∈ L` lies outside `s`. -/
@[simp, grind =]
lemma isAdmissible_iff {L : S} {s : Set F} : IsAdmissible L s ↔ ∀ x ∈ L, x ≠ 0 → x ∉ s := Iff.rfl

/-- `L` is `s`-admissible if and only if `s ∩ L ⊆ {0}`. -/
lemma isAdmissible_iff_inter_subset_singleton {L : S} {s : Set F} :
    IsAdmissible L s ↔ s ∩ (L : Set F) ⊆ {0} := by
  refine ⟨fun h y hy ↦ ?_, fun h y hyL hy0 hys ↦ hy0 (mem_singleton_iff.1 (h ⟨hys, hyL⟩))⟩
  rw [mem_singleton_iff]; by_contra hy0; exact h y hy.2 hy0 hy.1

/-- Shrinking the carrier preserves admissibility. -/
lemma IsAdmissible.mono_left {L₁ L₂ : S} {s : Set F} (hL : (L₁ : Set F) ⊆ L₂)
    (hadm : IsAdmissible L₂ s) : IsAdmissible L₁ s := fun x hxL₁ hx0 ↦ hadm x (hL hxL₁) hx0

/-- Shrinking the target set `s` preserves admissibility. -/
lemma IsAdmissible.mono_right {L : S} {s₁ s₂ : Set F} (hs : s₁ ⊆ s₂)
    (hadm : IsAdmissible L s₂) : IsAdmissible L s₁ := fun x hxL hx0 hxs₁ ↦ hadm x hxL hx0 (hs hxs₁)
end IsAdmissible

section RadiiDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The packing radius `ρ(L, K)`: `λ₀(L, K) / 2` when `0 < finrank ℝ E`, and `0` otherwise. -/
noncomputable def packingRadius (L : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  if hE : 0 < finrank ℝ E then successiveMin L K ⟨0, hE⟩ / 2 else 0

/-- Definitional unfolding of `ZLattice.packingRadius`. -/
lemma packingRadius_def (L : Submodule ℤ E) (K : ConvexBody E) :
    packingRadius L K = if hE : 0 < finrank ℝ E then successiveMin L K ⟨0, hE⟩ / 2 else 0 := by rfl

/-- Evaluation of `ZLattice.packingRadius` when `0 < finrank ℝ E`. -/
lemma packingRadius_of_finrank_pos (L : Submodule ℤ E) (K : ConvexBody E) (hE : 0 < finrank ℝ E) :
    packingRadius L K = successiveMin L K ⟨0, hE⟩ / 2 := dite_eq_left hE

/-- In dimension `0`, `ZLattice.packingRadius L K` equals `0`. -/
@[simp, grind =]
lemma packingRadius_of_finrank_eq_zero (L : Submodule ℤ E) (K : ConvexBody E)
    (hE : finrank ℝ E = 0) : packingRadius L K = 0 := dite_eq_right (by omega)

/-- Nonnegativity of `ZLattice.packingRadius`. -/
lemma packingRadius_nonneg (L : Submodule ℤ E) (K : ConvexBody E) : 0 ≤ packingRadius L K := by
  rw [packingRadius_def]; split_ifs with hE
  · exact div_nonneg (successiveMin_nonneg L K ⟨0, hE⟩) zero_le_two
  · exact le_rfl

/-- The inhomogeneous Minkowski gauge distance `d_K(x, L) = inf {gauge K (x - y) : y ∈ L}`. -/
noncomputable def inhomogeneousGauge (L : Submodule ℤ E) (K : ConvexBody E) (x : E) : ℝ :=
  sInf ((fun y : E ↦ gauge (K : Set E) (x - y)) '' (L : Set E))

/-- Definitional unfolding of `ZLattice.inhomogeneousGauge`. -/
lemma inhomogeneousGauge_def (L : Submodule ℤ E) (K : ConvexBody E) (x : E) :
    inhomogeneousGauge L K x = sInf ((fun y : E ↦ gauge (K : Set E) (x - y)) '' (L : Set E)) := by
  rfl

/-- Nonnegativity of `ZLattice.inhomogeneousGauge`. -/
lemma inhomogeneousGauge_nonneg (L : Submodule ℤ E) (K : ConvexBody E) (x : E) :
    0 ≤ inhomogeneousGauge L K x := Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ gauge_nonneg _

/-- Every `y ∈ L` bounds `inhomogeneousGauge L K x` above by `gauge K (x - y)`. -/
lemma inhomogeneousGauge_le_gauge_sub {L : Submodule ℤ E} (K : ConvexBody E) (x : E) {y : E}
    (hy : y ∈ L) : inhomogeneousGauge L K x ≤ gauge (K : Set E) (x - y) :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ gauge_nonneg _⟩ ⟨y, hy, rfl⟩

/-- Every lattice point `x ∈ L` has vanishing inhomogeneous gauge distance
`inhomogeneousGauge L K x = 0`. -/
@[simp]
lemma inhomogeneousGauge_mem_eq_zero {L : Submodule ℤ E} (K : ConvexBody E) {x : E} (hx : x ∈ L) :
    inhomogeneousGauge L K x = 0 :=
  le_antisymm ((inhomogeneousGauge_le_gauge_sub K x hx).trans_eq (by simp))
    (inhomogeneousGauge_nonneg L K x)

/-- At the origin `0`, the inhomogeneous gauge distance vanishes. -/
@[grind =]
lemma inhomogeneousGauge_zero (L : Submodule ℤ E) (K : ConvexBody E) :
    inhomogeneousGauge L K 0 = 0 := inhomogeneousGauge_mem_eq_zero K L.zero_mem

/-- The covering radius (inhomogeneous minimum) `μ(L, K)` of `L ⊆ E` relative to `K`. -/
noncomputable def coveringRadius (L : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)}

/-- Definitional unfolding of `ZLattice.coveringRadius`. -/
lemma coveringRadius_def (L : Submodule ℤ E) (K : ConvexBody E) :
    coveringRadius L K = sInf {t : ℝ | 0 ≤ t ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)} := by rfl

/-- Nonnegativity of `ZLattice.coveringRadius`. -/
lemma coveringRadius_nonneg (L : Submodule ℤ E) (K : ConvexBody E) : 0 ≤ coveringRadius L K :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

private lemma coveringRadius_le_of_forall_exists {L : Submodule ℤ E} {K : ConvexBody E} {t : ℝ}
    (ht : 0 ≤ t) (hcov : ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)) :
    coveringRadius L K ≤ t := csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, hcov⟩
end RadiiDefs

section AdmissiblePacking
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma mem_smul_interior_iff_gauge_lt {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) {x : E} :
    x ∈ t • interior (K : Set E) ↔ gauge (K : Set E) x < t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    ← gauge_lt_one_iff_mem_interior K.convex (mem_interior_iff_mem_nhds.1 hK),
    gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_lt_iff₀ ht, mul_one]

/-- Open translates `y +ᵥ r • interior K` (`y : L`) are pairwise disjoint iff `L` is
`(2 * r) • interior K`-admissible. -/
theorem pairwise_disjoint_vadd_smul_interior_iff_isAdmissible (L : Submodule ℤ E)
    {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K) (r : ℝ) :
    Pairwise (Disjoint on fun y : L ↦ (y : E) +ᵥ (r • interior (K : Set E))) ↔
      IsAdmissible L ((2 * r) • interior (K : Set E)) := by
  have hsymm' : ∀ x ∈ interior (K : Set E), -x ∈ interior (K : Set E) := fun x hx ↦
    mem_interior.2 ⟨-interior (K : Set E),
      fun y hy ↦ neg_neg y ▸ hsymm (-y) (interior_subset (Set.mem_neg.1 hy)),
      isOpen_interior.neg, Set.neg_mem_neg.2 hx⟩
  constructor
  · intro hdisj x hxL hx0 hx2r; obtain ⟨u, hus, rfl⟩ := mem_smul_set.1 hx2r
    have hne : (0 : L) ≠ ⟨(2 * r) • u, hxL⟩ := fun h ↦ hx0 (Subtype.ext_iff.1 h).symm
    have hmem0 : r • u ∈ ((0 : L) : E) +ᵥ (r • interior (K : Set E)) := by
      rw [Submodule.coe_zero, zero_vadd]; exact smul_mem_smul_set hus
    have hmemx : r • u ∈ (((⟨(2 * r) • u, hxL⟩ : L) : E) +ᵥ (r • interior (K : Set E))) :=
      mem_vadd_set.2 ⟨r • (-u), smul_mem_smul_set (hsymm' u hus), by
        simp only [vadd_eq_add, smul_neg]; module⟩
    exact Set.disjoint_left.1 (hdisj hne) hmem0 hmemx
  · intro hadm y₁ y₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨v₁, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨v₂, ⟨u₂, hu₂, rfl⟩, heq⟩; apply hne; ext
    have hdiff : (y₂ : E) - (y₁ : E) = (2 * r) • ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • (-u₂)) := by
      simp only [vadd_eq_add] at heq
      rw [show (y₂ : E) - (y₁ : E) = r • u₁ - r • u₂ by
        calc (y₂ : E) - (y₁ : E) = ((y₂ : E) + r • u₂) - (y₁ : E) - r • u₂ := by abel
          _ = ((y₁ : E) + r • u₁) - (y₁ : E) - r • u₂ := by rw [heq]
          _ = r • u₁ - r • u₂ := by abel]
      module
    have hmemS : (y₂ : E) - (y₁ : E) ∈ (2 * r) • interior (K : Set E) := hdiff ▸ smul_mem_smul_set
      (K.convex.interior hu₁ (hsymm' u₂ hu₂) (by norm_num) (by norm_num) (by norm_num))
    exact by_contra fun hy ↦ hadm _ (L.sub_mem y₂.property y₁.property) (sub_ne_zero.2
        (Ne.symm hy)) hmemS

/-- For a full discrete lattice `L` in positive dimension and `0 ∈ interior K`, `ρ(L, K) > 0`. -/
theorem packingRadius_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hE : 0 < finrank ℝ E) :
    0 < packingRadius L K := by
  rw [packingRadius_of_finrank_pos L K hE]; exact half_pos (successiveMin_pos L hK ⟨0, hE⟩)

/-- For a full discrete lattice `L`, `0 ∈ interior K`, `0 < finrank ℝ E`, and `0 < r`, `L` is
`(2 * r) • interior K`-admissible iff `r ≤ packingRadius L K`. -/
theorem isAdmissible_two_mul_smul_interior_iff_le_packingRadius (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hE : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsAdmissible L ((2 * r) • interior (K : Set E)) ↔ r ≤ packingRadius L K := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  have h2r : 0 < 2 * r := by positivity
  rw [packingRadius_of_finrank_pos L K hE]
  constructor
  · intro hadm
    obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hK
    have hnot := hadm _ (haL ⟨0, hE⟩).1 (ha.ne_zero ⟨0, hE⟩)
    rw [mem_smul_interior_iff_gauge_lt hK h2r, not_lt, (haL ⟨0, hE⟩).2] at hnot; linarith
  · intro hle x hxL hx0 hxmem; rw [mem_smul_interior_iff_gauge_lt hK h2r] at hxmem
    have hgx_pos : 0 < gauge (K : Set E) x := (ConvexBody.gauge_pos_iff hK).2 hx0
    linarith [(successiveMin_zero_le_iff L hK hE hgx_pos.le).2
      ⟨x, hxL, hx0, (ConvexBody.gauge_le_iff_mem_smul hK hgx_pos).1 le_rfl⟩]

/-- Open translates `y +ᵥ r • interior K` (`y : L`) are pairwise disjoint iff
`r ≤ packingRadius L K`. -/
theorem pairwise_disjoint_vadd_smul_interior_iff_le_packingRadius (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hE : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on fun y : L ↦ (y : E) +ᵥ (r • interior (K : Set E))) ↔
      r ≤ packingRadius L K :=
  (pairwise_disjoint_vadd_smul_interior_iff_isAdmissible L hsymm r).trans
    (isAdmissible_two_mul_smul_interior_iff_le_packingRadius L hK hE hr)

/-- **Minkowski's packing inequality**: `packingRadius L K ^ finrank ℝ E * ν.real K ≤ covolume L ν`
for any additive Haar measure `ν`. -/
theorem packingRadius_pow_mul_measureReal_le_covolume [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ν : Measure E := by volume_tac) [ν.IsAddHaarMeasure] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hE : 0 < finrank ℝ E) :
    packingRadius L K ^ finrank ℝ E * ν.real (K : Set E) ≤ covolume L ν := by
  rw [packingRadius_of_finrank_pos L K hE, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ finrank ℝ E)]
  linarith [successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L ν hsymm hE]
end AdmissiblePacking

section CoveringAttainment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lattice-translation periodicity: `d_K(x + z, L) = d_K(x, L)` for all `z ∈ L`. -/
theorem inhomogeneousGauge_add_mem (L : Submodule ℤ E) (K : ConvexBody E) (x : E) {z : E}
    (hz : z ∈ L) : inhomogeneousGauge L K (x + z) = inhomogeneousGauge L K x := by
  rw [inhomogeneousGauge_def, inhomogeneousGauge_def]; congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y - z, L.sub_mem hy hz, by rw [← h]; congr 1; abel⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y + z, L.add_mem hy hz, by rw [← h]; congr 1; abel⟩⟩

/-- **Closest-vector attainment**: for any discrete `L` and `0 ∈ interior K`, every `x ∈ E` admits
`y ∈ L` attaining `gauge K (x - y) = d_K(x, L)`. -/
theorem exists_mem_gauge_sub_eq_inhomogeneousGauge (L : Submodule ℤ E) [DiscreteTopology L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (x : E) :
    ∃ y ∈ L, gauge (K : Set E) (x - y) = inhomogeneousGauge L K x := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  set r := gauge (K : Set E) x
  have hr_pos : 0 < r + 1 := by linarith [gauge_nonneg (s := (K : Set E)) x]
  set S := {y : E | y ∈ L ∧ gauge (K : Set E) (x - y) ≤ r}
  have hS_fin : S.Finite := (AddSubgroup.finite_inter L.toAddSubgroup
    ((K.isBounded.smul₀ (r + 1)).neg.vadd x)).subset fun y ⟨hyL, hyr⟩ ↦ ⟨by
      have hmem := (ConvexBody.gauge_le_iff_mem_smul hK hr_pos).1
        (by linarith : gauge (K : Set E) (x - y) ≤ r + 1)
      refine mem_vadd_set.2 ⟨-(x - y), Set.mem_neg.2 (by simpa using hmem), ?_⟩
      simp only [vadd_eq_add]; abel, hyL⟩
  obtain ⟨y₀, ⟨hy₀L, hy₀r⟩, hmin⟩ :=
    S.exists_min_image (fun y ↦ gauge (K : Set E) (x - y)) hS_fin ⟨0, L.zero_mem, by simp [r]⟩
  refine ⟨y₀, hy₀L, le_antisymm (le_csInf ⟨gauge (K : Set E) (x - 0), 0, L.zero_mem, rfl⟩ ?_)
    (inhomogeneousGauge_le_gauge_sub K x hy₀L)⟩
  rintro _ ⟨y, hyL, rfl⟩
  exact if hy : gauge (K : Set E) (x - y) ≤ r then hmin y ⟨hyL, hy⟩ else hy₀r.trans (not_le.1 hy).le

private lemma exists_compact_fundamental_cover [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ C : Set E, IsCompact C ∧ C.Nonempty ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ C := by
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have h0 : (0 : E) ∈ ZSpan.fundamentalDomain b := by rw [ZSpan.mem_fundamentalDomain]; simp
  refine ⟨closure (ZSpan.fundamentalDomain b),
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, ⟨0, subset_closure h0⟩, fun x ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, hmem, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  have hgL : g ∈ L := by rwa [← (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
  refine ⟨-g, L.neg_mem hgL, subset_closure ?_⟩
  rwa [show x - -g = (⟨g, hg⟩ : Submodule.span ℤ (Set.range b)) +ᵥ x by change x - -g = g + x; abel]

private lemma coveringRadius_attainment_core (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)} (coveringRadius L K) ∧
      coveringRadius L K = sSup (Set.range (inhomogeneousGauge L K)) ∧
      ∃ x₀ : E, inhomogeneousGauge L K x₀ = coveringRadius L K := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  have hcont : Continuous (inhomogeneousGauge L K) := by
    obtain ⟨r, hr₀, hr⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK)
    let r' : ℝ≥0 := ⟨r, hr₀.le⟩
    have hlip := K.convex.lipschitzWith_gauge (r := r') hr₀ hr
    refine (LipschitzWith.of_le_add_mul r'⁻¹ fun x₁ x₂ ↦ ?_).continuous
    have hle : inhomogeneousGauge L K x₁ - ↑r'⁻¹ * dist x₁ x₂ ≤ inhomogeneousGauge L K x₂ := by
      refine le_csInf ⟨gauge (K : Set E) (x₂ - 0), 0, L.zero_mem, rfl⟩ ?_
      rintro _ ⟨y, hyL, rfl⟩; rw [sub_le_iff_le_add]
      exact (inhomogeneousGauge_le_gauge_sub K x₁ hyL).trans
        ((hlip.le_add_mul (x₁ - y) (x₂ - y)).trans_eq (by rw [dist_sub_right]))
    linarith
  obtain ⟨C, hCcpt, hCne, hCcov⟩ := exists_compact_fundamental_cover L
  obtain ⟨x₀, -, hmax⟩ := hCcpt.exists_isMaxOn hCne hcont.continuousOn
  have hx₀ : ∀ x : E, inhomogeneousGauge L K x ≤ inhomogeneousGauge L K x₀ := fun x ↦ by
    obtain ⟨y, hyL, hxy⟩ := hCcov x
    have hper := inhomogeneousGauge_add_mem L K x (L.neg_mem hyL)
    rw [← sub_eq_add_neg] at hper; exact hper.symm.trans_le (hmax hxy)
  set M := inhomogeneousGauge L K x₀
  have hM_nonneg : 0 ≤ M := inhomogeneousGauge_nonneg L K x₀
  have hM_cov : ∀ x : E, ∃ y ∈ L, x - y ∈ M • (K : Set E) := fun x ↦ by
    obtain ⟨y, hyL, hgy⟩ := exists_mem_gauge_sub_eq_inhomogeneousGauge L hK x
    have hle : gauge (K : Set E) (x - y) ≤ M := hgy.trans_le (hx₀ x)
    rcases hM_nonneg.eq_or_lt with hM0 | hMpos
    · have hxy0 : x - y = 0 := by_contra fun hne ↦
        ((ConvexBody.gauge_pos_iff hK).2 hne).not_ge (hle.trans hM0.symm.le)
      exact ⟨y, hyL, hxy0 ▸ (hM0 ▸ ⟨0, interior_subset hK, smul_zero _⟩)⟩
    · exact ⟨y, hyL, (ConvexBody.gauge_le_iff_mem_smul hK hMpos).1 hle⟩
  have hle_t : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)}, M ≤ t :=
    fun t ⟨ht, hcov⟩ ↦ let ⟨y, hyL, hmem⟩ := hcov x₀
      (inhomogeneousGauge_le_gauge_sub K x₀ hyL).trans (gauge_le_of_mem ht hmem)
  have hcov_eq_M : coveringRadius L K = M :=
    le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hM_nonneg, hM_cov⟩)
      (le_csInf ⟨M, hM_nonneg, hM_cov⟩ hle_t)
  have hsSup_eq_M : sSup (Set.range (inhomogeneousGauge L K)) = M :=
    le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx₀ x))
      (le_csSup ⟨M, by rintro _ ⟨x, rfl⟩; exact hx₀ x⟩ (mem_range_self x₀))
  exact ⟨hcov_eq_M ▸ ⟨⟨hM_nonneg, hM_cov⟩, hle_t⟩, hcov_eq_M.trans hsSup_eq_M.symm,
    ⟨x₀, hcov_eq_M.symm⟩⟩

/-- **Attainment of the covering radius**: `coveringRadius L K` is the least nonnegative dilation
factor whose lattice translates cover `E`. -/
theorem coveringRadius_isLeast (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E)} (coveringRadius L K) :=
  (coveringRadius_attainment_core L hK).1

/-- Lattice translates of `coveringRadius L K • K` cover `E`. -/
theorem exists_mem_sub_mem_coveringRadius_smul (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (x : E) :
    ∃ y ∈ L, x - y ∈ coveringRadius L K • (K : Set E) := (coveringRadius_isLeast L hK).1.2 x

/-- Threshold characterization of `ZLattice.coveringRadius` for `t ≥ 0`. -/
theorem coveringRadius_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {t : ℝ} (ht : 0 ≤ t) :
    coveringRadius L K ≤ t ↔ ∀ x : E, ∃ y ∈ L, x - y ∈ t • (K : Set E) := by
  refine ⟨fun hle x ↦ ?_, coveringRadius_le_of_forall_exists ht⟩
  obtain ⟨y, hyL, hmem⟩ := exists_mem_sub_mem_coveringRadius_smul L hK x
  obtain ⟨u, huK, hux⟩ := mem_smul_set.1 hmem
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [le_antisymm hle (coveringRadius_nonneg L K), zero_smul] at hux
    exact ⟨y, hyL, mem_smul_set.2 ⟨0, interior_subset hK, by simpa using hux⟩⟩
  · refine ⟨y, hyL, mem_smul_set.2 ⟨(t⁻¹ * coveringRadius L K) • u,
      (K.convex.starConvex (interior_subset hK)).smul_mem huK
        (mul_nonneg (inv_nonneg.2 ht_pos.le) (coveringRadius_nonneg L K))
        ((inv_mul_le_one₀ ht_pos).2 hle), ?_⟩⟩
    rw [smul_smul, mul_inv_cancel_left₀ ht_pos.ne', hux]

/-- **Minimax gauge identity**: `coveringRadius L K = sup_{x ∈ E} d_K(x, L)`. -/
theorem coveringRadius_eq_sSup_inhomogeneousGauge (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    coveringRadius L K = sSup (Set.range (inhomogeneousGauge L K)) :=
  (coveringRadius_attainment_core L hK).2.1

/-- **Deep-hole attainment**: some `x₀ ∈ E` attains
`inhomogeneousGauge L K x₀ = coveringRadius L K`. -/
theorem exists_inhomogeneousGauge_eq_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ x₀ : E, inhomogeneousGauge L K x₀ = coveringRadius L K :=
  (coveringRadius_attainment_core L hK).2.2

/-- In positive dimension, `0 < coveringRadius L K` when `L` is discrete and `0 ∈ interior K`. -/
theorem coveringRadius_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hE : 0 < finrank ℝ E) :
    0 < coveringRadius L K := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  refine (coveringRadius_nonneg L K).lt_of_ne' fun h0 ↦ ?_
  have hsub : (L : Set E) = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ by
    obtain ⟨y, hyL, hmem⟩ := exists_mem_sub_mem_coveringRadius_smul L hK x
    rw [h0, zero_smul_set K.nonempty, mem_zero, sub_eq_zero] at hmem; exact hmem ▸ hyL⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  obtain ⟨v, hv0⟩ := exists_ne (0 : E)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete {(0 : L)}) 0 (mem_singleton 0)
  let c : ℝ := min (ε / (2 * ‖v‖)) 1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hc_pos : 0 < c := lt_min (by positivity) one_pos
  have hcv_L : c • v ∈ L := SetLike.mem_coe.1 (hsub ▸ mem_univ (c • v))
  have hdist : dist (⟨c • v, hcv_L⟩ : L) 0 < ε := by
    rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le).trans_lt
      ((by field_simp : (ε / (2 * ‖v‖)) * ‖v‖ = ε / 2).trans_lt (half_lt_self hε))
  exact smul_ne_zero hc_pos.ne' hv0 (congrArg Subtype.val (mem_singleton_iff.1 (hball hdist)))

/-- **Scaling the convex body**: dilating `K` by `c > 0` divides `coveringRadius L K` by `c`. -/
theorem coveringRadius_smul (L : Submodule ℤ E) (K : ConvexBody E) {c : ℝ} (hc : 0 < c) :
    coveringRadius L (c • K) = coveringRadius L K / c := by
  rw [coveringRadius_def, coveringRadius_def, div_eq_inv_mul, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (inv_nonneg.2 hc.le)]
  congr 1; ext t
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, smul_eq_mul,
    Set.mem_ofPred_eq, ConvexBody.coe_smul, smul_smul, mul_comm t c, mul_nonneg_iff_of_pos_left hc]

/-- **Body antitonicity**: `K ≤ K'` implies `coveringRadius L K' ≤ coveringRadius L K`. -/
theorem coveringRadius_antitone_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K K' : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hKK' : K ≤ K') :
    coveringRadius L K' ≤ coveringRadius L K :=
  coveringRadius_le_of_forall_exists (coveringRadius_nonneg L K) fun x ↦
    let ⟨y, hyL, hmem⟩ := exists_mem_sub_mem_coveringRadius_smul L hK x
    ⟨y, hyL, Set.smul_set_mono (SetLike.coe_subset_coe.2 hKK') hmem⟩

/-- **Lattice antitonicity**: `L ≤ M` implies `coveringRadius M K ≤ coveringRadius L K`. -/
theorem coveringRadius_antitone_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {M : Submodule ℤ E} {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hLM : L ≤ M) :
    coveringRadius M K ≤ coveringRadius L K :=
  coveringRadius_le_of_forall_exists (coveringRadius_nonneg L K) fun x ↦
    let ⟨y, hyL, hmem⟩ := exists_mem_sub_mem_coveringRadius_smul L hK x
    ⟨y, hLM hyL, hmem⟩
end CoveringAttainment

section JarnikInequalities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Jarník's lower inequality**: `successiveMin L K i / 2 ≤ coveringRadius L K` for every `i`. -/
theorem half_successiveMin_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ K, -x ∈ K) (i : Fin (finrank ℝ E)) :
    successiveMin L K i / 2 ≤ coveringRadius L K := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  have hKabs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)
  obtain ⟨b, -, -, -, hflag⟩ := exists_basis_gauge_eq_successiveMin L hK
  set V := b.flag i.castSucc
  have hV_ne_top : V ≠ ⊤ := fun htop ↦ by
    have hdim : finrank ℝ V = finrank ℝ (⊤ : Submodule ℝ E) := by rw [htop]
    rw [b.finrank_flag, Fin.val_castSucc, finrank_top] at hdim; exact i.isLt.ne hdim
  obtain ⟨w, hwL, hwV, hwmin⟩ := exists_mem_notMem_forall_gauge_le L hK hV_ne_top
  have hw_ge : successiveMin L K i ≤ gauge (K : Set E) w :=
    by_contra fun hlt ↦ hwV (hflag i w hwL (not_le.1 hlt))
  obtain ⟨y, hyL, hy_mem⟩ := exists_mem_sub_mem_coveringRadius_smul L hK ((1 / 2 : ℝ) • w)
  have hgy_sub : gauge (K : Set E) ((1 / 2 : ℝ) • w - y) ≤ coveringRadius L K :=
    gauge_le_of_mem (coveringRadius_nonneg L K) hy_mem
  have hgy : gauge (K : Set E) y ≤ gauge (K : Set E) w / 2 + coveringRadius L K := by
    have heq : y = (1 / 2 : ℝ) • w + -((1 / 2 : ℝ) • w - y) := by module
    calc gauge (K : Set E) y
        ≤ gauge (K : Set E) ((1 / 2 : ℝ) • w) + gauge (K : Set E) (-((1 / 2 : ℝ) • w - y)) :=
          (congrArg _ heq).trans_le (gauge_add_le K.convex hKabs _ _)
      _ = gauge (K : Set E) w / 2 + gauge (K : Set E) ((1 / 2 : ℝ) • w - y) := by
          rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul, gauge_neg hsymm]; ring
      _ ≤ gauge (K : Set E) w / 2 + coveringRadius L K := add_le_add_right hgy_sub _
  have hgw_sub : gauge (K : Set E) (w - y) ≤ gauge (K : Set E) w / 2 + coveringRadius L K := by
    have heq : w - y = (1 / 2 : ℝ) • w + ((1 / 2 : ℝ) • w - y) := by module
    calc gauge (K : Set E) (w - y)
        ≤ gauge (K : Set E) ((1 / 2 : ℝ) • w) + gauge (K : Set E) ((1 / 2 : ℝ) • w - y) :=
          (congrArg _ heq).trans_le (gauge_add_le K.convex hKabs _ _)
      _ = gauge (K : Set E) w / 2 + gauge (K : Set E) ((1 / 2 : ℝ) • w - y) := by
          rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul]; ring
      _ ≤ gauge (K : Set E) w / 2 + coveringRadius L K := add_le_add_right hgy_sub _
  have hw_le : gauge (K : Set E) w ≤ gauge (K : Set E) w / 2 + coveringRadius L K := by
    by_cases hyV : y ∈ V
    · exact (hwmin (w - y) (L.sub_mem hwL hyL)
        fun h ↦ hwV (by simpa using V.add_mem hyV h)).trans hgw_sub
    · exact (hwmin y hyL hyV).trans hgy
  linarith

/-- `packingRadius L K ≤ coveringRadius L K` for symmetric `K` with `0 ∈ interior K`. -/
theorem packingRadius_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    packingRadius L K ≤ coveringRadius L K := by
  rw [packingRadius_def]; split_ifs with hE
  · exact half_successiveMin_le_coveringRadius L hK hsymm ⟨0, hE⟩
  · exact coveringRadius_nonneg L K

/-- **Jarník's upper inequality**: `coveringRadius L K ≤ (∑ i, successiveMin L K i) / 2`. -/
theorem coveringRadius_le_half_sum_successiveMin (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ K, -x ∈ K) :
    coveringRadius L K ≤ (∑ i : Fin (finrank ℝ E), successiveMin L K i) / 2 := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  have hKabs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)
  have hg_smul (c : ℝ) (v : E) : gauge (K : Set E) (c • v) = |c| * gauge (K : Set E) v := by
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc, gauge_smul_of_nonneg hc, smul_eq_mul]
    · rw [show c • v = -((-c) • v) by rw [neg_smul, neg_neg], gauge_neg hsymm,
        gauge_smul_of_nonneg (by linarith : 0 ≤ -c), smul_eq_mul, abs_of_neg hc]
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hE0 | hEpos
  · have : Subsingleton E := Module.finrank_zero_iff.1 hE0
    have : IsEmpty (Fin (finrank ℝ E)) := hE0 ▸ Fin.isEmpty
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div]
    exact coveringRadius_le_of_forall_exists le_rfl fun x ↦
      ⟨0, L.zero_mem, ⟨0, interior_subset hK, Subsingleton.elim _ _⟩⟩
  · obtain ⟨b, hbL, hbg, -, -⟩ := exists_basis_gauge_eq_successiveMin L hK
    have ht_pos : 0 < (∑ i : Fin (finrank ℝ E), successiveMin L K i) / 2 :=
      half_pos ((successiveMin_pos L hK ⟨0, hEpos⟩).trans_le
        (Finset.single_le_sum (fun i _ ↦ successiveMin_nonneg L K i) (Finset.mem_univ _)))
    refine coveringRadius_le_of_forall_exists ht_pos.le fun x ↦ ?_
    let m : Fin (finrank ℝ E) → ℤ := fun i ↦ ⌊b.repr x i + 1 / 2⌋
    let y : E := ∑ i, m i • b i
    refine ⟨y, L.sum_mem fun i _ ↦ L.smul_mem (m i) (hbL i), ?_⟩
    rw [← ConvexBody.gauge_le_iff_mem_smul hK ht_pos, show x - y =
        ∑ i, (b.repr x i - (m i : ℝ)) • b i by
      conv_lhs => rw [← b.sum_repr x]
      simp only [y, ← Finset.sum_sub_distrib, sub_smul, Int.cast_smul_eq_zsmul]]
    calc gauge (K : Set E) (∑ i, (b.repr x i - (m i : ℝ)) • b i)
        ≤ ∑ i, gauge (K : Set E) ((b.repr x i - (m i : ℝ)) • b i) :=
          gauge_sum_le K.convex hKabs _ _
      _ = ∑ i, |b.repr x i - (m i : ℝ)| * successiveMin L K i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hg_smul, hbg i]
      _ ≤ ∑ i, (1 / 2 : ℝ) * successiveMin L K i := Finset.sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (successiveMin_nonneg L K i)
          have hlt : b.repr x i + 1 / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
          have hle : (m i : ℝ) ≤ b.repr x i + 1 / 2 := Int.floor_le _
          exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = (∑ i : Fin (finrank ℝ E), successiveMin L K i) / 2 := by rw [← Finset.mul_sum]; ring
end JarnikInequalities

section VoronoiNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- The closed Voronoi cell `𝒱(L) = Metric.voronoiCell (L : Set E) 0` of `0` relative to `L ⊆ E`. -/
def voronoiCell (L : Submodule ℤ E) : Set E := Metric.voronoiCell (L : Set E) 0

/-- Definitional unfolding of `ZLattice.voronoiCell`. -/
lemma voronoiCell_def (L : Submodule ℤ E) :
    voronoiCell L = Metric.voronoiCell (L : Set E) 0 := by rfl

/-- Membership characterization of `ZLattice.voronoiCell L`: `x` lies in the closed Voronoi cell of
`0` relative to `L` if and only if `‖x‖ ≤ ‖x - y‖` for every `y ∈ L`. -/
@[grind =]
lemma mem_voronoiCell_iff {L : Submodule ℤ E} {x : E} :
    x ∈ voronoiCell L ↔ ∀ y ∈ L, ‖x‖ ≤ ‖x - y‖ := by
  rw [voronoiCell_def, Metric.mem_voronoiCell_iff]
  simp only [SetLike.mem_coe, dist_eq_norm, sub_zero]

/-- The origin `0` belongs to `ZLattice.voronoiCell L`. -/
@[simp]
lemma zero_mem_voronoiCell (L : Submodule ℤ E) : (0 : E) ∈ voronoiCell L := by
  rw [voronoiCell_def]; exact Metric.self_mem_voronoiCell (L : Set E) 0

/-- Origin-symmetry of `ZLattice.voronoiCell L`. -/
theorem neg_mem_voronoiCell {L : Submodule ℤ E} {x : E} (hx : x ∈ voronoiCell L) :
    -x ∈ voronoiCell L := by
  rw [mem_voronoiCell_iff] at hx ⊢; intro y hy; have h := hx (-y) (L.neg_mem hy)
  rwa [norm_neg, show -x - y = -(x - -y) by abel, norm_neg]

/-- Closedness of `ZLattice.voronoiCell L`. -/
theorem isClosed_voronoiCell (L : Submodule ℤ E) : IsClosed (voronoiCell L) := by
  rw [voronoiCell_def]; exact Metric.isClosed_voronoiCell (L : Set E) 0

/-- For `y ∈ L`, the closed Voronoi cell of `y` relative to `L` equals `y +ᵥ voronoiCell L`. -/
theorem metric_voronoiCell_eq_vadd_voronoiCell {L : Submodule ℤ E} {y : E} (hy : y ∈ L) :
    Metric.voronoiCell (L : Set E) y = y +ᵥ voronoiCell L := by
  have hshift : y +ᵥ (L : Set E) = (L : Set E) := Set.ext fun z ↦ by
    simp only [mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ L.add_mem hy hw,
      fun hz ↦ ⟨z - y, L.sub_mem hz hy, add_sub_cancel y z⟩⟩
  have h := Metric.voronoiCell_vadd y (L : Set E) 0
  rwa [hshift, vadd_eq_add, add_zero, ← voronoiCell_def] at h

/-- For any discrete `ℤ`-submodule `L`, `0` lies in `interior (voronoiCell L)`. -/
theorem zero_mem_interior_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] :
    (0 : E) ∈ interior (voronoiCell L) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete {(0 : L)}) 0 (mem_singleton 0)
  refine mem_interior.2 ⟨Metric.ball 0 (ε / 2), fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hε)⟩
  rw [Metric.mem_ball, dist_zero_right] at hx; rw [mem_voronoiCell_iff]; intro y hyL
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_ge : ε ≤ ‖y‖ := by
      by_contra! hlt
      have hdist : dist (⟨y, hyL⟩ : L) 0 < ε := by
        simpa [Subtype.dist_eq, dist_zero_right] using hlt
      exact hy0 (congrArg Subtype.val (mem_singleton_iff.1 (hball hdist)))
    linarith [norm_sub_rev y x ▸ norm_sub_norm_le y x]

private lemma isClosed_coe_of_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    IsClosed (L : Set E) := by
  have hdisc : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  exact @AddSubgroup.isClosed_of_discreteTopology E _ _ _ _ L.toAddSubgroup hdisc
end VoronoiNormed

section VoronoiInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of `ZLattice.voronoiCell L` in any real inner product space. -/
theorem convex_voronoiCell (L : Submodule ℤ E) : Convex ℝ (voronoiCell L) := by
  rw [voronoiCell_def]; exact Metric.convex_voronoiCell (L : Set E) 0

variable [FiniteDimensional ℝ E]

/-- Compactness of `ZLattice.voronoiCell L` for a full discrete lattice `L`. -/
theorem isCompact_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsCompact (voronoiCell L) := by
  obtain ⟨C, hCcpt, -, hCcov⟩ := exists_compact_fundamental_cover L
  obtain ⟨R, hR⟩ := hCcpt.isBounded.subset_closedBall (0 : E)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiCell L)
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_)
  obtain ⟨y, hyL, hxyC⟩ := hCcov x
  have hxyR : ‖x - y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hxyC
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    ((mem_voronoiCell_iff.1 hx) y hyL).trans hxyR

/-- The closed Voronoi cell of a full discrete lattice `L` bundled as a `ConvexBody E`. -/
def voronoiBody (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : ConvexBody E where
  carrier := voronoiCell L
  convex' := convex_voronoiCell L
  isCompact' := isCompact_voronoiCell L
  nonempty' := ⟨0, zero_mem_voronoiCell L⟩

/-- Definitional unfolding of `ZLattice.voronoiBody`. -/
lemma voronoiBody_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    voronoiBody L = ⟨voronoiCell L, convex_voronoiCell L, isCompact_voronoiCell L,
      ⟨0, zero_mem_voronoiCell L⟩⟩ := by rfl

/-- The underlying set of `ZLattice.voronoiBody L` is `ZLattice.voronoiCell L`. -/
@[simp, grind =]
lemma coe_voronoiBody (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (voronoiBody L : Set E) = voronoiCell L := by rfl

/-- Membership in `ZLattice.voronoiBody L`: `x` belongs to the Voronoi convex body of `L` if and
only if `‖x‖ ≤ ‖x - y‖` for every `y ∈ L`. -/
@[simp, grind =]
lemma mem_voronoiBody_iff {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {x : E} :
    x ∈ voronoiBody L ↔ ∀ y ∈ L, ‖x‖ ≤ ‖x - y‖ := by
  rw [← SetLike.mem_coe, coe_voronoiBody, mem_voronoiCell_iff]

/-- `0` lies in the interior of `ZLattice.voronoiBody L`. -/
theorem zero_mem_interior_voronoiBody (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (0 : E) ∈ interior (voronoiBody L : Set E) := by
  rw [coe_voronoiBody]; exact zero_mem_interior_voronoiCell L

private lemma measure_bisector_eq_zero [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {x z : E} (hxz : x ≠ z) :
    μ {y : E | 2 * ⟪y, z - x⟫ = ‖z‖ ^ 2 - ‖x‖ ^ 2} = 0 := by
  refine measure_mono_null (fun y hy ↦ ?_)
    (Convex.addHaar_frontier μ (Metric.convex_bisectorHalfSpace x z))
  rw [mem_ofPred_eq] at hy
  refine ⟨subset_closure (Metric.mem_bisectorHalfSpace_iff.2 hy.le), fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hnorm : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz.symm)
  let w := y + (ε / (2 * ‖z - x‖)) • (z - x)
  have hw_mem : w ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact (by field_simp : ε / (2 * ‖z - x‖) * ‖z - x‖ = ε / 2).trans_lt (half_lt_self hε)
  have hw_bis := Metric.mem_bisectorHalfSpace_iff.1 (hball hw_mem)
  simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hw_bis
  linarith [show 0 < ε / (2 * ‖z - x‖) * ‖z - x‖ ^ 2 by positivity]

/-- **Fundamental-domain theorem for the lattice Voronoi cell**: `ZLattice.voronoiCell L` is an
additive fundamental domain for `L` with respect to any additive Haar measure `μ`. -/
theorem isAddFundamentalDomain_voronoiCell [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    IsAddFundamentalDomain L (voronoiCell L) μ where
  nullMeasurableSet := (isClosed_voronoiCell L).measurableSet.nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x ↦ by
    have hcov := Metric.iUnion_voronoiCell_of_isClosed (isClosed_coe_of_discrete L) ⟨0, L.zero_mem⟩
    obtain ⟨y, hyL, hxy⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x)
    rw [metric_voronoiCell_eq_vadd_voronoiCell hyL] at hxy
    obtain ⟨z, hzV, rfl⟩ := mem_vadd_set.1 hxy
    exact ⟨⟨-y, L.neg_mem hyL⟩, by change -y + (y + z) ∈ voronoiCell L; rwa [neg_add_cancel_left]⟩
  aedisjoint g₁ g₂ hne := by
    rw [Function.onFun, AEDisjoint]
    refine measure_mono_null (s := (g₁ +ᵥ voronoiCell L) ∩ (g₂ +ᵥ voronoiCell L))
      (t := {x : E | 2 * ⟪x, (g₂ : E) - (g₁ : E)⟫ = ‖(g₂ : E)‖ ^ 2 - ‖(g₁ : E)‖ ^ 2})
      (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_bisector_eq_zero μ fun h ↦ hne (Subtype.ext h))
    change x ∈ (g₁ : E) +ᵥ voronoiCell L at hx₁; change x ∈ (g₂ : E) +ᵥ voronoiCell L at hx₂
    rw [← metric_voronoiCell_eq_vadd_voronoiCell g₁.property] at hx₁
    rw [← metric_voronoiCell_eq_vadd_voronoiCell g₂.property] at hx₂
    have hb₁ := Metric.mem_bisectorHalfSpace_iff.1
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1
          ((Metric.mem_voronoiCell_iff.1 hx₁) g₂ g₂.property))
    have hb₂ := Metric.mem_bisectorHalfSpace_iff.1
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1
          ((Metric.mem_voronoiCell_iff.1 hx₂) g₁ g₁.property))
    have hneg : ⟪x, (g₁ : E) - (g₂ : E)⟫ = -⟪x, (g₂ : E) - (g₁ : E)⟫ := by
      rw [← neg_sub (g₂ : E) (g₁ : E), inner_neg_right]
    rw [hneg] at hb₂; rw [mem_ofPred_eq]; linarith

/-- **Covolume identity**: `volume.real (voronoiCell L) = covolume L volume`. -/
theorem volume_voronoiCell_eq_covolume [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    volume.real (voronoiCell L) = covolume L volume :=
  (covolume_eq_measure_fundamentalDomain L volume
    (isAddFundamentalDomain_voronoiCell L volume)).symm

private lemma zero_mem_interior_unitClosedBall :
    (0 : E) ∈ interior (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E) := by
  rw [ConvexBody.coe_closedBall]
  exact mem_interior.2 ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩

private lemma gauge_unitClosedBall (x : E) :
    gauge (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E) x = ‖x‖ := by
  rw [ConvexBody.coe_closedBall, gauge_closedBall zero_le_one, div_one]

/-- **Inradius inclusion**: `Metric.closedBall 0 (packingRadius L B₁) ⊆ voronoiCell L`. -/
theorem closedBall_packingRadius_subset_voronoiCell [Nontrivial E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Metric.closedBall (0 : E) (packingRadius L (ConvexBody.closedBall (0 : E) 1 zero_le_one)) ⊆
      voronoiCell L := by
  set B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hE : 0 < finrank ℝ E := Module.finrank_pos
  have h0B₁ : (0 : E) ∈ interior (B₁ : Set E) := zero_mem_interior_unitClosedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, packingRadius_of_finrank_pos L B₁ hE] at hx
  rw [mem_voronoiCell_iff]; intro y hyL
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hy_mem : y ∈ ‖y‖ • (B₁ : Set E) := by
      rw [← ConvexBody.gauge_le_iff_mem_smul h0B₁ hy_pos, gauge_unitClosedBall]
    linarith [(successiveMin_zero_le_iff L h0B₁ hE hy_pos.le).2 ⟨y, hyL, hy0, hy_mem⟩,
      norm_sub_rev y x ▸ norm_sub_norm_le y x]

private lemma inhomogeneousGauge_unitClosedBall_eq_norm_of_mem_voronoiCell
    {L : Submodule ℤ E} {x : E} (hx : x ∈ voronoiCell L) :
    inhomogeneousGauge L (ConvexBody.closedBall (0 : E) 1 zero_le_one) x = ‖x‖ := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hle : inhomogeneousGauge L B₁ x ≤ ‖x‖ := by
    simpa only [B₁, sub_zero, gauge_unitClosedBall] using
      inhomogeneousGauge_le_gauge_sub (L := L) B₁ x L.zero_mem
  refine le_antisymm hle (le_csInf ⟨gauge (B₁ : Set E) (x - 0), 0, L.zero_mem, rfl⟩ ?_)
  rintro _ ⟨y, hyL, rfl⟩; dsimp only [B₁]; rw [gauge_unitClosedBall]
  exact (mem_voronoiCell_iff.1 hx) y hyL

/-- **Circumradius identity**: `coveringRadius L B₁ = sSup ((‖·‖) '' voronoiCell L)`. -/
theorem coveringRadius_closedBall_eq_sSup_norm_voronoiCell
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    coveringRadius L (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
      sSup ((fun x : E ↦ ‖x‖) '' voronoiCell L) := by
  set B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  rw [coveringRadius_eq_sSup_inhomogeneousGauge L zero_mem_interior_unitClosedBall]
  congr 1; ext r; simp only [mem_range, mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    have hcov := Metric.iUnion_voronoiCell_of_isClosed (isClosed_coe_of_discrete L) ⟨0, L.zero_mem⟩
    obtain ⟨y, hyL, hxy⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x)
    rw [metric_voronoiCell_eq_vadd_voronoiCell hyL] at hxy
    obtain ⟨z, hzV, rfl⟩ := mem_vadd_set.1 hxy
    have hper : inhomogeneousGauge L B₁ (y +ᵥ z) = inhomogeneousGauge L B₁ z := by
      simpa only [vadd_eq_add, add_comm y z] using inhomogeneousGauge_add_mem L B₁ z hyL
    exact ⟨z, hzV, (inhomogeneousGauge_unitClosedBall_eq_norm_of_mem_voronoiCell hzV).symm.trans
      hper.symm⟩
  · rintro ⟨x, hxV, rfl⟩
    exact ⟨x, inhomogeneousGauge_unitClosedBall_eq_norm_of_mem_voronoiCell hxV⟩

/-- **Circumradius attainment**: some `x ∈ voronoiCell L` attains `‖x‖ = coveringRadius L B₁`. -/
theorem exists_mem_voronoiCell_norm_eq_coveringRadius
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ x ∈ voronoiCell L,
      ‖x‖ = coveringRadius L (ConvexBody.closedBall (0 : E) 1 zero_le_one) := by
  obtain ⟨x, hxV, hmax⟩ := (isCompact_voronoiCell L).exists_isMaxOn ⟨0, zero_mem_voronoiCell L⟩
    continuous_norm.continuousOn
  refine ⟨x, hxV, ?_⟩; rw [coveringRadius_closedBall_eq_sSup_norm_voronoiCell L]
  refine le_antisymm
    (le_csSup ((isCompact_voronoiCell L).image continuous_norm).bddAbove ⟨x, hxV, rfl⟩)
    (csSup_le ⟨‖(0 : E)‖, 0, zero_mem_voronoiCell L, rfl⟩ ?_)
  rintro _ ⟨z, hzV, rfl⟩; exact hmax hzV

/-- **Circumradius inclusion**: `voronoiCell L ⊆ Metric.closedBall 0 (coveringRadius L B₁)`. -/
theorem voronoiCell_subset_closedBall_coveringRadius
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    voronoiCell L ⊆
      Metric.closedBall (0 : E) (coveringRadius L (ConvexBody.closedBall (0 : E) 1 zero_le_one)) :=
  fun x hxV ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, coveringRadius_closedBall_eq_sSup_norm_voronoiCell]
    exact le_csSup ((isCompact_voronoiCell L).image continuous_norm).bddAbove ⟨x, hxV, rfl⟩
end VoronoiInnerProduct

section EuclideanWitnesses

/-- The standard integer lattice `ℤⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdEuclideanLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

/-- Definitional unfolding of `ZLattice.stdEuclideanLattice`. -/
lemma stdEuclideanLattice_def (n : ℕ) :
    stdEuclideanLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by rfl

private lemma stdEuclideanLattice_eq_toBasis (n : ℕ) :
    stdEuclideanLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := by
  rw [stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis]

/-- Discrete topology on `ZLattice.stdEuclideanLattice n`. -/
instance instDiscreteTopologyStdEuclideanLattice (n : ℕ) :
    DiscreteTopology (stdEuclideanLattice n) := by
  rw [stdEuclideanLattice_eq_toBasis]; infer_instance

/-- `ZLattice.stdEuclideanLattice n` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeStdEuclideanLattice (n : ℕ) :
    IsZLattice ℝ (stdEuclideanLattice n) := by
  refine ⟨?_⟩; rw [stdEuclideanLattice_eq_toBasis]
  exact IsZLattice.span_top (K := ℝ)
    (L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis))

/-- Membership in `ZLattice.stdEuclideanLattice n`: `x` lies in `ℤⁿ` if and only if every
coordinate `x i` is an integer. -/
@[simp, grind =]
lemma mem_stdEuclideanLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stdEuclideanLattice n ↔ ∀ i : Fin n, ∃ m : ℤ, x i = m := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [stdEuclideanLattice_eq_toBasis, b.mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simpa [b] using hm.symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by simpa [b] using hm.symm⟩⟩

/-- The standard planar integer lattice `ℤ²` inside `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable abbrev stdPlanarLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  stdEuclideanLattice 2

private lemma single_mem_stdEuclideanLattice {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) ∈ stdEuclideanLattice n :=
  mem_stdEuclideanLattice_iff.2 fun j ↦ by
    by_cases hji : j = i <;> [exact ⟨1, by simp [hji]⟩; exact ⟨0, by simp [hji]⟩]

private lemma one_le_norm_sq_of_mem_stdEuclideanLattice {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hxL : x ∈ stdEuclideanLattice n) (hx0 : x ≠ 0) : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 := by by_contra! hall; exact hx0 (by ext i; exact hall i)
  obtain ⟨m, hm⟩ := (mem_stdEuclideanLattice_iff.1 hxL) i₀
  have hm0 : m ≠ 0 := fun h ↦ hi₀ (by simp [hm, h])
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Int.one_le_abs hm0, sq_abs m] : (1 : ℤ) ≤ m ^ 2)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hm_sq.trans ((by simp [hm, Real.norm_eq_abs, sq_abs] : (m : ℝ) ^ 2 = ‖x i₀‖ ^ 2).trans_le
    (Finset.single_le_sum (f := fun i : Fin n ↦ ‖x i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀)))

/-- Positive admissibility witness: `ℤ²` is `Metric.ball 0 1`-admissible. -/
theorem isAdmissible_stdPlanarLattice_unitBall :
    IsAdmissible stdPlanarLattice (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isAdmissible_iff]; intro x hxL hx0 hxball; rw [Metric.mem_ball, dist_zero_right] at hxball
  nlinarith [norm_nonneg x, one_le_norm_sq_of_mem_stdEuclideanLattice hxL hx0]

/-- Negative admissibility witness: `ℤ²` is not `Metric.closedBall 0 1`-admissible. -/
theorem not_isAdmissible_stdPlanarLattice_unitClosedBall :
    ¬ IsAdmissible stdPlanarLattice (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isAdmissible_iff]; push Not
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  exact ⟨e₀, single_mem_stdEuclideanLattice 0, he₀_ne,
    by simp [Metric.mem_closedBall, dist_zero_right, e₀, PiLp.norm_single]⟩

private lemma voronoiCell_stdEuclideanLattice (n : ℕ) :
    voronoiCell (stdEuclideanLattice n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2} := by
  ext x; rw [mem_voronoiCell_iff]
  constructor
  · intro hx i
    let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have heᵢ_mem : eᵢ ∈ stdEuclideanLattice n := single_mem_stdEuclideanLattice i
    have hd₁ : dist x 0 ≤ dist x eᵢ := by rw [dist_zero_right, dist_eq_norm]; exact hx eᵢ heᵢ_mem
    have hd₂ : dist x 0 ≤ dist x (-eᵢ) := by
      rw [dist_zero_right, dist_eq_norm]
      exact hx (-eᵢ) ((stdEuclideanLattice n).neg_mem heᵢ_mem)
    have hb₁ := Metric.mem_bisectorHalfSpace_iff.1
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 hd₁)
    have hb₂ := Metric.mem_bisectorHalfSpace_iff.1
      (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 hd₂)
    have heᵢ_norm : ‖eᵢ‖ = 1 := by simp [eᵢ, PiLp.norm_single]
    rw [sub_zero, norm_zero, heᵢ_norm, EuclideanSpace.inner_single_right] at hb₁
    rw [sub_zero, norm_zero, norm_neg, heᵢ_norm, inner_neg_right,
      EuclideanSpace.inner_single_right] at hb₂
    simp only [one_mul, RCLike.conj_to_real] at hb₁ hb₂
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · intro hx y hyL
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := (mem_stdEuclideanLattice_iff.1 hyL) i
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hm]
      obtain ⟨ht_lo, ht_hi⟩ := abs_le.1 (hx i)
      rcases lt_trichotomy m 0 with hm' | rfl | hm'
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith
      · simp
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-- **Exact planar Voronoi cell**: `𝒱(ℤ²) = {x | |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2}`. -/
theorem voronoiCell_stdPlanarLattice :
    voronoiCell stdPlanarLattice =
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2} := by
  rw [voronoiCell_stdEuclideanLattice 2]; ext x; simp only [mem_ofPred_eq, Fin.forall_fin_two]

/-- For `n ≥ 1`, `packingRadius (stdEuclideanLattice n) B₁ = 1 / 2`. -/
theorem packingRadius_stdEuclideanLattice_unitClosedBall {n : ℕ} (hn : 0 < n) :
    packingRadius (stdEuclideanLattice n)
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one) = 1 / 2 := by
  set B₁ := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one
  have hfin : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp [hn]
  have h0B₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (B₁ : Set (EuclideanSpace ℝ (Fin n))) :=
    zero_mem_interior_unitClosedBall
  refine le_antisymm ?_ ?_
  · rw [packingRadius_of_finrank_pos _ B₁ hfin]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    have he₀_B₁ : e₀ ∈ (1 : ℝ) • (B₁ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [one_smul, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right]
      simp [e₀, PiLp.norm_single]
    linarith [(successiveMin_zero_le_iff (stdEuclideanLattice n) h0B₁ hfin zero_le_one).2
      ⟨e₀, single_mem_stdEuclideanLattice ⟨0, hn⟩, he₀_ne, he₀_B₁⟩]
  · rw [← isAdmissible_two_mul_smul_interior_iff_le_packingRadius (stdEuclideanLattice n) h0B₁
      hfin (by norm_num : (0 : ℝ) < 1 / 2), isAdmissible_iff]
    intro x hxL hx0 hxmem
    rw [mem_smul_interior_iff_gauge_lt h0B₁ (by norm_num : (0 : ℝ) < 2 * (1 / 2)),
      gauge_unitClosedBall] at hxmem
    nlinarith [norm_nonneg x, one_le_norm_sq_of_mem_stdEuclideanLattice hxL hx0]

/-- **Exact planar packing radius**: `ρ(ℤ², B₁) = 1 / 2`. -/
theorem packingRadius_stdPlanarLattice_unitClosedBall :
    packingRadius stdPlanarLattice
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = 1 / 2 :=
  packingRadius_stdEuclideanLattice_unitClosedBall two_pos

/-- For every `n`, `coveringRadius (stdEuclideanLattice n) B₁ = √n / 2`. -/
theorem coveringRadius_stdEuclideanLattice_unitClosedBall (n : ℕ) :
    coveringRadius (stdEuclideanLattice n)
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one) = Real.sqrt n / 2 := by
  rw [coveringRadius_closedBall_eq_sSup_norm_voronoiCell, voronoiCell_stdEuclideanLattice]
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 / 2 : ℝ)
  have hc_apply : ∀ i : Fin n, c i = 1 / 2 := fun _ ↦ rfl
  have hc_mem : ∀ i : Fin n, |c i| ≤ 1 / 2 := fun i ↦ by rw [hc_apply]; norm_num
  have hc_norm : ‖c‖ = Real.sqrt n / 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin n, ‖c i‖ ^ 2) = (n : ℝ) / 4 := by
      simp only [hc_apply, Real.norm_eq_abs]; norm_num; ring
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsum, Real.sqrt_div (Nat.cast_nonneg n), h4]
  have hbdd : ∀ y ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2}, y ≤ Real.sqrt n / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n / 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            obtain ⟨hlo, hhi⟩ := abs_le.1 (hx i); nlinarith
        _ = (n : ℝ) / 2 ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    nlinarith [norm_nonneg x, Real.sqrt_nonneg n]
  exact le_antisymm (csSup_le ⟨‖c‖, c, hc_mem, rfl⟩ hbdd)
    (le_csSup ⟨Real.sqrt n / 2, hbdd⟩ ⟨c, hc_mem, hc_norm⟩)

/-- **Exact planar covering radius**: `μ(ℤ², B₁) = √2 / 2`. -/
theorem coveringRadius_stdPlanarLattice_unitClosedBall :
    coveringRadius stdPlanarLattice
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) = Real.sqrt 2 / 2 := by
  simpa using coveringRadius_stdEuclideanLattice_unitClosedBall 2

/-- **Strict separation of planar packing and covering radii**: `ρ(ℤ², B₁) < μ(ℤ², B₁)`. -/
theorem packingRadius_lt_coveringRadius_stdPlanarLattice_unitClosedBall :
    packingRadius stdPlanarLattice
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) <
    coveringRadius stdPlanarLattice
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one) := by
  rw [packingRadius_stdPlanarLattice_unitClosedBall,
    coveringRadius_stdPlanarLattice_unitClosedBall]
  linarith [Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two]

/-- For `n ≥ 1`, the packing radius of `ℤⁿ` relative to `euclideanUnitCube n` equals `1 / 2`. -/
theorem packingRadius_stdEuclideanLattice_euclideanUnitCube {n : ℕ} (hn : 0 < n) :
    packingRadius (stdEuclideanLattice n) (ConvexBody.euclideanUnitCube n) = 1 / 2 := by
  have hfin : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp [hn]
  rw [packingRadius_of_finrank_pos _ _ hfin, stdEuclideanLattice_def,
    successiveMin_euclideanUnitCube]

/-- For `n ≥ 1`, the covering radius of `ℤⁿ` relative to `euclideanUnitCube n` equals `1 / 2`. -/
theorem coveringRadius_stdEuclideanLattice_euclideanUnitCube {n : ℕ} (hn : 0 < n) :
    coveringRadius (stdEuclideanLattice n) (ConvexBody.euclideanUnitCube n) = 1 / 2 := by
  refine le_antisymm (coveringRadius_le_of_forall_exists (by norm_num) fun x ↦ ?_)
    (packingRadius_stdEuclideanLattice_euclideanUnitCube hn ▸
      packingRadius_le_coveringRadius (stdEuclideanLattice n)
        (ConvexBody.zero_mem_interior_euclideanUnitCube n)
        (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitCube hx))
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ (⌊x i + 1 / 2⌋ : ℝ)
  have hy_apply : ∀ i : Fin n, y i = (⌊x i + 1 / 2⌋ : ℝ) := fun _ ↦ rfl
  refine ⟨y, mem_stdEuclideanLattice_iff.2 fun i ↦ ⟨⌊x i + 1 / 2⌋, hy_apply i⟩,
    ⟨(2 : ℝ) • (x - y), ?_, by module⟩⟩
  rw [ConvexBody.coe_euclideanUnitCube, mem_ofPred_eq]; intro i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hy_apply]
  have hlt : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hle : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Sharpness of `ρ(L, K) ≤ μ(L, K)`**: for the $L^\infty$-cube `ConvexBody.euclideanUnitCube n`
(`n ≥ 1`), both the packing and covering radii of `ℤⁿ` equal `1 / 2`. -/
theorem packingRadius_eq_coveringRadius_stdEuclideanLattice_euclideanUnitCube {n : ℕ} (hn : 0 < n) :
    packingRadius (stdEuclideanLattice n) (ConvexBody.euclideanUnitCube n) =
      coveringRadius (stdEuclideanLattice n) (ConvexBody.euclideanUnitCube n) := by
  rw [packingRadius_stdEuclideanLattice_euclideanUnitCube hn,
    coveringRadius_stdEuclideanLattice_euclideanUnitCube hn]
end EuclideanWitnesses

end ZLattice

end
