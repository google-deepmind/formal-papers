module

public import PaperLib.Analysis.PotentialTheory.PointSourcePotential
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Harmonicity, Subharmonicity, and Maximum Principles for Inverse-Square Potentials

This module establishes sign criteria for the Laplacian, harmonicity in dimension four,
subharmonicity and superharmonicity across critical dimension four, absence of interior local
extrema, and boundary attainment and boundary-only localization of global extrema for the
combined inverse-square point-source potential
`InnerProductSpace.pointSourcePotential S w x = ∑ i, w i / ‖x - S i‖ ^ 2`
in any finite-dimensional real inner product space `E`.

## Main results

* `InnerProductSpace.laplacian_pointSourcePotential_nonneg`,
  `InnerProductSpace.laplacian_pointSourcePotential_pos`,
  `InnerProductSpace.laplacian_pointSourcePotential_nonpos`,
  `InnerProductSpace.laplacian_pointSourcePotential_neg`, and
  `InnerProductSpace.laplacian_pointSourcePotential_eq_zero`: sign and vanishing of the Laplacian
  according to whether `Module.finrank ℝ E` is below, equal to, or above `4`.
* `InnerProductSpace.harmonicAt_pointSourcePotential`,
  `InnerProductSpace.harmonicOnNhd_pointSourcePotential_compl_range`, and
  `InnerProductSpace.harmonicContOnCl_pointSourcePotential`: harmonicity away from sources and
  continuity up to the boundary when `Module.finrank ℝ E = 4`.
* `InnerProductSpace.subharmonicOn_pointSourcePotential` and
  `InnerProductSpace.subharmonicOn_neg_pointSourcePotential`: continuous subharmonicity for
  `Module.finrank ℝ E ≤ 4` and superharmonicity for `4 ≤ Module.finrank ℝ E`.
* `InnerProductSpace.not_isLocalMax_pointSourcePotential` and
  `InnerProductSpace.not_isLocalMin_pointSourcePotential`: absence of local extrema away from
  positively weighted sources.
* `InnerProductSpace.mem_frontier_of_isMaxOn_pointSourcePotential`,
  `InnerProductSpace.exists_mem_frontier_isMaxOn_pointSourcePotential`,
  `InnerProductSpace.mem_frontier_of_isMinOn_pointSourcePotential`,
  `InnerProductSpace.exists_mem_frontier_isMinOn_pointSourcePotential`,
  `InnerProductSpace.exists_mem_frontier_isMaxOn_pointSourcePotential_of_nonempty`,
  `InnerProductSpace.exists_mem_frontier_isMinOn_pointSourcePotential_of_nonempty`,
  `InnerProductSpace.harmonicOnNhd_and_exists_mem_frontier_extrema_pointSourcePotential`, and
  `InnerProductSpace.harmonicOnNhd_and_frontier_only_extrema_pointSourcePotential`: boundary
  attainment and boundary-only localization of global extrema on closures of open sets.

All results are proved under the standard Lean axioms.

## References

* Keaton Coletti, Pawel Kalczynski, Zvi Drezner, *On the combined inverse-square effect of
  multiple point sources in multidimensional space*, arXiv:2305.02912 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Laplacian

namespace InnerProductSpace

section LaplacianSignsAndHarmonicity

private theorem isOpen_compl_range_sources {E ι : Type*} [TopologicalSpace E] [T1Space E]
    [Finite ι] (S : ι → E) : IsOpen (Set.range S)ᶜ :=
  (Set.finite_range S).isClosed.isOpen_compl

private theorem ne_of_mem_compl_range {E ι : Type*} {S : ι → E} {x : E}
    (hx : x ∈ (Set.range S)ᶜ) (i : ι) : x ≠ S i :=
  fun h ↦ hx ⟨i, h.symm⟩

private theorem mem_compl_range_of_forall_ne {E ι : Type*} {S : ι → E} {x : E}
    (hx : ∀ i, x ≠ S i) : x ∈ (Set.range S)ᶜ := by
  rintro ⟨i, rfl⟩
  exact hx i rfl

/-- When `Module.finrank ℝ E ≤ 4` and all source weights are nonnegative, the Laplacian of
`InnerProductSpace.pointSourcePotential S w` is nonnegative away from all sources. -/
theorem laplacian_pointSourcePotential_nonneg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : Module.finrank ℝ E ≤ 4) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x ≠ S i) :
    0 ≤ Δ (pointSourcePotential S w) x := by
  rw [laplacian_pointSourcePotential hx]
  have hcoeff : 0 ≤ 8 - 2 * (Module.finrank ℝ E : ℝ) := by
    have hdim' : (Module.finrank ℝ E : ℝ) ≤ 4 := Nat.cast_le.mpr hdim
    linarith
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg hcoeff (hw i)) (sq_nonneg _)

/-- When `Module.finrank ℝ E < 4` and `S` is a nonempty family of strictly positively weighted
sources, the Laplacian of `InnerProductSpace.pointSourcePotential S w` is strictly positive away
from all sources. -/
theorem laplacian_pointSourcePotential_pos {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : Module.finrank ℝ E < 4) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    0 < Δ (pointSourcePotential S w) x := by
  rw [laplacian_pointSourcePotential hx]
  have hcoeff : 0 < 8 - 2 * (Module.finrank ℝ E : ℝ) := by
    have hdim' : (Module.finrank ℝ E : ℝ) < 4 := Nat.cast_lt.mpr hdim
    linarith
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hden : 0 < (‖x - S i‖ ^ 2) ^ 2 :=
    pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))) 2) 2
  exact div_pos (mul_pos hcoeff (hw i)) hden

/-- When `4 ≤ Module.finrank ℝ E` and all source weights are nonnegative, the Laplacian of
`InnerProductSpace.pointSourcePotential S w` is nonpositive away from all sources. -/
theorem laplacian_pointSourcePotential_nonpos {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : 4 ≤ Module.finrank ℝ E) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x ≠ S i) :
    Δ (pointSourcePotential S w) x ≤ 0 := by
  rw [laplacian_pointSourcePotential hx]
  have hcoeff : 8 - 2 * (Module.finrank ℝ E : ℝ) ≤ 0 := by
    have hdim' : (4 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hdim
    linarith
  exact Finset.sum_nonpos fun i _ ↦
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoeff (hw i)) (sq_nonneg _)

/-- When `4 < Module.finrank ℝ E` and `S` is a nonempty family of strictly positively weighted
sources, the Laplacian of `InnerProductSpace.pointSourcePotential S w` is strictly negative away
from all sources. -/
theorem laplacian_pointSourcePotential_neg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : 4 < Module.finrank ℝ E) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    Δ (pointSourcePotential S w) x < 0 := by
  rw [laplacian_pointSourcePotential hx]
  have hcoeff : 8 - 2 * (Module.finrank ℝ E : ℝ) < 0 := by
    have hdim' : (4 : ℝ) < Module.finrank ℝ E := Nat.ofNat_lt_cast.mpr hdim
    linarith
  refine Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty
  have hden : 0 < (‖x - S i‖ ^ 2) ^ 2 :=
    pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))) 2) 2
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff (hw i)) hden

/-- In a four-dimensional real inner product space `E` (`Module.finrank ℝ E = 4`), the Laplacian of
`InnerProductSpace.pointSourcePotential S w` vanishes at every point distinct from all sources,
for arbitrary source weights. -/
theorem laplacian_pointSourcePotential_eq_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : Module.finrank ℝ E = 4) (hx : ∀ i, x ≠ S i) :
    Δ (pointSourcePotential S w) x = 0 := by
  rw [laplacian_pointSourcePotential hx, hdim]
  norm_num

/-- In a four-dimensional real inner product space `E`,
`InnerProductSpace.pointSourcePotential S w` is harmonic at every point `x` distinct from all
sources. -/
theorem harmonicAt_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : Module.finrank ℝ E = 4) (hx : ∀ i, x ≠ S i) :
    HarmonicAt (pointSourcePotential S w) x := by
  refine ⟨contDiffAt_pointSourcePotential hx, ?_⟩
  filter_upwards [(isOpen_compl_range_sources S).mem_nhds (mem_compl_range_of_forall_ne hx)]
    with y hy
  exact laplacian_pointSourcePotential_eq_zero hdim (ne_of_mem_compl_range hy)

/-- In a four-dimensional real inner product space `E`,
`InnerProductSpace.pointSourcePotential S w` is harmonic on a neighborhood of `(Set.range S)ᶜ` for
arbitrary finite source families and arbitrary weights. -/
theorem harmonicOnNhd_pointSourcePotential_compl_range {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hdim : Module.finrank ℝ E = 4) (S : ι → E) (w : ι → ℝ) :
    HarmonicOnNhd (pointSourcePotential S w) (Set.range S)ᶜ :=
  fun _ hx ↦ harmonicAt_pointSourcePotential hdim (ne_of_mem_compl_range hx)

/-- In a four-dimensional real inner product space `E`,
`InnerProductSpace.pointSourcePotential S w` is harmonic on `Ω` and continuous on `closure Ω`
whenever `closure Ω` is disjoint from `Set.range S`. -/
theorem harmonicContOnCl_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hdim : Module.finrank ℝ E = 4) (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicContOnCl (pointSourcePotential S w) Ω :=
  ((harmonicOnNhd_pointSourcePotential_compl_range hdim S w).mono
    hdisj.subset_compl_right).harmonicContOnCl

/-- When `Module.finrank ℝ E ≤ 4` and all source weights are nonnegative,
`InnerProductSpace.pointSourcePotential S w` is continuously subharmonic (`TauCeti.SubharmonicOn`)
on any set `U` disjoint from `Set.range S`. -/
theorem subharmonicOn_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {S : ι → E} {w : ι → ℝ} {U : Set E}
    (hdim : Module.finrank ℝ E ≤ 4) (hw : ∀ i, 0 ≤ w i) (hU : Disjoint U (Set.range S)) :
    TauCeti.SubharmonicOn (pointSourcePotential S w) U := by
  have hcompl : TauCeti.SubharmonicOn (pointSourcePotential S w) (Set.range S)ᶜ := by
    refine ⟨continuousOn_pointSourcePotential disjoint_compl_left, fun x hx ↦ ?_⟩
    obtain ⟨ε, hε, hε_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_compl_range_sources S).mem_nhds hx)
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hcball_sub : closedBall x r ⊆ (Set.range S)ᶜ :=
      (closedBall_subset_closedBall hr.2.le).trans hε_sub
    have hcball_disj : Disjoint (closedBall x r) (Set.range S) :=
      disjoint_compl_left.mono_left hcball_sub
    have hball_disj : Disjoint (ball x r) (Set.range S) :=
      hcball_disj.mono_left ball_subset_closedBall
    exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
      (contDiffOn_pointSourcePotential hball_disj)
      (continuousOn_pointSourcePotential hcball_disj)
      (fun y hy ↦ laplacian_pointSourcePotential_nonneg hdim hw
        (ne_source_of_mem_of_disjoint hy hball_disj))
      hr.1
  exact hcompl.mono hU.subset_compl_right

/-- When `4 ≤ Module.finrank ℝ E` and all source weights are nonnegative,
`-InnerProductSpace.pointSourcePotential S w` is continuously subharmonic
(`TauCeti.SubharmonicOn`) on any set `U` disjoint from `Set.range S` (so
`InnerProductSpace.pointSourcePotential S w` is superharmonic there). -/
theorem subharmonicOn_neg_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {S : ι → E} {w : ι → ℝ} {U : Set E}
    (hdim : 4 ≤ Module.finrank ℝ E) (hw : ∀ i, 0 ≤ w i) (hU : Disjoint U (Set.range S)) :
    TauCeti.SubharmonicOn (-pointSourcePotential S w) U := by
  have hcompl : TauCeti.SubharmonicOn (-pointSourcePotential S w) (Set.range S)ᶜ := by
    refine ⟨(continuousOn_pointSourcePotential disjoint_compl_left).neg, fun x hx ↦ ?_⟩
    obtain ⟨ε, hε, hε_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_compl_range_sources S).mem_nhds hx)
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hcball_sub : closedBall x r ⊆ (Set.range S)ᶜ :=
      (closedBall_subset_closedBall hr.2.le).trans hε_sub
    have hcball_disj : Disjoint (closedBall x r) (Set.range S) :=
      disjoint_compl_left.mono_left hcball_sub
    have hball_disj : Disjoint (ball x r) (Set.range S) :=
      hcball_disj.mono_left ball_subset_closedBall
    exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
      (contDiffOn_pointSourcePotential hball_disj).neg
      (continuousOn_pointSourcePotential hcball_disj).neg
      (fun y hy ↦ by
        rw [congrFun laplacian_neg y, Pi.neg_apply, neg_nonneg]
        exact laplacian_pointSourcePotential_nonpos hdim hw
          (ne_source_of_mem_of_disjoint hy hball_disj))
      hr.1
  exact hcompl.mono hU.subset_compl_right

end LaplacianSignsAndHarmonicity

section NoLocalExtrema

/-- When `Module.finrank ℝ E ≤ 4`, `InnerProductSpace.pointSourcePotential S w` for a nonempty
family of strictly positively weighted sources has no local maximum at any point `x` distinct from
all sources. -/
theorem not_isLocalMax_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : Module.finrank ℝ E ≤ 4) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ¬ IsLocalMax (pointSourcePotential S w) x := by
  intro hmax
  have hnhds : ∀ᶠ y in 𝓝 x, y ∈ (Set.range S)ᶜ :=
    (isOpen_compl_range_sources S).mem_nhds (mem_compl_range_of_forall_ne hx)
  have hlap : ∀ᶠ y in 𝓝 x, 0 ≤ Δ (pointSourcePotential S w) y :=
    hnhds.mono fun y hy ↦
      laplacian_pointSourcePotential_nonneg hdim (fun i ↦ (hw i).le) (ne_of_mem_compl_range hy)
  have hev := TauCeti.eventually_eq_of_laplacian_nonneg_of_isLocalMax
    (contDiffAt_pointSourcePotential hx) hlap hmax
  exact not_eventuallyEq_const_pointSourcePotential hw hx (pointSourcePotential S w x) hev

/-- When `4 ≤ Module.finrank ℝ E`, `InnerProductSpace.pointSourcePotential S w` for a nonempty
family of strictly positively weighted sources has no local minimum at any point `x` distinct from
all sources. -/
theorem not_isLocalMin_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {x : E}
    (hdim : 4 ≤ Module.finrank ℝ E) (hw : ∀ i, 0 < w i) (hx : ∀ i, x ≠ S i) :
    ¬ IsLocalMin (pointSourcePotential S w) x := by
  intro hmin
  have hnhds : ∀ᶠ y in 𝓝 x, y ∈ (Set.range S)ᶜ :=
    (isOpen_compl_range_sources S).mem_nhds (mem_compl_range_of_forall_ne hx)
  have hlap : ∀ᶠ y in 𝓝 x, Δ (pointSourcePotential S w) y ≤ 0 :=
    hnhds.mono fun y hy ↦
      laplacian_pointSourcePotential_nonpos hdim (fun i ↦ (hw i).le) (ne_of_mem_compl_range hy)
  have hev := TauCeti.eventually_eq_of_laplacian_nonpos_of_isLocalMin
    (contDiffAt_pointSourcePotential hx) hlap hmin
  exact not_eventuallyEq_const_pointSourcePotential hw hx (pointSourcePotential S w x) hev

end NoLocalExtrema

section BoundaryExtrema

/-- If `Ω` is open, `closure Ω` is disjoint from positively weighted point sources `S`,
`InnerProductSpace.pointSourcePotential S w` is non-constant on `Ω`, and `Module.finrank ℝ E ≤ 4`,
then every maximizer of `InnerProductSpace.pointSourcePotential S w` on `closure Ω` lies on
`frontier Ω` (with no boundedness or connectedness assumption on `Ω`). -/
theorem mem_frontier_of_isMaxOn_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, pointSourcePotential S w x ≠ pointSourcePotential S w y)
    (hdim : Module.finrank ℝ E ≤ 4) {x : E} (hx : x ∈ closure Ω)
    (hmax : IsMaxOn (pointSourcePotential S w) (closure Ω) x) :
    x ∈ frontier Ω := by
  have ⟨hι, _, _⟩ := nonempty_and_nontrivial_of_nonconstant_pointSourcePotential hnc
  rw [hΩ.frontier_eq]
  refine ⟨hx, fun hxΩ ↦ ?_⟩
  have hloc : IsLocalMax (pointSourcePotential S w) x :=
    hmax.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  exact not_isLocalMax_pointSourcePotential hdim hw (ne_source_of_mem_of_disjoint hx hdisj) hloc

/-- If `Ω` is open, `closure Ω` is disjoint from positively weighted point sources `S`,
`InnerProductSpace.pointSourcePotential S w` is non-constant on `Ω`, and `Module.finrank ℝ E ≤ 4`,
then `InnerProductSpace.pointSourcePotential S w` attains a global maximum on `closure Ω` at a
point of `frontier Ω`, and every global maximizer on `closure Ω` belongs to `frontier Ω` (even if
`Ω` is unbounded or disconnected). -/
theorem exists_mem_frontier_isMaxOn_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, pointSourcePotential S w x ≠ pointSourcePotential S w y)
    (hdim : Module.finrank ℝ E ≤ 4) :
    (∃ x ∈ frontier Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω := by
  refine ⟨?_, fun x hx hmax ↦
    mem_frontier_of_isMaxOn_pointSourcePotential hw hΩ hdisj hnc hdim hx hmax⟩
  have ⟨hι, _, ⟨x₀, hx₀Ω⟩⟩ := nonempty_and_nontrivial_of_nonconstant_pointSourcePotential hnc
  have hx₀_cl : x₀ ∈ closure Ω := subset_closure hx₀Ω
  have hx₀_pos : 0 < pointSourcePotential S w x₀ :=
    pointSourcePotential_pos hw (ne_source_of_mem_of_disjoint hx₀_cl hdisj)
  obtain ⟨K₀, hK₀, hK₀_lt⟩ := Filter.mem_cocompact.mp
    (tendsto_pointSourcePotential_cocompact S w (Iio_mem_nhds hx₀_pos))
  let K : Set E := closure Ω ∩ pointSourcePotential S w ⁻¹' Set.Ici (pointSourcePotential S w x₀)
  have hcont : ContinuousOn (pointSourcePotential S w) (closure Ω) :=
    continuousOn_pointSourcePotential hdisj
  have hK_closed : IsClosed K :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK_compact : IsCompact K := by
    refine hK₀.of_isClosed_subset hK_closed fun y ⟨_, hy_ge⟩ ↦ ?_
    by_contra hyK₀
    have hlt : pointSourcePotential S w y < pointSourcePotential S w x₀ := hK₀_lt hyK₀
    simp only [Set.mem_preimage, Set.mem_Ici] at hy_ge
    linarith
  have hx₀K : x₀ ∈ K := ⟨hx₀_cl, le_rfl⟩
  obtain ⟨x, hxK, hxmaxK⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀K⟩ (hcont.mono Set.inter_subset_left)
  have hxmax : IsMaxOn (pointSourcePotential S w) (closure Ω) x := by
    intro y hy
    by_cases hy_ge : pointSourcePotential S w x₀ ≤ pointSourcePotential S w y
    · exact hxmaxK ⟨hy, hy_ge⟩
    · exact (lt_of_not_ge hy_ge).le.trans (hxmaxK hx₀K)
  exact ⟨x, mem_frontier_of_isMaxOn_pointSourcePotential hw hΩ hdisj hnc hdim hxK.1 hxmax, hxmax⟩

/-- If `Ω` is open, `closure Ω` is disjoint from positively weighted point sources `S`,
`InnerProductSpace.pointSourcePotential S w` is non-constant on `Ω`, and `4 ≤ Module.finrank ℝ E`,
then every minimizer of `InnerProductSpace.pointSourcePotential S w` on `closure Ω` lies on
`frontier Ω` (with no boundedness or connectedness assumption on `Ω`). -/
theorem mem_frontier_of_isMinOn_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, pointSourcePotential S w x ≠ pointSourcePotential S w y)
    (hdim : 4 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ closure Ω)
    (hmin : IsMinOn (pointSourcePotential S w) (closure Ω) x) :
    x ∈ frontier Ω := by
  have ⟨hι, _, _⟩ := nonempty_and_nontrivial_of_nonconstant_pointSourcePotential hnc
  rw [hΩ.frontier_eq]
  refine ⟨hx, fun hxΩ ↦ ?_⟩
  have hloc : IsLocalMin (pointSourcePotential S w) x :=
    hmin.isLocalMin (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  exact not_isLocalMin_pointSourcePotential hdim hw (ne_source_of_mem_of_disjoint hx hdisj) hloc

/-- If `Ω` is a bounded open set, `closure Ω` is disjoint from positively weighted point sources
`S`, `InnerProductSpace.pointSourcePotential S w` is non-constant on `Ω`, and
`4 ≤ Module.finrank ℝ E`, then `InnerProductSpace.pointSourcePotential S w` attains a global
minimum on `closure Ω` at a point of `frontier Ω`, and every global minimizer on `closure Ω`
belongs to `frontier Ω`. -/
theorem exists_mem_frontier_isMinOn_pointSourcePotential {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S))
    (hnc : ∃ x ∈ Ω, ∃ y ∈ Ω, pointSourcePotential S w x ≠ pointSourcePotential S w y)
    (hdim : 4 ≤ Module.finrank ℝ E) :
    (∃ x ∈ frontier Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω := by
  refine ⟨?_, fun x hx hmin ↦
    mem_frontier_of_isMinOn_pointSourcePotential hw hΩ hdisj hnc hdim hx hmin⟩
  have ⟨_, _, hne⟩ := nonempty_and_nontrivial_of_nonconstant_pointSourcePotential hnc
  obtain ⟨x, hx, hmin⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMinOn hne.closure (continuousOn_pointSourcePotential hdisj)
  exact ⟨x, mem_frontier_of_isMinOn_pointSourcePotential hw hΩ hdisj hnc hdim hx hmin, hmin⟩

/-- For any nonempty open set `Ω` in a finite-dimensional real inner product space `E` with
`Module.finrank ℝ E ≤ 4` whose closure is disjoint from a nonempty family of positively weighted
point sources, `InnerProductSpace.pointSourcePotential S w` attains its maximum on `closure Ω` at
a point of `frontier Ω`, and every maximizer on `closure Ω` lies in `frontier Ω`. -/
theorem exists_mem_frontier_isMaxOn_pointSourcePotential_of_nonempty {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hdisj : Disjoint (closure Ω) (Set.range S)) (hdim : Module.finrank ℝ E ≤ 4) :
    (∃ x ∈ frontier Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω :=
  exists_mem_frontier_isMaxOn_pointSourcePotential hw hΩ hdisj
    (exists_ne_pointSourcePotential_of_isOpen hw hΩ hne (hdisj.mono_left subset_closure)) hdim

/-- For any nonempty bounded open set `Ω` in a finite-dimensional real inner product space `E` with
`4 ≤ Module.finrank ℝ E` whose closure is disjoint from a nonempty family of positively weighted
point sources, `InnerProductSpace.pointSourcePotential S w` attains its minimum on `closure Ω` at
a point of `frontier Ω`, and every minimizer on `closure Ω` lies in `frontier Ω`. -/
theorem exists_mem_frontier_isMinOn_pointSourcePotential_of_nonempty {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hw : ∀ i, 0 < w i) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) (hdim : 4 ≤ Module.finrank ℝ E) :
    (∃ x ∈ frontier Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x) ∧
      ∀ x ∈ closure Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω :=
  exists_mem_frontier_isMinOn_pointSourcePotential hw hΩ hΩ_bdd hdisj
    (exists_ne_pointSourcePotential_of_isOpen hw hΩ hne (hdisj.mono_left subset_closure)) hdim

/-- In a four-dimensional real inner product space `E` (`Module.finrank ℝ E = 4`), for any finite
source family `S`, arbitrary weights `w`, and nonempty bounded set `Ω` with `closure Ω` disjoint
from `Set.range S`, `InnerProductSpace.pointSourcePotential S w` is harmonic on `(Set.range S)ᶜ`
and attains both a global maximum and a global minimum over `closure Ω` at points of
`frontier Ω`. -/
theorem harmonicOnNhd_and_exists_mem_frontier_extrema_pointSourcePotential {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hdim : Module.finrank ℝ E = 4) (S : ι → E) (w : ι → ℝ) {Ω : Set E}
    (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicOnNhd (pointSourcePotential S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x) := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hcont : ContinuousOn (pointSourcePotential S w) (closure Ω) :=
    continuousOn_pointSourcePotential hdisj
  have hcd : ∀ ⦃x⦄, x ∈ interior (closure Ω) → ContDiffAt ℝ 2 (pointSourcePotential S w) x :=
    fun _ hx ↦ contDiffAt_pointSourcePotential
      (ne_source_of_mem_of_disjoint (interior_subset hx) hdisj)
  have hlap_zero : ∀ ⦃x⦄, x ∈ interior (closure Ω) → Δ (pointSourcePotential S w) x = 0 :=
    fun _ hx ↦ laplacian_pointSourcePotential_eq_zero hdim
      (ne_source_of_mem_of_disjoint (interior_subset hx) hdisj)
  obtain ⟨xmax, hxmax_fr, hxmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_laplacian_nonneg
    hK hne.closure hcont hcd (fun _ hx ↦ (hlap_zero hx).ge)
  obtain ⟨xmin, hxmin_fr, hxmin⟩ := TauCeti.exists_mem_frontier_isMinOn_of_laplacian_nonpos
    hK hne.closure hcont hcd (fun _ hx ↦ (hlap_zero hx).le)
  exact ⟨harmonicOnNhd_pointSourcePotential_compl_range hdim S w,
    ⟨xmax, frontier_closure_subset hxmax_fr, hxmax⟩,
    ⟨xmin, frontier_closure_subset hxmin_fr, hxmin⟩⟩

/-- In a four-dimensional real inner product space `E` (`Module.finrank ℝ E = 4`), for a nonempty
family of strictly positively weighted point sources and a nonempty bounded open set `Ω` with
`closure Ω` disjoint from `Set.range S`, `InnerProductSpace.pointSourcePotential S w` is harmonic
on `(Set.range S)ᶜ`, attains both a maximum and a minimum over `closure Ω` on `frontier Ω`, and
has no maximizers or minimizers outside `frontier Ω`. -/
theorem harmonicOnNhd_and_frontier_only_extrema_pointSourcePotential {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nonempty ι]
    {S : ι → E} {w : ι → ℝ} {Ω : Set E}
    (hdim : Module.finrank ℝ E = 4) (hw : ∀ i, 0 < w i)
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hdisj : Disjoint (closure Ω) (Set.range S)) :
    HarmonicOnNhd (pointSourcePotential S w) (Set.range S)ᶜ ∧
      (∃ x ∈ frontier Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x) ∧
      (∃ x ∈ frontier Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x) ∧
      (∀ x ∈ closure Ω, IsMaxOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω) ∧
      (∀ x ∈ closure Ω, IsMinOn (pointSourcePotential S w) (closure Ω) x → x ∈ frontier Ω) := by
  obtain ⟨hmax_ex, hmax_only⟩ :=
    exists_mem_frontier_isMaxOn_pointSourcePotential_of_nonempty hw hΩ hne hdisj hdim.le
  obtain ⟨hmin_ex, hmin_only⟩ :=
    exists_mem_frontier_isMinOn_pointSourcePotential_of_nonempty hw hΩ hne hΩ_bdd hdisj hdim.ge
  exact ⟨harmonicOnNhd_pointSourcePotential_compl_range hdim S w,
    hmax_ex, hmin_ex, hmax_only, hmin_only⟩

end BoundaryExtrema

end InnerProductSpace
