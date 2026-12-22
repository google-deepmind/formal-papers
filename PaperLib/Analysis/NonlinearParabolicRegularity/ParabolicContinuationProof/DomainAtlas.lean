module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryCharts
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Boundary-Chart Lattice Atlas on Smooth Bounded Domains

Constructs the dimension-independent (`0 < n`) geometric localization infrastructure on any
smooth bounded domain `Q ⊂ ℝⁿ`:

* `SmoothBoundaryChartCover`: finite boundary-chart cover `(x_k, ρ_k, C_k, Φ_k, σ_k, ψ_k)` of
  `frontier Q` with `C^∞` compactly supported forward/inverse charts and uniform Jacobian bounds.
* `ScaleLatticePartition`: scale-`r` lattice partition of unity `∑_{j ∈ J_int ∪ J_bdry} η_j = 1`
  on `closure Q`, interior/boundary ball decomposition, smooth envelopes `scaleEnvCutoff`, and
  `r`-independent overlap bound `N_ov`.
* `exists_smoothDomain_atlas_unitBall_fin1`: witness under standard Lean axioms in dimension `n =
  1`.

## Main declarations

* `TauCeti.PDE.SmoothBoundaryChartCover`: finite boundary-chart cover of `frontier Q` with
  compactly supported `C^∞` forward/inverse charts and uniform Jacobian bounds.
* `TauCeti.PDE.exists_smoothBoundaryChartCover`: existence of `SmoothBoundaryChartCover` for
  any smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`).
* `TauCeti.PDE.ScaleLatticePartition`, `TauCeti.PDE.exists_scaleLatticePartition`: scale-`r`
  lattice partition of unity splitting into interior and boundary balls.
* `TauCeti.PDE.scaleEnvCutoff`, `TauCeti.PDE.exists_scaleEnvCutoff_deriv_bounds`,
  `TauCeti.PDE.exists_latticeBall_overlap_bound`,
  `TauCeti.PDE.exists_smoothDomain_atlas_unitBall_fin1`: smooth envelope cutoffs, uniform overlap
  bounds, and 1D unit-ball witness.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology Finset
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff

variable {n : ℕ}

section DomainLatticeAtlas

/-- Finite boundary-chart cover of `frontier Q` for a smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`),
carrying global `C^∞` compactly supported forward charts `Φ_k`, inverse maps `σ_k`, half-space
cutoffs `ψ_k`, and uniform derivative/ellipticity-distortion constants. -/
structure SmoothBoundaryChartCover {n : ℕ} (hn : 0 < n)
    (Q : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Index type for the finite boundary cover (possibly empty when `frontier Q = ∅`). -/
  idx : Finset (EuclideanSpace ℝ (Fin n))
  /-- Local boundary-flattening chart centered at each `k ∈ idx`. -/
  chart : ∀ k : EuclideanSpace ℝ (Fin n), k ∈ idx → BoundaryChart hn Q univ k
  /-- Small ball radius `ρ_k > 0` at `k ∈ idx`. -/
  rad : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Positivity `0 < rad k` for every `k ∈ idx`. -/
  rad_pos : ∀ k ∈ idx, 0 < rad k
  /-- Coverage `frontier Q ⊆ ⋃ k ∈ idx, ball k (rad k)`. -/
  cover_frontier : frontier Q ⊆ ⋃ k ∈ idx, ball k (rad k)
  /-- Enlarged ball `ball k (4 * rad k)` stays inside `(chart k hk).e.source`. -/
  ball4_sub_source : ∀ k (hk : k ∈ idx), ball k (4 * rad k) ⊆ (chart k hk).e.source
  /-- Enlarged ball `ball k (4 * rad k)` maps into `ball 0 ((chart k hk).R / 2)`. -/
  ball4_maps_halfR : ∀ k (hk : k ∈ idx),
    MapsTo (chart k hk).e (ball k (4 * rad k)) (ball 0 ((chart k hk).R / 2))
  /-- Uniform lower radius `rMax > 0` (`= 1` if `idx = ∅`) ensuring `4 * rMax * √n ≤ rad k`. -/
  rMax : ℝ
  /-- Strict positivity `0 < rMax`. -/
  r_max_pos : 0 < rMax
  /-- Compatibility bound `4 * rMax * √n ≤ rad k` for every `k ∈ idx`. -/
  four_sqrt_rmax_le_rad : ∀ k ∈ idx, 4 * rMax * Real.sqrt n ≤ rad k
  /-- Uniform forward-Jacobian distortion bound `1 ≤ bndJ` on `closedBall 0 (C_k.R)`. -/
  bndJ : ℝ
  /-- Uniform inverse-Jacobian distortion bound `1 ≤ bndK` on `closedBall 0 (C_k.R)`. -/
  bndK : ℝ
  /-- Lower bound `1 ≤ bndJ`. -/
  one_le_M_J : 1 ≤ bndJ
  /-- Lower bound `1 ≤ bndK`. -/
  one_le_M_K : 1 ≤ bndK
  /-- Hilbert–Schmidt bound on forward chart Jacobians over `closedBall 0 (chart k hk).R`. -/
  chartJ_norm_le : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
    (chart k hk).R, ‖∑ i : Fin n, ∑ p : Fin n, (chartJ (chart k hk) y p i) ^ 2‖ ≤ bndJ ^ 2
  /-- Hilbert–Schmidt bound on inverse chart Jacobians over `closedBall 0 (chart k hk).R`. -/
  chartK_norm_le : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
    (chart k hk).R,
    ‖∑ m : Fin n, ∑ i : Fin n,
      ((fderiv ℝ (chart k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ bndK ^ 2

private def SmoothBoundaryChartCover.fwdMapBump {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : ContDiffBump k :=
  ⟨2 * cov.rad k, 3 * cov.rad k,
    by linarith [cov.rad_pos k hk], by linarith [cov.rad_pos k hk]⟩

/-- Truncated forward chart `Φ_k`, `C^∞` and compactly supported, agreeing with `C_k.e` on
`closedBall k (2 * ρ_k)`. -/
def SmoothBoundaryChartCover.fwdMap {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ cov.fwdMapBump k hk x • (cov.chart k hk).e x

/-- Global `C^∞` regularity of `cov.fwdMap k hk`. -/
lemma SmoothBoundaryChartCover.contDiff_fwdMap {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.fwdMap k hk) :=
  (cov.fwdMapBump k hk).contDiff.smul (cov.chart k hk).toFun_cd

/-- Compact support of `cov.fwdMap k hk`. -/
lemma SmoothBoundaryChartCover.hasCompactSupport_fwdMap {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.fwdMap k hk) :=
  (cov.fwdMapBump k hk).hasCompactSupport.smul_right

/-- Agreement of `cov.fwdMap k hk` with `(cov.chart k hk).e` on `closedBall k (2 * cov.rad k)`. -/
lemma SmoothBoundaryChartCover.fwdMap_eq {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall k (2 * cov.rad k)) :
    cov.fwdMap k hk x = (cov.chart k hk).e x := by
  dsimp only [SmoothBoundaryChartCover.fwdMap]
  rw [(cov.fwdMapBump k hk).one_of_mem_closedBall hx, one_smul]

/-- Smooth compactly supported inverse chart `σ_k` obtained by radial bump cutoff of `C_k.e.symm`
from `closedBall 0 C_k.R` to `closedBall 0 ((3 / 2) * C_k.R)`. -/
def SmoothBoundaryChartCover.invMap {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  bumpExtend (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R) (cov.chart k hk).hR
    (by linarith [(cov.chart k hk).hR]) (cov.chart k hk).e.symm

/-- Global `C^∞` regularity of `cov.invMap k hk`. -/
lemma SmoothBoundaryChartCover.contDiff_invMap {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.invMap k hk) :=
  contDiff_bumpExtend (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R) (cov.chart k hk).hR
    (by linarith [(cov.chart k hk).hR]) fun y hy ↦
    (cov.chart k hk).symm_cd y (closedBall_subset_ball (by linarith [(cov.chart k hk).hR]) hy)

/-- Compact support of `cov.invMap k hk`. -/
lemma SmoothBoundaryChartCover.hasCompactSupport_invMap {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.invMap k hk) :=
  hasCompactSupport_bumpExtend (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R)
    (cov.chart k hk).hR (by linarith [(cov.chart k hk).hR]) (cov.chart k hk).e.symm

/-- Agreement of `cov.invMap k hk` with `(cov.chart k hk).e.symm` on `closedBall 0 C_k.R`. -/
lemma SmoothBoundaryChartCover.invMap_eq {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R) :
    cov.invMap k hk y = (cov.chart k hk).e.symm y :=
  bumpExtend_eq_of_mem_closedBall (cov.chart k hk).R ((3 / 2) * (cov.chart k hk).R)
    (cov.chart k hk).hR (by linarith [(cov.chart k hk).hR]) _ hy

private def SmoothBoundaryChartCover.hsCutoffBump {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨(cov.chart k hk).R / 2, (3 / 4 : ℝ) * (cov.chart k hk).R,
    by linarith [(cov.chart k hk).hR], by linarith [(cov.chart k hk).hR]⟩

/-- Half-space smooth cutoff `ψ_k` equal to `1` on `closedBall 0 (C_k.R / 2)` and supported in
`ball 0 (3 * C_k.R / 4)`. -/
def SmoothBoundaryChartCover.hsCutoff {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n))
    (hk : k ∈ cov.idx) : EuclideanSpace ℝ (Fin n) → ℝ :=
  cov.hsCutoffBump k hk

/-- Half-space cutoff `cov.hsCutoff k hk` equals `1` on `closedBall 0 (C_k.R / 2)`. -/
lemma SmoothBoundaryChartCover.hsCutoff_eq_one {hn : 0 < n} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((cov.chart k hk).R / 2)) :
    cov.hsCutoff k hk y = 1 :=
  (cov.hsCutoffBump k hk).one_of_mem_closedBall hy

/-- Support of `cov.hsCutoff k hk` is contained in `closedBall 0 (C_k.R)`. -/
lemma SmoothBoundaryChartCover.mem_closedBall_of_hsCutoff_ne_zero {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (cov : SmoothBoundaryChartCover hn Q) (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx)
    {y : EuclideanSpace ℝ (Fin n)} (hy : cov.hsCutoff k hk y ≠ 0) :
    y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R := by
  have hlt : dist y 0 < (3 / 4 : ℝ) * (cov.chart k hk).R := by
    by_contra hle
    exact hy ((cov.hsCutoffBump k hk).zero_of_le_dist (not_lt.mp hle))
  exact mem_closedBall.mpr (by linarith [(cov.chart k hk).hR])

/-- Global `C^∞` regularity of `cov.hsCutoff k hk`. -/
lemma SmoothBoundaryChartCover.contDiff_hsCutoff {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    ContDiff ℝ ∞ (cov.hsCutoff k hk) :=
  (cov.hsCutoffBump k hk).contDiff

/-- Nonnegativity of `cov.hsCutoff k hk`. -/
lemma SmoothBoundaryChartCover.hsCutoff_nonneg {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cov.hsCutoff k hk y :=
  (cov.hsCutoffBump k hk).nonneg

/-- Unit upper bound `cov.hsCutoff k hk y ≤ 1`. -/
lemma SmoothBoundaryChartCover.hsCutoff_le_one {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) (y : EuclideanSpace ℝ (Fin n)) :
    cov.hsCutoff k hk y ≤ 1 :=
  (cov.hsCutoffBump k hk).le_one

/-- Compact support of `cov.hsCutoff k hk`. -/
lemma SmoothBoundaryChartCover.hasCompactSupport_hsCutoff {hn : 0 < n}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (k : EuclideanSpace ℝ (Fin n)) (hk : k ∈ cov.idx) :
    HasCompactSupport (cov.hsCutoff k hk) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (cov.chart k hk).R) fun _ hy ↦
    cov.mem_closedBall_of_hsCutoff_ne_zero k hk hy

/-- Existence of a `SmoothBoundaryChartCover` for any smooth bounded domain `Q ⊂ ℝⁿ` (`0 < n`). -/
theorem exists_smoothBoundaryChartCover (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q) :
    Nonempty (SmoothBoundaryChartCover hn Q) := by
  classical
  have hfr_comp : IsCompact (frontier Q) :=
    hQ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x₀ ∈ frontier Q, ∃ (C : BoundaryChart hn Q univ x₀) (ρ : ℝ), 0 < ρ ∧
      ball x₀ (4 * ρ) ⊆ C.e.source ∧
      MapsTo C.e (ball x₀ (4 * ρ)) (ball 0 (C.R / 2)) := by
    intro x₀ hx₀
    obtain ⟨C⟩ :=
      exists_boundaryChart hn hQ isOpen_univ (⟨mem_univ x₀, hx₀⟩ : x₀ ∈ univ ∩ frontier Q)
    have hcont : ContinuousAt C.e x₀ := C.toFun_cd.continuous.continuousAt
    have hnhds1 : C.e.source ∈ 𝓝 x₀ := C.e.open_source.mem_nhds C.x₀_mem
    have hnhds2 : C.e ⁻¹' ball 0 (C.R / 2) ∈ 𝓝 x₀ := by
      refine hcont.preimage_mem_nhds ?_
      rw [C.toFun_x₀]
      exact isOpen_ball.mem_nhds (mem_ball_self (half_pos C.hR))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨C, δ / 4, by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (hδsub (mem_ball.mpr (by linarith [mem_ball.mp hx]))).1
    · exact (hδsub (mem_ball.mpr (by linarith [mem_ball.mp hx]))).2
  choose ch rad hrad_pos hsrc hmaps using hloc
  obtain ⟨idx, hidx_sub, hcov⟩ := hfr_comp.elim_nhds_subcover
    (fun x₀ ↦ ball x₀ (if h : x₀ ∈ frontier Q then rad x₀ h else 1))
    fun x₀ hx₀ ↦ by
      simp only [hx₀, ↓reduceDIte]; exact isOpen_ball.mem_nhds (mem_ball_self (hrad_pos x₀ hx₀))
  let ch' : ∀ k : EuclideanSpace ℝ (Fin n), k ∈ idx → BoundaryChart hn Q univ k :=
    fun k hk ↦ ch k (hidx_sub k hk)
  let rad' : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ if h : k ∈ idx then rad k (hidx_sub k h) else 1
  have hrad'_pos : ∀ k ∈ idx, 0 < rad' k := fun k hk ↦ by
    simp only [rad', hk, ↓reduceDIte]; exact hrad_pos k (hidx_sub k hk)
  have hcov' : frontier Q ⊆ ⋃ k ∈ idx, ball k (rad' k) := fun x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨k, hk, by simpa only [rad', hk, ↓reduceDIte, hidx_sub k hk] using hxk⟩
  let r_min : ℝ := if hne : idx.Nonempty then idx.inf' hne rad' else 1
  have hr_min_pos : 0 < r_min := by
    dsimp only [r_min]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact hrad'_pos
    · exact one_pos
  have hr_min_le : ∀ k ∈ idx, r_min ≤ rad' k := fun k hk ↦ by
    have hne : idx.Nonempty := ⟨k, hk⟩
    dsimp only [r_min]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ hk
  let r_max : ℝ := r_min / (4 * (Real.sqrt n + 1))
  have hr_max_pos : 0 < r_max := by positivity
  have h4s_le : ∀ k ∈ idx, 4 * r_max * Real.sqrt n ≤ rad' k := fun k hk ↦ by
    have hsqrt : Real.sqrt n ≤ Real.sqrt n + 1 := le_add_of_nonneg_right zero_le_one
    have h1 : 4 * r_max * Real.sqrt n ≤ r_min := by
      dsimp only [r_max]
      calc 4 * (r_min / (4 * (Real.sqrt n + 1))) * Real.sqrt n
          = r_min * (Real.sqrt n / (Real.sqrt n + 1)) := by field_simp
        _ ≤ r_min * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr hsqrt) hr_min_pos.le
        _ = r_min := mul_one r_min
    exact h1.trans (hr_min_le k hk)
  have hJ_bd : ∀ k (hk : k ∈ idx), ∃ B : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (ch' k hk).R, ‖∑ i : Fin n, ∑ p : Fin n, (chartJ (ch' k hk) y p i) ^ 2‖ ≤ B :=
    fun k hk ↦ (isCompact_closedBall 0 (ch' k hk).R).exists_bound_of_continuousOn <| by
      have h1 : ∀ i p, ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
          (chartJ (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) := fun i p ↦
        ((contDiff_chartJ (ch' k hk) p i).continuous.pow 2).continuousOn
      have h2 : ∀ i, ContinuousOn (∑ p : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
          (chartJ (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) := fun i ↦
        Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
          (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun p _ ↦ h1 i p
      have h3 : ContinuousOn (∑ i : Fin n, ∑ p : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
          (chartJ (ch' k hk) y p i) ^ 2) (closedBall 0 (ch' k hk).R) :=
        Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
          (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦ h2 i
      exact h3.congr (fun _ _ ↦ by simp only [Finset.sum_apply])
  have hK_bd : ∀ k (hk : k ∈ idx), ∃ B : ℝ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (ch' k hk).R, ‖∑ m : Fin n, ∑ i : Fin n,
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ B := fun k hk ↦ by
    refine (isCompact_closedBall 0 (ch' k hk).R).exists_bound_of_continuousOn ?_
    have h1 : ∀ m i : Fin n, ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) := fun m i ↦ by
      refine ContinuousOn.pow ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn ?_) 2
      have hcont : ContinuousOn (fderiv ℝ (ch' k hk).e.symm)
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R) := fun y hy ↦
        (((ch' k hk).symm_cd y ((ch' k hk).closedBall_sub_ball le_rfl hy)).fderiv_right
          (m := ∞) (by simp)).continuousAt.continuousWithinAt
      exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single m 1)).continuous.comp_continuousOn hcont
    have h2 : ∀ m : Fin n, ContinuousOn (∑ i : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) := fun m ↦
      Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦ h1 m i
    have h3 : ContinuousOn (∑ m : Fin n, ∑ i : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2)
        (closedBall 0 (ch' k hk).R) :=
      Finset.sum_induction _ (fun f ↦ ContinuousOn f (closedBall 0 (ch' k hk).R))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun m _ ↦ h2 m
    exact h3.congr (fun _ _ ↦ by simp only [Finset.sum_apply])
  choose BJ hBJ using hJ_bd
  choose BK hBK using hK_bd
  let S_J : ℝ := if hne : idx.Nonempty then
    idx.sup' hne fun k ↦ if hk : k ∈ idx then max 0 (BJ k hk) else 0 else 0
  let S_K : ℝ := if hne : idx.Nonempty then
    idx.sup' hne fun k ↦ if hk : k ∈ idx then max 0 (BK k hk) else 0 else 0
  let M_J : ℝ := max 1 (Real.sqrt (max 0 S_J))
  let M_K : ℝ := max 1 (Real.sqrt (max 0 S_K))
  have hMJ_bd : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R,
      ‖∑ i : Fin n, ∑ p : Fin n, (chartJ (ch' k hk) y p i) ^ 2‖ ≤ M_J ^ 2 := fun k hk y hy ↦ by
    have hne : idx.Nonempty := ⟨k, hk⟩
    have h1 := (hBJ k hk y hy).trans (le_max_right 0 (BJ k hk))
    have h2 : max 0 (BJ k hk) ≤ max 0 S_J := by
      have hle : max 0 (BJ k hk) ≤ S_J := by
        dsimp only [S_J]; simp only [hne, ↓reduceDIte]
        have hle' := Finset.le_sup' (fun k' ↦ if hk' : k' ∈ idx then max 0 (BJ k' hk') else 0) hk
        simpa only [hk, ↓reduceDIte] using hle'
      exact hle.trans (le_max_right 0 S_J)
    have hsq : (Real.sqrt (max 0 S_J)) ^ 2 ≤ M_J ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (max 0 S_J))) 2
    rw [Real.sq_sqrt (le_max_left 0 S_J)] at hsq
    exact (h1.trans h2).trans hsq
  have hMK_bd : ∀ k (hk : k ∈ idx), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (ch' k hk).R,
      ‖∑ m : Fin n, ∑ i : Fin n,
        ((fderiv ℝ (ch' k hk).e.symm y (EuclideanSpace.single m 1)) i) ^ 2‖ ≤ M_K ^ 2 :=
    fun k hk y hy ↦ by
      have hne : idx.Nonempty := ⟨k, hk⟩
      have h1 := (hBK k hk y hy).trans (le_max_right 0 (BK k hk))
      have h2 : max 0 (BK k hk) ≤ max 0 S_K := by
        have hle : max 0 (BK k hk) ≤ S_K := by
          dsimp only [S_K]; simp only [hne, ↓reduceDIte]
          have hle' :=
            Finset.le_sup' (fun k' ↦ if hk' : k' ∈ idx then max 0 (BK k' hk') else 0) hk
          simpa only [hk, ↓reduceDIte] using hle'
        exact hle.trans (le_max_right 0 S_K)
      have hsq : (Real.sqrt (max 0 S_K)) ^ 2 ≤ M_K ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (max 0 S_K))) 2
      rw [Real.sq_sqrt (le_max_left 0 S_K)] at hsq
      exact (h1.trans h2).trans hsq
  refine ⟨⟨idx, ch', rad', hrad'_pos, hcov',
    fun k hk ↦ by simpa [ch', rad', hk] using hsrc k (hidx_sub k hk),
    fun k hk ↦ by simpa [ch', rad', hk] using hmaps k (hidx_sub k hk),
    r_max, hr_max_pos, h4s_le, M_J, M_K, le_max_left _ _, le_max_left _ _, hMJ_bd, hMK_bd⟩⟩

/-- Scaled lattice center `c_j = r • latticePoint j`. -/
@[expose] def domainLatticeCenter (r : ℝ) (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  r • latticePoint j

/-- Coordinate evaluation of `domainLatticeCenter r j`. -/
@[simp] lemma domainLatticeCenter_apply (r : ℝ) (j : Fin n → ℤ) (i : Fin n) :
    domainLatticeCenter r j i = r * (j i : ℝ) := by
  simp [domainLatticeCenter]

/-- Scaled lattice partition-of-unity bump `η_{r,j}(x) = latticeBump n (r⁻¹ • x - latticePoint j)`.
-/
@[expose] def domainLatticeBump (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  latticeBump n (r⁻¹ • x - latticePoint j)

/-- Definitional unfolding of `domainLatticeBump r j x`. -/
@[simp] lemma domainLatticeBump_def (r : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    domainLatticeBump r j x = latticeBump n (r⁻¹ • x - latticePoint j) := rfl

/-- Support radius bound `‖x - domainLatticeCenter r j‖ ≤ r * √n` for `domainLatticeBump`. -/
lemma norm_sub_domainLatticeCenter_le {r : ℝ} (hr : 0 < r) {j : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : domainLatticeBump r j x ≠ 0) :
    ‖x - domainLatticeCenter r j‖ ≤ r * Real.sqrt n := by
  have hmem := mem_closedBall_of_latticeBump_sub_ne_zero hx
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hrew : x - domainLatticeCenter r j = r • (r⁻¹ • x - latticePoint j) := by
    rw [domainLatticeCenter, smul_sub, smul_inv_smul₀ hr.ne']
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hmem hr.le

/-- Coordinate lattice box of half-width `K` around `⌊r⁻¹ • x⌋`. -/
@[expose] def domainLatticeCube (n : ℕ) (r : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (⌊r⁻¹ * x i⌋ - (K : ℤ)) (⌊r⁻¹ * x i⌋ + (K : ℤ))

/-- Cardinality `(2 * K + 1) ^ n` of `domainLatticeCube n r K x`. -/
lemma card_domainLatticeCube (n : ℕ) (r : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (domainLatticeCube n r K x).card = (2 * K + 1) ^ n := by
  simp only [domainLatticeCube, Fintype.card_piFinset]
  have hc : ∀ i : Fin n,
      (Finset.Icc (⌊r⁻¹ * x i⌋ - (K : ℤ)) (⌊r⁻¹ * x i⌋ + (K : ℤ))).card = 2 * K + 1 := fun i ↦ by
    rw [Int.card_Icc, show ⌊r⁻¹ * x i⌋ + (K : ℤ) + 1 - (⌊r⁻¹ * x i⌋ - (K : ℤ)) =
      ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  simp [hc]

/-- Membership of `j` in `domainLatticeCube n r K x` whenever `‖x - domainLatticeCenter r j‖ ≤ R`
and `R / r + 1 ≤ K`. -/
lemma mem_domainLatticeCube_of_norm_sub_le {r R : ℝ} {K : ℕ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin n → ℤ}
    (hxj : ‖x - domainLatticeCenter r j‖ ≤ R) (hK : R / r + 1 ≤ K) :
    j ∈ domainLatticeCube n r K x := by
  rw [domainLatticeCube, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hcoord : |x i - r * (j i : ℝ)| ≤ R := by
    simpa [domainLatticeCenter, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - domainLatticeCenter r j) i).trans hxj
  have hdiv : |r⁻¹ * x i - (j i : ℝ)| ≤ R / r := by
    rw [show r⁻¹ * x i - (j i : ℝ) = r⁻¹ * (x i - r * (j i : ℝ)) by field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hr.le)
  rw [abs_le] at hdiv
  have hfl := Int.floor_le (r⁻¹ * x i)
  have hlt := Int.lt_floor_add_one (r⁻¹ * x i)
  constructor <;> [exact_mod_cast (by push_cast; linarith :
    ((⌊r⁻¹ * x i⌋ - (K : ℤ) : ℤ) : ℝ) ≤ (j i : ℝ));
    exact_mod_cast (by push_cast; linarith :
    (j i : ℝ) ≤ ((⌊r⁻¹ * x i⌋ + (K : ℤ) : ℤ) : ℝ))]

/-- Finite active lattice index set at scale `r > 0` covering compact `closure Q`, together with
the interior/boundary split and envelope cutoffs `ζ_j`. -/
structure ScaleLatticePartition {n : ℕ} (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (cov : SmoothBoundaryChartCover hn Q)
    (r : ℝ) (hr : 0 < r) (hrr : r ≤ cov.rMax) where
  /-- Interior lattice indices whose enlarged ball `closedBall c_j (2 r √n)` stays in `Q`. -/
  intIdx : Finset (Fin n → ℤ)
  /-- Boundary lattice indices whose enlarged ball `closedBall c_j (2 r √n)` sits inside a cover
  ball `ball k (2 ρ_k)`. -/
  bdryIdx : Finset (Fin n → ℤ)
  /-- Disjointness of interior and boundary index sets `intIdx` and `bdryIdx`. -/
  disjoint_J : Disjoint intIdx bdryIdx
  /-- Witness point `witPt j ∈ closedBall c_j (r √n) ∩ closure Q` for `j ∈ intIdx ∪ bdryIdx`. -/
  witPt : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)
  /-- Every witness point `witPt j` (`j ∈ intIdx ∪ bdryIdx`) lies in `closure Q`. -/
  p_pt_mem_cl : ∀ j ∈ intIdx ∪ bdryIdx, witPt j ∈ closure Q
  /-- Every witness point `witPt j` satisfies `‖witPt j - domainLatticeCenter r j‖ ≤ r * √n`. -/
  p_pt_dist : ∀ j ∈ intIdx ∪ bdryIdx, ‖witPt j - domainLatticeCenter r j‖ ≤ r * Real.sqrt n
  /-- Partition of unity `∑_{j ∈ intIdx ∪ bdryIdx} domainLatticeBump r j x = 1` on `closure Q`. -/
  sum_eta_eq_one : ∀ x ∈ closure Q, ∑ j ∈ intIdx ∪ bdryIdx, domainLatticeBump r j x = 1
  /-- Interior ball containment. -/
  int_ball_sub_Q : ∀ j ∈ intIdx, closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ Q
  /-- Boundary chart assignment `chartK j ∈ cov.idx`. -/
  chartK : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)
  /-- Every boundary index `j ∈ bdryIdx` selects a center `chartK j ∈ cov.idx`. -/
  k_sel_mem : ∀ j ∈ bdryIdx, chartK j ∈ cov.idx
  /-- Every boundary enlarged ball `closedBall c_j (2 r √n)` sits in `ball (chartK j) (2 ρ_k)`. -/
  bdry_ball_sub : ∀ j ∈ bdryIdx,
    closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆
      ball (chartK j) (2 * cov.rad (chartK j))

private def scaleEnvBump (n : ℕ) (hn : 0 < n) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨Real.sqrt n, 2 * Real.sqrt n,
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn),
    by linarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)]⟩

/-- Smooth scale-`r` envelope cutoff `ζ_j(x) = χ₀(r⁻¹ • (x - c_j))` equal to `1` on
`closedBall c_j (r √n)` and vanishing outside `ball c_j (2 r √n)`. -/
def scaleEnvCutoff {n : ℕ} (hn : 0 < n) (r : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  scaleEnvBump n hn (r⁻¹ • (x - domainLatticeCenter r j))

/-- `scaleEnvCutoff hn r j` equals `1` on `closedBall (domainLatticeCenter r j) (r * √n)`. -/
lemma scaleEnvCutoff_eq_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - domainLatticeCenter r j‖ ≤ r * Real.sqrt n) :
    scaleEnvCutoff hn r j x = 1 := by
  refine (scaleEnvBump n hn).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  change r⁻¹ * ‖x - domainLatticeCenter r j‖ ≤ Real.sqrt n
  exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)

/-- `scaleEnvCutoff hn r j` vanishes whenever `2 * r * √n ≤ ‖x - domainLatticeCenter r j‖`. -/
lemma scaleEnvCutoff_eq_zero_of_out {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (j : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 2 * r * Real.sqrt n ≤ ‖x - domainLatticeCenter r j‖) :
    scaleEnvCutoff hn r j x = 0 := by
  refine (scaleEnvBump n hn).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  change 2 * Real.sqrt n ≤ r⁻¹ * ‖x - domainLatticeCenter r j‖
  calc 2 * Real.sqrt n = r⁻¹ * (2 * r * Real.sqrt n) := by field_simp
    _ ≤ r⁻¹ * ‖x - domainLatticeCenter r j‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)

/-- Nonnegativity `0 ≤ scaleEnvCutoff hn r j x`. -/
lemma scaleEnvCutoff_nonneg {n : ℕ} (hn : 0 < n) (r : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ scaleEnvCutoff hn r j x := (scaleEnvBump n hn).nonneg' _

/-- Unit upper bound `scaleEnvCutoff hn r j x ≤ 1`. -/
lemma scaleEnvCutoff_le_one {n : ℕ} (hn : 0 < n) (r : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : scaleEnvCutoff hn r j x ≤ 1 := (scaleEnvBump n hn).le_one

/-- Global `C^∞` regularity of `scaleEnvCutoff hn r j`. -/
lemma contDiff_scaleEnvCutoff {n : ℕ} (hn : 0 < n) (r : ℝ) (j : Fin n → ℤ) :
    ContDiff ℝ ∞ (scaleEnvCutoff hn r j) :=
  (scaleEnvBump n hn).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

/-- Uniform `r`-scaling derivative bounds for `scaleEnvCutoff hn r j`. -/
lemma exists_scaleEnvCutoff_deriv_bounds (hn : 0 < n) :
    ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ ∀ {r : ℝ}, 0 < r → ∀ j : Fin n → ℤ,
      (∀ x, ‖fderiv ℝ (scaleEnvCutoff hn r j) x‖ ≤ C_ζ * r⁻¹) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (scaleEnvCutoff hn r j)) x‖ ≤ C_ζ * r⁻¹ ^ 2) ∧
      (∀ a b, ‖fderiv ℝ (fderiv ℝ (scaleEnvCutoff hn r j)) a -
          fderiv ℝ (fderiv ℝ (scaleEnvCutoff hn r j)) b‖ ≤ C_ζ * r⁻¹ ^ 3 * ‖a - b‖) := by
  let χ := scaleEnvBump n hn
  have hcs : HasCompactSupport χ := χ.hasCompactSupport
  have hcd : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨B₁, hB₁⟩ :=
    (hcd.fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
      (hcs.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := ((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).continuous.bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := (((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
    (by simp)).fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
      (((hcs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  let C_ζ : ℝ := max 1 (max B₁ (max B₂ B₃))
  refine ⟨C_ζ, le_max_left _ _, fun {r} hr j ↦ ?_⟩
  have hfd1 : ∀ z, fderiv ℝ (scaleEnvCutoff hn r j) z =
      r⁻¹ • fderiv ℝ χ (r⁻¹ • (z - domainLatticeCenter r j)) := fun z ↦ by
    have hcomp : HasFDerivAt (scaleEnvCutoff hn r j)
        ((fderiv ℝ χ (r⁻¹ • (z - domainLatticeCenter r j))).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ _)) z :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp z
        (((hasFDerivAt_id z).sub_const (domainLatticeCenter r j)).const_smul r⁻¹)
    rw [hcomp.fderiv]; ext v; simp
  have hfd2 : ∀ z, fderiv ℝ (fderiv ℝ (scaleEnvCutoff hn r j)) z =
      (r⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (z - domainLatticeCenter r j)) := fun z ↦ by
    have heq : fderiv ℝ (scaleEnvCutoff hn r j) =
        fun y ↦ r⁻¹ • fderiv ℝ χ (r⁻¹ • (y - domainLatticeCenter r j)) := funext hfd1
    rw [heq]
    have hc : HasFDerivAt (fun y ↦ r⁻¹ • fderiv ℝ χ (r⁻¹ • (y - domainLatticeCenter r j)))
        (r⁻¹ • fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (z - domainLatticeCenter r j)) ∘SL
          (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
      (((hcd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
        (r⁻¹ • (z - domainLatticeCenter r j))).hasFDerivAt.comp z
        (((hasFDerivAt_id z).sub_const (domainLatticeCenter r j)).const_smul r⁻¹)).const_smul r⁻¹
    rw [hc.fderiv]; ext u v; simp [sq, mul_assoc]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun a b ↦ ?_⟩
  · rw [hfd1 x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hB₁ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (inv_pos.mpr hr).le
  · rw [hfd2 x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r⁻¹), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hB₂ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (sq_nonneg _)
  · rw [hfd2 a, hfd2 b, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r⁻¹)]
    have hmv : ‖fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (a - domainLatticeCenter r j)) -
        fderiv ℝ (fderiv ℝ χ) (r⁻¹ • (b - domainLatticeCenter r j))‖ ≤
        C_ζ * ‖r⁻¹ • (a - domainLatticeCenter r j) - r⁻¹ • (b - domainLatticeCenter r j)‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
          (by simp)).differentiable (by simp) z)
        (fun z _ ↦ (hB₃ z).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))) (mem_univ _) (mem_univ _)
    rw [show r⁻¹ • (a - domainLatticeCenter r j) - r⁻¹ • (b - domainLatticeCenter r j) =
        r⁻¹ • (a - b) by rw [← smul_sub, sub_sub_sub_cancel_right],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hmv
    calc r⁻¹ ^ 2 * _ ≤ r⁻¹ ^ 2 * (C_ζ * (r⁻¹ * ‖a - b‖)) :=
          mul_le_mul_of_nonneg_left hmv (sq_nonneg _)
      _ = C_ζ * r⁻¹ ^ 3 * ‖a - b‖ := by ring

/-- Uniform `r`-independent coordinate-box overlap bound for `closedBall c_j (2 r √n)`. -/
lemma exists_latticeBall_overlap_bound (n : ℕ) :
    ∃ N_ov : ℕ, 0 < N_ov ∧ ∀ {r : ℝ}, 0 < r → ∀ (J : Finset (Fin n → ℤ))
      (x y : EuclideanSpace ℝ (Fin n)), ‖x - y‖ ≤ r →
      ∃ F : Finset (Fin n → ℤ), F ⊆ J ∧ F.card ≤ N_ov ∧
        ∀ j ∈ J, (x ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ∨
          y ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)) → j ∈ F := by
  let K : ℕ := Nat.ceil (2 * Real.sqrt n + 2)
  let N_ov : ℕ := (2 * K + 1) ^ n
  refine ⟨N_ov, pow_pos (by omega) n, fun {r} hr J x y hxy ↦ ?_⟩
  let box := domainLatticeCube n r K x
  refine ⟨J ∩ box, Finset.inter_subset_left, ?_, fun j hj hmem ↦ Finset.mem_inter.mpr ⟨hj, ?_⟩⟩
  · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_domainLatticeCube n r K x)
  · have hdist : ‖x - domainLatticeCenter r j‖ ≤ r + 2 * r * Real.sqrt n := by
      rcases hmem with hx | hy
      · rw [mem_closedBall, dist_eq_norm] at hx; linarith [hr]
      · rw [mem_closedBall, dist_eq_norm] at hy
        calc ‖x - domainLatticeCenter r j‖
            ≤ ‖x - y‖ + ‖y - domainLatticeCenter r j‖ := by
              simpa [sub_eq_add_neg, add_assoc] using
                norm_add_le (x - y) (y - domainLatticeCenter r j)
          _ ≤ r + 2 * r * Real.sqrt n := add_le_add hxy hy
    have hK : (r + 2 * r * Real.sqrt n) / r + 1 ≤ (K : ℝ) := by
      rw [show (r + 2 * r * Real.sqrt n) / r + 1 = 2 * Real.sqrt n + 2 by field_simp; ring]
      exact Nat.le_ceil _
    exact mem_domainLatticeCube_of_norm_sub_le hr hdist hK

/-- Existence of a `ScaleLatticePartition` at any scale `0 < r ≤ cov.rMax`. -/
theorem exists_scaleLatticePartition {n : ℕ} (hn : 0 < n)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    (cov : SmoothBoundaryChartCover hn Q) (r : ℝ) (hr : 0 < r) (hrr : r ≤ cov.rMax) :
    Nonempty (ScaleLatticePartition hn cov r hr hrr) := by
  classical
  obtain ⟨R_Q, hRQ⟩ := hQ.isCompact_closure.isBounded.subset_closedBall 0
  let K : ℕ := Nat.ceil ((max R_Q 0 + r * Real.sqrt n) / r + 1)
  let J_all := (domainLatticeCube n r K 0).filter fun j ↦
    (closedBall (domainLatticeCenter r j) (r * Real.sqrt n) ∩ closure Q).Nonempty
  have hmem_Jall : ∀ j : Fin n → ℤ, ∀ x ∈ closure Q, domainLatticeBump r j x ≠ 0 → j ∈ J_all := by
    intro j x hx hne
    have hx_dist : ‖x - domainLatticeCenter r j‖ ≤ r * Real.sqrt n :=
      norm_sub_domainLatticeCenter_le hr hne
    have hx_RQ : ‖x‖ ≤ max R_Q 0 :=
      (by simpa [mem_closedBall_zero_iff] using hRQ hx : ‖x‖ ≤ R_Q).trans (le_max_left _ _)
    refine Finset.mem_filter.mpr
      ⟨?_, ⟨x, mem_closedBall.mpr (by simpa [dist_eq_norm] using hx_dist), hx⟩⟩
    have hc_le : ‖(0 : EuclideanSpace ℝ (Fin n)) - domainLatticeCenter r j‖ ≤
        max R_Q 0 + r * Real.sqrt n := by
      calc ‖(0 : EuclideanSpace ℝ (Fin n)) - domainLatticeCenter r j‖
          = ‖domainLatticeCenter r j‖ := by rw [zero_sub, norm_neg]
        _ = ‖x - (x - domainLatticeCenter r j)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - domainLatticeCenter r j‖ := norm_sub_le _ _
        _ ≤ max R_Q 0 + r * Real.sqrt n := add_le_add hx_RQ hx_dist
    exact mem_domainLatticeCube_of_norm_sub_le hr hc_le (Nat.le_ceil _)
  have hsum_one : ∀ x ∈ closure Q, ∑ j ∈ J_all, domainLatticeBump r j x = 1 := fun x hx ↦
    (hasSum_sum_of_ne_finset_zero (s := J_all) (f := fun j ↦ domainLatticeBump r j x) fun j hj ↦ by
      by_contra hne; exact hj (hmem_Jall j x hx hne)).unique (hasSum_latticeBump_sub (r⁻¹ • x))
  let J_int := J_all.filter fun j ↦ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ Q
  let J_bdry := J_all.filter fun j ↦
    ¬(closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ Q)
  have hdisj : Disjoint J_int J_bdry := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : J_int ∪ J_bdry = J_all := by
    ext j; simp only [J_int, J_bdry, Finset.mem_union, Finset.mem_filter]; tauto
  have hex_fr : ∀ j ∈ J_bdry, ∃ b ∈ frontier Q,
      b ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) := by
    intro j hj
    obtain ⟨hj_all, hnot⟩ := Finset.mem_filter.mp hj
    obtain ⟨w, hw_ball, hw_cl⟩ := (Finset.mem_filter.mp hj_all).2
    have hw_big : w ∈ closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) :=
      closedBall_subset_closedBall (by nlinarith [Real.sqrt_nonneg n]) hw_ball
    by_cases hw_fr : w ∈ frontier Q
    · exact ⟨w, hw_fr, hw_big⟩
    · have hw_Q : w ∈ Q := by
        rw [← hQ.isOpen.interior_eq]; by_contra hni; exact hw_fr ⟨hw_cl, hni⟩
      obtain ⟨z, hz_ball, hz_nQ⟩ := not_subset.mp hnot
      by_contra hnone; push Not at hnone
      have hsub : closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆
          Q ∪ (closure Q)ᶜ := fun u hu ↦ by
        by_cases hu_cl : u ∈ closure Q
        · left; rw [← hQ.isOpen.interior_eq]; by_contra hni; exact hnone u ⟨hu_cl, hni⟩ hu
        · right; exact hu_cl
      have hconn : IsPreconnected (closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n)) :=
        (convex_closedBall _ _).isPreconnected
      rcases hconn.subset_or_subset hQ.isOpen isClosed_closure.isOpen_compl
        (Set.disjoint_compl_right_iff_subset.mpr subset_closure) hsub with hsubQ | hsubC
      · exact hz_nQ (hsubQ hz_ball)
      · exact (hsubC hw_big) (subset_closure hw_Q)
  choose p_fun hp_spec using fun j (hj : j ∈ J_all) ↦ (Finset.mem_filter.mp hj).2
  let p_pt : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j ∈ J_all then p_fun j hj else 0
  have hk_ex : ∀ j (hj : j ∈ J_bdry), ∃ k ∈ cov.idx,
      closedBall (domainLatticeCenter r j) (2 * r * Real.sqrt n) ⊆ ball k (2 * cov.rad k) := by
    intro j hj
    obtain ⟨b, hb_fr, hb_ball⟩ := hex_fr j hj
    obtain ⟨k, hk, hb_k⟩ := mem_iUnion₂.mp (cov.cover_frontier hb_fr)
    refine ⟨k, hk, fun x hx ↦ mem_ball.mpr ?_⟩
    have hxb : dist x b ≤ 4 * r * Real.sqrt n := by
      calc dist x b ≤ dist x (domainLatticeCenter r j) + dist (domainLatticeCenter r j) b :=
            dist_triangle _ _ _
        _ ≤ 2 * r * Real.sqrt n + 2 * r * Real.sqrt n :=
            add_le_add (mem_closedBall.mp hx) (by rw [dist_comm]; exact mem_closedBall.mp hb_ball)
        _ = 4 * r * Real.sqrt n := by ring
    have h4r : 4 * r * Real.sqrt n ≤ cov.rad k := by
      have := cov.four_sqrt_rmax_le_rad k hk; nlinarith [Real.sqrt_nonneg n]
    have htri := dist_triangle x b k; linarith [mem_ball.mp hb_k]
  choose k_fun hk_mem hk_sub using hk_ex
  let k_sel : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j ∈ J_bdry then k_fun j hj else 0
  refine ⟨⟨J_int, J_bdry, hdisj, p_pt, fun j hj ↦ ?_, fun j hj ↦ ?_,
    fun x hx ↦ ?_, fun j hj ↦ (Finset.mem_filter.mp hj).2, k_sel, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩⟩
  · rw [hunion] at hj; simp only [p_pt, hj, ↓reduceDIte]; exact (hp_spec j hj).2
  · rw [hunion] at hj; simp only [p_pt, hj, ↓reduceDIte]
    simpa [mem_closedBall, dist_eq_norm] using (hp_spec j hj).1
  · rw [hunion]; exact hsum_one x hx
  · simp only [k_sel, hj, ↓reduceDIte]; exact hk_mem j hj
  · simp only [k_sel, hj, ↓reduceDIte]; exact hk_sub j hj

end DomainLatticeAtlas

section Witnesses

/-- Under standard Lean axioms, witness in dimension `n = 1`: constructs the smooth boundary-chart
cover and scale-`r`
lattice partition on `ball 0 1` with `cov.idx.Nonempty` and active interior/boundary partition. -/
theorem exists_smoothDomain_atlas_unitBall_fin1 :
    ∃ (cov : SmoothBoundaryChartCover (n := 1) zero_lt_one (ball 0 1)),
      0 < cov.rMax ∧ 1 ≤ cov.bndJ ∧ 1 ≤ cov.bndK ∧
      ∃ (P : ScaleLatticePartition zero_lt_one cov (cov.rMax / 2)
        (half_pos cov.r_max_pos) (by linarith [cov.r_max_pos])),
        (P.intIdx ∪ P.bdryIdx).Nonempty := by
  have hQ := isSmoothBoundedDomain_ball (n := 1) (0 : EuclideanSpace ℝ (Fin 1)) one_pos
  obtain ⟨cov⟩ := exists_smoothBoundaryChartCover zero_lt_one hQ
  obtain ⟨P⟩ := exists_scaleLatticePartition zero_lt_one hQ cov (cov.rMax / 2)
    (half_pos cov.r_max_pos) (by linarith [cov.r_max_pos])
  have hne : (P.intIdx ∪ P.bdryIdx).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := P.sum_eta_eq_one 0 (subset_closure (mem_ball_self one_pos)); simp [hemp] at h1
  exact ⟨cov, cov.r_max_pos, cov.one_le_M_J, cov.one_le_M_K, P, hne⟩

end Witnesses

end TauCeti.PDE
