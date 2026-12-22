module

public import PaperLib.Dynamics.HolomorphicSemigroup.BerksonPorta
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Density
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Koenigs Functions and Koenigs Domains of Non-Elliptic Holomorphic Semigroups

This module develops the Berkson–Porta generator existence theorem for general continuous
one-parameter holomorphic semigroups on `Metric.ball (0 : ℂ) 1` together with Koenigs linearization
and the Riemann-mapping characterization of Koenigs domains for non-elliptic semigroups:

1. **Generator Existence, Univalence & Velocity Bridge**: every `IsHolomorphicSemigroup φ` admits
   an infinitesimal generator `f` (`IsInfinitesimalGeneratorOf f φ`, Berkson–Porta 1978),
   equivalently a holomorphic velocity `G = -f` (`HasHolomorphicVelocity φ G`,
   $\partial_t \varphi_t = G \circ \varphi_t$), and every `φ t` (`t ≥ 0`) is univalent on
   `Metric.ball (0 : ℂ) 1`.
2. **Non-Elliptic Semigroups, Koenigs Functions & Koenigs Domains**: `IsNonEllipticSemigroup φ`,
   boundary Denjoy–Wolff point `denjoyWolffPt φ`, existence and additive-constant uniqueness of the
   Koenigs function `koenigsMap φ` (`h (φ t z) = h z + t`), and characterization of
   `IsKoenigsDomain Ω` (open, nonempty, simply connected, proper in `ℂ`, starlike at `+∞`)
   together with the Riemann-mapping converse `IsKoenigsDomain.exists_semigroup`.

## Main declarations

- `Complex.IsHolomorphicSemigroup.exists_isInfinitesimalGeneratorOf`,
  `Complex.HasHolomorphicVelocity`, `Complex.semigroupVelocity`,
  `Complex.IsHolomorphicSemigroup.injOn`, `Complex.IsNonEllipticSemigroup`
- `Complex.denjoyWolffPt`, `Complex.IsKoenigsMap`, `Complex.koenigsMap`,
  `Complex.IsKoenigsMap.exists_add_const_of_isNonEllipticSemigroup`,
  `Complex.koenigsDomain`, `Complex.IsKoenigsDomain`,
  `Complex.IsKoenigsDomain.exists_semigroup_of_mem`, `Complex.IsKoenigsDomain.exists_semigroup`

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal

namespace Complex

/-! ### Section 1: Generator Existence, Velocity Bridge, and Non-Elliptic Semigroups -/

section GeneratorExistence

private lemma isHolomorphicSemigroup_hyperbolicDist_map_le {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {t : ℝ} (ht : 0 ≤ t) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (φ t z) (φ t w) ≤ TauCeti.hyperbolicDist z w :=
  TauCeti.hyperbolicDist_map_le (hφ.differentiableOn ht) (hφ.mapsTo ht) hz hw

private lemma isHolomorphicSemigroup_continuousOn_t {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun s : ℝ ↦ φ s z) (Ici 0) := by
  intro t ht
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨δ, hδpos, hδball⟩ : ∃ δ > (0 : ℝ), ∀ h ∈ Ico (0 : ℝ) δ,
      TauCeti.hyperbolicDist (φ h 0) 0 ≤ 1 := by
    have h0 := hφ.tendstoLocallyUniformlyOn.tendsto_at h0_ball
    have htanh1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 (Real.tanh 1) htanh1
    refine ⟨δ, hδpos, fun h hh ↦ ?_⟩
    have hh0 : φ h 0 ∈ ball (0 : ℂ) 1 := hφ.mapsTo hh.1 h0_ball
    have hnorm : ‖φ h 0‖ ≤ Real.tanh 1 := by
      have hdist := hδ hh.1 (by simpa [Real.dist_eq, abs_of_nonneg hh.1] using hh.2)
      simpa [dist_zero_right] using hdist.le
    exact (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh (mem_ball_zero_iff.mp hh0) 1).mpr hnorm
  have hgrid : ∀ j : ℕ, TauCeti.hyperbolicDist (φ ((j : ℝ) * (δ / 2)) 0) 0 ≤ (j : ℝ) := by
    intro j
    induction j with
    | zero => simp [hφ.zero_apply h0_ball]
    | succ j ih =>
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) * (δ / 2) := by positivity
      have hd_nn : (0 : ℝ) ≤ δ / 2 := by positivity
      have hsplit : ((j + 1 : ℕ) : ℝ) * (δ / 2) = (j : ℝ) * (δ / 2) + δ / 2 := by push_cast; ring
      rw [hsplit, hφ.add_apply hj_nn hd_nn h0_ball]
      have htri := TauCeti.hyperbolicDist_triangle
        (z := φ ((j : ℝ) * (δ / 2)) (φ (δ / 2) 0)) (w := 0) (u := φ ((j : ℝ) * (δ / 2)) 0)
        (hφ.mapsTo hj_nn (hφ.mapsTo hd_nn h0_ball)) h0_ball (hφ.mapsTo hj_nn h0_ball)
      have hsp := isHolomorphicSemigroup_hyperbolicDist_map_le hφ hj_nn
        (hφ.mapsTo hd_nn h0_ball) h0_ball
      have hhalf : TauCeti.hyperbolicDist (φ (δ / 2) 0) 0 ≤ 1 :=
        hδball (δ / 2) ⟨hd_nn, by linarith⟩
      push_cast; linarith
  have hind : ∀ k : ℕ, ∀ u ∈ Ico (0 : ℝ) ((k : ℝ) * (δ / 2)),
      TauCeti.hyperbolicDist (φ u 0) 0 ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero => intro u hu; simp at hu
    | succ k ih =>
      intro u hu
      by_cases huk : u < (k : ℝ) * (δ / 2)
      · exact (ih u ⟨hu.1, huk⟩).trans (by exact_mod_cast Nat.le_succ k)
      · have hge : (k : ℝ) * (δ / 2) ≤ u := not_lt.mp huk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 2) := by positivity
        have hrem0 : 0 ≤ u - (k : ℝ) * (δ / 2) := sub_nonneg.mpr hge
        have hrem1 : u - (k : ℝ) * (δ / 2) < δ := by
          have h2 : u < ((k + 1 : ℕ) : ℝ) * (δ / 2) := hu.2
          push_cast at h2; linarith
        have hadd : φ u 0 = φ ((k : ℝ) * (δ / 2)) (φ (u - (k : ℝ) * (δ / 2)) 0) := by
          rw [← hφ.add_apply hk_nn hrem0 h0_ball, add_sub_cancel]
        rw [hadd]
        have htri := TauCeti.hyperbolicDist_triangle
          (z := φ ((k : ℝ) * (δ / 2)) (φ (u - (k : ℝ) * (δ / 2)) 0)) (w := 0)
          (u := φ ((k : ℝ) * (δ / 2)) 0)
          (hφ.mapsTo hk_nn (hφ.mapsTo hrem0 h0_ball)) h0_ball (hφ.mapsTo hk_nn h0_ball)
        have hsp := isHolomorphicSemigroup_hyperbolicDist_map_le hφ hk_nn
          (hφ.mapsTo hrem0 h0_ball) h0_ball
        have hk := hgrid k
        have hrem_bd := hδball _ ⟨hrem0, hrem1⟩
        push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((t + 1) / (δ / 2))
  set R : ℝ := (N : ℝ) + TauCeti.hyperbolicDist z 0
  have hmem_comp : ∀ s ∈ Icc 0 (t + 1), ‖φ s z‖ ≤ Real.tanh R := fun s hs ↦ by
    have hs_lt : s < (N : ℝ) * (δ / 2) := by
      have : (t + 1) / (δ / 2) * (δ / 2) = t + 1 := div_mul_cancel₀ (t + 1) (by positivity)
      nlinarith [hs.2]
    have hs0_bd := hind N s ⟨hs.1, hs_lt⟩
    have htri := TauCeti.hyperbolicDist_triangle (hφ.mapsTo hs.1 hz) h0_ball
      (hφ.mapsTo hs.1 h0_ball)
    have hsp := isHolomorphicSemigroup_hyperbolicDist_map_le hφ hs.1 hz h0_ball
    have hleR : TauCeti.hyperbolicDist (φ s z) 0 ≤ R := by dsimp [R]; linarith
    exact (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp (hφ.mapsTo hs.1 hz)) R).mp hleR
  have hunif : TendstoUniformlyOn φ id (𝓝[≥] 0) (closedBall (0 : ℂ) (Real.tanh R)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hφ.tendstoLocallyUniformlyOn _
      (closedBall_subset_ball (Real.tanh_lt_one R)) (isCompact_closedBall 0 (Real.tanh R))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η₁, hη₁pos, hη₁⟩ := Metric.continuousAt_iff.mp
    ((hφ.differentiableOn ht).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt ε hε
  obtain ⟨η₂, hη₂pos, hη₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hφ.tendstoLocallyUniformlyOn.tendsto_at hz) η₁ hη₁pos
  obtain ⟨η₃, hη₃pos, hη₃⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε))
  refine ⟨min (min η₂ η₃) 1, lt_min (lt_min hη₂pos hη₃pos) one_pos, fun {s} hs hdist ↦ ?_⟩
  rcases le_or_gt t s with hts | hst
  · have hadd : φ s z = φ t (φ (s - t) z) := by
      rw [← hφ.add_apply ht (sub_nonneg.mpr hts) hz, add_sub_cancel]
    rw [hadd]
    refine hη₁ (hη₂ (sub_nonneg.mpr hts) ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hts)]
    have hlt : |s - t| < min (min η₂ η₃) 1 := by simpa [Real.dist_eq] using hdist
    have hlt' : s - t < min (min η₂ η₃) 1 := by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hlt
    exact hlt'.trans_le (le_trans (min_le_left _ _) (min_le_left _ _))
  · have hadd : φ t z = φ (t - s) (φ s z) := by
      rw [← hφ.add_apply (sub_nonneg.mpr hst.le) hs hz, sub_add_cancel]
    rw [hadd, dist_comm]
    have hts_lt : t - s < min (min η₂ η₃) 1 := by
      have hlt : |s - t| < min (min η₂ η₃) 1 := by simpa [Real.dist_eq] using hdist
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hst)] at hlt
    have hts_lt3 : t - s < η₃ := hts_lt.trans_le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hφs_mem : φ s z ∈ closedBall (0 : ℂ) (Real.tanh R) :=
      mem_closedBall_zero_iff.mpr (hmem_comp s ⟨hs, by linarith⟩)
    have h_unif := hη₃ (y := t - s) (by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst.le)] using hts_lt3)
      (sub_nonneg.mpr hst.le) (φ s z) hφs_mem
    simpa [id, dist_comm] using h_unif

private lemma isHolomorphicSemigroup_lipschitzOn_ball {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {r : ℝ} (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ ⦃z w : ℂ⦄, z ∈ closedBall (0 : ℂ) r → w ∈ closedBall (0 : ℂ) r →
      ‖φ s w - φ s z‖ ≤ (2 / (1 - r ^ 2)) * ‖w - z‖ := by
  intro z w hz hw
  have hz' : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
  have hw' : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le (hφ.differentiableOn hs) (hφ.mapsTo hs) hw' hz'
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hsp
  have hden1 : ‖(1 : ℂ) - starRingEnd ℂ (φ s z) * φ s w‖ ≤ 2 := by
    have h1 : ‖φ s z‖ < 1 := mem_ball_zero_iff.mp (hφ.mapsTo hs hz')
    have h2 : ‖φ s w‖ < 1 := mem_ball_zero_iff.mp (hφ.mapsTo hs hw')
    calc ‖(1 : ℂ) - starRingEnd ℂ (φ s z) * φ s w‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (φ s z) * φ s w‖ := norm_sub_le _ _
      _ ≤ 1 + ‖φ s z‖ * ‖φ s w‖ := by simp
      _ ≤ 2 := by nlinarith [norm_nonneg (φ s z), norm_nonneg (φ s w)]
  have hden2 : 1 - r ^ 2 ≤ ‖(1 : ℂ) - starRingEnd ℂ z * w‖ := by
    have h1 : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have h2 : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have hmul : ‖starRingEnd ℂ z * w‖ ≤ r ^ 2 := by
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg z, norm_nonneg w]
    have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ z * w)
    rw [norm_one] at hsub
    linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
  have hden2_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ z * w‖ := h1mr2.trans_le hden2
  have hden1_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ (φ s z) * φ s w‖ := by
    have := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hφ.mapsTo hs hw')).le (mem_ball_zero_iff.mp (hφ.mapsTo hs hz'))
    exact norm_pos_iff.mpr this
  rw [norm_div, norm_div, div_le_div_iff₀ hden1_pos hden2_pos] at hsp
  calc ‖φ s w - φ s z‖
      = (‖φ s w - φ s z‖ * ‖(1 : ℂ) - starRingEnd ℂ z * w‖) /
          ‖(1 : ℂ) - starRingEnd ℂ z * w‖ := (mul_div_cancel_right₀ _ hden2_pos.ne').symm
    _ ≤ (‖w - z‖ * ‖(1 : ℂ) - starRingEnd ℂ (φ s z) * φ s w‖) /
          ‖(1 : ℂ) - starRingEnd ℂ z * w‖ := div_le_div_of_nonneg_right hsp hden2_pos.le
    _ ≤ (‖w - z‖ * 2) / (1 - r ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hden1 (norm_nonneg _)) h1mr2 hden2
    _ = (2 / (1 - r ^ 2)) * ‖w - z‖ := by ring

private lemma isHolomorphicSemigroup_tendstoUniformlyOn_deriv_one {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {r : ℝ} (hr1 : r < 1) :
    TendstoUniformlyOn (fun s z ↦ deriv (φ s) z) (fun _ ↦ (1 : ℂ)) (𝓝[≥] 0)
      (closedBall (0 : ℂ) r) := by
  set r₁ : ℝ := (r + 1) / 2
  set ρ : ℝ := (1 - r) / 2
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hunif : TendstoUniformlyOn φ id (𝓝[≥] 0) (closedBall (0 : ℂ) r₁) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hφ.tendstoLocallyUniformlyOn _ (closedBall_subset_ball hr₁1) (isCompact_closedBall 0 r₁)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif (ε * ρ / 3) (by positivity)).and
    self_mem_nhdsWithin] with s ⟨hs, hs0⟩ z hz
  have hsub : ball z ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hwz : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < ρ + r := add_lt_add_of_lt_of_le hwz (mem_closedBall_zero_iff.mp hz)
      _ < 1 := by dsimp [ρ]; linarith
  have hsub₁ : ball z ρ ⊆ closedBall (0 : ℂ) r₁ := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hwz : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ + r := add_le_add hwz.le (mem_closedBall_zero_iff.mp hz)
      _ = r₁ := by dsimp [ρ, r₁]; ring
  have hz₁ : z ∈ closedBall (0 : ℂ) r₁ :=
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by dsimp [r₁]; linarith))
  let g : ℂ → ℂ := fun w ↦ (φ s w - w) - (φ s z - z)
  have hg_diff : DifferentiableOn ℂ g (ball z ρ) :=
    (((hφ.differentiableOn hs0).mono hsub).sub differentiableOn_id).sub_const _
  have hg_maps : MapsTo g (ball z ρ) (closedBall (g z) (2 * (ε * ρ / 3))) := fun w hw ↦ by
    have hgw : g w - g z = (φ s w - w) - (φ s z - z) := by simp [g]
    rw [mem_closedBall_iff_norm, hgw]
    have h1 : ‖w - φ s w‖ < ε * ρ / 3 := by simpa [dist_eq_norm] using hs w (hsub₁ hw)
    have h2 : ‖z - φ s z‖ < ε * ρ / 3 := by simpa [dist_eq_norm] using hs z hz₁
    rw [norm_sub_rev] at h1 h2
    calc ‖(φ s w - w) - (φ s z - z)‖
        ≤ ‖φ s w - w‖ + ‖φ s z - z‖ := norm_sub_le _ _
      _ ≤ ε * ρ / 3 + ε * ρ / 3 := add_le_add h1.le h2.le
      _ = 2 * (ε * ρ / 3) := by ring
  have hbd := Complex.norm_deriv_le_div_of_mapsTo_ball hg_diff hg_maps hρ_pos
  have hgd : deriv g z = deriv (φ s) z - 1 := by
    have hφz := ((hφ.differentiableOn hs0).differentiableAt (isOpen_ball.mem_nhds (hsub
      (mem_ball_self hρ_pos)))).hasDerivAt
    exact ((hφz.sub (hasDerivAt_id z)).sub_const _).deriv
  rw [hgd] at hbd
  rw [dist_comm, dist_eq_norm]
  calc ‖deriv (φ s) z - 1‖ ≤ 2 * (ε * ρ / 3) / ρ := hbd
    _ = 2 / 3 * ε := by field_simp [hρ_pos.ne']
    _ < ε := by linarith

private lemma isHolomorphicSemigroup_continuousOn_deriv_t {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun s : ℝ ↦ deriv (φ s) z) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr_le : ‖z‖ ≤ r := by dsimp [r]; linarith
  set r₁ : ℝ := (r + 1) / 2
  have hr₁0 : 0 ≤ r₁ := by dsimp [r₁, r]; linarith [norm_nonneg z]
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith
  set ρ : ℝ := (1 - r) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hcont_t : ∀ w ∈ closedBall (0 : ℂ) r₁,
      ContinuousWithinAt (fun s ↦ φ s w) (Ici 0) t := fun w hw ↦
    isHolomorphicSemigroup_continuousOn_t hφ (closedBall_subset_ball hr₁1 hw) t ht
  have hsub : ball z ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hwz : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < ρ + r := add_lt_add_of_lt_of_le hwz hzr_le
      _ < 1 := by dsimp [ρ]; linarith
  have hsub₁ : ball z ρ ⊆ closedBall (0 : ℂ) r₁ := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hwz : ‖w - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ + r := add_le_add hwz.le hzr_le
      _ = r₁ := by dsimp [ρ, r₁]; ring
  have hLip : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃w₁ w₂ : ℂ⦄,
      w₁ ∈ closedBall (0 : ℂ) r₁ → w₂ ∈ closedBall (0 : ℂ) r₁ →
      ‖φ s w₁ - φ s w₂‖ ≤ (2 / (1 - r₁ ^ 2)) * ‖w₁ - w₂‖ := fun s hs w₁ w₂ hw₁ hw₂ ↦
    isHolomorphicSemigroup_lipschitzOn_ball hφ hr₁1 hs hw₂ hw₁
  set L : ℝ := 2 / (1 - r₁ ^ 2)
  have hL_pos : 0 < L := by
    have : 0 < 1 - r₁ ^ 2 := by nlinarith
    dsimp [L]; positivity
  set η : ℝ := ε * ρ / (12 * L)
  have hη_pos : 0 < η := by positivity
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := (isCompact_closedBall (0 : ℂ) r₁).finite_cover_balls hη_pos
  have hF_ev : ∀ᶠ s in 𝓝[Ici 0] t, ∀ c ∈ F, ‖φ s c - φ t c‖ < ε * ρ / 12 := by
    rw [hF_fin.eventually_all]
    intro c hc
    have hct := Metric.tendsto_nhds.mp (hcont_t c (hF_sub hc)).tendsto (ε * ρ / 12) (by positivity)
    filter_upwards [hct] with s hs
    simpa [dist_eq_norm] using hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hF_ev)
  refine ⟨δ, hδ_pos, fun {s} hs hdist ↦ ?_⟩
  have hball_bd : ∀ w ∈ ball z ρ, ‖φ s w - φ t w‖ < ε * ρ / 4 := fun w hw ↦ by
    obtain ⟨c, hcF, hwc⟩ := mem_iUnion₂.mp (hF_cov (hsub₁ hw))
    have hc₁ := hF_sub hcF
    have h1 := hLip hs (hsub₁ hw) hc₁
    have h2 := hLip ht hc₁ (hsub₁ hw)
    have hwc_lt : ‖w - c‖ < η := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hwc
    have h3 : ‖φ s c - φ t c‖ < ε * ρ / 12 := hδ hdist hs c hcF
    have htri1 : ‖φ s w - φ t w‖ ≤ ‖φ s w - φ s c‖ + ‖φ s c - φ t c‖ + ‖φ t c - φ t w‖ := by
      have heq1 : φ s w - φ t w = (φ s w - φ s c) + (φ s c - φ t c) + (φ t c - φ t w) := by ring
      rw [heq1]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (φ s w - φ s c) (φ s c - φ t c)])
    calc ‖φ s w - φ t w‖
        ≤ ‖φ s w - φ s c‖ + ‖φ s c - φ t c‖ + ‖φ t c - φ t w‖ := htri1
      _ ≤ L * ‖w - c‖ + ‖φ s c - φ t c‖ + L * ‖c - w‖ := by gcongr
      _ < L * η + ε * ρ / 12 + L * η := by
            rw [norm_sub_rev c w]; gcongr
      _ = ε * ρ / 4 := by dsimp [η]; field_simp [hL_pos.ne']; ring
  let g : ℂ → ℂ := fun w ↦ (φ s w - φ t w) - (φ s z - φ t z)
  have hg_diff : DifferentiableOn ℂ g (ball z ρ) :=
    (((hφ.differentiableOn hs).mono hsub).sub ((hφ.differentiableOn ht).mono hsub)).sub_const _
  have hg_maps : MapsTo g (ball z ρ) (closedBall (g z) (ε * ρ / 2)) := fun w hw ↦ by
    rw [mem_closedBall_iff_norm, show g w - g z = (φ s w - φ t w) - (φ s z - φ t z) by simp [g]]
    have hw_bd := hball_bd w hw
    have hz_bd := hball_bd z (mem_ball_self hρ_pos)
    linarith [norm_sub_le (φ s w - φ t w) (φ s z - φ t z)]
  have hbd := Complex.norm_deriv_le_div_of_mapsTo_ball hg_diff hg_maps hρ_pos
  have hgd : deriv g z = deriv (φ s) z - deriv (φ t) z := by
    have h1 := ((hφ.differentiableOn hs).differentiableAt
      (isOpen_ball.mem_nhds (hsub (mem_ball_self hρ_pos)))).hasDerivAt
    have h2 := ((hφ.differentiableOn ht).differentiableAt
      (isOpen_ball.mem_nhds (hsub (mem_ball_self hρ_pos)))).hasDerivAt
    exact ((h1.sub h2).sub_const _).deriv
  rw [hgd] at hbd
  rw [dist_eq_norm]
  calc ‖deriv (φ s) z - deriv (φ t) z‖ ≤ (ε * ρ / 2) / ρ := hbd
    _ = ε / 2 := by field_simp [hρ_pos.ne']
    _ < ε := half_lt_self hε

private lemma isHolomorphicSemigroup_avg_hasDerivAt {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ s in (0 : ℝ)..ε, φ s w)
      (∫ s in (0 : ℝ)..ε, deriv (φ s) z) z := by
  set r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hzr : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]; dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hzr_cl : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hzr
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hint : ∀ w ∈ ball (0 : ℂ) r, IntervalIntegrable (fun s ↦ φ s w) volume 0 ε := fun w hw ↦
    ((isHolomorphicSemigroup_continuousOn_t hφ
      (closedBall_subset_ball hr1 (ball_subset_closedBall hw))).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hε.le
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : slope (fun w : ℂ ↦ ∫ s in (0 : ℝ)..ε, φ s w) z
      =ᶠ[𝓝[≠] z] fun w : ℂ ↦ ∫ s in (0 : ℝ)..ε, (w - z)⁻¹ • (φ s w - φ s z) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzr)] with w hw
    simp only [slope_def_module]
    rw [← intervalIntegral.integral_sub (hint w hw) (hint z hzr),
      ← intervalIntegral.integral_smul]
  refine Tendsto.congr' heq.symm ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun w s ↦ (w - z)⁻¹ • (φ s w - φ s z)) (f := fun s ↦ deriv (φ s) z)
    (bound := fun _ ↦ 2 / (1 - r ^ 2)) (l := 𝓝[≠] z) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzr)] with w hw
    have hcont : ContinuousOn (fun s ↦ (w - z)⁻¹ • (φ s w - φ s z)) (Icc 0 ε) :=
      ContinuousOn.const_smul
        (((isHolomorphicSemigroup_continuousOn_t hφ (ball_subset_ball hr1.le hw)).sub
          (isHolomorphicSemigroup_continuousOn_t hφ hz)).mono Icc_subset_Ici_self) (w - z)⁻¹
    exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [uIoc_of_le hε.le]; exact Ioc_subset_Icc_self) le_rfl)
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzr), self_mem_nhdsWithin]
      with w hw hwz
    refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le hε.le] at hs
    have hlip := isHolomorphicSemigroup_lipschitzOn_ball hφ hr1 hs.1.le hzr_cl
      (ball_subset_closedBall hw)
    rw [norm_smul, norm_inv]
    calc ‖w - z‖⁻¹ * ‖φ s w - φ s z‖
        ≤ ‖w - z‖⁻¹ * ((2 / (1 - r ^ 2)) * ‖w - z‖) := by gcongr
      _ = 2 / (1 - r ^ 2) := by
            have hne : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwz)
            field_simp [hne]
  · refine ae_of_all _ fun s hs ↦ ?_
    rw [uIoc_of_le hε.le] at hs
    exact hasDerivAt_iff_tendsto_slope.mp
      ((hφ.differentiableOn hs.1.le).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma isHolomorphicSemigroup_avg_flow_identity {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ s in (0 : ℝ)..ε, φ s (φ t z)) =
      (∫ s in (0 : ℝ)..ε, φ s z) + (∫ s in ε..(t + ε), φ s z) - (∫ s in (0 : ℝ)..t, φ s z) := by
  have hint_on : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun s ↦ φ s z) volume a b :=
    fun a b ha hab ↦ ((isHolomorphicSemigroup_continuousOn_t hφ hz).mono
      (fun u (hu : u ∈ Icc a b) ↦ show u ∈ Ici 0 from ha.trans hu.1)).intervalIntegrable_of_Icc hab
  have h1 : (∫ s in (0 : ℝ)..ε, φ s (φ t z)) = ∫ s in t..(t + ε), φ s z := by
    have hcongr : EqOn (fun s ↦ φ s (φ t z)) (fun s ↦ φ (s + t) z) (uIcc 0 ε) := fun s hs ↦ by
      rw [uIcc_of_le hε.le] at hs
      exact (hφ.add_apply hs.1 ht hz).symm
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_add_right (fun u ↦ φ u z) t, zero_add, add_comm ε t]
  rw [h1]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_on 0 t le_rfl ht) (hint_on t (t + ε) ht (by linarith))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_on 0 ε le_rfl hε.le) (hint_on ε (t + ε) hε.le (by linarith))
  calc ∫ s in t..(t + ε), φ s z
      = (∫ s in (0 : ℝ)..(t + ε), φ s z) - ∫ s in (0 : ℝ)..t, φ s z :=
          eq_sub_of_add_eq' hsplit1
    _ = (∫ s in (0 : ℝ)..ε, φ s z) + (∫ s in ε..(t + ε), φ s z) - ∫ s in (0 : ℝ)..t, φ s z := by
          rw [← hsplit2]

private lemma semigroup_rightDerivWithinAt_zero {φ : ℝ → ℂ → ℂ} (hφ : IsHolomorphicSemigroup φ)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hdne : deriv (fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u) w ≠ 0) :
    HasDerivWithinAt (fun t : ℝ ↦ φ t w)
      ((φ ε w - w) / deriv (fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u) w) (Ici 0) 0 := by
  set A : ℂ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u
  have hAd : HasDerivAt A (deriv A w) w :=
    (isHolomorphicSemigroup_avg_hasDerivAt hφ hε hw).differentiableAt.hasDerivAt
  have hRHS_deriv : HasDerivWithinAt
      (fun t : ℝ ↦ A w + (∫ s in ε..(t + ε), φ s w) - (∫ s in (0 : ℝ)..t, φ s w))
      (φ ε w - w) (Ici 0) 0 := by
    have hcont := isHolomorphicSemigroup_continuousOn_t hφ hw
    have hcomp1 : HasDerivAt (fun t : ℝ ↦ ∫ s in ε..(t + ε), φ s w) (φ ε w) 0 := by
      have hftc1 : HasDerivAt (fun u : ℝ ↦ ∫ s in ε..u, φ s w) (φ ε w) (0 + ε) := by
        rw [zero_add]
        exact intervalIntegral.integral_hasDerivAt_right
          (by simp : IntervalIntegrable (fun s ↦ φ s w) volume ε ε)
          ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi ε hε)
          (hcont.continuousAt (Ici_mem_nhds hε))
      have hadd : HasDerivAt (fun t : ℝ ↦ t + ε) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const ε
      exact (hftc1.scomp (0 : ℝ) hadd).congr_deriv (one_smul ℝ (φ ε w))
    have hftc2 : HasDerivWithinAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, φ s w) (φ 0 w) (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 le_rfl) (η / 2)
        (half_pos hη)
      refine ⟨δ, hδ_pos, fun t ht htd ↦ ?_⟩
      have ht_ne0 : t ≠ 0 := ht.2
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht_ne0.symm
      have hdiff_int : (∫ s in (0 : ℝ)..t, φ s w) - φ 0 w * t =
          ∫ s in (0 : ℝ)..t, (φ s w - φ 0 w) := by
        rw [intervalIntegral.integral_sub
          ((hcont.mono (fun s (hs : s ∈ Icc 0 t) ↦
            show s ∈ Ici 0 from hs.1)).intervalIntegrable_of_Icc ht_pos.le)
          intervalIntegrable_const]
        simp [Complex.real_smul, mul_comm]
      have hnorm_le : ‖∫ s in (0 : ℝ)..t, (φ s w - φ 0 w)‖ ≤ (η / 2) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le ht_pos.le] at hs
          have hlt : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at htd
            exact hs.2.trans_lt htd
          exact (dist_eq_norm (φ s w) (φ 0 w) ▸ hδ hs.1.le hlt).le
      rw [dist_eq_norm, slope_def_module, intervalIntegral.integral_same, sub_zero, sub_zero,
        Complex.real_smul, ofReal_inv]
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
      have hrew : ((t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, φ s w) - φ 0 w =
          (t : ℂ)⁻¹ * (∫ s in (0 : ℝ)..t, (φ s w - φ 0 w)) := by
        rw [← hdiff_int]; field_simp [ht_ne]
      rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      rw [sub_zero, abs_of_pos ht_pos] at hnorm_le
      calc t⁻¹ * ‖∫ s in (0 : ℝ)..t, (φ s w - φ 0 w)‖
          ≤ t⁻¹ * ((η / 2) * t) := by gcongr
        _ = η / 2 := by field_simp [ht_pos.ne']
        _ < η := half_lt_self hη
    rw [hφ.zero_apply hw] at hftc2
    have hcomb := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (A w)).add
      hcomp1.hasDerivWithinAt).sub hftc2
    rw [zero_add] at hcomb
    exact hcomb.congr (fun _ _ ↦ rfl) rfl
  have hA_comp : HasDerivWithinAt (fun t : ℝ ↦ A (φ t w)) (φ ε w - w) (Ici 0) 0 := by
    refine hRHS_deriv.congr (fun t ht ↦ isHolomorphicSemigroup_avg_flow_identity hφ hε ht hw) ?_
    simp [A, hφ.zero_apply hw]
  rw [hasDerivWithinAt_iff_tendsto_slope] at hA_comp ⊢
  have hφ_cont : Tendsto (fun t : ℝ ↦ φ t w) (𝓝[Ici 0 \ {0}] 0) (𝓝 w) := by
    have hc := (isHolomorphicSemigroup_continuousOn_t hφ hw 0 (le_refl 0)).tendsto
    rw [hφ.zero_apply hw] at hc
    exact hc.mono_left (nhdsWithin_mono _ sdiff_subset)
  let q : ℂ → ℂ := dslope A w
  have hq_cont : ContinuousAt q w := continuousAt_dslope_same.mpr hAd.differentiableAt
  have hqw : q w = deriv A w := dslope_same A w
  have hq_lim : Tendsto (fun t : ℝ ↦ q (φ t w)) (𝓝[Ici 0 \ {0}] 0) (𝓝 (deriv A w)) :=
    hqw ▸ hq_cont.tendsto.comp hφ_cont
  have hquot : Tendsto (fun t : ℝ ↦ slope (fun s : ℝ ↦ A (φ s w)) 0 t / q (φ t w))
      (𝓝[Ici 0 \ {0}] 0) (𝓝 ((φ ε w - w) / deriv A w)) := hA_comp.div hq_lim hdne
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq_lim.eventually_ne hdne] with t ht hqt_ne
  simp only [slope_def_module, sub_zero, hφ.zero_apply hw, Complex.real_smul]
  rcases eq_or_ne (φ t w) w with heq | hne
  · simp [heq]
  · have hq_eq : q (φ t w) = (A (φ t w) - A w) / (φ t w - w) := by
      simp [q, dslope_of_ne _ hne, slope_def_field]
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.2
    rw [hq_eq] at hqt_ne ⊢
    have hnum_ne : A (φ t w) - A w ≠ 0 := fun h0 ↦ hqt_ne (by simp [h0])
    field_simp [ht_ne, sub_ne_zero.mpr hne, hnum_ne]

/-- **Berkson–Porta generator existence theorem**: every continuous one-parameter holomorphic
semigroup `φ` on `Metric.ball (0 : ℂ) 1` has an infinitesimal generator `f`
(`IsInfinitesimalGeneratorOf f φ`). -/
theorem IsHolomorphicSemigroup.exists_isInfinitesimalGeneratorOf {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) :
    ∃ f : ℂ → ℂ, IsInfinitesimalGeneratorOf f φ := by
  have havg_diff : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (fun w ↦ ∫ s in (0 : ℝ)..ε, φ s w)
      (ball 0 1) := fun ε hε w hw ↦
    (isHolomorphicSemigroup_avg_hasDerivAt hφ hε hw).differentiableAt.differentiableWithinAt
  have havg_deriv : ∀ ε : ℝ, 0 < ε → ∀ w ∈ ball (0 : ℂ) 1,
      deriv (fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u) w = ∫ s in (0 : ℝ)..ε, deriv (φ s) w :=
    fun ε hε w hw ↦ (isHolomorphicSemigroup_avg_hasDerivAt hφ hε hw).deriv
  have havg_deriv_ne : ∀ r : ℝ, r < 1 → ∃ ε > 0, ∀ w ∈ ball (0 : ℂ) r,
      deriv (fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u) w ≠ 0 := by
    intro r hr1
    have hunif := isHolomorphicSemigroup_tendstoUniformlyOn_deriv_one hφ hr1
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num)))
    refine ⟨ε / 2, half_pos hεpos, fun w hw h0 ↦ ?_⟩
    have hw' : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hw
    rw [havg_deriv (ε / 2) (half_pos hεpos) w hw'] at h0
    have hcont_d : ContinuousOn (fun s ↦ deriv (φ s) w) (Icc 0 (ε / 2)) :=
      (isHolomorphicSemigroup_continuousOn_deriv_t hφ hw').mono Icc_subset_Ici_self
    have hint_d : IntervalIntegrable (fun s ↦ deriv (φ s) w) volume 0 (ε / 2) :=
      hcont_d.intervalIntegrable_of_Icc (half_pos hεpos).le
    have hre_eq : (∫ s in (0 : ℝ)..ε / 2, deriv (φ s) w).re =
        ∫ s in (0 : ℝ)..ε / 2, (deriv (φ s) w).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_d).symm
    have hge : ∀ s ∈ Icc (0 : ℝ) (ε / 2), (1 / 2 : ℝ) ≤ (deriv (φ s) w).re := fun s hs ↦ by
      have hdist := hε (y := s) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2]) hs.1 w (ball_subset_closedBall hw)
      have hsub : ‖1 - deriv (φ s) w‖ < 1 / 2 := by simpa [dist_eq_norm] using hdist
      have hre : (1 - deriv (φ s) w).re ≤ ‖1 - deriv (φ s) w‖ := Complex.re_le_norm _
      simp only [sub_re, one_re] at hre
      linarith
    have hint_re : IntervalIntegrable (fun s ↦ (deriv (φ s) w).re) volume 0 (ε / 2) :=
      (Complex.continuous_re.comp_continuousOn hcont_d).intervalIntegrable_of_Icc
        (half_pos hεpos).le
    have hmono := intervalIntegral.integral_mono_on (half_pos hεpos).le intervalIntegrable_const
      hint_re hge
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    rw [h0, zero_re] at hre_eq
    linarith
  have hex_v : ∀ w ∈ ball (0 : ℂ) 1, ∃ d : ℂ, HasDerivWithinAt (fun t : ℝ ↦ φ t w) d (Ici 0) 0 := by
    intro w hw
    set r : ℝ := (‖w‖ + 1) / 2
    have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
    have hwr : w ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; dsimp [r]; linarith [mem_ball_zero_iff.mp hw]
    obtain ⟨ε, hε, hdne⟩ := havg_deriv_ne r hr1
    exact ⟨_, semigroup_rightDerivWithinAt_zero hφ hε hw (hdne w hwr)⟩
  classical
  let v : ℂ → ℂ := fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 then Classical.choose (hex_v w hw) else 0
  have hv_spec : ∀ w ∈ ball (0 : ℂ) 1, HasDerivWithinAt (fun t : ℝ ↦ φ t w) (v w) (Ici 0) 0 := by
    intro w hw
    have hv_eq : v w = Classical.choose (hex_v w hw) := dite_eq_left_of_eq_true (eq_true hw)
    rw [hv_eq]
    exact Classical.choose_spec (hex_v w hw)
  have hv_diff : DifferentiableOn ℂ v (ball 0 1) := by
    intro z hz
    set r : ℝ := (‖z‖ + 1) / 2
    have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
    have hzr : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
    obtain ⟨ε, hε, hdne⟩ := havg_deriv_ne r hr1
    let A : ℂ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..ε, φ s u
    have hAd_diff : DifferentiableOn ℂ (deriv A) (ball 0 1) :=
      (havg_diff ε hε).deriv isOpen_ball
    have hg_diff : DifferentiableOn ℂ (fun u ↦ (φ ε u - u) / deriv A u) (ball 0 r) :=
      (((hφ.differentiableOn hε.le).sub differentiableOn_id).mono
        (ball_subset_ball hr1.le)).div (hAd_diff.mono (ball_subset_ball hr1.le)) hdne
    have hv_eq : EqOn v (fun u ↦ (φ ε u - u) / deriv A u) (ball 0 r) := fun u hu ↦ by
      have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hu
      have hsub_nhds : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩
      exact tendsto_nhds_unique
        ((hasDerivWithinAt_iff_tendsto_slope.mp (hv_spec u hu1)).mono_left
          (nhdsWithin_mono 0 hsub_nhds))
        ((hasDerivWithinAt_iff_tendsto_slope.mp
          (semigroup_rightDerivWithinAt_zero hφ hε hu1 (hdne u hu))).mono_left
          (nhdsWithin_mono 0 hsub_nhds))
    exact ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hzr)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzr) hv_eq)).differentiableWithinAt
  have hright_all : ∀ z ∈ ball (0 : ℂ) 1, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ ↦ φ s z) (v (φ t z)) (Ici t) t := fun z hz t ht ↦ by
    let sub_t : ℝ → ℝ := fun s ↦ s - t
    have h0 : HasDerivWithinAt (fun u : ℝ ↦ φ u (φ t z)) (v (φ t z)) (Ici 0) (sub_t t) := by
      dsimp [sub_t]; rw [sub_self]; exact hv_spec (φ t z) (hφ.mapsTo ht hz)
    have hadd : HasDerivWithinAt sub_t 1 (Ici t) t := by
      simpa [sub_t] using ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
    have hcomp := h0.scomp t hadd
      (fun s (hs : s ∈ Ici t) ↦ show sub_t s ∈ Ici 0 from sub_nonneg.mpr hs)
    rw [one_smul] at hcomp
    refine hcomp.congr (fun s (hs : s ∈ Ici t) ↦ ?_)
      (by simp [sub_t, hφ.zero_apply (hφ.mapsTo ht hz)])
    dsimp only [Function.comp_apply, sub_t]
    rw [← hφ.add_apply (sub_nonneg.mpr hs) ht hz, sub_add_cancel]
  have hderiv_all : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ φ s z) (v (φ t z)) (Ici 0) t := by
    intro z hz t ht
    have hcont_y : ContinuousOn (fun s : ℝ ↦ φ s z) (Ici 0) :=
      isHolomorphicSemigroup_continuousOn_t hφ hz
    have hcont_d : ContinuousOn (fun s : ℝ ↦ v (φ s z)) (Ici 0) :=
      hv_diff.continuousOn.comp hcont_y fun s hs ↦ hφ.mapsTo hs hz
    have hftc_eq : ∀ s : ℝ, 0 ≤ s → φ s z - φ 0 z = ∫ u in (0 : ℝ)..s, v (φ u z) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp
      · exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (hcont_y.mono (fun u hu ↦ by rw [uIcc_of_le hs] at hu; exact hu.1))
          (fun u (hu : u ∈ Ioo (min 0 s) (max 0 s)) ↦ by
            rw [min_eq_left hs, max_eq_right hs] at hu
            exact (hright_all z hz u hu.1.le).mono Ioi_subset_Ici_self)
          ((hcont_d.mono (fun u (hu : u ∈ Icc 0 s) ↦
            show u ∈ Ici 0 from hu.1)).intervalIntegrable_of_Icc hs)).symm
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · exact hright_all z hz 0 le_rfl
    · have hint0 : IntervalIntegrable (fun u ↦ v (φ u z)) volume 0 t :=
        (hcont_d.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le
      have hct : ContinuousAt (fun u ↦ v (φ u z)) t :=
        hcont_d.continuousAt (Ici_mem_nhds ht_pos)
      have hsm : StronglyMeasurableAtFilter (fun u ↦ v (φ u z)) (𝓝 t) volume :=
        (hcont_d.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
      have hftc_int := intervalIntegral.integral_hasDerivAt_right hint0 hsm hct
      have hftc_d : HasDerivAt (fun s : ℝ ↦ φ 0 z + ∫ u in (0 : ℝ)..s, v (φ u z))
          (v (φ t z)) t := by
        simpa using hftc_int.const_add (φ 0 z)
      exact hftc_d.hasDerivWithinAt.congr (fun s hs ↦ by linear_combination hftc_eq s hs)
        (by linear_combination hftc_eq t ht_pos.le)
  refine ⟨-v, isInfinitesimalGeneratorOf_iff.mpr ⟨hφ, hv_diff.neg, ?_, ?_⟩⟩
  · intro z hz
    have hd0 := hderiv_all z hz 0 (le_refl 0)
    rw [hφ.zero_apply hz] at hd0
    have hsl := ((hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).neg
    refine hsl.congr' (eventually_nhdsWithin_of_forall fun s _ ↦ ?_)
    simp only [slope_def_module, sub_zero, hφ.zero_apply hz, Complex.real_smul, ofReal_inv]
    ring
  · intro z hz t ht
    simpa using hderiv_all z hz t ht

/-- A holomorphic vector field `G : ℂ → ℂ` is the **holomorphic velocity** of a semigroup `φ`
(`HasHolomorphicVelocity φ G`) if `-G` is the infinitesimal generator of `φ`, i.e.,
$\partial_t \varphi_t(z) = G(\varphi_t(z))$ for all `t ≥ 0` and `z ∈ ball 0 1`. -/
def HasHolomorphicVelocity (φ : ℝ → ℂ → ℂ) (G : ℂ → ℂ) : Prop :=
  IsInfinitesimalGeneratorOf (-G) φ

/-- Definitional characterization of `Complex.HasHolomorphicVelocity`. -/
@[simp, grind =]
theorem hasHolomorphicVelocity_iff {φ : ℝ → ℂ → ℂ} {G : ℂ → ℂ} :
    HasHolomorphicVelocity φ G ↔ IsInfinitesimalGeneratorOf (-G) φ := Iff.rfl

/-- Every `IsHolomorphicSemigroup` admits a holomorphic velocity `G`. -/
theorem IsHolomorphicSemigroup.exists_hasHolomorphicVelocity {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) :
    ∃ G : ℂ → ℂ, HasHolomorphicVelocity φ G := by
  obtain ⟨f, hf⟩ := hφ.exists_isInfinitesimalGeneratorOf
  exact ⟨-f, by simpa [hasHolomorphicVelocity_iff] using hf⟩

/-- Canonical holomorphic velocity field of a semigroup `φ` (equal to `0` if `φ` is not a
semigroup). -/
@[expose] noncomputable def semigroupVelocity (φ : ℝ → ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if h : IsHolomorphicSemigroup φ then Classical.choose h.exists_hasHolomorphicVelocity
    else 0

/-- Definitional formula for `Complex.semigroupVelocity`. -/
theorem semigroupVelocity_def (φ : ℝ → ℂ → ℂ) :
    semigroupVelocity φ =
      @dite (ℂ → ℂ) (IsHolomorphicSemigroup φ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists_hasHolomorphicVelocity) (fun _ ↦ 0) := rfl

/-- If `φ` is a holomorphic semigroup, `semigroupVelocity φ` is a holomorphic velocity of `φ`. -/
theorem IsHolomorphicSemigroup.hasHolomorphicVelocity_semigroupVelocity {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) :
    HasHolomorphicVelocity φ (semigroupVelocity φ) := by
  classical
  have heq : semigroupVelocity φ = Classical.choose hφ.exists_hasHolomorphicVelocity :=
    dite_eq_left_of_eq_true (eq_true hφ)
  rw [heq]
  exact Classical.choose_spec hφ.exists_hasHolomorphicVelocity

/-- Positive witness for `Complex.HasHolomorphicVelocity`: `-id` is the velocity of
`Complex.expNegSemigroup`. -/
theorem hasHolomorphicVelocity_expNegSemigroup :
    HasHolomorphicVelocity expNegSemigroup (-id) := by
  simpa [hasHolomorphicVelocity_iff] using isInfinitesimalGeneratorOf_id_expNegSemigroup

/-- Negative witness for `Complex.HasHolomorphicVelocity`: `id` is not a velocity of
`Complex.expNegSemigroup`. -/
theorem not_hasHolomorphicVelocity_expNegSemigroup_id :
    ¬ HasHolomorphicVelocity expNegSemigroup id := fun h ↦ by
  have heq := h.eqOn isInfinitesimalGeneratorOf_id_expNegSemigroup
    (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ ball 0 1)
  norm_num at heq

/-- Every map `φ t` (`t ≥ 0`) of a continuous holomorphic semigroup is injective (univalent) on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsHolomorphicSemigroup.injOn {φ : ℝ → ℂ → ℂ} (hφ : IsHolomorphicSemigroup φ)
    {t : ℝ} (ht : 0 ≤ t) : InjOn (φ t) (ball (0 : ℂ) 1) := by
  obtain ⟨f, hf⟩ := hφ.exists_isInfinitesimalGeneratorOf
  intro z₁ hz₁ z₂ hz₂ heq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [hφ.zero_apply hz₁, hφ.zero_apply hz₂] using heq
  have hcompact1 : IsCompact ((fun s : ℝ ↦ φ s z₁) '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn ((hf.continuousOn_t hz₁).mono Icc_subset_Ici_self)
  have hcompact2 : IsCompact ((fun s : ℝ ↦ φ s z₂) '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn ((hf.continuousOn_t hz₂).mono Icc_subset_Ici_self)
  have hcompact : IsCompact (((fun s : ℝ ↦ φ s z₁) '' Icc 0 t) ∪
      ((fun s : ℝ ↦ φ s z₂) '' Icc 0 t)) := hcompact1.union hcompact2
  have hsub_ball : (((fun s : ℝ ↦ φ s z₁) '' Icc 0 t) ∪
      ((fun s : ℝ ↦ φ s z₂) '' Icc 0 t)) ⊆ ball (0 : ℂ) 1 := by
    rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hφ.mapsTo hs.1 hz₁
    · exact hφ.mapsTo hs.1 hz₂
  obtain ⟨R, hR_lt1, hsubR⟩ : ∃ R < (1 : ℝ),
      (((fun s : ℝ ↦ φ s z₁) '' Icc 0 t) ∪ ((fun s : ℝ ↦ φ s z₂) '' Icc 0 t)) ⊆
        closedBall (0 : ℂ) R := by
    obtain ⟨w₀, hw₀, hmax⟩ := hcompact.exists_isMaxOn
      ⟨z₁, Or.inl ⟨0, ⟨le_rfl, ht⟩, hφ.zero_apply hz₁⟩⟩ continuous_norm.continuousOn
    refine ⟨(‖w₀‖ + 1) / 2, by linarith [mem_ball_zero_iff.mp (hsub_ball hw₀)], fun w hw ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hle : ‖w‖ ≤ ‖w₀‖ := hmax hw
    linarith [mem_ball_zero_iff.mp (hsub_ball hw₀)]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((hf.differentiableOn.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR_lt1))
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  let γ₁ : ℝ → ℂ := fun u ↦ φ (t - u) z₁
  let γ₂ : ℝ → ℂ := fun u ↦ φ (t - u) z₂
  have hγ₁_mem : ∀ u ∈ Icc (0 : ℝ) t, γ₁ u ∈ closedBall (0 : ℂ) R := fun u hu ↦
    hsubR (Or.inl ⟨t - u, ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩, rfl⟩)
  have hγ₂_mem : ∀ u ∈ Icc (0 : ℝ) t, γ₂ u ∈ closedBall (0 : ℂ) R := fun u hu ↦
    hsubR (Or.inr ⟨t - u, ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩, rfl⟩)
  have hγ₁_d : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt γ₁ (f (γ₁ u)) (Ici u) u := fun u hu ↦ by
    have hd := hf.hasDerivAt hz₁ (sub_pos.mpr hu.2)
    have hsub_d : HasDerivAt (fun s : ℝ ↦ t - s) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub t
    exact ((hd.scomp u hsub_d).congr_deriv (by simp [γ₁])).hasDerivWithinAt
  have hγ₂_d : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt γ₂ (f (γ₂ u)) (Ici u) u := fun u hu ↦ by
    have hd := hf.hasDerivAt hz₂ (sub_pos.mpr hu.2)
    have hsub_d : HasDerivAt (fun s : ℝ ↦ t - s) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub t
    exact ((hd.scomp u hsub_d).congr_deriv (by simp [γ₂])).hasDerivWithinAt
  have hlip_pos : LipschitzOnWith K f (closedBall (0 : ℂ) R) :=
    (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnNorm_deriv_le
      (fun w hw ↦ hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball hR_lt1 hw)))
      (fun w hw ↦ by exact_mod_cast (hM w hw).trans (le_max_left M 0))
  have hγ₁_cont : ContinuousOn γ₁ (Icc 0 t) :=
    (hf.continuousOn_t hz₁).comp (continuousOn_const.sub continuousOn_id)
      (fun u hu ↦ sub_nonneg.mpr hu.2)
  have hγ₂_cont : ContinuousOn γ₂ (Icc 0 t) :=
    (hf.continuousOn_t hz₂).comp (continuousOn_const.sub continuousOn_id)
      (fun u hu ↦ sub_nonneg.mpr hu.2)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ w ↦ f w)
    (s := fun _ ↦ closedBall (0 : ℂ) R) (K := K) (δ := 0) (fun _ _ ↦ hlip_pos)
    hγ₁_cont hγ₁_d (fun u hu ↦ hγ₁_mem u (Ico_subset_Icc_self hu))
    hγ₂_cont hγ₂_d (fun u hu ↦ hγ₂_mem u (Ico_subset_Icc_self hu))
    (by simp [γ₁, γ₂, heq]) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist
  have hγt := dist_le_zero.mp hdist
  simpa [γ₁, γ₂, hφ.zero_apply hz₁, hφ.zero_apply hz₂] using hγt

/-- A holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is **non-elliptic** if it has no
interior fixed point in `Metric.ball (0 : ℂ) 1` (every orbit moves at some `t > 0`). -/
def IsNonEllipticSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsHolomorphicSemigroup φ ∧ ∀ z ∈ ball (0 : ℂ) 1, ∃ t > (0 : ℝ), φ t z ≠ z

/-- Definitional characterization of `Complex.IsNonEllipticSemigroup`. -/
@[simp, grind =]
theorem isNonEllipticSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsNonEllipticSemigroup φ ↔
      IsHolomorphicSemigroup φ ∧ ∀ z ∈ ball (0 : ℂ) 1, ∃ t > (0 : ℝ), φ t z ≠ z := Iff.rfl

/-- Underlying `IsHolomorphicSemigroup` of an `IsNonEllipticSemigroup`. -/
theorem IsNonEllipticSemigroup.isHolomorphicSemigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) : IsHolomorphicSemigroup φ := hφ.1

/-- Negative witness for `Complex.IsNonEllipticSemigroup`: `expNegSemigroup` fixes `0 ∈ ball 0 1`,
so it is elliptic rather than non-elliptic. -/
theorem not_isNonEllipticSemigroup_expNegSemigroup :
    ¬ IsNonEllipticSemigroup expNegSemigroup := fun h ↦ by
  obtain ⟨t, _, hne⟩ := h.2 0 (mem_ball_self one_pos)
  exact hne (by simp [expNegSemigroup_apply])

end GeneratorExistence

/-! ### Section 2: Non-Elliptic Berkson–Porta Representation, Koenigs Map, and Koenigs Domains -/

section KoenigsMapAndDomain

/-- For a non-elliptic holomorphic semigroup `φ` with infinitesimal generator `f`, `f` vanishes
nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNonEllipticSemigroup.generator_ne_zero {φ : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hf : IsInfinitesimalGeneratorOf f φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f z ≠ 0 := fun h0 ↦ by
  obtain ⟨t, ht, hne⟩ := hφ.2 z hz
  exact hne (hf.apply_eq_of_map_eq_zero hz h0 ht.le)

/-- For a non-elliptic holomorphic semigroup `φ` with infinitesimal generator `f`, the
Berkson–Porta Denjoy–Wolff point `τ` lies on the unit circle `Metric.sphere (0 : ℂ) 1`, and the
Carathéodory factor `q` vanishes nowhere on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNonEllipticSemigroup.exists_boundary_hasBerksonPortaRepr {φ : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hf : IsInfinitesimalGeneratorOf f φ) :
    ∃ (τ : ℂ) (q : ℂ → ℂ), ‖τ‖ = 1 ∧ HasBerksonPortaRepr f τ q ∧
      ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
  obtain ⟨τ, q, hBP⟩ := hf.isInfinitesimalGenerator.exists_hasBerksonPortaRepr
  have hτ_norm : ‖τ‖ = 1 := by
    rcases (mem_closedBall_zero_iff.mp hBP.tau_mem_closedBall).lt_or_eq with hlt | heq
    · exfalso
      have hτ_ball : τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hfτ : f τ = 0 := by rw [hBP.apply_eq hτ_ball]; simp
      exact hφ.generator_ne_zero hf hτ_ball hfτ
    · exact heq
  refine ⟨τ, q, hτ_norm, hBP, fun z hz hq0 ↦ ?_⟩
  have hfz : f z = 0 := by rw [hBP.apply_eq hz, hq0, mul_zero]
  exact hφ.generator_ne_zero hf hz hfz

/-- For any holomorphic semigroup `φ`, `-semigroupVelocity φ` is the infinitesimal generator of
`φ`. -/
theorem IsHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity {φ : ℝ → ℂ → ℂ}
    (hφ : IsHolomorphicSemigroup φ) :
    IsInfinitesimalGeneratorOf (-semigroupVelocity φ) φ :=
  hφ.hasHolomorphicVelocity_semigroupVelocity

/-- Unique boundary Denjoy–Wolff point `denjoyWolffPt φ` of a non-elliptic semigroup `φ` (equal to
`1` if `φ` is not a non-elliptic semigroup). -/
@[expose] noncomputable def denjoyWolffPt (φ : ℝ → ℂ → ℂ) : ℂ := by
  classical
  exact if h : IsNonEllipticSemigroup φ then
    Classical.choose
      (h.exists_boundary_hasBerksonPortaRepr
        h.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity)
  else 1

/-- Definitional formula for `Complex.denjoyWolffPt`. -/
theorem denjoyWolffPt_def (φ : ℝ → ℂ → ℂ) :
    denjoyWolffPt φ =
      @dite ℂ (IsNonEllipticSemigroup φ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose
          (h.exists_boundary_hasBerksonPortaRepr
            h.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity))
        (fun _ ↦ 1) := rfl

/-- For every non-elliptic semigroup `φ`, `‖denjoyWolffPt φ‖ = 1` and `-semigroupVelocity φ` admits
a Berkson–Porta representation at `denjoyWolffPt φ` with nowhere-vanishing Carathéodory factor. -/
theorem IsNonEllipticSemigroup.denjoyWolffPt_spec {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    ‖denjoyWolffPt φ‖ = 1 ∧ ∃ q : ℂ → ℂ,
      HasBerksonPortaRepr (-semigroupVelocity φ) (denjoyWolffPt φ) q ∧
      ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
  classical
  have hex := hφ.exists_boundary_hasBerksonPortaRepr
    hφ.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have heq : denjoyWolffPt φ = Classical.choose hex :=
    dite_eq_left_of_eq_true (eq_true hφ)
  obtain ⟨q, h1, h2, h3⟩ := Classical.choose_spec hex
  exact ⟨heq ▸ h1, q, heq ▸ h2, h3⟩

/-- A map `h : ℂ → ℂ` is a **Koenigs function** (`IsKoenigsMap φ h`) for a semigroup `φ` on
`Metric.ball (0 : ℂ) 1` if `h` is holomorphic and injective on `ball 0 1` and intertwines `φ t`
with translation `w ↦ w + t` for every `t ≥ 0`. -/
def IsKoenigsMap (φ : ℝ → ℂ → ℂ) (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h (ball 0 1) ∧ InjOn h (ball 0 1) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, h (φ t z) = h z + (t : ℂ)

/-- Definitional characterization of `Complex.IsKoenigsMap`. -/
@[simp, grind =]
theorem isKoenigsMap_iff {φ : ℝ → ℂ → ℂ} {h : ℂ → ℂ} :
    IsKoenigsMap φ h ↔
      DifferentiableOn ℂ h (ball 0 1) ∧ InjOn h (ball 0 1) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, h (φ t z) = h z + (t : ℂ) := Iff.rfl

private lemma wedgeIntegral_inv_semigroupVelocity_injOn {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {τ : ℂ} {q : ℂ → ℂ}
    (hτ : ‖τ‖ = 1) (hf : IsInfinitesimalGeneratorOf (-semigroupVelocity φ) φ)
    (hBP : HasBerksonPortaRepr (-semigroupVelocity φ) τ q)
    (hq_ne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) :
    InjOn (fun z ↦ Complex.wedgeIntegral 0 z (fun u ↦ (semigroupVelocity φ u)⁻¹))
      (ball (0 : ℂ) 1) := by
  let g : ℂ → ℂ := fun u ↦ (semigroupVelocity φ u)⁻¹
  have hG_diff : DifferentiableOn ℂ (semigroupVelocity φ) (ball 0 1) := by
    simpa using hf.differentiableOn.neg
  have hG_ne : ∀ z ∈ ball (0 : ℂ) 1, semigroupVelocity φ z ≠ 0 := fun z hz h0 ↦
    hφ.generator_ne_zero hf hz (by simp [h0])
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hG_diff.inv hG_ne
  let h : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z g
  have hh_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt h (g z) z := fun _ hz ↦
    hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral hg_diff.continuousOn hz
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hτ_conj : τ * starRingEnd ℂ τ = 1 := by rw [mul_conj', hτ]; norm_num
  have hconj_τ : starRingEnd ℂ τ * τ = 1 := by rw [mul_comm]; exact hτ_conj
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  have hH_conv : Convex ℝ H := fun _ hw₁ _ hw₂ a b ha hb hab ↦ by
    simp only [H, Set.mem_ofPred_eq, add_re, Complex.real_smul, re_ofReal_mul] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; nlinarith
    · nlinarith
  let Cinv : ℂ → ℂ := fun w ↦ τ * ((w - 1) / (w + 1))
  have hCinv_mem : ∀ {w : ℂ}, 0 < w.re → Cinv w ∈ ball (0 : ℂ) 1 := fun {w} hw ↦ by
    rw [mem_ball_zero_iff]; dsimp only [Cinv]; rw [norm_mul, hτ, one_mul, norm_div]
    have hw1_pos : 0 < ‖w + 1‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    rw [div_lt_one hw1_pos, ← sq_lt_sq₀ (norm_nonneg _) hw1_pos.le]
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, sub_im, one_im, add_re, add_im]
    nlinarith
  have hCinv_deriv : ∀ {w : ℂ}, 0 < w.re → HasDerivAt Cinv (2 * τ / (w + 1) ^ 2) w :=
    fun {w} hw ↦ by
      have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      have hd := (((hasDerivAt_id' w).sub_const 1).div ((hasDerivAt_id' w).add_const 1)
        hw1).const_mul τ
      refine hd.congr_deriv ?_; field_simp [hw1]; ring
  have hG_formula : ∀ z ∈ ball (0 : ℂ) 1,
      semigroupVelocity φ z = τ * (1 - starRingEnd ℂ τ * z) ^ 2 * q z := fun z hz ↦ by
    have hbp := hBP.apply_eq hz
    have hneg : semigroupVelocity φ z = -((z - τ) * (1 - z * starRingEnd ℂ τ) * q z) := by
      simpa using congrArg Neg.neg hbp
    rw [hneg]
    calc -((z - τ) * (1 - z * starRingEnd ℂ τ) * q z)
        = -((z * (τ * starRingEnd ℂ τ) - τ) * (1 - z * starRingEnd ℂ τ) * q z) := by
            rw [hτ_conj, mul_one]
      _ = τ * (1 - starRingEnd ℂ τ * z) ^ 2 * q z := by ring
  have hhC_deriv : ∀ w ∈ H, HasDerivAt (h ∘ Cinv) ((2 * q (Cinv w))⁻¹) w := fun w hw ↦ by
    have hw_re : 0 < w.re := hw
    have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hmem := hCinv_mem hw_re
    have hcomp := (hh_deriv (Cinv w) hmem).comp w (hCinv_deriv hw_re)
    refine hcomp.congr_deriv ?_; dsimp only [g]; rw [hG_formula (Cinv w) hmem]
    have h1m : 1 - starRingEnd ℂ τ * Cinv w = 2 / (w + 1) := by
      dsimp only [Cinv]; rw [← mul_assoc, hconj_τ, one_mul]; field_simp [hw1]; ring
    rw [h1m]
    have hq_nz := hq_ne (Cinv w) hmem
    field_simp [hw1, hτ_ne, hq_nz]
  let C : ℂ → ℂ := fun z ↦ (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z)
  have hC_re : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → 0 < (C z).re := fun {z} hz ↦ by
    have hnorm : ‖starRingEnd ℂ τ * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj, hτ, one_mul]; exact mem_ball_zero_iff.mp hz
    have hden : 1 - starRingEnd ℂ τ * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      rw [← h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    set u := starRingEnd ℂ τ * z
    have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr hden
    have hre : (C z).re * Complex.normSq (1 - u) = 1 - ‖u‖ ^ 2 := by
      dsimp [C]
      have hmul : (1 + u) / (1 - u) * (1 - u) * starRingEnd ℂ (1 - u) =
          (1 + u) * starRingEnd ℂ (1 - u) := by field_simp [hden]
      have h1 : (1 + u) / (1 - u) * (Complex.normSq (1 - u) : ℂ) =
          (1 + u) * starRingEnd ℂ (1 - u) := by
        rw [← Complex.mul_conj (1 - u), ← mul_assoc]; exact hmul
      have hre1 := congrArg Complex.re h1
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre1
      rw [hre1, Complex.sq_norm]
      simp only [add_re, add_im, one_re, one_im, map_sub, map_one, conj_re, conj_im,
        sub_re, sub_im, normSq_apply]
      ring
    exact pos_of_mul_pos_left (by rw [hre]; nlinarith [norm_nonneg u]) hns_pos.le
  have hCinv_C : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → Cinv (C z) = z := fun {z} hz ↦ by
    have hnorm : ‖starRingEnd ℂ τ * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj, hτ, one_mul]; exact mem_ball_zero_iff.mp hz
    have hden : 1 - starRingEnd ℂ τ * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      rw [← h1, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    dsimp only [Cinv, C]
    have hadd : (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) + 1 =
        2 / (1 - starRingEnd ℂ τ * z) := by field_simp [hden]; ring
    have hsub : (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) - 1 =
        2 * starRingEnd ℂ τ * z / (1 - starRingEnd ℂ τ * z) := by field_simp [hden]; ring
    rw [hadd, hsub]
    calc τ * (2 * starRingEnd ℂ τ * z / (1 - starRingEnd ℂ τ * z) /
          (2 / (1 - starRingEnd ℂ τ * z)))
        = (τ * starRingEnd ℂ τ) * z *
            ((2 / (1 - starRingEnd ℂ τ * z)) / (2 / (1 - starRingEnd ℂ τ * z))) := by ring
      _ = z := by rw [hτ_conj, one_mul, div_self (div_ne_zero two_ne_zero hden), mul_one]
  have hhC_inj : InjOn (h ∘ Cinv) H := by
    rcases hBP.isCaratheodoryOnDisc.re_pos_or_eq_im_mul_I with hre_pos | ⟨b, hb⟩
    · exact hH_conv.injOn_of_re_mul_deriv_pos (1 : ℂ) fun w hw ↦ by
        rw [one_mul, (hhC_deriv w hw).deriv, RCLike.re_to_complex, inv_re]
        have hmem := hCinv_mem hw
        exact div_pos (by simpa using hre_pos (Cinv w) hmem)
          (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero (hq_ne (Cinv w) hmem)))
    · have hb_ne : b ≠ 0 := fun hb0 ↦ hq_ne 0 (mem_ball_self one_pos)
        (by rw [hb 0 (mem_ball_self one_pos), hb0]; simp)
      let c : ℂ := (2 * (b : ℂ) * I)⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr hb_ne)) I_ne_zero)
      have hconst_d : ∀ w ∈ H, HasDerivAt (fun u ↦ (h ∘ Cinv) u - c * u) 0 w := fun w hw ↦ by
        refine ((hhC_deriv w hw).sub ((hasDerivAt_id w).const_mul c)).congr_deriv ?_
        rw [hb (Cinv w) (hCinv_mem hw), mul_one]; dsimp [c]; ring
      have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
      intro w₁ hw₁ w₂ hw₂ heq
      have hdiff_zero : ((h ∘ Cinv) w₁ - c * w₁) = ((h ∘ Cinv) w₂ - c * w₂) :=
        hH_conv.is_const_of_fderivWithin_eq_zero
          (fun u hu ↦ (hconst_d u hu).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [((hconst_d u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
              (hH_open.uniqueDiffWithinAt hu)]
            simp) hw₁ hw₂
      rw [heq] at hdiff_zero
      exact mul_left_cancel₀ hc_ne (by linear_combination -hdiff_zero)
  intro z₁ hz₁ z₂ hz₂ heq
  have hCeq := hhC_inj (hC_re hz₁) (hC_re hz₂) (by
    simp only [Function.comp_apply, hCinv_C hz₁, hCinv_C hz₂]; exact heq)
  rw [← hCinv_C hz₁, ← hCinv_C hz₂, hCeq]

/-- **Existence of the Koenigs function** for any non-elliptic holomorphic semigroup `φ`: the
primitive `z ↦ Complex.wedgeIntegral 0 z (fun u ↦ (semigroupVelocity φ u)⁻¹)` is a Koenigs
function for `φ` vanishing at `0` and satisfying `deriv h z * semigroupVelocity φ z = 1`. -/
theorem IsNonEllipticSemigroup.exists_isKoenigsMap {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    ∃ h : ℂ → ℂ, IsKoenigsMap φ h ∧ h 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt h ((semigroupVelocity φ z)⁻¹) z := by
  have hf : IsInfinitesimalGeneratorOf (-semigroupVelocity φ) φ :=
    hφ.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  obtain ⟨τ, q, hτ, hBP, hq_ne⟩ := hφ.exists_boundary_hasBerksonPortaRepr hf
  have hG_diff : DifferentiableOn ℂ (semigroupVelocity φ) (ball 0 1) := by
    simpa using hf.differentiableOn.neg
  have hG_ne : ∀ z ∈ ball (0 : ℂ) 1, semigroupVelocity φ z ≠ 0 := fun z hz h0 ↦
    hφ.generator_ne_zero hf hz (by simp [h0])
  let g : ℂ → ℂ := fun u ↦ (semigroupVelocity φ u)⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hG_diff.inv hG_ne
  let h : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z g
  have hh_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt h (g z) z := fun _ hz ↦
    hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral hg_diff.continuousOn hz
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := fun z hz ↦
    (hh_deriv z hz).differentiableAt.differentiableWithinAt
  have hh0 : h 0 = 0 := by simp [h, Complex.wedgeIntegral]
  have hh_flow : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, h (φ t z) = h z + (t : ℂ) := by
    intro t ht z hz
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hφ.1.zero_apply hz]
    · let F : ℝ → ℂ := fun s ↦ h (φ s z) - (s : ℂ)
      have hF_cont : ContinuousOn F (Icc 0 t) :=
        (hh_diff.continuousOn.comp ((hf.continuousOn_t hz).mono Icc_subset_Ici_self)
          fun s hs ↦ hφ.1.mapsTo hs.1 hz).sub continuous_ofReal.continuousOn
      have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivWithinAt F 0 (Ioi s) s := fun s hs ↦ by
        have hφ_d : HasDerivAt (fun u : ℝ ↦ φ u z) (semigroupVelocity φ (φ s z)) s := by
          simpa using hf.hasDerivAt hz hs.1
        have hh_d := (hh_deriv (φ s z) (hφ.1.mapsTo hs.1.le hz)).scomp s hφ_d
        refine ((hh_d.sub (hasDerivAt_id s).ofReal_comp).congr_deriv ?_).hasDerivWithinAt
        rw [smul_eq_mul]; dsimp only [g]
        rw [mul_inv_cancel₀ (hG_ne (φ s z) (hφ.1.mapsTo hs.1.le hz))]; simp
      have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rwa [uIcc_of_le ht] : ContinuousOn F (uIcc 0 t))
        (fun s hs ↦ by rw [min_eq_left ht, max_eq_right ht] at hs; exact hF_deriv s hs)
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hsub
      have hFt : F t = F 0 := sub_eq_zero.mp hsub.symm
      dsimp only [F] at hFt
      rw [hφ.1.zero_apply hz, ofReal_zero, sub_zero] at hFt
      exact eq_add_of_sub_eq hFt
  exact ⟨h, ⟨hh_diff, wedgeIntegral_inv_semigroupVelocity_injOn hφ hτ hf hBP hq_ne, hh_flow⟩,
    hh0, hh_deriv⟩

/-- Canonical Koenigs function `koenigsMap φ` of a non-elliptic semigroup `φ` normalized by
`koenigsMap φ 0 = 0` (defined as the wedge primitive of `(semigroupVelocity φ)⁻¹`). -/
@[expose] noncomputable def koenigsMap (φ : ℝ → ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.wedgeIntegral 0 z (fun u ↦ (semigroupVelocity φ u)⁻¹)

/-- Definitional formula for `Complex.koenigsMap`. -/
theorem koenigsMap_def (φ : ℝ → ℂ → ℂ) (z : ℂ) :
    koenigsMap φ z = Complex.wedgeIntegral 0 z (fun u ↦ (semigroupVelocity φ u)⁻¹) := rfl

/-- `koenigsMap φ` vanishes at `0`. -/
@[simp, grind =]
theorem koenigsMap_zero (φ : ℝ → ℂ → ℂ) : koenigsMap φ 0 = 0 := by
  simp [koenigsMap_def, Complex.wedgeIntegral]

/-- For a non-elliptic semigroup `φ`, `koenigsMap φ` is a Koenigs function satisfying
`HasDerivAt (koenigsMap φ) ((semigroupVelocity φ z)⁻¹) z` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNonEllipticSemigroup.isKoenigsMap_koenigsMap {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    IsKoenigsMap φ (koenigsMap φ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (koenigsMap φ) ((semigroupVelocity φ z)⁻¹) z := by
  obtain ⟨h, hh, hh0, hhd⟩ := hφ.exists_isKoenigsMap
  have hdiff_k : DifferentiableOn ℂ (koenigsMap φ) (ball 0 1) := by
    have hf := hφ.1.isInfinitesimalGeneratorOf_neg_semigroupVelocity
    have hG_diff : DifferentiableOn ℂ (semigroupVelocity φ) (ball 0 1) := by
      simpa using hf.differentiableOn.neg
    have hG_ne : ∀ z ∈ ball (0 : ℂ) 1, semigroupVelocity φ z ≠ 0 := fun z hz h0 ↦
      hφ.generator_ne_zero hf hz (by simp [h0])
    have hg_diff := hG_diff.inv hG_ne
    exact fun z hz ↦ (hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral
      hg_diff.continuousOn hz).differentiableAt.differentiableWithinAt
  have hd_k : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (koenigsMap φ) ((semigroupVelocity φ z)⁻¹) z := by
    have hf := hφ.1.isInfinitesimalGeneratorOf_neg_semigroupVelocity
    have hG_diff : DifferentiableOn ℂ (semigroupVelocity φ) (ball 0 1) := by
      simpa using hf.differentiableOn.neg
    have hG_ne : ∀ z ∈ ball (0 : ℂ) 1, semigroupVelocity φ z ≠ 0 := fun z hz h0 ↦
      hφ.generator_ne_zero hf hz (by simp [h0])
    have hg_diff := hG_diff.inv hG_ne
    exact fun z hz ↦ hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral hg_diff.continuousOn hz
  have heq : EqOn (koenigsMap φ) h (ball 0 1) := by
    intro z hz
    have hzero : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt (fun w ↦ koenigsMap φ w - h w) 0 u :=
      fun u hu ↦ ((hd_k u hu).sub (hhd u hu)).congr_deriv (sub_self _)
    have hconst := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [((hzero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hu)]
        simp) hz (mem_ball_self one_pos)
    simpa [koenigsMap_zero, hh0, sub_eq_zero] using hconst
  refine ⟨⟨hdiff_k, hh.2.1.congr heq.symm, fun t ht z hz ↦ ?_⟩, hd_k⟩
  rw [heq (hφ.1.mapsTo ht hz), heq hz, hh.2.2 t ht z hz]

/-- **Uniqueness of the Koenigs function up to an additive constant**: any two Koenigs functions
`h₁, h₂` of a non-elliptic semigroup `φ` satisfy `h₂ z = h₁ z + c` on `Metric.ball (0 : ℂ) 1` for
`c = h₂ 0 - h₁ 0`. -/
theorem IsKoenigsMap.exists_add_const_of_isNonEllipticSemigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : IsKoenigsMap φ h₁) (hh₂ : IsKoenigsMap φ h₂) :
    ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, h₂ z = h₁ z + c := by
  have hf := hφ.1.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hderiv_eq : ∀ {h : ℂ → ℂ}, IsKoenigsMap φ h → ∀ z ∈ ball (0 : ℂ) 1,
      deriv h z = (semigroupVelocity φ z)⁻¹ := by
    intro h hh z hz
    have hφ0 : HasDerivWithinAt (fun t : ℝ ↦ φ t z) (semigroupVelocity φ z) (Ici 0) 0 := by
      simpa [hφ.1.zero_apply hz] using hf.hasDerivWithinAt hz (le_refl 0)
    have hh_at : HasDerivAt h (deriv h z) (φ 0 z) := by
      rw [hφ.1.zero_apply hz]
      exact (hh.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ h (φ t z))
        (deriv h z * semigroupVelocity φ z) (Ici 0) 0 := by
      have hc := hh_at.scomp_hasDerivWithinAt 0 hφ0
      rw [smul_eq_mul, mul_comm] at hc
      exact hc.congr (fun _ _ ↦ rfl) rfl
    have hrhs : HasDerivWithinAt (fun t : ℝ ↦ h z + (t : ℂ)) 1 (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (h z)).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ h (φ t z)) 1 (Ici 0) 0 :=
      hrhs.congr (fun t ht ↦ hh.2.2 t ht z hz) (by simp [hφ.1.zero_apply hz])
    have hsub_nhds : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩
    have hmul_eq : deriv h z * semigroupVelocity φ z = 1 :=
      tendsto_nhds_unique
        ((hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub_nhds))
        ((hasDerivWithinAt_iff_tendsto_slope.mp h1).mono_left (nhdsWithin_mono 0 hsub_nhds))
    exact eq_inv_of_mul_eq_one_left hmul_eq
  refine ⟨h₂ 0 - h₁ 0, fun z hz ↦ ?_⟩
  have hzero : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt (fun w ↦ h₂ w - h₁ w) 0 u := fun u hu ↦ by
    have hd₁ := (hh₁.1.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have hd₂ := (hh₂.1.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    exact (hd₂.sub hd₁).congr_deriv (by rw [hderiv_eq hh₂ u hu, hderiv_eq hh₁ u hu, sub_self])
  have hconst : h₂ z - h₁ z = h₂ 0 - h₁ 0 :=
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [((hzero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hu)]
        simp) hz (mem_ball_self one_pos)
  linear_combination hconst

/-- Canonical **Koenigs domain** `koenigsDomain φ = koenigsMap φ '' Metric.ball (0 : ℂ) 1` of a
non-elliptic semigroup `φ`. -/
@[expose] noncomputable def koenigsDomain (φ : ℝ → ℂ → ℂ) : Set ℂ :=
  koenigsMap φ '' ball (0 : ℂ) 1

/-- Definitional formula for `Complex.koenigsDomain`. -/
theorem koenigsDomain_def (φ : ℝ → ℂ → ℂ) :
    koenigsDomain φ = koenigsMap φ '' ball (0 : ℂ) 1 := rfl

/-- A subset `Ω ⊆ ℂ` is a **Koenigs domain** (`IsKoenigsDomain Ω`) if `Ω` is open, nonempty,
simply connected, not all of `ℂ`, and **starlike at infinity** (`w + t ∈ Ω` for all `w ∈ Ω` and
`t ≥ 0`). -/
def IsKoenigsDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ IsSimplyConnected Ω ∧ Ω ≠ univ ∧
    ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω

/-- Definitional characterization of `Complex.IsKoenigsDomain`. -/
@[simp, grind =]
theorem isKoenigsDomain_iff {Ω : Set ℂ} :
    IsKoenigsDomain Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ IsSimplyConnected Ω ∧ Ω ≠ univ ∧
        ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω := Iff.rfl

/-- For every non-elliptic semigroup `φ` and Koenigs function `h`, the image `h '' ball 0 1` is a
Koenigs domain. -/
theorem IsKoenigsMap.isKoenigsDomain_image {φ : ℝ → ℂ → ℂ} {h : ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hh : IsKoenigsMap φ h) :
    IsKoenigsDomain (h '' ball (0 : ℂ) 1) := by
  have hsc_ball : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  refine ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hh.1 hh.2.1,
    ⟨h 0, 0, mem_ball_self one_pos, rfl⟩,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc_ball hh.1 hh.2.1,
    ?_, ?_⟩
  · intro huniv
    let ψ : ℂ → ℂ := Function.invFunOn h (ball 0 1)
    have hψ_diff : Differentiable ℂ ψ := by
      rw [← differentiableOn_univ, ← huniv]
      exact hh.1.invFunOn isOpen_ball hh.2.1
    have hψ_bdd : Bornology.IsBounded (range ψ) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ h '' ball (0 : ℂ) 1 := huniv ▸ mem_univ w
      exact (mem_ball_zero_iff.mp (Function.invFunOn_mem hw)).le
    have hc : ∀ w : ℂ, ψ w = ψ 0 := fun w ↦ hψ_diff.apply_eq_apply_of_bounded hψ_bdd w 0
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have heq0 : ψ (h 0) = 0 := hh.2.1.leftInvOn_invFunOn h0
    have heq1 : ψ (h (1 / 2)) = 1 / 2 := hh.2.1.leftInvOn_invFunOn hhalf
    have hbad : (0 : ℂ) = 1 / 2 :=
      heq0.symm.trans ((hc (h 0)).trans ((hc (h (1 / 2))).symm.trans heq1))
    norm_num at hbad
  · rintro _ ⟨z, hz, rfl⟩ t ht
    exact ⟨φ t z, hφ.1.mapsTo ht hz, hh.2.2 t ht z hz⟩

/-- For every non-elliptic semigroup `φ`, `koenigsDomain φ` is a Koenigs domain containing `0`. -/
theorem IsNonEllipticSemigroup.isKoenigsDomain_koenigsDomain {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    IsKoenigsDomain (koenigsDomain φ) ∧ (0 : ℂ) ∈ koenigsDomain φ :=
  ⟨hφ.isKoenigsMap_koenigsMap.1.isKoenigsDomain_image hφ,
    ⟨0, mem_ball_self one_pos, koenigsMap_zero φ⟩⟩

/-- **Riemann-mapping converse for Koenigs domains**: every Koenigs domain `Ω` is the Koenigs
image `h '' ball 0 1` of a non-elliptic holomorphic semigroup `φ` with Koenigs function `h`
mapping `0` to any prescribed basepoint `w₀ ∈ Ω`. -/
theorem IsKoenigsDomain.exists_semigroup_of_mem {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) :
    ∃ (φ : ℝ → ℂ → ℂ) (h : ℂ → ℂ),
      IsNonEllipticSemigroup φ ∧ IsKoenigsMap φ h ∧ h 0 = w₀ ∧ h '' ball (0 : ℂ) 1 = Ω := by
  obtain ⟨hΩo, _, hΩsc, hΩne, hstar⟩ := hΩ
  obtain ⟨g₀, hg₀_bij, hg₀_diff, _⟩ := TauCeti.riemannMapping hΩo hΩsc hΩne
  set a : ℂ := g₀ w₀
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (hg₀_bij.mapsTo hw₀)
  let M : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  let Minv : ℂ → ℂ := fun z ↦ (z - (-a)) / (1 - starRingEnd ℂ (-a) * z)
  have hM_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hMinv_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
    (a := -a) (by simpa using ha_lt)
  have hM_left : LeftInvOn Minv M (ball 0 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hM_right : LeftInvOn M Minv (ball 0 1) := fun w hw ↦ by
    simpa [M, Minv, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a) (by simpa using ha_lt) hw
  have hM_bij : BijOn M (ball 0 1) (ball 0 1) :=
    ⟨hM_maps, hM_left.injOn, fun w hw ↦ ⟨Minv w, hMinv_maps hw, hM_right hw⟩⟩
  have hM_diff : DifferentiableOn ℂ M (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  let g : ℂ → ℂ := M ∘ g₀
  have hg_bij : BijOn g Ω (ball 0 1) := hM_bij.comp hg₀_bij
  have hg_diff : DifferentiableOn ℂ g Ω := hM_diff.comp hg₀_diff hg₀_bij.mapsTo
  have hgw₀ : g w₀ = 0 := by simp [g, M, a]
  let h : ℂ → ℂ := Function.invFunOn g Ω
  have hh_bij : BijOn h (ball 0 1) Ω := by
    refine ⟨fun z hz ↦ Function.invFunOn_mem (hg_bij.surjOn hz), ?_, fun w hw ↦ ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 : g (h z₁) = z₁ := Function.invFunOn_eq (hg_bij.surjOn hz₁)
      have h2 : g (h z₂) = z₂ := Function.invFunOn_eq (hg_bij.surjOn hz₂)
      rw [← h1, ← h2, heq]
    · exact ⟨g w, hg_bij.mapsTo hw, hg_bij.injOn.leftInvOn_invFunOn hw⟩
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := by
    simpa [hg_bij.image_eq] using hg_diff.invFunOn hΩo hg_bij.injOn
  have hh0 : h 0 = w₀ := by
    rw [← hgw₀]; exact hg_bij.injOn.leftInvOn_invFunOn hw₀
  let φ : ℝ → ℂ → ℂ := fun t z ↦ g (h z + (t : ℂ))
  have hφ_maps : ∀ t : ℝ, 0 ≤ t → MapsTo (φ t) (ball 0 1) (ball 0 1) := fun t ht z hz ↦
    hg_bij.mapsTo (hstar (h z) (hh_bij.mapsTo hz) t ht)
  have hφ_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (φ t) (ball 0 1) := fun t ht ↦
    hg_diff.comp (hh_diff.add (differentiableOn_const _))
      fun z hz ↦ hstar (h z) (hh_bij.mapsTo hz) t ht
  have hφ_zero : ∀ z ∈ ball (0 : ℂ) 1, φ 0 z = z := fun z hz ↦ by
    dsimp [φ]; simp only [add_zero]
    exact Function.invFunOn_eq (hg_bij.surjOn hz)
  have hφ_flow : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, h (φ t z) = h z + (t : ℂ) :=
    fun t ht z hz ↦ hg_bij.injOn.leftInvOn_invFunOn (hstar (h z) (hh_bij.mapsTo hz) t ht)
  have hφ_add : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → EqOn (φ (t + s)) (φ t ∘ φ s) (ball 0 1) :=
    fun t ht s hs z hz ↦ by
      dsimp only [φ, Function.comp_apply]
      rw [hφ_flow s hs z hz, ofReal_add]
      congr 1; ring
  have hφ_unif : TendstoLocallyUniformlyOn φ id (𝓝[≥] 0) (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_cpt
    have hhK_cpt : IsCompact (h '' K) :=
      hK_cpt.image_of_continuousOn (hh_diff.continuousOn.mono hK_sub)
    have hhK_sub : h '' K ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩
      exact hh_bij.mapsTo (hK_sub hz)
    obtain ⟨δ, hδ_pos, hthick⟩ := hhK_cpt.exists_thickening_subset_open hΩo hhK_sub
    set Lset : Set ℂ := Metric.cthickening (δ / 2) (h '' K)
    have hL_cpt : IsCompact Lset := hhK_cpt.cthickening
    have hL_sub : Lset ⊆ Ω :=
      (Metric.cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) (h '' K)).trans hthick
    have hg_uc : UniformContinuousOn g Lset := hL_cpt.uniformContinuousOn_of_continuous
      (hg_diff.continuousOn.mono hL_sub)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hη_pos (half_pos hδ_pos))),
      self_mem_nhdsWithin] with t ht_ball ht0 z hzK
    have ht_lt_η : t < η := by
      have h1 : |t| < min η (δ / 2) := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
      rw [abs_of_nonneg ht0] at h1
      exact h1.trans_le (min_le_left _ _)
    have ht_lt_δ : t ≤ δ / 2 := by
      have h1 : |t| < min η (δ / 2) := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
      rw [abs_of_nonneg ht0] at h1
      exact (h1.trans_le (min_le_right _ _)).le
    have hhz_L : h z ∈ Lset := Metric.self_subset_cthickening _ (mem_image_of_mem h hzK)
    have hhz_t_L : h z + (t : ℂ) ∈ Lset := by
      exact Metric.mem_cthickening_of_dist_le (h z + (t : ℂ)) (h z) (δ / 2) (h '' K)
        (mem_image_of_mem h hzK) (by
          rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0]
          exact ht_lt_δ)
    have hz_id : id z = g (h z) := (Function.invFunOn_eq (hg_bij.surjOn (hK_sub hzK))).symm
    rw [hz_id]
    exact hη (h z) hhz_L (h z + (t : ℂ)) hhz_t_L (by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact ht_lt_η)
  have hsemi : IsHolomorphicSemigroup φ :=
    isHolomorphicSemigroup_iff.mpr
      ⟨fun t ht ↦ ⟨hφ_diff t ht, hφ_maps t ht⟩, hφ_zero, hφ_add, hφ_unif⟩
  have hnonell : IsNonEllipticSemigroup φ := ⟨hsemi, fun z hz ↦ ⟨1, one_pos, fun heq ↦ by
    have h1 := hφ_flow 1 zero_le_one z hz
    rw [heq, ofReal_one] at h1
    have : (1 : ℂ) = 0 := by linear_combination -h1
    exact one_ne_zero this⟩⟩
  exact ⟨φ, h, hnonell, ⟨hh_diff, hh_bij.injOn, hφ_flow⟩, hh0, hh_bij.image_eq⟩

/-- Every Koenigs domain `Ω` arises from some non-elliptic holomorphic semigroup on `ball 0 1`. -/
theorem IsKoenigsDomain.exists_semigroup {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω) :
    ∃ (φ : ℝ → ℂ → ℂ) (h : ℂ → ℂ),
      IsNonEllipticSemigroup φ ∧ IsKoenigsMap φ h ∧ h '' ball (0 : ℂ) 1 = Ω := by
  obtain ⟨w₀, hw₀⟩ := hΩ.2.1
  obtain ⟨φ, h, hφ, hh, _, himg⟩ := hΩ.exists_semigroup_of_mem hw₀
  exact ⟨φ, h, hφ, hh, himg⟩

/-- Positive witness for `Complex.IsKoenigsDomain`: the open right half-plane `{w : ℂ | 0 < w.re}`
is a Koenigs domain. -/
theorem isKoenigsDomain_rightHalfPlane : IsKoenigsDomain {w : ℂ | 0 < w.re} := by
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := fun _ hw₁ _ hw₂ a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, re_ofReal_mul] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; nlinarith
    · nlinarith
  have hsc : IsSimplyConnected {w : ℂ | 0 < w.re} := by
    have : ContractibleSpace {w : ℂ | 0 < w.re} :=
      Convex.contractibleSpace hconv ⟨1, by simp⟩
    exact SimplyConnectedSpace.ofContractible _
  refine ⟨isOpen_lt continuous_const Complex.continuous_re, ⟨1, by simp⟩, hsc, ?_, ?_⟩
  · intro huniv
    have hmem : (-1 : ℂ) ∈ {w : ℂ | 0 < w.re} := huniv ▸ mem_univ (-1)
    simp only [Set.mem_ofPred_eq, neg_re, one_re] at hmem
    linarith
  · intro w hw t ht
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re] at hw ⊢
    linarith

/-- Negative witness for `Complex.IsKoenigsDomain`: `Metric.ball (0 : ℂ) 1` is bounded and hence
not starlike at infinity, so it is not a Koenigs domain. -/
theorem not_isKoenigsDomain_ball : ¬ IsKoenigsDomain (ball (0 : ℂ) 1) := fun h ↦ by
  have hmem := h.2.2.2.2 0 (mem_ball_self one_pos) 2 (by norm_num)
  rw [zero_add, mem_ball_zero_iff] at hmem
  norm_num at hmem

/-- Positive witness for `Complex.IsNonEllipticSemigroup`: there exists a non-elliptic holomorphic
semigroup on `Metric.ball (0 : ℂ) 1` (e.g., the right-half-plane translation semigroup). -/
theorem exists_isNonEllipticSemigroup : ∃ φ : ℝ → ℂ → ℂ, IsNonEllipticSemigroup φ := by
  obtain ⟨φ, _, hφ, _, _⟩ := isKoenigsDomain_rightHalfPlane.exists_semigroup
  exact ⟨φ, hφ⟩

end KoenigsMapAndDomain

end Complex
