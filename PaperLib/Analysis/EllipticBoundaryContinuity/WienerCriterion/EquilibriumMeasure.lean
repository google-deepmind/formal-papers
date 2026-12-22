/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.GreenBounds

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Equilibrium Measures and Continuous Capacitary Potentials

For every dimension $n \ge 3$, center $x_0 \in \mathbb{R}^n$, radii $0 < r < R$, and compact set
$K \subseteq \overline{B}_r(x_0)$, this module constructs a regular Borel equilibrium measure
$\mu_0$ supported on $K$ via Banach--Alaoglu and Riesz--Markov--Kakutani, develops Newtonian
potentials (`extendedNewtonianPotential`, `newtonianPotential`), proves the Evans--Vasilesco
continuity principle (`continuous_newtonianPotential_of_continuousOn`) and off-support
harmonicity (`harmonicOnNhd_newtonianPotential_compl`), and obtains a globally continuous
capacitary potential harmonic on $K^c$ with sharp capacity lower bounds on
$\overline{B}_{r_1}(x_0)$ and quantitative decay outside $B_{r_2}(x_0)$ whenever
$3r + 2r_1 \le r_2$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace MeasureTheory InnerProductSpace
  CompactlySupportedContinuousMap
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology CompactlySupported

namespace PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion
open TauCeti TauCeti.Wiener

section Definitions
/-- Extended-nonnegative Newtonian potential `∫⁻ y, ENNReal.ofReal (newtonianKernel n (x - y)) ∂μ`
of a measure `μ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def extendedNewtonianPotential (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (newtonianKernel n (x - y)) ∂μ

/-- Real-valued Newtonian potential `(extendedNewtonianPotential n μ x).toReal` of a measure `μ`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def newtonianPotential (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (extendedNewtonianPotential n μ x).toReal

/-- Unfolding identity for `extendedNewtonianPotential`. -/
theorem extendedNewtonianPotential_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    extendedNewtonianPotential n μ x =
      ∫⁻ y, ENNReal.ofReal (newtonianKernel n (x - y)) ∂μ :=
  rfl

/-- Unfolding identity for `newtonianPotential`. -/
theorem newtonianPotential_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonianPotential n μ x = (extendedNewtonianPotential n μ x).toReal :=
  rfl

/-- Nonnegativity of `newtonianPotential`. -/
theorem newtonianPotential_nonneg (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ newtonianPotential n μ x := ENNReal.toReal_nonneg
end Definitions

section InternalCore
variable {m : ℕ}
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin (m + 3))
private abbrev capV (m : ℕ) := dirichletCapacity (volume : Measure (ESp m))
private lemma rpow_exp_eq (m : ℕ) : 2 - ((m + 3 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
private lemma rpow_exp_nonpos (m : ℕ) : 2 - ((m + 3 : ℕ) : ℝ) ≤ 0 :=
  by rw [rpow_exp_eq]; exact neg_nonpos.mpr (Nat.cast_nonneg _)

private lemma newtonianKernel_le_two_pow_mul {x p y : ESp m}
    (hyp : y ≠ p) (hxp : ‖x - p‖ ≤ ‖x - y‖) :
    newtonianKernel (m + 3) (x - y) ≤ (2 : ℝ) ^ (m + 1) * newtonianKernel (m + 3) (p - y) := by
  have hpy : ‖p - y‖ ≤ 2 * ‖x - y‖ := by
    have htri := norm_add_le (p - x) (x - y); rw [sub_add_sub_cancel, norm_sub_rev p x] at htri
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hyp.symm))
    hpy (rpow_exp_nonpos m)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _), rpow_exp_eq, Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  rw [newtonianKernel_eq_newtonConst_mul, newtonianKernel_eq_newtonConst_mul, rpow_exp_eq]
  have := newtonConst_pos m; nlinarith

/-! ### Section 1: Continuous Functional Extension and Truncated Green Kernel Bound -/

private def retractBallFun (m : ℕ) (ρ : ℝ) (x : ESp m) : ESp m := (ρ / max ρ ‖x‖) • x

private lemma retractBallFun_mem {ρ : ℝ} (hρ : 0 < ρ) (x : ESp m) :
    retractBallFun m ρ x ∈ closedBall (0 : ESp m) ρ := by
  have hpos : 0 < max ρ ‖x‖ := lt_of_lt_of_le hρ (le_max_left _ _)
  rw [mem_closedBall_zero_iff, retractBallFun, norm_smul,
    Real.norm_of_nonneg (div_nonneg hρ.le hpos.le), div_mul_eq_mul_div, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

private lemma retractBallFun_eq_self {ρ : ℝ} (hρ : 0 < ρ) {x : ESp m}
    (hx : x ∈ closedBall (0 : ESp m) ρ) : retractBallFun m ρ x = x := by
  simp only [retractBallFun, max_eq_left (mem_closedBall_zero_iff.mp hx), div_self hρ.ne', one_smul]

private def retractBall (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : C(ESp m, closedBall (0 : ESp m) ρ) :=
  ⟨fun x => ⟨retractBallFun m ρ x, retractBallFun_mem hρ x⟩,
    ((continuous_const.div (continuous_const.max continuous_norm) fun x =>
      (lt_of_lt_of_le hρ (le_max_left _ ‖x‖)).ne').smul continuous_id).subtype_mk _⟩

private lemma exists_testFunction_approx_closedBall {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : C(closedBall (0 : ESp m) ρ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(unitBallOpen m, ℝ),
      ∀ x (hx : x ∈ closedBall (0 : ESp m) ρ), |φ x - f ⟨x, hx⟩| ≤ ε := by
  set ρ₁ : ℝ := (1 + ρ) / 2; set δ : ℝ := (1 - ρ) / 4
  have hρρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨χ, -, hχ1, hχsupp⟩ := TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBall (0 : ESp m) ρ)
    ((isOpen_ball (x := (0 : ESp m)) (ε := ρ₁)).mem_nhdsSet.mpr (closedBall_subset_ball hρρ₁))
    (closedBall_subset_ball hρ1)
  have hg_supp : tsupport (fun x => χ x * f (retractBall m hρ0 x)) ⊆ closedBall (0 : ESp m) ρ₁ :=
    closure_minimal (fun x hx =>
      ball_subset_closedBall (hχsupp (subset_tsupport _ (left_ne_zero_of_mul hx))))
      isClosed_closedBall
  have hthick : cthickening δ (closedBall (0 : ESp m) ρ₁) ⊆
      (unitBallOpen m : Set (ESp m)) := fun y hy => by
    have hinf := ENNReal.toReal_le_of_le_ofReal hδ.le (Metric.mem_cthickening_iff.mp hy)
    obtain ⟨z, hz, hdist⟩ := (isCompact_closedBall (0 : ESp m) ρ₁).exists_infDist_eq_dist
      (nonempty_closedBall.mpr (by linarith)) y
    have hyn : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (y - z) z
    have hyz : ‖y - z‖ ≤ δ := by rw [← dist_eq_norm, ← hdist]; exact hinf
    have hsum : δ + ρ₁ < 1 := by dsimp [δ, ρ₁]; linarith
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz])
  obtain ⟨φ, -, hφ⟩ := (χ.contDiff.continuous.mul
    (f.continuous.comp (retractBall m hρ0).continuous)).exists_testFunction_dist_le
    (isCompact_closedBall (0 : ESp m) ρ₁) hg_supp hδ hthick hε
  refine ⟨φ, fun x hx => ?_⟩
  have hgx : χ x * f (retractBall m hρ0 x) = f ⟨x, hx⟩ := by
    change χ x * f ⟨retractBallFun m ρ x, retractBallFun_mem hρ0 x⟩ = f ⟨x, hx⟩
    rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 x hx), one_mul]
    exact congrArg f (Subtype.ext (retractBallFun_eq_self hρ0 hx))
  simpa [Real.dist_eq, hgx] using hφ x

private def restrictClosedBall (ρ : ℝ) (φ : 𝓓(unitBallOpen m, ℝ)) :
    C(closedBall (0 : ESp m) ρ, ℝ) :=
  ⟨fun x => φ x.val, φ.contDiff.continuous.comp continuous_subtypeVal⟩

private lemma exists_strongDual_equil {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {s : Finset (ESp m × ℝ)} (hs : isFiniteClosedBallUnionIn s (ball 0 ρ))
    (D : CapacitaryPotential m s) :
    ∃ Λ : StrongDual ℝ C(closedBall (0 : ESp m) ρ, ℝ),
      ‖Λ‖ ≤ (capV m (closedBallUnion s) (unitBallOpen m)).toReal ∧
      (∀ φ : 𝓓(unitBallOpen m, ℝ), Λ (restrictClosedBall ρ φ) = D.equilFun φ) ∧
      (∀ f g : C(closedBall (0 : ESp m) ρ, ℝ),
        (∀ x (hx : x ∈ closedBall (0 : ESp m) ρ), x ∈ closedBallUnion s →
          f ⟨x, hx⟩ ≤ g ⟨x, hx⟩) → Λ f ≤ Λ g) ∧
      Λ 1 = (capV m (closedBallUnion s) (unitBallOpen m)).toReal := by
  have hs1 : isFiniteClosedBallUnionIn s (ball 0 1) :=
    fun p hp => ⟨(hs p hp).1, (hs p hp).2.trans (ball_subset_ball hρ1.le)⟩
  have hF_Bρ : closedBallUnion s ⊆ closedBall (0 : ESp m) ρ :=
    (closedBallUnion_subset hs).trans ball_subset_closedBall
  set capF : ℝ := (capV m (closedBallUnion s) (unitBallOpen m)).toReal
  have hbound_diff : ∀ {φ ψ : 𝓓(unitBallOpen m, ℝ)} {δ : ℝ},
      (∀ x ∈ closedBallUnion s, |φ x - ψ x| ≤ δ) → |D.equilFun φ - D.equilFun ψ| ≤ δ * capF := by
    intro φ ψ δ hδ
    have hb := D.equilFun_bounds_of_on hs1 (ψ := φ - ψ) (a := -δ) (b := δ) fun x hx => by
      simpa using abs_le.mp (hδ x hx)
    rw [D.equilFun_sub] at hb; exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  have hinv_t : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose approx happrox using fun (f : C(closedBall (0 : ESp m) ρ, ℝ)) (n : ℕ) =>
    exists_testFunction_approx_closedBall hρ0 hρ1 f (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  have hex_seq : ∀ f : C(closedBall (0 : ESp m) ρ, ℝ), ∃ L : ℝ, ∀ (φ : 𝓓(unitBallOpen m, ℝ))
      {ε : ℝ}, (∀ x (hx : x ∈ closedBall (0 : ESp m) ρ), x ∈ closedBallUnion s →
        |φ x - f ⟨x, hx⟩| ≤ ε) → |D.equilFun φ - L| ≤ ε * capF := fun f => by
    have hcauchy : CauchySeq (fun n => D.equilFun (approx f n)) := by
      rw [Metric.cauchySeq_iff]; intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (capF + 1) / δ)
      refine ⟨N, fun i hi j hj => ?_⟩
      have hdiff : ∀ x ∈ closedBallUnion s,
          |approx f i x - approx f j x| ≤ (1 : ℝ) / ((i : ℝ) + 1) + (1 : ℝ) / ((j : ℝ) + 1) :=
        fun x hx => by
          have hxB := hF_Bρ hx
          calc |approx f i x - approx f j x|
              = |(approx f i x - f ⟨x, hxB⟩) - (approx f j x - f ⟨x, hxB⟩)| := by congr 1; ring
            _ ≤ _ := (abs_sub _ _).trans (add_le_add (happrox f i x hxB) (happrox f j x hxB))
      have hlt : ∀ k ≥ N, (1 : ℝ) / ((k : ℝ) + 1) < δ / (2 * (capF + 1)) := fun k hk => by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(div_lt_iff₀ hδ).mp hN,
          show (N : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast (by omega : N ≤ k + 1)]
      rw [Real.dist_eq]
      have h1 : (1 : ℝ) / ((i : ℝ) + 1) + (1 : ℝ) / ((j : ℝ) + 1) < δ / (capF + 1) := by
        have := hlt i hi; have := hlt j hj
        have h2 : δ / (2 * (capF + 1)) + δ / (2 * (capF + 1)) = δ / (capF + 1) := by
          field_simp; ring
        linarith
      have hcapF_nn : 0 ≤ capF := ENNReal.toReal_nonneg
      refine (hbound_diff hdiff).trans_lt ((mul_le_mul_of_nonneg_right h1.le hcapF_nn).trans_lt ?_)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, fun φ ε hε => le_of_tendsto_of_tendsto
      ((continuous_const.sub continuous_id).abs.continuousAt.tendsto.comp hL)
      (by simpa only [add_zero] using (tendsto_const_nhds.add hinv_t).mul_const capF)
      (.of_forall fun n => hbound_diff fun x hx => ?_)⟩
    have hxB := hF_Bρ hx
    calc |φ x - approx f n x|
        = |(φ x - f ⟨x, hxB⟩) - (approx f n x - f ⟨x, hxB⟩)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hε x hxB hx) (happrox f n x hxB))
  choose L hL using hex_seq
  have htend_of : ∀ (f : C(closedBall (0 : ESp m) ρ, ℝ)) (φs : ℕ → 𝓓(unitBallOpen m, ℝ)) (c : ℝ),
      (∀ n x (hx : x ∈ closedBall (0 : ESp m) ρ), x ∈ closedBallUnion s →
        |φs n x - f ⟨x, hx⟩| ≤ c * ((1 : ℝ) / ((n : ℝ) + 1))) →
      Tendsto (fun n => D.equilFun (φs n)) atTop (𝓝 (L f)) := fun f φs c hc => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => c * ((1 : ℝ) / ((n : ℝ) + 1)) * capF)
      (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hL f (φs n) (hc n))
      (by simpa only [mul_zero, zero_mul] using (hinv_t.const_mul c).mul_const capF)
  have hL_tend : ∀ f, Tendsto (fun n => D.equilFun (approx f n)) atTop (𝓝 (L f)) := fun f =>
    htend_of f (approx f) 1 fun n x hx _ => by simpa using happrox f n x hx
  have hL_add : ∀ f g, L (f + g) = L f + L g := fun f g => tendsto_nhds_unique
    (htend_of (f + g) (fun n => approx f n + approx g n) 2 fun n x hx _ => by
      change |approx f n x + approx g n x - (f ⟨x, hx⟩ + g ⟨x, hx⟩)| ≤ _
      rw [show approx f n x + approx g n x - (f ⟨x, hx⟩ + g ⟨x, hx⟩) =
        (approx f n x - f ⟨x, hx⟩) + (approx g n x - g ⟨x, hx⟩) by ring]
      linarith [abs_add_le (approx f n x - f ⟨x, hx⟩) (approx g n x - g ⟨x, hx⟩),
        happrox f n x hx, happrox g n x hx])
    (by simpa only [D.equilFun_add] using (hL_tend f).add (hL_tend g))
  have hL_smul : ∀ (c : ℝ) (f : C(closedBall (0 : ESp m) ρ, ℝ)), L (c • f) = c * L f := fun c f =>
    tendsto_nhds_unique
      (htend_of (c • f) (fun n => c • approx f n) |c| fun n x hx _ => by
        change |c * approx f n x - c * f ⟨x, hx⟩| ≤ _
        rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (happrox f n x hx) (abs_nonneg c))
      (by simpa only [D.equilFun_smul] using (hL_tend f).const_mul c)
  have hL_bound : ∀ f : C(closedBall (0 : ESp m) ρ, ℝ), ‖L f‖ ≤ capF * ‖f‖ := fun f => by
    have h0 := hL f 0 (ε := ‖f‖) fun x hx _ => by
      simpa [Real.norm_eq_abs, abs_neg] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
    have hz : D.equilFun 0 = 0 := by simpa using D.equilFun_smul 0 (0 : 𝓓(unitBallOpen m, ℝ))
    rw [hz, zero_sub, abs_neg] at h0; rw [Real.norm_eq_abs]; linarith
  let Λlin : C(closedBall (0 : ESp m) ρ, ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨L, hL_add⟩, fun c f => by simpa using hL_smul c f⟩
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBallUnion s) (closedBallUnion_subset hs1)
  have hχ_on : ∀ x ∈ closedBallUnion s, χ x = 1 :=
    fun x hx => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 x hx)
  refine ⟨Λlin.mkContinuous capF hL_bound,
    LinearMap.mkContinuous_norm_le Λlin ENNReal.toReal_nonneg hL_bound, fun φ => ?_,
    fun f g hfg => ?_, ?_⟩
  · have h0 := hL (restrictClosedBall ρ φ) φ (ε := 0) fun x hx _ => by simp [restrictClosedBall]
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0; exact h0.symm
  · change L f ≤ L g
    have hlim_g : Tendsto (fun n => D.equilFun (approx g n) +
        2 * ((1 : ℝ) / ((n : ℝ) + 1)) * capF) atTop (𝓝 (L g)) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        (hL_tend g).add ((hinv_t.const_mul 2).mul_const capF)
    refine le_of_tendsto_of_tendsto (hL_tend f) hlim_g (.of_forall fun n => ?_)
    have hmono := D.equilFun_mono_on hs1 (ψ₁ := approx f n)
      (ψ₂ := approx g n + (2 * ((1 : ℝ) / ((n : ℝ) + 1))) • χ) fun x hx => by
        have hxB := hF_Bρ hx
        change approx f n x ≤ approx g n x + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) * χ x
        rw [hχ_on x hx, mul_one]
        linarith [(abs_le.mp (happrox f n x hxB)).2,
          (abs_le.mp (happrox g n x hxB)).1, hfg x hxB hx]
    rw [D.equilFun_add, D.equilFun_smul, D.equilFun_eq_cap_of_eq_one_on hs1 hχ_on] at hmono
    exact hmono
  · have h0 := hL 1 χ (ε := 0) fun x _ hxF => by simp [hχ_on x hxF]
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero, D.equilFun_eq_cap_of_eq_one_on hs1 hχ_on] at h0
    exact h0.symm

private lemma ballGreenKernel_ge_sub_const {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z y : ESp m}
    (hz : z ∈ closedBall (0 : ESp m) ρ) (hy : y ∈ closedBall (0 : ESp m) ρ) :
    newtonConst (m + 3) * (‖y - z‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) - ((1 - ρ ^ 2)⁻¹) ^ (m + 1)) ≤
      ballGreenKernel (m + 3) z y := by
  rw [ballGreenKernel_def, newtonianKernel_eq_newtonConst_mul,
    ballGreenCorrector_eq_newtonConst_mul]
  have hzρ := mem_closedBall_zero_iff.mp hz; have hyρ := mem_closedBall_zero_iff.mp hy
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpoly : (1 - ρ ^ 2) ^ 2 ≤ ‖z‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + 1 := by
    have h1 := one_sub_norm_mul_norm_sq_le z y
    have hzy : ‖z‖ * ‖y‖ ≤ ρ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg y]
    nlinarith
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h1ρ) hpoly
    (div_nonpos_of_nonpos_of_nonneg (rpow_exp_nonpos m) (by norm_num : (0 : ℝ) ≤ 2))
  have hceq : ((1 - ρ ^ 2) ^ 2) ^ ((2 - ((m + 3 : ℕ) : ℝ)) / 2) = ((1 - ρ ^ 2)⁻¹) ^ (m + 1) := by
    rw [← Real.rpow_natCast (1 - ρ ^ 2) 2, ← Real.rpow_mul h1ρ.le,
      show ((2 : ℕ) : ℝ) * ((2 - ((m + 3 : ℕ) : ℝ)) / 2) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg h1ρ.le, Real.rpow_natCast, ← inv_pow]
  rw [hceq] at hpow
  nlinarith [newtonConst_pos m, mul_le_mul_of_nonneg_left hpow (newtonConst_pos m).le]

private lemma exists_radius_ballGreenKernel_ge (m : ℕ) {θ ρ : ℝ}
    (hθρ : θ < ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (M : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ ρ - θ ∧
      ∀ {z y : ESp m}, z ∈ closedBall 0 ρ → y ∈ closedBall 0 ρ → y ≠ z → ‖y - z‖ < 2 * r₁ →
        M ≤ ballGreenKernel (m + 3) z y := by
  have hCN_pos := newtonConst_pos m; have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set Cρ : ℝ := ((1 - ρ ^ 2)⁻¹) ^ (m + 1)
  set A : ℝ := max 1 (|M| / newtonConst (m + 3) + Cρ + 1)
  set r₁ : ℝ := min (ρ - θ) ((2 * A)⁻¹)
  refine ⟨r₁, lt_min (sub_pos.mpr hθρ) (by positivity), min_le_left _ _,
    fun {z y} hz hy hne hd => ?_⟩
  have h2r : 2 * r₁ ≤ A⁻¹ := by
    have : 2 * (2 * A)⁻¹ = A⁻¹ := by rw [mul_inv, ← mul_assoc]; norm_num
    linarith [min_le_right (ρ - θ) (2 * A)⁻¹]
  have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (hd.le.trans h2r) (rpow_exp_nonpos m)
  rw [rpow_exp_eq, Real.rpow_neg (inv_nonneg.mpr (by positivity)), Real.rpow_natCast, inv_pow,
    inv_inv, ← rpow_exp_eq] at hpow
  have hA_pow : A ≤ A ^ (m + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ (le_max_left 1 _) (by omega : 1 ≤ m + 1)
  have hA_ge : M / newtonConst (m + 3) + Cρ ≤ A := (by
    linarith [div_le_div_of_nonneg_right (le_abs_self M) hCN_pos.le] :
    M / newtonConst (m + 3) + Cρ ≤ |M| / newtonConst (m + 3) + Cρ + 1).trans (le_max_right _ _)
  have hM : M ≤ newtonConst (m + 3) * (‖y - z‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) - Cρ) :=
    ((div_le_iff₀ hCN_pos).mp (by linarith)).trans_eq (mul_comm _ _)
  exact hM.trans (ballGreenKernel_ge_sub_const hρ0 hρ1 hz hy)

private def truncGreenFun (m : ℕ) (x : ESp m) (M : ℝ) (y : ESp m) : ℝ :=
  if y = x then M else min (ballGreenKernel (m + 3) x y) M

private lemma continuousAt_ballGreenKernel_prod {p : ESp m × ESp m}
    (hne : p.2 - p.1 ≠ 0) (hpos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1) :
    ContinuousAt (fun q : ESp m × ESp m => ballGreenKernel (m + 3) q.1 q.2) p := by
  have hc1 : ContinuousAt (fun q : ESp m × ESp m =>
      newtonConst (m + 3) * ‖q.2 - q.1‖ ^ (2 - ((m + 3 : ℕ) : ℝ))) p :=
    continuousAt_const.mul ((continuous_snd.sub continuous_fst).norm.continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hne)))
  have hc2 : ContinuousAt (fun q : ESp m × ESp m => newtonConst (m + 3) *
      (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - 2 * ⟪q.1, q.2⟫_ℝ + 1) ^ ((2 - ((m + 3 : ℕ) : ℝ)) / 2)) p :=
    continuousAt_const.mul (((((continuous_fst.norm.pow 2).mul (continuous_snd.norm.pow 2)).sub
      (continuous_const.mul (continuous_inner (𝕜 := ℝ) (E := ESp m)))).add
      continuous_const).continuousAt.rpow_const (Or.inl hpos.ne'))
  exact (hc1.sub hc2).congr (.of_forall fun q => by
    simp [ballGreenKernel_def, newtonianKernel_eq_newtonConst_mul,
      ballGreenCorrector_eq_newtonConst_mul])

private lemma continuousOn_truncGreenFun {θ ρ : ℝ} (hθρ : θ < ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {x : ESp m} (hx : x ∈ closedBall 0 θ) (M : ℝ) :
    ContinuousOn (truncGreenFun m x M) (closedBall 0 ρ) := by
  have hxρ : x ∈ closedBall 0 ρ := closedBall_subset_closedBall hθρ.le hx
  obtain ⟨r₁, hr₁, -, hr₁_ge⟩ := exists_radius_ballGreenKernel_ge m hθρ hρ0 hρ1 M
  intro y hy; by_cases hyx : y = x
  · subst hyx
    refine continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr
      (eventually_of_mem (ball_mem_nhds y (by linarith : 0 < 2 * r₁)) fun z hz hzρ => by
        dsimp only [truncGreenFun]; split_ifs with hzy
        · rfl
        · exact min_eq_right (hr₁_ge hxρ hzρ hzy (by simpa [mem_ball, dist_eq_norm] using hz))))
      (by simp [truncGreenFun])
  · have hpoly := norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (x := x) (y := y) (by
      have h1 := mem_closedBall_zero_iff.mp hxρ; have h2 := mem_closedBall_zero_iff.mp hy
      have : ‖x‖ * ‖y‖ ≤ ρ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
      nlinarith : ‖x‖ * ‖y‖ ≠ 1)
    have hc : ContinuousAt (fun z => min (ballGreenKernel (m + 3) x z) M) y :=
      ((continuousAt_ballGreenKernel_prod (p := (x, y)) (sub_ne_zero.mpr hyx) hpoly).comp
        (continuousAt_const.prodMk continuousAt_id)).min continuousAt_const
    exact (hc.congr (eventually_of_mem (isOpen_compl_singleton.mem_nhds hyx) fun z hz => by
      simp [truncGreenFun, Set.mem_compl_singleton_iff.mp hz])).continuousWithinAt

private def truncGreenC (m : ℕ) {θ ρ : ℝ} (hθρ : θ < ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {x : ESp m} (hx : x ∈ closedBall 0 θ) (M : ℝ) : C(closedBall (0 : ESp m) ρ, ℝ) :=
  ⟨fun y => truncGreenFun m x M y.val,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_truncGreenFun hθρ hρ0 hρ1 hx M)⟩

private lemma strongDual_equil_truncGreenC_le_one {θ ρ : ℝ}
    (hθρ : θ < ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {s : Finset (ESp m × ℝ)} (hs : isFiniteClosedBallUnionIn s (ball 0 ρ))
    (D : CapacitaryPotential m s) {Λ : StrongDual ℝ C(closedBall (0 : ESp m) ρ, ℝ)}
    (hΛ_test : ∀ φ : 𝓓(unitBallOpen m, ℝ), Λ (restrictClosedBall ρ φ) = D.equilFun φ)
    (hΛ_mono : ∀ f g : C(closedBall (0 : ESp m) ρ, ℝ),
      (∀ x (hx : x ∈ closedBall (0 : ESp m) ρ), x ∈ closedBallUnion s →
        f ⟨x, hx⟩ ≤ g ⟨x, hx⟩) → Λ f ≤ Λ g)
    (hΛ_one : Λ 1 = (capV m (closedBallUnion s) (unitBallOpen m)).toReal)
    {x : ESp m} (hx : x ∈ closedBall 0 θ) (M : ℝ) :
    Λ (truncGreenC m hθρ hρ0 hρ1 hx M) ≤ 1 := by
  have hs1 : isFiniteClosedBallUnionIn s (ball 0 1) := fun p hp =>
    ⟨(hs p hp).1, (hs p hp).2.trans (ball_subset_ball hρ1.le)⟩
  set capF : ℝ := (capV m (closedBallUnion s) (unitBallOpen m)).toReal
  have hcapF_nn : 0 ≤ capF := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (capF + 1); have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨r₁, hr₁, hr₁_le, hr₁_ge⟩ := exists_radius_ballGreenKernel_ge m hθρ hρ0 hρ1 M
  set Kz : Set (ESp m) := closedBall x (r₁ / 2)
  set A : Set (ESp m) := closedBall (0 : ESp m) ρ \ ball x r₁
  have hKz_sub : Kz ⊆ closedBall (0 : ESp m) ρ := fun z hz => by
    have hzx : ‖z - x‖ ≤ r₁ / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hz
    have hzn : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
    exact mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hx])
  have hcont_prod : ContinuousOn (fun p : ESp m × ESp m => ballGreenKernel (m + 3) p.1 p.2)
      (Kz ×ˢ A) := fun p hp => by
    have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr fun h =>
      hp.2.2 (h ▸ mem_ball.mpr (by linarith [mem_closedBall.mp hp.1]))
    have hpos := norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (x := p.1) (y := p.2) (by
      have h1 := mem_closedBall_zero_iff.mp (hKz_sub hp.1)
      have h2 := mem_closedBall_zero_iff.mp hp.2.1
      have : ‖p.1‖ * ‖p.2‖ ≤ ρ ^ 2 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      nlinarith : ‖p.1‖ * ‖p.2‖ ≠ 1)
    exact (continuousAt_ballGreenKernel_prod hne hpos).continuousWithinAt
  obtain ⟨ρ₀, hρ₀, hρ₀_dist⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall x (r₁ / 2)).prod
      ((isCompact_closedBall (0 : ESp m) ρ).diff isOpen_ball)).uniformContinuousOn_of_continuous
      hcont_prod) δ hδ
  set ρ_cut : ℝ := min (r₁ / 2) (ρ₀ / 2)
  have hρ_cut : 0 < ρ_cut := lt_min (half_pos hr₁) (half_pos hρ₀)
  let b : ContDiffBump x := ⟨ρ_cut / 2, ρ_cut, half_pos hρ_cut, half_lt_self hρ_cut⟩
  have hb_supp : tsupport (b.normed (volume : Measure (ESp m))) ⊆ ball 0 1 :=
    (b.tsupport_normed_eq (μ := volume)).subset.trans fun z hz => by
      have hzx : ‖z - x‖ ≤ ρ_cut := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hzn : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
      have : ρ_cut ≤ (ρ - θ) / 2 := (min_le_left _ _).trans (by linarith)
      exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hx])
  let ζ : 𝓓(unitBallOpen m, ℝ) :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hb_supp⟩
  have hζ_sub_ball : ∀ z, ζ z ≠ 0 → z ∈ ball x ρ_cut :=
    fun z hz => by rw [← b.support_normed_eq (μ := volume)]; exact hz
  have hζ_sub_Kz : ∀ z, ζ z ≠ 0 → z ∈ Kz := fun z hz =>
    closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall (hζ_sub_ball z hz))
  have hζ_int : Integrable (fun z => (ζ : _ → ℝ) z) volume :=
    ζ.contDiff.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport
  have hgreen_ge : ∀ y ∈ closedBall (0 : ESp m) ρ,
      truncGreenFun m x M y - δ ≤ greenSmooth m ζ y := fun y hy => by
    have hpi : Integrable (fun z => newtonianKernel (m + 3) (y - z) * ζ z) volume := by
      have h1 := (locallyIntegrable_newtonianKernel
        (m + 3)).integrable_smul_right_of_hasCompactSupport
        (ζ.contDiff.continuous.comp (continuous_const.sub continuous_id))
        (ζ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft y))
      simpa [sub_sub_cancel, smul_eq_mul] using h1.comp_sub_left y
    have hci : Integrable (fun z => ballGreenCorrector (m + 3) z y * ζ z) volume := by
      refine (integrableOn_iff_integrable_of_support_subset
        (fun z hz => hζ_sub_Kz z (right_ne_zero_of_mul hz))).mp
        ((ContinuousOn.mul (fun z hz => ?_) ζ.contDiff.continuous.continuousOn).integrableOn_compact
          (isCompact_closedBall x (r₁ / 2)))
      have hpos := norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (x := z) (y := y) (by
        have h1 := mem_closedBall_zero_iff.mp (hKz_sub hz); have h2 := mem_closedBall_zero_iff.mp hy
        have : ‖z‖ * ‖y‖ ≤ ρ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg y]
        nlinarith : ‖z‖ * ‖y‖ ≠ 1)
      have hdef : (fun w => ballGreenCorrector (m + 3) w y) = fun w => newtonConst (m + 3) *
          (‖w‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪w, y⟫_ℝ + 1) ^ ((2 - ((m + 3 : ℕ) : ℝ)) / 2) :=
        funext fun w => ballGreenCorrector_eq_newtonConst_mul (m + 3) w y
      rw [hdef]
      exact (continuousAt_const.mul ((((continuous_norm.pow 2).mul continuous_const).sub
        (continuous_const.mul (continuous_id.inner continuous_const)) |>.add
        continuous_const).continuousAt.rpow_const (Or.inl hpos.ne'))).continuousWithinAt
    have hgi : Integrable (fun z => ballGreenKernel (m + 3) z y * ζ z) volume :=
      (hpi.sub hci).congr (.of_forall fun z => by simp [ballGreenKernel_def, sub_mul])
    rw [show truncGreenFun m x M y - δ = ∫ z, (truncGreenFun m x M y - δ) * ζ z by
      rw [integral_const_mul, show ∫ z, (ζ : _ → ℝ) z = 1 from b.integral_normed, mul_one]]
    refine integral_mono_ae (hζ_int.const_mul _) hgi ?_
    filter_upwards [show ∀ᵐ z ∂(volume : Measure (ESp m)), z ≠ y by
      rw [ae_iff]; simp [measure_singleton]] with z hzy
    by_cases hζz : ζ z = 0
    · simp [hζz]
    · have hz_ball := hζ_sub_ball z hζz; have hzKz := hζ_sub_Kz z hζz
      refine mul_le_mul_of_nonneg_right ?_ (b.nonneg_normed z)
      by_cases hy_near : y ∈ ball x r₁
      · have hdist : ‖y - z‖ < 2 * r₁ := by
          have h1 : ‖y - x‖ < r₁ := by simpa [mem_ball, dist_eq_norm] using hy_near
          have h2 : ‖x - z‖ < ρ_cut := by
            rw [norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hz_ball
          have h3 := norm_add_le (y - x) (x - z); rw [sub_add_sub_cancel] at h3
          linarith [min_le_left (r₁ / 2) (ρ₀ / 2)]
        have hG := hr₁_ge (hKz_sub hzKz) hy hzy.symm hdist
        have ht : truncGreenFun m x M y ≤ M := by
          dsimp only [truncGreenFun]; split_ifs; exacts [le_rfl, min_le_right _ _]
        linarith
      · have hpd : dist (z, y) (x, y) < ρ₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact (mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (by linarith))
        have hclose := abs_lt.mp (Real.dist_eq _ _ ▸
          hρ₀_dist (z, y) ⟨hzKz, hy, hy_near⟩ (x, y) ⟨mem_closedBall_self (half_pos hr₁).le,
            hy, hy_near⟩ hpd)
        have hyx : y ≠ x := fun h => hy_near (h ▸ mem_ball_self hr₁)
        have ht : truncGreenFun m x M y ≤ ballGreenKernel (m + 3) x y := by
          simp only [truncGreenFun, hyx, ↓reduceIte]; exact min_le_left _ _
        linarith [hclose.1]
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBallUnion s) (closedBallUnion_subset hs1)
  have hχ_on : ∀ y ∈ closedBallUnion s, χ y = 1 :=
    fun y hy => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 y hy)
  obtain ⟨ψ, hψ_eq, hident⟩ := D.integral_mul_eq_equilFun_greenSmooth hs1 ζ χ hχ_on
  have hΛ_le : Λ (truncGreenC m hθρ hρ0 hρ1 hx M - δ • (1 : C(closedBall (0 : ESp m) ρ, ℝ))) ≤
      Λ (restrictClosedBall ρ ψ) := hΛ_mono _ _ fun y hyB hyF => by
    change truncGreenFun m x M y - δ * 1 ≤ ψ y
    rw [mul_one, hψ_eq y, hχ_on y hyF, one_mul]; exact hgreen_ge y hyB
  rw [map_sub, map_smul, smul_eq_mul, hΛ_one, hΛ_test ψ, ← hident] at hΛ_le
  have hint_le : ∫ z in ball (0 : ESp m) 1, D.u z * ζ z ≤ 1 := by
    have hu_int : IntegrableOn (fun z => D.u z * ζ z) (ball 0 1) volume :=
      ((D.continuousOn_closedBall.mul ζ.contDiff.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    calc ∫ z in ball (0 : ESp m) 1, D.u z * ζ z
        ≤ ∫ z in ball (0 : ESp m) 1, (ζ : _ → ℝ) z := setIntegral_mono_on hu_int hζ_int.integrableOn
          measurableSet_ball fun z hz => mul_le_of_le_one_left (b.nonneg_normed z)
            (D.le_one z (ball_subset_closedBall hz))
      _ ≤ ∫ z, (ζ : _ → ℝ) z :=
          setIntegral_le_integral hζ_int (.of_forall fun z => b.nonneg_normed z)
      _ = 1 := b.integral_normed
  have hδε : δ * capF ≤ ε := calc
    δ * capF = ε * (capF / (capF + 1)) := by dsimp [δ]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
    _ = ε := mul_one ε
  linarith

/-! ### Section 2: Weak-* Cluster Point and Riesz Equilibrium Measure -/

private lemma lower_bound_ballGreenKernel_of_mem_closedBall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x y : ESp m} (hx : x ∈ closedBall 0 θ) (hy : y ∈ closedBall 0 θ) (hne : x ≠ y) :
    ((1 - θ) ^ 2 / (1 + θ ^ 2)) * newtonianKernel (m + 3) (x - y) ≤
      ballGreenKernel (m + 3) x y := by
  have hxθ := mem_closedBall_zero_iff.mp hx; have hyθ := mem_closedBall_zero_iff.mp hy
  have hd_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd_le2θ : ‖y - x‖ ≤ 2 * θ := (norm_sub_le y x).trans (by linarith)
  have hident : ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 =
      ‖y - x‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_comm y x]; ring
  have hθ2_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hprod_le : (1 - θ ^ 2) ^ 2 ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
    have h1 : 1 - θ ^ 2 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : 1 - θ ^ 2 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith
  have hd_ratio : ((1 - θ ^ 2) / (2 * θ) * ‖y - x‖) ^ 2 ≤ (1 - θ ^ 2) ^ 2 := by
    have hmul : (1 - θ ^ 2) * (‖y - x‖ / (2 * θ)) ≤ 1 - θ ^ 2 :=
      mul_le_of_le_one_right hθ2_pos.le ((div_le_one (by positivity)).mpr hd_le2θ)
    have hnn : 0 ≤ (1 - θ ^ 2) * (‖y - x‖ / (2 * θ)) := by positivity
    rw [show (1 - θ ^ 2) / (2 * θ) * ‖y - x‖ = (1 - θ ^ 2) * (‖y - x‖ / (2 * θ)) by ring]
    nlinarith
  set α : ℝ := (1 + θ ^ 2) / (2 * θ); have hα_pos : 0 < α := by positivity
  have hα_ge1 : 1 ≤ α := by rw [le_div_iff₀ (by positivity), one_mul]; nlinarith [sq_nonneg (1 - θ)]
  have hα_sq : ‖y - x‖ ^ 2 + ((1 - θ ^ 2) / (2 * θ) * ‖y - x‖) ^ 2 = (α * ‖y - x‖) ^ 2 := by
    dsimp [α]; field_simp; ring
  have hpoly : (α * ‖y - x‖) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
    rw [hident, ← hα_sq]; linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hpoly
    (div_nonpos_of_nonpos_of_nonneg (rpow_exp_nonpos m) (by norm_num : (0 : ℝ) ≤ 2))
  have hα_rpow : ((α * ‖y - x‖) ^ 2) ^ ((2 - ((m + 3 : ℕ) : ℝ)) / 2) ≤
      α⁻¹ * ‖y - x‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ α * ‖y - x‖),
      show ((2 : ℕ) : ℝ) * ((2 - ((m + 3 : ℕ) : ℝ)) / 2) = 2 - ((m + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.mul_rpow hα_pos.le (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [rpow_exp_eq, Real.rpow_neg hα_pos.le, Real.rpow_natCast, ← inv_pow]
    exact (pow_le_pow_of_le_one (inv_nonneg.mpr hα_pos.le)
      (inv_le_one_of_one_le₀ hα_ge1) (by omega : 1 ≤ m + 1)).trans_eq (pow_one _)
  have hcoeff : 1 - α⁻¹ = (1 - θ) ^ 2 / (1 + θ ^ 2) := by dsimp [α]; field_simp; ring
  rw [ballGreenKernel_def, newtonianKernel_eq_newtonConst_mul, newtonianKernel_eq_newtonConst_mul,
    ballGreenCorrector_eq_newtonConst_mul, norm_sub_rev x y]
  have hmain := mul_le_mul_of_nonneg_left (hpow.trans hα_rpow) (newtonConst_pos m).le
  linarith [show ((1 - θ) ^ 2 / (1 + θ ^ 2)) *
      (newtonConst (m + 3) * ‖y - x‖ ^ (2 - ((m + 3 : ℕ) : ℝ))) =
    newtonConst (m + 3) * ‖y - x‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) -
      newtonConst (m + 3) * (α⁻¹ * ‖y - x‖ ^ (2 - ((m + 3 : ℕ) : ℝ))) by
    rw [← hcoeff]; ring]

private lemma dirichletCapacity_ball_lt_top (m : ℕ) (x₀ : ESp m) {r R : ℝ} (hrR : r < R)
    {K : Set (ESp m)} (hKr : K ⊆ closedBall x₀ r) :
    capV m K ⟨ball x₀ R, isOpen_ball⟩ < ⊤ := by
  obtain ⟨φ, hφ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := ⟨ball x₀ R, isOpen_ball⟩) (isCompact_closedBall x₀ r) (closedBall_subset_ball hrR)
  refine (dirichletCapacity_mono_left volume hKr ⟨ball x₀ R, isOpen_ball⟩).trans_lt ?_
  refine (dirichletCapacity_le_of_testFunction φ fun x hx => ?_).trans_lt ?_
  · rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hφ1 x hx)]
  · rw [setLIntegral_enorm_fderiv_sq_eq_ofReal_integral]; exact ENNReal.ofReal_lt_top

private lemma exists_equilibrium_measure_unitBall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {K : Set (ESp m)} (hK : IsCompact K) (hKθ : K ⊆ closedBall 0 θ)
    (hcap_pos : 0 < capV m K (unitBallOpen m)) :
    ∃ μ₀ : Measure (ESp m),
      μ₀.Regular ∧ μ₀ Kᶜ = 0 ∧ μ₀ K < ⊤ ∧ (∀ x, μ₀ {x} = 0) ∧
      μ₀.real K = (((1 - θ) ^ 2 / (1 + θ ^ 2)) / (2 : ℝ) ^ (m + 1)) *
        (capV m K (unitBallOpen m)).toReal ∧
      (∀ x, extendedNewtonianPotential (m + 3) μ₀ x ≤ 1) := by
  classical
  set ρ : ℝ := (1 + θ) / 2
  have hθρ : θ < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  set capK : ℝ≥0∞ := capV m K (unitBallOpen m)
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    simp [capK, dirichletCapacity_empty] at hcap_pos
  have hcapK_lt : capK < ⊤ := dirichletCapacity_ball_lt_top m 0 hθ1 hKθ
  have hex_F : ∀ j : ℕ, ∃ s : Finset (ESp m × ℝ),
      isFiniteClosedBallUnionIn s (ball 0 ρ ∩ {y | infDist y K < 1 / (j + 4 : ℝ)}) ∧
      K ⊆ closedBallUnion s ∧
      capV m (closedBallUnion s) (unitBallOpen m) < capK + ENNReal.ofReal (1 / (j + 1 : ℝ)) := by
    intro j
    obtain ⟨s, hs, hKint, hcap⟩ := exists_finiteClosedBallUnion_dirichletCapacity_lt volume hK
      (isOpen_ball.inter (isOpen_lt (continuous_infDist_pt K) continuous_const))
      (fun y hy => ⟨closedBall_subset_ball hθρ (hKθ hy), by
        change infDist y K < 1 / (j + 4 : ℝ); rw [infDist_zero_of_mem hy]; positivity⟩)
      (ENNReal.lt_add_right hcapK_lt.ne
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (j + 1 : ℝ))).ne')
    exact ⟨s, hs, hKint.trans interior_subset, hcap⟩
  choose s_of hs_W hK_sub hcap_lt using hex_F
  have hs_ρ : ∀ j, isFiniteClosedBallUnionIn (s_of j) (ball 0 ρ) :=
    fun j p hp => ⟨(hs_W j p hp).1, (hs_W j p hp).2.trans inter_subset_left⟩
  have hs_1 : ∀ j, isFiniteClosedBallUnionIn (s_of j) (ball 0 1) :=
    fun j p hp => ⟨(hs_ρ j p hp).1, (hs_ρ j p hp).2.trans (ball_subset_ball hρ1.le)⟩
  let D_of : ∀ j, CapacitaryPotential m (s_of j) :=
    fun j => Classical.choice (exists_capacitaryPotential (hs_1 j))
  choose Λ_of hΛ_norm hΛ_test hΛ_mono hΛ_one using
    fun j => exists_strongDual_equil hρ0 hρ1 (hs_ρ j) (D_of j)
  have hcap_le_real : ∀ j, (capV m (closedBallUnion (s_of j)) (unitBallOpen m)).toReal ≤
      capK.toReal + 1 / (j + 1 : ℝ) := fun j => by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcapK_lt.ne, ENNReal.ofReal_ne_top⟩)
      (hcap_lt j).le
    rwa [ENNReal.toReal_add hcapK_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h1
  have hcap_ge_real : ∀ j,
      capK.toReal ≤ (capV m (closedBallUnion (s_of j)) (unitBallOpen m)).toReal := fun j =>
    ENNReal.toReal_mono
      ((hcap_lt j).trans_le (ENNReal.add_lt_top.mpr ⟨hcapK_lt, ENNReal.ofReal_lt_top⟩).le).ne
      (dirichletCapacity_mono_left volume (hK_sub j) _)
  have hmem_ball : ∀ j, StrongDual.toWeakDual (Λ_of j) ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ C(closedBall (0 : ESp m) ρ, ℝ)) (capK.toReal + 1) :=
    fun j => by
      change dist (WeakDual.toStrongDual (StrongDual.toWeakDual (Λ_of j))) 0 ≤ capK.toReal + 1
      erw [dist_zero_right]
      have hle1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact (hΛ_norm j).trans ((hcap_le_real j).trans (by linarith))
  obtain ⟨Λw, -, hclus⟩ :=
    (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := C(closedBall (0 : ESp m) ρ, ℝ)) 0
      (capK.toReal + 1)) (f := Filter.map (fun j => StrongDual.toWeakDual (Λ_of j)) atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem_ball)))
  have hclus_eval : ∀ f : C(closedBall (0 : ESp m) ρ, ℝ),
      ClusterPt (Λw f) (Filter.map (fun j => Λ_of j f) atTop) := fun f => by
    simpa [Filter.map_map, Function.comp_def] using
      hclus.map (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id f).continuousAt tendsto_map
  have hΛw_nonneg : ∀ f : C(closedBall (0 : ESp m) ρ, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ Λw f :=
    fun f hf => by
      have hev : ∀ᶠ j in atTop, Λ_of j f ∈ Ici (0 : ℝ) := .of_forall fun j => by
        rw [mem_Ici, ← map_zero (Λ_of j)]; exact hΛ_mono j 0 f fun x hx _ => hf ⟨x, hx⟩
      change Λw f ∈ Ici (0 : ℝ); rw [← isClosed_Ici.closure_eq]
      exact mem_closure_iff_clusterPt.mpr
        ((hclus_eval f).mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev)))
  have hΛw_one : Λw 1 = capK.toReal := by
    have hupper : Tendsto (fun j : ℕ => capK.toReal + 1 / ((j : ℝ) + 1)) atTop (𝓝 capK.toReal) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact eq_of_nhds_neBot ((hclus_eval 1).mono (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper (fun j => by rw [hΛ_one j]; exact hcap_ge_real j)
      (fun j => by rw [hΛ_one j]; exact hcap_le_real j)))
  have hΛw_zero_of_infDist : ∀ (f : C(closedBall (0 : ESp m) ρ, ℝ)) {δ : ℝ}, 0 < δ →
      (∀ x (hx : x ∈ closedBall (0 : ESp m) ρ), infDist x K < δ → f ⟨x, hx⟩ = 0) →
      Λw f = 0 := fun f δ hδ hf => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hev : ∀ᶠ j in atTop, Λ_of j f = 0 := Filter.eventually_atTop.mpr ⟨N, fun j hj => by
      have hlt : 1 / (j + 4 : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hδ).mp hN,
          show (N : ℝ) ≤ j + 4 by exact_mod_cast (by omega : N ≤ j + 4)]
      have hz : ∀ x (hx : x ∈ closedBall (0 : ESp m) ρ),
          x ∈ closedBallUnion (s_of j) → f ⟨x, hx⟩ = 0 :=
        fun x hx hxF => hf x hx ((closedBallUnion_subset (hs_W j) hxF).2.trans hlt)
      exact le_antisymm ((hΛ_mono j f 0 fun x hx hxF => (hz x hx hxF).le).trans_eq (map_zero _))
        ((map_zero (Λ_of j)).symm.trans_le (hΛ_mono j 0 f fun x hx hxF => (hz x hx hxF).ge))⟩
    exact eq_of_nhds_neBot ((hclus_eval f).mono
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)))
  have hΛw_green : ∀ {x : ESp m} (hx : x ∈ closedBall 0 θ) (M : ℝ),
      Λw (truncGreenC m hθρ hρ0 hρ1 hx M) ≤ 1 := fun {x} hx M => by
    have hev : ∀ᶠ j in atTop, Λ_of j (truncGreenC m hθρ hρ0 hρ1 hx M) ∈ Iic (1 : ℝ) :=
      .of_forall fun j => strongDual_equil_truncGreenC_le_one hθρ hρ0 hρ1 (hs_ρ j) (D_of j)
        (hΛ_test j) (hΛ_mono j) (hΛ_one j) hx M
    change Λw (truncGreenC m hθρ hρ0 hρ1 hx M) ∈ Iic (1 : ℝ); rw [← isClosed_Iic.closure_eq]
    exact mem_closure_iff_clusterPt.mpr
      ((hclus_eval _).mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev)))
  let resC : C_c(ESp m, ℝ) → C(closedBall (0 : ESp m) ρ, ℝ) :=
    fun g => g.toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩
  let Λc : C_c(ESp m, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λw (resC g), map_add' := fun g₁ g₂ => map_add Λw (resC g₁) (resC g₂)
      map_smul' := fun c g => map_smul Λw c (resC g), monotone' := fun g₁ g₂ hle => by
        have hsub := hΛw_nonneg (resC g₂ - resC g₁) fun x => sub_nonneg.mpr (hle x.val)
        rw [map_sub] at hsub; linarith }
  let μ : Measure (ESp m) := RealRMK.rieszMeasure Λc
  have hμ_compl : μ Kᶜ = 0 := by
    have hir : Measure.InnerRegularWRT μ IsCompact IsOpen := Measure.Regular.innerRegular
    rw [hir.measure_eq_iSup hK.isClosed.isOpen_compl]; simp only [ENNReal.iSup_eq_zero]
    intro C hCK hC
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact measure_empty
    · obtain ⟨y₀, hy₀, hmin⟩ := hC.exists_isMinOn hCne (continuous_infDist_pt K).continuousOn
      have hpos : 0 < infDist y₀ K := lt_of_le_of_ne infDist_nonneg fun h0 =>
        hCK hy₀ ((hK.isClosed.mem_iff_infDist_zero hK_ne).mpr h0.symm)
      obtain ⟨g₀, hg₀_one, hg₀_cpt, hg₀_supp, hg₀_01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hC
          (isOpen_lt (continuous_const (y := infDist y₀ K / 2)) (continuous_infDist_pt K))
          (fun y hy => by
            have hle : infDist y₀ K ≤ infDist y K := hmin hy
            change infDist y₀ K / 2 < infDist y K; linarith)
      have hΛg : Λc ⟨g₀, hg₀_cpt⟩ = 0 := hΛw_zero_of_infDist _ (half_pos hpos) fun x _ hxlt => by
        change g₀ x = 0
        exact image_eq_zero_of_notMem_tsupport fun hm => not_lt_of_ge hxlt.le (hg₀_supp hm)
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λc (f := ⟨g₀, hg₀_cpt⟩)
        (fun y => (hg₀_01 y).1) hC (fun y hy => hg₀_one hy)
      rw [hΛg, ENNReal.ofReal_zero] at hle; exact le_antisymm hle zero_le
  have hμK_lt : μ K < ⊤ := hK.measure_lt_top
  obtain ⟨χρ, hχρ_1, hχρ_01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBall (0 : ESp m) ρ) (closedBall_subset_ball hρ1)
  have hμK_real : μ.real K = capK.toReal := by
    let gχ : C_c(ESp m, ℝ) := ⟨⟨χρ, χρ.contDiff.continuous⟩, χρ.hasCompactSupport⟩
    have hint : ∫ y, gχ y ∂μ = capK.toReal := by
      rw [RealRMK.integral_rieszMeasure Λc gχ]; change Λw (resC gχ) = _
      rw [show resC gχ = 1 from ContinuousMap.ext fun x =>
        mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχρ_1 x.val x.property), hΛw_one]
    have hae : (gχ : ESp m → ℝ) =ᵐ[μ] K.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [show ∀ᵐ y ∂μ, y ∈ K by rw [ae_iff]; exact hμ_compl] with y hy
      rw [Set.indicator_of_mem hy]
      exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχρ_1 y
        (closedBall_subset_closedBall hθρ.le (hKθ hy)))
    rwa [integral_congr_ae hae, integral_indicator_const _ hK.measurableSet, smul_eq_mul,
      mul_one] at hint
  have htrunc_le1 : ∀ {x : ESp m} (hx : x ∈ closedBall 0 θ) {M : ℝ} (hM : 0 ≤ M),
      ∫⁻ y in K, ENNReal.ofReal (truncGreenFun m x M y) ∂μ ≤ 1 := fun {x} hx M hM => by
    let gM : C_c(ESp m, ℝ) :=
      ⟨⟨fun y => χρ y * truncGreenC m hθρ hρ0 hρ1 hx M (retractBall m hρ0 y),
        χρ.contDiff.continuous.mul
          ((truncGreenC m hθρ hρ0 hρ1 hx M).continuous.comp (retractBall m hρ0).continuous)⟩,
        χρ.hasCompactSupport.mul_right⟩
    have hresM : resC gM = truncGreenC m hθρ hρ0 hρ1 hx M := ContinuousMap.ext fun y => by
      change χρ y.val * truncGreenC m hθρ hρ0 hρ1 hx M (retractBall m hρ0 y.val) = _
      rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχρ_1 y.val y.property), one_mul]
      exact congrArg (truncGreenC m hθρ hρ0 hρ1 hx M) (Subtype.ext
          (retractBallFun_eq_self hρ0 y.property))
    have hgM_nn : ∀ y, 0 ≤ gM y := fun y => mul_nonneg (hχρ_01 y).1 (by
      change 0 ≤ truncGreenFun m x M (retractBallFun m ρ y); dsimp only [truncGreenFun]
      split_ifs with heq
      · exact hM
      · exact le_min (ballGreenKernel_pos (n := m + 3) (by omega)
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) hθ1)
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp (retractBallFun_mem hρ0 y)) hρ1) heq).le hM)
    calc ∫⁻ y in K, ENNReal.ofReal (truncGreenFun m x M y) ∂μ
        = ∫⁻ y in K, ENNReal.ofReal (gM y) ∂μ := setLIntegral_congr_fun hK.measurableSet fun y hy =>
          congrArg ENNReal.ofReal (congrArg (fun f : C(closedBall (0 : ESp m) ρ, ℝ) =>
            f ⟨y, closedBall_subset_closedBall hθρ.le (hKθ hy)⟩) hresM).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (gM y) ∂μ := setLIntegral_le_lintegral K _
      _ = ENNReal.ofReal (∫ y, gM y ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal gM.integrable (.of_forall hgM_nn)).symm
      _ ≤ 1 := (ENNReal.ofReal_le_ofReal (by
          rw [RealRMK.integral_rieszMeasure Λc gM]; change Λw (resC gM) ≤ 1
          rw [hresM]; exact hΛw_green hx M)).trans_eq ENNReal.ofReal_one
  have hμ_sing : ∀ x : ESp m, μ {x} = 0 := fun x => by
    by_cases hxK : x ∈ K
    · by_contra hne
      have hfin : μ {x} ≠ ⊤ := ((measure_mono (singleton_subset_iff.mpr hxK)).trans_lt hμK_lt).ne
      set M : ℝ := 2 / (μ {x}).toReal
      have hM_pos : 0 < M := div_pos (by norm_num) (ENNReal.toReal_pos hne hfin)
      have h1 : ENNReal.ofReal 2 ≤ ∫⁻ y in K, ENNReal.ofReal (truncGreenFun m x M y) ∂μ := by
        calc ENNReal.ofReal 2 = ENNReal.ofReal M * μ {x} := by
              rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hM_pos.le,
                div_mul_cancel₀ 2 (ENNReal.toReal_pos hne hfin).ne']
          _ = ∫⁻ y in ({x} : Set (ESp m)), ENNReal.ofReal (truncGreenFun m x M y) ∂μ := by
              rw [← setLIntegral_const]
              exact setLIntegral_congr_fun (measurableSet_singleton x) fun y hy => by
                rw [mem_singleton_iff.mp hy]; simp [truncGreenFun]
          _ ≤ _ := lintegral_mono_set (singleton_subset_iff.mpr hxK)
      linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        ((h1.trans (htrunc_le1 (hKθ hxK) hM_pos.le)).trans_eq ENNReal.ofReal_one.symm)]
    · exact le_antisymm ((measure_mono (singleton_subset_iff.mpr hxK)).trans hμ_compl.le) zero_le
  set κθ : ℝ := (1 - θ) ^ 2 / (1 + θ ^ 2)
  have hκθ_pos : 0 < κθ := div_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) (by positivity)
  have hpot_θ : ∀ x ∈ closedBall (0 : ESp m) θ,
      extendedNewtonianPotential (m + 3) μ x ≤ ENNReal.ofReal κθ⁻¹ := fun x hx => by
    have hgreen_le1 : ∫⁻ y in K \ {x}, ENNReal.ofReal (ballGreenKernel (m + 3) x y) ∂μ ≤ 1 := by
      have hmeas : ∀ n : ℕ, Measurable fun y : ESp m =>
          ENNReal.ofReal (truncGreenFun m x (n + 1 : ℝ) y) := fun n =>
        ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_singleton x) measurable_const
          (Measurable.min (by
            rw [show ballGreenKernel (m + 3) x = fun y =>
                newtonConst (m + 3) * ‖y - x‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) - newtonConst (m + 3) *
                  (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - ((m + 3 : ℕ) : ℝ)) / 2) from
              funext fun y => by rw [ballGreenKernel_def, newtonianKernel_eq_newtonConst_mul,
                ballGreenCorrector_eq_newtonConst_mul]]
            exact (measurable_const.mul ((measurable_id.sub measurable_const).norm.pow_const _)).sub
              (measurable_const.mul ((((measurable_const.mul (measurable_norm.pow_const 2)).sub
                (measurable_const.mul (continuous_const.inner continuous_id).measurable)).add
                measurable_const).pow_const _))) measurable_const))
      have hmono : Monotone fun n : ℕ => fun y : ESp m =>
          ENNReal.ofReal (truncGreenFun m x (n + 1 : ℝ) y) := fun a b hab y =>
        ENNReal.ofReal_le_ofReal (by
          dsimp only [truncGreenFun]; split_ifs
          · exact_mod_cast Nat.add_le_add_right hab 1
          · exact min_le_min le_rfl (by exact_mod_cast Nat.add_le_add_right hab 1))
      have hsup : ∫⁻ y in K \ {x}, ENNReal.ofReal (ballGreenKernel (m + 3) x y) ∂μ =
          ⨆ n : ℕ, ∫⁻ y in K \ {x}, ENNReal.ofReal (truncGreenFun m x (n + 1 : ℝ) y) ∂μ := by
        rw [← lintegral_iSup hmeas hmono]
        refine setLIntegral_congr_fun (hK.measurableSet.diff (measurableSet_singleton x))
          fun y hy => ?_
        have hyx : y ≠ x := hy.2
        refine le_antisymm ?_ (iSup_le fun n => by
          simp only [truncGreenFun, hyx, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
        obtain ⟨N, hN⟩ := exists_nat_gt (ballGreenKernel (m + 3) x y)
        refine le_iSup_of_le N ?_; simp only [truncGreenFun, hyx, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by rw [min_eq_left (by linarith)])
      rw [hsup]
      exact iSup_le fun n => (lintegral_mono_set sdiff_subset).trans (htrunc_le1 hx (by positivity))
    have hnull : μ (K \ {x})ᶜ = 0 := le_antisymm ((measure_mono (t := Kᶜ ∪ {x}) fun y hy => by
      by_cases hyK : y ∈ K
      · exact Or.inr (by_contra fun h => hy ⟨hyK, h⟩)
      · exact Or.inl hyK).trans ((measure_union_le _ _).trans (by
        rw [hμ_compl, hμ_sing x, add_zero]))) zero_le
    have hpot_eq : extendedNewtonianPotential (m + 3) μ x =
        ∫⁻ y in K \ {x}, ENNReal.ofReal (newtonianKernel (m + 3) (x - y)) ∂μ := by
      rw [extendedNewtonianPotential]
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := K \ {x})
        (by rw [ae_iff]; exact hnull)]
    rw [hpot_eq]
    calc ∫⁻ y in K \ {x}, ENNReal.ofReal (newtonianKernel (m + 3) (x - y)) ∂μ
        ≤ ∫⁻ y in K \ {x}, ENNReal.ofReal κθ⁻¹ * ENNReal.ofReal (ballGreenKernel (m + 3) x y) ∂μ :=
          setLIntegral_mono_ae' (hK.measurableSet.diff (measurableSet_singleton x))
            (.of_forall fun y hy => by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hκθ_pos.le)]
              exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hκθ_pos).mpr (by
                simpa [κθ] using lower_bound_ballGreenKernel_of_mem_closedBall
                  hθ0 hθ1 hx (hKθ hy.1) (Ne.symm hy.2))))
      _ = ENNReal.ofReal κθ⁻¹ * ∫⁻ y in K \ {x}, ENNReal.ofReal (ballGreenKernel (m + 3) x y) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal κθ⁻¹ := (mul_le_mul_of_nonneg_left hgreen_le1 zero_le).trans_eq (mul_one _)
  have hpot_all : ∀ x : ESp m,
      extendedNewtonianPotential (m + 3) μ x ≤ ENNReal.ofReal (κθ⁻¹ * (2 : ℝ) ^ (m + 1)) := by
    intro x
    obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn hK_ne (f := fun y => dist x y)
      (continuous_const.dist continuous_id).continuousOn
    have hle_p : extendedNewtonianPotential (m + 3) μ x ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * extendedNewtonianPotential (m + 3) μ p := by
      rw [extendedNewtonianPotential, extendedNewtonianPotential,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (((show ∀ᵐ y ∂μ, y ∈ K by rw [ae_iff]; exact hμ_compl).and
        (show ∀ᵐ y ∂μ, y ≠ p by rw [ae_iff]; simpa using hμ_sing p)).mono fun y ⟨hyK, hyp⟩ => ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (newtonianKernel_le_two_pow_mul hyp (by simpa [dist_eq_norm] using hpmin hyK))
    exact (hle_p.trans (mul_le_mul_of_nonneg_left (hpot_θ p (hKθ hpK)) zero_le)).trans_eq (by
      rw [mul_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκθ_pos.le)])
  set c : ℝ := κθ / (2 : ℝ) ^ (m + 1); have hc_pos : 0 < c := by positivity
  refine ⟨ENNReal.ofReal c • μ, Measure.Regular.smul ENNReal.ofReal_ne_top,
    by simp [hμ_compl], by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμK_lt,
    fun x => by simp [hμ_sing x], ?_, fun x => ?_⟩
  · rw [measureReal_def, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def, hμK_real]
  · rw [extendedNewtonianPotential, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (hpot_all x) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc_pos.le, show c * (κθ⁻¹ * (2 : ℝ) ^ (m + 1)) = 1 by
      dsimp [c]; field_simp [hκθ_pos.ne'], ENNReal.ofReal_one]

/-! ### Section 3: Egorov, Evans--Vasilesco Continuity, and Harmonicity -/

private def truncNewtonKernel (m n : ℕ) (r : ℝ) : ℝ :=
  newtonConst (m + 3) * (max r (1 / (n + 1 : ℝ))) ^ (2 - ((m + 3 : ℕ) : ℝ))

private def truncNewtonPot (m : ℕ) (ρ : Measure (ESp m)) (n : ℕ) (x : ESp m) : ℝ :=
  ∫ y, truncNewtonKernel m n ‖x - y‖ ∂ρ

private lemma truncNewtonKernel_nonneg (m n : ℕ) (r : ℝ) : 0 ≤ truncNewtonKernel m n r :=
  mul_nonneg (newtonConst_pos m).le
    (Real.rpow_nonneg (le_trans (by positivity) (le_max_right _ _)) _)

private lemma truncNewtonKernel_le (m n : ℕ) (r : ℝ) :
    truncNewtonKernel m n r ≤ newtonConst (m + 3) * (1 / (n + 1 : ℝ)) ^ (2 - ((m + 3 : ℕ) : ℝ)) :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (rpow_exp_nonpos m))
    (newtonConst_pos m).le

private lemma continuous_truncNewtonKernel (m n : ℕ) : Continuous (truncNewtonKernel m n) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ =>
    Or.inl (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne')

private lemma continuous_truncNewtonPot {ρ : Measure (ESp m)} (hρ_fin : ρ univ < ⊤) (n : ℕ) :
    Continuous (truncNewtonPot m ρ n) :=
  continuous_of_dominated
    (bound := fun _ => newtonConst (m + 3) * (1 / (n + 1 : ℝ)) ^ (2 - ((m + 3 : ℕ) : ℝ)))
    (fun x => ((continuous_truncNewtonKernel m n).comp
      (continuous_const.sub continuous_id).norm).aestronglyMeasurable)
    (fun x => .of_forall fun y => by
      rw [Real.norm_of_nonneg (truncNewtonKernel_nonneg m n _)]; exact truncNewtonKernel_le m n _)
    (integrable_const_iff.mpr (Or.inr ⟨hρ_fin⟩))
    (.of_forall fun y => (continuous_truncNewtonKernel m n).comp
      (continuous_id.sub continuous_const).norm)

private lemma tendsto_and_lsc_newtonPot {ρ : Measure (ESp m)} (hρ_fin : ρ univ < ⊤)
    (hρ_sing : ∀ x, ρ {x} = 0)
    (hρ_lt : ∀ x, extendedNewtonianPotential (m + 3) ρ x < ⊤) :
    (∀ x, Tendsto (fun n => truncNewtonPot m ρ n x) atTop
      (𝓝 (newtonianPotential (m + 3) ρ x))) ∧
    LowerSemicontinuous (newtonianPotential (m + 3) ρ) := by
  have htrunc_mono : ∀ r, Monotone fun n => truncNewtonKernel m n r := fun r a b hab =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (max_le_max_left r (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1)))
      (rpow_exp_nonpos m)) (newtonConst_pos m).le
  have htrunc_cont : ∀ n x, Continuous fun y : ESp m => truncNewtonKernel m n ‖x - y‖ :=
    fun n x => (continuous_truncNewtonKernel m n).comp (continuous_const.sub continuous_id).norm
  have htrunc_int : ∀ n x, Integrable (fun y => truncNewtonKernel m n ‖x - y‖) ρ := fun n x =>
    (integrable_const_iff.mpr (Or.inr ⟨hρ_fin⟩)).mono' (htrunc_cont n x).aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_of_nonneg (truncNewtonKernel_nonneg m n _)]; exact truncNewtonKernel_le m n _)
  have hsup_e : ∀ x, ⨆ n : ℕ, ENNReal.ofReal (truncNewtonPot m ρ n x) =
      extendedNewtonianPotential (m + 3) ρ x := fun x => by
    simp_rw [truncNewtonPot, ofReal_integral_eq_lintegral_ofReal (htrunc_int _ x)
      (.of_forall fun _ => truncNewtonKernel_nonneg m _ _)]
    rw [← lintegral_iSup (f := fun n y => ENNReal.ofReal (truncNewtonKernel m n ‖x - y‖))
      (fun n => ENNReal.measurable_ofReal.comp (htrunc_cont n x).measurable)
      (fun a b hab y => ENNReal.ofReal_le_ofReal (htrunc_mono _ hab)), extendedNewtonianPotential]
    refine lintegral_congr_ae ?_
    filter_upwards [show ∀ᵐ y ∂ρ, y ≠ x by rw [ae_iff]; simpa using hρ_sing x] with y hy
    have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (by
      rw [newtonianKernel_eq_newtonConst_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hd_pos (le_max_left _ _) (rpow_exp_nonpos m))
        (newtonConst_pos m).le)) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖x - y‖)
    refine le_iSup_of_le N ?_
    have hle : 1 / (N + 1 : ℝ) ≤ ‖x - y‖ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hd_pos).mp hN]
    exact ENNReal.ofReal_le_ofReal
      (by simp only [truncNewtonKernel, max_eq_left hle, newtonianKernel_eq_newtonConst_mul]; rfl)
  have hmono_u : ∀ x, Monotone fun n => truncNewtonPot m ρ n x :=
    fun x a b hab => integral_mono (htrunc_int a x) (htrunc_int b x) fun y => htrunc_mono _ hab
  have hu_le : ∀ x n, truncNewtonPot m ρ n x ≤ newtonianPotential (m + 3) ρ x := fun x n => by
    have hnn : 0 ≤ truncNewtonPot m ρ n x := integral_nonneg fun _ => truncNewtonKernel_nonneg m n _
    rw [newtonianPotential, ← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono (hρ_lt x).ne
      (hsup_e x ▸ le_iSup (fun k => ENNReal.ofReal (truncNewtonPot m ρ k x)) n)
  have htend : ∀ x, Tendsto (fun n => truncNewtonPot m ρ n x) atTop
      (𝓝 (newtonianPotential (m + 3) ρ x)) := fun x =>
    ((ENNReal.continuousAt_toReal (hρ_lt x).ne).tendsto.comp (hsup_e x ▸ tendsto_atTop_iSup
      fun a b hab => ENNReal.ofReal_le_ofReal (hmono_u x hab))).congr fun n =>
      ENNReal.toReal_ofReal (integral_nonneg fun _ => truncNewtonKernel_nonneg m n _)
  refine ⟨htend, ?_⟩
  rw [show newtonianPotential (m + 3) ρ = fun x => ⨆ n, truncNewtonPot m ρ n x from funext fun x =>
    tendsto_nhds_unique (htend x) (tendsto_atTop_ciSup (hmono_u x)
      ⟨newtonianPotential (m + 3) ρ x, by rintro _ ⟨n, rfl⟩; exact hu_le x n⟩)]
  exact lowerSemicontinuous_ciSup
    (fun x => ⟨newtonianPotential (m + 3) ρ x, by rintro _ ⟨n, rfl⟩; exact hu_le x n⟩)
    fun n => (continuous_truncNewtonPot hρ_fin n).lowerSemicontinuous

private lemma measurable_newtonianKernel_sub (m : ℕ) (x : ESp m) :
    Measurable fun y : ESp m => newtonianKernel (m + 3) (x - y) :=
  (TauCeti.measurable_newtonianKernel (m + 3)).comp (measurable_const.sub measurable_id)

private lemma newtonPot_eq_integral_aux (ρ : Measure (ESp m)) (x : ESp m) :
    newtonianPotential (m + 3) ρ x = ∫ y, newtonianKernel (m + 3) (x - y) ∂ρ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => newtonianKernel_nonneg m (x - y))
    (measurable_newtonianKernel_sub m x).aestronglyMeasurable,
    newtonianPotential, extendedNewtonianPotential]

private lemma integrable_newtonianKernel_of_lt_top {ρ : Measure (ESp m)}
    (hρ_lt : ∀ x, extendedNewtonianPotential (m + 3) ρ x < ⊤) (x : ESp m) :
    Integrable (fun y => newtonianKernel (m + 3) (x - y)) ρ :=
  ⟨(measurable_newtonianKernel_sub m x).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => newtonianKernel_nonneg m (x - y))]
    exact hρ_lt x⟩

private lemma continuous_newtonPot_of_continuousOn_support_aux {ν : Measure (ESp m)}
    {L : Set (ESp m)} (hL : IsCompact L) (hν_compl : ν Lᶜ = 0) (hν_fin : ν univ < ⊤)
    (hν_sing : ∀ x, ν {x} = 0)
    (hν_lt : ∀ x, extendedNewtonianPotential (m + 3) ν x < ⊤)
    (hcont_L : ContinuousOn (newtonianPotential (m + 3) ν) L) :
    Continuous (newtonianPotential (m + 3) ν) := by
  have hCN_pos := newtonConst_pos m
  have hcont_away : ∀ (x₀ : ESp m) (S : Set (ESp m)) (hS : MeasurableSet S) (r : ℝ),
      0 < r → (∀ y ∈ S ∩ L, 2 * r ≤ ‖x₀ - y‖) →
      ContinuousAt (fun x => ∫ y in S, newtonianKernel (m + 3) (x - y) ∂ν) x₀ :=
    fun x₀ S hS r hr hdist => by
      have hfinS : (ν.restrict S) univ < ⊤ := by
        rw [Measure.restrict_apply_univ]; exact (measure_mono (subset_univ S)).trans_lt hν_fin
      have hmemL : ∀ᵐ y ∂ν.restrict S, y ∈ S ∩ L := by
        filter_upwards [ae_restrict_mem hS,
          ae_restrict_of_ae (show ∀ᵐ y ∂ν, y ∈ L by rw [ae_iff]; exact hν_compl)]
          with y a b using ⟨a, b⟩
      refine continuousAt_of_dominated
        (bound := fun _ => newtonConst (m + 3) * r ^ (2 - ((m + 3 : ℕ) : ℝ)))
        (.of_forall fun x => (measurable_newtonianKernel_sub m x).aestronglyMeasurable)
        (eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx => hmemL.mono fun y hy => by
          rw [Real.norm_of_nonneg (newtonianKernel_nonneg m _), newtonianKernel_eq_newtonConst_mul]
          have htri := norm_add_le (x₀ - x) (x - y)
          rw [sub_add_sub_cancel, norm_sub_rev x₀ x] at htri
          have hx0 : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr (by linarith [hdist y hy]) (rpow_exp_nonpos m))
            hCN_pos.le)
        (integrable_const_iff.mpr (Or.inr ⟨hfinS⟩))
        (hmemL.mono fun y hy => by
          have hne : x₀ - y ≠ 0 := fun h0 => by
            have := hdist y hy; rw [h0, norm_zero] at this; linarith
          exact (TauCeti.contDiffAt_newtonianKernel (m + 3) hne).continuousAt.comp
            (f := fun x => x - y) (continuous_id.sub continuous_const).continuousAt)
  rw [continuous_iff_continuousAt]; intro x₀
  by_cases hx₀ : x₀ ∈ L
  · rw [Metric.continuousAt_iff]; intro ε hε
    set κ : ℝ := ε / (4 * (2 : ℝ) ^ (m + 1) + 4)
    have hκ : 0 < κ := by positivity
    have hsmall : ∃ δ : ℝ, 0 < δ ∧
        ∫ y in ball x₀ (2 * δ), newtonianKernel (m + 3) (x₀ - y) ∂ν < κ := by
      have htend : Tendsto (fun n : ℕ => ∫ y, (ball x₀ (1 / (n + 1 : ℝ))).indicator
            (fun z => newtonianKernel (m + 3) (x₀ - z)) y ∂ν) atTop (𝓝 0) := by
        have ht0 := tendsto_integral_of_dominated_convergence
          (bound := fun y => newtonianKernel (m + 3) (x₀ - y))
          (fun _ => (integrable_newtonianKernel_of_lt_top hν_lt x₀).aestronglyMeasurable.indicator
            measurableSet_ball)
          (integrable_newtonianKernel_of_lt_top hν_lt x₀)
          (fun n => .of_forall fun y => by
            by_cases hy : y ∈ ball x₀ (1 / (n + 1 : ℝ))
            · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (newtonianKernel_nonneg m _)]
            · rw [Set.indicator_of_notMem hy, norm_zero]; exact newtonianKernel_nonneg m _)
          ((show ∀ᵐ y ∂ν, y ≠ x₀ by rw [ae_iff]; simpa using hν_sing x₀).mono fun y hy => by
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist y x₀)
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
            have hnot : y ∉ ball x₀ (1 / (n + 1 : ℝ)) := by
              rw [mem_ball, not_lt, div_le_iff₀ (by positivity)]
              nlinarith [(div_lt_iff₀ (dist_pos.mpr hy)).mp hN,
                show (N : ℝ) ≤ n + 1 by exact_mod_cast (by omega : N ≤ n + 1)]
            dsimp only; rw [Set.indicator_of_notMem hnot])
        simpa only [integral_zero] using ht0
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hκ)).exists
      refine ⟨1 / (2 * (N + 1 : ℝ)), by positivity, ?_⟩
      rw [show 2 * (1 / (2 * (N + 1 : ℝ))) = 1 / (N + 1 : ℝ) by field_simp,
        ← integral_indicator measurableSet_ball]; exact hN
    obtain ⟨δ, hδ, hvin_x₀⟩ := hsmall
    let vIn : ESp m → ℝ := fun x => ∫ y in ball x₀ (2 * δ), newtonianKernel (m + 3) (x - y) ∂ν
    let vOut : ESp m → ℝ := fun x => ∫ y in (ball x₀ (2 * δ))ᶜ, newtonianKernel (m + 3) (x - y) ∂ν
    have hv_split : ∀ x, newtonianPotential (m + 3) ν x = vIn x + vOut x := fun x => by
      rw [newtonPot_eq_integral_aux]
      exact (integral_add_compl measurableSet_ball
        (integrable_newtonianKernel_of_lt_top hν_lt x)).symm
    obtain ⟨η₁, hη₁, hη₁_out⟩ := Metric.continuousAt_iff.mp
      (hcont_away x₀ (ball x₀ (2 * δ))ᶜ measurableSet_ball.compl δ hδ fun y hy => by
        simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp (mem_ball.not.mp hy.1)) κ hκ
    obtain ⟨η₂, hη₂, hη₂_L⟩ := Metric.continuousWithinAt_iff.mp (hcont_L x₀ hx₀) κ hκ
    set η : ℝ := min (min δ (η₁ / 2)) (η₂ / 2)
    refine ⟨η, lt_min (lt_min hδ (half_pos hη₁)) (half_pos hη₂), fun x hx => ?_⟩
    obtain ⟨p, hpL, hpmin⟩ := hL.exists_isMinOn ⟨x₀, hx₀⟩ (f := fun y => dist x y)
      (continuous_const.dist continuous_id).continuousOn
    have hxx₀ : ‖x - x₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hx
    have hpx₀ : dist p x₀ < 2 * η := by
      have htri := norm_add_le (p - x) (x - x₀); rw [sub_add_sub_cancel, norm_sub_rev p x] at htri
      rw [dist_eq_norm]; linarith [show ‖x - p‖ ≤ ‖x - x₀‖ by simpa [dist_eq_norm] using hpmin hx₀]
    have hvIn_x_le : vIn x ≤ (2 : ℝ) ^ (m + 1) * vIn p := by
      dsimp only [vIn]; rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict
        (integrable_newtonianKernel_of_lt_top hν_lt x).integrableOn
        ((integrable_newtonianKernel_of_lt_top hν_lt p).const_mul _).integrableOn
        (ae_restrict_of_ae ?_)
      filter_upwards [show ∀ᵐ y ∂ν, y ∈ L by rw [ae_iff]; exact hν_compl,
        show ∀ᵐ y ∂ν, y ≠ p by rw [ae_iff]; simpa using hν_sing p] with y hyL hyp
      exact newtonianKernel_le_two_pow_mul hyp (by simpa [dist_eq_norm] using hpmin hyL)
    have hη1 : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hp_out : |vOut p - vOut x₀| < κ :=
      by simpa [Real.dist_eq] using hη₁_out (hpx₀.trans_le (by linarith))
    have hx_out : |vOut x - vOut x₀| < κ :=
      by simpa [Real.dist_eq] using hη₁_out (by rw [dist_eq_norm]; linarith)
    have hp_v : |newtonianPotential (m + 3) ν p - newtonianPotential (m + 3) ν x₀| < κ := by
      simpa [Real.dist_eq] using hη₂_L hpL
        (hpx₀.trans_le (by linarith [min_le_right (min δ (η₁ / 2)) (η₂ / 2)]))
    have hvIn_p : vIn p < 3 * κ :=
      by linarith [hv_split p, hv_split x₀, (abs_lt.mp hp_v).2, (abs_lt.mp hp_out).1]
    have hvIn_x_lt : vIn x < 3 * (2 : ℝ) ^ (m + 1) * κ := by
      linarith [mul_lt_mul_of_pos_left hvIn_p (show (0 : ℝ) < (2 : ℝ) ^ (m + 1) by positivity)]
    have hvIn_nn : 0 ≤ vIn x ∧ 0 ≤ vIn x₀ :=
      ⟨setIntegral_nonneg measurableSet_ball fun _ _ => newtonianKernel_nonneg m _,
        setIntegral_nonneg measurableSet_ball fun _ _ => newtonianKernel_nonneg m _⟩
    have hκ_eq : (4 * (2 : ℝ) ^ (m + 1) + 4) * κ = ε := by
      dsimp [κ]; field_simp [(by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ (m + 1) + 4).ne']
    rw [Real.dist_eq, hv_split x, hv_split x₀, abs_lt]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    constructor <;>
      nlinarith [(abs_lt.mp hx_out).1, (abs_lt.mp hx_out).2, hvin_x₀, hvIn_x_lt, hκ_eq]
  · obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hL.isClosed.isOpen_compl.mem_nhds hx₀)
    have hcont := hcont_away x₀ univ MeasurableSet.univ (ρ / 2) (half_pos hρ) fun y hy => by
      have hle := not_lt.mp (mem_ball.not.mp fun hm => hρ_sub hm hy.2)
      rw [dist_eq_norm, norm_sub_rev] at hle; linarith
    exact (show newtonianPotential (m + 3) ν = fun x =>
        ∫ y in univ, newtonianKernel (m + 3) (x - y) ∂ν from
      funext fun x => by rw [newtonPot_eq_integral_aux, Measure.restrict_univ]) ▸ hcont

private lemma harmonicOnNhd_newtonPot_compl_aux {ν : Measure (ESp m)} {L : Set (ESp m)}
    (hL : IsCompact L) (hν_compl : ν Lᶜ = 0) (hν_fin : ν univ < ⊤)
    (hcont : Continuous (newtonianPotential (m + 3) ν)) :
    HarmonicOnNhd (newtonianPotential (m + 3) ν) Lᶜ := by
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) hL.isClosed.isOpen_compl
    hcont.continuousOn fun x hx => ?_
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp (hL.isClosed.isOpen_compl.mem_nhds hx)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (R / 2) := Ioo_mem_nhdsGT (half_pos hR)
  refine (hev.mono fun r hr => ?_).frequently
  set μb := volume.restrict (ball x r); set νL := ν.restrict L
  have hball_fin : μb univ < ⊤ := by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
  have hνL_fin : νL univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact (measure_mono (subset_univ L)).trans_lt hν_fin
  have : IsFiniteMeasure μb := ⟨hball_fin⟩; have : IsFiniteMeasure νL := ⟨hνL_fin⟩
  have hint_prod : Integrable (fun p : ESp m × ESp m => newtonianKernel (m + 3) (p.1 - p.2))
      (μb.prod νL) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ESp m × ESp m => newtonianKernel (m + 3) (p.1 - p.2)) (μb.prod νL) :=
      ((TauCeti.measurable_newtonianKernel (m + 3)).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    refine (integrable_const_iff (c := newtonConst (m + 3) * (R / 2) ^ (2 - ((m + 3 : ℕ) : ℝ)))
      |>.mpr (Or.inr ⟨by rw [← univ_prod_univ, Measure.prod_prod]
                         exact ENNReal.mul_lt_top hball_fin hνL_fin⟩)).mono' hmeas ?_
    have hmem : ∀ᵐ p ∂(μb.prod νL), p.1 ∈ ball x r ∧ p.2 ∈ L :=
      (Measure.ae_prod_iff_ae_ae
        ((isOpen_ball (x := x) (ε := r)).measurableSet.prod hL.measurableSet)).mpr
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz =>
          (ae_restrict_mem (μ := ν) hL.measurableSet).mono fun y hy => ⟨hz, hy⟩)
    filter_upwards [hmem] with ⟨z, y⟩ ⟨hz, hy⟩
    rw [Real.norm_of_nonneg (newtonianKernel_nonneg m _), newtonianKernel_eq_newtonConst_mul]
    have hxy : R ≤ ‖x - y‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp (mem_ball.not.mp fun hm => hR_sub hm hy)
    have hzx : ‖z - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := norm_add_le (x - z) (z - y); rw [sub_add_sub_cancel, norm_sub_rev x z] at htri
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hR) (by linarith [hr.2]) (rpow_exp_nonpos m))
      (newtonConst_pos m).le
  have hν_eq : ν = νL := (Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν_compl)).symm
  rw [setAverage_eq, smul_eq_mul, show ∫ z in ball x r, newtonianPotential (m + 3) ν z ∂volume =
      ∫ z in ball x r, ∫ y in L, newtonianKernel (m + 3) (z - y) ∂ν ∂volume from
    setIntegral_congr_fun measurableSet_ball fun z _ => by
      rw [newtonPot_eq_integral_aux]; conv_lhs => rw [hν_eq],
    integral_integral_swap hint_prod, ← integral_const_mul]
  rw [setIntegral_congr_fun hL.measurableSet fun y hy => by
    have hharm_y : HarmonicOnNhd (fun z => newtonianKernel (m + 3) (z - y)) (closedBall x r) :=
      fun z hz => by
        have hne : z - y ≠ 0 := fun h0 =>
          hR_sub (closedBall_subset_ball (by linarith [hr.2]) hz) (sub_eq_zero.mp h0 ▸ hy)
        simpa [sub_eq_add_neg] using (TauCeti.harmonicAt_comp_add_right_iff
          (f := newtonianKernel (m + 3)) (x := z) (a := -y)).2
          (TauCeti.harmonicOnNhd_newtonianKernel (m + 3) (z - y) hne)
    simpa [setAverage_eq, smul_eq_mul] using hharm_y.setAverage_ball_eq hr.1]
  change ∫ y, newtonianKernel (m + 3) (x - y) ∂νL = newtonianPotential (m + 3) ν x
  rw [← hν_eq, ← newtonPot_eq_integral_aux]

end InternalCore

/-! ### Section 4: Public Potential Theory and Capacitary Potential Theorems -/
section PublicAPI
/-- Bochner integral representation of a finite Newtonian potential in dimensions `n ≥ 3`. -/
theorem newtonianPotential_eq_integral {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianPotential n μ x = ∫ y, newtonianKernel n (x - y) ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact newtonPot_eq_integral_aux μ x

/-- A finite, non-atomic measure with finite Newtonian potential induces a lower semicontinuous
potential in dimensions `n ≥ 3`. -/
theorem lowerSemicontinuous_newtonianPotential {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ_fin : μ univ < ⊤)
    (hμ_sing : ∀ x, μ {x} = 0) (hμ_lt : ∀ x, extendedNewtonianPotential n μ x < ⊤) :
    LowerSemicontinuous (newtonianPotential n μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (tendsto_and_lsc_newtonPot hμ_fin hμ_sing hμ_lt).2

/-- **Evans--Vasilesco Continuity Principle**: for a finite, non-atomic measure `ν` supported on a
compact set `L ⊆ ℝ^n` (`n ≥ 3`) with everywhere finite Newtonian potential, continuity of
`newtonianPotential n ν` restricted to `L` implies global continuity on `ℝ^n`. -/
theorem continuous_newtonianPotential_of_continuousOn {n : ℕ} (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : IsCompact L) (hν_compl : ν Lᶜ = 0) (hν_fin : ν univ < ⊤)
    (hν_sing : ∀ x, ν {x} = 0) (hν_lt : ∀ x, extendedNewtonianPotential n ν x < ⊤)
    (hcont_L : ContinuousOn (newtonianPotential n ν) L) :
    Continuous (newtonianPotential n ν) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact continuous_newtonPot_of_continuousOn_support_aux hL hν_compl hν_fin hν_sing hν_lt hcont_L

/-- Off-support harmonicity of a continuous Newtonian potential of a finite measure supported on a
compact set `L ⊆ ℝ^n` (`n ≥ 3`). -/
theorem harmonicOnNhd_newtonianPotential_compl {n : ℕ} (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : IsCompact L) (hν_compl : ν Lᶜ = 0) (hν_fin : ν univ < ⊤)
    (hcont : Continuous (newtonianPotential n ν)) :
    HarmonicOnNhd (newtonianPotential n ν) Lᶜ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact harmonicOnNhd_newtonPot_compl_aux hL hν_compl hν_fin hcont

/-- **Existence of an Equilibrium Measure** for any compact set `K ⊆ closedBall x₀ r` inside
`ball x₀ R` (`0 < r < R`) in `ℝ^n` (`n ≥ 3`), constructed as a finite, regular, non-atomic Borel
measure supported on `K` whose Newtonian potential is globally bounded by `1` and whose total mass
matches the relative Dirichlet `2`-capacity of `K` in `ball x₀ R` up to the explicit geometric
factor `((1 - r / R) ^ 2 / (1 + (r / R) ^ 2)) / 2 ^ (n - 2)`. -/
theorem exists_equilibrium_measure {n : ℕ} (hn : 3 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKr : K ⊆ closedBall x₀ r) :
    ∃ μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      μ₀.Regular ∧ μ₀ Kᶜ = 0 ∧ μ₀ K < ⊤ ∧ (∀ x, μ₀ {x} = 0) ∧
      μ₀.real K = (((1 - r / R) ^ 2 / (1 + (r / R) ^ 2)) / (2 : ℝ) ^ (n - 2)) *
        (MeasureTheory.dirichletCapacity
          (volume : Measure (EuclideanSpace ℝ (Fin n))) K
          ⟨ball x₀ R, isOpen_ball⟩).toReal ∧
      (∀ x, extendedNewtonianPotential n μ₀ x ≤ 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hR : 0 < R := lt_trans hr hrR; set θ : ℝ := r / R
  have hθ0 : 0 < θ := div_pos hr hR; have hθ1 : θ < 1 := (div_lt_one hR).mpr hrR
  let f : ESp m → ESp m := fun y => R⁻¹ • (y - x₀)
  let e : ESp m ≃ₜ ESp m := (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft x₀)
  have hef : ∀ y, e (f y) = y := fun y => by simp [e, f, smul_inv_smul₀ hR.ne']
  have hfe : ∀ z, f (e z) = z := fun z => by simp [e, f, inv_smul_smul₀ hR.ne']
  let K₀ : Set (ESp m) := f '' K
  have hK₀_cpt : IsCompact K₀ := hK.image ((continuous_id.sub continuous_const).const_smul R⁻¹)
  have hK₀_sub : K₀ ⊆ closedBall (0 : ESp m) θ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa [mem_closedBall, dist_eq_norm] using hKr hy) hR.le
  have hcap_eq : capV m K₀ (unitBallOpen m) =
      ENNReal.ofReal ((R⁻¹) ^ ((m + 3 : ℕ) - 2 : ℝ)) * capV m K ⟨ball x₀ R, isOpen_ball⟩ := by
    have htr := dirichletCapacity_image_add_right (volume : Measure (ESp m)) (-x₀) K
      ⟨ball x₀ R, isOpen_ball⟩
    have hsm := dirichletCapacity_smul_set (n := m + 3) (inv_pos.mpr hR) ((· + (-x₀)) '' K)
      ⟨ball (0 : ESp m) R, isOpen_ball⟩
    have hU : (⟨(R⁻¹ • ·) '' (⟨ball (0 : ESp m) R, isOpen_ball⟩ : Opens (ESp m)),
        (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')).isOpenMap _ isOpen_ball⟩ :
        Opens (ESp m)) = unitBallOpen m := by
      ext z; simp only [Opens.coe_mk, mem_ball_zero_iff]
      refine ⟨fun ⟨w, hw, hwz⟩ => ?_, fun hz => ⟨R • z, ?_, inv_smul_smul₀ hR.ne' z⟩⟩
      · rw [← hwz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        exact (inv_mul_lt_one₀ hR).mpr (mem_ball_zero_iff.mp hw)
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        exact (mul_lt_iff_lt_one_right hR).mpr hz
    have hV : (⟨(· + (-x₀)) '' (⟨ball x₀ R, isOpen_ball⟩ : Opens (ESp m)),
        (Homeomorph.addRight (-x₀)).isOpenMap _ isOpen_ball⟩ : Opens (ESp m)) =
        ⟨ball (0 : ESp m) R, isOpen_ball⟩ := by
      ext z; simp only [Opens.coe_mk]
      exact ⟨fun ⟨y, hy, hyz⟩ => by simpa [mem_ball, dist_eq_norm, ← hyz, sub_eq_add_neg] using hy,
        fun hz => ⟨z + x₀, by simpa [mem_ball, dist_eq_norm] using hz, by abel_nf⟩⟩
    have hsm_K : (R⁻¹ • ·) '' ((· + (-x₀)) '' K) = K₀ := by
      ext z; simp only [mem_image, K₀, f, sub_eq_add_neg]
      exact ⟨fun ⟨w, ⟨y, hy, hyw⟩, hwz⟩ => ⟨y, hy, hwz ▸ hyw ▸ rfl⟩,
        fun ⟨y, hy, hyz⟩ => ⟨y + -x₀, ⟨y, hy, rfl⟩, hyz⟩⟩
    calc capV m K₀ (unitBallOpen m)
        = ENNReal.ofReal ((R⁻¹) ^ ((m + 3 : ℕ) - 2 : ℝ)) *
            capV m ((· + (-x₀)) '' K) ⟨ball (0 : ESp m) R, isOpen_ball⟩ := by
          convert hsm using 2; exacts [hsm_K.symm, hU.symm]
      _ = ENNReal.ofReal ((R⁻¹) ^ ((m + 3 : ℕ) - 2 : ℝ)) * capV m K ⟨ball x₀ R, isOpen_ball⟩ := by
          congr 1; convert htr using 2; exact hV.symm
  by_cases hcap0 : capV m K ⟨ball x₀ R, isOpen_ball⟩ = 0
  · exact ⟨0, Measure.Regular.zero, by simp, by simp, fun _ => by simp,
      by simp [hcap0], fun _ => by simp [extendedNewtonianPotential]⟩
  · have hcap₀_pos : 0 < capV m K₀ (unitBallOpen m) := by
      rw [hcap_eq]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hR) _)).ne'
        hcap0
    obtain ⟨μu, hμu_reg, hμu_compl, hμu_lt, hμu_sing, hμu_mass, hμu_le1⟩ :=
      exists_equilibrium_measure_unitBall hθ0 hθ1 hK₀_cpt hK₀_sub hcap₀_pos
    let cR : ℝ := R ^ (m + 1); have hcR_pos : 0 < cR := pow_pos hR _
    let μ₀ : Measure (ESp m) := ENNReal.ofReal cR • μu.map e
    have hpre_K : e ⁻¹' K = K₀ := by
      ext z; exact ⟨fun hz => ⟨e z, hz, hfe z⟩, fun ⟨y, hy, hyz⟩ => by
        rw [← hyz, mem_preimage, hef]; exact hy⟩
    have hpre_pt : ∀ x : ESp m, e ⁻¹' {x} = {f x} := fun x => by
      ext z; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hz => hz ▸ (hfe z).symm, fun hz => hz ▸ hef x⟩
    have hmap_reg : (μu.map e).Regular := by have := hμu_reg; exact Measure.Regular.map e
    refine ⟨μ₀, hmap_reg.smul ENNReal.ofReal_ne_top, ?_, ?_, ?_, ?_, ?_⟩
    · simp [μ₀, Measure.map_apply e.continuous.measurable hK.measurableSet.compl, hpre_K, hμu_compl]
    · simp only [μ₀, _root_.smul_apply, smul_eq_mul,
        Measure.map_apply e.continuous.measurable hK.measurableSet, hpre_K]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμu_lt
    · intro x; simp [μ₀, Measure.map_apply e.continuous.measurable (measurableSet_singleton x),
        hpre_pt x, hμu_sing]
    · have hreal_map : (μu.map e).real K = μu.real K₀ := by
        rw [measureReal_def, Measure.map_apply e.continuous.measurable hK.measurableSet, hpre_K,
          ← measureReal_def]
      rw [measureReal_def, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hcR_pos.le, ← measureReal_def, hreal_map, hμu_mass, hcap_eq,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr hR.le) _),
        show ((m + 3 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, show m + 3 - 2 = m + 1 by omega]
      rw [show cR * (((1 - θ) ^ 2 / (1 + θ ^ 2)) / (2 : ℝ) ^ (m + 1) *
            ((R ^ (m + 1))⁻¹ * (capV m K ⟨ball x₀ R, isOpen_ball⟩).toReal)) =
          ((1 - r / R) ^ 2 / (1 + (r / R) ^ 2)) / (2 : ℝ) ^ (m + 1) * (cR * (R ^ (m + 1))⁻¹) *
            (capV m K ⟨ball x₀ R, isOpen_ball⟩).toReal by dsimp [θ]; ring,
        mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one]
    · intro x
      rw [extendedNewtonianPotential, lintegral_smul_measure, smul_eq_mul,
        lintegral_map (f := fun y => ENNReal.ofReal (newtonianKernel (m + 3) (x - y)))
          (ENNReal.measurable_ofReal.comp (measurable_newtonianKernel_sub m x))
          e.continuous.measurable]
      have hscale : ∫⁻ z, ENNReal.ofReal (newtonianKernel (m + 3) (x - e z)) ∂μu =
          ENNReal.ofReal (R ^ (2 - ((m + 3 : ℕ) : ℝ))) *
            extendedNewtonianPotential (m + 3) μu (f x) := by
        rw [extendedNewtonianPotential, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        have hdiff : x - e z = R • (f x - z) := by
          change x - (x₀ + R • z) = R • (R⁻¹ • (x - x₀) - z)
          simp only [smul_sub, smul_inv_smul₀ hR.ne']; abel
        rw [hdiff, newtonianKernel_smul, Real.norm_of_nonneg hR.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hcR_pos.le,
        show cR * R ^ (2 - ((m + 3 : ℕ) : ℝ)) = 1 by
          dsimp [cR]; rw [rpow_exp_eq, Real.rpow_neg hR.le, Real.rpow_natCast]
          exact mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),
        ENNReal.ofReal_one, one_mul]
      exact hμu_le1 (f x)

/-- **General Continuous Capacitary Potential Theorem**: for every dimension `n ≥ 3` and radii
`0 < r < R`, `0 ≤ r₁`, `3 * r + 2 * r₁ ≤ r₂`, there exists a constant `c₀ > 0` (independent of `x₀`
and `K`) such that every compact set `K ⊆ closedBall x₀ r` admits a globally continuous potential
`v : ℝ^n → ℝ` that is harmonic on `Kᶜ`, satisfies `0 ≤ v ≤ 1`, is bounded below on
`closedBall x₀ r₁` by `γ ≥ c₀ * cap_2(K, ball x₀ R).toReal` (`0 ≤ γ ≤ 1`), and decays to at most
`γ / 2` outside `ball x₀ r₂`. -/
theorem exists_continuous_capacitary_potential
    {n : ℕ} (hn : 3 ≤ n) {r R r₁ r₂ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hr₁ : 0 ≤ r₁) (hr₂ : 3 * r + 2 * r₁ ≤ r₂) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {K : Set (EuclideanSpace ℝ (Fin n))},
        IsCompact K → K ⊆ closedBall x₀ r →
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          Continuous v ∧ HarmonicOnNhd v Kᶜ ∧ (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
          ∃ γ : ℝ, c₀ * (MeasureTheory.dirichletCapacity
              (volume : Measure (EuclideanSpace ℝ (Fin n))) K ⟨ball x₀ R, isOpen_ball⟩).toReal ≤ γ ∧
            0 ≤ γ ∧ γ ≤ 1 ∧ (∀ x ∈ closedBall x₀ r₁, γ ≤ v x) ∧
            (∀ x, r₂ ≤ ‖x - x₀‖ → v x ≤ γ / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hCN_pos := newtonConst_pos m; have hR : 0 < R := lt_trans hr hrR
  have hr1r : 0 < r₁ + r := by linarith
  set c_eq : ℝ := ((1 - r / R) ^ 2 / (1 + (r / R) ^ 2)) / (2 : ℝ) ^ (m + 1)
  have hc_eq_pos : 0 < c_eq := by
    have : 0 < 1 - r / R := sub_pos.mpr ((div_lt_one hR).mpr hrR); positivity
  set c₀ : ℝ := (newtonConst (m + 3) / 2) * (r₁ + r) ^ (2 - ((m + 3 : ℕ) : ℝ)) * c_eq
  refine ⟨c₀, by positivity, fun x₀ {K} hK hKr => ?_⟩
  set capK : ℝ≥0∞ := capV m K ⟨ball x₀ R, isOpen_ball⟩
  by_cases hcap0 : capK = 0
  · exact ⟨fun _ => 0, continuous_const, harmonicOnNhd_const 0, fun _ => ⟨le_rfl, zero_le_one⟩,
      0, by change c₀ * capK.toReal ≤ 0; simp [hcap0], le_rfl, zero_le_one,
      fun _ _ => le_rfl, fun _ _ => by norm_num⟩
  · have hcap_pos : 0 < capK := pos_iff_ne_zero.mpr hcap0
    obtain ⟨μ₀, hμ₀_reg, hμ₀_compl, hμ₀K_lt, hμ₀_sing, hμ₀_mass, hμ₀_le1⟩ :=
      exists_equilibrium_measure (by omega) x₀ hr hrR hK hKr
    have hμ₀_fin : μ₀ univ < ⊤ := by
      rwa [← union_compl_self K, measure_union disjoint_compl_right hK.measurableSet.compl,
        hμ₀_compl, add_zero]
    have hcapK_lt : capK < ⊤ := dirichletCapacity_ball_lt_top m x₀ hrR hKr
    have hμ₀K_pos : 0 < μ₀ K := (ENNReal.toReal_pos_iff.mp (by
      rw [← measureReal_def, hμ₀_mass, show m + 3 - 2 = m + 1 by omega]
      exact mul_pos hc_eq_pos (ENNReal.toReal_pos hcap_pos.ne' hcapK_lt.ne))).1
    have hμ₀_lt : ∀ x, extendedNewtonianPotential (m + 3) μ₀ x < ⊤ :=
      fun x => (hμ₀_le1 x).trans_lt ENNReal.one_lt_top
    obtain ⟨htend_μ₀, hlsc_μ₀⟩ := tendsto_and_lsc_newtonPot hμ₀_fin hμ₀_sing hμ₀_lt
    set εE : ℝ≥0∞ := ENNReal.ofReal (1 / 4) * μ₀ K
    have hεE_pos : 0 < εE := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hμ₀K_pos.ne'
    obtain ⟨t, htK, ht_meas, ht_le, hunif⟩ := MeasureTheory.tendstoUniformlyOn_of_ae_tendsto
      (fun n => (continuous_truncNewtonPot hμ₀_fin n).stronglyMeasurable)
      hlsc_μ₀.measurable.stronglyMeasurable hK.measurableSet hμ₀K_lt.ne
      (.of_forall fun x _ => htend_μ₀ x) hεE_pos
    have hir : Measure.InnerRegularCompactLTTop μ₀ :=
      ⟨hμ₀_reg.innerRegular.measurableSet_of_isOpen (fun _ _ hs hU => hs.diff hU)⟩
    obtain ⟨L, hLKt, hL_cpt, hdiff_lt⟩ := @MeasurableSet.exists_isCompact_sdiff_lt _ _ _ _ _ _ hir
      (K \ t) (hK.measurableSet.diff ht_meas) ((measure_mono sdiff_subset).trans_lt hμ₀K_lt).ne
      εE hεE_pos.ne'
    have hLK : L ⊆ K := hLKt.trans sdiff_subset
    have hL_mass : (1 / 2 : ℝ) * μ₀.real K ≤ μ₀.real L := by
      have hK_le : μ₀ K ≤ ENNReal.ofReal (1 / 2) * μ₀ K + μ₀ L := by
        have hsub : K ⊆ (t ∪ (K \ t) \ L) ∪ L := fun y hy => by
          by_cases hyt : y ∈ t; · exact Or.inl (Or.inl hyt)
          · by_cases hyL : y ∈ L; · exact Or.inr hyL
            · exact Or.inl (Or.inr ⟨⟨hy, hyt⟩, hyL⟩)
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
          (((measure_union_le _ _).trans (add_le_add ht_le hdiff_lt.le)).trans_eq (by
            dsimp [εE]; rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
          le_rfl))
      have hL_lt : μ₀ L < ⊤ := (measure_mono hLK).trans_lt hμ₀K_lt
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ₀K_lt.ne, hL_lt.ne⟩) hK_le
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ₀K_lt.ne) hL_lt.ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
      simp only [measureReal_def] at *; linarith
    have hcont_μ₀_L : ContinuousOn (newtonianPotential (m + 3) μ₀) L :=
      (hunif.mono hLKt).continuousOn
        (.of_forall fun n => (continuous_truncNewtonPot hμ₀_fin n).continuousOn)
    have hres_props : ∀ S : Set (ESp m), (μ₀.restrict S) univ < ⊤ ∧
        (∀ x, (μ₀.restrict S) {x} = 0) ∧
        (∀ x, extendedNewtonianPotential (m + 3) (μ₀.restrict S) x ≤ 1) ∧
        (∀ x, extendedNewtonianPotential (m + 3) (μ₀.restrict S) x < ⊤) := fun S =>
      ⟨(Measure.restrict_le_self univ).trans_lt hμ₀_fin,
        fun x => le_antisymm ((Measure.restrict_le_self {x}).trans (hμ₀_sing x).le) zero_le,
        fun x => (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hμ₀_le1 x),
        fun x => ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hμ₀_le1 x)).trans_lt
          ENNReal.one_lt_top⟩
    let ν : Measure (ESp m) := μ₀.restrict L; let ν' : Measure (ESp m) := μ₀.restrict (K \ L)
    obtain ⟨hν_fin, hν_sing, hν_le1, hν_lt⟩ := hres_props L
    obtain ⟨hν'_fin, hν'_sing, -, hν'_lt⟩ := hres_props (K \ L)
    have hpot_add : ∀ x, newtonianPotential (m + 3) μ₀ x =
        newtonianPotential (m + 3) ν x + newtonianPotential (m + 3) ν' x := fun x => by
      have hμ₀_eq : μ₀ = ν + ν' := by
        have h1 : μ₀ = μ₀.restrict K :=
          (Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ₀_compl)).symm
        rw [h1, ← union_sdiff_cancel hLK, Measure.restrict_union disjoint_sdiff_self_right
          (hK.measurableSet.diff hL_cpt.measurableSet)]
      rw [newtonianPotential, newtonianPotential, newtonianPotential,
        show extendedNewtonianPotential (m + 3) μ₀ x =
            extendedNewtonianPotential (m + 3) ν x + extendedNewtonianPotential (m + 3) ν' x by
          simp only [extendedNewtonianPotential]; conv_lhs => rw [hμ₀_eq]
          exact lintegral_add_measure _ ν ν',
        ENNReal.toReal_add (hν_lt x).ne (hν'_lt x).ne]
    have hcont_ν_L : ContinuousOn (newtonianPotential (m + 3) ν) L := by
      have heq : newtonianPotential (m + 3) ν =
          newtonianPotential (m + 3) μ₀ + (-newtonianPotential (m + 3) ν') :=
        funext fun x => by simp only [Pi.add_apply, Pi.neg_apply]; linarith [hpot_add x]
      rw [heq]
      exact continuousOn_iff_lower_upperSemicontinuousOn.mpr
        ⟨heq ▸ (tendsto_and_lsc_newtonPot hν_fin hν_sing hν_lt).2.lowerSemicontinuousOn L,
          hcont_μ₀_L.upperSemicontinuousOn.add
            ((tendsto_and_lsc_newtonPot hν'_fin hν'_sing hν'_lt).2.lowerSemicontinuousOn L).neg⟩
    have hν_compl : ν Lᶜ = 0 := by simp [ν, Measure.restrict_apply hL_cpt.measurableSet.compl]
    have hv_cont := continuous_newtonPot_of_continuousOn_support_aux hL_cpt hν_compl hν_fin
      hν_sing hν_lt hcont_ν_L
    have hv_harm := (harmonicOnNhd_newtonPot_compl_aux hL_cpt hν_compl hν_fin hv_cont).mono
      (compl_subset_compl.mpr hLK)
    set γ : ℝ := newtonConst (m + 3) * (r₁ + r) ^ (2 - ((m + 3 : ℕ) : ℝ)) * μ₀.real L
    have hv_01 : ∀ x, 0 ≤ newtonianPotential (m + 3) ν x ∧ newtonianPotential (m + 3) ν x ≤ 1 :=
      fun x => ⟨ENNReal.toReal_nonneg, by
        rw [newtonianPotential]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hν_le1 x)⟩
    have hpot_L : ∀ x, newtonianPotential (m + 3) ν x =
        ∫ y in L, newtonianKernel (m + 3) (x - y) ∂ν := fun x => by
      rw [newtonPot_eq_integral_aux]; conv_lhs =>
        rw [← Measure.restrict_eq_self_of_ae_mem (μ := ν) (s := L) (by rw [ae_iff]; exact hν_compl)]
    have hνL_real : ν.real L = μ₀.real L :=
      by simp [ν, measureReal_def, Measure.restrict_apply hL_cpt.measurableSet]
    have hv_lower : ∀ x ∈ closedBall x₀ r₁, γ ≤ newtonianPotential (m + 3) ν x := fun x hx => by
      rw [hpot_L, show γ = ∫ _ in L,
          (newtonConst (m + 3) * (r₁ + r) ^ (2 - ((m + 3 : ℕ) : ℝ))) ∂ν by
        rw [setIntegral_const, smul_eq_mul, hνL_real]; dsimp [γ]; ring]
      refine setIntegral_mono_ae_restrict
        (integrableOn_const ((measure_mono (subset_univ L)).trans_lt hν_fin).ne)
        (integrable_newtonianKernel_of_lt_top hν_lt x).integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := ν) hL_cpt.measurableSet,
        ae_restrict_of_ae (show ∀ᵐ y ∂ν, y ≠ x by
          rw [ae_iff]; simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using hν_sing x)]
        with y hyL hyx
      rw [newtonianKernel_eq_newtonConst_mul]
      have hd_le : ‖x - y‖ ≤ r₁ + r := by
        have hx' : ‖x - x₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hx
        have hy' : ‖x₀ - y‖ ≤ r := by
          rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hKr (hLK hyL)
        have := norm_add_le (x - x₀) (x₀ - y); rw [sub_add_sub_cancel] at this; linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)) hd_le (rpow_exp_nonpos m)) hCN_pos.le
    have hv_upper : ∀ x : ESp m, r₂ ≤ ‖x - x₀‖ → newtonianPotential (m + 3) ν x ≤ γ / 2 :=
      fun x hx => by
        rw [hpot_L, show γ / 2 = ∫ _ in L,
            (newtonConst (m + 3) * (r₁ + r) ^ (2 - ((m + 3 : ℕ) : ℝ)) / 2) ∂ν by
          rw [setIntegral_const, smul_eq_mul, hνL_real]; dsimp [γ]; ring]
        refine setIntegral_mono_on (integrable_newtonianKernel_of_lt_top hν_lt x).integrableOn
          (integrableOn_const ((measure_mono (subset_univ L)).trans_lt hν_fin).ne)
          hL_cpt.measurableSet fun y hyL => ?_
        rw [newtonianKernel_eq_newtonConst_mul]
        have hd_ge : 2 * (r₁ + r) ≤ ‖x - y‖ := by
          have hy' : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hKr (hLK hyL)
          have htri := norm_sub_norm_le (x - x₀) (y - x₀)
          rw [show (x - x₀) - (y - x₀) = x - y by abel] at htri; linarith
        have hpow : ‖x - y‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) ≤ (r₁ + r) ^ (2 - ((m + 3 : ℕ) : ℝ)) / 2 :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hd_ge (rpow_exp_nonpos m)).trans (by
            rw [Real.mul_rpow (by norm_num) hr1r.le, rpow_exp_eq, Real.rpow_neg (by norm_num),
              Real.rpow_natCast, ← inv_pow]
            have hhalf : ((2 : ℝ)⁻¹) ^ (m + 1) ≤ 1 / 2 :=
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m + 1)).trans_eq
                (by norm_num)
            rw [← rpow_exp_eq]
            exact (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hr1r.le _)).trans_eq
              (by ring))
        exact (mul_le_mul_of_nonneg_left hpow hCN_pos.le).trans_eq (by ring)
    refine ⟨newtonianPotential (m + 3) ν, hv_cont, hv_harm, hv_01, γ, ?_,
      mul_nonneg (mul_nonneg hCN_pos.le (Real.rpow_nonneg hr1r.le _)) ENNReal.toReal_nonneg,
      (hv_lower x₀ (mem_closedBall_self hr₁)).trans (hv_01 x₀).2, hv_lower, hv_upper⟩
    have hmass_ge : (1 / 2 : ℝ) * (c_eq * capK.toReal) ≤ μ₀.real L := by
      have h := hL_mass; rw [hμ₀_mass, show m + 3 - 2 = m + 1 by omega] at h; exact h
    exact (le_of_eq (by dsimp [c₀, c_eq]; ring)).trans (mul_le_mul_of_nonneg_left hmass_ge
      (mul_nonneg hCN_pos.le (Real.rpow_nonneg hr1r.le (2 - ((m + 3 : ℕ) : ℝ)))))

end PublicAPI
end PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion
end
